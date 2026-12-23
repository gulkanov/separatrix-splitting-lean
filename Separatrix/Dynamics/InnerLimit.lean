module

public import Separatrix.Dynamics.Prop86TSol
public import Separatrix.Laplace.GammaJ

/-!
# Lemma 11.2: the inner limit of a family of solutions with the properties of (E1), given (E2)

For *every* family `T_h` with the properties of (E1) (with the fixed values
`ϱ₁ = 1`, `ϱ₂ = 2`) the functions `φ_h(ζ, θ, z) = h² ψ₀² E^u` at `u = ia + hζ` converge on the
sector `S^u` of (E2) to a function `φ`, analytic in `(ζ, θ, z)`, `2π`-periodic in `θ`, with the
bound (11.3) and equation (11.4).

* `vitali_disc`: Vitali's theorem near a point, with the convergence of the derivatives.
* `norm_sinh_sub_le`, `cosh_I_aSing_add`, `Sinn`: the function `h² ψ₀(ia + hζ)² = -4h²/sinh²(hζ)`,
  its bounds and its limit `-4/ζ²`.
* `phiH`, `chiH`: the scaled functions `h² (∂_u T - ψ₀²) = h² ψ₀² E^u` and `h ∂_θ T` at `ia + hζ`.
* `hasDerivAt_phiH_chiH`: `∂_θ φ_h = ∂_ζ χ_h` (the equality of the mixed derivatives of `T`);
  `chiH_eq`: `χ_h = z g S_h/2 - φ_h - φ_h²/(2 S_h)` (the Hamilton–Jacobi equation).
* `InnerFam`: the data of the lemma, a family with the properties of (E1) and the limit of (E2);
  `exists_innerFam`: they follow from (E2). `phiLim`: the function `φ`.
* `InnerFam.tendsto_phi`, `InnerFam.analyticAt_phi`, `InnerFam.periodic_phi`,
  `InnerFam.norm_phi_le`, `InnerFam.eq_11_4`: **Lemma 11.2** for the function `φ^u` of the family.

The derivation of equation (11.4) is that of the paper, written through `h ∂_θ T`: the paper
differentiates the Hamilton–Jacobi equation in `u`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-! ## Vitali's theorem near a point -/

/-- Uniform convergence on the discs `|z| ≤ r < R` is locally uniform convergence on `|z| < R`. -/
theorem tendstoLocallyUniformlyOn_of_closedBall {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ}
    {f : ℂ → ℂ} {R : ℝ}
    (hunif : ∀ r, 0 < r → r < R → TendstoUniformlyOn F f l (closedBall 0 r)) :
    TendstoLocallyUniformlyOn F f l (ball 0 R) := by
  refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun x hx => ?_
  have hx' : ‖x‖ < R := mem_ball_zero_iff.mp hx
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
  refine ⟨closedBall 0 ((‖x‖ + R) / 2), ?_, hunif _ (by linarith) (by linarith)⟩
  apply mem_nhdsWithin_of_mem_nhds
  refine Filter.mem_of_superset (isOpen_ball.mem_nhds ?_) ball_subset_closedBall
  rw [mem_ball_zero_iff]
  linarith

/-- **Vitali's theorem near a point**: if for small `h` the functions `F_h` are holomorphic in the
disc `|w - c| < R` and bounded there by `C`, and converge to `f` at every point of the disc, then
`f` is holomorphic in the disc and `F_h' → f'` at every point of it. -/
theorem vitali_disc {l : Filter ℝ} [l.NeBot] [l.IsCountablyGenerated] {F : ℝ → ℂ → ℂ}
    {f : ℂ → ℂ} {c : ℂ} {R C : ℝ} (hC0 : 0 ≤ C)
    (hF : ∀ᶠ h in l, DifferentiableOn ℂ (F h) (ball c R) ∧ ∀ w ∈ ball c R, ‖F h w‖ ≤ C)
    (hlim : ∀ w ∈ ball c R, Tendsto (fun h => F h w) l (𝓝 (f w))) :
    DifferentiableOn ℂ f (ball c R) ∧
      ∀ w ∈ ball c R, Tendsto (fun h => deriv (F h) w) l (𝓝 (deriv f w)) := by
  classical
  have hmem : ∀ w : ℂ, w ∈ ball (0 : ℂ) R → w + c ∈ ball c R := fun w hw => by
    rw [mem_ball_zero_iff] at hw
    rwa [mem_ball, dist_eq_norm, add_sub_cancel_right]
  have hmem' : ∀ w : ℂ, w ∈ ball c R → w - c ∈ ball (0 : ℂ) R := fun w hw => by
    rw [mem_ball, dist_eq_norm] at hw
    rwa [mem_ball_zero_iff]
  have hsub : MapsTo (fun w : ℂ => w + c) (ball (0 : ℂ) R) (ball c R) := hmem
  obtain ⟨P, hP⟩ : ∃ P : ℝ → Prop, P = fun h =>
    DifferentiableOn ℂ (F h) (ball c R) ∧ ∀ w ∈ ball c R, ‖F h w‖ ≤ C := ⟨_, rfl⟩
  have hPev : ∀ᶠ h in l, P h := by
    rw [hP]
    exact hF
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℂ → ℂ, G = fun h w => if P h then F h (w + c) else 0 := ⟨_, rfl⟩
  have hGF : ∀ h, P h → G h = fun w => F h (w + c) := fun h hh => by
    funext w
    simp only [hG, hh, ite_true]
  have hG0 : ∀ h, ¬ P h → G h = fun _ => 0 := fun h hh => by
    funext w
    simp only [hG, hh, ite_false]
  have hPd : ∀ h, P h → DifferentiableOn ℂ (fun w => F h (w + c)) (ball 0 R) := fun h hh => by
    rw [hP] at hh
    exact hh.1.comp (Differentiable.differentiableOn (by fun_prop)) hsub
  obtain ⟨hunif, hdiff⟩ := vitali_ball (l := l) (F := G) (f := fun w => f (w + c)) (R := R)
    (C := C) (fun h => by
      by_cases hh : P h
      · rw [hGF h hh]
        exact hPd h hh
      · rw [hG0 h hh]
        exact differentiableOn_const _) (fun h w hw => by
      by_cases hh : P h
      · rw [hGF h hh]
        rw [hP] at hh
        exact hh.2 _ (hmem w hw)
      · rw [hG0 h hh]
        simpa using hC0) (fun w hw => (hlim _ (hmem w hw)).congr' (by
      filter_upwards [hPev] with h hh
      rw [hGF h hh]))
  have hloc := tendstoLocallyUniformlyOn_of_closedBall hunif
  have hGd : ∀ᶠ h in l, DifferentiableOn ℂ (G h) (ball 0 R) := by
    filter_upwards [hPev] with h hh
    rw [hGF h hh]
    exact hPd h hh
  constructor
  · have h1 : DifferentiableOn ℂ ((fun w => f (w + c)) ∘ fun w => w - c) (ball c R) :=
      hdiff.comp (Differentiable.differentiableOn (by fun_prop)) hmem'
    refine h1.congr fun w _ => ?_
    simp
  · intro w hw
    have h1 := (hloc.deriv hGd isOpen_ball).tendsto_at (hmem' w hw)
    have e : deriv (fun w => f (w + c)) (w - c) = deriv f w := by
      rw [deriv_comp_add_const, sub_add_cancel]
    rw [e] at h1
    refine h1.congr' ?_
    filter_upwards [hPev] with h hh
    simp only [Function.comp_apply]
    rw [hGF h hh, deriv_comp_add_const, sub_add_cancel]

/-! ## The function `h² ψ₀(ia + hζ)²` -/

/-- `|sinh w - w| ≤ |w|²` for `|w| ≤ 1`. -/
theorem norm_sinh_sub_le {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖Complex.sinh w - w‖ ≤ ‖w‖ ^ 2 := by
  have h1 := Complex.norm_exp_sub_one_sub_id_le hw
  have h2 := Complex.norm_exp_sub_one_sub_id_le (x := -w) (by rwa [norm_neg])
  rw [norm_neg] at h2
  have e : Complex.sinh w - w = ((cexp w - 1 - w) - (cexp (-w) - 1 - -w)) / 2 := by
    rw [Complex.sinh]
    ring
  rw [e, norm_div, Complex.norm_ofNat, div_le_iff₀ two_pos]
  linarith [norm_sub_le (cexp w - 1 - w) (cexp (-w) - 1 - -w)]

/-- `|w|/2 ≤ |sinh w| ≤ 3|w|/2` for `|w| ≤ 1/2`. -/
theorem norm_sinh_bounds {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖w‖ / 2 ≤ ‖Complex.sinh w‖ ∧ ‖Complex.sinh w‖ ≤ 3 / 2 * ‖w‖ := by
  have h1 := norm_sinh_sub_le (hw.trans (by norm_num))
  have h2 : ‖w‖ ^ 2 ≤ ‖w‖ / 2 := by
    have h3 : ‖w‖ * ‖w‖ ≤ ‖w‖ * (1 / 2) := mul_le_mul_of_nonneg_left hw (norm_nonneg w)
    calc ‖w‖ ^ 2 = ‖w‖ * ‖w‖ := sq _
      _ ≤ ‖w‖ / 2 := by linarith
  constructor
  · have h3 := norm_sub_norm_le w (w - Complex.sinh w)
    rw [sub_sub_cancel, norm_sub_rev] at h3
    linarith
  · have h3 := norm_add_le (Complex.sinh w - w) w
    rw [sub_add_cancel] at h3
    linarith

/-- `cosh(ia + w) = i sinh w`, `a = π/2`. -/
theorem cosh_I_aSing_add (w : ℂ) : Complex.cosh (I * (aSing : ℂ) + w) = I * Complex.sinh w := by
  have h1 : I * (aSing : ℂ) = (π / 2 : ℂ) * I := by
    unfold aSing
    push_cast
    ring
  rw [h1, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, Complex.cos_pi_div_two,
    Complex.sin_pi_div_two]
  ring

/-- `S_h(ζ) = h² ψ₀(ia + hζ)²`. -/
def Sinn (h : ℝ) (ζ : ℂ) : ℂ := (h : ℂ) ^ 2 * psi0 (I * (aSing : ℂ) + h * ζ) ^ 2

theorem Sinn_eq (h : ℝ) (ζ : ℂ) :
    Sinn h ζ = -4 * (h : ℂ) ^ 2 / Complex.sinh (h * ζ) ^ 2 := by
  unfold Sinn psi0
  rw [cosh_I_aSing_add, div_pow, mul_pow, I_sq]
  ring

/-- For `0 < h`, `ζ ≠ 0`, `h|ζ| ≤ 1/2`: `S_h ≠ 0`, `|S_h| ≤ 16/|ζ|²`, `|1/S_h| ≤ |ζ|²`. -/
theorem Sinn_bounds {h : ℝ} (hh : 0 < h) {ζ : ℂ} (hζ : ζ ≠ 0) (hs : h * ‖ζ‖ ≤ 1 / 2) :
    Sinn h ζ ≠ 0 ∧ ‖Sinn h ζ‖ ≤ 16 / ‖ζ‖ ^ 2 ∧ ‖(Sinn h ζ)⁻¹‖ ≤ ‖ζ‖ ^ 2 := by
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hζ0 : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
  have hn : ‖(h : ℂ) * ζ‖ = h * ‖ζ‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
  obtain ⟨h1, h2⟩ := norm_sinh_bounds (w := (h : ℂ) * ζ) (by rwa [hn])
  rw [hn] at h1 h2
  have hs0 : 0 < ‖Complex.sinh (h * ζ)‖ := lt_of_lt_of_le (by positivity) h1
  have hs1 : Complex.sinh (h * ζ) ≠ 0 := norm_pos_iff.mp hs0
  have hn4 : ‖(-4 : ℂ) * (h : ℂ) ^ 2‖ = 4 * h ^ 2 := by
    rw [norm_mul, norm_neg, Complex.norm_ofNat, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hh.le]
  rw [Sinn_eq]
  refine ⟨div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hh0)) (pow_ne_zero 2 hs1), ?_, ?_⟩
  · rw [norm_div, hn4, norm_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : (h * ‖ζ‖ / 2) ^ 2 ≤ ‖Complex.sinh (h * ζ)‖ ^ 2 := by gcongr
    calc 4 * h ^ 2 * ‖ζ‖ ^ 2 = 16 * (h * ‖ζ‖ / 2) ^ 2 := by ring
      _ ≤ 16 * ‖Complex.sinh (h * ζ)‖ ^ 2 := by gcongr
  · rw [inv_div, norm_div, hn4, norm_pow, div_le_iff₀ (by positivity)]
    have h3 : ‖Complex.sinh (h * ζ)‖ ^ 2 ≤ (3 / 2 * (h * ‖ζ‖)) ^ 2 := by gcongr
    calc ‖Complex.sinh (h * ζ)‖ ^ 2 ≤ (3 / 2 * (h * ‖ζ‖)) ^ 2 := h3
      _ = 9 / 4 * (‖ζ‖ ^ 2 * h ^ 2) := by ring
      _ ≤ 4 * (‖ζ‖ ^ 2 * h ^ 2) := by gcongr; norm_num
      _ = ‖ζ‖ ^ 2 * (4 * h ^ 2) := by ring

/-- `S_h(ζ) → -4/ζ²` as `h → 0+`. -/
theorem tendsto_Sinn {ζ : ℂ} (hζ : ζ ≠ 0) :
    Tendsto (fun h : ℝ => Sinn h ζ) (𝓝[>] 0) (𝓝 (-4 / ζ ^ 2)) := by
  have hζ0 : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
  have h1 : Tendsto (fun h : ℝ => Complex.sinh (h * ζ) / h) (𝓝[>] 0) (𝓝 ζ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h2 : Tendsto (fun h : ℝ => h * ‖ζ‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have h3 : Tendsto (fun h : ℝ => h * ‖ζ‖ ^ 2) (𝓝 0) (𝓝 (0 * ‖ζ‖ ^ 2)) :=
        tendsto_id.mul_const _
      rw [zero_mul] at h3
      exact tendsto_nhdsWithin_of_tendsto_nhds h3
    refine squeeze_zero' (Eventually.of_forall fun h => norm_nonneg _) ?_ h2
    have hev : ∀ᶠ h : ℝ in 𝓝[>] 0, h < 1 / ‖ζ‖ :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
    filter_upwards [hev, self_mem_nhdsWithin] with h hlt hh
    have hh : 0 < h := hh
    have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    have hn : ‖(h : ℂ) * ζ‖ = h * ‖ζ‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
    rw [lt_div_iff₀ hζ0] at hlt
    have h4 := norm_sinh_sub_le (w := (h : ℂ) * ζ) (by rw [hn]; exact hlt.le)
    have e : Complex.sinh (h * ζ) / h - ζ = (Complex.sinh (h * ζ) - h * ζ) / h := by
      field_simp
    rw [e, norm_div, Complex.norm_real, Real.norm_of_nonneg hh.le, div_le_iff₀ hh]
    calc ‖Complex.sinh (h * ζ) - h * ζ‖ ≤ ‖(h : ℂ) * ζ‖ ^ 2 := h4
      _ = h * ‖ζ‖ ^ 2 * h := by
          rw [hn]
          ring
  have h5 : Tendsto (fun h : ℝ => -4 / (Complex.sinh (h * ζ) / h) ^ 2) (𝓝[>] 0)
      (𝓝 (-4 / ζ ^ 2)) := tendsto_const_nhds.div (h1.pow 2) (pow_ne_zero 2 hζ)
  refine h5.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hh)
  rw [Sinn_eq, div_pow, div_div_eq_mul_div]

/-! ## The scaled functions -/

/-- In the sector `S^u`: `Im ζ + Re ζ < -κ`. -/
theorem sectorU_im_add_re {κ β₀ β₂ : ℝ} (hβ₀ : 0 < β₀ ∧ β₀ < π / 4)
    (hβ₂ : π / 4 < β₂ ∧ β₂ < π / 2) {ζ : ℂ} (hζ : ζ ∈ sectorU κ β₀ β₂) : ζ.im + ζ.re < -κ := by
  have hπ := Real.pi_pos
  have h2 : 1 ≤ Real.tan β₂ := by
    rw [← Real.tan_pi_div_four]
    exact (Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) hβ₂.2 hβ₂.1).le
  have h0 : Real.tan β₀ ≤ 1 := by
    rw [← Real.tan_pi_div_four]
    exact (Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [hβ₀.1]) (by linarith) hβ₀.2).le
  obtain ⟨h3, h4⟩ := hζ
  rcases le_or_gt 0 ζ.re with hre | hre
  · have h5 : 1 * ζ.re ≤ Real.tan β₂ * ζ.re := mul_le_mul_of_nonneg_right h2 hre
    linarith
  · have h5 : 1 * ζ.re ≤ Real.tan β₀ * ζ.re := mul_le_mul_of_nonpos_right h0 hre.le
    linarith

/-- For `ζ ∈ S^u` and `h|ζ| ≤ 1/2` the point `ia + hζ` lies in `D^out`. -/
theorem innPt_mem_Dout {κ κ₁ β₀ β₂ h : ℝ} (hβ₀ : 0 < β₀ ∧ β₀ < π / 4)
    (hβ₂ : π / 4 < β₂ ∧ β₂ < π / 2) (hκ : κ₁ ≤ κ) {ζ : ℂ} (hζ : ζ ∈ sectorU κ β₀ β₂)
    (hh : 0 < h) (hs : h * ‖ζ‖ ≤ 1 / 2) : I * (aSing : ℂ) + h * ζ ∈ Dout 2 κ₁ h := by
  have ha1 : 1 ≤ aSing := one_le_aSing
  have hre : (I * (aSing : ℂ) + h * ζ).re = h * ζ.re := by simp
  have him : (I * (aSing : ℂ) + h * ζ).im = aSing + h * ζ.im := by simp
  have h1 := sectorU_im_add_re hβ₀ hβ₂ hζ
  have h2 : h * |ζ.im| ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm ζ) hh.le).trans hs
  have h3 : h * |ζ.re| ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm ζ) hh.le).trans hs
  have h4 : -(h * |ζ.im|) ≤ h * ζ.im := by
    have := mul_le_mul_of_nonneg_left (neg_abs_le ζ.im) hh.le
    linarith
  have h5 : -(h * |ζ.re|) ≤ h * ζ.re := by
    have := mul_le_mul_of_nonneg_left (neg_abs_le ζ.re) hh.le
    linarith
  refine ⟨?_, ?_⟩
  · rw [hre, him, abs_of_nonneg (by linarith)]
    have h6 : h * (ζ.im + ζ.re) < h * -κ := mul_lt_mul_of_pos_left h1 hh
    have h7 : κ₁ * h ≤ κ * h := mul_le_mul_of_nonneg_right hκ hh.le
    linarith
  · rw [hre]
    linarith

/-- `T(u, θ; z)` as a function of three variables. -/
def T3 (T : ℂ → ℂ → ℂ → ℂ) (p : ℂ × ℂ × ℂ) : ℂ := T p.1 p.2.1 p.2.2

/-- `φ_h(ζ, θ, z) = h² (∂_u T - ψ₀²)` at `u = ia + hζ`, that is, `h² ψ₀² E^u`. -/
def phiH (T : ℂ → ℂ → ℂ → ℂ) (h : ℝ) (p : ℂ × ℂ × ℂ) : ℂ :=
  (h : ℂ) ^ 2 * dirD (1, 0, 0) (T3 T) (I * (aSing : ℂ) + h * p.1, p.2.1, p.2.2) - Sinn h p.1

/-- `χ_h(ζ, θ, z) = h ∂_θ T` at `u = ia + hζ`. -/
def chiH (T : ℂ → ℂ → ℂ → ℂ) (h : ℝ) (p : ℂ × ℂ × ℂ) : ℂ :=
  (h : ℂ) * dirD (0, 1, 0) (T3 T) (I * (aSing : ℂ) + h * p.1, p.2.1, p.2.2)

section

variable {g : TrigPoly} {R₀ σ κ₁ C_E h : ℝ} {T : ℂ → ℂ → ℂ → ℂ}

theorem analyticAt_T3 (hT : E1Sol g R₀ σ 1 2 κ₁ C_E h T) {u θ z : ℂ} (hu : u ∈ Dout 2 κ₁ h)
    (hθ : θ ∈ strip σ) (hz : z ∈ ball (0 : ℂ) R₀) : AnalyticAt ℂ (T3 T) (u, θ, z) :=
  hT.analytic (u, θ, z) ⟨Or.inr hu, hθ, ball_subset_ball (by linarith) hz⟩

/-- `S_h` is analytic where `cosh(ia + hζ) ≠ 0`. -/
theorem analyticAt_Sinn (hκh : 0 ≤ κ₁ * h) {ζ : ℂ}
    (hu : I * (aSing : ℂ) + h * ζ ∈ Dout 2 κ₁ h) : AnalyticAt ℂ (Sinn h) ζ := by
  have hc : Complex.cosh (I * (aSing : ℂ) + h * ζ) ≠ 0 :=
    cosh_ne_zero_of_D (ϱ₁ := 1) zero_le_one hκh (Or.inr hu)
  have h1 : AnalyticAt ℂ (fun ζ : ℂ => I * (aSing : ℂ) + h * ζ) ζ :=
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have h2 : AnalyticAt ℂ psi0 (I * (aSing : ℂ) + h * ζ) :=
    analyticAt_const.div Complex.analyticAt_cosh hc
  exact analyticAt_const.mul ((AnalyticAt.comp (g := psi0)
    (f := fun ζ : ℂ => I * (aSing : ℂ) + h * ζ) (x := ζ) h2 h1).pow 2)

/-- `φ_h` and `χ_h` are analytic. -/
theorem analyticAt_phiH_chiH (hT : E1Sol g R₀ σ 1 2 κ₁ C_E h T) (hκh : 0 ≤ κ₁ * h) {ζ θ z : ℂ}
    (hu : I * (aSing : ℂ) + h * ζ ∈ Dout 2 κ₁ h) (hθ : θ ∈ strip σ)
    (hz : z ∈ ball (0 : ℂ) R₀) :
    AnalyticAt ℂ (phiH T h) (ζ, θ, z) ∧ AnalyticAt ℂ (chiH T h) (ζ, θ, z) := by
  have h1 := analyticAt_T3 hT hu hθ hz
  have h2 : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ =>
      ((I * (aSing : ℂ) + h * p.1, p.2.1, p.2.2) : ℂ × ℂ × ℂ)) (ζ, θ, z) :=
    (analyticAt_const.add (analyticAt_const.mul analyticAt_fst)).prod analyticAt_snd
  have h3 : ∀ v : ℂ × ℂ × ℂ, AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ =>
      dirD v (T3 T) (I * (aSing : ℂ) + h * p.1, p.2.1, p.2.2)) (ζ, θ, z) := fun v =>
    AnalyticAt.comp (g := dirD v (T3 T)) (f := fun p : ℂ × ℂ × ℂ =>
      ((I * (aSing : ℂ) + h * p.1, p.2.1, p.2.2) : ℂ × ℂ × ℂ)) (x := (ζ, θ, z))
      (analyticAt_dirD h1 v) h2
  have h4 : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => Sinn h p.1) (ζ, θ, z) :=
    AnalyticAt.comp (g := Sinn h) (f := fun p : ℂ × ℂ × ℂ => p.1) (x := (ζ, θ, z))
      (analyticAt_Sinn hκh hu) analyticAt_fst
  exact ⟨(analyticAt_const.mul (h3 _)).sub h4, analyticAt_const.mul (h3 _)⟩

/-- **`∂_θ φ_h = ∂_ζ χ_h`** (both are `h² ∂_u ∂_θ T`). -/
theorem hasDerivAt_phiH_chiH (hT : E1Sol g R₀ σ 1 2 κ₁ C_E h T) {ζ θ z : ℂ}
    (hu : I * (aSing : ℂ) + h * ζ ∈ Dout 2 κ₁ h) (hθ : θ ∈ strip σ)
    (hz : z ∈ ball (0 : ℂ) R₀) :
    ∃ D : ℂ, HasDerivAt (fun θ' => phiH T h (ζ, θ', z)) D θ ∧
      HasDerivAt (fun ζ' => chiH T h (ζ', θ, z)) D ζ := by
  have h1 := analyticAt_T3 hT hu hθ hz
  have h2 : HasDerivAt (fun θ' => dirD (1, 0, 0) (T3 T) (I * (aSing : ℂ) + h * ζ, θ', z))
      (dirD (0, 1, 0) (dirD (1, 0, 0) (T3 T)) (I * (aSing : ℂ) + h * ζ, θ, z)) θ :=
    hasDerivAt_dirTh (F := dirD (1, 0, 0) (T3 T)) (analyticAt_dirD h1 _).differentiableAt
  have h3 := hasDerivAt_dirU (analyticAt_dirD h1 (0, 1, 0)).differentiableAt
  have h4 : HasDerivAt (fun ζ' : ℂ => I * (aSing : ℂ) + h * ζ') (h : ℂ) ζ := by
    simpa using ((hasDerivAt_id ζ).const_mul (h : ℂ)).const_add (I * (aSing : ℂ))
  have h5 : HasDerivAt (fun ζ' => dirD (0, 1, 0) (T3 T) (I * (aSing : ℂ) + h * ζ', θ, z))
      (dirD (1, 0, 0) (dirD (0, 1, 0) (T3 T)) (I * (aSing : ℂ) + h * ζ, θ, z) * h) ζ :=
    HasDerivAt.comp ζ (h₂ := fun u => dirD (0, 1, 0) (T3 T) (u, θ, z)) h3 h4
  refine ⟨(h : ℂ) ^ 2 * dirD (0, 1, 0) (dirD (1, 0, 0) (T3 T))
    (I * (aSing : ℂ) + h * ζ, θ, z), ?_, ?_⟩
  · have h6 : HasDerivAt (fun θ' => (h : ℂ) ^ 2 * dirD (1, 0, 0) (T3 T)
        (I * (aSing : ℂ) + h * ζ, θ', z) - Sinn h ζ) ((h : ℂ) ^ 2 * dirD (0, 1, 0)
          (dirD (1, 0, 0) (T3 T)) (I * (aSing : ℂ) + h * ζ, θ, z)) θ :=
      (h2.const_mul ((h : ℂ) ^ 2)).sub_const (Sinn h ζ)
    exact h6
  · refine (h5.const_mul (h : ℂ)).congr_deriv ?_
    rw [dirD_comm h1 (1, 0, 0) (0, 1, 0)]
    ring

/-- **The Hamilton–Jacobi equation in the scaled variables**:
`χ_h = z g(θ) S_h/2 - φ_h - φ_h²/(2 S_h)`. -/
theorem chiH_eq (hT : E1Sol g R₀ σ 1 2 κ₁ C_E h T) (hh : 0 < h) (hκh : 0 ≤ κ₁ * h) {ζ θ z : ℂ}
    (hu : I * (aSing : ℂ) + h * ζ ∈ Dout 2 κ₁ h) (hθ : θ ∈ strip σ)
    (hz : z ∈ ball (0 : ℂ) R₀) :
    chiH T h (ζ, θ, z) = z * g.evalC θ * Sinn h ζ / 2 - phiH T h (ζ, θ, z)
      - phiH T h (ζ, θ, z) ^ 2 / (2 * Sinn h ζ) := by
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hψ : psi0 (I * (aSing : ℂ) + h * ζ) ≠ 0 := div_ne_zero two_ne_zero
    (cosh_ne_zero_of_D (ϱ₁ := 1) zero_le_one hκh (Or.inr hu))
  have h1 := analyticAt_T3 hT hu hθ hz
  have hz' : z ∈ ball (0 : ℂ) (R₀ + 1) := ball_subset_ball (by linarith) hz
  have hHJ := hT.hj _ (Or.inr hu) θ hθ z hz'
  have hU : deriv (fun u' => T u' θ z) (I * (aSing : ℂ) + h * ζ)
      = dirD (1, 0, 0) (T3 T) (I * (aSing : ℂ) + h * ζ, θ, z) :=
    (hasDerivAt_dirU h1.differentiableAt).deriv
  have hTh : deriv (fun θ' => T (I * (aSing : ℂ) + h * ζ) θ' z) θ
      = dirD (0, 1, 0) (T3 T) (I * (aSing : ℂ) + h * ζ, θ, z) :=
    (hasDerivAt_dirTh (F := T3 T) h1.differentiableAt).deriv
  unfold HJ at hHJ
  rw [hU, hTh] at hHJ
  unfold chiH phiH Sinn
  simp only
  obtain ⟨A, hA⟩ : ∃ A, A = dirD (0, 1, 0) (T3 T) (I * (aSing : ℂ) + h * ζ, θ, z) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = dirD (1, 0, 0) (T3 T) (I * (aSing : ℂ) + h * ζ, θ, z) := ⟨_, rfl⟩
  obtain ⟨ψ, hψe⟩ : ∃ ψ, ψ = psi0 (I * (aSing : ℂ) + h * ζ) := ⟨_, rfl⟩
  rw [← hA, ← hB, ← hψe] at hHJ
  rw [← hψe] at hψ
  rw [← hA, ← hB, ← hψe]
  have e1 : ((h : ℂ) ^ 2 * B - (h : ℂ) ^ 2 * ψ ^ 2) ^ 2 / (2 * ((h : ℂ) ^ 2 * ψ ^ 2))
      = (h : ℂ) ^ 2 * (B ^ 2 / (2 * ψ ^ 2)) - (h : ℂ) ^ 2 * B + (h : ℂ) ^ 2 * ψ ^ 2 / 2 := by
    field_simp
    ring
  have e2 : (h : ℂ) ^ 2 * (1 / (h : ℂ) * A) = h * A := by field_simp
  rw [e1]
  linear_combination (h : ℂ) ^ 2 * hHJ - e2

/-- **The bound of `φ_h`**: `|φ_h| ≤ 4 C_E |z|/(|ζ| (2a - h|ζ|))³`. -/
theorem norm_phiH_le (hT : E1Sol g R₀ σ 1 2 κ₁ C_E h T) (hh : 0 < h) (hκh : 0 ≤ κ₁ * h)
    (hCE : 0 ≤ C_E) {ζ θ z : ℂ} (hu : I * (aSing : ℂ) + h * ζ ∈ Dout 2 κ₁ h)
    (hθ : θ ∈ strip σ) (hz : z ∈ ball (0 : ℂ) R₀) (hζ : ζ ≠ 0) (hs : h * ‖ζ‖ ≤ 1 / 2) :
    ‖phiH T h (ζ, θ, z)‖ ≤ 4 * C_E * ‖z‖ / (‖ζ‖ * (2 * aSing - h * ‖ζ‖)) ^ 3 := by
  have ha1 : 1 ≤ aSing := one_le_aSing
  have hζ0 : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
  have hc : Complex.cosh (I * (aSing : ℂ) + h * ζ) ≠ 0 :=
    cosh_ne_zero_of_D (ϱ₁ := 1) zero_le_one hκh (Or.inr hu)
  have hψ : psi0 (I * (aSing : ℂ) + h * ζ) ≠ 0 := div_ne_zero two_ne_zero hc
  have h1 := analyticAt_T3 hT hu hθ hz
  have hU : deriv (fun u' => T u' θ z) (I * (aSing : ℂ) + h * ζ)
      = dirD (1, 0, 0) (T3 T) (I * (aSing : ℂ) + h * ζ, θ, z) :=
    (hasDerivAt_dirU h1.differentiableAt).deriv
  have e : phiH T h (ζ, θ, z) = (h : ℂ) ^ 2 * (psi0 (I * (aSing : ℂ) + h * ζ) ^ 2
      * Eu T (I * (aSing : ℂ) + h * ζ) θ z) := by
    unfold phiH Sinn Eu
    simp only
    rw [hU]
    field_simp
  have hb := hT.bound_out _ hu θ hθ z (mem_ball_zero_iff.mp hz).le
  have hc0 : 0 < ‖Complex.cosh (I * (aSing : ℂ) + h * ζ)‖ := norm_pos_iff.mpr hc
  have hpsi : ‖psi0 (I * (aSing : ℂ) + h * ζ)‖ ^ 2
      = 4 / ‖Complex.cosh (I * (aSing : ℂ) + h * ζ)‖ ^ 2 := by
    unfold psi0
    rw [norm_div, Complex.norm_ofNat, div_pow]
    norm_num
  have hden : 0 < 2 * aSing - h * ‖ζ‖ := by linarith
  have hu2 : h * ‖ζ‖ * (2 * aSing - h * ‖ζ‖)
      ≤ ‖(I * (aSing : ℂ) + h * ζ) ^ 2 + (aSing : ℂ) ^ 2‖ := by
    have e2 : (I * (aSing : ℂ) + h * ζ) ^ 2 + (aSing : ℂ) ^ 2
        = (h : ℂ) * ζ * (2 * aSing * I + h * ζ) := by
      linear_combination ((aSing : ℂ) ^ 2) * I_sq
    have h3 := norm_sub_norm_le (2 * (aSing : ℂ) * I) (-(h * ζ))
    rw [sub_neg_eq_add, norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_ofNat, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hh.le,
      Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ aSing)] at h3
    rw [e2, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
    gcongr
  have hpos : 0 < h * ‖ζ‖ * (2 * aSing - h * ‖ζ‖) := by positivity
  rw [e, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hh.le,
    hpsi]
  obtain ⟨c, hcd⟩ : ∃ c, c = ‖Complex.cosh (I * (aSing : ℂ) + h * ζ)‖ := ⟨_, rfl⟩
  rw [← hcd] at hb hc0 ⊢
  calc h ^ 2 * (4 / c ^ 2 * ‖Eu T (I * (aSing : ℂ) + h * ζ) θ z‖)
      ≤ h ^ 2 * (4 / c ^ 2 * (C_E * ‖z‖ * h * c ^ 2
          / ‖(I * (aSing : ℂ) + h * ζ) ^ 2 + (aSing : ℂ) ^ 2‖ ^ 3)) := by gcongr
    _ ≤ h ^ 2 * (4 / c ^ 2 * (C_E * ‖z‖ * h * c ^ 2
          / (h * ‖ζ‖ * (2 * aSing - h * ‖ζ‖)) ^ 3)) := by gcongr
    _ = 4 * C_E * ‖z‖ / (‖ζ‖ * (2 * aSing - h * ‖ζ‖)) ^ 3 := by field_simp

/-- The bound of `φ_h` for `h|ζ| ≤ 1/2`: `|φ_h| ≤ 4 C_E R₀/|ζ|³`. -/
theorem norm_phiH_le' (hT : E1Sol g R₀ σ 1 2 κ₁ C_E h T) (hh : 0 < h) (hκh : 0 ≤ κ₁ * h)
    (hCE : 0 ≤ C_E) {ζ θ z : ℂ} (hu : I * (aSing : ℂ) + h * ζ ∈ Dout 2 κ₁ h)
    (hθ : θ ∈ strip σ) (hz : z ∈ ball (0 : ℂ) R₀) (hζ : ζ ≠ 0) (hs : h * ‖ζ‖ ≤ 1 / 2) :
    ‖phiH T h (ζ, θ, z)‖ ≤ 4 * C_E * R₀ / ‖ζ‖ ^ 3 := by
  have ha1 : 1 ≤ aSing := one_le_aSing
  have hζ0 : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
  have hzR := (mem_ball_zero_iff.mp hz).le
  have hR : 0 ≤ R₀ := (norm_nonneg z).trans hzR
  refine (norm_phiH_le hT hh hκh hCE hu hθ hz hζ hs).trans ?_
  have h1 : ‖ζ‖ ≤ ‖ζ‖ * (2 * aSing - h * ‖ζ‖) := le_mul_of_one_le_right hζ0.le (by linarith)
  gcongr

end

/-! ## Lemma 11.2 for a family -/

/-- **The data of Lemma 11.2**: a family `T_h`, `0 < h < h₁`, with the properties of (E1)
(`ϱ₁ = 1`, `ϱ₂ = 2`), and the conclusion of (E2) for it: for `ζ` in the sector `S^u` the limit of
`h² ∂_u T_h(ia + hζ, θ; z)` exists. -/
structure InnerFam (g : TrigPoly) (R₀ σ κ₁ C_E h₁ κ β₀ β₂ : ℝ) (T : ℝ → ℂ → ℂ → ℂ → ℂ) :
    Prop where
  hκ₁ : 0 < κ₁
  hh₁ : 0 < h₁
  hCE : 0 ≤ C_E
  hβ₀ : 0 < β₀ ∧ β₀ < π / 4
  hβ₂ : π / 4 < β₂ ∧ β₂ < π / 2
  hκ : κ₁ ≤ κ
  sol : ∀ h : ℝ, 0 < h → h < h₁ → E1Sol g R₀ σ 1 2 κ₁ C_E h (T h)
  lim : ∀ z ∈ ball (0 : ℂ) R₀, ∀ θ ∈ strip σ, ∀ ζ ∈ sectorU κ β₀ β₂, ∃ L : ℂ,
    Tendsto (fun h : ℝ => (h : ℂ) ^ 2 * deriv (fun u => T h u θ z) (I * aSing + h * ζ))
      (𝓝[>] 0) (𝓝 L)

/-- Statement (E2) gives the data of Lemma 11.2 for every family with the properties of (E1),
`ϱ₁ = 1`, `ϱ₂ = 2`. -/
theorem exists_innerFam (hE2 : E2Statement) {g : TrigPoly} (hg : g.MeanZero)
    {R₀ σ κ₁ C_E h₁ : ℝ} (hR₀ : 0 < R₀) (hκ₁ : 0 < κ₁) (hh₁ : 0 < h₁) (hCE : 0 ≤ C_E)
    {T : ℝ → ℂ → ℂ → ℂ → ℂ}
    (hT : ∀ h : ℝ, 0 < h → h < h₁ → E1Sol g R₀ σ 1 2 κ₁ C_E h (T h)) {β₀ β₂ : ℝ}
    (hβ₀ : 0 < β₀ ∧ β₀ < π / 4) (hβ₂ : π / 4 < β₂ ∧ β₂ < π / 2) :
    ∃ κ₆ : ℝ, κ₁ ≤ κ₆ ∧ ∀ κ : ℝ, κ₆ ≤ κ → InnerFam g R₀ σ κ₁ C_E h₁ κ β₀ β₂ T := by
  obtain ⟨κ₆, hκ, hlim⟩ := hE2 R₀ g σ 1 2 κ₁ C_E h₁ T hR₀ hg one_pos one_lt_two hκ₁ hh₁ hT β₀ β₂
    hβ₀.1 hβ₀.2 hβ₂.1 hβ₂.2
  refine ⟨κ₆, hκ, fun κ hκκ => ⟨hκ₁, hh₁, hCE, hβ₀, hβ₂, hκ.trans hκκ, hT, ?_⟩⟩
  intro z hz θ hθ ζ hζ
  exact hlim z hz θ hθ ζ ⟨by linarith [hζ.1], by linarith [hζ.2]⟩

/-- The function `φ^u` of Lemma 11.2 for a family: the limit of `φ_h`. -/
def phiLim (T : ℝ → ℂ → ℂ → ℂ → ℂ) (p : ℂ × ℂ × ℂ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) fun h : ℝ => phiH (T h) h p

namespace InnerFam

variable {g : TrigPoly} {R₀ σ κ₁ C_E h₁ κ β₀ β₂ : ℝ} {T : ℝ → ℂ → ℂ → ℂ → ℂ}

theorem ne_zero (H : InnerFam g R₀ σ κ₁ C_E h₁ κ β₀ β₂ T) {ζ : ℂ} (hζ : ζ ∈ sectorU κ β₀ β₂) :
    ζ ≠ 0 := fun h0 => zero_notMem_sectorU (by linarith [H.hκ₁, H.hκ]) (h0 ▸ hζ)

/-- **The local bounds**: near every point of `S^u × 𝕋_σ × {|z| < R₀}` the functions `φ_h`, `χ_h`
are defined, analytic and uniformly bounded for small `h`. -/
theorem inner_local (H : InnerFam g R₀ σ κ₁ C_E h₁ κ β₀ β₂ T) {ζ₀ θ₀ z₀ : ℂ}
    (hζ₀ : ζ₀ ∈ sectorU κ β₀ β₂) (hθ₀ : θ₀ ∈ strip σ) (hz₀ : z₀ ∈ ball (0 : ℂ) R₀) :
    ∃ r M : ℝ, 0 < r ∧ 0 ≤ M ∧ (∀ ζ ∈ ball ζ₀ r, ζ ∈ sectorU κ β₀ β₂ ∧ ζ ≠ 0 ∧
        ‖ζ₀‖ / 2 ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 2 * ‖ζ₀‖) ∧ (∀ θ ∈ ball θ₀ r, θ ∈ strip σ) ∧
      (∀ z ∈ ball z₀ r, z ∈ ball (0 : ℂ) R₀) ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ h < h₁ ∧ ∀ ζ ∈ ball ζ₀ r, ∀ θ ∈ ball θ₀ r, ∀ z ∈ ball z₀ r,
        h * ‖ζ‖ ≤ 1 / 2 ∧ I * (aSing : ℂ) + h * ζ ∈ Dout 2 κ₁ h ∧ ‖phiH (T h) h (ζ, θ, z)‖ ≤ M := by
  obtain ⟨hκ₁, hh₁, hCE, hβ₀, hβ₂, hκ, hT, -⟩ := H
  have hζne : ζ₀ ≠ 0 := fun h0 => zero_notMem_sectorU (by linarith) (h0 ▸ hζ₀)
  have hζ0 : 0 < ‖ζ₀‖ := norm_pos_iff.mpr hζne
  have hR : 0 < R₀ := pos_of_mem_ball hz₀
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.isOpen_iff.mp (isOpen_sectorU κ β₀ β₂) ζ₀ hζ₀
  obtain ⟨r₂, hr₂, hb₂⟩ := Metric.isOpen_iff.mp (isOpen_strip σ) θ₀ hθ₀
  obtain ⟨r₃, hr₃, hb₃⟩ := Metric.isOpen_iff.mp (isOpen_ball (x := (0 : ℂ)) (ε := R₀)) z₀ hz₀
  obtain ⟨r, hr⟩ : ∃ r, r = min (min r₁ (‖ζ₀‖ / 2)) (min r₂ r₃) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hrA : r ≤ r₁ := hr ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hrB : r ≤ ‖ζ₀‖ / 2 := hr ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hrC : r ≤ r₂ := hr ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hrD : r ≤ r₃ := hr ▸ (min_le_right _ _).trans (min_le_right _ _)
  have hζb : ∀ ζ ∈ ball ζ₀ r, ζ ∈ sectorU κ β₀ β₂ ∧ ζ ≠ 0 ∧ ‖ζ₀‖ / 2 ≤ ‖ζ‖ ∧
      ‖ζ‖ ≤ 2 * ‖ζ₀‖ := by
    intro ζ hζ
    have h1 : ‖ζ - ζ₀‖ < r := by rwa [mem_ball, dist_eq_norm] at hζ
    have h2 := norm_sub_norm_le ζ₀ ζ
    have h3 := norm_sub_norm_le ζ ζ₀
    rw [norm_sub_rev] at h2
    have h4 : ‖ζ₀‖ / 2 ≤ ‖ζ‖ := by linarith
    exact ⟨hb₁ (ball_subset_ball hrA hζ), norm_pos_iff.mp (by linarith), h4, by linarith⟩
  refine ⟨r, 4 * C_E * R₀ / (‖ζ₀‖ / 2) ^ 3, hr0, by positivity, hζb,
    fun θ hθ => hb₂ (ball_subset_ball hrC hθ), fun z hz => hb₃ (ball_subset_ball hrD hz), ?_⟩
  have hev : ∀ᶠ h : ℝ in 𝓝[>] 0, h < min h₁ (1 / (4 * ‖ζ₀‖)) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
  filter_upwards [hev, self_mem_nhdsWithin] with h hlt hh
  have hh : 0 < h := hh
  have hlt₁ : h < h₁ := hlt.trans_le (min_le_left _ _)
  refine ⟨hh, hlt₁, fun ζ hζ θ hθ z hz => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hζb ζ hζ
  have hs : h * ‖ζ‖ ≤ 1 / 2 := by
    have h5 := (hlt.trans_le (min_le_right _ _)).le
    rw [le_div_iff₀ (by positivity)] at h5
    have h6 : h * ‖ζ‖ ≤ h * (2 * ‖ζ₀‖) := mul_le_mul_of_nonneg_left h4 hh.le
    linarith
  have hu := innPt_mem_Dout hβ₀ hβ₂ hκ h1 hh hs
  refine ⟨hs, hu, ?_⟩
  refine (norm_phiH_le' (hT h hh hlt₁) hh (by positivity) hCE hu (hb₂ (ball_subset_ball hrC hθ))
    (hb₃ (ball_subset_ball hrD hz)) h2 hs).trans ?_
  gcongr

/-- **The limits**: `φ_h → φ` and `h² ∂_u T_h(ia + hζ, θ; z) → -4/ζ² + φ(ζ, θ, z)` on
`S^u × 𝕋_σ × {|z| < R₀}` (formula (11.2)). -/
theorem tendsto_phi (H : InnerFam g R₀ σ κ₁ C_E h₁ κ β₀ β₂ T) {ζ θ z : ℂ}
    (hζ : ζ ∈ sectorU κ β₀ β₂) (hθ : θ ∈ strip σ) (hz : z ∈ ball (0 : ℂ) R₀) :
    Tendsto (fun h : ℝ => phiH (T h) h (ζ, θ, z)) (𝓝[>] 0) (𝓝 (phiLim T (ζ, θ, z))) ∧
      Tendsto (fun h : ℝ => (h : ℂ) ^ 2
        * deriv (fun u => T h u θ z) (I * (aSing : ℂ) + h * ζ)) (𝓝[>] 0)
        (𝓝 (-4 / ζ ^ 2 + phiLim T (ζ, θ, z))) := by
  obtain ⟨L, hL⟩ := H.lim z hz θ hθ ζ hζ
  obtain ⟨r, M, hr, -, -, -, -, hev⟩ := H.inner_local hζ hθ hz
  have h1 := hL.sub (tendsto_Sinn (H.ne_zero hζ))
  have h2 : Tendsto (fun h : ℝ => phiH (T h) h (ζ, θ, z)) (𝓝[>] 0) (𝓝 (L - -4 / ζ ^ 2)) := by
    refine h1.congr' ?_
    filter_upwards [hev] with h hh
    obtain ⟨hh0, hlt, hall⟩ := hh
    obtain ⟨-, hu, -⟩ := hall ζ (mem_ball_self hr) θ (mem_ball_self hr) z (mem_ball_self hr)
    have h3 := (hasDerivAt_dirU (analyticAt_T3 (H.sol h hh0 hlt) hu hθ hz).differentiableAt).deriv
    change _ = (h : ℂ) ^ 2 * dirD (1, 0, 0) (T3 (T h)) (I * (aSing : ℂ) + h * ζ, θ, z) - Sinn h ζ
    rw [← h3]
    rfl
  have h4 : phiLim T (ζ, θ, z) = L - -4 / ζ ^ 2 := h2.limUnder_eq
  rw [h4]
  refine ⟨h2, ?_⟩
  rwa [add_sub_cancel]

/-- **`φ` is analytic in `(ζ, θ, z)`** on `S^u × 𝕋_σ × {|z| < R₀}`: Vitali's theorem in each
variable and Osgood's lemma. -/
theorem analyticAt_phi (H : InnerFam g R₀ σ κ₁ C_E h₁ κ β₀ β₂ T) {ζ₀ θ₀ z₀ : ℂ}
    (hζ₀ : ζ₀ ∈ sectorU κ β₀ β₂) (hθ₀ : θ₀ ∈ strip σ) (hz₀ : z₀ ∈ ball (0 : ℂ) R₀) :
    AnalyticAt ℂ (phiLim T) (ζ₀, θ₀, z₀) := by
  obtain ⟨r, M, hr, hM, hζb, hθb, hzb, hev⟩ := H.inner_local hζ₀ hθ₀ hz₀
  have hU : IsOpen (ball ζ₀ r ×ˢ ball θ₀ r ×ˢ ball z₀ r) :=
    isOpen_ball.prod (isOpen_ball.prod isOpen_ball)
  have han : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ ζ ∈ ball ζ₀ r, ∀ θ ∈ ball θ₀ r, ∀ z ∈ ball z₀ r,
      DifferentiableAt ℂ (phiH (T h) h) (ζ, θ, z) ∧ ‖phiH (T h) h (ζ, θ, z)‖ ≤ M := by
    filter_upwards [hev] with h hh ζ hζ θ hθ z hz
    obtain ⟨hh0, hlt, hall⟩ := hh
    obtain ⟨-, hu, hb⟩ := hall ζ hζ θ hθ z hz
    exact ⟨(analyticAt_phiH_chiH (H.sol h hh0 hlt) (mul_nonneg H.hκ₁.le hh0.le) hu (hθb θ hθ)
      (hzb z hz)).1.differentiableAt, hb⟩
  have hbd : ∀ p ∈ ball ζ₀ r ×ˢ ball θ₀ r ×ˢ ball z₀ r, ‖phiLim T p‖ ≤ M := by
    rintro ⟨ζ, θ, z⟩ ⟨hζ, hθ, hz⟩
    refine le_of_tendsto (H.tendsto_phi (hζb ζ hζ).1 (hθb θ hθ) (hzb z hz)).1.norm ?_
    filter_upwards [han] with h hh
    exact (hh ζ hζ θ hθ z hz).2
  refine osgood3_of_bounded hU hbd ?_ ?_ ?_ (ζ₀, θ₀, z₀)
    ⟨mem_ball_self hr, mem_ball_self hr, mem_ball_self hr⟩
  · rintro ⟨ζ, θ, z⟩ ⟨hζ, hθ, hz⟩
    refine (vitali_disc (F := fun h w => phiH (T h) h (w, θ, z)) (f := fun w => phiLim T (w, θ, z))
      (c := ζ₀) (R := r) hM ?_ fun w hw =>
        (H.tendsto_phi (hζb w hw).1 (hθb θ hθ) (hzb z hz)).1).1.differentiableAt
        (isOpen_ball.mem_nhds hζ)
    filter_upwards [han] with h hh
    exact ⟨fun w hw => (DifferentiableAt.comp (g := phiH (T h) h)
      (f := fun w : ℂ => ((w, θ, z) : ℂ × ℂ × ℂ)) w (hh w hw θ hθ z hz).1
      (differentiableAt_id.prodMk (differentiableAt_const _))).differentiableWithinAt,
      fun w hw => (hh w hw θ hθ z hz).2⟩
  · rintro ⟨ζ, θ, z⟩ ⟨hζ, hθ, hz⟩
    refine (vitali_disc (F := fun h w => phiH (T h) h (ζ, w, z)) (f := fun w => phiLim T (ζ, w, z))
      (c := θ₀) (R := r) hM ?_ fun w hw =>
        (H.tendsto_phi (hζb ζ hζ).1 (hθb w hw) (hzb z hz)).1).1.differentiableAt
        (isOpen_ball.mem_nhds hθ)
    filter_upwards [han] with h hh
    exact ⟨fun w hw => (DifferentiableAt.comp (g := phiH (T h) h)
      (f := fun w : ℂ => ((ζ, w, z) : ℂ × ℂ × ℂ)) w (hh ζ hζ w hw z hz).1
      ((differentiableAt_const _).prodMk
        (differentiableAt_id.prodMk (differentiableAt_const _)))).differentiableWithinAt,
      fun w hw => (hh ζ hζ w hw z hz).2⟩
  · rintro ⟨ζ, θ, z⟩ ⟨hζ, hθ, hz⟩
    refine (vitali_disc (F := fun h w => phiH (T h) h (ζ, θ, w)) (f := fun w => phiLim T (ζ, θ, w))
      (c := z₀) (R := r) hM ?_ fun w hw =>
        (H.tendsto_phi (hζb ζ hζ).1 (hθb θ hθ) (hzb w hw)).1).1.differentiableAt
        (isOpen_ball.mem_nhds hz)
    filter_upwards [han] with h hh
    exact ⟨fun w hw => (DifferentiableAt.comp (g := phiH (T h) h)
      (f := fun w : ℂ => ((ζ, θ, w) : ℂ × ℂ × ℂ)) w (hh ζ hζ θ hθ w hw).1
      ((differentiableAt_const _).prodMk
        ((differentiableAt_const _).prodMk differentiableAt_id))).differentiableWithinAt,
      fun w hw => (hh ζ hζ θ hθ w hw).2⟩

/-- `φ` is `2π`-periodic in `θ`. -/
theorem periodic_phi (H : InnerFam g R₀ σ κ₁ C_E h₁ κ β₀ β₂ T) {ζ θ z : ℂ}
    (hζ : ζ ∈ sectorU κ β₀ β₂) (hθ : θ ∈ strip σ) (hz : z ∈ ball (0 : ℂ) R₀) :
    phiLim T (ζ, θ + 2 * π, z) = phiLim T (ζ, θ, z) := by
  have hθ' : θ + 2 * π ∈ strip σ := by
    change |(θ + 2 * π).im| < σ
    have e : (θ + 2 * (π : ℂ)).im = θ.im := by simp
    rw [e]
    exact hθ
  obtain ⟨r, M, hr, -, -, -, -, hev⟩ := H.inner_local hζ hθ hz
  refine add_left_cancel (tendsto_nhds_unique (H.tendsto_phi hζ hθ' hz).2
    ((H.tendsto_phi hζ hθ hz).2.congr' ?_))
  filter_upwards [hev] with h hh
  obtain ⟨hh0, hlt, hall⟩ := hh
  obtain ⟨-, hu, -⟩ := hall ζ (mem_ball_self hr) θ (mem_ball_self hr) z (mem_ball_self hr)
  congr 1
  refine Filter.EventuallyEq.deriv_eq ?_
  have hopen : Dloc 1 ∪ Dout 2 κ₁ h ∈ 𝓝 (I * (aSing : ℂ) + h * ζ) :=
    isOpen_D.mem_nhds (Or.inr hu)
  filter_upwards [hopen] with u hu'
  exact ((H.sol h hh0 hlt).periodic u hu' θ hθ z (ball_subset_ball (by linarith) hz)).symm

/-- **The bound (11.3)**: `|φ(ζ, θ, z)| ≤ C₀ |z| |ζ|^{-3}`, `C₀ = 4 C_E/π³`. -/
theorem norm_phi_le (H : InnerFam g R₀ σ κ₁ C_E h₁ κ β₀ β₂ T) {ζ θ z : ℂ}
    (hζ : ζ ∈ sectorU κ β₀ β₂) (hθ : θ ∈ strip σ) (hz : z ∈ ball (0 : ℂ) R₀) :
    ‖phiLim T (ζ, θ, z)‖ ≤ 4 * C_E / π ^ 3 * ‖z‖ * ‖ζ‖⁻¹ ^ 3 := by
  have hζ0 : 0 < ‖ζ‖ := norm_pos_iff.mpr (H.ne_zero hζ)
  have ha1 : 1 ≤ aSing := one_le_aSing
  have hCE := H.hCE
  obtain ⟨r, M, hr, -, -, -, -, hev⟩ := H.inner_local hζ hθ hz
  have h1 : Tendsto (fun h : ℝ => 4 * C_E * ‖z‖ / (‖ζ‖ * (2 * aSing - h * ‖ζ‖)) ^ 3) (𝓝[>] 0)
      (𝓝 (4 * C_E * ‖z‖ / (‖ζ‖ * (2 * aSing - 0 * ‖ζ‖)) ^ 3)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds (ContinuousAt.tendsto (f := fun h : ℝ =>
      4 * C_E * ‖z‖ / (‖ζ‖ * (2 * aSing - h * ‖ζ‖)) ^ 3) ?_)
    refine continuousAt_const.div (by fun_prop) ?_
    have : 0 < ‖ζ‖ * (2 * aSing - 0 * ‖ζ‖) := by
      rw [zero_mul, sub_zero]
      positivity
    positivity
  have h2 := le_of_tendsto_of_tendsto (H.tendsto_phi hζ hθ hz).1.norm h1 (by
    filter_upwards [hev] with h hh
    obtain ⟨hh0, hlt, hall⟩ := hh
    obtain ⟨hs, hu, -⟩ := hall ζ (mem_ball_self hr) θ (mem_ball_self hr) z (mem_ball_self hr)
    exact norm_phiH_le (H.sol h hh0 hlt) hh0 (mul_nonneg H.hκ₁.le hh0.le) H.hCE hu hθ hz
      (H.ne_zero hζ) hs)
  refine h2.trans (le_of_eq ?_)
  have h2a : 2 * aSing = π := by
    unfold aSing
    ring
  rw [zero_mul, sub_zero, h2a]
  have hπ := Real.pi_pos
  field_simp

/-- **Equation (11.4)**: `(∂_θ + ∂_ζ) φ = ∂_ζ(ζ² φ²/8) + 4 z g(θ)/ζ³`. -/
theorem eq_11_4 (H : InnerFam g R₀ σ κ₁ C_E h₁ κ β₀ β₂ T) {ζ₀ θ₀ z₀ : ℂ}
    (hζ₀ : ζ₀ ∈ sectorU κ β₀ β₂) (hθ₀ : θ₀ ∈ strip σ) (hz₀ : z₀ ∈ ball (0 : ℂ) R₀) :
    deriv (fun θ' => phiLim T (ζ₀, θ', z₀)) θ₀ + deriv (fun ζ' => phiLim T (ζ', θ₀, z₀)) ζ₀
      = deriv (fun ζ' => ζ' ^ 2 * phiLim T (ζ', θ₀, z₀) ^ 2 / 8) ζ₀
        + 4 * z₀ * g.evalC θ₀ / ζ₀ ^ 3 := by
  obtain ⟨r, M, hr, hM, hζb, hθb, hzb, hev⟩ := H.inner_local hζ₀ hθ₀ hz₀
  have hm : θ₀ ∈ ball θ₀ r := mem_ball_self hr
  have hmz : z₀ ∈ ball z₀ r := mem_ball_self hr
  have hmζ : ζ₀ ∈ ball ζ₀ r := mem_ball_self hr
  have hζ₀0 : 0 < ‖ζ₀‖ := norm_pos_iff.mpr (H.ne_zero hζ₀)
  -- the derivative in `θ`
  have hd1 := (vitali_disc (F := fun h w => phiH (T h) h (ζ₀, w, z₀))
    (f := fun w => phiLim T (ζ₀, w, z₀)) (c := θ₀) (R := r) hM (by
      filter_upwards [hev] with h hh
      obtain ⟨hh0, hlt, hall⟩ := hh
      refine ⟨fun w hw => ?_, fun w hw => (hall ζ₀ hmζ w hw z₀ hmz).2.2⟩
      obtain ⟨D, hD, -⟩ := hasDerivAt_phiH_chiH (H.sol h hh0 hlt) (hall ζ₀ hmζ w hw z₀ hmz).2.1
        (hθb w hw) hz₀
      exact hD.differentiableAt.differentiableWithinAt)
    fun w hw => (H.tendsto_phi hζ₀ (hθb w hw) hz₀).1).2 θ₀ hm
  -- the derivative of `χ_h` in `ζ`
  obtain ⟨X, hX⟩ : ∃ X : ℂ → ℂ, X = fun w => z₀ * g.evalC θ₀ * (-4 / w ^ 2) / 2
      - phiLim T (w, θ₀, z₀) - phiLim T (w, θ₀, z₀) ^ 2 / (2 * (-4 / w ^ 2)) := ⟨_, rfl⟩
  obtain ⟨M', hM'⟩ : ∃ M', M' = ‖z₀ * g.evalC θ₀‖ * (16 / (‖ζ₀‖ / 2) ^ 2) / 2 + M
    + M ^ 2 * (2 * ‖ζ₀‖) ^ 2 / 2 := ⟨_, rfl⟩
  have hd2 := (vitali_disc (F := fun h w => chiH (T h) h (w, θ₀, z₀)) (f := X) (c := ζ₀) (R := r)
    (C := M') (by rw [hM']; positivity) (by
      filter_upwards [hev] with h hh
      obtain ⟨hh0, hlt, hall⟩ := hh
      refine ⟨fun w hw => ?_, fun w hw => ?_⟩
      · obtain ⟨D, -, hD⟩ := hasDerivAt_phiH_chiH (H.sol h hh0 hlt) (hall w hw θ₀ hm z₀ hmz).2.1
          hθ₀ hz₀
        exact hD.differentiableAt.differentiableWithinAt
      · obtain ⟨hs, hu, hb⟩ := hall w hw θ₀ hm z₀ hmz
        obtain ⟨-, hw0, hw1, hw2⟩ := hζb w hw
        obtain ⟨-, hS1, hS2⟩ := Sinn_bounds hh0 hw0 hs
        rw [chiH_eq (H.sol h hh0 hlt) hh0 (mul_nonneg H.hκ₁.le hh0.le) hu hθ₀ hz₀, hM']
        refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
          (add_le_add ?_ hb)) ?_)
        · rw [norm_div, norm_mul, Complex.norm_ofNat]
          have h5 : ‖Sinn h w‖ ≤ 16 / (‖ζ₀‖ / 2) ^ 2 := hS1.trans (by gcongr)
          gcongr
        · have e : phiH (T h) h (w, θ₀, z₀) ^ 2 / (2 * Sinn h w)
              = phiH (T h) h (w, θ₀, z₀) ^ 2 * (Sinn h w)⁻¹ / 2 := by
            rw [div_eq_mul_inv, mul_inv]
            ring
          rw [e, norm_div, norm_mul, norm_pow, Complex.norm_ofNat]
          have h5 : ‖(Sinn h w)⁻¹‖ ≤ (2 * ‖ζ₀‖) ^ 2 := hS2.trans (by gcongr)
          gcongr)
    (fun w hw => by
      obtain ⟨hw, hw0, -, -⟩ := hζb w hw
      have h1 := (H.tendsto_phi hw hθ₀ hz₀).1
      have h2 := tendsto_Sinn hw0
      have hne4 : (-4 : ℂ) / w ^ 2 ≠ 0 := div_ne_zero (by norm_num) (pow_ne_zero 2 hw0)
      have h3 := (((h2.const_mul (z₀ * g.evalC θ₀)).div_const 2).sub h1).sub
        ((h1.pow 2).div (h2.const_mul 2) (mul_ne_zero two_ne_zero hne4))
      rw [hX]
      refine h3.congr' ?_
      obtain ⟨r', M₁, hr', -, -, -, -, hev'⟩ := H.inner_local hw hθ₀ hz₀
      filter_upwards [hev'] with h hh
      obtain ⟨hh0, hlt, hall⟩ := hh
      obtain ⟨-, hu, -⟩ := hall w (mem_ball_self hr') θ₀ (mem_ball_self hr') z₀
        (mem_ball_self hr')
      exact (chiH_eq (H.sol h hh0 hlt) hh0 (mul_nonneg H.hκ₁.le hh0.le) hu hθ₀ hz₀).symm)).2 ζ₀ hmζ
  -- the two derivatives are equal
  have hd3 : deriv (fun w => phiLim T (ζ₀, w, z₀)) θ₀ = deriv X ζ₀ := by
    refine tendsto_nhds_unique hd1 (hd2.congr' ?_)
    filter_upwards [hev] with h hh
    obtain ⟨hh0, hlt, hall⟩ := hh
    obtain ⟨D, hD1, hD2⟩ := hasDerivAt_phiH_chiH (H.sol h hh0 hlt) (hall ζ₀ hmζ θ₀ hm z₀ hmz).2.1
      hθ₀ hz₀
    rw [hD1.deriv, hD2.deriv]
  -- the derivative of `X`
  have hφd : HasDerivAt (fun w => phiLim T (w, θ₀, z₀))
      (deriv (fun w => phiLim T (w, θ₀, z₀)) ζ₀) ζ₀ :=
    (DifferentiableAt.comp (g := phiLim T) (f := fun w : ℂ => ((w, θ₀, z₀) : ℂ × ℂ × ℂ)) ζ₀
      (H.analyticAt_phi hζ₀ hθ₀ hz₀).differentiableAt
      (differentiableAt_id.prodMk (differentiableAt_const _))).hasDerivAt
  have hN : HasDerivAt (fun w => w ^ 2 * phiLim T (w, θ₀, z₀) ^ 2 / 8)
      (deriv (fun w => w ^ 2 * phiLim T (w, θ₀, z₀) ^ 2 / 8) ζ₀) ζ₀ :=
    (((differentiableAt_id.pow 2).mul (hφd.differentiableAt.pow 2)).div_const 8).hasDerivAt
  have hQ : HasDerivAt (fun w : ℂ => -2 * (z₀ * g.evalC θ₀) * (w ^ 2)⁻¹)
      (-2 * (z₀ * g.evalC θ₀) * (-(((2 : ℕ) : ℂ) * ζ₀ ^ (2 - 1)) / (ζ₀ ^ 2) ^ 2)) ζ₀ :=
    ((hasDerivAt_pow 2 ζ₀).inv (pow_ne_zero 2 (H.ne_zero hζ₀))).const_mul _
  have hXe : X =ᶠ[𝓝 ζ₀] fun w => -2 * (z₀ * g.evalC θ₀) * (w ^ 2)⁻¹ - phiLim T (w, θ₀, z₀)
      + w ^ 2 * phiLim T (w, θ₀, z₀) ^ 2 / 8 := by
    filter_upwards [isOpen_ball.mem_nhds hmζ] with w hw
    have hw0 := (hζb w hw).2.1
    rw [hX]
    field_simp
    ring
  rw [hd3, hXe.deriv_eq, ((hQ.fun_sub hφd).fun_add hN).deriv]
  have hζne := H.ne_zero hζ₀
  push_cast
  field_simp
  ring

end InnerFam

end Separatrix.Dynamics
