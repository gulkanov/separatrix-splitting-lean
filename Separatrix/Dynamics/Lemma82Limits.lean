module

public import Separatrix.Dynamics.UhHolo
public import Separatrix.Dynamics.E2Limit
public import Separatrix.Dynamics.Section8Assembly

/-!
# Lemma 8.2 for the solution of (E1): the first Stokes constant, given (E2)

Everything here is proved under one hypothesis, statement (E2)
(`E2Statement`), which enters only through the existence of the limit `𝓙(x, θ; z)` of (8.6).

* `norm_Jlim_le`: **Lemma 8.2, item 1**, `|𝓙(x, θ; z)| ≤ C₈ e^{-x}`.
* `chiStokes`: **the first Stokes constant** `χ[zg] = lim_{x → +∞} i e^x 𝓙^{[1]}(x; z)`
  (formula (8.8), Definition 8.4).
* `chiStokes_spec`: the limit exists and `U_h(zg) → χ[zg]` as `h → 0` for every `z`.
* `lemma_8_2_TSol`: **Lemma 8.2, items 2-4**: `χ[zg]` is analytic in `z`, `U_h(zg) → χ[zg]` locally
  uniformly and all Taylor coefficients at zero converge.
* `Xh_tendsto_TSol`: **Lemma 8.2, item 3**, `𝒳_h → χ[zg]` locally uniformly.
* `chiStokes_entire`: **Corollary 8.3**, `z ↦ χ[zg]` is entire; `chiStokes_zero`: `χ[0] = 0`.

The analyticity of `𝒳_h` in `z` (item 3) is not proved: `𝒳_h` is built from the change of the
angle of Lemma 7.2, which enters through an existence statement. It is not needed, because Vitali's
theorem is applied to `U_h(zg)`, which is analytic in `z` directly, and `|U_h - 𝒳_h| ≤ C₈ h`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric MeasureTheory Separatrix.Borel Separatrix.Laplace
open scoped Real Nat Interval

/-- **The first Stokes constant** `χ[zg] = lim_{x → +∞} i e^x 𝓙^{[1]}(x; z)` (formula (8.8)). -/
def chiStokes (g : TrigPoly) (z : ℂ) : ℂ :=
  limUnder atTop fun x : ℝ => I * (Real.exp x : ℂ) * fcoeff (fun θ => Jlim g x θ z) 1

/-- **Lemma 8.2, item 1**, the consequence for the limit: `|𝓙(x, θ; z)| ≤ C₈ e^{-x}` for
`x ≥ κ₆`, `|z| < R₀`, `|Im θ| < (ρ - 3ς)/2`. -/
theorem norm_Jlim_le (hE2 : E2Statement) {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly}
    (hg : g.MeanZero) {σ : ℝ} (hσ : 0 < σ) {ρ ς : ℝ} (hρσ : ρ < σ / 2) (hς : 0 < ς)
    (hςρ : 4 * ς < ρ) :
    ∃ κ₆ C₈ : ℝ, 0 < κ₆ ∧ 0 ≤ C₈ ∧ ∀ x : ℝ, κ₆ ≤ x → ∀ z ∈ ball (0 : ℂ) R₀, ∀ θ : ℂ,
      |θ.im| < (ρ - 3 * ς) / 2 → ‖Jlim g x θ z‖ ≤ C₈ * Real.exp (-x) := by
  have ha0 : 0 < aSing := by linarith [one_le_aSing]
  obtain ⟨κA, h₁, C₈, hκA, hh₁, hC₈, happ⟩ := Uh_approx_TSol hR₀ hg hσ hρσ hς hςρ
  obtain ⟨κJ, hκJ, hJ⟩ := tendsto_Jlim hE2 hR₀ hg hσ
  refine ⟨max κA (κJ + 1), C₈, lt_of_lt_of_le hκA (le_max_left _ _), hC₈, ?_⟩
  intro x hx z hz θ hθ
  have hxA : κA ≤ x := (le_max_left _ _).trans hx
  have hxJ : κJ < x := by linarith [(le_max_right κA (κJ + 1)).trans hx]
  have hx0 : 0 < x := by linarith
  have h1 := hJ z hz θ (by change |θ.im| < σ; linarith) x hxJ
  refine le_of_tendsto h1.norm ?_
  have hev : ∀ᶠ h : ℝ in 𝓝[>] 0, h < min h₁ (aSing / x) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
  filter_upwards [hev, self_mem_nhdsWithin] with h hlt hh
  have hxh : x * h ≤ aSing := by
    have h2 := (hlt.trans_le (min_le_right _ _)).le
    rw [le_div_iff₀ hx0] at h2
    linarith
  exact ((happ h hh (hlt.trans_le (min_le_left _ _)) z (mem_ball_zero_iff.mp hz).le).2 x hxA
    hxh).1 θ hθ

/-- **The passage to the limit `h → 0` under the integral over `θ`**: the first Fourier
coefficient of `h² ∂_u 𝒟(i(a - xh), ·; z)` converges to `𝓙^{[1]}(x; z)`. -/
theorem tendsto_fcoeff_Jlim (hE2 : E2Statement) {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly}
    (hg : g.MeanZero) :
    ∃ κ₆ : ℝ, 0 < κ₆ ∧ ∀ x : ℝ, κ₆ ≤ x → ∀ z ∈ ball (0 : ℂ) R₀,
      Tendsto (fun h : ℝ => fcoeff (fun θ => (h : ℂ) ^ 2
        * partU (DS g h z) (((aSing - x * h : ℝ) : ℂ) * I, θ)) 1) (𝓝[>] 0)
        (𝓝 (fcoeff (fun θ => Jlim g x θ z) 1)) := by
  have ha0 : 0 < aSing := by linarith [one_le_aSing]
  obtain ⟨κA, h₁, C₈, hκA, hh₁, hC₈, happ⟩ := Uh_approx_TSol hR₀ hg one_pos
    (ρ := 1 / 4) (ς := 1 / 32) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨κJ, hκJ, hJ⟩ := tendsto_Jlim hE2 hR₀ hg one_pos
  obtain ⟨κ₁, h₂, C_E, hκ₁1, hh₂, -, -, hsol⟩ :=
    E1_exists hR₀ hg one_pos (one_pos : (0 : ℝ) < 1) (one_lt_two : (1 : ℝ) < 2)
  refine ⟨max κA (max (κJ + 1) (κ₁ + 1)), lt_of_lt_of_le hκA (le_max_left _ _), ?_⟩
  intro x hx z hz
  have hxA : κA ≤ x := (le_max_left _ _).trans hx
  have hx' := (le_max_right _ _).trans hx
  have hxJ : κJ < x := by linarith [(le_max_left (κJ + 1) (κ₁ + 1)).trans hx']
  have hx1 : κ₁ < x := by linarith [(le_max_right (κJ + 1) (κ₁ + 1)).trans hx']
  have hx0 : 0 < x := by linarith
  have hzR := mem_ball_zero_iff.mp hz
  have hev : ∀ᶠ h : ℝ in 𝓝[>] 0, h < min (min h₁ h₂) (aSing / x) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
  have hxh : ∀ h : ℝ, h < min (min h₁ h₂) (aSing / x) → x * h < aSing := fun h hlt => by
    have h2 := hlt.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ hx0] at h2
    linarith
  unfold fcoeff
  refine Tendsto.const_mul _ (intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => C₈ * Real.exp (-x)) ?_ ?_ intervalIntegrable_const ?_)
  · filter_upwards [hev, self_mem_nhdsWithin] with h hlt hh
    have hh : 0 < h := hh
    have hy : |aSing - x * h| < aSing - κ₁ * h := by
      rw [abs_of_nonneg (by linarith [hxh h hlt])]
      have h2 : κ₁ * h < x * h := mul_lt_mul_of_pos_right hx1 hh
      linarith
    have h3 := partU_DS_holo (hsol h hh ((hlt.trans_le (min_le_left _ _)).trans_le
      (min_le_right _ _))) two_pos (by linarith : ‖z‖ < R₀ + 1) hy
    have h4 : Continuous fun t : ℝ =>
        partU (DS g h z) (((aSing - x * h : ℝ) : ℂ) * I, (t : ℂ)) :=
      h3.continuousOn.comp_continuous continuous_ofReal fun t => by simp
    exact ((continuous_const.mul h4).mul (by fun_prop)).aestronglyMeasurable
  · filter_upwards [hev, self_mem_nhdsWithin] with h hlt hh
    refine Eventually.of_forall fun t _ => ?_
    have h2 := ((happ h hh ((hlt.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)) z
      hzR.le).2 x hxA (hxh h hlt).le).1 (t : ℂ) (by rw [Complex.ofReal_im, abs_zero]; norm_num)
    have h5 : ‖cexp (-(I * ((1 : ℤ) : ℂ) * t))‖ = 1 := by
      rw [show -(I * ((1 : ℤ) : ℂ) * (t : ℂ)) = ((-t : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, h5, mul_one]
    exact h2
  · refine Eventually.of_forall fun t _ => ?_
    exact (hJ z hz (t : ℂ) (by change |((t : ℂ)).im| < 1; simp) x hxJ).mul_const _

/-- **Lemma 8.2, items 2 and 3 at a point `z`, given (E2)**: the limit (8.8) exists and
`U_h(zg) → χ[zg]` as `h → 0+`. -/
theorem chiStokes_spec (hE2 : E2Statement) {g : TrigPoly} (hg : g.MeanZero) (z : ℂ) :
    Tendsto (fun x : ℝ => I * (Real.exp x : ℂ) * fcoeff (fun θ => Jlim g x θ z) 1) atTop
        (𝓝 (chiStokes g z)) ∧
      Tendsto (fun h : ℝ => Uh g h z) (𝓝[>] 0) (𝓝 (chiStokes g z)) := by
  have ha0 : 0 < aSing := by linarith [one_le_aSing]
  have hR₀ : 0 < ‖z‖ + 1 := by positivity
  have hz : z ∈ ball (0 : ℂ) (‖z‖ + 1) := by
    rw [mem_ball_zero_iff]
    linarith
  obtain ⟨κA, h₁, C₈, hκA, hh₁, hC₈, happ⟩ := Uh_approx_TSol hR₀ hg one_pos
    (ρ := 1 / 4) (ς := 1 / 32) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨κJ, hκJ, hJ⟩ := tendsto_fcoeff_Jlim hE2 hR₀ hg
  have key : ∀ x : ℝ, max κA κJ ≤ x → ∀ ε > 0, ∀ᶠ h : ℝ in 𝓝[>] 0,
      ‖Uh g h z - I * (Real.exp x : ℂ) * fcoeff (fun θ => Jlim g x θ z) 1‖ ≤ C₈ / x + ε := by
    intro x hx ε hε
    have hxA : κA ≤ x := (le_max_left _ _).trans hx
    have hx0 : 0 < x := by linarith
    have h1 := (hJ x ((le_max_right _ _).trans hx) z hz).const_mul (I * (Real.exp x : ℂ))
    have h2 := (Metric.tendsto_nhds.mp h1) (ε / 2) (by positivity)
    have hev : ∀ᶠ h : ℝ in 𝓝[>] 0, h < min (min h₁ (aSing / x)) (ε / (2 * (C₈ + 1))) :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
    filter_upwards [h2, hev, self_mem_nhdsWithin] with h h3 hlt hh
    have hh : 0 < h := hh
    have hlA := hlt.trans_le (min_le_left _ _)
    have hxh : x * h ≤ aSing := by
      have h4 := (hlA.trans_le (min_le_right _ _)).le
      rw [le_div_iff₀ hx0] at h4
      linarith
    have hhε : C₈ * h ≤ ε / 2 := by
      have h4 := (hlt.trans_le (min_le_right _ _)).le
      rw [le_div_iff₀ (by positivity)] at h4
      linarith
    have h5 := ((happ h hh (hlA.trans_le (min_le_left _ _)) z (by linarith)).2 x hxA hxh).2
    rw [dist_eq_norm] at h3
    refine (norm_sub_le_norm_sub_add_norm_sub _ (I * (Real.exp x : ℂ) * fcoeff (fun θ =>
      (h : ℂ) ^ 2 * partU (DS g h z) (((aSing - x * h : ℝ) : ℂ) * I, θ)) 1) _).trans ?_
    have e : C₈ * (h + 1 / x) = C₈ * h + C₈ / x := by ring
    rw [e] at h5
    linarith
  obtain ⟨c, hc1, hc2⟩ := stokes_double_limit (l := 𝓝[>] (0 : ℝ)) (lt_of_lt_of_le hκA
    (le_max_left κA κJ)) key
  have hc : chiStokes g z = c := hc1.limUnder_eq
  rw [hc]
  exact ⟨hc1, hc2⟩

/-- **Lemma 8.2, items 2-4, for the solution of (E1), given (E2)**: `χ[zg]` is analytic on
`|z| < R₀`, `U_h(zg) → χ[zg]` locally uniformly there, and all Taylor coefficients of `U_h(zg)` at
zero converge to those of `χ[zg]`. -/
theorem lemma_8_2_TSol (hE2 : E2Statement) {g : TrigPoly} (hg : g.MeanZero) {R₀ : ℝ}
    (hR₀ : 0 < R₀) :
    DifferentiableOn ℂ (chiStokes g) (ball 0 R₀) ∧
      TendstoLocallyUniformlyOn (fun h : ℝ => Uh g h) (chiStokes g) (𝓝[>] 0) (ball 0 R₀) ∧
      (∀ᶠ h in 𝓝[>] (0 : ℝ), DifferentiableOn ℂ (Uh g h) (ball 0 R₀)) ∧
      ∀ k : ℕ, Tendsto (fun h : ℝ => iteratedDeriv k (Uh g h) 0 / (k ! : ℂ)) (𝓝[>] 0)
        (𝓝 (iteratedDeriv k (chiStokes g) 0 / (k ! : ℂ))) := by
  classical
  obtain ⟨κA, h₁, C₈, -, hh₁, hC₈, happ⟩ := Uh_approx_TSol hR₀ hg one_pos
    (ρ := 1 / 4) (ς := 1 / 32) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨h₂, hh₂, hhol⟩ := Uh_holo_TSol hR₀ hg
  have hsub : ball (0 : ℂ) R₀ ⊆ ball 0 (R₀ + 1) := ball_subset_ball (by linarith)
  have hevh : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ h < min h₁ h₂ := by
    have hev : ∀ᶠ h : ℝ in 𝓝[>] 0, h < min h₁ h₂ :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
    filter_upwards [hev, self_mem_nhdsWithin] with h hlt hh
    exact ⟨hh, hlt⟩
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℂ → ℂ, F = fun h z =>
    if 0 < h ∧ h < min h₁ h₂ then Uh g h z else 0 := ⟨_, rfl⟩
  have hFU : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ z, F h z = Uh g h z := by
    filter_upwards [hevh] with h hh z
    simp only [hF, hh, and_self, ite_true]
  obtain ⟨hunif, hdiff⟩ := vitali_ball (l := 𝓝[>] (0 : ℝ)) (F := F) (f := chiStokes g) (R := R₀)
    (C := C₈) (fun h => by
      by_cases hh : 0 < h ∧ h < min h₁ h₂
      · have e : F h = Uh g h := by
          funext z
          simp only [hF, hh, and_self, ite_true]
        rw [e]
        exact (hhol h hh.1 (hh.2.trans_le (min_le_right _ _))).1.mono hsub
      · have e : F h = fun _ => 0 := by
          funext z
          simp only [hF, hh, ite_false]
        rw [e]
        exact differentiableOn_const _) (fun h z hz => by
      by_cases hh : 0 < h ∧ h < min h₁ h₂
      · simp only [hF, hh, and_self, ite_true]
        exact (happ h hh.1 (hh.2.trans_le (min_le_left _ _)) z (mem_ball_zero_iff.mp hz).le).1
      · simp only [hF, hh, ite_false, norm_zero]
        exact hC₈) (fun z _ => (chiStokes_spec hE2 hg z).2.congr' (by
      filter_upwards [hFU] with h hh
      exact (hh z).symm))
  have hloc : TendstoLocallyUniformlyOn (fun h : ℝ => Uh g h) (chiStokes g) (𝓝[>] 0)
      (ball 0 R₀) := by
    refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun x hx => ?_
    have hx' : ‖x‖ < R₀ := mem_ball_zero_iff.mp hx
    have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
    refine ⟨closedBall 0 ((‖x‖ + R₀) / 2), ?_, (hunif _ (by linarith) (by linarith)).congr ?_⟩
    · apply mem_nhdsWithin_of_mem_nhds
      refine Filter.mem_of_superset (isOpen_ball.mem_nhds ?_) ball_subset_closedBall
      rw [mem_ball_zero_iff]
      linarith
    · filter_upwards [hFU] with h hh z _
      exact hh z
  have hUd : ∀ᶠ h in 𝓝[>] (0 : ℝ), DifferentiableOn ℂ (Uh g h) (ball 0 R₀) := by
    filter_upwards [hevh] with h hh
    exact (hhol h hh.1 (hh.2.trans_le (min_le_right _ _))).1.mono hsub
  exact ⟨hdiff, hloc, hUd, (lemma_8_2_item4_limit (C := 0) hR₀ hloc hUd (by
    refine Eventually.of_forall fun h z _ => ?_
    simp)).2⟩

/-- If `U_h → χ` locally uniformly and `|X_h - U_h| ≤ C h`, then `X_h → χ` locally uniformly. -/
theorem tendstoLocallyUniformlyOn_of_norm_sub_le {U X : ℝ → ℂ → ℂ} {χ : ℂ → ℂ} {s : Set ℂ} {C : ℝ}
    (hU : TendstoLocallyUniformlyOn U χ (𝓝[>] 0) s)
    (hUX : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ z ∈ s, ‖X h z - U h z‖ ≤ C * h) :
    TendstoLocallyUniformlyOn X χ (𝓝[>] 0) s := by
  have hD : TendstoUniformlyOn (fun h z => X h z - U h z) (fun _ => 0) (𝓝[>] 0) s := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hCh : Tendsto (fun h : ℝ => |C| * h) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using h0.const_mul |C|
    filter_upwards [hUX, hCh.eventually (gt_mem_nhds hε), self_mem_nhdsWithin] with h hh hlt hpos
    intro z hz
    rw [dist_comm, dist_eq_norm, sub_zero]
    have hpos' : 0 < h := hpos
    calc ‖X h z - U h z‖ ≤ C * h := hh z hz
      _ ≤ |C| * h := by gcongr; exact le_abs_self C
      _ < ε := hlt
  have hsum := hU.add hD.tendstoLocallyUniformlyOn
  have e1 : (U + fun h z => X h z - U h z) = X := by
    funext h z
    simp only [Pi.add_apply]
    ring
  have e2 : (χ + fun _ => (0 : ℂ)) = χ := by
    funext z
    simp only [Pi.add_apply, add_zero]
  rwa [e1, e2] at hsum

/-- **Lemma 8.2, item 3, for the solution of (E1), given (E2)**: for the change of the angle
`a_{h, z}` of Lemma 7.2 the functions `𝒳_h(z)` are bounded by `C₈` and `𝒳_h → χ[zg]` locally
uniformly on `|z| < R₀`. -/
theorem Xh_tendsto_TSol (hE2 : E2Statement) {g : TrigPoly} (hg : g.MeanZero) {R₀ : ℝ}
    (hR₀ : 0 < R₀) {σ : ℝ} (hσ : 0 < σ) {ρ ς : ℝ} (hρσ : ρ < σ / 2) (hς : 0 < ς)
    (hςρ : 4 * ς < ρ) :
    ∃ (κ₀ K h₁ C₈ : ℝ) (a : ℝ → ℂ → ℝ → ℂ → ℂ), 0 < h₁ ∧
      (∀ h : ℝ, 0 < h → h < h₁ → ∀ z : ℂ, ‖z‖ ≤ R₀ → ‖Xh g h z (a h z)‖ ≤ C₈ ∧
        ∃ W₀ H₀ : ℝ → ℂ,
          OneAngle g h z (aSing - κ₀ * h) (ρ - 3 * ς) (ρ - ς) K (a h z) W₀ H₀) ∧
      TendstoLocallyUniformlyOn (fun h z => Xh g h z (a h z)) (chiStokes g) (𝓝[>] 0)
        (ball 0 R₀) := by
  obtain ⟨κ₀, K, κ₆, h₁, C₈, AE, κ₂, C_E, -, hh₁, -, -, -, -, -, hmain⟩ :=
    lemma_8_2_core_TSol hR₀ hg hσ hρσ hς hςρ
  have hex : ∀ (h : ℝ) (z : ℂ), ∃ a : ℝ → ℂ → ℂ, 0 < h → h < h₁ → ‖z‖ ≤ R₀ →
      ‖Xh g h z a‖ ≤ C₈ ∧ ‖Uh g h z - Xh g h z a‖ ≤ C₈ * h ∧ ∃ W₀ H₀ : ℝ → ℂ,
        OneAngle g h z (aSing - κ₀ * h) (ρ - 3 * ς) (ρ - ς) K a W₀ H₀ := by
    intro h z
    by_cases hc : 0 < h ∧ h < h₁ ∧ ‖z‖ ≤ R₀
    · obtain ⟨a, W₀, H₀, hA, -, hX, hUX, -⟩ := (hmain h hc.1 hc.2.1).2.2 z hc.2.2
      exact ⟨a, fun _ _ _ => ⟨hX, hUX, W₀, H₀, hA⟩⟩
    · exact ⟨fun _ _ => 0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hc⟩
  choose a ha using hex
  refine ⟨κ₀, K, h₁, C₈, a, hh₁, fun h hh hlt z hz =>
    ⟨(ha h z hh hlt hz).1, (ha h z hh hlt hz).2.2⟩, ?_⟩
  refine tendstoLocallyUniformlyOn_of_norm_sub_le (C := C₈) (lemma_8_2_TSol hE2 hg hR₀).2.1 ?_
  have hev : ∀ᶠ h : ℝ in 𝓝[>] 0, h < h₁ := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hh₁)
  filter_upwards [hev, self_mem_nhdsWithin] with h hlt hh z hz
  rw [norm_sub_rev]
  exact (ha h z hh hlt (mem_ball_zero_iff.mp hz).le).2.1

/-- **Corollary 8.3**: the function `z ↦ χ[zg]` is entire (given (E2)). -/
theorem chiStokes_entire (hE2 : E2Statement) {g : TrigPoly} (hg : g.MeanZero) :
    Differentiable ℂ (chiStokes g) := fun z =>
  (lemma_8_2_TSol hE2 hg (R₀ := ‖z‖ + 1) (by positivity)).1.differentiableAt
    (isOpen_ball.mem_nhds (by
      rw [mem_ball_zero_iff]
      linarith))

/-- `χ[0] = 0` (Lemma 8.2, item 2). -/
theorem chiStokes_zero (hE2 : E2Statement) {g : TrigPoly} (hg : g.MeanZero) :
    chiStokes g 0 = 0 := by
  obtain ⟨h₂, hh₂, hhol⟩ := Uh_holo_TSol one_pos hg
  refine tendsto_nhds_unique (chiStokes_spec hE2 hg 0).2 (tendsto_const_nhds.congr' ?_)
  have hev : ∀ᶠ h : ℝ in 𝓝[>] 0, h < h₂ := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hh₂)
  filter_upwards [hev, self_mem_nhdsWithin] with h hlt hh
  exact (hhol h hh hlt).2.symm

end Separatrix.Dynamics
