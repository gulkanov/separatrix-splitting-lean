module

public import Separatrix.Dynamics.AppendixAUnif

/-!
# The inverse of the transport operator on one mode, uniformly in the frequency

The problem with the weak term. For two angles the frequencies `λ_k = k₁ν + k₂/h` of
the modes `e^{ik·α}` take all real values, also small ones, and Lemma A.3 (rays of slope one,
frequencies at least `1/h`) does not apply. Here the rays have the slope `3/4`,
`d = (4 ∓ 3i)/5`. Along such a ray the distance to the poles `±ia` never becomes smaller than
`1/8` of its value at the starting point, so the weight `m = |ψ₀|²(1 + |tanh u|)` satisfies
`m(u - dt) ≤ C m(u) e^{-t}` with `C` independent of `κ`, `h`, and the estimates of the operator
`G_λ` are uniform in `λ ∈ ℝ`.

* `rayS`: the direction for the frequency `λ`; `norm_exp_rayS`: `|e^{-iλdt}| = e^{-(3/5)|λ|t}`.
* `rSing_ray_ge`: the distance to the poles along the ray.
* `weight_ray_exp`: **`m(u - dt) ≤ C m(u) e^{-t}`** on `D^loc ∪ D^out`.
* `Glam`: `G_λ[f](u) = d ∫_0^∞ e^{-iλdt} f(u - dt) dt`; `Glam_props`: if `|f| ≤ S m`, then
  `G_λ[f]` is holomorphic, `∂_u G_λ[f] = f - iλ G_λ[f]`, `|G_λ[f]| ≤ C m S` and
  `|λ| |G_λ[f]| ≤ C m S`.
* `Glam_deriv`: `G_λ[∂_u f] = f - iλ G_λ[f]`; `Glam_sub`, `Glam_const_mul`, `Glam_congr`,
  `Glam_holo_param`.
* `Blam`: `B_λ[f] = f - iλ G_λ[f]`, the derivative of `G_λ[f]`; `Blam_props`: its bound.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric

/-- The direction of the ray for the frequency `λ`: `(4 - 3i)/5` for `λ ≥ 0`, `(4 + 3i)/5` for
`λ < 0`. -/
def rayS (lam : ℝ) : ℂ := if 0 ≤ lam then ⟨4 / 5, -(3 / 5)⟩ else ⟨4 / 5, 3 / 5⟩

theorem rayS_re (lam : ℝ) : (rayS lam).re = 4 / 5 := by
  unfold rayS
  split_ifs <;> rfl

theorem rayS_abs_im (lam : ℝ) : |(rayS lam).im| = 3 / 5 := by
  unfold rayS
  split_ifs
  · change |-(3 / 5 : ℝ)| = 3 / 5
    rw [abs_neg, abs_of_pos (by norm_num)]
  · change |(3 / 5 : ℝ)| = 3 / 5
    rw [abs_of_pos (by norm_num)]

theorem rayS_mul_im (lam : ℝ) : lam * (rayS lam).im = -(3 / 5 * |lam|) := by
  unfold rayS
  split_ifs with h
  · change lam * -(3 / 5 : ℝ) = _
    rw [abs_of_nonneg h]
    ring
  · change lam * (3 / 5 : ℝ) = _
    rw [abs_of_neg (not_le.mp h)]
    ring

theorem rayS_good (lam : ℝ) : |(rayS lam).im| ≤ (rayS lam).re := by
  rw [rayS_re, rayS_abs_im]
  norm_num

theorem rayS_ne_zero (lam : ℝ) : rayS lam ≠ 0 := by
  intro h
  have h1 := rayS_re lam
  rw [h, Complex.zero_re] at h1
  norm_num at h1

theorem norm_rayS (lam : ℝ) : ‖rayS lam‖ = 1 := by
  have h1 : ‖rayS lam‖ ^ 2 = 1 := by
    rw [sq_norm_eq_re_im, rayS_re, ← sq_abs (rayS lam).im, rayS_abs_im]
    norm_num
  have h2 := norm_nonneg (rayS lam)
  nlinarith

/-- `|e^{-iλdt}| = e^{-(3/5)|λ|t}`. -/
theorem norm_exp_rayS (lam t : ℝ) :
    ‖cexp (-(I * lam * rayS lam * t))‖ = Real.exp (-(3 / 5 * |lam| * t)) := by
  rw [Complex.norm_exp]
  congr 1
  have h1 : (-(I * lam * rayS lam * t)).re = lam * (rayS lam).im * t := by
    simp only [Complex.neg_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [h1, rayS_mul_im]
  ring

theorem rayS_mem_D {ϱ₁ ϱ₂ κ h : ℝ} (hϱ : ϱ₁ < ϱ₂) {u : ℂ} (hu : u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h)
    (lam : ℝ) {t : ℝ} (ht : 0 ≤ t) : u - rayS lam * t ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h :=
  ray_mem_D hϱ (rayS_good lam) hu ht

/-! ## The distance to the poles along the ray -/

/-- The ray approaches the pole: `(x, Y) ↦ (x - 4s, Y - 3s)`. -/
theorem ray_plane_a {x Y s : ℝ} (h : x < Y) (hs : 0 ≤ s) :
    x ^ 2 + Y ^ 2 ≤ 64 * ((x - 4 * s) ^ 2 + (Y - 3 * s) ^ 2) := by
  have e : 25 * ((x - 4 * s) ^ 2 + (Y - 3 * s) ^ 2)
      = (4 * Y - 3 * x) ^ 2 + (4 * x + 3 * Y - 25 * s) ^ 2 := by ring
  rcases le_or_gt (4 * x + 3 * Y) 0 with h1 | h1
  · have h2 : (4 * x + 3 * Y) ^ 2 ≤ (4 * x + 3 * Y - 25 * s) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (4 * Y - 3 * x), sq_nonneg (4 * x + 3 * Y)]
  · have hY : 0 < Y := by linarith
    rcases le_or_gt 0 x with hx | hx
    · nlinarith [sq_nonneg (4 * x + 3 * Y - 25 * s), mul_nonneg hx hY.le,
        mul_pos hY (sub_pos.mpr h), mul_nonneg hx (sub_pos.mpr h).le]
    · nlinarith [sq_nonneg (4 * x + 3 * Y - 25 * s), mul_pos hY (neg_pos.mpr hx),
        mul_pos (neg_pos.mpr hx) h1]

/-- The ray moves away: `(x, Y) ↦ (x - 4s, Y + 3s)`. -/
theorem ray_plane_b {x Y s : ℝ} (h : x < Y) (hs : 0 ≤ s) :
    x ^ 2 + Y ^ 2 ≤ 64 * ((x - 4 * s) ^ 2 + (Y + 3 * s) ^ 2) := by
  have e : 25 * ((x - 4 * s) ^ 2 + (Y + 3 * s) ^ 2)
      = (3 * x + 4 * Y) ^ 2 + (-(4 * x) + 3 * Y + 25 * s) ^ 2 := by ring
  rcases le_or_gt 0 (-(4 * x) + 3 * Y) with h1 | h1
  · have h2 : (-(4 * x) + 3 * Y) ^ 2 ≤ (-(4 * x) + 3 * Y + 25 * s) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (3 * x + 4 * Y), sq_nonneg (-(4 * x) + 3 * Y)]
  · have hY : 0 < Y := by linarith
    have hx : 0 < x := by linarith
    nlinarith [sq_nonneg (-(4 * x) + 3 * Y + 25 * s), mul_pos hx hY]

theorem norm_le_of_sq {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ 64 * b ^ 2) :
    a / 8 ≤ b := by
  by_contra hc
  rw [not_le] at hc
  nlinarith

/-- **The distance to the poles along a ray of slope `3/4`** from a point of `D^out` is at least
`1/8` of the distance at the starting point. -/
theorem rSing_ray_ge {ϱ₂ κ h : ℝ} (hκh : 0 ≤ κ * h) {u : ℂ} (hu : u ∈ Dout ϱ₂ κ h) (lam : ℝ)
    {t : ℝ} (ht : 0 ≤ t) : rSing u / 8 ≤ rSing (u - rayS lam * t) := by
  have h1 : |u.im| < aSing - κ * h - u.re := hu.1
  obtain ⟨_, _⟩ := abs_lt.mp h1
  have hre : (u - rayS lam * t).re = u.re - 4 * (t / 5) := by
    rw [Complex.sub_re, Complex.mul_re, rayS_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hs : 0 ≤ t / 5 := by positivity
  have hN : ∀ v : ℂ, ‖v - (aSing : ℂ) * I‖ ^ 2 = v.re ^ 2 + (aSing - v.im) ^ 2 := fun v => by
    rw [sq_norm_eq_re_im]
    simp
    ring
  have hP : ∀ v : ℂ, ‖v + (aSing : ℂ) * I‖ ^ 2 = v.re ^ 2 + (aSing + v.im) ^ 2 := fun v => by
    rw [sq_norm_eq_re_im]
    simp
    ring
  have him : (u - rayS lam * t).im = u.im + 3 * (t / 5)
      ∨ (u - rayS lam * t).im = u.im - 3 * (t / 5) := by
    rw [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    unfold rayS
    split_ifs
    · left
      change u.im - -(3 / 5 : ℝ) * t = _
      ring
    · right
      change u.im - (3 / 5 : ℝ) * t = _
      ring
  have key : ‖u - (aSing : ℂ) * I‖ ^ 2 ≤ 64 * ‖u - rayS lam * t - (aSing : ℂ) * I‖ ^ 2 ∧
      ‖u + (aSing : ℂ) * I‖ ^ 2 ≤ 64 * ‖u - rayS lam * t + (aSing : ℂ) * I‖ ^ 2 := by
    rw [hN, hN, hP, hP, hre]
    rcases him with h2 | h2
    · rw [h2]
      constructor
      · have := ray_plane_a (x := u.re) (Y := aSing - u.im) (s := t / 5) (by linarith) hs
        rwa [show aSing - (u.im + 3 * (t / 5)) = aSing - u.im - 3 * (t / 5) by ring]
      · have := ray_plane_b (x := u.re) (Y := aSing + u.im) (s := t / 5) (by linarith) hs
        rwa [show aSing + (u.im + 3 * (t / 5)) = aSing + u.im + 3 * (t / 5) by ring]
    · rw [h2]
      constructor
      · have := ray_plane_b (x := u.re) (Y := aSing - u.im) (s := t / 5) (by linarith) hs
        rwa [show aSing - (u.im - 3 * (t / 5)) = aSing - u.im + 3 * (t / 5) by ring]
      · have := ray_plane_a (x := u.re) (Y := aSing + u.im) (s := t / 5) (by linarith) hs
        rwa [show aSing + (u.im - 3 * (t / 5)) = aSing + u.im - 3 * (t / 5) by ring]
  have h3 := norm_le_of_sq (norm_nonneg _) key.1
  have h4 := norm_le_of_sq (norm_nonneg _) key.2
  unfold rSing
  refine le_min ?_ ?_
  · exact (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)).trans h3
  · exact (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)).trans h4

/-- **The weight along the rays of slope `3/4`**: `m(u - dt) ≤ C m(u) e^{-t}` for `u ∈ D`, with `C`
depending only on `ϱ₁, ϱ₂`. -/
theorem weight_ray_exp {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ κ h : ℝ, 0 < κ * h → ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ∀ lam t : ℝ, 0 ≤ t →
      mWeight (u - rayS lam * t) ≤ C * mWeight u * Real.exp (-t) := by
  obtain ⟨M₁, μ₁, hμ, hM, hw⟩ := weight_m1_m2 hϱ1 hϱ
  have ha0 : 0 < aSing := by unfold aSing; positivity
  obtain ⟨A, hA⟩ : ∃ A, A = Real.exp (2 * aSing) + 512 * Real.exp (5 / 4 * (aSing + ϱ₁)) :=
    ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by
    have h1 : 1 ≤ Real.exp (2 * aSing) := Real.one_le_exp (by positivity)
    have h2 := Real.exp_pos (5 / 4 * (aSing + ϱ₁))
    rw [hA]
    linarith
  have hA2 : Real.exp (2 * aSing) ≤ A := by
    have h2 := Real.exp_pos (5 / 4 * (aSing + ϱ₁))
    rw [hA]
    linarith
  have hA3 : 512 * Real.exp (5 / 4 * (aSing + ϱ₁)) ≤ A := by
    have h2 := Real.exp_pos (2 * aSing)
    rw [hA]
    linarith
  refine ⟨M₁ / μ₁ * A, by positivity, ?_⟩
  intro κ h hκh u hu lam t ht
  obtain ⟨h1, h1', h2, h2'⟩ := hw κ h hκh.le
  have hv : u - rayS lam * t ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h := rayS_mem_D hϱ hu lam ht
  have hre : (u - rayS lam * t).re = u.re - 4 / 5 * t := by
    rw [Complex.sub_re, Complex.mul_re, rayS_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hm0 : 0 ≤ mWeight u := by unfold mWeight; positivity
  -- from a lower bound of `m(u)` to the claim
  have fin : ∀ X : ℝ, 0 ≤ X → μ₁ * X ≤ mWeight u →
      mWeight (u - rayS lam * t) ≤ M₁ * (X * (A * Real.exp (-t))) →
      mWeight (u - rayS lam * t) ≤ M₁ / μ₁ * A * mWeight u * Real.exp (-t) := by
    intro X hX hX1 hX2
    refine hX2.trans ?_
    calc M₁ * (X * (A * Real.exp (-t))) = M₁ / μ₁ * A * (μ₁ * X) * Real.exp (-t) := by
          field_simp
      _ ≤ M₁ / μ₁ * A * mWeight u * Real.exp (-t) := by gcongr
  rcases le_or_gt (u - rayS lam * t).re (-ϱ₁) with hc | hc
  · have h3 := h1' _ hc
    rw [hre] at h3
    rcases le_or_gt u.re (-ϱ₁) with hc' | hc'
    · refine fin (Real.exp (2 * u.re)) (Real.exp_pos _).le (h2' u hc') (h3.trans ?_)
      have h4 : Real.exp (2 * (u.re - 4 / 5 * t)) ≤ Real.exp (2 * u.re) * (1 * Real.exp (-t)) := by
        rw [one_mul, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith
      gcongr
      exact h4.trans (by gcongr)
    · have huo : u ∈ Dout ϱ₂ κ h := by
        rcases hu with h5 | h5
        · have h6 : u.re < -ϱ₁ := h5
          exact absurd h6 (not_lt.mpr hc'.le)
        · exact h5
      have hua : u.re < aSing := by
        have h5 : |u.im| < aSing - κ * h - u.re := huo.1
        linarith [abs_nonneg u.im]
      have h6 : μ₁ * 1 ≤ mWeight u :=
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hμ.le).trans (h2 u huo)
      refine fin 1 zero_le_one h6 (h3.trans ?_)
      have h4 : Real.exp (2 * (u.re - 4 / 5 * t)) ≤ Real.exp (2 * aSing) * Real.exp (-t) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith
      rw [one_mul]
      gcongr
      exact h4.trans (by gcongr)
  · have hc' : -ϱ₁ < u.re := by
      rw [hre] at hc
      linarith
    have huo : u ∈ Dout ϱ₂ κ h := by
      rcases hu with h5 | h5
      · have h6 : u.re < -ϱ₁ := h5
        exact absurd h6 (not_lt.mpr hc'.le)
      · exact h5
    have hua : u.re < aSing := by
      have h5 : |u.im| < aSing - κ * h - u.re := huo.1
      linarith [abs_nonneg u.im]
    have hr := rSing_ray_ge hκh.le huo lam ht
    have hr0 : 0 < rSing u := by
      obtain ⟨hd1, hd2⟩ := norm_sub_pole_ge huo
      have : κ * h / Real.sqrt 2 ≤ rSing u := le_min hd1 hd2
      exact lt_of_lt_of_le (by positivity) this
    have h3 := h1 _ hv
    refine fin (max 1 ((rSing u)⁻¹ ^ 3)) (le_max_of_le_left zero_le_one) (h2 u huo)
      (h3.trans ?_)
    have h4 : (rSing (u - rayS lam * t))⁻¹ ≤ 8 * (rSing u)⁻¹ := by
      rw [show 8 * (rSing u)⁻¹ = (rSing u / 8)⁻¹ by rw [inv_div]; ring]
      exact inv_anti₀ (by positivity) hr
    have h4' : 0 ≤ (rSing (u - rayS lam * t))⁻¹ :=
      inv_nonneg.mpr ((by positivity : 0 ≤ rSing u / 8).trans hr)
    have h5 : (rSing (u - rayS lam * t))⁻¹ ^ 3 ≤ 512 * (rSing u)⁻¹ ^ 3 := by
      calc (rSing (u - rayS lam * t))⁻¹ ^ 3 ≤ (8 * (rSing u)⁻¹) ^ 3 := by gcongr
        _ = 512 * (rSing u)⁻¹ ^ 3 := by ring
    have h6 : max 1 ((rSing (u - rayS lam * t))⁻¹ ^ 3) ≤ 512 * max 1 ((rSing u)⁻¹ ^ 3) := by
      refine max_le ?_ (h5.trans (by gcongr; exact le_max_right _ _))
      have := le_max_left 1 ((rSing u)⁻¹ ^ 3)
      linarith
    have h7 : 1 ≤ Real.exp (5 / 4 * (aSing + ϱ₁)) * Real.exp (-t) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp
      rw [hre] at hc
      linarith
    have h8 : 0 ≤ max 1 ((rSing u)⁻¹ ^ 3) := le_max_of_le_left zero_le_one
    gcongr
    calc max 1 ((rSing (u - rayS lam * t))⁻¹ ^ 3)
        ≤ 512 * max 1 ((rSing u)⁻¹ ^ 3) * 1 := by rw [mul_one]; exact h6
      _ ≤ 512 * max 1 ((rSing u)⁻¹ ^ 3)
          * (Real.exp (5 / 4 * (aSing + ϱ₁)) * Real.exp (-t)) := by gcongr
      _ = max 1 ((rSing u)⁻¹ ^ 3)
          * ((512 * Real.exp (5 / 4 * (aSing + ϱ₁))) * Real.exp (-t)) := by ring
      _ ≤ max 1 ((rSing u)⁻¹ ^ 3) * (A * Real.exp (-t)) := by gcongr

/-! ## The operator `G_λ` -/

/-- `G_λ[f](u) = d ∫_0^∞ e^{-iλdt} f(u - dt) dt`, `d = rayS λ`: the inverse of `∂_u + iλ`. -/
def Glam (lam : ℝ) (f : ℂ → ℂ) (u : ℂ) : ℂ := Gray (rayS lam) (I * lam * rayS lam) f u

/-- `B_λ[f] = f - iλ G_λ[f]`, the derivative of `G_λ[f]`. -/
def Blam (lam : ℝ) (f : ℂ → ℂ) (u : ℂ) : ℂ := f u - I * lam * Glam lam f u

theorem Glam_congr {ϱ₁ ϱ₂ κ h : ℝ} (hϱ : ϱ₁ < ϱ₂) (lam : ℝ) {f g : ℂ → ℂ}
    (hfg : ∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, f v = g v) {u : ℂ} (hu : u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h) :
    Glam lam f u = Glam lam g u := by
  unfold Glam Gray rayInt
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [hfg _ (rayS_mem_D hϱ hu lam (le_of_lt ht))]

theorem Glam_const_mul (lam : ℝ) (c : ℂ) (f : ℂ → ℂ) (u : ℂ) :
    Glam lam (fun v => c * f v) u = c * Glam lam f u := Gray_const_mul _ _ c f u

theorem Blam_congr {ϱ₁ ϱ₂ κ h : ℝ} (hϱ : ϱ₁ < ϱ₂) (lam : ℝ) {f g : ℂ → ℂ}
    (hfg : ∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, f v = g v) {u : ℂ} (hu : u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h) :
    Blam lam f u = Blam lam g u := by
  unfold Blam
  rw [hfg u hu, Glam_congr hϱ lam hfg hu]

theorem Blam_const_mul (lam : ℝ) (c : ℂ) (f : ℂ → ℂ) (u : ℂ) :
    Blam lam (fun v => c * f v) u = c * Blam lam f u := by
  unfold Blam
  rw [Glam_const_mul]
  ring

section

variable {ϱ₁ ϱ₂ κ h : ℝ}

/-- The integrand of `G_λ[f]` along the ray. -/
theorem norm_rayInt_S_le {C : ℝ} (hϱ : ϱ₁ < ϱ₂)
    (hC : ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ∀ lam t : ℝ, 0 ≤ t →
      mWeight (u - rayS lam * t) ≤ C * mWeight u * Real.exp (-t))
    {f : ℂ → ℂ} {S : ℝ} (hS : 0 ≤ S) (hfb : ∀ s ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖f s‖ ≤ mWeight s * S)
    (lam : ℝ) {u : ℂ} (hu : u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h) {t : ℝ} (ht : 0 ≤ t) :
    ‖rayInt (rayS lam) (I * lam * rayS lam) f u t‖
      ≤ C * mWeight u * S * Real.exp (-(1 + 3 / 5 * |lam|) * t) := by
  unfold rayInt
  rw [norm_mul, norm_exp_rayS]
  have h1 := hfb _ (rayS_mem_D hϱ hu lam ht)
  have h2 := hC u hu lam t ht
  calc Real.exp (-(3 / 5 * |lam| * t)) * ‖f (u - rayS lam * t)‖
      ≤ Real.exp (-(3 / 5 * |lam| * t)) * ((C * mWeight u * Real.exp (-t)) * S) := by
        gcongr
        exact h1.trans (by gcongr)
    _ = C * mWeight u * S * (Real.exp (-(3 / 5 * |lam| * t)) * Real.exp (-t)) := by ring
    _ = _ := by
        rw [← Real.exp_add]
        congr 2
        ring

theorem rate_pos (lam : ℝ) : 0 < 1 + 3 / 5 * |lam| := by positivity

theorem integrableOn_rayInt_S {C : ℝ} (hϱ : ϱ₁ < ϱ₂)
    (hC : ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ∀ lam t : ℝ, 0 ≤ t →
      mWeight (u - rayS lam * t) ≤ C * mWeight u * Real.exp (-t))
    {f : ℂ → ℂ} {S : ℝ} (hS : 0 ≤ S) (hf : DifferentiableOn ℂ f (Dloc ϱ₁ ∪ Dout ϱ₂ κ h))
    (hfb : ∀ s ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖f s‖ ≤ mWeight s * S)
    (lam : ℝ) {u : ℂ} (hu : u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h) :
    IntegrableOn (rayInt (rayS lam) (I * lam * rayS lam) f u) (Ioi 0) ∧
      Tendsto (rayInt (rayS lam) (I * lam * rayS lam) f u) atTop (𝓝 0) :=
  rayInt_integrable_tendsto (fun _ hu _ ht => rayS_mem_D hϱ hu lam ht) hf hu (rate_pos lam)
    fun _ ht => norm_rayInt_S_le hϱ hC hS hfb lam hu ht.le

end

/-- **The estimates of `G_λ`, uniform in `λ ∈ ℝ`**: there is `C`, depending only on `ϱ₁, ϱ₂`, such
that if `f` is holomorphic on `D` and `|f| ≤ m S` there, then `G_λ[f]` is holomorphic on `D`,
`∂_u G_λ[f] = f - iλ G_λ[f]`, `|G_λ[f]| ≤ C m S` and `|λ| |G_λ[f]| ≤ C m S`. -/
theorem Glam_props {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ CG : ℝ, 0 ≤ CG ∧ ∀ κ h : ℝ, 0 < κ * h → ∀ (lam : ℝ) (f : ℂ → ℂ) (S : ℝ), 0 ≤ S →
      DifferentiableOn ℂ f (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) →
      (∀ s ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖f s‖ ≤ mWeight s * S) →
      ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, HasDerivAt (Glam lam f) (Blam lam f u) u ∧
        ‖Glam lam f u‖ ≤ CG * (mWeight u * S) ∧ |lam| * ‖Glam lam f u‖ ≤ CG * (mWeight u * S) := by
  obtain ⟨C, hC, hw⟩ := weight_ray_exp hϱ1 hϱ
  refine ⟨5 / 3 * C, by positivity, ?_⟩
  intro κ h hκh lam f S hS hf hfb u hu
  have hwκ := hw κ h hκh
  have hm0 : 0 ≤ mWeight u := by unfold mWeight; positivity
  have hrate := rate_pos lam
  -- the bound
  have hb : ‖Glam lam f u‖ ≤ C * mWeight u * S / (1 + 3 / 5 * |lam|) := by
    unfold Glam Gray
    rw [norm_mul, norm_rayS, one_mul]
    have h1 := integrableOn_exp_mul_Ioi (a := -(1 + 3 / 5 * |lam|)) (by linarith) 0
    refine (norm_integral_le_of_norm_le (h1.const_mul (C * mWeight u * S)) ?_).trans ?_
    · rw [ae_restrict_iff' measurableSet_Ioi]
      exact Eventually.of_forall fun t ht => norm_rayInt_S_le hϱ hwκ hS hfb lam hu (le_of_lt ht)
    · rw [integral_const_mul, integral_exp_mul_Ioi (by linarith)]
      rw [mul_zero, Real.exp_zero, div_eq_mul_inv (C * mWeight u * S)]
      apply le_of_eq
      congr 1
      rw [neg_div_neg_eq, one_div]
  refine ⟨?_, hb.trans ?_, ?_⟩
  · -- the derivative
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_D u hu
    have hsub : closedBall u (r / 2) ⊆ Dloc ϱ₁ ∪ Dout ϱ₂ κ h :=
      (closedBall_subset_ball (by linarith)).trans hball
    obtain ⟨Mb, hMb⟩ := (isCompact_closedBall u (r / 2)).exists_bound_of_continuousOn
      (f := mWeight) (fun x hx =>
        (mWeight_continuousAt (cosh_ne_zero_of_D hϱ1.le hκh.le (hsub hx))).continuousWithinAt)
    have h1 := gray_hasDerivAt isOpen_D (rayS_ne_zero lam) (lam := I * lam * rayS lam)
      (fun u hu t ht => rayS_mem_D hϱ hu lam ht) hf hu (by positivity : 0 < r / 2)
      (ball_subset_closedBall.trans hsub)
      ((integrableOn_exp_mul_Ioi (a := -(1 + 3 / 5 * |lam|)) (by linarith) 0).const_mul
        (C * |Mb| * S)) (fun u' hu' t ht => by
        refine (norm_rayInt_S_le hϱ hwκ hS hfb lam (hsub (ball_subset_closedBall hu'))
          ht.le).trans ?_
        have h2 := hMb u' (ball_subset_closedBall hu')
        have h3 : mWeight u' ≤ |Mb| := (le_abs_self _).trans (h2.trans (le_abs_self _))
        gcongr)
    rw [mul_div_assoc, div_self (rayS_ne_zero lam), mul_one] at h1
    exact h1
  · calc C * mWeight u * S / (1 + 3 / 5 * |lam|) ≤ C * mWeight u * S := by
          apply div_le_self (by positivity)
          have := abs_nonneg lam
          linarith
      _ ≤ 5 / 3 * C * (mWeight u * S) := by nlinarith [mul_nonneg (mul_nonneg hC hm0) hS]
  · calc |lam| * ‖Glam lam f u‖ ≤ |lam| * (C * mWeight u * S / (1 + 3 / 5 * |lam|)) :=
          mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      _ = |lam| / (1 + 3 / 5 * |lam|) * (C * mWeight u * S) := by ring
      _ ≤ 5 / 3 * (C * mWeight u * S) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [div_le_iff₀ hrate]
          linarith
      _ = 5 / 3 * C * (mWeight u * S) := by ring

/-- **`G_λ[∂_u f] = f - iλ G_λ[f]`** if `|f| ≤ m S`, `|∂_u f| ≤ m S'` on `D`. -/
theorem Glam_deriv {ϱ₁ ϱ₂ κ h : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) (hκh : 0 < κ * h) (lam : ℝ)
    {f : ℂ → ℂ} {S S' : ℝ} (hS : 0 ≤ S) (hS' : 0 ≤ S')
    (hf : DifferentiableOn ℂ f (Dloc ϱ₁ ∪ Dout ϱ₂ κ h))
    (hfb : ∀ s ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖f s‖ ≤ mWeight s * S)
    (hf'b : ∀ s ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖deriv f s‖ ≤ mWeight s * S') {u : ℂ}
    (hu : u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h) : Glam lam (deriv f) u = Blam lam f u := by
  obtain ⟨C, -, hw⟩ := weight_ray_exp hϱ1 hϱ
  have hwκ := hw κ h hκh
  obtain ⟨hi, hlim⟩ := integrableOn_rayInt_S hϱ hwκ hS hf hfb lam hu
  obtain ⟨hi', -⟩ := integrableOn_rayInt_S hϱ hwκ hS' (hf.deriv isOpen_D) hf'b lam hu
  have h1 := gray_deriv_eq isOpen_D (d := rayS lam) (lam := I * lam * rayS lam)
    (fun u hu t ht => rayS_mem_D hϱ hu lam ht) hf hu hi hi' hlim
  unfold Glam Blam
  rw [h1]
  unfold Glam Gray
  ring

theorem Glam_sub {ϱ₁ ϱ₂ κ h : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) (hκh : 0 < κ * h) (lam : ℝ)
    {f g : ℂ → ℂ} {S S' : ℝ} (hS : 0 ≤ S) (hS' : 0 ≤ S')
    (hf : DifferentiableOn ℂ f (Dloc ϱ₁ ∪ Dout ϱ₂ κ h))
    (hg : DifferentiableOn ℂ g (Dloc ϱ₁ ∪ Dout ϱ₂ κ h))
    (hfb : ∀ s ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖f s‖ ≤ mWeight s * S)
    (hgb : ∀ s ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖g s‖ ≤ mWeight s * S') {u : ℂ}
    (hu : u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h) :
    Glam lam (fun v => f v - g v) u = Glam lam f u - Glam lam g u := by
  obtain ⟨C, -, hw⟩ := weight_ray_exp hϱ1 hϱ
  have hwκ := hw κ h hκh
  exact Gray_sub (integrableOn_rayInt_S hϱ hwκ hS hf hfb lam hu).1
    (integrableOn_rayInt_S hϱ hwκ hS' hg hgb lam hu).1

/-- **`G_λ[F(z)](u)` is holomorphic in `z`** if `F(z)` is holomorphic on `D`, dominated by `m S`
for all `z ∈ Z`, and `F(z)(v)` is holomorphic in `z` for every `v ∈ D`. -/
theorem Glam_holo_param {ϱ₁ ϱ₂ κ h : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) (hκh : 0 < κ * h)
    {Z : Set ℂ} (hZ : IsOpen Z) (lam : ℝ) (F : ℂ → ℂ → ℂ) (S : ℝ) (hS : 0 ≤ S)
    (hF : ∀ z ∈ Z, DifferentiableOn ℂ (F z) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h))
    (hFb : ∀ z ∈ Z, ∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖F z v‖ ≤ mWeight v * S)
    (hFz : ∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, DifferentiableOn ℂ (fun z => F z v) Z)
    {u : ℂ} (hu : u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h) :
    DifferentiableOn ℂ (fun z => Glam lam (F z) u) Z := by
  obtain ⟨C, -, hw⟩ := weight_ray_exp hϱ1 hϱ
  have hwκ := hw κ h hκh
  have hrate := rate_pos lam
  have hint : DifferentiableOn ℂ (fun z => ∫ t in Ioi (0 : ℝ),
      rayInt (rayS lam) (I * lam * rayS lam) (F z) u t) Z := by
    apply differentiableOn_integral_of_bound hZ
      (g := fun t => C * mWeight u * S * Real.exp (-(1 + 3 / 5 * |lam|) * t))
      (μ := volume.restrict (Ioi 0))
    · intro z hz
      exact (rayInt_continuousOn (hF z hz) (S := Ioi 0)
        (fun s hs => rayS_mem_D hϱ hu lam (le_of_lt hs))).aestronglyMeasurable measurableSet_Ioi
    · exact (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _
    · rw [ae_restrict_iff' measurableSet_Ioi]
      exact Eventually.of_forall fun t ht z hz =>
        norm_rayInt_S_le hϱ hwκ hS (hFb z hz) lam hu (le_of_lt ht)
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun t ht => ?_
      unfold rayInt
      exact (differentiableOn_const _).mul (hFz _ (rayS_mem_D hϱ hu lam (le_of_lt ht)))
  unfold Glam Gray
  exact (differentiableOn_const _).mul hint

/-- **The operator `B_λ`**: with the constant `C` of `Glam_props`, `|B_λ[f]| ≤ (1 + C) m S`, and
`B_λ` preserves the holomorphy on `D`, is linear and preserves the holomorphy in a parameter. -/
theorem Blam_props {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ CG : ℝ, 0 ≤ CG ∧ ∀ κ h : ℝ, 0 < κ * h → ∀ (lam : ℝ) (f : ℂ → ℂ) (S : ℝ), 0 ≤ S →
      DifferentiableOn ℂ f (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) →
      (∀ s ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖f s‖ ≤ mWeight s * S) →
      DifferentiableOn ℂ (Blam lam f) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) ∧
        ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖Blam lam f u‖ ≤ mWeight u * ((1 + CG) * S) := by
  obtain ⟨CG, hCG, hG⟩ := Glam_props hϱ1 hϱ
  refine ⟨CG, hCG, ?_⟩
  intro κ h hκh lam f S hS hf hfb
  have h1 := hG κ h hκh lam f S hS hf hfb
  refine ⟨hf.sub ((differentiableOn_const _).mul fun u hu =>
    (h1 u hu).1.differentiableAt.differentiableWithinAt), fun u hu => ?_⟩
  obtain ⟨-, -, h2⟩ := h1 u hu
  unfold Blam
  calc ‖f u - I * lam * Glam lam f u‖ ≤ ‖f u‖ + ‖I * lam * Glam lam f u‖ := norm_sub_le _ _
    _ ≤ mWeight u * S + CG * (mWeight u * S) := by
        refine add_le_add (hfb u hu) ?_
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact h2
    _ = mWeight u * ((1 + CG) * S) := by ring

end Separatrix.Dynamics
