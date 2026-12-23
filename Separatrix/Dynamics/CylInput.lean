module

public import Separatrix.Dynamics.CylInputF

/-!
# S3. The input of the method of cylinders

* `s3_cmpE`, `s3_cmpD`: the comparison of the two solutions near `x = 0` on `NR κ h`, from
  `frozen_compare`.
* `exists_cylInput`: **the input of the method of cylinders** for the profiles `cSF`, `cFr`: all
  fields of `CylInput` for the families `FS`, `FF` with a constant `A` that does not depend on `κ`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics.Cyl

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-- `θ ∈ 𝕋_{1/2}` and `|x| ≤ 1/2` give `(x, θ) ∈ 𝕋²₁`. -/
theorem s3_mem_strip {x θ : ℂ} (hx : ‖x‖ ≤ 1 / 2) (hθ : θ ∈ strip (1 / 2)) :
    (x, θ) ∈ polyStrip 1 := by
  have h1 : |θ.im| < 1 / 2 := hθ
  exact ⟨by linarith [Complex.abs_im_le_norm x], by linarith⟩

theorem s3_neg_strip {σ : ℝ} {θ : ℂ} (hθ : θ ∈ strip σ) : -θ ∈ strip σ := by
  change |(-θ).im| < σ
  rw [Complex.neg_im, abs_neg]
  exact hθ

section

variable {M : TrigPoly} {f : TrigPoly2} {C C₂ Ce κ h ν ν₀ : ℝ} {μ τ z : ℂ}

/-- The conclusion of `frozen_compare` for one set of parameters. -/
def S3FrozenCmp (M : TrigPoly) (f : TrigPoly2) (C₂ κ h ν : ℝ) (μ τ z : ℂ) : Prop :=
  ∀ u ∈ Two.Drho (κ * h), ∀ x θ : ℂ, ‖x‖ ≤ 1 / 2 → θ ∈ strip 1 →
    ‖Two.wF (cSF M f μ τ z) (ν, 1 / h) (u, x, θ) - Two.wF (cFr M f μ z) (ν, 1 / h) (u, x, θ)‖
      ≤ C₂ * (‖x‖ + h) * (‖psi0 u‖ ^ 2 * (‖τ‖ + h * (1 + ‖Complex.tanh u‖))) ∧
    ‖FS M f h ν μ τ z (u, x, θ) - FF M f h ν μ z (u, x, θ)‖
      ≤ C₂ * (‖x‖ + h) * (‖psi0 u‖ ^ 2 * (‖τ‖ + h))

/-- `|x| + h ≤ (2ν₀ + 1)h` for `|x| ≤ 2|ν|`, `|ν| ≤ ν₀h`. -/
theorem s3_x_le {x : ℂ} (hν : |ν| ≤ ν₀ * h) (hx : ‖x‖ ≤ 2 * |ν|) : ‖x‖ + h ≤ (2 * ν₀ + 1) * h := by
  linarith

/-- **The comparison of the fields near `x = 0`.** -/
theorem s3_cmpE (X : S3Ctx C Ce κ h ‖τ‖) (hC₂ : 0 ≤ C₂) (hν₀ : 0 ≤ ν₀) (hν : |ν| ≤ ν₀ * h)
    (hF : SlowModes C κ h ‖τ‖ (ν, 1 / h) (cSF M f μ τ z))
    (hG : SlowModes C κ h 0 (ν, 1 / h) (cFr M f μ z)) (hcmp : S3FrozenCmp M f C₂ κ h ν μ τ z)
    {u x θ : ℂ} (hu : u ∈ NR κ h) (hx : ‖x‖ ≤ 2 * |ν|) (hx2 : ‖x‖ ≤ 1 / 2)
    (hθ : θ ∈ strip (1 / 2)) :
    ‖Esym (FS M f h ν μ τ z) (u, x, θ) - Esym (FF M f h ν μ z) (u, x, θ)‖
      ≤ C₂ * (2 * ν₀ + 1) * Ce * h * (‖τ‖ + h / dltU u) := by
  obtain ⟨hu1, hu2, -⟩ := s3_NR X.hκh hu
  obtain ⟨hδ, hr, -, -, ht, -, -⟩ := X.point hu
  obtain ⟨-, -, -, hwF⟩ := s3_isSol hF X.hκh X.hκh1 s3_cSF_summable
  obtain ⟨-, -, -, hwG⟩ := s3_isSol hG X.hκh X.hκh1 s3_cFr_summable
  have hh := X.hh
  have hα := s3_mem_strip hx2 hθ
  have hα' : -(x, θ) ∈ polyStrip 1 := Two.neg_mem_polyStrip hα
  have hx' : ‖-x‖ ≤ 1 / 2 := by rwa [norm_neg]
  have h1 := (hcmp u hu1 x θ hx2 hα.2).1
  have h2 := (hcmp (-u) hu2 (-x) (-θ) hx' (s3_neg_strip hα.2)).1
  rw [psi0_neg, Complex.tanh_neg, norm_neg, norm_neg] at h2
  have h3 := s3_x_le hν hx
  obtain ⟨t, htd⟩ : ∃ t, t = 1 + ‖Complex.tanh u‖ := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by
    rw [htd]
    positivity
  rw [← htd] at ht h1 h2
  have key : ‖Esym (FS M f h ν μ τ z) (u, x, θ) - Esym (FF M f h ν μ z) (u, x, θ)‖
      ≤ C₂ * (‖x‖ + h) * (‖τ‖ + h * t) := by
    refine s3_cmp_Esym (p := (u, x, θ)) (Two.psi0_ne_zero_Drho X.hκh.le hu1) ?_ ?_
    · unfold FS FF
      rw [hwF _ ⟨hu1, hα⟩, hwG _ ⟨hu1, hα⟩]
      refine h1.trans (le_of_eq ?_)
      ring
    · unfold FS FF
      rw [hwF _ ⟨hu2, hα'⟩, hwG _ ⟨hu2, hα'⟩]
      refine h2.trans (le_of_eq ?_)
      ring
  have h4 : ‖τ‖ + h * t ≤ Ce * (‖τ‖ + h / dltU u) := by
    have h5 : 1 * ‖τ‖ ≤ Ce * ‖τ‖ := mul_le_mul_of_nonneg_right X.hCe (norm_nonneg _)
    linarith
  refine key.trans ?_
  calc C₂ * (‖x‖ + h) * (‖τ‖ + h * t)
      ≤ C₂ * ((2 * ν₀ + 1) * h) * (Ce * (‖τ‖ + h / dltU u)) := by gcongr
    _ = _ := by ring

/-- **The comparison of the functions `𝒟` near `x = 0`.** -/
theorem s3_cmpD (X : S3Ctx C Ce κ h ‖τ‖) (hC₂ : 0 ≤ C₂) (hν₀ : 0 ≤ ν₀) (hν : |ν| ≤ ν₀ * h)
    (hcmp : S3FrozenCmp M f C₂ κ h ν μ τ z) {u x θ : ℂ} (hu : u ∈ NR κ h) (hx : ‖x‖ ≤ 2 * |ν|)
    (hx2 : ‖x‖ ≤ 1 / 2) (hθ : θ ∈ strip (1 / 2)) :
    ‖DD (FS M f h ν μ τ z) (u, x, θ) - DD (FF M f h ν μ z) (u, x, θ)‖
      ≤ 2 * C₂ * (2 * ν₀ + 1) * Ce ^ 2 * h * (‖τ‖ + h) / dltU u ^ 2 := by
  obtain ⟨hu1, hu2, -⟩ := s3_NR X.hκh hu
  obtain ⟨hδ, -, -, -, -, -, hψ⟩ := X.point hu
  have hh := X.hh
  have hα := s3_mem_strip hx2 hθ
  have hx' : ‖-x‖ ≤ 1 / 2 := by rwa [norm_neg]
  have h1 := (hcmp u hu1 x θ hx2 hα.2).2
  have h2 := (hcmp (-u) hu2 (-x) (-θ) hx' (s3_neg_strip hα.2)).2
  rw [psi0_neg, norm_neg] at h2
  have h3 := s3_x_le hν hx
  refine (s3_cmp_DD (p := (u, x, θ)) h1 h2).trans ?_
  calc 2 * (C₂ * (‖x‖ + h) * (‖psi0 u‖ ^ 2 * (‖τ‖ + h)))
      ≤ 2 * (C₂ * ((2 * ν₀ + 1) * h) * (Ce ^ 2 / dltU u ^ 2 * (‖τ‖ + h))) := by gcongr
    _ = _ := by ring

end

/-- **The input of the method of cylinders** for the profiles `cSF`, `cFr`. The constant `A` does
not depend on `κ`. -/
theorem exists_cylInput {M : TrigPoly} (hM0 : M.MeanZero) (hM : M.PeriodPi) (f : TrigPoly2)
    (hf0 : f.f0 = 0) {R₀ ν₀ : ℝ} (hR₀ : 0 ≤ R₀) (hν₀ : 0 ≤ ν₀) :
    ∃ A κ₀ s₀ : ℝ, 0 < A ∧ ν₀ ≤ A ∧ 1 ≤ κ₀ ∧ 0 < s₀ ∧ s₀ ≤ 1 ∧ ∀ κ : ℝ, κ₀ ≤ κ → ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ h : ℝ, 0 < h → h < h₀ → ∀ ν : ℝ, |ν| ≤ ν₀ * h → ∀ μ τ : ℂ, ‖μ‖ ≤ R₀ → ‖τ‖ ≤ s₀ →
        CylInput A κ ‖τ‖ h ν (FS M f h ν μ τ) (FF M f h ν μ) := by
  obtain ⟨C, κ₁, s₁, hC, hκ₁, hs₁, H1⟩ := exists_slowModes hM0 f hR₀ hν₀
  obtain ⟨C₂, κ₂, s₂, hC₂, hκ₂, hs₂, H2⟩ := frozen_compare hM0 f hf0 hR₀ hν₀
  obtain ⟨Ce, hCe, hw⟩ := s3_psi_tanh
  obtain ⟨Cf, hCf, hslow⟩ := s3_slowS_cSF_le hM0 hf0
  have hCe0 : 0 < Ce := lt_of_lt_of_le one_pos hCe
  -- the constants of the bounds
  obtain ⟨B, hB⟩ : ∃ B, B = 4 * Cf + 4 * ν₀ * C + (Ce * C) ^ 2 := ⟨_, rfl⟩
  obtain ⟨A₁, hA₁⟩ : ∃ A₁, A₁ = 3 * B + Ce * C := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A₂, A₂ = 4 * Ce ^ 2 * C := ⟨_, rfl⟩
  obtain ⟨A₃, hA₃⟩ : ∃ A₃, A₃ = 2 * Ce ^ 2 * (1 + Ce) * C := ⟨_, rfl⟩
  obtain ⟨A₄, hA₄⟩ : ∃ A₄, A₄ = C₂ * (2 * ν₀ + 1) * Ce := ⟨_, rfl⟩
  obtain ⟨A₅, hA₅⟩ : ∃ A₅, A₅ = 2 * C₂ * (2 * ν₀ + 1) * Ce ^ 2 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hA₁0 : B ≤ A₁ := by rw [hA₁]; linarith [mul_pos hCe0 hC]
  have hA₂0 : 0 ≤ A₂ := by rw [hA₂]; positivity
  have hA₃0 : 0 ≤ A₃ := by rw [hA₃]; positivity
  have hA₄0 : 0 ≤ A₄ := by rw [hA₄]; positivity
  have hA₅0 : 0 ≤ A₅ := by rw [hA₅]; positivity
  obtain ⟨A, hA⟩ : ∃ A, A = ν₀ + 1 + A₁ + A₂ + A₃ + A₄ + A₅ := ⟨_, rfl⟩
  refine ⟨A, max (max κ₁ κ₂) (2 * Ce * C), min (min s₁ s₂) (min 1 (1 / (4 * C))), by linarith,
    by linarith, (hκ₁.trans (le_max_left _ _)).trans (le_max_left _ _), by positivity,
    (min_le_right _ _).trans (min_le_left _ _), fun κ hκ => ?_⟩
  obtain ⟨h₁, hh₁, H1⟩ := H1 κ (((le_max_left _ _).trans (le_max_left _ _)).trans hκ)
  obtain ⟨h₂, hh₂, H2⟩ := H2 κ (((le_max_right _ _).trans (le_max_left _ _)).trans hκ)
  have hκ1 : 1 ≤ κ := (hκ₁.trans (le_max_left _ _)).trans ((le_max_left _ _).trans hκ)
  have hκ0 : 0 < κ := lt_of_lt_of_le one_pos hκ1
  refine ⟨min (min h₁ h₂) (min (1 / κ) (1 / (16 * (ν₀ + 1)))), by positivity,
    fun h hh hlt ν hν μ τ hμ hτ => ?_⟩
  obtain ⟨hlt1, hlt2⟩ := lt_min_iff.mp hlt
  obtain ⟨hlt3, hlt4⟩ := lt_min_iff.mp hlt1
  obtain ⟨hlt5, hlt6⟩ := lt_min_iff.mp hlt2
  obtain ⟨h1F, h1z⟩ := H1 h hh hlt3 ν hν
  have hτ1 : ‖τ‖ ≤ s₁ := (hτ.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hτ2 : ‖τ‖ ≤ s₂ := (hτ.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hτ3 : ‖τ‖ ≤ 1 := (hτ.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hτ4 : ‖τ‖ ≤ 1 / (4 * C) := (hτ.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hκh1 : κ * h ≤ 1 := by
    have := (lt_div_iff₀ hκ0).mp hlt5
    linarith
  have hh16 : h * (16 * (ν₀ + 1)) ≤ 1 := ((lt_div_iff₀ (by positivity)).mp hlt6).le
  have hνh : 0 ≤ ν₀ * h := by positivity
  have hh1 : h ≤ 1 / 16 := by linarith
  have hνs : 2 * |ν| ≤ 1 / 2 := by linarith
  have hsq : 2 * √h ≤ 1 / 2 := by
    have h3 : √h ≤ 1 / 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    linarith
  have X : S3Ctx C Ce κ h ‖τ‖ := ⟨hh, by linarith, hκ1, hκh1, norm_nonneg _, hτ3, hC.le, hCe, hw, by
    rw [le_div_iff₀ (by positivity)] at hτ4
    linarith, (le_max_right _ _).trans hκ⟩
  have X₀ : S3Ctx C Ce κ h 0 := ⟨hh, by linarith, hκ1, hκh1, le_rfl, zero_le_one, hC.le, hCe, hw, by
    norm_num, (le_max_right _ _).trans hκ⟩
  have hz1 : ∀ z ∈ ball (0 : ℂ) 1, ‖z‖ ≤ 1 := fun z hz => (mem_ball_zero_iff.mp hz).le
  have HF : ∀ z ∈ ball (0 : ℂ) 1, SlowModes C κ h ‖τ‖ (ν, 1 / h) (cSF M f μ τ z) := fun z hz =>
    (h1F μ τ z hμ hτ1 (hz1 z hz)).1
  have HG : ∀ z ∈ ball (0 : ℂ) 1, SlowModes C κ h 0 (ν, 1 / h) (cFr M f μ z) := fun z hz =>
    (h1F μ τ z hμ hτ1 (hz1 z hz)).2
  have hcmp : ∀ z ∈ ball (0 : ℂ) 1, S3FrozenCmp M f C₂ κ h ν μ τ z := fun z hz =>
    H2 h hh hlt4 ν hν μ τ z hμ hτ2 (hz1 z hz)
  have hindep : ∀ (z u x x' θ : ℂ), FF M f h ν μ z (u, x, θ) = FF M f h ν μ z (u, x', θ) :=
    fun z u x x' θ => s3_TF_indep s3_cFr_fst u x x' θ
  -- the slow part of the profile
  have hSF : ∀ z x : ℂ, ‖x‖ ≤ 2 * √h → ‖s3_slowS (cSF M f μ τ z) x‖ ≤ 4 * Cf * h := by
    intro z x hx
    refine (hslow μ τ z x (by linarith)).trans ?_
    have h3 : ‖x‖ ^ 2 ≤ 4 * h := by
      calc ‖x‖ ^ 2 ≤ (2 * √h) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
        _ = 4 * h := by rw [mul_pow, Real.sq_sqrt hh.le]; norm_num
    calc Cf * ‖τ‖ * ‖x‖ ^ 2 ≤ Cf * 1 * (4 * h) := by gcongr
      _ = _ := by ring
  have hSG : ∀ z x : ℂ, ‖s3_slowS (cFr M f μ z) x‖ ≤ 4 * Cf * h := fun z x => by
    rw [s3_slowS_cFr, norm_zero]
    positivity
  have h0 : ‖(0 : ℂ)‖ ≤ 1 / 2 := by norm_num
  have hδ : ∀ u ∈ NR κ h, 0 < dltU u := fun u hu => (X.point hu).1
  have hneg : ∀ x : ℂ, ‖x‖ ≤ 2 * √h → ‖-x‖ ≤ 2 * √h := fun x hx => by rwa [norm_neg]
  have hQ : 0 ≤ 4 * Cf := by positivity
  constructor
  case sol =>
    intro z hz
    obtain ⟨b, b', hs, -⟩ := s3_isSol (HF z hz) X.hκh hκh1 s3_cSF_summable
    exact ⟨_, b, b', s3_K_even s3_cSF_neg, hs⟩
  case sol₀ =>
    intro z hz
    obtain ⟨b, b', hs, -⟩ := s3_isSol (HG z hz) X.hκh hκh1 s3_cFr_summable
    exact ⟨_, b, b', s3_K_even s3_cFr_neg, hs⟩
  case joint =>
    exact s3_joint hh X.hκh hκh1 (norm_nonneg _) HF (fun z => s3_cSF_summable) fun k u hu =>
      (h1z μ τ hμ hτ1 k u hu).2.1
  case joint₀ =>
    exact s3_joint hh X.hκh hκh1 le_rfl HG (fun z => s3_cFr_summable) fun k u hu =>
      (h1z μ τ hμ hτ1 k u hu).2.2.2
  case per => exact fun z u x θ => s3_TF_per u x θ
  case per₀ => exact fun z u x θ => s3_TF_per u x θ
  case indep => exact hindep
  case perPi => exact fun u x θ => s3_TF_perPi (s3_cSF_zero_odd hM) u x θ
  case perPi₀ => exact fun u x θ => s3_TF_perPi (s3_cFr_zero_odd hM) u x θ
  case E_le =>
    intro z hz u hu x θ hx hθ
    refine (X.Esym_le (HF z hz) s3_cSF_summable hν₀ hQ hν hu (s3_mem_strip (hx.trans hsq) hθ)
      (hSF z x hx) (hSF z (-x) (hneg x hx))).trans ?_
    have := hδ u hu
    rw [← hB, ← hA₁]
    gcongr
    linarith
  case E_mean =>
    intro z hz u hu x hx
    refine (X.mean_le (HF z hz) s3_cSF_summable hν₀ hQ hν hu
      (by linarith [Complex.abs_im_le_norm x]) (hSF z x hx) (hSF z (-x) (hneg x hx))).trans ?_
    rw [← hB]
    gcongr
    linarith
  case E₀_le =>
    intro z hz u hu x θ hθ
    rw [s3_shift_Esym (hindep z) u x 0 θ]
    refine (X₀.Esym_le (HG z hz) s3_cFr_summable hν₀ hQ hν hu (s3_mem_strip h0 hθ)
      (hSG z 0) (hSG z (-0))).trans ?_
    have := hδ u hu
    rw [← hB, ← hA₁]
    gcongr
    linarith
  case E₀_mean =>
    intro z hz u hu x
    simp only [s3_shift_Esym (hindep z) u x 0]
    refine (X₀.mean_le (HG z hz) s3_cFr_summable hν₀ hQ hν hu (by simp)
      (hSG z 0) (hSG z (-0))).trans ?_
    rw [← hB]
    gcongr
    linarith
  case cmpE =>
    intro z hz u hu x θ hx hθ
    refine (s3_cmpE X hC₂.le hν₀ hν (HF z hz) (HG z hz) (hcmp z hz) hu hx (hx.trans hνs)
      hθ).trans ?_
    have := hδ u hu
    rw [← hA₄]
    gcongr
    linarith
  case cmpD =>
    intro z hz u hu x θ hx hθ
    refine (s3_cmpD X hC₂.le hν₀ hν (hcmp z hz) hu hx (hx.trans hνs) hθ).trans ?_
    have := hδ u hu
    rw [← hA₅]
    gcongr
    linarith
  case D_le =>
    intro z hz u hu x θ hx hθ
    refine (X.DD_le (HF z hz) hu (s3_mem_strip (hx.trans hsq) hθ)).trans ?_
    have := hδ u hu
    rw [← hA₂]
    gcongr
    linarith
  case D₀_le =>
    intro z hz u hu x θ hθ
    rw [s3_shift_DD (hindep z) u x 0 θ]
    refine (X₀.DD_le (HG z hz) hu (s3_mem_strip h0 hθ)).trans ?_
    have := hδ u hu
    rw [← hA₂]
    gcongr
    linarith
  case dD₀_le =>
    intro z hz u hu x θ hθ
    rw [s3_shift_dirD (fun u x x' θ => s3_shift_DD (hindep z) u x x' θ) (1, 0, 0) u x 0 θ]
    refine (X₀.dDD_le (HG z hz) s3_cFr_summable hu (s3_mem_strip h0 hθ)).trans ?_
    have := hδ u hu
    rw [← hA₃]
    gcongr
    linarith

end Separatrix.Dynamics.Cyl
