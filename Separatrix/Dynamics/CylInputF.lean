module

public import Separatrix.Dynamics.CylInputE

/-!
# S3, sixth part: the bounds in the neighbourhood `NR κ h` of the segment

* `S3Ctx`: the relations between the constants; none of the resulting bounds contains `κ`.
* `S3Ctx.mE_le`, `S3Ctx.mean_le`: `|⟨E⟩| ≤ B((h/δ)² + h)`.
* `S3Ctx.Esym_le`: `|E| ≤ (3B + C_e C)h/δ`.
* `S3Ctx.DD_le`, `S3Ctx.dDD_le`: `|𝒟| ≤ 4C_e²C/δ²`, `|∂_u 𝒟| ≤ 2C_e²(1 + C_e)C/δ²`.
* `s3_cmp_Esym`, `s3_cmp_DD`: the differences of the fields and of `𝒟` for two solutions.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics.Cyl

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-- The relations between the constants: `C` is the constant of `SlowModes`, `C_e` the constant of
the elementary bounds of `ψ₀` and `tanh`; `s` is small and `κ` large with respect to them. -/
structure S3Ctx (C Ce κ h s : ℝ) : Prop where
  hh : 0 < h
  hh1 : h ≤ 1
  hκ : 1 ≤ κ
  hκh1 : κ * h ≤ 1
  hs : 0 ≤ s
  hs1 : s ≤ 1
  hC : 0 ≤ C
  hCe : 1 ≤ Ce
  hw : ∀ u : ℂ, 0 < dltU u → |u.re| ≤ 1 / 8 * dltU u →
    ‖psi0 u‖ ≤ Ce / dltU u ∧ 1 + ‖Complex.tanh u‖ ≤ Ce / dltU u
  hsC : s * C ≤ 1 / 4
  hκC : 2 * Ce * C ≤ κ

section

variable {C Ce κ h s : ℝ}

theorem S3Ctx.hκh (X : S3Ctx C Ce κ h s) : 0 < κ * h :=
  mul_pos (lt_of_lt_of_le one_pos X.hκ) X.hh

/-- The weights at a point of `NR κ h`. -/
theorem S3Ctx.point (X : S3Ctx C Ce κ h s) {u : ℂ} (hu : u ∈ NR κ h) :
    0 < dltU u ∧ 0 < h / dltU u ∧ h / dltU u ≤ 1 / 2 ∧ h ≤ 2 * (h / dltU u) ∧
      h * (1 + ‖Complex.tanh u‖) ≤ Ce * (h / dltU u) ∧
      (s + h * (1 + ‖Complex.tanh u‖)) * C ≤ 1 / 2 ∧ ‖psi0 u‖ ^ 2 ≤ Ce ^ 2 / dltU u ^ 2 := by
  obtain ⟨-, -, hδ, hre, hδ2, hδa⟩ := s3_NR X.hκh hu
  obtain ⟨h1, h2⟩ := X.hw u hδ hre
  have hh := X.hh
  have hC := X.hC
  have hκ0 : 0 < κ := lt_of_lt_of_le one_pos X.hκ
  have hCe0 : 0 ≤ Ce := zero_le_one.trans X.hCe
  have hr : 0 < h / dltU u := div_pos hh hδ
  have hrκ : κ * (h / dltU u) ≤ 1 / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hδ]
    linarith
  have hr2 : h / dltU u ≤ 1 / 2 := by
    refine le_trans ?_ hrκ
    exact le_mul_of_one_le_left hr.le X.hκ
  have h3 : h * (1 + ‖Complex.tanh u‖) ≤ Ce * (h / dltU u) := by
    calc h * (1 + ‖Complex.tanh u‖) ≤ h * (Ce / dltU u) := by gcongr
      _ = _ := by ring
  refine ⟨hδ, hr, hr2, ?_, h3, ?_, ?_⟩
  · rw [← mul_div_assoc, le_div_iff₀ hδ]
    calc h * dltU u ≤ h * 2 := mul_le_mul_of_nonneg_left (hδa.trans aSing_lt_two.le) hh.le
      _ = 2 * h := mul_comm _ _
  · have h4 : h * (1 + ‖Complex.tanh u‖) * C ≤ 1 / 4 := by
      calc h * (1 + ‖Complex.tanh u‖) * C ≤ Ce * (h / dltU u) * C := by gcongr
        _ = (2 * Ce * C) * (h / dltU u) / 2 := by ring
        _ ≤ κ * (h / dltU u) / 2 := by
            have := X.hκC
            gcongr
        _ ≤ 1 / 4 := by linarith
    have := X.hsC
    linarith [add_mul s (h * (1 + ‖Complex.tanh u‖)) C]
  · rw [← div_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2

variable {ω : ℝ × ℝ} {c : ℤ × ℤ → ℂ}

/-- **The mean of `E^u` near the segment**: `|⟨E^u⟩| ≤ B((h/δ)² + h)` with
`B = Q + 4ν₀C + (C_e C)²` if `|S(x)| ≤ Qh`. -/
theorem S3Ctx.mE_le (X : S3Ctx C Ce κ h s) (H : SlowModes C κ h s ω c)
    (hc : Summable fun k => Two.wtS 2 k * ‖c k‖) {ν₀ Q : ℝ} (hν₀ : 0 ≤ ν₀) (hQ : 0 ≤ Q)
    (hν : |ω.1| ≤ ν₀ * h) {u x : ℂ} (hu : u ∈ NR κ h) (hx : |x.im| < 1)
    (hS : ‖s3_slowS c x‖ ≤ Q * h) :
    ‖s3_mE c ω u x‖ ≤ (Q + 4 * ν₀ * C + (Ce * C) ^ 2) * ((h / dltU u) ^ 2 + h) := by
  obtain ⟨hδ, hr, hr2, hhr, ht, hsm, -⟩ := X.point hu
  have hh := X.hh
  have hC := X.hC
  have hCe0 : 0 ≤ Ce := zero_le_one.trans X.hCe
  have h1 := s3_mE_le H hh X.hκh X.hs hc (s3_NR X.hκh hu).1 hx hsm
  obtain ⟨r, hrd⟩ : ∃ r, r = h / dltU u := ⟨_, rfl⟩
  rw [← hrd] at hr hr2 hhr ht ⊢
  have h2 : 2 * |ω.1| * (s + h) * C ≤ 4 * ν₀ * C * h := by
    have h3 : s + h ≤ 2 := by linarith [X.hs1, X.hh1]
    have h4 : 0 ≤ s + h := by linarith [X.hs]
    calc 2 * |ω.1| * (s + h) * C ≤ 2 * (ν₀ * h) * 2 * C := by gcongr
      _ = _ := by ring
  have h3 : (h * (1 + ‖Complex.tanh u‖) * C) ^ 2 ≤ (Ce * C) ^ 2 * r ^ 2 := by
    calc (h * (1 + ‖Complex.tanh u‖) * C) ^ 2 ≤ (Ce * r * C) ^ 2 := by gcongr
      _ = _ := by ring
  have h4 : 0 ≤ Q + 4 * ν₀ * C := by positivity
  have h5 : 0 ≤ (Ce * C) ^ 2 := by positivity
  have h6 : 0 ≤ r ^ 2 := by positivity
  have h7 := mul_nonneg h4 h6
  have h8 := mul_nonneg h5 hh.le
  calc ‖s3_mE c ω u x‖ ≤ Q * h + 4 * ν₀ * C * h + (Ce * C) ^ 2 * r ^ 2 := by linarith
    _ ≤ Q * h + 4 * ν₀ * C * h + (Ce * C) ^ 2 * r ^ 2
        + ((Q + 4 * ν₀ * C) * r ^ 2 + (Ce * C) ^ 2 * h) := le_add_of_nonneg_right (by linarith)
    _ = _ := by ring

/-- **The mean of the symmetrized field near the segment.** -/
theorem S3Ctx.mean_le (X : S3Ctx C Ce κ h s) (H : SlowModes C κ h s ω c)
    (hc : Summable fun k => Two.wtS 2 k * ‖c k‖) {ν₀ Q : ℝ} (hν₀ : 0 ≤ ν₀) (hQ : 0 ≤ Q)
    (hν : |ω.1| ≤ ν₀ * h) {u x : ℂ} (hu : u ∈ NR κ h) (hx : |x.im| < 1)
    (hS : ‖s3_slowS c x‖ ≤ Q * h) (hS' : ‖s3_slowS c (-x)‖ ≤ Q * h) :
    ‖fcoeff (fun θ => Esym (Two.TF c ω) (u, x, θ)) 0‖
      ≤ (Q + 4 * ν₀ * C + (Ce * C) ^ 2) * ((h / dltU u) ^ 2 + h) := by
  obtain ⟨hu1, hu2, -⟩ := s3_NR X.hκh hu
  have hx' : |(-x).im| < 1 := by rwa [Complex.neg_im, abs_neg]
  have h1 := X.mE_le H hc hν₀ hQ hν hu hx hS
  have h2 := X.mE_le H hc hν₀ hQ hν (neg_mem_Uset hu) hx' hS'
  rw [dltU_neg] at h2
  rw [s3_fcoeff_Esym H X.hh X.hκh X.hκh1 X.hs hc hu1 hu2 hx, norm_div, Complex.norm_ofNat,
    div_le_iff₀ (by norm_num)]
  refine (norm_add_le _ _).trans ?_
  linarith

/-- **The symmetrized field near the segment.** -/
theorem S3Ctx.Esym_le (X : S3Ctx C Ce κ h s) (H : SlowModes C κ h s ω c)
    (hc : Summable fun k => Two.wtS 2 k * ‖c k‖) {ν₀ Q : ℝ} (hν₀ : 0 ≤ ν₀) (hQ : 0 ≤ Q)
    (hν : |ω.1| ≤ ν₀ * h) {u x θ : ℂ} (hu : u ∈ NR κ h) (hα : (x, θ) ∈ polyStrip 1)
    (hS : ‖s3_slowS c x‖ ≤ Q * h) (hS' : ‖s3_slowS c (-x)‖ ≤ Q * h) :
    ‖Esym (Two.TF c ω) (u, x, θ)‖
      ≤ (3 * (Q + 4 * ν₀ * C + (Ce * C) ^ 2) + Ce * C) * h / dltU u := by
  obtain ⟨hu1, hu2, -⟩ := s3_NR X.hκh hu
  have hα' : (-x, -θ) ∈ polyStrip 1 := Two.neg_mem_polyStrip hα
  have h1 := X.mE_le H hc hν₀ hQ hν hu hα.1 hS
  have h2 := X.mE_le H hc hν₀ hQ hν (neg_mem_Uset hu) hα'.1 hS'
  have h3 := s3_oE_le H X.hh X.hκh hu1 hα
  have h4 := s3_oE_le H X.hh X.hκh hu2 hα'
  rw [dltU_neg] at h2
  rw [Complex.tanh_neg, norm_neg] at h4
  obtain ⟨hδ, hr, hr2, hhr, ht, -, -⟩ := X.point hu
  have hC := X.hC
  have hCe0 : 0 ≤ Ce := zero_le_one.trans X.hCe
  have h5 : h * (1 + ‖Complex.tanh u‖) * C ≤ Ce * (h / dltU u) * C := by gcongr
  rw [mul_div_assoc]
  obtain ⟨r, hrd⟩ : ∃ r, r = h / dltU u := ⟨_, rfl⟩
  rw [← hrd] at hr hr2 hhr h1 h2 h5 ⊢
  obtain ⟨B, hB⟩ : ∃ B, B = Q + 4 * ν₀ * C + (Ce * C) ^ 2 := ⟨_, rfl⟩
  rw [← hB] at h1 h2 ⊢
  have hB0 : 0 ≤ B := by
    rw [hB]
    positivity
  have h6 : r ^ 2 + h ≤ 3 * r := by
    have h8 : r * r ≤ r * (1 / 2) := mul_le_mul_of_nonneg_left hr2 hr.le
    rw [sq]
    linarith
  have h7 : B * (r ^ 2 + h) ≤ B * (3 * r) := mul_le_mul_of_nonneg_left h6 hB0
  rw [s3_Esym_eq H X.hh X.hκh X.hκh1 X.hs hc hu1 hu2 hα, norm_div, Complex.norm_ofNat,
    div_le_iff₀ (by norm_num)]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
  linarith

/-- **The function `𝒟` near the segment.** -/
theorem S3Ctx.DD_le (X : S3Ctx C Ce κ h s) (H : SlowModes C κ h s ω c) {u x θ : ℂ}
    (hu : u ∈ NR κ h) (hα : (x, θ) ∈ polyStrip 1) :
    ‖DD (Two.TF c ω) (u, x, θ)‖ ≤ 4 * Ce ^ 2 * C / dltU u ^ 2 := by
  obtain ⟨hu1, hu2, -⟩ := s3_NR X.hκh hu
  obtain ⟨hδ, -, -, -, -, -, hψ⟩ := X.point hu
  have hC := X.hC
  have h1 : s + h ≤ 2 := by linarith [X.hs1, X.hh1]
  have h2 : 0 ≤ s + h := by linarith [X.hs, X.hh]
  refine (s3_DD_le H X.hh X.hs hu1 hu2 hα).trans ?_
  calc 2 * (‖psi0 u‖ ^ 2 * (s + h) * C) ≤ 2 * (Ce ^ 2 / dltU u ^ 2 * 2 * C) := by gcongr
    _ = _ := by ring

/-- **The derivative `∂_u 𝒟` near the segment.** -/
theorem S3Ctx.dDD_le (X : S3Ctx C Ce κ h s) (H : SlowModes C κ h s ω c)
    (hc : Summable fun k => Two.wtS 2 k * ‖c k‖) {u x θ : ℂ}
    (hu : u ∈ NR κ h) (hα : (x, θ) ∈ polyStrip 1) :
    ‖dirD (1, 0, 0) (DD (Two.TF c ω)) (u, x, θ)‖
      ≤ 2 * Ce ^ 2 * (1 + Ce) * C / dltU u ^ 2 := by
  obtain ⟨hu1, hu2, -⟩ := s3_NR X.hκh hu
  obtain ⟨hδ, hr, hr2, -, ht, -, hψ⟩ := X.point hu
  have hC := X.hC
  have hh := X.hh
  have hs := X.hs
  have hCe0 : 0 ≤ Ce := zero_le_one.trans X.hCe
  have h1 : s + h * (1 + ‖Complex.tanh u‖) ≤ 1 + Ce := by
    have h2 : Ce * (h / dltU u) ≤ Ce * 1 :=
      mul_le_mul_of_nonneg_left (hr2.trans (by norm_num)) hCe0
    linarith [X.hs1]
  refine (s3_dDD_le H X.hh X.hκh X.hκh1 X.hs hc hu1 hu2 hα).trans ?_
  calc 2 * (‖psi0 u‖ ^ 2 * (s + h * (1 + ‖Complex.tanh u‖)) * C)
      ≤ 2 * (Ce ^ 2 / dltU u ^ 2 * (1 + Ce) * C) := by gcongr
    _ = _ := by ring

/-! ## The comparison of two solutions -/

/-- The difference of the symmetrized fields through the difference of the derivatives `∂_u F`. -/
theorem s3_cmp_Esym {F G : ℂ × ℂ × ℂ → ℂ} {p : ℂ × ℂ × ℂ} {B : ℝ} (hψ : psi0 p.1 ≠ 0)
    (h1 : ‖dirD (1, 0, 0) F p - dirD (1, 0, 0) G p‖ ≤ ‖psi0 p.1‖ ^ 2 * B)
    (h2 : ‖dirD (1, 0, 0) F (-p) - dirD (1, 0, 0) G (-p)‖ ≤ ‖psi0 p.1‖ ^ 2 * B) :
    ‖Esym F p - Esym G p‖ ≤ B := by
  have hp : 0 < ‖psi0 p.1‖ ^ 2 := by
    have := norm_pos_iff.mpr hψ
    positivity
  have e : Esym F p - Esym G p = ((dirD (1, 0, 0) F p - dirD (1, 0, 0) G p)
      + (dirD (1, 0, 0) F (-p) - dirD (1, 0, 0) G (-p))) / psi0 p.1 ^ 2 / 2 := by
    unfold Esym Two.Efun
    rw [Prod.fst_neg, psi0_neg]
    ring
  rw [e, norm_div, norm_div, norm_pow, Complex.norm_ofNat, div_le_iff₀ (by norm_num),
    div_le_iff₀ hp]
  refine (norm_add_le _ _).trans ?_
  linarith

/-- The difference of the functions `𝒟`. -/
theorem s3_cmp_DD {F G : ℂ × ℂ × ℂ → ℂ} {p : ℂ × ℂ × ℂ} {B : ℝ} (h1 : ‖F p - G p‖ ≤ B)
    (h2 : ‖F (-p) - G (-p)‖ ≤ B) : ‖DD F p - DD G p‖ ≤ 2 * B := by
  have e : DD F p - DD G p = (F p - G p) + (F (-p) - G (-p)) := by
    unfold DD
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  linarith

end

end Separatrix.Dynamics.Cyl
