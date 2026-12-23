module

public import Separatrix.Dynamics.CylSlowB

/-!
# S1, part c. The modes for a profile with a slow part of fixed size

* `s1_Glam_psi`, `s1_Glam_AC_le`, `s1_NT_le`: the pieces of `T₁,k = G_λ[c_kψ₀²/2] - G_λ[N(W)_k]`.
* `s1_modes_gen`: **the modes `W_k`, `T₁,k`** for all profiles `c` with `|c_k| ≤ s a_k` for `k₂ = 0`
  and `|c_k| ≤ a_k` for `k₂ ≠ 0`: the mode equations, the bounds in the weights `m_s`, `h m` and
  `|ψ₀|²(s + h)` with a common majorant, the holomorphic dependence on a parameter.
* `s1_slowModes_gen`: the same in the form of the structure `SlowModes`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics.Cyl

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-! ## The pieces of `T₁,k` -/

/-- **`G_λ` in the weight `|ψ₀|²`**: `(1 + |λ|)|G_λ[f]| ≤ C|ψ₀|² S` if `|f| ≤ |ψ₀|² S` on `D`. -/
theorem s1_Glam_psi {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ κ h : ℝ, 0 < κ * h → ∀ (lam : ℝ) (f : ℂ → ℂ) (S : ℝ), 0 ≤ S →
      (∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖f v‖ ≤ ‖psi0 v‖ ^ 2 * S) →
      ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, (1 + |lam|) * ‖Glam lam f u‖ ≤ C * (‖psi0 u‖ ^ 2 * S) := by
  obtain ⟨C, hC, h1⟩ := psi0_sq_ray hϱ1 hϱ
  refine ⟨4 * C + 1, by positivity, fun κ h hκh lam f S hS hf u hu => ?_⟩
  have h2 := (s1_Glam_weight hϱ (w := fun u => ‖psi0 u‖ ^ 2) (fun u => by positivity) hC
    (h1 κ h hκh) lam hS hf hu).1
  refine h2.trans ?_
  have : 0 ≤ ‖psi0 u‖ ^ 2 * S := by positivity
  nlinarith

/-- **The linear part of `T₁,k`**: `|G_λ[c_kψ₀²/2]| ≤ C|ψ₀|²(s + h)a_k`. -/
theorem s1_Glam_AC_le {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ κ h s : ℝ, 0 < h → 0 < κ * h → 0 ≤ s → ∀ (ω : ℝ × ℝ) (c : ℤ × ℤ → ℂ)
      (a : ℤ × ℤ → ℝ), (∀ k, 0 ≤ a k) → (∀ k : ℤ × ℤ, k.2 = 0 → ‖c k‖ ≤ s * a k) →
      (∀ k : ℤ × ℤ, k.2 ≠ 0 → ‖c k‖ ≤ a k) →
      (∀ k : ℤ × ℤ, k.2 ≠ 0 → a k ≠ 0 → 1 ≤ 2 * (|lamK ω k| * h)) →
      ∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h,
        ‖Glam (lamK ω k) (AC (c k)) u‖ ≤ ‖psi0 u‖ ^ 2 * (s + h) * (C * a k) := by
  obtain ⟨C, hC, h1⟩ := s1_Glam_psi hϱ1 hϱ
  refine ⟨2 * C, by positivity, ?_⟩
  intro κ h s hh hκh hs ω c a ha0 hslow hfast hlam k u hu
  have hak := ha0 k
  rw [Two.AC_eq_mul, Glam_const_mul, norm_mul]
  have b1 := h1 κ h hκh (lamK ω k) (AC 1) 1 zero_le_one (fun v _ => by
    unfold AC
    rw [one_mul, norm_div, norm_pow, Complex.norm_ofNat, mul_one]
    have : 0 ≤ ‖psi0 v‖ ^ 2 := by positivity
    linarith) u hu
  obtain ⟨X, hX⟩ : ∃ X, X = ‖Glam (lamK ω k) (AC 1) u‖ := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = ‖psi0 u‖ ^ 2 := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := hX ▸ norm_nonneg _
  have hp0 : 0 ≤ p := by rw [hp]; positivity
  rw [← hX, ← hp, mul_one] at b1
  rw [← hX, ← hp]
  have hl0 := abs_nonneg (lamK ω k)
  by_cases hk : k.2 = 0
  · have b2 : X ≤ C * p := by nlinarith [mul_nonneg hl0 hX0]
    calc ‖c k‖ * X ≤ (s * a k) * (C * p) := mul_le_mul (hslow k hk) b2 hX0 (by positivity)
      _ = p * s * (C * a k) := by ring
      _ ≤ p * (s + h) * (2 * C * a k) := by
          gcongr
          · linarith
          · linarith
  · by_cases hz : a k = 0
    · have : ‖c k‖ ≤ 0 := hz ▸ hfast k hk
      have h0 : ‖c k‖ = 0 := le_antisymm this (norm_nonneg _)
      rw [h0, hz]
      simp
    · have b2 : |lamK ω k| * X ≤ C * p := by nlinarith
      have b3 : X ≤ 2 * h * (C * p) := by
        calc X = 1 * X := (one_mul X).symm
          _ ≤ 2 * (|lamK ω k| * h) * X := mul_le_mul_of_nonneg_right (hlam k hk hz) hX0
          _ = 2 * h * (|lamK ω k| * X) := by ring
          _ ≤ 2 * h * (C * p) := mul_le_mul_of_nonneg_left b2 (by positivity)
      calc ‖c k‖ * X ≤ a k * (2 * h * (C * p)) := mul_le_mul (hfast k hk) b3 hX0 hak
        _ = p * h * (2 * C * a k) := by ring
        _ ≤ p * (s + h) * (2 * C * a k) := by
            gcongr
            linarith

/-- **The nonlinear term** in the weight `m_s`: `|N(W)_k| ≤ m_s c (S ⋆ S)_k` if `|W_k| ≤ m_s S_k`
and `m_s/(2|ψ₀|²) ≤ c`. -/
theorem s1_NT_le {D : Set ℂ} {s h σ c Mb : ℝ} (hσ : 0 ≤ σ) (hD : IsOpen D) (hs : 0 ≤ s)
    (hh : 0 ≤ h) (hmb : ∀ u ∈ D, s1mS s h u ≤ Mb) (hc : 0 ≤ c)
    (hq : DifferentiableOn ℂ (fun v => (2 * psi0 v ^ 2)⁻¹) D)
    (hqm : ∀ v ∈ D, ‖(2 * psi0 v ^ 2)⁻¹‖ * s1mS s h v ≤ c) {W : ℤ × ℤ → ℂ → ℂ} {S : ℤ × ℤ → ℝ}
    (hd : Two.Dom D (s1mS s h) σ W S) (k : ℤ × ℤ) :
    DifferentiableOn ℂ (fun v => (∑' l, W l v * W (k - l) v) / (2 * psi0 v ^ 2)) D ∧
      ∀ v ∈ D, ‖(∑' l, W l v * W (k - l) v) / (2 * psi0 v ^ 2)‖
        ≤ s1mS s h v * (c * Two.convS S S k) := by
  have h1 := Two.Dom.of_bil hσ hD (s1mS_nonneg hs hh) hmb hc hq hqm hd hd
  have e : ∀ v, (∑' l, W l v * W (k - l) v) / (2 * psi0 v ^ 2)
      = Two.bil (fun v => (2 * psi0 v ^ 2)⁻¹) W W k v := fun v => by
    unfold Two.bil
    rw [div_eq_mul_inv, mul_comm]
  refine ⟨(h1.holo k).congr fun v _ => e v, fun v hv => ?_⟩
  rw [e v]
  exact h1.bound k v hv

/-! ## The mode equations and the parameter -/

/-- **The mode equations** from the fixed point equation `W = w₀ - B[N(W)]`. -/
theorem s1_mode_eqs {ϱ₁ ϱ₂ κ h : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) (hκh : 0 < κ * h)
    {c : ℤ × ℤ → ℂ} {ω : ℝ × ℝ} {t : ℤ × ℤ → ℝ} (ht0 : ∀ k, 0 ≤ t k)
    (hNd : ∀ k, DifferentiableOn ℂ (Two.NT c ω k) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h))
    (hNb : ∀ k, ∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖Two.NT c ω k v‖ ≤ mWeight v * t k)
    (hfix : ∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, Two.WT c ω k u
      = Two.w0T c ω k u - Blam (lamK ω k) (Two.NT c ω k) u) :
    (∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, HasDerivAt (Two.T1T c ω k) (Two.WT c ω k u) u) ∧
      ∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, Two.WT c ω k u + I * lamK ω k * Two.T1T c ω k u
        = c k * psi0 u ^ 2 / 2
          - (∑' l, Two.WT c ω l u * Two.WT c ω (k - l) u) / (2 * psi0 u ^ 2) := by
  obtain ⟨CG, -, hG⟩ := Glam_props hϱ1 hϱ
  refine ⟨fun k u hu => ?_, fun k u hu => ?_⟩
  · have h1 := (hG κ h hκh (lamK ω k) (AC (c k)) ‖c k‖ (norm_nonneg _)
      (Two.AC_differentiableOn hϱ1 hκh.le (c k)) (fun v _ => Two.norm_AC_le (c k) v) u hu).1
    have h2 := (hG κ h hκh (lamK ω k) (Two.NT c ω k) (t k) (ht0 k) (hNd k) (hNb k) u hu).1
    rw [hfix k u hu]
    exact h1.sub h2
  · rw [hfix k u hu]
    unfold Two.w0T Two.T1T Blam
    change _ = AC (c k) u - Two.NT c ω k u
    ring

/-- **The holomorphic dependence of `T₁,k` on a parameter**, given the one of the modes `W_k`. -/
theorem s1_T1T_param {ϱ₁ ϱ₂ κ h σ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) (hκh : 0 < κ * h)
    (hσ : 0 ≤ σ) {m : ℂ → ℝ} (hm : ∀ u, 0 ≤ m u) {ω : ℝ × ℝ} {S t : ℤ × ℤ → ℝ}
    (ht0 : ∀ k, 0 ≤ t k) {Z : Set ℂ} (hZ : IsOpen Z) {c : ℂ → ℤ × ℤ → ℂ}
    (hc : ∀ k, DifferentiableOn ℂ (fun ζ => c ζ k) Z)
    (hdom : ∀ ζ ∈ Z, Two.Dom (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) m σ (Two.WT (c ζ) ω) S)
    (hW : ∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, DifferentiableOn ℂ (fun ζ => Two.WT (c ζ) ω k u) Z)
    (hNd : ∀ ζ ∈ Z, ∀ k, DifferentiableOn ℂ (Two.NT (c ζ) ω k) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h))
    (hNb : ∀ ζ ∈ Z, ∀ k, ∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖Two.NT (c ζ) ω k v‖ ≤ mWeight v * t k)
    (k : ℤ × ℤ) {u : ℂ} (hu : u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h) :
    DifferentiableOn ℂ (fun ζ => Two.T1T (c ζ) ω k u) Z := by
  rcases Z.eq_empty_or_nonempty with hZe | ⟨ζ₀, hζ₀⟩
  · rw [hZe]
    exact differentiableOn_empty
  have hd0 := hdom ζ₀ hζ₀
  have hNz : ∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, DifferentiableOn ℂ (fun ζ => Two.NT (c ζ) ω k v) Z := by
    intro v hv
    unfold Two.NT
    refine DifferentiableOn.div_const ?_ _
    obtain ⟨hconv, -, -⟩ := Two.weighted_conv_le hσ hd0.nonneg hd0.nonneg hd0.summ hd0.summ
    refine differentiableOn_tsum_of_summable_norm
      (u := fun l => m v ^ 2 * (S l * S (k - l))) ((hconv k).mul_left _)
      (fun l => (hW l v hv).mul (hW (k - l) v hv)) hZ ?_
    intro l ζ hζ
    have hd := hdom ζ hζ
    rw [norm_mul]
    calc ‖Two.WT (c ζ) ω l v‖ * ‖Two.WT (c ζ) ω (k - l) v‖
        ≤ (m v * S l) * (m v * S (k - l)) :=
          mul_le_mul (hd.bound l v hv) (hd.bound (k - l) v hv) (norm_nonneg _)
            (mul_nonneg (hm v) (hd.nonneg l))
      _ = m v ^ 2 * (S l * S (k - l)) := by ring
  unfold Two.T1T
  refine DifferentiableOn.sub ?_ ?_
  · have e : (fun ζ => Glam (lamK ω k) (AC (c ζ k)) u)
        = fun ζ => c ζ k * Glam (lamK ω k) (AC 1) u := by
      funext ζ
      rw [Two.AC_eq_mul, Glam_const_mul]
    rw [e]
    exact (hc k).mul_const _
  · exact Glam_holo_param hϱ1 hϱ hκh hZ (lamK ω k) (fun ζ => Two.NT (c ζ) ω k) (t k) (ht0 k)
      (fun ζ hζ => hNd ζ hζ k) (fun ζ hζ => hNb ζ hζ k) hNz hu

/-! ## The modes -/

/-- The hypotheses on a profile `c`: the slow harmonics are bounded by `s a_k`, the fast ones by
`a_k`. -/
structure S1ProfLe (s : ℝ) (a : ℤ × ℤ → ℝ) (c : ℤ × ℤ → ℂ) : Prop where
  slow : ∀ k : ℤ × ℤ, k.2 = 0 → ‖c k‖ ≤ s * a k
  fast : ∀ k : ℤ × ℤ, k.2 ≠ 0 → ‖c k‖ ≤ a k

/-- **The modes of the solution for a profile with a slow part of size `s`.** There are `K₀, C`,
depending only on `ϱ₁, ϱ₂`, such that if `K₀(s + 1/κ)‖a‖ ≤ 1`, `κh ≤ 1` and `|λ_k| ≥ 1/(2h)` for the
fast harmonics with `a_k ≠ 0`, then for all profiles `c` with `S1ProfLe s a c` the functions
`W_k`, `T₁,k` satisfy the mode equations and the bounds with a common majorant `S`,
`‖S‖ ≤ C‖a‖`; they depend holomorphically on a parameter if `c` does. -/
theorem s1_modes_gen {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ K₀ C : ℝ, 1 ≤ K₀ ∧ 0 < C ∧ ∀ κ h s σ : ℝ, 0 < h → 0 < κ → κ * h ≤ 1 → 0 ≤ s → 0 ≤ σ →
      ∀ (ω : ℝ × ℝ) (a : ℤ × ℤ → ℝ), (∀ k, 0 ≤ a k) → (Summable fun k => Two.wtS σ k * a k) →
      K₀ * ((s + 1 / κ) * Two.nrmS σ a) ≤ 1 →
      (∀ k : ℤ × ℤ, k.2 ≠ 0 → a k ≠ 0 → 1 ≤ 2 * (|lamK ω k| * h)) →
      ∃ S : ℤ × ℤ → ℝ, (∀ k, 0 ≤ S k) ∧ (Summable fun k => Two.wtS σ k * S k) ∧
        Two.nrmS σ S ≤ C * Two.nrmS σ a ∧
        (∀ c : ℤ × ℤ → ℂ, S1ProfLe s a c →
          (∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, HasDerivAt (Two.T1T c ω k) (Two.WT c ω k u) u) ∧
          (∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, Two.WT c ω k u + I * lamK ω k * Two.T1T c ω k u
            = c k * psi0 u ^ 2 / 2
              - (∑' l, Two.WT c ω l u * Two.WT c ω (k - l) u) / (2 * psi0 u ^ 2)) ∧
          (∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖Two.WT c ω k u‖ ≤ s1mSF s h k u * S k) ∧
          ∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖Two.T1T c ω k u‖ ≤ ‖psi0 u‖ ^ 2 * (s + h) * S k) ∧
        ∀ Z : Set ℂ, IsOpen Z → ∀ c : ℂ → ℤ × ℤ → ℂ, (∀ ζ ∈ Z, S1ProfLe s a (c ζ)) →
          (∀ k, DifferentiableOn ℂ (fun ζ => c ζ k) Z) →
          ∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, DifferentiableOn ℂ (fun ζ => Two.WT (c ζ) ω k u) Z ∧
            DifferentiableOn ℂ (fun ζ => Two.T1T (c ζ) ω k u) Z := by
  obtain ⟨CB, C₃, hCB, hC₃, hfix⟩ := s1_fix hϱ1 hϱ
  obtain ⟨CB', C₃', -, hC₃', hops⟩ := s1_ops_bounds hϱ1 hϱ
  obtain ⟨C₂, hC₂, hw0⟩ := s1_w0T_le hϱ1 hϱ
  obtain ⟨C₄, hC₄, hGN⟩ := s1_Glam_mS hϱ1 hϱ
  obtain ⟨C₅, hC₅, hGA⟩ := s1_Glam_AC_le hϱ1 hϱ
  obtain ⟨M₁, hM₁, hmbd⟩ := mWeight_bounded_D hϱ1 hϱ
  have hCB0 : 0 < CB := by linarith
  obtain ⟨K₀, hK₀⟩ : ∃ K₀, K₀ = 8 * CB * C₂ * (1 + C₃) + 4 * C₂ * (1 + C₃') + 1 := ⟨_, rfl⟩
  refine ⟨K₀, 2 * C₂ + C₅ + C₄ * C₂, ?_, by positivity, ?_⟩
  · rw [hK₀]
    have h1 : 0 ≤ 8 * CB * C₂ * (1 + C₃) := by positivity
    have h2 : 0 ≤ 4 * C₂ * (1 + C₃') := by positivity
    linarith
  intro κ h s σ hh hκ hκh1 hs hσ ω a ha0 has hsm hlam
  have hκh : 0 < κ * h := mul_pos hκ hh
  obtain ⟨N, hN⟩ : ∃ N, N = Two.nrmS σ a := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := hN ▸ Two.nrmS_nonneg ha0
  rw [← hN] at hsm ⊢
  have hX0 : 0 ≤ (s + 1 / κ) * N := by positivity
  -- the smallness conditions
  have hsm1 : CB * ((s + C₃ / κ) / 2) * (2 * (C₂ * N)) ≤ 1 / 8 := by
    have h1 : s + C₃ / κ ≤ (1 + C₃) * (s + 1 / κ) := by
      have e : (1 + C₃) * (s + 1 / κ) = s + C₃ / κ + (C₃ * s + 1 / κ) := by ring
      rw [e]
      have : 0 ≤ C₃ * s + 1 / κ := by positivity
      linarith
    have h2 : 8 * CB * C₂ * (1 + C₃) * ((s + 1 / κ) * N) ≤ K₀ * ((s + 1 / κ) * N) := by
      apply mul_le_mul_of_nonneg_right _ hX0
      rw [hK₀]
      have : 0 ≤ 4 * C₂ * (1 + C₃') := by positivity
      linarith
    calc CB * ((s + C₃ / κ) / 2) * (2 * (C₂ * N)) = CB * C₂ * N * (s + C₃ / κ) := by ring
      _ ≤ CB * C₂ * N * ((1 + C₃) * (s + 1 / κ)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 8 * CB * C₂ * (1 + C₃) * ((s + 1 / κ) * N) / 8 := by ring
      _ ≤ 1 / 8 := by linarith
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = (s + C₃' / κ) / 2 := ⟨_, rfl⟩
  have hc₀0 : 0 ≤ c₀ := by rw [hc₀]; positivity
  have hsm2 : c₀ * (4 * (C₂ * N)) ≤ 1 := by
    have h1 : s + C₃' / κ ≤ (1 + C₃') * (s + 1 / κ) := by
      have e : (1 + C₃') * (s + 1 / κ) = s + C₃' / κ + (C₃' * s + 1 / κ) := by ring
      rw [e]
      have : 0 ≤ C₃' * s + 1 / κ := by positivity
      linarith
    have h2 : 4 * C₂ * (1 + C₃') * ((s + 1 / κ) * N) ≤ K₀ * ((s + 1 / κ) * N) := by
      apply mul_le_mul_of_nonneg_right _ hX0
      rw [hK₀]
      have : 0 ≤ 8 * CB * C₂ * (1 + C₃) := by positivity
      linarith
    calc c₀ * (4 * (C₂ * N)) = 2 * C₂ * N * (s + C₃' / κ) := by rw [hc₀]; ring
      _ ≤ 2 * C₂ * N * ((1 + C₃') * (s + 1 / κ)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 4 * C₂ * (1 + C₃') * ((s + 1 / κ) * N) / 2 := by ring
      _ ≤ 1 := by linarith
  -- the fixed point
  obtain ⟨hq, hqm, -⟩ := hops κ h s hh hκ hκh1 hs
  rw [← hc₀] at hqm
  have hs₀s : Summable fun k => Two.wtS σ k * (C₂ * a k) :=
    (has.mul_left C₂).congr fun k => by ring
  have hs₀n : Two.nrmS σ (fun k => C₂ * a k) = C₂ * N := by rw [Two.nrmS_smul, hN]
  obtain ⟨S₀, hnS₀, hone, hpar⟩ := hfix κ h s (2 * (C₂ * N)) σ hh hκ hκh1 hs (by positivity) hσ
    hsm1 ω (fun k => C₂ * a k) (fun k => mul_nonneg hC₂.le (ha0 k)) hs₀s (by rw [hs₀n]; linarith)
  rw [hs₀n] at hnS₀
  have hw0c : ∀ c : ℤ × ℤ → ℂ, S1ProfLe s a c → ∀ k,
      DifferentiableOn ℂ (Two.w0T c ω k) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) ∧
        ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖Two.w0T c ω k u‖ ≤ s1mSF s h k u * (C₂ * a k) :=
    fun c hc k => hw0 κ h s hh hκh hs ω c a ha0 hc.slow hc.fast hlam k
  have hsol := fun (c : ℤ × ℤ → ℂ) (hc : S1ProfLe s a c) =>
    hone (Two.w0T c ω) (fun k => (hw0c c hc k).1) fun k => (hw0c c hc k).2
  have hc00 : S1ProfLe s a (fun _ => 0) := ⟨fun k _ => by
    rw [norm_zero]
    exact mul_nonneg hs (ha0 k), fun k _ => by rw [norm_zero]; exact ha0 k⟩
  have hS₀0 := (hsol _ hc00).1.nonneg
  have hS₀s := (hsol _ hc00).1.summ
  have hmb : ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, s1mS s h u
      ≤ (s + h) * (M₁ * max 1 ((Real.sqrt 2 / (κ * h)) ^ 3)) := fun u hu =>
    (s1mS_le_mWeight hs u).trans (mul_le_mul_of_nonneg_left (hmbd κ h hκh u hu) (by positivity))
  -- the majorant of the nonlinear term
  obtain ⟨t, ht⟩ : ∃ t : ℤ × ℤ → ℝ, t = fun k => c₀ * Two.convS S₀ S₀ k := ⟨_, rfl⟩
  have ht0 : ∀ k, 0 ≤ t k := fun k => by
    rw [ht]
    exact mul_nonneg hc₀0 (tsum_nonneg fun l => mul_nonneg (hS₀0 l) (hS₀0 (k - l)))
  have hts : Summable fun k => Two.wtS σ k * t k := by
    rw [ht]
    exact Two.summable_convS_smul hσ hS₀0 hS₀0 hS₀s hS₀s
  have htn : Two.nrmS σ t ≤ C₂ * N := by
    rw [ht, Two.nrmS_smul]
    have h1 := Two.nrmS_convS_le hσ hS₀0 hS₀0 hS₀s hS₀s
    have h2 : Two.nrmS σ S₀ * Two.nrmS σ S₀ ≤ (2 * (C₂ * N)) * (2 * (C₂ * N)) :=
      mul_le_mul hnS₀ hnS₀ (Two.nrmS_nonneg hS₀0) (by positivity)
    calc c₀ * Two.nrmS σ (Two.convS S₀ S₀) ≤ c₀ * ((2 * (C₂ * N)) * (2 * (C₂ * N))) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hc₀0
      _ = c₀ * (4 * (C₂ * N)) * (C₂ * N) := by ring
      _ ≤ 1 * (C₂ * N) := mul_le_mul_of_nonneg_right hsm2 (by positivity)
      _ = C₂ * N := one_mul _
  have hNT := fun (c : ℤ × ℤ → ℂ) (hc : S1ProfLe s a c) (k : ℤ × ℤ) =>
    s1_NT_le hσ isOpen_D hs hh.le hmb hc₀0 hq hqm (hsol c hc).1 k
  have hNb : ∀ c : ℤ × ℤ → ℂ, S1ProfLe s a c → ∀ k, ∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h,
      ‖Two.NT c ω k v‖ ≤ s1mS s h v * t k := fun c hc k v hv => by
    rw [ht]
    exact (hNT c hc k).2 v hv
  have hNb' : ∀ c : ℤ × ℤ → ℂ, S1ProfLe s a c → ∀ k, ∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h,
      ‖Two.NT c ω k v‖ ≤ mWeight v * ((s + h) * t k) := fun c hc k v hv => by
    refine (hNb c hc k v hv).trans
      ((mul_le_mul_of_nonneg_right (s1mS_le_mWeight hs v) (ht0 k)).trans (le_of_eq (by ring)))
  have hNd : ∀ c : ℤ × ℤ → ℂ, S1ProfLe s a c → ∀ k,
      DifferentiableOn ℂ (Two.NT c ω k) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) := fun c hc k => (hNT c hc k).1
  have hsht : ∀ k, 0 ≤ (s + h) * t k := fun k => mul_nonneg (by positivity) (ht0 k)
  have hS1 : Summable fun k => Two.wtS σ k * (S₀ k + C₅ * a k) :=
    (hS₀s.add (has.mul_left C₅)).congr fun k => by ring
  have hS2 : Summable fun k => Two.wtS σ k * (C₄ * t k) := (hts.mul_left C₄).congr fun k => by ring
  refine ⟨fun k => S₀ k + C₅ * a k + C₄ * t k, fun k => ?_, ?_, ?_, fun c hc => ?_,
    fun Z hZ c hc hcd k u hu => ?_⟩
  · exact add_nonneg (add_nonneg (hS₀0 k) (mul_nonneg hC₅.le (ha0 k))) (mul_nonneg hC₄.le (ht0 k))
  · exact (hS1.add hS2).congr fun k => by ring
  · rw [show (fun k => S₀ k + C₅ * a k + C₄ * t k)
        = fun k => (fun k => S₀ k + C₅ * a k) k + (fun k => C₄ * t k) k from rfl,
      Two.nrmS_add hS1 hS2, Two.nrmS_smul, Two.nrmS_add hS₀s
        ((has.mul_left C₅).congr fun k => by ring), Two.nrmS_smul, ← hN]
    have h1 := mul_le_mul_of_nonneg_left htn hC₄.le
    linarith [show C₄ * (C₂ * N) = C₄ * C₂ * N by ring,
      show (2 * C₂ + C₅ + C₄ * C₂) * N = 2 * (C₂ * N) + C₅ * N + C₄ * C₂ * N by ring]
  · -- one profile
    obtain ⟨-, hbW, hfixe⟩ := hsol c hc
    obtain ⟨e1, e2⟩ := s1_mode_eqs hϱ1 hϱ hκh hsht (hNd c hc) (hNb' c hc) hfixe
    refine ⟨e1, e2, fun k u hu => (hbW k u hu).trans (mul_le_mul_of_nonneg_left ?_
      (s1mSF_nonneg hs hh.le k u)), fun k u hu => ?_⟩
    · have h1 := mul_nonneg hC₅.le (ha0 k)
      have h2 := mul_nonneg hC₄.le (ht0 k)
      linarith
    · have b1 := hGA κ h s hh hκh hs ω c a ha0 hc.slow hc.fast hlam k u hu
      have b2 := hGN κ h hκh s h hs hh.le (lamK ω k) (Two.NT c ω k) (t k) (ht0 k) (hNb c hc k) u hu
      have b3 : 0 ≤ ‖psi0 u‖ ^ 2 * (s + h) * S₀ k := by
        have := hS₀0 k
        positivity
      unfold Two.T1T
      calc ‖Glam (lamK ω k) (AC (c k)) u - Glam (lamK ω k) (Two.NT c ω k) u‖
          ≤ ‖psi0 u‖ ^ 2 * (s + h) * (C₅ * a k) + C₄ * (‖psi0 u‖ ^ 2 * (s + h) * t k) :=
            (norm_sub_le _ _).trans (add_le_add b1 b2)
        _ ≤ ‖psi0 u‖ ^ 2 * (s + h) * S₀ k + (‖psi0 u‖ ^ 2 * (s + h) * (C₅ * a k)
            + C₄ * (‖psi0 u‖ ^ 2 * (s + h) * t k)) := by linarith
        _ = ‖psi0 u‖ ^ 2 * (s + h) * (S₀ k + C₅ * a k + C₄ * t k) := by ring
  · -- the parameter
    have hw0z : ∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h,
        DifferentiableOn ℂ (fun ζ => Two.w0T (c ζ) ω k u) Z := by
      intro k u _
      have e : (fun ζ => Two.w0T (c ζ) ω k u) = fun ζ => c ζ k * Blam (lamK ω k) (AC 1) u := by
        funext ζ
        unfold Two.w0T
        rw [Two.AC_eq_mul, Blam_const_mul]
      rw [e]
      exact (hcd k).mul_const _
    have hWz : ∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h,
        DifferentiableOn ℂ (fun ζ => Two.WT (c ζ) ω k u) Z :=
      hpar Z hZ (fun ζ => Two.w0T (c ζ) ω) (fun ζ hζ k => (hw0c (c ζ) (hc ζ hζ) k).1)
        (fun ζ hζ k => (hw0c (c ζ) (hc ζ hζ) k).2) hw0z
    exact ⟨hWz k u hu, s1_T1T_param hϱ1 hϱ hκh hσ (s1mS_nonneg hs hh.le) hsht hZ hcd
      (fun ζ hζ => (hsol (c ζ) (hc ζ hζ)).1) hWz (fun ζ hζ => hNd (c ζ) (hc ζ hζ))
      (fun ζ hζ => hNb' (c ζ) (hc ζ hζ)) k hu⟩

/-- **The modes in the form of `SlowModes`**, on the domain `D_{κh}` and with the exponent
`σ = 2` of the norms. -/
theorem s1_slowModes_gen :
    ∃ K₀ C : ℝ, 1 ≤ K₀ ∧ 0 < C ∧ ∀ κ h s : ℝ, 0 < h → 0 < κ → κ * h ≤ 1 → 0 ≤ s →
      ∀ (ω : ℝ × ℝ) (a : ℤ × ℤ → ℝ), (∀ k, 0 ≤ a k) → (Summable fun k => Two.wtS 2 k * a k) →
      K₀ * ((s + 1 / κ) * Two.nrmS 2 a) ≤ 1 →
      (∀ k : ℤ × ℤ, k.2 ≠ 0 → a k ≠ 0 → 1 ≤ 2 * (|lamK ω k| * h)) →
      (∀ c : ℤ × ℤ → ℂ, S1ProfLe s a c → SlowModes (C * (Two.nrmS 2 a + 1)) κ h s ω c) ∧
        ∀ Z : Set ℂ, IsOpen Z → ∀ c : ℂ → ℤ × ℤ → ℂ, (∀ ζ ∈ Z, S1ProfLe s a (c ζ)) →
          (∀ k, DifferentiableOn ℂ (fun ζ => c ζ k) Z) → ∀ k, ∀ u ∈ Two.Drho (κ * h),
          DifferentiableOn ℂ (fun ζ => Two.WT (c ζ) ω k u) Z ∧
            DifferentiableOn ℂ (fun ζ => Two.T1T (c ζ) ω k u) Z := by
  obtain ⟨K₀, C, hK₀, hC, hmain⟩ := s1_modes_gen (ϱ₁ := 1) (ϱ₂ := 2) one_pos one_lt_two
  refine ⟨K₀, C, hK₀, hC, ?_⟩
  intro κ h s hh hκ hκh hs ω a ha0 has hsm hlam
  obtain ⟨S, hS0, hSs, hnS, hone, hpar⟩ :=
    hmain κ h s 2 hh hκ hκh hs zero_le_two ω a ha0 has hsm hlam
  rw [Two.Drho_eq] at hone hpar
  refine ⟨fun c hc => ?_, hpar⟩
  obtain ⟨h1, h2, h3, h4⟩ := hone c hc
  have hsh : 0 ≤ s + h := by positivity
  have hs1 : Summable fun k => Two.wtS 2 k * ((s + h) * S k) :=
    (hSs.mul_left (s + h)).congr fun k => by ring
  refine ⟨⟨fun k => (s + h) * S k, fun k => (s + h) * S k, fun k => mul_nonneg hsh (hS0 k),
    fun k => mul_nonneg hsh (hS0 k), hs1, hs1, h1, h2, fun k u hu => ?_, fun k u hu => ?_⟩,
    S, hS0, hSs, ?_, fun k u hu => ?_, fun k hk u hu => ?_, h4⟩
  · have b1 := (s1mSF_le_s1mS (h := h) hs k u).trans (s1mS_le_mWeight hs u)
    refine (h3 k u hu).trans ((mul_le_mul_of_nonneg_right b1 (hS0 k)).trans (le_of_eq (by ring)))
  · have b1 : ‖psi0 u‖ ^ 2 ≤ mWeight u := by
      unfold mWeight
      exact le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg (Complex.tanh u)])
    have b2 : 0 ≤ (s + h) * S k := mul_nonneg hsh (hS0 k)
    calc ‖Two.T1T c ω k u‖ ≤ ‖psi0 u‖ ^ 2 * (s + h) * S k := h4 k u hu
      _ = ‖psi0 u‖ ^ 2 * ((s + h) * S k) := by ring
      _ ≤ mWeight u * ((s + h) * S k) := mul_le_mul_of_nonneg_right b1 b2
  · refine hnS.trans ?_
    linarith
  · exact (h3 k u hu).trans (mul_le_mul_of_nonneg_right (s1mSF_le_s1mS hs k u) (hS0 k))
  · have := h3 k u hu
    rwa [s1mSF_fast s h hk] at this

end Separatrix.Dynamics.Cyl
