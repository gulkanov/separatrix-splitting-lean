module

public import Separatrix.Dynamics.TwoFixMaj
public import Separatrix.Dynamics.ProfileC

/-!
# The modes of the solution of the Hamilton–Jacobi equation with two angles

The problem with the weak term. The equation (6.4)
`ω · ∂_α T + (∂_u T)²/(2ψ₀²) - K(α) ψ₀²/2 = 0`, `K(α) = 1 + Σ_k c_k e^{ik·α}`, `k ∈ ℤ²`, is solved
by the method of Appendix A: `T = 4 tanh u + Σ_k T₁,k(u) e^{ik·α}`, where `W_k = ∂_u T₁,k` is the
fixed point of `W = B[A] - B[N(W)]`, `A_k = c_k ψ₀²/2`, `N(W)_k = Σ_l W_l W_{k-l}/(2ψ₀²)`, and
`B = ∂_u G` with the operators `G_λ` of `Dynamics/RayUniform.lean`, `λ_k = k · ω`. The estimates are
uniform in the frequency vector `ω ∈ ℝ²`, so no conditions on the slow frequency are needed. The
paper constructs the manifolds for the problem with the weak term by continuation along
trajectories (Lemmas 5.2, 5.3); the construction here is different.

* `w0T`, `fixT`, `WT`, `NT`, `T1T`: the first approximation, the fixed point, the modes.
* `Blam_AC_bounds`: `|B_λ[ψ₀²/2]| ≤ C m min(1, 1/|λ|)`.
* `w0T_dom`: for `|c_k| ≤ a_k + b_k`, where `a_k ≠ 0` only if `|λ_k| ≥ 1/h` (the background), the
  first approximation is dominated by `C (h a_k + b_k)`.
* `two_modes`: **the modes of the solution**: the mode equations, the bounds
  `|W_k| ≤ m S_k`, `|T₁,k| ≤ m S'_k` with `‖S‖ ≤ C (h‖a‖ + ‖b‖)`, `‖S'‖ ≤ C (‖a‖ + ‖b‖)`, and the
  holomorphic dependence on a parameter, if `K₀ (h‖a‖ + ‖b‖) ≤ κh ≤ 1`, `h ≤ 1`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics.Two

open Set Complex MeasureTheory Filter Topology Metric

/-- The first approximation `B_λ[A_k]`, `A_k = c_k ψ₀²/2`. -/
def w0T (c : ℤ × ℤ → ℂ) (ω : ℝ × ℝ) (k : ℤ × ℤ) (u : ℂ) : ℂ := Blam (lamK ω k) (AC (c k)) u

/-- The limit of the iterations `W ↦ w₀ - B[N(W)]`. -/
def fixT (ω : ℝ × ℝ) (w₀ : ℤ × ℤ → ℂ → ℂ) (k : ℤ × ℤ) (u : ℂ) : ℂ :=
  limUnder atTop fun n => itT (fun k => Blam (lamK ω k)) (fun v => (2 * psi0 v ^ 2)⁻¹) w₀ n k u

/-- The modes `W_k` of `∂_u T - ψ₀²`. -/
def WT (c : ℤ × ℤ → ℂ) (ω : ℝ × ℝ) : ℤ × ℤ → ℂ → ℂ := fixT ω (w0T c ω)

/-- The modes of `N(W) = (∂_u T₁)²/(2ψ₀²)`. -/
def NT (c : ℤ × ℤ → ℂ) (ω : ℝ × ℝ) (k : ℤ × ℤ) (v : ℂ) : ℂ :=
  (∑' l, WT c ω l v * WT c ω (k - l) v) / (2 * psi0 v ^ 2)

/-- The modes `T₁,k = G[A_k] - G[N_k]`. -/
def T1T (c : ℤ × ℤ → ℂ) (ω : ℝ × ℝ) (k : ℤ × ℤ) (u : ℂ) : ℂ :=
  Glam (lamK ω k) (AC (c k)) u - Glam (lamK ω k) (NT c ω k) u

theorem AC_eq_mul (a : ℂ) : AC a = fun v => a * AC 1 v := by
  funext v
  unfold AC
  ring

theorem norm_AC_le (a u : ℂ) : ‖AC a u‖ ≤ mWeight u * ‖a‖ := by
  unfold AC mWeight
  rw [norm_div, norm_mul, norm_pow, Complex.norm_ofNat]
  have h1 := norm_nonneg (Complex.tanh u)
  have h2 : 0 ≤ ‖psi0 u‖ ^ 2 := by positivity
  have h3 := norm_nonneg a
  rw [div_le_iff₀ (by norm_num)]
  nlinarith [mul_nonneg h2 h3, mul_nonneg (mul_nonneg h2 h3) h1]

theorem AC_differentiableOn {ϱ₁ ϱ₂ κ h : ℝ} (hϱ1 : 0 < ϱ₁) (hκh : 0 ≤ κ * h) (a : ℂ) :
    DifferentiableOn ℂ (AC a) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) :=
  (((psi0_differentiableOn hϱ1 hκh).pow 2).const_mul a).div_const 2

/-- `|B_λ[ψ₀²/2]| ≤ C m` and `|λ| |B_λ[ψ₀²/2]| ≤ C m` on `D`, uniformly in `λ`. -/
theorem Blam_AC_bounds {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ CA : ℝ, 0 < CA ∧ ∀ κ h : ℝ, 0 < κ * h → ∀ lam : ℝ,
      DifferentiableOn ℂ (Blam lam (AC 1)) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) ∧
        ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖Blam lam (AC 1) u‖ ≤ CA * mWeight u ∧
          |lam| * ‖Blam lam (AC 1) u‖ ≤ CA * mWeight u := by
  obtain ⟨CG, hCG, hG⟩ := Glam_props hϱ1 hϱ
  obtain ⟨CB, hCB, hB⟩ := Blam_props hϱ1 hϱ
  refine ⟨1 + CB + CG, by positivity, fun κ h hκh lam => ?_⟩
  have hAd : DifferentiableOn ℂ (AC 1) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) :=
    AC_differentiableOn hϱ1 hκh.le 1
  have hAb : ∀ s ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖AC 1 s‖ ≤ mWeight s * 1 := fun s _ => by
    have := norm_AC_le 1 s
    rwa [norm_one] at this
  obtain ⟨h1, h2⟩ := hB κ h hκh lam (AC 1) 1 zero_le_one hAd hAb
  have hder : ∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h,
      HasDerivAt (AC 1) (-(psi0 v ^ 2 * Complex.tanh v)) v := fun v hv => by
    have h3 := (Amode_props (ϱ₂ := ϱ₂) (κ := κ) (h := h) hϱ1 hκh.le 1 1).2.2 v hv
    have e : Amode 1 1 = AC 1 := by
      funext w
      unfold Amode AC
      simp
    rw [e] at h3
    refine h3.congr_deriv ?_
    push_cast
    ring
  have hdAb : ∀ s ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖deriv (AC 1) s‖ ≤ mWeight s * 1 := fun s hs => by
    rw [(hder s hs).deriv, norm_neg, mul_one]
    exact norm_psi0_sq_tanh_le s
  refine ⟨h1, fun u hu => ⟨?_, ?_⟩⟩
  · have hm0 : 0 ≤ mWeight u := by unfold mWeight; positivity
    refine (h2 u hu).trans ?_
    nlinarith [mul_nonneg hCG hm0]
  · have hm0 : 0 ≤ mWeight u := by unfold mWeight; positivity
    have h3 := Glam_deriv hϱ1 hϱ hκh lam zero_le_one zero_le_one hAd hAb hdAb hu
    rw [← h3]
    have h4 := (hG κ h hκh lam (deriv (AC 1)) 1 zero_le_one (hAd.deriv isOpen_D) hdAb u hu).2.2
    refine h4.trans ?_
    nlinarith [mul_nonneg hCB hm0]

/-- **The first approximation is dominated** by `C (h a_k + b_k)` if `|c_k| ≤ a_k + b_k`, where
`a_k ≠ 0` only for `|λ_k| ≥ 1/h`. -/
theorem w0T_dom {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ CA : ℝ, 0 < CA ∧ ∀ κ h σ : ℝ, 0 < h → 0 < κ * h → ∀ ω : ℝ × ℝ, ∀ (c : ℤ × ℤ → ℂ)
      (a b : ℤ × ℤ → ℝ), (∀ k, 0 ≤ a k) → (∀ k, 0 ≤ b k) → (∀ k, ‖c k‖ ≤ a k + b k) →
      (∀ k, a k ≠ 0 → 1 ≤ |lamK ω k| * h) → Summable (fun k => wtS σ k * a k) →
      Summable (fun k => wtS σ k * b k) →
      Dom (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) mWeight σ (w0T c ω) (fun k => CA * (h * a k + b k)) := by
  obtain ⟨CA, hCA, hB⟩ := Blam_AC_bounds hϱ1 hϱ
  refine ⟨CA, hCA, ?_⟩
  intro κ h σ hh hκh ω c a b ha0 hb0 hcab hal has hbs
  have e : ∀ k, w0T c ω k = fun u => c k * Blam (lamK ω k) (AC 1) u := by
    intro k
    funext u
    unfold w0T
    rw [AC_eq_mul, Blam_const_mul]
  refine ⟨fun k => ?_, ?_, fun k => ?_, fun k u hu => ?_⟩
  · have := ha0 k
    have := hb0 k
    positivity
  · refine ((has.mul_left (CA * h)).add (hbs.mul_left CA)).congr fun k => ?_
    ring
  · rw [e k]
    exact (hB κ h hκh (lamK ω k)).1.const_mul _
  · rw [e k, norm_mul]
    have hm0 : 0 ≤ mWeight u := by unfold mWeight; positivity
    obtain ⟨h1, h2⟩ := (hB κ h hκh (lamK ω k)).2 u hu
    obtain ⟨X, hX⟩ : ∃ X, X = ‖Blam (lamK ω k) (AC 1) u‖ := ⟨_, rfl⟩
    rw [← hX] at h1 h2 ⊢
    have hX0 : 0 ≤ X := hX ▸ norm_nonneg _
    have h3 : a k * X ≤ a k * (h * (CA * mWeight u)) := by
      by_cases hk : a k = 0
      · rw [hk, zero_mul, zero_mul]
      · refine mul_le_mul_of_nonneg_left ?_ (ha0 k)
        calc X = 1 * X := (one_mul X).symm
          _ ≤ |lamK ω k| * h * X := mul_le_mul_of_nonneg_right (hal k hk) hX0
          _ = h * (|lamK ω k| * X) := by ring
          _ ≤ h * (CA * mWeight u) := mul_le_mul_of_nonneg_left h2 hh.le
    calc ‖c k‖ * X ≤ (a k + b k) * X := mul_le_mul_of_nonneg_right (hcab k) hX0
      _ = a k * X + b k * X := by ring
      _ ≤ a k * (h * (CA * mWeight u)) + b k * (CA * mWeight u) :=
          add_le_add h3 (mul_le_mul_of_nonneg_left h1 (hb0 k))
      _ = mWeight u * (CA * (h * a k + b k)) := by ring

/-- **The fixed point for the actual operators** with an explicit majorant, and its holomorphic
dependence on a parameter. -/
theorem fixT_explicit {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ CP C₃ : ℝ, 0 ≤ CP ∧ 0 < C₃ ∧ (∀ κ h : ℝ, 0 < κ * h → κ * h ≤ 1 →
        ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, 1 + ‖Complex.tanh u‖ ≤ C₃ / (κ * h)) ∧
      ∀ κ h σ ρ : ℝ, 0 < κ * h → κ * h ≤ 1 → 0 ≤ σ → 0 ≤ ρ →
      (1 + CP) * (C₃ / (2 * (κ * h))) * ρ ≤ 1 / 8 → ∀ ω : ℝ × ℝ,
      (∀ (w₀ : ℤ × ℤ → ℂ → ℂ) (s₀ : ℤ × ℤ → ℝ),
        Dom (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) mWeight σ w₀ s₀ → nrmS σ s₀ ≤ ρ / 2 →
        Dom (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) mWeight σ (fixT ω w₀)
          (eM (1 + CP) (C₃ / (2 * (κ * h))) s₀ 0) ∧
        nrmS σ (eM (1 + CP) (C₃ / (2 * (κ * h))) s₀ 0) ≤ 2 * nrmS σ s₀ ∧
        ∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, fixT ω w₀ k u = w₀ k u
          - Blam (lamK ω k)
              (fun v => (∑' l, fixT ω w₀ l v * fixT ω w₀ (k - l) v) / (2 * psi0 v ^ 2)) u) ∧
      ∀ (Z : Set ℂ), IsOpen Z → ∀ (w₀ : ℂ → ℤ × ℤ → ℂ → ℂ) (s₀ : ℤ × ℤ → ℝ),
        (∀ z ∈ Z, Dom (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) mWeight σ (w₀ z) s₀) →
        (∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, DifferentiableOn ℂ (fun z => w₀ z k u) Z) →
        nrmS σ s₀ ≤ ρ / 2 →
        ∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, DifferentiableOn ℂ (fun z => fixT ω (w₀ z) k u) Z := by
  obtain ⟨CP, hCP, hB⟩ := Blam_props hϱ1 hϱ
  obtain ⟨C₃, hC₃, hm3⟩ := weight_m3 hϱ1 hϱ
  obtain ⟨M₁, hM₁, hmbd⟩ := mWeight_bounded_D hϱ1 hϱ
  refine ⟨CP, C₃, hCP, hC₃, hm3, ?_⟩
  intro κ h σ ρ hκh hκh1 hσ hρ hsmall ω
  have hm : ∀ u, 0 ≤ mWeight u := fun u => by unfold mWeight; positivity
  have hψ : ∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, 2 * psi0 v ^ 2 ≠ 0 := by
    intro v hv
    have hc := cosh_ne_zero_of_D hϱ1.le hκh.le hv
    rw [psi0]
    exact mul_ne_zero two_ne_zero (pow_ne_zero 2 (div_ne_zero two_ne_zero hc))
  have hq : DifferentiableOn ℂ (fun v => (2 * psi0 v ^ 2)⁻¹) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) :=
    fun v hv => ((((psi0_differentiableOn hϱ1 hκh.le) v hv).pow 2).const_mul 2).inv (hψ v hv)
  have hqm : ∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h,
      ‖(2 * psi0 v ^ 2)⁻¹‖ * mWeight v ≤ C₃ / (2 * (κ * h)) := by
    intro v hv
    have h2 := hm3 κ h hκh hκh1 v hv
    have e : ‖(2 * psi0 v ^ 2)⁻¹‖ * mWeight v = (1 + ‖Complex.tanh v‖) / 2 := by
      have hψ0 : psi0 v ≠ 0 := by
        intro h0
        apply hψ v hv
        rw [h0]
        ring
      have hn : ‖psi0 v‖ ≠ 0 := norm_ne_zero_iff.mpr hψ0
      rw [norm_inv, norm_mul, norm_pow, Complex.norm_ofNat]
      unfold mWeight
      field_simp
    rw [e, div_le_div_iff₀ (by norm_num) (by positivity)]
    rw [le_div_iff₀ hκh] at h2
    nlinarith
  have hc : 0 ≤ C₃ / (2 * (κ * h)) := by positivity
  have hB1 : ∀ (k : ℤ × ℤ) (f : ℂ → ℂ) (S : ℝ), 0 ≤ S →
      DifferentiableOn ℂ f (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) →
      (∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖f u‖ ≤ mWeight u * S) →
      DifferentiableOn ℂ (Blam (lamK ω k) f) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) ∧
        ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖Blam (lamK ω k) f u‖ ≤ mWeight u * ((1 + CP) * S) :=
    fun k f S hS hf hfb => hB κ h hκh (lamK ω k) f S hS hf hfb
  have hB2 : ∀ (k : ℤ × ℤ) (f g : ℂ → ℂ) (S S' : ℝ), 0 ≤ S → 0 ≤ S' →
      DifferentiableOn ℂ f (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) →
      DifferentiableOn ℂ g (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) →
      (∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖f u‖ ≤ mWeight u * S) →
      (∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖g u‖ ≤ mWeight u * S') →
      ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, Blam (lamK ω k) f u - Blam (lamK ω k) g u
        = Blam (lamK ω k) (fun v => f v - g v) u := by
    intro k f g S S' hS hS' hf hg hfb hgb u hu
    unfold Blam
    rw [Glam_sub hϱ1 hϱ hκh (lamK ω k) hS hS' hf hg hfb hgb hu]
    ring
  have hB3 : ∀ (k : ℤ × ℤ) (f g : ℂ → ℂ), (∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, f v = g v) →
      ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, Blam (lamK ω k) f u = Blam (lamK ω k) g u :=
    fun k f g hfg u hu => Blam_congr hϱ (lamK ω k) hfg hu
  refine ⟨fun w₀ s₀ h₀ hs₀ => ?_, fun Z hZ w₀ s₀ h₀ h₀z hs₀ => ?_⟩
  · obtain ⟨W, hWe, hW, hS, hfix⟩ := fixed_point_majorant_eM (Bop := fun k => Blam (lamK ω k))
      (q := fun v => (2 * psi0 v ^ 2)⁻¹) (CB := 1 + CP) (c := C₃ / (2 * (κ * h)))
      (Mb := M₁ * max 1 ((Real.sqrt 2 / (κ * h)) ^ 3)) hσ isOpen_D hm
      (fun u hu => hmbd κ h hκh u hu) hc hq hqm (by linarith) hB1 hB2 hB3 h₀ hρ hs₀ hsmall
    have hWf : W = fixT ω w₀ := by
      rw [hWe]
      rfl
    subst hWf
    refine ⟨hW, hS, fun k u hu => ?_⟩
    rw [hfix k u hu]
    congr 2
    funext v
    unfold bil
    rw [div_eq_mul_inv, mul_comm]
  · have hB4 : ∀ (k : ℤ × ℤ) (F : ℂ → ℂ → ℂ) (S : ℝ), 0 ≤ S →
        (∀ z ∈ Z, DifferentiableOn ℂ (F z) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h)) →
        (∀ z ∈ Z, ∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖F z v‖ ≤ mWeight v * S) →
        (∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, DifferentiableOn ℂ (fun z => F z v) Z) →
        ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, DifferentiableOn ℂ (fun z => Blam (lamK ω k) (F z) u) Z :=
      fun k F S hS hF hFb hFz u hu => (hFz u hu).sub ((differentiableOn_const _).mul
        (Glam_holo_param hϱ1 hϱ hκh hZ (lamK ω k) F S hS hF hFb hFz hu))
    exact fixLim_differentiableOn hZ hσ isOpen_D hm (fun u hu => hmbd κ h hκh u hu) hc hq hqm
      (by linarith) hB1 hB2 hB3 hB4 h₀ h₀z hρ hs₀ hsmall

/-- `N(W)_k` is holomorphic on `D`. -/
theorem NT_differentiableOn {ϱ₁ ϱ₂ κ h σ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) (hκh : 0 < κ * h)
    (hσ : 0 ≤ σ) {W : ℤ × ℤ → ℂ → ℂ} {S : ℤ × ℤ → ℝ}
    (hd : Dom (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) mWeight σ W S) (k : ℤ × ℤ) :
    DifferentiableOn ℂ (fun v => (∑' l, W l v * W (k - l) v) / (2 * psi0 v ^ 2))
      (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) := by
  obtain ⟨M₁, hM₁, hmbd⟩ := mWeight_bounded_D hϱ1 hϱ
  have hm : ∀ u, 0 ≤ mWeight u := fun u => by unfold mWeight; positivity
  obtain ⟨hconv, -, -⟩ := weighted_conv_le hσ hd.nonneg hd.nonneg hd.summ hd.summ
  have hψ : ∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, 2 * psi0 v ^ 2 ≠ 0 := fun v hv =>
    mul_ne_zero two_ne_zero (pow_ne_zero 2 (div_ne_zero two_ne_zero
      (cosh_ne_zero_of_D hϱ1.le hκh.le hv)))
  refine DifferentiableOn.div ?_ (((psi0_differentiableOn hϱ1 hκh.le).pow 2).const_mul 2) hψ
  refine differentiableOn_tsum_of_summable_norm
    (u := fun l => (M₁ * max 1 ((Real.sqrt 2 / (κ * h)) ^ 3)) ^ 2 * (S l * S (k - l)))
    ((hconv k).mul_left _) (fun l => (hd.holo l).mul (hd.holo (k - l))) isOpen_D ?_
  intro l v hv
  rw [norm_mul]
  calc ‖W l v‖ * ‖W (k - l) v‖ ≤ (mWeight v * S l) * (mWeight v * S (k - l)) :=
        mul_le_mul (hd.bound l v hv) (hd.bound (k - l) v hv) (norm_nonneg _)
          (mul_nonneg (hm v) (hd.nonneg l))
    _ = mWeight v ^ 2 * (S l * S (k - l)) := by ring
    _ ≤ (M₁ * max 1 ((Real.sqrt 2 / (κ * h)) ^ 3)) ^ 2 * (S l * S (k - l)) := by
        have h1 := hmbd κ h hκh v hv
        have h2 := hm v
        gcongr
        exact mul_nonneg (hd.nonneg l) (hd.nonneg (k - l))

/-- The norm of the majorant of `N(W)`: `(C/(2κh)) ‖S ⋆ S‖ ≤ Y` if `‖S‖ ≤ 2Y`, `2CY ≤ κh`. -/
theorem nrmS_square_le {σ κ h C Y : ℝ} (hσ : 0 ≤ σ) (hκh : 0 < κ * h) (hC : 0 ≤ C) (hY : 0 ≤ Y)
    {S : ℤ × ℤ → ℝ} (hS0 : ∀ k, 0 ≤ S k) (hSs : Summable fun k => wtS σ k * S k)
    (hnS : nrmS σ S ≤ 2 * Y) (hsm : 2 * C * Y ≤ κ * h) :
    nrmS σ (fun k => C / (2 * (κ * h)) * convS S S k) ≤ Y := by
  rw [nrmS_smul]
  have h1 := nrmS_convS_le hσ hS0 hS0 hSs hSs
  have h2 : nrmS σ S * nrmS σ S ≤ (2 * Y) * (2 * Y) :=
    mul_le_mul hnS hnS (nrmS_nonneg hS0) (by positivity)
  calc C / (2 * (κ * h)) * nrmS σ (convS S S)
      ≤ C / (2 * (κ * h)) * ((2 * Y) * (2 * Y)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    _ = (2 * C * Y / (κ * h)) * Y := by
        field_simp
    _ ≤ 1 * Y := by
        apply mul_le_mul_of_nonneg_right _ hY
        rw [div_le_iff₀ hκh, one_mul]
        exact hsm
    _ = Y := one_mul _

/-- **The modes of the solution for two angles.** There are `K₀, C`, depending only on `ϱ₁, ϱ₂`,
such that if `0 < h ≤ 1`, `0 < κh ≤ 1`, `σ ≥ 0`, `ω ∈ ℝ²`, `a, b ≥ 0` have finite norms
`‖a‖ = Σ_k e^{σ|k|} a_k`, `a_k ≠ 0` only for `|λ_k| ≥ 1/h`, and `K₀ (h‖a‖ + ‖b‖) ≤ κh`, then for all
`c` with `|c_k| ≤ a_k + b_k` the functions `W_k = WT c ω k`, `T₁,k = T1T c ω k` satisfy the mode
equations and the bounds below on `D^loc ∪ D^out`, with majorants independent of `c`, and depend
holomorphically on a parameter if `c` does. -/
theorem two_modes {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ K₀ C : ℝ, 0 < K₀ ∧ 0 < C ∧ ∀ κ h σ : ℝ, 0 < h → h ≤ 1 → 0 < κ * h → κ * h ≤ 1 → 0 ≤ σ →
      ∀ (ω : ℝ × ℝ) (a b : ℤ × ℤ → ℝ), (∀ k, 0 ≤ a k) → (∀ k, 0 ≤ b k) →
      (∀ k, a k ≠ 0 → 1 ≤ |lamK ω k| * h) → Summable (fun k => wtS σ k * a k) →
      Summable (fun k => wtS σ k * b k) → K₀ * (h * nrmS σ a + nrmS σ b) ≤ κ * h →
      ∃ S S' : ℤ × ℤ → ℝ, (∀ k, 0 ≤ S k) ∧ (∀ k, 0 ≤ S' k) ∧ Summable (fun k => wtS σ k * S k) ∧
        Summable (fun k => wtS σ k * S' k) ∧ nrmS σ S ≤ C * (h * nrmS σ a + nrmS σ b) ∧
        nrmS σ S' ≤ C * (nrmS σ a + nrmS σ b) ∧
        (∀ c : ℤ × ℤ → ℂ, (∀ k, ‖c k‖ ≤ a k + b k) →
          (∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, HasDerivAt (T1T c ω k) (WT c ω k u) u) ∧
          (∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, WT c ω k u + I * lamK ω k * T1T c ω k u
            = c k * psi0 u ^ 2 / 2
              - (∑' l, WT c ω l u * WT c ω (k - l) u) / (2 * psi0 u ^ 2)) ∧
          (∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖WT c ω k u‖ ≤ mWeight u * S k) ∧
          ∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖T1T c ω k u‖ ≤ mWeight u * S' k) ∧
        ∀ Z : Set ℂ, IsOpen Z → ∀ c : ℂ → ℤ × ℤ → ℂ, (∀ ζ ∈ Z, ∀ k, ‖c ζ k‖ ≤ a k + b k) →
          (∀ k, DifferentiableOn ℂ (fun ζ => c ζ k) Z) →
          ∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, DifferentiableOn ℂ (fun ζ => WT (c ζ) ω k u) Z ∧
            DifferentiableOn ℂ (fun ζ => T1T (c ζ) ω k u) Z := by
  obtain ⟨CP, C₃, hCP, hC₃, hm3, hfix⟩ := fixT_explicit hϱ1 hϱ
  obtain ⟨CA, hCA, hw0⟩ := w0T_dom hϱ1 hϱ
  obtain ⟨CG, hCG, hG⟩ := Glam_props hϱ1 hϱ
  obtain ⟨C₃', hC₃', hNbd⟩ := lemma_A_5_N_bound hϱ1 hϱ
  obtain ⟨KN, hKN⟩ : ∃ x, x = 8 * (1 + CP) * C₃ * CA + 8 * C₃' * CA := ⟨_, rfl⟩
  have hKN0 : 0 < KN := by rw [hKN]; positivity
  refine ⟨KN, 2 * CA + CG * (1 + CA), hKN0, by positivity, ?_⟩
  intro κ h σ hh hh1 hκh hκh1 hσ ω a b ha0 hb0 hal has hbs hsmall
  have hm : ∀ u, 0 ≤ mWeight u := fun u => by unfold mWeight; positivity
  have hna : 0 ≤ nrmS σ a := nrmS_nonneg ha0
  have hnb : 0 ≤ nrmS σ b := nrmS_nonneg hb0
  obtain ⟨X, hX⟩ : ∃ X, X = h * nrmS σ a + nrmS σ b := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hX1 : X ≤ nrmS σ a + nrmS σ b := by
    rw [hX]
    nlinarith
  rw [← hX] at hsmall
  obtain ⟨s₀, hs₀⟩ : ∃ s : ℤ × ℤ → ℝ, s = fun k => CA * (h * a k + b k) := ⟨_, rfl⟩
  have hns₀ : nrmS σ s₀ = CA * X := by
    rw [hs₀, nrmS_smul, nrmS_add ?_ hbs, nrmS_smul, hX]
    refine (has.mul_left h).congr fun k => ?_
    ring
  have hdom0 : ∀ c : ℤ × ℤ → ℂ, (∀ k, ‖c k‖ ≤ a k + b k) →
      Dom (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) mWeight σ (w0T c ω) s₀ := fun c hc =>
    hs₀ ▸ hw0 κ h σ hh hκh ω c a b ha0 hb0 hc hal has hbs
  have hsm : (1 + CP) * (C₃ / (2 * (κ * h))) * (2 * (CA * X)) ≤ 1 / 8 := by
    have e : (1 + CP) * (C₃ / (2 * (κ * h))) * (2 * (CA * X))
        = (1 + CP) * C₃ * CA * X / (κ * h) := by
      field_simp
    rw [e, div_le_iff₀ hκh]
    have h1 : 8 * (1 + CP) * C₃ * CA * X ≤ KN * X := by
      apply mul_le_mul_of_nonneg_right _ hX0
      rw [hKN]
      have : 0 ≤ 8 * C₃' * CA := by positivity
      linarith
    linarith
  obtain ⟨hA, hBz⟩ := hfix κ h σ (2 * (CA * X)) hκh hκh1 hσ (by positivity) hsm ω
  obtain ⟨S, hS⟩ : ∃ S : ℤ × ℤ → ℝ, S = eM (1 + CP) (C₃ / (2 * (κ * h))) s₀ 0 := ⟨_, rfl⟩
  have hsol : ∀ c : ℤ × ℤ → ℂ, (∀ k, ‖c k‖ ≤ a k + b k) →
      Dom (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) mWeight σ (WT c ω) S ∧ nrmS σ S ≤ 2 * (CA * X) ∧
      ∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, WT c ω k u = w0T c ω k u
        - Blam (lamK ω k) (NT c ω k) u := fun c hc => by
    obtain ⟨h1, h2, h3⟩ := hA (w0T c ω) s₀ (hdom0 c hc) (by rw [hns₀]; linarith)
    rw [hns₀] at h2
    exact ⟨hS ▸ h1, hS ▸ h2, h3⟩
  have hc00 : ∀ k : ℤ × ℤ, ‖(0 : ℂ)‖ ≤ a k + b k := fun k => by
    rw [norm_zero]
    exact add_nonneg (ha0 k) (hb0 k)
  obtain ⟨hd0, hnS, -⟩ := hsol (fun _ => 0) hc00
  have hS0 := hd0.nonneg
  have hSs := hd0.summ
  -- the majorant of `N(W)`
  obtain ⟨t, ht⟩ : ∃ t : ℤ × ℤ → ℝ, t = fun k => C₃' / (2 * (κ * h)) * convS S S k := ⟨_, rfl⟩
  obtain ⟨-, hconvsum, -⟩ := weighted_conv_le hσ hS0 hS0 hSs hSs
  have ht0 : ∀ k, 0 ≤ t k := fun k => by
    rw [ht]
    exact mul_nonneg (by positivity) (tsum_nonneg fun l => mul_nonneg (hS0 l) (hS0 (k - l)))
  have hts : Summable fun k => wtS σ k * t k := by
    refine (hconvsum.mul_left (C₃' / (2 * (κ * h)))).congr fun k => ?_
    rw [ht]
    unfold convS
    ring
  have htn : nrmS σ t ≤ CA * X := by
    rw [ht]
    refine nrmS_square_le hσ hκh hC₃'.le (by positivity) hS0 hSs hnS ?_
    have h3 : 2 * C₃' * CA * X ≤ KN * X := by
      apply mul_le_mul_of_nonneg_right _ hX0
      rw [hKN]
      have h4 : 0 ≤ 8 * (1 + CP) * C₃ * CA := by positivity
      have h5 : 0 ≤ C₃' * CA := by positivity
      linarith
    linarith
  have hNk : ∀ c : ℤ × ℤ → ℂ, (∀ k, ‖c k‖ ≤ a k + b k) → ∀ k, ∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h,
      ‖NT c ω k v‖ ≤ mWeight v * t k := by
    intro c hc k v hv
    have hd := (hsol c hc).1
    obtain ⟨hNb, -⟩ := hNbd κ h σ hκh hκh1 hσ (WT c ω) (WT c ω) S S hS0 hS0 hSs hSs hd.bound
      hd.bound
    calc ‖NT c ω k v‖ ≤ mWeight v * (C₃' / (2 * (κ * h))) * ∑' l, S l * S (k - l) := hNb k v hv
      _ = mWeight v * t k := by
          rw [ht]
          unfold convS
          ring
  have hNd : ∀ c : ℤ × ℤ → ℂ, (∀ k, ‖c k‖ ≤ a k + b k) → ∀ k,
      DifferentiableOn ℂ (NT c ω k) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) := fun c hc k =>
    NT_differentiableOn hϱ1 hϱ hκh hσ (hsol c hc).1 k
  have hACb : ∀ c : ℤ × ℤ → ℂ, (∀ k, ‖c k‖ ≤ a k + b k) → ∀ k, ∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h,
      ‖AC (c k) v‖ ≤ mWeight v * (a k + b k) := fun c hc k v _ =>
    (norm_AC_le (c k) v).trans (mul_le_mul_of_nonneg_left (hc k) (hm v))
  have hab0 : ∀ k, 0 ≤ a k + b k := fun k => add_nonneg (ha0 k) (hb0 k)
  have habs : Summable fun k => wtS σ k * (a k + b k) := by
    refine (has.add hbs).congr fun k => ?_
    ring
  refine ⟨S, fun k => CG * (a k + b k + t k), hS0, fun k => ?_, hSs, ?_, ?_, ?_, fun c hc => ?_,
    fun Z hZ c hc hcd k u hu => ?_⟩
  · exact mul_nonneg hCG (add_nonneg (hab0 k) (ht0 k))
  · refine ((habs.add hts).mul_left CG).congr fun k => ?_
    ring
  · refine hnS.trans ?_
    rw [← hX]
    have : 0 ≤ CG * (1 + CA) * X := by positivity
    nlinarith
  · rw [nrmS_smul, show (fun k => a k + b k + t k) = fun k => (fun k => a k + b k) k + t k from rfl,
      nrmS_add habs hts, nrmS_add has hbs]
    have h1 : 0 ≤ 2 * CA * (nrmS σ a + nrmS σ b) := by positivity
    have h2 : nrmS σ t ≤ CA * (nrmS σ a + nrmS σ b) :=
      htn.trans (mul_le_mul_of_nonneg_left hX1 hCA.le)
    have h3 : CG * (nrmS σ a + nrmS σ b + nrmS σ t)
        ≤ CG * ((1 + CA) * (nrmS σ a + nrmS σ b)) := by
      apply mul_le_mul_of_nonneg_left _ hCG
      linarith
    linarith [show CG * ((1 + CA) * (nrmS σ a + nrmS σ b))
      = CG * (1 + CA) * (nrmS σ a + nrmS σ b) by ring]
  · -- one profile
    obtain ⟨hd, -, hfixe⟩ := hsol c hc
    have hAd : ∀ k, DifferentiableOn ℂ (AC (c k)) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) := fun k =>
      AC_differentiableOn hϱ1 hκh.le (c k)
    have hGA := fun (k : ℤ × ℤ) (u : ℂ) (hu : u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h) =>
      hG κ h hκh (lamK ω k) (AC (c k)) (a k + b k) (hab0 k) (hAd k) (hACb c hc k) u hu
    have hGN := fun (k : ℤ × ℤ) (u : ℂ) (hu : u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h) =>
      hG κ h hκh (lamK ω k) (NT c ω k) (t k) (ht0 k) (hNd c hc k) (hNk c hc k) u hu
    refine ⟨fun k u hu => ?_, fun k u hu => ?_, fun k u hu => hd.bound k u hu,
      fun k u hu => ?_⟩
    · have h1 := (hGA k u hu).1.sub (hGN k u hu).1
      rw [hfixe k u hu]
      exact h1
    · rw [hfixe k u hu]
      unfold w0T T1T Blam
      change _ = AC (c k) u - NT c ω k u
      ring
    · unfold T1T
      calc ‖Glam (lamK ω k) (AC (c k)) u - Glam (lamK ω k) (NT c ω k) u‖
          ≤ CG * (mWeight u * (a k + b k)) + CG * (mWeight u * t k) :=
            (norm_sub_le _ _).trans (add_le_add (hGA k u hu).2.1 (hGN k u hu).2.1)
        _ = mWeight u * (CG * (a k + b k + t k)) := by ring
  · -- the parameter
    have hw0z : ∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h,
        DifferentiableOn ℂ (fun ζ => w0T (c ζ) ω k u) Z := by
      intro k u _
      have e : (fun ζ => w0T (c ζ) ω k u) = fun ζ => c ζ k * Blam (lamK ω k) (AC 1) u := by
        funext ζ
        unfold w0T
        rw [AC_eq_mul, Blam_const_mul]
      rw [e]
      exact (hcd k).mul_const _
    have hWz : ∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, DifferentiableOn ℂ (fun ζ => WT (c ζ) ω k u) Z :=
      fun k u hu => hBz Z hZ (fun ζ => w0T (c ζ) ω) s₀ (fun ζ hζ => hdom0 (c ζ) (hc ζ hζ)) hw0z
        (by rw [hns₀]; linarith) k u hu
    refine ⟨hWz k u hu, ?_⟩
    have hNz : ∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, DifferentiableOn ℂ (fun ζ => NT (c ζ) ω k v) Z := by
      intro v hv
      unfold NT
      refine DifferentiableOn.div_const ?_ _
      obtain ⟨hconv, -, -⟩ := weighted_conv_le hσ hS0 hS0 hSs hSs
      refine differentiableOn_tsum_of_summable_norm
        (u := fun l => mWeight v ^ 2 * (S l * S (k - l))) ((hconv k).mul_left _)
        (fun l => (hWz l v hv).mul (hWz (k - l) v hv)) hZ ?_
      intro l ζ hζ
      have hd := (hsol (c ζ) (hc ζ hζ)).1
      rw [norm_mul]
      calc ‖WT (c ζ) ω l v‖ * ‖WT (c ζ) ω (k - l) v‖
          ≤ (mWeight v * S l) * (mWeight v * S (k - l)) :=
            mul_le_mul (hd.bound l v hv) (hd.bound (k - l) v hv) (norm_nonneg _)
              (mul_nonneg (hm v) (hS0 l))
        _ = mWeight v ^ 2 * (S l * S (k - l)) := by ring
    unfold T1T
    refine DifferentiableOn.sub ?_ ?_
    · have e : (fun ζ => Glam (lamK ω k) (AC (c ζ k)) u)
          = fun ζ => c ζ k * Glam (lamK ω k) (AC 1) u := by
        funext ζ
        rw [AC_eq_mul, Glam_const_mul]
      rw [e]
      exact (hcd k).mul_const _
    · exact Glam_holo_param hϱ1 hϱ hκh hZ (lamK ω k) (fun ζ => NT (c ζ) ω k) (t k) (ht0 k)
        (fun ζ hζ => hNd (c ζ) (hc ζ hζ) k) (fun ζ hζ => hNk (c ζ) (hc ζ hζ) k) hNz hu

end Separatrix.Dynamics.Two
