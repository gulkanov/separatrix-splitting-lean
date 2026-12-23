module

public import Separatrix.Dynamics.SecondOrder

/-!
# The second-order term of the fast entry for `f = cos α₁ + cos α₂`

An addition to the paper, used in `Dynamics/SharpThreshold.lean`. For the profile
`K = 1 + τ (cos x + cos θ)` the coefficient of `τ²` in `∂²_θ 𝒟(0, 0)` is a sum of values at zero of
the functions `G_λ[B_a B_b/ψ₀²]`, `B_a = B_{λ_a}[ψ₀²/2]`, `λ = λ_a + λ_b`. It is computed here up to
`O(L_h)` by continuation along the segment `u = iy`, `0 ≤ y ≤ a - 2h`.

* `Two.gA`, `Two.bA`, `Two.qA`, `Two.gQ`, `Two.hQ`: the functions.
* `Two.seg_ode`: the equation along the segment.
* `Two.psi_bounds`: the bounds of `B_λ`, `G_λ` in the weight `|ψ₀|²`.
* `Two.slow_sum_deriv`, `Two.fast_pair_le`: the sums over the harmonics `(±1, 1)` and `(0, 2)`.
* `Two.explicit_second`: **the coefficient of `τ²`** is `-(a/(2h)) K_f + O(L_h)`, where
  `K_f = O(L_h)` and `-K_f` is the coefficient of `τ`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric

namespace Two

/-- `G_λ[ψ₀²/2]` for the harmonic `k`. -/
def gA (ω : ℝ × ℝ) (k : ℤ × ℤ) (u : ℂ) : ℂ := Glam (lamK ω k) (AC 1) u

/-- `B_λ[ψ₀²/2]` for the harmonic `k`. -/
def bA (ω : ℝ × ℝ) (k : ℤ × ℤ) (u : ℂ) : ℂ := Blam (lamK ω k) (AC 1) u

/-- The product `B_a B_b/ψ₀²`. -/
def qA (ω : ℝ × ℝ) (a b : ℤ × ℤ) (u : ℂ) : ℂ := bA ω a u * bA ω b u / psi0 u ^ 2

/-- `G_λ[B_a B_b/ψ₀²]`, `λ = λ_{a+b}`. -/
def gQ (ω : ℝ × ℝ) (a b : ℤ × ℤ) (u : ℂ) : ℂ := Glam (lamK ω (a + b)) (qA ω a b) u

/-- The sum of the unstable and the stable part. -/
def hQ (ω : ℝ × ℝ) (a b : ℤ × ℤ) (u : ℂ) : ℂ := gQ ω a b u + gQ ω (-a) (-b) (-u)

theorem lamK_neg (ω : ℝ × ℝ) (k : ℤ × ℤ) : lamK ω (-k) = -lamK ω k := by
  unfold lamK
  simp only [Prod.fst_neg, Prod.snd_neg]
  push_cast
  ring

theorem psi0_neg (u : ℂ) : psi0 (-u) = psi0 u := by
  unfold psi0
  rw [Complex.cosh_neg]

theorem AC_one (u : ℂ) : AC 1 u = psi0 u ^ 2 / 2 := by
  unfold AC
  ring

/-- **The equation along the segment**: for `H(u) = G_λ[f₊](u) + G_{-λ}[f₋](-u)`,
`(e^{-λy} H(iy))' = i e^{-λy} (f₊(iy) - f₋(-iy))`. -/
theorem seg_ode {ϱ₁ ϱ₂ κ h : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) (hκh : 0 < κ * h) (lam : ℝ)
    {f₁ f₂ : ℂ → ℂ} {S₁ S₂ : ℝ} (hS₁ : 0 ≤ S₁) (hS₂ : 0 ≤ S₂)
    (hd₁ : DifferentiableOn ℂ f₁ (Dloc ϱ₁ ∪ Dout ϱ₂ κ h))
    (hd₂ : DifferentiableOn ℂ f₂ (Dloc ϱ₁ ∪ Dout ϱ₂ κ h))
    (hb₁ : ∀ s ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖f₁ s‖ ≤ mWeight s * S₁)
    (hb₂ : ∀ s ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖f₂ s‖ ≤ mWeight s * S₂) {y : ℝ}
    (hy : (y : ℂ) * I ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h) (hy' : -((y : ℂ) * I) ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h) :
    HasDerivAt (fun y : ℝ => ((Real.exp (-(lam * y)) : ℝ) : ℂ)
        * (Glam lam f₁ (y * I) + Glam (-lam) f₂ (-(y * I))))
      (I * ((Real.exp (-(lam * y)) : ℝ) : ℂ) * (f₁ (y * I) - f₂ (-(y * I)))) y := by
  obtain ⟨CG, -, hG⟩ := Glam_props hϱ1 hϱ
  have h1 := (hG κ h hκh lam f₁ S₁ hS₁ hd₁ hb₁ _ hy).1
  have h2 := (hG κ h hκh (-lam) f₂ S₂ hS₂ hd₂ hb₂ _ hy').1
  have hl : HasDerivAt (fun y : ℝ => (y : ℂ) * I) (1 * I) y :=
    (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I
  have h3 := h1.comp y hl
  have h4 := h2.comp y hl.neg
  have h5 : HasDerivAt (fun y : ℝ => ((Real.exp (-(lam * y)) : ℝ) : ℂ))
      ((Real.exp (-(lam * y)) * -lam : ℝ) : ℂ) y := by
    have h6 : HasDerivAt (fun y : ℝ => -(lam * y)) (-lam) y :=
      (((hasDerivAt_id' y).const_mul lam).neg).congr_deriv (by ring)
    exact h6.exp.ofReal_comp
  refine (h5.mul (h3.add h4)).congr_deriv ?_
  simp only [Function.comp_apply, Pi.add_apply]
  unfold Blam
  push_cast
  linear_combination (-(cexp (-(lam * y)) * lam * (Glam lam f₁ (y * I)
    + Glam (-lam) f₂ (-(y * I))))) * I_mul_I

/-- `|ψ₀|² ≤ m` on `D`. -/
theorem psi_le_mWeight {ϱ₁ ϱ₂ κ h : ℝ} (hϱ1 : 0 < ϱ₁) (hκh : 0 < κ * h) {u : ℂ}
    (hu : u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h) : ‖psi0 u‖ ^ 2 ≤ mWeight u :=
  (mWeight_psi0 (cosh_ne_zero_of_D hϱ1.le hκh.le hu)).1

/-- **The operators in the weight `|ψ₀|²`**: `|B_λ[f]| ≤ C |ψ₀|² S`, `|G_λ[f]| ≤ C |ψ₀|² S`, and
`|G_λ[f]| ≤ C h |ψ₀|² S` for `|λ| ≥ 1/(2h)`, if `|f| ≤ |ψ₀|² S`. -/
theorem psi_bounds {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ κ h : ℝ, 0 < h → 0 < κ * h → ∀ (lam : ℝ) (f : ℂ → ℂ) (S : ℝ), 0 ≤ S →
      (∀ s ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖f s‖ ≤ ‖psi0 s‖ ^ 2 * S) →
      ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖Blam lam f u‖ ≤ ‖psi0 u‖ ^ 2 * (C * S) ∧
        ‖Glam lam f u‖ ≤ ‖psi0 u‖ ^ 2 * (C * S) ∧
        (1 / (2 * h) ≤ |lam| → ‖Glam lam f u‖ ≤ ‖psi0 u‖ ^ 2 * (C * h * S)) := by
  obtain ⟨CB, hCB, hB⟩ := Blam_psi hϱ1 hϱ
  obtain ⟨C, hC, hw⟩ := psi0_sq_ray hϱ1 hϱ
  refine ⟨2 * (1 + CB) + 2 * C, by linarith, fun κ h hh hκh lam f S hS hfb u hu => ?_⟩
  have hp : 0 ≤ ‖psi0 u‖ ^ 2 := by positivity
  have h1 := hB κ h hκh lam f S hS hfb u hu
  refine ⟨h1.trans ?_, ?_, fun hlam => ?_⟩
  · gcongr
    linarith
  · have hrate : 0 < 2 / 3 + 3 / 5 * |lam| := by positivity
    unfold Glam Gray
    rw [norm_mul, norm_rayS, one_mul]
    have h1 := integrableOn_exp_mul_Ioi (a := -(2 / 3 + 3 / 5 * |lam|)) (by linarith) 0
    refine (norm_integral_le_of_norm_le (h1.const_mul (C * ‖psi0 u‖ ^ 2 * S)) ?_).trans ?_
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun t ht => ?_
      unfold rayInt
      rw [norm_mul, norm_exp_rayS]
      have h2 := hfb _ (rayS_mem_D hϱ hu lam (le_of_lt ht))
      have h3 := hw κ h hκh u hu lam t (le_of_lt ht)
      calc Real.exp (-(3 / 5 * |lam| * t)) * ‖f (u - rayS lam * t)‖
          ≤ Real.exp (-(3 / 5 * |lam| * t))
            * ((C * ‖psi0 u‖ ^ 2 * Real.exp (-(2 / 3 * t))) * S) := by
            gcongr
            exact h2.trans (by gcongr)
        _ = C * ‖psi0 u‖ ^ 2 * S
            * (Real.exp (-(3 / 5 * |lam| * t)) * Real.exp (-(2 / 3 * t))) := by ring
        _ = _ := by
            rw [← Real.exp_add]
            congr 2
            ring
    · rw [integral_const_mul, integral_exp_mul_Ioi (by linarith), mul_zero, Real.exp_zero,
        neg_div_neg_eq]
      have h4 : 1 / (2 / 3 + 3 / 5 * |lam|) ≤ 2 := by
        rw [div_le_iff₀ hrate]
        linarith [abs_nonneg lam]
      calc C * ‖psi0 u‖ ^ 2 * S * (1 / (2 / 3 + 3 / 5 * |lam|)) ≤ C * ‖psi0 u‖ ^ 2 * S * 2 := by
            gcongr
        _ = ‖psi0 u‖ ^ 2 * (2 * C * S) := by ring
        _ ≤ _ := by
            gcongr
            linarith
  · have hl0 : 0 < |lam| := lt_of_lt_of_le (by positivity) hlam
    have e : I * lam * Glam lam f u = f u - Blam lam f u := by
      unfold Blam
      ring
    have h2 : |lam| * ‖Glam lam f u‖ ≤ ‖psi0 u‖ ^ 2 * ((1 + CB) * S) := by
      have h3 : ‖I * lam * Glam lam f u‖ = |lam| * ‖Glam lam f u‖ := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [← h3, e]
      refine (norm_sub_le _ _).trans ?_
      calc ‖f u‖ + ‖Blam lam f u‖ ≤ ‖psi0 u‖ ^ 2 * S + ‖psi0 u‖ ^ 2 * (CB * S) :=
            add_le_add (hfb u hu) h1
        _ = _ := by ring
    have h4 : ‖Glam lam f u‖ ≤ 2 * h * (|lam| * ‖Glam lam f u‖) := by
      have h5 : 1 ≤ 2 * h * |lam| := by
        rw [div_le_iff₀ (by positivity)] at hlam
        linarith
      calc ‖Glam lam f u‖ = 1 * ‖Glam lam f u‖ := (one_mul _).symm
        _ ≤ 2 * h * |lam| * ‖Glam lam f u‖ := mul_le_mul_of_nonneg_right h5 (norm_nonneg _)
        _ = _ := by ring
    calc ‖Glam lam f u‖ ≤ 2 * h * (|lam| * ‖Glam lam f u‖) := h4
      _ ≤ 2 * h * (‖psi0 u‖ ^ 2 * ((1 + CB) * S)) := by gcongr
      _ = ‖psi0 u‖ ^ 2 * (2 * (1 + CB) * h * S) := by ring
      _ ≤ _ := by
          gcongr
          linarith

/-- The facts about the functions `g_k`, `B_k`, `B_a B_b/ψ₀²` on `D`, `κ = 1`. -/
theorem qA_facts :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ ω : ℝ × ℝ,
      (∀ k, ∀ u ∈ Dloc 1 ∪ Dout 2 1 h, ‖bA ω k u‖ ≤ ‖psi0 u‖ ^ 2 * C ∧
        ‖gA ω k u‖ ≤ ‖psi0 u‖ ^ 2 * C ∧
        (1 / (2 * h) ≤ |lamK ω k| → ‖gA ω k u‖ ≤ ‖psi0 u‖ ^ 2 * (C * h))) ∧
      ∀ a b, DifferentiableOn ℂ (qA ω a b) (Dloc 1 ∪ Dout 2 1 h) ∧
        ∀ u ∈ Dloc 1 ∪ Dout 2 1 h, ‖qA ω a b u‖ ≤ ‖psi0 u‖ ^ 2 * (C * C) ∧
          (1 / (2 * h) ≤ |lamK ω (a + b)| → ‖gQ ω a b u‖ ≤ ‖psi0 u‖ ^ 2 * (C * h * (C * C))) := by
  obtain ⟨C, hC, hb⟩ := psi_bounds one_pos one_lt_two
  obtain ⟨CA, hCA, hBA⟩ := Blam_AC_bounds one_pos one_lt_two
  have hC0 : 0 ≤ C := by linarith
  refine ⟨C, hC, fun h hh ω => ?_⟩
  have hκh : 0 < 1 * h := by linarith
  have hAC : ∀ s ∈ Dloc 1 ∪ Dout 2 1 h, ‖AC 1 s‖ ≤ ‖psi0 s‖ ^ 2 * 1 := fun s _ => by
    rw [AC_one, norm_div, norm_pow, Complex.norm_ofNat, mul_one]
    have : 0 ≤ ‖psi0 s‖ ^ 2 := by positivity
    linarith
  have h1 : ∀ k, ∀ u ∈ Dloc 1 ∪ Dout 2 1 h, ‖bA ω k u‖ ≤ ‖psi0 u‖ ^ 2 * C ∧
      ‖gA ω k u‖ ≤ ‖psi0 u‖ ^ 2 * C ∧
      (1 / (2 * h) ≤ |lamK ω k| → ‖gA ω k u‖ ≤ ‖psi0 u‖ ^ 2 * (C * h)) := fun k u hu => by
    obtain ⟨a1, a2, a3⟩ := hb 1 h hh hκh (lamK ω k) (AC 1) 1 zero_le_one hAC u hu
    rw [mul_one] at a1 a2 a3
    exact ⟨a1, a2, a3⟩
  have hψ : ∀ u ∈ Dloc 1 ∪ Dout 2 1 h, psi0 u ≠ 0 := fun u hu =>
    div_ne_zero two_ne_zero (cosh_ne_zero_of_D zero_le_one hκh.le hu)
  have hq : ∀ a b, ∀ u ∈ Dloc 1 ∪ Dout 2 1 h, ‖qA ω a b u‖ ≤ ‖psi0 u‖ ^ 2 * (C * C) := by
    intro a b u hu
    have h2 : 0 < ‖psi0 u‖ ^ 2 := pow_pos (norm_pos_iff.mpr (hψ u hu)) 2
    unfold qA
    rw [norm_div, norm_mul, norm_pow, div_le_iff₀ h2]
    calc ‖bA ω a u‖ * ‖bA ω b u‖ ≤ (‖psi0 u‖ ^ 2 * C) * (‖psi0 u‖ ^ 2 * C) :=
          mul_le_mul (h1 a u hu).1 (h1 b u hu).1 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  refine ⟨h1, fun a b => ⟨?_, fun u hu => ⟨hq a b u hu, fun hl => ?_⟩⟩⟩
  · exact ((hBA 1 h hκh (lamK ω a)).1.mul (hBA 1 h hκh (lamK ω b)).1).div
      ((psi0_differentiableOn one_pos hκh.le).pow 2) fun u hu => pow_ne_zero 2 (hψ u hu)
  · exact (hb 1 h hh hκh (lamK ω (a + b)) (qA ω a b) (C * C) (by positivity) (hq a b) u hu).2.2 hl

/-! ## The segment `u = iy` -/

/-- The factor `e^{-λy}`. -/
def eS (lam y : ℝ) : ℂ := ((Real.exp (-(lam * y)) : ℝ) : ℂ)

theorem eS_zero (lam : ℝ) : eS lam 0 = 1 := by simp [eS]

theorem norm_eS (lam y : ℝ) : ‖eS lam y‖ = Real.exp (-(lam * y)) := by
  unfold eS
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem seg_mem {h y : ℝ} (hy : |y| < aSing - h) :
    (y : ℂ) * I ∈ Dloc 1 ∪ Dout 2 1 h ∧ -((y : ℂ) * I) ∈ Dloc 1 ∪ Dout 2 1 h := by
  constructor
  · right
    change |((y : ℂ) * I).im| < aSing - 1 * h - ((y : ℂ) * I).re ∧ -2 < ((y : ℂ) * I).re
    simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero, mul_re,
      sub_self, sub_zero, one_mul]
    exact ⟨hy, by norm_num⟩
  · right
    change |(-((y : ℂ) * I)).im| < aSing - 1 * h - (-((y : ℂ) * I)).re
      ∧ -2 < (-((y : ℂ) * I)).re
    simp only [neg_im, neg_re, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
      add_zero, mul_re, sub_self, neg_zero, sub_zero, one_mul, abs_neg]
    exact ⟨hy, by norm_num⟩

/-- `e^{-λy} (g_k(iy) + g_{-k}(-iy))` does not depend on `y`. -/
theorem gA_seg {h : ℝ} (hh : 0 < h) (ω : ℝ × ℝ) (k : ℤ × ℤ) {y : ℝ} (hy0 : 0 ≤ y)
    (hy : y < aSing - h) :
    eS (lamK ω k) y * (gA ω k (y * I) + gA ω (-k) (-(y * I))) = gA ω k 0 + gA ω (-k) 0 := by
  have hκh : 0 < 1 * h := by linarith
  have hAd : DifferentiableOn ℂ (AC 1) (Dloc 1 ∪ Dout 2 1 h) :=
    AC_differentiableOn one_pos hκh.le 1
  have hAb : ∀ s ∈ Dloc 1 ∪ Dout 2 1 h, ‖AC 1 s‖ ≤ mWeight s * 1 := fun s _ => by
    have := norm_AC_le 1 s
    rwa [norm_one] at this
  have hder : ∀ x ∈ Icc (0 : ℝ) y, HasDerivWithinAt
      (fun y : ℝ => eS (lamK ω k) y * (gA ω k (y * I) + gA ω (-k) (-(y * I)))) 0 (Icc 0 y) x := by
    intro x hx
    obtain ⟨m1, m2⟩ := seg_mem (h := h) (y := x) (by rw [abs_of_nonneg hx.1]; linarith [hx.2])
    have h1 := seg_ode one_pos one_lt_two hκh (lamK ω k) zero_le_one zero_le_one hAd hAd hAb hAb
      m1 m2
    have h2 : AC 1 (-((x : ℂ) * I)) = AC 1 (x * I) := by rw [AC_one, AC_one, psi0_neg]
    rw [h2, sub_self, mul_zero, ← lamK_neg] at h1
    exact h1.hasDerivWithinAt
  have h3 := (convex_Icc (0 : ℝ) y).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hder
    (fun x _ => by rw [norm_zero]) (left_mem_Icc.mpr hy0) (right_mem_Icc.mpr hy0)
  rw [zero_mul] at h3
  have h4 := sub_eq_zero.mp (norm_le_zero_iff.mp h3)
  simp only [eS_zero, ofReal_zero, zero_mul, neg_zero, one_mul] at h4
  exact h4

/-- `B_k(u) - B_{-k}(-u) = -iλ (g_k(u) + g_{-k}(-u))`. -/
theorem bA_rel (ω : ℝ × ℝ) (k : ℤ × ℤ) (u : ℂ) :
    bA ω (-k) (-u) = bA ω k u + I * lamK ω k * (gA ω k u + gA ω (-k) (-u)) := by
  unfold bA gA Blam
  rw [AC_one, AC_one, psi0_neg, lamK_neg]
  push_cast
  ring

/-- `B_k = ψ₀²/2 - iλ g_k`. -/
theorem bA_eq (ω : ℝ × ℝ) (k : ℤ × ℤ) (u : ℂ) :
    bA ω k u = psi0 u ^ 2 / 2 - I * lamK ω k * gA ω k u := by
  unfold bA gA Blam
  rw [AC_one]

/-- The equation for `e^{-λy} H_{ab}(iy)`. -/
theorem hQ_ode {h : ℝ} (hh : 0 < h) (ω : ℝ × ℝ) (a b : ℤ × ℤ) {y : ℝ} (hy : |y| < aSing - h) :
    HasDerivAt (fun y : ℝ => eS (lamK ω (a + b)) y * hQ ω a b (y * I))
      (I * eS (lamK ω (a + b)) y * (qA ω a b (y * I) - qA ω (-a) (-b) (-(y * I)))) y := by
  obtain ⟨C, hC, hf⟩ := qA_facts
  obtain ⟨-, hq⟩ := hf h hh ω
  have hκh : 0 < 1 * h := by linarith
  obtain ⟨m1, m2⟩ := seg_mem hy
  have hb : ∀ a b, ∀ s ∈ Dloc 1 ∪ Dout 2 1 h, ‖qA ω a b s‖ ≤ mWeight s * (C * C) :=
    fun a b s hs => (((hq a b).2 s hs).1).trans
      (mul_le_mul_of_nonneg_right (psi_le_mWeight one_pos hκh hs) (by positivity))
  have h1 := seg_ode one_pos one_lt_two hκh (lamK ω (a + b)) (by positivity) (by positivity)
    (hq a b).1 (hq (-a) (-b)).1 (hb a b) (hb (-a) (-b)) m1 m2
  have e : -lamK ω (a + b) = lamK ω (-a + -b) := by
    rw [← lamK_neg]
    congr 1
    exact neg_add a b
  rw [e] at h1
  exact h1

/-- **The derivative of the sum over the slow harmonics**: with `K = g_{0,1}(0) + g_{0,-1}(0)`
`Σ_± (e^{-(±ν + 1/h)y} H_±(iy))' = (K/h) Σ_± e^{∓νy} B_{±1,0}(iy)/ψ₀(iy)²`. -/
theorem slow_sum_deriv {h : ℝ} (hh : 0 < h) (ν : ℝ) {y : ℝ} (hy0 : 0 ≤ y) (hy : y < aSing - h) :
    HasDerivAt (fun y : ℝ => eS (lamK (ν, 1 / h) ((1, 0) + (0, 1))) y
          * hQ (ν, 1 / h) (1, 0) (0, 1) (y * I)
        + eS (lamK (ν, 1 / h) ((-1, 0) + (0, 1))) y * hQ (ν, 1 / h) (-1, 0) (0, 1) (y * I))
      ((gA (ν, 1 / h) (0, 1) 0 + gA (ν, 1 / h) (0, -1) 0) / h
        * ((eS ν y * bA (ν, 1 / h) (1, 0) (y * I) + eS (-ν) y * bA (ν, 1 / h) (-1, 0) (y * I))
          / psi0 (y * I) ^ 2)) y := by
  obtain ⟨ω, hω⟩ : ∃ ω : ℝ × ℝ, ω = (ν, 1 / h) := ⟨_, rfl⟩
  rw [← hω]
  have hya : |y| < aSing - h := by rwa [abs_of_nonneg hy0]
  have l10 : lamK ω (1, 0) = ν := by rw [hω]; simp [lamK]
  have l10' : lamK ω (-1, 0) = -ν := by rw [hω]; simp [lamK]
  have l01 : lamK ω (0, 1) = 1 / h := by rw [hω]; simp [lamK]
  have n1 : (-(1, 0) : ℤ × ℤ) = (-1, 0) := by simp
  have n2 : (-(-1, 0) : ℤ × ℤ) = (1, 0) := by simp
  have n3 : (-(0, 1) : ℤ × ℤ) = (0, -1) := by simp
  have ladd : ∀ a b : ℤ × ℤ, lamK ω (a + b) = lamK ω a + lamK ω b := fun a b => by
    unfold lamK
    simp only [Prod.fst_add, Prod.snd_add]
    push_cast
    ring
  have eadd : ∀ l m : ℝ, eS (l + m) y = eS l y * eS m y := fun l m => by
    unfold eS
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  have A1 := gA_seg hh ω (1, 0) hy0 hy
  have A2 := gA_seg hh ω (-1, 0) hy0 hy
  have A3 := gA_seg hh ω (0, 1) hy0 hy
  have B1 := bA_rel ω (1, 0) (y * I)
  have B2 := bA_rel ω (-1, 0) (y * I)
  have B3 := bA_rel ω (0, 1) (y * I)
  rw [n1, l10] at A1 B1
  rw [n2, l10'] at A2 B2
  rw [n3, l01] at A3 B3
  refine ((hQ_ode hh ω (1, 0) (0, 1) hya).add (hQ_ode hh ω (-1, 0) (0, 1) hya)).congr_deriv ?_
  rw [n1, n2, n3, ladd, ladd, l10, l10', l01, eadd, eadd]
  unfold qA
  rw [B1, B2, B3, psi0_neg, ← A3]
  push_cast at A1 A2 ⊢
  obtain ⟨P, hP⟩ : ∃ P, P = psi0 (y * I) ^ 2 := ⟨_, rfl⟩
  rw [← hP]
  obtain ⟨e₁, he₁⟩ : ∃ x, x = eS ν y := ⟨_, rfl⟩
  obtain ⟨e₂, he₂⟩ : ∃ x, x = eS (-ν) y := ⟨_, rfl⟩
  obtain ⟨e₃, he₃⟩ : ∃ x, x = eS (1 / h) y := ⟨_, rfl⟩
  obtain ⟨G₁, hG₁⟩ : ∃ x, x = gA ω (1, 0) (y * I) + gA ω (-1, 0) (-(y * I)) := ⟨_, rfl⟩
  obtain ⟨G₂, hG₂⟩ : ∃ x, x = gA ω (-1, 0) (y * I) + gA ω (1, 0) (-(y * I)) := ⟨_, rfl⟩
  obtain ⟨G₃, hG₃⟩ : ∃ x, x = gA ω (0, 1) (y * I) + gA ω (0, -1) (-(y * I)) := ⟨_, rfl⟩
  obtain ⟨b₁, hb₁⟩ : ∃ x, x = bA ω (1, 0) (y * I) := ⟨_, rfl⟩
  obtain ⟨b₂, hb₂⟩ : ∃ x, x = bA ω (-1, 0) (y * I) := ⟨_, rfl⟩
  obtain ⟨b₃, hb₃⟩ : ∃ x, x = bA ω (0, 1) (y * I) := ⟨_, rfl⟩
  rw [← he₁, ← hG₁] at A1
  rw [← he₂, ← hG₂] at A2
  rw [← he₁, ← he₂, ← he₃, ← hG₁, ← hG₂, ← hG₃, ← hb₁, ← hb₂, ← hb₃]
  have A : e₁ * G₁ - e₂ * G₂ = 0 := by
    rw [A1, A2]
    ring
  linear_combination (ν * e₃ * (b₃ + I * (1 / h) * G₃) / P) * A
    - ((e₁ * b₁ + e₂ * b₂) * e₃ * G₃ / h / P
      + ν * e₃ * (b₃ + I * (1 / h) * G₃) * (e₁ * G₁ - e₂ * G₂) / P) * I_mul_I

/-- The sum over the slow harmonics is `1 + O(ν)`. -/
theorem slow_sum_le {C h ν y : ℝ} (_hC : 0 ≤ C) (hν : |ν| ≤ 1 / 2) (hy0 : 0 ≤ y) (hy : y ≤ 2)
    (hψ : psi0 (y * I) ≠ 0)
    (h1 : ‖gA (ν, 1 / h) (1, 0) (y * I)‖ ≤ ‖psi0 (y * I)‖ ^ 2 * C)
    (h2 : ‖gA (ν, 1 / h) (-1, 0) (y * I)‖ ≤ ‖psi0 (y * I)‖ ^ 2 * C) :
    ‖(eS ν y * bA (ν, 1 / h) (1, 0) (y * I) + eS (-ν) y * bA (ν, 1 / h) (-1, 0) (y * I))
      / psi0 (y * I) ^ 2 - 1‖ ≤ (4 + 6 * C) * |ν| := by
  have l10 : lamK (ν, 1 / h) (1, 0) = ν := by simp [lamK]
  have l10' : lamK (ν, 1 / h) (-1, 0) = -ν := by simp [lamK]
  rw [bA_eq, bA_eq, l10, l10']
  obtain ⟨g₁, hg₁⟩ : ∃ x, x = gA (ν, 1 / h) (1, 0) (y * I) := ⟨_, rfl⟩
  obtain ⟨g₂, hg₂⟩ : ∃ x, x = gA (ν, 1 / h) (-1, 0) (y * I) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = psi0 (y * I) ^ 2 := ⟨_, rfl⟩
  have hPn : ‖psi0 (y * I)‖ ^ 2 = ‖P‖ := by rw [hP, norm_pow]
  have hP0 : P ≠ 0 := by rw [hP]; exact pow_ne_zero 2 hψ
  have hP1 : 0 < ‖P‖ := norm_pos_iff.mpr hP0
  rw [← hg₁, hPn] at h1
  rw [← hg₂, hPn] at h2
  rw [← hg₁, ← hg₂, ← hP]
  have hx : |ν * y| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hy0]
    nlinarith [abs_nonneg ν]
  have hx2 : |ν * y| ≤ 2 * |ν| := by
    rw [abs_mul, abs_of_nonneg hy0]
    nlinarith [abs_nonneg ν]
  have key : ∀ x : ℝ, |x| ≤ 1 → |x| ≤ 2 * |ν| → ‖((Real.exp x : ℝ) : ℂ) - 1‖ ≤ 4 * |ν| ∧
      ‖((Real.exp x : ℝ) : ℂ)‖ ≤ 3 := by
    intro x hx hx2
    have h3 := Real.abs_exp_sub_one_le hx
    constructor
    · rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      linarith
    · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have := (abs_le.mp h3).2
      linarith
  obtain ⟨a1, a2⟩ := key (-(ν * y)) (by rwa [abs_neg]) (by rwa [abs_neg])
  obtain ⟨b1, b2⟩ := key (-(-ν * y)) (by rwa [neg_mul, neg_neg]) (by rwa [neg_mul, neg_neg])
  change ‖eS ν y - 1‖ ≤ _ at a1
  change ‖eS ν y‖ ≤ _ at a2
  change ‖eS (-ν) y - 1‖ ≤ _ at b1
  change ‖eS (-ν) y‖ ≤ _ at b2
  have e : (eS ν y * (P / 2 - I * ν * g₁) + eS (-ν) y * (P / 2 - I * ((-ν : ℝ) : ℂ) * g₂)) / P - 1
      = 1 / 2 * ((eS ν y - 1) + (eS (-ν) y - 1))
        - I * ν * (eS ν y * (g₁ / P) - eS (-ν) y * (g₂ / P)) := by
    push_cast
    field_simp
    ring
  rw [e]
  have c1 : ‖g₁ / P‖ ≤ C := by
    rw [norm_div, div_le_iff₀ hP1, mul_comm]
    exact h1
  have c2 : ‖g₂ / P‖ ≤ C := by
    rw [norm_div, div_le_iff₀ hP1, mul_comm]
    exact h2
  have d1 : ‖(1 / 2 : ℂ) * ((eS ν y - 1) + (eS (-ν) y - 1))‖ ≤ 4 * |ν| := by
    rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
    have := norm_add_le (eS ν y - 1) (eS (-ν) y - 1)
    linarith
  have d2 : ‖I * ν * (eS ν y * (g₁ / P) - eS (-ν) y * (g₂ / P))‖ ≤ 6 * C * |ν| := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have d3 : ‖eS ν y * (g₁ / P) - eS (-ν) y * (g₂ / P)‖ ≤ 3 * C + 3 * C := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        exact mul_le_mul a2 c1 (norm_nonneg _) (by norm_num)
      · rw [norm_mul]
        exact mul_le_mul b2 c2 (norm_nonneg _) (by norm_num)
    calc |ν| * ‖eS ν y * (g₁ / P) - eS (-ν) y * (g₂ / P)‖ ≤ |ν| * (3 * C + 3 * C) :=
          mul_le_mul_of_nonneg_left d3 (abs_nonneg _)
      _ = _ := by ring
  refine (norm_sub_le _ _).trans ((add_le_add d1 d2).trans (le_of_eq ?_))
  ring

/-- **The harmonics `(0, ±2)`**: `|H(0) - e^{-2y/h} H(iy)| ≤ 2C|K|` for `H = H_{(0,1),(0,1)}`. -/
theorem fast_pair_le {C h ν : ℝ} (hC : 0 ≤ C) (hh : 0 < h) {Y : ℝ} (hY0 : 0 ≤ Y)
    (hY : Y < aSing - h)
    (hb : ∀ k, ∀ u ∈ Dloc 1 ∪ Dout 2 1 h, ‖bA (ν, 1 / h) k u‖ ≤ ‖psi0 u‖ ^ 2 * C) :
    ‖eS (lamK (ν, 1 / h) ((0, 1) + (0, 1))) Y * hQ (ν, 1 / h) (0, 1) (0, 1) (Y * I)
      - hQ (ν, 1 / h) (0, 1) (0, 1) 0‖
      ≤ 2 * C * ‖gA (ν, 1 / h) (0, 1) 0 + gA (ν, 1 / h) (0, -1) 0‖ := by
  obtain ⟨ω, hω⟩ : ∃ ω : ℝ × ℝ, ω = (ν, 1 / h) := ⟨_, rfl⟩
  rw [← hω] at hb ⊢
  obtain ⟨N, hN⟩ : ∃ N, N = ‖gA ω (0, 1) 0 + gA ω (0, -1) 0‖ := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := hN ▸ norm_nonneg _
  have l01 : lamK ω (0, 1) = 1 / h := by rw [hω]; simp [lamK]
  have l02 : lamK ω ((0, 1) + (0, 1)) = 1 / h + 1 / h := by
    rw [hω]
    simp [lamK]
    ring
  have n3 : (-(0, 1) : ℤ × ℤ) = (0, -1) := by simp
  have hya : ∀ x ∈ Icc (0 : ℝ) Y, |x| < aSing - h := fun x hx => by
    rw [abs_of_nonneg hx.1]
    linarith [hx.2]
  have hder := fun x hx => hQ_ode hh ω (0, 1) (0, 1) (hya x hx)
  have hbound : ∀ x ∈ Icc (0 : ℝ) Y, ‖I * eS (lamK ω ((0, 1) + (0, 1))) x
      * (qA ω (0, 1) (0, 1) (x * I) - qA ω (-(0, 1)) (-(0, 1)) (-(x * I)))‖
        ≤ 2 * C * N * (Real.exp (-(x / h)) / h) := by
    intro x hx
    obtain ⟨m1, m2⟩ := seg_mem (hya x hx)
    have hψ : psi0 (x * I) ≠ 0 := div_ne_zero two_ne_zero
      (cosh_ne_zero_of_D zero_le_one (by linarith) m1)
    have A3 := gA_seg hh ω (0, 1) hx.1 (by linarith [hx.2] : x < aSing - h)
    have B3 := bA_rel ω (0, 1) (x * I)
    have b1 := hb (0, 1) _ m1
    have b2 := hb (-(0, 1)) _ m2
    rw [psi0_neg] at b2
    rw [l01] at A3 B3
    rw [n3, ← n3] at A3
    obtain ⟨P, hP⟩ : ∃ P, P = psi0 (x * I) ^ 2 := ⟨_, rfl⟩
    have hPn : ‖psi0 (x * I)‖ ^ 2 = ‖P‖ := by rw [hP, norm_pow]
    have hP0 : P ≠ 0 := by rw [hP]; exact pow_ne_zero 2 hψ
    have hP1 : 0 < ‖P‖ := norm_pos_iff.mpr hP0
    obtain ⟨b, hbb⟩ : ∃ b, b = bA ω (0, 1) (x * I) := ⟨_, rfl⟩
    obtain ⟨b', hbb'⟩ : ∃ b, b = bA ω (-(0, 1)) (-(x * I)) := ⟨_, rfl⟩
    obtain ⟨G, hG⟩ : ∃ G, G = gA ω (0, 1) (x * I) + gA ω (-(0, 1)) (-(x * I)) := ⟨_, rfl⟩
    rw [← hG] at A3 B3
    rw [← hbb, ← hbb'] at B3
    rw [← hbb, hPn] at b1
    rw [← hbb', hPn] at b2
    have e1 : eS (1 / h + 1 / h) x = eS (1 / h) x * eS (1 / h) x := by
      unfold eS
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      congr 2
      ring
    have e2 : I * eS (lamK ω ((0, 1) + (0, 1))) x
        * (qA ω (0, 1) (0, 1) (x * I) - qA ω (-(0, 1)) (-(0, 1)) (-(x * I)))
        = eS (1 / h) x * ((eS (1 / h) x * G) / h) * ((b + b') / P) := by
      unfold qA
      rw [l02, e1, psi0_neg, ← hP, ← hbb, ← hbb', B3]
      push_cast
      linear_combination (-(eS (1 / h) x * (eS (1 / h) x * G) / h
        * ((b + (b + I * (1 / h) * G)) / P))) * I_mul_I
    rw [e2, A3, norm_mul, norm_mul, norm_div, norm_div, n3, ← hN, norm_eS, Complex.norm_real,
      Real.norm_of_nonneg hh.le]
    have c1 : ‖b + b'‖ / ‖P‖ ≤ 2 * C := by
      rw [div_le_iff₀ hP1]
      linarith [norm_add_le b b']
    have e3 : -(1 / h * x) = -(x / h) := by ring
    rw [e3]
    calc Real.exp (-(x / h)) * (N / h) * (‖b + b'‖ / ‖P‖)
        ≤ Real.exp (-(x / h)) * (N / h) * (2 * C) := by gcongr
      _ = _ := by ring
  have hB : ∀ x : ℝ, HasDerivAt (fun x : ℝ => 2 * C * N * (1 - Real.exp (-(x / h))))
      (2 * C * N * (Real.exp (-(x / h)) / h)) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => -(x / h)) (-(1 / h)) x :=
      ((hasDerivAt_id' x).div_const h).neg
    refine (((h1.exp).const_sub 1).const_mul (2 * C * N)).congr_deriv ?_
    ring
  have h1 := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := Y)
    (f := fun y : ℝ => eS (lamK ω ((0, 1) + (0, 1))) y * hQ ω (0, 1) (0, 1) (y * I)
      - hQ ω (0, 1) (0, 1) 0)
    (fun x hx => ((hder x hx).sub_const _).continuousAt.continuousWithinAt)
    (fun x hx => ((hder x (Ico_subset_Icc_self hx)).sub_const _).hasDerivWithinAt)
    (B := fun x : ℝ => 2 * C * N * (1 - Real.exp (-(x / h)))) (by simp [eS_zero]) hB
    (fun x hx => hbound x (Ico_subset_Icc_self hx)) (right_mem_Icc.mpr hY0)
  rw [← hN]
  refine h1.trans ?_
  have h2 : 1 - Real.exp (-(Y / h)) ≤ 1 := by linarith [Real.exp_pos (-(Y / h))]
  have h3 : 0 ≤ 2 * C * N := by positivity
  nlinarith

/-- The factors `e^{-λy}` at the end of the segment, `y = a - 2h`. -/
theorem exp_end_le {h Y : ℝ} (hh : 0 < h) (hY0 : 0 ≤ Y) (hY2 : Y ≤ 2) (hY : Y = aSing - 2 * h) :
    Real.exp (-(1 / h * Y)) ≤ 9 * Real.exp (-(aSing / h)) ∧
      ∀ m : ℝ, |m| ≤ 1 / 2 → ‖eS (m + 1 / h) Y‖ ≤ 27 * Real.exp (-(aSing / h)) := by
  have he2 : Real.exp 2 ≤ 9 := by
    have h1 : Real.exp 2 = Real.exp 1 ^ 2 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    have h2 := Real.exp_one_lt_three
    have h3 := Real.exp_pos 1
    rw [h1]
    nlinarith
  have hfast : Real.exp (-(1 / h * Y)) ≤ 9 * Real.exp (-(aSing / h)) := by
    have e : -(1 / h * Y) = 2 + -(aSing / h) := by
      rw [hY]
      field_simp
      ring
    rw [e, Real.exp_add]
    gcongr
  refine ⟨hfast, fun m hm => ?_⟩
  have e : -((m + 1 / h) * Y) = -(m * Y) + -(1 / h * Y) := by ring
  rw [norm_eS, e, Real.exp_add]
  have h1 : Real.exp (-(m * Y)) ≤ 3 := by
    have h2 : -(m * Y) ≤ 1 := by
      have := neg_abs_le (m * Y)
      rw [abs_mul, abs_of_nonneg hY0] at this
      nlinarith [abs_nonneg m]
    exact (Real.exp_le_exp.mpr h2).trans Real.exp_one_lt_three.le
  calc Real.exp (-(m * Y)) * Real.exp (-(1 / h * Y)) ≤ 3 * (9 * Real.exp (-(aSing / h))) := by
        gcongr
    _ = _ := by ring

/-- The functions `H_{ab}` at the end of the segment. -/
theorem hQ_end_le {C h : ℝ} {ω : ℝ × ℝ} {a b : ℤ × ℤ} {u : ℂ} (hh : 0 < h) (hC : 0 ≤ C)
    (hψ : ‖psi0 u‖ ^ 2 ≤ 4 / h ^ 2) (hψ' : ‖psi0 (-u)‖ ^ 2 ≤ 4 / h ^ 2)
    (hl : 1 / (2 * h) ≤ |lamK ω (a + b)|)
    (h1 : ‖gQ ω a b u‖ ≤ ‖psi0 u‖ ^ 2 * (C * h * (C * C)))
    (h2 : 1 / (2 * h) ≤ |lamK ω (-a + -b)| →
      ‖gQ ω (-a) (-b) (-u)‖ ≤ ‖psi0 (-u)‖ ^ 2 * (C * h * (C * C))) :
    ‖hQ ω a b u‖ ≤ 8 * C ^ 3 / h := by
  have h2' := h2 (by
    have : -a + -b = -(a + b) := (neg_add a b).symm
    rw [this, lamK_neg, abs_neg]
    exact hl)
  unfold hQ
  calc _ ≤ ‖psi0 u‖ ^ 2 * (C * h * (C * C)) + ‖psi0 (-u)‖ ^ 2 * (C * h * (C * C)) :=
        (norm_add_le _ _).trans (add_le_add h1 h2')
    _ ≤ 4 / h ^ 2 * (C * h * (C * C)) + 4 / h ^ 2 * (C * h * (C * C)) := by gcongr
    _ = _ := by field_simp; ring

/-- **The coefficients of `τ` and `τ²` in the fast entry**: `K_f = g_{0,1}(0) + g_{0,-1}(0)` is
`O(L_h)`, and `(H_{(1,0),(0,1)}(0) + H_{(-1,0),(0,1)}(0))/2 + H_{(0,1),(0,1)}(0) = -(a/(2h)) K_f +
O(L_h)`, uniformly in `|ν| ≤ ν₀h`. -/
theorem explicit_second {ν₀ : ℝ} (hν₀ : 0 ≤ ν₀) :
    ∃ C h₁ : ℝ, 0 ≤ C ∧ 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ ν : ℝ, |ν| ≤ ν₀ * h →
      ‖gA (ν, 1 / h) (0, 1) 0 + gA (ν, 1 / h) (0, -1) 0‖ ≤ C * Lh h ∧
      ‖1 / 2 * (hQ (ν, 1 / h) (1, 0) (0, 1) 0 + hQ (ν, 1 / h) (-1, 0) (0, 1) 0)
        + hQ (ν, 1 / h) (0, 1) (0, 1) 0
        + ((aSing / (2 * h) : ℝ) : ℂ) * (gA (ν, 1 / h) (0, 1) 0 + gA (ν, 1 / h) (0, -1) 0)‖
        ≤ C * Lh h := by
  obtain ⟨C, hC, hf⟩ := qA_facts
  have hC0 : 0 ≤ C := by linarith
  refine ⟨72 * C + (216 * C ^ 3 + 72 * C + 72 * C * ((4 + 6 * C) * ν₀) + 648 * C ^ 3
    + 2 * C * (72 * C)), min (1 / 4) (1 / (2 * (ν₀ + 1))), by positivity, by positivity,
    fun h hh hlt ν hν => ?_⟩
  obtain ⟨l1, l2⟩ := lt_min_iff.mp hlt
  have ha := three_half_lt_aSing
  have ha2 := aSing_lt_two
  have hν1 : |ν| ≤ 1 / 2 := by
    refine hν.trans ?_
    rw [lt_div_iff₀ (by positivity)] at l2
    nlinarith
  obtain ⟨hk, hq⟩ := hf h hh (ν, 1 / h)
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(aSing / h)) := ⟨_, rfl⟩
  have hE0 : 0 < E := hE ▸ Real.exp_pos _
  have hE1 : E ≤ 1 := by
    rw [hE, Real.exp_le_one_iff]
    have : 0 < aSing / h := by positivity
    linarith
  have hL : Lh h = E / h := by rw [Lh, hE]; ring
  obtain ⟨Y, hY⟩ : ∃ Y, Y = aSing - 2 * h := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by linarith
  have hYa : Y < aSing - h := by linarith
  have hY2 : Y ≤ 2 := by linarith
  obtain ⟨m1, m2⟩ := seg_mem (h := h) (y := Y) (by rwa [abs_of_nonneg hY0])
  -- the weight at the end of the segment
  have hψY : ‖psi0 (Y * I)‖ ^ 2 ≤ 4 / h ^ 2 := by
    refine (norm_psi0_iy_sq_le (by rw [abs_of_nonneg hY0]; linarith : |Y| < aSing)).trans ?_
    have e : dlt aSing Y = 2 * h := by
      unfold dlt
      rw [abs_of_nonneg hY0, hY]
      ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have : aSing ^ 2 ≤ 4 := by nlinarith
    have h2 : 0 ≤ h ^ 2 := by positivity
    nlinarith
  have hψY' : ‖psi0 (-(Y * I))‖ ^ 2 ≤ 4 / h ^ 2 := by rw [psi0_neg]; exact hψY
  -- the exponentials
  obtain ⟨hfast, hslow⟩ := exp_end_le hh hY0 hY2 hY
  rw [← hE] at hfast hslow
  -- the functions `H` at the end of the segment
  have hHY := fun (a b : ℤ × ℤ) (hl : 1 / (2 * h) ≤ |lamK (ν, 1 / h) (a + b)|) =>
    hQ_end_le hh hC0 hψY hψY' hl (((hq a b).2 _ m1).2 hl) ((hq (-a) (-b)).2 _ m2).2
  have hinv : 1 / (2 * h) = 1 / h / 2 := by field_simp
  have hih : 4 < 1 / h := by
    rw [lt_div_iff₀ hh]
    linarith
  have habs := abs_le.mp hν1
  have hl1 : 1 / (2 * h) ≤ |lamK (ν, 1 / h) ((1, 0) + (0, 1))| := by
    have e : lamK (ν, 1 / h) ((1, 0) + (0, 1)) = ν + 1 / h := by simp [lamK]
    rw [e, hinv]
    exact le_trans (by linarith [habs.1]) (le_abs_self _)
  have hl2 : 1 / (2 * h) ≤ |lamK (ν, 1 / h) ((-1, 0) + (0, 1))| := by
    have e : lamK (ν, 1 / h) ((-1, 0) + (0, 1)) = -ν + 1 / h := by simp [lamK]
    rw [e, hinv]
    exact le_trans (by linarith [habs.2]) (le_abs_self _)
  have e02 : lamK (ν, 1 / h) ((0, 1) + (0, 1)) = 1 / h + 1 / h := by
    simp [lamK]
    ring
  have hl3 : 1 / (2 * h) ≤ |lamK (ν, 1 / h) ((0, 1) + (0, 1))| := by
    rw [e02, hinv]
    exact le_trans (by linarith) (le_abs_self _)
  -- the coefficient of `τ`
  obtain ⟨K, hK⟩ : ∃ K, K = gA (ν, 1 / h) (0, 1) 0 + gA (ν, 1 / h) (0, -1) 0 := ⟨_, rfl⟩
  have l01 : lamK (ν, 1 / h) (0, 1) = 1 / h := by simp [lamK]
  have n3 : (-(0, 1) : ℤ × ℤ) = (0, -1) := by simp
  have hKb : ‖K‖ ≤ 72 * C * (E / h) := by
    have A3 := gA_seg hh (ν, 1 / h) (0, 1) hY0 hYa
    rw [n3, l01, ← hK] at A3
    have hl : 1 / (2 * h) ≤ |1 / h| := by
      rw [hinv]
      exact le_trans (by linarith) (le_abs_self _)
    have h1 := (hk (0, 1) _ m1).2.2 (by rw [l01]; exact hl)
    have h2 := (hk (0, -1) _ m2).2.2 (by
      have : lamK (ν, 1 / h) (0, -1) = -(1 / h) := by simp [lamK]
      rw [this, abs_neg]
      exact hl)
    rw [← A3, norm_mul, norm_eS]
    calc _ ≤ 9 * E * (4 / h ^ 2 * (C * h) + 4 / h ^ 2 * (C * h)) := by
          refine mul_le_mul hfast ((norm_add_le _ _).trans (add_le_add (h1.trans ?_)
            (h2.trans ?_))) (norm_nonneg _) (by positivity)
          · gcongr
          · gcongr
      _ = _ := by field_simp; ring
  rw [← hK, hL]
  have hEh : 0 < E / h := by positivity
  refine ⟨hKb.trans ?_, ?_⟩
  · refine mul_le_mul_of_nonneg_right ?_ hEh.le
    have : 0 ≤ 216 * C ^ 3 + 72 * C + 72 * C * ((4 + 6 * C) * ν₀) + 648 * C ^ 3
      + 2 * C * (72 * C) := by positivity
    linarith
  -- the sum over the slow harmonics
  obtain ⟨p, hp⟩ : ∃ p : ℝ → ℂ, p = fun y => eS (lamK (ν, 1 / h) ((1, 0) + (0, 1))) y
      * hQ (ν, 1 / h) (1, 0) (0, 1) (y * I)
    + eS (lamK (ν, 1 / h) ((-1, 0) + (0, 1))) y * hQ (ν, 1 / h) (-1, 0) (0, 1) (y * I) := ⟨_, rfl⟩
  have hp0 : p 0 = hQ (ν, 1 / h) (1, 0) (0, 1) 0 + hQ (ν, 1 / h) (-1, 0) (0, 1) 0 := by
    rw [hp]
    simp only [eS_zero, ofReal_zero, zero_mul, one_mul]
  have hder : ∀ y ∈ Icc (0 : ℝ) Y, HasDerivWithinAt (fun y : ℝ => p y - K / h * y)
      (K / h * ((eS ν y * bA (ν, 1 / h) (1, 0) (y * I) + eS (-ν) y * bA (ν, 1 / h) (-1, 0) (y * I))
          / psi0 (y * I) ^ 2) - K / h * 1) (Icc 0 Y) y := by
    intro y hy
    have h1 := slow_sum_deriv hh ν hy.1 (by linarith [hy.2] : y < aSing - h)
    rw [← hK] at h1
    have h2 : HasDerivAt (fun y : ℝ => K / h * (y : ℂ)) (K / h * 1) y :=
      (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (K / h)
    rw [hp]
    exact (h1.sub h2).hasDerivWithinAt
  have hbd : ∀ y ∈ Icc (0 : ℝ) Y, ‖K / h * ((eS ν y * bA (ν, 1 / h) (1, 0) (y * I)
      + eS (-ν) y * bA (ν, 1 / h) (-1, 0) (y * I)) / psi0 (y * I) ^ 2) - K / h * 1‖
        ≤ ‖K‖ * ((4 + 6 * C) * ν₀) := by
    intro y hy
    obtain ⟨n1, -⟩ := seg_mem (h := h) (y := y) (by rw [abs_of_nonneg hy.1]; linarith [hy.2])
    have h1 := slow_sum_le (h := h) hC0 hν1 hy.1 (hy.2.trans hY2) (div_ne_zero two_ne_zero
      (cosh_ne_zero_of_D zero_le_one (by linarith) n1)) (hk (1, 0) _ n1).2.1 (hk (-1, 0) _ n1).2.1
    rw [← mul_sub, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hh.le]
    calc _ ≤ ‖K‖ / h * ((4 + 6 * C) * (ν₀ * h)) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
          gcongr
      _ = _ := by field_simp
  have hmv := (convex_Icc (0 : ℝ) Y).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd
    (left_mem_Icc.mpr hY0) (right_mem_Icc.mpr hY0)
  simp only [ofReal_zero, mul_zero, sub_zero] at hmv
  rw [Real.norm_of_nonneg hY0] at hmv
  have hpY : ‖p Y‖ ≤ 432 * C ^ 3 * (E / h) := by
    have e1 : lamK (ν, 1 / h) ((1, 0) + (0, 1)) = ν + 1 / h := by simp [lamK]
    have e2 : lamK (ν, 1 / h) ((-1, 0) + (0, 1)) = -ν + 1 / h := by simp [lamK]
    rw [hp]
    simp only
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h1 := hHY (1, 0) (0, 1) hl1
    have h2 := hHY (-1, 0) (0, 1) hl2
    rw [e1, e2]
    calc _ ≤ 27 * E * (8 * C ^ 3 / h) + 27 * E * (8 * C ^ 3 / h) :=
          add_le_add (mul_le_mul (hslow ν hν1) h1 (norm_nonneg _) (by positivity))
            (mul_le_mul (hslow (-ν) (by rwa [abs_neg])) h2 (norm_nonneg _) (by positivity))
      _ = _ := by ring
  -- the harmonics `(0, ±2)`
  have hpair := fast_pair_le hC0 hh hY0 hYa (fun k u hu => (hk k u hu).1)
  rw [← hK, e02] at hpair
  have hpairY : ‖eS (1 / h + 1 / h) Y * hQ (ν, 1 / h) (0, 1) (0, 1) (Y * I)‖
      ≤ 648 * C ^ 3 * (E / h) := by
    have h1 := hHY (0, 1) (0, 1) hl3
    have e : -((1 / h + 1 / h) * Y) = -(1 / h * Y) + -(1 / h * Y) := by ring
    rw [norm_mul, norm_eS, e, Real.exp_add]
    calc _ ≤ (9 * E * (9 * 1)) * (8 * C ^ 3 / h) := by
          refine mul_le_mul (mul_le_mul hfast (hfast.trans (by linarith)) (Real.exp_pos _).le
            (by positivity)) h1 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  -- assembly
  obtain ⟨H, hH⟩ : ∃ H, H = hQ (ν, 1 / h) (0, 1) (0, 1) 0 := ⟨_, rfl⟩
  rw [← hp0, ← hH]
  rw [← hH] at hpair
  have hdec : 1 / 2 * p 0 + H + ((aSing / (2 * h) : ℝ) : ℂ) * K
      = 1 / 2 * p Y + K - 1 / 2 * (p Y - K / h * Y - p 0)
        + eS (1 / h + 1 / h) Y * hQ (ν, 1 / h) (0, 1) (0, 1) (Y * I)
        - (eS (1 / h + 1 / h) Y * hQ (ν, 1 / h) (0, 1) (0, 1) (Y * I) - H) := by
    have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
    rw [hY]
    push_cast
    field_simp
    ring
  rw [hdec]
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have r1 : ‖1 / 2 * p Y‖ ≤ 216 * C ^ 3 * (E / h) := by
    rw [norm_mul, hhalf]
    linarith
  have r2 : ‖1 / 2 * (p Y - K / h * Y - p 0)‖ ≤ 72 * C * ((4 + 6 * C) * ν₀) * (E / h) := by
    rw [norm_mul, hhalf]
    have h1 : ‖K‖ * ((4 + 6 * C) * ν₀) * Y ≤ 72 * C * (E / h) * ((4 + 6 * C) * ν₀) * 2 := by
      gcongr
    linarith
  have r3 : 2 * C * ‖K‖ ≤ 2 * C * (72 * C) * (E / h) := by
    calc 2 * C * ‖K‖ ≤ 2 * C * (72 * C * (E / h)) := by gcongr
      _ = _ := by ring
  have t1 := norm_sub_le (1 / 2 * p Y + K - 1 / 2 * (p Y - K / h * Y - p 0)
        + eS (1 / h + 1 / h) Y * hQ (ν, 1 / h) (0, 1) (0, 1) (Y * I))
    (eS (1 / h + 1 / h) Y * hQ (ν, 1 / h) (0, 1) (0, 1) (Y * I) - H)
  have t2 := norm_add_le (1 / 2 * p Y + K - 1 / 2 * (p Y - K / h * Y - p 0))
    (eS (1 / h + 1 / h) Y * hQ (ν, 1 / h) (0, 1) (0, 1) (Y * I))
  have t3 := norm_sub_le (1 / 2 * p Y + K) (1 / 2 * (p Y - K / h * Y - p 0))
  have t4 := norm_add_le (1 / 2 * p Y) K
  have t5 : 0 ≤ 72 * C * (E / h) := by positivity
  linarith

end Two

end Separatrix.Dynamics
