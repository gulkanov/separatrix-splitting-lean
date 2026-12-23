module

public import Separatrix.Dynamics.AppendixA5Modes
public import Separatrix.Dynamics.AppendixAAssembly
public import Separatrix.Dynamics.AppendixAM4

/-!
# Appendix A.7: the modes of the solution of Lemma A.5 satisfy (A.13)

Auxiliary facts for checking the hypotheses of `HJ_of_modes` for the solution of
Lemma A.5.

* `Gray_congr`: `G[f]_k(u)` depends only on the values of `f` on `D`.
* `Gray_zero_mode`: for `k = 0`, `G[f]_0 = ∫_0^∞ f(u - t) dt`.
* `Amode`, `Amode_props`: the modes `A_k = z g_k ψ₀²/2` of `A = ½ z g(θ) ψ₀²` are holomorphic on
  `D`, `|A_k| ≤ (|z||g_k|/2) m`, and `∂_u A_k = -z g_k ψ₀² tanh u` there.
* `weight_ray_integral_bounded`: `∫_0^∞ m(u - t) dt` is bounded on `D` for fixed `κh`.
* `mode_A13`: **the mode equations (A.13)**: if `W_k = G[∂_u A]_k - B[N]_k` at `u ∈ D`, then
  `T₁,k = G[A_k] - G[N_k]` satisfies `∂_u T₁,k = W_k` and `W_k + (ik/h) T₁,k = A_k - N_k`
  (for `k = 0` with `g_0 = 0`).
* `E1_HJ_fixed_z`: **equation (3.5) is solved for a fixed `z`**: for `κ ≥ K₀ |z| Σ_k e^{σ|k|}|g_k|`
  the function `T = 4 tanh u + Σ_k T₁,k(u) e^{ikθ}`, built from the solution of Lemma A.5, solves
  (3.5) on `D × {|Im θ| < σ}`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology

/-- `G[f]_k(u)` depends only on the values of `f` on `D`. -/
theorem Gray_congr {ϱ₁ ϱ₂ κ h : ℝ} (hϱ : ϱ₁ < ϱ₂) (k : ℤ) (lam : ℂ) {f g : ℂ → ℂ}
    (hfg : ∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, f v = g v) {u : ℂ} (hu : u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h) :
    Gray (rayDir k) lam f u = Gray (rayDir k) lam g u := by
  unfold Gray rayInt
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [hfg _ (lemma_A_2 hϱ hu k (le_of_lt ht))]

/-- For `k = 0`: `G[f]_0 = G` with `d = 1`, `λ = 0`. -/
theorem Gray_zero_mode (h : ℝ) (f : ℂ → ℂ) :
    Gray (rayDir 0) (I * ((0 : ℤ) : ℂ) * rayDir 0 / h) f = Gray 1 0 f := by
  rw [rayDir_zero]
  simp

/-- The modes `A_k = z g_k ψ₀²/2` of `A = ½ z g(θ) ψ₀²`. -/
def Amode (z : ℂ) (gk : ℝ) (u : ℂ) : ℂ := z * gk * psi0 u ^ 2 / 2

/-- The modes of `A` are holomorphic on `D`, `|A_k| ≤ (|z||g_k|/2) m` and
`∂_u A_k = -z g_k ψ₀² tanh u` there. -/
theorem Amode_props {ϱ₁ ϱ₂ κ h : ℝ} (hϱ1 : 0 < ϱ₁) (hκh : 0 ≤ κ * h) (z : ℂ) (gk : ℝ) :
    DifferentiableOn ℂ (Amode z gk) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) ∧
      (∀ u, ‖Amode z gk u‖ ≤ mWeight u * (‖z‖ * |gk| / 2)) ∧
      ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h,
        HasDerivAt (Amode z gk) (-(z * gk * (psi0 u ^ 2 * Complex.tanh u))) u := by
  have hder : ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h,
      HasDerivAt (Amode z gk) (-(z * gk * (psi0 u ^ 2 * Complex.tanh u))) u := by
    intro u hu
    have hc := cosh_ne_zero_of_D hϱ1.le hκh hu
    have h1 := ((hasDerivAt_psi0_sq hc).const_mul (z * gk)).div_const 2
    unfold Amode
    convert h1 using 1
    ring
  refine ⟨fun u hu => (hder u hu).differentiableAt.differentiableWithinAt, fun u => ?_, hder⟩
  unfold Amode mWeight
  rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    norm_pow]
  have h1 := norm_nonneg (Complex.tanh u)
  have h2 := norm_nonneg z
  have h3 := abs_nonneg gk
  have h4 := sq_nonneg ‖psi0 u‖
  nlinarith [mul_nonneg (mul_nonneg (mul_nonneg h2 h3) h4) h1]

/-- `∫_0^∞ m(u - t) dt` is bounded on `D` for fixed `κh > 0`. -/
theorem weight_ray_integral_bounded {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∀ κ h : ℝ, 0 < κ * h → ∃ IM : ℝ, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h,
      ∫ t in Ioi (0 : ℝ), mWeight (u - 1 * t) ≤ IM := by
  intro κ h hκh
  obtain ⟨M₁, μ₁, -, hM, hw⟩ := weight_m1_m2 hϱ1 hϱ
  obtain ⟨Mb', hMb0, hmbd⟩ := mWeight_bounded_D hϱ1 hϱ
  obtain ⟨Mb, hMb⟩ : ∃ x : ℝ, x = Mb' * max 1 ((Real.sqrt 2 / (κ * h)) ^ 3) := ⟨_, rfl⟩
  have hMb0' : 0 ≤ Mb := by rw [hMb]; positivity
  obtain ⟨-, h1', -, -⟩ := hw κ h hκh.le
  -- on `[0, T]`, `T = a + ϱ₁`, the weight is at most `M_b`, beyond it `M₁ e^{2 Re}`
  obtain ⟨C, hC⟩ : ∃ C : ℝ,
      C = Mb * Real.exp (2 * (aSing + ϱ₁)) + M₁ * Real.exp (2 * aSing) := ⟨_, rfl⟩
  refine ⟨C / 2, fun u hu => ?_⟩
  have hre : u.re < aSing := by
    rcases hu with hloc | hout
    · have : u.re < -ϱ₁ := hloc
      have ha : 0 < aSing := by unfold aSing; positivity
      linarith
    · have h1 : |u.im| < aSing - κ * h - u.re := hout.1
      have := abs_nonneg u.im
      linarith
  have hint := integrableOn_weight_ray hϱ1 hϱ hκh.le hu
  have hbound : ∀ t ∈ Ioi (0 : ℝ), mWeight (u - 1 * t) ≤ C * Real.exp (-2 * t) := by
    intro t ht
    have hsD := ray_mem_D_one hϱ hu (le_of_lt ht)
    have hE0 : 0 ≤ M₁ * Real.exp (2 * aSing) * Real.exp (-2 * t) := by positivity
    have hE1 : 0 ≤ Mb * Real.exp (2 * (aSing + ϱ₁)) * Real.exp (-2 * t) := by positivity
    rw [hC]
    by_cases htT : t ≤ aSing + ϱ₁
    · have h1 := hMb ▸ hmbd κ h hκh _ hsD
      have h2 : 1 ≤ Real.exp (2 * (aSing + ϱ₁)) * Real.exp (-2 * t) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith)
      have h3 : Mb ≤ Mb * (Real.exp (2 * (aSing + ϱ₁)) * Real.exp (-2 * t)) :=
        le_mul_of_one_le_right hMb0' h2
      nlinarith
    · have hsre : (u - 1 * (t : ℂ)).re = u.re - t := by simp
      have hle : (u - 1 * (t : ℂ)).re ≤ -ϱ₁ := by
        rw [hsre]
        linarith [not_le.mp htT]
      have h2 := h1' _ hle
      rw [hsre] at h2
      have h3 : Real.exp (2 * (u.re - t)) ≤ Real.exp (2 * aSing) * Real.exp (-2 * t) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      have h4 : mWeight (u - 1 * t) ≤ M₁ * (Real.exp (2 * aSing) * Real.exp (-2 * t)) :=
        h2.trans (mul_le_mul_of_nonneg_left h3 hM)
      nlinarith
  have hexp : IntegrableOn (fun t : ℝ => C * Real.exp (-2 * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by norm_num) 0).const_mul C
  calc ∫ t in Ioi (0 : ℝ), mWeight (u - 1 * t) ≤ ∫ t in Ioi (0 : ℝ), C * Real.exp (-2 * t) :=
        setIntegral_mono_on hint hexp measurableSet_Ioi hbound
    _ = C / 2 := by
        rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num) 0]
        simp
        ring


theorem Gray_zero_fun (d lam : ℂ) (u : ℂ) : Gray d lam (fun _ => 0) u = 0 := by
  unfold Gray rayInt
  simp

/-- **The mode equations (A.13)** for one mode of the solution of Lemma A.5: let `N_k` be
holomorphic on `D` with `|N_k| ≤ S_N m`, and `W_k = G[∂_u A_k](u) - B[N]_k(u)` with
`A_k = z g_k ψ₀²/2` (and `g_0 = 0`). Then `T₁,k = G[A_k] - G[N_k]` satisfies `∂_u T₁,k = W_k` and
`W_k + (ik/h) T₁,k = A_k - N_k` at `u`. -/
theorem mode_A13 {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) {κ h : ℝ} (hh : 0 < h)
    (hκ : 1 ≤ κ) (k : ℤ) {z : ℂ} {gk : ℝ} (hgk : k = 0 → gk = 0) {Nk : ℂ → ℂ} {SN : ℝ}
    (hSN : 0 ≤ SN) (hNd : DifferentiableOn ℂ Nk (Dloc ϱ₁ ∪ Dout ϱ₂ κ h))
    (hNb : ∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖Nk v‖ ≤ SN * mWeight v) {Wk u : ℂ}
    (hu : u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h)
    (hfix : Wk = Gray (rayDir k) (I * k * rayDir k / h)
      (fun v => -(z * gk * (psi0 v ^ 2 * Complex.tanh v))) u - BopW h k Nk u) :
    HasDerivAt (fun v => Gray (rayDir k) (I * k * rayDir k / h) (Amode z gk) v
        - Gray (rayDir k) (I * k * rayDir k / h) Nk v) Wk u ∧
      Wk + I * k / h * (Gray (rayDir k) (I * k * rayDir k / h) (Amode z gk) u
        - Gray (rayDir k) (I * k * rayDir k / h) Nk u) = Amode z gk u - Nk u := by
  have hκh : 0 ≤ κ * h := mul_nonneg (by linarith) hh.le
  obtain ⟨hAd, hAb, hAder⟩ := Amode_props (ϱ₂ := ϱ₂) (κ := κ) (h := h) hϱ1 hκh z gk
  have hS : 0 ≤ ‖z‖ * |gk| / 2 := by positivity
  have hAb' : ∀ s ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖Amode z gk s‖ ≤ ‖z‖ * |gk| / 2 * mWeight s :=
    fun s _ => by rw [mul_comm]; exact hAb s
  by_cases hk : k = 0
  · subst hk
    have hg0 := hgk rfl
    subst hg0
    have hGA : ∀ v, Gray (rayDir 0) (I * ((0 : ℤ) : ℂ) * rayDir 0 / h) (Amode z 0) v = 0 := by
      intro v
      have e : Amode z 0 = fun _ => 0 := funext fun w => by simp [Amode]
      rw [e, Gray_zero_fun]
    have hGdA : Gray (rayDir 0) (I * ((0 : ℤ) : ℂ) * rayDir 0 / h)
        (fun v => -(z * ((0 : ℝ) : ℂ) * (psi0 v ^ 2 * Complex.tanh v))) u = 0 := by
      have e : (fun v => -(z * ((0 : ℝ) : ℂ) * (psi0 v ^ 2 * Complex.tanh v))) = fun _ => 0 :=
        funext fun w => by simp
      rw [e, Gray_zero_fun]
    have hfix' : Wk = -Nk u := by
      rw [hfix, hGdA]
      unfold BopW
      simp
    have hN2 := (lemma_A_4_item2_weight_zero hϱ1 hϱ hκh hSN hNd hNb).2 u hu
    rw [← Gray_zero_mode h Nk] at hN2
    refine ⟨?_, ?_⟩
    · have e : (fun v => Gray (rayDir 0) (I * ((0 : ℤ) : ℂ) * rayDir 0 / h) (Amode z 0) v
          - Gray (rayDir 0) (I * ((0 : ℤ) : ℂ) * rayDir 0 / h) Nk v)
          = fun v => -Gray (rayDir 0) (I * ((0 : ℤ) : ℂ) * rayDir 0 / h) Nk v :=
        funext fun v => by rw [hGA v]; ring
      rw [e, hfix']
      exact hN2.neg
    · rw [hfix', hGA u]
      simp [Amode]
  · have hA2 := (lemma_A_4_item2_weight hϱ1 hϱ hh hκ hk hS hAd hAb').2 u hu
    have hdAb : ∀ s ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖deriv (Amode z gk) s‖ ≤ ‖z‖ * |gk| * mWeight s := by
      intro s hs
      rw [(hAder s hs).deriv, norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have := norm_psi0_sq_tanh_le s
      have h0 : 0 ≤ ‖z‖ * |gk| := by positivity
      exact mul_le_mul_of_nonneg_left this h0
    have hA3 := lemma_A_4_item3_weight hϱ1 hϱ hh hκ hk hS (by positivity) hAd hAb' hdAb u hu
    have hcong : Gray (rayDir k) (I * k * rayDir k / h) (deriv (Amode z gk)) u
        = Gray (rayDir k) (I * k * rayDir k / h)
          (fun v => -(z * gk * (psi0 v ^ 2 * Complex.tanh v))) u :=
      Gray_congr hϱ k _ (fun v hv => (hAder v hv).deriv) hu
    rw [hcong] at hA3
    have hN2 := (lemma_A_4_item2_weight hϱ1 hϱ hh hκ hk hSN hNd hNb).2 u hu
    obtain ⟨h1, h2⟩ := E1_mode_equations hA2 hA3 hN2
    have hW : Gray (rayDir k) (I * k * rayDir k / h)
        (fun v => -(z * gk * (psi0 v ^ 2 * Complex.tanh v))) u
        - (Nk u - I * k / h * Gray (rayDir k) (I * k * rayDir k / h) Nk u) = Wk := by
      rw [hfix]
      unfold BopW
      ring
    rw [hW] at h1 h2
    exact ⟨h1, h2⟩


theorem psi0_differentiableOn {ϱ₁ ϱ₂ κ h : ℝ} (hϱ1 : 0 < ϱ₁) (hκh : 0 ≤ κ * h) :
    DifferentiableOn ℂ psi0 (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) := by
  intro v hv
  have hc := cosh_ne_zero_of_D hϱ1.le hκh hv
  have e : psi0 = fun w => 2 / Complex.cosh w := funext fun w => by rw [psi0]
  rw [e]
  exact ((differentiableAt_const _).div Complex.differentiable_cosh.differentiableAt
    hc).differentiableWithinAt

theorem tanh_differentiableOn {ϱ₁ ϱ₂ κ h : ℝ} (hϱ1 : 0 < ϱ₁) (hκh : 0 ≤ κ * h) :
    DifferentiableOn ℂ Complex.tanh (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) := by
  intro v hv
  have hc := cosh_ne_zero_of_D hϱ1.le hκh hv
  have e : Complex.tanh = fun w => Complex.sinh w / Complex.cosh w :=
    funext fun w => by rw [Complex.tanh]
  rw [e]
  exact (Complex.differentiable_sinh.differentiableAt.div
    Complex.differentiable_cosh.differentiableAt hc).differentiableWithinAt

theorem coeff_support (g : Separatrix.Borel.TrigPoly) (k : ℤ)
    (hk : k ∉ Finset.Icc (-(g.deg : ℤ)) g.deg) : g.coeff k = 0 := by
  have hlt : (g.deg : ℤ) < |k| := by
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
    rcases hk with hk | hk
    · rw [abs_of_neg (by omega)]
      omega
    · rw [abs_of_pos (by omega)]
      exact hk
  exact g.coeff_eq_zero k hlt

/-- The modes of `w₀ = G[∂_u A]`, `(∂_u A)_k = -z g_k ψ₀² tanh u`, are holomorphic on `D` and
dominated by `C_P h |z| |g_k|` (for `g_0 = 0`). -/
theorem w0_dom {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) (g : Separatrix.Borel.TrigPoly)
    (hg : g.MeanZero) :
    ∃ CP₂ : ℝ, 0 ≤ CP₂ ∧ ∀ κ h σ : ℝ, 0 < h → 1 ≤ κ → ∀ z : ℂ,
      Dom (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) mWeight σ
        (fun k u => Gray (rayDir k) (I * k * rayDir k / h)
          (fun v => -(z * (g.coeff k : ℂ) * (psi0 v ^ 2 * Complex.tanh v))) u)
        (fun k => CP₂ * h * (‖z‖ * |g.coeff k|)) := by
  obtain ⟨CP₂, hCP₂, hw0⟩ := lemma_A_5_w0_mode hϱ1 hϱ
  refine ⟨CP₂, hCP₂, ?_⟩
  intro κ h σ hh hκ z
  have hκh : 0 < κ * h := mul_pos (by linarith) hh
  have hm : ∀ u, 0 ≤ mWeight u := fun u => by unfold mWeight; positivity
  have hg0 : ∀ k : ℤ, k = 0 → g.coeff k = 0 := fun k hk => by rw [hk]; exact hg
  -- the modes of `w₀ = G[∂_u A]`
  have hdAd : ∀ k : ℤ, DifferentiableOn ℂ
      (fun v => -(z * (g.coeff k : ℂ) * (psi0 v ^ 2 * Complex.tanh v))) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) :=
    fun k => ((differentiableOn_const _).mul (((psi0_differentiableOn hϱ1 hκh.le).pow 2).mul
      (tanh_differentiableOn hϱ1 hκh.le))).neg
  have hdAb : ∀ k : ℤ, ∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h,
      ‖-(z * (g.coeff k : ℂ) * (psi0 v ^ 2 * Complex.tanh v))‖ ≤ ‖z‖ * |g.coeff k| * mWeight v := by
    intro k v _
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_psi0_sq_tanh_le v) (by positivity)
  refine ⟨fun k => by positivity, ?_, fun k => ?_, fun k u hu => ?_⟩
  · apply summable_of_ne_finset_zero (s := Finset.Icc (-(g.deg : ℤ)) g.deg)
    intro k hk
    rw [coeff_support g k hk]
    simp
  · by_cases hk : k = 0
    · have e : (fun u => Gray (rayDir k) (I * k * rayDir k / h)
          (fun v => -(z * (g.coeff k : ℂ) * (psi0 v ^ 2 * Complex.tanh v))) u) = fun _ => 0 :=
        funext fun u => by
          have e' : (fun v => -(z * (g.coeff k : ℂ) * (psi0 v ^ 2 * Complex.tanh v)))
              = fun _ => 0 := funext fun v => by rw [hg0 k hk]; simp
          rw [e', Gray_zero_fun]
      rw [e]
      exact differentiableOn_const 0
    · exact (lemma_A_4_item2_weight hϱ1 hϱ hh hκ hk (S := ‖z‖ * |g.coeff k|) (by positivity)
        (hdAd k) (hdAb k)).1
  · by_cases hk : k = 0
    · have e' : (fun v => -(z * (g.coeff k : ℂ) * (psi0 v ^ 2 * Complex.tanh v)))
          = fun _ => 0 := funext fun v => by rw [hg0 k hk]; simp
      rw [e', Gray_zero_fun, norm_zero]
      exact mul_nonneg (hm u) (by positivity)
    · have h1 := hw0 κ h hh hκ z (g.coeff k) k hk u hu
      rw [Complex.norm_real, Real.norm_eq_abs] at h1
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        have h2 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
        have h3 : ((|k| : ℤ) : ℝ) = |(k : ℝ)| := Int.cast_abs
        rw [← h3]
        exact_mod_cast h2
      have h4 : h / |(k : ℝ)| ≤ h := div_le_self hh.le hk1
      have h5 : 0 ≤ mWeight u * (‖z‖ * |g.coeff k|) := mul_nonneg (hm u) (by positivity)
      calc _ ≤ CP₂ * (h / |(k : ℝ)|) * mWeight u * (‖z‖ * |g.coeff k|) := h1
        _ = CP₂ * (h / |(k : ℝ)|) * (mWeight u * (‖z‖ * |g.coeff k|)) := by ring
        _ ≤ CP₂ * h * (mWeight u * (‖z‖ * |g.coeff k|)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hCP₂) h5
        _ = mWeight u * (CP₂ * h * (‖z‖ * |g.coeff k|)) := by ring

/-- For fixed `κ, h` the modes of `G` are bounded on `D`: `|G[f]_k| ≤ K S` if `|f| ≤ S m` there. -/
theorem Gray_bound_D {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∀ κ h : ℝ, 0 < h → 1 ≤ κ → ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ (k : ℤ) (f : ℂ → ℂ) (S' : ℝ), 0 ≤ S' →
      (∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖f v‖ ≤ S' * mWeight v) →
      ∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖Gray (rayDir k) (I * k * rayDir k / h) f v‖ ≤ Kc * S' := by
  intro κ h hh hκ
  obtain ⟨CP₃, hCP₃, hA4⟩ := lemma_A_4_item1_weight hϱ1 hϱ
  obtain ⟨M₁, hM₁, hmbd⟩ := mWeight_bounded_D hϱ1 hϱ
  have hκh : 0 < κ * h := mul_pos (by linarith) hh
  have hm : ∀ u, 0 ≤ mWeight u := fun u => by unfold mWeight; positivity
  obtain ⟨Mb, hMb⟩ : ∃ x : ℝ, x = M₁ * max 1 ((Real.sqrt 2 / (κ * h)) ^ 3) := ⟨_, rfl⟩
  have hMb0 : 0 ≤ Mb := by rw [hMb]; positivity
  have hmb : ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, mWeight u ≤ Mb := fun u hu => hMb ▸ hmbd κ h hκh u hu
  obtain ⟨IM, hIM⟩ := weight_ray_integral_bounded hϱ1 hϱ κ h hκh
  obtain ⟨Kc, hKc⟩ : ∃ x : ℝ, x = CP₃ * h * Mb + |IM| := ⟨_, rfl⟩
  have hKc1 : CP₃ * h * Mb ≤ Kc := by rw [hKc]; linarith [abs_nonneg IM]
  have hKc2 : |IM| ≤ Kc := by
    rw [hKc]
    have := mul_nonneg (mul_nonneg hCP₃ hh.le) hMb0
    linarith
  have hKc0 : 0 ≤ Kc := (abs_nonneg IM).trans hKc2
  refine ⟨Kc, hKc0, ?_⟩
  intro k f S' hS' hf v hv
  by_cases hk : k = 0
  · subst hk
    rw [Gray_zero_mode]
    have h1 := G0_bound hϱ1 hϱ hκh.le hf hv
    have h2 := hIM v hv
    calc _ ≤ S' * ∫ t in Ioi (0 : ℝ), mWeight (v - 1 * t) := h1
      _ ≤ S' * |IM| := mul_le_mul_of_nonneg_left (h2.trans (le_abs_self _)) hS'
      _ ≤ S' * Kc := mul_le_mul_of_nonneg_left hKc2 hS'
      _ = Kc * S' := by ring
  · rw [Gray_rayDir]
    have h1 := hA4 κ h hh hκ v hv k hk f S' hS' (fun t ht => hf _ (lemma_A_2 hϱ hv k ht))
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      have h2 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
      have h3 : ((|k| : ℤ) : ℝ) = |(k : ℝ)| := Int.cast_abs
      rw [← h3]
      exact_mod_cast h2
    have h4 : h / |(k : ℝ)| ≤ h := div_le_self hh.le hk1
    have hmv := hmb v hv
    have hmv0 := hm v
    have h5 : CP₃ * (h / |(k : ℝ)|) * mWeight v ≤ CP₃ * h * Mb :=
      mul_le_mul (mul_le_mul_of_nonneg_left h4 hCP₃) hmv hmv0 (mul_nonneg hCP₃ hh.le)
    calc _ ≤ CP₃ * (h / |(k : ℝ)|) * mWeight v * S' := h1
      _ ≤ CP₃ * h * Mb * S' := mul_le_mul_of_nonneg_right h5 hS'
      _ ≤ Kc * S' := mul_le_mul_of_nonneg_right hKc1 hS'

/-- **Equation (3.5) for a fixed `z`** (the direct proof of (E1) without the joint analyticity):
there is `K₀`, depending only on `ϱ₁, ϱ₂`, such that for `h > 0`, `κ ≥ 1`, `κh ≤ 1`, `σ > 0` and
`κ ≥ K₀ |z| Σ_k e^{σ|k|}|g_k|` there are modes `T₁,k` for which
`T = 4 tanh u + Σ_k T₁,k(u) e^{ikθ}` solves (3.5) at every `u ∈ D`, `|Im θ| < σ`. -/
theorem E1_HJ_fixed_z {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) (g : Separatrix.Borel.TrigPoly)
    (hg : g.MeanZero) :
    ∃ K₀ CP C₄ : ℝ, 0 ≤ K₀ ∧ 0 ≤ CP ∧ 0 ≤ C₄ ∧ ∀ κ h σ : ℝ, 0 < h → 1 ≤ κ → κ * h ≤ 1 →
      0 < σ → ∀ z : ℂ,
      K₀ * ‖z‖ * (∑ k ∈ Finset.Icc (-(g.deg : ℤ)) g.deg, wtS σ k * |g.coeff k|) ≤ κ →
      ∃ T1 : ℤ → ℂ → ℂ, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ∀ θ : ℂ, |θ.im| < σ →
        HJ g h (fun u θ _ => 4 * Complex.tanh u + ∑' k, T1 k u * cexp (k * θ * I)) u θ z ∧
        (u ∈ Dloc ϱ₁ →
          ‖Eu (fun u θ _ => 4 * Complex.tanh u + ∑' k, T1 k u * cexp (k * θ * I)) u θ z‖
            ≤ (2 + 1 / Real.sinh ϱ₁) * (2 * (CP * h * ‖z‖
              * ∑ k ∈ Finset.Icc (-(g.deg : ℤ)) g.deg, wtS σ k * |g.coeff k|))) ∧
        (u ∈ Dout ϱ₂ κ h →
          ‖Eu (fun u θ _ => 4 * Complex.tanh u + ∑' k, T1 k u * cexp (k * θ * I)) u θ z‖
            ≤ C₄ * (2 * (CP * h * ‖z‖
              * ∑ k ∈ Finset.Icc (-(g.deg : ℤ)) g.deg, wtS σ k * |g.coeff k|))
              * ‖Complex.cosh u‖ ^ 2 / ‖u ^ 2 + (aSing : ℂ) ^ 2‖ ^ 3) := by
  obtain ⟨CP₁, C₃, hCP₁, hC₃, hA5⟩ := lemma_A_5_modes hϱ1 hϱ
  obtain ⟨CP₂, hCP₂, hw0d⟩ := w0_dom hϱ1 hϱ g hg
  obtain ⟨C₃', hC₃', hNbd⟩ := lemma_A_5_N_bound hϱ1 hϱ
  obtain ⟨M₁, hM₁, hmbd⟩ := mWeight_bounded_D hϱ1 hϱ
  obtain ⟨C₄, hC₄, hE1⟩ := E1_of_weight_bound hϱ1 hϱ
  refine ⟨8 * (1 + CP₁) * C₃ * CP₂, CP₂, C₄, by positivity, hCP₂, hC₄, ?_⟩
  intro κ h σ hh hκ hκh1 hσ z hsmall
  have hκh : 0 < κ * h := mul_pos (by linarith) hh
  have hm : ∀ u, 0 ≤ mWeight u := fun u => by unfold mWeight; positivity
  obtain ⟨Gs, hGs⟩ : ∃ x : ℝ,
      x = ∑ k ∈ Finset.Icc (-(g.deg : ℤ)) g.deg, wtS σ k * |g.coeff k| := ⟨_, rfl⟩
  have hGs0 : 0 ≤ Gs := by
    rw [hGs]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (wtS_pos σ k).le (abs_nonneg _)
  rw [← hGs] at hsmall
  have hg0 : ∀ k : ℤ, k = 0 → g.coeff k = 0 := fun k hk => by rw [hk]; exact hg
  have hw₀ := hw0d κ h σ hh hκ z
  have hns₀ : nrmS σ (fun k => CP₂ * h * (‖z‖ * |g.coeff k|)) = CP₂ * h * ‖z‖ * Gs := by
    unfold nrmS
    rw [tsum_eq_sum (s := Finset.Icc (-(g.deg : ℤ)) g.deg) (fun k hk => by
      simp [coeff_support g k hk]), hGs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hsm : (1 + CP₁) * (C₃ / (2 * (κ * h)))
      * (2 * nrmS σ (fun k => CP₂ * h * (‖z‖ * |g.coeff k|))) ≤ 1 / 8 := by
    rw [hns₀]
    have e : (1 + CP₁) * (C₃ / (2 * (κ * h))) * (2 * (CP₂ * h * ‖z‖ * Gs))
        = (1 + CP₁) * C₃ * CP₂ * ‖z‖ * Gs / κ := by
      field_simp
    rw [e, div_le_iff₀ (by linarith)]
    linarith
  obtain ⟨W, S, hW, hSn, hfix⟩ := hA5 κ h σ (2 * nrmS σ (fun k => CP₂ * h * (‖z‖ * |g.coeff k|)))
    hh hκ hκh1 hσ.le (by rw [hns₀]; positivity) hsm _ _ hw₀ (by linarith)
  -- the bound of the weight on `D` and of the integrals of the mode `k = 0`
  obtain ⟨Mb, hMb⟩ : ∃ x : ℝ, x = M₁ * max 1 ((Real.sqrt 2 / (κ * h)) ^ 3) := ⟨_, rfl⟩
  have hMb0 : 0 ≤ Mb := by rw [hMb]; positivity
  have hmb : ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, mWeight u ≤ Mb := fun u hu => hMb ▸ hmbd κ h hκh u hu
  -- the modes of `N(W)`
  obtain ⟨hNb, -⟩ := hNbd κ h σ hκh hκh1 hσ.le W W S S hW.nonneg hW.nonneg hW.summ hW.summ
    hW.bound hW.bound
  obtain ⟨hconv, hconvsum, -⟩ := weighted_conv_le hσ.le hW.nonneg hW.nonneg hW.summ hW.summ
  have hc0 : 0 ≤ C₃' / (2 * (κ * h)) := by positivity
  have hSN0 : ∀ k, 0 ≤ C₃' / (2 * (κ * h)) * ∑' l, S l * S (k - l) := fun k =>
    mul_nonneg hc0 (tsum_nonneg fun l => mul_nonneg (hW.nonneg l) (hW.nonneg (k - l)))
  have hNk : ∀ k, ∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h,
      ‖(∑' l, W l v * W (k - l) v) / (2 * psi0 v ^ 2)‖
        ≤ (C₃' / (2 * (κ * h)) * ∑' l, S l * S (k - l)) * mWeight v := by
    intro k v hv
    have h1 := hNb k v hv
    calc _ ≤ mWeight v * (C₃' / (2 * (κ * h))) * ∑' l, S l * S (k - l) := h1
      _ = _ := by ring
  have hNd : ∀ k, DifferentiableOn ℂ (fun v => (∑' l, W l v * W (k - l) v) / (2 * psi0 v ^ 2))
      (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) := fun k =>
    N_mode_differentiableOn hϱ1 hϱ hκh hW.nonneg hW.nonneg (hconv k) hW.bound hW.bound hW.holo
      hW.holo
  obtain ⟨Kc, hKc0, hGb⟩ := Gray_bound_D hϱ1 hϱ κ h hh hκ
  -- the modes of `T₁` and their equations
  refine ⟨fun k v => Gray (rayDir k) (I * k * rayDir k / h) (Amode z (g.coeff k)) v
    - Gray (rayDir k) (I * k * rayDir k / h)
      (fun v => (∑' l, W l v * W (k - l) v) / (2 * psi0 v ^ 2)) v, ?_⟩
  intro u hu θ hθ
  have hmodes := fun (k : ℤ) (v : ℂ) (hv : v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h) =>
    mode_A13 hϱ1 hϱ hh hκ k (gk := g.coeff k) (hg0 k) (hSN0 k) (hNd k) (hNk k) hv (hfix k v hv)
  have hgsum : Summable fun k => wtS σ k * |g.coeff k| := by
    apply summable_of_ne_finset_zero (s := Finset.Icc (-(g.deg : ℤ)) g.deg)
    intro k hk
    rw [coeff_support g k hk]
    simp
  have hbS : Summable fun k => (Mb * S k + Kc * (‖z‖ * |g.coeff k| / 2
      + C₃' / (2 * (κ * h)) * ∑' l, S l * S (k - l))) * Real.exp (|(k : ℝ)| * σ) := by
    refine (((hW.summ.mul_left Mb).add (((hgsum.mul_left (‖z‖ / 2)).add
      (hconvsum.mul_left (C₃' / (2 * (κ * h))))).mul_left Kc))).congr fun k => ?_
    unfold wtS
    rw [mul_comm σ]
    ring
  have hTbS : ∀ k, ∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h,
      ‖Gray (rayDir k) (I * k * rayDir k / h) (Amode z (g.coeff k)) v
        - Gray (rayDir k) (I * k * rayDir k / h)
          (fun v => (∑' l, W l v * W (k - l) v) / (2 * psi0 v ^ 2)) v‖
      ≤ Mb * S k + Kc * (‖z‖ * |g.coeff k| / 2
        + C₃' / (2 * (κ * h)) * ∑' l, S l * S (k - l)) := by
    intro k v hv
    have hA := hGb k (Amode z (g.coeff k)) (‖z‖ * |g.coeff k| / 2) (by positivity)
      (fun w _ => le_of_le_of_eq
        ((Amode_props (ϱ₂ := ϱ₂) (κ := κ) (h := h) hϱ1 hκh.le z (g.coeff k)).2.1 w)
        (mul_comm _ _)) v hv
    have hN := hGb k _ _ (hSN0 k) (hNk k) v hv
    have hS0 : 0 ≤ Mb * S k := mul_nonneg hMb0 (hW.nonneg k)
    calc ‖Gray (rayDir k) (I * k * rayDir k / h) (Amode z (g.coeff k)) v
          - Gray (rayDir k) (I * k * rayDir k / h)
            (fun v => (∑' l, W l v * W (k - l) v) / (2 * psi0 v ^ 2)) v‖
        ≤ ‖Gray (rayDir k) (I * k * rayDir k / h) (Amode z (g.coeff k)) v‖
          + ‖Gray (rayDir k) (I * k * rayDir k / h)
            (fun v => (∑' l, W l v * W (k - l) v) / (2 * psi0 v ^ 2)) v‖ := norm_sub_le _ _
      _ ≤ Kc * (‖z‖ * |g.coeff k| / 2) + Kc * (C₃' / (2 * (κ * h)) * ∑' l, S l * S (k - l)) :=
          add_le_add hA hN
      _ ≤ _ := by nlinarith
  have hWbS : ∀ k, ∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖W k v‖ ≤ Mb * S k + Kc * (‖z‖ * |g.coeff k| / 2
      + C₃' / (2 * (κ * h)) * ∑' l, S l * S (k - l)) := by
    intro k v hv
    have h1 := hW.bound k v hv
    have h2 : mWeight v * S k ≤ Mb * S k := mul_le_mul_of_nonneg_right (hmb v hv) (hW.nonneg k)
    have h3 : 0 ≤ Kc * (‖z‖ * |g.coeff k| / 2 + C₃' / (2 * (κ * h)) * ∑' l, S l * S (k - l)) :=
      mul_nonneg hKc0 (add_nonneg (by positivity) (hSN0 k))
    linarith
  have hcD : ∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, Complex.cosh v ≠ 0 :=
    fun v hv => cosh_ne_zero_of_D hϱ1.le hκh.le hv
  have hHJ := HJ_of_modes (U := Dloc ϱ₁ ∪ Dout ϱ₂ κ h) isOpen_D hbS
    (fun k v hv => (hmodes k v hv).1) (fun k v hv => (hmodes k v hv).2) hTbS hWbS hcD hu hθ
  obtain ⟨hdu, -, -⟩ := fourier_mode_assembly isOpen_D hbS
    (fun k v hv => (hmodes k v hv).1) (fun k v hv => (hmodes k v hv).2) hTbS hWbS hu hθ
  refine ⟨hHJ, ?_⟩
  -- the estimates (3.9): `E^u = w/ψ₀²` with `|w| ≤ m ‖S‖ ≤ m · 2‖s₀‖`
  have hc := hcD u hu
  have hψ : psi0 u ≠ 0 := by
    rw [psi0]
    exact div_ne_zero two_ne_zero hc
  have hEu : Eu (fun u θ _ => 4 * Complex.tanh u + ∑' k, (fun k v => Gray (rayDir k)
      (I * k * rayDir k / h) (Amode z (g.coeff k)) v - Gray (rayDir k) (I * k * rayDir k / h)
        (fun v => (∑' l, W l v * W (k - l) v) / (2 * psi0 v ^ 2)) v) k u * cexp (k * θ * I))
      u θ z = (∑' k, W k u * cexp (k * θ * I)) / psi0 u ^ 2 := by
    have hd : HasDerivAt (fun u' => 4 * Complex.tanh u' + ∑' k,
        (Gray (rayDir k) (I * k * rayDir k / h) (Amode z (g.coeff k)) u'
          - Gray (rayDir k) (I * k * rayDir k / h)
            (fun v => (∑' l, W l v * W (k - l) v) / (2 * psi0 v ^ 2)) u') * cexp (k * θ * I))
        (psi0 u ^ 2 + ∑' k, W k u * cexp (k * θ * I)) u := (hasDerivAt_T0 hc).add hdu
    unfold Eu
    beta_reduce
    rw [hd.deriv, add_div, div_self (pow_ne_zero 2 hψ)]
    ring
  have hwb : ‖∑' k, W k u * cexp (k * θ * I)‖ ≤ mWeight u * nrmS σ S := by
    have hs := hW.summ.hasSum.mul_left (mWeight u)
    refine tsum_of_norm_bounded hs fun k => ?_
    rw [norm_mul]
    have h1 := hW.bound k u hu
    have h2 := norm_cexp_mode_le (k := k) hθ
    have h3 : Real.exp (|(k : ℝ)| * σ) = wtS σ k := by unfold wtS; rw [mul_comm]
    rw [h3] at h2
    calc ‖W k u‖ * ‖cexp (k * θ * I)‖ ≤ (mWeight u * S k) * wtS σ k :=
          mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (hm u) (hW.nonneg k))
      _ = mWeight u * (wtS σ k * S k) := by ring
  have hW₀ : ‖∑' k, W k u * cexp (k * θ * I)‖
      ≤ mWeight u * (2 * (CP₂ * h * ‖z‖ * Gs)) := by
    have h1 : nrmS σ S ≤ 2 * (CP₂ * h * ‖z‖ * Gs) := by rw [← hns₀]; exact hSn
    exact hwb.trans (mul_le_mul_of_nonneg_left h1 (hm u))
  obtain ⟨hloc, hout⟩ := hE1 κ h hκh.le _ u _ (by positivity) hW₀
  rw [hEu, ← hGs]
  exact ⟨hloc, hout⟩

end Separatrix.Dynamics
