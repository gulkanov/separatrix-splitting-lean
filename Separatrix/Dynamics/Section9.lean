module

public import Separatrix.Dynamics.AngleChange
public import Separatrix.Dynamics.Polydisc
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Corollary 8.3 and Lemma 9.2, item 1, in abstract form

* `stokes_double_limit`: **the Stokes constant as a double limit** (Lemma 8.2, items 2–3): if
  `limsup_{h→0} |X_h - χ_x| ≤ C/x` for all large `x`, then `χ_x` converges as `x → ∞` and `X_h`
  converges to the same limit (the paper: "`|χ_x - χ_x'| ≤ C/x + C/x'`, so the limit exists").
* `lemma_8_2_item4_assembly`: **Lemma 8.2, item 4**: the final estimate `|U_h - 𝒳_h| ≤ K h`
  from `Ξ(0, β₀) = 0`, the decomposition of `Ξ` and `∂_β Ξ` at `β₀` into the modes `±1` and a
  tail, `∂_θ ∂_u 𝒟(0,0) = (1 + H) 𝔟₀'(0) ∂_β Ξ(0, β₀)` (Lemma 8.1(1)),
  `∂²_θ 𝒟(0,0) = -h (1 + E) ∂_θ ∂_u 𝒟(0,0)` (Lemma 8.1(5)) and the bounds of the proof.
* `entire_of_forall_ball`: **Corollary 8.3** in abstract form: a function analytic in every
  disc `|z| < R₀` is entire (the paper: "since `R₀` is arbitrary").
* `lemma_9_1_step4_n1`, `lemma_9_1_step4_n3`: **the integrals of Step 4 of the proof of
  Lemma 9.1**: `h^{-2} e^{-2a/h} ∫_0^{y_*} e^{(2-n)v/h} dv` is at most `h^{-1} e^{-a/h} e^{-κ₀}`
  for `n = 1` and at most `h^{-1} e^{-2a/h}` for `n ≥ 3`, `y_* = a - κ₀ h`.
* `lemma_9_1_step1`: **Step 1 of the proof of Lemma 9.1**, the bound of `𝒫^b`: from
  `|f| ≤ C/(δ + |t|)²` on `[-t_*, 0]` and `|f| ≤ C e^{(3/4)(t + t_*)}` for `t ≤ -t_*`,
  `|∫_{-∞}^0 f| ≤ C/δ + (4/3) C`.
* `lemma_9_1_step2`: **Step 2 of the proof of Lemma 9.1**: estimate (9.6) of
  `S = -(1/2)(E^u - E^s) ∂_u(𝒫^u + 𝒫^s)` from estimate (8.4) with `N = 2` and the bounds
  `|∂_u 𝒫^b| ≤ C/δ²` of Step 1.
* `lemma_9_1_step4`: **Step 4 of the proof of Lemma 9.1** for `n ≥ 1` odd: from formula (7.8) at
  `y = y_*`, the bound of the boundary value, of the transport factor and of the integrand,
  estimate (9.7) of the mode `X_{(j,n)}(0)`.
* `lemma_9_1_step5`: **Step 5 of the proof of Lemma 9.1**: if the modes satisfy (9.7),
  `|X_n| ≤ (C/h) e^{-5ρ₂|n|/24} (e^{-|n|(a/h - κ₀)} + e^{-a/h})`, `X_0 = 0`, then for
  `|Im β| ≤ ρ₂/6` the series `Σ_n X_n e^{inβ}` is bounded by `C (e^{κ₀} + 1) c₁(ρ₂/24) L_h`.
* `lemma_9_2_item1_bound`: **the bound of Lemma 9.2, item 1**: if `θ ↦ R_p(0, θ; z)` is analytic
  in the strip `|Im θ| < r` and `|R_p| ≤ C₉ L_h` there (Lemma 9.1), then
  `|G_h(z)| = |∂²_θ R_p(0, 0; z)|/(2 L_h) ≤ 4 C₉/r²` (Cauchy's inequality in `θ` on the disc of
  radius `r/2`).
* `poly_tendsto_of_nodes`: **polynomials converging at `k + 1` points** (Lemma 9.2(3)): polynomials
  of degree at most `k` that converge at `k + 1` distinct points converge coefficientwise, and
  their limit at every point is a polynomial of degree at most `k`.
* `tendstoUniformlyOn_of_taylor`: **the limit is determined by the Taylor coefficients**
  (Lemma 9.2(3), the end of the proof): a uniformly bounded family of analytic functions in the
  disc `|z| < R` whose Taylor coefficients at zero converge converges uniformly on every closed
  disc `|z| ≤ r < R` (the paper: "the family is normal, all its subsequential limits have the
  same Taylor coefficients").
* `cor_9_4`: **Corollary 9.4** in abstract form: if `[z^1] χ[z(M + tp)] = 4π (M̂₁ + t p̂₁)` for all
  real `t` (the normalization), then the coefficient of `t` is `4π p̂₁`.
* `cor_8_3_of_limits`: **Corollary 8.3 from Lemma 8.2(3)**: if for every `R₀` uniformly bounded
  analytic functions in the disc `|z| < R₀` converge at every point to `χ`, then `χ` is entire.
* `prop_8_6_harmonic_one`, `prop_8_6_harmonic_one_tendsto`: **the harmonics `ℓ = ±1` in the proof
  of Proposition 8.6**: `K̂(1/h)/(2 L_h) = 2π/(1 - e^{-π/h}) → 2π`, where
  `K̂(s) = 2πs/sinh(πs/2)` and `L_h = h^{-1} e^{-a/h}`, `a = π/2`; `prop_8_6_harmonic_high`: the
  harmonics `ℓ ≥ 2` give `ℓ² K̂(ℓ/h)/(2 L_h) → 0`; `prop_8_6_assembly`: for an even `g` with
  harmonics `|ℓ| ≤ N` the normalized sum `Σ_ℓ ℓ² ĝ_ℓ K̂(ℓ/h)/(2 L_h)` tends to `4π ĝ₁`;
  `prop_8_6_fourier`: the first step of the computation,
  `∫ g(θ + t/h) 2 cosh^{-2} t dt = Σ_ℓ ĝ_ℓ e^{iℓθ} ∫ e^{iℓt/h} 2 cosh^{-2} t dt` for a trigonometric
  polynomial `g` (with `integrable_two_div_cosh_sq`).
* `vitali_ball`: **Vitali's theorem for a disc** (Lemma 8.2, items 1 and 3; Lemma 9.2(3)):
  uniformly bounded analytic functions converging at every point of the disc `|z| < R` converge
  uniformly on every closed disc `|z| ≤ r < R`, and the limit is analytic (the Taylor
  coefficients converge by the Cauchy formula and dominated convergence).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric

/-- **Corollary 8.3** in abstract form: a function analytic in every disc `|z| < R` is entire. -/
theorem entire_of_forall_ball {f : ℂ → ℂ} (h : ∀ R : ℝ, 0 < R → DifferentiableOn ℂ f (ball 0 R)) :
    Differentiable ℂ f := fun z => by
  have hR : 0 < ‖z‖ + 1 := by positivity
  have hz : z ∈ ball (0 : ℂ) (‖z‖ + 1) := by
    rw [mem_ball_zero_iff]
    linarith
  exact (h _ hR z hz).differentiableAt (isOpen_ball.mem_nhds hz)

/-- **The bound of Lemma 9.2, item 1**: `|∂²_θ R(0)|/(2L) ≤ 4C/r²` if `R` is analytic in the strip
`|Im θ| < r` with `|R| ≤ C L` there. -/
theorem lemma_9_2_item1_bound {R : ℂ → ℂ} {r C L : ℝ} (hr : 0 < r) (hL : 0 < L)
    (hR : DifferentiableOn ℂ R {w : ℂ | |w.im| < r})
    (hb : ∀ w : ℂ, |w.im| < r → ‖R w‖ ≤ C * L) :
    ‖-iteratedDeriv 2 R 0 / (2 * L)‖ ≤ 4 * C / r ^ 2 := by
  have hr2 : 0 < r / 2 := by positivity
  have hsub : closedBall (0 : ℂ) (r / 2) ⊆ {w : ℂ | |w.im| < r} := fun w hw => by
    have h1 := Complex.abs_im_le_norm w
    have h2 : ‖w‖ ≤ r / 2 := by simpa using hw
    change |w.im| < r
    linarith
  have hdc : DiffContOnCl ℂ R (ball 0 (r / 2)) := hR.diffContOnCl_ball hsub
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hr2 hdc
    (fun w hw => hb w (hsub (sphere_subset_closedBall hw)))
  rw [norm_div, norm_neg, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg hL.le, div_le_iff₀ (by positivity)]
  calc ‖iteratedDeriv 2 R 0‖ ≤ (Nat.factorial 2 : ℕ) * (C * L) / (r / 2) ^ 2 := hc
    _ = 4 * C / r ^ 2 * (2 * L) := by
        norm_num [Nat.factorial]
        field_simp
        ring

/-- **Polynomials converging at `k + 1` points** (Lemma 9.2(3)): if polynomials `P_i` of degree at
most `k` converge at `k + 1` distinct points `t_j`, then they converge coefficientwise to the
interpolation polynomial `Q` of the limits, and `P_i(s) → Q(s)` at every point `s`. -/
theorem poly_tendsto_of_nodes {ι : Type*} {l : Filter ι} {k : ℕ} {P : ι → Polynomial ℂ}
    (hdeg : ∀ i, (P i).natDegree ≤ k) {t : Fin (k + 1) → ℂ} (ht : Function.Injective t)
    {y : Fin (k + 1) → ℂ} (hconv : ∀ j, Tendsto (fun i => (P i).eval (t j)) l (𝓝 (y j))) :
    ∃ Q : Polynomial ℂ, Q.natDegree ≤ k ∧ (∀ j, Q.eval (t j) = y j) ∧
      (∀ n, Tendsto (fun i => (P i).coeff n) l (𝓝 (Q.coeff n))) ∧
      ∀ s, Tendsto (fun i => (P i).eval s) l (𝓝 (Q.eval s)) := by
  classical
  have hinj : Set.InjOn t (Finset.univ : Finset (Fin (k + 1))) := ht.injOn
  have hlt : ∀ f : Polynomial ℂ, f.natDegree ≤ k →
      f.degree < ((Finset.univ : Finset (Fin (k + 1))).card : WithBot ℕ) := by
    intro f hf
    rw [Finset.card_univ, Fintype.card_fin, Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  set Q := Lagrange.interpolate Finset.univ t y with hQ
  have hcoeff : ∀ (r : Fin (k + 1) → ℂ) (n : ℕ), (Lagrange.interpolate Finset.univ t r).coeff n =
      ∑ j, r j * (Lagrange.basis Finset.univ t j).coeff n := by
    intro r n
    rw [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff]
    simp [Polynomial.coeff_C_mul]
  have hPeq : ∀ i, P i = Lagrange.interpolate Finset.univ t (fun j => (P i).eval (t j)) :=
    fun i => Lagrange.eq_interpolate hinj (hlt _ (hdeg i))
  have hcoef : ∀ n, Tendsto (fun i => (P i).coeff n) l (𝓝 (Q.coeff n)) := by
    intro n
    have : (fun i => (P i).coeff n) =
        fun i => ∑ j, (P i).eval (t j) * (Lagrange.basis Finset.univ t j).coeff n := by
      funext i
      conv_lhs => rw [hPeq i]
      exact hcoeff _ n
    rw [this, hQ, hcoeff]
    exact tendsto_finsetSum _ fun j _ => (hconv j).mul_const _
  have hQdeg : Q.natDegree ≤ k := by
    have h := Lagrange.degree_interpolate_lt y hinj
    rw [Finset.card_univ, Fintype.card_fin, Polynomial.degree_lt_iff_coeff_zero] at h
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    exact h m (by omega)
  refine ⟨Q, hQdeg, fun j => Lagrange.eval_interpolate_at_node y hinj (Finset.mem_univ j),
    hcoef, ?_⟩
  intro s
  have hev : ∀ f : Polynomial ℂ, f.natDegree ≤ k →
      f.eval s = ∑ m ∈ Finset.range (k + 1), f.coeff m * s ^ m :=
    fun f hf => Polynomial.eval_eq_sum_range' (by omega) s
  rw [hev Q hQdeg]
  have : (fun i => (P i).eval s) =
      fun i => ∑ m ∈ Finset.range (k + 1), (P i).coeff m * s ^ m := by
    funext i
    exact hev _ (hdeg i)
  rw [this]
  exact tendsto_finsetSum _ fun m _ => (hcoef m).mul_const _

/-- **The limit is determined by the Taylor coefficients** (Lemma 9.2(3)): if analytic functions
`F_i` with `|F_i| ≤ C` in the disc `|z| < R` have converging Taylor coefficients at zero,
`F_i^{(n)}(0)/n! → c_n`, then `F_i → Σ c_n z^n` uniformly on every closed disc `|z| ≤ r < R`. -/
theorem tendstoUniformlyOn_of_taylor {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → ℂ → ℂ}
    {R C r : ℝ} (hr : 0 < r) (hrR : r < R) (hF : ∀ i, DifferentiableOn ℂ (F i) (ball 0 R))
    (hC : ∀ i, ∀ z ∈ ball (0 : ℂ) R, ‖F i z‖ ≤ C) {c : ℕ → ℂ}
    (hc : ∀ n, Tendsto (fun i => iteratedDeriv n (F i) 0 / n.factorial) l (𝓝 (c n))) :
    TendstoUniformlyOn F (fun z => ∑' n, c n * z ^ n) l (closedBall 0 r) := by
  set r' := (r + R) / 2 with hr'
  have hr'0 : 0 < r' := by rw [hr']; linarith
  have hrr' : r < r' := by rw [hr']; linarith
  have hr'R : r' < R := by rw [hr']; linarith
  set q := r / r' with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by rw [hq, div_lt_one hr'0]; exact hrr'
  clear_value q r'
  set a : ι → ℕ → ℂ := fun i n => iteratedDeriv n (F i) 0 / n.factorial with ha
  -- Cauchy's inequality on the circle of radius `r'`
  have hsub : closedBall (0 : ℂ) r' ⊆ ball 0 R := closedBall_subset_ball hr'R
  have hab : ∀ i n, ‖a i n‖ ≤ C / r' ^ n := by
    intro i n
    have hdc : DiffContOnCl ℂ (F i) (ball 0 r') := (hF i).diffContOnCl_ball hsub
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr'0 hdc
      (fun w hw => hC i w (hsub (sphere_subset_closedBall hw)))
    have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    simp only [ha, norm_div, Complex.norm_natCast]
    rw [div_le_iff₀ hf]
    calc ‖iteratedDeriv n (F i) 0‖ ≤ n.factorial * C / r' ^ n := h
      _ = C / r' ^ n * n.factorial := by ring
  have hcb : ∀ n, ‖c n‖ ≤ C / r' ^ n := fun n =>
    le_of_tendsto (hc n).norm (Eventually.of_forall fun i => hab i n)
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hcb 0)
  -- the geometric majorant on `|z| ≤ r`
  have hgeom : ∀ n (w : ℂ), ‖w‖ ≤ C / r' ^ n → ∀ z ∈ closedBall (0 : ℂ) r,
      ‖w * z ^ n‖ ≤ C * q ^ n := by
    intro n w hw z hz
    have hz' : ‖z‖ ≤ r := by simpa using hz
    rw [norm_mul, norm_pow]
    calc ‖w‖ * ‖z‖ ^ n ≤ C / r' ^ n * r ^ n := by
          gcongr
      _ = C * q ^ n := by rw [hq, div_pow]; field_simp
  have hsumq : Summable fun n : ℕ => 2 * C * q ^ n :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  -- the Taylor expansion of `F_i`
  have htay : ∀ i, ∀ z ∈ closedBall (0 : ℂ) r, HasSum (fun n => a i n * z ^ n) (F i z) := by
    intro i z hz
    have hzR : z ∈ ball (0 : ℂ) R := closedBall_subset_ball hrR hz
    have h := Complex.hasSum_taylorSeries_on_ball (hF i) hzR
    convert h using 1
    funext n
    simp only [ha, sub_zero, smul_eq_mul]
    field_simp
  -- the uniform bound of the difference
  set S : ι → ℝ := fun i => ∑' n, ‖a i n - c n‖ * r ^ n with hS
  have hdiffb : ∀ i n, ‖a i n - c n‖ * r ^ n ≤ 2 * C * q ^ n := by
    intro i n
    have h1 : ‖a i n - c n‖ ≤ 2 * (C / r' ^ n) := by
      calc ‖a i n - c n‖ ≤ ‖a i n‖ + ‖c n‖ := norm_sub_le _ _
        _ ≤ 2 * (C / r' ^ n) := by linarith [hab i n, hcb n]
    calc ‖a i n - c n‖ * r ^ n ≤ 2 * (C / r' ^ n) * r ^ n := by gcongr
      _ = 2 * C * q ^ n := by rw [hq, div_pow]; field_simp
  have hsumd : ∀ i, Summable fun n => ‖a i n - c n‖ * r ^ n := fun i =>
    hsumq.of_nonneg_of_le (fun n => by positivity) (hdiffb i)
  have hbound : ∀ i, ∀ z ∈ closedBall (0 : ℂ) r,
      ‖(∑' n, c n * z ^ n) - F i z‖ ≤ S i := by
    intro i z hz
    have hz' : ‖z‖ ≤ r := by simpa using hz
    have hcs : Summable fun n => c n * z ^ n :=
      Summable.of_norm_bounded (g := fun n : ℕ => C * q ^ n)
        ((summable_geometric_of_lt_one hq0 hq1).mul_left _) (fun n => hgeom n _ (hcb n) z hz)
    have hd : HasSum (fun n => (a i n - c n) * z ^ n) (F i z - ∑' n, c n * z ^ n) := by
      have := (htay i z hz).sub hcs.hasSum
      convert this using 1
      funext n
      ring
    rw [norm_sub_rev, ← hd.tsum_eq]
    refine (norm_tsum_le_tsum_norm hd.summable.norm).trans ?_
    refine Summable.tsum_le_tsum (fun n => ?_) hd.summable.norm (hsumd i)
    rw [norm_mul, norm_pow]
    gcongr
  have hS0 : Tendsto S l (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (𝓕 := l)
      (f := fun i n => ‖a i n - c n‖ * r ^ n)
      (g := fun _ => (0 : ℝ)) (bound := fun n => 2 * C * q ^ n) hsumq ?_ ?_
    · simpa [hS] using h
    · intro n
      have h1 : Tendsto (fun i => a i n - c n) l (𝓝 0) := by
        have := (hc n).sub_const (c n)
        simpa using this
      have h2 := (h1.norm).mul_const (r ^ n)
      simpa using h2
    · refine Eventually.of_forall fun i n => ?_
      rw [Real.norm_of_nonneg (by positivity)]
      exact hdiffb i n
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(tendsto_order.1 hS0).2 ε hε] with i hi z hz
  rw [dist_eq_norm]
  exact (hbound i z hz).trans_lt hi

/-- **The Stokes constant as a double limit** (Lemma 8.2, items 2–3): if
`limsup_{h→0} |X_h - χ_x| ≤ C/x` for every `x ≥ x₀`, then `χ_x` converges as `x → ∞` and `X_h`
converges to the same limit. -/
theorem stokes_double_limit {ι : Type*} {l : Filter ι} [l.NeBot] {X : ι → ℂ} {χ : ℝ → ℂ}
    {C x₀ : ℝ} (hx₀ : 0 < x₀)
    (happrox : ∀ x, x₀ ≤ x → ∀ ε > 0, ∀ᶠ i in l, ‖X i - χ x‖ ≤ C / x + ε) :
    ∃ χlim : ℂ, Tendsto χ atTop (𝓝 χlim) ∧ Tendsto X l (𝓝 χlim) := by
  -- `|χ_x - χ_x'| ≤ C/x + C/x'`
  have hpair : ∀ x x', x₀ ≤ x → x₀ ≤ x' → ‖χ x - χ x'‖ ≤ C / x + C / x' := by
    intro x x' hx hx'
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨i, hi, hi'⟩ := ((happrox x hx (ε / 2) (by positivity)).and
      (happrox x' hx' (ε / 2) (by positivity))).exists
    calc ‖χ x - χ x'‖ = ‖(X i - χ x') - (X i - χ x)‖ := by congr 1; ring
      _ ≤ ‖X i - χ x'‖ + ‖X i - χ x‖ := norm_sub_le _ _
      _ ≤ C / x + C / x' + ε := by linarith
  -- `C/x ≤ |C|/N` for `x ≥ N > 0`
  have hdivle : ∀ N x : ℝ, 0 < N → N ≤ x → C / x ≤ |C| / N := by
    intro N x hN hx
    have hx0 : 0 < x := hN.trans_le hx
    calc C / x ≤ |C| / x := by gcongr; exact le_abs_self C
      _ ≤ |C| / N := by gcongr
  have hcauchy : CauchySeq χ := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    set N := max x₀ (2 * |C| / ε + 1) with hN
    have hN0 : 0 < N := lt_of_lt_of_le hx₀ (le_max_left _ _)
    have hN1 : 2 * |C| / ε < N := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    rw [div_lt_iff₀ hε] at hN1
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have h1 := hpair m n ((le_max_left _ _).trans hm) ((le_max_left _ _).trans hn)
    have h2 := hdivle N m hN0 hm
    have h3 := hdivle N n hN0 hn
    have h4 : 2 * |C| / N < ε := by
      rw [div_lt_iff₀ hN0]
      linarith
    have h5 : |C| / N + |C| / N = 2 * |C| / N := by ring
    linarith
  obtain ⟨χlim, hχ⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨χlim, hχ, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  have hdecay : Tendsto (fun x : ℝ => |C| / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨x, hx1, hx2, hx3⟩ := ((eventually_ge_atTop x₀).and
    ((hdecay.eventually (gt_mem_nhds hε3)).and
      ((Metric.tendsto_nhds.mp hχ) (ε / 3) hε3))).exists
  filter_upwards [happrox x hx1 (ε / 3) hε3] with i hi
  rw [dist_eq_norm] at hx3 ⊢
  have h6 := hdivle x x (hx₀.trans_le hx1) le_rfl
  calc ‖X i - χlim‖ ≤ ‖X i - χ x‖ + ‖χ x - χlim‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε := by linarith

/-- **Vitali's theorem for a disc** (Lemma 8.2, items 1 and 3; Lemma 9.2(3)): if analytic
functions `F_i` with `|F_i| ≤ C` in the disc `|z| < R` converge to `f` at every point of the disc,
then they converge to `f` uniformly on every closed disc `|z| ≤ r < R`, and `f` is analytic in
the disc. -/
theorem vitali_ball {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {R C : ℝ} (hF : ∀ i, DifferentiableOn ℂ (F i) (ball 0 R))
    (hC : ∀ i, ∀ z ∈ ball (0 : ℂ) R, ‖F i z‖ ≤ C)
    (hlim : ∀ z ∈ ball (0 : ℂ) R, Tendsto (fun i => F i z) l (𝓝 (f z))) :
    (∀ r, 0 < r → r < R → TendstoUniformlyOn F f l (closedBall 0 r)) ∧
      DifferentiableOn ℂ f (ball 0 R) := by
  have hunif : ∀ r, 0 < r → r < R → TendstoUniformlyOn F f l (closedBall 0 r) := by
    intro r hr hrR
    set r' := (r + R) / 2 with hr'
    have hr'0 : 0 < r' := by rw [hr']; linarith
    have hr'R : r' < R := by rw [hr']; linarith
    clear_value r'
    have hsub : closedBall (0 : ℂ) r' ⊆ ball 0 R := closedBall_subset_ball hr'R
    have hmem : ∀ θ : ℝ, circleMap 0 r' θ ∈ ball (0 : ℂ) R := fun θ =>
      hsub (sphere_subset_closedBall (circleMap_mem_sphere 0 hr'0.le θ))
    -- the Cauchy formula for the Taylor coefficients
    have hcauchy : ∀ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 R) → ∀ n : ℕ,
        iteratedDeriv n G 0 / n.factorial =
          (2 * (Real.pi : ℂ) * I)⁻¹ * ∮ z in C(0, r'), (1 / (z - 0) ^ (n + 1)) • G z := by
      intro G hG n
      have hc : ContinuousOn G (closedBall 0 r') := hG.continuousOn.mono hsub
      have hd : ∀ z ∈ ball (0 : ℂ) r' \ ∅, DifferentiableAt ℂ G z := fun z hz =>
        hG.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hr'R.le hz.1))
      have h := circleIntegral_one_div_sub_center_pow_smul_of_differentiable_on_off_countable
        hr'0 n Set.countable_empty hc hd
      rw [h, smul_eq_mul]
      have h2 : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
      have h3 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      field_simp
    have hcoef : ∀ n, Tendsto (fun i => iteratedDeriv n (F i) 0 / n.factorial) l
        (𝓝 ((2 * (Real.pi : ℂ) * I)⁻¹ * ∮ z in C(0, r'), (1 / (z - 0) ^ (n + 1)) • f z)) := by
      intro n
      have heq : (fun i => iteratedDeriv n (F i) 0 / n.factorial) = fun i =>
          (2 * (Real.pi : ℂ) * I)⁻¹ * ∮ z in C(0, r'), (1 / (z - 0) ^ (n + 1)) • F i z :=
        funext fun i => hcauchy _ (hF i) n
      rw [heq]
      refine Tendsto.const_mul _ ?_
      simp only [circleIntegral]
      have hder : deriv (circleMap 0 r') = fun θ => circleMap 0 r' θ * I :=
        funext (deriv_circleMap 0 r')
      rw [hder]
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ => r' * (1 / r' ^ (n + 1)) * C) ?_ ?_ intervalIntegrable_const ?_
      · refine Eventually.of_forall fun i => ?_
        have h1 : Continuous fun θ : ℝ => circleMap 0 r' θ * I :=
          (continuous_circleMap 0 r').mul continuous_const
        have h2 : Continuous fun θ : ℝ => 1 / (circleMap 0 r' θ - 0) ^ (n + 1) :=
          continuous_const.div (((continuous_circleMap 0 r').sub continuous_const).pow _)
            (fun θ => pow_ne_zero _ (sub_ne_zero.mpr (circleMap_ne_center hr'0.ne')))
        have h3 : Continuous fun θ : ℝ => F i (circleMap 0 r' θ) :=
          (hF i).continuousOn.comp_continuous (continuous_circleMap 0 r') hmem
        exact (h1.smul (h2.smul h3)).aestronglyMeasurable
      · refine Eventually.of_forall fun i => Eventually.of_forall fun θ _ => ?_
        rw [norm_smul, norm_smul, norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one,
          abs_of_pos hr'0, sub_zero, norm_div, norm_one, norm_pow, norm_circleMap_zero,
          abs_of_pos hr'0, ← mul_assoc]
        gcongr
        exact hC i _ (hmem θ)
      · refine Eventually.of_forall fun θ _ => ?_
        exact ((hlim _ (hmem θ)).const_smul _).const_smul _
    have hT := tendstoUniformlyOn_of_taylor hr hrR hF hC hcoef
    refine hT.congr_right fun z hz => ?_
    exact tendsto_nhds_unique (hT.tendsto_at hz) (hlim z (closedBall_subset_ball hrR hz))
  refine ⟨hunif, ?_⟩
  have hloc : TendstoLocallyUniformlyOn F f l (ball 0 R) := by
    refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun x hx => ?_
    have hx' : ‖x‖ < R := mem_ball_zero_iff.mp hx
    have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
    refine ⟨closedBall 0 ((‖x‖ + R) / 2), ?_, hunif _ (by linarith) (by linarith)⟩
    apply mem_nhdsWithin_of_mem_nhds
    refine Filter.mem_of_superset (isOpen_ball.mem_nhds ?_) ball_subset_closedBall
    rw [mem_ball_zero_iff]
    linarith
  exact hloc.differentiableOn (Eventually.of_forall hF) isOpen_ball

/-- **Corollary 9.4** in abstract form: if a polynomial `Q` in `t` satisfies
`Q(t) = 4π (m + t p)` for all real `t` (the normalization `[z^1] χ[zg] = 4π ĝ₁` applied to
`g = M + tp`), then `[t^1] Q = 4π p`. -/
theorem cor_9_4 {Q : Polynomial ℂ} {m p : ℂ}
    (hQ : ∀ t : ℝ, Q.eval (t : ℂ) = 4 * Real.pi * (m + t * p)) :
    Q.coeff 1 = 4 * Real.pi * p := by
  have hQR :
      Q = Polynomial.C (4 * Real.pi * m) + Polynomial.C (4 * Real.pi * p) * Polynomial.X := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective Complex.ofReal_injective)
    rintro _ ⟨t, rfl⟩
    simp only [Set.mem_ofPred_eq, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, hQ]
    ring
  rw [hQR]
  simp [Polynomial.coeff_C]

/-- `|(1 + x)(1 + y) - 1| ≤ (1 + |x|)(1 + |y|) - 1`. -/
theorem norm_one_add_mul_sub_one (x y : ℂ) :
    ‖(1 + x) * (1 + y) - 1‖ ≤ (1 + ‖x‖) * (1 + ‖y‖) - 1 := by
  have h : (1 + x) * (1 + y) - 1 = x + (1 + x) * y := by ring
  rw [h]
  have h1 : ‖1 + x‖ ≤ 1 + ‖x‖ := (norm_add_le _ _).trans (le_of_eq (by rw [norm_one]))
  calc ‖x + (1 + x) * y‖ ≤ ‖x‖ + ‖1 + x‖ * ‖y‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul]
    _ ≤ ‖x‖ + (1 + ‖x‖) * ‖y‖ := by gcongr
    _ = (1 + ‖x‖) * (1 + ‖y‖) - 1 := by ring

/-- **Lemma 8.2, item 4** (the final estimate): let `Ξ(0, β₀) = 0` with
`Ξ(0, β) = Ξ₁ e^{iβ} + Ξ₋₁ e^{-iβ} + T₀` and `∂_β Ξ(0, β₀) = iΞ₁ e^{iβ₀} - iΞ₋₁ e^{-iβ₀} + T₁`,
`|T₀|, |T₁| ≤ C h^{-2} e^{-2a/h}`, `|Ξ₁| ≤ C h^{-2} e^{-a/h}`, `|β₀|, |H|, |𝔟' - 1|, |E| ≤ C h`,
`∂_θ ∂_u 𝒟 = (1 + H) 𝔟' ∂_β Ξ` and `∂²_θ 𝒟 = -h (1 + E) ∂_θ ∂_u 𝒟`. Then
`U_h = -∂²_θ 𝒟/(2 L_h)`, `L_h = h^{-1} e^{-a/h}`, and `𝒳_h = i h² e^{a/h} Ξ₁` satisfy
`|U_h - 𝒳_h| ≤ K h`. -/
theorem lemma_8_2_item4_assembly {Ξ₁ Ξm T₀ T₁ β₀ H₀ b' E₀ dΞ dθu dθθ : ℂ} {h a C : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (ha : 0 < a) (hC : 0 ≤ C)
    (hβ : ‖β₀‖ ≤ C * h) (hH : ‖H₀‖ ≤ C * h) (hb : ‖b' - 1‖ ≤ C * h) (hE : ‖E₀‖ ≤ C * h)
    (hT₀ : ‖T₀‖ ≤ C / h ^ 2 * Real.exp (-(2 * a / h)))
    (hT₁ : ‖T₁‖ ≤ C / h ^ 2 * Real.exp (-(2 * a / h)))
    (hΞ₁ : ‖Ξ₁‖ ≤ C / h ^ 2 * Real.exp (-(a / h)))
    (hzero : Ξ₁ * cexp (I * β₀) + Ξm * cexp (-(I * β₀)) + T₀ = 0)
    (hdΞ : dΞ = I * Ξ₁ * cexp (I * β₀) - I * Ξm * cexp (-(I * β₀)) + T₁)
    (hθu : dθu = (1 + H₀) * b' * dΞ) (hθθ : dθθ = -h * (1 + E₀) * dθu) :
    ‖-dθθ / (2 * ((h : ℂ)⁻¹ * (Real.exp (-(a / h)) : ℂ)))
        - I * (h : ℂ) ^ 2 * (Real.exp (a / h) : ℂ) * Ξ₁‖
      ≤ (C * ((1 + C) ^ 3 * C * Real.exp C + C * (3 + 3 * C + C ^ 2))
          + (1 + C) ^ 3 * C / a) * h := by
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  set q := Real.exp (a / h) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq0' : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hqneg : Real.exp (-(a / h)) = q⁻¹ := by rw [Real.exp_neg]
  have hq2 : Real.exp (-(2 * a / h)) = q⁻¹ * q⁻¹ := by
    rw [show -(2 * a / h) = -(a / h) + -(a / h) by ring, Real.exp_add, hqneg]
  have hCh0 : 0 ≤ C * h := mul_nonneg hC hh.le
  have hCh : C * h ≤ C := mul_le_of_le_one_right hC hh1
  have hC3 : (0 : ℝ) ≤ (1 + C) ^ 3 := pow_nonneg (by linarith) 3
  -- the derivative of `Ξ` at `β₀`
  have hdΞ' : dΞ = 2 * I * Ξ₁ * cexp (I * β₀) + I * T₀ + T₁ := by
    rw [hdΞ]
    linear_combination (-I) * hzero
  -- `U_h = P (𝒳_h e^{iβ₀} + R)`
  have hU : -dθθ / (2 * ((h : ℂ)⁻¹ * (Real.exp (-(a / h)) : ℂ)))
      = (1 + E₀) * (1 + H₀) * b' * (I * (h : ℂ) ^ 2 * (q : ℂ) * Ξ₁ * cexp (I * β₀)
        + (h : ℂ) ^ 2 * (q : ℂ) * (I * T₀ + T₁) / 2) := by
    rw [hθθ, hθu, hdΞ', hqneg]
    push_cast
    field_simp
    ring
  rw [hU]
  set e := cexp (I * β₀) with he
  set P := (1 + E₀) * (1 + H₀) * b' with hPdef
  set X := I * (h : ℂ) ^ 2 * (q : ℂ) * Ξ₁ with hXdef
  set R := (h : ℂ) ^ 2 * (q : ℂ) * (I * T₀ + T₁) / 2 with hRdef
  -- the bounds
  have hXb : ‖X‖ ≤ C := by
    rw [hXdef, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, norm_pow,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hh.le,
      Real.norm_of_nonneg hq0.le]
    rw [hqneg] at hΞ₁
    calc h ^ 2 * q * ‖Ξ₁‖ ≤ h ^ 2 * q * (C / h ^ 2 * q⁻¹) := by gcongr
      _ = C := by field_simp
  have hRb : ‖R‖ ≤ C * h / a := by
    have h1 : ‖R‖ ≤ h ^ 2 * q * (‖T₀‖ + ‖T₁‖) / 2 := by
      rw [hRdef, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hh.le, Real.norm_of_nonneg hq0.le, Complex.norm_ofNat]
      gcongr
      calc ‖I * T₀ + T₁‖ ≤ ‖I * T₀‖ + ‖T₁‖ := norm_add_le _ _
        _ = ‖T₀‖ + ‖T₁‖ := by rw [norm_mul, Complex.norm_I, one_mul]
    have h2 : h ^ 2 * q * (‖T₀‖ + ‖T₁‖) / 2 ≤ C * q⁻¹ := by
      rw [hq2] at hT₀ hT₁
      calc h ^ 2 * q * (‖T₀‖ + ‖T₁‖) / 2
          ≤ h ^ 2 * q * (C / h ^ 2 * (q⁻¹ * q⁻¹) + C / h ^ 2 * (q⁻¹ * q⁻¹)) / 2 := by gcongr
        _ = C * q⁻¹ := by field_simp; ring
    have h3 : q⁻¹ ≤ h / a := by
      have h4 : a / h ≤ q := by linarith [Real.add_one_le_exp (a / h)]
      have h5 : 0 < a / h := by positivity
      calc q⁻¹ ≤ (a / h)⁻¹ := inv_anti₀ h5 h4
        _ = h / a := inv_div a h
    calc ‖R‖ ≤ C * q⁻¹ := h1.trans h2
      _ ≤ C * (h / a) := mul_le_mul_of_nonneg_left h3 hC
      _ = C * h / a := by ring
  have hP1 : ‖P - 1‖ ≤ C * (3 + 3 * C + C ^ 2) * h := by
    have h1 : ‖(1 + E₀) * (1 + H₀) - 1‖ ≤ (1 + ‖E₀‖) * (1 + ‖H₀‖) - 1 :=
      norm_one_add_mul_sub_one _ _
    have h2 : ‖P - 1‖ ≤ (1 + ‖(1 + E₀) * (1 + H₀) - 1‖) * (1 + ‖b' - 1‖) - 1 := by
      have h3 := norm_one_add_mul_sub_one ((1 + E₀) * (1 + H₀) - 1) (b' - 1)
      have h4 : P - 1 = (1 + ((1 + E₀) * (1 + H₀) - 1)) * (1 + (b' - 1)) - 1 := by
        rw [hPdef]; ring
      rw [h4]
      exact h3
    have hE1 : 1 + ‖E₀‖ ≤ 1 + C * h := by linarith
    have hH1 : 1 + ‖H₀‖ ≤ 1 + C * h := by linarith
    have hb1 : 1 + ‖b' - 1‖ ≤ 1 + C * h := by linarith
    have hprod : (1 + ‖E₀‖) * (1 + ‖H₀‖) * (1 + ‖b' - 1‖)
        ≤ (1 + C * h) * (1 + C * h) * (1 + C * h) :=
      mul_le_mul (mul_le_mul hE1 hH1 (by positivity) (by linarith)) hb1 (by positivity)
        (mul_self_nonneg (1 + C * h))
    have h5 : (1 + ‖(1 + E₀) * (1 + H₀) - 1‖) * (1 + ‖b' - 1‖)
        ≤ (1 + ‖E₀‖) * (1 + ‖H₀‖) * (1 + ‖b' - 1‖) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith
    have h6 : 3 + 3 * (C * h) + (C * h) ^ 2 ≤ 3 + 3 * C + C ^ 2 := by nlinarith
    calc ‖P - 1‖ ≤ (1 + C * h) * (1 + C * h) * (1 + C * h) - 1 := by linarith
      _ = C * h * (3 + 3 * (C * h) + (C * h) ^ 2) := by ring
      _ ≤ C * h * (3 + 3 * C + C ^ 2) := mul_le_mul_of_nonneg_left h6 hCh0
      _ = C * (3 + 3 * C + C ^ 2) * h := by ring
  have hPn : ‖P‖ ≤ (1 + C) ^ 3 := by
    have h1 : ‖P‖ ≤ ‖P - 1‖ + 1 := by
      calc ‖P‖ = ‖(P - 1) + 1‖ := by congr 1; ring
        _ ≤ ‖P - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ = ‖P - 1‖ + 1 := by rw [norm_one]
    have h2 : C * (3 + 3 * C + C ^ 2) * h ≤ C * (3 + 3 * C + C ^ 2) :=
      mul_le_of_le_one_right (by positivity) hh1
    have h3 : (1 + C) ^ 3 = 1 + C * (3 + 3 * C + C ^ 2) := by ring
    linarith
  have he1 : ‖e - 1‖ ≤ C * h * Real.exp C := by
    have h1 : ‖cexp (I * β₀) - 1‖ ≤ ‖I * β₀‖ * Real.exp ‖I * β₀‖ := by
      simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp (I * β₀) 1
    rw [norm_mul, Complex.norm_I, one_mul] at h1
    have h2 : ‖β₀‖ ≤ C := hβ.trans hCh
    calc ‖e - 1‖ ≤ ‖β₀‖ * Real.exp ‖β₀‖ := h1
      _ ≤ C * h * Real.exp C := by gcongr
  -- the conclusion
  have hdecomp : P * (X * e + R) - X = X * (P * (e - 1) + (P - 1)) + P * R := by ring
  rw [hdecomp]
  have i1 : ‖P‖ * ‖e - 1‖ + ‖P - 1‖
      ≤ (1 + C) ^ 3 * (C * h * Real.exp C) + C * (3 + 3 * C + C ^ 2) * h :=
    add_le_add (mul_le_mul hPn he1 (norm_nonneg _) hC3) hP1
  calc ‖X * (P * (e - 1) + (P - 1)) + P * R‖
      ≤ ‖X‖ * (‖P‖ * ‖e - 1‖ + ‖P - 1‖) + ‖P‖ * ‖R‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul X, norm_mul P R]
        gcongr
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul]
    _ ≤ C * ((1 + C) ^ 3 * (C * h * Real.exp C) + C * (3 + 3 * C + C ^ 2) * h)
          + (1 + C) ^ 3 * (C * h / a) :=
        add_le_add (mul_le_mul hXb i1 (by positivity) hC)
          (mul_le_mul hPn hRb (norm_nonneg _) hC3)
    _ = (C * ((1 + C) ^ 3 * C * Real.exp C + C * (3 + 3 * C + C ^ 2))
          + (1 + C) ^ 3 * C / a) * h := by
        field_simp

/-- **Step 5 of the proof of Lemma 9.1**: if `X_0 = 0` and
`|X_n| ≤ (C/h) e^{-5ρ₂|n|/24} (e^{-|n|(a/h - κ₀)} + e^{-a/h})` (estimate (9.7)) with `κ₀ ≤ a/h`,
then for `|Im β| ≤ r ≤ ρ₂/6`
`|Σ_n X_n e^{inβ}| ≤ C (e^{κ₀} + 1) c₁(ρ₂/24) h^{-1} e^{-a/h}`. -/
theorem lemma_9_1_step5 {X : ℤ → ℂ} {h a κ₀ ρ₂ C r : ℝ} {β : ℂ} (hh : 0 < h) (hρ : 0 < ρ₂)
    (hC : 0 ≤ C) (hr : r ≤ ρ₂ / 6) (hκ : κ₀ ≤ a / h) (hβ : |β.im| ≤ r)
    (hsupp : ∀ n, X n ≠ 0 → n ≠ 0)
    (hX : ∀ n : ℤ, ‖X n‖ ≤ C / h * Real.exp (-(5 / 24 * ρ₂ * |(n : ℝ)|))
      * (Real.exp (-(|(n : ℝ)| * (a / h - κ₀))) + Real.exp (-(a / h)))) :
    ‖∑' n : ℤ, X n * cexp (I * n * β)‖
      ≤ C * (Real.exp κ₀ + 1) * cConst1 (ρ₂ / 24) * (h⁻¹ * Real.exp (-(a / h))) := by
  have hCh : 0 ≤ C / h := div_nonneg hC hh.le
  set K := C / h * (Real.exp κ₀ + 1) * Real.exp (-(a / h)) with hK
  have hK0 : 0 ≤ K := by
    rw [hK]
    exact mul_nonneg (mul_nonneg hCh (by positivity)) (Real.exp_pos _).le
  have hterm : ∀ n : ℤ, ‖X n * cexp (I * n * β)‖ ≤ K * Real.exp (-(ρ₂ / 24 * |(n : ℝ)|)) := by
    intro n
    by_cases hn : X n = 0
    · rw [hn, zero_mul, norm_zero]
      exact mul_nonneg hK0 (Real.exp_pos _).le
    have hn0 := hsupp n hn
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hn0
    have hexp1 : ‖cexp (I * n * β)‖ ≤ Real.exp (|(n : ℝ)| * r) := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hre : (I * (n : ℂ) * β).re = -((n : ℝ) * β.im) := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [hre]
      calc -((n : ℝ) * β.im) ≤ |(n : ℝ) * β.im| := neg_le_abs _
        _ = |(n : ℝ)| * |β.im| := abs_mul _ _
        _ ≤ |(n : ℝ)| * r := by gcongr
    have hexp2 : Real.exp (-(|(n : ℝ)| * (a / h - κ₀))) ≤ Real.exp κ₀ * Real.exp (-(a / h)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hD : 0 ≤ a / h - κ₀ := by linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hn1) hD]
    have hA : 0 ≤ C / h * Real.exp (-(5 / 24 * ρ₂ * |(n : ℝ)|)) :=
      mul_nonneg hCh (Real.exp_pos _).le
    have hXn : ‖X n‖ ≤ C / h * Real.exp (-(5 / 24 * ρ₂ * |(n : ℝ)|))
        * ((Real.exp κ₀ + 1) * Real.exp (-(a / h))) := by
      refine (hX n).trans (mul_le_mul_of_nonneg_left ?_ hA)
      linarith
    have hA' : 0 ≤ C / h * Real.exp (-(5 / 24 * ρ₂ * |(n : ℝ)|))
        * ((Real.exp κ₀ + 1) * Real.exp (-(a / h))) :=
      mul_nonneg hA (mul_nonneg (by positivity) (Real.exp_pos _).le)
    calc ‖X n * cexp (I * n * β)‖ = ‖X n‖ * ‖cexp (I * n * β)‖ := norm_mul _ _
      _ ≤ (C / h * Real.exp (-(5 / 24 * ρ₂ * |(n : ℝ)|))
            * ((Real.exp κ₀ + 1) * Real.exp (-(a / h)))) * Real.exp (|(n : ℝ)| * r) :=
          mul_le_mul hXn hexp1 (norm_nonneg _) hA'
      _ = K * Real.exp (-(5 / 24 * ρ₂ * |(n : ℝ)|) + |(n : ℝ)| * r) := by
          rw [hK, Real.exp_add]
          ring
      _ ≤ K * Real.exp (-(ρ₂ / 24 * |(n : ℝ)|)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK0
          nlinarith [mul_nonneg (abs_nonneg (n : ℝ)) (sub_nonneg.mpr hr)]
  have hs := summable_exp_abs_int (r := ρ₂ / 24) (by positivity)
  have hsum : Summable fun n : ℤ => ‖X n * cexp (I * n * β)‖ :=
    (hs.mul_left K).of_nonneg_of_le (fun n => norm_nonneg _) hterm
  calc ‖∑' n : ℤ, X n * cexp (I * n * β)‖ ≤ ∑' n : ℤ, ‖X n * cexp (I * n * β)‖ :=
        norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' n : ℤ, K * Real.exp (-(ρ₂ / 24 * |(n : ℝ)|)) :=
        hsum.tsum_le_tsum hterm (hs.mul_left K)
    _ = K * cConst1 (ρ₂ / 24) := by rw [tsum_mul_left, cConst1]
    _ = C * (Real.exp κ₀ + 1) * cConst1 (ρ₂ / 24) * (h⁻¹ * Real.exp (-(a / h))) := by
        rw [hK]
        ring

/-- `∫_0^Y e^{v/h} dv ≤ h e^{Y/h}`. -/
theorem integral_exp_div_le {h Y : ℝ} (hh : 0 < h) :
    ∫ v in (0 : ℝ)..Y, Real.exp (v / h) ≤ h * Real.exp (Y / h) := by
  rw [intervalIntegral.integral_comp_div (fun x => Real.exp x) hh.ne', integral_exp, smul_eq_mul,
    zero_div, Real.exp_zero]
  nlinarith [Real.exp_pos (Y / h)]

/-- `∫_0^Y e^{(2-n)v/h} dv ≤ h` for `n ≥ 3`, `Y ≥ 0`. -/
theorem integral_exp_two_sub_le {h Y : ℝ} (hh : 0 < h) (hY : 0 ≤ Y) {n : ℕ} (hn : 3 ≤ n) :
    ∫ v in (0 : ℝ)..Y, Real.exp ((2 - n) * v / h) ≤ h := by
  have hmono : ∫ v in (0 : ℝ)..Y, Real.exp ((2 - n) * v / h)
      ≤ ∫ v in (0 : ℝ)..Y, Real.exp (-(v / h)) := by
    apply intervalIntegral.integral_mono_on hY
    · exact (by fun_prop : Continuous fun v : ℝ => Real.exp ((2 - n) * v / h)).intervalIntegrable
        _ _
    · exact (by fun_prop : Continuous fun v : ℝ => Real.exp (-(v / h))).intervalIntegrable _ _
    · intro v hv
      apply Real.exp_le_exp.mpr
      have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
      have hv0 : 0 ≤ v := hv.1
      have h1 : (2 - (n : ℝ)) * v ≤ -v := by nlinarith
      have h2 : (2 - (n : ℝ)) * v / h ≤ -v / h := div_le_div_of_nonneg_right h1 hh.le
      rwa [neg_div] at h2
  have hcomp : ∫ v in (0 : ℝ)..Y, Real.exp (-(v / h)) = h * (1 - Real.exp (-(Y / h))) := by
    rw [intervalIntegral.integral_comp_div (fun x => Real.exp (-x)) hh.ne', smul_eq_mul,
      intervalIntegral.integral_comp_neg (fun x => Real.exp x), integral_exp, zero_div, neg_zero,
      Real.exp_zero]
  rw [hcomp] at hmono
  nlinarith [Real.exp_pos (-(Y / h))]

/-- **The integral of Step 4 of the proof of Lemma 9.1, `n = 1`**:
`h^{-2} e^{-2a/h} ∫_0^{y_*} e^{v/h} dv ≤ h^{-1} e^{-a/h} e^{-κ₀}`, `y_* = a - κ₀ h`. -/
theorem lemma_9_1_step4_n1 {h a κ₀ : ℝ} (hh : 0 < h) :
    1 / h ^ 2 * Real.exp (-(2 * a / h)) * ∫ v in (0 : ℝ)..(a - κ₀ * h), Real.exp (v / h)
      ≤ 1 / h * Real.exp (-(a / h)) * Real.exp (-κ₀) := by
  have e1 : (a - κ₀ * h) / h = a / h - κ₀ := by
    rw [sub_div, mul_div_assoc, div_self hh.ne', mul_one]
  have e2 : 2 * a / h = 2 * (a / h) := mul_div_assoc _ _ _
  have hexp : -(2 * a / h) + (a - κ₀ * h) / h = -(a / h) + -κ₀ := by
    rw [e1, e2]
    ring
  calc 1 / h ^ 2 * Real.exp (-(2 * a / h)) * ∫ v in (0 : ℝ)..(a - κ₀ * h), Real.exp (v / h)
      ≤ 1 / h ^ 2 * Real.exp (-(2 * a / h)) * (h * Real.exp ((a - κ₀ * h) / h)) :=
        mul_le_mul_of_nonneg_left (integral_exp_div_le hh) (by positivity)
    _ = 1 / h * Real.exp (-(2 * a / h) + (a - κ₀ * h) / h) := by
        rw [Real.exp_add]
        field_simp
    _ = 1 / h * Real.exp (-(a / h)) * Real.exp (-κ₀) := by
        rw [hexp, Real.exp_add, mul_assoc]

/-- **The integral of Step 4 of the proof of Lemma 9.1, `n ≥ 3`**:
`h^{-2} e^{-2a/h} ∫_0^{y_*} e^{(2-n)v/h} dv ≤ h^{-1} e^{-2a/h}` for `y_* ≥ 0`. -/
theorem lemma_9_1_step4_n3 {h a yS : ℝ} (hh : 0 < h) (hyS : 0 ≤ yS) {n : ℕ} (hn : 3 ≤ n) :
    1 / h ^ 2 * Real.exp (-(2 * a / h)) * ∫ v in (0 : ℝ)..yS, Real.exp ((2 - n) * v / h)
      ≤ 1 / h * Real.exp (-(2 * a / h)) := by
  calc 1 / h ^ 2 * Real.exp (-(2 * a / h)) * ∫ v in (0 : ℝ)..yS, Real.exp ((2 - n) * v / h)
      ≤ 1 / h ^ 2 * Real.exp (-(2 * a / h)) * h :=
        mul_le_mul_of_nonneg_left (integral_exp_two_sub_le hh hyS hn) (by positivity)
    _ = 1 / h * Real.exp (-(2 * a / h)) := by
        field_simp

/-- **Step 4 of the proof of Lemma 9.1** (`n = 1` or `n ≥ 3`): let
`X₀ = X(y_*) F - i ∫_0^{y_*} g` (formula (7.8) at `y = y_* = a - κ₀ h`) with
`|X(y_*)| ≤ e^{-ρ₂ n} 2C/(κ₀ h)`, the transport factor `|F| ≤ C e^{-n y_*/h} e^{ρ₂ n/8}` and the
integrand `|g(v)| ≤ C e^{-5ρ₂ n/24} h^{-2} e^{-2a/h} e^{(2-n)v/h}`. Then
`|X₀| ≤ ((2C²/κ₀ + C)/h) e^{-5ρ₂ n/24} (e^{-n(a/h - κ₀)} + e^{-a/h})` (estimate (9.7)). -/
theorem lemma_9_1_step4 {X0 Xy F : ℂ} {g : ℝ → ℂ} {h a κ₀ ρ₂ C : ℝ} {n : ℕ}
    (hh : 0 < h) (hκ : 0 < κ₀) (hκh : κ₀ * h ≤ a) (hC : 0 ≤ C) (hρ : 0 < ρ₂)
    (hn : n = 1 ∨ 3 ≤ n)
    (hX0 : X0 = Xy * F - I * ∫ v in (0 : ℝ)..(a - κ₀ * h), g v)
    (hXy : ‖Xy‖ ≤ Real.exp (-(ρ₂ * n)) * (2 * C / (κ₀ * h)))
    (hF : ‖F‖ ≤ C * Real.exp (-(n * ((a - κ₀ * h) / h))) * Real.exp (ρ₂ * n / 8))
    (hg : ∀ v ∈ Set.Icc (0 : ℝ) (a - κ₀ * h), ‖g v‖ ≤ C * Real.exp (-(5 / 24 * ρ₂ * n))
      * (1 / h ^ 2 * Real.exp (-(2 * a / h)) * Real.exp ((2 - n) * v / h))) :
    ‖X0‖ ≤ (2 * C ^ 2 / κ₀ + C) / h * Real.exp (-(5 / 24 * ρ₂ * n))
      * (Real.exp (-(n * (a / h - κ₀))) + Real.exp (-(a / h))) := by
  have hyS : 0 ≤ a - κ₀ * h := by linarith
  have e1 : (a - κ₀ * h) / h = a / h - κ₀ := by
    rw [sub_div, mul_div_assoc, div_self hh.ne', mul_one]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set A := Real.exp (-(5 / 24 * ρ₂ * n)) with hA
  have hA0 : 0 < A := Real.exp_pos _
  -- the boundary term
  have hbd : ‖Xy * F‖ ≤ 2 * C ^ 2 / κ₀ / h * A * Real.exp (-(n * (a / h - κ₀))) := by
    rw [norm_mul]
    have h1 : 0 ≤ Real.exp (-(ρ₂ * n)) * (2 * C / (κ₀ * h)) := by positivity
    calc ‖Xy‖ * ‖F‖ ≤ (Real.exp (-(ρ₂ * n)) * (2 * C / (κ₀ * h)))
          * (C * Real.exp (-(n * ((a - κ₀ * h) / h))) * Real.exp (ρ₂ * n / 8)) :=
          mul_le_mul hXy hF (norm_nonneg _) h1
      _ = 2 * C ^ 2 / κ₀ / h * Real.exp (-(ρ₂ * n) + ρ₂ * n / 8)
            * Real.exp (-(n * (a / h - κ₀))) := by
          rw [e1, Real.exp_add]
          field_simp
      _ ≤ 2 * C ^ 2 / κ₀ / h * A * Real.exp (-(n * (a / h - κ₀))) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (Real.exp_pos _).le
          rw [hA]
          apply Real.exp_le_exp.mpr
          nlinarith
  -- the integral term
  have hint : ‖∫ v in (0 : ℝ)..(a - κ₀ * h), g v‖ ≤ C * A * (1 / h * Real.exp (-(a / h))) := by
    have hcont : Continuous fun v : ℝ => C * A
        * (1 / h ^ 2 * Real.exp (-(2 * a / h)) * Real.exp ((2 - n) * v / h)) := by fun_prop
    refine (intervalIntegral.norm_integral_le_of_norm_le hyS
      (Filter.Eventually.of_forall fun v hv => hg v ⟨hv.1.le, hv.2⟩)
      (hcont.intervalIntegrable _ _)).trans ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hCA : 0 ≤ C * A := mul_nonneg hC hA0.le
    refine mul_le_mul_of_nonneg_left ?_ hCA
    rcases hn with hn1 | hn3
    · subst hn1
      have h2 : ∀ v : ℝ, (2 - ((1 : ℕ) : ℝ)) * v / h = v / h := fun v => by norm_num
      simp only [h2]
      have h3 := lemma_9_1_step4_n1 (a := a) (κ₀ := κ₀) hh
      have h4 : Real.exp (-κ₀) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      calc 1 / h ^ 2 * Real.exp (-(2 * a / h)) * ∫ v in (0 : ℝ)..(a - κ₀ * h), Real.exp (v / h)
          ≤ 1 / h * Real.exp (-(a / h)) * Real.exp (-κ₀) := h3
        _ ≤ 1 / h * Real.exp (-(a / h)) * 1 :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = 1 / h * Real.exp (-(a / h)) := mul_one _
    · have h3 := lemma_9_1_step4_n3 (a := a) hh hyS hn3
      have h4 : Real.exp (-(2 * a / h)) ≤ Real.exp (-(a / h)) := by
        apply Real.exp_le_exp.mpr
        have : 0 ≤ a / h := div_nonneg (by nlinarith) hh.le
        have e2 : 2 * a / h = 2 * (a / h) := mul_div_assoc _ _ _
        rw [e2]
        linarith
      calc 1 / h ^ 2 * Real.exp (-(2 * a / h))
            * ∫ v in (0 : ℝ)..(a - κ₀ * h), Real.exp ((2 - n) * v / h)
          ≤ 1 / h * Real.exp (-(2 * a / h)) := h3
        _ ≤ 1 / h * Real.exp (-(a / h)) := mul_le_mul_of_nonneg_left h4 (by positivity)
  -- the conclusion
  rw [hX0]
  have hsplit : ‖Xy * F - I * ∫ v in (0 : ℝ)..(a - κ₀ * h), g v‖
      ≤ ‖Xy * F‖ + ‖∫ v in (0 : ℝ)..(a - κ₀ * h), g v‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul I, Complex.norm_I, one_mul]
  have hE1 : 0 ≤ Real.exp (-(n * (a / h - κ₀))) := (Real.exp_pos _).le
  have hE2 : 0 ≤ Real.exp (-(a / h)) := (Real.exp_pos _).le
  have hc1 : 0 ≤ 2 * C ^ 2 / κ₀ / h := by positivity
  have hc2 : 0 ≤ C / h := div_nonneg hC hh.le
  calc ‖Xy * F - I * ∫ v in (0 : ℝ)..(a - κ₀ * h), g v‖
      ≤ 2 * C ^ 2 / κ₀ / h * A * Real.exp (-(n * (a / h - κ₀)))
        + C * A * (1 / h * Real.exp (-(a / h))) := hsplit.trans (add_le_add hbd hint)
    _ = A * (2 * C ^ 2 / κ₀ / h * Real.exp (-(n * (a / h - κ₀)))
          + C / h * Real.exp (-(a / h))) := by
        ring
    _ ≤ A * ((2 * C ^ 2 / κ₀ / h + C / h)
          * (Real.exp (-(n * (a / h - κ₀))) + Real.exp (-(a / h)))) := by
        refine mul_le_mul_of_nonneg_left ?_ hA0.le
        nlinarith [mul_nonneg hc1 hE2, mul_nonneg hc2 hE1]
    _ = (2 * C ^ 2 / κ₀ + C) / h * A
          * (Real.exp (-(n * (a / h - κ₀))) + Real.exp (-(a / h))) := by
        field_simp

/-- **Step 2 of the proof of Lemma 9.1**, estimate (9.6): if `S = -(1/2)(E^u - E^s) ∂_u(𝒫^u + 𝒫^s)`,
`|E^u - E^s| ≤ C₇ (δ²/h²) e^{2(κ₀+1)} e^{-2δ/h}` (estimate (8.4) with `N = 2`) and
`|∂_u 𝒫^u|, |∂_u 𝒫^s| ≤ C/δ²` (Step 1), then `|S| ≤ C₇ C e^{2(κ₀+1)} h^{-2} e^{-2δ/h}`. -/
theorem lemma_9_1_step2 {S dE dPu dPs : ℂ} {C₇ C δ h κ₀ : ℝ} (hδ : 0 < δ) (hh : 0 < h)
    (hS : S = -(1 / 2) * dE * (dPu + dPs))
    (hE : ‖dE‖ ≤ C₇ * (δ ^ 2 / h ^ 2) * Real.exp (2 * (κ₀ + 1)) * Real.exp (-(2 * δ / h)))
    (hPu : ‖dPu‖ ≤ C / δ ^ 2) (hPs : ‖dPs‖ ≤ C / δ ^ 2) :
    ‖S‖ ≤ C₇ * C * Real.exp (2 * (κ₀ + 1)) * (1 / h ^ 2) * Real.exp (-(2 * δ / h)) := by
  have hC₇ : 0 ≤ C₇ * (δ ^ 2 / h ^ 2) * Real.exp (2 * (κ₀ + 1)) * Real.exp (-(2 * δ / h)) :=
    (norm_nonneg _).trans hE
  have hP : ‖dPu + dPs‖ ≤ 2 * (C / δ ^ 2) := by
    calc ‖dPu + dPs‖ ≤ ‖dPu‖ + ‖dPs‖ := norm_add_le _ _
      _ ≤ 2 * (C / δ ^ 2) := by linarith
  rw [hS, norm_mul, norm_mul, norm_neg, norm_div, norm_one, Complex.norm_ofNat]
  calc 1 / 2 * ‖dE‖ * ‖dPu + dPs‖
      ≤ 1 / 2 * (C₇ * (δ ^ 2 / h ^ 2) * Real.exp (2 * (κ₀ + 1)) * Real.exp (-(2 * δ / h)))
        * (2 * (C / δ ^ 2)) := by
        gcongr
    _ = C₇ * C * Real.exp (2 * (κ₀ + 1)) * (1 / h ^ 2) * Real.exp (-(2 * δ / h)) := by
        field_simp

/-- **Corollary 8.3 from Lemma 8.2(3)**: if for every `R₀ > 0` there are analytic functions
`𝒳_h` with `|𝒳_h| ≤ C(R₀)` in the disc `|z| < R₀` that converge to `χ(z)` at every point of the
disc as `h → 0`, then `χ` is entire. -/
theorem cor_8_3_of_limits {χ : ℂ → ℂ}
    (h : ∀ R : ℝ, 0 < R → ∃ (X : ℝ → ℂ → ℂ) (C : ℝ),
      (∀ hh, DifferentiableOn ℂ (X hh) (ball 0 R)) ∧ (∀ hh, ∀ z ∈ ball (0 : ℂ) R, ‖X hh z‖ ≤ C) ∧
      ∀ z ∈ ball (0 : ℂ) R, Tendsto (fun hh => X hh z) (𝓝[>] 0) (𝓝 (χ z))) :
    Differentiable ℂ χ := by
  refine entire_of_forall_ball fun R hR => ?_
  obtain ⟨X, C, hX, hC, hlim⟩ := h R hR
  exact (vitali_ball hX hC hlim).2

/-- **The harmonics `ℓ = ±1` in the proof of Proposition 8.6**: for `K̂(s) = 2πs/sinh(πs/2)` and
`L_h = h^{-1} e^{-a/h}`, `a = π/2`: `K̂(1/h)/(2 L_h) = 2π/(1 - e^{-π/h})`. -/
theorem prop_8_6_harmonic_one {h : ℝ} (hh : 0 < h) :
    2 * Real.pi * (1 / h) / Real.sinh (Real.pi * (1 / h) / 2)
        / (2 * (h⁻¹ * Real.exp (-(Real.pi / 2 / h))))
      = 2 * Real.pi / (1 - Real.exp (-(Real.pi / h))) := by
  set x := Real.pi / 2 / h with hx
  have hx0 : 0 < x := by positivity
  have e1 : Real.pi * (1 / h) / 2 = x := by rw [hx]; ring
  have e2 : Real.pi / h = 2 * x := by rw [hx]; ring
  rw [e1, e2, Real.sinh_eq]
  set y := Real.exp x with hy
  have hy1 : 1 < y := Real.one_lt_exp_iff.mpr hx0
  have hy0 : 0 < y := by linarith
  have en : Real.exp (-x) = y⁻¹ := by rw [Real.exp_neg]
  have en2 : Real.exp (-(2 * x)) = y⁻¹ * y⁻¹ := by
    rw [show -(2 * x) = -x + -x by ring, Real.exp_add, en]
  rw [en, en2]
  have hd1 : y - y⁻¹ ≠ 0 := by
    have : y⁻¹ < 1 := inv_lt_one_of_one_lt₀ hy1
    linarith
  have hd2 : 1 - y⁻¹ * y⁻¹ ≠ 0 := by
    have : y⁻¹ < 1 := inv_lt_one_of_one_lt₀ hy1
    have : 0 < y⁻¹ := inv_pos.mpr hy0
    nlinarith
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hh' : h = Real.pi / 2 / x := by rw [hx]; field_simp
  rw [hh']
  field_simp

/-- `2π/(1 - e^{-π/h}) → 2π` as `h → 0+`. -/
theorem prop_8_6_harmonic_one_tendsto :
    Tendsto (fun h : ℝ => 2 * Real.pi / (1 - Real.exp (-(Real.pi / h)))) (𝓝[>] 0)
      (𝓝 (2 * Real.pi)) := by
  have h1 : Tendsto (fun h : ℝ => Real.pi / h) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop Real.pi_pos tendsto_inv_nhdsGT_zero |>.congr fun h => by ring
  have h2 : Tendsto (fun h : ℝ => Real.exp (-(Real.pi / h))) (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)
  have h3 : Tendsto (fun h : ℝ => 1 - Real.exp (-(Real.pi / h))) (𝓝[>] 0) (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub h2
  rw [sub_zero] at h3
  have h4 : Tendsto (fun h : ℝ => 2 * Real.pi / (1 - Real.exp (-(Real.pi / h)))) (𝓝[>] 0)
      (𝓝 (2 * Real.pi / 1)) := tendsto_const_nhds.div h3 one_ne_zero
  rwa [div_one] at h4

/-- **The harmonics `ℓ ≥ 2` in the proof of Proposition 8.6**: `ℓ² K̂(ℓ/h)/(2 L_h) → 0` as
`h → 0+`, where `K̂(s) = 2πs/sinh(πs/2)` and `L_h = h^{-1} e^{-π/(2h)}` (the bound
`4πℓ³ e^{-π/(2h)}`). -/
theorem prop_8_6_harmonic_high {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Tendsto (fun h : ℝ => (ℓ : ℝ) ^ 2 * (2 * Real.pi * (ℓ / h))
        / Real.sinh (Real.pi * (ℓ / h) / 2) / (2 * (h⁻¹ * Real.exp (-(Real.pi / 2 / h)))))
      (𝓝[>] 0) (𝓝 0) := by
  have hpi := Real.pi_pos
  have hℓ0 : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have h1 : Tendsto (fun h : ℝ => Real.pi / 2 / h) (𝓝[>] 0) atTop :=
    (Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < Real.pi / 2)
      tendsto_inv_nhdsGT_zero).congr fun h => by ring
  have hmaj : Tendsto (fun h : ℝ => 4 * Real.pi * (ℓ : ℝ) ^ 3 * Real.exp (-(Real.pi / 2 / h)))
      (𝓝[>] 0) (𝓝 0) := by
    have := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)).const_mul
      (4 * Real.pi * (ℓ : ℝ) ^ 3)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 : 0 < h := hh
    have hs : 0 < Real.sinh (Real.pi * (ℓ / h) / 2) := Real.sinh_pos_iff.mpr (by positivity)
    positivity
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < Real.pi / 2 by positivity)] with h hh
    obtain ⟨hh0, hh1⟩ := hh
    set x := Real.pi / 2 / h with hx
    have hx1 : 1 ≤ x := by
      rw [hx, le_div_iff₀ hh0]
      linarith
    have e1 : Real.pi * (ℓ / h) / 2 = (ℓ : ℝ) * x := by
      rw [hx]
      ring
    rw [e1]
    have hlx : 0 < (ℓ : ℝ) * x := by positivity
    have hlx1 : 1 ≤ (ℓ : ℝ) * x := by nlinarith
    have hS : Real.exp ((ℓ : ℝ) * x) / 4 ≤ Real.sinh ((ℓ : ℝ) * x) := by
      rw [Real.sinh_eq]
      have h2 : Real.exp (-((ℓ : ℝ) * x)) ≤ Real.exp ((ℓ : ℝ) * x) / 2 := by
        have h3 : 3 ≤ Real.exp ((ℓ : ℝ) * x) * Real.exp ((ℓ : ℝ) * x) := by
          rw [← Real.exp_add]
          linarith [Real.add_one_le_exp ((ℓ : ℝ) * x + (ℓ : ℝ) * x)]
        rw [Real.exp_neg]
        have h4 : 0 < Real.exp ((ℓ : ℝ) * x) := Real.exp_pos _
        rw [inv_le_iff_one_le_mul₀ h4]
        nlinarith
      linarith
    have hS0 : 0 < Real.sinh ((ℓ : ℝ) * x) := Real.sinh_pos_iff.mpr hlx
    have hform : (ℓ : ℝ) ^ 2 * (2 * Real.pi * (ℓ / h)) / Real.sinh ((ℓ : ℝ) * x)
        / (2 * (h⁻¹ * Real.exp (-x)))
        = Real.pi * (ℓ : ℝ) ^ 3 * Real.exp x / Real.sinh ((ℓ : ℝ) * x) := by
      rw [Real.exp_neg]
      field_simp
    rw [hform]
    have hE : 0 < Real.exp ((ℓ : ℝ) * x) := Real.exp_pos _
    calc Real.pi * (ℓ : ℝ) ^ 3 * Real.exp x / Real.sinh ((ℓ : ℝ) * x)
        ≤ Real.pi * (ℓ : ℝ) ^ 3 * Real.exp x / (Real.exp ((ℓ : ℝ) * x) / 4) := by
          gcongr
      _ = 4 * Real.pi * (ℓ : ℝ) ^ 3 * Real.exp (x - (ℓ : ℝ) * x) := by
          rw [Real.exp_sub]
          field_simp
      _ ≤ 4 * Real.pi * (ℓ : ℝ) ^ 3 * Real.exp (-x) := by
          gcongr
          nlinarith

/-- **Proposition 8.6 from the first-variation formula** (the computation at the end of its
proof): for an even `g` with harmonics `0 < |ℓ| ≤ N`, the normalized sum
`Σ_{0<|ℓ|≤N} ℓ² ĝ_ℓ K̂(ℓ/h)/(2 L_h) = Σ_{ℓ=1}^N 2 ĝ_ℓ ℓ² K̂(ℓ/h)/(2 L_h)` tends to `4π ĝ₁`. -/
theorem prop_8_6_assembly {N : ℕ} (hN : 1 ≤ N) (gh : ℕ → ℝ) :
    Tendsto (fun h : ℝ => ∑ ℓ ∈ Finset.Icc 1 N, 2 * gh ℓ * ((ℓ : ℝ) ^ 2 * (2 * Real.pi * (ℓ / h))
        / Real.sinh (Real.pi * (ℓ / h) / 2) / (2 * (h⁻¹ * Real.exp (-(Real.pi / 2 / h))))))
      (𝓝[>] 0) (𝓝 (4 * Real.pi * gh 1)) := by
  set T : ℕ → ℝ → ℝ := fun ℓ h => 2 * gh ℓ * ((ℓ : ℝ) ^ 2 * (2 * Real.pi * (ℓ / h))
        / Real.sinh (Real.pi * (ℓ / h) / 2) / (2 * (h⁻¹ * Real.exp (-(Real.pi / 2 / h))))) with hT
  have hsplit : (fun h : ℝ => ∑ ℓ ∈ Finset.Icc 1 N, T ℓ h)
      = fun h => T 1 h + ∑ ℓ ∈ Finset.Ioc 1 N, T ℓ h := by
    funext h
    exact (Finset.add_sum_Ioc_eq_sum_Icc (f := fun ℓ => T ℓ h) hN).symm
  change Tendsto (fun h : ℝ => ∑ ℓ ∈ Finset.Icc 1 N, T ℓ h) (𝓝[>] 0) (𝓝 (4 * Real.pi * gh 1))
  rw [hsplit]
  -- the harmonic `ℓ = 1`
  have h1 : Tendsto (fun h => T 1 h) (𝓝[>] 0) (𝓝 (4 * Real.pi * gh 1)) := by
    have hlim := prop_8_6_harmonic_one_tendsto.const_mul (2 * gh 1)
    have heq : (fun h : ℝ => 2 * gh 1 * (2 * Real.pi / (1 - Real.exp (-(Real.pi / h)))))
        =ᶠ[𝓝[>] 0] fun h => T 1 h := by
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hh0 : 0 < h := hh
      simp only [hT, Nat.cast_one, one_pow, one_mul]
      rw [prop_8_6_harmonic_one hh0]
    have h2 := hlim.congr' heq
    convert h2 using 2
    ring
  -- the harmonics `ℓ ≥ 2`
  have h2 : Tendsto (fun h => ∑ ℓ ∈ Finset.Ioc 1 N, T ℓ h) (𝓝[>] 0) (𝓝 0) := by
    have : (0 : ℝ) = ∑ ℓ ∈ Finset.Ioc 1 N, (0 : ℝ) := by simp
    rw [this]
    refine tendsto_finsetSum _ fun ℓ hℓ => ?_
    have hℓ2 : 2 ≤ ℓ := (Finset.mem_Ioc.mp hℓ).1
    have := (prop_8_6_harmonic_high hℓ2).const_mul (2 * gh ℓ)
    simpa [hT] using this
  simpa using h1.add h2

/-- `2/cosh² t ≤ 8 e^{-2|t|}`. -/
theorem two_div_cosh_sq_le (t : ℝ) : 2 / Real.cosh t ^ 2 ≤ 8 * Real.exp (-(2 * |t|)) := by
  have h1 : Real.exp |t| / 2 ≤ Real.cosh t := by
    rw [← Real.cosh_abs, Real.cosh_eq]
    have := Real.exp_pos (-|t|)
    linarith
  have h2 : 0 < Real.exp |t| / 2 := by positivity
  calc 2 / Real.cosh t ^ 2 ≤ 2 / (Real.exp |t| / 2) ^ 2 := by gcongr
    _ = 8 * Real.exp (-(2 * |t|)) := by
        rw [show -(2 * |t|) = -|t| + -|t| by ring, Real.exp_add, Real.exp_neg]
        field_simp
        ring

/-- The kernel `2/cosh² t` is integrable on `ℝ`. -/
theorem integrable_two_div_cosh_sq :
    MeasureTheory.Integrable (fun t : ℝ => 2 / Real.cosh t ^ 2) := by
  have hl : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-(2 * |t|))) (Set.Iic 0) := by
    refine (integrableOn_exp_mul_Iic (a := 2) (by norm_num) 0).congr_fun (fun t ht => ?_)
      measurableSet_Iic
    simp only [Set.mem_Iic] at ht
    rw [abs_of_nonpos ht]
    ring_nf
  have hr : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-(2 * |t|))) (Set.Ioi 0) := by
    refine (exp_neg_integrableOn_Ioi 0 (b := 2) (by norm_num)).congr_fun (fun t ht => ?_)
      measurableSet_Ioi
    simp only [Set.mem_Ioi] at ht
    rw [abs_of_pos ht]
    ring_nf
  have hu := hl.union hr
  rw [Set.Iic_union_Ioi, MeasureTheory.integrableOn_univ] at hu
  have hc : Continuous fun t : ℝ => 2 / Real.cosh t ^ 2 :=
    continuous_const.div (Real.continuous_cosh.pow 2) (fun t => by positivity)
  refine (hu.const_mul 8).mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact two_div_cosh_sq_le t

/-- **The first step of the computation in the proof of Proposition 8.6**: for a trigonometric
polynomial `g(θ) = Σ_{ℓ ∈ S} ĝ_ℓ e^{iℓθ}`,
`∫ g(θ + t/h) 2 cosh^{-2} t dt = Σ_ℓ ĝ_ℓ e^{iℓθ} ∫ e^{iℓt/h} 2 cosh^{-2} t dt`. -/
theorem prop_8_6_fourier {S : Finset ℤ} {gh : ℤ → ℂ} {h θ : ℝ} :
    ∫ t : ℝ, (∑ ℓ ∈ S, gh ℓ * cexp (I * ℓ * ((θ : ℂ) + ((t / h : ℝ) : ℂ))))
        * ((2 / Real.cosh t ^ 2 : ℝ) : ℂ)
      = ∑ ℓ ∈ S, gh ℓ * cexp (I * ℓ * θ)
          * ∫ t : ℝ, cexp (I * ℓ * ((t / h : ℝ) : ℂ)) * ((2 / Real.cosh t ^ 2 : ℝ) : ℂ) := by
  have hk := integrable_two_div_cosh_sq
  have hc : Continuous fun t : ℝ => 2 / Real.cosh t ^ 2 :=
    continuous_const.div (Real.continuous_cosh.pow 2) (fun t => by positivity)
  have hint : ∀ ℓ : ℤ, MeasureTheory.Integrable
      (fun t : ℝ => cexp (I * ℓ * ((t / h : ℝ) : ℂ)) * ((2 / Real.cosh t ^ 2 : ℝ) : ℂ)) := by
    intro ℓ
    have hcont : Continuous
        (fun t : ℝ => cexp (I * ℓ * ((t / h : ℝ) : ℂ)) * ((2 / Real.cosh t ^ 2 : ℝ) : ℂ)) := by
      have h1 : Continuous fun t : ℝ => ((t / h : ℝ) : ℂ) :=
        Complex.continuous_ofReal.comp (continuous_id.div_const h)
      exact (Complex.continuous_exp.comp (continuous_const.mul h1)).mul
        (Complex.continuous_ofReal.comp hc)
    refine hk.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    have e : I * (ℓ : ℂ) * ((t / h : ℝ) : ℂ) = (((ℓ : ℝ) * (t / h) : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [norm_mul, e, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  simp_rw [Finset.sum_mul]
  rw [MeasureTheory.integral_finsetSum S (fun ℓ _ => by
    have := (hint ℓ).const_mul (gh ℓ * cexp (I * ℓ * θ))
    refine this.congr (Filter.Eventually.of_forall fun t => ?_)
    simp only
    rw [mul_add, Complex.exp_add]
    ring)]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [← MeasureTheory.integral_const_mul]
  congr 1
  funext t
  rw [mul_add, Complex.exp_add]
  ring

/-- **Step 1 of the proof of Lemma 9.1** (the bound of `𝒫^b`): if `|f(t)| ≤ C/(δ + |t|)²` on
`[-t_*, 0]` (Lemma 5.1: `|1 - cos q| ≤ C/d(t)²`, `|φ| ≤ C`) and `|f(t)| ≤ C e^{(3/4)(t + t_*)}` for
`t ≤ -t_*` (Lemma 5.2: `|1 - cos q| ≤ C e^{t + t_*}`, `|φ| ≤ C e^{|t|/4}`), then
`|∫_{-∞}^0 f| ≤ C/δ + (4/3) C`. -/
theorem lemma_9_1_step1 {f : ℝ → ℂ} {δ tS C : ℝ} (hδ : 0 < δ) (htS : 0 ≤ tS) (hC : 0 ≤ C)
    (hf : MeasureTheory.IntegrableOn f (Set.Iic 0))
    (hf1 : ∀ t ∈ Set.Icc (-tS) 0, ‖f t‖ ≤ C / (δ + |t|) ^ 2)
    (hf2 : ∀ t ≤ -tS, ‖f t‖ ≤ C * Real.exp (3 / 4 * (t + tS))) :
    ‖∫ t in Set.Iic (0 : ℝ), f t‖ ≤ C / δ + 4 / 3 * C := by
  have hsplit : Set.Iic (0 : ℝ) = Set.Iic (-tS) ∪ Set.Ioc (-tS) 0 :=
    (Set.Iic_union_Ioc_eq_Iic (by linarith)).symm
  have hdisj : Disjoint (Set.Iic (-tS)) (Set.Ioc (-tS) 0) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact absurd hx1 (not_le.mpr hx2.1)
  have hfl : MeasureTheory.IntegrableOn f (Set.Iic (-tS)) :=
    hf.mono_set fun x hx => le_trans (Set.mem_Iic.mp hx) (by linarith)
  have hfr : MeasureTheory.IntegrableOn f (Set.Ioc (-tS) 0) := hf.mono_set fun x hx => hx.2
  rw [hsplit, MeasureTheory.setIntegral_union hdisj measurableSet_Ioc hfl hfr]
  -- the tail `t ≤ -t_*`
  have htail : ‖∫ t in Set.Iic (-tS), f t‖ ≤ 4 / 3 * C := by
    have e : ∀ t : ℝ, C * Real.exp (3 / 4 * (t + tS))
        = C * Real.exp (3 / 4 * tS) * Real.exp (3 / 4 * t) := fun t => by
      rw [show 3 / 4 * (t + tS) = 3 / 4 * tS + 3 / 4 * t by ring, Real.exp_add]
      ring
    have hg : MeasureTheory.IntegrableOn (fun t : ℝ => C * Real.exp (3 / 4 * (t + tS)))
        (Set.Iic (-tS)) := by
      have := (integrableOn_exp_mul_Iic (a := 3 / 4) (by norm_num) (-tS)).const_mul
        (C * Real.exp (3 / 4 * tS))
      exact MeasureTheory.IntegrableOn.congr_fun this (fun t _ => (e t).symm) measurableSet_Iic
    refine (MeasureTheory.norm_integral_le_of_norm_le hg
      ((MeasureTheory.ae_restrict_iff' measurableSet_Iic).mpr
        (Filter.Eventually.of_forall fun t ht => hf2 t ht))).trans (le_of_eq ?_)
    simp_rw [e]
    rw [MeasureTheory.integral_const_mul, integral_exp_mul_Iic (by norm_num),
      show 3 / 4 * -tS = -(3 / 4 * tS) by ring, Real.exp_neg]
    field_simp
  -- the segment `[-t_*, 0]`
  have hmid : ‖∫ t in Set.Ioc (-tS) 0, f t‖ ≤ C / δ := by
    rw [← intervalIntegral.integral_of_le (by linarith : -tS ≤ 0)]
    have hc : Continuous fun t : ℝ => C / (δ + |t|) ^ 2 :=
      continuous_const.div ((continuous_const.add continuous_abs).pow 2)
        (fun t => by positivity)
    refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      (Filter.Eventually.of_forall fun t ht => hf1 t ⟨ht.1.le, ht.2⟩)
      (hc.intervalIntegrable _ _)).trans ?_
    have hcongr : ∫ t in (-tS)..0, C / (δ + |t|) ^ 2 = ∫ t in (-tS)..0, C / (δ - t) ^ 2 := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by linarith)] at ht
      rw [abs_of_nonpos ht.2]
      ring
    have hderiv : ∀ t ∈ Set.uIcc (-tS) 0,
        HasDerivAt (fun t => C * (δ - t)⁻¹) (C / (δ - t) ^ 2) t := by
      intro t ht
      rw [Set.uIcc_of_le (by linarith)] at ht
      have hne : δ - t ≠ 0 := by linarith [ht.2]
      have h1 : HasDerivAt (fun t => δ - t) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub δ
      have h3 := (h1.inv hne).const_mul C
      convert h3 using 1
      field_simp
    have hc2 : ContinuousOn (fun t : ℝ => C / (δ - t) ^ 2) (Set.uIcc (-tS) 0) := by
      refine continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2)
        (fun t ht => ?_)
      rw [Set.uIcc_of_le (by linarith)] at ht
      have : 0 < δ - t := by linarith [ht.2]
      positivity
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hc2.intervalIntegrable]
    simp only [sub_zero, sub_neg_eq_add]
    have h4 : 0 ≤ C * (δ + tS)⁻¹ := mul_nonneg hC (inv_nonneg.mpr (by linarith))
    rw [div_eq_mul_inv]
    linarith
  calc ‖(∫ t in Set.Iic (-tS), f t) + ∫ t in Set.Ioc (-tS) 0, f t‖
      ≤ ‖∫ t in Set.Iic (-tS), f t‖ + ‖∫ t in Set.Ioc (-tS) 0, f t‖ := norm_add_le _ _
    _ ≤ 4 / 3 * C + C / δ := add_le_add htail hmid
    _ = C / δ + 4 / 3 * C := by ring

end Separatrix.Dynamics
