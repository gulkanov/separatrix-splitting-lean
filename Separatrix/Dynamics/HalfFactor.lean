module

public import Separatrix.Dynamics.CurveVar

/-!
# The fast entry for the background `1 + s V(x)`, `s ~ h`

An addition to the paper, used in `Dynamics/HalfExponent.lean`. For the family
`K = 1 + z cos θ + s V(x)` with an even trigonometric polynomial `V` of the slow angle and
`|s| ≤ c₁h` the derivative of `∂²_θ 𝒟(0, 0)` in `z` at `z = 0` is `-K_f (exp[a s V(0)/(2h)] + O(h))`
up to `O(h L_h)`, where `-K_f` is its value for `s = 0`.

* `TrigPoly2.Slow`, `TrigPoly2.f0`: polynomials of the slow angle and the number `V(0)`.
* `Two.cZ`, `Two.vTh`: the family and its derivative in `z`.
* `Two.fam_facts`: the bounds of the family and of the background.
* `Two.bg_sharp`: the background along the trajectory, `∂_u T/ψ₀² = 1 + s V(0)/2 + O(h²)`.
* `Two.fam_curve`: the homoclinic trajectory in complex time, `U(y) = iy (1 + s V(0)/2) + O(h²)`.
* `Two.fast_deriv`: **the derivative of the fast entry**.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-- The polynomial does not depend on the fast angle. -/
def TrigPoly2.Slow (V : TrigPoly2) : Prop := ∀ k : ℤ × ℤ, k.2 ≠ 0 → V.coeff k = 0

/-- `f̄₀ = Σ_j f̂_{j,0}`, the mean of the function `f(0, θ)` over `θ`. -/
def TrigPoly2.f0 (f : TrigPoly2) : ℝ :=
  ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, f.coeff (j, 0)

namespace Two

/-- The Fourier coefficients of `z cos θ + s V(x)`. -/
def cZ (V : TrigPoly2) (s z : ℂ) : ℤ × ℤ → ℂ := cMf (TrigPoly.cos 1) V z s

/-- The Fourier coefficients of `cos θ`. -/
def vTh (k : ℤ × ℤ) : ℂ := if k.1 = 0 then ((TrigPoly.cos 1).coeff k.2 : ℂ) else 0

theorem cos1_meanZero : (TrigPoly.cos 1).MeanZero := by
  change (TrigPoly.cos 1).coeff 0 = 0
  simp [TrigPoly.cos]

theorem cZ_supp {V : TrigPoly2} (hV : V.Slow) (s : ℂ) (k : ℤ × ℤ) (hk : k.2 ≠ 0) :
    cZ V s 0 k = 0 := by
  unfold cZ cMf
  rw [hV k hk]
  simp

theorem vTh_one : vTh (0, 1) = 1 / 2 ∧ vTh (0, -1) = 1 / 2 := by
  unfold vTh
  norm_num [TrigPoly.cos]

theorem vTh_eq_zero {k : ℤ × ℤ} (h1 : k ≠ (0, 1)) (h2 : k ≠ (0, -1)) : vTh k = 0 := by
  unfold vTh
  split_ifs with h
  · have h3 : k.2 ≠ 1 := fun h3 => h1 (Prod.ext h h3)
    have h4 : k.2 ≠ -1 := fun h4 => h2 (Prod.ext h h4)
    simp [TrigPoly.cos, h3, h4]
  · rfl

theorem vTh_neg (k : ℤ × ℤ) : vTh (-k) = vTh k := by
  unfold vTh
  simp only [Prod.fst_neg, Prod.snd_neg, neg_eq_zero, (TrigPoly.cos 1).coeff_neg]

theorem summable_vTh : Summable fun k => wtS 1 k * ‖vTh k‖ :=
  summable_of_ne_finset_zero (s := {(0, 1), (0, -1)}) fun k hk => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [vTh_eq_zero hk.1 hk.2, norm_zero, mul_zero]

theorem cZ_deriv (V : TrigPoly2) (s : ℂ) (k : ℤ × ℤ) :
    HasDerivAt (fun z => cZ V s z k) (vTh k) 0 := by
  unfold cZ cMf vTh
  split_ifs
  · have h1 := ((hasDerivAt_id (0 : ℂ)).mul_const ((TrigPoly.cos 1).coeff k.2 : ℂ)).add_const
      (s * V.coeff k)
    rw [one_mul] at h1
    exact h1
  · exact hasDerivAt_const _ _

/-- The solution does not depend on the fast angle if the profile does not. -/
theorem TF_slow_indep {c : ℤ × ℤ → ℂ} (hc : ∀ k : ℤ × ℤ, k.2 ≠ 0 → c k = 0) (ω : ℝ × ℝ)
    (u x θ : ℂ) : TF c ω (u, x, θ) = TF c ω (u, x, 0) := by
  have hsupp := WT_support (P := fun k : ℤ × ℤ => k.2 = 0) (fun k l h1 h2 => by
    have h3 : k.2 - l.2 = 0 := h2
    rw [h1, sub_zero] at h3
    exact h3) (c := c) (ω := ω) hc
  unfold TF
  congr 1
  refine tsum_congr fun k => ?_
  by_cases hk : k.2 = 0
  · congr 1
    unfold eK
    simp [hk]
  · rw [(hsupp k hk u).2, zero_mul, zero_mul]

theorem WT_zero (ω : ℝ × ℝ) (k : ℤ × ℤ) (u : ℂ) : WT (fun _ => 0) ω k u = 0 :=
  (WT_support (P := fun _ => False) (fun _ _ h _ => h) (fun _ _ => rfl) k (fun h => h) u).1

/-- **The bounds of the family** `K = 1 + z cos θ + s V(x)`, `|z| < 1`, `|s| < h/2`, on
`D^loc ∪ D^out` with a fixed `κ`: the family is holomorphic in `z`, and the background `z = 0` is
bounded by `|ψ₀|² σ_k`, `‖σ‖ ≤ C|s|`. -/
theorem fam_facts {V : TrigPoly2} (hV : V.Slow) :
    ∃ κ C h₁ : ℝ, 1 ≤ κ ∧ 0 < C ∧ 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ →
    κ * h ≤ 1 / 2 ∧ h ≤ 1 ∧ ∀ (ν : ℝ) (s : ℂ), ‖s‖ < h / 2 → ∃ S S' σ : ℤ × ℤ → ℝ,
      VarFam (cZ V s) vTh (ν, 1 / h) (Dloc 1 ∪ Dout 2 κ h) S S' ∧
      IsSol (KMf (TrigPoly.cos 1) V 0 s) (ν, 1 / h) (Dloc 1 ∪ Dout 2 κ h) 1 (nrmS 1 S)
        (nrmS 1 S') (TF (cZ V s 0) (ν, 1 / h)) ∧
      (∀ p ∈ (Dloc 1 ∪ Dout 2 κ h) ×ˢ polyStrip 1,
        dirD (1, 0, 0) (TF (cZ V s 0) (ν, 1 / h)) p = wF (cZ V s 0) (ν, 1 / h) p) ∧
      (∀ k, 0 ≤ σ k) ∧ Summable (fun k => wtS 1 k * σ k) ∧ nrmS 1 σ ≤ C * ‖s‖ ∧
      (∀ k, ∀ u ∈ Dloc 1 ∪ Dout 2 κ h, ‖WT (cZ V s 0) (ν, 1 / h) k u‖ ≤ ‖psi0 u‖ ^ 2 * σ k) ∧
      ∀ k : ℤ × ℤ, k.2 ≠ 0 → σ k = 0 := by
  obtain ⟨K₀, C, hK₀, hC, hsol⟩ := exists_two_sol cos1_meanZero V (R₀ := 1) (σ := 1)
    (ϱ₁ := 1) (ϱ₂ := 2) zero_le_one zero_le_one one_pos one_lt_two
  obtain ⟨K₁, C₁, hK₁, hC₁, hfam⟩ := halfFam_cMf cos1_meanZero V (R₀ := 1) zero_le_one
  obtain ⟨Cw, Cw', hCw, hCw', hweak⟩ := half_weak
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = nrmS 1 (bf V 1) := ⟨_, rfl⟩
  have hΦ0 : 0 ≤ Φ := hΦ ▸ nrmS_nonneg fun k => by unfold bf; positivity
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 2 * K₀ + 2 * K₁ + 4 * Cw' * C₁ := ⟨_, rfl⟩
  have hP : 0 < 4 * Cw' * C₁ := by positivity
  refine ⟨κ, Cw * Φ + 1, 1 / (2 * κ), by linarith, by positivity, by
    have : 0 < κ := by linarith
    positivity, fun h hh hlt => ?_⟩
  have hκ0 : 0 < κ := by linarith
  have hκh1 : κ * h ≤ 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hlt
    linarith
  have hκh : 0 < κ * h := by positivity
  have hh1 : h ≤ 1 := by nlinarith
  refine ⟨hκh1, hh1, fun ν s hs => ?_⟩
  obtain ⟨S, S', -, -, hone, hz, -⟩ := hsol κ h h hh hh1 hκh (by linarith) hh.le
    (by nlinarith) ν
  have hsh : ‖s‖ ≤ h := by linarith
  have h00 : ‖(0 : ℂ)‖ ≤ 1 := by rw [norm_zero]; exact zero_le_one
  have HV : VarFam (cZ V s) vTh (ν, 1 / h) (Dloc 1 ∪ Dout 2 κ h) S S' :=
    ⟨fun z hz' => (hone z s (mem_ball_zero_iff.mp hz').le hsh).1,
      fun k u hu => (hz s hsh k u hu).1, fun k u hu => (hz s hsh k u hu).2, cZ_deriv V s⟩
  obtain ⟨-, hIs, hwF⟩ := hone 0 s h00 hsh
  -- the background
  have HF := hfam κ h hh hh1 (by linarith) (by linarith) ν 0 h00
  obtain ⟨S₁, S₁', hn1, hn2, hone1, hpar1⟩ := HF.sol
  have h0D : (0 : ℂ) ∈ Dloc 1 ∪ Dout 2 κ h := by
    have := seg_mem_D (ϱ₁ := 1) (ϱ₂ := 2) (κ₁ := κ) (h := h) two_pos (y := 0) (by
      rw [abs_zero]
      linarith [three_half_lt_aSing])
    simpa using this
  obtain ⟨σ₀, -, hσ0, hσs, hσn, hσb, -⟩ := hweak κ h ν C₁ (nrmS 1 (bf V 1))
    (fun τ => cMf (TrigPoly.cos 1) V 0 τ) s S₁ S₁' hh hκh (by linarith) (by linarith) hn1 hn2
    (HF.diff s) (fun τ' hτ' => (hone1 τ' hτ').1) (fun k => (hpar1 k 0 h0D).2) h0D hs
  have hc0 : cMf (TrigPoly.cos 1) V 0 0 = fun _ => 0 := by
    funext k
    unfold cMf
    simp
  have hsupp := WT_support (P := fun k : ℤ × ℤ => k.2 = 0) (fun k l h1 h2 => by
    have h3 : k.2 - l.2 = 0 := h2
    rw [h1, sub_zero] at h3
    exact h3) (c := cZ V s 0) (ω := (ν, 1 / h)) (cZ_supp hV s)
  obtain ⟨σ, hσ⟩ : ∃ σ : ℤ × ℤ → ℝ, σ = fun k => if k.2 = 0 then σ₀ k else 0 := ⟨_, rfl⟩
  have hσk : ∀ k, σ k = if k.2 = 0 then σ₀ k else 0 := fun k => by rw [hσ]
  have h1 : ∀ k, 0 ≤ σ k := fun k => by
    rw [hσk]
    split_ifs
    · exact hσ0 k
    · exact le_rfl
  have h2 : ∀ k, σ k ≤ σ₀ k := fun k => by
    rw [hσk]
    split_ifs
    · exact le_rfl
    · exact hσ0 k
  have h3 : ∀ k, wtS 1 k * σ k ≤ wtS 1 k * σ₀ k := fun k =>
    mul_le_mul_of_nonneg_left (h2 k) (wtS_pos 1 k).le
  have h4 : Summable fun k => wtS 1 k * σ k :=
    hσs.of_nonneg_of_le (fun k => mul_nonneg (wtS_pos 1 k).le (h1 k)) h3
  refine ⟨S, S', σ, HV, hIs, hwF, h1, h4, ?_, fun k u hu => ?_, fun k hk => by
    rw [hσk, ite_eq_right hk]⟩
  · have h5 : nrmS 1 σ ≤ nrmS 1 σ₀ := h4.tsum_le_tsum h3 hσs
    rw [← hΦ] at hσn
    refine h5.trans (hσn.trans ?_)
    linarith [norm_nonneg s]
  · rw [hσk]
    split_ifs with hk
    · have h6 := hσb k u hu
      rw [hc0, WT_zero, sub_zero] at h6
      exact h6
    · rw [(hsupp k hk u).1, norm_zero, mul_zero]

/-! ## The homoclinic trajectory -/

section

variable {V : TrigPoly2} {κ h ν : ℝ} {s : ℂ} {S S' σ : ℤ × ℤ → ℝ}

/-- `|∂_u T/ψ₀² - 1| ≤ ‖σ‖` for the background. -/
theorem bg_le (hκh : 0 < κ * h) (hσs : Summable fun k => wtS 1 k * σ k)
    (hσb : ∀ k, ∀ u ∈ Dloc 1 ∪ Dout 2 κ h, ‖WT (cZ V s 0) (ν, 1 / h) k u‖ ≤ ‖psi0 u‖ ^ 2 * σ k)
    {u x : ℂ} (hu : u ∈ Dloc 1 ∪ Dout 2 κ h) (hx : |x.im| < 1) :
    ‖wF (cZ V s 0) (ν, 1 / h) (u, x, 0) / psi0 u ^ 2 - 1‖ ≤ nrmS 1 σ := by
  have hψ : psi0 u ≠ 0 := div_ne_zero two_ne_zero (cosh_ne_zero_of_D zero_le_one hκh.le hu)
  have hp : 0 < ‖psi0 u‖ ^ 2 := pow_pos (norm_pos_iff.mpr hψ) 2
  have e : wF (cZ V s 0) (ν, 1 / h) (u, x, 0) / psi0 u ^ 2 - 1
      = (∑' k, WT (cZ V s 0) (ν, 1 / h) k u * eK k (x, 0)) / psi0 u ^ 2 := by
    unfold wF
    field_simp
    ring
  rw [e, norm_div, norm_pow, div_le_iff₀ hp, mul_comm]
  unfold nrmS
  refine tsum_of_norm_bounded (hσs.hasSum.mul_left (‖psi0 u‖ ^ 2)) fun k => ?_
  rw [norm_mul]
  calc _ ≤ (‖psi0 u‖ ^ 2 * σ k) * wtS 1 k := mul_le_mul (hσb k u hu)
        (norm_eK_le (⟨hx, by simp⟩ : ((x, 0) : ℂ × ℂ) ∈ polyStrip 1) k) (norm_nonneg _)
        ((norm_nonneg _).trans (hσb k u hu))
    _ = _ := by ring

/-- **The homoclinic trajectory in complex time** for the background `1 + s V(x)`. -/
theorem fam_curve (hV : V.Slow) (hκh : 0 < κ * h) (hκh1 : κ * h ≤ 1 / 2) (hν : |ν| ≤ 1 / 4)
    (hIs : IsSol (KMf (TrigPoly.cos 1) V 0 s) (ν, 1 / h) (Dloc 1 ∪ Dout 2 κ h) 1 (nrmS 1 S)
      (nrmS 1 S') (TF (cZ V s 0) (ν, 1 / h)))
    (hwF : ∀ p ∈ (Dloc 1 ∪ Dout 2 κ h) ×ˢ polyStrip 1,
      dirD (1, 0, 0) (TF (cZ V s 0) (ν, 1 / h)) p = wF (cZ V s 0) (ν, 1 / h) p)
    (hσ0 : ∀ k, 0 ≤ σ k) (hσs : Summable fun k => wtS 1 k * σ k)
    (hσb : ∀ k, ∀ u ∈ Dloc 1 ∪ Dout 2 κ h, ‖WT (cZ V s 0) (ν, 1 / h) k u‖ ≤ ‖psi0 u‖ ^ 2 * σ k)
    (hεκ : 4 * nrmS 1 σ ≤ κ * h) :
    ∃ U : ℝ → ℂ,
      IsHomCurve (cZ V s 0) (ν, 1 / h) (Dloc 1 ∪ Dout 2 κ h) (aSing - 2 * (κ * h)) U := by
  have hz : |(0 : ℂ).im| < 1 := by simp
  have hN0 : 0 ≤ nrmS 1 σ := nrmS_nonneg hσ0
  obtain ⟨U, hU0, hU⟩ := hom_curve hκh hκh1 hIs (KMf_neg _ _ _ _) (fun p hp => by
    have h1 := hasDerivAt_dirZ (F := TF (cZ V s 0) (ν, 1 / h)) (u := p.1) (θ := p.2.1) (z := p.2.2)
      (hIs.analytic p hp).differentiableAt
    have h2 : (fun θ => TF (cZ V s 0) (ν, 1 / h) (p.1, p.2.1, θ))
        = fun _ => TF (cZ V s 0) (ν, 1 / h) (p.1, p.2.1, 0) :=
      funext fun θ => TF_slow_indep (cZ_supp hV s) _ _ _ _
    rw [h2] at h1
    exact h1.unique (hasDerivAt_const _ _)) hN0 hεκ hν (fun u hu x hx => by
      rw [hwF _ ⟨hu, hx, hz⟩]
      exact bg_le hκh hσs hσb hu hx)
  have hxI : ∀ y ∈ Icc (0 : ℝ) (aSing - 2 * (κ * h)), |((y : ℂ) * I * ν).im| < 1 ∧
      |(-((y : ℂ) * I * ν)).im| < 1 := by
    intro y hy
    have e : ((y : ℂ) * I * ν).im = y * ν := by simp
    rw [Complex.neg_im, abs_neg, e, abs_mul, abs_of_nonneg hy.1]
    have h1 : y ≤ 2 := by linarith [hy.2, aSing_lt_two]
    have h2 : y * |ν| ≤ 2 * (1 / 4) := mul_le_mul h1 hν (abs_nonneg _) (by norm_num)
    exact ⟨by linarith, by linarith⟩
  refine ⟨U, hU0, fun y hy => ⟨(hU y hy).1, (hU y hy).2.1⟩, fun y hy => ?_, fun y hy => ?_,
    fun y hy => ?_⟩
  · obtain ⟨m1, -, hd, -⟩ := hU y hy
    rwa [hwF _ ⟨m1, (hxI y hy).1, hz⟩] at hd
  · obtain ⟨m1, m2, -, h1⟩ := hU y hy
    rwa [hwF _ ⟨m2, (hxI y hy).2, hz⟩, hwF _ ⟨m1, (hxI y hy).1, hz⟩] at h1
  · have h1 := bg_le (ν := ν) hκh hσs hσb (hU y hy).1 (hxI y hy).1
    have h2 := norm_sub_norm_le (wF (cZ V s 0) (ν, 1 / h) (U y, y * I * ν, 0) / psi0 (U y) ^ 2) 1
    rw [norm_one] at h2
    linarith

/-- One slow harmonic along the trajectory: `e^{-λy} b_k(u) = ψ₀²/2 + O(|λ| |ψ₀|²)`. -/
theorem slow_term_le {C lam y : ℝ} {P g b : ℂ} (hy0 : 0 ≤ y) (hy : y ≤ 2) (hl : |lam| ≤ 1 / 2)
    (hb : b = P / 2 - I * lam * g) (hg : ‖g‖ ≤ ‖P‖ * C) :
    ‖b * eS lam y - P / 2‖ ≤ (2 + 3 * C) * |lam| * ‖P‖ := by
  have hl0 := abs_nonneg lam
  have hx : |-(lam * y)| ≤ 1 := by
    rw [abs_neg, abs_mul, abs_of_nonneg hy0]
    nlinarith
  have hx2 : |-(lam * y)| ≤ 2 * |lam| := by
    rw [abs_neg, abs_mul, abs_of_nonneg hy0]
    nlinarith
  have h3 := Real.abs_exp_sub_one_le hx
  have a1 : ‖eS lam y - 1‖ ≤ 4 * |lam| := by
    unfold eS
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have a2 : ‖eS lam y‖ ≤ 3 := by
    unfold eS
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have := (abs_le.mp h3).2
    linarith
  have e : b * eS lam y - P / 2 = P / 2 * (eS lam y - 1) - I * lam * (g * eS lam y) := by
    rw [hb]
    ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_div, Complex.norm_ofNat, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  have b1 : ‖P‖ / 2 * ‖eS lam y - 1‖ ≤ ‖P‖ / 2 * (4 * |lam|) :=
    mul_le_mul_of_nonneg_left a1 (by positivity)
  have b2 : |lam| * (‖g‖ * ‖eS lam y‖) ≤ |lam| * (‖P‖ * C * 3) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hg a2 (norm_nonneg _) ((norm_nonneg _).trans hg)) hl0
  calc _ ≤ ‖P‖ / 2 * (4 * |lam|) + |lam| * (‖P‖ * C * 3) := add_le_add b1 b2
    _ = _ := by ring

/-- The sum of the coefficients of a polynomial of the slow angle. -/
theorem hasSum_slow (hV : V.Slow) : HasSum (fun l => (V.coeff l : ℂ)) (V.f0 : ℂ) ∧
    Summable (fun l => |V.coeff l|) ∧ ∀ l, V.coeff l ≠ 0 → l.2 = 0 ∧ |(l.1 : ℝ)| ≤ V.deg := by
  have hs : ∀ l, V.coeff l ≠ 0 → l.2 = 0 ∧ |l.1| ≤ (V.deg : ℤ) := by
    intro l hl
    constructor
    · by_contra h
      exact hl (hV l h)
    · by_contra h
      exact hl (V.coeff_eq_zero l (Or.inl (not_le.mp h)))
  obtain ⟨F, hF⟩ : ∃ F : Finset (ℤ × ℤ), F = (Finset.Icc (-(V.deg : ℤ)) V.deg).image
      fun j => (j, (0 : ℤ)) := ⟨_, rfl⟩
  have hF0 : ∀ l ∉ F, V.coeff l = 0 := by
    intro l hl
    by_contra h
    obtain ⟨h1, h2⟩ := hs l h
    refine hl ?_
    rw [hF, Finset.mem_image]
    exact ⟨l.1, Finset.mem_Icc.mpr (abs_le.mp h2), Prod.ext rfl h1.symm⟩
  refine ⟨?_, summable_of_ne_finset_zero (s := F) fun l hl => by rw [hF0 l hl, abs_zero],
    fun l hl => ⟨(hs l hl).1, by exact_mod_cast (hs l hl).2⟩⟩
  have h1 : HasSum (fun l => (V.coeff l : ℂ)) (∑ l ∈ F, (V.coeff l : ℂ)) :=
    hasSum_sum_of_ne_finset_zero fun l hl => by rw [hF0 l hl, Complex.ofReal_zero]
  have h2 : ∑ l ∈ F, (V.coeff l : ℂ) = (V.f0 : ℂ) := by
    rw [hF, Finset.sum_image fun a _ b _ hab => (Prod.ext_iff.mp hab).1]
    unfold TrigPoly2.f0
    push_cast
    rfl
  rwa [h2] at h1

/-- **The background along the trajectory**: `∂_u T/ψ₀² = 1 + s V(0)/2 + O(|s||ν| + ‖σ‖²)`. -/
theorem bg_sharp (hV : V.Slow) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {κ h ν : ℝ} {s : ℂ} {S S' σ : ℤ × ℤ → ℝ}, 0 < h →
    0 < κ * h → κ * h ≤ 1 → |ν| ≤ 1 / 4 → V.deg * |ν| ≤ 1 / 2 →
    Modes (cZ V s 0) (ν, 1 / h) (Dloc 1 ∪ Dout 2 κ h) 1 S S' → (∀ k, 0 ≤ σ k) →
    Summable (fun k => wtS 1 k * σ k) →
    (∀ k, ∀ u ∈ Dloc 1 ∪ Dout 2 κ h, ‖WT (cZ V s 0) (ν, 1 / h) k u‖ ≤ ‖psi0 u‖ ^ 2 * σ k) →
    ∀ u ∈ Dloc 1 ∪ Dout 2 κ h, ∀ y : ℝ, 0 ≤ y → y ≤ 2 →
      ‖wF (cZ V s 0) (ν, 1 / h) (u, y * I * ν, 0) / psi0 u ^ 2 - (1 + s * V.f0 / 2)‖
        ≤ C * (‖s‖ * |ν| + nrmS 1 σ ^ 2) := by
  obtain ⟨C, hC, hpsi⟩ := psi_bounds one_pos one_lt_two
  have hC0 : 0 ≤ C := by linarith
  obtain ⟨hVs, hVa, hVk⟩ := hasSum_slow hV
  obtain ⟨N₁, hN₁⟩ : ∃ N, N = ∑' l, |V.coeff l| := ⟨_, rfl⟩
  have hN₁0 : 0 ≤ N₁ := hN₁ ▸ tsum_nonneg fun l => abs_nonneg _
  refine ⟨(2 + 3 * C) * V.deg * N₁ + C, by positivity,
    fun {κ h ν s S S' σ} hh hκh hκh1 hν hνd H hσ0 hσs hσb u hu y hy0 hy => ?_⟩
  have hψ' : ∀ v ∈ Dloc 1 ∪ Dout 2 κ h, 0 < ‖psi0 v‖ ^ 2 := fun v hv =>
    pow_pos (norm_pos_iff.mpr (div_ne_zero two_ne_zero
      (cosh_ne_zero_of_D zero_le_one hκh.le hv))) 2
  have hp := hψ' u hu
  have hψ : psi0 u ≠ 0 := fun h0 => by rw [h0] at hp; simp at hp
  obtain ⟨ω, hω⟩ : ∃ ω : ℝ × ℝ, ω = (ν, 1 / h) := ⟨_, rfl⟩
  rw [← hω] at H hσb ⊢
  obtain ⟨hconv, hcs, hcn⟩ := weighted_conv_le zero_le_one hσ0 hσ0 hσs hσs
  have hx : |((y : ℂ) * I * ν).im| < 1 := by
    have e : ((y : ℂ) * I * ν).im = y * ν := by simp
    rw [e, abs_mul, abs_of_nonneg hy0]
    have h2 : y * |ν| ≤ 2 * (1 / 4) := mul_le_mul hy hν (abs_nonneg _) (by norm_num)
    linarith
  have hα : (((y : ℂ) * I * ν, 0) : ℂ × ℂ) ∈ polyStrip 1 := ⟨hx, by simp⟩
  -- the quadratic term
  have hN : ∀ l, ∀ v ∈ Dloc 1 ∪ Dout 2 κ h,
      ‖NT (cZ V s 0) ω l v‖ ≤ ‖psi0 v‖ ^ 2 * (1 / 2 * convS σ σ l) := by
    intro l v hv
    have hpv := hψ' v hv
    unfold NT
    rw [norm_div, norm_mul, norm_pow, Complex.norm_ofNat, div_le_iff₀ (by positivity)]
    have h1 : ‖∑' m, WT (cZ V s 0) ω m v * WT (cZ V s 0) ω (l - m) v‖
        ≤ ‖psi0 v‖ ^ 2 * ‖psi0 v‖ ^ 2 * convS σ σ l := by
      unfold convS
      rw [← tsum_mul_left]
      refine tsum_of_norm_bounded ((hconv l).mul_left (‖psi0 v‖ ^ 2 * ‖psi0 v‖ ^ 2)).hasSum
        fun m => ?_
      rw [norm_mul]
      calc _ ≤ (‖psi0 v‖ ^ 2 * σ m) * (‖psi0 v‖ ^ 2 * σ (l - m)) :=
            mul_le_mul (hσb m v hv) (hσb (l - m) v hv) (norm_nonneg _)
              (mul_nonneg hpv.le (hσ0 m))
        _ = _ := by ring
    refine h1.trans (le_of_eq ?_)
    ring
  have hc0 : ∀ l, 0 ≤ convS σ σ l := fun l =>
    tsum_nonneg fun m => mul_nonneg (hσ0 m) (hσ0 (l - m))
  have hB : ∀ l, ‖Blam (lamK ω l) (NT (cZ V s 0) ω l) u‖
      ≤ ‖psi0 u‖ ^ 2 * (C * (1 / 2 * convS σ σ l)) := fun l =>
    (hpsi κ h hh hκh (lamK ω l) (NT (cZ V s 0) ω l) (1 / 2 * convS σ σ l)
      (by have := hc0 l; positivity) (hN l) u hu).1
  -- the first approximation
  obtain ⟨a, ha⟩ : ∃ a : ℤ × ℤ → ℂ, a = fun l =>
    s * V.coeff l * bA ω l u * eK l ((y : ℂ) * I * ν, 0) := ⟨_, rfl⟩
  have hterm : ∀ l, WT (cZ V s 0) ω l u * eK l ((y : ℂ) * I * ν, 0)
      = a l - Blam (lamK ω l) (NT (cZ V s 0) ω l) u * eK l ((y : ℂ) * I * ν, 0) := fun l => by
    have e1 : cZ V s 0 l = s * V.coeff l := by
      unfold cZ cMf
      simp
    rw [WT_eq_Blam H l hu, ha, e1]
    unfold bA
    ring
  have hAC : ∀ v ∈ Dloc 1 ∪ Dout 2 κ h, ‖AC 1 v‖ ≤ ‖psi0 v‖ ^ 2 * 1 := fun v _ => by
    rw [AC_one, norm_div, norm_pow, Complex.norm_ofNat, mul_one]
    have : 0 ≤ ‖psi0 v‖ ^ 2 := by positivity
    linarith
  have hg : ∀ k, ‖gA ω k u‖ ≤ ‖psi0 u ^ 2‖ * C := fun k => by
    have := (hpsi κ h hh hκh (lamK ω k) (AC 1) 1 zero_le_one hAC u hu).2.1
    rwa [mul_one, ← norm_pow] at this
  have hterm2 : ∀ l, ‖a l - psi0 u ^ 2 * s / 2 * V.coeff l‖
      ≤ ‖s‖ * ((2 + 3 * C) * (V.deg * |ν|) * ‖psi0 u ^ 2‖) * |V.coeff l| := by
    intro l
    have e1 : a l - psi0 u ^ 2 * s / 2 * V.coeff l
        = s * V.coeff l * (bA ω l u * eK l ((y : ℂ) * I * ν, 0) - psi0 u ^ 2 / 2) := by
      rw [ha]
      ring
    rw [e1, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rcases eq_or_ne (V.coeff l) 0 with h0 | h0
    · rw [h0, abs_zero, mul_zero, zero_mul, mul_zero]
    · obtain ⟨hl2, hl1⟩ := hVk l h0
      have e2 : eK l ((y : ℂ) * I * ν, 0) = eS (lamK ω l) y := by
        have h1 := (eK_slow (ω := ω) hl2 y).1
        rw [hω] at h1 ⊢
        exact h1
      have hlam : |lamK ω l| ≤ V.deg * |ν| := by
        have h1 : lamK ω l = l.1 * ν := by
          unfold lamK
          rw [hl2, hω]
          simp
        rw [h1, abs_mul]
        exact mul_le_mul_of_nonneg_right hl1 (abs_nonneg _)
      have h1 := slow_term_le hy0 hy (hlam.trans hνd) (bA_eq ω l u) (hg l)
      rw [e2]
      have h2 : ‖bA ω l u * eS (lamK ω l) y - psi0 u ^ 2 / 2‖
          ≤ (2 + 3 * C) * (V.deg * |ν|) * ‖psi0 u ^ 2‖ := by
        refine h1.trans ?_
        gcongr
      calc _ ≤ ‖s‖ * |V.coeff l| * ((2 + 3 * C) * (V.deg * |ν|) * ‖psi0 u ^ 2‖) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by ring
  have hds := Summable.of_norm_bounded (hVa.mul_left _) hterm2
  have hdn := tsum_of_norm_bounded (hVa.hasSum.mul_left _) hterm2
  have hbs := hVs.mul_left (psi0 u ^ 2 * s / 2)
  have has : Summable a := (hds.add hbs.summable).congr fun l => sub_add_cancel _ _
  rw [has.tsum_sub hbs.summable, hbs.tsum_eq, ← hN₁] at hdn
  have hrb : ∀ l, ‖Blam (lamK ω l) (NT (cZ V s 0) ω l) u * eK l ((y : ℂ) * I * ν, 0)‖
      ≤ ‖psi0 u‖ ^ 2 * C / 2 * (wtS 1 l * ∑' m, σ m * σ (l - m)) := fun l => by
    rw [norm_mul]
    calc _ ≤ (‖psi0 u‖ ^ 2 * (C * (1 / 2 * convS σ σ l))) * wtS 1 l :=
          mul_le_mul (hB l) (norm_eK_le hα l) (norm_nonneg _) ((norm_nonneg _).trans (hB l))
      _ = _ := by unfold convS; ring
  have hrs := Summable.of_norm_bounded (hcs.mul_left (‖psi0 u‖ ^ 2 * C / 2)) hrb
  have hrn := tsum_of_norm_bounded ((hcs.hasSum.mul_left (‖psi0 u‖ ^ 2 * C / 2))) hrb
  obtain ⟨R, hR⟩ : ∃ R, R = ∑' l, Blam (lamK ω l) (NT (cZ V s 0) ω l) u
    * eK l ((y : ℂ) * I * ν, 0) := ⟨_, rfl⟩
  rw [← hR] at hrn
  have hQ : ∑' l, WT (cZ V s 0) ω l u * eK l ((y : ℂ) * I * ν, 0) = ∑' l, a l - R := by
    rw [tsum_congr hterm, has.tsum_sub hrs, hR]
  obtain ⟨A, hA⟩ : ∃ A, A = ∑' l, a l := ⟨_, rfl⟩
  rw [← hA] at hdn hQ
  have hfin : wF (cZ V s 0) ω (u, y * I * ν, 0) / psi0 u ^ 2 - (1 + s * V.f0 / 2)
      = (A - psi0 u ^ 2 * s / 2 * V.f0) / psi0 u ^ 2 - R / psi0 u ^ 2 := by
    unfold wF
    simp only
    rw [hQ]
    field_simp
    ring
  rw [hfin]
  have b1 : ‖(A - psi0 u ^ 2 * s / 2 * V.f0) / psi0 u ^ 2‖
      ≤ (2 + 3 * C) * V.deg * N₁ * (‖s‖ * |ν|) := by
    have hp' : 0 < ‖psi0 u ^ 2‖ := by rwa [norm_pow]
    rw [norm_div, div_le_iff₀ hp']
    refine hdn.trans (le_of_eq ?_)
    ring
  have hN0 : 0 ≤ nrmS 1 σ := nrmS_nonneg hσ0
  have b2 : ‖R / psi0 u ^ 2‖ ≤ C * nrmS 1 σ ^ 2 := by
    rw [norm_div, norm_pow, div_le_iff₀ hp]
    refine hrn.trans ?_
    have h1 : ∑' l, wtS 1 l * ∑' m, σ m * σ (l - m) ≤ nrmS 1 σ * nrmS 1 σ := hcn
    calc _ ≤ ‖psi0 u‖ ^ 2 * C / 2 * (nrmS 1 σ * nrmS 1 σ) := by gcongr
      _ = C * nrmS 1 σ ^ 2 * ‖psi0 u‖ ^ 2 / 2 := by ring
      _ ≤ _ := by
          have : 0 ≤ C * nrmS 1 σ ^ 2 * ‖psi0 u‖ ^ 2 := by positivity
          linarith
  refine (norm_sub_le _ _).trans ((add_le_add b1 b2).trans ?_)
  have h1 : 0 ≤ C * (‖s‖ * |ν|) := by positivity
  have h2 : 0 ≤ (2 + 3 * C) * V.deg * N₁ * nrmS 1 σ ^ 2 := by positivity
  calc _ ≤ (2 + 3 * C) * V.deg * N₁ * (‖s‖ * |ν|) + C * nrmS 1 σ ^ 2 + (C * (‖s‖ * |ν|)
        + (2 + 3 * C) * V.deg * N₁ * nrmS 1 σ ^ 2) := by linarith
    _ = _ := by ring

/-- `U(y) = iy (1 + s V(0)/2) + O(B y)`. -/
theorem curve_asymp {Y B : ℝ} {U : ℝ → ℂ}
    (hU : IsHomCurve (cZ V s 0) (ν, 1 / h) (Dloc 1 ∪ Dout 2 κ h) Y U)
    (hB : ∀ y ∈ Icc (0 : ℝ) Y,
      ‖wF (cZ V s 0) (ν, 1 / h) (U y, y * I * ν, 0) / psi0 (U y) ^ 2 - (1 + s * V.f0 / 2)‖ ≤ B)
    {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) Y) : ‖U y - y * I * (1 + s * V.f0 / 2)‖ ≤ B * y := by
  have hsub : Icc (0 : ℝ) y ⊆ Icc 0 Y := Icc_subset_Icc le_rfl hy.2
  have hd : ∀ t ∈ Icc (0 : ℝ) y, HasDerivWithinAt (fun t : ℝ => U t - t * I * (1 + s * V.f0 / 2))
      (I * (wF (cZ V s 0) (ν, 1 / h) (U t, t * I * ν, 0) / psi0 (U t) ^ 2 - (1 + s * V.f0 / 2)))
      (Icc 0 y) t := by
    intro t ht
    have h1 := hU.deriv t (hsub ht)
    have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * I * (1 + s * V.f0 / 2))
        (1 * I * (1 + s * V.f0 / 2)) t :=
      ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I).mul_const _
    refine ((h1.sub h2).congr_deriv ?_).hasDerivWithinAt
    ring
  have h1 := (convex_Icc (0 : ℝ) y).norm_image_sub_le_of_norm_hasDerivWithin_le (C := B) hd
    (fun t ht => by
      rw [norm_mul, Complex.norm_I, one_mul]
      exact hB t (hsub ht)) (left_mem_Icc.mpr hy.1) (right_mem_Icc.mpr hy.1)
  rw [hU.zero, Complex.ofReal_zero, zero_mul, zero_mul, sub_zero, sub_zero, sub_zero,
    Real.norm_of_nonneg hy.1] at h1
  exact h1

/-- `e^{iU/h} (g_{0,1}(U) + g_{0,-1}(-U))` is constant along the trajectory. -/
theorem gA_curve {Y : ℝ} {U : ℝ → ℂ} (hκh : 0 < κ * h)
    (hU : IsHomCurve (cZ V s 0) (ν, 1 / h) (Dloc 1 ∪ Dout 2 κ h) Y U) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) Y) :
    cexp (I * ((1 / h : ℝ) : ℂ) * U y)
        * (gA (ν, 1 / h) (0, 1) (U y) + gA (ν, 1 / h) (0, -1) (-U y))
      = gA (ν, 1 / h) (0, 1) 0 + gA (ν, 1 / h) (0, -1) 0 := by
  obtain ⟨CG, -, hG⟩ := Glam_props one_pos one_lt_two
  have hAd : DifferentiableOn ℂ (AC 1) (Dloc 1 ∪ Dout 2 κ h) :=
    AC_differentiableOn one_pos hκh.le 1
  have hAb : ∀ s ∈ Dloc 1 ∪ Dout 2 κ h, ‖AC 1 s‖ ≤ mWeight s * 1 := fun s _ => by
    have := norm_AC_le 1 s
    rwa [norm_one] at this
  have l01 : lamK (ν, 1 / h) (0, 1) = 1 / h := by simp [lamK]
  have n3 : (-(0, 1) : ℤ × ℤ) = (0, -1) := by simp
  have hsub : Icc (0 : ℝ) y ⊆ Icc 0 Y := Icc_subset_Icc le_rfl hy.2
  have hd : ∀ t ∈ Icc (0 : ℝ) y, HasDerivWithinAt (fun t : ℝ =>
      cexp (I * ((1 / h : ℝ) : ℂ) * U t)
        * (gA (ν, 1 / h) (0, 1) (U t) + gA (ν, 1 / h) (0, -1) (-U t))) 0 (Icc 0 y) t := by
    intro t ht
    obtain ⟨m1, m2⟩ := hU.mem t (hsub ht)
    have h1 := hU.deriv t (hsub ht)
    obtain ⟨X, hX⟩ : ∃ X, X = I * (wF (cZ V s 0) (ν, 1 / h) (U t, t * I * (ν, 1 / h).1, 0)
      / psi0 (U t) ^ 2) := ⟨_, rfl⟩
    rw [← hX] at h1
    have g1 : HasDerivAt (gA (ν, 1 / h) (0, 1)) (bA (ν, 1 / h) (0, 1) (U t)) (U t) :=
      (hG κ h hκh _ (AC 1) 1 zero_le_one hAd hAb _ m1).1
    have g2 : HasDerivAt (gA (ν, 1 / h) (0, -1)) (bA (ν, 1 / h) (0, -1) (-U t)) (-U t) :=
      (hG κ h hκh _ (AC 1) 1 zero_le_one hAd hAb _ m2).1
    have h2 := (g1.comp t h1).add (g2.comp t h1.neg)
    have h3 := (h1.const_mul (I * ((1 / h : ℝ) : ℂ))).cexp
    refine ((h3.mul h2).congr_deriv ?_).hasDerivWithinAt
    have h4 := bA_rel (ν, 1 / h) (0, 1) (U t)
    rw [n3, l01] at h4
    simp only [Function.comp_apply, Pi.add_apply, Pi.neg_apply]
    rw [h4]
    ring
  have h1 := (convex_Icc (0 : ℝ) y).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
    (fun _ _ => by rw [norm_zero]) (left_mem_Icc.mpr hy.1) (right_mem_Icc.mpr hy.1)
  rw [zero_mul] at h1
  have h2 := sub_eq_zero.mp (norm_le_zero_iff.mp h1)
  rw [hU.zero, mul_zero, Complex.exp_zero, one_mul, neg_zero] at h2
  exact h2

end

/-- For `k₂ = 1` either `|λ_k| ≥ 1/(2h)`, or `|k₁|` is so large that `e^{|k₁|/2} ≤ h e^{|k₁|}`. -/
theorem gain_or {h ν ν₀ : ℝ} {k : ℤ × ℤ} (hk : k.2 = 1) (hh : 0 < h) (_hν₀ : 0 < ν₀)
    (hν : |ν| ≤ ν₀ * h) (hs : 4 * ν₀ * h ≤ 1) :
    1 / (2 * h) ≤ |lamK (ν, 1 / h) k| ∨
      Real.exp (|(k.1 : ℝ)| / 2) ≤ h * Real.exp |(k.1 : ℝ)| := by
  by_cases h1 : 1 / (2 * h) ≤ |lamK (ν, 1 / h) k|
  · exact Or.inl h1
  right
  rw [not_le] at h1
  have e : lamK (ν, 1 / h) k = k.1 * ν + 1 / h := by
    unfold lamK
    rw [hk]
    simp
  rw [e] at h1
  have h2 : 1 / (2 * h) < |(k.1 : ℝ)| * (ν₀ * h) := by
    have h3 := (abs_lt.mp h1).2
    have h4 : -(k.1 * ν) ≤ |(k.1 : ℝ)| * (ν₀ * h) := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hν (abs_nonneg _)
    have h5 : 1 / h = 1 / (2 * h) + 1 / (2 * h) := by field_simp; norm_num
    linarith
  have hK : 0 < |(k.1 : ℝ)| := by
    have h3 : 0 < 1 / (2 * h) := by positivity
    by_contra h4
    have h5 : |(k.1 : ℝ)| = 0 := le_antisymm (not_lt.mp h4) (abs_nonneg _)
    rw [h5, zero_mul] at h2
    linarith
  have h3 : Real.exp (-(|(k.1 : ℝ)| / 2)) ≤ h := by
    refine (exp_neg_le_inv (by positivity)).trans ?_
    rw [inv_div, div_le_iff₀ hK]
    rw [div_lt_iff₀ (by positivity)] at h2
    have h5 : |(k.1 : ℝ)| * (ν₀ * h) * (2 * h) = 4 * ν₀ * h * (h * |(k.1 : ℝ)|) / 2 := by ring
    have h6 : 4 * ν₀ * h * (h * |(k.1 : ℝ)|) ≤ 1 * (h * |(k.1 : ℝ)|) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    linarith
  have h4 : Real.exp (|(k.1 : ℝ)| / 2)
      = Real.exp (-(|(k.1 : ℝ)| / 2)) * Real.exp |(k.1 : ℝ)| := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h4]
  exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le

/-- **The conserved sum at a point of the trajectory**: up to `O(h) e^{-y/h} |ψ₀(U)|² ‖ρ‖` it is
`e^{-y/h} (g_{0,1}(U) + g_{0,-1}(-U))/2`, if `|n_k| ≤ |ψ₀|² ρ_k`. -/
theorem nC_sum_le (V : TrigPoly2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {κ h ν ν₀ y : ℝ} {s : ℂ} {S S' ρ : ℤ × ℤ → ℝ} {U : ℝ → ℂ},
    0 < h → 0 < κ * h → |ν| ≤ 1 / 4 → 0 < ν₀ → |ν| ≤ ν₀ * h → 4 * ν₀ * h ≤ 1 →
    VarFam (cZ V s) vTh (ν, 1 / h) (Dloc 1 ∪ Dout 2 κ h) S S' → (∀ k, 0 ≤ ρ k) →
    Summable (fun k => wtS 1 k * ρ k) →
    (∀ k, ∀ u ∈ Dloc 1 ∪ Dout 2 κ h, ‖nV (cZ V s) (ν, 1 / h) k u‖ ≤ ‖psi0 u‖ ^ 2 * ρ k) →
    0 ≤ y → y ≤ 2 → U y ∈ Dloc 1 ∪ Dout 2 κ h → -U y ∈ Dloc 1 ∪ Dout 2 κ h →
    ‖∑' k, nC (cZ V s) (ν, 1 / h) U k y - 1 / 2 * eS (1 / h) y
        * (gA (ν, 1 / h) (0, 1) (U y) + gA (ν, 1 / h) (0, -1) (-U y))‖
      ≤ C * Real.exp (-(1 / h * y)) * h * ‖psi0 (U y)‖ ^ 2 * nrmS 1 ρ := by
  obtain ⟨C, hC, hpsi⟩ := psi_bounds one_pos one_lt_two
  have hC0 : 0 ≤ C := by linarith
  refine ⟨2 * C, by positivity, fun {κ h ν ν₀ y s S S' ρ U} hh hκh hν4 hν₀ hν hs H hρ0 hρs hρ
    hy0 hy m1 m2 => ?_⟩
  obtain ⟨ω, hω⟩ : ∃ ω : ℝ × ℝ, ω = (ν, 1 / h) := ⟨_, rfl⟩
  have hω2 : (0 : ℝ) ≤ ω.2 := by rw [hω]; positivity
  have hω1 : |ω.1| ≤ 1 / 4 := by rw [hω]; exact hν4
  have hsum := (hasSum_wt_symm hρs)
  obtain ⟨mn, hmn⟩ : ∃ mn : ℤ × ℤ → ℂ, mn = fun k : ℤ × ℤ => if k.2 = 1 then
    eS (lamK ω k) y * (vTh k * (gA ω k (U y) + gA ω (-k) (-U y))) else 0 := ⟨_, rfl⟩
  have hp : ‖psi0 (-U y)‖ ^ 2 = ‖psi0 (U y)‖ ^ 2 := by rw [psi0_neg]
  -- the bound of the correction
  have herr : ∀ k, ‖nC (cZ V s) ω U k y - mn k‖ ≤ C * Real.exp (-(1 / h * y)) * h
      * ‖psi0 (U y)‖ ^ 2 * (wtS 1 k * (ρ k + ρ (-k))) := by
    intro k
    rw [hmn]
    unfold nC
    simp only
    split_ifs with hk
    · obtain ⟨a1, -⟩ := H.tV_eq_Glam hκh k m1
      obtain ⟨a2, -⟩ := H.tV_eq_Glam hκh (-k) m2
      rw [← hω] at a1 a2
      rw [vTh_neg] at a2
      rw [a1, a2]
      have e : eS (lamK ω k) y * (vTh k * gA ω k (U y)
            - Glam (lamK ω k) (nV (cZ V s) ω k) (U y)
          + (vTh k * gA ω (-k) (-U y) - Glam (lamK ω (-k)) (nV (cZ V s) ω (-k)) (-U y)))
          - eS (lamK ω k) y * (vTh k * (gA ω k (U y) + gA ω (-k) (-U y)))
          = -(eS (lamK ω k) y * (Glam (lamK ω k) (nV (cZ V s) ω k) (U y)
            + Glam (lamK ω (-k)) (nV (cZ V s) ω (-k)) (-U y))) := by ring
      rw [e, norm_neg, norm_mul]
      rw [← hω] at hρ
      obtain ⟨-, b1, c1⟩ := hpsi κ h hh hκh (lamK ω k) (nV (cZ V s) ω k) (ρ k) (hρ0 k) (hρ k) _ m1
      obtain ⟨-, b2, c2⟩ := hpsi κ h hh hκh (lamK ω (-k)) (nV (cZ V s) ω (-k)) (ρ (-k)) (hρ0 (-k))
        (hρ (-k)) _ m2
      rw [hp] at b2 c2
      rw [lamK_neg, abs_neg, ← lamK_neg] at c2
      obtain ⟨n1, -⟩ := norm_eS_le hk hω2 hω1 hy0 hy
      have e2 : Real.exp (|(k.1 : ℝ)| / 2 - ω.2 * y)
          = Real.exp (|(k.1 : ℝ)| / 2) * Real.exp (-(1 / h * y)) := by
        rw [← Real.exp_add, hω]
        congr 1
      rw [e2] at n1
      have hw : Real.exp |(k.1 : ℝ)| ≤ wtS 1 k := by
        unfold wtS kabs
        apply Real.exp_le_exp.mpr
        have := abs_nonneg (k.2 : ℝ)
        linarith
      have hP0 : 0 ≤ ‖psi0 (U y)‖ ^ 2 := by positivity
      have hρ2 : 0 ≤ ρ k + ρ (-k) := add_nonneg (hρ0 k) (hρ0 (-k))
      have hE := Real.exp_pos (-(1 / h * y))
      have hg := gain_or hk hh hν₀ hν hs
      rw [← hω] at hg
      rcases hg with hg | hg
      · have h1 := (norm_add_le _ _).trans (add_le_add (c1 hg) (c2 hg))
        have h2 : Real.exp (|(k.1 : ℝ)| / 2) ≤ wtS 1 k := by
          refine le_trans (Real.exp_le_exp.mpr ?_) hw
          linarith [abs_nonneg (k.1 : ℝ)]
        calc _ ≤ (Real.exp (|(k.1 : ℝ)| / 2) * Real.exp (-(1 / h * y)))
              * (‖psi0 (U y)‖ ^ 2 * (C * h * ρ k) + ‖psi0 (U y)‖ ^ 2 * (C * h * ρ (-k))) :=
              mul_le_mul n1 h1 (norm_nonneg _) (by positivity)
          _ = Real.exp (|(k.1 : ℝ)| / 2) * (C * Real.exp (-(1 / h * y)) * h * ‖psi0 (U y)‖ ^ 2
              * (ρ k + ρ (-k))) := by ring
          _ ≤ wtS 1 k * (C * Real.exp (-(1 / h * y)) * h * ‖psi0 (U y)‖ ^ 2
              * (ρ k + ρ (-k))) := mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = _ := by ring
      · have h1 := (norm_add_le _ _).trans (add_le_add b1 b2)
        calc _ ≤ (Real.exp (|(k.1 : ℝ)| / 2) * Real.exp (-(1 / h * y)))
              * (‖psi0 (U y)‖ ^ 2 * (C * ρ k) + ‖psi0 (U y)‖ ^ 2 * (C * ρ (-k))) :=
              mul_le_mul n1 h1 (norm_nonneg _) (by positivity)
          _ = Real.exp (|(k.1 : ℝ)| / 2) * (C * Real.exp (-(1 / h * y)) * ‖psi0 (U y)‖ ^ 2
              * (ρ k + ρ (-k))) := by ring
          _ ≤ (h * wtS 1 k) * (C * Real.exp (-(1 / h * y)) * ‖psi0 (U y)‖ ^ 2
              * (ρ k + ρ (-k))) :=
              mul_le_mul_of_nonneg_right (hg.trans (mul_le_mul_of_nonneg_left hw hh.le))
                (by positivity)
          _ = _ := by ring
    · rw [sub_zero, norm_zero]
      have h1 := mul_nonneg (wtS_pos 1 k).le (add_nonneg (hρ0 k) (hρ0 (-k)))
      have h2 := Real.exp_pos (-(1 / h * y))
      positivity
  have hes := Summable.of_norm_bounded (hsum.summable.mul_left _) herr
  have hen := tsum_of_norm_bounded (hsum.mul_left (C * Real.exp (-(1 / h * y)) * h
    * ‖psi0 (U y)‖ ^ 2)) herr
  -- the main term
  have hm0 : ∀ k, k ≠ (0, 1) → mn k = 0 := by
    intro k hk1
    rw [hmn]
    simp only
    split_ifs with hk
    · have h2 : k ≠ (0, -1) := fun h3 => by rw [h3] at hk; norm_num at hk
      rw [vTh_eq_zero hk1 h2]
      ring
    · rfl
  have hms : Summable mn := summable_of_ne_finset_zero (s := {(0, 1)}) fun k hk => hm0 k (by
    simpa using hk)
  have hmsum : ∑' k, mn k = 1 / 2 * eS (1 / h) y * (gA ω (0, 1) (U y) + gA ω (0, -1) (-U y)) := by
    have l01 : lamK ω (0, 1) = 1 / h := by rw [hω]; simp [lamK]
    have n3 : (-(0, 1) : ℤ × ℤ) = (0, -1) := by simp
    have e1 : mn (0, 1) = eS (lamK ω (0, 1)) y
        * (vTh (0, 1) * (gA ω (0, 1) (U y) + gA ω (-(0, 1)) (-U y))) := by
      rw [hmn]
      exact ite_eq_left rfl
    rw [tsum_eq_single (0, 1) hm0, e1, l01, n3, vTh_one.1]
    ring
  have hns : Summable fun k => nC (cZ V s) ω U k y := by
    refine (hes.add hms).congr fun k => ?_
    ring
  rw [← hω, ← hmsum, ← hns.tsum_sub hms]
  refine hen.trans (le_of_eq ?_)
  ring

/-- **The derivative of `∂²_θ 𝒟(0, 0)` in `z` at `z = 0`** is `-2` times the conserved sum. -/
theorem hes22_deriv {V : TrigPoly2} {κ h ν Y : ℝ} {s : ℂ} {S S' : ℤ × ℤ → ℝ} {U : ℝ → ℂ}
    (H : VarFam (cZ V s) vTh (ν, 1 / h) (Dloc 1 ∪ Dout 2 κ h) S S')
    (h0D : (0 : ℂ) ∈ Dloc 1 ∪ Dout 2 κ h) (hU : U 0 = 0)
    (ht : ∀ k : ℤ × ℤ, k.2 ≠ 1 → k.2 ≠ -1 → tV (cZ V s) (ν, 1 / h) k 0 = 0) (_hY : 0 ≤ Y) :
    HasDerivAt (fun z => hes22 (Dsym (TF (cZ V s z) (ν, 1 / h)) 0))
      (-2 * ∑' k, nC (cZ V s) (ν, 1 / h) U k 0) 0 := by
  obtain ⟨ω, hω⟩ : ∃ ω : ℝ × ℝ, ω = (ν, 1 / h) := ⟨_, rfl⟩
  rw [← hω] at H ht ⊢
  have H0 := H.modes 0 zero_mem_ball_one
  have hm0 := mWeight_nonneg 0
  obtain ⟨b, hb⟩ : ∃ b : ℤ × ℤ → ℝ, b = fun k => 2 * mWeight 0 * (wtS 1 k * S' k) := ⟨_, rfl⟩
  have hbs : Summable b := by rw [hb]; exact H0.S's.mul_left _
  have hder : ∀ k, ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt
      (fun z => (k.2 : ℂ) ^ 2 * T1T (cZ V s z) ω k 0)
      ((k.2 : ℂ) ^ 2 * deriv (fun z => T1T (cZ V s z) ω k 0) z) z := fun k z hz =>
    (((H.parT k 0 h0D).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).const_mul _
  have hFb : ∀ k, ∀ z ∈ ball (0 : ℂ) 1, ‖(k.2 : ℂ) ^ 2 * T1T (cZ V s z) ω k 0‖ ≤ b k := by
    intro k z hz
    have H1 := H.modes z hz
    rw [norm_mul, hb]
    calc _ ≤ (2 * wtS 1 k) * (mWeight 0 * S' k) :=
          mul_le_mul (norm_quad_le k).1 (H1.bT k 0 h0D) (norm_nonneg _)
            (mul_nonneg zero_le_two (wtS_pos 1 k).le)
      _ = _ := by ring
  obtain ⟨h1, h2⟩ := hasDerivAt_tsum2 (isOpen_ball : IsOpen (ball (0 : ℂ) 1)) hbs hder hFb
    zero_mem_ball_one
  have h3 : (fun z => hes22 (Dsym (TF (cZ V s z) ω) 0)) =ᶠ[𝓝 0]
      fun z => -2 * ∑' k : ℤ × ℤ, (k.2 : ℂ) ^ 2 * T1T (cZ V s z) ω k 0 := by
    filter_upwards [isOpen_ball.mem_nhds zero_mem_ball_one] with z hz
    have H1 := H.modes z hz
    refine (hes_series ?_).2
    refine (H1.S's.mul_left (mWeight 0)).of_nonneg_of_le
      (fun k => mul_nonneg (wtS_pos 1 k).le (norm_nonneg _)) fun k => ?_
    calc _ ≤ wtS 1 k * (mWeight 0 * S' k) :=
          mul_le_mul_of_nonneg_left (H1.bT k 0 h0D) (wtS_pos 1 k).le
      _ = _ := by ring
  refine ((h1.const_mul (-2)).congr_of_eventuallyEq h3).congr_deriv ?_
  congr 1
  -- the reindexing
  obtain ⟨p, hp⟩ : ∃ p : ℤ × ℤ → ℂ, p = fun k => if k.2 = 1 then tV (cZ V s) ω k 0 else 0 :=
    ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℤ × ℤ → ℂ, q = fun k => if k.2 = -1 then tV (cZ V s) ω k 0 else 0 :=
    ⟨_, rfl⟩
  change Summable fun k : ℤ × ℤ => (k.2 : ℂ) ^ 2 * tV (cZ V s) ω k 0 at h2
  change ∑' k : ℤ × ℤ, (k.2 : ℂ) ^ 2 * tV (cZ V s) ω k 0 = _
  have e1 : ∀ k : ℤ × ℤ, (k.2 : ℂ) ^ 2 * tV (cZ V s) ω k 0 = p k + q k := by
    intro k
    rw [hp, hq]
    simp only
    by_cases k1 : k.2 = 1
    · rw [ite_eq_left k1, ite_eq_right (by rw [k1]; norm_num), k1]
      push_cast
      ring
    · by_cases k2 : k.2 = -1
      · rw [ite_eq_right k1, ite_eq_left k2, k2]
        push_cast
        ring
      · rw [ite_eq_right k1, ite_eq_right k2, ht k k1 k2]
        ring
  have hle : ∀ k, ‖p k‖ ≤ ‖(k.2 : ℂ) ^ 2 * tV (cZ V s) ω k 0‖ ∧
      ‖q k‖ ≤ ‖(k.2 : ℂ) ^ 2 * tV (cZ V s) ω k 0‖ := by
    intro k
    rw [hp, hq]
    constructor
    · simp only
      split_ifs with k1
      · rw [k1]
        simp
      · rw [norm_zero]
        exact norm_nonneg _
    · simp only
      split_ifs with k1
      · rw [k1]
        simp
      · rw [norm_zero]
        exact norm_nonneg _
  have hps : Summable p := Summable.of_norm_bounded h2.norm fun k => (hle k).1
  have hqs : Summable q := Summable.of_norm_bounded h2.norm fun k => (hle k).2
  rw [tsum_congr e1, hps.tsum_add hqs, ← (Equiv.neg (ℤ × ℤ)).tsum_eq q]
  have hqs' : Summable fun k => q (Equiv.neg (ℤ × ℤ) k) := (Equiv.neg (ℤ × ℤ)).summable_iff.mpr hqs
  rw [← hps.tsum_add hqs']
  refine tsum_congr fun k => ?_
  rw [hp, hq, Equiv.neg_apply]
  unfold nC
  rw [hU, neg_zero, eS_zero, one_mul]
  simp only [Prod.snd_neg, neg_inj]
  split_ifs
  · rfl
  · ring

/-- The derivatives `t_k` vanish for `k₂ ≠ ±1`. -/
theorem tV_support {V : TrigPoly2} {κ h ν : ℝ} {s : ℂ} {S S' σ β : ℤ × ℤ → ℝ} (hh : 0 < h)
    (hκh : 0 < κ * h)
    (H : VarFam (cZ V s) vTh (ν, 1 / h) (Dloc 1 ∪ Dout 2 κ h) S S')
    (hσ2 : ∀ k : ℤ × ℤ, k.2 ≠ 0 → σ k = 0)
    (hn : ∀ k, ∀ u ∈ Dloc 1 ∪ Dout 2 κ h,
      ‖nV (cZ V s) (ν, 1 / h) k u‖ ≤ ‖psi0 u‖ ^ 2 * convS σ β k)
    (hβ : ∀ k : ℤ × ℤ, k.2 ≠ 1 ∧ k.2 ≠ -1 → β k = 0) {u : ℂ} (hu : u ∈ Dloc 1 ∪ Dout 2 κ h)
    {k : ℤ × ℤ} (h1 : k.2 ≠ 1) (h2 : k.2 ≠ -1) : tV (cZ V s) (ν, 1 / h) k u = 0 := by
  obtain ⟨C, -, hpsi⟩ := psi_bounds one_pos one_lt_two
  have hc : convS σ β k = 0 := by
    unfold convS
    refine (tsum_congr fun l => ?_).trans tsum_zero
    by_cases hl : l.2 = 0
    · have h3 : (k - l).2 = k.2 := by rw [Prod.snd_sub, hl, sub_zero]
      rw [hβ (k - l) (by rw [h3]; exact ⟨h1, h2⟩), mul_zero]
    · rw [hσ2 l hl, zero_mul]
  have h3 := (hpsi κ h hh hκh (lamK (ν, 1 / h) k) (nV (cZ V s) (ν, 1 / h) k) 0 le_rfl
    (fun v hv => by rw [← hc]; exact hn k v hv) u hu).2.1
  rw [mul_zero, mul_zero] at h3
  rw [(H.tV_eq_Glam hκh k hu).1, norm_le_zero_iff.mp h3, vTh_eq_zero, zero_mul, sub_zero]
  · rintro rfl
    exact h1 rfl
  · rintro rfl
    exact h2 rfl

/-- `|ψ₀|² ≤ (2C₃/(κh))²` on `D`. -/
theorem psi_sq_le_end {κ h C₃ : ℝ} {u : ℂ} (hκ : 0 < κ) (hh : 0 < h)
    (hu : u ∈ Dloc 1 ∪ Dout 2 κ h) (hb : 1 + ‖Complex.tanh u‖ ≤ C₃ / (κ * h)) :
    ‖psi0 u‖ ^ 2 ≤ (2 * C₃ / κ) ^ 2 / h ^ 2 := by
  have hc := cosh_ne_zero_of_D zero_le_one (mul_pos hκ hh).le hu
  have hp : 0 < ‖psi0 u‖ := norm_pos_iff.mpr (div_ne_zero two_ne_zero hc)
  obtain ⟨-, b1, -⟩ := mWeight_psi0 hc
  unfold mWeight at b1
  have b3 : ‖psi0 u‖ ≤ 2 * (1 + ‖Complex.tanh u‖) := by
    have h4 : ‖psi0 u‖ ^ 2 * ‖psi0 u‖ ≤ ‖psi0 u‖ ^ 2 * (2 * (1 + ‖Complex.tanh u‖)) := by
      calc _ = 2 * (‖psi0 u‖ ^ 3 / 2) := by ring
        _ ≤ 2 * (‖psi0 u‖ ^ 2 * (1 + ‖Complex.tanh u‖)) := by linarith
        _ = _ := by ring
    exact le_of_mul_le_mul_left h4 (by positivity)
  have b4 : ‖psi0 u‖ ≤ 2 * C₃ / κ / h := by
    refine b3.trans ?_
    calc 2 * (1 + ‖Complex.tanh u‖) ≤ 2 * (C₃ / (κ * h)) := by linarith
      _ = _ := by field_simp
  calc ‖psi0 u‖ ^ 2 ≤ (2 * C₃ / κ / h) ^ 2 := by gcongr
    _ = _ := by rw [div_pow]

/-- `e^{-y/h} = e^{3κ} h L_h` at the point `y = a - 3κh`. -/
theorem exp_end_eq_Lh {κ h y : ℝ} (hh : 0 < h) (hy : y = aSing - 3 * (κ * h)) :
    Real.exp (-(1 / h * y)) = Real.exp (3 * κ) * (h * Lh h) := by
  have e1 : -(1 / h * y) = 3 * κ + -(aSing / h) := by
    rw [hy]
    field_simp
    ring
  rw [e1, Real.exp_add, Lh]
  field_simp

/-- **The derivative of the fast entry `∂²_θ 𝒟(0, 0)` in the amplitude of `cos θ`**, for the
background `1 + s V(x)` with `|s| ≤ c₁h`: it is `-K_f exp[a s V(0)/(2h)] + O(h L_h)`, where `-K_f`
is its value for `s = 0`. -/
theorem fast_deriv {V : TrigPoly2} (hV : V.Slow) {ν₀ : ℝ} (hν₀ : 0 < ν₀) :
    ∃ c₁ C h₁ : ℝ, 0 < c₁ ∧ 0 ≤ C ∧ 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ ν : ℝ, |ν| ≤ ν₀ * h →
      ∀ s : ℂ, ‖s‖ ≤ c₁ * h → ∃ d : ℂ,
        HasDerivAt (fun z => hes22 (Dsym (TF (cZ V s z) (ν, 1 / h)) 0)) d 0 ∧
        ‖d + (gA (ν, 1 / h) (0, 1) 0 + gA (ν, 1 / h) (0, -1) 0)
            * cexp (aSing * (s * V.f0) / (2 * h))‖ ≤ C * h * Lh h := by
  obtain ⟨κ, Cσ, h₁, hκ, hCσ, hh₁, hfam⟩ := fam_facts hV
  obtain ⟨Cv, hCv, hpsiV⟩ := VarFam.psi
  obtain ⟨Cb, hCb, hsharp⟩ := bg_sharp hV
  obtain ⟨Cn, hCn, hsum⟩ := nC_sum_le V
  obtain ⟨Cs, h₂, hCs, hh₂, hsec⟩ := explicit_second hν₀.le
  obtain ⟨C₃, hC₃, hm3⟩ := weight_m3 one_pos one_lt_two
  obtain ⟨Vn, hVn⟩ : ∃ Vn, Vn = nrmS 1 (fun k => ‖vTh k‖) := ⟨_, rfl⟩
  have hVn0 : 0 ≤ Vn := hVn ▸ nrmS_nonneg fun k => norm_nonneg _
  have hκ0 : 0 < κ := by linarith
  have hCv0 : 0 < Cv := by linarith
  have ha := three_half_lt_aSing
  have ha2 := aSing_lt_two
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = min (1 / 4) (κ / (4 * Cσ)) := ⟨_, rfl⟩
  have hc₁0 : 0 < c₁ := by rw [hc₁]; positivity
  have hc₁a : c₁ ≤ 1 / 4 := hc₁ ▸ min_le_left _ _
  have hc₁b : 4 * (Cσ * c₁) ≤ κ := by
    have h3 : c₁ ≤ κ / (4 * Cσ) := hc₁ ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h3
    linarith
  obtain ⟨CB, hCB⟩ : ∃ x, x = Cb * (c₁ * ν₀ + (Cσ * c₁) ^ 2) := ⟨_, rfl⟩
  have hCB0 : 0 ≤ CB := by rw [hCB]; positivity
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = c₁ * |V.f0| := ⟨_, rfl⟩
  have hc₂0 : 0 ≤ c₂ := by rw [hc₂]; positivity
  obtain ⟨Cη, hCη⟩ : ∃ x, x = 3 * κ / 2 * c₂ + 2 * CB := ⟨_, rfl⟩
  have hCη0 : 0 ≤ Cη := by rw [hCη]; positivity
  obtain ⟨C₄, hC₄⟩ : ∃ x, x = 2 * Cn * Real.exp (3 * κ) * (2 * C₃ / κ) ^ 2
      * (Cσ * c₁ * (2 * Cv * Vn)) := ⟨_, rfl⟩
  have hC₄0 : 0 ≤ C₄ := by rw [hC₄]; positivity
  obtain ⟨h₃, hh₃, hsm⟩ := exists_threshold ((eventually_mul_le (4 * ν₀) one_pos).and
    ((eventually_mul_le (Cv * (Cσ * c₁)) (by norm_num : (0 : ℝ) < 1 / 2)).and
      ((eventually_mul_le Cη one_pos).and
        (eventually_mul_le (V.deg * ν₀) (by norm_num : (0 : ℝ) < 1 / 2)))))
  refine ⟨c₁, C₄ + Cs * (Real.exp c₂ * (2 * Cη)), min h₁ (min h₂ h₃), hc₁0, by positivity,
    by positivity, fun h hh hlt ν hν s hs => ?_⟩
  simp only [lt_min_iff] at hlt
  obtain ⟨l1, l2, l3⟩ := hlt
  obtain ⟨s1, s2, s3, s4⟩ := hsm h hh l3
  have hνd : V.deg * |ν| ≤ 1 / 2 := by
    calc V.deg * |ν| ≤ V.deg * (ν₀ * h) := by gcongr
      _ = V.deg * ν₀ * h := by ring
      _ ≤ 1 / 2 := s4
  obtain ⟨hκh1, hh1, hfam⟩ := hfam h hh l1
  have hκh : 0 < κ * h := by positivity
  have hν4 : |ν| ≤ 1 / 4 := by linarith
  have hsh : ‖s‖ < h / 2 := by
    calc ‖s‖ ≤ c₁ * h := hs
      _ ≤ 1 / 4 * h := by gcongr
      _ < h / 2 := by linarith
  obtain ⟨S, S', σ, HV, hIs, hwF, hσ0, hσs, hσn, hσb, hσ2⟩ := hfam ν s hsh
  have hN0 : 0 ≤ nrmS 1 σ := nrmS_nonneg hσ0
  have hσn' : nrmS 1 σ ≤ Cσ * c₁ * h := by
    calc nrmS 1 σ ≤ Cσ * ‖s‖ := hσn
      _ ≤ Cσ * (c₁ * h) := by gcongr
      _ = _ := by ring
  -- the variation
  obtain ⟨β, hβ0, hβs, hβn, hβb, hβP⟩ := hpsiV HV hh hκh (by linarith) σ hσ0 hσs (by
    calc Cv * nrmS 1 σ ≤ Cv * (Cσ * c₁ * h) := by gcongr
      _ = Cv * (Cσ * c₁) * h := by ring
      _ ≤ 1 / 2 := s2) hσb summable_vTh
  rw [← hVn] at hβn
  have hβ2 : ∀ k : ℤ × ℤ, k.2 ≠ 1 ∧ k.2 ≠ -1 → β k = 0 := hβP _ (fun k hk =>
    vTh_eq_zero (fun h3 => hk.1 (by rw [h3])) (fun h3 => hk.2 (by rw [h3]))) fun k l hk hl => by
      have h3 : l.2 = 0 := by
        by_contra h4
        exact hl (hσ2 l h4)
      rw [Prod.snd_sub, h3, sub_zero]
      exact hk
  obtain ⟨-, hρs, hρn⟩ := weighted_conv_le zero_le_one hσ0 hβ0 hσs hβs
  have hρ0 : ∀ k, 0 ≤ convS σ β k := fun k =>
    tsum_nonneg fun l => mul_nonneg (hσ0 l) (hβ0 (k - l))
  -- the trajectory
  obtain ⟨U, hU⟩ := fam_curve hV hκh hκh1 hν4 hIs hwF hσ0 hσs hσb (by
    calc 4 * nrmS 1 σ ≤ 4 * (Cσ * c₁ * h) := by gcongr
      _ = 4 * (Cσ * c₁) * h := by ring
      _ ≤ κ * h := by gcongr)
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, y₀ = aSing - 3 * (κ * h) := ⟨_, rfl⟩
  have hyI : y₀ ∈ Ioo (0 : ℝ) (aSing - 2 * (κ * h)) := ⟨by linarith, by linarith⟩
  have hyIc := Ioo_subset_Icc_self hyI
  have hy2 : y₀ ≤ 2 := by linarith
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) (aSing - 2 * (κ * h)) := ⟨le_rfl, by linarith⟩
  have h0D : (0 : ℂ) ∈ Dloc 1 ∪ Dout 2 κ h := by
    have := (hU.mem 0 h0I).1
    rwa [hU.zero] at this
  obtain ⟨m1, m2⟩ := hU.mem y₀ hyIc
  have hconst := curve_const HV hκh (cZ_supp hV s) vTh_neg (by positivity : (0 : ℝ) ≤ 1 / h) hν4 hU
    (by linarith) hyI
  have hd := hes22_deriv HV h0D hU.zero (fun k k1 k2 => tV_support hh hκh HV hσ2
    (fun k u hu => (hβb k u hu).2) hβ2 h0D k1 k2) h0I.2
  refine ⟨_, hd, ?_⟩
  -- the end point
  have hend := hsum hh hκh hν4 hν₀ hν s1 HV hρ0 hρs (fun k u hu => (hβb k u hu).2) hyI.1.le hy2
    m1 m2
  obtain ⟨hKb, -⟩ := hsec h hh l2 ν hν
  have hG := gA_curve hκh hU hyIc
  have hB := curve_asymp (B := CB * h ^ 2) hU (fun y hy => by
    refine (hsharp hh hκh (by linarith) hν4 hνd (HV.modes 0 zero_mem_ball_one) hσ0 hσs hσb _
      (hU.mem y hy).1 y hy.1 (by linarith [hy.2])).trans ?_
    calc Cb * (‖s‖ * |ν| + nrmS 1 σ ^ 2)
        ≤ Cb * (c₁ * h * (ν₀ * h) + (Cσ * c₁ * h) ^ 2) := by gcongr
      _ = CB * h ^ 2 := by rw [hCB]; ring) hyIc
  rw [hconst]
  obtain ⟨K, hK⟩ : ∃ K, K = gA (ν, 1 / h) (0, 1) 0 + gA (ν, 1 / h) (0, -1) 0 := ⟨_, rfl⟩
  rw [← hK] at hKb hG ⊢
  obtain ⟨Wn, hWn⟩ : ∃ x, x = ∑' k, nC (cZ V s) (ν, 1 / h) U k y₀ := ⟨_, rfl⟩
  rw [← hWn] at hend ⊢
  obtain ⟨G, hGd⟩ : ∃ G, G = gA (ν, 1 / h) (0, 1) (U y₀) + gA (ν, 1 / h) (0, -1) (-U y₀) :=
    ⟨_, rfl⟩
  rw [← hGd] at hend hG
  obtain ⟨t, ht⟩ : ∃ t : ℂ, t = s * V.f0 := ⟨_, rfl⟩
  have htn : ‖t‖ ≤ c₂ * h := by
    rw [ht, norm_mul, Complex.norm_real, Real.norm_eq_abs, hc₂]
    calc ‖s‖ * |V.f0| ≤ c₁ * h * |V.f0| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
      _ = _ := by ring
  rw [← ht] at hB ⊢
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = U y₀ - y₀ * I * (1 + t / 2) := ⟨_, rfl⟩
  rw [← hδ] at hB
  have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  -- the exponent
  obtain ⟨A, hA⟩ : ∃ A : ℂ, A = aSing * t / (2 * h) := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η : ℂ, η = -(3 * κ / 2 * t) - I * δ / h := ⟨_, rfl⟩
  have hηb : ‖η‖ ≤ Cη * h := by
    rw [hη]
    refine (norm_sub_le _ _).trans ?_
    have e1 : ‖-(3 * (κ : ℂ) / 2 * t)‖ = 3 * κ / 2 * ‖t‖ := by
      rw [norm_neg, norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ0.le,
        Complex.norm_ofNat, Complex.norm_ofNat]
    have e2 : ‖I * δ / h‖ = ‖δ‖ / h := by
      rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hh.le]
    rw [e1, e2]
    have b1 : 3 * κ / 2 * ‖t‖ ≤ 3 * κ / 2 * (c₂ * h) := by gcongr
    have b2 : ‖δ‖ / h ≤ 2 * CB * h := by
      rw [div_le_iff₀ hh]
      calc ‖δ‖ ≤ CB * h ^ 2 * y₀ := hB
        _ ≤ CB * h ^ 2 * 2 := by gcongr
        _ = _ := by ring
    calc _ ≤ 3 * κ / 2 * (c₂ * h) + 2 * CB * h := add_le_add b1 b2
      _ = _ := by rw [hCη]; ring
  have hmain : eS (1 / h) y₀ * G = K * cexp (A + η) := by
    have e1 : eS (1 / h) y₀ = cexp (-(1 / h * y₀)) := by
      unfold eS
      rw [Complex.ofReal_exp]
      push_cast
      rfl
    rw [← hG, e1]
    have e2 : A + η = -(1 / h * y₀) - I * ((1 / h : ℝ) : ℂ) * U y₀ := by
      have e3 : U y₀ = y₀ * I * (1 + t / 2) + δ := by rw [hδ]; ring
      have e4 : (y₀ : ℂ) = aSing - 3 * (κ * h) := by rw [hy₀]; push_cast; ring
      rw [hA, hη, e3, e4]
      push_cast
      field_simp
      linear_combination ((aSing - 3 * κ * h) * (2 + t) : ℂ) * I_sq
    rw [e2, Complex.exp_sub]
    field_simp
  have hAb : ‖cexp A‖ ≤ Real.exp c₂ := by
    refine (Complex.norm_exp_le_exp_norm A).trans (Real.exp_le_exp.mpr ?_)
    rw [hA, norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_ofNat, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hh.le,
      div_le_iff₀ (by positivity)]
    calc aSing * ‖t‖ ≤ 2 * (c₂ * h) := by gcongr
      _ = _ := by ring
  have hη1 : ‖cexp η - 1‖ ≤ 2 * (Cη * h) :=
    (Complex.norm_exp_sub_one_le (hηb.trans s3)).trans (by linarith)
  have r1 : ‖K * cexp A - K * cexp (A + η)‖ ≤ Cs * (Real.exp c₂ * (2 * Cη)) * h * Lh h := by
    have e1 : K * cexp A - K * cexp (A + η) = -(K * (cexp A * (cexp η - 1))) := by
      rw [Complex.exp_add]
      ring
    have hL0 := (Lh_pos hh).le
    rw [e1, norm_neg, norm_mul, norm_mul]
    calc _ ≤ (Cs * Lh h) * (Real.exp c₂ * (2 * (Cη * h))) := by gcongr
      _ = _ := by ring
  -- the correction
  have hψ := psi_sq_le_end hκ0 hh m1 (hm3 κ h hκh (by linarith) _ m1)
  have hexp := exp_end_eq_Lh hh hy₀
  have hρb : nrmS 1 (convS σ β) ≤ Cσ * c₁ * h * (2 * Cv * Vn) := by
    have h4 : nrmS 1 (convS σ β) ≤ nrmS 1 σ * nrmS 1 β := hρn
    refine h4.trans (mul_le_mul hσn' hβn (nrmS_nonneg hβ0) (by positivity))
  have r2 : ‖2 * (Wn - 1 / 2 * eS (1 / h) y₀ * G)‖ ≤ C₄ * h * Lh h := by
    have hL0 := (Lh_pos hh).le
    have hρ1 : 0 ≤ nrmS 1 (convS σ β) := nrmS_nonneg hρ0
    rw [norm_mul, Complex.norm_ofNat]
    calc _ ≤ 2 * (Cn * Real.exp (-(1 / h * y₀)) * h * ‖psi0 (U y₀)‖ ^ 2
          * nrmS 1 (convS σ β)) := by gcongr
      _ ≤ 2 * (Cn * (Real.exp (3 * κ) * (h * Lh h)) * h * ((2 * C₃ / κ) ^ 2 / h ^ 2)
          * (Cσ * c₁ * h * (2 * Cv * Vn))) := by
          rw [hexp]
          gcongr
      _ = _ := by
          rw [hC₄]
          field_simp
  have hdec : -2 * Wn + K * cexp A
      = -(2 * (Wn - 1 / 2 * eS (1 / h) y₀ * G)) + (K * cexp A - K * cexp (A + η)) := by
    rw [← hmain]
    ring
  rw [← hA, hdec]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  calc _ ≤ C₄ * h * Lh h + Cs * (Real.exp c₂ * (2 * Cη)) * h * Lh h := add_le_add r2 r1
    _ = _ := by ring

end Two

end Separatrix.Dynamics
