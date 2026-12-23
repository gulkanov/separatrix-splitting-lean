module

public import Separatrix.Dynamics.AppendixAWeight
public import Separatrix.Dynamics.LocalAnalytic
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lemma A.4, item 2: `G[f]_k` is holomorphic and `L G[f] = f`

For one Fourier mode, `G(u) = d ∫_0^∞ e^{-λt} f(u - dt) dt` (formula (A.14) with
`d = d_k`, `λ = ik d_k/h`). The paper differentiates by Cauchy's theorem on a half-strip; here
the derivative is found without it: `G` is holomorphic as a parameter integral with a locally
uniform integrable bound, and along the ray `τ ↦ G(u - dτ) = d e^{λτ} ∫_τ^∞ e^{-λs} f(u - ds) ds`,
so the derivative along the ray, `-d G'(u)`, equals `λ G(u) - d f(u)`.

* `integral_comp_add_right_Ioi'`: `∫_{(a,∞)} f(x + τ) dx = ∫_{(a+τ,∞)} f`.
* `rayInt`, `Gray`: the integrand and `G`.
* `gray_differentiableAt`: `G` is holomorphic near a point where the integrand has an integrable
  bound uniform on a disc.
* `gray_hasDerivAt`: **`G' = f - (λ/d) G`**.
* `Gray_rayDir`, `rayDir_ne_zero`, `lemma_A_4_item2`: **Lemma A.4, item 2, for one mode**:
  `∂_u G[f]_k = f_k - (ik/h) G[f]_k`, that is `L G[f] = f` mode by mode.
* `rayInt_bound_weight_unif`, `rayInt_bound_weight`, `rayInt_bound_weight_zero`: the integrand of
  `G[f]_k` is bounded by `C e^{-ct}` near every point of `D` (for `k ≠ 0` with `C = S K`, `K`
  independent of `f`).
* `isOpen_D`, `cosh_ne_zero_of_D`, `mWeight_continuousAt`: `D` is open, `cosh ≠ 0` on `D`, and
  the weight is continuous there.
* `lemma_A_4_item2_weight`: **Lemma A.4, item 2, for the weight of Section A.7** (modes `k ≠ 0`):
  if `f_k` is holomorphic on `D` and `|f_k| ≤ S m` there, then `G[f]_k` is holomorphic on `D` and
  `∂_u G[f]_k = f_k - (ik/h) G[f]_k`; the integrable bound comes from Lemma A.3.
* `lemma_A_4_item2_weight_zero`: **the same for the mode `k = 0`**:
  `G[f]_0(u) = ∫_0^∞ f_0(u - t) dt` is holomorphic on `D` and `∂_u G[f]_0 = f_0`; the bound comes
  from the compactness of the beginning of the ray and from (m1) beyond `Re ≤ -ϱ₁`.
* `gray_deriv_eq`: integration by parts along the ray,
  `G[f'](u) = f(u) - λ ∫_0^∞ e^{-λt} f(u - dt) dt`.
* `gray_hasDerivAt_deriv`, `lemma_A_4_item3_weight`, `lemma_A_4_item3_weight_zero`:
  **Lemma A.4, item 3, for one mode**: `∂_u G[f]_k = G[∂_u f]_k` (abstract form, and for the weight
  when `|f_k| ≤ S m`, `|∂_u f_k| ≤ S' m` on `D`).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology

/-- A shift of the variable in an integral over a half-line. -/
theorem integral_comp_add_right_Ioi' (f : ℝ → ℂ) (a τ : ℝ) :
    ∫ x in Ioi a, f (x + τ) = ∫ x in Ioi (a + τ), f x := by
  have A : MeasurableEmbedding fun x : ℝ => x + τ :=
    (Homeomorph.addRight τ).isClosedEmbedding.measurableEmbedding
  have h := MeasurableEmbedding.setIntegral_map (μ := volume) A f (Ioi (a + τ))
  rw [map_add_right_eq_self (volume : Measure ℝ) τ] at h
  rw [h, preimage_add_const_Ioi, add_sub_cancel_right]

/-- The integrand `e^{-λs} f(u - ds)` of `G` along the ray from `u`. -/
def rayInt (d lam : ℂ) (f : ℂ → ℂ) (u : ℂ) (s : ℝ) : ℂ :=
  Complex.exp (-(lam * s)) * f (u - d * s)

/-- `G(u) = d ∫_0^∞ e^{-λt} f(u - dt) dt`. -/
def Gray (d lam : ℂ) (f : ℂ → ℂ) (u : ℂ) : ℂ := d * ∫ t in Ioi (0 : ℝ), rayInt d lam f u t

theorem rayInt_continuousOn {D : Set ℂ} {d lam : ℂ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D)
    {u : ℂ} {S : Set ℝ} (hS : ∀ s ∈ S, u - d * s ∈ D) : ContinuousOn (rayInt d lam f u) S := by
  unfold rayInt
  apply ContinuousOn.mul
  · exact (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).neg)).continuousOn
  · exact hf.continuousOn.comp
      (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).continuousOn hS

/-- `G` is holomorphic at `u` if the integrand has an integrable bound uniform on a disc around
`u` contained in `D`, and the rays from `D` stay in `D`. -/
theorem gray_differentiableAt {D : Set ℂ} {d lam : ℂ}
    (hray : ∀ u ∈ D, ∀ t : ℝ, 0 ≤ t → u - d * t ∈ D) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D)
    {u : ℂ} {r : ℝ} (hr : 0 < r) (hball : Metric.ball u r ⊆ D) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioi 0))
    (hb : ∀ u' ∈ Metric.ball u r, ∀ t : ℝ, 0 < t → ‖rayInt d lam f u' t‖ ≤ g t) :
    DifferentiableAt ℂ (Gray d lam f) u := by
  have hU : IsOpen (Metric.ball u r) := Metric.isOpen_ball
  have hint : DifferentiableOn ℂ (fun z => ∫ t in Ioi (0 : ℝ), rayInt d lam f z t)
      (Metric.ball u r) := by
    apply differentiableOn_integral_of_bound hU (g := g) (μ := volume.restrict (Ioi 0))
    · intro z hz
      exact (rayInt_continuousOn hf (S := Ioi 0) (fun s hs => hray z (hball hz) s
        (le_of_lt hs))).aestronglyMeasurable measurableSet_Ioi
    · exact hg
    · rw [ae_restrict_iff' measurableSet_Ioi]
      exact Eventually.of_forall fun t ht z hz => hb z hz t ht
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun t ht => ?_
      unfold rayInt
      apply DifferentiableOn.mul (differentiableOn_const _)
      exact hf.comp (differentiableOn_id.sub_const (d * (t : ℂ)))
        (fun z hz => hray z (hball hz) t (le_of_lt ht))
  have h1 := (hint u (Metric.mem_ball_self hr)).differentiableAt
    (hU.mem_nhds (Metric.mem_ball_self hr))
  exact h1.const_mul d

/-- **The derivative of `G`**: `G' = f - (λ/d) G` at every point of `D` near which the integrand
has an integrable bound uniform on a disc. -/
theorem gray_hasDerivAt {D : Set ℂ} (hD : IsOpen D) {d lam : ℂ} (hd : d ≠ 0)
    (hray : ∀ u ∈ D, ∀ t : ℝ, 0 ≤ t → u - d * t ∈ D) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D)
    {u : ℂ} (hu : u ∈ D) {r : ℝ} (hr : 0 < r) (hball : Metric.ball u r ⊆ D) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioi 0))
    (hb : ∀ u' ∈ Metric.ball u r, ∀ t : ℝ, 0 < t → ‖rayInt d lam f u' t‖ ≤ g t) :
    HasDerivAt (Gray d lam f) (f u - lam / d * Gray d lam f u) u := by
  have hGd := gray_differentiableAt hray hf hr hball hg hb
  -- the integrand along the ray from `u`
  obtain ⟨O, hO⟩ : ∃ O : Set ℝ, O = {s : ℝ | u - d * s ∈ D} := ⟨_, rfl⟩
  have hOopen : IsOpen O := by
    rw [hO]
    exact hD.preimage (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal))
  have h0O : (0 : ℝ) ∈ O := by
    rw [hO]
    change u - d * ((0 : ℝ) : ℂ) ∈ D
    rw [Complex.ofReal_zero, mul_zero, sub_zero]
    exact hu
  have hHc : ContinuousOn (rayInt d lam f u) O :=
    rayInt_continuousOn hf (fun s hs => by rw [hO] at hs; exact hs)
  have hHc' : ContinuousOn (rayInt d lam f u) (Ioi 0) :=
    rayInt_continuousOn hf (fun s hs => hray u hu s (le_of_lt hs))
  have hH0 : IntegrableOn (rayInt d lam f u) (Ioi 0) := by
    refine Integrable.mono' hg (hHc'.aestronglyMeasurable measurableSet_Ioi) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall fun t ht => hb u (Metric.mem_ball_self hr) t ht
  obtain ⟨I0, hI0⟩ : ∃ I0 : ℂ, I0 = ∫ s in Ioi (0 : ℝ), rayInt d lam f u s := ⟨_, rfl⟩
  -- the identity along the ray
  have hshift : ∀ τ : ℝ, 0 ≤ τ → Gray d lam f (u - d * τ)
      = d * (Complex.exp (lam * τ) * (I0 - ∫ s in (0 : ℝ)..τ, rayInt d lam f u s)) := by
    intro τ hτ
    have e1 : ∀ t : ℝ, rayInt d lam f (u - d * τ) t
        = Complex.exp (lam * τ) * rayInt d lam f u (t + τ) := by
      intro t
      unfold rayInt
      have e2 : u - d * (τ : ℂ) - d * (t : ℂ) = u - d * ((t + τ : ℝ) : ℂ) := by
        push_cast
        ring
      have e3 : -(lam * (t : ℂ)) = lam * (τ : ℂ) + -(lam * ((t + τ : ℝ) : ℂ)) := by
        push_cast
        ring
      rw [e2, e3, Complex.exp_add, mul_assoc]
    have e4 : ∫ s in Ioi τ, rayInt d lam f u s
        = I0 - ∫ s in (0 : ℝ)..τ, rayInt d lam f u s := by
      have := intervalIntegral.integral_Ioi_sub_Ioi hH0 hτ
      rw [← this, hI0]
      ring
    unfold Gray
    rw [← e4]
    congr 1
    calc ∫ t in Ioi (0 : ℝ), rayInt d lam f (u - d * τ) t
        = ∫ t in Ioi (0 : ℝ), Complex.exp (lam * τ) * rayInt d lam f u (t + τ) :=
          integral_congr_ae (Eventually.of_forall e1)
      _ = Complex.exp (lam * τ) * ∫ t in Ioi (0 : ℝ), rayInt d lam f u (t + τ) :=
          integral_const_mul _ _
      _ = Complex.exp (lam * τ) * ∫ s in Ioi τ, rayInt d lam f u s := by
          rw [integral_comp_add_right_Ioi' (rayInt d lam f u) 0 τ, zero_add]
  -- the derivative of the right-hand side at `τ = 0`
  have hE : HasDerivAt (fun τ : ℝ => Complex.exp (lam * τ)) lam 0 := by
    have h1 : HasDerivAt (fun τ : ℝ => lam * (τ : ℂ)) lam 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul lam
    simpa using h1.cexp
  have hI : HasDerivAt (fun τ => ∫ s in (0 : ℝ)..τ, rayInt d lam f u s) (rayInt d lam f u 0) 0 :=
    intervalIntegral.integral_hasDerivAt_right IntervalIntegrable.refl
      (hHc.stronglyMeasurableAtFilter hOopen 0 h0O) (hHc.continuousAt (hOopen.mem_nhds h0O))
  have hψ : HasDerivAt (fun τ : ℝ => d * (Complex.exp (lam * τ)
      * (I0 - ∫ s in (0 : ℝ)..τ, rayInt d lam f u s)))
      (d * (lam * I0 - rayInt d lam f u 0)) 0 := by
    have h := (hE.mul ((hasDerivAt_const (0 : ℝ) I0).sub hI)).const_mul d
    convert h using 1
    simp only [Pi.sub_apply, intervalIntegral.integral_same, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, sub_zero, one_mul, zero_sub]
    ring
  -- the chain rule along the ray
  have hlin : HasDerivAt (fun τ : ℝ => u - d * (τ : ℂ)) (-d) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul d).const_sub u
  have hG' : HasDerivAt (Gray d lam f) (deriv (Gray d lam f) u) (u - d * ((0 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_zero, mul_zero, sub_zero]
    exact hGd.hasDerivAt
  have hφ := hG'.comp (0 : ℝ) hlin
  have hφ2 : HasDerivWithinAt (Gray d lam f ∘ fun τ : ℝ => u - d * (τ : ℂ))
      (d * (lam * I0 - rayInt d lam f u 0)) (Ici 0) 0 :=
    hψ.hasDerivWithinAt.congr_of_mem (fun τ hτ => hshift τ hτ) self_mem_Ici
  have heq := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hφ.hasDerivWithinAt hφ2
  have hr0 : rayInt d lam f u 0 = f u := by
    unfold rayInt
    simp
  rw [hr0] at heq
  have hval : deriv (Gray d lam f) u = f u - lam / d * Gray d lam f u := by
    have hGu : Gray d lam f u = d * I0 := by rw [hI0]; rfl
    have hc : lam / d * (d * I0) = lam * I0 := by field_simp
    rw [hGu, hc]
    apply mul_left_cancel₀ hd
    linear_combination -heq
  rw [← hval]
  exact hGd.hasDerivAt

theorem rayDir_ne_zero (k : ℤ) : rayDir k ≠ 0 := by
  have hsq : 0 < Real.sqrt 2 := by positivity
  intro h0
  have h1 := congrArg Complex.re h0
  rcases lt_trichotomy k 0 with hk | hk | hk
  · rw [rayDir_neg hk] at h1
    simp only [Complex.zero_re] at h1
    have : 0 < 1 / Real.sqrt 2 := by positivity
    linarith
  · rw [hk] at h1
    unfold rayDir at h1
    simp at h1
  · rw [rayDir_pos hk] at h1
    simp only [Complex.zero_re] at h1
    have : 0 < 1 / Real.sqrt 2 := by positivity
    linarith

/-- `Gray` with `d = d_k`, `λ = ik d_k/h` is `G[f]_k` of formula (A.14). -/
theorem Gray_rayDir (f : ℂ → ℂ) (k : ℤ) (h : ℝ) (u : ℂ) :
    Gray (rayDir k) (I * k * rayDir k / h) f u = rayDir k * ∫ t in Ioi (0 : ℝ),
        Complex.exp (-(I * k * rayDir k * t / h)) * f (u - rayDir k * t) := by
  unfold Gray rayInt
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have e : -(I * (k : ℂ) * rayDir k / (h : ℂ) * (t : ℂ))
      = -(I * (k : ℂ) * rayDir k * (t : ℂ) / (h : ℂ)) := by ring
  simp only []
  rw [e]

/-- **Lemma A.4, item 2, for one mode**: if `f_k` is holomorphic on an open set `D` from which
the rays `γ_k` do not exit (Lemma A.2), and the integrand of `G[f]_k` has near every point of `D`
an integrable bound uniform on a disc, then `G[f]_k` is holomorphic on `D` and
`∂_u G[f]_k = f_k - (ik/h) G[f]_k`, that is `L G[f] = f` mode by mode. -/
theorem lemma_A_4_item2 {D : Set ℂ} (hD : IsOpen D) (k : ℤ) (h : ℝ)
    (hray : ∀ u ∈ D, ∀ t : ℝ, 0 ≤ t → u - rayDir k * t ∈ D) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f D)
    (hbound : ∀ u ∈ D, ∃ r > 0, Metric.ball u r ⊆ D ∧ ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧
      ∀ u' ∈ Metric.ball u r, ∀ t : ℝ, 0 < t →
        ‖rayInt (rayDir k) (I * k * rayDir k / h) f u' t‖ ≤ g t) :
    DifferentiableOn ℂ (Gray (rayDir k) (I * k * rayDir k / h) f) D ∧
      ∀ u ∈ D, HasDerivAt (Gray (rayDir k) (I * k * rayDir k / h) f)
        (f u - I * k / h * Gray (rayDir k) (I * k * rayDir k / h) f u) u := by
  have hd := rayDir_ne_zero k
  have hder : ∀ u ∈ D, HasDerivAt (Gray (rayDir k) (I * k * rayDir k / h) f)
      (f u - I * k / h * Gray (rayDir k) (I * k * rayDir k / h) f u) u := by
    intro u hu
    obtain ⟨r, hr, hball, g, hg, hb⟩ := hbound u hu
    have h1 := gray_hasDerivAt hD hd hray hf hu hr hball hg hb
    have hc : I * (k : ℂ) * rayDir k / (h : ℂ) / rayDir k = I * k / h := by
      field_simp
    rw [hc] at h1
    exact h1
  exact ⟨fun u hu => (hder u hu).differentiableAt.differentiableWithinAt, hder⟩


theorem isOpen_D {ϱ₁ ϱ₂ κ h : ℝ} : IsOpen (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) := by
  apply IsOpen.union
  · exact isOpen_lt Complex.continuous_re continuous_const
  · exact (isOpen_lt (continuous_abs.comp Complex.continuous_im)
      (continuous_const.sub Complex.continuous_re)).inter
      (isOpen_lt continuous_const Complex.continuous_re)

/-- `cosh` does not vanish on `D` (its zeros `i(π/2 + nπ)` lie on the imaginary axis with
`|Im| ≥ a`). -/
theorem cosh_ne_zero_of_D {ϱ₁ ϱ₂ κ h : ℝ} (hϱ1 : 0 ≤ ϱ₁) (hκh : 0 ≤ κ * h) {u : ℂ}
    (hu : u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h) : Complex.cosh u ≠ 0 := by
  intro h0
  have hu' : u = (u.re : ℂ) + (u.im : ℂ) * I := (Complex.re_add_im u).symm
  have hsq := norm_cosh_sq u.re u.im
  rw [← hu', h0, norm_zero] at hsq
  have hs2 : Real.sinh u.re ^ 2 = 0 := by
    nlinarith [sq_nonneg (Real.sinh u.re), sq_nonneg (Real.cos u.im)]
  have hc2 : Real.cos u.im ^ 2 = 0 := by
    nlinarith [sq_nonneg (Real.sinh u.re), sq_nonneg (Real.cos u.im)]
  have hs : Real.sinh u.re = 0 := (pow_eq_zero_iff two_ne_zero).mp hs2
  have hc : Real.cos u.im = 0 := (pow_eq_zero_iff two_ne_zero).mp hc2
  have hre : u.re = 0 := by
    rcases lt_trichotomy u.re 0 with h | h | h
    · exact absurd hs (Real.sinh_neg_iff.mpr h).ne
    · exact h
    · exact absurd hs (Real.sinh_pos_iff.mpr h).ne'
  rcases hu with hloc | hout
  · have : u.re < -ϱ₁ := hloc
    linarith
  · have h1 : |u.im| < aSing - κ * h - u.re := hout.1
    rw [hre] at h1
    have h2 : |u.im| < Real.pi / 2 := by unfold aSing at h1; linarith
    have := Real.cos_pos_of_mem_Ioo (x := u.im)
      ⟨by linarith [neg_abs_le u.im], by linarith [le_abs_self u.im]⟩
    linarith

theorem mWeight_continuousAt {u : ℂ} (hu : Complex.cosh u ≠ 0) : ContinuousAt mWeight u := by
  have hp : ContinuousAt psi0 u := by
    have e : psi0 = fun z => 2 / Complex.cosh z := funext fun z => by rw [psi0]
    rw [e]
    exact continuousAt_const.div Complex.continuous_cosh.continuousAt hu
  have ht : ContinuousAt Complex.tanh u := by
    have e : Complex.tanh = fun z => Complex.sinh z / Complex.cosh z :=
      funext fun z => by rw [Complex.tanh]
    rw [e]
    exact Complex.continuous_sinh.continuousAt.div Complex.continuous_cosh.continuousAt hu
  have e : mWeight = fun z => ‖psi0 z‖ ^ 2 * (1 + ‖Complex.tanh z‖) := funext fun z => rfl
  rw [e]
  exact (hp.norm.pow 2).mul (continuousAt_const.add ht.norm)

/-- The integrand of `G[f]_k`, `k ≠ 0`, when `|f| ≤ S m` on `D`: near every point of `D` it is
bounded by `S K e^{-t/(2√2h)}` uniformly on a disc, with `K` independent of `f` (Lemma A.3 and the
continuity of `m`). -/
theorem rayInt_bound_weight_unif {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) {κ h : ℝ}
    (hh : 0 < h) (hκ : 1 ≤ κ) {k : ℤ} (hk : k ≠ 0) {u : ℂ} (hu : u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h) :
    ∃ r > 0, Metric.ball u r ⊆ Dloc ϱ₁ ∪ Dout ϱ₂ κ h ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ (f : ℂ → ℂ) (S : ℝ), 0 ≤ S → (∀ s ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖f s‖ ≤ S * mWeight s) →
      ∀ u' ∈ Metric.ball u r, ∀ t : ℝ, 0 < t → ‖rayInt (rayDir k) (I * k * rayDir k / h) f u' t‖
        ≤ S * K * Real.exp (-(1 / (2 * Real.sqrt 2 * h)) * t) := by
  obtain ⟨C₁, hC₁, hA3⟩ := lemma_A_3_weight hϱ1 hϱ
  have hκh : 0 ≤ κ * h := mul_nonneg (by linarith) hh.le
  have hsq : 0 < Real.sqrt 2 := by positivity
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
    have h2 : ((|k| : ℤ) : ℝ) = |(k : ℝ)| := Int.cast_abs
    rw [← h2]
    exact_mod_cast h1
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_D u hu
  have hsub : Metric.closedBall u (r / 2) ⊆ Dloc ϱ₁ ∪ Dout ϱ₂ κ h :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨Mb, hMb⟩ := (isCompact_closedBall u (r / 2)).exists_bound_of_continuousOn
    (f := mWeight) (fun x hx =>
      (mWeight_continuousAt (cosh_ne_zero_of_D hϱ1.le hκh (hsub hx))).continuousWithinAt)
  refine ⟨r / 2, by positivity, Metric.ball_subset_closedBall.trans hsub, C₁ * |Mb|, by positivity,
    ?_⟩
  intro f S hS hfb u' hu' t ht
  have hu'D : u' ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h := hsub (Metric.ball_subset_closedBall hu')
  have hsD : u' - rayDir k * t ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h := lemma_A_2 hϱ hu'D k ht.le
  have h1 : ‖rayInt (rayDir k) (I * k * rayDir k / h) f u' t‖
      = Real.exp (-(|(k : ℝ)| * t / (Real.sqrt 2 * h))) * ‖f (u' - rayDir k * t)‖ := by
    unfold rayInt
    rw [norm_mul]
    congr 1
    have e : -(I * (k : ℂ) * rayDir k / (h : ℂ) * (t : ℂ))
        = -(I * (k : ℂ) * rayDir k * (t : ℂ) / (h : ℂ)) := by ring
    rw [e, norm_exp_ray hk t h]
  have h2 : ‖f (u' - rayDir k * t)‖ ≤ S * mWeight (u' - rayDir k * t) := hfb _ hsD
  have h3 : mWeight (u' - rayDir k * t)
      ≤ C₁ * mWeight u' * Real.exp (t / (2 * Real.sqrt 2 * h)) :=
    hA3 κ h hh hκ u' hu'D k hk t ht.le
  have hmu0 : 0 ≤ mWeight u' := by unfold mWeight; positivity
  have h4 : mWeight u' ≤ |Mb| := by
    have := hMb u' (Metric.ball_subset_closedBall hu')
    rw [Real.norm_of_nonneg hmu0] at this
    exact this.trans (le_abs_self _)
  have hE : Real.exp (-(|(k : ℝ)| * t / (Real.sqrt 2 * h))) * Real.exp (t / (2 * Real.sqrt 2 * h))
      ≤ Real.exp (-(1 / (2 * Real.sqrt 2 * h)) * t) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have e1 : -(|(k : ℝ)| * t / (Real.sqrt 2 * h)) + t / (2 * Real.sqrt 2 * h)
        = (-|(k : ℝ)| + 1 / 2) * (t / (Real.sqrt 2 * h)) := by ring
    have e2 : -(1 / (2 * Real.sqrt 2 * h)) * t = (-1 / 2) * (t / (Real.sqrt 2 * h)) := by ring
    rw [e1, e2]
    have htX : 0 ≤ t / (Real.sqrt 2 * h) := div_nonneg ht.le (by positivity)
    nlinarith [mul_nonneg (sub_nonneg.mpr hk1) htX]
  have hE1 := Real.exp_pos (-(|(k : ℝ)| * t / (Real.sqrt 2 * h)))
  rw [h1]
  calc Real.exp (-(|(k : ℝ)| * t / (Real.sqrt 2 * h))) * ‖f (u' - rayDir k * t)‖
      ≤ Real.exp (-(|(k : ℝ)| * t / (Real.sqrt 2 * h)))
        * (S * (C₁ * |Mb| * Real.exp (t / (2 * Real.sqrt 2 * h)))) := by
        apply mul_le_mul_of_nonneg_left _ hE1.le
        calc ‖f (u' - rayDir k * t)‖ ≤ S * mWeight (u' - rayDir k * t) := h2
          _ ≤ S * (C₁ * mWeight u' * Real.exp (t / (2 * Real.sqrt 2 * h))) :=
              mul_le_mul_of_nonneg_left h3 hS
          _ ≤ S * (C₁ * |Mb| * Real.exp (t / (2 * Real.sqrt 2 * h))) := by gcongr
    _ = S * C₁ * |Mb| * (Real.exp (-(|(k : ℝ)| * t / (Real.sqrt 2 * h)))
        * Real.exp (t / (2 * Real.sqrt 2 * h))) := by ring
    _ ≤ S * C₁ * |Mb| * Real.exp (-(1 / (2 * Real.sqrt 2 * h)) * t) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
    _ = S * (C₁ * |Mb|) * Real.exp (-(1 / (2 * Real.sqrt 2 * h)) * t) := by ring

/-- The integrand of `G[f]_k`, `k ≠ 0`, when `|f| ≤ S m` on `D`: near every point of `D` it is
bounded by `C e^{-t/(2√2h)}` uniformly on a disc (Lemma A.3 and the continuity of `m`). -/
theorem rayInt_bound_weight {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) {κ h : ℝ}
    (hh : 0 < h) (hκ : 1 ≤ κ) {k : ℤ} (hk : k ≠ 0) {f : ℂ → ℂ} {S : ℝ} (hS : 0 ≤ S)
    (hfb : ∀ s ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖f s‖ ≤ S * mWeight s) {u : ℂ}
    (hu : u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h) :
    ∃ r > 0, Metric.ball u r ⊆ Dloc ϱ₁ ∪ Dout ϱ₂ κ h ∧ ∃ C : ℝ, ∀ u' ∈ Metric.ball u r,
      ∀ t : ℝ, 0 < t → ‖rayInt (rayDir k) (I * k * rayDir k / h) f u' t‖
        ≤ C * Real.exp (-(1 / (2 * Real.sqrt 2 * h)) * t) := by
  obtain ⟨r, hr, hball, K, -, hb⟩ := rayInt_bound_weight_unif hϱ1 hϱ hh hκ hk hu
  exact ⟨r, hr, hball, S * K, fun u' hu' t ht => hb f S hS hfb u' hu' t ht⟩


/-- **Lemma A.4, item 2, for the weight of Section A.7** (modes `k ≠ 0`): if `f_k` is holomorphic
on `D = D^loc ∪ D^out` and `|f_k| ≤ S m` there, then `G[f]_k` is holomorphic on `D` and
`∂_u G[f]_k = f_k - (ik/h) G[f]_k`. The integrable bound of the integrand, uniform on a disc,
is `rayInt_bound_weight`. -/
theorem lemma_A_4_item2_weight {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) {κ h : ℝ}
    (hh : 0 < h) (hκ : 1 ≤ κ) {k : ℤ} (hk : k ≠ 0) {f : ℂ → ℂ} {S : ℝ} (hS : 0 ≤ S)
    (hf : DifferentiableOn ℂ f (Dloc ϱ₁ ∪ Dout ϱ₂ κ h))
    (hfb : ∀ s ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖f s‖ ≤ S * mWeight s) :
    DifferentiableOn ℂ (Gray (rayDir k) (I * k * rayDir k / h) f) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) ∧
      ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, HasDerivAt (Gray (rayDir k) (I * k * rayDir k / h) f)
        (f u - I * k / h * Gray (rayDir k) (I * k * rayDir k / h) f u) u := by
  have ha : -(1 / (2 * Real.sqrt 2 * h)) < 0 := by
    have : 0 < 1 / (2 * Real.sqrt 2 * h) := by positivity
    linarith
  apply lemma_A_4_item2 isOpen_D k h (fun u hu t ht => lemma_A_2 hϱ hu k ht) hf
  intro u hu
  obtain ⟨r, hr, hball, C, hb⟩ := rayInt_bound_weight hϱ1 hϱ hh hκ hk hS hfb hu
  exact ⟨r, hr, hball, _, (integrableOn_exp_mul_Ioi ha 0).const_mul C, hb⟩

theorem rayDir_zero : rayDir 0 = 1 := by
  unfold rayDir
  simp

/-- The rays of the mode `k = 0` (`d₀ = 1`) from points of `D` stay in `D`. -/
theorem ray_mem_D_one {ϱ₁ ϱ₂ κ h : ℝ} (hϱ : ϱ₁ < ϱ₂) {u : ℂ} (hu : u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h)
    {t : ℝ} (ht : 0 ≤ t) : u - 1 * (t : ℂ) ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h := by
  have := lemma_A_2 hϱ hu 0 ht
  rwa [rayDir_zero] at this

/-- The integrand of `G[f]_0` when `|f| ≤ S m` on `D`: near every point of `D` it is bounded by
`C e^{-2t}` uniformly on a disc (compactness of the beginning of the ray, then (m1)). -/
theorem rayInt_bound_weight_zero {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) {κ h : ℝ}
    (hκh : 0 ≤ κ * h) {f : ℂ → ℂ} {S : ℝ} (hS : 0 ≤ S)
    (hfb : ∀ s ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖f s‖ ≤ S * mWeight s) {u : ℂ}
    (hu : u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h) :
    ∃ r > 0, Metric.ball u r ⊆ Dloc ϱ₁ ∪ Dout ϱ₂ κ h ∧ ∃ C : ℝ, ∀ u' ∈ Metric.ball u r,
      ∀ t : ℝ, 0 < t → ‖rayInt 1 0 f u' t‖ ≤ C * Real.exp (-2 * t) := by
  have hray : ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ∀ t : ℝ, 0 ≤ t →
      u - 1 * (t : ℂ) ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h := fun u hu t ht => ray_mem_D_one hϱ hu ht
  obtain ⟨Me, hMe⟩ : ∃ Me : ℝ,
      Me = 16 * (2 + 1 / Real.sinh ϱ₁) / (1 - Real.exp (-(2 * ϱ₁))) ^ 2 := ⟨_, rfl⟩
  have hsh : 0 < Real.sinh ϱ₁ := Real.sinh_pos_iff.mpr hϱ1
  have hMe0 : 0 ≤ Me := by
    have : 0 < 1 / Real.sinh ϱ₁ := one_div_pos.mpr hsh
    rw [hMe]
    exact div_nonneg (by linarith) (sq_nonneg _)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_D u hu
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min (r / 2) 1 := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; exact lt_min (by linarith) one_pos
  have hρr : ρ < r := by rw [hρ]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hρ1 : ρ ≤ 1 := by rw [hρ]; exact min_le_right _ _
  have hsubρ : Metric.closedBall u ρ ⊆ Dloc ϱ₁ ∪ Dout ϱ₂ κ h :=
    (Metric.closedBall_subset_ball hρr).trans hball
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = u.re + 1 + ϱ₁ := ⟨_, rfl⟩
  have hKc : IsCompact ((fun p : ℂ × ℝ => p.1 - 1 * (p.2 : ℂ)) ''
      (Metric.closedBall u ρ ×ˢ Icc 0 |T|)) :=
    ((isCompact_closedBall u ρ).prod isCompact_Icc).image
      (continuous_fst.sub (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))
  have hKD : ∀ s ∈ (fun p : ℂ × ℝ => p.1 - 1 * (p.2 : ℂ)) ''
      (Metric.closedBall u ρ ×ˢ Icc 0 |T|), s ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h := by
    rintro s ⟨⟨u'', t''⟩, ⟨hu'', ht''⟩, rfl⟩
    exact hray u'' (hsubρ hu'') t'' ht''.1
  obtain ⟨Mc, hMc⟩ := hKc.exists_bound_of_continuousOn (f := mWeight) (fun x hx =>
    (mWeight_continuousAt (cosh_ne_zero_of_D hϱ1.le hκh (hKD x hx))).continuousWithinAt)
  obtain ⟨C, hC⟩ : ∃ C : ℝ,
      C = S * (|Mc| * Real.exp (2 * |T|) + Me * Real.exp (2 * (u.re + 1))) := ⟨_, rfl⟩
  have hb : ∀ u' ∈ Metric.ball u ρ, ∀ t : ℝ, 0 < t →
      ‖rayInt 1 0 f u' t‖ ≤ C * Real.exp (-2 * t) := by
    intro u' hu' t ht
    have hu'D : u' ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h := hsubρ (Metric.ball_subset_closedBall hu')
    have hsD := hray u' hu'D t ht.le
    have h1 : ‖rayInt 1 0 f u' t‖ = ‖f (u' - 1 * t)‖ := by
      unfold rayInt
      simp
    have h2 := hfb _ hsD
    have hre' : u'.re ≤ u.re + 1 := by
      have h3 : |(u' - u).re| ≤ ‖u' - u‖ := Complex.abs_re_le_norm _
      have h4 : ‖u' - u‖ < ρ := by rwa [Metric.mem_ball, dist_eq_norm] at hu'
      rw [Complex.sub_re] at h3
      linarith [le_abs_self (u'.re - u.re)]
    have hsre : (u' - 1 * (t : ℂ)).re = u'.re - t := by simp
    have hm : mWeight (u' - 1 * t)
        ≤ (|Mc| * Real.exp (2 * |T|) + Me * Real.exp (2 * (u.re + 1))) * Real.exp (-2 * t) := by
      by_cases htT : t ≤ T
      · have hmem : u' - 1 * (t : ℂ) ∈ (fun p : ℂ × ℝ => p.1 - 1 * (p.2 : ℂ)) ''
            (Metric.closedBall u ρ ×ˢ Icc 0 |T|) :=
          ⟨(u', t), ⟨Metric.ball_subset_closedBall hu', ⟨ht.le, htT.trans (le_abs_self T)⟩⟩,
            rfl⟩
        have h5 := hMc _ hmem
        have hm0 : 0 ≤ mWeight (u' - 1 * t) := by unfold mWeight; positivity
        rw [Real.norm_of_nonneg hm0] at h5
        have h6 : 1 ≤ Real.exp (2 * |T|) * Real.exp (-2 * t) := by
          rw [← Real.exp_add]
          exact Real.one_le_exp (by linarith [le_abs_self T])
        have h7 : 0 ≤ Me * Real.exp (2 * (u.re + 1)) * Real.exp (-2 * t) := by positivity
        calc mWeight (u' - 1 * t) ≤ |Mc| := h5.trans (le_abs_self _)
          _ ≤ |Mc| * (Real.exp (2 * |T|) * Real.exp (-2 * t)) :=
              le_mul_of_one_le_right (abs_nonneg _) h6
          _ ≤ _ := by nlinarith [h7]
      · have hle : (u' - 1 * (t : ℂ)).re ≤ -ϱ₁ := by
          rw [hsre]
          linarith [not_le.mp htT]
        have h5 := weight_le_exp hϱ1 hle
        rw [← hMe, hsre] at h5
        have h6 : Real.exp (2 * (u'.re - t)) ≤ Real.exp (2 * (u.re + 1)) * Real.exp (-2 * t) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
        have h7 : 0 ≤ |Mc| * Real.exp (2 * |T|) * Real.exp (-2 * t) := by positivity
        calc mWeight (u' - 1 * t) ≤ Me * Real.exp (2 * (u'.re - t)) := h5
          _ ≤ Me * (Real.exp (2 * (u.re + 1)) * Real.exp (-2 * t)) :=
              mul_le_mul_of_nonneg_left h6 hMe0
          _ ≤ _ := by nlinarith [h7]
    rw [h1, hC]
    calc ‖f (u' - 1 * t)‖ ≤ S * mWeight (u' - 1 * t) := h2
      _ ≤ S * ((|Mc| * Real.exp (2 * |T|) + Me * Real.exp (2 * (u.re + 1)))
          * Real.exp (-2 * t)) := mul_le_mul_of_nonneg_left hm hS
      _ = _ := by ring
  exact ⟨ρ, hρ0, Metric.ball_subset_closedBall.trans hsubρ, C, hb⟩

/-- **Lemma A.4, item 2, for the mode `k = 0`** with the weight of Section A.7:
`G[f]_0(u) = ∫_0^∞ f_0(u - t) dt` is holomorphic on `D` and `∂_u G[f]_0 = f_0`, if `f_0` is
holomorphic on `D` and `|f_0| ≤ S m` there. -/
theorem lemma_A_4_item2_weight_zero {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) {κ h : ℝ}
    (hκh : 0 ≤ κ * h) {f : ℂ → ℂ} {S : ℝ} (hS : 0 ≤ S)
    (hf : DifferentiableOn ℂ f (Dloc ϱ₁ ∪ Dout ϱ₂ κ h))
    (hfb : ∀ s ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖f s‖ ≤ S * mWeight s) :
    DifferentiableOn ℂ (Gray 1 0 f) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) ∧
      ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, HasDerivAt (Gray 1 0 f) (f u) u := by
  have hder : ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, HasDerivAt (Gray 1 0 f) (f u) u := by
    intro u hu
    obtain ⟨r, hr, hball, C, hb⟩ := rayInt_bound_weight_zero hϱ1 hϱ hκh hS hfb hu
    have h := gray_hasDerivAt isOpen_D one_ne_zero (fun u hu t ht => ray_mem_D_one hϱ hu ht)
      hf hu hr hball ((integrableOn_exp_mul_Ioi (by norm_num) 0).const_mul C) hb
    simpa using h
  exact ⟨fun u hu => (hder u hu).differentiableAt.differentiableWithinAt, hder⟩


/-- An integrand bounded by `C e^{-ct}`, `c > 0`, along the ray is integrable and tends to zero. -/
theorem rayInt_integrable_tendsto {D : Set ℂ} {d lam : ℂ}
    (hray : ∀ u ∈ D, ∀ t : ℝ, 0 ≤ t → u - d * t ∈ D) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D)
    {u : ℂ} (hu : u ∈ D) {C c : ℝ} (hc : 0 < c)
    (hb : ∀ t : ℝ, 0 < t → ‖rayInt d lam f u t‖ ≤ C * Real.exp (-c * t)) :
    IntegrableOn (rayInt d lam f u) (Ioi 0) ∧ Tendsto (rayInt d lam f u) atTop (𝓝 0) := by
  constructor
  · have hcont := rayInt_continuousOn (lam := lam) hf (S := Ioi 0)
      (fun s hs => hray u hu s (le_of_lt hs))
    refine Integrable.mono' ((integrableOn_exp_mul_Ioi (a := -c) (by linarith) 0).const_mul C)
      (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall fun t ht => hb t ht
  · have h1 : Tendsto (fun t : ℝ => C * Real.exp (-c * t)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun t : ℝ => -c * t) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (by linarith)
      have h3 := (Real.tendsto_exp_atBot.comp h2).const_mul C
      rw [mul_zero] at h3
      exact h3
    exact squeeze_zero_norm' ((eventually_gt_atTop 0).mono fun t ht => hb t ht) h1

/-- **Integration by parts along the ray**: if the integrands of `G[f]` and `G[f']` are integrable
along the ray from `u` and `e^{-λt} f(u - dt) → 0`, then
`G[f'](u) = f(u) - λ ∫_0^∞ e^{-λt} f(u - dt) dt`. -/
theorem gray_deriv_eq {D : Set ℂ} (hD : IsOpen D) {d lam : ℂ}
    (hray : ∀ u ∈ D, ∀ t : ℝ, 0 ≤ t → u - d * t ∈ D) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D)
    {u : ℂ} (hu : u ∈ D) (hi : IntegrableOn (rayInt d lam f u) (Ioi 0))
    (hi' : IntegrableOn (rayInt d lam (deriv f) u) (Ioi 0))
    (hlim : Tendsto (rayInt d lam f u) atTop (𝓝 0)) :
    Gray d lam (deriv f) u = f u - lam * ∫ t in Ioi (0 : ℝ), rayInt d lam f u t := by
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (rayInt d lam f u)
      (-(lam * rayInt d lam f u t) - d * rayInt d lam (deriv f) u t) t := by
    intro t ht
    have hst : u - d * (t : ℂ) ∈ D := hray u hu t (le_of_lt ht)
    have hfd : HasDerivAt f (deriv f (u - d * t)) (u - d * t) :=
      (hf.differentiableAt (hD.mem_nhds hst)).hasDerivAt
    have hlin : HasDerivAt (fun s : ℝ => u - d * (s : ℂ)) (-d) t := by
      simpa using (((hasDerivAt_id t).ofReal_comp).const_mul d).const_sub u
    have hE : HasDerivAt (fun s : ℝ => Complex.exp (-(lam * s)))
        (Complex.exp (-(lam * t)) * (-lam)) t := by
      have h1 : HasDerivAt (fun s : ℝ => -(lam * (s : ℂ))) (-lam) t := by
        simpa using ((hasDerivAt_id t).ofReal_comp).const_mul (-lam)
      exact h1.cexp
    have hF : HasDerivAt (fun s : ℝ => f (u - d * s)) (deriv f (u - d * t) * (-d)) t :=
      hfd.comp t hlin
    change HasDerivAt (fun s : ℝ => Complex.exp (-(lam * s)) * f (u - d * s))
      (-(lam * (Complex.exp (-(lam * t)) * f (u - d * t)))
        - d * (Complex.exp (-(lam * t)) * deriv f (u - d * t))) t
    convert hE.mul hF using 1
    ring
  have hcont : ContinuousWithinAt (rayInt d lam f u) (Ici 0) 0 :=
    (rayInt_continuousOn hf (S := Ici 0) (fun s hs => hray u hu s hs)) 0 self_mem_Ici
  have hA : IntegrableOn (fun t => -(lam * rayInt d lam f u t)) (Ioi 0) := (hi.const_mul lam).neg
  have hB : IntegrableOn (fun t => d * rayInt d lam (deriv f) u t) (Ioi 0) := hi'.const_mul d
  have hint' : IntegrableOn
      (fun t => -(lam * rayInt d lam f u t) - d * rayInt d lam (deriv f) u t) (Ioi 0) :=
    hA.sub hB
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint' hlim
  rw [integral_sub hA hB, integral_neg, integral_const_mul, integral_const_mul] at hFTC
  have hF0 : rayInt d lam f u 0 = f u := by
    unfold rayInt
    simp
  rw [hF0] at hFTC
  unfold Gray
  linear_combination -hFTC

/-- **Lemma A.4, item 3, for one mode** (abstract form): under the hypotheses of
`gray_hasDerivAt`, if also the integrand of `G[f']` is integrable along the ray from `u` and
`e^{-λt} f(u - dt) → 0`, then `∂_u G[f] = G[∂_u f]` at `u`. -/
theorem gray_hasDerivAt_deriv {D : Set ℂ} (hD : IsOpen D) {d lam : ℂ} (hd : d ≠ 0)
    (hray : ∀ u ∈ D, ∀ t : ℝ, 0 ≤ t → u - d * t ∈ D) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D)
    {u : ℂ} (hu : u ∈ D) {r : ℝ} (hr : 0 < r) (hball : Metric.ball u r ⊆ D) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioi 0))
    (hb : ∀ u' ∈ Metric.ball u r, ∀ t : ℝ, 0 < t → ‖rayInt d lam f u' t‖ ≤ g t)
    (hi' : IntegrableOn (rayInt d lam (deriv f) u) (Ioi 0))
    (hlim : Tendsto (rayInt d lam f u) atTop (𝓝 0)) :
    HasDerivAt (Gray d lam f) (Gray d lam (deriv f) u) u := by
  have h1 := gray_hasDerivAt hD hd hray hf hu hr hball hg hb
  have hi : IntegrableOn (rayInt d lam f u) (Ioi 0) := by
    refine Integrable.mono' hg ((rayInt_continuousOn hf (S := Ioi 0)
      (fun s hs => hray u hu s (le_of_lt hs))).aestronglyMeasurable measurableSet_Ioi) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall fun t ht => hb u (Metric.mem_ball_self hr) t ht
  have h2 := gray_deriv_eq hD hray hf hu hi hi' hlim
  have hGu : Gray d lam f u = d * ∫ t in Ioi (0 : ℝ), rayInt d lam f u t := rfl
  have hc : lam / d * (d * ∫ t in Ioi (0 : ℝ), rayInt d lam f u t)
      = lam * ∫ t in Ioi (0 : ℝ), rayInt d lam f u t := by
    field_simp
  rw [hGu, hc, ← h2] at h1
  exact h1

/-- **Lemma A.4, item 3, for the weight of Section A.7** (modes `k ≠ 0`): if `f_k` is holomorphic
on `D`, `|f_k| ≤ S m` and `|∂_u f_k| ≤ S' m` there, then `∂_u G[f]_k = G[∂_u f]_k` on `D`. -/
theorem lemma_A_4_item3_weight {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) {κ h : ℝ}
    (hh : 0 < h) (hκ : 1 ≤ κ) {k : ℤ} (hk : k ≠ 0) {f : ℂ → ℂ} {S S' : ℝ} (hS : 0 ≤ S)
    (hS' : 0 ≤ S') (hf : DifferentiableOn ℂ f (Dloc ϱ₁ ∪ Dout ϱ₂ κ h))
    (hfb : ∀ s ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖f s‖ ≤ S * mWeight s)
    (hf'b : ∀ s ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖deriv f s‖ ≤ S' * mWeight s) :
    ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, HasDerivAt (Gray (rayDir k) (I * k * rayDir k / h) f)
      (Gray (rayDir k) (I * k * rayDir k / h) (deriv f) u) u := by
  intro u hu
  have hc : 0 < 1 / (2 * Real.sqrt 2 * h) := by positivity
  have hray : ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ∀ t : ℝ, 0 ≤ t →
      u - rayDir k * t ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h := fun u hu t ht => lemma_A_2 hϱ hu k ht
  obtain ⟨r, hr, hball, C, hb⟩ := rayInt_bound_weight hϱ1 hϱ hh hκ hk hS hfb hu
  obtain ⟨r', hr', -, C', hb'⟩ := rayInt_bound_weight hϱ1 hϱ hh hκ hk hS' hf'b hu
  have hf' : DifferentiableOn ℂ (deriv f) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) := hf.deriv isOpen_D
  obtain ⟨hi', -⟩ := rayInt_integrable_tendsto hray hf' hu hc
    (fun t ht => hb' u (Metric.mem_ball_self hr') t ht)
  obtain ⟨-, hlim⟩ := rayInt_integrable_tendsto hray hf hu hc
    (fun t ht => hb u (Metric.mem_ball_self hr) t ht)
  have ha : -(1 / (2 * Real.sqrt 2 * h)) < 0 := by linarith
  exact gray_hasDerivAt_deriv isOpen_D (rayDir_ne_zero k) hray hf hu hr hball
    ((integrableOn_exp_mul_Ioi ha 0).const_mul C) hb hi' hlim

/-- **Lemma A.4, item 3, for the mode `k = 0`** with the weight: `∂_u G[f]_0 = G[∂_u f]_0` on `D`
if `f_0` is holomorphic on `D`, `|f_0| ≤ S m` and `|∂_u f_0| ≤ S' m` there. -/
theorem lemma_A_4_item3_weight_zero {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) {κ h : ℝ}
    (hκh : 0 ≤ κ * h) {f : ℂ → ℂ} {S S' : ℝ} (hS : 0 ≤ S) (hS' : 0 ≤ S')
    (hf : DifferentiableOn ℂ f (Dloc ϱ₁ ∪ Dout ϱ₂ κ h))
    (hfb : ∀ s ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖f s‖ ≤ S * mWeight s)
    (hf'b : ∀ s ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖deriv f s‖ ≤ S' * mWeight s) :
    ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, HasDerivAt (Gray 1 0 f) (Gray 1 0 (deriv f) u) u := by
  intro u hu
  have hray : ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ∀ t : ℝ, 0 ≤ t →
      u - 1 * (t : ℂ) ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h := fun u hu t ht => ray_mem_D_one hϱ hu ht
  obtain ⟨r, hr, hball, C, hb⟩ := rayInt_bound_weight_zero hϱ1 hϱ hκh hS hfb hu
  obtain ⟨r', hr', -, C', hb'⟩ := rayInt_bound_weight_zero hϱ1 hϱ hκh hS' hf'b hu
  have hf' : DifferentiableOn ℂ (deriv f) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) := hf.deriv isOpen_D
  obtain ⟨hi', -⟩ := rayInt_integrable_tendsto hray hf' hu (by norm_num : (0 : ℝ) < 2)
    (fun t ht => hb' u (Metric.mem_ball_self hr') t ht)
  obtain ⟨-, hlim⟩ := rayInt_integrable_tendsto hray hf hu (by norm_num : (0 : ℝ) < 2)
    (fun t ht => hb u (Metric.mem_ball_self hr) t ht)
  exact gray_hasDerivAt_deriv isOpen_D one_ne_zero hray hf hu hr hball
    ((integrableOn_exp_mul_Ioi (by norm_num) 0).const_mul C) hb hi' hlim

end Separatrix.Dynamics
