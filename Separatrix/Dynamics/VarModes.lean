module

public import Separatrix.Dynamics.NoParity

/-!
# The derivative of the modes of the solution in a parameter

An addition to the paper, used in `Dynamics/HalfFactor.lean`. For a family of profiles `c(z)` the
derivatives `t_k`, `w_k` at `z = 0` of the modes `T₁,k`, `W_k` satisfy the linearized mode
equations.
In the weight `|ψ₀|²` they are close to `v_k G_λ[ψ₀²/2]`, `v_k B_λ[ψ₀²/2]`, `v = c'(0)`, if the
background is small.

* `Two.wV`, `Two.tV`: the derivatives of the modes.
* `Two.tV_hasDerivAt`, `Two.wV_eq`: the linearized equations.
* `Two.tV_eq_Glam`: `t_k = v_k G_λ[ψ₀²/2] - G_λ[n_k]`, `n = W⁰ ⋆ w/ψ₀²`.
* `Two.wV_psi`: **the bounds in the weight `|ψ₀|²`**.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric

namespace Two

/-- The derivative of `W_k` in the parameter at `z = 0`. -/
def wV (c : ℂ → ℤ × ℤ → ℂ) (ω : ℝ × ℝ) (k : ℤ × ℤ) (u : ℂ) : ℂ :=
  deriv (fun z => WT (c z) ω k u) 0

/-- The derivative of `T₁,k` in the parameter at `z = 0`. -/
def tV (c : ℂ → ℤ × ℤ → ℂ) (ω : ℝ × ℝ) (k : ℤ × ℤ) (u : ℂ) : ℂ :=
  deriv (fun z => T1T (c z) ω k u) 0

/-- A family of profiles with the modes bounded on `D` for `|z| < 1`, holomorphic in `z`. -/
structure VarFam (c : ℂ → ℤ × ℤ → ℂ) (v : ℤ × ℤ → ℂ) (ω : ℝ × ℝ) (D : Set ℂ)
    (S S' : ℤ × ℤ → ℝ) : Prop where
  modes : ∀ z ∈ ball (0 : ℂ) 1, Modes (c z) ω D 1 S S'
  parW : ∀ k, ∀ u ∈ D, DifferentiableOn ℂ (fun z => WT (c z) ω k u) (ball 0 1)
  parT : ∀ k, ∀ u ∈ D, DifferentiableOn ℂ (fun z => T1T (c z) ω k u) (ball 0 1)
  prof : ∀ k, HasDerivAt (fun z => c z k) (v k) 0

section

variable {c : ℂ → ℤ × ℤ → ℂ} {v : ℤ × ℤ → ℂ} {ω : ℝ × ℝ} {D : Set ℂ} {S S' : ℤ × ℤ → ℝ}

theorem zero_mem_ball_one : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos

theorem VarFam.derivW (H : VarFam c v ω D S S') (k : ℤ × ℤ) {u : ℂ} (hu : u ∈ D) :
    HasDerivAt (fun z => WT (c z) ω k u) (wV c ω k u) 0 :=
  ((H.parW k u hu).differentiableAt (isOpen_ball.mem_nhds zero_mem_ball_one)).hasDerivAt

theorem VarFam.derivT (H : VarFam c v ω D S S') (k : ℤ × ℤ) {u : ℂ} (hu : u ∈ D) :
    HasDerivAt (fun z => T1T (c z) ω k u) (tV c ω k u) 0 :=
  ((H.parT k u hu).differentiableAt (isOpen_ball.mem_nhds zero_mem_ball_one)).hasDerivAt

/-- Cauchy's inequality for the derivatives of the modes. -/
theorem VarFam.bounds (H : VarFam c v ω D S S') (k : ℤ × ℤ) {u : ℂ} (hu : u ∈ D) :
    ‖wV c ω k u‖ ≤ mWeight u * (2 * S k) ∧ ‖tV c ω k u‖ ≤ mWeight u * (2 * S' k) := by
  have hsub : closedBall (0 : ℂ) (1 / 2) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have hs : ∀ z ∈ sphere (0 : ℂ) (1 / 2), z ∈ ball (0 : ℂ) 1 := fun z hz =>
    hsub (sphere_subset_closedBall hz)
  constructor
  · have h1 := norm_deriv_le_of_forall_mem_sphere_norm_le (f := fun z => WT (c z) ω k u)
      (by norm_num : (0 : ℝ) < 1 / 2) ((H.parW k u hu).diffContOnCl_ball hsub)
      (fun z hz => (H.modes z (hs z hz)).bW k u hu)
    refine h1.trans (le_of_eq ?_)
    ring
  · have h1 := norm_deriv_le_of_forall_mem_sphere_norm_le (f := fun z => T1T (c z) ω k u)
      (by norm_num : (0 : ℝ) < 1 / 2) ((H.parT k u hu).diffContOnCl_ball hsub)
      (fun z hz => (H.modes z (hs z hz)).bT k u hu)
    refine h1.trans (le_of_eq ?_)
    ring

/-- `t_k' = w_k`. -/
theorem VarFam.tV_hasDerivAt (H : VarFam c v ω D S S') (hD : IsOpen D) {Mb : ℝ}
    (hMb : ∀ u ∈ D, mWeight u ≤ Mb) (k : ℤ × ℤ) {u : ℂ} (hu : u ∈ D) :
    HasDerivAt (tV c ω k) (wV c ω k u) u := by
  obtain ⟨f, hf⟩ : ∃ f : ℂ × ℂ → ℂ, f = fun p => T1T (c p.1) ω k p.2 := ⟨_, rfl⟩
  have hU : IsOpen (ball (0 : ℂ) 1 ×ˢ D) := isOpen_ball.prod hD
  have han : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1 ×ˢ D) := by
    refine osgood2_of_bounded (B := Mb * S' k) hU (fun p hp => ?_) (fun p hp => ?_)
      (fun p hp => ?_)
    · rw [hf]
      have H1 := H.modes p.1 hp.1
      exact (H1.bT k p.2 hp.2).trans (mul_le_mul_of_nonneg_right (hMb _ hp.2) (H1.S'0 k))
    · rw [hf]
      exact (H.parT k p.2 hp.2).differentiableAt (isOpen_ball.mem_nhds hp.1)
    · rw [hf]
      exact ((H.modes p.1 hp.1).dT k p.2 hp.2).differentiableAt
  have h0 : ((0, u) : ℂ × ℂ) ∈ ball (0 : ℂ) 1 ×ˢ D := ⟨zero_mem_ball_one, hu⟩
  have h1 := han _ h0
  -- `t = ∂_z f(0, ·)`, `w = ∂_z ∂_u f(0, u)`
  have e1 : tV c ω k =ᶠ[𝓝 u] fun u' => dir2 (1, 0) f (0, u') := by
    filter_upwards [hD.mem_nhds hu] with u' hu'
    have h2 := hasDerivAt_dir2_fst (han (0, u') ⟨zero_mem_ball_one, hu'⟩).differentiableAt
    rw [hf] at h2 ⊢
    exact h2.deriv
  have e2 : wV c ω k u = dir2 (1, 0) (dir2 (0, 1) f) (0, u) := by
    have h2 := hasDerivAt_dir2_fst (analyticAt_dir2 h1 (0, 1)).differentiableAt
    have e3 : (fun z => WT (c z) ω k u) =ᶠ[𝓝 0] fun z => dir2 (0, 1) f (z, u) := by
      filter_upwards [isOpen_ball.mem_nhds zero_mem_ball_one] with z hz
      have h3 := hasDerivAt_dir2_snd (han (z, u) ⟨hz, hu⟩).differentiableAt
      have h4 := (H.modes z hz).dT k u hu
      rw [hf] at h3 ⊢
      exact h4.unique h3
    unfold wV
    rw [e3.deriv_eq]
    exact h2.deriv
  rw [e2, dir2_comm h1]
  exact (hasDerivAt_dir2_snd (analyticAt_dir2 h1 (1, 0)).differentiableAt).congr_of_eventuallyEq e1

/-- The quadratic term of the linearized equation, `n_k = (W⁰ ⋆ w)_k/ψ₀²`. -/
def nV (c : ℂ → ℤ × ℤ → ℂ) (ω : ℝ × ℝ) (k : ℤ × ℤ) (u : ℂ) : ℂ :=
  (∑' l, WT (c 0) ω l u * wV c ω (k - l) u) / psi0 u ^ 2

/-- **The linearized mode equation**: `w_k + iλ t_k = v_k ψ₀²/2 - n_k`. -/
theorem VarFam.wV_eq (H : VarFam c v ω D S S') (k : ℤ × ℤ) {u : ℂ} (hu : u ∈ D) :
    wV c ω k u + I * lamK ω k * tV c ω k u = v k * psi0 u ^ 2 / 2 - nV c ω k u := by
  have H0 := H.modes 0 zero_mem_ball_one
  obtain ⟨hconv, -, -⟩ := weighted_conv_le zero_le_one H0.S0 H0.S0 H0.Ss H0.Ss
  -- the derivative of the quadratic term
  have hder : ∀ z ∈ ball (0 : ℂ) 1, ∀ k, HasDerivAt (fun z => WT (c z) ω k u)
      (deriv (fun z => WT (c z) ω k u) z) z := fun z hz k =>
    ((H.parW k u hu).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  obtain ⟨h1, -⟩ := hasDerivAt_tsum2 (isOpen_ball : IsOpen (ball (0 : ℂ) 1))
    (b := fun l => mWeight u ^ 2 * (S l * S (k - l))) ((hconv k).mul_left _)
    (F := fun l z => WT (c z) ω l u * WT (c z) ω (k - l) u)
    (G := fun l z => deriv (fun z => WT (c z) ω l u) z * WT (c z) ω (k - l) u
      + WT (c z) ω l u * deriv (fun z => WT (c z) ω (k - l) u) z)
    (fun l z hz => (hder z hz l).mul (hder z hz (k - l))) (fun l z hz => by
      have H1 := H.modes z hz
      rw [norm_mul]
      calc _ ≤ (mWeight u * S l) * (mWeight u * S (k - l)) :=
            mul_le_mul (H1.bW l u hu) (H1.bW (k - l) u hu) (norm_nonneg _)
              (mul_nonneg (mWeight_nonneg u) (H1.S0 l))
        _ = _ := by ring) zero_mem_ball_one
  have hs1 : Summable fun l => wV c ω l u * WT (c 0) ω (k - l) u := by
    refine Summable.of_norm_bounded ((hconv k).mul_left (2 * mWeight u ^ 2)) fun l => ?_
    rw [norm_mul]
    calc _ ≤ (mWeight u * (2 * S l)) * (mWeight u * S (k - l)) :=
          mul_le_mul (H.bounds l hu).1 (H0.bW (k - l) u hu) (norm_nonneg _)
            (mul_nonneg (mWeight_nonneg u) (by linarith [H0.S0 l]))
      _ = _ := by ring
  have hs2 : Summable fun l => WT (c 0) ω l u * wV c ω (k - l) u := by
    refine Summable.of_norm_bounded ((hconv k).mul_left (2 * mWeight u ^ 2)) fun l => ?_
    rw [norm_mul]
    calc _ ≤ (mWeight u * S l) * (mWeight u * (2 * S (k - l))) :=
          mul_le_mul (H0.bW l u hu) (H.bounds (k - l) hu).1 (norm_nonneg _)
            (mul_nonneg (mWeight_nonneg u) (H0.S0 l))
      _ = _ := by ring
  have e1 : ∑' l, wV c ω l u * WT (c 0) ω (k - l) u = ∑' l, WT (c 0) ω l u * wV c ω (k - l) u := by
    rw [← (Equiv.subLeft k).tsum_eq fun l => WT (c 0) ω l u * wV c ω (k - l) u]
    refine tsum_congr fun l => ?_
    simp only [Equiv.subLeft_apply, sub_sub_cancel]
    ring
  have h2 : HasDerivAt (fun z => ∑' l, WT (c z) ω l u * WT (c z) ω (k - l) u)
      (2 * ∑' l, WT (c 0) ω l u * wV c ω (k - l) u) 0 := by
    refine h1.congr_deriv ?_
    change ∑' l, (wV c ω l u * WT (c 0) ω (k - l) u + WT (c 0) ω l u * wV c ω (k - l) u) = _
    rw [hs1.tsum_add hs2, e1]
    ring
  have h3 := (H.derivW k hu).add ((H.derivT k hu).const_mul (I * lamK ω k))
  have h4 := (((H.prof k).mul_const (psi0 u ^ 2)).div_const 2).sub (h2.div_const (2 * psi0 u ^ 2))
  have h5 : (fun z => WT (c z) ω k u + I * lamK ω k * T1T (c z) ω k u) =ᶠ[𝓝 0]
      fun z => c z k * psi0 u ^ 2 / 2
        - (∑' l, WT (c z) ω l u * WT (c z) ω (k - l) u) / (2 * psi0 u ^ 2) := by
    filter_upwards [isOpen_ball.mem_nhds zero_mem_ball_one] with z hz
    exact (H.modes z hz).eq k u hu
  have h6 := h3.unique (h4.congr_of_eventuallyEq h5)
  rw [h6]
  unfold nV
  rw [mul_div_mul_left _ _ two_ne_zero]

end

/-! ## The bounds in the weight `|ψ₀|²` -/

section

variable {c : ℂ → ℤ × ℤ → ℂ} {v : ℤ × ℤ → ℂ} {ω : ℝ × ℝ} {κ h : ℝ} {S S' : ℤ × ℤ → ℝ}

theorem VarFam.wV_diff (H : VarFam c v ω (Dloc 1 ∪ Dout 2 κ h) S S') (hκh : 0 < κ * h)
    (k : ℤ × ℤ) : DifferentiableOn ℂ (tV c ω k) (Dloc 1 ∪ Dout 2 κ h) ∧
      DifferentiableOn ℂ (wV c ω k) (Dloc 1 ∪ Dout 2 κ h) := by
  obtain ⟨M₁, -, hmbd⟩ := mWeight_bounded_D one_pos one_lt_two
  have hd := fun u hu => H.tV_hasDerivAt isOpen_D (hmbd κ h hκh) k (u := u) hu
  have h1 : DifferentiableOn ℂ (tV c ω k) (Dloc 1 ∪ Dout 2 κ h) := fun u hu =>
    (hd u hu).differentiableAt.differentiableWithinAt
  exact ⟨h1, (h1.deriv isOpen_D).congr fun u hu => (hd u hu).deriv.symm⟩

/-- **The solution of the linearized equation**: `t_k = v_k G_λ[ψ₀²/2] - G_λ[n_k]`,
`w_k = v_k B_λ[ψ₀²/2] - B_λ[n_k]`. -/
theorem VarFam.tV_eq_Glam (H : VarFam c v ω (Dloc 1 ∪ Dout 2 κ h) S S') (hκh : 0 < κ * h)
    (k : ℤ × ℤ) {u : ℂ} (hu : u ∈ Dloc 1 ∪ Dout 2 κ h) :
    tV c ω k u = v k * gA ω k u - Glam (lamK ω k) (nV c ω k) u ∧
      wV c ω k u = v k * bA ω k u - Blam (lamK ω k) (nV c ω k) u := by
  obtain ⟨M₁, -, hmbd⟩ := mWeight_bounded_D one_pos one_lt_two
  have H0 := H.modes 0 zero_mem_ball_one
  obtain ⟨ht, hw⟩ := H.wV_diff hκh k
  have hd := fun u hu => H.tV_hasDerivAt isOpen_D (hmbd κ h hκh) k (u := u) hu
  have hS : 0 ≤ 2 * S k := by linarith [H0.S0 k]
  have hS' : 0 ≤ 2 * S' k := by linarith [H0.S'0 k]
  have hbt := fun s hs => (H.bounds k (u := s) hs).2
  have hbw := fun s hs => (H.bounds k (u := s) hs).1
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = lamK ω k := ⟨_, rfl⟩
  -- `G[w] = t - iλ G[t]`
  have h1 : Glam lam (wV c ω k) u = tV c ω k u - I * lam * Glam lam (tV c ω k) u := by
    have h2 := Glam_deriv one_pos one_lt_two hκh lam hS' hS ht hbt (fun s hs => by
      rw [(hd s hs).deriv]
      exact hbw s hs) hu
    have h3 : Glam lam (deriv (tV c ω k)) u = Glam lam (wV c ω k) u :=
      Glam_congr one_lt_two lam (fun s hs => (hd s hs).deriv) hu
    rw [← h3, h2]
    rfl
  -- `G[w + iλ t] = t`
  have hnI : ∀ x : ℂ, ‖-(I * lam) * x‖ = |lam| * ‖x‖ := fun x => by
    rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
  have hS'' : 0 ≤ |lam| * (2 * S' k) := by positivity
  have h2 := Glam_sub one_pos one_lt_two hκh lam hS hS'' hw (ht.const_mul (-(I * lam))) hbw
    (fun s hs => by
      rw [hnI]
      calc |lam| * ‖tV c ω k s‖ ≤ |lam| * (mWeight s * (2 * S' k)) :=
            mul_le_mul_of_nonneg_left (hbt s hs) (abs_nonneg _)
        _ = _ := by ring) hu
  rw [Glam_const_mul, h1] at h2
  -- the equation
  have heq : ∀ s ∈ Dloc 1 ∪ Dout 2 κ h, wV c ω k s - -(I * lam) * tV c ω k s
      = v k * AC 1 s - nV c ω k s := fun s hs => by
    have h3 := H.wV_eq k hs
    rw [← hlam] at h3
    rw [AC_one]
    linear_combination h3
  have hAd : DifferentiableOn ℂ (AC 1) (Dloc 1 ∪ Dout 2 κ h) :=
    AC_differentiableOn one_pos hκh.le 1
  have hAb : ∀ s ∈ Dloc 1 ∪ Dout 2 κ h, ‖v k * AC 1 s‖ ≤ mWeight s * ‖v k‖ := fun s _ => by
    have := norm_AC_le 1 s
    rw [norm_one, mul_one] at this
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  have hnn : ∀ s ∈ Dloc 1 ∪ Dout 2 κ h,
      nV c ω k s = v k * AC 1 s - (wV c ω k s - -(I * lam) * tV c ω k s) := fun s hs => by
    rw [heq s hs]
    ring
  have hnd : DifferentiableOn ℂ (nV c ω k) (Dloc 1 ∪ Dout 2 κ h) :=
    ((hAd.const_mul (v k)).sub (hw.sub (ht.const_mul (-(I * lam))))).congr hnn
  have hnb : ∀ s ∈ Dloc 1 ∪ Dout 2 κ h,
      ‖nV c ω k s‖ ≤ mWeight s * (‖v k‖ + (2 * S k + |lam| * (2 * S' k))) := fun s hs => by
    rw [hnn s hs]
    refine (norm_sub_le _ _).trans ?_
    have h3 : ‖-(I * lam) * tV c ω k s‖ ≤ |lam| * (mWeight s * (2 * S' k)) := by
      rw [hnI]
      exact mul_le_mul_of_nonneg_left (hbt s hs) (abs_nonneg _)
    have h4 := norm_sub_le (wV c ω k s) (-(I * lam) * tV c ω k s)
    have h5 := hAb s hs
    have h6 := hbw s hs
    linarith
  have h4 := Glam_sub one_pos one_lt_two hκh lam (norm_nonneg (v k)) (by positivity)
    (hAd.const_mul (v k)) hnd hAb hnb hu
  rw [Glam_const_mul] at h4
  have h5 : Glam lam (fun s => wV c ω k s - -(I * lam) * tV c ω k s) u
      = Glam lam (fun s => v k * AC 1 s - nV c ω k s) u := Glam_congr one_lt_two lam heq hu
  rw [h4, h2] at h5
  have h6 : tV c ω k u = v k * gA ω k u - Glam lam (nV c ω k) u := by
    unfold gA
    rw [← hlam, ← h5]
    ring
  rw [← hlam]
  refine ⟨h6, ?_⟩
  have h7 := heq u hu
  rw [h6] at h7
  unfold bA Blam
  rw [← hlam]
  unfold gA at h7
  rw [← hlam] at h7
  linear_combination h7

/-- **The bounds of the derivatives of the modes in the weight `|ψ₀|²`** for a small background,
`|W⁰_k| ≤ |ψ₀|² s_k`, `C ‖s‖ ≤ 1/2`: `|w_k| ≤ |ψ₀|² β_k`, `|n_k| ≤ |ψ₀|² (s ⋆ β)_k`,
`‖β‖ ≤ 2C ‖v‖`. If `v_k = 0` for `k ∈ P` and the shifts by the harmonics of the background preserve
`P`, then `β_k = 0` for `k ∈ P`. -/
theorem VarFam.psi : ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ → ℤ × ℤ → ℂ} {v : ℤ × ℤ → ℂ} {ω : ℝ × ℝ} {κ h : ℝ}
    {S S' : ℤ × ℤ → ℝ}, VarFam c v ω (Dloc 1 ∪ Dout 2 κ h) S S' → 0 < h → 0 < κ * h → κ * h ≤ 1 →
    ∀ s : ℤ × ℤ → ℝ, (∀ k, 0 ≤ s k) → Summable (fun k => wtS 1 k * s k) → C * nrmS 1 s ≤ 1 / 2 →
    (∀ k, ∀ u ∈ Dloc 1 ∪ Dout 2 κ h, ‖WT (c 0) ω k u‖ ≤ ‖psi0 u‖ ^ 2 * s k) →
    Summable (fun k => wtS 1 k * ‖v k‖) →
    ∃ β : ℤ × ℤ → ℝ, (∀ k, 0 ≤ β k) ∧ Summable (fun k => wtS 1 k * β k) ∧
      nrmS 1 β ≤ 2 * C * nrmS 1 (fun k => ‖v k‖) ∧
      (∀ k, ∀ u ∈ Dloc 1 ∪ Dout 2 κ h, ‖wV c ω k u‖ ≤ ‖psi0 u‖ ^ 2 * β k ∧
        ‖nV c ω k u‖ ≤ ‖psi0 u‖ ^ 2 * convS s β k) ∧
      ∀ P : ℤ × ℤ → Prop, (∀ k, P k → v k = 0) → (∀ k l, P k → s l ≠ 0 → P (k - l)) →
        ∀ k, P k → β k = 0 := by
  obtain ⟨C, hC, hpsi⟩ := psi_bounds one_pos one_lt_two
  obtain ⟨C₃, hC₃, hm3⟩ := weight_m3 one_pos one_lt_two
  have hC0 : 0 < C := by linarith
  refine ⟨C, hC, fun {c v ω κ h S S'} H hh hκh hκh1 s hs0 hss hsm hW hv => ?_⟩
  have H0 := H.modes 0 zero_mem_ball_one
  have h0D : (-1 - 1 : ℂ) ∈ Dloc 1 ∪ Dout 2 κ h := by
    left
    change (-1 - 1 : ℂ).re < -1
    simp
  have hψ : ∀ u ∈ Dloc 1 ∪ Dout 2 κ h, 0 < ‖psi0 u‖ ^ 2 := fun u hu =>
    pow_pos (norm_pos_iff.mpr (div_ne_zero two_ne_zero
      (cosh_ne_zero_of_D zero_le_one hκh.le hu))) 2
  have hmψ : ∀ u ∈ Dloc 1 ∪ Dout 2 κ h, mWeight u ≤ ‖psi0 u‖ ^ 2 * (C₃ / (κ * h)) :=
    fun u hu => mul_le_mul_of_nonneg_left (hm3 κ h hκh hκh1 u hu) (by positivity)
  obtain ⟨a, ha⟩ : ∃ a : ℤ × ℤ → ℝ, a = fun k => C₃ / (κ * h) * (2 * S k) := ⟨_, rfl⟩
  have hwa : ∀ k, ∀ u ∈ Dloc 1 ∪ Dout 2 κ h, ‖wV c ω k u‖ / ‖psi0 u‖ ^ 2 ≤ a k := by
    intro k u hu
    rw [div_le_iff₀ (hψ u hu), ha]
    refine ((H.bounds k hu).1).trans ?_
    calc mWeight u * (2 * S k) ≤ ‖psi0 u‖ ^ 2 * (C₃ / (κ * h)) * (2 * S k) :=
          mul_le_mul_of_nonneg_right (hmψ u hu) (by linarith [H0.S0 k])
      _ = _ := by ring
  obtain ⟨β, hβ⟩ : ∃ β : ℤ × ℤ → ℝ,
      β = fun k => ⨆ u : (Dloc 1 ∪ Dout 2 κ h : Set ℂ), ‖wV c ω k u‖ / ‖psi0 u‖ ^ 2 := ⟨_, rfl⟩
  have hbdd : ∀ k, BddAbove (range fun u : (Dloc 1 ∪ Dout 2 κ h : Set ℂ) =>
      ‖wV c ω k u‖ / ‖psi0 u‖ ^ 2) := fun k => ⟨a k, by
    rintro x ⟨u, rfl⟩
    exact hwa k u u.property⟩
  have : Nonempty (Dloc 1 ∪ Dout 2 κ h : Set ℂ) := ⟨⟨_, h0D⟩⟩
  have hβ1 : ∀ k, ∀ u ∈ Dloc 1 ∪ Dout 2 κ h, ‖wV c ω k u‖ ≤ ‖psi0 u‖ ^ 2 * β k := by
    intro k u hu
    have h1 : ‖wV c ω k u‖ / ‖psi0 u‖ ^ 2 ≤ β k := by
      rw [hβ]
      exact le_ciSup (hbdd k) ⟨u, hu⟩
    rwa [div_le_iff₀ (hψ u hu), mul_comm] at h1
  have hβ0 : ∀ k, 0 ≤ β k := fun k =>
    nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (hβ1 k _ h0D)) (hψ _ h0D)
  have hβa : ∀ k, β k ≤ a k := fun k => by
    rw [hβ]
    exact ciSup_le fun u => hwa k u u.property
  have hβs : Summable fun k => wtS 1 k * β k := by
    have h1 : Summable fun k => wtS 1 k * a k := by
      refine (H0.Ss.mul_left (C₃ / (κ * h) * 2)).congr fun k => ?_
      rw [ha]
      ring
    exact h1.of_nonneg_of_le (fun k => mul_nonneg (wtS_pos 1 k).le (hβ0 k))
      fun k => mul_le_mul_of_nonneg_left (hβa k) (wtS_pos 1 k).le
  obtain ⟨hconv, hcs, hcn⟩ := weighted_conv_le zero_le_one hs0 hβ0 hss hβs
  have hc0 : ∀ k, 0 ≤ convS s β k := fun k =>
    tsum_nonneg fun l => mul_nonneg (hs0 l) (hβ0 (k - l))
  -- the quadratic term
  have hn : ∀ k, ∀ u ∈ Dloc 1 ∪ Dout 2 κ h, ‖nV c ω k u‖ ≤ ‖psi0 u‖ ^ 2 * convS s β k := by
    intro k u hu
    have hp := hψ u hu
    unfold nV
    rw [norm_div, norm_pow, div_le_iff₀ hp]
    have h1 : ‖∑' l, WT (c 0) ω l u * wV c ω (k - l) u‖ ≤ ‖psi0 u‖ ^ 2 * ‖psi0 u‖ ^ 2
        * convS s β k := by
      unfold convS
      rw [← tsum_mul_left]
      refine tsum_of_norm_bounded ((hconv k).mul_left (‖psi0 u‖ ^ 2 * ‖psi0 u‖ ^ 2)).hasSum
        fun l => ?_
      rw [norm_mul]
      calc _ ≤ (‖psi0 u‖ ^ 2 * s l) * (‖psi0 u‖ ^ 2 * β (k - l)) :=
            mul_le_mul (hW l u hu) (hβ1 (k - l) u hu) (norm_nonneg _) (mul_nonneg hp.le (hs0 l))
        _ = _ := by ring
    refine h1.trans (le_of_eq ?_)
    ring
  -- the inequality for `β`
  have hAC : ∀ u ∈ Dloc 1 ∪ Dout 2 κ h, ‖AC 1 u‖ ≤ ‖psi0 u‖ ^ 2 * 1 := fun u _ => by
    rw [AC_one, norm_div, norm_pow, Complex.norm_ofNat, mul_one]
    have : 0 ≤ ‖psi0 u‖ ^ 2 := by positivity
    linarith
  have hrec : ∀ k, β k ≤ C * ‖v k‖ + C * convS s β k := by
    intro k
    have h1 : ∀ u ∈ Dloc 1 ∪ Dout 2 κ h,
        ‖wV c ω k u‖ / ‖psi0 u‖ ^ 2 ≤ C * ‖v k‖ + C * convS s β k := by
      intro u hu
      rw [div_le_iff₀ (hψ u hu), (H.tV_eq_Glam hκh k hu).2]
      have b1 := (hpsi κ h hh hκh (lamK ω k) (AC 1) 1 zero_le_one hAC u hu).1
      have b2 := (hpsi κ h hh hκh (lamK ω k) (nV c ω k) (convS s β k) (hc0 k) (hn k) u hu).1
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      calc ‖v k‖ * ‖bA ω k u‖ + ‖Blam (lamK ω k) (nV c ω k) u‖
          ≤ ‖v k‖ * (‖psi0 u‖ ^ 2 * (C * 1)) + ‖psi0 u‖ ^ 2 * (C * convS s β k) :=
            add_le_add (mul_le_mul_of_nonneg_left b1 (norm_nonneg _)) b2
        _ = _ := by ring
    rw [hβ] at h1 ⊢
    exact ciSup_le fun u => h1 u u.property
  refine ⟨β, hβ0, hβs, ?_, fun k u hu => ⟨hβ1 k u hu, hn k u hu⟩, fun P hP hPs k hk => ?_⟩
  · -- the norm
    have hN0 : 0 ≤ nrmS 1 β := nrmS_nonneg hβ0
    have h1 : nrmS 1 β ≤ C * nrmS 1 (fun k => ‖v k‖) + C * nrmS 1 (convS s β) := by
      have h2 : HasSum (fun k => wtS 1 k * (C * ‖v k‖ + C * convS s β k))
          (C * nrmS 1 (fun k => ‖v k‖) + C * nrmS 1 (convS s β)) := by
        refine ((hv.hasSum.mul_left C).add (hcs.hasSum.mul_left C)).congr_fun fun k => ?_
        unfold convS
        ring
      exact hasSum_le (fun k => mul_le_mul_of_nonneg_left (hrec k) (wtS_pos 1 k).le) hβs.hasSum h2
    have h2 : nrmS 1 (convS s β) ≤ nrmS 1 s * nrmS 1 β := hcn
    have h3 : C * nrmS 1 (convS s β) ≤ 1 / 2 * nrmS 1 β := by
      calc C * nrmS 1 (convS s β) ≤ C * (nrmS 1 s * nrmS 1 β) := by gcongr
        _ = C * nrmS 1 s * nrmS 1 β := by ring
        _ ≤ 1 / 2 * nrmS 1 β := mul_le_mul_of_nonneg_right hsm hN0
    linarith
  · -- the harmonics in `P`
    classical
    obtain ⟨γ, hγ⟩ : ∃ γ : ℤ × ℤ → ℝ, γ = fun k => if P k then β k else 0 := ⟨_, rfl⟩
    have hγ0 : ∀ k, 0 ≤ γ k := fun k => by
      rw [hγ]
      simp only
      split_ifs
      · exact hβ0 k
      · exact le_rfl
    have hγβ : ∀ k, γ k ≤ β k := fun k => by
      rw [hγ]
      simp only
      split_ifs
      · exact le_rfl
      · exact hβ0 k
    have hγs : Summable fun k => wtS 1 k * γ k :=
      hβs.of_nonneg_of_le (fun k => mul_nonneg (wtS_pos 1 k).le (hγ0 k))
        fun k => mul_le_mul_of_nonneg_left (hγβ k) (wtS_pos 1 k).le
    obtain ⟨hconv', hcs', hcn'⟩ := weighted_conv_le zero_le_one hs0 hγ0 hss hγs
    have hγr : ∀ k, γ k ≤ C * convS s γ k := by
      intro k
      by_cases hk : P k
      · have h1 := hrec k
        rw [hP k hk, norm_zero, mul_zero, zero_add] at h1
        have h2 : convS s β k = convS s γ k := by
          unfold convS
          refine tsum_congr fun l => ?_
          rcases eq_or_ne (s l) 0 with h3 | h3
          · rw [h3, zero_mul, zero_mul]
          · rw [hγ]
            simp only
            rw [ite_eq_left (hPs k l hk h3)]
        rw [← h2, hγ]
        simp only
        rw [ite_eq_left hk]
        exact h1
      · have h1 : γ k = 0 := by
          rw [hγ]
          simp only
          rw [ite_eq_right hk]
        rw [h1]
        exact mul_nonneg hC0.le (tsum_nonneg fun l => mul_nonneg (hs0 l) (hγ0 (k - l)))
    have hN0 : 0 ≤ nrmS 1 γ := nrmS_nonneg hγ0
    have h1 : nrmS 1 γ ≤ C * nrmS 1 (convS s γ) := by
      have h2 : HasSum (fun k => wtS 1 k * (C * convS s γ k)) (C * nrmS 1 (convS s γ)) := by
        refine (hcs'.hasSum.mul_left C).congr_fun fun k => ?_
        unfold convS
        ring
      exact hasSum_le (fun k => mul_le_mul_of_nonneg_left (hγr k) (wtS_pos 1 k).le) hγs.hasSum h2
    have h2 : nrmS 1 (convS s γ) ≤ nrmS 1 s * nrmS 1 γ := hcn'
    have h3 : C * nrmS 1 (convS s γ) ≤ 1 / 2 * nrmS 1 γ := by
      calc C * nrmS 1 (convS s γ) ≤ C * (nrmS 1 s * nrmS 1 γ) := by gcongr
        _ = C * nrmS 1 s * nrmS 1 γ := by ring
        _ ≤ 1 / 2 * nrmS 1 γ := mul_le_mul_of_nonneg_right hsm hN0
    have h4 : nrmS 1 γ = 0 := by linarith
    have h5 : wtS 1 k * γ k ≤ nrmS 1 γ := hγs.le_tsum k fun j _ =>
      mul_nonneg (wtS_pos 1 j).le (hγ0 j)
    have h6 : γ k = 0 := by
      have h7 := wtS_pos 1 k
      have h8 := hγ0 k
      nlinarith
    rw [hγ] at h6
    simp only at h6
    rwa [ite_eq_left hk] at h6

end

end Two

end Separatrix.Dynamics
