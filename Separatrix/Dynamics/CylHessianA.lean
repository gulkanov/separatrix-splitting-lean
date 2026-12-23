module

public import Separatrix.Dynamics.CylHarmonics

/-!
# S7, part 1. The Hessian of `𝒟` at zero on a cylinder: the chain rule and the algebra

Let `D(u, x, θ)` be even and analytic at `0` and let `(1 + E)∂_uD + ν∂_xD + k∂_θD = 0` near `0`.
Then the vector `(e, ν, k)`, `e = 1 + E(0)`, is in the kernel of the Hessian of `D` at `0`. For an
analytic `G(b, θ)`, `G(0, 0) = 0`, the function `P(b, θ) = D(G(b, θ), b, θ)` has the second
derivatives `P_θθ = 𝓗[(G_θ, 0, 1), (G_θ, 0, 1)]`, `P_bθ = 𝓗[(G_b, 1, 0), (G_θ, 0, 1)]`.

* `s7_fderiv2_comp`: the second derivative of a composition at a critical point.
* `s7Hess`, `s7_hess_symm`, `s7_hess_kernel`: the Hessian form of `D`, its symmetry and its kernel.
* `s7_hes_section`: the entries of `∂²_α D(0, 0)` through the Hessian form.
* `s7_pull_second`: the second derivatives of `P`.
* `s7_det_algebra`: the determinant of `∂²_α D(0, 0)` through `P_θθ`, `P_bθ`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics.Cyl

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-- **The second derivative of a composition at a critical point**, for any normed spaces:
`D²(X ∘ b)(x)[u, v] = D²X(b x)[Db(x) u, Db(x) v]` if `DX(b x) = 0`. -/
theorem s7_fderiv2_comp {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] {X : E₂ → ℂ} {b : E₁ → E₂} {x : E₁}
    (hX : ContDiffAt ℂ 2 X (b x)) (hb : ContDiffAt ℂ 2 b x) (hcrit : fderiv ℂ X (b x) = 0)
    (u v : E₁) :
    fderiv ℂ (fderiv ℂ (X ∘ b)) x u v
      = fderiv ℂ (fderiv ℂ X) (b x) (fderiv ℂ b x u) (fderiv ℂ b x v) := by
  have hbc : ContinuousAt b x := hb.continuousAt
  have hXev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ X (b y) := by
    have h := (hX.eventually (by simp)).mono fun z hz => hz.differentiableAt (by simp)
    exact hbc.eventually h
  have hbev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ b y :=
    (hb.eventually (by simp)).mono fun z hz => hz.differentiableAt (by simp)
  have heq : fderiv ℂ (X ∘ b) =ᶠ[𝓝 x] fun y => (fderiv ℂ X (b y)).comp (fderiv ℂ b y) := by
    filter_upwards [hXev, hbev] with y h1 h2
    exact fderiv_comp y h1 h2
  rw [heq.fderiv_eq]
  have hdX : DifferentiableAt ℂ (fderiv ℂ X) (b x) :=
    (hX.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h1 : HasFDerivAt (fun y => fderiv ℂ X (b y))
      ((fderiv ℂ (fderiv ℂ X) (b x)).comp (fderiv ℂ b x)) x :=
    hdX.hasFDerivAt.comp x (hb.differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℂ b) (fderiv ℂ (fderiv ℂ b) x) x :=
    ((hb.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  rw [(h1.clm_comp h2).fderiv]
  simp [hcrit]

/-- The Hessian form of `D` at zero, `𝓗[v, w] = D²D(0)[v, w]`. -/
def s7Hess (D : ℂ × ℂ × ℂ → ℂ) : ℂ × ℂ × ℂ →L[ℂ] ℂ × ℂ × ℂ →L[ℂ] ℂ := fderiv ℂ (fderiv ℂ D) 0

/-- The second directional derivatives at zero are the values of the Hessian form. -/
theorem s7_dirD_dirD {D : ℂ × ℂ × ℂ → ℂ} (hD : AnalyticAt ℂ D 0) (v w : ℂ × ℂ × ℂ) :
    dirD v (dirD w D) 0 = s7Hess D v w := by
  have hd : DifferentiableAt ℂ (fderiv ℂ D) 0 := hD.fderiv.differentiableAt
  have h2 : HasFDerivAt (dirD w D)
      ((ContinuousLinearMap.apply ℂ ℂ w).comp (fderiv ℂ (fderiv ℂ D) 0)) 0 :=
    (ContinuousLinearMap.apply ℂ ℂ w).hasFDerivAt.comp 0 hd.hasFDerivAt
  change fderiv ℂ (dirD w D) 0 v = _
  rw [h2.fderiv]
  rfl

/-- The same for functions of two variables. -/
theorem s7_dir2_dir2 {P : ℂ × ℂ → ℂ} (hP : AnalyticAt ℂ P 0) (v w : ℂ × ℂ) :
    dir2 v (dir2 w P) 0 = fderiv ℂ (fderiv ℂ P) 0 v w := by
  have hd : DifferentiableAt ℂ (fderiv ℂ P) 0 := hP.fderiv.differentiableAt
  have h2 : HasFDerivAt (dir2 w P)
      ((ContinuousLinearMap.apply ℂ ℂ w).comp (fderiv ℂ (fderiv ℂ P) 0)) 0 :=
    (ContinuousLinearMap.apply ℂ ℂ w).hasFDerivAt.comp 0 hd.hasFDerivAt
  change fderiv ℂ (dir2 w P) 0 v = _
  rw [h2.fderiv]
  rfl

/-- The Hessian form is symmetric. -/
theorem s7_hess_symm {D : ℂ × ℂ × ℂ → ℂ} (hD : AnalyticAt ℂ D 0) (v w : ℂ × ℂ × ℂ) :
    s7Hess D v w = s7Hess D w v := by
  rw [← s7_dirD_dirD hD, ← s7_dirD_dirD hD]
  exact dirD_comm hD v w

/-- The derivative of an even function at zero vanishes. -/
theorem s7_crit {D : ℂ × ℂ × ℂ → ℂ} (hD : AnalyticAt ℂ D 0) (hev : ∀ p, D (-p) = D p) :
    fderiv ℂ D 0 = 0 := by
  have hd := hD.differentiableAt.hasFDerivAt
  have h1 : HasFDerivAt D (fderiv ℂ D 0) (-(0 : ℂ × ℂ × ℂ)) := by
    rw [neg_zero]
    exact hd
  have h2 := h1.comp (0 : ℂ × ℂ × ℂ) (hasFDerivAt_id (0 : ℂ × ℂ × ℂ)).neg
  have h3 : (D ∘ Neg.neg) = D := funext fun p => hev p
  rw [h3] at h2
  have h4 := h2.unique hd
  refine ContinuousLinearMap.ext fun v => ?_
  have h5 := congrArg (fun L : ℂ × ℂ × ℂ →L[ℂ] ℂ => L v) h4
  simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply,
    map_neg] at h5
  rw [zero_apply]
  linear_combination (-1 / 2 : ℂ) * h5

/-- **The kernel of the Hessian**: if `(1 + E)∂_uD + ν∂_xD + k∂_θD = 0` near zero and `D` is even,
then the vector `(1 + E(0), ν, k)` is in the kernel of the Hessian form. -/
theorem s7_hess_kernel {D E : ℂ × ℂ × ℂ → ℂ} (hD : AnalyticAt ℂ D 0) (hev : ∀ p, D (-p) = D p)
    (hE : AnalyticAt ℂ E 0) {ν k : ℂ}
    (htr : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ × ℂ),
      (1 + E p) * dirD (1, 0, 0) D p + dirD (0, ν, k) D p = 0) (v : ℂ × ℂ × ℂ) :
    s7Hess D v (1 + E 0, ν, k) = 0 := by
  have h1 := (analyticAt_dirD hD (1, 0, 0)).differentiableAt.hasFDerivAt
  have h2 := (analyticAt_dirD hD (0, ν, k)).differentiableAt.hasFDerivAt
  have h3 := (hE.differentiableAt.hasFDerivAt.const_add 1).mul h1
  have h4 := h3.add h2
  have h5 : HasFDerivAt (fun p => (1 + E p) * dirD (1, 0, 0) D p + dirD (0, ν, k) D p)
      (0 : ℂ × ℂ × ℂ →L[ℂ] ℂ) 0 :=
    (hasFDerivAt_const (0 : ℂ) (0 : ℂ × ℂ × ℂ)).congr_of_eventuallyEq htr
  have h6 := congrArg (fun L : ℂ × ℂ × ℂ →L[ℂ] ℂ => L v) (h4.unique h5)
  have h7 : dirD (1, 0, 0) D 0 = 0 := by
    unfold dirD
    rw [s7_crit hD hev]
    rfl
  have h8 : fderiv ℂ (dirD (1, 0, 0) D) 0 v = s7Hess D v (1, 0, 0) := s7_dirD_dirD hD v _
  have h9 : fderiv ℂ (dirD (0, ν, k) D) 0 v = s7Hess D v (0, ν, k) := s7_dirD_dirD hD v _
  simp only [add_apply, smul_apply, smul_eq_mul, zero_apply, h7, h8, h9, zero_mul, add_zero] at h6
  have e : ((1 + E 0, ν, k) : ℂ × ℂ × ℂ) = (1 + E 0) • ((1, 0, 0) : ℂ × ℂ × ℂ) + (0, ν, k) := by
    ext <;> simp
  rw [e, map_add, map_smul, smul_eq_mul]
  exact h6

/-- **The entries of `∂²_α D(0, 0)`** through the Hessian form. -/
theorem s7_hes_section {D : ℂ × ℂ × ℂ → ℂ} (hD : AnalyticAt ℂ D 0) (hev : ∀ p, D (-p) = D p) :
    hes11 (fun α => D (0, α)) = s7Hess D (0, 1, 0) (0, 1, 0) ∧
      hes12 (fun α => D (0, α)) = s7Hess D (0, 1, 0) (0, 0, 1) ∧
      hes22 (fun α => D (0, α)) = s7Hess D (0, 0, 1) (0, 0, 1) := by
  obtain ⟨L, hL⟩ : ∃ L : ℂ × ℂ →L[ℂ] ℂ × ℂ × ℂ, L = ContinuousLinearMap.inr ℂ ℂ (ℂ × ℂ) :=
    ⟨_, rfl⟩
  have hLa : ∀ α, L α = (0, α) := fun α => by rw [hL]; rfl
  have hL0 : L 0 = 0 := map_zero L
  have hD' : AnalyticAt ℂ D (L 0) := by rwa [hL0]
  have hP : AnalyticAt ℂ (fun α : ℂ × ℂ => D (0, α)) 0 := by
    have h1 := hD'.comp (L.analyticAt 0)
    have h2 : (D ∘ L) = fun α : ℂ × ℂ => D (0, α) := funext fun α => by
      rw [Function.comp_apply, hLa]
    rwa [h2] at h1
  have key : ∀ v w : ℂ × ℂ, dir2 v (dir2 w fun α : ℂ × ℂ => D (0, α)) 0
      = s7Hess D (0, v) (0, w) := by
    intro v w
    rw [s7_dir2_dir2 hP]
    have h1 := s7_fderiv2_comp (X := D) (b := L) (x := 0) hD'.contDiffAt
      L.contDiff.contDiffAt (by rw [hL0]; exact s7_crit hD hev) v w
    have h2 : (D ∘ L) = fun α : ℂ × ℂ => D (0, α) := funext fun α => by
      rw [Function.comp_apply, hLa]
    rw [h2, L.hasFDerivAt.fderiv, hL0, hLa, hLa] at h1
    exact h1
  obtain ⟨h1, h2, h3⟩ := Two.hes_eq_dir2 hP
  rw [h1, h2, h3, key, key, key]
  exact ⟨rfl, s7_hess_symm hD _ _, rfl⟩

/-- **The second derivatives of `P(b, θ) = D(G(b, θ), b, θ)` at zero.** -/
theorem s7_pull_second {D : ℂ × ℂ × ℂ → ℂ} (hD : AnalyticAt ℂ D 0) (hev : ∀ p, D (-p) = D p)
    {G : ℂ × ℂ → ℂ} (hG : AnalyticAt ℂ G 0) (hG0 : G 0 = 0) :
    deriv (deriv fun θ => D (G (0, θ), 0, θ)) 0
        = s7Hess D (deriv (fun θ => G (0, θ)) 0, 0, 1) (deriv (fun θ => G (0, θ)) 0, 0, 1) ∧
      deriv (fun b => deriv (fun θ => D (G (b, θ), b, θ)) 0) 0
        = s7Hess D (deriv (fun b => G (b, 0)) 0, 1, 0) (deriv (fun θ => G (0, θ)) 0, 0, 1) := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℂ × ℂ → ℂ × ℂ × ℂ, Φ = fun q => (G q, q) := ⟨_, rfl⟩
  have hΦ0 : Φ 0 = 0 := by
    rw [hΦ]
    change (G 0, (0 : ℂ × ℂ)) = 0
    rw [hG0]
    rfl
  have hΦa : AnalyticAt ℂ Φ 0 := by
    rw [hΦ]
    exact hG.prod analyticAt_id
  have hD' : AnalyticAt ℂ D (Φ 0) := by rwa [hΦ0]
  have hP : AnalyticAt ℂ (D ∘ Φ) 0 := hD'.comp hΦa
  have hΦd : ∀ v : ℂ × ℂ, fderiv ℂ Φ 0 v = (dir2 v G 0, v) := by
    intro v
    have h1 : HasFDerivAt Φ ((fderiv ℂ G 0).prod (ContinuousLinearMap.id ℂ (ℂ × ℂ))) 0 := by
      rw [hΦ]
      exact hG.differentiableAt.hasFDerivAt.prodMk (hasFDerivAt_id _)
    rw [h1.fderiv]
    rfl
  have key : ∀ v w : ℂ × ℂ, dir2 v (dir2 w (D ∘ Φ)) 0
      = s7Hess D (dir2 v G 0, v) (dir2 w G 0, w) := by
    intro v w
    rw [s7_dir2_dir2 hP, s7_fderiv2_comp (X := D) (b := Φ) (x := 0) hD'.contDiffAt
      hΦa.contDiffAt (by rw [hΦ0]; exact s7_crit hD hev) v w, hΦd, hΦd, hΦ0]
    rfl
  have hGb : deriv (fun b => G (b, 0)) 0 = dir2 (1, 0) G 0 :=
    (hasDerivAt_dir2_fst (f := G) (x := 0) (θ := 0) hG.differentiableAt).deriv
  have hGθ : deriv (fun θ => G (0, θ)) 0 = dir2 (0, 1) G 0 :=
    (hasDerivAt_dir2_snd (f := G) (x := 0) (θ := 0) hG.differentiableAt).deriv
  rw [hGb, hGθ]
  constructor
  · have h1 := (Two.hes_eq_dir2 hP).2.2
    rw [key] at h1
    rw [← h1, hΦ]
    rfl
  · have hb : Tendsto (fun b : ℂ => ((b, 0) : ℂ × ℂ)) (𝓝 0) (𝓝 0) := by
      have : Continuous fun b : ℂ => ((b, 0) : ℂ × ℂ) := by fun_prop
      exact this.tendsto 0
    have h1 : (fun b => deriv (fun θ => D (G (b, θ), b, θ)) 0)
        =ᶠ[𝓝 0] fun b => dir2 (0, 1) (D ∘ Φ) (b, 0) := by
      filter_upwards [hb.eventually hP.eventually_analyticAt] with b hb'
      have h2 := (hasDerivAt_dir2_snd hb'.differentiableAt).deriv
      rw [← h2, hΦ]
      rfl
    rw [h1.deriv_eq, ← key]
    exact (hasDerivAt_dir2_fst (analyticAt_dir2 hP (0, 1)).differentiableAt).deriv

/-- **The algebra of the determinant.** `H` is a symmetric bilinear form on `ℂ³` with the vector
`(e, ν, k)` in the kernel; `a₁₁, a₁₂, a₂₂` are its entries for `e_x, e_θ`; `Q = H[w, w]`,
`R = H[w', w]` with `w = (g, 0, 1)`, `w' = (g', 1, 0)`. With `J = e - kg` and
`X = -νg a₁₁ + J a₁₂`: `J²(a₁₁a₂₂ - a₁₂²) = e²a₁₁Q - X²` and `(e - kg - νg')X = e(JR + kg'Q)`. -/
theorem s7_det_algebra (H : ℂ × ℂ × ℂ →L[ℂ] ℂ × ℂ × ℂ →L[ℂ] ℂ) (hs : ∀ v w, H v w = H w v)
    {e ν k : ℂ} (he : e ≠ 0) (hker : ∀ v, H v (e, ν, k) = 0) (g g' : ℂ) :
    ∃ X : ℂ,
      (e - k * g) ^ 2 * (H (0, 1, 0) (0, 1, 0) * H (0, 0, 1) (0, 0, 1) - H (0, 1, 0) (0, 0, 1) ^ 2)
          = e ^ 2 * H (0, 1, 0) (0, 1, 0) * H (g, 0, 1) (g, 0, 1) - X ^ 2 ∧
        (e - k * g - ν * g') * X
          = e * ((e - k * g) * H (g', 1, 0) (g, 0, 1) + k * g' * H (g, 0, 1) (g, 0, 1)) ∧
        e ^ 2 * H (g, 0, 1) (g, 0, 1) = ν ^ 2 * g ^ 2 * H (0, 1, 0) (0, 1, 0)
          - 2 * ν * g * (e - k * g) * H (0, 1, 0) (0, 0, 1)
          + (e - k * g) ^ 2 * H (0, 0, 1) (0, 0, 1) := by
  have ex : ∀ a b c : ℂ, ((a, b, c) : ℂ × ℂ × ℂ) = a • ((1, 0, 0) : ℂ × ℂ × ℂ)
      + b • ((0, 1, 0) : ℂ × ℂ × ℂ) + c • ((0, 0, 1) : ℂ × ℂ × ℂ) := by
    intro a b c
    ext <;> simp
  obtain ⟨a00, h00⟩ : ∃ a, a = H (1, 0, 0) (1, 0, 0) := ⟨_, rfl⟩
  obtain ⟨a01, h01⟩ : ∃ a, a = H (1, 0, 0) (0, 1, 0) := ⟨_, rfl⟩
  obtain ⟨a02, h02⟩ : ∃ a, a = H (1, 0, 0) (0, 0, 1) := ⟨_, rfl⟩
  obtain ⟨a11, h11⟩ : ∃ a, a = H (0, 1, 0) (0, 1, 0) := ⟨_, rfl⟩
  obtain ⟨a12, h12⟩ : ∃ a, a = H (0, 1, 0) (0, 0, 1) := ⟨_, rfl⟩
  obtain ⟨a22, h22⟩ : ∃ a, a = H (0, 0, 1) (0, 0, 1) := ⟨_, rfl⟩
  have hb : ∀ a b c a' b' c' : ℂ, H (a, b, c) (a', b', c')
      = a * a' * a00 + (a * b' + b * a') * a01 + (a * c' + c * a') * a02 + b * b' * a11
        + (b * c' + c * b') * a12 + c * c' * a22 := by
    intro a b c a' b' c'
    rw [ex a b c, ex a' b' c']
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    rw [hs (0, 1, 0) (1, 0, 0), hs (0, 0, 1) (1, 0, 0), hs (0, 0, 1) (0, 1, 0), ← h00, ← h01,
      ← h02, ← h11, ← h12, ← h22]
    ring
  have k0 := hker (1, 0, 0)
  have k1 := hker (0, 1, 0)
  have k2 := hker (0, 0, 1)
  rw [hb] at k0 k1 k2
  rw [← h11, ← h12, ← h22, hb, hb]
  have m1 : e * a01 = -(ν * a11 + k * a12) := by linear_combination k1
  have m2 : e * a02 = -(ν * a12 + k * a22) := by linear_combination k2
  have m0 : e ^ 2 * a00 = ν ^ 2 * a11 + 2 * ν * k * a12 + k ^ 2 * a22 := by
    linear_combination e * k0 - ν * m1 - k * m2
  have e3 : e ^ 2 * (g * g * a00 + (g * 0 + 0 * g) * a01 + (g * 1 + 1 * g) * a02 + 0 * 0 * a11
      + (0 * 1 + 1 * 0) * a12 + 1 * 1 * a22) = ν ^ 2 * g ^ 2 * a11
        - 2 * ν * g * (e - k * g) * a12 + (e - k * g) ^ 2 * a22 := by
    linear_combination g ^ 2 * m0 + 2 * g * e * m2
  have e4 : e ^ 2 * (g' * g * a00 + (g' * 0 + 1 * g) * a01 + (g' * 1 + 0 * g) * a02 + 1 * 0 * a11
      + (1 * 1 + 0 * 0) * a12 + 0 * 1 * a22) = -(ν * g) * (e - ν * g') * a11
        + ((e - ν * g') * (e - k * g) + k * g' * ν * g) * a12 - k * g' * (e - k * g) * a22 := by
    linear_combination g' * g * m0 + g * e * m1 + g' * e * m2
  refine ⟨-(ν * g) * a11 + (e - k * g) * a12, ?_, ?_, e3⟩
  · linear_combination -a11 * e3
  · refine mul_left_cancel₀ he ?_
    linear_combination -(e - k * g) * e4 - k * g' * e3

end Separatrix.Dynamics.Cyl
