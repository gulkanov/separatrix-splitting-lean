module

public import Separatrix.Dynamics.TwoModes
public import Separatrix.Dynamics.Prop86TSol
public import Separatrix.Dynamics.Formula105Holo
public import Separatrix.Dynamics.AngleInverse

/-!
# The solution of the Hamilton–Jacobi equation with the weak term

The problem with the weak term. From the modes of `Dynamics/TwoModes.lean` the function
`T(u, x, θ) = 4 tanh u + Σ_k T₁,k(u) e^{i(k₁x + k₂θ)}` is assembled. For the profile
`K(α) = 1 + zM(θ) + τ f(x, θ)` it is the generating function of the unstable manifold of (2.7) with
the weak term `V = τf`.

* `eK`: `e^{ik·α}`; `hasDerivAt_tsum2`, `tsum_mul_tsum2`: termwise differentiation and the Cauchy
  product over `ℤ²`.
* `Modes`: the mode equations and bounds for one profile; `TF`: the function `T`; `wF`: `∂_u T`.
* `TF_derivs`: the partial derivatives; `TF_analytic`: joint analyticity (Osgood's lemma).
* `IsSol`: a solution of (6.4) on `D × 𝕋²_σ` with the bounds `|∂_u T - ψ₀²| ≤ m B`,
  `|T - 4 tanh u| ≤ m B'`; `Modes.isSol`.
* `cMf`, `KMf`: the profile `zM(θ) + τ f(x, θ)`; `exists_two_modes`: **the solution for small `h`**:
  `K₀ (h + r) ≤ κh ≤ 1`, then for `|z| ≤ R₀`, `|τ| ≤ r` and every real `ν` the function `TF` is a
  solution on `(D^loc ∪ D^out) × 𝕋²_σ` with `B = C (h + r)`, `B' = C`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel

/-- `f(x, θ) = Σ_{j,ℓ} f̂_{j,ℓ} e^{i(jx + ℓθ)}` at complex arguments. -/
def TrigPoly2.evalC (f : TrigPoly2) (α : ℂ × ℂ) : ℂ :=
  ∑ j ∈ Finset.Icc (-(f.deg : ℤ)) f.deg, ∑ ℓ ∈ Finset.Icc (-(f.deg : ℤ)) f.deg,
    (f.coeff (j, ℓ) : ℂ) * cexp (I * (j * α.1 + ℓ * α.2))

namespace Two

/-- `e^{ik·α}`. -/
def eK (k : ℤ × ℤ) (α : ℂ × ℂ) : ℂ := cexp (I * (k.1 * α.1 + k.2 * α.2))

theorem norm_eK_le {σ : ℝ} {α : ℂ × ℂ} (hα : α ∈ polyStrip σ) (k : ℤ × ℤ) :
    ‖eK k α‖ ≤ wtS σ k := norm_cexp_le hα.1.le hα.2.le

theorem eK_add (k l : ℤ × ℤ) (α : ℂ × ℂ) : eK (k + l) α = eK k α * eK l α := by
  unfold eK
  rw [← Complex.exp_add]
  congr 1
  push_cast [Prod.fst_add, Prod.snd_add]
  ring

theorem hasDerivAt_eK_fst (k : ℤ × ℤ) (x θ : ℂ) :
    HasDerivAt (fun x' => eK k (x', θ)) (I * k.1 * eK k (x, θ)) x := by
  have h0 : HasDerivAt (fun w : ℂ => I * (k.1 * w + k.2 * θ)) (I * k.1) x := by
    have := (((hasDerivAt_id x).const_mul (k.1 : ℂ)).add_const ((k.2 : ℂ) * θ)).const_mul I
    simpa using this
  refine h0.cexp.congr_deriv ?_
  unfold eK
  ring

theorem hasDerivAt_eK_snd (k : ℤ × ℤ) (x θ : ℂ) :
    HasDerivAt (fun θ' => eK k (x, θ')) (I * k.2 * eK k (x, θ)) θ := by
  have h0 : HasDerivAt (fun w : ℂ => I * (k.1 * x + k.2 * w)) (I * k.2) θ := by
    have := (((hasDerivAt_id θ).const_mul (k.2 : ℂ)).const_add ((k.1 : ℂ) * x)).const_mul I
    simpa using this
  refine h0.cexp.congr_deriv ?_
  unfold eK
  ring

/-- **Termwise differentiation** of a series of holomorphic functions over `ℤ²`. -/
theorem hasDerivAt_tsum2 {U : Set ℂ} (hU : IsOpen U) {F G : ℤ × ℤ → ℂ → ℂ} {b : ℤ × ℤ → ℝ}
    (hb : Summable b) (hF : ∀ k, ∀ x ∈ U, HasDerivAt (F k) (G k x) x)
    (hFb : ∀ k, ∀ x ∈ U, ‖F k x‖ ≤ b k) {x : ℂ} (hx : x ∈ U) :
    HasDerivAt (fun y => ∑' k, F k y) (∑' k, G k x) x ∧ Summable fun k => G k x := by
  have hd : ∀ k, DifferentiableOn ℂ (F k) U := fun k y hy =>
    (hF k y hy).differentiableAt.differentiableWithinAt
  have hsum : DifferentiableOn ℂ (fun y => ∑' k, F k y) U :=
    differentiableOn_tsum_of_summable_norm hb hd hU hFb
  have h1 := hasSum_deriv_of_summable_norm hb hd hU hFb hx
  have h2 : (fun k => deriv (F k) x) = fun k => G k x := funext fun k => (hF k x hx).deriv
  rw [h2] at h1
  refine ⟨?_, h1.summable⟩
  rw [h1.tsum_eq]
  exact (hsum.differentiableAt (hU.mem_nhds hx)).hasDerivAt

/-- **The Cauchy product over `ℤ²`**. -/
theorem tsum_mul_tsum2 {a b : ℤ × ℤ → ℂ} (ha : Summable fun k => ‖a k‖)
    (hb : Summable fun k => ‖b k‖) :
    (∑' k, a k) * (∑' k, b k) = ∑' k, ∑' l, a l * b (k - l) := by
  rw [tsum_mul_tsum_of_summable_norm ha hb]
  have hP : Summable fun p : (ℤ × ℤ) × (ℤ × ℤ) => a p.1 * b p.2 :=
    (summable_mul_of_summable_norm ha hb)
  have hG : Summable ((fun p : (ℤ × ℤ) × (ℤ × ℤ) => a p.1 * b p.2) ∘ convEquiv) :=
    (convEquiv.summable_iff).mpr hP
  have e : ∑' p : (ℤ × ℤ) × (ℤ × ℤ), a p.1 * b p.2
      = ∑' p, ((fun p : (ℤ × ℤ) × (ℤ × ℤ) => a p.1 * b p.2) ∘ convEquiv) p :=
    (convEquiv.tsum_eq (fun p : (ℤ × ℤ) × (ℤ × ℤ) => a p.1 * b p.2)).symm
  rw [e, hG.tsum_prod]
  rfl

/-- **The mode equations and the bounds** of the modes for one profile `c` on `D`. -/
structure Modes (c : ℤ × ℤ → ℂ) (ω : ℝ × ℝ) (D : Set ℂ) (σ : ℝ) (S S' : ℤ × ℤ → ℝ) : Prop where
  S0 : ∀ k, 0 ≤ S k
  S'0 : ∀ k, 0 ≤ S' k
  Ss : Summable fun k => wtS σ k * S k
  S's : Summable fun k => wtS σ k * S' k
  dT : ∀ k, ∀ u ∈ D, HasDerivAt (T1T c ω k) (WT c ω k u) u
  eq : ∀ k, ∀ u ∈ D, WT c ω k u + I * lamK ω k * T1T c ω k u
    = c k * psi0 u ^ 2 / 2 - (∑' l, WT c ω l u * WT c ω (k - l) u) / (2 * psi0 u ^ 2)
  bW : ∀ k, ∀ u ∈ D, ‖WT c ω k u‖ ≤ mWeight u * S k
  bT : ∀ k, ∀ u ∈ D, ‖T1T c ω k u‖ ≤ mWeight u * S' k

/-- **The solution** `T(u, x, θ) = 4 tanh u + Σ_k T₁,k(u) e^{ik·α}`. -/
def TF (c : ℤ × ℤ → ℂ) (ω : ℝ × ℝ) (p : ℂ × ℂ × ℂ) : ℂ :=
  4 * Complex.tanh p.1 + ∑' k, T1T c ω k p.1 * eK k p.2

/-- `∂_u T = ψ₀² + Σ_k W_k(u) e^{ik·α}`. -/
def wF (c : ℤ × ℤ → ℂ) (ω : ℝ × ℝ) (p : ℂ × ℂ × ℂ) : ℂ :=
  psi0 p.1 ^ 2 + ∑' k, WT c ω k p.1 * eK k p.2

theorem mWeight_nonneg (u : ℂ) : 0 ≤ mWeight u := by unfold mWeight; positivity

section

variable {c : ℤ × ℤ → ℂ} {ω : ℝ × ℝ} {D : Set ℂ} {σ : ℝ} {S S' : ℤ × ℤ → ℝ}

/-- The series of a family dominated by `m S` on the strip. -/
theorem summable_modes {W : ℤ × ℤ → ℂ → ℂ} (hSs : Summable fun k => wtS σ k * S k)
    (hb : ∀ k, ∀ u ∈ D, ‖W k u‖ ≤ mWeight u * S k) {u : ℂ} (hu : u ∈ D) {α : ℂ × ℂ}
    (hα : α ∈ polyStrip σ) :
    (Summable fun k => ‖W k u * eK k α‖) ∧ ‖∑' k, W k u * eK k α‖ ≤ mWeight u * nrmS σ S := by
  have h1 : ∀ k, ‖W k u * eK k α‖ ≤ mWeight u * (wtS σ k * S k) := fun k => by
    rw [norm_mul]
    calc ‖W k u‖ * ‖eK k α‖ ≤ (mWeight u * S k) * wtS σ k :=
          mul_le_mul (hb k u hu) (norm_eK_le hα k) (norm_nonneg _)
            ((norm_nonneg _).trans (hb k u hu))
      _ = _ := by ring
  refine ⟨Summable.of_nonneg_of_le (fun k => norm_nonneg _) h1 (hSs.mul_left _), ?_⟩
  exact tsum_of_norm_bounded (hSs.hasSum.mul_left (mWeight u)) h1

/-- **The partial derivatives of the solution and the Hamilton–Jacobi equation (6.4)**. -/
theorem TF_derivs (H : Modes c ω D σ S S') (hD : IsOpen D) {Mb : ℝ} (hMb : ∀ u ∈ D, mWeight u ≤ Mb)
    (hcosh : ∀ u ∈ D, Complex.cosh u ≠ 0) (hcs : Summable fun k => wtS σ k * ‖c k‖) {u x θ : ℂ}
    (hu : u ∈ D) (hα : (x, θ) ∈ polyStrip σ) :
    HasDerivAt (fun u' => TF c ω (u', x, θ)) (wF c ω (u, x, θ)) u ∧
      ∃ dx dθ : ℂ, HasDerivAt (fun x' => TF c ω (u, x', θ)) dx x ∧
        HasDerivAt (fun θ' => TF c ω (u, x, θ')) dθ θ ∧
        ω.1 * dx + ω.2 * dθ + wF c ω (u, x, θ) ^ 2 / (2 * psi0 u ^ 2)
          - (1 + ∑' k, c k * eK k (x, θ)) * psi0 u ^ 2 / 2 = 0 := by
  have hψ : psi0 u ≠ 0 := div_ne_zero two_ne_zero (hcosh u hu)
  have hm0 : ∀ v, 0 ≤ mWeight v := mWeight_nonneg
  have hb1 : ∀ k, ∀ v ∈ D, ∀ α ∈ polyStrip σ, ‖T1T c ω k v * eK k α‖ ≤ Mb * (wtS σ k * S' k) := by
    intro k v hv α hα
    rw [norm_mul]
    calc ‖T1T c ω k v‖ * ‖eK k α‖ ≤ (mWeight v * S' k) * wtS σ k :=
          mul_le_mul (H.bT k v hv) (norm_eK_le hα k) (norm_nonneg _)
            ((norm_nonneg _).trans (H.bT k v hv))
      _ ≤ (Mb * S' k) * wtS σ k := by
          have := hMb v hv
          have := H.S'0 k
          have := (wtS_pos σ k).le
          gcongr
      _ = _ := by ring
  have hbs : Summable fun k => Mb * (wtS σ k * S' k) := H.S's.mul_left Mb
  -- the derivative in `u`
  obtain ⟨hdu, -⟩ := hasDerivAt_tsum2 hD hbs
    (F := fun k v => T1T c ω k v * eK k (x, θ)) (G := fun k v => WT c ω k v * eK k (x, θ))
    (fun k v hv => (H.dT k v hv).mul_const _) (fun k v hv => hb1 k v hv _ hα) hu
  -- the derivatives in the angles
  obtain ⟨hdx, hsx⟩ := hasDerivAt_tsum2 (isOpen_strip σ) hbs
    (F := fun k x' => T1T c ω k u * eK k (x', θ))
    (G := fun k x' => T1T c ω k u * (I * k.1 * eK k (x', θ)))
    (fun k x' _ => (hasDerivAt_eK_fst k x' θ).const_mul _)
    (fun k x' hx' => hb1 k u hu _ ⟨hx', hα.2⟩) hα.1
  obtain ⟨hdθ, hsθ⟩ := hasDerivAt_tsum2 (isOpen_strip σ) hbs
    (F := fun k θ' => T1T c ω k u * eK k (x, θ'))
    (G := fun k θ' => T1T c ω k u * (I * k.2 * eK k (x, θ')))
    (fun k θ' _ => (hasDerivAt_eK_snd k x θ').const_mul _)
    (fun k θ' hθ' => hb1 k u hu _ ⟨hα.1, hθ'⟩) hα.2
  refine ⟨(hasDerivAt_T0 (hcosh u hu)).add hdu, _, _,
    (hdx.const_add (4 * Complex.tanh u)), (hdθ.const_add (4 * Complex.tanh u)), ?_⟩
  -- the equation
  obtain ⟨hWn, -⟩ := summable_modes H.Ss H.bW hu hα
  have hcn : Summable fun k => c k * eK k (x, θ) := by
    refine Summable.of_norm_bounded hcs fun k => ?_
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_eK_le hα k) (norm_nonneg _)
  have hsq := tsum_mul_tsum2 hWn hWn
  have hsqm : ∀ k, ∑' l, WT c ω l u * eK l (x, θ) * (WT c ω (k - l) u * eK (k - l) (x, θ))
      = (∑' l, WT c ω l u * WT c ω (k - l) u) * eK k (x, θ) := by
    intro k
    rw [← tsum_mul_right]
    refine tsum_congr fun l => ?_
    have : eK k (x, θ) = eK l (x, θ) * eK (k - l) (x, θ) := by
      rw [← eK_add, add_sub_cancel]
    rw [this]
    ring
  simp_rw [hsqm] at hsq
  have hsW : Summable fun k => WT c ω k u * eK k (x, θ) := hWn.of_norm
  have hmode : ∀ k, WT c ω k u * eK k (x, θ) + ω.1 * (T1T c ω k u * (I * k.1 * eK k (x, θ)))
      + ω.2 * (T1T c ω k u * (I * k.2 * eK k (x, θ)))
      = c k * eK k (x, θ) * (psi0 u ^ 2 / 2)
        - (∑' l, WT c ω l u * WT c ω (k - l) u) * eK k (x, θ) * (2 * psi0 u ^ 2)⁻¹ := by
    intro k
    have h1 := H.eq k u hu
    have h2 : (lamK ω k : ℂ) = k.1 * ω.1 + k.2 * ω.2 := by
      unfold lamK
      push_cast
      ring
    rw [h2] at h1
    rw [div_eq_mul_inv _ (2 * psi0 u ^ 2)] at h1
    linear_combination eK k (x, θ) * h1
  have hL : Summable fun k => WT c ω k u * eK k (x, θ)
      + ω.1 * (T1T c ω k u * (I * k.1 * eK k (x, θ)))
      + ω.2 * (T1T c ω k u * (I * k.2 * eK k (x, θ))) :=
    (hsW.add (hsx.mul_left _)).add (hsθ.mul_left _)
  have hN : Summable fun k => (∑' l, WT c ω l u * WT c ω (k - l) u) * eK k (x, θ)
      * (2 * psi0 u ^ 2)⁻¹ := by
    refine ((hcn.mul_right (psi0 u ^ 2 / 2)).sub hL).congr fun k => ?_
    rw [hmode k]
    ring
  have hN' : ∑' k, (∑' l, WT c ω l u * WT c ω (k - l) u) * eK k (x, θ) * (2 * psi0 u ^ 2)⁻¹
      = (∑' k, WT c ω k u * eK k (x, θ)) * (∑' k, WT c ω k u * eK k (x, θ))
        * (2 * psi0 u ^ 2)⁻¹ := by
    rw [hsq, ← tsum_mul_right]
  have htot : ∑' k, (WT c ω k u * eK k (x, θ) + ω.1 * (T1T c ω k u * (I * k.1 * eK k (x, θ)))
      + ω.2 * (T1T c ω k u * (I * k.2 * eK k (x, θ))))
      = ∑' k, (c k * eK k (x, θ) * (psi0 u ^ 2 / 2)
        - (∑' l, WT c ω l u * WT c ω (k - l) u) * eK k (x, θ) * (2 * psi0 u ^ 2)⁻¹) :=
    tsum_congr hmode
  rw [(hsW.add (hsx.mul_left _)).tsum_add (hsθ.mul_left _), hsW.tsum_add (hsx.mul_left _),
    tsum_mul_left, tsum_mul_left, (hcn.mul_right _).tsum_sub hN, hN', tsum_mul_right] at htot
  change (ω.1 : ℂ) * _ + ω.2 * _ + (psi0 u ^ 2 + ∑' k, WT c ω k u * eK k (x, θ)) ^ 2
    / (2 * psi0 u ^ 2) - _ = 0
  obtain ⟨X, hX⟩ : ∃ X, X = ∑' k, WT c ω k u * eK k (x, θ) := ⟨_, rfl⟩
  rw [← hX] at htot ⊢
  have e4 : (psi0 u ^ 2 + X) ^ 2 / (2 * psi0 u ^ 2)
      = psi0 u ^ 2 / 2 + X + X * X * (2 * psi0 u ^ 2)⁻¹ := by
    field_simp
    ring
  rw [e4]
  linear_combination htot

/-- **The solution is jointly analytic** in `(u, x, θ)`. -/
theorem TF_analytic (H : Modes c ω D σ S S') (hD : IsOpen D) {Mb : ℝ}
    (hMb : ∀ u ∈ D, mWeight u ≤ Mb) (hcosh : ∀ u ∈ D, Complex.cosh u ≠ 0) {Ct : ℝ}
    (hCt : ∀ u ∈ D, ‖Complex.tanh u‖ ≤ Ct) (hcs : Summable fun k => wtS σ k * ‖c k‖) :
    AnalyticOnNhd ℂ (TF c ω) (D ×ˢ polyStrip σ) := by
  have hn : 0 ≤ nrmS σ S' := nrmS_nonneg H.S'0
  refine osgood3_of_bounded (M := 4 * Ct + Mb * nrmS σ S') (hD.prod (isOpen_polyStrip σ))
    (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_)
  · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_ofNat]
      exact mul_le_mul_of_nonneg_left (hCt _ hp.1) (by norm_num)
    · exact ((summable_modes H.S's H.bT hp.1 hp.2).2).trans
        (mul_le_mul_of_nonneg_right (hMb _ hp.1) hn)
  · exact (TF_derivs H hD hMb hcosh hcs hp.1 hp.2).1.differentiableAt
  · obtain ⟨-, dx, dθ, h1, -, -⟩ := TF_derivs H hD hMb hcosh hcs hp.1 hp.2
    exact h1.differentiableAt
  · obtain ⟨-, dx, dθ, -, h1, -⟩ := TF_derivs H hD hMb hcosh hcs hp.1 hp.2
    exact h1.differentiableAt

end

/-- **A solution of the Hamilton–Jacobi equation (6.4)** for the function `K(α)` on `D × 𝕋²_σ`, with
the bounds `|∂_u T - ψ₀²| ≤ m B` and `|T - 4 tanh u| ≤ m B'`. -/
structure IsSol (K : ℂ × ℂ → ℂ) (ω : ℝ × ℝ) (D : Set ℂ) (σ B B' : ℝ) (F : ℂ × ℂ × ℂ → ℂ) :
    Prop where
  analytic : AnalyticOnNhd ℂ F (D ×ˢ polyStrip σ)
  hj : ∀ p ∈ D ×ˢ polyStrip σ, dirD (0, ω.1, ω.2) F p + dirD (1, 0, 0) F p ^ 2 / (2 * psi0 p.1 ^ 2)
    - K p.2 * psi0 p.1 ^ 2 / 2 = 0
  bound_w : ∀ p ∈ D ×ˢ polyStrip σ, ‖dirD (1, 0, 0) F p - psi0 p.1 ^ 2‖ ≤ mWeight p.1 * B
  bound_T : ∀ p ∈ D ×ˢ polyStrip σ, ‖F p - 4 * Complex.tanh p.1‖ ≤ mWeight p.1 * B'

/-- `∂_v F` for `v = (0, a, b)` through the partial derivatives. -/
theorem dirD_angles (F : ℂ × ℂ × ℂ → ℂ) (p : ℂ × ℂ × ℂ) (a b : ℂ) :
    dirD (0, a, b) F p = a * dirD (0, 1, 0) F p + b * dirD (0, 0, 1) F p := by
  unfold dirD
  have e : ((0, a, b) : ℂ × ℂ × ℂ) = a • ((0, 1, 0) : ℂ × ℂ × ℂ) + b • ((0, 0, 1) : ℂ × ℂ × ℂ) := by
    ext <;> simp
  rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- **The function `TF` is a solution** of (6.4) with `K = 1 + Σ_k c_k e^{ik·α}`, and
`∂_u T = wF`. -/
theorem Modes.isSol {c : ℤ × ℤ → ℂ} {ω : ℝ × ℝ} {D : Set ℂ} {σ : ℝ} {S S' : ℤ × ℤ → ℝ}
    (H : Modes c ω D σ S S') (hD : IsOpen D) {Mb : ℝ}
    (hMb : ∀ u ∈ D, mWeight u ≤ Mb) (hcosh : ∀ u ∈ D, Complex.cosh u ≠ 0) {Ct : ℝ}
    (hCt : ∀ u ∈ D, ‖Complex.tanh u‖ ≤ Ct) (hcs : Summable fun k => wtS σ k * ‖c k‖) :
    IsSol (fun α => 1 + ∑' k, c k * eK k α) ω D σ (nrmS σ S) (nrmS σ S') (TF c ω) ∧
      ∀ p ∈ D ×ˢ polyStrip σ, dirD (1, 0, 0) (TF c ω) p = wF c ω p := by
  have han := TF_analytic H hD hMb hcosh hCt hcs
  have hw : ∀ p ∈ D ×ˢ polyStrip σ, dirD (1, 0, 0) (TF c ω) p = wF c ω p := fun p hp =>
    (hasDerivAt_dirU (F := TF c ω) (u := p.1) (θ := p.2.1) (z := p.2.2)
      (han p hp).differentiableAt).unique (TF_derivs H hD hMb hcosh hcs hp.1 hp.2).1
  refine ⟨⟨han, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩, hw⟩
  · obtain ⟨-, dx, dθ, h1, h2, h3⟩ := TF_derivs H hD hMb hcosh hcs hp.1 hp.2
    have e1 : dirD (0, 1, 0) (TF c ω) p = dx := (hasDerivAt_dirTh (F := TF c ω) (u := p.1)
      (θ := p.2.1) (z := p.2.2) (han p hp).differentiableAt).unique h1
    have e2 : dirD (0, 0, 1) (TF c ω) p = dθ := (hasDerivAt_dirZ (F := TF c ω) (u := p.1)
      (θ := p.2.1) (z := p.2.2) (han p hp).differentiableAt).unique h2
    rw [dirD_angles, e1, e2, hw p hp]
    exact h3
  · rw [hw p hp]
    unfold wF
    rw [add_sub_cancel_left]
    exact (summable_modes H.Ss H.bW hp.1 hp.2).2
  · unfold TF
    rw [add_sub_cancel_left]
    exact (summable_modes H.S's H.bT hp.1 hp.2).2

/-! ## The profile `zM(θ) + τ f(x, θ)` -/

/-- The Fourier coefficients of `zM(θ) + τ f(x, θ)`. -/
def cMf (M : TrigPoly) (f : TrigPoly2) (z τ : ℂ) (k : ℤ × ℤ) : ℂ :=
  (if k.1 = 0 then z * M.coeff k.2 else 0) + τ * f.coeff k

/-- `K(α) = 1 + zM(θ) + τ f(x, θ)` (formula (2.7) with one weak amplitude). -/
def KMf (M : TrigPoly) (f : TrigPoly2) (z τ : ℂ) (α : ℂ × ℂ) : ℂ :=
  1 + z * M.evalC α.2 + τ * f.evalC α

/-- The majorant of the background part. -/
def aM (M : TrigPoly) (R : ℝ) (k : ℤ × ℤ) : ℝ := if k.1 = 0 then R * |M.coeff k.2| else 0

/-- The majorant of the weak part. -/
def bf (f : TrigPoly2) (r : ℝ) (k : ℤ × ℤ) : ℝ := r * |f.coeff k|

theorem coeff2_support (f : TrigPoly2) (k : ℤ × ℤ)
    (hk : k ∉ Finset.Icc (-(f.deg : ℤ)) f.deg ×ˢ Finset.Icc (-(f.deg : ℤ)) f.deg) :
    f.coeff k = 0 := by
  apply f.coeff_eq_zero
  rw [Finset.mem_product, not_and_or, Finset.mem_Icc, Finset.mem_Icc, not_and_or, not_and_or,
    not_le, not_le, not_le, not_le] at hk
  rcases hk with (h | h) | (h | h)
  · left; rw [lt_abs]; right; omega
  · left; rw [lt_abs]; left; omega
  · right; rw [lt_abs]; right; omega
  · right; rw [lt_abs]; left; omega

theorem summable_bf (f : TrigPoly2) (r σ : ℝ) : Summable fun k => wtS σ k * bf f r k := by
  apply summable_of_ne_finset_zero
    (s := Finset.Icc (-(f.deg : ℤ)) f.deg ×ˢ Finset.Icc (-(f.deg : ℤ)) f.deg)
  intro k hk
  unfold bf
  rw [coeff2_support f k hk]
  simp

theorem summable_aM (M : TrigPoly) (R σ : ℝ) : Summable fun k => wtS σ k * aM M R k := by
  apply summable_of_ne_finset_zero (s := {0} ×ˢ Finset.Icc (-(M.deg : ℤ)) M.deg)
  intro k hk
  unfold aM
  split_ifs with h
  · have h1 : k.2 ∉ Finset.Icc (-(M.deg : ℤ)) M.deg := fun h2 =>
      hk (Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr h, h2⟩)
    rw [coeff_support M _ h1]
    simp
  · simp

theorem norm_cMf_le (M : TrigPoly) (f : TrigPoly2) {z τ : ℂ} {R r : ℝ} (hz : ‖z‖ ≤ R)
    (hτ : ‖τ‖ ≤ r) (k : ℤ × ℤ) : ‖cMf M f z τ k‖ ≤ aM M R k + bf f r k := by
  unfold cMf aM bf
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · split_ifs
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)
    · rw [norm_zero]
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hτ (abs_nonneg _)

/-- `Σ_k c_k e^{ik·α} = zM(θ) + τ f(x, θ)`. -/
theorem tsum_cMf (M : TrigPoly) (f : TrigPoly2) (z τ : ℂ) (α : ℂ × ℂ) :
    ∑' k, cMf M f z τ k * eK k α = z * M.evalC α.2 + τ * f.evalC α := by
  have h1 : HasSum (fun k : ℤ × ℤ => (if k.1 = 0 then z * (M.coeff k.2 : ℂ) else 0) * eK k α)
      (z * M.evalC α.2) := by
    have h2 : z * M.evalC α.2 = ∑ k ∈ {(0 : ℤ)} ×ˢ Finset.Icc (-(M.deg : ℤ)) M.deg,
        (if k.1 = 0 then z * (M.coeff k.2 : ℂ) else 0) * eK k α := by
      rw [Finset.sum_product, Finset.sum_singleton]
      unfold TrigPoly.evalC
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      change _ = z * (M.coeff ℓ : ℂ) * eK (0, ℓ) α
      have e : eK (0, ℓ) α = cexp (ℓ * α.2 * I) := by
        unfold eK
        congr 1
        push_cast
        ring
      rw [e]
      ring
    rw [h2]
    refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
    split_ifs with h
    · have h3 : k.2 ∉ Finset.Icc (-(M.deg : ℤ)) M.deg := fun h2 =>
        hk (Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr h, h2⟩)
      rw [coeff_support M _ h3]
      simp
    · simp
  have h2 : HasSum (fun k : ℤ × ℤ => τ * f.coeff k * eK k α) (τ * f.evalC α) := by
    have h3 : τ * f.evalC α = ∑ k ∈ Finset.Icc (-(f.deg : ℤ)) f.deg ×ˢ
        Finset.Icc (-(f.deg : ℤ)) f.deg, τ * f.coeff k * eK k α := by
      rw [Finset.sum_product]
      unfold TrigPoly2.evalC
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      unfold eK
      ring
    rw [h3]
    refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
    rw [coeff2_support f k hk]
    simp
  have h3 := h1.add h2
  rw [← h3.tsum_eq]
  refine tsum_congr fun k => ?_
  unfold cMf
  ring

/-- **The solution for the profile `zM + τf`.** For `M` with zero mean, `f`, `R₀`, `σ`,
`0 < ϱ₁ < ϱ₂` there are `K₀, C` such that if `0 < h ≤ 1`, `0 < κh ≤ 1`, `r ≥ 0` and
`K₀ (h + r) ≤ κh`, then for every real `ν` there are majorants `S, S'` with `‖S‖_σ ≤ C (h + r)`,
`‖S'‖_σ ≤ C` such that for `|z| ≤ R₀`, `|τ| ≤ r` the modes of the solution with
`ω = (ν, 1/h)` satisfy `Modes` on `D^loc ∪ D^out` and are holomorphic in `z` and in `τ`. -/
theorem exists_two_modes {M : TrigPoly} (hM : M.MeanZero) (f : TrigPoly2) {R₀ σ ϱ₁ ϱ₂ : ℝ}
    (hR₀ : 0 ≤ R₀) (hσ : 0 ≤ σ) (hϱ₁ : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ K₀ C : ℝ, 1 ≤ K₀ ∧ 0 < C ∧ ∀ κ h r : ℝ, 0 < h → h ≤ 1 → 0 < κ * h → κ * h ≤ 1 → 0 ≤ r →
      K₀ * (h + r) ≤ κ * h → ∀ ν : ℝ, ∃ S S' : ℤ × ℤ → ℝ,
        nrmS σ S ≤ C * (h + r) ∧ nrmS σ S' ≤ C ∧
        (∀ z τ : ℂ, ‖z‖ ≤ R₀ → ‖τ‖ ≤ r →
          Modes (cMf M f z τ) (ν, 1 / h) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) σ S S') ∧
        (∀ τ : ℂ, ‖τ‖ ≤ r → ∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h,
          DifferentiableOn ℂ (fun z => WT (cMf M f z τ) (ν, 1 / h) k u) (ball 0 R₀) ∧
          DifferentiableOn ℂ (fun z => T1T (cMf M f z τ) (ν, 1 / h) k u) (ball 0 R₀)) ∧
        ∀ z : ℂ, ‖z‖ ≤ R₀ → ∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h,
          DifferentiableOn ℂ (fun τ => WT (cMf M f z τ) (ν, 1 / h) k u) (ball 0 r) ∧
          DifferentiableOn ℂ (fun τ => T1T (cMf M f z τ) (ν, 1 / h) k u) (ball 0 r) := by
  obtain ⟨K, C, hK, hC, hmain⟩ := two_modes hϱ₁ hϱ
  obtain ⟨A, hA⟩ : ∃ A, A = nrmS σ (aM M R₀) := ⟨_, rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = nrmS σ (bf f 1) := ⟨_, rfl⟩
  have ha0 : ∀ k, 0 ≤ aM M R₀ k := fun k => by
    unfold aM
    split_ifs
    · positivity
    · exact le_rfl
  have hb0 : ∀ r : ℝ, 0 ≤ r → ∀ k, 0 ≤ bf f r k := fun r hr k => by unfold bf; positivity
  have hA0 : 0 ≤ A := hA ▸ nrmS_nonneg ha0
  have hΦ0 : 0 ≤ Φ := hΦ ▸ nrmS_nonneg (hb0 1 zero_le_one)
  have hbn : ∀ r : ℝ, nrmS σ (bf f r) = r * Φ := fun r => by
    rw [hΦ, ← nrmS_smul]
    congr 1
    funext k
    unfold bf
    ring
  refine ⟨max 1 (K * (A + Φ)), C * (A + Φ + 1), le_max_left _ _, by positivity, ?_⟩
  intro κ h r hh hh1 hκh hκh1 hr hsm ν
  have hr1 : r ≤ 1 := by
    have h1 : 1 * (h + r) ≤ max 1 (K * (A + Φ)) * (h + r) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    linarith
  have hX : h * nrmS σ (aM M R₀) + nrmS σ (bf f r) ≤ (A + Φ) * (h + r) := by
    rw [← hA, hbn]
    nlinarith [mul_nonneg hA0 hr, mul_nonneg hΦ0 hh.le]
  have hsm' : K * (h * nrmS σ (aM M R₀) + nrmS σ (bf f r)) ≤ κ * h := by
    calc K * (h * nrmS σ (aM M R₀) + nrmS σ (bf f r)) ≤ K * ((A + Φ) * (h + r)) :=
          mul_le_mul_of_nonneg_left hX hK.le
      _ = K * (A + Φ) * (h + r) := by ring
      _ ≤ max 1 (K * (A + Φ)) * (h + r) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ ≤ κ * h := hsm
  have hal : ∀ k, aM M R₀ k ≠ 0 → 1 ≤ |lamK (ν, 1 / h) k| * h := by
    intro k hk
    unfold aM at hk
    split_ifs at hk with h1
    · have h2 : k.2 ≠ 0 := fun h2 => hk (by
        rw [h2, show M.coeff 0 = 0 from hM, abs_zero, mul_zero])
      have h3 : (1 : ℝ) ≤ |(k.2 : ℝ)| := by
        have h4 : (1 : ℤ) ≤ |k.2| := Int.one_le_abs h2
        exact_mod_cast h4
      have e : |lamK (ν, 1 / h) k| * h = |(k.2 : ℝ)| := by
        unfold lamK
        simp only [h1, Int.cast_zero, zero_mul, zero_add]
        rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / h)]
        field_simp
      rw [e]
      exact h3
    · exact absurd rfl hk
  obtain ⟨S, S', hS0, hS'0, hSs, hS's, hnS, hnS', hone, hpar⟩ := hmain κ h σ hh hh1 hκh hκh1 hσ
    (ν, 1 / h) (aM M R₀) (bf f r) ha0 (hb0 r hr) hal (summable_aM M R₀ σ) (summable_bf f r σ) hsm'
  have hle : ∀ z τ : ℂ, ‖z‖ ≤ R₀ → ‖τ‖ ≤ r → ∀ k, ‖cMf M f z τ k‖ ≤ aM M R₀ k + bf f r k :=
    fun z τ hz hτ k => norm_cMf_le M f hz hτ k
  refine ⟨S, S', ?_, ?_, fun z τ hz hτ => ?_, fun τ hτ k u hu => ?_, fun z hz k u hu => ?_⟩
  · refine hnS.trans ?_
    calc C * (h * nrmS σ (aM M R₀) + nrmS σ (bf f r)) ≤ C * ((A + Φ) * (h + r)) :=
          mul_le_mul_of_nonneg_left hX hC.le
      _ ≤ C * ((A + Φ + 1) * (h + r)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hC.le
      _ = C * (A + Φ + 1) * (h + r) := by ring
  · refine hnS'.trans ?_
    rw [← hA, hbn]
    have : r * Φ ≤ Φ := mul_le_of_le_one_left hΦ0 hr1
    exact mul_le_mul_of_nonneg_left (by linarith) hC.le
  · obtain ⟨h1, h2, h3, h4⟩ := hone (cMf M f z τ) (hle z τ hz hτ)
    exact ⟨hS0, hS'0, hSs, hS's, h1, h2, h3, h4⟩
  · refine hpar (ball 0 R₀) isOpen_ball (fun z => cMf M f z τ)
      (fun z hz => hle z τ (mem_ball_zero_iff.mp hz).le hτ) (fun k => ?_) k u hu
    unfold cMf
    split_ifs
    · exact (differentiableOn_id.mul_const _).add_const _
    · exact differentiableOn_const _
  · refine hpar (ball 0 r) isOpen_ball (fun τ => cMf M f z τ)
      (fun τ hτ => hle z τ hz (mem_ball_zero_iff.mp hτ).le) (fun k => ?_) k u hu
    unfold cMf
    exact (differentiableOn_id.mul_const _).const_add _

end Two

end Separatrix.Dynamics
