module

public import Separatrix.Dynamics.PaperLemma73
public import Separatrix.Dynamics.PaperLemma64

/-!
# Lemma 7.3 for the functions of the paper

Section 7.3. Equation (A) with `K = 1 + zM + Σ_i ε_i f_i`, `|z| ≤ R₀`, `|ε| ≤ h^P`; here
`P = 3` (the paper has `P = Λ + 5 = 98`). On the segment `u = iy`, `|y| ≤ y_* = a - κ₀h`, the
function `E = (p^u + p^s)/(2ψ₀) - 1` satisfies the assumptions of Lemma 7.2 with
`E_B = ½(E^u_B + E^s_B)`, and `𝒟 = T^u - T^s` satisfies `(1 + E)∂_u 𝒟 + ω·∂_α 𝒟 = 0`.

* `cW_eq_zero_of_period`, `FW_shift`: the period `2π/N` in `θ`.
* `exists_seg_data`: the assumptions of Lemma 7.2.
* `lemma_7_3`: **Lemma 7.3**, items 1–3.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real NNReal

section

variable {ι : Type*} [Fintype ι]

/-- The solution is `2π`-periodic in each angle. -/
theorem TF_add_angShift (c : ℤ × ℤ → ℂ) (ω : ℝ × ℝ) (u : ℂ) (α : ℂ × ℂ) (m : ℤ × ℤ) :
    Two.TF c ω (u, α + angShift m) = Two.TF c ω (u, α) := by
  unfold Two.TF
  congr 1
  refine tsum_congr fun k => ?_
  congr 1
  unfold Two.eK
  have e : I * (k.1 * (α + angShift m).1 + k.2 * (α + angShift m).2)
      = I * (k.1 * α.1 + k.2 * α.2)
        + ((k.1 * m.1 + k.2 * m.2 : ℤ) : ℂ) * (2 * (π : ℂ) * I) := by
    simp only [angShift, Prod.fst_add, Prod.snd_add]
    push_cast
    ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- If `K` has the period `2π/N` in `θ`, then its harmonics are divisible by `N` in `θ`. -/
theorem cW_eq_zero_of_period (M : TrigPoly) (f : ι → TrigPoly2) (z : ℂ) (ε : ι → ℂ) {N : ℕ}
    (hN : 0 < N) (hK : ∀ α : ℂ × ℂ, KzV M f z ε (α.1, α.2 + 2 * π / N) = KzV M f z ε α)
    (k : ℤ × ℤ) (hk : ¬(N : ℤ) ∣ k.2) : cW M f z ε k = 0 := by
  -- the coefficients of `K - 1`
  have hs : Summable fun k => ‖cW M f z ε k‖ := by
    have h1 := profBd_cW M f (le_refl ‖z‖) (le_refl (epsN ε))
    refine ((Two.summable_aM M ‖z‖ 1).add ((summable_bW f).mul_left (epsN ε))).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun k => (h1 k).trans ?_
    have h2 : 1 ≤ Two.wtS 1 k := Real.one_le_exp (by
      have := kabs_nonneg k
      linarith)
    have h3 : 0 ≤ Two.aM M ‖z‖ k := by
      unfold Two.aM
      split_ifs <;> positivity
    have h4 := bW_nonneg f k
    have h5 := epsN_nonneg ε
    calc Two.aM M ‖z‖ k + epsN ε * bW f k = 1 * Two.aM M ‖z‖ k + epsN ε * (1 * bW f k) := by ring
      _ ≤ Two.wtS 1 k * Two.aM M ‖z‖ k + epsN ε * (Two.wtS 1 k * bW f k) := by gcongr
  have h1 : ∀ α : ℂ × ℂ, KzV M f z ε α
      = 1 + ∑' k : ℤ × ℤ, cW M f z ε k * cexp (I * (k.1 * α.1 + k.2 * α.2)) := fun α =>
    (congrFun (Kc_cW M f z ε) α).symm
  rw [← cK_tsum hs k]
  refine cK_eq_zero_of_shift hN (fun x => ?_) (fun x => ?_) hk
  · refine tsum_congr fun j => ?_
    congr 1
    have h2 := Complex.exp_int_mul_two_pi_mul_I j.2
    rw [show I * ((j.1 : ℂ) * (x.1 : ℂ) + j.2 * ((x.2 : ℂ) + 2 * π))
      = I * ((j.1 : ℂ) * (x.1 : ℂ) + j.2 * (x.2 : ℂ)) + (j.2 : ℂ) * (2 * π * I) by ring,
      Complex.exp_add, h2, mul_one]
  · have h2 := hK ((x.1 : ℂ), (x.2 : ℂ))
    rw [h1, h1] at h2
    exact add_left_cancel h2

/-- If `K` has the period `2π/N` in `θ`, then so does the solution. -/
theorem FW_shift (M : TrigPoly) (f : ι → TrigPoly2) (h ν : ℝ) (z : ℂ) (ε : ι → ℂ) {N : ℕ}
    (hN : 0 < N) (hK : ∀ α : ℂ × ℂ, KzV M f z ε (α.1, α.2 + 2 * π / N) = KzV M f z ε α)
    (u x θ : ℂ) : FW M f h ν z ε (u, x, θ + 2 * π / N) = FW M f h ν z ε (u, x, θ) := by
  have hN0 : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  have hN1 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have h1 := fun θ => Two.TF_rescale hN0 (ω := (ν, 1 / h)) (cW_eq_zero_of_period M f z ε hN hK)
    (c' := fun k => cW M f z ε (Two.mulN N k)) (fun _ => rfl) u x θ
  unfold FW
  rw [h1, h1]
  have e : ((N : ℤ) : ℂ) * (θ + 2 * π / N) = ((N : ℤ) : ℂ) * θ + 2 * π := by
    push_cast
    field_simp
  rw [e, Two.TF_add_two_pi]

/-- The derivatives of the solution have the same period. -/
theorem dirD_FW_shift (M : TrigPoly) (f : ι → TrigPoly2) (h ν : ℝ) (z : ℂ) (ε : ι → ℂ) {N : ℕ}
    (hN : 0 < N) (hK : ∀ α : ℂ × ℂ, KzV M f z ε (α.1, α.2 + 2 * π / N) = KzV M f z ε α)
    (v : ℂ × ℂ × ℂ) (u x θ : ℂ) :
    dirD v (FW M f h ν z ε) (u, x, θ + 2 * π / N) = dirD v (FW M f h ν z ε) (u, x, θ) := by
  have h1 : (fun p : ℂ × ℂ × ℂ => FW M f h ν z ε (p + (0, 0, 2 * (π : ℂ) / N)))
      = FW M f h ν z ε := by
    funext p
    have h2 := FW_shift M f h ν z ε hN hK p.1 p.2.1 p.2.2
    rw [← h2]
    congr 1
    ext <;> simp
  unfold dirD
  have h3 := fderiv_comp_add_right (𝕜 := ℂ) (f := FW M f h ν z ε) (x := (u, x, θ))
    (0, 0, 2 * (π : ℂ) / N)
  rw [h1] at h3
  rw [h3]
  congr 2
  ext <;> simp

/-- `𝒟(u, α) = F(u, α) + F(-u, -α) + 8`. -/
theorem DW_eq_Dsym (M : TrigPoly) (f : ι → TrigPoly2) (h ν : ℝ) (z : ℂ) (ε : ι → ℂ) (u : ℂ)
    (α : ℂ × ℂ) : DW M f h ν z ε (u, α) = Two.Dsym (FW M f h ν z ε) u α + 8 := by
  unfold DW TsW TuW Two.Dsym
  have e : (-(u, α) : ℂ × ℂ × ℂ) = (-u, -α) := rfl
  rw [e]
  ring

/-- `𝒟(u, ·)` has the period `2π/N` in `θ` if `K` does. -/
theorem DW_shift (M : TrigPoly) (f : ι → TrigPoly2) (h ν : ℝ) (z : ℂ) (ε : ι → ℂ) {N : ℕ}
    (hN : 0 < N) (hK : ∀ α : ℂ × ℂ, KzV M f z ε (α.1, α.2 + 2 * π / N) = KzV M f z ε α) (u : ℂ)
    (α : ℂ × ℂ) :
    DW M f h ν z ε (u, (α.1, α.2 + 2 * π / N)) = DW M f h ν z ε (u, α) := by
  have h1 := FW_shift M f h ν z ε hN hK u α.1 α.2
  have h2 := FW_shift M f h ν z ε hN hK (-u) (-α.1) (-(α.2 + 2 * (π : ℂ) / N))
  have e1 : -(α.2 + 2 * (π : ℂ) / N) + 2 * (π : ℂ) / N = -α.2 := by ring
  rw [e1] at h2
  rw [DW_eq_Dsym, DW_eq_Dsym]
  unfold Two.Dsym
  have e2 : (-(α.1, α.2 + 2 * (π : ℂ) / N) : ℂ × ℂ) = (-α.1, -(α.2 + 2 * (π : ℂ) / N)) := rfl
  have e3 : (-α : ℂ × ℂ) = (-α.1, -α.2) := rfl
  rw [e2, h1, ← h2, e3]

/-- **The assumptions of Lemma 7.2 on the segment** for the functions of the paper, `ε_E = h²`:
`E = E_B + E_1`, `E_B = ½(E^u_B + E^s_B)`, `1 + E = (p^u + p^s)/(2ψ₀)`, the norms of `E_B`, `E_1`
and the mean of `E_B`; `𝒟` satisfies the transport equation and `|𝒟| ≤ B/h`. -/
structure SegData (M : TrigPoly) (f : ι → TrigPoly2) (h ν κ₀ AE A0 B : ℝ) (z : ℂ) (ε : ι → ℂ)
    (EB : ℤ → ℝ → ℂ) (E1 : ℤ × ℤ → ℝ → ℂ) : Prop where
  EB_norm : FinNormj 1 aSing h 1 (aSing - κ₀ * h) EB ∧
    normRj 1 aSing h 1 (aSing - κ₀ * h) EB ≤ AE
  EB_mean : ∀ v ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), ‖EB 0 v‖ ≤ A0 * (h / dlt aSing v) ^ 2
  E1_norm : FinNorm 1 (aSing - κ₀ * h) E1 ∧ normR 1 (aSing - κ₀ * h) E1 ≤ h ^ 2
  EB_eq : ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), ∀ α ∈ polyStrip 1,
    evalF (embF EB) y α = 1 / 2 * (Eu (TSol M h) ((y : ℂ) * I) α.2 z
      + Eu (TSol M h) (-((y : ℂ) * I)) (-α.2) z)
  E_eq : ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), ∀ α ∈ polyStrip 1,
    1 + evalF (embF EB + E1) y α = (pU M f h ν ((y : ℂ) * I) α z ε
      + pU M f h ν (-((y : ℂ) * I)) (-α) z ε) / (2 * psi0 ((y : ℂ) * I))
  transport : SolTr 1 (aSing - κ₀ * h) ν h (evalF (embF EB + E1))
    (fun y α => DW M f h ν z ε ((y : ℂ) * I, α)) fun _ _ => 0
  D_bound : ∀ y ∈ Ioo (-(aSing - κ₀ * h)) (aSing - κ₀ * h), ∀ α ∈ polyStrip 1,
    ‖DW M f h ν z ε ((y : ℂ) * I, α)‖ ≤ B / h
  shift : ∀ N : ℕ, 0 < N → (∀ α : ℂ × ℂ, KzV M f z ε (α.1, α.2 + 2 * π / N) = KzV M f z ε α) →
    ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), ∀ α ∈ polyStrip 1,
      evalF (embF EB + E1) y (α.1, α.2 + 2 * π / N) = evalF (embF EB + E1) y α

/-- **The transport equation in the form of `SolTr`** for the solution with the profile `c`. -/
theorem solTr_DW {M : TrigPoly} (f : ι → TrigPoly2) {h ν κ₀ B B' : ℝ} {z : ℂ} {ε : ι → ℂ}
    {D : Set ℂ} {E : ℝ → ℂ × ℂ → ℂ} (hκh : 0 < κ₀ * h)
    (hF : Two.IsSol (KzV M f z ε) (ν, 1 / h) D 1 B B' (FW M f h ν z ε))
    (hseg : ∀ y : ℝ, |y| ≤ aSing - κ₀ * h → (y : ℂ) * I ∈ D)
    (hE : ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), ∀ α ∈ polyStrip 1,
      1 + E y α = (dirD (1, 0, 0) (FW M f h ν z ε) ((y : ℂ) * I, α)
        + dirD (1, 0, 0) (FW M f h ν z ε) (-((y : ℂ) * I), -α))
          / (2 * psi0 ((y : ℂ) * I) ^ 2)) :
    SolTr 1 (aSing - κ₀ * h) ν h E (fun y α => DW M f h ν z ε ((y : ℂ) * I, α))
      fun _ _ => 0 := by
  have hmem : ∀ y ∈ Ioo (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
      (y : ℂ) * I ∈ D ∧ -((y : ℂ) * I) ∈ D ∧ |y| < aSing := by
    intro y hy
    have h1 : |y| < aSing - κ₀ * h := abs_lt.mpr ⟨hy.1, hy.2⟩
    refine ⟨hseg y h1.le, ?_, by linarith⟩
    rw [neg_iy]
    exact hseg _ (by rw [abs_neg]; exact h1.le)
  have hDW : (fun p : ℝ × (ℂ × ℂ) => DW M f h ν z ε ((p.1 : ℂ) * I, p.2))
      = fun p => Two.Dsym (FW M f h ν z ε) ((p.1 : ℂ) * I) p.2 + 8 :=
    funext fun p => DW_eq_Dsym M f h ν z ε _ _
  have hDWy : ∀ y : ℝ, (fun α => DW M f h ν z ε ((y : ℂ) * I, α))
      = fun α => Two.Dsym (FW M f h ν z ε) ((y : ℂ) * I) α + 8 := fun y =>
    funext fun α => DW_eq_Dsym M f h ν z ε _ _
  have hana := fun (y : ℝ) (hy : y ∈ Ioo (-(aSing - κ₀ * h)) (aSing - κ₀ * h)) =>
    Two.Dsym_analyticAt hF (hmem y hy).1 (hmem y hy).2.1
  constructor
  · -- smoothness
    intro p hp
    refine ContDiffAt.contDiffWithinAt ?_
    rw [hDW]
    refine ContDiffAt.add ?_ contDiffAt_const
    have h1 : ContDiffAt ℝ 1 (FW M f h ν z ε) ((p.1 : ℂ) * I, p.2) :=
      (hF.analytic _ ⟨(hmem p.1 hp.1).1, hp.2⟩).contDiffAt.restrict_scalars ℝ
    have h2 : ContDiffAt ℝ 1 (FW M f h ν z ε) (-((p.1 : ℂ) * I), -p.2) :=
      ContDiffAt.restrict_scalars ℝ
        (hF.analytic _ ⟨(hmem p.1 hp.1).2.1, Two.neg_mem_polyStrip hp.2⟩).contDiffAt
    have e1 : (fun p : ℝ × (ℂ × ℂ) => (((p.1 : ℂ) * I, p.2) : ℂ × ℂ × ℂ)) = Two.segL :=
      funext fun p => (Two.segL_apply p).symm
    have h3 : ContDiffAt ℝ 1 (fun p : ℝ × (ℂ × ℂ) => (((p.1 : ℂ) * I, p.2) : ℂ × ℂ × ℂ)) p := by
      rw [e1]
      exact Two.segL.contDiff.contDiffAt
    exact (ContDiffAt.comp (g := FW M f h ν z ε) p h1 h3).add
      (ContDiffAt.comp (g := FW M f h ν z ε)
        (f := fun p : ℝ × (ℂ × ℂ) => ((-((p.1 : ℂ) * I), -p.2) : ℂ × ℂ × ℂ)) p h2 h3.neg)
  · intro y hy
    simp only [hDWy]
    exact (hana y hy).differentiableOn.add_const 8
  · intro y hy α hα m
    have e : -(α + angShift m) = -α + angShift (-m) := by
      ext <;> simp [angShift] <;> ring
    simp only [DW_eq_Dsym]
    unfold Two.Dsym FW
    rw [e, TF_add_angShift, TF_add_angShift]
  · intro y hy α hα
    obtain ⟨m1, m2, m3⟩ := hmem y hy
    obtain ⟨L, Dα, hL, hDα, -, heq⟩ :=
      Two.transport_seg hF (KzV_neg M f z ε) m3 m1 m2 hα
    have h1 : HasDerivAt (fun y' : ℝ => DW M f h ν z ε ((y' : ℂ) * I, α)) (L (1, 0)) y := by
      have h2 : HasDerivAt (fun y' : ℝ => ((y', α) : ℝ × (ℂ × ℂ))) (1, 0) y :=
        (hasDerivAt_id y).prodMk (hasDerivAt_const y α)
      have h3 := (hL.comp_hasDerivAt y h2).add_const 8
      refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y' => ?_)
      exact DW_eq_Dsym M f h ν z ε _ _
    have h2 : fderiv ℂ (fun α => DW M f h ν z ε ((y : ℂ) * I, α)) α = Dα := by
      rw [hDWy]
      exact (hDα.add_const 8).fderiv
    rw [h1.deriv, h2, hE y (Ioo_subset_Icc_self hy) α hα]
    exact heq

/-- **The assumptions of Lemma 7.2 hold on the segment** for `κ₀ ≥ κ_*`, `h < h₁(κ₀)`, `|z| ≤ R₀`,
`|ε| ≤ h³` and every `ν`. -/
theorem exists_seg_data {M : TrigPoly} (hM : M.MeanZero) (f : ι → TrigPoly2) {R₀ : ℝ}
    (hR₀ : 0 < R₀) :
    ∃ κs AE A0 B : ℝ, 0 < κs ∧ 0 ≤ AE ∧ 0 ≤ A0 ∧ 0 < B ∧ ∀ κ₀ : ℝ, κs ≤ κ₀ → ∃ h₁ : ℝ, 0 < h₁ ∧
      ∀ h : ℝ, 0 < h → h < h₁ → ∀ ν : ℝ, ∀ z : ℂ, ‖z‖ ≤ R₀ → ∀ ε : ι → ℂ, epsN ε ≤ h ^ 3 →
        ∃ (EB : ℤ → ℝ → ℂ) (E1 : ℤ × ℤ → ℝ → ℂ), SegData M f h ν κ₀ AE A0 B z ε EB E1 := by
  have ha := aSing_pos
  obtain ⟨K₀, C, hK₀, hC, hsol⟩ := Two.exists_gen_sol hM (bW_nonneg f) (summable_bW f) hR₀.le
  obtain ⟨K₁, h₂, hK₁, hh₂, hTS⟩ := Efun_zero_eq_TSol hM f hR₀
  obtain ⟨κ₁, hκ₁⟩ : ∃ x, x = 2 * K₀ + K₁ := ⟨_, rfl⟩
  have hκ₁0 : 0 < κ₁ := by rw [hκ₁]; linarith
  refine ⟨κ₁ + 1 + 8 * aSing * C, 2 * aSing * C, 2 * aSing ^ 2 * C ^ 2,
    8 * C + 32 * aSing ^ 3 * C + 8, by positivity, by positivity, by positivity, by positivity,
    fun κ₀ hκ₀ => ?_⟩
  have hκC : 8 * aSing * C ≤ κ₀ := by linarith
  have hκ0 : κ₁ + 1 ≤ κ₀ := by
    have : 0 ≤ 8 * aSing * C := by positivity
    linarith
  have hκ1 : 1 ≤ κ₀ := by linarith
  refine ⟨min h₂ (min (1 / 4) (1 / (4 * κ₀))), by positivity, fun h hh hlt ν z hz ε hε => ?_⟩
  rw [lt_min_iff, lt_min_iff] at hlt
  obtain ⟨l1, l2, l3⟩ := hlt
  have hκh4 : κ₀ * h ≤ 1 / 4 := by
    have := l3.le
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hκh : 0 < κ₀ * h := by positivity
  have hκa : κ₀ * h < aSing := by linarith [three_half_lt_aSing]
  have hκ₁h : κ₁ * h ≤ 1 / 4 := le_trans (by nlinarith) hκh4
  have hκ₁h0 : 0 < κ₁ * h := by positivity
  have hKh : K₀ * (h + h) ≤ κ₁ * h := by
    rw [hκ₁]
    nlinarith
  obtain ⟨S, S', hnS, hnS', hone, hpar⟩ := hsol κ₁ h h hh (by linarith) hκ₁h0 (by linarith) hh.le
    hKh ν
  obtain ⟨S₀, S₀', hnS₀, -, hone₀, -⟩ := hsol κ₁ h 0 hh (by linarith) hκ₁h0 (by linarith) le_rfl
    (by nlinarith) ν
  -- the family of profiles through `ε`
  obtain ⟨e, he⟩ : ∃ e : ι → ℂ, e = ((epsN ε : ℝ) : ℂ)⁻¹ • ε := ⟨_, rfl⟩
  have hε0 := epsN_nonneg ε
  have hτe : ((epsN ε : ℝ) : ℂ) • e = ε := by
    rcases eq_or_lt_of_le hε0 with h0 | hpos
    · rw [he, epsN_eq_zero h0.symm]
      simp
    · rw [he, smul_inv_smul₀ (by exact_mod_cast hpos.ne')]
  have he1 : epsN e ≤ 1 := by
    rw [he, epsN_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hε0]
    exact inv_mul_le_one
  have hfam : ∀ τ : ℂ, epsN (τ • e) ≤ ‖τ‖ := fun τ => by
    rw [epsN_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) he1
  have hprof : ∀ (τ : ℂ) (r : ℝ), ‖τ‖ ≤ r → Two.ProfBd M R₀ (bW f) r (cW M f z (τ • e)) :=
    fun τ r hτ => profBd_cW M f hz ((hfam τ).trans hτ)
  have hc0 : cW M f z ((0 : ℂ) • e) = cW M f z 0 := by rw [zero_smul]
  have hcz : ∀ k : ℤ × ℤ, k.1 ≠ 0 → cW M f z 0 k = 0 := fun k hk => by simp [cW, hk]
  have hc00 : cW M f z 0 0 = 0 := by
    have : M.coeff 0 = 0 := hM
    simp [cW, this]
  have hτn : ‖((epsN ε : ℝ) : ℂ)‖ = epsN ε := by
    rw [Complex.norm_real, Real.norm_of_nonneg hε0]
  have hh2 : h ^ 3 < h / 2 := by nlinarith [pow_pos hh 2]
  obtain ⟨Hε, hIs, hwF⟩ := hone _ (hτe ▸ hprof ((epsN ε : ℝ) : ℂ) h (by rw [hτn]; nlinarith))
  obtain ⟨H₀, hIs₀, hwF₀⟩ := hone₀ _ (hc0 ▸ hprof 0 0 (by simp))
  -- the segment
  have hseg : ∀ y : ℝ, |y| ≤ aSing - κ₀ * h → (y : ℂ) * I ∈ Dloc 1 ∪ Dout 2 κ₁ h := by
    intro y hy
    refine seg_mem_D two_pos (lt_of_le_of_lt hy ?_)
    have : (κ₁ + 1) * h ≤ κ₀ * h := mul_le_mul_of_nonneg_right hκ0 hh.le
    linarith
  have hsegn : ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h),
      (y : ℂ) * I ∈ Dloc 1 ∪ Dout 2 κ₁ h ∧ -((y : ℂ) * I) ∈ Dloc 1 ∪ Dout 2 κ₁ h := fun y hy => by
    have h1 : |y| ≤ aSing - κ₀ * h := abs_le.mpr ⟨hy.1, hy.2⟩
    refine ⟨hseg y h1, ?_⟩
    rw [neg_iy]
    exact hseg _ (by rwa [abs_neg])
  have hyS1 : aSing - κ₀ * h < aSing := by linarith
  have hyp := Two.seg_hyp (c := fun τ => cW M f z (τ • e)) (τ := ((epsN ε : ℝ) : ℂ)) (A := h)
    (η := h) (ν := ν) hh isOpen_D hκ1 hκa hC hh.le (by rw [hc0]; exact hc00) (by nlinarith)
    (by rw [hτn]; exact hε.trans (le_of_eq (by ring))) (by rw [hτn]; exact hε.trans_lt hh2) hnS
    hnS₀ (fun τ' hτ' => (hone _ (hprof τ' h hτ')).1) (by rw [hc0]; exact H₀)
    (fun k u hu => (hpar (ball 0 h) isOpen_ball (fun τ => cW M f z (τ • e))
      (fun τ hτ => hprof τ h (mem_ball_zero_iff.mp hτ).le) (fun k => by
        unfold cW
        refine (differentiableOn_const _).fun_add (DifferentiableOn.fun_sum fun i _ => ?_)
        simp only [Pi.smul_apply, smul_eq_mul]
        exact (differentiableOn_id.mul_const _).mul_const _) k u hu).1) hseg
  simp only [hτe, hc0] at hyp
  obtain ⟨hEB, hE1, hmean⟩ := hyp
  have hIs' : Two.IsSol (KzV M f z ε) (ν, 1 / h) (Dloc 1 ∪ Dout 2 κ₁ h) 1 (Two.nrmS 1 S)
      (Two.nrmS 1 S') (FW M f h ν z ε) := by
    have h1 := hIs
    rw [Kc_cW] at h1
    exact h1
  have hEs : ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), ∀ α ∈ polyStrip 1,
      1 + evalF (embF (Two.EBt (cW M f z 0) (ν, 1 / h) (aSing - κ₀ * h))
        + Two.E1t (cW M f z ε) (cW M f z 0) (ν, 1 / h) (aSing - κ₀ * h)) y α
        = (dirD (1, 0, 0) (FW M f h ν z ε) ((y : ℂ) * I, α)
          + dirD (1, 0, 0) (FW M f h ν z ε) (-((y : ℂ) * I), -α))
            / (2 * psi0 ((y : ℂ) * I) ^ 2) := by
    intro y hy α hα
    rw [Two.E_split Hε hcz hy hyS1 hseg hα, ← hwF _ ⟨(hsegn y hy).1, hα⟩,
      ← hwF _ ⟨(hsegn y hy).2, Two.neg_mem_polyStrip hα⟩]
    rfl
  refine ⟨Two.EBt (cW M f z 0) (ν, 1 / h) (aSing - κ₀ * h),
    Two.E1t (cW M f z ε) (cW M f z 0) (ν, 1 / h) (aSing - κ₀ * h),
    { EB_norm := hEB
      EB_mean := hmean
      E1_norm := ⟨hE1.1, hE1.2.trans (le_of_eq (by ring))⟩
      EB_eq := fun y hy α hα => ?_
      E_eq := fun y hy α hα => ?_
      transport := solTr_DW f hκh hIs' hseg hEs
      D_bound := fun y hy α hα => ?_
      shift := fun N hN hK y hy α hα => ?_ }⟩
  · -- the background part
    have hD := fun (u : ℂ) (hu : u ∈ Dloc 1 ∪ Dout 2 κ₁ h) (β : ℂ × ℂ) (hβ : β ∈ polyStrip 1) =>
      hTS (κ₁ * h) h hh l1 (mul_le_mul_of_nonneg_right (by rw [hκ₁]; linarith) hh.le) hκ₁h z hz ν u
        (by rw [← Two.Drho_eq]; exact hu) β hβ
    have h1 := Two.E_split H₀ hcz hy hyS1 hseg hα
    have h0 : Two.E1t (cW M f z 0) (cW M f z 0) (ν, 1 / h) (aSing - κ₀ * h) = 0 := by
      funext k v
      unfold Two.E1t
      rw [sub_self]
      rfl
    rw [h0, add_zero, ← hwF₀ _ ⟨(hsegn y hy).1, hα⟩,
      ← hwF₀ _ ⟨(hsegn y hy).2, Two.neg_mem_polyStrip hα⟩] at h1
    have h2 := hD _ (hsegn y hy).1 α hα
    have h3 := hD _ (hsegn y hy).2 (-α) (Two.neg_mem_polyStrip hα)
    rw [← h2, show (-α.2 : ℂ) = (-α).2 from rfl, ← h3]
    unfold Two.Efun FW
    have h4 := psi0_iy_ne_zero (lt_of_le_of_lt (abs_le.mpr ⟨hy.1, hy.2⟩) hyS1)
    simp only [psi0_neg]
    rw [eq_sub_of_add_eq' h1]
    field_simp
    ring
  · rw [hEs y hy α hα]
    unfold pU Two.Pgr
    simp only [psi0_neg]
    have h4 := psi0_iy_ne_zero (lt_of_le_of_lt (abs_le.mpr ⟨hy.1, hy.2⟩) hyS1)
    field_simp
  · have h1 := (Two.seg_transport (c := fun τ => cW M f z (τ • e)) (τ := ((epsN ε : ℝ) : ℂ))
      (K := KzV M f z ε) (ν := ν) hh (by linarith) hκ1 hC (by rw [hc0]; exact hcz)
      (KzV_neg M f z ε) hnS hnS' (by simp only [hτe]; exact Hε) (by simp only [hτe]; exact hIs')
      (by simp only [hτe]; exact hwF) hseg hy hα).2
    simp only [hτe] at h1
    rw [DW_eq_Dsym]
    refine (norm_add_le _ _).trans ?_
    have h2 : ‖(8 : ℂ)‖ ≤ 8 / h := by
      rw [le_div_iff₀ hh]
      norm_num
      linarith
    calc ‖Two.Dsym (FW M f h ν z ε) ((y : ℂ) * I) α‖ + ‖(8 : ℂ)‖
        ≤ (8 * C + 32 * aSing ^ 3 * C) / h + 8 / h := add_le_add h1 h2
      _ = (8 * C + 32 * aSing ^ 3 * C + 8) / h := by ring
  · have hα' : (α.1, α.2 + 2 * (π : ℂ) / N) ∈ polyStrip 1 := by
      refine ⟨hα.1, ?_⟩
      have hs : (2 * (π : ℂ) / N).im = 0 := by
        rw [show (2 * (π : ℂ) / N) = ((2 * π / N : ℝ) : ℂ) by push_cast; ring]
        exact Complex.ofReal_im _
      change |(α.2 + 2 * (π : ℂ) / N).im| < 1
      rw [Complex.add_im, hs, add_zero]
      exact hα.2
    have h1 := hEs y hy _ hα'
    have h2 := hEs y hy α hα
    have h3 := dirD_FW_shift M f h ν z ε hN hK (1, 0, 0) ((y : ℂ) * I) α.1 α.2
    have h4 := dirD_FW_shift M f h ν z ε hN hK (1, 0, 0) (-((y : ℂ) * I)) (-α.1)
      (-(α.2 + 2 * (π : ℂ) / N))
    have e1 : -(α.2 + 2 * (π : ℂ) / N) + 2 * (π : ℂ) / N = -α.2 := by ring
    rw [e1] at h4
    have e2 : (-(α.1, α.2 + 2 * (π : ℂ) / N) : ℂ × ℂ) = (-α.1, -(α.2 + 2 * (π : ℂ) / N)) := rfl
    have e3 : (-α : ℂ × ℂ) = (-α.1, -α.2) := rfl
    rw [e2, h3, ← h4] at h1
    rw [e3] at h2
    exact add_left_cancel (h1.trans h2.symm)

/-- **Items 1–3 of Lemma 7.3 with explicit constants**, for the output of Lemma 7.2 with `ρ = 1`,
`ς = 1/8`: `ε₀ = 18 A_E h/a + 4ah`, `C_N = cHess N κ₀ ρ₂`, `ρ₂ = 1 - 3/8`. -/
theorem SegData.items {M : TrigPoly} {f : ι → TrigPoly2} {h ν κ₀ AE A0 B ν₀ : ℝ} {z : ℂ}
    {ε : ι → ℂ} {EB : ℤ → ℝ → ℂ} {E1 : ℤ × ℤ → ℝ → ℂ} {HB : ℤ → ℝ → ℂ} {H1 : ℤ × ℤ → ℝ → ℂ}
    {W : ℝ → ℂ × ℂ → ℂ} {W₀ : ℝ → ℂ} {𝔞 : ℝ → ℂ × ℂ → ℂ × ℂ}
    (HD : SegData M f h ν κ₀ AE A0 B z ε EB E1)
    (HS : Straightening 1 aSing h κ₀ ν AE A0 (h ^ 2) (1 / 8) h (evalF (embF EB + E1)) HB H1
      W W₀ 𝔞) (hh : 0 < h) (hyS : 0 < aSing - κ₀ * h)
    (hW : ∀ y ∈ Icc (-(aSing - κ₀ * h)) (aSing - κ₀ * h), ‖W₀ y‖ ≤ h)
    (hε₀ : 18 * AE * (h / aSing) + 4 * aSing * h ≤ 1 / 8 / 8) (hν₀ : 0 ≤ ν₀)
    (hν : |ν| ≤ ν₀ * h) (hb : h ≤ aSing - (κ₀ + 1) * h)
    (hr : ν₀ * h * (aSing - (κ₀ + 1) * h) + (18 * AE * (h / aSing) + 4 * aSing * h)
      ≤ (1 - 3 * (1 / 8)) / 4) :
    (∀ k : ℤ × ℤ, ‖cK (fun β => DW M f h ν z ε (0, 𝔞 0 β)) k‖
      ≤ B / h * Real.exp (-(5 / 8 * kabs k))
        * Real.exp (-(|lamK (ν, 1 / h) k| * (aSing - (κ₀ + 1) * h)))) ∧
    (‖bMap ν h W W₀ 0 0‖ ≤ 18 * AE * (h / aSing) + 4 * aSing * h ∧
      (∀ α ∈ polyStrip (1 - 1 / 8),
        ‖fderiv ℂ (bMap ν h W W₀ 0) α - ContinuousLinearMap.id ℂ (ℂ × ℂ)‖
          ≤ 4 * (18 * AE * (h / aSing) + 4 * aSing * h) / (1 / 8)) ∧
      FdetW M f h ν z ε = (jacM (bMap ν h W W₀ 0) 0).det ^ 2
        * (hessM (fun β => DW M f h ν z ε (0, 𝔞 0 β)) (bMap ν h W W₀ 0 0)).det) ∧
    ∀ N : ℕ, 1 ≤ N → (∀ α : ℂ × ℂ, KzV M f z ε (α.1, α.2 + 2 * π / N) = KzV M f z ε α) →
      ‖dir2 (1, 0) (dir2 (0, 1) fun β => DW M f h ν z ε (0, 𝔞 0 β)) (bMap ν h W W₀ 0 0)‖
        + ‖dir2 (0, 1) (dir2 (0, 1) fun β => DW M f h ν z ε (0, 𝔞 0 β)) (bMap ν h W W₀ 0 0)‖
          ≤ 2 * cHess N κ₀ (1 - 3 * (1 / 8)) * (B / h) * Real.exp (-(N * aSing / h)) ∧
      ‖dir2 (1, 0) (dir2 (1, 0) fun β => DW M f h ν z ε (0, 𝔞 0 β)) (bMap ν h W W₀ 0 0)‖
        ≤ 64 / (1 - 3 * (1 / 8)) ^ 2 * (B / h) ∧
      ‖FdetW M f h ν z ε‖ ≤ 25 / 4 * (cHess N κ₀ (1 - 3 * (1 / 8))
        * (64 / (1 - 3 * (1 / 8)) ^ 2 + cHess N κ₀ (1 - 3 * (1 / 8)))) * (B / h) ^ 2
          * Real.exp (-(N * aSing / h)) := by
  have ha := aSing_pos
  have hBb : ∀ y ∈ Ioo (-(aSing - κ₀ * h)) (aSing - κ₀ * h), ∀ α ∈ polyStrip (1 - 1 / 8),
      ‖DW M f h ν z ε ((y : ℂ) * I, α)‖ ≤ B / h := fun y hy α hα =>
    HD.D_bound y hy α ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have h00 : ((0 : ℝ) : ℂ) * I = 0 := by simp
  have hcrit : fderiv ℂ (fun α => DW M f h ν z ε (((0 : ℝ) : ℂ) * I, α)) 0 = 0 := by
    rw [h00]
    exact Two.fderiv_even_zero fun α => (DW_zero M f h ν z ε α).2
  have hdet : (hessM (fun α => DW M f h ν z ε (((0 : ℝ) : ℂ) * I, α)) 0).det
      = FdetW M f h ν z ε := by
    rw [h00]
    rfl
  refine ⟨fun k => ?_, ?_, fun N hN hK => ?_⟩
  · -- item 1
    have h1 := HS.Xk_zero_bound (by norm_num) (by norm_num) hyS HD.transport hBb hW k
    rw [h00] at h1
    have e1 : (1 : ℝ) - 3 * (1 / 8) = 5 / 8 := by norm_num
    have e2 : aSing - κ₀ * h - h = aSing - (κ₀ + 1) * h := by ring
    rwa [e1, e2] at h1
  · -- item 2
    obtain ⟨d1, -, -, d4⟩ := HS.det_eq (by norm_num) (by norm_num) hyS HD.transport hε₀ hcrit
    rw [hdet, h00] at d4
    exact ⟨d1, fun α hα => HS.fderiv_b_sub_id (by norm_num) hyS hα, d4⟩
  · -- item 3
    have hN0 : 0 < N := hN
    obtain ⟨b1, b2, b3⟩ := HS.hess_bounds hh (by norm_num) (by norm_num) hyS HD.transport hBb hW
      hε₀ hcrit hN (HD.shift N hN0 hK) (fun α _ => DW_shift M f h ν z ε hN0 hK _ α) hν₀ hν hb hr ha
    rw [hdet] at b3
    rw [h00] at b1 b2
    exact ⟨b1, b2, b3⟩

/-- `|W₀| ≤ h` on the segment if `κ₀ ≥ 2A_W` and `8ah ≤ 1`. -/
theorem Straightening.W0_le {ρ a h κ₀ ν AE A0 ς η : ℝ} {E : ℝ → ℂ × ℂ → ℂ} {HB : ℤ → ℝ → ℂ}
    {H1 : ℤ × ℤ → ℝ → ℂ} {W : ℝ → ℂ × ℂ → ℂ} {W₀ : ℝ → ℂ} {𝔞 : ℝ → ℂ × ℂ → ℂ × ℂ}
    (H : Straightening ρ a h κ₀ ν AE A0 (h ^ 2) ς η E HB H1 W W₀ 𝔞) (hh : 0 < h) (hκ0 : 0 < κ₀)
    (hA0 : 0 ≤ A0) (hκW : 2 * (A0 + 20 * AE ^ 2) ≤ κ₀) (h8 : 8 * a * h ≤ 1) :
    ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), ‖W₀ y‖ ≤ h := by
  intro y hy
  refine (H.W0_bound y hy).trans ?_
  have hδ : κ₀ * h ≤ dlt a y := dlt_pos_of_mem hy
  have h1 : h ^ 2 / dlt a y ≤ h / κ₀ := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hδ) hκ0]
    nlinarith
  have h2 : (A0 + 20 * AE ^ 2) * (h / κ₀) ≤ h / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ hκ0 two_pos]
    nlinarith
  have h3 : 4 * a * h ^ 2 ≤ h / 2 := by nlinarith
  have h4 : (A0 + 20 * AE ^ 2) * (h ^ 2 / dlt a y) ≤ (A0 + 20 * AE ^ 2) * (h / κ₀) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  linarith

/-- One constant for all the estimates. -/
theorem exists_C6 {B c₀ cN : ℝ} (hB : 0 < B) (hc₀ : 0 < c₀) (hcN : 0 ≤ cN) :
    ∃ C₆ : ℝ, 0 < C₆ ∧ B ≤ C₆ ∧ 32 * c₀ ≤ C₆ ∧ 2 * cN * B ≤ C₆ ∧
      64 / (1 - 3 * (1 / 8) : ℝ) ^ 2 * B ≤ C₆ ∧
      25 / 4 * (cN * (64 / (1 - 3 * (1 / 8) : ℝ) ^ 2 + cN)) * B ^ 2 ≤ C₆ := by
  have q1 : 0 ≤ 2 * cN * B := by positivity
  have q2 : 0 ≤ 64 / (1 - 3 * (1 / 8) : ℝ) ^ 2 * B := by positivity
  have q3 : 0 ≤ 25 / 4 * (cN * (64 / (1 - 3 * (1 / 8) : ℝ) ^ 2 + cN)) * B ^ 2 := by positivity
  refine ⟨B + 32 * c₀ + 2 * cN * B + 64 / (1 - 3 * (1 / 8) : ℝ) ^ 2 * B
      + 25 / 4 * (cN * (64 / (1 - 3 * (1 / 8) : ℝ) ^ 2 + cN)) * B ^ 2, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith

theorem div_mul_exp_le {x C h r : ℝ} (hh : 0 < h) (hx : x ≤ C) (n : ℕ) :
    x / h ^ n * Real.exp r ≤ C / h ^ n * Real.exp r :=
  mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hx (by positivity)) (Real.exp_pos _).le

/-- **Lemma 7.3.** Let `|z| ≤ R₀`, `|ε| ≤ h^P` with `P = 3`, `|ν| ≤ ν₀h`, and let `N ≥ 1`. There are
`κ_*`, `A_E`, `A₀` such that for `κ₀ ≥ κ_*` there are `C₆`, `h₆ > 0` with the following property.
For `0 < h < h₆` the function `E = (p^u + p^s)/(2ψ₀) - 1` on the segment `u = iy`,
`|y| ≤ y_* = a - κ₀h`, satisfies the assumptions of Lemma 7.2 with `E_B = ½(E^u_B + E^s_B)`,
`ε_E = h²` (`SegData`); Lemma 7.2 (`ρ = 1`, `ς = 1/8`) gives `W`, `W₀`, `𝔟_y`, `𝔞_y`, and for
`X(y, β) = 𝒟(iy, 𝔞_y(β))`:
1. `|X_k(0)| ≤ (C₆/h) e^{-ρ₂|k|} exp[-|λ_k| (a - (κ₀ + 1)h)]`, `ρ₂ = 5/8` (the paper has `σ/4`);
2. `F = (det ∂_α 𝔟₀(0))² det ∂²_β X(0, β₀)`, `β₀ = 𝔟₀(0)`, `|β₀| ≤ C₆h`,
   `‖∂_α 𝔟₀(α) - Id‖ ≤ C₆h` for `α ∈ 𝕋²_{ρ₁}`, `ρ₁ = 7/8`;
3. if `K(x, θ + 2π/N) = K(x, θ)`, then `|∂₁∂₂X(0, β₀)| + |∂₂²X(0, β₀)| ≤ (C₆/h) e^{-Na/h}`,
   `|∂₁²X(0, β₀)| ≤ C₆/h` and `|F| ≤ (C₆/h²) e^{-Na/h}`.

The paper has `P = Λ + 5 = 98`, because the manifolds are continued there along trajectories. -/
theorem lemma_7_3 {M : TrigPoly} (hM : M.MeanZero) (f : ι → TrigPoly2) {R₀ ν₀ : ℝ}
    (hR₀ : 0 < R₀) (hν₀ : 0 ≤ ν₀) {N : ℕ} (hN : 1 ≤ N) :
    ∃ κs AE A0 B : ℝ, 0 < κs ∧ 0 ≤ AE ∧ 0 ≤ A0 ∧ 0 < B ∧ ∀ κ₀ : ℝ, κs ≤ κ₀ →
      ∃ C₆ h₆ : ℝ, 0 < C₆ ∧ 0 < h₆ ∧ ∀ h : ℝ, 0 < h → h < h₆ → ∀ ν : ℝ, |ν| ≤ ν₀ * h →
        ∀ z : ℂ, ‖z‖ ≤ R₀ → ∀ ε : ι → ℂ, epsN ε ≤ h ^ 3 →
          ∃ (EB : ℤ → ℝ → ℂ) (E1 : ℤ × ℤ → ℝ → ℂ) (HB : ℤ → ℝ → ℂ) (H1 : ℤ × ℤ → ℝ → ℂ)
            (W : ℝ → ℂ × ℂ → ℂ) (W₀ : ℝ → ℂ) (𝔞 : ℝ → ℂ × ℂ → ℂ × ℂ),
            SegData M f h ν κ₀ AE A0 B z ε EB E1 ∧
            Straightening 1 aSing h κ₀ ν AE A0 (h ^ 2) (1 / 8) h (evalF (embF EB + E1)) HB H1
              W W₀ 𝔞 ∧
            (∀ k : ℤ × ℤ, ‖cK (fun β => DW M f h ν z ε (0, 𝔞 0 β)) k‖
              ≤ C₆ / h * Real.exp (-(5 / 8 * kabs k))
                * Real.exp (-(|lamK (ν, 1 / h) k| * (aSing - (κ₀ + 1) * h)))) ∧
            (‖bMap ν h W W₀ 0 0‖ ≤ C₆ * h ∧
              (∀ α ∈ polyStrip (1 - 1 / 8),
                ‖fderiv ℂ (bMap ν h W W₀ 0) α - ContinuousLinearMap.id ℂ (ℂ × ℂ)‖ ≤ C₆ * h) ∧
              FdetW M f h ν z ε = (jacM (bMap ν h W W₀ 0) 0).det ^ 2
                * (hessM (fun β => DW M f h ν z ε (0, 𝔞 0 β)) (bMap ν h W W₀ 0 0)).det) ∧
            ((∀ α : ℂ × ℂ, KzV M f z ε (α.1, α.2 + 2 * π / N) = KzV M f z ε α) →
              ‖dir2 (1, 0) (dir2 (0, 1) fun β => DW M f h ν z ε (0, 𝔞 0 β)) (bMap ν h W W₀ 0 0)‖
                + ‖dir2 (0, 1) (dir2 (0, 1) fun β => DW M f h ν z ε (0, 𝔞 0 β))
                  (bMap ν h W W₀ 0 0)‖ ≤ C₆ / h * Real.exp (-(N * aSing / h)) ∧
              ‖dir2 (1, 0) (dir2 (1, 0) fun β => DW M f h ν z ε (0, 𝔞 0 β))
                (bMap ν h W W₀ 0 0)‖ ≤ C₆ / h ∧
              ‖FdetW M f h ν z ε‖ ≤ C₆ / h ^ 2 * Real.exp (-(N * aSing / h))) := by
  have ha := aSing_pos
  obtain ⟨κ₁, AE, A0, B, hκ₁, hAE, hA0, hB, hdata⟩ := exists_seg_data hM f hR₀
  refine ⟨max κ₁ (3 + 4608 * AE + 2 * (A0 + 20 * AE ^ 2)), AE, A0, B, lt_max_of_lt_left hκ₁, hAE,
    hA0, hB, fun κ₀ hκ₀ => ?_⟩
  rw [max_le_iff] at hκ₀
  obtain ⟨hκa, hκb⟩ := hκ₀
  have hAW : 0 ≤ 2 * (A0 + 20 * AE ^ 2) := by positivity
  have hκ3 : 3 ≤ κ₀ := by nlinarith
  have hκAE : 4608 * AE ≤ κ₀ := by linarith
  have hκW : 2 * (A0 + 20 * AE ^ 2) ≤ κ₀ := by nlinarith
  have hκ0 : 0 < κ₀ := by linarith
  obtain ⟨h₁, hh₁, hseg⟩ := hdata κ₀ hκa
  -- the constants
  obtain ⟨c₀, hc₀⟩ : ∃ x, x = 18 * AE / aSing + 4 * aSing := ⟨_, rfl⟩
  have hc₀0 : 0 < c₀ := by rw [hc₀]; positivity
  obtain ⟨cN, hcN⟩ : ∃ x, x = cHess N κ₀ (1 - 3 * (1 / 8)) := ⟨_, rfl⟩
  have hcN0 : 0 ≤ cN := by rw [hcN]; exact cHess_nonneg _ _ _
  obtain ⟨C₆, hC₆0, cB, cc, c1, c2, c3⟩ := exists_C6 hB hc₀0 hcN0
  obtain ⟨h₂, hh₂, hsm⟩ := exists_threshold (((eventually_mul_le 5 one_pos).and
    (eventually_mul_le (2048 * aSing) one_pos)).and ((eventually_mul_le (64 * c₀) one_pos).and
      ((eventually_mul_le (ν₀ * aSing) (by norm_num : (0 : ℝ) < 1 / 16)).and
        ((eventually_mul_le (κ₀ + 2) ha).and (eventually_mul_le ν₀ one_pos)))))
  refine ⟨C₆, min h₁ h₂, hC₆0, lt_min hh₁ hh₂, fun h hh hlt ν hν z hz ε hε => ?_⟩
  obtain ⟨⟨s1, s2⟩, s3, s4, s5, s6⟩ := hsm h hh (hlt.trans_le (min_le_right _ _))
  obtain ⟨EB, E1, HD⟩ := hseg h hh (hlt.trans_le (min_le_left _ _)) ν z hz ε hε
  have hyS : 0 < aSing - κ₀ * h := by nlinarith
  have hν1 : |ν| ≤ 1 / h := by
    refine hν.trans (s6.trans ?_)
    rw [le_div_iff₀ hh]
    linarith
  -- Lemma 7.2
  obtain ⟨HB, H1, W, W₀, 𝔞, HS⟩ := lemma_7_2 (ρ := 1) (ς := 1 / 8) (A0 := A0) (by norm_num)
    (by norm_num) hh ha (by
      refine max_le (by linarith) (max_le (by linarith) ?_)
      rw [div_le_iff₀ (by norm_num)]
      linarith) (lt_min (by linarith) (by
        rw [lt_div_iff₀ (by positivity)]
        nlinarith)) hν1 (by linarith) HD.EB_norm.1 HD.EB_norm.2 HD.EB_mean HD.E1_norm.1
    HD.E1_norm.2 le_rfl
  refine ⟨EB, E1, HB, H1, W, W₀, 𝔞, HD, HS, ?_⟩
  -- the small quantities
  have hW := HS.W0_le hh hκ0 hA0 hκW (by nlinarith)
  have e0 : 18 * AE * (h / aSing) + 4 * aSing * h = c₀ * h := by
    rw [hc₀]
    ring
  have hε₀ : 18 * AE * (h / aSing) + 4 * aSing * h ≤ 1 / 8 / 8 := by
    rw [e0]
    linarith
  obtain ⟨i1, ⟨d1, d2, d4⟩, i3⟩ := HD.items HS hh hyS hW hε₀ hν₀ hν (by linarith) (by
    rw [e0]
    have h1 : ν₀ * h * (aSing - (κ₀ + 1) * h) ≤ ν₀ * h * aSing := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      nlinarith
    norm_num
    nlinarith)
  rw [e0] at d1 d2
  refine ⟨fun k => (i1 k).trans ?_, ⟨d1.trans ?_, fun α hα => (d2 α hα).trans ?_, d4⟩,
    fun hK => ?_⟩
  · have h2 : B / h ≤ C₆ / h := div_le_div_of_nonneg_right cB hh.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
      (Real.exp_pos _).le
  · exact mul_le_mul_of_nonneg_right (by linarith) hh.le
  · have e3 : 4 * (c₀ * h) / (1 / 8) = 32 * c₀ * h := by ring
    rw [e3]
    exact mul_le_mul_of_nonneg_right cc hh.le
  · obtain ⟨b1, b2, b3⟩ := i3 N hN hK
    rw [← hcN] at b1 b3
    refine ⟨b1.trans ?_, b2.trans ?_, b3.trans ?_⟩
    · have h1 := div_mul_exp_le (r := -(N * aSing / h)) hh c1 1
      rw [pow_one] at h1
      rwa [mul_div_assoc] at h1
    · rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right c2 hh.le
    · have h1 := div_mul_exp_le (r := -(N * aSing / h)) hh c3 2
      rwa [mul_div_assoc, ← div_pow] at h1

end

end Separatrix.Dynamics
