module

public import Separatrix.Laplace.SeriesDecay

/-!
# The identification `W^+ = w^u`, `W^- = w^s` (Section 11.4, Step 4)

* `LapT.coeff_eq_11_9`, `LapT.Wt_eq`: the coefficient of `z^j` of the linearized equation (11.9) for
  `W^±`, in `TR Ω` and pointwise.
* `LapT.w_eq_Wt`: **a family of solutions of (11.7) for the profiles `M + t p`** whose domain `D 0`
  lies in `Ω`, stays away from zero, and on which the transforms of `KB` decay, **has
  `w_{j+1} = W_j` on `Dom (j + 1)`** (the coefficient `w_{j+1}` of `z^j` in the series `w` of the
  paper). The proof is the induction on `j` of the paper: both sides solve the same equation (11.9)
  in order `j`, with `v = ṽ` by (11.17), and decay as `O(1/|x|)`, so Lemma 11.3 applies.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Laplace

open Complex Set Filter Topology AddMonoidAlgebra Finset Separatrix.Borel Separatrix.Formal
open scoped Real PowerSeries

namespace LapT

variable (L : LapT) {M : TrigPoly} (p : TrigPoly)

/-- The coefficient of `z^j` of equation (11.9) for `W^±` in `TR Ω`. -/
theorem coeff_eq_11_9 (hM : M.Gap) {E : ℕ → Finset ℤ}
    (hE : ∀ j, (PowerSeries.coeff j (L.Gser M p)).coeff.support ⊆ E j) (j : ℕ) :
    coordR L.Ω * (DxR L.isOpen (PowerSeries.coeff j (L.Wser M p E))
        - ∑ q ∈ antidiagonal j, PowerSeries.coeff q.1 (L.vser M)
          * DxR L.isOpen (PowerSeries.coeff q.2 (L.Wser M p E))
        - algebraMap ℂ (TR L.Ω) I * DθR (PowerSeries.coeff j (L.Wser M p E)))
      = PowerSeries.coeff j (L.Wser M p E) + PowerSeries.coeff j (L.Wser M p E)
        - (∑ q ∈ antidiagonal j, PowerSeries.coeff q.1 (L.vser M)
              * PowerSeries.coeff q.2 (L.Wser M p E)
          + ∑ q ∈ antidiagonal j, PowerSeries.coeff q.1 (L.vser M)
              * PowerSeries.coeff q.2 (L.Wser M p E))
        + coordR L.Ω * ∑ q ∈ antidiagonal j, DxR L.isOpen (PowerSeries.coeff q.1 (L.vser M))
          * PowerSeries.coeff q.2 (L.Wser M p E)
        + (if j = 0 then L.PR p else 0) := by
  have h0 := L.eq_11_9_W p hM hE
  have h2 : PowerSeries.C (coordR L.Ω) * ((1 - L.vser M) * liftD (DxR L.isOpen) (L.Wser M p E)
        - PowerSeries.C (algebraMap ℂ (TR L.Ω) I) * liftD DθR (L.Wser M p E))
      = (L.Wser M p E + L.Wser M p E) - (L.vser M * L.Wser M p E + L.vser M * L.Wser M p E)
        + PowerSeries.C (coordR L.Ω) * (liftD (DxR L.isOpen) (L.vser M) * L.Wser M p E)
        + PowerSeries.C (L.PR p) := by
    rw [h0]
    ring
  have h := congrArg (PowerSeries.coeff j) h2
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, sub_mul, one_mul] at h
  simp only [PowerSeries.coeff_mul, coeff_liftD, PowerSeries.coeff_C] at h
  linear_combination h

/-- **Equation (11.9) for `W^±_j`** in the form of `Sol.eq_11_9` (order `j + 1` there). -/
theorem Wt_eq (hM : M.Gap) {E : ℕ → Finset ℤ}
    (hE : ∀ j, (PowerSeries.coeff j (L.Gser M p)).coeff.support ⊆ E j) (j : ℕ) {x : ℂ}
    (hx : x ∈ L.Ω) (θ : ℝ) :
    x * (deriv (fun y => L.Wt p M E j y θ) x - I * deriv (fun θ' => L.Wt p M E j x θ') θ)
        - 2 * L.Wt p M E j x θ
      = x * ∑ kl ∈ antidiagonal j, (L.Wt p M E kl.1 x θ * deriv (fun y => L.vt M kl.2 y θ) x
          + L.vt M kl.1 x θ * deriv (fun y => L.Wt p M E kl.2 y θ) x)
        - ∑ kl ∈ antidiagonal j, (L.Wt p M E kl.1 x θ * L.vt M kl.2 x θ
          + L.vt M kl.1 x θ * L.Wt p M E kl.2 x θ)
        + if j = 0 then p.evalC θ else 0 := by
  have h := congrArg (fun P => evC P x θ) (L.coeff_eq_11_9 p hM hE j)
  simp only [evC_mul, evC_sub, evC_add, evC_sum, evC_coordR hx] at h
  rw [evC_algebraMap hx] at h
  have hP : evC (if j = 0 then L.PR p else 0) x θ = if j = 0 then p.evalC θ else 0 := by
    split_ifs
    · rw [PR, evC_trigR hx]
      rfl
    · exact evC_zero x θ
  rw [hP] at h
  simp only [Wt, vt, deriv_evC_x L.isOpen _ hx, deriv_evC_θ]
  have hs1 : ∑ kl ∈ antidiagonal j, evC (PowerSeries.coeff kl.1 (L.Wser M p E)) x θ
        * evC (DxR L.isOpen (PowerSeries.coeff kl.2 (L.vser M))) x θ
      = ∑ kl ∈ antidiagonal j, evC (DxR L.isOpen (PowerSeries.coeff kl.1 (L.vser M))) x θ
        * evC (PowerSeries.coeff kl.2 (L.Wser M p E)) x θ := by
    rw [← Finset.Nat.sum_antidiagonal_swap]
    refine Finset.sum_congr rfl fun kl _ => ?_
    rw [Prod.fst_swap, Prod.snd_swap, mul_comm]
  have hs2 : ∑ kl ∈ antidiagonal j, evC (PowerSeries.coeff kl.1 (L.Wser M p E)) x θ
        * evC (PowerSeries.coeff kl.2 (L.vser M)) x θ
      = ∑ kl ∈ antidiagonal j, evC (PowerSeries.coeff kl.1 (L.vser M)) x θ
        * evC (PowerSeries.coeff kl.2 (L.Wser M p E)) x θ := by
    rw [← Finset.Nat.sum_antidiagonal_swap]
    refine Finset.sum_congr rfl fun kl _ => ?_
    rw [Prod.fst_swap, Prod.snd_swap, mul_comm]
  simp only [Finset.sum_add_distrib]
  linear_combination h - x * hs1 + hs2

/-- **`w_{j+1} = W_j`** (Step 4 of Section 11.4): a family of solutions of (11.7) for the profiles
`M + t p` whose domain `D 0` lies in `Ω`, stays away from zero, and on which the transforms of `KB`
decay, has `w_{j+1} = W_j` on `Dom (j + 1)`. -/
theorem w_eq_Wt (hM0 : M.MeanZero) (hM : M.Gap) (hp0 : p.MeanZero) {Mf pf : ℂ → ℂ}
    (S : Sol Mf pf) (hMf : ∀ θ : ℝ, Mf θ = M.evalC θ) (hpf : ∀ θ : ℝ, pf θ = p.evalC θ)
    (hD : S.D 0 ⊆ L.Ω) (hdec : L.DecayK (S.D 0)) {δ : ℝ} (hδ : 0 < δ)
    (hδS : ∀ x ∈ S.D 0, δ ≤ ‖x‖) {E : ℕ → Finset ℤ}
    (hE : ∀ j, (PowerSeries.coeff j (L.Gser M p)).coeff.support ⊆ E j) (j : ℕ) :
    ∀ x ∈ S.Dom (j + 1), ∀ θ : ℝ, S.w (j + 1) x θ = L.Wt p M E j x θ := by
  have hv := L.v_eq_vt hM0 hM S hMf hD (DecayK.classA L hdec)
  have hU0' : ∀ n, S.Dom n ⊆ S.D 0 := fun n x hx => by
    simpa using S.mem_D_of_mem_Dom (Nat.zero_le n) hx
  have hO0 := S.isOpen 0
  -- the orders zero
  have hv0 : ∀ y ∈ S.D 0, ∀ θ : ℝ, S.v 0 y θ = 0 := fun y hy θ => S.zero 0 y hy θ
  have hw0 : ∀ y ∈ S.D 0, ∀ θ : ℝ, S.w 0 y θ = 0 := fun y hy θ => by
    simp only [Sol.w, zero_add, Finset.sum_range_one, Nat.cast_zero]
    rw [S.zero 0 y hy θ, mul_zero]
  have hdv : ∀ a, ∀ y ∈ S.D 0, ∀ θ : ℝ,
      deriv (fun y => S.v a y θ) y = deriv (fun y => L.vt M a y θ) y := fun a y hy θ => by
    have h : (fun y => S.v a y θ) =ᶠ[𝓝 y] fun y => L.vt M a y θ :=
      eventually_of_mem (hO0.mem_nhds hy) fun z hz => hv a z hz θ
    exact h.deriv_eq
  have hdv0 : ∀ y : ℂ, ∀ θ : ℝ, deriv (fun y => L.vt M 0 y θ) y = 0 := fun y θ => by
    simp only [L.vt_zero, deriv_const]
  have hdw0 : ∀ y ∈ S.D 0, ∀ θ : ℝ, deriv (fun y => S.w 0 y θ) y = 0 := fun y hy θ => by
    have h : (fun y => S.w 0 y θ) =ᶠ[𝓝 y] fun _ => 0 :=
      eventually_of_mem (hO0.mem_nhds hy) fun z hz => hw0 z hz θ
    rw [h.deriv_eq, deriv_const]
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    set U := S.Dom (j + 1) with hU
    have hUo : IsOpen U := S.isOpen_Dom (j + 1)
    have hUc : Convex ℝ U := S.convex_Dom (j + 1)
    have hU0 : U ⊆ S.D 0 := hU0' (j + 1)
    have hUΩ : U ⊆ L.Ω := hU0.trans hD
    have hr₁ : Reg U (S.w (j + 1)) := S.reg_w (j + 1)
    have hr₂ : Reg U (L.Wt p M E j) := L.reg_Wt p hUΩ M E j
    -- the terms of the right sides agree
    have hterm : ∀ y ∈ U, ∀ θ : ℝ, ∀ kl ∈ antidiagonal j,
        (S.w (kl.1 + 1) y θ * deriv (fun y => S.v kl.2 y θ) y
            = L.Wt p M E kl.1 y θ * deriv (fun y => L.vt M kl.2 y θ) y)
        ∧ (S.v kl.1 y θ * deriv (fun y => S.w (kl.2 + 1) y θ) y
            = L.vt M kl.1 y θ * deriv (fun y => L.Wt p M E kl.2 y θ) y)
        ∧ (S.w (kl.1 + 1) y θ * S.v kl.2 y θ = L.Wt p M E kl.1 y θ * L.vt M kl.2 y θ)
        ∧ (S.v kl.1 y θ * S.w (kl.2 + 1) y θ = L.vt M kl.1 y θ * L.Wt p M E kl.2 y θ) := by
      intro y hy θ kl hkl
      have hs := mem_antidiagonal.mp hkl
      have hy0 := hU0 hy
      have hyD : ∀ a ≤ j, y ∈ S.Dom (a + 1) := fun a ha => S.Dom_mono (by omega) hy
      refine ⟨?_, ?_, ?_, ?_⟩
      · rcases Nat.eq_zero_or_pos kl.2 with h2 | h2
        · rw [h2, hdv 0 y hy0 θ, hdv0, mul_zero, mul_zero]
        · rw [ih kl.1 (by omega) y (hyD kl.1 (by omega)) θ, hdv kl.2 y hy0 θ]
      · rcases Nat.eq_zero_or_pos kl.1 with h1 | h1
        · rw [h1, hv0 y hy0 θ, L.vt_zero, zero_mul, zero_mul]
        · have hd : deriv (fun y => S.w (kl.2 + 1) y θ) y
              = deriv (fun y => L.Wt p M E kl.2 y θ) y := by
            have hmem : S.Dom (kl.2 + 1) ∈ 𝓝 y :=
              (S.isOpen_Dom (kl.2 + 1)).mem_nhds (hyD kl.2 (by omega))
            have h : (fun y => S.w (kl.2 + 1) y θ) =ᶠ[𝓝 y] fun y => L.Wt p M E kl.2 y θ :=
              eventually_of_mem hmem fun z hz => ih kl.2 (by omega) z hz θ
            exact h.deriv_eq
          rw [hv kl.1 y hy0 θ, hd]
      · rcases Nat.eq_zero_or_pos kl.2 with h2 | h2
        · rw [h2, hv0 y hy0 θ, L.vt_zero, mul_zero, mul_zero]
        · rw [ih kl.1 (by omega) y (hyD kl.1 (by omega)) θ, hv kl.2 y hy0 θ]
      · rcases Nat.eq_zero_or_pos kl.1 with h1 | h1
        · rw [h1, hv0 y hy0 θ, L.vt_zero, zero_mul, zero_mul]
        · rw [hv kl.1 y hy0 θ, ih kl.2 (by omega) y (hyD kl.2 (by omega)) θ]
    -- reindexing `antidiagonal (j + 1)`
    have r1 : ∀ f : ℕ → ℕ → ℂ, (∀ l, f 0 l = 0) →
        ∑ kl ∈ antidiagonal (j + 1), f kl.1 kl.2 = ∑ kl ∈ antidiagonal j, f (kl.1 + 1) kl.2 := by
      intro f hf
      rw [Finset.Nat.sum_antidiagonal_succ, hf, zero_add]
    have r2 : ∀ f : ℕ → ℕ → ℂ, (∀ k, f k 0 = 0) →
        ∑ kl ∈ antidiagonal (j + 1), f kl.1 kl.2 = ∑ kl ∈ antidiagonal j, f kl.1 (kl.2 + 1) := by
      intro f hf
      rw [Finset.Nat.sum_antidiagonal_succ', hf, zero_add]
    -- the difference solves the homogeneous equation
    have heq : ∀ y ∈ U, ∀ θ : ℝ,
        y * (deriv (fun y => S.w (j + 1) y θ - L.Wt p M E j y θ) y
          - I * deriv (fun θ' => S.w (j + 1) y θ' - L.Wt p M E j y θ') θ)
          - 2 * (S.w (j + 1) y θ - L.Wt p M E j y θ) = 0 := by
      intro y hy θ
      have hy0 := hU0 hy
      have hw := S.eq_11_9 (j + 1) hy θ
      simp only [Sol.L] at hw
      have ht := L.Wt_eq p hM hE j (hUΩ hy) θ
      rw [deriv_fun_sub (hr₁.diff_x y hy θ) (hr₂.diff_x y hy θ),
        deriv_fun_sub (hr₁.diff_θ y hy θ) (hr₂.diff_θ y hy θ)]
      have e1 : ∑ kl ∈ antidiagonal (j + 1), (S.w kl.1 y θ * deriv (fun y => S.v kl.2 y θ) y
            + S.v kl.1 y θ * deriv (fun y => S.w kl.2 y θ) y)
          = ∑ kl ∈ antidiagonal j, (L.Wt p M E kl.1 y θ * deriv (fun y => L.vt M kl.2 y θ) y
            + L.vt M kl.1 y θ * deriv (fun y => L.Wt p M E kl.2 y θ) y) := by
        rw [Finset.sum_add_distrib,
          r1 (fun k l => S.w k y θ * deriv (fun y => S.v l y θ) y)
            (fun l => by simp only [hw0 y hy0 θ, zero_mul]),
          r2 (fun k l => S.v k y θ * deriv (fun y => S.w l y θ) y)
            (fun k => by simp only [hdw0 y hy0 θ, mul_zero]),
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun kl hkl => by
          rw [(hterm y hy θ kl hkl).1, (hterm y hy θ kl hkl).2.1]
      have e2 : ∑ kl ∈ antidiagonal (j + 1), (S.w kl.1 y θ * S.v kl.2 y θ
            + S.v kl.1 y θ * S.w kl.2 y θ)
          = ∑ kl ∈ antidiagonal j, (L.Wt p M E kl.1 y θ * L.vt M kl.2 y θ
            + L.vt M kl.1 y θ * L.Wt p M E kl.2 y θ) := by
        rw [Finset.sum_add_distrib,
          r1 (fun k l => S.w k y θ * S.v l y θ) (fun l => by simp only [hw0 y hy0 θ, zero_mul]),
          r2 (fun k l => S.v k y θ * S.w l y θ) (fun k => by simp only [hw0 y hy0 θ, mul_zero]),
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun kl hkl => by
          rw [(hterm y hy θ kl hkl).2.2.1, (hterm y hy θ kl hkl).2.2.2]
      have e3 : (if j + 1 = 1 then pf θ else 0) = if j = 0 then p.evalC θ else 0 := by
        by_cases hj : j = 0
        · simp [hj, hpf θ]
        · have hj' : j + 1 ≠ 1 := by omega
          simp only [hj, hj', ↓reduceIte]
      rw [e1, e2, e3] at hw
      linear_combination hw - ht
    -- the bound
    obtain ⟨C₁, hC₁⟩ := S.bound_w (j + 1)
    obtain ⟨C₂, hC₂⟩ := L.bound_Wt p hδ hδS hD hM hp0 hdec E j
    have hb : ∀ y ∈ U, y ≠ 0 → ∀ θ : ℝ,
        ‖S.w (j + 1) y θ - L.Wt p M E j y θ‖ ≤ (C₁ + C₂) / ‖y‖ := by
      intro y hy _ θ
      rw [add_div]
      exact (norm_sub_le _ _).trans (add_le_add (hC₁ y hy θ) (hC₂ y (hU0 hy) θ))
    -- the common rays
    obtain ⟨x₀, α, hα, hrays⟩ := S.rays ((range (j + 2)).image fun l : ℕ => (l : ℝ))
    have hray : ∀ s : ℝ, 0 ≤ s → (x₀ : ℂ) + s ∈ U ∧ (x₀ : ℂ) + s * cexp (α * I) ∈ U := by
      intro s hs
      exact ⟨fun l hl => (hrays l (mem_image_of_mem _ hl) s hs).1,
        fun l hl => (hrays l (mem_image_of_mem _ hl) s hs).2⟩
    have hzero := lemma_11_3_reg hUo hUc.isPreconnected (fun s hs => (hray s hs).1) hα
      (fun s hs => (hray s hs).2) (hr₁.sub hr₂) hb heq
    intro x hx θ
    exact sub_eq_zero.mp (hzero x hx θ)

end LapT

/-! ## The decay hypothesis for `𝓛^±` on the sectors `S^u`, `S^s` -/

theorem KB.lapAdm_upper {f : ℂ → ℂ} (hf : KB f) {ε : ℝ} (hε : 0 < ε) :
    LapAdm f (ε / 2) (π - ε / 2) := by
  rcases hf with hf | ⟨g, n, hg, hn, rfl⟩
  · exact hf.lapAdm two_pos (by positivity) (mem_Icc_upper_sector hε)
  · exact hg.lapAdm_div_sub two_pos hn (by positivity) (mem_Icc_upper_sector hε)

theorem KB.lapAdm_lower {f : ℂ → ℂ} (hf : KB f) {ε : ℝ} (hε : 0 < ε) :
    LapAdm f (ε / 2 - π) (-(ε / 2)) := by
  rcases hf with hf | ⟨g, n, hg, hn, rfl⟩
  · exact hf.lapAdm two_pos (by positivity) (mem_Icc_lower_sector hε)
  · exact hg.lapAdm_div_sub two_pos hn (by positivity) (mem_Icc_lower_sector hε)

/-- **`|𝓛⁺ f(x)| ≤ C |x|^{-m-1}`** on a closed subsector, for `|x| ≥ δ`, if `f ∈ KB` is
`O(s^m)` at zero. -/
theorem KB.Lplus_le {f : ℂ → ℂ} (hf : KB f) {m : ℕ} (hm : BigOs f m) {ε δ : ℝ} (hε : 0 < ε)
    (hε' : ε < π) (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ x : ℂ, |arg (I * x)| ≤ π - ε → δ ≤ ‖x‖ → ‖Lplus f x‖ ≤ C * ‖x‖⁻¹ ^ (m + 1) := by
  obtain ⟨C, K, hC⟩ := (hf.lapAdm_upper hε).bound
  obtain ⟨ρ, hρ, C₀, hC₀⟩ := hm
  have hb := bound_mul_pow_of_bound hρ hC₀ fun s hs => (hC s hs).1
  obtain ⟨D, hD⟩ := Lplus_decay hε hε' hb
  set c := Real.sin (ε / 2) * δ
  have hc : 0 < c := mul_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)) hδ
  set B := |C| * ∫ u in Ioi (0 : ℝ), (1 + u) ^ K * Real.exp (-(c * u))
  have hB : 0 ≤ B := mul_nonneg (abs_nonneg C)
    (MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun u hu => by
      have : (0 : ℝ) ≤ u := le_of_lt hu
      positivity)
  refine ⟨|D| + B, fun x harg hx => ?_⟩
  have hx0 : 0 < ‖x‖ := lt_of_lt_of_le hδ hx
  have hpow : 0 ≤ ‖x‖⁻¹ ^ (m + 1) := by positivity
  rcases le_or_gt 1 ‖x‖ with h1 | h1
  · have h := hD x (norm_pos_iff.mp hx0) harg h1
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hpow)
    linarith [le_abs_self D]
  · have hθ := thetaPlus_mem_Icc harg
    have hbd : ‖Lplus f x‖ ≤ B := by
      refine norm_rayL_le_const hc (fun r hr => ?_) ?_
      · have h := (hC _ (ray_mem_sector hr hθ)).1
        rwa [norm_ray hr] at h
      · have h := sin_mul_norm_le_re_thetaPlus hε harg
        have hs : 0 ≤ Real.sin (ε / 2) :=
          (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)).le
        calc c = Real.sin (ε / 2) * δ := rfl
          _ ≤ Real.sin (ε / 2) * ‖x‖ := mul_le_mul_of_nonneg_left hx hs
          _ ≤ _ := h
    have h1' : 1 ≤ ‖x‖⁻¹ ^ (m + 1) := one_le_pow₀ ((one_le_inv₀ hx0).mpr h1.le)
    calc ‖Lplus f x‖ ≤ B := hbd
      _ ≤ B * ‖x‖⁻¹ ^ (m + 1) := le_mul_of_one_le_right hB h1'
      _ ≤ (|D| + B) * ‖x‖⁻¹ ^ (m + 1) :=
          mul_le_mul_of_nonneg_right (by linarith [abs_nonneg D]) hpow

/-- **`|𝓛⁻ f(x)| ≤ C |x|^{-m-1}`** on a closed subsector, for `|x| ≥ δ`. -/
theorem KB.Lminus_le {f : ℂ → ℂ} (hf : KB f) {m : ℕ} (hm : BigOs f m) {ε δ : ℝ} (hε : 0 < ε)
    (hε' : ε < π) (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ x : ℂ, |arg (-I * x)| ≤ π - ε → δ ≤ ‖x‖ →
      ‖Lminus f x‖ ≤ C * ‖x‖⁻¹ ^ (m + 1) := by
  obtain ⟨C, K, hC⟩ := (hf.lapAdm_lower hε).bound
  obtain ⟨ρ, hρ, C₀, hC₀⟩ := hm
  have hb := bound_mul_pow_of_bound hρ hC₀ fun s hs => (hC s hs).1
  obtain ⟨D, hD⟩ := Lminus_decay hε hε' hb
  set c := Real.sin (ε / 2) * δ
  have hc : 0 < c := mul_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)) hδ
  set B := |C| * ∫ u in Ioi (0 : ℝ), (1 + u) ^ K * Real.exp (-(c * u))
  have hB : 0 ≤ B := mul_nonneg (abs_nonneg C)
    (MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun u hu => by
      have : (0 : ℝ) ≤ u := le_of_lt hu
      positivity)
  refine ⟨|D| + B, fun x harg hx => ?_⟩
  have hx0 : 0 < ‖x‖ := lt_of_lt_of_le hδ hx
  have hpow : 0 ≤ ‖x‖⁻¹ ^ (m + 1) := by positivity
  rcases le_or_gt 1 ‖x‖ with h1 | h1
  · have h := hD x (norm_pos_iff.mp hx0) harg h1
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hpow)
    linarith [le_abs_self D]
  · have hθ := thetaMinus_mem_Icc harg
    have hbd : ‖Lminus f x‖ ≤ B := by
      refine norm_rayL_le_const hc (fun r hr => ?_) ?_
      · have h := (hC _ (ray_mem_sector hr hθ)).1
        rwa [norm_ray hr] at h
      · have h := sin_mul_norm_le_re_thetaMinus hε harg
        have hs : 0 ≤ Real.sin (ε / 2) :=
          (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)).le
        calc c = Real.sin (ε / 2) * δ := rfl
          _ ≤ Real.sin (ε / 2) * ‖x‖ := mul_le_mul_of_nonneg_left hx hs
          _ ≤ _ := h
    have h1' : 1 ≤ ‖x‖⁻¹ ^ (m + 1) := one_le_pow₀ ((one_le_inv₀ hx0).mpr h1.le)
    calc ‖Lminus f x‖ ≤ B := hbd
      _ ≤ B * ‖x‖⁻¹ ^ (m + 1) := le_mul_of_one_le_right hB h1'
      _ ≤ (|D| + B) * ‖x‖⁻¹ ^ (m + 1) :=
          mul_le_mul_of_nonneg_right (by linarith [abs_nonneg D]) hpow

namespace H1

variable {g : ℂ → ℂ} (H : H1 g)

/-- **The decay hypothesis for `𝓛⁺` on `S^u`.** -/
theorem decayK_U : lapPlus.DecayK H.domU := fun _ _ hf hm => by
  obtain ⟨C, hC⟩ := hf.Lplus_le hm (ε := H.β₂) (δ := H.κ / 2)
    (by linarith [H.hβ₂.1, Real.pi_pos]) (by linarith [H.hβ₂.2, Real.pi_pos]) (by linarith [H.hκ])
  exact ⟨C, fun x hx => hC x (H.abs_arg_I_mul_le hx) (H.half_κ_lt_norm hx).le⟩

/-- **The decay hypothesis for `𝓛⁻` on `S^s`.** -/
theorem decayK_S : lapMinus.DecayK H.domS := fun _ _ hf hm => by
  obtain ⟨C, hC⟩ := hf.Lminus_le hm (ε := H.β₂) (δ := H.κ / 2)
    (by linarith [H.hβ₂.1, Real.pi_pos]) (by linarith [H.hβ₂.2, Real.pi_pos]) (by linarith [H.hκ])
  exact ⟨C, fun x hx => hC x (H.abs_arg_neg_I_mul_le hx) (H.half_κ_lt_norm_S hx).le⟩

end H1

/-! ## `W^+ = w^u` on `S^u` and `W^- = w^s` on `S^s` -/

section Family

variable {M p : TrigPoly} (H : ∀ t : ℝ, H1 (fun θ => M.evalC θ + t * p.evalC θ))

/-- **`W^+_j = w^u_{j+1}`** on `Dom (j + 1)` (Step 4 of Section 11.4). -/
theorem eq_W_U (hM0 : M.MeanZero) (hM : M.Gap) (hp0 : p.MeanZero) {E : ℕ → Finset ℤ}
    (hE : ∀ j, (PowerSeries.coeff j (lapPlus.Gser M p)).coeff.support ⊆ E j) (j : ℕ) :
    ∀ x ∈ (solU H).Dom (j + 1), ∀ θ : ℝ, (solU H).w (j + 1) x θ = lapPlus.Wt p M E j x θ :=
  lapPlus.w_eq_Wt p hM0 hM hp0 (solU H) (fun _ => rfl) (fun _ => rfl) (H 0).domU_subset_Dplus
    (H 0).decayK_U (δ := (H 0).κ / 2) (by linarith [(H 0).hκ])
    (fun _ hx => ((H 0).half_κ_lt_norm hx).le) hE j

/-- **`W^-_j = w^s_{j+1}`** on `Dom (j + 1)`. -/
theorem eq_W_S (hM0 : M.MeanZero) (hM : M.Gap) (hp0 : p.MeanZero) {E : ℕ → Finset ℤ}
    (hE : ∀ j, (PowerSeries.coeff j (lapMinus.Gser M p)).coeff.support ⊆ E j) (j : ℕ) :
    ∀ x ∈ (solS H).Dom (j + 1), ∀ θ : ℝ, (solS H).w (j + 1) x θ = lapMinus.Wt p M E j x θ :=
  lapMinus.w_eq_Wt p hM0 hM hp0 (solS H) (fun _ => rfl) (fun _ => rfl) (H 0).domS_subset_Dminus
    (H 0).decayK_S (δ := (H 0).κ / 2) (by linarith [(H 0).hκ])
    (fun _ hx => ((H 0).half_κ_lt_norm_S hx).le) hE j

end Family

end Separatrix.Laplace
