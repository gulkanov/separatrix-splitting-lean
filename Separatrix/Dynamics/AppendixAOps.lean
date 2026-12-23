module

public import Separatrix.Dynamics.AppendixAEnd
public import Separatrix.Dynamics.AppendixANorm
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Appendix A.7: the operators `B` and `N` mode by mode

Building blocks for the space `X` of Section A.7 and the operators on it, in the form
of the Fourier modes.

* `mWeight_bounded_D`: for fixed `κh > 0` the weight is bounded on `D`:
  `m ≤ M₁ max(1, (√2/(κh))³)` (by (m1) and `r ≥ κh/√2` on `D^out`).
* `N_mode_differentiableOn`: **the modes `Σ_l w_l w'_{k-l}/(2ψ₀²)` of `N(w, w')` are holomorphic on
  `D`** if the modes of `w, w'` are holomorphic and dominated by `m s`, `m s'`.
* `Gray_sub`: `G[f - g] = G[f] - G[g]` when both integrands are integrable along the ray.
* `B_mode_weight`: **for every `k` the mode `B[f]_k = f_k - (ik/h) G[f]_k` is holomorphic on `D`
  and `|B[f]_k| ≤ (1 + C_P) m S`** when `f_k` is holomorphic on `D` and `|f_k| ≤ S m` there.
* `lemma_A_4_item1_norm`: **Lemma A.4, item 1, for the norms**: if the modes of `f` are holomorphic
  and dominated by `m s_k`, then the modes of `B[f]` are holomorphic and dominated by
  `(1 + C_P) m s_k`, and those of `h^{-1} ∂_θ G[f]` by `C_P m s_k`; with the weights `e^{σ|k|}`
  this is `‖B[f]‖ ≤ (1 + C_P)‖f‖` and `‖h^{-1} ∂_θ G[f]‖ ≤ C_P ‖f‖`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology

/-- For fixed `κh > 0` the weight is bounded on `D`: `m ≤ M₁ max(1, (√2/(κh))³)`. -/
theorem mWeight_bounded_D {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ κ h : ℝ, 0 < κ * h → ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h,
      mWeight u ≤ M₁ * max 1 ((Real.sqrt 2 / (κ * h)) ^ 3) := by
  obtain ⟨M₁, μ₁, -, hM, hw⟩ := weight_m1_m2 hϱ1 hϱ
  refine ⟨M₁, hM, ?_⟩
  intro κ h hκh u hu
  obtain ⟨h1, h1', -, -⟩ := hw κ h hκh.le
  have hmax : 1 ≤ max 1 ((Real.sqrt 2 / (κ * h)) ^ 3) := le_max_left _ _
  rcases hu with hloc | hout
  · have hre : u.re < -ϱ₁ := hloc
    have h2 := h1' u hre.le
    have h3 : Real.exp (2 * u.re) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc mWeight u ≤ M₁ * Real.exp (2 * u.re) := h2
      _ ≤ M₁ * 1 := mul_le_mul_of_nonneg_left h3 hM
      _ ≤ M₁ * max 1 ((Real.sqrt 2 / (κ * h)) ^ 3) := mul_le_mul_of_nonneg_left hmax hM
  · have h2 := h1 u (Or.inr hout)
    obtain ⟨hd1, hd2⟩ := norm_sub_pole_ge hout
    have hsq : 0 < Real.sqrt 2 := by positivity
    have hr : κ * h / Real.sqrt 2 ≤ rSing u := le_min hd1 hd2
    have hr0 : 0 < rSing u := lt_of_lt_of_le (by positivity) hr
    have h3 : (rSing u)⁻¹ ≤ Real.sqrt 2 / (κ * h) := by
      rw [inv_le_comm₀ hr0 (by positivity), inv_div]
      exact hr
    have h4 : (rSing u)⁻¹ ^ 3 ≤ (Real.sqrt 2 / (κ * h)) ^ 3 :=
      pow_le_pow_left₀ (inv_nonneg.mpr hr0.le) h3 3
    calc mWeight u ≤ M₁ * max 1 ((rSing u)⁻¹ ^ 3) := h2
      _ ≤ M₁ * max 1 ((Real.sqrt 2 / (κ * h)) ^ 3) :=
          mul_le_mul_of_nonneg_left (max_le_max le_rfl h4) hM

/-- **The modes of `N(w, w')` are holomorphic on `D`**: if the modes `w_l`, `w'_l` are holomorphic
on `D`, `|w_l| ≤ m s_l`, `|w'_l| ≤ m s'_l` there, and `Σ_l s_l s'_{k-l} < ∞`, then
`u ↦ Σ_l w_l(u) w'_{k-l}(u)/(2ψ₀(u)²)` is holomorphic on `D`. -/
theorem N_mode_differentiableOn {ϱ₁ ϱ₂ κ h : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂)
    (hκh : 0 < κ * h) {w w' : ℤ → ℂ → ℂ} {s s' : ℤ → ℝ} (hs0 : ∀ l, 0 ≤ s l)
    (hs0' : ∀ l, 0 ≤ s' l) {k : ℤ} (hsum : Summable fun l => s l * s' (k - l))
    (hw : ∀ l, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖w l u‖ ≤ mWeight u * s l)
    (hw' : ∀ l, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖w' l u‖ ≤ mWeight u * s' l)
    (hwd : ∀ l, DifferentiableOn ℂ (w l) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h))
    (hwd' : ∀ l, DifferentiableOn ℂ (w' l) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h)) :
    DifferentiableOn ℂ (fun u => (∑' l, w l u * w' (k - l) u) / (2 * psi0 u ^ 2))
      (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) := by
  obtain ⟨M₁, hM, hb⟩ := mWeight_bounded_D hϱ1 hϱ
  obtain ⟨Mb, hMb⟩ : ∃ x : ℝ, x = M₁ * max 1 ((Real.sqrt 2 / (κ * h)) ^ 3) := ⟨_, rfl⟩
  have hMb0 : 0 ≤ Mb := by rw [hMb]; positivity
  have hmb : ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, mWeight u ≤ Mb := fun u hu => hMb ▸ hb κ h hκh u hu
  have hsumd : DifferentiableOn ℂ (fun u => ∑' l, w l u * w' (k - l) u)
      (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) := by
    refine differentiableOn_tsum_of_summable_norm (u := fun l => Mb ^ 2 * (s l * s' (k - l)))
      (hsum.mul_left _) (fun l => (hwd l).mul (hwd' (k - l))) isOpen_D ?_
    intro l u hu
    have hm0 : 0 ≤ mWeight u := by unfold mWeight; positivity
    rw [norm_mul]
    calc ‖w l u‖ * ‖w' (k - l) u‖ ≤ (mWeight u * s l) * (mWeight u * s' (k - l)) :=
          mul_le_mul (hw l u hu) (hw' (k - l) u hu) (norm_nonneg _) (mul_nonneg hm0 (hs0 l))
      _ = mWeight u ^ 2 * (s l * s' (k - l)) := by ring
      _ ≤ Mb ^ 2 * (s l * s' (k - l)) := by
          have := hmb u hu
          gcongr
          exact mul_nonneg (hs0 l) (hs0' (k - l))
  have hψ : DifferentiableOn ℂ (fun u => 2 * psi0 u ^ 2) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) := by
    intro u hu
    have hc := cosh_ne_zero_of_D hϱ1.le hκh.le hu
    have h1 : DifferentiableAt ℂ psi0 u := by
      have e : psi0 = fun z => 2 / Complex.cosh z := funext fun z => by rw [psi0]
      rw [e]
      exact (differentiableAt_const _).div Complex.differentiable_cosh.differentiableAt hc
    exact ((h1.pow 2).const_mul 2).differentiableWithinAt
  refine hsumd.div hψ fun u hu => ?_
  have hc := cosh_ne_zero_of_D hϱ1.le hκh.le hu
  rw [psi0]
  have : (2 : ℂ) / Complex.cosh u ≠ 0 := div_ne_zero two_ne_zero hc
  exact mul_ne_zero two_ne_zero (pow_ne_zero 2 this)

/-- `G[f - g] = G[f] - G[g]` when both integrands are integrable along the ray. -/
theorem Gray_sub {d lam : ℂ} {f g : ℂ → ℂ} {u : ℂ}
    (hf : IntegrableOn (rayInt d lam f u) (Ioi 0)) (hg : IntegrableOn (rayInt d lam g u) (Ioi 0)) :
    Gray d lam (fun s => f s - g s) u = Gray d lam f u - Gray d lam g u := by
  unfold Gray
  rw [← mul_sub, ← integral_sub hf hg]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  unfold rayInt
  ring

/-- **The modes of `B[f]`** (Lemma A.4, item 1, with item 2): there is `C_P`, depending only on
`ϱ₁, ϱ₂`, such that for every `k`, if `f_k` is holomorphic on `D` and `|f_k| ≤ S m` there, then
`B[f]_k = f_k - (ik/h) G[f]_k` is holomorphic on `D` and `|B[f]_k| ≤ (1 + C_P) m S`. -/
theorem B_mode_weight {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ CP : ℝ, 0 ≤ CP ∧ ∀ κ h : ℝ, 0 < h → 1 ≤ κ → ∀ (k : ℤ) (f : ℂ → ℂ) (S : ℝ), 0 ≤ S →
      DifferentiableOn ℂ f (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) →
      (∀ s ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖f s‖ ≤ S * mWeight s) →
      DifferentiableOn ℂ (fun u => f u - I * k / h * Gray (rayDir k) (I * k * rayDir k / h) f u)
          (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) ∧
        ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h,
          ‖f u - I * k / h * Gray (rayDir k) (I * k * rayDir k / h) f u‖
            ≤ (1 + CP) * mWeight u * S := by
  obtain ⟨CP, hCP, hA4⟩ := lemma_A_4_item1_weight hϱ1 hϱ
  refine ⟨CP, hCP, ?_⟩
  intro κ h hh hκ k f S hS hf hfb
  by_cases hk : k = 0
  · subst hk
    have e : (fun u => f u - I * ((0 : ℤ) : ℂ) / h * Gray (rayDir 0) (I * ((0 : ℤ) : ℂ)
        * rayDir 0 / h) f u) = f := by
      funext u
      simp
    rw [e]
    refine ⟨hf, fun u hu => ?_⟩
    have hm0 : 0 ≤ mWeight u := by unfold mWeight; positivity
    have e' : f u - I * ((0 : ℤ) : ℂ) / h * Gray (rayDir 0) (I * ((0 : ℤ) : ℂ) * rayDir 0 / h) f u
        = f u := by simp
    rw [e']
    calc ‖f u‖ ≤ S * mWeight u := hfb u hu
      _ ≤ (1 + CP) * mWeight u * S := by nlinarith [mul_nonneg hCP (mul_nonneg hm0 hS)]
  · obtain ⟨hd, -⟩ := lemma_A_4_item2_weight hϱ1 hϱ hh hκ hk hS hf hfb
    refine ⟨hf.sub ((differentiableOn_const _).mul hd), fun u hu => ?_⟩
    have hG : ‖Gray (rayDir k) (I * k * rayDir k / h) f u‖
        ≤ CP * (h / |(k : ℝ)|) * mWeight u * S := by
      rw [Gray_rayDir]
      exact hA4 κ h hh hκ u hu k hk f S hS (fun t ht => hfb _ (lemma_A_2 hϱ hu k ht))
    have hF : ‖f u‖ ≤ mWeight u * S := by rw [mul_comm]; exact hfb u hu
    exact (lemma_A_4_item1_coeff hk hh hG hF).2


/-- **Lemma A.4, item 1, for the norms**: there is `C_P`, depending only on `ϱ₁, ϱ₂`, such that if
the modes `f_k` are holomorphic on `D` and `|f_k| ≤ m s_k` there, then the modes of `B[f]` are
holomorphic on `D` with `|B[f]_k| ≤ (1 + C_P) m s_k`, and the modes of `h^{-1} ∂_θ G[f]`
satisfy `|(ik/h) G[f]_k| ≤ C_P m s_k`; with the weights `e^{σ|k|}` this gives
`‖B[f]‖ ≤ (1 + C_P)‖f‖` and `‖h^{-1} ∂_θ G[f]‖ ≤ C_P ‖f‖`. -/
theorem lemma_A_4_item1_norm {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ CP : ℝ, 0 ≤ CP ∧ ∀ κ h : ℝ, 0 < h → 1 ≤ κ → ∀ (f : ℤ → ℂ → ℂ) (s : ℤ → ℝ),
      (∀ k, 0 ≤ s k) → (∀ k, DifferentiableOn ℂ (f k) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h)) →
      (∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖f k u‖ ≤ mWeight u * s k) →
      (∀ k, DifferentiableOn ℂ
          (fun u => f k u - I * k / h * Gray (rayDir k) (I * k * rayDir k / h) (f k) u)
          (Dloc ϱ₁ ∪ Dout ϱ₂ κ h)) ∧
      (∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h,
          ‖f k u - I * k / h * Gray (rayDir k) (I * k * rayDir k / h) (f k) u‖
            ≤ mWeight u * ((1 + CP) * s k)) ∧
      (∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h,
          ‖I * k / h * Gray (rayDir k) (I * k * rayDir k / h) (f k) u‖
            ≤ mWeight u * (CP * s k)) := by
  obtain ⟨CP, hCP, hB⟩ := B_mode_weight hϱ1 hϱ
  obtain ⟨CP', hCP', hA4⟩ := lemma_A_4_item1_weight hϱ1 hϱ
  refine ⟨max CP CP', le_max_of_le_left hCP, ?_⟩
  intro κ h hh hκ f s hs hfd hfb
  have hfb' : ∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖f k u‖ ≤ s k * mWeight u := fun k u hu => by
    rw [mul_comm]; exact hfb k u hu
  refine ⟨fun k => (hB κ h hh hκ k (f k) (s k) (hs k) (hfd k) (hfb' k)).1, fun k u hu => ?_,
    fun k u hu => ?_⟩
  · have h1 := (hB κ h hh hκ k (f k) (s k) (hs k) (hfd k) (hfb' k)).2 u hu
    have hm0 : 0 ≤ mWeight u := by unfold mWeight; positivity
    calc _ ≤ (1 + CP) * mWeight u * s k := h1
      _ ≤ (1 + max CP CP') * mWeight u * s k := by
          gcongr
          · exact hs k
          · exact le_max_left _ _
      _ = mWeight u * ((1 + max CP CP') * s k) := by ring
  · have hm0 : 0 ≤ mWeight u := by unfold mWeight; positivity
    by_cases hk : k = 0
    · subst hk
      simp only [Int.cast_zero, mul_zero, zero_div, zero_mul, norm_zero]
      have := hs 0
      positivity
    · have hG : ‖Gray (rayDir k) (I * k * rayDir k / h) (f k) u‖
          ≤ CP' * (h / |(k : ℝ)|) * mWeight u * s k := by
        rw [Gray_rayDir]
        exact hA4 κ h hh hκ u hu k hk (f k) (s k) (hs k)
          (fun t ht => hfb' k _ (lemma_A_2 hϱ hu k ht))
      have hF : ‖f k u‖ ≤ mWeight u * s k := hfb k u hu
      have h1 := (lemma_A_4_item1_coeff hk hh hG hF).1
      calc _ ≤ CP' * mWeight u * s k := h1
        _ ≤ max CP CP' * mWeight u * s k := by
            gcongr
            · exact hs k
            · exact le_max_right _ _
        _ = mWeight u * (max CP CP' * s k) := by ring

end Separatrix.Dynamics
