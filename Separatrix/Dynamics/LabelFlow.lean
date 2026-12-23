module

public import Separatrix.Dynamics.LabelODE

/-!
# The label trajectory on the half-line `t ≤ 0` (proof of Lemma 5.2, item 4)

The paper: "The solution of the equation `U' = 1 + E^u(U, θ + t/h)`
with `U(0) = u` stays in `D^loc` for `t ≤ 0`. Indeed, there `|E^u| ≤ C_E R₀ h < 1/10`, so
`Re U(t) ≤ Re u - 0.9|t|`."

* `projRe`, `projRe_lip`: the projection onto a closed half-plane `Re x ≤ c`; it is `2`-Lipschitz.
* `exists_backward_label`: **the backward label trajectory**: if the field `F(t, x)` is
  continuous in `t`, `K`-Lipschitz in `x` and bounded by `1/10` on the half-plane `Re x ≤ c`, then
  `U' = 1 + F(t, U)`, `U(0) = u` (`Re u ≤ c`) has a solution on `(-∞, 0]` with
  `Re U(t) ≤ Re u + 0.9 t`. The field is cut off by the projection, the Picard–Lindelöf theorem of
  Mathlib gives solutions on `[-(n+1), 1]`, they agree by the uniqueness theorem and are glued; the
  bound of the real part shows that the cut-off is not active.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric
open scoped NNReal

/-- The projection onto the closed half-plane `Re x ≤ c`. -/
def projRe (c : ℝ) (x : ℂ) : ℂ := ⟨min x.re c, x.im⟩

theorem projRe_re_le (c : ℝ) (x : ℂ) : (projRe c x).re ≤ c := min_le_right _ _

theorem projRe_of_re_le {c : ℝ} {x : ℂ} (hx : x.re ≤ c) : projRe c x = x :=
  Complex.ext (by simp [projRe, min_eq_left hx]) (by simp [projRe])

/-- The projection onto a half-plane is `2`-Lipschitz. -/
theorem projRe_lip (c : ℝ) (x y : ℂ) : ‖projRe c x - projRe c y‖ ≤ 2 * ‖x - y‖ := by
  have h1 : |min x.re c - min y.re c| ≤ |x.re - y.re| := by
    refine (abs_min_sub_min_le_max x.re c y.re c).trans ?_
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
  have hre : |(x - y).re| ≤ ‖x - y‖ := Complex.abs_re_le_norm _
  have him : |(x - y).im| ≤ ‖x - y‖ := Complex.abs_im_le_norm _
  have e1 : (projRe c x - projRe c y).re = min x.re c - min y.re c := by simp [projRe]
  have e2 : (projRe c x - projRe c y).im = x.im - y.im := by simp [projRe]
  calc ‖projRe c x - projRe c y‖
      ≤ |(projRe c x - projRe c y).re| + |(projRe c x - projRe c y).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ ≤ |(x - y).re| + |(x - y).im| := by
        rw [e1, e2, Complex.sub_re, Complex.sub_im]
        linarith
    _ ≤ 2 * ‖x - y‖ := by linarith

/-- **The backward label trajectory** (proof of Lemma 5.2, item 4): if `F(t, x)` is continuous in
`t`, `K`-Lipschitz in `x` and bounded by `1/10` on the half-plane `Re x ≤ c`, then the problem
`U' = 1 + F(t, U)`, `U(0) = u`, `Re u ≤ c`, has a solution on `(-∞, 0]` (continuous on `(-∞, 0]`,
differentiable for `t < 0`) with `Re U(t) ≤ Re u + 0.9 t`. -/
theorem exists_backward_label {F : ℝ → ℂ → ℂ} {c : ℝ} {K : ℝ≥0}
    (hFc : ∀ x : ℂ, x.re ≤ c → Continuous fun t => F t x)
    (hFl : ∀ t, LipschitzOnWith K (F t) {x | x.re ≤ c})
    (hFb : ∀ t (x : ℂ), x.re ≤ c → ‖F t x‖ ≤ 1 / 10) {u : ℂ} (hu : u.re ≤ c) :
    ∃ U : ℝ → ℂ, U 0 = u ∧ ContinuousOn U (Iic 0) ∧
      (∀ t < 0, HasDerivAt U (1 + F t (U t)) t) ∧ ∀ t ≤ 0, (U t).re ≤ u.re + 9 / 10 * t := by
  set G : ℝ → ℂ → ℂ := fun t x => 1 + F t (projRe c x) with hG
  have hGb : ∀ t x, ‖G t x‖ ≤ 11 / 10 := by
    intro t x
    have h1 := hFb t (projRe c x) (projRe_re_le c x)
    calc ‖G t x‖ ≤ ‖(1 : ℂ)‖ + ‖F t (projRe c x)‖ := norm_add_le _ _
      _ ≤ 11 / 10 := by rw [norm_one]; linarith
  have hGre : ∀ t x, 9 / 10 ≤ (G t x).re := by
    intro t x
    have h1 := hFb t (projRe c x) (projRe_re_le c x)
    have h2 := Complex.abs_re_le_norm (F t (projRe c x))
    have h3 := neg_abs_le (F t (projRe c x)).re
    simp only [hG, Complex.add_re, Complex.one_re]
    linarith
  have hGlip : ∀ t, LipschitzWith (2 * K) (G t) := by
    intro t
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h1 := (hFl t).dist_le_mul _ (projRe_re_le c x) _ (projRe_re_le c y)
    have h2 := projRe_lip c x y
    simp only [hG, dist_eq_norm, add_sub_add_left_eq_sub] at h1 ⊢
    calc ‖F t (projRe c x) - F t (projRe c y)‖ ≤ K * ‖projRe c x - projRe c y‖ := h1
      _ ≤ K * (2 * ‖x - y‖) := by gcongr
      _ = ((2 * K : ℝ≥0) : ℝ) * ‖x - y‖ := by push_cast; ring
  have hGc : ∀ x, Continuous fun t => G t x := fun x =>
    continuous_const.add (hFc _ (projRe_re_le c x))
  -- the local solutions on `[-(n+1), 1]`
  have hloc : ∀ n : ℕ, ∃ α : ℝ → ℂ, α 0 = u ∧ ∀ t ∈ Icc (-((n : ℝ) + 1)) 1,
      HasDerivWithinAt α (G t (α t)) (Icc (-((n : ℝ) + 1)) 1) t := by
    intro n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have ht₀ : (0 : ℝ) ∈ Icc (-((n : ℝ) + 1)) 1 := ⟨by linarith, by norm_num⟩
    set L : ℝ≥0 := ⟨11 / 10, by norm_num⟩ with hL
    set a : ℝ≥0 := ⟨11 / 10 * ((n : ℝ) + 2), by positivity⟩ with ha
    have hPL : IsPicardLindelof G (⟨0, ht₀⟩ : Icc (-((n : ℝ) + 1)) 1) u a 0 L (2 * K) := by
      refine ⟨fun t _ => (hGlip t).lipschitzOnWith, fun x _ => (hGc x).continuousOn,
        fun t _ x _ => hGb t x, ?_⟩
      have hLv : (L : ℝ) = 11 / 10 := rfl
      have hav : (a : ℝ) = 11 / 10 * ((n : ℝ) + 2) := rfl
      have h0 : ((⟨0, ht₀⟩ : Icc (-((n : ℝ) + 1)) 1) : ℝ) = 0 := rfl
      rw [hLv, hav, NNReal.coe_zero, sub_zero, h0, max_eq_right (by linarith)]
      linarith
    obtain ⟨α, hα0, hαd⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨α, hα0, hαd⟩
  choose α hα0 hαd using hloc
  -- the local solutions agree
  have hdα : ∀ m : ℕ, ∀ t, -((m : ℝ) + 1) < t → t < 1 → HasDerivAt (α m) (G t (α m t)) t :=
    fun m t h1 h2 => (hαd m t ⟨h1.le, h2.le⟩).hasDerivAt (Icc_mem_nhds h1 h2)
  have huniq : ∀ k n : ℕ, k ≤ n → EqOn (α k) (α n) (Icc (-((k : ℝ) + 1)) 0) := by
    intro k n hkn
    have hd : ∀ m : ℕ, k ≤ m → ∀ t ∈ Ioc (-((k : ℝ) + 1)) 0,
        HasDerivWithinAt (α m) (G t (α m t)) (Iic t) t := by
      intro m hkm t ht
      have hkm' : (k : ℝ) ≤ m := Nat.cast_le.mpr hkm
      exact (hdα m t (by linarith [ht.1]) (by linarith [ht.2])).hasDerivWithinAt
    have hc : ∀ m : ℕ, k ≤ m → ContinuousOn (α m) (Icc (-((k : ℝ) + 1)) 0) := by
      intro m hkm t ht
      have hkm' : (k : ℝ) ≤ m := Nat.cast_le.mpr hkm
      exact ((hαd m t ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousWithinAt).mono
        (Icc_subset_Icc (by linarith) (by norm_num))
    refine ODE_solution_unique_of_mem_Icc_left (v := G) (s := fun _ => univ) (K := 2 * K)
      (fun t _ => (hGlip t).lipschitzOnWith) (hc k le_rfl) (hd k le_rfl) (fun _ _ => mem_univ _)
      (hc n hkn) (hd n hkn) (fun _ _ => mem_univ _) ?_
    rw [hα0, hα0]
  -- the glued solution
  set U : ℝ → ℂ := fun t => α ⌈-t⌉₊ t with hU
  have hUeq : ∀ n : ℕ, ∀ t ∈ Icc (-((n : ℝ) + 1)) 0, U t = α n t := by
    intro n t ht
    have hk1 : -t ≤ (⌈-t⌉₊ : ℝ) := Nat.le_ceil (-t)
    have htk : t ∈ Icc (-((⌈-t⌉₊ : ℝ) + 1)) 0 := ⟨by linarith, ht.2⟩
    change α ⌈-t⌉₊ t = α n t
    rcases le_total ⌈-t⌉₊ n with hkn | hnk
    · exact huniq _ n hkn htk
    · exact (huniq n _ hnk ht).symm
  have hU0 : U 0 = u := by
    rw [hUeq 0 0 ⟨by norm_num, le_rfl⟩, hα0]
  have hderiv : ∀ t < 0, HasDerivAt U (G t (U t)) t := by
    intro t ht
    have hn1 : -t ≤ (⌈-t⌉₊ : ℝ) := Nat.le_ceil (-t)
    have hnn : (((⌈-t⌉₊ + 1 : ℕ)) : ℝ) = (⌈-t⌉₊ : ℝ) + 1 := by push_cast; ring
    have hmem : Icc (-(((⌈-t⌉₊ + 1 : ℕ) : ℝ) + 1)) 0 ∈ 𝓝 t :=
      Icc_mem_nhds (by rw [hnn]; linarith) ht
    have hev : U =ᶠ[𝓝 t] α (⌈-t⌉₊ + 1) :=
      Filter.eventually_of_mem hmem fun s hs => hUeq _ s hs
    have hd := hdα (⌈-t⌉₊ + 1) t (by rw [hnn]; linarith) (by linarith)
    rw [hUeq (⌈-t⌉₊ + 1) t ⟨by rw [hnn]; linarith, ht.le⟩]
    exact hd.congr_of_eventuallyEq hev
  have hcont : ContinuousOn U (Iic 0) := by
    intro t ht
    have ht0 : t ≤ 0 := ht
    have hn1 : -t ≤ (⌈-t⌉₊ : ℝ) := Nat.le_ceil (-t)
    have hnn : (((⌈-t⌉₊ + 1 : ℕ)) : ℝ) = (⌈-t⌉₊ : ℝ) + 1 := by push_cast; ring
    have hcα : ContinuousAt (α (⌈-t⌉₊ + 1)) t :=
      (hdα (⌈-t⌉₊ + 1) t (by rw [hnn]; linarith) (by linarith)).continuousAt
    have hev : U =ᶠ[𝓝[Iic 0] t] α (⌈-t⌉₊ + 1) := by
      have hI : Ici (-(((⌈-t⌉₊ + 1 : ℕ) : ℝ) + 1)) ∈ 𝓝 t := Ici_mem_nhds (by rw [hnn]; linarith)
      filter_upwards [mem_nhdsWithin_of_mem_nhds hI, self_mem_nhdsWithin] with s hs1 hs2
      exact hUeq _ s ⟨hs1, hs2⟩
    exact hcα.continuousWithinAt.congr_of_eventuallyEq hev
      (hUeq _ t ⟨by rw [hnn]; linarith, ht0⟩)
  -- the real part decreases at least like `0.9 |t|` backward in time
  have hre : ∀ t ≤ 0, (U t).re ≤ u.re + 9 / 10 * t := by
    have hφd : ∀ t < 0, HasDerivAt (fun s => (U s).re - 9 / 10 * s)
        ((G t (U t)).re - 9 / 10) t := by
      intro t ht
      have h1 : HasDerivAt (fun s => (U s).re) (G t (U t)).re t := by
        have := (Complex.reCLM.hasFDerivAt (x := U t)).comp_hasDerivAt t (hderiv t ht)
        simpa using! this
      have h2 : HasDerivAt (fun s : ℝ => 9 / 10 * s) (9 / 10) t := by
        simpa using (hasDerivAt_id t).const_mul (9 / 10 : ℝ)
      exact h1.sub h2
    have hφc : ContinuousOn (fun s => (U s).re - 9 / 10 * s) (Iic 0) :=
      (Complex.continuous_re.comp_continuousOn hcont).sub (continuousOn_const.mul continuousOn_id)
    have hmono : MonotoneOn (fun s => (U s).re - 9 / 10 * s) (Iic 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Iic 0) hφc ?_ ?_
      · rw [interior_Iic]
        intro t ht
        exact (hφd t ht).differentiableAt.differentiableWithinAt
      · rw [interior_Iic]
        intro t ht
        rw [(hφd t ht).deriv]
        linarith [hGre t (U t)]
    intro t ht
    have h := hmono ht (Set.mem_Iic.mpr le_rfl) ht
    simp only [hU0, mul_zero, sub_zero] at h
    linarith
  refine ⟨U, hU0, hcont, fun t ht => ?_, hre⟩
  have hc' : (U t).re ≤ c := by linarith [hre t ht.le]
  have h := hderiv t ht
  have e : G t (U t) = 1 + F t (U t) := by simp only [hG, projRe_of_re_le hc']
  rwa [e] at h

end Separatrix.Dynamics
