module

public import Separatrix.Dynamics.LocalGraph

/-!
# Lemma 5.3, item 1: the deviation of the perturbed solution from the background solution

The proof of the paper: for `W = |δq| + d |δv|`, `d(t) = δ(u₀) + |t|`,
the upper right Dini derivative satisfies `D⁺W ≤ (Λ/d)(W + 2C_V|ε|)`; integrating from `-t_*`
gives `W(t) + 2C_V|ε| ≤ C δ(u₀)^{-Λ} (W(-t_*) + 2C_V|ε|)` (formula (5.18)), and the condition
`|ε| ≤ c₃ δ(u₀)^Λ` keeps `|δq| ≤ 1` by continuity.

* `le_of_slope_le_weight`: **the comparison lemma with the singular weight `n/d(t)`**: if the right
  Dini derivative of `f` is at most `(n/d(t)) (f + c)`, `d(t) = d₀ - (t - a) > 0`, then
  `f(t) + c ≤ (f(a) + c) (d₀/d(t))^n` (the Gronwall argument of the paper; Mathlib's comparison
  theorem `image_le_of_liminf_slope_right_lt_deriv_boundary'` with the barrier
  `(f(a) + c + η) (d₀/d)^n e^{η(t-a)} - c`, `η → 0`).
* `frequently_slope_W_lt`: the right Dini derivative of `W = |g| + d |k|` is at most
  `|g'| - |k| + d |k'|` (here `d' = -1` is used, as in the paper).
* `deviation_bound`: **the abstract form of the argument**: if `δq`, `δv` satisfy
  `|δq'| ≤ |δv| + A₁ |δq|`, `|δv'| ≤ A₂ |δq| + A₃ |δv| + B` whenever `|δq| ≤ 1/2`, with
  `A₁ + d A₂ ≤ n/d`, `A₃ ≤ n/d`, `d B ≤ (n/d) c`, and if the resulting bound keeps `|δq| < 1/2`,
  then `W(t) + c ≤ (W(a) + c)(d₀/d(t))^n` on the whole interval (the continuity argument).
  The paper works with `|δq| ≤ 1`; the bound `1/2` gives the paper's constants in the addition
  formulas with our bounds of the complex sine and cosine.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology

/-- **Comparison with the weight `n/d(t)`**, `d(t) = d₀ - (t - a)`: if the right Dini derivative
of `f` is at most `(n/d(t)) (f(t) + c)` on `[a, b)`, `d > 0` on `[a, b]` and `f(a) + c ≥ 0`, then
`f(t) + c ≤ (f(a) + c) (d₀/d(t))^n` on `[a, b]`. -/
theorem le_of_slope_le_weight {f f' : ℝ → ℝ} {a b d₀ c : ℝ} {n : ℕ}
    (hf : ContinuousOn f (Icc a b))
    (hf' : ∀ x ∈ Ico a b, ∀ r, f' x < r → ∃ᶠ z in 𝓝[>] x, slope f x z < r)
    (hd : ∀ t ∈ Icc a b, 0 < d₀ - (t - a)) (hfa : 0 ≤ f a + c)
    (bound : ∀ x ∈ Ico a b, f' x ≤ n / (d₀ - (x - a)) * (f x + c)) :
    ∀ t ∈ Icc a b, f t + c ≤ (f a + c) * (d₀ / (d₀ - (t - a))) ^ n := by
  intro t ht
  have hab : a ≤ b := ht.1.trans ht.2
  have hd0 : 0 < d₀ := by simpa using hd a ⟨le_rfl, hab⟩
  -- the derivative of `(d₀/d)^n`
  have hpow : ∀ s ∈ Icc a b, HasDerivAt (fun s => (d₀ / (d₀ - (s - a))) ^ n)
      (n / (d₀ - (s - a)) * (d₀ / (d₀ - (s - a))) ^ n) s := by
    intro s hs
    have hD := hd s hs
    have h1 : HasDerivAt (fun s => d₀ / (d₀ - (s - a))) (d₀ / (d₀ - (s - a)) ^ 2) s := by
      have hl : HasDerivAt (fun s : ℝ => d₀ - (s - a)) (-1) s := by
        simpa using ((hasDerivAt_id s).sub_const a).const_sub d₀
      have h2 := (hasDerivAt_const s d₀).div hl hD.ne'
      convert h2 using 1
      ring
    have h3 := h1.pow n
    convert h3 using 1
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      generalize d₀ - (s - a) = D
      ring
  -- for every `η > 0` the barrier `B_η` dominates `f`
  have key : ∀ η > 0, f t ≤ (f a + c + η) * (d₀ / (d₀ - (t - a))) ^ n * Real.exp (η * (t - a))
      - c := by
    intro η hη
    have hBd : ∀ s ∈ Icc a b, HasDerivAt
        (fun s => (f a + c + η) * (d₀ / (d₀ - (s - a))) ^ n * Real.exp (η * (s - a)) - c)
        ((f a + c + η) * (d₀ / (d₀ - (s - a))) ^ n * Real.exp (η * (s - a))
          * (n / (d₀ - (s - a)) + η)) s := by
      intro s hs
      have h4 : HasDerivAt (fun s => Real.exp (η * (s - a))) (Real.exp (η * (s - a)) * η) s := by
        have := ((hasDerivAt_id s).sub_const a).const_mul η
        simpa using this.exp
      have h5 := (((hpow s hs).const_mul (f a + c + η)).mul h4).sub_const c
      convert h5 using 1
      ring
    refine image_le_of_liminf_slope_right_lt_deriv_boundary' hf hf' ?_ ?_
      (fun x hx => (hBd x (Ico_subset_Icc_self hx)).hasDerivWithinAt) ?_ ht
    · have hη' := hη.le
      norm_num [div_self hd0.ne']
      linarith
    · exact fun s hs => (hBd s hs).continuousAt.continuousWithinAt
    · intro x hx hfx
      have hD := hd x (Ico_subset_Icc_self hx)
      have hpos : 0 < (f a + c + η) * (d₀ / (d₀ - (x - a))) ^ n * Real.exp (η * (x - a)) := by
        have : 0 < f a + c + η := by linarith
        positivity
      have h1 := bound x hx
      rw [hfx] at h1
      have h2 : n / (d₀ - (x - a)) * ((f a + c + η) * (d₀ / (d₀ - (x - a))) ^ n
          * Real.exp (η * (x - a)) - c + c)
          < (f a + c + η) * (d₀ / (d₀ - (x - a))) ^ n * Real.exp (η * (x - a))
            * (n / (d₀ - (x - a)) + η) := by
        rw [sub_add_cancel]
        have : 0 ≤ (n : ℝ) / (d₀ - (x - a)) := by positivity
        nlinarith
      linarith
  -- `η → 0`
  have hlim : Tendsto (fun η => (f a + c + η) * (d₀ / (d₀ - (t - a))) ^ n
      * Real.exp (η * (t - a)) - c) (𝓝[>] 0)
      (𝓝 ((f a + c + 0) * (d₀ / (d₀ - (t - a))) ^ n * Real.exp (0 * (t - a)) - c)) := by
    have hc : Continuous fun η : ℝ => (f a + c + η) * (d₀ / (d₀ - (t - a))) ^ n
        * Real.exp (η * (t - a)) - c := by fun_prop
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h := ge_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin fun η hη => key η hη)
  simp only [add_zero, zero_mul, Real.exp_zero, mul_one] at h
  linarith

/-- **The right Dini derivative of `W = |g| + d |k|`**, `d(t) = d₀ - (t - a) ≥ 0`, is at most
`|g'| - |k| + d |k'|`. -/
theorem frequently_slope_W_lt {g k : ℝ → ℂ} {g' k' : ℂ} {x a d₀ r : ℝ}
    (hg : HasDerivWithinAt g g' (Ici x) x) (hk : HasDerivWithinAt k k' (Ici x) x)
    (hdx : 0 ≤ d₀ - (x - a)) (hr : ‖g'‖ - ‖k x‖ + (d₀ - (x - a)) * ‖k'‖ < r) :
    ∃ᶠ z in 𝓝[>] x, slope (fun t => ‖g t‖ + (d₀ - (t - a)) * ‖k t‖) x z < r := by
  set D := d₀ - (x - a) with hD
  set gap := r - (‖g'‖ - ‖k x‖ + D * ‖k'‖) with hgap
  have hgap0 : 0 < gap := by linarith
  set ε := gap / (3 + D) with hε
  have hε0 : 0 < ε := div_pos hgap0 (by linarith)
  have hεD : ε * (2 + D) < gap := by
    rw [hε, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  have h1 := hg.Ioi_of_Ici.limsup_slope_norm_le (show ‖g'‖ < ‖g'‖ + ε by linarith)
  have h2 := hk.Ioi_of_Ici.limsup_slope_norm_le (show ‖k'‖ < ‖k'‖ + ε by linarith)
  have h3 : ∀ᶠ z in 𝓝[>] x, ‖k x‖ - ε < ‖k z‖ := by
    have hc : ContinuousWithinAt (fun z => ‖k z‖) (Ioi x) x :=
      (hk.continuousWithinAt.mono Ioi_subset_Ici_self).norm
    exact hc.eventually (lt_mem_nhds (by linarith))
  refine (h1.and (h2.and (h3.and self_mem_nhdsWithin))).frequently.mono ?_
  rintro z ⟨hz1, hz2, hz3, hz4⟩
  have hzx : 0 < z - x := sub_pos.mpr hz4
  rw [Real.norm_of_nonneg hzx.le] at hz1 hz2
  rw [slope_def_field]
  have e : (‖g z‖ + (d₀ - (z - a)) * ‖k z‖ - (‖g x‖ + D * ‖k x‖)) / (z - x)
      = (z - x)⁻¹ * (‖g z‖ - ‖g x‖) - ‖k z‖ + D * ((z - x)⁻¹ * (‖k z‖ - ‖k x‖)) := by
    rw [hD]
    field_simp
    ring
  rw [e]
  have h4 : D * ((z - x)⁻¹ * (‖k z‖ - ‖k x‖)) ≤ D * (‖k'‖ + ε) :=
    mul_le_mul_of_nonneg_left hz2.le hdx
  nlinarith

/-- **The deviation bound in abstract form** (proof of Lemma 5.3, item 1): let `δq`, `δv` be
continuous on `[a, b]` with right derivatives `δq'`, `δv'` on `[a, b)` satisfying
`|δq'| ≤ |δv| + A₁ |δq|`, `|δv'| ≤ A₂ |δq| + A₃ |δv| + B` whenever `|δq| ≤ 1/2`, where for
`d(t) = d₀ - (t - a) > 0`: `A₁ + d A₂ ≤ n/d`, `A₃ ≤ n/d`, `d B ≤ (n/d) c`. If the resulting
bound keeps `|δq| < 1/2`, then for `W = |δq| + d |δv|`:
`W(t) + c ≤ (W(a) + c)(d₀/d(t))^n` on `[a, b]`. -/
theorem deviation_bound {δq δv δq' δv' : ℝ → ℂ} {A₁ A₂ A₃ Bf : ℝ → ℝ} {a b d₀ c : ℝ} {n : ℕ}
    (hd : ∀ t ∈ Icc a b, 0 < d₀ - (t - a)) (hc : 0 ≤ c)
    (hcq : ContinuousOn δq (Icc a b)) (hcv : ContinuousOn δv (Icc a b))
    (hdq : ∀ x ∈ Ico a b, HasDerivWithinAt δq (δq' x) (Ici x) x)
    (hdv : ∀ x ∈ Ico a b, HasDerivWithinAt δv (δv' x) (Ici x) x)
    (hineq : ∀ x ∈ Ico a b, ‖δq x‖ ≤ 1 / 2 →
      ‖δq' x‖ ≤ ‖δv x‖ + A₁ x * ‖δq x‖ ∧ ‖δv' x‖ ≤ A₂ x * ‖δq x‖ + A₃ x * ‖δv x‖ + Bf x)
    (hA : ∀ x ∈ Ico a b, 0 ≤ A₃ x ∧ A₁ x + (d₀ - (x - a)) * A₂ x ≤ n / (d₀ - (x - a)) ∧
      A₃ x ≤ n / (d₀ - (x - a)) ∧ (d₀ - (x - a)) * Bf x ≤ n / (d₀ - (x - a)) * c)
    (hsmall : ∀ t ∈ Icc a b,
      (‖δq a‖ + d₀ * ‖δv a‖ + c) * (d₀ / (d₀ - (t - a))) ^ n - c < 1 / 2) :
    ∀ t ∈ Icc a b, ‖δq t‖ + (d₀ - (t - a)) * ‖δv t‖ + c
      ≤ (‖δq a‖ + d₀ * ‖δv a‖ + c) * (d₀ / (d₀ - (t - a))) ^ n := by
  set W : ℝ → ℝ := fun t => ‖δq t‖ + (d₀ - (t - a)) * ‖δv t‖ with hW
  have hWa : W a = ‖δq a‖ + d₀ * ‖δv a‖ := by simp [hW]
  have hWc : ContinuousOn W (Icc a b) :=
    hcq.norm.add ((continuousOn_const.sub (continuousOn_id.sub continuousOn_const)).mul hcv.norm)
  -- the comparison on `[a, s]` as long as `|δq| ≤ 1/2` on `[a, s)`
  have hcomp : ∀ s ∈ Icc a b, (∀ x ∈ Ico a s, ‖δq x‖ ≤ 1 / 2) →
      ∀ t ∈ Icc a s, W t + c ≤ (W a + c) * (d₀ / (d₀ - (t - a))) ^ n := by
    intro s hs hgood
    have hsub : Icc a s ⊆ Icc a b := Icc_subset_Icc le_rfl hs.2
    have hsub' : Ico a s ⊆ Ico a b := Ico_subset_Ico le_rfl hs.2
    refine le_of_slope_le_weight (f' := fun x => ‖δq' x‖ - ‖δv x‖ + (d₀ - (x - a)) * ‖δv' x‖)
      (hWc.mono hsub) (fun x hx r hr => ?_) (fun t ht => hd t (hsub ht)) ?_ (fun x hx => ?_)
    · exact frequently_slope_W_lt (hdq x (hsub' hx)) (hdv x (hsub' hx))
        (hd x (hsub (Ico_subset_Icc_self hx))).le hr
    · have hd0 : 0 < d₀ := by simpa using hd a ⟨le_rfl, hs.1.trans hs.2⟩
      have : 0 ≤ W a := by
        rw [hWa]
        exact add_nonneg (norm_nonneg _) (mul_nonneg hd0.le (norm_nonneg _))
      linarith
    · obtain ⟨h1, h2⟩ := hineq x (hsub' hx) (hgood x hx)
      obtain ⟨hA3, hA12, hA3', hB⟩ := hA x (hsub' hx)
      have hD := hd x (hsub (Ico_subset_Icc_self hx))
      have hq := norm_nonneg (δq x)
      have hv := norm_nonneg (δv x)
      have e : W x = ‖δq x‖ + (d₀ - (x - a)) * ‖δv x‖ := rfl
      rw [e]
      have h3 : (d₀ - (x - a)) * ‖δv' x‖
          ≤ (d₀ - (x - a)) * (A₂ x * ‖δq x‖ + A₃ x * ‖δv x‖ + Bf x) :=
        mul_le_mul_of_nonneg_left h2 hD.le
      have h4 : (A₁ x + (d₀ - (x - a)) * A₂ x) * ‖δq x‖ ≤ n / (d₀ - (x - a)) * ‖δq x‖ :=
        mul_le_mul_of_nonneg_right hA12 hq
      have h5 : A₃ x * ((d₀ - (x - a)) * ‖δv x‖) ≤ n / (d₀ - (x - a)) * ((d₀ - (x - a)) * ‖δv x‖) :=
        mul_le_mul_of_nonneg_right hA3' (mul_nonneg hD.le hv)
      nlinarith
  -- the continuity argument: `|δq| < 1/2` on the whole interval
  have hgoodall : ∀ x ∈ Icc a b, ‖δq x‖ < 1 / 2 := by
    by_contra hcon
    push Not at hcon
    set Bset := {x ∈ Icc a b | 1 / 2 ≤ ‖δq x‖} with hBset
    have hne : Bset.Nonempty := by
      obtain ⟨x, hx, hx'⟩ := hcon
      exact ⟨x, hx, hx'⟩
    have hBclosed : IsClosed Bset :=
      hcq.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hbdd : BddBelow Bset := ⟨a, fun x hx => hx.1.1⟩
    set T := sInf Bset with hT
    have hTmem : T ∈ Bset := hBclosed.csInf_mem hne hbdd
    have hbefore : ∀ x ∈ Ico a T, ‖δq x‖ ≤ 1 / 2 := by
      intro x hx
      by_contra hc
      have hxB : x ∈ Bset := ⟨⟨hx.1, hx.2.le.trans hTmem.1.2⟩, (not_le.mp hc).le⟩
      have := csInf_le hbdd hxB
      linarith [hx.2]
    have hb := hcomp T hTmem.1 hbefore T ⟨hTmem.1.1, le_rfl⟩
    have hs := hsmall T hTmem.1
    have hWT : ‖δq T‖ ≤ W T := by
      have := mul_nonneg (hd T hTmem.1).le (norm_nonneg (δv T))
      simp only [hW]
      linarith
    rw [hWa] at hb
    have := hTmem.2
    linarith
  intro t ht
  have hb := hcomp t ht (fun x hx => (hgoodall x ⟨hx.1, hx.2.le.trans ht.2⟩).le) t
    ⟨ht.1, le_rfl⟩
  rw [hWa] at hb
  exact hb

/-! ## The addition formulas and the difference system (5.17) -/

/-- `|cos δ - 1| ≤ (3/2) |δ|` and `|sin δ| ≤ (7/4) |δ|` for `|δ| ≤ 1/2`. -/
theorem norm_cos_sub_one_le_half {δ : ℂ} (hδ : ‖δ‖ ≤ 1 / 2) :
    ‖Complex.cos δ - 1‖ ≤ 3 / 2 * ‖δ‖ := by
  have h := norm_cos_sub_one_le δ
  have he : Real.exp ‖δ‖ ≤ 3 := exp_le_three (by linarith)
  have hn := norm_nonneg δ
  calc ‖Complex.cos δ - 1‖ ≤ ‖δ‖ ^ 2 * Real.exp ‖δ‖ := h
    _ ≤ ‖δ‖ ^ 2 * 3 := by gcongr
    _ ≤ 3 / 2 * ‖δ‖ := by nlinarith

theorem norm_sin_le_half {δ : ℂ} (hδ : ‖δ‖ ≤ 1 / 2) : ‖Complex.sin δ‖ ≤ 7 / 4 * ‖δ‖ := by
  have h := norm_sin_le_of_small hδ (by norm_num)
  have hn := norm_nonneg δ
  calc ‖Complex.sin δ‖ ≤ (1 + 3 * (1 / 2) ^ 2) * ‖δ‖ := h
    _ = 7 / 4 * ‖δ‖ := by norm_num

/-- **The addition formulas of the proof of Lemma 5.3** (`S = |sin x| + |cos x|`, `|δ| ≤ 1/2`):
`|sin(x + δ) - sin x| ≤ 2S|δ|`, `|cos(x + δ) - cos x| ≤ 2S|δ|`, `|sin(x + δ)|, |cos(x + δ)| ≤ 3S`,
`|sin(x + δ) cos(x + δ) - sin x cos x| ≤ 7S²|δ|`. -/
theorem addition_bounds {x δ : ℂ} (hδ : ‖δ‖ ≤ 1 / 2) :
    ‖Complex.sin (x + δ) - Complex.sin x‖ ≤ 2 * (‖Complex.sin x‖ + ‖Complex.cos x‖) * ‖δ‖ ∧
    ‖Complex.cos (x + δ) - Complex.cos x‖ ≤ 2 * (‖Complex.sin x‖ + ‖Complex.cos x‖) * ‖δ‖ ∧
    ‖Complex.sin (x + δ)‖ ≤ 3 * (‖Complex.sin x‖ + ‖Complex.cos x‖) ∧
    ‖Complex.cos (x + δ)‖ ≤ 3 * (‖Complex.sin x‖ + ‖Complex.cos x‖) ∧
    ‖Complex.sin (x + δ) * Complex.cos (x + δ) - Complex.sin x * Complex.cos x‖
      ≤ 7 * (‖Complex.sin x‖ + ‖Complex.cos x‖) ^ 2 * ‖δ‖ := by
  set s := ‖Complex.sin x‖ with hs
  set k := ‖Complex.cos x‖ with hk
  have hc1 := norm_cos_sub_one_le_half hδ
  have hs1 := norm_sin_le_half hδ
  have hn := norm_nonneg δ
  have hs0 : 0 ≤ s := norm_nonneg _
  have hk0 : 0 ≤ k := norm_nonneg _
  have hsin : ‖Complex.sin (x + δ) - Complex.sin x‖ ≤ 2 * (s + k) * ‖δ‖ := by
    have e : Complex.sin (x + δ) - Complex.sin x
        = Complex.sin x * (Complex.cos δ - 1) + Complex.cos x * Complex.sin δ := by
      rw [Complex.sin_add]
      ring
    rw [e]
    calc ‖Complex.sin x * (Complex.cos δ - 1) + Complex.cos x * Complex.sin δ‖
        ≤ s * ‖Complex.cos δ - 1‖ + k * ‖Complex.sin δ‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ ≤ s * (3 / 2 * ‖δ‖) + k * (7 / 4 * ‖δ‖) := by gcongr
      _ ≤ 2 * (s + k) * ‖δ‖ := by nlinarith
  have hcos : ‖Complex.cos (x + δ) - Complex.cos x‖ ≤ 2 * (s + k) * ‖δ‖ := by
    have e : Complex.cos (x + δ) - Complex.cos x
        = Complex.cos x * (Complex.cos δ - 1) - Complex.sin x * Complex.sin δ := by
      rw [Complex.cos_add]
      ring
    rw [e]
    calc ‖Complex.cos x * (Complex.cos δ - 1) - Complex.sin x * Complex.sin δ‖
        ≤ k * ‖Complex.cos δ - 1‖ + s * ‖Complex.sin δ‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ ≤ k * (3 / 2 * ‖δ‖) + s * (7 / 4 * ‖δ‖) := by gcongr
      _ ≤ 2 * (s + k) * ‖δ‖ := by nlinarith
  have hS : 2 * (s + k) * ‖δ‖ ≤ s + k := by nlinarith
  have hsin3 : ‖Complex.sin (x + δ)‖ ≤ 2 * (s + k) := by
    linarith [norm_sub_norm_le (Complex.sin (x + δ)) (Complex.sin x)]
  have hcos3 : ‖Complex.cos (x + δ)‖ ≤ 2 * (s + k) := by
    linarith [norm_sub_norm_le (Complex.cos (x + δ)) (Complex.cos x)]
  refine ⟨hsin, hcos, by linarith, by linarith, ?_⟩
  have e : Complex.sin (x + δ) * Complex.cos (x + δ) - Complex.sin x * Complex.cos x
      = (Complex.sin (x + δ) - Complex.sin x) * Complex.cos (x + δ)
        + Complex.sin x * (Complex.cos (x + δ) - Complex.cos x) := by ring
  rw [e]
  calc ‖(Complex.sin (x + δ) - Complex.sin x) * Complex.cos (x + δ)
        + Complex.sin x * (Complex.cos (x + δ) - Complex.cos x)‖
      ≤ (2 * (s + k) * ‖δ‖) * (2 * (s + k)) + s * (2 * (s + k) * ‖δ‖) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul]
          exact mul_le_mul hsin hcos3 (norm_nonneg _) (by positivity)
        · rw [norm_mul]
          exact mul_le_mul_of_nonneg_left hcos hs0
    _ ≤ 7 * (s + k) ^ 2 * ‖δ‖ := by
        nlinarith [mul_nonneg (mul_nonneg (add_nonneg hs0 hk0) hn)
          (by linarith : (0 : ℝ) ≤ s + 3 * k)]

/-- **The difference system (5.17)**: for solutions `(q, v)` of system (5.6) with the weak
perturbation `V` and `(q_B, v_B)` with `V = 0`, as long as `|δq| ≤ 1/2`:
`|δq'| ≤ |δv| + 2ϖ₀ S_B |δq|` and
`|δv'| ≤ 2S_B|δq| + 3|V| S_B + ϖ₀(3S_B|δv| + 2S_B|v_B||δq|) + 7ϖ₀² S_B² |δq|`,
`S_B = |sin q_B| + |cos q_B|`. Here the right-hand sides of (5.6) are written out. -/
theorem delta_system_bounds {q qB v vB ϖ V : ℂ} {ϖ₀ : ℝ} (hδ : ‖q - qB‖ ≤ 1 / 2)
    (hϖ : ‖ϖ‖ ≤ ϖ₀) :
    ‖(v + ϖ * Complex.sin q) - (vB + ϖ * Complex.sin qB)‖
        ≤ ‖v - vB‖ + 2 * ϖ₀ * (‖Complex.sin qB‖ + ‖Complex.cos qB‖) * ‖q - qB‖ ∧
      ‖((1 + V) * Complex.sin q - ϖ * Complex.cos q * (v + ϖ * Complex.sin q))
          - (Complex.sin qB - ϖ * Complex.cos qB * (vB + ϖ * Complex.sin qB))‖
        ≤ 2 * (‖Complex.sin qB‖ + ‖Complex.cos qB‖) * ‖q - qB‖
          + 3 * ‖V‖ * (‖Complex.sin qB‖ + ‖Complex.cos qB‖)
          + ϖ₀ * (3 * (‖Complex.sin qB‖ + ‖Complex.cos qB‖) * ‖v - vB‖
            + 2 * (‖Complex.sin qB‖ + ‖Complex.cos qB‖) * ‖vB‖ * ‖q - qB‖)
          + 7 * ϖ₀ ^ 2 * (‖Complex.sin qB‖ + ‖Complex.cos qB‖) ^ 2 * ‖q - qB‖ := by
  set S := ‖Complex.sin qB‖ + ‖Complex.cos qB‖ with hS
  have hq : q = qB + (q - qB) := by ring
  obtain ⟨hs, hc, hs3, hc3, hsc⟩ := addition_bounds (x := qB) hδ
  rw [← hq] at hs hc hs3 hc3 hsc
  have hϖ0 : 0 ≤ ϖ₀ := (norm_nonneg _).trans hϖ
  have hS0 : 0 ≤ S := by positivity
  have hd0 := norm_nonneg (q - qB)
  have hv0 := norm_nonneg (v - vB)
  constructor
  · have e : (v + ϖ * Complex.sin q) - (vB + ϖ * Complex.sin qB)
        = (v - vB) + ϖ * (Complex.sin q - Complex.sin qB) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have := mul_le_mul hϖ hs (norm_nonneg _) hϖ0
    linarith
  · have e : ((1 + V) * Complex.sin q - ϖ * Complex.cos q * (v + ϖ * Complex.sin q))
        - (Complex.sin qB - ϖ * Complex.cos qB * (vB + ϖ * Complex.sin qB))
        = (Complex.sin q - Complex.sin qB) + V * Complex.sin q
          - ϖ * (Complex.cos q * (v - vB) + (Complex.cos q - Complex.cos qB) * vB)
          - ϖ ^ 2 * (Complex.sin q * Complex.cos q - Complex.sin qB * Complex.cos qB) := by ring
    rw [e]
    have h1 : ‖V * Complex.sin q‖ ≤ ‖V‖ * (3 * S) := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hs3 (norm_nonneg _)
    have h2 : ‖ϖ * (Complex.cos q * (v - vB) + (Complex.cos q - Complex.cos qB) * vB)‖
        ≤ ϖ₀ * (3 * S * ‖v - vB‖ + 2 * S * ‖vB‖ * ‖q - qB‖) := by
      rw [norm_mul]
      refine mul_le_mul hϖ ((norm_add_le _ _).trans ?_) (norm_nonneg _) hϖ0
      rw [norm_mul, norm_mul]
      have := mul_le_mul_of_nonneg_right hc3 hv0
      have := mul_le_mul_of_nonneg_right hc (norm_nonneg vB)
      nlinarith
    have h3 : ‖ϖ ^ 2 * (Complex.sin q * Complex.cos q - Complex.sin qB * Complex.cos qB)‖
        ≤ ϖ₀ ^ 2 * (7 * S ^ 2 * ‖q - qB‖) := by
      rw [norm_mul, norm_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hϖ 2) hsc (norm_nonneg _)
        (by positivity)
    have h4 := (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add hs h1)) h2)) h3)
    nlinarith

/-! ## The coefficients of the difference system -/

/-- **The coefficients near the singularity** (`d ≤ 1`, the proof of Lemma 5.3): if
`S_B ≤ C_S/d²`, `|v_B| ≤ 8/d`, `ϖ₀ ≤ ϑd` and `ϑ(18C_S + 7C_S²) ≤ 1` (condition (5.12)), then the
coefficients of (5.17) satisfy `A₁ + dA₂ ≤ Λ/d`, `A₃ ≤ Λ/d`, `dB ≤ (Λ/d)·2v₀` with
`Λ = 2C_S + 1`. -/
theorem coeff_near {S w ϖ₀ v₀ d CS ϑ : ℝ} (hd : 0 < d) (hS0 : 0 ≤ S) (hS : S ≤ CS / d ^ 2)
    (hw0 : 0 ≤ w) (hw : w ≤ 8 / d) (hϖ0 : 0 ≤ ϖ₀) (hϖ : ϖ₀ ≤ ϑ * d) (hv0 : 0 ≤ v₀)
    (hϑ1 : ϑ ≤ 1) (hκ : ϑ * (18 * CS + 7 * CS ^ 2) ≤ 1) :
    2 * ϖ₀ * S + d * (2 * S + 2 * ϖ₀ * S * w + 7 * ϖ₀ ^ 2 * S ^ 2) ≤ (2 * CS + 1) / d ∧
      3 * ϖ₀ * S ≤ (2 * CS + 1) / d ∧ d * (3 * v₀ * S) ≤ (2 * CS + 1) / d * (2 * v₀) := by
  have hCS : 0 ≤ CS := by
    have := mul_le_mul_of_nonneg_right hS (sq_nonneg d)
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hd.ne')] at this
    nlinarith [sq_nonneg d]
  have hϑ0 : 0 ≤ ϑ := by
    by_contra h
    push Not at h
    nlinarith
  -- the scaled quantities `s = S d² ≤ C_S`, `x = ϖ₀/d ≤ ϑ`, `y = w d ≤ 8`
  have hs : S * d ^ 2 ≤ CS := by
    have := mul_le_mul_of_nonneg_right hS (sq_nonneg d)
    rwa [div_mul_cancel₀ _ (pow_ne_zero 2 hd.ne')] at this
  have hx : ϖ₀ / d ≤ ϑ := by rwa [div_le_iff₀ hd]
  have hy : w * d ≤ 8 := by
    have := mul_le_mul_of_nonneg_right hw hd.le
    rwa [div_mul_cancel₀ _ hd.ne'] at this
  have hx0 : 0 ≤ ϖ₀ / d := by positivity
  have hs0 : 0 ≤ S * d ^ 2 := by positivity
  have hy0 : 0 ≤ w * d := by positivity
  have e1 : (2 * ϖ₀ * S + d * (2 * S + 2 * ϖ₀ * S * w + 7 * ϖ₀ ^ 2 * S ^ 2)) * d
      = 2 * (ϖ₀ / d) * (S * d ^ 2) + 2 * (S * d ^ 2)
        + 2 * (ϖ₀ / d) * (S * d ^ 2) * (w * d) + 7 * (ϖ₀ / d) ^ 2 * (S * d ^ 2) ^ 2 := by
    field_simp
    ring
  have e2 : 3 * ϖ₀ * S * d = 3 * (ϖ₀ / d) * (S * d ^ 2) := by
    field_simp
  have e3 : d * (3 * v₀ * S) * d = 3 * v₀ * (S * d ^ 2) := by ring
  have hxs : (ϖ₀ / d) * (S * d ^ 2) ≤ ϑ * CS := mul_le_mul hx hs hs0 hϑ0
  have hxsy : (ϖ₀ / d) * (S * d ^ 2) * (w * d) ≤ ϑ * CS * 8 :=
    mul_le_mul hxs hy hy0 (by positivity)
  have hxxss : (ϖ₀ / d) ^ 2 * (S * d ^ 2) ^ 2 ≤ ϑ ^ 2 * CS ^ 2 := by
    rw [← mul_pow, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hxs 2
  have hϑ2 : ϑ ^ 2 * CS ^ 2 ≤ ϑ * CS ^ 2 := by
    have : ϑ ^ 2 ≤ ϑ := by nlinarith
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ hd, e1]
    nlinarith
  · rw [le_div_iff₀ hd, e2]
    nlinarith
  · rw [div_mul_eq_mul_div, le_div_iff₀ hd, e3]
    nlinarith

/-- **The coefficients away from the singularity** (`1 ≤ d ≤ D`): if `S_B ≤ S₁`, `|v_B| ≤ V₁`,
then the coefficients of (5.17) satisfy the same conditions with an exponent `Λ'` such that
`Λ' ≥ D(2ϖ₀S₁) + D²(2S₁ + 2ϖ₀S₁V₁ + 7ϖ₀²S₁²)`, `Λ' ≥ 3ϖ₀S₁D` and `2Λ' ≥ 3S₁D²`
(the paper's `Λ' = Λ'(t_*, R₀)`). -/
theorem coeff_far {S w ϖ₀ v₀ d D S₁ V₁ Λ' : ℝ} (hd : 0 < d) (hdD : d ≤ D) (hS0 : 0 ≤ S)
    (hS : S ≤ S₁) (hw0 : 0 ≤ w) (hw : w ≤ V₁) (hϖ0 : 0 ≤ ϖ₀) (hv0 : 0 ≤ v₀)
    (hΛ1 : D * (2 * ϖ₀ * S₁) + D ^ 2 * (2 * S₁ + 2 * ϖ₀ * S₁ * V₁ + 7 * ϖ₀ ^ 2 * S₁ ^ 2) ≤ Λ')
    (hΛ2 : 3 * ϖ₀ * S₁ * D ≤ Λ') (hΛ3 : 3 * S₁ * D ^ 2 ≤ 2 * Λ') :
    2 * ϖ₀ * S + d * (2 * S + 2 * ϖ₀ * S * w + 7 * ϖ₀ ^ 2 * S ^ 2) ≤ Λ' / d ∧
      3 * ϖ₀ * S ≤ Λ' / d ∧ d * (3 * v₀ * S) ≤ Λ' / d * (2 * v₀) := by
  have hS1 : 0 ≤ S₁ := hS0.trans hS
  have hV1 : 0 ≤ V₁ := hw0.trans hw
  have hd0 := hd.le
  have hD0 : 0 ≤ D := hd0.trans hdD
  have h1 : 2 * ϖ₀ * S ≤ 2 * ϖ₀ * S₁ := by gcongr
  have h2 : 2 * S + 2 * ϖ₀ * S * w + 7 * ϖ₀ ^ 2 * S ^ 2
      ≤ 2 * S₁ + 2 * ϖ₀ * S₁ * V₁ + 7 * ϖ₀ ^ 2 * S₁ ^ 2 := by gcongr
  have hP : 0 ≤ 2 * S₁ + 2 * ϖ₀ * S₁ * V₁ + 7 * ϖ₀ ^ 2 * S₁ ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ hd]
    have h3 : (2 * ϖ₀ * S + d * (2 * S + 2 * ϖ₀ * S * w + 7 * ϖ₀ ^ 2 * S ^ 2)) * d
        ≤ D * (2 * ϖ₀ * S₁) + D ^ 2 * (2 * S₁ + 2 * ϖ₀ * S₁ * V₁ + 7 * ϖ₀ ^ 2 * S₁ ^ 2) := by
      have h4 : d ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hd0 hdD 2
      have h5 : (2 * ϖ₀ * S) * d ≤ (2 * ϖ₀ * S₁) * D := mul_le_mul h1 hdD hd0 (by positivity)
      have h6 : d ^ 2 * (2 * S + 2 * ϖ₀ * S * w + 7 * ϖ₀ ^ 2 * S ^ 2)
          ≤ D ^ 2 * (2 * S₁ + 2 * ϖ₀ * S₁ * V₁ + 7 * ϖ₀ ^ 2 * S₁ ^ 2) :=
        mul_le_mul h4 h2 (by positivity) (by positivity)
      nlinarith
    linarith
  · rw [le_div_iff₀ hd]
    have : 3 * ϖ₀ * S * d ≤ 3 * ϖ₀ * S₁ * D := mul_le_mul (by gcongr) hdD hd0 (by positivity)
    linarith
  · rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    have h4 : d ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hd0 hdD 2
    have : d * (3 * v₀ * S) * d ≤ v₀ * (3 * S₁ * D ^ 2) := by
      have h7 : d * (3 * v₀ * S) * d = v₀ * (3 * S * d ^ 2) := by ring
      rw [h7]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) h4 (sq_nonneg d)
        (by positivity)) hv0
    nlinarith

/-! ## Lemma 5.3, item 1 -/

/-- `S_B = |sin q_B| + |cos q_B|`. -/
def SB (qB : ℝ → ℂ) (t : ℝ) : ℝ := ‖Complex.sin (qB t)‖ + ‖Complex.cos (qB t)‖

/-- **Lemma 5.3, item 1, in abstract form.** Let `(q_B, v_B)` solve system (5.6) with `V = 0`
and `(q, v)` solve it with the weak perturbation `V` on `[-t_*, 0]`, with `q(-t_*) = q_B(-t_*)`,
`|ϖ| ≤ ϖ₀`, `|V| ≤ v₀`. Let `d(t) = δ + |t| = δ - t`, `δ ≤ 1 ≤ δ + t_*`, and let the background
satisfy the bounds of Lemma 5.1 near the singularity, `S_B ≤ C_S/d²`, `|v_B| ≤ 8/d` for
`t ≥ δ - 1` (where `d ≤ 1`), with `ϖ₀ ≤ ϑδ` and condition (5.12) `ϑ(18C_S + 7C_S²) ≤ 1`, and
`S_B ≤ S₁`, `|v_B| ≤ V₁` for `t < δ - 1`, with an exponent `Λ'` as in `coeff_far`. Then, if the
bound keeps `|δq| < 1/2`, for `W = |q - q_B| + d |v - v_B|` and `Λ = 2C_S + 1`:
`W(t) + 2v₀ ≤ (W(-t_*) + 2v₀) (δ + t_*)^{Λ'} δ^{-Λ}` (estimate (5.18), with the constant
`C(t_*, R₀) = (δ + t_*)^{Λ'}`). In this general form the right-hand side of the system for
`(q, v)` is taken at points `(Q, W)` with `|Q - q_B| ≤ min(|q - q_B|, 1/2)` (when
`|q - q_B| ≤ 1/2`) and `|W - v_B| ≤ |v - v_B|`: `Q = q`, `W = v` is the system itself, and the
radial cut-off towards the background is the system used for the existence of the solution
(`Existence56.lean`). -/
theorem lemma_5_3_item1_gen {qB vB q v Q W ϖ V : ℝ → ℂ} {tS δ ϖ₀ v₀ ϑ S₁ V₁ : ℝ} {CS Λ' : ℕ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (htS1 : 1 ≤ δ + tS)
    (hcqB : ContinuousOn qB (Icc (-tS) 0)) (hcvB : ContinuousOn vB (Icc (-tS) 0))
    (hcq : ContinuousOn q (Icc (-tS) 0)) (hcv : ContinuousOn v (Icc (-tS) 0))
    (hdqB : ∀ t ∈ Ico (-tS) 0,
      HasDerivWithinAt qB (vB t + ϖ t * Complex.sin (qB t)) (Ici t) t)
    (hdvB : ∀ t ∈ Ico (-tS) 0, HasDerivWithinAt vB (Complex.sin (qB t)
      - ϖ t * Complex.cos (qB t) * (vB t + ϖ t * Complex.sin (qB t))) (Ici t) t)
    (hdq : ∀ t ∈ Ico (-tS) 0, HasDerivWithinAt q (W t + ϖ t * Complex.sin (Q t)) (Ici t) t)
    (hdv : ∀ t ∈ Ico (-tS) 0, HasDerivWithinAt v ((1 + V t) * Complex.sin (Q t)
      - ϖ t * Complex.cos (Q t) * (W t + ϖ t * Complex.sin (Q t))) (Ici t) t)
    (hQ : ∀ t ∈ Ico (-tS) 0, ‖q t - qB t‖ ≤ 1 / 2 →
      ‖Q t - qB t‖ ≤ 1 / 2 ∧ ‖Q t - qB t‖ ≤ ‖q t - qB t‖)
    (hW : ∀ t ∈ Ico (-tS) 0, ‖W t - vB t‖ ≤ ‖v t - vB t‖)
    (hq0 : q (-tS) = qB (-tS))
    (hϖ : ∀ t ∈ Icc (-tS) 0, ‖ϖ t‖ ≤ ϖ₀) (hV : ∀ t ∈ Icc (-tS) 0, ‖V t‖ ≤ v₀)
    (hϖ0 : 0 ≤ ϖ₀) (hv₀ : 0 ≤ v₀)
    (hfar : ∀ t ∈ Ico (-tS) (δ - 1), SB qB t ≤ S₁ ∧ ‖vB t‖ ≤ V₁)
    (hΛ1 : (δ + tS) * (2 * ϖ₀ * S₁)
      + (δ + tS) ^ 2 * (2 * S₁ + 2 * ϖ₀ * S₁ * V₁ + 7 * ϖ₀ ^ 2 * S₁ ^ 2) ≤ Λ')
    (hΛ2 : 3 * ϖ₀ * S₁ * (δ + tS) ≤ Λ') (hΛ3 : 3 * S₁ * (δ + tS) ^ 2 ≤ 2 * Λ')
    (hnear : ∀ t ∈ Ico (δ - 1) 0, SB qB t ≤ CS / (δ - t) ^ 2 ∧ ‖vB t‖ ≤ 8 / (δ - t))
    (hϑ : ϖ₀ ≤ ϑ * δ) (hϑ1 : ϑ ≤ 1) (hκ : ϑ * (18 * CS + 7 * CS ^ 2) ≤ 1)
    (hsmall : ((δ + tS) * ‖v (-tS) - vB (-tS)‖ + 2 * v₀) * (δ + tS) ^ Λ'
      * (1 / δ) ^ (2 * CS + 1) - 2 * v₀ < 1 / 2) :
    ∀ t ∈ Icc (-tS) 0, ‖q t - qB t‖ + (δ - t) * ‖v t - vB t‖ + 2 * v₀
      ≤ ((δ + tS) * ‖v (-tS) - vB (-tS)‖ + 2 * v₀) * (δ + tS) ^ Λ'
        * (1 / δ) ^ (2 * CS + 1) := by
  set K := (δ + tS) * ‖v (-tS) - vB (-tS)‖ + 2 * v₀ with hK
  have hK0 : 0 ≤ K := by positivity
  have hD1 : 1 ≤ (δ + tS) ^ Λ' := one_le_pow₀ htS1
  have hδinv : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
  have hδΛ : 1 ≤ (1 / δ) ^ (2 * CS + 1) := one_le_pow₀ hδinv
  have hϑ0 : 0 ≤ ϑ := by
    by_contra h
    push Not at h
    nlinarith
  -- the difference system along the solutions
  have hcδq : ContinuousOn (fun t => q t - qB t) (Icc (-tS) 0) := hcq.sub hcqB
  have hcδv : ContinuousOn (fun t => v t - vB t) (Icc (-tS) 0) := hcv.sub hcvB
  have hineq : ∀ x ∈ Ico (-tS) 0, ‖q x - qB x‖ ≤ 1 / 2 →
      ‖(W x + ϖ x * Complex.sin (Q x)) - (vB x + ϖ x * Complex.sin (qB x))‖
        ≤ ‖v x - vB x‖ + 2 * ϖ₀ * SB qB x * ‖q x - qB x‖ ∧
      ‖((1 + V x) * Complex.sin (Q x) - ϖ x * Complex.cos (Q x) * (W x + ϖ x * Complex.sin (Q x)))
          - (Complex.sin (qB x) - ϖ x * Complex.cos (qB x)
            * (vB x + ϖ x * Complex.sin (qB x)))‖
        ≤ (2 * SB qB x + 2 * ϖ₀ * SB qB x * ‖vB x‖ + 7 * ϖ₀ ^ 2 * SB qB x ^ 2) * ‖q x - qB x‖
          + 3 * ϖ₀ * SB qB x * ‖v x - vB x‖ + 3 * v₀ * SB qB x := by
    intro x hx hsm
    have hxI : x ∈ Icc (-tS) 0 := Ico_subset_Icc_self hx
    obtain ⟨hQ1, hQ2⟩ := hQ x hx hsm
    have hW1 := hW x hx
    obtain ⟨h1, h2⟩ := delta_system_bounds (q := Q x) (qB := qB x) (v := W x) (vB := vB x)
      (V := V x) hQ1 (hϖ x hxI)
    have hS0 : 0 ≤ SB qB x := by unfold SB; positivity
    have hVx : 3 * ‖V x‖ * SB qB x ≤ 3 * v₀ * SB qB x := by
      have := hV x hxI
      gcongr
    have e : SB qB x = ‖Complex.sin (qB x)‖ + ‖Complex.cos (qB x)‖ := rfl
    rw [← e] at h1 h2
    have k0 : 2 * ϖ₀ * SB qB x * ‖Q x - qB x‖ ≤ 2 * ϖ₀ * SB qB x * ‖q x - qB x‖ :=
      mul_le_mul_of_nonneg_left hQ2 (mul_nonneg (mul_nonneg (by norm_num) hϖ0) hS0)
    have k1 : 2 * SB qB x * ‖Q x - qB x‖ ≤ 2 * SB qB x * ‖q x - qB x‖ :=
      mul_le_mul_of_nonneg_left hQ2 (mul_nonneg (by norm_num) hS0)
    have k2a : 3 * SB qB x * ‖W x - vB x‖ ≤ 3 * SB qB x * ‖v x - vB x‖ :=
      mul_le_mul_of_nonneg_left hW1 (mul_nonneg (by norm_num) hS0)
    have k2b : 2 * SB qB x * ‖vB x‖ * ‖Q x - qB x‖ ≤ 2 * SB qB x * ‖vB x‖ * ‖q x - qB x‖ :=
      mul_le_mul_of_nonneg_left hQ2 (mul_nonneg (mul_nonneg (by norm_num) hS0) (norm_nonneg _))
    have k2 : ϖ₀ * (3 * SB qB x * ‖W x - vB x‖ + 2 * SB qB x * ‖vB x‖ * ‖Q x - qB x‖)
        ≤ ϖ₀ * (3 * SB qB x * ‖v x - vB x‖ + 2 * SB qB x * ‖vB x‖ * ‖q x - qB x‖) :=
      mul_le_mul_of_nonneg_left (by linarith) hϖ0
    have k3 : 7 * ϖ₀ ^ 2 * SB qB x ^ 2 * ‖Q x - qB x‖
        ≤ 7 * ϖ₀ ^ 2 * SB qB x ^ 2 * ‖q x - qB x‖ :=
      mul_le_mul_of_nonneg_left hQ2
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hϖ0 2)) (pow_nonneg hS0 2))
    constructor
    · linarith
    · linarith
  have hd' : ∀ x ∈ Ico (-tS) 0, HasDerivWithinAt (fun t => q t - qB t)
      ((W x + ϖ x * Complex.sin (Q x)) - (vB x + ϖ x * Complex.sin (qB x))) (Ici x) x :=
    fun x hx => (hdq x hx).sub (hdqB x hx)
  have hdv' : ∀ x ∈ Ico (-tS) 0, HasDerivWithinAt (fun t => v t - vB t)
      (((1 + V x) * Complex.sin (Q x) - ϖ x * Complex.cos (Q x)
        * (W x + ϖ x * Complex.sin (Q x))) - (Complex.sin (qB x)
          - ϖ x * Complex.cos (qB x) * (vB x + ϖ x * Complex.sin (qB x)))) (Ici x) x :=
    fun x hx => (hdv x hx).sub (hdvB x hx)
  -- piece 1: `[-t_*, δ - 1]`, exponent `Λ'`
  have hsub1 : Icc (-tS) (δ - 1) ⊆ Icc (-tS) 0 := Icc_subset_Icc le_rfl (by linarith)
  have hsub1' : Ico (-tS) (δ - 1) ⊆ Ico (-tS) 0 := Ico_subset_Ico le_rfl (by linarith)
  have hp1 := deviation_bound (a := -tS) (b := δ - 1) (d₀ := δ + tS) (c := 2 * v₀) (n := Λ')
    (A₁ := fun x => 2 * ϖ₀ * SB qB x)
    (A₂ := fun x => 2 * SB qB x + 2 * ϖ₀ * SB qB x * ‖vB x‖ + 7 * ϖ₀ ^ 2 * SB qB x ^ 2)
    (A₃ := fun x => 3 * ϖ₀ * SB qB x) (Bf := fun x => 3 * v₀ * SB qB x)
    (fun t ht => by linarith [ht.2]) (by positivity) (hcδq.mono hsub1) (hcδv.mono hsub1)
    (fun x hx => hd' x (hsub1' hx)) (fun x hx => hdv' x (hsub1' hx))
    (fun x hx hsm => by
      obtain ⟨h1, h2⟩ := hineq x (hsub1' hx) hsm
      exact ⟨by linarith, by linarith⟩)
    (fun x hx => by
      obtain ⟨hS, hw⟩ := hfar x hx
      have hdx : 0 < δ + tS - (x - -tS) := by linarith [hx.2]
      have hdD : δ + tS - (x - -tS) ≤ δ + tS := by linarith [hx.1]
      have hS0 : 0 ≤ SB qB x := by unfold SB; positivity
      obtain ⟨c1, c2, c3⟩ := coeff_far (w := ‖vB x‖) (v₀ := v₀) hdx hdD hS0 hS (norm_nonneg _) hw
        hϖ0 hv₀ hΛ1 hΛ2 hΛ3
      refine ⟨by positivity, c1, c2, ?_⟩
      linarith)
    (fun t ht => by
      have hdt : 1 ≤ δ + tS - (t - -tS) := by linarith [ht.2]
      have hle : ((δ + tS) / (δ + tS - (t - -tS))) ^ Λ' ≤ (δ + tS) ^ Λ' := by
        apply pow_le_pow_left₀ (by positivity)
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      simp only [hq0, sub_self, norm_zero, zero_add, ← hK]
      have h1 : K * ((δ + tS) / (δ + tS - (t - -tS))) ^ Λ' ≤ K * (δ + tS) ^ Λ' :=
        mul_le_mul_of_nonneg_left hle hK0
      have h2 : K * (δ + tS) ^ Λ' ≤ K * (δ + tS) ^ Λ' * (1 / δ) ^ (2 * CS + 1) := by
        have : 0 ≤ K * (δ + tS) ^ Λ' := by positivity
        nlinarith
      linarith)
  -- the bound at `δ - 1`
  have hW1 : ∀ t ∈ Icc (-tS) (δ - 1), ‖q t - qB t‖ + (δ - t) * ‖v t - vB t‖ + 2 * v₀
      ≤ K * (δ + tS) ^ Λ' := by
    intro t ht
    have h := hp1 t ht
    simp only [hq0, sub_self, norm_zero, zero_add, ← hK] at h
    rw [show δ + tS - (t - -tS) = δ - t by ring] at h
    have hdt : 1 ≤ δ - t := by linarith [ht.2]
    have hle : ((δ + tS) / (δ - t)) ^ Λ' ≤ (δ + tS) ^ Λ' := by
      apply pow_le_pow_left₀ (by positivity)
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    calc _ ≤ K * ((δ + tS) / (δ - t)) ^ Λ' := h
      _ ≤ K * (δ + tS) ^ Λ' := mul_le_mul_of_nonneg_left hle hK0
  -- piece 2: `[δ - 1, 0]`, exponent `Λ = 2C_S + 1`
  have hsub2 : Icc (δ - 1) 0 ⊆ Icc (-tS) 0 := Icc_subset_Icc (by linarith) le_rfl
  have hsub2' : Ico (δ - 1) 0 ⊆ Ico (-tS) 0 := Ico_subset_Ico (by linarith) le_rfl
  have hb1 := hW1 (δ - 1) ⟨by linarith, le_rfl⟩
  rw [show δ - (δ - 1) = 1 by ring, one_mul] at hb1
  have hp2 := deviation_bound (a := δ - 1) (b := 0) (d₀ := 1) (c := 2 * v₀) (n := 2 * CS + 1)
    (A₁ := fun x => 2 * ϖ₀ * SB qB x)
    (A₂ := fun x => 2 * SB qB x + 2 * ϖ₀ * SB qB x * ‖vB x‖ + 7 * ϖ₀ ^ 2 * SB qB x ^ 2)
    (A₃ := fun x => 3 * ϖ₀ * SB qB x) (Bf := fun x => 3 * v₀ * SB qB x)
    (fun t ht => by linarith [ht.2]) (by positivity) (hcδq.mono hsub2) (hcδv.mono hsub2)
    (fun x hx => hd' x (hsub2' hx)) (fun x hx => hdv' x (hsub2' hx))
    (fun x hx hsm => by
      obtain ⟨h1, h2⟩ := hineq x (hsub2' hx) hsm
      exact ⟨by linarith, by linarith⟩)
    (fun x hx => by
      obtain ⟨hS, hw⟩ := hnear x hx
      have e : (1 : ℝ) - (x - (δ - 1)) = δ - x := by ring
      rw [e]
      have hdx : 0 < δ - x := by linarith [hx.2]
      have hS0 : 0 ≤ SB qB x := by unfold SB; positivity
      have hϖd : ϖ₀ ≤ ϑ * (δ - x) := hϑ.trans (by nlinarith [hx.2])
      obtain ⟨c1, c2, c3⟩ := coeff_near (w := ‖vB x‖) (v₀ := v₀) (CS := (CS : ℝ)) hdx hS0 hS
        (norm_nonneg _) hw hϖ0 hϖd hv₀ hϑ1 hκ
      push_cast
      refine ⟨by positivity, c1, c2, ?_⟩
      linarith)
    (fun t ht => by
      have e : (1 : ℝ) - (t - (δ - 1)) = δ - t := by ring
      rw [e]
      have hdt : δ ≤ δ - t := by linarith [ht.2]
      have hle : (1 / (δ - t)) ^ (2 * CS + 1) ≤ (1 / δ) ^ (2 * CS + 1) := by
        apply pow_le_pow_left₀ (div_nonneg zero_le_one (by linarith))
        exact one_div_le_one_div_of_le hδ hdt
      have hW1' : ‖q (δ - 1) - qB (δ - 1)‖ + 1 * ‖v (δ - 1) - vB (δ - 1)‖ + 2 * v₀
          ≤ K * (δ + tS) ^ Λ' := by rw [one_mul]; exact hb1
      have h0 : 0 ≤ (1 / (δ - t)) ^ (2 * CS + 1) :=
        pow_nonneg (div_nonneg zero_le_one (by linarith)) _
      calc (‖q (δ - 1) - qB (δ - 1)‖ + 1 * ‖v (δ - 1) - vB (δ - 1)‖ + 2 * v₀)
            * (1 / (δ - t)) ^ (2 * CS + 1) - 2 * v₀
          ≤ K * (δ + tS) ^ Λ' * (1 / δ) ^ (2 * CS + 1) - 2 * v₀ := by
            have := mul_le_mul hW1' hle h0 (mul_nonneg hK0 (pow_nonneg (by linarith) _))
            linarith
        _ < 1 / 2 := hsmall)
  intro t ht
  rcases le_total t (δ - 1) with h | h
  · calc _ ≤ K * (δ + tS) ^ Λ' := hW1 t ⟨ht.1, h⟩
      _ ≤ K * (δ + tS) ^ Λ' * (1 / δ) ^ (2 * CS + 1) := by
          have : 0 ≤ K * (δ + tS) ^ Λ' := mul_nonneg hK0 (pow_nonneg (by linarith) _)
          nlinarith
  · have h2 := hp2 t ⟨h, ht.2⟩
    rw [show (1 : ℝ) - (t - (δ - 1)) = δ - t by ring, one_mul] at h2
    have hdt : δ ≤ δ - t := by linarith [ht.2]
    have hle : (1 / (δ - t)) ^ (2 * CS + 1) ≤ (1 / δ) ^ (2 * CS + 1) :=
      pow_le_pow_left₀ (div_nonneg zero_le_one (by linarith)) (one_div_le_one_div_of_le hδ hdt) _
    calc _ ≤ (‖q (δ - 1) - qB (δ - 1)‖ + ‖v (δ - 1) - vB (δ - 1)‖ + 2 * v₀)
          * (1 / (δ - t)) ^ (2 * CS + 1) := h2
      _ ≤ K * (δ + tS) ^ Λ' * (1 / δ) ^ (2 * CS + 1) :=
          mul_le_mul hb1 hle (pow_nonneg (div_nonneg zero_le_one (by linarith)) _)
            (mul_nonneg hK0 (pow_nonneg (by linarith) _))


/-- **Lemma 5.3, item 1, in abstract form** (estimate (5.18)): `lemma_5_3_item1_gen` for the
system (5.6) itself, `Q = q`, `W = v`. -/
theorem lemma_5_3_item1 {qB vB q v ϖ V : ℝ → ℂ} {tS δ ϖ₀ v₀ ϑ S₁ V₁ : ℝ} {CS Λ' : ℕ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (htS1 : 1 ≤ δ + tS)
    (hcqB : ContinuousOn qB (Icc (-tS) 0)) (hcvB : ContinuousOn vB (Icc (-tS) 0))
    (hcq : ContinuousOn q (Icc (-tS) 0)) (hcv : ContinuousOn v (Icc (-tS) 0))
    (hdqB : ∀ t ∈ Ico (-tS) 0,
      HasDerivWithinAt qB (vB t + ϖ t * Complex.sin (qB t)) (Ici t) t)
    (hdvB : ∀ t ∈ Ico (-tS) 0, HasDerivWithinAt vB (Complex.sin (qB t)
      - ϖ t * Complex.cos (qB t) * (vB t + ϖ t * Complex.sin (qB t))) (Ici t) t)
    (hdq : ∀ t ∈ Ico (-tS) 0, HasDerivWithinAt q (v t + ϖ t * Complex.sin (q t)) (Ici t) t)
    (hdv : ∀ t ∈ Ico (-tS) 0, HasDerivWithinAt v ((1 + V t) * Complex.sin (q t)
      - ϖ t * Complex.cos (q t) * (v t + ϖ t * Complex.sin (q t))) (Ici t) t)
    (hq0 : q (-tS) = qB (-tS))
    (hϖ : ∀ t ∈ Icc (-tS) 0, ‖ϖ t‖ ≤ ϖ₀) (hV : ∀ t ∈ Icc (-tS) 0, ‖V t‖ ≤ v₀)
    (hϖ0 : 0 ≤ ϖ₀) (hv₀ : 0 ≤ v₀)
    (hfar : ∀ t ∈ Ico (-tS) (δ - 1), SB qB t ≤ S₁ ∧ ‖vB t‖ ≤ V₁)
    (hΛ1 : (δ + tS) * (2 * ϖ₀ * S₁)
      + (δ + tS) ^ 2 * (2 * S₁ + 2 * ϖ₀ * S₁ * V₁ + 7 * ϖ₀ ^ 2 * S₁ ^ 2) ≤ Λ')
    (hΛ2 : 3 * ϖ₀ * S₁ * (δ + tS) ≤ Λ') (hΛ3 : 3 * S₁ * (δ + tS) ^ 2 ≤ 2 * Λ')
    (hnear : ∀ t ∈ Ico (δ - 1) 0, SB qB t ≤ CS / (δ - t) ^ 2 ∧ ‖vB t‖ ≤ 8 / (δ - t))
    (hϑ : ϖ₀ ≤ ϑ * δ) (hϑ1 : ϑ ≤ 1) (hκ : ϑ * (18 * CS + 7 * CS ^ 2) ≤ 1)
    (hsmall : ((δ + tS) * ‖v (-tS) - vB (-tS)‖ + 2 * v₀) * (δ + tS) ^ Λ'
      * (1 / δ) ^ (2 * CS + 1) - 2 * v₀ < 1 / 2) :
    ∀ t ∈ Icc (-tS) 0, ‖q t - qB t‖ + (δ - t) * ‖v t - vB t‖ + 2 * v₀
      ≤ ((δ + tS) * ‖v (-tS) - vB (-tS)‖ + 2 * v₀) * (δ + tS) ^ Λ'
        * (1 / δ) ^ (2 * CS + 1) :=
  lemma_5_3_item1_gen (Q := q) (W := v) hδ hδ1 htS1 hcqB hcvB hcq hcv hdqB hdvB hdq hdv
    (fun _ _ hsm => ⟨hsm, le_rfl⟩) (fun _ _ => le_rfl) hq0 hϖ hV hϖ0 hv₀ hfar hΛ1 hΛ2 hΛ3
    hnear hϑ hϑ1 hκ hsmall

end Separatrix.Dynamics
