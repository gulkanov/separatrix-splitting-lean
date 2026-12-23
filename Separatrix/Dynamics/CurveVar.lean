module

public import Separatrix.Dynamics.HomCurve

/-!
# The first variation along the homoclinic trajectory

An addition to the paper, used in `Dynamics/HalfFactor.lean`. For a background without fast
harmonics the sum over the harmonics with `k₂ = 1` of the first variation of
`T(u, α) + T(-u, -α)` is transported along the homoclinic trajectory in complex time without
change, up to the factors `e^{-λ_k y}`.

* `Two.curve_const`: **the conservation law**.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric

namespace Two

theorem eS_add (l m y : ℝ) : eS (l + m) y = eS l y * eS m y := by
  unfold eS
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring

theorem lamK_add (ω : ℝ × ℝ) (k l : ℤ × ℤ) : lamK ω (k + l) = lamK ω k + lamK ω l := by
  unfold lamK
  simp only [Prod.fst_add, Prod.snd_add]
  push_cast
  ring

/-- `e^{il·(iyν, 0)} = e^{-λ_l y}` for `l₂ = 0`. -/
theorem eK_slow {ω : ℝ × ℝ} {l : ℤ × ℤ} (hl : l.2 = 0) (y : ℝ) :
    eK l ((y : ℂ) * I * ω.1, 0) = eS (lamK ω l) y ∧
      eK l (-((y : ℂ) * I * ω.1), 0) = eS (lamK ω (-l)) y := by
  have e1 : lamK ω l = l.1 * ω.1 := by
    unfold lamK
    rw [hl]
    simp
  constructor
  · unfold eK eS
    rw [e1, Complex.ofReal_exp]
    congr 1
    push_cast
    linear_combination (l.1 * y * ω.1 : ℂ) * I_mul_I
  · unfold eK eS
    rw [lamK_neg, e1, Complex.ofReal_exp]
    congr 1
    push_cast
    linear_combination (-(l.1 * y * ω.1) : ℂ) * I_mul_I

/-- `|e^{-λ_k y}| ≤ e^{|k|/2}` for `k₂ = 1`, `0 ≤ y ≤ 2`, `|ν| ≤ 1/4`. -/
theorem norm_eS_le {ω : ℝ × ℝ} {k : ℤ × ℤ} (hk : k.2 = 1) (hω2 : 0 ≤ ω.2) (hν : |ω.1| ≤ 1 / 4)
    {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 2) :
    ‖eS (lamK ω k) y‖ ≤ Real.exp (|(k.1 : ℝ)| / 2 - ω.2 * y) ∧
      ‖eS (lamK ω k) y‖ ≤ wtS (1 / 2) k := by
  have h1 : ‖eS (lamK ω k) y‖ ≤ Real.exp (|(k.1 : ℝ)| / 2 - ω.2 * y) := by
    rw [norm_eS]
    apply Real.exp_le_exp.mpr
    unfold lamK
    rw [hk]
    have h2 : -(k.1 * ω.1 * y) ≤ |(k.1 : ℝ)| * (1 / 4) * 2 := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hy0]
      gcongr
    push_cast
    linarith
  refine ⟨h1, h1.trans ?_⟩
  unfold wtS kabs
  apply Real.exp_le_exp.mpr
  have := mul_nonneg hω2 hy0
  have := abs_nonneg (k.2 : ℝ)
  linarith

theorem wtS_half_mul (k : ℤ × ℤ) : wtS (1 / 2) k * kabs k ≤ 2 * wtS 1 k := by
  have h1 : kabs k / 2 ≤ Real.exp (1 / 2 * kabs k) := by
    have := Real.add_one_le_exp (1 / 2 * kabs k)
    linarith
  have h2 : wtS 1 k = wtS (1 / 2) k * Real.exp (1 / 2 * kabs k) := by
    unfold wtS
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 := (wtS_pos (1 / 2) k).le
  rw [h2]
  calc wtS (1 / 2) k * kabs k ≤ wtS (1 / 2) k * (2 * Real.exp (1 / 2 * kabs k)) := by
        gcongr
        linarith
    _ = _ := by ring

theorem wtS_half_le (k : ℤ × ℤ) : wtS (1 / 2) k ≤ wtS 1 k := by
  unfold wtS
  apply Real.exp_le_exp.mpr
  linarith [kabs_nonneg k]

/-- The product of the background and the variation, summed over the harmonics with `k₂ = 1`. -/
theorem conv_proj {A B : ℤ × ℤ → ℂ} {e : ℤ × ℤ → ℂ} (he : ∀ k l, e k = e l * e (k - l))
    (hA : ∀ l : ℤ × ℤ, l.2 ≠ 0 → A l = 0) (hAs : Summable fun l => ‖A l * e l‖)
    (hBs : Summable fun m : ℤ × ℤ => ‖if m.2 = 1 then B m * e m else 0‖) :
    (∑' k : ℤ × ℤ, if k.2 = 1 then e k * ∑' l, A l * B (k - l) else 0)
        = (∑' l, A l * e l) * ∑' m : ℤ × ℤ, (if m.2 = 1 then B m * e m else 0) ∧
      Summable fun k : ℤ × ℤ => if k.2 = 1 then e k * ∑' l, A l * B (k - l) else 0 := by
  have h1 : ∀ k : ℤ × ℤ, (if k.2 = 1 then e k * ∑' l, A l * B (k - l) else 0)
      = ∑' l, A l * e l * (if (k - l).2 = 1 then B (k - l) * e (k - l) else 0) := by
    intro k
    split_ifs with hk
    · rw [← tsum_mul_left]
      refine tsum_congr fun l => ?_
      by_cases hl : l.2 = 0
      · have h2 : (k - l).2 = 1 := by rw [Prod.snd_sub, hl, sub_zero, hk]
        rw [ite_eq_left h2, he k l]
        ring
      · rw [hA l hl]
        ring
    · refine ((tsum_congr fun l => ?_).trans tsum_zero).symm
      by_cases hl : l.2 = 0
      · have h2 : ¬(k - l).2 = 1 := by rw [Prod.snd_sub, hl, sub_zero]; exact hk
        rw [ite_eq_right h2, mul_zero]
      · rw [hA l hl]
        ring
  have h2 : (fun k : ℤ × ℤ => if k.2 = 1 then e k * ∑' l, A l * B (k - l) else 0)
      = fun k => ∑' l, A l * e l * (if (k - l).2 = 1 then B (k - l) * e (k - l) else 0) :=
    funext h1
  rw [h2]
  refine ⟨(tsum_mul_tsum2 hAs hBs).symm, ?_⟩
  have h3 : Summable fun p : (ℤ × ℤ) × (ℤ × ℤ) =>
      A p.1 * e p.1 * (if p.2.2 = 1 then B p.2 * e p.2 else 0) :=
    summable_mul_of_summable_norm hAs hBs
  have h4 := (convEquiv.summable_iff (f := fun p : (ℤ × ℤ) × (ℤ × ℤ) =>
      A p.1 * e p.1 * (if p.2.2 = 1 then B p.2 * e p.2 else 0))).mpr h3
  exact h4.prod

/-- The hypotheses about the homoclinic trajectory on `0 ≤ y ≤ Y`, for the background `c(0)`. -/
structure IsHomCurve (c₀ : ℤ × ℤ → ℂ) (ω : ℝ × ℝ) (D : Set ℂ) (Y : ℝ) (U : ℝ → ℂ) : Prop where
  zero : U 0 = 0
  mem : ∀ y ∈ Icc (0 : ℝ) Y, U y ∈ D ∧ -U y ∈ D
  deriv : ∀ y ∈ Icc (0 : ℝ) Y,
    HasDerivAt U (I * (wF c₀ ω (U y, y * I * ω.1, 0) / psi0 (U y) ^ 2)) y
  sym : ∀ y ∈ Icc (0 : ℝ) Y,
    wF c₀ ω (-U y, -(y * I * ω.1), 0) = wF c₀ ω (U y, y * I * ω.1, 0)
  bound : ∀ y ∈ Icc (0 : ℝ) Y, ‖wF c₀ ω (U y, y * I * ω.1, 0) / psi0 (U y) ^ 2‖ ≤ 2

section

variable {c : ℂ → ℤ × ℤ → ℂ} {v : ℤ × ℤ → ℂ} {ω : ℝ × ℝ} {κ h Y : ℝ} {S S' : ℤ × ℤ → ℝ}
  {U : ℝ → ℂ}

/-- The term of the conserved sum. -/
def nC (c : ℂ → ℤ × ℤ → ℂ) (ω : ℝ × ℝ) (U : ℝ → ℂ) (k : ℤ × ℤ) (y : ℝ) : ℂ :=
  if k.2 = 1 then eS (lamK ω k) y * (tV c ω k (U y) + tV c ω (-k) (-U y)) else 0

/-- The derivative of the term of the conserved sum. -/
theorem nC_deriv (H : VarFam c v ω (Dloc 1 ∪ Dout 2 κ h) S S') (hκh : 0 < κ * h)
    (hv : ∀ k, v (-k) = v k) (hU : IsHomCurve (c 0) ω (Dloc 1 ∪ Dout 2 κ h) Y U) (k : ℤ × ℤ)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) Y) :
    HasDerivAt (nC c ω U k) (if k.2 = 1 then -lamK ω k * eS (lamK ω k) y
      * (tV c ω k (U y) + tV c ω (-k) (-U y)) + eS (lamK ω k) y
        * ((wV c ω k (U y) - wV c ω (-k) (-U y))
          * (I * (wF (c 0) ω (U y, y * I * ω.1, 0) / psi0 (U y) ^ 2))) else 0) y ∧
      (if k.2 = 1 then -lamK ω k * eS (lamK ω k) y
        * (tV c ω k (U y) + tV c ω (-k) (-U y)) + eS (lamK ω k) y
          * ((wV c ω k (U y) - wV c ω (-k) (-U y))
            * (I * (wF (c 0) ω (U y, y * I * ω.1, 0) / psi0 (U y) ^ 2))) else 0)
      = if k.2 = 1 then eS (lamK ω k) y * ((I * (wF (c 0) ω (U y, y * I * ω.1, 0)
          / psi0 (U y) ^ 2) - I) * (wV c ω k (U y) - wV c ω (-k) (-U y))
            - I * (nV c ω k (U y) - nV c ω (-k) (-U y))) else 0 := by
  obtain ⟨M₁, -, hmbd⟩ := mWeight_bounded_D one_pos one_lt_two
  obtain ⟨m1, m2⟩ := hU.mem y hy
  have hd := hU.deriv y hy
  obtain ⟨X, hX⟩ : ∃ X, X = I * (wF (c 0) ω (U y, y * I * ω.1, 0) / psi0 (U y) ^ 2) := ⟨_, rfl⟩
  rw [← hX] at hd ⊢
  unfold nC
  split_ifs with hk
  · constructor
    · have h1 : HasDerivAt (fun y : ℝ => eS (lamK ω k) y) (-lamK ω k * eS (lamK ω k) y) y := by
        have h2 : HasDerivAt (fun y : ℝ => -(lamK ω k * y)) (-lamK ω k) y :=
          (((hasDerivAt_id' y).const_mul (lamK ω k)).neg).congr_deriv (by ring)
        refine (h2.exp.ofReal_comp).congr_deriv ?_
        unfold eS
        push_cast
        ring
      have h2 := (H.tV_hasDerivAt isOpen_D (hmbd κ h hκh) k m1).comp y hd
      have h3 := (H.tV_hasDerivAt isOpen_D (hmbd κ h hκh) (-k) m2).comp y hd.neg
      refine (h1.mul (h2.add h3)).congr_deriv ?_
      simp only [Function.comp_apply, Pi.add_apply, Pi.neg_apply]
      ring
    · have h1 := H.wV_eq k m1
      have h2 := H.wV_eq (-k) m2
      rw [hv, psi0_neg, lamK_neg] at h2
      push_cast at h2
      linear_combination (eS (lamK ω k) y * I) * (h1 - h2)
        - (eS (lamK ω k) y * lamK ω k * (tV c ω k (U y) + tV c ω (-k) (-U y))) * I_mul_I
  · exact ⟨hasDerivAt_const y 0, rfl⟩

/-- The sum of the derivatives of the terms vanishes. -/
theorem nC_deriv_sum (hsupp : ∀ k : ℤ × ℤ, k.2 ≠ 0 → c 0 k = 0)
    (hU : IsHomCurve (c 0) ω (Dloc 1 ∪ Dout 2 κ h) Y U) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) Y)
    (hψ : psi0 (U y) ≠ 0)
    (hs1 : Summable fun l => ‖WT (c 0) ω l (U y) * eS (lamK ω l) y‖)
    (hs2 : Summable fun l => ‖WT (c 0) ω (-l) (-U y) * eS (lamK ω l) y‖)
    (hs3 : Summable fun m : ℤ × ℤ => ‖if m.2 = 1 then wV c ω m (U y) * eS (lamK ω m) y else 0‖)
    (hs4 : Summable fun m : ℤ × ℤ =>
      ‖if m.2 = 1 then wV c ω (-m) (-U y) * eS (lamK ω m) y else 0‖) :
    ∑' k : ℤ × ℤ, (if k.2 = 1 then eS (lamK ω k) y * ((I * (wF (c 0) ω (U y, y * I * ω.1, 0)
          / psi0 (U y) ^ 2) - I) * (wV c ω k (U y) - wV c ω (-k) (-U y))
            - I * (nV c ω k (U y) - nV c ω (-k) (-U y))) else 0) = 0 := by
  have hW0 : ∀ l : ℤ × ℤ, l.2 ≠ 0 → ∀ u, WT (c 0) ω l u = 0 := fun l hl u =>
    (WT_support (P := fun k : ℤ × ℤ => k.2 = 0) (fun k l h1 h2 => by
      have h3 : k.2 - l.2 = 0 := h2
      rw [h1, sub_zero] at h3
      exact h3) (c := c 0) (ω := ω) hsupp l hl u).1
  have he : ∀ k l : ℤ × ℤ, eS (lamK ω k) y = eS (lamK ω l) y * eS (lamK ω (k - l)) y :=
    fun k l => by
      rw [← eS_add, ← lamK_add, add_sub_cancel]
  obtain ⟨p1, s1⟩ := conv_proj (A := fun l => WT (c 0) ω l (U y)) (B := fun m => wV c ω m (U y))
    (e := fun k => eS (lamK ω k) y) he (fun l hl => hW0 l hl _) hs1 hs3
  obtain ⟨p2, s2⟩ := conv_proj (A := fun l => WT (c 0) ω (-l) (-U y))
    (B := fun m => wV c ω (-m) (-U y)) (e := fun k => eS (lamK ω k) y) he
    (fun l hl => hW0 (-l) (by rw [Prod.snd_neg]; exact neg_ne_zero.mpr hl) _) hs2 hs4
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑' l, WT (c 0) ω l (U y) * eS (lamK ω l) y := ⟨_, rfl⟩
  obtain ⟨Q', hQ'⟩ : ∃ Q, Q = ∑' l, WT (c 0) ω (-l) (-U y) * eS (lamK ω l) y := ⟨_, rfl⟩
  rw [← hQ] at p1
  rw [← hQ'] at p2
  -- the two sums of the background are equal
  have e1 : wF (c 0) ω (U y, y * I * ω.1, 0) = psi0 (U y) ^ 2 + Q := by
    unfold wF
    rw [hQ]
    congr 1
    refine tsum_congr fun l => ?_
    by_cases hl : l.2 = 0
    · rw [(eK_slow (ω := ω) hl y).1]
    · rw [hW0 l hl, zero_mul, zero_mul]
  have e2 : wF (c 0) ω (-U y, -(y * I * ω.1), 0) = psi0 (U y) ^ 2 + Q' := by
    unfold wF
    simp only
    rw [psi0_neg, hQ', ← (Equiv.neg (ℤ × ℤ)).tsum_eq]
    congr 1
    refine tsum_congr fun l => ?_
    rw [Equiv.neg_apply]
    by_cases hl : l.2 = 0
    · rw [(eK_slow (ω := ω) (l := -l) (by rw [Prod.snd_neg, hl, neg_zero]) y).2, neg_neg]
    · rw [hW0 (-l) (by rw [Prod.snd_neg]; exact neg_ne_zero.mpr hl), zero_mul, zero_mul]
  have e3 : Q' = Q := by
    have h1 := hU.sym y hy
    rw [e1, e2] at h1
    exact add_left_cancel h1
  rw [e3] at p2
  -- the terms
  obtain ⟨a, ha⟩ : ∃ a : ℤ × ℤ → ℂ, a = fun m =>
    if m.2 = 1 then wV c ω m (U y) * eS (lamK ω m) y else 0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ × ℤ → ℂ, b = fun m =>
    if m.2 = 1 then wV c ω (-m) (-U y) * eS (lamK ω m) y else 0 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℤ × ℤ → ℂ, g = fun k => if k.2 = 1 then eS (lamK ω k) y
    * ∑' l, WT (c 0) ω l (U y) * wV c ω (k - l) (U y) else 0 := ⟨_, rfl⟩
  obtain ⟨g', hg'⟩ : ∃ g : ℤ × ℤ → ℂ, g = fun k => if k.2 = 1 then eS (lamK ω k) y
    * ∑' l, WT (c 0) ω (-l) (-U y) * wV c ω (-(k - l)) (-U y) else 0 := ⟨_, rfl⟩
  have hterm : ∀ k : ℤ × ℤ, (if k.2 = 1 then eS (lamK ω k) y
      * ((I * (wF (c 0) ω (U y, y * I * ω.1, 0) / psi0 (U y) ^ 2) - I)
        * (wV c ω k (U y) - wV c ω (-k) (-U y))
          - I * (nV c ω k (U y) - nV c ω (-k) (-U y))) else 0)
      = I * Q / psi0 (U y) ^ 2 * (a k - b k) - I / psi0 (U y) ^ 2 * (g k - g' k) := by
    intro k
    have h1 : ∑' l, WT (c 0) ω (-l) (-U y) * wV c ω (-(k - l)) (-U y)
        = ∑' l, WT (c 0) ω l (-U y) * wV c ω (-k - l) (-U y) := by
      rw [← (Equiv.neg (ℤ × ℤ)).tsum_eq]
      refine tsum_congr fun l => ?_
      rw [Equiv.neg_apply, neg_neg]
      congr 2
      abel
    rw [ha, hb, hg, hg']
    simp only
    split_ifs with hk
    · unfold nV
      rw [psi0_neg, h1, e1]
      field_simp
      ring
    · ring
  have sa : Summable a := by rw [ha]; exact hs3.of_norm
  have sb : Summable b := by rw [hb]; exact hs4.of_norm
  have sg : Summable g := by rw [hg]; exact s1
  have sg' : Summable g' := by rw [hg']; exact s2
  rw [tsum_congr hterm, ((sa.sub sb).mul_left _).tsum_sub ((sg.sub sg').mul_left _),
    tsum_mul_left, tsum_mul_left, sa.tsum_sub sb, sg.tsum_sub sg']
  have q1 : ∑' k, g k = Q * ∑' k, a k := by rw [hg, ha]; exact p1
  have q2 : ∑' k, g' k = Q * ∑' k, b k := by rw [hg', hb]; exact p2
  rw [q1, q2]
  ring

theorem abs_lamK_le (ω : ℝ × ℝ) (k : ℤ × ℤ) : |lamK ω k| ≤ kabs k * (|ω.1| + |ω.2|) := by
  unfold lamK kabs
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 := abs_nonneg (k.1 : ℝ)
  have h2 := abs_nonneg (k.2 : ℝ)
  have h3 := abs_nonneg ω.1
  have h4 := abs_nonneg ω.2
  nlinarith [mul_nonneg h1 h4, mul_nonneg h2 h3]

/-- **The conservation law along the homoclinic trajectory.** For a background without fast
harmonics and an even direction `v`, the sum over `k₂ = 1` of
`e^{-λ_k y} (t_k(U(y)) + t_{-k}(-U(y)))` does not depend on `y`. -/
theorem curve_const (H : VarFam c v ω (Dloc 1 ∪ Dout 2 κ h) S S') (hκh : 0 < κ * h)
    (hsupp : ∀ k : ℤ × ℤ, k.2 ≠ 0 → c 0 k = 0) (hv : ∀ k, v (-k) = v k) (hω2 : 0 ≤ ω.2)
    (hν : |ω.1| ≤ 1 / 4) (hU : IsHomCurve (c 0) ω (Dloc 1 ∪ Dout 2 κ h) Y U) (hY : Y ≤ 2) {y₀ : ℝ}
    (hy₀ : y₀ ∈ Ioo (0 : ℝ) Y) :
    ∑' k, nC c ω U k 0 = ∑' k, nC c ω U k y₀ := by
  obtain ⟨M₁, -, hmbd'⟩ := mWeight_bounded_D one_pos one_lt_two
  have hmbd := hmbd' κ h hκh
  obtain ⟨Mb, hMb⟩ : ∃ Mb, Mb = M₁ * max 1 ((Real.sqrt 2 / (κ * h)) ^ 3) := ⟨_, rfl⟩
  rw [← hMb] at hmbd
  have H0 := H.modes 0 zero_mem_ball_one
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) Y := ⟨le_rfl, (hy₀.1.trans hy₀.2).le⟩
  have hMb0 : 0 ≤ Mb := (mWeight_nonneg _).trans (hmbd _ (hU.mem 0 h0I).1)
  have hsT := (hasSum_wt_symm H0.S's).summable
  have hsW := (hasSum_wt_symm H0.Ss).summable
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = |ω.1| + |ω.2| := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := by rw [hΛ]; positivity
  -- the bounds of the modes along the curve
  have hbT : ∀ k, ∀ y ∈ Icc (0 : ℝ) Y,
      ‖tV c ω k (U y) + tV c ω (-k) (-U y)‖ ≤ 2 * Mb * (S' k + S' (-k)) := by
    intro k y hy
    obtain ⟨m1, m2⟩ := hU.mem y hy
    refine (norm_add_le _ _).trans ?_
    have h1 := (H.bounds k m1).2.trans (mul_le_mul_of_nonneg_right (hmbd _ m1)
      (by linarith [H0.S'0 k] : 0 ≤ 2 * S' k))
    have h2 := (H.bounds (-k) m2).2.trans (mul_le_mul_of_nonneg_right (hmbd _ m2)
      (by linarith [H0.S'0 (-k)] : 0 ≤ 2 * S' (-k)))
    linarith
  have hbW : ∀ k, ∀ y ∈ Icc (0 : ℝ) Y, ‖wV c ω k (U y)‖ ≤ 2 * Mb * (S k + S (-k)) ∧
      ‖wV c ω (-k) (-U y)‖ ≤ 2 * Mb * (S k + S (-k)) := by
    intro k y hy
    obtain ⟨m1, m2⟩ := hU.mem y hy
    have h1 := (H.bounds k m1).1.trans (mul_le_mul_of_nonneg_right (hmbd _ m1)
      (by linarith [H0.S0 k] : 0 ≤ 2 * S k))
    have h2 := (H.bounds (-k) m2).1.trans (mul_le_mul_of_nonneg_right (hmbd _ m2)
      (by linarith [H0.S0 (-k)] : 0 ≤ 2 * S (-k)))
    have h3 := mul_nonneg hMb0 (H0.S0 k)
    have h4 := mul_nonneg hMb0 (H0.S0 (-k))
    constructor <;> linarith
  have hS'n : ∀ k, 0 ≤ S' k + S' (-k) := fun k => add_nonneg (H0.S'0 k) (H0.S'0 (-k))
  have hSn : ∀ k, 0 ≤ S k + S (-k) := fun k => add_nonneg (H0.S0 k) (H0.S0 (-k))
  have hyb : ∀ y ∈ Icc (0 : ℝ) Y, 0 ≤ y ∧ y ≤ 2 := fun y hy => ⟨hy.1, hy.2.trans hY⟩
  -- the terms are bounded by a summable sequence
  have hnb : ∀ k, ∀ y ∈ Icc (0 : ℝ) Y,
      ‖nC c ω U k y‖ ≤ 2 * Mb * (wtS 1 k * (S' k + S' (-k))) := by
    intro k y hy
    unfold nC
    split_ifs with hk
    · rw [norm_mul]
      obtain ⟨-, h1⟩ := norm_eS_le hk hω2 hν (hyb y hy).1 (hyb y hy).2
      calc _ ≤ wtS 1 k * (2 * Mb * (S' k + S' (-k))) :=
            mul_le_mul (h1.trans (wtS_half_le k)) (hbT k y hy) (norm_nonneg _) (wtS_pos 1 k).le
        _ = _ := by ring
    · rw [norm_zero]
      have := mul_nonneg (wtS_pos 1 k).le (hS'n k)
      positivity
  -- the derivatives of the terms
  have hdb : ∀ k, ∀ y ∈ Icc (0 : ℝ) Y, ‖(if k.2 = 1 then -lamK ω k * eS (lamK ω k) y
      * (tV c ω k (U y) + tV c ω (-k) (-U y)) + eS (lamK ω k) y
        * ((wV c ω k (U y) - wV c ω (-k) (-U y))
          * (I * (wF (c 0) ω (U y, y * I * ω.1, 0) / psi0 (U y) ^ 2))) else 0 : ℂ)‖
      ≤ 4 * Λ * Mb * (wtS 1 k * (S' k + S' (-k))) + 8 * Mb * (wtS 1 k * (S k + S (-k))) := by
    intro k y hy
    have p1 := mul_nonneg (wtS_pos 1 k).le (hS'n k)
    have p2 := mul_nonneg (wtS_pos 1 k).le (hSn k)
    split_ifs with hk
    · obtain ⟨-, h1⟩ := norm_eS_le hk hω2 hν (hyb y hy).1 (hyb y hy).2
      have h2 := abs_lamK_le ω k
      rw [← hΛ] at h2
      have h3 := wtS_half_mul k
      have h4 := hbT k y hy
      obtain ⟨h5, h6⟩ := hbW k y hy
      have h7 := (norm_sub_le (wV c ω k (U y)) (wV c ω (-k) (-U y)))
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        have h8 : |lamK ω k| * ‖eS (lamK ω k) y‖ ≤ 2 * Λ * wtS 1 k := by
          calc |lamK ω k| * ‖eS (lamK ω k) y‖ ≤ (kabs k * Λ) * wtS (1 / 2) k :=
                mul_le_mul h2 h1 (norm_nonneg _) (mul_nonneg (kabs_nonneg k) hΛ0)
            _ = Λ * (wtS (1 / 2) k * kabs k) := by ring
            _ ≤ Λ * (2 * wtS 1 k) := mul_le_mul_of_nonneg_left h3 hΛ0
            _ = _ := by ring
        calc _ ≤ (2 * Λ * wtS 1 k) * (2 * Mb * (S' k + S' (-k))) :=
              mul_le_mul h8 h4 (norm_nonneg _)
                (mul_nonneg (by positivity) (wtS_pos 1 k).le)
          _ = _ := by ring
      · rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul]
        have h9 := hU.bound y hy
        have h10 : ‖wV c ω k (U y) - wV c ω (-k) (-U y)‖ ≤ 4 * Mb * (S k + S (-k)) := by linarith
        have h11 : 0 ≤ 4 * Mb * (S k + S (-k)) := (norm_nonneg _).trans h10
        calc _ ≤ wtS 1 k * ((4 * Mb * (S k + S (-k))) * 2) :=
              mul_le_mul (h1.trans (wtS_half_le k)) (mul_le_mul h10 h9 (norm_nonneg _) h11)
                (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (wtS_pos 1 k).le
          _ = _ := by ring
    · rw [norm_zero]
      positivity
  have hψ : ∀ y ∈ Icc (0 : ℝ) Y, psi0 (U y) ≠ 0 := fun y hy =>
    div_ne_zero two_ne_zero (cosh_ne_zero_of_D zero_le_one hκh.le (hU.mem y hy).1)
  -- the summability of the four families
  have hW0 : ∀ l : ℤ × ℤ, l.2 ≠ 0 → ∀ u, WT (c 0) ω l u = 0 := fun l hl u =>
    (WT_support (P := fun k : ℤ × ℤ => k.2 = 0) (fun k l h1 h2 => by
      have h3 : k.2 - l.2 = 0 := h2
      rw [h1, sub_zero] at h3
      exact h3) (c := c 0) (ω := ω) hsupp l hl u).1
  have hslow : ∀ l : ℤ × ℤ, l.2 = 0 → ∀ y ∈ Icc (0 : ℝ) Y, ‖eS (lamK ω l) y‖ ≤ wtS 1 l := by
    intro l hl y hy
    rw [norm_eS]
    unfold wtS lamK kabs
    apply Real.exp_le_exp.mpr
    rw [hl]
    have h2 : -(l.1 * ω.1 * y) ≤ |(l.1 : ℝ)| * (1 / 4) * 2 := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hy.1]
      have h5 := (hyb y hy).2
      have h6 : 0 ≤ y := hy.1
      gcongr
    have h3 := abs_nonneg (l.1 : ℝ)
    simp only [Int.cast_zero, zero_mul, add_zero, abs_zero, one_mul]
    linarith
  have hsum := fun (y : ℝ) (hy : y ∈ Icc (0 : ℝ) Y) => by
    obtain ⟨m1, m2⟩ := hU.mem y hy
    have hs1 : Summable fun l => ‖WT (c 0) ω l (U y) * eS (lamK ω l) y‖ := by
      refine (H0.Ss.mul_left Mb).of_nonneg_of_le (fun _ => norm_nonneg _) fun l => ?_
      by_cases hl : l.2 = 0
      · rw [norm_mul]
        calc _ ≤ (Mb * S l) * wtS 1 l := mul_le_mul ((H0.bW l _ m1).trans
              (mul_le_mul_of_nonneg_right (hmbd _ m1) (H0.S0 l))) (hslow l hl y hy)
                (norm_nonneg _) (mul_nonneg hMb0 (H0.S0 l))
          _ = _ := by ring
      · rw [hW0 l hl, zero_mul, norm_zero]
        exact mul_nonneg hMb0 (mul_nonneg (wtS_pos 1 l).le (H0.S0 l))
    have hs2 : Summable fun l => ‖WT (c 0) ω (-l) (-U y) * eS (lamK ω l) y‖ := by
      refine (hsW.mul_left Mb).of_nonneg_of_le (fun _ => norm_nonneg _) fun l => ?_
      by_cases hl : l.2 = 0
      · rw [norm_mul]
        have h1 := H0.S0 l
        calc _ ≤ (Mb * S (-l)) * wtS 1 l := mul_le_mul ((H0.bW (-l) _ m2).trans
              (mul_le_mul_of_nonneg_right (hmbd _ m2) (H0.S0 (-l)))) (hslow l hl y hy)
                (norm_nonneg _) (mul_nonneg hMb0 (H0.S0 (-l)))
          _ ≤ (Mb * (S l + S (-l))) * wtS 1 l :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hMb0)
                (wtS_pos 1 l).le
          _ = _ := by ring
      · rw [hW0 (-l) (by rw [Prod.snd_neg]; exact neg_ne_zero.mpr hl), zero_mul, norm_zero]
        exact mul_nonneg hMb0 (mul_nonneg (wtS_pos 1 l).le (hSn l))
    have key : ∀ f : ℤ × ℤ → ℂ, (∀ m, ‖f m‖ ≤ 2 * Mb * (S m + S (-m))) →
        Summable fun m : ℤ × ℤ => ‖if m.2 = 1 then f m * eS (lamK ω m) y else 0‖ := by
      intro f hf
      refine (hsW.mul_left (2 * Mb)).of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_
      split_ifs with hm
      · rw [norm_mul]
        obtain ⟨-, h1⟩ := norm_eS_le hm hω2 hν (hyb y hy).1 (hyb y hy).2
        calc _ ≤ (2 * Mb * (S m + S (-m))) * wtS 1 m := mul_le_mul (hf m)
              (h1.trans (wtS_half_le m)) (norm_nonneg _) ((norm_nonneg _).trans (hf m))
          _ = _ := by ring
      · rw [norm_zero]
        have := mul_nonneg (wtS_pos 1 m).le (hSn m)
        positivity
    exact (⟨hs1, hs2, key _ fun m => (hbW m y hy).1, key _ fun m => (hbW m y hy).2⟩ :
      (Summable fun l => ‖WT (c 0) ω l (U y) * eS (lamK ω l) y‖) ∧
      (Summable fun l => ‖WT (c 0) ω (-l) (-U y) * eS (lamK ω l) y‖) ∧
      (Summable fun m : ℤ × ℤ => ‖if m.2 = 1 then wV c ω m (U y) * eS (lamK ω m) y else 0‖) ∧
      Summable fun m : ℤ × ℤ => ‖if m.2 = 1 then wV c ω (-m) (-U y) * eS (lamK ω m) y else 0‖)
  -- the derivative of the sum
  have hsb : Summable fun k => 2 * Mb * (wtS 1 k * (S' k + S' (-k))) := hsT.mul_left _
  have hsd : Summable fun k => 4 * Λ * Mb * (wtS 1 k * (S' k + S' (-k)))
      + 8 * Mb * (wtS 1 k * (S k + S (-k))) := (hsT.mul_left _).add (hsW.mul_left _)
  have hzero : ∀ y ∈ Ioo (0 : ℝ) Y, HasDerivAt (fun y => ∑' k, nC c ω U k y) 0 y := by
    intro y hy
    have hyI := Ioo_subset_Icc_self hy
    have h1 := hasDerivAt_tsum_of_isPreconnected hsd isOpen_Ioo isPreconnected_Ioo
      (fun k x hx => (nC_deriv H hκh hv hU k (Ioo_subset_Icc_self hx)).1)
      (fun k x hx => hdb k x (Ioo_subset_Icc_self hx)) hy
      (Summable.of_norm_bounded hsb fun k => hnb k y hyI) hy
    refine h1.congr_deriv ?_
    rw [tsum_congr fun k => (nC_deriv H hκh hv hU k hyI).2]
    obtain ⟨a1, a2, a3, a4⟩ := hsum y hyI
    exact nC_deriv_sum hsupp hU hyI (hψ y hyI) a1 a2 a3 a4
  have hcont : ContinuousOn (fun y => ∑' k, nC c ω U k y) (Icc 0 Y) :=
    continuousOn_tsum (fun k y hy =>
      (nC_deriv H hκh hv hU k hy).1.continuousAt.continuousWithinAt) hsb fun k y hy => hnb k y hy
  -- the sum is constant
  have hY0 : 0 < Y := hy₀.1.trans hy₀.2
  have hconst : ∀ x ∈ Ioo (0 : ℝ) y₀, ∑' k, nC c ω U k x = ∑' k, nC c ω U k y₀ := by
    intro x hx
    have hsub : Icc x y₀ ⊆ Ioo 0 Y := fun t ht => ⟨hx.1.trans_le ht.1, ht.2.trans_lt hy₀.2⟩
    have h1 := (convex_Icc x y₀).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      (fun t ht => (hzero t (hsub ht)).hasDerivWithinAt) (fun _ _ => by rw [norm_zero])
      (left_mem_Icc.mpr hx.2.le) (right_mem_Icc.mpr hx.2.le)
    rw [zero_mul] at h1
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp h1)).symm
  have h1 : Tendsto (fun y => ∑' k, nC c ω U k y) (𝓝[>] 0) (𝓝 (∑' k, nC c ω U k 0)) := by
    have h2 := (hcont 0 h0I).mono (Ioo_subset_Icc_self : Ioo (0 : ℝ) Y ⊆ Icc 0 Y)
    rwa [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsGT hY0] at h2
  have h2 : Tendsto (fun y => ∑' k, nC c ω U k y) (𝓝[>] 0) (𝓝 (∑' k, nC c ω U k y₀)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hy₀.1] with x hx
    exact (hconst x hx).symm
  exact tendsto_nhds_unique h1 h2

end

end Two

end Separatrix.Dynamics
