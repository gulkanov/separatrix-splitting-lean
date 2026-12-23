module

public import Separatrix.Dynamics.CylSlowA

/-!
# S1, part b. The iterations in a weight that depends on the harmonic

The fixed point `W = w₀ - B[N(W)]` for a profile whose slow part has size `s`. The slow harmonics
(`k₂ = 0`) are estimated in the weight `m_s = |ψ₀|²(s + h(1 + |tanh u|))`, the fast ones in the
weight `h m = h|ψ₀|²(1 + |tanh u|)`, by one induction on the iterations with the same majorants.

* `s1_sqM_le_eM`: the majorants of the iterations are at most the majorant of the limit.
* `s1_itT_weights`: the iterations in weights `m_k(u)` with `|q| m_l m_{k-l} ≤ c m_k`.
* `s1mSF`, `s1_mSF_mul`: the weights of the harmonics and this inequality for them.
* `s1_w0T_le`: the first approximation in these weights.
* `s1_ops`, `s1_ops_bounds`: the hypotheses of the fixed point theorem for the operators `B_λ` in
  the weight `m_s`: `|B_λ[f]| ≤ C_B m_s S`, `m_s/(2|ψ₀|²) ≤ (s + C₃/κ)/2`.
* `s1_fix`: **the fixed point `W = fixT ω w₀` in the weights of the harmonics**, with a majorant
  independent of `w₀`, and its holomorphic dependence on a parameter.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics.Cyl

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-! ## The majorants of the iterations -/

/-- `s^{(n+1)} = s^{(n)} + d^{(n)}` for the majorants of the iterations and of their differences. -/
theorem s1_sqM_succ {σ CB c : ℝ} {s₀ : ℤ × ℤ → ℝ} (hσ : 0 ≤ σ)
    (h1 : ∀ n k, 0 ≤ Two.sqM CB c s₀ n k)
    (h2 : ∀ n, Summable fun k => Two.wtS σ k * Two.sqM CB c s₀ n k)
    (h3 : ∀ n k, 0 ≤ Two.dqM CB c s₀ n k)
    (h4 : ∀ n, Summable fun k => Two.wtS σ k * Two.dqM CB c s₀ n k) (n : ℕ) :
    ∀ k, Two.sqM CB c s₀ (n + 1) k = Two.sqM CB c s₀ n k + Two.dqM CB c s₀ n k := by
  induction n with
  | zero =>
    intro k
    change s₀ k + CB * (c * ∑' _ : ℤ × ℤ, (0 : ℝ) * 0) = 0 + s₀ k
    simp
  | succ n ih =>
    intro k
    have c1 := (Two.weighted_conv_le hσ (h3 n) (h1 (n + 1)) (h4 n) (h2 (n + 1))).1 k
    have c2 := (Two.weighted_conv_le hσ (h1 n) (h3 n) (h2 n) (h4 n)).1 k
    have c3 := (Two.weighted_conv_le hσ (h1 n) (h1 n) (h2 n) (h2 n)).1 k
    have e : Two.convS (Two.sqM CB c s₀ (n + 1)) (Two.sqM CB c s₀ (n + 1)) k
        = Two.convS (Two.sqM CB c s₀ n) (Two.sqM CB c s₀ n) k
          + (Two.convS (Two.dqM CB c s₀ n) (Two.sqM CB c s₀ (n + 1)) k
            + Two.convS (Two.sqM CB c s₀ n) (Two.dqM CB c s₀ n) k) := by
      unfold Two.convS
      rw [← c1.tsum_add c2, ← c3.tsum_add (c1.add c2)]
      refine tsum_congr fun l => ?_
      rw [ih l, ih (k - l)]
      ring
    change s₀ k + CB * (c * Two.convS (Two.sqM CB c s₀ (n + 1)) (Two.sqM CB c s₀ (n + 1)) k)
      = s₀ k + CB * (c * Two.convS (Two.sqM CB c s₀ n) (Two.sqM CB c s₀ n) k)
        + CB * (c * Two.convS (Two.dqM CB c s₀ n) (Two.sqM CB c s₀ (n + 1)) k
          + c * Two.convS (Two.sqM CB c s₀ n) (Two.dqM CB c s₀ n) k)
    rw [e]
    ring

/-- The majorants of the iterations are at most the majorant of the limit. -/
theorem s1_sqM_le_eM {σ CB c : ℝ} {s₀ : ℤ × ℤ → ℝ} (hσ : 0 ≤ σ)
    (h1 : ∀ n k, 0 ≤ Two.sqM CB c s₀ n k)
    (h2 : ∀ n, Summable fun k => Two.wtS σ k * Two.sqM CB c s₀ n k)
    (h3 : ∀ n k, 0 ≤ Two.dqM CB c s₀ n k)
    (h4 : ∀ n, Summable fun k => Two.wtS σ k * Two.dqM CB c s₀ n k)
    (h5 : ∀ k, Summable fun j => Two.dqM CB c s₀ (0 + j) k) (n : ℕ) (k : ℤ × ℤ) :
    Two.sqM CB c s₀ n k ≤ Two.eM CB c s₀ 0 k := by
  have e : ∀ n, Two.sqM CB c s₀ n k = ∑ j ∈ Finset.range n, Two.dqM CB c s₀ (0 + j) k := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [s1_sqM_succ hσ h1 h2 h3 h4 n k, ih, Finset.sum_range_succ, Nat.zero_add]
  rw [e n]
  exact (h5 k).sum_le_tsum _ fun j _ => h3 _ k

/-! ## The iterations with a weight that depends on the harmonic -/

/-- **The iterations in a weight `m_k(u)` that depends on the harmonic `k`**: if
`|q| m_l m_{k-l} ≤ c m_k` for all `k, l`, the operators `B_k` are bounded in `m_k` by the constant
`C_B` and `|w₀,k| ≤ m_k s₀,k`, then the iterations are bounded in `m_k` by the same majorants as in
the weight `m`. -/
theorem s1_itT_weights {D : Set ℂ} {m : ℂ → ℝ} {mF : ℤ × ℤ → ℂ → ℝ} {σ CB c Mb : ℝ}
    {Bop : ℤ × ℤ → (ℂ → ℂ) → ℂ → ℂ} {q : ℂ → ℂ} {w₀ : ℤ × ℤ → ℂ → ℂ} {s₀ : ℤ × ℤ → ℝ}
    (hσ : 0 ≤ σ) (hD : IsOpen D) (hm : ∀ u, 0 ≤ m u) (hmb : ∀ u ∈ D, m u ≤ Mb) (hc : 0 ≤ c)
    (hq : DifferentiableOn ℂ q D) (hqm : ∀ u ∈ D, ‖q u‖ * m u ≤ c)
    (hdom : ∀ n, Two.Dom D m σ (Two.itT Bop q w₀ n) (Two.sqM CB c s₀ n))
    (hmF : ∀ k u, 0 ≤ mF k u)
    (hqF : ∀ k l, ∀ u ∈ D, ‖q u‖ * (mF l u * mF (k - l) u) ≤ c * mF k u)
    (hBF : ∀ (k : ℤ × ℤ) (f : ℂ → ℂ) (S : ℝ), 0 ≤ S → DifferentiableOn ℂ f D →
      (∀ u ∈ D, ‖f u‖ ≤ mF k u * S) → ∀ u ∈ D, ‖Bop k f u‖ ≤ mF k u * (CB * S))
    (h₀F : ∀ k, ∀ u ∈ D, ‖w₀ k u‖ ≤ mF k u * s₀ k) (n : ℕ) :
    ∀ k, ∀ u ∈ D, ‖Two.itT Bop q w₀ n k u‖ ≤ mF k u * Two.sqM CB c s₀ n k := by
  induction n with
  | zero =>
    intro k u _
    change ‖(0 : ℂ)‖ ≤ mF k u * 0
    simp
  | succ n ih =>
    intro k u hu
    have hd := hdom n
    have hcv := (Two.weighted_conv_le hσ hd.nonneg hd.nonneg hd.summ hd.summ).1 k
    have hcv0 : 0 ≤ Two.convS (Two.sqM CB c s₀ n) (Two.sqM CB c s₀ n) k :=
      tsum_nonneg fun l => mul_nonneg (hd.nonneg l) (hd.nonneg (k - l))
    have hbil : ∀ v ∈ D, ‖Two.bil q (Two.itT Bop q w₀ n) (Two.itT Bop q w₀ n) k v‖
        ≤ mF k v * (c * Two.convS (Two.sqM CB c s₀ n) (Two.sqM CB c s₀ n) k) := by
      intro v hv
      unfold Two.bil
      rw [← tsum_mul_left]
      have e : mF k v * (c * Two.convS (Two.sqM CB c s₀ n) (Two.sqM CB c s₀ n) k)
          = ∑' l, c * mF k v * (Two.sqM CB c s₀ n l * Two.sqM CB c s₀ n (k - l)) := by
        rw [tsum_mul_left]
        unfold Two.convS
        ring
      rw [e]
      refine tsum_of_norm_bounded (hcv.mul_left _).hasSum fun l => ?_
      rw [norm_mul, norm_mul]
      have a1 := ih l v hv
      have a2 := ih (k - l) v hv
      have a3 := hmF l v
      have a4 := hmF (k - l) v
      have a5 := hd.nonneg l
      have a6 := hd.nonneg (k - l)
      calc ‖q v‖ * (‖Two.itT Bop q w₀ n l v‖ * ‖Two.itT Bop q w₀ n (k - l) v‖)
          ≤ ‖q v‖ * ((mF l v * Two.sqM CB c s₀ n l) * (mF (k - l) v * Two.sqM CB c s₀ n (k - l))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul a1 a2 (norm_nonneg _) (mul_nonneg a3 a5))
              (norm_nonneg _)
        _ = ‖q v‖ * (mF l v * mF (k - l) v)
            * (Two.sqM CB c s₀ n l * Two.sqM CB c s₀ n (k - l)) := by ring
        _ ≤ c * mF k v * (Two.sqM CB c s₀ n l * Two.sqM CB c s₀ n (k - l)) :=
            mul_le_mul_of_nonneg_right (hqF k l v hv) (mul_nonneg a5 a6)
    have hhol := (Two.Dom.of_bil hσ hD hm hmb hc hq hqm hd hd).holo k
    have h1 := hBF k _ _ (mul_nonneg hc hcv0) hhol hbil u hu
    change ‖w₀ k u - Bop k (Two.bil q (Two.itT Bop q w₀ n) (Two.itT Bop q w₀ n) k) u‖
      ≤ mF k u * (s₀ k + CB * (c * Two.convS (Two.sqM CB c s₀ n) (Two.sqM CB c s₀ n) k))
    rw [mul_add]
    exact (norm_sub_le _ _).trans (add_le_add (h₀F k u hu) h1)

/-! ## The weights of the harmonics -/

/-- The weight of the harmonic `k`: `m_s` for the slow harmonics (`k₂ = 0`), `m_0 = h m` for the
fast ones. -/
def s1mSF (s h : ℝ) (k : ℤ × ℤ) (u : ℂ) : ℝ := s1mS (if k.2 = 0 then s else 0) h u

theorem s1mSF_slow (s h : ℝ) {k : ℤ × ℤ} (hk : k.2 = 0) (u : ℂ) : s1mSF s h k u = s1mS s h u := by
  unfold s1mSF
  rw [ite_eq_left hk]

theorem s1mSF_fast (s h : ℝ) {k : ℤ × ℤ} (hk : k.2 ≠ 0) (u : ℂ) :
    s1mSF s h k u = h * mWeight u := by
  unfold s1mSF
  rw [ite_eq_right hk, s1mS_eq, zero_mul, zero_add]

theorem s1mSF_nonneg {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) (k : ℤ × ℤ) (u : ℂ) :
    0 ≤ s1mSF s h k u := by
  unfold s1mSF
  split_ifs
  · exact s1mS_nonneg hs hh u
  · exact s1mS_nonneg le_rfl hh u

theorem s1mSF_le_s1mS {s h : ℝ} (hs : 0 ≤ s) (k : ℤ × ℤ) (u : ℂ) : s1mSF s h k u ≤ s1mS s h u := by
  unfold s1mSF
  split_ifs
  · exact le_rfl
  · rw [s1mS_eq, s1mS_eq]
    have : 0 ≤ s * ‖psi0 u‖ ^ 2 := by positivity
    linarith

/-- `m_s ≤ (s + h) m`. -/
theorem s1mS_le_mWeight {s h : ℝ} (hs : 0 ≤ s) (u : ℂ) : s1mS s h u ≤ (s + h) * mWeight u := by
  rw [s1mS_eq]
  have h1 : ‖psi0 u‖ ^ 2 ≤ mWeight u := by
    unfold mWeight
    exact le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg (Complex.tanh u)])
  have := mul_le_mul_of_nonneg_left h1 hs
  linarith

/-- **`|q| m_l m_{k-l} ≤ c m_k`** if `|q| m_s ≤ c`: every pair `l, k - l` with `k₂ ≠ 0` contains a
fast harmonic. -/
theorem s1_mSF_mul {s h c q : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) (hq : 0 ≤ q) {u : ℂ}
    (hc : q * s1mS s h u ≤ c) (k l : ℤ × ℤ) :
    q * (s1mSF s h l u * s1mSF s h (k - l) u) ≤ c * s1mSF s h k u := by
  have a0 := s1mS_nonneg hs hh u
  have a1 := s1mSF_nonneg hs hh l u
  have a2 := s1mSF_nonneg hs hh (k - l) u
  have b1 := s1mSF_le_s1mS (h := h) hs l u
  have b2 := s1mSF_le_s1mS (h := h) hs (k - l) u
  have hk0 := s1mSF_nonneg hs hh k u
  -- it is enough to bound the product by `m_s m_k`
  have key : s1mSF s h l u * s1mSF s h (k - l) u ≤ s1mS s h u * s1mSF s h k u := by
    by_cases hk : k.2 = 0
    · rw [s1mSF_slow s h hk]
      exact mul_le_mul b1 b2 a2 a0
    · by_cases hl : l.2 = 0
      · have hkl : (k - l).2 ≠ 0 := by
          rw [Prod.snd_sub, hl, sub_zero]
          exact hk
        rw [s1mSF_fast s h hkl, s1mSF_fast s h hk]
        exact mul_le_mul_of_nonneg_right b1 (mul_nonneg hh (Two.mWeight_nonneg u))
      · rw [s1mSF_fast s h hl, s1mSF_fast s h hk, mul_comm]
        exact mul_le_mul_of_nonneg_right b2 (mul_nonneg hh (Two.mWeight_nonneg u))
  calc q * (s1mSF s h l u * s1mSF s h (k - l) u) ≤ q * (s1mS s h u * s1mSF s h k u) :=
        mul_le_mul_of_nonneg_left key hq
    _ = q * s1mS s h u * s1mSF s h k u := by ring
    _ ≤ c * s1mSF s h k u := mul_le_mul_of_nonneg_right hc hk0

/-! ## The first approximation -/

/-- **The first approximation in the weights of the harmonics**: if `|c_k| ≤ s a_k` for `k₂ = 0`,
`|c_k| ≤ a_k` for `k₂ ≠ 0`, and `|λ_k| ≥ 1/(2h)` for the fast harmonics with `a_k ≠ 0`, then
`|B_λ[c_kψ₀²/2]| ≤ C m_k a_k`. -/
theorem s1_w0T_le {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ κ h s : ℝ, 0 < h → 0 < κ * h → 0 ≤ s → ∀ (ω : ℝ × ℝ) (c : ℤ × ℤ → ℂ)
      (a : ℤ × ℤ → ℝ), (∀ k, 0 ≤ a k) → (∀ k : ℤ × ℤ, k.2 = 0 → ‖c k‖ ≤ s * a k) →
      (∀ k : ℤ × ℤ, k.2 ≠ 0 → ‖c k‖ ≤ a k) →
      (∀ k : ℤ × ℤ, k.2 ≠ 0 → a k ≠ 0 → 1 ≤ 2 * (|lamK ω k| * h)) →
      ∀ k, DifferentiableOn ℂ (Two.w0T c ω k) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) ∧
        ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖Two.w0T c ω k u‖ ≤ s1mSF s h k u * (C * a k) := by
  obtain ⟨C₁, hC₁, h1⟩ := Blam_psi hϱ1 hϱ
  obtain ⟨C₂, hC₂, h2⟩ := Two.Blam_AC_bounds hϱ1 hϱ
  refine ⟨C₁ + 2 * C₂, by positivity, ?_⟩
  intro κ h s hh hκh hs ω c a ha0 hslow hfast hlam k
  have e : Two.w0T c ω k = fun u => c k * Blam (lamK ω k) (AC 1) u := by
    funext u
    unfold Two.w0T
    rw [Two.AC_eq_mul, Blam_const_mul]
  obtain ⟨hd, hb⟩ := h2 κ h hκh (lamK ω k)
  refine ⟨by rw [e]; exact hd.const_mul _, fun u hu => ?_⟩
  have hm0 := Two.mWeight_nonneg u
  have hak := ha0 k
  rw [e, norm_mul]
  obtain ⟨X, hX⟩ : ∃ X, X = ‖Blam (lamK ω k) (AC 1) u‖ := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := hX ▸ norm_nonneg _
  rw [← hX]
  by_cases hk : k.2 = 0
  · have b1 := h1 κ h hκh (lamK ω k) (AC 1) 1 zero_le_one (fun v _ => by
      unfold AC
      rw [one_mul, norm_div, norm_pow, Complex.norm_ofNat, mul_one]
      have : 0 ≤ ‖psi0 v‖ ^ 2 := by positivity
      linarith) u hu
    rw [← hX, mul_one] at b1
    rw [s1mSF_slow s h hk, s1mS_eq]
    calc ‖c k‖ * X ≤ (s * a k) * (‖psi0 u‖ ^ 2 * C₁) :=
          mul_le_mul (hslow k hk) b1 hX0 (by positivity)
      _ = s * ‖psi0 u‖ ^ 2 * (C₁ * a k) := by ring
      _ ≤ (s * ‖psi0 u‖ ^ 2 + h * mWeight u) * ((C₁ + 2 * C₂) * a k) := by
          have : 0 ≤ h * mWeight u := mul_nonneg hh.le hm0
          gcongr
          · linarith
          · linarith
  · rw [s1mSF_fast s h hk]
    by_cases hz : a k = 0
    · have : ‖c k‖ ≤ 0 := hz ▸ hfast k hk
      have h0 : ‖c k‖ = 0 := le_antisymm this (norm_nonneg _)
      rw [h0, hz]
      simp
    · have b2 := (hb u hu).2
      rw [← hX] at b2
      have b3 : X ≤ 2 * h * (C₂ * mWeight u) := by
        calc X = 1 * X := (one_mul X).symm
          _ ≤ 2 * (|lamK ω k| * h) * X := mul_le_mul_of_nonneg_right (hlam k hk hz) hX0
          _ = 2 * h * (|lamK ω k| * X) := by ring
          _ ≤ 2 * h * (C₂ * mWeight u) := mul_le_mul_of_nonneg_left b2 (by positivity)
      calc ‖c k‖ * X ≤ a k * (2 * h * (C₂ * mWeight u)) := mul_le_mul (hfast k hk) b3 hX0 hak
        _ = h * mWeight u * (2 * C₂ * a k) := by ring
        _ ≤ h * mWeight u * ((C₁ + 2 * C₂) * a k) := by
            have : 0 ≤ h * mWeight u := mul_nonneg hh.le hm0
            gcongr
            linarith

/-! ## The fixed point -/

/-- The hypotheses of the fixed point theorem for the operators `B_λ` in the weight `m_s`:
linearity, dependence on the values on `D`, holomorphy in a parameter. -/
theorem s1_ops {ϱ₁ ϱ₂ κ h s : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) (hh : 0 < h) (hκh : 0 < κ * h)
    (hs : 0 ≤ s) (ω : ℝ × ℝ) :
    (∀ (k : ℤ × ℤ) (f g : ℂ → ℂ) (S S' : ℝ), 0 ≤ S → 0 ≤ S' →
      DifferentiableOn ℂ f (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) →
      DifferentiableOn ℂ g (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) →
      (∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖f u‖ ≤ s1mS s h u * S) →
      (∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖g u‖ ≤ s1mS s h u * S') →
      ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, Blam (lamK ω k) f u - Blam (lamK ω k) g u
        = Blam (lamK ω k) (fun v => f v - g v) u) ∧
    (∀ (k : ℤ × ℤ) (f g : ℂ → ℂ), (∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, f v = g v) →
      ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, Blam (lamK ω k) f u = Blam (lamK ω k) g u) ∧
    ∀ Z : Set ℂ, IsOpen Z → ∀ (k : ℤ × ℤ) (F : ℂ → ℂ → ℂ) (S : ℝ), 0 ≤ S →
      (∀ z ∈ Z, DifferentiableOn ℂ (F z) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h)) →
      (∀ z ∈ Z, ∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖F z v‖ ≤ s1mS s h v * S) →
      (∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, DifferentiableOn ℂ (fun z => F z v) Z) →
      ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, DifferentiableOn ℂ (fun z => Glam (lamK ω k) (F z) u) Z ∧
        DifferentiableOn ℂ (fun z => Blam (lamK ω k) (F z) u) Z := by
  -- from the weight `m_s` to the weight `m`
  have hw : ∀ (f : ℂ → ℂ) (S : ℝ), 0 ≤ S → (∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖f u‖ ≤ s1mS s h u * S) →
      ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖f u‖ ≤ mWeight u * ((s + h) * S) := by
    intro f S hS hf u hu
    refine (hf u hu).trans ((mul_le_mul_of_nonneg_right (s1mS_le_mWeight hs u) hS).trans ?_)
    exact le_of_eq (by ring)
  refine ⟨?_, fun k f g hfg u hu => Blam_congr hϱ (lamK ω k) hfg hu, ?_⟩
  · intro k f g S S' hS hS' hf hg hfb hgb u hu
    unfold Blam
    rw [Glam_sub hϱ1 hϱ hκh (lamK ω k) (by positivity : 0 ≤ (s + h) * S)
      (by positivity : 0 ≤ (s + h) * S') hf hg (hw f S hS hfb) (hw g S' hS' hgb) hu]
    ring
  · intro Z hZ k F S hS hF hFb hFz u hu
    have h1 := Glam_holo_param hϱ1 hϱ hκh hZ (lamK ω k) F ((s + h) * S) (by positivity) hF
      (fun z hz => hw (F z) S hS (hFb z hz)) hFz hu
    exact ⟨h1, (hFz u hu).sub ((differentiableOn_const _).mul h1)⟩

/-- The bounds of `q = 1/(2ψ₀²)` and of `B_λ` in the weights `m_s`, `m_k`. -/
theorem s1_ops_bounds {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ CB C₃ : ℝ, 1 ≤ CB ∧ 0 < C₃ ∧ ∀ κ h s : ℝ, 0 < h → 0 < κ → κ * h ≤ 1 → 0 ≤ s →
      DifferentiableOn ℂ (fun v => (2 * psi0 v ^ 2)⁻¹) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) ∧
      (∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖(2 * psi0 v ^ 2)⁻¹‖ * s1mS s h v ≤ (s + C₃ / κ) / 2) ∧
      ∀ (lam : ℝ) (f : ℂ → ℂ) (S : ℝ), 0 ≤ S → DifferentiableOn ℂ f (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) →
        (∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖f u‖ ≤ s1mS s h u * S) →
        DifferentiableOn ℂ (Blam lam f) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) ∧
          ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖Blam lam f u‖ ≤ s1mS s h u * (CB * S) := by
  obtain ⟨CP, hCP, hB⟩ := Blam_props hϱ1 hϱ
  obtain ⟨C₃, hC₃, hm3⟩ := weight_m3 hϱ1 hϱ
  obtain ⟨C, hC, hray⟩ := s1_mS_ray hϱ1 hϱ
  refine ⟨1 + 4 * C, C₃, by linarith, hC₃, ?_⟩
  intro κ h s hh hκ hκh1 hs
  have hκh : 0 < κ * h := mul_pos hκ hh
  have hψ : ∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, 2 * psi0 v ^ 2 ≠ 0 := fun v hv =>
    mul_ne_zero two_ne_zero (pow_ne_zero 2 (div_ne_zero two_ne_zero
      (cosh_ne_zero_of_D hϱ1.le hκh.le hv)))
  refine ⟨fun v hv => ((((psi0_differentiableOn hϱ1 hκh.le) v hv).pow 2).const_mul 2).inv
    (hψ v hv), fun v hv => ?_, fun lam f S hS hf hfb => ⟨?_, fun u hu => ?_⟩⟩
  · have h2 := hm3 κ h hκh hκh1 v hv
    have hψ0 : psi0 v ≠ 0 := by
      intro h0
      apply hψ v hv
      rw [h0]
      ring
    have hn : ‖psi0 v‖ ≠ 0 := norm_ne_zero_iff.mpr hψ0
    have e : ‖(2 * psi0 v ^ 2)⁻¹‖ * s1mS s h v = (s + h * (1 + ‖Complex.tanh v‖)) / 2 := by
      rw [norm_inv, norm_mul, norm_pow, Complex.norm_ofNat]
      unfold s1mS
      field_simp
    rw [e]
    have h3 : h * (1 + ‖Complex.tanh v‖) ≤ C₃ / κ := by
      calc h * (1 + ‖Complex.tanh v‖) ≤ h * (C₃ / (κ * h)) := mul_le_mul_of_nonneg_left h2 hh.le
        _ = C₃ / κ := by field_simp
    linarith
  · refine (hB κ h hκh lam f ((s + h) * S) (by positivity) hf fun u hu => ?_).1
    refine (hfb u hu).trans ((mul_le_mul_of_nonneg_right (s1mS_le_mWeight hs u) hS).trans ?_)
    exact le_of_eq (by ring)
  · exact (s1_Glam_weight hϱ (fun u => s1mS_nonneg hs hh.le u) hC (hray κ h hκh s h hs hh.le) lam hS
      hfb hu).2

/-- **The fixed point in the weights of the harmonics.** If `|w₀,k| ≤ m_k s₀,k` with
`‖s₀‖ ≤ ρ/2`, `C_B (s + C₃/κ) ρ ≤ 1/4`, then `W = fixT ω w₀` satisfies `|W_k| ≤ m_k S_k` with
`‖S‖ ≤ 2‖s₀‖` and `W = w₀ - B[N(W)]`; the majorant `S` depends only on `s₀` and the constants.
`W` is holomorphic in a parameter if `w₀` is. -/
theorem s1_fix {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ CB C₃ : ℝ, 1 ≤ CB ∧ 0 < C₃ ∧ ∀ κ h s ρ σ : ℝ, 0 < h → 0 < κ → κ * h ≤ 1 → 0 ≤ s → 0 ≤ ρ →
      0 ≤ σ → CB * ((s + C₃ / κ) / 2) * ρ ≤ 1 / 8 → ∀ (ω : ℝ × ℝ) (s₀ : ℤ × ℤ → ℝ),
      (∀ k, 0 ≤ s₀ k) → (Summable fun k => Two.wtS σ k * s₀ k) → Two.nrmS σ s₀ ≤ ρ / 2 →
      ∃ S : ℤ × ℤ → ℝ, Two.nrmS σ S ≤ 2 * Two.nrmS σ s₀ ∧
        (∀ w₀ : ℤ × ℤ → ℂ → ℂ, (∀ k, DifferentiableOn ℂ (w₀ k) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h)) →
          (∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖w₀ k u‖ ≤ s1mSF s h k u * s₀ k) →
          Two.Dom (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) (s1mS s h) σ (Two.fixT ω w₀) S ∧
          (∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖Two.fixT ω w₀ k u‖ ≤ s1mSF s h k u * S k) ∧
          ∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, Two.fixT ω w₀ k u = w₀ k u - Blam (lamK ω k)
            (fun v => (∑' l, Two.fixT ω w₀ l v * Two.fixT ω w₀ (k - l) v) / (2 * psi0 v ^ 2)) u) ∧
        ∀ Z : Set ℂ, IsOpen Z → ∀ w₀ : ℂ → ℤ × ℤ → ℂ → ℂ,
          (∀ z ∈ Z, ∀ k, DifferentiableOn ℂ (w₀ z k) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h)) →
          (∀ z ∈ Z, ∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖w₀ z k u‖ ≤ s1mSF s h k u * s₀ k) →
          (∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, DifferentiableOn ℂ (fun z => w₀ z k u) Z) →
          ∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h,
            DifferentiableOn ℂ (fun z => Two.fixT ω (w₀ z) k u) Z := by
  obtain ⟨CB, C₃, hCB, hC₃, hops⟩ := s1_ops_bounds hϱ1 hϱ
  obtain ⟨M₁, hM₁, hmbd⟩ := mWeight_bounded_D hϱ1 hϱ
  refine ⟨CB, C₃, hCB, hC₃, ?_⟩
  intro κ h s ρ σ hh hκ hκh1 hs hρ hσ hsmall ω s₀ hs₀0 hs₀s hs₀
  have hκh : 0 < κ * h := mul_pos hκ hh
  have hCB0 : 0 ≤ CB := by linarith
  obtain ⟨hq, hqm, hB⟩ := hops κ h s hh hκ hκh1 hs
  obtain ⟨hB2, hB3, hB4⟩ := s1_ops hϱ1 hϱ hh hκh hs ω
  have hm : ∀ u, 0 ≤ s1mS s h u := s1mS_nonneg hs hh.le
  have hmb : ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, s1mS s h u
      ≤ (s + h) * (M₁ * max 1 ((Real.sqrt 2 / (κ * h)) ^ 3)) := fun u hu =>
    (s1mS_le_mWeight hs u).trans (mul_le_mul_of_nonneg_left (hmbd κ h hκh u hu) (by positivity))
  obtain ⟨c, hc⟩ : ∃ c, c = (s + C₃ / κ) / 2 := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  rw [← hc] at hsmall hqm
  have hB1 : ∀ (k : ℤ × ℤ) (f : ℂ → ℂ) (S : ℝ), 0 ≤ S →
      DifferentiableOn ℂ f (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) →
      (∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖f u‖ ≤ s1mS s h u * S) →
      DifferentiableOn ℂ (Blam (lamK ω k) f) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) ∧
        ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖Blam (lamK ω k) f u‖ ≤ s1mS s h u * (CB * S) :=
    fun k f S hS hf hfb => hB (lamK ω k) f S hS hf hfb
  have hBF : ∀ (k : ℤ × ℤ) (f : ℂ → ℂ) (S : ℝ), 0 ≤ S →
      DifferentiableOn ℂ f (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) →
      (∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖f u‖ ≤ s1mSF s h k u * S) →
      ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖Blam (lamK ω k) f u‖ ≤ s1mSF s h k u * (CB * S) := by
    intro k f S hS hf hfb
    have hs' : 0 ≤ (if k.2 = 0 then s else 0) := by split_ifs <;> simp [hs]
    exact ((hops κ h _ hh hκ hκh1 hs').2.2 (lamK ω k) f S hS hf hfb).2
  have hqF : ∀ k l, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h,
      ‖(2 * psi0 u ^ 2)⁻¹‖ * (s1mSF s h l u * s1mSF s h (k - l) u) ≤ c * s1mSF s h k u :=
    fun k l u hu => s1_mSF_mul hs hh.le (norm_nonneg _) (hqm u hu) k l
  have hdom0 : ∀ w₀ : ℤ × ℤ → ℂ → ℂ,
      (∀ k, DifferentiableOn ℂ (w₀ k) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h)) →
      (∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖w₀ k u‖ ≤ s1mSF s h k u * s₀ k) →
      Two.Dom (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) (s1mS s h) σ w₀ s₀ := fun w₀ hd hb =>
    ⟨hs₀0, hs₀s, hd, fun k u hu => (hb k u hu).trans
      (mul_le_mul_of_nonneg_right (s1mSF_le_s1mS hs k u) (hs₀0 k))⟩
  have hs₀n : 0 ≤ Two.nrmS σ s₀ := Two.nrmS_nonneg hs₀0
  have hnS : Two.nrmS σ (Two.eM CB c s₀ 0) ≤ 2 * Two.nrmS σ s₀ := by
    obtain ⟨W, -, -, hS, -⟩ := Two.fixed_point_majorant_eM (Bop := fun k => Blam (lamK ω k))
      (q := fun v => (2 * psi0 v ^ 2)⁻¹) (w₀ := fun _ _ => 0) hσ isOpen_D hm hmb hc0 hq hqm hCB0
      hB1 hB2 hB3 (hdom0 (fun _ _ => 0) (fun k => differentiableOn_const _) fun k u _ => by
        rw [norm_zero]
        exact mul_nonneg (s1mSF_nonneg hs hh.le k u) (hs₀0 k)) hρ hs₀ hsmall
    exact hS
  refine ⟨Two.eM CB c s₀ 0, hnS, fun w₀ hd hb => ?_, fun Z hZ w₀ hd hb hz => ?_⟩
  · have h₀ := hdom0 w₀ hd hb
    obtain ⟨W, hWe, hW, -, hfix⟩ := Two.fixed_point_majorant_eM
      (Bop := fun k => Blam (lamK ω k)) (q := fun v => (2 * psi0 v ^ 2)⁻¹) hσ isOpen_D hm hmb hc0
      hq hqm hCB0 hB1 hB2 hB3 h₀ hρ hs₀ hsmall
    have hWf : W = Two.fixT ω w₀ := by
      rw [hWe]
      rfl
    subst hWf
    refine ⟨hW, fun k u hu => ?_, fun k u hu => ?_⟩
    · -- the limit of the bounds of the iterations
      have hit := Two.itT_dom (Bop := fun k => Blam (lamK ω k))
        (q := fun v => (2 * psi0 v ^ 2)⁻¹) hσ isOpen_D hm hmb hc0 hq hqm hCB0 hB1 hB2 hB3 h₀ hρ
        hs₀ hsmall
      have hE := Two.eM_props hσ (fun j => (hit j).2.2.1) (fun j => (hit j).2.2.2) 0
      have hle := fun n => s1_sqM_le_eM hσ (fun n => (hit n).1.nonneg) (fun n => (hit n).1.summ)
        (fun n => (hit n).2.2.1.nonneg) (fun n => (hit n).2.2.1.summ) hE.2.1 n k
      have hbd := fun n => s1_itT_weights hσ isOpen_D hm hmb hc0 hq hqm (fun n => (hit n).1)
        (s1mSF_nonneg hs hh.le) hqF hBF hb n k u hu
      have hlim := (Two.itT_lim (Bop := fun k => Blam (lamK ω k))
        (q := fun v => (2 * psi0 v ^ 2)⁻¹) hσ isOpen_D hm hmb hc0 hq hqm hCB0 hB1 hB2 hB3 h₀ hρ
        hs₀ hsmall k hu).1
      exact le_of_tendsto' hlim.norm fun n => (hbd n).trans
        (mul_le_mul_of_nonneg_left (hle n) (s1mSF_nonneg hs hh.le k u))
    · rw [hfix k u hu]
      congr 2
      funext v
      unfold Two.bil
      rw [div_eq_mul_inv, mul_comm]
  · exact Two.fixLim_differentiableOn (Bop := fun k => Blam (lamK ω k))
      (q := fun v => (2 * psi0 v ^ 2)⁻¹) hZ hσ isOpen_D hm hmb hc0 hq hqm hCB0 hB1 hB2 hB3
      (fun k F S hS hF hFb hFz u hu => (hB4 Z hZ k F S hS hF hFb hFz u hu).2)
      (fun z hz => hdom0 (w₀ z) (hd z hz) (hb z hz)) hz hρ hs₀ hsmall

end Separatrix.Dynamics.Cyl
