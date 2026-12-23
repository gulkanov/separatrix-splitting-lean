module

public import Separatrix.Dynamics.ThirdOrder

/-!
# The first two terms of the expansion in `τ/h` for `f = cos α₁ + cos α₂`

An addition to the paper, used in `Dynamics/SharpnessHalf.lean`. For `f = cos α₁ + cos α₂` and
`ε' = 0`, for `|τ| ≤ c₁h` and `h → 0`,
`F = 16π (1 + aτ/(2h) + O(τ²/h²) + o(1)) τ² L_h`. The heuristic argument of Section 13.2 of the
paper predicts the factor `exp[aτ/(2h)]`.

* `Two.coeff_fEx`, `Two.N2_fEx`, `Two.sum_first`, `Two.sum_second`: the series over the harmonics.
* `Two.entries_fEx`: the entries `D₂₂`, `D₁₂` to the second order in `τ` at a fixed `h`.
* `Two.F_fourth`: `F = F₂τ² + F₃τ³ + O(τ⁴)` at a fixed `h`.
* `tau2_sharp`: the asymptotics of the coefficient of `τ²`.
* `threshold_expansion`: **the expansion for `|τ| ≤ c₁h`**.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

namespace Two

/-! ## The harmonics of `cos α₁ + cos α₂` -/

/-- The harmonics of `cos α₁ + cos α₂`. -/
def E4 : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1)}

theorem coeff_fEx (k : ℤ × ℤ) : fEx.coeff k = if k ∈ E4 then 1 / 2 else 0 := by
  obtain ⟨j, l⟩ := k
  unfold fEx E4
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  split_ifs <;> first | (exfalso; omega) | norm_num

/-- The Fourier coefficients of `cos α₁ + cos α₂` as complex numbers. -/
def vEx (k : ℤ × ℤ) : ℂ := (fEx.coeff k : ℂ)

theorem vEx_of_mem {k : ℤ × ℤ} (hk : k ∈ E4) : vEx k = 1 / 2 := by
  unfold vEx
  rw [coeff_fEx, ite_eq_left hk]
  norm_num

theorem vEx_of_notMem {k : ℤ × ℤ} (hk : k ∉ E4) : vEx k = 0 := by
  unfold vEx
  rw [coeff_fEx, ite_eq_right hk, Complex.ofReal_zero]

theorem cMf_fEx (M : TrigPoly) (τ : ℂ) : cMf M fEx 0 τ = fun k => τ * vEx k := by
  funext k
  unfold cMf vEx
  simp

/-- `N₂,k = Σ_{l, k - l ∈ E₄} B_l B_{k-l}/(8ψ₀²)`. -/
theorem N2_fEx (ω : ℝ × ℝ) (k : ℤ × ℤ) (u : ℂ) :
    N2 vEx ω k u = ∑ l ∈ E4, if k - l ∈ E4 then 1 / 8 * qA ω l (k - l) u else 0 := by
  unfold N2
  rw [tsum_eq_sum (s := E4) fun l hl => by rw [w0T_eq, vEx_of_notMem hl, zero_mul, zero_mul],
    Finset.sum_div]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [w0T_eq, w0T_eq, vEx_of_mem hl]
  split_ifs with h1
  · rw [vEx_of_mem h1]
    unfold qA bA
    ring
  · rw [vEx_of_notMem h1]
    ring

/-- The modes `G_λ[N₂,k](0)`. -/
def gN (ω : ℝ × ℝ) (k : ℤ × ℤ) : ℂ := Glam (lamK ω k) (N2 vEx ω k) 0

theorem gN_eq_zero (ω : ℝ × ℝ) {k : ℤ × ℤ} (hk : ∀ l ∈ E4, k - l ∉ E4) : gN ω k = 0 := by
  have h1 : N2 vEx ω k = fun v => (0 : ℂ) * AC 1 v := by
    funext v
    rw [N2_fEx, zero_mul]
    exact Finset.sum_eq_zero fun l hl => ite_eq_right (hk l hl)
  unfold gN
  rw [h1, Glam_const_mul, zero_mul]

theorem gN_eq_mul (ω : ℝ × ℝ) {a b : ℤ × ℤ} {c : ℂ}
    (h : ∀ u, N2 vEx ω (a + b) u = c * qA ω a b u) : gN ω (a + b) = c * gQ ω a b 0 := by
  unfold gN gQ
  rw [show N2 vEx ω (a + b) = fun u => c * qA ω a b u from funext h, Glam_const_mul]

theorem qA_comm (ω : ℝ × ℝ) (a b : ℤ × ℤ) (u : ℂ) : qA ω a b u = qA ω b a u := by
  unfold qA
  rw [mul_comm (bA ω a u)]

/-- The harmonics `(±1, ±1)`: `G[N₂] = G[B_a B_b/ψ₀²]/4`. -/
theorem gN_mixed (ω : ℝ × ℝ) {j l : ℤ} (hj : j = 1 ∨ j = -1) (hl : l = 1 ∨ l = -1) :
    gN ω ((j, 0) + (0, l)) = 1 / 4 * gQ ω (j, 0) (0, l) 0 := by
  refine gN_eq_mul ω fun u => ?_
  rw [N2_fEx]
  unfold E4
  rcases hj with rfl | rfl <;> rcases hl with rfl | rfl <;>
  · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Prod.mk_add_mk, Prod.mk_sub_mk, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    norm_num
    first
      | rw [qA_comm ω (0, 1)]; ring
      | rw [qA_comm ω (0, -1)]; ring

/-- The harmonics `(0, ±2)`: `G[N₂] = G[B_a²/ψ₀²]/8`. -/
theorem gN_double (ω : ℝ × ℝ) {l : ℤ} (hl : l = 1 ∨ l = -1) :
    gN ω ((0, l) + (0, l)) = 1 / 8 * gQ ω (0, l) (0, l) 0 := by
  refine gN_eq_mul ω fun u => ?_
  rw [N2_fEx]
  unfold E4
  rcases hl with rfl | rfl <;>
  · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Prod.mk_add_mk, Prod.mk_sub_mk, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    norm_num

/-- `Σ_k k₂² v_k g_k(0) = K_f/2` and `Σ_k k₁k₂ v_k g_k(0) = 0`. -/
theorem sum_first (ω : ℝ × ℝ) :
    ∑' k : ℤ × ℤ, (k.2 : ℂ) ^ 2 * (vEx k * gA ω k 0)
        = 1 / 2 * (gA ω (0, 1) 0 + gA ω (0, -1) 0) ∧
      ∑' k : ℤ × ℤ, (k.1 * k.2 : ℂ) * (vEx k * gA ω k 0) = 0 := by
  constructor
  · rw [tsum_eq_sum (s := E4) fun k hk => by rw [vEx_of_notMem hk, zero_mul, mul_zero],
      Finset.sum_congr rfl fun k hk => by rw [vEx_of_mem hk]]
    unfold E4
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    push_cast
    ring
  · refine (tsum_congr fun k => ?_).trans tsum_zero
    by_cases hk : k ∈ E4
    · unfold E4 at hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl <;> simp
    · rw [vEx_of_notMem hk, zero_mul, mul_zero]

/-- The harmonics of `N₂` that enter `∂²_θ`. -/
def E6 : Finset (ℤ × ℤ) :=
  {(1, 0) + (0, 1), (1, 0) + (0, -1), (-1, 0) + (0, 1), (-1, 0) + (0, -1), (0, 1) + (0, 1),
    (0, -1) + (0, -1)}

/-- `Σ_k k₂² G[N₂,k](0)`. -/
theorem sum_second (ω : ℝ × ℝ) :
    ∑' k : ℤ × ℤ, (k.2 : ℂ) ^ 2 * gN ω k
      = 1 / 2 * (1 / 2 * (hQ ω (1, 0) (0, 1) 0 + hQ ω (-1, 0) (0, 1) 0)
        + hQ ω (0, 1) (0, 1) 0) := by
  rw [tsum_eq_sum (s := E6) fun k hk => ?_]
  · unfold E6
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton,
      gN_mixed ω (Or.inl rfl) (Or.inl rfl), gN_mixed ω (Or.inl rfl) (Or.inr rfl),
      gN_mixed ω (Or.inr rfl) (Or.inl rfl), gN_mixed ω (Or.inr rfl) (Or.inr rfl),
      gN_double ω (Or.inl rfl), gN_double ω (Or.inr rfl)]
    unfold hQ
    have n1 : (-(1, 0) : ℤ × ℤ) = (-1, 0) := by simp
    have n2 : (-(-1, 0) : ℤ × ℤ) = (1, 0) := by simp
    have n3 : (-(0, 1) : ℤ × ℤ) = (0, -1) := by simp
    rw [n1, n2, n3, neg_zero]
    simp only [Prod.snd_add]
    push_cast
    ring
  · by_cases h2 : k.2 = 0
    · rw [h2]
      simp
    · rw [gN_eq_zero ω fun l hl hkl => hk ?_, mul_zero]
      obtain ⟨j, m⟩ := k
      obtain ⟨j', m'⟩ := l
      unfold E4 at hl hkl
      unfold E6
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Prod.mk_sub_mk,
        Prod.mk_add_mk] at hl hkl h2 ⊢
      omega

/-- The support of `N₂`. -/
theorem gN_support (ω : ℝ × ℝ) : ∀ k ∉ Finset.Icc (-2 : ℤ) 2 ×ˢ Finset.Icc (-2 : ℤ) 2,
    gN ω k = 0 := by
  intro k hk
  refine gN_eq_zero ω fun l hl hkl => hk ?_
  obtain ⟨j, m⟩ := k
  obtain ⟨j', m'⟩ := l
  unfold E4 at hl hkl
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Prod.mk_sub_mk,
    Finset.mem_product, Finset.mem_Icc] at hl hkl ⊢
  omega

/-! ## The entries to the second order in `τ` -/

/-- `|k₂|² ≤ 2e^{|k|}` and `|k₁k₂| ≤ 2e^{|k|}`. -/
theorem norm_quad_le (k : ℤ × ℤ) :
    ‖(k.2 : ℂ) ^ 2‖ ≤ 2 * wtS 1 k ∧ ‖(k.1 * k.2 : ℂ)‖ ≤ 2 * wtS 1 k := by
  have h1 := Real.quadratic_le_exp_of_nonneg (kabs_nonneg k)
  have h2 := kabs_nonneg k
  have a1 := abs_nonneg (k.1 : ℝ)
  have a2 := abs_nonneg (k.2 : ℝ)
  have h3 : wtS 1 k = Real.exp (kabs k) := by
    unfold wtS
    rw [one_mul]
  rw [h3, norm_pow, norm_mul, Complex.norm_intCast, Complex.norm_intCast]
  unfold kabs at h1 h2 ⊢
  constructor <;> nlinarith [mul_nonneg a1 a2]

/-- **The entries to the second order in `τ`** at a fixed `h`: `D₂₂ = -K_f τ + X τ² + O(τ³)`,
`D₁₂ = O(τ²)`. -/
theorem entries_fEx (M : TrigPoly) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (ν : ℝ) :
    ∃ C r₀ : ℝ, 0 ≤ C ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧ ∀ τ : ℂ, ‖τ‖ ≤ r₀ →
      ‖D22 M fEx h 0 ν τ - (-(gA (ν, 1 / h) (0, 1) 0 + gA (ν, 1 / h) (0, -1) 0) * τ
        + (1 / 2 * (hQ (ν, 1 / h) (1, 0) (0, 1) 0 + hQ (ν, 1 / h) (-1, 0) (0, 1) 0)
          + hQ (ν, 1 / h) (0, 1) (0, 1) 0) * τ ^ 2)‖ ≤ C * ‖τ‖ ^ 3 ∧
      ‖D12 M fEx h 0 ν τ‖ ≤ C * ‖τ‖ ^ 2 := by
  obtain ⟨ω, hω⟩ : ∃ ω : ℝ × ℝ, ω = (ν, 1 / h) := ⟨_, rfl⟩
  have hvs : Summable fun k => wtS 1 k * ‖vEx k‖ := by
    refine (summable_bf fEx 1 1).congr fun k => ?_
    unfold bf vEx
    rw [Complex.norm_real, Real.norm_eq_abs, one_mul]
  have e14 : 1 / (4 * h) * h = 1 / 4 := by field_simp
  obtain ⟨C, r₀, hC, hr₀, hmain⟩ := second_order_modes one_pos one_lt_two hh hh1
    (by rw [e14]; norm_num : 0 < 1 / (4 * h) * h) (by rw [e14]; norm_num) zero_le_one ω hvs
  rw [Dreal_eq hh.ne'] at hmain
  have hm0 := mWeight_nonneg 0
  obtain ⟨B, hB⟩ : ∃ B, B = ‖∑' k : ℤ × ℤ, (k.1 * k.2 : ℂ) * gN ω k‖ := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := hB ▸ norm_nonneg _
  refine ⟨2 * B + 2 * (2 * mWeight 0 * C), min r₀ 1, by positivity, by positivity,
    min_le_right _ _, fun τ hτ => ?_⟩
  obtain ⟨hτ1, hτ2⟩ := le_min_iff.mp hτ
  obtain ⟨r, hr0, hrs, hrn, ⟨S, S', H⟩, hr⟩ := hmain τ hτ1
  have hTs : Summable fun k => wtS 1 k * ‖T1T (fun k => τ * vEx k) ω k 0‖ := by
    refine (H.S's.mul_left (mWeight 0)).of_nonneg_of_le
      (fun k => mul_nonneg (wtS_pos 1 k).le (norm_nonneg _)) fun k => ?_
    calc _ ≤ wtS 1 k * (mWeight 0 * S' k) :=
          mul_le_mul_of_nonneg_left (H.bT k 0 zero_mem_Dreal) (wtS_pos 1 k).le
      _ = _ := by ring
  -- the series with a weight `q`
  have key : ∀ q : ℤ × ℤ → ℂ, (∀ k, ‖q k‖ ≤ 2 * wtS 1 k) →
      ‖∑' k, q k * T1T (fun k => τ * vEx k) ω k 0
        - (τ * ∑' k, q k * (vEx k * gA ω k 0) - τ ^ 2 * ∑' k, q k * gN ω k)‖
        ≤ 2 * mWeight 0 * C * ‖τ‖ ^ 3 := by
    intro q hq
    have s1 : Summable fun k => q k * T1T (fun k => τ * vEx k) ω k 0 := by
      refine Summable.of_norm_bounded (hTs.mul_left 2) fun k => ?_
      rw [norm_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hq k) (norm_nonneg _)
    have s2 : Summable fun k => q k * (vEx k * gA ω k 0) :=
      summable_of_ne_finset_zero (s := E4) fun k hk => by
        rw [vEx_of_notMem hk, zero_mul, mul_zero]
    have s3 : Summable fun k => q k * gN ω k :=
      summable_of_ne_finset_zero (s := Finset.Icc (-2 : ℤ) 2 ×ˢ Finset.Icc (-2 : ℤ) 2)
        fun k hk => by rw [gN_support ω k hk, mul_zero]
    rw [← tsum_mul_left, ← tsum_mul_left, ← (s2.mul_left τ).tsum_sub (s3.mul_left (τ ^ 2)),
      ← s1.tsum_sub ((s2.mul_left τ).sub (s3.mul_left (τ ^ 2)))]
    have h1 : ‖∑' k, (q k * T1T (fun k => τ * vEx k) ω k 0
        - (τ * (q k * (vEx k * gA ω k 0)) - τ ^ 2 * (q k * gN ω k)))‖
        ≤ 2 * mWeight 0 * nrmS 1 r := by
      refine tsum_of_norm_bounded (hrs.hasSum.mul_left (2 * mWeight 0)) fun k => ?_
      have h2 := hr k 0 zero_mem_Dreal
      have e : q k * T1T (fun k => τ * vEx k) ω k 0
          - (τ * (q k * (vEx k * gA ω k 0)) - τ ^ 2 * (q k * gN ω k))
          = q k * (T1T (fun k => τ * vEx k) ω k 0 - (τ * (vEx k * Glam (lamK ω k) (AC 1) 0)
            - τ ^ 2 * Glam (lamK ω k) (N2 vEx ω k) 0)) := by
        unfold gA gN
        ring
      rw [e, norm_mul]
      calc _ ≤ (2 * wtS 1 k) * (mWeight 0 * r k) :=
            mul_le_mul (hq k) h2 (norm_nonneg _) (mul_nonneg zero_le_two (wtS_pos 1 k).le)
        _ = _ := by ring
    refine h1.trans ?_
    calc 2 * mWeight 0 * nrmS 1 r ≤ 2 * mWeight 0 * (C * ‖τ‖ ^ 3) := by gcongr
      _ = _ := by ring
  obtain ⟨h12, h22⟩ := hes_series hTs
  have k1 := key (fun k => (k.2 : ℂ) ^ 2) fun k => (norm_quad_le k).1
  have k2 := key (fun k => (k.1 * k.2 : ℂ)) fun k => (norm_quad_le k).2
  rw [(sum_first ω).1, sum_second] at k1
  rw [(sum_first ω).2, mul_zero, zero_sub] at k2
  have hB' : 0 ≤ 2 * mWeight 0 * C := by positivity
  unfold D22 D12
  rw [cMf_fEx, ← hω, h12, h22]
  constructor
  · have e : ∀ X K H : ℂ, -2 * X - (-K * τ + H * τ ^ 2)
        = -2 * (X - (τ * (1 / 2 * K) - τ ^ 2 * (1 / 2 * H))) := fun X K H => by ring
    rw [e, norm_mul, norm_neg, Complex.norm_ofNat]
    have h3 : 0 ≤ ‖τ‖ ^ 3 := by positivity
    calc _ ≤ 2 * (2 * mWeight 0 * C * ‖τ‖ ^ 3) := by gcongr
      _ ≤ _ := by nlinarith
  · rw [norm_mul, norm_neg, Complex.norm_ofNat]
    obtain ⟨X, hX⟩ : ∃ X, X = ∑' k : ℤ × ℤ, (k.1 * k.2 : ℂ) * T1T (fun k => τ * vEx k) ω k 0 :=
      ⟨_, rfl⟩
    rw [← hX] at k2 ⊢
    have h3 : ‖X‖ ≤ 2 * mWeight 0 * C * ‖τ‖ ^ 3 + ‖τ‖ ^ 2 * B := by
      have h4 : X = (X - -(τ ^ 2 * ∑' k : ℤ × ℤ, (k.1 * k.2 : ℂ) * gN ω k))
          + -(τ ^ 2 * ∑' k : ℤ × ℤ, (k.1 * k.2 : ℂ) * gN ω k) := by ring
      rw [h4]
      refine (norm_add_le _ _).trans (add_le_add k2 ?_)
      rw [norm_neg, norm_mul, norm_pow, hB]
    have h5 : ‖τ‖ ^ 3 ≤ ‖τ‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) hτ2 (by norm_num)
    have h6 : 2 * mWeight 0 * C * ‖τ‖ ^ 3 ≤ 2 * mWeight 0 * C * ‖τ‖ ^ 2 :=
      mul_le_mul_of_nonneg_left h5 hB'
    linarith

/-- **`F = F₂τ² + F₃τ³ + O(τ⁴)`** for `F = D₁₁D₂₂ - D₁₂²`, if `D₁₁ = a₁τ + a₂τ² + O(τ³)`,
`D₂₂ = -Kτ + Xτ² + O(τ³)`, `D₁₂ = O(τ²)`: `F₂ = -a₁K`, `F₃ = a₁X - a₂K`. -/
theorem F_fourth {d₁₁ d₁₂ d₂₂ : ℂ → ℂ} {a₁ a₂ K X : ℂ} {C r₀ : ℝ} (hC : 0 ≤ C) (hr₀ : r₀ ≤ 1)
    (h11 : ∀ τ : ℂ, ‖τ‖ ≤ r₀ → ‖d₁₁ τ - (a₁ * τ + a₂ * τ ^ 2)‖ ≤ C * ‖τ‖ ^ 3)
    (h22 : ∀ τ : ℂ, ‖τ‖ ≤ r₀ → ‖d₂₂ τ - (-K * τ + X * τ ^ 2)‖ ≤ C * ‖τ‖ ^ 3)
    (h12 : ∀ τ : ℂ, ‖τ‖ ≤ r₀ → ‖d₁₂ τ‖ ≤ C * ‖τ‖ ^ 2) :
    ∃ C₀ : ℝ, ∀ τ : ℂ, ‖τ‖ ≤ r₀ → ‖d₁₁ τ * d₂₂ τ - d₁₂ τ ^ 2
      - (-(a₁ * K) * τ ^ 2 + (a₁ * X - a₂ * K) * τ ^ 3)‖ ≤ C₀ * ‖τ‖ ^ 4 := by
  refine ⟨‖a₁‖ * C + ‖a₂‖ * (‖X‖ + C) + C * (‖K‖ + ‖X‖ + C) + C ^ 2, fun τ hτ => ?_⟩
  obtain ⟨R₁, hR₁⟩ : ∃ R, R = d₁₁ τ - (a₁ * τ + a₂ * τ ^ 2) := ⟨_, rfl⟩
  obtain ⟨R₂, hR₂⟩ : ∃ R, R = d₂₂ τ - (-K * τ + X * τ ^ 2) := ⟨_, rfl⟩
  have b1 := h11 τ hτ
  have b2 := h22 τ hτ
  have b3 := h12 τ hτ
  rw [← hR₁] at b1
  rw [← hR₂] at b2
  obtain ⟨t, ht⟩ : ∃ t, t = ‖τ‖ := ⟨_, rfl⟩
  rw [← ht] at b1 b2 b3 hτ ⊢
  have ht0 : 0 ≤ t := ht ▸ norm_nonneg _
  have ht1 : t ≤ 1 := hτ.trans hr₀
  have e : d₁₁ τ * d₂₂ τ - d₁₂ τ ^ 2 - (-(a₁ * K) * τ ^ 2 + (a₁ * X - a₂ * K) * τ ^ 3)
      = a₁ * τ * R₂ + a₂ * τ ^ 2 * (X * τ ^ 2 + R₂) + R₁ * (-K * τ + X * τ ^ 2 + R₂)
        - d₁₂ τ ^ 2 := by
    rw [hR₁, hR₂]
    ring
  have p43 : t ^ 4 ≤ t ^ 3 := pow_le_pow_of_le_one ht0 ht1 (by norm_num)
  have p32 : t ^ 3 ≤ t ^ 2 := pow_le_pow_of_le_one ht0 ht1 (by norm_num)
  have p31 : t ^ 3 ≤ t := by
    calc t ^ 3 ≤ t ^ 1 := pow_le_pow_of_le_one ht0 ht1 (by norm_num)
      _ = t := pow_one t
  have p21 : t ^ 2 ≤ t := by
    calc t ^ 2 ≤ t ^ 1 := pow_le_pow_of_le_one ht0 ht1 (by norm_num)
      _ = t := pow_one t
  have n1 : ‖a₁ * τ * R₂‖ ≤ ‖a₁‖ * C * t ^ 4 := by
    rw [norm_mul, norm_mul, ← ht]
    calc ‖a₁‖ * t * ‖R₂‖ ≤ ‖a₁‖ * t * (C * t ^ 3) := by gcongr
      _ = _ := by ring
  have n2 : ‖a₂ * τ ^ 2 * (X * τ ^ 2 + R₂)‖ ≤ ‖a₂‖ * (‖X‖ + C) * t ^ 4 := by
    rw [norm_mul, norm_mul, norm_pow, ← ht]
    have h1 : ‖X * τ ^ 2 + R₂‖ ≤ (‖X‖ + C) * t ^ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_pow, ← ht]
      have := mul_le_mul_of_nonneg_left p32 hC
      linarith
    calc ‖a₂‖ * t ^ 2 * ‖X * τ ^ 2 + R₂‖ ≤ ‖a₂‖ * t ^ 2 * ((‖X‖ + C) * t ^ 2) := by gcongr
      _ = _ := by ring
  have n3 : ‖R₁ * (-K * τ + X * τ ^ 2 + R₂)‖ ≤ C * (‖K‖ + ‖X‖ + C) * t ^ 4 := by
    rw [norm_mul]
    have h1 : ‖-K * τ + X * τ ^ 2 + R₂‖ ≤ (‖K‖ + ‖X‖ + C) * t := by
      refine norm_add₃_le.trans ?_
      rw [norm_mul, norm_neg, norm_mul, norm_pow, ← ht]
      have h2 := mul_le_mul_of_nonneg_left p31 hC
      have h3 := mul_le_mul_of_nonneg_left p21 (norm_nonneg X)
      linarith
    calc ‖R₁‖ * ‖-K * τ + X * τ ^ 2 + R₂‖ ≤ (C * t ^ 3) * ((‖K‖ + ‖X‖ + C) * t) := by gcongr
      _ = _ := by ring
  have n4 : ‖d₁₂ τ ^ 2‖ ≤ C ^ 2 * t ^ 4 := by
    rw [norm_pow]
    calc ‖d₁₂ τ‖ ^ 2 ≤ (C * t ^ 2) ^ 2 := by gcongr
      _ = _ := by ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have := norm_add₃_le (a := a₁ * τ * R₂) (b := a₂ * τ ^ 2 * (X * τ ^ 2 + R₂))
    (c := R₁ * (-K * τ + X * τ ^ 2 + R₂))
  linarith

end Two

open Two in
/-- **The coefficient of `τ²`** in `F = D₁₁D₂₂ - D₁₂²` is `(-8A_f G_{M, p_f}(μ) + o(1)) L_h`
(Step 5 of Section 10.1, as in the proof of `prop_2_1_sharp`). -/
theorem tau2_sharp {M : TrigPoly} (hM0 : M.MeanZero) (hM : M.PeriodPi) (f : TrigPoly2) :
    ∀ R₀ ν₀ : ℝ, 0 < R₀ → 0 < ν₀ → ∀ ε : ℝ, 0 < ε → ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ h : ℝ, 0 < h → h < h₀ → ∀ μ ∈ Icc (-R₀) R₀, ∀ ν : ℝ, |ν| ≤ ν₀ * h →
        ‖iteratedDeriv 2 (fun τ => D11 M f h μ ν τ * D22 M f h μ ν τ - D12 M f h μ ν τ ^ 2) 0 / 2
          - (-8 * f.Af * (Gfun M f.pf μ : ℂ)) * Lh h‖ ≤ ε * Lh h := by
  have hM2 := periodN_two hM
  have hc : ∀ {R₀ : ℝ} {μ : ℝ}, μ ∈ Icc (-R₀) R₀ → ‖(μ : ℂ)‖ ≤ R₀ := fun hμ => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact hμ
  refine tau2_coeff (c₂ := fun h μ ν => iteratedDeriv 2 (fun τ => D11 M f h μ ν τ * D22 M f h μ ν τ
      - D12 M f h μ ν τ ^ 2) 0 / 2)
    (dB := fun h μ ν => D22 M f h μ ν 0)
    (K11 := fun h μ ν => iteratedDeriv 2 (D11 M f h μ ν) 0 / 2)
    (E11 := fun h μ ν => deriv (D11 M (evenPart f) h μ ν) 0)
    (E12 := fun h μ ν => deriv (D12 M (evenPart f) h μ ν) 0)
    (E22 := fun h μ ν => deriv (D22 M (evenPart f) h μ ν) 0) (P := 2)
    (O11 := fun h μ ν => deriv (D11 M f h μ ν) 0 - deriv (D11 M (evenPart f) h μ ν) 0)
    (O12 := fun h μ ν => deriv (D12 M f h μ ν) 0 - deriv (D12 M (evenPart f) h μ ν) 0)
    (O22 := fun h μ ν => deriv (D22 M f h μ ν) 0 - deriv (D22 M (evenPart f) h μ ν) 0)
    (fun R₀ ν₀ hR₀ hν₀ => ?_)
    (fun R₀ ν₀ hR₀ hν₀ ε hε => formula_10_4_TSol E2_holds hM0 hM f hR₀ hν₀ hε)
  · obtain ⟨C, h₁, hh₁, hb⟩ := section_10_inputs hM0 hM2 f hR₀ hν₀
    refine ⟨C, h₁, hh₁, fun h hh hlt μ hμ ν hν => ?_⟩
    obtain ⟨hc11, hc12, hc22, -, h0₁₁, h0₁₂, hdB, -, hK, b11, b12, b22, e11, e12, e22, hdetE⟩ :=
      hb h hh hlt μ (hc hμ) ν hν
    have hpos : 0 < h ^ 2 := by positivity
    obtain ⟨-, -, hF2⟩ := det_coeffs hpos hc11.differentiableOn hc12.differentiableOn
      hc22.differentiableOn h0₁₁ h0₁₂
    refine ⟨?_, b11, b12, b22, e11, e12, e22, hdetE, hdB, hK⟩
    rw [hF2]
    ring

/-! ## The expansion for `|τ| ≤ c₁h` -/

/-- If `f(τ) = bτ + O(τ²)`, then `f'(0) = b`. -/
theorem hasDerivAt_of_sq {f : ℂ → ℂ} {b : ℂ} {C r : ℝ} (hr : 0 < r)
    (hf : ∀ τ : ℂ, ‖τ‖ ≤ r → ‖f τ - b * τ‖ ≤ C * ‖τ‖ ^ 2) : HasDerivAt f b 0 := by
  have h0 : f 0 = 0 := by
    have := hf 0 (by rw [norm_zero]; exact hr.le)
    simpa using this
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have h1 : (fun τ : ℂ => f (0 + τ) - f 0 - τ • b) =O[𝓝 0] fun τ : ℂ => ‖τ‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [closedBall_mem_nhds (0 : ℂ) hr] with τ hτ
    rw [zero_add, h0, sub_zero, smul_eq_mul, mul_comm τ b, Real.norm_of_nonneg (by positivity)]
    exact hf τ (mem_closedBall_zero_iff.mp hτ)
  exact h1.trans_isLittleO (Asymptotics.isLittleO_norm_pow_id one_lt_two)

/-- **From the coefficients to the expansion on `|τ| < c₁h`**: `F = F₂τ² + F₃τ³ + O(τ⁴)` near zero,
`|F| ≤ C₁h²L` on `|τ| = c₁h`, `F₂ = O(L)`, `F₃ = (a/(2h)) F₂ + O(L)`, `F₂ = (g₀ + O(ε')) L`. -/
theorem quartic_assembly {F : ℂ → ℂ} {F₂ F₃ g₀ : ℂ} {h L c₁ C₁ A₁ A₂ ε' C₀ r₁ : ℝ} (hh : 0 < h)
    (hh1 : h ≤ 1) (hL : 0 < L) (hc₁ : 0 < c₁) (_hC₁ : 0 ≤ C₁) (_hA₁ : 0 ≤ A₁)
    (hA₂ : 0 ≤ A₂)
    (hdc : DiffContOnCl ℂ F (ball 0 (c₁ * h)))
    (hsph : ∀ τ ∈ sphere (0 : ℂ) (c₁ * h), ‖F τ‖ ≤ C₁ * h ^ 2 * L) (hr₁ : 0 < r₁)
    (hloc : ∀ τ : ℂ, ‖τ‖ ≤ r₁ → ‖F τ - (F₂ * τ ^ 2 + F₃ * τ ^ 3)‖ ≤ C₀ * ‖τ‖ ^ 4)
    (h2 : ‖F₂‖ ≤ A₁ * L) (h3 : ‖F₃ - ((aSing / (2 * h) : ℝ) : ℂ) * F₂‖ ≤ A₂ * L)
    (h2' : ‖F₂ - g₀ * L‖ ≤ ε' * L) {τ : ℂ} (hτ : ‖τ‖ < c₁ * h) :
    ‖F τ - g₀ * (1 + aSing * τ / (2 * h)) * τ ^ 2 * L‖
      ≤ ((1 + c₁) * ε' + A₂ * c₁ * h
        + (C₁ + A₁ * c₁ ^ 2 + (A₁ + A₂) * c₁ ^ 3) * (2 / c₁) ^ 4 * (‖τ‖ / h) ^ 2)
          * ‖τ‖ ^ 2 * L := by
  have ha := aSing_pos
  have ha2 := aSing_lt_two
  have hr : 0 < c₁ * h := by positivity
  have hah : aSing / (2 * h) ≤ 1 / h := by
    rw [div_le_div_iff₀ (by positivity) hh]
    nlinarith
  have hah0 : 0 ≤ aSing / (2 * h) := by positivity
  have h3' : ‖F₃‖ ≤ (A₁ + A₂) * L / h := by
    have e : F₃ = (F₃ - ((aSing / (2 * h) : ℝ) : ℂ) * F₂) + ((aSing / (2 * h) : ℝ) : ℂ) * F₂ := by
      ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hah0]
    have h5 : A₂ * L ≤ A₂ * L / h := by
      rw [le_div_iff₀ hh]
      exact mul_le_of_le_one_right (by positivity) hh1
    calc _ ≤ A₂ * L / h + 1 / h * (A₁ * L) := by
          refine add_le_add (h3.trans h5) ?_
          gcongr
      _ = _ := by ring
  -- the remainder
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ, g = fun τ => F τ - (F₂ * τ ^ 2 + F₃ * τ ^ 3) := ⟨_, rfl⟩
  have hpoly : Differentiable ℂ fun τ : ℂ => F₂ * τ ^ 2 + F₃ * τ ^ 3 := by fun_prop
  have hgd : DiffContOnCl ℂ g (ball 0 (c₁ * h)) := by
    rw [hg]
    exact hdc.sub hpoly.diffContOnCl
  obtain ⟨B, hB⟩ : ∃ B, B = (C₁ + A₁ * c₁ ^ 2 + (A₁ + A₂) * c₁ ^ 3) * h ^ 2 * L := ⟨_, rfl⟩
  have hgs : ∀ τ ∈ sphere (0 : ℂ) (c₁ * h), ‖g τ‖ ≤ B := by
    intro τ hτ
    have hτn : ‖τ‖ = c₁ * h := mem_sphere_zero_iff_norm.mp hτ
    rw [hg]
    simp only
    have h5 : ‖F₂ * τ ^ 2 + F₃ * τ ^ 3‖
        ≤ A₁ * L * (c₁ * h) ^ 2 + (A₁ + A₂) * L / h * (c₁ * h) ^ 3 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_pow, norm_pow, hτn]
      gcongr
    calc _ ≤ C₁ * h ^ 2 * L
          + (A₁ * L * (c₁ * h) ^ 2 + (A₁ + A₂) * L / h * (c₁ * h) ^ 3) :=
          (norm_sub_le _ _).trans (add_le_add (hsph τ hτ) h5)
      _ = B := by
          rw [hB]
          field_simp
          ring
  have hgb : ∀ τ ∈ ball (0 : ℂ) (c₁ * h), ‖g τ‖ ≤ B := fun τ hτ =>
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hgd
      (fun z hz => hgs z (by rwa [frontier_ball (0 : ℂ) hr.ne'] at hz)) (subset_closure hτ)
  have hgO : ∃ C₀ : ℝ, ∀ᶠ τ in 𝓝[≠] (0 : ℂ), ‖g τ‖ ≤ C₀ * ‖τ‖ ^ 4 := by
    refine ⟨C₀, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds (0 : ℂ) hr₁)] with τ hτ
    rw [hg]
    exact hloc τ (mem_closedBall_zero_iff.mp hτ)
  have hS := Two.schwarz_pow hr 4 g B hgd.differentiableOn hgb hgO τ (mem_ball_zero_iff.mpr hτ)
  have hS' : ‖g τ‖ ≤ (C₁ + A₁ * c₁ ^ 2 + (A₁ + A₂) * c₁ ^ 3) * (2 / c₁) ^ 4 * (‖τ‖ / h) ^ 2
      * ‖τ‖ ^ 2 * L := by
    refine hS.trans (le_of_eq ?_)
    rw [hB]
    field_simp
  -- assembly
  have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hdec : F τ - g₀ * (1 + aSing * τ / (2 * h)) * τ ^ 2 * L
      = (F₂ - g₀ * L) * (1 + aSing * τ / (2 * h)) * τ ^ 2
        + (F₃ - ((aSing / (2 * h) : ℝ) : ℂ) * F₂) * τ ^ 3 + g τ := by
    rw [hg]
    push_cast
    ring
  have h6 : ‖1 + aSing * τ / (2 * h)‖ ≤ 1 + c₁ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_ofNat, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hh.le]
    have h7 : aSing * ‖τ‖ / (2 * h) ≤ c₁ := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg τ]
    linarith
  have r1 : ‖(F₂ - g₀ * L) * (1 + aSing * τ / (2 * h)) * τ ^ 2‖
      ≤ (1 + c₁) * ε' * ‖τ‖ ^ 2 * L := by
    rw [norm_mul, norm_mul, norm_pow]
    have h8 : 0 ≤ ε' * L := (norm_nonneg _).trans h2'
    calc _ ≤ (ε' * L) * (1 + c₁) * ‖τ‖ ^ 2 := by gcongr
      _ = _ := by ring
  have r2 : ‖(F₃ - ((aSing / (2 * h) : ℝ) : ℂ) * F₂) * τ ^ 3‖ ≤ A₂ * c₁ * h * ‖τ‖ ^ 2 * L := by
    rw [norm_mul, norm_pow]
    calc _ ≤ A₂ * L * ‖τ‖ ^ 3 := by gcongr
      _ = A₂ * L * ‖τ‖ ^ 2 * ‖τ‖ := by ring
      _ ≤ A₂ * L * ‖τ‖ ^ 2 * (c₁ * h) := by gcongr
      _ = _ := by ring
  rw [hdec]
  refine norm_add₃_le.trans ((add_le_add (add_le_add r1 r2) hS').trans (le_of_eq ?_))
  ring

/-- `G_{M, cos θ}(0) = 2π`. -/
theorem Gfun_fEx_zero {M : TrigPoly} (hM0 : M.MeanZero) (hM : M.PeriodPi) :
    (Gfun M fEx.pf 0 : ℂ) = 2 * π := by
  obtain ⟨G, -, -, hreal, hG0, -⟩ := theorem_4_item_1_TSol E2_holds hM0 hM (Two.pf_oddHarmonics fEx)
  have h1 := (hreal 0).2
  rw [Complex.ofReal_zero, hG0, pf_fEx] at h1
  rw [pf_fEx, h1]
  have h2 : (TrigPoly.cos 1).coeff 1 = 1 / 2 := by norm_num [TrigPoly.cos]
  rw [h2]
  push_cast
  ring

/-- **The first two terms of the expansion in `τ/h`** for `f = cos α₁ + cos α₂`, `ε' = 0`:
`F = 16π (1 + aτ/(2h) + O(τ²/h²) + o(1)) τ² L_h` as `h → 0`, uniformly in complex `τ`, `|τ| < c₁h`,
and in `|ν| ≤ ν₀h`. The factor agrees to the first order with `exp[aτ/(2h)]`, which is predicted by
the heuristic argument of Section 13.2. -/
theorem threshold_expansion {M : TrigPoly} (hM0 : M.MeanZero) (hM : M.PeriodPi) {ν₀ : ℝ}
    (hν₀ : 0 < ν₀) :
    ∃ C c₁ : ℝ, 0 ≤ C ∧ 0 < c₁ ∧ ∀ ε : ℝ, 0 < ε → ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ →
      ∀ ν : ℝ, |ν| ≤ ν₀ * h → ∀ τ : ℂ, ‖τ‖ < c₁ * h →
        ‖Two.D11 M fEx h 0 ν τ * Two.D22 M fEx h 0 ν τ - Two.D12 M fEx h 0 ν τ ^ 2
          - 16 * π * (1 + aSing * τ / (2 * h)) * τ ^ 2 * Lh h‖
          ≤ (ε + C * (‖τ‖ / h) ^ 2) * ‖τ‖ ^ 2 * Lh h := by
  have hM2 := periodN_two hM
  obtain ⟨e₂, h₂, C₀, he₂, hh₂, hC₀, hreal⟩ := Two.exists_real_sol hM0 fEx (R₀ := 1) zero_le_one
  obtain ⟨c₁, C₁, h₁, hc₁, hC₁, hh₁, hcirc⟩ := Two.half_circle hM0 hM2 fEx (R₀ := 1) (ν₀ := ν₀)
    zero_le_one
  obtain ⟨Cs, h₃, hCs, hh₃, hsec⟩ := Two.explicit_second hν₀.le
  obtain ⟨B₁, hB₁⟩ : ∃ x, x = 128 * C₀ / e₂ := ⟨_, rfl⟩
  obtain ⟨B₂, hB₂⟩ : ∃ x, x = 256 * C₀ / e₂ ^ 2 := ⟨_, rfl⟩
  have hB₁0 : 0 ≤ B₁ := by rw [hB₁]; positivity
  have hB₂0 : 0 ≤ B₂ := by rw [hB₂]; positivity
  refine ⟨(C₁ + B₁ * Cs * c₁ ^ 2 + (B₁ * Cs + (B₁ + B₂) * Cs) * c₁ ^ 3) * (2 / c₁) ^ 4, c₁,
    by positivity, hc₁, fun ε hε => ?_⟩
  obtain ⟨h₄, hh₄, hq⟩ := tau2_sharp hM0 hM fEx 1 ν₀ one_pos hν₀ (ε / (2 * (1 + c₁)))
    (by positivity)
  obtain ⟨h₅, hh₅, hsm⟩ := exists_threshold ((eventually_mul_le ((B₁ + B₂) * Cs * c₁)
    (half_pos hε)).and (eventually_mul_le 1 one_pos))
  refine ⟨min (min h₁ h₂) (min h₃ (min h₄ h₅)), by positivity, fun h hh hlt ν hν τ hτ => ?_⟩
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨l1, l2⟩, l3, l4, l5⟩ := hlt
  obtain ⟨s1, s2⟩ := hsm h hh l5
  rw [one_mul] at s2
  have hL := Lh_pos hh
  have H : Two.RealFacts M fEx 1 e₂ C₀ h ν := hreal h hh l2 ν
  have hz : ‖(0 : ℂ)‖ ≤ 1 := by rw [norm_zero]; exact zero_le_one
  obtain ⟨ha1, ha2⟩ := Two.entries_deriv_bound he₂ H hz
  obtain ⟨d11, d12, d22, hbd⟩ := Two.entries_tau H hz
  obtain ⟨hKb, hXb⟩ := hsec h hh l3 ν hν
  obtain ⟨hdc, hsph⟩ := hcirc h hh l1 0 hz ν hν
  obtain ⟨h0₁₁, h0₁₂⟩ := Two.entries_zero M fEx h 0 ν
  obtain ⟨a₁, ha₁⟩ : ∃ a, a = deriv (Two.D11 M fEx h 0 ν) 0 := ⟨_, rfl⟩
  obtain ⟨a₂, ha₂⟩ : ∃ a, a = iteratedDeriv 2 (Two.D11 M fEx h 0 ν) 0 / 2 := ⟨_, rfl⟩
  rw [← ha₁, ← hB₁] at ha1
  rw [← ha₂, ← hB₂] at ha2
  -- the local expansions
  obtain ⟨Ce, r₀, hCe, hr₀, hr₀1, hent⟩ := Two.entries_fEx M hh s2 ν
  obtain ⟨K, hK⟩ : ∃ K, K = Two.gA (ν, 1 / h) (0, 1) 0 + Two.gA (ν, 1 / h) (0, -1) 0 := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = 1 / 2 * (Two.hQ (ν, 1 / h) (1, 0) (0, 1) 0
    + Two.hQ (ν, 1 / h) (-1, 0) (0, 1) 0) + Two.hQ (ν, 1 / h) (0, 1) (0, 1) 0 := ⟨_, rfl⟩
  rw [← hK] at hKb hXb
  rw [← hX] at hXb
  rw [← hK, ← hX] at hent
  have hloc₁ : ∀ τ : ℂ, ‖τ‖ ≤ min r₀ (e₂ / 4) → ‖Two.D11 M fEx h 0 ν τ - (a₁ * τ + a₂ * τ ^ 2)‖
      ≤ (Ce + 128 * C₀ * (2 / e₂) ^ 3) * ‖τ‖ ^ 3 := by
    intro τ hτ
    have hr : 0 < e₂ / 2 := by positivity
    have h5 := taylor_two_remainder hr
      (d11.diffContOnCl_ball (closedBall_subset_ball (by linarith : e₂ / 2 < e₂)))
      (fun z hz => (hbd z (by rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hz]; linarith)).1)
      (by linarith [min_le_right r₀ (e₂ / 4)] : ‖τ‖ ≤ e₂ / 2 / 2)
    rw [h0₁₁, sub_zero, ← ha₁, ← ha₂, sub_sub] at h5
    refine h5.trans ?_
    have h6 : 2 * (64 * C₀) * (‖τ‖ / (e₂ / 2)) ^ 3 = 128 * C₀ * (2 / e₂) ^ 3 * ‖τ‖ ^ 3 := by
      field_simp
      ring
    rw [h6]
    have h7 : 0 ≤ Ce * ‖τ‖ ^ 3 := by positivity
    linarith
  have hCe' : Ce ≤ Ce + 128 * C₀ * (2 / e₂) ^ 3 := le_add_of_nonneg_right (by positivity)
  obtain ⟨C₄, hfour⟩ := Two.F_fourth (d₁₁ := Two.D11 M fEx h 0 ν) (d₁₂ := Two.D12 M fEx h 0 ν)
    (d₂₂ := Two.D22 M fEx h 0 ν) (K := K) (X := X) (by positivity)
    ((min_le_left r₀ (e₂ / 4)).trans hr₀1) hloc₁
    (fun τ hτ => (hent τ (hτ.trans (min_le_left _ _))).1.trans (by gcongr))
    (fun τ hτ => (hent τ (hτ.trans (min_le_left _ _))).2.trans (by gcongr))
  -- the coefficient of `τ²`
  have hD22 : HasDerivAt (Two.D22 M fEx h 0 ν) (-K) 0 := by
    refine hasDerivAt_of_sq (C := Ce + ‖X‖) hr₀ fun τ hτ => ?_
    have h5 := (hent τ hτ).1
    have e : Two.D22 M fEx h 0 ν τ - -K * τ
        = (Two.D22 M fEx h 0 ν τ - (-K * τ + X * τ ^ 2)) + X * τ ^ 2 := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow]
    have h6 : ‖τ‖ ^ 3 ≤ ‖τ‖ ^ 2 :=
      pow_le_pow_of_le_one (norm_nonneg _) (hτ.trans hr₀1) (by norm_num)
    have h7 := mul_le_mul_of_nonneg_left h6 hCe
    linarith
  have hD12 : HasDerivAt (Two.D12 M fEx h 0 ν) 0 0 :=
    hasDerivAt_of_sq (C := Ce) hr₀ fun τ hτ => by
      rw [zero_mul, sub_zero]
      exact (hent τ hτ).2
  have h0₂₂ : Two.D22 M fEx h 0 ν 0 = 0 := by
    have h5 := (hent 0 (by rw [norm_zero]; exact hr₀.le)).1
    simpa using h5
  have hF₂ : iteratedDeriv 2 (fun τ => Two.D11 M fEx h 0 ν τ * Two.D22 M fEx h 0 ν τ
      - Two.D12 M fEx h 0 ν τ ^ 2) 0 / 2 = -(a₁ * K) := by
    rw [(det_coeffs he₂ d11 d12 d22 h0₁₁ h0₁₂).2.2, hD22.deriv, hD12.deriv, h0₂₂, ← ha₁]
    ring
  have hq' := hq h hh l4 0 ⟨by norm_num, by norm_num⟩ ν hν
  rw [Complex.ofReal_zero, hF₂, Gfun_fEx_zero hM0 hM, Af_fEx] at hq'
  have e16 : (-8 * ((-1 : ℝ) : ℂ) * (2 * π) : ℂ) = 16 * π := by
    push_cast
    ring
  rw [e16] at hq'
  -- the bounds of the coefficients
  have b2 : ‖-(a₁ * K)‖ ≤ B₁ * Cs * Lh h := by
    rw [norm_neg, norm_mul]
    calc ‖a₁‖ * ‖K‖ ≤ B₁ * (Cs * Lh h) := mul_le_mul ha1 hKb (norm_nonneg _) hB₁0
      _ = _ := by ring
  have b3 : ‖(a₁ * X - a₂ * K) - ((aSing / (2 * h) : ℝ) : ℂ) * -(a₁ * K)‖
      ≤ (B₁ + B₂) * Cs * Lh h := by
    have e : (a₁ * X - a₂ * K) - ((aSing / (2 * h) : ℝ) : ℂ) * -(a₁ * K)
        = a₁ * (X + ((aSing / (2 * h) : ℝ) : ℂ) * K) - a₂ * K := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    calc _ ≤ B₁ * (Cs * Lh h) + B₂ * (Cs * Lh h) :=
          add_le_add (mul_le_mul ha1 hXb (norm_nonneg _) hB₁0)
            (mul_le_mul ha2 hKb (norm_nonneg _) hB₂0)
      _ = _ := by ring
  have hfin := quartic_assembly (g₀ := 16 * π) hh s2 hL hc₁ hC₁ (by positivity) (by positivity) hdc
    hsph (by positivity : 0 < min r₀ (e₂ / 4)) hfour b2 b3 hq' hτ
  refine hfin.trans ?_
  have e1 : (1 + c₁) * (ε / (2 * (1 + c₁))) = ε / 2 := by field_simp
  rw [e1]
  have h9 : 0 ≤ ‖τ‖ ^ 2 := by positivity
  gcongr
  linarith

end Separatrix.Dynamics
