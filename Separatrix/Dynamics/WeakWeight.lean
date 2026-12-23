module

public import Separatrix.Dynamics.TwoSol

/-!
# The weak part of the solution in the weight `|ψ₀|²`

An addition to the paper. The modes of `∂_u T - ψ₀²` for the solution of equation (6.4) are
bounded in the weight `m = |ψ₀|²(1 + |tanh u|)`, which is of order `δ^{-3}` near the singularities
`±ia`. The difference of two solutions with the profiles `c`, `c₀` is bounded here in the smaller
weight `|ψ₀|²`, of order `δ^{-2}`, by `C ‖c - c₀‖`. For the weak term `τf` this gives `E_1 = O(|τ|)`
up to the distance `κh` from the singularities, instead of `O(|τ|/δ)`.

* `psi0_sq_ray`: `|ψ₀(u - dt)|² ≤ C |ψ₀(u)|² e^{-2t/3}` along the rays of slope `3/4`.
* `Blam_psi`: `|B_λ[f]| ≤ C |ψ₀|² S` if `|f| ≤ |ψ₀|² S`, uniformly in `λ ∈ ℝ`.
* `Two.WT_eq_Blam`: `W_k = B_λ[c_k ψ₀²/2] - B_λ[N(W)_k]`, `λ = k · ω`.
* `Two.norm_NT_sub_le`, `Two.weak_weight`: **the bound of the difference of two solutions**.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric

/-! ## The weight `|ψ₀|²` along the rays -/

/-- `|ψ₀|²  max(1, |ψ₀|/2) ≤ m ≤ |ψ₀|² (2 + |ψ₀|/2)`. -/
theorem mWeight_psi0 {u : ℂ} (hu : Complex.cosh u ≠ 0) :
    ‖psi0 u‖ ^ 2 ≤ mWeight u ∧ ‖psi0 u‖ ^ 3 / 2 ≤ mWeight u ∧
      mWeight u ≤ ‖psi0 u‖ ^ 2 * (2 + ‖psi0 u‖ / 2) := by
  obtain ⟨s, hs⟩ : ∃ s, s = ‖psi0 u‖ := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = ‖Complex.tanh u‖ := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs ▸ norm_nonneg _
  have ht0 : 0 ≤ t := ht ▸ norm_nonneg _
  have e : Complex.tanh u ^ 2 = 1 - psi0 u ^ 2 / 4 := by
    have h1 := Complex.cosh_sq u
    unfold psi0
    rw [Complex.tanh]
    field_simp
    linear_combination (-4) * h1
  have h1 : t ^ 2 ≤ 1 + s ^ 2 / 4 := by
    rw [ht, ← norm_pow, e, hs]
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [norm_one, norm_div, norm_pow, Complex.norm_ofNat]
  have h2 : s ^ 2 / 4 ≤ 1 + t ^ 2 := by
    have e2 : psi0 u ^ 2 / 4 = 1 - Complex.tanh u ^ 2 := by rw [e]; ring
    calc s ^ 2 / 4 = ‖psi0 u ^ 2 / 4‖ := by rw [hs, norm_div, norm_pow, Complex.norm_ofNat]
      _ ≤ ‖(1 : ℂ)‖ + ‖Complex.tanh u ^ 2‖ := by rw [e2]; exact norm_sub_le _ _
      _ = 1 + t ^ 2 := by rw [norm_one, norm_pow, ht]
  have h3 : t ≤ 1 + s / 2 := by nlinarith
  have h4 : s / 2 ≤ 1 + t := by nlinarith
  unfold mWeight
  rw [← hs, ← ht]
  have hsq : 0 ≤ s ^ 2 := sq_nonneg s
  refine ⟨by nlinarith, ?_, ?_⟩
  · calc s ^ 3 / 2 = s ^ 2 * (s / 2) := by ring
      _ ≤ s ^ 2 * (1 + t) := mul_le_mul_of_nonneg_left h4 hsq
  · exact mul_le_mul_of_nonneg_left (by linarith) hsq

/-- **The weight `|ψ₀|²` along the rays of slope `3/4`**. -/
theorem psi0_sq_ray {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ κ h : ℝ, 0 < κ * h → ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ∀ lam t : ℝ, 0 ≤ t →
      ‖psi0 (u - rayS lam * t)‖ ^ 2 ≤ C * ‖psi0 u‖ ^ 2 * Real.exp (-(2 / 3 * t)) := by
  obtain ⟨C₀, hC₀, hw⟩ := weight_ray_exp hϱ1 hϱ
  obtain ⟨r, hr⟩ : ∃ r, r = 3 * (C₀ + 1) := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := by rw [hr]; linarith
  refine ⟨r ^ 2, by positivity, fun κ h hκh u hu lam t ht => ?_⟩
  have hu' : u - rayS lam * t ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h := rayS_mem_D hϱ hu lam ht
  obtain ⟨-, -, a3⟩ := mWeight_psi0 (cosh_ne_zero_of_D hϱ1.le hκh.le hu)
  obtain ⟨b1, b2, -⟩ := mWeight_psi0 (cosh_ne_zero_of_D hϱ1.le hκh.le hu')
  have h1 := hw κ h hκh u hu lam t ht
  obtain ⟨s, hs⟩ : ∃ s, s = ‖psi0 u‖ := ⟨_, rfl⟩
  obtain ⟨s', hs'⟩ : ∃ s', s' = ‖psi0 (u - rayS lam * t)‖ := ⟨_, rfl⟩
  rw [← hs] at a3 ⊢
  rw [← hs'] at b1 b2 ⊢
  have hs0 : 0 ≤ s := hs ▸ norm_nonneg _
  have hs0' : 0 ≤ s' := hs' ▸ norm_nonneg _
  obtain ⟨q, hq⟩ : ∃ q, q = Real.exp (-(t / 3)) := ⟨_, rfl⟩
  have hq0 : 0 < q := hq ▸ Real.exp_pos _
  have hq1 : q ≤ 1 := by
    rw [hq, Real.exp_le_one_iff]
    linarith
  have e3 : Real.exp (-t) = q ^ 3 := by
    rw [hq, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have e2 : Real.exp (-(2 / 3 * t)) = q ^ 2 := by
    rw [hq, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [e3] at h1
  rw [e2]
  have hm0 : 0 ≤ mWeight u := by unfold mWeight; positivity
  have h2 : mWeight (u - rayS lam * t) ≤ (C₀ + 1) * (s ^ 2 * (2 + s / 2)) * q ^ 3 := by
    refine h1.trans ?_
    have : 0 ≤ s ^ 2 * (2 + s / 2) := by positivity
    gcongr
    linarith
  rcases le_or_gt s 2 with h3 | h3
  · calc s' ^ 2 ≤ (C₀ + 1) * (s ^ 2 * (2 + s / 2)) * q ^ 3 := b1.trans h2
      _ ≤ (C₀ + 1) * (s ^ 2 * 3) * q ^ 2 := by
          have h4 : q ^ 3 ≤ q ^ 2 := pow_le_pow_of_le_one hq0.le hq1 (by norm_num)
          gcongr
          linarith
      _ = r * s ^ 2 * q ^ 2 := by rw [hr]; ring
      _ ≤ r ^ 2 * s ^ 2 * q ^ 2 := by
          gcongr
          nlinarith
  · have h4 : s' ^ 3 ≤ (r * s * q) ^ 3 := by
      calc s' ^ 3 ≤ 2 * ((C₀ + 1) * (s ^ 2 * (2 + s / 2)) * q ^ 3) := by linarith [b2.trans h2]
        _ ≤ 2 * ((C₀ + 1) * (s ^ 2 * (s + s / 2)) * q ^ 3) := by gcongr
        _ = r * (s * q) ^ 3 := by rw [hr]; ring
        _ ≤ r ^ 3 * (s * q) ^ 3 := by
            gcongr
            exact le_self_pow₀ hr1 (by norm_num)
        _ = (r * s * q) ^ 3 := by ring
    have h5 : s' ≤ r * s * q := le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h4
    calc s' ^ 2 ≤ (r * s * q) ^ 2 := by gcongr
      _ = r ^ 2 * s ^ 2 * q ^ 2 := by ring

/-- **The operator `B_λ` in the weight `|ψ₀|²`**, uniformly in `λ ∈ ℝ`. -/
theorem Blam_psi {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ κ h : ℝ, 0 < κ * h → ∀ (lam : ℝ) (f : ℂ → ℂ) (S : ℝ), 0 ≤ S →
      (∀ s ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖f s‖ ≤ ‖psi0 s‖ ^ 2 * S) →
      ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖Blam lam f u‖ ≤ ‖psi0 u‖ ^ 2 * (C * S) := by
  obtain ⟨C, hC, hw⟩ := psi0_sq_ray hϱ1 hϱ
  refine ⟨1 + 5 / 3 * C, by linarith, ?_⟩
  intro κ h hκh lam f S hS hfb u hu
  have hrate : 0 < 2 / 3 + 3 / 5 * |lam| := by positivity
  have hb : ‖Glam lam f u‖ ≤ C * ‖psi0 u‖ ^ 2 * S / (2 / 3 + 3 / 5 * |lam|) := by
    unfold Glam Gray
    rw [norm_mul, norm_rayS, one_mul]
    have h1 := integrableOn_exp_mul_Ioi (a := -(2 / 3 + 3 / 5 * |lam|)) (by linarith) 0
    refine (norm_integral_le_of_norm_le (h1.const_mul (C * ‖psi0 u‖ ^ 2 * S)) ?_).trans ?_
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall fun t ht => ?_
      unfold rayInt
      rw [norm_mul, norm_exp_rayS]
      have h2 := hfb _ (rayS_mem_D hϱ hu lam (le_of_lt ht))
      have h3 := hw κ h hκh u hu lam t (le_of_lt ht)
      calc Real.exp (-(3 / 5 * |lam| * t)) * ‖f (u - rayS lam * t)‖
          ≤ Real.exp (-(3 / 5 * |lam| * t))
            * ((C * ‖psi0 u‖ ^ 2 * Real.exp (-(2 / 3 * t))) * S) := by
            gcongr
            exact h2.trans (by gcongr)
        _ = C * ‖psi0 u‖ ^ 2 * S
            * (Real.exp (-(3 / 5 * |lam| * t)) * Real.exp (-(2 / 3 * t))) := by ring
        _ = _ := by
            rw [← Real.exp_add]
            congr 2
            ring
    · rw [integral_const_mul, integral_exp_mul_Ioi (by linarith)]
      rw [mul_zero, Real.exp_zero, div_eq_mul_inv (C * ‖psi0 u‖ ^ 2 * S)]
      apply le_of_eq
      congr 1
      rw [neg_div_neg_eq, one_div]
  have h2 : |lam| * ‖Glam lam f u‖ ≤ 5 / 3 * (C * ‖psi0 u‖ ^ 2 * S) := by
    calc |lam| * ‖Glam lam f u‖
        ≤ |lam| * (C * ‖psi0 u‖ ^ 2 * S / (2 / 3 + 3 / 5 * |lam|)) :=
          mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      _ = |lam| / (2 / 3 + 3 / 5 * |lam|) * (C * ‖psi0 u‖ ^ 2 * S) := by ring
      _ ≤ 5 / 3 * (C * ‖psi0 u‖ ^ 2 * S) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [div_le_iff₀ hrate]
          linarith
  unfold Blam
  calc ‖f u - I * lam * Glam lam f u‖ ≤ ‖f u‖ + ‖I * lam * Glam lam f u‖ := norm_sub_le _ _
    _ ≤ ‖psi0 u‖ ^ 2 * S + 5 / 3 * (C * ‖psi0 u‖ ^ 2 * S) := by
        refine add_le_add (hfb u hu) ?_
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact h2
    _ = ‖psi0 u‖ ^ 2 * ((1 + 5 / 3 * C) * S) := by ring

namespace Two

/-- `W_k = B_λ[c_k ψ₀²/2] - B_λ[N(W)_k]`, `λ = k · ω`. -/
theorem WT_eq_Blam {c : ℤ × ℤ → ℂ} {ω : ℝ × ℝ} {D : Set ℂ} {σ : ℝ} {S S' : ℤ × ℤ → ℝ}
    (H : Modes c ω D σ S S') (k : ℤ × ℤ) {u : ℂ} (hu : u ∈ D) :
    WT c ω k u = c k * Blam (lamK ω k) (AC 1) u - Blam (lamK ω k) (NT c ω k) u := by
  have h1 := H.eq k u hu
  have h2 : T1T c ω k u
      = c k * Glam (lamK ω k) (AC 1) u - Glam (lamK ω k) (NT c ω k) u := by
    unfold T1T
    rw [AC_eq_mul, Glam_const_mul]
  rw [h2] at h1
  unfold Blam
  have h3 : AC 1 u = psi0 u ^ 2 / 2 := by
    unfold AC
    ring
  rw [h3]
  unfold NT at h1 ⊢
  linear_combination h1

/-- **The difference of the quadratic terms**: if `|W_k - W₀,k| ≤ |ψ₀|² s_k` at the point `u`, then
`|N(W)_k - N(W₀)_k| ≤ m (s ⋆ S + S₀ ⋆ s)_k/2`. -/
theorem norm_NT_sub_le {c c₀ : ℤ × ℤ → ℂ} {ω : ℝ × ℝ} {D : Set ℂ} {σ : ℝ} {S S₀ s : ℤ × ℤ → ℝ}
    (hσ : 0 ≤ σ) (hdom : Dom D mWeight σ (WT c ω) S) (hdom₀ : Dom D mWeight σ (WT c₀ ω) S₀)
    (hs0 : ∀ k, 0 ≤ s k) (hss : Summable fun k => wtS σ k * s k) {u : ℂ} (hu : u ∈ D)
    (hψ : 0 < ‖psi0 u‖ ^ 2) (hs1 : ∀ k, ‖WT c ω k u - WT c₀ ω k u‖ ≤ ‖psi0 u‖ ^ 2 * s k)
    (k : ℤ × ℤ) :
    ‖NT c ω k u - NT c₀ ω k u‖ ≤ mWeight u * (1 / 2 * (convS s S k + convS S₀ s k)) := by
  obtain ⟨hc1, -, -⟩ := weighted_conv_le hσ hs0 hdom.nonneg hss hdom.summ
  obtain ⟨hc2, -, -⟩ := weighted_conv_le hσ hdom₀.nonneg hs0 hdom₀.summ hss
  have hm0 : ∀ u, 0 ≤ mWeight u := mWeight_nonneg
  have h1 := bil_sub (q := fun u => (2 * psi0 u ^ 2)⁻¹) hσ hm0 hdom hdom₀ k hu
  have e : ∀ W : ℤ × ℤ → ℂ → ℂ, bil (fun u => (2 * psi0 u ^ 2)⁻¹) W W k u
      = (∑' l, W l u * W (k - l) u) / (2 * psi0 u ^ 2) := fun W => by
    unfold bil
    rw [div_eq_inv_mul]
  rw [e, e] at h1
  change ‖(∑' l, WT c ω l u * WT c ω (k - l) u) / (2 * psi0 u ^ 2)
    - (∑' l, WT c₀ ω l u * WT c₀ ω (k - l) u) / (2 * psi0 u ^ 2)‖ ≤ _
  rw [h1]
  obtain ⟨p, hp⟩ : ∃ p, p = ‖psi0 u‖ ^ 2 := ⟨_, rfl⟩
  rw [← hp] at hψ hs1
  have hq : ‖(2 * psi0 u ^ 2)⁻¹‖ = (2 * p)⁻¹ := by
    rw [norm_inv, norm_mul, norm_pow, Complex.norm_ofNat, hp]
  have b1 : ‖∑' l, (WT c ω l u - WT c₀ ω l u) * WT c ω (k - l) u‖
      ≤ p * mWeight u * convS s S k := by
    unfold convS
    rw [← tsum_mul_left]
    refine tsum_of_norm_bounded ((hc1 k).mul_left (p * mWeight u)).hasSum fun l => ?_
    rw [norm_mul]
    calc ‖WT c ω l u - WT c₀ ω l u‖ * ‖WT c ω (k - l) u‖ ≤ (p * s l) * (mWeight u * S (k - l)) :=
          mul_le_mul (hs1 l) (hdom.bound (k - l) u hu) (norm_nonneg _)
            (mul_nonneg hψ.le (hs0 l))
      _ = _ := by ring
  have b2 : ‖∑' l, WT c₀ ω l u * (WT c ω (k - l) u - WT c₀ ω (k - l) u)‖
      ≤ p * mWeight u * convS S₀ s k := by
    unfold convS
    rw [← tsum_mul_left]
    refine tsum_of_norm_bounded ((hc2 k).mul_left (p * mWeight u)).hasSum fun l => ?_
    rw [norm_mul]
    calc ‖WT c₀ ω l u‖ * ‖WT c ω (k - l) u - WT c₀ ω (k - l) u‖
        ≤ (mWeight u * S₀ l) * (p * s (k - l)) :=
          mul_le_mul (hdom₀.bound l u hu) (hs1 (k - l)) (norm_nonneg _)
            (mul_nonneg (hm0 u) (hdom₀.nonneg l))
      _ = _ := by ring
  unfold bil
  rw [← mul_add, norm_mul, hq]
  calc (2 * p)⁻¹ * ‖(∑' l, (WT c ω l u - WT c₀ ω l u) * WT c ω (k - l) u)
        + ∑' l, WT c₀ ω l u * (WT c ω (k - l) u - WT c₀ ω (k - l) u)‖
      ≤ (2 * p)⁻¹ * (p * mWeight u * convS s S k + p * mWeight u * convS S₀ s k) := by
        gcongr
        exact (norm_add_le _ _).trans (add_le_add b1 b2)
    _ = mWeight u * (1 / 2 * (convS s S k + convS S₀ s k)) := by field_simp

/-- **The difference of two solutions in the weight `|ψ₀|²`.** There are `C, C'`, depending only on
`ϱ₁, ϱ₂`, such that for `0 < κh ≤ 1`, `σ ≥ 0` and two profiles `c, c₀` with the modes `W, W₀`
bounded by `m S`, `m S₀`, `C' (‖S‖ + ‖S₀‖) ≤ κh`, there is `s ≥ 0` with
`|W_k(u) - W₀,k(u)| ≤ |ψ₀(u)|² s_k` on `D` and `‖s‖ ≤ C ‖c - c₀‖`. -/
theorem weak_weight {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧ ∀ κ h σ : ℝ, 0 < κ * h → κ * h ≤ 1 → 0 ≤ σ →
      ∀ (ω : ℝ × ℝ) (c c₀ : ℤ × ℤ → ℂ) (S S' S₀ S₀' : ℤ × ℤ → ℝ),
        Modes c ω (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) σ S S' →
        Modes c₀ ω (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) σ S₀ S₀' →
        (∀ k, DifferentiableOn ℂ (WT c ω k) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h)) →
        (∀ k, DifferentiableOn ℂ (WT c₀ ω k) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h)) →
        Summable (fun k => wtS σ k * ‖c k - c₀ k‖) → C' * (nrmS σ S + nrmS σ S₀) ≤ κ * h →
        ∃ s : ℤ × ℤ → ℝ, (∀ k, 0 ≤ s k) ∧ Summable (fun k => wtS σ k * s k) ∧
          nrmS σ s ≤ C * nrmS σ (fun k => ‖c k - c₀ k‖) ∧
          ∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h,
            ‖WT c ω k u - WT c₀ ω k u‖ ≤ ‖psi0 u‖ ^ 2 * s k := by
  obtain ⟨CB, hCB, hB⟩ := Blam_psi hϱ1 hϱ
  obtain ⟨C₃, hC₃, hm3⟩ := weight_m3 hϱ1 hϱ
  obtain ⟨C₃', hC₃', hN⟩ := lemma_A_5_N_bound hϱ1 hϱ
  refine ⟨2 * CB, 2 * CB * C₃, by positivity, by positivity, ?_⟩
  intro κ h σ hκh hκh1 hσ ω c c₀ S S' S₀ S₀' H H₀ hd hd₀ hcs hsm
  obtain ⟨D, hD⟩ : ∃ D, D = Dloc ϱ₁ ∪ Dout ϱ₂ κ h := ⟨_, rfl⟩
  have hdom : Dom (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) mWeight σ (WT c ω) S := ⟨H.S0, H.Ss, hd, H.bW⟩
  have hdom₀ : Dom (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) mWeight σ (WT c₀ ω) S₀ := ⟨H₀.S0, H₀.Ss, hd₀, H₀.bW⟩
  have h0D : (-ϱ₁ - 1 : ℂ) ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h := by
    left
    change (-(ϱ₁ : ℂ) - 1).re < -ϱ₁
    simp
  have hψ : ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, 0 < ‖psi0 u‖ ^ 2 := fun u hu => by
    have h1 := cosh_ne_zero_of_D hϱ1.le hκh.le hu
    have h2 : psi0 u ≠ 0 := div_ne_zero two_ne_zero h1
    positivity
  have hmψ : ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, mWeight u ≤ ‖psi0 u‖ ^ 2 * (C₃ / (κ * h)) :=
    fun u hu => mul_le_mul_of_nonneg_left (hm3 κ h hκh hκh1 u hu) (by positivity)
  -- the difference and its norm
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℤ × ℤ → ℂ → ℂ, Δ = fun k u => WT c ω k u - WT c₀ ω k u := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℤ × ℤ → ℝ, a = fun k => C₃ / (κ * h) * (S k + S₀ k) := ⟨_, rfl⟩
  have hκ3 : 0 < C₃ / (κ * h) := by positivity
  have hΔa : ∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖Δ k u‖ / ‖psi0 u‖ ^ 2 ≤ a k := by
    intro k u hu
    rw [div_le_iff₀ (hψ u hu), hΔ, ha]
    have h1 := (hdom.sub hdom₀).bound k u hu
    refine h1.trans ?_
    calc mWeight u * (S k + S₀ k) ≤ ‖psi0 u‖ ^ 2 * (C₃ / (κ * h)) * (S k + S₀ k) :=
          mul_le_mul_of_nonneg_right (hmψ u hu) (add_nonneg (H.S0 k) (H₀.S0 k))
      _ = _ := by ring
  obtain ⟨s, hs⟩ : ∃ s : ℤ × ℤ → ℝ,
      s = fun k => ⨆ u : (Dloc ϱ₁ ∪ Dout ϱ₂ κ h : Set ℂ), ‖Δ k u‖ / ‖psi0 u‖ ^ 2 := ⟨_, rfl⟩
  have hbdd : ∀ k, BddAbove (range fun u : (Dloc ϱ₁ ∪ Dout ϱ₂ κ h : Set ℂ) =>
      ‖Δ k u‖ / ‖psi0 u‖ ^ 2) := fun k => ⟨a k, by
    rintro x ⟨u, rfl⟩
    exact hΔa k u u.property⟩
  have : Nonempty (Dloc ϱ₁ ∪ Dout ϱ₂ κ h : Set ℂ) := ⟨⟨_, h0D⟩⟩
  have hs1 : ∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖Δ k u‖ ≤ ‖psi0 u‖ ^ 2 * s k := by
    intro k u hu
    have h1 : ‖Δ k u‖ / ‖psi0 u‖ ^ 2 ≤ s k := by
      rw [hs]
      exact le_ciSup (hbdd k) ⟨u, hu⟩
    rwa [div_le_iff₀ (hψ u hu), mul_comm] at h1
  have hs0 : ∀ k, 0 ≤ s k := fun k => by
    have h1 := hs1 k _ h0D
    have h2 := (norm_nonneg _).trans h1
    exact nonneg_of_mul_nonneg_right h2 (hψ _ h0D)
  have hsa : ∀ k, s k ≤ a k := fun k => by
    rw [hs]
    exact ciSup_le fun u => hΔa k u u.property
  have has : Summable fun k => wtS σ k * a k := by
    refine ((H.Ss.add H₀.Ss).mul_left (C₃ / (κ * h))).congr fun k => ?_
    rw [ha]
    ring
  have hss : Summable fun k => wtS σ k * s k :=
    has.of_nonneg_of_le (fun k => mul_nonneg (wtS_pos σ k).le (hs0 k))
      fun k => mul_le_mul_of_nonneg_left (hsa k) (wtS_pos σ k).le
  -- the difference of the quadratic terms
  obtain ⟨-, -, hc1n⟩ := weighted_conv_le hσ hs0 H.S0 hss H.Ss
  obtain ⟨-, -, hc2n⟩ := weighted_conv_le hσ H₀.S0 hs0 H₀.Ss hss
  have hν : ∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖NT c ω k u - NT c₀ ω k u‖
      ≤ ‖psi0 u‖ ^ 2 * (C₃ / (2 * (κ * h)) * (convS s S k + convS S₀ s k)) := by
    intro k u hu
    have hs1' : ∀ k, ‖WT c ω k u - WT c₀ ω k u‖ ≤ ‖psi0 u‖ ^ 2 * s k := fun k => by
      have := hs1 k u hu
      rwa [hΔ] at this
    have c1 : 0 ≤ convS s S k := tsum_nonneg fun l => mul_nonneg (hs0 l) (H.S0 (k - l))
    have c2 : 0 ≤ convS S₀ s k := tsum_nonneg fun l => mul_nonneg (H₀.S0 l) (hs0 (k - l))
    refine (norm_NT_sub_le hσ hdom hdom₀ hs0 hss hu (hψ u hu) hs1' k).trans ?_
    calc mWeight u * (1 / 2 * (convS s S k + convS S₀ s k))
        ≤ ‖psi0 u‖ ^ 2 * (C₃ / (κ * h)) * (1 / 2 * (convS s S k + convS S₀ s k)) :=
          mul_le_mul_of_nonneg_right (hmψ u hu) (by positivity)
      _ = ‖psi0 u‖ ^ 2 * (C₃ / (2 * (κ * h)) * (convS s S k + convS S₀ s k)) := by
          field_simp
  -- the equation for the difference
  have hNb : ∀ (c : ℤ × ℤ → ℂ) (S S' : ℤ × ℤ → ℝ), Modes c ω (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) σ S S' →
      ∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖NT c ω k u‖
        ≤ mWeight u * (C₃' / (2 * (κ * h)) * ∑' l, S l * S (k - l)) := by
    intro c S S' H k u hu
    have h1 := (hN κ h σ hκh hκh1 hσ (WT c ω) (WT c ω) S S H.S0 H.S0 H.Ss H.Ss H.bW H.bW).1 k u hu
    unfold NT
    refine h1.trans (le_of_eq ?_)
    ring
  have hdiffeq : ∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, Δ k u
      = (c k - c₀ k) * Blam (lamK ω k) (AC 1) u
        - Blam (lamK ω k) (fun v => NT c ω k v - NT c₀ ω k v) u := by
    intro k u hu
    have h1 := WT_eq_Blam H k hu
    have h2 := WT_eq_Blam H₀ k hu
    have h3 : Blam (lamK ω k) (fun v => NT c ω k v - NT c₀ ω k v) u
        = Blam (lamK ω k) (NT c ω k) u - Blam (lamK ω k) (NT c₀ ω k) u := by
      have h4 := Glam_sub hϱ1 hϱ hκh (lamK ω k)
        (S := C₃' / (2 * (κ * h)) * ∑' l, S l * S (k - l))
        (S' := C₃' / (2 * (κ * h)) * ∑' l, S₀ l * S₀ (k - l))
        (mul_nonneg (by positivity) (tsum_nonneg fun l => mul_nonneg (H.S0 l) (H.S0 _)))
        (mul_nonneg (by positivity) (tsum_nonneg fun l => mul_nonneg (H₀.S0 l) (H₀.S0 _)))
        (NT_differentiableOn hϱ1 hϱ hκh hσ hdom k) (NT_differentiableOn hϱ1 hϱ hκh hσ hdom₀ k)
        (hNb c S S' H k) (hNb c₀ S₀ S₀' H₀ k) hu
      unfold Blam
      change _ - I * lamK ω k * Glam (lamK ω k) (fun v => NT c ω k v - NT c₀ ω k v) u = _
      have h5 : Glam (lamK ω k) (fun v => NT c ω k v - NT c₀ ω k v) u
          = Glam (lamK ω k) (NT c ω k) u - Glam (lamK ω k) (NT c₀ ω k) u := h4
      rw [h5]
      ring
    rw [hΔ, h3]
    change WT c ω k u - WT c₀ ω k u = _
    rw [h1, h2]
    ring
  -- the inequality for the norms
  have hrec : ∀ k, s k ≤ CB * ‖c k - c₀ k‖
      + CB * (C₃ / (2 * (κ * h))) * (convS s S k + convS S₀ s k) := by
    intro k
    rw [hs]
    refine ciSup_le fun u => ?_
    have hu := u.property
    have c1 : 0 ≤ convS s S k := tsum_nonneg fun l => mul_nonneg (hs0 l) (H.S0 (k - l))
    have c2 : 0 ≤ convS S₀ s k := tsum_nonneg fun l => mul_nonneg (H₀.S0 l) (hs0 (k - l))
    rw [div_le_iff₀ (hψ u hu), hdiffeq k u hu]
    have b1 := hB κ h hκh (lamK ω k) (AC 1) 1 zero_le_one (fun v _ => by
      unfold AC
      rw [one_mul, norm_div, norm_pow, Complex.norm_ofNat, mul_one]
      have : 0 ≤ ‖psi0 v‖ ^ 2 := by positivity
      linarith) u hu
    have b2 := hB κ h hκh (lamK ω k) (fun v => NT c ω k v - NT c₀ ω k v)
      (C₃ / (2 * (κ * h)) * (convS s S k + convS S₀ s k)) (by positivity)
      (fun v hv => hν k v hv) u hu
    have hp0 := (hψ u hu).le
    calc ‖(c k - c₀ k) * Blam (lamK ω k) (AC 1) u
          - Blam (lamK ω k) (fun v => NT c ω k v - NT c₀ ω k v) u‖
        ≤ ‖c k - c₀ k‖ * ‖Blam (lamK ω k) (AC 1) u‖
          + ‖Blam (lamK ω k) (fun v => NT c ω k v - NT c₀ ω k v) u‖ := by
          rw [← norm_mul]
          exact norm_sub_le _ _
      _ ≤ ‖c k - c₀ k‖ * (‖psi0 u‖ ^ 2 * (CB * 1)) + ‖psi0 u‖ ^ 2
          * (CB * (C₃ / (2 * (κ * h)) * (convS s S k + convS S₀ s k))) :=
          add_le_add (mul_le_mul_of_nonneg_left b1 (norm_nonneg _)) b2
      _ = _ := by
          simp only [hs]
          ring
  refine ⟨s, hs0, hss, ?_, fun k u hu => by
    have := hs1 k u hu
    rwa [hΔ] at this⟩
  -- the norm
  obtain ⟨N, hNdef⟩ : ∃ N, N = nrmS σ s := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := hNdef ▸ nrmS_nonneg hs0
  have hcv1 : Summable fun k => wtS σ k * convS s S k := (weighted_conv_le hσ hs0 H.S0 hss H.Ss).2.1
  have hcv2 : Summable fun k => wtS σ k * convS S₀ s k :=
    (weighted_conv_le hσ H₀.S0 hs0 H₀.Ss hss).2.1
  have hsum : HasSum (fun k => wtS σ k * (CB * ‖c k - c₀ k‖
      + CB * (C₃ / (2 * (κ * h))) * (convS s S k + convS S₀ s k)))
      (CB * nrmS σ (fun k => ‖c k - c₀ k‖)
        + CB * (C₃ / (2 * (κ * h))) * (nrmS σ (convS s S) + nrmS σ (convS S₀ s))) := by
    have h1 := (hcs.hasSum.mul_left CB).add
      ((hcv1.hasSum.add hcv2.hasSum).mul_left (CB * (C₃ / (2 * (κ * h)))))
    refine h1.congr_fun fun k => ?_
    ring
  have h1 : N ≤ CB * nrmS σ (fun k => ‖c k - c₀ k‖)
      + CB * (C₃ / (2 * (κ * h))) * (nrmS σ (convS s S) + nrmS σ (convS S₀ s)) := by
    rw [hNdef]
    exact hasSum_le (fun k => mul_le_mul_of_nonneg_left (hrec k) (wtS_pos σ k).le) hss.hasSum hsum
  have h2 : nrmS σ (convS s S) + nrmS σ (convS S₀ s) ≤ N * (nrmS σ S + nrmS σ S₀) := by
    have h3 : nrmS σ (convS s S) ≤ N * nrmS σ S := hNdef ▸ hc1n
    have h4 : nrmS σ (convS S₀ s) ≤ nrmS σ S₀ * N := hNdef ▸ hc2n
    linarith
  have h3 : CB * (C₃ / (2 * (κ * h))) * (N * (nrmS σ S + nrmS σ S₀)) ≤ N / 4 := by
    have e : CB * (C₃ / (2 * (κ * h))) * (N * (nrmS σ S + nrmS σ S₀))
        = N * (2 * CB * C₃ * (nrmS σ S + nrmS σ S₀) / (κ * h)) / 4 := by
      field_simp
      ring
    rw [e]
    have h4 : 2 * CB * C₃ * (nrmS σ S + nrmS σ S₀) / (κ * h) ≤ 1 := by
      rw [div_le_one hκh]
      exact hsm
    have := mul_le_mul_of_nonneg_left h4 hN0
    linarith
  have h4 : CB * (C₃ / (2 * (κ * h))) * (nrmS σ (convS s S) + nrmS σ (convS S₀ s)) ≤ N / 4 :=
    (mul_le_mul_of_nonneg_left h2 (by positivity)).trans h3
  rw [← hNdef]
  linarith

end Two

end Separatrix.Dynamics
