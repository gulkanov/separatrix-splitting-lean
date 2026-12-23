module

public import Separatrix.Dynamics.PaperLemma72

/-!
# The straightening and the shift of the fast angle by half a period

An addition to the paper. If the background has the period `π` in `θ`, then `E_B` contains only even
harmonics of `θ`, and the change of angles of Lemma 7.2 commutes with the shift
`S(x, θ) = (x, θ + π)` up to the contribution of the odd harmonics of the weak part `E_1`. This
contribution to `𝔟_y` is `O(‖E_1‖_ρ)`, not `O(‖E_1‖_ρ/h)`, since the operator `𝒢` gains a factor `h`
on the odd harmonics.

* `shPi`, `oddF`: the shift and the odd harmonics in the fast angle; `evalF_shPi`,
  `gAngle_shPi`.
* `normR_oddF_convF_le`: the odd harmonics of a product.
* `normR_gOp_oddF_le`: `‖𝒢 f_odd‖_{ρ'} ≤ 2h ‖f_odd‖_ρ`.
* `gAngle_oddF_le`: the odd part of `g_y` is at most `6 ε_E`.
* `inverse_shPi`: `|𝔞_y(Sβ) - S𝔞_y(β)| ≤ 24 ε_E`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology
open scoped Real

/-! ## The shift and the odd harmonics -/

/-- The shift of the fast angle by half a period, `S(x, θ) = (x, θ + π)`. -/
def shPi (α : ℂ × ℂ) : ℂ × ℂ := (α.1, α.2 + π)

theorem shPi_mem {ρ : ℝ} {α : ℂ × ℂ} (hα : α ∈ polyStrip ρ) : shPi α ∈ polyStrip ρ := by
  refine ⟨hα.1, ?_⟩
  change |(α.2 + (π : ℂ)).im| < ρ
  rw [Complex.add_im, Complex.ofReal_im, add_zero]
  exact hα.2

theorem shPi_eq (α : ℂ × ℂ) : shPi α = α + (0, (π : ℂ)) := by
  ext <;> simp [shPi]

/-- The harmonics with odd `k₂`. -/
def oddF (f : ℤ × ℤ → ℝ → ℂ) : ℤ × ℤ → ℝ → ℂ := fun k => if Odd k.2 then f k else fun _ => 0

theorem oddF_of_odd (f : ℤ × ℤ → ℝ → ℂ) {k : ℤ × ℤ} (hk : Odd k.2) : oddF f k = f k := by
  unfold oddF
  rw [ite_eq_left hk]

theorem oddF_of_even (f : ℤ × ℤ → ℝ → ℂ) {k : ℤ × ℤ} (hk : ¬Odd k.2) : oddF f k = fun _ => 0 := by
  unfold oddF
  rw [ite_eq_right hk]

theorem supY_zero' {yS : ℝ} (hyS : 0 ≤ yS) : supY yS (fun _ => (0 : ℂ)) = 0 :=
  le_antisymm (supY_le hyS fun y _ => by simp) (supY_nonneg hyS continuous_const)

theorem finNorm_oddF {ρ yS : ℝ} (hyS : 0 ≤ yS) {f : ℤ × ℤ → ℝ → ℂ} (hf : FinNorm ρ yS f) :
    FinNorm ρ yS (oddF f) ∧ normR ρ yS (oddF f) ≤ normR ρ yS f ∧ FinNorm ρ yS (f - oddF f) ∧
      normR ρ yS (f - oddF f) ≤ normR ρ yS f := by
  have h0 : ∀ k, 0 ≤ supY yS (f k) := fun k => supY_nonneg hyS (hf.cont k)
  have hc : ∀ k, Continuous (oddF f k) := fun k => by
    by_cases hk : Odd k.2
    · rw [oddF_of_odd f hk]
      exact hf.cont k
    · rw [oddF_of_even f hk]
      exact continuous_const
  have h1 : ∀ k, supY yS (oddF f k) ≤ 1 * supY yS (f k) := fun k => by
    rw [one_mul]
    by_cases hk : Odd k.2
    · rw [oddF_of_odd f hk]
    · rw [oddF_of_even f hk, supY_zero' hyS]
      exact h0 k
  have h2 : ∀ k, supY yS ((f - oddF f) k) ≤ 1 * supY yS (f k) := fun k => by
    rw [one_mul, Pi.sub_apply]
    by_cases hk : Odd k.2
    · rw [oddF_of_odd f hk, sub_self]
      exact (supY_zero' hyS).le.trans (h0 k)
    · rw [oddF_of_even f hk]
      have : f k - (fun _ => (0 : ℂ)) = f k := by
        funext y
        simp
      rw [this]
  obtain ⟨s1, l1⟩ := summable_and_tsum_le (fun k => supY_nonneg hyS (hc k)) h1 hf.summable
  obtain ⟨s2, l2⟩ := summable_and_tsum_le
    (fun k => supY_nonneg hyS ((hf.cont k).sub (hc k))) h2 hf.summable
  rw [one_mul] at l1 l2
  exact ⟨⟨hc, s1⟩, l1, ⟨fun k => (hf.cont k).sub (hc k), s2⟩, l2⟩

/-- `f(y, Sα) = f(y, α) - 2 f_odd(y, α)`. -/
theorem evalF_shPi {ρ yS : ℝ} (hyS : 0 ≤ yS) {f : ℤ × ℤ → ℝ → ℂ} (hf : FinNorm ρ yS f) {y : ℝ}
    (hy : y ∈ Icc (-yS) yS) {α : ℂ × ℂ} (h1 : |α.1.im| ≤ ρ) (h2 : |α.2.im| ≤ ρ) :
    evalF f y (shPi α) = evalF f y α - 2 * evalF (oddF f) y α := by
  have s1 := (norm_evalF_le hf hy h1 h2).1.of_norm
  have s2 := (norm_evalF_le (finNorm_oddF hyS hf).1 hy h1 h2).1.of_norm
  unfold evalF
  rw [← tsum_mul_left, ← s1.tsum_sub (s2.mul_left 2)]
  refine tsum_congr fun k => ?_
  have e1 : cexp (I * (k.1 * (shPi α).1 + k.2 * (shPi α).2))
      = cexp (I * (k.1 * α.1 + k.2 * α.2)) * cexp (k.2 * (π * I)) := by
    rw [← Complex.exp_add]
    congr 1
    simp only [shPi]
    ring
  rw [e1, Complex.exp_intCast_mul, Complex.exp_pi_mul_I]
  by_cases hk : Odd k.2
  · rw [oddF_of_odd f hk, hk.neg_one_zpow]
    ring
  · rw [oddF_of_even f hk, (Int.not_odd_iff_even.mp hk).neg_one_zpow]
    ring

theorem gAngle_shPi {ρ yS : ℝ} (hyS : 0 ≤ yS) (h ν : ℝ) {X : ℤ × ℤ → ℝ → ℂ}
    (hX : FinNorm ρ yS X) {y : ℝ} (hy : y ∈ Icc (-yS) yS) {α : ℂ × ℂ} (hα : α ∈ polyStrip ρ) :
    gAngle h ν X y (shPi α) = gAngle h ν X y α - (2 : ℂ) • gAngle h ν (oddF X) y α := by
  have h1 := evalF_shPi hyS hX hy hα.1.le hα.2.le
  unfold gAngle
  rw [h1]
  ext <;> simp <;> ring

/-- **The odd harmonics of a product**: `‖(fg)_odd‖ ≤ ‖f_odd‖ ‖g‖ + ‖f‖ ‖g_odd‖`. -/
theorem normR_oddF_convF_le {ρ yS : ℝ} (hρ : 0 ≤ ρ) (hyS : 0 ≤ yS) {f g : ℤ × ℤ → ℝ → ℂ}
    (hf : FinNorm ρ yS f) (hg : FinNorm ρ yS g) :
    normR ρ yS (oddF (convF yS f g))
      ≤ normR ρ yS (oddF f) * normR ρ yS g + normR ρ yS f * normR ρ yS (oddF g) := by
  obtain ⟨f1, -, f2, f3⟩ := finNorm_oddF hyS hf
  obtain ⟨g1, -, -, -⟩ := finNorm_oddF hyS hg
  have p := lemma_7_1_prod hρ hyS hf hg
  have p1 := lemma_7_1_prod hρ hyS f1 hg
  have p2 := lemma_7_1_prod hρ hyS f2 g1
  have e : ∀ k y, Odd k.2 → convF yS f g k y
      = convF yS (oddF f) g k y + convF yS (f - oddF f) (oddF g) k y := by
    intro k y hk
    have h1 : convF yS f g = convF yS (oddF f) g + convF yS (f - oddF f) g := by
      rw [← convF_add_left hρ hyS f1 f2 hg]
      congr 1
      abel
    rw [h1, Pi.add_apply, Pi.add_apply]
    congr 1
    unfold convF
    refine tsum_congr fun l => ?_
    by_cases hl : Odd l.2
    · rw [Pi.sub_apply, oddF_of_odd f hl]
      simp
    · have h2 : Odd (k - l).2 := by
        rw [Prod.snd_sub]
        exact hk.sub_even (Int.not_odd_iff_even.mp hl)
      rw [oddF_of_odd g h2]
  have hle : ∀ k, supY yS (oddF (convF yS f g) k)
      ≤ supY yS (convF yS (oddF f) g k) + supY yS (convF yS (f - oddF f) (oddF g) k) := by
    intro k
    have n1 := supY_nonneg hyS (p1.1.cont k)
    have n2 := supY_nonneg hyS (p2.1.cont k)
    by_cases hk : Odd k.2
    · rw [oddF_of_odd _ hk]
      refine supY_le hyS fun y hy => ?_
      rw [e k y hk]
      exact (norm_add_le _ _).trans (add_le_add (le_supY (p1.1.cont k) hy)
        (le_supY (p2.1.cont k) hy))
    · rw [oddF_of_even _ hk, supY_zero' hyS]
      exact add_nonneg n1 n2
  have hs := p1.1.summable.add p2.1.summable
  have h1 : normR ρ yS (oddF (convF yS f g))
      ≤ normR ρ yS (convF yS (oddF f) g) + normR ρ yS (convF yS (f - oddF f) (oddF g)) := by
    unfold normR
    rw [← p1.1.summable.tsum_add p2.1.summable]
    refine (finNorm_oddF hyS p.1).1.summable.tsum_le_tsum (fun k => ?_) hs
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hle k) (Real.exp_pos _).le
  refine h1.trans (add_le_add p1.2 (p2.2.trans ?_))
  exact mul_le_mul_of_nonneg_right f3 (normR_nonneg hyS g1)

/-! ## The gain of the factor `h` -/

/-- **`‖𝒢 f_odd‖_{ρ'} ≤ 2h ‖f_odd‖_ρ`** for `ω = (ν, 1/h)`: on the harmonics with odd `k₂` either
`|λ_k| ≥ 1/(2h)`, or `|k₁|` is so large that the factor `e^{-(ρ - ρ')|k₁|}` is at most `h/2`. -/
theorem normR_gOp_oddF_le {ρ ρ' yS h ν : ℝ} (hyS : 0 ≤ yS) (hyS2 : yS ≤ 2) (hh : 0 < h)
    (hρ' : ρ' ≤ ρ)
    (hres : ∀ x : ℝ, 1 / (2 * h) < x * |ν| → 2 * Real.exp (-((ρ - ρ') * x)) ≤ h)
    {f : ℤ × ℤ → ℝ → ℂ} (hf : FinNorm ρ yS f) :
    FinNorm ρ' yS (gOp (ν, 1 / h) yS (oddF f)) ∧
      normR ρ' yS (gOp (ν, 1 / h) yS (oddF f)) ≤ 2 * h * normR ρ yS (oddF f) := by
  obtain ⟨f1, -, -, -⟩ := finNorm_oddF hyS hf
  have hc : ∀ k, Continuous (gOp (ν, 1 / h) yS (oddF f) k) := fun k =>
    continuous_gMode (f1.cont k)
  have key : ∀ k, Real.exp (ρ' * kabs k) * supY yS (gOp (ν, 1 / h) yS (oddF f) k)
      ≤ 2 * h * (Real.exp (ρ * kabs k) * supY yS (oddF f k)) := by
    intro k
    have hN0 := supY_nonneg hyS (f1.cont k)
    obtain ⟨N, hN⟩ : ∃ N, N = supY yS (oddF f k) := ⟨_, rfl⟩
    have hb : ∀ v ∈ Icc (-yS) yS, ‖oddF f k v‖ ≤ N := fun v hv => hN ▸ le_supY (f1.cont k) hv
    rw [← hN] at hN0 ⊢
    have hk0 := kabs_nonneg k
    by_cases hk : Odd k.2
    · have hk1 : (1 : ℝ) ≤ |(k.2 : ℝ)| := by
        have h1 : k.2 ≠ 0 := by
          intro h2
          rw [h2] at hk
          exact absurd hk (by decide)
        exact_mod_cast Int.one_le_abs h1
      rcases le_or_gt (|(k.1 : ℝ)| * |ν|) (1 / (2 * h)) with hc1 | hc1
      · -- no resonance
        have hlam : 1 / (2 * h) ≤ |lamK (ν, 1 / h) k| := by
          have h1 : |(k.2 : ℝ) * (1 / h)| - |(k.1 : ℝ) * ν| ≤ |lamK (ν, 1 / h) k| := by
            unfold lamK
            have := abs_sub_abs_le_abs_sub ((k.2 : ℝ) * (1 / h)) (-((k.1 : ℝ) * ν))
            rw [abs_neg, sub_neg_eq_add, add_comm ((k.2 : ℝ) * (1 / h))] at this
            exact this
          have h2 : 1 / h ≤ |(k.2 : ℝ) * (1 / h)| := by
            rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / h)]
            exact le_mul_of_one_le_left (by positivity) hk1
          rw [abs_mul (k.1 : ℝ) ν] at h1
          have h3 : 1 / h = 1 / (2 * h) + 1 / (2 * h) := by field_simp; norm_num
          linarith
        have h1 : supY yS (gOp (ν, 1 / h) yS (oddF f) k) ≤ 2 * h * N := by
          refine supY_le hyS fun y hy => ?_
          have h2 := norm_lam_mul_gMode_le (lam := lamK (ν, 1 / h) k) hyS hb hy
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h2
          have h3 : 1 / (2 * h) * ‖gOp (ν, 1 / h) yS (oddF f) k y‖ ≤ N :=
            (mul_le_mul_of_nonneg_right hlam (norm_nonneg _)).trans h2
          rw [one_div, inv_mul_le_iff₀ (by positivity)] at h3
          exact h3
        calc Real.exp (ρ' * kabs k) * supY yS (gOp (ν, 1 / h) yS (oddF f) k)
            ≤ Real.exp (ρ * kabs k) * (2 * h * N) :=
              mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hρ' hk0)) h1
                (supY_nonneg hyS (hc k)) (Real.exp_pos _).le
          _ = _ := by ring
      · -- a resonance is possible only for large `|k₁|`
        have h1 : supY yS (gOp (ν, 1 / h) yS (oddF f) k) ≤ 4 * N := by
          refine supY_le hyS fun y hy => (norm_gMode_le hyS hb hy).trans ?_
          exact mul_le_mul_of_nonneg_right (by linarith) hN0
        have h2 := hres _ hc1
        have h3 : Real.exp (ρ' * kabs k)
            ≤ Real.exp (ρ * kabs k) * Real.exp (-((ρ - ρ') * |(k.1 : ℝ)|)) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have h4 : |(k.1 : ℝ)| ≤ kabs k := by
            unfold kabs
            linarith [abs_nonneg (k.2 : ℝ)]
          have h5 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ ρ - ρ')
          linarith
        calc Real.exp (ρ' * kabs k) * supY yS (gOp (ν, 1 / h) yS (oddF f) k)
            ≤ (Real.exp (ρ * kabs k) * Real.exp (-((ρ - ρ') * |(k.1 : ℝ)|))) * (4 * N) :=
              mul_le_mul h3 h1 (supY_nonneg hyS (hc k)) (by positivity)
          _ = Real.exp (ρ * kabs k) * N * (2 * (2 * Real.exp (-((ρ - ρ') * |(k.1 : ℝ)|)))) := by
              ring
          _ ≤ Real.exp (ρ * kabs k) * N * (2 * h) := by gcongr
          _ = _ := by ring
    · have h1 : gOp (ν, 1 / h) yS (oddF f) k = fun _ => 0 := by
        funext y
        unfold gOp
        rw [oddF_of_even f hk]
        exact gMode_zero_fun _ _ _
      rw [h1, supY_zero' hyS, mul_zero]
      positivity
  have hs : Summable fun k => Real.exp (ρ' * kabs k) * supY yS (gOp (ν, 1 / h) yS (oddF f) k) :=
    (f1.summable.mul_left (2 * h)).of_nonneg_of_le
      (fun k => mul_nonneg (Real.exp_pos _).le (supY_nonneg hyS (hc k))) key
  refine ⟨⟨hc, hs⟩, ?_⟩
  unfold normR
  rw [← tsum_mul_left]
  exact hs.tsum_le_tsum key (f1.summable.mul_left _)

/-! ## The odd part of the straightening -/

theorem normR_neg (ρ yS : ℝ) (f : ℤ × ℤ → ℝ → ℂ) : normR ρ yS (-f) = normR ρ yS f := by
  unfold normR supY
  exact tsum_congr fun k => by simp only [Pi.neg_apply, norm_neg]

/-- **The odd harmonics of `r = -E(1 + H)`** for the solution of `H = ∂_u 𝒢 r`: they are at most
`3ε` if the odd harmonics of `E` are at most `ε`, `‖E‖_ρ ≤ 1/8` and `‖1 + H‖_ρ ≤ 2`. -/
theorem normR_oddF_rhs_le {ρ yS ε : ℝ} (hρ : 0 ≤ ρ) (hyS : 0 ≤ yS) (ω : ℝ × ℝ)
    {E H : ℤ × ℤ → ℝ → ℂ} (hE : FinNorm ρ yS E) (hH : FinNorm ρ yS H) (hE8 : normR ρ yS E ≤ 1 / 8)
    (hH2 : normR ρ yS (oneF + H) ≤ 2) (hEo : normR ρ yS (oddF E) ≤ ε)
    (hfix : ∀ k, ∀ y ∈ Icc (-yS) yS, dUgOp ω yS (-convF yS E (oneF + H)) k y = H k y) :
    FinNorm ρ yS (-convF yS E (oneF + H)) ∧
      normR ρ yS (oddF (-convF yS E (oneF + H))) ≤ 3 * ε := by
  obtain ⟨hone, -⟩ := finNorm_oneF (ρ := ρ) hyS
  have h1H := (FinNorm.add hyS hone hH).1
  have p := lemma_7_1_prod hρ hyS hE h1H
  have hr := (FinNorm.neg p.1).1
  obtain ⟨r, hrd⟩ : ∃ r, r = -convF yS E (oneF + H) := ⟨_, rfl⟩
  rw [← hrd] at hr hfix ⊢
  refine ⟨hr, ?_⟩
  obtain ⟨o1, -, -, -⟩ := finNorm_oddF hyS hr
  obtain ⟨e1, -, -, -⟩ := finNorm_oddF hyS hE
  obtain ⟨g1, -, -, -⟩ := finNorm_oddF hyS h1H
  have hN0 := normR_nonneg hyS o1
  -- the odd harmonics of `1 + H`
  have h1 : normR ρ yS (oddF (oneF + H)) ≤ 2 * normR ρ yS (oddF r) := by
    have h2 : normR ρ yS (oddF (oneF + H)) = normR ρ yS (dUgOp ω yS (oddF r)) := by
      refine normR_congr fun k y hy => ?_
      by_cases hk : Odd k.2
      · have hk0 : k ≠ 0 := by
          intro h3
          rw [h3] at hk
          exact absurd hk (by decide)
        have h4 : dUgOp ω yS (oddF r) k y = dUgOp ω yS r k y := by
          unfold dUgOp gOp
          rw [oddF_of_odd r hk]
        rw [oddF_of_odd _ hk, h4, hfix k y hy, Pi.add_apply, Pi.add_apply]
        simp [oneF, hk0]
      · rw [oddF_of_even _ hk]
        unfold dUgOp gOp
        rw [oddF_of_even r hk, gMode_zero_fun]
        simp
    rw [h2]
    exact (lemma_7_1_i hyS ω o1).2.2.2
  have h2 : normR ρ yS (oddF r) = normR ρ yS (oddF (convF yS E (oneF + H))) := by
    have h3 : oddF r = -oddF (convF yS E (oneF + H)) := by
      funext k y
      rw [hrd, Pi.neg_apply, Pi.neg_apply]
      by_cases hk : Odd k.2
      · rw [oddF_of_odd _ hk, oddF_of_odd _ hk]
        rfl
      · rw [oddF_of_even _ hk, oddF_of_even _ hk]
        simp
    rw [h3, normR_neg]
  have h3 := normR_oddF_convF_le hρ hyS hE h1H
  rw [← h2] at h3
  have h4 : normR ρ yS (oddF E) * normR ρ yS (oneF + H) ≤ ε * 2 :=
    mul_le_mul hEo hH2 (normR_nonneg hyS h1H) ((normR_nonneg hyS e1).trans hEo)
  have h5 : normR ρ yS E * normR ρ yS (oddF (oneF + H)) ≤ 1 / 8 * (2 * normR ρ yS (oddF r)) :=
    mul_le_mul hE8 h1 (normR_nonneg hyS g1) (by norm_num)
  have h6 := (normR_nonneg hyS e1).trans hEo
  linarith

/-- **The odd part of `g_y`** for the solution of Lemma 7.2: if `E_B` contains only even harmonics
of the fast angle and `‖E_1‖_ρ ≤ ε_E`, then the odd part of `g_y` is at most `6 ε_E` on
`𝕋²_{ρ'}`. -/
theorem gAngle_oddF_le {ρ ρ' a h κ₀ ν AE εE : ℝ} (hρ : 0 ≤ ρ) (hh : 0 < h) (hκ : 0 < κ₀)
    (hyS : κ₀ * h ≤ a) (ha2 : a ≤ 2) (hρ' : ρ' ≤ ρ) (hν : |ν| ≤ 1 / h)
    (hres : ∀ x : ℝ, 1 / (2 * h) < x * |ν| → 2 * Real.exp (-((ρ - ρ') * x)) ≤ h)
    {EB HB : ℤ → ℝ → ℂ} {E1 H1 : ℤ × ℤ → ℝ → ℂ}
    (hEB : FinNormj ρ a h 1 (a - κ₀ * h) EB) (hA : normRj ρ a h 1 (a - κ₀ * h) EB ≤ AE)
    (hE1 : FinNorm ρ (a - κ₀ * h) E1) (hε : normR ρ (a - κ₀ * h) E1 ≤ εE)
    (hAκ : 40 * AE ≤ κ₀) (hsmall : AE / κ₀ + εE ≤ 1 / 8)
    (hHB : FinNormj ρ a h 1 (a - κ₀ * h) HB) (hHBn : normRj ρ a h 1 (a - κ₀ * h) HB ≤ 20 * AE)
    (hH1 : FinNorm ρ (a - κ₀ * h) H1) (hH1n : normR ρ (a - κ₀ * h) H1 ≤ 4 * εE)
    (hEBo : ∀ k₂ : ℤ, Odd k₂ → ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), EB k₂ y = 0)
    (hfix : ∀ k, ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h),
      dUgOp (ν, 1 / h) (a - κ₀ * h)
          (-convF (a - κ₀ * h) (embF EB + E1) (oneF + (embF HB + H1))) k y
        = (embF HB + H1) k y)
    {y : ℝ} (hy : y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h)) {α : ℂ × ℂ} (hα : α ∈ polyStrip ρ') :
    ‖gAngle h ν (oddF (WnzFam h (a - κ₀ * h) ν EB HB E1 H1)) y α‖ ≤ 6 * εE := by
  have hyS0 : (0 : ℝ) ≤ a - κ₀ * h := by linarith
  have hyS2 : a - κ₀ * h ≤ 2 := by nlinarith
  have hEB0 := normRj_le_weighted hh hκ hyS hEB
  have hHB0 := normRj_le_weighted hh hκ hyS hHB
  have hEB2 := finNorm_embF hyS0 hEB0.1
  have hHB2 := finNorm_embF hyS0 hHB0.1
  obtain ⟨hone, hone'⟩ := finNorm_oneF (ρ := ρ) hyS0
  have hE := FinNorm.add hyS0 hEB2.1 hE1
  have hH := FinNorm.add hyS0 hHB2.1 hH1
  have hAB : normR ρ (a - κ₀ * h) (embF EB) ≤ AE / κ₀ := by
    rw [hEB2.2]
    refine hEB0.2.trans ?_
    rw [pow_one, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hA (by positivity)
  have hHBn' : normR ρ (a - κ₀ * h) (embF HB) ≤ 1 / 2 := by
    rw [hHB2.2]
    refine hHB0.2.trans ?_
    calc (κ₀ ^ 1)⁻¹ * normRj ρ a h 1 (a - κ₀ * h) HB ≤ (κ₀ ^ 1)⁻¹ * (20 * AE) :=
          mul_le_mul_of_nonneg_left hHBn (by positivity)
      _ ≤ 1 / 2 := by
          rw [pow_one, inv_mul_le_iff₀ hκ]
          linarith
  have hε0 : 0 ≤ εE := (normR_nonneg hyS0 hE1).trans hε
  have hAE0 : 0 ≤ AE / κ₀ := (normR_nonneg hyS0 hEB2.1).trans hAB
  -- the odd harmonics of `E`
  have hEo : normR ρ (a - κ₀ * h) (oddF (embF EB + E1)) ≤ εE := by
    have h1 : normR ρ (a - κ₀ * h) (oddF (embF EB + E1)) = normR ρ (a - κ₀ * h) (oddF E1) := by
      refine normR_congr fun k y hy => ?_
      by_cases hk : Odd k.2
      · rw [oddF_of_odd _ hk, oddF_of_odd _ hk, Pi.add_apply, Pi.add_apply]
        have h2 : embF EB k y = 0 := by
          unfold embF
          split_ifs
          · exact hEBo k.2 hk y hy
          · rfl
        rw [h2, zero_add]
      · rw [oddF_of_even _ hk, oddF_of_even _ hk]
    rw [h1]
    exact (finNorm_oddF hyS0 hE1).2.1.trans hε
  have h1H : normR ρ (a - κ₀ * h) (oneF + (embF HB + H1)) ≤ 2 := by
    have h1 := (FinNorm.add hyS0 hone hH.1).2
    have h2 := hH.2
    linarith
  obtain ⟨hr, hro⟩ := normR_oddF_rhs_le hρ hyS0 (ν, 1 / h) hE.1 hH.1 (by linarith [hE.2]) h1H hEo
    hfix
  obtain ⟨hG, hGn⟩ := normR_gOp_oddF_le hyS0 hyS2 hh hρ' hres hr
  -- the odd harmonics of `X`
  have e : evalF (oddF (WnzFam h (a - κ₀ * h) ν EB HB E1 H1)) y α
      = evalF (gOp (ν, 1 / h) (a - κ₀ * h)
        (oddF (-convF (a - κ₀ * h) (embF EB + E1) (oneF + (embF HB + H1))))) y α := by
    unfold evalF
    refine tsum_congr fun k => ?_
    congr 1
    by_cases hk : Odd k.2
    · have hk0 : k ≠ 0 := by
        intro h3
        rw [h3] at hk
        exact absurd hk (by decide)
      rw [oddF_of_odd _ hk, wnzFam_eq_gOp hρ hh hκ hyS hEB hHB hE1 hH1 ν hk0 hy]
      unfold gOp
      rw [oddF_of_odd _ hk]
    · rw [oddF_of_even _ hk]
      unfold gOp
      rw [oddF_of_even _ hk, gMode_zero_fun]
  have hb : ‖evalF (oddF (WnzFam h (a - κ₀ * h) ν EB HB E1 H1)) y α‖ ≤ h * (6 * εE) := by
    rw [e]
    refine (norm_evalF_le hG hy hα.1.le hα.2.le).2.trans (hGn.trans ?_)
    calc 2 * h * normR ρ (a - κ₀ * h)
          (oddF (-convF (a - κ₀ * h) (embF EB + E1) (oneF + (embF HB + H1))))
        ≤ 2 * h * (3 * εE) := by gcongr
      _ = _ := by ring
  have hb' : 1 / h * ‖evalF (oddF (WnzFam h (a - κ₀ * h) ν EB HB E1 H1)) y α‖ ≤ 6 * εE := by
    rw [one_div, inv_mul_le_iff₀ hh]
    exact hb
  unfold gAngle
  rw [Prod.norm_mk, max_le_iff, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / h)]
  exact ⟨(mul_le_mul_of_nonneg_right hν (norm_nonneg _)).trans hb', hb'⟩

/-- **The inverse of the change of angles and the shift**: if `𝔟 = id - g`, `g` is
`1/2`-Lipschitz, `g(Sα) = g(α) - 2g_o(α)` with `|g_o| ≤ e`, then `|𝔞(Sβ) - S𝔞(β)| ≤ 4e`. -/
theorem inverse_shPi {g go 𝔞 : ℂ × ℂ → ℂ × ℂ} {P Q : Set (ℂ × ℂ)} {e : ℝ}
    (hLip : ∀ α ∈ P, ∀ α' ∈ P, ‖g α - g α'‖ ≤ 1 / 2 * ‖α - α'‖)
    (hPS : ∀ α ∈ P, shPi α ∈ P) (hQS : ∀ β ∈ Q, shPi β ∈ Q)
    (hg : ∀ α ∈ P, g (shPi α) = g α - (2 : ℂ) • go α) (hgo : ∀ α ∈ P, ‖go α‖ ≤ e)
    (h𝔞 : ∀ β ∈ Q, 𝔞 β ∈ P ∧ 𝔞 β - g (𝔞 β) = β) {β : ℂ × ℂ} (hβ : β ∈ Q) :
    ‖𝔞 (shPi β) - shPi (𝔞 β)‖ ≤ 4 * e := by
  obtain ⟨hα, h1⟩ := h𝔞 β hβ
  obtain ⟨hα', h2⟩ := h𝔞 (shPi β) (hQS β hβ)
  obtain ⟨α, hαd⟩ : ∃ α, α = 𝔞 β := ⟨_, rfl⟩
  obtain ⟨α', hαd'⟩ : ∃ α', α' = 𝔞 (shPi β) := ⟨_, rfl⟩
  rw [← hαd] at hα h1 ⊢
  rw [← hαd'] at hα' h2 ⊢
  have h3 : α' - shPi α = (g α' - g (shPi α)) - (2 : ℂ) • go α := by
    rw [hg α hα]
    have h4 : shPi β = β + (0, (π : ℂ)) := shPi_eq β
    have h5 : shPi α = α + (0, (π : ℂ)) := shPi_eq α
    have h6 : α' = shPi β + g α' := by rw [← h2]; abel
    have h7 : α = β + g α := by rw [← h1]; abel
    calc α' - shPi α = (shPi β + g α') - (β + g α + (0, (π : ℂ))) := by rw [← h6, ← h7, h5]
      _ = g α' - g α := by rw [h4]; abel
      _ = _ := by abel
  have h4 := hLip α' hα' (shPi α) (hPS α hα)
  have h5 := hgo α hα
  have h6 : ‖α' - shPi α‖ ≤ 1 / 2 * ‖α' - shPi α‖ + 2 * e := by
    calc ‖α' - shPi α‖ = ‖(g α' - g (shPi α)) - (2 : ℂ) • go α‖ := by rw [← h3]
      _ ≤ ‖g α' - g (shPi α)‖ + ‖(2 : ℂ) • go α‖ := norm_sub_le _ _
      _ ≤ _ := by
          rw [norm_smul, Complex.norm_ofNat]
          linarith
  linarith

end Separatrix.Dynamics
