module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Lemma A.5 in abstract form: the fixed point of `w = w₀ - B[N(w)]`

The equation (A.15) `w = w₀ - B[N(w)]` of Lemma A.5 in a complex Banach space `E`
(the space `X` of Section A.7), with a bounded operator `B` (`‖B‖ ≤ C_B`, in the paper
`C_B = 1 + C_P` by Lemma A.4) and `N(w) = Q(w, w)` for a bounded bilinear map `Q` (`‖Q‖ ≤ c`,
in the paper `c = C₃/(2κh)` by (m3), since `N(w) = w²/(2ψ₀²)`).

* `norm_BQ_le`, `norm_BQ_sub_le`: `‖B Q(d, a)‖ ≤ C_B c ‖d‖ ‖a‖` and
  `‖B Q(a, a) - B Q(b, b)‖ ≤ C_B c (‖a‖ + ‖b‖) ‖a - b‖`.
* `fixIter`: the iterations `w_0 = 0`, `w_{n+1} = w₀ - B Q(w_n, w_n)`;
  `fixIter_norm_le`, `fixIter_dist_le`, `fixIter_differentiableOn`: they stay in the ball of radius
  `ρ`, `‖w_{n+1} - w_n‖ ≤ ρ 4^{-n}`, and they are holomorphic in `z`.
* `lemma_A_5_abstract`: **if `‖w₀(z)‖ ≤ ρ/2` and `C_B c ρ ≤ 1/8`, the iterations converge uniformly
  to a solution `w(z)`, holomorphic in `z`, with `‖w‖ ≤ ρ` and `‖w‖ ≤ 2‖w₀‖`**.
* `lemma_A_5`: **Lemma A.5 with the constants of the paper**: `C_B = 1 + C_P`,
  `c = C₃/(2κh)`, `‖w₀(z)‖ ≤ C_P ‖g‖_* |z| h` for `|z| < R`, and `κ ≥ 8βC_P R‖g‖_*` with
  `β = (1 + C_P)C₃`; then `‖w(z)‖ ≤ 2C_P ‖g‖_* |z| h`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- `‖B Q(d, a)‖ ≤ C_B c ‖d‖ ‖a‖`. -/
theorem norm_BQ_le (B : E →L[ℂ] E) (Q : E →L[ℂ] E →L[ℂ] E) {CB c : ℝ} (hB : ‖B‖ ≤ CB)
    (hQ : ‖Q‖ ≤ c) (d a : E) : ‖B (Q d a)‖ ≤ CB * c * ‖d‖ * ‖a‖ := by
  have h1 := B.le_opNorm (Q d a)
  have h2 := Q.le_opNorm₂ d a
  have h3 : ‖Q‖ * ‖d‖ * ‖a‖ ≤ c * ‖d‖ * ‖a‖ := by gcongr
  calc ‖B (Q d a)‖ ≤ ‖B‖ * ‖Q d a‖ := h1
    _ ≤ CB * (c * ‖d‖ * ‖a‖) :=
        mul_le_mul hB (h2.trans h3) (norm_nonneg _) ((norm_nonneg B).trans hB)
    _ = CB * c * ‖d‖ * ‖a‖ := by ring

/-- `‖B Q(a, a) - B Q(b, b)‖ ≤ C_B c (‖a‖ + ‖b‖) ‖a - b‖`. -/
theorem norm_BQ_sub_le (B : E →L[ℂ] E) (Q : E →L[ℂ] E →L[ℂ] E) {CB c : ℝ} (hB : ‖B‖ ≤ CB)
    (hQ : ‖Q‖ ≤ c) (a b : E) :
    ‖B (Q a a) - B (Q b b)‖ ≤ CB * c * (‖a‖ + ‖b‖) * ‖a - b‖ := by
  have e : B (Q a a) - B (Q b b) = B (Q (a - b) a) + B (Q b (a - b)) := by
    simp only [map_sub, sub_apply]
    abel
  rw [e]
  have h1 := norm_BQ_le B Q hB hQ (a - b) a
  have h2 := norm_BQ_le B Q hB hQ b (a - b)
  calc ‖B (Q (a - b) a) + B (Q b (a - b))‖ ≤ ‖B (Q (a - b) a)‖ + ‖B (Q b (a - b))‖ :=
        norm_add_le _ _
    _ ≤ CB * c * ‖a - b‖ * ‖a‖ + CB * c * ‖b‖ * ‖a - b‖ := add_le_add h1 h2
    _ = CB * c * (‖a‖ + ‖b‖) * ‖a - b‖ := by ring

/-- The iterations `w_0 = 0`, `w_{n+1} = w₀ - B Q(w_n, w_n)`. -/
def fixIter (B : E →L[ℂ] E) (Q : E →L[ℂ] E →L[ℂ] E) (w₀ : ℂ → E) : ℕ → ℂ → E
  | 0 => fun _ => 0
  | n + 1 => fun z => w₀ z - B (Q (fixIter B Q w₀ n z) (fixIter B Q w₀ n z))

theorem fixIter_succ (B : E →L[ℂ] E) (Q : E →L[ℂ] E →L[ℂ] E) (w₀ : ℂ → E) (n : ℕ) (z : ℂ) :
    fixIter B Q w₀ (n + 1) z = w₀ z - B (Q (fixIter B Q w₀ n z) (fixIter B Q w₀ n z)) := rfl

/-- The iterations stay in the ball of radius `ρ`. -/
theorem fixIter_norm_le (B : E →L[ℂ] E) (Q : E →L[ℂ] E →L[ℂ] E) {CB c ρ : ℝ} (hB : ‖B‖ ≤ CB)
    (hQ : ‖Q‖ ≤ c) (hρ : 0 ≤ ρ) (hsmall : CB * c * ρ ≤ 1 / 8) {U : Set ℂ} {w₀ : ℂ → E}
    (hw₀b : ∀ z ∈ U, ‖w₀ z‖ ≤ ρ / 2) (n : ℕ) : ∀ z ∈ U, ‖fixIter B Q w₀ n z‖ ≤ ρ := by
  have hCB : 0 ≤ CB := (norm_nonneg B).trans hB
  have hc : 0 ≤ c := (norm_nonneg Q).trans hQ
  induction n with
  | zero =>
    intro z _
    change ‖(0 : E)‖ ≤ ρ
    rw [norm_zero]
    exact hρ
  | succ n ih =>
    intro z hz
    rw [fixIter_succ]
    have h1 := norm_BQ_le B Q hB hQ (fixIter B Q w₀ n z) (fixIter B Q w₀ n z)
    have h2 := ih z hz
    have hn := norm_nonneg (fixIter B Q w₀ n z)
    have h3 : CB * c * ‖fixIter B Q w₀ n z‖ * ‖fixIter B Q w₀ n z‖ ≤ CB * c * ρ * ρ := by
      have hCc : 0 ≤ CB * c := mul_nonneg hCB hc
      have h4 : ‖fixIter B Q w₀ n z‖ * ‖fixIter B Q w₀ n z‖ ≤ ρ * ρ := mul_le_mul h2 h2 hn hρ
      have h5 := mul_le_mul_of_nonneg_left h4 hCc
      linarith
    have h6 : CB * c * ρ * ρ ≤ ρ / 8 := by
      have := mul_le_mul_of_nonneg_right hsmall hρ
      linarith
    calc ‖w₀ z - B (Q (fixIter B Q w₀ n z) (fixIter B Q w₀ n z))‖
        ≤ ‖w₀ z‖ + ‖B (Q (fixIter B Q w₀ n z) (fixIter B Q w₀ n z))‖ := norm_sub_le _ _
      _ ≤ ρ / 2 + ρ / 8 := add_le_add (hw₀b z hz) (h1.trans (h3.trans h6))
      _ ≤ ρ := by linarith

/-- The iterations contract: `‖w_{n+1} - w_n‖ ≤ ρ 4^{-n}`. -/
theorem fixIter_dist_le (B : E →L[ℂ] E) (Q : E →L[ℂ] E →L[ℂ] E) {CB c ρ : ℝ} (hB : ‖B‖ ≤ CB)
    (hQ : ‖Q‖ ≤ c) (hρ : 0 ≤ ρ) (hsmall : CB * c * ρ ≤ 1 / 8) {U : Set ℂ} {w₀ : ℂ → E}
    (hw₀b : ∀ z ∈ U, ‖w₀ z‖ ≤ ρ / 2) (n : ℕ) :
    ∀ z ∈ U, ‖fixIter B Q w₀ (n + 1) z - fixIter B Q w₀ n z‖ ≤ ρ * (1 / 4) ^ n := by
  have hCB : 0 ≤ CB := (norm_nonneg B).trans hB
  have hc : 0 ≤ c := (norm_nonneg Q).trans hQ
  induction n with
  | zero =>
    intro z hz
    have e : fixIter B Q w₀ (0 + 1) z - fixIter B Q w₀ 0 z = w₀ z := by
      simp [fixIter]
    rw [e, pow_zero, mul_one]
    linarith [hw₀b z hz]
  | succ n ih =>
    intro z hz
    have e : fixIter B Q w₀ (n + 1 + 1) z - fixIter B Q w₀ (n + 1) z
        = (w₀ z - B (Q (fixIter B Q w₀ (n + 1) z) (fixIter B Q w₀ (n + 1) z)))
          - (w₀ z - B (Q (fixIter B Q w₀ n z) (fixIter B Q w₀ n z))) := rfl
    rw [e, sub_sub_sub_cancel_left, norm_sub_rev]
    have ha := fixIter_norm_le B Q hB hQ hρ hsmall hw₀b (n + 1) z hz
    have hb := fixIter_norm_le B Q hB hQ hρ hsmall hw₀b n z hz
    have hab := ih z hz
    have h1 := norm_BQ_sub_le B Q hB hQ (fixIter B Q w₀ (n + 1) z) (fixIter B Q w₀ n z)
    have h2 : CB * c * (‖fixIter B Q w₀ (n + 1) z‖ + ‖fixIter B Q w₀ n z‖) ≤ 1 / 4 := by
      have : CB * c * (‖fixIter B Q w₀ (n + 1) z‖ + ‖fixIter B Q w₀ n z‖) ≤ CB * c * (2 * ρ) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hCB hc)
      linarith
    calc ‖B (Q (fixIter B Q w₀ (n + 1) z) (fixIter B Q w₀ (n + 1) z))
          - B (Q (fixIter B Q w₀ n z) (fixIter B Q w₀ n z))‖
        ≤ CB * c * (‖fixIter B Q w₀ (n + 1) z‖ + ‖fixIter B Q w₀ n z‖)
          * ‖fixIter B Q w₀ (n + 1) z - fixIter B Q w₀ n z‖ := h1
      _ ≤ 1 / 4 * (ρ * (1 / 4) ^ n) := mul_le_mul h2 hab (norm_nonneg _) (by norm_num)
      _ = ρ * (1 / 4) ^ (n + 1) := by ring

/-- The iterations are holomorphic in `z`. -/
theorem fixIter_differentiableOn (B : E →L[ℂ] E) (Q : E →L[ℂ] E →L[ℂ] E) {U : Set ℂ}
    {w₀ : ℂ → E} (hw₀ : DifferentiableOn ℂ w₀ U) (n : ℕ) :
    DifferentiableOn ℂ (fixIter B Q w₀ n) U := by
  induction n with
  | zero => exact differentiableOn_const (0 : E)
  | succ n ih =>
    have h1 : DifferentiableOn ℂ (fun z => Q (fixIter B Q w₀ n z)) U :=
      Q.differentiable.comp_differentiableOn ih
    have h2 : DifferentiableOn ℂ (fun z => Q (fixIter B Q w₀ n z) (fixIter B Q w₀ n z)) U :=
      h1.clm_apply ih
    exact hw₀.sub (B.differentiable.comp_differentiableOn h2)

/-- **Lemma A.5 in abstract form**: let `‖B‖ ≤ C_B`, `‖Q‖ ≤ c`, `w₀` holomorphic on an open set
`U` with `‖w₀(z)‖ ≤ ρ/2`, and `C_B c ρ ≤ 1/8`. Then the iterations from `w = 0` converge uniformly
on `U` to a solution `w(z)` of `w = w₀ - B Q(w, w)`, holomorphic in `z`, with `‖w‖ ≤ ρ` and
`‖w‖ ≤ 2‖w₀‖`. -/
theorem lemma_A_5_abstract [CompleteSpace E] (B : E →L[ℂ] E) (Q : E →L[ℂ] E →L[ℂ] E)
    {CB c ρ : ℝ} (hB : ‖B‖ ≤ CB) (hQ : ‖Q‖ ≤ c) (hρ : 0 ≤ ρ) (hsmall : CB * c * ρ ≤ 1 / 8)
    {U : Set ℂ} (hU : IsOpen U) {w₀ : ℂ → E} (hw₀ : DifferentiableOn ℂ w₀ U)
    (hw₀b : ∀ z ∈ U, ‖w₀ z‖ ≤ ρ / 2) :
    ∃ w : ℂ → E, DifferentiableOn ℂ w U ∧ ∀ z ∈ U,
      w z = w₀ z - B (Q (w z) (w z)) ∧ ‖w z‖ ≤ ρ ∧ ‖w z‖ ≤ 2 * ‖w₀ z‖ := by
  have hCB : 0 ≤ CB := (norm_nonneg B).trans hB
  have hc : 0 ≤ c := (norm_nonneg Q).trans hQ
  have hgeo : ∀ z ∈ U, ∀ n, dist (fixIter B Q w₀ n z) (fixIter B Q w₀ (n + 1) z)
      ≤ ρ * (1 / 4) ^ n := by
    intro z hz n
    rw [dist_comm, dist_eq_norm]
    exact fixIter_dist_le B Q hB hQ hρ hsmall hw₀b n z hz
  obtain ⟨w, hw⟩ : ∃ w : ℂ → E, w = fun z => limUnder atTop (fun n => fixIter B Q w₀ n z) :=
    ⟨_, rfl⟩
  have hlim : ∀ z ∈ U, Tendsto (fun n => fixIter B Q w₀ n z) atTop (𝓝 (w z)) := by
    intro z hz
    rw [hw]
    exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric (1 / 4) ρ (by norm_num) (hgeo z hz)))
  have hunif : TendstoUniformlyOn (fun n => fixIter B Q w₀ n) w atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h0 : Tendsto (fun n : ℕ => ρ * (1 / 4 : ℝ) ^ n / (1 - 1 / 4)) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1)).const_mul ρ).div_const (1 - 1 / 4)
      rw [mul_zero, zero_div] at this
      exact this
    filter_upwards [h0.eventually (gt_mem_nhds hε)] with n hn z hz
    rw [dist_comm]
    exact lt_of_le_of_lt (dist_le_of_le_geometric_of_tendsto (1 / 4) ρ (by norm_num)
      (hgeo z hz) (hlim z hz) n) hn
  have hdiff : DifferentiableOn ℂ w U :=
    hunif.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun n => fixIter_differentiableOn B Q hw₀ n) hU
  refine ⟨w, hdiff, fun z hz => ?_⟩
  have hcont : Continuous (fun a : E => w₀ z - B (Q a a)) :=
    continuous_const.sub (B.continuous.comp (Q.continuous.clm_apply continuous_id))
  have h1 : Tendsto (fun n => w₀ z - B (Q (fixIter B Q w₀ n z) (fixIter B Q w₀ n z))) atTop
      (𝓝 (w z)) := (hlim z hz).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n => w₀ z - B (Q (fixIter B Q w₀ n z) (fixIter B Q w₀ n z))) atTop
      (𝓝 (w₀ z - B (Q (w z) (w z)))) := (hcont.tendsto (w z)).comp (hlim z hz)
  have hfix : w z = w₀ z - B (Q (w z) (w z)) := tendsto_nhds_unique h1 h2
  have hwz : ‖w z‖ ≤ ρ :=
    le_of_tendsto' (hlim z hz).norm (fun n => fixIter_norm_le B Q hB hQ hρ hsmall hw₀b n z hz)
  refine ⟨hfix, hwz, ?_⟩
  have h3 := norm_BQ_le B Q hB hQ (w z) (w z)
  have hn := norm_nonneg (w z)
  have h4 : CB * c * ‖w z‖ * ‖w z‖ ≤ 1 / 8 * ‖w z‖ := by
    have h5 : CB * c * ‖w z‖ ≤ CB * c * ρ := mul_le_mul_of_nonneg_left hwz (mul_nonneg hCB hc)
    have := mul_le_mul_of_nonneg_right (h5.trans hsmall) hn
    linarith
  have h6 : ‖w z‖ ≤ ‖w₀ z‖ + ‖B (Q (w z) (w z))‖ := by
    calc ‖w z‖ = ‖w₀ z - B (Q (w z) (w z))‖ := congrArg norm hfix
      _ ≤ _ := norm_sub_le _ _
  have hn0 := norm_nonneg (w₀ z)
  linarith

/-- The smallness condition of Lemma A.5 with the constants of the paper:
`(1 + C_P) (C₃/(2κh)) (2C_P R‖g‖_* h) ≤ 1/8` when `κ ≥ 8βC_P R‖g‖_*`, `β = (1 + C_P)C₃`. -/
theorem lemma_A_5_small {CP C₃ κ h R g : ℝ} (hκ : 0 < κ) (hh : 0 < h)
    (hκ0 : 8 * ((1 + CP) * C₃) * CP * R * g ≤ κ) :
    (1 + CP) * (C₃ / (2 * κ * h)) * (2 * CP * R * g * h) ≤ 1 / 8 := by
  have e : (1 + CP) * (C₃ / (2 * κ * h)) * (2 * CP * R * g * h)
      = (1 + CP) * C₃ * CP * R * g / κ := by
    field_simp
  rw [e, div_le_iff₀ hκ]
  linarith

/-- **Lemma A.5** with the constants of the paper: `‖B‖ ≤ 1 + C_P`, `‖Q‖ ≤ C₃/(2κh)`,
`w₀` holomorphic for `|z| < R` with `‖w₀(z)‖ ≤ C_P ‖g‖_* |z| h`, and `κ ≥ 8βC_P R‖g‖_*` with
`β = (1 + C_P)C₃`. Then `w = w₀ - B[N(w)]`, `N(w) = Q(w, w)`, has a solution holomorphic in `z`
for `|z| < R` with `‖w(z)‖ ≤ 2C_P ‖g‖_* |z| h`. -/
theorem lemma_A_5 [CompleteSpace E] (B : E →L[ℂ] E) (Q : E →L[ℂ] E →L[ℂ] E)
    {CP C₃ κ h R g : ℝ} (hB : ‖B‖ ≤ 1 + CP) (hQ : ‖Q‖ ≤ C₃ / (2 * κ * h)) (hCP : 0 ≤ CP)
    (hκ : 0 < κ) (hh : 0 < h) (hg : 0 ≤ g) (hR : 0 ≤ R)
    (hκ0 : 8 * ((1 + CP) * C₃) * CP * R * g ≤ κ) {w₀ : ℂ → E}
    (hw₀ : DifferentiableOn ℂ w₀ (Metric.ball 0 R))
    (hw₀b : ∀ z ∈ Metric.ball (0 : ℂ) R, ‖w₀ z‖ ≤ CP * g * ‖z‖ * h) :
    ∃ w : ℂ → E, DifferentiableOn ℂ w (Metric.ball 0 R) ∧ ∀ z ∈ Metric.ball (0 : ℂ) R,
      w z = w₀ z - B (Q (w z) (w z)) ∧ ‖w z‖ ≤ 2 * CP * g * ‖z‖ * h := by
  have hρ : 0 ≤ 2 * CP * R * g * h := by positivity
  have hb : ∀ z ∈ Metric.ball (0 : ℂ) R, ‖w₀ z‖ ≤ 2 * CP * R * g * h / 2 := by
    intro z hz
    have hz' : ‖z‖ < R := by rwa [Metric.mem_ball, dist_zero_right] at hz
    have h1 : CP * g * ‖z‖ * h ≤ CP * g * R * h := by
      have : 0 ≤ CP * g := mul_nonneg hCP hg
      have h2 := mul_le_mul_of_nonneg_left hz'.le this
      exact mul_le_mul_of_nonneg_right h2 hh.le
    calc ‖w₀ z‖ ≤ CP * g * ‖z‖ * h := hw₀b z hz
      _ ≤ CP * g * R * h := h1
      _ = 2 * CP * R * g * h / 2 := by ring
  obtain ⟨w, hd, hw⟩ := lemma_A_5_abstract B Q hB hQ hρ (lemma_A_5_small hκ hh hκ0)
    Metric.isOpen_ball hw₀ hb
  refine ⟨w, hd, fun z hz => ⟨(hw z hz).1, ?_⟩⟩
  calc ‖w z‖ ≤ 2 * ‖w₀ z‖ := (hw z hz).2.2
    _ ≤ 2 * (CP * g * ‖z‖ * h) := by linarith [hw₀b z hz]
    _ = 2 * CP * g * ‖z‖ * h := by ring

end Separatrix.Dynamics
