module

public import Separatrix.Dynamics.SharpRange22

/-!
# The solution of the Hamilton–Jacobi equation to the second order in the weak amplitude

An addition to the paper, used in `Dynamics/SharpThreshold.lean`. For the profile `K = 1 + τv` (no
strong term) the modes of the solution at a fixed `h` are
`T₁,k = τ v_k G_λ[ψ₀²/2] - τ² G_λ[N₂,k] + O(τ³)`, `λ = k · ω`, where `N₂` is the quadratic term with
the first approximation `W¹_k = v_k B_λ[ψ₀²/2]`.

* `Two.N2`: the modes `N₂,k`.
* `Two.second_order_modes`: **the expansion of the modes** with a summable remainder.
* `Two.hes_series`: the second derivatives of `𝒟(0, ·)` at zero as series over the modes.
* `Two.schwarz_pow`: the lemma of Schwarz for a zero of order `n`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric

namespace Two

/-- The modes of the quadratic term with the first approximation. -/
def N2 (v : ℤ × ℤ → ℂ) (ω : ℝ × ℝ) (k : ℤ × ℤ) (u : ℂ) : ℂ :=
  (∑' l, w0T v ω l u * w0T v ω (k - l) u) / (2 * psi0 u ^ 2)

theorem w0T_eq (c : ℤ × ℤ → ℂ) (ω : ℝ × ℝ) (k : ℤ × ℤ) (u : ℂ) :
    w0T c ω k u = c k * Blam (lamK ω k) (AC 1) u := by
  unfold w0T
  rw [AC_eq_mul, Blam_const_mul]

/-- **The modes of the solution to the second order in `τ`** at fixed `κ, h, ω`. -/
theorem second_order_modes {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) {κ h σ : ℝ} (hh : 0 < h)
    (hh1 : h ≤ 1) (hκh : 0 < κ * h) (hκh1 : κ * h ≤ 1) (hσ : 0 ≤ σ) (ω : ℝ × ℝ) {v : ℤ × ℤ → ℂ}
    (hv : Summable fun k => wtS σ k * ‖v k‖) :
    ∃ C r₀ : ℝ, 0 ≤ C ∧ 0 < r₀ ∧ ∀ τ : ℂ, ‖τ‖ ≤ r₀ → ∃ r : ℤ × ℤ → ℝ, (∀ k, 0 ≤ r k) ∧
      Summable (fun k => wtS σ k * r k) ∧ nrmS σ r ≤ C * ‖τ‖ ^ 3 ∧
      (∃ S S' : ℤ × ℤ → ℝ, Modes (fun k => τ * v k) ω (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) σ S S') ∧
      ∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖T1T (fun k => τ * v k) ω k u
        - (τ * (v k * Glam (lamK ω k) (AC 1) u) - τ ^ 2 * Glam (lamK ω k) (N2 v ω k) u)‖
          ≤ mWeight u * r k := by
  obtain ⟨K₀, C₁, hK₀, hC₁, hmain⟩ := two_modes hϱ1 hϱ
  obtain ⟨CA, hCA, hw0⟩ := w0T_dom hϱ1 hϱ
  obtain ⟨CG, hCG, hG⟩ := Glam_props hϱ1 hϱ
  obtain ⟨CG', hCG', hB⟩ := Blam_props hϱ1 hϱ
  obtain ⟨C₃, hC₃, hm3⟩ := weight_m3 hϱ1 hϱ
  obtain ⟨M₁, hM₁, hmbd⟩ := mWeight_bounded_D hϱ1 hϱ
  have hm : ∀ u, 0 ≤ mWeight u := mWeight_nonneg
  obtain ⟨V, hV⟩ : ∃ V, V = nrmS σ fun k => ‖v k‖ := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := hV ▸ nrmS_nonneg fun k => norm_nonneg _
  obtain ⟨q, hq⟩ : ∃ q : ℂ → ℂ, q = fun u => (2 * psi0 u ^ 2)⁻¹ := ⟨_, rfl⟩
  obtain ⟨c₃, hc₃⟩ : ∃ x, x = C₃ / (2 * (κ * h)) := ⟨_, rfl⟩
  have hc₃0 : 0 ≤ c₃ := by rw [hc₃]; positivity
  have hψ : ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, psi0 u ≠ 0 := fun u hu =>
    div_ne_zero two_ne_zero (cosh_ne_zero_of_D hϱ1.le hκh.le hu)
  have hqd : DifferentiableOn ℂ q (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) := by
    rw [hq]
    exact (((psi0_differentiableOn hϱ1 hκh.le).pow 2).const_mul 2).inv fun u hu =>
      mul_ne_zero two_ne_zero (pow_ne_zero 2 (hψ u hu))
  have hqm : ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖q u‖ * mWeight u ≤ c₃ := by
    intro u hu
    have h1 : 0 < ‖psi0 u‖ := norm_pos_iff.mpr (hψ u hu)
    have h2 := hm3 κ h hκh hκh1 u hu
    rw [hq, hc₃]
    simp only
    rw [norm_inv, norm_mul, norm_pow, Complex.norm_ofNat, mWeight]
    calc (2 * ‖psi0 u‖ ^ 2)⁻¹ * (‖psi0 u‖ ^ 2 * (1 + ‖Complex.tanh u‖))
        = (1 + ‖Complex.tanh u‖) / 2 := by field_simp
      _ ≤ C₃ / (κ * h) / 2 := by gcongr
      _ = C₃ / (2 * (κ * h)) := by field_simp
  obtain ⟨C, hC⟩ : ∃ x, x = CG * (c₃ * ((1 + CG') * (c₃ * (C₁ * V * (C₁ * V))) * (C₁ * V))
      + c₃ * (CA * V * ((1 + CG') * (c₃ * (C₁ * V * (C₁ * V)))))) := ⟨_, rfl⟩
  refine ⟨C, κ * h / (K₀ * (V + 1)), by rw [hC]; positivity, by positivity, fun τ hτ => ?_⟩
  have hb0 : ∀ k, 0 ≤ ‖τ‖ * ‖v k‖ := fun k => by positivity
  have hbs : Summable fun k => wtS σ k * (‖τ‖ * ‖v k‖) :=
    (hv.mul_left ‖τ‖).congr fun k => by ring
  have hbn : nrmS σ (fun k => ‖τ‖ * ‖v k‖) = ‖τ‖ * V := by rw [nrmS_smul, hV]
  have hzs : Summable fun k : ℤ × ℤ => wtS σ k * (0 : ℝ) := by simp
  have hzn : nrmS σ (fun _ => (0 : ℝ)) = 0 := by unfold nrmS; simp
  obtain ⟨S, S', hS0, hS'0, hSs, hS's, hnS, -, hone, -⟩ := hmain κ h σ hh hh1 hκh hκh1 hσ ω
    (fun _ => 0) (fun k => ‖τ‖ * ‖v k‖) (fun _ => le_rfl) hb0 (fun k hk => absurd rfl hk) hzs hbs
    (by
      rw [hzn, hbn, mul_zero, zero_add]
      rw [le_div_iff₀ (by positivity)] at hτ
      have : 0 ≤ ‖τ‖ * K₀ := by positivity
      nlinarith)
  rw [hzn, hbn, mul_zero, zero_add] at hnS
  obtain ⟨c, hcdef⟩ : ∃ c : ℤ × ℤ → ℂ, c = fun k => τ * v k := ⟨_, rfl⟩
  have hcb : ∀ k, ‖c k‖ ≤ 0 + ‖τ‖ * ‖v k‖ := fun k => by rw [hcdef, zero_add, norm_mul]
  obtain ⟨h1, h2, h3, h4⟩ := hone c hcb
  have H : Modes c ω (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) σ S S' := ⟨hS0, hS'0, hSs, hS's, h1, h2, h3, h4⟩
  -- the domination of the modes and of the first approximation
  have dW : Dom (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) mWeight σ (WT c ω) S :=
    ⟨hS0, hSs, H.holoW isOpen_D, h3⟩
  obtain ⟨S₀, hS₀⟩ : ∃ S₀ : ℤ × ℤ → ℝ, S₀ = fun k => CA * (h * 0 + ‖τ‖ * ‖v k‖) := ⟨_, rfl⟩
  have dW0 : Dom (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) mWeight σ (w0T c ω) S₀ := by
    rw [hS₀]
    exact hw0 κ h σ hh hκh ω c (fun _ => 0) (fun k => ‖τ‖ * ‖v k‖) (fun _ => le_rfl) hb0 hcb
      (fun k hk => absurd rfl hk) hzs hbs
  have hnS₀ : nrmS σ S₀ = CA * (‖τ‖ * V) := by
    rw [hS₀, nrmS_smul]
    simp only [mul_zero, zero_add]
    rw [hbn]
  have hmb := hmbd κ h hκh
  have dN : Dom (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) mWeight σ (bil q (WT c ω) (WT c ω))
      (fun k => c₃ * convS S S k) := Dom.of_bil hσ isOpen_D hm hmb hc₃0 hqd hqm dW dW
  have dN0 : Dom (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) mWeight σ (bil q (w0T c ω) (w0T c ω))
      (fun k => c₃ * convS S₀ S₀ k) := Dom.of_bil hσ isOpen_D hm hmb hc₃0 hqd hqm dW0 dW0
  have eN : ∀ k u, NT c ω k u = bil q (WT c ω) (WT c ω) k u := fun k u => by
    unfold NT bil
    rw [hq, div_eq_inv_mul]
  -- `W - W¹ = -B[N(W)]`
  obtain ⟨Q, hQ⟩ : ∃ Q : ℤ × ℤ → ℝ, Q = fun k => (1 + CG') * (c₃ * convS S S k) := ⟨_, rfl⟩
  have dd : Dom (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) mWeight σ (fun k u => WT c ω k u - w0T c ω k u) Q := by
    have h5 := (Dom.B (Bop := fun k => Blam (lamK ω k)) (by positivity : 0 ≤ 1 + CG')
      (fun k f S hS hf hfb => hB κ h hκh (lamK ω k) f S hS hf hfb) dN).neg
    rw [hQ]
    refine h5.congr fun k u hu => ?_
    rw [WT_eq_Blam H k hu, w0T_eq, sub_sub_cancel_left]
    congr 1
    exact Blam_congr hϱ _ (fun v _ => eN k v) hu
  have hnQ : nrmS σ Q ≤ (1 + CG') * (c₃ * (C₁ * V * (C₁ * V))) * ‖τ‖ ^ 2 := by
    rw [hQ, nrmS_smul, nrmS_smul]
    have h5 := nrmS_convS_le hσ hS0 hS0 hSs hSs
    have h6 : nrmS σ S * nrmS σ S ≤ (C₁ * (‖τ‖ * V)) * (C₁ * (‖τ‖ * V)) :=
      mul_le_mul hnS hnS (nrmS_nonneg hS0) (by positivity)
    calc (1 + CG') * (c₃ * nrmS σ (convS S S))
        ≤ (1 + CG') * (c₃ * ((C₁ * (‖τ‖ * V)) * (C₁ * (‖τ‖ * V)))) := by
          gcongr
          exact h5.trans h6
      _ = _ := by ring
  have hnQ0 : 0 ≤ nrmS σ Q := nrmS_nonneg dd.nonneg
  -- the difference of the quadratic terms
  have dR := (Dom.of_bil hσ isOpen_D hm hmb hc₃0 hqd hqm dd dW).add
    (Dom.of_bil hσ isOpen_D hm hmb hc₃0 hqd hqm dW0 dd)
  obtain ⟨-, hs1, hn1⟩ := weighted_conv_le hσ dd.nonneg hS0 dd.summ hSs
  obtain ⟨-, hs2, hn2⟩ := weighted_conv_le hσ dW0.nonneg dd.nonneg dW0.summ dd.summ
  refine ⟨fun k => CG * (c₃ * convS Q S k + c₃ * convS S₀ Q k), fun k =>
    mul_nonneg hCG (dR.nonneg k), (dR.summ.mul_left CG).congr fun k => by ring, ?_,
    ⟨S, S', hcdef ▸ H⟩, fun k u hu => ?_⟩
  · rw [nrmS_smul, nrmS_add ((hs1.mul_left c₃).congr fun k => by unfold convS; ring)
      ((hs2.mul_left c₃).congr fun k => by unfold convS; ring), nrmS_smul, nrmS_smul]
    have h5 : nrmS σ (convS Q S) ≤ nrmS σ Q * nrmS σ S := hn1
    have h6 : nrmS σ (convS S₀ Q) ≤ nrmS σ S₀ * nrmS σ Q := hn2
    have h7 : nrmS σ Q * nrmS σ S
        ≤ (1 + CG') * (c₃ * (C₁ * V * (C₁ * V))) * ‖τ‖ ^ 2 * (C₁ * (‖τ‖ * V)) :=
      mul_le_mul hnQ hnS (nrmS_nonneg hS0) (by positivity)
    have h8 : nrmS σ S₀ * nrmS σ Q
        ≤ CA * (‖τ‖ * V) * ((1 + CG') * (c₃ * (C₁ * V * (C₁ * V))) * ‖τ‖ ^ 2) := by
      rw [hnS₀]
      exact mul_le_mul_of_nonneg_left hnQ (by positivity)
    calc CG * (c₃ * nrmS σ (convS Q S) + c₃ * nrmS σ (convS S₀ Q))
        ≤ CG * (c₃ * ((1 + CG') * (c₃ * (C₁ * V * (C₁ * V))) * ‖τ‖ ^ 2 * (C₁ * (‖τ‖ * V)))
          + c₃ * (CA * (‖τ‖ * V) * ((1 + CG') * (c₃ * (C₁ * V * (C₁ * V))) * ‖τ‖ ^ 2))) := by
          gcongr
          · exact h5.trans h7
          · exact h6.trans h8
      _ = C * ‖τ‖ ^ 3 := by rw [hC]; ring
  · -- the modes `T₁,k`
    have hRk := dR.bound k
    have e1 : Glam (lamK ω k) (NT c ω k) u - Glam (lamK ω k) (bil q (w0T c ω) (w0T c ω) k) u
        = Glam (lamK ω k) (fun u => bil q (fun k u => WT c ω k u - w0T c ω k u) (WT c ω) k u
          + bil q (w0T c ω) (fun k u => WT c ω k u - w0T c ω k u) k u) u := by
      rw [show NT c ω k = bil q (WT c ω) (WT c ω) k from funext (eN k),
        ← Glam_sub hϱ1 hϱ hκh (lamK ω k) (dN.nonneg k) (dN0.nonneg k) (dN.holo k) (dN0.holo k)
          (dN.bound k) (dN0.bound k) hu]
      exact Glam_congr hϱ _ (fun w hw => bil_sub hσ hm dW dW0 k hw) hu
    have e2 : Glam (lamK ω k) (bil q (w0T c ω) (w0T c ω) k) u
        = τ ^ 2 * Glam (lamK ω k) (N2 v ω k) u := by
      rw [← Glam_const_mul]
      congr 1
      funext w
      unfold bil N2
      have e3 : ∀ l, w0T c ω l w * w0T c ω (k - l) w
          = τ ^ 2 * (w0T v ω l w * w0T v ω (k - l) w) := fun l => by
        rw [w0T_eq, w0T_eq, w0T_eq, w0T_eq, hcdef]
        ring
      simp_rw [e3]
      rw [tsum_mul_left, hq]
      ring
    have e4 : T1T c ω k u = τ * (v k * Glam (lamK ω k) (AC 1) u)
        - Glam (lamK ω k) (NT c ω k) u := by
      unfold T1T
      rw [AC_eq_mul, Glam_const_mul, hcdef]
      ring
    have h5 := (hG κ h hκh (lamK ω k) _ _ (dR.nonneg k) (dR.holo k) (dR.bound k) u hu).2.1
    rw [← hcdef, e4, ← e2]
    have e5 : τ * (v k * Glam (lamK ω k) (AC 1) u) - Glam (lamK ω k) (NT c ω k) u
        - (τ * (v k * Glam (lamK ω k) (AC 1) u)
          - Glam (lamK ω k) (bil q (w0T c ω) (w0T c ω) k) u)
        = -(Glam (lamK ω k) (NT c ω k) u - Glam (lamK ω k) (bil q (w0T c ω) (w0T c ω) k) u) := by
      ring
    rw [e5, norm_neg, e1]
    refine h5.trans (le_of_eq ?_)
    ring

/-! ## The second derivatives of `𝒟(0, ·)` as series -/

/-- `Σ_k a_k (e^{ik·α} + s e^{-ik·α})`, `s = ±1`, and its partial derivatives on the strip
`|Im α| < σ`. -/
theorem hasDerivAt_eK_series {σ : ℝ} {a : ℤ × ℤ → ℂ} (ha : Summable fun k => wtS σ k * ‖a k‖)
    {s : ℂ} (hs : ‖s‖ ≤ 1) {x θ : ℂ} (hx : |x.im| < σ) (hθ : |θ.im| < σ) :
    HasDerivAt (fun x' => ∑' k, a k * (eK k (x', θ) + s * eK (-k) (x', θ)))
        (∑' k, a k * (I * k.1) * (eK k (x, θ) + -s * eK (-k) (x, θ))) x ∧
      HasDerivAt (fun θ' => ∑' k, a k * (eK k (x, θ') + s * eK (-k) (x, θ')))
        (∑' k, a k * (I * k.2) * (eK k (x, θ) + -s * eK (-k) (x, θ))) θ := by
  have hb : ∀ k, ∀ α ∈ polyStrip σ, ‖a k * (eK k α + s * eK (-k) α)‖ ≤ 2 * (wtS σ k * ‖a k‖) := by
    intro k α hα
    have h1 := norm_eK_le hα k
    have h2 := norm_eK_le hα (-k)
    have h3 : wtS σ (-k) = wtS σ k := by
      unfold wtS kabs
      simp
    rw [h3] at h2
    rw [norm_mul]
    calc ‖a k‖ * ‖eK k α + s * eK (-k) α‖ ≤ ‖a k‖ * (wtS σ k + 1 * wtS σ k) := by
          refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h1 ?_))
            (norm_nonneg _)
          rw [norm_mul]
          exact mul_le_mul hs h2 (norm_nonneg _) zero_le_one
      _ = _ := by ring
  constructor
  · refine (hasDerivAt_tsum2 (isOpen_strip σ) (ha.mul_left 2)
      (F := fun k x' => a k * (eK k (x', θ) + s * eK (-k) (x', θ)))
      (G := fun k x' => a k * (I * k.1) * (eK k (x', θ) + -s * eK (-k) (x', θ)))
      (fun k x' _ => ?_) (fun k x' hx' => hb k _ ⟨hx', hθ⟩) hx).1
    refine (((hasDerivAt_eK_fst k x' θ).add ((hasDerivAt_eK_fst (-k) x' θ).const_mul s)).const_mul
      (a k)).congr_deriv ?_
    rw [Prod.fst_neg]
    push_cast
    ring
  · refine (hasDerivAt_tsum2 (isOpen_strip σ) (ha.mul_left 2)
      (F := fun k θ' => a k * (eK k (x, θ') + s * eK (-k) (x, θ')))
      (G := fun k θ' => a k * (I * k.2) * (eK k (x, θ') + -s * eK (-k) (x, θ')))
      (fun k θ' _ => ?_) (fun k θ' hθ' => hb k _ ⟨hx, hθ'⟩) hθ).1
    refine (((hasDerivAt_eK_snd k x θ').add ((hasDerivAt_eK_snd (-k) x θ').const_mul s)).const_mul
      (a k)).congr_deriv ?_
    rw [Prod.snd_neg]
    push_cast
    ring

/-- `|k_i| e^{|k|/2} ≤ 2 e^{|k|}` and `|k_i| ≤ 2 e^{|k|/2}`. -/
theorem summable_mul_k {a : ℤ × ℤ → ℂ} (ha : Summable fun k => wtS 1 k * ‖a k‖) :
    (Summable fun k : ℤ × ℤ => wtS (1 / 2) k * ‖a k * (I * k.1)‖) ∧
      Summable fun k : ℤ × ℤ => wtS (1 / 2) k * ‖a k * (I * k.2)‖ := by
  have key : ∀ (k : ℤ × ℤ) (n : ℤ), |(n : ℝ)| ≤ kabs k →
      wtS (1 / 2) k * ‖a k * (I * n)‖ ≤ 2 * (wtS 1 k * ‖a k‖) := by
    intro k n hn
    have h1 : kabs k / 2 ≤ Real.exp (1 / 2 * kabs k) := by
      have := Real.add_one_le_exp (1 / 2 * kabs k)
      linarith
    have h2 : wtS 1 k = wtS (1 / 2) k * Real.exp (1 / 2 * kabs k) := by
      unfold wtS
      rw [← Real.exp_add]
      congr 1
      ring
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, h2]
    have h3 := (wtS_pos (1 / 2) k).le
    calc wtS (1 / 2) k * (‖a k‖ * |(n : ℝ)|) ≤ wtS (1 / 2) k * (‖a k‖
          * (2 * Real.exp (1 / 2 * kabs k))) := by
          gcongr
          linarith
      _ = _ := by ring
  have h0 : ∀ (k : ℤ × ℤ) (n : ℤ), 0 ≤ wtS (1 / 2) k * ‖a k * (I * n)‖ := fun k n =>
    mul_nonneg (wtS_pos _ k).le (norm_nonneg _)
  exact ⟨(ha.mul_left 2).of_nonneg_of_le (fun k => h0 k k.1) fun k => key k k.1 (by
      unfold kabs
      linarith [abs_nonneg (k.2 : ℝ)]),
    (ha.mul_left 2).of_nonneg_of_le (fun k => h0 k k.2) fun k => key k k.2 (by
      unfold kabs
      linarith [abs_nonneg (k.1 : ℝ)])⟩

/-- **The second derivatives of `𝒟(0, ·)` at zero** through the modes `T₁,k(0)`. -/
theorem hes_series {c : ℤ × ℤ → ℂ} {ω : ℝ × ℝ}
    (ha : Summable fun k => wtS 1 k * ‖T1T c ω k 0‖) :
    hes12 (Dsym (TF c ω) 0) = -2 * ∑' k : ℤ × ℤ, (k.1 * k.2 : ℂ) * T1T c ω k 0 ∧
      hes22 (Dsym (TF c ω) 0) = -2 * ∑' k : ℤ × ℤ, (k.2 : ℂ) ^ 2 * T1T c ω k 0 := by
  obtain ⟨a, haa⟩ : ∃ a : ℤ × ℤ → ℂ, a = fun k => T1T c ω k 0 := ⟨_, rfl⟩
  have ha' : Summable fun k => wtS 1 k * ‖a k‖ := by rw [haa]; exact ha
  obtain ⟨hb1, hb2⟩ := summable_mul_k ha'
  have hone : ‖(1 : ℂ)‖ ≤ 1 := by rw [norm_one]
  have hneg : ‖(-1 : ℂ)‖ ≤ 1 := by rw [norm_neg, norm_one]
  -- the series of `𝒟(0, ·)`
  have hD : ∀ x θ : ℂ, |x.im| < 1 → |θ.im| < 1 → Dsym (TF c ω) 0 (x, θ)
      = ∑' k, a k * (eK k (x, θ) + 1 * eK (-k) (x, θ)) := by
    intro x θ hx hθ
    have e1 : ∀ k : ℤ × ℤ, eK k (-(x, θ)) = eK (-k) (x, θ) := fun k => by
      unfold eK
      congr 1
      simp only [Prod.fst_neg, Prod.snd_neg]
      push_cast
      ring
    have hs : ∀ α ∈ polyStrip 1, Summable fun k => a k * eK k α := fun α hα => by
      refine Summable.of_norm_bounded ha' fun k => ?_
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (norm_eK_le hα k) (norm_nonneg _)
    have hmem : ((x, θ) : ℂ × ℂ) ∈ polyStrip 1 := ⟨hx, hθ⟩
    have h1 := hs _ hmem
    have h2 := hs _ (neg_mem_polyStrip hmem)
    unfold Dsym TF
    simp only [neg_zero, Complex.tanh_zero, mul_zero, zero_add]
    rw [haa] at h1 h2 ⊢
    rw [← h1.tsum_add h2]
    refine tsum_congr fun k => ?_
    rw [e1]
    ring
  have h0 : |(0 : ℂ).im| < 1 := by simp
  have h0' : |(0 : ℂ).im| < 1 / 2 := by simp
  have hev : ∀ᶠ θ : ℂ in 𝓝 0, |θ.im| < 1 / 2 := (isOpen_strip (1 / 2)).mem_nhds h0'
  have e0 : ∀ k : ℤ × ℤ, eK k (0, 0) = 1 := fun k => by simp [eK]
  constructor
  · have h1 : (fun θ => deriv (fun x => Dsym (TF c ω) 0 (x, θ)) 0) =ᶠ[𝓝 0]
        fun θ => ∑' k, a k * (I * k.1) * (eK k (0, θ) + -1 * eK (-k) (0, θ)) := by
      filter_upwards [hev] with θ hθ
      have hθ1 : |θ.im| < 1 := by linarith
      have h2 := (hasDerivAt_eK_series ha' hone h0 hθ1).1
      refine (h2.congr_of_eventuallyEq ?_).deriv
      filter_upwards [(isOpen_strip 1).mem_nhds h0] with x hx
      exact hD x θ hx hθ1
    unfold hes12
    rw [h1.deriv_eq, (hasDerivAt_eK_series hb1 hneg h0' h0').2.deriv, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [e0, e0, haa]
    linear_combination (2 * k.1 * k.2 * T1T c ω k 0 : ℂ) * I_mul_I
  · have h1 : (deriv fun θ => Dsym (TF c ω) 0 (0, θ)) =ᶠ[𝓝 0]
        fun θ => ∑' k, a k * (I * k.2) * (eK k (0, θ) + -1 * eK (-k) (0, θ)) := by
      filter_upwards [hev] with θ hθ
      have hθ1 : |θ.im| < 1 := by linarith
      have h2 := (hasDerivAt_eK_series ha' hone h0 hθ1).2
      refine (h2.congr_of_eventuallyEq ?_).deriv
      filter_upwards [(isOpen_strip 1).mem_nhds hθ1] with θ' hθ'
      exact hD 0 θ' h0 hθ'
    unfold hes22
    rw [h1.deriv_eq, (hasDerivAt_eK_series hb2 hneg h0' h0').2.deriv, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [e0, e0, haa]
    linear_combination (2 * k.2 * k.2 * T1T c ω k 0 : ℂ) * I_mul_I

/-! ## The lemma of Schwarz -/

/-- **The lemma of Schwarz for a zero of order `n`**: if `g` is holomorphic and `|g| ≤ B` for
`|τ| < r` and `g = O(τⁿ)` at zero, then `|g(τ)| ≤ B (2|τ|/r)ⁿ`. -/
theorem schwarz_pow {r : ℝ} (hr : 0 < r) (n : ℕ) : ∀ (g : ℂ → ℂ) (B : ℝ),
    DifferentiableOn ℂ g (ball 0 r) → (∀ τ ∈ ball (0 : ℂ) r, ‖g τ‖ ≤ B) →
    (∃ C₀ : ℝ, ∀ᶠ τ in 𝓝[≠] (0 : ℂ), ‖g τ‖ ≤ C₀ * ‖τ‖ ^ n) →
    ∀ τ ∈ ball (0 : ℂ) r, ‖g τ‖ ≤ B * (2 * ‖τ‖ / r) ^ n := by
  induction n with
  | zero =>
    intro g B _ hB _ τ hτ
    rw [pow_zero, mul_one]
    exact hB τ hτ
  | succ n ih =>
    intro g B hg hB hO τ hτ
    obtain ⟨C₀, hC₀⟩ := hO
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
    have hnh : ball (0 : ℂ) r ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds h0
    have hg0 : g 0 = 0 := by
      have h1 : Tendsto (fun τ => ‖g τ‖) (𝓝[≠] 0) (𝓝 ‖g 0‖) :=
        ((hg.continuousOn.continuousAt hnh).norm).mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun τ : ℂ => C₀ * ‖τ‖ ^ (n + 1)) (𝓝[≠] 0) (𝓝 0) := by
        have h3 : Continuous fun τ : ℂ => C₀ * ‖τ‖ ^ (n + 1) := by fun_prop
        have h4 := h3.tendsto 0
        simp only [norm_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          not_false_eq_true, zero_pow, mul_zero] at h4
        exact h4.mono_left nhdsWithin_le_nhds
      exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto h1 h2 hC₀)
    have hds : ∀ τ : ℂ, τ ≠ 0 → dslope g 0 τ = g τ / τ := fun τ hτ => by
      rw [dslope_of_ne _ hτ, slope_def_field, hg0, sub_zero, sub_zero]
    have hd1 : DifferentiableOn ℂ (dslope g 0) (ball 0 r) :=
      (differentiableOn_dslope hnh).mpr hg
    have hB1 : ∀ τ ∈ ball (0 : ℂ) r, τ ≠ 0 → ‖dslope g 0 τ‖ ≤ 2 * B / r := by
      intro τ hτ hτ0
      have h1 := norm_sub_le_of_bounded hg hB hτ
      rw [hg0, sub_zero, sub_zero] at h1
      rw [hds τ hτ0, norm_div, div_le_iff₀ (norm_pos_iff.mpr hτ0)]
      exact h1
    have hB2 : ∀ τ ∈ ball (0 : ℂ) r, ‖dslope g 0 τ‖ ≤ 2 * B / r := by
      intro τ hτ
      rcases eq_or_ne τ 0 with rfl | h1
      · have h2 : Tendsto (fun τ => ‖dslope g 0 τ‖) (𝓝[≠] 0) (𝓝 ‖dslope g 0 0‖) :=
          ((hd1.continuousOn.continuousAt hnh).norm).mono_left nhdsWithin_le_nhds
        refine le_of_tendsto h2 ?_
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hnh] with τ h3 h4
        exact hB1 τ h4 h3
      · exact hB1 τ hτ h1
    rcases eq_or_ne τ 0 with rfl | h1
    · rw [hg0, norm_zero]
      simp
    have h2 := ih (dslope g 0) (2 * B / r) hd1 hB2 ⟨C₀, by
      filter_upwards [hC₀, self_mem_nhdsWithin] with τ h3 h4
      have h5 : τ ≠ 0 := h4
      rw [hds τ h5, norm_div, div_le_iff₀ (norm_pos_iff.mpr h5), mul_assoc, ← pow_succ]
      exact h3⟩ τ hτ
    rw [hds τ h1, norm_div, div_le_iff₀ (norm_pos_iff.mpr h1)] at h2
    refine h2.trans (le_of_eq ?_)
    rw [pow_succ]
    ring

end Two

end Separatrix.Dynamics
