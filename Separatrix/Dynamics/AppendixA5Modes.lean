module

public import Separatrix.Dynamics.AppendixAOps
public import Separatrix.Dynamics.AppendixAFixMaj

/-!
# Lemma A.5 for the actual operators, mode by mode

The abstract fixed point `fixed_point_majorant` applied to the operators of Section A.7:
`B[f]_k = f_k - (ik/h) G[f]_k` (`BopW`), `N(w)_k = Σ_l w_l w_{k-l}/(2ψ₀²)` and the weight
`m = |ψ₀|²(1 + |tanh u|)` on `D = D^loc ∪ D^out`, for a fixed value of `z`.

* `BopW`, `BopW_sub`, `BopW_congr`: the operator `B` mode by mode, its linearity and its
  dependence only on the values on `D`.
* `lemma_A_5_modes`: **Lemma A.5 for the modes**: if the modes of `w₀` are holomorphic on `D` and
  dominated by `m s₀` with `‖s₀‖ ≤ ρ/2` and `(1 + C_P)(C₃/(2κh)) ρ ≤ 1/8`, then there is a family
  `W` with holomorphic modes, dominated by `m S` with `‖S‖ ≤ 2‖s₀‖`, such that
  `W_k = w₀,k - B[N(W)]_k` on `D` for every `k`.
* `BopW_holo_param`, `lemma_A_5_modes_z`: **the same with the parameter `z`**: if `w₀(z)` is
  holomorphic in `z ∈ Z` mode by mode and dominated by the same `m s₀`, the solution `W(z)` is
  holomorphic in `z` at every point of `D` (the paper: analytic in `z`).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology

/-- The operator `B` mode by mode: `B[f]_k = f_k - (ik/h) G[f]_k`. -/
def BopW (h : ℝ) (k : ℤ) (f : ℂ → ℂ) (u : ℂ) : ℂ :=
  f u - I * k / h * Gray (rayDir k) (I * k * rayDir k / h) f u

/-- `B` depends only on the values on `D`. -/
theorem BopW_congr {ϱ₁ ϱ₂ κ h : ℝ} (hϱ : ϱ₁ < ϱ₂) (k : ℤ) {f g : ℂ → ℂ}
    (hfg : ∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, f v = g v) {u : ℂ} (hu : u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h) :
    BopW h k f u = BopW h k g u := by
  unfold BopW Gray rayInt
  rw [hfg u hu]
  congr 3
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [hfg _ (lemma_A_2 hϱ hu k (le_of_lt ht))]

/-- `B` is linear on functions holomorphic on `D` and dominated by the weight. -/
theorem BopW_sub {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) {κ h : ℝ} (hh : 0 < h)
    (hκ : 1 ≤ κ) (k : ℤ) {f g : ℂ → ℂ} {S S' : ℝ} (hS : 0 ≤ S) (hS' : 0 ≤ S')
    (hf : DifferentiableOn ℂ f (Dloc ϱ₁ ∪ Dout ϱ₂ κ h))
    (hg : DifferentiableOn ℂ g (Dloc ϱ₁ ∪ Dout ϱ₂ κ h))
    (hfb : ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖f u‖ ≤ mWeight u * S)
    (hgb : ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖g u‖ ≤ mWeight u * S')
    {u : ℂ} (hu : u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h) :
    BopW h k f u - BopW h k g u = BopW h k (fun v => f v - g v) u := by
  by_cases hk : k = 0
  · subst hk
    unfold BopW
    simp
  · have hc : 0 < 1 / (2 * Real.sqrt 2 * h) := by positivity
    have hray : ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ∀ t : ℝ, 0 ≤ t →
        u - rayDir k * t ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h := fun u hu t ht => lemma_A_2 hϱ hu k ht
    have hfb' : ∀ s ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖f s‖ ≤ S * mWeight s := fun s hs => by
      rw [mul_comm]; exact hfb s hs
    have hgb' : ∀ s ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖g s‖ ≤ S' * mWeight s := fun s hs => by
      rw [mul_comm]; exact hgb s hs
    obtain ⟨r, hr, -, C, hb⟩ := rayInt_bound_weight hϱ1 hϱ hh hκ hk hS hfb' hu
    obtain ⟨r', hr', -, C', hb'⟩ := rayInt_bound_weight hϱ1 hϱ hh hκ hk hS' hgb' hu
    obtain ⟨hfi, -⟩ := rayInt_integrable_tendsto hray hf hu hc
      (fun t ht => hb u (Metric.mem_ball_self hr) t ht)
    obtain ⟨hgi, -⟩ := rayInt_integrable_tendsto hray hg hu hc
      (fun t ht => hb' u (Metric.mem_ball_self hr') t ht)
    unfold BopW
    rw [Gray_sub hfi hgi]
    ring

/-- **Lemma A.5 for the modes** (for a fixed value of `z`): there are `C_P, C₃`, depending only on
`ϱ₁, ϱ₂`, such that for `h > 0`, `κ ≥ 1`, `κh ≤ 1`, `σ ≥ 0` and
`(1 + C_P)(C₃/(2κh)) ρ ≤ 1/8`: if the modes of `w₀` are holomorphic on `D` and dominated by
`m s₀` with `‖s₀‖ = Σ_k e^{σ|k|} s₀,k ≤ ρ/2`, then there is a family `W` with holomorphic modes,
dominated by `m S` with `‖S‖ ≤ 2‖s₀‖`, such that `W_k = w₀,k - B[N(W)]_k` on `D`, where
`N(W)_k = Σ_l W_l W_{k-l}/(2ψ₀²)`. -/
theorem lemma_A_5_modes {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ CP C₃ : ℝ, 0 ≤ CP ∧ 0 < C₃ ∧ ∀ κ h σ ρ : ℝ, 0 < h → 1 ≤ κ → κ * h ≤ 1 → 0 ≤ σ →
      0 ≤ ρ → (1 + CP) * (C₃ / (2 * (κ * h))) * ρ ≤ 1 / 8 →
      ∀ (w₀ : ℤ → ℂ → ℂ) (s₀ : ℤ → ℝ), Dom (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) mWeight σ w₀ s₀ →
        nrmS σ s₀ ≤ ρ / 2 →
        ∃ W : ℤ → ℂ → ℂ, ∃ S : ℤ → ℝ, Dom (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) mWeight σ W S ∧
          nrmS σ S ≤ 2 * nrmS σ s₀ ∧ ∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h,
            W k u = w₀ k u
              - BopW h k (fun v => (∑' l, W l v * W (k - l) v) / (2 * psi0 v ^ 2)) u := by
  obtain ⟨CP, hCP, hB⟩ := B_mode_weight hϱ1 hϱ
  obtain ⟨C₃, hC₃, hm3⟩ := weight_m3 hϱ1 hϱ
  obtain ⟨M₁, hM₁, hmbd⟩ := mWeight_bounded_D hϱ1 hϱ
  refine ⟨CP, C₃, hCP, hC₃, ?_⟩
  intro κ h σ ρ hh hκ hκh1 hσ hρ hsmall w₀ s₀ h₀ hs₀
  have hκh : 0 < κ * h := mul_pos (by linarith) hh
  have hm : ∀ u, 0 ≤ mWeight u := fun u => by unfold mWeight; positivity
  have hψ : ∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, 2 * psi0 v ^ 2 ≠ 0 := by
    intro v hv
    have hc := cosh_ne_zero_of_D hϱ1.le hκh.le hv
    rw [psi0]
    exact mul_ne_zero two_ne_zero (pow_ne_zero 2 (div_ne_zero two_ne_zero hc))
  have hq : DifferentiableOn ℂ (fun v => (2 * psi0 v ^ 2)⁻¹) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) := by
    intro v hv
    have hc := cosh_ne_zero_of_D hϱ1.le hκh.le hv
    have h1 : DifferentiableAt ℂ psi0 v := by
      have e : psi0 = fun z => 2 / Complex.cosh z := funext fun z => by rw [psi0]
      rw [e]
      exact (differentiableAt_const _).div Complex.differentiable_cosh.differentiableAt hc
    exact (((h1.pow 2).const_mul 2).inv (hψ v hv)).differentiableWithinAt
  have hqm : ∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h,
      ‖(2 * psi0 v ^ 2)⁻¹‖ * mWeight v ≤ C₃ / (2 * (κ * h)) := by
    intro v hv
    have hψ0 : 0 < ‖psi0 v‖ := by
      rw [norm_pos_iff]
      intro h0
      apply hψ v hv
      rw [h0]
      ring
    have h2 := hm3 κ h hκh hκh1 v hv
    have e : ‖(2 * psi0 v ^ 2)⁻¹‖ * mWeight v = (1 + ‖Complex.tanh v‖) / 2 := by
      rw [norm_inv, norm_mul, norm_pow, Complex.norm_ofNat]
      unfold mWeight
      field_simp
    rw [e, div_le_div_iff₀ (by norm_num) (by positivity)]
    rw [le_div_iff₀ hκh] at h2
    nlinarith
  have hc : 0 ≤ C₃ / (2 * (κ * h)) := by positivity
  have hB1 : ∀ (k : ℤ) (f : ℂ → ℂ) (S : ℝ), 0 ≤ S →
      DifferentiableOn ℂ f (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) →
      (∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖f u‖ ≤ mWeight u * S) →
      DifferentiableOn ℂ (BopW h k f) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) ∧
        ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖BopW h k f u‖ ≤ mWeight u * ((1 + CP) * S) := by
    intro k f S hS hf hfb
    have hfb' : ∀ s ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖f s‖ ≤ S * mWeight s := fun s hs => by
      rw [mul_comm]; exact hfb s hs
    obtain ⟨hd, hbd⟩ := hB κ h hh hκ k f S hS hf hfb'
    refine ⟨hd, fun u hu => ?_⟩
    have := hbd u hu
    unfold BopW
    calc _ ≤ (1 + CP) * mWeight u * S := this
      _ = mWeight u * ((1 + CP) * S) := by ring
  obtain ⟨W, -, S, hW, hS, hfix⟩ := fixed_point_majorant (Bop := BopW h)
    (q := fun v => (2 * psi0 v ^ 2)⁻¹) (CB := 1 + CP) (c := C₃ / (2 * (κ * h)))
    (Mb := M₁ * max 1 ((Real.sqrt 2 / (κ * h)) ^ 3)) hσ isOpen_D hm
    (fun u hu => hmbd κ h hκh u hu) hc hq hqm (by linarith) hB1
    (fun k f g S S' hS hS' hf hg hfb hgb u hu => BopW_sub hϱ1 hϱ hh hκ k hS hS' hf hg hfb hgb hu)
    (fun k f g hfg u hu => BopW_congr hϱ k hfg hu) h₀ hρ hs₀ hsmall
  refine ⟨W, S, hW, hS, fun k u hu => ?_⟩
  rw [hfix k u hu]
  congr 2
  funext v
  unfold bil
  rw [div_eq_mul_inv, mul_comm]


/-- `B` preserves the holomorphy in a parameter `z`: if `F(z)` is holomorphic on `D` with a
majorant `m S` independent of `z` and `F(z)(v)` is holomorphic in `z` for every `v ∈ D`, then
`B[F(z)]_k(u)` is holomorphic in `z`. -/
theorem BopW_holo_param {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) {κ h : ℝ} (hh : 0 < h)
    (hκ : 1 ≤ κ) {Z : Set ℂ} (hZ : IsOpen Z) (k : ℤ) (F : ℂ → ℂ → ℂ) (S : ℝ) (hS : 0 ≤ S)
    (hF : ∀ z ∈ Z, DifferentiableOn ℂ (F z) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h))
    (hFb : ∀ z ∈ Z, ∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖F z v‖ ≤ mWeight v * S)
    (hFz : ∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, DifferentiableOn ℂ (fun z => F z v) Z)
    {u : ℂ} (hu : u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h) :
    DifferentiableOn ℂ (fun z => BopW h k (F z) u) Z := by
  by_cases hk : k = 0
  · subst hk
    have e : (fun z => BopW h 0 (F z) u) = fun z => F z u := funext fun z => by
      unfold BopW
      simp
    rw [e]
    exact hFz u hu
  · obtain ⟨r, hr, -, K, hK, hb⟩ := rayInt_bound_weight_unif hϱ1 hϱ hh hκ hk hu
    have ha : -(1 / (2 * Real.sqrt 2 * h)) < 0 := by
      have : 0 < 1 / (2 * Real.sqrt 2 * h) := by positivity
      linarith
    have hint : DifferentiableOn ℂ (fun z => ∫ t in Ioi (0 : ℝ),
        rayInt (rayDir k) (I * k * rayDir k / h) (F z) u t) Z := by
      apply differentiableOn_integral_of_bound hZ
        (g := fun t => S * K * Real.exp (-(1 / (2 * Real.sqrt 2 * h)) * t))
        (μ := volume.restrict (Ioi 0))
      · intro z hz
        exact (rayInt_continuousOn (hF z hz) (S := Ioi 0)
          (fun s hs => lemma_A_2 hϱ hu k (le_of_lt hs))).aestronglyMeasurable measurableSet_Ioi
      · exact (integrableOn_exp_mul_Ioi ha 0).const_mul _
      · rw [ae_restrict_iff' measurableSet_Ioi]
        refine Eventually.of_forall fun t ht z hz => ?_
        exact hb (F z) S hS (fun s hs => by rw [mul_comm]; exact hFb z hz s hs) u
          (Metric.mem_ball_self hr) t ht
      · rw [ae_restrict_iff' measurableSet_Ioi]
        refine Eventually.of_forall fun t ht => ?_
        unfold rayInt
        exact (differentiableOn_const _).mul (hFz _ (lemma_A_2 hϱ hu k (le_of_lt ht)))
    unfold BopW Gray
    exact (hFz u hu).sub ((differentiableOn_const _).mul ((differentiableOn_const _).mul hint))

/-- **Lemma A.5 for the modes, with the parameter `z`**: under the conditions of
`lemma_A_5_modes`, if `w₀ = w₀(z)` is holomorphic in `z ∈ Z` mode by mode at every point of `D` and
dominated by the same `m s₀` for all `z ∈ Z`, then the solutions `W(z)` (the limits of the
iterations) satisfy `W(z)_k = w₀(z)_k - B[N(W(z))]_k` on `D`, `‖W(z)‖ ≤ 2‖s₀‖`, and `W(z)_k(u)` is
holomorphic in `z ∈ Z` for every `k` and `u ∈ D`. -/
theorem lemma_A_5_modes_z {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ CP C₃ : ℝ, 0 ≤ CP ∧ 0 < C₃ ∧ ∀ κ h σ ρ : ℝ, 0 < h → 1 ≤ κ → κ * h ≤ 1 → 0 ≤ σ →
      0 ≤ ρ → (1 + CP) * (C₃ / (2 * (κ * h))) * ρ ≤ 1 / 8 →
      ∀ (Z : Set ℂ), IsOpen Z → ∀ (w₀ : ℂ → ℤ → ℂ → ℂ) (s₀ : ℤ → ℝ),
        (∀ z ∈ Z, Dom (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) mWeight σ (w₀ z) s₀) →
        (∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, DifferentiableOn ℂ (fun z => w₀ z k u) Z) →
        nrmS σ s₀ ≤ ρ / 2 →
        ∃ W : ℂ → ℤ → ℂ → ℂ,
          (∀ z ∈ Z, ∃ S : ℤ → ℝ, Dom (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) mWeight σ (W z) S ∧
            nrmS σ S ≤ 2 * nrmS σ s₀ ∧ ∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h,
              W z k u = w₀ z k u
                - BopW h k (fun v => (∑' l, W z l v * W z (k - l) v) / (2 * psi0 v ^ 2)) u) ∧
          ∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, DifferentiableOn ℂ (fun z => W z k u) Z := by
  obtain ⟨CP, hCP, hB⟩ := B_mode_weight hϱ1 hϱ
  obtain ⟨C₃, hC₃, hm3⟩ := weight_m3 hϱ1 hϱ
  obtain ⟨M₁, hM₁, hmbd⟩ := mWeight_bounded_D hϱ1 hϱ
  refine ⟨CP, C₃, hCP, hC₃, ?_⟩
  intro κ h σ ρ hh hκ hκh1 hσ hρ hsmall Z hZ w₀ s₀ h₀ h₀z hs₀
  have hκh : 0 < κ * h := mul_pos (by linarith) hh
  have hm : ∀ u, 0 ≤ mWeight u := fun u => by unfold mWeight; positivity
  have hψ : ∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, 2 * psi0 v ^ 2 ≠ 0 := by
    intro v hv
    have hc := cosh_ne_zero_of_D hϱ1.le hκh.le hv
    rw [psi0]
    exact mul_ne_zero two_ne_zero (pow_ne_zero 2 (div_ne_zero two_ne_zero hc))
  have hq : DifferentiableOn ℂ (fun v => (2 * psi0 v ^ 2)⁻¹) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) := by
    intro v hv
    have hc := cosh_ne_zero_of_D hϱ1.le hκh.le hv
    have h1 : DifferentiableAt ℂ psi0 v := by
      have e : psi0 = fun z => 2 / Complex.cosh z := funext fun z => by rw [psi0]
      rw [e]
      exact (differentiableAt_const _).div Complex.differentiable_cosh.differentiableAt hc
    exact (((h1.pow 2).const_mul 2).inv (hψ v hv)).differentiableWithinAt
  have hqm : ∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h,
      ‖(2 * psi0 v ^ 2)⁻¹‖ * mWeight v ≤ C₃ / (2 * (κ * h)) := by
    intro v hv
    have hψ0 : 0 < ‖psi0 v‖ := by
      rw [norm_pos_iff]
      intro h0
      apply hψ v hv
      rw [h0]
      ring
    have h2 := hm3 κ h hκh hκh1 v hv
    have e : ‖(2 * psi0 v ^ 2)⁻¹‖ * mWeight v = (1 + ‖Complex.tanh v‖) / 2 := by
      rw [norm_inv, norm_mul, norm_pow, Complex.norm_ofNat]
      unfold mWeight
      field_simp
    rw [e, div_le_div_iff₀ (by norm_num) (by positivity)]
    rw [le_div_iff₀ hκh] at h2
    nlinarith
  have hc : 0 ≤ C₃ / (2 * (κ * h)) := by positivity
  have hB1 : ∀ (k : ℤ) (f : ℂ → ℂ) (S : ℝ), 0 ≤ S →
      DifferentiableOn ℂ f (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) →
      (∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖f u‖ ≤ mWeight u * S) →
      DifferentiableOn ℂ (BopW h k f) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) ∧
        ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖BopW h k f u‖ ≤ mWeight u * ((1 + CP) * S) := by
    intro k f S hS hf hfb
    have hfb' : ∀ s ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖f s‖ ≤ S * mWeight s := fun s hs => by
      rw [mul_comm]; exact hfb s hs
    obtain ⟨hd, hbd⟩ := hB κ h hh hκ k f S hS hf hfb'
    refine ⟨hd, fun u hu => ?_⟩
    have := hbd u hu
    unfold BopW
    calc _ ≤ (1 + CP) * mWeight u * S := this
      _ = mWeight u * ((1 + CP) * S) := by ring
  have hB2 : ∀ (k : ℤ) (f g : ℂ → ℂ) (S S' : ℝ), 0 ≤ S → 0 ≤ S' →
      DifferentiableOn ℂ f (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) →
      DifferentiableOn ℂ g (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) →
      (∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖f u‖ ≤ mWeight u * S) →
      (∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖g u‖ ≤ mWeight u * S') →
      ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, BopW h k f u - BopW h k g u = BopW h k (fun v => f v - g v) u :=
    fun k f g S S' hS hS' hf hg hfb hgb u hu => BopW_sub hϱ1 hϱ hh hκ k hS hS' hf hg hfb hgb hu
  have hB3 : ∀ (k : ℤ) (f g : ℂ → ℂ), (∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, f v = g v) →
      ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, BopW h k f u = BopW h k g u :=
    fun k f g hfg u hu => BopW_congr hϱ k hfg hu
  have hB4 : ∀ (k : ℤ) (F : ℂ → ℂ → ℂ) (S : ℝ), 0 ≤ S →
      (∀ z ∈ Z, DifferentiableOn ℂ (F z) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h)) →
      (∀ z ∈ Z, ∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖F z v‖ ≤ mWeight v * S) →
      (∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, DifferentiableOn ℂ (fun z => F z v) Z) →
      ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, DifferentiableOn ℂ (fun z => BopW h k (F z) u) Z :=
    fun k F S hS hF hFb hFz u hu => BopW_holo_param hϱ1 hϱ hh hκ hZ k F S hS hF hFb hFz hu
  refine ⟨fun z k u => limUnder atTop fun n =>
      itT (BopW h) (fun v => (2 * psi0 v ^ 2)⁻¹) (w₀ z) n k u, fun z hz => ?_, ?_⟩
  · obtain ⟨W, hWe, S, hW, hS, hfix⟩ := fixed_point_majorant (Bop := BopW h)
      (q := fun v => (2 * psi0 v ^ 2)⁻¹) (CB := 1 + CP) (c := C₃ / (2 * (κ * h)))
      (Mb := M₁ * max 1 ((Real.sqrt 2 / (κ * h)) ^ 3)) hσ isOpen_D hm
      (fun u hu => hmbd κ h hκh u hu) hc hq hqm (by linarith) hB1 hB2 hB3 (h₀ z hz) hρ hs₀
      hsmall
    have hWz : (fun z k u => limUnder atTop fun n =>
        itT (BopW h) (fun v => (2 * psi0 v ^ 2)⁻¹) (w₀ z) n k u) z = W := by
      rw [hWe]
    rw [hWz]
    refine ⟨S, hW, hS, fun k u hu => ?_⟩
    rw [hfix k u hu]
    congr 2
    funext v
    unfold bil
    rw [div_eq_mul_inv, mul_comm]
  · exact fixLim_differentiableOn hZ hσ isOpen_D hm (fun u hu => hmbd κ h hκh u hu) hc hq hqm
      (by linarith) hB1 hB2 hB3 hB4 h₀ h₀z hρ hs₀ hsmall

end Separatrix.Dynamics
