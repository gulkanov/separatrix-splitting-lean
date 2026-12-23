module

public import Separatrix.Dynamics.AppendixAE1
public import Separatrix.Dynamics.OsgoodE1

/-!
# Appendix A.7: one solution for all `z`

`E1_HJ_fixed_z` solves (3.5) for one `z` at a time. Here the solution of Lemma A.5 is
written explicitly as the limit of the iterations (`fixW`), so that one function
`T(u, θ, z) = 4 tanh u + Σ_k T₁,k(u; z) e^{ikθ}` (`TSol`) is defined for all `z` at once.

* `lemma_A_5_explicit`: Lemma A.5 for the actual operators with the explicit solution `fixW` and
  the explicit majorant `eM` (which depends only on the majorant `s₀` of `w₀`), and the
  holomorphy of `fixW` in a parameter `z`.
* `Gray_const_mul`, `Gray_Amode_eq`, `w0Mode_eq`: `G` is linear, so `G[A_k]` and `w₀` are linear in
  `z`.
* `Gray_holo_param`: `G[F(z)]_k(u)` is holomorphic in `z` if `F(z)` is, with a majorant `m S`
  independent of `z` (for every `k`, including `k = 0`).
* `w0Mode`, `WSol`, `NSol`, `T1Sol`, `TSol`: the solution, defined for all `z`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric

/-- The solution of Lemma A.5 for the actual operators: the limit of the iterations. -/
def fixW (h : ℝ) (w₀ : ℤ → ℂ → ℂ) (k : ℤ) (u : ℂ) : ℂ :=
  limUnder atTop fun n => itT (BopW h) (fun v => (2 * psi0 v ^ 2)⁻¹) w₀ n k u

/-- **Lemma A.5 with the explicit solution and majorant**: there are `C_P, C₃`, depending only on
`ϱ₁, ϱ₂`, such that for `h > 0`, `κ ≥ 1`, `κh ≤ 1`, `σ ≥ 0` and
`(1 + C_P)(C₃/(2κh)) ρ ≤ 1/8`:
1. if `w₀` is dominated by `s₀` with `‖s₀‖ ≤ ρ/2`, then `fixW h w₀` is dominated by
   `eM (1 + C_P) (C₃/(2κh)) s₀ 0`, a majorant of norm `≤ 2‖s₀‖` depending only on `s₀`, and solves
   `W_k = w₀,k - B[N(W)]_k` on `D`;
2. if `w₀(z)` is holomorphic in `z ∈ Z` mode by mode and dominated by the same `s₀`, then
   `fixW h (w₀ z)` is holomorphic in `z ∈ Z` mode by mode at every point of `D`. -/
theorem lemma_A_5_explicit {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ CP C₃ : ℝ, 0 ≤ CP ∧ 0 < C₃ ∧ ∀ κ h σ ρ : ℝ, 0 < h → 1 ≤ κ → κ * h ≤ 1 → 0 ≤ σ →
      0 ≤ ρ → (1 + CP) * (C₃ / (2 * (κ * h))) * ρ ≤ 1 / 8 →
      (∀ (w₀ : ℤ → ℂ → ℂ) (s₀ : ℤ → ℝ), Dom (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) mWeight σ w₀ s₀ →
        nrmS σ s₀ ≤ ρ / 2 →
        Dom (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) mWeight σ (fixW h w₀)
          (eM (1 + CP) (C₃ / (2 * (κ * h))) s₀ 0) ∧
        nrmS σ (eM (1 + CP) (C₃ / (2 * (κ * h))) s₀ 0) ≤ 2 * nrmS σ s₀ ∧
        ∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, fixW h w₀ k u = w₀ k u
          - BopW h k (fun v => (∑' l, fixW h w₀ l v * fixW h w₀ (k - l) v) / (2 * psi0 v ^ 2))
            u) ∧
      ∀ (Z : Set ℂ), IsOpen Z → ∀ (w₀ : ℂ → ℤ → ℂ → ℂ) (s₀ : ℤ → ℝ),
        (∀ z ∈ Z, Dom (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) mWeight σ (w₀ z) s₀) →
        (∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, DifferentiableOn ℂ (fun z => w₀ z k u) Z) →
        nrmS σ s₀ ≤ ρ / 2 →
        ∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, DifferentiableOn ℂ (fun z => fixW h (w₀ z) k u) Z := by
  obtain ⟨CP, hCP, hB⟩ := B_mode_weight hϱ1 hϱ
  obtain ⟨C₃, hC₃, hm3⟩ := weight_m3 hϱ1 hϱ
  obtain ⟨M₁, hM₁, hmbd⟩ := mWeight_bounded_D hϱ1 hϱ
  refine ⟨CP, C₃, hCP, hC₃, ?_⟩
  intro κ h σ ρ hh hκ hκh1 hσ hρ hsmall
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
    have h2 := hm3 κ h hκh hκh1 v hv
    have e : ‖(2 * psi0 v ^ 2)⁻¹‖ * mWeight v = (1 + ‖Complex.tanh v‖) / 2 := by
      have hψ0 : psi0 v ≠ 0 := by
        intro h0
        apply hψ v hv
        rw [h0]
        ring
      have hn : ‖psi0 v‖ ≠ 0 := norm_ne_zero_iff.mpr hψ0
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
  refine ⟨fun w₀ s₀ h₀ hs₀ => ?_, fun Z hZ w₀ s₀ h₀ h₀z hs₀ => ?_⟩
  · obtain ⟨W, hWe, hW, hS, hfix⟩ := fixed_point_majorant_eM (Bop := BopW h)
      (q := fun v => (2 * psi0 v ^ 2)⁻¹) (CB := 1 + CP) (c := C₃ / (2 * (κ * h)))
      (Mb := M₁ * max 1 ((Real.sqrt 2 / (κ * h)) ^ 3)) hσ isOpen_D hm
      (fun u hu => hmbd κ h hκh u hu) hc hq hqm (by linarith) hB1 hB2 hB3 h₀ hρ hs₀ hsmall
    have hWf : W = fixW h w₀ := by
      rw [hWe]
      rfl
    subst hWf
    refine ⟨hW, hS, fun k u hu => ?_⟩
    rw [hfix k u hu]
    congr 2
    funext v
    unfold bil
    rw [div_eq_mul_inv, mul_comm]
  · have hB4 : ∀ (k : ℤ) (F : ℂ → ℂ → ℂ) (S : ℝ), 0 ≤ S →
        (∀ z ∈ Z, DifferentiableOn ℂ (F z) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h)) →
        (∀ z ∈ Z, ∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖F z v‖ ≤ mWeight v * S) →
        (∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, DifferentiableOn ℂ (fun z => F z v) Z) →
        ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, DifferentiableOn ℂ (fun z => BopW h k (F z) u) Z :=
      fun k F S hS hF hFb hFz u hu => BopW_holo_param hϱ1 hϱ hh hκ hZ k F S hS hF hFb hFz hu
    exact fixLim_differentiableOn hZ hσ isOpen_D hm (fun u hu => hmbd κ h hκh u hu) hc hq hqm
      (by linarith) hB1 hB2 hB3 hB4 h₀ h₀z hρ hs₀ hsmall

/-- `G` is linear: `G[c f] = c G[f]`. -/
theorem Gray_const_mul (d lam c : ℂ) (f : ℂ → ℂ) (u : ℂ) :
    Gray d lam (fun v => c * f v) u = c * Gray d lam f u := by
  unfold Gray rayInt
  have e : (fun t : ℝ => cexp (-(lam * (t : ℂ))) * (c * f (u - d * (t : ℂ))))
      = fun t : ℝ => c * (cexp (-(lam * (t : ℂ))) * f (u - d * (t : ℂ))) :=
    funext fun t => by ring
  rw [e, integral_const_mul]
  ring

/-- `G[A_k(z)] = z G[A_k(1)]`. -/
theorem Gray_Amode_eq (d lam z : ℂ) (gk : ℝ) (u : ℂ) :
    Gray d lam (Amode z gk) u = z * Gray d lam (Amode 1 gk) u := by
  rw [← Gray_const_mul]
  congr 1
  funext v
  unfold Amode
  ring

/-- **`G[F(z)]_k(u)` is holomorphic in `z`** if `F(z)` is holomorphic on `D`, dominated by `m S`
for all `z ∈ Z`, and `F(z)(v)` is holomorphic in `z` for every `v ∈ D` (every `k`). -/
theorem Gray_holo_param {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) {κ h : ℝ} (hh : 0 < h)
    (hκ : 1 ≤ κ) {Z : Set ℂ} (hZ : IsOpen Z) (k : ℤ) (F : ℂ → ℂ → ℂ) (S : ℝ) (hS : 0 ≤ S)
    (hF : ∀ z ∈ Z, DifferentiableOn ℂ (F z) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h))
    (hFb : ∀ z ∈ Z, ∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖F z v‖ ≤ mWeight v * S)
    (hFz : ∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, DifferentiableOn ℂ (fun z => F z v) Z)
    {u : ℂ} (hu : u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h) :
    DifferentiableOn ℂ (fun z => Gray (rayDir k) (I * k * rayDir k / h) (F z) u) Z := by
  by_cases hk : k = 0
  · subst hk
    simp only [Gray_zero_mode]
    have hκh : 0 ≤ κ * h := mul_nonneg (by linarith) hh.le
    have hint : DifferentiableOn ℂ (fun z => ∫ t in Ioi (0 : ℝ), rayInt 1 0 (F z) u t) Z := by
      apply differentiableOn_integral_of_bound hZ
        (g := fun t : ℝ => S * mWeight (u - 1 * (t : ℂ)))
        (μ := volume.restrict (Ioi 0))
      · intro z hz
        exact (rayInt_continuousOn (hF z hz) (S := Ioi 0)
          (fun s hs => ray_mem_D_one hϱ hu (le_of_lt hs))).aestronglyMeasurable
            measurableSet_Ioi
      · exact (integrableOn_weight_ray hϱ1 hϱ hκh hu).const_mul S
      · rw [ae_restrict_iff' measurableSet_Ioi]
        refine Eventually.of_forall fun t ht z hz => ?_
        unfold rayInt
        rw [zero_mul, neg_zero, Complex.exp_zero, one_mul, mul_comm S]
        exact hFb z hz _ (ray_mem_D_one hϱ hu (le_of_lt ht))
      · rw [ae_restrict_iff' measurableSet_Ioi]
        refine Eventually.of_forall fun t ht => ?_
        unfold rayInt
        exact (differentiableOn_const _).mul (hFz _ (ray_mem_D_one hϱ hu (le_of_lt ht)))
    unfold Gray
    exact (differentiableOn_const _).mul hint
  · have hne : I * k / h ≠ 0 := by
      have h1 : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
      have h2 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
      exact div_ne_zero (mul_ne_zero I_ne_zero h1) h2
    have e : (fun z => Gray (rayDir k) (I * k * rayDir k / h) (F z) u)
        = fun z => (F z u - BopW h k (F z) u) / (I * k / h) := by
      funext z
      unfold BopW
      rw [sub_sub_cancel, mul_div_cancel_left₀ _ hne]
    rw [e]
    exact ((hFz u hu).sub (BopW_holo_param hϱ1 hϱ hh hκ hZ k F S hS hF hFb hFz hu)).div_const _

/-! ## The solution for all `z` -/

/-- The modes of `w₀ = G[∂_u A]` for the profile `z g`: `(∂_u A)_k = -z g_k ψ₀² tanh u`. -/
def w0Mode (g : Separatrix.Borel.TrigPoly) (h : ℝ) (z : ℂ) (k : ℤ) (u : ℂ) : ℂ :=
  Gray (rayDir k) (I * k * rayDir k / h)
    (fun v => -(z * (g.coeff k : ℂ) * (psi0 v ^ 2 * Complex.tanh v))) u

/-- The solution `W(z)` of Lemma A.5 (`W = ∂_u T₁`). -/
def WSol (g : Separatrix.Borel.TrigPoly) (h : ℝ) (z : ℂ) : ℤ → ℂ → ℂ := fixW h (w0Mode g h z)

/-- The modes of `N(W) = (∂_u T₁)²/(2ψ₀²)`. -/
def NSol (g : Separatrix.Borel.TrigPoly) (h : ℝ) (z : ℂ) (k : ℤ) (v : ℂ) : ℂ :=
  (∑' l, WSol g h z l v * WSol g h z (k - l) v) / (2 * psi0 v ^ 2)

/-- The modes `T₁,k = G[A_k] - G[N_k]`. -/
def T1Sol (g : Separatrix.Borel.TrigPoly) (h : ℝ) (z : ℂ) (k : ℤ) (u : ℂ) : ℂ :=
  Gray (rayDir k) (I * k * rayDir k / h) (Amode z (g.coeff k)) u
    - Gray (rayDir k) (I * k * rayDir k / h) (NSol g h z k) u

/-- **The solution of (3.5)**: `T(u, θ, z) = 4 tanh u + Σ_k T₁,k(u; z) e^{ikθ}`. -/
def TSol (g : Separatrix.Borel.TrigPoly) (h : ℝ) (u θ z : ℂ) : ℂ :=
  4 * Complex.tanh u + ∑' k, T1Sol g h z k u * cexp (k * θ * I)

/-- `w₀` is linear in `z`. -/
theorem w0Mode_eq (g : Separatrix.Borel.TrigPoly) (h : ℝ) (z : ℂ) (k : ℤ) (u : ℂ) :
    w0Mode g h z k u = z * w0Mode g h 1 k u := by
  unfold w0Mode
  rw [← Gray_const_mul]
  congr 1
  funext v
  ring

/-- The weighted size `Σ_k e^{σ|k|} |g_k|` of the profile. -/
def gNorm (g : Separatrix.Borel.TrigPoly) (σ : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc (-(g.deg : ℤ)) g.deg, wtS σ k * |g.coeff k|

theorem gNorm_nonneg (g : Separatrix.Borel.TrigPoly) (σ : ℝ) : 0 ≤ gNorm g σ :=
  Finset.sum_nonneg fun k _ => mul_nonneg (wtS_pos σ k).le (abs_nonneg _)

/-- The majorants `s₀,k = C_P h r |g_k|` of `w₀` for `|z| ≤ r`, and the solution of Lemma A.5
with the corresponding explicit majorant. -/
theorem WSol_dom {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) (g : Separatrix.Borel.TrigPoly)
    (hg : g.MeanZero) :
    ∃ CP₁ C₃ CP₂ : ℝ, 0 ≤ CP₁ ∧ 0 < C₃ ∧ 0 ≤ CP₂ ∧ ∀ κ h σ R : ℝ, 0 < h → 1 ≤ κ →
      κ * h ≤ 1 → 0 < σ → 0 ≤ R → 8 * (1 + CP₁) * C₃ * CP₂ * R * gNorm g σ ≤ κ →
      (∀ z : ℂ, ∀ r : ℝ, ‖z‖ ≤ r → r ≤ R →
        Dom (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) mWeight σ (WSol g h z)
          (eM (1 + CP₁) (C₃ / (2 * (κ * h))) (fun k => CP₂ * h * (r * |g.coeff k|)) 0) ∧
        nrmS σ (eM (1 + CP₁) (C₃ / (2 * (κ * h))) (fun k => CP₂ * h * (r * |g.coeff k|)) 0)
          ≤ 2 * (CP₂ * h * r * gNorm g σ) ∧
        ∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h,
          WSol g h z k u = w0Mode g h z k u - BopW h k (NSol g h z k) u) ∧
      ∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h,
        DifferentiableOn ℂ (fun z => WSol g h z k u) (ball (0 : ℂ) R) := by
  obtain ⟨CP₁, C₃, hCP₁, hC₃, hA5⟩ := lemma_A_5_explicit hϱ1 hϱ
  obtain ⟨CP₂, hCP₂, hw0d⟩ := w0_dom hϱ1 hϱ g hg
  refine ⟨CP₁, C₃, CP₂, hCP₁, hC₃, hCP₂, ?_⟩
  intro κ h σ R hh hκ hκh1 hσ hR hsmall
  have hκh : 0 < κ * h := mul_pos (by linarith) hh
  have hm : ∀ u, 0 ≤ mWeight u := fun u => by unfold mWeight; positivity
  have hGs0 := gNorm_nonneg g σ
  have hns₀ : ∀ r : ℝ, nrmS σ (fun k => CP₂ * h * (r * |g.coeff k|))
      = CP₂ * h * r * gNorm g σ := by
    intro r
    unfold nrmS gNorm
    rw [tsum_eq_sum (s := Finset.Icc (-(g.deg : ℤ)) g.deg) (fun k hk => by
      simp [coeff_support g k hk]), Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hsm : ∀ r : ℝ, 0 ≤ r → r ≤ R → (1 + CP₁) * (C₃ / (2 * (κ * h)))
      * (2 * nrmS σ (fun k => CP₂ * h * (r * |g.coeff k|))) ≤ 1 / 8 := by
    intro r hr hrR
    rw [hns₀]
    have e : (1 + CP₁) * (C₃ / (2 * (κ * h))) * (2 * (CP₂ * h * r * gNorm g σ))
        = (1 + CP₁) * C₃ * CP₂ * r * gNorm g σ / κ := by
      field_simp
    rw [e, div_le_iff₀ (by linarith)]
    have h1 : 8 * (1 + CP₁) * C₃ * CP₂ * r * gNorm g σ
        ≤ 8 * (1 + CP₁) * C₃ * CP₂ * R * gNorm g σ := by
      have h2 : 0 ≤ 8 * (1 + CP₁) * C₃ * CP₂ := by positivity
      have h3 := mul_le_mul_of_nonneg_left hrR h2
      exact mul_le_mul_of_nonneg_right h3 hGs0
    linarith
  have hdom : ∀ z : ℂ, ∀ r : ℝ, ‖z‖ ≤ r → Dom (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) mWeight σ
      (w0Mode g h z) (fun k => CP₂ * h * (r * |g.coeff k|)) := by
    intro z r hzr
    refine (hw0d κ h σ hh hκ z).mono hm (fun k => ?_) ?_
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hzr (abs_nonneg _))
        (by positivity)
    · apply summable_of_ne_finset_zero (s := Finset.Icc (-(g.deg : ℤ)) g.deg)
      intro k hk
      rw [coeff_support g k hk]
      simp
  refine ⟨fun z r hzr hrR => ?_, ?_⟩
  · have hr : 0 ≤ r := (norm_nonneg z).trans hzr
    obtain ⟨h1, h2, h3⟩ := (hA5 κ h σ (2 * nrmS σ (fun k => CP₂ * h * (r * |g.coeff k|))) hh hκ
      hκh1 hσ.le (by rw [hns₀]; positivity) (hsm r hr hrR)).1 (w0Mode g h z) _
      (hdom z r hzr) (by linarith)
    rw [hns₀] at h2
    exact ⟨h1, h2, h3⟩
  · have hw0z : ∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h,
        DifferentiableOn ℂ (fun z => w0Mode g h z k u) (ball (0 : ℂ) R) := by
      intro k u _
      have e : (fun z => w0Mode g h z k u) = fun z => z * w0Mode g h 1 k u :=
        funext fun z => w0Mode_eq g h z k u
      rw [e]
      exact differentiableOn_id.mul_const _
    exact (hA5 κ h σ (2 * nrmS σ (fun k => CP₂ * h * (R * |g.coeff k|))) hh hκ hκh1 hσ.le
      (by rw [hns₀]; positivity) (hsm R hR le_rfl)).2 (ball (0 : ℂ) R) isOpen_ball
      (fun z => w0Mode g h z) _
      (fun z hz => hdom z R (by rw [mem_ball, dist_zero_right] at hz; exact hz.le)) hw0z
      (by linarith)

/-- **The solution for all `z` at once**: there are `K₀, C_P` such that for `h > 0`, `κ ≥ 1`,
`κh ≤ 1`, `σ > 0`, `R ≥ 0` and `κ ≥ K₀ R ‖g‖_σ` there is a summable bound `b`, independent of `z`,
such that for every `|z| < R` the modes `T₁,k(z)`, `W_k(z)` satisfy the hypotheses of
`HJ_of_modes` with the bound `b`, `|Σ_k W_k(z) e^{ikθ}| ≤ m · 2 C_P h |z| ‖g‖_σ` for
`|Im θ| < σ`, and `T₁,k(u; z)` is holomorphic in `z`. -/
theorem E1_uniform {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) (g : Separatrix.Borel.TrigPoly)
    (hg : g.MeanZero) :
    ∃ K₀ CP : ℝ, 0 ≤ K₀ ∧ 0 ≤ CP ∧ ∀ κ h σ R : ℝ, 0 < h → 1 ≤ κ → κ * h ≤ 1 → 0 < σ →
      0 ≤ R → K₀ * R * gNorm g σ ≤ κ →
      ∃ b : ℤ → ℝ, Summable (fun k => b k * Real.exp (|(k : ℝ)| * σ)) ∧
        (∀ z ∈ ball (0 : ℂ) R,
          (∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, HasDerivAt (T1Sol g h z k) (WSol g h z k u) u) ∧
          (∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, WSol g h z k u + I * k / h * T1Sol g h z k u
            = z * g.coeff k * psi0 u ^ 2 / 2
              - (∑' l, WSol g h z l u * WSol g h z (k - l) u) / (2 * psi0 u ^ 2)) ∧
          (∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖T1Sol g h z k u‖ ≤ b k) ∧
          (∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖WSol g h z k u‖ ≤ b k) ∧
          ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ∀ θ : ℂ, |θ.im| < σ →
            ‖∑' k, WSol g h z k u * cexp (k * θ * I)‖
              ≤ mWeight u * (2 * (CP * h * ‖z‖ * gNorm g σ))) ∧
        ∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h,
          DifferentiableOn ℂ (fun z => T1Sol g h z k u) (ball (0 : ℂ) R) := by
  obtain ⟨CP₁, C₃, CP₂, hCP₁, hC₃, hCP₂, hW⟩ := WSol_dom hϱ1 hϱ g hg
  obtain ⟨C₃', hC₃', hNbd⟩ := lemma_A_5_N_bound hϱ1 hϱ
  obtain ⟨M₁, hM₁, hmbd⟩ := mWeight_bounded_D hϱ1 hϱ
  refine ⟨8 * (1 + CP₁) * C₃ * CP₂, CP₂, by positivity, hCP₂, ?_⟩
  intro κ h σ R hh hκ hκh1 hσ hR hsmall
  obtain ⟨hsol, hWz⟩ := hW κ h σ R hh hκ hκh1 hσ hR hsmall
  have hκh : 0 < κ * h := mul_pos (by linarith) hh
  have hm : ∀ u, 0 ≤ mWeight u := fun u => by unfold mWeight; positivity
  have hg0 : ∀ k : ℤ, k = 0 → g.coeff k = 0 := fun k hk => by rw [hk]; exact hg
  have hzR : ∀ z ∈ ball (0 : ℂ) R, ‖z‖ < R := fun z hz => by
    rwa [mem_ball, dist_zero_right] at hz
  -- the majorant `S_U` for `|z| ≤ R`, independent of `z`
  obtain ⟨SU, hSU⟩ : ∃ S : ℤ → ℝ, S = eM (1 + CP₁) (C₃ / (2 * (κ * h)))
      (fun k => CP₂ * h * (R * |g.coeff k|)) 0 := ⟨_, rfl⟩
  have hdomU : ∀ z ∈ ball (0 : ℂ) R, Dom (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) mWeight σ (WSol g h z) SU :=
    fun z hz => hSU ▸ (hsol z R (hzR z hz).le le_rfl).1
  have h00 : ‖(0 : ℂ)‖ ≤ R := by rw [norm_zero]; exact hR
  have hSU0 : ∀ k, 0 ≤ SU k := hSU ▸ (hsol 0 R h00 le_rfl).1.nonneg
  have hSUs : Summable fun k => wtS σ k * SU k := hSU ▸ (hsol 0 R h00 le_rfl).1.summ
  obtain ⟨Mb, hMb⟩ : ∃ x : ℝ, x = M₁ * max 1 ((Real.sqrt 2 / (κ * h)) ^ 3) := ⟨_, rfl⟩
  have hMb0 : 0 ≤ Mb := by rw [hMb]; positivity
  have hmb : ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, mWeight u ≤ Mb := fun u hu => hMb ▸ hmbd κ h hκh u hu
  obtain ⟨hconvU, hconvsumU, -⟩ := weighted_conv_le hσ.le hSU0 hSU0 hSUs hSUs
  have hc0 : 0 ≤ C₃' / (2 * (κ * h)) := by positivity
  have hSN0 : ∀ k, 0 ≤ C₃' / (2 * (κ * h)) * ∑' l, SU l * SU (k - l) := fun k =>
    mul_nonneg hc0 (tsum_nonneg fun l => mul_nonneg (hSU0 l) (hSU0 (k - l)))
  obtain ⟨Kc, hKc0, hGb⟩ := Gray_bound_D hϱ1 hϱ κ h hh hκ
  -- the modes of `N(W(z))`
  have hNk : ∀ z ∈ ball (0 : ℂ) R, ∀ k, ∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h,
      ‖NSol g h z k v‖ ≤ (C₃' / (2 * (κ * h)) * ∑' l, SU l * SU (k - l)) * mWeight v := by
    intro z hz k v hv
    have hd := hdomU z hz
    obtain ⟨hNb, -⟩ := hNbd κ h σ hκh hκh1 hσ.le (WSol g h z) (WSol g h z) SU SU hSU0 hSU0 hSUs
      hSUs hd.bound hd.bound
    calc ‖NSol g h z k v‖
        ≤ mWeight v * (C₃' / (2 * (κ * h))) * ∑' l, SU l * SU (k - l) := hNb k v hv
      _ = _ := by ring
  have hNd : ∀ z ∈ ball (0 : ℂ) R, ∀ k,
      DifferentiableOn ℂ (NSol g h z k) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) := fun z hz k =>
    N_mode_differentiableOn hϱ1 hϱ hκh hSU0 hSU0 (hconvU k) (hdomU z hz).bound
      (hdomU z hz).bound (hdomU z hz).holo (hdomU z hz).holo
  have hgsum : Summable fun k => wtS σ k * |g.coeff k| := by
    apply summable_of_ne_finset_zero (s := Finset.Icc (-(g.deg : ℤ)) g.deg)
    intro k hk
    rw [coeff_support g k hk]
    simp
  refine ⟨fun k => Mb * SU k + Kc * (R * |g.coeff k| / 2
    + C₃' / (2 * (κ * h)) * ∑' l, SU l * SU (k - l)), ?_, fun z hz => ?_, ?_⟩
  · refine (((hSUs.mul_left Mb).add (((hgsum.mul_left (R / 2)).add
      (hconvsumU.mul_left (C₃' / (2 * (κ * h))))).mul_left Kc))).congr fun k => ?_
    unfold wtS
    rw [mul_comm σ]
    ring
  · -- one `z`: the mode equations, the bounds, and (3.9) with `|z|`
    obtain ⟨hdz, hnz, -⟩ := hsol z ‖z‖ le_rfl (hzR z hz).le
    obtain ⟨-, -, hfixU⟩ := hsol z R (hzR z hz).le le_rfl
    have hzR' := (hzR z hz).le
    have hmodes := fun (k : ℤ) (v : ℂ) (hv : v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h) =>
      mode_A13 hϱ1 hϱ hh hκ k (gk := g.coeff k) (hg0 k) (hSN0 k) (hNd z hz k) (hNk z hz k) hv
        (hfixU k v hv)
    refine ⟨fun k v hv => (hmodes k v hv).1, fun k v hv => (hmodes k v hv).2,
      fun k v hv => ?_, fun k v hv => ?_, fun v hv θ hθ => ?_⟩
    · have hA := hGb k (Amode z (g.coeff k)) (‖z‖ * |g.coeff k| / 2) (by positivity)
        (fun w _ => le_of_le_of_eq
          ((Amode_props (ϱ₂ := ϱ₂) (κ := κ) (h := h) hϱ1 hκh.le z (g.coeff k)).2.1 w)
          (mul_comm _ _)) v hv
      have hN := hGb k _ _ (hSN0 k) (hNk z hz k) v hv
      have hzg : Kc * (‖z‖ * |g.coeff k| / 2) ≤ Kc * (R * |g.coeff k| / 2) := by gcongr
      have hS0 : 0 ≤ Mb * SU k := mul_nonneg hMb0 (hSU0 k)
      calc ‖T1Sol g h z k v‖
          ≤ ‖Gray (rayDir k) (I * k * rayDir k / h) (Amode z (g.coeff k)) v‖
            + ‖Gray (rayDir k) (I * k * rayDir k / h) (NSol g h z k) v‖ := norm_sub_le _ _
        _ ≤ Kc * (‖z‖ * |g.coeff k| / 2)
            + Kc * (C₃' / (2 * (κ * h)) * ∑' l, SU l * SU (k - l)) := add_le_add hA hN
        _ ≤ _ := by nlinarith
    · have h1 := (hdomU z hz).bound k v hv
      have h2 : mWeight v * SU k ≤ Mb * SU k := mul_le_mul_of_nonneg_right (hmb v hv) (hSU0 k)
      have h3 : 0 ≤ Kc * (R * |g.coeff k| / 2 + C₃' / (2 * (κ * h)) * ∑' l, SU l * SU (k - l)) :=
        mul_nonneg hKc0 (add_nonneg (by positivity) (hSN0 k))
      linarith
    · have hs := hdz.summ.hasSum.mul_left (mWeight v)
      have hwb : ‖∑' k, WSol g h z k v * cexp (k * θ * I)‖
          ≤ mWeight v * nrmS σ (eM (1 + CP₁) (C₃ / (2 * (κ * h)))
            (fun k => CP₂ * h * (‖z‖ * |g.coeff k|)) 0) := by
        refine tsum_of_norm_bounded hs fun k => ?_
        rw [norm_mul]
        have h1 := hdz.bound k v hv
        have h2 := norm_cexp_mode_le (k := k) hθ
        have h3 : Real.exp (|(k : ℝ)| * σ) = wtS σ k := by unfold wtS; rw [mul_comm]
        rw [h3] at h2
        calc ‖WSol g h z k v‖ * ‖cexp (k * θ * I)‖
            ≤ (mWeight v * eM (1 + CP₁) (C₃ / (2 * (κ * h)))
                (fun k => CP₂ * h * (‖z‖ * |g.coeff k|)) 0 k) * wtS σ k :=
              mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (hm v) (hdz.nonneg k))
          _ = _ := by ring
      exact hwb.trans (mul_le_mul_of_nonneg_left hnz (hm v))
  · -- holomorphy in `z`
    have hNz : ∀ k, ∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h,
        DifferentiableOn ℂ (fun z => NSol g h z k v) (ball (0 : ℂ) R) := by
      intro k v hv
      unfold NSol
      refine DifferentiableOn.div_const ?_ _
      refine differentiableOn_tsum_of_summable_norm
        (u := fun l => mWeight v ^ 2 * (SU l * SU (k - l))) ((hconvU k).mul_left _)
        (fun l => (hWz l v hv).mul (hWz (k - l) v hv)) isOpen_ball ?_
      intro l z hz
      have hd := hdomU z hz
      rw [norm_mul]
      calc ‖WSol g h z l v‖ * ‖WSol g h z (k - l) v‖
          ≤ (mWeight v * SU l) * (mWeight v * SU (k - l)) :=
            mul_le_mul (hd.bound l v hv) (hd.bound (k - l) v hv) (norm_nonneg _)
              (mul_nonneg (hm v) (hSU0 l))
        _ = mWeight v ^ 2 * (SU l * SU (k - l)) := by ring
    intro k u hu
    unfold T1Sol
    refine DifferentiableOn.sub ?_ ?_
    · have e : (fun z => Gray (rayDir k) (I * k * rayDir k / h) (Amode z (g.coeff k)) u)
          = fun z => z * Gray (rayDir k) (I * k * rayDir k / h) (Amode 1 (g.coeff k)) u :=
        funext fun z => Gray_Amode_eq _ _ z _ u
      rw [e]
      exact differentiableOn_id.mul_const _
    · exact Gray_holo_param hϱ1 hϱ hh hκ isOpen_ball k (fun z => NSol g h z k) _ (hSN0 k)
        (fun z hz => hNd z hz k) (fun z hz v hv => by rw [mul_comm]; exact hNk z hz k v hv)
        (fun v hv => hNz k v hv) hu

end Separatrix.Dynamics
