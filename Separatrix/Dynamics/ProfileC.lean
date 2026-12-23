module

public import Separatrix.Dynamics.E1Proof

/-!
# The solution of the Hamilton–Jacobi equation for a complex profile

Auxiliary results for Lemma 9.2, items 2 and 3. The solution `TSol g h u θ z` of (E1)
constructed in Appendix A depends only on the products `z ĝ_k`. Here the same construction is
carried out for an arbitrary sequence `c = (c_k)` of complex Fourier coefficients with `c_0 = 0`
and `Σ_k e^{σ|k|} |c_k| < ∞`, that is, for the equation
`h^{-1} ∂_θ T + (∂_u T)²/(2ψ₀²) - (1 + B(θ)) ψ₀²/2 = 0`, `B(θ) = Σ_k c_k e^{ikθ}`. This gives the
solution for the complex profiles `zM + rp` and its analyticity in `(z, r)`.

* `w0C`, `WC`, `NC`, `AC`, `T1C`, `TC`: the objects of Appendix A for the profile `c`.
* `prof`: the coefficients `z ĝ_k`; `TSol_eq_TC`: `TSol g h u θ z = TC (prof g z) h u θ`.
* `profileC_uniform`: the modes of the solution, with bounds that depend only on a majorant `s` of
  `|c_k|`, and their holomorphic dependence on a parameter.
* `TC_props`: the derivatives of `TC` and the Hamilton–Jacobi equation for the profile `c`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric

/-- The modes of `w₀ = G[∂_u A]` for the profile `c`: `(∂_u A)_k = -c_k ψ₀² tanh u`. -/
def w0C (c : ℤ → ℂ) (h : ℝ) (k : ℤ) (u : ℂ) : ℂ :=
  Gray (rayDir k) (I * k * rayDir k / h) (fun v => -(c k * (psi0 v ^ 2 * Complex.tanh v))) u

/-- The solution `W` of Lemma A.5 for the profile `c`. -/
def WC (c : ℤ → ℂ) (h : ℝ) : ℤ → ℂ → ℂ := fixW h (w0C c h)

/-- The modes of `N(W) = (∂_u T₁)²/(2ψ₀²)`. -/
def NC (c : ℤ → ℂ) (h : ℝ) (k : ℤ) (v : ℂ) : ℂ :=
  (∑' l, WC c h l v * WC c h (k - l) v) / (2 * psi0 v ^ 2)

/-- The modes `A_k = c_k ψ₀²/2`. -/
def AC (a : ℂ) (u : ℂ) : ℂ := a * psi0 u ^ 2 / 2

/-- The modes `T₁,k = G[A_k] - G[N_k]`. -/
def T1C (c : ℤ → ℂ) (h : ℝ) (k : ℤ) (u : ℂ) : ℂ :=
  Gray (rayDir k) (I * k * rayDir k / h) (AC (c k)) u
    - Gray (rayDir k) (I * k * rayDir k / h) (NC c h k) u

/-- **The solution for the profile `c`**: `T(u, θ) = 4 tanh u + Σ_k T₁,k(u) e^{ikθ}`. -/
def TC (c : ℤ → ℂ) (h : ℝ) (u θ : ℂ) : ℂ :=
  4 * Complex.tanh u + ∑' k, T1C c h k u * cexp (k * θ * I)

/-- The coefficients `z ĝ_k` of the profile `zg`. -/
def prof (g : Separatrix.Borel.TrigPoly) (z : ℂ) (k : ℤ) : ℂ := z * g.coeff k

/-- The solution of (E1) is the solution for the profile `zg`. -/
theorem TSol_eq_TC (g : Separatrix.Borel.TrigPoly) (h : ℝ) (u θ z : ℂ) :
    TSol g h u θ z = TC (prof g z) h u θ := rfl

/-- The modes of `w₀` are holomorphic on `D` and dominated by `C_P h s_k`. -/
theorem w0C_dom {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ CP₂ : ℝ, 0 ≤ CP₂ ∧ ∀ κ h σ : ℝ, 0 < h → 1 ≤ κ → ∀ (c : ℤ → ℂ) (s : ℤ → ℝ), c 0 = 0 →
      (∀ k, ‖c k‖ ≤ s k) → Summable (fun k => wtS σ k * s k) →
      Dom (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) mWeight σ (w0C c h) (fun k => CP₂ * h * s k) := by
  obtain ⟨CP₂, hCP₂, hw0⟩ := lemma_A_5_w0_mode hϱ1 hϱ
  refine ⟨CP₂, hCP₂, ?_⟩
  intro κ h σ hh hκ c s hc0 hcs hsum
  have hs0 : ∀ k, 0 ≤ s k := fun k => (norm_nonneg _).trans (hcs k)
  have hκh : 0 < κ * h := mul_pos (by linarith) hh
  have hm : ∀ u, 0 ≤ mWeight u := fun u => by unfold mWeight; positivity
  have hdAd : ∀ k : ℤ, DifferentiableOn ℂ
      (fun v => -(c k * (psi0 v ^ 2 * Complex.tanh v))) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) :=
    fun k => ((differentiableOn_const _).mul (((psi0_differentiableOn hϱ1 hκh.le).pow 2).mul
      (tanh_differentiableOn hϱ1 hκh.le))).neg
  have hdAb : ∀ k : ℤ, ∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h,
      ‖-(c k * (psi0 v ^ 2 * Complex.tanh v))‖ ≤ ‖c k‖ * mWeight v := by
    intro k v _
    rw [norm_neg, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_psi0_sq_tanh_le v) (norm_nonneg _)
  have hzero : ∀ k : ℤ, k = 0 → (fun v => -(c k * (psi0 v ^ 2 * Complex.tanh v)))
      = fun _ => 0 := fun k hk => funext fun v => by rw [hk, hc0]; simp
  refine ⟨fun k => mul_nonneg (by positivity) (hs0 k), ?_, fun k => ?_, fun k u hu => ?_⟩
  · refine (hsum.mul_left (CP₂ * h)).congr fun k => ?_
    ring
  · by_cases hk : k = 0
    · have e : w0C c h k = fun _ => 0 := funext fun u => by
        unfold w0C
        rw [hzero k hk, Gray_zero_fun]
      rw [e]
      exact differentiableOn_const 0
    · exact (lemma_A_4_item2_weight hϱ1 hϱ hh hκ hk (S := ‖c k‖) (norm_nonneg _)
        (hdAd k) (hdAb k)).1
  · by_cases hk : k = 0
    · unfold w0C
      rw [hzero k hk, Gray_zero_fun, norm_zero]
      exact mul_nonneg (hm u) (mul_nonneg (by positivity) (hs0 k))
    · have h1 := hw0 κ h hh hκ (c k) 1 k hk u hu
      simp only [norm_one, mul_one] at h1
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        have h2 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
        exact_mod_cast h2
      have h4 : h / |(k : ℝ)| ≤ h := div_le_self hh.le hk1
      have h5 : 0 ≤ mWeight u * s k := mul_nonneg (hm u) (hs0 k)
      calc _ ≤ CP₂ * (h / |(k : ℝ)|) * mWeight u * ‖c k‖ := h1
        _ ≤ CP₂ * (h / |(k : ℝ)|) * mWeight u * s k :=
            mul_le_mul_of_nonneg_left (hcs k) (mul_nonneg (by positivity) (hm u))
        _ = CP₂ * (h / |(k : ℝ)|) * (mWeight u * s k) := by ring
        _ ≤ CP₂ * h * (mWeight u * s k) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hCP₂) h5
        _ = mWeight u * (CP₂ * h * s k) := by ring

/-- **The solution of Lemma A.5 for the profile `c`** with a majorant that depends only on `s`,
`|c_k| ≤ s_k`, and its holomorphic dependence on a parameter. -/
theorem WC_dom {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ CP₁ C₃ CP₂ : ℝ, 0 ≤ CP₁ ∧ 0 < C₃ ∧ 0 ≤ CP₂ ∧ ∀ κ h σ : ℝ, 0 < h → 1 ≤ κ →
      κ * h ≤ 1 → 0 < σ → ∀ s : ℤ → ℝ, (∀ k, 0 ≤ s k) → Summable (fun k => wtS σ k * s k) →
      8 * (1 + CP₁) * C₃ * CP₂ * nrmS σ s ≤ κ →
      (∀ c : ℤ → ℂ, c 0 = 0 → (∀ k, ‖c k‖ ≤ s k) →
        Dom (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) mWeight σ (WC c h)
          (eM (1 + CP₁) (C₃ / (2 * (κ * h))) (fun k => CP₂ * h * s k) 0) ∧
        nrmS σ (eM (1 + CP₁) (C₃ / (2 * (κ * h))) (fun k => CP₂ * h * s k) 0)
          ≤ 2 * (CP₂ * h * nrmS σ s) ∧
        ∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, WC c h k u = w0C c h k u - BopW h k (NC c h k) u) ∧
      ∀ Z : Set ℂ, IsOpen Z → ∀ c : ℂ → ℤ → ℂ, (∀ ζ ∈ Z, c ζ 0 = 0) →
        (∀ ζ ∈ Z, ∀ k, ‖c ζ k‖ ≤ s k) → (∀ k, DifferentiableOn ℂ (fun ζ => c ζ k) Z) →
        ∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, DifferentiableOn ℂ (fun ζ => WC (c ζ) h k u) Z := by
  obtain ⟨CP₁, C₃, hCP₁, hC₃, hA5⟩ := lemma_A_5_explicit hϱ1 hϱ
  obtain ⟨CP₂, hCP₂, hw0d⟩ := w0C_dom hϱ1 hϱ
  refine ⟨CP₁, C₃, CP₂, hCP₁, hC₃, hCP₂, ?_⟩
  intro κ h σ hh hκ hκh1 hσ s hs0 hsum hsmall
  have hκh : 0 < κ * h := mul_pos (by linarith) hh
  have hN0 : 0 ≤ nrmS σ s := nrmS_nonneg hs0
  have hns₀ : nrmS σ (fun k => CP₂ * h * s k) = CP₂ * h * nrmS σ s := nrmS_smul (CP₂ * h) s
  have hsm : (1 + CP₁) * (C₃ / (2 * (κ * h))) * (2 * nrmS σ (fun k => CP₂ * h * s k))
      ≤ 1 / 8 := by
    rw [hns₀]
    have e : (1 + CP₁) * (C₃ / (2 * (κ * h))) * (2 * (CP₂ * h * nrmS σ s))
        = (1 + CP₁) * C₃ * CP₂ * nrmS σ s / κ := by
      field_simp
    rw [e, div_le_iff₀ (by linarith)]
    linarith
  have hρ0 : 0 ≤ 2 * nrmS σ (fun k => CP₂ * h * s k) := by rw [hns₀]; positivity
  obtain ⟨hA, hB⟩ := hA5 κ h σ (2 * nrmS σ (fun k => CP₂ * h * s k)) hh hκ hκh1 hσ.le hρ0 hsm
  refine ⟨fun c hc0 hcs => ?_, fun Z hZ c hc0 hcs hcd k u hu => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hA (w0C c h) _ (hw0d κ h σ hh hκ c s hc0 hcs hsum) (by linarith)
    rw [hns₀] at h2
    exact ⟨h1, h2, h3⟩
  · refine hB Z hZ (fun ζ => w0C (c ζ) h) _
      (fun ζ hζ => hw0d κ h σ hh hκ (c ζ) s (hc0 ζ hζ) (hcs ζ hζ) hsum) (fun k u _ => ?_)
      (by linarith) k u hu
    have e : (fun ζ => w0C (c ζ) h k u) = fun ζ => c ζ k * Gray (rayDir k)
        (I * k * rayDir k / h) (fun v => -(psi0 v ^ 2 * Complex.tanh v)) u := by
      funext ζ
      unfold w0C
      rw [← Gray_const_mul]
      congr 1
      funext v
      ring
    rw [e]
    exact (hcd k).mul_const _

/-- **The modes of the solution for all profiles `|c_k| ≤ s_k` at once**: there are `K₀, C_P` such
that for `h > 0`, `κ ≥ 1`, `κh ≤ 1`, `σ > 0` and `κ ≥ K₀ ‖s‖`, `‖s‖ = Σ_k e^{σ|k|} s_k`, there is a
summable bound `b`, which depends only on `s`, `κ`, `h`, `σ`, with the mode equations and bounds
below, and `T₁,k` is holomorphic in a parameter on which `c` depends holomorphically. -/
theorem profileC_uniform {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ K₀ CP : ℝ, 0 ≤ K₀ ∧ 0 ≤ CP ∧ ∀ κ h σ : ℝ, 0 < h → 1 ≤ κ → κ * h ≤ 1 → 0 < σ →
      ∀ s : ℤ → ℝ, (∀ k, 0 ≤ s k) → Summable (fun k => wtS σ k * s k) → K₀ * nrmS σ s ≤ κ →
      ∃ b : ℤ → ℝ, Summable (fun k => b k * Real.exp (|(k : ℝ)| * σ)) ∧
        (∀ c : ℤ → ℂ, c 0 = 0 → (∀ k, ‖c k‖ ≤ s k) →
          (∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, HasDerivAt (T1C c h k) (WC c h k u) u) ∧
          (∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, WC c h k u + I * k / h * T1C c h k u
            = c k * psi0 u ^ 2 / 2
              - (∑' l, WC c h l u * WC c h (k - l) u) / (2 * psi0 u ^ 2)) ∧
          (∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖T1C c h k u‖ ≤ b k) ∧
          (∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖WC c h k u‖ ≤ b k) ∧
          ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ∀ θ : ℂ, |θ.im| < σ →
            ‖∑' k, WC c h k u * cexp (k * θ * I)‖
              ≤ mWeight u * (2 * (CP * h * nrmS σ s))) ∧
        ∀ Z : Set ℂ, IsOpen Z → ∀ c : ℂ → ℤ → ℂ, (∀ ζ ∈ Z, c ζ 0 = 0) →
          (∀ ζ ∈ Z, ∀ k, ‖c ζ k‖ ≤ s k) → (∀ k, DifferentiableOn ℂ (fun ζ => c ζ k) Z) →
          ∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, DifferentiableOn ℂ (fun ζ => T1C (c ζ) h k u) Z := by
  obtain ⟨CP₁, C₃, CP₂, hCP₁, hC₃, hCP₂, hW⟩ := WC_dom hϱ1 hϱ
  obtain ⟨C₃', hC₃', hNbd⟩ := lemma_A_5_N_bound hϱ1 hϱ
  obtain ⟨M₁, hM₁, hmbd⟩ := mWeight_bounded_D hϱ1 hϱ
  refine ⟨8 * (1 + CP₁) * C₃ * CP₂, CP₂, by positivity, hCP₂, ?_⟩
  intro κ h σ hh hκ hκh1 hσ s hs0 hsum hsmall
  obtain ⟨hsol, hWz⟩ := hW κ h σ hh hκ hκh1 hσ s hs0 hsum hsmall
  have hκh : 0 < κ * h := mul_pos (by linarith) hh
  have hm : ∀ u, 0 ≤ mWeight u := fun u => by unfold mWeight; positivity
  -- the majorant `S_U`, common to all `c`
  obtain ⟨SU, hSU⟩ : ∃ S : ℤ → ℝ, S = eM (1 + CP₁) (C₃ / (2 * (κ * h)))
      (fun k => CP₂ * h * s k) 0 := ⟨_, rfl⟩
  have hdomU : ∀ c : ℤ → ℂ, c 0 = 0 → (∀ k, ‖c k‖ ≤ s k) →
      Dom (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) mWeight σ (WC c h) SU :=
    fun c hc0 hcs => hSU ▸ (hsol c hc0 hcs).1
  have h00 := hdomU (fun _ => 0) rfl (fun k => by rw [norm_zero]; exact hs0 k)
  have hSU0 : ∀ k, 0 ≤ SU k := h00.nonneg
  have hSUs : Summable fun k => wtS σ k * SU k := h00.summ
  obtain ⟨Mb, hMb⟩ : ∃ x : ℝ, x = M₁ * max 1 ((Real.sqrt 2 / (κ * h)) ^ 3) := ⟨_, rfl⟩
  have hMb0 : 0 ≤ Mb := by rw [hMb]; positivity
  have hmb : ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, mWeight u ≤ Mb := fun u hu => hMb ▸ hmbd κ h hκh u hu
  obtain ⟨hconvU, hconvsumU, -⟩ := weighted_conv_le hσ.le hSU0 hSU0 hSUs hSUs
  have hc0 : 0 ≤ C₃' / (2 * (κ * h)) := by positivity
  have hSN0 : ∀ k, 0 ≤ C₃' / (2 * (κ * h)) * ∑' l, SU l * SU (k - l) := fun k =>
    mul_nonneg hc0 (tsum_nonneg fun l => mul_nonneg (hSU0 l) (hSU0 (k - l)))
  obtain ⟨Kc, hKc0, hGb⟩ := Gray_bound_D hϱ1 hϱ κ h hh hκ
  -- the modes of `N(W)`
  have hNk : ∀ c : ℤ → ℂ, c 0 = 0 → (∀ k, ‖c k‖ ≤ s k) → ∀ k, ∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h,
      ‖NC c h k v‖ ≤ (C₃' / (2 * (κ * h)) * ∑' l, SU l * SU (k - l)) * mWeight v := by
    intro c hc hcs k v hv
    have hd := hdomU c hc hcs
    obtain ⟨hNb, -⟩ := hNbd κ h σ hκh hκh1 hσ.le (WC c h) (WC c h) SU SU hSU0 hSU0 hSUs
      hSUs hd.bound hd.bound
    calc ‖NC c h k v‖
        ≤ mWeight v * (C₃' / (2 * (κ * h))) * ∑' l, SU l * SU (k - l) := hNb k v hv
      _ = _ := by ring
  have hNd : ∀ c : ℤ → ℂ, c 0 = 0 → (∀ k, ‖c k‖ ≤ s k) → ∀ k,
      DifferentiableOn ℂ (NC c h k) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) := fun c hc hcs k =>
    N_mode_differentiableOn hϱ1 hϱ hκh hSU0 hSU0 (hconvU k) (hdomU c hc hcs).bound
      (hdomU c hc hcs).bound (hdomU c hc hcs).holo (hdomU c hc hcs).holo
  -- the modes `A_k`
  have hgk : ∀ (c : ℤ → ℂ), c 0 = 0 → ∀ k : ℤ,
      c k * ((if k = 0 then (0 : ℝ) else 1 : ℝ) : ℂ) = c k := by
    intro c hc k
    by_cases hk : k = 0
    · rw [hk, hc, zero_mul]
    · simp [hk]
  have hAA : ∀ (c : ℤ → ℂ), c 0 = 0 → ∀ k : ℤ,
      Amode (c k) (if k = 0 then (0 : ℝ) else 1) = AC (c k) := fun c hc k => by
    funext u
    unfold Amode AC
    rw [hgk c hc k]
  have hACb : ∀ (a : ℂ) (u : ℂ), ‖AC a u‖ ≤ ‖a‖ / 2 * mWeight u := by
    intro a u
    have h1 := (Amode_props (ϱ₂ := ϱ₂) (κ := κ) (h := h) hϱ1 hκh.le a 1).2.1 u
    have e : Amode a 1 u = AC a u := by unfold Amode AC; simp
    rw [e, abs_one, mul_one] at h1
    linarith
  refine ⟨fun k => Mb * SU k + Kc * (s k / 2
    + C₃' / (2 * (κ * h)) * ∑' l, SU l * SU (k - l)), ?_, fun c hc hcs => ?_, ?_⟩
  · refine (((hSUs.mul_left Mb).add (((hsum.mul_left (1 / 2)).add
      (hconvsumU.mul_left (C₃' / (2 * (κ * h))))).mul_left Kc))).congr fun k => ?_
    unfold wtS
    rw [mul_comm σ]
    ring
  · -- one profile: the mode equations and the bounds
    obtain ⟨hdz, hnz, hfix⟩ := hsol c hc hcs
    have hmodes := fun (k : ℤ) (v : ℂ) (hv : v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h) =>
      mode_A13 hϱ1 hϱ hh hκ k (z := c k) (gk := if k = 0 then (0 : ℝ) else 1)
        (fun hk => by simp [hk]) (hSN0 k) (hNd c hc hcs k) (hNk c hc hcs k) hv
        (Wk := WC c h k v) (by
          rw [hfix k v hv]
          unfold w0C
          rw [hgk c hc k])
    have hT1e : ∀ k : ℤ, (fun v => Gray (rayDir k) (I * k * rayDir k / h)
          (Amode (c k) (if k = 0 then (0 : ℝ) else 1)) v
        - Gray (rayDir k) (I * k * rayDir k / h) (NC c h k) v) = T1C c h k := fun k => by
      funext v
      unfold T1C
      rw [hAA c hc k]
    refine ⟨fun k v hv => ?_, fun k v hv => ?_, fun k v hv => ?_, fun k v hv => ?_,
      fun v hv θ hθ => ?_⟩
    · have h1 := (hmodes k v hv).1
      rwa [hT1e k] at h1
    · have h1 := (hmodes k v hv).2
      rw [hAA c hc k] at h1
      exact h1
    · have hA := hGb k (AC (c k)) (‖c k‖ / 2) (by positivity) (fun w _ => hACb (c k) w) v hv
      have hN := hGb k _ _ (hSN0 k) (hNk c hc hcs k) v hv
      have hzg : Kc * (‖c k‖ / 2) ≤ Kc * (s k / 2) :=
        mul_le_mul_of_nonneg_left (by linarith [hcs k]) hKc0
      have hS0 : 0 ≤ Mb * SU k := mul_nonneg hMb0 (hSU0 k)
      calc ‖T1C c h k v‖
          ≤ ‖Gray (rayDir k) (I * k * rayDir k / h) (AC (c k)) v‖
            + ‖Gray (rayDir k) (I * k * rayDir k / h) (NC c h k) v‖ := norm_sub_le _ _
        _ ≤ Kc * (‖c k‖ / 2)
            + Kc * (C₃' / (2 * (κ * h)) * ∑' l, SU l * SU (k - l)) := add_le_add hA hN
        _ ≤ _ := by linarith
    · have h1 := (hdomU c hc hcs).bound k v hv
      have h2 : mWeight v * SU k ≤ Mb * SU k := mul_le_mul_of_nonneg_right (hmb v hv) (hSU0 k)
      have h3 : 0 ≤ Kc * (s k / 2 + C₃' / (2 * (κ * h)) * ∑' l, SU l * SU (k - l)) :=
        mul_nonneg hKc0 (add_nonneg (by linarith [hs0 k]) (hSN0 k))
      linarith
    · have hs := hdz.summ.hasSum.mul_left (mWeight v)
      have hwb : ‖∑' k, WC c h k v * cexp (k * θ * I)‖
          ≤ mWeight v * nrmS σ (eM (1 + CP₁) (C₃ / (2 * (κ * h)))
            (fun k => CP₂ * h * s k) 0) := by
        refine tsum_of_norm_bounded hs fun k => ?_
        rw [norm_mul]
        have h1 := hdz.bound k v hv
        have h2 := norm_cexp_mode_le (k := k) hθ
        have h3 : Real.exp (|(k : ℝ)| * σ) = wtS σ k := by unfold wtS; rw [mul_comm]
        rw [h3] at h2
        calc ‖WC c h k v‖ * ‖cexp (k * θ * I)‖
            ≤ (mWeight v * eM (1 + CP₁) (C₃ / (2 * (κ * h)))
                (fun k => CP₂ * h * s k) 0 k) * wtS σ k :=
              mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (hm v) (hdz.nonneg k))
          _ = _ := by ring
      exact hwb.trans (mul_le_mul_of_nonneg_left hnz (hm v))
  · -- holomorphy in the parameter
    intro Z hZ c hc hcs hcd
    have hNz : ∀ k, ∀ v ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h,
        DifferentiableOn ℂ (fun ζ => NC (c ζ) h k v) Z := by
      intro k v hv
      unfold NC
      refine DifferentiableOn.div_const ?_ _
      refine differentiableOn_tsum_of_summable_norm
        (u := fun l => mWeight v ^ 2 * (SU l * SU (k - l))) ((hconvU k).mul_left _)
        (fun l => (hWz Z hZ c hc hcs hcd l v hv).mul (hWz Z hZ c hc hcs hcd (k - l) v hv)) hZ ?_
      intro l ζ hζ
      have hd := hdomU (c ζ) (hc ζ hζ) (hcs ζ hζ)
      rw [norm_mul]
      calc ‖WC (c ζ) h l v‖ * ‖WC (c ζ) h (k - l) v‖
          ≤ (mWeight v * SU l) * (mWeight v * SU (k - l)) :=
            mul_le_mul (hd.bound l v hv) (hd.bound (k - l) v hv) (norm_nonneg _)
              (mul_nonneg (hm v) (hSU0 l))
        _ = mWeight v ^ 2 * (SU l * SU (k - l)) := by ring
    intro k u hu
    unfold T1C
    refine DifferentiableOn.sub ?_ ?_
    · have e : (fun ζ => Gray (rayDir k) (I * k * rayDir k / h) (AC (c ζ k)) u)
          = fun ζ => c ζ k * Gray (rayDir k) (I * k * rayDir k / h) (AC 1) u := by
        funext ζ
        rw [← Gray_const_mul]
        congr 1
        funext v
        unfold AC
        ring
      rw [e]
      exact (hcd k).mul_const _
    · exact Gray_holo_param hϱ1 hϱ hh hκ hZ k (fun ζ => NC (c ζ) h k) _ (hSN0 k)
        (fun ζ hζ => hNd (c ζ) (hc ζ hζ) (hcs ζ hζ) k)
        (fun ζ hζ v hv => by rw [mul_comm]; exact hNk (c ζ) (hc ζ hζ) (hcs ζ hζ) k v hv)
        (fun v hv => hNz k v hv) hu

/-- **The derivatives of the solution and the Hamilton–Jacobi equation for the profile `c`**,
`h^{-1} ∂_θ T + (∂_u T)²/(2ψ₀²) - (1 + B(θ)) ψ₀²/2 = 0`, `B(θ) = Σ_k c_k e^{ikθ}`, from the mode
equations and bounds of `profileC_uniform`. -/
theorem TC_props {c : ℤ → ℂ} {h σ : ℝ} {U : Set ℂ} (hU : IsOpen U) {b s : ℤ → ℝ}
    (hb : Summable fun k => b k * Real.exp (|(k : ℝ)| * σ))
    (hT : ∀ k, ∀ u ∈ U, HasDerivAt (T1C c h k) (WC c h k u) u)
    (hmode : ∀ k, ∀ u ∈ U, WC c h k u + I * k / h * T1C c h k u
      = c k * psi0 u ^ 2 / 2 - (∑' l, WC c h l u * WC c h (k - l) u) / (2 * psi0 u ^ 2))
    (hTb : ∀ k, ∀ u ∈ U, ‖T1C c h k u‖ ≤ b k) (hWb : ∀ k, ∀ u ∈ U, ‖WC c h k u‖ ≤ b k)
    (hcosh : ∀ u ∈ U, Complex.cosh u ≠ 0) (hcs : ∀ k, ‖c k‖ ≤ s k)
    (hsum : Summable fun k => wtS σ k * s k) {u θ : ℂ} (hu : u ∈ U) (hθ : |θ.im| < σ) :
    HasDerivAt (fun u' => TC c h u' θ) (psi0 u ^ 2 + ∑' k, WC c h k u * cexp (k * θ * I)) u ∧
      HasDerivAt (fun θ' => TC c h u θ') (∑' k, T1C c h k u * (k * I * cexp (k * θ * I))) θ ∧
      1 / (h : ℂ) * (∑' k, T1C c h k u * (k * I * cexp (k * θ * I)))
        + (psi0 u ^ 2 + ∑' k, WC c h k u * cexp (k * θ * I)) ^ 2 / (2 * psi0 u ^ 2)
        - (1 + ∑' k, c k * cexp (k * θ * I)) * psi0 u ^ 2 / 2 = 0 := by
  obtain ⟨hdu, hdθ, hcomb⟩ := fourier_mode_assembly hU hb hT hmode hTb hWb hu hθ
  have hψ : psi0 u ≠ 0 := by
    rw [psi0]
    exact div_ne_zero two_ne_zero (hcosh u hu)
  have hb0 : ∀ k, 0 ≤ b k := fun k => (norm_nonneg _).trans (hTb k u hu)
  have hd2 : HasDerivAt (fun θ' => TC c h u θ')
      (∑' k, T1C c h k u * (k * I * cexp (k * θ * I))) θ := by
    have h1 := (hasDerivAt_const θ (4 * Complex.tanh u)).add hdθ
    rw [zero_add] at h1
    exact h1
  refine ⟨(hasDerivAt_T0 (hcosh u hu)).add hdu, hd2, ?_⟩
  have hWn : Summable fun k => ‖WC c h k u * cexp (k * θ * I)‖ := by
    refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_) hb
    rw [norm_mul]
    exact mul_le_mul (hWb k u hu) (norm_cexp_mode_le hθ) (norm_nonneg _) (hb0 k)
  -- the modes of the right-hand side
  have hcn : Summable fun k => c k * cexp (k * θ * I) := by
    refine Summable.of_norm_bounded hsum fun k => ?_
    rw [norm_mul, mul_comm]
    have h3 : Real.exp (|(k : ℝ)| * σ) = wtS σ k := by unfold wtS; rw [mul_comm]
    have h2 := norm_cexp_mode_le (k := k) hθ
    rw [h3] at h2
    exact mul_le_mul h2 (hcs k) (norm_nonneg _) (wtS_pos σ k).le
  have hA : Summable fun k => c k * psi0 u ^ 2 / 2 * cexp (k * θ * I) := by
    refine (hcn.mul_left (psi0 u ^ 2 / 2)).congr fun k => ?_
    ring
  have hsW : Summable fun k => WC c h k u * cexp (k * θ * I) := hWn.of_norm
  have hsT : Summable fun k => T1C c h k u * (k * I * cexp (k * θ * I)) := by
    have hS : IsOpen {θ' : ℂ | |θ'.im| < σ} :=
      isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    refine summable_deriv_of_bound hS hb (F := fun k θ' => T1C c h k u * cexp (k * θ' * I))
      (G := fun k θ' => T1C c h k u * (k * I * cexp (k * θ' * I))) (fun k x _ => ?_)
      (fun k x hx => ?_) hθ
    · have h1 : HasDerivAt (fun θ' : ℂ => (k : ℂ) * θ' * I) (k * I) x := by
        simpa using ((hasDerivAt_id x).const_mul (k : ℂ)).mul_const I
      have h3 := h1.cexp.const_mul (T1C c h k u)
      convert h3 using 1
      ring
    · rw [norm_mul]
      exact mul_le_mul (hTb k u hu) (norm_cexp_mode_le hx) (norm_nonneg _) (hb0 k)
  have hR : Summable fun k => (c k * psi0 u ^ 2 / 2
      - (∑' l, WC c h l u * WC c h (k - l) u) / (2 * psi0 u ^ 2)) * cexp (k * θ * I) := by
    refine ((hsW.add (hsT.mul_left (1 / (h : ℂ))))).congr fun k => ?_
    rw [← hmode k u hu]
    ring
  have hN : Summable fun k =>
      (∑' l, WC c h l u * WC c h (k - l) u) / (2 * psi0 u ^ 2) * cexp (k * θ * I) := by
    refine (hA.sub hR).congr fun k => ?_
    ring
  have e1 : ∀ k, (c k * psi0 u ^ 2 / 2
      - (∑' l, WC c h l u * WC c h (k - l) u) / (2 * psi0 u ^ 2)) * cexp (k * θ * I)
      = c k * psi0 u ^ 2 / 2 * cexp (k * θ * I)
        - (∑' l, WC c h l u * WC c h (k - l) u) / (2 * psi0 u ^ 2) * cexp (k * θ * I) :=
    fun k => by ring
  have e2 : ∑' k, c k * psi0 u ^ 2 / 2 * cexp (k * θ * I)
      = (∑' k : ℤ, c k * cexp (k * θ * I)) * psi0 u ^ 2 / 2 := by
    rw [show (fun k : ℤ => c k * psi0 u ^ 2 / 2 * cexp (k * θ * I))
      = fun k => (psi0 u ^ 2 / 2) * (c k * cexp (k * θ * I)) from
      funext fun k => by ring, tsum_mul_left]
    ring
  have e3 : ∑' k, (∑' l, WC c h l u * WC c h (k - l) u) / (2 * psi0 u ^ 2) * cexp (k * θ * I)
      = (∑' k, WC c h k u * cexp (k * θ * I)) ^ 2 / (2 * psi0 u ^ 2) := by
    rw [fourier_square hWn, show (fun k : ℤ =>
        (∑' l, WC c h l u * WC c h (k - l) u) / (2 * psi0 u ^ 2) * cexp (k * θ * I))
      = fun k => (2 * psi0 u ^ 2)⁻¹ * ((∑' l, WC c h l u * WC c h (k - l) u)
        * cexp (k * θ * I)) from funext fun k => by ring, tsum_mul_left]
    ring
  rw [tsum_congr e1, hA.tsum_sub hN, e2, e3] at hcomb
  obtain ⟨X, hX⟩ : ∃ X, X = ∑' k, WC c h k u * cexp (k * θ * I) := ⟨_, rfl⟩
  rw [← hX] at hcomb ⊢
  have e4 : (psi0 u ^ 2 + X) ^ 2 / (2 * psi0 u ^ 2)
      = psi0 u ^ 2 / 2 + X + X ^ 2 / (2 * psi0 u ^ 2) := by
    field_simp
    ring
  rw [e4]
  linear_combination hcomb

end Separatrix.Dynamics
