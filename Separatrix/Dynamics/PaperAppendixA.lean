module

public import Separatrix.Dynamics.AppendixAUnif
public import Separatrix.Dynamics.Osgood

/-!
# Lemmas A.4 and A.5 in the paper's form

Section A.7. The proof of (E1) uses majorants of the modes. Here the same results are
stated for the space `X` of the paper: functions `f = Σ_k f_k(u) e^{ikθ}` with coefficients analytic
on `D = D^loc ∪ D^out` and with the finite norm (A.12), `‖f‖ = Σ_k e^{|k|σ} sup_D |f_k|/m`.

* `supQ`, `InX`, `normX`, `funX`: `sup_D |φ|/m`, the space `X`, its norm, the function `f(u, θ)`;
  `InX.dom`, `inX_of_dom`: the relation with the majorants; `InX.norm_fun_le`: `|f| ≤ m ‖f‖`.
* `GX`, `BX`, `NX`: the operators `G`, `B` of (A.14) and `N(w) = w²/(2ψ₀²)`.
* `lemma_A_4_paper`: **Lemma A.4**.
* `gStar`: `‖g‖_* = Σ_{k ≠ 0} e^{|k|σ} |g_k|/|k|`; `lemma_A_5_paper`: **Lemma A.5**.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Laplace
open scoped Real

/-- `sup_{u ∈ D} |φ(u)|/m(u)`. -/
def supQ (D : Set ℂ) (φ : ℂ → ℂ) : ℝ := ⨆ u : D, ‖φ u‖ / mWeight u

/-- **The space `X`** of Section A.7: the coefficients `f_k` are analytic on `D` and `‖f‖ < ∞`. -/
structure InX (D : Set ℂ) (σ : ℝ) (f : ℤ → ℂ → ℂ) : Prop where
  holo : ∀ k, DifferentiableOn ℂ (f k) D
  bdd : ∀ k, BddAbove (range fun u : D => ‖f k u‖ / mWeight u)
  summable : Summable fun k => wtS σ k * supQ D (f k)

/-- **The norm (A.12)**: `‖f‖ = Σ_k e^{|k|σ} sup_D |f_k|/m`. -/
def normX (D : Set ℂ) (σ : ℝ) (f : ℤ → ℂ → ℂ) : ℝ := ∑' k, wtS σ k * supQ D (f k)

/-- The function `f(u, θ) = Σ_k f_k(u) e^{ikθ}`. -/
def funX (f : ℤ → ℂ → ℂ) (u θ : ℂ) : ℂ := ∑' k, f k u * cexp (k * θ * I)

theorem mWeight_nonneg_all (u : ℂ) : 0 ≤ mWeight u := by unfold mWeight; positivity

theorem mWeight_pos {u : ℂ} (hu : Complex.cosh u ≠ 0) : 0 < mWeight u := by
  have h1 : psi0 u ≠ 0 := div_ne_zero two_ne_zero hu
  have h2 := norm_pos_iff.mpr h1
  unfold mWeight
  positivity

theorem supQ_nonneg (D : Set ℂ) (φ : ℂ → ℂ) : 0 ≤ supQ D φ :=
  Real.iSup_nonneg fun u => div_nonneg (norm_nonneg _) (mWeight_nonneg_all u)

section

variable {D : Set ℂ} {σ : ℝ} {f : ℤ → ℂ → ℂ}

theorem supQ_le {φ : ℂ → ℂ} {s : ℝ} (hD : ∀ u ∈ D, Complex.cosh u ≠ 0) (hs : 0 ≤ s)
    (h : ∀ u ∈ D, ‖φ u‖ ≤ mWeight u * s) : supQ D φ ≤ s := by
  refine Real.iSup_le (fun u => ?_) hs
  rw [div_le_iff₀ (mWeight_pos (hD u u.property)), mul_comm]
  exact h u u.property

theorem InX.norm_le (hf : InX D σ f) (hD : ∀ u ∈ D, Complex.cosh u ≠ 0) (k : ℤ) {u : ℂ}
    (hu : u ∈ D) : ‖f k u‖ ≤ mWeight u * supQ D (f k) := by
  have h1 : ‖f k u‖ / mWeight u ≤ supQ D (f k) := le_ciSup (hf.bdd k) ⟨u, hu⟩
  rw [div_le_iff₀ (mWeight_pos (hD u hu))] at h1
  linarith

/-- The majorant `s_k = sup_D |f_k|/m` of `f ∈ X`. -/
theorem InX.dom (hf : InX D σ f) (hD : ∀ u ∈ D, Complex.cosh u ≠ 0) :
    Dom D mWeight σ f fun k => supQ D (f k) :=
  ⟨fun _ => supQ_nonneg _ _, hf.summable, hf.holo, fun k _ hu => hf.norm_le hD k hu⟩

/-- A family with a summable majorant belongs to `X`, and `‖f‖ ≤ ‖s‖`. -/
theorem inX_of_dom {s : ℤ → ℝ} (h : Dom D mWeight σ f s) (hD : ∀ u ∈ D, Complex.cosh u ≠ 0) :
    InX D σ f ∧ normX D σ f ≤ nrmS σ s := by
  have hle : ∀ k, supQ D (f k) ≤ s k := fun k => supQ_le hD (h.nonneg k) (h.bound k)
  have hle' : ∀ k, wtS σ k * supQ D (f k) ≤ wtS σ k * s k := fun k =>
    mul_le_mul_of_nonneg_left (hle k) (wtS_pos σ k).le
  have hs : Summable fun k => wtS σ k * supQ D (f k) :=
    h.summ.of_nonneg_of_le (fun k => mul_nonneg (wtS_pos σ k).le (supQ_nonneg _ _)) hle'
  refine ⟨⟨h.holo, fun k => ⟨s k, ?_⟩, hs⟩, hs.tsum_le_tsum hle' h.summ⟩
  rintro _ ⟨u, rfl⟩
  simp only
  rw [div_le_iff₀ (mWeight_pos (hD u u.property)), mul_comm]
  exact h.bound k u u.property

/-- `|f(u, θ)| ≤ m(u) ‖f‖` for `|Im θ| ≤ σ`. -/
theorem InX.norm_fun_le (hf : InX D σ f) (hD : ∀ u ∈ D, Complex.cosh u ≠ 0) {u θ : ℂ} (hu : u ∈ D)
    (hθ : |θ.im| ≤ σ) :
    Summable (fun k => ‖f k u * cexp (k * θ * I)‖) ∧ ‖funX f u θ‖ ≤ mWeight u * normX D σ f := by
  have hterm : ∀ k : ℤ, ‖f k u * cexp (k * θ * I)‖ ≤ mWeight u * (wtS σ k * supQ D (f k)) := by
    intro k
    have h1 : ‖cexp (k * θ * I)‖ ≤ wtS σ k := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      have h2 : ((k : ℂ) * θ * I).re = -((k : ℝ) * θ.im) := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [h2]
      calc -((k : ℝ) * θ.im) ≤ |(k : ℝ) * θ.im| := neg_le_abs _
        _ = |θ.im| * |(k : ℝ)| := by rw [abs_mul, mul_comm]
        _ ≤ σ * |(k : ℝ)| := by gcongr
    rw [norm_mul]
    calc ‖f k u‖ * ‖cexp (k * θ * I)‖ ≤ (mWeight u * supQ D (f k)) * wtS σ k :=
          mul_le_mul (hf.norm_le hD k hu) h1 (norm_nonneg _)
            (mul_nonneg (mWeight_nonneg_all u) (supQ_nonneg _ _))
      _ = mWeight u * (wtS σ k * supQ D (f k)) := by ring
  have hs := (hf.summable.mul_left (mWeight u)).of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  refine ⟨hs, (norm_tsum_le_tsum_norm hs).trans ?_⟩
  refine (hs.tsum_le_tsum hterm (hf.summable.mul_left _)).trans (le_of_eq ?_)
  rw [tsum_mul_left]
  rfl

end

/-- **The operator `G`** of (A.14): `G[f]_k(u) = d_k ∫_0^∞ e^{-ik d_k t/h} f_k(u - d_k t) dt`. -/
def GX (h : ℝ) (f : ℤ → ℂ → ℂ) (k : ℤ) : ℂ → ℂ :=
  Gray (rayDir k) (I * k * rayDir k / h) (f k)

/-- **The operator `B`** of (A.14): `B[f] = f - h^{-1} ∂_θ G[f]`. -/
def BX (h : ℝ) (f : ℤ → ℂ → ℂ) (k : ℤ) (u : ℂ) : ℂ := f k u - I * k / h * GX h f k u

/-- The coefficients of `N(w) = w²/(2ψ₀²)`. -/
def NX (w : ℤ → ℂ → ℂ) (k : ℤ) (u : ℂ) : ℂ := (∑' l, w l u * w (k - l) u) / (2 * psi0 u ^ 2)

/-- **Lemma A.4.** There is `C_P`, depending only on `ϱ₁, ϱ₂`, such that for `h > 0`, `κ ≥ 1` and
`f ∈ X`:
1. `|G[f]_k(u)| ≤ C_P (h/|k|) m(u) sup_D |f_k/m|` for `k ≠ 0`; `h^{-1} ∂_θ G[f]`, `B[f] ∈ X`,
   `‖h^{-1} ∂_θ G[f]‖ ≤ C_P ‖f‖`, `‖B[f]‖ ≤ (1 + C_P) ‖f‖`;
2. the coefficients `G[f]_k` are analytic on `D`, `∂_u G[f]_k = B[f]_k`, and for the functions
   `∂_u G[f] = B[f]`, `L G[f] = h^{-1} ∂_θ G[f] + ∂_u G[f] = f` on `D × 𝕋_σ`;
3. if also `∂_u f ∈ X`, then `∂_u G[f] = G[∂_u f]`. -/
theorem lemma_A_4_paper {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ CP : ℝ, 0 ≤ CP ∧ ∀ κ h σ : ℝ, 0 < h → 1 ≤ κ → ∀ f : ℤ → ℂ → ℂ,
      InX (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) σ f →
      ((∀ k : ℤ, k ≠ 0 → ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖GX h f k u‖
          ≤ CP * (h / |(k : ℝ)|) * mWeight u * supQ (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) (f k)) ∧
        (InX (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) σ (fun k u => I * k / h * GX h f k u) ∧
          normX (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) σ (fun k u => I * k / h * GX h f k u)
            ≤ CP * normX (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) σ f) ∧
        InX (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) σ (BX h f) ∧
          normX (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) σ (BX h f)
            ≤ (1 + CP) * normX (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) σ f) ∧
      ((∀ k, DifferentiableOn ℂ (GX h f k) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) ∧
          ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, HasDerivAt (GX h f k) (BX h f k u) u) ∧
        ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ∀ θ : ℂ, |θ.im| < σ → ∃ Gθ : ℂ,
          HasDerivAt (fun u' => funX (GX h f) u' θ) (funX (BX h f) u θ) u ∧
          HasDerivAt (fun θ' => funX (GX h f) u θ') Gθ θ ∧
          1 / (h : ℂ) * Gθ + funX (BX h f) u θ = funX f u θ) ∧
      (InX (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) σ (fun k => deriv (f k)) →
        ∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h,
          HasDerivAt (GX h f k) (GX h (fun k => deriv (f k)) k u) u) := by
  obtain ⟨CP₁, hCP₁, hA1⟩ := lemma_A_4_item1_weight hϱ1 hϱ
  obtain ⟨CP₂, hCP₂, hA2⟩ := lemma_A_4_item1_norm hϱ1 hϱ
  obtain ⟨M₁, hM₁, hmbd⟩ := mWeight_bounded_D hϱ1 hϱ
  have hGb := Gray_bound_D hϱ1 hϱ
  obtain ⟨CP, hCP⟩ : ∃ x, x = max CP₁ CP₂ := ⟨_, rfl⟩
  have h1C : CP₁ ≤ CP := hCP ▸ le_max_left _ _
  have h2C : CP₂ ≤ CP := hCP ▸ le_max_right _ _
  refine ⟨CP, hCP₁.trans h1C, fun κ h σ hh hκ f hf => ?_⟩
  have hκh : 0 < κ * h := mul_pos (by linarith) hh
  have hD : ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, Complex.cosh u ≠ 0 := fun u hu =>
    cosh_ne_zero_of_D hϱ1.le hκh.le hu
  have hdom := hf.dom hD
  have hbd : ∀ k, ∀ s ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h,
      ‖f k s‖ ≤ supQ (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) (f k) * mWeight s := fun k s hs => by
    rw [mul_comm]
    exact hf.norm_le hD k hs
  have hhol : ∀ k, DifferentiableOn ℂ (GX h f k) (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) ∧
      ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, HasDerivAt (GX h f k) (BX h f k u) u := by
    intro k
    by_cases hk : k = 0
    · subst hk
      have h1 := lemma_A_4_item2_weight_zero hϱ1 hϱ hκh.le (supQ_nonneg _ _) (hf.holo 0) (hbd 0)
      have e : GX h f 0 = Gray 1 0 (f 0) := Gray_zero_mode h (f 0)
      have e2 : ∀ u, BX h f 0 u = f 0 u := fun u => by simp [BX]
      rw [e]
      simp only [e2]
      exact h1
    · exact lemma_A_4_item2_weight hϱ1 hϱ hh hκ hk (supQ_nonneg _ _) (hf.holo k) (hbd k)
  obtain ⟨b1, b2, b3⟩ := hA2 κ h hh hκ f _ hdom.nonneg hdom.holo hdom.bound
  have hD1 : Dom (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) mWeight σ (fun k u => I * k / h * GX h f k u)
      fun k => CP * supQ (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) (f k) :=
    ⟨fun k => mul_nonneg (hCP₁.trans h1C) (supQ_nonneg _ _),
      (hf.summable.mul_left CP).congr fun k => by ring,
      fun k => (hhol k).1.const_mul _, fun k u hu => (b3 k u hu).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2C (supQ_nonneg _ _))
          (mWeight_nonneg_all u))⟩
  have hD2 : Dom (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) mWeight σ (BX h f)
      fun k => (1 + CP) * supQ (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) (f k) :=
    ⟨fun k => mul_nonneg (by linarith) (supQ_nonneg _ _),
      (hf.summable.mul_left (1 + CP)).congr fun k => by ring, b1, fun k u hu => (b2 k u hu).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (supQ_nonneg _ _))
          (mWeight_nonneg_all u))⟩
  have hn : ∀ c : ℝ, nrmS σ (fun k => c * supQ (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) (f k))
      = c * normX (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) σ f := fun c => by
    unfold nrmS normX
    rw [← tsum_mul_left]
    exact tsum_congr fun k => by ring
  obtain ⟨i1, i2⟩ := inX_of_dom hD1 hD
  obtain ⟨i3, i4⟩ := inX_of_dom hD2 hD
  rw [hn] at i2 i4
  refine ⟨⟨fun k hk u hu => ?_, ⟨i1, i2⟩, i3, i4⟩, ⟨hhol, fun u hu θ hθ => ?_⟩,
    fun hf' k u hu => ?_⟩
  · have h1 := hA1 κ h hh hκ u hu k hk (f k) _ (supQ_nonneg _ _) fun t ht =>
      hbd k _ (lemma_A_2 hϱ hu k ht)
    have e : GX h f k u = rayDir k * ∫ t in Ioi (0 : ℝ),
        Complex.exp (-(I * k * rayDir k * t / h)) * f k (u - rayDir k * t) := by
      unfold GX Gray rayInt
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      simp only
      congr 2
      ring
    rw [e]
    refine h1.trans ?_
    have h2 := mWeight_nonneg_all u
    have h3 := supQ_nonneg (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) (f k)
    gcongr
  · -- the functions
    obtain ⟨Kc, hKc, hG⟩ := hGb κ h hh hκ
    obtain ⟨Mb, hMb⟩ : ∃ x : ℝ, x = M₁ * max 1 ((Real.sqrt 2 / (κ * h)) ^ 3) := ⟨_, rfl⟩
    have hMb0 : 0 ≤ Mb := by rw [hMb]; positivity
    have hs0 := fun k => supQ_nonneg (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) (f k)
    have h1 := fourier_mode_assembly (T1 := GX h f) (W := BX h f) (R := f) (σ := σ) (h := h)
      (b := fun k => (Kc + Mb * (1 + CP)) * supQ (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) (f k)) isOpen_D
      ((hf.summable.mul_left (Kc + Mb * (1 + CP))).congr fun k => by
        unfold wtS
        rw [mul_comm σ]
        ring) (fun k u hu => (hhol k).2 u hu) (fun k u _ => by unfold BX; ring)
      (fun k u hu => (hG k (f k) _ (hs0 k) (hbd k) u hu).trans
        (mul_le_mul_of_nonneg_right (by
          have : 0 ≤ Mb * (1 + CP) := mul_nonneg hMb0 (by linarith)
          linarith) (hs0 k)))
      (fun k u hu => (hD2.bound k u hu).trans (by
        have h2 : mWeight u ≤ Mb := hMb ▸ hmbd κ h hκh u hu
        calc mWeight u * ((1 + CP) * supQ (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) (f k))
            ≤ Mb * ((1 + CP) * supQ (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) (f k)) :=
              mul_le_mul_of_nonneg_right h2 (mul_nonneg (by linarith) (hs0 k))
          _ ≤ Kc * supQ (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) (f k)
              + Mb * ((1 + CP) * supQ (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) (f k)) :=
              le_add_of_nonneg_left (mul_nonneg hKc (hs0 k))
          _ = (Kc + Mb * (1 + CP)) * supQ (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) (f k) := by ring)) hu hθ
    exact ⟨_, h1.1, h1.2.1, h1.2.2⟩
  · have hbd' : ∀ s ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖deriv (f k) s‖
        ≤ supQ (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) (deriv (f k)) * mWeight s := fun s hs => by
      rw [mul_comm]
      exact hf'.norm_le hD k hs
    by_cases hk : k = 0
    · subst hk
      have h1 := lemma_A_4_item3_weight_zero hϱ1 hϱ hκh.le (supQ_nonneg _ _) (supQ_nonneg _ _)
        (hf.holo 0) (hbd 0) hbd' u hu
      have e : GX h f 0 = Gray 1 0 (f 0) := Gray_zero_mode h (f 0)
      have e' : GX h (fun k => deriv (f k)) 0 = Gray 1 0 (deriv (f 0)) :=
        Gray_zero_mode h (deriv (f 0))
      rw [e, e']
      exact h1
    · exact lemma_A_4_item3_weight hϱ1 hϱ hh hκ hk (supQ_nonneg _ _) (supQ_nonneg _ _) (hf.holo k)
        (hbd k) hbd' u hu

/-! ## Lemma A.5 -/

/-- **`‖g‖_* = Σ_{k ≠ 0} e^{|k|σ} |g_k|/|k|`** (the term `k = 0` is zero, since `x/0 = 0`). -/
def gStar (g : Separatrix.Borel.TrigPoly) (σ : ℝ) : ℝ :=
  ∑' k : ℤ, wtS σ k * (|g.coeff k| / |(k : ℝ)|)

theorem gStar_summable (g : Separatrix.Borel.TrigPoly) (σ : ℝ) :
    Summable fun k : ℤ => wtS σ k * (|g.coeff k| / |(k : ℝ)|) := by
  apply summable_of_ne_finset_zero (s := Finset.Icc (-(g.deg : ℤ)) g.deg)
  intro k hk
  rw [coeff_support g k hk]
  simp

theorem gStar_nonneg (g : Separatrix.Borel.TrigPoly) (σ : ℝ) : 0 ≤ gStar g σ :=
  tsum_nonneg fun k => mul_nonneg (wtS_pos σ k).le (by positivity)

/-- **`‖w₀‖ ≤ C_P ‖g‖_* |z| h`**, `w₀ = G[∂_u A]`: the majorant `C_P h r |g_k|/|k|` for
`|z| ≤ r`. -/
theorem w0Mode_dom {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ CP : ℝ, 0 ≤ CP ∧ ∀ g : Separatrix.Borel.TrigPoly, g.MeanZero → ∀ κ h σ : ℝ, 0 < h → 1 ≤ κ →
      ∀ (z : ℂ) (r : ℝ), ‖z‖ ≤ r → Dom (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) mWeight σ (w0Mode g h z)
        fun k => CP * h * r * (|g.coeff k| / |(k : ℝ)|) := by
  obtain ⟨CP, hCP, hw0⟩ := lemma_A_5_w0_mode hϱ1 hϱ
  refine ⟨CP, hCP, fun g hg κ h σ hh hκ z r hzr => ?_⟩
  obtain ⟨CP₂, -, hw0d⟩ := w0_dom hϱ1 hϱ g hg
  have hr : 0 ≤ r := (norm_nonneg z).trans hzr
  refine ⟨fun k => by positivity, ?_, (hw0d κ h σ hh hκ z).holo, fun k u hu => ?_⟩
  · refine ((gStar_summable g σ).mul_left (CP * h * r)).congr fun k => ?_
    ring
  · have hm := mWeight_nonneg_all u
    by_cases hk : k = 0
    · have h1 : ‖w0Mode g h z k u‖ ≤ mWeight u * (CP₂ * h * (‖z‖ * |g.coeff k|)) :=
        (hw0d κ h σ hh hκ z).bound k u hu
      have h2 : g.coeff k = 0 := by rw [hk]; exact hg
      refine h1.trans (le_of_eq ?_)
      rw [h2]
      simp
    · have h1 := hw0 κ h hh hκ z (g.coeff k) k hk u hu
      rw [Complex.norm_real, Real.norm_eq_abs] at h1
      refine h1.trans ?_
      calc CP * (h / |(k : ℝ)|) * mWeight u * (‖z‖ * |g.coeff k|)
          ≤ CP * (h / |(k : ℝ)|) * mWeight u * (r * |g.coeff k|) := by gcongr
        _ = mWeight u * (CP * h * r * (|g.coeff k| / |(k : ℝ)|)) := by ring

/-- **Lemma A.5.** There are `C_P`, `C₃`, depending only on `ϱ₁, ϱ₂`, such that for a profile `g`
with zero mean, `R = R₀ + 1`, `β = (1 + C_P) C₃`, `κ ≥ max(1, 8 β C_P R ‖g‖_*)`, `h > 0`,
`κh ≤ 1` and `|z| < R` the equation (A.15), `w = w₀ - B[N(w)]`, `w₀ = G[∂_u A]`,
`A = ½ z g(θ) ψ₀²`, `N(w) = w²/(2ψ₀²)`, has a solution `w ∈ X` with `‖w‖ ≤ 2 C_P ‖g‖_* |z| h`, and
`w(u, θ; z)` is analytic in `(u, θ, z)`. The solution `WSol` is the limit of the iterations from
`w = 0`. -/
theorem lemma_A_5_paper {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ CP C₃ : ℝ, 0 ≤ CP ∧ 0 < C₃ ∧ ∀ g : Separatrix.Borel.TrigPoly, g.MeanZero →
      ∀ κ h σ R₀ : ℝ, 0 < h → 1 ≤ κ → κ * h ≤ 1 → 0 < σ → 0 ≤ R₀ →
        8 * ((1 + CP) * C₃) * CP * (R₀ + 1) * gStar g σ ≤ κ →
        (∀ z : ℂ, ‖z‖ < R₀ + 1 → InX (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) σ (WSol g h z) ∧
          normX (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) σ (WSol g h z) ≤ 2 * CP * gStar g σ * ‖z‖ * h ∧
          (∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h,
            WSol g h z k u = w0Mode g h z k u - BX h (NX (WSol g h z)) k u) ∧
          ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ∀ θ : ℂ, |θ.im| ≤ σ →
            funX (NX (WSol g h z)) u θ = funX (WSol g h z) u θ ^ 2 / (2 * psi0 u ^ 2)) ∧
        AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ℂ => funX (WSol g h p.2.2) p.1 p.2.1)
          ((Dloc ϱ₁ ∪ Dout ϱ₂ κ h) ×ˢ strip σ ×ˢ ball (0 : ℂ) (R₀ + 1)) := by
  obtain ⟨CP₁, C₃, hCP₁, hC₃, hA5⟩ := lemma_A_5_explicit hϱ1 hϱ
  obtain ⟨CP₂, hCP₂, hw0⟩ := w0Mode_dom hϱ1 hϱ
  obtain ⟨M₁, hM₁, hmbd⟩ := mWeight_bounded_D hϱ1 hϱ
  obtain ⟨CP, hCP⟩ : ∃ x, x = max CP₁ CP₂ := ⟨_, rfl⟩
  have h1C : CP₁ ≤ CP := hCP ▸ le_max_left _ _
  have h2C : CP₂ ≤ CP := hCP ▸ le_max_right _ _
  have hCP0 : 0 ≤ CP := hCP₁.trans h1C
  refine ⟨CP, C₃, hCP0, hC₃, fun g hg κ h σ R₀ hh hκ hκh1 hσ hR₀ hsmall => ?_⟩
  have hκh : 0 < κ * h := mul_pos (by linarith) hh
  have hκ0 : 0 < κ := by linarith
  have hD : ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, Complex.cosh u ≠ 0 := fun u hu =>
    cosh_ne_zero_of_D hϱ1.le hκh.le hu
  have hG := gStar_nonneg g σ
  obtain ⟨R, hR⟩ : ∃ R, R = R₀ + 1 := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hR]; linarith
  rw [← hR] at hsmall ⊢
  -- the majorants of `w₀`
  have hns : ∀ r : ℝ, nrmS σ (fun k => CP * h * r * (|g.coeff k| / |(k : ℝ)|))
      = CP * h * r * gStar g σ := fun r => by
    unfold nrmS gStar
    rw [← tsum_mul_left]
    exact tsum_congr fun k => by ring
  have hdom : ∀ (z : ℂ) (r : ℝ), ‖z‖ ≤ r → Dom (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) mWeight σ (w0Mode g h z)
      fun k => CP * h * r * (|g.coeff k| / |(k : ℝ)|) := by
    intro z r hzr
    have hr : 0 ≤ r := (norm_nonneg z).trans hzr
    refine (hw0 g hg κ h σ hh hκ z r hzr).mono mWeight_nonneg_all (fun k => ?_) ?_
    · gcongr
    · refine ((gStar_summable g σ).mul_left (CP * h * r)).congr fun k => ?_
      ring
  have hsm : ∀ r : ℝ, 0 ≤ r → r ≤ R → (1 + CP₁) * (C₃ / (2 * (κ * h)))
      * (2 * (CP * h * r * gStar g σ)) ≤ 1 / 8 := by
    intro r hr hrR
    have e : (1 + CP₁) * (C₃ / (2 * (κ * h))) * (2 * (CP * h * r * gStar g σ))
        = (1 + CP₁) * C₃ * CP * r * gStar g σ / κ := by
      field_simp
    rw [e, div_le_iff₀ hκ0]
    have h1 : (1 + CP₁) * C₃ * CP * r * gStar g σ ≤ (1 + CP) * C₃ * CP * R * gStar g σ := by
      gcongr
    linarith
  have hsol := fun (z : ℂ) (r : ℝ) (hzr : ‖z‖ ≤ r) (hrR : r ≤ R) =>
    (hA5 κ h σ (2 * (CP * h * r * gStar g σ)) hh hκ hκh1 hσ.le
      (by have := (norm_nonneg z).trans hzr; positivity)
      (hsm r ((norm_nonneg z).trans hzr) hrR)).1 (w0Mode g h z) _ (hdom z r hzr)
      (by rw [hns]; linarith)
  have hX : ∀ z : ℂ, ‖z‖ < R → InX (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) σ (WSol g h z) ∧
      normX (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) σ (WSol g h z) ≤ 2 * CP * gStar g σ * ‖z‖ * h := by
    intro z hz
    obtain ⟨h1, h2, -⟩ := hsol z ‖z‖ le_rfl hz.le
    obtain ⟨h4, h5⟩ := inX_of_dom h1 hD
    refine ⟨h4, (h5.trans h2).trans (le_of_eq ?_)⟩
    rw [hns]
    ring
  refine ⟨fun z hz => ?_, ?_⟩
  · obtain ⟨-, -, h3⟩ := hsol z ‖z‖ le_rfl hz.le
    obtain ⟨h4, h5⟩ := hX z hz
    refine ⟨h4, h5, h3, fun u hu θ hθ => ?_⟩
    unfold funX NX
    rw [fourier_square (h4.norm_fun_le hD hu hθ).1, div_eq_mul_inv, ← tsum_mul_right]
    exact tsum_congr fun k => by ring
  · -- the joint analyticity
    obtain ⟨S, hS⟩ : ∃ S : ℤ → ℝ, S = eM (1 + CP₁) (C₃ / (2 * (κ * h)))
        (fun k => CP * h * R * (|g.coeff k| / |(k : ℝ)|)) 0 := ⟨_, rfl⟩
    have hW : ∀ z ∈ ball (0 : ℂ) R, Dom (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) mWeight σ (WSol g h z) S :=
      fun z hz => hS ▸ (hsol z R (mem_ball_zero_iff.mp hz).le le_rfl).1
    have hWz : ∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h,
        DifferentiableOn ℂ (fun z => WSol g h z k u) (ball (0 : ℂ) R) := by
      refine (hA5 κ h σ (2 * (CP * h * R * gStar g σ)) hh hκ hκh1 hσ.le (by positivity)
        (hsm R hR0.le le_rfl)).2 (ball (0 : ℂ) R) isOpen_ball (fun z => w0Mode g h z) _
        (fun z hz => hdom z R (mem_ball_zero_iff.mp hz).le) (fun k u _ => ?_)
        (by rw [hns]; linarith)
      have e : (fun z => w0Mode g h z k u) = fun z => z * w0Mode g h 1 k u :=
        funext fun z => w0Mode_eq g h z k u
      rw [e]
      exact differentiableOn_id.mul_const _
    obtain ⟨Mb, hMb⟩ : ∃ x : ℝ, x = M₁ * max 1 ((Real.sqrt 2 / (κ * h)) ^ 3) := ⟨_, rfl⟩
    have hMb0 : 0 ≤ Mb := by rw [hMb]; positivity
    have hS0 := (hW 0 (mem_ball_self hR0)).nonneg
    have hSs := (hW 0 (mem_ball_self hR0)).summ
    have hterm : ∀ (k : ℤ), ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ∀ θ ∈ strip σ, ∀ z ∈ ball (0 : ℂ) R,
        ‖WSol g h z k u * cexp (k * θ * I)‖ ≤ Mb * (wtS σ k * S k) := by
      intro k u hu θ hθ z hz
      have h1 : ‖cexp (k * θ * I)‖ ≤ wtS σ k := by
        refine (norm_cexp_mode_le hθ).trans (le_of_eq ?_)
        unfold wtS
        rw [mul_comm]
      have h2 : mWeight u ≤ Mb := hMb ▸ hmbd κ h hκh u hu
      rw [norm_mul]
      calc ‖WSol g h z k u‖ * ‖cexp (k * θ * I)‖ ≤ (mWeight u * S k) * wtS σ k :=
            mul_le_mul ((hW z hz).bound k u hu) h1 (norm_nonneg _)
              (mul_nonneg (mWeight_nonneg_all u) (hS0 k))
        _ ≤ (Mb * S k) * wtS σ k := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h2 (hS0 k)) (wtS_pos σ k).le
        _ = Mb * (wtS σ k * S k) := by ring
    have hsum := hSs.mul_left Mb
    have hstrip : IsOpen (strip σ) := isOpen_strip σ
    refine osgood3_of_bounded (isOpen_D.prod (hstrip.prod isOpen_ball))
      (M := ∑' k, Mb * (wtS σ k * S k)) (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_)
      (fun p hp => ?_)
    · have h1 := hsum.of_nonneg_of_le (fun k => norm_nonneg _)
        fun k => hterm k p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2
      exact (norm_tsum_le_tsum_norm h1).trans (h1.tsum_le_tsum
        (fun k => hterm k p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2) hsum)
    · exact (differentiableOn_tsum_of_summable_norm hsum
        (fun k => ((hW p.2.2 hp.2.2).holo k).mul_const _) isOpen_D
        (fun k u hu => hterm k u hu p.2.1 hp.2.1 p.2.2 hp.2.2)).differentiableAt
          (isOpen_D.mem_nhds hp.1)
    · exact (differentiableOn_tsum_of_summable_norm hsum
        (fun k => Differentiable.differentiableOn (by fun_prop)) hstrip
        (fun k θ hθ => hterm k p.1 hp.1 θ hθ p.2.2 hp.2.2)).differentiableAt
          (hstrip.mem_nhds hp.2.1)
    · exact (differentiableOn_tsum_of_summable_norm hsum
        (fun k => (hWz k p.1 hp.1).mul_const _) isOpen_ball
        (fun k z hz => hterm k p.1 hp.1 p.2.1 hp.2.1 z hz)).differentiableAt
          (isOpen_ball.mem_nhds hp.2.2)

end Separatrix.Dynamics
