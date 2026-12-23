module

public import Separatrix.Dynamics.RayUniform
public import Separatrix.Dynamics.NormsMul

/-!
# Lemma A.5 with majorants for two angles

The problem with the weak term. The fixed point of `w = w₀ - B[N(w)]` of Lemma A.5 for
families of modes `w : ℤ² → ℂ → ℂ` of functions of two angles. This is the text of
`Dynamics/AppendixANorm.lean` and `Dynamics/AppendixAFixMaj.lean` with the index set `ℤ²` in place
of `ℤ` and the weight `e^{σ(|k₁| + |k₂|)}`; the names are the same, in the namespace `Two`.

* `wtS`, `weighted_conv_le`, `N_coeff_bound`, `lemma_A_5_N_bound`: the weighted norms and the bound
  of the nonlinearity `N(w)_k = Σ_l w_l w_{k-l}/(2ψ₀²)`.
* `Dom`, `nrmS`, `convS`, `bil`, `TT`, `itT`, `eM`: dominated families, iterations, majorants.
* `fixed_point_majorant_eM`, `itT_lim`, `fixLim_differentiableOn`: the fixed point with an explicit
  majorant and its holomorphic dependence on a parameter.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics.Two

open Set Complex Filter Topology

/-- The weight `e^{σ|k|}`, `|k| = |k₁| + |k₂|`. -/
def wtS (σ : ℝ) (k : ℤ × ℤ) : ℝ := Real.exp (σ * kabs k)

theorem wtS_pos (σ : ℝ) (k : ℤ × ℤ) : 0 < wtS σ k := Real.exp_pos _

theorem one_le_wtS {σ : ℝ} (hσ : 0 ≤ σ) (k : ℤ × ℤ) : 1 ≤ wtS σ k :=
  Real.one_le_exp (mul_nonneg hσ (kabs_nonneg _))

/-- `e^{σ|k|} ≤ e^{σ|l|} e^{σ|k - l|}`. -/
theorem wtS_le_mul {σ : ℝ} (hσ : 0 ≤ σ) (k l : ℤ × ℤ) : wtS σ k ≤ wtS σ l * wtS σ (k - l) := by
  unfold wtS
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := kabs_le_add k l
  nlinarith [mul_le_mul_of_nonneg_left h hσ]

/-- **The weighted `ℓ¹` norm on `ℤ²` is submultiplicative**: for nonnegative `a, b` with
`Σ e^{σ|l|} a_l < ∞` and `Σ e^{σ|m|} b_m < ∞` (`σ ≥ 0`), the convolution `c_k = Σ_l a_l b_{k-l}`
is defined for every `k` and `Σ_k e^{σ|k|} c_k ≤ (Σ_l e^{σ|l|} a_l)(Σ_m e^{σ|m|} b_m)`. -/
theorem weighted_conv_le {σ : ℝ} (hσ : 0 ≤ σ) {a b : ℤ × ℤ → ℝ} (ha0 : ∀ l, 0 ≤ a l)
    (hb0 : ∀ m, 0 ≤ b m) (ha : Summable fun l => wtS σ l * a l)
    (hb : Summable fun m => wtS σ m * b m) :
    (∀ k, Summable fun l => a l * b (k - l)) ∧
      Summable (fun k => wtS σ k * ∑' l, a l * b (k - l)) ∧
      ∑' k, wtS σ k * ∑' l, a l * b (k - l)
        ≤ (∑' l, wtS σ l * a l) * ∑' m, wtS σ m * b m := by
  have hA0 : 0 ≤ fun l => wtS σ l * a l := fun l => mul_nonneg (wtS_pos σ l).le (ha0 l)
  have hB0 : 0 ≤ fun m => wtS σ m * b m := fun m => mul_nonneg (wtS_pos σ m).le (hb0 m)
  have hP : Summable fun p : (ℤ × ℤ) × (ℤ × ℤ) => wtS σ p.1 * a p.1 * (wtS σ p.2 * b p.2) :=
    ha.mul_of_nonneg hb hA0 hB0
  have hprod : (∑' l, wtS σ l * a l) * (∑' m, wtS σ m * b m)
      = ∑' p : (ℤ × ℤ) × (ℤ × ℤ), wtS σ p.1 * a p.1 * (wtS σ p.2 * b p.2) := ha.tsum_mul_tsum hb hP
  obtain ⟨G, hG⟩ : ∃ G : (ℤ × ℤ) × (ℤ × ℤ) → ℝ,
      G = fun p => wtS σ p.2 * a p.2 * (wtS σ (p.1 - p.2) * b (p.1 - p.2)) := ⟨_, rfl⟩
  have hGe : G = (fun p : (ℤ × ℤ) × (ℤ × ℤ) => wtS σ p.1 * a p.1 * (wtS σ p.2 * b p.2))
      ∘ convEquiv := by
    rw [hG]
    rfl
  have hGs : Summable G := by
    rw [hGe]
    exact (convEquiv.summable_iff).mpr hP
  have hGt : ∑' p, G p = ∑' p : (ℤ × ℤ) × (ℤ × ℤ), wtS σ p.1 * a p.1 * (wtS σ p.2 * b p.2) := by
    rw [hGe]
    exact convEquiv.tsum_eq (fun p : (ℤ × ℤ) × (ℤ × ℤ) => wtS σ p.1 * a p.1 * (wtS σ p.2 * b p.2))
  have hslice : ∀ k, Summable fun l => G (k, l) := fun k => hGs.prod_factor k
  have hGk : Summable fun k => ∑' l, G (k, l) := hGs.prod
  have hsplit : ∑' p, G p = ∑' k, ∑' l, G (k, l) := hGs.tsum_prod
  -- pointwise comparison
  have hpt : ∀ k l, wtS σ k * (a l * b (k - l)) ≤ G (k, l) := by
    intro k l
    rw [hG]
    have h1 := wtS_le_mul hσ k l
    have h2 : 0 ≤ a l * b (k - l) := mul_nonneg (ha0 l) (hb0 (k - l))
    calc wtS σ k * (a l * b (k - l)) ≤ (wtS σ l * wtS σ (k - l)) * (a l * b (k - l)) :=
          mul_le_mul_of_nonneg_right h1 h2
      _ = wtS σ l * a l * (wtS σ (k - l) * b (k - l)) := by ring
  have hconv : ∀ k, Summable fun l => a l * b (k - l) := by
    intro k
    refine Summable.of_nonneg_of_le (fun l => mul_nonneg (ha0 l) (hb0 (k - l))) (fun l => ?_)
      (hslice k)
    have h1 := hpt k l
    have h2 := one_le_wtS hσ k
    have h3 : 0 ≤ a l * b (k - l) := mul_nonneg (ha0 l) (hb0 (k - l))
    nlinarith
  have hrow : ∀ k, wtS σ k * ∑' l, a l * b (k - l) ≤ ∑' l, G (k, l) := by
    intro k
    rw [← tsum_mul_left]
    exact ((hconv k).mul_left _).tsum_le_tsum (fun l => hpt k l) (hslice k)
  have hrow0 : ∀ k, 0 ≤ wtS σ k * ∑' l, a l * b (k - l) := fun k =>
    mul_nonneg (wtS_pos σ k).le (tsum_nonneg fun l => mul_nonneg (ha0 l) (hb0 (k - l)))
  have hsum : Summable fun k => wtS σ k * ∑' l, a l * b (k - l) :=
    Summable.of_nonneg_of_le hrow0 hrow hGk
  refine ⟨hconv, hsum, ?_⟩
  calc ∑' k, wtS σ k * ∑' l, a l * b (k - l) ≤ ∑' k, ∑' l, G (k, l) :=
        hsum.tsum_le_tsum hrow hGk
    _ = ∑' p, G p := hsplit.symm
    _ = _ := by rw [hGt, hprod]

/-- **The coefficients of `N(w, w') = w w'/(2ψ₀²)`**: if `|w_l(u)| ≤ m(u) s_l` and
`|w'_l(u)| ≤ m(u) s'_l`, then
`|Σ_l w_l(u) w'_{k-l}(u)/(2ψ₀(u)²)| ≤ m(u) ((1 + |tanh u|)/2) Σ_l s_l s'_{k-l}`. -/
theorem N_coeff_bound {u : ℂ} {w w' : ℤ × ℤ → ℂ} {s s' : ℤ × ℤ → ℝ} {k : ℤ × ℤ}
    (hw : ∀ l, ‖w l‖ ≤ mWeight u * s l) (hw' : ∀ l, ‖w' l‖ ≤ mWeight u * s' l)
    (hs0 : ∀ l, 0 ≤ s l) (hs0' : ∀ l, 0 ≤ s' l) (hsum : Summable fun l => s l * s' (k - l)) :
    ‖(∑' l, w l * w' (k - l)) / (2 * psi0 u ^ 2)‖
      ≤ mWeight u * ((1 + ‖Complex.tanh u‖) / 2) * ∑' l, s l * s' (k - l) := by
  have hm0 : 0 ≤ mWeight u := by unfold mWeight; positivity
  have hS0 : 0 ≤ ∑' l, s l * s' (k - l) := tsum_nonneg fun l => mul_nonneg (hs0 l) (hs0' (k - l))
  have hT := norm_nonneg (Complex.tanh u)
  have hbound : ∀ l, ‖w l * w' (k - l)‖ ≤ mWeight u ^ 2 * (s l * s' (k - l)) := by
    intro l
    rw [norm_mul]
    calc ‖w l‖ * ‖w' (k - l)‖ ≤ (mWeight u * s l) * (mWeight u * s' (k - l)) :=
          mul_le_mul (hw l) (hw' (k - l)) (norm_nonneg _) (mul_nonneg hm0 (hs0 l))
      _ = _ := by ring
  have hnorm : ‖∑' l, w l * w' (k - l)‖ ≤ mWeight u ^ 2 * ∑' l, s l * s' (k - l) := by
    rw [← tsum_mul_left]
    exact tsum_of_norm_bounded (hsum.mul_left _).hasSum hbound
  rw [norm_div, norm_mul, norm_pow, Complex.norm_ofNat]
  by_cases hψ : ‖psi0 u‖ = 0
  · rw [hψ, show (2 : ℝ) * 0 ^ 2 = 0 by norm_num, div_zero]
    positivity
  · have hψ2 : 0 < 2 * ‖psi0 u‖ ^ 2 := by positivity
    rw [div_le_iff₀ hψ2]
    have e : mWeight u * ((1 + ‖Complex.tanh u‖) / 2) * (∑' l, s l * s' (k - l))
        * (2 * ‖psi0 u‖ ^ 2) = mWeight u ^ 2 * ∑' l, s l * s' (k - l) := by
      unfold mWeight
      ring
    rw [e]
    exact hnorm

/-- **The bound of `N` in Lemma A.5** in the form of the coefficients: there is `C₃` such that
for `0 < κh ≤ 1`, if `|w_l(u)| ≤ m(u) s_l` and `|w'_l(u)| ≤ m(u) s'_l` on `D` with
`Σ e^{σ|l|} s_l, Σ e^{σ|l|} s'_l < ∞`, then the coefficients of `N(w, w')` are bounded by
`m(u) (C₃/(2κh)) t_k`, `t_k = Σ_l s_l s'_{k-l}`, and `Σ_k e^{σ|k|} t_k ≤ ‖w‖ ‖w'‖`. -/
theorem lemma_A_5_N_bound {ϱ₁ ϱ₂ : ℝ} (hϱ1 : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ κ h σ : ℝ, 0 < κ * h → κ * h ≤ 1 → 0 ≤ σ →
      ∀ (w w' : ℤ × ℤ → ℂ → ℂ) (s s' : ℤ × ℤ → ℝ), (∀ l, 0 ≤ s l) → (∀ l, 0 ≤ s' l) →
      Summable (fun l => wtS σ l * s l) → Summable (fun l => wtS σ l * s' l) →
      (∀ l, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖w l u‖ ≤ mWeight u * s l) →
      (∀ l, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h, ‖w' l u‖ ≤ mWeight u * s' l) →
      (∀ k, ∀ u ∈ Dloc ϱ₁ ∪ Dout ϱ₂ κ h,
        ‖(∑' l, w l u * w' (k - l) u) / (2 * psi0 u ^ 2)‖
          ≤ mWeight u * (C₃ / (2 * (κ * h))) * ∑' l, s l * s' (k - l)) ∧
      ∑' k, wtS σ k * ∑' l, s l * s' (k - l)
        ≤ (∑' l, wtS σ l * s l) * ∑' l, wtS σ l * s' l := by
  obtain ⟨C₃, hC₃, hm3⟩ := weight_m3 hϱ1 hϱ
  refine ⟨C₃, hC₃, ?_⟩
  intro κ h σ hκh hκh1 hσ w w' s s' hs0 hs0' hs hs' hw hw'
  obtain ⟨hconv, -, hle⟩ := weighted_conv_le hσ hs0 hs0' hs hs'
  refine ⟨fun k u hu => ?_, hle⟩
  have h1 := N_coeff_bound (k := k) (fun l => hw l u hu) (fun l => hw' l u hu) hs0 hs0'
    (hconv k)
  have h2 := hm3 κ h hκh hκh1 u hu
  have hm0 : 0 ≤ mWeight u := by unfold mWeight; positivity
  have hS0 : 0 ≤ ∑' l, s l * s' (k - l) := tsum_nonneg fun l => mul_nonneg (hs0 l) (hs0' (k - l))
  have h3 : (1 + ‖Complex.tanh u‖) / 2 ≤ C₃ / (2 * (κ * h)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    rw [le_div_iff₀ hκh] at h2
    nlinarith
  calc _ ≤ mWeight u * ((1 + ‖Complex.tanh u‖) / 2) * ∑' l, s l * s' (k - l) := h1
    _ ≤ mWeight u * (C₃ / (2 * (κ * h))) * ∑' l, s l * s' (k - l) := by gcongr

/-- A family of modes `w` is dominated by `s` on `D` with the weight `m`: `s ≥ 0`,
`Σ_k e^{σ|k|} s_k < ∞`, the modes are holomorphic on `D` and `|w_k| ≤ m s_k` there. -/
structure Dom (D : Set ℂ) (m : ℂ → ℝ) (σ : ℝ) (w : ℤ × ℤ → ℂ → ℂ) (s : ℤ × ℤ → ℝ) : Prop where
  nonneg : ∀ k, 0 ≤ s k
  summ : Summable fun k => wtS σ k * s k
  holo : ∀ k, DifferentiableOn ℂ (w k) D
  bound : ∀ k, ∀ u ∈ D, ‖w k u‖ ≤ m u * s k

/-- The weighted norm `Σ_k e^{σ|k|} s_k` of a majorant. -/
def nrmS (σ : ℝ) (s : ℤ × ℤ → ℝ) : ℝ := ∑' k, wtS σ k * s k

/-- The convolution `(s ⋆ s')_k = Σ_l s_l s'_{k-l}`. -/
def convS (s s' : ℤ × ℤ → ℝ) (k : ℤ × ℤ) : ℝ := ∑' l, s l * s' (k - l)

/-- `N(w, w')_k = q Σ_l w_l w'_{k-l}`. -/
def bil (q : ℂ → ℂ) (w w' : ℤ × ℤ → ℂ → ℂ) (k : ℤ × ℤ) (u : ℂ) : ℂ :=
  q u * ∑' l, w l u * w' (k - l) u

variable {D : Set ℂ} {m : ℂ → ℝ} {σ : ℝ}

theorem nrmS_nonneg {s : ℤ × ℤ → ℝ} (hs : ∀ k, 0 ≤ s k) : 0 ≤ nrmS σ s :=
  tsum_nonneg fun k => mul_nonneg (wtS_pos σ k).le (hs k)

theorem Dom.sub {w w' : ℤ × ℤ → ℂ → ℂ} {a b : ℤ × ℤ → ℝ} (h : Dom D m σ w a) (h' : Dom D m σ w' b) :
    Dom D m σ (fun k u => w k u - w' k u) (fun k => a k + b k) where
  nonneg k := add_nonneg (h.nonneg k) (h'.nonneg k)
  summ := by
    have := h.summ.add h'.summ
    refine this.congr fun k => ?_
    ring
  holo k := (h.holo k).sub (h'.holo k)
  bound k u hu := by
    calc ‖w k u - w' k u‖ ≤ ‖w k u‖ + ‖w' k u‖ := norm_sub_le _ _
      _ ≤ m u * a k + m u * b k := add_le_add (h.bound k u hu) (h'.bound k u hu)
      _ = m u * (a k + b k) := by ring

theorem Dom.add {w w' : ℤ × ℤ → ℂ → ℂ} {a b : ℤ × ℤ → ℝ} (h : Dom D m σ w a) (h' : Dom D m σ w' b) :
    Dom D m σ (fun k u => w k u + w' k u) (fun k => a k + b k) where
  nonneg k := add_nonneg (h.nonneg k) (h'.nonneg k)
  summ := by
    have := h.summ.add h'.summ
    refine this.congr fun k => ?_
    ring
  holo k := (h.holo k).add (h'.holo k)
  bound k u hu := by
    calc ‖w k u + w' k u‖ ≤ ‖w k u‖ + ‖w' k u‖ := norm_add_le _ _
      _ ≤ m u * a k + m u * b k := add_le_add (h.bound k u hu) (h'.bound k u hu)
      _ = m u * (a k + b k) := by ring

theorem Dom.neg {w : ℤ × ℤ → ℂ → ℂ} {a : ℤ × ℤ → ℝ} (h : Dom D m σ w a) :
    Dom D m σ (fun k u => -w k u) a where
  nonneg := h.nonneg
  summ := h.summ
  holo k := (h.holo k).neg
  bound k u hu := by rw [norm_neg]; exact h.bound k u hu

/-- A larger summable majorant. -/
theorem Dom.mono {w : ℤ × ℤ → ℂ → ℂ} {a b : ℤ × ℤ → ℝ} (h : Dom D m σ w a) (hm : ∀ u, 0 ≤ m u)
    (hab : ∀ k, a k ≤ b k) (hb : Summable fun k => wtS σ k * b k) : Dom D m σ w b where
  nonneg k := (h.nonneg k).trans (hab k)
  summ := hb
  holo := h.holo
  bound k u hu := (h.bound k u hu).trans (mul_le_mul_of_nonneg_left (hab k) (hm u))

/-- Equality on `D` preserves the domination. -/
theorem Dom.congr {w w' : ℤ × ℤ → ℂ → ℂ} {a : ℤ × ℤ → ℝ} (h : Dom D m σ w a)
    (he : ∀ k, ∀ u ∈ D, w' k u = w k u) : Dom D m σ w' a where
  nonneg := h.nonneg
  summ := h.summ
  holo k := (h.holo k).congr fun u hu => he k u hu
  bound k u hu := by rw [he k u hu]; exact h.bound k u hu

/-- **`N(w, w')` is dominated by `c (s ⋆ s')`** if `q` is holomorphic on the open set `D`,
`|q| m ≤ c` and `m ≤ M_b` on `D`. -/
theorem Dom.of_bil {q : ℂ → ℂ} {c Mb : ℝ} (hσ : 0 ≤ σ) (hD : IsOpen D) (hm : ∀ u, 0 ≤ m u)
    (hmb : ∀ u ∈ D, m u ≤ Mb) (hc : 0 ≤ c) (hq : DifferentiableOn ℂ q D)
    (hqm : ∀ u ∈ D, ‖q u‖ * m u ≤ c) {w w' : ℤ × ℤ → ℂ → ℂ} {s s' : ℤ × ℤ → ℝ}
    (h : Dom D m σ w s) (h' : Dom D m σ w' s') :
    Dom D m σ (bil q w w') (fun k => c * convS s s' k) := by
  obtain ⟨hconv, hsum, -⟩ := weighted_conv_le hσ h.nonneg h'.nonneg h.summ h'.summ
  have hconv0 : ∀ k, 0 ≤ convS s s' k := fun k =>
    tsum_nonneg fun l => mul_nonneg (h.nonneg l) (h'.nonneg (k - l))
  have hMb0 : ∀ u ∈ D, 0 ≤ Mb := fun u hu => (hm u).trans (hmb u hu)
  refine ⟨fun k => mul_nonneg hc (hconv0 k), ?_, fun k => ?_, fun k u hu => ?_⟩
  · refine (hsum.mul_left c).congr fun k => ?_
    unfold convS
    ring
  · -- holomorphy by the M-test on `D`
    by_cases hDe : D.Nonempty
    · obtain ⟨u₀, hu₀⟩ := hDe
      have hMb := hMb0 u₀ hu₀
      have hs : DifferentiableOn ℂ (fun u => ∑' l, w l u * w' (k - l) u) D := by
        refine differentiableOn_tsum_of_summable_norm
          (u := fun l => Mb ^ 2 * (s l * s' (k - l))) ((hconv k).mul_left _)
          (fun l => (h.holo l).mul (h'.holo (k - l))) hD ?_
        intro l u hu
        rw [norm_mul]
        calc ‖w l u‖ * ‖w' (k - l) u‖ ≤ (m u * s l) * (m u * s' (k - l)) :=
              mul_le_mul (h.bound l u hu) (h'.bound (k - l) u hu) (norm_nonneg _)
                (mul_nonneg (hm u) (h.nonneg l))
          _ = m u ^ 2 * (s l * s' (k - l)) := by ring
          _ ≤ Mb ^ 2 * (s l * s' (k - l)) := by
              have := hmb u hu
              have := hm u
              gcongr
              exact mul_nonneg (h.nonneg l) (h'.nonneg (k - l))
      exact hq.mul hs
    · rw [Set.not_nonempty_iff_eq_empty] at hDe
      rw [hDe]
      exact differentiableOn_empty
  · -- the bound
    have hb : ∀ l, ‖w l u * w' (k - l) u‖ ≤ m u ^ 2 * (s l * s' (k - l)) := by
      intro l
      rw [norm_mul]
      calc ‖w l u‖ * ‖w' (k - l) u‖ ≤ (m u * s l) * (m u * s' (k - l)) :=
            mul_le_mul (h.bound l u hu) (h'.bound (k - l) u hu) (norm_nonneg _)
              (mul_nonneg (hm u) (h.nonneg l))
        _ = m u ^ 2 * (s l * s' (k - l)) := by ring
    have hn : ‖∑' l, w l u * w' (k - l) u‖ ≤ m u ^ 2 * convS s s' k := by
      unfold convS
      rw [← tsum_mul_left]
      exact tsum_of_norm_bounded ((hconv k).mul_left _).hasSum hb
    unfold bil
    rw [norm_mul]
    have h1 := hqm u hu
    have h2 := hconv0 k
    have h3 := hm u
    calc ‖q u‖ * ‖∑' l, w l u * w' (k - l) u‖ ≤ ‖q u‖ * (m u ^ 2 * convS s s' k) :=
          mul_le_mul_of_nonneg_left hn (norm_nonneg _)
      _ = (‖q u‖ * m u) * (m u * convS s s' k) := by ring
      _ ≤ c * (m u * convS s s' k) :=
          mul_le_mul_of_nonneg_right h1 (mul_nonneg h3 h2)
      _ = m u * (c * convS s s' k) := by ring


/-- Summability of the convolution series of two dominated families. -/
theorem summable_conv_modes {w w' : ℤ × ℤ → ℂ → ℂ} {s s' : ℤ × ℤ → ℝ} (hσ : 0 ≤ σ)
    (hm : ∀ u, 0 ≤ m u) (h : Dom D m σ w s) (h' : Dom D m σ w' s') (k : ℤ × ℤ) {u : ℂ}
    (hu : u ∈ D) : Summable fun l => w l u * w' (k - l) u := by
  obtain ⟨hconv, -, -⟩ := weighted_conv_le hσ h.nonneg h'.nonneg h.summ h'.summ
  refine Summable.of_norm_bounded ((hconv k).mul_left (m u ^ 2)) fun l => ?_
  rw [norm_mul]
  calc ‖w l u‖ * ‖w' (k - l) u‖ ≤ (m u * s l) * (m u * s' (k - l)) :=
        mul_le_mul (h.bound l u hu) (h'.bound (k - l) u hu) (norm_nonneg _)
          (mul_nonneg (hm u) (h.nonneg l))
    _ = m u ^ 2 * (s l * s' (k - l)) := by ring

/-- `N(w, w) - N(w', w') = N(w - w', w) + N(w', w - w')` on `D`. -/
theorem bil_sub {q : ℂ → ℂ} {w w' : ℤ × ℤ → ℂ → ℂ} {s s' : ℤ × ℤ → ℝ} (hσ : 0 ≤ σ)
    (hm : ∀ u, 0 ≤ m u) (h : Dom D m σ w s) (h' : Dom D m σ w' s') (k : ℤ × ℤ) {u : ℂ}
    (hu : u ∈ D) :
    bil q w w k u - bil q w' w' k u
      = bil q (fun k u => w k u - w' k u) w k u + bil q w' (fun k u => w k u - w' k u) k u := by
  have hd := h.sub h'
  have hX := summable_conv_modes hσ hm h h k hu
  have hY := summable_conv_modes hσ hm h' h' k hu
  have hP := summable_conv_modes hσ hm hd h k hu
  have hQ := summable_conv_modes hσ hm h' hd k hu
  unfold bil
  rw [← mul_sub, ← mul_add, ← hX.tsum_sub hY, ← hP.tsum_add hQ]
  congr 1
  exact tsum_congr fun l => by ring

/-- `B` applied mode by mode to a dominated family. -/
theorem Dom.B {Bop : ℤ × ℤ → (ℂ → ℂ) → ℂ → ℂ} {CB : ℝ} (hCB : 0 ≤ CB)
    (hB1 : ∀ (k : ℤ × ℤ) (f : ℂ → ℂ) (S : ℝ), 0 ≤ S → DifferentiableOn ℂ f D →
      (∀ u ∈ D, ‖f u‖ ≤ m u * S) →
      DifferentiableOn ℂ (Bop k f) D ∧ ∀ u ∈ D, ‖Bop k f u‖ ≤ m u * (CB * S))
    {f : ℤ × ℤ → ℂ → ℂ} {s : ℤ × ℤ → ℝ} (h : Dom D m σ f s) :
    Dom D m σ (fun k => Bop k (f k)) (fun k => CB * s k) where
  nonneg k := mul_nonneg hCB (h.nonneg k)
  summ := by
    refine (h.summ.mul_left CB).congr fun k => ?_
    ring
  holo k := (hB1 k (f k) (s k) (h.nonneg k) (h.holo k) (h.bound k)).1
  bound k := (hB1 k (f k) (s k) (h.nonneg k) (h.holo k) (h.bound k)).2

/-- The map `T(w) = w₀ - B[N(w)]` of Lemma A.5. -/
def TT (Bop : ℤ × ℤ → (ℂ → ℂ) → ℂ → ℂ) (q : ℂ → ℂ) (w₀ w : ℤ × ℤ → ℂ → ℂ) (k : ℤ × ℤ) (u : ℂ) : ℂ :=
  w₀ k u - Bop k (bil q w w k) u

/-- `T(w)` is dominated by `s₀ + C_B c (s ⋆ s)`. -/
theorem Dom.of_TT {Bop : ℤ × ℤ → (ℂ → ℂ) → ℂ → ℂ} {CB c Mb : ℝ} {q : ℂ → ℂ} {w₀ w : ℤ × ℤ → ℂ → ℂ}
    {s₀ s : ℤ × ℤ → ℝ} (hσ : 0 ≤ σ) (hD : IsOpen D) (hm : ∀ u, 0 ≤ m u)
    (hmb : ∀ u ∈ D, m u ≤ Mb) (hc : 0 ≤ c) (hq : DifferentiableOn ℂ q D)
    (hqm : ∀ u ∈ D, ‖q u‖ * m u ≤ c) (hCB : 0 ≤ CB)
    (hB1 : ∀ (k : ℤ × ℤ) (f : ℂ → ℂ) (S : ℝ), 0 ≤ S → DifferentiableOn ℂ f D →
      (∀ u ∈ D, ‖f u‖ ≤ m u * S) →
      DifferentiableOn ℂ (Bop k f) D ∧ ∀ u ∈ D, ‖Bop k f u‖ ≤ m u * (CB * S))
    (h₀ : Dom D m σ w₀ s₀) (h : Dom D m σ w s) :
    Dom D m σ (TT Bop q w₀ w) (fun k => s₀ k + CB * (c * convS s s k)) :=
  h₀.sub (Dom.B hCB hB1 (Dom.of_bil hσ hD hm hmb hc hq hqm h h))

/-- `T(w) - T(w')` is dominated by `C_B c (d ⋆ s + s' ⋆ d)` if `w - w'` is dominated by `d`. -/
theorem Dom.of_TT_sub {Bop : ℤ × ℤ → (ℂ → ℂ) → ℂ → ℂ} {CB c Mb : ℝ} {q : ℂ → ℂ}
    {w₀ w w' : ℤ × ℤ → ℂ → ℂ} {s s' d : ℤ × ℤ → ℝ} (hσ : 0 ≤ σ) (hD : IsOpen D) (hm : ∀ u, 0 ≤ m u)
    (hmb : ∀ u ∈ D, m u ≤ Mb) (hc : 0 ≤ c) (hq : DifferentiableOn ℂ q D)
    (hqm : ∀ u ∈ D, ‖q u‖ * m u ≤ c) (hCB : 0 ≤ CB)
    (hB1 : ∀ (k : ℤ × ℤ) (f : ℂ → ℂ) (S : ℝ), 0 ≤ S → DifferentiableOn ℂ f D →
      (∀ u ∈ D, ‖f u‖ ≤ m u * S) →
      DifferentiableOn ℂ (Bop k f) D ∧ ∀ u ∈ D, ‖Bop k f u‖ ≤ m u * (CB * S))
    (hB2 : ∀ (k : ℤ × ℤ) (f g : ℂ → ℂ) (S S' : ℝ), 0 ≤ S → 0 ≤ S' → DifferentiableOn ℂ f D →
      DifferentiableOn ℂ g D → (∀ u ∈ D, ‖f u‖ ≤ m u * S) → (∀ u ∈ D, ‖g u‖ ≤ m u * S') →
      ∀ u ∈ D, Bop k f u - Bop k g u = Bop k (fun v => f v - g v) u)
    (hB3 : ∀ (k : ℤ × ℤ) (f g : ℂ → ℂ), (∀ v ∈ D, f v = g v) → ∀ u ∈ D, Bop k f u = Bop k g u)
    (h : Dom D m σ w s) (h' : Dom D m σ w' s')
    (hd : Dom D m σ (fun k u => w k u - w' k u) d) :
    Dom D m σ (fun k u => TT Bop q w₀ w k u - TT Bop q w₀ w' k u)
      (fun k => CB * (c * convS d s k + c * convS s' d k)) := by
  have hN := Dom.of_bil hσ hD hm hmb hc hq hqm h h
  have hN' := Dom.of_bil hσ hD hm hmb hc hq hqm h' h'
  have hsum := (Dom.of_bil hσ hD hm hmb hc hq hqm hd h).add
    (Dom.of_bil hσ hD hm hmb hc hq hqm h' hd)
  have hBsum := Dom.B hCB hB1 hsum
  refine hBsum.neg.congr fun k u hu => ?_
  unfold TT
  have e1 := hB2 k (bil q w w k) (bil q w' w' k) _ _ (hN.nonneg k) (hN'.nonneg k) (hN.holo k)
    (hN'.holo k) (hN.bound k) (hN'.bound k) u hu
  have e2 := hB3 k (fun v => bil q w w k v - bil q w' w' k v)
    (fun v => bil q (fun k u => w k u - w' k u) w k v + bil q w' (fun k u => w k u - w' k u) k v)
    (fun v hv => bil_sub hσ hm h h' k hv) u hu
  rw [sub_sub_sub_cancel_left, ← neg_sub, e1, e2]

theorem nrmS_add {a b : ℤ × ℤ → ℝ} (ha : Summable fun k => wtS σ k * a k)
    (hb : Summable fun k => wtS σ k * b k) :
    nrmS σ (fun k => a k + b k) = nrmS σ a + nrmS σ b := by
  unfold nrmS
  rw [← ha.tsum_add hb]
  exact tsum_congr fun k => by ring

theorem nrmS_smul (C : ℝ) (a : ℤ × ℤ → ℝ) : nrmS σ (fun k => C * a k) = C * nrmS σ a := by
  unfold nrmS
  rw [← tsum_mul_left]
  exact tsum_congr fun k => by ring

theorem nrmS_convS_le (hσ : 0 ≤ σ) {a b : ℤ × ℤ → ℝ} (ha0 : ∀ k, 0 ≤ a k) (hb0 : ∀ k, 0 ≤ b k)
    (ha : Summable fun k => wtS σ k * a k) (hb : Summable fun k => wtS σ k * b k) :
    nrmS σ (convS a b) ≤ nrmS σ a * nrmS σ b :=
  (weighted_conv_le hσ ha0 hb0 ha hb).2.2


/-- The iterations `w^{(0)} = 0`, `w^{(n+1)} = T(w^{(n)})`. -/
def itT (Bop : ℤ × ℤ → (ℂ → ℂ) → ℂ → ℂ) (q : ℂ → ℂ) (w₀ : ℤ × ℤ → ℂ → ℂ) : ℕ → ℤ × ℤ → ℂ → ℂ
  | 0 => fun _ _ => 0
  | n + 1 => TT Bop q w₀ (itT Bop q w₀ n)

/-- The majorants `s^{(0)} = 0`, `s^{(n+1)} = s₀ + C_B c (s^{(n)} ⋆ s^{(n)})`. -/
def sqM (CB c : ℝ) (s₀ : ℤ × ℤ → ℝ) : ℕ → ℤ × ℤ → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun k => s₀ k + CB * (c * convS (sqM CB c s₀ n) (sqM CB c s₀ n) k)

/-- The majorants of the differences `w^{(n+1)} - w^{(n)}`. -/
def dqM (CB c : ℝ) (s₀ : ℤ × ℤ → ℝ) : ℕ → ℤ × ℤ → ℝ
  | 0 => s₀
  | n + 1 => fun k => CB * (c * convS (dqM CB c s₀ n) (sqM CB c s₀ (n + 1)) k
      + c * convS (sqM CB c s₀ n) (dqM CB c s₀ n) k)

theorem nrmS_le_aux {σ CB c A B : ℝ} {a b : ℤ × ℤ → ℝ} (hσ : 0 ≤ σ) (hCB : 0 ≤ CB) (hc : 0 ≤ c)
    (ha0 : ∀ k, 0 ≤ a k) (hb0 : ∀ k, 0 ≤ b k) (ha : Summable fun k => wtS σ k * a k)
    (hb : Summable fun k => wtS σ k * b k) (hA : nrmS σ a ≤ A) (hB : nrmS σ b ≤ B)
    (hA0 : 0 ≤ A) :
    nrmS σ (fun k => CB * (c * convS a b k)) ≤ CB * c * (A * B) := by
  rw [nrmS_smul, show (fun k => c * convS a b k) = fun k => c * convS a b k from rfl, nrmS_smul]
  have h1 := nrmS_convS_le hσ ha0 hb0 ha hb
  have h2 : nrmS σ a * nrmS σ b ≤ A * B :=
    mul_le_mul hA hB (nrmS_nonneg hb0) hA0
  have h3 : CB * c * (nrmS σ (convS a b)) ≤ CB * c * (A * B) :=
    mul_le_mul_of_nonneg_left (h1.trans h2) (mul_nonneg hCB hc)
  linarith [show CB * (c * nrmS σ (convS a b)) = CB * c * nrmS σ (convS a b) by ring]

theorem summable_convS_smul {σ C : ℝ} {a b : ℤ × ℤ → ℝ} (hσ : 0 ≤ σ) (ha0 : ∀ k, 0 ≤ a k)
    (hb0 : ∀ k, 0 ≤ b k) (ha : Summable fun k => wtS σ k * a k)
    (hb : Summable fun k => wtS σ k * b k) :
    Summable fun k => wtS σ k * (C * convS a b k) := by
  refine ((weighted_conv_le hσ ha0 hb0 ha hb).2.1.mul_left C).congr fun k => ?_
  unfold convS
  ring

/-- **The iterations of Lemma A.5 with majorants.** -/
theorem itT_dom {Bop : ℤ × ℤ → (ℂ → ℂ) → ℂ → ℂ} {CB c Mb ρ : ℝ} {q : ℂ → ℂ} {w₀ : ℤ × ℤ → ℂ → ℂ}
    {s₀ : ℤ × ℤ → ℝ} (hσ : 0 ≤ σ) (hD : IsOpen D) (hm : ∀ u, 0 ≤ m u)
    (hmb : ∀ u ∈ D, m u ≤ Mb) (hc : 0 ≤ c) (hq : DifferentiableOn ℂ q D)
    (hqm : ∀ u ∈ D, ‖q u‖ * m u ≤ c) (hCB : 0 ≤ CB)
    (hB1 : ∀ (k : ℤ × ℤ) (f : ℂ → ℂ) (S : ℝ), 0 ≤ S → DifferentiableOn ℂ f D →
      (∀ u ∈ D, ‖f u‖ ≤ m u * S) →
      DifferentiableOn ℂ (Bop k f) D ∧ ∀ u ∈ D, ‖Bop k f u‖ ≤ m u * (CB * S))
    (hB2 : ∀ (k : ℤ × ℤ) (f g : ℂ → ℂ) (S S' : ℝ), 0 ≤ S → 0 ≤ S' → DifferentiableOn ℂ f D →
      DifferentiableOn ℂ g D → (∀ u ∈ D, ‖f u‖ ≤ m u * S) → (∀ u ∈ D, ‖g u‖ ≤ m u * S') →
      ∀ u ∈ D, Bop k f u - Bop k g u = Bop k (fun v => f v - g v) u)
    (hB3 : ∀ (k : ℤ × ℤ) (f g : ℂ → ℂ), (∀ v ∈ D, f v = g v) → ∀ u ∈ D, Bop k f u = Bop k g u)
    (h₀ : Dom D m σ w₀ s₀) (hρ : 0 ≤ ρ) (hs₀ : nrmS σ s₀ ≤ ρ / 2)
    (hsmall : CB * c * ρ ≤ 1 / 8) :
    ∀ n : ℕ, Dom D m σ (itT Bop q w₀ n) (sqM CB c s₀ n) ∧ nrmS σ (sqM CB c s₀ n) ≤ ρ ∧
      Dom D m σ (fun k u => itT Bop q w₀ (n + 1) k u - itT Bop q w₀ n k u) (dqM CB c s₀ n) ∧
      nrmS σ (dqM CB c s₀ n) ≤ nrmS σ s₀ * (1 / 4) ^ n := by
  have hs₀0 : 0 ≤ nrmS σ s₀ := nrmS_nonneg h₀.nonneg
  have hCc : 0 ≤ CB * c := mul_nonneg hCB hc
  intro n
  induction n with
  | zero =>
    have hd0 : Dom D m σ (itT Bop q w₀ 0) (sqM CB c s₀ 0) :=
      { nonneg := fun k => le_refl (0 : ℝ)
        summ := by
          change Summable fun k => wtS σ k * (0 : ℝ)
          simp only [mul_zero]
          exact summable_zero
        holo := fun k => differentiableOn_const (0 : ℂ)
        bound := fun k u hu => by
          change ‖(0 : ℂ)‖ ≤ m u * 0
          simp }
    refine ⟨hd0, ?_, ?_, ?_⟩
    · change ∑' k, wtS σ k * (0 : ℝ) ≤ ρ
      simp only [mul_zero, tsum_zero]
      exact hρ
    · refine h₀.congr fun k u hu => ?_
      change TT Bop q w₀ (itT Bop q w₀ 0) k u - 0 = w₀ k u
      unfold TT
      have hz : Bop k (bil q (itT Bop q w₀ 0) (itT Bop q w₀ 0) k) u = Bop k (fun _ => 0) u :=
        hB3 k _ _ (fun v _ => by simp [bil, itT]) u hu
      have hz' := (hB1 k (fun _ => (0 : ℂ)) 0 le_rfl (differentiableOn_const 0)
        (fun v _ => by simp)).2 u hu
      rw [mul_zero, mul_zero, norm_le_zero_iff] at hz'
      rw [hz, hz', sub_zero, sub_zero]
    · change nrmS σ s₀ ≤ nrmS σ s₀ * (1 / 4) ^ 0
      rw [pow_zero, mul_one]
  | succ n ih =>
    obtain ⟨hdn, hsn, hddn, hdnn⟩ := ih
    have hdn1 : Dom D m σ (itT Bop q w₀ (n + 1)) (sqM CB c s₀ (n + 1)) :=
      Dom.of_TT hσ hD hm hmb hc hq hqm hCB hB1 h₀ hdn
    have hsn0 : 0 ≤ nrmS σ (sqM CB c s₀ n) := nrmS_nonneg hdn.nonneg
    have hdnn0 : 0 ≤ nrmS σ (dqM CB c s₀ n) := nrmS_nonneg hddn.nonneg
    have hsn1 : nrmS σ (sqM CB c s₀ (n + 1)) ≤ ρ := by
      change nrmS σ (fun k => s₀ k + CB * (c * convS (sqM CB c s₀ n) (sqM CB c s₀ n) k)) ≤ ρ
      rw [nrmS_add h₀.summ ?_]
      · have h1 := nrmS_le_aux hσ hCB hc hdn.nonneg hdn.nonneg hdn.summ hdn.summ hsn hsn hρ
        have h2 : CB * c * (ρ * ρ) ≤ ρ / 8 := by
          have := mul_le_mul_of_nonneg_right hsmall hρ
          nlinarith
        linarith
      · refine (summable_convS_smul (C := CB * c) hσ hdn.nonneg hdn.nonneg hdn.summ
          hdn.summ).congr fun k => ?_
        ring
    refine ⟨hdn1, hsn1, ?_, ?_⟩
    · exact Dom.of_TT_sub hσ hD hm hmb hc hq hqm hCB hB1 hB2 hB3 hdn1 hdn hddn
    · change nrmS σ (fun k => CB * (c * convS (dqM CB c s₀ n) (sqM CB c s₀ (n + 1)) k
          + c * convS (sqM CB c s₀ n) (dqM CB c s₀ n) k)) ≤ nrmS σ s₀ * (1 / 4) ^ (n + 1)
      have hA := summable_convS_smul (C := c) hσ hddn.nonneg hdn1.nonneg hddn.summ hdn1.summ
      have hB := summable_convS_smul (C := c) hσ hdn.nonneg hddn.nonneg hdn.summ hddn.summ
      rw [nrmS_smul, nrmS_add hA hB, nrmS_smul, nrmS_smul]
      have h1 := nrmS_convS_le hσ hddn.nonneg hdn1.nonneg hddn.summ hdn1.summ
      have h2 := nrmS_convS_le hσ hdn.nonneg hddn.nonneg hdn.summ hddn.summ
      have h3 : nrmS σ (dqM CB c s₀ n) * nrmS σ (sqM CB c s₀ (n + 1))
          ≤ nrmS σ (dqM CB c s₀ n) * ρ := mul_le_mul_of_nonneg_left hsn1 hdnn0
      have h4 : nrmS σ (sqM CB c s₀ n) * nrmS σ (dqM CB c s₀ n)
          ≤ ρ * nrmS σ (dqM CB c s₀ n) := mul_le_mul_of_nonneg_right hsn hdnn0
      have h5 : CB * (c * nrmS σ (convS (dqM CB c s₀ n) (sqM CB c s₀ (n + 1)))
          + c * nrmS σ (convS (sqM CB c s₀ n) (dqM CB c s₀ n)))
          ≤ CB * c * (2 * ρ) * nrmS σ (dqM CB c s₀ n) := by
        have := mul_le_mul_of_nonneg_left (add_le_add (h1.trans h3) (h2.trans h4)) hCc
        nlinarith
      have h6 : CB * c * (2 * ρ) ≤ 1 / 4 := by linarith
      have h7 : CB * c * (2 * ρ) * nrmS σ (dqM CB c s₀ n) ≤ 1 / 4 * nrmS σ (dqM CB c s₀ n) :=
        mul_le_mul_of_nonneg_right h6 hdnn0
      have h8 : 1 / 4 * nrmS σ (dqM CB c s₀ n) ≤ 1 / 4 * (nrmS σ s₀ * (1 / 4) ^ n) :=
        mul_le_mul_of_nonneg_left hdnn (by norm_num)
      calc _ ≤ CB * c * (2 * ρ) * nrmS σ (dqM CB c s₀ n) := h5
        _ ≤ 1 / 4 * (nrmS σ s₀ * (1 / 4) ^ n) := h7.trans h8
        _ = nrmS σ s₀ * (1 / 4) ^ (n + 1) := by ring


/-- The majorants of the tails, `e_n = Σ_j d^{(n+j)}`. -/
def eM (CB c : ℝ) (s₀ : ℤ × ℤ → ℝ) (n : ℕ) (k : ℤ × ℤ) : ℝ := ∑' j, dqM CB c s₀ (n + j) k

/-- The tails: `e_n ≥ 0`, the series converge, and `‖e_n‖ ≤ (4/3)‖s₀‖ 4^{-n}`. -/
theorem eM_props {CB c : ℝ} {s₀ : ℤ × ℤ → ℝ} {w : ℕ → ℤ × ℤ → ℂ → ℂ} (hσ : 0 ≤ σ)
    (hdq : ∀ j, Dom D m σ (w j) (dqM CB c s₀ j))
    (hdqn : ∀ j, nrmS σ (dqM CB c s₀ j) ≤ nrmS σ s₀ * (1 / 4) ^ j) (n : ℕ) :
    (∀ k, 0 ≤ eM CB c s₀ n k) ∧ (∀ k, Summable fun j => dqM CB c s₀ (n + j) k) ∧
      Summable (fun k => wtS σ k * eM CB c s₀ n k) ∧
      nrmS σ (eM CB c s₀ n) ≤ nrmS σ s₀ * (1 / 4) ^ n * (4 / 3) := by
  have hgeo : Summable fun j : ℕ => nrmS σ s₀ * (1 / 4) ^ (n + j) := by
    have := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)).mul_left (nrmS σ s₀ * (1 / 4) ^ n)
    refine this.congr fun j => ?_
    rw [pow_add]
    ring
  have hterm : ∀ j k, dqM CB c s₀ j k ≤ nrmS σ (dqM CB c s₀ j) := by
    intro j k
    have h1 := (hdq j).summ.le_tsum k
      (fun i _ => mul_nonneg (wtS_pos σ i).le ((hdq j).nonneg i))
    have h2 : dqM CB c s₀ j k ≤ wtS σ k * dqM CB c s₀ j k :=
      le_mul_of_one_le_left ((hdq j).nonneg k) (one_le_wtS hσ k)
    exact h2.trans h1
  have hsl : ∀ k, Summable fun j => dqM CB c s₀ (n + j) k := fun k =>
    Summable.of_nonneg_of_le (fun j => (hdq (n + j)).nonneg k)
      (fun j => (hterm (n + j) k).trans (hdqn (n + j))) hgeo
  have hG0 : 0 ≤ fun p : ℕ × (ℤ × ℤ) => wtS σ p.2 * dqM CB c s₀ (n + p.1) p.2 := fun p =>
    mul_nonneg (wtS_pos σ p.2).le ((hdq (n + p.1)).nonneg p.2)
  have hnrm0 : ∀ j, 0 ≤ nrmS σ (dqM CB c s₀ (n + j)) := fun j =>
    nrmS_nonneg (hdq (n + j)).nonneg
  have hG : Summable fun p : ℕ × (ℤ × ℤ) => wtS σ p.2 * dqM CB c s₀ (n + p.1) p.2 :=
    (summable_prod_of_nonneg hG0).mpr ⟨fun j => (hdq (n + j)).summ,
      Summable.of_nonneg_of_le hnrm0 (fun j => hdqn (n + j)) hgeo⟩
  have hrow : ∀ k, wtS σ k * eM CB c s₀ n k = ∑' j, wtS σ k * dqM CB c s₀ (n + j) k := by
    intro k
    unfold eM
    rw [tsum_mul_left]
  have hcomm : ∑' k, ∑' j, wtS σ k * dqM CB c s₀ (n + j) k
      = ∑' j, ∑' k, wtS σ k * dqM CB c s₀ (n + j) k :=
    hG.tsum_comm' (fun j => (hdq (n + j)).summ) (fun k => (hsl k).mul_left _)
  refine ⟨fun k => tsum_nonneg fun j => (hdq (n + j)).nonneg k, hsl, ?_, ?_⟩
  · have := hG.prod_symm.prod
    refine this.congr fun k => ?_
    rw [hrow k]
    rfl
  · unfold nrmS
    rw [tsum_congr hrow, hcomm]
    calc ∑' j, ∑' k, wtS σ k * dqM CB c s₀ (n + j) k
        ≤ ∑' j : ℕ, nrmS σ s₀ * (1 / 4) ^ (n + j) :=
          (Summable.of_nonneg_of_le hnrm0 (fun j => hdqn (n + j)) hgeo).tsum_le_tsum
            (fun j => hdqn (n + j)) hgeo
      _ = nrmS σ s₀ * (1 / 4) ^ n * (4 / 3) := by
          rw [show (fun j : ℕ => nrmS σ s₀ * (1 / 4 : ℝ) ^ (n + j))
              = fun j => nrmS σ s₀ * (1 / 4) ^ n * (1 / 4) ^ j from
              funext fun j => by rw [pow_add]; ring, tsum_mul_left,
            tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          norm_num


/-- A coefficient of a nonnegative majorant is at most its weighted norm. -/
theorem coeff_le_nrmS (hσ : 0 ≤ σ) {a : ℤ × ℤ → ℝ} (ha0 : ∀ k, 0 ≤ a k)
    (ha : Summable fun k => wtS σ k * a k) (k : ℤ × ℤ) : a k ≤ nrmS σ a :=
  (le_mul_of_one_le_left (ha0 k) (one_le_wtS hσ k)).trans
    (ha.le_tsum k fun i _ => mul_nonneg (wtS_pos σ i).le (ha0 i))

/-- **Lemma A.5 with majorants** (for a fixed value of `z`): let `B` act mode by mode with
`|B f| ≤ C_B m S` if `|f| ≤ m S` (holomorphy preserved, `B` linear and depending only on the
values on `D`), let `N(w)_k = q Σ_l w_l w_{k-l}` with `q` holomorphic, `|q| m ≤ c` and `m ≤ M_b`
on `D`, and let `w₀` be dominated by `s₀` with `‖s₀‖ ≤ ρ/2`, `C_B c ρ ≤ 1/8`. Then the iterations
from `w = 0` converge on `D` to a family `W` with holomorphic modes, dominated by a majorant `S`
with `‖S‖ ≤ 2‖s₀‖`, and `W = w₀ - B[N(W)]` on `D`. The majorant is explicit,
`S = eM C_B c s₀ 0`: it depends only on `s₀`, `C_B`, `c` (not on `w₀`). -/
theorem fixed_point_majorant_eM {Bop : ℤ × ℤ → (ℂ → ℂ) → ℂ → ℂ} {CB c Mb ρ : ℝ} {q : ℂ → ℂ}
    {w₀ : ℤ × ℤ → ℂ → ℂ} {s₀ : ℤ × ℤ → ℝ} (hσ : 0 ≤ σ) (hD : IsOpen D) (hm : ∀ u, 0 ≤ m u)
    (hmb : ∀ u ∈ D, m u ≤ Mb) (hc : 0 ≤ c) (hq : DifferentiableOn ℂ q D)
    (hqm : ∀ u ∈ D, ‖q u‖ * m u ≤ c) (hCB : 0 ≤ CB)
    (hB1 : ∀ (k : ℤ × ℤ) (f : ℂ → ℂ) (S : ℝ), 0 ≤ S → DifferentiableOn ℂ f D →
      (∀ u ∈ D, ‖f u‖ ≤ m u * S) →
      DifferentiableOn ℂ (Bop k f) D ∧ ∀ u ∈ D, ‖Bop k f u‖ ≤ m u * (CB * S))
    (hB2 : ∀ (k : ℤ × ℤ) (f g : ℂ → ℂ) (S S' : ℝ), 0 ≤ S → 0 ≤ S' → DifferentiableOn ℂ f D →
      DifferentiableOn ℂ g D → (∀ u ∈ D, ‖f u‖ ≤ m u * S) → (∀ u ∈ D, ‖g u‖ ≤ m u * S') →
      ∀ u ∈ D, Bop k f u - Bop k g u = Bop k (fun v => f v - g v) u)
    (hB3 : ∀ (k : ℤ × ℤ) (f g : ℂ → ℂ), (∀ v ∈ D, f v = g v) → ∀ u ∈ D, Bop k f u = Bop k g u)
    (h₀ : Dom D m σ w₀ s₀) (hρ : 0 ≤ ρ) (hs₀ : nrmS σ s₀ ≤ ρ / 2)
    (hsmall : CB * c * ρ ≤ 1 / 8) :
    ∃ W : ℤ × ℤ → ℂ → ℂ, W = (fun k u => limUnder atTop fun n => itT Bop q w₀ n k u) ∧
      Dom D m σ W (eM CB c s₀ 0) ∧ nrmS σ (eM CB c s₀ 0) ≤ 2 * nrmS σ s₀ ∧
      ∀ k, ∀ u ∈ D, W k u = w₀ k u - Bop k (bil q W W k) u := by
  have hit := itT_dom hσ hD hm hmb hc hq hqm hCB hB1 hB2 hB3 h₀ hρ hs₀ hsmall
  have hs₀0 : 0 ≤ nrmS σ s₀ := nrmS_nonneg h₀.nonneg
  have hdq : ∀ j, Dom D m σ (fun k u => itT Bop q w₀ (j + 1) k u - itT Bop q w₀ j k u)
      (dqM CB c s₀ j) := fun j => (hit j).2.2.1
  have hdqn : ∀ j, nrmS σ (dqM CB c s₀ j) ≤ nrmS σ s₀ * (1 / 4) ^ j := fun j => (hit j).2.2.2
  have hE := eM_props hσ hdq hdqn
  -- the Cauchy property of the iterations at a point of `D`
  have hgeo : ∀ k, ∀ u ∈ D, ∀ n, dist (itT Bop q w₀ n k u) (itT Bop q w₀ (n + 1) k u)
      ≤ (Mb * nrmS σ s₀) * (1 / 4) ^ n := by
    intro k u hu n
    rw [dist_comm, dist_eq_norm]
    have hMb : 0 ≤ Mb := (hm u).trans (hmb u hu)
    have h1 := (hdq n).bound k u hu
    have h2 := coeff_le_nrmS hσ (hdq n).nonneg (hdq n).summ k
    calc ‖itT Bop q w₀ (n + 1) k u - itT Bop q w₀ n k u‖ ≤ m u * dqM CB c s₀ n k := h1
      _ ≤ Mb * nrmS σ (dqM CB c s₀ n) :=
          mul_le_mul (hmb u hu) h2 ((hdq n).nonneg k) hMb
      _ ≤ Mb * (nrmS σ s₀ * (1 / 4) ^ n) := mul_le_mul_of_nonneg_left (hdqn n) hMb
      _ = (Mb * nrmS σ s₀) * (1 / 4) ^ n := by ring
  obtain ⟨W, hW⟩ : ∃ W : ℤ × ℤ → ℂ → ℂ,
      W = fun k u => limUnder atTop (fun n => itT Bop q w₀ n k u) := ⟨_, rfl⟩
  have hlim : ∀ k, ∀ u ∈ D, Tendsto (fun n => itT Bop q w₀ n k u) atTop (𝓝 (W k u)) := by
    intro k u hu
    rw [hW]
    exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric (1 / 4) (Mb * nrmS σ s₀) (by norm_num) (hgeo k u hu)))
  -- holomorphy of the limit
  have hWholo : ∀ k, DifferentiableOn ℂ (W k) D := by
    intro k
    have hunif : TendstoUniformlyOn (fun n => itT Bop q w₀ n k) (W k) atTop D := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have h0 : Tendsto (fun n : ℕ => (Mb * nrmS σ s₀) * (1 / 4 : ℝ) ^ n / (1 - 1 / 4)) atTop
          (𝓝 0) := by
        have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
          (by norm_num : (1 / 4 : ℝ) < 1)).const_mul (Mb * nrmS σ s₀)).div_const (1 - 1 / 4)
        rw [mul_zero, zero_div] at this
        exact this
      filter_upwards [h0.eventually (gt_mem_nhds hε)] with n hn u hu
      rw [dist_comm]
      exact lt_of_le_of_lt (dist_le_of_le_geometric_of_tendsto (1 / 4) (Mb * nrmS σ s₀)
        (by norm_num) (hgeo k u hu) (hlim k u hu) n) hn
    exact hunif.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun n => (hit n).1.holo k) hD
  -- the tails are dominated by `e_n`
  have htail : ∀ n, Dom D m σ (fun k u => W k u - itT Bop q w₀ n k u) (eM CB c s₀ n) := by
    intro n
    refine ⟨(hE n).1, (hE n).2.2.1, fun k => (hWholo k).sub ((hit n).1.holo k), ?_⟩
    intro k u hu
    have hpart : ∀ J : ℕ, ‖itT Bop q w₀ (n + J) k u - itT Bop q w₀ n k u‖
        ≤ m u * eM CB c s₀ n k := by
      intro J
      have htel := Finset.sum_range_sub (fun j => itT Bop q w₀ (n + j) k u) J
      simp only [add_zero] at htel
      rw [← htel]
      calc ‖∑ j ∈ Finset.range J, (itT Bop q w₀ (n + (j + 1)) k u - itT Bop q w₀ (n + j) k u)‖
          ≤ ∑ j ∈ Finset.range J,
              ‖itT Bop q w₀ (n + (j + 1)) k u - itT Bop q w₀ (n + j) k u‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range J, m u * dqM CB c s₀ (n + j) k :=
            Finset.sum_le_sum fun j _ => (hdq (n + j)).bound k u hu
        _ = m u * ∑ j ∈ Finset.range J, dqM CB c s₀ (n + j) k := by rw [Finset.mul_sum]
        _ ≤ m u * eM CB c s₀ n k := by
            apply mul_le_mul_of_nonneg_left _ (hm u)
            exact ((hE n).2.1 k).sum_le_tsum _ fun j _ => (hdq (n + j)).nonneg k
    have hJ : Tendsto (fun J : ℕ => n + J) atTop atTop :=
      (tendsto_add_atTop_nat n).congr fun J => Nat.add_comm J n
    have hconv : Tendsto (fun J => ‖itT Bop q w₀ (n + J) k u - itT Bop q w₀ n k u‖) atTop
        (𝓝 ‖W k u - itT Bop q w₀ n k u‖) :=
      (((hlim k u hu).comp hJ).sub_const _).norm
    exact le_of_tendsto' hconv hpart
  -- the limit is dominated by `e_0`
  have hWdom : Dom D m σ W (eM CB c s₀ 0) :=
    (htail 0).congr fun k u hu => by
      change W k u = W k u - 0
      rw [sub_zero]
  have hS : nrmS σ (eM CB c s₀ 0) ≤ nrmS σ s₀ * (4 / 3) := by
    have := (hE 0).2.2.2
    rw [pow_zero, mul_one] at this
    exact this
  refine ⟨W, hW, hWdom, by linarith, fun k u hu => ?_⟩
  -- the fixed point equation
  have hS1 : nrmS σ (eM CB c s₀ 0) ≤ ρ := by linarith
  have hfix : ∀ n, ‖TT Bop q w₀ W k u - itT Bop q w₀ (n + 1) k u‖
      ≤ Mb * (CB * c * (2 * ρ)) * (nrmS σ s₀ * (1 / 4) ^ n * (4 / 3)) := by
    intro n
    have hd := Dom.of_TT_sub (w₀ := w₀) hσ hD hm hmb hc hq hqm hCB hB1 hB2 hB3 hWdom (hit n).1
      (htail n)
    have hMb : 0 ≤ Mb := (hm u).trans (hmb u hu)
    have h1 := hd.bound k u hu
    have h2 := coeff_le_nrmS hσ hd.nonneg hd.summ k
    have hen0 : 0 ≤ nrmS σ (eM CB c s₀ n) := nrmS_nonneg (hE n).1
    have hsq0 : 0 ≤ nrmS σ (sqM CB c s₀ n) := nrmS_nonneg (hit n).1.nonneg
    have hA := summable_convS_smul (C := c) hσ (hE n).1 hWdom.nonneg (hE n).2.2.1 hWdom.summ
    have hB := summable_convS_smul (C := c) hσ (hit n).1.nonneg (hE n).1 (hit n).1.summ
      (hE n).2.2.1
    have h3 : nrmS σ (fun k => CB * (c * convS (eM CB c s₀ n) (eM CB c s₀ 0) k
        + c * convS (sqM CB c s₀ n) (eM CB c s₀ n) k))
        ≤ CB * c * (2 * ρ) * nrmS σ (eM CB c s₀ n) := by
      rw [nrmS_smul, nrmS_add hA hB, nrmS_smul, nrmS_smul]
      have h4 := nrmS_convS_le hσ (hE n).1 hWdom.nonneg (hE n).2.2.1 hWdom.summ
      have h5 := nrmS_convS_le hσ (hit n).1.nonneg (hE n).1 (hit n).1.summ (hE n).2.2.1
      have h6 : nrmS σ (eM CB c s₀ n) * nrmS σ (eM CB c s₀ 0) ≤ nrmS σ (eM CB c s₀ n) * ρ :=
        mul_le_mul_of_nonneg_left hS1 hen0
      have h7 : nrmS σ (sqM CB c s₀ n) * nrmS σ (eM CB c s₀ n) ≤ ρ * nrmS σ (eM CB c s₀ n) :=
        mul_le_mul_of_nonneg_right (hit n).2.1 hen0
      have := mul_le_mul_of_nonneg_left (add_le_add (h4.trans h6) (h5.trans h7))
        (mul_nonneg hCB hc)
      nlinarith
    have h8 : nrmS σ (eM CB c s₀ n) ≤ nrmS σ s₀ * (1 / 4) ^ n * (4 / 3) := (hE n).2.2.2
    have hK : 0 ≤ CB * c * (2 * ρ) := by positivity
    change ‖TT Bop q w₀ W k u - TT Bop q w₀ (itT Bop q w₀ n) k u‖ ≤ _
    calc _ ≤ m u * (CB * (c * convS (eM CB c s₀ n) (eM CB c s₀ 0) k
          + c * convS (sqM CB c s₀ n) (eM CB c s₀ n) k)) := h1
      _ ≤ Mb * nrmS σ (fun k => CB * (c * convS (eM CB c s₀ n) (eM CB c s₀ 0) k
          + c * convS (sqM CB c s₀ n) (eM CB c s₀ n) k)) :=
          mul_le_mul (hmb u hu) h2 (hd.nonneg k) hMb
      _ ≤ Mb * (CB * c * (2 * ρ) * nrmS σ (eM CB c s₀ n)) :=
          mul_le_mul_of_nonneg_left h3 hMb
      _ ≤ Mb * (CB * c * (2 * ρ) * (nrmS σ s₀ * (1 / 4) ^ n * (4 / 3))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h8 hK) hMb
      _ = _ := by ring
  have hto : Tendsto (fun n => itT Bop q w₀ (n + 1) k u) atTop (𝓝 (TT Bop q w₀ W k u)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun n : ℕ => Mb * (CB * c * (2 * ρ)) * (nrmS σ s₀ * (1 / 4 : ℝ) ^ n
        * (4 / 3))) atTop (𝓝 0) := by
      have := (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1)).const_mul (nrmS σ s₀)).mul_const (4 / 3)).const_mul
        (Mb * (CB * c * (2 * ρ)))
      simp only [mul_zero, zero_mul] at this
      exact this
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h0
    rw [norm_sub_rev]
    exact hfix n
  have hto' : Tendsto (fun n => itT Bop q w₀ (n + 1) k u) atTop (𝓝 (W k u)) :=
    (hlim k u hu).comp (tendsto_add_atTop_nat 1)
  have heq := tendsto_nhds_unique hto' hto
  rw [heq]
  rfl


/-- **Lemma A.5 with majorants** (for a fixed value of `z`): let `B` act mode by mode with
`|B f| ≤ C_B m S` if `|f| ≤ m S` (holomorphy preserved, `B` linear and depending only on the
values on `D`), let `N(w)_k = q Σ_l w_l w_{k-l}` with `q` holomorphic, `|q| m ≤ c` and `m ≤ M_b`
on `D`, and let `w₀` be dominated by `s₀` with `‖s₀‖ ≤ ρ/2`, `C_B c ρ ≤ 1/8`. Then the iterations
from `w = 0` converge on `D` to a family `W` with holomorphic modes, dominated by a majorant `S`
with `‖S‖ ≤ 2‖s₀‖`, and `W = w₀ - B[N(W)]` on `D`. -/
theorem fixed_point_majorant {Bop : ℤ × ℤ → (ℂ → ℂ) → ℂ → ℂ} {CB c Mb ρ : ℝ} {q : ℂ → ℂ}
    {w₀ : ℤ × ℤ → ℂ → ℂ} {s₀ : ℤ × ℤ → ℝ} (hσ : 0 ≤ σ) (hD : IsOpen D) (hm : ∀ u, 0 ≤ m u)
    (hmb : ∀ u ∈ D, m u ≤ Mb) (hc : 0 ≤ c) (hq : DifferentiableOn ℂ q D)
    (hqm : ∀ u ∈ D, ‖q u‖ * m u ≤ c) (hCB : 0 ≤ CB)
    (hB1 : ∀ (k : ℤ × ℤ) (f : ℂ → ℂ) (S : ℝ), 0 ≤ S → DifferentiableOn ℂ f D →
      (∀ u ∈ D, ‖f u‖ ≤ m u * S) →
      DifferentiableOn ℂ (Bop k f) D ∧ ∀ u ∈ D, ‖Bop k f u‖ ≤ m u * (CB * S))
    (hB2 : ∀ (k : ℤ × ℤ) (f g : ℂ → ℂ) (S S' : ℝ), 0 ≤ S → 0 ≤ S' → DifferentiableOn ℂ f D →
      DifferentiableOn ℂ g D → (∀ u ∈ D, ‖f u‖ ≤ m u * S) → (∀ u ∈ D, ‖g u‖ ≤ m u * S') →
      ∀ u ∈ D, Bop k f u - Bop k g u = Bop k (fun v => f v - g v) u)
    (hB3 : ∀ (k : ℤ × ℤ) (f g : ℂ → ℂ), (∀ v ∈ D, f v = g v) → ∀ u ∈ D, Bop k f u = Bop k g u)
    (h₀ : Dom D m σ w₀ s₀) (hρ : 0 ≤ ρ) (hs₀ : nrmS σ s₀ ≤ ρ / 2)
    (hsmall : CB * c * ρ ≤ 1 / 8) :
    ∃ W : ℤ × ℤ → ℂ → ℂ, W = (fun k u => limUnder atTop fun n => itT Bop q w₀ n k u) ∧
      ∃ S : ℤ × ℤ → ℝ, Dom D m σ W S ∧ nrmS σ S ≤ 2 * nrmS σ s₀ ∧
      ∀ k, ∀ u ∈ D, W k u = w₀ k u - Bop k (bil q W W k) u := by
  obtain ⟨W, hW, hd, hn, hf⟩ := fixed_point_majorant_eM hσ hD hm hmb hc hq hqm hCB hB1 hB2 hB3
    h₀ hρ hs₀ hsmall
  exact ⟨W, hW, _, hd, hn, hf⟩

/-- The limit of the iterations at a point of `D`, with the geometric rate. -/
theorem itT_lim {Bop : ℤ × ℤ → (ℂ → ℂ) → ℂ → ℂ} {CB c Mb ρ : ℝ} {q : ℂ → ℂ}
    {w₀ : ℤ × ℤ → ℂ → ℂ} {s₀ : ℤ × ℤ → ℝ} (hσ : 0 ≤ σ) (hD : IsOpen D) (hm : ∀ u, 0 ≤ m u)
    (hmb : ∀ u ∈ D, m u ≤ Mb) (hc : 0 ≤ c) (hq : DifferentiableOn ℂ q D)
    (hqm : ∀ u ∈ D, ‖q u‖ * m u ≤ c) (hCB : 0 ≤ CB)
    (hB1 : ∀ (k : ℤ × ℤ) (f : ℂ → ℂ) (S : ℝ), 0 ≤ S → DifferentiableOn ℂ f D →
      (∀ u ∈ D, ‖f u‖ ≤ m u * S) →
      DifferentiableOn ℂ (Bop k f) D ∧ ∀ u ∈ D, ‖Bop k f u‖ ≤ m u * (CB * S))
    (hB2 : ∀ (k : ℤ × ℤ) (f g : ℂ → ℂ) (S S' : ℝ), 0 ≤ S → 0 ≤ S' → DifferentiableOn ℂ f D →
      DifferentiableOn ℂ g D → (∀ u ∈ D, ‖f u‖ ≤ m u * S) → (∀ u ∈ D, ‖g u‖ ≤ m u * S') →
      ∀ u ∈ D, Bop k f u - Bop k g u = Bop k (fun v => f v - g v) u)
    (hB3 : ∀ (k : ℤ × ℤ) (f g : ℂ → ℂ), (∀ v ∈ D, f v = g v) → ∀ u ∈ D, Bop k f u = Bop k g u)
    (h₀ : Dom D m σ w₀ s₀) (hρ : 0 ≤ ρ) (hs₀ : nrmS σ s₀ ≤ ρ / 2)
    (hsmall : CB * c * ρ ≤ 1 / 8) (k : ℤ × ℤ) {u : ℂ} (hu : u ∈ D) :
    Tendsto (fun n => itT Bop q w₀ n k u) atTop
        (𝓝 (limUnder atTop fun n => itT Bop q w₀ n k u)) ∧
      ∀ n, dist (itT Bop q w₀ n k u) (limUnder atTop fun n => itT Bop q w₀ n k u)
        ≤ (Mb * nrmS σ s₀) * (1 / 4) ^ n / (1 - 1 / 4) := by
  have hit := itT_dom hσ hD hm hmb hc hq hqm hCB hB1 hB2 hB3 h₀ hρ hs₀ hsmall
  have hgeo : ∀ n, dist (itT Bop q w₀ n k u) (itT Bop q w₀ (n + 1) k u)
      ≤ (Mb * nrmS σ s₀) * (1 / 4) ^ n := by
    intro n
    rw [dist_comm, dist_eq_norm]
    have hMb : 0 ≤ Mb := (hm u).trans (hmb u hu)
    have h1 := (hit n).2.2.1.bound k u hu
    have h2 := coeff_le_nrmS hσ (hit n).2.2.1.nonneg (hit n).2.2.1.summ k
    calc ‖itT Bop q w₀ (n + 1) k u - itT Bop q w₀ n k u‖ ≤ m u * dqM CB c s₀ n k := h1
      _ ≤ Mb * nrmS σ (dqM CB c s₀ n) :=
          mul_le_mul (hmb u hu) h2 ((hit n).2.2.1.nonneg k) hMb
      _ ≤ Mb * (nrmS σ s₀ * (1 / 4) ^ n) := mul_le_mul_of_nonneg_left (hit n).2.2.2 hMb
      _ = (Mb * nrmS σ s₀) * (1 / 4) ^ n := by ring
  have hlim : Tendsto (fun n => itT Bop q w₀ n k u) atTop
      (𝓝 (limUnder atTop fun n => itT Bop q w₀ n k u)) :=
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric (1 / 4) (Mb * nrmS σ s₀) (by norm_num) hgeo))
  exact ⟨hlim, fun n => dist_le_of_le_geometric_of_tendsto (1 / 4) (Mb * nrmS σ s₀)
    (by norm_num) hgeo hlim n⟩

/-- **The fixed point depends holomorphically on a parameter `z ∈ Z`**: if the modes of
`w₀(z)` are holomorphic in `z` at every point of `D`, `w₀(z)` is dominated by the same `s₀` for all
`z ∈ Z`, and `B` maps families holomorphic in `z` (with a common majorant) to families holomorphic
in `z`, then the limit of the iterations is holomorphic in `z` at every point of `D`. -/
theorem fixLim_differentiableOn {Bop : ℤ × ℤ → (ℂ → ℂ) → ℂ → ℂ} {CB c Mb ρ : ℝ} {q : ℂ → ℂ}
    {s₀ : ℤ × ℤ → ℝ} {Z : Set ℂ} (hZ : IsOpen Z) {w₀ : ℂ → ℤ × ℤ → ℂ → ℂ} (hσ : 0 ≤ σ)
    (hD : IsOpen D)
    (hm : ∀ u, 0 ≤ m u) (hmb : ∀ u ∈ D, m u ≤ Mb) (hc : 0 ≤ c) (hq : DifferentiableOn ℂ q D)
    (hqm : ∀ u ∈ D, ‖q u‖ * m u ≤ c) (hCB : 0 ≤ CB)
    (hB1 : ∀ (k : ℤ × ℤ) (f : ℂ → ℂ) (S : ℝ), 0 ≤ S → DifferentiableOn ℂ f D →
      (∀ u ∈ D, ‖f u‖ ≤ m u * S) →
      DifferentiableOn ℂ (Bop k f) D ∧ ∀ u ∈ D, ‖Bop k f u‖ ≤ m u * (CB * S))
    (hB2 : ∀ (k : ℤ × ℤ) (f g : ℂ → ℂ) (S S' : ℝ), 0 ≤ S → 0 ≤ S' → DifferentiableOn ℂ f D →
      DifferentiableOn ℂ g D → (∀ u ∈ D, ‖f u‖ ≤ m u * S) → (∀ u ∈ D, ‖g u‖ ≤ m u * S') →
      ∀ u ∈ D, Bop k f u - Bop k g u = Bop k (fun v => f v - g v) u)
    (hB3 : ∀ (k : ℤ × ℤ) (f g : ℂ → ℂ), (∀ v ∈ D, f v = g v) → ∀ u ∈ D, Bop k f u = Bop k g u)
    (hB4 : ∀ (k : ℤ × ℤ) (F : ℂ → ℂ → ℂ) (S : ℝ), 0 ≤ S → (∀ z ∈ Z, DifferentiableOn ℂ (F z) D) →
      (∀ z ∈ Z, ∀ v ∈ D, ‖F z v‖ ≤ m v * S) → (∀ v ∈ D, DifferentiableOn ℂ (fun z => F z v) Z) →
      ∀ u ∈ D, DifferentiableOn ℂ (fun z => Bop k (F z) u) Z)
    (h₀ : ∀ z ∈ Z, Dom D m σ (w₀ z) s₀)
    (h₀z : ∀ k, ∀ u ∈ D, DifferentiableOn ℂ (fun z => w₀ z k u) Z) (hρ : 0 ≤ ρ)
    (hs₀ : nrmS σ s₀ ≤ ρ / 2) (hsmall : CB * c * ρ ≤ 1 / 8) :
    ∀ k, ∀ u ∈ D,
      DifferentiableOn ℂ (fun z => limUnder atTop fun n => itT Bop q (w₀ z) n k u) Z := by
  rcases Z.eq_empty_or_nonempty with hZe | ⟨z₀, hz₀⟩
  · intro k u _
    rw [hZe]
    exact differentiableOn_empty
  have hit : ∀ z ∈ Z, ∀ n, Dom D m σ (itT Bop q (w₀ z) n) (sqM CB c s₀ n) := fun z hz n =>
    (itT_dom hσ hD hm hmb hc hq hqm hCB hB1 hB2 hB3 (h₀ z hz) hρ hs₀ hsmall n).1
  -- the iterations are holomorphic in `z`
  have hiz : ∀ n, ∀ k, ∀ u ∈ D, DifferentiableOn ℂ (fun z => itT Bop q (w₀ z) n k u) Z := by
    intro n
    induction n with
    | zero => intro k u _; exact differentiableOn_const (0 : ℂ)
    | succ n ih =>
      intro k u hu
      have hd0 := hit z₀ hz₀ n
      obtain ⟨hcv, -, -⟩ := weighted_conv_le hσ hd0.nonneg hd0.nonneg hd0.summ hd0.summ
      have hbilz : ∀ v ∈ D, DifferentiableOn ℂ
          (fun z => bil q (itT Bop q (w₀ z) n) (itT Bop q (w₀ z) n) k v) Z := by
        intro v hv
        change DifferentiableOn ℂ
          (fun z => q v * ∑' l, itT Bop q (w₀ z) n l v * itT Bop q (w₀ z) n (k - l) v) Z
        refine (differentiableOn_const (q v)).mul ?_
        refine differentiableOn_tsum_of_summable_norm
          (u := fun l => m v ^ 2 * (sqM CB c s₀ n l * sqM CB c s₀ n (k - l)))
          ((hcv k).mul_left _) (fun l => (ih l v hv).mul (ih (k - l) v hv)) hZ ?_
        intro l z hz
        have hd := hit z hz n
        rw [norm_mul]
        calc ‖itT Bop q (w₀ z) n l v‖ * ‖itT Bop q (w₀ z) n (k - l) v‖
            ≤ (m v * sqM CB c s₀ n l) * (m v * sqM CB c s₀ n (k - l)) :=
              mul_le_mul (hd.bound l v hv) (hd.bound (k - l) v hv) (norm_nonneg _)
                (mul_nonneg (hm v) (hd.nonneg l))
          _ = m v ^ 2 * (sqM CB c s₀ n l * sqM CB c s₀ n (k - l)) := by ring
      have hS0 : 0 ≤ c * convS (sqM CB c s₀ n) (sqM CB c s₀ n) k :=
        mul_nonneg hc (tsum_nonneg fun l => mul_nonneg (hd0.nonneg l) (hd0.nonneg (k - l)))
      have hB := hB4 k (fun z => bil q (itT Bop q (w₀ z) n) (itT Bop q (w₀ z) n) k) _ hS0
        (fun z hz => (Dom.of_bil hσ hD hm hmb hc hq hqm (hit z hz n) (hit z hz n)).holo k)
        (fun z hz v hv => (Dom.of_bil hσ hD hm hmb hc hq hqm (hit z hz n) (hit z hz n)).bound
          k v hv) hbilz u hu
      exact (h₀z k u hu).sub hB
  -- uniform convergence in `z`
  intro k u hu
  have hunif : TendstoUniformlyOn (fun n z => itT Bop q (w₀ z) n k u)
      (fun z => limUnder atTop fun n => itT Bop q (w₀ z) n k u) atTop Z := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h0 : Tendsto (fun n : ℕ => (Mb * nrmS σ s₀) * (1 / 4 : ℝ) ^ n / (1 - 1 / 4)) atTop
        (𝓝 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1)).const_mul (Mb * nrmS σ s₀)).div_const (1 - 1 / 4)
      rw [mul_zero, zero_div] at this
      exact this
    filter_upwards [h0.eventually (gt_mem_nhds hε)] with n hn z hz
    rw [dist_comm]
    exact lt_of_le_of_lt ((itT_lim hσ hD hm hmb hc hq hqm hCB hB1 hB2 hB3 (h₀ z hz) hρ hs₀
      hsmall k hu).2 n) hn
  exact hunif.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun n => hiz n k u hu) hZ

end Separatrix.Dynamics.Two
