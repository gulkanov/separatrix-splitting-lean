module

public import Separatrix.Dynamics.OsgoodN
public import Separatrix.Dynamics.Splitting
public import Separatrix.Dynamics.EuUnique
public import Separatrix.Dynamics.TwoVar
public import Separatrix.Dynamics.E1Apply

/-!
# Lemma 5.2 in the form of the paper

Section 5.2. Equation (A) with the background `zM` and the weak perturbation
`V = Σ_i ε_i f_i` with an arbitrary finite collection of trigonometric polynomials `f_i`.

* `Vweak`, `epsN`: `V` and `|ε| = Σ_i |ε_i|`; `varpi`: `ϖ(t) = hz P_M(θ + t/h)` (formula (5.5)).
* `Sol56`: the solutions of system (5.6) on `(-∞, 0]`; `wNorm`: `|w₊| + |w₋|`, `w_± = (q ± v)/2`.
* `Gam`: the function `Γ(q_*, α; z, ε)`.
* `lemma_5_2`: **Lemma 5.2, items 1–3**: the solution with `q(0) = q_*`, its uniqueness and
  bounds, the analyticity of `Γ` in all arguments (Osgood's lemma in several variables), the bound
  in `ε` and the backward invariance.
* `lemma_5_2_item4_paper`: **item 4**, the agreement with the graph from (E1), formula (5.7).
* `Gam_zero_eps`: **the last sentence of the lemma**: for `ε = 0` the function `Γ` depends, of the
  angles, only on `θ`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

section

variable {ι : Type*} [Fintype ι]

/-- The weak perturbation `V(α) = Σ_i ε_i f_i(α)` of equation (A). -/
def Vweak (f : ι → TrigPoly2) (ε : ι → ℂ) (α : ℂ × ℂ) : ℂ := ∑ i, ε i * (f i).evalC α

/-- `|ε| = Σ_i |ε_i|`. -/
def epsN (ε : ι → ℂ) : ℝ := ∑ i, ‖ε i‖

theorem epsN_nonneg (ε : ι → ℂ) : 0 ≤ epsN ε := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem continuous_epsN : Continuous (epsN : (ι → ℂ) → ℝ) := by
  unfold epsN
  fun_prop

/-- `C_V = Σ_i ‖f_i‖_σ`, a bound for `|V|/|ε|` on `𝕋²_σ`. -/
def CVw (f : ι → TrigPoly2) (σ : ℝ) : ℝ := ∑ i, (f i).wnorm σ

theorem CVw_nonneg (f : ι → TrigPoly2) (σ : ℝ) : 0 ≤ CVw f σ :=
  Finset.sum_nonneg fun _ _ => TrigPoly2.wnorm_nonneg _ _

theorem norm_Vweak_le (f : ι → TrigPoly2) (ε : ι → ℂ) {σ : ℝ} {α : ℂ × ℂ}
    (hα : α ∈ polyStrip σ) : ‖Vweak f ε α‖ ≤ CVw f σ * epsN ε := by
  unfold Vweak CVw epsN
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact (Two.TrigPoly2.norm_evalC_le _ hα).trans
    (Finset.single_le_sum (f := fun i => (f i).wnorm σ)
      (fun i _ => TrigPoly2.wnorm_nonneg _ _) (Finset.mem_univ i))

/-- `ϖ(t) = hz P_M(θ + t/h)` (formula (5.5)). -/
def varpi (M : TrigPoly) (h : ℝ) (z θ : ℂ) (t : ℝ) : ℂ := (h : ℂ) * z * M.primC (θ + t / h)

/-- **Solutions `(q, v)` of system (5.6)** on `(-∞, 0]` with the phases `α`. -/
structure Sol56 (M : TrigPoly) (f : ι → TrigPoly2) (h ν : ℝ) (z : ℂ) (ε : ι → ℂ) (α : ℂ × ℂ)
    (q v : ℝ → ℂ) : Prop where
  cont_q : ContinuousOn q (Iic 0)
  cont_v : ContinuousOn v (Iic 0)
  deriv_q : ∀ t < 0, HasDerivAt q (v t + varpi M h z α.2 t * Complex.sin (q t)) t
  deriv_v : ∀ t < 0, HasDerivAt v ((1 + Vweak f ε (Two.shiftA α (ν, 1 / h) t)) * Complex.sin (q t)
    - varpi M h z α.2 t * Complex.cos (q t) * (v t + varpi M h z α.2 t * Complex.sin (q t))) t

/-- `|w₊| + |w₋|` for `w_± = (q ± v)/2`. -/
def wNorm (q v : ℂ) : ℝ := ‖(q + v) / 2‖ + ‖(q - v) / 2‖

/-- **The function `Γ(q_*, α; z, ε) = v(0)`** of Lemma 5.2. -/
def Gam (M : TrigPoly) (f : ι → TrigPoly2) (h ν : ℝ) (qst : ℂ) (α : ℂ × ℂ) (z : ℂ) (ε : ι → ℂ) :
    ℂ :=
  GammaLoc (Nconc (varpi M h z α.2) fun t => Vweak f ε (Two.shiftA α (ν, 1 / h) t)) qst

/-- For `ε = 0` the function `Γ` depends, of the angles, only on `θ` (the last sentence of
Lemma 5.2). -/
theorem Gam_zero_eps (M : TrigPoly) (f : ι → TrigPoly2) (h ν : ℝ) (qst x x' θ z : ℂ) :
    Gam M f h ν qst (x, θ) z 0 = Gam M f h ν qst (x', θ) z 0 := by
  have e : ∀ α : ℂ × ℂ, Vweak f (0 : ι → ℂ) α = 0 := fun α => by simp [Vweak]
  unfold Gam
  simp only [e]

theorem hasDerivAt_varpi {M : TrigPoly} (hM : M.MeanZero) {h : ℝ} (hh : h ≠ 0) (z θ : ℂ) (t : ℝ) :
    HasDerivAt (varpi M h z θ) (z * M.evalC (θ + t / h)) t := by
  have hhc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have h1 : HasDerivAt (fun t : ℝ => θ + (t : ℂ) / h) (1 / (h : ℂ)) t :=
    ((Complex.ofRealCLM.hasDerivAt (x := t)).div_const (h : ℂ)).const_add θ
  have h2 := (hasDerivAt_primC M hM (θ + t / h)).comp t h1
  refine (h2.const_mul ((h : ℂ) * z)).congr_deriv ?_
  field_simp

theorem continuous_varpi {M : TrigPoly} (hM : M.MeanZero) (h : ℝ) (z θ : ℂ) :
    Continuous (varpi M h z θ) := by
  have := continuous_primC M hM
  unfold varpi
  fun_prop

theorem norm_varpi_le (M : TrigPoly) {h : ℝ} (hh : 0 ≤ h) {z θ : ℂ} {R₀ σ : ℝ} (hz : ‖z‖ ≤ R₀)
    (hθ : |θ.im| < σ) (t : ℝ) : ‖varpi M h z θ t‖ ≤ h * R₀ * gNorm M σ := by
  have h1 : |(θ + (t : ℂ) / h).im| < σ := by
    have : (θ + (t : ℂ) / h).im = θ.im := by simp [Complex.div_ofReal_im]
    rwa [this]
  unfold varpi
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh]
  have h2 := norm_primC_le M h1
  have h3 : 0 ≤ gNorm M σ := (norm_nonneg _).trans h2
  have h4 : 0 ≤ R₀ := (norm_nonneg _).trans hz
  gcongr

theorem continuous_Vweak (f : ι → TrigPoly2) (ε : ι → ℂ) : Continuous (Vweak f ε) := by
  unfold Vweak
  refine continuous_finsetSum _ fun i _ => ?_
  exact continuous_const.mul (Two.TrigPoly2.continuous_evalC _)

theorem continuous_shiftA (α : ℂ × ℂ) (ω : ℝ × ℝ) : Continuous (Two.shiftA α ω) := by
  unfold Two.shiftA
  fun_prop

theorem shiftA_add (α : ℂ × ℂ) (ω : ℝ × ℝ) (s t : ℝ) :
    Two.shiftA (Two.shiftA α ω s) ω t = Two.shiftA α ω (s + t) := by
  unfold Two.shiftA
  ext <;> push_cast <;> ring

theorem varpi_shift (M : TrigPoly) (h ν : ℝ) (z : ℂ) (α : ℂ × ℂ) (s t : ℝ) :
    varpi M h z (Two.shiftA α (ν, 1 / h) s).2 t = varpi M h z α.2 (s + t) := by
  unfold varpi Two.shiftA
  congr 2
  push_cast
  ring

theorem differentiable_evalC2 (g : TrigPoly2) : Differentiable ℂ g.evalC := by
  unfold Separatrix.Dynamics.TrigPoly2.evalC
  fun_prop

theorem differentiable_Vweak_shift (f : ι → TrigPoly2) (ω : ℝ × ℝ) (s : ℝ) :
    Differentiable ℂ fun p : ℂ × (ℂ × ℂ) × ℂ × (ι → ℂ) =>
      Vweak f p.2.2.2 (Two.shiftA p.2.1 ω s) := by
  unfold Vweak
  refine Differentiable.fun_sum fun i _ => Differentiable.fun_mul ?_ ?_
  · fun_prop
  · refine (differentiable_evalC2 (f i)).comp ?_
    unfold Two.shiftA
    fun_prop

set_option linter.unusedFintypeInType false in
theorem differentiable_varpi_param {M : TrigPoly} (hM : M.MeanZero) (h s : ℝ) :
    Differentiable ℂ fun p : ℂ × (ℂ × ℂ) × ℂ × (ι → ℂ) => varpi M h p.2.2.1 p.2.1.2 s := by
  have h1 : Differentiable ℂ M.primC := fun θ => (hasDerivAt_primC M hM θ).differentiableAt
  unfold varpi
  refine Differentiable.fun_mul (by fun_prop) (h1.comp ?_)
  fun_prop

/-- A solution of system (5.6) in the variables `w_±` solves the integral equations (5.8). -/
theorem Sol56.localEq {M : TrigPoly} (hM : M.MeanZero) {f : ι → TrigPoly2} {h ν : ℝ} (hh : h ≠ 0)
    {z : ℂ} {ε : ι → ℂ} {α : ℂ × ℂ} {q v : ℝ → ℂ} (H : Sol56 M f h ν z ε α q v) {ϖ₀ v₀ r : ℝ}
    (hr0 : 0 < r) (hr : r ≤ 1) (hϖ : ∀ s, ‖varpi M h z α.2 s‖ ≤ ϖ₀)
    (hV : ∀ s, ‖Vweak f ε (Two.shiftA α (ν, 1 / h) s)‖ ≤ v₀) (hϖ₀ : ϖ₀ ≤ 1 / 2)
    (hb : ∀ t ≤ 0, wNorm (q t) (v t) ≤ r * Real.exp (t / 2)) :
    ∃ w : ℝ → C2, (∀ t, qOf (w t) = q t ∧ vOf (w t) = v t) ∧ ContinuousOn w (Iic 0) ∧
      (∀ t ≤ 0, ‖w t‖ ≤ r * Real.exp (t / 2)) ∧
      ∀ t ≤ 0, LocalEq (Nconc (varpi M h z α.2)
        fun t => Vweak f ε (Two.shiftA α (ν, 1 / h) t)) (q 0) w t := by
  have hϖc := continuous_varpi hM h z α.2
  have hVc : Continuous fun t => Vweak f ε (Two.shiftA α (ν, 1 / h) t) :=
    (continuous_Vweak f ε).comp (continuous_shiftA α _)
  obtain ⟨p, hp⟩ : ∃ p : ℝ → ℂ, p = fun t => v t + varpi M h z α.2 t * Complex.sin (q t) :=
    ⟨_, rfl⟩
  have hv : ∀ t, p t - varpi M h z α.2 t * Complex.sin (q t) = v t := fun t => by
    rw [hp]
    ring
  have hN := localHypR_Nconc hϖc hVc hϖ hV hr hϖ₀
  have hwc : ContinuousOn (wQP q p (varpi M h z α.2)) (Iic 0) := by
    have h1 : (fun s => p s - varpi M h z α.2 s * Complex.sin (q s)) = v := funext hv
    have h2 : ContinuousOn (fun s => p s - varpi M h z α.2 s * Complex.sin (q s)) (Iic 0) := by
      rw [h1]
      exact H.cont_v
    exact (WithLp.prod_continuous_toLp _ _ _).comp_continuousOn
      (((H.cont_q.add h2).div_const 2).prodMk ((H.cont_q.sub h2).div_const 2))
  have hwb : ∀ t ≤ 0, ‖wQP q p (varpi M h z α.2) t‖ ≤ r * Real.exp (t / 2) := fun t ht => by
    rw [norm_C2]
    simp only [wQP, WithLp.toLp_fst, WithLp.toLp_snd, hv]
    exact hb t ht
  have hd : ∀ t < 0, HasDerivAt (fun t => (wQP q p (varpi M h z α.2) t).snd)
      (-(wQP q p (varpi M h z α.2) t).snd + (Nconc (varpi M h z α.2)
        (fun t => Vweak f ε (Two.shiftA α (ν, 1 / h) t)) t (wQP q p (varpi M h z α.2) t)).snd) t ∧
      HasDerivAt (fun t => (wQP q p (varpi M h z α.2) t).fst)
      ((wQP q p (varpi M h z α.2) t).fst + (Nconc (varpi M h z α.2)
        (fun t => Vweak f ε (Two.shiftA α (ν, 1 / h) t)) t
          (wQP q p (varpi M h z α.2) t)).fst) t := by
    intro t ht
    have h1 := H.deriv_q t ht
    have h2 := H.deriv_v t ht
    have h3 := hasDerivAt_varpi hM hh z α.2 t
    refine hasDerivAt_wQP (m := fun t => z * M.evalC (α.2 + t / h)) ?_ ?_ h3
    · rw [hp]
      exact h1
    · have h4 := (Complex.hasDerivAt_sin (q t)).comp t h1
      have h5 := h2.add (h3.mul h4)
      rw [hp]
      refine h5.congr_deriv ?_
      simp only [Function.comp_apply]
      ring
  have hloc := localEq_of_hasDerivAt hr0 hN hwc hwb hd
  have h0 : (wQP q p (varpi M h z α.2) 0).fst + (wQP q p (varpi M h z α.2) 0).snd = q 0 :=
    qOf_wQP q p _ 0
  rw [h0] at hloc
  exact ⟨_, fun t => ⟨qOf_wQP q p _ t, by rw [vOf_wQP, hv]⟩, hwc, hwb, hloc⟩

/-- **Lemma 5.2, items 1–3**: for every background `M` with zero mean, a finite collection of weak
terms `f_i`, `R₀ > 0` and `σ` there are `q₁ ∈ (0, 1/2]` (one can take
`q₁ = 1/20`), `e₁, h₃ > 0` and `C₂` such that for
`0 < h < h₃` and every `ν`:
* `Γ` is analytic in `(q_*, α, z, ε)` for `|q_*| < q₁`, `α ∈ 𝕋²_σ`, `|z| < R₀`, `|ε| < e₁`;
and for `|z| ≤ R₀`, `|ε| ≤ e₁`, `α ∈ 𝕋²_σ`, `|q_*| ≤ q₁`:
* system (5.6) has a solution on `(-∞, 0]` with `q(0) = q_*`, `v(0) = Γ` and
  `‖w‖_* ≤ (3/2)|q_*|`, `|q| + |v| ≤ 3|q_*|e^{t/2}`, unique among the solutions with
  `‖w‖_* ≤ 2q₁`;
* if `|q_*| ≤ q₁/2`, then `v(t) = Γ(q(t), α + ωt; z, ε)` for all `t ≤ 0`;
* `|Γ(q_*, α; z, ε) - Γ(q_*, α; z, 0)| ≤ C₂ |ε| |q_*|`. -/
theorem lemma_5_2 {M : TrigPoly} (hM : M.MeanZero) (f : ι → TrigPoly2) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (σ : ℝ) :
    ∃ q₁ e₁ h₃ C₂ : ℝ, q₁ = 1 / 20 ∧ 0 < e₁ ∧ 0 < h₃ ∧ 0 ≤ C₂ ∧
      ∀ h : ℝ, 0 < h → h < h₃ → ∀ ν : ℝ,
        AnalyticOnNhd ℂ (fun p : ℂ × (ℂ × ℂ) × ℂ × (ι → ℂ) =>
            Gam M f h ν p.1 p.2.1 p.2.2.1 p.2.2.2)
          {p | ‖p.1‖ < q₁ ∧ p.2.1 ∈ polyStrip σ ∧ ‖p.2.2.1‖ < R₀ ∧ epsN p.2.2.2 < e₁} ∧
        ∀ z : ℂ, ‖z‖ ≤ R₀ → ∀ ε : ι → ℂ, epsN ε ≤ e₁ → ∀ α ∈ polyStrip σ, ∀ qst : ℂ, ‖qst‖ ≤ q₁ →
          (∃ q v : ℝ → ℂ, Sol56 M f h ν z ε α q v ∧ q 0 = qst ∧ v 0 = Gam M f h ν qst α z ε ∧
            (∀ t ≤ 0, wNorm (q t) (v t) ≤ 3 / 2 * ‖qst‖ * Real.exp (t / 2)) ∧
            (∀ t ≤ 0, ‖q t‖ + ‖v t‖ ≤ 3 * ‖qst‖ * Real.exp (t / 2)) ∧
            (∀ q' v' : ℝ → ℂ, Sol56 M f h ν z ε α q' v' → q' 0 = qst →
              (∀ t ≤ 0, wNorm (q' t) (v' t) ≤ 2 * q₁ * Real.exp (t / 2)) →
                ∀ t ≤ 0, q' t = q t ∧ v' t = v t) ∧
            (‖qst‖ ≤ q₁ / 2 → ∀ t ≤ 0,
              v t = Gam M f h ν (q t) (Two.shiftA α (ν, 1 / h) t) z ε)) ∧
          ‖Gam M f h ν qst α z ε - Gam M f h ν qst α z 0‖ ≤ C₂ * epsN ε * ‖qst‖ := by
  have hg0 : 0 ≤ gNorm M σ := gNorm_nonneg M σ
  have hC0 : 0 ≤ CVw f σ := CVw_nonneg f σ
  obtain ⟨e₁, he₁⟩ : ∃ x : ℝ, x = 1 / (200 * (CVw f σ + 1)) := ⟨_, rfl⟩
  obtain ⟨h₃, hh₃⟩ : ∃ x : ℝ, x = 1 / (450 * (R₀ * gNorm M σ + 1)) := ⟨_, rfl⟩
  have he0 : 0 < e₁ := by rw [he₁]; positivity
  have hh0 : 0 < h₃ := by rw [hh₃]; positivity
  have hCe : CVw f σ * e₁ ≤ 1 / 200 := by
    rw [he₁]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  refine ⟨1 / 20, e₁, h₃, 9 / 2 * CVw f σ, rfl, he0, hh0, by positivity,
    fun h hh hlt ν => ?_⟩
  have hϖ0 : h * R₀ * gNorm M σ ≤ 1 / 450 := by
    have h1 : h * (R₀ * gNorm M σ + 1) ≤ 1 / 450 := by
      have h2 := mul_le_mul_of_nonneg_right hlt.le
        (by positivity : (0 : ℝ) ≤ R₀ * gNorm M σ + 1)
      refine h2.trans (le_of_eq ?_)
      rw [hh₃]
      field_simp
    nlinarith
  have hsmall : 2 * (1 / 10 : ℝ) ^ 2 + 2 * (1 / 200) + 9 * (h * R₀ * gNorm M σ) ≤ 1 / 20 := by
    linarith
  have hVc : ∀ (ε : ι → ℂ) (α : ℂ × ℂ),
      Continuous fun t => Vweak f ε (Two.shiftA α (ν, 1 / h) t) := fun ε α =>
    (continuous_Vweak f ε).comp (continuous_shiftA α _)
  have hVb : ∀ ε : ι → ℂ, epsN ε ≤ e₁ → ∀ α ∈ polyStrip σ, ∀ t,
      ‖Vweak f ε (Two.shiftA α (ν, 1 / h) t)‖ ≤ 1 / 200 := fun ε hε α hα t =>
    (norm_Vweak_le f ε (Two.shiftA_mem hα _ t)).trans
      ((mul_le_mul_of_nonneg_left hε hC0).trans hCe)
  refine ⟨?_, fun z hz ε hε α hα qst hq => ⟨?_, ?_⟩⟩
  · -- the analyticity
    obtain ⟨D, hD⟩ : ∃ D : Set (ℂ × (ℂ × ℂ) × ℂ × (ι → ℂ)), D
      = {p | ‖p.1‖ < 1 / 20 ∧ p.2.1 ∈ polyStrip σ ∧ ‖p.2.2.1‖ < R₀ ∧ epsN p.2.2.2 < e₁} :=
      ⟨_, rfl⟩
    have hO : IsOpen D := by
      have h1 : IsOpen {p : ℂ × (ℂ × ℂ) × ℂ × (ι → ℂ) | ‖p.1‖ < 1 / 20} :=
        isOpen_lt (by fun_prop) continuous_const
      have h2 : IsOpen {p : ℂ × (ℂ × ℂ) × ℂ × (ι → ℂ) | p.2.1 ∈ polyStrip σ} :=
        (isOpen_polyStrip σ).preimage (by fun_prop :
          Continuous fun p : ℂ × (ℂ × ℂ) × ℂ × (ι → ℂ) => p.2.1)
      have h3 : IsOpen {p : ℂ × (ℂ × ℂ) × ℂ × (ι → ℂ) | ‖p.2.2.1‖ < R₀} :=
        isOpen_lt (by fun_prop) continuous_const
      have h4 : IsOpen {p : ℂ × (ℂ × ℂ) × ℂ × (ι → ℂ) | epsN p.2.2.2 < e₁} :=
        isOpen_lt (continuous_epsN.comp (by fun_prop)) continuous_const
      rw [hD]
      exact h1.inter (h2.inter (h3.inter h4))
    have hmem : ∀ p ∈ D, ‖p.1‖ < 1 / 20 ∧ p.2.1 ∈ polyStrip σ ∧ ‖p.2.2.1‖ < R₀ ∧
        epsN p.2.2.2 < e₁ := fun p hp => by rwa [hD] at hp
    obtain ⟨hc, hl⟩ := lemma_5_2_item2 (D := D) hO (r := 1 / 10) (ϖ₀ := h * R₀ * gNorm M σ)
      (v₀ := 1 / 200) (ϖ := fun p => varpi M h p.2.2.1 p.2.1.2)
      (Vf := fun p t => Vweak f p.2.2.2 (Two.shiftA p.2.1 (ν, 1 / h) t)) (qst := fun p => p.1)
      (by norm_num) (by norm_num) (fun p _ => continuous_varpi hM h _ _) (fun p _ => hVc _ _)
      (fun p hp => norm_varpi_le M hh.le (hmem p hp).2.2.1.le (hmem p hp).2.1.2)
      (fun p hp => hVb _ (hmem p hp).2.2.2.le _ (hmem p hp).2.1) (by linarith) hsmall
      (fun p hp => by linarith [(hmem p hp).1])
      (fun s _ => (differentiable_varpi_param hM h s).differentiableOn)
      (fun s _ => (differentiable_Vweak_shift f _ s).differentiableOn)
      (Differentiable.differentiableOn (by fun_prop))
    rw [← hD]
    refine osgood_lines hO hc fun x hx v => ?_
    have hO2 : IsOpen {ζ : ℂ | x + ζ • v ∈ D} :=
      hO.preimage (by fun_prop : Continuous fun ζ : ℂ => x + ζ • v)
    exact (hl x v).differentiableAt (hO2.mem_nhds (by simpa using hx))
  · have hϖb := norm_varpi_le M hh.le hz hα.2
    have hq2 : ‖qst‖ ≤ (1 / 10 : ℝ) / 2 := by linarith
    obtain ⟨hwc, hwb, hweq, huniq⟩ := lemma_5_2_item1_canonical (r := 1 / 10) (by norm_num)
      (by norm_num) (continuous_varpi hM h z α.2) (hVc ε α) hϖb (hVb ε hε α hα) (by linarith)
      hsmall hq2
    have hode := fun t (ht : t < 0) => locSol_pendulum (r := 1 / 10) (by norm_num) (by norm_num)
      (continuous_varpi hM h z α.2) (hVc ε α) hϖb (hVb ε hε α hα) (by linarith) hsmall hq2
      (hasDerivAt_varpi hM hh.ne' z α.2) ht
    have hG : Gam M f h ν qst α z ε = vOf (locSol (Nconc (varpi M h z α.2)
      fun t => Vweak f ε (Two.shiftA α (ν, 1 / h) t)) qst 0) := rfl
    have hinv := fun (hq4 : ‖qst‖ ≤ (1 / 10 : ℝ) / 4) (t : ℝ) (ht : t ≤ 0) =>
      lemma_5_2_item3_Gamma (A := {α : ℂ × ℂ // α ∈ polyStrip σ}) (r := 1 / 10)
        (N := fun α => Nconc (varpi M h z α.val.2)
          fun t => Vweak f ε (Two.shiftA α.val (ν, 1 / h) t)) (by norm_num)
        (fun α => localHypR_Nconc (continuous_varpi hM h z _) (hVc ε _)
          (norm_varpi_le M hh.le hz α.property.2) (hVb ε hε _ α.property) (by norm_num)
          (by linarith)) hsmall
        (τ := fun t₀ α => ⟨Two.shiftA α.val (ν, 1 / h) t₀, Two.shiftA_mem α.property _ _⟩)
        (fun α t₀ s x => by
          simp only [Nconc, NqC, NvC, varpi_shift, shiftA_add]) (α := ⟨α, hα⟩) hq4 ht
    obtain ⟨w, hw⟩ : ∃ w, w = locSol (Nconc (varpi M h z α.2)
      fun t => Vweak f ε (Two.shiftA α (ν, 1 / h) t)) qst := ⟨_, rfl⟩
    simp only at hinv
    rw [← hw] at hwc hwb hweq huniq hode hG hinv
    have hqc : ContinuousOn (fun t => qOf (w t)) (Iic 0) :=
      ((WithLp.continuous_fst _ _ _).comp_continuousOn hwc).add
        ((WithLp.continuous_snd _ _ _).comp_continuousOn hwc)
    have hvc : ContinuousOn (fun t => vOf (w t)) (Iic 0) :=
      ((WithLp.continuous_fst _ _ _).comp_continuousOn hwc).sub
        ((WithLp.continuous_snd _ _ _).comp_continuousOn hwc)
    refine ⟨fun t => qOf (w t), fun t => vOf (w t), ⟨hqc, hvc, fun t ht => (hode t ht).1,
      fun t ht => ?_⟩, localEq_q0 (hweq 0 le_rfl), hG.symm, fun t ht => ?_, fun t ht => ?_,
      fun q' v' H hq0 hb => ?_, fun hq4 t ht => hinv (by linarith) t ht⟩
    · obtain ⟨h1, h2⟩ := hode t ht
      have h3 := hasDerivAt_varpi hM hh.ne' z α.2 t
      have h4 := (Complex.hasDerivAt_sin (qOf (w t))).comp t h1
      have h5 := h2.sub (h3.mul h4)
      refine (h5.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
      · simp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply]
        ring
      · simp only [Function.comp_apply]
        ring
    · have h1 : wNorm (qOf (w t)) (vOf (w t)) = ‖w t‖ := by
        rw [norm_C2]
        unfold wNorm qOf vOf
        congr 2 <;> ring
      rw [h1]
      exact hwb t ht
    · have h1 := norm_qOf_le (w t)
      have h2 := norm_vOf_le (w t)
      have h3 := hwb t ht
      calc ‖qOf (w t)‖ + ‖vOf (w t)‖ ≤ 2 * (3 / 2 * ‖qst‖ * Real.exp (t / 2)) := by linarith
        _ = _ := by ring
    · obtain ⟨w', hw', hw'c, hw'b, hw'eq⟩ := H.localEq hM hh.ne' (r := 1 / 10) (by norm_num)
        (by norm_num) hϖb (hVb ε hε α hα) (by linarith) (fun t ht => (hb t ht).trans (le_of_eq
          (by norm_num)))
      rw [hq0] at hw'eq
      intro t ht
      have h1 := huniq w' hw'c hw'b hw'eq t ht
      obtain ⟨h2, h3⟩ := hw' t
      rw [← h2, ← h3, h1]
      exact ⟨rfl, rfl⟩
  · -- the bound in `ε`
    have h0 : epsN (0 : ι → ℂ) ≤ e₁ := by
      have : epsN (0 : ι → ℂ) = 0 := by simp [epsN]
      rw [this]
      exact he0.le
    have h1 := lemma_5_2_item2_eps (r := 1 / 10) (dv := CVw f σ * epsN ε) (by norm_num)
      (by norm_num) (continuous_varpi hM h z α.2) (hVc ε α) (hVc 0 α)
      (norm_varpi_le M hh.le hz hα.2) (hVb ε hε α hα) (hVb 0 h0 α hα) (by linarith) hsmall
      (qst := qst) (by linarith) (fun s _ => by
        have h2 : Vweak f (0 : ι → ℂ) (Two.shiftA α (ν, 1 / h) s) = 0 := by simp [Vweak]
        rw [h2, sub_zero]
        exact norm_Vweak_le f ε (Two.shiftA_mem hα _ s))
    refine h1.trans (le_of_eq ?_)
    ring

/-- **Lemma 5.2, item 4 (formula (5.7))**: for `ε = 0`, `Re u ≤ -ϱ₁'`, where `ϱ₁' ≥ ϱ₁` depends only
on `ϱ₁` and `q₁ = 1/20`, one has `|q⁰(u)| ≤ q₁/4`, and the graph of the solution of (E1) is the
graph of `Γ`: `ψ₀(u)(1 + E^u(u, θ)) = Γ(q⁰(u), θ; z, 0) + hz P_M(θ) sin q⁰(u)`. -/
theorem lemma_5_2_item4_paper {M : TrigPoly} (hM : M.MeanZero) (f : ι → TrigPoly2) {R₀ σ ϱ₁ ϱ₂ : ℝ}
    (hR₀ : 0 < R₀) (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (hϱ : ϱ₁ < ϱ₂) :
    ϱ₁ ≤ rho1' ϱ₁ (1 / 10) ∧ ∃ h₃ : ℝ, 0 < h₃ ∧ ∀ h : ℝ, 0 < h → h < h₃ → ∀ ν : ℝ, ∀ z : ℂ,
      ‖z‖ ≤ R₀ → ∀ α ∈ polyStrip σ, ∀ u : ℂ, u.re ≤ -rho1' ϱ₁ (1 / 10) →
        ‖q0C u‖ ≤ 1 / 20 / 4 ∧
          psi0 u * (1 + Eu (TSol M h) u α.2 z)
            = Gam M f h ν (q0C u) α z 0 + (h : ℂ) * z * M.primC α.2 * Complex.sin (q0C u) := by
  have hg0 : 0 ≤ gNorm M σ := gNorm_nonneg M σ
  obtain ⟨h₁, hh₁, hmain⟩ := lemma_5_2_item4_TSol hR₀ hM hσ hϱ₁ hϱ
  have hρ : ϱ₁ + 1 ≤ rho1' ϱ₁ (1 / 10) := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨by linarith,
    min h₁ (1 / (450 * (R₀ * gNorm M σ + 1))), by positivity,
    fun h hh hlt ν z hz α hα u hu => ?_⟩
  rw [lt_min_iff] at hlt
  have hϖ0 : h * R₀ * gNorm M σ ≤ 1 / 450 := by
    have h1 : h * (R₀ * gNorm M σ + 1) ≤ 1 / 450 := by
      have h2 := mul_le_mul_of_nonneg_right hlt.2.le
        (by positivity : (0 : ℝ) ≤ R₀ * gNorm M σ + 1)
      refine h2.trans (le_of_eq ?_)
      field_simp
    nlinarith
  obtain ⟨h2, h3⟩ := hmain h hh hlt.1 (1 / 10) (gNorm M σ) (by norm_num) (by norm_num)
    (fun θ hθ => norm_primC_le M hθ) (by linarith) (by linarith) z hz α.2 hα.2 u hu
  refine ⟨by linarith, ?_⟩
  rw [h3]
  have h4 : (fun t : ℝ => Vweak f (0 : ι → ℂ) (Two.shiftA α (ν, 1 / h) t)) = fun _ => 0 := by
    funext t
    simp [Vweak]
  unfold Gam
  rw [h4]
  rfl

end

end Separatrix.Dynamics
