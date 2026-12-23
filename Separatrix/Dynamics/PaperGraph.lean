module

public import Separatrix.Dynamics.PaperLemma52
public import Separatrix.Dynamics.TwoLabel
public import Separatrix.Dynamics.TwoAmp

/-!
# The solution of (6.4) for a background and a finite collection of weak terms

Sections 5.3 and 6.1. Equation (A) with `K = 1 + zM(θ) + Σ_i ε_i f_i(α)`.

* `cW`, `KzV`: the Fourier coefficients of `K - 1` and the function `K`; `FW`: the solution `F` of
  the Hamilton–Jacobi equation (6.4).
* `exists_solW`: `F` on `D_ρ` for `K₀(h + r) ≤ ρ ≤ 1`, `|ε| ≤ r`, its Lipschitz dependence on `ε`
  and its holomorphy in a parameter.
* `Efun_zero_eq_TSol`: for `ε = 0` this is the solution of (E1).
* `graph_far_eq_Gam`: for `Re u ≤ -ϱ₁'` **the graph of `F` is the local manifold** of Lemma 5.2.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real NNReal

section

variable {ι : Type*} [Fintype ι]

/-- The Fourier coefficients of `zM(θ) + Σ_i ε_i f_i(α)`. -/
def cW (M : TrigPoly) (f : ι → TrigPoly2) (z : ℂ) (ε : ι → ℂ) (k : ℤ × ℤ) : ℂ :=
  (if k.1 = 0 then z * M.coeff k.2 else 0) + ∑ i, ε i * ((f i).coeff k : ℂ)

/-- `K(α) = 1 + zM(θ) + Σ_i ε_i f_i(α)` (formula (2.7)). -/
def KzV (M : TrigPoly) (f : ι → TrigPoly2) (z : ℂ) (ε : ι → ℂ) (α : ℂ × ℂ) : ℂ :=
  1 + z * M.evalC α.2 + Vweak f ε α

/-- The majorant of the weak part. -/
def bW (f : ι → TrigPoly2) (k : ℤ × ℤ) : ℝ := ∑ i, |(f i).coeff k|

theorem bW_nonneg (f : ι → TrigPoly2) (k : ℤ × ℤ) : 0 ≤ bW f k :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem summable_bW (f : ι → TrigPoly2) : Summable fun k => Two.wtS 1 k * bW f k := by
  have h1 : (fun k => Two.wtS 1 k * bW f k) = fun k => ∑ i, Two.wtS 1 k * Two.bf (f i) 1 k := by
    funext k
    unfold bW Two.bf
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_mul]
  rw [h1]
  exact summable_sum fun i _ => Two.summable_bf (f i) 1 1

theorem profBd_cW (M : TrigPoly) (f : ι → TrigPoly2) {z : ℂ} {ε : ι → ℂ} {R₀ r : ℝ}
    (hz : ‖z‖ ≤ R₀) (hε : epsN ε ≤ r) : Two.ProfBd M R₀ (bW f) r (cW M f z ε) := by
  intro k
  unfold cW Two.aM
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · split_ifs
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)
    · rw [norm_zero]
  · have h1 : ‖∑ i, ε i * ((f i).coeff k : ℂ)‖ ≤ epsN ε * bW f k := by
      unfold epsN
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact Finset.single_le_sum (f := fun i => |(f i).coeff k|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)
    exact h1.trans (mul_le_mul_of_nonneg_right hε (bW_nonneg f k))

theorem hasSum_evalC2 (g : TrigPoly2) (α : ℂ × ℂ) :
    HasSum (fun k : ℤ × ℤ => (g.coeff k : ℂ) * Two.eK k α) (g.evalC α) := by
  have h3 : g.evalC α = ∑ k ∈ Finset.Icc (-(g.deg : ℤ)) g.deg ×ˢ
      Finset.Icc (-(g.deg : ℤ)) g.deg, (g.coeff k : ℂ) * Two.eK k α := by
    rw [Finset.sum_product]
    unfold Separatrix.Dynamics.TrigPoly2.evalC
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ℓ _ => ?_
    unfold Two.eK
    ring
  rw [h3]
  refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
  rw [Two.coeff2_support g k hk]
  simp

theorem hasSum_evalC1 (M : TrigPoly) (z : ℂ) (α : ℂ × ℂ) :
    HasSum (fun k : ℤ × ℤ => (if k.1 = 0 then z * (M.coeff k.2 : ℂ) else 0) * Two.eK k α)
      (z * M.evalC α.2) := by
  have h2 : z * M.evalC α.2 = ∑ k ∈ {(0 : ℤ)} ×ˢ Finset.Icc (-(M.deg : ℤ)) M.deg,
      (if k.1 = 0 then z * (M.coeff k.2 : ℂ) else 0) * Two.eK k α := by
    rw [Finset.sum_product, Finset.sum_singleton]
    unfold Separatrix.Borel.TrigPoly.evalC
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    change _ = z * (M.coeff ℓ : ℂ) * Two.eK (0, ℓ) α
    have e : Two.eK (0, ℓ) α = cexp (ℓ * α.2 * I) := by
      unfold Two.eK
      congr 1
      push_cast
      ring
    rw [e]
    ring
  rw [h2]
  refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
  split_ifs with h
  · have h3 : k.2 ∉ Finset.Icc (-(M.deg : ℤ)) M.deg := fun h2 =>
      hk (Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr h, h2⟩)
    rw [coeff_support M _ h3]
    simp
  · simp

/-- `1 + Σ_k c_k e^{ik·α} = K(α)`. -/
theorem Kc_cW (M : TrigPoly) (f : ι → TrigPoly2) (z : ℂ) (ε : ι → ℂ) :
    Two.Kc (cW M f z ε) = KzV M f z ε := by
  funext α
  have h1 := hasSum_evalC1 M z α
  have h2 : HasSum (fun k : ℤ × ℤ => ∑ i, ε i * ((f i).coeff k * Two.eK k α))
      (∑ i, ε i * (f i).evalC α) :=
    hasSum_sum fun i _ => (hasSum_evalC2 (f i) α).mul_left (ε i)
  have h3 := (h1.add h2).tsum_eq
  unfold Two.Kc KzV Vweak
  rw [add_assoc, ← h3]
  congr 1
  refine tsum_congr fun k => ?_
  unfold cW
  rw [add_mul, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The solution `F` of the Hamilton–Jacobi equation (6.4)** for `K = 1 + zM + Σ_i ε_i f_i`. -/
def FW (M : TrigPoly) (f : ι → TrigPoly2) (h ν : ℝ) (z : ℂ) (ε : ι → ℂ) : ℂ × ℂ × ℂ → ℂ :=
  Two.TF (cW M f z ε) (ν, 1 / h)

theorem epsN_smul (c : ℂ) (ε : ι → ℂ) : epsN (c • ε) = ‖c‖ * epsN ε := by
  unfold epsN
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, norm_mul]

theorem epsN_eq_zero {ε : ι → ℂ} (h : epsN ε = 0) : ε = 0 := by
  funext i
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => norm_nonneg (ε i)).mp h i
    (Finset.mem_univ i)
  exact norm_eq_zero.mp h1

/-- **The solution on `D_ρ`** for `|z| ≤ R₀`, `|ε| ≤ r`, `K₀(h + r) ≤ ρ ≤ 1`, uniformly in `ν`:
* `F` solves (6.4), is analytic in `(u, α)`, and `|∂_u F - ψ₀²| ≤ C(h + r) m(u)`,
  `|F - 4 tanh u| ≤ C m(u)`;
* `|E(0) - E(ε)| ≤ 8C|ε|(1 + |tanh u|)` if `h ≤ r`;
* `F` and `∂_u F` are holomorphic in a parameter on which `z`, `ε` depend holomorphically. -/
theorem exists_solW {M : TrigPoly} (hM : M.MeanZero) (f : ι → TrigPoly2) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    ∃ K₀ C : ℝ, 1 ≤ K₀ ∧ 0 < C ∧ ∀ ρ h r : ℝ, 0 < h → h ≤ 1 → 0 < ρ → ρ ≤ 1 → 0 ≤ r →
      K₀ * (h + r) ≤ ρ → ∀ ν : ℝ,
        (∀ z : ℂ, ‖z‖ ≤ R₀ → ∀ ε : ι → ℂ, epsN ε ≤ r →
          Two.IsSol (KzV M f z ε) (ν, 1 / h) (Two.Drho ρ) 1 (C * (h + r)) C (FW M f h ν z ε)) ∧
        (h ≤ r → ∀ z : ℂ, ‖z‖ ≤ R₀ → ∀ ε : ι → ℂ, epsN ε ≤ r →
          ∀ p ∈ Two.Drho ρ ×ˢ polyStrip 1, ‖Two.Efun (FW M f h ν z 0) p
            - Two.Efun (FW M f h ν z ε) p‖ ≤ (1 + ‖Complex.tanh p.1‖) * (8 * C * epsN ε)) ∧
        ∀ Z : Set ℂ, IsOpen Z → ∀ (z : ℂ → ℂ) (ε : ℂ → ι → ℂ), DifferentiableOn ℂ z Z →
          (∀ i, DifferentiableOn ℂ (fun ζ => ε ζ i) Z) → (∀ ζ ∈ Z, ‖z ζ‖ ≤ R₀ ∧ epsN (ε ζ) ≤ r) →
            ∀ p ∈ Two.Drho ρ ×ˢ polyStrip 1,
              DifferentiableOn ℂ (fun ζ => FW M f h ν (z ζ) (ε ζ) p) Z ∧
              DifferentiableOn ℂ (fun ζ => dirD (1, 0, 0) (FW M f h ν (z ζ) (ε ζ)) p) Z := by
  obtain ⟨K₀, C, hK₀, hC, hsol⟩ := Two.exists_gen_sol hM (bW_nonneg f) (summable_bW f) hR₀
  refine ⟨K₀, C, hK₀, hC, fun ρ h r hh hh1 hρ hρ1 hr hsm ν => ?_⟩
  have e : ρ / h * h = ρ := div_mul_cancel₀ ρ hh.ne'
  obtain ⟨S, S', hnS, hnS', hone, hpar⟩ := hsol (ρ / h) h r hh hh1 (by rw [e]; exact hρ)
    (by rw [e]; exact hρ1) hr (by rw [e]; exact hsm) ν
  rw [Two.Drho_eq, e] at hone hpar
  have hprof : ∀ z : ℂ, ‖z‖ ≤ R₀ → ∀ ε : ι → ℂ, epsN ε ≤ r →
      Two.ProfBd M R₀ (bW f) r (cW M f z ε) := fun z hz ε hε => profBd_cW M f hz hε
  have hd : ∀ (Z : Set ℂ) (z : ℂ → ℂ) (ε : ℂ → ι → ℂ), DifferentiableOn ℂ z Z →
      (∀ i, DifferentiableOn ℂ (fun ζ => ε ζ i) Z) → ∀ k,
        DifferentiableOn ℂ (fun ζ => cW M f (z ζ) (ε ζ) k) Z := by
    intro Z z ε hz hε k
    unfold cW
    refine DifferentiableOn.fun_add ?_ (DifferentiableOn.fun_sum fun i _ => (hε i).mul_const _)
    split_ifs
    · exact hz.mul_const _
    · exact differentiableOn_const _
  refine ⟨fun z hz ε hε => ?_, fun hhr z hz ε hε p hp => ?_, fun Z hZ z ε hzd hεd hb p hp => ?_⟩
  · -- the solution
    obtain ⟨-, hIs, -⟩ := hone _ (hprof z hz ε hε)
    rw [Kc_cW] at hIs
    exact ⟨hIs.analytic, hIs.hj, fun p hp => (hIs.bound_w p hp).trans
      (mul_le_mul_of_nonneg_left hnS (Two.mWeight_nonneg _)), fun p hp => (hIs.bound_T p hp).trans
      (mul_le_mul_of_nonneg_left hnS' (Two.mWeight_nonneg _))⟩
  · -- the Lipschitz dependence on `ε`
    have hψ := Two.psi0_ne_zero_Drho hρ.le hp.1
    have h0r : epsN (0 : ι → ℂ) ≤ r := by simpa [epsN] using hr
    obtain ⟨H0, -, hw0⟩ := hone _ (hprof z hz 0 h0r)
    obtain ⟨Hε, -, hwε⟩ := hone _ (hprof z hz ε hε)
    have hE : Two.Efun (FW M f h ν z 0) p - Two.Efun (FW M f h ν z ε) p
        = (Two.wF (cW M f z 0) (ν, 1 / h) p - Two.wF (cW M f z ε) (ν, 1 / h) p)
          / psi0 p.1 ^ 2 := by
      unfold Two.Efun FW
      rw [hw0 p hp, hwε p hp]
      ring
    have hmain : ‖Two.wF (cW M f z 0) (ν, 1 / h) p - Two.wF (cW M f z ε) (ν, 1 / h) p‖
        ≤ mWeight p.1 * (8 * C * epsN ε) := by
      have hm := Two.mWeight_nonneg p.1
      rcases lt_or_ge (2 * epsN ε) r with hlt | hge
      · -- Schwarz's lemma for the modes on the disc of radius `r/|ε|`
        rcases eq_or_lt_of_le (epsN_nonneg ε) with h0 | hpos
        · rw [epsN_eq_zero h0.symm, sub_self, norm_zero]
          have : epsN (0 : ι → ℂ) = 0 := by simp [epsN]
          rw [this, mul_zero, mul_zero]
        obtain ⟨e₂, he₂⟩ : ∃ x : ℝ, x = r / epsN ε := ⟨_, rfl⟩
        have he0 : 2 < e₂ := by rwa [he₂, lt_div_iff₀ hpos]
        have hfam : ∀ ζ : ℂ, ‖ζ‖ ≤ e₂ → epsN (ζ • ε) ≤ r := fun ζ hζ => by
          rw [epsN_smul]
          calc ‖ζ‖ * epsN ε ≤ e₂ * epsN ε := by gcongr
            _ = r := by rw [he₂]; field_simp
        have h1 := (Two.summable_modes H0.Ss H0.bW hp.1 hp.2).1.of_norm
        have h2 := (Two.summable_modes Hε.Ss Hε.bW hp.1 hp.2).1.of_norm
        have e3 : Two.wF (cW M f z 0) (ν, 1 / h) p - Two.wF (cW M f z ε) (ν, 1 / h) p
            = -∑' k, (Two.WT (cW M f z ε) (ν, 1 / h) k p.1
              - Two.WT (cW M f z 0) (ν, 1 / h) k p.1) * Two.eK k p.2 := by
          unfold Two.wF
          rw [add_sub_add_left_eq_sub, ← h1.tsum_sub h2, ← tsum_neg]
          exact tsum_congr fun k => by ring
        have hdiff : ∀ k, ∀ u ∈ Two.Drho ρ, ‖Two.WT (cW M f z ε) (ν, 1 / h) k u
            - Two.WT (cW M f z 0) (ν, 1 / h) k u‖ ≤ mWeight u * (2 / e₂ * S k) := by
          intro k u hu
          have h4 := Two.norm_sub_zero_le
            (f := fun ζ : ℂ => Two.WT (cW M f z (ζ • ε)) (ν, 1 / h) k u) (r := e₂)
            (M := mWeight u * S k) (by linarith)
            (hpar (ball 0 e₂) isOpen_ball (fun ζ => cW M f z (ζ • ε))
              (fun ζ hζ => hprof z hz _ (hfam ζ (mem_ball_zero_iff.mp hζ).le))
              (hd _ (fun _ => z) (fun ζ => ζ • ε) (differentiableOn_const _)
                fun i => Differentiable.differentiableOn (by
                  simp only [Pi.smul_apply, smul_eq_mul]
                  fun_prop)) k u hu).1
            (fun ζ hζ => (hone _ (hprof z hz _
              (hfam ζ (mem_ball_zero_iff.mp hζ).le))).1.bW k u hu) (τ := 1)
            (by rw [norm_one]; linarith)
          simp only [one_smul, zero_smul, norm_one] at h4
          refine h4.trans (le_of_eq ?_)
          ring
        have h3 := (Two.summable_modes (S := fun k => 2 / e₂ * S k)
          (W := fun k u => Two.WT (cW M f z ε) (ν, 1 / h) k u - Two.WT (cW M f z 0) (ν, 1 / h) k u)
          ((H0.Ss.mul_left (2 / e₂)).congr fun k => by ring) hdiff hp.1 hp.2).2
        rw [e3, norm_neg]
        refine h3.trans (mul_le_mul_of_nonneg_left ?_ hm)
        rw [Two.nrmS_smul]
        calc 2 / e₂ * Two.nrmS 1 S ≤ 2 / e₂ * (C * (r + r)) := by
              have := Two.nrmS_nonneg H0.S0 (σ := 1)
              have h5 : Two.nrmS 1 S ≤ C * (r + r) := hnS.trans (by gcongr)
              gcongr
          _ = 4 * C * epsN ε := by
              have hr0 : r ≠ 0 := by linarith
              rw [he₂]
              field_simp
              ring
          _ ≤ 8 * C * epsN ε := by gcongr; norm_num
      · have h1 : ∀ c, Two.ProfBd M R₀ (bW f) r c →
            ‖Two.wF c (ν, 1 / h) p - psi0 p.1 ^ 2‖ ≤ mWeight p.1 * (C * (r + r)) := by
          intro c hc
          obtain ⟨-, hIs, hw⟩ := hone c hc
          have h2 := hIs.bound_w p hp
          rw [hw p hp] at h2
          exact h2.trans (mul_le_mul_of_nonneg_left (hnS.trans (by gcongr)) hm)
        have h2 := h1 _ (hprof z hz 0 h0r)
        have h3 := h1 _ (hprof z hz ε hε)
        have e3 : Two.wF (cW M f z 0) (ν, 1 / h) p - Two.wF (cW M f z ε) (ν, 1 / h) p
            = (Two.wF (cW M f z 0) (ν, 1 / h) p - psi0 p.1 ^ 2)
              - (Two.wF (cW M f z ε) (ν, 1 / h) p - psi0 p.1 ^ 2) := by ring
        rw [e3]
        calc _ ≤ mWeight p.1 * (C * (r + r)) + mWeight p.1 * (C * (r + r)) :=
              (norm_sub_le _ _).trans (add_le_add h2 h3)
          _ = mWeight p.1 * (4 * C * r) := by ring
          _ ≤ mWeight p.1 * (8 * C * epsN ε) := by
              refine mul_le_mul_of_nonneg_left ?_ hm
              nlinarith
    have hψ2 : 0 < ‖psi0 p.1‖ ^ 2 := by
      have := norm_pos_iff.mpr hψ
      positivity
    rw [hE, norm_div, norm_pow, div_le_iff₀ hψ2]
    refine hmain.trans (le_of_eq ?_)
    unfold mWeight
    ring
  · -- the holomorphy in a parameter
    have hprofZ : ∀ ζ ∈ Z, Two.ProfBd M R₀ (bW f) r (cW M f (z ζ) (ε ζ)) := fun ζ hζ =>
      hprof _ (hb ζ hζ).1 _ (hb ζ hζ).2
    have hk := hpar Z hZ (fun ζ => cW M f (z ζ) (ε ζ)) hprofZ (hd Z z ε hzd hεd)
    rcases Z.eq_empty_or_nonempty with he | ⟨ζ₀, hζ₀⟩
    · rw [he]
      exact ⟨differentiableOn_empty, differentiableOn_empty⟩
    obtain ⟨H, -, -⟩ := hone _ (hprofZ ζ₀ hζ₀)
    have hbd : ∀ {S : ℤ × ℤ → ℝ} {W : ℂ → ℤ × ℤ → ℂ}, (∀ ζ ∈ Z, ∀ k,
        ‖W ζ k‖ ≤ mWeight p.1 * S k) → ∀ k, ∀ ζ ∈ Z,
          ‖W ζ k * Two.eK k p.2‖ ≤ mWeight p.1 * (Two.wtS 1 k * S k) := by
      intro S W hW k ζ hζ
      rw [norm_mul]
      calc ‖W ζ k‖ * ‖Two.eK k p.2‖ ≤ (mWeight p.1 * S k) * Two.wtS 1 k :=
            mul_le_mul (hW ζ hζ k) (Two.norm_eK_le hp.2 k) (norm_nonneg _)
              ((norm_nonneg _).trans (hW ζ hζ k))
        _ = _ := by ring
    constructor
    · unfold FW Two.TF
      refine (differentiableOn_const _).fun_add ?_
      refine differentiableOn_tsum_of_summable_norm (H.S's.mul_left (mWeight p.1))
        (fun k => (hk k p.1 hp.1).2.mul_const _) hZ ?_
      exact hbd fun ζ hζ k => (hone _ (hprofZ ζ hζ)).1.bT k p.1 hp.1
    · have h1 : DifferentiableOn ℂ (fun ζ => Two.wF (cW M f (z ζ) (ε ζ)) (ν, 1 / h) p) Z := by
        unfold Two.wF
        refine (differentiableOn_const _).fun_add ?_
        refine differentiableOn_tsum_of_summable_norm (H.Ss.mul_left (mWeight p.1))
          (fun k => (hk k p.1 hp.1).1.mul_const _) hZ ?_
        exact hbd fun ζ hζ k => (hone _ (hprofZ ζ hζ)).1.bW k p.1 hp.1
      exact h1.congr fun ζ hζ => (hone _ (hprofZ ζ hζ)).2.2 p hp

end

end Separatrix.Dynamics
