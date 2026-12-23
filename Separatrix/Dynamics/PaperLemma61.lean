module

public import Separatrix.Dynamics.PaperGenFun

/-!
# Lemma 6.1 and Definition 6.3, assembled

Sections 6.1, 6.2. The parameters are `ParOK K ρ h r`; the labels are those with
`δ(u) ≥ 2ρ`, `|Re u| ≤ δ(u)/32`. By `parOK_deep` (`ρ = κh`, `r = c₃(κh)^{Λ+2}`) this contains the
set `𝒩_κ = 𝒰^{1/32}_{4κ}` of Section 6.1, and by `parOK_real` (`ρ = 1/4`, `r = e₂` independent of
`h`) the labels `|u| ≤ a/64` of Section 6.2.

* `TuW_analyticOnNhd`: the analyticity of `T^u` in `(u, α, z, ε)`.
* `lemma_6_1`: **Lemma 6.1, items 1–5**.

The gradient of `𝒟(0, α)` for real amplitudes (the second claim of item 5) and Definition 6.3 are in
`Dynamics/PaperLemma64.lean`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real NNReal ComplexConjugate

section

variable {ι : Type*} [Fintype ι]

/-! ## The two ranges of parameters -/

/-- The range of Sections 5.3, 6.1, 7.3: `ρ = κh`, `r = c₃(κh)^{Λ+2}`, `κ ≥ 2K`. -/
theorem parOK_deep {K κ : ℝ} (hK : 0 < K) (hκ : 2 * K ≤ κ) {h : ℝ} (hh : 0 < h)
    (hlt : h < 1 / (4 * κ)) :
    ParOK K (κ * h) h (min (1 / K) (1 / κ) * (κ * h) ^ (LamP + 2)) := by
  have hκ0 : 0 < κ := by linarith
  have hκh : 0 < κ * h := by positivity
  have hκh4 : κ * h ≤ 1 / 4 := by
    rw [lt_div_iff₀ (by positivity)] at hlt
    linarith
  obtain ⟨c₃, hc₃⟩ : ∃ c, c = min (1 / K) (1 / κ) := ⟨_, rfl⟩
  rw [← hc₃]
  have hc0 : 0 < c₃ := by rw [hc₃]; positivity
  have hcK : c₃ * K ≤ 1 := by
    have h1 : c₃ ≤ 1 / K := hc₃ ▸ min_le_left _ _
    rwa [le_div_iff₀ hK] at h1
  have hcκ : c₃ * κ ≤ 1 := by
    have h1 : c₃ ≤ 1 / κ := hc₃ ▸ min_le_right _ _
    rwa [le_div_iff₀ hκ0] at h1
  have h1 : (κ * h) ^ (LamP + 2) ≤ (κ * h) ^ 2 :=
    pow_le_pow_of_le_one hκh.le (by linarith) (by unfold LamP; norm_num)
  have h2 : (κ * h) ^ 2 ≤ κ * h := by nlinarith
  have hrh : c₃ * (κ * h) ^ (LamP + 2) ≤ h := by
    calc c₃ * (κ * h) ^ (LamP + 2) ≤ c₃ * (κ * h) := by gcongr; exact h1.trans h2
      _ = c₃ * κ * h := by ring
      _ ≤ 1 * h := by gcongr
      _ = h := one_mul h
  refine ⟨hh, by positivity, hκh, hκh4, ?_, ?_⟩
  · calc K * (h + c₃ * (κ * h) ^ (LamP + 2)) ≤ K * (h + h) := by gcongr
      _ = 2 * K * h := by ring
      _ ≤ κ * h := by gcongr
  · calc K * (c₃ * (κ * h) ^ (LamP + 2)) = c₃ * K * (κ * h) ^ (LamP + 2) := by ring
      _ ≤ 1 * (κ * h) ^ 2 := by gcongr
      _ = (κ * h) ^ 2 := one_mul _

/-- The range near the real labels: `ρ = 1/4`, `r = 1/(16K)` independent of `h`. -/
theorem parOK_real {K : ℝ} (hK : 0 < K) {h : ℝ} (hh : 0 < h) (hlt : h < 1 / (16 * K)) :
    ParOK K (1 / 4) h (1 / (16 * K)) := by
  have hKr : K * (1 / (16 * K)) = 1 / 16 := by field_simp
  have hKh : K * h ≤ 1 / 16 := by
    calc K * h ≤ K * (1 / (16 * K)) := by gcongr
      _ = 1 / 16 := hKr
  exact ⟨hh, by positivity, by norm_num, le_rfl, by rw [mul_add, hKr]; linarith,
    by rw [hKr]; norm_num⟩

/-! ## The analyticity of `T^u` -/

theorem isOpen_zε (R₀ r : ℝ) : IsOpen {q : ℂ × (ι → ℂ) | ‖q.1‖ < R₀ ∧ epsN q.2 < r} := by
  have h1 : IsOpen {q : ℂ × (ι → ℂ) | ‖q.1‖ < R₀} :=
    isOpen_lt continuous_fst.norm continuous_const
  have h2 : IsOpen {q : ℂ × (ι → ℂ) | epsN q.2 < r} :=
    isOpen_lt (continuous_epsN.comp continuous_snd) continuous_const
  exact h1.inter h2

/-- **`T^u` is analytic in `(u, α, z, ε)`** on `D_ρ × 𝕋²₁ × {|z| < R₀, |ε| < r}`. -/
theorem TuW_analyticOnNhd {M : TrigPoly} (hM : M.MeanZero) (f : ι → TrigPoly2) {R₀ : ℝ}
    (hR₀ : 0 < R₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ ρ h r : ℝ, ParOK K ρ h r → ∀ ν : ℝ,
      AnalyticOnNhd ℂ (fun p : (ℂ × ℂ × ℂ) × ℂ × (ι → ℂ) => TuW M f h ν p.2.1 p.2.2 p.1)
        ((Two.Drho ρ ×ˢ polyStrip 1) ×ˢ {q | ‖q.1‖ < R₀ ∧ epsN q.2 < r}) := by
  obtain ⟨K₀, C, hK₀, hC, hsol⟩ := exists_solW hM f hR₀.le
  refine ⟨2 * K₀, by linarith, ?_⟩
  rintro ρ h r ⟨hh, hr, hρ, hρ4, hKρ, -⟩ ν
  have hh1 : h ≤ 1 := by nlinarith
  obtain ⟨hs1, -, hs3⟩ := hsol ρ h r hh hh1 hρ (by linarith) hr.le (by nlinarith) ν
  have hO1 : IsOpen (Two.Drho ρ ×ˢ polyStrip 1) := (Two.isOpen_Drho ρ).prod (isOpen_polyStrip 1)
  have hO2 := isOpen_zε (ι := ι) R₀ r
  have hF : AnalyticOnNhd ℂ (fun p : (ℂ × ℂ × ℂ) × ℂ × (ι → ℂ) => FW M f h ν p.2.1 p.2.2 p.1)
      ((Two.Drho ρ ×ˢ polyStrip 1) ×ˢ {q | ‖q.1‖ < R₀ ∧ epsN q.2 < r}) := by
    refine osgood_prod (hO1.prod hO2) ?_ ?_ ?_
    · -- the local bound
      rintro ⟨p, q⟩ ⟨hp, hq⟩
      have hch := Two.cosh_ne_zero_Drho hρ.le hp.1
      have hψ : ContinuousAt psi0 p.1 := (hasDerivAt_psi0 hch).continuousAt
      have hth : ContinuousAt Complex.tanh p.1 := by
        have e : Complex.tanh = fun w => Complex.sinh w / Complex.cosh w :=
          funext fun w => Complex.tanh_eq_sinh_div_cosh w
        rw [e]
        exact Complex.continuous_sinh.continuousAt.div Complex.continuous_cosh.continuousAt hch
      have hc : ContinuousAt (fun x : (ℂ × ℂ × ℂ) × ℂ × (ι → ℂ) =>
          4 * ‖Complex.tanh x.1.1‖ + mWeight x.1.1 * C) (p, q) := by
        have h2 : ContinuousAt (fun x : (ℂ × ℂ × ℂ) × ℂ × (ι → ℂ) => x.1.1) (p, q) :=
          (continuous_fst.comp continuous_fst).continuousAt
        have h3 : ContinuousAt (fun x : (ℂ × ℂ × ℂ) × ℂ × (ι → ℂ) => psi0 x.1.1) (p, q) :=
          ContinuousAt.comp (g := psi0) (f := fun x : (ℂ × ℂ × ℂ) × ℂ × (ι → ℂ) => x.1.1) hψ h2
        have h4 : ContinuousAt (fun x : (ℂ × ℂ × ℂ) × ℂ × (ι → ℂ) => Complex.tanh x.1.1) (p, q) :=
          ContinuousAt.comp (g := Complex.tanh)
            (f := fun x : (ℂ × ℂ × ℂ) × ℂ × (ι → ℂ) => x.1.1) hth h2
        unfold mWeight
        exact (continuousAt_const.mul h4.norm).add (((h3.norm.pow 2).mul
          (continuousAt_const.add h4.norm)).mul continuousAt_const)
      refine ⟨4 * ‖Complex.tanh p.1‖ + mWeight p.1 * C + 1, ?_⟩
      filter_upwards [hc.eventually (eventually_lt_nhds (lt_add_one _)),
        (hO1.prod hO2).mem_nhds ⟨hp, hq⟩] with x hx hxD
      have h2 := (hs1 x.2.1 hxD.2.1.le x.2.2 hxD.2.2.le).bound_T x.1 hxD.1
      refine le_trans ?_ hx.le
      have e : FW M f h ν x.2.1 x.2.2 x.1 = 4 * Complex.tanh x.1.1
          + (FW M f h ν x.2.1 x.2.2 x.1 - 4 * Complex.tanh x.1.1) := by ring
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ h2)
      rw [norm_mul, Complex.norm_ofNat]
    · -- the lines in `(u, α)`
      rintro ⟨p, q⟩ ⟨hp, hq⟩ v
      have h1 := ((hs1 q.1 hq.1.le q.2 hq.2.le).analytic p hp).differentiableAt
      refine DifferentiableAt.comp (g := FW M f h ν q.1 q.2) (f := fun ζ : ℂ => p + ζ • v) 0 ?_
        (by fun_prop)
      rw [zero_smul, add_zero]
      exact h1
    · -- the lines in `(z, ε)`
      rintro ⟨p, q⟩ ⟨hp, hq⟩ v
      have hcont : Continuous fun ζ : ℂ => q + ζ • v :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hZ : IsOpen {ζ : ℂ | q + ζ • v ∈ {q : ℂ × (ι → ℂ) | ‖q.1‖ < R₀ ∧ epsN q.2 < r}} :=
        hO2.preimage hcont
      have h1 := (hs3 _ hZ (fun ζ => (q + ζ • v).1) (fun ζ => (q + ζ • v).2)
        (Differentiable.differentiableOn (by
          simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          fun_prop))
        (fun i => Differentiable.differentiableOn (by
          simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          fun_prop)) (fun ζ hζ => ⟨hζ.1.le, hζ.2.le⟩) p hp).1
      have h0 : (0 : ℂ) ∈ {ζ : ℂ | q + ζ • v ∈ {q : ℂ × (ι → ℂ) | ‖q.1‖ < R₀ ∧ epsN q.2 < r}} := by
        simpa using hq
      exact h1.differentiableAt (hZ.mem_nhds h0)
  intro p hp
  exact (hF p hp).add analyticAt_const

theorem epsN_add_eB_le [DecidableEq ι] (ε : ι → ℂ) (i : ι) (s : ℂ) :
    epsN (ε + s • eB i) ≤ epsN ε + ‖s‖ := by
  have h1 : epsN (ε + s • eB i) ≤ epsN ε + epsN (s • eB i) := by
    unfold epsN
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => by rw [Pi.add_apply]; exact norm_add_le _ _
  have h2 : epsN (eB i : ι → ℂ) = 1 := by
    unfold epsN eB
    have h3 : ∀ j, ‖(if j = i then (1 : ℂ) else 0)‖ = if j = i then 1 else 0 := fun j => by
      split_ifs <;> simp
    simp only [h3, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [epsN_smul, h2, mul_one] at h1
  exact h1

/-! ## Lemma 6.1 -/

/-- **Lemma 6.1.** For every `M`, `f_i`, `R₀` there are `K, C₅, h₁ > 0` such that for
`ParOK K ρ h r`, `h < h₁` and every `ν` the function `T^u` is analytic in `(u, α, z, ε)`, and for
`|z| ≤ R₀`, `|ε| < r`, `α ∈ 𝕋²_σ` (`σ = 1`) and `u` with `δ(u) ≥ 2ρ`, `|Re u| ≤ δ(u)/32`:
1. `|T^u| ≤ C₅/δ(u)`, `|𝒟| ≤ 2C₅/δ(u)` (on `𝒩_κ`, where `δ(u) ≥ 4κh`, this is the bound
   `2C₅/(4κh)` of the paper);
2. there is a solution `(q, p)` of equation (A) on `(-∞, 0]` with the phases `α` and the endpoint
   `(q⁰(u), p^u(u, α))`, `|q| + |p| ≤ e^{(t + t_*)/2}` for `t ≤ -t_*`; `T^u` is the action (6.1)
   along it, and the formulas (6.3) hold; `∂_u T^u = ψ₀ p^u`;
3. `T^u`, `T^s` satisfy the Hamilton–Jacobi equation (6.4), `∂_u T^s = ψ₀ p^s`,
   `p^s(u, α) = p^u(-u, -α)`;
4. `𝒟` satisfies the transport equation (6.5);
5. `𝒟(0, α) = T^u(0, α) + T^u(0, -α)` is even in `α` (for its gradient see
   `lemma_6_1_item5_real`). -/
theorem lemma_6_1 [DecidableEq ι] {M : TrigPoly} (hM : M.MeanZero) (f : ι → TrigPoly2) {R₀ : ℝ}
    (hR₀ : 0 < R₀) :
    ∃ K C₅ h₁ : ℝ, 0 < K ∧ 0 < C₅ ∧ 0 < h₁ ∧ ∀ ρ h r : ℝ, ParOK K ρ h r → h < h₁ → ∀ ν : ℝ,
      AnalyticOnNhd ℂ (fun p : (ℂ × ℂ × ℂ) × ℂ × (ι → ℂ) => TuW M f h ν p.2.1 p.2.2 p.1)
        ((Two.Drho ρ ×ˢ polyStrip 1) ×ˢ {q | ‖q.1‖ < R₀ ∧ epsN q.2 < r}) ∧
      ∀ z : ℂ, ‖z‖ ≤ R₀ → ∀ ε : ι → ℂ, epsN ε < r → ∀ α ∈ polyStrip 1, ∀ u : ℂ, 2 * ρ ≤ dltU u →
        |u.re| ≤ 1 / 32 * dltU u →
          (‖TuW M f h ν z ε (u, α)‖ ≤ C₅ / dltU u ∧
            ‖DW M f h ν z ε (u, α)‖ ≤ 2 * C₅ / dltU u) ∧
          (∃ q p : ℝ → ℂ, q 0 = q0C u ∧ p 0 = pU M f h ν u α z ε ∧
            (∀ t ≤ 0, HasDerivAt q (p t) t ∧
              HasDerivAt p (KzV M f z ε (Two.shiftA α (ν, 1 / h) t) * Complex.sin (q t)) t) ∧
            (∀ t ≤ -tStar, ‖q t‖ + ‖p t‖ ≤ Real.exp ((t + tStar) / 2)) ∧
            (IntegrableOn (fun t : ℝ => p t ^ 2 / 2 + KzV M f z ε (Two.shiftA α (ν, 1 / h) t)
                * (1 - Complex.cos (q t))) (Iic 0) ∧
              TuW M f h ν z ε (u, α) = ∫ t in Iic (0 : ℝ), (p t ^ 2 / 2
                + KzV M f z ε (Two.shiftA α (ν, 1 / h) t) * (1 - Complex.cos (q t)))) ∧
            (∀ v : ℂ × ℂ, ‖v.1‖ ≤ 1 ∧ ‖v.2‖ ≤ 1 →
              dir2 v (fun β => TuW M f h ν z ε (u, β)) α = ∫ t in Iic (0 : ℝ),
                dir2 v (KzV M f z ε) (Two.shiftA α (ν, 1 / h) t) * (1 - Complex.cos (q t))) ∧
            ∀ i : ι, HasDerivAt (fun s : ℂ => TuW M f h ν z (ε + s • eB i) (u, α))
              (∫ t in Iic (0 : ℝ), (f i).evalC (Two.shiftA α (ν, 1 / h) t)
                * (1 - Complex.cos (q t))) 0) ∧
          dirD (1, 0, 0) (TuW M f h ν z ε) (u, α) = psi0 u * pU M f h ν u α z ε ∧
          (dirD (0, (ν : ℂ), ((1 / h : ℝ) : ℂ)) (TuW M f h ν z ε) (u, α)
              + dirD (1, 0, 0) (TuW M f h ν z ε) (u, α) ^ 2 / (2 * psi0 u ^ 2)
              - KzV M f z ε α * psi0 u ^ 2 / 2 = 0 ∧
            dirD (0, (ν : ℂ), ((1 / h : ℝ) : ℂ)) (TsW M f h ν z ε) (u, α)
              + dirD (1, 0, 0) (TsW M f h ν z ε) (u, α) ^ 2 / (2 * psi0 u ^ 2)
              - KzV M f z ε α * psi0 u ^ 2 / 2 = 0 ∧
            dirD (1, 0, 0) (TsW M f h ν z ε) (u, α) = psi0 u * pU M f h ν (-u) (-α) z ε) ∧
          (pU M f h ν u α z ε + pU M f h ν (-u) (-α) z ε) / (2 * psi0 u)
              * dirD (1, 0, 0) (DW M f h ν z ε) (u, α)
            + dirD (0, (ν : ℂ), ((1 / h : ℝ) : ℂ)) (DW M f h ν z ε) (u, α) = 0 ∧
          DW M f h ν z ε (0, α) = TuW M f h ν z ε (0, α) + TuW M f h ν z ε (0, -α) ∧
            DW M f h ν z ε (0, -α) = DW M f h ν z ε (0, α) := by
  obtain ⟨K₁, C, h₁, hK₁, hC, hh₁, hset⟩ := exists_setting hM f hR₀
  obtain ⟨K₂, hK₂, han⟩ := TuW_analyticOnNhd hM f hR₀
  obtain ⟨K₀, C₀, hK₀, hC₀, hsol⟩ := exists_solW hM f hR₀.le
  obtain ⟨C₅, hC₅⟩ : ∃ C₅ : ℝ, C₅ = (1 + 4 / 3 * aSing) * max ((11 / 10 * Cpsi) ^ 2 / 2
      + CKb M f R₀ * (Cpsi ^ 2 / 2)) ((1 / 2 + CKb M f R₀) * 1 ^ 2) := ⟨_, rfl⟩
  have ha := aSing_pos
  have hCK : 0 ≤ CKb M f R₀ := by
    have h0 : 0 ≤ gNorm M 1 := gNorm_nonneg M 1
    have h1 := CVw_nonneg f 1
    unfold CKb
    positivity
  have hC₅0 : 0 < C₅ := by
    rw [hC₅]
    have h1 : 0 < max ((11 / 10 * Cpsi) ^ 2 / 2 + CKb M f R₀ * (Cpsi ^ 2 / 2))
        ((1 / 2 + CKb M f R₀) * 1 ^ 2) := lt_max_of_lt_right (by positivity)
    positivity
  refine ⟨K₁ + K₂ + 2 * K₀, C₅, h₁, by linarith, hC₅0, hh₁, fun ρ h r hpar hlt ν => ?_⟩
  have hpar1 : ParOK K₁ ρ h r := hpar.mono (by linarith)
  refine ⟨han ρ h r (hpar.mono (by linarith)) ν, fun z hz ε hε α hα u hδρ hre => ?_⟩
  obtain ⟨hr1, hset'⟩ := hset ρ h r hpar1 hlt
  obtain ⟨hF, hlab⟩ := hset' ν z hz ε hε.le
  have hpar3 : ParOK (2 * K₀) ρ h r := hpar.mono (by linarith)
  obtain ⟨hh, hr, hρ, hρ4, -, -⟩ := hpar
  have hδ : 0 < dltU u := by linarith
  have hB : 0 ≤ C * (h + r) := by positivity
  have hε1 : epsN ε ≤ 1 := by linarith
  have hα' : -α ∈ polyStrip 1 := by
    constructor
    · simpa using hα.1
    · simpa using hα.2
  have hδn : dltU (-u) = dltU u := by simp [dltU]
  have hren : |(-u).re| ≤ 1 / 32 * dltU (-u) := by
    rw [hδn, Complex.neg_re, abs_neg]
    exact hre
  obtain ⟨U, H, hE⟩ := hlab α hα u hδρ hre
  obtain ⟨U', H', hE'⟩ := hlab (-α) hα' (-u) (by rw [hδn]; exact hδρ) hren
  have hu : u ∈ Two.Drho ρ := by
    have := H.mem 0 le_rfl
    rwa [H.zero] at this
  have hu' : -u ∈ Two.Drho ρ := by
    have := H'.mem 0 le_rfl
    rwa [H'.zero] at this
  have b1 : ‖TuW M f h ν z ε (u, α)‖ ≤ C₅ / dltU u := by
    rw [hC₅]
    exact norm_TuW_le f hz hε1 hρ.le hB hF hα hδ hre H hE
  have b2 : ‖TuW M f h ν z ε (-u, -α)‖ ≤ C₅ / dltU u := by
    rw [hC₅, ← hδn]
    exact norm_TuW_le f hz hε1 hρ.le hB hF hα' (by rw [hδn]; exact hδ) hren H' hE'
  obtain ⟨hj1, hj2⟩ := TuW_TsW_hj f hF hα (u := u)
  refine ⟨⟨b1, ?_⟩, ?_, TuW_deriv_u f hρ.le hu α, ⟨hj1 hu, hj2 hu', TsW_deriv_u f hρ.le hu' α⟩,
    DW_transport f hρ.le hF hα hu hu', DW_zero M f h ν z ε α⟩
  · -- the bound of `𝒟`
    have h1 : DW M f h ν z ε (u, α) = TuW M f h ν z ε (u, α) + TuW M f h ν z ε (-u, -α) := by
      unfold DW TsW
      rw [sub_neg_eq_add]
      rfl
    rw [h1]
    calc _ ≤ C₅ / dltU u + C₅ / dltU u := (norm_add_le _ _).trans (add_le_add b1 b2)
      _ = 2 * C₅ / dltU u := by ring
  · -- the half-trajectory
    have hK := norm_KzV_le M f hz hε1
    obtain ⟨hint, hval⟩ := H.action hF hρ.le hα (analyticOnNhd_KzV M f z ε _).continuousOn hK hB hδ
      hre
    have hmot := fun t (ht : t ≤ 0) =>
      hF.hasDerivAt_graph hρ.le hα (H.mem t ht) (H.strip t ht) (H.deriv t ht)
    refine ⟨fun t => q0C (U t), fun t => pU M f h ν (U t) (Two.shiftA α (ν, 1 / h) t) z ε, ?_, ?_,
      hmot, fun t ht => ?_, ⟨hint, hval.symm⟩,
      fun v hv => (TuW_deriv_angle f hz hε1 hρ.le hF hα hδ hre H hv).2, fun i => ?_⟩
    · simp only [H.zero]
    · simp only [H.zero, Two.shiftA_zero]
    · -- the decay
      obtain ⟨h1, h2⟩ := H.far_bounds ht
      have ht0 : t ≤ 0 := by linarith [tStar_pos]
      have h3 := norm_q0C_le h1
      have h5 := norm_psi0_le h1
      have h4 : ‖pU M f h ν (U t) (Two.shiftA α (ν, 1 / h) t) z ε‖ ≤ 11 / 10 * ‖psi0 (U t)‖ := by
        unfold pU
        rw [Two.Pgr_eq' hρ.le (p := (U t, Two.shiftA α (ν, 1 / h) t)) (H.mem t ht0), norm_mul,
          mul_comm]
        refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans ?_) (norm_nonneg _)
        rw [norm_one]
        linarith [hE t ht0]
      have h6 : Real.exp (9 / 10 * (t + tStar)) ≤ Real.exp ((t + tStar) / 2) :=
        Real.exp_le_exp.mpr (by linarith)
      have h7 := Real.exp_pos ((t + tStar) / 2)
      linarith
    · -- the derivative in `ε_i`
      have hr' : 0 < r - epsN ε := by linarith
      obtain ⟨hh', -, -, -, hKρ, -⟩ := hpar3
      obtain ⟨hs1, -, hs3⟩ := hsol ρ h r hh (by nlinarith) hρ (by linarith) hr.le (by nlinarith) ν
      have hεs : ∀ s ∈ ball (0 : ℂ) (r - epsN ε), epsN (ε + s • eB i) ≤ r := fun s hs => by
        rw [mem_ball_zero_iff] at hs
        linarith [epsN_add_eB_le ε i s]
      exact (TuW_deriv_eps f i hr' hρ.le (fun s hs => hs1 z hz _ (hεs s hs))
        (fun p hp => (hs3 _ isOpen_ball (fun _ => z) (fun s => ε + s • eB i)
          (differentiableOn_const _) (fun j => Differentiable.differentiableOn (by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            fun_prop)) (fun s hs => ⟨hz, hεs s hs⟩) p hp).2) hα hδ hre H).2

end

end Separatrix.Dynamics
