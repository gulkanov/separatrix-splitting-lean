module

public import Separatrix.Dynamics.SharpThreshold
public import Separatrix.Dynamics.SharpTheorem1

/-!
# The bound `c > 1/2` in Theorem 1 is sharp

An addition to the paper. In the example of Gallavotti, `f = cos α₁ + cos α₂`, with `ε' = 0` and
`ε = η^{1/2}`, the ratio of the splitting to the right-hand side of (1.7) does not tend to one: up
to `O(w²)`, `w = ω̄₂/(Jg³)`, it tends to `1 + πω̄₂/(4Jg³)`. This is the first-order part of the
factor `exp[πω̄₂/(4Jg³)]`, which is predicted in Section 13.2 of the paper by a heuristic argument.
Hence formula (1.7) is false for `c = 1/2`, and the bound `c > 1/2` of `Main.theorem_1_sharp` cannot
be weakened, also under the assumptions of the paper (`f` with zero mean, `ω̄₁ω̄₂ ≠ 0`).

* `orig_facts`: the trajectories and the splitting determinant in the original variables.
* `half_asymptotics`: **the splitting for `ε = η^{1/2}`** and large `J`.
* `splitClaim_half_fails`: formula (1.7) is false for `c = 1/2` and large `J`.
* `Main.theorem_1_iff : Theorem1Statement c₀ ↔ 1/2 ≤ c₀`, `Main.theorem_1_iff_paper`: **the
  threshold is exactly `1/2`**.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-- **The original variables.** For small `h = g√η/ω̄₂`, `|e|/(Jg²) ≤ h`, `|ε'| ≤ K` the
trajectories of `W^u` and `W^s` exist for all angles, and `Δ(e, ε', η) = (Jg)² F(h, μ, ν, τ)`,
`τ = e/(Jg²)`. -/
theorem orig_facts {m : TrigPoly} (hm : m.MeanZero) (f : TrigPoly2) {J g ω₁ ω₂ K : ℝ}
    (hJ : 0 < J) (hg : 0 < g) (hω₂ : 0 < ω₂) (hK : 0 < K) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ η : ℝ, 0 < η → g * √η / ω₂ < h₁ → ∀ e : ℝ,
      |e / (J * g ^ 2)| ≤ g * √η / ω₂ → ∀ ε' ∈ Icc (-K) K,
      (∀ α : ℝ × ℝ, (∃ φ I : ℝ → ℝ,
          IsWuTraj J g (Vpert e ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α φ I) ∧
        ∃ φ I : ℝ → ℝ,
          IsWsTraj J g (Vpert e ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α φ I) ∧
      ∀ φu Iu φs Is : ℝ × ℝ → ℝ → ℝ,
        (∀ α, IsWuTraj J g (Vpert e ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α (φu α) (Iu α)) →
        (∀ α, IsWsTraj J g (Vpert e ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) α (φs α) (Is α)) →
        ((splitDet (Vpert e ε' (trigR2 f) (trigR m)) (omegaH ω₁ ω₂ η) φu φs : ℝ) : ℂ)
          = ((J * g) ^ 2 : ℝ) * (Two.D11 (dilate2 m) f (g * √η / ω₂) ((ε' / (J * g ^ 2) : ℝ) : ℂ)
                (ω₁ * √η / g) ((e / (J * g ^ 2) : ℝ) : ℂ)
              * Two.D22 (dilate2 m) f (g * √η / ω₂) ((ε' / (J * g ^ 2) : ℝ) : ℂ) (ω₁ * √η / g)
                ((e / (J * g ^ 2) : ℝ) : ℂ)
            - Two.D12 (dilate2 m) f (g * √η / ω₂) ((ε' / (J * g ^ 2) : ℝ) : ℂ) (ω₁ * √η / g)
                ((e / (J * g ^ 2) : ℝ) : ℂ) ^ 2) := by
  obtain ⟨h₁, hh₁, hdim⟩ := dimless_facts hm f (R₀ := K / (J * g ^ 2) + 1) (by positivity)
  refine ⟨h₁, hh₁, fun η hη0 hlt e hτ ε' hε' => ?_⟩
  have hs : 0 < √η := Real.sqrt_pos.mpr hη0
  have hh0 : 0 < g * √η / ω₂ := by positivity
  obtain ⟨hex, -, hdet⟩ := hdim (g * √η / ω₂) hh0 hlt (ε' / (J * g ^ 2)) (mu_mem hJ hg hε')
    (ω₁ * √η / g) (e / (J * g ^ 2)) hτ
  have hV := Vpert_scale (ε := e) (ε' := ε') hJ hg (trigR2 f) (trigR m)
  have hω := omegaH_scale (ω₁ := ω₁) hg hη0 hω₂.ne'
  have hWu : ∀ β : ℝ × ℝ, ∃ φ I : ℝ → ℝ, IsWuTraj J g (Vpert e ε' (trigR2 f) (trigR m))
      (omegaH ω₁ ω₂ η) β φ I := fun β => by
    obtain ⟨q, p, hqp, -⟩ := hex β
    exact ⟨_, _, hqp.toWu hJ hg hV hω⟩
  refine ⟨fun α => ⟨hWu α, ?_⟩, fun φu Iu φs Is hu hs => ?_⟩
  · obtain ⟨φ, I, h1⟩ := hWu (-α)
    refine ⟨fun t => 2 * π - φ (-t), fun t => I (-t), ?_⟩
    have := h1.reflect (Two.Vpert_neg f m e ε')
    rwa [neg_neg] at this
  · obtain ⟨-, hF⟩ := hdet (fun α s => φu α (s / g)) (fun α s => Iu α (s / g) / (J * g))
      (fun α s => φs α (s / g)) (fun α s => Is α (s / g) / (J * g))
      (fun α => (hu α).dimless hJ hg hV hω) (fun α => (hs α).dimless hJ hg hV hω)
    have et : ∀ t : ℝ, g * t / g = t := fun t => by field_simp
    have eu : ∀ (α : ℝ × ℝ) (t : ℝ), φu α t = (fun α s => φu α (s / g)) α (g * t) :=
      fun α t => by simp only [et]
    have es : ∀ (α : ℝ × ℝ) (t : ℝ), φs α t = (fun α s => φs α (s / g)) α (g * t) :=
      fun α t => by simp only [et]
    rw [splitDet_rescale (qu := fun α s => φu α (s / g)) (qs := fun α s => φs α (s / g))
      hg hV hω eu es, Complex.ofReal_mul, hF]
    have hk : (J * g ^ 2 / g) ^ 2 = (J * g) ^ 2 := by field_simp
    rw [hk]

/-- `(Jg)² τ² L_h = (ω̄₂/g³) η^{2c - 1/2} exp[-πω̄₂/(2g√η)]` for `c = 1/2`, `τ = η^{1/2}/(Jg²)`,
`h = g√η/ω̄₂`; moreover `τ = wh`, `w = ω̄₂/(Jg³)`. -/
theorem half_params {J g ω₂ η : ℝ} (hJ : 0 < J) (hg : 0 < g) (hω₂ : 0 < ω₂) (hη : 0 < η) :
    η ^ (1 / 2 : ℝ) / (J * g ^ 2) = ω₂ / (J * g ^ 3) * (g * √η / ω₂) ∧
      (J * g) ^ 2 * ((ω₂ / (J * g ^ 3) * (g * √η / ω₂)) ^ 2 * Lh (g * √η / ω₂))
        = ω₂ / g ^ 3 * (η ^ (2 * (1 / 2) - 1 / 2 : ℝ)
          * Real.exp (-(π * ω₂ / (2 * g * √η)))) := by
  have hs : 0 < √η := Real.sqrt_pos.mpr hη
  have e1 : η ^ (1 / 2 : ℝ) = √η := (Real.sqrt_eq_rpow η).symm
  have e2 : η ^ (2 * (1 / 2) - 1 / 2 : ℝ) = √η := by
    rw [Real.sqrt_eq_rpow]
    norm_num
  have e3 : aSing / (g * √η / ω₂) = π * ω₂ / (2 * g * √η) := by
    rw [aSing]
    field_simp
  constructor
  · rw [e1]
    field_simp
  · rw [e2, Lh, e3]
    field_simp

/-- **The splitting for `ε = η^{1/2}`** in the example `f = cos α₁ + cos α₂`, `ε' = 0`: with
`w = ω̄₂/(Jg³)`, for `J ≥ J₀` and `η → 0`,
`Δ = 16π (ω̄₂/g³) (1 + πω̄₂/(4Jg³) + O(w²) + o(1)) η^{1/2} exp[-πω̄₂/(2g√η)]`. The constants `C`,
`J₀` do not depend on `J`. -/
theorem half_asymptotics {m : TrigPoly} (hm : m.MeanZero) {g ω₁ ω₂ : ℝ} (hg : 0 < g)
    (hω₂ : 0 < ω₂) :
    ∃ C J₀ : ℝ, 0 ≤ C ∧ 0 < J₀ ∧ ∀ J : ℝ, J₀ ≤ J → ∀ δ : ℝ, 0 < δ → ∀ᶠ η in 𝓝[>] (0 : ℝ),
      (∀ α : ℝ × ℝ, (∃ φ I : ℝ → ℝ, IsWuTraj J g
          (Vpert (η ^ (1 / 2 : ℝ)) 0 (trigR2 fEx) (trigR m)) (omegaH ω₁ ω₂ η) α φ I) ∧
        ∃ φ I : ℝ → ℝ, IsWsTraj J g
          (Vpert (η ^ (1 / 2 : ℝ)) 0 (trigR2 fEx) (trigR m)) (omegaH ω₁ ω₂ η) α φ I) ∧
      ∀ φu Iu φs Is : ℝ × ℝ → ℝ → ℝ,
        (∀ α, IsWuTraj J g (Vpert (η ^ (1 / 2 : ℝ)) 0 (trigR2 fEx) (trigR m)) (omegaH ω₁ ω₂ η) α
          (φu α) (Iu α)) →
        (∀ α, IsWsTraj J g (Vpert (η ^ (1 / 2 : ℝ)) 0 (trigR2 fEx) (trigR m)) (omegaH ω₁ ω₂ η) α
          (φs α) (Is α)) →
        |splitDet (Vpert (η ^ (1 / 2 : ℝ)) 0 (trigR2 fEx) (trigR m)) (omegaH ω₁ ω₂ η) φu φs
          - 16 * π * (1 + π * ω₂ / (4 * J * g ^ 3)) * (ω₂ / g ^ 3
            * (η ^ (2 * (1 / 2) - 1 / 2 : ℝ) * Real.exp (-(π * ω₂ / (2 * g * √η)))))|
          ≤ (δ + C * (ω₂ / (J * g ^ 3)) ^ 2) * (ω₂ / g ^ 3
            * (η ^ (2 * (1 / 2) - 1 / 2 : ℝ) * Real.exp (-(π * ω₂ / (2 * g * √η))))) := by
  obtain ⟨C, c₁, hC, hc₁, hexp⟩ := threshold_expansion (dilate2_meanZero hm) (dilate2_periodPi m)
    (ν₀ := |ω₁| * ω₂ / g ^ 2 + 1) (by positivity)
  obtain ⟨w₀, hw₀⟩ : ∃ w₀, w₀ = min (c₁ / 2) 1 := ⟨_, rfl⟩
  have hw₀0 : 0 < w₀ := by rw [hw₀]; positivity
  refine ⟨C, ω₂ / (g ^ 3 * w₀), hC, by positivity, fun J hJ₀ δ hδ => ?_⟩
  have hJ : 0 < J := lt_of_lt_of_le (by positivity) hJ₀
  obtain ⟨w, hw⟩ : ∃ w, w = ω₂ / (J * g ^ 3) := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; positivity
  have hww : w ≤ w₀ := by
    rw [hw, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hJ₀
    linarith
  have hw1 : w ≤ c₁ / 2 := hww.trans (hw₀ ▸ min_le_left _ _)
  have hw2 : w ≤ 1 := hww.trans (hw₀ ▸ min_le_right _ _)
  obtain ⟨h₀, hh₀, hexp⟩ := hexp δ hδ
  obtain ⟨h₁, hh₁, horig⟩ := orig_facts hm fEx (ω₁ := ω₁) hJ hg hω₂ one_pos
  have hcont : Tendsto (fun η : ℝ => g * √η / ω₂) (𝓝 0) (𝓝 0) := by
    have hc' : Continuous fun η : ℝ => g * √η / ω₂ := by fun_prop
    have := hc'.tendsto (0 : ℝ)
    simpa using this
  filter_upwards [self_mem_nhdsWithin, (hcont.mono_left nhdsWithin_le_nhds).eventually
    (eventually_lt_nhds (lt_min hh₀ hh₁))] with η hη hlt
  have hη0 : 0 < η := hη
  have hs : 0 < √η := Real.sqrt_pos.mpr hη0
  obtain ⟨hlt0, hlt1⟩ := lt_min_iff.mp hlt
  obtain ⟨p1, p2⟩ := half_params hJ hg hω₂ hη0
  rw [← hw] at p1 p2
  obtain ⟨h, hh⟩ : ∃ h, h = g * √η / ω₂ := ⟨_, rfl⟩
  have hh0 : 0 < h := by rw [hh]; positivity
  have hν : |ω₁ * √η / g| ≤ (|ω₁| * ω₂ / g ^ 2 + 1) * h := by
    rw [abs_div, abs_mul, abs_of_pos hs, abs_of_pos hg, hh]
    have e : (|ω₁| * ω₂ / g ^ 2 + 1) * (g * √η / ω₂) = |ω₁| * √η / g + g * √η / ω₂ := by
      field_simp
    rw [e]
    have : 0 ≤ g * √η / ω₂ := by positivity
    linarith
  obtain ⟨hex, hdet⟩ := horig η hη0 hlt1 (η ^ (1 / 2 : ℝ)) (by
    rw [p1, ← hh, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left hh0.le hw2) 0 ⟨by norm_num, by norm_num⟩
  refine ⟨hex, fun φu Iu φs Is hu hs' => ?_⟩
  have h1 := hdet φu Iu φs Is hu hs'
  rw [p1, zero_div, Complex.ofReal_zero, ← hh] at h1
  have hτn : ‖((w * h : ℝ) : ℂ)‖ = w * h := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h2 := hexp h hh0 (hh ▸ hlt0) (ω₁ * √η / g) hν ((w * h : ℝ) : ℂ) (by
    rw [hτn]
    exact mul_lt_mul_of_pos_right (by linarith) hh0)
  rw [hτn] at h2
  rw [← hh] at p2
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ω₂ / g ^ 3 * (η ^ (2 * (1 / 2) - 1 / 2 : ℝ)
    * Real.exp (-(π * ω₂ / (2 * g * √η)))) := ⟨_, rfl⟩
  rw [← hZ] at p2 ⊢
  obtain ⟨F, hF⟩ : ∃ F, F = Two.D11 (dilate2 m) fEx h 0 (ω₁ * √η / g) ((w * h : ℝ) : ℂ)
      * Two.D22 (dilate2 m) fEx h 0 (ω₁ * √η / g) ((w * h : ℝ) : ℂ)
    - Two.D12 (dilate2 m) fEx h 0 (ω₁ * √η / g) ((w * h : ℝ) : ℂ) ^ 2 := ⟨_, rfl⟩
  rw [← hF] at h1 h2
  have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh0.ne'
  have ew : π * ω₂ / (4 * J * g ^ 3) = aSing * w / 2 := by
    rw [aSing, hw]
    field_simp
    ring
  have hJg : 0 ≤ (J * g) ^ 2 := by positivity
  have p2' : (((J * g) ^ 2 : ℝ) : ℂ) * ((((w * h : ℝ) : ℂ)) ^ 2 * (Lh h : ℂ)) = (Z : ℂ) := by
    exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) p2
  have key : ‖(((splitDet (Vpert (η ^ (1 / 2 : ℝ)) 0 (trigR2 fEx) (trigR m)) (omegaH ω₁ ω₂ η) φu φs
      - 16 * π * (1 + π * ω₂ / (4 * J * g ^ 3)) * Z : ℝ)) : ℂ)‖ ≤ (δ + C * w ^ 2) * Z := by
    have e : (((splitDet (Vpert (η ^ (1 / 2 : ℝ)) 0 (trigR2 fEx) (trigR m)) (omegaH ω₁ ω₂ η) φu φs
        - 16 * π * (1 + π * ω₂ / (4 * J * g ^ 3)) * Z : ℝ)) : ℂ)
        = (((J * g) ^ 2 : ℝ) : ℂ) * (F - 16 * π * (1 + aSing * ((w * h : ℝ) : ℂ) / (2 * h))
          * ((w * h : ℝ) : ℂ) ^ 2 * Lh h) := by
      rw [Complex.ofReal_sub, h1, ew, Complex.ofReal_mul (16 * π * (1 + aSing * w / 2)) Z, ← p2']
      push_cast
      field_simp
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hJg]
    have e3 : w * h / h = w := by field_simp
    rw [e3] at h2
    calc _ ≤ (J * g) ^ 2 * ((δ + C * w ^ 2) * (w * h) ^ 2 * Lh h) :=
          mul_le_mul_of_nonneg_left h2 hJg
      _ = (δ + C * w ^ 2) * ((J * g) ^ 2 * ((w * h) ^ 2 * Lh h)) := by ring
      _ = _ := by rw [p2]
  rw [Complex.norm_real, Real.norm_eq_abs] at key
  rw [← hw]
  exact key

/-- **Formula (1.7) is false for `c = 1/2`**: for `f = cos α₁ + cos α₂`, every `m` with zero mean,
`g > 0`, `ω̄₁`, `ω̄₂ > 0` and all sufficiently large `J`. -/
theorem splitClaim_half_fails {m : TrigPoly} (hm : m.MeanZero) {g ω₁ ω₂ : ℝ} (hg : 0 < g)
    (hω₂ : 0 < ω₂) :
    ∃ J₀ : ℝ, 0 < J₀ ∧ ∀ J : ℝ, J₀ ≤ J → ∀ K : ℝ, 0 ≤ K →
      ¬SplitClaim fEx m J g ω₁ ω₂ (1 / 2) K := by
  obtain ⟨C, J₀, hC, hJ₀, hmain⟩ := half_asymptotics hm (ω₁ := ω₁) hg hω₂
  obtain ⟨w₀, hw₀⟩ : ∃ w₀, w₀ = π ^ 2 / (C + 1) := ⟨_, rfl⟩
  have hw₀0 : 0 < w₀ := by rw [hw₀]; positivity
  refine ⟨max J₀ (ω₂ / (g ^ 3 * w₀)), by positivity, fun J hJ K hK hcl => ?_⟩
  obtain ⟨hJ1, hJ2⟩ := max_le_iff.mp hJ
  have hJ0 : 0 < J := lt_of_lt_of_le hJ₀ hJ1
  obtain ⟨w, hw⟩ : ∃ w, w = ω₂ / (J * g ^ 3) := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; positivity
  have hww : C * w ≤ π ^ 2 := by
    have h1 : w ≤ w₀ := by
      rw [hw, div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at hJ2
      linarith
    rw [hw₀, le_div_iff₀ (by positivity)] at h1
    linarith
  obtain ⟨η, ⟨⟨hex, h2⟩, h1⟩, hη⟩ := (((hmain J hJ1 (π ^ 2 * w) (by positivity)).and
    (hcl (π ^ 2 * w * (ω₂ / g ^ 3)) (by positivity))).and self_mem_nhdsWithin).exists
  have hη0 : 0 < η := hη
  choose φu Iu hu using fun α => (hex α).1
  choose φs Is hs using fun α => (hex α).2
  have h3 := h2 φu Iu φs Is hu hs
  have h4 := (h1 0 ⟨by linarith, hK⟩ φu Iu φs Is hu hs).2
  have hG : Gfun (dilate2 m) fEx.pf 0 = 2 * π := by
    exact_mod_cast Gfun_fEx_zero (dilate2_meanZero hm) (dilate2_periodPi m)
  rw [zero_div, hG, Af_fEx, abs_of_pos hω₂] at h4
  obtain ⟨X, hX⟩ : ∃ X, X = η ^ (2 * (1 / 2) - 1 / 2 : ℝ) * Real.exp (-(π * ω₂ / (2 * g * √η))) :=
    ⟨_, rfl⟩
  have hX0 : 0 < X := by rw [hX]; positivity
  rw [← hX] at h3 h4
  have ew : π * ω₂ / (4 * J * g ^ 3) = π * w / 4 := by
    rw [hw]
    field_simp
  rw [← hw, ew] at h3
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ω₂ / g ^ 3 * X := ⟨_, rfl⟩
  have hZ0 : 0 < Z := by rw [hZ]; positivity
  rw [← hZ] at h3
  have e1 : -(8 * ω₂ / g ^ 3) * -1 * (2 * π) * X = 16 * π * Z := by rw [hZ]; ring
  have e2 : π ^ 2 * w * (ω₂ / g ^ 3) * X = π ^ 2 * w * Z := by rw [hZ]; ring
  rw [e1, e2] at h4
  have h5 := (abs_le.mp h3).1
  have h6 := (abs_le.mp h4).2
  -- `4π²w Z ≤ 2π²w Z + C w² Z`
  have h7 : 4 * π ^ 2 * w * Z ≤ (2 * π ^ 2 * w + C * w ^ 2) * Z := by linarith
  have h8 : 4 * π ^ 2 * w ≤ 2 * π ^ 2 * w + C * w ^ 2 := le_of_mul_le_mul_right h7 hZ0
  have h9 : C * w ^ 2 ≤ π ^ 2 * w := by
    calc C * w ^ 2 = C * w * w := by ring
      _ ≤ π ^ 2 * w := mul_le_mul_of_nonneg_right hww hw0.le
  have h10 : 0 < π ^ 2 * w := by positivity
  linarith

end Separatrix.Dynamics

namespace Separatrix.Main

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
  Separatrix.Dynamics
open scoped Real

/-- **Theorem 1 fails for `ε = η^{1/2}`** already in the example of the problem statement,
`f = cos α₁ + cos α₂`: for every `m` with zero mean, `g > 0`, `ω̄₁`, `ω̄₂ > 0` and all sufficiently
large `J` formula (1.7) with `c = 1/2` is false. -/
theorem theorem_1_half_fails {m : TrigPoly} (hm : m.MeanZero) {g ω₁ ω₂ : ℝ} (hg : 0 < g)
    (hω₂ : 0 < ω₂) :
    ∃ J₀ : ℝ, 0 < J₀ ∧ ∀ J : ℝ, J₀ ≤ J → ∀ K : ℝ, 0 ≤ K →
      ¬SplitClaim fEx m J g ω₁ ω₂ (1 / 2) K := splitClaim_half_fails hm hg hω₂

/-- **The threshold in Theorem 1 is exactly `1/2`**: the statement of Theorem 1 with the constant
`c₀` is true if and only if `c₀ ≥ 1/2`. -/
theorem theorem_1_iff (c₀ : ℝ) : Theorem1Statement c₀ ↔ 1 / 2 ≤ c₀ := by
  constructor
  · intro H
    by_contra hlt
    rw [not_le] at hlt
    have hm : (TrigPoly.cos 2).MeanZero := by
      change (TrigPoly.cos 2).coeff 0 = 0
      simp [TrigPoly.cos]
    obtain ⟨J₀, hJ₀, hfail⟩ := splitClaim_half_fails hm (ω₁ := 1) one_pos one_pos
    exact hfail J₀ le_rfl 1 zero_le_one
      (H fEx (TrigPoly.cos 2) hm J₀ 1 1 1 (1 / 2) 1 hJ₀ one_pos one_ne_zero hlt one_pos).2.2.2
  · intro h f m hm J g ω₁ ω₂ c K hJ hg hω₂ hc hK
    exact theorem_1_sharp f m hm J g ω₁ ω₂ c K hJ hg hω₂ (lt_of_le_of_lt h hc) hK

/-- **The same under all assumptions of the paper**: `f` and `m` with zero mean, `ω̄₁ω̄₂ ≠ 0`.
Formula (1.7) holds for all such data and all `c > c₀` if and only if `c₀ ≥ 1/2`. -/
theorem theorem_1_iff_paper (c₀ : ℝ) :
    (∀ (f : TrigPoly2) (m : TrigPoly), f.coeff 0 = 0 → m.MeanZero → ∀ J g ω₁ ω₂ c K : ℝ, 0 < J →
      0 < g → ω₁ * ω₂ ≠ 0 → c₀ < c → 0 < K → SplitClaim f m J g ω₁ ω₂ c K) ↔ 1 / 2 ≤ c₀ := by
  constructor
  · intro H
    by_contra hlt
    rw [not_le] at hlt
    have hm : (TrigPoly.cos 2).MeanZero := by
      change (TrigPoly.cos 2).coeff 0 = 0
      simp [TrigPoly.cos]
    have hf : fEx.coeff 0 = 0 := by simp [fEx]
    obtain ⟨J₀, hJ₀, hfail⟩ := splitClaim_half_fails hm (ω₁ := 1) one_pos one_pos
    exact hfail J₀ le_rfl 1 zero_le_one
      (H fEx (TrigPoly.cos 2) hf hm J₀ 1 1 1 (1 / 2) 1 hJ₀ one_pos (by norm_num) hlt one_pos)
  · intro h f m _ hm J g ω₁ ω₂ c K hJ hg hω hc hK
    exact splitClaim_sharp hm f hJ hg (right_ne_zero_of_mul hω) (lt_of_le_of_lt h hc) hK

end Separatrix.Main
