module

public import Separatrix.Dynamics.E2Proof
public import Separatrix.Dynamics.H1FromE2

/-!
# Section 11 without hypotheses

In `Laplace/` the statements of Section 11 about the first Stokes constant are proved under
hypothesis `H1` (Lemma 11.2 and items 1, 2 of Lemma 8.2). `Dynamics/H1FromE2.lean` derives `H1`
from (E2), and (E2) is proved (`E2_holds`), so nothing is assumed here.

* `Main.lemma_11_2`: **Lemma 11.2** (the functions `φ^u`, `φ^s`, the bound (11.3), equation (11.4)).
* `Main.lemma_11_4`: **Lemma 11.4** (formula (11.11)).
* `Main.prop_11_1`: **Proposition 11.1**, for every step `N ≥ 2` of the frequency lattice: the
  analyticity of `Ŷ`, `Ê` in `Ω_N` and formula (11.1).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Main

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
  Separatrix.Dynamics
open scoped Real ComplexConjugate

/-- **Lemma 11.2.** Let `g` be a real even trigonometric polynomial with zero mean, `R₀, σ > 0`,
`0 < β₀ < π/4 < β₂ < π/2`, and let `C_E` be the constant of (E1) for the solution `TSol` with
`ϱ₁ = 1`, `ϱ₂ = 2`. There are `κ > 0` and functions `φ^u`, `φ^s` such that
* `h² ∂_u T^u(ia + hζ, θ; z) → -4/ζ² + φ^u(ζ, θ; z)` as `h → 0` (formula (11.2)), and
  `φ^s(ζ, θ; z) = conj φ^u(-ζ̄, -θ̄; z̄)`;
* `φ^b` is analytic on `S^b × 𝕋_σ × {|z| < R₀}` and `2π`-periodic in `θ`;
* `|φ^b(ζ, θ; z)| ≤ C₀ |z| |ζ|^{-3}`, `C₀ = 4 C_E/π³` (the bound (11.3));
* `(∂_θ + ∂_ζ) φ^b = ∂_ζ(ζ² (φ^b)²/8) + 4 z g(θ)/ζ³` (equation (11.4)).
Moreover `𝓙(x, θ; z) = (φ^u - φ^s)(-ix, θ; z)` for `x > κ`, where `𝓙` is the limit (8.6). -/
theorem lemma_11_2 {g : TrigPoly} (hg : g.MeanZero) {R₀ σ β₀ β₂ : ℝ} (hR₀ : 0 < R₀) (hσ : 0 < σ)
    (hβ₀ : 0 < β₀ ∧ β₀ < π / 4) (hβ₂ : π / 4 < β₂ ∧ β₂ < π / 2) :
    ∃ (κ₁ h₁ C_E κ : ℝ) (φu φs : ℂ → ℂ → ℂ → ℂ), 0 < h₁ ∧ 0 < κ ∧
      (∀ h : ℝ, 0 < h → h < h₁ → E1Sol g R₀ σ 1 2 κ₁ C_E h (TSol g h)) ∧
      (∀ ζ ∈ sectorU κ β₀ β₂, ∀ θ ∈ strip σ, ∀ z ∈ ball (0 : ℂ) R₀,
        Tendsto (fun h : ℝ => (h : ℂ) ^ 2
          * deriv (fun u => TSol g h u θ z) (I * (aSing : ℂ) + h * ζ)) (𝓝[>] 0)
          (𝓝 (-4 / ζ ^ 2 + φu ζ θ z))) ∧
      (∀ ζ θ z : ℂ, φs ζ θ z = conj (φu (-conj ζ) (-conj θ) (conj z))) ∧
      (AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ℂ => φu p.1 p.2.1 p.2.2)
          (sectorU κ β₀ β₂ ×ˢ strip σ ×ˢ ball (0 : ℂ) R₀) ∧
        AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ℂ => φs p.1 p.2.1 p.2.2)
          (sectorS κ β₀ β₂ ×ˢ strip σ ×ˢ ball (0 : ℂ) R₀)) ∧
      (∀ θ ∈ strip σ, ∀ z ∈ ball (0 : ℂ) R₀,
        (∀ ζ ∈ sectorU κ β₀ β₂, φu ζ (θ + 2 * π) z = φu ζ θ z) ∧
          ∀ ζ ∈ sectorS κ β₀ β₂, φs ζ (θ + 2 * π) z = φs ζ θ z) ∧
      (∀ θ ∈ strip σ, ∀ z ∈ ball (0 : ℂ) R₀,
        (∀ ζ ∈ sectorU κ β₀ β₂, ‖φu ζ θ z‖ ≤ 4 * C_E / π ^ 3 * ‖z‖ * ‖ζ‖⁻¹ ^ 3) ∧
          ∀ ζ ∈ sectorS κ β₀ β₂, ‖φs ζ θ z‖ ≤ 4 * C_E / π ^ 3 * ‖z‖ * ‖ζ‖⁻¹ ^ 3) ∧
      (∀ θ ∈ strip σ, ∀ z ∈ ball (0 : ℂ) R₀,
        (∀ ζ ∈ sectorU κ β₀ β₂,
          deriv (fun θ' => φu ζ θ' z) θ + deriv (fun ζ' => φu ζ' θ z) ζ
            = deriv (fun ζ' => ζ' ^ 2 * φu ζ' θ z ^ 2 / 8) ζ + 4 * z * g.evalC θ / ζ ^ 3) ∧
          ∀ ζ ∈ sectorS κ β₀ β₂,
            deriv (fun θ' => φs ζ θ' z) θ + deriv (fun ζ' => φs ζ' θ z) ζ
              = deriv (fun ζ' => ζ' ^ 2 * φs ζ' θ z ^ 2 / 8) ζ + 4 * z * g.evalC θ / ζ ^ 3) ∧
      ∀ x : ℝ, κ < x → ∀ θ ∈ strip σ, ∀ z ∈ ball (0 : ℂ) R₀,
        Jlim g x θ z = φu (-(I * x)) θ z - φs (-(I * x)) θ z := by
  obtain ⟨κ₁, h₁, C_E, hκ₁1, hh₁, hCE, -, hsol⟩ :=
    E1_exists hR₀ hg hσ (one_pos : (0 : ℝ) < 1) (one_lt_two : (1 : ℝ) < 2)
  have hκ₁0 : 0 < κ₁ := by linarith
  obtain ⟨κ, hκκ, hFa⟩ := exists_innerFam E2_holds hg hR₀ hκ₁0 hh₁ hCE.le (T := fun h => TSol g h)
    hsol hβ₀ hβ₂
  have Ha := hFa κ le_rfl
  have hconjz : ∀ z ∈ ball (0 : ℂ) R₀, conj z ∈ ball (0 : ℂ) R₀ := fun z hz => conj_mem_ball hz
  refine ⟨κ₁, h₁, C_E, κ, fun ζ θ z => phiLim (fun h => TSol g h) (ζ, θ, z),
    conjPhi (phiLim fun h => TSol g h), hh₁, by linarith, hsol,
    fun ζ hζ θ hθ z hz => (Ha.tendsto_phi hζ hθ hz).2, fun ζ θ z => rfl, ⟨?_, ?_⟩,
    fun θ hθ z hz => ⟨fun ζ hζ => Ha.periodic_phi hζ hθ hz, fun ζ hζ => ?_⟩,
    fun θ hθ z hz => ⟨fun ζ hζ => Ha.norm_phi_le hζ hθ hz, fun ζ hζ => ?_⟩,
    fun θ hθ z hz => ⟨fun ζ hζ => Ha.eq_11_4 hζ hθ hz, fun ζ hζ =>
      conjPhi_eq_11_4 (Ha.eq_11_4 hζ (neg_conj_mem_strip hθ) (hconjz z hz))⟩,
    fun x hx θ hθ z hz => Jlim_eq hg Ha hx hθ hz⟩
  · rintro ⟨ζ, θ, z⟩ ⟨hζ, hθ, hz⟩
    exact Ha.analyticAt_phi hζ hθ hz
  · exact conjPhi_analytic fun ζ hζ θ hθ z hz => Ha.analyticAt_phi hζ hθ hz
  · have hθ' : θ + 2 * π ∈ strip σ := by
      change |(θ + 2 * π).im| < σ
      have e : (θ + 2 * (π : ℂ)).im = θ.im := by simp
      rw [e]
      exact hθ
    have h2 := Ha.periodic_phi hζ (neg_conj_mem_strip hθ') (hconjz z hz)
    have e : -conj (θ + 2 * (π : ℂ)) + 2 * π = -conj θ := by
      rw [map_add, map_mul, Complex.conj_ofReal, map_ofNat]
      ring
    rw [e] at h2
    unfold conjPhi
    rw [h2]
  · unfold conjPhi
    rw [Complex.norm_conj]
    have h1 := Ha.norm_phi_le hζ (neg_conj_mem_strip hθ) (hconjz z hz)
    rwa [Complex.norm_conj, norm_neg, Complex.norm_conj] at h1

open scoped Nat in
/-- **Lemma 11.4**, formula (11.11): for `M`, `p` with zero mean let `φ^u`, `φ^s` be the functions
of Lemma 11.2 for all the profiles `M + tp`: `φ^u` is the limit (11.2) for the solution of (E1), and
`φ^s(ζ, θ; z) = conj φ^u(-ζ̄, -θ̄; z̄)` (they are collected in `H`, with `χ = χ[z(M + tp)]`). Then
for every `k` the map `t ↦ [z^k] χ[z(M + tp)]` is a polynomial of degree at most `k`, and its
coefficient of `t` is `lim_{x → ∞} (-i e^x) ∂_x [B^u_k - B^s_k]^{[1]}(x)`, where the series `B^b` of
(11.10) is built from these functions. -/
theorem lemma_11_4 {M p : TrigPoly} (hM0 : M.MeanZero) (hp0 : p.MeanZero) :
    ∃ H : ∀ t : ℝ, H1 (fun θ => M.evalC θ + t * p.evalC θ),
      (∀ t : ℝ, (H t).R₀ = 1 ∧ (H t).χ = chiStokes (M.line p t) ∧
        (∀ ζ ∈ sectorU (H t).κ (H t).β₀ (H t).β₂, ∀ θ ∈ strip (H t).σ, ∀ z ∈ ball (0 : ℂ) 1,
          Tendsto (fun h : ℝ => (h : ℂ) ^ 2
            * deriv (fun u => TSol (M.line p t) h u θ z) (I * (aSing : ℂ) + h * ζ)) (𝓝[>] 0)
            (𝓝 (-4 / ζ ^ 2 + (H t).φu ζ θ z))) ∧
        ∀ ζ θ z : ℂ, (H t).φs ζ θ z = conj ((H t).φu (-conj ζ) (-conj θ) (conj z))) ∧
      ∀ k : ℕ, ∃ P : Polynomial ℂ, P.natDegree ≤ k ∧
        (∀ t : ℝ, iteratedDeriv k (chiStokes (M.line p t)) 0 / (k ! : ℂ) = P.eval (t : ℂ)) ∧
        Tendsto (fun x : ℝ => -I * Real.exp x * deriv (fun y : ℝ =>
            (2 * π : ℂ)⁻¹ * mode 1 (fun θ => (solU H).B k y θ - (solS H).B k y θ)) x)
          atTop (𝓝 (P.coeff 1)) := by
  obtain ⟨H, hH⟩ := exists_H1_line_lim E2_holds hM0 hp0
  refine ⟨H, hH, fun k => ?_⟩
  obtain ⟨P, hdeg, hval, hlim⟩ := lemma_11_4_B H k
  refine ⟨P, hdeg, fun t => ?_, hlim⟩
  rw [← hval t, (hH t).2.1]
  exact (coeffZ_eq_iteratedDeriv (chiStokes_entire E2_holds (meanZero_line hM0 hp0 t))
    (H t).rc_pos k).symm

open scoped Nat in
/-- **Proposition 11.1.** Let `M` have zero mean, let all its frequencies be multiples of an integer
`N ≥ 2`, and let `p` have zero mean. Then
* the functions `Ŷ^{[n]}_{(j)}`, `Ê^{[n]}_{(j)}` are analytic in `Ω_N = ℂ ∖ {s ∈ ℝ : |s| ≥ N}` and
  polynomially bounded on the sets `Σ_δ` (the class `𝔸_N`), and they are zero for `n ∉ Nℤ`;
* for every `k ≥ 1` the map `t ↦ [z^k] χ[z(M + tp)]` is a polynomial whose coefficient of `t` is
  `4π Σ_m p̂_m Ê^{[1-m]}_{(k-1)}(1)` (formula (11.1)).
For `N = 2` these are the functions of Definition 1.1 (`YC_EhatC_ofReal`). -/
theorem prop_11_1 {M p : TrigPoly} {N : ℕ} (hN : 2 ≤ N) (hM0 : M.MeanZero) (hM : M.PeriodN N)
    (hp0 : p.MeanZero) :
    (∀ (j : ℕ) (n : ℤ), (DifferentiableOn ℂ (YC M j n) (Omega N) ∧
        DifferentiableOn ℂ (EhatC M j n) (Omega N)) ∧
      (ClassA N (YC M j n) ∧ ClassA N (EhatC M j n)) ∧
      (¬((N : ℤ) ∣ n) → YC M j n = (fun _ => 0) ∧ EhatC M j n = fun _ => 0)) ∧
    ∀ k : ℕ, 1 ≤ k → ∃ P : Polynomial ℂ, P.natDegree ≤ k ∧
      (∀ t : ℝ, iteratedDeriv k (chiStokes (M.line p t)) 0 / (k ! : ℂ) = P.eval (t : ℂ)) ∧
      P.coeff 1 = 4 * π * ∑ m ∈ Finset.Icc (-(p.deg : ℤ)) p.deg,
        (p.coeff m : ℂ) * EhatC M (k - 1) (1 - m) 1 := by
  refine ⟨fun j n => ?_, fun k hk => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := prop_11_1_analytic (N := N) (by omega) hM j n
    exact ⟨⟨h1.diff, h2.diff⟩, ⟨h1, h2⟩, h3⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact prop_11_1_chiStokes E2_holds hM0 ⟨N, hN, hM⟩ hp0 j

end Separatrix.Main
