module

public import Separatrix.Dynamics.Main
public import Separatrix.Dynamics.Lemma92TSol
public import Separatrix.Dynamics.Prop86TSol

/-!
# Sections 8 and 9 without hypotheses

Statement (E2) is proved (`Dynamics/E2Proof.lean`), so the results of Sections 8 and 9 that were
derived from it hold without hypotheses. `g`, `M` are real even trigonometric polynomials with zero
mean, `p` has odd harmonics, `M` has the period `π`.

* `Main.cor_8_3`: **Corollary 8.3**; `Main.def_8_4`: **Definition 8.4**, the existence of the limit;
* `Main.prop_8_6`: **Proposition 8.6**;
* `Main.lemma_9_2`: **Lemma 9.2**, items 1–3; `Main.cor_9_4`: **Corollary 9.4**.

Lemma 8.2 is in `Dynamics/PaperLemma82.lean`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Main

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
  Separatrix.Dynamics
open scoped Real

/-- **Corollary 8.3**: the function `z ↦ χ[zg]` is entire. -/
theorem cor_8_3 {g : TrigPoly} (hg : g.MeanZero) : Differentiable ℂ (chiStokes g) :=
  chiStokes_entire E2_holds hg

/-- **Definition 8.4**: the limit `χ[zg] = lim_{x → +∞} i e^x 𝓙^{[1]}(x; z)` (formula (8.8)) exists
for every `z`; it is also the limit of the normalized fast entries `U_h(zg)` as `h → 0+`. -/
theorem def_8_4 {g : TrigPoly} (hg : g.MeanZero) (z : ℂ) :
    Tendsto (fun x : ℝ => I * (Real.exp x : ℂ) * fcoeff (fun θ => Jlim g x θ z) 1) atTop
        (𝓝 (chiStokes g z)) ∧
      Tendsto (fun h : ℝ => Uh g h z) (𝓝[>] 0) (𝓝 (chiStokes g z)) :=
  chiStokes_spec E2_holds hg z

/-- **Proposition 8.6** (the normalization): `[z¹] χ[zg] = 4π ĝ₁`. -/
theorem prop_8_6 {g : TrigPoly} (hg : g.MeanZero) :
    deriv (chiStokes g) 0 = ((4 * π * g.coeff 1 : ℝ) : ℂ) :=
  prop_8_6_TSol E2_holds hg

/-- **The two forms of `G_h`** (Lemma 9.2, item 2): `∂_r U_h(zM + rp)|_{r = 0}` is the function
(9.8) for every family `W` of background label trajectories with `κh < a`. -/
theorem Gh92_eq_of_W {M p : TrigPoly} (hM0 : M.MeanZero) (hp : p.OddHarmonics) {R : ℝ}
    (hR : 0 < R) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ κ : ℝ, κ * h < aSing →
      ∀ W : ℂ × ℂ × ℂ → ℝ → ℂ, IsLabelFam M R 1 1 3 κ h W → ∀ z : ℂ, ‖z‖ ≤ R →
        Gh92 M p h z = Gh_fun p W h z := by
  have ha0 : 0 < aSing := by linarith [one_le_aSing]
  obtain ⟨κ₁, h₁, Cw, hκ₁, hh₁, hCw, hzr⟩ := exists_zrFacts hM0 (OddHarmonics.meanZero hp)
    (R₀ := R) (σ := 1) (ϱ₁ := 1) (ϱ₂ := 3 + 1) hR one_pos one_pos (by norm_num)
  obtain ⟨κS, h₃, hh₃, hEal⟩ := Eu_along_TSol hR hM0 (σ := 1) one_pos (ϱ₁ := 1) one_pos
    (tS := 3) (by norm_num)
  obtain ⟨κ₂, h₄, C_E, -, hh₄, hCE, hCEh, hsol⟩ :=
    E1_exists hR hM0 one_pos (one_pos : (0 : ℝ) < 1) (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨κ', hκ'⟩ : ∃ x, x = max κS 1 := ⟨_, rfl⟩
  have hκ'S : κS ≤ κ' := hκ' ▸ le_max_left _ _
  have hκ'0 : 0 < κ' := lt_of_lt_of_le one_pos (hκ' ▸ le_max_right _ _)
  refine ⟨min h₁ (min (min h₃ h₄) (aSing / κ')), by positivity,
    fun h hh hlt κ hκh W hW z hzR => ?_⟩
  have hlt₁ : h < h₁ := hlt.trans_le (min_le_left _ _)
  have hlB := hlt.trans_le (min_le_right _ _)
  have hlt₃ : h < h₃ := (hlB.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
  have hlt₄ : h < h₄ := (hlB.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
  have hκ'a : κ' * h < aSing := by
    have h1 := hlB.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ hκ'0] at h1
    linarith
  obtain ⟨hκ₁h, H⟩ := hzr h hh hlt₁
  have h0U : (0 : ℂ) ∈ Uset (1 / 8) κ h := UsetO_subset κ h (zero_mem_UsetO hκh)
  have h0U' : (0 : ℂ) ∈ Uset (1 / 8) κ' h := UsetO_subset κ' h (zero_mem_UsetO hκ'a)
  refine Gh92_eq H hp one_pos hh hCw one_pos (by norm_num) (by positivity) hκ₁h hW h0U hzR
    (fun θ hθ t ht => ?_) (fun u hu θ hθ => ?_)
  · obtain ⟨-, -, -, hre, htb⟩ := hW.1 0 h0U θ hθ z hzR
    refine hEal κ' hκ'S h hh hlt₃ 0 h0U' z hzR (W (0, θ, z)) (fun s hs => ?_) (fun s hs => ?_)
      (θ + t / h) ?_ t ht
    · refine (htb s hs).trans ((min_le_left _ _).trans ?_)
      have h1 : 0 ≤ dltU 0 := by
        have : dltU 0 = aSing := by simp [dltU]
        rw [this]
        exact ha0.le
      linarith [abs_nonneg s]
    · linarith [hre s hs]
    · change |(θ + (t : ℂ) / h).im| < 1
      rw [← Complex.ofReal_div, Complex.add_im, Complex.ofReal_im, add_zero]
      exact hθ
  · refine ((hsol h hh hlt₄).bound_loc u hu θ hθ z hzR).trans ?_
    calc C_E * ‖z‖ * h ≤ C_E * R * h₄ := by gcongr
      _ ≤ 1 / 10 := hCEh

open scoped Nat in
/-- **Lemma 9.2.** `G_h(z) = ∂_r U_h(zM + rp)|_{r = 0}` (`Gh92`), where `U_h(zM + rp)` (`Ucal`) is
constructed for the complex profile `zM + rp`; for the profiles `z(M + tp)` with real `t` this is
the function `U_h` of Section 8, `U_h(z(M + tp)) = Ucal(z, tz)` (`Uh_line_eq`).
1. For every `R` and small `h` the function `G_h` is analytic and bounded by `C₁₀` on `|z| < R`.
2. It is the function `G_h(z) = -∂²_θ R_p(0, 0; z)/(2 L_h)` of (9.8) (`Gh_fun`) for every family of
   background label trajectories.
3. As `h → 0+` the functions `G_h` converge locally uniformly on `ℂ` to an entire function
   `G_{M,p}`; `[z^{k+1}] χ[z(M + tp)]` is a polynomial in `t` of degree at most `k + 1`, and its
   coefficient of `t` is `[z^k] G_{M,p}` (formula (9.10)). -/
theorem lemma_9_2 {M p : TrigPoly} (hM0 : M.MeanZero) (hM : M.PeriodPi) (hp : p.OddHarmonics) :
    (∀ R : ℝ, 0 < R → ∃ C₁₀ h₁ : ℝ, 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ →
      DifferentiableOn ℂ (Gh92 M p h) (ball 0 R) ∧
        ∀ z ∈ ball (0 : ℂ) R, ‖Gh92 M p h z‖ ≤ C₁₀) ∧
    (∀ R : ℝ, 0 < R → ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ κ : ℝ, κ * h < aSing →
      ∀ W : ℂ × ℂ × ℂ → ℝ → ℂ, IsLabelFam M R 1 1 3 κ h W → ∀ z : ℂ, ‖z‖ ≤ R →
        Gh92 M p h z = Gh_fun p W h z) ∧
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
      (∀ R : ℝ, 0 < R → TendstoLocallyUniformlyOn (Gh92 M p) G (𝓝[>] 0) (ball 0 R)) ∧
      ∀ k : ℕ, ∃ P : Polynomial ℂ, P.natDegree ≤ k + 1 ∧
        (∀ t : ℝ, iteratedDeriv (k + 1) (chiStokes (M.line p t)) 0 / ((k + 1) ! : ℂ)
          = P.eval (t : ℂ)) ∧
        iteratedDeriv k G 0 / (k ! : ℂ) = P.coeff 1 := by
  refine ⟨fun R hR => Gh92_item1 hM0 hM hp hR, fun R hR => Gh92_eq_of_W hM0 hp hR, ?_⟩
  obtain ⟨G, hG, hconv, htay⟩ := lemma_9_2_item3_TSol E2_holds hM0 hM hp
  refine ⟨G, hG, hconv, fun k => ?_⟩
  obtain ⟨P, hdeg, hP, -⟩ := theorem_4_item_2_chiStokes E2_holds hM0 hM hp k
  exact ⟨P, hdeg, hP, htay k P hP⟩

/-- **Corollary 9.4**: `G_{M,p}(0) = 4π p̂₁`, where `G_{M,p}` is the limit of Lemma 9.2, item 3,
which for real `μ` is the sum of the series (1.12) of Definition 1.1. -/
theorem cor_9_4 {M p : TrigPoly} (hM0 : M.MeanZero) (hM : M.PeriodPi) (hp : p.OddHarmonics) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ (∀ μ : ℝ, (Gfun M p μ : ℂ) = G μ) ∧
      G 0 = 4 * π * (p.coeff 1 : ℂ) ∧
      ∀ R : ℝ, 0 < R → TendstoLocallyUniformlyOn (Gh92 M p) G (𝓝[>] 0) (ball 0 R) := by
  obtain ⟨G, hG, -, h1, h2, h3⟩ := theorem_4_item_1_TSol E2_holds hM0 hM hp
  exact ⟨G, hG, fun μ => (h1 μ).2, h2, h3⟩

end Separatrix.Main
