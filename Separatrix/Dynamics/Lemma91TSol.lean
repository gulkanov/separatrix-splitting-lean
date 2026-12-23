module

public import Separatrix.Dynamics.Lemma91Core
public import Separatrix.Dynamics.Lemma91Eq96
public import Separatrix.Dynamics.Theorem1

/-!
# Lemma 9.1 for the solution of (E1)

**Lemma 9.1**: for a background `zg` with `g` of period `π`, the harmonic
`φ = e^{i(jx + ℓθ)}` with odd `ℓ` and complex `|ν| ≤ ν₁`, `|j| ν₁ ≤ 1/4`, the first variation
`R_φ = 𝒫^u - 𝒫^s` of (9.1)–(9.2) satisfies `|R_φ(0, α)| ≤ C₉ L_h` for `|Im x|, |Im θ| < ρ₂/8`.
Steps 1 and 2 are in `Lemma91Step1.lean`–`Lemma91Eq96.lean`, Steps 3–5 in `Lemma91Core.lean`; here
their hypotheses are verified for `R(u, θ) = R_φ(u, 0, θ)`.

* `IsLabelFam`: the properties that determine the family `W(u, θ, z)` of background label
  trajectories (`label_traj_gen_unique_TSol`), and its analyticity.
* `lemma_9_1_step1_P_of_W`: `|𝒫^u|, |𝒫^s| ≤ C/δ(u)` on `𝒰^{1/8}_κ`.
* `Pu_fun_anti_of_W`: `𝒫^b(u, x, θ + π) = -𝒫^b(u, x, θ)` for odd `ℓ` and a background of period
  `π` (Step 3: by the uniqueness of the trajectories).
* `Pu_fun_x`, `Ps_fun_x`: `𝒫^b(u, x, θ) = e^{ijx} 𝒫^b(u, 0, θ)`.
* `srcA_Rvar`: equation (9.5) at `x = 0` for `R(u, θ) = R_φ(u, 0, θ)` (`Rvar`).
* `varInput_Rvar`: the input of Steps 3–5 for `R` (Lemma 8.1(4) with `N = 2` gives (9.6)).
* `lemma_9_1_of_W`, `lemma_9_1_TSol`: **Lemma 9.1**.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric MeasureTheory Separatrix.Borel Separatrix.Laplace
open scoped Real

/-- **The family `W(u, θ, z)` of background label trajectories** on `𝒰^{1/8}_κ × 𝕋_σ`, `|z| ≤ R₀`:
`W(0) = u`, `W' = 1 + E^u(W, θ + t/h)` for `t ≤ 0`, the bounds of Lemma 5.1 on `[-t_*, 0]` and
`Re W → -∞` beyond (these properties determine `W`), and the analyticity in `(u, θ, z)`. -/
def IsLabelFam (g : TrigPoly) (R₀ σ ϱ₁ tS κ h : ℝ) (W : ℂ × ℂ × ℂ → ℝ → ℂ) : Prop :=
  (∀ u₀ ∈ Uset (1 / 8) κ h, ∀ θ ∈ strip σ, ∀ z : ℂ, ‖z‖ ≤ R₀ →
    W (u₀, θ, z) 0 = u₀ ∧
    (∀ t ≤ 0, HasDerivAt (W (u₀, θ, z))
      (1 + Eu (TSol g h) (W (u₀, θ, z) t) (θ + t / h) z) t) ∧
    (∀ t ∈ Icc (-tS) 0, ‖psi0 (W (u₀, θ, z) t)‖ ≤ 8 * (aSing + tS) / (dltU u₀ + |t|)) ∧
    (∀ t ≤ -tS, (W (u₀, θ, z) t).re ≤ -ϱ₁ - 1 + 9 / 10 * (t + tS)) ∧
    ∀ t ∈ Icc (-tS) 0, ‖W (u₀, θ, z) t - u₀ - t‖ ≤ min ((dltU u₀ + |t|) / 16) (1 / 20)) ∧
  ∀ t ≤ 0, AnalyticOnNhd ℂ (fun p => W p t) (UsetO κ h ×ˢ (strip σ ×ˢ ball (0 : ℂ) R₀))

/-- **Lemma 9.1, Step 1, for the functions of (9.1)**: `|𝒫^u|, |𝒫^s| ≤ C/δ(u)` on
`𝒰^{1/8}_κ × 𝕋_σ × 𝕋_σ`, uniformly in `h`, `|z| ≤ R₀` and complex `|ν| ≤ ν₁`. -/
theorem lemma_9_1_step1_P_of_W {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    {σ ϱ₁ tS : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (htS : ϱ₁ + 2 ≤ tS) (j ℓ : ℤ) {ν₁ : ℝ}
    (hν₁ : |(j : ℝ)| * ν₁ ≤ 1 / 4) :
    ∃ κS h₃ C : ℝ, 0 < h₃ ∧ 0 ≤ C ∧ ∀ κ : ℝ, κS ≤ κ → ∀ h : ℝ, 0 < h → h < h₃ →
      ∀ W : ℂ × ℂ × ℂ → ℝ → ℂ, IsLabelFam g R₀ σ ϱ₁ tS κ h W →
        ∀ z : ℂ, ‖z‖ ≤ R₀ → ∀ ν : ℂ, ‖ν‖ ≤ ν₁ →
          ∀ u ∈ Uset (1 / 8) κ h, ∀ x ∈ strip σ, ∀ θ ∈ strip σ,
            ‖Pu_fun W j ℓ ν h z (u, x, θ)‖ ≤ C / dltU u ∧
            ‖Ps_fun W j ℓ ν h z (u, x, θ)‖ ≤ C / dltU u := by
  obtain ⟨κS₁, h₁, C₁, hh₁, hall⟩ := lemma_9_1_step1_all_TSol hR₀ hg hσ hϱ₁ htS j ℓ hν₁
  obtain ⟨κS₂, h₂, C₂, hh₂, hall'⟩ := lemma_9_1_step1_all_TSol hR₀ hg hσ hϱ₁ htS j (-ℓ) hν₁
  obtain ⟨Cm, hCm⟩ : ∃ x : ℝ, x = max (max C₁ C₂) 0 := ⟨_, rfl⟩
  have hCm0 : 0 ≤ Cm := hCm ▸ le_max_right _ _
  refine ⟨max (max κS₁ κS₂) 1, min h₁ h₂, Cm, lt_min hh₁ hh₂, hCm0, ?_⟩
  intro κ hκ h hh hlt W hW z hz ν hν u hu x hx θ hθ
  have hκ1 : κS₁ ≤ κ := ((le_max_left _ _).trans (le_max_left _ _)).trans hκ
  have hκ2 : κS₂ ≤ κ := ((le_max_right _ _).trans (le_max_left _ _)).trans hκ
  have hκ3 : 1 ≤ κ := (le_max_right _ _).trans hκ
  have hκh : 0 < κ * h := mul_pos (by linarith) hh
  have hδ : 0 < dltU u := lt_of_lt_of_le hκh hu.1
  have hθ' : -θ ∈ strip σ := by
    change |(-θ).im| < σ
    rw [Complex.neg_im, abs_neg]
    exact hθ
  have hxi : |x.im| ≤ σ := le_of_lt hx
  constructor
  · obtain ⟨h0, hd, -, hre, htb⟩ := hW.1 u hu θ hθ z hz
    have h1 := hall κ hκ1 h hh (hlt.trans_le (min_le_left _ _)) u hu θ hθ z hz (W (u, θ, z)) h0 hd
      (fun t ht => ((htb t ht).trans (min_le_left _ _)).trans (by linarith [abs_nonneg t]))
      (fun t ht => by linarith [hre t ht]) x ν hxi hν
    refine h1.trans (div_le_div_of_nonneg_right ?_ hδ.le)
    rw [hCm]
    exact (le_max_left _ _).trans (le_max_left _ _)
  · have hu' := neg_mem_Uset hu
    obtain ⟨h0, hd, -, hre, htb⟩ := hW.1 (-u) hu' (-θ) hθ' z hz
    have hδ' : 0 < dltU (-u) := by rwa [dltU_neg]
    have h1 := hall' κ hκ2 h hh (hlt.trans_le (min_le_right _ _)) (-u) hu' (-θ) hθ' z hz
      (W (-u, -θ, z)) h0 hd
      (fun t ht => ((htb t ht).trans (min_le_left _ _)).trans (by linarith [abs_nonneg t]))
      (fun t ht => by linarith [hre t ht]) x (-ν) hxi (by rwa [norm_neg])
    rw [dltU_neg] at h1
    rw [Ps_fun_eq, norm_neg, reflUX_apply]
    refine h1.trans (div_le_div_of_nonneg_right ?_ hδ.le)
    rw [hCm]
    exact (le_max_right _ _).trans (le_max_left _ _)

/-- `e^{iℓ(θ + π + s)} = -e^{iℓ(θ + s)}` for odd `ℓ`. -/
theorem cexp_mode_add_pi {ℓ : ℤ} (hℓ : Odd ℓ) (A θ s : ℂ) :
    cexp (I * (A + ℓ * (θ + π + s))) = -cexp (I * (A + ℓ * (θ + s))) := by
  obtain ⟨m, hm⟩ := hℓ
  have e : I * (A + ℓ * (θ + π + s))
      = I * (A + ℓ * (θ + s)) + ((m : ℤ) : ℂ) * (2 * π * I) + π * I := by
    rw [hm]
    push_cast
    ring
  rw [e, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
  ring

/-- **The shift `θ ↦ θ + π` changes the sign of `𝒫^u` and `𝒫^s`** for odd `ℓ` and a background of
period `π`: by uniqueness the label trajectories with the phases `θ` and `θ + π` coincide. -/
theorem Pu_fun_anti_of_W {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    (hg2 : g.PeriodN 2) {σ ϱ₁ tS : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (htS : ϱ₁ + 2 ≤ tS) :
    ∃ κS h₃ : ℝ, 0 < h₃ ∧ ∀ κ : ℝ, κS ≤ κ → ∀ h : ℝ, 0 < h → h < h₃ →
      ∀ W : ℂ × ℂ × ℂ → ℝ → ℂ, IsLabelFam g R₀ σ ϱ₁ tS κ h W →
        ∀ z : ℂ, ‖z‖ ≤ R₀ → ∀ (j ℓ : ℤ) (ν : ℂ), Odd ℓ →
          ∀ u ∈ Uset (1 / 8) κ h, ∀ x : ℂ, ∀ θ ∈ strip σ,
            Pu_fun W j ℓ ν h z (u, x, θ + π) = -Pu_fun W j ℓ ν h z (u, x, θ) ∧
            Ps_fun W j ℓ ν h z (u, x, θ + π) = -Ps_fun W j ℓ ν h z (u, x, θ) := by
  obtain ⟨κS, h₃, hh₃, huniq⟩ := label_traj_gen_unique_TSol hR₀ hg hσ hϱ₁ htS
  refine ⟨max κS 1, h₃, hh₃, ?_⟩
  intro κ hκ' h hh hlt W hW z hz
  have hκ : κS ≤ κ := (le_max_left _ _).trans hκ'
  have hκ1 : 1 ≤ κ := (le_max_right _ _).trans hκ'
  have hδ : ∀ u ∈ Uset (1 / 8) κ h, 0 ≤ dltU u := fun u hu =>
    (mul_nonneg (by linarith) hh.le).trans hu.1
  have hstrip : ∀ θ ∈ strip σ, θ + π ∈ strip σ := fun θ hθ => by
    have h1 : |θ.im| < σ := hθ
    change |(θ + (π : ℂ)).im| < σ
    simpa using h1
  -- the trajectories with the phases `θ` and `θ + π` coincide
  have hWW : ∀ u ∈ Uset (1 / 8) κ h, ∀ θ ∈ strip σ, ∀ t : ℝ, t ≤ 0 →
      W (u, θ + π, z) t = W (u, θ, z) t := by
    intro u hu θ hθ
    obtain ⟨h0, hd, -, hre, htb⟩ := hW.1 u hu θ hθ z hz
    obtain ⟨h0', hd', -, hre', htb'⟩ := hW.1 u hu (θ + π) (hstrip θ hθ) z hz
    refine huniq κ hκ h hh hlt u hu θ hθ z hz (W (u, θ + π, z)) (W (u, θ, z)) h0' h0 ?_ hd
      (fun t ht => ((htb' t ht).trans (min_le_left _ _)).trans
        (by linarith [abs_nonneg t, hδ u hu]))
      (fun t ht => ((htb t ht).trans (min_le_left _ _)).trans
        (by linarith [abs_nonneg t, hδ u hu]))
      (fun t ht => by linarith [hre' t ht]) (fun t ht => by linarith [hre t ht])
    intro t ht
    have h1 := hd' t ht
    have e : θ + π + (t : ℂ) / h = θ + (t : ℂ) / h + 2 * (π : ℂ) / ((2 : ℕ) : ℂ) := by
      push_cast
      ring
    rwa [e, Eu_TSol_add_two_pi_div two_pos hg2] at h1
  have hPu : ∀ (j ℓ : ℤ) (ν : ℂ), Odd ℓ → ∀ u ∈ Uset (1 / 8) κ h, ∀ x : ℂ, ∀ θ ∈ strip σ,
      Pu_fun W j ℓ ν h z (u, x, θ + π) = -Pu_fun W j ℓ ν h z (u, x, θ) := by
    intro j ℓ ν hℓ u hu x θ hθ
    unfold Pu_fun
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Iic fun t ht => ?_
    simp only
    rw [hWW u hu θ hθ t ht, cexp_mode_add_pi hℓ]
    ring
  intro j ℓ ν hℓ u hu x θ hθ
  refine ⟨hPu j ℓ ν hℓ u hu x θ hθ, ?_⟩
  have hθ' : -θ - π ∈ strip σ := by
    have h1 : |θ.im| < σ := hθ
    change |(-θ - (π : ℂ)).im| < σ
    simpa using h1
  have h1 := hPu j (-ℓ) (-ν) hℓ.neg (-u) (neg_mem_Uset hu) x (-θ - π) hθ'
  rw [sub_add_cancel] at h1
  rw [Ps_fun_eq]
  simp only [reflUX_apply]
  rw [h1, neg_neg, show -(θ + (π : ℂ)) = -θ - π by ring]

/-- `𝒫^u(u, x, θ) = e^{ijx} 𝒫^u(u, 0, θ)`. -/
theorem Pu_fun_x (W : ℂ × ℂ × ℂ → ℝ → ℂ) (j ℓ : ℤ) (ν : ℂ) (h : ℝ) (z u x θ : ℂ) :
    Pu_fun W j ℓ ν h z (u, x, θ) = cexp (I * j * x) * Pu_fun W j ℓ ν h z (u, 0, θ) := by
  unfold Pu_fun
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Iic fun t _ => ?_
  simp only
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- `𝒫^s(u, x, θ) = e^{ijx} 𝒫^s(u, 0, θ)`. -/
theorem Ps_fun_x (W : ℂ × ℂ × ℂ → ℝ → ℂ) (j ℓ : ℤ) (ν : ℂ) (h : ℝ) (z u x θ : ℂ) :
    Ps_fun W j ℓ ν h z (u, x, θ) = cexp (I * j * x) * Ps_fun W j ℓ ν h z (u, 0, θ) := by
  rw [Ps_fun_eq]
  simp only [reflUX_apply]
  rw [Pu_fun_x]
  ring

/-- `R(u, θ) = R_φ(u, 0, θ) = 𝒫^u(u, 0, θ) - 𝒫^s(u, 0, θ)`. -/
def Rvar (W : ℂ × ℂ × ℂ → ℝ → ℂ) (j ℓ : ℤ) (ν : ℂ) (h : ℝ) (z : ℂ) (p : ℂ × ℂ) : ℂ :=
  Pu_fun W j ℓ ν h z (p.1, 0, p.2) - Ps_fun W j ℓ ν h z (p.1, 0, p.2)

/-- The embedding `(u, θ) ↦ (u, 0, θ)`. -/
def insX : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ × ℂ) :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).prod
    ((0 : ℂ × ℂ →L[ℂ] ℂ).prod (ContinuousLinearMap.snd ℂ ℂ ℂ))

theorem insX_apply (p : ℂ × ℂ) : insX p = (p.1, 0, p.2) := rfl

/-- **Equation (9.5) for `R(u, θ) = R_φ(u, 0, θ)`**: since `R_φ = e^{ijx} R`, equation (9.5) at
`x = 0` is `(1 + E) ∂_u R + h^{-1} ∂_θ R + c R = S` with `c = ijν`. -/
theorem srcA_Rvar {g : TrigPoly} {W : ℂ × ℂ × ℂ → ℝ → ℂ} {j ℓ : ℤ} {ν : ℂ} {h : ℝ} {z : ℂ}
    {y : ℝ} {θ S : ℂ}
    (hd : DifferentiableAt ℂ (fun q => Pu_fun W j ℓ ν h z q - Ps_fun W j ℓ ν h z q)
      ((y : ℂ) * I, 0, θ))
    (heq : fderiv ℂ (fun q => Pu_fun W j ℓ ν h z q - Ps_fun W j ℓ ν h z q) ((y : ℂ) * I, 0, θ)
      ((1 + (Eu (TSol g h) ((y : ℂ) * I) θ z + Eu (TSol g h) (-((y : ℂ) * I)) (-θ) z) / 2, ν,
        (1 / h : ℂ)) : ℂ × ℂ × ℂ) = S) :
    srcA g h z (I * j * ν) (Rvar W j ℓ ν h z) y θ = S := by
  set F : ℂ × ℂ × ℂ → ℂ := fun q => Pu_fun W j ℓ ν h z q - Ps_fun W j ℓ ν h z q with hF
  set D := fderiv ℂ F ((y : ℂ) * I, 0, θ) with hD
  have hdF : HasFDerivAt F D (insX ((y : ℂ) * I, θ)) := hd.hasFDerivAt
  have hR : HasFDerivAt (Rvar W j ℓ ν h z) (D.comp insX) ((y : ℂ) * I, θ) :=
    hdF.comp ((y : ℂ) * I, θ) insX.hasFDerivAt
  have hU : partU (Rvar W j ℓ ν h z) ((y : ℂ) * I, θ) = D (1, 0, 0) := by
    unfold partU
    rw [hR.fderiv]
    rfl
  have hTh : partTh (Rvar W j ℓ ν h z) ((y : ℂ) * I, θ) = D (0, 0, 1) := by
    unfold partTh
    rw [hR.fderiv]
    rfl
  -- the derivative in `x`
  have hx1 : HasDerivAt (fun x : ℂ => F ((y : ℂ) * I, x, θ)) (D (0, 1, 0)) 0 := by
    have hc : HasDerivAt (fun x : ℂ => (((y : ℂ) * I, x, θ) : ℂ × ℂ × ℂ))
        ((0 : ℂ), (1 : ℂ), (0 : ℂ)) 0 :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
    exact HasFDerivAt.comp_hasDerivAt_of_eq 0 hd.hasFDerivAt hc rfl
  have hx2 : HasDerivAt (fun x : ℂ => F ((y : ℂ) * I, x, θ))
      (I * j * Rvar W j ℓ ν h z ((y : ℂ) * I, θ)) 0 := by
    have e : (fun x : ℂ => F ((y : ℂ) * I, x, θ))
        = fun x : ℂ => cexp (I * j * x) * Rvar W j ℓ ν h z ((y : ℂ) * I, θ) := by
      funext x
      simp only [hF, Rvar]
      rw [Pu_fun_x, Ps_fun_x]
      ring
    rw [e]
    have h1 : HasDerivAt (fun x : ℂ => I * j * x) (I * j) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (I * (j : ℂ))
    have h2 := h1.cexp.mul_const (Rvar W j ℓ ν h z ((y : ℂ) * I, θ))
    simpa using h2
  have hx := hx1.unique hx2
  have hv : ((1 + (Eu (TSol g h) ((y : ℂ) * I) θ z + Eu (TSol g h) (-((y : ℂ) * I)) (-θ) z) / 2,
      ν, (1 / h : ℂ)) : ℂ × ℂ × ℂ)
      = (1 + (Eu (TSol g h) ((y : ℂ) * I) θ z + Eu (TSol g h) (-((y : ℂ) * I)) (-θ) z) / 2)
          • ((1 : ℂ), (0 : ℂ), (0 : ℂ))
        + ν • ((0 : ℂ), (1 : ℂ), (0 : ℂ)) + (1 / h : ℂ) • ((0 : ℂ), (0 : ℂ), (1 : ℂ)) := by
    ext <;> simp
  rw [hv, map_add, map_add, map_smul, map_smul, map_smul, hx] at heq
  simp only [smul_eq_mul] at heq
  unfold srcA Ebar
  rw [hU, hTh, ← heq]
  ring

/-- The points `iy`, `|y| < a - κ₀ h`, lie in `𝒰°_κ`, `𝒰^{1/8}_κ` and `𝒰^{1/16}_{2κ}` for
`κ₀ ≥ 2κ`, `κ ≥ 0`. -/
theorem seg_mem_Uset {κ κ₀ h y : ℝ} (hh : 0 < h) (hκ : 1 ≤ κ) (hκ₀ : 2 * κ ≤ κ₀)
    (hy : y ∈ Ioo (-(aSing - κ₀ * h)) (aSing - κ₀ * h)) :
    (y : ℂ) * I ∈ UsetO κ h ∧ (y : ℂ) * I ∈ Uset (1 / 8) κ h ∧
      (y : ℂ) * I ∈ Uset (1 / 16) (2 * κ) h ∧ dltU ((y : ℂ) * I) = dlt aSing y := by
  have hd : dltU ((y : ℂ) * I) = dlt aSing y := by simp [dltU, dlt]
  have hre : ((y : ℂ) * I).re = 0 := by simp
  have h1 : κ₀ * h < dlt aSing y := by
    unfold dlt
    have := abs_lt.mpr ⟨hy.1, hy.2⟩
    linarith
  have h2 : 2 * κ * h ≤ κ₀ * h := mul_le_mul_of_nonneg_right hκ₀ hh.le
  have h3 : 0 < κ * h := mul_pos (by linarith) hh
  have h4 : 0 < dlt aSing y := by linarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, hd⟩
  · rw [hd]; linarith
  · rw [hd, hre, abs_zero]; positivity
  · rw [hd]; linarith
  · rw [hd, hre, abs_zero]; positivity
  · rw [hd]; linarith
  · rw [hd, hre, abs_zero]; positivity

/-- **The input of Steps 3–5 for `R = R_φ|_{x = 0}`** and the background trajectories of (E1):
there is `κ_*` such that for `κ ≥ κ_*` and `κ₀ ≥ κ₀_*(κ)` there are `h₉ > 0`, `M_R`, `M_S ≥ 0`
such that for `0 < h < h₉`, every family `W` of background label trajectories, `|z| < R₀` and
`|ν| ≤ ν₁` the function `R` has the properties `VarInput` with `c = ijν`. -/
theorem varInput_Rvar {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    (hg2 : g.PeriodN 2) {σ ϱ₁ tS : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (htS : ϱ₁ + 2 ≤ tS)
    {ρ ς : ℝ} (hρσ : ρ < σ / 2) (hς : 0 < ς) (hςρ : 4 * ς < ρ) (j ℓ : ℤ) (hℓ : Odd ℓ)
    {ν₁ : ℝ} (hν₁ : |(j : ℝ)| * ν₁ ≤ 1 / 4) :
    ∃ κS : ℝ, ∀ κ : ℝ, κS ≤ κ → ∃ κB : ℝ, ∀ κ₀ : ℝ, κB ≤ κ₀ → ∃ h₉ MR MS : ℝ, 0 < h₉ ∧
      0 ≤ MR ∧ 0 ≤ MS ∧ ∀ h : ℝ, 0 < h → h < h₉ → ∀ W : ℂ × ℂ × ℂ → ℝ → ℂ,
        IsLabelFam g R₀ σ ϱ₁ tS κ h W → ∀ z : ℂ, ‖z‖ < R₀ → ∀ ν : ℂ, ‖ν‖ ≤ ν₁ →
          VarInput g h z (aSing - κ₀ * h) (ρ - 3 * ς) (ρ - ς) (I * j * ν) MR MS
            (Rvar W j ℓ ν h z) := by
  have ha1 : 1 ≤ aSing := one_le_aSing
  have ha0 : 0 < aSing := by linarith
  have htS0 : 0 ≤ tS := by linarith
  have hρ : 0 ≤ ρ := by linarith
  obtain ⟨κB, h₂, AE, C₇, hh₂, hAE, hC₇, h84⟩ := lemma_8_1_item4_TSol hR₀ hg two_pos hg2 hσ
    hϱ₁ (lt_add_one ϱ₁) hρ hρσ hς hςρ
  obtain ⟨κ1, h₃, C₁, hh₃, hC₁, hP⟩ := lemma_9_1_step1_P_of_W hR₀ hg hσ hϱ₁ htS j ℓ hν₁
  obtain ⟨κ2, h₄, hh₄, hanti⟩ := Pu_fun_anti_of_W hR₀ hg hg2 hσ hϱ₁ htS
  obtain ⟨κ3, h₅, hh₅, h95⟩ := lemma_9_1_eq_9_5_of_W hR₀ hg hσ hϱ₁ htS j ℓ hν₁
  obtain ⟨κ4, h₆, C₂, hh₆, hC₂, h96⟩ := lemma_9_1_eq_9_6_of_W hR₀ hg hσ hϱ₁ htS j ℓ hν₁
  obtain ⟨κ5, h₇, hh₇, h94s⟩ := lemma_9_1_eq_9_4_stable_of_W hR₀ hg hσ hϱ₁ htS j ℓ hν₁
  refine ⟨max (max (max κ1 κ2) (max κ3 κ4)) (max κ5 1), fun κ hκ => ?_⟩
  have hκA := (le_max_left _ _).trans hκ
  have hκ1 : κ1 ≤ κ := ((le_max_left _ _).trans (le_max_left _ _)).trans hκA
  have hκ2 : κ2 ≤ κ := ((le_max_right _ _).trans (le_max_left _ _)).trans hκA
  have hκ3 : κ3 ≤ κ := ((le_max_left _ _).trans (le_max_right _ _)).trans hκA
  have hκ4 : κ4 ≤ κ := ((le_max_right _ _).trans (le_max_right _ _)).trans hκA
  have hκ5 : κ5 ≤ κ := ((le_max_left _ _).trans (le_max_right _ _)).trans hκ
  have hκ6 : 1 ≤ κ := ((le_max_right _ _).trans (le_max_right _ _)).trans hκ
  refine ⟨max (max κB (2 * κ)) (288 * AE / ς), fun κ₀ hκ₀ => ?_⟩
  have hκB : κB ≤ κ₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hκ₀
  have hκκ : 2 * κ ≤ κ₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hκ₀
  have hκς : 288 * AE ≤ κ₀ * ς := by
    have := (le_max_right _ _).trans hκ₀
    rwa [div_le_iff₀ hς] at this
  have hκ0 : 0 < κ₀ := by linarith
  refine ⟨min (min (min h₂ h₃) (min h₄ h₅)) (min (min h₆ h₇) (min (min (1 / 4) (aSing / κ₀))
    (ς / (64 * aSing)))), 2 * C₁, C₇ * C₂ * Real.exp (2 * (κ₀ + 1)), by positivity,
    by positivity, by positivity, ?_⟩
  intro h hh hlt W hW z hz ν hν
  have hlA := hlt.trans_le (min_le_left _ _)
  have hlB := hlt.trans_le (min_le_right _ _)
  have hlt₂ : h < h₂ := hlA.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hlt₃ : h < h₃ := hlA.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hlt₄ : h < h₄ := hlA.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hlt₅ : h < h₅ := hlA.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hlt₆ : h < h₆ := hlB.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hlt₇ : h < h₇ := hlB.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hlC := hlB.trans_le (min_le_right _ _)
  have hh4 : h ≤ 1 / 4 := (hlC.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le
  have hκa : κ₀ * h ≤ aSing := by
    have := (hlC.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
    rw [le_div_iff₀ hκ0] at this
    linarith
  have hhς : h * (64 * aSing) ≤ ς := by
    have := (hlC.trans_le (min_le_right _ _)).le
    rwa [le_div_iff₀ (by positivity)] at this
  have hAκ : 18 * AE / κ₀ ≤ ς / 16 := by
    rw [div_le_iff₀ hκ0]
    linarith
  have hκh : 0 < κ * h := mul_pos (by linarith) hh
  have hzR : ‖z‖ ≤ R₀ := hz.le
  obtain ⟨-, -, -, -, -, -, -, -, -, hEE⟩ :=
    h84 κ₀ hκB h hh hlt₂ hh4 hκa (by linarith) z hzR
  have hstr : ∀ θ : ℂ, |θ.im| < ρ - ς → θ ∈ strip σ := fun θ hθ => by
    change |θ.im| < σ
    linarith
  have h0σ : (0 : ℂ) ∈ strip σ := by
    change |(0 : ℂ).im| < σ
    simpa using hσ
  have hPu : AnalyticOnNhd ℂ (Pu_fun W j ℓ ν h z) (UsetO κ h ×ˢ (strip σ ×ˢ strip σ)) :=
    lemma_9_1_P_analytic_of_W hϱ₁ htS0 j ℓ hν₁ hκh hW.1 hW.2 hz hν
  obtain ⟨hPs, -⟩ := h94s κ hκ5 h hh hlt₇ W hW.1 hW.2 z hz ν hν
  have hFan : ∀ y ∈ Ioo (-(aSing - κ₀ * h)) (aSing - κ₀ * h), ∀ θ : ℂ, |θ.im| < ρ - ς →
      AnalyticAt ℂ (fun q => Pu_fun W j ℓ ν h z q - Ps_fun W j ℓ ν h z q)
        ((y : ℂ) * I, 0, θ) := by
    intro y hy θ hθ
    have hq : (((y : ℂ) * I, 0, θ) : ℂ × ℂ × ℂ) ∈ UsetO κ h ×ˢ (strip σ ×ˢ strip σ) :=
      ⟨(seg_mem_Uset hh hκ6 hκκ hy).1, h0σ, hstr θ hθ⟩
    exact (hPu _ hq).sub (hPs _ hq)
  refine ⟨fun y hy θ hθ => ?_, fun y hy θ hθ => ?_, fun y hy θ hθ => ?_, fun y hy θ hθ => ?_⟩
  · exact AnalyticAt.comp (g := fun q => Pu_fun W j ℓ ν h z q - Ps_fun W j ℓ ν h z q)
      (f := insX) (x := ((y : ℂ) * I, θ)) (hFan y hy θ hθ) (insX.analyticAt _)
  · obtain ⟨-, hu8, -, -⟩ := seg_mem_Uset hh hκ6 hκκ hy
    obtain ⟨e1, e2⟩ := hanti κ hκ2 h hh hlt₄ W hW z hzR j ℓ ν hℓ _ hu8 0 θ (hstr θ hθ)
    unfold Rvar
    simp only
    rw [e1, e2]
    ring
  · obtain ⟨-, hu8, -, hd⟩ := seg_mem_Uset hh hκ6 hκκ hy
    obtain ⟨e1, e2⟩ := hP κ hκ1 h hh hlt₃ W hW z hzR ν hν _ hu8 0 h0σ θ (hstr θ hθ)
    rw [hd] at e1 e2
    unfold Rvar
    refine (norm_sub_le _ _).trans ((add_le_add e1 e2).trans (le_of_eq ?_))
    ring
  · have hθ' : |θ.im| < ρ - ς := by linarith
    obtain ⟨huO, -, hu16, hd⟩ := seg_mem_Uset hh hκ6 hκκ hy
    rw [srcA_Rvar (hFan y hy θ hθ').differentiableAt (h95 κ hκ3 h hh hlt₅ W hW.1 hW.2 z hz ν hν
      _ huO 0 h0σ θ (hstr θ hθ'))]
    have h1 := h96 κ hκ4 h hh hlt₆ W hW.1 hW.2 z hz ν hν _ hu16 0 h0σ θ (hstr θ hθ') C₇ κ₀
      (by
        rw [hd]
        have := hEE y hy θ hθ
        exact_mod_cast this)
    rw [hd] at h1
    refine h1.trans (le_of_eq ?_)
    ring

/-- **Lemma 9.1 for the solution of (E1)**, for every family `W` of background label trajectories:
for a background `zg`, `g` of period `π`, odd `ℓ`, `|j| ν₁ ≤ 1/4` there is `κ_*` such that for
`κ ≥ κ_*` there are `h₉ > 0` and `C₉` with `|R_φ(0, x, θ)| ≤ C₉ L_h`, `R_φ = 𝒫^u - 𝒫^s`, for
`0 < h < h₉`, `|z| < R₀`, complex `|ν| ≤ ν₁` and `|Im x|, |Im θ| < ρ₂/8`, `ρ₂ = ρ - 3ς`. -/
theorem lemma_9_1_of_W {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    (hg2 : g.PeriodN 2) {σ ϱ₁ tS : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (htS : ϱ₁ + 2 ≤ tS)
    {ρ ς : ℝ} (hρσ : ρ < σ / 2) (hς : 0 < ς) (hςρ : 4 * ς < ρ) (j ℓ : ℤ) (hℓ : Odd ℓ)
    {ν₁ : ℝ} (hν₁ : |(j : ℝ)| * ν₁ ≤ 1 / 4) :
    ∃ κS : ℝ, ∀ κ : ℝ, κS ≤ κ → ∃ h₉ C₉ : ℝ, 0 < h₉ ∧ 0 ≤ C₉ ∧ ∀ h : ℝ, 0 < h → h < h₉ →
      ∀ W : ℂ × ℂ × ℂ → ℝ → ℂ, IsLabelFam g R₀ σ ϱ₁ tS κ h W → ∀ z : ℂ, ‖z‖ < R₀ →
        ∀ ν : ℂ, ‖ν‖ ≤ ν₁ → ∀ x θ : ℂ, |x.im| < (ρ - 3 * ς) / 8 → |θ.im| < (ρ - 3 * ς) / 8 →
          ‖Pu_fun W j ℓ ν h z (0, x, θ) - Ps_fun W j ℓ ν h z (0, x, θ)‖ ≤ C₉ * Lh h := by
  have ha1 : 1 ≤ aSing := one_le_aSing
  have ha0 : 0 < aSing := by linarith
  have hr0 : 0 < ρ - 3 * ς := by linarith
  obtain ⟨κA, KA, -, hA⟩ := oneAngle_TSol hR₀ hg hσ hρσ hς hςρ
  obtain ⟨κS, hV⟩ := varInput_Rvar hR₀ hg hg2 hσ hϱ₁ htS hρσ hς hςρ j ℓ hℓ hν₁
  refine ⟨κS, fun κ hκ => ?_⟩
  obtain ⟨κB, hV'⟩ := hV κ hκ
  obtain ⟨κ₀, hκ₀⟩ : ∃ x : ℝ, x = max (max κA κB) 1 := ⟨_, rfl⟩
  have hκA : κA ≤ κ₀ := hκ₀ ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hκB : κB ≤ κ₀ := hκ₀ ▸ (le_max_right _ _).trans (le_max_left _ _)
  have hκ1 : 1 ≤ κ₀ := hκ₀ ▸ le_max_right _ _
  obtain ⟨h₁, hh₁, hA'⟩ := hA κ₀ hκA
  obtain ⟨h₂, MR, MS, hh₂, hMR, hMS, hV''⟩ := hV' κ₀ hκB
  have hc1 : 0 ≤ cConst1 ((ρ - 3 * ς) / 24) := tsum_nonneg fun n => (Real.exp_pos _).le
  obtain ⟨K, hK⟩ : ∃ x : ℝ, x = Real.exp 1
      * ((2 * (1 + Real.exp 1 * MR + 2 * Real.exp 1 * MS) ^ 2 / (κ₀ + 1)
          + (1 + Real.exp 1 * MR + 2 * Real.exp 1 * MS))
        * (Real.exp (κ₀ + 1) + 1) * cConst1 ((ρ - 3 * ς) / 24)) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  refine ⟨min (min h₁ h₂) (min (aSing / (κ₀ + 1)) (1 / (ρ - 3 * ς))),
    Real.exp (|(j : ℝ)| * ((ρ - 3 * ς) / 8)) * K, by positivity, by positivity, ?_⟩
  intro h hh hlt W hW z hz ν hν x θ hx hθ
  have hlt₁ : h < h₁ := hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hlt₂ : h < h₂ := hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hκh : (κ₀ + 1) * h ≤ aSing := by
    have := (hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
    rw [le_div_iff₀ (by linarith)] at this
    linarith
  have hrh : (ρ - 3 * ς) * h ≤ 1 := by
    have := (hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
    rw [le_div_iff₀ hr0] at this
    linarith
  obtain ⟨a, W₀, H₀, hOA⟩ := hA' h hh hlt₁ z hz.le
  have hVI := hV'' h hh hlt₂ W hW z hz ν hν
  have hc : ‖I * (j : ℂ) * ν‖ ≤ 1 / 4 := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
    exact (mul_le_mul_of_nonneg_left hν (abs_nonneg _)).trans hν₁
  have h1 := lemma_9_1_core hOA hh (by linarith) hκh hr0 hrh hc hg2 hMR hMS hVI hθ
  have e : Pu_fun W j ℓ ν h z (0, x, θ) - Ps_fun W j ℓ ν h z (0, x, θ)
      = cexp (I * j * x) * Rvar W j ℓ ν h z (0, θ) := by
    unfold Rvar
    simp only
    rw [Pu_fun_x, Ps_fun_x W j ℓ ν h z 0 x θ]
    ring
  have h2 : ‖cexp (I * j * x)‖ ≤ Real.exp (|(j : ℝ)| * ((ρ - 3 * ς) / 8)) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre : (I * (j : ℂ) * x).re = -((j : ℝ) * x.im) := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre]
    calc -((j : ℝ) * x.im) ≤ |(j : ℝ) * x.im| := neg_le_abs _
      _ = |(j : ℝ)| * |x.im| := abs_mul _ _
      _ ≤ |(j : ℝ)| * ((ρ - 3 * ς) / 8) := by gcongr
  rw [e, norm_mul]
  calc ‖cexp (I * j * x)‖ * ‖Rvar W j ℓ ν h z (0, θ)‖
      ≤ Real.exp (|(j : ℝ)| * ((ρ - 3 * ς) / 8)) * (K * Lh h) := by
        refine mul_le_mul h2 (h1.trans (le_of_eq ?_)) (norm_nonneg _) (Real.exp_pos _).le
        rw [hK]
        unfold Lh
        ring
    _ = Real.exp (|(j : ℝ)| * ((ρ - 3 * ς) / 8)) * K * Lh h := by ring

/-- `κ min(h, a/κ) ≤ a` for `κ > 0`. -/
theorem mul_min_div_le {κ h : ℝ} (hκ : 0 < κ) : κ * min h (aSing / κ) ≤ aSing := by
  calc κ * min h (aSing / κ) ≤ κ * (aSing / κ) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hκ.le
    _ = aSing := by field_simp

/-- **Lemma 9.1 for the solution of (E1)**: there are `κ`, `h₉ > 0` and `C₉` such that for
`0 < h < h₉` the background label trajectories `W(u, θ, z)` on `𝒰^{1/8}_κ × 𝕋_σ`, `|z| ≤ R₀`, exist
and `|R_φ(0, x, θ)| ≤ C₉ L_h` for `|z| < R₀`, complex `|ν| ≤ ν₁` and `|Im x|, |Im θ| < ρ₂/8`
(formula (9.3)). By `κ h₉ ≤ a` the label `u = 0` belongs to `𝒰^{1/8}_κ` for these `h`. -/
theorem lemma_9_1_TSol {R₀ : ℝ} (hR₀ : 0 < R₀) {g : TrigPoly} (hg : g.MeanZero)
    (hg2 : g.PeriodN 2) {σ ϱ₁ tS : ℝ} (hσ : 0 < σ) (hϱ₁ : 0 < ϱ₁) (htS : ϱ₁ + 2 ≤ tS)
    {ρ ς : ℝ} (hρσ : ρ < σ / 2) (hς : 0 < ς) (hςρ : 4 * ς < ρ) (j ℓ : ℤ) (hℓ : Odd ℓ)
    {ν₁ : ℝ} (hν₁ : |(j : ℝ)| * ν₁ ≤ 1 / 4) :
    ∃ κ h₉ C₉ : ℝ, 0 < h₉ ∧ κ * h₉ ≤ aSing ∧ 0 ≤ C₉ ∧ ∀ h : ℝ, 0 < h → h < h₉ →
      ∃ W : ℂ × ℂ × ℂ → ℝ → ℂ, IsLabelFam g R₀ σ ϱ₁ tS κ h W ∧ ∀ z : ℂ, ‖z‖ < R₀ →
        ∀ ν : ℂ, ‖ν‖ ≤ ν₁ → ∀ x θ : ℂ, |x.im| < (ρ - 3 * ς) / 8 → |θ.im| < (ρ - 3 * ς) / 8 →
          ‖Pu_fun W j ℓ ν h z (0, x, θ) - Ps_fun W j ℓ ν h z (0, x, θ)‖ ≤ C₉ * Lh h := by
  obtain ⟨κ1, h₁, hh₁, hex⟩ := label_traj_analytic_TSol hR₀ hg hσ hϱ₁ htS
  obtain ⟨κ2, hb⟩ := lemma_9_1_of_W hR₀ hg hg2 hσ hϱ₁ htS hρσ hς hςρ j ℓ hℓ hν₁
  have ha0 : 0 < aSing := by linarith [one_le_aSing]
  obtain ⟨κ, hκ⟩ : ∃ x : ℝ, x = max (max κ1 κ2) 1 := ⟨_, rfl⟩
  have hκ1 : κ1 ≤ κ := hκ ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hκ2 : κ2 ≤ κ := hκ ▸ (le_max_right _ _).trans (le_max_left _ _)
  have hκ0 : 0 < κ := lt_of_lt_of_le one_pos (hκ ▸ le_max_right _ _)
  obtain ⟨h₂, C₉, hh₂, hC₉, hb'⟩ := hb κ hκ2
  refine ⟨κ, min (min h₁ h₂) (aSing / κ), C₉, by positivity, mul_min_div_le hκ0, hC₉,
    fun h hh hlt => ?_⟩
  have hlt' := hlt.trans_le (min_le_left _ _)
  obtain ⟨W, hW, hWan⟩ := hex κ hκ1 h hh (hlt'.trans_le (min_le_left _ _))
  exact ⟨W, ⟨hW, hWan⟩, hb' h hh (hlt'.trans_le (min_le_right _ _)) W ⟨hW, hWan⟩⟩

end Separatrix.Dynamics
