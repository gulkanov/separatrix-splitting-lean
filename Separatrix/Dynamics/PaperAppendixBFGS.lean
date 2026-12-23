module

public import Separatrix.Dynamics.EuUnique
public import Separatrix.Dynamics.PaperSec11
public import Separatrix.Dynamics.PaperLemma81
public import Separatrix.Dynamics.Lemma81Item4

/-!
# Sections A.1-A.4: statements (E1), (E2) and the results of [BFGS12], [Baldoma06]

The paper quotes theorems of Baldomá, Fontich, Guardia, Seara ([BFGS12]) and Baldomá ([Baldoma06])
and explains how (E1) and (E2) follow from them. Here the quoted theorems are hypotheses (structures
with the estimates as they are quoted), and what the paper derives from them is proved. The proofs
of (E1) and (E2) in this project (`E1_holds`, `E2_holds`) do not use them.

* A.1: `bfgsHam`, `bfgsHam_eq`: the Hamiltonian (A.1) with the data (A.2) is the periodic problem.
* A.2: `bfgs_HP1_HP4`, `bfgs_HP1_eig`, `bfgs_HP2_sing`, `bfgs_HP2`, `bfgs_HP3`, `bfgs_HP5`,
  `bfgs_origin`: the hypotheses HP1-HP5; the expansions of `ψ₀`, `cos q⁰`, `sin q⁰` at `ia` with
  explicit constants (from `cosh(ia + w) = i sinh w`, `cosh_I_aSing_add`).
* A.3: `bfgsHbar`, `bfgsHbar_eq`: the Hamiltonian after the change `q = q⁰(u)`, `p = w/ψ₀(u)`;
  `bfgsEq47_iff_HJ`: equation (47) of [BFGS12] divided by `h` is (3.5).
  `BFGSOuter`: what is quoted from Theorems 4.3, 4.4 and Proposition 6.4, with the estimates (A.3),
  (A.4). `e1Sol_of_bfgs`: **(A.3), (A.4) imply the estimates (3.9) with `C_E = ¼ max{b₁, b₂}`**;
  `E1_of_BFGS`: **(E1) follows from the quoted theorems**.
  `bfgsOuterStatement_holds`: **the quoted theorems hold for the pendulum**, by the construction of
  Section A.7, with the constants chosen in the order of the paper.
* A.4: `bfgsPsi`, `bfgs_eq_A6`, `bfgs_eq68_iff`, `tendsto_bfgsHbarInn`: the inner variables (A.5),
  (A.6), the equation (68) and the limit of its Hamiltonian; `BfgsInnerEq`: the inner equation
  (A.7); `eventually_mem_bfgsInnDom`, `bfgs_sectorU_subset_halfplane`, `sectorU_subset_bfgsInnU`:
  the domains. `BFGSInnerSol`, `BFGSThm416`: Theorem 4.12, item 1, and the estimate (A.10).
  `bfgs_deriv_eq_TSol`: clarification 1. `E2_limit_of_BFGS`: **the limit in (E2) follows from the
  quoted theorems**, with the value `Φ₀^u = -4 ∂_ζ ψ₀^u`; `E2_of_BFGS`: **statement (E2)**.
* The normalization of Section 11: `bfgsInnerEq_iff_A11`: (A.7) and (A.11) are equivalent;
  `bfgs_eq_11_4_of_A11`: (11.4) is the derivative of (A.11) in `ζ`; `phi_of_BFGS`:
  **`φ^u = -4z ∂_ζ ψ̄₀^u` is analytic and has the properties of Lemma 11.2**, with a constant that
  is not computed.

Not formalized: the uniqueness of `∂_ζ ψ̄₀^u` in Theorem 4.12 (it is not used), and the remarks of
the paper about the proofs in [BFGS12] (clarifications 2-4 of Section A.4).
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real ENNReal

/-! ## A.1 The model -/

/-- **The Hamiltonian (A.1)** of [BFGS12]: `H(x, y, τ) = y²/2 + V(x) + μ ε^η H₁(x, y, τ)`. -/
def bfgsHam (V : ℂ → ℂ) (H₁ : ℂ → ℂ → ℂ → ℂ) (μ : ℂ) (ε η : ℝ) (x y τ : ℂ) : ℂ :=
  y ^ 2 / 2 + V x + μ * ((ε ^ η : ℝ) : ℂ) * H₁ x y τ

/-- The potential of (A.2): `V(x) = cos x - 1`. -/
def bfgsV (x : ℂ) : ℂ := Complex.cos x - 1

/-- The perturbation of (A.2): `H₁(x, y, τ) = g(τ)(cos x - 1)`. -/
def bfgsH1 (g : TrigPoly) (x _y τ : ℂ) : ℂ := g.evalC τ * (Complex.cos x - 1)

/-- The Hamiltonian of the periodic problem with profile `zg`: `p²/2 + (cos q - 1)(1 + zg(τ))`. -/
def bfgsPerHam (g : TrigPoly) (z q p τ : ℂ) : ℂ :=
  p ^ 2 / 2 + (Complex.cos q - 1) * (1 + z * g.evalC τ)

/-- **The system (A.1) with the data (A.2)**, `η = 0`, `ε = h`, `μ = z`, is the periodic problem. -/
theorem bfgsHam_eq (g : TrigPoly) (z : ℂ) (h : ℝ) (q p τ : ℂ) :
    bfgsHam bfgsV (bfgsH1 g) z h 0 q p τ = bfgsPerHam g z q p τ := by
  unfold bfgsHam bfgsV bfgsH1 bfgsPerHam
  rw [Real.rpow_zero, Complex.ofReal_one]
  ring

/-- Its equations: `∂_p H = p`, `-∂_q H = (1 + zg(τ)) sin q`. -/
theorem bfgsPerHam_derivs (g : TrigPoly) (z q p τ : ℂ) :
    HasDerivAt (fun p' => bfgsPerHam g z q p' τ) p p ∧
      HasDerivAt (fun q' => bfgsPerHam g z q' p τ) (-((1 + z * g.evalC τ) * Complex.sin q)) q := by
  constructor
  · refine (((hasDerivAt_pow 2 p).div_const 2).add_const _).congr_deriv ?_
    norm_num
  · refine ((((Complex.hasDerivAt_cos q).sub_const 1).mul_const _).const_add _).congr_deriv ?_
    ring

/-! ## A.2 The hypotheses HP1-HP5 -/

/-- **HP1.1 and HP4.1**: `V(x) = -x²/2 + O(x⁴)`, `H₁(x, y, τ) = -g(τ)x²/2 + O(x⁴)` (the order is
`n = 2`). -/
theorem bfgs_HP1_HP4 {x : ℂ} (hx : ‖x‖ ≤ 1) (g : TrigPoly) (y τ : ℂ) :
    ‖bfgsV x - -(x ^ 2 / 2)‖ ≤ ‖x‖ ^ 4 / 8 ∧
      ‖bfgsH1 g x y τ - -(g.evalC τ * x ^ 2 / 2)‖ ≤ ‖g.evalC τ‖ * (‖x‖ ^ 4 / 8) := by
  have h1 : ‖bfgsV x - -(x ^ 2 / 2)‖ ≤ ‖x‖ ^ 4 / 8 := by
    have h2 := Complex.cos_bound hx
    have e : bfgsV x - -(x ^ 2 / 2) = Complex.cos x - (1 - x ^ 2 / 2) := by
      unfold bfgsV
      ring
    rw [e]
    have : 0 ≤ ‖x‖ ^ 4 := by positivity
    linarith
  refine ⟨h1, ?_⟩
  have e : bfgsH1 g x y τ - -(g.evalC τ * x ^ 2 / 2)
      = g.evalC τ * (bfgsV x - -(x ^ 2 / 2)) := by
    unfold bfgsH1 bfgsV
    ring
  rw [e, norm_mul]
  gcongr

/-- **HP1.1**: the linear part of `x' = y`, `y' = -V'(x) = sin x` at the origin is
`(x, y) ↦ (y, x)`, and its eigenvalues are `±λ`, `λ = 1`. -/
theorem bfgs_HP1_eig : HasDerivAt (fun x => -deriv bfgsV x) 1 0 ∧
    ∀ s : ℂ, (∃ a b : ℂ, (a, b) ≠ 0 ∧ (b, a) = s • (a, b)) ↔ s = 1 ∨ s = -1 := by
  constructor
  · have e : (fun x => -deriv bfgsV x) = Complex.sin := by
      funext x
      have h1 : HasDerivAt bfgsV (-Complex.sin x) x := (Complex.hasDerivAt_cos x).sub_const 1
      rw [h1.deriv, neg_neg]
    rw [e]
    have h2 := Complex.hasDerivAt_sin 0
    rwa [Complex.cos_zero] at h2
  · intro s
    constructor
    · rintro ⟨a, b, h0, h⟩
      have h1 : b = s * a := congrArg Prod.fst h
      have h2 : a = s * b := congrArg Prod.snd h
      have ha : a ≠ 0 := by
        rintro rfl
        rw [mul_zero] at h1
        exact h0 (by rw [h1]; rfl)
      have h3 : (s - 1) * (s + 1) = 0 := by
        have h4 : a * ((s - 1) * (s + 1)) = 0 := by linear_combination (-1 : ℂ) * h2 - s * h1
        exact (mul_eq_zero.mp h4).resolve_left ha
      rcases mul_eq_zero.mp h3 with h4 | h4
      · exact Or.inl (sub_eq_zero.mp h4)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h4)
    · intro h
      refine ⟨1, s, fun h1 => one_ne_zero (congrArg Prod.fst h1), ?_⟩
      have h2 : s * s = 1 := by rcases h with rfl | rfl <;> norm_num
      ext
      · simp
      · simp [h2]

/-- **HP2**: in the closed strip `|Im u| ≤ a` the functions `ψ₀`, `cos q⁰`, `sin q⁰` are analytic
except at the zeros `±ia` of `cosh u`, and `p₀ = ψ₀` has no zeros. -/
theorem bfgs_HP2_sing {u : ℂ} (hu : |u.im| ≤ aSing) :
    (Complex.cosh u = 0 ↔ u = I * aSing ∨ u = -(I * aSing)) ∧
      (Complex.cosh u ≠ 0 → psi0 u ≠ 0 ∧ AnalyticAt ℂ psi0 u ∧ AnalyticAt ℂ cosq0 u ∧
        AnalyticAt ℂ sinq0 u) := by
  have h0 : Complex.cosh (I * aSing) = 0 := by
    have := cosh_I_aSing_add 0
    rwa [add_zero, Complex.sinh_zero, mul_zero] at this
  refine ⟨⟨fun h => ?_, ?_⟩, fun h => ?_⟩
  · obtain ⟨hre, k, hk⟩ := cosh_eq_zero_imp h
    have hπ := Real.pi_pos
    unfold aSing at hu
    have h1 := abs_le.mp hu
    have hk1 : (-1 : ℝ) ≤ k := by
      by_contra h2
      have h3 : (k : ℝ) < -1 := not_le.mp h2
      nlinarith [h1.1, h1.2]
    have hk2 : (k : ℝ) ≤ 0 := by
      by_contra h2
      have h3 : (0 : ℝ) < k := not_le.mp h2
      nlinarith [h1.1, h1.2]
    have hk1' : (-1 : ℤ) ≤ k := by exact_mod_cast hk1
    have hk2' : k ≤ 0 := by exact_mod_cast hk2
    have hk3 : k = -1 ∨ k = 0 := by omega
    rcases hk3 with rfl | rfl
    · left
      refine Complex.ext ?_ ?_
      · simpa using hre
      · simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, one_mul, zero_add]
        unfold aSing
        push_cast at hk
        linarith
    · right
      refine Complex.ext ?_ ?_
      · simpa using hre
      · simp only [Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, one_mul, zero_add]
        unfold aSing
        push_cast at hk
        linarith
  · rintro (rfl | rfl)
    · exact h0
    · rw [Complex.cosh_neg, h0]
  · have h1 : AnalyticAt ℂ psi0 u := analyticAt_const.div Complex.analyticAt_cosh h
    exact ⟨div_ne_zero two_ne_zero h, h1, analyticAt_const.sub ((h1.pow 2).div_const),
      (analyticAt_const.mul Complex.analyticAt_sinh).div (Complex.analyticAt_cosh.pow 2)
        (pow_ne_zero 2 h)⟩

/-- `sinh(ia + w) = i cosh w`, `a = π/2`. -/
theorem bfgs_sinh_I_aSing_add (w : ℂ) :
    Complex.sinh (I * (aSing : ℂ) + w) = I * Complex.cosh w := by
  have h1 : I * (aSing : ℂ) = (π / 2 : ℂ) * I := by
    unfold aSing
    push_cast
    ring
  rw [h1, Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, Complex.cos_pi_div_two,
    Complex.sin_pi_div_two]
  ring

/-- `|w/sinh w - 1| ≤ |w|²/4` and `|cosh w - 1| ≤ (3/5)|w|²` for `0 < |w| ≤ 1`. -/
theorem bfgs_sinh_ratio {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ ≤ 1) :
    Complex.sinh w ≠ 0 ∧ ‖w / Complex.sinh w - 1‖ ≤ ‖w‖ ^ 2 / 4 ∧
      ‖Complex.cosh w - 1‖ ≤ 3 / 5 * ‖w‖ ^ 2 := by
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hwI : ‖w * I‖ = ‖w‖ := by rw [norm_mul, Complex.norm_I, mul_one]
  have n4 : ‖w‖ ^ 4 ≤ ‖w‖ ^ 2 := pow_le_pow_of_le_one hn.le hw (by norm_num)
  have n5 : ‖w‖ ^ 5 ≤ ‖w‖ ^ 3 := pow_le_pow_of_le_one hn.le hw (by norm_num)
  have n3 : ‖w‖ ^ 3 ≤ ‖w‖ := by
    have := pow_le_pow_of_le_one hn.le hw (by norm_num : 1 ≤ 3)
    rwa [pow_one] at this
  -- `sinh w - w`
  have h1 : ‖Complex.sinh w - w‖ ≤ ‖w‖ ^ 3 / 5 := by
    have h2 := Complex.sin_bound (x := w * I) (by rwa [hwI])
    rw [hwI, Complex.sin_mul_I] at h2
    have e : Complex.sinh w - w = (Complex.sinh w * I - (w * I - (w * I) ^ 3 / 6)) * -I
        + w ^ 3 / 6 := by
      linear_combination (Complex.sinh w - w + w ^ 3 / 6 * (I ^ 2 - 1)) * I_sq
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_neg, Complex.norm_I, mul_one, norm_div, norm_pow, Complex.norm_ofNat]
    linarith [pow_pos hn 3]
  have h3 : 4 / 5 * ‖w‖ ≤ ‖Complex.sinh w‖ := by
    have h4 := norm_sub_norm_le w (Complex.sinh w)
    rw [norm_sub_rev] at h4
    linarith
  have h5 : 0 < ‖Complex.sinh w‖ := lt_of_lt_of_le (by positivity) h3
  have h6 : Complex.sinh w ≠ 0 := norm_pos_iff.mp h5
  refine ⟨h6, ?_, ?_⟩
  · have e : w / Complex.sinh w - 1 = -(Complex.sinh w - w) / Complex.sinh w := by
      field_simp
      ring
    rw [e, norm_div, norm_neg, div_le_iff₀ h5]
    calc ‖Complex.sinh w - w‖ ≤ ‖w‖ ^ 3 / 5 := h1
      _ = ‖w‖ ^ 2 / 4 * (4 / 5 * ‖w‖) := by ring
      _ ≤ ‖w‖ ^ 2 / 4 * ‖Complex.sinh w‖ := by gcongr
  · have h2 := Complex.cos_bound (x := w * I) (by rwa [hwI])
    rw [hwI, Complex.cos_mul_I] at h2
    have e : Complex.cosh w - 1 = (Complex.cosh w - (1 - (w * I) ^ 2 / 2)) + w ^ 2 / 2 := by
      linear_combination (-(w ^ 2 / 2)) * I_sq
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, norm_pow, Complex.norm_ofNat]
    linarith [pow_pos hn 2]

/-- **HP2: the expansions (14) of [BFGS12]** at `u = ia`, with explicit constants: for `w = u - ia`,
`0 < |w| ≤ 1`, `ψ₀(u) = -(2i/w)(1 + O(w²))`, `cos q⁰(u) = (2/w²)(1 + O(w²))`,
`sin q⁰(u) = (2i/w²)(1 + O(w²))`, where `|O(w²)| ≤ 2|w|²`. -/
theorem bfgs_HP2 {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ ≤ 1) :
    ∃ e₁ e₂ e₃ : ℂ, ‖e₁‖ ≤ 2 * ‖w‖ ^ 2 ∧ ‖e₂‖ ≤ 2 * ‖w‖ ^ 2 ∧ ‖e₃‖ ≤ 2 * ‖w‖ ^ 2 ∧
      psi0 (I * aSing + w) = -(2 * I / w) * (1 + e₁) ∧
      cosq0 (I * aSing + w) = 2 / w ^ 2 * (1 + e₂) ∧
      sinq0 (I * aSing + w) = 2 * I / w ^ 2 * (1 + e₃) := by
  obtain ⟨hs, h1, h2⟩ := bfgs_sinh_ratio hw0 hw
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have n4 : ‖w‖ ^ 4 ≤ ‖w‖ ^ 2 := pow_le_pow_of_le_one hn.le hw (by norm_num)
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  obtain ⟨e, he⟩ : ∃ e : ℂ, e = w / Complex.sinh w - 1 := ⟨_, rfl⟩
  rw [← he] at h1
  have h3 : ‖2 * e + e ^ 2‖ ≤ 9 / 16 * ‖w‖ ^ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow, Complex.norm_ofNat]
    have : ‖e‖ ^ 2 ≤ (‖w‖ ^ 2 / 4) ^ 2 := by gcongr
    nlinarith
  refine ⟨e, w ^ 2 / 2 + (2 * e + e ^ 2), (Complex.cosh w - 1) * (1 + e) ^ 2 + (2 * e + e ^ 2),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith [pow_pos hn 2]
  · refine (norm_add_le _ _).trans ?_
    rw [norm_div, norm_pow, Complex.norm_ofNat]
    linarith [pow_pos hn 2]
  · refine (norm_add_le _ _).trans ?_
    have h4 : ‖1 + e‖ ≤ 5 / 4 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one]
      have : ‖w‖ ^ 2 ≤ 1 := pow_le_one₀ hn.le hw
      linarith
    have h5 : ‖(Complex.cosh w - 1) * (1 + e) ^ 2‖ ≤ 3 / 5 * ‖w‖ ^ 2 * (5 / 4) ^ 2 := by
      rw [norm_mul, norm_pow]
      gcongr
    linarith [pow_pos hn 2]
  · unfold psi0
    rw [cosh_I_aSing_add]
    have h7 : (1 + e : ℂ) = w / Complex.sinh w := by rw [he]; ring
    rw [h7]
    field_simp
    linear_combination I_sq
  · unfold cosq0 psi0
    have h7 : 1 + (w ^ 2 / 2 + (2 * e + e ^ 2)) = w ^ 2 / 2 + (w / Complex.sinh w) ^ 2 := by
      rw [he]
      ring
    have h8 : (I * Complex.sinh w) ^ 2 = -Complex.sinh w ^ 2 := by
      rw [mul_pow, I_sq]
      ring
    rw [cosh_I_aSing_add, h7, div_pow, h8]
    field_simp
    ring
  · unfold sinq0
    have h7 : 1 + ((Complex.cosh w - 1) * (1 + e) ^ 2 + (2 * e + e ^ 2))
        = Complex.cosh w * (w / Complex.sinh w) ^ 2 := by
      rw [he]
      ring
    have h8 : (I * Complex.sinh w) ^ 2 = -Complex.sinh w ^ 2 := by
      rw [mul_pow, I_sq]
      ring
    rw [bfgs_sinh_I_aSing_add, cosh_I_aSing_add, h7, h8]
    field_simp

/-- **HP3**: `H₁` has zero mean in `τ`. -/
theorem bfgs_HP3 {g : TrigPoly} (hg : g.MeanZero) (x y : ℂ) :
    ∫ τ in (0 : ℝ)..2 * π, bfgsH1 g x y τ = 0 := by
  unfold bfgsH1
  rw [intervalIntegral.integral_mul_const, integral_evalC_eq_zero hg, zero_mul]

/-- **HP5**: `H₁(q⁰(u), ψ₀(u), τ) = -g(τ)ψ₀(u)²/2` has a pole of order `ℓ = 2` at `u = ±ia`:
`H₁ = (2g(τ)/w²)(1 + O(w²))`, `w = u ∓ ia`. Hence `η* = max{0, ℓ - 2r} = 0` for `r = 1`. -/
theorem bfgs_HP5 (g : TrigPoly) (τ : ℂ) :
    (∀ u : ℝ, bfgsH1 g (q0 u) (psi0 u) τ = -(g.evalC τ * psi0 u ^ 2 / 2)) ∧
      ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ 1 → ∀ u : ℂ, u = I * aSing + w ∨ u = -(I * aSing) + w →
        ∃ e : ℂ, ‖e‖ ≤ ‖w‖ ^ 2 ∧
          -(g.evalC τ * psi0 u ^ 2 / 2) = 2 * g.evalC τ / w ^ 2 * (1 + e) := by
  refine ⟨fun u => ?_, fun w hw0 hw u hu => ?_⟩
  · have h1 : Complex.cos ((q0 u : ℝ) : ℂ) = cosq0 u := by
      rw [cosq0_ofReal, Complex.ofReal_cos]
    unfold bfgsH1
    rw [h1, cosq0]
    ring
  · obtain ⟨hs, h1, -⟩ := bfgs_sinh_ratio hw0 hw
    obtain ⟨e, he⟩ : ∃ e : ℂ, e = w / Complex.sinh w - 1 := ⟨_, rfl⟩
    rw [← he] at h1
    have hψ : psi0 u ^ 2 = -4 / Complex.sinh w ^ 2 := by
      have h2 : Complex.cosh u ^ 2 = -Complex.sinh w ^ 2 := by
        rcases hu with rfl | rfl
        · rw [cosh_I_aSing_add, mul_pow, I_sq]
          ring
        · have h3 : -(I * (aSing : ℂ)) + w = -(I * (aSing : ℂ) + -w) := by ring
          rw [h3, Complex.cosh_neg, cosh_I_aSing_add, Complex.sinh_neg, mul_pow, I_sq]
          ring
      unfold psi0
      rw [div_pow, h2]
      field_simp
      norm_num
    refine ⟨2 * e + e ^ 2, ?_, ?_⟩
    · have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have n4 : ‖w‖ ^ 4 ≤ ‖w‖ ^ 2 := pow_le_pow_of_le_one hn.le hw (by norm_num)
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_pow, Complex.norm_ofNat]
      have : ‖e‖ ^ 2 ≤ (‖w‖ ^ 2 / 4) ^ 2 := by gcongr
      nlinarith
    · have h7 : 1 + (2 * e + e ^ 2) = (w / Complex.sinh w) ^ 2 := by
        rw [he]
        ring
      rw [hψ, h7]
      field_simp
      ring

/-- The origin is a fixed point for all `z`: `H₁` and its gradient vanish at `x = y = 0`. -/
theorem bfgs_origin (g : TrigPoly) (τ : ℂ) :
    bfgsH1 g 0 0 τ = 0 ∧ HasDerivAt (fun x => bfgsH1 g x 0 τ) 0 0 ∧
      HasDerivAt (fun y => bfgsH1 g 0 y τ) 0 0 := by
  refine ⟨by simp [bfgsH1], ?_, hasDerivAt_const _ _⟩
  have h1 := ((Complex.hasDerivAt_cos 0).sub_const 1).const_mul (g.evalC τ)
  rwa [Complex.sin_zero, neg_zero, mul_zero] at h1

/-! ## A.3 The Hamilton-Jacobi equation and statement (E1) -/

/-- **The Hamiltonian `H̄(u, w, τ)`** of Section A.3: `p²/2 + (cos q - 1)(1 + zg(τ))` after the
change `q = q⁰(u)`, `p = w/ψ₀(u)`; for complex `u` the function `cos q⁰(u)` is `cosq0 u`. -/
def bfgsHbar (g : TrigPoly) (z u w τ : ℂ) : ℂ :=
  (w / psi0 u) ^ 2 / 2 + (cosq0 u - 1) * (1 + z * g.evalC τ)

/-- For real `u` this is the Hamiltonian of the periodic problem at `q = q⁰(u)`, `p = w/ψ₀(u)`. -/
theorem bfgsHbar_ofReal (g : TrigPoly) (z : ℂ) (u : ℝ) (w τ : ℂ) :
    bfgsHbar g z u w τ = bfgsPerHam g z (q0 u) (w / psi0 u) τ := by
  unfold bfgsHbar bfgsPerHam
  rw [cosq0_ofReal, Complex.ofReal_cos]

/-- **`H̄(u, w, τ) = w²/(2ψ₀(u)²) - (1 + zg(τ))ψ₀(u)²/2`.** -/
theorem bfgsHbar_eq (g : TrigPoly) (z u w τ : ℂ) :
    bfgsHbar g z u w τ = w ^ 2 / (2 * psi0 u ^ 2) - (1 + z * g.evalC τ) * psi0 u ^ 2 / 2 := by
  unfold bfgsHbar cosq0
  rw [div_pow, div_div, mul_comm (psi0 u ^ 2) 2]
  ring

/-- The change `(u, w) ↦ (q, p) = (q⁰(u), w/ψ₀(u))` is symplectic: its Jacobian is `1`. -/
theorem bfgs_symplectic (u w : ℝ) :
    deriv q0 u * deriv (fun w' : ℝ => w' / (2 / Real.cosh u)) w
      - deriv (fun _ : ℝ => q0 u) w * deriv (fun u' : ℝ => w / (2 / Real.cosh u')) u = 1 := by
  have h1 : deriv (fun w' : ℝ => w' / (2 / Real.cosh u)) w = 1 / (2 / Real.cosh u) :=
    ((hasDerivAt_id w).div_const _).deriv
  have hc := Real.cosh_pos u
  rw [(hasDerivAt_q0 u).deriv, h1, deriv_const, zero_mul, sub_zero]
  field_simp

/-- **Equation (47) of [BFGS12]**: `∂_τ T + ε H̄(u, ∂_u T, τ) = 0`. -/
def BfgsEq47 (g : TrigPoly) (ε : ℝ) (T : ℂ → ℂ → ℂ → ℂ) (u τ μ : ℂ) : Prop :=
  deriv (fun τ' => T u τ' μ) τ + ε * bfgsHbar g μ u (deriv (fun u' => T u' τ μ) u) τ = 0

/-- **Equation (47) divided by `ε = h` is the Hamilton-Jacobi equation (3.5).** -/
theorem bfgsEq47_iff_HJ (g : TrigPoly) {h : ℝ} (hh : h ≠ 0) (T : ℂ → ℂ → ℂ → ℂ) (u θ z : ℂ) :
    BfgsEq47 g h T u θ z ↔ HJ g h T u θ z := by
  have hh0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  unfold BfgsEq47 HJ
  rw [bfgsHbar_eq]
  obtain ⟨D, hD⟩ : ∃ D, D = deriv (fun τ' => T u τ' z) θ := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = deriv (fun u' => T u' θ z) u ^ 2 / (2 * psi0 u ^ 2)
    - (1 + z * g.evalC θ) * psi0 u ^ 2 / 2 := ⟨_, rfl⟩
  rw [← hD, ← hX, add_sub_assoc, ← hX]
  have e : D + h * X = h * (1 / (h : ℂ) * D + X) := by field_simp
  rw [e, mul_eq_zero]
  exact ⟨fun H => H.resolve_left hh0, Or.inr⟩

/-- The parametrization (48) of the manifold: `p = ∂_u T/ψ₀ = ψ₀(1 + E)`. -/
theorem bfgs_param48 (T : ℂ → ℂ → ℂ → ℂ) {u : ℂ} (hu : Complex.cosh u ≠ 0) (θ z : ℂ) :
    deriv (fun u' => T u' θ z) u / psi0 u = psi0 u * (1 + Eu T u θ z) := by
  have hψ : psi0 u ≠ 0 := div_ne_zero two_ne_zero hu
  unfold Eu
  field_simp
  ring

/-- The unperturbed solution (57): `T₀ = 4 tanh u`, `∂_u T₀ = ψ₀²`, solves (3.5) for `z = 0`. -/
theorem bfgs_unperturbed57 (g : TrigPoly) (h : ℝ) {u : ℂ} (hu : Complex.cosh u ≠ 0) (θ : ℂ) :
    HasDerivAt (fun u' => 4 * Complex.tanh u') (psi0 u ^ 2) u ∧
      HJ g h (fun u' _ _ => 4 * Complex.tanh u') u θ 0 := by
  have hψ : psi0 u ≠ 0 := div_ne_zero two_ne_zero hu
  refine ⟨hasDerivAt_T0 hu, ?_⟩
  unfold HJ
  rw [(hasDerivAt_T0 hu).deriv, deriv_const]
  field_simp
  ring

/-- The domain (35) of [BFGS12]: `D^{out,u}_{ρ,κ} = {|Im u| < -tan β₁ Re u + a - κε, Re u > -ρ}`. -/
def bfgsDout (β₁ ρ κ ε : ℝ) : Set ℂ :=
  {u | |u.im| < -Real.tan β₁ * u.re + aSing - κ * ε ∧ -ρ < u.re}

/-- For `β₁ = π/4` this is the domain `D^out` of (3.8); the domain (34) is `D^loc`. -/
theorem bfgsDout_pi_div_four (ρ κ ε : ℝ) : bfgsDout (π / 4) ρ κ ε = Dout ρ κ ε := by
  ext u
  change (|u.im| < -Real.tan (π / 4) * u.re + aSing - κ * ε ∧ -ρ < u.re)
    ↔ (|u.im| < aSing - κ * ε - u.re ∧ -ρ < u.re)
  rw [Real.tan_pi_div_four]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩

/-- **The norm of [BFGS12, p. 3367]** (formula (A.3)):
`‖f‖_{α,ρ,σ} = Σ_k sup_{u ∈ D^u_{∞,ρ}} |e^{-αu} f^{[k]}(u)| e^{|k|σ}`, a number in `[0, ∞]`. -/
def bfgsNorm (α ρ σ : ℝ) (f : ℂ → ℂ → ℂ) : ℝ≥0∞ :=
  ∑' k : ℤ, (⨆ u ∈ Dloc ρ, ‖cexp (-(α * u)) * fcoeff (f u) k‖ₑ)
    * ENNReal.ofReal (Real.exp (|(k : ℝ)| * σ))

/-- `∂_u T₁ = ∂_u T - ∂_u T₀ = ∂_u T - ψ₀²`. -/
def bfgsDT1 (T : ℂ → ℂ → ℂ → ℂ) (μ u τ : ℂ) : ℂ := deriv (fun u' => T u' τ μ) u - psi0 u ^ 2

/-- **What Section A.3 quotes from [BFGS12]** (Theorem 4.3 with Proposition 6.4, and Theorem 4.4)
for one value of `ε`: on `(D^u_{∞,ρ₁} ∪ D^{out,u}_{ρ₂,κ₁}) × 𝕋_σ` and for the amplitudes `μ` in the
complex disc `B(μ₀)` the function `T` is analytic, `2π`-periodic in `τ` and solves (47), with the
estimates (A.3) and (A.4). -/
structure BFGSOuter (g : TrigPoly) (μ₀ σ β₁ ρ₁ ρ₂ κ₁ lam η : ℝ) (ℓ : ℕ) (b₁ b₂ ε : ℝ)
    (T : ℂ → ℂ → ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ℂ => T p.1 p.2.1 p.2.2)
    ((Dloc ρ₁ ∪ bfgsDout β₁ ρ₂ κ₁ ε) ×ˢ strip σ ×ˢ ball (0 : ℂ) μ₀)
  periodic : ∀ u ∈ Dloc ρ₁ ∪ bfgsDout β₁ ρ₂ κ₁ ε, ∀ τ ∈ strip σ, ∀ μ ∈ ball (0 : ℂ) μ₀,
    T u (τ + 2 * π) μ = T u τ μ
  eq47 : ∀ u ∈ Dloc ρ₁ ∪ bfgsDout β₁ ρ₂ κ₁ ε, ∀ τ ∈ strip σ, ∀ μ ∈ ball (0 : ℂ) μ₀,
    BfgsEq47 g ε T u τ μ
  /-- the weighted estimate (A.3) -/
  prop_6_4 : ∀ μ ∈ ball (0 : ℂ) μ₀,
    bfgsNorm (2 * lam) ρ₁ σ (bfgsDT1 T μ) ≤ ENNReal.ofReal (b₁ * ‖μ‖ * ε ^ (η + 1))
  /-- the estimate (A.4) -/
  thm_4_4 : ∀ u ∈ bfgsDout β₁ ρ₂ κ₁ ε, ∀ τ ∈ strip σ, ∀ μ ∈ ball (0 : ℂ) μ₀,
    ‖bfgsDT1 T μ u τ‖ ≤ b₂ * ‖μ‖ * ε ^ (η + 1) / ‖u ^ 2 + (aSing : ℂ) ^ 2‖ ^ (ℓ + 1)

/-- `|cosh u| ≤ cosh Re u ≤ e^{-Re u}` and `|ψ₀(u)|² ≥ 4e^{2 Re u}` for `Re u ≤ 0`. -/
theorem bfgs_norm_psi0_sq_ge {u : ℂ} (hu : u.re ≤ 0) (hc : Complex.cosh u ≠ 0) :
    ‖Complex.cosh u‖ ≤ Real.cosh u.re ∧ Real.cosh u.re ≤ Real.exp (-u.re) ∧
      4 * Real.exp (2 * u.re) ≤ ‖psi0 u‖ ^ 2 := by
  have h1 : ‖Complex.cosh u‖ ≤ Real.cosh u.re := by
    have h2 := norm_cosh_sq u.re u.im
    rw [Complex.re_add_im] at h2
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (Real.cosh_pos _).le two_ne_zero, h2, Real.cosh_sq]
    linarith [Real.cos_sq_le_one u.im]
  have h3 : Real.cosh u.re ≤ Real.exp (-u.re) := by
    rw [Real.cosh_eq]
    have : Real.exp u.re ≤ Real.exp (-u.re) := Real.exp_le_exp.mpr (by linarith)
    linarith
  refine ⟨h1, h3, ?_⟩
  have hc0 : 0 < ‖Complex.cosh u‖ := norm_pos_iff.mpr hc
  have h4 : ‖Complex.cosh u‖ ^ 2 ≤ Real.exp (-u.re) ^ 2 := by
    have := h1.trans h3
    gcongr
  have h5 : Real.exp (2 * u.re) * Real.exp (-u.re) ^ 2 = 1 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    convert Real.exp_zero using 2
    push_cast
    ring
  unfold psi0
  rw [norm_div, Complex.norm_ofNat, div_pow, le_div_iff₀ (by positivity)]
  have h6 := Real.exp_pos (2 * u.re)
  calc 4 * Real.exp (2 * u.re) * ‖Complex.cosh u‖ ^ 2
      ≤ 4 * Real.exp (2 * u.re) * Real.exp (-u.re) ^ 2 := by gcongr
    _ = 4 * (Real.exp (2 * u.re) * Real.exp (-u.re) ^ 2) := by ring
    _ = 2 ^ 2 := by
        rw [h5]
        norm_num

/-- A function `2π`-periodic on the strip `𝕋_σ` has all the periods `2πn`. -/
theorem bfgs_periodic_int {F : ℂ → ℂ} {σ : ℝ} (hper : ∀ θ ∈ strip σ, F (θ + 2 * π) = F θ) (n : ℤ) :
    ∀ θ ∈ strip σ, F (θ + 2 * π * n) = F θ := by
  have him : ∀ (θ : ℂ) (n : ℤ), (θ + 2 * (π : ℂ) * n).im = θ.im := fun θ n => by simp
  have hmem : ∀ θ ∈ strip σ, ∀ n : ℤ, θ + 2 * (π : ℂ) * n ∈ strip σ := fun θ hθ n => by
    change |(θ + 2 * (π : ℂ) * n).im| < σ
    rw [him]
    exact hθ
  induction n using Int.induction_on with
  | zero => intro θ _; simp
  | succ n ih =>
    intro θ hθ
    have h1 := hper _ (hmem θ hθ n)
    rw [ih θ hθ] at h1
    rw [← h1]
    congr 1
    push_cast
    ring
  | pred n ih =>
    intro θ hθ
    have h1 := hper _ (hmem θ hθ (-n - 1))
    rw [← h1, ← ih θ hθ]
    congr 1
    push_cast
    ring

/-- **From the norm (A.3) to a pointwise bound**: `|f(u, θ)| ≤ |e^{αu}| ‖f‖_{α,ρ,σ}` for
`u ∈ D^u_{∞,ρ}`, `θ ∈ 𝕋_σ`: the Fourier series of `f(u, ·)` converges to `f(u, ·)` on `𝕋_σ`. -/
theorem norm_le_of_bfgsNorm {α ρ σ B : ℝ} (hB : 0 ≤ B) {f : ℂ → ℂ → ℂ} {u : ℂ}
    (hu : u ∈ Dloc ρ) (hf : DifferentiableOn ℂ (f u) (strip σ))
    (hper : ∀ θ ∈ strip σ, f u (θ + 2 * π) = f u θ)
    (hN : bfgsNorm α ρ σ f ≤ ENNReal.ofReal B) {θ : ℂ} (hθ : θ ∈ strip σ) :
    ‖f u θ‖ ≤ B * Real.exp (α * u.re) := by
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ‖cexp (-(α * u))‖ := ⟨_, rfl⟩
  have hEe : E = Real.exp (-(α * u.re)) := by
    rw [hE, Complex.norm_exp]
    congr 1
    simp
  have hE0 : 0 < E := by rw [hEe]; exact Real.exp_pos _
  obtain ⟨a, ha⟩ : ∃ a : ℤ → ℝ, ∀ k, a k = ‖fcoeff (f u) k‖ * Real.exp (|(k : ℝ)| * σ) :=
    ⟨_, fun _ => rfl⟩
  have ha0 : ∀ k, 0 ≤ E * a k := fun k => by rw [ha]; positivity
  -- the sum over the modes at the point `u`
  have h1 : ∑' k : ℤ, ENNReal.ofReal (E * a k) ≤ ENNReal.ofReal B := by
    refine le_trans (tsum_le_tsum fun k => ?_) hN
    have h2 : ENNReal.ofReal (E * a k) = ‖cexp (-(α * u)) * fcoeff (f u) k‖ₑ
        * ENNReal.ofReal (Real.exp (|(k : ℝ)| * σ)) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), norm_mul, ← hE, ha]
      congr 1
      ring
    rw [h2]
    gcongr
    exact le_iSup₂ (f := fun v (_ : v ∈ Dloc ρ) => ‖cexp (-(α * v)) * fcoeff (f v) k‖ₑ) u hu
  have hs : Summable fun k => E * a k := by
    have h3 := ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1)
    exact h3.congr fun k => ENNReal.toReal_ofReal (ha0 k)
  have hsum : ∑' k, E * a k ≤ B := by
    rw [← ENNReal.ofReal_tsum_of_nonneg ha0 hs] at h1
    exact (ENNReal.ofReal_le_ofReal_iff hB).mp h1
  have hsa : Summable a := (summable_mul_left_iff hE0.ne').mp hs
  -- the Fourier series on a smaller strip, where the function is bounded
  have hθ' : |θ.im| < σ := hθ
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (|θ.im| + σ) / 2 := ⟨_, rfl⟩
  have ht1 : |θ.im| < t := by rw [ht]; linarith
  have ht2 : t < σ := by rw [ht]; linarith
  have ht0 : 0 < t := (abs_nonneg _).trans_lt ht1
  obtain ⟨B', hB'⟩ := exists_bound_periodic (G := fun _ α => f u α.2) (U := univ) (y₁ := 0)
    (y₂ := 0) ht2 (subset_univ _) (by
      refine ContinuousOn.comp (g := f u) (f := fun p : ℝ × (ℂ × ℂ) => p.2.2) (t := strip σ)
        hf.continuousOn (by fun_prop) fun p hp => hp.2.2)
    (fun y _ α hα m => bfgs_periodic_int hper m.2 α.2 hα.2)
  have hsub : {w : ℂ | |w.im| < t} ⊆ strip σ := fun w hw => lt_trans hw ht2
  have h4 := eq_tsum_fcoeff_strip (σ := t) (M := B') ht0 (hf.mono hsub)
    (fun w hw => hper w (hsub hw))
    (fun w hw => hB' 0 (left_mem_Icc.mpr le_rfl) (0, w) ⟨by simpa using ht0, hw⟩)
    (σ' := (|θ.im| + t) / 2) (θ := θ) (by linarith) (by linarith [abs_nonneg θ.im]) (by linarith)
  have h5 := norm_le_of_fourier (r := σ) h4 hθ'.le (hsa.congr fun k => ha k)
  have h6 : ∑' k, a k ≤ B * Real.exp (α * u.re) := by
    rw [tsum_mul_left] at hsum
    have h7 : E * Real.exp (α * u.re) = 1 := by
      rw [hEe, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc ∑' k, a k = (E * ∑' k, a k) * Real.exp (α * u.re) := by
          rw [mul_right_comm, h7, one_mul]
      _ ≤ B * Real.exp (α * u.re) := by gcongr
  simp only [ha] at h6
  exact h5.trans h6

section

variable {g : TrigPoly} {μ₀ σ β₁ ρ₁ ρ₂ κ₁ lam η b₁ b₂ ε : ℝ} {ℓ : ℕ} {T : ℂ → ℂ → ℂ → ℂ}

/-- `∂_u T₁(u, ·)` is analytic and `2π`-periodic on `𝕋_σ`. -/
theorem BFGSOuter.dT1_props (H : BFGSOuter g μ₀ σ β₁ ρ₁ ρ₂ κ₁ lam η ℓ b₁ b₂ ε T) {μ u : ℂ}
    (hμ : μ ∈ ball (0 : ℂ) μ₀) (hu : u ∈ Dloc ρ₁) :
    DifferentiableOn ℂ (bfgsDT1 T μ u) (strip σ) ∧
      ∀ θ ∈ strip σ, bfgsDT1 T μ u (θ + 2 * π) = bfgsDT1 T μ u θ := by
  have hopen : IsOpen (Dloc ρ₁) := isOpen_lt Complex.continuous_re continuous_const
  constructor
  · intro θ hθ
    have h1 : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => T p.1 p.2.1 p.2.2) (u, θ, μ) :=
      H.analytic (u, θ, μ) ⟨Or.inl hu, hθ, hμ⟩
    have h2 : DifferentiableAt ℂ (fun θ' : ℂ =>
        dirD (1, 0, 0) (fun p : ℂ × ℂ × ℂ => T p.1 p.2.1 p.2.2) (u, θ', μ)) θ :=
      DifferentiableAt.comp (g := dirD (1, 0, 0) (fun p : ℂ × ℂ × ℂ => T p.1 p.2.1 p.2.2))
        (f := fun θ' : ℂ => ((u, θ', μ) : ℂ × ℂ × ℂ)) θ (analyticAt_dirD h1 _).differentiableAt
        (by fun_prop)
    refine ((h2.sub_const (psi0 u ^ 2)).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [(isOpen_strip σ).mem_nhds hθ] with θ' hθ'
    have h3 : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => T p.1 p.2.1 p.2.2) (u, θ', μ) :=
      H.analytic (u, θ', μ) ⟨Or.inl hu, hθ', hμ⟩
    have h4 : deriv (fun u' => T u' θ' μ) u
        = dirD (1, 0, 0) (fun p : ℂ × ℂ × ℂ => T p.1 p.2.1 p.2.2) (u, θ', μ) :=
      (hasDerivAt_dirU (F := fun p : ℂ × ℂ × ℂ => T p.1 p.2.1 p.2.2) h3.differentiableAt).deriv
    unfold bfgsDT1
    rw [h4]
  · intro θ hθ
    unfold bfgsDT1
    congr 1
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hopen.mem_nhds hu] with u' hu'
    exact H.periodic u' (Or.inl hu') θ hθ μ hμ

/-- **The pointwise form of (A.3)**: `|∂_u T₁(u, θ)| ≤ b₁|μ|ε^{η+1} e^{2λ Re u}` on
`D^u_{∞,ρ₁} × 𝕋_σ`. In particular, the estimate of Theorem 4.3,
`|∂_u T^u - ∂_u T₀| ≤ b₁|μ|ε^{η+1}`. -/
theorem BFGSOuter.pointwise (H : BFGSOuter g μ₀ σ β₁ ρ₁ ρ₂ κ₁ lam η ℓ b₁ b₂ ε T)
    (hε : 0 < ε) (hb₁ : 0 ≤ b₁) {μ u θ : ℂ} (hμ : μ ∈ ball (0 : ℂ) μ₀) (hu : u ∈ Dloc ρ₁)
    (hθ : θ ∈ strip σ) :
    ‖bfgsDT1 T μ u θ‖ ≤ b₁ * ‖μ‖ * ε ^ (η + 1) * Real.exp (2 * lam * u.re) ∧
      (0 ≤ lam → 0 ≤ ρ₁ → ‖bfgsDT1 T μ u θ‖ ≤ b₁ * ‖μ‖ * ε ^ (η + 1)) := by
  obtain ⟨h1, h2⟩ := H.dT1_props hμ hu
  have hB : 0 ≤ b₁ * ‖μ‖ * ε ^ (η + 1) := by positivity
  have h3 := norm_le_of_bfgsNorm hB hu h1 h2 (H.prop_6_4 μ hμ) hθ
  refine ⟨h3, fun hl hρ => h3.trans (mul_le_of_le_one_right hB ?_)⟩
  rw [Real.exp_le_one_iff]
  have hu' : u.re < -ρ₁ := hu
  have h4 : u.re ≤ 0 := by linarith
  have h5 : 0 ≤ 2 * lam := by linarith
  exact mul_nonpos_of_nonneg_of_nonpos h5 h4

end

/-- **Relation to (E1)**: the estimates (A.3), (A.4) with `λ = 1`, `η = 0`, `ℓ = 2`, `β₁ = π/4`,
`μ₀ = R₀ + 1` give the properties of (E1), in particular the estimates (3.9) with
`C_E = ¼ max{b₁, b₂}`. -/
theorem e1Sol_of_bfgs {g : TrigPoly} {R₀ σ ρ₁ ρ₂ κ₁ b₁ b₂ h : ℝ} {T : ℂ → ℂ → ℂ → ℂ}
    (hρ₁ : 0 < ρ₁) (hκ₁ : 0 < κ₁) (hh : 0 < h) (hb₁ : 0 ≤ b₁)
    (H : BFGSOuter g (R₀ + 1) σ (π / 4) ρ₁ ρ₂ κ₁ 1 0 2 b₁ b₂ h T) :
    E1Sol g R₀ σ ρ₁ ρ₂ κ₁ (max b₁ b₂ / 4) h T := by
  have hκh : 0 < κ₁ * h := mul_pos hκ₁ hh
  have hball : ∀ z : ℂ, ‖z‖ ≤ R₀ → z ∈ ball (0 : ℂ) (R₀ + 1) := fun z hz => by
    rw [mem_ball_zero_iff]
    linarith
  have hEu : ∀ {u : ℂ}, Complex.cosh u ≠ 0 → ∀ θ z : ℂ,
      ‖Eu T u θ z‖ = ‖bfgsDT1 T z u θ‖ / ‖psi0 u‖ ^ 2 := by
    intro u hc θ z
    have hψ : psi0 u ≠ 0 := div_ne_zero two_ne_zero hc
    have e : Eu T u θ z = bfgsDT1 T z u θ / psi0 u ^ 2 := by
      unfold Eu bfgsDT1
      field_simp
    rw [e, norm_div, norm_pow]
  have hpow : h ^ ((0 : ℝ) + 1) = h := by rw [zero_add, Real.rpow_one]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := H.analytic
    rwa [bfgsDout_pi_div_four] at this
  · have := H.periodic
    rwa [bfgsDout_pi_div_four] at this
  · intro u hu θ hθ z hz
    have := H.eq47
    rw [bfgsDout_pi_div_four] at this
    exact (bfgsEq47_iff_HJ g hh.ne' T u θ z).mp (this u hu θ hθ z hz)
  · intro u hu θ hθ z hz
    have hu' : u.re < -ρ₁ := hu
    have hc := cosh_ne_zero_of_mem (ϱ₂ := ρ₂) hρ₁ hκh (Or.inl hu)
    have h1 := (H.pointwise hh hb₁ (hball z hz) hu hθ).1
    have h2 := (bfgs_norm_psi0_sq_ge (by linarith : u.re ≤ 0) hc).2.2
    rw [hpow, mul_one] at h1
    have h3 := Real.exp_pos (2 * u.re)
    rw [hEu hc, div_le_iff₀ (by linarith)]
    have h4 : 0 ≤ max b₁ b₂ := hb₁.trans (le_max_left _ _)
    calc ‖bfgsDT1 T z u θ‖ ≤ b₁ * ‖z‖ * h * Real.exp (2 * u.re) := h1
      _ ≤ max b₁ b₂ * ‖z‖ * h * Real.exp (2 * u.re) := by gcongr; exact le_max_left _ _
      _ = max b₁ b₂ / 4 * ‖z‖ * h * (4 * Real.exp (2 * u.re)) := by ring
      _ ≤ max b₁ b₂ / 4 * ‖z‖ * h * ‖psi0 u‖ ^ 2 := by gcongr
  · intro u hu θ hθ z hz
    have hc := cosh_ne_zero_of_mem (ϱ₁ := ρ₁) hρ₁ hκh (Or.inr hu)
    have h1 := H.thm_4_4 u (by rwa [bfgsDout_pi_div_four]) θ hθ z (hball z hz)
    rw [hpow] at h1
    have hc0 : 0 < ‖Complex.cosh u‖ := norm_pos_iff.mpr hc
    have hψ : ‖psi0 u‖ ^ 2 = 4 / ‖Complex.cosh u‖ ^ 2 := by
      unfold psi0
      rw [norm_div, Complex.norm_ofNat, div_pow]
      norm_num
    have hle : b₂ ≤ max b₁ b₂ := le_max_right _ _
    rw [hEu hc, hψ, div_div_eq_mul_div]
    calc ‖bfgsDT1 T z u θ‖ * ‖Complex.cosh u‖ ^ 2 / 4
        ≤ b₂ * ‖z‖ * h / ‖u ^ 2 + (aSing : ℂ) ^ 2‖ ^ (2 + 1) * ‖Complex.cosh u‖ ^ 2 / 4 := by
          gcongr
      _ ≤ max b₁ b₂ * ‖z‖ * h / ‖u ^ 2 + (aSing : ℂ) ^ 2‖ ^ (2 + 1)
          * ‖Complex.cosh u‖ ^ 2 / 4 := by gcongr
      _ = max b₁ b₂ / 4 * ‖z‖ * h * ‖Complex.cosh u‖ ^ 2
          / ‖u ^ 2 + (aSing : ℂ) ^ 2‖ ^ 3 := by ring

/-- **Theorems 4.3, 4.4 and Proposition 6.4 of [BFGS12] for the pendulum with the profile `g`**, as
Section A.3 quotes them (`β₁ = π/4`, `λ = 1`, `η = 0`, `ℓ = 2`), in the order of the paper. For all
`μ₀, σ > 0` and `ρ₁` large enough there are a constant `b₁` and functions `T_ε` (Theorem 4.3 and
Proposition 6.4: the solutions on `D^u_{∞,ρ₁}`). For every `ρ₂ > ρ₁` and `κ₁` large enough there are
`ε₀, b₂ > 0` such that for `0 < ε < ε₀` the same function `T_ε` is a solution of (47) on the larger
domain with the properties `BFGSOuter` (Theorem 4.4: `T^u` extends). `b₁` and `b₂` do not depend on
`ε` and `μ`, and `b₁` does not depend on `ρ₂` and `κ₁`. -/
def BFGSOuterStatement (g : TrigPoly) : Prop :=
  ∀ μ₀ σ : ℝ, 0 < μ₀ → 0 < σ → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ₁ : ℝ, ρ₀ ≤ ρ₁ →
    ∃ (b₁ : ℝ) (T : ℝ → ℂ → ℂ → ℂ → ℂ), 0 < b₁ ∧ ∀ ρ₂ : ℝ, ρ₁ < ρ₂ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ₁ : ℝ, κ₀ ≤ κ₁ → ∃ ε₀ b₂ : ℝ, 0 < ε₀ ∧ 0 < b₂ ∧
        ∀ ε : ℝ, 0 < ε → ε < ε₀ → BFGSOuter g μ₀ σ (π / 4) ρ₁ ρ₂ κ₁ 1 0 2 b₁ b₂ ε (T ε)

/-- **(E1) follows from the quoted results of [BFGS12]** (Section A.3). The proof of (E1) in Section
A.7 (`E1_holds`) does not use them. -/
theorem E1_of_BFGS (H : ∀ g : TrigPoly, g.MeanZero → BFGSOuterStatement g) : E1Statement := by
  intro R₀ hR₀ g hg
  obtain ⟨ρ₀, hρ₀, h1⟩ := H g hg (R₀ + 1) 1 (by linarith) one_pos
  obtain ⟨b₁, T, hb₁, h2⟩ := h1 ρ₀ le_rfl
  refine ⟨1, ρ₀, one_pos, hρ₀, fun ϱ₂ hϱ => ?_⟩
  obtain ⟨κ₀, hκ₀, h3⟩ := h2 ϱ₂ hϱ
  obtain ⟨ε₀, b₂, hε₀, hb₂, h4⟩ := h3 κ₀ le_rfl
  exact ⟨κ₀, ε₀, max b₁ b₂ / 4, hκ₀, hε₀, by positivity, fun h hh hlt =>
    ⟨T h, e1Sol_of_bfgs hρ₀ hκ₀ hh hb₁.le (h4 h hh hlt)⟩⟩

/-! ## The quoted estimates for the solution of Section A.7 -/

/-- **The coefficients of an absolutely convergent series** `Σ_k c_k e^{ikθ}` are `c_n`. -/
theorem bfgs_fcoeff_tsum {c : ℤ → ℂ} (hc : Summable fun k => ‖c k‖) (n : ℤ) :
    fcoeff (fun θ => ∑' k : ℤ, c k * cexp (k * θ * I)) n = c n := by
  have hn1 : ∀ (k : ℤ) (x : ℝ), ‖cexp (k * x * I)‖ = 1 := fun k x => by
    rw [show (k : ℂ) * x * I = ((k * x : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hn2 : ∀ x : ℝ, ‖cexp (-(I * n * x))‖ = 1 := fun x => by
    rw [show -(I * (n : ℂ) * x) = ((-(n * x) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hs : ∀ x : ℝ, Summable fun k : ℤ => c k * cexp (k * x * I) := fun x =>
    Summable.of_norm_bounded hc fun k => by rw [norm_mul, hn1, mul_one]
  have h1 : HasSum (fun k : ℤ => ∫ x : ℝ in (0)..(2 * π),
        c k * cexp (k * x * I) * cexp (-(I * n * x)))
      (∫ x : ℝ in (0)..(2 * π), (∑' k : ℤ, c k * cexp (k * x * I)) * cexp (-(I * n * x))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun k _ => ‖c k‖)
      (fun k => Continuous.aestronglyMeasurable (by fun_prop)) (fun k => ?_) ?_
      intervalIntegrable_const ?_
    · refine Eventually.of_forall fun x _ => le_of_eq ?_
      rw [norm_mul, norm_mul, hn1, hn2, mul_one, mul_one]
    · exact Eventually.of_forall fun x _ => hc
    · exact Eventually.of_forall fun x _ => (hs x).hasSum.mul_right _
  have h2 : ∀ k : ℤ, (2 * π : ℂ)⁻¹ * ∫ x : ℝ in (0)..(2 * π),
      c k * cexp (k * x * I) * cexp (-(I * n * x)) = if k = n then c n else 0 := fun k => by
    have h3 := fcoeff_const_mul (c k) (fun w => cexp (I * (k * w))) n
    rw [fcoeff_exp] at h3
    unfold fcoeff at h3
    have e : ∀ x : ℝ, c k * cexp (k * x * I) * cexp (-(I * n * x))
        = c k * cexp (I * (k * x)) * cexp (-(I * n * x)) := fun x => by
      rw [show (k : ℂ) * x * I = I * (k * x) by ring]
    simp only [e]
    rw [h3]
    split_ifs with h4
    · rw [h4, mul_one]
    · rw [mul_zero]
  have h5 := h1.mul_left (2 * π : ℂ)⁻¹
  simp only [h2] at h5
  unfold fcoeff
  exact h5.unique (hasSum_ite_eq n (c n))

/-- **The weighted estimate (A.3) for the solution `TSol` of Section A.7**: `λ = 1`, `η = 0`, the
constant `b₁` does not depend on `h`, `z`. -/
theorem bfgs_prop_6_4_TSol {g : TrigPoly} (hg : g.MeanZero) {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁)
    (hρ : ρ₁ < ρ₂) {σ μ₀ : ℝ} (hσ : 0 < σ) (hμ₀ : 0 < μ₀) :
    ∃ κ₀ b₁ : ℝ, 1 ≤ κ₀ ∧ 0 < b₁ ∧ ∀ κ h : ℝ, κ₀ ≤ κ → 0 < h → κ * h ≤ 1 →
      ∀ z ∈ ball (0 : ℂ) μ₀,
        bfgsNorm (2 * 1) ρ₁ σ (bfgsDT1 (TSol g h) z) ≤ ENNReal.ofReal (b₁ * ‖z‖ * h) := by
  obtain ⟨CP₁, C₃, CP₂, hCP₁, hC₃, hCP₂, hW⟩ := WSol_dom hρ₁ hρ g hg
  obtain ⟨K₁, CP, hK₁, -, hU⟩ := E1_uniform hρ₁ hρ g hg
  obtain ⟨M₁, m₁, -, hM₁, hw⟩ := weight_m1_m2 hρ₁ hρ
  have hG := gNorm_nonneg g σ
  refine ⟨max 1 (max (8 * (1 + CP₁) * C₃ * CP₂ * μ₀ * gNorm g σ) (K₁ * μ₀ * gNorm g σ)),
    M₁ * (2 * CP₂ * gNorm g σ) + 1, le_max_left _ _, by positivity,
    fun κ h hκ hh hκh z hz => ?_⟩
  have hκ1 : 1 ≤ κ := (le_max_left _ _).trans hκ
  have hκa := ((le_max_left _ _).trans (le_max_right _ _)).trans hκ
  have hκb := ((le_max_right _ _).trans (le_max_right _ _)).trans hκ
  have hzn : ‖z‖ ≤ μ₀ := (mem_ball_zero_iff.mp hz).le
  have hκh0 : 0 < κ * h := mul_pos (by linarith) hh
  obtain ⟨hdom, hnrm, -⟩ := (hW κ h σ μ₀ hh hκ1 hκh hσ hμ₀.le hκa).1 z ‖z‖ le_rfl hzn
  obtain ⟨b, hb, hU1, -⟩ := hU κ h σ μ₀ hh hκ1 hκh hσ hμ₀.le hκb
  obtain ⟨m1, m2, m3, m4, -⟩ := hU1 z hz
  obtain ⟨S, hS⟩ : ∃ S : ℤ → ℝ, S = eM (1 + CP₁) (C₃ / (2 * (κ * h)))
    (fun k => CP₂ * h * (‖z‖ * |g.coeff k|)) 0 := ⟨_, rfl⟩
  rw [← hS] at hdom hnrm
  -- the Fourier coefficients of `∂_u T₁` are the modes `W_k`
  have hmode : ∀ u ∈ Dloc ρ₁, ∀ k, fcoeff (bfgsDT1 (TSol g h) z u) k = WSol g h z k u := by
    intro u hu k
    have huD : u ∈ Dloc ρ₁ ∪ Dout ρ₂ κ h := Or.inl hu
    have h1 : ∀ x : ℝ, bfgsDT1 (TSol g h) z u x
        = ∑' k, WSol g h z k u * cexp (k * (x : ℂ) * I) := by
      intro x
      unfold bfgsDT1
      rw [(TSol_hasDerivAt_u isOpen_D hb m1 m2 m3 m4 huD (θ := (x : ℂ)) (by simpa using hσ)
        (cosh_ne_zero_of_D hρ₁.le hκh0.le huD)).1.deriv, add_sub_cancel_left]
    rw [fcoeff_congr_real (G := fun θ => ∑' k, WSol g h z k u * cexp (k * θ * I)) h1 k]
    refine bfgs_fcoeff_tsum (c := fun k => WSol g h z k u) ?_ k
    refine hb.of_nonneg_of_le (fun k => norm_nonneg _) fun k => (m4 k u huD).trans ?_
    exact le_mul_of_one_le_right ((norm_nonneg _).trans (m4 k u huD))
      (Real.one_le_exp (by positivity))
  have hterm : ∀ k : ℤ, (⨆ u ∈ Dloc ρ₁, ‖cexp (-(((2 * 1 : ℝ) : ℂ) * u))
      * fcoeff (bfgsDT1 (TSol g h) z u) k‖ₑ) * ENNReal.ofReal (Real.exp (|(k : ℝ)| * σ))
      ≤ ENNReal.ofReal (M₁ * (wtS σ k * S k)) := by
    intro k
    have h2 : (⨆ u ∈ Dloc ρ₁, ‖cexp (-(((2 * 1 : ℝ) : ℂ) * u))
        * fcoeff (bfgsDT1 (TSol g h) z u) k‖ₑ) ≤ ENNReal.ofReal (M₁ * S k) := by
      refine iSup₂_le fun u hu => ?_
      have hu' : u.re < -ρ₁ := hu
      rw [hmode u hu k, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 := hdom.bound k u (Or.inl hu)
      have h4 := (hw κ h hκh0.le).2.1 u hu'.le
      have h5 : ‖cexp (-(((2 * 1 : ℝ) : ℂ) * u))‖ = Real.exp (-(2 * u.re)) := by
        rw [Complex.norm_exp]
        congr 1
        simp
      have h6 : Real.exp (-(2 * u.re)) * Real.exp (2 * u.re) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h7 := hdom.nonneg k
      rw [norm_mul, h5]
      calc Real.exp (-(2 * u.re)) * ‖WSol g h z k u‖
          ≤ Real.exp (-(2 * u.re)) * (M₁ * Real.exp (2 * u.re) * S k) := by
            gcongr
            exact h3.trans (mul_le_mul_of_nonneg_right h4 h7)
        _ = M₁ * S k * (Real.exp (-(2 * u.re)) * Real.exp (2 * u.re)) := by ring
        _ = M₁ * S k := by rw [h6, mul_one]
    calc _ ≤ ENNReal.ofReal (M₁ * S k) * ENNReal.ofReal (Real.exp (|(k : ℝ)| * σ)) := by gcongr
      _ = ENNReal.ofReal (M₁ * (wtS σ k * S k)) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg hM₁ (hdom.nonneg k))]
          congr 1
          unfold wtS
          rw [mul_comm σ]
          ring
  have hS0 : ∀ k, 0 ≤ M₁ * (wtS σ k * S k) := fun k =>
    mul_nonneg hM₁ (mul_nonneg (wtS_pos σ k).le (hdom.nonneg k))
  calc bfgsNorm (2 * 1) ρ₁ σ (bfgsDT1 (TSol g h) z)
      ≤ ∑' k : ℤ, ENNReal.ofReal (M₁ * (wtS σ k * S k)) := tsum_le_tsum hterm
    _ = ENNReal.ofReal (∑' k : ℤ, M₁ * (wtS σ k * S k)) :=
        (ENNReal.ofReal_tsum_of_nonneg hS0 (hdom.summ.mul_left M₁)).symm
    _ ≤ ENNReal.ofReal ((M₁ * (2 * CP₂ * gNorm g σ) + 1) * ‖z‖ * h) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [tsum_mul_left]
        have h8 : (∑' k : ℤ, wtS σ k * S k) ≤ 2 * (CP₂ * h * ‖z‖ * gNorm g σ) := hnrm
        have h9 : 0 ≤ ‖z‖ * h := by positivity
        calc M₁ * ∑' k : ℤ, wtS σ k * S k ≤ M₁ * (2 * (CP₂ * h * ‖z‖ * gNorm g σ)) := by gcongr
          _ = M₁ * (2 * CP₂ * gNorm g σ) * (‖z‖ * h) := by ring
          _ ≤ (M₁ * (2 * CP₂ * gNorm g σ) + 1) * (‖z‖ * h) := by gcongr; linarith
          _ = _ := by ring

/-- **The results quoted in Section A.3 hold for the pendulum**: Theorems 4.3, 4.4 and Proposition
6.4 of [BFGS12] with `β₁ = π/4`, `λ = 1`, `η = 0`, `ℓ = 2` for every profile `g` with zero mean. The
solution is `TSol`, constructed in Section A.7. Thus the hypothesis of `E1_of_BFGS` is satisfied,
and (A.3), (A.4) are proved here independently of [BFGS12]. -/
theorem bfgsOuterStatement_holds {g : TrigPoly} (hg : g.MeanZero) : BFGSOuterStatement g := by
  intro μ₀ σ hμ₀ hσ
  refine ⟨1, one_pos, fun ρ₁ hρ₁1 => ?_⟩
  have hρ₁ : 0 < ρ₁ := by linarith
  -- the weighted estimate (A.3) does not involve `ρ₂`
  obtain ⟨κ₀, b₁, hκ₀, hb₁, h64⟩ := bfgs_prop_6_4_TSol hg hρ₁ (lt_add_one ρ₁) hσ hμ₀
  refine ⟨b₁, TSol g, hb₁, fun ρ₂ hρ => ?_⟩
  obtain ⟨K₀, CP, C₄, hK₀, hCP, hC₄, hsol⟩ := E1_solution hρ₁ hρ g hg
  have hG := gNorm_nonneg g σ
  have hs : 0 < Real.sinh ρ₁ := Real.sinh_pos_iff.mpr hρ₁
  obtain ⟨CE, hCE⟩ : ∃ x : ℝ, x = (2 + 1 / Real.sinh ρ₁ + C₄) * (2 * CP * gNorm g σ) + 1 := ⟨_, rfl⟩
  have hCE0 : 0 < CE := by rw [hCE]; positivity
  refine ⟨max κ₀ (K₀ * (μ₀ + 1) * gNorm g σ), by positivity, fun κ₁ hκ₁ => ?_⟩
  have hκa : κ₀ ≤ κ₁ := (le_max_left _ _).trans hκ₁
  have hκ0 : 0 < κ₁ := by linarith
  refine ⟨1 / κ₁, 4 * CE, by positivity, by positivity, fun ε hε hlt => ?_⟩
  have hκε : κ₁ * ε ≤ 1 := by
    rw [lt_div_iff₀ hκ0] at hlt
    linarith
  have hκε0 : 0 < κ₁ * ε := by positivity
  have hE := hsol κ₁ ε σ μ₀ hε (hκ₀.trans hκa) hκε hσ hμ₀ ((le_max_right _ _).trans hκ₁)
  rw [← hCE] at hE
  have hsub : ball (0 : ℂ) μ₀ ⊆ ball (0 : ℂ) (μ₀ + 1) := ball_subset_ball (by linarith)
  have hpow : ε ^ ((0 : ℝ) + 1) = ε := by rw [zero_add, Real.rpow_one]
  refine ⟨?_, ?_, ?_, fun μ hμ => ?_, ?_⟩
  · rw [bfgsDout_pi_div_four]
    exact hE.analytic.mono (prod_mono subset_rfl (prod_mono subset_rfl hsub))
  · rw [bfgsDout_pi_div_four]
    exact fun u hu τ hτ μ hμ => hE.periodic u hu τ hτ μ (hsub hμ)
  · rw [bfgsDout_pi_div_four]
    exact fun u hu τ hτ μ hμ =>
      (bfgsEq47_iff_HJ g hε.ne' _ u τ μ).mpr (hE.hj u hu τ hτ μ (hsub hμ))
  · rw [hpow]
    exact h64 κ₁ ε hκa hε hκε μ hμ
  · rw [bfgsDout_pi_div_four]
    intro u hu τ hτ μ hμ
    have hc := cosh_ne_zero_of_mem (ϱ₁ := ρ₁) hρ₁ hκε0 (Or.inr hu)
    have hψ : psi0 u ≠ 0 := div_ne_zero two_ne_zero hc
    have h1 := hE.bound_out u hu τ hτ μ (mem_ball_zero_iff.mp hμ).le
    have e : bfgsDT1 (TSol g ε) μ u τ = psi0 u ^ 2 * Eu (TSol g ε) u τ μ := by
      unfold bfgsDT1 Eu
      field_simp
    have hc0 : 0 < ‖Complex.cosh u‖ := norm_pos_iff.mpr hc
    have hψ2 : ‖psi0 u‖ ^ 2 = 4 / ‖Complex.cosh u‖ ^ 2 := by
      unfold psi0
      rw [norm_div, Complex.norm_ofNat, div_pow]
      norm_num
    rw [e, norm_mul, norm_pow, hψ2, hpow]
    calc 4 / ‖Complex.cosh u‖ ^ 2 * ‖Eu (TSol g ε) u τ μ‖
        ≤ 4 / ‖Complex.cosh u‖ ^ 2 * (CE * ‖μ‖ * ε * ‖Complex.cosh u‖ ^ 2
          / ‖u ^ 2 + (aSing : ℂ) ^ 2‖ ^ 3) := by gcongr
      _ = 4 * CE * ‖μ‖ * ε / ‖u ^ 2 + (aSing : ℂ) ^ 2‖ ^ (2 + 1) := by field_simp

/-! ## A.4 The inner equation: the inner variables -/

/-- **The scaled generating function (A.5)**: `ψ^u(ζ, θ) = -(h/4) T^u(ia + hζ, θ)`. -/
def bfgsPsi (T : ℂ → ℂ → ℂ → ℂ) (h : ℝ) (ζ θ z : ℂ) : ℂ :=
  -((h : ℂ) / 4) * T (I * (aSing : ℂ) + h * ζ) θ z

/-- The first form of (A.5), `ψ^u = h^{2r-1} C₊^{-2} T^u(ia + hζ, θ)` with `r = 1`, `C₊ = -2i`. -/
theorem bfgsPsi_eq (T : ℂ → ℂ → ℂ → ℂ) (h : ℝ) (ζ θ z : ℂ) :
    bfgsPsi T h ζ θ z
      = (h : ℂ) ^ (2 * 1 - 1) * ((-2 * I) ^ 2)⁻¹ * T (I * (aSing : ℂ) + h * ζ) θ z := by
  have e : (-2 * I) ^ 2 = -4 := by
    rw [mul_pow, I_sq]
    norm_num
  unfold bfgsPsi
  rw [e, show 2 * 1 - 1 = 1 from rfl, pow_one]
  congr 1
  rw [inv_neg, mul_neg, ← div_eq_mul_inv]

/-- **Formula (A.6)**: `h² ∂_u T^u(ia + hζ, θ) = -4 ∂_ζ ψ^u(ζ, θ)`. -/
theorem bfgs_eq_A6 (T : ℂ → ℂ → ℂ → ℂ) (h : ℝ) (ζ θ z : ℂ) :
    (h : ℂ) ^ 2 * deriv (fun u => T u θ z) (I * (aSing : ℂ) + h * ζ)
      = -4 * deriv (fun ζ' => bfgsPsi T h ζ' θ z) ζ := by
  have h1 : deriv (fun ζ' : ℂ => T (I * (aSing : ℂ) + h * ζ') θ z) ζ
      = h * deriv (fun u => T u θ z) (I * (aSing : ℂ) + h * ζ) := by
    have h2 := deriv_comp_mul_left (h : ℂ) (fun v => T (I * (aSing : ℂ) + v) θ z) ζ
    rw [deriv_comp_const_add (fun u => T u θ z) (I * (aSing : ℂ)) ((h : ℂ) * ζ), smul_eq_mul] at h2
    exact h2
  unfold bfgsPsi
  rw [deriv_const_mul_field, h1]
  ring

/-- **The Hamiltonian (69) of [BFGS12] for the pendulum**:
`h² C₊^{-2} H̄(ia + hζ, h^{-2} C₊² w, θ)`, `C₊² = -4`. -/
def bfgsHbarInn (g : TrigPoly) (h : ℝ) (z ζ w θ : ℂ) : ℂ :=
  -((h : ℂ) ^ 2 / 4) * bfgsHbar g z (I * (aSing : ℂ) + h * ζ) (-4 * w / (h : ℂ) ^ 2) θ

/-- **Equation (68)**: `ψ^u` satisfies the Hamilton-Jacobi equation with the Hamiltonian (69) at
`(ζ, θ)` exactly when `T^u` satisfies (3.5) at `(ia + hζ, θ)`. -/
theorem bfgs_eq68_iff (g : TrigPoly) {h : ℝ} (hh : h ≠ 0) (T : ℂ → ℂ → ℂ → ℂ) (ζ θ z : ℂ) :
    HJ g h T (I * (aSing : ℂ) + h * ζ) θ z ↔
      deriv (fun θ' => bfgsPsi T h ζ θ' z) θ
        + bfgsHbarInn g h z ζ (deriv (fun ζ' => bfgsPsi T h ζ' θ z) ζ) θ = 0 := by
  have hh0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have h1 : -4 * deriv (fun ζ' => bfgsPsi T h ζ' θ z) ζ / (h : ℂ) ^ 2
      = deriv (fun u => T u θ z) (I * (aSing : ℂ) + h * ζ) := by
    rw [← bfgs_eq_A6]
    field_simp
  have h2 : deriv (fun θ' => bfgsPsi T h ζ θ' z) θ
      = -((h : ℂ) / 4) * deriv (fun θ' => T (I * (aSing : ℂ) + h * ζ) θ' z) θ := by
    unfold bfgsPsi
    rw [deriv_const_mul_field]
  rw [← bfgsEq47_iff_HJ g hh]
  unfold BfgsEq47 bfgsHbarInn
  rw [h1, h2]
  obtain ⟨D, hD⟩ : ∃ D, D = deriv (fun θ' => T (I * (aSing : ℂ) + h * ζ) θ' z) θ := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = bfgsHbar g z (I * (aSing : ℂ) + h * ζ)
    (deriv (fun u => T u θ z) (I * (aSing : ℂ) + h * ζ)) θ := ⟨_, rfl⟩
  rw [← hD, ← hX]
  have e : -((h : ℂ) / 4) * D + -((h : ℂ) ^ 2 / 4) * X = -((h : ℂ) / 4) * (D + h * X) := by ring
  rw [e, mul_eq_zero]
  exact ⟨Or.inr, fun H => H.resolve_left (neg_ne_zero.mpr (div_ne_zero hh0 (by norm_num)))⟩

/-- `ψ₀(ia + hζ)² = -4/sinh²(hζ)`. -/
theorem bfgs_psi0_sq_inner (h : ℝ) (ζ : ℂ) :
    psi0 (I * (aSing : ℂ) + h * ζ) ^ 2 = -4 / Complex.sinh (h * ζ) ^ 2 := by
  unfold psi0
  rw [cosh_I_aSing_add, div_pow, mul_pow, I_sq]
  ring

/-- **The limit of the Hamiltonian (69)** as `h → 0`: `½ζ²w² - (1 + zg(θ))/(2ζ²)`. -/
theorem tendsto_bfgsHbarInn (g : TrigPoly) (z w θ : ℂ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    Tendsto (fun h : ℝ => bfgsHbarInn g h z ζ w θ) (𝓝[>] 0)
      (𝓝 (ζ ^ 2 * w ^ 2 / 2 - (1 + z * g.evalC θ) / (2 * ζ ^ 2))) := by
  have h1 := tendsto_Sinn hζ
  have hne : (-4 : ℂ) / ζ ^ 2 ≠ 0 := div_ne_zero (by norm_num) (pow_ne_zero 2 hζ)
  have h2 := ((h1.inv₀ hne).const_mul (-2 * w ^ 2)).add (h1.const_mul ((1 + z * g.evalC θ) / 8))
  have e : -2 * w ^ 2 * (-4 / ζ ^ 2)⁻¹ + (1 + z * g.evalC θ) / 8 * (-4 / ζ ^ 2)
      = ζ ^ 2 * w ^ 2 / 2 - (1 + z * g.evalC θ) / (2 * ζ ^ 2) := by
    field_simp
    ring
  rw [e] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hh)
  unfold bfgsHbarInn Sinn
  rw [bfgsHbar_eq]
  obtain ⟨P, hP⟩ : ∃ P, P = psi0 (I * (aSing : ℂ) + h * ζ) ^ 2 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = P⁻¹ := ⟨_, rfl⟩
  rw [← hP, div_eq_mul_inv _ (2 * P), mul_inv, mul_inv, ← hQ]
  field_simp
  ring

/-- **The inner equation (A.7)** for the amplitude `z` at the point `(ζ, θ)`:
`∂_θ ψ + ½ζ²(∂_ζ ψ)² - (1 + zg(θ))/(2ζ²) = 0`. -/
def BfgsInnerEq (g : TrigPoly) (z : ℂ) (ψ : ℂ → ℂ → ℂ) (ζ θ : ℂ) : Prop :=
  deriv (fun θ' => ψ ζ θ') θ + ζ ^ 2 * deriv (fun ζ' => ψ ζ' θ) ζ ^ 2 / 2
    - (1 + z * g.evalC θ) / (2 * ζ ^ 2) = 0

/-- `(-1/ζ)' = 1/ζ²`. -/
theorem bfgs_hasDerivAt_neg_inv {ζ : ℂ} (hζ : ζ ≠ 0) :
    HasDerivAt (fun ζ' : ℂ => -1 / ζ') (1 / ζ ^ 2) ζ := by
  have h1 := (hasDerivAt_inv hζ).const_mul (-1)
  have e : (fun ζ' : ℂ => -1 / ζ') = fun ζ' => -1 * ζ'⁻¹ := funext fun _ => div_eq_mul_inv _ _
  rw [e]
  refine h1.congr_deriv ?_
  rw [one_div]
  ring

/-- `-1/ζ` solves the inner equation for `z = 0`. -/
theorem bfgsInnerEq_zero (g : TrigPoly) {ζ : ℂ} (hζ : ζ ≠ 0) (θ : ℂ) :
    BfgsInnerEq g 0 (fun ζ' _ => -1 / ζ') ζ θ := by
  unfold BfgsInnerEq
  rw [deriv_const, (bfgs_hasDerivAt_neg_inv hζ).deriv]
  field_simp
  ring

/-! ## A.4 The domains -/

/-- **The inner domain (A.8)**: `Im ζ > -tan β₁ (Re ζ + c h^{γ-1})`,
`Im ζ < -tan β₂ Re ζ - κ`, `Im ζ < -tan β₀ Re ζ - κ`. -/
def bfgsInnDom (β₀ β₁ β₂ κ c γ h : ℝ) : Set ℂ :=
  {ζ | -Real.tan β₁ * (ζ.re + c * h ^ (γ - 1)) < ζ.im ∧ ζ.im < -Real.tan β₂ * ζ.re - κ ∧
    ζ.im < -Real.tan β₀ * ζ.re - κ}

/-- The second and the third inequality (A.8) define the sector `S^u` of (3.10). -/
theorem bfgsInnDom_eq (β₀ β₁ β₂ κ c γ h : ℝ) : bfgsInnDom β₀ β₁ β₂ κ c γ h
    = {ζ | -Real.tan β₁ * (ζ.re + c * h ^ (γ - 1)) < ζ.im} ∩ sectorU κ β₀ β₂ := rfl

/-- **Every point of `S^u` belongs to the domain (A.8) for small `h`**, since `γ < 1`. -/
theorem eventually_mem_bfgsInnDom {β₀ β₁ β₂ κ c γ : ℝ} (hβ₁ : 0 < β₁) (hβ₁' : β₁ < π / 2)
    (hc : 0 < c) (hγ : γ < 1) {ζ : ℂ} (hζ : ζ ∈ sectorU κ β₀ β₂) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ζ ∈ bfgsInnDom β₀ β₁ β₂ κ c γ h := by
  have ht : 0 < Real.tan β₁ := Real.tan_pos_of_pos_of_lt_pi_div_two hβ₁ hβ₁'
  have h1 : Tendsto (fun h : ℝ => Real.tan β₁ * c * h ^ (γ - 1)) (𝓝[>] 0) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (by linarith : γ - 1 < 0)).const_mul_atTop (by positivity)
  filter_upwards [h1.eventually_gt_atTop (-ζ.im - Real.tan β₁ * ζ.re)] with h hh
  refine ⟨?_, hζ.1, hζ.2⟩
  have e : -Real.tan β₁ * (ζ.re + c * h ^ (γ - 1))
      = -(Real.tan β₁ * ζ.re) - Real.tan β₁ * c * h ^ (γ - 1) := by ring
  rw [e]
  linarith

/-- **`S^u ⊂ {Im ζ < -Re ζ - κ₁}`** if `κ₆ ≥ κ₁` and `β₀ < π/4 < β₂`; so the points `ia + hζ`,
`ζ ∈ S^u`, belong to `D^out` for small `h`. -/
theorem bfgs_sectorU_subset_halfplane {β₀ β₂ κ₁ κ₆ : ℝ} (hβ₀ : 0 < β₀) (hβ₀' : β₀ < π / 4)
    (hβ₂ : π / 4 < β₂) (hβ₂' : β₂ < π / 2) (hκ : κ₁ ≤ κ₆) :
    sectorU κ₆ β₀ β₂ ⊆ {ζ | ζ.im < -ζ.re - κ₁} ∧
      ∀ ζ ∈ sectorU κ₆ β₀ β₂, ∀ ϱ₂ : ℝ, 0 < ϱ₂ →
        ∀ᶠ h : ℝ in 𝓝[>] 0, I * (aSing : ℂ) + h * ζ ∈ Dout ϱ₂ κ₁ h := by
  have h1 : ∀ ζ ∈ sectorU κ₆ β₀ β₂, ζ.im + ζ.re < -κ₁ := fun ζ hζ =>
    (sectorU_sum_lt hβ₀ hβ₀' hβ₂ hβ₂' hζ).trans_le (by linarith)
  refine ⟨fun ζ hζ => ?_, fun ζ hζ ϱ₂ hϱ => eventually_innPt_mem_Dout hϱ (h1 ζ hζ)⟩
  change ζ.im < -ζ.re - κ₁
  linarith [h1 ζ hζ]

/-- The domain of the solution of Theorem 4.12 of [BFGS12]: `{|Im ζ| > θ₀ Re ζ + κ₄}`. -/
def bfgsInnU (θ₀ κ₄ : ℝ) : Set ℂ := {ζ | θ₀ * ζ.re + κ₄ < |ζ.im|}

/-- The domain of `ψ₀^u` is open. -/
theorem isOpen_bfgsInnU (θ₀ κ₄ : ℝ) : IsOpen (bfgsInnU θ₀ κ₄) :=
  isOpen_lt (by fun_prop) (continuous_abs.comp Complex.continuous_im)

/-- The domain of `ψ₀^u` does not contain `ζ = 0`. -/
theorem ne_zero_of_mem_bfgsInnU {θ₀ κ₄ : ℝ} (hκ : 0 < κ₄) {ζ : ℂ} (hζ : ζ ∈ bfgsInnU θ₀ κ₄) :
    ζ ≠ 0 := by
  rintro rfl
  have h1 : θ₀ * (0 : ℂ).re + κ₄ < |(0 : ℂ).im| := hζ
  simp only [Complex.zero_re, Complex.zero_im, mul_zero, zero_add, abs_zero] at h1
  linarith

/-- **For `κ₆ ≥ 2κ₄` the domain (A.8) lies in the domain of `ψ₀^u`** of Theorem 4.12 taken with
`θ₀ = ½ tan β₂`. -/
theorem sectorU_subset_bfgsInnU {β₀ β₂ κ₄ κ₆ : ℝ} (hβ₀ : 0 < β₀) (hβ : β₀ < β₂) (hβ₂ : β₂ < π / 2)
    (hκ₄ : 0 < κ₄) (hκ : 2 * κ₄ ≤ κ₆) :
    sectorU κ₆ β₀ β₂ ⊆ bfgsInnU (Real.tan β₂ / 2) κ₄ ∧
      ∀ β₁ c γ h : ℝ, bfgsInnDom β₀ β₁ β₂ κ₆ c γ h ⊆ bfgsInnU (Real.tan β₂ / 2) κ₄ := by
  suffices H : sectorU κ₆ β₀ β₂ ⊆ bfgsInnU (Real.tan β₂ / 2) κ₄ from
    ⟨H, fun _ _ _ _ _ hζ => H hζ.2⟩
  rintro ζ ⟨h1, h2⟩
  have t0 : 0 < Real.tan β₀ := Real.tan_pos_of_pos_of_lt_pi_div_two hβ₀ (by linarith)
  have t2 : Real.tan β₀ < Real.tan β₂ :=
    Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) hβ₂ hβ
  change Real.tan β₂ / 2 * ζ.re + κ₄ < |ζ.im|
  have h3 := neg_abs_le ζ.im
  have h4 := le_abs_self ζ.im
  rcases le_or_gt 0 ζ.re with h5 | h5
  · have h6 : 0 ≤ Real.tan β₂ * ζ.re := mul_nonneg (by linarith) h5
    linarith
  · -- `x = -Re ζ > 0`
    by_contra h6
    rw [not_lt] at h6
    -- `|Im ζ| ≤ κ₄ - ½ tan β₂ x`, so `tan β₂ x ≤ 2κ₄`, and `|Im ζ| > 2κ₄ - tan β₀ x`
    have h7 : 0 ≤ |ζ.im| := abs_nonneg _
    have h8 : κ₆ - Real.tan β₀ * -ζ.re < |ζ.im| := by linarith
    have h9 : Real.tan β₀ * -ζ.re < Real.tan β₂ * -ζ.re :=
      mul_lt_mul_of_pos_right t2 (by linarith)
    nlinarith

/-! ## A.4 The quoted statements and the derivation of (E2) -/

/-- **Theorem 4.12, item 1, of [BFGS12] (Theorem 3.1 of [Baldoma06])** as Section A.4 quotes it: the
function `ψ₀(ζ, θ; μ)` is analytic on `{|Im ζ| > θ₀ Re ζ + κ₄} × 𝕋_σ × B(μ₀)`, `2π`-periodic in `θ`,
solves the inner equation (A.7) and has the form (A.9):
`ψ₀ = -1/ζ + μ ψ̄₀ + K`, `sup |ζ^{ℓ+1} ∂_ζ ψ̄₀| < ∞`. (The uniqueness of `∂_ζ ψ̄₀` is not used.) -/
structure BFGSInnerSol (g : TrigPoly) (μ₀ σ θ₀ κ₄ : ℝ) (ℓ : ℕ) (ψ₀ ψb : ℂ → ℂ → ℂ → ℂ)
    (K : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ℂ => ψ₀ p.1 p.2.1 p.2.2)
    (bfgsInnU θ₀ κ₄ ×ˢ strip σ ×ˢ ball (0 : ℂ) μ₀)
  periodic : ∀ ζ ∈ bfgsInnU θ₀ κ₄, ∀ θ ∈ strip σ, ∀ μ ∈ ball (0 : ℂ) μ₀,
    ψ₀ ζ (θ + 2 * π) μ = ψ₀ ζ θ μ
  eq_A7 : ∀ ζ ∈ bfgsInnU θ₀ κ₄, ∀ θ ∈ strip σ, ∀ μ ∈ ball (0 : ℂ) μ₀,
    BfgsInnerEq g μ (fun ζ' θ' => ψ₀ ζ' θ' μ) ζ θ
  form_A9 : ∀ ζ ∈ bfgsInnU θ₀ κ₄, ∀ θ ∈ strip σ, ∀ μ ∈ ball (0 : ℂ) μ₀,
    ψ₀ ζ θ μ = -1 / ζ + μ * ψb ζ θ μ + K μ
  bound_A9 : ∃ C : ℝ, ∀ ζ ∈ bfgsInnU θ₀ κ₄, ∀ θ ∈ strip σ, ∀ μ ∈ ball (0 : ℂ) μ₀,
    ‖ζ ^ (ℓ + 1) * deriv (fun ζ' => ψb ζ' θ μ) ζ‖ ≤ C

/-- **The estimate (A.10)** (Theorem 4.16 of [BFGS12]) for one `ε`, the family `T` and the solution
`ψ₀` of the inner equation: `|∂_ζ ψ^u - ∂_ζ ψ₀^u| ≤ b₁₀ ε^{1/β}/|ζ|^{2r - 1/β}` on the domain
(A.8) with `κ = κ₆`, `c = c₁`, for `θ ∈ 𝕋_σ`, `μ ∈ B(μ₀)`. -/
def BFGSThm416 (μ₀ σ β₀ β₁ β₂ κ₆ c₁ γ β r b₁₀ ε : ℝ) (T ψ₀ : ℂ → ℂ → ℂ → ℂ) : Prop :=
  ∀ ζ ∈ bfgsInnDom β₀ β₁ β₂ κ₆ c₁ γ ε, ∀ θ ∈ strip σ, ∀ μ ∈ ball (0 : ℂ) μ₀,
    ‖deriv (fun ζ' => bfgsPsi T ε ζ' θ μ) ζ - deriv (fun ζ' => ψ₀ ζ' θ μ) ζ‖
      ≤ b₁₀ * ε ^ (1 / β) / ‖ζ‖ ^ (2 * r - 1 / β)

/-- **The derivation of (E2)**: the estimate (A.10) with `β = r = 1` for all small `h`, with `b₁₀`
independent of `h`, and (A.6) give
`lim_{h → 0} h² ∂_u T^u(ia + hζ, θ) = -4 ∂_ζ ψ₀^u(ζ, θ)` for `ζ ∈ S^u`, `θ ∈ 𝕋_σ`. -/
theorem bfgs_tendsto_of_thm416 {μ₀ σ β₀ β₁ β₂ κ₆ c₁ γ b₁₀ ε₀ : ℝ} {T : ℝ → ℂ → ℂ → ℂ → ℂ}
    {ψ₀ : ℂ → ℂ → ℂ → ℂ} (hβ₁ : 0 < β₁) (hβ₁' : β₁ < π / 2) (hc₁ : 0 < c₁) (hγ : γ < 1)
    (hε₀ : 0 < ε₀) (H : ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      BFGSThm416 μ₀ σ β₀ β₁ β₂ κ₆ c₁ γ 1 1 b₁₀ ε (T ε) ψ₀) {ζ θ z : ℂ}
    (hζ : ζ ∈ sectorU κ₆ β₀ β₂) (hθ : θ ∈ strip σ) (hz : z ∈ ball (0 : ℂ) μ₀) :
    Tendsto (fun h : ℝ => (h : ℂ) ^ 2 * deriv (fun u => T h u θ z) (I * (aSing : ℂ) + h * ζ))
      (𝓝[>] 0) (𝓝 (-4 * deriv (fun ζ' => ψ₀ ζ' θ z) ζ)) := by
  have h1 : Tendsto (fun h : ℝ => deriv (fun ζ' => bfgsPsi (T h) h ζ' θ z) ζ) (𝓝[>] 0)
      (𝓝 (deriv (fun ζ' => ψ₀ ζ' θ z) ζ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h2 : Tendsto (fun h : ℝ => b₁₀ * h / ‖ζ‖) (𝓝[>] 0) (𝓝 0) := by
      have h3 : Continuous fun h : ℝ => b₁₀ * h / ‖ζ‖ := by fun_prop
      have h4 := h3.tendsto 0
      rw [mul_zero, zero_div] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun h => norm_nonneg _) ?_ h2
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hε₀).filter_mono nhdsWithin_le_nhds,
      eventually_mem_bfgsInnDom hβ₁ hβ₁' hc₁ hγ hζ] with h hh hlt hm
    have h5 := H h hh hlt ζ hm θ hθ z hz
    have e : (2 * 1 - 1 / 1 : ℝ) = 1 := by norm_num
    rwa [e, div_one, Real.rpow_one, Real.rpow_one] at h5
  refine (h1.const_mul (-4)).congr fun h => ?_
  exact (bfgs_eq_A6 (T h) h ζ θ z).symm

/-- **The results of [BFGS12] and [Baldoma06] on which (E2) is based**, for the pendulum with the
profile `g`, as Section A.4 quotes them, for one pair `γ ∈ (0, 1)`, `c₁ > 0` (Theorem 4.16 states
them for every pair; the paper notes that one value of `γ` is enough). For all `μ₀, σ > 0` and all
angles `β₀ ∈ (0, π/4)`, `β₂ ∈ (π/4, π/2)`:
* (Theorems 4.3, 4.4, Proposition 6.4) for some `0 < ρ₁ < ρ₂`, `κ₁ > 0` and constants `b₁, b₂` there
  is a family `T_ε`, `0 < ε < ε₀`, of solutions of (47) with the properties `BFGSOuter`;
* (Theorem 4.12, item 1, with `θ₀ = ½ tan β₂`) there is the solution `ψ₀` of the inner equation;
* (Theorem 4.16, `β = r = 1`) for `κ₆` large enough, in any case `κ₆ ≥ 2κ₄`, the estimate (A.10)
  holds for small `ε` with a constant `b₁₀` that does not depend on `ε` and `μ`. -/
def BFGSInnerStatement (g : TrigPoly) (γ c₁ : ℝ) : Prop :=
  ∀ μ₀ σ β₀ β₂ : ℝ, 0 < μ₀ → 0 < σ → 0 < β₀ → β₀ < π / 4 → π / 4 < β₂ → β₂ < π / 2 →
    ∃ (ρ₁ ρ₂ κ₁ b₁ b₂ ε₀ κ₄ : ℝ) (T : ℝ → ℂ → ℂ → ℂ → ℂ) (ψ₀ ψb : ℂ → ℂ → ℂ → ℂ) (K : ℂ → ℂ),
      0 < ρ₁ ∧ ρ₁ < ρ₂ ∧ 0 < κ₁ ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < ε₀ ∧ 0 < κ₄ ∧
      (∀ ε : ℝ, 0 < ε → ε < ε₀ → BFGSOuter g μ₀ σ (π / 4) ρ₁ ρ₂ κ₁ 1 0 2 b₁ b₂ ε (T ε)) ∧
      BFGSInnerSol g μ₀ σ (Real.tan β₂ / 2) κ₄ 2 ψ₀ ψb K ∧
      ∃ κ' : ℝ, 2 * κ₄ ≤ κ' ∧ ∀ κ₆ : ℝ, κ' ≤ κ₆ →
        ∃ b₁₀ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ →
          BFGSThm416 μ₀ σ β₀ (π / 4) β₂ κ₆ c₁ γ 1 1 b₁₀ ε (T ε) ψ₀

/-- **Clarification 1 of Section A.4**: for small `h` the derivative `∂_u` of the function of
Theorem 4.4 (a function with the properties `BFGSOuter`) coincides with that of the solution of (E1)
constructed in Section A.7, on `D^loc ∪ D^out` with the same `ϱ₁`, `ϱ₂` and a larger `κ`. -/
theorem bfgs_deriv_eq_TSol {g : TrigPoly} (hg : g.MeanZero) {R₀ σ ρ₁ ρ₂ κ₁ b₁ b₂ : ℝ}
    (hR₀ : 0 < R₀) (hσ : 0 < σ) (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂) (hκ₁ : 0 < κ₁) (hb₁ : 0 < b₁) :
    ∃ κ h₀ : ℝ, κ₁ ≤ κ ∧ 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ → ∀ T : ℂ → ℂ → ℂ → ℂ,
      BFGSOuter g (R₀ + 1) σ (π / 4) ρ₁ ρ₂ κ₁ 1 0 2 b₁ b₂ h T →
        ∀ z ∈ ball (0 : ℂ) R₀, ∀ θ ∈ strip σ, ∀ u ∈ Dloc ρ₁ ∪ Dout ρ₂ κ h,
          deriv (fun u' => T u' θ z) u = deriv (fun u' => TSol g h u' θ z) u := by
  obtain ⟨κ₁', h₁', C_E', hκ₁', hh₁', hCE', -, hsol⟩ := E1_exists hR₀ hg hσ hρ₁ hρ
  obtain ⟨κ, hκ⟩ : ∃ x, x = max κ₁ κ₁' := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ x, x = max (max b₁ b₂ / 4) C_E' := ⟨_, rfl⟩
  have hκ0 : 0 < κ := lt_of_lt_of_le hκ₁ (hκ ▸ le_max_left _ _)
  have hC0 : 0 ≤ C := hCE'.le.trans (hC ▸ le_max_right _ _)
  obtain ⟨h₂, hh₂, hsm⟩ := exists_small_unique g σ (κ := κ) (C := C) hR₀ hκ0 hC0
  refine ⟨κ, min h₁' h₂, hκ ▸ le_max_left _ _, by positivity,
    fun h hh hlt T hT z hz θ hθ u hu => ?_⟩
  obtain ⟨h5, h6, h7, h8⟩ := hsm h hh (hlt.trans_le (min_le_right _ _))
  have hT1 := (e1Sol_of_bfgs hρ₁ hκ₁ hh hb₁.le hT).mono
    (κ := κ) (C := C) (hκ ▸ le_max_left _ _) (hC ▸ le_max_left _ _) hh.le
  have hT2 := (hsol h hh (hlt.trans_le (min_le_left _ _))).mono (κ := κ) (C := C)
    (hκ ▸ le_max_right _ _) (hC ▸ le_max_right _ _) hh.le
  exact deriv_unique hg hT1 hT2 hρ₁ hρ hh h5 h6 hC0 h7 h8 (mem_ball_zero_iff.mp hz).le hθ hu

/-- **(E2) follows from the quoted results** (Section A.4): for `|z| < R₀`, `θ ∈ 𝕋_σ`, `ζ ∈ S^u`
and the solution `T^u` of (E1) constructed in Section A.7
`lim h² ∂_u T^u(ia + hζ, θ; z) = -4 ∂_ζ ψ₀^u(ζ, θ; z)`. Here `κ₆ ≥ 2κ₄`. In the proof `κ₆` is taken
also not smaller than `κ₁`, so that the points `ia + hζ` lie in `D^out`, and `∂_u` of the function
of Theorem 4.4 is replaced by that of the function of (E1) (`bfgs_deriv_eq_TSol`, clarification 1 of
the paper). -/
theorem E2_limit_of_BFGS {g : TrigPoly} (hg : g.MeanZero) {γ c₁ : ℝ} (hγ : γ < 1) (hc₁ : 0 < c₁)
    (H : BFGSInnerStatement g γ c₁) {R₀ σ β₀ β₂ : ℝ} (hR₀ : 0 < R₀) (hσ : 0 < σ) (hβ₀ : 0 < β₀)
    (hβ₀' : β₀ < π / 4) (hβ₂ : π / 4 < β₂) (hβ₂' : β₂ < π / 2) :
    ∃ (κ₄ κ₆ : ℝ) (ψ₀ ψb : ℂ → ℂ → ℂ → ℂ) (K : ℂ → ℂ), 0 < κ₄ ∧ 2 * κ₄ ≤ κ₆ ∧
      BFGSInnerSol g (R₀ + 1) σ (Real.tan β₂ / 2) κ₄ 2 ψ₀ ψb K ∧
      ∀ z ∈ ball (0 : ℂ) R₀, ∀ θ ∈ strip σ, ∀ ζ ∈ sectorU κ₆ β₀ β₂,
        Tendsto (fun h : ℝ => (h : ℂ) ^ 2
          * deriv (fun u => TSol g h u θ z) (I * (aSing : ℂ) + h * ζ)) (𝓝[>] 0)
          (𝓝 (-4 * deriv (fun ζ' => ψ₀ ζ' θ z) ζ)) := by
  have hπ := Real.pi_pos
  obtain ⟨ρ₁, ρ₂, κ₁, b₁, b₂, ε₀, κ₄, T, ψ₀, ψb, K, hρ₁, hρ, hκ₁, hb₁, hb₂, hε₀, hκ₄, hout, hinn,
    κ', hκ', h1⟩ := H (R₀ + 1) σ β₀ β₂ (by linarith) hσ hβ₀ hβ₀' hβ₂ hβ₂'
  obtain ⟨κ, h₂, hκ, hh₂, heq⟩ := bfgs_deriv_eq_TSol (b₂ := b₂) hg hR₀ hσ hρ₁ hρ hκ₁ hb₁
  obtain ⟨b₁₀, ε₁, hε₁, h2⟩ := h1 (max κ' κ) (le_max_left _ _)
  refine ⟨κ₄, max κ' κ, ψ₀, ψb, K, hκ₄, hκ'.trans (le_max_left _ _), hinn,
    fun z hz θ hθ ζ hζ => ?_⟩
  have hz1 : z ∈ ball (0 : ℂ) (R₀ + 1) := ball_subset_ball (by linarith) hz
  have h3 := bfgs_tendsto_of_thm416 (by linarith) (by linarith) hc₁ hγ hε₁ h2 hζ hθ hz1
  refine h3.congr' ?_
  have hev : ∀ᶠ h : ℝ in 𝓝[>] 0, h < min ε₀ h₂ :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
  filter_upwards [hev, self_mem_nhdsWithin,
    (bfgs_sectorU_subset_halfplane hβ₀ hβ₀' hβ₂ hβ₂' (le_max_right κ' κ)).2 ζ hζ ρ₂ (hρ₁.trans hρ)]
    with h hlt hh hu
  have hh : 0 < h := hh
  rw [heq h hh (hlt.trans_le (min_le_right _ _)) (T h)
    (hout h hh (hlt.trans_le (min_le_left _ _))) z hz θ hθ _ (Or.inr hu)]

/-- **Statement (E2) from the quoted results of [BFGS12] and [Baldoma06].** (In this project (E2) is
proved without them: `E2_holds`.) -/
theorem E2_of_BFGS {γ c₁ : ℝ} (hγ : γ < 1) (hc₁ : 0 < c₁)
    (H : ∀ g : TrigPoly, g.MeanZero → BFGSInnerStatement g γ c₁) : E2Statement := by
  refine E2Statement_iff.mpr fun R₀ g σ hR₀ hg hσ β₀ β₂ h1 h2 h3 h4 => ?_
  obtain ⟨κ₄, κ₆, ψ₀, ψb, K, hκ₄, hκ₆, -, h5⟩ :=
    E2_limit_of_BFGS hg hγ hc₁ (H g hg) hR₀ hσ h1 h2 h3 h4
  exact ⟨κ₆, by linarith, fun z hz θ hθ ζ hζ => ⟨_, h5 z hz θ hθ ζ hζ⟩⟩

/-! ## A.4 The normalization of Section 11 -/

/-- **Equation (A.11)** for the amplitude `z` at the point `(ζ, θ)`:
`(∂_θ + ∂_ζ) ψ = ⅛ζ²(∂_ζ ψ)² - 2zg(θ)/ζ²`. -/
def BfgsInnerEq11 (g : TrigPoly) (z : ℂ) (ψ : ℂ → ℂ → ℂ) (ζ θ : ℂ) : Prop :=
  deriv (fun θ' => ψ ζ θ') θ + deriv (fun ζ' => ψ ζ' θ) ζ
    = ζ ^ 2 * deriv (fun ζ' => ψ ζ' θ) ζ ^ 2 / 8 - 2 * z * g.evalC θ / ζ ^ 2

/-- The derivatives of `ψ₀ = -1/ζ - ψ/4 + c`. -/
theorem bfgs_norm_derivs {ψ : ℂ → ℂ → ℂ} {c ζ θ : ℂ} (hζ : ζ ≠ 0)
    (hψ : DifferentiableAt ℂ (fun ζ' => ψ ζ' θ) ζ) :
    deriv (fun ζ' => -1 / ζ' - ψ ζ' θ / 4 + c) ζ
        = 1 / ζ ^ 2 - deriv (fun ζ' => ψ ζ' θ) ζ / 4 ∧
      deriv (fun θ' => -1 / ζ - ψ ζ θ' / 4 + c) θ = -(deriv (fun θ' => ψ ζ θ') θ / 4) := by
  constructor
  · exact (((bfgs_hasDerivAt_neg_inv hζ).fun_sub (hψ.hasDerivAt.div_const 4)).add_const c).deriv
  · have e : (fun θ' => -1 / ζ - ψ ζ θ' / 4 + c) = fun θ' => (-1 / ζ + c) - ψ ζ θ' / 4 := by
      funext θ'
      ring
    rw [e, deriv_const_sub, deriv_div_const]

/-- **The change of the normalization**: if `ψ₀ = -1/ζ - ¼ψ + const`, then the inner equation (A.7)
for `ψ₀` is equivalent to (A.11) for `ψ`, and `Φ₀ = -4 ∂_ζ ψ₀ = -4ζ^{-2} + ∂_ζ ψ`. -/
theorem bfgsInnerEq_iff_A11 (g : TrigPoly) (z : ℂ) {ψ : ℂ → ℂ → ℂ} (c : ℂ) {ζ θ : ℂ} (hζ : ζ ≠ 0)
    (hψ : DifferentiableAt ℂ (fun ζ' => ψ ζ' θ) ζ) :
    (BfgsInnerEq g z (fun ζ' θ' => -1 / ζ' - ψ ζ' θ' / 4 + c) ζ θ ↔ BfgsInnerEq11 g z ψ ζ θ) ∧
      -4 * deriv (fun ζ' => -1 / ζ' - ψ ζ' θ / 4 + c) ζ
        = -4 / ζ ^ 2 + deriv (fun ζ' => ψ ζ' θ) ζ := by
  obtain ⟨h1, h2⟩ := bfgs_norm_derivs (c := c) hζ hψ
  constructor
  · unfold BfgsInnerEq BfgsInnerEq11
    rw [h1, h2]
    obtain ⟨A, hA⟩ : ∃ A, A = deriv (fun θ' => ψ ζ θ') θ := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, B = deriv (fun ζ' => ψ ζ' θ) ζ := ⟨_, rfl⟩
    rw [← hA, ← hB]
    have e : -(A / 4) + ζ ^ 2 * (1 / ζ ^ 2 - B / 4) ^ 2 / 2
        - (1 + z * g.evalC θ) / (2 * ζ ^ 2)
        = -(1 / 4) * (A + B - (ζ ^ 2 * B ^ 2 / 8 - 2 * z * g.evalC θ / ζ ^ 2)) := by
      field_simp
      ring
    rw [e, mul_eq_zero, sub_eq_zero]
    exact ⟨fun H => H.resolve_left (by norm_num), Or.inr⟩
  · rw [h1]
    ring

/-- **Equation (11.4) is the derivative of (A.11) with respect to `ζ`**: for `φ = ∂_ζ ψ`
`(∂_θ + ∂_ζ) φ = ∂_ζ(⅛ζ²φ²) + 4zg(θ)/ζ³`. -/
theorem bfgs_eq_11_4_of_A11 (g : TrigPoly) (z : ℂ) {ψ : ℂ → ℂ → ℂ} {ζ₀ θ₀ : ℂ} (hζ₀ : ζ₀ ≠ 0)
    (hψ : AnalyticAt ℂ (fun p : ℂ × ℂ => ψ p.1 p.2) (ζ₀, θ₀))
    (heq : ∀ᶠ ζ in 𝓝 ζ₀, BfgsInnerEq11 g z ψ ζ θ₀) :
    deriv (fun θ' => deriv (fun ζ' => ψ ζ' θ') ζ₀) θ₀
        + deriv (fun ζ => deriv (fun ζ' => ψ ζ' θ₀) ζ) ζ₀
      = deriv (fun ζ => ζ ^ 2 * deriv (fun ζ' => ψ ζ' θ₀) ζ ^ 2 / 8) ζ₀
        + 4 * z * g.evalC θ₀ / ζ₀ ^ 3 := by
  obtain ⟨F, hF⟩ : ∃ F : ℂ × ℂ → ℂ, F = fun p => ψ p.1 p.2 := ⟨_, rfl⟩
  rw [← hF] at hψ
  have hev := hψ.eventually_analyticAt
  have cζ : Tendsto (fun ζ : ℂ => ((ζ, θ₀) : ℂ × ℂ)) (𝓝 ζ₀) (𝓝 (ζ₀, θ₀)) :=
    (Continuous.prodMk_left θ₀).tendsto ζ₀
  have cθ : Tendsto (fun θ : ℂ => ((ζ₀, θ) : ℂ × ℂ)) (𝓝 θ₀) (𝓝 (ζ₀, θ₀)) :=
    (Continuous.prodMk_right ζ₀).tendsto θ₀
  -- the partial derivatives of `ψ` near the point
  have p1 : (fun ζ => deriv (fun ζ' => ψ ζ' θ₀) ζ) =ᶠ[𝓝 ζ₀] fun ζ => dir2 (1, 0) F (ζ, θ₀) := by
    filter_upwards [cζ.eventually hev] with ζ h
    have h1 := (hasDerivAt_dir2_fst (f := F) (x := ζ) (θ := θ₀) h.differentiableAt).deriv
    rw [hF] at h1 ⊢
    exact h1
  have p2 : (fun θ => deriv (fun ζ' => ψ ζ' θ) ζ₀) =ᶠ[𝓝 θ₀] fun θ => dir2 (1, 0) F (ζ₀, θ) := by
    filter_upwards [cθ.eventually hev] with θ h
    have h1 := (hasDerivAt_dir2_fst (f := F) (x := ζ₀) (θ := θ) h.differentiableAt).deriv
    rw [hF] at h1 ⊢
    exact h1
  have p3 : (fun ζ => deriv (fun θ' => ψ ζ θ') θ₀) =ᶠ[𝓝 ζ₀] fun ζ => dir2 (0, 1) F (ζ, θ₀) := by
    filter_upwards [cζ.eventually hev] with ζ h
    have h1 := (hasDerivAt_dir2_snd (f := F) (x := ζ) (θ := θ₀) h.differentiableAt).deriv
    rw [hF] at h1 ⊢
    exact h1
  have a1 := analyticAt_dir2 hψ (1, 0)
  have a2 := analyticAt_dir2 hψ (0, 1)
  -- the two mixed derivatives
  have d1 : deriv (fun θ' => deriv (fun ζ' => ψ ζ' θ') ζ₀) θ₀
      = dir2 (0, 1) (dir2 (1, 0) F) (ζ₀, θ₀) := by
    rw [p2.deriv_eq]
    exact (hasDerivAt_dir2_snd a1.differentiableAt).deriv
  have d2 : HasDerivAt (fun ζ => deriv (fun θ' => ψ ζ θ') θ₀)
      (dir2 (1, 0) (dir2 (0, 1) F) (ζ₀, θ₀)) ζ₀ :=
    (hasDerivAt_dir2_fst a2.differentiableAt).congr_of_eventuallyEq p3
  have d3 : HasDerivAt (fun ζ => deriv (fun ζ' => ψ ζ' θ₀) ζ)
      (deriv (fun ζ => deriv (fun ζ' => ψ ζ' θ₀) ζ) ζ₀) ζ₀ :=
    ((hasDerivAt_dir2_fst a1.differentiableAt).congr_of_eventuallyEq p1).differentiableAt.hasDerivAt
  -- the derivative of the two sides of (A.11)
  have d4 : HasDerivAt (fun ζ => ζ ^ 2 * deriv (fun ζ' => ψ ζ' θ₀) ζ ^ 2 / 8)
      (deriv (fun ζ => ζ ^ 2 * deriv (fun ζ' => ψ ζ' θ₀) ζ ^ 2 / 8) ζ₀) ζ₀ :=
    (((differentiableAt_id.pow 2).mul (d3.differentiableAt.pow 2)).div_const 8).hasDerivAt
  have d5 : HasDerivAt (fun ζ : ℂ => 2 * z * g.evalC θ₀ / ζ ^ 2)
      (-(4 * z * g.evalC θ₀ / ζ₀ ^ 3)) ζ₀ := by
    have h1 := ((hasDerivAt_pow 2 ζ₀).inv (pow_ne_zero 2 hζ₀)).const_mul (2 * z * g.evalC θ₀)
    refine (h1.congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun ζ => div_eq_mul_inv _ _)
    push_cast
    field_simp
    ring
  have h1 := (d2.fun_add d3).congr_of_eventuallyEq
    (f₁ := fun ζ => ζ ^ 2 * deriv (fun ζ' => ψ ζ' θ₀) ζ ^ 2 / 8 - 2 * z * g.evalC θ₀ / ζ ^ 2)
    (by filter_upwards [heq] with ζ h using Eq.symm h)
  have h2 := h1.unique (d4.fun_sub d5)
  rw [d1, dir2_comm hψ (0, 1) (1, 0), h2]
  ring

section

variable {g : TrigPoly} {μ₀ σ θ₀ κ₄ : ℝ} {ℓ : ℕ} {ψ₀ ψb : ℂ → ℂ → ℂ → ℂ} {K : ℂ → ℂ}

/-- `∂_ζ ψ₀ = 1/ζ² + μ ∂_ζ ψ̄₀` for the solution of the form (A.9). -/
theorem BFGSInnerSol.deriv_form (H : BFGSInnerSol g μ₀ σ θ₀ κ₄ ℓ ψ₀ ψb K) (hκ₄ : 0 < κ₄)
    {ζ θ μ : ℂ} (hζ : ζ ∈ bfgsInnU θ₀ κ₄) (hθ : θ ∈ strip σ) (hμ : μ ∈ ball (0 : ℂ) μ₀) :
    DifferentiableAt ℂ (fun ζ' => ψ₀ ζ' θ μ) ζ ∧
      deriv (fun ζ' => ψ₀ ζ' θ μ) ζ = 1 / ζ ^ 2 + μ * deriv (fun ζ' => ψb ζ' θ μ) ζ := by
  have hζ0 := ne_zero_of_mem_bfgsInnU hκ₄ hζ
  have h1 := bfgs_hasDerivAt_neg_inv hζ0
  have h2 : DifferentiableAt ℂ (fun ζ' => ψ₀ ζ' θ μ) ζ :=
    DifferentiableAt.comp (g := fun p : ℂ × ℂ × ℂ => ψ₀ p.1 p.2.1 p.2.2)
      (f := fun ζ' : ℂ => ((ζ', θ, μ) : ℂ × ℂ × ℂ)) ζ
      (H.analytic (ζ, θ, μ) ⟨hζ, hθ, hμ⟩).differentiableAt (by fun_prop)
  refine ⟨h2, ?_⟩
  have h3 : (fun ζ' => ψ₀ ζ' θ μ - -1 / ζ' - K μ) =ᶠ[𝓝 ζ] fun ζ' => μ * ψb ζ' θ μ := by
    filter_upwards [(isOpen_bfgsInnU θ₀ κ₄).mem_nhds hζ] with ζ' hζ'
    rw [H.form_A9 ζ' hζ' θ hθ μ hμ]
    ring
  have h4 := ((h2.hasDerivAt.fun_sub h1).sub_const (K μ)).deriv
  have h5 := h3.deriv_eq
  rw [deriv_const_mul_field] at h5
  have h6 : deriv (fun ζ' => ψ₀ ζ' θ μ) ζ - 1 / ζ ^ 2 = μ * deriv (fun ζ' => ψb ζ' θ μ) ζ :=
    h4.symm.trans h5
  linear_combination h6

/-- **The function `φ^u = -4z ∂_ζ ψ̄₀^u` of Section 11 from the solution of Theorem 4.12**
(`ℓ = 2`): for `ζ` in the domain of `ψ₀^u`, `θ ∈ 𝕋_σ`, `|z| < μ₀`
* `Φ₀^u = -4 ∂_ζ ψ₀^u = -4ζ^{-2} + φ^u` (representation (11.2));
* `|φ^u| ≤ C|z||ζ|^{-3}`;
* `φ^u` satisfies equation (11.4). -/
theorem BFGSInnerSol.phi (H : BFGSInnerSol g μ₀ σ θ₀ κ₄ 2 ψ₀ ψb K) (hκ₄ : 0 < κ₄) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ ∈ bfgsInnU θ₀ κ₄, ∀ θ ∈ strip σ, ∀ z ∈ ball (0 : ℂ) μ₀,
      -4 * deriv (fun ζ' => ψ₀ ζ' θ z) ζ
        = -4 / ζ ^ 2 + -4 * z * deriv (fun ζ' => ψb ζ' θ z) ζ ∧
      ‖-4 * z * deriv (fun ζ' => ψb ζ' θ z) ζ‖ ≤ C * ‖z‖ * ‖ζ‖⁻¹ ^ 3 ∧
      deriv (fun θ' => -4 * z * deriv (fun ζ' => ψb ζ' θ' z) ζ) θ
          + deriv (fun ζ₁ => -4 * z * deriv (fun ζ' => ψb ζ' θ z) ζ₁) ζ
        = deriv (fun ζ₁ => ζ₁ ^ 2 * (-4 * z * deriv (fun ζ' => ψb ζ' θ z) ζ₁) ^ 2 / 8) ζ
          + 4 * z * g.evalC θ / ζ ^ 3 := by
  obtain ⟨C, hC⟩ := H.bound_A9
  refine ⟨4 * |C|, by positivity, fun ζ hζ θ hθ z hz => ⟨?_, ?_, ?_⟩⟩
  · rw [(H.deriv_form hκ₄ hζ hθ hz).2]
    ring
  · have hζ0 : 0 < ‖ζ‖ := norm_pos_iff.mpr (ne_zero_of_mem_bfgsInnU hκ₄ hζ)
    have h0 := (hC ζ hζ θ hθ z hz).trans (le_abs_self C)
    rw [norm_mul, norm_pow] at h0
    have h1 : ‖ζ‖ ^ 3 * ‖deriv (fun ζ' => ψb ζ' θ z) ζ‖ ≤ |C| := h0
    have h2 : ‖deriv (fun ζ' => ψb ζ' θ z) ζ‖ ≤ |C| * ‖ζ‖⁻¹ ^ 3 := by
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      linarith
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat]
    calc 4 * ‖z‖ * ‖deriv (fun ζ' => ψb ζ' θ z) ζ‖ ≤ 4 * ‖z‖ * (|C| * ‖ζ‖⁻¹ ^ 3) := by gcongr
      _ = 4 * |C| * ‖z‖ * ‖ζ‖⁻¹ ^ 3 := by ring
  · -- `ψ = -4(ψ₀ + 1/ζ)`, so that `ψ₀ = -1/ζ - ψ/4`
    have hζ0 := ne_zero_of_mem_bfgsInnU hκ₄ hζ
    obtain ⟨ψ, hψ⟩ : ∃ ψ : ℂ → ℂ → ℂ, ψ = fun ζ' θ' => -4 * (ψ₀ ζ' θ' z + 1 / ζ') := ⟨_, rfl⟩
    have hinv : ∀ ζ' : ℂ, ζ' ≠ 0 → HasDerivAt (fun w : ℂ => 1 / w) (-(1 / ζ' ^ 2)) ζ' := by
      intro ζ' hζ'
      have h1 := (bfgs_hasDerivAt_neg_inv hζ').fun_neg
      have e : (fun w : ℂ => 1 / w) = fun w => -(-1 / w) := by
        funext w
        ring
      rw [e]
      exact h1
    have hder : ∀ ζ' ∈ bfgsInnU θ₀ κ₄, ∀ θ' ∈ strip σ,
        HasDerivAt (fun w => ψ w θ') (-4 * z * deriv (fun w => ψb w θ' z) ζ') ζ' := by
      intro ζ' hζ' θ' hθ'
      obtain ⟨h1, h2⟩ := H.deriv_form hκ₄ hζ' hθ' hz
      have h3 := h1.hasDerivAt
      rw [h2] at h3
      rw [hψ]
      refine ((h3.fun_add (hinv ζ' (ne_zero_of_mem_bfgsInnU hκ₄ hζ'))).const_mul
        (-4)).congr_deriv ?_
      ring
    have hform : ∀ ζ' θ' : ℂ, ψ₀ ζ' θ' z = -1 / ζ' - ψ ζ' θ' / 4 + 0 := by
      intro ζ' θ'
      rw [hψ]
      ring
    have hA11 : ∀ᶠ ζ' in 𝓝 ζ, BfgsInnerEq11 g z ψ ζ' θ := by
      filter_upwards [(isOpen_bfgsInnU θ₀ κ₄).mem_nhds hζ] with ζ' hζ'
      have h1 := H.eq_A7 ζ' hζ' θ hθ z hz
      have e : (fun ζ' θ' => ψ₀ ζ' θ' z) = fun ζ' θ' => -1 / ζ' - ψ ζ' θ' / 4 + 0 := by
        funext ζ' θ'
        exact hform ζ' θ'
      rw [e] at h1
      exact (bfgsInnerEq_iff_A11 g z 0 (ne_zero_of_mem_bfgsInnU hκ₄ hζ')
        (hder ζ' hζ' θ hθ).differentiableAt).1.mp h1
    have han : AnalyticAt ℂ (fun p : ℂ × ℂ => ψ p.1 p.2) (ζ, θ) := by
      rw [hψ]
      have h1 : AnalyticAt ℂ (fun p : ℂ × ℂ => ψ₀ p.1 p.2 z) (ζ, θ) :=
        AnalyticAt.comp (g := fun p : ℂ × ℂ × ℂ => ψ₀ p.1 p.2.1 p.2.2)
          (f := fun p : ℂ × ℂ => ((p.1, p.2, z) : ℂ × ℂ × ℂ)) (x := (ζ, θ))
          (H.analytic (ζ, θ, z) ⟨hζ, hθ, hz⟩)
          (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const))
      exact analyticAt_const.mul (h1.add (analyticAt_const.div analyticAt_fst hζ0))
    have h1 := bfgs_eq_11_4_of_A11 g z hζ0 han hA11
    have q1 : (fun θ' => deriv (fun ζ' => ψ ζ' θ') ζ)
        =ᶠ[𝓝 θ] fun θ' => -4 * z * deriv (fun ζ' => ψb ζ' θ' z) ζ := by
      filter_upwards [(isOpen_strip σ).mem_nhds hθ] with θ' hθ'
      exact (hder ζ hζ θ' hθ').deriv
    have q2 : (fun ζ₁ => deriv (fun ζ' => ψ ζ' θ) ζ₁)
        =ᶠ[𝓝 ζ] fun ζ₁ => -4 * z * deriv (fun ζ' => ψb ζ' θ z) ζ₁ := by
      filter_upwards [(isOpen_bfgsInnU θ₀ κ₄).mem_nhds hζ] with ζ₁ hζ₁
      exact (hder ζ₁ hζ₁ θ hθ).deriv
    have q3 : (fun ζ₁ => ζ₁ ^ 2 * deriv (fun ζ' => ψ ζ' θ) ζ₁ ^ 2 / 8)
        =ᶠ[𝓝 ζ] fun ζ₁ => ζ₁ ^ 2 * (-4 * z * deriv (fun ζ' => ψb ζ' θ z) ζ₁) ^ 2 / 8 := by
      filter_upwards [q2] with ζ₁ h2
      rw [h2]
    rw [q1.deriv_eq, q2.deriv_eq, q3.deriv_eq] at h1
    exact h1

end

/-- The partial derivative in the first variable of an analytic function of three variables is
analytic. -/
theorem bfgs_analyticAt_partial_fst {Φ : ℂ × ℂ × ℂ → ℂ} {p : ℂ × ℂ × ℂ} (h : AnalyticAt ℂ Φ p) :
    AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => deriv (fun ζ => Φ (ζ, q.2)) q.1) p := by
  have heq : (fun q : ℂ × ℂ × ℂ => fderiv ℂ Φ q ((1 : ℂ), (0 : ℂ × ℂ)))
      =ᶠ[𝓝 p] fun q : ℂ × ℂ × ℂ => deriv (fun ζ => Φ (ζ, q.2)) q.1 := by
    filter_upwards [h.eventually_analyticAt] with q hq
    have hd : HasFDerivAt Φ (fderiv ℂ Φ q) (q.1, q.2) := hq.differentiableAt.hasFDerivAt
    have hc : HasDerivAt (fun ζ : ℂ => ((ζ, q.2) : ℂ × ℂ × ℂ)) ((1 : ℂ), (0 : ℂ × ℂ)) q.1 :=
      (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
    exact (HasFDerivAt.comp_hasDerivAt (x := q.1) (f := fun ζ : ℂ => ((ζ, q.2) : ℂ × ℂ × ℂ))
      hd hc).deriv.symm
  have ha : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => fderiv ℂ Φ q ((1 : ℂ), (0 : ℂ × ℂ))) p :=
    (ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : ℂ × ℂ))).analyticAt _ |>.comp h.fderiv
  exact ha.congr heq

/-- **The function `φ^u = -4z ∂_ζ ψ̄₀^u` is analytic** in `(ζ, θ, z)` on the domain of the solution
of Theorem 4.12. -/
theorem BFGSInnerSol.phi_analytic {g : TrigPoly} {μ₀ σ θ₀ κ₄ : ℝ} {ℓ : ℕ} {ψ₀ ψb : ℂ → ℂ → ℂ → ℂ}
    {K : ℂ → ℂ} (H : BFGSInnerSol g μ₀ σ θ₀ κ₄ ℓ ψ₀ ψb K) (hκ₄ : 0 < κ₄) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ℂ => -4 * p.2.2 * deriv (fun ζ' => ψb ζ' p.2.1 p.2.2) p.1)
      (bfgsInnU θ₀ κ₄ ×ˢ strip σ ×ˢ ball (0 : ℂ) μ₀) := by
  intro p hp
  have hζ0 := ne_zero_of_mem_bfgsInnU hκ₄ hp.1
  have h1 : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ =>
      -4 * deriv (fun ζ' => ψ₀ ζ' q.2.1 q.2.2) q.1 + 4 / q.1 ^ 2) p :=
    (analyticAt_const.mul (bfgs_analyticAt_partial_fst (H.analytic p hp))).add
      (analyticAt_const.div (analyticAt_fst.pow 2) (pow_ne_zero 2 hζ0))
  refine h1.congr ?_
  filter_upwards [((isOpen_bfgsInnU θ₀ κ₄).prod ((isOpen_strip σ).prod isOpen_ball)).mem_nhds hp]
    with q hq
  rw [(H.deriv_form hκ₄ hq.1 hq.2.1 hq.2.2).2]
  ring

/-- **Section A.4, summary**: the quoted theorems give on `S^u × 𝕋_σ × {|z| < R₀}` the function
`φ^u = -4z ∂_ζ ψ̄₀^u`, where `ψ₀^u = -1/ζ + z ψ̄₀^u + K` is the solution of Theorem 4.12:
* `φ^u` is analytic in `(ζ, θ, z)`;
* `h² ∂_u T^u(ia + hζ, θ; z) → -4ζ^{-2} + φ^u(ζ, θ; z)` as `h → 0` (representation (11.2));
* `|φ^u(ζ, θ; z)| ≤ C|z||ζ|^{-3}`;
* `(∂_θ + ∂_ζ) φ^u = ∂_ζ(⅛ζ²(φ^u)²) + 4zg(θ)/ζ³` (equation (11.4)).
These are the properties of `φ^u` in Lemma 11.2; the value of the constant there, `C₀ = 4C_E/π³`, is
obtained from (E1). -/
theorem phi_of_BFGS {g : TrigPoly} (hg : g.MeanZero) {γ c₁ : ℝ} (hγ : γ < 1) (hc₁ : 0 < c₁)
    (H : BFGSInnerStatement g γ c₁) {R₀ σ β₀ β₂ : ℝ} (hR₀ : 0 < R₀) (hσ : 0 < σ) (hβ₀ : 0 < β₀)
    (hβ₀' : β₀ < π / 4) (hβ₂ : π / 4 < β₂) (hβ₂' : β₂ < π / 2) :
    ∃ (κ₄ κ₆ C : ℝ) (ψ₀ ψb : ℂ → ℂ → ℂ → ℂ) (K : ℂ → ℂ) (φ : ℂ → ℂ → ℂ → ℂ),
      0 < κ₄ ∧ 2 * κ₄ ≤ κ₆ ∧ 0 ≤ C ∧
      BFGSInnerSol g (R₀ + 1) σ (Real.tan β₂ / 2) κ₄ 2 ψ₀ ψb K ∧
      (∀ ζ θ z, φ ζ θ z = -4 * z * deriv (fun ζ' => ψb ζ' θ z) ζ) ∧
      AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ℂ => φ p.1 p.2.1 p.2.2)
        (sectorU κ₆ β₀ β₂ ×ˢ strip σ ×ˢ ball (0 : ℂ) R₀) ∧
      ∀ z ∈ ball (0 : ℂ) R₀, ∀ θ ∈ strip σ, ∀ ζ ∈ sectorU κ₆ β₀ β₂,
        Tendsto (fun h : ℝ => (h : ℂ) ^ 2
            * deriv (fun u => TSol g h u θ z) (I * (aSing : ℂ) + h * ζ)) (𝓝[>] 0)
          (𝓝 (-4 / ζ ^ 2 + φ ζ θ z)) ∧
        ‖φ ζ θ z‖ ≤ C * ‖z‖ * ‖ζ‖⁻¹ ^ 3 ∧
        deriv (fun θ' => φ ζ θ' z) θ + deriv (fun ζ' => φ ζ' θ z) ζ
          = deriv (fun ζ' => ζ' ^ 2 * φ ζ' θ z ^ 2 / 8) ζ + 4 * z * g.evalC θ / ζ ^ 3 := by
  obtain ⟨κ₄, κ₆, ψ₀, ψb, K, hκ₄, hκ₆, hinn, hlim⟩ :=
    E2_limit_of_BFGS hg hγ hc₁ H hR₀ hσ hβ₀ hβ₀' hβ₂ hβ₂'
  obtain ⟨C, hC, hphi⟩ := hinn.phi hκ₄
  have hsub := (sectorU_subset_bfgsInnU hβ₀ (by linarith) hβ₂' hκ₄ hκ₆).1
  have hball : ball (0 : ℂ) R₀ ⊆ ball (0 : ℂ) (R₀ + 1) := ball_subset_ball (by linarith)
  refine ⟨κ₄, κ₆, C, ψ₀, ψb, K, fun ζ θ z => -4 * z * deriv (fun ζ' => ψb ζ' θ z) ζ, hκ₄, hκ₆, hC,
    hinn, fun _ _ _ => rfl,
    (hinn.phi_analytic hκ₄).mono (prod_mono hsub (prod_mono subset_rfl hball)),
    fun z hz θ hθ ζ hζ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hphi ζ (hsub hζ) θ hθ z (hball hz)
  refine ⟨?_, h2, h3⟩
  rw [← h1]
  exact hlim z hz θ hθ ζ hζ

end Separatrix.Dynamics
