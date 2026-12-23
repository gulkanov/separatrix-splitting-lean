module

public import Separatrix.Dynamics.Lemma81Item3
public import Separatrix.Dynamics.Lemma81

/-!
# The symmetry of the solution of (E1) for a profile of period `2π/N`

For the first claim of Lemma 8.1, item 4: if the profile `g` has period
`2π/N` (`g_k = 0` unless `N ∣ k`), then all the constructions commute with the shift
`θ ↦ θ + 2π/N`. The paper says "by uniqueness"; here:

* the solution `T` of (3.5) is built by iterations (`fixW`, the limit of `itT`), and every
  iteration has only the modes `k` with `N ∣ k`; hence `T₁,k = 0` unless `N ∣ k` and
  `T(u, θ + 2π/N) = T(u, θ)` (`T1Sol_eq_zero`, `TSol_add_two_pi_div`), and the same holds for
  `E^u`, `E = ½(E^u + E^s)` and the modes `E_k` (`EBmode_eq_zero`);
* the fixed point `H_B` of Lemma 7.2 is unique among the families of finite norm
  (`background_fixed_unique`, the contraction estimate of `straightening_background`), and the
  family `H_B` with the modes `k`, `N ∤ k`, removed is again a fixed point
  (`projN_fixed`); hence `H_{B,k} = 0` unless `N ∣ k` on the segment (`HB_eq_zero_of_period`).

* `TrigPoly.PeriodN`: `g` has period `2π/N`.
* `normRj_congr`, `eq_zero_of_normRj_le_zero`: the norm `‖·‖_{ρ,j}` depends only on the
  segment, and a family of norm `≤ 0` vanishes there.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real Interval

/-- `G[0] = 0`. -/
theorem Gray_zero (d lam u : ℂ) : Gray d lam (fun _ => 0) u = 0 := by
  simp [Gray, rayInt]

/-- `B[0] = 0`. -/
theorem BopW_zero (h : ℝ) (k : ℤ) (u : ℂ) : BopW h k (fun _ => 0) u = 0 := by
  simp [BopW, Gray_zero]

/-- The modes of `w₀` vanish with the coefficients of the profile. -/
theorem w0Mode_eq_zero {g : TrigPoly} {k : ℤ} (hk : g.coeff k = 0) (h : ℝ) (z u : ℂ) :
    w0Mode g h z k u = 0 := by
  have e : (fun v => -(z * ((g.coeff k : ℝ) : ℂ) * (psi0 v ^ 2 * Complex.tanh v)))
      = fun _ => (0 : ℂ) := by
    funext v
    simp [hk]
  unfold w0Mode
  rw [e]
  exact Gray_zero _ _ _

/-- If `N ∣ l` and `N ∤ k`, then `N ∤ k - l`. -/
theorem not_dvd_sub_of_dvd {N : ℕ} {k l : ℤ} (hk : ¬ (N : ℤ) ∣ k) (hl : (N : ℤ) ∣ l) :
    ¬ (N : ℤ) ∣ (k - l) := fun h' => hk (by simpa using dvd_add hl h')

/-- **The iterations keep the modes `k`, `N ∣ k`**: if `w₀,k = 0` unless `N ∣ k`, then every
iteration `itT n` of Lemma A.5 has the same property. -/
theorem itT_eq_zero {N : ℕ} {h : ℝ} {q : ℂ → ℂ} {w₀ : ℤ → ℂ → ℂ}
    (hw : ∀ k, ¬ (N : ℤ) ∣ k → ∀ u, w₀ k u = 0) (n : ℕ) :
    ∀ k, ¬ (N : ℤ) ∣ k → ∀ u, itT (BopW h) q w₀ n k u = 0 := by
  induction n with
  | zero => intro k _ u; rfl
  | succ n ih =>
    intro k hk u
    simp only [itT, TT]
    have hb : bil q (itT (BopW h) q w₀ n) (itT (BopW h) q w₀ n) k = fun _ => 0 := by
      funext v
      unfold bil
      have : ∀ l, itT (BopW h) q w₀ n l v * itT (BopW h) q w₀ n (k - l) v = 0 := by
        intro l
        by_cases hl : (N : ℤ) ∣ l
        · rw [ih (k - l) (not_dvd_sub_of_dvd hk hl) v, mul_zero]
        · rw [ih l hl v, zero_mul]
      simp [this]
    rw [hb, BopW_zero, hw k hk u, sub_zero]

/-- The limit of the iterations keeps the modes `k`, `N ∣ k`. -/
theorem fixW_eq_zero {N : ℕ} {h : ℝ} {w₀ : ℤ → ℂ → ℂ}
    (hw : ∀ k, ¬ (N : ℤ) ∣ k → ∀ u, w₀ k u = 0) {k : ℤ} (hk : ¬ (N : ℤ) ∣ k) (u : ℂ) :
    fixW h w₀ k u = 0 := by
  unfold fixW
  have : (fun n => itT (BopW h) (fun v => (2 * psi0 v ^ 2)⁻¹) w₀ n k u) = fun _ => 0 :=
    funext fun n => itT_eq_zero hw n k hk u
  rw [this]
  exact tendsto_const_nhds.limUnder_eq

/-- **`T₁,k = 0` unless `N ∣ k`** for a profile of period `2π/N`. -/
theorem T1Sol_eq_zero {g : TrigPoly} {N : ℕ} (hg : g.PeriodN N) (h : ℝ) (z : ℂ) {k : ℤ}
    (hk : ¬ (N : ℤ) ∣ k) (u : ℂ) : T1Sol g h z k u = 0 := by
  have hW : ∀ l, ¬ (N : ℤ) ∣ l → ∀ v, WSol g h z l v = 0 := fun l hl v =>
    fixW_eq_zero (fun m hm u => w0Mode_eq_zero (hg m hm) h z u) hl v
  have hN : NSol g h z k = fun _ => 0 := by
    funext v
    unfold NSol
    have : ∀ l, WSol g h z l v * WSol g h z (k - l) v = 0 := by
      intro l
      by_cases hl : (N : ℤ) ∣ l
      · rw [hW (k - l) (not_dvd_sub_of_dvd hk hl) v, mul_zero]
      · rw [hW l hl v, zero_mul]
    simp [this]
  have hA : Amode z (g.coeff k) = fun _ => 0 := by
    funext v
    simp [Amode, hg k hk]
  unfold T1Sol
  rw [hA, hN, Gray_zero, sub_zero]

/-- **`T(u, θ + 2π/N) = T(u, θ)`** for a profile of period `2π/N`. -/
theorem TSol_add_two_pi_div {g : TrigPoly} {N : ℕ} (hN : 0 < N) (hg : g.PeriodN N) (h : ℝ)
    (u θ z : ℂ) : TSol g h u (θ + 2 * π / N) z = TSol g h u θ z := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold TSol
  congr 2
  funext k
  by_cases hk : (N : ℤ) ∣ k
  · obtain ⟨j, rfl⟩ := hk
    congr 1
    have e : (((N : ℤ) * j : ℤ) : ℂ) * (θ + 2 * π / N) * I
        = (((N : ℤ) * j : ℤ) : ℂ) * θ * I + j * (2 * π * I) := by
      push_cast
      field_simp
    rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · rw [T1Sol_eq_zero hg h z hk, zero_mul, zero_mul]

/-- `T(u, θ - 2π/N) = T(u, θ)`. -/
theorem TSol_sub_two_pi_div {g : TrigPoly} {N : ℕ} (hN : 0 < N) (hg : g.PeriodN N) (h : ℝ)
    (u θ z : ℂ) : TSol g h u (θ - 2 * π / N) z = TSol g h u θ z := by
  have := TSol_add_two_pi_div hN hg h u (θ - 2 * π / N) z
  rw [sub_add_cancel] at this
  exact this.symm

/-- `E^u(u, θ + 2π/N) = E^u(u, θ)`. -/
theorem Eu_TSol_add_two_pi_div {g : TrigPoly} {N : ℕ} (hN : 0 < N) (hg : g.PeriodN N)
    (h : ℝ) (u θ z : ℂ) : Eu (TSol g h) u (θ + 2 * π / N) z = Eu (TSol g h) u θ z := by
  unfold Eu
  rw [show (fun u' => TSol g h u' (θ + 2 * π / N) z) = (fun u' => TSol g h u' θ z) from
    funext fun u' => TSol_add_two_pi_div hN hg h u' θ z]

/-- `E(u, θ + 2π/N) = E(u, θ)` for `E = ½(E^u + E^s)`. -/
theorem Ebar_TSol_add_two_pi_div {g : TrigPoly} {N : ℕ} (hN : 0 < N) (hg : g.PeriodN N)
    (h : ℝ) (z u θ : ℂ) : Ebar (TSol g h) z u (θ + 2 * π / N) = Ebar (TSol g h) z u θ := by
  unfold Ebar
  rw [Eu_TSol_add_two_pi_div hN hg]
  congr 2
  have := Eu_TSol_add_two_pi_div hN hg h (-u) (-(θ + 2 * π / N)) z
  rw [show -(θ + 2 * π / N) + 2 * π / N = -θ by ring] at this
  exact this.symm

/-- **The modes `E_k` of `E = ½(E^u + E^s)` vanish unless `N ∣ k`.** -/
theorem EBmode_eq_zero {g : TrigPoly} {N : ℕ} (hN : 0 < N) (hg : g.PeriodN N) (h : ℝ) (z : ℂ)
    (yS : ℝ) {k : ℤ} (hk : ¬ (N : ℤ) ∣ k) (y : ℝ) : EBmode (TSol g h) z yS k y = 0 := by
  unfold EBmode
  exact lemma_8_1_item4_first hN (fun x => Ebar_periodic g h z _ x)
    (fun x => Ebar_TSol_add_two_pi_div hN hg h z _ x) hk

/-! ## The background fixed point -/

/-- `‖·‖_{ρ,j}` depends only on the values on the segment. -/
theorem normRj_congr {ρ a h yS : ℝ} {j : ℕ} {f g : ℤ → ℝ → ℂ}
    (hfg : ∀ k, ∀ y ∈ Icc (-yS) yS, f k y = g k y) : normRj ρ a h j yS f = normRj ρ a h j yS g := by
  unfold normRj supYw
  congr 1
  funext k
  congr 2
  funext y
  rw [hfg k y y.property]

/-- A family of finite norm `‖f‖_{ρ,j} ≤ 0` vanishes on the segment. -/
theorem eq_zero_of_normRj_le_zero {ρ a h κ₀ : ℝ} (hh : 0 < h) (hκ : 0 < κ₀)
    (hyS : κ₀ * h ≤ a) {j : ℕ} {f : ℤ → ℝ → ℂ} (hf : FinNormj ρ a h j (a - κ₀ * h) f)
    (h0 : normRj ρ a h j (a - κ₀ * h) f ≤ 0) :
    ∀ k, ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), f k y = 0 := by
  intro k y hy
  have hyS0 : 0 ≤ a - κ₀ * h := by linarith
  have hw : ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), 0 ≤ (dlt a y / h) ^ j :=
    fun y hy => (wpow_pos hh hκ hy).le
  have hsn : ∀ m, 0 ≤ supYw a h j (a - κ₀ * h) (f m) := fun m =>
    (mul_nonneg (hw 0 ⟨by linarith, hyS0⟩) (norm_nonneg _)).trans
      (le_supYw (hf.cont m) ⟨by linarith, hyS0⟩)
  have hnn : ∀ m : ℤ, 0 ≤ Real.exp (ρ * |(m : ℝ)|) * supYw a h j (a - κ₀ * h) (f m) :=
    fun m => mul_nonneg (Real.exp_pos _).le (hsn m)
  have hzero : ∑' m : ℤ, Real.exp (ρ * |(m : ℝ)|) * supYw a h j (a - κ₀ * h) (f m) = 0 :=
    le_antisymm h0 (tsum_nonneg hnn)
  have hs : HasSum (fun m : ℤ => Real.exp (ρ * |(m : ℝ)|) * supYw a h j (a - κ₀ * h) (f m)) 0 := by
    have := hf.summable.hasSum
    rwa [hzero] at this
  have hterm : Real.exp (ρ * |(k : ℝ)|) * supYw a h j (a - κ₀ * h) (f k) = 0 :=
    congrFun ((hasSum_zero_iff_of_nonneg hnn).mp hs) k
  have hsup : supYw a h j (a - κ₀ * h) (f k) = 0 := by
    rcases mul_eq_zero.mp hterm with h' | h'
    · exact absurd h' (Real.exp_pos _).ne'
    · exact h'
  have h1 := le_supYw (a := a) (h := h) (j := j) (hf.cont k) hy
  rw [hsup] at h1
  have hpos := wpow_pos (j := j) hh hκ hy
  have : ‖f k y‖ ≤ 0 := by
    by_contra hc
    have hc' : 0 < ‖f k y‖ := lt_of_not_ge hc
    have := mul_pos hpos hc'
    linarith
  exact norm_le_zero_iff.mp this

/-- **Uniqueness of the background fixed point** of Lemma 7.2: two families of finite norm
`‖·‖_{ρ,1}` solving `H = ∂_u 𝒢[-E_B (1 + H)]` on the segment coincide there (the map is a
contraction with constant `10 A_E/κ₀ ≤ 1/2`). -/
theorem background_fixed_unique {ρ a h κ₀ AE : ℝ} (hρ : 0 ≤ ρ) (hh : 0 < h) (hκ : 2 ≤ κ₀)
    (hyS : κ₀ * h ≤ a) {EB H H' : ℤ → ℝ → ℂ} (hEB : FinNormj ρ a h 1 (a - κ₀ * h) EB)
    (hA : normRj ρ a h 1 (a - κ₀ * h) EB ≤ AE) (hAκ : 20 * AE ≤ κ₀)
    (hH : FinNormj ρ a h 1 (a - κ₀ * h) H) (hH' : FinNormj ρ a h 1 (a - κ₀ * h) H')
    (hfix : ∀ k, ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h),
      dUgOp1 h (a - κ₀ * h) (-EB - convF1 (a - κ₀ * h) EB H) k y = H k y)
    (hfix' : ∀ k, ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h),
      dUgOp1 h (a - κ₀ * h) (-EB - convF1 (a - κ₀ * h) EB H') k y = H' k y) :
    ∀ k, ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), H k y = H' k y := by
  have hκ0 : 0 < κ₀ := by linarith
  have hyS0 : (0 : ℝ) ≤ a - κ₀ * h := by linarith
  have hw : ∀ {j : ℕ}, ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), 0 ≤ (dlt a y / h) ^ j :=
    fun y hy => (wpow_pos hh hκ0 hy).le
  have hA0 : 0 ≤ AE := (normRj_nonneg hyS0 hw hEB).trans hA
  set yS := a - κ₀ * h with hySdef
  have hEB0 := (normRj_le_weighted hh hκ0 hyS hEB).1
  have hR : ∀ G, FinNormj ρ a h 1 yS G → FinNormj ρ a h 1 yS (-EB - convF1 yS EB G) :=
    fun G hG => by
    have hG0 := (normRj_le_weighted hh hκ0 hyS hG).1
    have hp := (prod_weighted hρ hh hκ0 hyS hEB hG0).1
    exact FinNormj.sub hyS0 hw (FinNormj.neg hEB).1 hp
  have hH0 := (normRj_le_weighted hh hκ0 hyS hH).1
  have hH0' := (normRj_le_weighted hh hκ0 hyS hH').1
  have hsub := FinNormj.sub hyS0 hw hH hH'
  have hsub0 := normRj_le_weighted hh hκ0 hyS hsub
  have hdiff : (-EB - convF1 yS EB H) - (-EB - convF1 yS EB H') = -convF1 yS EB (H - H') := by
    rw [← convF1_sub_right hρ hyS0 hEB0 hH0 hH0']
    abel
  have hp := prod_weighted hρ hh hκ0 hyS hEB hsub0.1
  have hn := FinNormj.neg hp.1
  have hcontr : normRj ρ a h 1 yS (dUgOp1 h yS (-EB - convF1 yS EB H)
      - dUgOp1 h yS (-EB - convF1 yS EB H')) ≤ 10 * AE / κ₀ * normRj ρ a h 1 yS (H - H') := by
    rw [← dUgOp1_sub (hR H hH).cont (hR H' hH').cont, hdiff]
    calc normRj ρ a h 1 yS (dUgOp1 h yS (-convF1 yS EB (H - H')))
        ≤ 10 * normRj ρ a h 1 yS (-convF1 yS EB (H - H')) :=
          (lemma_7_1_ii hh hκ hyS (by norm_num) hn.1).2.2.2
      _ = 10 * normRj ρ a h (1 + 0) yS (convF1 yS EB (H - H')) := by rw [hn.2]
      _ ≤ 10 * (normRj ρ a h 1 yS EB * normRj ρ a h 0 yS (H - H')) := by
          gcongr
          exact hp.2
      _ ≤ 10 * (AE * ((κ₀ ^ 1)⁻¹ * normRj ρ a h 1 yS (H - H'))) := by
          have h0 := normRj_nonneg hyS0 hw hsub0.1
          have h1 := normRj_nonneg hyS0 hw hEB
          gcongr
          exact hsub0.2
      _ = 10 * AE / κ₀ * normRj ρ a h 1 yS (H - H') := by
          rw [pow_one]
          field_simp
  have hcong : normRj ρ a h 1 yS (H - H') = normRj ρ a h 1 yS (dUgOp1 h yS (-EB - convF1 yS EB H)
      - dUgOp1 h yS (-EB - convF1 yS EB H')) := by
    apply normRj_congr
    intro k y hy
    simp only [Pi.sub_apply]
    rw [hfix k y hy, hfix' k y hy]
  have hq : 10 * AE / κ₀ ≤ 1 / 2 := by
    rw [div_le_iff₀ hκ0]
    linarith
  have hnn := normRj_nonneg hyS0 hw hsub
  have hz : normRj ρ a h 1 yS (H - H') ≤ 0 := by nlinarith
  intro k y hy
  have := eq_zero_of_normRj_le_zero hh hκ0 hyS hsub hz k y hy
  simpa [sub_eq_zero] using this

/-- The family with the modes `k`, `N ∤ k`, removed. -/
def projN (N : ℕ) (f : ℤ → ℝ → ℂ) : ℤ → ℝ → ℂ := fun k => if (N : ℤ) ∣ k then f k else fun _ => 0

/-- `sup_y (δ/h)^j |u|` is nonnegative. -/
theorem supYw_nonneg' {a h yS : ℝ} {j : ℕ} (hyS : 0 ≤ yS)
    (hw : ∀ y ∈ Icc (-yS) yS, 0 ≤ (dlt a y / h) ^ j) {u : ℝ → ℂ} (hu : Continuous u) :
    0 ≤ supYw a h j yS u :=
  (mul_nonneg (hw 0 ⟨by linarith, hyS⟩) (norm_nonneg _)).trans
    (le_supYw hu ⟨by linarith, hyS⟩)

/-- Removing modes keeps the norm `‖·‖_{ρ,j}` finite. -/
theorem finNormj_projN {ρ a h yS : ℝ} {j N : ℕ} (hyS : 0 ≤ yS)
    (hw : ∀ y ∈ Icc (-yS) yS, 0 ≤ (dlt a y / h) ^ j) {f : ℤ → ℝ → ℂ}
    (hf : FinNormj ρ a h j yS f) : FinNormj ρ a h j yS (projN N f) := by
  have hc : ∀ k, Continuous (projN N f k) := fun k => by
    unfold projN
    split_ifs
    · exact hf.cont k
    · exact continuous_const
  refine ⟨hc, ?_⟩
  refine hf.summable.of_nonneg_of_le
    (fun k => mul_nonneg (Real.exp_pos _).le (supYw_nonneg' hyS hw (hc k))) fun k => ?_
  gcongr
  unfold projN
  split_ifs
  · exact le_rfl
  · have h0 : supYw a h j yS (fun _ => (0 : ℂ)) = 0 := by simp [supYw]
    rw [h0]
    exact supYw_nonneg' hyS hw (hf.cont k)

/-- **The family with the modes `N ∤ k` removed is again a fixed point**, if `E_{B,k} = 0`
unless `N ∣ k`. -/
theorem projN_fixed {N : ℕ} {h yS : ℝ} {EB HB : ℤ → ℝ → ℂ}
    (hEB : ∀ k, ¬ (N : ℤ) ∣ k → ∀ y, EB k y = 0)
    (hfix : ∀ k, ∀ y ∈ Icc (-yS) yS, dUgOp1 h yS (-EB - convF1 yS EB HB) k y = HB k y) :
    ∀ k, ∀ y ∈ Icc (-yS) yS,
      dUgOp1 h yS (-EB - convF1 yS EB (projN N HB)) k y = projN N HB k y := by
  have hconv : ∀ k, (-EB - convF1 yS EB (projN N HB)) k
      = if (N : ℤ) ∣ k then (-EB - convF1 yS EB HB) k else fun _ => 0 := by
    intro k
    funext v
    by_cases hk : (N : ℤ) ∣ k
    · simp only [hk, ↓reduceIte, Pi.sub_apply, Pi.neg_apply]
      congr 1
      unfold convF1
      refine tsum_congr fun l => ?_
      by_cases hl : (N : ℤ) ∣ l
      · simp [projN, dvd_sub hk hl]
      · simp [hEB l hl]
    · simp only [hk, ↓reduceIte, Pi.sub_apply, Pi.neg_apply]
      have hterm : ∀ l, EB l (clampY yS v) * projN N HB (k - l) (clampY yS v) = 0 := by
        intro l
        by_cases hl : (N : ℤ) ∣ l
        · simp [projN, not_dvd_sub_of_dvd hk hl]
        · simp [hEB l hl]
      simp [convF1, hterm, hEB k hk]
  intro k y hy
  by_cases hk : (N : ℤ) ∣ k
  · have e : dUgOp1 h yS (-EB - convF1 yS EB (projN N HB)) k y
        = dUgOp1 h yS (-EB - convF1 yS EB HB) k y := by
      unfold dUgOp1
      rw [hconv k]
      simp only [hk, ↓reduceIte]
    rw [e, hfix k y hy]
    simp [projN, hk]
  · unfold dUgOp1
    rw [hconv k]
    simp [hk, projN, gMode_zero_fun]

/-- **`H_{B,k} = 0` unless `N ∣ k`** on the segment, if `E_{B,k} = 0` unless `N ∣ k`
(uniqueness of the fixed point and `projN_fixed`). -/
theorem HB_eq_zero_of_period {ρ a h κ₀ AE : ℝ} (hρ : 0 ≤ ρ) (hh : 0 < h) (hκ : 2 ≤ κ₀)
    (hyS : κ₀ * h ≤ a) {EB HB : ℤ → ℝ → ℂ} (hEB : FinNormj ρ a h 1 (a - κ₀ * h) EB)
    (hA : normRj ρ a h 1 (a - κ₀ * h) EB ≤ AE) (hAκ : 20 * AE ≤ κ₀)
    (hHB : FinNormj ρ a h 1 (a - κ₀ * h) HB)
    (hfix : ∀ k, ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h),
      dUgOp1 h (a - κ₀ * h) (-EB - convF1 (a - κ₀ * h) EB HB) k y = HB k y)
    {N : ℕ} (hEBN : ∀ k, ¬ (N : ℤ) ∣ k → ∀ y, EB k y = 0) :
    ∀ k, ¬ (N : ℤ) ∣ k → ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), HB k y = 0 := by
  have hκ0 : 0 < κ₀ := by linarith
  have hyS0 : (0 : ℝ) ≤ a - κ₀ * h := by linarith
  have hw : ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), 0 ≤ (dlt a y / h) ^ 1 :=
    fun y hy => (wpow_pos hh hκ0 hy).le
  have hP := finNormj_projN (N := N) hyS0 hw hHB
  have hfixP := projN_fixed hEBN hfix
  intro k hk y hy
  have := background_fixed_unique hρ hh hκ hyS hEB hA hAκ hHB hP hfix hfixP k y hy
  simpa [projN, hk] using this

/-- **`W_k = 0` unless `N ∣ k₂`**: the modes of `g_y = ω (W - W₀)` for `E₁ = 0` and `H₁ = 0` on
the segment vanish unless `N ∣ k₂`, if those of `E_B` and `H_B` do. -/
theorem WnzFam_eq_zero_of_period {h yS ν : ℝ} (hyS : 0 ≤ yS) {EB HB : ℤ → ℝ → ℂ}
    {H1 : ℤ × ℤ → ℝ → ℂ} {N : ℕ} (hEB : ∀ k, ¬ (N : ℤ) ∣ k → ∀ y, EB k y = 0)
    (hHB : ∀ k, ¬ (N : ℤ) ∣ k → ∀ y ∈ Icc (-yS) yS, HB k y = 0)
    (hH1 : ∀ k, ∀ y ∈ Icc (-yS) yS, H1 k y = 0) {k : ℤ × ℤ} (hk : ¬ (N : ℤ) ∣ k.2) (y : ℝ) :
    WnzFam h yS ν EB HB 0 H1 k y = 0 := by
  have hrB : (-EB - convF1 yS EB HB) k.2 = fun _ => 0 := by
    funext v
    have hterm : ∀ l, EB l (clampY yS v) * HB (k.2 - l) (clampY yS v) = 0 := by
      intro l
      by_cases hl : (N : ℤ) ∣ l
      · rw [hHB _ (not_dvd_sub_of_dvd hk hl) _ (clampY_mem hyS v), mul_zero]
      · rw [hEB l hl, zero_mul]
    simp [convF1, hterm, hEB k.2 hk]
  have hrF : rhsFull yS (embF EB) 0 (embF HB) H1 k = fun _ => 0 := by
    funext v
    have hz : ∀ m, H1 m (clampY yS v) = 0 := fun m => hH1 m _ (clampY_mem hyS v)
    simp [rhsFull, convF, hz]
  unfold WnzFam
  simp only [Pi.add_apply]
  have h1 : embF (gOpNZ h yS (-EB - convF1 yS EB HB)) k y = 0 := by
    unfold embF gOpNZ
    split_ifs
    · rfl
    · rw [hrB, gMode_zero_fun]
    · rfl
  have h2 : (if k = 0 then (0 : ℝ → ℂ)
      else gOp (ν, 1 / h) yS (rhsFull yS (embF EB) 0 (embF HB) H1) k) y = 0 := by
    split_ifs
    · rfl
    · unfold gOp
      rw [hrF, gMode_zero_fun]
  rw [h1, h2, add_zero]

/-- `f(y, α + (0, 2π/N)) = f(y, α)` if the modes `f_k`, `N ∤ k₂`, vanish. -/
theorem evalF_add_two_pi_div {N : ℕ} (hN : 0 < N) {f : ℤ × ℤ → ℝ → ℂ} {y : ℝ}
    (hf : ∀ k : ℤ × ℤ, ¬ (N : ℤ) ∣ k.2 → f k y = 0) (α : ℂ × ℂ) :
    evalF f y (α + ((0 : ℂ), 2 * (π : ℂ) / N)) = evalF f y α := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold evalF
  refine tsum_congr fun k => ?_
  by_cases hk : (N : ℤ) ∣ k.2
  · obtain ⟨j, hj⟩ := hk
    have e : I * (k.1 * (α + ((0 : ℂ), 2 * (π : ℂ) / N)).1
          + k.2 * (α + ((0 : ℂ), 2 * (π : ℂ) / N)).2)
        = I * (k.1 * α.1 + k.2 * α.2) + (j : ℂ) * (2 * π * I) := by
      simp only [Prod.fst_add, Prod.snd_add, add_zero]
      rw [hj]
      push_cast
      field_simp
      ring
    rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · rw [hf k hk, zero_mul, zero_mul]

/-- **`𝔞_y` commutes with a real shift that preserves `g_y`.** -/
theorem angle_inverse_shift {ρ ς h ν : ℝ} {X : ℤ × ℤ → ℝ → ℂ} {y : ℝ}
    {𝔞 : ℂ × ℂ → ℂ × ℂ} {s : ℂ} (hs : s.im = 0)
    (hg : ∀ α, gAngle h ν X y (α + ((0 : ℂ), s)) = gAngle h ν X y α)
    (h𝔞 : ∀ β ∈ polyStrip (ρ - 3 * ς),
      𝔞 β ∈ polyStrip (ρ - ς) ∧ 𝔞 β - gAngle h ν X y (𝔞 β) = β)
    (h𝔞l : ∀ α ∈ polyStrip (ρ - ς), α - gAngle h ν X y α ∈ polyStrip (ρ - 3 * ς) →
      𝔞 (α - gAngle h ν X y α) = α)
    {β : ℂ × ℂ} (hβ : β ∈ polyStrip (ρ - 3 * ς)) :
    𝔞 (β + ((0 : ℂ), s)) = 𝔞 β + ((0 : ℂ), s) := by
  obtain ⟨hα, hinv⟩ := h𝔞 β hβ
  have hmem : ∀ {r : ℝ} {γ : ℂ × ℂ}, γ ∈ polyStrip r → γ + ((0 : ℂ), s) ∈ polyStrip r := by
    intro r γ hγ
    refine ⟨?_, ?_⟩
    · simpa using hγ.1
    · simpa [hs] using hγ.2
  have e : (𝔞 β + ((0 : ℂ), s)) - gAngle h ν X y (𝔞 β + ((0 : ℂ), s)) = β + ((0 : ℂ), s) := by
    rw [hg]
    calc 𝔞 β + ((0 : ℂ), s) - gAngle h ν X y (𝔞 β)
        = (𝔞 β - gAngle h ν X y (𝔞 β)) + ((0 : ℂ), s) := by abel
      _ = β + ((0 : ℂ), s) := by rw [hinv]
  have := h𝔞l _ (hmem hα) (by rw [e]; exact hmem hβ)
  rw [e] at this
  exact this

/-- `𝒟(iy, ·)` has period `2π/N` in the angle for a profile of period `2π/N`. -/
theorem DTSol_add_two_pi_div {g : TrigPoly} {N : ℕ} (hN : 0 < N) (hg : g.PeriodN N) (h : ℝ)
    (z : ℂ) (y : ℝ) (α : ℂ × ℂ) :
    DTSol g h z y (α + ((0 : ℂ), 2 * (π : ℂ) / N)) = DTSol g h z y α := by
  unfold DTSol
  simp only [Prod.snd_add]
  rw [TSol_add_two_pi_div hN hg, neg_add, ← sub_eq_add_neg, TSol_sub_two_pi_div hN hg]

/-- The derivative of a function invariant under a real shift on the open strip is invariant. -/
theorem deriv_add_strip {F : ℂ → ℂ} {σ : ℝ} {c : ℂ}
    (hper : ∀ w : ℂ, |w.im| < σ → F (w + c) = F w) {w : ℂ} (hw : |w.im| < σ) :
    deriv F (w + c) = deriv F w := by
  have h2 : (fun v => F (v + c)) =ᶠ[𝓝 w] F := by
    filter_upwards [(isOpen_imStrip σ).mem_nhds hw] with v hv
    exact hper v hv
  rw [← deriv_comp_add_const F c w, h2.deriv_eq]

end Separatrix.Dynamics
