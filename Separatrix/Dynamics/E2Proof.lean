module

public import Separatrix.Dynamics.E2Ops
public import Separatrix.Dynamics.EuUnique

/-!
# Statement (E2): the inner limit of the solution of (E1)

Proposition 3.2 of the paper. The solution `TSol` of (E1) is built from the limits of the
iterations `w^{(n+1)} = w₀ - B[N(w^{(n)})]` of Lemma A.5. In the inner variable `u = ia + hζ`:

* the iterations multiplied by `h²` have pointwise limits as `h → 0+` on the half-plane
  `Re ζ + Im ζ < -κ` (`itS_inner_lim`, by induction on `n`: `tendsto_bil`, `InnFam.tendsto_BopW`),
  because their majorants are `h` times sequences independent of `h` (`sqM_scale`);
* the iterations converge at the rate `4^{-n}` uniformly in `h` with the factor `h³ m(u)`
  (`itS_props`), so the solution itself has limits mode by mode (`WSol_inner_lim`);
* the modes are dominated by `h³ m(u)` times a summable sequence independent of `h` (`dqM_scale`),
  so the sum over the modes has a limit.

* `E2_TSol`: (E2) for the solution `TSol`; `E2_holds`: **statement (E2)**. The hypothesis
  `E2Statement` of the theorems of Sections 8–11 and 1 is thus proved.

The paper takes Proposition 3.2 from the literature (Baldomá, Fontich, Guardia, Seara); the proof
here uses the explicit solution of Appendix A instead.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-! ## The scaling of the majorants -/

theorem convS_smul (a b : ℤ → ℝ) (h : ℝ) (k : ℤ) :
    convS (fun k => h * a k) (fun k => h * b k) k = h ^ 2 * convS a b k := by
  unfold convS
  rw [← tsum_mul_left]
  exact tsum_congr fun l => by ring

/-- `s^{(n)}` for `c/h`, `h s₀` is `h` times `s^{(n)}` for `c`, `s₀`. -/
theorem sqM_scale (CB c : ℝ) (s : ℤ → ℝ) {h : ℝ} (hh : h ≠ 0) (n : ℕ) :
    sqM CB (c / h) (fun k => h * s k) n = fun k => h * sqM CB c s n k := by
  induction n with
  | zero =>
    funext k
    change (0 : ℝ) = h * 0
    ring
  | succ n ih =>
    funext k
    change h * s k + CB * (c / h * convS (sqM CB (c / h) (fun k => h * s k) n)
      (sqM CB (c / h) (fun k => h * s k) n) k)
        = h * (s k + CB * (c * convS (sqM CB c s n) (sqM CB c s n) k))
    rw [ih, convS_smul]
    field_simp

/-- The same for the majorants of the differences. -/
theorem dqM_scale (CB c : ℝ) (s : ℤ → ℝ) {h : ℝ} (hh : h ≠ 0) (n : ℕ) :
    dqM CB (c / h) (fun k => h * s k) n = fun k => h * dqM CB c s n k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext k
    change CB * (c / h * convS (dqM CB (c / h) (fun k => h * s k) n)
        (sqM CB (c / h) (fun k => h * s k) (n + 1)) k
      + c / h * convS (sqM CB (c / h) (fun k => h * s k) n)
        (dqM CB (c / h) (fun k => h * s k) n) k)
      = h * (CB * (c * convS (dqM CB c s n) (sqM CB c s (n + 1)) k
        + c * convS (sqM CB c s n) (dqM CB c s n) k))
    rw [ih, sqM_scale CB c s hh, sqM_scale CB c s hh, convS_smul, convS_smul]
    field_simp

theorem eM_scale (CB c : ℝ) (s : ℤ → ℝ) {h : ℝ} (hh : h ≠ 0) (n : ℕ) (k : ℤ) :
    eM CB (c / h) (fun k => h * s k) n k = h * eM CB c s n k := by
  unfold eM
  rw [← tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [dqM_scale CB c s hh]

/-! ## The iterations for the actual operators -/

/-- The iterations of Lemma A.5 for the modes of `w₀(z)`. -/
def itS (g : TrigPoly) (z : ℂ) (h : ℝ) (n : ℕ) : ℤ → ℂ → ℂ :=
  itT (BopW h) (fun v => (2 * psi0 v ^ 2)⁻¹) (w0Mode g h z) n

/-- **The iterations with majorants proportional to `h`**: there are constants such that for
`κ ≥ κ₀`, `0 < h`, `κh ≤ 1` the iterations are dominated by `m h Ŝ^{(n)}` and `N(w^{(n)})` by
`m h Ŝ_b^{(n)}` with `Ŝ^{(n)}`, `Ŝ_b^{(n)}` independent of `h`, and
`|W_k - w^{(n)}_k| ≤ m h C 4^{-n}`. -/
theorem itS_props {g : TrigPoly} (hg : g.MeanZero) {σ R₀ : ℝ} (hσ : 0 ≤ σ) (hR₀ : 0 ≤ R₀) :
    ∃ κ₀ : ℝ, 1 ≤ κ₀ ∧ ∀ κ : ℝ, κ₀ ≤ κ → ∃ (Sh Sb : ℕ → ℤ → ℝ) (C : ℝ), 0 ≤ C ∧
      (∀ n, (∀ k, 0 ≤ Sh n k) ∧ Summable (Sh n) ∧ ∀ k, 0 ≤ Sb n k) ∧
      ∀ h : ℝ, 0 < h → κ * h ≤ 1 → ∀ z : ℂ, ‖z‖ ≤ R₀ →
        (∀ n k, ∀ v ∈ DD κ h, ‖itS g z h n k v‖ ≤ mWeight v * (h * Sh n k)) ∧
        (∀ n k, DifferentiableOn ℂ
            (bil (fun v => (2 * psi0 v ^ 2)⁻¹) (itS g z h n) (itS g z h n) k) (DD κ h) ∧
          ∀ v ∈ DD κ h, ‖bil (fun v => (2 * psi0 v ^ 2)⁻¹) (itS g z h n) (itS g z h n) k v‖
            ≤ mWeight v * (h * Sb n k)) ∧
        ∀ n k, ∀ v ∈ DD κ h, ‖WSol g h z k v - itS g z h n k v‖
          ≤ mWeight v * (h * (C * (1 / 4) ^ n)) := by
  obtain ⟨CP, hCP, hB⟩ := B_mode_weight one_pos one_lt_two
  obtain ⟨C₃, hC₃, hm3⟩ := weight_m3 one_pos one_lt_two
  obtain ⟨M₁, hM₁, hmbd⟩ := mWeight_bounded_D one_pos one_lt_two
  obtain ⟨CP₂, hCP₂, hw0⟩ := w0_dom one_pos one_lt_two g hg
  -- the majorant of `w₀` divided by `h`
  obtain ⟨sh, hsh⟩ : ∃ sh : ℤ → ℝ, sh = fun k => CP₂ * (R₀ * |g.coeff k|) := ⟨_, rfl⟩
  have hsh0 : ∀ k, 0 ≤ sh k := fun k => by rw [hsh]; positivity
  have hshs : Summable fun k => wtS σ k * sh k := by
    apply summable_of_ne_finset_zero (s := Finset.Icc (-(g.deg : ℤ)) g.deg)
    intro k hk
    rw [hsh]
    simp only
    rw [coeff_support g k hk]
    simp
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = nrmS σ sh := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; exact nrmS_nonneg hsh0
  refine ⟨max 1 (8 * (1 + CP) * C₃ * N), le_max_left _ _, fun κ hκ => ?_⟩
  have hκ1 : 1 ≤ κ := (le_max_left _ _).trans hκ
  have hκ2 : 8 * (1 + CP) * C₃ * N ≤ κ := (le_max_right _ _).trans hκ
  have hκ0 : 0 < κ := by linarith
  -- everything for one value of `h`
  have main : ∀ h : ℝ, 0 < h → κ * h ≤ 1 → ∀ z : ℂ, ‖z‖ ≤ R₀ →
      (∀ n, Dom (DD κ h) mWeight σ (itS g z h n)
        (fun k => h * sqM (1 + CP) (C₃ / (2 * κ)) sh n k)) ∧
      (∀ n, Dom (DD κ h) mWeight σ
        (bil (fun v => (2 * psi0 v ^ 2)⁻¹) (itS g z h n) (itS g z h n))
        (fun k => h * (C₃ / (2 * κ) * convS (sqM (1 + CP) (C₃ / (2 * κ)) sh n)
          (sqM (1 + CP) (C₃ / (2 * κ)) sh n) k))) ∧
      ∀ n k, ∀ v ∈ DD κ h, ‖WSol g h z k v - itS g z h n k v‖
          ≤ mWeight v * (h * (N * (4 / 3) * (1 / 4) ^ n)) := by
    intro h hh hκh1 z hz
    have hκh : 0 < κ * h := mul_pos hκ0 hh
    have hm : ∀ u, 0 ≤ mWeight u := fun u => by unfold mWeight; positivity
    have hψ : ∀ v ∈ DD κ h, 2 * psi0 v ^ 2 ≠ 0 := by
      intro v hv
      have hc := cosh_ne_zero_of_D zero_le_one hκh.le hv
      rw [psi0]
      exact mul_ne_zero two_ne_zero (pow_ne_zero 2 (div_ne_zero two_ne_zero hc))
    have hq : DifferentiableOn ℂ (fun v => (2 * psi0 v ^ 2)⁻¹) (DD κ h) := by
      intro v hv
      have hc := cosh_ne_zero_of_D zero_le_one hκh.le hv
      have h1 : DifferentiableAt ℂ psi0 v := (hasDerivAt_psi0 hc).differentiableAt
      exact (((h1.pow 2).const_mul 2).inv (hψ v hv)).differentiableWithinAt
    have hqm : ∀ v ∈ DD κ h, ‖(2 * psi0 v ^ 2)⁻¹‖ * mWeight v ≤ C₃ / (2 * κ) / h := by
      intro v hv
      have hψ0 : 0 < ‖psi0 v‖ := by
        rw [norm_pos_iff]
        intro h0
        apply hψ v hv
        rw [h0]
        ring
      have h2 := hm3 κ h hκh hκh1 v hv
      have e : ‖(2 * psi0 v ^ 2)⁻¹‖ * mWeight v = (1 + ‖Complex.tanh v‖) / 2 := by
        rw [norm_inv, norm_mul, norm_pow, Complex.norm_ofNat]
        unfold mWeight
        field_simp
      rw [e, div_div, div_le_div_iff₀ (by norm_num) (by positivity)]
      rw [le_div_iff₀ hκh] at h2
      nlinarith
    have hc : 0 ≤ C₃ / (2 * κ) / h := by positivity
    have hB1 : ∀ (k : ℤ) (f : ℂ → ℂ) (S : ℝ), 0 ≤ S → DifferentiableOn ℂ f (DD κ h) →
        (∀ u ∈ DD κ h, ‖f u‖ ≤ mWeight u * S) →
        DifferentiableOn ℂ (BopW h k f) (DD κ h) ∧
          ∀ u ∈ DD κ h, ‖BopW h k f u‖ ≤ mWeight u * ((1 + CP) * S) := by
      intro k f S hS hf hfb
      have hfb' : ∀ s ∈ DD κ h, ‖f s‖ ≤ S * mWeight s := fun s hs => by
        rw [mul_comm]; exact hfb s hs
      obtain ⟨hd, hbd⟩ := hB κ h hh hκ1 k f S hS hf hfb'
      refine ⟨hd, fun u hu => ?_⟩
      have := hbd u hu
      unfold BopW
      calc _ ≤ (1 + CP) * mWeight u * S := this
        _ = mWeight u * ((1 + CP) * S) := by ring
    -- the domination of `w₀`
    have hs₀e : (fun k => h * sh k) = fun k => CP₂ * h * (R₀ * |g.coeff k|) := by
      funext k
      rw [hsh]
      ring
    have h₀ : Dom (DD κ h) mWeight σ (w0Mode g h z) (fun k => h * sh k) := by
      refine (hw0 κ h σ hh hκ1 z).mono hm (fun k => ?_) ?_
      · rw [hsh]
        simp only
        calc CP₂ * h * (‖z‖ * |g.coeff k|) ≤ CP₂ * h * (R₀ * |g.coeff k|) := by gcongr
          _ = _ := by ring
      · refine (hshs.mul_left h).congr fun k => ?_
        ring
    have hns : nrmS σ (fun k => h * sh k) = h * N := by rw [nrmS_smul, hN]
    have hit := itT_dom (Bop := BopW h) (q := fun v => (2 * psi0 v ^ 2)⁻¹) (CB := 1 + CP)
      (c := C₃ / (2 * κ) / h) (Mb := M₁ * max 1 ((Real.sqrt 2 / (κ * h)) ^ 3)) (ρ := 2 * (h * N))
      hσ isOpen_D hm (fun u hu => hmbd κ h hκh u hu) hc hq hqm (by linarith) hB1
      (fun k f g S S' hS hS' hf hg hfb hgb u hu =>
        BopW_sub one_pos one_lt_two hh hκ1 k hS hS' hf hg hfb hgb hu)
      (fun k f g hfg u hu => BopW_congr one_lt_two k hfg hu) h₀ (by positivity)
      (by rw [hns]; linarith) (by
        have e : (1 + CP) * (C₃ / (2 * κ) / h) * (2 * (h * N)) = (1 + CP) * C₃ * N / κ := by
          field_simp
        rw [e, div_le_iff₀ hκ0]
        linarith)
    have hd1 : ∀ n, Dom (DD κ h) mWeight σ (itS g z h n)
        (fun k => h * sqM (1 + CP) (C₃ / (2 * κ)) sh n k) := by
      intro n
      have h1 := (hit n).1
      rw [sqM_scale _ _ _ hh.ne'] at h1
      exact h1
    refine ⟨hd1, fun n => ?_, fun n k v hv => ?_⟩
    · have h1 := Dom.of_bil hσ isOpen_D hm (fun u hu => hmbd κ h hκh u hu) hc hq hqm (hd1 n) (hd1 n)
      have e : (fun k => C₃ / (2 * κ) / h * convS (fun k => h * sqM (1 + CP) (C₃ / (2 * κ)) sh n k)
          (fun k => h * sqM (1 + CP) (C₃ / (2 * κ)) sh n k) k)
          = fun k => h * (C₃ / (2 * κ) * convS (sqM (1 + CP) (C₃ / (2 * κ)) sh n)
          (sqM (1 + CP) (C₃ / (2 * κ)) sh n) k) := by
        funext k
        rw [convS_smul]
        field_simp
      rw [e] at h1
      exact h1
    · -- the geometric rate with the factor `m(v)`
      have hgeo : ∀ n, dist (itS g z h n k v) (itS g z h (n + 1) k v)
          ≤ (mWeight v * (h * N)) * (1 / 4) ^ n := by
        intro n
        rw [dist_comm, dist_eq_norm]
        have h1 := (hit n).2.2.1.bound k v hv
        have h2 := coeff_le_nrmS hσ (hit n).2.2.1.nonneg (hit n).2.2.1.summ k
        have h3 := (hit n).2.2.2
        rw [hns] at h3
        calc ‖itS g z h (n + 1) k v - itS g z h n k v‖ ≤ _ := h1
          _ ≤ mWeight v * (h * N * (1 / 4) ^ n) :=
              mul_le_mul_of_nonneg_left (h2.trans h3) (hm v)
          _ = _ := by ring
      have hlim : Tendsto (fun n => itS g z h n k v) atTop (𝓝 (WSol g h z k v)) :=
        tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
          (cauchySeq_of_le_geometric (1 / 4) (mWeight v * (h * N)) (by norm_num) hgeo))
      have h4 := dist_le_of_le_geometric_of_tendsto (1 / 4) (mWeight v * (h * N)) (by norm_num) hgeo
        hlim n
      rw [dist_comm, dist_eq_norm] at h4
      refine h4.trans (le_of_eq ?_)
      ring
  refine ⟨fun n => sqM (1 + CP) (C₃ / (2 * κ)) sh n, fun n k => C₃ / (2 * κ)
    * convS (sqM (1 + CP) (C₃ / (2 * κ)) sh n) (sqM (1 + CP) (C₃ / (2 * κ)) sh n) k,
    N * (4 / 3), by positivity, fun n => ?_, fun h hh hκh1 z hz => ?_⟩
  · -- the majorants are nonnegative and summable: take `h = 1/κ`, `z = 0`
    have hm1 := main (1 / κ) (by positivity) (by field_simp; exact le_rfl) 0
      (by rw [norm_zero]; exact hR₀)
    have h1 := hm1.1 n
    have h2 : 0 < 1 / κ := by positivity
    refine ⟨fun k => ?_, ?_, fun k => nonneg_of_mul_nonneg_right ((hm1.2.1 n).nonneg k) h2⟩
    · have := h1.nonneg k
      exact nonneg_of_mul_nonneg_right this h2
    · have h3 : Summable fun k => 1 / κ * sqM (1 + CP) (C₃ / (2 * κ)) sh n k :=
        Summable.of_nonneg_of_le h1.nonneg (fun k => le_mul_of_one_le_left (h1.nonneg k)
          (one_le_wtS hσ k)) h1.summ
      exact (summable_mul_left_iff h2.ne').mp h3
  · obtain ⟨h1, h2, h3⟩ := main h hh hκh1 z hz
    exact ⟨fun n k => (h1 n).bound k, fun n k => ⟨(h2 n).holo k, (h2 n).bound k⟩, h3⟩

/-! ## The limits of the iterations and of the modes -/

theorem eventually_kh {κ : ℝ} : ∀ᶠ h : ℝ in 𝓝[>] 0, κ * h ≤ 1 := by
  have h1 : Tendsto (fun h : ℝ => κ * h) (𝓝 0) (𝓝 (κ * 0)) := tendsto_id.const_mul κ
  rw [mul_zero] at h1
  exact (h1.mono_left nhdsWithin_le_nhds).eventually (eventually_le_nhds one_pos)

theorem BopW_const_mul (h : ℝ) (k : ℤ) (c : ℂ) (f : ℂ → ℂ) (u : ℂ) :
    BopW h k (fun v => c * f v) u = c * BopW h k f u := by
  unfold BopW
  rw [Gray_const_mul]
  ring

/-- `h² w₀,k(ia + hζ)` has a limit. -/
theorem w0_inner_lim {g : TrigPoly} (hg : g.MeanZero) (z : ℂ) {κ : ℝ} (hκ : 1 ≤ κ) (k : ℤ) {ζ : ℂ}
    (hζ : ζ ∈ InnW κ) :
    ∃ L : ℂ, Tendsto (fun h : ℝ => (h : ℂ) ^ 2 * w0Mode g h z k (inP h ζ)) (𝓝[>] 0) (𝓝 L) := by
  by_cases hk : k = 0
  · refine ⟨0, tendsto_const_nhds.congr fun h => ?_⟩
    have h1 : g.coeff k = 0 := by rw [hk]; exact hg
    have e : (fun v => -(z * (g.coeff k : ℂ) * (psi0 v ^ 2 * Complex.tanh v))) = fun _ => 0 :=
      funext fun v => by rw [h1]; simp
    unfold w0Mode
    rw [e, Gray_zero_fun, mul_zero]
  · have H : InnFam κ (‖z‖ * |g.coeff k|) (fun (h : ℝ) (v : ℂ) => (h : ℂ) ^ 3
        * -(z * (g.coeff k : ℂ) * (psi0 v ^ 2 * Complex.tanh v))) := by
      refine ⟨by positivity, ?_, fun ξ hξ => ?_⟩
      · filter_upwards [self_mem_nhdsWithin] with h hh
        have hh0 : 0 < h := hh
        have hκh : 0 < κ * h := mul_pos (by linarith) hh0
        refine ⟨(differentiableOn_const _).mul (((differentiableOn_const _).mul
          (((psi0_differentiableOn one_pos hκh.le).pow 2).mul
            (tanh_differentiableOn one_pos hκh.le))).neg), fun v _ => ?_⟩
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hh0.le, norm_neg, norm_mul,
          norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc h ^ 3 * (‖z‖ * |g.coeff k| * ‖psi0 v ^ 2 * Complex.tanh v‖)
            ≤ h ^ 3 * (‖z‖ * |g.coeff k| * mWeight v) := by
              gcongr
              exact norm_psi0_sq_tanh_le v
          _ = _ := by ring
      · have hξ0 := InnW_ne_zero (by linarith) hξ
        refine ⟨_, ((((tendsto_hpsi hξ0).pow 2).mul (tendsto_htanh hξ0)).const_mul
          (-(z * (g.coeff k : ℂ)))).congr fun h => ?_⟩
        ring
    obtain ⟨L, hL⟩ := H.tendsto_Gray hκ hk hζ
    refine ⟨L, hL.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hh)
    rw [Gray_const_mul]
    unfold w0Mode
    field_simp

/-- **The iterations have inner limits.** -/
theorem itS_inner_lim {g : TrigPoly} (hg : g.MeanZero) {R₀ κ C : ℝ} (hκ : 1 ≤ κ)
    {Sh Sb : ℕ → ℤ → ℝ} (hS : ∀ n, (∀ k, 0 ≤ Sh n k) ∧ Summable (Sh n) ∧ ∀ k, 0 ≤ Sb n k)
    (hprops : ∀ h : ℝ, 0 < h → κ * h ≤ 1 → ∀ z : ℂ, ‖z‖ ≤ R₀ →
        (∀ n k, ∀ v ∈ DD κ h, ‖itS g z h n k v‖ ≤ mWeight v * (h * Sh n k)) ∧
        (∀ n k, DifferentiableOn ℂ
            (bil (fun v => (2 * psi0 v ^ 2)⁻¹) (itS g z h n) (itS g z h n) k) (DD κ h) ∧
          ∀ v ∈ DD κ h, ‖bil (fun v => (2 * psi0 v ^ 2)⁻¹) (itS g z h n) (itS g z h n) k v‖
            ≤ mWeight v * (h * Sb n k)) ∧
        ∀ n k, ∀ v ∈ DD κ h, ‖WSol g h z k v - itS g z h n k v‖
          ≤ mWeight v * (h * (C * (1 / 4) ^ n))) {z : ℂ} (hz : ‖z‖ ≤ R₀) (n : ℕ) :
    ∀ k, ∀ ζ ∈ InnW κ, ∃ L : ℂ,
      Tendsto (fun h : ℝ => (h : ℂ) ^ 2 * itS g z h n k (inP h ζ)) (𝓝[>] 0) (𝓝 L) := by
  induction n with
  | zero =>
    intro k ζ _
    refine ⟨0, tendsto_const_nhds.congr fun h => ?_⟩
    change (0 : ℂ) = (h : ℂ) ^ 2 * 0
    ring
  | succ n ih =>
    intro k ζ hζ
    obtain ⟨hS0, hSs, hSb⟩ := hS n
    -- the quadratic term
    have hq := fun k (ξ : ℂ) (hξ : ξ ∈ InnW κ) => tendsto_bil (by linarith : 0 ≤ κ)
      (w := fun h => itS g z h n) hS0 hSs (by
        filter_upwards [self_mem_nhdsWithin, eventually_kh (κ := κ)] with h hh h1 l v hv
        have hh0 : 0 < h := hh
        have h2 := (hprops h hh0 h1 z hz).1 n l v hv
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hh0.le]
        calc h ^ 2 * ‖itS g z h n l v‖ ≤ h ^ 2 * (mWeight v * (h * Sh n l)) := by gcongr
          _ = h ^ 3 * mWeight v * Sh n l := by ring) ih k hξ
    have H : InnFam κ (Sb n k) (fun (h : ℝ) (v : ℂ) => (h : ℂ) ^ 2
        * bil (fun v => (2 * psi0 v ^ 2)⁻¹) (itS g z h n) (itS g z h n) k v) := by
      refine ⟨hSb k, ?_, fun ξ hξ => hq k ξ hξ⟩
      filter_upwards [self_mem_nhdsWithin, eventually_kh (κ := κ)] with h hh h1
      have hh0 : 0 < h := hh
      obtain ⟨h2, h3⟩ := (hprops h hh0 h1 z hz).2.1 n k
      refine ⟨(differentiableOn_const _).mul h2, fun v hv => ?_⟩
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hh0.le]
      calc _ ≤ h ^ 2 * (mWeight v * (h * Sb n k)) :=
            mul_le_mul_of_nonneg_left (h3 v hv) (by positivity)
        _ = h ^ 3 * mWeight v * Sb n k := by ring
    obtain ⟨L₁, hL₁⟩ := H.tendsto_BopW hκ k hζ
    obtain ⟨L₀, hL₀⟩ := w0_inner_lim hg z hκ k hζ
    refine ⟨L₀ - L₁, (hL₀.sub hL₁).congr fun h => ?_⟩
    rw [BopW_const_mul, ← mul_sub]
    rfl

/-- **The modes of the solution have inner limits.** -/
theorem WSol_inner_lim {g : TrigPoly} (hg : g.MeanZero) {σ R₀ : ℝ} (hσ : 0 ≤ σ) (hR₀ : 0 ≤ R₀) :
    ∃ κ₀ : ℝ, 1 ≤ κ₀ ∧ ∀ κ : ℝ, κ₀ ≤ κ → ∀ z : ℂ, ‖z‖ ≤ R₀ → ∀ k, ∀ ζ ∈ InnW κ, ∃ L : ℂ,
      Tendsto (fun h : ℝ => (h : ℂ) ^ 2 * WSol g h z k (inP h ζ)) (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨κ₀, hκ₀, hmain⟩ := itS_props hg hσ hR₀
  refine ⟨κ₀, hκ₀, fun κ hκ z hz k ζ hζ => ?_⟩
  have hκ1 : 1 ≤ κ := hκ₀.trans hκ
  obtain ⟨Sh, Sb, C, hC, hS, hprops⟩ := hmain κ hκ
  obtain ⟨Cm, hCm, hCmb⟩ := eventually_h3m (InnW_ne_zero (by linarith) hζ)
  refine exists_tendsto_of_approx fun ε hε => ?_
  have h0 : Tendsto (fun n : ℕ => Cm * C * (1 / 4 : ℝ) ^ n) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)).const_mul (Cm * C)
    rwa [mul_zero] at this
  obtain ⟨n, hn⟩ := (h0.eventually (eventually_le_nhds hε)).exists
  refine ⟨fun h => (h : ℂ) ^ 2 * itS g z h n k (inP h ζ),
    itS_inner_lim hg hκ1 hS hprops hz n k ζ hζ, ?_⟩
  filter_upwards [inP_mem hζ, eventually_kh (κ := κ), hCmb] with h h1 h2 h3
  obtain ⟨hh, hu⟩ := h1
  have h4 := (hprops h hh h2 z hz).2.2 n k _ hu
  rw [← mul_sub, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hh.le]
  calc h ^ 2 * ‖WSol g h z k (inP h ζ) - itS g z h n k (inP h ζ)‖
      ≤ h ^ 2 * (mWeight (inP h ζ) * (h * (C * (1 / 4) ^ n))) := by gcongr
    _ = h ^ 3 * mWeight (inP h ζ) * (C * (1 / 4) ^ n) := by ring
    _ ≤ Cm * (C * (1 / 4) ^ n) := by gcongr
    _ = Cm * C * (1 / 4) ^ n := by ring
    _ ≤ ε := hn

/-! ## Statement (E2) -/

/-- **Statement (E2) for the solution `TSol`.** -/
theorem E2_TSol : E2TSol := by
  intro R₀ g σ hR₀ hg hσ β₀ β₂ hβ1 hβ2 hβ3 hβ4
  obtain ⟨κ₀, hκ₀, hlim⟩ := WSol_inner_lim hg hσ.le hR₀.le
  obtain ⟨CP₁, C₃, CP₂, hCP₁, hC₃, hCP₂, hW⟩ := WSol_dom one_pos one_lt_two g hg
  obtain ⟨K₀, CP, hK₀, -, hU⟩ := E1_uniform one_pos one_lt_two g hg
  have hG0 := gNorm_nonneg g σ
  obtain ⟨κ, hκ⟩ : ∃ x : ℝ, x = max κ₀ (max (8 * (1 + CP₁) * C₃ * CP₂ * R₀ * gNorm g σ)
    (K₀ * R₀ * gNorm g σ)) := ⟨_, rfl⟩
  have hκa : κ₀ ≤ κ := hκ ▸ le_max_left _ _
  have hκb : 8 * (1 + CP₁) * C₃ * CP₂ * R₀ * gNorm g σ ≤ κ :=
    hκ ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hκc : K₀ * R₀ * gNorm g σ ≤ κ := hκ ▸ (le_max_right _ _).trans (le_max_right _ _)
  have hκ1 : 1 ≤ κ := hκ₀.trans hκa
  have hκ0 : 0 < κ := by linarith
  refine ⟨κ, hκ0, fun z hz θ hθ ζ hζ => ?_⟩
  have hzR : ‖z‖ ≤ R₀ := (mem_ball_zero_iff.mp hz).le
  have hζW : ζ ∈ InnW κ := sectorU_sum_lt hβ1 hβ2 hβ3 hβ4 hζ
  have hζ0 := InnW_ne_zero hκ0.le hζW
  obtain ⟨Cm, hCm, hCmb⟩ := eventually_h3m hζ0
  -- the majorant of the modes, independent of `h`
  obtain ⟨E, hE⟩ : ∃ E : ℤ → ℝ, E = eM (1 + CP₁) (C₃ / (2 * κ))
      (fun k => CP₂ * (R₀ * |g.coeff k|)) 0 := ⟨_, rfl⟩
  have hdom : ∀ h : ℝ, 0 < h → κ * h ≤ 1 →
      Dom (DD κ h) mWeight σ (WSol g h z) (fun k => h * E k) := by
    intro h hh hκh
    have h1 := ((hW κ h σ R₀ hh hκ1 hκh hσ hR₀.le hκb).1 z R₀ hzR le_rfl).1
    have e : eM (1 + CP₁) (C₃ / (2 * (κ * h))) (fun k => CP₂ * h * (R₀ * |g.coeff k|)) 0
        = fun k => h * E k := by
      funext k
      have e1 : C₃ / (2 * (κ * h)) = C₃ / (2 * κ) / h := by field_simp
      have e2 : (fun k => CP₂ * h * (R₀ * |g.coeff k|))
          = fun k => h * (CP₂ * (R₀ * |g.coeff k|)) := funext fun k => by ring
      rw [e1, e2, eM_scale _ _ _ hh.ne', hE]
    rw [e] at h1
    exact h1
  have hd1 := hdom (1 / κ) (by positivity) (by field_simp; exact le_rfl)
  have hκi : 0 < 1 / κ := by positivity
  have hE0 : ∀ k, 0 ≤ E k := fun k => nonneg_of_mul_nonneg_right (hd1.nonneg k) hκi
  have hEs : Summable fun k => wtS σ k * E k := by
    have h1 : Summable fun k => 1 / κ * (wtS σ k * E k) := hd1.summ.congr fun k => by ring
    exact (summable_mul_left_iff hκi.ne').mp h1
  -- the limit of the sum
  choose L hL using fun k => hlim κ hκa z hzR k ζ hζW
  have hsum : Tendsto (fun h : ℝ => ∑' k, (h : ℂ) ^ 2 * WSol g h z k (inP h ζ) * cexp (k * θ * I))
      (𝓝[>] 0) (𝓝 (∑' k, L k * cexp (k * θ * I))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun k => Cm * (wtS σ k * E k))
      (hEs.mul_left _) (fun k => (hL k).mul_const _) ?_
    filter_upwards [inP_mem hζW, eventually_kh (κ := κ), hCmb] with h h1 h2 h3 k
    obtain ⟨hh, hu⟩ := h1
    have h4 := (hdom h hh h2).bound k _ hu
    have h5 : ‖cexp (k * θ * I)‖ ≤ wtS σ k := by
      have := norm_cexp_mode_le (k := k) (σ := σ) (θ := θ) hθ
      unfold wtS
      rwa [mul_comm σ]
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hh.le]
    have hE' := hE0 k
    have hm0 : 0 ≤ mWeight (inP h ζ) := by unfold mWeight; positivity
    calc h ^ 2 * ‖WSol g h z k (inP h ζ)‖ * ‖cexp (k * θ * I)‖
        ≤ h ^ 2 * (mWeight (inP h ζ) * (h * E k)) * wtS σ k :=
          mul_le_mul (mul_le_mul_of_nonneg_left h4 (by positivity)) h5 (norm_nonneg _)
            (by positivity)
      _ = h ^ 3 * mWeight (inP h ζ) * (wtS σ k * E k) := by ring
      _ ≤ Cm * (wtS σ k * E k) :=
          mul_le_mul_of_nonneg_right h3 (mul_nonneg (wtS_pos σ k).le hE')
  refine ⟨(2 / (I * ζ)) ^ 2 + ∑' k, L k * cexp (k * θ * I),
    (((tendsto_hpsi hζ0).pow 2).add hsum).congr' ?_⟩
  filter_upwards [inP_mem hζW, eventually_kh (κ := κ)] with h h1 h2
  obtain ⟨hh, hu⟩ := h1
  have hκh : 0 < κ * h := mul_pos hκ0 hh
  obtain ⟨b, hb, hz1, -⟩ := hU κ h σ R₀ hh hκ1 h2 hσ hR₀.le hκc
  obtain ⟨m1, m2, m3, m4, -⟩ := hz1 z hz
  have h3 := (TSol_hasDerivAt_u isOpen_D hb m1 m2 m3 m4 hu hθ
    (cosh_ne_zero_of_D zero_le_one hκh.le hu)).1.deriv
  change _ = (h : ℂ) ^ 2 * deriv (fun u => TSol g h u θ z) (inP h ζ)
  rw [h3, mul_add, ← tsum_mul_left, mul_pow]
  congr 1
  exact tsum_congr fun k => by ring

/-- **Statement (E2)** (Proposition 3.2): for every family of solutions with the properties of (E1)
the inner limit (3.11) exists. -/
theorem E2_holds : E2Statement := E2Statement_iff.mpr E2_TSol

end Separatrix.Dynamics
