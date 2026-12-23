module

public import Separatrix.Dynamics.StokesResponse
public import Separatrix.Dynamics.VitaliReal

/-!
# The Stokes constant is an entire function of the coefficients of the profile

An addition to the paper. The introduction and Remark 9.3 say that the joint analyticity of the
Stokes constant `χ` in the coefficients of the profile is neither proved nor used. Here it is
proved: for every `d` there is an entire function `X` on `ℂ^d` with `X(zĝ₁, …, zĝ_d) = χ[zg]` for
all real trigonometric polynomials `g` of zero mean and degree at most `d` and all complex `z`.

For complex coefficients `c` in a bounded set the normalized fast entry `U_h(c)` is bounded
uniformly in `h` (`Dynamics/NoParity.lean`) and holomorphic in `c`. For real `c` it converges as
`h → 0`. By Vitali's theorem, applied to one variable at a time, it converges for all complex `c`,
and the limit is analytic by Osgood's lemma.

* `Uvec`, `Uvec_facts`: the normalized fast entry for complex coefficients, its bound and its
  holomorphy.
* `Uvec_tendsto`: the convergence for all complex coefficients.
* `Main.chi_entire`: **`χ` is an entire function of the coefficients of the profile, and
  `G_{M,p}(μ)` is its derivative at `μM` in the direction `p`** for all complex `μ`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-- The coefficients of the even profile `Σ_j c_j (e^{i(j+1)θ} + e^{-i(j+1)θ})`, `0 ≤ j < d`. -/
def cvec {d : ℕ} (c : Fin d → ℂ) (n : ℤ) : ℂ := ∑ j : Fin d, if n.natAbs = j + 1 then c j else 0

/-- The same profile as a function of two angles. -/
def cvec2 {d : ℕ} (c : Fin d → ℂ) (k : ℤ × ℤ) : ℂ := if k.1 = 0 then cvec c k.2 else 0

/-- The real polynomial with the coefficients `c_j` at `e^{±i(j+1)θ}`. -/
def vecTP {d : ℕ} (c : Fin d → ℝ) : TrigPoly where
  coeff n := ∑ j : Fin d, if n.natAbs = j + 1 then c j else 0
  deg := d
  coeff_neg n := by simp only [Int.natAbs_neg]
  coeff_eq_zero n hn := Finset.sum_eq_zero fun j _ => by
    rw [ite_eq_right]
    intro h
    have := j.isLt
    rw [Int.abs_eq_natAbs] at hn
    omega

theorem vecTP_meanZero {d : ℕ} (c : Fin d → ℝ) : (vecTP c).MeanZero := by
  change (∑ j : Fin d, if (0 : ℤ).natAbs = j + 1 then c j else 0) = 0
  refine Finset.sum_eq_zero fun j _ => ite_eq_right fun h => ?_
  simp at h

theorem vecTP_coeff {d : ℕ} (c : Fin d → ℝ) (j : Fin d) : (vecTP c).coeff (j + 1) = c j := by
  change (∑ i : Fin d, if ((j : ℤ) + 1).natAbs = i + 1 then c i else 0) = c j
  rw [Finset.sum_eq_single j (fun i _ hi => ?_) fun h => absurd (Finset.mem_univ j) h]
  · refine ite_eq_left ?_
    omega
  · refine ite_eq_right fun h => hi (Fin.ext ?_)
    omega

/-- The profile of a real polynomial of degree at most `d`. -/
theorem cvec2_poly {d : ℕ} {g : TrigPoly} (hg : g.MeanZero)
    (hd : ∀ n : ℤ, (d : ℤ) < |n| → g.coeff n = 0) (z : ℂ) (f : TrigPoly2) :
    cvec2 (fun j : Fin d => z * (g.coeff (j + 1) : ℂ)) = Two.cMf g f z 0 := by
  funext k
  unfold cvec2 Two.cMf
  rw [zero_mul, add_zero]
  split_ifs
  · obtain ⟨n, hn⟩ : ∃ n, n = k.2 := ⟨_, rfl⟩
    rw [← hn]
    unfold cvec
    rcases Nat.eq_zero_or_pos n.natAbs with h0 | h0
    · rw [Int.natAbs_eq_zero] at h0
      rw [h0, show g.coeff 0 = 0 from hg, Complex.ofReal_zero, mul_zero]
      refine Finset.sum_eq_zero fun j _ => ite_eq_right fun h => ?_
      simp at h
    · rcases lt_or_ge d n.natAbs with h1 | h1
      · rw [hd n (by rw [Int.abs_eq_natAbs]; exact_mod_cast h1), Complex.ofReal_zero, mul_zero]
        refine Finset.sum_eq_zero fun j _ => ite_eq_right fun h => ?_
        have := j.isLt
        omega
      · obtain ⟨j, hj⟩ : ∃ j : Fin d, (j : ℕ) = n.natAbs - 1 := ⟨⟨n.natAbs - 1, by omega⟩, rfl⟩
        rw [Finset.sum_eq_single j (fun i _ hi => ite_eq_right fun h => hi (Fin.ext (by omega)))
          fun h => absurd (Finset.mem_univ j) h, ite_eq_left (by omega)]
        have h2 : g.coeff ((j : ℤ) + 1) = g.coeff n := by
          rcases Int.natAbs_eq n with h3 | h3
          · congr 1
            omega
          · rw [← g.coeff_neg n]
            congr 1
            omega
        rw [h2]
  · rfl

theorem cvec2_neg {d : ℕ} (c : Fin d → ℂ) (k : ℤ × ℤ) : cvec2 c (-k) = cvec2 c k := by
  unfold cvec2 cvec
  simp only [Prod.fst_neg, Prod.snd_neg, neg_eq_zero, Int.natAbs_neg]

theorem cvec2_add_smul {d : ℕ} (c v : Fin d → ℂ) (ζ : ℂ) (k : ℤ × ℤ) :
    cvec2 (c + ζ • v) k = cvec2 c k + ζ * cvec2 v k := by
  unfold cvec2 cvec
  split_ifs
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rfl
    · ring
  · ring

/-- The majorant of the profiles with `|c| ≤ R`. -/
theorem norm_cvec2_le {d : ℕ} {c : Fin d → ℂ} {R : ℝ} (hc : ‖c‖ ≤ R) (k : ℤ × ℤ) :
    ‖cvec2 c k‖ ≤ Two.aM (vecTP fun _ : Fin d => (1 : ℝ)) R k := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hc
  unfold cvec2 Two.aM
  split_ifs
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) hR)
    change ‖cvec c k.2‖ ≤ R * ∑ j : Fin d, if k.2.natAbs = j + 1 then (1 : ℝ) else 0
    unfold cvec
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    split_ifs
    · rw [mul_one]
      exact (norm_le_pi_norm c j).trans hc
    · rw [norm_zero, mul_zero]
  · rw [norm_zero]

/-- The normalized fast entry `U_h` for the profile with the complex coefficients `c`. -/
def Uvec {d : ℕ} (h : ℝ) (c : Fin d → ℂ) : ℂ :=
  hes22 (Two.Dsym (Two.TF (cvec2 c) (0, 1 / h)) 0) / (-2 * Lh h)

/-- **The bound uniform in `h`**, and the holomorphy along complex lines. -/
theorem Uvec_facts (d : ℕ) {R : ℝ} (hR : 0 < R) :
    ∃ C h₁ : ℝ, 0 ≤ C ∧ 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ →
      (∀ c : Fin d → ℂ, ‖c‖ < R → ‖Uvec h c‖ ≤ C) ∧
      ∀ c v : Fin d → ℂ,
        DifferentiableOn ℂ (fun ζ : ℂ => Uvec h (c + ζ • v)) {ζ | ‖c + ζ • v‖ < R} := by
  have hA := vecTP_meanZero fun _ : Fin d => (1 : ℝ)
  obtain ⟨K₀, C, hK₀, hC, hfam⟩ := Two.halfFam_v (b := fun _ => 0) (R₀ := R) hA (fun _ => le_rfl)
    (by simp) hR.le
  obtain ⟨κ, c₀, C', h₁, hκ, hc₀, hC', hh₁, hnp⟩ := Two.half_bound_np (ν₀ := 1) hK₀ hC
    (Two.nrmS_nonneg (σ := 1) (s := fun _ => (0 : ℝ)) fun _ => le_rfl)
  obtain ⟨e₂, h₂, C₀, he₂, hh₂, -, hreal⟩ := Two.exists_gen_real (b := fun _ => 0) (R₀ := R) hA
    (fun _ => le_rfl) (by simp) hR.le
  refine ⟨C', min h₁ h₂, hC', by positivity, fun h hh hlt => ?_⟩
  obtain ⟨l1, l2⟩ := lt_min_iff.mp hlt
  obtain ⟨S, S', -, hnS', hone, hpar⟩ := hreal h hh l2 0
  have hL := Lh_pos hh
  have hP : ∀ c : Fin d → ℂ, ‖c‖ < R →
      Two.ProfBd (vecTP fun _ : Fin d => (1 : ℝ)) R (fun _ => 0) e₂ (cvec2 c) := by
    intro c hc k
    rw [mul_zero, add_zero]
    exact norm_cvec2_le hc.le k
  refine ⟨fun c hc => ?_, fun c v => ?_⟩
  · obtain ⟨hκh, hh1, hb⟩ := hnp h hh l1
    have h3 := (hb 0 (by rw [abs_zero]; positivity) _ _ (hfam κ h hh hh1 hκ hκh 0 (cvec2 c)
      (fun _ => 0) (norm_cvec2_le hc.le) (fun _ => by rw [norm_zero]) (cvec2_neg c)
      (fun _ => rfl)) 0 (by rw [norm_zero]; positivity)).2
    have e : (fun k => cvec2 c k + 0 * 0) = cvec2 c := by
      funext k
      ring
    simp only [e] at h3
    have han : AnalyticAt ℂ (Two.Dsym (Two.TF (cvec2 c) (0, 1 / h)) 0) 0 :=
      Two.Dsym_analyticAt (hone _ (hP c hc)).2.1 Two.zero_mem_Dreal
        (by rw [neg_zero]; exact Two.zero_mem_Dreal) 0 (Two.zero_mem_polyStrip one_pos)
    obtain ⟨a1, a2⟩ := hessM_diag han
    rw [a1, a2, (Two.hes_zero_of_fst (c := cvec2 c) (fun k hk => ite_eq_right hk) _).1,
      norm_zero, zero_add] at h3
    have e2 : ‖(-2 * Lh h : ℂ)‖ = 2 * Lh h := by
      rw [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hL.le]
    unfold Uvec
    rw [norm_div, e2, div_le_iff₀ (by positivity)]
    have : 0 ≤ C' * Lh h := by positivity
    linarith
  · have hZ : IsOpen {ζ : ℂ | ‖c + ζ • v‖ < R} := isOpen_lt (by fun_prop) continuous_const
    refine DifferentiableOn.div_const ?_ _
    exact (Two.gen_entries hnS' hZ (c := fun ζ => cvec2 (c + ζ • v))
      (fun ζ hζ => ⟨(hone _ (hP _ hζ)).1, (hone _ (hP _ hζ)).2.1⟩)
      fun k u hu => (hpar _ hZ (fun ζ => cvec2 (c + ζ • v)) (fun ζ hζ => hP _ hζ) (fun k => by
        simp only [cvec2_add_smul]
        fun_prop) k u hu).2).2.2.1

/-- For a real polynomial `g` the limit is `χ[zg]`. -/
theorem Uvec_tendsto_poly {d : ℕ} {g : TrigPoly} (hg : g.MeanZero)
    (hd : ∀ n : ℤ, (d : ℤ) < |n| → g.coeff n = 0) (z : ℂ) :
    Tendsto (fun h => Uvec h fun j : Fin d => z * (g.coeff (j + 1) : ℂ)) (𝓝[>] 0)
      (𝓝 (chiStokes g z)) := by
  obtain ⟨h₁, hh₁, H⟩ := hes22_eq_Uh hg (liftTP g) z
  refine (Main.def_8_4 hg z).2.congr' ?_
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hh₁).filter_mono nhdsWithin_le_nhds]
    with h hh hlt
  have hL : (Lh h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Lh_pos hh).ne'
  unfold Uvec
  rw [cvec2_poly hg hd z (liftTP g), H h hh hlt]
  field_simp

/-- **The convergence for all complex coefficients.** -/
theorem Uvec_tendsto (d : ℕ) (c : Fin d → ℂ) :
    ∃ w : ℂ, Tendsto (fun h => Uvec h c) (𝓝[>] 0) (𝓝 w) := by
  have key : ∀ S : Finset (Fin d), ∀ c : Fin d → ℂ, (∀ j ∉ S, ∃ t : ℝ, c j = t) →
      ∃ w : ℂ, Tendsto (fun h => Uvec h c) (𝓝[>] 0) (𝓝 w) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro c hc
      choose t ht using fun j => hc j (Finset.notMem_empty j)
      have h1 := Uvec_tendsto_poly (d := d) (vecTP_meanZero t) (vecTP t).coeff_eq_zero 1
      have e : (fun j : Fin d => (1 : ℂ) * ((vecTP t).coeff (j + 1) : ℂ)) = c := by
        funext j
        rw [vecTP_coeff, one_mul, ht]
      rw [e] at h1
      exact ⟨_, h1⟩
    | insert a S ha ih =>
      intro c hc
      obtain ⟨R, hR⟩ : ∃ R, R = 2 * (‖c a‖ + 1) := ⟨_, rfl⟩
      have hR0 : 0 < R := by rw [hR]; positivity
      obtain ⟨C, h₁, hC, hh₁, hU⟩ := Uvec_facts d (R := ‖c‖ + R) (by positivity)
      have hup : ∀ ζ : ℂ, Function.update c a ζ
          = Function.update c a 0 + ζ • (Pi.single a 1 : Fin d → ℂ) := by
        intro ζ
        funext j
        rcases eq_or_ne j a with rfl | hj
        · simp
        · simp [hj]
      have hno : ∀ ζ ∈ ball (0 : ℂ) R, ‖Function.update c a ζ‖ < ‖c‖ + R := by
        intro ζ hζ
        rw [mem_ball_zero_iff] at hζ
        rw [pi_norm_lt_iff (by positivity)]
        intro j
        rcases eq_or_ne j a with rfl | hj
        · rw [Function.update_self]
          linarith [norm_nonneg c]
        · rw [Function.update_of_ne hj]
          linarith [norm_le_pi_norm c j]
      have h1 := vitali_real (l := 𝓝[>] (0 : ℝ)) (C := C) hR0
        (F := fun h ζ => Uvec h (Function.update c a ζ)) (by
          filter_upwards [self_mem_nhdsWithin,
            (eventually_lt_nhds hh₁).filter_mono nhdsWithin_le_nhds] with h hh hlt
          refine ⟨?_, fun ζ hζ => (hU h hh hlt).1 _ (hno ζ hζ)⟩
          have h2 := (hU h hh hlt).2 (Function.update c a 0) (Pi.single a 1)
          simp only [← hup] at h2
          exact h2.mono fun ζ hζ => hno ζ hζ) (fun t _ => ih _ fun j hj => ?_) (z := c a)
        (by rw [hR]; linarith)
      · simpa only [Function.update_eq_self] using h1
      · rcases eq_or_ne j a with rfl | hja
        · exact ⟨t, by rw [Function.update_self]⟩
        · rw [Function.update_of_ne hja]
          exact hc j (by rw [Finset.mem_insert, not_or]; exact ⟨hja, hj⟩)
  exact key Finset.univ c fun j hj => absurd (Finset.mem_univ j) hj

/-- **`χ` as an entire function on `ℂ^d`**, the limit of the normalized fast entries. -/
theorem exists_chi_entire (d : ℕ) :
    ∃ X : (Fin d → ℂ) → ℂ, AnalyticOnNhd ℂ X univ ∧
      (∀ c, Tendsto (fun h => Uvec h c) (𝓝[>] 0) (𝓝 (X c))) ∧
      ∀ g : TrigPoly, g.MeanZero → (∀ n : ℤ, (d : ℤ) < |n| → g.coeff n = 0) → ∀ z : ℂ,
        X (fun j => z * (g.coeff (j + 1) : ℂ)) = chiStokes g z := by
  choose X hX using Uvec_tendsto d
  refine ⟨X, osgood_lines_bounded isOpen_univ ?_ ?_, hX,
    fun g hg hd z => tendsto_nhds_unique (hX _) (Uvec_tendsto_poly hg hd z)⟩
  · intro x _
    obtain ⟨C, h₁, -, hh₁, hU⟩ := Uvec_facts d (R := ‖x‖ + 1) (by positivity)
    refine ⟨C, ?_⟩
    filter_upwards [ball_mem_nhds x one_pos] with y hy
    refine le_of_tendsto (hX y).norm ?_
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hh₁).filter_mono nhdsWithin_le_nhds]
      with h hh hlt
    refine (hU h hh hlt).1 y ?_
    rw [mem_ball, dist_eq_norm] at hy
    linarith [norm_sub_norm_le y x]
  · intro x _ v
    obtain ⟨C, h₁, hC, hh₁, hU⟩ := Uvec_facts d (R := ‖x‖ + ‖v‖ + 1) (by positivity)
    have hno : ∀ ζ ∈ ball (0 : ℂ) 1, ‖x + ζ • v‖ < ‖x‖ + ‖v‖ + 1 := by
      intro ζ hζ
      rw [mem_ball_zero_iff] at hζ
      have h1 := norm_add_le x (ζ • v)
      rw [norm_smul] at h1
      have h2 : ‖ζ‖ * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hζ.le (norm_nonneg _)
      linarith
    have h1 := (vitali_disc (l := 𝓝[>] (0 : ℝ)) (F := fun h ζ => Uvec h (x + ζ • v))
      (f := fun ζ => X (x + ζ • v)) (c := 0) (R := 1) hC (by
        filter_upwards [self_mem_nhdsWithin,
          (eventually_lt_nhds hh₁).filter_mono nhdsWithin_le_nhds] with h hh hlt
        exact ⟨((hU h hh hlt).2 x v).mono fun ζ hζ => hno ζ hζ,
          fun ζ hζ => (hU h hh hlt).1 _ (hno ζ hζ)⟩) fun ζ _ => hX _).1
    exact h1.differentiableAt (ball_mem_nhds 0 one_pos)

/-- The derivative in the direction `p` at `μM` for real `μ`. -/
theorem chi_entire_deriv_real {d : ℕ} {X : (Fin d → ℂ) → ℂ} (hX : AnalyticOnNhd ℂ X univ)
    (hval : ∀ g : TrigPoly, g.MeanZero → (∀ n : ℤ, (d : ℤ) < |n| → g.coeff n = 0) → ∀ z : ℂ,
      X (fun j => z * (g.coeff (j + 1) : ℂ)) = chiStokes g z) {M p : TrigPoly} (hM0 : M.MeanZero)
    (hM : M.PeriodPi) (hp : p.OddHarmonics) (hMd : ∀ n : ℤ, (d : ℤ) < |n| → M.coeff n = 0)
    (hpd : ∀ n : ℤ, (d : ℤ) < |n| → p.coeff n = 0) (μ : ℝ) :
    fderiv ℂ X (fun j => (μ : ℂ) * (M.coeff (j + 1) : ℂ)) (fun j => (p.coeff (j + 1) : ℂ))
      = (Gfun M p μ : ℂ) := by
  have hp0 : p.coeff 0 = 0 := hp 0 (by decide)
  obtain ⟨m, hm⟩ : ∃ m : Fin d → ℂ, m = fun j : Fin d => (μ : ℂ) * (M.coeff (j + 1) : ℂ) :=
    ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Fin d → ℂ, q = fun j : Fin d => (p.coeff (j + 1) : ℂ) := ⟨_, rfl⟩
  rw [← hm, ← hq]
  have h1 : HasDerivAt (fun r : ℂ => X (m + r • q)) (fderiv ℂ X m q) ((0 : ℝ) : ℂ) := by
    have h2 : HasDerivAt (fun r : ℂ => m + r • q) q ((0 : ℝ) : ℂ) := by
      have h3 := ((hasDerivAt_id ((0 : ℝ) : ℂ)).smul_const q).const_add m
      simpa using h3
    refine HasFDerivAt.comp_hasDerivAt_of_eq _ ?_ h2 rfl
    simp only [Complex.ofReal_zero, zero_smul, add_zero]
    exact (hX m (mem_univ _)).differentiableAt.hasFDerivAt
  have h4 := h1.comp_ofReal
  have h5 : (fun r : ℝ => X (m + (r : ℂ) • q)) = fun r : ℝ => chiStokes (linTP M p μ r) 1 := by
    funext r
    have h6 := hval (linTP M p μ r) (by
      change μ * M.coeff 0 + r * p.coeff 0 = 0
      rw [show M.coeff 0 = 0 from hM0, hp0, mul_zero, mul_zero, add_zero]) (fun n hn => by
      change μ * M.coeff n + r * p.coeff n = 0
      rw [hMd n hn, hpd n hn, mul_zero, mul_zero, add_zero]) 1
    rw [← h6]
    congr 1
    funext j
    rw [hm, hq]
    change (μ : ℂ) * (M.coeff (j + 1) : ℂ) + (r : ℂ) * (p.coeff (j + 1) : ℂ)
      = 1 * ((μ * M.coeff (j + 1) + r * p.coeff (j + 1) : ℝ) : ℂ)
    push_cast
    ring
  rw [h5] at h4
  exact h4.unique (Main.remark_9_3 hM0 hM hp μ)

end Separatrix.Dynamics

namespace Separatrix.Main

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
  Separatrix.Dynamics
open scoped Real

/-- **The Stokes constant is an entire function of the coefficients of the profile, and `G_{M,p}` is
its directional derivative.** For every `d` there is an entire function `X` on `ℂ^d` such that

* `X(zĝ₁, …, zĝ_d) = χ[zg]` for all real trigonometric polynomials `g` of zero mean and degree at
  most `d` and all complex `z`;
* `dX(μM̂)[p̂] = G_{M,p}(μ) = Σ_j 4π G_j μ^j` for all complex `μ` and all `M`, `p` of degree at most
  `d` as in Theorem 4 (`M` has zero mean and period `π`, `p` has only odd harmonics).

This is the assumption of Remark 9.3 together with its conclusion. -/
theorem chi_entire (d : ℕ) :
    ∃ X : (Fin d → ℂ) → ℂ, AnalyticOnNhd ℂ X univ ∧
      (∀ g : TrigPoly, g.MeanZero → (∀ n : ℤ, (d : ℤ) < |n| → g.coeff n = 0) → ∀ z : ℂ,
        X (fun j => z * (g.coeff (j + 1) : ℂ)) = chiStokes g z) ∧
      ∀ M p : TrigPoly, M.MeanZero → M.PeriodPi → p.OddHarmonics →
        (∀ n : ℤ, (d : ℤ) < |n| → M.coeff n = 0) → (∀ n : ℤ, (d : ℤ) < |n| → p.coeff n = 0) →
        ∀ μ : ℂ, HasSum (fun j : ℕ => μ ^ j * (4 * π * (Gterm M p j : ℂ)))
          (fderiv ℂ X (fun j => μ * (M.coeff (j + 1) : ℂ)) fun j => (p.coeff (j + 1) : ℂ)) := by
  obtain ⟨X, hX, -, hval⟩ := exists_chi_entire d
  refine ⟨X, hX, hval, fun M p hM0 hM hp hMd hpd μ => ?_⟩
  obtain ⟨G, hG, hsum, hreal, -⟩ := theorem_4_item_1_TSol E2_holds hM0 hM hp
  obtain ⟨m, hm⟩ : ∃ m : Fin d → ℂ, m = fun j : Fin d => (M.coeff (j + 1) : ℂ) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Fin d → ℂ, q = fun j : Fin d => (p.coeff (j + 1) : ℂ) := ⟨_, rfl⟩
  have e : ∀ μ : ℂ, (fun j : Fin d => μ * (M.coeff (j + 1) : ℂ)) = μ • m := fun μ => by
    rw [hm]
    rfl
  -- two entire functions that coincide on the real axis
  have h1 : AnalyticOnNhd ℂ (fun μ : ℂ => fderiv ℂ X (μ • m) q) univ := by
    intro μ _
    have h2 : AnalyticAt ℂ (fun μ : ℂ => μ • m) μ := analyticAt_id.smul analyticAt_const
    have h3 : AnalyticAt ℂ (fun μ : ℂ => fderiv ℂ X (μ • m)) μ :=
      AnalyticAt.comp (g := fderiv ℂ X) (hX (μ • m) (mem_univ _)).fderiv h2
    exact ((ContinuousLinearMap.apply ℂ ℂ q).analyticAt _).comp h3
  have h4 : (fun μ : ℂ => fderiv ℂ X (μ • m) q) = G := by
    refine h1.eq_of_frequently_eq (z₀ := 0) (fun μ _ => hG.analyticAt μ) ?_
    have h5 : ∃ᶠ t : ℝ in 𝓝[≠] 0, fderiv ℂ X ((t : ℂ) • m) q = G t := by
      refine Eventually.frequently (Eventually.of_forall fun t => ?_)
      rw [← (hreal t).2, ← e, hq]
      exact chi_entire_deriv_real hX hval hM0 hM hp hMd hpd t
    have h6 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · exact (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact Complex.ofReal_ne_zero.mpr ht
    exact h6.frequently h5
  rw [e, ← hq, congrFun h4 μ]
  exact hsum μ

end Separatrix.Main
