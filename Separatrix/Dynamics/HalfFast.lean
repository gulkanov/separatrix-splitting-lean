module

public import Separatrix.Dynamics.HalfFactor
public import Separatrix.Dynamics.StokesEntire

/-!
# The fast entry for a general profile of the fast angle

An addition to the paper, used in `Dynamics/HalfExponent.lean`. The derivative of `∂²_θ 𝒟(0, 0)` in
the amplitude `z` of the profile `W(θ)` for the background `1 + s V(x)`, `s ~ h`, is a linear
function of `W`. The harmonics `cos Nθ`, `N ≥ 2`, reduce to `cos θ` with `h/N` instead of `h`, so
they contribute `O(h^{-1} e^{-2a/h})`, and only the first harmonic of `W` matters.

* `Two.hes22_cos_scale`: **the change `θ ↦ Nθ`**.
* `Two.fast_deriv_cos`: the derivative in the amplitude of `cos Nθ`.
* `Two.PsiV_differentiable`: the fast entry as a function of all coefficients of `W`.
* `Two.fast_deriv_W`: **the derivative in the amplitude of `W`**.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-- A finite family of positive numbers has a positive lower bound. -/
theorem exists_pos_le {ι : Type*} [Finite ι] {f : ι → ℝ} (hf : ∀ i, 0 < f i) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, c ≤ f i := by
  have h1 : ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ i, c < f i :=
    eventually_all.mpr fun i => (eventually_lt_nhds (hf i)).filter_mono nhdsWithin_le_nhds
  obtain ⟨c, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨c, h3, fun i => (h2 i).le⟩

/-- `L_{h/N} ≤ N h L_h` for `N ≥ 2`. -/
theorem Lh_div_le {N : ℕ} (hN : 2 ≤ N) {h : ℝ} (hh : 0 < h) : Lh (h / N) ≤ N * h * Lh h := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have ha1 : 1 ≤ aSing := one_le_aSing
  have h1 : Real.exp (-(aSing / h)) ≤ h := by
    have h2 := Real.add_one_le_exp (aSing / h)
    have h3 : 1 / h ≤ Real.exp (aSing / h) := by
      have : 1 / h ≤ aSing / h := by gcongr
      linarith
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hh, ← one_div]
    exact h3
  have h2 : Real.exp (-(aSing / (h / N))) ≤ Real.exp (-(aSing / h)) * Real.exp (-(aSing / h)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have e : aSing / (h / N) = N * (aSing / h) := by field_simp
    have h3 : 0 ≤ aSing / h := by positivity
    rw [e]
    nlinarith
  unfold Lh
  calc (h / N)⁻¹ * Real.exp (-(aSing / (h / N)))
      ≤ (h / N)⁻¹ * (Real.exp (-(aSing / h)) * h) := by
        gcongr
        exact h2.trans (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
    _ = _ := by field_simp

namespace Two

/-- **The scaling of the fast angle**: the fast entry for the profile `z cos(Nθ) + s V(x)` is `N²`
times the fast entry for `z cos θ + s V(x)` with `h/N` instead of `h`. -/
theorem hes22_cos_scale {V : TrigPoly2} (hV : V.Slow) {N : ℕ} (hN : 0 < N) (z s : ℂ) (ν h : ℝ) :
    hes22 (Dsym (TF (cMf (TrigPoly.cos N) V z s) (ν, 1 / h)) 0)
      = N ^ 2 * hes22 (Dsym (TF (cZ V s z) (ν, 1 / (h / N))) 0) := by
  have hN0 : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  have hc : cMf (scaleM (TrigPoly.cos N) N hN) (scaleF V N hN) z s = cZ V s z := by
    funext k
    have h1 : (scaleM (TrigPoly.cos N) N hN).coeff k.2 = (TrigPoly.cos 1).coeff k.2 := by
      change (if (N : ℤ) * k.2 = N then (1 / 2 : ℝ) else 0)
          + (if (N : ℤ) * k.2 = -N then 1 / 2 else 0)
        = (if k.2 = ((1 : ℕ) : ℤ) then 1 / 2 else 0)
          + (if k.2 = -((1 : ℕ) : ℤ) then 1 / 2 else 0)
      have e1 : (N : ℤ) * k.2 = N ↔ k.2 = ((1 : ℕ) : ℤ) := by
        rw [Nat.cast_one]
        exact mul_eq_left₀ hN0
      have e2 : (N : ℤ) * k.2 = -N ↔ k.2 = -((1 : ℕ) : ℤ) := by
        rw [Nat.cast_one]
        constructor
        · intro h
          have h' : (N : ℤ) * (k.2 + 1) = 0 := by linear_combination h
          rcases mul_eq_zero.mp h' with h' | h'
          · exact absurd h' hN0
          · omega
        · intro h
          rw [h]
          ring
      rw [if_congr e1 rfl rfl, if_congr e2 rfl rfl]
    have h2 : (scaleF V N hN).coeff k = V.coeff k := by
      change V.coeff (k.1, N * k.2) = V.coeff k
      by_cases h : k.2 = 0
      · rw [h, mul_zero, ← h]
      · rw [hV _ (mul_ne_zero hN0 h), hV k h]
    unfold cZ cMf
    rw [h1, h2]
  have h1 : ∀ x θ, TF (cMf (TrigPoly.cos N) V z s) (ν, 1 / h) (0, x, θ)
      = TF (cZ V s z) (ν, 1 / (h / N)) (0, x, N * θ) := fun x θ => by
    rw [TF_scaleMf hN (fun k hk => ?_) (fun k hk => hV k fun h => hk (by rw [h]; exact dvd_zero _))
      z s ν h 0 x θ, hc]
    change (if k = N then (1 / 2 : ℝ) else 0) + (if k = -N then 1 / 2 else 0) = 0
    rw [ite_eq_right (fun h => hk (by rw [h])), ite_eq_right (fun h => hk (by
      rw [h]
      exact (dvd_refl _).neg_right)), add_zero]
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℂ, G = fun θ => Dsym (TF (cZ V s z) (ν, 1 / (h / N))) 0 (0, θ) :=
    ⟨_, rfl⟩
  have h2 : (fun θ => Dsym (TF (cMf (TrigPoly.cos N) V z s) (ν, 1 / h)) 0 (0, θ))
      = fun θ => G ((N : ℂ) * θ) := by
    funext θ
    rw [hG]
    unfold Dsym
    simp only [neg_zero, Prod.neg_mk]
    rw [h1, h1, mul_neg]
  have h3 : (deriv fun θ => G ((N : ℂ) * θ)) = fun θ => (N : ℂ) * deriv G ((N : ℂ) * θ) :=
    funext fun θ => by rw [deriv_comp_mul_left (N : ℂ) G θ, smul_eq_mul]
  unfold hes22
  rw [h2, h3, deriv_const_mul_field, deriv_comp_mul_left (N : ℂ) (deriv G) 0, mul_zero, ← hG,
    smul_eq_mul]
  ring

/-- The derivative of the fast entry in the amplitude of `cos Nθ`: for `N = 1` this is `fast_deriv`,
for `N ≥ 2` it is `O(h L_h)`. -/
theorem fast_deriv_cos {V : TrigPoly2} (hV : V.Slow) {ν₀ : ℝ} (hν₀ : 0 < ν₀) {N : ℕ}
    (hN : 0 < N) :
    ∃ c₁ C h₁ : ℝ, 0 < c₁ ∧ 0 ≤ C ∧ 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ ν : ℝ, |ν| ≤ ν₀ * h →
      ∀ s : ℂ, ‖s‖ ≤ c₁ * h → ∃ d : ℂ,
        HasDerivAt (fun z => hes22 (Dsym (TF (cMf (TrigPoly.cos N) V z s) (ν, 1 / h)) 0)) d 0 ∧
        ‖d + if N = 1 then (gA (ν, 1 / h) (0, 1) 0 + gA (ν, 1 / h) (0, -1) 0)
            * cexp (aSing * (s * V.f0) / (2 * h)) else 0‖ ≤ C * h * Lh h := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨c₁, C, h₁, hc₁, hC, hh₁, hfast⟩ := fast_deriv hV (ν₀ := ν₀ * N) (by positivity)
  obtain ⟨Cs, h₂, hCs, hh₂, hsec⟩ := explicit_second (ν₀ := ν₀ * N) (by positivity)
  obtain ⟨e₁, he₁⟩ : ∃ e, e = Real.exp (c₁ * |V.f0|) := ⟨_, rfl⟩
  have he₁0 : 0 < e₁ := he₁ ▸ Real.exp_pos _
  refine ⟨c₁ / N, C + N ^ 2 * (Cs * e₁ + C) * N, min (N * h₁) (min (N * h₂) 1), by positivity,
    by positivity, by positivity, fun h hh hlt ν hν s hs => ?_⟩
  simp only [lt_min_iff] at hlt
  obtain ⟨l1, l2, l3⟩ := hlt
  obtain ⟨h', hh'⟩ : ∃ h', h' = h / N := ⟨_, rfl⟩
  have hh0 : 0 < h' := by rw [hh']; positivity
  have hh1 : h' ≤ h := by rw [hh']; exact div_le_self hh.le hN1
  have m1 : h' < h₁ := by rw [hh', div_lt_iff₀ hN0]; linarith
  have m2 : h' < h₂ := by rw [hh', div_lt_iff₀ hN0]; linarith
  have hν' : |ν| ≤ ν₀ * N * h' := hν.trans (le_of_eq (by rw [hh']; field_simp))
  have hs' : ‖s‖ ≤ c₁ * h' := hs.trans (le_of_eq (by rw [hh']; ring))
  obtain ⟨d, hd, hdb⟩ := hfast h' hh0 m1 ν hν' s hs'
  have hL0 := Lh_pos hh
  have hd' : HasDerivAt (fun z => hes22 (Dsym (TF (cMf (TrigPoly.cos N) V z s) (ν, 1 / h)) 0))
      (N ^ 2 * d) 0 := by
    have e : (fun z => hes22 (Dsym (TF (cMf (TrigPoly.cos N) V z s) (ν, 1 / h)) 0))
        = fun z => (N : ℂ) ^ 2 * hes22 (Dsym (TF (cZ V s z) (ν, 1 / h')) 0) :=
      funext fun z => by rw [hes22_cos_scale hV hN, hh']
    rw [e]
    exact hd.const_mul _
  refine ⟨_, hd', ?_⟩
  by_cases h1 : N = 1
  · subst h1
    have e : h' = h := by rw [hh', Nat.cast_one, div_one]
    rw [e] at hdb
    rw [ite_eq_left rfl, Nat.cast_one, one_pow, one_mul]
    refine hdb.trans ?_
    obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = ((1 : ℕ) : ℝ) ^ 2 * (Cs * e₁ + C) * ((1 : ℕ) : ℝ) := ⟨_, rfl⟩
    have hY0 : 0 ≤ Y := by rw [hY]; positivity
    have h0 : 0 ≤ Y * (h * Lh h) := by positivity
    rw [← hY]
    calc C * h * Lh h ≤ C * h * Lh h + Y * (h * Lh h) := by linarith
      _ = _ := by ring
  · have hN2 : 2 ≤ N := by omega
    rw [ite_eq_right h1, add_zero]
    obtain ⟨hK, -⟩ := hsec h' hh0 m2 ν hν'
    obtain ⟨K, hKd⟩ : ∃ K, K = gA (ν, 1 / h') (0, 1) 0 + gA (ν, 1 / h') (0, -1) 0 := ⟨_, rfl⟩
    rw [← hKd] at hK hdb
    have hL' := Lh_pos hh0
    have hE : ‖cexp (aSing * (s * V.f0) / (2 * h'))‖ ≤ e₁ := by
      rw [he₁]
      refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
      rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, Complex.norm_ofNat, Real.norm_of_nonneg aSing_pos.le,
        Real.norm_of_nonneg hh0.le, Real.norm_eq_abs, div_le_iff₀ (by positivity)]
      calc aSing * (‖s‖ * |V.f0|) ≤ 2 * (c₁ * h' * |V.f0|) := by
            have := aSing_lt_two
            gcongr
        _ = _ := by ring
    have hdn : ‖d‖ ≤ (Cs * e₁ + C) * Lh h' := by
      have e : d = (d + K * cexp (aSing * (s * V.f0) / (2 * h')))
          - K * cexp (aSing * (s * V.f0) / (2 * h')) := by ring
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      have b1 : C * h' * Lh h' ≤ C * 1 * Lh h' := by
        gcongr
        linarith
      have b2 : ‖K‖ * ‖cexp (aSing * (s * V.f0) / (2 * h'))‖ ≤ Cs * Lh h' * e₁ :=
        mul_le_mul hK hE (norm_nonneg _) (by positivity)
      calc _ ≤ C * 1 * Lh h' + Cs * Lh h' * e₁ := add_le_add (hdb.trans b1) b2
        _ = _ := by ring
    have hLL : Lh h' ≤ N * h * Lh h := by rw [hh']; exact Lh_div_le hN2 hh
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    have h3 : 0 ≤ C * h * Lh h := by positivity
    calc (N : ℝ) ^ 2 * ‖d‖ ≤ N ^ 2 * ((Cs * e₁ + C) * (N * h * Lh h)) := by
          gcongr
          exact hdn.trans (by gcongr)
      _ ≤ _ := by linarith

/-! ## The dependence on all coefficients of the profile -/

/-- The fast entry for the profile `Σ_j c_j (e^{i(j+1)θ} + e^{-i(j+1)θ}) + s V(x)`. -/
def PsiV {d : ℕ} (V : TrigPoly2) (s : ℂ) (ω : ℝ × ℝ) (c : Fin d → ℂ) : ℂ :=
  hes22 (Dsym (TF (fun k => cvec2 c k + s * V.coeff k) ω) 0)

/-- For the coefficients of a real polynomial. -/
theorem PsiV_poly {d : ℕ} {g : TrigPoly} (hg : g.MeanZero)
    (hd : ∀ n : ℤ, (d : ℤ) < |n| → g.coeff n = 0) (V : TrigPoly2) (s z : ℂ) (ω : ℝ × ℝ) :
    PsiV V s ω (z • fun j : Fin d => (g.coeff (j + 1) : ℂ))
      = hes22 (Dsym (TF (cMf g V z s) ω) 0) := by
  unfold PsiV
  have e : (fun k => cvec2 (z • fun j : Fin d => (g.coeff (j + 1) : ℂ)) k + s * V.coeff k)
      = cMf g V z s := by
    funext k
    have h2 := congrFun (cvec2_poly hg hd z V) k
    change cvec2 (fun j : Fin d => z * (g.coeff (j + 1) : ℂ)) k + s * V.coeff k = _
    rw [h2]
    unfold cMf
    ring
  rw [e]

/-- The fast entry is differentiable in the coefficients of the profile. -/
theorem PsiV_differentiable (V : TrigPoly2) (d : ℕ) :
    ∃ e₀ h₁ : ℝ, 0 < e₀ ∧ 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ (ν : ℝ) (s : ℂ), ‖s‖ ≤ e₀ →
      DifferentiableAt ℂ (fun c : Fin d → ℂ => PsiV V s (ν, 1 / h) c) 0 := by
  obtain ⟨e₂, h₁, C, he₂, hh₁, -, hreal⟩ := exists_gen_real (b := bf V 1) (R₀ := 1)
    (vecTP_meanZero fun _ : Fin d => (1 : ℝ)) (fun k => by unfold bf; positivity)
    (summable_bf V 1 1) zero_le_one
  refine ⟨e₂, h₁, he₂, hh₁, fun h hh hlt ν s hs => ?_⟩
  obtain ⟨S, S', -, hnS', hone, hpar⟩ := hreal h hh hlt ν
  have hP : ∀ c : Fin d → ℂ, ‖c‖ < 1 → ProfBd (vecTP fun _ : Fin d => (1 : ℝ)) 1 (bf V 1) e₂
      (fun k => cvec2 c k + s * V.coeff k) := by
    intro c hc k
    refine (norm_add_le _ _).trans (add_le_add (norm_cvec2_le hc.le k) ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    unfold bf
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
  have hline : ∀ c v : Fin d → ℂ,
      DifferentiableOn ℂ (fun ζ : ℂ => PsiV V s (ν, 1 / h) (c + ζ • v)) {ζ | ‖c + ζ • v‖ < 1} ∧
        ∀ ζ : ℂ, ‖c + ζ • v‖ < 1 → ‖PsiV V s (ν, 1 / h) (c + ζ • v)‖ ≤ 64 * C := by
    intro c v
    have hZ : IsOpen {ζ : ℂ | ‖c + ζ • v‖ < 1} := isOpen_lt (by fun_prop) continuous_const
    obtain ⟨-, -, h1, h2⟩ := gen_entries hnS' hZ
      (c := fun ζ k => cvec2 (c + ζ • v) k + s * V.coeff k)
      (fun ζ hζ => ⟨(hone _ (hP _ hζ)).1, (hone _ (hP _ hζ)).2.1⟩)
      fun k u hu => (hpar _ hZ (fun ζ k => cvec2 (c + ζ • v) k + s * V.coeff k)
        (fun ζ hζ => hP _ hζ) (fun k => by
          simp only [cvec2_add_smul]
          fun_prop) k u hu).2
    exact ⟨h1, fun ζ hζ => (h2 ζ hζ).2.2⟩
  have hb : ∀ c : Fin d → ℂ, ‖c‖ < 1 → ‖PsiV V s (ν, 1 / h) c‖ ≤ 64 * C := fun c hc => by
    have h1 := (hline c 0).2 0 (by simpa using hc)
    simpa using h1
  refine (osgood_lines_bounded (U := ball (0 : Fin d → ℂ) 1) isOpen_ball (fun x hx => ⟨64 * C, ?_⟩)
    (fun x hx v => ?_) 0 (mem_ball_self one_pos)).differentiableAt
  · filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact hb y (mem_ball_zero_iff.mp hy)
  · have hZ : IsOpen {ζ : ℂ | ‖x + ζ • v‖ < 1} := isOpen_lt (by fun_prop) continuous_const
    refine (hline x v).1.differentiableAt (hZ.mem_nhds ?_)
    change ‖x + (0 : ℂ) • v‖ < 1
    rw [zero_smul, add_zero]
    exact mem_ball_zero_iff.mp hx

/-- **The derivative of the fast entry in the amplitude of `W(θ)`** for the background `1 + s V(x)`:
only the first harmonic of `W` matters. -/
theorem fast_deriv_W {V : TrigPoly2} (hV : V.Slow) {W : TrigPoly} (hW : W.MeanZero) {ν₀ : ℝ}
    (hν₀ : 0 < ν₀) :
    ∃ c₁ C h₁ : ℝ, 0 < c₁ ∧ 0 ≤ C ∧ 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ ν : ℝ, |ν| ≤ ν₀ * h →
      ∀ s : ℂ, ‖s‖ ≤ c₁ * h → ∃ d : ℂ,
        HasDerivAt (fun z => hes22 (Dsym (TF (cMf W V z s) (ν, 1 / h)) 0)) d 0 ∧
        ‖d + 2 * W.coeff 1 * ((gA (ν, 1 / h) (0, 1) 0 + gA (ν, 1 / h) (0, -1) 0)
            * cexp (aSing * (s * V.f0) / (2 * h)))‖ ≤ C * h * Lh h := by
  obtain ⟨D, hD⟩ : ∃ D, D = W.deg + 1 := ⟨_, rfl⟩
  have hdeg : ∀ n : ℤ, (D : ℤ) < |n| → W.coeff n = 0 := fun n hn =>
    W.coeff_eq_zero n (by rw [hD] at hn; push_cast at hn; omega)
  choose c₁ C h₁ hc₁ hC hh₁ hcos using fun j : Fin D =>
    fast_deriv_cos hV hν₀ (N := (j : ℕ) + 1) (Nat.succ_pos _)
  obtain ⟨e₀, h₂, he₀, hh₂, hΨ⟩ := PsiV_differentiable V D
  obtain ⟨c, hc0, hcle⟩ := exists_pos_le hc₁
  obtain ⟨h₃, hh₃, hhle⟩ := exists_pos_le hh₁
  refine ⟨min c 1, ∑ j : Fin D, ‖(2 * W.coeff ((j : ℕ) + 1) : ℂ)‖ * C j, min (min h₂ h₃) e₀,
    by positivity,
    Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (hC j), by positivity,
    fun h hh hlt ν hν s hs => ?_⟩
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨l2, l3⟩, l0⟩ := hlt
  have hs1 : ‖s‖ ≤ c * h := hs.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hh.le)
  have hs2 : ‖s‖ ≤ e₀ := by
    have h1 := hs.trans (mul_le_mul_of_nonneg_right (min_le_right c 1) hh.le)
    linarith
  choose d hd hdb using fun j : Fin D => hcos j h hh (l3.trans_le (hhle j)) ν hν s
    (hs1.trans (mul_le_mul_of_nonneg_right (hcle j) hh.le))
  -- the total derivative
  obtain ⟨L, hL⟩ : ∃ L, L = fderiv ℂ (fun c : Fin D → ℂ => PsiV V s (ν, 1 / h) c) 0 := ⟨_, rfl⟩
  have hdir : ∀ v : Fin D → ℂ, HasDerivAt (fun z : ℂ => PsiV V s (ν, 1 / h) (z • v)) (L v) 0 := by
    intro v
    have h1 := (hΨ h hh l2 ν s hs2).hasFDerivAt
    rw [← hL] at h1
    have h2 : HasDerivAt (fun z : ℂ => z • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const v
    exact HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) h1 h2 (by simp)
  -- the harmonics
  have hej : ∀ j : Fin D, L (Pi.single j (1 / 2 : ℂ)) = d j := by
    intro j
    have hm : (TrigPoly.cos ((j : ℕ) + 1)).MeanZero := by
      change (if (0 : ℤ) = (((j : ℕ) + 1 : ℕ) : ℤ) then (1 / 2 : ℝ) else 0)
        + (if (0 : ℤ) = -(((j : ℕ) + 1 : ℕ) : ℤ) then 1 / 2 else 0) = 0
      rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
    have hdj : ∀ n : ℤ, (D : ℤ) < |n| → (TrigPoly.cos ((j : ℕ) + 1)).coeff n = 0 := fun n hn =>
      (TrigPoly.cos ((j : ℕ) + 1)).coeff_eq_zero n (lt_of_le_of_lt (by
        change (((j : ℕ) + 1 : ℕ) : ℤ) ≤ D
        have := j.isLt
        omega) hn)
    have ev : (fun i : Fin D => ((TrigPoly.cos ((j : ℕ) + 1)).coeff (i + 1) : ℂ))
        = Pi.single j (1 / 2 : ℂ) := by
      funext i
      change (((if ((i : ℤ) + 1) = (((j : ℕ) + 1 : ℕ) : ℤ) then (1 / 2 : ℝ) else 0)
        + (if ((i : ℤ) + 1) = -(((j : ℕ) + 1 : ℕ) : ℤ) then 1 / 2 else 0) : ℝ) : ℂ) = _
      rw [ite_eq_right (by omega : ¬((i : ℤ) + 1) = -(((j : ℕ) + 1 : ℕ) : ℤ)), add_zero]
      rcases eq_or_ne i j with rfl | hij
      · rw [Pi.single_eq_same, ite_eq_left (by omega)]
        norm_num
      · rw [Pi.single_eq_of_ne hij, ite_eq_right (fun h => hij (Fin.ext (by omega))),
          Complex.ofReal_zero]
    have h1 := hdir (Pi.single j (1 / 2 : ℂ))
    rw [← ev] at h1 ⊢
    simp only [PsiV_poly hm hdj V s _ (ν, 1 / h)] at h1
    exact h1.unique (hd j)
  obtain ⟨v, hv⟩ : ∃ v : Fin D → ℂ, v = fun j : Fin D => (W.coeff (j + 1) : ℂ) := ⟨_, rfl⟩
  have hsum : L v = ∑ j : Fin D, 2 * (W.coeff ((j : ℕ) + 1) : ℂ) * d j := by
    have h1 : v = ∑ j : Fin D, (2 * (W.coeff ((j : ℕ) + 1) : ℂ)) • Pi.single j (1 / 2 : ℂ) := by
      funext i
      rw [Finset.sum_apply, Finset.sum_eq_single i (fun j _ hj => by
        rw [Pi.smul_apply, Pi.single_eq_of_ne hj.symm, smul_zero]) fun h =>
        absurd (Finset.mem_univ i) h, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, hv]
      ring
    rw [h1, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, hej, smul_eq_mul]
  have hW' := hdir v
  rw [hv] at hW'
  simp only [PsiV_poly hW hdeg V s _ (ν, 1 / h)] at hW'
  rw [← hv] at hW'
  refine ⟨_, hW', ?_⟩
  -- the estimate
  obtain ⟨X, hX⟩ : ∃ X, X = (gA (ν, 1 / h) (0, 1) 0 + gA (ν, 1 / h) (0, -1) 0)
    * cexp (aSing * (s * V.f0) / (2 * h)) := ⟨_, rfl⟩
  rw [← hX] at hdb ⊢
  have hone : 2 * (W.coeff 1 : ℂ) * X = ∑ j : Fin D, 2 * (W.coeff ((j : ℕ) + 1) : ℂ)
      * (if (j : ℕ) + 1 = 1 then X else 0) := by
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin D, (j₀ : ℕ) = 0 := ⟨⟨0, by omega⟩, rfl⟩
    rw [Finset.sum_eq_single j₀ (fun j _ hj => by
      rw [ite_eq_right (fun h => hj (Fin.ext (by omega))), mul_zero]) fun h =>
      absurd (Finset.mem_univ j₀) h, ite_eq_left (by omega), hj₀]
    simp
  rw [hsum, hone, ← Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← mul_add, norm_mul, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((hdb j).trans (le_of_eq (mul_assoc _ _ _))) (norm_nonneg _)

end Two

end Separatrix.Dynamics
