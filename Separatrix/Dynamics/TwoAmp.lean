module

public import Separatrix.Dynamics.TwoProp21
public import Separatrix.Dynamics.TwoGraph

/-!
# The solution for a general even weak profile

Section 10.2. The construction of `TwoSol`, `TwoBound`, `TwoReal` for the profile
`zM(θ) + Σ_k v_k e^{ik·α}` with an arbitrary complex weak part `v`, uniformly in all `v` with
`|v_k| ≤ r b_k` for a fixed summable majorant `b`. It is used for two independent weak amplitudes.

* `Kc`: `K = 1 + Σ_k c_k e^{ik·α}`; `Kc_neg`; `ProfBd M R₀ b r c`: `|c_k| ≤ R₀|M̂_k| + r b_k`.
* `exists_gen_sol`: the solution on `D^loc ∪ D^out` with bounds uniform in `c`, and its holomorphy
  in a parameter; `exists_gen_real`: the solution near the real labels.
* `det_bound_v`: **Lemma 7.3 with `N = 1`** uniformly in the weak profile.
* `exists_gen_small`: the solution is a `SmallSol`, so the trajectories and the actions are those of
  `Dynamics/TwoTraj.lean`, `Dynamics/TwoAction.lean`.
* `gen_entries`: the entries of `∂²_α 𝒟(0, 0)` for a holomorphic family of profiles;
  `hes_zero_of_fst`: `D₁₁ = D₁₂ = 0` if the profile does not depend on `α₁`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

namespace Two

/-- `K(α) = 1 + Σ_k c_k e^{ik·α}`. -/
def Kc (c : ℤ × ℤ → ℂ) (α : ℂ × ℂ) : ℂ := 1 + ∑' k, c k * eK k α

theorem Kc_neg {c : ℤ × ℤ → ℂ} (hc : ∀ k, c (-k) = c k) (α : ℂ × ℂ) : Kc c (-α) = Kc c α := by
  unfold Kc
  congr 1
  rw [← (Equiv.neg (ℤ × ℤ)).tsum_eq (fun k => c k * eK k (-α))]
  refine tsum_congr fun k => ?_
  simp only [Equiv.neg_apply, eK_neg, hc]

/-- The profile `c` is dominated by `R₀|M̂|` on the harmonics of the fast angle plus `r b`. -/
def ProfBd (M : TrigPoly) (R₀ : ℝ) (b : ℤ × ℤ → ℝ) (r : ℝ) (c : ℤ × ℤ → ℂ) : Prop :=
  ∀ k, ‖c k‖ ≤ aM M R₀ k + r * b k

section

variable {M : TrigPoly} {b : ℤ × ℤ → ℝ} {R₀ : ℝ}

/-- **The solution for a general profile**, uniformly in the weak part. -/
theorem exists_gen_sol (hM : M.MeanZero) (hb0 : ∀ k, 0 ≤ b k)
    (hbs : Summable fun k => wtS 1 k * b k) (hR₀ : 0 ≤ R₀) :
    ∃ K₀ C : ℝ, 1 ≤ K₀ ∧ 0 < C ∧ ∀ κ h r : ℝ, 0 < h → h ≤ 1 → 0 < κ * h → κ * h ≤ 1 → 0 ≤ r →
      K₀ * (h + r) ≤ κ * h → ∀ ν : ℝ, ∃ S S' : ℤ × ℤ → ℝ,
        nrmS 1 S ≤ C * (h + r) ∧ nrmS 1 S' ≤ C ∧
        (∀ c : ℤ × ℤ → ℂ, ProfBd M R₀ b r c →
          Modes c (ν, 1 / h) (Dloc 1 ∪ Dout 2 κ h) 1 S S' ∧
          IsSol (Kc c) (ν, 1 / h) (Dloc 1 ∪ Dout 2 κ h) 1 (nrmS 1 S) (nrmS 1 S')
            (TF c (ν, 1 / h)) ∧
          ∀ p ∈ (Dloc 1 ∪ Dout 2 κ h) ×ˢ polyStrip 1,
            dirD (1, 0, 0) (TF c (ν, 1 / h)) p = wF c (ν, 1 / h) p) ∧
        ∀ Z : Set ℂ, IsOpen Z → ∀ c : ℂ → ℤ × ℤ → ℂ, (∀ ζ ∈ Z, ProfBd M R₀ b r (c ζ)) →
          (∀ k, DifferentiableOn ℂ (fun ζ => c ζ k) Z) →
          ∀ k, ∀ u ∈ Dloc 1 ∪ Dout 2 κ h,
            DifferentiableOn ℂ (fun ζ => WT (c ζ) (ν, 1 / h) k u) Z ∧
              DifferentiableOn ℂ (fun ζ => T1T (c ζ) (ν, 1 / h) k u) Z := by
  obtain ⟨K, C, hK, hC, hmain⟩ := two_modes one_pos one_lt_two
  obtain ⟨M₁, -, hmbd⟩ := mWeight_bounded_D one_pos one_lt_two
  obtain ⟨C₃, -, hm3⟩ := weight_m3 one_pos one_lt_two
  obtain ⟨A, hA⟩ : ∃ A, A = nrmS 1 (aM M R₀) := ⟨_, rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = nrmS 1 b := ⟨_, rfl⟩
  have ha0 : ∀ k, 0 ≤ aM M R₀ k := fun k => by
    unfold aM
    split_ifs
    · positivity
    · exact le_rfl
  have hA0 : 0 ≤ A := hA ▸ nrmS_nonneg ha0
  have hΦ0 : 0 ≤ Φ := hΦ ▸ nrmS_nonneg hb0
  have hbn : ∀ r : ℝ, nrmS 1 (fun k => r * b k) = r * Φ := fun r => by rw [hΦ, nrmS_smul]
  refine ⟨max 1 (K * (A + Φ)), C * (A + Φ + 1), le_max_left _ _, by positivity, ?_⟩
  intro κ h r hh hh1 hκh hκh1 hr hsm ν
  have hr1 : r ≤ 1 := by
    have h1 : 1 * (h + r) ≤ max 1 (K * (A + Φ)) * (h + r) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    linarith
  have hX : h * nrmS 1 (aM M R₀) + nrmS 1 (fun k => r * b k) ≤ (A + Φ) * (h + r) := by
    rw [← hA, hbn]
    nlinarith [mul_nonneg hA0 hr, mul_nonneg hΦ0 hh.le]
  have hsm' : K * (h * nrmS 1 (aM M R₀) + nrmS 1 (fun k => r * b k)) ≤ κ * h := by
    calc K * (h * nrmS 1 (aM M R₀) + nrmS 1 (fun k => r * b k)) ≤ K * ((A + Φ) * (h + r)) :=
          mul_le_mul_of_nonneg_left hX hK.le
      _ = K * (A + Φ) * (h + r) := by ring
      _ ≤ max 1 (K * (A + Φ)) * (h + r) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ ≤ κ * h := hsm
  have hal : ∀ k, aM M R₀ k ≠ 0 → 1 ≤ |lamK (ν, 1 / h) k| * h := by
    intro k hk
    unfold aM at hk
    split_ifs at hk with h1
    · have h2 : k.2 ≠ 0 := fun h2 => hk (by
        rw [h2, show M.coeff 0 = 0 from hM, abs_zero, mul_zero])
      have h3 : (1 : ℝ) ≤ |(k.2 : ℝ)| := by
        have h4 : (1 : ℤ) ≤ |k.2| := Int.one_le_abs h2
        exact_mod_cast h4
      have e : |lamK (ν, 1 / h) k| * h = |(k.2 : ℝ)| := by
        unfold lamK
        simp only [h1, Int.cast_zero, zero_mul, zero_add]
        rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / h)]
        field_simp
      rw [e]
      exact h3
    · exact absurd rfl hk
  have hbs' : Summable fun k => wtS 1 k * (r * b k) :=
    (hbs.mul_left r).congr fun k => by ring
  have haS := summable_aM M R₀ 1
  obtain ⟨S, S', hS0, hS'0, hSs, hS's, hnS, hnS', hone, hpar⟩ := hmain κ h 1 hh hh1 hκh hκh1
    zero_le_one (ν, 1 / h) (aM M R₀) (fun k => r * b k) ha0 (fun k => mul_nonneg hr (hb0 k)) hal
    haS hbs' hsm'
  refine ⟨S, S', ?_, ?_, fun c hc => ?_, fun Z hZ c hc hcd k u hu => hpar Z hZ c hc hcd k u hu⟩
  · refine hnS.trans ?_
    calc C * (h * nrmS 1 (aM M R₀) + nrmS 1 (fun k => r * b k)) ≤ C * ((A + Φ) * (h + r)) :=
          mul_le_mul_of_nonneg_left hX hC.le
      _ ≤ C * ((A + Φ + 1) * (h + r)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hC.le
      _ = C * (A + Φ + 1) * (h + r) := by ring
  · refine hnS'.trans ?_
    rw [← hA, hbn]
    have : r * Φ ≤ Φ := mul_le_of_le_one_left hΦ0 hr1
    exact mul_le_mul_of_nonneg_left (by linarith) hC.le
  · obtain ⟨h1, h2, h3, h4⟩ := hone c hc
    have H : Modes c (ν, 1 / h) (Dloc 1 ∪ Dout 2 κ h) 1 S S' :=
      ⟨hS0, hS'0, hSs, hS's, h1, h2, h3, h4⟩
    have hcs : Summable fun k => wtS 1 k * ‖c k‖ := by
      refine Summable.of_nonneg_of_le (fun k => mul_nonneg (wtS_pos 1 k).le (norm_nonneg _))
        (fun k => mul_le_mul_of_nonneg_left (hc k) (wtS_pos 1 k).le)
        ((haS.add hbs').congr fun k => ?_)
      ring
    have h5 := H.isSol isOpen_D (hmbd κ h hκh)
      (fun u hu => cosh_ne_zero_of_D zero_le_one hκh.le hu) (Ct := C₃ / (κ * h)) (fun u hu => by
        have := hm3 κ h hκh hκh1 u hu
        linarith) hcs
    exact ⟨H, h5.1, h5.2⟩

/-- **The solution near the real labels for a general profile.** -/
theorem exists_gen_real (hM : M.MeanZero) (hb0 : ∀ k, 0 ≤ b k)
    (hbs : Summable fun k => wtS 1 k * b k) (hR₀ : 0 ≤ R₀) :
    ∃ e₂ h₁ C : ℝ, 0 < e₂ ∧ 0 < h₁ ∧ 0 < C ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ ν : ℝ,
      ∃ S S' : ℤ × ℤ → ℝ, nrmS 1 S ≤ C ∧ nrmS 1 S' ≤ C ∧
        (∀ c : ℤ × ℤ → ℂ, ProfBd M R₀ b e₂ c →
          Modes c (ν, 1 / h) Dreal 1 S S' ∧
          IsSol (Kc c) (ν, 1 / h) Dreal 1 (nrmS 1 S) (nrmS 1 S') (TF c (ν, 1 / h)) ∧
          ∀ p ∈ Dreal ×ˢ polyStrip 1,
            dirD (1, 0, 0) (TF c (ν, 1 / h)) p = wF c (ν, 1 / h) p) ∧
        ∀ Z : Set ℂ, IsOpen Z → ∀ c : ℂ → ℤ × ℤ → ℂ, (∀ ζ ∈ Z, ProfBd M R₀ b e₂ (c ζ)) →
          (∀ k, DifferentiableOn ℂ (fun ζ => c ζ k) Z) →
          ∀ k, ∀ u ∈ Dreal, DifferentiableOn ℂ (fun ζ => WT (c ζ) (ν, 1 / h) k u) Z ∧
            DifferentiableOn ℂ (fun ζ => T1T (c ζ) (ν, 1 / h) k u) Z := by
  obtain ⟨K₀, C, hK₀, hC, hsol⟩ := exists_gen_sol hM hb0 hbs hR₀
  have hK0 : 0 < K₀ := by linarith
  refine ⟨1 / (8 * K₀), 1 / (8 * K₀), C, by positivity, by positivity, hC, ?_⟩
  intro h hh hlt ν
  have hs : K₀ * h ≤ 1 / 8 := by
    have := hlt.le
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hh1 : h ≤ 1 := by nlinarith
  have e : 1 / (4 * h) * h = 1 / 4 := by field_simp
  obtain ⟨S, S', hnS, hnS', hone, hpar⟩ := hsol (1 / (4 * h)) h (1 / (8 * K₀)) hh hh1
    (by rw [e]; norm_num) (by rw [e]; norm_num) (by positivity) (by
      rw [e, mul_add]
      have : K₀ * (1 / (8 * K₀)) = 1 / 8 := by field_simp
      linarith) ν
  rw [Dreal_eq hh.ne'] at hone hpar
  have h2 : h + 1 / (8 * K₀) ≤ 1 := by
    have h3 : 1 / (8 * K₀) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    nlinarith
  refine ⟨S, S', hnS.trans ?_, hnS', hone, hpar⟩
  calc C * (h + 1 / (8 * K₀)) ≤ C * 1 := mul_le_mul_of_nonneg_left h2 hC.le
    _ = C := mul_one C

/-- **Lemma 7.3 with `N = 1`, uniformly in the weak profile**: for a profile
`c = c₀ + τ v` with `c₀` depending only on the fast angle, `|c₀| ≤ R₀|M̂|`, `|v_k| ≤ b_k`, `v` and
`c₀` even, and `|τ| ≤ A h²`. -/
theorem det_bound_v (hM : M.MeanZero) (hb0 : ∀ k, 0 ≤ b k)
    (hbs : Summable fun k => wtS 1 k * b k) (hR₀ : 0 ≤ R₀) {ν₀ A : ℝ} (hA : 0 ≤ A) :
    ∃ C h₁ : ℝ, 0 ≤ C ∧ 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ ν : ℝ, |ν| ≤ ν₀ * h →
      ∀ c₀ v : ℤ × ℤ → ℂ, (∀ k, ‖c₀ k‖ ≤ aM M R₀ k) → (∀ k, ‖v k‖ ≤ b k) →
        (∀ k, c₀ (-k) = c₀ k) → (∀ k, v (-k) = v k) → ∀ τ : ℂ, ‖τ‖ ≤ A * h ^ 2 →
          ‖(hessM (Dsym (TF (fun k => c₀ k + τ * v k) (ν, 1 / h)) 0) 0).det‖
            ≤ C / h ^ 2 * Real.exp (-(aSing / h)) := by
  obtain ⟨K₀, C, hK₀, hC, hsol⟩ := exists_gen_sol hM hb0 hbs hR₀
  obtain ⟨C', h₁, hC', hh₁, hb⟩ := det_bound_gen (ν₀ := ν₀) hK₀ hC hA
  obtain ⟨h₂, hh₂, hsmall⟩ := exists_threshold ((eventually_mul_le 1 one_pos).and
    (eventually_mul_le (2 * K₀) one_pos))
  refine ⟨C', min h₁ h₂, hC', lt_min hh₁ hh₂, fun h hh hlt ν hν c₀ v hc₀ hv hce hve τ hτ => ?_⟩
  obtain ⟨hh1, hκh1⟩ := hsmall h hh (hlt.trans_le (min_le_right _ _))
  have hκh : 0 < 2 * K₀ * h := by positivity
  have hzero : ∀ k, aM M R₀ k = 0 → c₀ k = 0 := fun k hk => by
    have := hc₀ k
    rw [hk] at this
    exact norm_le_zero_iff.mp this
  have hprof : ∀ (τ : ℂ) (r : ℝ), ‖τ‖ ≤ r → ProfBd M R₀ b r (fun k => c₀ k + τ * v k) := by
    intro τ r hτ k
    refine (norm_add_le _ _).trans (add_le_add (hc₀ k) ?_)
    rw [norm_mul]
    exact mul_le_mul hτ (hv k) (norm_nonneg _) ((norm_nonneg _).trans hτ)
  refine hb h hh (hlt.trans_le (min_le_left _ _)) ν hν (fun τ k => c₀ k + τ * v k)
    (fun τ => Kc fun k => c₀ k + τ * v k) ⟨?_, fun k hk => ?_,
      fun τ α => Kc_neg (fun k => by simp only [hce, hve]) α, ?_, ?_⟩ τ hτ
  · have h1 : aM M R₀ 0 = 0 := by
      unfold aM
      have : M.coeff 0 = 0 := hM
      simp [this]
    simp [hzero 0 h1]
  · have h1 : aM M R₀ k = 0 := by
      unfold aM
      rw [ite_eq_right hk]
    simp [hzero k h1]
  · obtain ⟨S, S', hnS, hnS', hone, hpar⟩ := hsol (2 * K₀) h h hh (by linarith) hκh hκh1 hh.le
      (by linarith) ν
    refine ⟨S, S', hnS, hnS', fun τ hτ => hone _ (hprof τ h hτ), fun k u hu =>
      (hpar (ball 0 h) isOpen_ball (fun τ k => c₀ k + τ * v k)
        (fun τ hτ => hprof τ h (mem_ball_zero_iff.mp hτ).le)
        (fun k => (differentiableOn_id.mul_const _).const_add _) k u hu).1⟩
  · obtain ⟨S₀, S₀', hnS₀, -, hone₀, -⟩ := hsol (2 * K₀) h 0 hh (by linarith) hκh hκh1 le_rfl
      (by nlinarith) ν
    exact ⟨S₀, S₀', hnS₀, (hone₀ _ (hprof 0 0 (by rw [norm_zero]))).1⟩

/-! ## Small solutions -/

/-- **`E` is small on the whole domain for small `h` and a weak part of order `h`**, uniformly in
the profile. -/
theorem exists_gen_small (hM : M.MeanZero) (hb0 : ∀ k, 0 ≤ b k)
    (hbs : Summable fun k => wtS 1 k * b k) (hR₀ : 0 ≤ R₀) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ → ∀ ν : ℝ, ∀ c : ℤ × ℤ → ℂ, ProfBd M R₀ b h c →
      SmallSol (Kc c) (ν, 1 / h) (TF c (ν, 1 / h)) := by
  obtain ⟨K₀, C, hK₀, hC, hsol⟩ := exists_gen_sol hM hb0 hbs hR₀
  obtain ⟨C₃, hC₃, hm3⟩ := weight_m3 one_pos one_lt_two
  obtain ⟨h₁, hh₁, hsm⟩ := exists_threshold ((eventually_mul_le 1 one_pos).and
    ((eventually_mul_le (8 * K₀) one_pos).and (eventually_mul_le (80 * C₃ * C) one_pos)))
  refine ⟨h₁, hh₁, fun h hh hlt ν c hc => ?_⟩
  obtain ⟨s1, s2, s3⟩ := hsm h hh hlt
  have e : 1 / (4 * h) * h = 1 / 4 := by field_simp
  obtain ⟨S, S', hnS, -, hone, -⟩ := hsol (1 / (4 * h)) h h hh (by linarith)
    (by rw [e]; norm_num) (by rw [e]; norm_num) hh.le (by rw [e]; linarith) ν
  obtain ⟨-, hIs, -⟩ := hone c hc
  rw [Dreal_eq hh.ne'] at hIs
  refine ⟨⟨_, _, hIs⟩, fun p hp => (hIs.bound_w p hp).trans ?_⟩
  have hD : p.1 ∈ Dloc 1 ∪ Dout 2 (1 / (4 * 1)) 1 := by
    rw [Dreal_eq one_ne_zero]
    exact hp.1
  have h1 := hm3 (1 / (4 * 1)) 1 (by norm_num) (by norm_num) _ hD
  have h2 : C₃ / (1 / (4 * 1) * 1) = 4 * C₃ := by ring
  rw [h2] at h1
  unfold mWeight
  have h3 : (1 + ‖Complex.tanh p.1‖) * nrmS 1 S ≤ 1 / 10 := by
    calc (1 + ‖Complex.tanh p.1‖) * nrmS 1 S ≤ (1 + ‖Complex.tanh p.1‖) * (C * (h + h)) := by
          gcongr
      _ ≤ 4 * C₃ * (C * (h + h)) := by gcongr
      _ = 80 * C₃ * C * h / 10 := by ring
      _ ≤ 1 / 10 := by linarith
  calc ‖psi0 p.1‖ ^ 2 * (1 + ‖Complex.tanh p.1‖) * nrmS 1 S
      = ‖psi0 p.1‖ ^ 2 * ((1 + ‖Complex.tanh p.1‖) * nrmS 1 S) := by ring
    _ ≤ ‖psi0 p.1‖ ^ 2 * (1 / 10) := by gcongr
    _ = ‖psi0 p.1‖ ^ 2 / 10 := by ring

end

/-! ## The entries for a holomorphic family of profiles -/

/-- **The entries of `∂²_α 𝒟(0, 0)` are holomorphic in a parameter** and bounded by `64 C`. -/
theorem gen_entries {ω : ℝ × ℝ} {S S' : ℤ × ℤ → ℝ} {C : ℝ} (hnS' : nrmS 1 S' ≤ C) {Z : Set ℂ}
    (hZ : IsOpen Z) {c : ℂ → ℤ × ℤ → ℂ}
    (hone : ∀ ζ ∈ Z, Modes (c ζ) ω Dreal 1 S S' ∧
      IsSol (Kc (c ζ)) ω Dreal 1 (nrmS 1 S) (nrmS 1 S') (TF (c ζ) ω))
    (hpar : ∀ k, ∀ u ∈ Dreal, DifferentiableOn ℂ (fun ζ => T1T (c ζ) ω k u) Z) :
    DifferentiableOn ℂ (fun ζ => hes11 (Dsym (TF (c ζ) ω) 0)) Z ∧
      DifferentiableOn ℂ (fun ζ => hes12 (Dsym (TF (c ζ) ω) 0)) Z ∧
      DifferentiableOn ℂ (fun ζ => hes22 (Dsym (TF (c ζ) ω) 0)) Z ∧
      ∀ ζ ∈ Z, ‖hes11 (Dsym (TF (c ζ) ω) 0)‖ ≤ 64 * C ∧ ‖hes12 (Dsym (TF (c ζ) ω) 0)‖ ≤ 64 * C ∧
        ‖hes22 (Dsym (TF (c ζ) ω) 0)‖ ≤ 64 * C := by
  obtain ⟨G, hG⟩ : ∃ G : ℂ × ℂ × ℂ → ℂ, G = fun p => Dsym (TF (c p.1) ω) 0 p.2 := ⟨_, rfl⟩
  have h0D : (-(0 : ℂ)) ∈ Dreal := by
    rw [neg_zero]
    exact zero_mem_Dreal
  have hbd : ∀ p ∈ Z ×ˢ polyStrip 1, ‖G p‖ ≤ 8 * C := by
    intro p hp
    rw [hG]
    refine (norm_Dsym_zero_le (hone p.1 hp.1).2 zero_mem_Dreal hp.2).trans ?_
    linarith
  have hτ : ∀ α ∈ polyStrip 1, DifferentiableOn ℂ (fun ζ => TF (c ζ) ω (0, α)) Z := by
    intro α hα
    unfold TF
    refine (differentiableOn_const _).add ?_
    rcases Z.eq_empty_or_nonempty with he | ⟨ζ₀, hζ₀⟩
    · rw [he]
      exact differentiableOn_empty
    have hSs := (hone ζ₀ hζ₀).1.S's
    refine differentiableOn_tsum_of_summable_norm (u := fun k => mWeight 0 * (wtS 1 k * S' k))
      (hSs.mul_left _) (fun k => (hpar k 0 zero_mem_Dreal).mul_const _) hZ ?_
    intro k ζ hζ
    have H := (hone ζ hζ).1
    rw [norm_mul]
    calc _ ≤ (mWeight 0 * S' k) * wtS 1 k :=
          mul_le_mul (H.bT k 0 zero_mem_Dreal) (norm_eK_le hα k) (norm_nonneg _)
            ((norm_nonneg _).trans (H.bT k 0 zero_mem_Dreal))
      _ = _ := by ring
  have han : AnalyticOnNhd ℂ G (Z ×ˢ polyStrip 1) := by
    refine osgood3_of_bounded (M := 8 * C) (hZ.prod (isOpen_polyStrip 1)) hbd
      (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_)
    · have h1 := (hτ p.2 hp.2).differentiableAt (hZ.mem_nhds hp.1)
      have h2 := (hτ (-p.2) (neg_mem_polyStrip hp.2)).differentiableAt (hZ.mem_nhds hp.1)
      refine (h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun ζ => ?_)
      rw [hG]
      change Dsym (TF (c ζ) ω) 0 (p.2.1, p.2.2) = _
      unfold Dsym
      rw [neg_zero]
      rfl
    · have h1 := (Dsym_analyticAt (hone p.1 hp.1).2 zero_mem_Dreal h0D p.2 hp.2).differentiableAt
      rw [hG]
      exact (hasDerivAt_dir2_fst (x := p.2.1) (θ := p.2.2) h1).differentiableAt
    · have h1 := (Dsym_analyticAt (hone p.1 hp.1).2 zero_mem_Dreal h0D p.2 hp.2).differentiableAt
      rw [hG]
      exact (hasDerivAt_dir2_snd (x := p.2.1) (θ := p.2.2) h1).differentiableAt
  have h0 : ((0, 0) : ℂ × ℂ) ∈ polyStrip 1 := by simp [polyStrip]
  have key : ∀ v w : ℂ × ℂ × ℂ, DifferentiableOn ℂ
      (fun ζ : ℂ => dirD v (dirD w G) (ζ, 0, 0)) Z := by
    intro v w ζ hζ
    have h1 := analyticAt_dirD (analyticAt_dirD (han (ζ, 0, 0) ⟨hζ, h0⟩) w) v
    exact (AnalyticAt.comp (g := dirD v (dirD w G))
      (f := fun ζ : ℂ => ((ζ, 0, 0) : ℂ × ℂ × ℂ)) (x := ζ) h1
      (analyticAt_id.prod analyticAt_const)).differentiableAt.differentiableWithinAt
  have hpr := fun ζ (hζ : ζ ∈ Z) => hes_param (han (ζ, 0, 0) ⟨hζ, h0⟩)
  rw [hG] at hpr
  refine ⟨(key (0, 1, 0) (0, 1, 0)).congr fun ζ hζ => ?_,
    (key (0, 0, 1) (0, 1, 0)).congr fun ζ hζ => ?_,
    (key (0, 0, 1) (0, 0, 1)).congr fun ζ hζ => ?_, fun ζ hζ => ?_⟩
  · rw [hG]
    exact (hpr ζ hζ).1
  · rw [hG]
    exact (hpr ζ hζ).2.1
  · rw [hG]
    exact (hpr ζ hζ).2.2
  · have hmem : ∀ x θ : ℂ, ‖x‖ ≤ 1 / 2 → ‖θ‖ ≤ 1 / 2 → ((x, θ) : ℂ × ℂ) ∈ polyStrip 1 :=
      fun x θ hx hθ => ⟨lt_of_le_of_lt ((Complex.abs_im_le_norm x).trans hx) (by norm_num),
        lt_of_le_of_lt ((Complex.abs_im_le_norm θ).trans hθ) (by norm_num)⟩
    have hC0 : 0 ≤ C := by
      have := (norm_nonneg _).trans (hbd (ζ, 0, 0) ⟨hζ, h0⟩)
      linarith
    obtain ⟨b1, b2, b3⟩ := hessian_cauchy_bidisc (G := fun α => G (ζ, α)) (r := 1 / 2)
      (B := 8 * C) (by norm_num) (fun α hα => by
        have hα' : α ∈ polyStrip 1 := hmem α.1 α.2 (by simpa using hα.1) (by simpa using hα.2)
        exact AnalyticAt.comp (g := G) (f := fun α : ℂ × ℂ => ((ζ, α) : ℂ × ℂ × ℂ))
          (x := α) (han (ζ, α) ⟨hζ, hα'⟩) (analyticAt_const.prod analyticAt_id))
      (fun x θ hx hθ => hbd (ζ, x, θ) ⟨hζ, hmem x θ hx hθ⟩)
    have e1 : 2 * (8 * C) / (1 / 2 : ℝ) ^ 2 = 64 * C := by ring
    have e2 : 8 * C / (1 / 2 : ℝ) ^ 2 = 32 * C := by ring
    rw [e1, hG] at b1 b3
    rw [e2, hG] at b2
    exact ⟨b1, b2.trans (by linarith), b3⟩

/-- `hes₁₁ = hes₁₂ = 0` for a profile that does not depend on the slow angle. -/
theorem hes_zero_of_fst {c : ℤ × ℤ → ℂ} (hc : ∀ k : ℤ × ℤ, k.1 ≠ 0 → c k = 0) (ω : ℝ × ℝ) :
    hes11 (Dsym (TF c ω) 0) = 0 ∧ hes12 (Dsym (TF c ω) 0) = 0 := by
  have hsupp := WT_support (P := fun k : ℤ × ℤ => k.1 = 0) (fun k l h1 h2 => by
    have h3 : k.1 - l.1 = 0 := h2
    have h4 : l.1 = 0 := h1
    change k.1 = 0
    omega) (c := c) (ω := ω) (fun k hk => hc k hk)
  have hT : ∀ u x θ : ℂ, TF c ω (u, x, θ) = TF c ω (u, 0, θ) := by
    intro u x θ
    unfold TF
    congr 1
    refine tsum_congr fun k => ?_
    by_cases hk : k.1 = 0
    · congr 1
      unfold eK
      simp [hk]
    · rw [(hsupp k hk u).2, zero_mul, zero_mul]
  have e : ∀ x θ : ℂ, Dsym (TF c ω) 0 (x, θ) = Dsym (TF c ω) 0 (0, θ) := by
    intro x θ
    unfold Dsym
    rw [Prod.neg_mk, Prod.neg_mk, hT 0 x θ, hT (-0) (-x) (-θ), hT (-0) (-0) (-θ)]
  constructor
  · unfold hes11
    simp_rw [e _ 0]
    simp
  · unfold hes12
    simp_rw [fun θ x => e x θ]
    simp

end Two

end Separatrix.Dynamics
