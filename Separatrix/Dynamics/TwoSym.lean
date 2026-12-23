module

public import Separatrix.Dynamics.TwoSol

/-!
# Symmetries of the solution with two angles: the support of the modes and the period

The problem with the weak term. The iterations that define the modes `W_k`, `T₁,k`
preserve the support of the profile `c` and are compatible with the change `θ ↦ Nθ`:

* `WT_support`: if `c_k = 0` outside a set of indices closed in the sense
  `l ∈ P, k - l ∈ P ⇒ k ∈ P`, then `W_k = T₁,k = 0` outside `P` (used for functions independent of
  the slow angle, `P = {k₁ = 0}`, and for the period `2π/N`, `P = {N ∣ k₂}`).
* `WT_rescale`: if `c_k = 0` unless `N ∣ k₂`, then the modes with the index `(k₁, Nm)` for the
  frequencies `(ω₁, ω₂)` are the modes with the index `(k₁, m)` for the profile `c_{(k₁, Nm)}` and
  the frequencies `(ω₁, Nω₂)`.
* `TF_rescale`: `T(u, x, θ) = T'(u, x, Nθ)`, where `T'` is the solution for the profile
  `c_{(k₁, Nm)}` and the frequencies `(ω₁, Nω₂)`: the problem with the period `2π/N` and the
  parameter `h` is the problem with the period `2π` and the parameter `h/N`. This reduces the bound
  of Lemma 7.3 for a period `2π/N` to the case `N = 1`.
* `scaleM`, `scaleF`, `TF_scaleMf`: the same for the profile `zM(θ) + τ f(x, θ)`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel

namespace Two

theorem Glam_zero (lam : ℝ) (u : ℂ) : Glam lam (fun _ => 0) u = 0 := Gray_zero_fun _ _ u

theorem Blam_zero (lam : ℝ) (u : ℂ) : Blam lam (fun _ => 0) u = 0 := by
  unfold Blam
  rw [Glam_zero]
  simp

theorem AC_zero : AC 0 = fun _ => 0 := by
  funext u
  unfold AC
  simp

/-! ## The support -/

theorem itT_support {P : ℤ × ℤ → Prop} (hP : ∀ k l, P l → P (k - l) → P k) {c : ℤ × ℤ → ℂ}
    {ω : ℝ × ℝ} (hc : ∀ k, ¬P k → c k = 0) (q : ℂ → ℂ) (n : ℕ) :
    ∀ k, ¬P k → ∀ u, itT (fun k => Blam (lamK ω k)) q (w0T c ω) n k u = 0 := by
  induction n with
  | zero => intro k _ u; rfl
  | succ n ih =>
    intro k hk u
    change TT (fun k => Blam (lamK ω k)) q (w0T c ω)
      (itT (fun k => Blam (lamK ω k)) q (w0T c ω) n) k u = 0
    unfold TT
    have h1 : w0T c ω k u = 0 := by
      unfold w0T
      rw [hc k hk, AC_zero, Blam_zero]
    have h2 : bil q (itT (fun k => Blam (lamK ω k)) q (w0T c ω) n)
        (itT (fun k => Blam (lamK ω k)) q (w0T c ω) n) k = fun _ => 0 := by
      funext v
      unfold bil
      have h3 : ∀ l, itT (fun k => Blam (lamK ω k)) q (w0T c ω) n l v
          * itT (fun k => Blam (lamK ω k)) q (w0T c ω) n (k - l) v = 0 := by
        intro l
        by_cases hl : P l
        · rw [ih (k - l) (fun h => hk (hP k l hl h)) v, mul_zero]
        · rw [ih l hl v, zero_mul]
      simp only [h3, tsum_zero, mul_zero]
    rw [h1, h2]
    change 0 - Blam (lamK ω k) (fun _ => 0) u = 0
    rw [Blam_zero, sub_zero]

/-- **The support of the modes**: if `c` vanishes outside `P`, so do `W` and `T₁`. -/
theorem WT_support {P : ℤ × ℤ → Prop} (hP : ∀ k l, P l → P (k - l) → P k) {c : ℤ × ℤ → ℂ}
    {ω : ℝ × ℝ} (hc : ∀ k, ¬P k → c k = 0) :
    ∀ k, ¬P k → ∀ u, WT c ω k u = 0 ∧ T1T c ω k u = 0 := by
  have hW : ∀ k, ¬P k → ∀ u, WT c ω k u = 0 := by
    intro k hk u
    have e : (fun n => itT (fun k => Blam (lamK ω k)) (fun v => (2 * psi0 v ^ 2)⁻¹) (w0T c ω) n
        k u) = fun _ => 0 := funext fun n => itT_support hP hc _ n k hk u
    unfold WT fixT
    rw [e]
    exact tendsto_const_nhds.limUnder_eq
  intro k hk u
  refine ⟨hW k hk u, ?_⟩
  have hN : NT c ω k = fun _ => 0 := by
    funext v
    unfold NT
    have h3 : ∀ l, WT c ω l v * WT c ω (k - l) v = 0 := by
      intro l
      by_cases hl : P l
      · rw [hW (k - l) (fun h => hk (hP k l hl h)) v, mul_zero]
      · rw [hW l hl v, zero_mul]
    simp only [h3, tsum_zero, zero_div]
  unfold T1T
  rw [hc k hk, hN, AC_zero, Glam_zero, sub_zero]

/-! ## The change `θ ↦ Nθ` -/

/-- `(k₁, m) ↦ (k₁, Nm)`. -/
def mulN (N : ℤ) (k : ℤ × ℤ) : ℤ × ℤ := (k.1, N * k.2)

theorem mulN_injective {N : ℤ} (hN : N ≠ 0) : Function.Injective (mulN N) := by
  intro k l h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [mulN] at h1 h2
  exact Prod.ext h1 (mul_left_cancel₀ hN h2)

theorem mulN_sub (N : ℤ) (k l : ℤ × ℤ) : mulN N k - mulN N l = mulN N (k - l) := by
  unfold mulN
  ext
  · simp
  · simp only [Prod.snd_sub]
    ring

theorem mem_range_mulN {N : ℤ} {k : ℤ × ℤ} (h : N ∣ k.2) : k ∈ Set.range (mulN N) := by
  obtain ⟨m, hm⟩ := h
  exact ⟨(k.1, m), by unfold mulN; rw [← hm]⟩

/-- The convolution of families supported on `N ∣ k₂`. -/
theorem tsum_conv_mulN {N : ℤ} (hN : N ≠ 0) {w : ℤ × ℤ → ℂ} (hw : ∀ k, ¬N ∣ k.2 → w k = 0)
    (k : ℤ × ℤ) : ∑' l, w l * w (mulN N k - l) = ∑' l, w (mulN N l) * w (mulN N (k - l)) := by
  have h1 := (mulN_injective hN).tsum_eq (f := fun l => w l * w (mulN N k - l)) (by
    intro l hl
    apply mem_range_mulN
    by_contra hc
    exact hl (by simp only [hw l hc, zero_mul]))
  rw [← h1]
  refine tsum_congr fun l => ?_
  rw [mulN_sub]

theorem dvd_closed (N : ℤ) : ∀ k l : ℤ × ℤ, N ∣ l.2 → N ∣ (k - l).2 → N ∣ k.2 := by
  intro k l h1 h2
  have h3 := dvd_add h2 h1
  rwa [Prod.snd_sub, sub_add_cancel] at h3

theorem lamK_mulN (ω : ℝ × ℝ) (N : ℤ) (k : ℤ × ℤ) :
    lamK ω (mulN N k) = lamK (ω.1, N * ω.2) k := by
  unfold lamK mulN
  push_cast
  ring

/-- **The modes after the change `θ ↦ Nθ`.** -/
theorem WT_rescale {N : ℤ} (hN : N ≠ 0) {c c' : ℤ × ℤ → ℂ} {ω : ℝ × ℝ}
    (hc : ∀ k, ¬N ∣ k.2 → c k = 0) (hc' : ∀ k, c' k = c (mulN N k)) (k : ℤ × ℤ) (u : ℂ) :
    WT c ω (mulN N k) u = WT c' (ω.1, N * ω.2) k u ∧
      T1T c ω (mulN N k) u = T1T c' (ω.1, N * ω.2) k u := by
  have hit : ∀ (q : ℂ → ℂ) (n : ℕ) (k : ℤ × ℤ) (u : ℂ),
      itT (fun k => Blam (lamK ω k)) q (w0T c ω) n (mulN N k) u
        = itT (fun k => Blam (lamK (ω.1, N * ω.2) k)) q (w0T c' (ω.1, N * ω.2)) n k u := by
    intro q n
    induction n with
    | zero => intro k u; rfl
    | succ n ih =>
      intro k u
      change TT (fun k => Blam (lamK ω k)) q (w0T c ω)
          (itT (fun k => Blam (lamK ω k)) q (w0T c ω) n) (mulN N k) u
        = TT (fun k => Blam (lamK (ω.1, N * ω.2) k)) q (w0T c' (ω.1, N * ω.2))
          (itT (fun k => Blam (lamK (ω.1, N * ω.2) k)) q (w0T c' (ω.1, N * ω.2)) n) k u
      unfold TT
      have h1 : w0T c ω (mulN N k) u = w0T c' (ω.1, N * ω.2) k u := by
        unfold w0T
        rw [lamK_mulN, hc' k]
      have h2 : bil q (itT (fun k => Blam (lamK ω k)) q (w0T c ω) n)
          (itT (fun k => Blam (lamK ω k)) q (w0T c ω) n) (mulN N k)
          = bil q (itT (fun k => Blam (lamK (ω.1, N * ω.2) k)) q (w0T c' (ω.1, N * ω.2)) n)
            (itT (fun k => Blam (lamK (ω.1, N * ω.2) k)) q (w0T c' (ω.1, N * ω.2)) n) k := by
        funext v
        unfold bil
        rw [tsum_conv_mulN hN (w := fun l => itT (fun k => Blam (lamK ω k)) q (w0T c ω) n l v)
          (fun l hl => itT_support (P := fun k => N ∣ k.2) (dvd_closed N) hc q n l hl v)]
        congr 1
        exact tsum_congr fun l => by rw [ih l v, ih (k - l) v]
      rw [h1, h2]
      change _ - Blam (lamK ω (mulN N k)) _ u = _ - Blam (lamK (ω.1, N * ω.2) k) _ u
      rw [lamK_mulN]
  have hW : ∀ (k : ℤ × ℤ) (u : ℂ), WT c ω (mulN N k) u = WT c' (ω.1, N * ω.2) k u := by
    intro k u
    have e : (fun n => itT (fun k => Blam (lamK ω k)) (fun v => (2 * psi0 v ^ 2)⁻¹) (w0T c ω) n
        (mulN N k) u) = fun n => itT (fun k => Blam (lamK (ω.1, N * ω.2) k))
          (fun v => (2 * psi0 v ^ 2)⁻¹) (w0T c' (ω.1, N * ω.2)) n k u := funext fun n => hit _ n k u
    unfold WT fixT
    rw [e]
  refine ⟨hW k u, ?_⟩
  have hN' : NT c ω (mulN N k) = NT c' (ω.1, N * ω.2) k := by
    funext v
    unfold NT
    rw [tsum_conv_mulN hN (w := fun l => WT c ω l v)
      (fun l hl => (WT_support (P := fun k => N ∣ k.2) (dvd_closed N) hc l hl v).1)]
    congr 1
    exact tsum_congr fun l => by rw [hW l v, hW (k - l) v]
  unfold T1T
  rw [lamK_mulN, hc' k, hN']

theorem eK_mulN (N : ℤ) (k : ℤ × ℤ) (x θ : ℂ) : eK (mulN N k) (x, θ) = eK k (x, N * θ) := by
  unfold eK mulN
  congr 1
  push_cast
  ring

/-- **The solution after the change `θ ↦ Nθ`**: `T(u, x, θ) = T'(u, x, Nθ)`. -/
theorem TF_rescale {N : ℤ} (hN : N ≠ 0) {c c' : ℤ × ℤ → ℂ} {ω : ℝ × ℝ}
    (hc : ∀ k, ¬N ∣ k.2 → c k = 0) (hc' : ∀ k, c' k = c (mulN N k)) (u x θ : ℂ) :
    TF c ω (u, x, θ) = TF c' (ω.1, N * ω.2) (u, x, N * θ) := by
  unfold TF
  congr 1
  have h1 := (mulN_injective hN).tsum_eq (f := fun k => T1T c ω k u * eK k (x, θ)) (by
    intro k hk
    apply mem_range_mulN
    by_contra hcon
    exact hk (by
      simp only [(WT_support (P := fun k => N ∣ k.2) (dvd_closed N) hc k hcon u).2, zero_mul]))
  rw [← h1]
  refine tsum_congr fun k => ?_
  rw [(WT_rescale hN hc hc' k u).2, eK_mulN]

/-- `M'(θ) = Σ_m M̂_{Nm} e^{imθ}`: `M(θ) = M'(Nθ)` if `M` has the period `2π/N`. -/
def scaleM (M : TrigPoly) (N : ℕ) (hN : 0 < N) : TrigPoly where
  coeff m := M.coeff (N * m)
  deg := M.deg
  coeff_neg m := by rw [mul_neg, M.coeff_neg]
  coeff_eq_zero m hm := by
    apply M.coeff_eq_zero
    refine lt_of_lt_of_le hm ?_
    rw [abs_mul]
    have h1 : (1 : ℤ) ≤ |(N : ℤ)| := by
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast hN
    exact le_mul_of_one_le_left (abs_nonneg m) h1

/-- `f'(x, θ) = Σ f̂_{j, Nm} e^{i(jx + mθ)}`. -/
def scaleF (f : TrigPoly2) (N : ℕ) (hN : 0 < N) : TrigPoly2 where
  coeff k := f.coeff (k.1, N * k.2)
  deg := f.deg
  coeff_neg k := by
    have := f.coeff_neg (k.1, N * k.2)
    simpa using this
  coeff_eq_zero k hk := by
    apply f.coeff_eq_zero
    rcases hk with h | h
    · exact Or.inl h
    · right
      refine lt_of_lt_of_le h ?_
      change |k.2| ≤ |(N : ℤ) * k.2|
      rw [abs_mul]
      have h1 : (1 : ℤ) ≤ |(N : ℤ)| := by
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast hN
      exact le_mul_of_one_le_left (abs_nonneg _) h1

/-- **The problem with the period `2π/N` in the fast angle and the parameter `h`** is the problem
with the profile `zM' + τf'` and the parameter `h/N`. -/
theorem TF_scaleMf {M : TrigPoly} {f : TrigPoly2} {N : ℕ} (hN : 0 < N)
    (hM : ∀ k : ℤ, ¬(N : ℤ) ∣ k → M.coeff k = 0)
    (hf : ∀ k : ℤ × ℤ, ¬(N : ℤ) ∣ k.2 → f.coeff k = 0) (z τ : ℂ) (ν h : ℝ) (u x θ : ℂ) :
    TF (cMf M f z τ) (ν, 1 / h) (u, x, θ)
      = TF (cMf (scaleM M N hN) (scaleF f N hN) z τ) (ν, 1 / (h / N)) (u, x, N * θ) := by
  have hN0 : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  have h1 := TF_rescale hN0 (c := cMf M f z τ)
    (c' := cMf (scaleM M N hN) (scaleF f N hN) z τ) (ω := (ν, 1 / h)) (fun k hk => by
      unfold cMf
      rw [hf k hk, hM k.2 hk]
      simp) (fun k => rfl) u x θ
  rw [h1]
  have e : ((N : ℤ) : ℝ) * (1 / h) = 1 / (h / N) := by
    rw [one_div_div]
    push_cast
    ring
  simp only [e]
  push_cast
  rfl

end Two

end Separatrix.Dynamics
