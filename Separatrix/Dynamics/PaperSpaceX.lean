module

public import Separatrix.Dynamics.PaperAppendixA

/-!
# The space `X` of Appendix A is complete

Section A.7: "let `X` be the Banach space of functions `f` with coefficients `f_k` analytic on `D`
and `‖f‖ < ∞`". The proof of (E1) in this project does not use the completeness, since the
convergence of the iterations is proved with majorants; it is proved here for the record.

* `InX.sub`, `InX.add`, `InX.const_mul`, `normX_add_le`, `normX_const_mul`, `normX_eq_zero`: `X` is
  a normed space.
* `sum_iSup_le`: the supremum of a sum over independent points.
* `InX.exists_lim`: **`X` is complete**, `X_complete`: for the domain `D = D^loc ∪ D^out`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Laplace
open scoped Real

section

variable {D : Set ℂ} {σ : ℝ} {f g : ℤ → ℂ → ℂ}

/-- One term of the norm. -/
theorem InX.supQ_le (hf : InX D σ f) (k : ℤ) : wtS σ k * supQ D (f k) ≤ normX D σ f :=
  hf.summable.le_tsum k fun j _ => mul_nonneg (wtS_pos σ j).le (supQ_nonneg _ _)

theorem normX_nonneg (D : Set ℂ) (σ : ℝ) (f : ℤ → ℂ → ℂ) : 0 ≤ normX D σ f :=
  tsum_nonneg fun k => mul_nonneg (wtS_pos σ k).le (supQ_nonneg _ _)

/-- `X` is closed under addition, and `‖f + g‖ ≤ ‖f‖ + ‖g‖`. -/
theorem InX.add (hf : InX D σ f) (hg : InX D σ g) (hD : ∀ u ∈ D, Complex.cosh u ≠ 0) :
    InX D σ (fun k u => f k u + g k u) ∧
      normX D σ (fun k u => f k u + g k u) ≤ normX D σ f + normX D σ g := by
  have hs := hf.summable.add hg.summable
  have h : Dom D mWeight σ (fun k u => f k u + g k u) fun k => supQ D (f k) + supQ D (g k) := by
    refine ⟨fun k => add_nonneg (supQ_nonneg _ _) (supQ_nonneg _ _), ?_,
      fun k => (hf.holo k).add (hg.holo k), fun k u hu => ?_⟩
    · exact hs.congr fun k => by ring
    · refine (norm_add_le _ _).trans ?_
      rw [mul_add]
      exact add_le_add (hf.norm_le hD k hu) (hg.norm_le hD k hu)
  obtain ⟨h1, h2⟩ := inX_of_dom h hD
  refine ⟨h1, h2.trans (le_of_eq ?_)⟩
  unfold nrmS normX
  rw [← hf.summable.tsum_add hg.summable]
  exact tsum_congr fun k => by ring

/-- `X` is closed under multiplication by constants, and `‖cf‖ ≤ |c| ‖f‖`. -/
theorem InX.const_mul (hf : InX D σ f) (hD : ∀ u ∈ D, Complex.cosh u ≠ 0) (c : ℂ) :
    InX D σ (fun k u => c * f k u) ∧ normX D σ (fun k u => c * f k u) ≤ ‖c‖ * normX D σ f := by
  have h : Dom D mWeight σ (fun k u => c * f k u) fun k => ‖c‖ * supQ D (f k) := by
    refine ⟨fun k => mul_nonneg (norm_nonneg _) (supQ_nonneg _ _), ?_,
      fun k => (hf.holo k).const_mul c, fun k u hu => ?_⟩
    · exact (hf.summable.mul_left ‖c‖).congr fun k => by ring
    · rw [norm_mul]
      calc ‖c‖ * ‖f k u‖ ≤ ‖c‖ * (mWeight u * supQ D (f k)) :=
            mul_le_mul_of_nonneg_left (hf.norm_le hD k hu) (norm_nonneg _)
        _ = _ := by ring
  obtain ⟨h1, h2⟩ := inX_of_dom h hD
  refine ⟨h1, h2.trans (le_of_eq ?_)⟩
  unfold nrmS normX
  rw [← tsum_mul_left]
  exact tsum_congr fun k => by ring

theorem InX.sub (hf : InX D σ f) (hg : InX D σ g) (hD : ∀ u ∈ D, Complex.cosh u ≠ 0) :
    InX D σ fun k u => f k u - g k u := by
  have h := (hf.add (hg.const_mul hD (-1)).1 hD).1
  have e : (fun (k : ℤ) (u : ℂ) => f k u + -1 * g k u) = fun k u => f k u - g k u := by
    funext k u
    ring
  rwa [e] at h

/-- `‖f‖ = 0` only for `f = 0` on `D`. -/
theorem InX.eq_zero (hf : InX D σ f) (hD : ∀ u ∈ D, Complex.cosh u ≠ 0) (h0 : normX D σ f = 0)
    (k : ℤ) {u : ℂ} (hu : u ∈ D) : f k u = 0 := by
  have h1 := hf.supQ_le k
  rw [h0] at h1
  have h2 : supQ D (f k) ≤ 0 := by
    by_contra h
    exact absurd h1 (not_le.mpr (mul_pos (wtS_pos σ k) (not_le.mp h)))
  have h3 := hf.norm_le hD k hu
  have h4 : mWeight u * supQ D (f k) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mWeight_nonneg_all u) h2
  exact norm_le_zero_iff.mp (h3.trans h4)

end

/-! ## Completeness -/

/-- If a sum of functions of independent points is at most `ε`, then so is the sum of the
suprema. -/
theorem sum_iSup_le {T : Type*} [Nonempty T] {w : ℤ → ℝ} (hw : ∀ k, 0 < w k) {a : ℤ → T → ℝ}
    (S : Finset ℤ) : ∀ {ε : ℝ}, (∀ u : ℤ → T, ∑ k ∈ S, w k * a k (u k) ≤ ε) →
      ∑ k ∈ S, w k * (⨆ x, a k x) ≤ ε := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro ε h
    obtain ⟨x⟩ := ‹Nonempty T›
    simpa using h fun _ => x
  | insert i S hi ih =>
    intro ε h
    have h1 : ∀ x : T, ∑ k ∈ S, w k * (⨆ y, a k y) ≤ ε - w i * a i x := by
      intro x
      refine ih fun u => ?_
      have h2 := h (Function.update u i x)
      rw [Finset.sum_insert hi, Function.update_self] at h2
      have h3 : ∑ k ∈ S, w k * a k (Function.update u i x k) = ∑ k ∈ S, w k * a k (u k) :=
        Finset.sum_congr rfl fun k hk => by
          have hne : k ≠ i := fun h => hi (by rwa [h] at hk)
          rw [Function.update_of_ne hne]
      rw [h3] at h2
      linarith
    rw [Finset.sum_insert hi]
    have h4 : (⨆ x, a i x) ≤ (ε - ∑ k ∈ S, w k * (⨆ y, a k y)) / w i := by
      refine ciSup_le fun x => ?_
      rw [le_div_iff₀ (hw i)]
      linarith [h1 x]
    rw [le_div_iff₀ (hw i)] at h4
    linarith

/-- **The space `X` is complete**: a Cauchy sequence in the norm (A.12) converges to an element of
`X`. -/
theorem InX.exists_lim {D : Set ℂ} (hDo : IsOpen D) (hDn : D.Nonempty)
    (hD : ∀ u ∈ D, Complex.cosh u ≠ 0) {σ : ℝ} {f : ℕ → ℤ → ℂ → ℂ} (hf : ∀ n, InX D σ (f n))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m, N ≤ m → ∀ n, N ≤ n →
      normX D σ (fun k u => f n k u - f m k u) ≤ ε) :
    ∃ g : ℤ → ℂ → ℂ, InX D σ g ∧
      Tendsto (fun n => normX D σ fun k u => f n k u - g k u) atTop (𝓝 0) := by
  have : Nonempty D := hDn.to_subtype
  -- the pointwise estimate of the differences
  have hpt : ∀ m n (k : ℤ), ∀ u ∈ D, ‖f n k u - f m k u‖
      ≤ mWeight u * (normX D σ (fun k u => f n k u - f m k u) / wtS σ k) := by
    intro m n k u hu
    have h1 := (hf n).sub (hf m) hD
    refine (h1.norm_le hD k hu).trans (mul_le_mul_of_nonneg_left ?_ (mWeight_nonneg_all u))
    rw [le_div_iff₀ (wtS_pos σ k), mul_comm]
    exact h1.supQ_le k
  -- the limit
  have hcau : ∀ k : ℤ, ∀ u ∈ D, ∃ L : ℂ, Tendsto (fun n => f n k u) atTop (𝓝 L) := by
    intro k u hu
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.mpr fun ε hε => ?_)
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = ε * wtS σ k / (2 * (mWeight u + 1)) := ⟨_, rfl⟩
    have hm := mWeight_nonneg_all u
    have hw := wtS_pos σ k
    have hδ0 : 0 < δ := by rw [hδ]; positivity
    obtain ⟨N, hN⟩ := hc δ hδ0
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    refine (hpt N n k u hu).trans_lt ?_
    calc mWeight u * (normX D σ (fun k u => f n k u - f N k u) / wtS σ k)
        ≤ mWeight u * (δ / wtS σ k) := by
          gcongr
          exact hN N le_rfl n hn
      _ = ε / 2 * (mWeight u / (mWeight u + 1)) := by
          rw [hδ]
          field_simp
      _ ≤ ε / 2 * 1 := by
          gcongr
          rw [div_le_one (by linarith)]
          linarith
      _ < ε := by linarith
  choose! g hg using hcau
  -- the estimate of `f_n - g` in the norm
  have hsum : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n, N ≤ n → ∀ S : Finset ℤ,
      ∑ k ∈ S, wtS σ k * supQ D (fun u => f n k u - g k u) ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨N, fun n hn S => ?_⟩
    unfold supQ
    refine sum_iSup_le (fun k => wtS_pos σ k)
      (a := fun k (x : D) => ‖f n k x - g k x‖ / mWeight x) S fun u => ?_
    have h1 : Tendsto (fun m => ∑ k ∈ S, wtS σ k * (‖f n k (u k) - f m k (u k)‖ / mWeight (u k)))
        atTop (𝓝 (∑ k ∈ S, wtS σ k * (‖f n k (u k) - g k (u k)‖ / mWeight (u k)))) :=
      tendsto_finsetSum _ fun k _ => (((tendsto_const_nhds.sub
        (hg k (u k) (u k).property)).norm).div_const _).const_mul _
    refine le_of_tendsto h1 ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    have h2 := (hf n).sub (hf m) hD
    refine (Finset.sum_le_sum fun k _ => ?_).trans
      ((h2.summable.sum_le_tsum S fun k _ =>
        mul_nonneg (wtS_pos σ k).le (supQ_nonneg _ _)).trans (hN m hm n hn))
    exact mul_le_mul_of_nonneg_left (le_ciSup (h2.bdd k) (u k)) (wtS_pos σ k).le
  -- the bound of one value
  have hval : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n, N ≤ n → ∀ k : ℤ, ∀ u ∈ D,
      ‖f n k u - g k u‖ ≤ mWeight u * (ε / wtS σ k) := by
    intro ε hε
    obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨N, fun n hn k u hu => ?_⟩
    have h1 : Tendsto (fun m => ‖f n k u - f m k u‖) atTop (𝓝 ‖f n k u - g k u‖) :=
      (tendsto_const_nhds.sub (hg k u hu)).norm
    refine le_of_tendsto h1 ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    refine (hpt m n k u hu).trans (mul_le_mul_of_nonneg_left ?_ (mWeight_nonneg_all u))
    exact div_le_div_of_nonneg_right (hN m hm n hn) (wtS_pos σ k).le
  -- the coefficients of the limit are analytic
  have hholo : ∀ k, DifferentiableOn ℂ (g k) D := by
    intro k
    refine TendstoLocallyUniformlyOn.differentiableOn (F := fun n => f n k) (φ := atTop) ?_
      (Eventually.of_forall fun n => (hf n).holo k) hDo
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε u₀ hu₀
    have hm0 := mWeight_nonneg_all u₀
    have hw := wtS_pos σ k
    obtain ⟨N, hN⟩ := hval (ε * wtS σ k / (2 * (mWeight u₀ + 1))) (by positivity)
    refine ⟨{u | u ∈ D ∧ mWeight u < mWeight u₀ + 1}, ?_, ?_⟩
    · refine mem_nhdsWithin_of_mem_nhds ?_
      have h1 : ∀ᶠ u in 𝓝 u₀, mWeight u < mWeight u₀ + 1 :=
        (mWeight_continuousAt (hD u₀ hu₀)).eventually (Iio_mem_nhds (by linarith))
      filter_upwards [hDo.mem_nhds hu₀, h1] with u h2 h3
      exact ⟨h2, h3⟩
    · filter_upwards [eventually_ge_atTop N] with n hn u hu
      rw [dist_comm, dist_eq_norm]
      refine (hN n hn k u hu.1).trans_lt ?_
      have hu2 : mWeight u ≤ mWeight u₀ + 1 := hu.2.le
      calc mWeight u * (ε * wtS σ k / (2 * (mWeight u₀ + 1)) / wtS σ k)
          ≤ (mWeight u₀ + 1) * (ε * wtS σ k / (2 * (mWeight u₀ + 1)) / wtS σ k) := by gcongr
        _ = ε / 2 := by field_simp
        _ < ε := by linarith
  -- `f_n - g ∈ X` for large `n`
  have hsub : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n, N ≤ n →
      InX D σ (fun k u => f n k u - g k u) ∧ normX D σ (fun k u => f n k u - g k u) ≤ ε := by
    intro ε hε
    obtain ⟨N₁, h1⟩ := hsum ε hε
    obtain ⟨N₂, h2⟩ := hval ε hε
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have hs : Summable fun k => wtS σ k * supQ D (fun u => f n k u - g k u) :=
      summable_of_sum_le (fun k => mul_nonneg (wtS_pos σ k).le (supQ_nonneg _ _))
        (h1 n ((le_max_left _ _).trans hn))
    refine ⟨⟨fun k => ((hf n).holo k).sub (hholo k), fun k => ⟨ε / wtS σ k, ?_⟩, hs⟩,
      hs.tsum_le_of_sum_le (h1 n ((le_max_left _ _).trans hn))⟩
    rintro _ ⟨u, rfl⟩
    simp only
    rw [div_le_iff₀ (mWeight_pos (hD u u.property)), mul_comm]
    exact h2 n ((le_max_right _ _).trans hn) k u u.property
  refine ⟨g, ?_, ?_⟩
  · obtain ⟨N, hN⟩ := hsub 1 one_pos
    have h1 := (hf N).sub (hN N le_rfl).1 hD
    have e : (fun (k : ℤ) (u : ℂ) => f N k u - (f N k u - g k u)) = g := by
      funext k u
      ring
    rwa [e] at h1
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hsub (ε / 2) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (normX_nonneg _ _ _)]
    linarith [(hN n hn).2]

/-- **The space `X` of Section A.7** (`D = D^loc ∪ D^out`) is complete. -/
theorem X_complete {ϱ₁ ϱ₂ κ h σ : ℝ} (hϱ₁ : 0 < ϱ₁) (hκh : 0 ≤ κ * h) {f : ℕ → ℤ → ℂ → ℂ}
    (hf : ∀ n, InX (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) σ (f n))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m, N ≤ m → ∀ n, N ≤ n →
      normX (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) σ (fun k u => f n k u - f m k u) ≤ ε) :
    ∃ g : ℤ → ℂ → ℂ, InX (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) σ g ∧
      Tendsto (fun n => normX (Dloc ϱ₁ ∪ Dout ϱ₂ κ h) σ fun k u => f n k u - g k u) atTop
        (𝓝 0) := by
  refine InX.exists_lim isOpen_D ⟨((-ϱ₁ - 1 : ℝ) : ℂ), Or.inl ?_⟩
    (fun u hu => cosh_ne_zero_of_D hϱ₁.le hκh hu) hf hc
  change (((-ϱ₁ - 1 : ℝ) : ℂ)).re < -ϱ₁
  rw [Complex.ofReal_re]
  linarith

end Separatrix.Dynamics
