module

public import Separatrix.Dynamics.Section9
public import Separatrix.Laplace.Theorem4
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Lemma 9.2, item 3, and hypothesis H2 from the inputs of Lemma 9.2

The paper, proof of Lemma 9.2(3): `[z^{k}] G_h = [t¹] Q_{k+1,h}(M + tp)` (formula (9.9)), where
`t ↦ Q_{k+1,h}(M + tp)` is a polynomial of degree at most `k + 1` that converges to
`[z^{k+1}] χ[z(M + tp)]` for every real `t` (comparison of the decompositions and Lemma 8.2(4));
polynomials of degree at most `k + 1` that converge at `k + 2` points converge coefficientwise,
so `[z^k] G_h → [t¹][z^{k+1}] χ[z(M + tp)]`; by item 1 the family `{G_h}` is normal in every
disc, all subsequential limits have the same Taylor coefficients, and the limit is unique.

Hypothesis `H2` of Theorem 4 asks for an entire function `G_{M,p}` with these Taylor
coefficients. Here it is derived from the inputs of Lemma 9.2 in abstract form.

* `tendstoLocallyUniformlyOn_iteratedDeriv`: the iterated derivatives of holomorphic functions
  converge locally uniformly together with the functions (Weierstrass).
* `lemma_9_2_item3`: **Lemma 9.2(3)**: from item 1 (the functions `G_h` are analytic and bounded
  on every disc uniformly in small `h`) and from formula (9.9) with the convergence of the
  polynomials, `G_h → G` locally uniformly, `G` is entire and
  `[z^k] G = [t¹] P` for every polynomial `P` with `P(t) = c_k(t)` for real `t`.
* `exists_H2`: **hypothesis `H2` of Theorem 4 from the inputs of Lemma 9.2**, with
  `c_k(t) = [z^{k+1}] χ[z(M + tp)]` the Stokes constant of `H1`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Nat

/-- **Weierstrass for iterated derivatives**: if holomorphic functions converge locally uniformly
on an open set, so do their iterated derivatives. -/
theorem tendstoLocallyUniformlyOn_iteratedDeriv {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ}
    {f : ℂ → ℂ} {U : Set ℂ} (hf : TendstoLocallyUniformlyOn F f l U)
    (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) U) (hU : IsOpen U) (k : ℕ) :
    TendstoLocallyUniformlyOn (fun i => iteratedDeriv k (F i)) (iteratedDeriv k f) l U ∧
      ∀ᶠ i in l, DifferentiableOn ℂ (iteratedDeriv k (F i)) U := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using ⟨hf, hF⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨?_, ?_⟩
    · have h := h1.deriv h2 hU
      simpa only [iteratedDeriv_succ, Function.comp_def] using h
    · filter_upwards [h2] with i hi
      rw [iteratedDeriv_succ]
      exact hi.deriv hU

/-- Two polynomials that agree at all real points are equal. -/
theorem polynomial_eq_of_real {P Q : Polynomial ℂ} (h : ∀ t : ℝ, P.eval (t : ℂ) = Q.eval (t : ℂ)) :
    P = Q := by
  have hz : ∀ t : ℝ, (P - Q).eval (t : ℂ) = 0 := fun t => by
    rw [Polynomial.eval_sub, h t, sub_self]
  have h0 : P - Q = 0 := by
    by_contra hne
    have hfin := (P - Q).roots.toFinset.finite_toSet
    apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono _ hfin
    rintro _ ⟨t, rfl⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset]
    exact (Polynomial.mem_roots hne).mpr (hz t)
  exact sub_eq_zero.mp h0

/-- **Lemma 9.2, item 3** (abstract form): let `G_h` be analytic and bounded on every disc
`|z| < R` uniformly in small `h` (item 1), and for every `k` let
`[z^k] G_h = [t¹] Q_h` with polynomials `Q_h` of degree at most `k + 1` such that
`Q_h(t) → c_k(t)` for every real `t` (formula (9.9) and Lemma 8.2(4)). Then `G_h → G` locally
uniformly on every disc, `G` is entire, and `[z^k] G = [t¹] P` for every polynomial `P` with
`P(t) = c_k(t)` at the real points. -/
theorem lemma_9_2_item3 {Gh : ℝ → ℂ → ℂ} {c : ℕ → ℝ → ℂ}
    (h1 : ∀ R : ℝ, 0 < R → ∃ C h₁ : ℝ, 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ →
      DifferentiableOn ℂ (Gh h) (ball 0 R) ∧ ∀ z ∈ ball (0 : ℂ) R, ‖Gh h z‖ ≤ C)
    (h3 : ∀ k : ℕ, ∃ (Q : ℝ → Polynomial ℂ) (h₁ : ℝ), 0 < h₁ ∧
      (∀ h : ℝ, 0 < h → h < h₁ → (Q h).natDegree ≤ k + 1 ∧
        iteratedDeriv k (Gh h) 0 / (k ! : ℂ) = (Q h).coeff 1) ∧
      ∀ t : ℝ, Tendsto (fun h => (Q h).eval (t : ℂ)) (𝓝[>] 0) (𝓝 (c k t))) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
      (∀ R : ℝ, 0 < R → TendstoLocallyUniformlyOn Gh G (𝓝[>] 0) (ball 0 R)) ∧
      ∀ k : ℕ, ∀ P : Polynomial ℂ, (∀ t : ℝ, c k t = P.eval (t : ℂ)) →
        iteratedDeriv k G 0 / (k ! : ℂ) = P.coeff 1 := by
  classical
  -- Step A: the limits of the Taylor coefficients
  have hA : ∀ k : ℕ, ∃ a : ℂ,
      Tendsto (fun h => iteratedDeriv k (Gh h) 0 / (k ! : ℂ)) (𝓝[>] 0) (𝓝 a) ∧
      ∀ P : Polynomial ℂ, (∀ t : ℝ, c k t = P.eval (t : ℂ)) → P.coeff 1 = a := by
    intro k
    obtain ⟨Q, h₁, hh₁, hQ, hconv⟩ := h3 k
    set Q' : ℝ → Polynomial ℂ := fun h => if 0 < h ∧ h < h₁ then Q h else 0 with hQ'
    have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), Q' h = Q h := by
      filter_upwards [Ioo_mem_nhdsGT hh₁] with h hh
      simp only [hQ', hh.1, hh.2, and_self, ↓reduceIte]
    have hdeg : ∀ h, (Q' h).natDegree ≤ k + 1 := by
      intro h
      by_cases hh : 0 < h ∧ h < h₁
      · simp only [hQ', hh, and_self, ↓reduceIte]
        exact (hQ h hh.1 hh.2).1
      · simp only [hQ', hh, ↓reduceIte, Polynomial.natDegree_zero]
        omega
    have hconv' : ∀ t : ℝ, Tendsto (fun h => (Q' h).eval (t : ℂ)) (𝓝[>] 0) (𝓝 (c k t)) :=
      fun t => (hconv t).congr' (hev.mono fun h hh => by simp only [hh])
    have hinj : Function.Injective fun j : Fin (k + 2) => ((j : ℕ) : ℂ) :=
      fun i j hij => Fin.val_injective (by simpa using hij)
    obtain ⟨Qk, -, -, hcoef, heval⟩ := poly_tendsto_of_nodes (k := k + 1) hdeg hinj
      (y := fun j => c k (j : ℕ)) (fun j => by
        have := hconv' ((j : ℕ) : ℝ)
        simpa using this)
    have hQk : ∀ t : ℝ, Qk.eval (t : ℂ) = c k t := fun t =>
      tendsto_nhds_unique (heval (t : ℂ)) (hconv' t)
    refine ⟨Qk.coeff 1, ?_, fun P hP => ?_⟩
    · refine (hcoef 1).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hh₁] with h hh
      simp only [hQ', hh.1, hh.2, and_self, ↓reduceIte]
      exact ((hQ h hh.1 hh.2).2).symm
    · rw [polynomial_eq_of_real fun t => (hP t).symm.trans (hQk t).symm]
  choose a ha hau using hA
  -- Step B: uniform convergence on the discs
  set G : ℂ → ℂ := fun z => ∑' n, a n * z ^ n with hG
  have hB : ∀ R : ℝ, 0 < R → TendstoLocallyUniformlyOn Gh G (𝓝[>] 0) (ball 0 R) ∧
      ∀ᶠ h in 𝓝[>] (0 : ℝ), DifferentiableOn ℂ (Gh h) (ball 0 R) := by
    intro R hR
    obtain ⟨C, h₁, hh₁, hb⟩ := h1 (R + 1) (by linarith)
    have hC0 : 0 ≤ C := (norm_nonneg _).trans
      ((hb (h₁ / 2) (by positivity) (by linarith)).2 0 (mem_ball_self (by linarith)))
    set F : ℝ → ℂ → ℂ := fun h => if 0 < h ∧ h < h₁ then Gh h else 0 with hF
    have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), F h = Gh h := by
      filter_upwards [Ioo_mem_nhdsGT hh₁] with h hh
      simp only [hF, hh.1, hh.2, and_self, ↓reduceIte]
    have hFd : ∀ h, DifferentiableOn ℂ (F h) (ball 0 (R + 1)) := by
      intro h
      by_cases hh : 0 < h ∧ h < h₁
      · simp only [hF, hh, and_self, ↓reduceIte]
        exact (hb h hh.1 hh.2).1
      · simp only [hF, hh, ↓reduceIte]
        exact differentiableOn_const _
    have hFC : ∀ h, ∀ z ∈ ball (0 : ℂ) (R + 1), ‖F h z‖ ≤ C := by
      intro h z hz
      by_cases hh : 0 < h ∧ h < h₁
      · simp only [hF, hh, and_self, ↓reduceIte]
        exact (hb h hh.1 hh.2).2 z hz
      · simp only [hF, hh, ↓reduceIte, Pi.zero_apply, norm_zero]
        exact hC0
    have hc : ∀ n, Tendsto (fun h => iteratedDeriv n (F h) 0 / n.factorial) (𝓝[>] 0)
        (𝓝 (a n)) := fun n => (ha n).congr' (hev.mono fun h hh => by simp only [hh])
    have hU := tendstoUniformlyOn_of_taylor (F := F) hR (by linarith) hFd hFC hc
    have hU' : TendstoUniformlyOn Gh G (𝓝[>] 0) (closedBall 0 R) :=
      hU.congr (hev.mono fun h hh => fun z _ => by rw [hh])
    refine ⟨(hU'.mono ball_subset_closedBall).tendstoLocallyUniformlyOn, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hh₁] with h hh
    exact (hb h hh.1 hh.2).1.mono (ball_subset_ball (by linarith))
  -- Step C: `G` is entire
  have hGd : Differentiable ℂ G := entire_of_forall_ball fun R hR =>
    (hB R hR).1.differentiableOn (hB R hR).2 isOpen_ball
  refine ⟨G, hGd, fun R hR => (hB R hR).1, fun k P hP => ?_⟩
  -- Step D: the Taylor coefficients
  obtain ⟨hl, hd⟩ := hB 1 one_pos
  have hit := (tendstoLocallyUniformlyOn_iteratedDeriv hl hd isOpen_ball k).1.tendsto_at
    (mem_ball_self one_pos)
  have h2 := hit.div_const (k ! : ℂ)
  rw [hau k P hP]
  exact tendsto_nhds_unique h2 (ha k)

/-- **Hypothesis `H2` of Theorem 4 from the inputs of Lemma 9.2**: for the family
`H t` of inner data for the profiles `M + tp`, if the functions `G_h` satisfy item 1 of
Lemma 9.2 and formula (9.9) with polynomials converging to `t ↦ [z^{k+1}] χ[z(M + tp)]`, then
`H2 H` holds. -/
theorem exists_H2 {M p : TrigPoly} {H : ∀ t : ℝ, H1 (fun θ => M.evalC θ + t * p.evalC θ)}
    {Gh : ℝ → ℂ → ℂ}
    (h1 : ∀ R : ℝ, 0 < R → ∃ C h₁ : ℝ, 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ →
      DifferentiableOn ℂ (Gh h) (ball 0 R) ∧ ∀ z ∈ ball (0 : ℂ) R, ‖Gh h z‖ ≤ C)
    (h3 : ∀ k : ℕ, ∃ (Q : ℝ → Polynomial ℂ) (h₁ : ℝ), 0 < h₁ ∧
      (∀ h : ℝ, 0 < h → h < h₁ → (Q h).natDegree ≤ k + 1 ∧
        iteratedDeriv k (Gh h) 0 / (k ! : ℂ) = (Q h).coeff 1) ∧
      ∀ t : ℝ, Tendsto (fun h => (Q h).eval (t : ℂ)) (𝓝[>] 0)
        (𝓝 (coeffZ (H t).rc (k + 1) (H t).χ))) :
    Nonempty (H2 H) := by
  obtain ⟨G, hG, -, htaylor⟩ :=
    lemma_9_2_item3 (c := fun k t => coeffZ (H t).rc (k + 1) (H t).χ) h1 h3
  exact ⟨⟨G, hG, fun k P hP => htaylor k P hP⟩⟩

end Separatrix.Dynamics
