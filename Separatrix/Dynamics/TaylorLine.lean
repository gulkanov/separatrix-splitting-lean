module

public import Separatrix.Dynamics.Prop86TSol

/-!
# Taylor coefficients of a function of two variables along the lines `r = tz`

Auxiliary results for formula (9.9). If `f(z, r)` is analytic near `(0, 0)`, then for every `n`
the `n`-th derivative at zero of `z ↦ f(z, tz)` is a polynomial in `t` of degree at most `n`, and
for `n = m + 1` its coefficient of `t` is `(m + 1) ∂_z^m ∂_r f(0, 0)`.

* `taylor_line_polynomial`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Filter Topology

/-- The partial derivatives of a function of two variables. -/
def dir2 (v : ℂ × ℂ) (f : ℂ × ℂ → ℂ) (q : ℂ × ℂ) : ℂ := fderiv ℂ f q v

theorem analyticAt_dir2 {f : ℂ × ℂ → ℂ} {q : ℂ × ℂ} (hf : AnalyticAt ℂ f q) (v : ℂ × ℂ) :
    AnalyticAt ℂ (dir2 v f) q := by
  have h1 : AnalyticAt ℂ (fun q => fderiv ℂ f q) q := hf.fderiv
  exact ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp h1

open scoped ContDiff in
/-- The mixed derivatives are equal at a point of analyticity. -/
theorem dir2_comm {f : ℂ × ℂ → ℂ} {q : ℂ × ℂ} (hf : AnalyticAt ℂ f q) (v w : ℂ × ℂ) :
    dir2 v (dir2 w f) q = dir2 w (dir2 v f) q := by
  have h1 : ∀ v w : ℂ × ℂ, dir2 v (dir2 w f) q = fderiv ℂ (fderiv ℂ f) q v w := by
    intro v w
    have hd : DifferentiableAt ℂ (fderiv ℂ f) q := hf.fderiv.differentiableAt
    have h2 : HasFDerivAt (dir2 w f)
        ((ContinuousLinearMap.apply ℂ ℂ w).comp (fderiv ℂ (fderiv ℂ f) q)) q :=
      (ContinuousLinearMap.apply ℂ ℂ w).hasFDerivAt.comp q hd.hasFDerivAt
    change fderiv ℂ (dir2 w f) q v = _
    rw [h2.fderiv]
    rfl
  rw [h1, h1]
  exact (hf.contDiffAt (n := ω)).isSymmSndFDerivAt_of_omega v w

theorem line_analyticAt {f : ℂ × ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (t : ℂ) :
    AnalyticAt ℂ (fun z => f (z, t * z)) 0 := by
  have h1 : AnalyticAt ℂ (fun z : ℂ => ((z, t * z) : ℂ × ℂ)) 0 :=
    analyticAt_id.prod (analyticAt_const.mul analyticAt_id)
  exact AnalyticAt.comp_of_eq (g := f) (f := fun z : ℂ => ((z, t * z) : ℂ × ℂ)) hf h1 (by simp)

/-- The derivative of `z ↦ f(z, tz)` near zero. -/
theorem eventually_deriv_line {f : ℂ × ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (t : ℂ) :
    deriv (fun z => f (z, t * z)) =ᶠ[𝓝 0]
      fun z => dir2 (1, 0) f (z, t * z) + t * dir2 (0, 1) f (z, t * z) := by
  have hc : Tendsto (fun z : ℂ => ((z, t * z) : ℂ × ℂ)) (𝓝 0) (𝓝 0) := by
    have h1 : Continuous fun z : ℂ => ((z, t * z) : ℂ × ℂ) := by fun_prop
    have h2 := h1.tendsto 0
    rwa [mul_zero] at h2
  filter_upwards [hc.eventually hf.eventually_analyticAt] with z hz
  have h1 : HasDerivAt (fun z : ℂ => ((z, t * z) : ℂ × ℂ)) (1, t) z := by
    have h2 : HasDerivAt (fun z : ℂ => t * z) t z := by
      simpa using (hasDerivAt_id z).const_mul t
    exact (hasDerivAt_id z).prodMk h2
  have h3 : HasDerivAt (fun z => f (z, t * z)) (fderiv ℂ f (z, t * z) (1, t)) z :=
    HasFDerivAt.comp_hasDerivAt_of_eq z hz.differentiableAt.hasFDerivAt h1 rfl
  rw [h3.deriv]
  have e : ((1 : ℂ), t) = ((1 : ℂ), (0 : ℂ)) + t • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
  rw [e, map_add, map_smul, smul_eq_mul]
  rfl

/-- **Taylor coefficients along lines**: for `f` analytic at `(0, 0)` the `n`-th derivative at zero
of `z ↦ f(z, tz)` is a polynomial in `t` of degree at most `n`; for `n = m + 1` its coefficient of
`t` is `(m + 1)` times the `m`-th derivative at zero of `z ↦ ∂_r f(z, 0)`. -/
theorem taylor_line_polynomial (n : ℕ) : ∀ f : ℂ × ℂ → ℂ, AnalyticAt ℂ f 0 →
    ∃ Q : Polynomial ℂ, Q.natDegree ≤ n ∧
      (∀ t : ℂ, iteratedDeriv n (fun z => f (z, t * z)) 0 = Q.eval t) ∧
      ∀ m : ℕ, n = m + 1 →
        Q.coeff 1 = ((m : ℂ) + 1) * iteratedDeriv m (fun z => dir2 (0, 1) f (z, 0)) 0 := by
  induction n with
  | zero =>
    intro f _
    refine ⟨Polynomial.C (f 0), by simp, fun t => ?_, fun m hm => absurd hm (by omega)⟩
    rw [iteratedDeriv_zero, Polynomial.eval_C, mul_zero]
    rfl
  | succ n ih =>
    intro f hf
    have hf1 := analyticAt_dir2 hf (1, 0)
    have hf2 := analyticAt_dir2 hf (0, 1)
    obtain ⟨Q₁, hd1, he1, hc1⟩ := ih _ hf1
    obtain ⟨Q₂, hd2, he2, -⟩ := ih _ hf2
    refine ⟨Q₁ + Polynomial.X * Q₂, ?_, fun t => ?_, fun m hm => ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by omega) ?_)
      refine (Polynomial.natDegree_mul_le).trans ?_
      have := Polynomial.natDegree_X_le (R := ℂ)
      omega
    · have hcd1 : ContDiffAt ℂ n (fun z => dir2 (1, 0) f (z, t * z)) 0 :=
        (line_analyticAt hf1 t).contDiffAt
      have hcd2 : ContDiffAt ℂ n (fun z => dir2 (0, 1) f (z, t * z)) 0 :=
        (line_analyticAt hf2 t).contDiffAt
      rw [iteratedDeriv_succ', (eventually_deriv_line hf t).iteratedDeriv_eq n,
        iteratedDeriv_fun_add hcd1 (contDiffAt_const.mul hcd2),
        iteratedDeriv_const_mul_field, he1, he2]
      simp
    · have hmn : m = n := by omega
      subst hmn
      have h2 : Q₂.coeff 0 = iteratedDeriv m (fun z => dir2 (0, 1) f (z, 0)) 0 := by
        have h3 := he2 0
        rw [Polynomial.coeff_zero_eq_eval_zero, ← h3]
        simp only [zero_mul]
      have h4 : Q₁.coeff 1 = (m : ℂ) * iteratedDeriv m (fun z => dir2 (0, 1) f (z, 0)) 0 := by
        rcases m with _ | m'
        · rw [Nat.cast_zero, zero_mul]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        · rw [hc1 m' rfl]
          push_cast
          congr 1
          -- `∂_r ∂_z f(z, 0) = d/dz ∂_r f(z, 0)`
          have h5 : (fun z => dir2 (0, 1) (dir2 (1, 0) f) (z, 0)) =ᶠ[𝓝 0]
              deriv fun z => dir2 (0, 1) f (z, 0) := by
            have hc : Tendsto (fun z : ℂ => ((z, 0) : ℂ × ℂ)) (𝓝 0) (𝓝 0) := by
              have h6 : Continuous fun z : ℂ => ((z, 0) : ℂ × ℂ) := by fun_prop
              exact h6.tendsto 0
            have h7 := eventually_deriv_line hf2 0
            simp only [zero_mul, add_zero] at h7
            filter_upwards [hc.eventually hf.eventually_analyticAt, h7] with z hz h8
            rw [h8]
            exact dir2_comm hz (0, 1) (1, 0)
          rw [h5.iteratedDeriv_eq m', ← iteratedDeriv_succ']
      rw [Polynomial.coeff_add, Polynomial.coeff_X_mul, h4, h2]
      ring

end Separatrix.Dynamics
