module

public import Separatrix.Laplace.HolRing
public import Separatrix.Laplace.HatComplex
public import Separatrix.Laplace.LaplaceJump

/-!
# The transforms `𝓛^±` as holomorphic functions (Section 11.3)

* `LapT`: a transform `𝓛` on an open set `Ω` with the rules of Lemma 11.6(1) for the class `𝔸₂`
  (derivative, convolution, multiplication by `x`) and the linearity of the integral. Instances:
  `lapPlus` (`𝓛⁺` on `ℂ ∖ i[0, ∞)`) and `lapMinus` (`𝓛⁻` on `ℂ ∖ (-i)[0, ∞)`). The new facts
  are the additivity of `𝓛^±` (`Lplus_add`, `Lminus_add`), the factor `c` (`rayL_const_mul`) and
  that `𝓛^± f` depends only on the values of `f` off the real axis (`rayL_congr`).
* `LapT.LH f`: `𝓛 f` as an element of `Hol Ω` for `f ∈ 𝔸₂`; for other `f` it is `0` by
  definition, so it must not be used for the functions `ĝ(s)/(n - s)` with `0 < |n| < 2`, which
  are not in `𝔸₂`. `LH_add`, `LH_const_mul`, `LH_conv`, and `dHol_LH`: `∂ₓ 𝓛 f = 𝓛(-s f)`.
* `LapT.T_quad`: `𝓛((a + b s + c s²) f) = a 𝓛 f + b 𝓛(s f) + c 𝓛(s² f)`.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Laplace

open Complex Set Filter Topology MeasureTheory AddMonoidAlgebra
open scoped Real

/-! ## Linearity of the Laplace integrals -/

theorem rayL_add {f g : ℂ → ℂ} {ϑ c C₁ C₂ : ℝ} {K₁ K₂ : ℕ} {x : ℂ} (hc : 0 < c)
    (hx : c ≤ (cexp (ϑ * I) * x).re)
    (hcf : ContinuousOn (fun r : ℝ => f (ray ϑ r)) (Ici 0))
    (hbf : ∀ r : ℝ, 0 ≤ r → ‖f (ray ϑ r)‖ ≤ C₁ * (1 + r) ^ K₁)
    (hcg : ContinuousOn (fun r : ℝ => g (ray ϑ r)) (Ici 0))
    (hbg : ∀ r : ℝ, 0 ≤ r → ‖g (ray ϑ r)‖ ≤ C₂ * (1 + r) ^ K₂) :
    rayL ϑ (fun s => f s + g s) x = rayL ϑ f x + rayL ϑ g x := by
  rw [rayL, rayL, rayL, ← integral_add (integrableOn_rayL_integrand hc hx hcf hbf)
    (integrableOn_rayL_integrand hc hx hcg hbg)]
  congr 1
  funext r
  ring

theorem rayL_const_mul (ϑ : ℝ) (c : ℂ) (f : ℂ → ℂ) (x : ℂ) :
    rayL ϑ (fun s => c * f s) x = c * rayL ϑ f x := by
  rw [rayL, rayL, ← integral_const_mul]
  congr 1
  funext r
  ring

theorem ray_ne_zero (ϑ : ℝ) {r : ℝ} (hr : 0 < r) : ray ϑ r ≠ 0 :=
  mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)

/-- The Laplace integral along a non-real ray sees only the values off the real axis. -/
theorem rayL_congr {f g : ℂ → ℂ} {ϑ : ℝ} (hϑ : Real.sin ϑ ≠ 0)
    (h : ∀ s : ℂ, s.im ≠ 0 → f s = g s) (x : ℂ) : rayL ϑ f x = rayL ϑ g x := by
  rw [rayL, rayL]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  rw [h _ (by rw [im_ray]; exact mul_ne_zero (ne_of_gt hr) hϑ)]

theorem Lplus_add {f g : ℂ → ℂ} (hf : UpperAdm f) (hg : UpperAdm g) {x : ℂ} (hx : x ∈ Dplus) :
    Lplus (fun s => f s + g s) x = Lplus f x + Lplus g x := by
  obtain ⟨h0, hπ⟩ := thetaPlus_mem hx
  have hθ : thetaPlus x ∈ Icc (thetaPlus x / 2) ((thetaPlus x + π) / 2) :=
    ⟨by linarith, by linarith⟩
  obtain ⟨hcf, C₁, K₁, hbf⟩ :=
    (hf (thetaPlus x / 2) ((thetaPlus x + π) / 2) (by positivity) (by linarith)).ray_cont_bound hθ
  obtain ⟨hcg, C₂, K₂, hbg⟩ :=
    (hg (thetaPlus x / 2) ((thetaPlus x + π) / 2) (by positivity) (by linarith)).ray_cont_bound hθ
  exact rayL_add (re_cexp_thetaPlus_pos hx) le_rfl hcf hbf hcg hbg

theorem Lminus_add {f g : ℂ → ℂ} (hf : LowerAdm f) (hg : LowerAdm g) {x : ℂ}
    (hx : x ∈ Dminus) : Lminus (fun s => f s + g s) x = Lminus f x + Lminus g x := by
  obtain ⟨h0, hπ⟩ := thetaMinus_mem hx
  have hθ : thetaMinus x ∈ Icc ((thetaMinus x - π) / 2) (thetaMinus x / 2) :=
    ⟨by linarith, by linarith⟩
  obtain ⟨hcf, C₁, K₁, hbf⟩ :=
    (hf ((thetaMinus x - π) / 2) (thetaMinus x / 2) (by linarith) (by linarith)).ray_cont_bound hθ
  obtain ⟨hcg, C₂, K₂, hbg⟩ :=
    (hg ((thetaMinus x - π) / 2) (thetaMinus x / 2) (by linarith) (by linarith)).ray_cont_bound hθ
  exact rayL_add (re_cexp_thetaMinus_pos hx) le_rfl hcf hbf hcg hbg

/-! ## The structure -/

/-- **A Laplace transform `𝓛` on an open set `Ω`**: the rules of Lemma 11.6(1) for the class
`𝔸₂` and the linearity of the integral. -/
structure LapT where
  /-- The domain of the transforms. -/
  Ω : Set ℂ
  isOpen : IsOpen Ω
  /-- The transform. -/
  T : (ℂ → ℂ) → ℂ → ℂ
  hasDerivAt : ∀ {f : ℂ → ℂ}, ClassA 2 f → ∀ {x : ℂ}, x ∈ Ω →
    HasDerivAt (T f) (T (fun s => -s * f s) x) x
  conv : ∀ {f g : ℂ → ℂ}, ClassA 2 f → ClassA 2 g → ∀ {x : ℂ}, x ∈ Ω →
    T (convA f g) x = T f x * T g x
  mul_x : ∀ {f : ℂ → ℂ}, ClassA 2 f → ∀ {x : ℂ}, x ∈ Ω → x * T f x = f 0 + T (deriv f) x
  add : ∀ {f g : ℂ → ℂ}, ClassA 2 f → ClassA 2 g → ∀ {x : ℂ}, x ∈ Ω →
    T (fun s => f s + g s) x = T f x + T g x
  const_mul : ∀ (c : ℂ) (f : ℂ → ℂ) (x : ℂ), T (fun s => c * f s) x = c * T f x
  congr : ∀ {f g : ℂ → ℂ}, (∀ s : ℂ, s.im ≠ 0 → f s = g s) → ∀ {x : ℂ}, x ∈ Ω →
    T f x = T g x
  zero_not_mem : (0 : ℂ) ∉ Ω
  /-- `𝓛(s^m/m!) = x^{-m-1}`. -/
  pow_div : ∀ (m : ℕ) {x : ℂ}, x ∈ Ω → T (fun s => s ^ m / (m.factorial : ℂ)) x = x⁻¹ ^ (m + 1)
  /-- The admissible functions: `𝔸₂` and the functions `ĝ(s)/(n - s)`, `ĝ ∈ 𝔸₂`, real `n ≠ 0`. -/
  Adm : (ℂ → ℂ) → Prop
  adm_classA : ∀ {f : ℂ → ℂ}, ClassA 2 f → Adm f
  adm_div : ∀ {g : ℂ → ℂ}, ClassA 2 g → ∀ {n : ℝ}, n ≠ 0 → Adm (fun s => g s / ((n : ℂ) - s))
  hasDerivAt_adm : ∀ {f : ℂ → ℂ}, Adm f → ∀ {x : ℂ}, x ∈ Ω →
    HasDerivAt (T f) (T (fun s => -s * f s) x) x
  add_adm : ∀ {f g : ℂ → ℂ}, Adm f → Adm g → ∀ {x : ℂ}, x ∈ Ω →
    T (fun s => f s + g s) x = T f x + T g x

/-- **`𝓛⁺`** on `ℂ ∖ i[0, ∞)`. -/
def lapPlus : LapT where
  Ω := Dplus
  isOpen := isOpen_Dplus
  T := Lplus
  hasDerivAt hf _ hx := hasDerivAt_Lplus (hf.upperAdm two_pos) hx
  conv hf hg _ hx := Lplus_convA (hf.upperAdm two_pos) (hg.upperAdm two_pos) hx
  mul_x hf _ hx := Lplus_mul_x (hf.upperAdm two_pos) hx
  add hf hg _ hx := Lplus_add (hf.upperAdm two_pos) (hg.upperAdm two_pos) hx
  const_mul c f x := rayL_const_mul _ c f x
  congr h _ hx := rayL_congr
    (Real.sin_pos_of_pos_of_lt_pi (thetaPlus_mem hx).1 (thetaPlus_mem hx).2).ne' h _
  zero_not_mem h := mem_Dplus_iff.mp h ⟨by simp, by simp⟩
  pow_div m _ hx := Lplus_pow_div m hx
  Adm := UpperAdm
  adm_classA hf := hf.upperAdm two_pos
  adm_div hg _ hn := ClassA.upperAdm_div_sub two_pos hn hg
  hasDerivAt_adm hf _ hx := hasDerivAt_Lplus hf hx
  add_adm hf hg _ hx := Lplus_add hf hg hx

/-- **`𝓛⁻`** on `ℂ ∖ (-i)[0, ∞)`. -/
def lapMinus : LapT where
  Ω := Dminus
  isOpen := isOpen_Dminus
  T := Lminus
  hasDerivAt hf _ hx := hasDerivAt_Lminus (hf.lowerAdm two_pos) hx
  conv hf hg _ hx := Lminus_convA (hf.lowerAdm two_pos) (hg.lowerAdm two_pos) hx
  mul_x hf _ hx := Lminus_mul_x (hf.lowerAdm two_pos) hx
  add hf hg _ hx := Lminus_add (hf.lowerAdm two_pos) (hg.lowerAdm two_pos) hx
  const_mul c f x := rayL_const_mul _ c f x
  congr h _ hx := rayL_congr
    (Real.sin_neg_of_neg_of_neg_pi_lt (thetaMinus_mem hx).2 (thetaMinus_mem hx).1).ne h _
  zero_not_mem h := mem_Dminus_iff.mp h ⟨by simp, by simp⟩
  pow_div m _ hx := Lminus_pow_div m hx
  Adm := LowerAdm
  adm_classA hf := hf.lowerAdm two_pos
  adm_div hg _ hn := ClassA.lowerAdm_div_sub two_pos hn hg
  hasDerivAt_adm hf _ hx := hasDerivAt_Lminus hf hx
  add_adm hf hg _ hx := Lminus_add hf hg hx

/-! ## Consequences -/

theorem ClassA.neg_mul_id {N : ℝ} {f : ℂ → ℂ} (hf : ClassA N f) :
    ClassA N (fun s => -s * f s) := by
  have h := hf.mul_id.const_mul (-1)
  have e : (fun s => -1 * (s * f s)) = fun s => -s * f s := by
    funext s
    ring
  rwa [e] at h

namespace LapT

variable (L : LapT)

theorem T_zero (x : ℂ) : L.T (fun _ => 0) x = 0 := by
  have h := L.const_mul 0 (fun _ => 0) x
  simpa using h

theorem T_sum {ι : Type*} (S : Finset ι) {f : ι → ℂ → ℂ} (hf : ∀ i ∈ S, ClassA 2 (f i)) {x : ℂ}
    (hx : x ∈ L.Ω) : L.T (fun s => ∑ i ∈ S, f i s) x = ∑ i ∈ S, L.T (f i) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using L.T_zero x
  | insert i S hi ih =>
    have hS : ClassA 2 (fun s => ∑ i ∈ S, f i s) :=
      ClassA.sum S fun i h => hf i (Finset.mem_insert_of_mem h)
    simp only [Finset.sum_insert hi]
    rw [L.add (hf i (Finset.mem_insert_self i S)) hS hx,
      ih fun i h => hf i (Finset.mem_insert_of_mem h)]

/-- `𝓛((a + b s + c s²) f) = a 𝓛 f + b 𝓛(s f) + c 𝓛(s² f)`. -/
theorem T_quad {f : ℂ → ℂ} (hf : ClassA 2 f) (a b c : ℂ) {x : ℂ} (hx : x ∈ L.Ω) :
    L.T (fun s => (a + b * s + c * s ^ 2) * f s) x
      = a * L.T f x + b * L.T (fun s => s * f s) x + c * L.T (fun s => s ^ 2 * f s) x := by
  have h1 : ClassA 2 (fun s => a * f s) := hf.const_mul a
  have h2 : ClassA 2 (fun s => b * (s * f s)) := hf.mul_id.const_mul b
  have h3 : ClassA 2 (fun s => c * (s ^ 2 * f s)) := (hf.pow_mul 2).const_mul c
  have e : (fun s => (a + b * s + c * s ^ 2) * f s)
      = fun s => (a * f s + b * (s * f s)) + c * (s ^ 2 * f s) := by
    funext s
    ring
  rw [e, L.add (h1.add h2) h3 hx, L.add h1 h2 hx, L.const_mul, L.const_mul, L.const_mul]

theorem differentiableOn_T {f : ℂ → ℂ} (hf : ClassA 2 f) : DifferentiableOn ℂ (L.T f) L.Ω :=
  fun _ hx => (L.hasDerivAt hf hx).differentiableAt.differentiableWithinAt

theorem mem_holSub_T {f : ℂ → ℂ} (hf : ClassA 2 f) : (fun x : L.Ω => L.T f x) ∈ holSub L.Ω :=
  (L.differentiableOn_T hf).congr fun _ hx => extO_of_mem _ hx

open Classical in
/-- **`𝓛 f` as a holomorphic function on `Ω`**, for `f ∈ 𝔸₂` (and `0` otherwise). -/
def LH (f : ℂ → ℂ) : Hol L.Ω :=
  if hf : ClassA 2 f then Hol.mk (fun x => L.T f x) (L.mem_holSub_T hf) else 0

theorem LH_apply {f : ℂ → ℂ} (hf : ClassA 2 f) (x : L.Ω) : (L.LH f).fn x = L.T f x := by
  unfold LH
  rw [dite_eq_left hf]
  rfl

theorem extO_LH {f : ℂ → ℂ} (hf : ClassA 2 f) {x : ℂ} (hx : x ∈ L.Ω) :
    extO (L.LH f).fn x = L.T f x := by
  rw [extO_of_mem _ hx, L.LH_apply hf]

theorem LH_ext {f g : ℂ → ℂ} (hf : ClassA 2 f) (hg : ClassA 2 g)
    (h : ∀ x ∈ L.Ω, L.T f x = L.T g x) : L.LH f = L.LH g :=
  Hol.ext fun x => by rw [L.LH_apply hf, L.LH_apply hg, h x x.property]

theorem LH_add {f g : ℂ → ℂ} (hf : ClassA 2 f) (hg : ClassA 2 g) :
    L.LH (fun s => f s + g s) = L.LH f + L.LH g :=
  Hol.ext fun x => by
    rw [Hol.fn_add, Pi.add_apply, L.LH_apply (hf.add hg), L.LH_apply hf, L.LH_apply hg,
      L.add hf hg x.property]

theorem LH_const_mul (c : ℂ) {f : ℂ → ℂ} (hf : ClassA 2 f) :
    L.LH (fun s => c * f s) = c • L.LH f :=
  Hol.ext fun x => by
    rw [Hol.fn_smul, Pi.smul_apply, L.LH_apply (hf.const_mul c), L.LH_apply hf, L.const_mul,
      smul_eq_mul]

theorem LH_conv {f g : ℂ → ℂ} (hf : ClassA 2 f) (hg : ClassA 2 g) :
    L.LH (convA f g) = L.LH f * L.LH g :=
  Hol.ext fun x => by
    rw [Hol.fn_mul, Pi.mul_apply, L.LH_apply (hf.convA two_pos hg), L.LH_apply hf,
      L.LH_apply hg, L.conv hf hg x.property]

/-- **`∂ₓ 𝓛 f = 𝓛(-s f)`** in `Hol Ω`. -/
theorem dHol_LH {f : ℂ → ℂ} (hf : ClassA 2 f) :
    dHol L.isOpen (L.LH f) = L.LH (fun s => -s * f s) := by
  apply Hol.ext
  intro x
  rw [dHol_apply, L.LH_apply hf.neg_mul_id]
  have h : extO (L.LH f).fn =ᶠ[𝓝 (x : ℂ)] L.T f :=
    eventually_of_mem (L.isOpen.mem_nhds x.property) fun y hy => L.extO_LH hf hy
  rw [h.deriv_eq]
  exact (L.hasDerivAt hf x.property).deriv

end LapT

end Separatrix.Laplace
