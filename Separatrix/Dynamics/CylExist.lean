module

public import Separatrix.Dynamics.CylExistB
public import Separatrix.Dynamics.OsgoodProd
public import Separatrix.Dynamics.PaperLemma81

/-!
# S5. The cylinder: existence, stability, symmetry, parameters

The cylinder is the fixed point `g = 𝒢[𝓔(y, g, θ)]` in the sup norm on `|y| ≤ Y = a - κh`,
`|Im θ| < 1/2`, the limit `cylSol` of the iterations `cylIt` (`S5a`, `S5b`). All the constants are
explicit: `κ₂ = 1 + 640A`.

* `cylSol_props`: **the cylinder exists**, `|g| ≤ 8Ah ≤ κh/32`, the oscillating part is `≤ 8Ah/κ`.
* `cylSol_stab`: **stability**, `|g - g'| ≤ 12h(B₁ + B₂√h)` if the fields differ by
  `h(B₁ + B₂h/δ(y))`.
* `cylSol_odd`, `cylSol_pi`: the cylinder of an even field is odd, the period `π` is inherited.
* `cylSol_param`: **holomorphic dependence on a parameter**, jointly with `θ`.

The symmetries, the stability and the dependence on the parameter are proved for the iterations by
induction and pass to the limit.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics.Cyl

open Set Complex MeasureTheory Filter Topology Metric Separatrix.Borel Separatrix.Laplace
open scoped Real

/-- The standing hypotheses hold for `κ ≥ κ₂ = 1 + 640A`. -/
theorem s5_hyp {A κ h : ℝ} (hA : 0 < A) (hκ : 1 + 640 * A ≤ κ) (hh : 0 < h) (hh1 : h ≤ 1)
    (hκh : κ * h ≤ 1) : S5Hyp A κ h :=
  ⟨hA, by linarith, by linarith, hh, hh1, hκh⟩

/-- **The cylinder exists**: for `κ ≥ κ₂(A)` the iterations converge on `|y| ≤ Y = a - κh`, the
limit is a cylinder with `|g| ≤ Ch ≤ κh/32`, and its oscillating part is `O(h/κ)`. -/
theorem cylSol_props {A : ℝ} (hA : 0 < A) :
    ∃ κ₂ C : ℝ, 1 ≤ κ₂ ∧ 0 < C ∧ ∀ κ h : ℝ, κ₂ ≤ κ → 0 < h → h ≤ 1 → κ * h ≤ 1 →
      ∀ 𝓔 : ℝ → ℂ → ℂ → ℂ, CylField A (aSing - κ * h) h 𝓔 →
        IsCyl (C * h) h (aSing - κ * h) 𝓔 (cylSol h (aSing - κ * h) 𝓔) ∧ C * h ≤ κ * h / 32 ∧
        ∀ y : ℝ, |y| ≤ aSing - κ * h → ∀ θ ∈ strip (1 / 2),
          ‖cylSol h (aSing - κ * h) 𝓔 y θ - fcoeff (cylSol h (aSing - κ * h) 𝓔 y) 0‖
            ≤ C * h / κ := by
  refine ⟨1 + 640 * A, 8 * A, by linarith, by positivity, fun κ h hκ hh hh1 hκh 𝓔 hE => ?_⟩
  have H := s5_hyp hA hκ hh hh1 hκh
  have hκ0 := H.κ_pos
  obtain ⟨hS, hb, hfix⟩ := s5_sol H hE
  obtain ⟨hf, hfB⟩ := s5_comp' H hE hS fun y hy θ hθ => (hb y hy θ hθ).trans (s5_ball_le H)
  obtain ⟨-, hGd, hGm⟩ := Gcyl_props hh H.Y_pos hf
  refine ⟨⟨hb, hS.per, hS.holo, hS.cont, fun y hy θ hθ => ?_⟩, s5_ball_le H, fun y hy θ hθ => ?_⟩
  · have h1 : deriv (cylSol h (aSing - κ * h) 𝓔 y) θ
        = deriv (Gcyl h (aSing - κ * h)
            (fun y θ => 𝓔 y (cylSol h (aSing - κ * h) 𝓔 y θ) θ) y) θ := by
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [(s5_isOpen_strip (1 / 2)).mem_nhds hθ] with w hw
      exact hfix y hy w hw
    rw [h1]
    exact (hGd y hy θ hθ).congr (fun y' hy' => hfix y' (abs_le.mpr hy') θ hθ) (hfix y hy θ hθ)
  · have h1 := hGm y hy
    rw [← fcoeff_congr_real (F := cylSol h (aSing - κ * h) 𝓔 y)
      (fun x => hfix y hy x (s5_real_mem_strip x)) 0] at h1
    rw [h1, hfix y hy θ hθ]
    refine (Gcyl_bound hh H.Y_pos hf hfB hy hθ).trans ?_
    have h2 : 4 * h * (A * h / (κ * h)) = 4 * A * h / κ := by field_simp
    rw [h2]
    gcongr
    norm_num

/-- **Stability**: if two fields differ by `h(B₁ + B₂h/δ(y))`, the cylinders differ by
`Ch(B₁ + B₂√h)`. -/
theorem cylSol_stab {A : ℝ} (hA : 0 < A) :
    ∃ κ₂ C : ℝ, 1 ≤ κ₂ ∧ 0 < C ∧ ∀ κ h : ℝ, κ₂ ≤ κ → 0 < h → h ≤ 1 → κ * h ≤ 1 →
      ∀ 𝓔 𝓔' : ℝ → ℂ → ℂ → ℂ, CylField A (aSing - κ * h) h 𝓔 →
        CylField A (aSing - κ * h) h 𝓔' → ∀ B₁ B₂ : ℝ, 0 ≤ B₁ → 0 ≤ B₂ →
        (∀ y : ℝ, |y| ≤ aSing - κ * h → ∀ ζ ∈ ball (0 : ℂ) (dy y / 16), ∀ θ ∈ strip (1 / 2),
          ‖𝓔 y ζ θ - 𝓔' y ζ θ‖ ≤ h * (B₁ + B₂ * (h / dy y))) →
        ∀ y : ℝ, |y| ≤ aSing - κ * h → ∀ θ ∈ strip (1 / 2),
          ‖cylSol h (aSing - κ * h) 𝓔 y θ - cylSol h (aSing - κ * h) 𝓔' y θ‖
            ≤ C * h * (B₁ + B₂ * √h) := by
  refine ⟨1 + 640 * A, 12, by linarith, by norm_num,
    fun κ h hκ hh hh1 hκh 𝓔 𝓔' hE hE' B₁ B₂ hB₁ hB₂ hEE y hy θ hθ => ?_⟩
  have H := s5_hyp hA hκ hh hh1 hκh
  -- the bound of the difference of the iterations
  have hit : ∀ n : ℕ, ∀ y : ℝ, |y| ≤ aSing - κ * h → ∀ θ ∈ strip (1 / 2),
      ‖cylIt h (aSing - κ * h) 𝓔 n y θ - cylIt h (aSing - κ * h) 𝓔' n y θ‖
        ≤ 12 * h * (B₁ + B₂ * √h) := by
    intro n
    induction n with
    | zero =>
      intro y _ θ _
      change ‖(0 : ℂ) - 0‖ ≤ 12 * h * (B₁ + B₂ * √h)
      rw [sub_zero, norm_zero]
      positivity
    | succ n ih =>
      intro y hy θ hθ
      have h1 := s5_diff H hE hE' hB₁ hB₂ hEE (s5_it H hE n).1 (s5_it H hE' n).1
        (s5_it_le H hE n) (s5_it_le H hE' n) (by positivity) ih hy hθ
      refine h1.trans (le_of_eq ?_)
      ring
  exact le_of_tendsto ((s5_tendsto H hE hy hθ).1.sub (s5_tendsto H hE' hy hθ).1).norm
    (Eventually.of_forall fun n => hit n y hy θ hθ)

/-- The cylinder of an even field is odd. In particular `g(0, 0) = 0`. -/
theorem cylSol_odd {A : ℝ} (hA : 0 < A) :
    ∃ κ₂ : ℝ, 1 ≤ κ₂ ∧ ∀ κ h : ℝ, κ₂ ≤ κ → 0 < h → h ≤ 1 → κ * h ≤ 1 →
      ∀ 𝓔 : ℝ → ℂ → ℂ → ℂ, CylField A (aSing - κ * h) h 𝓔 →
        (∀ y : ℝ, |y| ≤ aSing - κ * h → ∀ ζ ∈ ball (0 : ℂ) (dy y / 16), ∀ θ ∈ strip (1 / 2),
          𝓔 (-y) (-ζ) (-θ) = 𝓔 y ζ θ) →
        ∀ y : ℝ, |y| ≤ aSing - κ * h → ∀ θ ∈ strip (1 / 2),
          cylSol h (aSing - κ * h) 𝓔 (-y) (-θ) = -cylSol h (aSing - κ * h) 𝓔 y θ := by
  refine ⟨1 + 640 * A, by linarith, fun κ h hκ hh hh1 hκh 𝓔 hE hev y hy θ hθ => ?_⟩
  have H := s5_hyp hA hκ hh hh1 hκh
  have hit : ∀ n : ℕ, ∀ y : ℝ, |y| ≤ aSing - κ * h → ∀ θ ∈ strip (1 / 2),
      cylIt h (aSing - κ * h) 𝓔 n (-y) (-θ) = -cylIt h (aSing - κ * h) 𝓔 n y θ := by
    intro n
    induction n with
    | zero => exact fun y _ θ _ => neg_zero.symm
    | succ n ih =>
      intro y hy θ hθ
      refine Gcyl_odd hh H.Y_pos (s5_comp' H hE (s5_it H hE n).1 (s5_it_le H hE n)).1
        (fun y hy θ hθ => ?_) hy hθ
      rw [ih y hy θ hθ]
      exact hev y hy _ (s5_mem_ball H hy (s5_it_le H hE n y hy θ hθ)) θ hθ
  refine tendsto_nhds_unique
    (s5_tendsto H hE (by rwa [abs_neg]) (s5_neg_mem_strip hθ)).1 ?_
  exact (s5_tendsto H hE hy hθ).1.neg.congr fun n => (hit n y hy θ hθ).symm

/-- The cylinder of a field with the period `π` in `θ` has the period `π`. -/
theorem cylSol_pi {A : ℝ} (hA : 0 < A) :
    ∃ κ₂ : ℝ, 1 ≤ κ₂ ∧ ∀ κ h : ℝ, κ₂ ≤ κ → 0 < h → h ≤ 1 → κ * h ≤ 1 →
      ∀ 𝓔 : ℝ → ℂ → ℂ → ℂ, CylField A (aSing - κ * h) h 𝓔 →
        (∀ y : ℝ, |y| ≤ aSing - κ * h → ∀ ζ ∈ ball (0 : ℂ) (dy y / 16), ∀ θ ∈ strip (1 / 2),
          𝓔 y ζ (θ + π) = 𝓔 y ζ θ) →
        ∀ y : ℝ, |y| ≤ aSing - κ * h → ∀ θ ∈ strip (1 / 2),
          cylSol h (aSing - κ * h) 𝓔 y (θ + π) = cylSol h (aSing - κ * h) 𝓔 y θ := by
  refine ⟨1 + 640 * A, by linarith, fun κ h hκ hh hh1 hκh 𝓔 hE hpi y hy θ hθ => ?_⟩
  have H := s5_hyp hA hκ hh hh1 hκh
  have hit : ∀ n : ℕ, ∀ y : ℝ, |y| ≤ aSing - κ * h → ∀ θ ∈ strip (1 / 2),
      cylIt h (aSing - κ * h) 𝓔 n y (θ + π) = cylIt h (aSing - κ * h) 𝓔 n y θ := by
    intro n
    induction n with
    | zero => exact fun y _ θ _ => rfl
    | succ n ih =>
      intro y hy θ hθ
      refine Gcyl_pi hh H.Y_pos (s5_comp' H hE (s5_it H hE n).1 (s5_it_le H hE n)).1
        (fun y hy θ hθ => ?_) hy hθ
      rw [ih y hy θ hθ]
      exact hpi y hy _ (s5_mem_ball H hy (s5_it_le H hE n y hy θ hθ)) θ hθ
  refine tendsto_nhds_unique (s5_tendsto H hE hy (s5_add_real_mem_strip hθ π)).1 ?_
  exact (s5_tendsto H hE hy hθ).1.congr fun n => (hit n y hy θ hθ).symm

/-- The iterations depend holomorphically on a parameter, jointly with `θ`. -/
theorem s5_it_param {A κ h : ℝ} (H : S5Hyp A κ h) {Z : Set ℂ} (hZ : IsOpen Z)
    {𝓔 : ℂ → ℝ → ℂ → ℂ → ℂ} (hE : ∀ w ∈ Z, CylField A (aSing - κ * h) h (𝓔 w))
    (hd : ∀ y : ℝ, |y| ≤ aSing - κ * h →
      DifferentiableOn ℂ (fun p : ℂ × ℂ × ℂ => 𝓔 p.1 y p.2.1 p.2.2)
        (Z ×ˢ (ball (0 : ℂ) (dy y / 16) ×ˢ strip (1 / 2)))) (n : ℕ) :
    ∀ y : ℝ, |y| ≤ aSing - κ * h →
      DifferentiableOn ℂ (fun p : ℂ × ℂ => cylIt h (aSing - κ * h) (𝓔 p.1) n y p.2)
        (Z ×ˢ strip (1 / 2)) := by
  induction n with
  | zero => exact fun y _ => differentiableOn_const (0 : ℂ)
  | succ n ih =>
    intro y hy
    have hf := fun w (hw : w ∈ Z) =>
      s5_comp' H (hE w hw) (s5_it H (hE w hw) n).1 (s5_it_le H (hE w hw) n)
    refine Gcyl_param H.hh H.Y_pos hZ
      (f := fun w y θ => 𝓔 w y (cylIt h (aSing - κ * h) (𝓔 w) n y θ) θ)
      (fun w hw => (hf w hw).1) (fun w hw => (hf w hw).2) (fun y hy => ?_) hy
    have h1 : DifferentiableOn ℂ
        (fun p : ℂ × ℂ => ((p.1, cylIt h (aSing - κ * h) (𝓔 p.1) n y p.2, p.2) : ℂ × ℂ × ℂ))
        (Z ×ˢ strip (1 / 2)) :=
      differentiableOn_fst.prodMk ((ih y hy).prodMk differentiableOn_snd)
    exact (hd y hy).comp (g := fun p : ℂ × ℂ × ℂ => 𝓔 p.1 y p.2.1 p.2.2) h1 fun p hp =>
      ⟨hp.1, s5_mem_ball H hy (s5_it_le H (hE p.1 hp.1) n y hy p.2 hp.2), hp.2⟩

/-- **The cylinder depends holomorphically on a parameter** `w`, jointly with `θ`. -/
theorem cylSol_param {A : ℝ} (hA : 0 < A) :
    ∃ κ₂ : ℝ, 1 ≤ κ₂ ∧ ∀ κ h : ℝ, κ₂ ≤ κ → 0 < h → h ≤ 1 → κ * h ≤ 1 →
      ∀ Z : Set ℂ, IsOpen Z → ∀ 𝓔 : ℂ → ℝ → ℂ → ℂ → ℂ,
        (∀ w ∈ Z, CylField A (aSing - κ * h) h (𝓔 w)) →
        (∀ y : ℝ, |y| ≤ aSing - κ * h →
          DifferentiableOn ℂ (fun p : ℂ × ℂ × ℂ => 𝓔 p.1 y p.2.1 p.2.2)
            (Z ×ˢ (ball (0 : ℂ) (dy y / 16) ×ˢ strip (1 / 2)))) →
        ∀ y : ℝ, |y| ≤ aSing - κ * h →
          DifferentiableOn ℂ (fun p : ℂ × ℂ => cylSol h (aSing - κ * h) (𝓔 p.1) y p.2)
            (Z ×ˢ strip (1 / 2)) := by
  refine ⟨1 + 640 * A, by linarith, fun κ h hκ hh hh1 hκh Z hZ 𝓔 hE hd y hy => ?_⟩
  have H := s5_hyp hA hκ hh hh1 hκh
  have hst := s5_isOpen_strip (1 / 2)
  -- a bounded function holomorphic in each variable is analytic
  have han : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => cylSol h (aSing - κ * h) (𝓔 p.1) y p.2)
      (Z ×ˢ strip (1 / 2)) := by
    refine osgood2_of_bounded (hZ.prod hst) (B := 8 * A * h)
      (fun p hp => (s5_sol H (hE p.1 hp.1)).2.1 y hy p.2 hp.2) (fun p hp => ?_) fun p hp => ?_
    · have h1 : TendstoUniformlyOn
          (fun (n : ℕ) (w : ℂ) => cylIt h (aSing - κ * h) (𝓔 w) n y p.2)
          (fun w : ℂ => cylSol h (aSing - κ * h) (𝓔 w) y p.2) atTop Z :=
        s5_tendstoUniformlyOn fun n w hw => (s5_tendsto H (hE w hw) hy hp.2).2 n
      have h2 : DifferentiableOn ℂ (fun w : ℂ => cylSol h (aSing - κ * h) (𝓔 w) y p.2) Z :=
        h1.tendstoLocallyUniformlyOn.differentiableOn
          (Eventually.of_forall fun n =>
            (s5_it_param H hZ hE hd n y hy).comp (f := fun w : ℂ => (w, p.2)) (by fun_prop)
              fun w hw => ⟨hw, hp.2⟩) hZ
      exact h2.differentiableAt (hZ.mem_nhds hp.1)
    · exact ((s5_sol H (hE p.1 hp.1)).1.holo y hy).differentiableAt (hst.mem_nhds hp.2)
  exact han.differentiableOn

end Separatrix.Dynamics.Cyl
