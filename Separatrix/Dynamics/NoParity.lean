module

public import Separatrix.Dynamics.SharpnessHalf

/-!
# The bound of the determinant for a background without parity

An addition to the paper, used in `Dynamics/HalfFactor.lean`. If the background is not `π`-periodic
in the fast angle, the odd harmonics of the straightened difference `X` are not small with the weak
amplitude, but they are still exponentially small. This gives `|F| ≤ C (|∂²_x 𝒟(0, 0)| + L_h) L_h`
for weak amplitudes `|τ| ≤ c₀h` (compare `Two.half_bound_gen`).

* `entries_of_transport`: `entries_of_transport_parity` without the assumption of parity.
* `Two.half_core_np`, `Two.half_bound_np`: **the bound of the determinant**.
-/

@[expose] public section

noncomputable section

namespace Separatrix.Dynamics

open Complex Set Filter Topology Metric Separatrix.Laplace
open scoped Real

/-- **The determinant from the transport equation**, without the assumption of parity (the proof is
that of `entries_of_transport_parity`, with the trivial bound of `X(y, β) - X(y, Sβ)`). -/
theorem entries_of_transport {ρ a h κ₀ ν AE A0 εE ς B η : ℝ} (hρ : 0 ≤ ρ) (hh : 0 < h)
    (hh4 : h ≤ 1 / 4) (hη4 : η ≤ 1 / 4) (hκ : 2 ≤ κ₀) (hyS : κ₀ * h < a) {EB : ℤ → ℝ → ℂ}
    {E1 : ℤ × ℤ → ℝ → ℂ}
    (hEB : FinNormj ρ a h 1 (a - κ₀ * h) EB) (hA : normRj ρ a h 1 (a - κ₀ * h) EB ≤ AE)
    (hE1 : FinNorm ρ (a - κ₀ * h) E1) (hε : normR ρ (a - κ₀ * h) E1 ≤ εE)
    (hAκ : 40 * AE ≤ κ₀) (hsmall : AE / κ₀ + εE ≤ 1 / 8) (hεh : εE ≤ η * h)
    (hν : |ν| ≤ 1 / h) (hς : 0 < ς) (hβ : 18 * AE / κ₀ + 4 * a * η ≤ ς / 8) (hρς : 4 * ς < ρ)
    (hA0 : 0 ≤ A0)
    (hmean : ∀ v ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), ‖EB 0 v‖ ≤ A0 * (h / dlt a v) ^ 2)
    (hκW : 2 * (A0 + 20 * AE ^ 2) ≤ κ₀) (h8a : 8 * a * η ≤ 1)
    (hν' : |ν| * (a + h) ≤ (ρ - 3 * ς) / 2)
    (hε₀ : 18 * AE * (h / a) + 4 * a * η ≤ (ρ - 3 * ς) / 16)
    (hL : (ρ - 3 * ς) / 2 + 2 ≤ (a - κ₀ * h) / h)
    {𝒟 : ℝ → ℂ × ℂ → ℂ} {L : ℝ → ℂ × ℂ → ℝ × (ℂ × ℂ) →L[ℝ] ℂ}
    {Dα : ℝ → ℂ × ℂ → ℂ × ℂ →L[ℂ] ℂ}
    (hpde : ∀ y ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h), ∀ α ∈ polyStrip (ρ - ς),
      HasFDerivAt (fun p : ℝ × (ℂ × ℂ) => 𝒟 p.1 p.2) (L y α) (y, α) ∧
      HasFDerivAt (𝒟 y) (Dα y α) α ∧
      (1 + evalF (embF EB + E1) y α) * (-I * L y α (1, 0))
        + Dα y α ((ν : ℂ), ((1 / h : ℝ) : ℂ)) = 0)
    (hB : ∀ y ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h), ∀ α ∈ polyStrip (ρ - ς), ‖𝒟 y α‖ ≤ B)
    (hper : ∀ y ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h), ∀ α ∈ polyStrip (ρ - ς),
      𝒟 y (α.1, α.2 + 2 * π) = 𝒟 y α)
    (hcrit : fderiv ℂ (𝒟 0) 0 = 0) {e : ℝ}
    (he : cEnt (ρ - 3 * ς) * (2 * B
      + B * Real.exp (2 + (ρ - 3 * ς) / 2) * Real.exp (-((a - κ₀ * h) / h)))
        * Real.exp (-((a - κ₀ * h) / h)) ≤ e) :
    ‖(hessM (𝒟 0) 0).det‖ ≤ 25 * ‖hessM (𝒟 0) 0 0 0‖ * e + 50 * e ^ 2 ∧
      ‖hessM (𝒟 0) 0 1 1‖ ≤ ‖hessM (𝒟 0) 0 0 0‖ + 6 * e := by
  have hκ0 : 0 < κ₀ := by linarith
  obtain ⟨HB, H1, hHB, hfixB, hbB, hH1, hfix1, hb1, hgb, 𝔞, h𝔞, h𝔞per, hitem⟩ :=
    lemma_7_2_item_5_pde_eta (ν := ν) hρ hh hh4 hη4 hκ hyS.le hEB hA hE1 hε hAκ hsmall hεh hν hς hβ
  have hW0le := fun (y : ℝ) (hy : y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h)) =>
    norm_W0_full_le (ν := ν) hρ hh hh4 hκ hyS.le hEB hA hE1 hε hAκ (hεh.trans (by nlinarith))
      hHB hbB hH1 hb1 hA0 hmean hy
  obtain ⟨r, hr⟩ : ∃ r, r = ρ - 3 * ς := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; linarith
  rw [← hr] at hν' hε₀ hL he
  have hySp : 0 < a - κ₀ * h := by linarith
  have h0I : (0 : ℝ) ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h) := ⟨by linarith, hySp⟩
  have h0Ic := Ioo_subset_Icc_self h0I
  have ha0 : 0 < a := by nlinarith
  have hAE0 : 0 ≤ AE := by
    have hw : ∀ {j : ℕ}, ∀ y ∈ Icc (-(a - κ₀ * h)) (a - κ₀ * h), 0 ≤ (dlt a y / h) ^ j :=
      fun y hy => (wpow_pos hh hκ0 hy).le
    exact (normRj_nonneg hySp.le hw hEB).trans hA
  -- `X(y, β) = 𝒟(y, 𝔞_y(β))`
  have hpdeX := hitem 𝒟 (fun _ _ => 0) L Dα hpde
  have h𝔞m : ∀ y ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h), ∀ β ∈ polyStrip r,
      𝔞 y β ∈ polyStrip (ρ - ς) := fun y hy β hβ' =>
    ((h𝔞 y (Ioo_subset_Icc_self hy)).1 β (hr ▸ hβ')).1
  have hXper : ∀ y ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h), ∀ β ∈ polyStrip r,
      𝒟 y (𝔞 y (β.1, β.2 + 2 * π)) = 𝒟 y (𝔞 y β) := by
    intro y hy β hβ'
    have h1 := h𝔞per y (Ioo_subset_Icc_self hy) β (hr ▸ hβ') (0, 1)
    have e : β + angShift (0, 1) = (β.1, β.2 + 2 * π) := by ext <;> simp [angShift]
    have e' : 𝔞 y β + angShift (0, 1) = ((𝔞 y β).1, (𝔞 y β).2 + 2 * π) := by
      ext <;> simp [angShift]
    rw [e, e'] at h1
    rw [h1]
    exact hper y hy _ (h𝔞m y hy β hβ')
  obtain ⟨MH, hMH⟩ := (isCompact_Icc (a := -(a - κ₀ * h))
    (b := a - κ₀ * h)).exists_bound_of_continuousOn (f := fun y => (embF HB + H1) 0 y) (by
      have h1 : Continuous fun y => (embF HB + H1) 0 y := by
        have h2 : (fun y => (embF HB + H1) 0 y) = fun y => HB 0 y + H1 0 y := by
          funext y
          simp [embF]
        rw [h2]
        exact (hHB.cont 0).add (hH1.cont 0)
      exact h1.continuousOn)
  have h00r : (0 : ℂ × ℂ) ∈ polyStrip r := ⟨by simpa using hr0, by simpa using hr0⟩
  have hW0b : ∀ y ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h), ‖gOp (ν, 1 / h) (a - κ₀ * h)
      (-convF (a - κ₀ * h) (embF EB + E1) (oneF + (embF HB + H1))) 0 y‖ ≤ h := by
    intro y hy
    refine (hW0le y (Ioo_subset_Icc_self hy)).trans ?_
    have h1 : (A0 + 20 * AE ^ 2) * h / κ₀ ≤ h / 2 := by
      rw [div_le_iff₀ hκ0]
      nlinarith
    have h2 : 4 * a * εE ≤ h / 2 := by
      calc 4 * a * εE ≤ 4 * a * (η * h) := by gcongr
        _ = (8 * a * η) * h / 2 := by ring
        _ ≤ 1 * h / 2 := by gcongr
        _ = h / 2 := by ring
    linarith
  have hνr : |ν| * (a - κ₀ * h + h) ≤ r / 2 := by
    refine (mul_le_mul_of_nonneg_left ?_ (abs_nonneg ν)).trans hν'
    have : 0 ≤ κ₀ * h := by positivity
    linarith
  have hpdeX' : ∀ y ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h), ∀ β ∈ polyStrip r, ∃ Xy : ℂ,
      ∃ DX : ℂ × ℂ →L[ℂ] ℂ, HasDerivAt (fun y' => 𝒟 y' (𝔞 y' β)) Xy y ∧
        HasFDerivAt (fun β' => 𝒟 y (𝔞 y β')) DX β ∧
        -I * Xy + (1 + (embF HB + H1) 0 y) * DX ((ν : ℂ), ((1 / h : ℝ) : ℂ)) = 0 := by
    intro y hy β hβ'
    obtain ⟨-, Xy, DX, h1, h2, h3⟩ := hpdeX y hy β (hr ▸ hβ')
    refine ⟨Xy, DX, h1, h2, ?_⟩
    rw [zero_div] at h3
    rw [← h3]
    linear_combination ((embF HB + H1) 0 y * DX ((ν : ℂ), ((1 / h : ℝ) : ℂ))) * I_mul_I
  -- the Fourier coefficients of `X(0, β₁, ·)`
  have hfc := fun (β₁ : ℂ) (hβ₁ : |β₁.im| < r / 2) (n : ℤ) =>
    fcoeff_slow_bound (X := fun y β => 𝒟 y (𝔞 y β)) (H₀ := fun y => (embF HB + H1) 0 y)
      (W₀ := fun y => gOp (ν, 1 / h) (a - κ₀ * h)
        (-convF (a - κ₀ * h) (embF EB + E1) (oneF + (embF HB + H1))) 0 y)
      (yS := a - κ₀ * h) (ν := ν) (B := B) (MH := MH) hr0 hySp hh
      (fun y hy β hβ' => hB y hy _ (h𝔞m y hy β hβ')) hXper
      hpdeX'
      (by simp [gOp, gMode, lamK, gStart])
      (fun y hy => (hpdeX y hy 0 (hr ▸ h00r)).1)
      hW0b
      (fun y hy => hMH y (Ioo_subset_Icc_self hy))
      hνr hβ₁ n
  -- the difference `Y(y, β) = X(y, β) - X(y, Sβ)`
  have hYb : ∀ y ∈ Ioo (-(a - κ₀ * h)) (a - κ₀ * h), ∀ β ∈ polyStrip r,
      ‖𝒟 y (𝔞 y β) - 𝒟 y (𝔞 y (shPi β))‖ ≤ 2 * B := fun y hy β hβ' => by
    have h1 := hB y hy _ (h𝔞m y hy β hβ')
    have h2 := hB y hy _ (h𝔞m y hy _ (shPi_mem hβ'))
    have h3 := norm_sub_le (𝒟 y (𝔞 y β)) (𝒟 y (𝔞 y (shPi β)))
    linarith
  have hfcY := fun (β₁ : ℂ) (hβ₁ : |β₁.im| < r / 2) (n : ℤ) =>
    fcoeff_slow_bound_shPi (X := fun y β => 𝒟 y (𝔞 y β)) (H₀ := fun y => (embF HB + H1) 0 y)
      (W₀ := fun y => gOp (ν, 1 / h) (a - κ₀ * h)
        (-convF (a - κ₀ * h) (embF EB + E1) (oneF + (embF HB + H1))) 0 y)
      (yS := a - κ₀ * h) (ν := ν) (B₂ := 2 * B) (MH := MH) hr0 hySp hh
      hYb hXper hpdeX' (by simp [gOp, gMode, lamK, gStart])
      (fun y hy => (hpdeX y hy 0 (hr ▸ h00r)).1) hW0b
      (fun y hy => hMH y (Ioo_subset_Icc_self hy)) hνr hβ₁ n
  -- `𝒟(0, ·)` and `X(0, ·)` are analytic
  have h𝒟an : AnalyticOnNhd ℂ (𝒟 0) (polyStrip (ρ - ς)) := by
    refine osgood2 (isOpen_polyStrip _) (fun α hα =>
      (hpde 0 h0I α hα).2.1.continuousAt.continuousWithinAt) (fun α hα => ?_) (fun α hα => ?_)
    · exact (hasDerivAt_dir2_fst (hpde 0 h0I α hα).2.1.differentiableAt).differentiableAt
    · exact (hasDerivAt_dir2_snd (hpde 0 h0I α hα).2.1.differentiableAt).differentiableAt
  have h𝔞0an : AnalyticOnNhd ℂ (𝔞 0) (polyStrip r) := hr ▸ (h𝔞 0 h0Ic).2.1
  have hXan : AnalyticOnNhd ℂ (fun β => 𝒟 0 (𝔞 0 β)) (polyStrip r) := fun β hβ' =>
    (h𝒟an _ (h𝔞m 0 h0I β hβ')).comp (h𝔞0an β hβ')
  -- item 2: `det ∂²𝒟₀(0) = (det ∂𝔟₀)² det ∂²X(β₀)`
  have hdlt : dlt a 0 = a := by simp [dlt]
  obtain ⟨X, hXdef⟩ : ∃ X, X = WnzFam h (a - κ₀ * h) ν EB HB E1 H1 := ⟨_, rfl⟩
  have hb0 : ∀ α ∈ polyStrip ρ, ‖gAngle h ν X 0 α‖ ≤ 18 * AE * (h / a) + 4 * a * η := by
    intro α hα
    have := hgb 0 h0Ic α hα
    rwa [hdlt, ← hXdef] at this
  have hε₀8 : 18 * AE * (h / a) + 4 * a * η ≤ ς / 8 := by
    have e1 : h / a ≤ 1 / κ₀ := by
      rw [div_le_div_iff₀ ha0 hκ0]
      linarith
    have e2 : 18 * AE * (h / a) ≤ 18 * AE / κ₀ := by
      rw [div_eq_mul_one_div (18 * AE) κ₀]
      exact mul_le_mul_of_nonneg_left e1 (by linarith)
    linarith
  have hsep : (∀ α₂ : ℂ, |α₂.im| < ρ →
      DifferentiableOn ℂ (fun w => gAngle h ν X 0 (w, α₂)) {w : ℂ | |w.im| < ρ}) ∧
      ∀ α₁ : ℂ, |α₁.im| < ρ →
        DifferentiableOn ℂ (fun w => gAngle h ν X 0 (α₁, w)) {w : ℂ | |w.im| < ρ} := by
    rw [hXdef]
    exact gAngle_sep (h := h) (ν := ν) (finNorm_wnzFam hρ hh hκ0 hyS.le ν hEB hE1 hHB hH1) h0Ic
  have h0ρ : (0 : ℂ × ℂ) ∈ polyStrip (ρ - ς) := by
    have : 0 < ρ - ς := by linarith
    exact ⟨by simpa using this, by simpa using this⟩
  obtain ⟨-, hdet, hn0, hfd⟩ := lemma_7_3_item2_matrix hς hε₀8 hρς hsep.1 hsep.2 hb0
    (𝔞 := 𝔞 0) (fun α hα h1 => by
      rw [hXdef] at h1 ⊢
      exact (h𝔞 0 h0Ic).2.2.1 α hα h1) (h𝔞 0 h0Ic).2.1 (h𝒟an 0 h0ρ) hcrit
  -- `β₀ ∈ 𝕋²_{r/8}`
  have hβ₀ : (0 : ℂ × ℂ) - gAngle h ν X 0 0 ∈ polyStrip (r / 8) := by
    have h1 := (norm_fst_le _).trans (hn0.trans hε₀)
    have h2 := (norm_snd_le _).trans (hn0.trans hε₀)
    exact ⟨lt_of_le_of_lt ((Complex.abs_im_le_norm _).trans h1) (by linarith),
      lt_of_le_of_lt ((Complex.abs_im_le_norm _).trans h2) (by linarith)⟩
  obtain ⟨he01, he10, he11⟩ := hessM_entries_parity (X₀ := fun β => 𝒟 0 (𝔞 0 β))
    (L := (a - κ₀ * h) / h) (B := B) (B₂ := 2 * B) hr0 hXan
    (fun β hβ' => hB 0 h0I _ (h𝔞m 0 h0I β hβ')) (fun β hβ' => hXper 0 h0I β hβ') hL
    (fun β₁ hβ₁ n => by
      refine (hfc β₁ hβ₁ n).trans (le_of_eq ?_)
      rw [mul_div_assoc])
    (fun β₁ hβ₁ n => by
      refine (hfcY β₁ hβ₁ n).trans (le_of_eq ?_)
      rw [mul_div_assoc |(n : ℝ)|])
    ((norm_nonneg _).trans (hYb 0 h0I 0 h00r)) hβ₀
  have hg0 : DifferentiableAt ℂ (gAngle h ν X 0) 0 :=
    (angle_analyticOnNhd hς hε₀8 hsep.1 hsep.2 hb0 0 h0ρ).differentiableAt
  have hjac := jacM_entries_le hg0 (hfd.trans (by
    rw [div_le_iff₀ hς]
    linarith))
  exact det_le_of_conj hdet hjac (he01.trans he) (he10.trans he) (he11.trans he)

namespace Two

section

variable {D : Set ℂ} {κ₀ : ℝ}

/-- `half_core` for a background without parity. -/
theorem half_core_np {c : ℂ → ℤ × ℤ → ℂ} {K : ℂ → ℂ × ℂ → ℂ}
    (hmean0 : c 0 0 = 0) (hfst0 : ∀ k : ℤ × ℤ, k.1 ≠ 0 → c 0 k = 0)
    (hKn : ∀ τ α, K τ (-α) = K τ α)
    {κ κ₀ h ν ν₀ C η AE A0 CB CE : ℝ} {τ : ℂ} {S S' S₀ S₀' s : ℤ × ℤ → ℝ} (hh : 0 < h)
    (hC : 0 < C) (hη0 : 0 < η) (hηa : 512 * aSing * η ≤ 1) (hη4 : η ≤ 1 / 4)
    (hAE : AE = 2 * aSing * C) (hA0 : A0 = 2 * aSing ^ 2 * C ^ 2)
    (hCB : CB = 8 * C + 32 * aSing ^ 3 * C) (hκ01 : κ + 1 ≤ κ₀) (hκ2 : 2304 * AE ≤ κ₀)
    (hκ3 : 2 * (A0 + 20 * AE ^ 2) ≤ κ₀) (hκ4 : 3 ≤ κ₀) (hs1 : 4 * h ≤ 1) (_hs3 : 32 * ν₀ * h ≤ 1)
    (hs5 : ν₀ * (aSing + 1) * h ≤ 5 / 16) (hs7 : 18 * AE / aSing * h ≤ 4 / 128)
    (hs8 : (3 + κ₀) * h ≤ aSing) (hs9 : ν₀ * h ≤ 1) (hν : |ν| ≤ ν₀ * h)
    (hτη : CE * ‖τ‖ ≤ η * h) (hτh : ‖τ‖ ≤ h) (hnS : nrmS 1 S ≤ C * (h + h)) (hnS' : nrmS 1 S' ≤ C)
    (hnS₀ : nrmS 1 S₀ ≤ C * (h + 0))
    (hone : ∀ τ' : ℂ, ‖τ'‖ ≤ h → Modes (c τ') (ν, 1 / h) (Dloc 1 ∪ Dout 2 κ h) 1 S S' ∧
      IsSol (K τ') (ν, 1 / h) (Dloc 1 ∪ Dout 2 κ h) 1 (nrmS 1 S) (nrmS 1 S')
        (TF (c τ') (ν, 1 / h)) ∧
      ∀ p ∈ (Dloc 1 ∪ Dout 2 κ h) ×ˢ polyStrip 1,
        dirD (1, 0, 0) (TF (c τ') (ν, 1 / h)) p = wF (c τ') (ν, 1 / h) p)
    (H₀ : Modes (c 0) (ν, 1 / h) (Dloc 1 ∪ Dout 2 κ h) 1 S₀ S₀')
    (hpar : ∀ k, ∀ u ∈ Dloc 1 ∪ Dout 2 κ h,
      DifferentiableOn ℂ (fun τ => WT (c τ) (ν, 1 / h) k u) (ball 0 h))
    (hss : Summable fun k => wtS 1 k * s k) (hsn : nrmS 1 s ≤ CE * ‖τ‖)
    (hs : ∀ k, ∀ u ∈ Dloc 1 ∪ Dout 2 κ h, ‖WT (c τ) (ν, 1 / h) k u
      - WT (c 0) (ν, 1 / h) k u‖ ≤ ‖psi0 u‖ ^ 2 * s k)
    {e : ℝ} (he : cEnt (1 - 3 * (1 / 8)) * (2 * (CB / h)
        + CB / h * Real.exp (2 + (1 - 3 * (1 / 8)) / 2) * Real.exp (-((aSing - κ₀ * h) / h)))
          * Real.exp (-((aSing - κ₀ * h) / h)) ≤ e) :
    ‖(hessM (Dsym (TF (c τ) (ν, 1 / h)) 0) 0).det‖
        ≤ 25 * ‖hessM (Dsym (TF (c τ) (ν, 1 / h)) 0) 0 0 0‖ * e + 50 * e ^ 2 ∧
      ‖hessM (Dsym (TF (c τ) (ν, 1 / h)) 0) 0 1 1‖
        ≤ ‖hessM (Dsym (TF (c τ) (ν, 1 / h)) 0) 0 0 0‖ + 6 * e := by
  have ha := aSing_pos
  have ha1 : 1 ≤ aSing := one_le_aSing
  have ha2 : aSing ≤ 2 := by
    unfold aSing
    linarith [Real.pi_le_four]
  have hAE0 : 0 ≤ AE := by rw [hAE]; positivity
  have hA00 : 0 ≤ A0 := by rw [hA0]; positivity
  have hκ0 : 0 < κ₀ := by linarith
  have hh1 : h ≤ 1 := by linarith
  have hκa : κ₀ * h < aSing := by nlinarith
  obtain ⟨Hτ, hIs, hwF⟩ := hone τ hτh
  obtain ⟨H0, -, -⟩ := hone 0 (by rw [norm_zero]; exact hh.le)
  -- the segment
  have hseg : ∀ y : ℝ, |y| ≤ aSing - κ₀ * h → (y : ℂ) * I ∈ Dloc 1 ∪ Dout 2 κ h := by
    intro y hy
    refine seg_mem_D two_pos (lt_of_le_of_lt hy ?_)
    have : (κ + 1) * h ≤ κ₀ * h := mul_le_mul_of_nonneg_right hκ01 hh.le
    linarith
  have hymem : ∀ y ∈ Ioo (-(aSing - κ₀ * h)) (aSing - κ₀ * h), |y| ≤ aSing - κ₀ * h ∧
      |y| < aSing := fun y hy => by
    have h1 : |y| ≤ aSing - κ₀ * h := (abs_lt.mpr ⟨hy.1, hy.2⟩).le
    refine ⟨h1, lt_of_le_of_lt h1 ?_⟩
    have := mul_pos hκ0 hh
    linarith
  obtain ⟨⟨hEB, hEBn⟩, -, hmean⟩ := seg_hyp (c := fun τ => c τ) (A := 0) (η := η) (τ := 0)
    hh isOpen_D (by linarith) hκa hC le_rfl hmean0 (by rw [mul_zero]; positivity) (by simp)
    (by simpa using hh) hnS hnS₀ (fun τ' hτ' => (hone τ' hτ').1) H₀ hpar hseg
  obtain ⟨hE1, hE1n⟩ := E1t_norm_psi hh hκ0 hκa hss hseg (Hτ.holoW isOpen_D) (H0.holoW isOpen_D) hs
  have hTr := fun (y : ℝ) (hy : y ∈ Ioo (-(aSing - κ₀ * h)) (aSing - κ₀ * h)) (α : ℂ × ℂ)
      (hα : α ∈ polyStrip (1 - 1 / 8)) =>
    seg_transport (c := fun τ => c τ) hh hh1 (by linarith) hC hfst0 (hKn τ) hnS
      hnS' Hτ hIs hwF hseg hy (polyStrip_mono (by norm_num) hα)
  rw [← hAE] at hEBn
  rw [← hA0] at hmean
  rw [← hCB] at hTr
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := small_conditions hh hs1 hη0 hηa hη4 hκ2 hκ4 hν hs5 hs7
    hs8 hs9 hκ3
  have h0 : ((0 : ℝ) : ℂ) * I = 0 := by simp
  have hdet := entries_of_transport (B := CB / h) (εE := CE * ‖τ‖) (η := η)
    (𝒟 := fun y : ℝ => Dsym (TF (c τ) (ν, 1 / h)) ((y : ℂ) * I))
    zero_le_one hh (by linarith) hη4 (by linarith) hκa hEB hEBn hE1
    (hE1n.trans hsn) (by linarith) (by linarith) hτη c2 (by norm_num) c3 (by norm_num) hA00 hmean
    c4 c5 c6 c7 c8
    (fun y hy α hα => (hTr y hy α hα).1) (fun y hy α hα => (hTr y hy α hα).2)
    (fun y _ α _ => Dsym_TF_periodic _ _ _ α)
    (by
      rw [h0]
      exact fderiv_even_zero (Dsym_zero_neg _)) he
  rw [h0] at hdet
  exact hdet

/-- **The bound of the determinant for a family of profiles with an arbitrary background.** The
notation is that of `half_bound_gen`: `|det D| ≤ C' (|D₁₁| + L_h) L_h` and
`|D₂₂| ≤ |D₁₁| + C' L_h` for `|τ| ≤ c₀h`. -/
theorem half_bound_np {K₀ C Φ ν₀ : ℝ} (hK₀ : 1 ≤ K₀) (hC : 0 < C) (hΦ : 0 ≤ Φ) :
    ∃ κ c₀ C' h₁ : ℝ, 2 * K₀ ≤ κ ∧ 0 < c₀ ∧ 0 ≤ C' ∧ 0 < h₁ ∧ ∀ h : ℝ, 0 < h → h < h₁ →
      κ * h ≤ 1 ∧ h ≤ 1 ∧ ∀ ν : ℝ, |ν| ≤ ν₀ * h → ∀ (c : ℂ → ℤ × ℤ → ℂ) (K : ℂ → ℂ × ℂ → ℂ),
        HalfFam C κ Φ h ν c K → ∀ τ : ℂ, ‖τ‖ ≤ c₀ * h →
          ‖(hessM (Dsym (TF (c τ) (ν, 1 / h)) 0) 0).det‖
              ≤ C' * (‖hessM (Dsym (TF (c τ) (ν, 1 / h)) 0) 0 0 0‖ + Lh h) * Lh h ∧
            ‖hessM (Dsym (TF (c τ) (ν, 1 / h)) 0) 0 1 1‖
              ≤ ‖hessM (Dsym (TF (c τ) (ν, 1 / h)) 0) 0 0 0‖ + C' * Lh h := by
  have ha := aSing_pos
  have ha1 : 1 ≤ aSing := one_le_aSing
  obtain ⟨Cw, Cw', hCw, hCw', hweak⟩ := half_weak
  -- the constants
  obtain ⟨CE, hCE⟩ : ∃ x, x = Cw * Φ := ⟨_, rfl⟩
  have hCE0 : 0 ≤ CE := by rw [hCE]; positivity
  obtain ⟨κ₁, hκ₁⟩ : ∃ x, x = 2 * K₀ + 4 * Cw' * C := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ x, x = 1 / (512 * aSing) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hηa : 512 * aSing * η ≤ 1 := by
    rw [hη]
    field_simp
    exact le_rfl
  have hη4 : η ≤ 1 / 4 := by nlinarith
  obtain ⟨AE, hAE⟩ : ∃ x, x = 2 * aSing * C := ⟨_, rfl⟩
  obtain ⟨A0, hA0⟩ : ∃ x, x = 2 * aSing ^ 2 * C ^ 2 := ⟨_, rfl⟩
  obtain ⟨κ₀, hκ₀⟩ : ∃ x, x = κ₁ + 4 + 2304 * AE + 2 * (A0 + 20 * AE ^ 2) := ⟨_, rfl⟩
  obtain ⟨CB, hCB⟩ : ∃ x, x = 8 * C + 32 * aSing ^ 3 * C := ⟨_, rfl⟩
  have hAE0 : 0 ≤ AE := by rw [hAE]; positivity
  have hA00 : 0 ≤ A0 := by rw [hA0]; positivity
  have hCB0 : 0 ≤ CB := by rw [hCB]; positivity
  have hP0 : 0 < 4 * Cw' * C := by positivity
  have hP2 : 0 ≤ 2 * (A0 + 20 * AE ^ 2) := by positivity
  have hκ10 : 2 ≤ κ₁ := by linarith
  have hκ01 : κ₁ + 1 ≤ κ₀ := by linarith
  have hκ2 : 2304 * AE ≤ κ₀ := by linarith
  have hκ3 : 2 * (A0 + 20 * AE ^ 2) ≤ κ₀ := by linarith
  have hκ4 : 3 ≤ κ₀ := by linarith
  -- small `h`
  obtain ⟨h₁, hh₁, hsmall⟩ := exists_threshold (((eventually_mul_le 4 one_pos).and
    ((eventually_mul_le κ₁ one_pos).and (eventually_mul_le (32 * ν₀) one_pos))).and
    ((eventually_mul_le (ν₀ * (aSing + 1)) (by norm_num : (0 : ℝ) < 5 / 16)).and
      ((eventually_mul_le (18 * AE / aSing) (by norm_num : (0 : ℝ) < 4 / 128)).and
        ((eventually_mul_le (3 + κ₀) ha).and (eventually_mul_le ν₀ one_pos)))))
  obtain ⟨C₄, hC₄⟩ : ∃ x, x = cEnt (1 - 3 * (1 / 8)) * Real.exp κ₀
      * (2 * CB + CB * Real.exp 3 * Real.exp κ₀) := ⟨_, rfl⟩
  have hC₄0 : 0 ≤ C₄ := by
    have := cEnt_nonneg (1 - 3 * (1 / 8))
    rw [hC₄]
    positivity
  refine ⟨κ₁, min (1 / 4) (η / (CE + 1)), 50 * (C₄ + C₄ ^ 2), h₁, by linarith, by positivity,
    by positivity, hh₁, ?_⟩
  intro h hh hlt
  obtain ⟨⟨hs1, hs2, hs3⟩, hs5, hs7, hs8, hs9⟩ := hsmall h hh hlt
  have hh1 : h ≤ 1 := by linarith
  refine ⟨hs2, hh1, fun ν hν c K H τ hτ => ?_⟩
  have hκ₁h : 0 < κ₁ * h := by positivity
  have hτ4 : ‖τ‖ ≤ 1 / 4 * h :=
    hτ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hh.le)
  have hτη : CE * ‖τ‖ ≤ η * h := by
    have h1 : ‖τ‖ ≤ η / (CE + 1) * h :=
      hτ.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hh.le)
    calc CE * ‖τ‖ ≤ (CE + 1) * (η / (CE + 1) * h) :=
          mul_le_mul (by linarith) h1 (norm_nonneg _) (by linarith)
      _ = η * h := by field_simp
  have hτh : ‖τ‖ ≤ h := by linarith
  have hτ2 : ‖τ‖ < h / 2 := by linarith
  obtain ⟨S, S', hnS, hnS', hone, hpar⟩ := H.sol
  obtain ⟨S₀, S₀', hnS₀, H₀⟩ := H.sol₀
  have h0D : (0 : ℂ) ∈ Dloc 1 ∪ Dout 2 κ₁ h := by
    have := seg_mem_D (ϱ₁ := 1) (ϱ₂ := 2) (κ₁ := κ₁) (h := h) two_pos (y := 0) (by
      rw [abs_zero]
      nlinarith)
    simpa using this
  obtain ⟨s, t, hs0, hss, hsn, hs, hts, htn, htb⟩ := hweak κ₁ h ν C Φ c τ S S' hh hκ₁h hs2
    (by linarith) hnS hnS' (H.diff τ) (fun τ' hτ' => (hone τ' hτ').1) (fun k => (hpar k 0 h0D).2)
    h0D hτ2
  rw [← hCE] at hsn
  have hL0 := (Lh_pos hh).le
  have hκ₀0 : 0 ≤ κ₀ := by linarith
  have hd1 := half_core_np H.mean H.zero_fst H.even hh hC hη0 hηa hη4 hAE hA0 hCB
    hκ01 hκ2 hκ3 hκ4 hs1 hs3 hs5 hs7 hs8 hs9 hν hτη hτh hnS hnS' hnS₀ hone H₀
    (fun k u hu => (hpar k u hu).1) hss hsn hs (e := C₄ * Lh h) (by
      have e2 : -((aSing - κ₀ * h) / h) = κ₀ + -(aSing / h) := by field_simp; ring
      have e3 : Lh h = Real.exp (-(aSing / h)) / h := by rw [Lh]; ring
      have h1 : Real.exp (-(aSing / h)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 < aSing / h := by positivity
        linarith
      have h2 : Real.exp (2 + (1 - 3 * (1 / 8)) / 2) ≤ Real.exp 3 :=
        Real.exp_le_exp.mpr (by norm_num)
      have h3 := cEnt_nonneg (1 - 3 * (1 / 8))
      have h4 := Real.exp_pos (-(aSing / h))
      have h5 := Real.exp_pos κ₀
      rw [e2, Real.exp_add κ₀ (-(aSing / h)), e3, hC₄]
      have h6 : CB / h * Real.exp (2 + (1 - 3 * (1 / 8)) / 2)
          * (Real.exp κ₀ * Real.exp (-(aSing / h))) ≤ CB / h * Real.exp 3 * (Real.exp κ₀ * 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity))
          (mul_le_mul_of_nonneg_left h1 h5.le) (by positivity) (by positivity)
      calc _ ≤ cEnt (1 - 3 * (1 / 8)) * (2 * (CB / h) + CB / h * Real.exp 3 * (Real.exp κ₀ * 1))
            * (Real.exp κ₀ * Real.exp (-(aSing / h))) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ h3) (by positivity)
            linarith
        _ = _ := by field_simp)
  have hA0' := norm_nonneg (hessM (Dsym (TF (c τ) (ν, 1 / h)) 0) 0 0 0)
  refine ⟨hd1.1.trans (half_last hA0' hC₄0 hL0), hd1.2.trans ?_⟩
  have h5 : 6 * (C₄ * Lh h) ≤ 50 * (C₄ + C₄ ^ 2) * Lh h := by
    have h6 : 0 ≤ C₄ * Lh h := by positivity
    have h7 : 0 ≤ C₄ ^ 2 * Lh h := by positivity
    linarith
  linarith

end

end Two

end Separatrix.Dynamics
