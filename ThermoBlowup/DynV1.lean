/-
Copyright (c) 2026. All rights reserved.

# Track EV (Part 1): Shared Part V profile, scale, smoothness, and chart-path lemmas

Provides reusable foundations in `ThermoBlowup.Dyn.V` for the Part V proofs:
1. Identification of `Dyn.refA`, `Dyn.refMu`, `Dyn.refP`, `Dyn.profF`, `Dyn.profW`, `Dyn.profF'`,
   `Dyn.profW'`, `Dyn.profEvalE` with `ProfileC1.ref*` and `assemblev3_theorem canonColdFamily`.
2. Asymptotic scale bounds (`refA`, `refP`, `refMu`, `calW`, `ChartState.B`, `Theta`, `q`, `lam`,
   `deltaScale`, `cutPoint`) and uniform `PosPoly` decay against `β^{-r}`.
3. Global `C^∞` smoothness of the even extensions `profF ν β` and `profW ν β` on all of `ℝ`
   (from `PhysODE` on `Ici 0` and Neumann boundary conditions `f'(0) = w'(0) = 0`).
4. `ChartPathCtx` monotonicity of `β` under `ChartGaugeH1'` and interior derivatives for
   `β, K, h, q, B, 𝒲, 𝒲_h, δ, b_h`.
-/
import ThermoBlowup.DynStmtR2
import ThermoBlowup.ProfileC1_11
import ThermoBlowup.ThermalShape

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ThermoBlowup.Dyn.V

/-! ### 1. Definitional bridges to `ProfileC1` and `assemblev3_theorem` -/

lemma refA_eq_pc1 (ν β : ℝ) : refA ν β = ProfileC1.refA canonK canonK' ν β := rfl
lemma refMu_eq_pc1 (ν β : ℝ) : refMu ν β = ProfileC1.refMu canonK canonK' ν β := rfl
lemma refP_eq_pc1 (ν β : ℝ) : refP ν β = ProfileC1.refPb canonK canonK' ν β := rfl

lemma profF_eq_pc1 {ν β x : ℝ} (hx : 0 ≤ x) :
    profF ν β x = ProfileC1.refF canonK canonK' ν β x := by
  unfold profF ProfileC1.refF
  rw [abs_of_nonneg hx]

lemma profW_eq_pc1 {ν β x : ℝ} (hx : 0 ≤ x) :
    profW ν β x = ProfileC1.refW canonK canonK' ν β x := by
  unfold profW ProfileC1.refW
  rw [abs_of_nonneg hx]

lemma profF'_eq_pc1 {ν β x : ℝ} (hx : 0 ≤ x) :
    profF' ν β x = ProfileC1.refF' canonK canonK' ν β x := by
  unfold profF' ProfileC1.refF'
  exact ite_eq_left_iff.mpr fun h => absurd hx h

lemma profW'_eq_pc1 {ν β x : ℝ} (hx : 0 ≤ x) :
    profW' ν β x = ProfileC1.refW' canonK canonK' ν β x := by
  unfold profW' ProfileC1.refW'
  exact ite_eq_left_iff.mpr fun h => absurd hx h

lemma profEvalE_eq_pc1 {ν β x : ℝ} (hx : 0 ≤ x) :
    profEvalE ν β x = ProfileC1.refE canonK canonK' ν β x := by
  unfold profEvalE ProfileC1.refE
  rw [profW_eq_pc1 hx]

lemma profF_even (ν β x : ℝ) : profF ν β (-x) = profF ν β x := by
  unfold profF; rw [abs_neg]

lemma profW_even (ν β x : ℝ) : profW ν β (-x) = profW ν β x := by
  unfold profW; rw [abs_neg]

lemma profF'_odd {ν β x : ℝ} (h0 : ProfileC1.refF' canonK canonK' ν β 0 = 0) :
    profF' ν β (-x) = -profF' ν β x := by
  unfold profF'
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp only [show 0 ≤ -x by linarith, ↓reduceIte, not_le.mpr hx, neg_neg]
  · simp only [neg_zero, le_rfl, ↓reduceIte]
    change ProfileC1.refF' canonK canonK' ν β 0 = -ProfileC1.refF' canonK canonK' ν β 0
    rw [h0, neg_zero]
  · simp only [not_le.mpr (neg_lt_zero.mpr hx), ↓reduceIte, hx.le, neg_neg]

lemma profW'_odd {ν β x : ℝ} (h0 : ProfileC1.refW' canonK canonK' ν β 0 = 0) :
    profW' ν β (-x) = -profW' ν β x := by
  unfold profW'
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp only [show 0 ≤ -x by linarith, ↓reduceIte, not_le.mpr hx, neg_neg]
  · simp only [neg_zero, le_rfl, ↓reduceIte]
    change ProfileC1.refW' canonK canonK' ν β 0 = -ProfileC1.refW' canonK canonK' ν β 0
    rw [h0, neg_zero]
  · simp only [not_le.mpr (neg_lt_zero.mpr hx), ↓reduceIte, hx.le, neg_neg]

/-! ### 2. Global `C^∞` smoothness of even extensions `profF` and `profW` on `ℝ` -/

private lemma hasDerivAt_even_zero {f : ℝ → ℝ} (heven : ∀ x, f (-x) = f x)
    (hright : HasDerivWithinAt f 0 (Ici 0) 0) : HasDerivAt f 0 0 := by
  have hleft : HasDerivWithinAt f 0 (Iic 0) 0 := by
    have hcomp := hright.comp (0 : ℝ) ((hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt (s := Iic 0))
      (fun x (hx : x ≤ 0) => show 0 ≤ -x by linarith)
    have hfun : f ∘ Neg.neg = f := funext heven
    rw [hfun] at hcomp
    simpa using hcomp
  have hunion := hleft.union hright
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion

private lemma hasDerivAt_odd_zero {g : ℝ → ℝ} {d : ℝ} (hodd : ∀ x, g (-x) = -g x)
    (hright : HasDerivWithinAt g d (Ici 0) 0) : HasDerivAt g d 0 := by
  have hleft : HasDerivWithinAt g d (Iic 0) 0 := by
    have hcomp := (hright.comp (0 : ℝ) ((hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt (s := Iic 0))
      (fun x (hx : x ≤ 0) => show 0 ≤ -x by linarith)).neg
    have hfun : (fun x => -(g (-x))) = g := funext fun x => by rw [hodd, neg_neg]
    have hcomp' : HasDerivWithinAt (fun x => -(g (-x))) (-(d * (-1))) (Iic 0) 0 := hcomp
    rw [hfun] at hcomp'
    simpa using hcomp'
  have hunion := hleft.union hright
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion

/-- If `(f, f', w, w')` satisfies `PhysODE a μ ν` at every `x : ℝ`, then `f` and `w` are `C^∞` on `ℝ`. -/
theorem contDiff_top_of_physODE {a μ ν : ℝ} {f f' w w' : ℝ → ℝ}
    (hode : ∀ x : ℝ, PhysODE a μ ν f f' w w' x) :
    ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ w := by
  have hdf : deriv f = f' := funext fun x => (hode x).1.deriv
  have hdf' : deriv f' = fun x => (a * x * f' x - (μ - Real.exp (w x)) * f x) / ν :=
    funext fun x => (hode x).2.1.deriv
  have hdw : deriv w = w' := funext fun x => (hode x).2.2.1.deriv
  have hdw' : deriv w' = fun x => a * x * w' x - 1 / ν * Real.exp (w x) * f x + 2 * a :=
    funext fun x => (hode x).2.2.2.deriv
  have hdiff_f : Differentiable ℝ f := fun x => (hode x).1.differentiableAt
  have hdiff_f' : Differentiable ℝ f' := fun x => (hode x).2.1.differentiableAt
  have hdiff_w : Differentiable ℝ w := fun x => (hode x).2.2.1.differentiableAt
  have hdiff_w' : Differentiable ℝ w' := fun x => (hode x).2.2.2.differentiableAt
  have hnat : ∀ n : ℕ, ContDiff ℝ n f ∧ ContDiff ℝ n w ∧ ContDiff ℝ n f' ∧ ContDiff ℝ n w' := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, contDiff_zero]
      exact ⟨hdiff_f.continuous, hdiff_w.continuous, hdiff_f'.continuous, hdiff_w'.continuous⟩
    | succ n ih =>
      obtain ⟨hf, hw, hf', hw'⟩ := ih
      have hfn1 : ContDiff ℝ (n + 1 : ℕ) f := by
        rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
        refine ⟨hdiff_f, ?_, ?_⟩
        · intro h; simp at h
        · rw [hdf]; exact hf'
      have hwn1 : ContDiff ℝ (n + 1 : ℕ) w := by
        rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
        refine ⟨hdiff_w, ?_, ?_⟩
        · intro h; simp at h
        · rw [hdw]; exact hw'
      have hf'n1 : ContDiff ℝ (n + 1 : ℕ) f' := by
        rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
        refine ⟨hdiff_f', ?_, ?_⟩
        · intro h; simp at h
        · rw [hdf']
          exact ((((contDiff_const.mul contDiff_id).mul hf').sub
            ((contDiff_const.sub hw.exp).mul hf)).div_const ν)
      have hw'n1 : ContDiff ℝ (n + 1 : ℕ) w' := by
        rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
        refine ⟨hdiff_w', ?_, ?_⟩
        · intro h; simp at h
        · rw [hdw']
          exact ((((contDiff_const.mul contDiff_id).mul hw').sub
            ((contDiff_const.mul hw.exp).mul hf)).add contDiff_const)
      exact ⟨hfn1, hwn1, hf'n1, hw'n1⟩
  exact ⟨contDiff_infty.mpr fun n => (hnat n).1, contDiff_infty.mpr fun n => (hnat n).2.1⟩

/-- For all sufficiently large `β` and `ν ∈ [1/2, 1]`, the even extensions `profF ν β` and
`profW ν β` satisfy `PhysODE` on all of `ℝ` and are `C^∞` on all of `ℝ`. -/
theorem prof_physODE_and_smooth :
    ∃ β₁ : ℝ, 1 < β₁ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ β ≥ β₁,
      (∀ x : ℝ, PhysODE (refA ν β) (refMu ν β) ν
        (profF ν β) (profF' ν β) (profW ν β) (profW' ν β) x) ∧
      ContDiff ℝ ∞ (profF ν β) ∧ ContDiff ℝ ∞ (profW ν β) := by
  obtain ⟨βA, hA⟩ := ProfileC1.assemblev3_theorem canonColdFamily
  refine ⟨max βA 2, lt_of_lt_of_le (by norm_num) (le_max_right _ _), fun ν hν β hβ => ?_⟩
  have hβA : βA ≤ β := le_trans (le_max_left _ _) hβ
  have hall := (hA ν hν).2.2.2.2.2.2.2 β hβA
  obtain ⟨hode, _, hf'0, hw'0, _⟩ := hall
  have hfull : ∀ x : ℝ, PhysODE (refA ν β) (refMu ν β) ν
      (profF ν β) (profF' ν β) (profW ν β) (profW' ν β) x := by
    intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · -- `x < 0`: reflect from `-x > 0`
      have hpos : 0 < -x := neg_pos.mpr hx
      have hO := hode (-x) hpos.le
      have hIio : Iio (0 : ℝ) ∈ 𝓝 x := isOpen_Iio.mem_nhds hx
      have hF_ev : profF ν β =ᶠ[𝓝 x] fun t => ProfileC1.refF canonK canonK' ν β (-t) := by
        filter_upwards [hIio] with t ht
        exact (profF_even ν β t).symm.trans (profF_eq_pc1 (neg_pos.mpr ht).le)
      have hW_ev : profW ν β =ᶠ[𝓝 x] fun t => ProfileC1.refW canonK canonK' ν β (-t) := by
        filter_upwards [hIio] with t ht
        exact (profW_even ν β t).symm.trans (profW_eq_pc1 (neg_pos.mpr ht).le)
      have hF'_ev : profF' ν β =ᶠ[𝓝 x] fun t => -ProfileC1.refF' canonK canonK' ν β (-t) := by
        filter_upwards [hIio] with t ht
        have hneg : profF' ν β (-t) = -profF' ν β t := profF'_odd hf'0
        rw [profF'_eq_pc1 (neg_pos.mpr ht).le] at hneg
        linarith
      have hW'_ev : profW' ν β =ᶠ[𝓝 x] fun t => -ProfileC1.refW' canonK canonK' ν β (-t) := by
        filter_upwards [hIio] with t ht
        have hneg : profW' ν β (-t) = -profW' ν β t := profW'_odd hw'0
        rw [profW'_eq_pc1 (neg_pos.mpr ht).le] at hneg
        linarith
      have h1 : HasDerivAt (profF ν β) (profF' ν β x) x := by
        have hc := hO.1.comp x (hasDerivAt_neg x)
        refine (hc.congr_of_eventuallyEq hF_ev).congr_deriv ?_
        have := hF'_ev.eq_of_nhds
        linarith
      have h3 : HasDerivAt (profW ν β) (profW' ν β x) x := by
        have hc := hO.2.2.1.comp x (hasDerivAt_neg x)
        refine (hc.congr_of_eventuallyEq hW_ev).congr_deriv ?_
        have := hW'_ev.eq_of_nhds
        linarith
      have h2 : HasDerivAt (profF' ν β)
          ((refA ν β * x * profF' ν β x - (refMu ν β - Real.exp (profW ν β x)) * profF ν β x) / ν) x := by
        have hc := (hO.2.1.comp x (hasDerivAt_neg x)).neg
        refine (hc.congr_of_eventuallyEq hF'_ev).congr_deriv ?_
        rw [hF_ev.eq_of_nhds, hW_ev.eq_of_nhds, hF'_ev.eq_of_nhds, refA_eq_pc1, refMu_eq_pc1]
        ring
      have h4 : HasDerivAt (profW' ν β)
          (refA ν β * x * profW' ν β x - 1 / ν * Real.exp (profW ν β x) * profF ν β x + 2 * refA ν β) x := by
        have hc := (hO.2.2.2.comp x (hasDerivAt_neg x)).neg
        refine (hc.congr_of_eventuallyEq hW'_ev).congr_deriv ?_
        rw [hF_ev.eq_of_nhds, hW_ev.eq_of_nhds, hW'_ev.eq_of_nhds, refA_eq_pc1]
        ring
      exact ⟨h1, h2, h3, h4⟩
    · -- `x = 0`: even/odd reflection with `f'(0) = w'(0) = 0`
      have hO := hode 0 le_rfl
      have hF_ci : EqOn (profF ν β) (ProfileC1.refF canonK canonK' ν β) (Ici 0) :=
        fun t ht => profF_eq_pc1 ht
      have hW_ci : EqOn (profW ν β) (ProfileC1.refW canonK canonK' ν β) (Ici 0) :=
        fun t ht => profW_eq_pc1 ht
      have hF'_ci : EqOn (profF' ν β) (ProfileC1.refF' canonK canonK' ν β) (Ici 0) :=
        fun t ht => profF'_eq_pc1 ht
      have hW'_ci : EqOn (profW' ν β) (ProfileC1.refW' canonK canonK' ν β) (Ici 0) :=
        fun t ht => profW'_eq_pc1 ht
      have h1r : HasDerivWithinAt (profF ν β) 0 (Ici 0) 0 := by
        have h := hO.1.hasDerivWithinAt (s := Ici 0)
        rw [hf'0] at h
        exact h.congr hF_ci (profF_eq_pc1 le_rfl)
      have h3r : HasDerivWithinAt (profW ν β) 0 (Ici 0) 0 := by
        have h := hO.2.2.1.hasDerivWithinAt (s := Ici 0)
        rw [hw'0] at h
        exact h.congr hW_ci (profW_eq_pc1 le_rfl)
      have h2r : HasDerivWithinAt (profF' ν β)
          ((refA ν β * 0 * profF' ν β 0 - (refMu ν β - Real.exp (profW ν β 0)) * profF ν β 0) / ν)
          (Ici 0) 0 := by
        have h := hO.2.1.hasDerivWithinAt (s := Ici 0)
        refine (h.congr hF'_ci (profF'_eq_pc1 le_rfl)).congr_deriv ?_
        rw [profF_eq_pc1 le_rfl, profW_eq_pc1 le_rfl, profF'_eq_pc1 le_rfl, refA_eq_pc1, refMu_eq_pc1]
      have h4r : HasDerivWithinAt (profW' ν β)
          (refA ν β * 0 * profW' ν β 0 - 1 / ν * Real.exp (profW ν β 0) * profF ν β 0 + 2 * refA ν β)
          (Ici 0) 0 := by
        have h := hO.2.2.2.hasDerivWithinAt (s := Ici 0)
        refine (h.congr hW'_ci (profW'_eq_pc1 le_rfl)).congr_deriv ?_
        rw [profF_eq_pc1 le_rfl, profW_eq_pc1 le_rfl, profW'_eq_pc1 le_rfl, refA_eq_pc1]
      refine ⟨?_, ?_, ?_, ?_⟩
      · have := hasDerivAt_even_zero (profF_even ν β) h1r
        rwa [profF'_eq_pc1 le_rfl, hf'0]
      · exact hasDerivAt_odd_zero (fun t => profF'_odd hf'0) h2r
      · have := hasDerivAt_even_zero (profW_even ν β) h3r
        rwa [profW'_eq_pc1 le_rfl, hw'0]
      · exact hasDerivAt_odd_zero (fun t => profW'_odd hw'0) h4r
    · -- `x > 0`: agrees on open `Ioi 0`
      have hO := hode x hx.le
      have hIoi : Ioi (0 : ℝ) ∈ 𝓝 x := isOpen_Ioi.mem_nhds hx
      exact hO.congr
        (by filter_upwards [hIoi] with t ht; exact profF_eq_pc1 ht.le)
        (by filter_upwards [hIoi] with t ht; exact profF'_eq_pc1 ht.le)
        (by filter_upwards [hIoi] with t ht; exact profW_eq_pc1 ht.le)
        (by filter_upwards [hIoi] with t ht; exact profW'_eq_pc1 ht.le)
  exact ⟨hfull, contDiff_top_of_physODE hfull⟩

/-! ### 3. Reference scale asymptotics and uniform `PosPoly` decay -/

/-- Uniform scale comparisons for `refA`, `refP`, `refMu`, and `calW` for all large `β` and
`ν ∈ [1/2, 1]`. -/
theorem ref_scale_bounds :
    ∃ β₁ : ℝ, 4 < β₁ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ β ≥ β₁,
      50000 ≤ refA ν β ∧
      Real.log β ≤ refA ν β ∧ refA ν β ≤ 3 * Real.log β ∧
      (1 / 2) * β * refA ν β ≤ refP ν β ∧ refP ν β ≤ 2 * β * refA ν β ∧
      β ≤ refP ν β ∧ refA ν β ≤ refP ν β ∧
      |2 * Real.log (refP ν β) - calW β| ≤ 4 ∧
      HasDerivAt (refA ν) (deriv (refA ν) β) β ∧
      19 / 10 ≤ β * deriv (refA ν) β ∧ β * deriv (refA ν) β ≤ 21 / 10 ∧
      HasDerivAt (refMu ν) (deriv (refMu ν) β) β ∧
      |β * deriv (refMu ν) β| ≤ 9 * refMu ν β ∧
      HasDerivAt (refP ν) (deriv (refP ν) β) β ∧
      |β * deriv (refP ν) β| ≤ 21 / 10 * refP ν β := by
  obtain ⟨βA, hA⟩ := ProfileC1.assemblev3_theorem canonColdFamily
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βF, hF⟩ := asm_facts canonColdFamily
  have hlog : ∀ᶠ β : ℝ in atTop, Real.log (Real.log β) + 7 ≤ Real.log β := by
    have h1 : Tendsto (fun β : ℝ => Real.log (Real.log β) / Real.log β) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero.comp
        tendsto_log_atTop |>.congr (fun β => by simp)
    have h2 := h1.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
    filter_upwards [h2, eventually_ge_atTop (Real.exp 14)] with β hβ1 hβ2
    have hl : 14 ≤ Real.log β := by
      rw [← Real.log_exp 14]; exact Real.log_le_log (Real.exp_pos _) hβ2
    have hdiv : Real.log (Real.log β) ≤ (1 / 2) * Real.log β := by
      have := (div_le_iff₀ (by linarith : 0 < Real.log β)).mp hβ1
      linarith
    linarith
  rw [eventually_atTop] at hlog
  obtain ⟨βL, hβL⟩ := hlog
  set β₁ := max (max (max βA (βA + 1)) (max βZ βF)) (max βL (Real.exp 20)) with hβ₁_def
  refine ⟨β₁, ?_, fun ν hν β hβ => ?_⟩
  · have : (4 : ℝ) < Real.exp 20 := by
      have := Real.add_one_le_exp (20 : ℝ); linarith
    exact lt_of_lt_of_le this (le_trans (le_max_right _ _) (le_max_right _ _))
  · have hβA_lt : βA < β := by
      have : βA + 1 ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
        (le_trans (le_max_left _ _) hβ)
      linarith
    have hβA : βA ≤ β := hβA_lt.le
    have hβZ : βZ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_trans (le_max_left _ _) hβ)
    have hβF : βF ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
      (le_trans (le_max_left _ _) hβ)
    have hβL' : βL ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hβ)
    have hβe : Real.exp 20 ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hβ)
    have hlog20 : 20 ≤ Real.log β := by
      rw [← Real.log_exp 20]; exact Real.log_le_log (Real.exp_pos _) hβe
    have hβpos : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβe
    obtain ⟨hcA, hcMu, hcPb, _, _, _, _, hpt⟩ := hA ν hν
    obtain ⟨_, _, _, _, _, _, _, _, ⟨hAd1, hAd2, hMud, hPbd⟩, hAlog, hPba, _⟩ := hpt β hβA
    obtain ⟨hy, hy0⟩ := hZ β hβZ ν hν
    have F := hF β hβF ν hν _ hy hy0
    have ha5 : (50000 : ℝ) ≤ refA ν β := F.ha
    have hll : Real.log (Real.log β) + 7 ≤ Real.log β := hβL β hβL'
    have hAabs := abs_le.mp hAlog
    have ha_lo : Real.log β ≤ refA ν β := by
      change Real.log β ≤ ProfileC1.refA canonK canonK' ν β; linarith
    have ha_hi : refA ν β ≤ 3 * Real.log β := by
      change ProfileC1.refA canonK canonK' ν β ≤ 3 * Real.log β; linarith
    have hPabs := abs_le.mp hPba
    have hP_lo : (1 / 2) * β * refA ν β ≤ refP ν β := by
      change (1 / 2) * β * ProfileC1.refA canonK canonK' ν β ≤ ProfileC1.refPb canonK canonK' ν β
      have : (50000 : ℝ) ≤ ProfileC1.refA canonK canonK' ν β := ha5
      nlinarith
    have hP_hi : refP ν β ≤ 2 * β * refA ν β := by
      change ProfileC1.refPb canonK canonK' ν β ≤ 2 * β * ProfileC1.refA canonK canonK' ν β
      have : (50000 : ℝ) ≤ ProfileC1.refA canonK canonK' ν β := ha5
      nlinarith
    have hβP : β ≤ refP ν β := by nlinarith
    have haP : refA ν β ≤ refP ν β := by
      have hβ4 : (4 : ℝ) ≤ β := by
        have := Real.add_one_le_exp (20 : ℝ); linarith
      nlinarith
    -- `|2 log P - calW β| ≤ 4`: `calW β = 2 log β + 2 log (log β)` and `P ∈ [(1/2) β a, 2 β a]`,
    -- `a ∈ [log β, 3 log β]`, so `P / (β log β) ∈ [1/2, 6]` and `2 |log (P/(β log β))| ≤ 2 log 6 ≤ 4`.
    have hWbound : |2 * Real.log (refP ν β) - calW β| ≤ 4 := by
      have hPpos : 0 < refP ν β := by linarith
      have hlpos : 0 < Real.log β := by linarith
      have hratio_lo : (1 / 2 : ℝ) ≤ refP ν β / (β * Real.log β) := by
        rw [le_div_iff₀ (mul_pos hβpos hlpos)]; nlinarith
      have hratio_hi : refP ν β / (β * Real.log β) ≤ 6 := by
        rw [div_le_iff₀ (mul_pos hβpos hlpos)]; nlinarith
      have hlog_eq : 2 * Real.log (refP ν β) - calW β =
          2 * Real.log (refP ν β / (β * Real.log β)) := by
        unfold calW
        rw [Real.log_div hPpos.ne' (mul_pos hβpos hlpos).ne',
          Real.log_mul hβpos.ne' hlpos.ne']
        ring
      rw [hlog_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 : -2 ≤ Real.log (refP ν β / (β * Real.log β)) := by
        have h2 : Real.exp (-2) ≤ (1 / 2 : ℝ) := by
          rw [Real.exp_neg]
          have h3 : (2 : ℝ) ≤ Real.exp 2 := by
            have := Real.add_one_le_exp (2 : ℝ); linarith
          calc (Real.exp 2)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h3
            _ = 1 / 2 := by norm_num
        rw [← Real.log_exp (-2)]
        exact Real.log_le_log (Real.exp_pos _) (h2.trans hratio_lo)
      have h2 : Real.log (refP ν β / (β * Real.log β)) ≤ 2 := by
        have h3 : (6 : ℝ) ≤ Real.exp 2 := by
          have := Real.pow_div_factorial_le_exp (2 : ℝ) (by norm_num) 3
          have h4 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 4
          simp [Finset.sum_range_succ, Nat.factorial] at h4
          linarith
        rw [← Real.log_exp 2]
        exact Real.log_le_log (by linarith) (hratio_hi.trans h3)
      have habs : |Real.log (refP ν β / (β * Real.log β))| ≤ 2 := abs_le.mpr ⟨h1, h2⟩
      linarith
    have hmem : Ici βA ∈ 𝓝 β := Ici_mem_nhds hβA_lt
    have hdA : HasDerivAt (refA ν) (deriv (refA ν) β) β :=
      ((hcA.differentiableOn one_ne_zero β hβA).differentiableAt hmem).hasDerivAt
    have hdMu : HasDerivAt (refMu ν) (deriv (refMu ν) β) β :=
      ((hcMu.differentiableOn one_ne_zero β hβA).differentiableAt hmem).hasDerivAt
    have hdP : HasDerivAt (refP ν) (deriv (refP ν) β) β :=
      ((hcPb.differentiableOn one_ne_zero β hβA).differentiableAt hmem).hasDerivAt
    exact ⟨ha5, ha_lo, ha_hi, hP_lo, hP_hi, hβP, haP, hWbound,
      hdA, hAd1, hAd2, hdMu, hMud, hdP, hPbd⟩

/-- Uniform `PosPoly` decay against negative powers of `β`: for any `Q : PosPoly`, `r > 0`, and
`ε > 0`, eventually `Q.eval (refA ν β) * β ^ (-r) ≤ ε` uniformly in `ν ∈ [1/2, 1]`. -/
theorem posPoly_refA_mul_rpow_neg_le (Q : PosPoly) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ β₀ : ℝ, 1 < β₀ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ β ≥ β₀,
      Q.eval (refA ν β) * β ^ (-r) ≤ ε := by
  obtain ⟨β₁, hβ₁, hsc⟩ := ref_scale_bounds
  have ht := (Q.tendsto_eval_three_log_mul_rpow_neg hr).eventually (Iic_mem_nhds hε)
  rw [eventually_atTop] at ht
  obtain ⟨β₂, hβ₂⟩ := ht
  refine ⟨max β₁ β₂, lt_of_lt_of_le (by linarith) (le_max_left _ _), fun ν hν β hβ => ?_⟩
  have h1 := hsc ν hν β (le_trans (le_max_left _ _) hβ)
  have h2 := hβ₂ β (le_trans (le_max_right _ _) hβ)
  have hβpos : 0 < β := by linarith [le_trans (le_max_left _ _) hβ]
  have ha0 : 0 ≤ refA ν β := by linarith [h1.1]
  have hmono : Q.eval (refA ν β) ≤ Q.eval (3 * Real.log β) := Q.eval_mono ha0 h1.2.2.1
  calc Q.eval (refA ν β) * β ^ (-r)
      ≤ Q.eval (3 * Real.log β) * β ^ (-r) :=
        mul_le_mul_of_nonneg_right hmono (Real.rpow_nonneg hβpos.le _)
    _ ≤ ε := h2

/-- `B = (β / (ρ K))^p` bounds for `K ∈ [Kminus/2, Kplus]`. -/
lemma chartB_bounds {ρ : ℕ} (hρ : 2 ≤ ρ) {Kminus Kplus β K : ℝ}
    (hKm : 0 < Kminus) (hKlo : Kminus / 2 ≤ K) (hKhi : K ≤ Kplus) (hβ : 0 < β) :
    (β / ((ρ : ℝ) * Kplus)) ^ pExp ρ ≤ chartB ρ β K ∧
    chartB ρ β K ≤ (β / ((ρ : ℝ) * (Kminus / 2))) ^ pExp ρ := by
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
  have hK0 : 0 < K := by linarith
  have hKp0 : 0 < Kplus := by linarith
  have hp0 : 0 ≤ pExp ρ := by
    unfold pExp
    have hρ1 : (1 : ℝ) < ρ := by exact_mod_cast (by omega : 1 < ρ)
    have : 0 < (ρ : ℝ) - 1 := by linarith
    positivity
  unfold chartB
  constructor
  · exact Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_left hβ.le (mul_pos hρ0 hK0) (by nlinarith)) hp0
  · exact Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_left hβ.le (by positivity) (by nlinarith)) hp0

/-- `pExp ρ > 1` for `2 ≤ ρ`. -/
lemma one_lt_pExp_of_ge_two {ρ : ℕ} (hρ : 2 ≤ ρ) : 1 < pExp ρ :=
  one_lt_pExp (by exact_mod_cast (by omega : 1 < ρ))

/-- `q * Θ = ρ * B` for `2 ≤ ρ`, `β > 0`, `K > 0`. -/
lemma q_mul_Theta_eq {ρ : ℕ} (hρ : 2 ≤ ρ) {y : ChartState} (hβ : 0 < y.β) (hK : 0 < y.K) :
    y.q * y.Theta ρ = (ρ : ℝ) * y.B ρ := by
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hρ1 : (ρ : ℝ) - 1 ≠ 0 := by linarith
  have hbase : 0 < y.β / ((ρ : ℝ) * y.K) := div_pos hβ (mul_pos hρ0 hK)
  unfold ChartState.q ChartState.Theta ChartState.B chartB pExp
  have h1 : y.β / y.K = (ρ : ℝ) * (y.β / ((ρ : ℝ) * y.K)) := by field_simp
  rw [h1, mul_assoc, ← Real.rpow_one_add' hbase.le (by
    have hρ1p : 0 < (ρ : ℝ) - 1 := by linarith
    have : 0 < 1 / ((ρ : ℝ) - 1) := div_pos one_pos hρ1p
    linarith)]
  congr 2
  field_simp
  ring

/-- `Θ ^ ρ = B` for `2 ≤ ρ`, `β > 0`, `K > 0`. -/
lemma Theta_rpow_eq_B {ρ : ℕ} (hρ : 2 ≤ ρ) {y : ChartState} (hβ : 0 < y.β) (hK : 0 < y.K) :
    y.Theta ρ ^ (ρ : ℝ) = y.B ρ := by
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hbase : 0 ≤ y.β / ((ρ : ℝ) * y.K) := (div_pos hβ (mul_pos hρ0 hK)).le
  unfold ChartState.Theta ChartState.B chartB pExp
  rw [← Real.rpow_mul hbase, one_div_mul_eq_div]

/-- `y.Theta ρ > 0` for `2 ≤ ρ`, `β > 0`, `K > 0`. -/
lemma Theta_pos_of_pos {ρ : ℕ} (hρ : 2 ≤ ρ) {y : ChartState} (hβ : 0 < y.β) (hK : 0 < y.K) :
    0 < y.Theta ρ := by
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
  unfold ChartState.Theta
  exact Real.rpow_pos_of_pos (div_pos hβ (mul_pos hρ0 hK)) _

/-- `y.B ρ > 0` for `2 ≤ ρ`, `β > 0`, `K > 0`. -/
lemma B_pos_of_pos {ρ : ℕ} (hρ : 2 ≤ ρ) {y : ChartState} (hβ : 0 < y.β) (hK : 0 < y.K) :
    0 < y.B ρ := by
  rw [← Theta_rpow_eq_B hρ hβ hK]
  exact Real.rpow_pos_of_pos (Theta_pos_of_pos hρ hβ hK) _

/-- `Real.log (y.lam ρ) = (calW y.β - y.B ρ) / 2 + y.h`. -/
lemma log_lam_eq (y : ChartState) (ρ : ℕ) :
    Real.log (y.lam ρ) = (calW y.β - y.B ρ) / 2 + y.h := by
  unfold ChartState.lam ChartState.B
  exact Real.log_exp _

/-- `calWdot β ≤ 4` for `β ≥ exp 1`. -/
lemma calWdot_bounds {β : ℝ} (hβ : Real.exp 1 ≤ β) :
    2 ≤ calWdot β ∧ calWdot β ≤ 4 := by
  have hlog : 1 ≤ Real.log β := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos _) hβ
  unfold calWdot
  have hinv : 0 < 2 / Real.log β := div_pos (by norm_num) (by linarith)
  have hinv2 : 2 / Real.log β ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  constructor <;> linarith

/-- `refDepth ν β x ≥ 0` and boundedness of `profW ν β '' Ici 0` for all large `β`. -/
theorem refDepth_bounds :
    ∃ β₁ : ℝ, 4 < β₁ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ β ≥ β₁,
      BddAbove (profW ν β '' Ici 0) ∧
      (∀ x ≥ 0, 0 ≤ refDepth ν β x) ∧
      |sSup (profW ν β '' Ici 0) - 2 * Real.log (refP ν β)| ≤ 10 ∧
      |sSup (profW ν β '' Ici 0) - calW β| ≤ 14 ∧
      (∀ x ∈ Icc (0 : ℝ) 1, refDepth ν β x ≤ refP ν β + 20) ∧
      (∀ x ≥ (1 : ℝ), |profW ν β x - (2 * Real.log (refP ν β) - 2 * Real.log (1 + x))| ≤ 10) := by
  obtain ⟨βA, hA⟩ := ProfileC1.assemblev3_theorem canonColdFamily
  obtain ⟨βT, hT⟩ := thermal_shapes canonColdFamily
  obtain ⟨βS, hβS, hS⟩ := ref_scale_bounds
  refine ⟨max (max βA βT) βS, lt_of_lt_of_le hβS (le_max_right _ _), fun ν hν β hβ => ?_⟩
  have hβA : βA ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβT : βT ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβS' : βS ≤ β := le_trans (le_max_right _ _) hβ
  have hsc := hS ν hν β hβS'
  obtain ⟨haT, hcold, hhot⟩ := hT β hβT ν hν
  have hPpos : 0 < refP ν β := by linarith [hsc.1, hsc.2.2.2.2.2.2.1]
  have hall := (hA ν hν).2.2.2.2.2.2.2 β hβA
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨ξm, hξm0, hξm_max, _⟩, _⟩ := hall
  have hbdd : BddAbove (profW ν β '' Ici 0) := by
    refine ⟨profW ν β ξm, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [profW_eq_pc1 hx, profW_eq_pc1 hξm0]
    exact hξm_max x hx
  have hsup_eq : sSup (profW ν β '' Ici 0) = profW ν β ξm := by
    apply le_antisymm
    · refine csSup_le ⟨profW ν β 0, 0, Set.mem_Ici.mpr le_rfl, rfl⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [profW_eq_pc1 hx, profW_eq_pc1 hξm0]
      exact hξm_max x hx
    · exact le_csSup hbdd ⟨ξm, hξm0, rfl⟩
  have hd_nn : ∀ x ≥ 0, 0 ≤ refDepth ν β x := fun x hx => by
    unfold refDepth
    have hle : profW ν β x ≤ sSup (profW ν β '' Ici 0) := le_csSup hbdd ⟨x, hx, rfl⟩
    linarith
  have hlog104 : Real.log (10 ^ 4 : ℝ) ≤ 10 := by
    have : (10 ^ 4 : ℝ) ≤ Real.exp 10 := by
      have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
        simp [Finset.sum_range_succ, Nat.factorial] at h
        linarith
      have h2 : (2.7 : ℝ) ^ 10 ≤ Real.exp 10 := by
        rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by norm_num) h1 10
      norm_num at h2
      linarith
    calc Real.log (10 ^ 4 : ℝ) ≤ Real.log (Real.exp 10) := Real.log_le_log (by norm_num) this
      _ = 10 := Real.log_exp 10
  have hlog24 : Real.log 24 ≤ 10 :=
    (Real.log_le_log (by norm_num) (by norm_num : (24 : ℝ) ≤ 10 ^ 4)).trans hlog104
  have hsup_2logP : |sSup (profW ν β '' Ici 0) - 2 * Real.log (refP ν β)| ≤ 10 := by
    rw [hsup_eq, abs_le]
    have hlow : 2 * Real.log (refP ν β) - 10 ≤ profW ν β ξm := by
      have h1 := (hcold 1 ⟨zero_le_one, le_rfl⟩).1
      rw [depth_self, neg_zero, Real.exp_zero, mul_one] at h1
      have hle : profW ν β 1 ≤ profW ν β ξm := by
        rw [profW_eq_pc1 zero_le_one, profW_eq_pc1 hξm0]; exact hξm_max 1 zero_le_one
      have hlog1 : Real.log (refP ν β ^ 2 / 10 ^ 4) ≤ profW ν β 1 := by
        rw [← Real.log_exp (profW ν β 1)]
        refine Real.log_le_log (by positivity) ?_
        simpa [profW, refP, refA, famA] using h1
      rw [Real.log_div (by positivity) (by norm_num), Real.log_pow (refP ν β) 2] at hlog1
      push_cast at hlog1
      linarith
    have hhi : profW ν β ξm ≤ 2 * Real.log (refP ν β) + 10 := by
      rcases le_total ξm 1 with hξ1 | hξ1
      · have h1 := (hcold ξm ⟨hξm0, hξ1⟩).2
        have hd0 : 0 ≤ depth (mZero canonK canonK' β ν).2.2.2.1 1 ξm :=
          depth_nonneg (by linarith [haT]) ⟨hξm0, hξ1⟩
        have hexp : Real.exp (-depth (mZero canonK canonK' β ν).2.2.2.1 1 ξm) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith)
        have h2 : Real.exp (profW ν β ξm) ≤ 10 ^ 4 * refP ν β ^ 2 := by
          have h1' : Real.exp (profW ν β ξm) ≤ 10 ^ 4 * refP ν β ^ 2 *
              Real.exp (-depth (mZero canonK canonK' β ν).2.2.2.1 1 ξm) := by
            simpa [profW, refP, refA, famA, abs_of_nonneg hξm0] using h1
          nlinarith [sq_nonneg (refP ν β)]
        have hlog2 := Real.log_le_log (Real.exp_pos _) h2
        rw [Real.log_exp, Real.log_mul (by norm_num) (by positivity), Real.log_pow (refP ν β) 2] at hlog2
        push_cast at hlog2
        linarith
      · have h1 := (hhot ξm hξ1).2
        have h1x : (1 : ℝ) ≤ (1 + ξm) ^ 2 := one_le_pow₀ (by linarith)
        have h2 : Real.exp (profW ν β ξm) ≤ 24 * refP ν β ^ 2 := by
          have h1' : Real.exp (profW ν β ξm) ≤ 24 * refP ν β ^ 2 / (1 + ξm) ^ 2 := by
            simpa [profW, refP, refA, famA, abs_of_nonneg hξm0] using h1
          exact h1'.trans (div_le_self (by positivity) h1x)
        have hlog2 := Real.log_le_log (Real.exp_pos _) h2
        rw [Real.log_exp, Real.log_mul (by norm_num) (by positivity), Real.log_pow (refP ν β) 2] at hlog2
        push_cast at hlog2
        linarith
    exact ⟨by linarith, by linarith⟩
  have hsup_calW : |sSup (profW ν β '' Ici 0) - calW β| ≤ 14 := by
    have hW := hsc.2.2.2.2.2.2.2.1
    calc |sSup (profW ν β '' Ici 0) - calW β|
        = |(sSup (profW ν β '' Ici 0) - 2 * Real.log (refP ν β)) +
            (2 * Real.log (refP ν β) - calW β)| := by ring_nf
      _ ≤ |sSup (profW ν β '' Ici 0) - 2 * Real.log (refP ν β)| +
            |2 * Real.log (refP ν β) - calW β| := abs_add_le _ _
      _ ≤ 10 + 4 := add_le_add hsup_2logP hW
      _ = 14 := by norm_num
  have hcold_d : ∀ x ∈ Icc (0 : ℝ) 1, refDepth ν β x ≤ refP ν β + 20 := by
    intro x hx
    have h1 := (hcold x hx).1
    have h1' : refP ν β ^ 2 * Real.exp (-depth (refA ν β) 1 x) / 10 ^ 4 ≤
        Real.exp (profW ν β x) := by
      simpa [profW, refP, refA, famA, abs_of_nonneg hx.1] using h1
    have hl := Real.log_le_log (by positivity) h1'
    rw [Real.log_exp, Real.log_div (by positivity) (by norm_num),
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow (refP ν β) 2, Real.log_exp] at hl
    push_cast at hl
    have hd_le : depth (refA ν β) 1 x ≤ refP ν β := by
      set a := refA ν β with ha_def
      have ha0 : 0 < a := by rw [ha_def]; linarith [hsc.1]
      have hle1 := depth_le_of_le_one ha0.le hx.1 hx.2 le_rfl
      have hWd : Wd a 1 = Pstar a := Wd_one ha0
      have hPeq : refP ν β = Pstar a := by rw [ha_def]; rfl
      rw [hWd, ← hPeq] at hle1
      have h1x : 1 - x ≤ 1 := by linarith only [hx.1]
      calc depth a 1 x ≤ refP ν β * (1 - x) := hle1
        _ ≤ refP ν β * 1 := mul_le_mul_of_nonneg_left h1x hPpos.le
        _ = refP ν β := mul_one _
    have hsup_hi : sSup (profW ν β '' Ici 0) ≤ 2 * Real.log (refP ν β) + 10 :=
      by linarith only [(abs_le.mp hsup_2logP).2]
    unfold refDepth
    linarith only [hl, hd_le, hsup_hi, hlog104]
  have hhot_log : ∀ x ≥ (1 : ℝ),
      |profW ν β x - (2 * Real.log (refP ν β) - 2 * Real.log (1 + x))| ≤ 10 := by
    intro x hx
    have hx0 : 0 ≤ x := by linarith
    have h1x : 0 < 1 + x := by linarith
    obtain ⟨hlo, hhi⟩ := hhot x hx
    have hlo' : refP ν β ^ 2 / (10 ^ 4 * (1 + x) ^ 2) ≤ Real.exp (profW ν β x) := by
      simpa [profW, refP, refA, famA, abs_of_nonneg hx0] using hlo
    have hhi' : Real.exp (profW ν β x) ≤ 24 * refP ν β ^ 2 / (1 + x) ^ 2 := by
      simpa [profW, refP, refA, famA, abs_of_nonneg hx0] using hhi
    have hl1 := Real.log_le_log (by positivity) hlo'
    have hl2 := Real.log_le_log (Real.exp_pos _) hhi'
    rw [Real.log_exp, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow (refP ν β) 2,
      Real.log_pow (1 + x) 2] at hl1
    rw [Real.log_exp, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow (refP ν β) 2,
      Real.log_pow (1 + x) 2] at hl2
    push_cast at hl1 hl2
    rw [abs_le]
    constructor <;> linarith
  exact ⟨hbdd, hd_nn, hsup_2logP, hsup_calW, hcold_d, hhot_log⟩

/-! ### 4. `ChartPathCtx` monotonicity and interior derivatives -/

namespace ChartPathCtx

variable {ν : ℝ} {ρ : ℕ} {y : ChartTraj} {s₀ s₁ : ℝ}

lemma uniqueDiffOn (h : ChartPathCtx ν ρ y s₀ s₁) : UniqueDiffOn ℝ (Icc s₀ s₁) :=
  uniqueDiffOn_Icc h.s₀_lt_s₁

lemma cont_β (h : ChartPathCtx ν ρ y s₀ s₁) : ContinuousOn y.β (Icc s₀ s₁) :=
  fun s hs => (h.deriv_β s hs).continuousWithinAt

lemma cont_K (h : ChartPathCtx ν ρ y s₀ s₁) : ContinuousOn y.K (Icc s₀ s₁) :=
  fun s hs => (h.deriv_K s hs).continuousWithinAt

lemma hasDerivWithinAt_h (h : ChartPathCtx ν ρ y s₀ s₁) {s : ℝ} (hs : s ∈ Icc s₀ s₁) :
    HasDerivWithinAt y.h (derivWithin y.h (Icc s₀ s₁) s) (Icc s₀ s₁) s :=
  (h.contDiff_h.differentiableOn one_ne_zero s hs).hasDerivWithinAt

lemma hasDerivAt_β (h : ChartPathCtx ν ρ y s₀ s₁) {s : ℝ} (hs : s ∈ Ioo s₀ s₁) :
    HasDerivAt y.β ((y.state s).speedE ν ρ * y.β s) s := by
  have hd := (h.deriv_β s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  simpa only [ChartState.phiBeta, ChartTraj.state, mul_comm] using hd

lemma hasDerivAt_K (h : ChartPathCtx ν ρ y s₀ s₁) {s : ℝ} (hs : s ∈ Ioo s₀ s₁) :
    HasDerivAt y.K (-((y.state s).A * (y.state s).mu ν * y.K s)) s :=
  (h.deriv_K s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)

lemma hasDerivAt_h (h : ChartPathCtx ν ρ y s₀ s₁) {s : ℝ} (hs : s ∈ Ioo s₀ s₁) :
    HasDerivAt y.h (derivWithin y.h (Icc s₀ s₁) s) s :=
  (hasDerivWithinAt_h h (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)

/-- Under `0 ≤ speedE` (part of `ChartGaugeH1'`), `y.β` is monotone nondecreasing on `[s₀, s₁]`. -/
lemma monotoneOn_β (h : ChartPathCtx ν ρ y s₀ s₁)
    (he : ∀ s ∈ Icc s₀ s₁, 0 ≤ (y.state s).speedE ν ρ) :
    MonotoneOn y.β (Icc s₀ s₁) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc s₀ s₁) (cont_β h) ?_ ?_
  · intro s hs
    rw [interior_Icc] at hs
    exact (hasDerivAt_β h hs).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [interior_Icc] at hs
    rw [(hasDerivAt_β h hs).deriv]
    have hβ0 : 0 < y.β s := lt_trans zero_lt_one (h.β_gt_one s (Ioo_subset_Icc_self hs))
    exact mul_nonneg (he s (Ioo_subset_Icc_self hs)) hβ0.le

lemma β_ge_initial (h : ChartPathCtx ν ρ y s₀ s₁)
    (he : ∀ s ∈ Icc s₀ s₁, 0 ≤ (y.state s).speedE ν ρ) {s : ℝ} (hs : s ∈ Icc s₀ s₁) :
    y.β s₀ ≤ y.β s :=
  monotoneOn_β h he ⟨le_rfl, h.s₀_lt_s₁.le⟩ hs hs.1

lemma hasDerivAt_q (h : ChartPathCtx ν ρ y s₀ s₁) {s : ℝ} (hs : s ∈ Ioo s₀ s₁) :
    HasDerivAt (fun σ => (y.state σ).q) ((y.state s).eps ν ρ * (y.state s).q) s := by
  have hs_cc := Ioo_subset_Icc_self hs
  have hK0 : y.K s ≠ 0 := (h.K_pos s hs_cc).ne'
  have hd := (hasDerivAt_β h hs).div (hasDerivAt_K h hs) hK0
  refine hd.congr_deriv ?_
  unfold ChartState.eps ChartState.q
  simp only [ChartTraj.state]
  field_simp
  ring

lemma hasDerivAt_B (h : ChartPathCtx ν ρ y s₀ s₁) (hρ : 2 ≤ ρ) {s : ℝ} (hs : s ∈ Ioo s₀ s₁) :
    HasDerivAt (fun σ => (y.state σ).B ρ)
      (pExp ρ * (y.state s).eps ν ρ * (y.state s).B ρ) s := by
  have hs_cc := Ioo_subset_Icc_self hs
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hq0 : 0 < (y.state s).q :=
    div_pos (lt_trans zero_lt_one (h.β_gt_one s hs_cc)) (h.K_pos s hs_cc)
  have hbase : 0 < (y.state s).q / (ρ : ℝ) := div_pos hq0 hρ0
  have hdq : HasDerivAt (fun σ => (y.state σ).q / (ρ : ℝ))
      ((y.state s).eps ν ρ * (y.state s).q / (ρ : ℝ)) s :=
    (hasDerivAt_q h hs).div_const (ρ : ℝ)
  have hdr := hdq.rpow_const (p := pExp ρ) (Or.inl hbase.ne')
  have hfun : (fun σ => (y.state σ).B ρ) = fun σ => ((y.state σ).q / (ρ : ℝ)) ^ pExp ρ := by
    funext σ
    unfold ChartState.B chartB ChartState.q
    simp only [ChartTraj.state]
    rw [div_div, mul_comm (y.K σ)]
  rw [hfun]
  refine hdr.congr_deriv ?_
  have hrpow : ((y.state s).q / (ρ : ℝ)) ^ (pExp ρ - 1) * ((y.state s).q / (ρ : ℝ)) =
      ((y.state s).q / (ρ : ℝ)) ^ pExp ρ := by
    rw [Real.rpow_sub_one hbase.ne']
    field_simp [hq0.ne']
  have hB : (y.state s).B ρ = ((y.state s).q / (ρ : ℝ)) ^ pExp ρ := by
    simpa only using congrFun hfun s
  rw [hB, ← hrpow]
  ring

lemma hasDerivAt_calW (h : ChartPathCtx ν ρ y s₀ s₁) {s : ℝ} (hs : s ∈ Ioo s₀ s₁) :
    HasDerivAt (fun σ => calW (y.β σ)) (calWdot (y.β s) * (y.state s).speedE ν ρ) s := by
  have hs_cc := Ioo_subset_Icc_self hs
  have hβ1 : 1 < y.β s := h.β_gt_one s hs_cc
  have hβ0 : y.β s ≠ 0 := by linarith
  have hd := ThermoBlowup.hasDerivAt_calW (hasDerivAt_β h hs) hβ1
  refine hd.congr_deriv ?_
  field_simp

lemma hasDerivAt_B_sub_calW (h : ChartPathCtx ν ρ y s₀ s₁) (hρ : 2 ≤ ρ)
    {s : ℝ} (hs : s ∈ Ioo s₀ s₁) :
    HasDerivAt (fun σ => (y.state σ).B ρ - calW (y.β σ))
      (2 * (y.state s).a ν * (y.state s).A) s := by
  have hs_cc := Ioo_subset_Icc_self hs
  have hd := (hasDerivAt_B h hρ hs).sub (hasDerivAt_calW h hs)
  refine hd.congr_deriv ?_
  have hden : pExp ρ * (y.state s).B ρ - calWdot (y.β s) ≠ 0 :=
    sub_ne_zero.mpr (h.denom_pos s hs_cc).ne'
  unfold ChartState.eps ChartState.speedE chartSpeed
  simp only [ChartTraj.state] at hden ⊢
  field_simp [hden]
  ring

lemma hasDerivAt_Wh (h : ChartPathCtx ν ρ y s₀ s₁) {s : ℝ} (hs : s ∈ Ioo s₀ s₁) :
    HasDerivAt (fun σ => (y.state σ).Wh)
      (calWdot (y.β s) * (y.state s).speedE ν ρ + 2 * derivWithin y.h (Icc s₀ s₁) s) s := by
  have hfun : (fun σ => (y.state σ).Wh) = fun σ => calW (y.β σ) + 2 * y.h σ := rfl
  rw [hfun]
  exact (hasDerivAt_calW h hs).add ((hasDerivAt_h h hs).const_mul 2)

end ChartPathCtx

end ThermoBlowup.Dyn.V
