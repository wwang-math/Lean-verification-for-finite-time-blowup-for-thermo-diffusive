/-
# Profile multipliers of the physical derivative for the constructed family

A dot is `β∂_β` at fixed physical `x` (Section `ampparamv4:section`). For the constructed family
put `E = e^w`, `r = ν⁻¹Ef`, `ẇ = β∂_βw`, `ṙ = β∂_βr`, so `Ė = Eẇ` and `(Ef)˙ = νṙ`.

This file proves, for the constructed family:

* the pointwise bounds of the dotted profile in the three regions, in the form used by
  Lemma `uc8:hY` and Lemma `centralgraphv4:left` (`(H6)` of `uc8:profile`);
* the measurability of `x ↦ ẇ(x)` and `x ↦ ṙ(x)` on `(0, ∞)` (difference quotients);
* **Lemma `uc8:hY` for the constructed family** (`hY_family`): with
  `h[Y] = (Ėy_u + (Ef)˙y_v)/√E`, `‖h[Y]‖_X ≤ N(a)‖Y‖_{Y₀} + P^{-3}‖(1 + x)Y‖_{X²}` and
  `‖Ḃ‖_{L^∞} ≤ N(a)P²`.
-/
import ThermoBlowup.CentralAdj
import ThermoBlowup.ProfileH6
import ThermoBlowup.ZoneTransfer
import ThermoBlowup.ThresholdOperator

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- `ẇ = β∂_βw` at fixed physical `x`. -/
noncomputable def wDot (K K' : ℝ → ℝ → ℝ) (ν β x : ℝ) : ℝ :=
  β * deriv (fun b => asmW K K' b ν (mZero K K' b ν) x) β

/-- `ṙ = β∂_βr`, `r = ν⁻¹e^wf`, at fixed physical `x`. -/
noncomputable def rDot (K K' : ℝ → ℝ → ℝ) (ν β x : ℝ) : ℝ :=
  β * deriv (fun b => 1 / ν * exp (asmW K K' b ν (mZero K K' b ν) x) *
    asmF K K' b ν (mZero K K' b ν) x) β

/-- **The dotted profile bounds `(H6)` with the dots written as derivatives**: on strips
`|ẇ|r + |ṙ| ≤ 10400(1 + Y)r`; for `x ≥ 1`, `|ẇ| ≤ 450`, `|ṙ| ≤ 30600P_*(1 + x)r`; for `x ≤ 1`,
`|Eẇ| ≤ 650P_*E`, `|νṙ| ≤ 33150P_*²E`; and the difference quotients converge. -/
theorem profile_H6_dot (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ x : ℝ, 0 ≤ x →
      HasDerivAt (fun b => asmW K K' b ν (mZero K K' b ν) x)
        (deriv (fun b => asmW K K' b ν (mZero K K' b ν) x) β) β ∧
      HasDerivAt (fun b => 1 / ν * exp (asmW K K' b ν (mZero K K' b ν) x) *
          asmF K K' b ν (mZero K K' b ν) x)
        (deriv (fun b => 1 / ν * exp (asmW K K' b ν (mZero K K' b ν) x) *
          asmF K K' b ν (mZero K K' b ν) x) β) β ∧
      (∀ Y : ℝ, |innerC0 + Pstar (mZero K K' β ν).2.2.2.1 * (x - 1)| ≤ Y →
        |wDot K K' ν β x| * (1 / ν * exp (asmW K K' β ν (mZero K K' β ν) x) *
            asmF K K' β ν (mZero K K' β ν) x) + |rDot K K' ν β x| ≤
          10400 * (1 + Y) * (1 / ν * exp (asmW K K' β ν (mZero K K' β ν) x) *
            asmF K K' β ν (mZero K K' β ν) x)) ∧
      (1 ≤ x → |wDot K K' ν β x| ≤ 450 ∧
        |rDot K K' ν β x| ≤ 30600 * Pstar (mZero K K' β ν).2.2.2.1 * (1 + x) *
          (1 / ν * exp (asmW K K' β ν (mZero K K' β ν) x) * asmF K K' β ν (mZero K K' β ν) x)) ∧
      (x ≤ 1 → |exp (asmW K K' β ν (mZero K K' β ν) x) * wDot K K' ν β x| ≤
          650 * Pstar (mZero K K' β ν).2.2.2.1 * exp (asmW K K' β ν (mZero K K' β ν) x) ∧
        |ν * rDot K K' ν β x| ≤ 33150 * Pstar (mZero K K' β ν).2.2.2.1 ^ 2 *
          exp (asmW K K' β ν (mZero K K' β ν) x)) := by
  obtain ⟨β₁, h6⟩ := profile_H6 hF
  refine ⟨β₁, fun β hβ ν hν x hx => ?_⟩
  obtain ⟨wd, fd, rd, d1, -, d3, b1, b2, b3, -⟩ := h6 β hβ ν hν x hx
  have ew : deriv (fun b => asmW K K' b ν (mZero K K' b ν) x) β = wd := d1.deriv
  have er : deriv (fun b => 1 / ν * exp (asmW K K' b ν (mZero K K' b ν) x) *
      asmF K K' b ν (mZero K K' b ν) x) β = rd := d3.deriv
  have hw : wDot K K' ν β x = β * wd := by unfold wDot; rw [ew]
  have hr : rDot K K' ν β x = β * rd := by unfold rDot; rw [er]
  refine ⟨by rw [ew]; exact d1, by rw [er]; exact d3, ?_, ?_, ?_⟩
  · intro Y hY
    rw [hw, hr]
    exact b1 Y hY
  · intro h1
    rw [hw, hr]
    exact b2 h1
  · intro h1
    obtain ⟨c1, c2⟩ := b3 h1
    refine ⟨?_, ?_⟩
    · rw [hw]
      have e : exp (asmW K K' β ν (mZero K K' β ν) x) * (β * wd) =
          β * (exp (asmW K K' β ν (mZero K K' β ν) x) * wd) := by ring
      rw [e]; exact c1
    · rw [hr]
      have e : ν * (β * rd) = β * (ν * rd) := by ring
      rw [e]; exact c2

/-- **Measurability of a parameter derivative**: if `g b` is continuous on `[0, ∞)` for every
`b ≥ β₁` and `b ↦ g b x` has derivative `deriv (g · x) β` at `β ≥ β₁` for every `x ≥ 0`, then
`x ↦ deriv (g · x) β` is a.e.-strongly measurable on `(0, ∞)` (a limit of difference quotients). -/
lemma aestronglyMeasurable_deriv_param {g : ℝ → ℝ → ℝ} {β β₁ : ℝ} (hβ : β₁ ≤ β)
    (hc : ∀ b, β₁ ≤ b → ContinuousOn (g b) (Ici 0))
    (hd : ∀ x, 0 ≤ x → HasDerivAt (fun b => g b x) (deriv (fun b => g b x) β) β) :
    AEStronglyMeasurable (fun x => deriv (fun b => g b x) β) (volume.restrict (Ioi 0)) := by
  have hq : ∀ n : ℕ, AEStronglyMeasurable
      (fun x => ((n : ℝ) + 1) * (g (β + 1 / ((n : ℝ) + 1)) x - g β x))
      (volume.restrict (Ioi 0)) := by
    intro n
    have hb : β₁ ≤ β + 1 / ((n : ℝ) + 1) := by
      have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have hA : ContinuousOn (g (β + 1 / ((n : ℝ) + 1))) (Ioi 0) :=
      (hc _ hb).mono Ioi_subset_Ici_self
    have hB : ContinuousOn (g β) (Ioi 0) := (hc β hβ).mono Ioi_subset_Ici_self
    have h1 : ContinuousOn (fun x => ((n : ℝ) + 1) * (g (β + 1 / ((n : ℝ) + 1)) x - g β x))
        (Ioi 0) := by
      intro x hx
      exact continuousWithinAt_const.mul ((hA x hx).sub (hB x hx))
    exact h1.aestronglyMeasurable measurableSet_Ioi
  refine aestronglyMeasurable_of_tendsto_ae atTop hq ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)
  have h := (hd x (le_of_lt hx)).tendsto_slope_zero_right
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    exact Eventually.of_forall fun n => by
      show (0 : ℝ) < 1 / ((n : ℝ) + 1)
      positivity
  have hc' := h.comp ht
  refine hc'.congr (fun n => ?_)
  simp only [Function.comp_apply, smul_eq_mul, one_div, inv_inv]

/-- The profile is continuous on `[0, ∞)` for every large `β`. -/
lemma profile_continuousOn (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ContinuousOn (fun x => asmW K K' β ν (mZero K K' β ν) x) (Ici 0) ∧
      ContinuousOn (fun x => asmF K K' β ν (mZero K K' β ν) x) (Ici 0) := by
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  refine ⟨max βZ βA, fun β hβ ν hν => ?_⟩
  obtain ⟨hy, hy0⟩ := hZ β (le_trans (le_max_left _ _) hβ) ν hν
  have F := hA β (le_trans (le_max_right _ _) hβ) ν hν _ hy hy0
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · exact (F.ode x hx).2.2.1.continuousAt.continuousWithinAt
  · exact (F.ode x hx).1.continuousAt.continuousWithinAt

/-- **Measurability of `ẇ` and `ṙ` on `(0, ∞)`** for the constructed family. -/
theorem dot_aestronglyMeasurable (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      AEStronglyMeasurable (fun x => wDot K K' ν β x) (volume.restrict (Ioi 0)) ∧
      AEStronglyMeasurable (fun x => rDot K K' ν β x) (volume.restrict (Ioi 0)) := by
  obtain ⟨βc, hc⟩ := profile_continuousOn hF
  obtain ⟨βd, hd⟩ := profile_H6_dot hF
  refine ⟨max βc βd, fun β hβ ν hν => ?_⟩
  have hβc : βc ≤ β := le_trans (le_max_left _ _) hβ
  have hβd : βd ≤ β := le_trans (le_max_right _ _) hβ
  refine ⟨?_, ?_⟩
  · have h := aestronglyMeasurable_deriv_param (g := fun b x => asmW K K' b ν (mZero K K' b ν) x)
      hβc (fun b hb => (hc b hb ν hν).1) (fun x hx => (hd β hβd ν hν x hx).1)
    exact (aestronglyMeasurable_const (b := β)).mul h
  · have h := aestronglyMeasurable_deriv_param
      (g := fun b x => 1 / ν * exp (asmW K K' b ν (mZero K K' b ν) x) *
        asmF K K' b ν (mZero K K' b ν) x)
      hβc (fun b hb => (continuousOn_const.mul ((hc b hb ν hν).1.rexp)).mul (hc b hb ν hν).2)
      (fun x hx => (hd β hβd ν hν x hx).2.1)
    exact (aestronglyMeasurable_const (b := β)).mul h

/-! ### The pointwise density `h[Y] = (Ėy_u + (Ef)˙y_v)/√E` in the three regions -/

/-- Cold region: `|Eẇ| ≤ 650P_*E`, `|νṙ| ≤ 33150P_*²E`, `√E ≤ ε`. -/
lemma hY_cold_point {E ν wD rD yu yv Ps ε : ℝ} (hE : 0 < E) (hPs : 0 ≤ Ps)
    (h1 : |E * wD| ≤ 650 * Ps * E) (h2 : |ν * rD| ≤ 33150 * Ps ^ 2 * E) (hε : √E ≤ ε) :
    |(E * wD * yu + ν * rD * yv) / √E| ≤ (650 * Ps + 33150 * Ps ^ 2) * ε * (|yu| + |yv|) := by
  have hs : 0 < √E := Real.sqrt_pos.mpr hE
  have hEs : E / √E = √E := by
    rw [div_eq_iff hs.ne']; exact (Real.mul_self_sqrt hE.le).symm
  have e : (E * wD * yu + ν * rD * yv) / √E = (E * wD) / √E * yu + (ν * rD) / √E * yv := by
    field_simp
  rw [e]
  have k1 : |(E * wD) / √E| ≤ 650 * Ps * ε := by
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
    calc |E * wD| ≤ 650 * Ps * E := h1
      _ = 650 * Ps * √E * √E := by rw [mul_assoc (650 * Ps) (√E), Real.mul_self_sqrt hE.le]
      _ ≤ 650 * Ps * ε * √E := by
          apply mul_le_mul_of_nonneg_right _ hs.le
          exact mul_le_mul_of_nonneg_left hε (by positivity)
  have k2 : |(ν * rD) / √E| ≤ 33150 * Ps ^ 2 * ε := by
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
    calc |ν * rD| ≤ 33150 * Ps ^ 2 * E := h2
      _ = 33150 * Ps ^ 2 * √E * √E := by
          rw [mul_assoc (33150 * Ps ^ 2) (√E), Real.mul_self_sqrt hE.le]
      _ ≤ 33150 * Ps ^ 2 * ε * √E := by
          apply mul_le_mul_of_nonneg_right _ hs.le
          exact mul_le_mul_of_nonneg_left hε (by positivity)
  have hε0 : 0 ≤ ε := le_trans hs.le hε
  calc |(E * wD) / √E * yu + (ν * rD) / √E * yv|
      ≤ |(E * wD) / √E| * |yu| + |(ν * rD) / √E| * |yv| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ 650 * Ps * ε * |yu| + 33150 * Ps ^ 2 * ε * |yv| :=
        add_le_add (mul_le_mul_of_nonneg_right k1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_right k2 (abs_nonneg _))
    _ ≤ (650 * Ps + 33150 * Ps ^ 2) * ε * (|yu| + |yv|) := by
        have a1 : 0 ≤ 650 * Ps * ε * |yv| := by positivity
        have a2 : 0 ≤ 33150 * Ps ^ 2 * ε * |yu| := by positivity
        nlinarith

/-- Strip: `|ẇ|r + |ṙ| ≤ Cr`, `r = ν⁻¹Ef > 0`. -/
lemma hY_strip_point {E f ν wD rD yu yv C : ℝ} (hE : 0 < E) (hf : 0 < f) (hν : 0 < ν)
    (h : |wD| * (1 / ν * E * f) + |rD| ≤ C * (1 / ν * E * f)) :
    |(E * wD * yu + ν * rD * yv) / √E| ≤ C * √E * |yu| + C * f * √E * |yv| := by
  have hs : 0 < √E := Real.sqrt_pos.mpr hE
  have hr : 0 < 1 / ν * E * f := by positivity
  have hw : |wD| ≤ C := by
    have h' : |wD| * (1 / ν * E * f) ≤ C * (1 / ν * E * f) := by linarith [abs_nonneg rD]
    exact le_of_mul_le_mul_right h' hr
  have hrd : |rD| ≤ C * (1 / ν * E * f) := by linarith [mul_nonneg (abs_nonneg wD) hr.le]
  have hEs : E / √E = √E := by
    rw [div_eq_iff hs.ne']; exact (Real.mul_self_sqrt hE.le).symm
  have e : (E * wD * yu + ν * rD * yv) / √E = √E * wD * yu + ν * rD / √E * yv := by
    calc (E * wD * yu + ν * rD * yv) / √E = E / √E * (wD * yu) + ν * rD / √E * yv := by ring
      _ = √E * wD * yu + ν * rD / √E * yv := by rw [hEs]; ring
  rw [e]
  have k1 : |√E * wD * yu| ≤ C * √E * |yu| := by
    rw [abs_mul, abs_mul, abs_of_pos hs]
    have := mul_le_mul_of_nonneg_left hw hs.le
    nlinarith [abs_nonneg yu]
  have k2 : |ν * rD / √E * yv| ≤ C * f * √E * |yv| := by
    rw [abs_mul, abs_div, abs_mul, abs_of_pos hν, abs_of_pos hs]
    have h3 : ν * |rD| ≤ C * E * f := by
      have := mul_le_mul_of_nonneg_left hrd hν.le
      have e2 : ν * (C * (1 / ν * E * f)) = C * E * f := by field_simp
      linarith
    have h4 : ν * |rD| / √E ≤ C * f * √E := by
      rw [div_le_iff₀ hs]
      calc ν * |rD| ≤ C * E * f := h3
        _ = C * f * √E * √E := by rw [mul_assoc (C * f) (√E), Real.mul_self_sqrt hE.le]; ring
    exact mul_le_mul_of_nonneg_right h4 (abs_nonneg _)
  calc |√E * wD * yu + ν * rD / √E * yv| ≤ |√E * wD * yu| + |ν * rD / √E * yv| := abs_add_le _ _
    _ ≤ C * √E * |yu| + C * f * √E * |yv| := add_le_add k1 k2

/-- Hot region: `|ẇ| ≤ 450`, `|ṙ| ≤ 30600P_*(1 + x)r`, and `30600P_*√Ef ≤ δ`. -/
lemma hY_hot_point {E f ν wD rD yu yv Ps x δ : ℝ} (hE : 0 < E) (hf : 0 < f) (hν : 0 < ν)
    (hx : 0 ≤ x) (h1 : |wD| ≤ 450) (h2 : |rD| ≤ 30600 * Ps * (1 + x) * (1 / ν * E * f))
    (hδ : 30600 * Ps * √E * f ≤ δ) :
    |(E * wD * yu + ν * rD * yv) / √E| ≤ 450 * √E * |yu| + δ * (1 + x) * |yv| := by
  have hs : 0 < √E := Real.sqrt_pos.mpr hE
  have hEs : E / √E = √E := by
    rw [div_eq_iff hs.ne']; exact (Real.mul_self_sqrt hE.le).symm
  have e : (E * wD * yu + ν * rD * yv) / √E = √E * wD * yu + ν * rD / √E * yv := by
    calc (E * wD * yu + ν * rD * yv) / √E = E / √E * (wD * yu) + ν * rD / √E * yv := by ring
      _ = √E * wD * yu + ν * rD / √E * yv := by rw [hEs]; ring
  rw [e]
  have k1 : |√E * wD * yu| ≤ 450 * √E * |yu| := by
    rw [abs_mul, abs_mul, abs_of_pos hs]
    have := mul_le_mul_of_nonneg_left h1 hs.le
    nlinarith [abs_nonneg yu]
  have k2 : |ν * rD / √E * yv| ≤ δ * (1 + x) * |yv| := by
    rw [abs_mul, abs_div, abs_mul, abs_of_pos hν, abs_of_pos hs]
    have h3 : ν * |rD| ≤ 30600 * Ps * (1 + x) * (E * f) := by
      have := mul_le_mul_of_nonneg_left h2 hν.le
      have e2 : ν * (30600 * Ps * (1 + x) * (1 / ν * E * f)) = 30600 * Ps * (1 + x) * (E * f) := by
        field_simp
      linarith
    have h4 : ν * |rD| / √E ≤ δ * (1 + x) := by
      rw [div_le_iff₀ hs]
      calc ν * |rD| ≤ 30600 * Ps * (1 + x) * (E * f) := h3
        _ = (30600 * Ps * √E * f) * (1 + x) * √E := by
            have h5 : √E * √E = E := Real.mul_self_sqrt hE.le
            calc 30600 * Ps * (1 + x) * (E * f) = 30600 * Ps * (1 + x) * ((√E * √E) * f) := by
                  rw [h5]
              _ = (30600 * Ps * √E * f) * (1 + x) * √E := by ring
        _ ≤ δ * (1 + x) * √E := by
            apply mul_le_mul_of_nonneg_right _ hs.le
            exact mul_le_mul_of_nonneg_right hδ (by linarith)
    exact mul_le_mul_of_nonneg_right h4 (abs_nonneg _)
  calc |√E * wD * yu + ν * rD / √E * yv| ≤ |√E * wD * yu| + |ν * rD / √E * yv| := abs_add_le _ _
    _ ≤ 450 * √E * |yu| + δ * (1 + x) * |yv| := add_le_add k1 k2

/-! ### The `L²` aggregation -/

/-- `√(x + y + z) ≤ √x + √y + √z` for nonnegative reals. -/
lemma sqrt_add3_le {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    √(x + y + z) ≤ √x + √y + √z := by
  rw [Real.sqrt_le_left (by positivity)]
  have h1 := Real.sq_sqrt hx
  have h2 := Real.sq_sqrt hy
  have h3 := Real.sq_sqrt hz
  nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y, Real.sqrt_nonneg z,
    mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y),
    mul_nonneg (Real.sqrt_nonneg y) (Real.sqrt_nonneg z),
    mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg z)]

/-- **The `L²` aggregation of the regional bounds of `h[Y]`**: if on `(0, ∞)`
`|h| ≤ A√E|y_u| + 1_{[x_c, x_h]}B√E S + c(1 + x)(|y_u| + |y_v|)`, then
`√(∫m h²) ≤ √3A‖√Ey_u‖ + √3BS√(∫_{[x_c,x_h]}mE) + √6c‖(1 + x)Y‖`. -/
theorem hY_L2 {a xc xh A B c S Pm : ℝ} {E h yu yv : ℝ → ℝ}
    (ha : 0 ≤ a) (hxc : 0 < xc) (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 ≤ c) (hS : 0 ≤ S)
    (hEpos : ∀ x, 0 < x → 0 < E x) (hEle : ∀ x, 0 < x → E x ≤ Pm)
    (hEm : AEStronglyMeasurable E (volume.restrict (Ioi 0)))
    (hEc : ContinuousOn E (Icc xc xh))
    (hhm : AEStronglyMeasurable h (volume.restrict (Ioi 0)))
    (hyum : AEStronglyMeasurable yu (volume.restrict (Ioi 0)))
    (hyvm : AEStronglyMeasurable yv (volume.restrict (Ioi 0)))
    (hint : IntegrableOn (fun x => gw a x * (1 + x) ^ 2 * (yu x ^ 2 + yv x ^ 2)) (Ioi 0))
    (hpt : ∀ x, 0 < x → |h x| ≤ A * √(E x) * |yu x| +
      (Icc xc xh).indicator (fun x => B * √(E x) * S) x + c * (1 + x) * (|yu x| + |yv x|)) :
    IntegrableOn (fun x => gw a x * h x ^ 2) (Ioi 0) ∧
    √(∫ x in Ioi 0, gw a x * h x ^ 2) ≤
      √3 * A * √(∫ x in Ioi 0, gw a x * E x * yu x ^ 2) +
      √3 * B * S * √(∫ x in Icc xc xh, gw a x * E x) +
      √6 * c * √(∫ x in Ioi 0, gw a x * (1 + x) ^ 2 * (yu x ^ 2 + yv x ^ 2)) := by
  set T := Icc xc xh with hT
  have hTsub : T ⊆ Ioi 0 := fun x hx => lt_of_lt_of_le hxc hx.1
  have hgm : AEStronglyMeasurable (gw a) (volume.restrict (Ioi 0)) :=
    (continuous_gw a).aestronglyMeasurable
  -- the three majorant pieces
  have hP0 : 0 ≤ Pm := le_trans (hEpos 1 one_pos).le (hEle 1 one_pos)
  have hX : IntegrableOn (fun x => gw a x * E x * yu x ^ 2) (Ioi 0) := by
    refine Integrable.mono' (hint.const_mul Pm) ((hgm.mul hEm).mul (hyum.pow 2)) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)
    have hg := (gw_pos a x).le
    have hE0 := (hEpos x hx).le
    have hx0 : 0 ≤ x := le_of_lt hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : 1 ≤ (1 + x) ^ 2 := one_le_pow₀ (by linarith)
    have h2 : yu x ^ 2 ≤ yu x ^ 2 + yv x ^ 2 := by nlinarith [sq_nonneg (yv x)]
    calc gw a x * E x * yu x ^ 2 ≤ gw a x * Pm * (1 * (yu x ^ 2 + yv x ^ 2)) := by
          rw [one_mul]
          apply mul_le_mul (mul_le_mul_of_nonneg_left (hEle x hx) hg) h2 (sq_nonneg _)
            (mul_nonneg hg hP0)
      _ ≤ gw a x * Pm * ((1 + x) ^ 2 * (yu x ^ 2 + yv x ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hg hP0)
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = Pm * (gw a x * (1 + x) ^ 2 * (yu x ^ 2 + yv x ^ 2)) := by ring
  have hIT : IntegrableOn (fun x => gw a x * E x) T :=
    ((continuous_gw a).continuousOn.mul hEc).integrableOn_compact isCompact_Icc
  -- the pointwise majorant of `m h²`
  have hmaj : ∀ x, 0 < x → gw a x * h x ^ 2 ≤
      3 * A ^ 2 * (gw a x * E x * yu x ^ 2) +
      3 * B ^ 2 * S ^ 2 * T.indicator (fun x => gw a x * E x) x +
      6 * c ^ 2 * (gw a x * (1 + x) ^ 2 * (yu x ^ 2 + yv x ^ 2)) := by
    intro x hx
    have hg := (gw_pos a x).le
    have hE0 := (hEpos x hx).le
    have hs := Real.sqrt_nonneg (E x)
    have hsq : √(E x) ^ 2 = E x := Real.sq_sqrt hE0
    set p := A * √(E x) * |yu x| with hp
    set q := T.indicator (fun x => B * √(E x) * S) x with hq
    set r := c * (1 + x) * (|yu x| + |yv x|) with hr
    have hp0 : 0 ≤ p := by positivity
    have hq0 : 0 ≤ q := by
      rw [hq]; exact Set.indicator_nonneg (fun y _ => by positivity) x
    have hr0 : 0 ≤ r := by
      have : 0 ≤ 1 + x := by linarith
      positivity
    have h1 : h x ^ 2 ≤ (p + q + r) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hpt x hx) 2
    have h2 : (p + q + r) ^ 2 ≤ 3 * (p ^ 2 + q ^ 2 + r ^ 2) := by
      nlinarith [sq_nonneg (p - q), sq_nonneg (q - r), sq_nonneg (p - r)]
    have hp2 : p ^ 2 = A ^ 2 * (E x * yu x ^ 2) := by
      rw [hp, mul_pow, mul_pow, hsq, sq_abs]; ring
    have hq2 : q ^ 2 = B ^ 2 * S ^ 2 * T.indicator (fun x => E x) x := by
      rw [hq]
      by_cases hxT : x ∈ T
      · rw [Set.indicator_of_mem hxT, Set.indicator_of_mem hxT, mul_pow, mul_pow, hsq]; ring
      · rw [Set.indicator_of_notMem hxT, Set.indicator_of_notMem hxT]; ring
    have hr2 : r ^ 2 ≤ 2 * c ^ 2 * ((1 + x) ^ 2 * (yu x ^ 2 + yv x ^ 2)) := by
      rw [hr]
      have : (|yu x| + |yv x|) ^ 2 ≤ 2 * (yu x ^ 2 + yv x ^ 2) := by
        have e1 : |yu x| ^ 2 = yu x ^ 2 := sq_abs _
        have e2 : |yv x| ^ 2 = yv x ^ 2 := sq_abs _
        nlinarith [sq_nonneg (|yu x| - |yv x|)]
      have e : (c * (1 + x) * (|yu x| + |yv x|)) ^ 2 =
          c ^ 2 * (1 + x) ^ 2 * (|yu x| + |yv x|) ^ 2 := by ring
      rw [e]
      have hc2 : 0 ≤ c ^ 2 * (1 + x) ^ 2 := by positivity
      nlinarith
    have hind : gw a x * T.indicator (fun x => E x) x = T.indicator (fun x => gw a x * E x) x := by
      by_cases hxT : x ∈ T
      · rw [Set.indicator_of_mem hxT, Set.indicator_of_mem hxT]
      · rw [Set.indicator_of_notMem hxT, Set.indicator_of_notMem hxT, mul_zero]
    calc gw a x * h x ^ 2 ≤ gw a x * (3 * (p ^ 2 + q ^ 2 + r ^ 2)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hg
      _ ≤ gw a x * (3 * (A ^ 2 * (E x * yu x ^ 2) +
            B ^ 2 * S ^ 2 * T.indicator (fun x => E x) x +
            2 * c ^ 2 * ((1 + x) ^ 2 * (yu x ^ 2 + yv x ^ 2)))) := by
          rw [hp2, hq2]
          apply mul_le_mul_of_nonneg_left _ hg
          linarith
      _ = 3 * A ^ 2 * (gw a x * E x * yu x ^ 2) +
            3 * B ^ 2 * S ^ 2 * (gw a x * T.indicator (fun x => E x) x) +
            6 * c ^ 2 * (gw a x * (1 + x) ^ 2 * (yu x ^ 2 + yv x ^ 2)) := by ring
      _ = 3 * A ^ 2 * (gw a x * E x * yu x ^ 2) +
            3 * B ^ 2 * S ^ 2 * T.indicator (fun x => gw a x * E x) x +
            6 * c ^ 2 * (gw a x * (1 + x) ^ 2 * (yu x ^ 2 + yv x ^ 2)) := by rw [hind]
  -- integrability of the majorant
  have hIndI : IntegrableOn (fun x => T.indicator (fun x => gw a x * E x) x) (Ioi 0) := by
    have := (integrable_indicator_iff measurableSet_Icc).2 hIT
    exact this.integrableOn
  have hG : IntegrableOn (fun x => 3 * A ^ 2 * (gw a x * E x * yu x ^ 2) +
      3 * B ^ 2 * S ^ 2 * T.indicator (fun x => gw a x * E x) x +
      6 * c ^ 2 * (gw a x * (1 + x) ^ 2 * (yu x ^ 2 + yv x ^ 2))) (Ioi 0) :=
    ((hX.const_mul _).add (hIndI.const_mul _)).add (hint.const_mul _)
  have hmhm : AEStronglyMeasurable (fun x => gw a x * h x ^ 2) (volume.restrict (Ioi 0)) :=
    hgm.mul (hhm.pow 2)
  have hmh : IntegrableOn (fun x => gw a x * h x ^ 2) (Ioi 0) := by
    refine Integrable.mono' hG hmhm ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gw_pos a x).le (sq_nonneg _))]
    exact hmaj x hx
  refine ⟨hmh, ?_⟩
  -- integrate
  have hle : ∫ x in Ioi 0, gw a x * h x ^ 2 ≤
      3 * A ^ 2 * (∫ x in Ioi 0, gw a x * E x * yu x ^ 2) +
      3 * B ^ 2 * S ^ 2 * (∫ x in Icc xc xh, gw a x * E x) +
      6 * c ^ 2 * (∫ x in Ioi 0, gw a x * (1 + x) ^ 2 * (yu x ^ 2 + yv x ^ 2)) := by
    have hmono := setIntegral_mono_on hmh hG measurableSet_Ioi hmaj
    have i1 : IntegrableOn (fun x => 3 * A ^ 2 * (gw a x * E x * yu x ^ 2)) (Ioi 0) :=
      hX.const_mul _
    have i2 : IntegrableOn (fun x => 3 * B ^ 2 * S ^ 2 * T.indicator (fun x => gw a x * E x) x)
        (Ioi 0) := hIndI.const_mul _
    have i3 : IntegrableOn (fun x => 6 * c ^ 2 * (gw a x * (1 + x) ^ 2 * (yu x ^ 2 + yv x ^ 2)))
        (Ioi 0) := hint.const_mul _
    have i12 : IntegrableOn (fun x => 3 * A ^ 2 * (gw a x * E x * yu x ^ 2) +
        3 * B ^ 2 * S ^ 2 * T.indicator (fun x => gw a x * E x) x) (Ioi 0) := i1.add i2
    rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
      integral_const_mul] at hmono
    have hind : ∫ x in Ioi 0, T.indicator (fun x => gw a x * E x) x =
        ∫ x in Icc xc xh, gw a x * E x := by
      rw [setIntegral_indicator measurableSet_Icc]
      congr 1
      rw [Set.inter_eq_right.mpr hTsub]
    rw [hind] at hmono
    exact hmono
  have hX0 : 0 ≤ ∫ x in Ioi 0, gw a x * E x * yu x ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi fun x hx =>
      mul_nonneg (mul_nonneg (gw_pos a x).le (hEpos x hx).le) (sq_nonneg _)
  have hI0 : 0 ≤ ∫ x in Icc xc xh, gw a x * E x :=
    setIntegral_nonneg measurableSet_Icc fun x hx =>
      mul_nonneg (gw_pos a x).le (hEpos x (lt_of_lt_of_le hxc hx.1)).le
  have hZ0 : 0 ≤ ∫ x in Ioi 0, gw a x * (1 + x) ^ 2 * (yu x ^ 2 + yv x ^ 2) :=
    setIntegral_nonneg measurableSet_Ioi fun x hx =>
      mul_nonneg (mul_nonneg (gw_pos a x).le (sq_nonneg _)) (by positivity)
  calc √(∫ x in Ioi 0, gw a x * h x ^ 2)
      ≤ √(3 * A ^ 2 * (∫ x in Ioi 0, gw a x * E x * yu x ^ 2) +
          3 * B ^ 2 * S ^ 2 * (∫ x in Icc xc xh, gw a x * E x) +
          6 * c ^ 2 * (∫ x in Ioi 0, gw a x * (1 + x) ^ 2 * (yu x ^ 2 + yv x ^ 2))) :=
        Real.sqrt_le_sqrt hle
    _ ≤ √(3 * A ^ 2 * (∫ x in Ioi 0, gw a x * E x * yu x ^ 2)) +
          √(3 * B ^ 2 * S ^ 2 * (∫ x in Icc xc xh, gw a x * E x)) +
          √(6 * c ^ 2 * (∫ x in Ioi 0, gw a x * (1 + x) ^ 2 * (yu x ^ 2 + yv x ^ 2))) :=
        sqrt_add3_le (by positivity) (by positivity) (by positivity)
    _ = √3 * A * √(∫ x in Ioi 0, gw a x * E x * yu x ^ 2) +
          √3 * B * S * √(∫ x in Icc xc xh, gw a x * E x) +
          √6 * c * √(∫ x in Ioi 0, gw a x * (1 + x) ^ 2 * (yu x ^ 2 + yv x ^ 2)) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_mul (by positivity), Real.sqrt_sq hA, Real.sqrt_sq hB, Real.sqrt_sq hS,
          Real.sqrt_sq hc]

/-! ### Scalar facts for the regional bounds -/

/-- `P_* ≤ 480aP` from `P_* ≤ 4√ae^{a/2}` and `e^{a/2} ≤ 120P`. -/
lemma Pstar_le_mul {a P : ℝ} (ha : 1 ≤ a) (hm : 1 / 120 ≤ P * exp (-(a / 2))) :
    Pstar a ≤ 480 * a * P := by
  have h2 := (Pstar_bounds ha).2
  have hP1 : exp (a / 2) ≤ 120 * P := by
    have e : P * exp (-(a / 2)) * exp (a / 2) = P := by
      rw [mul_assoc, ← exp_add]; simp
    have := mul_le_mul_of_nonneg_right hm (exp_pos (a / 2)).le
    rw [e] at this
    linarith
  have hsa : √a ≤ a := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hs0 : 0 ≤ √a := Real.sqrt_nonneg a
  calc Pstar a ≤ 4 * √a * exp (a / 2) := h2
    _ ≤ 4 * a * (120 * P) := by
        apply mul_le_mul (by linarith) hP1 (exp_pos _).le (by linarith)
    _ = 480 * a * P := by ring

/-- The cold coefficient is at most `1/(3P³)`. -/
lemma cold_coeff_small {a P Ps C : ℝ} (ha : 1 ≤ a) (hP : 1 ≤ P) (hPs0 : 0 ≤ Ps)
    (hPs : Ps ≤ 480 * a * P) (hC : 0 ≤ C) (hL : 3 * 10 ^ 10 * a ^ 2 * (√C + 1) ≤ P ^ 194) :
    (650 * Ps + 33150 * Ps ^ 2) * (√C / P ^ 199) ≤ 1 / (3 * P ^ 3) := by
  have hP0 : 0 < P := by linarith
  have hsC := Real.sqrt_nonneg C
  have h1 : 650 * Ps + 33150 * Ps ^ 2 ≤ 10 ^ 10 * a ^ 2 * P ^ 2 := by
    have hPs2 : Ps ^ 2 ≤ (480 * a * P) ^ 2 := pow_le_pow_left₀ hPs0 hPs 2
    have haP : a * P ≤ a ^ 2 * P ^ 2 := by nlinarith [mul_le_mul ha hP zero_le_one (by linarith)]
    nlinarith
  have hpow : P ^ 199 = P ^ 194 * P ^ 5 := by ring
  have hP5 : 0 < P ^ 5 := by positivity
  have key : 3 * 10 ^ 10 * a ^ 2 * √C * P ^ 5 ≤ P ^ 199 := by
    rw [hpow]
    have : 3 * 10 ^ 10 * a ^ 2 * √C ≤ P ^ 194 := by nlinarith [sq_nonneg a]
    exact mul_le_mul_of_nonneg_right this hP5.le
  calc (650 * Ps + 33150 * Ps ^ 2) * (√C / P ^ 199)
      ≤ (10 ^ 10 * a ^ 2 * P ^ 2) * (√C / P ^ 199) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (3 * 10 ^ 10 * a ^ 2 * √C * P ^ 5) / P ^ 199 / (3 * P ^ 3) := by
        field_simp
    _ ≤ 1 / (3 * P ^ 3) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        rw [div_le_one (by positivity)]
        exact key

/-- The hot coefficient near the cut: `30600P_*√Ef ≤ 1/(3P³)` when `f ≤ 70P⁻⁸`, `√E ≤ P`. -/
lemma hot_near_small {a P Ps sE f : ℝ} (ha : 1 ≤ a) (hP : 1 ≤ P) (hPs0 : 0 ≤ Ps)
    (hPs : Ps ≤ 480 * a * P) (hsE0 : 0 ≤ sE) (hsE : sE ≤ P) (hf0 : 0 ≤ f)
    (hf : f ≤ 70 / P ^ 8) (hL : 4 * 10 ^ 9 * a ≤ P ^ 3) :
    30600 * Ps * sE * f ≤ 1 / (3 * P ^ 3) := by
  have hP0 : 0 < P := by linarith
  have h1 : 30600 * Ps * sE * f ≤ 30600 * (480 * a * P) * P * (70 / P ^ 8) := by
    apply mul_le_mul _ hf hf0 (by positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hPs (by norm_num)) hsE hsE0 (by positivity)
  have h2 : 30600 * (480 * a * P) * P * (70 / P ^ 8) = 1028160000 * a / P ^ 6 := by
    field_simp
    norm_num
  rw [h2] at h1
  refine h1.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : P ^ 6 = P ^ 3 * P ^ 3 := by ring
  rw [this]
  have hP3 : 1 ≤ P ^ 3 := one_le_pow₀ hP
  nlinarith

/-- The hot coefficient far out: `30600P_*√Ef ≤ 1/(3P³)` when `E ≥ P²/(400(1 + x)²)` and
`Ef ≤ e^{-P/50}/(1 + x)`. -/
lemma hot_far_small {a P Ps E f x : ℝ} (ha : 1 ≤ a) (hP : 1 ≤ P) (hPs0 : 0 ≤ Ps)
    (hPs : Ps ≤ 480 * a * P) (hx : 0 ≤ x) (hE0 : 0 < E) (hf0 : 0 ≤ f)
    (hElo : P ^ 2 / (400 * (1 + x) ^ 2) ≤ E) (hEf : E * f ≤ exp (-(P / 50)) / (1 + x))
    (hL : 10 ^ 9 * a * P ^ 3 ≤ exp (P / 50)) :
    30600 * Ps * √E * f ≤ 1 / (3 * P ^ 3) := by
  have hP0 : 0 < P := by linarith
  have hx1 : 0 < 1 + x := by linarith
  have hs : 0 < √E := Real.sqrt_pos.mpr hE0
  -- `√E ≥ P/(20(1 + x))`
  have hsE : P / (20 * (1 + x)) ≤ √E := by
    rw [Real.le_sqrt (by positivity) hE0.le]
    calc (P / (20 * (1 + x))) ^ 2 = P ^ 2 / (400 * (1 + x) ^ 2) := by
          rw [div_pow, mul_pow]; norm_num
      _ ≤ E := hElo
  -- `√Ef = Ef/√E ≤ 20e^{-P/50}/P`
  have hsf : √E * f ≤ 20 * exp (-(P / 50)) / P := by
    have e : √E * f = E * f / √E := by
      field_simp
      rw [Real.sq_sqrt hE0.le]
      ring
    rw [e, div_le_div_iff₀ hs hP0]
    have h1 : E * f * P ≤ exp (-(P / 50)) / (1 + x) * P :=
      mul_le_mul_of_nonneg_right hEf hP0.le
    have h2 : exp (-(P / 50)) / (1 + x) * P = 20 * exp (-(P / 50)) * (P / (20 * (1 + x))) := by
      field_simp
    have h3 : 20 * exp (-(P / 50)) * (P / (20 * (1 + x))) ≤ 20 * exp (-(P / 50)) * √E :=
      mul_le_mul_of_nonneg_left hsE (by positivity)
    linarith
  have hexp : exp (-(P / 50)) * exp (P / 50) = 1 := by rw [← exp_add]; simp
  have hepos := exp_pos (P / 50)
  calc 30600 * Ps * √E * f = 30600 * Ps * (√E * f) := by ring
    _ ≤ 30600 * (480 * a * P) * (20 * exp (-(P / 50)) / P) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hPs (by norm_num)) hsf
          (mul_nonneg hs.le hf0) (by positivity)
    _ = 293760000 * a * exp (-(P / 50)) := by field_simp; norm_num
    _ ≤ 1 / (3 * P ^ 3) := by
        rw [le_div_iff₀ (by positivity)]
        have : 293760000 * a * exp (-(P / 50)) * (3 * P ^ 3) =
            (881280000 * a * P ^ 3) * exp (-(P / 50)) := by ring
        rw [this]
        have h4 : 881280000 * a * P ^ 3 ≤ exp (P / 50) := by
          have : 0 ≤ a * P ^ 3 := by positivity
          nlinarith
        calc 881280000 * a * P ^ 3 * exp (-(P / 50)) ≤ exp (P / 50) * exp (-(P / 50)) :=
              mul_le_mul_of_nonneg_right h4 (exp_pos _).le
          _ = 1 := by rw [mul_comm]; exact hexp

/-! ### The three regions at one point -/

/-- **Cold region at one point**: `|h| ≤ (|y_u| + |y_v|)/(3P³)` and `|Eẇ| + |νṙ| ≤ P²`. -/
lemma hY_cold_region {a P Ps C E ν wD rD : ℝ} (ha : 1 ≤ a) (hP : 1 ≤ P) (hPs0 : 0 ≤ Ps)
    (hPs : Ps ≤ 480 * a * P) (hC : 0 ≤ C) (hL : 3 * 10 ^ 10 * a ^ 2 * (√C + 1) ≤ P ^ 194)
    (hE0 : 0 < E) (hE : E ≤ C * P ^ 2 * (1 / P ^ 400))
    (h1 : |E * wD| ≤ 650 * Ps * E) (h2 : |ν * rD| ≤ 33150 * Ps ^ 2 * E) :
    (∀ yu yv : ℝ, |(E * wD * yu + ν * rD * yv) / √E| ≤ 1 / (3 * P ^ 3) * (|yu| + |yv|)) ∧
    |E * wD| + |ν * rD| ≤ P ^ 2 := by
  have hP0 : 0 < P := by linarith
  have hsE : √E ≤ √C / P ^ 199 := by
    have e : C * P ^ 2 * (1 / P ^ 400) = (√C / P ^ 199) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hC]; field_simp
    rw [e] at hE
    calc √E ≤ √((√C / P ^ 199) ^ 2) := Real.sqrt_le_sqrt hE
      _ = √C / P ^ 199 := Real.sqrt_sq (by positivity)
  have hk := cold_coeff_small ha hP hPs0 hPs hC hL
  refine ⟨fun yu yv => ?_, ?_⟩
  · have := hY_cold_point (yu := yu) (yv := yv) hE0 hPs0 h1 h2 hsE
    exact this.trans (mul_le_mul_of_nonneg_right hk (by positivity))
  · have hs := Real.sqrt_nonneg E
    have hEE : E = √E * √E := (Real.mul_self_sqrt hE0.le).symm
    have hsP : √E ≤ P := by
      have h3 : √C / P ^ 199 ≤ 1 := by
        have h4 : (650 * Ps + 33150 * Ps ^ 2) * (√C / P ^ 199) ≤ 1 / (3 * P ^ 3) := hk
        -- `√C/P^199 ≤ 1` follows from the hypothesis directly
        rw [div_le_one (by positivity)]
        have ha2 : 1 ≤ a ^ 2 := one_le_pow₀ ha
        have h5a : √C + 1 ≤ 3 * 10 ^ 10 * a ^ 2 * (√C + 1) :=
          le_mul_of_one_le_left (by positivity) (by nlinarith)
        have h5 : √C ≤ P ^ 194 := by linarith
        have h6 : P ^ 194 ≤ P ^ 199 := pow_le_pow_right₀ hP (by norm_num)
        linarith
      linarith
    have hcoef : (650 * Ps + 33150 * Ps ^ 2) * √E ≤ 1 / (3 * P ^ 3) :=
      le_trans (mul_le_mul_of_nonneg_left hsE (by positivity)) hk
    have h7 : |E * wD| + |ν * rD| ≤ ((650 * Ps + 33150 * Ps ^ 2) * √E) * √E := by
      have : (650 * Ps + 33150 * Ps ^ 2) * √E * √E = 650 * Ps * E + 33150 * Ps ^ 2 * E := by
        rw [mul_assoc, ← hEE]; ring
      linarith
    have h8 : ((650 * Ps + 33150 * Ps ^ 2) * √E) * √E ≤ 1 / (3 * P ^ 3) * P :=
      mul_le_mul hcoef hsP hs (by positivity)
    have h9 : 1 / (3 * P ^ 3) * P ≤ P ^ 2 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      have : 1 ≤ P ^ 4 := one_le_pow₀ hP
      nlinarith
    linarith

/-- **Strip at one point**: `|h| ≤ 3·10⁹(a + 1)²√E|y_u| + 3·10¹²(a + 1)³√E|y_v|` and
`|Eẇ| + |νṙ| ≤ 3·10¹²(a + 1)³P²`. -/
lemma hY_strip_region {a P E f ν wD rD Y : ℝ} (ha : 0 ≤ a) (hE0 : 0 < E) (hEP : E ≤ P ^ 2)
    (hf0 : 0 < f) (hν : 0 < ν) (hY0 : 0 ≤ Y) (hY : 1 + Y ≤ 192600 * (a + 1) ^ 2)
    (hf : f ≤ 800 * (a + 1))
    (h : |wD| * (1 / ν * E * f) + |rD| ≤ 10400 * (1 + Y) * (1 / ν * E * f)) :
    (∀ yu yv : ℝ, |(E * wD * yu + ν * rD * yv) / √E| ≤
      3 * 10 ^ 9 * (a + 1) ^ 2 * √E * |yu| + 3 * 10 ^ 12 * (a + 1) ^ 3 * √E * |yv|) ∧
    |E * wD| + |ν * rD| ≤ 3 * 10 ^ 12 * (a + 1) ^ 3 * P ^ 2 := by
  have hs := Real.sqrt_nonneg E
  have ha1 : 1 ≤ a + 1 := by linarith
  have hCs : 10400 * (1 + Y) ≤ 3 * 10 ^ 9 * (a + 1) ^ 2 := by nlinarith
  have hCs0 : 0 ≤ 10400 * (1 + Y) := by positivity
  have hr : 0 < 1 / ν * E * f := by positivity
  have hw : |wD| ≤ 10400 * (1 + Y) := by
    have h' : |wD| * (1 / ν * E * f) ≤ 10400 * (1 + Y) * (1 / ν * E * f) := by
      linarith [abs_nonneg rD]
    exact le_of_mul_le_mul_right h' hr
  have hrd : |rD| ≤ 10400 * (1 + Y) * (1 / ν * E * f) := by
    linarith [mul_nonneg (abs_nonneg wD) hr.le]
  have hCf : 10400 * (1 + Y) * f ≤ 3 * 10 ^ 12 * (a + 1) ^ 3 := by
    calc 10400 * (1 + Y) * f ≤ 3 * 10 ^ 9 * (a + 1) ^ 2 * (800 * (a + 1)) :=
          mul_le_mul hCs hf hf0.le (by positivity)
      _ ≤ 3 * 10 ^ 12 * (a + 1) ^ 3 := by nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ a + 1) 3]
  refine ⟨fun yu yv => ?_, ?_⟩
  · have hp := hY_strip_point (yu := yu) (yv := yv) hE0 hf0 hν h
    refine hp.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCs hs) (abs_nonneg _)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCf hs) (abs_nonneg _)
  · have k1 : |E * wD| ≤ 10400 * (1 + Y) * P ^ 2 := by
      rw [abs_mul, abs_of_pos hE0]
      calc E * |wD| ≤ P ^ 2 * (10400 * (1 + Y)) := mul_le_mul hEP hw (abs_nonneg _) (by positivity)
        _ = 10400 * (1 + Y) * P ^ 2 := by ring
    have k2 : |ν * rD| ≤ 10400 * (1 + Y) * f * P ^ 2 := by
      rw [abs_mul, abs_of_pos hν]
      have e : ν * (10400 * (1 + Y) * (1 / ν * E * f)) = 10400 * (1 + Y) * f * E := by
        field_simp
      calc ν * |rD| ≤ ν * (10400 * (1 + Y) * (1 / ν * E * f)) :=
            mul_le_mul_of_nonneg_left hrd hν.le
        _ = 10400 * (1 + Y) * f * E := e
        _ ≤ 10400 * (1 + Y) * f * P ^ 2 := mul_le_mul_of_nonneg_left hEP (by positivity)
    have hP2 : 0 ≤ P ^ 2 := sq_nonneg P
    have k3 : 10400 * (1 + Y) * P ^ 2 ≤ 3 * 10 ^ 9 * (a + 1) ^ 2 * P ^ 2 :=
      mul_le_mul_of_nonneg_right hCs hP2
    have k4 : 10400 * (1 + Y) * f * P ^ 2 ≤ 3 * 10 ^ 12 * (a + 1) ^ 3 * P ^ 2 :=
      mul_le_mul_of_nonneg_right hCf hP2
    -- `3·10⁹(a + 1)² + 3·10¹²(a + 1)³ ≤ 3·10¹²(a + 1)³ + …` is too big; sharpen with `f`'s bound
    have k5 : 10400 * (1 + Y) * P ^ 2 + 10400 * (1 + Y) * f * P ^ 2 ≤
        3 * 10 ^ 12 * (a + 1) ^ 3 * P ^ 2 := by
      have hsum : 10400 * (1 + Y) * (1 + f) ≤ 3 * 10 ^ 12 * (a + 1) ^ 3 := by
        calc 10400 * (1 + Y) * (1 + f) ≤ 3 * 10 ^ 9 * (a + 1) ^ 2 * (801 * (a + 1)) := by
              apply mul_le_mul hCs (by linarith) (by linarith) (by positivity)
          _ ≤ 3 * 10 ^ 12 * (a + 1) ^ 3 := by
              nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ a + 1) 3]
      have : 10400 * (1 + Y) * P ^ 2 + 10400 * (1 + Y) * f * P ^ 2 =
          10400 * (1 + Y) * (1 + f) * P ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hsum hP2
    linarith

/-- **Hot region at one point**: `|h| ≤ 3·10⁹(a + 1)²√E|y_u| + (1 + x)|y_v|/(3P³)` and
`|Eẇ| + |νṙ| ≤ 3·10¹²(a + 1)³P²`. -/
lemma hY_hot_region {a P Ps E f ν wD rD x : ℝ} (ha : 1 ≤ a) (hP : 1 ≤ P) (hPs0 : 0 ≤ Ps)
    (hPs : Ps ≤ 480 * a * P) (hx : 0 ≤ x) (hE0 : 0 < E) (hEP : E ≤ P ^ 2) (hf0 : 0 < f)
    (hν : 0 < ν) (h1 : |wD| ≤ 450) (h2 : |rD| ≤ 30600 * Ps * (1 + x) * (1 / ν * E * f))
    (hδ : 30600 * Ps * √E * f ≤ 1 / (3 * P ^ 3))
    (hfar : 2 ≤ x → E * f ≤ exp (-(P / 50)) / (1 + x))
    (hL : 10 ^ 9 * a * P ^ 3 ≤ exp (P / 50)) :
    (∀ yu yv : ℝ, |(E * wD * yu + ν * rD * yv) / √E| ≤
      3 * 10 ^ 9 * (a + 1) ^ 2 * √E * |yu| + 1 / (3 * P ^ 3) * (1 + x) * |yv|) ∧
    |E * wD| + |ν * rD| ≤ 3 * 10 ^ 12 * (a + 1) ^ 3 * P ^ 2 := by
  have hP0 : 0 < P := by linarith
  have hs := Real.sqrt_nonneg E
  have ha1 : 1 ≤ a + 1 := by linarith
  have h450 : (450 : ℝ) ≤ 3 * 10 ^ 9 * (a + 1) ^ 2 := by nlinarith
  refine ⟨fun yu yv => ?_, ?_⟩
  · have hp := hY_hot_point (yu := yu) (yv := yv) hE0 hf0 hν hx h1 h2 hδ
    refine hp.trans (add_le_add ?_ le_rfl)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h450 hs) (abs_nonneg _)
  · have k1 : |E * wD| ≤ 450 * P ^ 2 := by
      rw [abs_mul, abs_of_pos hE0]
      calc E * |wD| ≤ P ^ 2 * 450 := mul_le_mul hEP h1 (abs_nonneg _) (by positivity)
        _ = 450 * P ^ 2 := by ring
    have k2 : |ν * rD| ≤ 30600 * Ps * (1 + x) * (E * f) := by
      rw [abs_mul, abs_of_pos hν]
      have e : ν * (30600 * Ps * (1 + x) * (1 / ν * E * f)) = 30600 * Ps * (1 + x) * (E * f) := by
        field_simp
      calc ν * |rD| ≤ ν * (30600 * Ps * (1 + x) * (1 / ν * E * f)) :=
            mul_le_mul_of_nonneg_left h2 hν.le
        _ = _ := e
    have k3 : 30600 * Ps * (1 + x) * (E * f) ≤ P ^ 2 := by
      rcases le_or_gt 2 x with hx2 | hx2
      · -- far: `(1 + x)Ef ≤ e^{-P/50}`
        have hEf := hfar hx2
        have hx1 : 0 < 1 + x := by linarith
        have h3 : (1 + x) * (E * f) ≤ exp (-(P / 50)) := by
          rw [le_div_iff₀ hx1] at hEf; linarith
        have hexp : exp (-(P / 50)) * exp (P / 50) = 1 := by rw [← exp_add]; simp
        have h4 : a * P ^ 3 * exp (-(P / 50)) ≤ 1 / 10 ^ 9 := by
          rw [le_div_iff₀ (by norm_num)]
          calc a * P ^ 3 * exp (-(P / 50)) * 10 ^ 9 = (10 ^ 9 * a * P ^ 3) * exp (-(P / 50)) := by
                ring
            _ ≤ exp (P / 50) * exp (-(P / 50)) := mul_le_mul_of_nonneg_right hL (exp_pos _).le
            _ = 1 := by rw [mul_comm]; exact hexp
        calc 30600 * Ps * (1 + x) * (E * f) = 30600 * Ps * ((1 + x) * (E * f)) := by ring
          _ ≤ 30600 * (480 * a * P) * exp (-(P / 50)) := by
              apply mul_le_mul (mul_le_mul_of_nonneg_left hPs (by norm_num)) h3
                (by positivity) (by positivity)
          _ ≤ P ^ 2 := by
              have hP3 : 1 ≤ P ^ 3 := one_le_pow₀ hP
              have h5 : a * P * exp (-(P / 50)) ≤ a * P ^ 3 * exp (-(P / 50)) := by
                have : P ≤ P ^ 3 := by nlinarith
                have h6 : 0 ≤ a * exp (-(P / 50)) := by positivity
                nlinarith
              have hP2 : 1 ≤ P ^ 2 := one_le_pow₀ hP
              nlinarith
      · -- near: `(1 + x) ≤ 3` and `30600P_*√Ef ≤ 1/(3P³)`
        have hsP : √E ≤ P := by
          rw [show P = √(P ^ 2) from (Real.sqrt_sq hP0.le).symm]
          exact Real.sqrt_le_sqrt hEP
        have hEE : √E * √E = E := Real.mul_self_sqrt hE0.le
        have e : 30600 * Ps * (1 + x) * (E * f) = (30600 * Ps * √E * f) * √E * (1 + x) := by
          calc 30600 * Ps * (1 + x) * (E * f) = 30600 * Ps * (1 + x) * ((√E * √E) * f) := by
                rw [hEE]
            _ = (30600 * Ps * √E * f) * √E * (1 + x) := by ring
        rw [e]
        calc (30600 * Ps * √E * f) * √E * (1 + x) ≤ (1 / (3 * P ^ 3)) * P * 3 := by
              apply mul_le_mul (mul_le_mul hδ hsP hs (by positivity)) (by linarith)
                (by linarith) (by positivity)
          _ ≤ P ^ 2 := by
              rw [show 1 / (3 * P ^ 3) * P * 3 = 1 / P ^ 2 by field_simp]
              rw [div_le_iff₀ (by positivity)]
              have : 1 ≤ P ^ 2 := one_le_pow₀ hP
              nlinarith
    have hP2 : 0 ≤ P ^ 2 := sq_nonneg P
    have : 451 * P ^ 2 ≤ 3 * 10 ^ 12 * (a + 1) ^ 3 * P ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ hP2
      nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) ha1 3]
    linarith

/-! ### The regional bounds for the constructed family -/

/-- `E = e^w` of the constructed profile. -/
noncomputable def famEw (K K' : ℝ → ℝ → ℝ) (ν β x : ℝ) : ℝ :=
  exp (asmW K K' β ν (mZero K K' β ν) x)

/-- The reaction density `h[Y](x) = (Ė y_u + (Ef)˙ y_v)/√E` at one point. -/
noncomputable def hDens (K K' : ℝ → ℝ → ℝ) (ν β yu yv x : ℝ) : ℝ :=
  (famEw K K' ν β x * wDot K K' ν β x * yu + ν * rDot K K' ν β x * yv) / √(famEw K K' ν β x)

/-- Largeness conditions on `a` used by the regional bounds. -/
lemma hY_large (C P₀ : ℝ) :
    ∀ᶠ a : ℝ in atTop, 400 ≤ a ∧ 3 * 10 ^ 10 * (√C + 1) * (a + 1) ^ 2 ≤ exp (1 / 3 * a) ∧
      4 * 10 ^ 9 * (a + 1) ≤ exp (1 / 3 * a) ∧ C * (a + 1) ^ 6 ≤ exp (1 / 3 * a) ∧
      1000 * (a + 1) ^ 2 ≤ exp (1 / 3 * a) ∧ P₀ ≤ exp (1 / 3 * a) := by
  have h1 := eventually_poly_le_exp (3 * 10 ^ 10 * (√C + 1)) (1 / 3) 2 (by norm_num)
  have h2 := eventually_poly_le_exp (4 * 10 ^ 9) (1 / 3) 1 (by norm_num)
  have h3 := eventually_poly_le_exp C (1 / 3) 6 (by norm_num)
  have h4 := eventually_poly_le_exp 1000 (1 / 3) 2 (by norm_num)
  have h5 : ∀ᶠ a : ℝ in atTop, P₀ ≤ exp (1 / 3 * a) :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 1 / 3))).eventually_ge_atTop P₀
  filter_upwards [eventually_ge_atTop (400 : ℝ), h1, h2, h3, h4, h5] with a ha a1 a2 a3 a4 a5
  exact ⟨ha, a1, by simpa using a2, a3, a4, a5⟩

set_option maxHeartbeats 4000000 in
/-- **The regional bounds behind Lemma `uc8:hY` for the constructed family**: with `P` the
maximum scale, `x_c = x(-400 log P)`, `x_h = x(400 log P)`, the density `h[Y]` obeys the cold,
strip and hot bounds, the strip mass is polynomial, and `|Ė| + |(Ef)˙| ≤ 3·10¹²(a + 1)³P²`. -/
theorem hY_regions_family (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∃ P : ℝ,
      400 ≤ famA K K' ν β ∧ exp (famA K K' ν β / 3) ≤ P ∧ P ≤ exp (famA K K' ν β) ∧
      0 < stripX P (-(400 * log P)) ∧ stripX P (-(400 * log P)) ≤ stripX P (400 * log P) ∧
      stripX P (400 * log P) - stripX P (-(400 * log P)) ≤ 800 * famA K K' ν β / P ∧
      (∀ x, 0 ≤ x → 0 < famEw K K' ν β x ∧ famEw K K' ν β x ≤ P ^ 2) ∧
      (∀ x, 0 ≤ x → x ≤ stripX P (-(400 * log P)) → ∀ yu yv : ℝ,
        |hDens K K' ν β yu yv x| ≤ 1 / (3 * P ^ 3) * (|yu| + |yv|)) ∧
      (∀ x, stripX P (-(400 * log P)) ≤ x → x ≤ stripX P (400 * log P) → ∀ yu yv : ℝ,
        |hDens K K' ν β yu yv x| ≤
          3 * 10 ^ 9 * (famA K K' ν β + 1) ^ 2 * √(famEw K K' ν β x) * |yu| +
          3 * 10 ^ 12 * (famA K K' ν β + 1) ^ 3 * √(famEw K K' ν β x) * |yv|) ∧
      (∀ x, stripX P (400 * log P) ≤ x → ∀ yu yv : ℝ,
        |hDens K K' ν β yu yv x| ≤
          3 * 10 ^ 9 * (famA K K' ν β + 1) ^ 2 * √(famEw K K' ν β x) * |yu| +
          1 / (3 * P ^ 3) * (1 + x) * |yv|) ∧
      (∀ x ∈ Icc (stripX P (-(400 * log P))) (stripX P (400 * log P)),
        gw (famA K K' ν β) x * famEw K K' ν β x ≤ 200 * famA K K' ν β ^ 2 * P) ∧
      (∀ x, 0 ≤ x → |famEw K K' ν β x * wDot K K' ν β x| + |ν * rDot K K' ν β x| ≤
        3 * 10 ^ 12 * (famA K K' ν β + 1) ^ 3 * P ^ 2) := by
  obtain ⟨C, hC, β₂, hH⟩ := profile_hyp_H hF (M := 400) (by norm_num)
  obtain ⟨β₃, h6⟩ := profile_H6_dot hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  obtain ⟨β₄, hsharp⟩ := fixedCut_sharp hF
  obtain ⟨P₀, hP₀⟩ := Filter.eventually_atTop.1
    (eventually_poly_le_exp (10 ^ 9) (1 / 50) 4 (by norm_num))
  obtain ⟨a₀, ha₀⟩ := Filter.eventually_atTop.1 (hY_large C (max P₀ 1))
  refine ⟨max (max (max β₂ β₃) (max βZ βA)) (max β₄ (exp a₀)), fun β hβ ν hν => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβ2, hβ3⟩, hβZ, hβA⟩, hβ4, hβe⟩ := hβ
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν hν
  have F := hA β hβA ν hν _ hy hy0
  obtain ⟨ξm, hξm, hmax, ⟨hP1, hP2, -, -, hm1, hm2, -⟩, hH2, ⟨-, hH3ii, hH3iii, hH3iv⟩, hH4⟩ :=
    hH β hβ2 ν hν _ hy hy0
  obtain ⟨-, -, -, -, -, -, -, hlog, -⟩ := hsharp β hβ4 ν hν
  have hν0 : 0 < ν := by linarith [hν.1]
  have hν1 : ν ≤ 1 := hν.2
  -- the scale `a`
  have hfamA : famA K K' ν β = (mZero K K' β ν).2.2.2.1 := rfl
  rw [hfamA]
  set a := (mZero K K' β ν).2.2.2.1 with hadef
  have hβ0 : 0 < β := lt_of_lt_of_le (exp_pos _) hβe
  have ha₀a : a₀ ≤ a := by
    have : a₀ ≤ log β := by rw [Real.le_log_iff_exp_le hβ0]; exact hβe
    linarith
  obtain ⟨ha400, hL1, hL2, hL3, hL4, hL5⟩ := ha₀ a ha₀a
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 ≤ a := by linarith
  -- the scale `P` and its facts
  have hE_max : ∀ x, 0 ≤ x → exp (asmW K K' β ν (mZero K K' β ν) x) ≤
      ν * asmP K K' β ν (mZero K K' β ν) ξm ^ 2 / 2 := by
    intro x hx
    have hsq : asmP K K' β ν (mZero K K' β ν) ξm ^ 2 =
        2 * exp (asmW K K' β ν (mZero K K' β ν) ξm) / ν := by
      unfold asmP; rw [Real.sq_sqrt (by positivity)]
    rw [hsq]
    have e : ν * (2 * exp (asmW K K' β ν (mZero K K' β ν) ξm) / ν) / 2 =
        exp (asmW K K' β ν (mZero K K' β ν) ξm) := by field_simp
    rw [e]
    exact exp_le_exp.mpr (hmax x hx)
  set P := asmP K K' β ν (mZero K K' β ν) ξm with hPdef
  have hP3 : exp (a / 3) ≤ P := hP1
  have hPea : P ≤ exp a := hP2
  have hexp13 : exp (1 / 3 * a) = exp (a / 3) := by ring_nf
  rw [hexp13] at hL1 hL2 hL3 hL4 hL5
  have hP1' : 1 ≤ P := le_trans (one_le_exp (by positivity)) hP3
  have hP0 : 0 < P := by linarith
  have hlogP : log P ≤ a := by
    calc log P ≤ log (exp a) := Real.log_le_log hP0 hPea
      _ = a := Real.log_exp a
  have hlogP0 : a / 3 ≤ log P := by rw [Real.le_log_iff_exp_le hP0]; exact hP3
  have hPs := Pstar_le_mul ha1 hm1
  have hPs0 : 0 ≤ Pstar a := (Pstar_pos (by linarith)).le
  have hc0 := innerC0_bounds
  -- the largeness conditions in the form used below
  have hA1 : 3 * 10 ^ 10 * a ^ 2 * (√C + 1) ≤ P ^ 194 := by
    have h1 : a ^ 2 ≤ (a + 1) ^ 2 := by nlinarith
    have h2 : P ≤ P ^ 194 := le_self_pow₀ hP1' (by norm_num)
    have h3 : 3 * 10 ^ 10 * a ^ 2 * (√C + 1) ≤ 3 * 10 ^ 10 * (√C + 1) * (a + 1) ^ 2 := by
      have := Real.sqrt_nonneg C
      nlinarith
    linarith
  have hA2 : 4 * 10 ^ 9 * a ≤ P ^ 3 := by
    have h2 : P ≤ P ^ 3 := le_self_pow₀ hP1' (by norm_num)
    linarith
  have hA3 : C * a ^ 6 ≤ P := by
    have h1 : a ^ 6 ≤ (a + 1) ^ 6 := pow_le_pow_left₀ ha0 (by linarith) 6
    have := mul_le_mul_of_nonneg_left h1 hC.le
    linarith
  have hA4 : 1000 * (a + 1) ^ 2 ≤ P := le_trans hL4 hP3
  have hA5 : 10 ^ 9 * a * P ^ 3 ≤ exp (P / 50) := by
    have hPP0 : P₀ ≤ P := le_trans (le_max_left _ _) (le_trans hL5 hP3)
    have h1 := hP₀ P hPP0
    have h2 : a ≤ P := by nlinarith
    have h3 : 10 ^ 9 * a * P ^ 3 ≤ 10 ^ 9 * (P + 1) ^ 4 := by
      have : a * P ^ 3 ≤ (P + 1) ^ 4 := by
        have h4 : a * P ^ 3 ≤ P * P ^ 3 := mul_le_mul_of_nonneg_right h2 (by positivity)
        have h5 : P * P ^ 3 ≤ (P + 1) ^ 4 := by
          have : P ^ 4 ≤ (P + 1) ^ 4 := pow_le_pow_left₀ hP0.le (by linarith) 4
          nlinarith
        linarith
      linarith
    have e : exp (1 / 50 * P) = exp (P / 50) := by ring_nf
    linarith
  -- the cuts
  have hlogP1 : 1 ≤ log P := by linarith
  have hcut : 400 * log P + 2 ≤ P / 2 := by nlinarith
  have hxc0 : 0 < stripX P (-(400 * log P)) := by
    unfold stripX
    rw [show (-(400 * log P) - innerC0) / P = -((400 * log P + innerC0) / P) by ring]
    have : (400 * log P + innerC0) / P < 1 := by
      rw [div_lt_one hP0]; linarith [hc0.2]
    linarith
  have hxch : stripX P (-(400 * log P)) ≤ stripX P (400 * log P) := by
    unfold stripX
    have : (-(400 * log P) - innerC0) / P ≤ (400 * log P - innerC0) / P :=
      div_le_div_of_nonneg_right (by linarith) hP0.le
    linarith
  have hlen : stripX P (400 * log P) - stripX P (-(400 * log P)) ≤ 800 * a / P := by
    unfold stripX
    have e : 1 + (400 * log P - innerC0) / P - (1 + (-(400 * log P) - innerC0) / P) =
        800 * log P / P := by field_simp; ring
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) hP0.le
  have hxc1 : stripX P (-(400 * log P)) ≤ 1 := by
    unfold stripX
    have : (-(400 * log P) - innerC0) / P ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [hc0.1]) hP0.le
    linarith
  have hxh1 : 1 ≤ stripX P (400 * log P) := by
    unfold stripX
    have : 0 ≤ (400 * log P - innerC0) / P := div_nonneg (by linarith [hc0.2]) hP0.le
    linarith
  -- `E` facts
  have hEfacts : ∀ x, 0 ≤ x → 0 < famEw K K' ν β x ∧ famEw K K' ν β x ≤ P ^ 2 / 2 := by
    intro x hx
    refine ⟨exp_pos _, ?_⟩
    have := hE_max x hx
    have hP2' : ν * P ^ 2 / 2 ≤ P ^ 2 / 2 := by
      have : 0 ≤ P ^ 2 := sq_nonneg P
      nlinarith
    exact le_trans this hP2'
  -- the strip coordinates
  have hstrip_eta : ∀ x, stripX P (-(400 * log P)) ≤ x → x ≤ stripX P (400 * log P) →
      |innerC0 + P * (x - 1)| ≤ 400 * log P ∧ 1 + (innerC0 + P * (x - 1) - innerC0) / P = x := by
    intro x hx1 hx2
    unfold stripX at hx1 hx2
    have h1 : -(400 * log P) - innerC0 ≤ P * (x - 1) := by
      have := (div_le_iff₀' hP0).mp (by linarith : (-(400 * log P) - innerC0) / P ≤ x - 1)
      linarith
    have h2 : P * (x - 1) ≤ 400 * log P - innerC0 := by
      have := (le_div_iff₀' hP0).mp (by linarith : x - 1 ≤ (400 * log P - innerC0) / P)
      linarith
    refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
    field_simp
    ring
  have hEP : ∀ x, 0 ≤ x → famEw K K' ν β x ≤ P ^ 2 := fun x hx =>
    le_trans (hEfacts x hx).2 (by nlinarith [sq_nonneg P])
  have habsc0 : |innerC0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hc0.1], by linarith [hc0.2]⟩
  -- the cold region
  have hcoldR : ∀ x, 0 ≤ x → x ≤ stripX P (-(400 * log P)) →
      (∀ yu yv : ℝ, |hDens K K' ν β yu yv x| ≤ 1 / (3 * P ^ 3) * (|yu| + |yv|)) ∧
      |famEw K K' ν β x * wDot K K' ν β x| + |ν * rDot K K' ν β x| ≤ P ^ 2 := by
    intro x hx hxc
    have hx1 : x ≤ 1 := le_trans hxc hxc1
    obtain ⟨-, -, -, -, hcold⟩ := h6 β hβ3 ν hν x hx
    obtain ⟨c1, c2⟩ := hcold hx1
    have hE4 := hH4 x ⟨hx, hxc⟩
    have e400 : exp (-(400 * log P)) = 1 / P ^ 400 := by
      have h := exp_neg_nat_mul_log hP0 400
      simpa using h
    rw [e400] at hE4
    exact hY_cold_region ha1 hP1' hPs0 hPs hC.le hA1 (exp_pos _) hE4 c1 c2
  -- the strip
  have hstripR : ∀ x, stripX P (-(400 * log P)) ≤ x → x ≤ stripX P (400 * log P) →
      (∀ yu yv : ℝ, |hDens K K' ν β yu yv x| ≤
        3 * 10 ^ 9 * (a + 1) ^ 2 * √(famEw K K' ν β x) * |yu| +
        3 * 10 ^ 12 * (a + 1) ^ 3 * √(famEw K K' ν β x) * |yv|) ∧
      |famEw K K' ν β x * wDot K K' ν β x| + |ν * rDot K K' ν β x| ≤
        3 * 10 ^ 12 * (a + 1) ^ 3 * P ^ 2 := by
    intro x hx1 hx2
    have hx0 : 0 ≤ x := le_trans hxc0.le hx1
    obtain ⟨hη, hxη⟩ := hstrip_eta x hx1 hx2
    obtain ⟨-, -, hstripH6, -, -⟩ := h6 β hβ3 ν hν x hx0
    have hY := hstripH6 |innerC0 + Pstar a * (x - 1)| le_rfl
    have hYb : 1 + |innerC0 + Pstar a * (x - 1)| ≤ 192600 * (a + 1) ^ 2 := by
      have hxm1 : |x - 1| ≤ (400 * log P + 5 / 4) / P := by
        have e : x - 1 = (innerC0 + P * (x - 1) - innerC0) / P := by field_simp; ring
        rw [e, abs_div, abs_of_pos hP0]
        apply div_le_div_of_nonneg_right _ hP0.le
        calc |innerC0 + P * (x - 1) - innerC0| ≤ |innerC0 + P * (x - 1)| + |innerC0| :=
              abs_sub _ _
          _ ≤ 400 * log P + 5 / 4 := by linarith
      have h1 : Pstar a * |x - 1| ≤ 480 * a * (400 * log P + 5 / 4) := by
        calc Pstar a * |x - 1| ≤ (480 * a * P) * ((400 * log P + 5 / 4) / P) :=
              mul_le_mul hPs hxm1 (abs_nonneg _) (by positivity)
          _ = 480 * a * (400 * log P + 5 / 4) := by field_simp
      have h2 : |innerC0 + Pstar a * (x - 1)| ≤ 5 / 4 + Pstar a * |x - 1| := by
        calc |innerC0 + Pstar a * (x - 1)| ≤ |innerC0| + |Pstar a * (x - 1)| := abs_add_le _ _
          _ ≤ 5 / 4 + Pstar a * |x - 1| := by
              rw [abs_mul, abs_of_nonneg hPs0]; linarith
      have h3 : 480 * a * (400 * log P + 5 / 4) ≤ 480 * a * (400 * a + 5 / 4) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith
    have hfb : asmF K K' β ν (mZero K K' β ν) x ≤ 800 * (a + 1) := by
      have h2 := hH2 _ hη
      have hmomF : momF K K' β ν (mZero K K' β ν) P (innerC0 + P * (x - 1)) =
          asmF K K' β ν (mZero K K' β ν) x := by
        unfold momF; rw [hxη]
      rw [hmomF] at h2
      have h3 : |asmF K K' β ν (mZero K K' β ν) x - innerTheta (innerC0 + P * (x - 1))| ≤
          C * a ^ 6 / P * (1 + |innerC0 + P * (x - 1)|) :=
        le_trans (le_add_of_nonneg_left (abs_nonneg _)) h2
      have h4 := innerTheta_le_one_add_abs (innerC0 + P * (x - 1))
      have h5 : C * a ^ 6 / P ≤ 1 := by rw [div_le_one hP0]; exact hA3
      have h6' : C * a ^ 6 / P * (1 + |innerC0 + P * (x - 1)|) ≤
          1 + |innerC0 + P * (x - 1)| := by
        have : 0 ≤ 1 + |innerC0 + P * (x - 1)| := by positivity
        nlinarith
      have h7 := le_abs_self (asmF K K' β ν (mZero K K' β ν) x - innerTheta (innerC0 + P * (x - 1)))
      linarith
    have hf0 := F.fpos x hx0
    exact hY_strip_region ha0 (exp_pos _) (hEP x hx0) hf0 hν0 (abs_nonneg _) hYb hfb hY
  -- the hot region
  have hhotR : ∀ x, stripX P (400 * log P) ≤ x →
      (∀ yu yv : ℝ, |hDens K K' ν β yu yv x| ≤
        3 * 10 ^ 9 * (a + 1) ^ 2 * √(famEw K K' ν β x) * |yu| +
        1 / (3 * P ^ 3) * (1 + x) * |yv|) ∧
      |famEw K K' ν β x * wDot K K' ν β x| + |ν * rDot K K' ν β x| ≤
        3 * 10 ^ 12 * (a + 1) ^ 3 * P ^ 2 := by
    intro x hx
    have hx1 : 1 ≤ x := le_trans hxh1 hx
    have hx0 : 0 ≤ x := by linarith
    obtain ⟨-, -, -, hhot, -⟩ := h6 β hβ3 ν hν x hx0
    obtain ⟨k1, k2⟩ := hhot hx1
    have hf0 := F.fpos x hx0
    have hE0 := exp_pos (asmW K K' β ν (mZero K K' β ν) x)
    have hδ : 30600 * Pstar a * √(exp (asmW K K' β ν (mZero K K' β ν) x)) *
        asmF K K' β ν (mZero K K' β ν) x ≤ 1 / (3 * P ^ 3) := by
      rcases le_or_gt x 2 with hx2 | hx2
      · have hPx : 400 * log P - innerC0 ≤ P * (x - 1) := by
          unfold stripX at hx
          have := (div_le_iff₀' hP0).mp (by linarith : (400 * log P - innerC0) / P ≤ x - 1)
          linarith
        have hη20 : 20 ≤ innerC0 + P * (x - 1) := by linarith
        have hfx := hH3iii x hη20 hx2
        have hexp : exp (-((innerC0 + P * (x - 1) - 20) / 50)) ≤ 3 / P ^ 8 := by
          have h1 : exp (-((innerC0 + P * (x - 1) - 20) / 50)) ≤
              exp (-((400 * log P - 20) / 50)) := exp_le_exp.mpr (by linarith)
          have h2 : exp (-((400 * log P - 20) / 50)) = exp (2 / 5) * (1 / P ^ 8) := by
            have e1 : -((400 * log P - 20) / 50) = 2 / 5 + -(((8 : ℕ) : ℝ) * log P) := by
              push_cast; ring
            rw [e1, exp_add, exp_neg_nat_mul_log hP0 8]
          have h3 : exp (2 / 5) ≤ 3 := by
            have := Real.exp_one_lt_d9
            have h4 : exp (2 / 5) ≤ exp 1 := exp_le_exp.mpr (by norm_num)
            linarith
          rw [h2] at h1
          calc exp (-((innerC0 + P * (x - 1) - 20) / 50)) ≤ exp (2 / 5) * (1 / P ^ 8) := h1
            _ ≤ 3 * (1 / P ^ 8) := mul_le_mul_of_nonneg_right h3 (by positivity)
            _ = 3 / P ^ 8 := by ring
        have hf70 : asmF K K' β ν (mZero K K' β ν) x ≤ 70 / P ^ 8 := by
          have : 23 * exp (-((innerC0 + P * (x - 1) - 20) / 50)) ≤ 23 * (3 / P ^ 8) :=
            mul_le_mul_of_nonneg_left hexp (by norm_num)
          have h70 : 23 * (3 / P ^ 8) ≤ 70 / P ^ 8 := by
            rw [show 23 * (3 / P ^ 8) = 69 / P ^ 8 by ring]
            exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
          linarith
        have hsE : √(exp (asmW K K' β ν (mZero K K' β ν) x)) ≤ P := by
          rw [show P = √(P ^ 2) from (Real.sqrt_sq hP0.le).symm]
          exact Real.sqrt_le_sqrt (hEP x hx0)
        exact hot_near_small ha1 hP1' hPs0 hPs (Real.sqrt_nonneg _) hsE hf0.le hf70 hA2
      · exact hot_far_small ha1 hP1' hPs0 hPs hx0 hE0 hf0.le (hH3ii x hx2.le).1
          (hH3iv x hx2.le) hA5
    exact hY_hot_region ha1 hP1' hPs0 hPs hx0 hE0 (hEP x hx0) hf0 hν0 k1 k2 hδ
      (fun hx2 => hH3iv x hx2) hA5
  have hP2pos : 0 ≤ P ^ 2 := sq_nonneg P
  have hbig : P ^ 2 ≤ 3 * 10 ^ 12 * (a + 1) ^ 3 * P ^ 2 := by
    have : (1 : ℝ) ≤ 3 * 10 ^ 12 * (a + 1) ^ 3 := by
      have : 1 ≤ (a + 1) ^ 3 := one_le_pow₀ (by linarith)
      nlinarith
    nlinarith
  refine ⟨P, ha400, hP3, hPea, hxc0, hxch, hlen,
    fun x hx => ⟨(hEfacts x hx).1, hEP x hx⟩,
    fun x hx hxc => (hcoldR x hx hxc).1, fun x hx1 hx2 => (hstripR x hx1 hx2).1,
    fun x hx => (hhotR x hx).1, ?_, ?_⟩
  · -- the strip mass
    intro x hx
    have hx0 : 0 ≤ x := le_trans hxc0.le hx.1
    have hg : gw a x ≤ gw a (stripX P (-(400 * log P))) := gw_anti_x ha0 hxc0.le hx.1
    have hgc : gw a (stripX P (-(400 * log P))) ≤ exp 1 * (120 * a ^ 2 / P) := by
      unfold gw
      have hxcd : stripX P (-(400 * log P)) = 1 - (400 * log P + innerC0) / P := by
        unfold stripX; ring
      have hδ0 : a * ((400 * log P + innerC0) / P) ≤ 1 := by
        rw [← mul_div_assoc, div_le_one hP0]
        have : a * (400 * log P + innerC0) ≤ a * (400 * a + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [hc0.2]) ha0
        nlinarith
      have hδpos : 0 ≤ (400 * log P + innerC0) / P := div_nonneg (by linarith [hc0.1]) hP0.le
      have h1 : -(a * stripX P (-(400 * log P)) ^ 2) / 2 ≤ 1 + -(a / 2) := by
        rw [hxcd]
        nlinarith [sq_nonneg ((400 * log P + innerC0) / P)]
      have h2 : exp (-(a / 2)) ≤ 120 * a ^ 2 / P := by
        rw [le_div_iff₀ hP0]; linarith
      calc exp (-(a * stripX P (-(400 * log P)) ^ 2) / 2) ≤ exp (1 + -(a / 2)) :=
            exp_le_exp.mpr h1
        _ = exp 1 * exp (-(a / 2)) := exp_add _ _
        _ ≤ exp 1 * (120 * a ^ 2 / P) := mul_le_mul_of_nonneg_left h2 (exp_pos _).le
    have hE2 := (hEfacts x hx0).2
    have he3 : exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    calc gw a x * famEw K K' ν β x ≤ (exp 1 * (120 * a ^ 2 / P)) * (P ^ 2 / 2) :=
          mul_le_mul (hg.trans hgc) hE2 (hEfacts x hx0).1.le (by positivity)
      _ ≤ (3 * (120 * a ^ 2 / P)) * (P ^ 2 / 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right he3 (by positivity)
      _ = 180 * a ^ 2 * P := by field_simp; ring
      _ ≤ 200 * a ^ 2 * P := by nlinarith [sq_nonneg a]
  · -- the `L^∞` bound
    intro x hx
    rcases le_or_gt x (stripX P (-(400 * log P))) with hxc | hxc
    · exact le_trans (hcoldR x hx hxc).2 hbig
    · rcases le_or_gt x (stripX P (400 * log P)) with hxh | hxh
      · exact (hstripR x hxc.le hxh).2
      · exact (hhotR x hxh.le).2

/-- `∫_{[x_c, x_h]} f ≤ C(x_h − x_c)` for `0 ≤ f ≤ C` continuous on the interval. -/
lemma setIntegral_Icc_le_const {f : ℝ → ℝ} {xc xh C : ℝ} (hxch : xc ≤ xh)
    (hfc : ContinuousOn f (Icc xc xh)) (hf : ∀ x ∈ Icc xc xh, f x ≤ C) :
    ∫ x in Icc xc xh, f x ≤ C * (xh - xc) := by
  have hi : IntegrableOn f (Icc xc xh) := hfc.integrableOn_compact isCompact_Icc
  have hc : IntegrableOn (fun _ => C) (Icc xc xh) := integrableOn_const (by simp)
  calc ∫ x in Icc xc xh, f x ≤ ∫ _ in Icc xc xh, C :=
        setIntegral_mono_on hi hc measurableSet_Icc hf
    _ = C * (xh - xc) := by
        rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith),
          smul_eq_mul, mul_comm]

set_option maxHeartbeats 4000000 in
/-- **Lemma `uc8:hY` for the constructed family.** With `E = e^w`, `ẇ = β∂_βw`, `ṙ = β∂_βr` at
fixed physical `x`, `h[Y] = (Ėy_u + (Ef)˙y_v)/√E` (`Ė = Eẇ`, `(Ef)˙ = νṙ`), `P` the maximum
scale and the observation strip `I = [x(-400 log P), x(400 log P)]`: for all large `β`, uniformly
in `ν ∈ [1/2, 1]`,
`‖h[Y]‖_X ≤ 10¹⁷(a + 1)⁵(sup_I|Y| + a^{-1/4}‖√Ey_u‖_X) + P⁻³‖(1 + x)Y‖_{X²}`
for every measurable `Y` with `(1 + x)Y ∈ X²`, and `|Ė| + |(Ef)˙| ≤ 3·10¹²(a + 1)³P²`. -/
theorem hY_family (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∃ P : ℝ,
      exp (famA K K' ν β / 3) ≤ P ∧ P ≤ exp (famA K K' ν β) ∧
      (∀ x, 0 ≤ x → |famEw K K' ν β x * wDot K K' ν β x| + |ν * rDot K K' ν β x| ≤
        3 * 10 ^ 12 * (famA K K' ν β + 1) ^ 3 * P ^ 2) ∧
      ∀ (yu yv : ℝ → ℝ) (S : ℝ), 0 ≤ S →
        AEStronglyMeasurable yu (volume.restrict (Ioi 0)) →
        AEStronglyMeasurable yv (volume.restrict (Ioi 0)) →
        IntegrableOn (fun x => gw (famA K K' ν β) x * (1 + x) ^ 2 * (yu x ^ 2 + yv x ^ 2))
          (Ioi 0) →
        (∀ x ∈ Icc (stripX P (-(400 * log P))) (stripX P (400 * log P)),
          |yu x| ≤ S ∧ |yv x| ≤ S) →
        IntegrableOn (fun x => gw (famA K K' ν β) x * hDens K K' ν β (yu x) (yv x) x ^ 2)
          (Ioi 0) ∧
        √(∫ x in Ioi 0, gw (famA K K' ν β) x * hDens K K' ν β (yu x) (yv x) x ^ 2) ≤
          10 ^ 17 * (famA K K' ν β + 1) ^ 5 *
            (S + √(∫ x in Ioi 0, gw (famA K K' ν β) x * famEw K K' ν β x * yu x ^ 2) /
              √(√(famA K K' ν β))) +
          1 / P ^ 3 * √(∫ x in Ioi 0, gw (famA K K' ν β) x * (1 + x) ^ 2 *
            (yu x ^ 2 + yv x ^ 2)) := by
  obtain ⟨βR, hR⟩ := hY_regions_family hF
  obtain ⟨βM, hM⟩ := dot_aestronglyMeasurable hF
  obtain ⟨βC, hCo⟩ := profile_continuousOn hF
  refine ⟨max βR (max βM βC), fun β hβ ν hν => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨hβR, hβM, hβC⟩ := hβ
  obtain ⟨P, ha400, hP3, hPea, hxc0, hxch, hlen, hE, hcold, hstrip, hhot, hmass, hLinf⟩ :=
    hR β hβR ν hν
  obtain ⟨hwm, hrm⟩ := hM β hβM ν hν
  obtain ⟨hwc, -⟩ := hCo β hβC ν hν
  refine ⟨P, hP3, hPea, hLinf, ?_⟩
  intro yu yv S hS hyum hyvm hint hY
  set a := famA K K' ν β with hadef
  have ha1 : 1 ≤ a := by linarith
  have hP1 : 1 ≤ P := le_trans (one_le_exp (by positivity)) hP3
  have hP0 : 0 < P := by linarith
  set xc := stripX P (-(400 * log P)) with hxcdef
  set xh := stripX P (400 * log P) with hxhdef
  -- measurability
  have hEc : ContinuousOn (famEw K K' ν β) (Ici 0) := hwc.rexp
  have hEm : AEStronglyMeasurable (famEw K K' ν β) (volume.restrict (Ioi 0)) :=
    (hEc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hEc' : ContinuousOn (famEw K K' ν β) (Icc xc xh) :=
    hEc.mono fun x hx => le_trans hxc0.le hx.1
  have hhm : AEStronglyMeasurable (fun x => hDens K K' ν β (yu x) (yv x) x)
      (volume.restrict (Ioi 0)) := by
    have h1 : AEMeasurable (fun x => famEw K K' ν β x * wDot K K' ν β x * yu x +
        ν * rDot K K' ν β x * yv x) (volume.restrict (Ioi 0)) :=
      ((hEm.aemeasurable.mul hwm.aemeasurable).mul hyum.aemeasurable).add
        ((aemeasurable_const.mul hrm.aemeasurable).mul hyvm.aemeasurable)
    have h2 : AEMeasurable (fun x => √(famEw K K' ν β x)) (volume.restrict (Ioi 0)) :=
      Real.continuous_sqrt.measurable.comp_aemeasurable hEm.aemeasurable
    exact (h1.div h2).aestronglyMeasurable
  -- the pointwise majorant
  have hpt : ∀ x, 0 < x → |hDens K K' ν β (yu x) (yv x) x| ≤
      3 * 10 ^ 9 * (a + 1) ^ 2 * √(famEw K K' ν β x) * |yu x| +
      (Icc xc xh).indicator (fun x => 3 * 10 ^ 12 * (a + 1) ^ 3 * √(famEw K K' ν β x) * S) x +
      1 / (3 * P ^ 3) * (1 + x) * (|yu x| + |yv x|) := by
    intro x hx
    have hs := Real.sqrt_nonneg (famEw K K' ν β x)
    have hind0 : 0 ≤ (Icc xc xh).indicator
        (fun x => 3 * 10 ^ 12 * (a + 1) ^ 3 * √(famEw K K' ν β x) * S) x :=
      Set.indicator_nonneg (fun y _ => by positivity) x
    have hx1 : 0 < 1 + x := by linarith
    have hc0 : 0 ≤ 1 / (3 * P ^ 3) * (1 + x) := by positivity
    rcases le_or_gt x xc with hxc | hxc
    · have h := hcold x hx.le hxc (yu x) (yv x)
      have h2 : 1 / (3 * P ^ 3) * (|yu x| + |yv x|) ≤
          1 / (3 * P ^ 3) * (1 + x) * (|yu x| + |yv x|) := by
        have : 0 ≤ |yu x| + |yv x| := by positivity
        have h3 : 1 / (3 * P ^ 3) ≤ 1 / (3 * P ^ 3) * (1 + x) :=
          le_mul_of_one_le_right (by positivity) (by linarith)
        exact mul_le_mul_of_nonneg_right h3 this
      have h0 : 0 ≤ 3 * 10 ^ 9 * (a + 1) ^ 2 * √(famEw K K' ν β x) * |yu x| := by positivity
      exact le_trans h (le_trans h2 (le_add_of_nonneg_left (add_nonneg h0 hind0)))
    · rcases le_or_gt x xh with hxh | hxh
      · have h := hstrip x hxc.le hxh (yu x) (yv x)
        have hmem : x ∈ Icc xc xh := ⟨hxc.le, hxh⟩
        rw [Set.indicator_of_mem hmem]
        have hyv := (hY x hmem).2
        have h2 : 3 * 10 ^ 12 * (a + 1) ^ 3 * √(famEw K K' ν β x) * |yv x| ≤
            3 * 10 ^ 12 * (a + 1) ^ 3 * √(famEw K K' ν β x) * S :=
          mul_le_mul_of_nonneg_left hyv (by positivity)
        have h0 : 0 ≤ 1 / (3 * P ^ 3) * (1 + x) * (|yu x| + |yv x|) := by positivity
        exact le_trans h (le_trans (add_le_add le_rfl h2) (le_add_of_nonneg_right h0))
      · have h := hhot x hxh.le (yu x) (yv x)
        have h2 : 1 / (3 * P ^ 3) * (1 + x) * |yv x| ≤
            1 / (3 * P ^ 3) * (1 + x) * (|yu x| + |yv x|) :=
          mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (yu x)]) hc0
        exact le_trans h (add_le_add (le_add_of_nonneg_right hind0) h2)
  have hL2 := hY_L2 (a := a) (Pm := P ^ 2) (A := 3 * 10 ^ 9 * (a + 1) ^ 2)
    (B := 3 * 10 ^ 12 * (a + 1) ^ 3) (c := 1 / (3 * P ^ 3)) (S := S) (E := famEw K K' ν β)
    (h := fun x => hDens K K' ν β (yu x) (yv x) x) (yu := yu) (yv := yv)
    (by linarith) hxc0 (by positivity) (by positivity) (by positivity) hS
    (fun x hx => (hE x hx.le).1) (fun x hx => (hE x hx.le).2) hEm hEc' hhm hyum hyvm hint hpt
  refine ⟨hL2.1, le_trans hL2.2 ?_⟩
  -- the arithmetic
  set X := √(∫ x in Ioi 0, gw a x * famEw K K' ν β x * yu x ^ 2) with hXdef
  set Z := √(∫ x in Ioi 0, gw a x * (1 + x) ^ 2 * (yu x ^ 2 + yv x ^ 2)) with hZdef
  have hX0 : 0 ≤ X := Real.sqrt_nonneg _
  have hZ0 : 0 ≤ Z := Real.sqrt_nonneg _
  have hI : ∫ x in Icc xc xh, gw a x * famEw K K' ν β x ≤ 160000 * a ^ 3 := by
    have h1 := setIntegral_Icc_le_const (f := fun x => gw a x * famEw K K' ν β x) hxch
      ((continuous_gw a).continuousOn.mul hEc') hmass
    have h2 : 200 * a ^ 2 * P * (xh - xc) ≤ 200 * a ^ 2 * P * (800 * a / P) :=
      mul_le_mul_of_nonneg_left hlen (by positivity)
    have h3 : 200 * a ^ 2 * P * (800 * a / P) = 160000 * a ^ 3 := by field_simp; ring
    linarith
  have hsI : √(∫ x in Icc xc xh, gw a x * famEw K K' ν β x) ≤ 400 * (a + 1) ^ 2 := by
    rw [show 400 * (a + 1) ^ 2 = √((400 * (a + 1) ^ 2) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    have : a ^ 3 ≤ (a + 1) ^ 4 := by
      have h4 : a ^ 3 ≤ (a + 1) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
      have h5 : (a + 1) ^ 3 ≤ (a + 1) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    nlinarith
  have hs3 : √3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs6 : √6 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hq0 : 0 < √(√a) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hq : √(√a) ≤ a + 1 := by
    have h1 : √a ≤ a := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have h2 : √(√a) ≤ √a := by
      rw [Real.sqrt_le_left (Real.sqrt_nonneg _)]
      have : 1 ≤ √a := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
      nlinarith
    linarith
  have ha5 : (a + 1) ^ 3 ≤ (a + 1) ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have ha5' : (a + 1) ^ 4 ≤ (a + 1) ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  -- the three terms
  have t1 : √3 * (3 * 10 ^ 9 * (a + 1) ^ 2) * X ≤ 10 ^ 17 * (a + 1) ^ 5 * (X / √(√a)) := by
    have e : √3 * (3 * 10 ^ 9 * (a + 1) ^ 2) * X =
        (√3 * (3 * 10 ^ 9 * (a + 1) ^ 2) * √(√a)) * (X / √(√a)) := by
      field_simp
    rw [e]
    apply mul_le_mul_of_nonneg_right _ (div_nonneg hX0 hq0.le)
    have h1 : √3 * (3 * 10 ^ 9 * (a + 1) ^ 2) * √(√a) ≤ 2 * (3 * 10 ^ 9 * (a + 1) ^ 2) * (a + 1) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hs3 (by positivity)) hq hq0.le (by positivity)
    have h2 : 2 * (3 * 10 ^ 9 * (a + 1) ^ 2) * (a + 1) = 6 * 10 ^ 9 * (a + 1) ^ 3 := by ring
    calc √3 * (3 * 10 ^ 9 * (a + 1) ^ 2) * √(√a) ≤ 2 * (3 * 10 ^ 9 * (a + 1) ^ 2) * (a + 1) := h1
      _ = 6 * 10 ^ 9 * (a + 1) ^ 3 := h2
      _ ≤ 6 * 10 ^ 9 * (a + 1) ^ 5 := mul_le_mul_of_nonneg_left ha5 (by norm_num)
      _ ≤ 10 ^ 17 * (a + 1) ^ 5 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have t2 : √3 * (3 * 10 ^ 12 * (a + 1) ^ 3) * S *
      √(∫ x in Icc xc xh, gw a x * famEw K K' ν β x) ≤ 10 ^ 17 * (a + 1) ^ 5 * S := by
    have h1 : √3 * (3 * 10 ^ 12 * (a + 1) ^ 3) * S *
        √(∫ x in Icc xc xh, gw a x * famEw K K' ν β x) ≤
        2 * (3 * 10 ^ 12 * (a + 1) ^ 3) * S * (400 * (a + 1) ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs3 (by positivity)) hS)
        hsI (Real.sqrt_nonneg _) (by positivity)
    have h2 : 2 * (3 * 10 ^ 12 * (a + 1) ^ 3) * S * (400 * (a + 1) ^ 2) =
        2.4 * 10 ^ 15 * (a + 1) ^ 5 * S := by ring
    have h3 : 2.4 * 10 ^ 15 * (a + 1) ^ 5 * S ≤ 10 ^ 17 * (a + 1) ^ 5 * S := by
      apply mul_le_mul_of_nonneg_right _ hS
      apply mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    linarith
  have t3 : √6 * (1 / (3 * P ^ 3)) * Z ≤ 1 / P ^ 3 * Z := by
    apply mul_le_mul_of_nonneg_right _ hZ0
    rw [show 1 / P ^ 3 = 3 * (1 / (3 * P ^ 3)) by field_simp]
    exact mul_le_mul_of_nonneg_right hs6 (by positivity)
  have e1 : 10 ^ 17 * (a + 1) ^ 5 * (S + X / √(√a)) =
      10 ^ 17 * (a + 1) ^ 5 * S + 10 ^ 17 * (a + 1) ^ 5 * (X / √(√a)) := by ring
  rw [e1]
  linarith

end ThermoBlowup
