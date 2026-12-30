/-
Copyright (c) 2026. All rights reserved.

# Lemma `centralspacev4:local`: local norms of the individual central projections

Complete formalization of Lemma `centralspacev4:local` (equations
`centralspacev4:localresolvent` and `centralspacev4:localmodes`, plus polynomial
physical Gaussian first-derivative norms for the resolvents, Riesz projections, and
central eigenmodes) for the constructed family (`hF : ColdFamily K K'`):

1. `pocket_strip_split_at`: splits `√r = s₁ + s₂` on `[x(-ZW), x(ZW))` with
   `s₁² ≤ (2(1 + ZW)/ν) E` and `s₂.K ≤ Ps⁻¹⁴`.
2. `pocket_annulus_point_bundle`: at-a-point pocket-annulus bundle combining
   `CPPocketColumnHS.pocket_column_at_hs`, `CPColumnFamily.pocket_column_at`,
   `CentralSp4.pocket_columns_local_at`, `CentralSp4.pocket_columns_poly_simplify`, and
   `CentralSp4.pocket_resolvent_local_and_form_at`.
3. `centralspacev4_pocket_annulus_family`: constructed-family pocket-annulus theorem
   establishing `centralspacev4:fuelenergy`, `centralspacev4:localfuelcolumn`,
   `centralspacev4:localframecolumn`, and local + `formNormSq` resolvent bounds on
   `|η| ≤ max (K_strip * log Ps) 1`.
4. `centralspacev4_local_family`: COMPLETE Lemma `centralspacev4:local` for every fixed
   `ν ∈ [1/2, 1)`, `N₀ ≥ pocketN0`, `0 < r ≤ 1/4`, and `K_strip ≥ 0`, giving on a single
   profile/resolvent witness:
   - `centralspacev4:localresolvent` on BOTH shrinking contours (weak circle and amplitude circle);
   - physical Gaussian first-derivative resolvent & Riesz projection bounds on BOTH contours;
   - `centralspacev4:localmodes` (`|φ_i| + |∂_η φ_i| ≤ N_mode * (a + 1)²²`) on `|η| ≤ K_strip log Ps`
     for BOTH real normalized central columns `φ_s` (`‖φ_s‖ = 1`) and `φ_amp` (`φ_{amp,u}(0) = 1`);
   - polynomial physical Gaussian first-derivative norms `formNormSq φ_i.1, formNormSq φ_i.2 ≤ (N_D (a+1)¹⁷)²`.
-/
import ThermoBlowup.CentralSp4
import ThermoBlowup.CPPocketColumnHS
import ThermoBlowup.CPCentralProj
import ThermoBlowup.BurnLowLocalRFam
import ThermoBlowup.PocketTwoFamily
import ThermoBlowup.AmpNormal

open MeasureTheory Set Filter Topology Complex Metric Real
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup.CentralSp

section StripSplit

variable {K K' : ℝ → ℝ → ℝ}

/-- Split of `√r = √(ν⁻¹ F)` into window piece `s₁` on `[x(-ZW), x(ZW))` and tail piece `s₂`
with `s₁² ≤ (2(1 + ZW)/ν) E` and `s₂.K ≤ Ps⁻¹⁴`. -/
lemma pocket_strip_split_at {β ν Ps ZW KW C₀ : ℝ} (Pr : CoupledProfile)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hβ0 : 0 < β) (hPs0 : 0 < Ps) (hPs1 : 1 ≤ Ps)
    (hβP : β ≤ Ps) (_hPs2 : 2 ≤ Ps)
    (hPE : Pr.E = profE K K' β ν (mZero K K' β ν))
    (hPF : ∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
      asmF K K' β ν (mZero K K' β ν) (max x 0))
    (Fa : AsmFacts K K' β ν (mZero K K' β ν))
    (ha1 : 1 ≤ (mZero K K' β ν).2.2.2.1)
    (hPstar : Pstar (mZero K K' β ν).2.2.2.1 ≤ 2 * Ps)
    (hPup : Ps ≤ 2 * Pstar (mZero K K' β ν).2.2.2.1)
    (hlogβ : Real.log β ≤ Real.log Ps) (hL26 : 26 ≤ Real.log Ps)
    (hZW_def : ZW = KW * Real.log Ps) (hKW_ge : 1800 ≤ KW)
    (hZW_P : ZW + 3 + |innerC0| ≤ Ps / 2)
    (_hC₀ : 0 < C₀) (ha6 : C₀ * (mZero K K' β ν).2.2.2.1 ^ 6 ≤ Ps)
    (hrel : ∀ η, |η| ≤ KW * Real.log Ps →
      |momQ K K' β ν (mZero K K' β ν) Ps η / innerQ η - 1| ≤
        C₀ * (mZero K K' β ν).2.2.2.1 ^ 6 / Ps ∧
      |momF K K' β ν (mZero K K' β ν) Ps η / innerTheta η - 1| ≤
        C₀ * (mZero K K' β ν).2.2.2.1 ^ 6 / Ps)
    (hcold : ∀ x ∈ Icc 0 (xof Ps innerC0 (-ZW)), Pr.E x ≤ Ps ^ (-(30 : ℝ)))
    (hf0 : asmF K K' β ν (mZero K K' β ν) 0 = β * ν)
    (hcoldf : ∀ x ∈ Icc 0 (1 + (-(10 * Real.log Ps) - innerC0) / Ps),
      0 ≤ asmF K K' β ν (mZero K K' β ν) x ∧
      asmF K K' β ν (mZero K K' β ν) x ≤ asmF K K' β ν (mZero K K' β ν) 0)
    (hμa1 : famMu K K' ν β / famA K K' ν β ≤ 1)
    (hhotR : ∀ x, aR β (mZero K K' β ν) +
        20 * (40 + 3) * Real.log (Pstar (famA K K' ν β)) / Pstar (famA K K' ν β) ≤ x →
      profR K K' ν β x ≤
        Pstar (famA K K' ν β) ^ (-(40 : ℝ)) * x ^ (-2 + famMu K K' ν β / famA K K' ν β)) :
    ∃ (s₁ s₂ : Mult),
      (∀ x, 0 < x → (Pr.Sr (ν := ν) (by linarith)).f x = s₁.f x + s₂.f x) ∧
      (∀ x, x < xof Ps innerC0 (-ZW) → s₁.f x = 0) ∧
      (∀ x, xof Ps innerC0 (-ZW) ≤ x → s₁.f x ^ 2 ≤ (2 * (1 + ZW) / ν) * Pr.E x) ∧
      s₂.K ≤ Ps ^ (-(14 : ℝ)) := by
  have hν0 : 0 < ν := by linarith only [hν1]
  set L := Real.log Ps with hLd
  have hL1 : 1 ≤ L := by linarith only [hL26]
  have hZ23 : 23 ≤ ZW := by rw [hZW_def]; nlinarith only [hKW_ge, hL1]
  have hc₀ := innerC0_bounds
  have hc₀2 : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith only [hc₀.1], by linarith only [hc₀.2]⟩
  set x₁ := xof Ps innerC0 (-ZW) with hx₁d
  set x₂ := xof Ps innerC0 ZW with hx₂d
  have hx₁0 : 0 ≤ x₁ := by
    simp only [hx₁d, xof]
    have h1 : -(1 : ℝ) ≤ (-ZW - innerC0) / Ps := by
      rw [le_div_iff₀ hPs0]; linarith only [hZW_P, le_abs_self innerC0, hPs1]
    linarith only [h1]
  have hx₂1 : 1 ≤ x₂ := by
    simp only [hx₂d, xof]
    have h1 : 0 ≤ (ZW - innerC0) / Ps :=
      div_nonneg (by linarith only [hZ23, le_abs_self innerC0, hc₀2]) hPs0.le
    linarith only [h1]
  have hFx : ∀ x, 0 ≤ x → Pr.F x = Pr.E x * asmF K K' β ν (mZero K K' β ν) x := by
    intro x hx; rw [hPF x, hPE, max_eq_left hx]
  have hFJ : ∀ x, x₁ ≤ x → x < x₂ → ν⁻¹ * Pr.F x ≤ (2 * (1 + ZW) / ν) * Pr.E x := by
    intro x hx1 hx2
    have hx0 : 0 ≤ x := hx₁0.trans hx1
    set ηx := innerC0 + Ps * (x - 1) with hηxd
    have hxη : xof Ps innerC0 ηx = x := by simp only [hηxd, xof]; field_simp; ring
    have hηx : |ηx| ≤ ZW := by
      have h1 : -ZW ≤ ηx := by
        have ha' : x₁ ≤ xof Ps innerC0 ηx := by rw [hxη]; exact hx1
        simp only [hx₁d, xof] at ha'
        have hb' := (div_le_div_iff_of_pos_right hPs0).mp
          (by linarith only [ha'] : (-ZW - innerC0) / Ps ≤ (ηx - innerC0) / Ps)
        linarith only [hb']
      have h2 : ηx ≤ ZW := by
        have ha' : xof Ps innerC0 ηx ≤ x₂ := by rw [hxη]; exact hx2.le
        simp only [hx₂d, xof] at ha'
        have hb' := (div_le_div_iff_of_pos_right hPs0).mp
          (by linarith only [ha'] : (ηx - innerC0) / Ps ≤ (ZW - innerC0) / Ps)
        linarith only [hb']
      exact abs_le.mpr ⟨h1, h2⟩
    have hrelx := (hrel ηx (by rwa [← hZW_def])).2
    have hθ := innerTheta_pos ηx
    have hmom : momF K K' β ν (mZero K K' β ν) Ps ηx = asmF K K' β ν (mZero K K' β ν) x := by
      rw [← hxη]; rfl
    have hfle : asmF K K' β ν (mZero K K' β ν) x ≤ 2 * (1 + ZW) := by
      have h1 : C₀ * (mZero K K' β ν).2.2.2.1 ^ 6 / Ps ≤ 1 := by rw [div_le_one hPs0]; exact ha6
      have h2 := (abs_le.mp (hrelx.trans h1)).2
      rw [div_sub_one hθ.ne', div_le_one hθ] at h2
      rw [← hmom]
      have h3 := innerTheta_le_one_add_abs ηx
      linarith only [h2, h3, hηx]
    rw [hFx x hx0]
    have hE0 := Pr.hE0 x
    have hf0' : 0 ≤ asmF K K' β ν (mZero K K' β ν) x := (Fa.fpos x hx0).le
    calc ν⁻¹ * (Pr.E x * asmF K K' β ν (mZero K K' β ν) x)
        ≤ ν⁻¹ * (Pr.E x * (2 * (1 + ZW))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfle hE0) (inv_nonneg.mpr hν0.le)
      _ = 2 * (1 + ZW) / ν * Pr.E x := by field_simp
  have hcoldF : ∀ x, 0 ≤ x → x < x₁ → ν⁻¹ * Pr.F x ≤ Ps ^ (-(28 : ℝ)) := by
    intro x hx0 hx1
    have hxr : x ∈ Icc 0 (1 + (-(10 * Real.log Ps) - innerC0) / Ps) := by
      refine ⟨hx0, hx1.le.trans ?_⟩
      simp only [hx₁d, xof]
      have h10 : 10 * L ≤ ZW := by rw [hZW_def]; nlinarith only [hKW_ge, hL1]
      have h2 := div_le_div_of_nonneg_right
        (show -ZW - innerC0 ≤ -(10 * Real.log Ps) - innerC0 by rw [← hLd]; linarith only [h10])
        hPs0.le
      linarith only [h2]
    have hfx := (hcoldf x hxr).2
    have hEx := hcold x ⟨hx0, hx1.le⟩
    rw [hFx x hx0]
    have hE0 := Pr.hE0 x
    have hfx' : asmF K K' β ν (mZero K K' β ν) x ≤ β * ν := by rwa [hf0] at hfx
    have hP30 : Ps ^ (-(30 : ℝ)) = Ps ^ (-(28 : ℝ)) / Ps ^ (2 : ℝ) := by
      rw [← Real.rpow_sub hPs0]; norm_num
    have hP2 : Ps ^ (2 : ℝ) = Ps ^ 2 := by norm_cast
    have hf0'' : 0 ≤ asmF K K' β ν (mZero K K' β ν) x := (Fa.fpos x hx0).le
    have h28 : 0 ≤ Ps ^ (-(28 : ℝ)) := Real.rpow_nonneg hPs0.le _
    have hβP2 : β / Ps ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos hPs0)]; nlinarith only [hβP, hPs1]
    calc ν⁻¹ * (Pr.E x * asmF K K' β ν (mZero K K' β ν) x)
        ≤ ν⁻¹ * (Ps ^ (-(30 : ℝ)) * (β * ν)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hEx hfx' hf0'' (Real.rpow_nonneg hPs0.le _))
            (inv_nonneg.mpr hν0.le)
      _ = Ps ^ (-(28 : ℝ)) * (β / Ps ^ 2) := by rw [hP30, hP2]; field_simp
      _ ≤ Ps ^ (-(28 : ℝ)) * 1 := mul_le_mul_of_nonneg_left hβP2 h28
      _ = Ps ^ (-(28 : ℝ)) := mul_one _
  have hPstar_pos : 0 < Pstar (mZero K K' β ν).2.2.2.1 := lt_of_lt_of_le (by positivity)
    (Pstar_bounds ha1).1
  have hPstar1 : 1 ≤ Pstar (mZero K K' β ν).2.2.2.1 := by
    have h1 := (Pstar_bounds ha1).1
    have h2 : 1 ≤ Real.sqrt (mZero K K' β ν).2.2.2.1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ha1
    have h3 : 1 ≤ Real.exp ((mZero K K' β ν).2.2.2.1 / 2) :=
      Real.one_le_exp (by linarith only [ha1])
    nlinarith only [h1, h2, h3]
  have hlogPstar : Real.log (Pstar (mZero K K' β ν).2.2.2.1) ≤ L + 1 := by
    rw [hLd, ← Real.log_exp 1, ← Real.log_mul hPs0.ne' (Real.exp_pos 1).ne']
    refine Real.log_le_log hPstar_pos ?_
    have he := Real.exp_one_gt_d9
    nlinarith only [hPstar, hPs0, he]
  have hthr : aR β (mZero K K' β ν) + 20 * (40 + 3) * Real.log (Pstar (famA K K' ν β)) /
      Pstar (famA K K' ν β) ≤ x₂ := by
    show 1 + (cutZ β - innerC0) / Pstar (mZero K K' β ν).2.2.2.1 +
      20 * (40 + 3) * Real.log (Pstar (mZero K K' β ν).2.2.2.1) /
      Pstar (mZero K K' β ν).2.2.2.1 ≤ x₂
    simp only [hx₂d, xof]
    have hlP0 : 0 ≤ Real.log (Pstar (mZero K K' β ν).2.2.2.1) := Real.log_nonneg hPstar1
    have hcz6 : cutZ β ≤ 6 * L := by unfold cutZ; linarith only [hlogβ]
    have hcz1 : 1 ≤ cutZ β := by
      unfold cutZ; have := Fa.hlog; linarith only [this]
    have hN0 : 0 ≤ cutZ β - innerC0 + 860 * Real.log (Pstar (mZero K K' β ν).2.2.2.1) := by
      linarith only [hcz1, hc₀.2, hlP0]
    have e : (cutZ β - innerC0) / Pstar (mZero K K' β ν).2.2.2.1 +
          20 * (40 + 3) * Real.log (Pstar (mZero K K' β ν).2.2.2.1) /
            Pstar (mZero K K' β ν).2.2.2.1 =
        (cutZ β - innerC0 + 860 * Real.log (Pstar (mZero K K' β ν).2.2.2.1)) /
          Pstar (mZero K K' β ν).2.2.2.1 := by ring
    rw [add_assoc, e]
    have h1 : (cutZ β - innerC0 + 860 * Real.log (Pstar (mZero K K' β ν).2.2.2.1)) /
          Pstar (mZero K K' β ν).2.2.2.1 ≤
        2 * (cutZ β - innerC0 + 860 * Real.log (Pstar (mZero K K' β ν).2.2.2.1)) / Ps := by
      rw [div_le_div_iff₀ hPstar_pos hPs0]; nlinarith only [hPup, hN0]
    have h2 : 2 * (cutZ β - innerC0 + 860 * Real.log (Pstar (mZero K K' β ν).2.2.2.1)) ≤
        ZW - innerC0 := by
      rw [hZW_def]; nlinarith only [hcz6, hlogPstar, hKW_ge, hL26, hc₀.1, hc₀.2]
    have h3 := div_le_div_of_nonneg_right h2 hPs0.le
    linarith only [h1, h3]
  have hhotF : ∀ x, x₂ ≤ x → ν⁻¹ * Pr.F x ≤ Ps ^ (-(28 : ℝ)) := by
    intro x hx
    have hx1 : 1 ≤ x := hx₂1.trans hx
    have hR := hhotR x (hthr.trans hx)
    have hr : ν⁻¹ * Pr.F x = profR K K' ν β x := by
      rw [hFx x (by linarith only [hx1]), hPE]; unfold profR profE
      rw [max_eq_left (by linarith only [hx1])]; ring
    rw [hr]
    refine hR.trans ?_
    have hxp : x ^ (-2 + famMu K K' ν β / famA K K' ν β) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith only [hμa1])
    have hP40 : Pstar (famA K K' ν β) ^ (-(40 : ℝ)) ≤ Ps ^ (-(28 : ℝ)) := by
      show Pstar (mZero K K' β ν).2.2.2.1 ^ (-(40 : ℝ)) ≤ Ps ^ (-(28 : ℝ))
      rw [Real.rpow_def_of_pos hPstar_pos, Real.rpow_def_of_pos hPs0]
      apply Real.exp_le_exp.mpr
      have h1 : Real.log Ps ≤ Real.log (Pstar (mZero K K' β ν).2.2.2.1) + Real.log 2 := by
        rw [← Real.log_mul hPstar_pos.ne' (by norm_num)]
        exact Real.log_le_log hPs0 (by linarith only [hPup])
      have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith only [this]
      rw [← hLd] at h1 ⊢; nlinarith only [h1, h2, hL26]
    have h40 : 0 ≤ Pstar (famA K K' ν β) ^ (-(40 : ℝ)) := Real.rpow_nonneg hPstar_pos.le _
    calc Pstar (famA K K' ν β) ^ (-(40 : ℝ)) * x ^ (-2 + famMu K K' ν β / famA K K' ν β)
        ≤ Pstar (famA K K' ν β) ^ (-(40 : ℝ)) * 1 := mul_le_mul_of_nonneg_left hxp h40
      _ ≤ Ps ^ (-(28 : ℝ)) := by rw [mul_one]; exact hP40
  set Sr := Pr.Sr hν0
  have hSrb : ∀ x, |Real.sqrt (ν⁻¹ * Pr.F x)| ≤ Real.sqrt (ν⁻¹ * Pr.KF) := Sr.bound
  let s₁ : Mult := ⟨Set.indicator (Ico x₁ x₂) (fun x => Real.sqrt (ν⁻¹ * Pr.F x)),
    Sr.meas.indicator measurableSet_Ico, Real.sqrt (ν⁻¹ * Pr.KF), Real.sqrt_nonneg _, fun x => by
      by_cases hx : x ∈ Ico x₁ x₂
      · rw [Set.indicator_of_mem hx]; exact hSrb x
      · rw [Set.indicator_of_notMem hx, abs_zero]; exact Real.sqrt_nonneg _⟩
  let s₂ : Mult := ⟨Set.indicator (Ico 0 x₁ ∪ Ici x₂) (fun x => Real.sqrt (ν⁻¹ * Pr.F x)),
    Sr.meas.indicator (measurableSet_Ico.union measurableSet_Ici), Real.sqrt (Ps ^ (-(28 : ℝ))),
    Real.sqrt_nonneg _, fun x => by
      by_cases hx : x ∈ Ico 0 x₁ ∪ Ici x₂
      · rw [Set.indicator_of_mem hx, abs_of_nonneg (Real.sqrt_nonneg _)]
        refine Real.sqrt_le_sqrt ?_
        rcases hx with hx | hx
        · exact hcoldF x hx.1 hx.2
        · exact hhotF x hx
      · rw [Set.indicator_of_notMem hx, abs_zero]; exact Real.sqrt_nonneg _⟩
  refine ⟨s₁, s₂, ?_, ?_, ?_, ?_⟩
  · intro x hx
    show Real.sqrt (ν⁻¹ * Pr.F x) =
      Set.indicator (Ico x₁ x₂) (fun x => Real.sqrt (ν⁻¹ * Pr.F x)) x +
        Set.indicator (Ico 0 x₁ ∪ Ici x₂) (fun x => Real.sqrt (ν⁻¹ * Pr.F x)) x
    by_cases h1 : x₁ ≤ x
    · by_cases h2 : x < x₂
      · rw [Set.indicator_of_mem (show x ∈ Ico x₁ x₂ from ⟨h1, h2⟩),
          Set.indicator_of_notMem (fun h' : x ∈ Ico 0 x₁ ∪ Ici x₂ => by
            rcases h' with h' | h'
            · exact absurd h'.2 (not_lt.mpr h1)
            · exact absurd (mem_Ici.mp h') (not_le.mpr h2)), add_zero]
      · rw [Set.indicator_of_notMem (fun h' : x ∈ Ico x₁ x₂ => h2 h'.2),
          Set.indicator_of_mem (show x ∈ Ico 0 x₁ ∪ Ici x₂ from Or.inr (not_lt.mp h2)), zero_add]
    · rw [Set.indicator_of_notMem (fun h' : x ∈ Ico x₁ x₂ => h1 h'.1),
        Set.indicator_of_mem (show x ∈ Ico 0 x₁ ∪ Ici x₂ from Or.inl ⟨hx.le, not_le.mp h1⟩),
        zero_add]
  · intro x hx
    show Set.indicator (Ico x₁ x₂) (fun x => Real.sqrt (ν⁻¹ * Pr.F x)) x = 0
    exact Set.indicator_of_notMem (fun h' : x ∈ Ico x₁ x₂ => absurd h'.1 (not_le.mpr hx)) _
  · intro x hx
    show (Set.indicator (Ico x₁ x₂) (fun x => Real.sqrt (ν⁻¹ * Pr.F x)) x) ^ 2 ≤ _
    by_cases h2 : x < x₂
    · rw [Set.indicator_of_mem (show x ∈ Ico x₁ x₂ from ⟨hx, h2⟩),
        Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 x))]
      exact hFJ x hx h2
    · rw [Set.indicator_of_notMem (fun h' : x ∈ Ico x₁ x₂ => h2 h'.2)]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      have hE0 := Pr.hE0 x
      have h1Z : 0 ≤ 1 + ZW := by linarith only [hZ23]
      positivity
  · show Real.sqrt (Ps ^ (-(28 : ℝ))) ≤ Ps ^ (-(14 : ℝ))
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hPs0.le]; norm_num

end StripSplit

section PocketAnnulusBundle

variable {K K' : ℝ → ℝ → ℝ}

/-- Explicit column polynomial constants for `pocket_annulus_point_bundle`. -/
noncomputable def cNcolConst (KN Cf0 : ℝ) : ℝ :=
  7 * (6 * (1 + (KN + 96)) * Real.sqrt Crho + 1) + Cf0

noncomputable def cM1Const (KN Cf0 : ℝ) : ℝ :=
  221 * (6 * (1 + (KN + 96)) * Real.sqrt Crho + 1) + Cf0

noncomputable def cEConst (KN C₁ Cf0 : ℝ) : ℝ :=
  2016 * Real.exp 1 * (KN + 97) * (1 + 800 * (KN + 96)) +
    (16 + 27 * C₁ + 288 * (1 + C₁)) + 2 * cNcolConst KN Cf0 ^ 2

noncomputable def cLΦcConst (KW C₁ : ℝ) : ℝ :=
  320 * Real.exp 1 ^ 2 * (KW + 1) + 2 * Real.exp 1 * (2 * C₁ + 19 * (1 + C₁))

noncomputable def cLKcConst (KN KW C₁ Cker Cf0 : ℝ) : ℝ :=
  let cMloc := 320 * Real.exp 1 ^ 2 * (KW + 1)
  let cN := cNcolConst KN Cf0
  let cM1 := cM1Const KN Cf0
  let cE := cEConst KN C₁ Cf0
  cMloc + 2 * Real.exp 1 * (1 + Real.sqrt (8 * C₁ ^ 2 + 260 * (1 + C₁) ^ 2)) +
    64 * (cN + 2) + 36 * Cker * cMloc + 12 * Cker * cMloc +
    16 * Cker * Real.sqrt (27 * Real.exp 2) * (Real.sqrt cE + 1) +
    10 ^ 5 * Cker * (cN + 1) +
    Real.sqrt (2 * Cker ^ 2 + 10 ^ 10 * Cker ^ 2) * Real.exp 2 +
    (Real.sqrt 2 * cM1 + 28 * cN)

noncomputable def cTauConst (KN C₁ Cg : ℝ) : ℝ :=
  2 * C₁ * (1 + 7 * Real.sqrt (1 / 4 + 1600 * (KN + 96) * Cg ^ 2))

noncomputable def cMConst : ℝ :=
  (3 / 2 + 4 * thrT * thrM) ^ 2 * (1 / 2 + 4 * thrM)

lemma cNcolConst_nonneg {KN Cf0 : ℝ} (hKN0 : 0 ≤ KN) (hCf0 : 0 ≤ Cf0) :
    0 ≤ cNcolConst KN Cf0 := by unfold cNcolConst; positivity

lemma cM1Const_nonneg {KN Cf0 : ℝ} (hKN0 : 0 ≤ KN) (hCf0 : 0 ≤ Cf0) :
    0 ≤ cM1Const KN Cf0 := by unfold cM1Const; positivity

lemma cEConst_nonneg {KN C₁ Cf0 : ℝ} (hKN0 : 0 ≤ KN) (hC₁0 : 0 ≤ C₁) (hCf0 : 0 ≤ Cf0) :
    0 ≤ cEConst KN C₁ Cf0 := by
  unfold cEConst; have := cNcolConst_nonneg hKN0 hCf0; positivity

lemma cLΦcConst_nonneg {KW C₁ : ℝ} (hKW0 : 0 ≤ KW) (hC₁0 : 0 ≤ C₁) :
    0 ≤ cLΦcConst KW C₁ := by unfold cLΦcConst; positivity

lemma cLKcConst_nonneg {KN KW C₁ Cker Cf0 : ℝ} (hKN0 : 0 ≤ KN) (hKW0 : 0 ≤ KW)
    (hC₁0 : 0 ≤ C₁) (hCker0 : 0 ≤ Cker) (hCf0 : 0 ≤ Cf0) :
    0 ≤ cLKcConst KN KW C₁ Cker Cf0 := by
  unfold cLKcConst
  have := cNcolConst_nonneg hKN0 hCf0
  have := cM1Const_nonneg hKN0 hCf0
  have := cEConst_nonneg hKN0 hC₁0 hCf0
  positivity

lemma cTauConst_nonneg {KN C₁ Cg : ℝ} (hKN0 : 0 ≤ KN) (hC₁0 : 0 ≤ C₁) :
    0 ≤ cTauConst KN C₁ Cg := by unfold cTauConst; positivity

lemma cMConst_nonneg : 0 ≤ cMConst := by
  unfold cMConst; have := thrT_nonneg; have := thrM_nonneg; positivity

/-- Elementary bound `Ps⁻¹²⁶ * exp(8 + 6a) * (1 + 8 + 2a) ≤ 1/4` when `a ≤ 3 log Ps` and `1 ≤ log Ps`. -/
lemma cold_eps_arith_126 {a Ps : ℝ} (_ha0 : 0 ≤ a) (hPs0 : 0 < Ps)
    (ha3 : a ≤ 3 * Real.log Ps) (hL1 : 1 ≤ Real.log Ps) :
    Ps ^ (-(126 : ℝ)) * Real.exp (8 + 6 * a) * (1 + 8 + 2 * a) ≤ 1 / 4 := by
  set L := Real.log Ps
  have h1 : Ps ^ (-(126 : ℝ)) = Real.exp (-(126 * L)) := by
    rw [Real.rpow_def_of_pos hPs0]; congr 1; ring
  have h2 : 1 + 8 + 2 * a ≤ Real.exp (15 * L) := by
    have hle := Real.add_one_le_exp (15 * L)
    linarith only [hle, ha3, hL1]
  have h3 : Real.exp (-(126 * L)) * Real.exp (8 + 6 * a) * Real.exp (15 * L) =
      Real.exp (-(126 * L) + (8 + 6 * a) + 15 * L) := by
    rw [← Real.exp_add, ← Real.exp_add]
  have hexp_arg : -(126 * L) + (8 + 6 * a) + 15 * L ≤ -(2 : ℝ) := by linarith only [ha3, hL1]
  have he2 : Real.exp (-(2 : ℝ)) ≤ 1 / 4 := by
    rw [Real.exp_neg, inv_eq_one_div]
    have he1 : 2 ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith only [this]
    have he2' : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show Real.exp 2 = Real.exp 1 ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
      nlinarith only [he1]
    exact one_div_le_one_div_of_le (by norm_num) he2'
  rw [h1]
  calc Real.exp (-(126 * L)) * Real.exp (8 + 6 * a) * (1 + 8 + 2 * a)
      ≤ Real.exp (-(126 * L)) * Real.exp (8 + 6 * a) * Real.exp (15 * L) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = Real.exp (-(126 * L) + (8 + 6 * a) + 15 * L) := h3
    _ ≤ Real.exp (-(2 : ℝ)) := Real.exp_le_exp.mpr hexp_arg
    _ ≤ 1 / 4 := he2

/-- `cTau` polynomial bound (from `CPCentralProj.cpNfam_le`). -/
lemma tau_poly_le {a KN C₁ Cg Z96 : ℝ} (ha1 : 1 ≤ a) (hKN0 : 0 ≤ KN) (hC₁0 : 0 ≤ C₁)
    (_hZ96_0 : 0 ≤ Z96) (hZ96 : Z96 ≤ (KN + 96) * a) :
    2 * C₁ * (Real.sqrt (2 * a) + Real.sqrt (Real.sqrt (64 * (16 + 8 * a))) *
      Real.sqrt (1 / 4 + 800 * Z96 * (2 * Cg ^ 2 * a ^ 16) * a)) ≤
    cTauConst KN C₁ Cg * (a + 1) ^ 10 := by
  have ha0 : 0 < a := by linarith only [ha1]
  set A := a + 1
  have hA1 : 1 ≤ A := by linarith only [ha1]
  have hA0 : 0 ≤ A := by linarith only [hA1]
  have haA : a ≤ A := by linarith only
  have hpow : ∀ k m : ℕ, k ≤ m → A ^ k ≤ A ^ m := fun k m h => pow_le_pow_right₀ hA1 h
  have h2a : Real.sqrt (2 * a) ≤ A ^ 10 := by
    have h1 : Real.sqrt (2 * a) ≤ A := by
      rw [Real.sqrt_le_left hA0]; nlinarith only [ha1]
    exact h1.trans (by simpa only [pow_one] using hpow 1 10 (by norm_num))
  have h4 : Real.sqrt (Real.sqrt (64 * (16 + 8 * a))) ≤ 7 * A := by
    have h5 : 64 * (16 + 8 * a) ≤ (7 * A) ^ 4 := by
      have h6 : A ≤ A ^ 4 := by simpa only [pow_one] using hpow 1 4 (by norm_num)
      have h7 : (7 * A) ^ 4 = 2401 * A ^ 4 := by ring
      rw [h7]; nlinarith only [ha1, h6]
    have e : (7 * A) ^ 4 = ((7 * A) ^ 2) ^ 2 := by ring
    calc Real.sqrt (Real.sqrt (64 * (16 + 8 * a))) ≤ Real.sqrt (Real.sqrt ((7 * A) ^ 4)) :=
          Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h5)
      _ = 7 * A := by rw [e, Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
  have h8 : Real.sqrt (1 / 4 + 800 * Z96 * (2 * Cg ^ 2 * a ^ 16) * a) ≤
      Real.sqrt (1 / 4 + 1600 * (KN + 96) * Cg ^ 2) * A ^ 9 := by
    have h9 : 1 / 4 + 800 * Z96 * (2 * Cg ^ 2 * a ^ 16) * a ≤
        (1 / 4 + 1600 * (KN + 96) * Cg ^ 2) * A ^ 18 := by
      have h10 : 800 * Z96 * (2 * Cg ^ 2 * a ^ 16) * a ≤ 1600 * (KN + 96) * Cg ^ 2 * a ^ 18 := by
        have e : 800 * ((KN + 96) * a) * (2 * Cg ^ 2 * a ^ 16) * a =
            1600 * (KN + 96) * Cg ^ 2 * a ^ 18 := by ring
        rw [← e]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZ96 (by norm_num)) (by positivity))
          ha0.le
      have ha18 : a ^ 18 ≤ A ^ 18 := pow_le_pow_left₀ ha0.le haA 18
      have h1_18 : (1 : ℝ) ≤ A ^ 18 := one_le_pow₀ hA1
      have h12 : 1600 * (KN + 96) * Cg ^ 2 * a ^ 18 ≤ 1600 * (KN + 96) * Cg ^ 2 * A ^ 18 :=
        mul_le_mul_of_nonneg_left ha18 (by positivity)
      nlinarith only [h10, h12, h1_18]
    have e2 : A ^ 18 = (A ^ 9) ^ 2 := by ring
    calc Real.sqrt (1 / 4 + 800 * Z96 * (2 * Cg ^ 2 * a ^ 16) * a)
        ≤ Real.sqrt ((1 / 4 + 1600 * (KN + 96) * Cg ^ 2) * A ^ 18) := Real.sqrt_le_sqrt h9
      _ = Real.sqrt (1 / 4 + 1600 * (KN + 96) * Cg ^ 2) * A ^ 9 := by
          rw [e2, Real.sqrt_mul (by positivity), Real.sqrt_sq (pow_nonneg hA0 9)]
  have hprod : Real.sqrt (Real.sqrt (64 * (16 + 8 * a))) *
        Real.sqrt (1 / 4 + 800 * Z96 * (2 * Cg ^ 2 * a ^ 16) * a) ≤
      7 * Real.sqrt (1 / 4 + 1600 * (KN + 96) * Cg ^ 2) * A ^ 10 := by
    calc _ ≤ (7 * A) * (Real.sqrt (1 / 4 + 1600 * (KN + 96) * Cg ^ 2) * A ^ 9) :=
          mul_le_mul h4 h8 (Real.sqrt_nonneg _) (by positivity)
      _ = 7 * Real.sqrt (1 / 4 + 1600 * (KN + 96) * Cg ^ 2) * A ^ 10 := by ring
  unfold cTauConst
  calc 2 * C₁ * (Real.sqrt (2 * a) + Real.sqrt (Real.sqrt (64 * (16 + 8 * a))) *
        Real.sqrt (1 / 4 + 800 * Z96 * (2 * Cg ^ 2 * a ^ 16) * a))
      ≤ 2 * C₁ * (A ^ 10 + 7 * Real.sqrt (1 / 4 + 1600 * (KN + 96) * Cg ^ 2) * A ^ 10) :=
        mul_le_mul_of_nonneg_left (add_le_add h2a hprod) (by positivity)
    _ = 2 * C₁ * (1 + 7 * Real.sqrt (1 / 4 + 1600 * (KN + 96) * Cg ^ 2)) * A ^ 10 := by ring

set_option maxHeartbeats 3200000 in
/-- **At-a-point pocket-annulus bundle**: combines `pocket_column_at_hs`, `pocket_column_at`,
`pocket_columns_local_at`, `pocket_columns_poly_simplify`, and `pocket_resolvent_local_and_form_at`
at a single point `z = 2 a b` of the pocket annulus `𝒜₀`. -/
theorem pocket_annulus_point_bundle {β ν a : ℝ} {y : V5} (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν < 1) (ha : 0 < a) (ha1200 : 1200 ≤ a) (Pr : CoupledProfile)
    (hPE : Pr.E = profE K K' β ν y) (hPμ0 : 0 ≤ Pr.μ) (hPμ1 : Pr.μ ≤ 1)
    (hPF : ∀ x, Pr.F x = profE K K' β ν y x * asmF K K' β ν y (max x 0))
    (hPEc : Continuous Pr.E) (hPFc : Continuous Pr.F)
    (hPFb : ∀ x, Pr.F x ≤ 100 * ν * Pstar a ^ 2)
    (hPstar0 : 0 ≤ Pstar a)
    {Γ Φ : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm) (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    {R : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) →L[ℂ]
      Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))}
    (HR : IsResolventOn (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
        (Pr.Rm (ν := ν) (by linarith)))
      (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
        (Pr.Rm (ν := ν) (by linarith)))) R)
    {V : ℝ → ℝ} {hV : Measurable V} {KV : ℝ} {hK0 : 0 ≤ KV} {hK : ∀ x, |V x| ≤ KV}
    {Fd : ouDomain ha} {hvec : Lp ℂ 2 (ouMeasure a)}
    (H : CommonHyp ha hν1 hν2.le V hV hK0 hK Pr.μ Fd hvec) (hVm : Pr.Vm.f = V)
    {C₁ Cf0 Cg Cker ξm KN KW C : ℝ}
    (hC₁ : ‖commonProj hvec (Fd : Lp ℂ 2 (ouMeasure a))‖ ≤ C₁)
    (hCf00 : 0 ≤ Cf0) (hCg0 : 0 ≤ Cg) (hCker0 : 0 ≤ Cker)
    (hFd : ((Fd : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => (asmF K K' β ν y x : ℂ))
    (hFform : formNormSq ha (Fd : Lp ℂ 2 (ouMeasure a)) =
      ∫ x in Ioi 0, ouW a x * asmF' K K' β ν y x ^ 2)
    {η : ℝ} (hβ0 : 0 < β) (hPβ : asmP K K' β ν y ξm ≤ 2 * (a + 4) * β)
    (hcl1 : ∫ x in Ioi 0, ouW a x * (asmF K K' β ν y x - β * ν) ^ 2 ≤ (β * ν * η) ^ 2)
    (hcl2 : ∫ x in Ioi 0, ouW a x * asmF' K K' β ν y x ^ 2 ≤ (β * ν * η) ^ 2)
    (hη0 : 0 ≤ η) (hη : η ≤ hermC a 0 / 2)
    (hηP : η ^ 2 * asmP K K' β ν y ξm ≤ 2 * Cg ^ 2 * a ^ 16)
    (hmi : IntegrableOn (fun x => (Pr.Sr (ν := ν) (by linarith)).f x ^ 2 * ouW a x) (Ioi 0))
    (hm : ∫ x in Ioi 0, (Pr.Sr (ν := ν) (by linarith)).f x ^ 2 * ouW a x =
      2 * a * hermC a 0 ^ 2)
    (hzΦ : ∀ z : ℂ, -(a / 16) ≤ z.re → z ≠ 0 → z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm))
    (hΦadj : ∀ z : ℂ, z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) → z ≠ 0 →
      -(a / 16) ≤ z.re → a ^ 2 / asmP K K' β ν y ξm ≤ ‖z‖ →
      ∀ g, ContinuousLinearMap.adjoint (Φ z) g ∈ formDomain ha ∧
        ∀ t, 0 ≤ t → ‖conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) t‖ ≤
          Cf0 * asmP K K' β ν y ξm ^ 4 * ‖g‖)
    (hΦP : ∀ z : ℂ, z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) → z ≠ 0 →
      -(a / 16) ≤ z.re → a ^ 2 / asmP K K' β ν y ξm ≤ ‖z‖ → ‖Φ z‖ ≤ asmP K K' β ν y ξm)
    (hout : ∀ b : ℂ, 4 ≤ ‖b‖ * kumG (a / 2) → ‖b‖ * kumG (a / 2) ≤ a ^ 2 / (1 - ν) →
      ‖b‖ ≤ 1 / 8064 ∧
      (∀ x, |x - 1| ≤ 1 / a ^ 2 →
        serSol ν a 0 (2 * a * b - a - Pr.μ) x ≠ 0 ∧
        serSol 1 a 0 (2 * a * b - a) x ≠ 0 ∧
        ‖evenV ν a (2 * a * b - a - Pr.μ) x‖ ≤ 8) ∧
      ∃ gm gm1 gm2 : ℝ → ℂ, (∀ x, HasDerivAt gm (gm1 x) x) ∧ (∀ x, HasDerivAt gm1 (gm2 x) x) ∧
        (∀ x, 1 / 2 ≤ x → gm2 x + ((a * x : ℝ) : ℂ) * gm1 x = (2 * a * b - a) * gm x) ∧
        (∀ x, gm x ≠ 0) ∧ recU1 a (2 * a * b - a) = gm1 1 / gm 1 ∧
        (∀ x, 1 / 2 ≤ x → ‖gm1 x / gm x + ((a * x : ℝ) : ℂ)‖ ≤ 8) ∧
        (∀ x, |x - 1| ≤ 1 / a ^ 2 →
          evenV 1 a (2 * a * b - a) x - gm1 x / gm x ≠ 0 ∧
          ‖chatC a ν Pr.μ (2 * a * b) gm gm1 x - cOut a ν Pr.μ (2 * a * b)‖ ≤
            2400000 * a * |x - 1|) ∧
        ‖cOut a ν Pr.μ (2 * a * b)‖ ≤ 100)
    (hsc : ∀ b : ℂ, 4 ≤ ‖b‖ * kumG (a / 2) →
      a ^ 2 / asmP K K' β ν y ξm ≤ ‖2 * (a : ℂ) * b‖ ∧
      (hermC a 0)⁻¹ ^ 2 *
          Real.sqrt (2 * ((KN + 96) * Real.log (asmP K K' β ν y ξm)) / asmP K K' β ν y ξm) *
          Real.exp (-(a * xof (asmP K K' β ν y ξm) innerC0
            (-((KN + 96) * Real.log (asmP K K' β ν y ξm))) ^ 2) / 2) ≤
        (3 * 8 - 6) * ‖2 * (a : ℂ) * b‖ ∧
      Real.exp (-((4 * 8 + 5) * a + 13)) / (2 * (1 + 8 + 2 * a) ^ 2) ≤
        ‖2 * (a : ℂ) * b‖ * (8 / a))
    (hmax : ∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm)
    (Fa : AsmFacts K K' β ν y) (hPs0 : 0 < asmP K K' β ν y ξm)
    (hPstar : Pstar a ≤ 2 * asmP K K' β ν y ξm) (hPup : asmP K K' β ν y ξm ≤ 2 * Pstar a)
    (hrel : ∀ η, |η| ≤ (KN + 96) * Real.log (asmP K K' β ν y ξm) →
      |momQ K K' β ν y (asmP K K' β ν y ξm) η / innerQ η - 1| ≤
        C * a ^ 6 / asmP K K' β ν y ξm ∧
      |momF K K' β ν y (asmP K K' β ν y ξm) η / innerTheta η - 1| ≤
        C * a ^ 6 / asmP K K' β ν y ξm)
    (hhot : ∀ η ∈ Icc 0 (asmP K K' β ν y ξm),
      1 / 9 ≤ momQ K K' β ν y (asmP K K' β ν y ξm) η)
    (hc0 : innerC0 - asmP K K' β ν y ξm < -(KN * Real.log (asmP K K' β ν y ξm)))
    (htail : (∫ η in (innerC0 - asmP K K' β ν y ξm)..(-(KN * Real.log (asmP K K' β ν y ξm))),
        momQ K K' β ν y (asmP K K' β ν y ξm) η * momF K K' β ν y (asmP K K' β ν y ξm) η) +
      (∫ η in Ioi (KN * Real.log (asmP K K' β ν y ξm)),
        momQ K K' β ν y (asmP K K' β ν y ξm) η * momF K K' β ν y (asmP K K' β ν y ξm) η) ≤
      asmP K K' β ν y ξm ^ (-(((20 : ℕ) : ℝ) + 1)))
    (hcold : ∀ ξ ∈ Icc 0 (1 + (-(KN * Real.log (asmP K K' β ν y ξm)) - innerC0) /
        asmP K K' β ν y ξm),
      Real.exp (asmW K K' β ν y ξ) ≤ asmP K K' β ν y ξm ^ (-(12 * 8 + 30 : ℝ)))
    (hKN0 : 0 < KN) (hKW_ge : KN + 1800 ≤ KW)
    (hlog1 : 1 ≤ Real.log (asmP K K' β ν y ξm))
    (hlogPa : Real.log (asmP K K' β ν y ξm) ≤ a) (ha3 : a ≤ 3 * Real.log (asmP K K' β ν y ξm))
    (hwin : 21 ≤ (KN + 96) * Real.log (asmP K K' β ν y ξm) ∧
      |innerC0| + 1 ≤ (KN + 96) * Real.log (asmP K K' β ν y ξm) ∧
      4 * ((KN + 96) * Real.log (asmP K K' β ν y ξm)) ≤ asmP K K' β ν y ξm ∧
      8 * (8 + a) * ((KN + 96) * Real.log (asmP K K' β ν y ξm)) ≤ asmP K K' β ν y ξm ∧
      18 * a * ((KN + 96) * Real.log (asmP K K' β ν y ξm)) ≤ asmP K K' β ν y ξm ∧
      3 * C * a ^ 6 / asmP K K' β ν y ξm ≤ 1 / 4 ∧
      2 * Real.exp a * (1 / asmP K K' β ν y ξm ^ 13) ≤ 1 ∧
      (KN + 96) * Real.log (asmP K K' β ν y ξm) + 1 ≤ asmP K K' β ν y ξm ∧
      1 ≤ asmP K K' β ν y ξm ∧
      Real.exp (-((12 * 8 + 30) * Real.log (asmP K K' β ν y ξm))) ≤
        1 / asmP K K' β ν y ξm ^ 13 * Real.exp (-((4 * 8 + 5) * a + 13)) /
          (2 * (1 + 8 + 2 * a) ^ 2))
    (hwideW : a ^ 2 * (KW * Real.log (asmP K K' β ν y ξm) + 1 + |innerC0|) ≤
      asmP K K' β ν y ξm)
    (hPbigW : 3000 * (KW * Real.log (asmP K K' β ν y ξm) + 1) * (2 * 8 + 7 * a + 2) ≤
      asmP K K' β ν y ξm)
    (hZW_loc : KW * Real.log (asmP K K' β ν y ξm) + 1 + |innerC0| ≤ asmP K K' β ν y ξm / 100)
    (hfin : ∀ Ks Kn Cf : ℝ, 0 ≤ Ks → Ks ≤ 7 * a * asmP K K' β ν y ξm → 0 ≤ Kn →
      Kn ≤ 2 * asmP K K' β ν y ξm → 0 ≤ Cf → Cf ≤ Cf0 * asmP K K' β ν y ξm ^ 4 →
      blockErrG a (asmP K K' β ν y ξm) innerC0
          ((KN + 96) * Real.log (asmP K K' β ν y ξm)) (3 * C * a ^ 6 / asmP K K' β ν y ξm)
          8 (1 / 2) (1 / 9) (1 / asmP K K' β ν y ξm ^ 13)
          (2400000 * a * (((KN + 96) * Real.log (asmP K K' β ν y ξm) + |innerC0|) /
            asmP K K' β ν y ξm)) 100 +
        2 * tailErrG a Ks Kn (10 * Pstar a)
          (ν * asmP K K' β ν y ξm ^ 2 * (1 / 2)) (asmP K K' β ν y ξm) Cf
          (1 / asmP K K' β ν y ξm ^ 20) ((KN + 96) * Real.log (asmP K K' β ν y ξm) - 1) 100 ≤
        1 / a ^ 3)
    (hμE : Pr.μ * kumG (a / 2) ≤ 4)
    (hkum : ∀ μ : ℝ, 0 ≤ μ → μ * kumG (a / 2) ≤ 4 → ∀ b : ℂ,
      4 ≤ ‖b‖ * kumG (a / 2) → ‖b‖ * kumG (a / 2) ≤ a ^ 2 / (1 - ν) →
      ∀ s : ℝ, a / (2 * ν) - 2 / a ≤ s → s ≤ a / (2 * ν) →
      ‖2 * (a : ℂ) * b - μ‖ ≤ 1 ∧
      ‖(2 * (a : ℂ) * b - μ) / (2 * a)‖ ≤ 1 / 4 ∧
      16 * ‖(2 * (a : ℂ) * b - μ) / (2 * a)‖ * kumW ((2 * (a : ℂ) * b - μ) / (2 * a)) s ≤ 1 ∧
      4 ≤ ‖(2 * (a : ℂ) * b - μ) / (2 * a)‖ * kumG s ∧
      12 ≤ s ∧ 2 * (7 * (672 * Real.exp 6 + 12) + 12) ≤ s ^ 3 ∧
      8 * (‖2 * (a : ℂ) * b‖ + μ) ≤ a ^ 2)
    (s₁ s₂ : Mult)
    (hSsplit : ∀ x, 0 < x → (Pr.Sr (ν := ν) (by linarith)).f x = s₁.f x + s₂.f x)
    (hs₁0 : ∀ x, x < xof (asmP K K' β ν y ξm) innerC0 (-(KW * Real.log (asmP K K' β ν y ξm))) →
      s₁.f x = 0)
    (hs₁E : ∀ x, xof (asmP K K' β ν y ξm) innerC0 (-(KW * Real.log (asmP K K' β ν y ξm))) ≤ x →
      s₁.f x ^ 2 ≤ (2 * (1 + KW * Real.log (asmP K K' β ν y ξm)) / ν) * Pr.E x)
    (hs₂K : s₂.K ≤ asmP K K' β ν y ξm ^ (-(14 : ℝ)))
    (hW : ∀ w : ℂ, ‖w‖ = a / 32 → KummerFrame.wronskian a (w / (2 * (a : ℂ))) 1 ≠ 0)
    (hker : ∀ w : ℂ, ‖w‖ = a / 32 → ∀ x ∈ Icc (3 / 4 : ℝ) (5 / 4), ∀ y : ℝ, 0 ≤ y →
      (y ≤ 1 / 2 → ‖KummerFrame.frameKernel a ν Pr.μ w x y‖ ≤ Cker * a ^ 4) ∧
      (1 / 2 ≤ y → y ≤ x → ‖KummerFrame.frameKernel a ν Pr.μ w x y‖ ≤ Cker) ∧
      (x ≤ y → ‖KummerFrame.frameKernel a ν Pr.μ w x y‖ ≤
        Cker * a * (1 + y) ^ 3 * Real.exp (-(a * (y ^ 2 - x ^ 2) / 2))))
    (b : ℂ) (hb1 : 4 ≤ ‖b‖ * kumG (a / 2)) (hb2 : ‖b‖ * kumG (a / 2) ≤ a ^ 2 / (1 - ν)) :
    let Ps := asmP K K' β ν y ξm
    let ZW := KW * Real.log Ps
    let z := 2 * (a : ℂ) * b
    let cE := cEConst KN C₁ Cf0
    let cLΦc := cLΦcConst KW C₁
    let cLKc := cLKcConst KN KW C₁ Cker Cf0
    let cτ := cTauConst KN C₁ Cg
    let K_loc := pocketKLoc ν KN C₁ Cg cτ cMConst cLΦc cLKc
    let K_D := pocketKD ν KN C₁ cτ cMConst cE
    (BasisTrace.IsHS (hermiteBasis ha)
        (((Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z)).comp
          ((Pr.Sr (ν := ν) (by linarith)).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))) ∧
      BasisTrace.hsNorm (hermiteBasis ha)
        (((Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z)).comp
          ((Pr.Sr (ν := ν) (by linarith)).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))) ≤
        Real.sqrt (cE * (a + 1) ^ 3)) ∧
    (Summable (fun n => formNormSq ha (Φ z (((Pr.Sr (ν := ν) (by linarith)).op :
          Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (hermiteBasis ha n)))) ∧
      ∑' n, formNormSq ha (Φ z (((Pr.Sr (ν := ν) (by linarith)).op :
          Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (hermiteBasis ha n))) ≤
        2 * (cE * (a + 1) ^ 3)) ∧
    (∀ h : Lp ℂ 2 (ouMeasure a), Φ z ((Pr.Sr (ν := ν) (by linarith)).op h) ∈ formDomain ha ∧
      formNormSq ha (Φ z ((Pr.Sr (ν := ν) (by linarith)).op h)) ≤ 2 * (cE * (a + 1) ^ 3) * ‖h‖ ^ 2) ∧
    (∀ h : Lp ℂ 2 (ouMeasure a), ∀ η' ∈ Icc (-ZW) ZW,
      ‖ouRep ha (Φ z ((Pr.Sr (ν := ν) (by linarith)).op h)) (xof Ps innerC0 η')‖ ≤
        cLΦc * (a + 1) ^ 2 * ‖h‖) ∧
    (∀ h : Lp ℂ 2 (ouMeasure a), ∀ η' ∈ Icc (-ZW) ZW,
      ‖ouRep ha (Γ z ((Pr.Sr (ν := ν) (by linarith)).op h -
        Pr.ME.op (Φ z ((Pr.Sr (ν := ν) (by linarith)).op h)))) (xof Ps innerC0 η')‖ ≤
        cLKc * (a + 1) ^ 7 * ‖h‖) ∧
    (z ∈ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
        (Pr.Rm (ν := ν) (by linarith))) →
      IsUnit (1 - schurOp (Pr.Sr (ν := ν) (by linarith)) Pr.ME (Γ z) (Φ z)) →
      ‖Ring.inverse (1 - schurOp (Pr.Sr (ν := ν) (by linarith)) Pr.ME (Γ z) (Φ z))‖ ≤
        (3 / 2 + 4 * thrT * thrM) ^ 2 * (a ^ 3 / 2 + 4 * thrM) →
      ∀ (g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)), ∀ η' ∈ Icc (-ZW) ZW,
        (R z g).1 ∈ formDomain ha ∧ (R z g).2 ∈ formDomain ha ∧
        ‖ouRep ha (R z g).1 (xof Ps innerC0 η')‖ ≤ K_loc * (a + 1) ^ 20 / ‖z‖ * ‖g‖ ∧
        ‖ouRep ha (R z g).2 (xof Ps innerC0 η')‖ ≤ K_loc * (a + 1) ^ 20 / ‖z‖ * ‖g‖ ∧
        formNormSq ha (R z g).1 ≤ (K_D * (a + 1) ^ 15 / ‖z‖) ^ 2 * ‖g‖ ^ 2 ∧
        formNormSq ha (R z g).2 ≤ (K_D * (a + 1) ^ 15 / ‖z‖) ^ 2 * ‖g‖ ^ 2) := by
  intro Ps ZW z cE cLΦc cLKc cτ K_loc K_D
  have hν0 : 0 < ν := by linarith only [hν1]
  have h1ν : 0 < 1 - ν := by linarith only [hν2]
  have ha800 : 800 ≤ a := by linarith only [ha1200]
  have ha1 : 1 ≤ a := by linarith only [ha800]
  have ha64 : 64 ≤ a := by linarith only [ha800]
  have ha400 : 400 ≤ a := by linarith only [ha800]
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans hC₁
  have hP1 : 1 ≤ Ps := hwin.2.2.2.2.2.2.2.2.1
  have hKW0 : 0 ≤ KW := by linarith only [hKN0, hKW_ge]
  set Z96 := (KN + 96) * Real.log Ps with hZ96d
  have hZ96_le_ZW : Z96 ≤ ZW := by
    show (KN + 96) * Real.log Ps ≤ KW * Real.log Ps
    exact mul_le_mul_of_nonneg_right (by linarith only [hKW_ge]) (by linarith only [hlog1])
  have hwide96 : a ^ 2 * (Z96 + |innerC0|) ≤ Ps := by
    refine le_trans ?_ hwideW
    exact mul_le_mul_of_nonneg_left (by linarith only [hZ96_le_ZW]) (sq_nonneg a)
  -- Columns from `pocket_column_at_hs` and `pocket_column_at`
  have hHS_b := pocket_column_at_hs hν1 hν2 ha Pr hPE hPμ0 hPμ1 hPF hPEc hPFc hPstar0 HΦ hCf00
    hzΦ hΦadj hout hsc hmax Fa hPs0 ha64 hPstar hrel hhot hc0 htail hcold hKN0 hlog1 hwin hwide96
    hfin ha3 hPup hμE ha400 hkum b hb1 hb2
  obtain ⟨hκ_b, hm₁_b⟩ := pocket_column_at hν1 hν2 ha Pr hPE hPμ0 hPμ1 hPF hPEc hPFc hPstar0 HΦ
    hCf00 hzΦ hΦadj hout hsc hmax Fa hPs0 ha64 hPstar hrel hhot hc0 htail hcold hKN0 hlog1 hwin
    hwide96 hfin ha3 hPup hμE ha400 hkum b hb1 hb2
  -- Geometry of `z = 2 a b`
  have hbsmall : ‖b‖ ≤ 1 / 8064 := (hout b hb1 hb2).1
  have hzlow : a ^ 2 / Ps ≤ ‖z‖ := (hsc b hb1).1
  have hz_norm : ‖z‖ = 2 * a * ‖b‖ := scaled_norm ha.le b
  have hzs32 : ‖z‖ ≤ a / 32 := by
    rw [hz_norm]
    have := mul_le_mul_of_nonneg_left hbsmall (show 0 ≤ 2 * a by positivity)
    linarith only [this, ha]
  have hzs16 : ‖z‖ ≤ a / 16 := by linarith only [hzs32, ha]
  have hzre : -(a / 16) ≤ z.re := by
    have h1 := (abs_le.mp (Complex.abs_re_le_norm z)).1
    linarith only [h1, hzs16]
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hzlow
  have hz0 : z ≠ 0 := norm_pos_iff.mp hzpos
  have hzΓ : z ∈ nonEig (ouGenLin ha) := mem_nonEig_ouGenLin ha (by linarith only [hzre, ha]) hz0
  have hzΦ' : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) := hzΦ z hzre hz0
  -- Kummer scale `Ps ≤ 7 a kumG (a/2)` -> `μ Ps ≤ 28 a`, `Ps ‖z‖ ≤ 14 a⁴ / (1 - ν)`
  have hPs8 : Ps ≤ 8 * Real.sqrt a * Real.exp (a / 2) := by
    obtain ⟨-, hPhi⟩ := Pstar_bounds ha1; linarith only [hPup, hPhi]
  have hPk := P_le_kumG_half ha400 hPs8
  have hPt : Ps * ‖z‖ ≤ 14 * a ^ 4 / (1 - ν) := by
    rw [hz_norm]; exact Ps_t_le ha hν2 (norm_nonneg b) hb2 hPk hPs0.le
  have hμP : Pr.μ * Ps ≤ 28 * a := by
    calc Pr.μ * Ps ≤ Pr.μ * (7 * a * kumG (a / 2)) := mul_le_mul_of_nonneg_left hPk hPμ0
      _ = 7 * a * (Pr.μ * kumG (a / 2)) := by ring
      _ ≤ 7 * a * 4 := mul_le_mul_of_nonneg_left hμE (by positivity)
      _ = 28 * a := by ring
  -- `Pr.E x ≤ ν * Ps ^ 2`
  have hE_all : ∀ x, Pr.E x ≤ ν * Ps ^ 2 := by
    intro x
    rw [hPE]
    show Real.exp (asmW K K' β ν y (max x 0)) ≤ ν * Ps ^ 2
    have h1 : Real.exp (asmW K K' β ν y (max x 0)) ≤ Real.exp (asmW K K' β ν y ξm) :=
      Real.exp_le_exp.mpr (hmax (max x 0) (le_max_right x 0))
    have h2 : Ps ^ 2 = 2 * Real.exp (asmW K K' β ν y ξm) / ν :=
      Real.sq_sqrt (by positivity)
    have h3 : ν * Ps ^ 2 = 2 * Real.exp (asmW K K' β ν y ξm) := by rw [h2]; field_simp
    linarith only [h1, h3, Real.exp_pos (asmW K K' β ν y ξm)]
  -- `hΦform`: `formNormSq (Φ z u) ≤ (8 C₁² + 260 (1+C₁)²) * Ps² * ‖u‖²`
  have hk0 : 0 < β * ν := by positivity
  have hn₀ := norm_sub_const_le ha _ hFd hk0.le hη0 hcl1
  have hd₀ : formNormSq ha (Fd : Lp ℂ 2 (ouMeasure a)) ≤ (β * ν * η) ^ 2 := by
    rw [hFform]; exact hcl2
  have hnF := norm_F_lower ha _ hk0.le hn₀ hη
  have hC₀ : 0 < hermC a 0 := hermC_pos ha 0
  have hEφ := family_mass_E Pr hν0 hPE hPF hm
  have hDP : ∀ u, ‖frameD ha ν Pr.μ (commonProj hvec (Fd : Lp ℂ 2 (ouMeasure a)) u)‖ ≤
      40 * C₁ * ‖z‖ * ‖u‖ := by
    intro u
    have h1 := frameD_commonProj_le H (E := Pr.E) (fun x => by rw [← hVm]; rfl) hFd u
    rw [hEφ, abs_of_nonneg (by positivity)] at h1
    have h3 : ‖commonProj hvec (Fd : Lp ℂ 2 (ouMeasure a))‖ /
          ‖(Fd : Lp ℂ 2 (ouMeasure a))‖ ≤ C₁ / ‖(Fd : Lp ℂ 2 (ouMeasure a))‖ :=
      div_le_div_of_nonneg_right hC₁ (norm_nonneg _)
    have h4 := delta_t_le ha1 hν0 hβ0 hC₀ hnF hPβ hPs0 hzlow hC₁0
    have hX : 0 ≤ ν * (2 * a * hermC a 0 ^ 2) / hermC a 0 := by positivity
    exact h1.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right h3 hX).trans h4) (norm_nonneg u))
  have hη_le1 : η ≤ 1 := hη.trans (by linarith only [hermC0_le_two ha1])
  have hΦform : ∀ u, Φ z u ∈ formDomain ha ∧
      formNormSq ha (Φ z u) ≤ (8 * C₁ ^ 2 + 260 * (1 + C₁) ^ 2) * Ps ^ 2 * ‖u‖ ^ 2 := by
    intro u
    have hsc_u := scalar_local_and_form_bounds Pr ha ha1 hν1 hν2.le hPμ0 (by linarith only [hPμ1, ha1])
      HΓ HΦ H hVm hzΓ hzΦ' hz0 hzre hzs16 hC₁ hβ0 hη0 hη hn₀ hd₀ (by positivity) hDP le_rfl u
    refine ⟨hsc_u.1, hsc_u.2.1.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))⟩
    have hinv_z : 1 / ‖z‖ ^ 2 ≤ Ps ^ 2 / a ^ 4 := by
      have h1 : 1 / ‖z‖ ≤ Ps / a ^ 2 := by
        rw [div_le_div_iff₀ hzpos (sq_pos_of_pos ha)]
        have := (div_le_iff₀ hPs0).mp hzlow; linarith only [this]
      calc 1 / ‖z‖ ^ 2 = (1 / ‖z‖) ^ 2 := by ring
        _ ≤ (Ps / a ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = Ps ^ 2 / a ^ 4 := by ring
    have ha3_ge1 : 1 ≤ a ^ 3 := one_le_pow₀ ha1
    have hη2 : η ^ 2 ≤ 1 := by nlinarith only [hη0, hη_le1]
    have t1 : 8 * C₁ ^ 2 * a * η ^ 2 / ‖z‖ ^ 2 ≤ 8 * C₁ ^ 2 * Ps ^ 2 := by
      calc 8 * C₁ ^ 2 * a * η ^ 2 / ‖z‖ ^ 2
          = (8 * C₁ ^ 2 * a * η ^ 2) * (1 / ‖z‖ ^ 2) := by ring
        _ ≤ (8 * C₁ ^ 2 * a * 1) * (Ps ^ 2 / a ^ 4) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hη2 (by positivity)) hinv_z
              (by positivity) (by positivity)
        _ = 8 * C₁ ^ 2 * Ps ^ 2 / a ^ 3 := by field_simp
        _ ≤ 8 * C₁ ^ 2 * Ps ^ 2 / 1 := div_le_div_of_nonneg_left (by positivity) one_pos ha3_ge1
        _ = 8 * C₁ ^ 2 * Ps ^ 2 := div_one _
    have t2 : 260 * (1 + C₁) ^ 2 / a ≤ 260 * (1 + C₁) ^ 2 * Ps ^ 2 := by
      have h1 : 260 * (1 + C₁) ^ 2 / a ≤ 260 * (1 + C₁) ^ 2 := div_le_self (by positivity) ha1
      have h2 : 1 ≤ Ps ^ 2 := one_le_pow₀ hP1
      nlinarith only [h1, h2, sq_nonneg (1 + C₁)]
    linarith only [t1, t2]
  -- Total reaction & tail mass
  obtain ⟨hSi, hS⟩ := family_rint Fa Pr hν0 hPF hPFb hPstar0 hPs0 hP1 hPstar hKN0 hlog1 hc0 htail
  have hRtot : ∫ x in Ioi 0, (Pr.Sr hν0).f x ^ 2 ≤ (1 + 800 * Z96) * Ps := by
    refine hS.trans ?_
    nlinarith only [hP1]
  have hFR : ∀ x, 0 < x → Pr.F x = asmR K K' β ν y x := by
    intro x hx0; rw [hPF]; unfold profE asmR; rw [max_eq_left hx0.le]
  have hKN_Z96 : KN * Real.log Ps ≤ Z96 := by
    show KN * Real.log Ps ≤ (KN + 96) * Real.log Ps; nlinarith only [hlog1]
  obtain ⟨-, hT96⟩ := family_tail_mass_pow (k := 20) Fa hPs0 hKN_Z96 (by positivity) hc0 htail hFR
  have hRtail : ∫ x in Ioi 0 ∩ tailSet Ps innerC0 Z96, (Pr.Sr hν0).f x ^ 2 ≤ 1 / Ps ^ 20 := by
    have hSf : (fun x => (Pr.Sr hν0).f x ^ 2) = fun x => ν⁻¹ * Pr.F x := by
      funext x; exact Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 x))
    rw [hSf]; exact hT96
  -- Adjoint point-kernel diagonal bound `Cglob = C_pt * Ps`
  set C_pt := 16 + 27 * C₁ + 288 * (1 + C₁)
  have hΦeq := fuel_resolvent_eq H Pr.Vm hVm HΦ hzΦ' hz0 hzre
  have hr_id : ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure a)) -
      commonProj hvec (Fd : Lp ℂ 2 (ouMeasure a))‖ ≤ 1 + C₁ :=
    (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le hC₁)
  have hcol : ∀ t, 0 ≤ t → ∃ j : Lp ℂ 2 (ouMeasure a), j ∈ formDomain ha ∧
      (∀ g : Lp ℂ 2 (ouMeasure a), conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) t =
        inner ℂ j g) ∧ ‖conjRep ha j t‖ ≤ C_pt * Ps := by
    intro t ht
    obtain ⟨j, hjf, hjg, hpt⟩ := H.fuel_point_kernel hz0 hzre ht
    obtain ⟨A, B, D₁, D₂, hA0, hB0, hD₁0, hD₂0, hA, hB, hD₁, hD₂, hbound⟩ := hpt t ht
    refine ⟨j, hjf, fun g => by rw [hΦeq]; exact hjg g, hbound.trans ?_⟩
    have hD₁' : D₁ ^ 4 ≤ 5 * a * C₁ ^ 4 / ‖z‖ ^ 4 :=
      hD₁.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hC₁ 4) (by positivity))
        (by positivity))
    have hD₂' : D₂ ^ 4 ≤ 116352 * (1 + C₁) ^ 4 / (a + ‖z‖) ^ 3 :=
      hD₂.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hr_id 4) (by norm_num))
        (by positivity))
    exact fuel_point_pocket_arith ha1 hP1 hC₁0 hzlow hzs16 hA0 hB0 hD₁0 hD₂0 hA hB hD₁' hD₂'
  -- Global fuel row bound `Crow` on `Icc (-(ZW + 1)) (ZW + 1)`
  set Crow := (2 * C₁ + 19 * (1 + C₁)) * (1 / Real.sqrt (Real.sqrt (a ^ 3)) +
    Real.sqrt (Real.sqrt a) / ‖z‖)
  have hCrow_le : Crow ≤ (2 * C₁ + 19 * (1 + C₁)) * (1 + Ps) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h1 : 1 / Real.sqrt (Real.sqrt (a ^ 3)) ≤ 1 := by
      have ha3_1 : 1 ≤ a ^ 3 := one_le_pow₀ ha1
      have hs1 : 1 ≤ Real.sqrt (a ^ 3) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ha3_1
      have hs2 : 1 ≤ Real.sqrt (Real.sqrt (a ^ 3)) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hs1
      exact (div_le_one (by linarith only [hs2])).mpr hs2
    have h2 : Real.sqrt (Real.sqrt a) / ‖z‖ ≤ Ps := by
      have hss_a : Real.sqrt (Real.sqrt a) ≤ a ^ 2 := by
        have hsa : Real.sqrt a ≤ a := by
          calc Real.sqrt a ≤ Real.sqrt (a ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [ha1])
            _ = a := Real.sqrt_sq ha.le
        have hssa : Real.sqrt (Real.sqrt a) ≤ Real.sqrt a :=
          Real.sqrt_le_sqrt hsa
        nlinarith only [hssa, hsa, ha1]
      rw [div_le_iff₀ hzpos]
      have hzP : a ^ 2 ≤ ‖z‖ * Ps := (div_le_iff₀ hPs0).mp hzlow
      nlinarith only [hss_a, hzP]
    linarith only [h1, h2]
  have hxcW_lo : 1 / 2 ≤ xof Ps innerC0 (-(ZW + 1)) := by
    unfold xof
    have h1 : -(1 / 2 : ℝ) ≤ (-(ZW + 1) - innerC0) / Ps := by
      rw [le_div_iff₀ hPs0]; linarith only [hZW_loc, le_abs_self innerC0, hPs0]
    linarith only [h1]
  have hrow : ∀ g : Lp ℂ 2 (ouMeasure a), ∀ η' ∈ Icc (-(ZW + 1)) (ZW + 1),
      ‖conjRep ha (Φ z g) (xof Ps innerC0 η')‖ ≤ Crow * ‖g‖ := by
    intro g η' hη'
    have hx0 : 0 ≤ xof Ps innerC0 η' := by
      have h1 : xof Ps innerC0 (-(ZW + 1)) ≤ xof Ps innerC0 η' := by
        unfold xof
        have := div_le_div_of_nonneg_right
          (show -(ZW + 1) - innerC0 ≤ η' - innerC0 by linarith only [hη'.1]) hPs0.le
        linarith only [this]
      linarith only [hxcW_lo, h1]
    obtain ⟨k₁, k₂, hk₁, hk₂, hkg⟩ := H.fuel_kernel_row hz0 hzre hx0
    have hf := fuel_row_arith ha hzpos hC₁0 (by linarith only [hC₁0] : (0 : ℝ) ≤ 1 + C₁)
      (norm_nonneg k₁) (norm_nonneg k₂)
      (hk₁.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hC₁ 4) (by positivity))
        (by positivity)))
      (hk₂.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hr_id 4) (by norm_num))
        (by positivity)))
    have e : conjRep ha (Φ z g) (xof Ps innerC0 η') = inner ℂ (k₁ + k₂) g := by
      rw [hΦeq, add_apply, smul_apply]; exact hkg g
    rw [e]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ((norm_add_le k₁ k₂).trans hf)
      (norm_nonneg g))
  -- Free cold data at `x(-(Z96 + 1))` and `x(-(ZW + 1))` and pocket Kummer at `x(-(ZW + 1))`
  have hcutW : |xof Ps innerC0 (-(ZW + 1)) - 1| ≤ 1 / a ^ 2 := by
    have h1 := one_sub_xof_le (c₀ := innerC0) (Z := ZW + 1) hPs0
    have h2 : |ZW + 1 + innerC0| ≤ ZW + 1 + |innerC0| :=
      (abs_add_le _ _).trans (by rw [abs_of_nonneg (by positivity)])
    have h3 : (ZW + 1 + |innerC0|) / Ps ≤ 1 / a ^ 2 := by
      rw [div_le_div_iff₀ hPs0 (sq_pos_of_pos ha)]; linarith only [hwideW]
    exact h1.trans ((div_le_div_of_nonneg_right h2 hPs0.le).trans h3)
  have hcut96 : |xof Ps innerC0 (-(Z96 + 1)) - 1| ≤ 1 / a ^ 2 := by
    have h1 := one_sub_xof_le (c₀ := innerC0) (Z := Z96 + 1) hPs0
    have hZ96_0 : 0 ≤ Z96 := by positivity
    have h2 : |Z96 + 1 + innerC0| ≤ ZW + 1 + |innerC0| :=
      (abs_add_le _ _).trans (by rw [abs_of_nonneg (by positivity)]; linarith only [hZ96_le_ZW])
    have h3 : (ZW + 1 + |innerC0|) / Ps ≤ 1 / a ^ 2 := by
      rw [div_le_div_iff₀ hPs0 (sq_pos_of_pos ha)]; linarith only [hwideW]
    exact h1.trans ((div_le_div_of_nonneg_right h2 hPs0.le).trans h3)
  have hV96 := (hout b hb1 hb2).2.1 _ hcut96
  have hVW := (hout b hb1 hb2).2.1 _ hcutW
  have hzb_eq : (2 * (a : ℂ) * b - (a : ℂ) - (Pr.μ : ℂ)) = z - (Pr.μ : ℂ) - (a : ℂ) := by
    dsimp only [z]; ring
  have hser96 : serSol ν a 0 (z - (Pr.μ : ℂ) - (a : ℂ)) (xof Ps innerC0 (-(Z96 + 1))) ≠ 0 := by
    rw [← hzb_eq]; exact hV96.1
  have hev96 : ‖serSol1 ν a 0 (z - (Pr.μ : ℂ) - (a : ℂ)) (xof Ps innerC0 (-(Z96 + 1))) /
      serSol ν a 0 (z - (Pr.μ : ℂ) - (a : ℂ)) (xof Ps innerC0 (-(Z96 + 1)))‖ ≤ 8 := by
    rw [← hzb_eq]; exact hV96.2.2
  have hserW : serSol ν a 0 (z - (Pr.μ : ℂ) - (a : ℂ)) (xof Ps innerC0 (-(ZW + 1))) ≠ 0 := by
    rw [← hzb_eq]; exact hVW.1
  have hevW : ‖serSol1 ν a 0 (z - (Pr.μ : ℂ) - (a : ℂ)) (xof Ps innerC0 (-(ZW + 1))) /
      serSol ν a 0 (z - (Pr.μ : ℂ) - (a : ℂ)) (xof Ps innerC0 (-(ZW + 1)))‖ ≤ 8 := by
    rw [← hzb_eq]; exact hVW.2.2
  -- Pocket Kummer smallness at `s = a * xc^2 / (2 ν)`
  set xcW := xof Ps innerC0 (-(ZW + 1))
  have hxcW_le1 : xcW ≤ 1 := by
    simp only [xcW, xof]
    have hc0 := innerC0_bounds
    have h1800 : 1800 * Real.log Ps ≤ ZW :=
      mul_le_mul_of_nonneg_right (by linarith only [hKN0, hKW_ge]) (by linarith only [hlog1])
    have h1 : (-(ZW + 1) - innerC0) / Ps ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith only [hc0.1, h1800, hlog1]) hPs0.le
    linarith only [h1]
  have hs_hi : a * xcW ^ 2 / (2 * ν) ≤ a / (2 * ν) := by
    have hsq : xcW ^ 2 ≤ 1 := by nlinarith only [hxcW_lo, hxcW_le1]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq ha.le |>.trans (by rw [mul_one]))
      (by positivity)
  have hs_lo : a / (2 * ν) - 2 / a ≤ a * xcW ^ 2 / (2 * ν) := by
    have hdiff : 1 - xcW ^ 2 ≤ 2 / a ^ 2 := by
      have h1 : 1 - xcW ≤ 1 / a ^ 2 := (abs_le.mp hcutW).1 |> fun h => by linarith only [h]
      have h2 : 1 + xcW ≤ 2 := by linarith only [hxcW_le1]
      have h3 : 1 - xcW ^ 2 = (1 - xcW) * (1 + xcW) := by ring
      rw [h3]
      exact mul_le_mul h1 h2 (by linarith only [hxcW_lo]) (by positivity) |>.trans (by ring_nf; rfl)
    have h4 : a / (2 * ν) * (1 - xcW ^ 2) ≤ 2 / a := by
      have h2ν : 1 ≤ 2 * ν := by linarith only [hν1]
      have h5 : a / (2 * ν) ≤ a := div_le_self ha.le h2ν
      calc a / (2 * ν) * (1 - xcW ^ 2) ≤ a * (2 / a ^ 2) :=
            mul_le_mul h5 hdiff (by nlinarith only [hxcW_lo, hxcW_le1]) ha.le
        _ = 2 / a := by field_simp
    have h6 : a / (2 * ν) - a * xcW ^ 2 / (2 * ν) = a / (2 * ν) * (1 - xcW ^ 2) := by ring
    linarith only [h4, h6]
  obtain ⟨hzL, hbk, hwk, hBk, hsXk, hs3k, -⟩ :=
    hkum Pr.μ hPμ0 hμE b hb1 hb2 (a * xcW ^ 2 / (2 * ν)) hs_lo hs_hi
  -- Cold & hot hypotheses for `pocket_columns_local_at`
  have hZW23 : 23 ≤ ZW := by
    have : 1800 ≤ KW := by linarith only [hKN0, hKW_ge]
    nlinarith only [this, hlog1]
  have hZ96_23 : 23 ≤ Z96 := by
    have : 96 ≤ KN + 96 := by linarith only [hKN0]
    nlinarith only [this, hlog1]
  have hZW_loc' : ZW + 1 + |innerC0| ≤ Ps / 100 := hZW_loc
  have hhot' : ∀ η' ∈ Icc 0 Ps, 1 / 9 ≤ Pr.E (xof Ps innerC0 η') / (ν * Ps ^ 2) := by
    intro η' hη'
    have hc0 := innerC0_bounds
    have hx : 0 ≤ xof Ps innerC0 η' := by
      unfold xof
      have h1 : -(1 : ℝ) ≤ (η' - innerC0) / Ps := by
        rw [le_div_iff₀ hPs0]; linarith only [hη'.1, hc0.2, hZW_loc', le_abs_self innerC0, hPs0, hZW23]
      linarith only [h1]
    rw [hPE, profE_xof hx]; exact hhot η' hη'
  have hcold_all : ∀ Z : ℝ, KN * Real.log Ps ≤ Z →
      ∀ x ∈ Icc 0 (xof Ps innerC0 (-Z)), Pr.E x ≤ Ps ^ (-(126 : ℝ)) := by
    intro Z hZ x hx
    rw [hPE]; unfold profE; rw [max_eq_left hx.1]
    have h1 := hcold x ⟨hx.1, hx.2.trans (by
      unfold xof
      have := div_le_div_of_nonneg_right (show -Z - innerC0 ≤ -(KN * Real.log Ps) - innerC0 by
        linarith only [hZ]) hPs0.le
      linarith only [this])⟩
    simpa [show (-(12 * 8 + 30 : ℝ)) = -(126 : ℝ) by norm_num] using h1
  have hεA : Ps ^ (-(126 : ℝ)) * Real.exp (8 + 6 * a) * (1 + 8 + 2 * a) ≤ 1 / 4 :=
    cold_eps_arith_126 ha.le hPs0 ha3 hlog1
  have hεW_exp : Ps ^ (-(126 : ℝ)) ≤ Real.exp (-(42 * a)) := by
    rw [Real.rpow_def_of_pos hPs0]; apply Real.exp_le_exp.mpr; linarith only [ha3]
  have hZWP : ZW + 3 + |innerC0| ≤ Ps / 2 := by
    linarith only [hZW_loc', hZW23, hPs0, abs_nonneg innerC0]
  have hZ96P : Z96 + 3 + |innerC0| ≤ Ps / 2 := by linarith only [hZWP, hZ96_le_ZW]
  have haZW : 2 * a * (ZW + 1) ≤ Ps := by nlinarith only [hPbigW, hZW23, ha800]
  have haZ96 : 2 * a * (Z96 + 1) ≤ Ps := by nlinarith only [haZW, hZ96_le_ZW, ha]
  have haZW_wide : a * (ZW + 1 + |innerC0|) ≤ Ps := by
    have h1 : a ≤ a ^ 2 := by nlinarith only [ha1]
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans hwideW
  have hPbig96 : 3000 * (Z96 + 1) * (2 * 8 + 7 * a + 2) ≤ Ps := by
    refine le_trans ?_ hPbigW
    have h1 : Z96 + 1 ≤ ZW + 1 := by linarith only [hZ96_le_ZW]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by positivity)
  have hPstar_lo : Real.sqrt a * Real.exp (a / 2) ≤ 2 * Ps := (Pstar_bounds ha1).1.trans hPstar
  have hΦnorm : ‖Φ z‖ ≤ Ps := hΦP z hzΦ' hz0 hzre hzlow
  -- Invoke `pocket_columns_local_at`
  have hcols := pocket_columns_local_at Pr ha ha800 hν1 hν2.le hPμ0 hPμ1 hPEc HΓ HΦ hzΓ hzΦ'
    hz0 hzre hzs32 hzlow hμP hP1 hE_all hΦnorm (by positivity) hΦform
    hZ96_23 hZ96P haZ96 hhot' (Real.rpow_nonneg hPs0.le _) (hcold_all Z96 hKN_Z96)
    hser96 hev96 hεA hPbig96 (by positivity) hcol
    (by have := Crho_nonneg; positivity) (by have := Crho_nonneg; positivity)
    hHS_b hm₁_b (by positivity) (by positivity) hSi hRtot hRtail
    hZW23 hZWP haZW haZW_wide hPstar_lo hZW_loc (Real.rpow_nonneg hPs0.le _)
    (hcold_all ZW (hKN_Z96.trans hZ96_le_ZW)) hεW_exp hserW hevW hεA hPbigW
    (by positivity) hrow hzL hbk hwk hBk hsXk hs3k s₁ s₂ hSsplit (by positivity) hs₁0 hs₁E hs₂K
    (by norm_num; linarith only [ha1200]) (by norm_num; linarith only [ha1200]) hCker0 hW hker
  -- Collapse column constants via `pocket_columns_poly_simplify`
  have hZ96_a : Z96 ≤ (KN + 96) * a := mul_le_mul_of_nonneg_left hlogPa (by linarith only [hKN0])
  have hZ96_A : Z96 ≤ (KN + 96) * (a + 1) := hZ96_a.trans (by nlinarith only [hKN0])
  have hZW_A : ZW + 1 ≤ (KW + 1) * (a + 1) := by
    have h1 : ZW ≤ KW * a := mul_le_mul_of_nonneg_left hlogPa hKW0
    nlinarith only [h1, hKW0, ha1]
  have hNcol_le : 7 * (6 * (1 + Z96) * Real.sqrt Crho + 1) + Cf0 ≤ cNcolConst KN Cf0 * (a + 1) := by
    unfold cNcolConst
    have hX : 6 * (1 + Z96) * Real.sqrt Crho + 1 ≤
        (6 * (1 + (KN + 96)) * Real.sqrt Crho + 1) * (a + 1) := by
      have h1 : 1 + Z96 ≤ (1 + (KN + 96)) * (a + 1) := by nlinarith only [hZ96_a, hKN0, ha1]
      have h2 : 6 * (1 + Z96) * Real.sqrt Crho ≤ 6 * ((1 + (KN + 96)) * (a + 1)) * Real.sqrt Crho :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (Real.sqrt_nonneg _)
      nlinarith only [h2, ha1]
    have hCf : Cf0 ≤ Cf0 * (a + 1) := le_mul_of_one_le_right hCf00 (by linarith only [ha1])
    linarith only [hX, hCf]
  have hM1_le : 221 * (6 * (1 + Z96) * Real.sqrt Crho + 1) * (a + 1) ^ 4 + Cf0 ≤
      cM1Const KN Cf0 * (a + 1) ^ 5 := by
    unfold cM1Const
    have hX : 6 * (1 + Z96) * Real.sqrt Crho + 1 ≤
        (6 * (1 + (KN + 96)) * Real.sqrt Crho + 1) * (a + 1) := by
      have h1 : 1 + Z96 ≤ (1 + (KN + 96)) * (a + 1) := by nlinarith only [hZ96_a, hKN0, ha1]
      have h2 : 6 * (1 + Z96) * Real.sqrt Crho ≤ 6 * ((1 + (KN + 96)) * (a + 1)) * Real.sqrt Crho :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (Real.sqrt_nonneg _)
      nlinarith only [h2, ha1]
    have hCf : Cf0 ≤ Cf0 * (a + 1) ^ 5 :=
      le_mul_of_one_le_right hCf00 (one_le_pow₀ (by linarith only [ha1]))
    have hprod : 221 * (6 * (1 + Z96) * Real.sqrt Crho + 1) * (a + 1) ^ 4 ≤
        221 * (6 * (1 + (KN + 96)) * Real.sqrt Crho + 1) * (a + 1) ^ 5 := by
      calc 221 * (6 * (1 + Z96) * Real.sqrt Crho + 1) * (a + 1) ^ 4
          ≤ 221 * ((6 * (1 + (KN + 96)) * Real.sqrt Crho + 1) * (a + 1)) * (a + 1) ^ 4 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX (by norm_num)) (by positivity)
        _ = 221 * (6 * (1 + (KN + 96)) * Real.sqrt Crho + 1) * (a + 1) ^ 5 := by ring
    linarith only [hprod, hCf]
  have hCglob_tail : (C_pt * Ps) * (1 / Ps ^ 20) ≤ C_pt := by
    have h1 : Ps * (1 / Ps ^ 20) ≤ 1 := by
      have h2 : Ps ≤ Ps ^ 20 := le_self_pow₀ hP1 (by norm_num)
      rw [mul_one_div, div_le_one (pow_pos hPs0 20)]; exact h2
    calc (C_pt * Ps) * (1 / Ps ^ 20) = C_pt * (Ps * (1 / Ps ^ 20)) := by ring
      _ ≤ C_pt * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = C_pt := mul_one _
  have hΛ_le : 2 * (1 + ZW) / ν ≤ 4 * (ZW + 1) := by
    rw [div_le_iff₀ hν0]; nlinarith only [hν1, hZW23]
  have hRtot_le : 1 + 800 * Z96 ≤ (1 + 800 * (KN + 96)) * (a + 1) := by
    nlinarith only [hZ96_A, ha1]
  obtain ⟨hEtot_le, hLΦc_le, hLKc_le⟩ := pocket_columns_poly_simplify ha1 hν1 hν2.le hP1
    hPμ0 hPμ1 hzs32 hKN0.le hKW0 hC₁0 hCker0 (cNcolConst_nonneg hKN0.le hCf00)
    (cM1Const_nonneg hKN0.le hCf00) (by positivity) hZ96_A (by linarith only [hZW23]) hZW_A
    (by positivity) hΛ_le (by positivity) hCrow_le hCglob_tail (by positivity) hRtot_le
    (by have := Crho_nonneg; positivity) hNcol_le (by have := Crho_nonneg; positivity) hM1_le
    (by positivity) le_rfl
  obtain ⟨hSE_HS, hD_sum, hΦc_form, hloc_Sr, hloc_K⟩ := hcols
  have hSE_fin : BasisTrace.IsHS (hermiteBasis ha)
        (((Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z)).comp
          ((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))) ∧
      BasisTrace.hsNorm (hermiteBasis ha)
        (((Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z)).comp
          ((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))) ≤
        Real.sqrt (cE * (a + 1) ^ 3) :=
    ⟨hSE_HS.1, hSE_HS.2.trans (Real.sqrt_le_sqrt hEtot_le)⟩
  have hD_fin : Summable (fun n => formNormSq ha (Φ z ((Pr.Sr hν0).op (hermiteBasis ha n)))) ∧
      ∑' n, formNormSq ha (Φ z ((Pr.Sr hν0).op (hermiteBasis ha n))) ≤ 2 * (cE * (a + 1) ^ 3) :=
    ⟨hD_sum.1, hD_sum.2.trans (mul_le_mul_of_nonneg_left hEtot_le (by norm_num))⟩
  have hΦcf_fin : ∀ h : Lp ℂ 2 (ouMeasure a), Φ z ((Pr.Sr hν0).op h) ∈ formDomain ha ∧
      formNormSq ha (Φ z ((Pr.Sr hν0).op h)) ≤ 2 * (cE * (a + 1) ^ 3) * ‖h‖ ^ 2 := fun h =>
    ⟨(hΦc_form h).1, (hΦc_form h).2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEtot_le (by norm_num)) (sq_nonneg _))⟩
  have hΦcl_fin : ∀ h : Lp ℂ 2 (ouMeasure a), ∀ η' ∈ Icc (-ZW) ZW,
      ‖ouRep ha (Φ z ((Pr.Sr hν0).op h)) (xof Ps innerC0 η')‖ ≤ cLΦc * (a + 1) ^ 2 * ‖h‖ :=
    fun h η' hη' => (hloc_Sr h η' hη').trans (mul_le_mul_of_nonneg_right hLΦc_le (norm_nonneg _))
  have hKcl_fin : ∀ h : Lp ℂ 2 (ouMeasure a), ∀ η' ∈ Icc (-ZW) ZW,
      ‖ouRep ha (Γ z ((Pr.Sr hν0).op h - Pr.ME.op (Φ z ((Pr.Sr hν0).op h))))
        (xof Ps innerC0 η')‖ ≤ cLKc * (a + 1) ^ 7 * ‖h‖ :=
    fun h η' hη' => (hloc_K h η' hη').trans (mul_le_mul_of_nonneg_right hLKc_le (norm_nonneg _))
  refine ⟨hSE_fin, hD_fin, hΦcf_fin, hΦcl_fin, hKcl_fin, ?_⟩
  -- Coupled resolvent local & form bounds via `pocket_resolvent_local_and_form_at`
  intro hzR hu hMw g η' hη'
  have hτ_raw : ∀ u, ‖((Pr.Sr hν0).op (frameBreg ha ν Pr.μ z
      (commonProj hvec (Fd : Lp ℂ 2 (ouMeasure a)) u)) : Lp ℂ 2 (ouMeasure a))‖ ≤
      (2 * C₁ * (Real.sqrt (2 * a) + Real.sqrt (Real.sqrt (64 * (16 + 8 * a))) *
        Real.sqrt (1 / 4 + 800 * Z96 * (2 * Cg ^ 2 * a ^ 16) * a))) * ‖u‖ := by
    intro u
    have h1 := sr_frameBreg_commonProj_le H hν1 hν2.le hPμ0 (by linarith only [hPμ1, ha1]) z
      (Pr.Sr hν0) (β * ν) hn₀ hd₀ hSi hS hmi (le_of_eq hm) u
    have h3 : ‖commonProj hvec (Fd : Lp ℂ 2 (ouMeasure a))‖ /
          ‖(Fd : Lp ℂ 2 (ouMeasure a))‖ ≤ C₁ / ‖(Fd : Lp ℂ 2 (ouMeasure a))‖ :=
      div_le_div_of_nonneg_right hC₁ (norm_nonneg _)
    have hX : 0 ≤ |β * ν| * Real.sqrt (2 * a * hermC a 0 ^ 2) +
        Real.sqrt (Real.sqrt (4 * (4 * (β * ν * η)) ^ 2 * (16 * (β * ν * η) ^ 2 +
          a / 2 * (4 * (β * ν * η)) ^ 2))) * Real.sqrt (1 + 800 * Z96 * Ps) := by positivity
    have h4 := tau_le (Z := Z96) ha1 hk0 hη0 hC₀ (one_le_a_hermC0_sq ha1) hη hηP hnF hC₁0
      (by positivity) rfl hPs0.le
    exact h1.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right h3 hX).trans h4)
      (norm_nonneg u))
  have hτ_le := tau_poly_le (Cg := Cg) ha1 hKN0.le hC₁0 (by positivity) hZ96_a
  have hMw_le : (3 / 2 + 4 * thrT * thrM) ^ 2 * (a ^ 3 / 2 + 4 * thrM) ≤
      cMConst * (a + 1) ^ 3 := by
    unfold cMConst
    have hM := thrM_nonneg; have hT := thrT_nonneg
    have ha3_A : a ^ 3 ≤ (a + 1) ^ 3 := pow_le_pow_left₀ ha.le (by linarith only) 3
    have h1_A : (1 : ℝ) ≤ (a + 1) ^ 3 := one_le_pow₀ (by linarith only [ha1])
    have hbr : a ^ 3 / 2 + 4 * thrM ≤ (1 / 2 + 4 * thrM) * (a + 1) ^ 3 := by
      nlinarith only [ha3_A, h1_A, hM]
    calc (3 / 2 + 4 * thrT * thrM) ^ 2 * (a ^ 3 / 2 + 4 * thrM)
        ≤ (3 / 2 + 4 * thrT * thrM) ^ 2 * ((1 / 2 + 4 * thrM) * (a + 1) ^ 3) :=
          mul_le_mul_of_nonneg_left hbr (sq_nonneg _)
      _ = _ := by ring
  have hxη_0 : 0 ≤ xof Ps innerC0 η' := by
    have h1 : xof Ps innerC0 (-(ZW + 1)) ≤ xof Ps innerC0 η' := by
      unfold xof
      have := div_le_div_of_nonneg_right
        (show -(ZW + 1) - innerC0 ≤ η' - innerC0 by linarith only [hη'.1]) hPs0.le
      linarith only [this]
    linarith only [hxcW_lo, h1]
  have hxη_hi : xof Ps innerC0 η' ≤ 1 + (ZW + 1 + |innerC0|) / Ps := by
    unfold xof
    have := div_le_div_of_nonneg_right
      (show η' - innerC0 ≤ ZW + 1 + |innerC0| by linarith only [hη'.2, neg_abs_le innerC0]) hPs0.le
    linarith only [this]
  have hexp_x : Real.exp (a * xof Ps innerC0 η' ^ 2 / 4) ≤
      Real.exp 1 * Real.sqrt (Real.sqrt a) * Real.sqrt Ps :=
    exp_quarter_strip_le ha hPs0 (exp_half_strip_le ha800 hPs0 (by linarith only [hZW23])
      hPstar_lo haZW_wide hxη_0 hxη_hi)
  exact pocket_resolvent_local_and_form_at Pr ha ha1 hν1 hν2 hPμ0 hPμ1 hP1 HΓ HΦ HR H hVm
    hzΓ hzΦ' hzR hz0 hzre hzs32 hPt hu cMConst_nonneg hMw hMw_le hC₁ hCg0 hβ0 hη0 hη hηP
    hn₀ hd₀ hDP (by positivity) (cTauConst_nonneg hKN0.le hC₁0) hτ_le hτ_raw hκ_b hm₁_b
    hKN0.le (by positivity) hZ96_A hSi hS hmi (le_of_eq hm)
    (cEConst_nonneg hKN0.le hC₁0 hCf00) (cLΦcConst_nonneg hKW0 hC₁0)
    (cLKcConst_nonneg hKN0.le hKW0 hC₁0 hCker0 hCf00)
    hxη_0 hexp_x (fun h => ⟨(hΦcf_fin h).1, (hΦcf_fin h).2, hΦcl_fin h η' hη'⟩)
    (fun h => hKcl_fin h η' hη') g

end PocketAnnulusBundle

section PocketAnnulusFamily

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 3600000 in
/-- **Constructed-family pocket-annulus theorem (`centralspacev4:fuelenergy`,
`centralspacev4:localfuelcolumn`, `centralspacev4:localframecolumn`, and local + physical
first-derivative coupled resolvent bounds)** for fixed `ν ∈ [1/2, 1)` and arbitrary fixed
`K_strip ≥ 0`. -/
theorem centralspacev4_pocket_annulus_family (hF : ColdFamily K K') {ν K_strip : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hK_strip : 0 ≤ K_strip) :
    ∃ K_loc K_D cE cLΦc cLKc : ℝ,
      0 ≤ K_loc ∧ 0 ≤ K_D ∧ 0 ≤ cE ∧ 0 ≤ cLΦc ∧ 0 ≤ cLKc ∧
      ∃ β₀ : ℝ, ∀ β ≥ β₀,
        ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile)
          (Γ Φ : ℂ → Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
          (R : ℂ → ((Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
            (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))))
          (Ps : ℝ) (hPs : 0 < Ps),
          Pr.E = profE K K' β ν (mZero K K' β ν) ∧
          Pr.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
          (∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
            asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
          Continuous Pr.E ∧ Continuous Pr.F ∧
          0 ≤ Pr.μ ∧ Pr.μ ≤ 1 ∧ Pr.μ * kumG ((mZero K K' β ν).2.2.2.1 / 2) ≤ 4 ∧
          800 ≤ (mZero K K' β ν).2.2.2.1 ∧ Real.log β ≤ (mZero K K' β ν).2.2.2.1 ∧
          1 ≤ Real.log Ps ∧ Real.log Ps ≤ (mZero K K' β ν).2.2.2.1 ∧
          6 * (mZero K K' β ν).2.2.2.1 ≤ Ps ∧
          (∀ x, Pr.E x ≤ Ps ^ 2) ∧ (∀ x, Pr.F x ≤ 400 * Ps ^ 2) ∧
          max (K_strip * Real.log Ps) 1 + 1 + |innerC0| ≤ Ps / 100 ∧
          |Ps / Pstar (mZero K K' β ν).2.2.2.1 - 1| ≤ 10 ^ 28 * (2 * cutZ β ^ 2 / β) ∧
          (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
              asmW K K' β ν (mZero K K' β ν) ξm) ∧ Ps = asmP K K' β ν (mZero K K' β ν) ξm) ∧
          IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ ∧
          IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm) (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ ∧
          IsResolventOn (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
              (Pr.Rm (ν := ν) (by linarith)))
            (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
              (Pr.Rm (ν := ν) (by linarith)))) R ∧
          (∀ b : ℂ, 4 ≤ ‖b‖ * kumG ((mZero K K' β ν).2.2.2.1 / 2) →
            ‖b‖ * kumG ((mZero K K' β ν).2.2.2.1 / 2) ≤ (mZero K K' β ν).2.2.2.1 ^ 2 / (1 - ν) →
            ‖conjU (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs).symm
                (schurOp (Pr.Sr (ν := ν) (by linarith)) Pr.ME
                  (Γ (2 * (mZero K K' β ν).2.2.2.1 * b)) (Φ (2 * (mZero K K' β ν).2.2.2.1 * b))) -
              thresholdOp - cOut (mZero K K' β ν).2.2.2.1 ν Pr.μ
                (2 * (mZero K K' β ν).2.2.2.1 * b) • (innerSL ℂ vL).smulRight uL‖ ≤
              1 / (mZero K K' β ν).2.2.2.1 ^ 3) ∧
          (∀ b : ℂ, 4 ≤ ‖b‖ * kumG ((mZero K K' β ν).2.2.2.1 / 2) →
            ‖b‖ * kumG ((mZero K K' β ν).2.2.2.1 / 2) ≤ (mZero K K' β ν).2.2.2.1 ^ 2 / (1 - ν) →
            (BasisTrace.IsHS (hermiteBasis ha)
                (((Pr.SE.op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
                    Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).comp
                  (Φ (2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b))).comp
                  ((Pr.Sr (ν := ν) (by linarith)).op :
                    Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
                    Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) ∧
              BasisTrace.hsNorm (hermiteBasis ha)
                (((Pr.SE.op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
                    Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).comp
                  (Φ (2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b))).comp
                  ((Pr.Sr (ν := ν) (by linarith)).op :
                    Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
                    Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) ≤
                Real.sqrt (cE * ((mZero K K' β ν).2.2.2.1 + 1) ^ 3)) ∧
            (Summable (fun n => formNormSq ha (Φ (2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b)
                  (((Pr.Sr (ν := ν) (by linarith)).op :
                    Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
                    Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) (hermiteBasis ha n)))) ∧
              ∑' n, formNormSq ha (Φ (2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b)
                  (((Pr.Sr (ν := ν) (by linarith)).op :
                    Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
                    Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) (hermiteBasis ha n))) ≤
                2 * (cE * ((mZero K K' β ν).2.2.2.1 + 1) ^ 3)) ∧
            (∀ h : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1),
              ∀ η' : ℝ, |η'| ≤ max (K_strip * Real.log Ps) 1 →
              ‖ouRep ha (Φ (2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b)
                ((Pr.Sr (ν := ν) (by linarith)).op h)) (xof Ps innerC0 η')‖ ≤
                cLΦc * ((mZero K K' β ν).2.2.2.1 + 1) ^ 2 * ‖h‖ ∧
              ‖ouRep ha (Γ (2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b)
                ((Pr.Sr (ν := ν) (by linarith)).op h -
                  Pr.ME.op (Φ (2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b)
                    ((Pr.Sr (ν := ν) (by linarith)).op h)))) (xof Ps innerC0 η')‖ ≤
                cLKc * ((mZero K K' β ν).2.2.2.1 + 1) ^ 7 * ‖h‖) ∧
            ((2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b) ∈ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm
                (Pr.Cm (ν := ν) (by linarith)) (Pr.Rm (ν := ν) (by linarith))) →
              IsUnit (1 - schurOp (Pr.Sr (ν := ν) (by linarith)) Pr.ME
                (Γ (2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b))
                (Φ (2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b))) →
              ‖Ring.inverse (1 - schurOp (Pr.Sr (ν := ν) (by linarith)) Pr.ME
                (Γ (2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b))
                (Φ (2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b)))‖ ≤
                (3 / 2 + 4 * thrT * thrM) ^ 2 * ((mZero K K' β ν).2.2.2.1 ^ 3 / 2 + 4 * thrM) →
              ∀ (g : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)),
                ∀ η' : ℝ, |η'| ≤ max (K_strip * Real.log Ps) 1 →
                (R (2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b) g).1 ∈ formDomain ha ∧
                (R (2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b) g).2 ∈ formDomain ha ∧
                ‖ouRep ha (R (2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b) g).1 (xof Ps innerC0 η')‖ ≤
                  K_loc * ((mZero K K' β ν).2.2.2.1 + 1) ^ 20 /
                    ‖2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b‖ * ‖g‖ ∧
                ‖ouRep ha (R (2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b) g).2 (xof Ps innerC0 η')‖ ≤
                  K_loc * ((mZero K K' β ν).2.2.2.1 + 1) ^ 20 /
                    ‖2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b‖ * ‖g‖ ∧
                formNormSq ha (R (2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b) g).1 ≤
                  (K_D * ((mZero K K' β ν).2.2.2.1 + 1) ^ 15 /
                    ‖2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b‖) ^ 2 * ‖g‖ ^ 2 ∧
                formNormSq ha (R (2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b) g).2 ≤
                  (K_D * ((mZero K K' β ν).2.2.2.1 + 1) ^ 15 /
                    ‖2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b‖) ^ 2 * ‖g‖ ^ 2)) := by
  have hν0 : 0 < ν := by linarith only [hν1]
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have h1ν : 0 < 1 - ν := by linarith only [hν2]
  -- Gather all uniform family ingredients
  obtain ⟨hΩo, hΩK, hΩ0, hΩs, hΩ1, hΩ2⟩ := frameBall_facts
  obtain ⟨β₁, _, _, hmain⟩ := lowv4_threshold_family hF hν1 hν2 (μ₀ := (1 - ν) / 400)
    (by positivity) le_rfl hΩo hΩK hΩ0 hΩs hΩ1 hΩ2
  obtain ⟨KN, hKN0, hdata⟩ := family_scale_data hF (12 * 8 + 30) (by norm_num)
  set KW : ℝ := KN + K_strip + 1800 with hKWd
  have hKW_ge : KN + 1800 ≤ KW := by linarith only [hK_strip, hKWd]
  have hKW0 : 0 ≤ KW := by linarith only [hKN0, hKW_ge]
  obtain ⟨C₀, hC₀, β₂, hdat⟩ := hdata KW (by linarith only [hKW_ge])
  obtain ⟨β₃, hfuel⟩ := fuelcommonv4_family_uniform hF
  obtain ⟨β₄, hscale⟩ := asm_scale hF
  obtain ⟨Cg, hCg0, β₅, -, hclose⟩ := gauss_close_family hF
  obtain ⟨β₆, hmassF⟩ := reaction_mass_family hF
  obtain ⟨_, _, βH1, hH1⟩ := profile_H1_fuel hF (M := 10) (by norm_num)
  obtain ⟨βHF, hHF⟩ := hot_fuel_profile_family hF (Astar := 40) (by norm_num)
  set C₁ : ℝ := Real.sqrt (12 * resN) with hC₁d
  have hC₁0 : 0 ≤ C₁ := Real.sqrt_nonneg _
  set Cf0 : ℝ := 2 + 5 * C₁ ^ 4 + 116352 * (1 + C₁) ^ 4 with hCf0d
  have hCf00 : 0 ≤ Cf0 := by positivity
  obtain ⟨L₀, _, herr⟩ := pocket_error_eventually innerC0 C₀ Cf0 (KN + 96)
    (by linarith only [hKN0]) hC₀.le hCf00
  obtain ⟨A₁, _, hout⟩ := pocket_outer hν1 hν2 (le_refl (4 : ℝ))
  obtain ⟨A₂, _, hsc⟩ := pocket_scalars
  obtain ⟨A₃, _, hshift⟩ := muK_le_nu hF
  obtain ⟨A₄, _, hsk⟩ := shift_kumG_eventually hν1 hν2
  obtain ⟨A₅, hA₅, hkumA⟩ := pocket_cut_kummer hν1 hν2 (le_refl (4 : ℝ))
  obtain ⟨aW₀, cW₀, _, _, hcW₀, _, hW_m2⟩ := KummerFrame.m2_wronskian_bounds (ρ := 1 / 32)
    (by norm_num) le_rfl
  obtain ⟨aK₀, Cker, _, hCker_pos, hker_m3⟩ := KummerFrame.m3_frameKernel_bounds (ρ := 1 / 32)
    (by norm_num) le_rfl
  have hCker0 : 0 ≤ Cker := hCker_pos.le
  set C_big : ℝ := max (9 * (KW + 1 + |innerC0| + 1))
    (max (120000 * (KW + 1 + |innerC0| + 1)) (100 * (KW + 3 + |innerC0| + 1)))
  obtain ⟨L₅, hL₅⟩ := eventually_pow_le_exp_half 3 (c := C_big) (by positivity)
  obtain ⟨L₆, hL₆⟩ := eventually_pow_le_exp_half 16 (c := 4 * Cg ^ 2 + 1) (by positivity)
  -- Define final constants
  set cE := cEConst KN C₁ Cf0
  set cLΦc := cLΦcConst KW C₁
  set cLKc := cLKcConst KN KW C₁ Cker Cf0
  set cτ := cTauConst KN C₁ Cg
  set K_loc := pocketKLoc ν KN C₁ Cg cτ cMConst cLΦc cLKc
  set K_D := pocketKD ν KN C₁ cτ cMConst cE
  refine ⟨K_loc, K_D, cE, cLΦc, cLKc,
    pocketKLoc_nonneg hν2 hKN0.le hC₁0 hCg0 (cTauConst_nonneg hKN0.le hC₁0) cMConst_nonneg
      (cLΦcConst_nonneg hKW0 hC₁0) (cLKcConst_nonneg hKN0.le hKW0 hC₁0 hCker0 hCf00),
    pocketKD_nonneg _ _ _ _ _ _,
    cEConst_nonneg hKN0.le hC₁0 hCf00,
    cLΦcConst_nonneg hKW0 hC₁0,
    cLKcConst_nonneg hKN0.le hKW0 hC₁0 hCker0 hCf00, ?_⟩
  set A_thr : ℝ := max (max (max (max A₁ A₂) (max A₃ A₄)) (max (max A₅ aW₀) (max aK₀ 1200)))
    (max (max (13 * (1 + C₁)) L₀) (max (max L₅ L₆) (max (5040 * 729 * C₀) 26)))
  set β_thr : ℝ := max (max (max (max β₁ β₂) (max β₃ β₄)) (max (max β₅ β₆) (max βH1 βHF)))
    (Real.exp A_thr)
  refine ⟨β_thr, fun β hβ => ?_⟩
  simp only [β_thr, ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨⟨hβ₁, hβ₂⟩, hβ₃, hβ₄⟩, ⟨hβ₅, hβ₆⟩, hβH1, hβHF⟩, hβe⟩ := hβ
  have hβ0 : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβe
  have hlogβ : A_thr ≤ Real.log β := (Real.le_log_iff_exp_le hβ0).mpr hβe
  -- Unpack all family witnesses (keep `(mZero K K' β ν).2.2.2.1` & `asmP ...` unfolded-free!)
  obtain ⟨ha, Pr, Γ, Φ, R, hPE, hPμ, hPμ0, hPF, hPEc, hPFc, hPFb, HΓ, HΦ, HR, -⟩ := hmain β hβ₁
  obtain ⟨ξm, hξm, hmax, hbox, hGt, Fa, hPs0, hβP, _, hla, ha3, hPstar, hrelW, hhot, hc0, htail,
    hcold⟩ := hdat β hβ₂ ν hνI
  obtain ⟨ha', hEm, _KEf, hEK, hcn, H, -, hPf, -⟩ := hfuel β hβ₃ ν hνI
  obtain ⟨-, ξm', hξm', hmax', _, hratio⟩ := hscale β hβ₄ ν hνI _ hbox hGt
  obtain ⟨-, -, hcl⟩ := hclose β hβ₅ ν hνI
  obtain ⟨hmi, hm⟩ := family_mass_Sr Pr hν0 ha hPF (hmassF β hβ₆ ν hνI).1
    (hmassF β hβ₆ ν hνI).2.1
  obtain ⟨ξ1, hξ1, hmax1, hf0, _, hcoldf⟩ := hH1 β hβH1 ν hνI _ hbox hGt
  obtain ⟨_, hμa1, hhotR⟩ := hHF β hβHF ν hνI
  have hlogP : Real.log β ≤ Real.log (asmP K K' β ν (mZero K K' β ν) ξm) :=
    Real.log_le_log hβ0 hβP
  have hAa : A_thr ≤ (mZero K K' β ν).2.2.2.1 := hlogβ.trans hla
  have hAL : A_thr ≤ Real.log (asmP K K' β ν (mZero K K' β ν) ξm) := hlogβ.trans hlogP
  have hA₁a : A₁ ≤ (mZero K K' β ν).2.2.2.1 :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans
      (le_max_left _ _)))).trans hAa
  have hA₂a : A₂ ≤ (mZero K K' β ν).2.2.2.1 :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans
      (le_max_left _ _)))).trans hAa
  have hA₃a : A₃ ≤ (mZero K K' β ν).2.2.2.1 :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans
      (le_max_left _ _)))).trans hAa
  have hA₄a : A₄ ≤ (mZero K K' β ν).2.2.2.1 :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans
      (le_max_left _ _)))).trans hAa
  have hA₅a : A₅ ≤ (mZero K K' β ν).2.2.2.1 :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans
      (le_max_left _ _)))).trans hAa
  have haW₀a : aW₀ ≤ (mZero K K' β ν).2.2.2.1 :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans
      (le_max_left _ _)))).trans hAa
  have haK₀a : aK₀ ≤ (mZero K K' β ν).2.2.2.1 :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_left _ _)))).trans hAa
  have ha1200 : 1200 ≤ (mZero K K' β ν).2.2.2.1 :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_left _ _)))).trans hAa
  have ha800 : 800 ≤ (mZero K K' β ν).2.2.2.1 := by linarith only [ha1200]
  have hC₁a : 13 * (1 + C₁) ≤ (mZero K K' β ν).2.2.2.1 :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hAa
  have hL₀L : L₀ ≤ Real.log (asmP K K' β ν (mZero K K' β ν) ξm) :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hAL
  have hL₅L : L₅ ≤ Real.log (asmP K K' β ν (mZero K K' β ν) ξm) :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))).trans hAL
  have hL₆a : L₆ ≤ (mZero K K' β ν).2.2.2.1 :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))).trans hAa
  have hLC : 5040 * 729 * C₀ ≤ Real.log (asmP K K' β ν (mZero K K' β ν) ξm) :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))).trans hAL
  have hL26 : 26 ≤ Real.log (asmP K K' β ν (mZero K K' β ν) ξm) :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))).trans hAL
  have hL1 : 1 ≤ Real.log (asmP K K' β ν (mZero K K' β ν) ξm) := by linarith only [hL26]
  have ha1 : 1 ≤ (mZero K K' β ν).2.2.2.1 := by linarith only [ha800]
  have ha64 : 64 ≤ (mZero K K' β ν).2.2.2.1 := by linarith only [ha800]
  have ha400 : 400 ≤ (mZero K K' β ν).2.2.2.1 := by linarith only [ha800]
  have hPstar0 : 0 ≤ Pstar (mZero K K' β ν).2.2.2.1 := Fa.Pb_pos.le
  -- Align scales `asmP ... ξm' = asmP ... ξm = asmP ... ξ1` and `Ps ≤ 2 Pstar a`
  have hPs' : asmP K K' β ν (mZero K K' β ν) ξm' = asmP K K' β ν (mZero K K' β ν) ξm := by
    simp only [asmP]; rw [le_antisymm (hmax ξm' hξm') (hmax' ξm hξm)]
  have hPs1_eq : asmP K K' β ν (mZero K K' β ν) ξ1 = asmP K K' β ν (mZero K K' β ν) ξm := by
    simp only [asmP]; rw [le_antisymm (hmax ξ1 hξ1) (hmax1 ξm hξm)]
  rw [hPs1_eq] at hcoldf
  have hcz : 1 ≤ cutZ β := by unfold cutZ; linarith only [Fa.hlog]
  have hεs : 10 ^ 28 * asmEps K K' β ν ≤ 1 := by
    have hcz5 : 1 ≤ cutZ β ^ 5 := one_le_pow₀ hcz
    have h1 : 10 ^ 25 * asmEps K K' β ν * 1 ≤ 10 ^ 25 * asmEps K K' β ν * cutZ β ^ 5 :=
      mul_le_mul_of_nonneg_left hcz5 (by have := Fa.hε0; positivity)
    linarith only [h1, Fa.hsmall]
  have hPup : asmP K K' β ν (mZero K K' β ν) ξm ≤ 2 * Pstar (mZero K K' β ν).2.2.2.1 := by
    rw [hPs'] at hratio
    have hPb := Fa.Pb_pos
    have h1 := (abs_le.mp (hratio.trans hεs)).2
    rw [div_sub_one hPb.ne', div_le_iff₀ hPb] at h1
    linarith only [h1]
  have hratio' : |asmP K K' β ν (mZero K K' β ν) ξm / Pstar (mZero K K' β ν).2.2.2.1 - 1| ≤
      10 ^ 28 * (2 * cutZ β ^ 2 / β) := by
    rw [← hPs']; exact hratio.trans (mul_le_mul_of_nonneg_left Fa.hεβ (by norm_num))
  -- Shift bounds
  have hμ1 : Pr.μ ≤ 1 := hPμ0.2.trans (by linarith only [hν1, hν2])
  have hzbox : |(mZero K K' β ν).2.2.1 - innerC0| ≤ 1 := by
    have h3 : 10 ^ 25 * asmEps K K' β ν * cutZ β ≤ 10 ^ 25 * asmEps K K' β ν * cutZ β ^ 5 := by
      apply mul_le_mul_of_nonneg_left _ (by have := Fa.hε0; positivity)
      calc cutZ β = cutZ β ^ 1 := (pow_one _).symm
        _ ≤ cutZ β ^ 5 := pow_le_pow_right₀ hcz (by norm_num)
    linarith only [Fa.hz, h3, Fa.hsmall]
  have hμE : Pr.μ * kumG ((mZero K K' β ν).2.2.2.1 / 2) ≤ 4 := by
    refine hsk (mZero K K' β ν).2.2.2.1 hA₄a Pr.μ hPμ0.1 ?_
    rw [hPμ]; exact hshift ν hνI innerC0 (mZero K K' β ν).2.2.2.1 hA₃a _ hzbox
  -- Error bounds & wide window bounds
  have hρ0 : 0 ≤ 10 * Pstar (mZero K K' β ν).2.2.2.1 := by positivity
  have hρP : 10 * Pstar (mZero K K' β ν).2.2.2.1 ≤ 20 * asmP K K' β ν (mZero K K' β ν) ξm := by
    linarith only [hPstar]
  obtain ⟨hwin, -⟩ := herr (mZero K K' β ν).2.2.2.1 (asmP K K' β ν (mZero K K' β ν) ξm) ν
    (10 * Pstar (mZero K K' β ν).2.2.2.1) 0 0 0 hPs0 hL₀L ha64 ha3 hνI hρ0 hρP le_rfl
    (by positivity) le_rfl (by positivity) le_rfl (by positivity)
  have hfin := fun Ks Kn Cf hKs0 hKs hKn0 hKn hCfp hCf =>
    (herr (mZero K K' β ν).2.2.2.1 (asmP K K' β ν (mZero K K' β ν) ξm) ν
      (10 * Pstar (mZero K K' β ν).2.2.2.1) Ks Kn Cf hPs0 hL₀L ha64 ha3 hνI hρ0 hρP
      hKs0 hKs hKn0 hKn hCfp hCf).2
  have hP1 : 1 ≤ asmP K K' β ν (mZero K K' β ν) ξm := hwin.2.2.2.2.2.2.2.2.1
  have hL_cubed : C_big * Real.log (asmP K K' β ν (mZero K K' β ν) ξm) ^ 3 ≤
      asmP K K' β ν (mZero K K' β ν) ξm := by
    set L := Real.log (asmP K K' β ν (mZero K K' β ν) ξm)
    have h1 := hL₅ L hL₅L
    have h2 : Real.exp (L / 2) ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith only [hL1])
    calc C_big * L ^ 3 ≤ Real.exp (L / 2) := h1
      _ ≤ Real.exp L := h2
      _ = asmP K K' β ν (mZero K K' β ν) ξm := Real.exp_log hPs0
  have hwideW : (mZero K K' β ν).2.2.2.1 ^ 2 *
      (KW * Real.log (asmP K K' β ν (mZero K K' β ν) ξm) + 1 + |innerC0|) ≤
      asmP K K' β ν (mZero K K' β ν) ξm := by
    set L := Real.log (asmP K K' β ν (mZero K K' β ν) ξm)
    have ha2 : (mZero K K' β ν).2.2.2.1 ^ 2 ≤ 9 * L ^ 2 := by nlinarith only [ha3, ha]
    have hW1 : KW * L + 1 + |innerC0| ≤ (KW + 1 + |innerC0| + 1) * L := by
      have := abs_nonneg innerC0; nlinarith only [hL1, this]
    have hC1 : 9 * (KW + 1 + |innerC0| + 1) ≤ C_big := le_max_left _ _
    calc (mZero K K' β ν).2.2.2.1 ^ 2 * (KW * L + 1 + |innerC0|)
        ≤ (9 * L ^ 2) * ((KW + 1 + |innerC0| + 1) * L) :=
          mul_le_mul ha2 hW1 (by positivity) (by positivity)
      _ = (9 * (KW + 1 + |innerC0| + 1)) * L ^ 3 := by ring
      _ ≤ C_big * L ^ 3 := mul_le_mul_of_nonneg_right hC1 (by positivity)
      _ ≤ asmP K K' β ν (mZero K K' β ν) ξm := hL_cubed
  have hPbigW : 3000 * (KW * Real.log (asmP K K' β ν (mZero K K' β ν) ξm) + 1) *
      (2 * 8 + 7 * (mZero K K' β ν).2.2.2.1 + 2) ≤ asmP K K' β ν (mZero K K' β ν) ξm := by
    set L := Real.log (asmP K K' β ν (mZero K K' β ν) ξm)
    have h1 : KW * L + 1 ≤ (KW + 1 + |innerC0| + 1) * L := by
      have := abs_nonneg innerC0; nlinarith only [hL1, this]
    have h2 : 2 * 8 + 7 * (mZero K K' β ν).2.2.2.1 + 2 ≤ 39 * L := by linarith only [ha3, hL1]
    have h3 : 120000 * (KW + 1 + |innerC0| + 1) ≤ C_big :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hL23 : L ^ 2 ≤ L ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
    calc 3000 * (KW * L + 1) * (2 * 8 + 7 * (mZero K K' β ν).2.2.2.1 + 2)
        ≤ 3000 * ((KW + 1 + |innerC0| + 1) * L) * (39 * L) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 (by positivity) (by positivity)
      _ = 117000 * (KW + 1 + |innerC0| + 1) * L ^ 2 := by ring
      _ ≤ 120000 * (KW + 1 + |innerC0| + 1) * L ^ 3 :=
          mul_le_mul (by linarith only [hKW0, abs_nonneg innerC0]) hL23 (sq_nonneg L) (by positivity)
      _ ≤ C_big * L ^ 3 := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ ≤ asmP K K' β ν (mZero K K' β ν) ξm := hL_cubed
  have hZW_loc : KW * Real.log (asmP K K' β ν (mZero K K' β ν) ξm) + 1 + |innerC0| ≤
      asmP K K' β ν (mZero K K' β ν) ξm / 100 := by
    set L := Real.log (asmP K K' β ν (mZero K K' β ν) ξm)
    have h1 : KW * L + 1 + |innerC0| ≤ (KW + 3 + |innerC0| + 1) * L := by
      have := abs_nonneg innerC0; nlinarith only [hL1, this]
    have h2 : 100 * (KW + 3 + |innerC0| + 1) ≤ C_big :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hL13 : L ≤ L ^ 3 := by simpa only [pow_one] using pow_le_pow_right₀ hL1 (by norm_num : 1 ≤ 3)
    have h3 : 100 * (KW * L + 1 + |innerC0|) ≤ asmP K K' β ν (mZero K K' β ν) ξm := by
      calc 100 * (KW * L + 1 + |innerC0|)
          ≤ 100 * ((KW + 3 + |innerC0| + 1) * L) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = (100 * (KW + 3 + |innerC0| + 1)) * L := by ring
        _ ≤ C_big * L ^ 3 := mul_le_mul h2 hL13 (by linarith only [hL1]) (by positivity)
        _ ≤ asmP K K' β ν (mZero K K' β ν) ξm := hL_cubed
    linarith only [h3]
  -- Fuel resolvent near `0`
  have hVm : Pr.Vm.f = fun x => mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 -
      profE K K' β ν (mZero K K' β ν) x := by
    funext x; show Pr.μ - Pr.E x = _; rw [hPE, hPμ]
  have hzΦ : ∀ z : ℂ, -((mZero K K' β ν).2.2.2.1 / 16) ≤ z.re → z ≠ 0 →
      z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) :=
    fun z hz hz0 => mem_nonEig_commonLin ha hν1 hν2.le H Pr.Vm hVm hz hz0
  have hPf' : ‖commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ ≤ C₁ := by
    rw [hC₁d]; exact hPf
  have hr : ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) -
      commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ ≤ 1 + C₁ :=
    (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le hPf')
  have hΦadj : ∀ z : ℂ, z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) → z ≠ 0 →
      -((mZero K K' β ν).2.2.2.1 / 16) ≤ z.re →
      (mZero K K' β ν).2.2.2.1 ^ 2 / asmP K K' β ν (mZero K K' β ν) ξm ≤ ‖z‖ →
      ∀ g, ContinuousLinearMap.adjoint (Φ z) g ∈ formDomain ha ∧
        ∀ t, 0 ≤ t → ‖conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) t‖ ≤
          Cf0 * asmP K K' β ν (mZero K K' β ν) ξm ^ 4 * ‖g‖ := by
    intro z hzΦ' hz0 hzre hzP g
    obtain ⟨hmem, hpt⟩ := fuel_adjoint_point H Pr.Vm hVm HΦ hzΦ' hz0 hzre g
    refine ⟨hmem, fun t ht => (hpt t ht).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    set p := ‖commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖
    set r := ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) -
      commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖
    have hzinv : 1 / ‖z‖ ≤ asmP K K' β ν (mZero K K' β ν) ξm / (mZero K K' β ν).2.2.2.1 ^ 2 := by
      rw [div_le_div_iff₀ hzn (sq_pos_of_pos ha)]
      have := (div_le_iff₀ hPs0).mp hzP; linarith only [this]
    have t1 : 5 * (mZero K K' β ν).2.2.2.1 * p ^ 4 / ‖z‖ ^ 4 ≤
        5 * C₁ ^ 4 * asmP K K' β ν (mZero K K' β ν) ξm ^ 4 := by
      have hz4 : 1 / ‖z‖ ^ 4 ≤
          (asmP K K' β ν (mZero K K' β ν) ξm / (mZero K K' β ν).2.2.2.1 ^ 2) ^ 4 := by
        rw [show 1 / ‖z‖ ^ 4 = (1 / ‖z‖) ^ 4 by ring]
        exact pow_le_pow_left₀ (by positivity) hzinv 4
      have hp4 : p ^ 4 ≤ C₁ ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hPf' 4
      have ha8 : (mZero K K' β ν).2.2.2.1 ≤ ((mZero K K' β ν).2.2.2.1 ^ 2) ^ 4 := by
        calc (mZero K K' β ν).2.2.2.1 ≤ (mZero K K' β ν).2.2.2.1 ^ 8 := le_self_pow₀ ha1 (by norm_num)
          _ = ((mZero K K' β ν).2.2.2.1 ^ 2) ^ 4 := by ring
      calc 5 * (mZero K K' β ν).2.2.2.1 * p ^ 4 / ‖z‖ ^ 4
          = 5 * (mZero K K' β ν).2.2.2.1 * p ^ 4 * (1 / ‖z‖ ^ 4) := by ring
        _ ≤ 5 * ((mZero K K' β ν).2.2.2.1 ^ 2) ^ 4 * C₁ ^ 4 *
              (asmP K K' β ν (mZero K K' β ν) ξm / (mZero K K' β ν).2.2.2.1 ^ 2) ^ 4 := by gcongr
        _ = 5 * C₁ ^ 4 * asmP K K' β ν (mZero K K' β ν) ξm ^ 4 := by field_simp
    have t2 : 116352 * r ^ 4 / ((mZero K K' β ν).2.2.2.1 + ‖z‖) ^ 3 ≤ 116352 * (1 + C₁) ^ 4 := by
      have h1 : 1 ≤ ((mZero K K' β ν).2.2.2.1 + ‖z‖) ^ 3 :=
        one_le_pow₀ (by linarith only [ha1, norm_nonneg z])
      have hr4 : r ^ 4 ≤ (1 + C₁) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hr 4
      calc 116352 * r ^ 4 / ((mZero K K' β ν).2.2.2.1 + ‖z‖) ^ 3
          ≤ 116352 * r ^ 4 := div_le_self (by positivity) h1
        _ ≤ 116352 * (1 + C₁) ^ 4 := by gcongr
    have hP4 : 1 ≤ asmP K K' β ν (mZero K K' β ν) ξm ^ 4 := one_le_pow₀ hP1
    rw [hCf0d]
    have hX : 0 ≤ 116352 * (1 + C₁) ^ 4 := by positivity
    nlinarith only [t1, t2, hP4, hX]
  have hΦP : ∀ z : ℂ, z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) → z ≠ 0 →
      -((mZero K K' β ν).2.2.2.1 / 16) ≤ z.re →
      (mZero K K' β ν).2.2.2.1 ^ 2 / asmP K K' β ν (mZero K K' β ν) ξm ≤ ‖z‖ →
      ‖Φ z‖ ≤ asmP K K' β ν (mZero K K' β ν) ξm := by
    intro z hzΦ' hz0 hzre hzP
    have h1 := fuel_opNorm_le H Pr.Vm hVm HΦ hzΦ' hz0 hzre
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    refine h1.trans ?_
    rw [div_le_iff₀ hzn]
    have h2 : 13 * (1 + C₁) ≤ (mZero K K' β ν).2.2.2.1 ^ 2 := by nlinarith only [hC₁a, ha1]
    have h3 : (mZero K K' β ν).2.2.2.1 ^ 2 ≤ asmP K K' β ν (mZero K K' β ν) ξm * ‖z‖ := by
      have := (div_le_iff₀ hPs0).mp hzP; linarith only [this]
    linarith only [hPf', hr, h2, h3]
  -- Outer, scalar, tail, Gaussian closeness, and strip split
  have hwide96 : (mZero K K' β ν).2.2.2.1 ^ 2 *
      ((KN + 96) * Real.log (asmP K K' β ν (mZero K K' β ν) ξm) + |innerC0|) ≤
      asmP K K' β ν (mZero K K' β ν) ξm := by
    refine le_trans ?_ hwideW
    have hZ : (KN + 96) * Real.log (asmP K K' β ν (mZero K K' β ν) ξm) ≤
        KW * Real.log (asmP K K' β ν (mZero K K' β ν) ξm) :=
      mul_le_mul_of_nonneg_right (by linarith only [hKW_ge]) (by linarith only [hL1])
    exact mul_le_mul_of_nonneg_left (by linarith only [hZ]) (sq_nonneg _)
  have hout' := hout (mZero K K' β ν).2.2.2.1 hA₁a Pr.μ hPμ0.1 hμE
  have hsc' := fun b hb => hsc (mZero K K' β ν).2.2.2.1 hA₂a (asmP K K' β ν (mZero K K' β ν) ξm)
    ((KN + 96) * Real.log (asmP K K' β ν (mZero K K' β ν) ξm)) innerC0 4 b hPstar hPup
    le_rfl hb (by positivity) (by
      have hZ0 : 0 ≤ (KN + 96) * Real.log (asmP K K' β ν (mZero K K' β ν) ξm) + |innerC0| := by
        have := abs_nonneg innerC0; nlinarith only [hKN0, hL1, this]
      have ha18 : 18 * (mZero K K' β ν).2.2.2.1 ≤ (mZero K K' β ν).2.2.2.1 ^ 2 := by
        nlinarith only [ha800]
      exact (mul_le_mul_of_nonneg_right ha18 hZ0).trans hwide96)
    (by
      have hZ0 : 0 ≤ (KN + 96) * Real.log (asmP K K' β ν (mZero K K' β ν) ξm) + |innerC0| := by
        have := abs_nonneg innerC0; nlinarith only [hKN0, hL1, this]
      have ha4 : 4 ≤ (mZero K K' β ν).2.2.2.1 ^ 2 := by nlinarith only [ha800]
      have h4 := (mul_le_mul_of_nonneg_right ha4 hZ0).trans hwide96
      have hZ0' : 0 ≤ (KN + 96) * Real.log (asmP K K' β ν (mZero K K' β ν) ξm) := by
        nlinarith only [hKN0, hL1]
      linarith only [h4, abs_nonneg innerC0, hZ0'])
  have htail21 : (∫ η in (innerC0 - asmP K K' β ν (mZero K K' β ν) ξm)..
        (-(KN * Real.log (asmP K K' β ν (mZero K K' β ν) ξm))),
        momQ K K' β ν (mZero K K' β ν) (asmP K K' β ν (mZero K K' β ν) ξm) η *
        momF K K' β ν (mZero K K' β ν) (asmP K K' β ν (mZero K K' β ν) ξm) η) +
      (∫ η in Ioi (KN * Real.log (asmP K K' β ν (mZero K K' β ν) ξm)),
        momQ K K' β ν (mZero K K' β ν) (asmP K K' β ν (mZero K K' β ν) ξm) η *
        momF K K' β ν (mZero K K' β ν) (asmP K K' β ν (mZero K K' β ν) ξm) η) ≤
      asmP K K' β ν (mZero K K' β ν) ξm ^ (-(((20 : ℕ) : ℝ) + 1)) := by
    refine htail.trans (Real.rpow_le_rpow_of_exponent_le hP1 ?_); push_cast; norm_num
  have hrel96 : ∀ η, |η| ≤ (KN + 96) * Real.log (asmP K K' β ν (mZero K K' β ν) ξm) →
      |momQ K K' β ν (mZero K K' β ν) (asmP K K' β ν (mZero K K' β ν) ξm) η / innerQ η - 1| ≤
        C₀ * (mZero K K' β ν).2.2.2.1 ^ 6 / asmP K K' β ν (mZero K K' β ν) ξm ∧
      |momF K K' β ν (mZero K K' β ν) (asmP K K' β ν (mZero K K' β ν) ξm) η / innerTheta η - 1| ≤
        C₀ * (mZero K K' β ν).2.2.2.1 ^ 6 / asmP K K' β ν (mZero K K' β ν) ξm :=
    fun η hη => hrelW η (hη.trans (mul_le_mul_of_nonneg_right
      (by linarith only [hKW_ge]) (by linarith only [hL1])))
  have hPβ : asmP K K' β ν (mZero K K' β ν) ξm ≤ 2 * ((mZero K K' β ν).2.2.2.1 + 4) * β := by
    have h1 := (abs_le.mp Fa.hPβ).2; linarith only [h1, hPup]
  have hk0 : 0 < β * ν := by positivity
  have hcl1 := close_scaled hk0 (le_trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hcl)
  have hcl2 := close_scaled' hk0 (le_trans (le_add_of_nonneg_left (Real.sqrt_nonneg _)) hcl)
  obtain ⟨hPlo, hPhi⟩ := Pstar_bounds ha1
  have hPst0 : 0 < Pstar (mZero K K' β ν).2.2.2.1 := lt_of_lt_of_le (by positivity) hPlo
  have hη := eta_small ha1 hCg0 hPlo (hL₆ _ hL₆a)
  have hηP := eta_P (Cg := Cg) (a := (mZero K K' β ν).2.2.2.1) hPst0 hPup
  have hFd : (((⟨hcn.toH ha', hcn.mem_ouDomain ha'⟩ : ouDomain ha) :
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) : ℝ → ℂ) =ᵐ[ouMeasure (mZero K K' β ν).2.2.2.1]
      fun x => (asmF K K' β ν (mZero K K' β ν) x : ℂ) :=
    (memLp_complex (hcn.memLp0 ha')).coeFn_toLp
  have hFform := ClassicalNeumann.formNormSq_toH ha' hcn
  have hlogPa : Real.log (asmP K K' β ν (mZero K K' β ν) ξm) ≤ (mZero K K' β ν).2.2.2.1 :=
    log_Ps_le ha400 hPs0 (by linarith only [hPup, hPhi])
  -- Strip split `s₁, s₂`
  have ha6 : C₀ * (mZero K K' β ν).2.2.2.1 ^ 6 ≤ asmP K K' β ν (mZero K K' β ν) ξm :=
    burnlow_a6_arith hC₀.le ha.le hPs0 ha3 hL1 hLC
  have hPs2 : 2 ≤ asmP K K' β ν (mZero K K' β ν) ξm := by
    have h2 := Real.add_one_le_exp (Real.log (asmP K K' β ν (mZero K K' β ν) ξm))
    rw [Real.exp_log hPs0] at h2; linarith only [hL1, h2]
  have hcold30 : ∀ x ∈ Icc 0 (xof (asmP K K' β ν (mZero K K' β ν) ξm) innerC0
      (-(KW * Real.log (asmP K K' β ν (mZero K K' β ν) ξm)))),
      Pr.E x ≤ asmP K K' β ν (mZero K K' β ν) ξm ^ (-(30 : ℝ)) := by
    intro x hx
    rw [hPE]; unfold profE; rw [max_eq_left hx.1]
    have h1 := hcold x ⟨hx.1, hx.2.trans (by
      unfold xof
      have h2 := div_le_div_of_nonneg_right
        (show -(KW * Real.log (asmP K K' β ν (mZero K K' β ν) ξm)) - innerC0 ≤
          -(KN * Real.log (asmP K K' β ν (mZero K K' β ν) ξm)) - innerC0 by
          nlinarith only [hKW_ge, hL1]) hPs0.le
      linarith only [h2])⟩
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num))
  obtain ⟨s₁, s₂, hSsplit, hs₁0, hs₁E, hs₂K⟩ :=
    pocket_strip_split_at Pr hν1 hν2 hβ0 hPs0 hP1 hβP hPs2 hPE hPF Fa ha1 hPstar hPup hlogP hL26
      rfl (by linarith only [hKN0, hKW_ge]) (by
        have hKW_lo : 1800 * Real.log (asmP K K' β ν (mZero K K' β ν) ξm) ≤
            KW * Real.log (asmP K K' β ν (mZero K K' β ν) ξm) :=
          mul_le_mul_of_nonneg_right (by linarith only [hKN0, hKW_ge]) (by linarith only [hL1])
        linarith only [hZW_loc, hKW_lo, hL1, hPs0, abs_nonneg innerC0])
      hC₀ ha6 hrelW hcold30 hf0 (fun x hx => ⟨(hcoldf x hx).2.2.1.le, (hcoldf x hx).2.2.2⟩)
      (by linarith only [hμa1])
      (fun x hx => (hhotR x hx).2.2.2.2.2.1)
  -- Frame kernel Wronskian & bounds on `‖w‖ = a / 32`
  have hW_b : ∀ w : ℂ, ‖w‖ = (mZero K K' β ν).2.2.2.1 / 32 →
      KummerFrame.wronskian (mZero K K' β ν).2.2.2.1
        (w / (2 * ((mZero K K' β ν).2.2.2.1 : ℂ))) 1 ≠ 0 := by
    intro w hw
    have hb_norm : ‖w / (2 * ((mZero K K' β ν).2.2.2.1 : ℂ))‖ = (1 / 32 : ℝ) / 2 := by
      rw [norm_div, hw, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ha]
      field_simp
    have hlo := (hW_m2 (mZero K K' β ν).2.2.2.1 haW₀a
      (w / (2 * ((mZero K K' β ν).2.2.2.1 : ℂ))) hb_norm 1).2.1
    exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hlo)
  have hker_b : ∀ w : ℂ, ‖w‖ = (mZero K K' β ν).2.2.2.1 / 32 →
      ∀ x ∈ Icc (3 / 4 : ℝ) (5 / 4), ∀ t : ℝ, 0 ≤ t →
      (t ≤ 1 / 2 → ‖KummerFrame.frameKernel (mZero K K' β ν).2.2.2.1 ν Pr.μ w x t‖ ≤
        Cker * (mZero K K' β ν).2.2.2.1 ^ 4) ∧
      (1 / 2 ≤ t → t ≤ x → ‖KummerFrame.frameKernel (mZero K K' β ν).2.2.2.1 ν Pr.μ w x t‖ ≤
        Cker) ∧
      (x ≤ t → ‖KummerFrame.frameKernel (mZero K K' β ν).2.2.2.1 ν Pr.μ w x t‖ ≤
        Cker * (mZero K K' β ν).2.2.2.1 * (1 + t) ^ 3 *
          Real.exp (-((mZero K K' β ν).2.2.2.1 * (t ^ 2 - x ^ 2) / 2))) :=
    fun w hw => hker_m3 (mZero K K' β ν).2.2.2.1 haK₀a w (by linarith only [hw]) ν hνI Pr.μ
      ⟨hPμ0.1, hμ1⟩
  -- Extra profile bounds for `CentralSp3.coupled_eig_deriv_strip_bound`
  have hE_Ps2 : ∀ x, Pr.E x ≤ asmP K K' β ν (mZero K K' β ν) ξm ^ 2 := by
    intro x
    rw [hPE]; show Real.exp (asmW K K' β ν (mZero K K' β ν) (max x 0)) ≤
      asmP K K' β ν (mZero K K' β ν) ξm ^ 2
    have h1 : Real.exp (asmW K K' β ν (mZero K K' β ν) (max x 0)) ≤
        Real.exp (asmW K K' β ν (mZero K K' β ν) ξm) :=
      Real.exp_le_exp.mpr (hmax _ (le_max_right x 0))
    have h2 : asmP K K' β ν (mZero K K' β ν) ξm ^ 2 =
        2 * Real.exp (asmW K K' β ν (mZero K K' β ν) ξm) / ν := Real.sq_sqrt (by positivity)
    have h3 : ν * asmP K K' β ν (mZero K K' β ν) ξm ^ 2 =
        2 * Real.exp (asmW K K' β ν (mZero K K' β ν) ξm) := by rw [h2]; field_simp
    have h4 : ν * asmP K K' β ν (mZero K K' β ν) ξm ^ 2 ≤
        asmP K K' β ν (mZero K K' β ν) ξm ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hν2.le
    linarith only [h1, h3, h4, Real.exp_pos (asmW K K' β ν (mZero K K' β ν) ξm)]
  have hF_400 : ∀ x, Pr.F x ≤ 400 * asmP K K' β ν (mZero K K' β ν) ξm ^ 2 := by
    intro x
    have h1 := hPFb x
    have h2 : Pstar (mZero K K' β ν).2.2.2.1 ^ 2 ≤
        4 * asmP K K' β ν (mZero K K' β ν) ξm ^ 2 := by nlinarith only [hPstar, hPstar0]
    have h3 : 100 * ν * Pstar (mZero K K' β ν).2.2.2.1 ^ 2 ≤
        100 * 1 * (4 * asmP K K' β ν (mZero K K' β ν) ξm ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hν2.le (by norm_num)) h2 (sq_nonneg _) (by norm_num)
    linarith only [h1, h3]
  have h6a_Ps : 6 * (mZero K K' β ν).2.2.2.1 ≤ asmP K K' β ν (mZero K K' β ν) ξm := by
    have h1 : 1 ≤ KW * Real.log (asmP K K' β ν (mZero K K' β ν) ξm) + 1 + |innerC0| := by
      have := abs_nonneg innerC0; nlinarith only [hKW0, hL1, this]
    have h2 : (mZero K K' β ν).2.2.2.1 ^ 2 ≤ asmP K K' β ν (mZero K K' β ν) ξm := by
      nlinarith only [hwideW, h1, sq_nonneg (mZero K K' β ν).2.2.2.1]
    nlinarith only [h2, ha800]
  have hmax_le_ZW : max (K_strip * Real.log (asmP K K' β ν (mZero K K' β ν) ξm)) 1 ≤
      KW * Real.log (asmP K K' β ν (mZero K K' β ν) ξm) :=
    max_le (mul_le_mul_of_nonneg_right (by linarith only [hKN0, hKWd]) (by linarith only [hL1]))
      (by nlinarith only [hKW_ge, hKN0, hL1])
  have hstrip_loc : max (K_strip * Real.log (asmP K K' β ν (mZero K K' β ν) ξm)) 1 + 1 + |innerC0| ≤
      asmP K K' β ν (mZero K K' β ν) ξm / 100 := by
    linarith only [hmax_le_ZW, hZW_loc]
  refine ⟨ha, Pr, Γ, Φ, R, asmP K K' β ν (mZero K K' β ν) ξm, hPs0, hPE, hPμ, hPF, hPEc, hPFc,
    hPμ0.1, hμ1, hμE, ha800, hla, hL1, hlogPa, h6a_Ps, hE_Ps2, hF_400, hstrip_loc, hratio',
    ⟨ξm, hξm, hmax, rfl⟩, HΓ, HΦ, HR,
    pocket_reduction_at (a := (mZero K K' β ν).2.2.2.1) (y := mZero K K' β ν) hν1 hν2
      (le_refl (4 : ℝ)) ha Pr hPE hPμ0.1 hμ1 hPF hPEc hPFc hPFb hPstar0 HΓ HΦ hCf00 hzΦ hΦadj
      hΦP hout' hsc' hmax Fa hPs0 ha64 hPstar hrel96 hhot hc0 htail21 hcold hKN0 hL1 hwin hwide96
      hfin, ?_⟩
  intro b hb1 hb2
  have hHμ : CommonHyp ha hν1 hν2.le
      (fun x => mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 -
        profE K K' β ν (mZero K K' β ν) x)
      (measurable_const.sub hEm) (fuel_K_nonneg (profE_nonneg K K' β ν _) hEK)
      (fuel_V_bound (profE_nonneg K K' β ν _) hEK)
      Pr.μ ⟨hcn.toH ha', hcn.mem_ouDomain ha'⟩ (nullH ha' hνI.1 hνI.2 hcn) := by
    rw [hPμ]; exact H
  have hbund := pocket_annulus_point_bundle hν1 hν2 ha ha1200 Pr hPE hPμ0.1 hμ1 hPF hPEc hPFc
    hPFb hPstar0 HΓ HΦ HR hHμ hVm hPf' hCf00 hCg0 hCker0 hFd hFform hβ0 hPβ hcl1 hcl2
    (by positivity) hη hηP hmi hm hzΦ hΦadj hΦP hout' hsc' hmax Fa hPs0 hPstar hPup hrel96 hhot
    hc0 htail21 hcold hKN0 hKW_ge hL1 hlogPa ha3 hwin hwideW hPbigW hZW_loc hfin hμE
    (hkumA _ hA₅a) s₁ s₂ hSsplit hs₁0 hs₁E hs₂K hW_b hker_b b hb1 hb2
  refine ⟨hbund.1, hbund.2.1, ?_, ?_⟩
  · intro h η' hη'
    have hηW : η' ∈ Icc (-(KW * Real.log (asmP K K' β ν (mZero K K' β ν) ξm)))
        (KW * Real.log (asmP K K' β ν (mZero K K' β ν) ξm)) := by
      have h1 := abs_le.mp (hη'.trans hmax_le_ZW); exact ⟨h1.1, h1.2⟩
    exact ⟨hbund.2.2.2.1 h η' hηW, hbund.2.2.2.2.1 h η' hηW⟩
  · intro hzR hu hMw g η' hη'
    have hηW : η' ∈ Icc (-(KW * Real.log (asmP K K' β ν (mZero K K' β ν) ξm)))
        (KW * Real.log (asmP K K' β ν (mZero K K' β ν) ξm)) := by
      have h1 := abs_le.mp (hη'.trans hmax_le_ZW); exact ⟨h1.1, h1.2⟩
    exact hbund.2.2.2.2.2 hzR hu hMw g η' hηW

end PocketAnnulusFamily

section CentralSpaceLocal

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 3200000 in
/-- At-a-point core of Lemma `centralspacev4:local` with `a : ℝ` abstracted as an opaque variable
so elaboration never unfolds `mZero`. -/
private lemma centralspacev4_local_at {a ν N₀ r K_strip K_loc K_D KN Ps Ps4 lamS lamA : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4) (hKloc0 : 0 ≤ K_loc) (hKD0 : 0 ≤ K_D)
    (hKN0 : 0 ≤ KN) (ha : 0 < a) (ha800 : 800 ≤ a)
    (Pr Pr3 Pr4 Pr5 : CoupledProfile)
    (hPE3 : Pr.E = Pr3.E) (hPμ3 : Pr.μ = Pr3.μ) (hPF3 : Pr.F = Pr3.F)
    (hPE4 : Pr.E = Pr4.E) (hPμ4 : Pr.μ = Pr4.μ) (hPF4 : Pr.F = Pr4.F)
    (hPE5 : Pr.E = Pr5.E) (hPμ5 : Pr.μ = Pr5.μ) (hPF5 : Pr.F = Pr5.F)
    (hPEc : Continuous Pr.E) (hPFc : Continuous Pr.F)
    (hμ0 : 0 ≤ Pr.μ) (hμ1 : Pr.μ ≤ 1)
    (hPs0 : 0 < Ps) (hPs4 : 0 < Ps4) (h6a_Ps : 6 * a ≤ Ps)
    (hE_Ps2 : ∀ x, Pr.E x ≤ Ps ^ 2) (hF_400 : ∀ x, Pr.F x ≤ 400 * Ps ^ 2)
    (hstrip_loc : max (K_strip * Real.log Ps) 1 + 1 + |innerC0| ≤ Ps / 100)
    (hrat_Ps : |Ps / Pstar a - 1| ≤ 1 / 100) (hrat_Ps4 : |Ps4 / Pstar a - 1| ≤ 1 / 100)
    (hA_lam_at : 4 / (1 - ν) * a ^ 4 ≤ Real.exp (a / 2))
    {Γ Φ : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)}
    {R R3 R5 : ℂ → ((Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))}
    (HR : IsResolventOn (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
        (Pr.Rm (ν := ν) (by linarith)))
      (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
        (Pr.Rm (ν := ν) (by linarith)))) R)
    (HR3 : IsResolventOn (coupledLin ha hν1 hν2.le Pr3.Vm Pr3.Bm (Pr3.Cm (ν := ν) (by linarith))
        (Pr3.Rm (ν := ν) (by linarith)))
      (nonEig (coupledLin ha hν1 hν2.le Pr3.Vm Pr3.Bm (Pr3.Cm (ν := ν) (by linarith))
        (Pr3.Rm (ν := ν) (by linarith)))) R3)
    (hR3d : DifferentiableOn ℂ R3 (nonEig (coupledLin ha hν1 hν2.le Pr3.Vm Pr3.Bm
        (Pr3.Cm (ν := ν) (by linarith)) (Pr3.Rm (ν := ν) (by linarith)))))
    (hR3o : IsOpen (nonEig (coupledLin ha hν1 hν2.le Pr3.Vm Pr3.Bm
        (Pr3.Cm (ν := ν) (by linarith)) (Pr3.Rm (ν := ν) (by linarith)))))
    (hR3c : ∀ z : ℂ, IsCompactOperator (R3 z))
    (HR5 : IsResolventOn (coupledLin ha hν1 hν2.le Pr5.Vm Pr5.Bm (Pr5.Cm (ν := ν) (by linarith))
        (Pr5.Rm (ν := ν) (by linarith)))
      (nonEig (coupledLin ha hν1 hν2.le Pr5.Vm Pr5.Bm (Pr5.Cm (ν := ν) (by linarith))
        (Pr5.Rm (ν := ν) (by linarith)))) R5)
    (s1_3 : sphere (pocketZ0 a ν) (r * ‖pocketZ0 a ν‖) ⊆
      nonEig (coupledLin ha hν1 hν2.le Pr3.Vm Pr3.Bm (Pr3.Cm (ν := ν) (by linarith))
        (Pr3.Rm (ν := ν) (by linarith))))
    (k1_3 : Module.finrank ℂ (LinearMap.range (rieszP R3 (pocketZ0 a ν) (r * ‖pocketZ0 a ν‖) :
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →ₗ[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))) = 1)
    (hlamS_neg : lamS < 0)
    (hlamS_asymp : |lamS * ((1 - ν) * Ps4 / a ^ 4) + 1| ≤ 1 / 4)
    (hlamS_u4 : ∀ (w : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ),
      (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ≠ 0 →
      coupledOp ha hν1 hν2.le Pr4.Vm Pr4.Bm (Pr4.Cm (ν := ν) (by linarith))
        (Pr4.Rm (ν := ν) (by linarith)) w = μ • (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →
      dist μ (pocketZ0 a ν) < 1 / 4 * ‖pocketZ0 a ν‖ → μ = lamS)
    (φA5 : (ouDomain ha).prod (ouDomain ha))
    (ψA5 : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] ℂ)
    (hφA_eig5 : coupledOp ha hν1 hν2.le Pr5.Vm Pr5.Bm (Pr5.Cm (ν := ν) (by linarith))
        (Pr5.Rm (ν := ν) (by linarith)) φA5 =
      (lamA : ℂ) • (φA5 : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hφA_hi : ‖(φA5 : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ KN * (a + 1) ^ 2)
    (hψA1 : ψA5 (φA5 : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = 1)
    (hψAP5 : ∀ g, rieszP R5 0 (2 * a * N₀ / kumG (a / 2)) g =
      ψA5 g • (φA5 : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hlamA_le1 : |lamA| ≤ 1)
    (hpoint : ∀ b : ℂ, 4 ≤ ‖b‖ * kumG (a / 2) → ‖b‖ * kumG (a / 2) ≤ a ^ 2 / (1 - ν) →
      (2 * (a : ℂ) * b) ∈ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm
          (Pr.Cm (ν := ν) (by linarith)) (Pr.Rm (ν := ν) (by linarith))) →
      IsUnit (1 - schurOp (Pr.Sr (ν := ν) (by linarith)) Pr.ME
          (Γ (2 * (a : ℂ) * b)) (Φ (2 * (a : ℂ) * b))) →
      ‖Ring.inverse (1 - schurOp (Pr.Sr (ν := ν) (by linarith)) Pr.ME
          (Γ (2 * (a : ℂ) * b)) (Φ (2 * (a : ℂ) * b)))‖ ≤
        (3 / 2 + 4 * thrT * thrM) ^ 2 * (a ^ 3 / 2 + 4 * thrM) →
      ∀ (g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)),
        ∀ η' : ℝ, |η'| ≤ max (K_strip * Real.log Ps) 1 →
        (R (2 * (a : ℂ) * b) g).1 ∈ formDomain ha ∧ (R (2 * (a : ℂ) * b) g).2 ∈ formDomain ha ∧
        ‖ouRep ha (R (2 * (a : ℂ) * b) g).1 (xof Ps innerC0 η')‖ ≤
          K_loc * (a + 1) ^ 20 / ‖2 * (a : ℂ) * b‖ * ‖g‖ ∧
        ‖ouRep ha (R (2 * (a : ℂ) * b) g).2 (xof Ps innerC0 η')‖ ≤
          K_loc * (a + 1) ^ 20 / ‖2 * (a : ℂ) * b‖ * ‖g‖ ∧
        formNormSq ha (R (2 * (a : ℂ) * b) g).1 ≤
          (K_D * (a + 1) ^ 15 / ‖2 * (a : ℂ) * b‖) ^ 2 * ‖g‖ ^ 2 ∧
        formNormSq ha (R (2 * (a : ℂ) * b) g).2 ≤
          (K_D * (a + 1) ^ 15 / ‖2 * (a : ℂ) * b‖) ^ 2 * ‖g‖ ^ 2)
    (hinv_s : ∀ z ∈ sphere (pocketZ0 a ν) (r * ‖pocketZ0 a ν‖),
      IsUnit (1 - schurOp (Pr.Sr (ν := ν) (by linarith)) Pr.ME (Γ z) (Φ z)) ∧
      ‖Ring.inverse (1 - schurOp (Pr.Sr (ν := ν) (by linarith)) Pr.ME (Γ z) (Φ z))‖ ≤
        (3 / 2 + 4 * thrT * thrM) ^ 2 * (a ^ 3 / 2 + 4 * thrM) ∧
      z ∈ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
        (Pr.Rm (ν := ν) (by linarith))))
    (hinv_a : ∀ z ∈ sphere (0 : ℂ) (2 * a * N₀ / kumG (a / 2)),
      IsUnit (1 - schurOp (Pr.Sr (ν := ν) (by linarith)) Pr.ME (Γ z) (Φ z)) ∧
      ‖Ring.inverse (1 - schurOp (Pr.Sr (ν := ν) (by linarith)) Pr.ME (Γ z) (Φ z))‖ ≤
        (3 / 2 + 4 * thrT * thrM) ^ 2 * (a ^ 3 / 2 + 4 * thrM) ∧
      z ∈ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
        (Pr.Rm (ν := ν) (by linarith))))
    (hz₀pos : 0 < ‖pocketZ0 a ν‖)
    (hball : ∀ z ∈ closedBall (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖),
      4 ≤ ‖z / (2 * (a : ℂ))‖ * kumG (a / 2) ∧ ‖z / (2 * (a : ℂ))‖ * kumG (a / 2) ≤ a ^ 2 / (1 - ν))
    (hrapos : 0 < 2 * a * N₀ / kumG (a / 2))
    (hamp_g : ∀ z ∈ sphere (0 : ℂ) (2 * a * N₀ / kumG (a / 2)),
      4 ≤ ‖z / (2 * (a : ℂ))‖ * kumG (a / 2) ∧ ‖z / (2 * (a : ℂ))‖ * kumG (a / 2) ≤ a ^ 2 / (1 - ν)) :
    let z₀ := pocketZ0 a ν
    let ra := 2 * a * N₀ / kumG (a / 2)
    let N_mode := 6466 * max (r / (1 - r) * K_loc) (KN * K_loc)
    let N_D := max (r / (1 - r) * K_D) (KN * K_D)
    ∃ φS : (ouDomain ha).prod (ouDomain ha),
      |lamS| ≤ 1 ∧ |lamS * ((1 - ν) * Ps / a ^ 4) + 1| ≤ 1 / 2 ∧
      coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
        (Pr.Rm (ν := ν) (by linarith)) φS = (lamS : ℂ) • (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ∧
      ‖(φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ = 1 ∧
      star (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = φS ∧
      rieszP R z₀ (r * ‖z₀‖) (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = φS ∧
      coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
        (Pr.Rm (ν := ν) (by linarith)) φA5 = (lamA : ℂ) • (φA5 : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ∧
      (∀ g, rieszP R 0 ra g = ψA5 g • (φA5 : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))) ∧
      (∀ z ∈ sphere z₀ (r * ‖z₀‖),
        z ∈ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
          (Pr.Rm (ν := ν) (by linarith))) ∧
        ∀ (g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)),
          (R z g).1 ∈ formDomain ha ∧ (R z g).2 ∈ formDomain ha ∧
          formNormSq ha (R z g).1 ≤ (K_D * (a + 1) ^ 15 / ‖z‖) ^ 2 * ‖g‖ ^ 2 ∧
          formNormSq ha (R z g).2 ≤ (K_D * (a + 1) ^ 15 / ‖z‖) ^ 2 * ‖g‖ ^ 2 ∧
          ∀ η : ℝ, |η| ≤ K_strip * Real.log Ps →
            ‖ouRep ha (R z g).1 (xof Ps innerC0 η)‖ ≤ K_loc * (a + 1) ^ 20 / ‖z‖ * ‖g‖ ∧
            ‖ouRep ha (R z g).2 (xof Ps innerC0 η)‖ ≤ K_loc * (a + 1) ^ 20 / ‖z‖ * ‖g‖) ∧
      (∀ z ∈ sphere (0 : ℂ) ra,
        z ∈ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
          (Pr.Rm (ν := ν) (by linarith))) ∧
        ∀ (g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)),
          (R z g).1 ∈ formDomain ha ∧ (R z g).2 ∈ formDomain ha ∧
          formNormSq ha (R z g).1 ≤ (K_D * (a + 1) ^ 15 / ‖z‖) ^ 2 * ‖g‖ ^ 2 ∧
          formNormSq ha (R z g).2 ≤ (K_D * (a + 1) ^ 15 / ‖z‖) ^ 2 * ‖g‖ ^ 2 ∧
          ∀ η : ℝ, |η| ≤ K_strip * Real.log Ps →
            ‖ouRep ha (R z g).1 (xof Ps innerC0 η)‖ ≤ K_loc * (a + 1) ^ 20 / ‖z‖ * ‖g‖ ∧
            ‖ouRep ha (R z g).2 (xof Ps innerC0 η)‖ ≤ K_loc * (a + 1) ^ 20 / ‖z‖ * ‖g‖) ∧
      (∀ g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a),
        (rieszP R z₀ (r * ‖z₀‖) g).1 ∈ formDomain ha ∧
        (rieszP R z₀ (r * ‖z₀‖) g).2 ∈ formDomain ha ∧
        formNormSq ha (rieszP R z₀ (r * ‖z₀‖) g).1 ≤
          (r / (1 - r) * K_D * (a + 1) ^ 15) ^ 2 * ‖g‖ ^ 2 ∧
        formNormSq ha (rieszP R z₀ (r * ‖z₀‖) g).2 ≤
          (r / (1 - r) * K_D * (a + 1) ^ 15) ^ 2 * ‖g‖ ^ 2 ∧
        ∀ η : ℝ, |η| ≤ K_strip * Real.log Ps →
          ‖ouRep ha (rieszP R z₀ (r * ‖z₀‖) g).1 (xof Ps innerC0 η)‖ ≤
            r / (1 - r) * K_loc * (a + 1) ^ 20 * ‖g‖ ∧
          ‖ouRep ha (rieszP R z₀ (r * ‖z₀‖) g).2 (xof Ps innerC0 η)‖ ≤
            r / (1 - r) * K_loc * (a + 1) ^ 20 * ‖g‖) ∧
      (∀ g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a),
        (rieszP R 0 ra g).1 ∈ formDomain ha ∧
        (rieszP R 0 ra g).2 ∈ formDomain ha ∧
        formNormSq ha (rieszP R 0 ra g).1 ≤ (K_D * (a + 1) ^ 15) ^ 2 * ‖g‖ ^ 2 ∧
        formNormSq ha (rieszP R 0 ra g).2 ≤ (K_D * (a + 1) ^ 15) ^ 2 * ‖g‖ ^ 2 ∧
        ∀ η : ℝ, |η| ≤ K_strip * Real.log Ps →
          ‖ouRep ha (rieszP R 0 ra g).1 (xof Ps innerC0 η)‖ ≤ K_loc * (a + 1) ^ 20 * ‖g‖ ∧
          ‖ouRep ha (rieszP R 0 ra g).2 (xof Ps innerC0 η)‖ ≤ K_loc * (a + 1) ^ 20 * ‖g‖) ∧
      (∀ η : ℝ, |η| ≤ K_strip * Real.log Ps →
        ‖ouRep ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 η)‖ +
        ‖ouRep ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof Ps innerC0 η)‖ +
        ‖ouRepD ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 η) / (Ps : ℂ)‖ +
        ‖ouRepD ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof Ps innerC0 η) / (Ps : ℂ)‖ ≤
          N_mode * (a + 1) ^ 22) ∧
      (∀ η : ℝ, |η| ≤ K_strip * Real.log Ps →
        ‖ouRep ha (φA5 : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 η)‖ +
        ‖ouRep ha (φA5 : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof Ps innerC0 η)‖ +
        ‖ouRepD ha (φA5 : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 η) / (Ps : ℂ)‖ +
        ‖ouRepD ha (φA5 : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof Ps innerC0 η) / (Ps : ℂ)‖ ≤
          N_mode * (a + 1) ^ 22) ∧
      formNormSq ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 ≤ (N_D * (a + 1) ^ 17) ^ 2 ∧
      formNormSq ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 ≤ (N_D * (a + 1) ^ 17) ^ 2 ∧
      formNormSq ha (φA5 : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 ≤ (N_D * (a + 1) ^ 17) ^ 2 ∧
      formNormSq ha (φA5 : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 ≤ (N_D * (a + 1) ^ 17) ^ 2 := by
  intro z₀ ra N_mode N_D
  have hν0 : 0 < ν := by linarith only [hν1]
  have h1ν : 0 < 1 - ν := by linarith only [hν2]
  have hr1 : r < 1 := by linarith only [hr]
  have h1r : 0 < 1 - r := by linarith only [hr]
  have ha1 : 1 ≤ a := by linarith only [ha800]
  have hA1 : 1 ≤ a + 1 := by linarith only [ha1]
  set C_mode : ℝ := max (r / (1 - r) * K_loc) (KN * K_loc)
  have hCmode0 : 0 ≤ C_mode := le_max_of_le_right (mul_nonneg hKN0 hKloc0)
  have hND0 : 0 ≤ N_D := le_max_of_le_right (mul_nonneg hKN0 hKD0)
  -- Coupled resolvent regularity on `Pr`
  obtain ⟨R₀, HR₀, hR₀d, hR₀o, hR₀c⟩ :=
    coupled_resolvent ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
  have hRd : DifferentiableOn ℂ R
      (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))) :=
    hR₀d.congr fun z hz => HR.eq_of_isResolventOn HR₀ hz
  have ha0c : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  -- Helper: invoke `hpoint` on any point `z` in `𝒜₀` with circle inverse bound
  have hpt_z : ∀ z : ℂ, 4 ≤ ‖z / (2 * (a : ℂ))‖ * kumG (a / 2) →
      ‖z / (2 * (a : ℂ))‖ * kumG (a / 2) ≤ a ^ 2 / (1 - ν) →
      z ∈ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) →
      IsUnit (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z)) →
      ‖Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z))‖ ≤
        (3 / 2 + 4 * thrT * thrM) ^ 2 * (a ^ 3 / 2 + 4 * thrM) →
      ∀ (g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)),
        ∀ η' : ℝ, |η'| ≤ max (K_strip * Real.log Ps) 1 →
        (R z g).1 ∈ formDomain ha ∧ (R z g).2 ∈ formDomain ha ∧
        ‖ouRep ha (R z g).1 (xof Ps innerC0 η')‖ ≤ K_loc * (a + 1) ^ 20 / ‖z‖ * ‖g‖ ∧
        ‖ouRep ha (R z g).2 (xof Ps innerC0 η')‖ ≤ K_loc * (a + 1) ^ 20 / ‖z‖ * ‖g‖ ∧
        formNormSq ha (R z g).1 ≤ (K_D * (a + 1) ^ 15 / ‖z‖) ^ 2 * ‖g‖ ^ 2 ∧
        formNormSq ha (R z g).2 ≤ (K_D * (a + 1) ^ 15 / ‖z‖) ^ 2 * ‖g‖ ^ 2 := by
    intro z hb1 hb2 hzR hu hMw g η' hη'
    set b := z / (2 * (a : ℂ)) with hbd
    have hzb : 2 * (a : ℂ) * b = z := by rw [hbd]; field_simp
    have hcall := hpoint b hb1 hb2
    rw [hzb] at hcall
    exact hcall hzR hu hMw g η' hη'
  -- Local & derivative resolvent bounds on `C_s` and `C_amp` (on `|η'| ≤ max(K_strip log Ps, 1)`)
  have hres_s_wide : ∀ z ∈ sphere z₀ (r * ‖z₀‖),
      z ∈ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) ∧
      ∀ (g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)),
        ∀ η' : ℝ, |η'| ≤ max (K_strip * Real.log Ps) 1 →
        (R z g).1 ∈ formDomain ha ∧ (R z g).2 ∈ formDomain ha ∧
        ‖ouRep ha (R z g).1 (xof Ps innerC0 η')‖ ≤ K_loc * (a + 1) ^ 20 / ‖z‖ * ‖g‖ ∧
        ‖ouRep ha (R z g).2 (xof Ps innerC0 η')‖ ≤ K_loc * (a + 1) ^ 20 / ‖z‖ * ‖g‖ ∧
        formNormSq ha (R z g).1 ≤ (K_D * (a + 1) ^ 15 / ‖z‖) ^ 2 * ‖g‖ ^ 2 ∧
        formNormSq ha (R z g).2 ≤ (K_D * (a + 1) ^ 15 / ‖z‖) ^ 2 * ‖g‖ ^ 2 := by
    intro z hz
    have hzb : z ∈ closedBall z₀ (1 / 4 * ‖z₀‖) := by
      rw [mem_closedBall, dist_eq_norm, mem_sphere_iff_norm.mp hz]
      exact mul_le_mul_of_nonneg_right hr (norm_nonneg _)
    obtain ⟨hb1, hb2⟩ := hball z hzb
    obtain ⟨hu, hMw, hzR⟩ := hinv_s z hz
    exact ⟨hzR, hpt_z z hb1 hb2 hzR hu hMw⟩
  have hres_a_wide : ∀ z ∈ sphere (0 : ℂ) ra,
      z ∈ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) ∧
      ∀ (g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)),
        ∀ η' : ℝ, |η'| ≤ max (K_strip * Real.log Ps) 1 →
        (R z g).1 ∈ formDomain ha ∧ (R z g).2 ∈ formDomain ha ∧
        ‖ouRep ha (R z g).1 (xof Ps innerC0 η')‖ ≤ K_loc * (a + 1) ^ 20 / ‖z‖ * ‖g‖ ∧
        ‖ouRep ha (R z g).2 (xof Ps innerC0 η')‖ ≤ K_loc * (a + 1) ^ 20 / ‖z‖ * ‖g‖ ∧
        formNormSq ha (R z g).1 ≤ (K_D * (a + 1) ^ 15 / ‖z‖) ^ 2 * ‖g‖ ^ 2 ∧
        formNormSq ha (R z g).2 ≤ (K_D * (a + 1) ^ 15 / ‖z‖) ^ 2 * ‖g‖ ^ 2 := by
    intro z hz
    obtain ⟨hb1, hb2⟩ := hamp_g z hz
    obtain ⟨hu, hMw, hzR⟩ := hinv_a z hz
    exact ⟨hzR, hpt_z z hb1 hb2 hzR hu hMw⟩
  -- Riesz projection bounds on `C_s` and `C_amp` via `CentralSp3.ouRep_rieszP_le`, `rieszP_formNormSq_le`
  have hSs : sphere z₀ (r * ‖z₀‖) ⊆
      nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) :=
    fun z hz => (hres_s_wide z hz).1
  have hSa : sphere (0 : ℂ) ra ⊆
      nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) :=
    fun z hz => (hres_a_wide z hz).1
  have hRc_s : ContinuousOn R (sphere z₀ (r * ‖z₀‖)) := hRd.continuousOn.mono hSs
  have hRc_a : ContinuousOn R (sphere (0 : ℂ) ra) := hRd.continuousOn.mono hSa
  have hz₀ne : z₀ ≠ 0 := norm_pos_iff.mp hz₀pos
  have h_inv_s_le : ∀ z ∈ sphere z₀ (r * ‖z₀‖), (1 - r) * ‖z₀‖ ≤ ‖z‖ := fun z hz =>
    (projection_circle_chain hr0 hr1 hKloc0 hz₀ne (mem_sphere_iff_norm.mp hz)).1
  have h0_strip : |(0 : ℝ)| ≤ max (K_strip * Real.log Ps) 1 := by
    rw [abs_zero]; exact zero_le_one.trans (le_max_right _ _)
  have hStrip_x0 : ∀ η' : ℝ, |η'| ≤ max (K_strip * Real.log Ps) 1 → 0 ≤ xof Ps innerC0 η' := by
    intro η' hη'
    unfold xof
    have h1 : -(1 / 2 : ℝ) ≤ (η' - innerC0) / Ps := by
      rw [le_div_iff₀ hPs0]
      linarith only [(abs_le.mp hη').1, hstrip_loc, le_abs_self innerC0, hPs0]
    linarith only [h1]
  have hPis_wide : ∀ g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a),
      (rieszP R z₀ (r * ‖z₀‖) g).1 ∈ formDomain ha ∧
      (rieszP R z₀ (r * ‖z₀‖) g).2 ∈ formDomain ha ∧
      formNormSq ha (rieszP R z₀ (r * ‖z₀‖) g).1 ≤
        (r / (1 - r) * K_D * (a + 1) ^ 15) ^ 2 * ‖g‖ ^ 2 ∧
      formNormSq ha (rieszP R z₀ (r * ‖z₀‖) g).2 ≤
        (r / (1 - r) * K_D * (a + 1) ^ 15) ^ 2 * ‖g‖ ^ 2 ∧
      ∀ η' : ℝ, |η'| ≤ max (K_strip * Real.log Ps) 1 →
        ‖ouRep ha (rieszP R z₀ (r * ‖z₀‖) g).1 (xof Ps innerC0 η')‖ ≤
          r / (1 - r) * K_loc * (a + 1) ^ 20 * ‖g‖ ∧
        ‖ouRep ha (rieszP R z₀ (r * ‖z₀‖) g).2 (xof Ps innerC0 η')‖ ≤
          r / (1 - r) * K_loc * (a + 1) ^ 20 * ‖g‖ := by
    intro g
    have hmem_s := rieszP_mem_prod_ouDomain ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) HR
      (mul_pos hr0 hz₀pos) hSs hRc_s g
    have hform := rieszP_formNormSq_le ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) HR
      (mul_pos hr0 hz₀pos) (D₁ := (K_D * (a + 1) ^ 15 / ((1 - r) * ‖z₀‖)) ^ 2)
      (D₂ := (K_D * (a + 1) ^ 15 / ((1 - r) * ‖z₀‖)) ^ 2)
      (sq_nonneg _) (sq_nonneg _) hSs hRc_s
      (fun z hz g' => by
        have h0 := (hres_s_wide z hz).2 g' 0 h0_strip
        have hz_lo := h_inv_s_le z hz
        have hfr : K_D * (a + 1) ^ 15 / ‖z‖ ≤ K_D * (a + 1) ^ 15 / ((1 - r) * ‖z₀‖) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hz_lo
        have hsq : (K_D * (a + 1) ^ 15 / ‖z‖) ^ 2 ≤ (K_D * (a + 1) ^ 15 / ((1 - r) * ‖z₀‖)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hfr 2
        exact ⟨h0.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)),
          h0.2.2.2.2.2.trans (mul_le_mul_of_nonneg_right hsq (sq_nonneg _))⟩) g
    have hcoeff_f : (r * ‖z₀‖) ^ 2 * (K_D * (a + 1) ^ 15 / ((1 - r) * ‖z₀‖)) ^ 2 =
        (r / (1 - r) * K_D * (a + 1) ^ 15) ^ 2 := by
      have hz0' : ‖z₀‖ ≠ 0 := hz₀pos.ne'
      have h1r' : 1 - r ≠ 0 := h1r.ne'
      field_simp
    refine ⟨mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp hmem_s).1⟩,
      mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp hmem_s).2⟩,
      by rw [← hcoeff_f]; exact hform.1, by rw [← hcoeff_f]; exact hform.2, ?_⟩
    intro η' hη'
    have hloc := ouRep_rieszP_le ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) HR
      (mul_pos hr0 hz₀pos) (hStrip_x0 η' hη')
      (L₁ := K_loc * (a + 1) ^ 20 / ((1 - r) * ‖z₀‖))
      (L₂ := K_loc * (a + 1) ^ 20 / ((1 - r) * ‖z₀‖))
      (by positivity) (by positivity) hSs hRc_s
      (fun z hz g' => by
        have h0 := (hres_s_wide z hz).2 g' η' hη'
        have hfr : K_loc * (a + 1) ^ 20 / ‖z‖ ≤ K_loc * (a + 1) ^ 20 / ((1 - r) * ‖z₀‖) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (h_inv_s_le z hz)
        exact ⟨h0.2.2.1.trans (mul_le_mul_of_nonneg_right hfr (norm_nonneg _)),
          h0.2.2.2.1.trans (mul_le_mul_of_nonneg_right hfr (norm_nonneg _))⟩) g
    have hcoeff_l : (r * ‖z₀‖) * (K_loc * (a + 1) ^ 20 / ((1 - r) * ‖z₀‖)) =
        r / (1 - r) * K_loc * (a + 1) ^ 20 := by
      have hz0' : ‖z₀‖ ≠ 0 := hz₀pos.ne'
      have h1r' : 1 - r ≠ 0 := h1r.ne'
      field_simp
    rw [hcoeff_l] at hloc
    exact hloc.2.2
  have hPia_wide : ∀ g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a),
      (rieszP R 0 ra g).1 ∈ formDomain ha ∧
      (rieszP R 0 ra g).2 ∈ formDomain ha ∧
      formNormSq ha (rieszP R 0 ra g).1 ≤ (K_D * (a + 1) ^ 15) ^ 2 * ‖g‖ ^ 2 ∧
      formNormSq ha (rieszP R 0 ra g).2 ≤ (K_D * (a + 1) ^ 15) ^ 2 * ‖g‖ ^ 2 ∧
      ∀ η' : ℝ, |η'| ≤ max (K_strip * Real.log Ps) 1 →
        ‖ouRep ha (rieszP R 0 ra g).1 (xof Ps innerC0 η')‖ ≤ K_loc * (a + 1) ^ 20 * ‖g‖ ∧
        ‖ouRep ha (rieszP R 0 ra g).2 (xof Ps innerC0 η')‖ ≤ K_loc * (a + 1) ^ 20 * ‖g‖ := by
    intro g
    have hzn_ra : ∀ z ∈ sphere (0 : ℂ) ra, ‖z‖ = ra := fun z hz => by
      simpa only [sub_zero] using mem_sphere_iff_norm.mp hz
    have hmem_a := rieszP_mem_prod_ouDomain ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) HR
      hrapos hSa hRc_a g
    have hform := rieszP_formNormSq_le ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) HR
      hrapos (D₁ := (K_D * (a + 1) ^ 15 / ra) ^ 2) (D₂ := (K_D * (a + 1) ^ 15 / ra) ^ 2)
      (sq_nonneg _) (sq_nonneg _) hSa hRc_a
      (fun z hz g' => by
        have h0 := (hres_a_wide z hz).2 g' 0 h0_strip
        rw [hzn_ra z hz] at h0
        exact ⟨h0.2.2.2.2.1, h0.2.2.2.2.2⟩) g
    have hcoeff_f : ra ^ 2 * (K_D * (a + 1) ^ 15 / ra) ^ 2 = (K_D * (a + 1) ^ 15) ^ 2 := by
      have hra' : ra ≠ 0 := hrapos.ne'; field_simp
    refine ⟨mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp hmem_a).1⟩,
      mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp hmem_a).2⟩,
      by rw [← hcoeff_f]; exact hform.1, by rw [← hcoeff_f]; exact hform.2, ?_⟩
    intro η' hη'
    have hloc := ouRep_rieszP_le ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) HR
      hrapos (hStrip_x0 η' hη')
      (L₁ := K_loc * (a + 1) ^ 20 / ra) (L₂ := K_loc * (a + 1) ^ 20 / ra)
      (by positivity) (by positivity) hSa hRc_a
      (fun z hz g' => by
        have h0 := (hres_a_wide z hz).2 g' η' hη'
        rw [hzn_ra z hz] at h0
        exact ⟨h0.2.2.1, h0.2.2.2.1⟩) g
    have hcoeff_l : ra * (K_loc * (a + 1) ^ 20 / ra) = K_loc * (a + 1) ^ 20 := by
      have hra' : ra ≠ 0 := hrapos.ne'; field_simp
    rw [hcoeff_l] at hloc
    exact hloc.2.2
  -- Align profiles `Pr3, Pr4, Pr5` with `Pr` via `coupledLin_profile_congr`
  have hL_eq3 : coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) =
      coupledLin ha hν1 hν2.le Pr3.Vm Pr3.Bm (Pr3.Cm hν0) (Pr3.Rm hν0) :=
    coupledLin_profile_congr ha hν1 hν2.le hν0 hPE3 hPF3 hPμ3
  have hL_eq4 : coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) =
      coupledLin ha hν1 hν2.le Pr4.Vm Pr4.Bm (Pr4.Cm hν0) (Pr4.Rm hν0) :=
    coupledLin_profile_congr ha hν1 hν2.le hν0 hPE4 hPF4 hPμ4
  have hL_eq5 : coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) =
      coupledLin ha hν1 hν2.le Pr5.Vm Pr5.Bm (Pr5.Cm hν0) (Pr5.Rm hν0) :=
    coupledLin_profile_congr ha hν1 hν2.le hν0 hPE5 hPF5 hPμ5
  have hR_eq5 : IsResolventOn (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))
      (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))) R5 :=
    hL_eq5.symm ▸ HR5
  have hPia_eq : rieszP R 0 ra = rieszP R5 0 ra :=
    rieszP_congr_res HR hR_eq5 hrapos.le hSa
  -- Extract real unit weak eigenvector `φS` inside `ball z₀ (r * ‖z₀‖)`
  have hz₀im : z₀.im = 0 := Complex.ofReal_im _
  obtain ⟨lr, -, hlr_d, ⟨wr, hwr0, hwr⟩, -⟩ := coupled_rank_one_real ha hν1 hν2.le Pr3.Vm Pr3.Bm
    (Pr3.Cm hν0) (Pr3.Rm hν0) HR3 hR3d hR3o hR3c hz₀im (mul_pos hr0 hz₀pos) s1_3 k1_3
  have hwr_4 : coupledOp ha hν1 hν2.le Pr4.Vm Pr4.Bm (Pr4.Cm hν0) (Pr4.Rm hν0) wr =
      lr • (wr : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) := by
    have h1 : coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) wr =
        coupledOp ha hν1 hν2.le Pr3.Vm Pr3.Bm (Pr3.Cm hν0) (Pr3.Rm hν0) wr :=
      congrArg (fun L => L wr) hL_eq3
    have h2 : coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) wr =
        coupledOp ha hν1 hν2.le Pr4.Vm Pr4.Bm (Pr4.Cm hν0) (Pr4.Rm hν0) wr :=
      congrArg (fun L => L wr) hL_eq4
    rw [← h2, h1]; exact hwr
  have hlr_eq : lr = (lamS : ℂ) := hlamS_u4 wr lr hwr0 hwr_4
    (lt_of_lt_of_le hlr_d (mul_le_mul_of_nonneg_right hr (norm_nonneg _)))
  rw [hlr_eq] at hlr_d hwr
  have hwr_Pr : coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) wr =
      (lamS : ℂ) • (wr : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) := by
    have h1 : coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) wr =
        coupledOp ha hν1 hν2.le Pr3.Vm Pr3.Bm (Pr3.Cm hν0) (Pr3.Rm hν0) wr :=
      congrArg (fun L => L wr) hL_eq3
    rw [h1]; exact hwr
  obtain ⟨φS, hφS_norm, hφS_real, hφS_eig⟩ :=
    exists_real_unit_eigen ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) wr hwr0 hwr_Pr
  have hPis_φS : rieszP R z₀ (r * ‖z₀‖) (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = φS := by
    rw [rieszP_congr_res HR HR₀ (mul_pos hr0 hz₀pos).le hSs]
    obtain ⟨-, -, -, -, -, hin, -⟩ := riesz_package HR₀ hR₀o hR₀d hR₀c (mul_pos hr0 hz₀pos) hSs
    exact hin φS (lamS : ℂ) hφS_eig hlr_d
  have hφA_eig : coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) φA5 =
      (lamA : ℂ) • (φA5 : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) := by
    have h1 : coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) φA5 =
        coupledOp ha hν1 hν2.le Pr5.Vm Pr5.Bm (Pr5.Cm hν0) (Pr5.Rm hν0) φA5 :=
      congrArg (fun L => L φA5) hL_eq5
    rw [h1]; exact hφA_eig5
  have hψAP : ∀ g, rieszP R 0 ra g = ψA5 g • (φA5 : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) := by
    intro g; rw [hPia_eq]; exact hψAP5 g
  have hPia_φA : rieszP R 0 ra (φA5 : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = φA5 := by
    rw [hψAP, hψA1, one_smul]
  -- Align `Ps` and `Ps4` via `Pstar a` to get `hlamS_asymp_Ps` and `|lamS| ≤ 1`
  have hPst_pos : 0 < Pstar a := lt_of_lt_of_le (by positivity) (Pstar_bounds ha1).1
  have hPs_lo : 99 / 100 * Pstar a ≤ Ps :=
    (le_div_iff₀ hPst_pos).mp (by linarith only [(abs_le.mp hrat_Ps).1])
  have hPs_hi : Ps ≤ 101 / 100 * Pstar a :=
    (div_le_iff₀ hPst_pos).mp (by linarith only [(abs_le.mp hrat_Ps).2])
  have hPs4_lo : 99 / 100 * Pstar a ≤ Ps4 :=
    (le_div_iff₀ hPst_pos).mp (by linarith only [(abs_le.mp hrat_Ps4).1])
  have hPs4_hi : Ps4 ≤ 101 / 100 * Pstar a :=
    (div_le_iff₀ hPst_pos).mp (by linarith only [(abs_le.mp hrat_Ps4).2])
  have hlamS_asymp_Ps : |lamS * ((1 - ν) * Ps / a ^ 4) + 1| ≤ 1 / 2 := by
    have hdiff_P : |Ps / Ps4 - 1| ≤ 2 / 99 := by
      rw [abs_le]
      constructor
      · rw [le_sub_iff_add_le, le_div_iff₀ hPs4]; nlinarith only [hPs_lo, hPs4_hi, hPst_pos]
      · rw [sub_le_iff_le_add, div_le_iff₀ hPs4]; nlinarith only [hPs_hi, hPs4_lo, hPst_pos]
    set X4 := lamS * ((1 - ν) * Ps4 / a ^ 4)
    have hX4_abs : |X4| ≤ 5 / 4 := by
      have h1 := abs_le.mp hlamS_asymp
      exact abs_le.mpr ⟨by linarith only [h1.1], by linarith only [h1.2]⟩
    have heq : lamS * ((1 - ν) * Ps / a ^ 4) + 1 = (X4 + 1) + X4 * (Ps / Ps4 - 1) := by
      dsimp only [X4]; field_simp; ring
    rw [heq]
    calc |(X4 + 1) + X4 * (Ps / Ps4 - 1)|
        ≤ |X4 + 1| + |X4 * (Ps / Ps4 - 1)| := abs_add_le _ _
      _ = |X4 + 1| + |X4| * |Ps / Ps4 - 1| := by rw [abs_mul]
      _ ≤ 1 / 4 + (5 / 4) * (2 / 99) :=
          add_le_add hlamS_asymp (mul_le_mul hX4_abs hdiff_P (abs_nonneg _) (by norm_num))
      _ ≤ 1 / 2 := by norm_num
  have hlamS_le1 : |lamS| ≤ 1 := by
    have h1 := hA_lam_at
    have hP_lo := (Pstar_bounds ha1).1
    have hsa1 : 1 ≤ Real.sqrt a := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ha1
    have hPst_a4 : 4 / (1 - ν) * a ^ 4 ≤ Pstar a := by
      have h2 : Real.exp (a / 2) ≤ Pstar a := by
        calc Real.exp (a / 2) = 1 * Real.exp (a / 2) := (one_mul _).symm
          _ ≤ Real.sqrt a * Real.exp (a / 2) :=
              mul_le_mul_of_nonneg_right hsa1 (Real.exp_pos _).le
          _ ≤ Pstar a := hP_lo
      exact h1.trans h2
    have hfac_ge2 : 2 ≤ (1 - ν) * Ps / a ^ 4 := by
      rw [le_div_iff₀ (pow_pos ha 4)]
      have h2 : 4 * a ^ 4 ≤ (1 - ν) * Pstar a := by
        have := mul_le_mul_of_nonneg_left hPst_a4 h1ν.le
        rw [← mul_assoc, mul_div_cancel₀ _ h1ν.ne'] at this; exact this
      nlinarith only [h2, hPs_lo, h1ν, pow_pos ha 4]
    have hprod_le : |lamS| * ((1 - ν) * Ps / a ^ 4) ≤ 3 / 2 := by
      have h2 := (abs_le.mp hlamS_asymp_Ps).1
      have habs : |lamS| = -lamS := abs_of_neg hlamS_neg
      rw [habs]; linarith only [h2]
    nlinarith only [hfac_ge2, hprod_le, abs_nonneg lamS]
  -- 3 & 4. Mode local bounds (`centralspacev4:localmodes`) and physical first-derivative norms
  set Z_strip := max (K_strip * Real.log Ps) 1
  have hZstrip1 : 1 ≤ Z_strip := le_max_right _ _
  set p := xof Ps innerC0 (-Z_strip)
  set q := xof Ps innerC0 Z_strip
  have hp0 : 0 < p := by
    dsimp only [p, xof]
    have h1 : -(1 / 2 : ℝ) ≤ (-Z_strip - innerC0) / Ps := by
      rw [le_div_iff₀ hPs0]; linarith only [hstrip_loc, le_abs_self innerC0, hPs0]
    linarith only [h1]
  have hq32 : q ≤ 3 / 2 := by
    dsimp only [q, xof]
    have h1 : (Z_strip - innerC0) / Ps ≤ 1 / 2 := by
      rw [div_le_iff₀ hPs0]; linarith only [hstrip_loc, neg_abs_le innerC0, hPs0]
    linarith only [h1]
  have hpq : 1 / Ps ≤ q - p := by
    have hdiff : q - p = 2 * Z_strip / Ps := by dsimp only [p, q, xof]; ring
    rw [hdiff]
    exact div_le_div_of_nonneg_right (by linarith only [hZstrip1]) hPs0.le
  have hη_of_Icc : ∀ t ∈ Icc p q, ∃ η' : ℝ, |η'| ≤ Z_strip ∧ xof Ps innerC0 η' = t := by
    intro t ht
    dsimp only [p, q, xof] at ht
    refine ⟨innerC0 + Ps * (t - 1), ?_, by unfold xof; field_simp; ring⟩
    have hlo : -Z_strip ≤ innerC0 + Ps * (t - 1) := by
      have h1 : (-Z_strip - innerC0) / Ps ≤ t - 1 := by linarith only [ht.1]
      have h2 := (div_le_iff₀ hPs0).mp h1; linarith only [h2]
    have hhi : innerC0 + Ps * (t - 1) ≤ Z_strip := by
      have h1 : t - 1 ≤ (Z_strip - innerC0) / Ps := by linarith only [ht.2]
      have h2 := (le_div_iff₀ hPs0).mp h1; linarith only [h2]
    exact abs_le.mpr ⟨hlo, hhi⟩
  -- `φS` value, derivative, and `formNormSq` bounds
  have hφS_strip_val : ∀ t ∈ Icc p q,
      ‖ouRep ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 t‖ ≤ C_mode * (a + 1) ^ 22 ∧
      ‖ouRep ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 t‖ ≤ C_mode * (a + 1) ^ 22 := by
    intro t ht
    obtain ⟨η', hη', hxt⟩ := hη_of_Icc t ht
    have h1 := (hPis_wide (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))).2.2.2.2 η' hη'
    rw [hPis_φS, hφS_norm, mul_one, hxt] at h1
    have hc : r / (1 - r) * K_loc ≤ C_mode := le_max_left _ _
    have hpow22 : (a + 1) ^ 20 ≤ (a + 1) ^ 22 := pow_le_pow_right₀ hA1 (by norm_num)
    exact ⟨h1.1.trans (mul_le_mul hc hpow22 (by positivity) hCmode0),
      h1.2.trans (mul_le_mul hc hpow22 (by positivity) hCmode0)⟩
  have hφS_strip_deriv := coupled_eig_deriv_strip_bound Pr ha hν1 hν2.le hμ0 hμ1 hPEc hPFc
    φS (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hlamS_le1) hφS_eig
    (by linarith only [h6a_Ps, ha800]) h6a_Ps (fun t _ => hE_Ps2 t) (fun t _ => hF_400 t)
    hp0 hq32 hpq (by positivity) hφS_strip_val
  have hφS_modes : ∀ η : ℝ, |η| ≤ K_strip * Real.log Ps →
      ‖ouRep ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 η)‖ +
      ‖ouRep ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof Ps innerC0 η)‖ +
      ‖ouRepD ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 η) / (Ps : ℂ)‖ +
      ‖ouRepD ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof Ps innerC0 η) / (Ps : ℂ)‖ ≤
        N_mode * (a + 1) ^ 22 := by
    intro η hη
    have hηZ : |η| ≤ Z_strip := hη.trans (le_max_left _ _)
    have hxt : xof Ps innerC0 η ∈ Icc p q := by
      have hab := abs_le.mp hηZ
      constructor
      · dsimp only [p, xof]
        have := div_le_div_of_nonneg_right (show -Z_strip - innerC0 ≤ η - innerC0 by linarith only [hab.1]) hPs0.le
        linarith only [this]
      · dsimp only [q, xof]
        have := div_le_div_of_nonneg_right (show η - innerC0 ≤ Z_strip - innerC0 by linarith only [hab.2]) hPs0.le
        linarith only [this]
    have hv := hφS_strip_val _ hxt
    have hd := hφS_strip_deriv _ hxt
    dsimp only [N_mode]
    linarith only [hv.1, hv.2, hd.1, hd.2]
  have hφS_form :
      formNormSq ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 ≤ (N_D * (a + 1) ^ 17) ^ 2 ∧
      formNormSq ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 ≤ (N_D * (a + 1) ^ 17) ^ 2 := by
    have h1 := hPis_wide (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))
    rw [hPis_φS, hφS_norm, one_pow, mul_one] at h1
    have hle : r / (1 - r) * K_D * (a + 1) ^ 15 ≤ N_D * (a + 1) ^ 17 :=
      mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ hA1 (by norm_num)) (by positivity) hND0
    have hsq : (r / (1 - r) * K_D * (a + 1) ^ 15) ^ 2 ≤ (N_D * (a + 1) ^ 17) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hle 2
    exact ⟨h1.2.2.1.trans hsq, h1.2.2.2.1.trans hsq⟩
  -- `φA` value, derivative, and `formNormSq` bounds
  have hφA_strip_val : ∀ t ∈ Icc p q,
      ‖ouRep ha (φA5 : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 t‖ ≤ C_mode * (a + 1) ^ 22 ∧
      ‖ouRep ha (φA5 : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 t‖ ≤ C_mode * (a + 1) ^ 22 := by
    intro t ht
    obtain ⟨η', hη', hxt⟩ := hη_of_Icc t ht
    have h1 := (hPia_wide (φA5 : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))).2.2.2.2 η' hη'
    rw [hPia_φA, hxt] at h1
    have hc : K_loc * (a + 1) ^ 20 * ‖(φA5 : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤
        C_mode * (a + 1) ^ 22 := by
      calc K_loc * (a + 1) ^ 20 * ‖(φA5 : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖
          ≤ K_loc * (a + 1) ^ 20 * (KN * (a + 1) ^ 2) :=
            mul_le_mul_of_nonneg_left hφA_hi (by positivity)
        _ = (KN * K_loc) * (a + 1) ^ 22 := by ring
        _ ≤ C_mode * (a + 1) ^ 22 := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    exact ⟨h1.1.trans hc, h1.2.trans hc⟩
  have hφA_strip_deriv := coupled_eig_deriv_strip_bound Pr ha hν1 hν2.le hμ0 hμ1 hPEc hPFc
    φA5 (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hlamA_le1) hφA_eig
    (by linarith only [h6a_Ps, ha800]) h6a_Ps (fun t _ => hE_Ps2 t) (fun t _ => hF_400 t)
    hp0 hq32 hpq (by positivity) hφA_strip_val
  have hφA_modes : ∀ η : ℝ, |η| ≤ K_strip * Real.log Ps →
      ‖ouRep ha (φA5 : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 η)‖ +
      ‖ouRep ha (φA5 : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof Ps innerC0 η)‖ +
      ‖ouRepD ha (φA5 : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 η) / (Ps : ℂ)‖ +
      ‖ouRepD ha (φA5 : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof Ps innerC0 η) / (Ps : ℂ)‖ ≤
        N_mode * (a + 1) ^ 22 := by
    intro η hη
    have hηZ : |η| ≤ Z_strip := hη.trans (le_max_left _ _)
    have hxt : xof Ps innerC0 η ∈ Icc p q := by
      have hab := abs_le.mp hηZ
      constructor
      · dsimp only [p, xof]
        have := div_le_div_of_nonneg_right (show -Z_strip - innerC0 ≤ η - innerC0 by linarith only [hab.1]) hPs0.le
        linarith only [this]
      · dsimp only [q, xof]
        have := div_le_div_of_nonneg_right (show η - innerC0 ≤ Z_strip - innerC0 by linarith only [hab.2]) hPs0.le
        linarith only [this]
    have hv := hφA_strip_val _ hxt
    have hd := hφA_strip_deriv _ hxt
    dsimp only [N_mode]
    linarith only [hv.1, hv.2, hd.1, hd.2]
  have hφA_form :
      formNormSq ha (φA5 : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 ≤ (N_D * (a + 1) ^ 17) ^ 2 ∧
      formNormSq ha (φA5 : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 ≤ (N_D * (a + 1) ^ 17) ^ 2 := by
    have h1 := hPia_wide (φA5 : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))
    rw [hPia_φA] at h1
    have hsq : (K_D * (a + 1) ^ 15) ^ 2 * ‖(φA5 : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ^ 2 ≤
        (N_D * (a + 1) ^ 17) ^ 2 := by
      have hφ2 : ‖(φA5 : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ^ 2 ≤ (KN * (a + 1) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hφA_hi 2
      calc (K_D * (a + 1) ^ 15) ^ 2 * ‖(φA5 : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ^ 2
          ≤ (K_D * (a + 1) ^ 15) ^ 2 * (KN * (a + 1) ^ 2) ^ 2 :=
            mul_le_mul_of_nonneg_left hφ2 (sq_nonneg _)
        _ = (KN * K_D * (a + 1) ^ 17) ^ 2 := by ring
        _ ≤ (N_D * (a + 1) ^ 17) ^ 2 :=
            pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) 2
    exact ⟨h1.2.2.1.trans hsq, h1.2.2.2.1.trans hsq⟩
  -- Assemble `centralspacev4_local_at` conclusions
  refine ⟨φS, hlamS_le1, hlamS_asymp_Ps, hφS_eig, hφS_norm, hφS_real, hPis_φS, hφA_eig, hψAP,
    ?_, ?_, ?_, ?_, hφS_modes, hφA_modes, hφS_form.1, hφS_form.2, hφA_form.1, hφA_form.2⟩
  · intro z hz
    have h0 := hres_s_wide z hz
    refine ⟨h0.1, fun g => ?_⟩
    have h00 := h0.2 g 0 h0_strip
    exact ⟨h00.1, h00.2.1, h00.2.2.2.2.1, h00.2.2.2.2.2, fun η hη =>
      let h1 := h0.2 g η (hη.trans (le_max_left _ _))
      ⟨h1.2.2.1, h1.2.2.2.1⟩⟩
  · intro z hz
    have h0 := hres_a_wide z hz
    refine ⟨h0.1, fun g => ?_⟩
    have h00 := h0.2 g 0 h0_strip
    exact ⟨h00.1, h00.2.1, h00.2.2.2.2.1, h00.2.2.2.2.2, fun η hη =>
      let h1 := h0.2 g η (hη.trans (le_max_left _ _))
      ⟨h1.2.2.1, h1.2.2.2.1⟩⟩
  · intro g
    have h0 := hPis_wide g
    exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, fun η hη => h0.2.2.2.2 η (hη.trans (le_max_left _ _))⟩
  · intro g
    have h0 := hPia_wide g
    exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, fun η hη => h0.2.2.2.2 η (hη.trans (le_max_left _ _))⟩

set_option maxHeartbeats 3200000 in
/-- **Lemma `centralspacev4:local` (COMPLETE statement for the constructed family)**:
for every fixed `ν ∈ [1/2, 1)`, `N₀ ≥ pocketN0`, `0 < r ≤ 1/4`, and `K_strip ≥ 0`, there are
constants `K_loc, K_D, N_mode, N_D, KA, KN ≥ 0` and `β₀` such that for all `β ≥ β₀`, on a single
constructed-family profile `Pr`, resolvent `R`, scale `Ps`, eigenvalues `lamS, lamA`, real
normalized central columns `φS` (`‖φS‖ = 1`) and `φA` (`φ_{A,u}(0) = 1`), and dual row `ψA`:

1. **`centralspacev4:localresolvent`**: on BOTH shrinking contours (weak circle
   `C_s = sphere (pocketZ0 a ν) (r ‖pocketZ0 a ν‖)` and amplitude circle
   `C_amp = sphere 0 (2 a N₀ / ℰ_a)`),
   `‖ouRep (R z g).i (x(η))‖ ≤ (K_loc (a + 1)²⁰ / ‖z‖) ‖g‖` (`i = 1, 2`) for all `|η| ≤ K_strip log Ps`;
2. **Physical Gaussian first-derivative resolvent & projection bounds**: on BOTH shrinking contours,
   `formNormSq (R z g).i ≤ (K_D (a + 1)¹⁵ / ‖z‖)² ‖g‖²` (`i = 1, 2`), and for the two central Riesz
   projections `Π_s`, `Π_amp`,
   `‖ouRep (Π_i g).j (x(η))‖ ≤ C_i (a + 1)²⁰ ‖g‖` and `formNormSq (Π_i g).j ≤ (D_i (a + 1)¹⁵)² ‖g‖²`;
3. **`centralspacev4:localmodes`**: for BOTH normalized real central columns `φ_s` and `φ_amp`,
   uniformly on `|η| ≤ K_strip log Ps`,
   `‖ouRep φ_i.1 (x(η))‖ + ‖ouRep φ_i.2 (x(η))‖ + ‖ouRepD φ_i.1 (x(η)) / Ps‖ + ‖ouRepD φ_i.2 (x(η)) / Ps‖ ≤ N_mode (a + 1)²²`;
4. **Polynomial physical Gaussian first-derivative norms of the central columns**:
   `formNormSq φ_i.1 ≤ (N_D (a + 1)¹⁷)²` and `formNormSq φ_i.2 ≤ (N_D (a + 1)¹⁷)²` for BOTH `i ∈ {s, amp}`. -/
theorem centralspacev4_local_family (hF : ColdFamily K K') {ν N₀ r K_strip : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4) (hK_strip : 0 ≤ K_strip) :
    ∃ K_loc K_D N_mode N_D KA KN : ℝ,
      0 ≤ K_loc ∧ 0 ≤ K_D ∧ 0 ≤ N_mode ∧ 0 ≤ N_D ∧ 0 ≤ KA ∧ 0 ≤ KN ∧
      ∃ β₀ : ℝ, ∀ β ≥ β₀,
        ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile)
          (R : ℂ → ((Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
            (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))))
          (Ps lamS lamA : ℝ)
          (φS φA : (ouDomain ha).prod (ouDomain ha))
          (ψA : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ),
          -- Profile & scale
          Pr.E = profE K K' β ν (mZero K K' β ν) ∧
          Pr.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
          (∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
            asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
          Continuous Pr.E ∧ Continuous Pr.F ∧ 800 ≤ (mZero K K' β ν).2.2.2.1 ∧ 0 < Ps ∧
          |Ps / Pstar (mZero K K' β ν).2.2.2.1 - 1| ≤ 10 ^ 28 * (2 * cutZ β ^ 2 / β) ∧
          (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
              asmW K K' β ν (mZero K K' β ν) ξm) ∧ Ps = asmP K K' β ν (mZero K K' β ν) ξm) ∧
          IsResolventOn (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
              (Pr.Rm (ν := ν) (by linarith)))
            (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
              (Pr.Rm (ν := ν) (by linarith)))) R ∧
          -- Eigenvalues & normalized real central columns `φS`, `φA`
          lamS < 0 ∧ |lamS| ≤ 1 ∧ |lamS * ((1 - ν) * Ps / (mZero K K' β ν).2.2.2.1 ^ 4) + 1| ≤ 1 / 2 ∧
          coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
            (Pr.Rm (ν := ν) (by linarith)) φS = (lamS : ℂ) •
            (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ∧
          ‖(φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ = 1 ∧
          star (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = φS ∧
          rieszP R (pocketZ0 (mZero K K' β ν).2.2.2.1 ν)
              (r * ‖pocketZ0 (mZero K K' β ν).2.2.2.1 ν‖)
              (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = φS ∧
          |lamA| ≤ KA * ((mZero K K' β ν).2.2.2.1 + 1) ^ 21 * Pr.μ ∧
          |lamA| < 2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2) ∧
          2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2) ≤
            12 * N₀ * (mZero K K' β ν).2.2.2.1 ^ 2 / Ps ∧
          |lamA| ≤ 1 ∧
          coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
            (Pr.Rm (ν := ν) (by linarith)) φA = (lamA : ℂ) •
            (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ∧
          ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 0 = 1 ∧
          1 / (12 * ((mZero K K' β ν).2.2.2.1 + 1)) ≤
            ‖(φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ∧
          ‖(φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ≤
            KN * ((mZero K K' β ν).2.2.2.1 + 1) ^ 2 ∧
          star (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = φA ∧
          ψA (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = 1 ∧
          (∀ g, rieszP R 0 (2 * (mZero K K' β ν).2.2.2.1 * N₀ /
              kumG ((mZero K K' β ν).2.2.2.1 / 2)) g =
            ψA g • (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) ∧
          ‖ψA‖ ≤ KN * ((mZero K K' β ν).2.2.2.1 + 1) ^ 19 ∧
          -- 1. `centralspacev4:localresolvent` & physical first-derivative resolvent bounds on BOTH contours
          (∀ z ∈ sphere (pocketZ0 (mZero K K' β ν).2.2.2.1 ν)
              (r * ‖pocketZ0 (mZero K K' β ν).2.2.2.1 ν‖),
            z ∈ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
              (Pr.Rm (ν := ν) (by linarith))) ∧
            ∀ (g : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)),
              (R z g).1 ∈ formDomain ha ∧ (R z g).2 ∈ formDomain ha ∧
              formNormSq ha (R z g).1 ≤ (K_D * ((mZero K K' β ν).2.2.2.1 + 1) ^ 15 / ‖z‖) ^ 2 * ‖g‖ ^ 2 ∧
              formNormSq ha (R z g).2 ≤ (K_D * ((mZero K K' β ν).2.2.2.1 + 1) ^ 15 / ‖z‖) ^ 2 * ‖g‖ ^ 2 ∧
              ∀ η : ℝ, |η| ≤ K_strip * Real.log Ps →
                ‖ouRep ha (R z g).1 (xof Ps innerC0 η)‖ ≤
                  K_loc * ((mZero K K' β ν).2.2.2.1 + 1) ^ 20 / ‖z‖ * ‖g‖ ∧
                ‖ouRep ha (R z g).2 (xof Ps innerC0 η)‖ ≤
                  K_loc * ((mZero K K' β ν).2.2.2.1 + 1) ^ 20 / ‖z‖ * ‖g‖) ∧
          (∀ z ∈ sphere (0 : ℂ) (2 * (mZero K K' β ν).2.2.2.1 * N₀ /
              kumG ((mZero K K' β ν).2.2.2.1 / 2)),
            z ∈ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
              (Pr.Rm (ν := ν) (by linarith))) ∧
            ∀ (g : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)),
              (R z g).1 ∈ formDomain ha ∧ (R z g).2 ∈ formDomain ha ∧
              formNormSq ha (R z g).1 ≤ (K_D * ((mZero K K' β ν).2.2.2.1 + 1) ^ 15 / ‖z‖) ^ 2 * ‖g‖ ^ 2 ∧
              formNormSq ha (R z g).2 ≤ (K_D * ((mZero K K' β ν).2.2.2.1 + 1) ^ 15 / ‖z‖) ^ 2 * ‖g‖ ^ 2 ∧
              ∀ η : ℝ, |η| ≤ K_strip * Real.log Ps →
                ‖ouRep ha (R z g).1 (xof Ps innerC0 η)‖ ≤
                  K_loc * ((mZero K K' β ν).2.2.2.1 + 1) ^ 20 / ‖z‖ * ‖g‖ ∧
                ‖ouRep ha (R z g).2 (xof Ps innerC0 η)‖ ≤
                  K_loc * ((mZero K K' β ν).2.2.2.1 + 1) ^ 20 / ‖z‖ * ‖g‖) ∧
          -- 2. Local & physical first-derivative bounds on the Riesz projections `Π_s`, `Π_amp`
          (∀ g : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1),
            (rieszP R (pocketZ0 (mZero K K' β ν).2.2.2.1 ν)
              (r * ‖pocketZ0 (mZero K K' β ν).2.2.2.1 ν‖) g).1 ∈ formDomain ha ∧
            (rieszP R (pocketZ0 (mZero K K' β ν).2.2.2.1 ν)
              (r * ‖pocketZ0 (mZero K K' β ν).2.2.2.1 ν‖) g).2 ∈ formDomain ha ∧
            formNormSq ha (rieszP R (pocketZ0 (mZero K K' β ν).2.2.2.1 ν)
              (r * ‖pocketZ0 (mZero K K' β ν).2.2.2.1 ν‖) g).1 ≤
              (r / (1 - r) * K_D * ((mZero K K' β ν).2.2.2.1 + 1) ^ 15) ^ 2 * ‖g‖ ^ 2 ∧
            formNormSq ha (rieszP R (pocketZ0 (mZero K K' β ν).2.2.2.1 ν)
              (r * ‖pocketZ0 (mZero K K' β ν).2.2.2.1 ν‖) g).2 ≤
              (r / (1 - r) * K_D * ((mZero K K' β ν).2.2.2.1 + 1) ^ 15) ^ 2 * ‖g‖ ^ 2 ∧
            ∀ η : ℝ, |η| ≤ K_strip * Real.log Ps →
              ‖ouRep ha (rieszP R (pocketZ0 (mZero K K' β ν).2.2.2.1 ν)
                (r * ‖pocketZ0 (mZero K K' β ν).2.2.2.1 ν‖) g).1 (xof Ps innerC0 η)‖ ≤
                r / (1 - r) * K_loc * ((mZero K K' β ν).2.2.2.1 + 1) ^ 20 * ‖g‖ ∧
              ‖ouRep ha (rieszP R (pocketZ0 (mZero K K' β ν).2.2.2.1 ν)
                (r * ‖pocketZ0 (mZero K K' β ν).2.2.2.1 ν‖) g).2 (xof Ps innerC0 η)‖ ≤
                r / (1 - r) * K_loc * ((mZero K K' β ν).2.2.2.1 + 1) ^ 20 * ‖g‖) ∧
          (∀ g : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1),
            (rieszP R 0 (2 * (mZero K K' β ν).2.2.2.1 * N₀ /
              kumG ((mZero K K' β ν).2.2.2.1 / 2)) g).1 ∈ formDomain ha ∧
            (rieszP R 0 (2 * (mZero K K' β ν).2.2.2.1 * N₀ /
              kumG ((mZero K K' β ν).2.2.2.1 / 2)) g).2 ∈ formDomain ha ∧
            formNormSq ha (rieszP R 0 (2 * (mZero K K' β ν).2.2.2.1 * N₀ /
              kumG ((mZero K K' β ν).2.2.2.1 / 2)) g).1 ≤
              (K_D * ((mZero K K' β ν).2.2.2.1 + 1) ^ 15) ^ 2 * ‖g‖ ^ 2 ∧
            formNormSq ha (rieszP R 0 (2 * (mZero K K' β ν).2.2.2.1 * N₀ /
              kumG ((mZero K K' β ν).2.2.2.1 / 2)) g).2 ≤
              (K_D * ((mZero K K' β ν).2.2.2.1 + 1) ^ 15) ^ 2 * ‖g‖ ^ 2 ∧
            ∀ η : ℝ, |η| ≤ K_strip * Real.log Ps →
              ‖ouRep ha (rieszP R 0 (2 * (mZero K K' β ν).2.2.2.1 * N₀ /
                kumG ((mZero K K' β ν).2.2.2.1 / 2)) g).1 (xof Ps innerC0 η)‖ ≤
                K_loc * ((mZero K K' β ν).2.2.2.1 + 1) ^ 20 * ‖g‖ ∧
              ‖ouRep ha (rieszP R 0 (2 * (mZero K K' β ν).2.2.2.1 * N₀ /
                kumG ((mZero K K' β ν).2.2.2.1 / 2)) g).2 (xof Ps innerC0 η)‖ ≤
                K_loc * ((mZero K K' β ν).2.2.2.1 + 1) ^ 20 * ‖g‖) ∧
          -- 3. `centralspacev4:localmodes` for BOTH `φS` and `φA`
          (∀ η : ℝ, |η| ≤ K_strip * Real.log Ps →
            ‖ouRep ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 (xof Ps innerC0 η)‖ +
            ‖ouRep ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 (xof Ps innerC0 η)‖ +
            ‖ouRepD ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 (xof Ps innerC0 η) / (Ps : ℂ)‖ +
            ‖ouRepD ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 (xof Ps innerC0 η) / (Ps : ℂ)‖ ≤
              N_mode * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22) ∧
          (∀ η : ℝ, |η| ≤ K_strip * Real.log Ps →
            ‖ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 (xof Ps innerC0 η)‖ +
            ‖ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 (xof Ps innerC0 η)‖ +
            ‖ouRepD ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 (xof Ps innerC0 η) / (Ps : ℂ)‖ +
            ‖ouRepD ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 (xof Ps innerC0 η) / (Ps : ℂ)‖ ≤
              N_mode * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22) ∧
          -- 4. Polynomial physical Gaussian first-derivative norms of BOTH `φS` and `φA`
          formNormSq ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 ≤
            (N_D * ((mZero K K' β ν).2.2.2.1 + 1) ^ 17) ^ 2 ∧
          formNormSq ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 ≤
            (N_D * ((mZero K K' β ν).2.2.2.1 + 1) ^ 17) ^ 2 ∧
          formNormSq ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 ≤
            (N_D * ((mZero K K' β ν).2.2.2.1 + 1) ^ 17) ^ 2 ∧
          formNormSq ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 ≤
            (N_D * ((mZero K K' β ν).2.2.2.1 + 1) ^ 17) ^ 2 := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hN₀4 : 4 ≤ N₀ := le_trans four_le_pocketN0 hN₀
  have h1ν : 0 < 1 - ν := by linarith only [hν2]
  obtain ⟨K_loc, K_D, _, _, _, hKloc0, hKD0, _, _, _, β₁, hann⟩ :=
    centralspacev4_pocket_annulus_family hF hν1 hν2 hK_strip
  obtain ⟨A_c, -, hAc⟩ := pocket_circles_uniform hν1 hν2 hN₀ hr0 hr
  obtain ⟨A_g, -, hAg⟩ := pocket_geometry hν1 hν2 hN₀4
  obtain ⟨β₂, hfuel⟩ := fuelcommonv4_family_uniform hF
  obtain ⟨β₃, hranks⟩ := pocketv4_two_ranks_family hF hν1 hν2 hN₀ hr0 hr
  obtain ⟨β₄, htwo⟩ := pocketv4_two_family hF hν1 hν2 hN₀ (ρ := 1 / 32) (ε := 1 / 4)
    (by norm_num) le_rfl (by norm_num)
  obtain ⟨KA, KN, hKA0, hKN0, β₅, hamp⟩ := ampv4_normal_family hF hν1 hν2 hN₀
  obtain ⟨β₆, hse⟩ := scale_error_eventually (by norm_num : (0 : ℝ) < 1 / 100)
  obtain ⟨A_amp, hA_amp⟩ := pocket_amp_scale (by linarith only [hN₀4] : (0 : ℝ) ≤ N₀)
  obtain ⟨A_lam, hA_lam⟩ := eventually_pow_le_exp_half 4 (c := 4 / (1 - ν)) (by positivity)
  set N_mode : ℝ := 6466 * max (r / (1 - r) * K_loc) (KN * K_loc)
  set N_D : ℝ := max (r / (1 - r) * K_D) (KN * K_D)
  have hNmode0 : 0 ≤ N_mode := mul_nonneg (by norm_num) (le_max_of_le_right (mul_nonneg hKN0 hKloc0))
  have hND0 : 0 ≤ N_D := le_max_of_le_right (mul_nonneg hKN0 hKD0)
  refine ⟨K_loc, K_D, N_mode, N_D, KA, KN, hKloc0, hKD0, hNmode0, hND0, hKA0, hKN0,
    max (max (max β₁ β₂) (max β₃ β₄)) (max (max β₅ β₆)
      (Real.exp (max (max A_c A_g) (max (max A_amp A_lam) 1)))), fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβ₁, hβ₂⟩, hβ₃, hβ₄⟩, ⟨hβ₅, hβ₆⟩, hβe⟩ := hβ
  have hβ0 : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβe
  obtain ⟨ha, Pr, Γ, Φ, R, Ps, hPs0, hPE, hPμ, hPF, hPEc, hPFc, hμ0, hμ1, hμE, ha800, hla,
    _, _, h6a_Ps, hE_Ps2, hF_400, hstrip_loc, hratio, hξ, HΓ, HΦ, HR, hredb, hpoint⟩ :=
    hann β hβ₁
  obtain ⟨_, _, _, _, _, H, -, -, -⟩ := hfuel β hβ₂ ν hνI
  obtain ⟨_, Pr3, R3, _, hPE3, hPμ3, hPF3, _, _, _, HR3, hR3d, hR3o, hR3c, s1_3, k1_3,
    _, _, _, _⟩ := hranks β hβ₃
  obtain ⟨_, Pr4, _, Ps4, lamS, _, hPE4, hPμ4, hPF4, hPs4, hratio4, _, _, hlamS_neg,
    hlamS_asymp, _, _, _, hlamS_u4, _, _, _, _, _, _, _, _, _, _⟩ := htwo β hβ₄
  obtain ⟨_, Pr5, R5, lamA, φA5, ψA5, hPE5, hPμ5, hPF5, HR5, _, hφA_eig5, hφA0, hφA_lo,
    hφA_hi, hψA1, hψAP5, hψAn, hlamA_μ, hφA_real, hlamA_lt, _, hlamA_le1, _, _, _⟩ := hamp β hβ₅
  have haA' : max (max A_c A_g) (max (max A_amp A_lam) 1) ≤ (mZero K K' β ν).2.2.2.1 :=
    ((Real.le_log_iff_exp_le hβ0).mpr hβe).trans hla
  have hAc_a : A_c ≤ (mZero K K' β ν).2.2.2.1 :=
    (le_max_left _ _).trans ((le_max_left _ _).trans haA')
  have hAg_a : A_g ≤ (mZero K K' β ν).2.2.2.1 :=
    (le_max_right _ _).trans ((le_max_left _ _).trans haA')
  have hAamp_a : A_amp ≤ (mZero K K' β ν).2.2.2.1 :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans haA'))
  have hAlam_a : A_lam ≤ (mZero K K' β ν).2.2.2.1 :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans haA'))
  have hse_β : 10 ^ 28 * (2 * cutZ β ^ 2 / β) ≤ 1 / 100 := hse β hβ₆
  have hrat_Ps : |Ps / Pstar (mZero K K' β ν).2.2.2.1 - 1| ≤ 1 / 100 := hratio.trans hse_β
  have hrat_Ps4 : |Ps4 / Pstar (mZero K K' β ν).2.2.2.1 - 1| ≤ 1 / 100 := hratio4.trans hse_β
  have hra_Ps : 2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2) ≤
      12 * N₀ * (mZero K K' β ν).2.2.2.1 ^ 2 / Ps :=
    hA_amp (mZero K K' β ν).2.2.2.1 hAamp_a Ps hPs0 (hrat_Ps.trans (by norm_num))
  have hVm : Pr.Vm.f = fun x => mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 -
      profE K K' β ν (mZero K K' β ν) x := by
    funext x; show Pr.μ - Pr.E x = _; rw [hPE, hPμ]
  have hΦne : ∀ z : ℂ, -((mZero K K' β ν).2.2.2.1 / 16) ≤ z.re → z ≠ 0 →
      z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) :=
    fun z h1 h2 => mem_nonEig_commonLin ha hν1 hν2.le H Pr.Vm hVm h1 h2
  have hΦrank : ∀ ρ : ℝ, 0 < ρ → ρ < (mZero K K' β ν).2.2.2.1 / 16 →
      Module.finrank ℂ (LinearMap.range (rieszP Φ 0 ρ :
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →ₗ[ℂ]
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) = 1 := by
    intro ρ hρ0 hρ
    rw [rieszP_fuel_eq H Pr.Vm hVm HΦ hρ0 hρ]; exact finrank_range_commonProj H
  obtain ⟨Γ', HΓ', hΓ'd, hΓo, -⟩ := thermal_resolvent_family ha
  obtain ⟨Φ', HΦ', hΦ'd, hΦo, -⟩ := fuel_resolvent_family ha hν1 hν2.le Pr.Vm
  have hΓd : DifferentiableOn ℂ Γ (nonEig (ouGenLin ha)) :=
    hΓ'd.congr fun z hz => HΓ.eq_of_isResolventOn HΓ' hz
  have hΦd : DifferentiableOn ℂ Φ (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) :=
    hΦ'd.congr fun z hz => HΦ.eq_of_isResolventOn HΦ' hz
  obtain ⟨c1, -, c3⟩ := hAc (mZero K K' β ν).2.2.2.1 ha hAc_a Pr hμ0 hμE HΓ hΓd hΓo hΦd hΦo
    hΦne hΦrank (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs0) hredb
  obtain ⟨hz₀pos, hball, hrapos, -, hamp_g⟩ := hAg (mZero K K' β ν).2.2.2.1 hAg_a
  obtain ⟨φS, hlamS_le1, hlamS_asymp_Ps, hφS_eig, hφS_norm, hφS_real, hPis_φS, hφA_eig, hψAP,
    hres_s, hres_a, hPis, hPia, hφS_modes, hφA_modes, hφS_f1, hφS_f2, hφA_f1, hφA_f2⟩ :=
    centralspacev4_local_at hν1 hν2 hr0 hr hKloc0 hKD0 hKN0 ha ha800
      Pr Pr3 Pr4 Pr5
      (hPE.trans hPE3.symm) (hPμ.trans hPμ3.symm) (funext fun x => (hPF x).trans (hPF3 x).symm)
      (hPE.trans hPE4.symm) (hPμ.trans hPμ4.symm) (funext fun x => (hPF x).trans (hPF4 x).symm)
      (hPE.trans hPE5.symm) (hPμ.trans hPμ5.symm) (funext fun x => (hPF x).trans (hPF5 x).symm)
      hPEc hPFc hμ0 hμ1 hPs0 hPs4 h6a_Ps hE_Ps2 hF_400 hstrip_loc hrat_Ps hrat_Ps4
      (hA_lam (mZero K K' β ν).2.2.2.1 hAlam_a) HR HR3 hR3d hR3o hR3c HR5
      s1_3 k1_3 hlamS_neg hlamS_asymp hlamS_u4 φA5 ψA5 hφA_eig5 hφA_hi hψA1 hψAP5 hlamA_le1
      (fun b hb1 hb2 => (hpoint b hb1 hb2).2.2.2)
      (pocket_circle_inverse c1 HΓ HΦ) (pocket_circle_inverse c3 HΓ HΦ)
      hz₀pos (fun z hz => ⟨(hball z hz).2.2.1, (hball z hz).2.2.2⟩)
      hrapos (fun z hz => ⟨(hamp_g z hz).2.2.1, (hamp_g z hz).2.2.2⟩)
  exact ⟨ha, Pr, R, Ps, lamS, lamA, φS, φA5, ψA5, hPE, hPμ, hPF, hPEc, hPFc, ha800, hPs0,
    hratio, hξ, HR, hlamS_neg, hlamS_le1, hlamS_asymp_Ps, hφS_eig, hφS_norm, hφS_real, hPis_φS,
    by rw [hPμ, ← hPμ5]; exact hlamA_μ, hlamA_lt, hra_Ps, hlamA_le1, hφA_eig, hφA0, hφA_lo,
    hφA_hi, hφA_real, hψA1, hψAP, hψAn, hres_s, hres_a, hPis, hPia, hφS_modes, hφA_modes,
    hφS_f1, hφS_f2, hφA_f1, hφA_f2⟩

end CentralSpaceLocal

end ThermoBlowup.CentralSp
