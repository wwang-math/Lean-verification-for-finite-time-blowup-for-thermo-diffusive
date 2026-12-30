/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track A (Part 1): Shared Seam Bridges, A1 (`fimiv7:rawX`), and A2a (`fimiv7:Farow`)

Namespace: `ThermoBlowup.Dyn.Final.A`

This module provides:
1. Shared seam-discharge helpers for `Φ : FinalData ν wPin`:
   - `isPrepFinite_of_poly` and `isPrepFinite_of_bdd_support`,
   - `memLp_complex_of_real` and `memLp_ouMeasure_mono`,
   - `centralspacev4_Fa_rows_final` (N5: Track M `FinM7` + Track S `FinS3c` → literal `Dyn.VIIA.Need.centralspacev4_Fa_rows Φ.PF C`),
   - `central_row_bounds_final_proved` (N9: Track M `FinM8` + Track S `FinS3b` → `M.central_row_bounds_final Φ.PF`),
   - `interior_parts34_final` (N11: Track S `FinS4a/4c` + Track K `FinK5` + Track M `FinM9` → literal `Dyn.VIIA.Need.interior_parts34 Φ.PF C`),
   - `strict_memLp_half_of_final` (strict Gaussian slack `b = a / 2 < a` for all modes, `F_a`, `cutV`, `augU`, `remR`, and `barR` along any `ChartCtx`, discharging Track M's S12 Gaussian-slack guard).
2. **A1 — `#23 fimiv7:rawX`** (`fimiv7_rawX_of_compat''`, **`fimiv7_rawX_final`**):
   Adapts `DynVIIA4.fimiv7_rawX_of` to `Dyn.VI.filteredprepv6_compatibility_statement''` (SEAMS S3)
   and instantiates unconditionally for `Φ.PF` via `FinK5`.
3. **A2a — `#32 fimiv7:Farow`** (`fimiv7_Farow_of_kernelWindow`, **`fimiv7_Farow_final`**):
   Instantiates `DynVIIA5.fimiv7_Farow_of` for `Φ.PF` from `KernelWindow` (and `K.kernelWindow_at_kernelEpsStar`),
   `FinK5`, `FinM7` + `FinS3c`, and `FinS4a`, in clean paper cut order (`C.H = H → K₀ ≤ C.Kin`).
-/
import ThermoBlowup.FinalFamily
import ThermoBlowup.FinStmt1
import ThermoBlowup.FinK5
import ThermoBlowup.FinK7
import ThermoBlowup.FinM7
import ThermoBlowup.FinM8
import ThermoBlowup.FinM9
import ThermoBlowup.FinS3b
import ThermoBlowup.FinS3c
import ThermoBlowup.FinS4a
import ThermoBlowup.FinS4c
import ThermoBlowup.DynVI_1
import ThermoBlowup.DynVI_2
import ThermoBlowup.DynVIIA4
import ThermoBlowup.DynVIIA5
import ThermoBlowup.DynVIIA8

open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff Real

namespace ThermoBlowup.Dyn.Final.A

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.VIIA ThermoBlowup.Dyn.Final

/-! ### Section 1: Shared `IsPrepFinite`, `MemLp`, Track M+S+K Assembly, and Strict `a/2` Helpers -/

/-- Complexification preserves `MemLp 2` on `ouMeasure a`. -/
lemma memLp_complex_of_real {a : ℝ} {f : ℝ → ℝ} (hf : MemLp f 2 (ouMeasure a)) :
    MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a) :=
  Complex.ofRealCLM.comp_memLp' hf

/-- Monotonicity of `MemLp 2 (ouMeasure a)` in the Gaussian exponent `a`. -/
lemma memLp_ouMeasure_mono {a₀ a₁ : ℝ} (hle : a₀ ≤ a₁) {f : ℝ → ℂ}
    (hf : MemLp f 2 (ouMeasure a₀)) : MemLp f 2 (ouMeasure a₁) :=
  S.memLp_ouMeasure_mono hle hf

/-- Any pair `(gu, gv)` with polynomial growth `|gu x| + |gv x| ≤ M * (1 + x)^m` for `m ≤ J`
and `0 ≤ cutPoint K P` satisfies `IsPrepFinite P J K gu gv`. -/
lemma isPrepFinite_of_poly {P J K M : ℝ} {m : ℕ} {gu gv : ℝ → ℝ}
    (hJ : (m : ℝ) ≤ J) (hcut : 0 ≤ cutPoint K P) (hM : 0 ≤ M)
    (hbd : ∀ x ≥ 0, |gu x| + |gv x| ≤ M * (1 + x) ^ m) :
    IsPrepFinite P J K gu gv := by
  refine ⟨⟨M * 4 ^ m, fun x hx => ?_⟩, ⟨M, fun x hx => ?_⟩⟩
  · have h1 : (1 + x) ^ m ≤ 4 ^ m := pow_le_pow_left₀ (by linarith only [hx.1]) (by linarith only [hx.2]) m
    exact (hbd x hx.1).trans (mul_le_mul_of_nonneg_left h1 hM)
  · have hx0 : 0 ≤ x := hcut.trans hx
    have h1x : 1 ≤ 1 + x := by linarith only [hx0]
    have h1x_pos : 0 < 1 + x := by linarith only [hx0]
    have hgu : |gu x| ≤ M * (1 + x) ^ m := (le_add_of_nonneg_right (abs_nonneg _)).trans (hbd x hx0)
    calc (1 + x) ^ (-J) * |gu x|
        ≤ (1 + x) ^ (-J) * (M * (1 + x) ^ m) :=
          mul_le_mul_of_nonneg_left hgu (Real.rpow_nonneg h1x_pos.le _)
      _ = M * ((1 + x) ^ (-J) * (1 + x) ^ (m : ℝ)) := by rw [Real.rpow_natCast]; ring
      _ = M * (1 + x) ^ (-J + (m : ℝ)) := by rw [← Real.rpow_add h1x_pos]
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left
            (Real.rpow_le_one_of_one_le_of_nonpos h1x (by linarith only [hJ])) hM
      _ = M := mul_one M

/-- Any pair `(gu, gv)` bounded by `M` on `[0, Xmax]` and vanishing for `x > Xmax` satisfies
`IsPrepFinite P J K gu gv` whenever `0 ≤ J` and `0 ≤ cutPoint K P`. -/
lemma isPrepFinite_of_bdd_support {P J K Xmax M : ℝ} {gu gv : ℝ → ℝ}
    (hJ : 0 ≤ J) (hcut : 0 ≤ cutPoint K P) (hM : 0 ≤ M)
    (hbd : ∀ x ∈ Icc (0 : ℝ) Xmax, |gu x| + |gv x| ≤ M)
    (hsupp : ∀ x > Xmax, gu x = 0 ∧ gv x = 0) :
    IsPrepFinite P J K gu gv := by
  have hall : ∀ x ≥ 0, |gu x| + |gv x| ≤ M := fun x hx => by
    by_cases hle : x ≤ Xmax
    · exact hbd x ⟨hx, hle⟩
    · obtain ⟨h1, h2⟩ := hsupp x (lt_of_not_ge hle)
      rw [h1, h2, abs_zero, add_zero]; exact hM
  refine isPrepFinite_of_poly (m := 0) (by simpa using hJ) hcut hM fun x hx => ?_
  simpa using hall x hx

/-- **Full literal N5 (`Dyn.VIIA.Need.centralspacev4_Fa_rows Φ.PF C`)** in exact paper cut order
(`0 ≤ H → ∃ K₀, ∀ C, C.H = H → K₀ ≤ C.Kin → ...`), assembling Track M (`FinM7`) and Track S (`FinS3c`). -/
theorem centralspacev4_Fa_rows_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    {H : ℝ} (hH : 0 ≤ H) :
    ∃ K₀ : ℝ, ∀ C : CutsData, C.H = H → K₀ ≤ C.Kin →
      Dyn.VIIA.Need.centralspacev4_Fa_rows Φ.PF C := by
  obtain ⟨K₀, hS⟩ := S.centralspacev4_Fa_rows_static_final Φ H hH
  exact ⟨K₀, fun C hCH hKin => M.centralspacev4_Fa_rows_of_static Φ C (hS C hCH hKin)⟩

/-- **Assembled S12-repaired N9 (`M.central_row_bounds_final Φ.PF`)**, assembling Track M (`FinM8`)
and Track S (`FinS3b`). -/
theorem central_row_bounds_final_proved {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    M.central_row_bounds_final Φ.PF :=
  M.central_row_bounds_final_of_static Φ (S.central_row_bounds_static_final Φ)

/-- **Full literal N11 (`Dyn.VIIA.Need.interior_parts34 Φ.PF C`)** in exact paper cut order
(`6 ≤ H → ∃ K₀, ∀ C, C.H = H → K₀ ≤ C.Kin → ...`), assembling Track S (`FinS4a`, `FinS4c`),
Track K (`FinK5.central_impulse_moments_final`), and Track M (`FinM9`). -/
theorem interior_parts34_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    {H : ℝ} (hH : 6 ≤ H) :
    ∃ K₀ : ℝ, ∀ C : CutsData, C.H = H → K₀ ≤ C.Kin →
      Dyn.VIIA.Need.interior_parts34 Φ.PF C := by
  obtain ⟨K₀, h3s⟩ := S.interior_parts34_part3_static_final Φ hH
  exact ⟨K₀, fun C hCH hKin =>
    S.interior_parts34_of_parts
      (S.interior_parts34_part1_final Φ.hν1 Φ.hν2 C)
      (S.interior_parts34_part2_final Φ.hν1 Φ.hν2 C)
      (h3s C hCH hKin)
      (K.central_impulse_moments_final Φ C)
      (S.interior_parts34_part4_final Φ)
      (M.interior_parts34_part5_final Φ)⟩

/-- Strict Gaussian-slack (`b = a / 2 < a`) `MemLp` property for a `ProfileFamily`:
above a threshold `β₀ ≥ βmin`, every eigenmode `(S.phiU i, S.phiV i)`, the reference column
`(refFaU, refFaV)`, and along any `ChartCtx` trajectory every `(cutVu, cutVv)`, `(augUu, augUv)`,
`(remRu, remRv)`, and `(remRu / J, remRv / J)` lies in `MemLp 2 (ouMeasure (a / 2))`. -/
def StrictMemLpHalf {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) : Prop :=
  ∃ β₀ : ℝ, βmin ≤ β₀ ∧
    ∀ β (hβ : βmin ≤ β), β₀ ≤ β →
      let a := refA ν β
      let S := PF.five β hβ
      0 < a ∧
      (∀ i : ModeIdx,
        MemLp (fun x => (S.phiU i x : ℂ)) 2 (ouMeasure (a / 2)) ∧
        MemLp (fun x => (S.phiV i x : ℂ)) 2 (ouMeasure (a / 2))) ∧
      (MemLp (fun x => (refFaU ν β x : ℂ)) 2 (ouMeasure (a / 2)) ∧
        MemLp (fun x => (refFaV ν β x : ℂ)) 2 (ouMeasure (a / 2))) ∧
      (∀ {ρ : ℕ} {R : ℝ} {χ F₀ T₀ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ} {τmax : ℝ}
          {y : ChartTraj} {s₀ S₁ s : ℝ},
        0 < R → IsPhysCutoff R χ →
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S₁ →
        s ∈ Icc s₀ S₁ → ∀ (hβeq : y.β s = β),
        let ys := y.state s
        let Js := y.factorJ ν ρ s₀ s
        let hβs : βmin ≤ y.β s := hβeq.symm ▸ hβ
        MemLp (fun x => (ys.cutVu ν ρ χ F x : ℂ)) 2 (ouMeasure (a / 2)) ∧
        MemLp (fun x => (ys.cutVv ν ρ χ T x : ℂ)) 2 (ouMeasure (a / 2)) ∧
        MemLp (fun x => (ys.augUu ν ρ χ F x : ℂ)) 2 (ouMeasure (a / 2)) ∧
        MemLp (fun x => (ys.augUv ν ρ χ T x : ℂ)) 2 (ouMeasure (a / 2)) ∧
        MemLp (fun x => (ys.remRu PF ρ χ F T hβs x : ℂ)) 2 (ouMeasure (a / 2)) ∧
        MemLp (fun x => (ys.remRv PF ρ χ F T hβs x : ℂ)) 2 (ouMeasure (a / 2)) ∧
        MemLp (fun x => (ys.remRu PF ρ χ F T hβs x / Js : ℂ)) 2 (ouMeasure (a / 2)) ∧
        MemLp (fun x => (ys.remRv PF ρ χ F T hβs x / Js : ℂ)) 2 (ouMeasure (a / 2)))

/-- `Φ.PF` satisfies `StrictMemLpHalf` for every `Φ : FinalData ν wPin`. -/
theorem strict_memLp_half_of_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    StrictMemLpHalf Φ.PF := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨Φ.hν1, Φ.hν2.le⟩
  obtain ⟨β₁, hcol_cl⟩ := Φ.isNamed.columns_classical
  obtain ⟨β₂, hFa_env⟩ := Exact.Fa_env hνI
  obtain ⟨β₃, _, hcont⟩ := profile_continuousOn_eventually Φ.hν1 Φ.hν2
  set β₀ : ℝ := max Φ.β₁ (max (max β₁ β₂) β₃ + 1)
  refine ⟨β₀, le_max_left _ _, fun β hβ hge => ?_⟩
  have hgt : max (max β₁ β₂) β₃ < β := by linarith [(le_max_right Φ.β₁ _).trans hge]
  simp only [max_lt_iff] at hgt
  obtain ⟨⟨b1, b2⟩, b3⟩ := hgt
  let a := refA ν β
  let S := Φ.PF.five β hβ
  have ha : 0 < a := (Φ.PF.coupled β hβ).ha
  have ha2 : 0 < a / 2 := half_pos ha
  have hphi : ∀ i : ModeIdx,
      MemLp (fun x => (S.phiU i x : ℂ)) 2 (ouMeasure (a / 2)) ∧
      MemLp (fun x => (S.phiV i x : ℂ)) 2 (ouMeasure (a / 2)) := fun i => by
    obtain ⟨cu, cv⟩ := hcol_cl β hβ b1.le i
    exact ⟨memLp_complex_of_real (cu.memLp0 ha2), memLp_complex_of_real (cv.memLp0 ha2)⟩
  have hFa : MemLp (fun x => (refFaU ν β x : ℂ)) 2 (ouMeasure (a / 2)) ∧
      MemLp (fun x => (refFaV ν β x : ℂ)) 2 (ouMeasure (a / 2)) := by
    obtain ⟨C, _, hC⟩ := hFa_env β b2
    obtain ⟨_, _, _, _, cu, cv, _⟩ := hC.self_of_nhds
    exact ⟨memLp_complex_of_real (cu.memLp0 ha2), memLp_complex_of_real (cv.memLp0 ha2)⟩
  refine ⟨ha, hphi, hFa, ?_⟩
  intro ρ R χ F₀ T₀ F T τmax y s₀ S₁ s hR hχ hctx hs hβeq
  subst hβeq
  let ys := y.state s
  let Js := y.factorJ ν ρ s₀ s
  obtain ⟨hprofF_c, hprofW_c, _, _⟩ := hcont (y.β s) b3.le
  have hF_c : Continuous (F (y.τ s)) :=
    hctx.sol.cont_F.comp_continuous (continuous_const.prodMk continuous_id) fun X => ⟨hctx.τ_mem s hs, mem_univ X⟩
  have hT_c : Continuous (T (y.τ s)) :=
    hctx.sol.cont_T.comp_continuous (continuous_const.prodMk continuous_id) fun X => ⟨hctx.τ_mem s hs, mem_univ X⟩
  have hVu_c : ContinuousOn (ys.cutVu ν ρ χ F) (Ici 0) := by
    unfold ChartState.cutVu ChartState.rawZu
    exact ((hχ.1.continuous.comp (continuous_const.mul continuous_id)).continuousOn).mul
      (((continuous_const.mul (hF_c.comp (continuous_const.mul continuous_id))).continuousOn).sub hprofF_c)
  have hVv_c : ContinuousOn (ys.cutVv ν ρ χ T) (Ici 0) := by
    unfold ChartState.cutVv ChartState.rawZv
    exact ((hχ.1.continuous.comp (continuous_const.mul continuous_id)).continuousOn).mul
      ((((continuous_const.mul ((hT_c.comp (continuous_const.mul continuous_id)).sub continuous_const)).continuousOn).sub
        hprofW_c).add continuousOn_const)
  have hlam_pos : 0 < ys.lam ρ := Real.exp_pos _
  set Xi := ys.Xi ρ R
  have hXi_pos : 0 < Xi := div_pos hR hlam_pos
  have hXi_mul : ys.lam ρ * Xi = R := by unfold Xi ChartState.Xi; field_simp [hlam_pos.ne']
  obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hVu_c.mono (fun x (hx : x ∈ Icc 0 (2 * Xi)) => hx.1))
  obtain ⟨Mv, hMv⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hVv_c.mono (fun x (hx : x ∈ Icc 0 (2 * Xi)) => hx.1))
  have hcutVu_mem : MemLp (fun x => (ys.cutVu ν ρ χ F x : ℂ)) 2 (ouMeasure (a / 2)) := by
    refine memLp_ouMeasure_of_continuousOn_Ioi_bdd (M := max 0 Mu) ha2
      (hVu_c.mono Ioi_subset_Ici_self) fun x hx => ?_
    by_cases hle : x ≤ 2 * Xi
    · have h1 := hMu x ⟨hx.le, hle⟩; rw [Real.norm_eq_abs] at h1; exact h1.trans (le_max_right _ _)
    · have hgt' : 2 * Xi < x := lt_of_not_ge hle
      have h2R : 2 * R ≤ |ys.lam ρ * x| := by
        rw [abs_of_pos (mul_pos hlam_pos (by linarith only [hXi_pos, hgt']))]
        have := mul_le_mul_of_nonneg_left hgt'.le hlam_pos.le
        nlinarith only [this, hXi_mul]
      unfold ChartState.cutVu; rw [hχ.2.2.2.2 _ h2R, zero_mul, abs_zero]; exact le_max_left _ _
  have hcutVv_mem : MemLp (fun x => (ys.cutVv ν ρ χ T x : ℂ)) 2 (ouMeasure (a / 2)) := by
    refine memLp_ouMeasure_of_continuousOn_Ioi_bdd (M := max 0 Mv) ha2
      (hVv_c.mono Ioi_subset_Ici_self) fun x hx => ?_
    by_cases hle : x ≤ 2 * Xi
    · have h1 := hMv x ⟨hx.le, hle⟩; rw [Real.norm_eq_abs] at h1; exact h1.trans (le_max_right _ _)
    · have hgt' : 2 * Xi < x := lt_of_not_ge hle
      have h2R : 2 * R ≤ |ys.lam ρ * x| := by
        rw [abs_of_pos (mul_pos hlam_pos (by linarith only [hXi_pos, hgt']))]
        have := mul_le_mul_of_nonneg_left hgt'.le hlam_pos.le
        nlinarith only [this, hXi_mul]
      unfold ChartState.cutVv; rw [hχ.2.2.2.2 _ h2R, zero_mul, abs_zero]; exact le_max_left _ _
  have haugUu_mem : MemLp (fun x => (ys.augUu ν ρ χ F x : ℂ)) 2 (ouMeasure (a / 2)) := by
    have heq : (fun x => (ys.augUu ν ρ χ F x : ℂ)) =
        fun x => (ys.cutVu ν ρ χ F x : ℂ) + (ys.b : ℂ) * (refFaU ν (y.β s) x : ℂ) := by
      funext x; unfold ChartState.augUu; push_cast; rfl
    rw [heq]; exact hcutVu_mem.add (hFa.1.const_mul _)
  have haugUv_mem : MemLp (fun x => (ys.augUv ν ρ χ T x : ℂ)) 2 (ouMeasure (a / 2)) := by
    have heq : (fun x => (ys.augUv ν ρ χ T x : ℂ)) =
        fun x => (ys.cutVv ν ρ χ T x : ℂ) + (ys.b : ℂ) * (refFaV ν (y.β s) x : ℂ) := by
      funext x; unfold ChartState.augUv; push_cast; rfl
    rw [heq]; exact hcutVv_mem.add (hFa.2.const_mul _)
  have hremRu_mem : MemLp (fun x => (ys.remRu Φ.PF ρ χ F T hβ x : ℂ)) 2 (ouMeasure (a / 2)) := by
    have heq : (fun x => (ys.remRu Φ.PF ρ χ F T hβ x : ℂ)) =
        fun x => (ys.augUu ν ρ χ F x : ℂ) -
          (ys.modeQ Φ.PF ρ χ F T hβ .weak : ℂ) * (S.phiU .weak x : ℂ) -
          (ys.modeQ Φ.PF ρ χ F T hβ .amp : ℂ) * (S.phiU .amp x : ℂ) := by
      funext x; unfold ChartState.remRu; dsimp only [S, ys, ChartTraj.state]; push_cast; rfl
    rw [heq]
    exact (haugUu_mem.sub ((hphi .weak).1.const_mul _)).sub ((hphi .amp).1.const_mul _)
  have hremRv_mem : MemLp (fun x => (ys.remRv Φ.PF ρ χ F T hβ x : ℂ)) 2 (ouMeasure (a / 2)) := by
    have heq : (fun x => (ys.remRv Φ.PF ρ χ F T hβ x : ℂ)) =
        fun x => (ys.augUv ν ρ χ T x : ℂ) -
          (ys.modeQ Φ.PF ρ χ F T hβ .weak : ℂ) * (S.phiV .weak x : ℂ) -
          (ys.modeQ Φ.PF ρ χ F T hβ .amp : ℂ) * (S.phiV .amp x : ℂ) := by
      funext x; unfold ChartState.remRv; dsimp only [S, ys, ChartTraj.state]; push_cast; rfl
    rw [heq]
    exact (haugUv_mem.sub ((hphi .weak).2.const_mul _)).sub ((hphi .amp).2.const_mul _)
  have hbarRu_mem : MemLp (fun x => (ys.remRu Φ.PF ρ χ F T hβ x / Js : ℂ)) 2 (ouMeasure (a / 2)) := by
    have heq : (fun x => (ys.remRu Φ.PF ρ χ F T hβ x / Js : ℂ)) =
        fun x => (Js⁻¹ : ℂ) * (ys.remRu Φ.PF ρ χ F T hβ x : ℂ) := by
      funext x; ring
    rw [heq]; exact hremRu_mem.const_mul _
  have hbarRv_mem : MemLp (fun x => (ys.remRv Φ.PF ρ χ F T hβ x / Js : ℂ)) 2 (ouMeasure (a / 2)) := by
    have heq : (fun x => (ys.remRv Φ.PF ρ χ F T hβ x / Js : ℂ)) =
        fun x => (Js⁻¹ : ℂ) * (ys.remRv Φ.PF ρ χ F T hβ x : ℂ) := by
      funext x; ring
    rw [heq]; exact hremRv_mem.const_mul _
  exact ⟨hcutVu_mem, hcutVv_mem, haugUu_mem, haugUv_mem, hremRu_mem, hremRv_mem, hbarRu_mem, hbarRv_mem⟩

/-! ### Section 2: A1 — `#23 fimiv7:rawX` (`fimiv7_rawX_of_compat''`, `fimiv7_rawX_final`) -/

set_option maxHeartbeats 800000 in
/-- **A1 (`#23 fimiv7:rawX`, paper line 25408)**: adapts `DynVIIA4.fimiv7_rawX_of` to consume the
repaired S3 statement `Dyn.VI.filteredprepv6_compatibility_statement''` (`MemLp` of `cutVu/cutVv`
supplied directly from `hV_pt` and continuity along the chart trajectory). -/
theorem fimiv7_rawX_of_compat'' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hraw : filteredprepv6_rawreserve_statement' PF ρ C χ)
    (hcomp : Dyn.VI.filteredprepv6_compatibility_statement'' PF ρ C χ)
    (hcol : filteredprepv6_columns_statement' PF C) :
    fimiv7_rawX_statement' PF ρ C χ := by
  intro hχ M₀ Ng Nδ Nn Cstar S0 Ccap hCstar hS0 hCcap
  obtain ⟨Nraw, βraw, hβraw_ge, hraw'⟩ := hraw hχ M₀ Ng Nδ Nn Cstar S0 Ccap hCstar hS0 hCcap
  obtain ⟨Ncomp, βcomp, hβcomp_ge, hcomp'⟩ := hcomp hχ
  obtain ⟨Ncol, βcol, hβcol_ge, hcol'⟩ := hcol
  obtain ⟨βcf, hcf⟩ := canon_cold_facts
  obtain ⟨βcont, _, hcont⟩ := profile_continuousOn_eventually PF.hν1 PF.hν2
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  let βstar : ℝ := max (max (max βraw βcomp) (max βcol βcf)) βcont
  have hβstar_ge : βmin ≤ βstar :=
    le_trans hβraw_ge (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  by_cases hρ : 2 ≤ ρ
  · have hp_gt : 1 < pExp ρ := one_lt_pExp (by exact_mod_cast (by omega : 1 < ρ))
    have hΔ_lim : Tendsto (fun β => M₀.eval (refA ν β) * β ^ (-(pExp ρ - 1))) atTop (𝓝 0) :=
      posPoly_refA_mul_rpow_neg_tendsto_zero M₀ hν (sub_pos.mpr hp_gt)
    obtain ⟨βΔ, hβΔ⟩ := Filter.eventually_atTop.mp (hΔ_lim.eventually (Iio_mem_nhds zero_lt_one))
    let βstar' : ℝ := max βstar βΔ
    have hβstar'_ge : βmin ≤ βstar' := le_trans hβstar_ge (le_max_left _ _)
    let Nk : PosPoly := (Ng.add (Ncomp.mul (Nraw.add Ng))).add (Ncomp.mul Ng)
    let N : PosPoly := (Nraw.add (Nraw.mul Ncol)).add (Nk.mul Ncol)
    refine ⟨N, βstar', hβstar'_ge, fun F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβ0 hβmin hH1 hH2 hH3 s hs hβs => ?_⟩
    have hβs_ge : βstar' ≤ y.β s := by
      have hmono := chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 hs
      linarith only [hβ0, hmono]
    have hβ_comp : βcomp ≤ y.β s :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
        (le_trans (le_max_left _ _) hβs_ge)
    have hβ_col : βcol ≤ y.β s :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
        (le_trans (le_max_left _ _) hβs_ge)
    have hβ_cf : βcf ≤ y.β s :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
        (le_trans (le_max_left _ _) hβs_ge)
    have hβ_cont : βcont ≤ y.β s :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hβs_ge)
    have hβ_Δ : βΔ ≤ y.β s := le_trans (le_max_right _ _) hβs_ge
    let ys := y.state s
    let a := ys.a ν
    let P := ys.P ν
    let μ := ys.mu ν
    let Δ := deltaScale M₀ ρ a (y.β s)
    let D := PF.coupled (y.β s) hβs
    let Ss := PF.five (y.β s) hβs
    have ha_pos : 0 < a := D.ha
    have hP_pos : 0 < P := Ss.hP_pos
    have hCF := hcf (y.β s) hβ_cf ν hν
    have ha_ge : 50000 ≤ a := hCF.ha
    have hβ_gt1 : 1 < y.β s := hCF.hβ
    have hΔ_pos : 0 < Δ := mul_pos (M₀.eval_pos ha_pos.le) (Real.rpow_pos_of_pos (by linarith only [hβ_gt1]) _)
    have hΔ_le1 : Δ ≤ 1 := by
      have h1 := hβΔ (y.β s) hβ_Δ
      have heq : -(pExp ρ - 1) = 1 - pExp ρ := by ring
      rw [heq] at h1
      exact h1.le
    have hμ_le1 : μ ≤ 1 := by
      have h1 := hCF.hmuP
      have hβp : (y.β s) ^ (1 - 1 / ν) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hβ_gt1.le (by
          have : 1 < 1 / ν := by rw [lt_div_iff₀ (by linarith [PF.hν1])]; linarith [PF.hν2]
          linarith only [this])
      have h2 : μ * P ≤ 16 * Real.exp 7 * a ^ 3 := by
        calc μ * P ≤ 16 * Real.exp 7 * a ^ 3 * (y.β s) ^ (1 - 1 / ν) := h1
          _ ≤ 16 * Real.exp 7 * a ^ 3 * 1 := mul_le_mul_of_nonneg_left hβp (by positivity)
          _ = 16 * Real.exp 7 * a ^ 3 := mul_one _
      have hexp5 : (a / 2) ^ 5 / 120 ≤ Real.exp (a / 2) := by
        have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ a / 2) 6
        simp [Finset.sum_range_succ, Nat.factorial] at hsum
        have h0 : 0 ≤ (a / 2) ^ 2 / 2 := by positivity
        have h1 : 0 ≤ (a / 2) ^ 3 / 6 := by positivity
        have h2 : 0 ≤ (a / 2) ^ 4 / 24 := by positivity
        linarith only [hsum, ha_pos, h0, h1, h2]
      have hP_big : 16 * Real.exp 7 * a ^ 3 ≤ P := by
        have he7 : Real.exp 7 ≤ 2200 := by
          have h1e : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
          calc Real.exp 7 = (Real.exp 1) ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
            _ ≤ 3 ^ 7 := pow_le_pow_left₀ (Real.exp_pos _).le h1e 7
            _ ≤ 2200 := by norm_num
        have ha3_nn : 0 ≤ a ^ 3 := pow_nonneg ha_pos.le 3
        have ha2_big : (16 * 2200 * 3840 : ℝ) ≤ a ^ 2 := by nlinarith only [ha_ge]
        have h3 : 16 * Real.exp 7 * a ^ 3 ≤ (a / 2) ^ 5 / 120 := by
          have h3a : 16 * Real.exp 7 * a ^ 3 ≤ 16 * 2200 * a ^ 3 := by nlinarith only [he7, ha3_nn]
          have h3b : 16 * 2200 * a ^ 3 ≤ a ^ 5 / 3840 := by
            have hmul := mul_le_mul_of_nonneg_right ha2_big ha3_nn
            have : a ^ 2 * a ^ 3 = a ^ 5 := by ring
            linarith only [hmul, this]
          have h3c : (a / 2) ^ 5 / 120 = a ^ 5 / 3840 := by ring
          linarith only [h3a, h3b, h3c]
        have hexpP : Real.exp (a / 2) ≤ P := hCF.hexpP
        linarith only [h3, hexp5, hexpP]
      nlinarith only [h2, hP_big, hP_pos]
    have hβraw0 : βraw ≤ y.β s₀ := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
      (le_trans (le_max_left _ _) hβ0)
    obtain ⟨hV_pt, hV_X, hQ_bd⟩ := hraw' F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβraw0 hβmin hH1 hH2 s hs hβs
    have hV_x2 : x2Norm a (ys.cutVu ν ρ χ F) (ys.cutVv ν ρ χ T) ≤ Nraw.eval a * P * Δ := by
      have h0 : 0 ≤ √(xTildeNorm a (ys.cutVu ν ρ χ F) ^ 2 + xTildeNorm a (ys.cutVv ν ρ χ T) ^ 2) := Real.sqrt_nonneg _
      linarith only [hV_X, h0]
    obtain ⟨hprofF_c, hprofW_c, hFaU_c, hFaV_c⟩ := hcont (y.β s) hβ_cont
    have hF_c : Continuous (F (y.τ s)) :=
      hctx.sol.cont_F.comp_continuous (continuous_const.prodMk continuous_id) fun X => ⟨hctx.τ_mem s hs, mem_univ X⟩
    have hT_c : Continuous (T (y.τ s)) :=
      hctx.sol.cont_T.comp_continuous (continuous_const.prodMk continuous_id) fun X => ⟨hctx.τ_mem s hs, mem_univ X⟩
    have hχ_c : Continuous χ := hχ.1.continuous
    have hVu_c : ContinuousOn (ys.cutVu ν ρ χ F) (Ici 0) := by
      unfold ChartState.cutVu ChartState.rawZu
      exact ((hχ_c.comp (continuous_const.mul continuous_id)).continuousOn).mul
        (((continuous_const.mul (hF_c.comp (continuous_const.mul continuous_id))).continuousOn).sub hprofF_c)
    have hVv_c : ContinuousOn (ys.cutVv ν ρ χ T) (Ici 0) := by
      unfold ChartState.cutVv ChartState.rawZv
      exact ((hχ_c.comp (continuous_const.mul continuous_id)).continuousOn).mul
        ((((continuous_const.mul ((hT_c.comp (continuous_const.mul continuous_id)).sub continuous_const)).continuousOn).sub
          hprofW_c).add continuousOn_const)
    have hVu_mem : MemLp (fun x => (ys.cutVu ν ρ χ F x : ℂ)) 2 (ouMeasure a) :=
      memLp_ouMeasure_of_continuousOn_Ioi_poly (M := Nraw.eval a * P * Δ) ha_pos 2
        (hVu_c.mono Ioi_subset_Ici_self)
        (fun x hx => (le_add_of_nonneg_right (abs_nonneg _)).trans (hV_pt x hx.le))
    have hVv_mem : MemLp (fun x => (ys.cutVv ν ρ χ T x : ℂ)) 2 (ouMeasure a) :=
      memLp_ouMeasure_of_continuousOn_Ioi_poly (M := Nraw.eval a * P * Δ) ha_pos 2
        (hVv_c.mono Ioi_subset_Ici_self)
        (fun x hx => (le_add_of_nonneg_left (abs_nonneg _)).trans (hV_pt x hx.le))
    obtain ⟨_, _, hcomp_s⟩ := hcomp' (y.β s) hβs hβ_comp
    obtain ⟨_, _, hk_bd_of, _⟩ := hcomp_s ys F T hβs rfl hVu_mem hVv_mem
    have hG0 : ys.gaugeG PF ρ χ F T hβs = 0 := hH3.2.1 s hs hβs
    have hk_bd : |y.k s| ≤ |ys.b| + Ncomp.eval a * (Nraw.eval a + μ * |ys.b|) * Δ + Ncomp.eval a * μ * |ys.b| :=
      (hk_bd_of M₀ Nraw hV_x2 hG0).2
    have hb_bd : |ys.b| ≤ Ng.eval a * Δ := by
      have h1 := (hH1 s hs).2.2.2.2
      linarith only [h1, abs_nonneg (y.h s), abs_nonneg (y.cVelOn ν (Icc s₀ S) s)]
    have hk_le : |y.k s| ≤ Nk.eval a * Δ := by
      have hNraw_nn : 0 ≤ Nraw.eval a := Nraw.eval_nonneg ha_pos.le
      have hNcomp_nn : 0 ≤ Ncomp.eval a := Ncomp.eval_nonneg ha_pos.le
      have hNg_nn : 0 ≤ Ng.eval a := Ng.eval_nonneg ha_pos.le
      have hμb : μ * |ys.b| ≤ Ng.eval a * Δ :=
        (mul_le_of_le_one_left (abs_nonneg _) hμ_le1).trans hb_bd
      have hμbΔ : μ * |ys.b| ≤ Ng.eval a :=
        hμb.trans (mul_le_of_le_one_right hNg_nn hΔ_le1)
      have hNk_eval : Nk.eval a = Ng.eval a + Ncomp.eval a * (Nraw.eval a + Ng.eval a) +
          Ncomp.eval a * Ng.eval a := by
        dsimp only [Nk]; rw [PosPoly.eval_add, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_mul]
      have hmid : Ncomp.eval a * (Nraw.eval a + μ * |ys.b|) * Δ ≤
          Ncomp.eval a * (Nraw.eval a + Ng.eval a) * Δ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hμbΔ]) hNcomp_nn) hΔ_pos.le
      have hlast : Ncomp.eval a * μ * |ys.b| ≤ Ncomp.eval a * Ng.eval a * Δ := by
        have := mul_le_mul_of_nonneg_left hμb hNcomp_nn
        linarith only [this]
      rw [hNk_eval]
      linarith only [hk_bd, hb_bd, hmid, hlast]
    obtain ⟨hchi_col, hFa_pt, hFa_xt, _⟩ := hcol' (y.β s) hβs hβ_col
    have hphi_c : ∀ i : ModeIdx, ContinuousOn (Ss.phiU i) (Ici 0) ∧ ContinuousOn (Ss.phiV i) (Ici 0) := fun i => by
      have hfd := R10.pairFormDomain.of_ouDomain (Ss.phi i).2
      refine ⟨(Complex.continuous_re.comp_continuousOn (continuousOn_ouRep D.ha hfd.1)).congr fun x hx => ?_,
        (Complex.continuous_re.comp_continuousOn (continuousOn_ouRep D.ha hfd.2)).congr fun x hx => ?_⟩
      · simp only [FiveModeData.phiU, Function.comp_apply, abs_of_nonneg (mem_Ici.mp hx)]
      · simp only [FiveModeData.phiV, Function.comp_apply, abs_of_nonneg (mem_Ici.mp hx)]
    have hchi_c : ∀ i : ModeIdx, ContinuousOn (Ss.chiU i) (Ici 0) ∧ ContinuousOn (Ss.chiV i) (Ici 0) := fun i =>
      ⟨(hphi_c i).1.sub (continuousOn_const.mul hFaU_c), (hphi_c i).2.sub (continuousOn_const.mul hFaV_c)⟩
    have hint_V : IntegrableOn (fun x => (ys.cutVu ν ρ χ F x ^ 2 + ys.cutVv ν ρ χ T x ^ 2) * gw a x) (Ioi 0) := by
      have h1 := (integrableOn_sq_gwHalf_of_poly ha_pos (mul_nonneg (mul_nonneg (Nraw.eval_nonneg ha_pos.le) hP_pos.le) hΔ_pos.le)
        ((hVu_c.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
        (fun x hx => le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hV_pt x hx))).2
      have h2 := (integrableOn_sq_gwHalf_of_poly ha_pos (mul_nonneg (mul_nonneg (Nraw.eval_nonneg ha_pos.le) hP_pos.le) hΔ_pos.le)
        ((hVv_c.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
        (fun x hx => le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hV_pt x hx))).2
      exact (h1.add h2).congr_fun (fun x _ => by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi
    have hchi_x2 : ∀ i ∈ centralModes,
        IntegrableOn (fun x => (Ss.chiU i x ^ 2 + Ss.chiV i x ^ 2) * gw a x) (Ioi 0) ∧
        x2Norm a (Ss.chiU i) (Ss.chiV i) ≤ Ncol.eval a := fun i hi => by
      obtain ⟨hpt_i, hxt_i, _⟩ := hchi_col i hi
      have hpt1 : ∀ x ≥ 0, |Ss.chiU i x| ≤ Ncol.eval a * (1 + x) ^ 1 := fun x hx => by
        have hsq : √(1 + x) ≤ 1 + x := by
          rw [Real.sqrt_le_left (by linarith only [hx])]; nlinarith only [hx]
        calc |Ss.chiU i x| ≤ |Ss.chiU i x| + |Ss.chiV i x| := le_add_of_nonneg_right (abs_nonneg _)
          _ ≤ Ncol.eval a * √(1 + x) := hpt_i x hx
          _ ≤ Ncol.eval a * (1 + x) := mul_le_mul_of_nonneg_left hsq (Ncol.eval_nonneg ha_pos.le)
          _ = Ncol.eval a * (1 + x) ^ 1 := by rw [pow_one]
      have hpt2 : ∀ x ≥ 0, |Ss.chiV i x| ≤ Ncol.eval a * (1 + x) ^ 1 := fun x hx => by
        have hsq : √(1 + x) ≤ 1 + x := by
          rw [Real.sqrt_le_left (by linarith only [hx])]; nlinarith only [hx]
        calc |Ss.chiV i x| ≤ |Ss.chiU i x| + |Ss.chiV i x| := le_add_of_nonneg_left (abs_nonneg _)
          _ ≤ Ncol.eval a * √(1 + x) := hpt_i x hx
          _ ≤ Ncol.eval a * (1 + x) := mul_le_mul_of_nonneg_left hsq (Ncol.eval_nonneg ha_pos.le)
          _ = Ncol.eval a * (1 + x) ^ 1 := by rw [pow_one]
      have hu := integrableOn_sq_gwHalf_of_poly ha_pos (Ncol.eval_nonneg ha_pos.le)
        (((hchi_c i).1.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) hpt1
      have hv := integrableOn_sq_gwHalf_of_poly ha_pos (Ncol.eval_nonneg ha_pos.le)
        (((hchi_c i).2.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) hpt2
      have huv_gw : IntegrableOn (fun x => (Ss.chiU i x ^ 2 + Ss.chiV i x ^ 2) * gw a x) (Ioi 0) :=
        (hu.2.add hv.2).congr_fun (fun x _ => by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi
      exact ⟨huv_gw, (x2Norm_le_xTilde2 ha_pos.le hu.1 hv.1 huv_gw).trans hxt_i⟩
    have hFa_x2 : IntegrableOn (fun x => (refFaU ν (y.β s) x ^ 2 + refFaV ν (y.β s) x ^ 2) * gw a x) (Ioi 0) ∧
        x2Norm a (refFaU ν (y.β s)) (refFaV ν (y.β s)) ≤ Ncol.eval a * P := by
      have hu := integrableOn_sq_gwHalf_of_poly (k := 1) ha_pos (mul_nonneg (Ncol.eval_nonneg ha_pos.le) hP_pos.le)
        ((hFaU_c.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
        (fun x hx => by
          have h1 : |refFaU ν (y.β s) x| + |refFaV ν (y.β s) x| ≤ Ncol.eval a * P * (1 + x) := hFa_pt x hx
          rw [pow_one]; linarith only [h1, abs_nonneg (refFaV ν (y.β s) x)])
      have hv := integrableOn_sq_gwHalf_of_poly (k := 1) ha_pos (mul_nonneg (Ncol.eval_nonneg ha_pos.le) hP_pos.le)
        ((hFaV_c.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
        (fun x hx => by
          have h1 : |refFaU ν (y.β s) x| + |refFaV ν (y.β s) x| ≤ Ncol.eval a * P * (1 + x) := hFa_pt x hx
          rw [pow_one]; linarith only [h1, abs_nonneg (refFaU ν (y.β s) x)])
      have huv_gw : IntegrableOn (fun x => (refFaU ν (y.β s) x ^ 2 + refFaV ν (y.β s) x ^ 2) * gw a x) (Ioi 0) :=
        (hu.2.add hv.2).congr_fun (fun x _ => by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi
      exact ⟨huv_gw, (x2Norm_le_xTilde2 ha_pos.le hu.1 hv.1 huv_gw).trans hFa_xt⟩
    let qs := ys.modeQ PF ρ χ F T hβs .weak
    let qa := ys.modeQ PF ρ χ F T hβs .amp
    have hqs_int : IntegrableOn (fun x => ((qs * Ss.chiU .weak x) ^ 2 + (qs * Ss.chiV .weak x) ^ 2) * gw a x) (Ioi 0) := by
      have heq : (fun x => ((qs * Ss.chiU .weak x) ^ 2 + (qs * Ss.chiV .weak x) ^ 2) * gw a x) =
          (fun x => qs ^ 2 * ((Ss.chiU .weak x ^ 2 + Ss.chiV .weak x ^ 2) * gw a x)) := by funext x; ring
      rw [heq]; exact (hchi_x2 .weak (by simp [centralModes])).1.const_mul (qs ^ 2)
    have hqa_int : IntegrableOn (fun x => ((qa * Ss.chiU .amp x) ^ 2 + (qa * Ss.chiV .amp x) ^ 2) * gw a x) (Ioi 0) := by
      have heq : (fun x => ((qa * Ss.chiU .amp x) ^ 2 + (qa * Ss.chiV .amp x) ^ 2) * gw a x) =
          (fun x => qa ^ 2 * ((Ss.chiU .amp x ^ 2 + Ss.chiV .amp x ^ 2) * gw a x)) := by funext x; ring
      rw [heq]; exact (hchi_x2 .amp (by simp [centralModes])).1.const_mul (qa ^ 2)
    have hV1_int : IntegrableOn (fun x => ((ys.cutVu ν ρ χ F x - qs * Ss.chiU .weak x) ^ 2 +
        (ys.cutVv ν ρ χ T x - qs * Ss.chiV .weak x) ^ 2) * gw a x) (Ioi 0) := by
      have hm1 : AEStronglyMeasurable (fun x => ys.cutVu ν ρ χ F x - qs * Ss.chiU .weak x) (volume.restrict (Ioi 0)) :=
        ((hVu_c.sub (continuousOn_const.mul (hchi_c .weak).1)).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
      have hm2 : AEStronglyMeasurable (fun x => ys.cutVv ν ρ χ T x - qs * Ss.chiV .weak x) (volume.restrict (Ioi 0)) :=
        ((hVv_c.sub (continuousOn_const.mul (hchi_c .weak).2)).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
      refine ((hint_V.add hqs_int).const_mul 2).mono' (((hm1.pow 2).add (hm2.pow 2)).mul (continuous_gw a).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le)]
      have hsq : (ys.cutVu ν ρ χ F x - qs * Ss.chiU .weak x) ^ 2 + (ys.cutVv ν ρ χ T x - qs * Ss.chiV .weak x) ^ 2 ≤
          2 * ((ys.cutVu ν ρ χ F x ^ 2 + ys.cutVv ν ρ χ T x ^ 2) +
            ((qs * Ss.chiU .weak x) ^ 2 + (qs * Ss.chiV .weak x) ^ 2)) := by
        nlinarith [sq_nonneg (ys.cutVu ν ρ χ F x + qs * Ss.chiU .weak x),
          sq_nonneg (ys.cutVv ν ρ χ T x + qs * Ss.chiV .weak x)]
      exact (mul_le_mul_of_nonneg_right hsq (gw_pos a x).le).trans_eq (by dsimp only [Pi.add_apply]; ring)
    have hW_int : IntegrableOn (fun x => (ys.filtWu PF ρ χ F T hβs x ^ 2 + ys.filtWv PF ρ χ F T hβs x ^ 2) * gw a x) (Ioi 0) := by
      have hW_eq : ∀ x, ys.filtWu PF ρ χ F T hβs x = (ys.cutVu ν ρ χ F x - qs * Ss.chiU .weak x) - qa * Ss.chiU .amp x ∧
          ys.filtWv PF ρ χ F T hβs x = (ys.cutVv ν ρ χ T x - qs * Ss.chiV .weak x) - qa * Ss.chiV .amp x := fun x =>
        ⟨(filtW_eq_cutV_sub_central_of_gaugeG_zero PF ρ χ F T ys hβs hG0 x).1,
         (filtW_eq_cutV_sub_central_of_gaugeG_zero PF ρ χ F T ys hβs hG0 x).2.1⟩
      have hm1 : AEStronglyMeasurable (ys.filtWu PF ρ χ F T hβs) (volume.restrict (Ioi 0)) := by
        have hc : ContinuousOn (ys.filtWu PF ρ χ F T hβs) (Ici 0) :=
          ((hVu_c.sub (continuousOn_const.mul (hchi_c .weak).1)).sub
            (continuousOn_const.mul (hchi_c .amp).1)).congr fun x _ => (hW_eq x).1
        exact (hc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
      have hm2 : AEStronglyMeasurable (ys.filtWv PF ρ χ F T hβs) (volume.restrict (Ioi 0)) := by
        have hc : ContinuousOn (ys.filtWv PF ρ χ F T hβs) (Ici 0) :=
          ((hVv_c.sub (continuousOn_const.mul (hchi_c .weak).2)).sub
            (continuousOn_const.mul (hchi_c .amp).2)).congr fun x _ => (hW_eq x).2
        exact (hc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
      refine ((hV1_int.add hqa_int).const_mul 2).mono' (((hm1.pow 2).add (hm2.pow 2)).mul (continuous_gw a).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le),
        (hW_eq x).1, (hW_eq x).2]
      have hsq : ((ys.cutVu ν ρ χ F x - qs * Ss.chiU .weak x) - qa * Ss.chiU .amp x) ^ 2 +
            ((ys.cutVv ν ρ χ T x - qs * Ss.chiV .weak x) - qa * Ss.chiV .amp x) ^ 2 ≤
          2 * (((ys.cutVu ν ρ χ F x - qs * Ss.chiU .weak x) ^ 2 + (ys.cutVv ν ρ χ T x - qs * Ss.chiV .weak x) ^ 2) +
            ((qa * Ss.chiU .amp x) ^ 2 + (qa * Ss.chiV .amp x) ^ 2)) := by
        nlinarith [sq_nonneg ((ys.cutVu ν ρ χ F x - qs * Ss.chiU .weak x) + qa * Ss.chiU .amp x),
          sq_nonneg ((ys.cutVv ν ρ χ T x - qs * Ss.chiV .weak x) + qa * Ss.chiV .amp x)]
      exact (mul_le_mul_of_nonneg_right hsq (gw_pos a x).le).trans_eq (by dsimp only [Pi.add_apply]; ring)
    have hW_x2 : x2Norm a (ys.filtWu PF ρ χ F T hβs) (ys.filtWv PF ρ χ F T hβs) ≤
        (Nraw.eval a + Nraw.eval a * Ncol.eval a) * P * Δ := by
      have hW_eq : ∀ x > 0, ys.filtWu PF ρ χ F T hβs x = (ys.cutVu ν ρ χ F x - qs * Ss.chiU .weak x) - qa * Ss.chiU .amp x ∧
          ys.filtWv PF ρ χ F T hβs x = (ys.cutVv ν ρ χ T x - qs * Ss.chiV .weak x) - qa * Ss.chiV .amp x := fun x _ =>
        ⟨(filtW_eq_cutV_sub_central_of_gaugeG_zero PF ρ χ F T ys hβs hG0 x).1,
         (filtW_eq_cutV_sub_central_of_gaugeG_zero PF ρ χ F T ys hβs hG0 x).2.1⟩
      have hW_int' : IntegrableOn (fun x => (((ys.cutVu ν ρ χ F x - qs * Ss.chiU .weak x) - qa * Ss.chiU .amp x) ^ 2 +
          ((ys.cutVv ν ρ χ T x - qs * Ss.chiV .weak x) - qa * Ss.chiV .amp x) ^ 2) * gw a x) (Ioi 0) :=
        hW_int.congr_fun (fun x hx => by rw [← (hW_eq x hx).1, ← (hW_eq x hx).2]) measurableSet_Ioi
      have h1 := x2Norm_sub_le hV1_int hqa_int hW_int'
      have h2 := x2Norm_sub_le hint_V hqs_int hV1_int
      rw [x2Norm_congr_Ioi hW_eq]
      rw [x2Norm_smul] at h1; rw [x2Norm_smul] at h2
      have hc1 := (hchi_x2 .weak (by simp [centralModes])).2
      have hc2 := (hchi_x2 .amp (by simp [centralModes])).2
      have hq_sum : |qs| * x2Norm a (Ss.chiU .weak) (Ss.chiV .weak) +
          |qa| * x2Norm a (Ss.chiU .amp) (Ss.chiV .amp) ≤ Nraw.eval a * Ncol.eval a * P * Δ := by
        calc |qs| * x2Norm a (Ss.chiU .weak) (Ss.chiV .weak) + |qa| * x2Norm a (Ss.chiU .amp) (Ss.chiV .amp)
            ≤ |qs| * Ncol.eval a + |qa| * Ncol.eval a :=
              add_le_add (mul_le_mul_of_nonneg_left hc1 (abs_nonneg _)) (mul_le_mul_of_nonneg_left hc2 (abs_nonneg _))
          _ = (|qs| + |qa|) * Ncol.eval a := by ring
          _ ≤ (Nraw.eval a * P * Δ) * Ncol.eval a :=
              mul_le_mul_of_nonneg_right hQ_bd (Ncol.eval_nonneg ha_pos.le)
          _ = Nraw.eval a * Ncol.eval a * P * Δ := by ring
      nlinarith only [h1, h2, hV_x2, hq_sum]
    have hkFa_int : IntegrableOn (fun x => ((y.k s * refFaU ν (y.β s) x) ^ 2 +
        (y.k s * refFaV ν (y.β s) x) ^ 2) * gw a x) (Ioi 0) := by
      have heq : (fun x => ((y.k s * refFaU ν (y.β s) x) ^ 2 + (y.k s * refFaV ν (y.β s) x) ^ 2) * gw a x) =
          (fun x => y.k s ^ 2 * ((refFaU ν (y.β s) x ^ 2 + refFaV ν (y.β s) x ^ 2) * gw a x)) := by funext x; ring
      rw [heq]; exact hFa_x2.1.const_mul (y.k s ^ 2)
    have hR_int : IntegrableOn (fun x => ((ys.filtWu PF ρ χ F T hβs x + y.k s * refFaU ν (y.β s) x) ^ 2 +
        (ys.filtWv PF ρ χ F T hβs x + y.k s * refFaV ν (y.β s) x) ^ 2) * gw a x) (Ioi 0) := by
      have hW_eq : ∀ x, ys.filtWu PF ρ χ F T hβs x = (ys.cutVu ν ρ χ F x - qs * Ss.chiU .weak x) - qa * Ss.chiU .amp x ∧
          ys.filtWv PF ρ χ F T hβs x = (ys.cutVv ν ρ χ T x - qs * Ss.chiV .weak x) - qa * Ss.chiV .amp x := fun x =>
        ⟨(filtW_eq_cutV_sub_central_of_gaugeG_zero PF ρ χ F T ys hβs hG0 x).1,
         (filtW_eq_cutV_sub_central_of_gaugeG_zero PF ρ χ F T ys hβs hG0 x).2.1⟩
      have hWu_c : ContinuousOn (ys.filtWu PF ρ χ F T hβs) (Ici 0) :=
        ((hVu_c.sub (continuousOn_const.mul (hchi_c .weak).1)).sub
          (continuousOn_const.mul (hchi_c .amp).1)).congr fun x _ => (hW_eq x).1
      have hWv_c : ContinuousOn (ys.filtWv PF ρ χ F T hβs) (Ici 0) :=
        ((hVv_c.sub (continuousOn_const.mul (hchi_c .weak).2)).sub
          (continuousOn_const.mul (hchi_c .amp).2)).congr fun x _ => (hW_eq x).2
      have hm1 : AEStronglyMeasurable (fun x => ys.filtWu PF ρ χ F T hβs x + y.k s * refFaU ν (y.β s) x) (volume.restrict (Ioi 0)) :=
        ((hWu_c.add (continuousOn_const.mul hFaU_c)).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
      have hm2 : AEStronglyMeasurable (fun x => ys.filtWv PF ρ χ F T hβs x + y.k s * refFaV ν (y.β s) x) (volume.restrict (Ioi 0)) :=
        ((hWv_c.add (continuousOn_const.mul hFaV_c)).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
      refine ((hW_int.add hkFa_int).const_mul 2).mono' (((hm1.pow 2).add (hm2.pow 2)).mul (continuous_gw a).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le)]
      have hsq : (ys.filtWu PF ρ χ F T hβs x + y.k s * refFaU ν (y.β s) x) ^ 2 +
            (ys.filtWv PF ρ χ F T hβs x + y.k s * refFaV ν (y.β s) x) ^ 2 ≤
          2 * ((ys.filtWu PF ρ χ F T hβs x ^ 2 + ys.filtWv PF ρ χ F T hβs x ^ 2) +
            ((y.k s * refFaU ν (y.β s) x) ^ 2 + (y.k s * refFaV ν (y.β s) x) ^ 2)) := by
        nlinarith [sq_nonneg (ys.filtWu PF ρ χ F T hβs x - y.k s * refFaU ν (y.β s) x),
          sq_nonneg (ys.filtWv PF ρ χ F T hβs x - y.k s * refFaV ν (y.β s) x)]
      exact (mul_le_mul_of_nonneg_right hsq (gw_pos a x).le).trans_eq (by dsimp only [Pi.add_apply]; ring)
    have hR_x2 : x2Norm a (ys.remRu PF ρ χ F T hβs) (ys.remRv PF ρ χ F T hβs) ≤ N.eval a * P * Δ := by
      have hR_eq : ∀ x > 0, ys.remRu PF ρ χ F T hβs x = ys.filtWu PF ρ χ F T hβs x + y.k s * refFaU ν (y.β s) x ∧
          ys.remRv PF ρ χ F T hβs x = ys.filtWv PF ρ χ F T hβs x + y.k s * refFaV ν (y.β s) x := fun x _ =>
        ⟨(filtW_eq_cutV_sub_central_of_gaugeG_zero PF ρ χ F T ys hβs hG0 x).2.2.1,
         (filtW_eq_cutV_sub_central_of_gaugeG_zero PF ρ χ F T ys hβs hG0 x).2.2.2⟩
      rw [x2Norm_congr_Ioi hR_eq]
      have h1 := x2Norm_add_le hW_int hkFa_int hR_int
      rw [x2Norm_smul] at h1
      have h2 : |y.k s| * x2Norm a (refFaU ν (y.β s)) (refFaV ν (y.β s)) ≤ Nk.eval a * Ncol.eval a * P * Δ := by
        calc |y.k s| * x2Norm a (refFaU ν (y.β s)) (refFaV ν (y.β s))
            ≤ (Nk.eval a * Δ) * (Ncol.eval a * P) :=
              mul_le_mul hk_le hFa_x2.2 (x2Norm_nonneg _ _ _) (mul_nonneg (Nk.eval_nonneg ha_pos.le) hΔ_pos.le)
          _ = Nk.eval a * Ncol.eval a * P * Δ := by ring
      have hN_eval : N.eval a = Nraw.eval a + Nraw.eval a * Ncol.eval a + Nk.eval a * Ncol.eval a := by
        dsimp only [N]; rw [PosPoly.eval_add, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_mul]
      rw [hN_eval]; nlinarith only [h1, hW_x2, h2]
    have hW_le_N : x2Norm a (ys.filtWu PF ρ χ F T hβs) (ys.filtWv PF ρ χ F T hβs) ≤ N.eval a * P * Δ := by
      have hN_eval : N.eval a = Nraw.eval a + Nraw.eval a * Ncol.eval a + Nk.eval a * Ncol.eval a := by
        dsimp only [N]; rw [PosPoly.eval_add, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_mul]
      rw [hN_eval]
      have hnn : 0 ≤ Nk.eval a * Ncol.eval a * P * Δ :=
        mul_nonneg (mul_nonneg (mul_nonneg (Nk.eval_nonneg ha_pos.le) (Ncol.eval_nonneg ha_pos.le)) hP_pos.le) hΔ_pos.le
      nlinarith only [hW_x2, hnn]
    exact ⟨hR_x2, hW_le_N⟩
  · exact ⟨PosPoly.const 1 one_pos, βmin, le_rfl,
      fun F₀ T₀ F T τmax y s₀ S hctx => absurd (chartCtx_two_le_rho hctx) hρ⟩

/-- **Headline A1 (`#23 fimiv7:rawX`, paper line 25408) for `Φ.PF`**:
fully unconditional for any `Φ : FinalData ν wPin`, `ρ : ℕ`, `C : CutsData`, `χ : ℝ → ℝ`. -/
theorem fimiv7_rawX_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) :
    fimiv7_rawX_statement' Φ.PF ρ C χ :=
  fimiv7_rawX_of_compat'' Φ.PF ρ C χ
    (K.filteredprepv6_rawreserve_final Φ ρ C χ)
    (K.filteredprepv6_compatibility_final Φ ρ C χ)
    (K.filteredprepv6_columns_final Φ C)

/-! ### Section 3: A2a — `#32 fimiv7:Farow` (`fimiv7_Farow_of_kernelWindow`, `fimiv7_Farow_final`) -/

/-- **A2a (`#32 fimiv7:Farow`, paper line 26308) from any uniform `KernelWindow wPin ε`**:
in exact paper cut order `0 ≤ H → ∃ K₀, ∀ ρ C, C.H = H → K₀ ≤ C.Kin → fimiv7_Farow_statement' Φ.PF ρ C`. -/
theorem fimiv7_Farow_of_kernelWindow {ν ε : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (hker : KernelWindow wPin ε) (hν : ν⁻¹ < 1 + ε)
    {H : ℝ} (hH : 0 ≤ H) :
    ∃ K₀ : ℝ, ∀ (ρ : ℕ) (C : CutsData), C.H = H → K₀ ≤ C.Kin →
      fimiv7_Farow_statement' Φ.PF ρ C := by
  obtain ⟨K₀, hFaRows⟩ := centralspacev4_Fa_rows_final Φ hH
  exact ⟨K₀, fun ρ C hCH hKin =>
    Dyn.VIIA.fimiv7_Farow_of Φ.PF ρ C
      (K.filteredprepv6_columns_final Φ C)
      (Dyn.VI.filteredprepv6_nearby_proved ν C)
      (K.frozenallv4_eig_loc_final Φ)
      (hker.opnorm hν C)
      (hFaRows C hCH hKin)
      (S.geomprepv4_Fa_diff_final Φ.hν1 Φ.hν2 C)⟩

/-- **Headline A2a (`#32 fimiv7:Farow`, paper line 26308) for `Φ.PF`**:
instantiated at Track K's uniform diffusivity window `K.kernelEpsStar` in clean paper cut order. -/
theorem fimiv7_Farow_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (hν : ν⁻¹ < 1 + K.kernelEpsStar)
    {H : ℝ} (hH : 0 ≤ H) :
    ∃ K₀ : ℝ, ∀ (ρ : ℕ) (C : CutsData), C.H = H → K₀ ≤ C.Kin →
      fimiv7_Farow_statement' Φ.PF ρ C :=
  fimiv7_Farow_of_kernelWindow Φ (K.kernelWindow_at_kernelEpsStar Φ.hwPin) hν hH

end ThermoBlowup.Dyn.Final.A
