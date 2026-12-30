/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track F (File 4): `AdmissibleInputs_final` & Joint `C^∞` Continuity (F2, N18, S12)

1. `AdmissibleInputs_final`: exact SEAMS S12 repair of `Dyn.VIIC.Need.AdmissibleInputs`
   (`DynVIIC6.lean:35`), moving the `∀ M₀ Pf Pamp` smoothness/joint-continuity threshold `βsm`
   after `(M₀, Pf, Pamp)` (just as `Dyn.VIIC.Need.NeglInputs` already does for `βop`).
2. `not_admissibleInputs`: formal counterexample proving `¬ Dyn.VIIC.Need.AdmissibleInputs Φ.PF ρ C χ`
   for the literal pre-S12 quantifier order (fixing `β₀ ≥ βaux` and taking `M₀` large causes
   `1 + 2 * familyB0` to vanish at `α = (-1/2, 0, 0, 0) ∈ box`, blowing up `familyT0(α, 0)`).
3. `contDiff_comp_abs_of_const_near_zero`, `contDiffOn_iteratedDeriv_snd`: clean joint `C^∞`
   continuity of all `X`-derivatives on open product sets `U ×ˢ univ`.
4. `familyF0_familyT0_contDiffOn_open`: joint `C^∞` regularity of `(α, X) ↦ familyF0/T0 α X`
   on `U ×ˢ univ` where `U = {α | 0 < 1 + 2 * familyB0 α}`.
5. **Headline theorem**:
   - `admissibleInputs_final_proved : AdmissibleInputs_final Φ.PF ρ C χ` (100% unconditional
     for every `Φ : FinalData ν wPin`).
-/
import ThermoBlowup.FinF2
import ThermoBlowup.DynVIIC6

open Real Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff

namespace ThermoBlowup.Dyn.Final.F

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.PF ThermoBlowup.Dyn.V
open ThermoBlowup.Dyn.Final.S
open ThermoBlowup.Modes

/-! ### 1. SEAMS S12-repaired `AdmissibleInputs_final` and formal counterexample to literal `AdmissibleInputs` -/

/-- **SEAMS S12-repaired `AdmissibleInputs`**: identical to `Dyn.VIIC.Need.AdmissibleInputs`
(`DynVIIC6.lean:35`), except that the smoothness/joint-continuity threshold `βsm` for
`(familyF0, familyT0)` on `box(M₀, Pf, Pamp)` may depend on `(M₀, Pf, Pamp)` (so that
`1 / 2 ≤ 1 + 2 * familyB0` holds on `box`, keeping `familyH0 = log(1 + 2 * b₀) / 2` smooth). -/
def AdmissibleInputs_final {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ →
  (∃ ell : ℝ → ℝ, IsHotFlattening C.R ell) ∧
  ∃ (Np : PosPoly) (ch Cf cf ηh : ℝ) (Naux : PosPoly),
    0 < ch ∧ 0 < Cf ∧ 0 < cf ∧
    (∀ Cbig : CutsData, ∃ βH : ℝ, βmin ≤ βH ∧
      ∀ β ≥ βH, ProfileHypH1_H9 ν β Cbig Np ch Cf cf ηh) ∧
    (∃ βaux : ℝ, βmin ≤ βaux ∧
      ∀ β₀ (hβ₀ : βmin ≤ β₀), βaux ≤ β₀ →
        let a₀ := refA ν β₀; let P₀ := refP ν β₀
        let S₀ := PF.five β₀ hβ₀
        (∀ x ≥ 0, 0 ≤ profF ν β₀ x) ∧
        a₀ + refMu ν β₀ ≤ S₀.eig .frame2 ∧
        frameVarpi ν β₀ (S₀.eig .frame1) Np ≤ P₀ ^ (omega0 ρ / 2) ∧
        |S₀.pinCoeff .amp| ≤ Naux.eval a₀ / P₀ ∧
        (∀ i ∈ selectedModes,
          ContDiff ℝ 1 (S₀.chiU i) ∧ ContDiff ℝ 1 (S₀.chiV i)) ∧
        (∀ K₀ ∈ Icc C.Kminus C.Kplus, ∀ h₀ : ℝ, |h₀| ≤ 1 →
          ∀ x ∈ Icc 0 (C.Xc + 1),
            |(ChartState.mk β₀ K₀ h₀ 0 0).yh ν x| ≤ Naux.eval a₀ * P₀)) ∧
    (∀ (M₀ Pf Pamp : PosPoly), 1 ≤ Pf.coeff 0 → 1 ≤ Pamp.coeff 0 →
      ∃ βsm : ℝ, βmin ≤ βsm ∧
        ∀ (β₀ K₀ : ℝ) (hβ₀ : βmin ≤ β₀),
          βsm ≤ β₀ → C.Kminus ≤ K₀ → K₀ ≤ C.Kplus →
          let a₀ := refA ν β₀; let P₀ := refP ν β₀
          let box : Set (Fin 4 → ℝ) := {α | InAlphaRange ρ M₀ Pf Pamp a₀ P₀ β₀ α}
          (∀ α ∈ box,
            ContDiff ℝ ∞ (familyF0 PF ρ C χ β₀ K₀ hβ₀ α) ∧
            ContDiff ℝ ∞ (familyT0 PF ρ C χ β₀ K₀ hβ₀ α)) ∧
          ∀ k : ℕ,
            ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
              iteratedDeriv k (familyF0 PF ρ C χ β₀ K₀ hβ₀ p.1) p.2)
              (box ×ˢ Icc (-(2 * C.R + 1)) (2 * C.R + 1)) ∧
            ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
              iteratedDeriv k (familyT0 PF ρ C χ β₀ K₀ hβ₀ p.1) p.2)
              (box ×ˢ Icc (-(2 * C.R + 1)) (2 * C.R + 1)))

/-- **SEAMS S12 formal counterexample**: the literal pre-S12 `Dyn.VIIC.Need.AdmissibleInputs`
(where `∃ βaux` precedes `∀ M₀ Pf Pamp`) is **FALSE** for every `Φ : FinalData ν wPin` under the
standing hypotheses `2/3 < ν < 1`, `2 ≤ ρ`, `pExp ρ < ν⁻¹`, `IsPhysCutoff C.R χ`. -/
theorem not_admissibleInputs {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    (hν1 : 2 / 3 < ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hp : pExp ρ < ν⁻¹)
    (hχ : IsPhysCutoff C.R χ) :
    ¬ Dyn.VIIC.Need.AdmissibleInputs Φ.PF ρ C χ := by
  intro hAdm
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith only [hν1], hν2.le⟩
  obtain ⟨_, Np, ch, Cf, cf, ηh, Naux, _, _, _, _, βaux, hβaux_min, hAux⟩ :=
    hAdm hν1 hν2 hρ hp hχ
  obtain ⟨β_cf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  set β₀ : ℝ := max (max βaux β_cf) 2
  have hβ_aux : βaux ≤ β₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hβ_cf' : β_cf ≤ β₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hβ₀2 : 2 ≤ β₀ := le_max_right _ _
  have hβ₀ : Φ.β₁ ≤ β₀ := hβaux_min.trans hβ_aux
  have hβ₀_pos : 0 < β₀ := by linarith only [hβ₀2]
  have hCF := hcf β₀ hβ_cf' ν hνI
  let a₀ := refA ν β₀
  let P₀ := refP ν β₀
  let S₀ := Φ.PF.five β₀ hβ₀
  have hP₀8 : (10 : ℝ) ^ 8 ≤ P₀ := hCF.hPb
  have hP₀0 : 0 < P₀ := by linarith only [hP₀8]
  -- Choose `M₀` large enough that `deltaFlat ρ P₀ (deltaScale M₀ ρ a₀ β₀) ≥ 1`
  set M_val : ℝ := β₀ ^ (pExp ρ - 1) * P₀ ^ (omega0 ρ) + 1
  have hM_pos : 0 < M_val := by
    have : 0 ≤ β₀ ^ (pExp ρ - 1) * P₀ ^ (omega0 ρ) := by positivity
    dsimp only [M_val]; linarith only [this]
  let M₀ : PosPoly := PosPoly.const M_val hM_pos
  let Pf : PosPoly := PosPoly.const 1 one_pos
  let Pamp : PosPoly := PosPoly.const 1 one_pos
  have hPf1 : 1 ≤ Pf.coeff 0 := by simp [Pf, PosPoly.const]
  have hPamp1 : 1 ≤ Pamp.coeff 0 := by simp [Pamp, PosPoly.const]
  have hΔb_ge1 : 1 ≤ deltaFlat ρ P₀ (deltaScale M₀ ρ a₀ β₀) := by
    unfold deltaFlat deltaScale
    simp only [M₀, PosPoly.eval_const]
    have h1 : (β₀ ^ (pExp ρ - 1) * P₀ ^ (omega0 ρ) + 1) * β₀ ^ (1 - pExp ρ) * P₀ ^ (-omega0 ρ) =
        1 + β₀ ^ (1 - pExp ρ) * P₀ ^ (-omega0 ρ) := by
      have hβc : β₀ ^ (pExp ρ - 1) * β₀ ^ (1 - pExp ρ) = 1 := by
        rw [← Real.rpow_add hβ₀_pos, show pExp ρ - 1 + (1 - pExp ρ) = 0 by ring, Real.rpow_zero]
      have hPc : P₀ ^ (omega0 ρ) * P₀ ^ (-omega0 ρ) = 1 := by
        rw [← Real.rpow_add hP₀0, add_neg_cancel, Real.rpow_zero]
      calc (β₀ ^ (pExp ρ - 1) * P₀ ^ (omega0 ρ) + 1) * β₀ ^ (1 - pExp ρ) * P₀ ^ (-omega0 ρ)
          = (β₀ ^ (pExp ρ - 1) * β₀ ^ (1 - pExp ρ)) * (P₀ ^ (omega0 ρ) * P₀ ^ (-omega0 ρ)) +
              β₀ ^ (1 - pExp ρ) * P₀ ^ (-omega0 ρ) := by ring
        _ = 1 + β₀ ^ (1 - pExp ρ) * P₀ ^ (-omega0 ρ) := by rw [hβc, hPc, mul_one]
    rw [h1]
    have : 0 ≤ β₀ ^ (1 - pExp ρ) * P₀ ^ (-omega0 ρ) := by positivity
    linarith only [this]
  -- Extract continuity of `familyT0` on `box ×ˢ [-(2R+1), 2R+1]` at `K₀ = C.Kminus`
  have hContT0 := ((hAux β₀ hβ₀ hβ_aux).2.2.2.2.2.2 M₀ Pf Pamp C.Kminus hPf1 hPamp1 le_rfl C.hKmp).2 0 |>.2
  -- Restrict to the curve `t ↦ (α_t, 0)` on `t ∈ [-1/2, 0]`
  let αOf : ℝ → Fin 4 → ℝ := fun t j => if j = 0 then t else 0
  have hα_in : ∀ t ∈ Icc (-1 / 2 : ℝ) 0, InAlphaRange ρ M₀ Pf Pamp a₀ P₀ β₀ (αOf t) := by
    intro t ht
    have ht_abs : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
    have hΔ0_nn : 0 ≤ deltaScale M₀ ρ a₀ β₀ := by
      unfold deltaScale; simp only [M₀, PosPoly.eval_const]; positivity
    have hrec1 : Pf.recip a₀ = 1 := by simp [PosPoly.recip, Pf, PosPoly.eval_const]
    have hrec2 : Pamp.recip a₀ = 1 := by simp [PosPoly.recip, Pamp, PosPoly.eval_const]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [αOf, ↓reduceIte]; linarith only [ht_abs, hΔb_ge1]
    · simp only [αOf, show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte, abs_zero]; linarith only [hΔb_ge1]
    · simp only [αOf, show (2 : Fin 4) ≠ 0 by decide, ↓reduceIte, abs_zero]
      rw [hrec1]; positivity
    · simp only [αOf, show (3 : Fin 4) ≠ 0 by decide, ↓reduceIte, abs_zero]
      rw [hrec2]; positivity
  have hcurve_cont : Continuous (fun t : ℝ => (αOf t, (0 : ℝ))) := by
    refine Continuous.prodMk ?_ continuous_const
    rw [continuous_pi_iff]
    intro j
    by_cases hj : j = 0
    · subst hj; exact continuous_id.congr fun t => by simp [αOf]
    · exact (continuous_const (y := (0 : ℝ))).congr fun t => by simp [αOf, hj]
  have h0_in : (0 : ℝ) ∈ Icc (-(2 * C.R + 1)) (2 * C.R + 1) :=
    ⟨by linarith only [C.hR_pos], by linarith only [C.hR_pos]⟩
  have hT_cont : ContinuousOn (fun t : ℝ => familyT0 Φ.PF ρ C χ β₀ C.Kminus hβ₀ (αOf t) 0) (Icc (-1 / 2) 0) := by
    have hcomp := hContT0.comp hcurve_cont.continuousOn fun t ht => ⟨hα_in t ht, h0_in⟩
    simpa only [Function.comp_def, iteratedDeriv_zero] using hcomp
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 / 2 : ℝ)) (b := 0)).exists_bound_of_continuousOn hT_cont
  -- Evaluate `familyT0 ... (αOf t) 0` explicitly on `t ∈ (-1/2, 0]`
  have hχ0 : χ 0 = 1 := hχ.2.2.2.1 0 (by rw [abs_zero]; exact C.hR_pos.le)
  have hκ10 : kappa1Cutoff C.Xc 0 = 1 := (isKappa1_kappa1Cutoff C.Xc).2.2.1 0 C.hXc_pos.le
  have hq_pos : 0 < β₀ / C.Kminus := div_pos hβ₀_pos C.hKminus_pos
  have hB0_eq : ∀ t : ℝ, familyB0 Φ.PF β₀ hβ₀ (αOf t) = t := fun t => by
    unfold familyB0 FiveModeData.pinCoeff
    simp only [αOf, ↓reduceIte, show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
      show (3 : Fin 4) ≠ 0 by decide, zero_mul, add_zero]
    rw [S₀.hnorm_frame1, mul_one]
  set C0 : ℝ := ((ChartState.mk β₀ C.Kminus 0 0 0).Theta ρ) +
    (profW ν β₀ 0 - calW β₀) / (β₀ / C.Kminus)
  set C1 : ℝ := S₀.chiV .frame1 0 / (β₀ / C.Kminus)
  have hT_eq : ∀ t : ℝ, familyT0 Φ.PF ρ C χ β₀ C.Kminus hβ₀ (αOf t) 0 =
      C0 + t * C1 - Real.log (1 + 2 * t) / (β₀ / C.Kminus) := fun t => by
    unfold familyT0 initStateOfAlpha ChartState.Theta ChartState.yh ChartState.Wh ChartState.q
      familyH0 familyZ truncOp
    simp only [abs_zero, zero_div, hχ0, one_mul, hκ10, hB0_eq t,
      αOf, ↓reduceIte, show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
      show (3 : Fin 4) ≠ 0 by decide, zero_mul, add_zero]
    dsimp only [C0, C1, ChartState.Theta, S₀]
    field_simp [hq_pos.ne']; ring
  -- Pick `t = -1/2 + exp(-M) / 2 ∈ [-1/2, 0]` with `M` huge to contradict `|familyT0| ≤ B`
  set M : ℝ := (|B| + |C0| + |C1| + 1) * (β₀ / C.Kminus) + 1
  have hM_ge1 : 1 ≤ M := by
    have : 0 ≤ (|B| + |C0| + |C1| + 1) * (β₀ / C.Kminus) := by positivity
    dsimp only [M]; linarith only [this]
  set t0 : ℝ := -1 / 2 + Real.exp (-M) / 2
  have hexp_le1 : Real.exp (-M) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hM_ge1])
  have ht0_mem : t0 ∈ Icc (-1 / 2 : ℝ) 0 :=
    ⟨by dsimp only [t0]; linarith only [Real.exp_pos (-M)], by dsimp only [t0]; linarith only [hexp_le1]⟩
  have h12t0 : 1 + 2 * t0 = Real.exp (-M) := by dsimp only [t0]; ring
  have hlog : Real.log (1 + 2 * t0) = -M := by rw [h12t0, Real.log_exp]
  have hbd := hB t0 ht0_mem
  rw [Real.norm_eq_abs, hT_eq t0, hlog] at hbd
  have ht0_abs : |t0| ≤ 1 := abs_le.mpr ⟨by linarith only [ht0_mem.1], by linarith only [ht0_mem.2]⟩
  have hC1_t0 : |t0 * C1| ≤ |C1| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg C1) ht0_abs
  have hval : C0 + t0 * C1 - (-M) / (β₀ / C.Kminus) ≤ B := (abs_le.mp hbd).2
  have hM_div : M / (β₀ / C.Kminus) = |B| + |C0| + |C1| + 1 + 1 / (β₀ / C.Kminus) := by
    dsimp only [M]; field_simp [hq_pos.ne', hβ₀_pos.ne', C.hKminus_pos.ne']
  have hneg : -(-M / (β₀ / C.Kminus)) = M / (β₀ / C.Kminus) := by ring
  have hB_le : B ≤ |B| := le_abs_self B
  have hC0_le : -|C0| ≤ C0 := neg_abs_le C0
  have hC1_le : -|C1| ≤ t0 * C1 := (abs_le.mp hC1_t0).1
  have h1q : 0 < 1 / (β₀ / C.Kminus) := by positivity
  linarith only [hval, hM_div, hneg, hB_le, hC0_le, hC1_le, h1q]

/-! ### 2. Smoothness of `g ∘ abs` and joint `C^∞` continuity of `X`-derivatives -/

/-- If `g : ℝ → ℝ` is `C^∞` and constant on `(-ε, ε)` (`ε > 0`), then `x ↦ g |x|` is globally `C^∞`. -/
lemma contDiff_comp_abs_of_const_near_zero {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    {ε c : ℝ} (hε : 0 < ε) (hconst : ∀ x, |x| < ε → g x = c) :
    ContDiff ℝ ∞ (fun x => g |x|) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · have hev : (fun t => g |t|) =ᶠ[𝓝 x] fun t => g (-t) := by
      filter_upwards [isOpen_Iio.mem_nhds (show x ∈ Iio (0 : ℝ) from hneg)] with t ht
      rw [abs_of_neg (mem_Iio.mp ht)]
    exact ((hg.contDiffAt.comp x contDiff_neg.contDiffAt).congr_of_eventuallyEq hev)
  · have hev : (fun t => g |t|) =ᶠ[𝓝 (0 : ℝ)] fun _ => c := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      exact hconst |t| (by rwa [abs_abs])
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hev : (fun t => g |t|) =ᶠ[𝓝 x] g := by
      filter_upwards [isOpen_Ioi.mem_nhds (show x ∈ Ioi (0 : ℝ) from hpos)] with t ht
      rw [abs_of_pos (mem_Ioi.mp ht)]
    exact hg.contDiffAt.congr_of_eventuallyEq hev

/-- If `F : (Fin 4 → ℝ) × ℝ → ℝ` is `ContDiffOn ℝ ∞` on `U ×ˢ univ` with `U` open, then for every
`k : ℕ`, `(α, X) ↦ iteratedDeriv k (fun t => F (α, t)) X` is `ContDiffOn ℝ ∞` on `U ×ˢ univ`
(and hence `ContinuousOn` on `U ×ˢ univ`). -/
lemma contDiffOn_iteratedDeriv_snd {U : Set (Fin 4 → ℝ)} (hU : IsOpen U)
    {F : (Fin 4 → ℝ) × ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F (U ×ˢ univ)) :
    ∀ k : ℕ, ContDiffOn ℝ ∞
      (fun p : (Fin 4 → ℝ) × ℝ => iteratedDeriv k (fun t => F (p.1, t)) p.2) (U ×ˢ univ) := by
  have hOpen : IsOpen (U ×ˢ (univ : Set ℝ)) := hU.prod isOpen_univ
  intro k
  induction k with
  | zero =>
    simpa only [iteratedDeriv_zero] using hF
  | succ k ih =>
    set G : (Fin 4 → ℝ) × ℝ → ℝ := fun p => iteratedDeriv k (fun t => F (p.1, t)) p.2
    have hG_fderiv : ContDiffOn ℝ ∞ (fun p => fderiv ℝ G p ((0 : Fin 4 → ℝ), (1 : ℝ))) (U ×ˢ univ) := by
      have hf : ContDiffOn ℝ ∞ (fderiv ℝ G) (U ×ˢ univ) :=
        ih.fderiv_of_isOpen hOpen (by simp)
      exact (ContinuousLinearMap.apply ℝ ℝ ((0 : Fin 4 → ℝ), (1 : ℝ))).contDiff.comp_contDiffOn hf
    refine hG_fderiv.congr fun p hp => ?_
    rw [iteratedDeriv_succ]
    have hdiff : DifferentiableAt ℝ G p :=
      (ih.contDiffAt (hOpen.mem_nhds hp)).differentiableAt (by simp)
    have hline : HasDerivAt (fun t : ℝ => (p.1, t)) ((0 : Fin 4 → ℝ), (1 : ℝ)) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt p.2 hline).deriv

/-! ### 3. Joint `C^∞` regularity of `familyF0` and `familyT0` on `{1 + 2 * familyB0 > 0} × ℝ` -/

set_option maxHeartbeats 800000 in
/-- On the open set `U = {α | 0 < 1 + 2 * familyB0 α}`, both `(α, X) ↦ familyF0 α X` and
`(α, X) ↦ familyT0 α X` are `ContDiffOn ℝ ∞` on `U ×ˢ univ` for all sufficiently large `β₀`. -/
theorem familyF0_familyT0_contDiffOn_open {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (ρ : ℕ) (C : CutsData) {χ : ℝ → ℝ} (hχ : IsPhysCutoff C.R χ) :
    ∃ β₀_min : ℝ, Φ.β₁ ≤ β₀_min ∧
      ∀ (β₀ K₀ : ℝ) (hβ₀ : Φ.β₁ ≤ β₀), β₀_min ≤ β₀ →
        let U : Set (Fin 4 → ℝ) := {α | 0 < 1 + 2 * familyB0 Φ.PF β₀ hβ₀ α}
        IsOpen U ∧
        ContDiffOn ℝ ∞ (fun p : (Fin 4 → ℝ) × ℝ => familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ p.1 p.2) (U ×ˢ univ) ∧
        ContDiffOn ℝ ∞ (fun p : (Fin 4 → ℝ) × ℝ => familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ p.1 p.2) (U ×ˢ univ) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨Φ.hν1, Φ.hν2.le⟩
  obtain ⟨β_sm, _, hsm⟩ := Dyn.V.prof_physODE_and_smooth
  obtain ⟨β_chi, hβ_chi_min, hchi_sm⟩ := chi_contDiff_top_final Φ
  obtain ⟨β_cf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  set β₀_min : ℝ := max (max β_chi β_sm) (max β_cf (Real.exp (2 / C.Kf + 2)))
  refine ⟨β₀_min, hβ_chi_min.trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun β₀ K₀ hβ₀ hβs => ?_⟩
  have hβ_chi' : β_chi ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hβs
  have hβ_sm' : β_sm ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hβs
  have hβ_cf' : β_cf ≤ β₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hβs
  have hβ_exp : Real.exp (2 / C.Kf + 2) ≤ β₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans hβs
  let S₀ := Φ.PF.five β₀ hβ₀
  let P₀ := refP ν β₀
  let Zf := C.Kf * Real.log P₀
  have hCF := hcf β₀ hβ_cf' ν hνI
  have hP₀8 : (10 : ℝ) ^ 8 ≤ P₀ := hCF.hPb
  have hP₀0 : 0 < P₀ := by linarith only [hP₀8]
  have hPβ : β₀ ≤ P₀ := hCF.hPβ
  have hZf_big : 2 ≤ Zf := by
    have hl := Real.log_le_log (Real.exp_pos _) (hβ_exp.trans hPβ)
    rw [Real.log_exp] at hl
    have := mul_le_mul_of_nonneg_left hl C.hKf.le
    have heq : C.Kf * (2 / C.Kf + 2) = 2 + 2 * C.Kf := by field_simp [C.hKf.ne']
    dsimp only [Zf]; linarith only [this, heq, C.hKf]
  obtain ⟨_, hF_sm, hW_sm⟩ := hsm ν hνI β₀ hβ_sm'
  -- Smoothness of `1 + 2 * familyB0`, openness of `U`, and smoothness of `familyH0`, `lam0`, `Wh` on `U`
  have hcoord : ∀ j : Fin 4, ContDiff ℝ ∞ (fun α : Fin 4 → ℝ => α j) := fun j =>
    contDiff_apply ℝ (fun _ : Fin 4 => ℝ) j
  have hB0_cd : ContDiff ℝ ∞ (familyB0 Φ.PF β₀ hβ₀) := by
    unfold familyB0
    exact ((((hcoord 0).mul contDiff_const).add ((hcoord 1).mul contDiff_const)).add
      ((hcoord 2).mul contDiff_const)).add ((hcoord 3).mul contDiff_const)
  have h12B0_cd : ContDiff ℝ ∞ (fun α => 1 + 2 * familyB0 Φ.PF β₀ hβ₀ α) :=
    contDiff_const.add (contDiff_const.mul hB0_cd)
  let U : Set (Fin 4 → ℝ) := {α | 0 < 1 + 2 * familyB0 Φ.PF β₀ hβ₀ α}
  have hU_open : IsOpen U := isOpen_lt continuous_const h12B0_cd.continuous
  have hH0_U : ContDiffOn ℝ ∞ (familyH0 Φ.PF β₀ hβ₀) U := by
    unfold familyH0
    exact (h12B0_cd.contDiffOn.log fun α hα => ne_of_gt hα).div_const 2
  have hH0_cd : ContDiffOn ℝ ∞ (fun p : (Fin 4 → ℝ) × ℝ => familyH0 Φ.PF β₀ hβ₀ p.1) (U ×ˢ univ) :=
    hH0_U.comp contDiff_fst.contDiffOn fun p hp => hp.1
  have hlam_cd : ContDiffOn ℝ ∞ (fun p : (Fin 4 → ℝ) × ℝ => (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ p.1).lam ρ) (U ×ˢ univ) := by
    have h1 : ContDiffOn ℝ ∞ (fun p : (Fin 4 → ℝ) × ℝ =>
        Real.exp ((calW β₀ - chartB ρ β₀ K₀) / 2 + familyH0 Φ.PF β₀ hβ₀ p.1)) (U ×ˢ univ) :=
      (contDiffOn_const.add hH0_cd).exp
    exact h1.congr fun p _ => rfl
  have harg_cd : ContDiffOn ℝ ∞ (fun p : (Fin 4 → ℝ) × ℝ =>
      p.2 / (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ p.1).lam ρ) (U ×ˢ univ) :=
    contDiff_snd.contDiffOn.div hlam_cd fun p _ => (Real.exp_pos _).ne'
  -- Smooth even cutoff weights `w1Even x = κ₁ |x| * κ₂ (η₀ |x|)` and `w2Even x = κ₁ |x|`
  have hκ1_even_cd : ContDiff ℝ ∞ (fun x => kappa1Cutoff C.Xc |x|) :=
    contDiff_comp_abs_of_const_near_zero (isKappa1_kappa1Cutoff C.Xc).1 one_pos (c := 1) fun x hx =>
      (isKappa1_kappa1Cutoff C.Xc).2.2.1 x (by linarith only [(abs_lt.mp hx).2, C.five_lt_Xc])
  have hκ2_even_cd : ContDiff ℝ ∞ (fun x => kappa2Cutoff Zf (etaCoord P₀ |x|)) := by
    have hcd : ContDiff ℝ ∞ (fun t => kappa2Cutoff Zf (etaCoord P₀ t)) :=
      (isKappa2_kappa2Cutoff Zf).1.comp (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const)))
    exact contDiff_comp_abs_of_const_near_zero hcd one_pos (c := 1) fun x hx => by
      apply (isKappa2_kappa2Cutoff Zf).2.2.1
      have hmul : P₀ * (x - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hP₀0.le (by linarith only [(abs_lt.mp hx).2])
      unfold etaCoord; linarith only [hmul, innerC0_bounds.2, hZf_big]
  -- Evenness of `profF`, `profW`, `S₀.chiU i`, `S₀.chiV i`
  have hF_abs : ∀ x : ℝ, profF ν β₀ |x| = profF ν β₀ x := fun x => by unfold profF; rw [abs_abs]
  have hW_abs : ∀ x : ℝ, profW ν β₀ |x| = profW ν β₀ x := fun x => by unfold profW; rw [abs_abs]
  have hchiV_abs : ∀ (i : ModeIdx) (x : ℝ), S₀.chiV i |x| = S₀.chiV i x := fun i x => by
    unfold FiveModeData.chiV FiveModeData.phiV refFaV profW'
    rw [abs_abs]
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · rw [abs_of_neg hlt]; simp [hlt.le, not_le.mpr hlt]
    · simp
    · rw [abs_of_pos hgt]
  have hchiU_abs' : ∀ (i : ModeIdx) (x : ℝ), S₀.chiU i |x| = S₀.chiU i x := fun i x => by
    unfold FiveModeData.chiU FiveModeData.phiU refFaU profF'
    rw [abs_abs]
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · rw [abs_of_neg hlt]; simp [hlt.le, not_le.mpr hlt]
    · simp
    · rw [abs_of_pos hgt]
  -- Smoothness of `z.1(|X|/λ₀)` and `z.2(|X|/λ₀)` on `U ×ˢ univ`
  have hchi_cd : ∀ i ∈ selectedModes, ContDiff ℝ ∞ (S₀.chiU i) ∧ ContDiff ℝ ∞ (S₀.chiV i) :=
    fun i _ => hchi_sm β₀ hβ₀ hβ_chi' i
  have hsumU_cd : ContDiffOn ℝ ∞ (fun p : (Fin 4 → ℝ) × ℝ =>
      p.1 0 * S₀.chiU .frame1 (p.2 / (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ p.1).lam ρ) +
      p.1 1 * S₀.chiU .frame2 (p.2 / (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ p.1).lam ρ) +
      p.1 2 * S₀.chiU .fast (p.2 / (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ p.1).lam ρ) +
      p.1 3 * S₀.chiU .amp (p.2 / (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ p.1).lam ρ)) (U ×ˢ univ) := by
    have hαi : ∀ j : Fin 4, ContDiffOn ℝ ∞ (fun p : (Fin 4 → ℝ) × ℝ => p.1 j) (U ×ˢ univ) := fun j =>
      ((hcoord j).comp contDiff_fst).contDiffOn
    exact ((((hαi 0).mul ((hchi_cd .frame1 (by simp [selectedModes])).1.comp_contDiffOn harg_cd)).add
      ((hαi 1).mul ((hchi_cd .frame2 (by simp [selectedModes])).1.comp_contDiffOn harg_cd))).add
      ((hαi 2).mul ((hchi_cd .fast (by simp [selectedModes])).1.comp_contDiffOn harg_cd))).add
      ((hαi 3).mul ((hchi_cd .amp (by simp [selectedModes])).1.comp_contDiffOn harg_cd))
  have hsumV_cd : ContDiffOn ℝ ∞ (fun p : (Fin 4 → ℝ) × ℝ =>
      p.1 0 * S₀.chiV .frame1 (p.2 / (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ p.1).lam ρ) +
      p.1 1 * S₀.chiV .frame2 (p.2 / (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ p.1).lam ρ) +
      p.1 2 * S₀.chiV .fast (p.2 / (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ p.1).lam ρ) +
      p.1 3 * S₀.chiV .amp (p.2 / (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ p.1).lam ρ)) (U ×ˢ univ) := by
    have hαi : ∀ j : Fin 4, ContDiffOn ℝ ∞ (fun p : (Fin 4 → ℝ) × ℝ => p.1 j) (U ×ˢ univ) := fun j =>
      ((hcoord j).comp contDiff_fst).contDiffOn
    exact ((((hαi 0).mul ((hchi_cd .frame1 (by simp [selectedModes])).2.comp_contDiffOn harg_cd)).add
      ((hαi 1).mul ((hchi_cd .frame2 (by simp [selectedModes])).2.comp_contDiffOn harg_cd))).add
      ((hαi 2).mul ((hchi_cd .fast (by simp [selectedModes])).2.comp_contDiffOn harg_cd))).add
      ((hαi 3).mul ((hchi_cd .amp (by simp [selectedModes])).2.comp_contDiffOn harg_cd))
  have hz1_cd : ContDiffOn ℝ ∞ (fun p : (Fin 4 → ℝ) × ℝ =>
      (familyZ Φ.PF C β₀ hβ₀ p.1).1 (|p.2| / (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ p.1).lam ρ)) (U ×ˢ univ) := by
    have hsm' := ((hκ1_even_cd.comp_contDiffOn harg_cd).mul (hκ2_even_cd.comp_contDiffOn harg_cd)).mul hsumU_cd
    refine hsm'.congr fun p _ => ?_
    have hlam_pos : 0 < (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ p.1).lam ρ := Real.exp_pos _
    have habs_div : |p.2| / (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ p.1).lam ρ =
        |p.2 / (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ p.1).lam ρ| := by
      rw [abs_div, abs_of_pos hlam_pos]
    dsimp only [familyZ, truncOp, etaCoord, Zf, P₀, S₀, Function.comp_apply]
    rw [habs_div, hchiU_abs' .frame1, hchiU_abs' .frame2, hchiU_abs' .fast, hchiU_abs' .amp]
  have hz2_cd : ContDiffOn ℝ ∞ (fun p : (Fin 4 → ℝ) × ℝ =>
      (familyZ Φ.PF C β₀ hβ₀ p.1).2 (|p.2| / (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ p.1).lam ρ)) (U ×ˢ univ) := by
    have hsm' := (hκ1_even_cd.comp_contDiffOn harg_cd).mul hsumV_cd
    refine hsm'.congr fun p _ => ?_
    have hlam_pos : 0 < (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ p.1).lam ρ := Real.exp_pos _
    have habs_div : |p.2| / (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ p.1).lam ρ =
        |p.2 / (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ p.1).lam ρ| := by
      rw [abs_div, abs_of_pos hlam_pos]
    dsimp only [familyZ, truncOp, S₀, Function.comp_apply]
    rw [habs_div, hchiV_abs .frame1, hchiV_abs .frame2, hchiV_abs .fast, hchiV_abs .amp]
  -- Assemble `familyF0` and `familyT0` `ContDiffOn ℝ ∞` on `U ×ˢ univ`
  have hF0_cd : ContDiffOn ℝ ∞ (fun p : (Fin 4 → ℝ) × ℝ => familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ p.1 p.2) (U ×ˢ univ) := by
    have h1 : ContDiffOn ℝ ∞ (fun p : (Fin 4 → ℝ) × ℝ =>
        (ν⁻¹ / (β₀ / K₀)) * χ p.2 *
          (profF ν β₀ (p.2 / (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ p.1).lam ρ) +
            (familyZ Φ.PF C β₀ hβ₀ p.1).1 (|p.2| / (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ p.1).lam ρ))) (U ×ˢ univ) :=
      (contDiffOn_const.mul ((hχ.1.comp contDiff_snd).contDiffOn)).mul ((hF_sm.comp_contDiffOn harg_cd).add hz1_cd)
    refine h1.congr fun p _ => ?_
    have hlam_pos : 0 < (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ p.1).lam ρ := Real.exp_pos _
    have habs_div : |p.2| / (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ p.1).lam ρ =
        |p.2 / (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ p.1).lam ρ| := by
      rw [abs_div, abs_of_pos hlam_pos]
    unfold familyF0 ChartState.q
    dsimp only
    rw [habs_div, hF_abs]
    rfl
  have hT0_cd : ContDiffOn ℝ ∞ (fun p : (Fin 4 → ℝ) × ℝ => familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ p.1 p.2) (U ×ˢ univ) := by
    have h1 : ContDiffOn ℝ ∞ (fun p : (Fin 4 → ℝ) × ℝ =>
        χ p.2 * ((β₀ / ((ρ : ℝ) * K₀)) ^ (1 / ((ρ : ℝ) - 1)) +
          ((profW ν β₀ (p.2 / (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ p.1).lam ρ) -
              (calW β₀ + 2 * familyH0 Φ.PF β₀ hβ₀ p.1)) +
            (familyZ Φ.PF C β₀ hβ₀ p.1).2 (|p.2| / (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ p.1).lam ρ)) /
          (β₀ / K₀))) (U ×ˢ univ) :=
      ((hχ.1.comp contDiff_snd).contDiffOn).mul
        (contDiffOn_const.add ((((hW_sm.comp_contDiffOn harg_cd).sub
          (contDiffOn_const.add (contDiffOn_const.mul hH0_cd))).add hz2_cd).div_const (β₀ / K₀)))
    refine h1.congr fun p _ => ?_
    have hlam_pos : 0 < (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ p.1).lam ρ := Real.exp_pos _
    have habs_div : |p.2| / (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ p.1).lam ρ =
        |p.2 / (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ p.1).lam ρ| := by
      rw [abs_div, abs_of_pos hlam_pos]
    unfold familyT0 ChartState.Theta ChartState.yh ChartState.Wh ChartState.q
    dsimp only
    have hβ_eq : (initStateOfAlpha Φ.PF β₀ K₀ hβ₀ p.1).β = β₀ := rfl
    rw [habs_div, hβ_eq, hW_abs]
    rfl
  exact ⟨hU_open, hF0_cd, hT0_cd⟩

/-! ### 4. F2 Headline Theorem: `admissibleInputs_final_proved` -/

set_option maxHeartbeats 800000 in
/-- **Track F2 headline (N18, S12)**: `AdmissibleInputs_final Φ.PF ρ C χ` holds
**100% unconditionally** for every `Φ : FinalData ν wPin`. -/
theorem admissibleInputs_final_proved {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) :
    AdmissibleInputs_final Φ.PF ρ C χ := by
  intro hν1 hν2 hρ hp hχ
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith only [hν1], hν2.le⟩
  refine ⟨⟨flatEll C.R, flatEll_isHotFlattening C.hR_pos⟩, ?_⟩
  obtain ⟨Np, ch, Cf, cf, ηh, hch, hCf, hcf, _, hProfAll⟩ := canon_profileHypH1_H9_uniform
  obtain ⟨β_fnn, _, hfnn⟩ := profF_nonneg_final Φ
  obtain ⟨β_e2, _, he2⟩ := eig_frame2_ge_final Φ
  obtain ⟨β_vp, _, hvp⟩ := frameVarpi_frame1_le_final Φ hρ Np
  obtain ⟨Namp, β_ap, hβ_ap_min, hap⟩ := amp_pinCoeff_bound_final Φ
  obtain ⟨β_chi, _, hchi_sm⟩ := chi_contDiff_top_final Φ
  obtain ⟨β_ann, _, hann⟩ := base_annulus_and_yh_bounds_final Φ hρ hp C
  obtain ⟨β_cf, hcf_cold⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β_open, hβ_open_min, hopen⟩ := familyF0_familyT0_contDiffOn_open Φ ρ C hχ
  let Naux : PosPoly := Namp.add (PosPoly.const (66 * (C.Xc + 2)) (by have := C.hXc_pos; positivity))
  set βaux : ℝ := max (max (max β_ap β_fnn) (max β_e2 β_vp)) (max (max β_chi β_ann) β_cf)
  refine ⟨Np, ch, Cf, cf, ηh, Naux, hch, hCf, hcf, ?_, ⟨βaux, ?_, ?_⟩, ?_⟩
  · intro Cbig
    obtain ⟨βP, hP⟩ := hProfAll Cbig
    exact ⟨max Φ.β₁ βP, le_max_left _ _, fun β hβ => hP β ((le_max_right _ _).trans hβ) ν hνI⟩
  · exact hβ_ap_min.trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  · intro β₀ hβ₀ hβs
    have h1 := (le_max_left _ _).trans hβs
    have h2 := (le_max_right _ _).trans hβs
    have ha0 : 0 ≤ refA ν β₀ := (Φ.PF.coupled β₀ hβ₀).ha.le
    have hP₀0 : 0 < refP ν β₀ := by
      have hP8 : (10 : ℝ) ^ 8 ≤ refP ν β₀ := (hcf_cold β₀ ((le_max_right _ _).trans h2) ν hνI).hPb
      linarith only [hP8]
    have hNamp_le : Namp.eval (refA ν β₀) ≤ Naux.eval (refA ν β₀) := by
      simp only [Naux, PosPoly.eval_add, PosPoly.eval_const]
      linarith only [C.hXc_pos]
    have h66_le : 66 * (C.Xc + 2) ≤ Naux.eval (refA ν β₀) := by
      simp only [Naux, PosPoly.eval_add, PosPoly.eval_const]
      linarith only [Namp.eval_nonneg ha0]
    refine ⟨hfnn β₀ (((le_max_right _ _).trans (le_max_left _ _)).trans h1),
      he2 β₀ hβ₀ (((le_max_left _ _).trans (le_max_right _ _)).trans h1),
      hvp β₀ hβ₀ (((le_max_right _ _).trans (le_max_right _ _)).trans h1),
      (hap β₀ hβ₀ (((le_max_left _ _).trans (le_max_left _ _)).trans h1)).trans
        (div_le_div_of_nonneg_right hNamp_le hP₀0.le),
      fun i _ => ⟨(hchi_sm β₀ hβ₀ (((le_max_left _ _).trans (le_max_left _ _)).trans h2) i).1.of_le (by simp),
        (hchi_sm β₀ hβ₀ (((le_max_left _ _).trans (le_max_left _ _)).trans h2) i).2.of_le (by simp)⟩,
      fun K₀ hK₀ h₀ hh₀ x hx => ?_⟩
    have hyh := (hann β₀ (((le_max_right _ _).trans (le_max_left _ _)).trans h2) K₀ hK₀ h₀ hh₀).2.2.2.1 x hx.1
    calc |(ChartState.mk β₀ K₀ h₀ 0 0).yh ν x| ≤ 66 * refP ν β₀ * (1 + x) := hyh
      _ ≤ 66 * refP ν β₀ * (C.Xc + 2) :=
          mul_le_mul_of_nonneg_left (by linarith only [hx.2]) (by positivity)
      _ = 66 * (C.Xc + 2) * refP ν β₀ := by ring
      _ ≤ Naux.eval (refA ν β₀) * refP ν β₀ := mul_le_mul_of_nonneg_right h66_le hP₀0.le
  · intro M₀ Pf Pamp hPf hPamp
    obtain ⟨β_b0, hβ_b0_min, hb0⟩ := familyB0_small_final Φ hρ M₀ Pf Pamp hPf hPamp
    refine ⟨max β_b0 β_open, hβ_b0_min.trans (le_max_left _ _), fun β₀ K₀ hβ₀ hβs hKm hKp => ?_⟩
    obtain ⟨hU_open, hF0_cd, hT0_cd⟩ := hopen β₀ K₀ hβ₀ ((le_max_right _ _).trans hβs)
    have hsub : {α : Fin 4 → ℝ | InAlphaRange ρ M₀ Pf Pamp (refA ν β₀) (refP ν β₀) β₀ α} ⊆
        {α | 0 < 1 + 2 * familyB0 Φ.PF β₀ hβ₀ α} := fun α hα => by
      have h12 := (hb0 β₀ hβ₀ ((le_max_left _ _).trans hβs) α hα).2.1
      show 0 < 1 + 2 * familyB0 Φ.PF β₀ hβ₀ α; linarith only [h12]
    refine ⟨fun α hα => ?_, fun k => ?_⟩
    · have hαU : α ∈ {α | 0 < 1 + 2 * familyB0 Φ.PF β₀ hβ₀ α} := hsub hα
      have hsec : ContDiff ℝ ∞ (fun X : ℝ => (α, X)) := contDiff_const.prodMk contDiff_id
      have hF0_α : ContDiffOn ℝ ∞ (familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ α) univ :=
        (hF0_cd.comp hsec.contDiffOn fun X _ => ⟨hαU, trivial⟩).congr fun _ _ => rfl
      have hT0_α : ContDiffOn ℝ ∞ (familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ α) univ :=
        (hT0_cd.comp hsec.contDiffOn fun X _ => ⟨hαU, trivial⟩).congr fun _ _ => rfl
      exact ⟨contDiffOn_univ.mp hF0_α, contDiffOn_univ.mp hT0_α⟩
    · have hsub_prod : ({α : Fin 4 → ℝ | InAlphaRange ρ M₀ Pf Pamp (refA ν β₀) (refP ν β₀) β₀ α} ×ˢ
          Icc (-(2 * C.R + 1)) (2 * C.R + 1)) ⊆
          ({α | 0 < 1 + 2 * familyB0 Φ.PF β₀ hβ₀ α} ×ˢ univ) :=
        Set.prod_mono hsub (subset_univ _)
      exact ⟨(contDiffOn_iteratedDeriv_snd hU_open hF0_cd k).continuousOn.mono hsub_prod,
        (contDiffOn_iteratedDeriv_snd hU_open hT0_cd k).continuousOn.mono hsub_prod⟩

end ThermoBlowup.Dyn.Final.F
