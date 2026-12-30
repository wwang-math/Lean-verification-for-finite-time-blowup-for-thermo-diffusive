/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track B (Part 5a): B3 Headline `ct17:causal` (`ct17_causal_final`)

Adapts `DynVIIB4a2.ct17_causal_of` to:
- SEAMS S6 `FinStmt1.fimiv7_identification_final_statement` (`FinK8a.fimiv7_identification_final`),
- SEAMS S8 `FinStmt2.fimiv7_interior_final_statement` (explicit Track A hypothesis, using `CutResSmallOn'`),
- Track S's literal `FinS2b.fasttransferv4_contour_part4_final` and `FinS1b.uc8_pairings_PF_final`,
producing `FinStmt2.ct17_causal_final_statement Φ.PF ρ C χ` (zero cut lower bounds).
-/
import ThermoBlowup.FinStmt2
import ThermoBlowup.FinK7
import ThermoBlowup.FinK8a
import ThermoBlowup.FinS1b
import ThermoBlowup.FinS2b
import ThermoBlowup.DynVIIB4a2

open Real Set Filter Topology MeasureTheory Complex Metric
open ThermoBlowup.Dyn ThermoBlowup.Dyn.VIIB ThermoBlowup.Dyn.Final
open ThermoBlowup.Sectorial ThermoBlowup.SemigroupReal

namespace ThermoBlowup.Dyn.Final.B

section CausalFinal

/-- Abstract-scalar core for `(ct17:A8)` avoiding kernel `whnf` unfolding of `refP`/`refMu`/`refColAt`. -/
private lemma ct17_causal_A8_core {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D)
    {P μ τ : ℝ} {Fa F0 : H2Space a} {jF : ℂ}
    (ha0 : 0 < a) (hP0 : 0 < P) (hμ0 : 0 < μ) (hτ : 0 < τ)
    (hpair_ev : ∀ t > 0, S.splitKernel t (-Fa, (1 : ℂ)) =
      (Real.exp (-(P * t)) : ℂ) • (-Fa, (1 : ℂ)))
    (hT_int : IntegrableOn
      (fun σ : ℝ => Real.exp (-(2 * a * σ)) • S.augSemigroup (τ + σ)
        (S.projStable (jF • (-Fa, (1 : ℂ)) - ((2 * μ : ℝ) : ℂ) • (S.projComp F0, (0 : ℂ)))))
      (Ioi (0 : ℝ)))
    (hT_eq : S.augSemigroup τ (S.projStable (S.projComp Fa, (0 : ℂ))) =
      ∫ σ in Ioi (0 : ℝ), Real.exp (-(2 * a * σ)) • S.augSemigroup (τ + σ)
        (S.projStable (jF • (-Fa, (1 : ℂ)) - ((2 * μ : ℝ) : ℂ) • (S.projComp F0, (0 : ℂ))))) :
    IntegrableOn
      (fun σ : ℝ => Real.exp (-(2 * a * σ)) •
        S.augSemigroup (τ + σ) (S.projStable (S.projComp F0, (0 : ℂ)))) (Ioi (0 : ℝ)) ∧
    S.augSemigroup τ (S.projStable (S.projComp Fa, (0 : ℂ))) =
      (jF / ((2 * a + P : ℝ) : ℂ) * (Real.exp (-(P * τ)) : ℂ)) • (-Fa, (1 : ℂ)) -
      ((2 * μ : ℝ) : ℂ) •
        ∫ σ in Ioi (0 : ℝ),
          Real.exp (-(2 * a * σ)) • S.augSemigroup (τ + σ) (S.projStable (S.projComp F0, (0 : ℂ))) := by
  have h2aP0 : 0 < 2 * a + P := by positivity
  let fPair : ℝ → AugSpace a := fun σ =>
    (jF * (Real.exp (-(P * τ)) : ℂ)) • (Real.exp (-((2 * a + P) * σ)) • (-Fa, (1 : ℂ)))
  let fF0 : ℝ → AugSpace a := fun σ =>
    Real.exp (-(2 * a * σ)) • S.augSemigroup (τ + σ) (S.projStable (S.projComp F0, (0 : ℂ)))
  have hpair_int : IntegrableOn fPair (Ioi 0) := by
    have h1 : IntegrableOn (fun σ => Real.exp (-((2 * a + P) * σ))) (Ioi 0) := by
      have h0 := integrableOn_exp_mul_Ioi (a := -(2 * a + P)) (neg_lt_zero.mpr h2aP0) 0
      have hfun : (fun σ : ℝ => Real.exp (-((2 * a + P) * σ))) = fun σ => Real.exp (-(2 * a + P) * σ) := by
        funext σ; congr 1; ring
      rw [hfun]; exact h0
    exact (h1.smul_const ((-Fa, (1 : ℂ)) : AugSpace a)).smul (jF * (Real.exp (-(P * τ)) : ℂ))
  have hpair_val : (∫ σ in Ioi 0, fPair σ) =
      (jF / ((2 * a + P : ℝ) : ℂ) * (Real.exp (-(P * τ)) : ℂ)) • (-Fa, (1 : ℂ)) := by
    have h1 : (∫ σ in Ioi 0, Real.exp (-((2 * a + P) * σ))) = (2 * a + P)⁻¹ := by
      have h0 := integral_exp_mul_Ioi (a := -(2 * a + P)) (neg_lt_zero.mpr h2aP0) 0
      have hfun : (fun σ : ℝ => Real.exp (-((2 * a + P) * σ))) = fun σ => Real.exp (-(2 * a + P) * σ) := by
        funext σ; congr 1; ring
      rw [hfun, h0]; simp only [mul_zero, Real.exp_zero]; rw [neg_div_neg_eq, one_div]
    change ∫ σ in Ioi 0, (jF * (Real.exp (-(P * τ)) : ℂ)) • (Real.exp (-((2 * a + P) * σ)) • (-Fa, (1 : ℂ))) = _
    rw [integral_smul, integral_smul_const, h1, real_smul_aug, smul_smul]
    congr 1; rw [div_eq_mul_inv, Complex.ofReal_inv]; ring
  have hsplit : ∀ σ ∈ Ioi (0 : ℝ),
      Real.exp (-(2 * a * σ)) • S.augSemigroup (τ + σ)
        (S.projStable (jF • (-Fa, (1 : ℂ)) - ((2 * μ : ℝ) : ℂ) • (S.projComp F0, (0 : ℂ)))) =
      fPair σ - ((2 * μ : ℝ) : ℂ) • fF0 σ := fun σ hσ => by
    have hτσ : 0 < τ + σ := add_pos hτ hσ.out
    have hsk : S.augSemigroup (τ + σ) (S.projStable (-Fa, (1 : ℂ))) =
        (Real.exp (-(P * (τ + σ))) : ℂ) • (-Fa, (1 : ℂ)) := by
      have h := hpair_ev (τ + σ) hτσ
      unfold FiveModeData.splitKernel at h
      simpa only [hτσ, ↓reduceIte] using h
    rw [map_sub, map_sub, map_smul, map_smul, map_smul, map_smul, hsk, smul_sub]
    refine congrArg₂ (· - ·) ?_ (by dsimp only [fF0]; rw [smul_comm])
    dsimp only [fPair]
    rw [real_smul_aug, real_smul_aug, smul_smul, smul_smul, smul_smul]
    refine congrArg (· • ((-Fa, (1 : ℂ)) : AugSpace a)) ?_
    have hre : Real.exp (-(2 * a * σ)) * Real.exp (-(P * (τ + σ))) =
        Real.exp (-(P * τ)) * Real.exp (-((2 * a + P) * σ)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hce : ((Real.exp (-(2 * a * σ)) : ℝ) : ℂ) * ((Real.exp (-(P * (τ + σ))) : ℝ) : ℂ) =
        ((Real.exp (-(P * τ)) : ℝ) : ℂ) * ((Real.exp (-((2 * a + P) * σ)) : ℝ) : ℂ) := by
      exact_mod_cast hre
    linear_combination jF * hce
  have hF0_int : IntegrableOn fF0 (Ioi 0) := by
    have hsub := hpair_int.sub hT_int
    have h2μ_ne : (((2 * μ : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast (show 2 * μ ≠ 0 by positivity)
    have hmul : IntegrableOn (fun σ => ((2 * μ : ℝ) : ℂ) • fF0 σ) (Ioi 0) := by
      refine hsub.congr_fun (fun σ hσ => ?_) measurableSet_Ioi
      simp only [Pi.sub_apply, hsplit σ hσ, sub_sub_cancel]
    have hinv := hmul.smul (((2 * μ : ℝ) : ℂ)⁻¹)
    refine hinv.congr (Eventually.of_forall fun σ => ?_)
    change (((2 * μ : ℝ) : ℂ)⁻¹) • (((2 * μ : ℝ) : ℂ) • fF0 σ) = fF0 σ
    rw [smul_smul, inv_mul_cancel₀ h2μ_ne, one_smul]
  have hF0_sm : IntegrableOn (fun σ => ((2 * μ : ℝ) : ℂ) • fF0 σ) (Ioi 0) :=
    hF0_int.smul (((2 * μ : ℝ) : ℂ))
  refine ⟨hF0_int, ?_⟩
  rw [hT_eq, setIntegral_congr_fun measurableSet_Ioi hsplit,
    integral_sub hpair_int hF0_sm, hpair_val, integral_smul]

/-- Abstract wrapper avoiding kernel `whnf` when applying `htrick1` to `(S.projComp Fa, 0)`. -/
private lemma ct17_causal_A8_step {ν β a P μ τ : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D)
    {Fa F0 : H2Space a} {r : SemigroupReal.augDom D.ha}
    (hFa : Fa ∈ (ouDomain D.ha).prod (ouDomain D.ha))
    (hQFa : S.projComp Fa ∈ (ouDomain D.ha).prod (ouDomain D.ha))
    (hr : (r : AugSpace a) = (S.projComp Fa, (0 : ℂ)))
    (ha0 : 0 < a) (hP0 : 0 < P) (hμ0 : 0 < μ) (hτ : 0 < τ)
    (hpair_ev : ∀ t > 0, S.splitKernel t (-Fa, (1 : ℂ)) = (Real.exp (-(P * t)) : ℂ) • (-Fa, (1 : ℂ)))
    (hart : S.artOp ⟨S.projComp Fa, hQFa⟩ =
      ((2 * a : ℝ) : ℂ) • S.projComp Fa + ((2 * μ : ℝ) : ℂ) • S.projComp F0)
    (hTi : IntegrableOn (fun σ : ℝ => Real.exp (-(2 * a * σ)) • S.augSemigroup (τ + σ)
      (S.projStable (((2 * a : ℝ) : ℂ) • ((r : AugSpace a).1 + (r : AugSpace a).2 • Fa) -
        S.artOp ⟨(r : AugSpace a).1 + (r : AugSpace a).2 • Fa,
          Submodule.add_mem _ (Submodule.mem_prod.mp r.2).1 (Submodule.smul_mem _ _ hFa)⟩ -
        (((2 * a : ℝ) : ℂ) * (r : AugSpace a).2 - (P : ℂ) * S.ellCLM (r : AugSpace a).1) • Fa,
        ((2 * a : ℝ) : ℂ) * (r : AugSpace a).2 - (P : ℂ) * S.ellCLM (r : AugSpace a).1))) (Ioi 0))
    (hTe : S.augSemigroup τ (S.projStable (r : AugSpace a)) =
      ∫ σ in Ioi (0 : ℝ), Real.exp (-(2 * a * σ)) • S.augSemigroup (τ + σ)
        (S.projStable (((2 * a : ℝ) : ℂ) • ((r : AugSpace a).1 + (r : AugSpace a).2 • Fa) -
          S.artOp ⟨(r : AugSpace a).1 + (r : AugSpace a).2 • Fa,
            Submodule.add_mem _ (Submodule.mem_prod.mp r.2).1 (Submodule.smul_mem _ _ hFa)⟩ -
          (((2 * a : ℝ) : ℂ) * (r : AugSpace a).2 - (P : ℂ) * S.ellCLM (r : AugSpace a).1) • Fa,
          ((2 * a : ℝ) : ℂ) * (r : AugSpace a).2 - (P : ℂ) * S.ellCLM (r : AugSpace a).1))) :
    IntegrableOn (fun σ : ℝ => Real.exp (-(2 * a * σ)) •
        S.augSemigroup (τ + σ) (S.projStable (S.projComp F0, (0 : ℂ)))) (Ioi 0) ∧
    S.augSemigroup τ (S.projStable (S.projComp Fa, (0 : ℂ))) =
      (-((P : ℂ) * S.ellCLM (S.projComp Fa)) / ((2 * a + P : ℝ) : ℂ) *
        (Real.exp (-(P * τ)) : ℂ)) • (-Fa, (1 : ℂ)) -
      ((2 * μ : ℝ) : ℂ) • ∫ σ in Ioi (0 : ℝ), Real.exp (-(2 * a * σ)) •
        S.augSemigroup (τ + σ) (S.projStable (S.projComp F0, (0 : ℂ))) := by
  have hr1 : (r : AugSpace a).1 = S.projComp Fa := congrArg Prod.fst hr
  have hr2 : (r : AugSpace a).2 = 0 := congrArg Prod.snd hr
  have hsrc : ((((2 * a : ℝ) : ℂ) • ((r : AugSpace a).1 + (r : AugSpace a).2 • Fa) -
      S.artOp ⟨(r : AugSpace a).1 + (r : AugSpace a).2 • Fa,
        Submodule.add_mem _ (Submodule.mem_prod.mp r.2).1 (Submodule.smul_mem _ _ hFa)⟩ -
      (((2 * a : ℝ) : ℂ) * (r : AugSpace a).2 - (P : ℂ) * S.ellCLM (r : AugSpace a).1) • Fa,
      ((2 * a : ℝ) : ℂ) * (r : AugSpace a).2 - (P : ℂ) * S.ellCLM (r : AugSpace a).1) : AugSpace a) =
      (-((P : ℂ) * S.ellCLM (S.projComp Fa))) • (-Fa, (1 : ℂ)) -
        ((2 * μ : ℝ) : ℂ) • (S.projComp F0, (0 : ℂ)) := by
    have hρ0 : (⟨(r : AugSpace a).1 + (r : AugSpace a).2 • Fa,
        Submodule.add_mem _ (Submodule.mem_prod.mp r.2).1 (Submodule.smul_mem _ _ hFa)⟩ :
        (ouDomain D.ha).prod (ouDomain D.ha)) = ⟨S.projComp Fa, hQFa⟩ := by
      ext1; simp [hr1, hr2]
    rw [hρ0, hr1, hr2, zero_smul, add_zero, hart]
    ext1
    · simp only [mul_zero, zero_sub, Prod.fst_sub, Prod.smul_fst, Prod.fst_neg, neg_smul, smul_neg, neg_neg]
      abel
    · simp
  rw [hsrc] at hTi hTe
  rw [hr] at hTe
  exact ct17_causal_A8_core S ha0 hP0 hμ0 hτ hpair_ev hTi hTe

/-- **Part 1 of `#57 ct17:causal`**: `|c_i d_i| ≤ N0(a) μ` and exact identity `(ct17:A8)` with
`IntegrableOn` for `τ > 0`, proved directly from `#54 uc8_trick_of`, `fimiv7_spectral_statement'`,
`fimiv7_identification_statement'`, `Need.fasttransferv4_contour`, and `Need.uc8_pairings_PF`. -/
lemma ct17_causal_part1_final {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData)
    (hspec : fimiv7_spectral_statement' PF)
    (hident : fimiv7_identification_final_statement PF C)
    (hfast4 : S.fasttransferv4_contour_part4 PF)
    (hpair : Need.uc8_pairings_PF PF C)
    (hν23 : 2 / 3 < ν) (hν1 : ν < 1) :
    ∃ (N0 : PosPoly) (β0 : ℝ), βmin ≤ β0 ∧
      ∀ β (hβ : βmin ≤ β), β0 ≤ β →
        let a := refA ν β
        let P := refP ν β
        let μ := refMu ν β
        let S := PF.five β hβ
        let Fa := refColAt ν β a
        let F0 : H2Space a := (R10.toLpOU a (fun x => (refF0U ν β x : ℂ)), 0)
        let jF : ℂ := -((P : ℂ) * S.ellCLM (S.projComp Fa))
        (∀ i ∈ centralModes,
          |S.pinCoeff i * S.psiFn i (refFaU ν β) (refFaV ν β)| ≤ N0.eval a * μ) ∧
        ∀ τ > 0,
          IntegrableOn
            (fun σ : ℝ => Real.exp (-(2 * a * σ)) •
              S.augSemigroup (τ + σ) (S.projStable (S.projComp F0, 0))) (Ioi (0 : ℝ)) ∧
          S.augSemigroup τ (S.projStable (S.projComp Fa, 0)) =
            (jF / ((2 * a + P : ℝ) : ℂ) * (Real.exp (-(P * τ)) : ℂ)) • (-Fa, 1) -
            ((2 * μ : ℝ) : ℂ) •
              ∫ σ in Ioi (0 : ℝ),
                Real.exp (-(2 * a * σ)) • S.augSemigroup (τ + σ) (S.projStable (S.projComp F0, 0)) := by
  have hν12 : 1 / 2 ≤ ν := by linarith only [hν23]
  obtain ⟨βtrick, _, htrick1, _⟩ := uc8_trick_of PF hspec
  obtain ⟨_, βid, _, _, hid_all⟩ := hident
  obtain ⟨Nfast, βfast, _, hfast_all⟩ := hfast4 hν23.le hν1
  obtain ⟨Npair, βpair, _, hpair_all⟩ := hpair hν23 hν1
  obtain ⟨βreg, _, hreg_all⟩ := profile_baseline_large hν12 hν1
  let N0 : PosPoly := PosPoly.mul Nfast Npair
  obtain ⟨β0, hβ0_min, hβ0_pack⟩ : ∃ β0 : ℝ, βmin ≤ β0 ∧
      ∀ β, β0 ≤ β → βtrick ≤ β ∧ βid ≤ β ∧ βfast ≤ β ∧ βpair ≤ β ∧ βreg ≤ β := by
    refine ⟨max (max βmin (max βtrick βid)) (max (max βfast βpair) βreg),
      le_trans (le_max_left _ _) (le_max_left _ _), fun β hβ => ?_⟩
    exact ⟨(le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans hβ,
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans hβ,
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hβ,
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hβ,
      (le_trans (le_max_right _ _) (le_max_right _ _)).trans hβ⟩
  refine ⟨N0, β0, hβ0_min, fun β hβ hβ0 => ?_⟩
  obtain ⟨hβ_trick, hβ_id, hβ_fast, hβ_pair, hβ_reg⟩ := hβ0_pack β hβ0
  have hreg_s := hreg_all β hβ_reg
  have ha0 : 0 < refA ν β := by linarith only [hreg_s.1]
  have hP0 : 0 < refP ν β := by linarith only [hreg_s.2.1]
  have hμ0 : 0 < refMu ν β := hreg_s.2.2.2.2.2.2.1
  have hfast_s := hfast_all β hβ hβ_fast
  have hpair_s := hpair_all β hβ hβ_pair
  have hid_s := hid_all β hβ hβ_id
  refine ⟨fun i hi => ?_, fun τ hτ => ?_⟩
  · have hc := (hfast_s.1 i hi).2.1
    have hd := hpair_s.2.2.2.1 i hi
    rw [abs_mul]
    calc |(PF.five β hβ).pinCoeff i| * |(PF.five β hβ).psiFn i (refFaU ν β) (refFaV ν β)|
        ≤ (Nfast.eval (refA ν β) / refP ν β) * (Npair.eval (refA ν β) * refMu ν β * refP ν β) :=
          mul_le_mul hc hd (abs_nonneg _) (div_nonneg (Nfast.eval_nonneg ha0.le) hP0.le)
      _ = N0.eval (refA ν β) * refMu ν β := by
          dsimp only [N0]; rw [PosPoly.eval_mul]; field_simp [hP0.ne']
  · let S := PF.five β hβ
    let D := PF.coupled β hβ
    let Fa := refColAt ν β (refA ν β)
    let F0 : H2Space (refA ν β) := (R10.toLpOU (refA ν β) (fun x => (refF0U ν β x : ℂ)), 0)
    let jF : ℂ := -((refP ν β : ℂ) * S.ellCLM (S.projComp Fa))
    obtain ⟨hQFa_dom, hart_QFa⟩ := artOp_projComp_refFa S hfast_s.2.2.2
    let r : SemigroupReal.augDom D.ha := ⟨(S.projComp Fa, 0), Submodule.mem_prod.mpr ⟨hQFa_dom, trivial⟩⟩
    obtain ⟨hT_int, hT_eq⟩ := htrick1 β hβ hβ_trick r (2 * refA ν β) τ (by positivity) hτ.le
    exact ct17_causal_A8_step S S.hFa_dom hQFa_dom rfl ha0 hP0 hμ0 hτ
      (fun t ht => by simpa only [ht, ↓reduceIte] using hid_s.2.2 t) hart_QFa hT_int hT_eq

/-- **#57 Proposition `ct17:causal` (`DynStmtR5.ct17_causal_statement'`, paper line 28687)**
combining `ct17_causal_part1` (`|c_i d_i| ≤ N(a) μ` and exact `(ct17:A8)` with `IntegrableOn`)
with Part 2 (causal interior bound with named `frozenForcingF'`) derived directly from
`fimiv7_interior_statement'` by restricting `[s₀, S]` to `[s₀, s]` (zero additional `Need.*`!). -/
theorem ct17_causal_final_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hspec : fimiv7_spectral_statement' PF)
    (hident : fimiv7_identification_final_statement PF C)
    (hInt : fimiv7_interior_final_statement PF ρ C χ)
    (hfast4 : S.fasttransferv4_contour_part4 PF)
    (hpair : Need.uc8_pairings_PF PF C) :
    ct17_causal_final_statement PF ρ C χ := by
  intro hν23 hν1 hρ hpν hχ
  have hν12 : 1 / 2 ≤ ν := by linarith only [hν23]
  have hp1 : 1 < pExp ρ := pExp_gt_one hρ
  refine ⟨ct17_causal_part1_final PF C hspec hident hfast4 hpair hν23 hν1, ?_⟩
  intro M₀ Ng Nδ Nn Ncut Cstar S0 Ccap H' tp hCs hS0 hCc hH'
  obtain ⟨Nθ_int, βint, hβint_min, _, hInt_all⟩ :=
    hInt hρ hpν hχ M₀ Ng Nδ Nn Ncut 4 Cstar S0 Ccap H' tp hCs hS0 hCc hH'
  obtain ⟨βsc, _, hsc_all⟩ := ref_profile_scales hν12 hν1
  obtain ⟨_, _, _, βsp, _, hsp_all⟩ :=
    chart_speed_bounds_explicit hν12 hν1 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨βΔ1, hβΔ1⟩ := eventually_poly_rpow_neg_le hν12 hν1 (sub_pos.mpr hp1) one_pos M₀
  let Nθ : PosPoly := PosPoly.add Nθ_int (PosPoly.const 2 (by norm_num))
  obtain ⟨βstar, hβstar_min, hβ_pack⟩ : ∃ βstar : ℝ, βmin ≤ βstar ∧
      ∀ β, βstar ≤ β → βint ≤ β ∧ βsc ≤ β ∧ βsp ≤ β ∧ βΔ1 ≤ β := by
    refine ⟨max (max βint βsc) (max βsp βΔ1),
      le_trans hβint_min (le_trans (le_max_left _ _) (le_max_left _ _)), fun β hβ =>
      ⟨(le_trans (le_max_left _ _) (le_max_left _ _)).trans hβ,
       (le_trans (le_max_right _ _) (le_max_left _ _)).trans hβ,
       (le_trans (le_max_left _ _) (le_max_right _ _)).trans hβ,
       (le_trans (le_max_right _ _) (le_max_right _ _)).trans hβ⟩⟩
  refine ⟨Nθ, βstar, hβstar_min,
    fun F₀ T₀ F T τmax y s₀ S hCtx hF₀ hT₀ hβ₀ hH1 hH2 hCut hH3 hTube s hs hβs => ?_⟩
  obtain ⟨hβ₀_int, hβ₀_sc, hβ₀_sp, hβ₀_Δ1⟩ := hβ_pack (y.β s₀) hβ₀
  have hβ_mono : MonotoneOn y.β (Icc s₀ S) := beta_monoOn_of_pathCtx hCtx.toChartPathCtx hH1
  have hβ₀_le_s : y.β s₀ ≤ y.β s := hβ_mono ⟨le_rfl, hCtx.s₀_lt_s₁.le⟩ hs hs.1
  have hscs := hsc_all (y.β s) (hβ₀_sc.trans hβ₀_le_s)
  have has0 : 0 < refA ν (y.β s) := by linarith only [hscs.1]
  have hPs8 : 10 ^ 8 ≤ refP ν (y.β s) := hscs.2.2.2.2.1
  have hPs1 : 1 ≤ refP ν (y.β s) := by linarith only [hPs8]
  have hPs0 : 0 < refP ν (y.β s) := by linarith only [hPs8]
  have hsqPs1 : 1 ≤ √(refP ν (y.β s)) := by have := Real.sqrt_le_sqrt hPs1; rwa [Real.sqrt_one] at this
  have hβs0 : 0 < y.β s := lt_trans zero_lt_one (hCtx.β_gt_one s hs)
  have hΔs_pos : 0 < deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) :=
    mul_pos (M₀.eval_pos has0.le) (Real.rpow_pos_of_pos hβs0 _)
  have hB_pos : 0 < (y.state s).B ρ := by
    have h1 := (hsp_all y (Icc s₀ S) s₀ S hH1 s hs (hβ₀_sp.trans hβ₀_le_s)).2.2.2.1
    have hρ0 : (0 : ℝ) < (ρ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hKp0 : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos (div_pos hβs0 (mul_pos hρ0 hKp0)) _) h1
  have hμ_nn : 0 ≤ (y.state s).mu ν := hscs.2.2.2.2.2.2.2.2.2.2.1.le
  have he_nn : 0 ≤ (y.state s).speedE ν ρ := (hH1 s hs).2.2.1
  have hfrakC_ge : 1 ≤ tp.frakC (refA ν (y.β s)) ∧ tp.K.eval (refA ν (y.β s)) ≤ tp.frakC (refA ν (y.β s)) := by
    unfold CoarseTubeParams.frakC
    have h1 := tp.CP.eval_nonneg has0.le
    have h2 := tp.K1.eval_nonneg has0.le
    have h3 := tp.Xstar.eval_nonneg has0.le
    have h4 := tp.CD.eval_nonneg has0.le
    have h5 := tp.CZ.eval_nonneg has0.le
    have h6 := tp.K.eval_nonneg has0.le
    have h7 := tp.Qstar.eval_nonneg has0.le
    have hsq : 1 + tp.K.eval (refA ν (y.β s)) ≤
        (1 + tp.CD.eval (refA ν (y.β s)) + tp.CZ.eval (refA ν (y.β s)) +
          tp.K.eval (refA ν (y.β s)) + tp.Qstar.eval (refA ν (y.β s))) ^ 2 := by
      nlinarith only [h4, h5, h6, h7]
    exact ⟨by nlinarith only [h1, h2, h3, hsq], by nlinarith only [h1, h2, h3, hsq]⟩
  have hNθ_mono : interiorTheta ν ρ M₀ Nθ_int H' (y.state s) ≤ interiorTheta ν ρ M₀ Nθ H' (y.state s) := by
    unfold interiorTheta
    have hP_st : (y.state s).P ν = refP ν (y.β s) := rfl
    have ha_st : (y.state s).a ν = refA ν (y.β s) := rfl
    rw [hP_st, ha_st]
    have hbr_nn : 0 ≤ deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) +
        ((y.state s).speedE ν ρ + (y.state s).mu ν) * √(refP ν (y.β s)) / deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) +
        (y.state s).mu ν * √(refP ν (y.β s)) + (y.state s).speedE ν ρ * refP ν (y.β s) +
        (refP ν (y.β s)) ^ (-pExp ρ) + (y.state s).mu ν * (refP ν (y.β s)) ^ (2 - pExp ρ) +
        ((y.state s).B ρ * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s))⁻¹ + (refP ν (y.β s)) ^ (-H') := by positivity
    have hle : Nθ_int.eval (refA ν (y.β s)) ≤ Nθ.eval (refA ν (y.β s)) := by
      dsimp only [Nθ]; simp only [PosPoly.eval_add, PosPoly.eval_const]
      linarith only []
    exact mul_le_mul_of_nonneg_right hle hbr_nn
  rcases eq_or_lt_of_le hs.1 with rfl | hlt
  · -- Case 1: `s = s₀`, so `Icc s₀ s₀ = {s₀}` has measure 0 and the integral is 0
    dsimp only
    have hvol : volume (Icc s₀ s₀) = 0 := by rw [Icc_self]; exact Real.volume_singleton
    have hres0 : volume.restrict (Icc s₀ s₀) = 0 := Measure.restrict_eq_zero.mpr hvol
    have hJs1 : y.factorJ ν ρ s₀ s₀ = 1 := by unfold ChartTraj.factorJ; simp
    have hθ_nn : 0 ≤ interiorTheta ν ρ M₀ Nθ H' (y.state s₀) := by
      unfold interiorTheta
      have hP_st : (y.state s₀).P ν = refP ν (y.β s₀) := rfl
      have ha_st : (y.state s₀).a ν = refA ν (y.β s₀) := rfl
      rw [hP_st, ha_st]
      have h1 := Nθ.eval_nonneg has0.le
      have h2 : 0 ≤ deltaScale M₀ ρ (refA ν (y.β s₀)) (y.β s₀) +
          ((y.state s₀).speedE ν ρ + (y.state s₀).mu ν) * √(refP ν (y.β s₀)) / deltaScale M₀ ρ (refA ν (y.β s₀)) (y.β s₀) +
          (y.state s₀).mu ν * √(refP ν (y.β s₀)) + (y.state s₀).speedE ν ρ * refP ν (y.β s₀) +
          (refP ν (y.β s₀)) ^ (-pExp ρ) + (y.state s₀).mu ν * (refP ν (y.β s₀)) ^ (2 - pExp ρ) +
          ((y.state s₀).B ρ * deltaScale M₀ ρ (refA ν (y.β s₀)) (y.β s₀))⁻¹ + (refP ν (y.β s₀)) ^ (-H') := by positivity
      exact mul_nonneg h1 h2
    refine ⟨by unfold IntegrableOn; rw [hres0]; exact integrable_zero_measure, ?_, ?_⟩
    · rw [setIntegral_measure_zero _ hvol, hJs1, one_mul]
      have hy0_zero : R10.y0Norm (PF.coupled (y.β s₀) hβs).ha (PF.coupled (y.β s₀) hβs).prof (refP ν (y.β s₀)) C.M
          (0 : H2Space (refA ν (y.β s₀))) = 0 := by
        have hdom0 : R10.pairFormDomain (PF.coupled (y.β s₀) hβs).ha (0 : H2Space (refA ν (y.β s₀))) :=
          pairFormDomain_of_ouDomain (Submodule.zero_mem _)
        have h1 := R10.y0Norm_smul_le (Pr := (PF.coupled (y.β s₀) hβs).prof) (P := refP ν (y.β s₀)) (M := C.M) hPs0 (0 : ℂ) hdom0
        rw [zero_smul, norm_zero, zero_mul] at h1
        exact le_antisymm h1 (R10.y0Norm_nonneg _ _ _ _ _)
      have haug_eq : (PF.five (y.β s₀) hβs).augYNormWithDeriv C.M 0
          ((refP ν (y.β s₀) : ℂ) * (PF.five (y.β s₀) hβs).ellCLM (0 : AugSpace (refA ν (y.β s₀))).1 +
            ((pairDefectE PF ρ χ F T y s₀ s₀ s₀ hβs : ℝ) : ℂ)) =
          |(y.state s₀).eps ν ρ * y.k s₀| := by
        unfold FiveModeData.augYNormWithDeriv R10.y0C2Norm
        rw [show ((0 : AugSpace (refA ν (y.β s₀))).1) = 0 from rfl,
          show ((0 : AugSpace (refA ν (y.β s₀))).2) = 0 from rfl,
          map_zero, mul_zero, zero_add, hy0_zero, norm_zero, zero_add, zero_add]
        unfold pairDefectE; dsimp only
        rw [hJs1, div_one, sub_self, zero_sub, Complex.norm_real, Real.norm_eq_abs, abs_neg]
      rw [haug_eq, abs_mul]
      have hA_le2 : (y.state s₀).A ≤ 2 :=
        (hsp_all y (Icc s₀ S) s₀ S hH1 s₀ hs (hβ₀_sp.trans hβ₀_le_s)).2.2.1
      have hA_nn : 0 ≤ (y.state s₀).A := (Real.exp_pos _).le
      have hε_le : |(y.state s₀).eps ν ρ| ≤
          2 * ((y.state s₀).speedE ν ρ * refP ν (y.β s₀) + (y.state s₀).mu ν * √(refP ν (y.β s₀))) := by
        have hε_nn : 0 ≤ (y.state s₀).eps ν ρ := add_nonneg he_nn (mul_nonneg hA_nn hμ_nn)
        rw [abs_of_nonneg hε_nn]
        have h1 : (y.state s₀).speedE ν ρ ≤ (y.state s₀).speedE ν ρ * refP ν (y.β s₀) :=
          le_mul_of_one_le_right he_nn hPs1
        have h2 : (y.state s₀).A * (y.state s₀).mu ν ≤ 2 * ((y.state s₀).mu ν * √(refP ν (y.β s₀))) := by
          have h2a := mul_le_mul_of_nonneg_right hA_le2 hμ_nn
          have h2b := le_mul_of_one_le_right hμ_nn hsqPs1
          linarith only [h2a, h2b]
        change (y.state s₀).speedE ν ρ + (y.state s₀).A * (y.state s₀).mu ν ≤ _
        nlinarith only [h1, h2, he_nn, hPs0]
      have hk_le : |y.k s₀| ≤ tp.frakC (refA ν (y.β s₀)) * deltaScale M₀ ρ (refA ν (y.β s₀)) (y.β s₀) :=
        (hTube s₀ hs hβs).2.2.2.2.1.trans (mul_le_mul_of_nonneg_right hfrakC_ge.2 hΔs_pos.le)
      have hθ_ge : 2 * ((y.state s₀).speedE ν ρ * refP ν (y.β s₀) + (y.state s₀).mu ν * √(refP ν (y.β s₀))) ≤
          interiorTheta ν ρ M₀ Nθ H' (y.state s₀) := by
        unfold interiorTheta
        have hP_st : (y.state s₀).P ν = refP ν (y.β s₀) := rfl
        have ha_st : (y.state s₀).a ν = refA ν (y.β s₀) := rfl
        rw [hP_st, ha_st]
        have hN_ge : 2 ≤ Nθ.eval (refA ν (y.β s₀)) := by
          dsimp only [Nθ]; simp only [PosPoly.eval_add, PosPoly.eval_const]
          have h1 := Nθ_int.eval_nonneg has0.le
          linarith only [h1]
        have hbr_ge : (y.state s₀).speedE ν ρ * refP ν (y.β s₀) + (y.state s₀).mu ν * √(refP ν (y.β s₀)) ≤
            deltaScale M₀ ρ (refA ν (y.β s₀)) (y.β s₀) +
            ((y.state s₀).speedE ν ρ + (y.state s₀).mu ν) * √(refP ν (y.β s₀)) / deltaScale M₀ ρ (refA ν (y.β s₀)) (y.β s₀) +
            (y.state s₀).mu ν * √(refP ν (y.β s₀)) + (y.state s₀).speedE ν ρ * refP ν (y.β s₀) +
            (refP ν (y.β s₀)) ^ (-pExp ρ) + (y.state s₀).mu ν * (refP ν (y.β s₀)) ^ (2 - pExp ρ) +
            ((y.state s₀).B ρ * deltaScale M₀ ρ (refA ν (y.β s₀)) (y.β s₀))⁻¹ + (refP ν (y.β s₀)) ^ (-H') := by
          have : 0 ≤ deltaScale M₀ ρ (refA ν (y.β s₀)) (y.β s₀) +
              ((y.state s₀).speedE ν ρ + (y.state s₀).mu ν) * √(refP ν (y.β s₀)) / deltaScale M₀ ρ (refA ν (y.β s₀)) (y.β s₀) +
              (refP ν (y.β s₀)) ^ (-pExp ρ) + (y.state s₀).mu ν * (refP ν (y.β s₀)) ^ (2 - pExp ρ) +
              ((y.state s₀).B ρ * deltaScale M₀ ρ (refA ν (y.β s₀)) (y.β s₀))⁻¹ + (refP ν (y.β s₀)) ^ (-H') := by positivity
          linarith only [this]
        exact mul_le_mul hN_ge hbr_ge (by positivity) (Nθ.eval_nonneg has0.le)
      exact (mul_le_mul (hε_le.trans hθ_ge) hk_le (abs_nonneg _) hθ_nn).trans_eq (by ring)
    · rw [setIntegral_measure_zero _ hvol, hJs1, one_mul, show ((0 : AugSpace (refA ν (y.β s₀))).1) = 0 from rfl, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg hθ_nn (by linarith only [hfrakC_ge.1])) hPs0.le) hΔs_pos.le
  · -- Case 2: `s₀ < s ≤ S`; restrict `[s₀, S]` to `[s₀, s]` and apply `fimiv7_interior_statement'`
    dsimp only
    have hsub : Icc s₀ s ⊆ Icc s₀ S := Icc_subset_Icc_right hs.2
    have hud' : UniqueDiffOn ℝ (Icc s₀ s) := uniqueDiffOn_Icc hlt
    have hud : UniqueDiffOn ℝ (Icc s₀ S) := hCtx.uniqueDiffOn
    have hCtx' : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s :=
      ⟨hlt, hCtx.sol, hCtx.even_F, hCtx.even_T, hCtx.nonneg_F, hCtx.nonneg_T,
       fun t ht => hCtx.τ_mem t (hsub ht),
       fun t ht => hCtx.β_gt_one t (hsub ht),
       fun t ht => hCtx.K_pos t (hsub ht),
       fun t ht => hCtx.denom_pos t (hsub ht),
       fun t ht => (hCtx.deriv_β t (hsub ht)).mono hsub,
       fun t ht => (hCtx.deriv_K t (hsub ht)).mono hsub,
       fun t ht => (hCtx.deriv_τ t (hsub ht)).mono hsub,
       hCtx.contDiff_h.mono hsub⟩
    have hdh_eq : ∀ t ∈ Icc s₀ s, derivWithin y.h (Icc s₀ s) t = derivWithin y.h (Icc s₀ S) t := by
      intro t ht
      have hdiff : DifferentiableWithinAt ℝ y.h (Icc s₀ S) t :=
        (hCtx.contDiff_h.differentiableOn (by norm_num)) t (hsub ht)
      exact (hdiff.hasDerivWithinAt.mono hsub).derivWithin (hud' t ht)
    have hcVel_eq : ∀ t ∈ Icc s₀ s, y.cVelOn ν (Icc s₀ s) t = y.cVelOn ν (Icc s₀ S) t := fun t ht => by
      unfold ChartTraj.cVelOn; rw [hdh_eq t ht]
    have hdk_eq : ∀ t ∈ Icc s₀ s, derivWithin y.k (Icc s₀ s) t = derivWithin y.k (Icc s₀ S) t := by
      intro t ht
      have hβt : βmin ≤ y.β t := hH3.1 t (hsub ht)
      have hd := hH3.2.2.1 t (hsub ht) hβt
      rw [(hd.mono hsub).derivWithin (hud' t ht), hd.derivWithin (hud t (hsub ht))]
    have hcut_eq : ∀ t ∈ Icc s₀ s,
        y.cutResU' ν ρ χ F T (Icc s₀ s) t = y.cutResU' ν ρ χ F T (Icc s₀ S) t ∧
        y.cutResV' ν ρ χ F T (Icc s₀ s) t = y.cutResV' ν ρ χ F T (Icc s₀ S) t := fun t ht => by
      constructor
      · funext x; unfold ChartTraj.cutResU'; simp only [hcVel_eq t ht]
      · funext x; unfold ChartTraj.cutResV'; simp only [hcVel_eq t ht]
    have hGU_eq : ∀ t ∈ Icc s₀ s,
        y.sourceGU_u' ν ρ χ F T (Icc s₀ s) t = y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t ∧
        y.sourceGU_v' ν ρ χ F T (Icc s₀ s) t = y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t := fun t ht => by
      constructor
      · funext x; unfold ChartTraj.sourceGU_u'; simp only [hcVel_eq t ht, hdh_eq t ht, (hcut_eq t ht).1]
      · funext x; unfold ChartTraj.sourceGU_v'; simp only [hcVel_eq t ht, hdh_eq t ht, (hcut_eq t ht).2]
    have hH1' : ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ s := fun t ht => by
      have h := hH1 t (hsub ht)
      refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
      rw [hcVel_eq t ht]; exact h.2.2.2.2
    have hH2' : RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ s := fun t ht => hH2 t (hsub ht)
    have hH3' : ExactGaugeH3 PF ρ χ F T y s₀ s :=
      ⟨fun t ht => hH3.1 t (hsub ht),
       fun t ht hβt => hH3.2.1 t (hsub ht) hβt,
       fun t ht hβt => (hH3.2.2.1 t (hsub ht) hβt).mono hsub,
       hH3.2.2.2⟩
    have hTube' : CoarseTube' PF ρ C χ M₀ tp F T y s₀ s := fun t ht hβt => by
      have h := hTube t (hsub ht) hβt
      refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ?_, h.2.2.2.2.2.2⟩
      rw [hdk_eq t ht]; exact h.2.2.2.2.2.1
    have hCut' : ∀ t ∈ Icc s₀ s,
        IsPrepFinite ((y.state t).P ν) C.Jsp C.Kin
          (y.cutResU' ν ρ χ F T (Icc s₀ s) t) (y.cutResV' ν ρ χ F T (Icc s₀ s) t) ∧
        prepFnNorm ((y.state t).a ν) ((y.state t).P ν) C.H C.Jsp C.Kin
          (y.cutResU' ν ρ χ F T (Icc s₀ s) t) (y.cutResV' ν ρ χ F T (Icc s₀ s) t) ≤
          ((y.state t).P ν) ^ (-H') ∧
        ∀ x ≥ 0,
          |y.cutResU' ν ρ χ F T (Icc s₀ s) t x| + |y.cutResV' ν ρ χ F T (Icc s₀ s) t x| ≤
            Ncut.eval ((y.state t).a ν) * ((y.state t).P ν) ^ 4 * (1 + x) ^ 4 := fun t ht => by
      rw [(hcut_eq t ht).1, (hcut_eq t ht).2]
      exact ⟨(hCut.2 t (hsub ht)).1, hCut.1 t (hsub ht), (hCut.2 t (hsub ht)).2⟩
    have hres := hInt_all F₀ T₀ F T τmax y s₀ s hCtx' hF₀ hT₀ hβ₀_int
      (fun t ht => hH3.1 t (hsub ht)) hH1' hH2' hH3' hTube' hCut' s ⟨hlt.le, le_rfl⟩ hβs
    have hf_eq : ∀ t ∈ Icc s₀ s,
        (if ht : βmin ≤ y.β t then
          (PF.five (y.β s) hβs).causalKernel (s - t) (frozenForcingF' PF ρ χ F T y (Icc s₀ S) s₀ s t hβs ht)
        else 0) =
        (if ht : βmin ≤ y.β t then
          (PF.five (y.β s) hβs).splitKernel (s - t) (frozenForcingF' PF ρ χ F T y (Icc s₀ s) s₀ s t hβs ht)
        else 0) := fun t ht => by
      by_cases hβt : βmin ≤ y.β t
      · simp only [hβt, ↓reduceDIte]
        have hF_eq : frozenForcingF' PF ρ χ F T y (Icc s₀ S) s₀ s t hβs hβt =
            frozenForcingF' PF ρ χ F T y (Icc s₀ s) s₀ s t hβs hβt := by
          unfold frozenForcingF' dividedH_u' dividedH_v' defectJstU defectJstV
          simp only [(hGU_eq t ht).1, (hGU_eq t ht).2, hdk_eq t ht]
        rw [hF_eq]
        unfold FiveModeData.causalKernel FiveModeData.splitKernel
        have hnotlt : ¬ s - t < 0 := not_lt.mpr (sub_nonneg.mpr ht.2)
        by_cases hpos : 0 < s - t
        · simp only [hpos, ↓reduceIte]
        · simp only [hpos, hnotlt, ↓reduceIte]
      · simp only [hβt, ↓reduceDIte]
    have hint_c : IntegrableOn (fun t =>
        if ht : βmin ≤ y.β t then
          (PF.five (y.β s) hβs).causalKernel (s - t) (frozenForcingF' PF ρ χ F T y (Icc s₀ S) s₀ s t hβs ht)
        else 0) (Icc s₀ s) :=
      hres.1.congr_fun (fun t ht => (hf_eq t ht).symm) measurableSet_Icc
    have hint_eq := setIntegral_congr_fun (μ := volume) measurableSet_Icc hf_eq
    refine ⟨hint_c, ?_, ?_⟩
    · have h1 := hres.2.1
      dsimp only at h1
      rw [hint_eq]
      have hCnn : 0 ≤ tp.frakC (refA ν (y.β s)) := by linarith only [hfrakC_ge.1]
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNθ_mono hCnn) hΔs_pos.le)
    · have h2 := hres.2.2
      dsimp only at h2
      rw [hint_eq]
      have hCnn : 0 ≤ tp.frakC (refA ν (y.β s)) := by linarith only [hfrakC_ge.1]
      exact h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNθ_mono hCnn) hPs0.le) hΔs_pos.le)

/-- **B3 Headline: Proposition `ct17:causal` (`FinStmt2.ct17_causal_final_statement Φ.PF ρ C χ`,
paper line 28687)**, discharged from any `hker : KernelWindow wPin ε` + `hν : ν⁻¹ < 1 + ε` and
Track A's explicit `hInt : fimiv7_interior_final_statement Φ.PF ρ C χ` (zero cut conditions). -/
theorem ct17_causal_final {ν ε : ℝ} {wPin : ℝ → ℝ}
    (Φ : FinalData ν wPin) (hker : KernelWindow wPin ε) (hν : ν⁻¹ < 1 + ε)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hInt : fimiv7_interior_final_statement Φ.PF ρ C χ) :
    ct17_causal_final_statement Φ.PF ρ C χ :=
  ct17_causal_final_of Φ.PF ρ C χ
    (ThermoBlowup.Dyn.VIIA.fimiv7_spectral_proved Φ.PF)
    (K.fimiv7_identification_final Φ hker hν C)
    hInt
    (S.fasttransferv4_contour_part4_final Φ)
    (S.uc8_pairings_PF_final Φ C)

/-- `ct17_causal_final` specialized at `K.kernelEpsStar`. -/
theorem ct17_causal_final_at_kernelEpsStar {ν : ℝ} {wPin : ℝ → ℝ}
    (Φ : FinalData ν wPin) (hν : ν⁻¹ < 1 + K.kernelEpsStar)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hInt : fimiv7_interior_final_statement Φ.PF ρ C χ) :
    ct17_causal_final_statement Φ.PF ρ C χ :=
  ct17_causal_final Φ (K.kernelWindow_at_kernelEpsStar Φ.hwPin) hν ρ C χ hInt

end CausalFinal

end ThermoBlowup.Dyn.Final.B
