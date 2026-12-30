/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track M (Part 6): M5 — `fasttransferv4_contour_final` (N4) & Sup-Norm `uc8_fast_gamma_part`

For `Φ : FinalData ν wPin` (`PF := Φ.PF`), this file proves:
1. **Part (3) of `Need.fasttransferv4_contour`** (`DynVIIB3b.lean:117-140`), with the S12 repair
   replacing the false Hilbert `X`-gauge identity (which omits `+ refDot nSq β` because `Φ.PF`
   normalizes `.fast` in the sup-product norm `max ‖φ_u‖ ‖φ_v‖ = 1` rather than `nSq = 1`) by:
   - the **exact sup-norm `X`-gauge identity** (zero extra term via Fermat's theorem at local max), AND
   - the **exact Hilbert identity with `+ refDot nSq β`** (both from `FinM1.supNorm_and_hilbert_gauge_identity`).
2. **`fasttransferv4_contour_final`**: minimal S12 repair of `Dyn.VIIB.Need.fasttransferv4_contour`,
   together with `fasttransferv4_contour_final_of_S` assembling it from Track S's literal parts
   (1), (2), and (4).
3. **`uc8_fast_gamma_part_of_supNorm`**: direct proof that the repaired sup-norm identity yields the
   exact `|modeGamma PF β .fast|` bound of `DynVIIB3b.lean:4565` (the sole consumer of `hgamma_id`).
-/
import ThermoBlowup.FinM1
import ThermoBlowup.DynVIIB3b
import ThermoBlowup.ExactFaDot
import ThermoBlowup.ExactFrameDrift

open Real Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff

namespace ThermoBlowup.Dyn.Final.M

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.Final ThermoBlowup.Dyn.PF
open ThermoBlowup.Modes ThermoBlowup.Reg ThermoBlowup.Exact ThermoBlowup.CentralCol ThermoBlowup.Wave2

/-- Minimal S12 repair of `Dyn.VIIB.Need.fasttransferv4_contour` (`DynVIIB3b.lean:87`):
identical to `Dyn.VIIB.Need.fasttransferv4_contour` except that in part (3) the sup-norm-false
Hilbert `X`-gauge identity is replaced by BOTH the exact sup-norm `X`-gauge identity (zero extra
term, via Fermat's theorem) AND the exact Hilbert identity with `+ refDot nSqFn β`.
Parts (1), (2), (4) and all other clauses of (3) are 100% literal. -/
def fasttransferv4_contour_final {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) : Prop :=
  2 / 3 ≤ ν → ν < 1 →
  ∃ (Cfast Cpar : ℝ) (Npar : PosPoly) (βstar : ℝ),
    0 < Cfast ∧ 0 < Cpar ∧ βmin ≤ βstar ∧
    ∀ β (hβ : βmin ≤ β), βstar ≤ β →
      let a := refA ν β
      let P := refP ν β
      let μ := refMu ν β
      let D := PF.coupled β hβ
      let S := PF.five β hβ
      let E := profEvalE ν β
      let f := profF ν β
      let Edot := fun x => refDot (fun β' => profEvalE ν β' x) β
      let Efdot := fun x => refDot (fun β' => profEvalE ν β' x * profF ν β' x) β
      let F0dot := fun x => refDot (fun β' => refF0U ν β' x) β
      -- (1) `fasttransferv4:contour` (Track S, literal)
      (∀ ζ ∈ Metric.sphere (S.eig .fast : ℂ) (S.rad .fast), ‖D.res ζ‖ ≤ Cfast * P ^ (-2 : ℝ)) ∧
      -- (2) `assemblev3:parameter-scalars` & `assemblev3:parameter-functions` (Track S, literal)
      (|refDot (refMu ν) β| ≤ Cpar * μ ∧
        Measurable Edot ∧ Measurable Efdot ∧
        (∀ x ≥ 0, |Edot x| + |Efdot x| ≤ Npar.eval a * P ^ 2) ∧
        (∀ M > 0, ∀ x ≥ 0, |etaCoord P x| ≤ M * Real.log P →
          |Edot x| ≤ Npar.eval a * (1 + M * Real.log P) * E x ∧
          |Efdot x| ≤ Npar.eval a * (1 + M * Real.log P) * E x) ∧
        (∀ K > 0, ∀ x ∈ Icc (0 : ℝ) (cutPoint (-K) P),
          |Edot x| ≤ Npar.eval a * P * E x ∧ |Efdot x| ≤ Npar.eval a * P ^ 2 * E x) ∧
        (∀ x ≥ cutPoint 7 P,
          |Edot x| ≤ Npar.eval a * E x ∧ |Efdot x| ≤ Npar.eval a * P * (1 + x) * E x * f x)) ∧
      -- (3) `ampparamv4:domain` & `geomprepv4:prepared` (Track M, S12-repaired `X`-gauge identity)
      ((∀ j ∈ unstableModes, ContDiff ℝ ∞ (S.phiU j) ∧ ContDiff ℝ ∞ (S.phiV j)) ∧
        ContDiff ℝ ∞ (refFaU ν β) ∧ ContDiff ℝ ∞ (refFaV ν β) ∧ ContDiff ℝ ∞ (refF0U ν β) ∧
        (∀ j ∈ unstableModes, ∀ u v : ℝ → ℝ,
          (S.psi j (R10.toLpOU a (fun x => (u x : ℂ)), R10.toLpOU a (fun x => (v x : ℂ)))).im = 0) ∧
        -- Repaired fast `X`-gauge connection identities (sup-norm zero-defect + exact Hilbert with `+ refDot nSq`)
        (let LdotPhiF : H2Space a :=
          (R10.toLpOU a (fun x => (linOpDotPtU ν β (S.phiU .fast) (S.phiV .fast) x : ℂ)),
           R10.toLpOU a (fun x => (linOpDotPtV ν β (S.phiU .fast) (S.phiV .fast) x : ℂ)))
         let nSqFn : ℝ → ℝ := fun β' =>
           if h : βmin ≤ β' then
             ‖((PF.five β' h).phi .fast : H2Space (refA ν β')).1‖ ^ 2 +
             ‖((PF.five β' h).phi .fast : H2Space (refA ν β')).2‖ ^ 2
           else 0
         ((‖(S.phi .fast : H2Space a).1‖ = 1 ∧
           2 * ((inner ℂ (S.phi .fast : H2Space a).1 (S.reducedRes .fast LdotPhiF).1).re +
             modeGamma PF β .fast) =
             (refDot (refA ν) β / 2) * xNorm a (fun x => x * S.phiU .fast x) ^ 2) ∨
          (‖(S.phi .fast : H2Space a).2‖ = 1 ∧
           2 * ((inner ℂ (S.phi .fast : H2Space a).2 (S.reducedRes .fast LdotPhiF).2).re +
             modeGamma PF β .fast) =
             (refDot (refA ν) β / 2) * xNorm a (fun x => x * S.phiV .fast x) ^ 2)) ∧
         (DifferentiableAt ℝ nSqFn β ∧
          2 * ((inner ℂ (S.phi .fast : H2Space a).1 (S.reducedRes .fast LdotPhiF).1 +
                inner ℂ (S.phi .fast : H2Space a).2 (S.reducedRes .fast LdotPhiF).2).re +
               modeGamma PF β .fast * nSqFn β) =
            (refDot (refA ν) β / 2) *
              x2Norm a (fun x => x * S.phiU .fast x) (fun x => x * S.phiV .fast x) ^ 2 +
            refDot nSqFn β)) ∧
        -- Differentiated family identity `(uc8:LdotFa)` for frame modes (100% literal)
        (∀ j ∈ frameModes,
          S.psiFn j (linOpDotPtU ν β (refFaU ν β) (refFaV ν β))
            (linOpDotPtV ν β (refFaU ν β) (refFaV ν β)) =
            (2 * a - S.eig j) * S.psiFn j (refFaDotU ν β) (refFaDotV ν β) +
            2 * refDot (refA ν) β * S.psiFn j (refFaU ν β) (refFaV ν β) +
            2 * refDot (refMu ν) β * S.psiFn j (refF0U ν β) (refF0V ν β) +
            2 * μ * S.psiFn j F0dot (fun _ => 0)) ∧
        xNorm a F0dot + xNorm a (refFaDotU ν β) + xNorm a (refFaDotV ν β) ≤ Npar.eval a * P) ∧
      -- (4) `centralpinv4:theorem`, `directv4:cor:239`, `filteredprepv6:Favalues` (Track S, literal)
      ((∀ i ∈ centralModes, ‖S.psi i‖ ≤ Npar.eval a ∧ |S.pinCoeff i| ≤ Npar.eval a / P ∧
          ∀ h : HSpace a, ‖S.psi i (R10.burnSource ν D.prof h)‖ ≤ Npar.eval a / P * ‖h‖) ∧
        x2Norm a (fun x => (1 + x) * refFaU ν β x) (fun x => (1 + x) * refFaV ν β x) +
          x2Norm a (fun x => (1 + x) * refF0U ν β x) (fun x => (1 + x) * refF0V ν β x) ≤
          Npar.eval a * P ∧
        (∀ x ≥ 0, |refF0U ν β x| ≤ Npar.eval a * P ^ 2 * (1 + x) ^ 2) ∧
        D.linOp ⟨refColAt ν β a, S.hFa_dom⟩ =
          ((2 * a : ℝ) : ℂ) • refColAt ν β a +
            ((2 * μ : ℝ) : ℂ) • (R10.toLpOU a (fun x => (refF0U ν β x : ℂ)), 0))

/-- Literal Track S parts (1), (2), (4) of `Dyn.VIIB.Need.fasttransferv4_contour PF`. -/
def fasttransferv4_contour_S_parts {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) : Prop :=
  2 / 3 ≤ ν → ν < 1 →
  ∃ (Cfast Cpar : ℝ) (Npar : PosPoly) (βstar : ℝ),
    0 < Cfast ∧ 0 < Cpar ∧ βmin ≤ βstar ∧
    ∀ β (hβ : βmin ≤ β), βstar ≤ β →
      let a := refA ν β
      let P := refP ν β
      let μ := refMu ν β
      let D := PF.coupled β hβ
      let S := PF.five β hβ
      let E := profEvalE ν β
      let f := profF ν β
      let Edot := fun x => refDot (fun β' => profEvalE ν β' x) β
      let Efdot := fun x => refDot (fun β' => profEvalE ν β' x * profF ν β' x) β
      (∀ ζ ∈ Metric.sphere (S.eig .fast : ℂ) (S.rad .fast), ‖D.res ζ‖ ≤ Cfast * P ^ (-2 : ℝ)) ∧
      (|refDot (refMu ν) β| ≤ Cpar * μ ∧
        Measurable Edot ∧ Measurable Efdot ∧
        (∀ x ≥ 0, |Edot x| + |Efdot x| ≤ Npar.eval a * P ^ 2) ∧
        (∀ M > 0, ∀ x ≥ 0, |etaCoord P x| ≤ M * Real.log P →
          |Edot x| ≤ Npar.eval a * (1 + M * Real.log P) * E x ∧
          |Efdot x| ≤ Npar.eval a * (1 + M * Real.log P) * E x) ∧
        (∀ K > 0, ∀ x ∈ Icc (0 : ℝ) (cutPoint (-K) P),
          |Edot x| ≤ Npar.eval a * P * E x ∧ |Efdot x| ≤ Npar.eval a * P ^ 2 * E x) ∧
        (∀ x ≥ cutPoint 7 P,
          |Edot x| ≤ Npar.eval a * E x ∧ |Efdot x| ≤ Npar.eval a * P * (1 + x) * E x * f x)) ∧
      ((∀ i ∈ centralModes, ‖S.psi i‖ ≤ Npar.eval a ∧ |S.pinCoeff i| ≤ Npar.eval a / P ∧
          ∀ h : HSpace a, ‖S.psi i (R10.burnSource ν D.prof h)‖ ≤ Npar.eval a / P * ‖h‖) ∧
        x2Norm a (fun x => (1 + x) * refFaU ν β x) (fun x => (1 + x) * refFaV ν β x) +
          x2Norm a (fun x => (1 + x) * refF0U ν β x) (fun x => (1 + x) * refF0V ν β x) ≤
          Npar.eval a * P ∧
        (∀ x ≥ 0, |refF0U ν β x| ≤ Npar.eval a * P ^ 2 * (1 + x) ^ 2) ∧
        D.linOp ⟨refColAt ν β a, S.hFa_dom⟩ =
          ((2 * a : ℝ) : ℂ) • refColAt ν β a +
            ((2 * μ : ℝ) : ℂ) • (R10.toLpOU a (fun x => (refF0U ν β x : ℂ)), 0))

/-- Helper: if `f : ℝ → ℝ` is continuous on `[0, ∞)` and `R10.toLpOU a (f · : ℂ) ∈ formDomain ha`,
then `ouRep ha (R10.toLpOU a (f · : ℂ)) x = (f x : ℂ)` for all `x ≥ 0`. -/
private lemma ouRep_toLpOU_of_continuousOn {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf_mem : MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a))
    (hdom : R10.toLpOU a (fun x => (f x : ℂ)) ∈ formDomain ha) :
    ∀ x ≥ 0, ouRep ha (R10.toLpOU a (fun x => (f x : ℂ))) x = (f x : ℂ) := by
  have hspec := ouRep_spec ha hdom
  have hae : ouRep ha (R10.toLpOU a (fun x => (f x : ℂ))) =ᵐ[ouMeasure a] fun x => (f x : ℂ) :=
    hspec.2.1.symm.trans (R10.toLpOU_coeFn_of_memLp hf_mem)
  have hae_Ioi := ae_Ioi_of_ae_ouMeasure hae
  have hpos : ∀ x > 0, ouRep ha (R10.toLpOU a (fun x => (f x : ℂ))) x = (f x : ℂ) := by
    intro x hx
    by_contra hne
    have hc1 : ContinuousOn (ouRep ha (R10.toLpOU a (fun x => (f x : ℂ)))) (Ioi 0) :=
      hspec.1.mono Ioi_subset_Ici_self
    have hc2 : ContinuousOn (fun z => (f z : ℂ)) (Ioi 0) :=
      (Complex.continuous_ofReal.comp_continuousOn hf_cont).mono Ioi_subset_Ici_self
    have hcont : ContinuousAt (fun z => ouRep ha (R10.toLpOU a (fun x => (f x : ℂ))) z - (f z : ℂ)) x :=
      (hc1.sub hc2).continuousAt (Ioi_mem_nhds hx)
    have hopen_nb : ∀ᶠ z in 𝓝 x, ouRep ha (R10.toLpOU a (fun x => (f x : ℂ))) z ≠ (f z : ℂ) ∧ 0 < z :=
      (hcont.eventually_ne (sub_ne_zero.mpr hne)).and (Ioi_mem_nhds hx) |>.mono fun z ⟨h1, h2⟩ =>
        ⟨sub_ne_zero.mp h1, h2⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hopen_nb
    have hsub : Ioo (x - δ) (x + δ) ⊆
        {z | z ∈ Ioi (0 : ℝ) ∧ ouRep ha (R10.toLpOU a (fun x => (f x : ℂ))) z ≠ (f z : ℂ)} := fun z hz => by
      have hdist : dist z x < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1, hz.2]
      exact ⟨(hball hdist).2, (hball hdist).1⟩
    have hzero : volume {z | z ∈ Ioi (0 : ℝ) ∧ ouRep ha (R10.toLpOU a (fun x => (f x : ℂ))) z ≠ (f z : ℂ)} = 0 := by
      have h1 := (ae_restrict_iff' measurableSet_Ioi).mp hae_Ioi
      rw [ae_iff] at h1
      convert h1 using 2
      ext z; simp [not_imp]
    have hle := measure_mono (μ := volume) hsub
    rw [hzero, Real.volume_Ioo, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    linarith
  intro x hx
  rcases hx.eq_or_lt with rfl | hgt
  · have hlim1 : Tendsto (ouRep ha (R10.toLpOU a (fun x => (f x : ℂ)))) (𝓝[>] 0)
        (𝓝 (ouRep ha (R10.toLpOU a (fun x => (f x : ℂ))) 0)) :=
      (hspec.1 0 self_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hlim2 : Tendsto (fun z => (f z : ℂ)) (𝓝[>] 0) (𝓝 (f 0 : ℂ)) :=
      ((Complex.continuous_ofReal.comp_continuousOn hf_cont) 0 self_mem_Ici).mono_left
        (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    exact tendsto_nhds_unique hlim1 (hlim2.congr' (eventually_of_mem self_mem_nhdsWithin fun z hz => (hpos z hz).symm))
  · exact hpos x hgt

/-- `PosPoly` upper bound for `C * a^d`: `C * a^d ≤ N.eval a` for all `a ≥ 1`. -/
private lemma exists_posPoly_ge_mul_pow (C : ℝ) (hC : 0 ≤ C) (d : ℕ) :
    ∃ N : PosPoly, ∀ a ≥ 1, C * a ^ d ≤ N.eval a := by
  let N : PosPoly := {
    deg := d
    coeff := fun k => if k = d then C + 1 else if k = 0 then 1 else 0
    nonneg := fun k => by split_ifs <;> linarith
    pos_zero := by simp only [↓reduceIte]; split_ifs <;> linarith
    vanish := fun k hk => by
      have hne1 : k ≠ d := Nat.ne_of_gt hk
      have hne0 : k ≠ 0 := by omega
      simp [hne1, hne0]
  }
  refine ⟨N, fun a ha => ?_⟩
  have hmem : d ∈ Finset.range (N.deg + 1) := Finset.mem_range.mpr (Nat.lt_succ_self d)
  have hterm : N.coeff d * a ^ d ≤ N.eval a :=
    Finset.single_le_sum (fun k _ => mul_nonneg (N.nonneg k) (pow_nonneg (by linarith) k)) hmem
  have hcd : N.coeff d = C + 1 := by simp [N]
  rw [hcd] at hterm
  nlinarith [pow_nonneg (by linarith : 0 ≤ a) d]

section Pack

variable {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (Φ : SmoothPack ν wPin βmin)

/-- M5 Part (3) for any `SmoothPack`: smoothness, realness, repaired sup-norm + Hilbert fast
`X`-gauge identities, `(uc8:LdotFa)` for `j ∈ frameModes`, and `xNorm F0dot + xNorm FaDotU + xNorm FaDotV ≤ N(a) * P`. -/
theorem fasttransferv4_contour_part3_pack :
    ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ β (hβ : βmin ≤ β), βstar ≤ β →
        let a := refA ν β
        let P := refP ν β
        let μ := refMu ν β
        let S := Φ.PF.five β hβ
        let F0dot := fun x => refDot (fun β' => refF0U ν β' x) β
        (∀ j ∈ unstableModes, ContDiff ℝ ∞ (S.phiU j) ∧ ContDiff ℝ ∞ (S.phiV j)) ∧
        ContDiff ℝ ∞ (refFaU ν β) ∧ ContDiff ℝ ∞ (refFaV ν β) ∧ ContDiff ℝ ∞ (refF0U ν β) ∧
        (∀ j ∈ unstableModes, ∀ u v : ℝ → ℝ,
          (S.psi j (R10.toLpOU a (fun x => (u x : ℂ)), R10.toLpOU a (fun x => (v x : ℂ)))).im = 0) ∧
        (let LdotPhiF : H2Space a :=
          (R10.toLpOU a (fun x => (linOpDotPtU ν β (S.phiU .fast) (S.phiV .fast) x : ℂ)),
           R10.toLpOU a (fun x => (linOpDotPtV ν β (S.phiU .fast) (S.phiV .fast) x : ℂ)))
         let nSqFn : ℝ → ℝ := fun β' =>
           if h : βmin ≤ β' then
             ‖((Φ.PF.five β' h).phi .fast : H2Space (refA ν β')).1‖ ^ 2 +
             ‖((Φ.PF.five β' h).phi .fast : H2Space (refA ν β')).2‖ ^ 2
           else 0
         ((‖(S.phi .fast : H2Space a).1‖ = 1 ∧
           2 * ((inner ℂ (S.phi .fast : H2Space a).1 (S.reducedRes .fast LdotPhiF).1).re +
             modeGamma Φ.PF β .fast) =
             (refDot (refA ν) β / 2) * xNorm a (fun x => x * S.phiU .fast x) ^ 2) ∨
          (‖(S.phi .fast : H2Space a).2‖ = 1 ∧
           2 * ((inner ℂ (S.phi .fast : H2Space a).2 (S.reducedRes .fast LdotPhiF).2).re +
             modeGamma Φ.PF β .fast) =
             (refDot (refA ν) β / 2) * xNorm a (fun x => x * S.phiV .fast x) ^ 2)) ∧
         (DifferentiableAt ℝ nSqFn β ∧
          2 * ((inner ℂ (S.phi .fast : H2Space a).1 (S.reducedRes .fast LdotPhiF).1 +
                inner ℂ (S.phi .fast : H2Space a).2 (S.reducedRes .fast LdotPhiF).2).re +
               modeGamma Φ.PF β .fast * nSqFn β) =
            (refDot (refA ν) β / 2) *
              x2Norm a (fun x => x * S.phiU .fast x) (fun x => x * S.phiV .fast x) ^ 2 +
            refDot nSqFn β)) ∧
        (∀ j ∈ frameModes,
          S.psiFn j (linOpDotPtU ν β (refFaU ν β) (refFaV ν β))
            (linOpDotPtV ν β (refFaU ν β) (refFaV ν β)) =
            (2 * a - S.eig j) * S.psiFn j (refFaDotU ν β) (refFaDotV ν β) +
            2 * refDot (refA ν) β * S.psiFn j (refFaU ν β) (refFaV ν β) +
            2 * refDot (refMu ν) β * S.psiFn j (refF0U ν β) (refF0V ν β) +
            2 * μ * S.psiFn j F0dot (fun _ => 0)) ∧
        xNorm a F0dot + xNorm a (refFaDotU ν β) + xNorm a (refFaDotV ν β) ≤ N.eval a * P := by
  have hνI' := hνI Φ
  obtain ⟨β₁, hβ₁, hmod_inf⟩ := modes_classical_infty Φ
  obtain ⟨β₂, href_inf⟩ := refCols_contDiff_infty Φ
  obtain ⟨β₃, hβ₃, hgauge⟩ := supNorm_and_hilbert_gauge_identity Φ
  obtain ⟨β₄, hLdotFa⟩ := LdotFa_family hνI' (B := βmin) (fun β hβ => ⟨Φ.PF.coupled β hβ⟩)
  obtain ⟨β₅, hopDot⟩ := opDot_eq_toX2_linOpDotPt Φ
  obtain ⟨C₀, hC₀, hF0n⟩ := F0_norm_family
  obtain ⟨β₆, hF0n'⟩ := hF0n ν hνI'
  obtain ⟨β₇, hF0mem⟩ := F0_memLp_family hνI'
  obtain ⟨CFa, β₈, hCFa, hFaDot⟩ := FaDot_norm_family
  obtain ⟨β₉, hFa_env⟩ := Fa_env hνI'
  obtain ⟨β₁₀, hcold⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β₁₁, hFa_cl⟩ := refFa_classical
  obtain ⟨β₁₂, -, hf'_j, -, hw'_j⟩ := profile_joint hνI'
  obtain ⟨N, hN⟩ := exists_posPoly_ge_mul_pow (C₀ + 2 * CFa) (by linarith) 7
  let B := max βmin (max (max (max β₁ β₂) (max β₃ β₄)) (max (max β₅ β₆) (max (max β₇ β₈) (max (max β₉ β₁₀) (max β₁₁ β₁₂)))) + 1)
  refine ⟨N, B, le_max_left _ _, fun β hβ hge => ?_⟩
  have hlt : max (max (max β₁ β₂) (max β₃ β₄)) (max (max β₅ β₆) (max (max β₇ β₈) (max (max β₉ β₁₀) (max β₁₁ β₁₂)))) < β := by
    have := (le_max_right βmin _).trans hge; linarith
  simp only [max_lt_iff] at hlt
  obtain ⟨⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩, ⟨⟨b5, b6⟩, ⟨⟨b7, b8⟩, ⟨⟨b9, b10⟩, ⟨b11, b12⟩⟩⟩⟩⟩ := hlt
  let a := refA ν β
  let P := refP ν β
  let μ := refMu ν β
  let D := Φ.PF.coupled β hβ
  let S := Φ.PF.five β hβ
  have ha1 : 1 ≤ a := by
    have ha5 : (50000 : ℝ) ≤ refA ν β := (hcold β b10.le ν hνI').ha
    change 1 ≤ refA ν β
    linarith
  have hP0 : 0 ≤ P := by
    have hP8 : (10 : ℝ) ^ 8 ≤ refP ν β := (hcold β b10.le ν hνI').hPb
    change 0 ≤ refP ν β
    linarith
  obtain ⟨_, _, hFaU_inf, hFaV_inf, hF0U_inf⟩ := href_inf β b2.le
  refine ⟨fun j _ => ⟨(hmod_inf β hβ b1.le j).1, (hmod_inf β hβ b1.le j).2.1⟩,
    hFaU_inf, hFaV_inf, hF0U_inf,
    fun j _ u v => psi_toX2_im_zero Φ hβ j u v,
    hgauge β hβ b3 .fast (Or.inr rfl),
    fun j hj => ?_, ?_⟩
  · -- `(uc8:LdotFa)` for `j ∈ frameModes`
    have hz₀ : (S.eig j : ℂ) + (S.rad j : ℂ) ∈ nonEig D.linOp := by
      apply sphere_sub S j
      rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (S.hrad_pos j).le]
    have hψ_eig : ∀ w : (ouDomain D.ha).prod (ouDomain D.ha),
        S.psi j (D.linOp w) = (S.eig j : ℂ) * S.psi j (w : H2Space a) := fun w =>
      psi_linOp S j w
    have hEq := hLdotFa β b4 D _ hz₀ S.hFa_dom (S.psi j) (S.eig j : ℂ) hψ_eig
    -- Identify `opDot D (dom0OfDom D.ha ⟨refColAt ν β a, S.hFa_dom⟩)` via `opDot_eq_toX2_linOpDotPt`
    obtain ⟨⟨u₁, u₂, hcu⟩, ⟨v₁, v₂, hcv⟩⟩ := hFa_cl β b11.le ν hνI'
    have hmFaU : MemLp (fun x => (refFaU ν β x : ℂ)) 2 (ouMeasure a) := memLp_complex (hcu.memLp0 D.ha)
    have hmFaV : MemLp (fun x => (refFaV ν β x : ℂ)) 2 (ouMeasure a) := memLp_complex (hcv.memLp0 D.ha)
    have hdom1 : (refColAt ν β a).1 ∈ formDomain D.ha :=
      mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp S.hFa_dom).1⟩
    have hdom2 : (refColAt ν β a).2 ∈ formDomain D.ha :=
      mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp S.hFa_dom).2⟩
    have hrepU : ∀ x ≥ 0, ouRep D.ha (refColAt ν β a).1 x = (refFaU ν β x : ℂ) :=
      ouRep_toLpOU_of_continuousOn D.ha hFaU_inf.continuous.continuousOn hmFaU hdom1
    have hrepV : ∀ x ≥ 0, ouRep D.ha (refColAt ν β a).2 x = (refFaV ν β x : ℂ) :=
      ouRep_toLpOU_of_continuousOn D.ha hFaV_inf.continuous.continuousOn hmFaV hdom2
    let wFa : dom0Submodule D.ha := dom0OfDom D.ha ⟨refColAt ν β a, S.hFa_dom⟩
    have hincl : dom0Incl D.ha wFa = refColAt ν β a := dom0Incl_dom0OfDom D.ha _
    have hreal : ∀ x ≥ 0, (ouRep D.ha (dom0Incl D.ha wFa).1 x).im = 0 ∧
        (ouRep D.ha (dom0Incl D.ha wFa).2 x).im = 0 := fun x hx => by
      rw [hincl, hrepU x hx, hrepV x hx]; exact ⟨Complex.ofReal_im _, Complex.ofReal_im _⟩
    have hop := (hopDot β hβ b5.le wFa hreal).2.2
    have hwu : (fun x => (ouRep D.ha (dom0Incl D.ha wFa).1 |x|).re) = refFaU ν β := by
      funext x
      rw [hincl, hrepU |x| (abs_nonneg x), Complex.ofReal_re]
      unfold refFaU Dyn.profF'
      by_cases hx : 0 ≤ x
      · rw [abs_of_nonneg hx]
      · have hneg : x < 0 := not_le.mp hx
        have hpos : 0 ≤ -x := neg_nonneg.mpr hneg.le
        rw [abs_of_neg hneg]; simp only [hpos, hx, ↓reduceIte]; ring
    have hwv : (fun x => (ouRep D.ha (dom0Incl D.ha wFa).2 |x|).re) = refFaV ν β := by
      funext x
      rw [hincl, hrepV |x| (abs_nonneg x), Complex.ofReal_re]
      unfold refFaV Dyn.profW'
      by_cases hx : 0 ≤ x
      · rw [abs_of_nonneg hx]
      · have hneg : x < 0 := not_le.mp hx
        have hpos : 0 ≤ -x := neg_nonneg.mpr hneg.le
        rw [abs_of_neg hneg]; simp only [hpos, hx, ↓reduceIte]; ring
    rw [hwu, hwv] at hop
    have hEqRe := congrArg Complex.re hEq
    rw [hop] at hEqRe
    have hF0_eq : FimiTwo.refF0At ν β a = toX2 a (refF0U ν β) (refF0V ν β) := by
      refine Prod.ext rfl ?_
      have hz : MemLp (fun _ : ℝ => ((0 : ℝ) : ℂ)) 2 (ouMeasure a) := by
        simp only [Complex.ofReal_zero]; exact MemLp.zero'
      show (0 : HSpace a) = R10.toLpOU a (fun _ => ((0 : ℝ) : ℂ))
      rw [R10.toLpOU_eq_of_memLp hz]
      simp only [Complex.ofReal_zero]; exact (MemLp.toLp_zero _).symm
    have hF0Dot_eq : refF0DotAt ν β a = toX2 a (fun x => refDot (fun β' => refF0U ν β' x) β) (fun _ => 0) := by
      refine Prod.ext rfl ?_
      have hz : MemLp (fun _ : ℝ => ((0 : ℝ) : ℂ)) 2 (ouMeasure a) := by
        simp only [Complex.ofReal_zero]; exact MemLp.zero'
      show (0 : HSpace a) = R10.toLpOU a (fun _ => ((0 : ℝ) : ℂ))
      rw [R10.toLpOU_eq_of_memLp hz]
      simp only [Complex.ofReal_zero]; exact (MemLp.toLp_zero _).symm
    have hFa_eq : refColAt ν β a = toX2 a (refFaU ν β) (refFaV ν β) := rfl
    have hFaDot_eq : refFaDotAt ν β a = toX2 a (refFaDotU ν β) (refFaDotV ν β) := rfl
    rw [hF0_eq, hF0Dot_eq, hFa_eq, hFaDot_eq] at hEqRe
    simp only [Complex.add_re, ← Complex.ofReal_sub, Complex.re_ofReal_mul] at hEqRe
    exact hEqRe
  · -- Norm bound `xNorm a F0dot + xNorm a (refFaDotU ν β) + xNorm a (refFaDotV ν β) ≤ N.eval a * P`
    have hmF0dot : MemLp (fun x => (refDot (fun β' => refF0U ν β' x) β : ℂ)) 2 (ouMeasure a) :=
      (hF0mem β b7 a D.ha).2
    obtain ⟨Cenv, hCenv, hCenv_nb⟩ := hFa_env β b9
    obtain ⟨_, _, _, _, _, _, hbd⟩ := hCenv_nb.self_of_nhds
    have hFadot_meas : Measurable (refFaDotU ν β) ∧ Measurable (refFaDotV ν β) := by
      have hev_u : ∀ x : ℝ, refFaDotU ν β x = refFaDotU ν β |x| := fun x => by
        unfold refFaDotU refDot
        congr 1; congr 1; funext t
        unfold refFaU Dyn.profF'
        by_cases hx : 0 ≤ x
        · rw [abs_of_nonneg hx]
        · have hneg : x < 0 := not_le.mp hx
          have hpos : 0 ≤ -x := neg_nonneg.mpr hneg.le
          rw [abs_of_neg hneg]; simp only [hpos, hx, ↓reduceIte]; ring
      have hev_v : ∀ x : ℝ, refFaDotV ν β x = refFaDotV ν β |x| := fun x => by
        unfold refFaDotV refDot
        congr 1; congr 1; funext t
        unfold refFaV Dyn.profW'
        by_cases hx : 0 ≤ x
        · rw [abs_of_nonneg hx]
        · have hneg : x < 0 := not_le.mp hx
          have hpos : 0 ≤ -x := neg_nonneg.mpr hneg.le
          rw [abs_of_neg hneg]; simp only [hpos, hx, ↓reduceIte]; ring
      have hc_u : ContinuousOn (refFaDotU ν β) (Ici 0) := by
        have h1 : ContinuousOn (fun x => -(β * x * deriv (fun t => profF' ν t x) β)) (Ici 0) :=
          ((continuousOn_const.mul continuousOn_id).mul
            (hf'_j.2.2.comp (continuousOn_const.prodMk continuousOn_id) (fun x hx => ⟨b12, hx⟩))).neg
        refine h1.congr fun x hx => ?_
        unfold refFaDotU refDot refFaU
        have hd : HasDerivAt (fun t => -(x * profF' ν t x)) (-(x * deriv (fun t => profF' ν t x) β)) β :=
          ((hf'_j.2.1 β b12 x hx).const_mul x).neg
        rw [hd.deriv]; ring
      have hc_v : ContinuousOn (refFaDotV ν β) (Ici 0) := by
        have h1 : ContinuousOn (fun x => -(β * x * deriv (fun t => profW' ν t x) β)) (Ici 0) :=
          ((continuousOn_const.mul continuousOn_id).mul
            (hw'_j.2.2.comp (continuousOn_const.prodMk continuousOn_id) (fun x hx => ⟨b12, hx⟩))).neg
        refine h1.congr fun x hx => ?_
        unfold refFaDotV refDot refFaV
        have hd : HasDerivAt (fun t => -(x * profW' ν t x) - 2) (-(x * deriv (fun t => profW' ν t x) β)) β :=
          (((hw'_j.2.1 β b12 x hx).const_mul x).neg).sub_const 2
        rw [hd.deriv]; ring
      have hcu_all : Continuous (refFaDotU ν β) := by
        have h := hc_u.comp_continuous continuous_abs abs_nonneg
        exact h.congr fun x => (hev_u x).symm
      have hcv_all : Continuous (refFaDotV ν β) := by
        have h := hc_v.comp_continuous continuous_abs abs_nonneg
        exact h.congr fun x => (hev_v x).symm
      exact ⟨hcu_all.measurable, hcv_all.measurable⟩
    have hmFaDotU : MemLp (fun x => (refFaDotU ν β x : ℂ)) 2 (ouMeasure a) :=
      memLp_of_poly_meas D.ha 4 hFadot_meas.1 fun x hx => (hbd x hx).2.2.1.1
    have hmFaDotV : MemLp (fun x => (refFaDotV ν β x : ℂ)) 2 (ouMeasure a) :=
      memLp_of_poly_meas D.ha 4 hFadot_meas.2 fun x hx => (hbd x hx).2.2.1.2
    have hxF0 : xNorm a (fun x => refDot (fun β' => refF0U ν β' x) β) ≤ C₀ * a * P := by
      have h1 := (hF0n' β b6).2
      have h2 : ‖refF0DotAt ν β a‖ = ‖R10.toLpOU a (fun x => (refDot (fun β' => refF0U ν β' x) β : ℂ))‖ := by
        unfold refF0DotAt; rw [Prod.norm_def, norm_zero]; exact max_eq_left (norm_nonneg _)
      rw [h2, norm_toLpOU_real' hmF0dot] at h1
      exact h1
    have hxFa : xNorm a (refFaDotU ν β) ≤ CFa * a ^ 7 * P ∧
        xNorm a (refFaDotV ν β) ≤ CFa * a ^ 7 * P := by
      have h1 := hFaDot β b8.le ν hνI'
      have hU : ‖(refFaDotAt ν β a).1‖ ≤ CFa * a ^ 7 * P := (norm_fst_le _).trans h1
      have hV : ‖(refFaDotAt ν β a).2‖ ≤ CFa * a ^ 7 * P := (norm_snd_le _).trans h1
      change ‖R10.toLpOU a (fun x => (refFaDotU ν β x : ℂ))‖ ≤ _ at hU
      change ‖R10.toLpOU a (fun x => (refFaDotV ν β x : ℂ))‖ ≤ _ at hV
      rw [norm_toLpOU_real' hmFaDotU] at hU
      rw [norm_toLpOU_real' hmFaDotV] at hV
      exact ⟨hU, hV⟩
    have ha_pow : a ≤ a ^ 7 := by
      calc a = a ^ 1 := (pow_one a).symm
        _ ≤ a ^ 7 := pow_le_pow_right₀ ha1 (by norm_num)
    have hC0_bd : C₀ * a * P ≤ C₀ * a ^ 7 * P := by
      have h1 : C₀ * a ≤ C₀ * a ^ 7 := mul_le_mul_of_nonneg_left ha_pow (by linarith)
      exact mul_le_mul_of_nonneg_right h1 hP0
    have htot : C₀ * a ^ 7 * P + CFa * a ^ 7 * P + CFa * a ^ 7 * P = (C₀ + 2 * CFa) * a ^ 7 * P := by ring
    have hNbd := mul_le_mul_of_nonneg_right (hN a ha1) hP0
    linarith [hxF0, hxFa.1, hxFa.2, hC0_bd, htot, hNbd]

/-- Assembly of `fasttransferv4_contour_final Φ.PF` for any `SmoothPack` given Track S's parts
(1), (2), and (4). -/
theorem fasttransferv4_contour_final_of_S_pack (hS : fasttransferv4_contour_S_parts Φ.PF) :
    fasttransferv4_contour_final Φ.PF := by
  intro hν1 hν2
  obtain ⟨Cfast, Cpar, NS, βS, hCf, hCp, hβS, hS_all⟩ := hS hν1 hν2
  obtain ⟨NM, βM, _, hM_all⟩ := fasttransferv4_contour_part3_pack Φ
  refine ⟨Cfast, Cpar, NS.add NM, max βS βM, hCf, hCp, hβS.trans (le_max_left _ _), fun β hβ hge => ?_⟩
  obtain ⟨hs1, hs2, hs4⟩ := hS_all β hβ ((le_max_left _ _).trans hge)
  obtain ⟨hm_phi, hm_FaU, hm_FaV, hm_F0U, hm_im, hm_gauge, hm_Ldot, hm_norm⟩ :=
    hM_all β hβ ((le_max_right _ _).trans hge)
  have ha0 : 0 < refA ν β := (Φ.PF.coupled β hβ).ha
  have hNS_le : NS.eval (refA ν β) ≤ (NS.add NM).eval (refA ν β) := by
    rw [PosPoly.eval_add]; linarith [NM.eval_pos ha0.le]
  have hNM_le : NM.eval (refA ν β) ≤ (NS.add NM).eval (refA ν β) := by
    rw [PosPoly.eval_add]; linarith [NS.eval_pos ha0.le]
  have hP0 : 0 ≤ refP ν β := by
    by_contra hlt
    push Not at hlt
    have h2 := hs4.2.1
    have hnn : 0 ≤ x2Norm (refA ν β) (fun x => (1 + x) * refFaU ν β x) (fun x => (1 + x) * refFaV ν β x) +
        x2Norm (refA ν β) (fun x => (1 + x) * refF0U ν β x) (fun x => (1 + x) * refF0V ν β x) :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hneg : NS.eval (refA ν β) * refP ν β < 0 := mul_neg_of_pos_of_neg (NS.eval_pos ha0.le) hlt
    linarith
  refine ⟨hs1, ?_, ⟨hm_phi, hm_FaU, hm_FaV, hm_F0U, hm_im, hm_gauge, hm_Ldot,
      hm_norm.trans (mul_le_mul_of_nonneg_right hNM_le hP0)⟩, ?_⟩
  · obtain ⟨hμd, hmE, hmEf, hglob, hstrip, hcold_b, hhot_b⟩ := hs2
    refine ⟨hμd, hmE, hmEf,
      fun x hx => (hglob x hx).trans (mul_le_mul_of_nonneg_right hNS_le (sq_nonneg _)),
      fun M hM x hx hη => by
        have hE0 : 0 ≤ profEvalE ν β x := (Real.exp_pos _).le
        have h1 : 0 ≤ 1 + M * Real.log (refP ν β) := by
          have := (abs_nonneg (etaCoord (refP ν β) x)).trans hη; linarith
        exact ⟨(hstrip M hM x hx hη).1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNS_le h1) hE0),
          (hstrip M hM x hx hη).2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNS_le h1) hE0)⟩,
      fun K hK x hx => by
        have hE0 : 0 ≤ profEvalE ν β x := (Real.exp_pos _).le
        exact ⟨(hcold_b K hK x hx).1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNS_le hP0) hE0),
          (hcold_b K hK x hx).2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNS_le (sq_nonneg _)) hE0)⟩,
      fun x hx => by
        have hE0 : 0 ≤ profEvalE ν β x := (Real.exp_pos _).le
        have hf0 : |refDot (fun β' => profEvalE ν β' x * profF ν β' x) β| ≤
            (NS.add NM).eval (refA ν β) * refP ν β * (1 + x) * profEvalE ν β x * profF ν β x := by
          have h2 := (hhot_b x hx).2
          have hnn : 0 ≤ |refDot (fun β' => profEvalE ν β' x * profF ν β' x) β| := abs_nonneg _
          have hposNS : 0 < NS.eval (refA ν β) := NS.eval_pos ha0.le
          have hmul_nn : 0 ≤ refP ν β * (1 + x) * profEvalE ν β x * profF ν β x := by
            have h3 : 0 ≤ NS.eval (refA ν β) * (refP ν β * (1 + x) * profEvalE ν β x * profF ν β x) := by
              linarith
            exact nonneg_of_mul_nonneg_right h3 hposNS
          have h3 : NS.eval (refA ν β) * (refP ν β * (1 + x) * profEvalE ν β x * profF ν β x) ≤
              (NS.add NM).eval (refA ν β) * (refP ν β * (1 + x) * profEvalE ν β x * profF ν β x) :=
            mul_le_mul_of_nonneg_right hNS_le hmul_nn
          linarith
        exact ⟨(hhot_b x hx).1.trans (mul_le_mul_of_nonneg_right hNS_le hE0), hf0⟩⟩
  · obtain ⟨hcen, hwt, hF0_pt, hL_Fa⟩ := hs4
    refine ⟨fun i hi => by
        obtain ⟨h1, h2, h3⟩ := hcen i hi
        exact ⟨h1.trans hNS_le, h2.trans (div_le_div_of_nonneg_right hNS_le hP0),
          fun h => (h3 h).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hNS_le hP0) (norm_nonneg _))⟩,
      hwt.trans (mul_le_mul_of_nonneg_right hNS_le hP0),
      fun x hx => (hF0_pt x hx).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNS_le (sq_nonneg _)) (sq_nonneg _)),
      hL_Fa⟩

end Pack

/-! ### Verification that the Repaired Sup-Norm `X`-Gauge Identity Yields `uc8_fast_gamma_part` -/

/-- **Consumer verification (`DynVIIB3b.lean:4530`, `uc8_fast_gamma_part`)**:
replaces the false Hilbert `hgamma_id` in `uc8_fast_gamma_part` with our exact sup-norm `X`-gauge
identity (from `fasttransferv4_contour_final` / `FinM1.supNorm_and_hilbert_gauge_identity`), and
proves the EXACT SAME bound `|modeGamma PF β .fast| ≤ 2 * Cfast * (75 + 4 * Cpar * a + 10 * Npar_val) + 2700 * Ω₁⁻¹`. -/
theorem uc8_fast_gamma_part_of_supNorm {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (β : ℝ) (hβ : βmin ≤ β)
    {Ω₁ Cfast Cpar Npar_val : ℝ}
    (hν23 : 2 / 3 ≤ ν) (ha0 : 0 < refA ν β) (hP1 : 1 ≤ refP ν β)
    (hμa : refMu ν β ≤ refA ν β / 4)
    (hΩ₁ : 0 < Ω₁) (hCfast : 0 < Cfast) (hCpar : 0 < Cpar) (hNpar_pos : 0 < Npar_val)
    (hadot_bd : |refDot (refA ν) β| ≤ 3)
    (hμdot_bd : |refDot (refMu ν) β| ≤ Cpar * refMu ν β)
    (hEdot_m : Measurable (fun x => refDot (fun β' => profEvalE ν β' x) β))
    (hEfdot_m : Measurable (fun x => refDot (fun β' => profEvalE ν β' x * profF ν β' x) β))
    (hEdot_glob : ∀ x ≥ 0, |refDot (fun β' => profEvalE ν β' x) β| +
      |refDot (fun β' => profEvalE ν β' x * profF ν β' x) β| ≤ Npar_val * (refP ν β) ^ 2)
    (hSf_fast : ‖(PF.five β hβ).reducedRes .fast‖ ≤ Cfast * (refP ν β) ^ (-2 : ℝ))
    {φu1 φv1 : ℝ → ℝ}
    (hφu_d : ∀ x : ℝ, HasDerivAt ((PF.five β hβ).phiU .fast) (φu1 x) x)
    (hφv_d : ∀ x : ℝ, HasDerivAt ((PF.five β hβ).phiV .fast) (φv1 x) x)
    (hφu1_c : ContinuousOn φu1 (Ici 0)) (hφv1_c : ContinuousOn φv1 (Ici 0))
    (pφu : PolyGrowth ((PF.five β hβ).phiU .fast))
    (pφv : PolyGrowth ((PF.five β hβ).phiV .fast))
    (pφu1 : PolyGrowth φu1) (pφv1 : PolyGrowth φv1)
    (hφ_x2 : x2Norm (refA ν β) ((PF.five β hβ).phiU .fast) ((PF.five β hβ).phiV .fast) ≤ √2)
    (hφ_x_norm : x2Norm (refA ν β) (fun x => x * (PF.five β hβ).phiU .fast x)
      (fun x => x * (PF.five β hβ).phiV .fast x) ≤ 60 * √(Ω₁⁻¹))
    (hφ_xd_norm : x2Norm (refA ν β) (fun x => x * φu1 x) (fun x => x * φv1 x) ≤ 25 * refP ν β)
    (hgamma_sup :
      let a := refA ν β
      let S := PF.five β hβ
      let LdotPhiF : H2Space a :=
        (R10.toLpOU a (fun x => (linOpDotPtU ν β (S.phiU .fast) (S.phiV .fast) x : ℂ)),
         R10.toLpOU a (fun x => (linOpDotPtV ν β (S.phiU .fast) (S.phiV .fast) x : ℂ)))
      (‖(S.phi .fast : H2Space a).1‖ = 1 ∧
        2 * ((inner ℂ (S.phi .fast : H2Space a).1 (S.reducedRes .fast LdotPhiF).1).re +
          modeGamma PF β .fast) =
          (refDot (refA ν) β / 2) * xNorm a (fun x => x * S.phiU .fast x) ^ 2) ∨
      (‖(S.phi .fast : H2Space a).2‖ = 1 ∧
        2 * ((inner ℂ (S.phi .fast : H2Space a).2 (S.reducedRes .fast LdotPhiF).2).re +
          modeGamma PF β .fast) =
          (refDot (refA ν) β / 2) * xNorm a (fun x => x * S.phiV .fast x) ^ 2)) :
    |modeGamma PF β .fast| ≤
      2 * Cfast * (75 + 4 * Cpar * refA ν β + 10 * Npar_val) + 2700 * Ω₁⁻¹ := by
  let a := refA ν β
  let P := refP ν β
  let S := PF.five β hβ
  let φu := S.phiU .fast
  let φv := S.phiV .fast
  have hP0 : 0 < P := lt_of_lt_of_le zero_lt_one hP1
  have hφu_c : ContinuousOn φu (Ici 0) := fun x _ => (hφu_d x).continuousAt.continuousWithinAt
  have hφv_c : ContinuousOn φv (Ici 0) := fun x _ => (hφv_d x).continuousAt.continuousWithinAt
  let LdotPhiF : H2Space a :=
    (R10.toLpOU a (fun x => (linOpDotPtU ν β φu φv x : ℂ)),
     R10.toLpOU a (fun x => (linOpDotPtV ν β φu φv x : ℂ)))
  have hLdot_φ := Dyn.VIIB.linOpDotPt_norm_le hν23 ha0 hP0 hCpar hNpar_pos hμa hadot_bd hμdot_bd
    hEdot_m hEfdot_m hEdot_glob (fun x _ => ⟨hφu_d x, hφv_d x⟩) hφu_c hφv_c hφu1_c hφv1_c
    pφu pφv pφu1 pφv1
  have hLdot_φ_bd : ‖LdotPhiF‖ ≤ (75 + 4 * Cpar * a + 10 * Npar_val) * P ^ 2 := by
    have hsq2 : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h1 : 3 * x2Norm a (fun x => x * φu1 x) (fun x => x * φv1 x) ≤ 75 * P ^ 2 := by
      nlinarith only [hφ_xd_norm, hP1]
    have h2 : (2 * Cpar * a + 5 * Npar_val * P ^ 2) * x2Norm a φu φv ≤
        (4 * Cpar * a + 10 * Npar_val) * P ^ 2 := by
      have h3 := mul_le_mul_of_nonneg_left (hφ_x2.trans hsq2)
        (show 0 ≤ 2 * Cpar * a + 5 * Npar_val * P ^ 2 by positivity)
      have hP2 : 1 ≤ P ^ 2 := by nlinarith only [hP1]
      have h4 : 4 * Cpar * a ≤ 4 * Cpar * a * P ^ 2 := le_mul_of_one_le_right (by positivity) hP2
      linarith only [h3, h4]
    linarith only [hLdot_φ, h1, h2]
  have hSf_Ldot : ‖S.reducedRes .fast LdotPhiF‖ ≤ Cfast * (75 + 4 * Cpar * a + 10 * Npar_val) := by
    have h1 := (ContinuousLinearMap.le_opNorm (S.reducedRes .fast) LdotPhiF).trans
      (mul_le_mul hSf_fast hLdot_φ_bd (norm_nonneg _) (by positivity))
    have hP2 : P ^ (-2 : ℝ) * P ^ 2 = 1 := by
      rw [show P ^ 2 = P ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hP0, neg_add_cancel, Real.rpow_zero]
    have h2 : Cfast * P ^ (-2 : ℝ) * ((75 + 4 * Cpar * a + 10 * Npar_val) * P ^ 2) =
        Cfast * (75 + 4 * Cpar * a + 10 * Npar_val) * (P ^ (-2 : ℝ) * P ^ 2) := by ring
    rw [h2, hP2, mul_one] at h1; exact h1
  have hx2_sq : x2Norm a (fun x => x * φu x) (fun x => x * φv x) ^ 2 ≤ 3600 * Ω₁⁻¹ := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hφ_x_norm 2
    rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hΩ₁.le)] at hsq
    change x2Norm (refA ν β) (fun x => x * (PF.five β hβ).phiU .fast x)
      (fun x => x * (PF.five β hβ).phiV .fast x) ^ 2 ≤ 3600 * Ω₁⁻¹
    unfold x2Norm
    linarith
  -- Component `xNorm^2 ≤ x2Norm^2` via `integral_mono`
  have hφu_meas : Measurable φu := (continuous_iff_continuousAt.mpr fun x => (hφu_d x).continuousAt).measurable
  have hφv_meas : Measurable φv := (continuous_iff_continuousAt.mpr fun x => (hφv_d x).continuousAt).measurable
  have hxu_meas : Measurable (fun x => x * φu x) := measurable_id.mul hφu_meas
  have hxv_meas : Measurable (fun x => x * φv x) := measurable_id.mul hφv_meas
  have hint_x : IntegrableOn (fun x => ((x * φu x) ^ 2 + (x * φv x) ^ 2) * gw a x) (Ioi 0) := by
    obtain ⟨Mu, ku, hMu⟩ := pφu
    obtain ⟨Mv, kv, hMv⟩ := pφv
    have hiu := memLp_of_poly_meas ha0 (ku + 1) hxu_meas
      (fun x hx => by
        rw [abs_mul, abs_of_nonneg hx, pow_succ]
        calc x * |φu x| ≤ (1 + x) * (Mu * (1 + x) ^ ku) :=
              mul_le_mul (by linarith) (hMu x hx) (abs_nonneg _) (by linarith)
          _ = Mu * ((1 + x) ^ ku * (1 + x)) := by ring)
    have hiv := memLp_of_poly_meas ha0 (kv + 1) hxv_meas
      (fun x hx => by
        rw [abs_mul, abs_of_nonneg hx, pow_succ]
        calc x * |φv x| ≤ (1 + x) * (Mv * (1 + x) ^ kv) :=
              mul_le_mul (by linarith) (hMv x hx) (abs_nonneg _) (by linarith)
          _ = Mv * ((1 + x) ^ kv * (1 + x)) := by ring)
    have i1 := (integrableOn_ouW_mul ha0 (hiu.integrable_norm_pow (by norm_num))).congr_fun (fun x _ => by
      show ouW a x * ‖((x * φu x : ℝ) : ℂ)‖ ^ 2 = (x * φu x) ^ 2 * gw a x
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_comm, ouW_eq_gw]) measurableSet_Ioi
    have i2 := (integrableOn_ouW_mul ha0 (hiv.integrable_norm_pow (by norm_num))).congr_fun (fun x _ => by
      show ouW a x * ‖((x * φv x : ℝ) : ℂ)‖ ^ 2 = (x * φv x) ^ 2 * gw a x
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_comm, ouW_eq_gw]) measurableSet_Ioi
    exact (i1.add i2).congr_fun (fun x _ => by
      show (x * φu x) ^ 2 * gw a x + (x * φv x) ^ 2 * gw a x = ((x * φu x) ^ 2 + (x * φv x) ^ 2) * gw a x
      ring) measurableSet_Ioi
  have hcomp_le : xNorm a (fun x => x * φu x) ^ 2 ≤ x2Norm a (fun x => x * φu x) (fun x => x * φv x) ^ 2 ∧
      xNorm a (fun x => x * φv x) ^ 2 ≤ x2Norm a (fun x => x * φu x) (fun x => x * φv x) ^ 2 := by
    have hnnU : 0 ≤ ∫ x in Ioi (0 : ℝ), (x * φu x) ^ 2 * gw a x :=
      setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gw_pos a x).le
    have hnnV : 0 ≤ ∫ x in Ioi (0 : ℝ), (x * φv x) ^ 2 * gw a x :=
      setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gw_pos a x).le
    have hnnUV : 0 ≤ ∫ x in Ioi (0 : ℝ), ((x * φu x) ^ 2 + (x * φv x) ^ 2) * gw a x :=
      setIntegral_nonneg measurableSet_Ioi fun x _ =>
        mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le
    unfold xNorm x2Norm
    rw [Real.sq_sqrt hnnU, Real.sq_sqrt hnnV, Real.sq_sqrt hnnUV]
    have i1 : IntegrableOn (fun x => (x * φu x) ^ 2 * gw a x) (Ioi 0) :=
      hint_x.mono' (((measurable_id.mul hφu_meas).pow_const 2).mul
        (continuous_gw a).measurable).aestronglyMeasurable
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (gw_pos a x).le)
    have i2 : IntegrableOn (fun x => (x * φv x) ^ 2 * gw a x) (Ioi 0) :=
      hint_x.mono' (((measurable_id.mul hφv_meas).pow_const 2).mul
        (continuous_gw a).measurable).aestronglyMeasurable
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (gw_pos a x).le)
    exact ⟨setIntegral_mono_on i1 hint_x measurableSet_Ioi fun x _ =>
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (gw_pos a x).le,
      setIntegral_mono_on i2 hint_x measurableSet_Ioi fun x _ =>
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (gw_pos a x).le⟩
  have h1_pos : 0 ≤ Cfast * (75 + 4 * Cpar * a + 10 * Npar_val) := by positivity
  rcases hgamma_sup with ⟨h1, heq⟩ | ⟨h2, heq⟩
  · have hgam : modeGamma PF β .fast =
        (refDot (refA ν) β / 4) * xNorm a (fun x => x * φu x) ^ 2 -
        (inner ℂ (S.phi .fast : H2Space a).1 (S.reducedRes .fast LdotPhiF).1).re := by linarith
    have hin : |(inner ℂ (S.phi .fast : H2Space a).1 (S.reducedRes .fast LdotPhiF).1).re| ≤
        ‖S.reducedRes .fast LdotPhiF‖ := by
      calc |(inner ℂ (S.phi .fast : H2Space a).1 (S.reducedRes .fast LdotPhiF).1).re|
          ≤ ‖inner ℂ (S.phi .fast : H2Space a).1 (S.reducedRes .fast LdotPhiF).1‖ := Complex.abs_re_le_norm _
        _ ≤ ‖(S.phi .fast : H2Space a).1‖ * ‖(S.reducedRes .fast LdotPhiF).1‖ := norm_inner_le_norm _ _
        _ = ‖(S.reducedRes .fast LdotPhiF).1‖ := by rw [h1, one_mul]
        _ ≤ ‖S.reducedRes .fast LdotPhiF‖ := norm_fst_le _
    have hterm : |(refDot (refA ν) β / 4) * xNorm a (fun x => x * φu x) ^ 2| ≤ 2700 * Ω₁⁻¹ := by
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_nonneg (sq_nonneg (xNorm a (fun x => x * φu x)))]
      calc |refDot (refA ν) β| / 4 * xNorm a (fun x => x * φu x) ^ 2
          ≤ (3 / 4) * (3600 * Ω₁⁻¹) :=
            mul_le_mul (by linarith) (hcomp_le.1.trans hx2_sq) (sq_nonneg _) (by positivity)
        _ = 2700 * Ω₁⁻¹ := by ring
    rw [hgam]
    have htri := abs_sub ((refDot (refA ν) β / 4) * xNorm a (fun x => x * φu x) ^ 2)
      ((inner ℂ (S.phi .fast : H2Space a).1 (S.reducedRes .fast LdotPhiF).1).re)
    linarith [htri, hterm, hin, hSf_Ldot, h1_pos]
  · have hgam : modeGamma PF β .fast =
        (refDot (refA ν) β / 4) * xNorm a (fun x => x * φv x) ^ 2 -
        (inner ℂ (S.phi .fast : H2Space a).2 (S.reducedRes .fast LdotPhiF).2).re := by linarith
    have hin : |(inner ℂ (S.phi .fast : H2Space a).2 (S.reducedRes .fast LdotPhiF).2).re| ≤
        ‖S.reducedRes .fast LdotPhiF‖ := by
      calc |(inner ℂ (S.phi .fast : H2Space a).2 (S.reducedRes .fast LdotPhiF).2).re|
          ≤ ‖inner ℂ (S.phi .fast : H2Space a).2 (S.reducedRes .fast LdotPhiF).2‖ := Complex.abs_re_le_norm _
        _ ≤ ‖(S.phi .fast : H2Space a).2‖ * ‖(S.reducedRes .fast LdotPhiF).2‖ := norm_inner_le_norm _ _
        _ = ‖(S.reducedRes .fast LdotPhiF).2‖ := by rw [h2, one_mul]
        _ ≤ ‖S.reducedRes .fast LdotPhiF‖ := norm_snd_le _
    have hterm : |(refDot (refA ν) β / 4) * xNorm a (fun x => x * φv x) ^ 2| ≤ 2700 * Ω₁⁻¹ := by
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_nonneg (sq_nonneg (xNorm a (fun x => x * φv x)))]
      calc |refDot (refA ν) β| / 4 * xNorm a (fun x => x * φv x) ^ 2
          ≤ (3 / 4) * (3600 * Ω₁⁻¹) :=
            mul_le_mul (by linarith) (hcomp_le.2.trans hx2_sq) (sq_nonneg _) (by positivity)
        _ = 2700 * Ω₁⁻¹ := by ring
    rw [hgam]
    have htri := abs_sub ((refDot (refA ν) β / 4) * xNorm a (fun x => x * φv x) ^ 2)
      ((inner ℂ (S.phi .fast : H2Space a).2 (S.reducedRes .fast LdotPhiF).2).re)
    linarith [htri, hterm, hin, hSf_Ldot, h1_pos]

/-! ### `FinalData` Headline Theorems (M5) -/

/-- **M5 Assembly (`fasttransferv4_contour_final Φ.PF`)**: given Track S's literal parts (1), (2),
and (4), produces `fasttransferv4_contour_final Φ.PF`. -/
theorem fasttransferv4_contour_final_of_S {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (hS : fasttransferv4_contour_S_parts Φ.PF) :
    fasttransferv4_contour_final Φ.PF :=
  fasttransferv4_contour_final_of_S_pack (SmoothPack.ofFinal Φ) hS

end ThermoBlowup.Dyn.Final.M
