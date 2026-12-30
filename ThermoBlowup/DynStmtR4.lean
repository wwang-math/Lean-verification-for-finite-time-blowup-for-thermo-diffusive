/-
Copyright (c) 2026. All rights reserved.

# Track ES (Part b3): Named modal/defect definitions and repaired `fimiv7:*` statements (#23–#40)

This file:
1. Introduces the named Lean definitions required by Rule 5 of `COMMON.md` (eliminating all hollow
   existentials and free function parameters in Part VIIA):
   - `FiveModeData.reducedRes` (`S_j = +(2πi)⁻¹ ∮ (z - λ_j)⁻¹ R(z) dz = (λ_j - 𝓛)⁻¹ (I - Π_j)`,
     fixing the minus-sign bug in `DynStmt2.FiveModeData.modeRedInv`),
   - `psiDotFn`, `phiDotU`, `phiDotV`, `sigmaDotFn`, `modeGamma` (`ψ̇_i`, `φ̇_i`, `σ̇`, `γ_i`),
   - `linOpDotPtU/V` (`𝓛̇_β = ȧ D + μ̇ E_{11} + Ḃ`) and `modeLdotSjR` (`ψ_j(𝓛̇ S_j R)`),
   - `dividedH_u'/v'` (`H_t`), `defectJstU/V` (`J_{st}`, exact 5-term defect of `fimiv7:J`), and
     `frozenForcingF'` (`𝔉_s(t) = (H_t + J_{st} - F_s E_{st}, E_{st})`).
2. Defines all 18 repaired `fimiv7:*` statements (#23–#40, `paper.txt` lines 25408–26941), with
   implication lemmas wherever provable:

23. `fimiv7:rawX`             (`fimiv7_rawX_statement'`)
24. `fimiv7:rawvector`        (`fimiv7_rawvector_statement'`)
25. `fimiv7:allpairinterface` (`fimiv7_allpairinterface_statement'`)
26. `fimiv7:phase`            (`fimiv7_phase_statement'`)
27. `fimiv7:pinderivative`    (`fimiv7_pinderivative_statement'`, + `→ statement`)
28. `fimiv7:projected`        (`fimiv7_projected_statement'`)
29. `fimiv7:spectral`         (`fimiv7_spectral_statement'`, + `→ statement`)
30. `fimiv7:identification`   (`fimiv7_identification_statement'`)
31. `fimiv7:pair`             (`fimiv7_pair_statement'`)
32. `fimiv7:Farow`            (`fimiv7_Farow_statement'`)
33. `fimiv7:P32`              (`fimiv7_P32_statement'`)
34. `fimiv7:cutprepared`      (`fimiv7_cutprepared_statement'`)
35. `fimiv7:interior`         (`fimiv7_interior_statement'`)
36. `fimiv7:residues`         (`fimiv7_residues_statement'`, + `← statement`)
37. `fimiv7:reduced`          (`fimiv7_reduced_statement'`)
38. `fimiv7:lambda2`          (`fimiv7_lambda2_statement'`, unchanged — as in paper)
39. `fimiv7:unstableODE`      (`fimiv7_unstableODE_statement'`)
40. `fimiv7:initial`          (`fimiv7_initial_statement'`)
-/
import ThermoBlowup.DynStmtR3

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ThermoBlowup.Dyn

/-! ### 1. Named reduced resolvent, physical parameter derivatives, `H_t`, `J_{st}`, and `𝔉_s(t)` -/

/-- **Exact reduced resolvent** `S_j = (λ_j - 𝓛_β)⁻¹ (I - Π_j)` at mode `j` (paper lines 26786,
26889): `+(2πi)⁻¹ ∮_{C(λ_j, r_j)} (z - λ_j)⁻¹ (z - 𝓛_β)⁻¹ dz = -S.modeRedInv j`.
(Fixes the sign of `DynStmt2.FiveModeData.modeRedInv`, which carried an extra minus sign from
the `λ = 0` convention `redInv = -(2πi)⁻¹ ∮ z⁻¹ (z - T)⁻¹ dz = T⁻¹ (I - Π_0)`.) -/
noncomputable def FiveModeData.reducedRes {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D) (j : ModeIdx) :
    H2Space a →L[ℂ] H2Space a :=
  (2 * Real.pi * Complex.I)⁻¹ •
    cInt D.res (fun z => (z - (S.eig j : ℂ))⁻¹) (S.eig j : ℂ) (S.rad j)

lemma FiveModeData.reducedRes_eq_neg_modeRedInv {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D) (j : ModeIdx) :
    S.reducedRes j = -S.modeRedInv j := by
  unfold FiveModeData.reducedRes FiveModeData.modeRedInv
  rw [neg_neg]

/-- Physical parameter derivative `ψ̇_i(u, v) = β ∂_β [ψ_i^{(β)}(u, v)]` at fixed `(u, v)`
(paper lines 25852, 25967, 26884). -/
noncomputable def psiDotFn {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (β : ℝ) (i : ModeIdx) (u v : ℝ → ℝ) : ℝ :=
  refDot (fun β' => if h : βmin ≤ β' then (PF.five β' h).psiFn i u v else 0) β

/-- Physical parameter derivative `φ̇_{i,u}(x) = β ∂_β φ_{i,u}^{(β)}(x)` at fixed `x`
(paper line 25967). -/
noncomputable def phiDotU {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (β : ℝ) (i : ModeIdx) (x : ℝ) : ℝ :=
  refDot (fun β' => if h : βmin ≤ β' then (PF.five β' h).phiU i x else 0) β

/-- Physical parameter derivative `φ̇_{i,v}(x) = β ∂_β φ_{i,v}^{(β)}(x)` at fixed `x`. -/
noncomputable def phiDotV {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (β : ℝ) (i : ModeIdx) (x : ℝ) : ℝ :=
  refDot (fun β' => if h : βmin ≤ β' then (PF.five β' h).phiV i x else 0) β

/-- Physical parameter derivative `σ̇(u, v) = β ∂_β [σ_β(u, v)]` at fixed `(u, v)`
(paper line 25852). -/
noncomputable def sigmaDotFn {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (β : ℝ) (u v : ℝ → ℝ) : ℝ :=
  refDot (fun β' => if h : βmin ≤ β' then (PF.five β' h).sigmaFn u v else 0) β

/-- Diagonal connection coefficient `γ_i = ψ_i(φ̇_i)` (paper lines 26886, 27887). -/
noncomputable def modeGamma {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (β : ℝ) (i : ModeIdx) : ℝ :=
  if h : βmin ≤ β then (PF.five β h).psiFn i (phiDotU PF β i) (phiDotV PF β i) else 0

/-- Pointwise parameter-differentiated linearized operator `𝓛̇_β = ȧ D + μ̇ E_{11} + Ḃ`
acting on a pair `(u, v)` (paper line 26890). -/
noncomputable def linOpDotPtU (ν β : ℝ) (u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  refDot (refA ν) β * dilOp u x + refDot (refMu ν) β * u x -
    refDot (fun β' => profEvalE ν β' x) β * u x -
    refDot (fun β' => profEvalE ν β' x * profF ν β' x) β * v x

noncomputable def linOpDotPtV (ν β : ℝ) (u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  refDot (refA ν) β * dilOp v x +
    ν⁻¹ * (refDot (fun β' => profEvalE ν β' x) β * u x +
      refDot (fun β' => profEvalE ν β' x * profF ν β' x) β * v x)

/-- The exact row-derivative pairing `ψ_j(𝓛̇ S_j R)` of equation `(fimiv7:rowderivative)`
(paper line 26888), built from the named reduced resolvent `S.reducedRes j` and `linOpDotPtU/V`. -/
noncomputable def modeLdotSjR {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (β : ℝ) (hβ : βmin ≤ β) (j : ModeIdx) (Ru Rv : ℝ → ℝ) : ℝ :=
  let a := refA ν β
  let D := PF.coupled β hβ
  let S := PF.five β hβ
  let RX : H2Space a := (R10.toLpOU a (fun x => (Ru x : ℂ)), R10.toLpOU a (fun x => (Rv x : ℂ)))
  let SjR := S.reducedRes j RX
  let SjRu := fun x => (ouRep D.ha SjR.1 |x|).re
  let SjRv := fun x => (ouRep D.ha SjR.2 |x|).re
  S.psiFn j (linOpDotPtU ν β SjRu SjRv) (linOpDotPtV ν β SjRu SjRv)

/-- Projected parameter-derivative column `M_i = Q φ̇_i` (paper line 25968), pointwise components. -/
noncomputable def projPhiDotU {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (β : ℝ) (hβ : βmin ≤ β) (i : ModeIdx) (x : ℝ) : ℝ :=
  let S := PF.five β hβ
  phiDotU PF β i x -
    ∑ k ∈ centralModes, S.psiFn k (phiDotU PF β i) (phiDotV PF β i) * S.phiU k x

noncomputable def projPhiDotV {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (β : ℝ) (hβ : βmin ≤ β) (i : ModeIdx) (x : ℝ) : ℝ :=
  let S := PF.five β hβ
  phiDotV PF β i x -
    ∑ k ∈ centralModes, S.psiFn k (phiDotU PF β i) (phiDotV PF β i) * S.phiV k x

/-- Named pointwise projected forcing `H_t = J_t⁻¹ [Q_t 𝒢_U - e_t ∑_i φ_i ψ̇_i(R) - e_t ∑_i q_i M_i]`
of equations `(fimiv7:Req)` and `(fimiv7:divided)` (paper lines 25971–25978), with zero free
parameters and using the exact `sourceGU_u'/v'`. -/
noncomputable def dividedH_u' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (I : Set ℝ) (s₀ t : ℝ)
    (hβ : βmin ≤ y.β t) (x : ℝ) : ℝ :=
  let yt := y.state t
  let S := PF.five (y.β t) hβ
  let J := y.factorJ ν ρ s₀ t
  let e := yt.speedE ν ρ
  let gu := y.sourceGU_u' ν ρ χ F T I t
  let gv := y.sourceGU_v' ν ρ χ F T I t
  let Ru := yt.remRu PF ρ χ F T hβ
  let Rv := yt.remRv PF ρ χ F T hβ
  J⁻¹ *
    ((gu x - ∑ i ∈ centralModes, S.psiFn i gu gv * S.phiU i x) -
      e * ∑ i ∈ centralModes, psiDotFn PF (y.β t) i Ru Rv * S.phiU i x -
      e * ∑ i ∈ centralModes, yt.modeQ PF ρ χ F T hβ i * projPhiDotU PF (y.β t) hβ i x)

noncomputable def dividedH_v' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (I : Set ℝ) (s₀ t : ℝ)
    (hβ : βmin ≤ y.β t) (x : ℝ) : ℝ :=
  let yt := y.state t
  let S := PF.five (y.β t) hβ
  let J := y.factorJ ν ρ s₀ t
  let e := yt.speedE ν ρ
  let gu := y.sourceGU_u' ν ρ χ F T I t
  let gv := y.sourceGU_v' ν ρ χ F T I t
  let Ru := yt.remRu PF ρ χ F T hβ
  let Rv := yt.remRv PF ρ χ F T hβ
  J⁻¹ *
    ((gv x - ∑ i ∈ centralModes, S.psiFn i gu gv * S.phiV i x) -
      e * ∑ i ∈ centralModes, psiDotFn PF (y.β t) i Ru Rv * S.phiV i x -
      e * ∑ i ∈ centralModes, yt.modeQ PF ρ χ F T hβ i * projPhiDotV PF (y.β t) hβ i x)

/-- Exact 5-term output-frozen defect `J_{st}` of equation `(fimiv7:J)` (paper lines 26088–26091),
pointwise real components, with zero free parameters and interval-aware `k̄_t'`. -/
noncomputable def defectJstU {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (I : Set ℝ) (s₀ s t : ℝ)
    (hβs : βmin ≤ y.β s) (hβt : βmin ≤ y.β t) (x : ℝ) : ℝ :=
  let ys := y.state s
  let yt := y.state t
  let as := ys.a ν
  let at' := yt.a ν
  let μs := ys.mu ν
  let μt := yt.mu ν
  let Es := profEvalE ν (y.β s)
  let Et := profEvalE ν (y.β t)
  let fs := profF ν (y.β s)
  let ft := profF ν (y.β t)
  let Ss := PF.five (y.β s) hβs
  let Jt := y.factorJ ν ρ s₀ t
  let barWu := fun z => yt.filtWu PF ρ χ F T hβt z / Jt
  let barWv := fun z => yt.filtWv PF ρ χ F T hβt z / Jt
  let barRu := fun z => yt.remRu PF ρ χ F T hβt z / Jt
  let barRv := fun z => yt.remRv PF ρ χ F T hβt z / Jt
  let barK := y.k t / Jt
  let barK' := (derivWithin y.k I t - yt.eps ν ρ * y.k t) / Jt
  let FaUs := refFaU ν (y.β s)
  let FaVs := refFaV ν (y.β s)
  let FaUt := refFaU ν (y.β t)
  let FaVt := refFaV ν (y.β t)
  -- C1: `((𝓛_t - 𝓛_s) W̄_t)_u`
  ((at' - as) * dilOp barWu x + (μt - μs) * barWu x -
      ((Et x - Es x) * barWu x + (Et x * ft x - Es x * fs x) * barWv x)) +
  -- C2: `k̄_t (2 a_t F_t + 2 μ_t F_t^0 - 2 a_s F_s - 2 μ_s F_s^0)_u`
  barK * (2 * at' * FaUt x + 2 * μt * refF0U ν (y.β t) x -
      2 * as * FaUs x - 2 * μs * refF0U ν (y.β s) x) +
  -- C3: `((𝓛_s + a_s) Π_s [R̄_t - k̄_t (F_t - F_s)])_u`
  (∑ i ∈ centralModes, (Ss.eig i + as) *
      Ss.psiFn i (fun z => barRu z - barK * (FaUt z - FaUs z))
        (fun z => barRv z - barK * (FaVt z - FaVs z)) * Ss.phiU i x) -
  -- C4 & C5: `-k̄_t e_t Ḟ_{t,u} - (F_{t,u} - F_{s,u}) k̄_t'`
  barK * yt.speedE ν ρ * refFaDotU ν (y.β t) x -
  (FaUt x - FaUs x) * barK'

noncomputable def defectJstV {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (I : Set ℝ) (s₀ s t : ℝ)
    (hβs : βmin ≤ y.β s) (hβt : βmin ≤ y.β t) (x : ℝ) : ℝ :=
  let ys := y.state s
  let yt := y.state t
  let as := ys.a ν
  let at' := yt.a ν
  let Es := profEvalE ν (y.β s)
  let Et := profEvalE ν (y.β t)
  let fs := profF ν (y.β s)
  let ft := profF ν (y.β t)
  let Ss := PF.five (y.β s) hβs
  let Jt := y.factorJ ν ρ s₀ t
  let barWu := fun z => yt.filtWu PF ρ χ F T hβt z / Jt
  let barWv := fun z => yt.filtWv PF ρ χ F T hβt z / Jt
  let barRu := fun z => yt.remRu PF ρ χ F T hβt z / Jt
  let barRv := fun z => yt.remRv PF ρ χ F T hβt z / Jt
  let barK := y.k t / Jt
  let barK' := (derivWithin y.k I t - yt.eps ν ρ * y.k t) / Jt
  let FaUs := refFaU ν (y.β s)
  let FaVs := refFaV ν (y.β s)
  let FaUt := refFaU ν (y.β t)
  let FaVt := refFaV ν (y.β t)
  -- C1: `((𝓛_t - 𝓛_s) W̄_t)_v`
  ((at' - as) * dilOp barWv x +
      ν⁻¹ * ((Et x - Es x) * barWu x + (Et x * ft x - Es x * fs x) * barWv x)) +
  -- C2: `k̄_t (2 a_t F_t - 2 a_s F_s)_v` (`F_0,v = 0`)
  barK * (2 * at' * FaVt x - 2 * as * FaVs x) +
  -- C3: `((𝓛_s + a_s) Π_s [R̄_t - k̄_t (F_t - F_s)])_v`
  (∑ i ∈ centralModes, (Ss.eig i + as) *
      Ss.psiFn i (fun z => barRu z - barK * (FaUt z - FaUs z))
        (fun z => barRv z - barK * (FaVt z - FaVs z)) * Ss.phiV i x) -
  -- C4 & C5: `-k̄_t e_t Ḟ_{t,v} - (F_{t,v} - F_{s,v}) k̄_t'`
  barK * yt.speedE ν ρ * refFaDotV ν (y.β t) x -
  (FaVt x - FaVs x) * barK'

/-- Named output-frozen augmented forcing `𝔉_s(t) = (H_t + J_{st} - F_s E_{st}, E_{st})` in
`AugSpace a_s` (`fimiv7:VOC`, paper line 26138), with zero free parameters. -/
noncomputable def frozenForcingF' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (I : Set ℝ) (s₀ s t : ℝ)
    (hβs : βmin ≤ y.β s) (hβt : βmin ≤ y.β t) : AugSpace (refA ν (y.β s)) :=
  let as := refA ν (y.β s)
  let Est := pairDefectE PF ρ χ F T y s₀ s t hβt
  let HJu := fun x => dividedH_u' PF ρ χ F T y I s₀ t hβt x + defectJstU PF ρ χ F T y I s₀ s t hβs hβt x
  let HJv := fun x => dividedH_v' PF ρ χ F T y I s₀ t hβt x + defectJstV PF ρ χ F T y I s₀ s t hβs hβt x
  let HJ : H2Space as :=
    (R10.toLpOU as (fun x => (HJu x : ℂ)), R10.toLpOU as (fun x => (HJv x : ℂ)))
  (HJ - (Est : ℂ) • refColAt ν (y.β s) as, (Est : ℂ))

/-! ### 23. Lemma `fimiv7:rawX` (paper line 25408) -/

/-- **Repaired Lemma `fimiv7:rawX` (paper line 25408).**
Adds `ChartCtx`, `ContDiff ℝ 1 F₀ ∧ ContDiff ℝ 1 T₀`, `ChartGaugeH1'`, and positivity of
`Cstar, S0, Ccap`. -/
def fimiv7_rawX_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  IsPhysCutoff C.R χ →
  ∀ (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap : ℝ),
    0 < Cstar → 4 ≤ S0 → 0 < Ccap →
    ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βstar ≤ y.β s₀ →
        (∀ s ∈ Icc s₀ S, βmin ≤ y.β s) →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ S →
        ExactGaugeH3 PF ρ χ F T y s₀ S →
        ∀ s ∈ Icc s₀ S, ∀ hβ : βmin ≤ y.β s,
          let ys := y.state s
          let a := ys.a ν
          let P := ys.P ν
          let Δ := deltaScale M₀ ρ a (y.β s)
          x2Norm a (ys.remRu PF ρ χ F T hβ) (ys.remRv PF ρ χ F T hβ) ≤ N.eval a * P * Δ ∧
          x2Norm a (ys.filtWu PF ρ χ F T hβ) (ys.filtWv PF ρ χ F T hβ) ≤ N.eval a * P * Δ

/-! ### 24. Lemma `fimiv7:rawvector` (paper line 25547) -/

/-- **Repaired Lemma `fimiv7:rawvector` (paper line 25547).**
Adds `ChartCtx`, uses interval-aware `cVelWithin`, identifies `𝒩(Z) = 𝒩_exp(Z) + ℒ_h(Z)`,
and states `(fimiv7:modal)` for genuine differentiable families of dual rows `ψ(s)` of `𝓛_{β(s)}`. -/
def fimiv7_rawvector_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (_PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) : Prop :=
  2 ≤ ρ →
  ∃ βstar : ℝ, βmin ≤ βstar ∧
    ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
      ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
      (∀ s ∈ Icc s₀ S, βstar ≤ y.β s) →
      ∀ s ∈ Ioo s₀ S,
        let ys := y.state s
        let u := fun t yx => (y.state t).rawZu ν ρ F yx
        let v := fun t yx => (y.state t).rawZv ν ρ T yx
        let e := ys.speedE ν ρ
        let ε := ys.eps ν ρ
        let c := y.cVelWithin ν s₀ S s
        let μ := ys.mu ν
        let b := ys.b
        -- `(fimiv7:rawvec)` at every `x ∈ ℝ`
        (∀ x : ℝ,
          let Gcu := e * (refF0U ν (y.β s) x - refSdotU ν (y.β s) x) +
            2 * μ * b * refF0U ν (y.β s) x + c * refFaU ν (y.β s) x
          let Gcv := -(e * refSdotV ν (y.β s) x) + c * refFaV ν (y.β s) x + ε * ys.yh ν x
          let Nu := nonlinExpOnlyU ν (y.β s) (u s) (v s) x + lawRemLhU ν ρ ys (u s) (v s) x
          let Nv := nonlinExpOnlyV ν (y.β s) (u s) (v s) x + lawRemLhV ν ρ ys (u s) (v s) x
          HasDerivAt (fun t => u t x)
            (linOpPtU ν (y.β s) (u s) (v s) x + c * dilOp (u s) x + (ε - μ) * u s x + Gcu + Nu) s ∧
          HasDerivAt (fun t => v t x)
            (linOpPtV ν (y.β s) (u s) (v s) x + c * dilOp (v s) x + ε * v s x + Gcv + Nv) s) ∧
        -- Operator correction equivalence `ε - μ E_{11} = (e + 2 b μ) I + μ E_{22}`
        (ε - μ = e + 2 * b * μ ∧ ε = e + 2 * b * μ + μ) ∧
        -- `(fimiv7:modal)` for any differentiable family of eigenrows `ψ(t)` of `L` with `ψ' = e ψ̇`
        ∀ {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
          (ψ : ℝ → (M × M) →L[ℝ] ℝ) (ψdot : (M × M) →L[ℝ] ℝ)
          (Z : ℝ → M × M) (L D : (M × M) →L[ℝ] (M × M)) (Gc Nvec : M × M) (lam : ℝ),
          HasDerivAt ψ (e • ψdot) s →
          (∀ W, ψ s (L W) = lam * ψ s W) →
          HasDerivAt Z (L (Z s) + c • D (Z s) + ε • Z s - μ • ((Z s).1, (0 : M)) + Gc + Nvec) s →
          HasDerivAt (fun t => ψ t (Z t))
            ((lam + e + 2 * b * μ) * ψ s (Z s) + μ * ψ s ((0 : M), (Z s).2) +
              c * ψ s (D (Z s)) + ψ s Gc + ψ s Nvec + e * ψdot (Z s)) s

/-! ### 25. Corollary `fimiv7:allpairinterface` (paper line 25751) -/

/-- **Repaired Corollary `fimiv7:allpairinterface` (paper line 25751).**
Adds `ChartCtx`, `ChartGaugeH1'`, positivity of `Cstar, S0, Ccap`, explicit burning-input bounds
(`M = 2, m = 1`, paper L25758), and `IntegrableOn` of the weighted kernel integral. -/
def fimiv7_allpairinterface_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  IsPhysCutoff C.R χ →
  ∀ (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap : ℝ),
    0 < Cstar → 4 ≤ S0 → 0 < Ccap →
    ∃ (Clog σ : ℝ) (Nburn : PosPoly) (βstar : ℝ), 0 < σ ∧ βmin ≤ βstar ∧
      (∀ β ≥ βstar,
        let Afn := fun β' => M₀.eval (refA ν β') ^ 2 * β' ^ (2 - 2 * pExp ρ) +
          ((ρ : ℝ) * C.Kplus) ^ pExp ρ * β' ^ (-pExp ρ)
        |deriv Afn β / (Afn β * deriv (refA ν) β)| ≤ Clog) ∧
      ∀ (q : ℕ), ∃ Nq : PosPoly,
        ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
          ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
          βstar ≤ y.β s₀ →
          (∀ s ∈ Icc s₀ S, βmin ≤ y.β s) →
          ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
          RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ S →
          ∀ s ∈ Icc s₀ S, ∀ hβs : βmin ≤ y.β s,
            let ys := y.state s
            let as := ys.a ν
            let Ps := ys.P ν
            let Δs := deltaScale M₀ ρ as (y.β s)
            let Bs := ys.B ρ
            let Ss := PF.five (y.β s) hβs
            let As := M₀.eval as ^ 2 * (y.β s) ^ (2 - 2 * pExp ρ) +
              ((ρ : ℝ) * C.Kplus) ^ pExp ρ * (y.β s) ^ (-pExp ρ)
            let hs := fun x => burnDensity ν ρ χ F T ys x
            Δs ^ 2 + Bs⁻¹ ≤ As ∧
            -- Burning input hypotheses `(trajsourcev6:burninputs)` with `M = 2, m = 1`
            xNorm as hs ≤ Nburn.eval as * As ∧
            (∀ x ≥ 0, |hs x| ≤ Nburn.eval as * As * Ps ^ 2 * (1 + x)) ∧
            -- `(fimiv7:nonlinearcost)` with integrability
            (let integrand := fun t =>
              |s - t| ^ q * Real.exp (σ * as * |s - t|) *
                (let ht := fun x => burnDensity ν ρ χ F T (y.state t) x
                 let src : H2Space as :=
                   R10.burnSource ν (PF.coupled (y.β s) hβs).prof
                     (R10.toLpOU as (fun x =>
                       (√(profEvalE ν (y.β t) x / profEvalE ν (y.β s) x) * ht x : ℂ)))
                 let out := Ss.splitKernel (s - t) (src, 0)
                 Ss.augYNorm C.M out + ‖out.1‖)
             IntegrableOn integrand (Icc s₀ S) ∧
             (∫ t in Icc s₀ S, integrand t) ≤ (Nq.eval as / as ^ q) * (Δs ^ 2 + Bs⁻¹)) ∧
            -- Exact split `(fimiv7:nonlinearsplit)`
            ∀ x : ℝ,
              let χs := χ (ys.lam ρ * x)
              let E := profEvalE ν (y.β s) x
              let f := profF ν (y.β s) x
              let u := ys.rawZu ν ρ F x
              let v := ys.rawZv ν ρ T x
              let Vu := ys.cutVu ν ρ χ F x
              let Vv := ys.cutVv ν ρ χ T x
              let yh := ys.yh ν x
              let Nexp := fun uu vv =>
                E * ((f + uu) * Real.exp vv - f - uu - f * vv)
              let Lh := fun uu vv =>
                E * (f + uu) * Real.exp vv * (Real.exp (lawQB ρ Bs (yh + vv)) - 1)
              Nexp Vu Vv + χs * Lh Vu Vv =
                √E * burnDensity ν ρ χ F T ys x -
                  (χs * Nexp u v - Nexp Vu Vv) - χs * (Lh u v - Lh Vu Vv)

/-! ### 26. Lemma `fimiv7:phase` (paper line 25850) -/

/-- **Repaired Lemma `fimiv7:phase` (paper line 25850 — consumed by `rc9:main`).**
Repairs `fimiv7_phase_statement` by:
- adding `ChartCtx`, `ContDiff ℝ 1 F₀ ∧ ContDiff ℝ 1 T₀`, `ChartGaugeH1'`, `CoarseTube'`,
- eliminating the hollow existential `∃ dsigmaU` via the named `sigmaDotFn`,
- using exact `sourceGU_u'/v'` and `cutResU'/V'` and interval-aware `derivWithin y.h (Icc s₀ S)`,
  `derivWithin y.k (Icc s₀ S)`, `cVelWithin`,
- stating the exact ODEs `(fimiv7:bs)` and `(fimiv7:hs)` on `s ∈ Ioo s₀ S` (where `τ(s) ∈ (0, τmax)`),
  and the bounds `(fimiv7:hsbound)` and consequences on the full closed interval `s ∈ Icc s₀ S`. -/
def fimiv7_phase_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  IsPhysCutoff C.R χ →
  ∃ (Nh Nb Nem Nς : PosPoly),
    ∀ (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap : ℝ) (tp : CoarseTubeParams),
      0 < Cstar → 4 ≤ S0 → 0 < Ccap →
      ∃ (ϑh : ℝ → ℝ) (βstar : ℝ),
        Tendsto (fun β => ϑh β * (tp.CD.eval (refA ν β) + tp.Qstar.eval (refA ν β) +
          tp.K.eval (refA ν β))) atTop (𝓝 0) ∧
        βmin ≤ βstar ∧
        ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
          ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
          ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
          βstar ≤ y.β s₀ →
          (∀ s ∈ Icc s₀ S, βmin ≤ y.β s) →
          ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
          RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ S →
          ExactGaugeH3 PF ρ χ F T y s₀ S →
          CoarseTube' PF ρ C χ M₀ tp F T y s₀ S →
          -- (1) Exact identities `(fimiv7:bs)` and `(fimiv7:hs)` on `Ioo s₀ S` with named `σ̇(U)`
          (∀ s ∈ Ioo s₀ S, ∀ hβ : βmin ≤ y.β s,
            let ys := y.state s
            let a := ys.a ν
            let e := ys.speedE ν ρ
            let μ := ys.mu ν
            let ε := ys.eps ν ρ
            let Ss := PF.five (y.β s) hβ
            let hs := derivWithin y.h (Icc s₀ S) s
            let ks := derivWithin y.k (Icc s₀ S) s
            let dsigmaU := sigmaDotFn PF (y.β s) (ys.augUu ν ρ χ F) (ys.augUv ν ρ χ T)
            let Vu := ys.cutVu ν ρ χ F
            let Vv := ys.cutVv ν ρ χ T
            HasDerivAt (fun t => (y.state t).b)
              (ks +
                Ss.pinCoeff .weak * (Ss.eig .weak + ε) * ys.modeQ PF ρ χ F T hβ .weak +
                Ss.pinCoeff .amp * (Ss.eig .amp + ε) * ys.modeQ PF ρ χ F T hβ .amp +
                Ss.sigmaFn (y.sourceGU_u' ν ρ χ F T (Icc s₀ S) s)
                  (y.sourceGU_v' ν ρ χ F T (Icc s₀ S) s) +
                e * dsigmaU) s ∧
            hs * (ys.A + Ss.sigmaFn (dilOp Vu) (dilOp Vv) - 2 * ys.b * (1 - Ss.deltaG)) =
              ks +
                Ss.pinCoeff .weak * (Ss.eig .weak + ε) * ys.modeQ PF ρ χ F T hβ .weak +
                Ss.pinCoeff .amp * (Ss.eig .amp + ε) * ys.modeQ PF ρ χ F T hβ .amp +
                2 * a * ys.b * Ss.sigmaFn (dilOp Vu) (dilOp Vv) +
                Ss.sigmaFn
                  (fun x => nonlinExpOnlyU ν (y.β s) Vu Vv x +
                    χ (ys.lam ρ * x) * lawRemLhU ν ρ ys Vu Vv x +
                    e * (refF0U ν (y.β s) x - refSdotU ν (y.β s) x) -
                    μ * Vu x + y.cutResU' ν ρ χ F T (Icc s₀ S) s x)
                  (fun x => nonlinExpOnlyV ν (y.β s) Vu Vv x +
                    χ (ys.lam ρ * x) * lawRemLhV ν ρ ys Vu Vv x +
                    ε * ys.yh ν x - e * refSdotV ν (y.β s) x +
                    y.cutResV' ν ρ χ F T (Icc s₀ S) s x) +
                ys.b * e * Ss.sigmaFn (refFaDotU ν (y.β s)) (refFaDotV ν (y.β s)) -
                ys.b * ε * (1 - Ss.deltaG) + e * dsigmaU) ∧
          -- (2) Bounds `(fimiv7:hsbound)` and consequences on `Icc s₀ S`
          ∀ s ∈ Icc s₀ S, ∀ _hβ : βmin ≤ y.β s,
            let ys := y.state s
            let a := ys.a ν
            let e := ys.speedE ν ρ
            let μ := ys.mu ν
            let ε := ys.eps ν ρ
            let Δ := deltaScale M₀ ρ a (y.β s)
            let hs := derivWithin y.h (Icc s₀ S) s
            let c := y.cVelWithin ν s₀ S s
            let Kb := tp.K.eval a + Nb.eval a * tp.Qstar.eval a
            let ς := (tp.CZ.eval a + Kb + tp.CD.eval a) * Δ + ε
            |hs| ≤ Nh.eval a * tp.CZ.eval a * Δ +
                ϑh (y.β s) * (tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a) * Δ +
                Nem.eval a * (e + μ) ∧
            |c| ≤ 2 * a * |ys.b| + |hs| ∧
            |ys.b| ≤ Kb * Δ ∧
            |c| + |hs| ≤ Nς.eval a * ς

/-! ### 27. Lemma `fimiv7:pinderivative` (paper line 25931) -/

/-- **Repaired Lemma `fimiv7:pinderivative` (paper line 25931, static — no dynamics needed).**
Generalizes the lower bound `|I_ω(F_a)| ≥ |d₀| / 2` to arbitrary fixed `d₀ > 0` (paper L25936). -/
def fimiv7_pinderivative_statement' (ν : ℝ) (wPin : ℝ → ℝ) : Prop :=
  1 / 2 ≤ ν → ν < 1 → IsPinWeight wPin →
  (∀ (θ : ℕ) (d₀ : ℝ) (NF : PosPoly), (θ = 0 ∨ θ = 1) → 0 < d₀ →
    ∃ (N : PosPoly) (βstar : ℝ), 1 < βstar ∧
      ∀ β ≥ βstar,
        let a := refA ν β
        let P := refP ν β
        |R10.pinNormDenom wPin P (profW' ν β)| ≥ d₀ / 2 →
        (∀ x ≥ 0, |etaCoord P x| ≤ 1 → |refFaDotV ν β x| ≤ NF.eval a * P ^ (1 + θ)) →
        ∀ (Uu Uv : ℝ → ℝ) (Ssup : ℝ),
          ContinuousOn Uv {x | 0 ≤ x ∧ |etaCoord P x| ≤ 1} →
          (∀ x ≥ 0, |etaCoord P x| ≤ 1 → |Uv x| ≤ Ssup) →
          |refDot (fun β' => refP ν β' * pinFnAt wPin ν β' Uu Uv) β| ≤
            N.eval a * P ^ θ * Ssup) ∧
  (∃ (N : PosPoly) (βstar : ℝ), 1 < βstar ∧
    ∀ β ≥ βstar, ∀ (Uu Uv : ℝ → ℝ) (Ssup : ℝ),
      let a := refA ν β
      let P := refP ν β
      ContinuousOn Uv {x | 0 ≤ x ∧ |etaCoord P x| ≤ 1} →
      (∀ x ≥ 0, |etaCoord P x| ≤ 1 → |Uv x| ≤ Ssup) →
      |refDot (fun β' => refP ν β' * pinFnAt wPin ν β' Uu Uv) β| ≤ N.eval a * Ssup)

/-- The repaired `fimiv7_pinderivative_statement'` directly implies the round-10 statement. -/
theorem fimiv7_pinderivative_statement'_imp (ν : ℝ) (wPin : ℝ → ℝ) :
    fimiv7_pinderivative_statement' ν wPin → fimiv7_pinderivative_statement ν wPin := by
  intro h hν1 hν2 hw
  obtain ⟨h1, h2⟩ := h hν1 hν2 hw
  exact ⟨fun θ NF hθ => h1 θ 1 NF hθ one_pos, h2⟩

/-! ### 28. Lemma `fimiv7:projected` (paper line 25966) -/

/-- **Repaired Lemma `fimiv7:projected` (paper line 25966).**
Repairs `fimiv7_projected_statement` by adding `ChartCtx`, `∃ βstar, βmin ≤ βstar`, and replacing
the hollow existential `∃ dpsiR dphiU dphiV` with the named `dividedH_u'/v'`. -/
def fimiv7_projected_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (R : ℝ) (χ : ℝ → ℝ) : Prop :=
  2 ≤ ρ → 0 < R → IsPhysCutoff R χ →
  ∃ βstar : ℝ, βmin ≤ βstar ∧
    ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
      ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
      (∀ s ∈ Icc s₀ S, βstar ≤ y.β s) →
      ExactGaugeH3 PF ρ χ F T y s₀ S →
      ∀ s ∈ Ioo s₀ S, ∀ hβ : βmin ≤ y.β s,
        let ys := y.state s
        let P := ys.P ν
        let ε := ys.eps ν ρ
        let J := y.factorJ ν ρ s₀ s
        let Ru := ys.remRu PF ρ χ F T hβ
        let Rv := ys.remRv PF ρ χ F T hβ
        let Wu := ys.filtWu PF ρ χ F T hβ
        let Wv := ys.filtWv PF ρ χ F T hβ
        let Hu := dividedH_u' PF ρ χ F T y (Icc s₀ S) s₀ s hβ
        let Hv := dividedH_v' PF ρ χ F T y (Icc s₀ S) s₀ s hβ
        -- `(fimiv7:keq)`
        HasDerivAt y.k (P * (pinFnAt wPin ν (y.β s) Ru Rv - y.k s)) s ∧
        P * (pinFnAt wPin ν (y.β s) Ru Rv - y.k s) = P * pinFnAt wPin ν (y.β s) Wu Wv ∧
        -- Divided `k̄` equation in `(fimiv7:divided)`
        HasDerivAt (fun t => y.k t / y.factorJ ν ρ s₀ t)
          (P * pinFnAt wPin ν (y.β s) (fun x => Wu x / J) (fun x => Wv x / J) - ε * (y.k s / J)) s ∧
        -- Pointwise `(fimiv7:Req)` and `(fimiv7:divided)` for `R` and `R̄` with named `H_t`
        ∀ x : ℝ,
          HasDerivAt (fun t => if ht : βmin ≤ y.β t then (y.state t).remRu PF ρ χ F T ht x else 0)
            (linOpPtU ν (y.β s) Ru Rv x + ε * Ru x + J * Hu x) s ∧
          HasDerivAt (fun t => if ht : βmin ≤ y.β t then (y.state t).remRv PF ρ χ F T ht x else 0)
            (linOpPtV ν (y.β s) Ru Rv x + ε * Rv x + J * Hv x) s ∧
          HasDerivAt (fun t =>
              if ht : βmin ≤ y.β t then (y.state t).remRu PF ρ χ F T ht x / y.factorJ ν ρ s₀ t else 0)
            (linOpPtU ν (y.β s) (fun z => Ru z / J) (fun z => Rv z / J) x + Hu x) s ∧
          HasDerivAt (fun t =>
              if ht : βmin ≤ y.β t then (y.state t).remRv PF ρ χ F T ht x / y.factorJ ν ρ s₀ t else 0)
            (linOpPtV ν (y.β s) (fun z => Ru z / J) (fun z => Rv z / J) x + Hv x) s

/-! ### 29. Lemma `fimiv7:spectral` (paper line 26026) -/

/-- **Repaired Lemma `fimiv7:spectral` (paper line 26026, static — no dynamics needed).**
Strengthens `fimiv7_spectral_statement` by adding the last sentence of paper line 26054:
the `k'`-component `P_s ℓ_s (Φ_j.1)` of `Φ_j` equals `λ_j k_j`. -/
def fimiv7_spectral_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) :
    Prop :=
  ∃ βstar : ℝ, βmin ≤ βstar ∧
    ∀ β (hβ : βmin ≤ β), βstar ≤ β →
      let a := refA ν β
      let P := refP ν β
      let D := PF.coupled β hβ
      let S := PF.five β hβ
      (∀ (u : SemigroupReal.augDom D.ha) (z : ℂ),
        (u : AugSpace a) ≠ 0 → S.augLinOp u = z • (u : AugSpace a) →
        -(a / 32) ≤ z.re → ∃ j ∈ unstableModes, z = (S.eig j : ℂ)) ∧
      (∃ hdomF : (-(refColAt ν β a), (1 : ℂ)) ∈ SemigroupReal.augDom D.ha,
        S.augLinOp ⟨(-(refColAt ν β a), (1 : ℂ)), hdomF⟩ =
          (-(P : ℂ)) • (-(refColAt ν β a), (1 : ℂ))) ∧
      (∀ i ∈ centralModes,
        let ki : ℂ := ((P * S.pinCoeff i / (P - a) : ℝ) : ℂ)
        let vec : AugSpace a := ((S.phi i : H2Space a) - ki • refColAt ν β a, ki)
        ∃ hdom : vec ∈ SemigroupReal.augDom D.ha,
          S.augLinOp ⟨vec, hdom⟩ = (-(a : ℂ)) • vec) ∧
      (∀ j ∈ unstableModes,
        (∃ hdom : S.PhiAug j ∈ SemigroupReal.augDom D.ha,
          S.augLinOp ⟨S.PhiAug j, hdom⟩ = (S.eig j : ℂ) • S.PhiAug j) ∧
        (∀ u : SemigroupReal.augDom D.ha, S.PsiAug j (S.augLinOp u) = (S.eig j : ℂ) * S.PsiAug j u) ∧
        S.PsiAug j (S.PhiAug j) = 1 ∧
        (∀ W k, S.PsiAug j (W, k) = S.psi j W + k * S.psi j (refColAt ν β a)) ∧
        (S.PhiAug j).1 = S.chiX2 j +
          ((S.eig j / (S.eig j + P) * S.pinCoeff j : ℝ) : ℂ) • refColAt ν β a ∧
        (P : ℂ) * S.ellCLM (S.PhiAug j).1 = ((S.eig j * S.kMode j : ℝ) : ℂ))

/-- The repaired `fimiv7_spectral_statement'` directly implies the round-10 statement. -/
theorem fimiv7_spectral_statement'_imp {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) :
    fimiv7_spectral_statement' PF → fimiv7_spectral_statement PF := by
  intro ⟨βstar, hβ, hall⟩
  refine ⟨βstar, hβ, fun β hβm hβs => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hall β hβm hβs
  exact ⟨h1, h2, h3, fun j hj => let ⟨a1, a2, a3, a4, a5, _⟩ := h4 j hj; ⟨a1, a2, a3, a4, a5⟩⟩

/-! ### 30. Lemma `fimiv7:identification` (paper line 26165) -/

/-- **Repaired Lemma `fimiv7:identification` (paper line 26165, static — no dynamics needed).**
Adds `Measurable gu`, `Measurable gv` (no junk `prepFnNorm`) and `Integrable` of all Bochner
integrals in the conclusions. -/
def fimiv7_identification_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData) : Prop :=
  ∃ (σ : ℝ) (βstar : ℝ), 0 < σ ∧ βmin ≤ βstar ∧
    ∀ β (hβ : βmin ≤ β), βstar ≤ β →
      let a := refA ν β
      let P := refP ν β
      let D := PF.coupled β hβ
      let S := PF.five β hβ
      (∀ (ξ : ℝ) (g : H2Space a),
        let z : ℂ := Complex.I * (ξ : ℂ)
        let RAg : H2Space a := (S.resB z (g, 0)).1 + (S.resB z (g, 0)).2 • refColAt ν β a
        Integrable (fun t : ℝ => Complex.exp (-(z * (t : ℂ))) • S.splitKernel t (g, 0)) ∧
        (∫ t : ℝ, Complex.exp (-(z * (t : ℂ))) • S.splitKernel t (g, 0)) = S.resB z (g, 0) ∧
        S.resB z (g, 0) =
          (R10.filterW D.ha wPin P (profW' ν β) (refColAt ν β a) z RAg,
           R10.filterK D.ha wPin P (profW' ν β) z RAg)) ∧
      (∀ q : ℕ, ∃ Nq : PosPoly,
        (∀ (g : H2Space a) (gu gv : ℝ → ℝ),
          Measurable gu → Measurable gv →
          (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gu x : ℂ)) →
          (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gv x : ℂ)) →
          let ng := prepFnNorm a P C.H C.Jsp C.Kout gu gv
          let fY := fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|) * S.augYNorm C.M (S.splitKernel t (g, 0))
          let fX := fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|) * ‖(S.splitKernel t (g, 0)).1‖
          Integrable fY ∧ Integrable fX ∧
          (∫ t : ℝ, fY t) ≤ Nq.eval a / (P * a ^ q) * ng ∧
          (∫ t : ℝ, fX t) ≤ Nq.eval a / (√P * a ^ q) * ng) ∧
        (∀ (h : HSpace a),
          let src := R10.burnSource ν D.prof h
          let fY := fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|) * S.augYNorm C.M (S.splitKernel t (src, 0))
          let fX := fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|) * ‖(S.splitKernel t (src, 0)).1‖
          Integrable fY ∧ Integrable fX ∧
          (∫ t : ℝ, fY t) ≤ Nq.eval a / a ^ q * ‖h‖ ∧
          (∫ t : ℝ, fX t) ≤ Nq.eval a / a ^ q * ‖h‖)) ∧
      (∀ t : ℝ, S.splitKernel t (-(refColAt ν β a), 1) =
        if 0 < t then (Real.exp (-(P * t)) : ℂ) • (-(refColAt ν β a), 1) else 0)

/-! ### 31. Lemma `fimiv7:pair` (paper line 26249) -/

/-- **Repaired Lemma `fimiv7:pair` (paper line 26249).**
Adds `ChartCtx`, `ChartGaugeH1'`, `CoarseTube'`, `IntegrableOn` of the causal pair integral,
and the weighted total variation moment bounds (paper L26259–26260). -/
def fimiv7_pair_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  IsPhysCutoff C.R χ →
  ∀ (θ : ℕ) (M₀ Ng : PosPoly) (tp : CoarseTubeParams) (J' : ℝ),
    (θ = 0 ∨ θ = 1) → 0 ≤ J' →
    ∃ (N : PosPoly) (σ βstar : ℝ), 0 < σ ∧ βmin ≤ βstar ∧
      -- Weighted total variation moments of `d𝖪_pair` (paper L26259)
      (∀ q : ℕ, ∃ Nq : PosPoly,
        ∀ β (hβ : βmin ≤ β), βstar ≤ β →
          let a := refA ν β
          let P := refP ν β
          let S := PF.five β hβ
          let Fa := refColAt ν β a
          (∫ t in Ioi (0 : ℝ), t ^ q * Real.exp (σ * a * t) * Real.exp (-(P * t)) *
            (S.augYNormWithDeriv C.M (-Fa, 1) (-(P : ℂ)) + ‖Fa‖)) + (if q = 0 then 1 else 0) ≤
            Nq.eval a / a ^ q) ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        βstar ≤ y.β s₀ →
        (∀ s ∈ Icc s₀ S, βmin ≤ y.β s) →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        CoarseTube' PF ρ C χ M₀ tp F T y s₀ S →
        ∀ s ∈ Icc s₀ S, ∀ _hβs : βmin ≤ y.β s,
          let ys := y.state s
          let as := ys.a ν
          let Ps := ys.P ν
          let es := ys.speedE ν ρ
          let εs := ys.eps ν ρ
          let Δs := deltaScale M₀ ρ as (y.β s)
          let Est := fun t =>
            if ht : βmin ≤ y.β t then pairDefectE PF ρ χ F T y s₀ s t ht else 0
          let kpair := ∫ r in Icc s₀ s, Real.exp (-(Ps * (s - r))) * Est r
          let WpairU := fun x => -(refFaU ν (y.β s) x * kpair)
          let WpairV := fun x => -(refFaV ν (y.β s) x * kpair)
          let kpair' := Est s - Ps * kpair
          IntegrableOn (fun r => Real.exp (-(Ps * (s - r))) * Est r) (Icc s₀ s) ∧
          Est s = -(εs * (y.k s / y.factorJ ν ρ s₀ s)) ∧
          (∀ t ∈ Icc s₀ S, |refA ν (y.β t) - as| ≤ 1 →
            |Est t| ≤ N.eval as * Ps ^ θ * es * |t - s| * tp.CZ.eval as * Δs +
              (y.state t).eps ν ρ * tp.K.eval (refA ν (y.β t)) *
                deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) ∧
          y0FnNorm as Ps C.M (profEvalE ν (y.β s)) WpairU WpairV + |kpair| + |kpair'| ≤
            N.eval as * (es * Ps ^ ((θ : ℝ) - 1) * tp.CZ.eval as + εs * tp.K.eval as) * Δs +
              N.eval as * Ps ^ (-J') * Δs

/-! ### 32. Lemma `fimiv7:Farow` (paper line 26308) -/

/-- **Repaired Lemma `fimiv7:Farow` (paper line 26308).**
Adds `ChartPathCtx` and `ChartGaugeH1'` to the nearby-path part (so `F_{a,t} - F_{a,s}` obeys
the path FTC along `β' = β e`), adds `Measurable γ`, `Integrable` / `IntegrableOn` for all
integrals, and adds the exact multiplier formulas `(fimiv7:Famultipliers)`. -/
def fimiv7_Farow_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) : Prop :=
  ∃ (σ : ℝ) (βstar : ℝ), 0 < σ ∧ βmin ≤ βstar ∧
    -- Algebraic, resolvent, and multiplier identities `(fimiv7:Faresolvent)`–`(fimiv7:Famultipliers)`
    (∀ β (hβ : βmin ≤ β), βstar ≤ β →
      let a := refA ν β
      let P := refP ν β
      let μ := refMu ν β
      let S := PF.five β hβ
      let Fa := refColAt ν β a
      let F0 : H2Space a := (R10.toLpOU a (fun x => (refF0U ν β x : ℂ)), 0)
      let DF : H2Space a := ((2 * μ : ℝ) : ℂ) • F0 -
        ∑ i ∈ centralModes, (((S.eig i + a : ℝ) : ℂ) * S.psi i Fa) • (S.phi i : H2Space a)
      S.artOp ⟨Fa, S.hFa_dom⟩ = ((2 * a : ℝ) : ℂ) • Fa + DF ∧
      ∀ (ξ : ℝ),
        let z : ℂ := Complex.I * (ξ : ℂ)
        let RAg := fun g : H2Space a => (S.resB z (g, 0)).1 + (S.resB z (g, 0)).2 • Fa
        RAg Fa = (z - (2 * a : ℂ))⁻¹ • (Fa + RAg DF) ∧
        S.resB z (Fa, 0) =
          ((z / ((z + (P : ℂ)) * (z - (2 * a : ℂ)))) • Fa,
           (P : ℂ) / ((z + (P : ℂ)) * (z - (2 * a : ℂ)))) +
          (z - (2 * a : ℂ))⁻¹ • S.resB z (DF, 0)) ∧
    -- Kernel weighted moments for `(F_a, 0)` in `𝒴` and `X²`
    (∀ q : ℕ, ∃ Nq : PosPoly,
      ∀ β (hβ : βmin ≤ β), βstar ≤ β →
        let a := refA ν β
        let P := refP ν β
        let S := PF.five β hβ
        let Fa := refColAt ν β a
        let fY := fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|) * S.augYNorm C.M (S.splitKernel t (Fa, 0))
        let fX := fun t : ℝ => |t| ^ q * Real.exp (σ * a * |t|) * ‖(S.splitKernel t (Fa, 0)).1‖
        Integrable fY ∧ Integrable fX ∧
        (∫ t : ℝ, fY t) ≤ Nq.eval a / a ^ q ∧
        (∫ t : ℝ, fX t) ≤ Nq.eval a * P / a ^ q) ∧
    -- Nearby path costs for `γ(t) F_{a,t}` and `γ(t) Q_t F_{a,t}` along `ChartPathCtx`
    (∀ (M₀ Ng : PosPoly), ∃ (N : PosPoly) (β1 : ℝ), βstar ≤ β1 ∧
      ∀ (y : ChartTraj) (s₀ S : ℝ) (γ : ℝ → ℝ) (γstar : ℝ),
        ChartPathCtx ν ρ y s₀ S →
        β1 ≤ y.β s₀ →
        Measurable γ →
        (∀ t ∈ Icc s₀ S, βmin ≤ y.β t ∧ |γ t| ≤ γstar) →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        ∀ s ∈ Icc s₀ S, ∀ hβs : βmin ≤ y.β s,
          let as := refA ν (y.β s)
          let Ps := refP ν (y.β s)
          let es := (y.state s).speedE ν ρ
          let μs := refMu ν (y.β s)
          let Ss := PF.five (y.β s) hβs
          let nearSet := {t ∈ Icc s₀ S | |refA ν (y.β t) - as| ≤ 1}
          let diffF := fun t =>
            let Ft : H2Space as :=
              (R10.toLpOU as (fun x => (refFaU ν (y.β t) x : ℂ)),
               R10.toLpOU as (fun x => (refFaV ν (y.β t) x : ℂ)))
            ((γ t : ℝ) : ℂ) • (Ft - refColAt ν (y.β s) as)
          let diffQF := fun t =>
            if ht : βmin ≤ y.β t then
              let St := PF.five (y.β t) ht
              let QFt : H2Space as :=
                (R10.toLpOU as (fun x => ((refFaU ν (y.β t) x -
                  St.psiFn .weak (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiU .weak x -
                  St.psiFn .amp (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiU .amp x) : ℂ)),
                 R10.toLpOU as (fun x => ((refFaV ν (y.β t) x -
                  St.psiFn .weak (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiV .weak x -
                  St.psiFn .amp (refFaU ν (y.β t)) (refFaV ν (y.β t)) * St.phiV .amp x) : ℂ)))
              ((γ t : ℝ) : ℂ) • (QFt - Ss.projComp (refColAt ν (y.β s) as))
            else 0
          IntegrableOn (fun t => Ss.augYNorm C.M (Ss.splitKernel (s - t) (diffF t, 0))) nearSet ∧
          IntegrableOn (fun t => ‖(Ss.splitKernel (s - t) (diffF t, 0)).1‖) nearSet ∧
          IntegrableOn (fun t => Ss.augYNorm C.M (Ss.splitKernel (s - t) (diffQF t, 0))) nearSet ∧
          IntegrableOn (fun t => ‖(Ss.splitKernel (s - t) (diffQF t, 0)).1‖) nearSet ∧
          IntegrableOn (fun t => Ss.augYNorm C.M (Ss.causalKernel (s - t) (diffQF t, 0))) nearSet ∧
          IntegrableOn (fun t => ‖(Ss.causalKernel (s - t) (diffQF t, 0)).1‖) nearSet ∧
          (∫ t in nearSet, Ss.augYNorm C.M (Ss.splitKernel (s - t) (diffF t, 0))) ≤
            N.eval as * es * Ps * γstar ∧
          (∫ t in nearSet, ‖(Ss.splitKernel (s - t) (diffF t, 0)).1‖) ≤
            N.eval as * es * Ps ^ (3 / 2 : ℝ) * γstar ∧
          (∫ t in nearSet, Ss.augYNorm C.M (Ss.splitKernel (s - t) (diffQF t, 0))) ≤
            N.eval as * (es * Ps + μs * √Ps) * γstar ∧
          (∫ t in nearSet, ‖(Ss.splitKernel (s - t) (diffQF t, 0)).1‖) ≤
            N.eval as * (es * Ps ^ (3 / 2 : ℝ) + μs * Ps) * γstar ∧
          (∫ t in nearSet, Ss.augYNorm C.M (Ss.causalKernel (s - t) (diffQF t, 0))) ≤
            N.eval as * (es * Ps + μs * √Ps) * γstar ∧
          (∫ t in nearSet, ‖(Ss.causalKernel (s - t) (diffQF t, 0)).1‖) ≤
            N.eval as * (es * Ps ^ (3 / 2 : ℝ) + μs * Ps) * γstar)

/-! ### 33. Lemma `fimiv7:P32` (paper line 26420) -/

/-- **Repaired Lemma `fimiv7:P32` (paper line 26420).**
Adds `ChartCtx`, `ContDiff ℝ 1 F₀ ∧ ContDiff ℝ 1 T₀`, `ChartGaugeH1'`, `CoarseTube'`, and
positivity of `Cstar, S0, Ccap` to part (2) (`fimiv7:P32fields`). Part (1) (`fimiv7:P32profiles`)
remains static as in the paper. -/
def fimiv7_P32_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  IsPhysCutoff C.R χ →
  ∃ (Nprof : PosPoly) (β0 : ℝ), βmin ≤ β0 ∧
    (∀ β ≥ β0, ∀ h : ℝ, |h| ≤ 1 →
      let a := refA ν β
      let P := refP ν β
      let P32 := P ^ (3 / 2 : ℝ)
      let yh := fun x => profW ν β x - (calW β + 2 * h)
      prepFnNorm a P C.H C.Jsp C.Kin (fun x => refF0U ν β x / P32) (fun _ => 0) +
        prepFnNorm a P C.H C.Jsp C.Kin (fun x => refSdotU ν β x / P32)
          (fun x => refSdotV ν β x / P32) +
        prepFnNorm a P C.H C.Jsp C.Kin (fun _ => 0) (fun x => yh x / P32) ≤
        Nprof.eval a ∧
      ∀ x ≥ 0, |refF0U ν β x| + |refSdotU ν β x| + |refSdotV ν β x| + |yh x| ≤
        Nprof.eval a * P ^ 2 * (1 + x) ^ 2) ∧
    ∀ (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap : ℝ) (tp : CoarseTubeParams),
      0 < Cstar → 4 ≤ S0 → 0 < Ccap →
      ∃ (N : PosPoly) (βstar : ℝ), β0 ≤ βstar ∧
        ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
          ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
          ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
          βstar ≤ y.β s₀ →
          (∀ s ∈ Icc s₀ S, βmin ≤ y.β s) →
          ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
          RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ S →
          ExactGaugeH3 PF ρ χ F T y s₀ S →
          CoarseTube' PF ρ C χ M₀ tp F T y s₀ S →
          ∀ s ∈ Icc s₀ S, ∀ hβ : βmin ≤ y.β s,
            let ys := y.state s
            let a := ys.a ν
            let P := ys.P ν
            let Δ := deltaScale M₀ ρ a (y.β s)
            let sc := P ^ (3 / 2 : ℝ) * Δ
            let Vu := ys.cutVu ν ρ χ F
            let Vv := ys.cutVv ν ρ χ T
            let Wu := ys.filtWu PF ρ χ F T hβ
            let Wv := ys.filtWv PF ρ χ F T hβ
            let Ru := ys.remRu PF ρ χ F T hβ
            let Rv := ys.remRv PF ρ χ F T hβ
            prepFnNorm a P C.H C.Jsp C.Kin (fun x => Vu x / sc) (fun x => Vv x / sc) +
              prepFnNorm a P C.H C.Jsp C.Kin (fun x => Vu x / sc) (fun _ => 0) +
              prepFnNorm a P C.H C.Jsp C.Kin (fun x => Wu x / sc) (fun x => Wv x / sc) +
              prepFnNorm a P C.H C.Jsp C.Kin (fun x => Ru x / sc) (fun x => Rv x / sc) ≤
              N.eval a * (1 + tp.Qstar.eval a + tp.K.eval a) ∧
            ∀ x ≥ 0, |Vu x| + |Vv x| + |Wu x| + |Wv x| + |Ru x| + |Rv x| ≤
              N.eval a * (1 + tp.Qstar.eval a + tp.K.eval a) * P ^ 2 * Δ * (1 + x) ^ 2

/-! ### 34. Lemma `fimiv7:cutprepared` (paper line 26535) -/

/-- **Repaired Lemma `fimiv7:cutprepared` (paper line 26535).**
Bounds the exact paper-faithful `cutResU'/V'`, adds `ChartCtx`, `ContDiff ℝ 1 F₀ ∧ ContDiff ℝ 1 T₀`,
`ChartGaugeH1'`, and the `cutresv6:small` regional hypotheses needed for the Gaussian term. -/
def fimiv7_cutprepared_statement' (ν : ℝ) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  1 / 2 ≤ ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ →
  ∀ (M₀ Ng Nδ Nn Ngi Ngrad : PosPoly) (Cstar CF S0 Ccap m m1 H' : ℝ),
    0 < Cstar → 0 < CF → 4 ≤ S0 → 0 < Ccap → 0 ≤ m1 → m1 < C.Jsp + 1 → 0 < H' →
    ∃ βstar : ℝ, 1 < βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ S →
        (∀ s ∈ Icc s₀ S,
          let ys := y.state s
          let a := ys.a ν
          let P := ys.P ν
          let B := ys.B ρ
          let Δ := deltaScale M₀ ρ a (y.β s)
          let δ := Nδ.eval a * Δ
          let bh := cutPoint C.Kh P
          (∀ x ∈ stripSet P C.M,
            |ys.rawZu ν ρ F x| + |ys.rawZv ν ρ T x| ≤ Nn.eval a * Δ) ∧
          (∀ x ∈ Icc bh (4 * ys.Xi ρ C.R),
            let E0 := profEvalE ν (y.β s) x * Real.exp (lawQB ρ B (ys.yh ν x))
            ys.fullFuel ν ρ F x ≤ Cstar * a * δ ^ 2 * P ^ (-C.Jf) * E0⁻¹ * √(bh / x) ∧
            -(Nn.eval a * δ * √(x / bh)) ≤ ys.rawZv ν ρ T x ∧
            ys.rawZv ν ρ T x ≤ 2 * δ) ∧
          (∀ X : ℝ, ys.q * ν * F (y.τ s) X ≤ CF * y.β s) ∧
          ∀ x ∈ Icc (ys.Xi ρ C.R) (2 * ys.Xi ρ C.R),
            |deriv (ys.rawZu ν ρ F) x| ≤ Ngrad.eval a * P ^ m * (1 + x) ^ m1) →
        (∀ x ∈ Icc 0 (cutPoint (-C.Kc) ((y.state s₀).P ν)),
          let ys₀ := y.state s₀
          let a₀ := ys₀.a ν
          let P₀ := ys₀.P ν
          let μ₀ := ys₀.mu ν
          let Δ₀ := deltaScale M₀ ρ a₀ (y.β s₀)
          gwNu a₀ ν x * |deriv (ys₀.rawZu ν ρ F) x| ≤ Ngi.eval a₀ * μ₀ * P₀ * Δ₀ ∧
          gw a₀ x * |deriv (ys₀.rawZv ν ρ T) x| ≤ Ngi.eval a₀ * Δ₀) →
        (∀ x ∈ stripSet ((y.state s₀).P ν) C.M,
          |deriv ((y.state s₀).rawZu ν ρ F) x| + |deriv ((y.state s₀).rawZv ν ρ T) x| ≤
            Ngi.eval ((y.state s₀).a ν) * (y.state s₀).P ν *
              deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀)) →
        (∀ x ≥ cutPoint C.Kh ((y.state s₀).P ν),
          |deriv ((y.state s₀).fullFuel ν ρ F) x| ≤
            Ngi.eval ((y.state s₀).a ν) * y.β s₀ *
              ((y.state s₀).P ν + (y.state s₀).a ν * x)) →
        ∀ s ∈ Icc s₀ S,
          prepFnNorm ((y.state s).a ν) ((y.state s).P ν) C.H C.Jsp C.Kin
            (y.cutResU' ν ρ χ F T (Icc s₀ S) s) (y.cutResV' ν ρ χ F T (Icc s₀ S) s) ≤
            ((y.state s).P ν) ^ (-H')

/-! ### 35. Theorem `fimiv7:interior` (paper line 26625) -/

/-- **Repaired Theorem `fimiv7:interior` (paper line 26625).**
Repairs `fimiv7_interior_statement` by:
- replacing the unconstrained universally quantified `HJ_u, HJ_v` with the named
  `frozenForcingF'` (built from `dividedH_u'/v'` and `defectJstU/V`),
- adding `ChartCtx`, `ContDiff ℝ 1 F₀ ∧ ContDiff ℝ 1 T₀`, `ChartGaugeH1'`, `CoarseTube'`,
- using exact `cutResU'/V'` and asserting `IntegrableOn` of the Bochner integral. -/
def fimiv7_interior_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  IsPhysCutoff C.R χ →
  ∀ (M₀ Ng Nδ Nn : PosPoly) (Cstar S0 Ccap H' : ℝ) (tp : CoarseTubeParams),
    0 < Cstar → 4 ≤ S0 → 0 < Ccap → 0 < H' →
    ∃ (Nθ : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
      (Tendsto (fun β =>
          let y0 : ChartState := ⟨β, C.Kminus, 0, 0, 0⟩
          interiorTheta ν ρ M₀ Nθ H' y0) atTop (𝓝 0)) ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βstar ≤ y.β s₀ →
        (∀ s ∈ Icc s₀ S, βmin ≤ y.β s) →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ S →
        ExactGaugeH3 PF ρ χ F T y s₀ S →
        CoarseTube' PF ρ C χ M₀ tp F T y s₀ S →
        (∀ s ∈ Icc s₀ S,
          prepFnNorm ((y.state s).a ν) ((y.state s).P ν) C.H C.Jsp C.Kin
            (y.cutResU' ν ρ χ F T (Icc s₀ S) s) (y.cutResV' ν ρ χ F T (Icc s₀ S) s) ≤
            ((y.state s).P ν) ^ (-H')) →
        ∀ s ∈ Icc s₀ S, ∀ hβs : βmin ≤ y.β s,
          let ys := y.state s
          let as := ys.a ν
          let Ps := ys.P ν
          let Δs := deltaScale M₀ ρ as (y.β s)
          let Ss := PF.five (y.β s) hβs
          let Js := y.factorJ ν ρ s₀ s
          let fInt : ℝ → AugSpace as := fun t =>
            if ht : βmin ≤ y.β t then
              Ss.splitKernel (s - t) (frozenForcingF' PF ρ χ F T y (Icc s₀ S) s₀ s t hβs ht)
            else 0
          let intOut : AugSpace as := ∫ t in Icc s₀ S, fInt t
          let atomK' : ℂ := ((pairDefectE PF ρ χ F T y s₀ s s hβs : ℝ) : ℂ)
          let kDeriv : ℂ := (Ps : ℂ) * Ss.ellCLM intOut.1 + atomK'
          IntegrableOn fInt (Icc s₀ S) ∧
          Js * Ss.augYNormWithDeriv C.M intOut kDeriv ≤
            interiorTheta ν ρ M₀ Nθ H' ys * tp.frakC as * Δs ∧
          Js * ‖intOut.1‖ ≤
            interiorTheta ν ρ M₀ Nθ H' ys * tp.frakC as * Ps * Δs

/-! ### 36. Lemma `fimiv7:residues` (paper line 26734) -/

/-- **Repaired Lemma `fimiv7:residues` (paper line 26734, static — no dynamics needed).**
Adds `Measurable gu`, `Measurable gv` so `prepFnNorm` has no non-measurable junk values. -/
def fimiv7_residues_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData) : Prop :=
  ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
    ∀ β (hβ : βmin ≤ β), βstar ≤ β →
      let a := refA ν β
      let P := refP ν β
      let D := PF.coupled β hβ
      let S := PF.five β hβ
      ∀ (g : H2Space a) (gu gv : ℝ → ℝ) (h : HSpace a),
        Measurable gu → Measurable gv →
        (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gu x : ℂ)) →
        (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gv x : ℂ)) →
        let ng := prepFnNorm a P C.H C.Jsp C.Kout gu gv
        let Crh := R10.burnSource ν D.prof h
        (∀ j ∈ ({ModeIdx.frame1, ModeIdx.frame2} : Finset ModeIdx),
          let obsPhi := R10.y0Norm D.ha D.prof P C.M (S.chiX2 j) +
            |S.pinCoeff j| + |S.eig j * S.kMode j|
          S.augYNormWithDeriv C.M (S.PsiAug j (g, 0) • S.PhiAug j)
              ((S.eig j : ℂ) * S.PsiAug j (g, 0) * (S.kMode j : ℂ)) ≤ N.eval a / P * ng ∧
          S.augYNormWithDeriv C.M (S.PsiAug j (Crh, 0) • S.PhiAug j)
              ((S.eig j : ℂ) * S.PsiAug j (Crh, 0) * (S.kMode j : ℂ)) ≤ N.eval a * ‖h‖ ∧
          ‖S.psi j g‖ * obsPhi ≤ N.eval a / P * ng ∧
          ‖S.psi j Crh‖ * obsPhi ≤ N.eval a * ‖h‖) ∧
        S.augYNormWithDeriv C.M (S.PsiAug .fast (g, 0) • S.PhiAug .fast)
            ((S.eig .fast : ℂ) * S.PsiAug .fast (g, 0) * (S.kMode .fast : ℂ)) ≤
          N.eval a * P * ng ∧
        S.augYNormWithDeriv C.M (S.PsiAug .fast (Crh, 0) • S.PhiAug .fast)
            ((S.eig .fast : ℂ) * S.PsiAug .fast (Crh, 0) * (S.kMode .fast : ℂ)) ≤
          N.eval a * P ^ 2 * ‖h‖

/-- The round-10 `fimiv7_residues_statement` implies `fimiv7_residues_statement'`. -/
theorem fimiv7_residues_statement_imp' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData) :
    fimiv7_residues_statement PF C → fimiv7_residues_statement' PF C := by
  intro ⟨N, βstar, hβ, hall⟩
  exact ⟨N, βstar, hβ, fun β hβm hβs g gu gv h _ _ => hall β hβm hβs g gu gv h⟩

/-! ### 37. Lemma `fimiv7:reduced` (paper line 26785) -/

/-- **Repaired Lemma `fimiv7:reduced` (paper line 26785, static — no dynamics needed).**
Adds `Measurable gu`, `Measurable gv` and includes the `z = λ_j` point (`S_j = S.reducedRes j`)
alongside `|z - λ_j| ≤ ε a / 2` (`z ≠ λ_j`). -/
def fimiv7_reduced_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData) : Prop :=
  ∃ (ε : ℝ) (N : PosPoly) (βstar : ℝ), 0 < ε ∧ βmin ≤ βstar ∧
    ∀ β (hβ : βmin ≤ β), βstar ≤ β →
      let a := refA ν β
      let P := refP ν β
      let D := PF.coupled β hβ
      let S := PF.five β hβ
      ∀ j ∈ ({ModeIdx.frame1, ModeIdx.frame2} : Finset ModeIdx),
        let Pij := rieszP D.res (S.eig j : ℂ) (S.rad j)
        let Qj := ContinuousLinearMap.id ℂ (H2Space a) - Pij
        -- Bound at `z = λ_j` (`S_j = S.reducedRes j`)
        ‖S.reducedRes j‖ ≤ N.eval a ∧
        (∀ (g : H2Space a) (gu gv : ℝ → ℝ),
          Measurable gu → Measurable gv →
          (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gu x : ℂ)) →
          (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gv x : ℂ)) →
          let ng := prepFnNorm a P C.H C.Jsp C.Kout gu gv
          R10.y0Norm D.ha D.prof P C.M
              (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (S.reducedRes j g)) +
            ‖R10.pinX D.ha wPin P (profW' ν β) (S.reducedRes j g)‖ ≤ N.eval a * P⁻¹ * ng ∧
          R10.y0Norm D.ha D.prof P C.M
              (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (Pij g)) +
            ‖R10.pinX D.ha wPin P (profW' ν β) (Pij g)‖ ≤ N.eval a * P⁻¹ * ng) ∧
        -- Bound on the punctured disc `|z - λ_j| ≤ ε a / 2`, `z ∈ nonEig`
        ∀ (z : ℂ), ‖z - (S.eig j : ℂ)‖ ≤ ε * a / 2 →
          z ∈ nonEig D.linOp →
          let Rred := D.res z * Qj
          ‖Rred‖ ≤ N.eval a ∧
          ∀ (g : H2Space a) (gu gv : ℝ → ℝ),
            Measurable gu → Measurable gv →
            (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gu x : ℂ)) →
            (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gv x : ℂ)) →
            let ng := prepFnNorm a P C.H C.Jsp C.Kout gu gv
            R10.y0Norm D.ha D.prof P C.M
                (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (Rred g)) +
              ‖R10.pinX D.ha wPin P (profW' ν β) (Rred g)‖ ≤ N.eval a * P⁻¹ * ng

/-! ### 38. Corollary `fimiv7:lambda2` (paper line 26822) — as in the paper (static) -/

/-- **Corollary `fimiv7:lambda2` (paper line 26822, static — no dynamics needed).**
The round-10 statement `fimiv7_lambda2_statement` already matches the paper in full. -/
abbrev fimiv7_lambda2_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData) : Prop :=
  fimiv7_lambda2_statement PF C

/-! ### 39. Proposition `fimiv7:unstableODE` (paper line 26881) -/

/-- **Repaired Proposition `fimiv7:unstableODE` (paper line 26881).**
Repairs `fimiv7_unstableODE_statement` by:
- adding `ChartCtx`, `∃ βstar, βmin ≤ βstar`,
- eliminating the hollow existential `∃ γj LdotSjR` and free parameters `dpsiR, dphiU/V, HJ_u/v`
  via our named `modeGamma`, `modeLdotSjR`, `dividedH_u'/v'`, and `frozenForcingF'`,
- including the explicit row-derivative identity `(fimiv7:rowderivative)` and `IntegrableOn` in
  `(fimiv7:split)`. -/
def fimiv7_unstableODE_statement' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (R : ℝ) (χ : ℝ → ℝ) : Prop :=
  2 ≤ ρ → 0 < R → IsPhysCutoff R χ →
  ∃ βstar : ℝ, βmin ≤ βstar ∧
    ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
      ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
      (∀ s ∈ Icc s₀ S, βstar ≤ y.β s) →
      ExactGaugeH3 PF ρ χ F T y s₀ S →
      ∀ s ∈ Ioo s₀ S, ∀ hβs : βmin ≤ y.β s,
        let ys := y.state s
        let as := refA ν (y.β s)
        let Ss := PF.five (y.β s) hβs
        let Js := y.factorJ ν ρ s₀ s
        let barRu := fun x => ys.remRu PF ρ χ F T hβs x / Js
        let barRv := fun x => ys.remRv PF ρ χ F T hβs x / Js
        let zeta := fun j t =>
          if ht : βmin ≤ y.β t then
            (PF.five (y.β t) ht).psiFn j
              (fun x => (y.state t).remRu PF ρ χ F T ht x / y.factorJ ν ρ s₀ t)
              (fun x => (y.state t).remRv PF ρ χ F T ht x / y.factorJ ν ρ s₀ t)
          else 0
        let barState := fun t =>
          if ht : βmin ≤ y.β t then
            let Jt := y.factorJ ν ρ s₀ t
            let Wx : H2Space as :=
              (R10.toLpOU as (fun x => ((y.state t).filtWu PF ρ χ F T ht x / Jt : ℂ)),
               R10.toLpOU as (fun x => ((y.state t).filtWv PF ρ χ F T ht x / Jt : ℂ)))
            (Wx, ((y.k t / Jt : ℝ) : ℂ))
          else (0, 0)
        let fCausal : ℝ → AugSpace as := fun t =>
          if ht : βmin ≤ y.β t then
            Ss.causalKernel (s - t) (frozenForcingF' PF ρ χ F T y (Icc s₀ S) s₀ s t hβs ht)
          else 0
        -- `(fimiv7:zetaODE)` and `(fimiv7:rowderivative)` for `j ∈ {1, 2, f}` (named, no existentials)
        (∀ j ∈ unstableModes,
          psiDotFn PF (y.β s) j barRu barRv =
            -(modeGamma PF (y.β s) j * zeta j s) + modeLdotSjR PF (y.β s) hβs j barRu barRv ∧
          HasDerivAt (zeta j)
            (Ss.eig j * zeta j s +
              Ss.psiFn j (dividedH_u' PF ρ χ F T y (Icc s₀ S) s₀ s hβs)
                (dividedH_v' PF ρ χ F T y (Icc s₀ S) s₀ s hβs) +
              ys.speedE ν ρ * psiDotFn PF (y.β s) j barRu barRv) s) ∧
        -- `(fimiv7:split)` with integrability
        IntegrableOn fCausal (Icc s₀ s) ∧
        barState s =
          Ss.augSemigroup (s - s₀) (Ss.projStable (barState s₀)) +
          (∫ t in Icc s₀ s, fCausal t) +
          ∑ j ∈ unstableModes, ((zeta j s : ℝ) : ℂ) • Ss.PhiAug j

/-! ### 40. Lemma `fimiv7:initial` (paper line 26920) -/

/-- **Repaired Lemma `fimiv7:initial` (paper line 26920).**
Adds parameter assumptions, `ChartPathCtx` (so `β' = β e` and `K' = -A μ K` hold on `[s₀, S]`),
and `ChartGaugeH1'`. -/
def fimiv7_initial_statement' (ν : ℝ) (ρ : ℕ) (Kminus Kplus : ℝ) : Prop :=
  1 / 2 ≤ ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → 0 < Kminus → Kminus ≤ Kplus →
  ∀ (M₀ Ng : PosPoly) (b : ℝ), 0 < b →
    ∃ βstar : ℝ, 1 < βstar ∧
      ∀ (y : ChartTraj) (s₀ S : ℝ),
        ChartPathCtx ν ρ y s₀ S →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ Kminus Kplus M₀ Ng y s₀ S →
        ∀ s ∈ Icc s₀ S,
          deltaScale M₀ ρ (refA ν (y.β s₀)) (y.β s₀) *
            y.factorJ ν ρ s₀ s * Real.exp (-(b * refA ν (y.β s) * (s - s₀))) ≤
          deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)

end ThermoBlowup.Dyn
