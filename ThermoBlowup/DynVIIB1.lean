/-
Copyright (c) 2026. All rights reserved.

# Track EVIIB (Part 1): Core Spectral, Semigroup, Laplace, Observed-Kernel, and Reduced-Resolvent Results

Delivers 4 of the 19 Part VIIB repaired statements from `DynStmtR5.lean`:
- `#54` `uc8_trick_of`    (`uc8:trick`,   `DynStmtR5.uc8_trick_statement'`)   — from `fimiv7:spectral` alone!
- `#42` `uc8_laplace_of`  (`uc8:laplace`, `DynStmtR5.uc8_laplace_statement'`) — from `fimiv7:spectral` alone!
- `#43` `uc8_rawobs_of`   (`uc8:rawobs`,  `DynStmtR5.uc8_rawobs_statement'`)  — from `fimiv7:spectral` + `Need.artificialv4_fullkernel`
- `#44` `uc8_Sj_of`       (`uc8:Sj`,      `DynStmtR5.uc8_Sj_statement'`)      — chains `uc8_laplace_of`, `uc8_rawobs_of` + `Need.frozenallv4_five` + `Need.frozenallv4_kernel`

Also defines the shared `Need.*` predicates for uncounted Part III–IV results and `PF`-spectral
alignment, plus reusable `L²`-average helpers (`y0Norm_integral_le`, `y0Norm_aestronglyMeasurable`).
-/
import ThermoBlowup.DynStmtR5
import ThermoBlowup.RieszLaurent
import ThermoBlowup.ReducedResolvent
import ThermoBlowup.FrozenEvolution
import ThermoBlowup.AmpGamma
import ThermoBlowup.ActualB21

open Real Set Filter Topology MeasureTheory Complex Metric
open ThermoBlowup.Dyn ThermoBlowup.Sectorial ThermoBlowup.SemigroupReal

namespace ThermoBlowup.Dyn.VIIB

/-! ### 1. Literal `Need.*` predicates for Part IV spectral & kernel theorems on `PF` -/

namespace Need

/-- **Theorem `frozenallv4:five` (`paper.txt` lines 8927–8947) aligned with `PF`**:
the five eigenvalues of `𝓛_β` in `Re z ≥ -a / 32` satisfy the paper's exact asymptotics
(`λ_s ~ -a⁴/((1-ν)P)`, `λ_amp ~ ν⁻¹ μ`, `λ_1/a → 1`, `λ_2/a → 2`, `λ_f/P² = Ω₁ + O(N(a)/P)`
with `Ω₁ > 0`) and Riesz projection bounds `‖Π_s‖ + ‖Π_amp‖ + ‖Π_1‖ + ‖Π_2‖ ≤ N(a)`, `‖Π_f‖ ≤ C`.
(Proved for the constructed family in `SpecChain10.frozenallv4_five_family` for `1 < ν⁻¹ < 1 + ε_*`;
Track E0 aligns `canonPF` with it.) -/
def frozenallv4_five {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) : Prop :=
  ∃ (Ω₁ C : ℝ) (N : PosPoly) (βstar : ℝ),
    0 < Ω₁ ∧ 0 < C ∧ βmin ≤ βstar ∧
    ∀ β (hβ : βmin ≤ β), βstar ≤ β →
      let a := refA ν β
      let P := refP ν β
      let μ := refMu ν β
      let D := PF.coupled β hβ
      let S := PF.five β hβ
      -- Weak eigenvalue asymptotic: `λ_s = -a⁴/((1-ν)P) (1 + o(1))` and inside `Re z > -a/32`
      S.eig .weak ≤ -(a ^ 4 / (2 * (1 - ν) * P)) ∧
      -(2 * a ^ 4 / ((1 - ν) * P)) ≤ S.eig .weak ∧
      -(a / 32) < S.eig .weak ∧
      -- Amplitude eigenvalue asymptotic: `λ_amp = ν⁻¹ μ (1 + o(1))`
      0 < S.eig .amp ∧
      S.eig .amp ≤ 2 * ν⁻¹ * μ ∧
      -(a / 32) < S.eig .amp ∧
      -- Frame eigenvalues: `λ_1 / a → 1`, `λ_2 / a → 2` (quantitative window for `β ≥ βstar`)
      9 / 10 * a ≤ S.eig .frame1 ∧ S.eig .frame1 ≤ 11 / 10 * a ∧
      18 / 10 * a ≤ S.eig .frame2 ∧ S.eig .frame2 ≤ 22 / 10 * a ∧
      -- Fast eigenvalue: `|λ_f / P² - Ω₁| ≤ N(a) / P`
      |S.eig .fast / P ^ 2 - Ω₁| ≤ N.eval a / P ∧
      -- Riesz projection bounds
      ‖rieszP D.res (S.eig .weak : ℂ) (S.rad .weak)‖ +
        ‖rieszP D.res (S.eig .amp : ℂ) (S.rad .amp)‖ +
        ‖rieszP D.res (S.eig .frame1 : ℂ) (S.rad .frame1)‖ +
        ‖rieszP D.res (S.eig .frame2 : ℂ) (S.rad .frame2)‖ ≤ N.eval a ∧
      ‖rieszP D.res (S.eig .fast : ℂ) (S.rad .fast)‖ ≤ C

/-- **Corollary `frozenallv4:kernel` (`paper.txt` lines 9060–9063) for the artificial field kernel `K_𝒜`**:
the `L¹` operator-norm bound `∫_0^∞ ‖K_𝒜(t) g‖_{X²} dt ≤ N(a) ‖g‖_{X²}` (from `K_Q` in `X²`
plus the explicit central decay `1_{t≥0} e^{-a t} Π`). -/
def frozenallv4_kernel {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) : Prop :=
  ∃ (N : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
    ∀ β (hβ : βmin ≤ β), βstar ≤ β →
      let a := refA ν β
      let S := PF.five β hβ
      ∀ g : H2Space a,
        IntegrableOn (fun t : ℝ => ‖S.fieldKernelA t g‖) (Ioi (0 : ℝ)) ∧
        (∫ t in Ioi (0 : ℝ), ‖S.fieldKernelA t g‖) ≤ N.eval a * ‖g‖

/-- **Corollary `artificialv4:fullkernel` (`paper.txt` lines 17642–17663 & 27488–27492)**:
weighted `L¹` and pointwise bounds on the filtered kernel `(W, k, k')(t)` of `B_s` at filter rate `P`,
the raw burning pin `ℓ K_𝒜(t) C_r h`, and the scaling column observation bound `‖F_a‖_{Y₀} ≤ N(a) P`. -/
def artificialv4_fullkernel {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData) : Prop :=
  2 / 3 ≤ ν → ν < 1 →
  ∃ (c b : ℝ) (N : PosPoly) (βstar : ℝ), 0 < c ∧ 0 < b ∧ βmin ≤ βstar ∧
    ∀ β (hβ : βmin ≤ β), βstar ≤ β →
      let a := refA ν β
      let P := refP ν β
      let D := PF.coupled β hβ
      let S := PF.five β hβ
      let Fobs := fun t (g : H2Space a) =>
        let out := S.splitKernel t (g, 0)
        let k' := (P : ℂ) * S.ellCLM out.1
        R10.y0Norm D.ha D.prof P C.M out.1 + ‖out.2‖ + ‖k'‖
      -- `‖F_a‖_{Y₀} ≤ N(a) P` (paper line 17685, 27489)
      R10.y0Norm D.ha D.prof P C.M (refColAt ν β a) ≤ N.eval a * P ∧
      -- Prepared source filtered bounds
      (∀ (g : H2Space a) (gu gv : ℝ → ℝ),
        (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gu x : ℂ)) →
        (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gv x : ℂ)) →
        IsPrepFinite P C.Jsp C.Kout gu gv →
        let ng := prepFnNorm a P C.H C.Jsp C.Kout gu gv
        Integrable (fun t : ℝ => Real.exp (c * a * |t|) * Fobs t g) ∧
        ∀ t : ℝ, t ≠ 0 →
          (∫ s : ℝ, Real.exp (c * a * |s|) * Fobs s g) +
            |t| * Real.exp (b * a * |t|) * Fobs t g ≤ N.eval a / P * ng) ∧
      -- Burning source filtered bounds and raw burning pin bound
      (∀ h : HSpace a,
        let src := R10.burnSource ν D.prof h
        Integrable (fun t : ℝ => Real.exp (c * a * |t|) * Fobs t src) ∧
        (∀ t : ℝ, t ≠ 0 →
          (∫ s : ℝ, Real.exp (c * a * |s|) * Fobs s src) +
            |t| * Real.exp (b * a * |t|) * Fobs t src ≤ N.eval a * ‖h‖) ∧
        Integrable (fun t : ℝ => Real.exp (c * a * |t|) * ‖S.ellCLM (S.fieldKernelA t src)‖) ∧
        ∀ t : ℝ, t ≠ 0 →
          (∫ s : ℝ, Real.exp (c * a * |s|) * ‖S.ellCLM (S.fieldKernelA s src)‖) +
            |t| * Real.exp (b * a * |t|) * ‖S.ellCLM (S.fieldKernelA t src)‖ ≤
            N.eval a / P * ‖h‖)

end Need

/-! ### 2. Core spectral & semigroup helpers (from `fimiv7:spectral` alone) -/

section CoreSpectral

/-- Uniqueness of two-sided resolvents on an arbitrary set `U`. -/
lemma resolvent_eq_of_isResolventOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R₁ R₂ : ℂ → E →L[ℂ] E}
    (H₁ : IsResolventOn T U R₁) (H₂ : IsResolventOn T U R₂) {z : ℂ} (hz : z ∈ U) :
    R₁ z = R₂ z := by
  ext x
  let u : D := ⟨R₂ z x, H₂.mem z hz x⟩
  have hr : z • (u : E) - T u = x := H₂.right z hz x
  have hl : R₁ z (z • (u : E) - T u) = (u : E) := H₁.left z hz u
  rw [hr] at hl
  exact hl

/-- `S.resB` inherits compactness, holomorphy, and openness of `nonEig S.augLinOp` from
`SemigroupReal.augmented_isSectorial_nonEig`. -/
lemma resB_compact_holo_open {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D) :
    (∀ z ∈ nonEig S.augLinOp, IsCompactOperator (S.resB z)) ∧
    DifferentiableOn ℂ S.resB (nonEig S.augLinOp) ∧
    IsOpen (nonEig S.augLinOp) := by
  obtain ⟨RB, ω', θ', M', hS', hc', hd', hU'⟩ :=
    SemigroupReal.augmented_isSectorial_nonEig D.ha D.hν1 D.hν2 D.prof.Vm D.prof.Bm
      (D.prof.Cm (ν := ν) (by linarith [D.hν1])) (D.prof.Rm (ν := ν) (by linarith [D.hν1]))
      D.hres_open D.hres D.hres_cpt 0 S.centralRad (a : ℂ) S.ellCLM
      ⟨refColAt ν β a, S.hFa_dom⟩ (refP ν β : ℂ)
  have heq : EqOn S.resB RB (nonEig S.augLinOp) := fun z hz =>
    resolvent_eq_of_isResolventOn S.hresB.resolvent hS'.resolvent hz
  refine ⟨fun z hz => by rw [heq hz]; exact hc' z, hd'.congr heq, hU'⟩

/-- From `S.augLinOp (-F_a, 1) = -P • (-F_a, 1)` (part 2 of `fimiv7:spectral`), we immediately
obtain the exact normalization `S.ellCLM (refColAt ν β a) = 1`. -/
lemma ellCLM_refColAt_eq_one {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D)
    (hFeig : ∃ hdomF : (-(refColAt ν β a), (1 : ℂ)) ∈ SemigroupReal.augDom D.ha,
      S.augLinOp ⟨(-(refColAt ν β a), (1 : ℂ)), hdomF⟩ =
        (-(refP ν β : ℂ)) • (-(refColAt ν β a), (1 : ℂ))) :
    S.ellCLM (refColAt ν β a) = 1 := by
  obtain ⟨hdomF, heq⟩ := hFeig
  have hsnd := congrArg Prod.snd heq
  change (SemigroupReal.frozenBComplex S.artOp S.ellCLM ⟨refColAt ν β a, S.hFa_dom⟩
    (refP ν β : ℂ) ⟨(-(refColAt ν β a), (1 : ℂ)), hdomF⟩).2 =
    (-(refP ν β : ℂ)) * 1 at hsnd
  rw [SemigroupReal.frozenBComplex_apply] at hsnd
  simp only [map_neg, mul_neg, mul_one] at hsnd
  have hPne : (refP ν β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr S.hP_pos.ne'
  have h1 : (refP ν β : ℂ) * S.ellCLM (refColAt ν β a) = (refP ν β : ℂ) * 1 := by
    linear_combination -hsnd
  exact mul_left_cancel₀ hPne h1

/-- Biorthogonality of the augmented unstable eigenpairs `(Φ_j, Ψ_i)`. -/
lemma PsiAug_PhiAug {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D) (i j : ModeIdx) :
    S.PsiAug i (S.PhiAug j) = if i = j then 1 else 0 := by
  unfold FiveModeData.PsiAug FiveModeData.PhiAug
  simp only [ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_snd', sub_add_cancel]
  exact S.hbiorth i j

/-- `S.projUnstable` is idempotent. -/
lemma projUnstable_mul_self {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D) :
    S.projUnstable * S.projUnstable = S.projUnstable := by
  refine ContinuousLinearMap.ext fun x => ?_
  change S.projUnstable (S.projUnstable x) = S.projUnstable x
  unfold FiveModeData.projUnstable
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, map_sum, map_smul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_eq_single j]
  · simp [PsiAug_PhiAug]
  · intro i _ hij
    simp [PsiAug_PhiAug, hij.symm]
  · intro hj'; exact absurd hj hj'

/-- Every `S.PhiAug j` (`j ∈ unstableModes`) is fixed by `S.projUnstable`. -/
lemma projUnstable_PhiAug {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D)
    {j : ModeIdx} (hj : j ∈ unstableModes) :
    S.projUnstable (S.PhiAug j) = S.PhiAug j := by
  unfold FiveModeData.projUnstable
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply]
  rw [Finset.sum_eq_single j]
  · simp [PsiAug_PhiAug]
  · intro i _ hij
    simp [PsiAug_PhiAug, hij]
  · intro hj'; exact absurd hj hj'

/-- `S.PsiAug j` annihilates `S.projStable x`. -/
lemma PsiAug_projStable {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D)
    {j : ModeIdx} (hj : j ∈ unstableModes) (x : AugSpace a) :
    S.PsiAug j (S.projStable x) = 0 := by
  unfold FiveModeData.projStable FiveModeData.projUnstable
  simp only [sub_apply, ContinuousLinearMap.id_apply,
    sum_apply, ContinuousLinearMap.smulRight_apply, map_sub, map_sum,
    map_smul, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp [PsiAug_PhiAug]
  · intro i _ hij
    simp [PsiAug_PhiAug, hij.symm]
  · intro hj'; exact absurd hj hj'

/-- `S.projCentral` is idempotent. -/
lemma projCentral_idem {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D) :
    S.projCentral * S.projCentral = S.projCentral :=
  rieszP_idem D.hres D.hres_open D.hres_diff S.hcentralRad_pos S.hcentralCirc

/-- `S.projCentral` annihilates `S.phi j` for every unstable mode `j`. -/
lemma projCentral_phi_unstable {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D)
    {j : ModeIdx} (hj : j ∈ unstableModes) :
    S.projCentral (S.phi j : H2Space a) = 0 := by
  unfold FiveModeData.projCentral
  rw [S.hcentral_split]
  have h1 : rieszP D.res (S.eig .weak : ℂ) (S.rad .weak) (S.phi j : H2Space a) = 0 := by
    have hne : ModeIdx.weak ≠ j := by rintro rfl; simp [unstableModes] at hj
    simp [S.hpsi_riesz, S.hbiorth, hne]
  have h2 : rieszP D.res (S.eig .amp : ℂ) (S.rad .amp) (S.phi j : H2Space a) = 0 := by
    have hne : ModeIdx.amp ≠ j := by rintro rfl; simp [unstableModes] at hj
    simp [S.hpsi_riesz, S.hbiorth, hne]
  simp [h1, h2]

/-- For every unstable mode `j`, `Π_j * Π = 0`, hence `Π_j * Q = Π_j`. -/
lemma rieszP_unstable_mul_projComp {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D)
    {j : ModeIdx} (hj : j ∈ unstableModes) :
    rieszP D.res (S.eig j : ℂ) (S.rad j) * S.projComp =
      rieszP D.res (S.eig j : ℂ) (S.rad j) := by
  refine ContinuousLinearMap.ext fun x => ?_
  change rieszP D.res (S.eig j : ℂ) (S.rad j) (x - S.projCentral x) = _
  rw [map_sub]
  have h0 : rieszP D.res (S.eig j : ℂ) (S.rad j) (S.projCentral x) = 0 := by
    unfold FiveModeData.projCentral
    rw [S.hcentral_split]
    simp only [add_apply, map_add, S.hpsi_riesz, map_smul]
    have hne1 : j ≠ ModeIdx.weak := by rintro rfl; simp [unstableModes] at hj
    have hne2 : j ≠ ModeIdx.amp := by rintro rfl; simp [unstableModes] at hj
    simp [S.hbiorth, hne1, hne2]
  rw [h0, sub_zero]

set_option maxHeartbeats 800000 in
/-- Explicit Riesz circle `C(c₁, r₁)` in `{Re z > 0}` enclosing the three unstable eigenvalues
`{λ_1, λ_2, λ_f}` of `B_s`, together with the proof that its Riesz projection equals
`S.projUnstable` (and hence `1 - rieszP S.resB c₁ r₁ = S.projStable`). -/
lemma exists_unstable_riesz_circle {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D)
    (hspecB : ∀ (u : SemigroupReal.augDom D.ha) (z : ℂ),
      (u : AugSpace a) ≠ 0 → S.augLinOp u = z • (u : AugSpace a) →
      -(a / 32) ≤ z.re → ∃ j ∈ unstableModes, z = (S.eig j : ℂ))
    (hFeig : ∃ hdomF : (-(refColAt ν β a), (1 : ℂ)) ∈ SemigroupReal.augDom D.ha,
      S.augLinOp ⟨(-(refColAt ν β a), (1 : ℂ)), hdomF⟩ =
        (-(refP ν β : ℂ)) • (-(refColAt ν β a), (1 : ℂ)))
    (hunst : ∀ j ∈ unstableModes,
      (∃ hdom : S.PhiAug j ∈ SemigroupReal.augDom D.ha,
        S.augLinOp ⟨S.PhiAug j, hdom⟩ = (S.eig j : ℂ) • S.PhiAug j) ∧
      (∀ u : SemigroupReal.augDom D.ha, S.PsiAug j (S.augLinOp u) = (S.eig j : ℂ) * S.PsiAug j u)) :
    ∃ (c₁ : ℂ) (r₁ : ℝ), 0 < r₁ ∧
      sphere c₁ r₁ ⊆ nonEig S.augLinOp ∧
      (∀ j ∈ unstableModes, dist (S.eig j : ℂ) c₁ < r₁) ∧
      (∀ z : ℂ, -(a / 32) < z.re → r₁ < dist z c₁ → z ∈ nonEig S.augLinOp) ∧
      rieszP S.resB c₁ r₁ = S.projUnstable := by
  have ha0 : 0 < a := D.ha
  have h1pos : 0 < S.eig .frame1 := S.heig_pos .frame1 (by simp [unstableModes])
  have h2pos : 0 < S.eig .frame2 := S.heig_pos .frame2 (by simp [unstableModes])
  have hfpos : 0 < S.eig .fast := S.heig_pos .fast (by simp [unstableModes])
  set lmin : ℝ := min (S.eig .frame1) (min (S.eig .frame2) (S.eig .fast))
  set lmax : ℝ := max (S.eig .frame1) (max (S.eig .frame2) (S.eig .fast))
  have hlmin_pos : 0 < lmin := lt_min h1pos (lt_min h2pos hfpos)
  have hlmin_le : ∀ j ∈ unstableModes, lmin ≤ S.eig j := by
    intro j hj
    simp only [unstableModes, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (min_le_left _ _)
    · exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hlmax_ge : ∀ j ∈ unstableModes, S.eig j ≤ lmax := by
    intro j hj
    simp only [unstableModes, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hlminmax : lmin ≤ lmax :=
    (hlmin_le .frame1 (by simp [unstableModes])).trans (hlmax_ge .frame1 (by simp [unstableModes]))
  set c₁ : ℂ := ((lmax + 1 : ℝ) : ℂ)
  set r₁ : ℝ := lmax + 1 - lmin / 2 with hr₁_def
  have hr₁ : 0 < r₁ := by rw [hr₁_def]; linarith
  have hin : ∀ j ∈ unstableModes, dist (S.eig j : ℂ) c₁ < r₁ := by
    intro j hj
    rw [Complex.dist_eq, hr₁_def]
    have heq : ((S.eig j : ℝ) : ℂ) - c₁ = ((S.eig j - (lmax + 1) : ℝ) : ℂ) := by
      simp only [c₁]; push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith [hlmax_ge j hj])]
    linarith [hlmin_le j hj]
  have hre_cb : ∀ z : ℂ, dist z c₁ ≤ r₁ → lmin / 2 ≤ z.re := by
    intro z hz
    have h1 : |z.re - (lmax + 1)| ≤ ‖z - c₁‖ := by
      have hre : (z - c₁).re = z.re - (lmax + 1) := by simp [c₁]
      rw [← hre]
      exact Complex.abs_re_le_norm (z - c₁)
    rw [← Complex.dist_eq] at h1
    have h2 : -(z.re - (lmax + 1)) ≤ r₁ := (neg_le_abs _).trans (h1.trans hz)
    rw [hr₁_def] at h2
    linarith
  have hcirc : sphere c₁ r₁ ⊆ nonEig S.augLinOp := by
    intro z hz u hu
    by_contra hu0
    have hre : -(a / 32) ≤ z.re := by
      have := hre_cb z (mem_sphere.mp hz).le
      linarith
    obtain ⟨j, hj, rfl⟩ := hspecB u z hu0 hu hre
    have hlt := hin j hj
    rw [mem_sphere.mp hz] at hlt
    exact lt_irrefl _ hlt
  have hspec_out : ∀ z : ℂ, -(a / 32) < z.re → r₁ < dist z c₁ → z ∈ nonEig S.augLinOp := by
    intro z hz hdist u hu
    by_contra hu0
    obtain ⟨j, hj, rfl⟩ := hspecB u z hu0 hu hz.le
    linarith [hin j hj]
  refine ⟨c₁, r₁, hr₁, hcirc, hin, hspec_out, ?_⟩
  -- Prove `rieszP S.resB c₁ r₁ = S.projUnstable`
  obtain ⟨hcptB, hdiffB, hopenB⟩ := resB_compact_holo_open S
  have hRc : ContinuousOn S.resB (sphere c₁ r₁) := hdiffB.continuousOn.mono hcirc
  set Pu := rieszP S.resB c₁ r₁
  set Punst := S.projUnstable
  have hPu_idem : Pu * Pu = Pu := rieszP_idem S.hresB.resolvent hopenB hdiffB hr₁ hcirc
  have hPunst_idem : Punst * Punst = Punst := projUnstable_mul_self S
  -- Step A: `Pu * Punst = Punst`
  have hPuPunst : Pu * Punst = Punst := by
    refine ContinuousLinearMap.ext fun x => ?_
    change Pu (Punst x) = Punst x
    unfold Punst FiveModeData.projUnstable
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨⟨hdom, heig⟩, _⟩ := hunst j hj
    have hfix : Pu (S.PhiAug j) = S.PhiAug j :=
      rieszP_eigen_in S.hresB.resolvent hr₁.le hcirc hRc ⟨S.PhiAug j, hdom⟩ heig (hin j hj)
    rw [hfix]
  -- Step B: `Ψ_j (Pu x) = Ψ_j x` for each `j ∈ unstableModes`, hence `Punst * Pu = Punst`
  have hPsi_Pu : ∀ j ∈ unstableModes, ∀ x : AugSpace a, S.PsiAug j (Pu x) = S.PsiAug j x := by
    intro j hj x
    obtain ⟨_, hPsi_B⟩ := hunst j hj
    have hpt : ∀ z ∈ sphere c₁ r₁,
        S.PsiAug j ((1 : ℂ) • S.resB z x) = (z - (S.eig j : ℂ))⁻¹ * S.PsiAug j x := by
      intro z hz
      have hzU := hcirc hz
      have hne : z - (S.eig j : ℂ) ≠ 0 := by
        rw [sub_ne_zero]; rintro rfl
        have := hin j hj; rw [mem_sphere.mp hz] at this; exact lt_irrefl _ this
      let u : SemigroupReal.augDom D.ha := ⟨S.resB z x, S.hresB.resolvent.mem z hzU x⟩
      have hright : z • (u : AugSpace a) - S.augLinOp u = x := S.hresB.resolvent.right z hzU x
      have hΨ := congrArg (S.PsiAug j) hright
      simp only [map_sub, map_smul, smul_eq_mul, hPsi_B u] at hΨ
      have hmul : (z - (S.eig j : ℂ)) * S.PsiAug j (S.resB z x) = S.PsiAug j x := by
        linear_combination hΨ
      simp only [one_smul]
      exact (eq_inv_mul_iff_mul_eq₀ hne).mpr hmul
    change S.PsiAug j (((2 * Real.pi * Complex.I)⁻¹ : ℂ) • cInt S.resB (fun _ => 1) c₁ r₁ x) = _
    rw [map_smul, cInt_apply (cInt_integrable hr₁.le hRc continuousOn_const)]
    have hi : CircleIntegrable (fun z => (1 : ℂ) • S.resB z x) c₁ r₁ :=
      ((continuousOn_const (c := (1 : ℂ))).smul
        ((ContinuousLinearMap.apply ℂ (AugSpace a) x).continuous.comp_continuousOn hRc)).circleIntegrable hr₁.le
    rw [← clm_circleIntegral (S.PsiAug j) hi,
      circleIntegral.integral_congr hr₁.le (fun z hz => by rw [hpt z hz, ← smul_eq_mul]),
      circleIntegral.integral_smul_const, circleIntegral_sub_inv_in (hin j hj), smul_eq_mul,
      smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ two_pi_I_ne, one_mul]
  have hPunstPu : Punst * Pu = Punst := by
    refine ContinuousLinearMap.ext fun x => ?_
    change Punst (Pu x) = Punst x
    unfold Punst FiveModeData.projUnstable
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hPsi_Pu j hj x]
  -- Step C: `Q₀ = Pu - Punst` is a compact idempotent; if `Q₀ ≠ 0`, `B_s` has an eigenvalue in `ran Q₀`
  set Q₀ : AugSpace a →L[ℂ] AugSpace a := Pu - Punst
  have hQ₀_idem : Q₀ * Q₀ = Q₀ := by
    calc (Pu - Punst) * (Pu - Punst) = Pu * Pu - Pu * Punst - Punst * Pu + Punst * Punst := by noncomm_ring
      _ = Pu - Punst - Punst + Punst := by rw [hPu_idem, hPuPunst, hPunstPu, hPunst_idem]
      _ = Pu - Punst := by abel
  have hQ₀_eq_mul : Q₀ = Pu * (1 - Punst) := by
    refine ContinuousLinearMap.ext fun x => ?_
    change Pu x - Punst x = Pu (x - Punst x)
    rw [map_sub]
    congr 1
    exact (congrArg (fun T : AugSpace a →L[ℂ] AugSpace a => T x) hPuPunst).symm
  have hPu_cpt : IsCompactOperator Pu := by
    have hz₀ : c₁ + (r₁ : ℂ) ∈ nonEig S.augLinOp := by
      apply hcirc
      rw [mem_sphere, Complex.dist_eq]
      simp [abs_of_pos hr₁]
    exact rieszP_compact S.hresB.resolvent hr₁.le hcirc hRc hz₀ (hcptB _ hz₀)
  have hQ₀_cpt : IsCompactOperator Q₀ := by
    rw [hQ₀_eq_mul]
    exact isCompactOperator_mul_of_left hPu_cpt
  set V : Submodule ℂ (AugSpace a) := LinearMap.range (Q₀ : AugSpace a →ₗ[ℂ] AugSpace a)
  have : FiniteDimensional ℂ V := finiteDimensional_range_of_compact_idem hQ₀_cpt hQ₀_idem
  have hV_fix : ∀ v ∈ V, Q₀ v = v := by
    rintro v ⟨y, rfl⟩
    change (Q₀ * Q₀) y = Q₀ y
    rw [hQ₀_idem]
  have hPuQ₀ : Pu * Q₀ = Q₀ := by
    refine ContinuousLinearMap.ext fun x => ?_
    change Pu (Pu x - Punst x) = Pu x - Punst x
    rw [map_sub]
    have h1 := congrArg (fun T : AugSpace a →L[ℂ] AugSpace a => T x) hPu_idem
    have h2 := congrArg (fun T : AugSpace a →L[ℂ] AugSpace a => T x) hPuPunst
    exact congrArg₂ (· - ·) h1 h2
  have hV_Pu : ∀ v ∈ V, Pu v = v := by
    intro v hv
    rw [← hV_fix v hv]
    exact congrArg (fun T : AugSpace a →L[ℂ] AugSpace a => T v) hPuQ₀
  have hV_Psi : ∀ v ∈ V, ∀ j ∈ unstableModes, S.PsiAug j v = 0 := by
    intro v hv j hj
    rw [← hV_fix v hv]
    change S.PsiAug j (Pu v - Punst v) = 0
    rw [map_sub, hPsi_Pu j hj v]
    have hPunst_Psi : S.PsiAug j (Punst v) = S.PsiAug j v := by
      unfold Punst FiveModeData.projUnstable
      simp only [sum_apply, ContinuousLinearMap.smulRight_apply, map_sum,
        map_smul, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · simp [PsiAug_PhiAug]
      · intro i _ hij; simp [PsiAug_PhiAug, hij.symm]
      · intro hj'; exact absurd hj hj'
    rw [hPunst_Psi, sub_self]
  have hV_dom : ∀ v ∈ V, v ∈ SemigroupReal.augDom D.ha := fun v hv => by
    rw [← hV_Pu v hv]
    exact (rieszP_mem_T S.hresB.resolvent hr₁.le hcirc hRc v).1
  have hV_inv : ∀ v (hv : v ∈ V), S.augLinOp ⟨v, hV_dom v hv⟩ ∈ V := by
    intro v hv
    let u : SemigroupReal.augDom D.ha := ⟨v, hV_dom v hv⟩
    have hcomm := (rieszP_T_comm S.hresB.resolvent hr₁.le hcirc hRc u).2
    have hPuBu : Pu (S.augLinOp u) = S.augLinOp u := by
      have huPu : (⟨Pu v, (rieszP_T_comm S.hresB.resolvent hr₁.le hcirc hRc u).1⟩ :
          SemigroupReal.augDom D.ha) = u := by
        apply Subtype.ext; exact hV_Pu v hv
      rw [← hcomm, huPu]
    have hPunstBu : Punst (S.augLinOp u) = 0 := by
      unfold Punst FiveModeData.projUnstable
      simp only [sum_apply, ContinuousLinearMap.smulRight_apply]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [(hunst j hj).2 u, hV_Psi v hv j hj, mul_zero, zero_smul]
    refine ⟨S.augLinOp u, ?_⟩
    change Pu (S.augLinOp u) - Punst (S.augLinOp u) = S.augLinOp u
    rw [hPuBu, hPunstBu, sub_zero]
  -- Define `B|_V : V →ₗ[ℂ] V`
  let BV : Module.End ℂ V :=
    { toFun := fun v => ⟨S.augLinOp ⟨v.1, hV_dom v.1 v.2⟩, hV_inv v.1 v.2⟩
      map_add' := fun x y => by
        apply Subtype.ext
        have hdom_add : (⟨(x + y : V).1, hV_dom (x + y).1 (x + y).2⟩ : SemigroupReal.augDom D.ha) =
            ⟨x.1, hV_dom x.1 x.2⟩ + ⟨y.1, hV_dom y.1 y.2⟩ := Subtype.ext rfl
        show S.augLinOp ⟨(x + y : V).1, hV_dom (x + y).1 (x + y).2⟩ =
          S.augLinOp ⟨x.1, hV_dom x.1 x.2⟩ + S.augLinOp ⟨y.1, hV_dom y.1 y.2⟩
        rw [hdom_add, map_add]
      map_smul' := fun c x => by
        apply Subtype.ext
        have hdom_smul : (⟨(c • x : V).1, hV_dom (c • x).1 (c • x).2⟩ : SemigroupReal.augDom D.ha) =
            c • ⟨x.1, hV_dom x.1 x.2⟩ := Subtype.ext rfl
        show S.augLinOp ⟨(c • x : V).1, hV_dom (c • x).1 (c • x).2⟩ =
          c • S.augLinOp ⟨x.1, hV_dom x.1 x.2⟩
        rw [hdom_smul, map_smul] }
  -- Show `V = ⊥`, hence `Q₀ = 0`, hence `Pu = P₊`
  have hQ₀_zero : Q₀ = 0 := by
    by_contra hne
    have hnt : Nontrivial V := by
      obtain ⟨x, hx⟩ : ∃ x, Q₀ x ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (ContinuousLinearMap.ext fun x => hall x)
      exact ⟨⟨⟨Q₀ x, ⟨x, rfl⟩⟩, 0, fun h => hx (congrArg Subtype.val h)⟩⟩
    obtain ⟨μ, hμ⟩ : ∃ c : ℂ, BV.HasEigenvalue c := by
      simp_rw [Module.End.hasEigenvalue_iff_mem_spectrum]
      exact spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ BV
    obtain ⟨⟨v, hv⟩, hv0⟩ := hμ.exists_hasEigenvector
    have hv_ne : v ≠ 0 := fun h => hv0.2 (Subtype.ext h)
    have hBv : S.augLinOp ⟨v, hV_dom v hv⟩ = μ • v := by
      have := congrArg Subtype.val hv0.apply_eq_smul
      simpa [BV] using this
    -- `μ` must lie inside `ball c₁ r₁`
    have hμ_in : dist μ c₁ < r₁ := by
      rcases lt_trichotomy (dist μ c₁) r₁ with hlt | heq | hgt
      · exact hlt
      · exact absurd (hcirc (mem_sphere.mpr heq) ⟨v, hV_dom v hv⟩ hBv) hv_ne
      · have h0 := rieszP_eigen_out S.hresB.resolvent hr₁.le hcirc hRc ⟨v, hV_dom v hv⟩ hBv hgt
        rw [hV_Pu v hv] at h0
        exact absurd h0 hv_ne
    have hμ_re : -(a / 32) ≤ μ.re := by
      have := hre_cb μ hμ_in.le
      linarith
    obtain ⟨j, hj, rfl⟩ := hspecB ⟨v, hV_dom v hv⟩ μ hv_ne hBv hμ_re
    -- Now `v = (w, κ) ≠ 0`, `B_s (w, κ) = λ_j • (w, κ)`, and `Ψ_j (w, κ) = 0`!
    set w : H2Space a := v.1
    set κ : ℂ := v.2
    have hw_dom : w ∈ (ouDomain D.ha).prod (ouDomain D.ha) := (Submodule.mem_prod.mp (hV_dom v hv)).1
    set ρX : H2Space a := w + κ • refColAt ν β a
    have hρ_dom : ρX ∈ (ouDomain D.ha).prod (ouDomain D.ha) :=
      Submodule.add_mem _ hw_dom (Submodule.smul_mem _ _ S.hFa_dom)
    have hBapp : S.augLinOp ⟨v, hV_dom v hv⟩ =
        (S.artOp ⟨ρX, hρ_dom⟩ - ((refP ν β : ℂ) * S.ellCLM w) • refColAt ν β a,
          (refP ν β : ℂ) * S.ellCLM w) := by
      change SemigroupReal.frozenBComplex S.artOp S.ellCLM ⟨refColAt ν β a, S.hFa_dom⟩
        (refP ν β : ℂ) ⟨v, hV_dom v hv⟩ = _
      rw [SemigroupReal.frozenBComplex_apply]
      rfl
    have hfst := congrArg Prod.fst (hBapp.symm.trans hBv)
    have hsnd := congrArg Prod.snd (hBapp.symm.trans hBv)
    dsimp only at hfst hsnd
    rw [Prod.smul_fst] at hfst
    rw [Prod.smul_snd, smul_eq_mul] at hsnd
    change (refP ν β : ℂ) * S.ellCLM w = (S.eig j : ℂ) * κ at hsnd
    -- `𝒜 ρX = λ_j • ρX`
    have hAρ : S.artOp ⟨ρX, hρ_dom⟩ = (S.eig j : ℂ) • ρX := by
      have h1 : S.artOp ⟨ρX, hρ_dom⟩ =
          (S.eig j : ℂ) • w + ((refP ν β : ℂ) * S.ellCLM w) • refColAt ν β a :=
        eq_add_of_sub_eq hfst
      rw [h1, hsnd]
      simp only [ρX, smul_add, smul_smul]
    -- Show `S.projCentral ρX = 0`
    have hL_sec := coupledLin_isSectorial_of_resolvent D.ha D.hν1 D.hν2 D.prof.Vm D.prof.Bm
      (D.prof.Cm (ν := ν) (by linarith [D.hν1])) (D.prof.Rm (ν := ν) (by linarith [D.hν1]))
      D.hres_open D.hres
    obtain ⟨hQρ, hAapp⟩ :=
      SemigroupReal.artificialLin_apply hL_sec S.hcentralRad_pos S.hcentralCirc (a : ℂ) ⟨ρX, hρ_dom⟩
    change S.artOp ⟨ρX, hρ_dom⟩ =
      D.linOp ⟨(1 - S.projCentral) ρX, hQρ⟩ - (a : ℂ) • S.projCentral ρX at hAapp
    have hcommC := (rieszP_T_comm D.hres S.hcentralRad_pos.le S.hcentralCirc
      (D.hres_diff.continuousOn.mono S.hcentralCirc) ⟨(1 - S.projCentral) ρX, hQρ⟩).2
    have hC0 : S.projCentral ((1 - S.projCentral) ρX) = 0 := by
      change (S.projCentral * (1 - S.projCentral)) ρX = 0
      rw [mul_sub, mul_one, projCentral_idem, sub_self, zero_apply]
    have hCD : S.projCentral (D.linOp ⟨(1 - S.projCentral) ρX, hQρ⟩) = 0 := by
      have hsub0 : (⟨rieszP D.res 0 S.centralRad ((1 - S.projCentral) ρX),
          (rieszP_T_comm D.hres S.hcentralRad_pos.le S.hcentralCirc
            (D.hres_diff.continuousOn.mono S.hcentralCirc) ⟨(1 - S.projCentral) ρX, hQρ⟩).1⟩ :
          (ouDomain D.ha).prod (ouDomain D.ha)) = 0 := Subtype.ext hC0
      exact hcommC.symm.trans (by rw [hsub0, map_zero])
    have hCρ_eq : ((S.eig j : ℂ) + (a : ℂ)) • S.projCentral ρX = 0 := by
      have h1 := congrArg S.projCentral (hAapp.symm.trans hAρ)
      rw [map_sub, map_smul, map_smul, hCD, zero_sub] at h1
      have hidem : S.projCentral (S.projCentral ρX) = S.projCentral ρX := by
        change (S.projCentral * S.projCentral) ρX = _
        rw [projCentral_idem]
      rw [hidem] at h1
      rw [add_smul, ← h1]
      abel
    have hla_ne : (S.eig j : ℂ) + (a : ℂ) ≠ 0 := by
      have hpos : 0 < S.eig j + a := add_pos (S.heig_pos j hj) ha0
      exact_mod_cast hpos.ne'
    have hCρ : S.projCentral ρX = 0 := (smul_eq_zero.mp hCρ_eq).resolve_left hla_ne
    -- Hence `D.linOp ρX = λ_j • ρX`
    have hLρ : D.linOp ⟨ρX, hρ_dom⟩ = (S.eig j : ℂ) • ρX := by
      have h1 : (⟨(1 - S.projCentral) ρX, hQρ⟩ : (ouDomain D.ha).prod (ouDomain D.ha)) =
          ⟨ρX, hρ_dom⟩ := Subtype.ext (by simp [hCρ])
      rw [h1, hCρ, smul_zero, sub_zero] at hAapp
      exact hAapp.symm.trans hAρ
    -- Therefore `ρX = Π_j ρX = S.psi j ρX • S.phi j = S.PsiAug j v • S.phi j = 0`!
    have hρ_eq_P : rieszP D.res (S.eig j : ℂ) (S.rad j) ρX = ρX :=
      rieszP_eigen_in D.hres (S.hrad_pos j).le (S.hcirc j)
        (D.hres_diff.continuousOn.mono (S.hcirc j)) ⟨ρX, hρ_dom⟩ hLρ
        (by rw [dist_self]; exact S.hrad_pos j)
    have hpsiρ : S.psi j ρX = 0 := by
      have hΨ0 := hV_Psi v hv j hj
      simpa only [FiveModeData.PsiAug, ContinuousLinearMap.comp_apply,
        add_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd', ρX, w, κ] using hΨ0
    have hρ0 : ρX = 0 := by
      rw [← hρ_eq_P, S.hpsi_riesz, hpsiρ, zero_smul]
    -- Thus `w = -κ • F_a`, and `(λ_j + P) κ = 0`, so `κ = 0`, `w = 0`, contradicting `v ≠ 0`!
    have hw_eq : w = -(κ • refColAt ν β a) := eq_neg_of_add_eq_zero_left hρ0
    have hellF : S.ellCLM (refColAt ν β a) = 1 := ellCLM_refColAt_eq_one S hFeig
    have hellw : S.ellCLM w = -κ := by
      rw [hw_eq, map_neg, map_smul, hellF, smul_eq_mul, mul_one]
    rw [hellw] at hsnd
    have hκ_eq : ((S.eig j : ℂ) + (refP ν β : ℂ)) * κ = 0 := by
      linear_combination -hsnd
    have hlP_ne : (S.eig j : ℂ) + (refP ν β : ℂ) ≠ 0 := by
      have hpos : 0 < S.eig j + refP ν β := add_pos (S.heig_pos j hj) S.hP_pos
      exact_mod_cast hpos.ne'
    have hκ0 : κ = 0 := (mul_eq_zero.mp hκ_eq).resolve_left hlP_ne
    have hw0 : w = 0 := by rw [hw_eq, hκ0, zero_smul, neg_zero]
    exact hv_ne (Prod.ext hw0 hκ0)
  exact sub_eq_zero.mp hQ₀_zero

/-- The projection `π_R (W, k) = W + k • F_a` maps `S.resB z (g, 0)` to `S.artResCLM z g` for
every `z ∈ nonEig D.linOp` with `z ≠ -a` and `z ∈ nonEig S.augLinOp`. -/
lemma projR_resB_eq_artResCLM {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D)
    {z : ℂ} (hzL : z ∈ nonEig D.linOp) (hzB : z ∈ nonEig S.augLinOp) (hza : z ≠ -(a : ℂ))
    (g : H2Space a) :
    (S.resB z (g, 0)).1 + (S.resB z (g, 0)).2 • refColAt ν β a = S.artResCLM z g := by
  have hL_sec := coupledLin_isSectorial_of_resolvent D.ha D.hν1 D.hν2 D.prof.Vm D.prof.Bm
    (D.prof.Cm (ν := ν) (by linarith [D.hν1])) (D.prof.Rm (ν := ν) (by linarith [D.hν1]))
    D.hres_open D.hres
  have hRcC : ContinuousOn D.res (sphere (0 : ℂ) S.centralRad) :=
    D.hres_diff.continuousOn.mono S.hcentralCirc
  -- Let `ρ := (S.resB z (g, 0)).1 + (S.resB z (g, 0)).2 • F_a` and verify `z • ρ - 𝒜 ρ = g`
  let uB : SemigroupReal.augDom D.ha := ⟨S.resB z (g, 0), S.hresB.resolvent.mem z hzB (g, 0)⟩
  set w : H2Space a := (uB : AugSpace a).1
  set κ : ℂ := (uB : AugSpace a).2
  set ρ : H2Space a := w + κ • refColAt ν β a
  have hρ_dom : ρ ∈ (ouDomain D.ha).prod (ouDomain D.ha) :=
    Submodule.add_mem _ (Submodule.mem_prod.mp uB.2).1 (Submodule.smul_mem _ _ S.hFa_dom)
  have hrightB := S.hresB.resolvent.right z hzB (g, 0)
  have hBapp : S.augLinOp uB =
      (S.artOp ⟨ρ, hρ_dom⟩ - ((refP ν β : ℂ) * S.ellCLM w) • refColAt ν β a,
        (refP ν β : ℂ) * S.ellCLM w) := by
    change SemigroupReal.frozenBComplex S.artOp S.ellCLM ⟨refColAt ν β a, S.hFa_dom⟩
      (refP ν β : ℂ) uB = _
    rw [SemigroupReal.frozenBComplex_apply]
    rfl
  rw [hBapp] at hrightB
  have hfst := congrArg Prod.fst hrightB
  have hsnd := congrArg Prod.snd hrightB
  change z * κ - (refP ν β : ℂ) * S.ellCLM w = 0 at hsnd
  have hPℓ : (refP ν β : ℂ) * S.ellCLM w = z * κ := by linear_combination -hsnd
  have hρ_eq : z • ρ - S.artOp ⟨ρ, hρ_dom⟩ = g := by
    simp only [ρ, smul_add, smul_smul]
    rw [← hPℓ]
    calc z • w + ((refP ν β : ℂ) * S.ellCLM w) • refColAt ν β a - S.artOp ⟨ρ, hρ_dom⟩
        = z • w - (S.artOp ⟨ρ, hρ_dom⟩ - ((refP ν β : ℂ) * S.ellCLM w) • refColAt ν β a) := by abel
      _ = g := hfst
  -- Now verify `ρ' := S.artResCLM z g` lies in `dom` and satisfies `z • ρ' - 𝒜 ρ' = g`
  set ρ₁ : H2Space a := D.res z (S.projComp g)
  set ρ₂ : H2Space a := (z + (a : ℂ))⁻¹ • S.projCentral g
  have hρ₁_dom : ρ₁ ∈ (ouDomain D.ha).prod (ouDomain D.ha) := D.hres.mem z hzL (S.projComp g)
  have hρ₂_dom : ρ₂ ∈ (ouDomain D.ha).prod (ouDomain D.ha) :=
    Submodule.smul_mem _ _ (rieszP_mem_T D.hres S.hcentralRad_pos.le S.hcentralCirc hRcC g).1
  have hρ'_dom : S.artResCLM z g ∈ (ouDomain D.ha).prod (ouDomain D.ha) :=
    Submodule.add_mem _ hρ₁_dom hρ₂_dom
  have hCρ₁ : S.projCentral ρ₁ = 0 := by
    have hcomm := congrArg (fun L : H2Space a →L[ℂ] H2Space a => L (S.projComp g))
      (rieszP_comm D.hres S.hcentralRad_pos.le S.hcentralCirc hRcC hzL)
    change S.projCentral (D.res z (S.projComp g)) = D.res z (S.projCentral (S.projComp g)) at hcomm
    rw [hcomm]
    have h0 : S.projCentral (S.projComp g) = 0 := by
      change (S.projCentral * (1 - S.projCentral)) g = 0
      rw [mul_sub, mul_one, projCentral_idem, sub_self, zero_apply]
    rw [h0, map_zero]
  have hCρ₂ : S.projCentral ρ₂ = ρ₂ := by
    simp only [ρ₂, map_smul]
    congr 1
    change (S.projCentral * S.projCentral) g = S.projCentral g
    rw [projCentral_idem]
  have hρ'_eq : z • S.artResCLM z g - S.artOp ⟨S.artResCLM z g, hρ'_dom⟩ = g := by
    obtain ⟨hQ', hAapp⟩ := SemigroupReal.artificialLin_apply hL_sec S.hcentralRad_pos
      S.hcentralCirc (a : ℂ) ⟨S.artResCLM z g, hρ'_dom⟩
    change S.artOp ⟨S.artResCLM z g, hρ'_dom⟩ =
      D.linOp ⟨(1 - S.projCentral) (S.artResCLM z g), hQ'⟩ -
        (a : ℂ) • S.projCentral (S.artResCLM z g) at hAapp
    have hCsum : S.projCentral (S.artResCLM z g) = ρ₂ := by
      change S.projCentral (ρ₁ + ρ₂) = ρ₂
      rw [map_add, hCρ₁, hCρ₂, zero_add]
    have hQsum : (1 - S.projCentral) (S.artResCLM z g) = ρ₁ := by
      change (ρ₁ + ρ₂) - S.projCentral (ρ₁ + ρ₂) = ρ₁
      rw [map_add, hCρ₁, hCρ₂, zero_add, add_sub_cancel_right]
    have hsub : (⟨(1 - S.projCentral) (S.artResCLM z g), hQ'⟩ :
        (ouDomain D.ha).prod (ouDomain D.ha)) = ⟨ρ₁, hρ₁_dom⟩ := Subtype.ext hQsum
    rw [hAapp, hsub, hCsum]
    have hLρ₁ : z • ρ₁ - D.linOp ⟨ρ₁, hρ₁_dom⟩ = S.projComp g := D.hres.right z hzL (S.projComp g)
    have hza_ne : z + (a : ℂ) ≠ 0 := by intro h; exact hza (eq_neg_of_add_eq_zero_left h)
    have hρ₂_term : (z + (a : ℂ)) • ρ₂ = S.projCentral g := by
      simp only [ρ₂, smul_smul, mul_inv_cancel₀ hza_ne, one_smul]
    change z • (ρ₁ + ρ₂) - (D.linOp ⟨ρ₁, hρ₁_dom⟩ - (a : ℂ) • ρ₂) = g
    have hcalc : z • (ρ₁ + ρ₂) - (D.linOp ⟨ρ₁, hρ₁_dom⟩ - (a : ℂ) • ρ₂) =
        (z • ρ₁ - D.linOp ⟨ρ₁, hρ₁_dom⟩) + (z + (a : ℂ)) • ρ₂ := by
      rw [smul_add, add_smul]; abel
    rw [hcalc, hLρ₁, hρ₂_term]
    change (g - S.projCentral g) + S.projCentral g = g
    abel
  -- Injectivity of `z - 𝒜` on `dom`
  set δ : H2Space a := ρ - S.artResCLM z g
  have hδ_dom : δ ∈ (ouDomain D.ha).prod (ouDomain D.ha) := Submodule.sub_mem _ hρ_dom hρ'_dom
  have hδ_eq : z • δ - S.artOp ⟨δ, hδ_dom⟩ = 0 := by
    have hsub : (⟨δ, hδ_dom⟩ : (ouDomain D.ha).prod (ouDomain D.ha)) =
        ⟨ρ, hρ_dom⟩ - ⟨S.artResCLM z g, hρ'_dom⟩ := rfl
    rw [hsub, map_sub]
    simp only [δ, smul_sub]
    calc z • ρ - z • S.artResCLM z g - (S.artOp ⟨ρ, hρ_dom⟩ - S.artOp ⟨S.artResCLM z g, hρ'_dom⟩)
        = (z • ρ - S.artOp ⟨ρ, hρ_dom⟩) - (z • S.artResCLM z g - S.artOp ⟨S.artResCLM z g, hρ'_dom⟩) := by
          abel
      _ = g - g := by rw [hρ_eq, hρ'_eq]
      _ = 0 := sub_self g
  obtain ⟨hQδ, hAδ⟩ := SemigroupReal.artificialLin_apply hL_sec S.hcentralRad_pos
    S.hcentralCirc (a : ℂ) ⟨δ, hδ_dom⟩
  change S.artOp ⟨δ, hδ_dom⟩ =
    D.linOp ⟨(1 - S.projCentral) δ, hQδ⟩ - (a : ℂ) • S.projCentral δ at hAδ
  have hcommδ := (rieszP_T_comm D.hres S.hcentralRad_pos.le S.hcentralCirc hRcC
    ⟨(1 - S.projCentral) δ, hQδ⟩).2
  have hC0δ : S.projCentral ((1 - S.projCentral) δ) = 0 := by
    change (S.projCentral * (1 - S.projCentral)) δ = 0
    rw [mul_sub, mul_one, projCentral_idem, sub_self, zero_apply]
  have hCDδ : S.projCentral (D.linOp ⟨(1 - S.projCentral) δ, hQδ⟩) = 0 := by
    change rieszP D.res 0 S.centralRad (D.linOp ⟨(1 - S.projCentral) δ, hQδ⟩) = 0
    rw [← hcommδ]
    have hsub0 : (⟨rieszP D.res 0 S.centralRad ((1 - S.projCentral) δ),
        (rieszP_T_comm D.hres S.hcentralRad_pos.le S.hcentralCirc hRcC
          ⟨(1 - S.projCentral) δ, hQδ⟩).1⟩ : (ouDomain D.ha).prod (ouDomain D.ha)) = 0 :=
      Subtype.ext hC0δ
    rw [hsub0, map_zero]
  have hza_ne : z + (a : ℂ) ≠ 0 := by intro h; exact hza (eq_neg_of_add_eq_zero_left h)
  have hCδ : S.projCentral δ = 0 := by
    have h1 := congrArg S.projCentral hδ_eq
    rw [hAδ, map_zero, map_sub, map_sub, map_smul, map_smul, hCDδ, zero_sub] at h1
    have hidem : S.projCentral (S.projCentral δ) = S.projCentral δ := by
      change (S.projCentral * S.projCentral) δ = S.projCentral δ
      rw [projCentral_idem]
    rw [hidem] at h1
    have h2 : (z + (a : ℂ)) • S.projCentral δ = 0 := by
      rw [add_smul]
      calc z • S.projCentral δ + (a : ℂ) • S.projCentral δ
          = z • S.projCentral δ - -((a : ℂ) • S.projCentral δ) := by abel
        _ = 0 := h1
    exact (smul_eq_zero.mp h2).resolve_left hza_ne
  have hLδ : D.linOp ⟨δ, hδ_dom⟩ = z • δ := by
    have h1 : (⟨(1 - S.projCentral) δ, hQδ⟩ : (ouDomain D.ha).prod (ouDomain D.ha)) =
        ⟨δ, hδ_dom⟩ := Subtype.ext (by simp [hCδ])
    rw [h1, hCδ, smul_zero, sub_zero] at hAδ
    rw [hAδ] at hδ_eq
    exact (sub_eq_zero.mp hδ_eq).symm
  exact sub_eq_zero.mp (hzL ⟨δ, hδ_dom⟩ hLδ)

end CoreSpectral

/-! ### 3. Deliverable #54: Lemma `uc8:trick` (`uc8_trick_statement'`) -/

/-- **Delivered Theorem #54 (`uc8:trick`, paper line 28257).**
Proved directly from `fimiv7:spectral` (`fimiv7_spectral_statement' PF`) with zero `Need.*`
hypotheses. -/
theorem uc8_trick_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (hspec : fimiv7_spectral_statement' PF) :
    uc8_trick_statement' PF := by
  obtain ⟨βstar, hβmin, hspecAll⟩ := hspec
  refine ⟨βstar, hβmin, ?_, ?_⟩
  · -- Part 1: `(uc8:trickformula)` with `IntegrableOn`
    intro β hβ hβs a P D S r lamStar t hlam ht w κ ρX hρDom j src
    obtain ⟨hspecB, hFeig, _, hunst⟩ := hspecAll β hβ hβs
    obtain ⟨c₁, r₁, hr₁, hcirc, _, hspec_out, hPu⟩ :=
      exists_unstable_riesz_circle S hspecB hFeig (fun j hj =>
        let ⟨a1, a2, _, _, _, _⟩ := hunst j hj; ⟨a1, a2⟩)
    have hPminus : 1 - rieszP S.resB c₁ r₁ = S.projStable := by
      rw [hPu, FiveModeData.projStable, ContinuousLinearMap.one_def]
    have hlam' : -(a / 32) < lamStar := by linarith [D.ha]
    -- Verify `(lamStar : ℂ) • r - B_s r = src`
    have hsrc_eq : (lamStar : ℂ) • (r : AugSpace a) - S.augLinOp r = src := by
      have hBapp : S.augLinOp r =
          (S.artOp ⟨ρX, hρDom⟩ - ((P : ℂ) * S.ellCLM w) • refColAt ν β a,
            (P : ℂ) * S.ellCLM w) := by
        change SemigroupReal.frozenBComplex S.artOp S.ellCLM ⟨refColAt ν β a, S.hFa_dom⟩
          (P : ℂ) r = _
        rw [SemigroupReal.frozenBComplex_apply]
        rfl
      rw [hBapp]
      refine Prod.ext ?_ ?_
      · change (lamStar : ℂ) • w - (S.artOp ⟨ρX, hρDom⟩ - ((P : ℂ) * S.ellCLM w) • refColAt ν β a) =
          (lamStar : ℂ) • (w + κ • refColAt ν β a) - S.artOp ⟨ρX, hρDom⟩ -
            ((lamStar : ℂ) * κ - (P : ℂ) * S.ellCLM w) • refColAt ν β a
        rw [smul_add, sub_smul, smul_smul]
        abel
      · rfl
    constructor
    · -- `IntegrableOn` via `semigroup_mul` + `integrableOn_laplace_subspace_real`
      have hint0 := SemigroupReal.integrableOn_laplace_subspace_real S.hresB hr₁ hcirc
        hspec_out hlam' src
      rw [hPminus] at hint0
      have hint1 := ((S.augSemigroup t).restrictScalars ℝ).integrable_comp hint0
      refine hint1.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun σ hσ => ?_)
      change ((S.augSemigroup t).restrictScalars ℝ)
        (Real.exp (-(lamStar * σ)) • S.augSemigroup σ (S.projStable src)) = _
      rw [map_smul]
      congr 1
      change (S.augSemigroup t * S.augSemigroup σ) (S.projStable src) =
        S.augSemigroup (t + σ) (S.projStable src)
      unfold FiveModeData.augSemigroup
      rw [← Sectorial.semigroup_mul S.hresB ht (le_of_lt hσ)]
    · -- Integral identity via `trick_semigroup_of_riesz`
      have htrick := SemigroupReal.trick_semigroup_of_riesz S.hresB hr₁ hcirc hspec_out
        hlam' ht r
      rw [hPminus, hsrc_eq] at htrick
      exact htrick
  · -- Part 2: `(uc8:trickcolumn)`
    intro β₀ β hβ₀ hβ hβ₀s hβs as Ps P₀ Ds S₀ Ss j hj lamStar kj0 phi0 F0 Fs w ρX
      hφDom hF0Dom hDiffDom hρDom
    constructor
    · have hsub : (⟨ρX, hρDom⟩ : (ouDomain Ds.ha).prod (ouDomain Ds.ha)) =
          ⟨phi0, hφDom⟩ + (kj0 : ℂ) • ⟨Fs - F0, hDiffDom⟩ := by
        apply Subtype.ext
        show w + (kj0 : ℂ) • Fs = phi0 + (kj0 : ℂ) • (Fs - F0)
        simp only [w, smul_sub]
        abel
      have hρeq : ρX = phi0 + (kj0 : ℂ) • (Fs - F0) := by
        simp only [ρX, w, smul_sub]; abel
      have hArt : Ss.artOp ⟨ρX, hρDom⟩ =
          Ss.artOp ⟨phi0, hφDom⟩ + (kj0 : ℂ) • Ss.artOp ⟨Fs - F0, hDiffDom⟩ := by
        rw [hsub, map_add, map_smul]
      rw [hArt, hρeq]
      simp only [smul_add, smul_sub, smul_smul, mul_comm (lamStar : ℂ) (kj0 : ℂ)]
      abel
    · obtain ⟨_, _, _, hunst₀⟩ := hspecAll β₀ hβ₀ hβ₀s
      have hkp := (hunst₀ j hj).2.2.2.2.2
      have hcast : ((S₀.eig j * S₀.kMode j : ℝ) : ℂ) = (lamStar : ℂ) * (kj0 : ℂ) := by
        push_cast; rfl
      rw [hcast] at hkp
      linear_combination -hkp

/-! ### 4. Deliverable #42: Lemma `uc8:laplace` (`uc8_laplace_statement'`) -/

/-- **Delivered Theorem #42 (`uc8:laplace`, paper line 27427).**
Proved directly from `fimiv7:spectral` (`fimiv7_spectral_statement' PF`) with zero `Need.*`
hypotheses. -/
theorem uc8_laplace_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (hspec : fimiv7_spectral_statement' PF) :
    uc8_laplace_statement' PF := by
  obtain ⟨βstar, hβmin, hspecAll⟩ := hspec
  refine ⟨βstar, hβmin, fun β hβ hβs => ?_⟩
  intro a D S
  obtain ⟨hspecB, hFeig, _, hunst⟩ := hspecAll β hβ hβs
  obtain ⟨c₁, r₁, hr₁, hcirc, _, hspec_out, hPu⟩ :=
    exists_unstable_riesz_circle S hspecB hFeig (fun j hj =>
      let ⟨a1, a2, _, _, _, _⟩ := hunst j hj; ⟨a1, a2⟩)
  have hPminus : 1 - rieszP S.resB c₁ r₁ = S.projStable := by
    rw [hPu, FiveModeData.projStable, ContinuousLinearMap.one_def]
  -- Linear projection `π_R (W, k) = W + k • F_a`
  let πR : AugSpace a →L[ℂ] H2Space a :=
    ContinuousLinearMap.fst ℂ (H2Space a) ℂ +
      (ContinuousLinearMap.snd ℂ (H2Space a) ℂ).smulRight (refColAt ν β a)
  have hπR_apply : ∀ p : AugSpace a, πR p = p.1 + p.2 • refColAt ν β a := fun _ => rfl
  have hπR_Phi : ∀ j : ModeIdx, πR (S.PhiAug j) = (S.phi j : H2Space a) := fun j => by
    unfold FiveModeData.PhiAug
    exact sub_add_cancel _ _
  have hPsi_g0 : ∀ j : ModeIdx, ∀ g : H2Space a, S.PsiAug j (g, 0) = S.psi j g := fun j g => by
    simp only [FiveModeData.PsiAug, ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_snd', zero_smul, add_zero]
  -- (3) Laplace formula for `B_s`
  have hLapB : ∀ z : ℂ, 0 ≤ z.re → z ∈ nonEig S.augLinOp → ∀ x : AugSpace a,
      IntegrableOn (fun t : ℝ => Complex.exp (-(z * (t : ℂ))) • S.augSemigroup t (S.projStable x))
        (Ioi (0 : ℝ)) ∧
      S.resB z x =
        (∫ t in Ioi (0 : ℝ), Complex.exp (-(z * (t : ℂ))) • S.augSemigroup t (S.projStable x)) +
          ∑ j ∈ unstableModes, ((z - (S.eig j : ℂ))⁻¹ * S.PsiAug j x) • S.PhiAug j := by
    intro z hz hzB x
    have hz' : -(a / 32) < z.re := by linarith [D.ha]
    constructor
    · have hint := SemigroupReal.integrableOn_laplace_subspace S.hresB hr₁ hcirc hspec_out hz' x
      rwa [hPminus] at hint
    · have hLap : (∫ t in Ioi (0 : ℝ), Complex.exp (-(z * (t : ℂ))) •
          S.augSemigroup t (S.projStable x)) = S.resB z (S.projStable x) := by
        have h0 := SemigroupReal.laplace_subspace_complex_on_U S.hresB hr₁ hcirc hspec_out
          hz' hzB x
        rwa [hPminus] at h0
      rw [hLap]
      have hxsplit : x = S.projStable x + S.projUnstable x := by
        simp only [FiveModeData.projStable, sub_apply, ContinuousLinearMap.id_apply, sub_add_cancel]
      conv_lhs => rw [hxsplit]
      rw [map_add]
      congr 1
      unfold FiveModeData.projUnstable
      simp only [sum_apply, ContinuousLinearMap.smulRight_apply, map_sum, map_smul]
      refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨⟨hdom, heig⟩, _⟩ := hunst j hj
      have hne : z - (S.eig j : ℂ) ≠ 0 := by
        rw [sub_ne_zero]; rintro rfl
        have h0 : S.PhiAug j = 0 := hzB ⟨S.PhiAug j, hdom⟩ heig
        have h1 := (hunst j hj).2.2.1
        rw [h0, map_zero] at h1
        exact zero_ne_one h1
      have heig' : S.augLinOp ⟨S.PhiAug j, hdom⟩ = (S.eig j : ℂ) • S.PhiAug j := heig
      have hreig := S.hresB.resolvent.apply_eigen hzB ⟨S.PhiAug j, hdom⟩ heig'
      have hres_Phi : S.resB z (S.PhiAug j) = (z - (S.eig j : ℂ))⁻¹ • S.PhiAug j := by
        have h1 := congrArg (fun v : AugSpace a => (z - (S.eig j : ℂ))⁻¹ • v) hreig
        simpa only [smul_smul, inv_mul_cancel₀ hne, one_smul] using h1
      rw [hres_Phi, smul_smul, mul_comm]
  refine ⟨?_, ?_, hLapB, ?_⟩
  · -- (1) Exponential decay of `S.augSemigroup t * S.projStable`
    intro δ hδ
    have hdec := SemigroupReal.norm_semigroup_comp_one_sub_rieszP_le S.hresB hr₁ hcirc hspec_out hδ
    rwa [hPminus] at hdec
  · -- (2) Anticausal field kernel `K_𝒜(t) g = -∑_j e^{λ_j t} Π_j g` for `t < 0`
    intro t ht g
    have hnot : ¬ (0 < t) := not_lt.mpr ht.le
    change πR (if 0 < t then S.augSemigroup t (S.projStable (g, 0))
      else if t < 0 then
        -(∑ j ∈ unstableModes, (Real.exp (S.eig j * t) : ℂ) • (S.PsiAug j (g, 0) • S.PhiAug j))
      else 0) = _
    simp only [hnot, ht, ↓reduceIte, map_neg, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, hπR_Phi, hPsi_g0, ← S.hpsi_riesz]
  · -- (4) Laplace formula for `𝒜_s`
    intro z hz hzL hza g
    have hzB : z ∈ nonEig S.augLinOp := by
      intro u hu
      by_contra hu0
      have hre : -(a / 32) ≤ z.re := by linarith [D.ha]
      obtain ⟨j, _, rfl⟩ := hspecB u z hu0 hu hre
      have hphi0 := hzL (S.phi j) (S.hphi_eig j)
      have h1 := S.hbiorth j j
      simp [hphi0] at h1
    obtain ⟨hintB, hEqB⟩ := hLapB z hz hzB (g, 0)
    have hπ_eq : ∀ t : ℝ, 0 < t →
        πR (Complex.exp (-(z * (t : ℂ))) • S.augSemigroup t (S.projStable (g, 0))) =
          Complex.exp (-(z * (t : ℂ))) • S.fieldKernelA t g := by
      intro t ht
      rw [map_smul]
      congr 1
      simp only [FiveModeData.fieldKernelA, FiveModeData.splitKernel, ht, ↓reduceIte]; rfl
    constructor
    · exact ((πR.restrictScalars ℝ).integrable_comp hintB).congr
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => hπ_eq t ht)
    · have h1 := congrArg πR hEqB
      rw [hπR_apply, projR_resB_eq_artResCLM S hzL hzB hza g] at h1
      rw [h1, map_add, map_sum]
      have hint_comm :
          πR (∫ t in Ioi (0 : ℝ),
              Complex.exp (-(z * (t : ℂ))) • S.augSemigroup t (S.projStable (g, 0))) =
            ∫ t in Ioi (0 : ℝ), Complex.exp (-(z * (t : ℂ))) • S.fieldKernelA t g := by
        change (πR.restrictScalars ℝ) (∫ t in Ioi (0 : ℝ),
            Complex.exp (-(z * (t : ℂ))) • S.augSemigroup t (S.projStable (g, 0))) = _
        rw [← (πR.restrictScalars ℝ).integral_comp_comm hintB]
        exact setIntegral_congr_fun measurableSet_Ioi fun t ht => hπ_eq t ht
      rw [hint_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, hπR_Phi, hPsi_g0, mul_smul, ← S.hpsi_riesz]

/-! ### 5. Helper lemmas: `pairFormDomain` of `splitKernel`, measurability & integral bound of `y0Norm` -/

section Y0Integral

/-- For `t ≠ 0`, `(S.splitKernel t (g, 0)).1` and `S.fieldKernelA t g` lie in `ouDomain × ouDomain`
(hence in `pairFormDomain D.ha`). -/
lemma splitKernel_mem_dom {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D)
    {t : ℝ} (ht : t ≠ 0) (g : H2Space a) :
    (S.splitKernel t (g, 0)).1 ∈ (ouDomain D.ha).prod (ouDomain D.ha) := by
  unfold FiveModeData.splitKernel
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · simp only [not_lt.mpr hneg.le, hneg, ↓reduceIte]
    simp only [Prod.fst_neg, Prod.fst_sum, Prod.smul_fst]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j _ => ?_)
    refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
    exact Submodule.sub_mem _ (S.phi j).2 (Submodule.smul_mem _ _ S.hFa_dom)
  · simp only [hpos, ↓reduceIte]
    exact (Submodule.mem_prod.mp (Sectorial.semigroup_mem_dom S.hresB hpos _)).1

lemma fieldKernelA_mem_dom {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D)
    {t : ℝ} (ht : t ≠ 0) (g : H2Space a) :
    S.fieldKernelA t g ∈ (ouDomain D.ha).prod (ouDomain D.ha) :=
  Submodule.add_mem _ (splitKernel_mem_dom S ht g) (Submodule.smul_mem _ _ S.hFa_dom)

/-- The `ouMeasure` of a bounded subinterval `Ioo p q` (`0 ≤ p < q`) is strictly positive and finite. -/
lemma ouMeasure_Ioo_pos_and_ne_top {a p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) :
    0 < ouMeasure a (Ioo p q) ∧ ouMeasure a (Ioo p q) ≠ ⊤ := by
  have hsub : Ioo p q ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_le_of_lt hp hx.1
  have hm : ouMeasure a (Ioo p q) = ∫⁻ x in Ioo p q, ENNReal.ofReal (ouW a x) := by
    unfold ouMeasure
    rw [withDensity_apply _ measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr hsub]
  constructor
  · rw [hm]
    have hmeas : Measurable (fun x => ENNReal.ofReal (ouW a x)) := by
      unfold ouW; fun_prop
    have hsupp : Function.support (fun x => ENNReal.ofReal (ouW a x)) = univ := by
      ext x; simp [ouW_pos a x]
    rw [MeasureTheory.lintegral_pos_iff_support hmeas, hsupp, Measure.restrict_apply_univ,
      Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hpq)
  · rw [hm]
    have hle : ∀ x ∈ Ioo p q, ENNReal.ofReal (ouW a x) ≤ ENNReal.ofReal (max 1 (ouW a q)) := by
      intro x hx
      apply ENNReal.ofReal_le_ofReal
      unfold ouW
      by_cases ha0 : 0 ≤ a
      · exact le_trans (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])) (le_max_left _ _)
      · have hx0 : 0 ≤ x := hp.trans hx.1.le
        have hsq : x ^ 2 ≤ q ^ 2 := sq_le_sq' (by linarith) hx.2.le
        exact le_trans (Real.exp_le_exp.mpr (by nlinarith)) (le_max_right _ _)
    refine ne_of_lt (lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioo hle) ?_)
    rw [setLIntegral_const, Real.volume_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Normalized `L²`-average linear functional `L_{p,q}(u) = μ(Ioo p q)⁻¹ ∫_{Ioo p q} u dμ`
on `HSpace a`, bounded by the supremum of `|ouRep ha u|` on `obsStrip P M` whenever
`Ioo p q ⊆ obsStrip P M`. -/
noncomputable def intervalAvgCLM (a p q : ℝ) (hp : 0 ≤ p) (hpq : p < q) : HSpace a →L[ℂ] ℂ :=
  let hfin := (ouMeasure_Ioo_pos_and_ne_top (a := a) hp hpq).2
  let μI := (ouMeasure a (Ioo p q)).toReal
  (((μI : ℂ)⁻¹)) •
    innerSL ℂ (indicatorConstLp 2 measurableSet_Ioo hfin (1 : ℂ))

lemma intervalAvgCLM_apply_eq {a p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) (u : HSpace a) :
    intervalAvgCLM a p q hp hpq u =
      ((ouMeasure a (Ioo p q)).toReal : ℂ)⁻¹ * ∫ x in Ioo p q, u x ∂(ouMeasure a) := by
  have hfin := (ouMeasure_Ioo_pos_and_ne_top (a := a) hp hpq).2
  unfold intervalAvgCLM
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply,
    L2.inner_def, RCLike.inner_apply']
  congr 1
  have hae : (fun x => starRingEnd ℂ ((indicatorConstLp 2 measurableSet_Ioo hfin (1 : ℂ)) x) * u x) =ᵐ[ouMeasure a]
      (Ioo p q).indicator (fun x => u x) := by
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Ioo) (hμs := hfin) (c := (1 : ℂ))] with x hx
    rw [hx]
    by_cases hxm : x ∈ Ioo p q
    · simp [hxm]
    · simp [hxm]
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioo]

lemma intervalAvgCLM_ouRep_eq {a p q : ℝ} (ha : 0 < a) (hp : 0 ≤ p) (hpq : p < q)
    {u : HSpace a} (hu : u ∈ formDomain ha) :
    intervalAvgCLM a p q hp hpq u =
      ((ouMeasure a (Ioo p q)).toReal : ℂ)⁻¹ * ∫ x in Ioo p q, ouRep ha u x ∂(ouMeasure a) := by
  rw [intervalAvgCLM_apply_eq]
  congr 1
  have hsub : Ioo p q ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_le_of_lt hp hx.1
  have hae : ∀ᵐ x ∂(ouMeasure a).restrict (Ioo p q), u x = ouRep ha u x := by
    have h1 := (ouRep_spec ha hu).2.1
    exact ae_restrict_of_ae_restrict_of_subset hsub (ae_restrict_of_ae h1)
  exact integral_congr_ae hae

lemma norm_intervalAvgCLM_sub_ouRep_le {a p q : ℝ} (ha : 0 < a) (hp : 0 ≤ p) (hpq : p < q)
    {u : HSpace a} (hu : u ∈ formDomain ha) {x₀ ε : ℝ} (_hε : 0 ≤ ε)
    (hnear : ∀ x ∈ Ioo p q, ‖ouRep ha u x - ouRep ha u x₀‖ ≤ ε) :
    ‖intervalAvgCLM a p q hp hpq u - ouRep ha u x₀‖ ≤ ε := by
  obtain ⟨hpos, hfin⟩ := ouMeasure_Ioo_pos_and_ne_top (a := a) hp hpq
  have hμpos : 0 < (ouMeasure a (Ioo p q)).toReal := ENNReal.toReal_pos hpos.ne' hfin
  have hsub : Ioo p q ⊆ Ici (0 : ℝ) := fun x hx => hp.trans hx.1.le
  have hcont : ContinuousOn (ouRep ha u) (Icc p q) :=
    (ouRep_spec ha hu).1.mono (fun x hx => hp.trans hx.1)
  have : IsFiniteMeasure ((ouMeasure a).restrict (Ioo p q)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hfin⟩
  have hint : IntegrableOn (ouRep ha u) (Ioo p q) (ouMeasure a) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    exact IntegrableOn.of_bound (lt_top_iff_ne_top.mpr hfin)
      ((hcont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) M
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => hM x (Ioo_subset_Icc_self hx))
  have hint_const : IntegrableOn (fun _ => ouRep ha u x₀) (Ioo p q) (ouMeasure a) :=
    integrableOn_const hfin
  have hconst_int : ∫ _ in Ioo p q, ouRep ha u x₀ ∂(ouMeasure a) =
      ((ouMeasure a (Ioo p q)).toReal : ℂ) • ouRep ha u x₀ := by
    rw [setIntegral_const, Measure.real_def, Complex.real_smul]
    rfl
  have hdiff : intervalAvgCLM a p q hp hpq u - ouRep ha u x₀ =
      ((ouMeasure a (Ioo p q)).toReal : ℂ)⁻¹ *
        ∫ x in Ioo p q, (ouRep ha u x - ouRep ha u x₀) ∂(ouMeasure a) := by
    rw [intervalAvgCLM_ouRep_eq ha hp hpq hu, integral_sub hint hint_const, hconst_int,
      smul_eq_mul, mul_sub]
    have hne : ((ouMeasure a (Ioo p q)).toReal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμpos.ne'
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  rw [hdiff, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hμpos.le]
  have hbd : ‖∫ x in Ioo p q, (ouRep ha u x - ouRep ha u x₀) ∂(ouMeasure a)‖ ≤
      (ouMeasure a (Ioo p q)).toReal * ε := by
    calc ‖∫ x in Ioo p q, (ouRep ha u x - ouRep ha u x₀) ∂(ouMeasure a)‖
        ≤ ∫ x in Ioo p q, ‖ouRep ha u x - ouRep ha u x₀‖ ∂(ouMeasure a) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Ioo p q, ε ∂(ouMeasure a) := by
          refine setIntegral_mono_on (hint.sub hint_const).norm (integrableOn_const hfin)
            measurableSet_Ioo fun x hx => hnear x hx
      _ = (ouMeasure a (Ioo p q)).toReal * ε := by
          rw [setIntegral_const, Measure.real, smul_eq_mul]
  calc (ouMeasure a (Ioo p q)).toReal⁻¹ *
        ‖∫ x in Ioo p q, (ouRep ha u x - ouRep ha u x₀) ∂(ouMeasure a)‖
      ≤ (ouMeasure a (Ioo p q)).toReal⁻¹ * ((ouMeasure a (Ioo p q)).toReal * ε) :=
        mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hμpos.le)
    _ = ε := by field_simp [hμpos.ne']

lemma norm_intervalAvgCLM_le_stripSup_fst {a P M p q : ℝ} (ha : 0 < a) (hP : 0 < P)
    (hp : 0 ≤ p) (hpq : p < q) (hsub : Ioo p q ⊆ R10.obsStrip P M)
    {U : H2Space a} (hU : R10.pairFormDomain ha U) :
    ‖intervalAvgCLM a p q hp hpq U.1‖ ≤ R10.stripSup ha P M U := by
  obtain ⟨hpos, hfin⟩ := ouMeasure_Ioo_pos_and_ne_top (a := a) hp hpq
  have hμpos : 0 < (ouMeasure a (Ioo p q)).toReal := ENNReal.toReal_pos hpos.ne' hfin
  rw [intervalAvgCLM_ouRep_eq ha hp hpq hU.1, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hμpos.le]
  have hcont : ContinuousOn (ouRep ha U.1) (Icc p q) :=
    (ouRep_spec ha hU.1).1.mono (fun x hx => hp.trans hx.1)
  have hint : IntegrableOn (ouRep ha U.1) (Ioo p q) (ouMeasure a) := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    exact IntegrableOn.of_bound (lt_top_iff_ne_top.mpr hfin)
      ((hcont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) B
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => hB x (Ioo_subset_Icc_self hx))
  have hbd : ‖∫ x in Ioo p q, ouRep ha U.1 x ∂(ouMeasure a)‖ ≤
      (ouMeasure a (Ioo p q)).toReal * R10.stripSup ha P M U := by
    calc ‖∫ x in Ioo p q, ouRep ha U.1 x ∂(ouMeasure a)‖
        ≤ ∫ x in Ioo p q, ‖ouRep ha U.1 x‖ ∂(ouMeasure a) := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Ioo p q, R10.stripSup ha P M U ∂(ouMeasure a) :=
          setIntegral_mono_on hint.norm (integrableOn_const hfin) measurableSet_Ioo fun x hx =>
            R10.norm_ouRep_fst_le_stripSup hP hU (hsub hx)
      _ = (ouMeasure a (Ioo p q)).toReal * R10.stripSup ha P M U := by
          rw [setIntegral_const, Measure.real, smul_eq_mul]
  calc (ouMeasure a (Ioo p q)).toReal⁻¹ * ‖∫ x in Ioo p q, ouRep ha U.1 x ∂(ouMeasure a)‖
      ≤ (ouMeasure a (Ioo p q)).toReal⁻¹ *
          ((ouMeasure a (Ioo p q)).toReal * R10.stripSup ha P M U) :=
        mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hμpos.le)
    _ = R10.stripSup ha P M U := by field_simp [hμpos.ne']

lemma norm_intervalAvgCLM_le_stripSup_snd {a P M p q : ℝ} (ha : 0 < a) (hP : 0 < P)
    (hp : 0 ≤ p) (hpq : p < q) (hsub : Ioo p q ⊆ R10.obsStrip P M)
    {U : H2Space a} (hU : R10.pairFormDomain ha U) :
    ‖intervalAvgCLM a p q hp hpq U.2‖ ≤ R10.stripSup ha P M U := by
  obtain ⟨hpos, hfin⟩ := ouMeasure_Ioo_pos_and_ne_top (a := a) hp hpq
  have hμpos : 0 < (ouMeasure a (Ioo p q)).toReal := ENNReal.toReal_pos hpos.ne' hfin
  rw [intervalAvgCLM_ouRep_eq ha hp hpq hU.2, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hμpos.le]
  have hcont : ContinuousOn (ouRep ha U.2) (Icc p q) :=
    (ouRep_spec ha hU.2).1.mono (fun x hx => hp.trans hx.1)
  have hint : IntegrableOn (ouRep ha U.2) (Ioo p q) (ouMeasure a) := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    exact IntegrableOn.of_bound (lt_top_iff_ne_top.mpr hfin)
      ((hcont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) B
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => hB x (Ioo_subset_Icc_self hx))
  have hbd : ‖∫ x in Ioo p q, ouRep ha U.2 x ∂(ouMeasure a)‖ ≤
      (ouMeasure a (Ioo p q)).toReal * R10.stripSup ha P M U := by
    calc ‖∫ x in Ioo p q, ouRep ha U.2 x ∂(ouMeasure a)‖
        ≤ ∫ x in Ioo p q, ‖ouRep ha U.2 x‖ ∂(ouMeasure a) := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Ioo p q, R10.stripSup ha P M U ∂(ouMeasure a) :=
          setIntegral_mono_on hint.norm (integrableOn_const hfin) measurableSet_Ioo fun x hx =>
            R10.norm_ouRep_snd_le_stripSup hP hU (hsub hx)
      _ = (ouMeasure a (Ioo p q)).toReal * R10.stripSup ha P M U := by
          rw [setIntegral_const, Measure.real, smul_eq_mul]
  calc (ouMeasure a (Ioo p q)).toReal⁻¹ * ‖∫ x in Ioo p q, ouRep ha U.2 x ∂(ouMeasure a)‖
      ≤ (ouMeasure a (Ioo p q)).toReal⁻¹ *
          ((ouMeasure a (Ioo p q)).toReal * R10.stripSup ha P M U) :=
        mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hμpos.le)
    _ = R10.stripSup ha P M U := by field_simp [hμpos.ne']

/-- When `1 < P`, `0 < M`, and `innerC0 + M log P < P` (which holds for large `P`), the observation
strip `R10.obsStrip P M` is a nondegenerate closed interval `[x_lo, x_hi]` with `0 ≤ x_lo < x_hi`. -/
lemma obsStrip_nondegenerate {P M : ℝ} (hP : 1 < P) (hM : 0 < M) :
    let xlo := max 0 (xof P innerC0 (-(M * Real.log P)))
    let xhi := xof P innerC0 (M * Real.log P)
    R10.obsStrip P M = Icc xlo xhi ∧ 0 ≤ xlo ∧
      (innerC0 < P + M * Real.log P → xlo < xhi) := by
  have hP0 : 0 < P := lt_trans zero_lt_one hP
  have hlog : 0 < Real.log P := Real.log_pos hP
  refine ⟨R10.obsStrip_eq_Icc hP0, le_max_left _ _, fun hci => ?_⟩
  apply max_lt
  · unfold xof
    have h1 : 0 < (P + M * Real.log P - innerC0) / P := div_pos (by linarith) hP0
    have h2 : 1 + (M * Real.log P - innerC0) / P = (P + M * Real.log P - innerC0) / P := by
      field_simp [hP0.ne']; ring
    linarith
  · unfold xof
    have : -(M * Real.log P) < M * Real.log P := by nlinarith
    have : (-(M * Real.log P) - innerC0) / P < (M * Real.log P - innerC0) / P :=
      div_lt_div_of_pos_right (by linarith) hP0
    linarith

/-- For any `x₀ ∈ Icc a b` with `a < b` and `δ > 0`, there is a subinterval `Ioo p q ⊆ Icc a b`
with `p < q` and `Ioo p q ⊆ Ioo (x₀ - δ) (x₀ + δ)`. -/
lemma exists_subIoo_near {a b x₀ δ : ℝ} (hab : a < b) (hx₀ : x₀ ∈ Icc a b) (hδ : 0 < δ) :
    ∃ p q : ℝ, a ≤ p ∧ p < q ∧ q ≤ b ∧ ∀ x ∈ Ioo p q, |x - x₀| < δ := by
  set p := max a (x₀ - δ / 2)
  set q := min b (x₀ + δ / 2)
  have hpq : p < q := by
    simp only [p, q, lt_min_iff, max_lt_iff]
    exact ⟨⟨hab, by linarith [hx₀.2]⟩, ⟨by linarith [hx₀.1], by linarith⟩⟩
  refine ⟨p, q, le_max_left _ _, hpq, min_le_left _ _, fun x hx => ?_⟩
  have h1 : x₀ - δ / 2 < x := lt_of_le_of_lt (le_max_right _ _) hx.1
  have h2 : x < x₀ + δ / 2 := lt_of_lt_of_le hx.2 (min_le_right _ _)
  rw [abs_lt]; constructor <;> linarith

/-- **Minkowski / Bochner integral bound for `R10.y0Norm`**: if `F : ℝ → H2Space a` is Bochner
integrable on a measurable set `s`, `F t ∈ pairFormDomain ha` for a.e. `t ∈ s`, the integral
`∫ t in s, F t` lies in `pairFormDomain ha`, and `t ↦ R10.y0Norm ha Pr P M (F t)` is integrable
on `s`, then `R10.y0Norm ha Pr P M (∫ t in s, F t) ≤ ∫ t in s, R10.y0Norm ha Pr P M (F t)`. -/
theorem y0Norm_integral_le {a P M : ℝ} {Pr : CoupledProfile} {s : Set ℝ} {F : ℝ → H2Space a}
    (ha : 0 < a) (hP : 1 < P) (hM : 0 < M) (hci : innerC0 < P + M * Real.log P)
    (_hs : MeasurableSet s)
    (hF_int : IntegrableOn F s)
    (hF_dom : ∀ᵐ t ∂volume.restrict s, R10.pairFormDomain ha (F t))
    (hI_dom : R10.pairFormDomain ha (∫ t in s, F t))
    (hY_int : IntegrableOn (fun t => R10.y0Norm ha Pr P M (F t)) s) :
    R10.y0Norm ha Pr P M (∫ t in s, F t) ≤ ∫ t in s, R10.y0Norm ha Pr P M (F t) := by
  have hP0 : 0 < P := lt_trans zero_lt_one hP
  obtain ⟨hstrip_eq, hxlo_nn, hxlo_lt⟩ := obsStrip_nondegenerate hP hM
  have hxlo_lt' : max 0 (xof P innerC0 (-(M * Real.log P))) < xof P innerC0 (M * Real.log P) :=
    hxlo_lt hci
  set U := ∫ t in s, F t
  have hstrip_int : IntegrableOn (fun t => R10.stripSup ha P M (F t)) s := by
    -- We only need the upper bound via `R10.y0Norm`; prove directly using `y0Norm` bound for `stripSup`
    -- Wait: we need `∫ stripSup + ∫ weightedFuel = ∫ y0Norm`!
    -- Since `weightedFuel` is `a^{-1/4} * ‖SE.op (F t).1‖`, it is integrable directly from `hF_int`!
    have hwf_int : IntegrableOn (fun t => a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : HSpace a →L[ℂ] HSpace a) (F t).1‖) s :=
      ((((Pr.SE.op.comp (ContinuousLinearMap.fst ℂ (HSpace a) (HSpace a))).restrictScalars ℝ).integrable_comp
        hF_int).norm).const_mul _
    have heq : (fun t => R10.stripSup ha P M (F t)) =
        fun t => R10.y0Norm ha Pr P M (F t) -
          a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : HSpace a →L[ℂ] HSpace a) (F t).1‖ := by
      funext t; unfold R10.y0Norm; ring
    rw [heq]
    exact hY_int.sub hwf_int
  have hwf_int : IntegrableOn (fun t => a ^ (-(1 / 4 : ℝ)) *
      ‖(Pr.SE.op : HSpace a →L[ℂ] HSpace a) (F t).1‖) s :=
    ((((Pr.SE.op.comp (ContinuousLinearMap.fst ℂ (HSpace a) (HSpace a))).restrictScalars ℝ).integrable_comp
      hF_int).norm).const_mul _
  -- Step 1: bound `stripSup ha P M U ≤ ∫ t in s, stripSup ha P M (F t)`
  have hstrip_le : R10.stripSup ha P M U ≤ ∫ t in s, R10.stripSup ha P M (F t) := by
    refine R10.stripSup_le (integral_nonneg fun t => R10.stripSup_nonneg ha P M (F t)) fun x₀ hx₀ => ?_
    rw [hstrip_eq] at hx₀
    constructor
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      have hc1 : ContinuousWithinAt (ouRep ha U.1) (Ici 0) x₀ :=
        (ouRep_spec ha hI_dom.1).1 x₀ (hxlo_nn.trans hx₀.1)
      rw [Metric.continuousWithinAt_iff] at hc1
      obtain ⟨δ, hδ, hnear⟩ := hc1 ε hε
      obtain ⟨p, q, hap, hpq, hqb, hdist⟩ := exists_subIoo_near hxlo_lt' hx₀ hδ
      have hp0 : 0 ≤ p := hxlo_nn.trans hap
      have hsub : Ioo p q ⊆ R10.obsStrip P M := by
        rw [hstrip_eq]; intro x hx; exact ⟨hap.trans hx.1.le, hx.2.le.trans hqb⟩
      let L : H2Space a →L[ℂ] ℂ :=
        (intervalAvgCLM a p q hp0 hpq).comp (ContinuousLinearMap.fst ℂ (HSpace a) (HSpace a))
      have hclose : ‖L U - ouRep ha U.1 x₀‖ ≤ ε :=
        norm_intervalAvgCLM_sub_ouRep_le ha hp0 hpq hI_dom.1 hε.le fun x hx => by
          rw [← dist_eq_norm]
          exact (hnear (hp0.trans hx.1.le) (by simpa only [Real.dist_eq] using hdist x hx)).le
      have hLU : L U = ∫ t in s, L (F t) :=
        ((L.restrictScalars ℝ).integral_comp_comm hF_int).symm
      have hLnorm : ‖L U‖ ≤ ∫ t in s, R10.stripSup ha P M (F t) := by
        rw [hLU]
        calc ‖∫ t in s, L (F t)‖ ≤ ∫ t in s, ‖L (F t)‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ t in s, R10.stripSup ha P M (F t) := by
              refine integral_mono_ae (((L.restrictScalars ℝ).integrable_comp hF_int).norm)
                hstrip_int ?_
              filter_upwards [hF_dom] with t ht
              exact norm_intervalAvgCLM_le_stripSup_fst ha hP0 hp0 hpq hsub ht
      calc ‖ouRep ha U.1 x₀‖ = ‖L U - (L U - ouRep ha U.1 x₀)‖ := by ring_nf
        _ ≤ ‖L U‖ + ‖L U - ouRep ha U.1 x₀‖ := norm_sub_le _ _
        _ ≤ (∫ t in s, R10.stripSup ha P M (F t)) + ε := add_le_add hLnorm hclose
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      have hc2 : ContinuousWithinAt (ouRep ha U.2) (Ici 0) x₀ :=
        (ouRep_spec ha hI_dom.2).1 x₀ (hxlo_nn.trans hx₀.1)
      rw [Metric.continuousWithinAt_iff] at hc2
      obtain ⟨δ, hδ, hnear⟩ := hc2 ε hε
      obtain ⟨p, q, hap, hpq, hqb, hdist⟩ := exists_subIoo_near hxlo_lt' hx₀ hδ
      have hp0 : 0 ≤ p := hxlo_nn.trans hap
      have hsub : Ioo p q ⊆ R10.obsStrip P M := by
        rw [hstrip_eq]; intro x hx; exact ⟨hap.trans hx.1.le, hx.2.le.trans hqb⟩
      let L : H2Space a →L[ℂ] ℂ :=
        (intervalAvgCLM a p q hp0 hpq).comp (ContinuousLinearMap.snd ℂ (HSpace a) (HSpace a))
      have hclose : ‖L U - ouRep ha U.2 x₀‖ ≤ ε :=
        norm_intervalAvgCLM_sub_ouRep_le ha hp0 hpq hI_dom.2 hε.le fun x hx => by
          rw [← dist_eq_norm]
          exact (hnear (hp0.trans hx.1.le) (by simpa only [Real.dist_eq] using hdist x hx)).le
      have hLU : L U = ∫ t in s, L (F t) :=
        ((L.restrictScalars ℝ).integral_comp_comm hF_int).symm
      have hLnorm : ‖L U‖ ≤ ∫ t in s, R10.stripSup ha P M (F t) := by
        rw [hLU]
        calc ‖∫ t in s, L (F t)‖ ≤ ∫ t in s, ‖L (F t)‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ t in s, R10.stripSup ha P M (F t) := by
              refine integral_mono_ae (((L.restrictScalars ℝ).integrable_comp hF_int).norm)
                hstrip_int ?_
              filter_upwards [hF_dom] with t ht
              exact norm_intervalAvgCLM_le_stripSup_snd ha hP0 hp0 hpq hsub ht
      calc ‖ouRep ha U.2 x₀‖ = ‖L U - (L U - ouRep ha U.2 x₀)‖ := by ring_nf
        _ ≤ ‖L U‖ + ‖L U - ouRep ha U.2 x₀‖ := norm_sub_le _ _
        _ ≤ (∫ t in s, R10.stripSup ha P M (F t)) + ε := add_le_add hLnorm hclose
  -- Step 2: bound `a^{-1/4} ‖SE.op U.1‖`
  have hwf_le : a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : HSpace a →L[ℂ] HSpace a) U.1‖ ≤
      ∫ t in s, a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : HSpace a →L[ℂ] HSpace a) (F t).1‖ := by
    let LSE : H2Space a →L[ℂ] HSpace a :=
      Pr.SE.op.comp (ContinuousLinearMap.fst ℂ (HSpace a) (HSpace a))
    have hcomm : LSE U = ∫ t in s, LSE (F t) :=
      ((LSE.restrictScalars ℝ).integral_comp_comm hF_int).symm
    change a ^ (-(1 / 4 : ℝ)) * ‖LSE U‖ ≤ ∫ t in s, a ^ (-(1 / 4 : ℝ)) * ‖LSE (F t)‖
    rw [hcomm, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
      (Real.rpow_nonneg ha.le _)
  unfold R10.y0Norm
  rw [integral_add hstrip_int hwf_int]
  exact add_le_add hstrip_le hwf_le

/-- Measurability of `t ↦ R10.stripSup ha P M (F t)` on an open set `s ⊆ ℝ` whenever `F` is
continuous on `s` and takes values in `pairFormDomain ha` on `s`. -/
lemma stripSup_aestronglyMeasurable_of_continuousOn {a P M : ℝ} {s : Set ℝ} {F : ℝ → H2Space a}
    (ha : 0 < a) (hP : 1 < P) (hM : 0 < M) (hci : innerC0 < P + M * Real.log P)
    (hs : MeasurableSet s)
    (hF_cont : ContinuousOn F s)
    (hF_dom : ∀ t ∈ s, R10.pairFormDomain ha (F t)) :
    AEStronglyMeasurable (fun t => R10.stripSup ha P M (F t)) (volume.restrict s) := by
  have hP0 : 0 < P := lt_trans zero_lt_one hP
  obtain ⟨hstrip_eq, hxlo_nn, hxlo_lt⟩ := obsStrip_nondegenerate hP hM
  have hxlo_lt' : max 0 (xof P innerC0 (-(M * Real.log P))) < xof P innerC0 (M * Real.log P) :=
    hxlo_lt hci
  set xlo := max 0 (xof P innerC0 (-(M * Real.log P)))
  set xhi := xof P innerC0 (M * Real.log P)
  -- For every fixed `x₀ ∈ obsStrip P M`, `t ↦ ouRep ha (F t).1 x₀` is a pointwise limit of continuous
  -- functions `t ↦ intervalAvgCLM ... (F t).1` on `s`, hence `AEStronglyMeasurable` on `s`.
  have hmeas_pt : ∀ x₀ ∈ R10.obsStrip P M,
      AEStronglyMeasurable
        (fun t => ‖(ouRep ha (F t).1 x₀, ouRep ha (F t).2 x₀)‖) (volume.restrict s) := by
    intro x₀ hx₀
    rw [hstrip_eq] at hx₀
    have hpt1 : AEStronglyMeasurable (fun t => ouRep ha (F t).1 x₀) (volume.restrict s) := by
      have hseq : ∀ n : ℕ, ∃ p q : ℝ, xlo ≤ p ∧ p < q ∧ q ≤ xhi ∧
          ∀ x ∈ Ioo p q, |x - x₀| < (1 : ℝ) / ((n : ℝ) + 1) :=
        fun n => exists_subIoo_near hxlo_lt' hx₀ (by positivity)
      choose p q hp_lo hpq hq_hi hnear using hseq
      let fn : ℕ → ℝ → ℂ := fun n t =>
        intervalAvgCLM a (p n) (q n) (hxlo_nn.trans (hp_lo n)) (hpq n) (F t).1
      refine aestronglyMeasurable_of_tendsto_ae atTop
        (fun n => (((intervalAvgCLM a (p n) (q n) (hxlo_nn.trans (hp_lo n)) (hpq n)).continuous.comp_continuousOn
          (continuous_fst.comp_continuousOn hF_cont)).aestronglyMeasurable hs)) ?_
      filter_upwards [ae_restrict_mem hs] with t ht
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hc := (ouRep_spec ha (hF_dom t ht).1).1 x₀ (hxlo_nn.trans hx₀.1)
      rw [Metric.continuousWithinAt_iff] at hc
      obtain ⟨δ, hδ, hδ_near⟩ := hc (ε / 2) (half_pos hε)
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      refine ⟨N, fun n hn => ?_⟩
      have h1 : (1 : ℝ) / ((n : ℝ) + 1) < δ :=
        lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)) hN
      have hbd := norm_intervalAvgCLM_sub_ouRep_le ha (hxlo_nn.trans (hp_lo n)) (hpq n)
        (hF_dom t ht).1 (half_pos hε).le fun x hx => by
          rw [← dist_eq_norm]
          exact (hδ_near ((hxlo_nn.trans (hp_lo n)).trans hx.1.le)
            (by simpa only [Real.dist_eq] using (hnear n x hx).trans h1)).le
      dsimp only [Function.comp_apply]
      rw [dist_eq_norm]
      linarith
    have hpt2 : AEStronglyMeasurable (fun t => ouRep ha (F t).2 x₀) (volume.restrict s) := by
      have hseq : ∀ n : ℕ, ∃ p q : ℝ, xlo ≤ p ∧ p < q ∧ q ≤ xhi ∧
          ∀ x ∈ Ioo p q, |x - x₀| < (1 : ℝ) / ((n : ℝ) + 1) :=
        fun n => exists_subIoo_near hxlo_lt' hx₀ (by positivity)
      choose p q hp_lo hpq hq_hi hnear using hseq
      refine aestronglyMeasurable_of_tendsto_ae atTop
        (fun n => (((intervalAvgCLM a (p n) (q n) (hxlo_nn.trans (hp_lo n)) (hpq n)).continuous.comp_continuousOn
          (continuous_snd.comp_continuousOn hF_cont)).aestronglyMeasurable hs)) ?_
      filter_upwards [ae_restrict_mem hs] with t ht
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hc := (ouRep_spec ha (hF_dom t ht).2).1 x₀ (hxlo_nn.trans hx₀.1)
      rw [Metric.continuousWithinAt_iff] at hc
      obtain ⟨δ, hδ, hδ_near⟩ := hc (ε / 2) (half_pos hε)
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      refine ⟨N, fun n hn => ?_⟩
      have h1 : (1 : ℝ) / ((n : ℝ) + 1) < δ :=
        lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)) hN
      have hbd := norm_intervalAvgCLM_sub_ouRep_le ha (hxlo_nn.trans (hp_lo n)) (hpq n)
        (hF_dom t ht).2 (half_pos hε).le fun x hx => by
          rw [← dist_eq_norm]
          exact (hδ_near ((hxlo_nn.trans (hp_lo n)).trans hx.1.le)
            (by simpa only [Real.dist_eq] using (hnear n x hx).trans h1)).le
      dsimp only [Function.comp_apply]
      rw [dist_eq_norm]
      linarith
    exact (hpt1.prodMk hpt2).norm
  -- Express `stripSup` as a countable supremum over a countable dense subset of `obsStrip P M`
  obtain ⟨D_strip, hD_cnt, hD_sub, hD_dense⟩ :=
    TopologicalSpace.exists_countable_dense_subset (R10.obsStrip P M)
  have hD_ne : D_strip.Nonempty := by
    have hne : (R10.obsStrip P M).Nonempty := ⟨xlo, by rw [hstrip_eq]; exact ⟨le_rfl, hxlo_lt'.le⟩⟩
    obtain ⟨x, hx⟩ := hne
    by_contra hEmp
    rw [Set.not_nonempty_iff_eq_empty] at hEmp
    rw [hEmp, closure_empty] at hD_dense
    exact hD_dense hx
  have : Countable D_strip := hD_cnt.to_subtype
  have : Nonempty D_strip := hD_ne.to_subtype
  -- Using ENNReal `⨆` over the countable set `D_strip` avoids `BddAbove` hypotheses in measurability
  have hmeas_sup : AEStronglyMeasurable
      (fun t => (⨆ d : D_strip, ENNReal.ofReal ‖(ouRep ha (F t).1 d.1, ouRep ha (F t).2 d.1)‖).toReal)
      (volume.restrict s) := by
    have h1 : AEMeasurable
        (fun t => ⨆ d : D_strip, ENNReal.ofReal ‖(ouRep ha (F t).1 d.1, ouRep ha (F t).2 d.1)‖)
        (volume.restrict s) :=
      AEMeasurable.iSup fun d => (hmeas_pt d.1 (hD_sub d.2)).aemeasurable.ennreal_ofReal
    exact (h1.ennreal_toReal).aestronglyMeasurable
  refine hmeas_sup.congr ?_
  filter_upwards [ae_restrict_mem hs] with t ht
  have hUt := hF_dom t ht
  have hcont_t : ContinuousOn (fun x => ‖(ouRep ha (F t).1 x, ouRep ha (F t).2 x)‖)
      (R10.obsStrip P M) :=
    (((ouRep_spec ha hUt.1).1.mono (R10.obsStrip_subset_Ici P M)).prodMk
      ((ouRep_spec ha hUt.2).1.mono (R10.obsStrip_subset_Ici P M))).norm
  have hbdd : BddAbove ((fun x => ‖(ouRep ha (F t).1 x, ouRep ha (F t).2 x)‖) '' R10.obsStrip P M) :=
    R10.stripSup_bddAbove hP0 hUt
  have hSup_eq : (⨆ d : D_strip, ENNReal.ofReal ‖(ouRep ha (F t).1 d.1, ouRep ha (F t).2 d.1)‖) =
      ENNReal.ofReal (R10.stripSup ha P M (F t)) := by
    apply le_antisymm
    · refine iSup_le fun d => ENNReal.ofReal_le_ofReal ?_
      exact R10.norm_pair_ouRep_le_stripSup hP0 hUt (hD_sub d.2)
    · rw [ENNReal.ofReal_le_iff_le_toReal (by
        refine ne_of_lt (lt_of_le_of_lt (iSup_le fun d => ENNReal.ofReal_le_ofReal
          (R10.norm_pair_ouRep_le_stripSup hP0 hUt (hD_sub d.2))) ENNReal.ofReal_lt_top))]
      refine Real.sSup_le ?_ ENNReal.toReal_nonneg
      rintro _ ⟨x, hx, rfl⟩
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hcx := hcont_t x hx
      rw [Metric.continuousWithinAt_iff] at hcx
      obtain ⟨δ, hδ, hnear⟩ := hcx ε hε
      have hxcl : x ∈ closure D_strip := hD_dense hx
      rw [Metric.mem_closure_iff] at hxcl
      obtain ⟨d, hd, hdx⟩ := hxcl δ hδ
      have h1 : ‖(ouRep ha (F t).1 x, ouRep ha (F t).2 x)‖ ≤
          ‖(ouRep ha (F t).1 d, ouRep ha (F t).2 d)‖ + ε := by
        have := hnear (hD_sub hd) (by rw [dist_comm]; exact hdx)
        rw [Real.dist_eq] at this
        linarith [(abs_le.mp this.le).1]
      have h2 : ‖(ouRep ha (F t).1 d, ouRep ha (F t).2 d)‖ ≤
          (⨆ d' : D_strip, ENNReal.ofReal ‖(ouRep ha (F t).1 d'.1, ouRep ha (F t).2 d'.1)‖).toReal := by
        have hle : ENNReal.ofReal ‖(ouRep ha (F t).1 d, ouRep ha (F t).2 d)‖ ≤
            ⨆ d' : D_strip, ENNReal.ofReal ‖(ouRep ha (F t).1 d'.1, ouRep ha (F t).2 d'.1)‖ :=
          le_iSup (fun d' : D_strip =>
            ENNReal.ofReal ‖(ouRep ha (F t).1 d'.1, ouRep ha (F t).2 d'.1)‖) ⟨d, hd⟩
        have hfin : (⨆ d' : D_strip,
            ENNReal.ofReal ‖(ouRep ha (F t).1 d'.1, ouRep ha (F t).2 d'.1)‖) ≠ ⊤ :=
          ne_of_lt (lt_of_le_of_lt (iSup_le fun d' => ENNReal.ofReal_le_ofReal
            (R10.norm_pair_ouRep_le_stripSup hP0 hUt (hD_sub d'.2))) ENNReal.ofReal_lt_top)
        have := ENNReal.toReal_mono hfin hle
        rwa [ENNReal.toReal_ofReal (norm_nonneg _)] at this
      linarith
  rw [hSup_eq, ENNReal.toReal_ofReal (R10.stripSup_nonneg ha P M (F t))]

/-- Continuity of `t ↦ S.fieldKernelA t g` on `Ioi 0` and on `Iio 0`. -/
lemma continuousOn_fieldKernelA_Ioi {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D) (g : H2Space a) :
    ContinuousOn (fun t : ℝ => S.fieldKernelA t g) (Ioi (0 : ℝ)) := by
  let πR : AugSpace a →L[ℂ] H2Space a :=
    ContinuousLinearMap.fst ℂ (H2Space a) ℂ +
      (ContinuousLinearMap.snd ℂ (H2Space a) ℂ).smulRight (refColAt ν β a)
  have hcont : ContinuousOn (fun t : ℝ => πR (S.augSemigroup t (S.projStable (g, 0)))) (Ioi 0) :=
    fun t ht => (πR.continuous.continuousAt.comp
      (((ContinuousLinearMap.apply ℂ (AugSpace a) _).continuous.continuousAt.comp
        (Sectorial.semigroup_hasDerivAt S.hresB ht).continuousAt))).continuousWithinAt
  exact hcont.congr fun t ht => by
    simp only [FiveModeData.fieldKernelA, FiveModeData.splitKernel, ht.out, ↓reduceIte]; rfl

lemma continuousOn_fieldKernelA_Iio {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D) (g : H2Space a) :
    ContinuousOn (fun t : ℝ => S.fieldKernelA t g) (Iio (0 : ℝ)) := by
  let πR : AugSpace a →L[ℂ] H2Space a :=
    ContinuousLinearMap.fst ℂ (H2Space a) ℂ +
      (ContinuousLinearMap.snd ℂ (H2Space a) ℂ).smulRight (refColAt ν β a)
  have hcont : Continuous (fun t : ℝ =>
      πR (-(∑ j ∈ unstableModes,
        (Real.exp (S.eig j * t) : ℂ) • (S.PsiAug j (g, 0) • S.PhiAug j)))) := by
    fun_prop
  exact hcont.continuousOn.congr fun t ht => by
    have hnot : ¬ (0 < t) := not_lt.mpr (le_of_lt ht.out)
    simp only [FiveModeData.fieldKernelA, FiveModeData.splitKernel, hnot, ht.out, ↓reduceIte]; rfl

end Y0Integral

/-! ### 6. Reference scale threshold helper (`a ≥ 1`, `P` large, `innerC0 + M log P < P`) -/

/-- For `1/2 ≤ ν < 1`, `refA ν β → ∞` and `refP ν β = Pstar (refA ν β)` dominates any fixed
multiple of `a`, `log P`, or `e^{a / 4}`. -/
lemma eventually_refP_large {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (M : ℝ) :
    ∃ β0 : ℝ, 1 < β0 ∧ ∀ β ≥ β0,
      1 ≤ refA ν β ∧ 1 < refP ν β ∧ innerC0 < refP ν β + M * Real.log (refP ν β) := by
  have ha_top := famA_tendsto_atTop canonColdFamily ⟨hν1, hν2.le⟩
  have hP_top : Tendsto (fun β => refP ν β) atTop atTop := by
    refine Filter.tendsto_atTop_mono' atTop ?_ (Real.tendsto_exp_atTop.comp
      (Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) ha_top))
    filter_upwards [ha_top.eventually_ge_atTop 1] with β hβ
    have ha1 : 1 ≤ refA ν β := hβ
    have hsq : 1 ≤ √(refA ν β) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ha1
    have hPb : √(refA ν β) * Real.exp (refA ν β / 2) ≤ refP ν β := (Pstar_bounds ha1).1
    have hexp : 0 < Real.exp (refA ν β / 2) := Real.exp_pos _
    calc Real.exp (refA ν β / 2) = 1 * Real.exp (refA ν β / 2) := (one_mul _).symm
      _ ≤ √(refA ν β) * Real.exp (refA ν β / 2) := mul_le_mul_of_nonneg_right hsq hexp.le
      _ ≤ refP ν β := hPb
  have hev : ∀ᶠ β in atTop,
      1 ≤ refA ν β ∧ 1 < refP ν β ∧ max (|innerC0| + 1) (|M| + 2) ≤ refP ν β := by
    filter_upwards [ha_top.eventually_ge_atTop 1,
      hP_top.eventually_gt_atTop 1,
      hP_top.eventually_ge_atTop (max (|innerC0| + 1) (|M| + 2))] with β h1 h2 h3
    exact ⟨h1, h2, h3⟩
  -- Also ensure `|M| * log P ≤ P / 2` so `innerC0 < P + M log P` regardless of sign of `M`
  have hlog_div : Tendsto (fun P : ℝ => Real.log P / P) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hMlog : ∀ᶠ β in atTop, |M| * Real.log (refP ν β) ≤ refP ν β / 2 := by
    have h1 : Tendsto (fun β => |M| * (Real.log (refP ν β) / refP ν β)) atTop (𝓝 0) := by
      simpa using (hlog_div.comp hP_top).const_mul |M|
    filter_upwards [h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hP_top.eventually_gt_atTop 1] with β hlt hP1
    have hP0 : 0 < refP ν β := lt_trans zero_lt_one hP1
    have : |M| * Real.log (refP ν β) / refP ν β < 1 / 2 := by
      simpa [mul_div_assoc] using hlt
    rw [div_lt_iff₀ hP0] at this
    linarith
  have hP2 : ∀ᶠ β in atTop, 2 * (|innerC0| + 1) ≤ refP ν β :=
    hP_top.eventually_ge_atTop (2 * (|innerC0| + 1))
  obtain ⟨β0, hβ0⟩ := Filter.eventually_atTop.mp (hev.and (hMlog.and hP2))
  refine ⟨max β0 2, by linarith [le_max_right β0 2], fun β hβ => ?_⟩
  obtain ⟨⟨ha1, hP1, _⟩, hml, hP2'⟩ := hβ0 β (le_trans (le_max_left _ _) hβ)
  refine ⟨ha1, hP1, ?_⟩
  have hlog0 : 0 ≤ Real.log (refP ν β) := Real.log_nonneg hP1.le
  have h1 : -(M * Real.log (refP ν β)) ≤ |M| * Real.log (refP ν β) := by
    have := neg_le_abs M
    nlinarith
  have h2 : innerC0 ≤ |innerC0| := le_abs_self innerC0
  linarith

/-! ### 7. Deliverable #43: Lemma `uc8:rawobs` (`uc8_rawobs_statement'`) -/

set_option maxHeartbeats 1600000 in
/-- **Delivered Theorem #43 (`uc8:rawobs`, paper line 27473).**
Chained from `fimiv7:spectral` (`fimiv7_spectral_statement' PF`) and Corollary
`artificialv4:fullkernel` (`Need.artificialv4_fullkernel PF C`). -/
theorem uc8_rawobs_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData)
    (hspec : fimiv7_spectral_statement' PF)
    (hfk : Need.artificialv4_fullkernel PF C) :
    uc8_rawobs_statement' PF C := by
  intro hν1 hν2
  obtain ⟨βspec, hβspec_min, hspecAll⟩ := hspec
  obtain ⟨c, b, N₀, βfk, hc, hb, hβfk_min, hfkAll⟩ := hfk hν1 hν2
  obtain ⟨βL, _, hLarge⟩ := eventually_refP_large (by linarith) hν2 C.M
  set N := N₀.mul (N₀.add (PosPoly.const 2 two_pos))
  set βstar := max (max βspec βfk) βL
  have hβmin : βmin ≤ βstar := le_trans hβspec_min (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨c, b, N, βstar, hc, hb, hβmin, fun β hβ hβs => ?_⟩
  intro a P D S Kobs
  have hβspec' : βspec ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβs
  have hβfk' : βfk ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβs
  have hβL' : βL ≤ β := le_trans (le_max_right _ _) hβs
  obtain ⟨ha1, hP1, hci⟩ := hLarge β hβL'
  have hP0 : 0 < P := lt_trans zero_lt_one hP1
  obtain ⟨_, hFeig, _, _⟩ := hspecAll β hβ hβspec'
  have hellF : S.ellCLM (refColAt ν β a) = 1 := ellCLM_refColAt_eq_one S hFeig
  obtain ⟨hFaY0, hprep_fk, hburn_fk⟩ := hfkAll β hβ hβfk'
  -- Algebraic identities for `t ≠ 0`
  have hIdent : ∀ t : ℝ, t ≠ 0 → ∀ g : H2Space a,
      let out := S.splitKernel t (g, 0)
      let k' := (P : ℂ) * S.ellCLM out.1
      S.ellCLM (S.fieldKernelA t g) = out.2 + k' / (P : ℂ) ∧
      S.fieldKernelA t g - S.ellCLM (S.fieldKernelA t g) • refColAt ν β a =
        out.1 - (k' / (P : ℂ)) • refColAt ν β a := by
    intro t _ g
    let out := S.splitKernel t (g, 0)
    have hPne : (P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP0.ne'
    have h1 : S.ellCLM (S.fieldKernelA t g) = out.2 + ((P : ℂ) * S.ellCLM out.1) / (P : ℂ) := by
      unfold FiveModeData.fieldKernelA
      rw [map_add, map_smul, hellF, smul_eq_mul, mul_one, mul_div_cancel_left₀ _ hPne, add_comm]
    refine ⟨h1, ?_⟩
    rw [h1]
    unfold FiveModeData.fieldKernelA
    simp only [add_smul]
    abel
  -- Pointwise domination `Kobs t g ≤ (N₀(a) + 2) * Fobs t g` for `t ≠ 0` and measurability on `ℝ`
  have hKobs_le : ∀ t : ℝ, t ≠ 0 → ∀ g : H2Space a,
      R10.y0Norm D.ha D.prof P C.M
          (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (S.fieldKernelA t g)) +
        ‖R10.pinX D.ha wPin P (profW' ν β) (S.fieldKernelA t g)‖ ≤
        (N₀.eval a + 2) *
          (R10.y0Norm D.ha D.prof P C.M (S.splitKernel t (g, 0)).1 +
            ‖(S.splitKernel t (g, 0)).2‖ + ‖(P : ℂ) * S.ellCLM (S.splitKernel t (g, 0)).1‖) := by
    intro t ht g
    let out := S.splitKernel t (g, 0)
    let k' := (P : ℂ) * S.ellCLM out.1
    have hdom_K := R10.pairFormDomain.of_ouDomain (fieldKernelA_mem_dom S ht g)
    have hdom_out := R10.pairFormDomain.of_ouDomain (splitKernel_mem_dom S ht g)
    have hdom_Fa := R10.pairFormDomain.of_ouDomain S.hFa_dom
    have hpinX_eq : R10.pinX D.ha wPin P (profW' ν β) (S.fieldKernelA t g) =
        S.ellCLM (S.fieldKernelA t g) :=
      R10.pinX_eq_pinCLM S.hP_pos S.hwPin.1.continuous S.hwPin.2.1 hdom_K.2
    obtain ⟨h1, h2⟩ := hIdent t ht g
    have hQp_eq : R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (S.fieldKernelA t g) =
        out.1 - (k' / (P : ℂ)) • refColAt ν β a := by
      unfold R10.pinProj
      rw [hpinX_eq]
      exact h2
    have hnorm_div : ‖k' / (P : ℂ)‖ = ‖k'‖ / P := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hP0.le]
    have hQp_bd : R10.y0Norm D.ha D.prof P C.M
        (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (S.fieldKernelA t g)) ≤
        R10.y0Norm D.ha D.prof P C.M out.1 + N₀.eval a * ‖k'‖ := by
      rw [hQp_eq]
      calc R10.y0Norm D.ha D.prof P C.M (out.1 - (k' / (P : ℂ)) • refColAt ν β a)
          ≤ R10.y0Norm D.ha D.prof P C.M out.1 +
              R10.y0Norm D.ha D.prof P C.M ((k' / (P : ℂ)) • refColAt ν β a) :=
            R10.y0Norm_sub_le hP0 hdom_out (hdom_Fa.smul _)
        _ ≤ R10.y0Norm D.ha D.prof P C.M out.1 +
              ‖k' / (P : ℂ)‖ * R10.y0Norm D.ha D.prof P C.M (refColAt ν β a) :=
            add_le_add le_rfl (R10.y0Norm_smul_le hP0 _ hdom_Fa)
        _ ≤ R10.y0Norm D.ha D.prof P C.M out.1 + (‖k'‖ / P) * (N₀.eval a * P) := by
            rw [hnorm_div]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hFaY0 (div_nonneg (norm_nonneg _) hP0.le))
        _ = R10.y0Norm D.ha D.prof P C.M out.1 + N₀.eval a * ‖k'‖ := by
            field_simp [hP0.ne']
    have hpin_bd : ‖R10.pinX D.ha wPin P (profW' ν β) (S.fieldKernelA t g)‖ ≤
        ‖out.2‖ + ‖k'‖ := by
      rw [hpinX_eq, h1]
      calc ‖out.2 + k' / (P : ℂ)‖ ≤ ‖out.2‖ + ‖k' / (P : ℂ)‖ := norm_add_le _ _
        _ = ‖out.2‖ + ‖k'‖ / P := by rw [hnorm_div]
        _ ≤ ‖out.2‖ + ‖k'‖ := by
            gcongr; exact div_le_self (norm_nonneg _) hP1.le
    have hYnn := R10.y0Norm_nonneg D.ha D.prof P C.M out.1
    have hN0nn := N₀.eval_nonneg D.ha.le
    nlinarith [norm_nonneg out.2, norm_nonneg k']
  -- Measurability of `t ↦ Kobs t g` on `ℝ` (via `Ioi 0` and `Iio 0`, ignoring the null point `0`)
  have hKobs_meas : ∀ g : H2Space a,
      AEStronglyMeasurable (fun t : ℝ =>
        R10.y0Norm D.ha D.prof P C.M
            (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (S.fieldKernelA t g)) +
          ‖R10.pinX D.ha wPin P (profW' ν β) (S.fieldKernelA t g)‖) volume := by
    intro g
    let QpCLM : H2Space a →L[ℂ] H2Space a :=
      ContinuousLinearMap.id ℂ (H2Space a) - S.ellCLM.smulRight (refColAt ν β a)
    have hQp_ae : ∀ t : ℝ, t ≠ 0 →
        R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (S.fieldKernelA t g) =
          QpCLM (S.fieldKernelA t g) := by
      intro t ht
      have hdom := R10.pairFormDomain.of_ouDomain (fieldKernelA_mem_dom S ht g)
      unfold R10.pinProj
      rw [R10.pinX_eq_pinCLM S.hP_pos S.hwPin.1.continuous S.hwPin.2.1 hdom.2]; rfl
    have hpin_ae : ∀ t : ℝ, t ≠ 0 →
        R10.pinX D.ha wPin P (profW' ν β) (S.fieldKernelA t g) = S.ellCLM (S.fieldKernelA t g) := by
      intro t ht
      exact R10.pinX_eq_pinCLM S.hP_pos S.hwPin.1.continuous S.hwPin.2.1
        (R10.pairFormDomain.of_ouDomain (fieldKernelA_mem_dom S ht g)).2
    have hmeas_on : ∀ (s : Set ℝ), MeasurableSet s → (∀ t ∈ s, t ≠ 0) →
        ContinuousOn (fun t => S.fieldKernelA t g) s →
        AEStronglyMeasurable (fun t : ℝ =>
          R10.y0Norm D.ha D.prof P C.M (QpCLM (S.fieldKernelA t g)) +
            ‖S.ellCLM (S.fieldKernelA t g)‖) (volume.restrict s) := by
      intro s hs hne hcont
      have hQcont : ContinuousOn (fun t => QpCLM (S.fieldKernelA t g)) s :=
        QpCLM.continuous.comp_continuousOn hcont
      have hQdom : ∀ t ∈ s, R10.pairFormDomain D.ha (QpCLM (S.fieldKernelA t g)) := fun t ht =>
        R10.pairFormDomain.sub (R10.pairFormDomain.of_ouDomain (fieldKernelA_mem_dom S (hne t ht) g))
          ((R10.pairFormDomain.of_ouDomain S.hFa_dom).smul _)
      have h1 := stripSup_aestronglyMeasurable_of_continuousOn D.ha hP1 C.hM_pos hci hs hQcont hQdom
      have h2 : AEStronglyMeasurable (fun t => a ^ (-(1 / 4 : ℝ)) *
          ‖(D.prof.SE.op : HSpace a →L[ℂ] HSpace a) (QpCLM (S.fieldKernelA t g)).1‖)
          (volume.restrict s) :=
        (((D.prof.SE.op.continuous.comp_continuousOn (continuous_fst.comp_continuousOn hQcont)).norm).const_mul _).aestronglyMeasurable hs
      have h3 : AEStronglyMeasurable (fun t => ‖S.ellCLM (S.fieldKernelA t g)‖)
          (volume.restrict s) :=
        ((S.ellCLM.continuous.comp_continuousOn hcont).norm).aestronglyMeasurable hs
      exact (h1.add h2).add h3
    have hm1 := hmeas_on (Ioi 0) measurableSet_Ioi (fun _ ht => ne_of_gt ht)
      (continuousOn_fieldKernelA_Ioi S g)
    have hm2 := hmeas_on (Iio 0) measurableSet_Iio (fun _ ht => ne_of_lt ht)
      (continuousOn_fieldKernelA_Iio S g)
    have hcompl : (Ioi (0 : ℝ) ∪ Iio (0 : ℝ))ᶜ = {0} := by
      ext t; simp
    have hμ0 : volume ((Ioi (0 : ℝ) ∪ Iio (0 : ℝ))ᶜ) = 0 := by
      rw [hcompl, Real.volume_singleton]
    have hm_union : AEStronglyMeasurable (fun t : ℝ =>
        R10.y0Norm D.ha D.prof P C.M (QpCLM (S.fieldKernelA t g)) +
          ‖S.ellCLM (S.fieldKernelA t g)‖) (volume.restrict (Ioi 0 ∪ Iio 0)) :=
      aestronglyMeasurable_union_iff.mpr ⟨hm1, hm2⟩
    have hm_all : AEStronglyMeasurable (fun t : ℝ =>
        R10.y0Norm D.ha D.prof P C.M (QpCLM (S.fieldKernelA t g)) +
          ‖S.ellCLM (S.fieldKernelA t g)‖) volume := by
      rwa [Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hμ0)] at hm_union
    refine hm_all.congr ?_
    have hae_ne : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [hae_ne] with t ht
    rw [hQp_ae t ht, hpin_ae t ht]
  -- Helper for combining `Integrable` and the `L¹ + pointwise` bound from `Fobs`
  have hCombine : ∀ (g : H2Space a) (B : ℝ),
      Integrable (fun t : ℝ => Real.exp (c * a * |t|) *
        (R10.y0Norm D.ha D.prof P C.M (S.splitKernel t (g, 0)).1 +
          ‖(S.splitKernel t (g, 0)).2‖ + ‖(P : ℂ) * S.ellCLM (S.splitKernel t (g, 0)).1‖)) →
      (∀ t : ℝ, t ≠ 0 →
        (∫ s : ℝ, Real.exp (c * a * |s|) *
          (R10.y0Norm D.ha D.prof P C.M (S.splitKernel s (g, 0)).1 +
            ‖(S.splitKernel s (g, 0)).2‖ + ‖(P : ℂ) * S.ellCLM (S.splitKernel s (g, 0)).1‖)) +
          |t| * Real.exp (b * a * |t|) *
            (R10.y0Norm D.ha D.prof P C.M (S.splitKernel t (g, 0)).1 +
              ‖(S.splitKernel t (g, 0)).2‖ + ‖(P : ℂ) * S.ellCLM (S.splitKernel t (g, 0)).1‖) ≤ B) →
      Integrable (fun t : ℝ => Real.exp (c * a * |t|) *
        (R10.y0Norm D.ha D.prof P C.M
            (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (S.fieldKernelA t g)) +
          ‖R10.pinX D.ha wPin P (profW' ν β) (S.fieldKernelA t g)‖)) ∧
      ∀ t : ℝ, t ≠ 0 →
        (∫ s : ℝ, Real.exp (c * a * |s|) *
          (R10.y0Norm D.ha D.prof P C.M
              (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (S.fieldKernelA s g)) +
            ‖R10.pinX D.ha wPin P (profW' ν β) (S.fieldKernelA s g)‖)) +
          |t| * Real.exp (b * a * |t|) *
            (R10.y0Norm D.ha D.prof P C.M
                (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (S.fieldKernelA t g)) +
              ‖R10.pinX D.ha wPin P (profW' ν β) (S.fieldKernelA t g)‖) ≤
          (N₀.eval a + 2) * B := by
    intro g B hFint hFbd
    have hKint : Integrable (fun t : ℝ => Real.exp (c * a * |t|) *
        (R10.y0Norm D.ha D.prof P C.M
            (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (S.fieldKernelA t g)) +
          ‖R10.pinX D.ha wPin P (profW' ν β) (S.fieldKernelA t g)‖)) := by
      refine (hFint.const_mul (N₀.eval a + 2)).mono' ?_ ?_
      · exact ((Real.continuous_exp.comp ((continuous_const.mul continuous_abs))).aestronglyMeasurable).mul
          (hKobs_meas g)
      · have hae_ne : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
        filter_upwards [hae_ne] with t ht
        have hnn : 0 ≤ Real.exp (c * a * |t|) *
            (R10.y0Norm D.ha D.prof P C.M
                (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (S.fieldKernelA t g)) +
              ‖R10.pinX D.ha wPin P (profW' ν β) (S.fieldKernelA t g)‖) :=
          mul_nonneg (Real.exp_pos _).le (add_nonneg (R10.y0Norm_nonneg _ _ _ _ _) (norm_nonneg _))
        rw [Real.norm_of_nonneg hnn]
        have := mul_le_mul_of_nonneg_left (hKobs_le t ht g) (Real.exp_pos (c * a * |t|)).le
        linarith
    refine ⟨hKint, fun t ht => ?_⟩
    have hae_ne : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := by rw [ae_iff]; simp
    have hint_le : (∫ s : ℝ, Real.exp (c * a * |s|) *
        (R10.y0Norm D.ha D.prof P C.M
            (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (S.fieldKernelA s g)) +
          ‖R10.pinX D.ha wPin P (profW' ν β) (S.fieldKernelA s g)‖)) ≤
        (N₀.eval a + 2) * (∫ s : ℝ, Real.exp (c * a * |s|) *
          (R10.y0Norm D.ha D.prof P C.M (S.splitKernel s (g, 0)).1 +
            ‖(S.splitKernel s (g, 0)).2‖ + ‖(P : ℂ) * S.ellCLM (S.splitKernel s (g, 0)).1‖)) := by
      rw [← integral_const_mul]
      refine integral_mono_ae hKint (hFint.const_mul _) ?_
      filter_upwards [hae_ne] with s hs
      have := mul_le_mul_of_nonneg_left (hKobs_le s hs g) (Real.exp_pos (c * a * |s|)).le
      linarith
    have hpt_le : |t| * Real.exp (b * a * |t|) *
        (R10.y0Norm D.ha D.prof P C.M
            (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (S.fieldKernelA t g)) +
          ‖R10.pinX D.ha wPin P (profW' ν β) (S.fieldKernelA t g)‖) ≤
        (N₀.eval a + 2) * (|t| * Real.exp (b * a * |t|) *
          (R10.y0Norm D.ha D.prof P C.M (S.splitKernel t (g, 0)).1 +
            ‖(S.splitKernel t (g, 0)).2‖ + ‖(P : ℂ) * S.ellCLM (S.splitKernel t (g, 0)).1‖)) := by
      have hfac : 0 ≤ |t| * Real.exp (b * a * |t|) := mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
      have := mul_le_mul_of_nonneg_left (hKobs_le t ht g) hfac
      linarith
    have hN2pos : 0 ≤ N₀.eval a + 2 := by linarith [N₀.eval_nonneg D.ha.le]
    nlinarith [hFbd t ht]
  have hNeval : N.eval a = N₀.eval a * (N₀.eval a + 2) := by
    simp [N, PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]
  have hN₀_le_N : N₀.eval a ≤ N.eval a := by
    rw [hNeval]
    nlinarith [N₀.eval_nonneg D.ha.le]
  refine ⟨hIdent, ?_, ?_⟩
  · -- Prepared source
    intro g gu gv h1 h2 hfin
    obtain ⟨hFint, hFbd⟩ := hprep_fk g gu gv h1 h2 hfin
    obtain ⟨hKint, hKbd⟩ := hCombine g (N₀.eval a / P * prepFnNorm a P C.H C.Jsp C.Kout gu gv)
      hFint hFbd
    refine ⟨hKint, fun t ht => (hKbd t ht).trans (le_of_eq ?_)⟩
    rw [hNeval]; ring
  · -- Burning source and sharper raw pin
    intro h
    obtain ⟨hFint, hFbd, hPint, hPbd⟩ := hburn_fk h
    obtain ⟨hKint, hKbd⟩ := hCombine (R10.burnSource ν D.prof h) (N₀.eval a * ‖h‖) hFint hFbd
    refine ⟨hKint, fun t ht => (hKbd t ht).trans (le_of_eq ?_), hPint, fun t ht =>
      (hPbd t ht).trans ?_⟩
    · rw [hNeval]; ring
    · exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hN₀_le_N hP0.le) (norm_nonneg h)

/-! ### 8. Deliverable #44: Proposition `uc8:Sj` (`uc8_Sj_statement'`) -/

section SjHelpers

/-- Abstract 3-exponential Vandermonde extraction for any real-subadditive, positively homogeneous
seminorm `Φ` on a real vector space `E` (mirroring `FrozenEvolution.vandermonde_bound` and
`residues_combine` for seminorms like `R10.y0Norm`). -/
lemma vandermonde_three_seminorm {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Φ : E → ℝ)
    (hΦ_nn : ∀ x, 0 ≤ Φ x)
    (hΦ_add : ∀ x y, Φ (x + y) ≤ Φ x + Φ y)
    (hΦ_smul : ∀ (c : ℝ) (x : E), Φ (c • x) ≤ |c| * Φ x)
    {A₁ A₂ Af : E} {x₁ x₂ xf y₁ y₂ yf d y₀ B₁ B₂ B₃ : ℝ}
    (hd : 0 < d) (hy₀ : 0 < y₀)
    (hx₁_d : d ≤ |x₁ * (x₂ - x₁)|) (hx₂_d : d ≤ |x₂ * (x₂ - x₁)|)
    (hx₁_1 : |x₁| ≤ 1) (hx₂_1 : |x₂| ≤ 1) (hxf_nn : 0 ≤ xf) (hxf_1 : xf ≤ 1)
    (hy₁_1 : |y₁| ≤ 1) (hy₂_1 : |y₂| ≤ 1) (hyf_ge : y₀ ≤ yf)
    (hB₁ : Φ (x₁ • A₁ + x₂ • A₂ + xf • Af) ≤ B₁)
    (hB₂ : Φ ((x₁ ^ 2) • A₁ + (x₂ ^ 2) • A₂ + (xf ^ 2) • Af) ≤ B₂)
    (hB₃ : Φ (y₁ • A₁ + y₂ • A₂ + yf • Af) ≤ B₃)
    (hsmall : (4 * xf / d) * (1 / y₀) ≤ 1 / 2) :
    Φ A₁ + Φ A₂ ≤ 2 * (2 * (B₁ + B₂) / d + (4 * xf / d) * (B₃ / y₀)) ∧
    Φ Af ≤ B₃ / y₀ + 2 * (1 / y₀) * (2 * (B₁ + B₂) / d + (4 * xf / d) * (B₃ / y₀)) := by
  have hΦ_neg : ∀ x, Φ (-x) ≤ Φ x := fun x => by
    have := hΦ_smul (-1) x; simpa using this
  have hΦ_sub : ∀ x y, Φ (x - y) ≤ Φ x + Φ y := fun x y => by
    rw [sub_eq_add_neg]; exact (hΦ_add x (-y)).trans (add_le_add le_rfl (hΦ_neg y))
  -- Step 1: `Φ A₁ + Φ A₂ ≤ 2 (B₁ + B₂) / d + (4 xf / d) Φ Af`
  set G₁ : E := x₁ • A₁ + x₂ • A₂
  set G₂ : E := (x₁ ^ 2) • A₁ + (x₂ ^ 2) • A₂
  have hG₁ : Φ G₁ ≤ B₁ + xf * Φ Af := by
    have heq : G₁ = (x₁ • A₁ + x₂ • A₂ + xf • Af) - xf • Af := (add_sub_cancel_right _ _).symm
    rw [heq]
    calc Φ ((x₁ • A₁ + x₂ • A₂ + xf • Af) - xf • Af)
        ≤ Φ (x₁ • A₁ + x₂ • A₂ + xf • Af) + Φ (xf • Af) := hΦ_sub _ _
      _ ≤ B₁ + |xf| * Φ Af := add_le_add hB₁ (hΦ_smul xf Af)
      _ = B₁ + xf * Φ Af := by rw [abs_of_nonneg hxf_nn]
  have hG₂ : Φ G₂ ≤ B₂ + xf * Φ Af := by
    have heq : G₂ = ((x₁ ^ 2) • A₁ + (x₂ ^ 2) • A₂ + (xf ^ 2) • Af) - (xf ^ 2) • Af :=
      (add_sub_cancel_right _ _).symm
    rw [heq]
    have hxf2 : xf ^ 2 ≤ xf := by nlinarith
    calc Φ (((x₁ ^ 2) • A₁ + (x₂ ^ 2) • A₂ + (xf ^ 2) • Af) - (xf ^ 2) • Af)
        ≤ Φ ((x₁ ^ 2) • A₁ + (x₂ ^ 2) • A₂ + (xf ^ 2) • Af) + Φ ((xf ^ 2) • Af) := hΦ_sub _ _
      _ ≤ B₂ + |xf ^ 2| * Φ Af := add_le_add hB₂ (hΦ_smul (xf ^ 2) Af)
      _ = B₂ + xf ^ 2 * Φ Af := by rw [abs_of_nonneg (sq_nonneg xf)]
      _ ≤ B₂ + xf * Φ Af := by nlinarith [hΦ_nn Af]
  obtain ⟨e1, e2⟩ := vandermonde_two (rfl : x₁ • A₁ + x₂ • A₂ = G₁)
    (rfl : (x₁ ^ 2) • A₁ + (x₂ ^ 2) • A₂ = G₂)
  have hmul_eq : ∀ {c : ℝ} {x : E}, c ≠ 0 → |c| * Φ x ≤ Φ (c • x) := fun {c x} hc => by
    have h1 := hΦ_smul c⁻¹ (c • x)
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul, abs_inv] at h1
    have hc_pos : 0 < |c| := abs_pos.mpr hc
    have := mul_le_mul_of_nonneg_left h1 hc_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at this
  have h1ne : x₁ * (x₂ - x₁) ≠ 0 := abs_pos.mp (lt_of_lt_of_le hd hx₁_d)
  have h2ne : x₂ * (x₂ - x₁) ≠ 0 := abs_pos.mp (lt_of_lt_of_le hd hx₂_d)
  have hA₁_bd : d * Φ A₁ ≤ Φ G₁ + Φ G₂ := by
    calc d * Φ A₁ ≤ |x₁ * (x₂ - x₁)| * Φ A₁ := mul_le_mul_of_nonneg_right hx₁_d (hΦ_nn A₁)
      _ ≤ Φ ((x₁ * (x₂ - x₁)) • A₁) := hmul_eq h1ne
      _ = Φ (x₂ • G₁ - G₂) := by rw [e1]
      _ ≤ Φ (x₂ • G₁) + Φ G₂ := hΦ_sub _ _
      _ ≤ |x₂| * Φ G₁ + Φ G₂ := add_le_add (hΦ_smul x₂ G₁) le_rfl
      _ ≤ Φ G₁ + Φ G₂ := by nlinarith [hΦ_nn G₁]
  have hA₂_bd : d * Φ A₂ ≤ Φ G₁ + Φ G₂ := by
    calc d * Φ A₂ ≤ |x₂ * (x₂ - x₁)| * Φ A₂ := mul_le_mul_of_nonneg_right hx₂_d (hΦ_nn A₂)
      _ ≤ Φ ((x₂ * (x₂ - x₁)) • A₂) := hmul_eq h2ne
      _ = Φ (G₂ - x₁ • G₁) := by rw [e2]
      _ ≤ Φ G₂ + Φ (x₁ • G₁) := hΦ_sub _ _
      _ ≤ Φ G₂ + |x₁| * Φ G₁ := add_le_add le_rfl (hΦ_smul x₁ G₁)
      _ ≤ Φ G₁ + Φ G₂ := by nlinarith [hΦ_nn G₁]
  have hS_step : Φ A₁ + Φ A₂ ≤ 2 * (B₁ + B₂) / d + (4 * xf / d) * Φ Af := by
    rw [show 2 * (B₁ + B₂) / d + 4 * xf / d * Φ Af = (2 * (B₁ + B₂) + 4 * xf * Φ Af) / d by ring,
      le_div_iff₀ hd]
    linarith
  -- Step 2: `Φ Af ≤ B₃ / y₀ + (1 / y₀) * (Φ A₁ + Φ A₂)`
  have hyf_pos : 0 < yf := lt_of_lt_of_le hy₀ hyf_ge
  have hAf_step : Φ Af ≤ B₃ / y₀ + (1 / y₀) * (Φ A₁ + Φ A₂) := by
    have heq : yf • Af = (y₁ • A₁ + y₂ • A₂ + yf • Af) - y₁ • A₁ - y₂ • A₂ := by
      symm
      rw [sub_sub, add_comm (y₁ • A₁ + y₂ • A₂), add_sub_cancel_right]
    have h1 : y₀ * Φ Af ≤ B₃ + Φ A₁ + Φ A₂ := by
      calc y₀ * Φ Af ≤ yf * Φ Af := mul_le_mul_of_nonneg_right hyf_ge (hΦ_nn Af)
        _ = |yf| * Φ Af := by rw [abs_of_pos hyf_pos]
        _ ≤ Φ (yf • Af) := hmul_eq hyf_pos.ne'
        _ = Φ ((y₁ • A₁ + y₂ • A₂ + yf • Af) - y₁ • A₁ - y₂ • A₂) := congrArg Φ heq
        _ ≤ Φ ((y₁ • A₁ + y₂ • A₂ + yf • Af) - y₁ • A₁) + Φ (y₂ • A₂) := hΦ_sub _ _
        _ ≤ Φ (y₁ • A₁ + y₂ • A₂ + yf • Af) + Φ (y₁ • A₁) + Φ (y₂ • A₂) :=
            add_le_add (hΦ_sub _ _) le_rfl
        _ ≤ B₃ + |y₁| * Φ A₁ + |y₂| * Φ A₂ :=
            add_le_add (add_le_add hB₃ (hΦ_smul y₁ A₁)) (hΦ_smul y₂ A₂)
        _ ≤ B₃ + Φ A₁ + Φ A₂ := by nlinarith [hΦ_nn A₁, hΦ_nn A₂]
    rw [show B₃ / y₀ + 1 / y₀ * (Φ A₁ + Φ A₂) = (B₃ + (Φ A₁ + Φ A₂)) / y₀ by ring,
      le_div_iff₀ hy₀]
    linarith
  exact residues_combine (add_nonneg (hΦ_nn A₁) (hΦ_nn A₂)) (by positivity) (by positivity)
    hsmall hS_step hAf_step

/-- The rank of each simple mode Riesz projection `rieszP D.res λ_j (S.rad j)` is `1`. -/
lemma finrank_rieszP_mode {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D) (j : ModeIdx) :
    Module.finrank ℂ
      (LinearMap.range (rieszP D.res (S.eig j : ℂ) (S.rad j) : H2Space a →ₗ[ℂ] H2Space a)) = 1 := by
  have hphi_ne : (S.phi j : H2Space a) ≠ 0 := by
    intro h0
    have h1 := S.hbiorth j j
    simp [h0] at h1
  have hrange : LinearMap.range (rieszP D.res (S.eig j : ℂ) (S.rad j) : H2Space a →ₗ[ℂ] H2Space a) =
      Submodule.span ℂ {(S.phi j : H2Space a)} := by
    apply le_antisymm
    · rintro y ⟨x, rfl⟩
      change rieszP D.res (S.eig j : ℂ) (S.rad j) x ∈ _
      rw [S.hpsi_riesz j x]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨(S.phi j : H2Space a), ?_⟩
      change rieszP D.res (S.eig j : ℂ) (S.rad j) (S.phi j : H2Space a) = _
      simp [S.hpsi_riesz j, S.hbiorth j j]
  rw [hrange]
  exact finrank_span_singleton hphi_ne

end SjHelpers

/-! ### 4b. Modular helper lemmas for `uc8_Sj_of` -/

section SjModular

private lemma sj_asym_bounds {ν : ℝ} (hν1 : 2 / 3 ≤ ν) (hν2 : ν < 1)
    {Ω₁ C_small : ℝ} (hΩ₁ : 0 < Ω₁) (hCs_ge1 : 1 ≤ C_small) (Nfive : PosPoly) :
    ∃ βasym : ℝ, ∀ β ≥ βasym,
      8 ≤ refA ν β ∧ 4 ≤ refP ν β ∧
      refA ν β ≤ (refP ν β) ^ 2 ∧
      Nfive.eval (refA ν β) / refP ν β ≤ Ω₁ / 2 ∧
      22 / 10 * refA ν β ≤ Ω₁ / 4 * (refP ν β) ^ 2 ∧
      Real.exp (-(Ω₁ / 2 * (refP ν β) ^ 2 / refA ν β)) ≤ 1 / (C_small * (refP ν β) ^ 2) := by
  have ha_top := famA_tendsto_atTop canonColdFamily ⟨by linarith, hν2.le⟩
  have hP_ge_exp : ∀ β, 1 ≤ refA ν β → Real.exp (refA ν β / 2) ≤ refP ν β := fun β ha1 => by
    have hsq : 1 ≤ √(refA ν β) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ha1
    have h1 : √(refA ν β) * Real.exp (refA ν β / 2) ≤ refP ν β := (Pstar_bounds ha1).1
    have hexp := Real.exp_pos (refA ν β / 2)
    nlinarith
  have hN5_le : ∀ a ≥ 1, Nfive.eval a ≤ Nfive.eval 1 * (a + 1) ^ Nfive.deg := fun a ha1 => by
    unfold PosPoly.eval
    calc ∑ i ∈ Finset.range (Nfive.deg + 1), Nfive.coeff i * a ^ i
        ≤ ∑ i ∈ Finset.range (Nfive.deg + 1), Nfive.coeff i * (a + 1) ^ Nfive.deg := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' : i ≤ Nfive.deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have h1 : a ^ i ≤ (a + 1) ^ Nfive.deg :=
            le_trans (pow_le_pow_left₀ (by linarith) (by linarith) i)
              (pow_le_pow_right₀ (by linarith) hi')
          exact mul_le_mul_of_nonneg_left h1 (Nfive.nonneg i)
      _ = (∑ i ∈ Finset.range (Nfive.deg + 1), Nfive.coeff i * (1 : ℝ) ^ i) * (a + 1) ^ Nfive.deg := by
          simp [Finset.sum_mul]
  obtain ⟨a₁, ha₁⟩ := Filter.eventually_atTop.mp
    ((eventually_poly_le_exp (max 1 (4 * (Nfive.eval 1 + 1) / Ω₁)) (1 / 2) Nfive.deg (by norm_num)).and
      ((eventually_poly_le_exp (16 / Ω₁) 1 1 (by norm_num)).and
        (eventually_poly_le_exp (2 / Ω₁) (1 / 2) 1 (by norm_num))))
  obtain ⟨a₂, ha₂⟩ := Filter.eventually_atTop.mp
    (eventually_poly_le_exp (Real.log C_small + 4) (1 / 4) 1 (by norm_num))
  have hP_dom : ∀ᶠ β in atTop,
      8 ≤ refA ν β ∧ 4 ≤ refP ν β ∧
      refA ν β ≤ (refP ν β) ^ 2 ∧
      Nfive.eval (refA ν β) / refP ν β ≤ Ω₁ / 2 ∧
      22 / 10 * refA ν β ≤ Ω₁ / 4 * (refP ν β) ^ 2 ∧
      Real.exp (-(Ω₁ / 2 * (refP ν β) ^ 2 / refA ν β)) ≤ 1 / (C_small * (refP ν β) ^ 2) := by
    filter_upwards [ha_top.eventually_ge_atTop (max 8 (max a₁ a₂))] with β hβa
    have ha8 : 8 ≤ refA ν β := le_trans (le_max_left _ _) hβa
    have ha1 : 1 ≤ refA ν β := by linarith
    have ha_a1 : a₁ ≤ refA ν β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβa
    have ha_a2 : a₂ ≤ refA ν β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβa
    set a := refA ν β
    set P := refP ν β
    have hPexp : Real.exp (a / 2) ≤ P := hP_ge_exp β ha1
    have hP_up : P ≤ 4 * √a * Real.exp (a / 2) := (Pstar_bounds ha1).2
    have hP2_ge_expa : Real.exp a ≤ P ^ 2 := by
      have h1 := mul_self_le_mul_self (Real.exp_pos _).le hPexp
      rw [← Real.exp_add, show a / 2 + a / 2 = a by ring] at h1
      simpa [sq] using h1
    have ha_le_P2 : a ≤ P ^ 2 := by linarith [Real.add_one_le_exp a]
    have hP4 : 4 ≤ P := by
      have h1 : Real.exp 2 ≤ Real.exp (a / 2) := Real.exp_le_exp.mpr (by linarith)
      have h2 : (4 : ℝ) ≤ Real.exp 2 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        rw [hsq]; exact (by norm_num : (4 : ℝ) = 2 * 2).symm ▸ mul_le_mul h2e h2e (by norm_num) (by linarith)
      linarith
    have hP0 : 0 < P := by linarith
    obtain ⟨he1, he2, he3⟩ := ha₁ a ha_a1
    have hN5 : Nfive.eval a / P ≤ Ω₁ / 2 := by
      rw [div_le_iff₀ hP0]
      have h1 := hN5_le a ha1
      have hm : 4 * (Nfive.eval 1 + 1) / Ω₁ * (a + 1) ^ Nfive.deg ≤ Real.exp (1 / 2 * a) :=
        le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) he1
      rw [show 1 / 2 * a = a / 2 by ring] at hm
      have h3 : 4 * (Nfive.eval 1 + 1) / Ω₁ * (a + 1) ^ Nfive.deg ≤ P := hm.trans hPexp
      have h4 : (Nfive.eval 1 + 1) * (a + 1) ^ Nfive.deg ≤ Ω₁ / 4 * P := by
        have hm' := mul_le_mul_of_nonneg_left h3 hΩ₁.le
        have hsimp : Ω₁ * (4 * (Nfive.eval 1 + 1) / Ω₁ * (a + 1) ^ Nfive.deg) =
            4 * ((Nfive.eval 1 + 1) * (a + 1) ^ Nfive.deg) := by field_simp [hΩ₁.ne']
        linarith
      have h5 : Nfive.eval 1 * (a + 1) ^ Nfive.deg ≤ (Nfive.eval 1 + 1) * (a + 1) ^ Nfive.deg := by
        have hpow : 0 ≤ (a + 1) ^ Nfive.deg := pow_nonneg (by linarith) Nfive.deg
        linarith
      linarith [mul_nonneg hΩ₁.le hP0.le]
    have hframe_le : 22 / 10 * a ≤ Ω₁ / 4 * P ^ 2 := by
      have h1 : 16 / Ω₁ * (a + 1) ≤ Real.exp a := by simpa using he2
      have h2 : 16 / Ω₁ * a ≤ P ^ 2 := by
        have : 16 / Ω₁ * a ≤ 16 / Ω₁ * (a + 1) := by gcongr; linarith
        linarith
      have h3 := mul_le_mul_of_nonneg_left h2 hΩ₁.le
      have hsimp : Ω₁ * (16 / Ω₁ * a) = 16 * a := by field_simp [hΩ₁.ne']
      linarith
    have hexp_tiny : Real.exp (-(Ω₁ / 2 * P ^ 2 / a)) ≤ 1 / (C_small * P ^ 2) := by
      have hCs_pos : 0 < C_small := lt_of_lt_of_le zero_lt_one hCs_ge1
      rw [le_div_iff₀ (mul_pos hCs_pos (sq_pos_of_pos hP0)),
        show Real.exp (-(Ω₁ / 2 * P ^ 2 / a)) * (C_small * P ^ 2) =
          Real.exp (-(Ω₁ / 2 * P ^ 2 / a) + Real.log (C_small * P ^ 2)) by
          rw [Real.exp_add, Real.exp_log (mul_pos hCs_pos (sq_pos_of_pos hP0))]]
      rw [Real.exp_le_one_iff]
      have hlogP : Real.log P ≤ a := by
        have h4sq : 4 * √a ≤ Real.exp (a / 2) := by
          have h3 : 1 + a / 2 + (a / 2) ^ 2 / 2 + (a / 2) ^ 3 / 6 ≤ Real.exp (a / 2) := by
            have := Real.sum_le_exp_of_nonneg (show 0 ≤ a / 2 by linarith) 4
            simp [Finset.sum_range_succ, Nat.factorial] at this
            linarith
          have hsq' : √a ≤ a / 2 + 1 / 2 := by
            have hs2 := Real.sq_sqrt (show 0 ≤ a by linarith)
            have h0 : 0 ≤ (√a - 1) ^ 2 := sq_nonneg _
            linarith [show (√a - 1) ^ 2 = (√a) ^ 2 - 2 * √a + 1 by ring]
          have hdiff : 1 + a / 2 + (a / 2) ^ 2 / 2 + (a / 2) ^ 3 / 6 - 4 * (a / 2 + 1 / 2) =
              (a ^ 3 + 6 * a ^ 2 - 72 * a - 48) / 48 := by ring
          have hnum : 0 ≤ a ^ 3 + 6 * a ^ 2 - 72 * a - 48 := by
            have hfac : a ^ 3 + 6 * a ^ 2 - 72 * a - 48 =
                (a - 8) * (a ^ 2 + 14 * a + 40) + 272 := by ring
            rw [hfac]
            have : 0 ≤ (a - 8) * (a ^ 2 + 14 * a + 40) := mul_nonneg (by linarith) (by positivity)
            linarith
          linarith
        have hP_le : P ≤ Real.exp a := by
          have hexp2 : Real.exp (a / 2) * Real.exp (a / 2) = Real.exp a := by
            rw [← Real.exp_add]; ring_nf
          calc P ≤ 4 * √a * Real.exp (a / 2) := hP_up
            _ ≤ Real.exp (a / 2) * Real.exp (a / 2) :=
                mul_le_mul_of_nonneg_right h4sq (Real.exp_pos _).le
            _ = Real.exp a := hexp2
        calc Real.log P ≤ Real.log (Real.exp a) := Real.log_le_log hP0 hP_le
          _ = a := Real.log_exp a
      have hlog_bd : Real.log (C_small * P ^ 2) ≤ Real.log C_small + 2 * a := by
        rw [Real.log_mul hCs_pos.ne' (sq_pos_of_pos hP0).ne', Real.log_pow]
        push_cast; linarith
      have hP2_div : Real.exp (a / 2) ≤ Ω₁ / 2 * P ^ 2 / a := by
        have h1 : 2 / Ω₁ * (a + 1) ≤ Real.exp (a / 2) := by
          rw [pow_one, show (1 / 2 : ℝ) * a = a / 2 by ring] at he3; exact he3
        have hP2 : Real.exp (a / 2) * Real.exp (a / 2) ≤ P ^ 2 := by
          simpa [sq] using mul_self_le_mul_self (Real.exp_pos _).le hPexp
        rw [le_div_iff₀ (by linarith : 0 < a)]
        have h2 : 2 / Ω₁ * a ≤ Real.exp (a / 2) := by
          have : 2 / Ω₁ * a ≤ 2 / Ω₁ * (a + 1) := by gcongr; linarith
          linarith
        have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (a / 2)).le
        have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ Ω₁ / 2 by positivity)
        have hsimp : Ω₁ / 2 * (2 / Ω₁ * a * Real.exp (a / 2)) = a * Real.exp (a / 2) := by
          field_simp [hΩ₁.ne']
        have h5 := mul_le_mul_of_nonneg_left hP2 (show 0 ≤ Ω₁ / 2 by positivity)
        linarith
      have hha2 : (Real.log C_small + 4) * (a + 1) ≤ Real.exp (a / 2) := by
        have h1 := ha₂ a ha_a2
        have h2 : Real.exp (1 / 4 * a) ≤ Real.exp (a / 2) := Real.exp_le_exp.mpr (by linarith)
        simpa using h1.trans h2
      have hlog_nn : 0 ≤ Real.log C_small := Real.log_nonneg hCs_ge1
      have hlin : Real.log C_small + 2 * a ≤ (Real.log C_small + 4) * (a + 1) := by
        have : 0 ≤ Real.log C_small * a := mul_nonneg hlog_nn (by linarith)
        linarith
      linarith
    exact ⟨ha8, hP4, ha_le_P2, hN5, hframe_le, hexp_tiny⟩
  exact Filter.eventually_atTop.mp hP_dom

private lemma sj_limit_and_formula {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D)
    {j : ModeIdx} (hj : j ∈ frameModes)
    (hamp_gt : -(a / 32) < S.eig .amp)
    (hLapA : ∀ z : ℂ, 0 ≤ z.re → z ∈ nonEig D.linOp → z ≠ -(a : ℂ) → ∀ g : H2Space a,
      IntegrableOn (fun t : ℝ => Complex.exp (-(z * (t : ℂ))) • S.fieldKernelA t g) (Ioi (0 : ℝ)) ∧
      S.artResCLM z g =
        (∫ t in Ioi (0 : ℝ), Complex.exp (-(z * (t : ℂ))) • S.fieldKernelA t g) +
          ∑ i ∈ unstableModes,
            ((z - (S.eig i : ℂ))⁻¹ • rieszP D.res (S.eig i : ℂ) (S.rad i) g))
    (hkern_int : ∀ g : H2Space a, IntegrableOn (fun t : ℝ => ‖S.fieldKernelA t g‖) (Ioi (0 : ℝ))) :
    Tendsto
        (fun z : ℂ => S.artResCLM z - (z - (S.eig j : ℂ))⁻¹ • rieszP D.res (S.eig j : ℂ) (S.rad j))
        (𝓝[≠] (S.eig j : ℂ)) (𝓝 (S.artRedInv' j)) ∧
    (∀ R : H2Space a, S.projCentral R = 0 → S.artRedInv' j R = S.reducedRes j R) ∧
    (∀ g : H2Space a, S.artRedInv' j g ∈ (ouDomain D.ha).prod (ouDomain D.ha)) ∧
    (∀ g : H2Space a,
      IntegrableOn (fun t : ℝ => (Real.exp (-(S.eig j * t)) : ℂ) • S.fieldKernelA t g) (Ioi 0) ∧
      S.artRedInv' j g =
        (∫ t in Ioi (0 : ℝ), (Real.exp (-(S.eig j * t)) : ℂ) • S.fieldKernelA t g) +
          ∑ i ∈ unstableModes.erase j,
            (((S.eig j - S.eig i : ℝ) : ℂ)⁻¹) • rieszP D.res (S.eig i : ℂ) (S.rad i) g) := by
  have ha0 : 0 < a := D.ha
  have hj_unst : j ∈ unstableModes := by
    simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> simp [unstableModes]
  have hdisc : ∀ z : ℂ, dist z (S.eig j : ℂ) ≤ S.rad j → z ≠ (S.eig j : ℂ) → z ∈ nonEig D.linOp := by
    intro z hz hzne u hu
    by_contra hu0
    have hamp_lt : S.eig .amp < S.eig j := by
      have h1 := S.hcentral_in .amp (by simp [centralModes])
      have h2 := S.hcentral_out j hj_unst
      have h3 := S.heig_pos j hj_unst
      rw [abs_of_pos h3] at h2
      linarith [(abs_le.mp h1.le).2]
    have hrad_lt : S.rad j < S.eig j - S.eig .amp := by
      have h1 := S.hdisj j .amp (by rintro rfl; simp [frameModes] at hj)
      rw [abs_of_pos (sub_pos.mpr hamp_lt)] at h1
      linarith [S.hrad_pos .amp]
    have hz_re : -(a / 32) ≤ z.re := by
      have h1 : |z.re - S.eig j| ≤ dist z (S.eig j : ℂ) := by
        rw [Complex.dist_eq]
        have hre : (z - (S.eig j : ℂ)).re = z.re - S.eig j := by simp
        rw [← hre]; exact Complex.abs_re_le_norm _
      have h2 : S.eig j - z.re ≤ S.rad j := by linarith [(abs_le.mp (h1.trans hz)).1]
      linarith
    obtain ⟨i, rfl⟩ := S.hspec_only u z hu0 hu hz_re
    have hij : i ≠ j := fun h => hzne (by rw [h])
    have hdisj_ij := S.hdisj i j hij
    have hdist_eq : dist (S.eig i : ℂ) (S.eig j : ℂ) = |S.eig i - S.eig j| := by
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hdist_eq] at hz
    linarith [S.hrad_pos i]
  have hreg := regPart_spec D.hres D.hres_open D.hres_diff D.hres_cpt (S.hrad_pos j) (S.hcirc j)
    (finrank_rieszP_mode S j) hdisc
  have hH_lim : Tendsto (fun z : ℂ => D.res z - (z - (S.eig j : ℂ))⁻¹ •
      rieszP D.res (S.eig j : ℂ) (S.rad j)) (𝓝[≠] (S.eig j : ℂ)) (𝓝 (S.reducedRes j)) := by
    have hcont : ContinuousAt (regPart D.res (S.eig j : ℂ) (S.rad j)) (S.eig j : ℂ) :=
      (hreg.1.1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (S.hrad_pos j)))).continuousAt
    have hval : regPart D.res (S.eig j : ℂ) (S.rad j) (S.eig j : ℂ) = S.reducedRes j := by
      rw [hreg.2.2, cauchyRes_eq]; rfl
    rw [← hval]
    refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    have hball : ball (S.eig j : ℂ) (S.rad j) ∈ 𝓝 (S.eig j : ℂ) :=
      isOpen_ball.mem_nhds (mem_ball_self (S.hrad_pos j))
    filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with z hz hzne
    exact hreg.2.1 z (mem_ball.mp hz).le hzne
  have hSjA_lim : Tendsto
      (fun z : ℂ => S.artResCLM z - (z - (S.eig j : ℂ))⁻¹ • rieszP D.res (S.eig j : ℂ) (S.rad j))
      (𝓝[≠] (S.eig j : ℂ)) (𝓝 (S.artRedInv' j)) := by
    have hla : (S.eig j : ℂ) + (a : ℂ) ≠ 0 := by
      exact_mod_cast (add_pos (S.heig_pos j hj_unst) ha0).ne'
    have hlim := artificial_reduced_limit (R := H2Space a →L[ℂ] H2Space a)
      (Pr := S.projCentral) (a := (a : ℂ)) (lam := (S.eig j : ℂ)) nhdsWithin_le_nhds hla hH_lim
    have h1 : (fun z : ℂ => S.artResCLM z -
        (z - (S.eig j : ℂ))⁻¹ • rieszP D.res (S.eig j : ℂ) (S.rad j)) =
        fun z : ℂ => (D.res z - (z - (S.eig j : ℂ))⁻¹ • rieszP D.res (S.eig j : ℂ) (S.rad j)) *
          (1 - S.projCentral) + algebraMap ℂ (H2Space a →L[ℂ] H2Space a) (z + (a : ℂ))⁻¹ *
            S.projCentral := by
      funext z
      have hred := artificial_reduced (R := H2Space a →L[ℂ] H2Space a)
        (Pr := S.projCentral) (Pj := rieszP D.res (S.eig j : ℂ) (S.rad j))
        (Rz := D.res z) (z := z) (a := (a : ℂ)) (u := (z - (S.eig j : ℂ))⁻¹)
        (by
          have h := rieszP_unstable_mul_projComp S hj_unst
          simpa only [FiveModeData.projComp, ContinuousLinearMap.one_def] using h)
      simpa only [FiveModeData.artResCLM, FiveModeData.projComp, Algebra.smul_def,
        ContinuousLinearMap.one_def] using hred
    have h2 : S.artRedInv' j = S.reducedRes j * (1 - S.projCentral) +
        algebraMap ℂ (H2Space a →L[ℂ] H2Space a) ((S.eig j : ℂ) + (a : ℂ))⁻¹ * S.projCentral := by
      simp only [FiveModeData.artRedInv', FiveModeData.projComp, Algebra.smul_def,
        ContinuousLinearMap.one_def]
      push_cast; rfl
    rw [h1, h2]
    exact hlim
  have hSjA_Q : ∀ R : H2Space a, S.projCentral R = 0 → S.artRedInv' j R = S.reducedRes j R := by
    intro R hR
    simp only [FiveModeData.artRedInv', add_apply, mul_apply_eq_comp, FiveModeData.projComp,
      sub_apply, ContinuousLinearMap.id_apply, smul_apply, hR, sub_zero, smul_zero, add_zero]
  have hSjA_dom : ∀ g : H2Space a, S.artRedInv' j g ∈ (ouDomain D.ha).prod (ouDomain D.ha) := fun g => by
    have hRc1 := D.hres_diff.continuousOn.mono (S.hcirc j)
    have hinv1 : ContinuousOn (fun z : ℂ => (z - (S.eig j : ℂ))⁻¹)
        (sphere (S.eig j : ℂ) (S.rad j)) :=
      (continuousOn_id.sub continuousOn_const).inv₀ fun z hz h => by
        dsimp only [Pi.sub_apply, id_eq] at h
        rw [sub_eq_zero] at h; subst h; rw [mem_sphere, dist_self] at hz; linarith [S.hrad_pos j]
    have hz0 : (S.eig j : ℂ) + (S.rad j : ℂ) ∈ nonEig D.linOp := by
      apply S.hcirc j; rw [mem_sphere, Complex.dist_eq]; simp [abs_of_pos (S.hrad_pos j)]
    have hred_dom : S.reducedRes j (S.projComp g) ∈ (ouDomain D.ha).prod (ouDomain D.ha) :=
      Submodule.smul_mem _ _ (cInt_mem_T D.hres (S.hrad_pos j).le hz0 (S.hcirc j) hRc1 hinv1 _).1
    have hcent_dom : S.projCentral g ∈ (ouDomain D.ha).prod (ouDomain D.ha) :=
      (rieszP_mem_T D.hres S.hcentralRad_pos.le S.hcentralCirc
        (D.hres_diff.continuousOn.mono S.hcentralCirc) g).1
    exact Submodule.add_mem _ hred_dom (Submodule.smul_mem _ _ hcent_dom)
  refine ⟨hSjA_lim, hSjA_Q, hSjA_dom, fun g => ?_⟩
  have hK_int := hkern_int g
  have hK_meas : AEStronglyMeasurable (fun t : ℝ => S.fieldKernelA t g) (volume.restrict (Ioi 0)) :=
    (continuousOn_fieldKernelA_Ioi S g).aestronglyMeasurable measurableSet_Ioi
  have hlam_int : IntegrableOn (fun t : ℝ => (Real.exp (-(S.eig j * t)) : ℂ) • S.fieldKernelA t g)
      (Ioi 0) := by
    refine hK_int.mono' ?_ ?_
    · exact ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        ((continuous_const.mul continuous_id).neg))).aestronglyMeasurable).smul hK_meas
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hle : Real.exp (-(S.eig j * t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (S.heig_pos j hj_unst).le ht.out.le))
      exact mul_le_of_le_one_left (norm_nonneg _) hle
  refine ⟨hlam_int, ?_⟩
  let zn : ℕ → ℂ := fun n => ((S.eig j + S.rad j / ((n : ℝ) + 2) : ℝ) : ℂ)
  have hzn_tendsto : Tendsto zn atTop (𝓝[≠] (S.eig j : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h0 : Tendsto (fun n : ℕ => S.eig j + S.rad j / ((n : ℝ) + 2)) atTop (𝓝 (S.eig j)) := by
        simpa using tendsto_const_nhds.add
          ((tendsto_const_nhds (x := S.rad j)).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp h0
    · intro heq
      have hr := Complex.ofReal_injective heq
      have hpos : 0 < S.rad j / ((n : ℝ) + 2) := div_pos (S.hrad_pos j) (by positivity)
      linarith
  have hLHS : Tendsto (fun n : ℕ =>
      (S.artResCLM (zn n) - (zn n - (S.eig j : ℂ))⁻¹ •
        rieszP D.res (S.eig j : ℂ) (S.rad j)) g) atTop (𝓝 (S.artRedInv' j g)) :=
    ((ContinuousLinearMap.apply ℂ (H2Space a) g).continuous.continuousAt.tendsto.comp hSjA_lim).comp
      hzn_tendsto
  have hzn_eq : ∀ n : ℕ,
      (S.artResCLM (zn n) - (zn n - (S.eig j : ℂ))⁻¹ •
        rieszP D.res (S.eig j : ℂ) (S.rad j)) g =
      (∫ t in Ioi (0 : ℝ), Complex.exp (-(zn n * (t : ℂ))) • S.fieldKernelA t g) +
        ∑ i ∈ unstableModes.erase j,
          (zn n - (S.eig i : ℂ))⁻¹ • rieszP D.res (S.eig i : ℂ) (S.rad i) g := by
    intro n
    have hpos_eps : 0 < S.rad j / ((n : ℝ) + 2) := div_pos (S.hrad_pos j) (by positivity)
    have hlt_rad : S.rad j / ((n : ℝ) + 2) < S.rad j := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
      have h1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      calc S.rad j = S.rad j * 1 := (mul_one _).symm
        _ < S.rad j * ((n : ℝ) + 2) := mul_lt_mul_of_pos_left h1 (S.hrad_pos j)
    have hzn_re : 0 ≤ (zn n).re := by
      simp only [zn, Complex.ofReal_re]; linarith [S.heig_pos j hj_unst]
    have hzn_ne : zn n ≠ (S.eig j : ℂ) := by
      intro h; have := Complex.ofReal_injective h; linarith
    have hzn_dist : dist (zn n) (S.eig j : ℂ) ≤ S.rad j := by
      rw [Complex.dist_eq]
      have heq : zn n - (S.eig j : ℂ) = ((S.rad j / ((n : ℝ) + 2) : ℝ) : ℂ) := by
        simp only [zn]; push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_of_nonneg hpos_eps.le]
      exact hlt_rad.le
    have hzn_L : zn n ∈ nonEig D.linOp := hdisc (zn n) hzn_dist hzn_ne
    have hzn_a : zn n ≠ -(a : ℂ) := by
      intro h
      have hre := congrArg Complex.re h
      simp only [zn, Complex.ofReal_re, Complex.neg_re] at hre
      linarith [S.heig_pos j hj_unst]
    have hLap_n := (hLapA (zn n) hzn_re hzn_L hzn_a g).2
    simp only [sub_apply, smul_apply]
    rw [hLap_n, ← Finset.add_sum_erase _ _ hj_unst]
    abel
  have hInt_lim : Tendsto
      (fun n : ℕ => ∫ t in Ioi (0 : ℝ), Complex.exp (-(zn n * (t : ℂ))) • S.fieldKernelA t g)
      atTop (𝓝 (∫ t in Ioi (0 : ℝ), (Real.exp (-(S.eig j * t)) : ℂ) • S.fieldKernelA t g)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun t => ‖S.fieldKernelA t g‖)
      (fun n => ((Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).neg)).aestronglyMeasurable).smul hK_meas)
      hK_int (fun n => ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_smul, Complex.norm_exp]
      have hre : (-(zn n * (t : ℂ))).re = -((S.eig j + S.rad j / ((n : ℝ) + 2)) * t) := by
        simp only [zn, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero]
      rw [hre]
      have hle : Real.exp (-((S.eig j + S.rad j / ((n : ℝ) + 2)) * t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg
          (add_pos (S.heig_pos j hj_unst) (div_pos (S.hrad_pos j) (by positivity))).le ht.out.le))
      exact mul_le_of_le_one_left (norm_nonneg _) hle
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      have hexp : Tendsto (fun n : ℕ => Complex.exp (-(zn n * (t : ℂ)))) atTop
          (𝓝 (Complex.exp (-((S.eig j : ℂ) * (t : ℂ))))) :=
        (Complex.continuous_exp.continuousAt.tendsto.comp
          (((hzn_tendsto.mono_right nhdsWithin_le_nhds).mul_const (t : ℂ)).neg))
      have heq_t : Complex.exp (-((S.eig j : ℂ) * (t : ℂ))) = (Real.exp (-(S.eig j * t)) : ℂ) := by
        rw [Complex.ofReal_exp]; push_cast; ring_nf
      rw [heq_t] at hexp
      exact hexp.smul_const _
  have hSum_lim : Tendsto
      (fun n : ℕ => ∑ i ∈ unstableModes.erase j,
        (zn n - (S.eig i : ℂ))⁻¹ • rieszP D.res (S.eig i : ℂ) (S.rad i) g)
      atTop (𝓝 (∑ i ∈ unstableModes.erase j,
        (((S.eig j - S.eig i : ℝ) : ℂ)⁻¹) • rieszP D.res (S.eig i : ℂ) (S.rad i) g)) := by
    have hterm_lim : ∀ i ∈ unstableModes.erase j,
        Tendsto (fun n : ℕ => (zn n - (S.eig i : ℂ))⁻¹ • rieszP D.res (S.eig i : ℂ) (S.rad i) g)
          atTop (𝓝 ((((S.eig j - S.eig i : ℝ) : ℂ)⁻¹) • rieszP D.res (S.eig i : ℂ) (S.rad i) g)) := by
      intro i hi
      have hij : i ≠ j := Finset.ne_of_mem_erase hi
      have hne : ((S.eig j : ℂ) - (S.eig i : ℂ)) ≠ 0 := by
        intro h
        have hr : S.eig j = S.eig i := Complex.ofReal_injective (sub_eq_zero.mp h)
        have hd := S.hdisj j i hij.symm
        rw [hr, sub_self, abs_zero] at hd
        linarith [S.hrad_pos j, S.hrad_pos i]
      have h1 : Tendsto (fun n : ℕ => (zn n - (S.eig i : ℂ))⁻¹) atTop
          (𝓝 (((S.eig j : ℂ) - (S.eig i : ℂ))⁻¹)) :=
        ((hzn_tendsto.mono_right nhdsWithin_le_nhds).sub_const (S.eig i : ℂ)).inv₀ hne
      have hcast : ((S.eig j : ℂ) - (S.eig i : ℂ))⁻¹ = (((S.eig j - S.eig i : ℝ) : ℂ)⁻¹) := by
        push_cast; rfl
      rw [hcast] at h1
      exact h1.smul_const _
    simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · have he : unstableModes.erase .frame1 = {.frame2, .fast} := by decide
      simp only [he, Finset.sum_pair (show ModeIdx.frame2 ≠ ModeIdx.fast by decide)]
      exact (hterm_lim .frame2 (by decide)).add (hterm_lim .fast (by decide))
    · have he : unstableModes.erase .frame2 = {.frame1, .fast} := by decide
      simp only [he, Finset.sum_pair (show ModeIdx.frame1 ≠ ModeIdx.fast by decide)]
      exact (hterm_lim .frame1 (by decide)).add (hterm_lim .fast (by decide))
  have hRHS := hInt_lim.add hSum_lim
  have hLHS' : Tendsto (fun n : ℕ =>
      (∫ t in Ioi (0 : ℝ), Complex.exp (-(zn n * (t : ℂ))) • S.fieldKernelA t g) +
        ∑ i ∈ unstableModes.erase j,
          (zn n - (S.eig i : ℂ))⁻¹ • rieszP D.res (S.eig i : ℂ) (S.rad i) g)
      atTop (𝓝 (S.artRedInv' j g)) := by
    simpa only [← hzn_eq] using hLHS
  exact tendsto_nhds_unique hLHS' hRHS

private noncomputable def sjDdet : ℝ :=
  Real.exp (-2.2) * (Real.exp (-1.1) - Real.exp (-1.8))

private noncomputable def sjY0Fast (Ω₁ : ℝ) : ℝ :=
  Real.exp (-(3 * Ω₁ / 2))

private noncomputable def sjCsmall (Ω₁ : ℝ) : ℝ :=
  max 1 (8 / (sjDdet * sjY0Fast Ω₁))

private noncomputable def sjKV (Ω₁ : ℝ) : ℝ :=
  max 1 (max (12 / sjDdet) (12 / sjY0Fast Ω₁))

private noncomputable def sjCfast (Ω₁ : ℝ) : ℝ :=
  1 / sjY0Fast Ω₁ + 2 * sjKV Ω₁ / sjY0Fast Ω₁

private noncomputable def sjCres (Ω₁ : ℝ) : ℝ :=
  max 1 (max (4 * sjKV Ω₁) (4 * sjCfast Ω₁ / Ω₁))

private lemma sj_vandermonde_residue {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Φ : E → ℝ) (hΦ_nn : ∀ x, 0 ≤ Φ x) (hΦ_add : ∀ x y, Φ (x + y) ≤ Φ x + Φ y)
    (hΦ_smul : ∀ (r : ℝ) (x : E), Φ (r • x) ≤ |r| * Φ x)
    {a P Ω₁ B : ℝ} {eig : ModeIdx → ℝ} {A : ModeIdx → E}
    (ha8 : 8 ≤ a) (hP4 : 4 ≤ P) (ha_le_P2 : a ≤ P ^ 2) (hΩ₁ : 0 < Ω₁) (hBnn : 0 ≤ B)
    (hf1_lo : 9 / 10 * a ≤ eig .frame1) (hf1_hi : eig .frame1 ≤ 11 / 10 * a)
    (hf2_lo : 18 / 10 * a ≤ eig .frame2) (hf2_hi : eig .frame2 ≤ 22 / 10 * a)
    (hfast_lo : Ω₁ / 2 * P ^ 2 ≤ eig .fast) (hfast_hi : eig .fast ≤ 3 * Ω₁ / 2 * P ^ 2)
    (hframe_le : 22 / 10 * a ≤ Ω₁ / 4 * P ^ 2)
    (hexp_tiny : Real.exp (-(Ω₁ / 2 * P ^ 2 / a)) ≤ 1 / (sjCsmall Ω₁ * P ^ 2))
    (hneg : ∀ t < 0,
      Φ (Real.exp (eig .frame1 * t) • A .frame1 +
          Real.exp (eig .frame2 * t) • A .frame2 +
          Real.exp (eig .fast * t) • A .fast) ≤ B / |t|) :
    ∀ j ∈ frameModes, ∀ i ∈ unstableModes.erase j,
      |eig j - eig i|⁻¹ * Φ (A i) ≤ sjCres Ω₁ * B := by
  intro j hj i hi
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < P := by linarith
  have hd_det_pos : 0 < sjDdet := (residues_det (le_refl _) (le_refl _)
    (Real.exp_le_exp.mpr (by norm_num))).1
  have hy0_pos : 0 < sjY0Fast Ω₁ := Real.exp_pos _
  have hCs_pos : 0 < sjCsmall Ω₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hKV_pos : 0 < sjKV Ω₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set x₁ := Real.exp (-(eig .frame1 / a))
  set x₂ := Real.exp (-(eig .frame2 / a))
  set xf := Real.exp (-(eig .fast / a))
  set y₁ := Real.exp (-(eig .frame1 / P ^ 2))
  set y₂ := Real.exp (-(eig .frame2 / P ^ 2))
  set yf := Real.exp (-(eig .fast / P ^ 2))
  have hx₁_ge : Real.exp (-1.1) ≤ x₁ := Real.exp_le_exp.mpr (by
    have : eig .frame1 / a ≤ 1.1 := by rw [div_le_iff₀ ha0]; linarith
    linarith)
  have hx₂_ge : Real.exp (-2.2) ≤ x₂ := Real.exp_le_exp.mpr (by
    have : eig .frame2 / a ≤ 2.2 := by rw [div_le_iff₀ ha0]; linarith
    linarith)
  have hx₂_le : x₂ ≤ Real.exp (-1.8) := Real.exp_le_exp.mpr (by
    have : 1.8 ≤ eig .frame2 / a := by rw [le_div_iff₀ ha0]; linarith
    linarith)
  have hdet := residues_det hx₁_ge hx₂_ge hx₂_le
  have heig_pos : ∀ k ∈ unstableModes, 0 < eig k := fun k hk => by
    simp only [unstableModes, Finset.mem_insert, Finset.mem_singleton] at hk
    have hfast_pos : 0 < Ω₁ / 2 * P ^ 2 := by positivity
    rcases hk with rfl | rfl | rfl <;> linarith
  have hx₁_1 : |x₁| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact neg_nonpos.mpr (div_nonneg (heig_pos .frame1 (by simp [unstableModes])).le ha0.le)
  have hx₂_1 : |x₂| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact neg_nonpos.mpr (div_nonneg (heig_pos .frame2 (by simp [unstableModes])).le ha0.le)
  have hxf_le_tiny : xf ≤ 1 / (sjCsmall Ω₁ * P ^ 2) := by
    refine le_trans (Real.exp_le_exp.mpr ?_) hexp_tiny
    have : Ω₁ / 2 * P ^ 2 / a ≤ eig .fast / a := div_le_div_of_nonneg_right hfast_lo ha0.le
    linarith
  have hxf_1 : xf ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact neg_nonpos.mpr (div_nonneg (heig_pos .fast (by simp [unstableModes])).le ha0.le)
  have hy₁_1 : |y₁| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact neg_nonpos.mpr (div_nonneg (heig_pos .frame1 (by simp [unstableModes])).le (sq_nonneg P))
  have hy₂_1 : |y₂| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact neg_nonpos.mpr (div_nonneg (heig_pos .frame2 (by simp [unstableModes])).le (sq_nonneg P))
  have hyf_ge : sjY0Fast Ω₁ ≤ yf := Real.exp_le_exp.mpr (by
    have : eig .fast / P ^ 2 ≤ 3 * Ω₁ / 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hP0)]; exact hfast_hi
    linarith)
  have hxfP2 : xf * P ^ 2 ≤ sjDdet * sjY0Fast Ω₁ / 8 := by
    have hCs_ge : 8 / (sjDdet * sjY0Fast Ω₁) ≤ sjCsmall Ω₁ := le_max_right _ _
    have h1' := mul_le_mul_of_nonneg_right hxf_le_tiny (sq_nonneg P)
    rw [show 1 / (sjCsmall Ω₁ * P ^ 2) * P ^ 2 = 1 / sjCsmall Ω₁ by field_simp [hCs_pos.ne', hP0.ne']] at h1'
    have h2' : 1 / sjCsmall Ω₁ ≤ sjDdet * sjY0Fast Ω₁ / 8 := by
      rw [div_le_div_iff₀ hCs_pos (by norm_num : (0 : ℝ) < 8)]
      have h3' := mul_le_mul_of_nonneg_right hCs_ge (mul_pos hd_det_pos hy0_pos).le
      field_simp [hd_det_pos.ne', hy0_pos.ne'] at h3'
      linarith only [h3']
    exact h1'.trans h2'
  have hsmall_v : (4 * xf / sjDdet) * (1 / sjY0Fast Ω₁) ≤ 1 / 2 := by
    have h1 : xf ≤ xf * P ^ 2 := le_mul_of_one_le_right (Real.exp_pos _).le (by nlinarith)
    have h3 : xf ≤ sjDdet * sjY0Fast Ω₁ / 8 := h1.trans hxfP2
    rw [show 4 * xf / sjDdet * (1 / sjY0Fast Ω₁) = 4 * xf / (sjDdet * sjY0Fast Ω₁) by ring,
      div_le_iff₀ (mul_pos hd_det_pos hy0_pos)]
    linarith
  have hB₁ : Φ (x₁ • A .frame1 + x₂ • A .frame2 + xf • A .fast) ≤ a * B := by
    have h := hneg (-(1 / a)) (neg_lt_zero.mpr (by positivity))
    have he1 : ∀ k, eig k * (-(1 / a)) = -(eig k / a) := fun k => by ring
    simp only [he1] at h
    have habs : |-(1 / a)| = 1 / a := by rw [abs_neg, abs_of_pos (by positivity)]
    rw [habs, show B / (1 / a) = a * B by field_simp [ha0.ne']] at h
    exact h
  have hB₂ : Φ ((x₁ ^ 2) • A .frame1 + (x₂ ^ 2) • A .frame2 + (xf ^ 2) • A .fast) ≤ a * B := by
    have h := hneg (-(2 / a)) (neg_lt_zero.mpr (by positivity))
    have he2 : ∀ k, Real.exp (eig k * (-(2 / a))) = (Real.exp (-(eig k / a))) ^ 2 := fun k => by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    simp only [he2] at h
    have habs : |-(2 / a)| = 2 / a := by rw [abs_neg, abs_of_pos (by positivity)]
    rw [habs] at h
    exact h.trans (by
      rw [show B / (2 / a) = (a * B) / 2 by field_simp [ha0.ne']]
      exact half_le_self (mul_nonneg ha0.le hBnn))
  have hB₃ : Φ (y₁ • A .frame1 + y₂ • A .frame2 + yf • A .fast) ≤ P ^ 2 * B := by
    have h := hneg (-(1 / P ^ 2)) (neg_lt_zero.mpr (by positivity))
    have he3 : ∀ k, eig k * (-(1 / P ^ 2)) = -(eig k / P ^ 2) := fun k => by ring
    simp only [he3] at h
    have habs : |-(1 / P ^ 2)| = 1 / P ^ 2 := by rw [abs_neg, abs_of_pos (by positivity)]
    rw [habs, show B / (1 / P ^ 2) = P ^ 2 * B by field_simp [hP0.ne']] at h
    exact h
  obtain ⟨hV_frame, hV_fast⟩ := vandermonde_three_seminorm Φ hΦ_nn hΦ_add hΦ_smul
    hdet.1 hy0_pos hdet.2.1 hdet.2.2 hx₁_1 hx₂_1 (Real.exp_pos _).le hxf_1 hy₁_1 hy₂_1 hyf_ge
    hB₁ hB₂ hB₃ hsmall_v
  have hK_in : 2 * (a * B + a * B) / sjDdet + 4 * xf / sjDdet * (P ^ 2 * B / sjY0Fast Ω₁) ≤
      sjKV Ω₁ * a * B := by
    have hterm2 : 4 * xf / sjDdet * (P ^ 2 * B / sjY0Fast Ω₁) ≤ (1 / 2) * B := by
      rw [show 4 * xf / sjDdet * (P ^ 2 * B / sjY0Fast Ω₁) =
        4 / (sjDdet * sjY0Fast Ω₁) * (xf * P ^ 2) * B by ring]
      have h1' : 4 / (sjDdet * sjY0Fast Ω₁) * (xf * P ^ 2) ≤ 1 / 2 := by
        have h2' := mul_le_mul_of_nonneg_left hxfP2
          (show 0 ≤ 4 / (sjDdet * sjY0Fast Ω₁) by positivity)
        have hsimp : 4 / (sjDdet * sjY0Fast Ω₁) * (sjDdet * sjY0Fast Ω₁ / 8) = 1 / 2 := by
          field_simp [hd_det_pos.ne', hy0_pos.ne']; ring
        linarith only [h2', hsimp]
      exact mul_le_mul_of_nonneg_right h1' hBnn
    have hKV1 : 12 / sjDdet ≤ sjKV Ω₁ := le_trans (le_max_left _ _) (le_max_right _ _)
    have hKV2 : 1 ≤ sjKV Ω₁ := le_max_left _ _
    have hinv_pos : 0 < 1 / sjDdet := by positivity
    have hterm1 : 2 * (a * B + a * B) / sjDdet = (4 / sjDdet) * (a * B) := by ring
    have hB_le : (1 / 2) * B ≤ (1 / 2) * (a * B) := by
      have : B ≤ a * B := le_mul_of_one_le_left hBnn (by linarith)
      linarith only [this]
    have hcoef : 4 / sjDdet + 1 / 2 ≤ sjKV Ω₁ := by
      have h4_le : 4 / sjDdet ≤ 12 / sjDdet / 2 := by
        rw [show 12 / sjDdet / 2 = 6 * (1 / sjDdet) by ring, show 4 / sjDdet = 4 * (1 / sjDdet) by ring]
        linarith only [hinv_pos]
      linarith only [h4_le, hKV1, hKV2]
    have hmul := mul_le_mul_of_nonneg_right hcoef (mul_nonneg ha0.le hBnn)
    rw [hterm1]
    linarith only [hterm2, hB_le, hmul]
  have hFrame_bd : Φ (A .frame1) + Φ (A .frame2) ≤ 2 * sjKV Ω₁ * a * B := by
    have hV_frame' : Φ (A .frame1) + Φ (A .frame2) ≤
        2 * (2 * (a * B + a * B) / sjDdet + 4 * xf / sjDdet * (P ^ 2 * B / sjY0Fast Ω₁)) := hV_frame
    have h1 := mul_le_mul_of_nonneg_left hK_in (by norm_num : (0 : ℝ) ≤ 2)
    have h2 : 2 * (sjKV Ω₁ * a * B) = 2 * sjKV Ω₁ * a * B := by ring
    linarith only [hV_frame', h1, h2]
  have hFast_bd : Φ (A .fast) ≤ sjCfast Ω₁ * P ^ 2 * B := by
    have hV_fast' : Φ (A .fast) ≤
        P ^ 2 * B / sjY0Fast Ω₁ +
          2 * (1 / sjY0Fast Ω₁) *
            (2 * (a * B + a * B) / sjDdet + 4 * xf / sjDdet * (P ^ 2 * B / sjY0Fast Ω₁)) := hV_fast
    have h1 : 2 * (1 / sjY0Fast Ω₁) * (2 * (a * B + a * B) / sjDdet +
        4 * xf / sjDdet * (P ^ 2 * B / sjY0Fast Ω₁)) ≤ (2 * sjKV Ω₁ / sjY0Fast Ω₁) * a * B := by
      have h2' := mul_le_mul_of_nonneg_left hK_in (show 0 ≤ 2 * (1 / sjY0Fast Ω₁) by positivity)
      have hsimp : 2 * (1 / sjY0Fast Ω₁) * (sjKV Ω₁ * a * B) = 2 * sjKV Ω₁ / sjY0Fast Ω₁ * a * B := by ring
      linarith only [h2', hsimp]
    have h2 : (2 * sjKV Ω₁ / sjY0Fast Ω₁) * a * B ≤ (2 * sjKV Ω₁ / sjY0Fast Ω₁) * P ^ 2 * B :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_le_P2 (by positivity)) hBnn
    have h3 : P ^ 2 * B / sjY0Fast Ω₁ + 2 * sjKV Ω₁ / sjY0Fast Ω₁ * P ^ 2 * B =
        sjCfast Ω₁ * P ^ 2 * B := by
      simp only [sjCfast]; ring
    linarith only [hV_fast', h1, h2, h3]
  have hij : i ≠ j := Finset.ne_of_mem_erase hi
  have hi_unst : i ∈ unstableModes := Finset.mem_of_mem_erase hi
  by_cases hif : i = .fast
  · subst hif
    have hj_hi : eig j ≤ 22 / 10 * a := by
      simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> linarith
    have hsep : Ω₁ / 4 * P ^ 2 ≤ |eig j - eig .fast| := by rw [abs_of_neg (by linarith)]; linarith
    have hinv : |eig j - eig .fast|⁻¹ ≤ 4 / (Ω₁ * P ^ 2) := by
      have h1 := inv_anti₀ (by positivity : 0 < Ω₁ / 4 * P ^ 2) hsep
      rwa [show (Ω₁ / 4 * P ^ 2)⁻¹ = 4 / (Ω₁ * P ^ 2) by field_simp [hΩ₁.ne', hP0.ne']] at h1
    have h1 : |eig j - eig .fast|⁻¹ * Φ (A .fast) ≤ (4 / (Ω₁ * P ^ 2)) * (sjCfast Ω₁ * P ^ 2 * B) :=
      mul_le_mul hinv hFast_bd (hΦ_nn _) (by positivity)
    rw [show 4 / (Ω₁ * P ^ 2) * (sjCfast Ω₁ * P ^ 2 * B) = (4 * sjCfast Ω₁ / Ω₁) * B by
      field_simp [hΩ₁.ne', hP0.ne']] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) hBnn)
  · have hi_fr : i ∈ frameModes := by
      simp only [unstableModes, Finset.mem_insert, Finset.mem_singleton] at hi_unst
      rcases hi_unst with rfl | rfl | rfl
      · simp [frameModes]
      · simp [frameModes]
      · exact absurd rfl hif
    have hsep : 7 / 10 * a ≤ |eig j - eig i| := by
      simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj hi_fr
      rcases hj with rfl | rfl <;> rcases hi_fr with rfl | rfl
      · exact absurd rfl hij
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
      · exact absurd rfl hij
    have hinv : |eig j - eig i|⁻¹ ≤ 2 / a := by
      have h1 : a / 2 ≤ |eig j - eig i| := by linarith
      have h2 := inv_anti₀ (by positivity : 0 < a / 2) h1
      rwa [show (a / 2)⁻¹ = 2 / a by field_simp [ha0.ne']] at h2
    have hAi : Φ (A i) ≤ 2 * sjKV Ω₁ * a * B := by
      simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hi_fr
      rcases hi_fr with rfl | rfl <;> linarith [hΦ_nn (A .frame1), hΦ_nn (A .frame2)]
    have h1 : |eig j - eig i|⁻¹ * Φ (A i) ≤ (2 / a) * (2 * sjKV Ω₁ * a * B) :=
      mul_le_mul hinv hAi (hΦ_nn _) (by positivity)
    rw [show 2 / a * (2 * sjKV Ω₁ * a * B) = (4 * sjKV Ω₁) * B by field_simp [ha0.ne']; ring] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) hBnn)

private lemma sj_obs_bound_of_kobs {ν β : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β (refA ν β)} (S : FiveModeData ν β (refA ν β) wPin D)
    (C : CutsData) {j : ModeIdx} (hj : j ∈ frameModes)
    {c_r b_r Ω₁ B : ℝ} (hc_r : 0 < c_r) (hb_r : 0 < b_r) (hΩ₁ : 0 < Ω₁) (hBnn : 0 ≤ B)
    (ha8 : 8 ≤ refA ν β) (hP4 : 4 ≤ refP ν β) (ha_le_P2 : refA ν β ≤ (refP ν β) ^ 2)
    (hci : innerC0 < refP ν β + C.M * Real.log (refP ν β))
    (hf1_lo : 9 / 10 * refA ν β ≤ S.eig .frame1) (hf1_hi : S.eig .frame1 ≤ 11 / 10 * refA ν β)
    (hf2_lo : 18 / 10 * refA ν β ≤ S.eig .frame2) (hf2_hi : S.eig .frame2 ≤ 22 / 10 * refA ν β)
    (hfast_lo : Ω₁ / 2 * (refP ν β) ^ 2 ≤ S.eig .fast)
    (hfast_hi : S.eig .fast ≤ 3 * Ω₁ / 2 * (refP ν β) ^ 2)
    (hframe_le : 22 / 10 * refA ν β ≤ Ω₁ / 4 * (refP ν β) ^ 2)
    (hexp_tiny : Real.exp (-(Ω₁ / 2 * (refP ν β) ^ 2 / refA ν β)) ≤
      1 / (sjCsmall Ω₁ * (refP ν β) ^ 2))
    (g : H2Space (refA ν β))
    (hKneg : ∀ t < 0, S.fieldKernelA t g =
      -(∑ i ∈ unstableModes,
        (Real.exp (S.eig i * t) : ℂ) • rieszP D.res (S.eig i : ℂ) (S.rad i) g))
    (hSjA_dom : S.artRedInv' j g ∈ (ouDomain D.ha).prod (ouDomain D.ha))
    (hlam_int : IntegrableOn (fun t : ℝ => (Real.exp (-(S.eig j * t)) : ℂ) • S.fieldKernelA t g) (Ioi 0))
    (hEq : S.artRedInv' j g =
      (∫ t in Ioi (0 : ℝ), (Real.exp (-(S.eig j * t)) : ℂ) • S.fieldKernelA t g) +
        ∑ i ∈ unstableModes.erase j,
          (((S.eig j - S.eig i : ℝ) : ℂ)⁻¹) • rieszP D.res (S.eig i : ℂ) (S.rad i) g)
    (hKint : Integrable (fun t : ℝ => Real.exp (c_r * refA ν β * |t|) *
      (R10.y0Norm D.ha D.prof (refP ν β) C.M
          (R10.pinProj D.ha wPin (refP ν β) (profW' ν β) (refColAt ν β (refA ν β)) (S.fieldKernelA t g)) +
        ‖R10.pinX D.ha wPin (refP ν β) (profW' ν β) (S.fieldKernelA t g)‖)))
    (hKbd : ∀ t : ℝ, t ≠ 0 →
      (∫ s : ℝ, Real.exp (c_r * refA ν β * |s|) *
        (R10.y0Norm D.ha D.prof (refP ν β) C.M
            (R10.pinProj D.ha wPin (refP ν β) (profW' ν β) (refColAt ν β (refA ν β)) (S.fieldKernelA s g)) +
          ‖R10.pinX D.ha wPin (refP ν β) (profW' ν β) (S.fieldKernelA s g)‖)) +
        |t| * Real.exp (b_r * refA ν β * |t|) *
          (R10.y0Norm D.ha D.prof (refP ν β) C.M
              (R10.pinProj D.ha wPin (refP ν β) (profW' ν β) (refColAt ν β (refA ν β)) (S.fieldKernelA t g)) +
            ‖R10.pinX D.ha wPin (refP ν β) (profW' ν β) (S.fieldKernelA t g)‖) ≤ B) :
    R10.y0Norm D.ha D.prof (refP ν β) C.M
        (R10.pinProj D.ha wPin (refP ν β) (profW' ν β) (refColAt ν β (refA ν β)) (S.artRedInv' j g)) +
      ‖R10.pinX D.ha wPin (refP ν β) (profW' ν β) (S.artRedInv' j g)‖ ≤ (2 + 4 * sjCres Ω₁) * B := by
  have ha0 : 0 < refA ν β := D.ha
  have hP1 : 1 < refP ν β := by linarith
  have hP0 : 0 < refP ν β := by linarith
  have hj_unst : j ∈ unstableModes := by
    simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> simp [unstableModes]
  have hCres_pos : 0 < sjCres Ω₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let QpCLM : H2Space (refA ν β) →L[ℂ] H2Space (refA ν β) :=
    ContinuousLinearMap.id ℂ (H2Space (refA ν β)) - S.ellCLM.smulRight (refColAt ν β (refA ν β))
  have hQp_eq_pinProj : ∀ U : H2Space (refA ν β), R10.pairFormDomain D.ha U →
      R10.pinProj D.ha wPin (refP ν β) (profW' ν β) (refColAt ν β (refA ν β)) U = QpCLM U := fun U hU => by
    unfold R10.pinProj
    rw [R10.pinX_eq_pinCLM S.hP_pos S.hwPin.1.continuous S.hwPin.2.1 hU.2]; rfl
  let I_g := ∫ t in Ioi (0 : ℝ), (Real.exp (-(S.eig j * t)) : ℂ) • S.fieldKernelA t g
  have hPi_dom : ∀ i : ModeIdx, rieszP D.res (S.eig i : ℂ) (S.rad i) g ∈
      (ouDomain D.ha).prod (ouDomain D.ha) := fun i => by
    rw [S.hpsi_riesz i g]; exact Submodule.smul_mem _ _ (S.phi i).2
  have hSum_dom : (∑ i ∈ unstableModes.erase j,
      (((S.eig j - S.eig i : ℝ) : ℂ)⁻¹) • rieszP D.res (S.eig i : ℂ) (S.rad i) g) ∈
      (ouDomain D.ha).prod (ouDomain D.ha) :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hPi_dom i)
  have hIg_dom : I_g ∈ (ouDomain D.ha).prod (ouDomain D.ha) := by
    have : I_g = S.artRedInv' j g - ∑ i ∈ unstableModes.erase j,
        (((S.eig j - S.eig i : ℝ) : ℂ)⁻¹) • rieszP D.res (S.eig i : ℂ) (S.rad i) g := by
      dsimp only [I_g]; rw [hEq]; abel
    rw [this]; exact Submodule.sub_mem _ hSjA_dom hSum_dom
  have hSjA_pf := R10.pairFormDomain.of_ouDomain hSjA_dom
  have hIg_pf := R10.pairFormDomain.of_ouDomain hIg_dom
  have hSum_pf := R10.pairFormDomain.of_ouDomain hSum_dom
  have hInt_obs : R10.y0Norm D.ha D.prof (refP ν β) C.M (QpCLM I_g) + ‖S.ellCLM I_g‖ ≤ 2 * B := by
    have hQpI_eq : QpCLM I_g = ∫ t in Ioi (0 : ℝ),
        (Real.exp (-(S.eig j * t)) : ℂ) • QpCLM (S.fieldKernelA t g) := by
      change (QpCLM.restrictScalars ℝ) (∫ t in Ioi (0 : ℝ),
        (Real.exp (-(S.eig j * t)) : ℂ) • S.fieldKernelA t g) = _
      rw [← (QpCLM.restrictScalars ℝ).integral_comp_comm hlam_int]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      change QpCLM ((Real.exp (-(S.eig j * t)) : ℂ) • S.fieldKernelA t g) = _
      rw [map_smul]
    have hQpI_pf : R10.pairFormDomain D.ha (QpCLM I_g) :=
      hIg_pf.sub ((R10.pairFormDomain.of_ouDomain S.hFa_dom).smul _)
    have hY_int_Ioi : IntegrableOn (fun t : ℝ =>
        R10.y0Norm D.ha D.prof (refP ν β) C.M ((Real.exp (-(S.eig j * t)) : ℂ) • QpCLM (S.fieldKernelA t g)))
        (Ioi 0) := by
      have hF_cont : ContinuousOn (fun t : ℝ =>
          (Real.exp (-(S.eig j * t)) : ℂ) • QpCLM (S.fieldKernelA t g)) (Ioi 0) :=
        ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          ((continuous_const.mul continuous_id).neg))).continuousOn).smul
          (QpCLM.continuous.comp_continuousOn (continuousOn_fieldKernelA_Ioi S g))
      have hF_dom : ∀ t ∈ Ioi (0 : ℝ),
          R10.pairFormDomain D.ha ((Real.exp (-(S.eig j * t)) : ℂ) • QpCLM (S.fieldKernelA t g)) :=
        fun t ht => ((R10.pairFormDomain.of_ouDomain (fieldKernelA_mem_dom S (ne_of_gt ht) g)).sub
          ((R10.pairFormDomain.of_ouDomain S.hFa_dom).smul _)).smul _
      have hmeas : AEStronglyMeasurable (fun t : ℝ =>
          R10.y0Norm D.ha D.prof (refP ν β) C.M ((Real.exp (-(S.eig j * t)) : ℂ) • QpCLM (S.fieldKernelA t g)))
          (volume.restrict (Ioi 0)) :=
        (stripSup_aestronglyMeasurable_of_continuousOn D.ha hP1 C.hM_pos hci
          measurableSet_Ioi hF_cont hF_dom).add
          ((((D.prof.SE.op.continuous.comp_continuousOn (continuous_fst.comp_continuousOn hF_cont)).norm).const_mul _).aestronglyMeasurable
            measurableSet_Ioi)
      refine (hKint.integrableOn (s := Ioi 0)).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (R10.y0Norm_nonneg _ _ _ _ _)]
      have hpf := R10.pairFormDomain.of_ouDomain (fieldKernelA_mem_dom S (ne_of_gt ht) g)
      have hQpf : R10.pairFormDomain D.ha (QpCLM (S.fieldKernelA t g)) :=
        hpf.sub ((R10.pairFormDomain.of_ouDomain S.hFa_dom).smul (S.ellCLM (S.fieldKernelA t g)))
      have hsm := R10.y0Norm_smul_le (Pr := D.prof) (P := refP ν β) (M := C.M) hP0
        (Real.exp (-(S.eig j * t)) : ℂ) hQpf
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at hsm
      have hle1 : Real.exp (-(S.eig j * t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (S.heig_pos j hj_unst).le ht.out.le))
      have hle2 : 1 ≤ Real.exp (c_r * refA ν β * |t|) :=
        Real.one_le_exp (mul_nonneg (mul_nonneg hc_r.le ha0.le) (abs_nonneg t))
      rw [hQp_eq_pinProj _ hpf]
      have hYnn := R10.y0Norm_nonneg D.ha D.prof (refP ν β) C.M (QpCLM (S.fieldKernelA t g))
      calc R10.y0Norm D.ha D.prof (refP ν β) C.M ((Real.exp (-(S.eig j * t)) : ℂ) • QpCLM (S.fieldKernelA t g))
          ≤ Real.exp (-(S.eig j * t)) * R10.y0Norm D.ha D.prof (refP ν β) C.M (QpCLM (S.fieldKernelA t g)) := hsm
        _ ≤ 1 * R10.y0Norm D.ha D.prof (refP ν β) C.M (QpCLM (S.fieldKernelA t g)) :=
            mul_le_mul_of_nonneg_right hle1 hYnn
        _ ≤ Real.exp (c_r * refA ν β * |t|) *
              (R10.y0Norm D.ha D.prof (refP ν β) C.M (QpCLM (S.fieldKernelA t g)) +
                ‖R10.pinX D.ha wPin (refP ν β) (profW' ν β) (S.fieldKernelA t g)‖) :=
            mul_le_mul hle2 (le_add_of_nonneg_right (norm_nonneg _)) hYnn (Real.exp_pos _).le
    have hQp_int_Ioi : IntegrableOn (fun t : ℝ =>
        (Real.exp (-(S.eig j * t)) : ℂ) • QpCLM (S.fieldKernelA t g)) (Ioi 0) :=
      ((QpCLM.restrictScalars ℝ).integrable_comp hlam_int).congr
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ => by
          change QpCLM ((Real.exp (-(S.eig j * t)) : ℂ) • S.fieldKernelA t g) = _
          rw [map_smul])
    have hK_Ioi_le_B : (∫ t in Ioi (0 : ℝ), Real.exp (c_r * refA ν β * |t|) *
        (R10.y0Norm D.ha D.prof (refP ν β) C.M
            (R10.pinProj D.ha wPin (refP ν β) (profW' ν β) (refColAt ν β (refA ν β)) (S.fieldKernelA t g)) +
          ‖R10.pinX D.ha wPin (refP ν β) (profW' ν β) (S.fieldKernelA t g)‖)) ≤ B := by
      have h1 := setIntegral_le_integral (s := Ioi 0) hKint (Eventually.of_forall fun t =>
        mul_nonneg (Real.exp_pos _).le (add_nonneg (R10.y0Norm_nonneg _ _ _ _ _) (norm_nonneg _)))
      have h2 := hKbd 1 one_ne_zero
      have h3 : 0 ≤ |(1 : ℝ)| * Real.exp (b_r * refA ν β * |1|) *
          (R10.y0Norm D.ha D.prof (refP ν β) C.M
              (R10.pinProj D.ha wPin (refP ν β) (profW' ν β) (refColAt ν β (refA ν β)) (S.fieldKernelA 1 g)) +
            ‖R10.pinX D.ha wPin (refP ν β) (profW' ν β) (S.fieldKernelA 1 g)‖) :=
        mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
          (add_nonneg (R10.y0Norm_nonneg _ _ _ _ _) (norm_nonneg _))
      linarith only [h1, h2, h3]
    have hY_I_le : R10.y0Norm D.ha D.prof (refP ν β) C.M (QpCLM I_g) ≤ B := by
      rw [hQpI_eq]
      refine (y0Norm_integral_le D.ha hP1 C.hM_pos hci measurableSet_Ioi hQp_int_Ioi
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
          ((R10.pairFormDomain.of_ouDomain (fieldKernelA_mem_dom S (ne_of_gt ht) g)).sub
            ((R10.pairFormDomain.of_ouDomain S.hFa_dom).smul _)).smul _)
        (hQpI_eq ▸ hQpI_pf) hY_int_Ioi).trans ?_
      refine (setIntegral_mono_on hY_int_Ioi hKint.integrableOn measurableSet_Ioi fun t ht => ?_).trans hK_Ioi_le_B
      have hpf := R10.pairFormDomain.of_ouDomain (fieldKernelA_mem_dom S (ne_of_gt ht) g)
      have hQpf : R10.pairFormDomain D.ha (QpCLM (S.fieldKernelA t g)) :=
        hpf.sub ((R10.pairFormDomain.of_ouDomain S.hFa_dom).smul (S.ellCLM (S.fieldKernelA t g)))
      have hsm := R10.y0Norm_smul_le (Pr := D.prof) (P := refP ν β) (M := C.M) hP0
        (Real.exp (-(S.eig j * t)) : ℂ) hQpf
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at hsm
      have hle1 : Real.exp (-(S.eig j * t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (S.heig_pos j hj_unst).le ht.out.le))
      have hle2 : 1 ≤ Real.exp (c_r * refA ν β * |t|) :=
        Real.one_le_exp (mul_nonneg (mul_nonneg hc_r.le ha0.le) (abs_nonneg t))
      rw [hQp_eq_pinProj _ hpf]
      have hYnn := R10.y0Norm_nonneg D.ha D.prof (refP ν β) C.M (QpCLM (S.fieldKernelA t g))
      calc R10.y0Norm D.ha D.prof (refP ν β) C.M ((Real.exp (-(S.eig j * t)) : ℂ) • QpCLM (S.fieldKernelA t g))
          ≤ Real.exp (-(S.eig j * t)) * R10.y0Norm D.ha D.prof (refP ν β) C.M (QpCLM (S.fieldKernelA t g)) := hsm
        _ ≤ 1 * R10.y0Norm D.ha D.prof (refP ν β) C.M (QpCLM (S.fieldKernelA t g)) :=
            mul_le_mul_of_nonneg_right hle1 hYnn
        _ ≤ Real.exp (c_r * refA ν β * |t|) *
              (R10.y0Norm D.ha D.prof (refP ν β) C.M (QpCLM (S.fieldKernelA t g)) +
                ‖R10.pinX D.ha wPin (refP ν β) (profW' ν β) (S.fieldKernelA t g)‖) :=
            mul_le_mul hle2 (le_add_of_nonneg_right (norm_nonneg _)) hYnn (Real.exp_pos _).le
    have hEll_I_le : ‖S.ellCLM I_g‖ ≤ B := by
      have hcomm : S.ellCLM I_g =
          ∫ t in Ioi (0 : ℝ), S.ellCLM ((Real.exp (-(S.eig j * t)) : ℂ) • S.fieldKernelA t g) := by
        change (S.ellCLM.restrictScalars ℝ) (∫ t in Ioi (0 : ℝ),
          (Real.exp (-(S.eig j * t)) : ℂ) • S.fieldKernelA t g) = _
        rw [← (S.ellCLM.restrictScalars ℝ).integral_comp_comm hlam_int]; rfl
      have hint_ell : IntegrableOn (fun t : ℝ =>
          ‖S.ellCLM ((Real.exp (-(S.eig j * t)) : ℂ) • S.fieldKernelA t g)‖) (Ioi 0) :=
        ((S.ellCLM.restrictScalars ℝ).integrable_comp hlam_int).norm
      rw [hcomm]
      refine (norm_integral_le_integral_norm _).trans
        ((setIntegral_mono_on hint_ell hKint.integrableOn measurableSet_Ioi fun t ht => ?_).trans hK_Ioi_le_B)
      have hpf := R10.pairFormDomain.of_ouDomain (fieldKernelA_mem_dom S (ne_of_gt ht) g)
      rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        R10.pinX_eq_pinCLM S.hP_pos S.hwPin.1.continuous S.hwPin.2.1 hpf.2]
      have hle1 : Real.exp (-(S.eig j * t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (S.heig_pos j hj_unst).le ht.out.le))
      have hle2 : 1 ≤ Real.exp (c_r * refA ν β * |t|) :=
        Real.one_le_exp (mul_nonneg (mul_nonneg hc_r.le ha0.le) (abs_nonneg t))
      have hEnn := norm_nonneg (S.ellCLM (S.fieldKernelA t g))
      calc Real.exp (-(S.eig j * t)) * ‖S.ellCLM (S.fieldKernelA t g)‖
          ≤ 1 * ‖S.ellCLM (S.fieldKernelA t g)‖ := mul_le_mul_of_nonneg_right hle1 hEnn
        _ ≤ Real.exp (c_r * refA ν β * |t|) *
              (R10.y0Norm D.ha D.prof (refP ν β) C.M
                  (R10.pinProj D.ha wPin (refP ν β) (profW' ν β) (refColAt ν β (refA ν β)) (S.fieldKernelA t g)) +
                ‖S.ellCLM (S.fieldKernelA t g)‖) :=
            mul_le_mul hle2 (le_add_of_nonneg_left (R10.y0Norm_nonneg _ _ _ _ _))
              hEnn (Real.exp_pos _).le
    linarith only [hY_I_le, hEll_I_le]
  let DomP := (ouDomain D.ha).prod (ouDomain D.ha)
  let Φ : DomP × ℂ → ℝ := fun p => R10.y0Norm D.ha D.prof (refP ν β) C.M (p.1 : H2Space (refA ν β)) + ‖p.2‖
  have hΦ_nn : ∀ p, 0 ≤ Φ p := fun p => add_nonneg (R10.y0Norm_nonneg _ _ _ _ _) (norm_nonneg _)
  have hΦ_add : ∀ p q, Φ (p + q) ≤ Φ p + Φ q := fun p q => by
    have h1 := R10.y0Norm_add_le (Pr := D.prof) (P := refP ν β) (M := C.M) hP0
      (R10.pairFormDomain.of_ouDomain p.1.2) (R10.pairFormDomain.of_ouDomain q.1.2)
    have h2 := norm_add_le p.2 q.2
    simp only [Φ, Prod.fst_add, Prod.snd_add, Submodule.coe_add]
    linarith only [h1, h2]
  have hΦ_smul : ∀ (r : ℝ) (p : DomP × ℂ), Φ (r • p) ≤ |r| * Φ p := fun r p => by
    have h1 := R10.y0Norm_smul_le (Pr := D.prof) (P := refP ν β) (M := C.M) hP0 (r : ℂ)
      (R10.pairFormDomain.of_ouDomain p.1.2)
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    have h2 : ‖r • p.2‖ = |r| * ‖p.2‖ := by rw [norm_smul, Real.norm_eq_abs]
    simp only [Φ, Prod.smul_fst, Prod.smul_snd]
    change R10.y0Norm D.ha D.prof (refP ν β) C.M ((r : ℂ) • (p.1 : H2Space (refA ν β))) + ‖r • p.2‖ ≤ _
    linarith only [h1, h2]
  have hQpP_dom : ∀ i : ModeIdx, QpCLM (rieszP D.res (S.eig i : ℂ) (S.rad i) g) ∈ DomP := fun i =>
    Submodule.sub_mem _ (hPi_dom i) (Submodule.smul_mem _ _ S.hFa_dom)
  let A : ModeIdx → DomP × ℂ := fun i =>
    (⟨QpCLM (rieszP D.res (S.eig i : ℂ) (S.rad i) g), hQpP_dom i⟩,
      S.ellCLM (rieszP D.res (S.eig i : ℂ) (S.rad i) g))
  have hneg_eval : ∀ t < 0,
      Φ (Real.exp (S.eig .frame1 * t) • A .frame1 +
          Real.exp (S.eig .frame2 * t) • A .frame2 +
          Real.exp (S.eig .fast * t) • A .fast) ≤ B / |t| := by
    intro t ht
    have htne : t ≠ 0 := ne_of_lt ht
    have hK_t := hKneg t ht
    have hsum_eq :
        ((Real.exp (S.eig .frame1 * t) • A .frame1 +
          Real.exp (S.eig .frame2 * t) • A .frame2 +
          Real.exp (S.eig .fast * t) • A .fast).1 : H2Space (refA ν β)) =
        -(QpCLM (S.fieldKernelA t g)) := by
      rw [hK_t, map_neg, neg_neg, map_sum]
      have hunst_sum : unstableModes = {.frame1, .frame2, .fast} := rfl
      rw [hunst_sum, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      simp only [A, Prod.fst_add, Prod.smul_fst, Submodule.coe_add, map_smul]
      change (Real.exp (S.eig .frame1 * t) : ℂ) • QpCLM _ +
          (Real.exp (S.eig .frame2 * t) : ℂ) • QpCLM _ +
          (Real.exp (S.eig .fast * t) : ℂ) • QpCLM _ = _
      abel
    have hsum_ell :
        (Real.exp (S.eig .frame1 * t) • A .frame1 +
          Real.exp (S.eig .frame2 * t) • A .frame2 +
          Real.exp (S.eig .fast * t) • A .fast).2 =
        -(S.ellCLM (S.fieldKernelA t g)) := by
      rw [hK_t, map_neg, neg_neg, map_sum]
      have hunst_sum : unstableModes = {.frame1, .frame2, .fast} := rfl
      rw [hunst_sum, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      simp only [A, Prod.snd_add, Prod.smul_snd, map_smul, Complex.real_smul, smul_eq_mul]
      ring
    have hpf_t := R10.pairFormDomain.of_ouDomain (fieldKernelA_mem_dom S htne g)
    have hQpf_t : R10.pairFormDomain D.ha (QpCLM (S.fieldKernelA t g)) :=
      hpf_t.sub ((R10.pairFormDomain.of_ouDomain S.hFa_dom).smul (S.ellCLM (S.fieldKernelA t g)))
    have hneg_y0 : R10.y0Norm D.ha D.prof (refP ν β) C.M (-(QpCLM (S.fieldKernelA t g))) ≤
        R10.y0Norm D.ha D.prof (refP ν β) C.M (QpCLM (S.fieldKernelA t g)) := by
      simpa using R10.y0Norm_smul_le (Pr := D.prof) (P := refP ν β) (M := C.M) hP0 (-1 : ℂ) hQpf_t
    have hpt_bd := hKbd t htne
    have hint_nn : 0 ≤ ∫ s : ℝ, Real.exp (c_r * refA ν β * |s|) *
        (R10.y0Norm D.ha D.prof (refP ν β) C.M
            (R10.pinProj D.ha wPin (refP ν β) (profW' ν β) (refColAt ν β (refA ν β)) (S.fieldKernelA s g)) +
          ‖R10.pinX D.ha wPin (refP ν β) (profW' ν β) (S.fieldKernelA s g)‖) :=
      integral_nonneg fun s => mul_nonneg (Real.exp_pos _).le
        (add_nonneg (R10.y0Norm_nonneg _ _ _ _ _) (norm_nonneg _))
    have hexp_ge1 : 1 ≤ Real.exp (b_r * refA ν β * |t|) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg hb_r.le ha0.le) (abs_nonneg t))
    have hK_le : |t| * (R10.y0Norm D.ha D.prof (refP ν β) C.M (QpCLM (S.fieldKernelA t g)) +
        ‖S.ellCLM (S.fieldKernelA t g)‖) ≤ B := by
      rw [hQp_eq_pinProj _ hpf_t,
        R10.pinX_eq_pinCLM S.hP_pos S.hwPin.1.continuous S.hwPin.2.1 hpf_t.2] at hpt_bd
      have hnn := add_nonneg (R10.y0Norm_nonneg D.ha D.prof (refP ν β) C.M (QpCLM (S.fieldKernelA t g)))
        (norm_nonneg (S.ellCLM (S.fieldKernelA t g)))
      have hstep : |t| * (R10.y0Norm D.ha D.prof (refP ν β) C.M (QpCLM (S.fieldKernelA t g)) +
          ‖S.ellCLM (S.fieldKernelA t g)‖) ≤
          |t| * Real.exp (b_r * refA ν β * |t|) *
            (R10.y0Norm D.ha D.prof (refP ν β) C.M (QpCLM (S.fieldKernelA t g)) +
              ‖S.ellCLM (S.fieldKernelA t g)‖) :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (abs_nonneg t) hexp_ge1) hnn
      exact hstep.trans ((le_add_of_nonneg_left hint_nn).trans hpt_bd)
    have habs_pos : 0 < |t| := abs_pos.mpr htne
    rw [le_div_iff₀ habs_pos]
    dsimp only [Φ]
    rw [hsum_eq, hsum_ell, norm_neg]
    have hmul := mul_le_mul_of_nonneg_right
      (add_le_add_right hneg_y0 ‖S.ellCLM (S.fieldKernelA t g)‖) habs_pos.le
    rw [mul_comm] at hK_le
    linarith only [hmul, hK_le]
  have hRes_term := sj_vandermonde_residue Φ hΦ_nn hΦ_add hΦ_smul
    ha8 hP4 ha_le_P2 hΩ₁ hBnn hf1_lo hf1_hi hf2_lo hf2_hi hfast_lo hfast_hi
    hframe_le hexp_tiny hneg_eval j hj
  -- Direct two-term triangle inequality on `unstableModes.erase j` (avoiding `Finset.sum` over `DomP`)
  have hTerm_obs : ∀ i ∈ unstableModes.erase j,
      R10.y0Norm D.ha D.prof (refP ν β) C.M
          (QpCLM ((((S.eig j - S.eig i : ℝ) : ℂ)⁻¹) • rieszP D.res (S.eig i : ℂ) (S.rad i) g)) +
        ‖S.ellCLM ((((S.eig j - S.eig i : ℝ) : ℂ)⁻¹) • rieszP D.res (S.eig i : ℂ) (S.rad i) g)‖ ≤
        sjCres Ω₁ * B := fun i hi => by
    have hpf_i := R10.pairFormDomain.of_ouDomain (hQpP_dom i)
    rw [map_smul, map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
    have hsm := R10.y0Norm_smul_le (Pr := D.prof) (P := refP ν β) (M := C.M) hP0
      (((S.eig j - S.eig i : ℝ) : ℂ)⁻¹) hpf_i
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs] at hsm
    have hle := hRes_term i hi
    dsimp only [Φ, A] at hle
    have hadd : |S.eig j - S.eig i|⁻¹ * R10.y0Norm D.ha D.prof (refP ν β) C.M
          (QpCLM (rieszP D.res (S.eig i : ℂ) (S.rad i) g)) +
        |S.eig j - S.eig i|⁻¹ * ‖S.ellCLM (rieszP D.res (S.eig i : ℂ) (S.rad i) g)‖ =
        |S.eig j - S.eig i|⁻¹ *
          (R10.y0Norm D.ha D.prof (refP ν β) C.M (QpCLM (rieszP D.res (S.eig i : ℂ) (S.rad i) g)) +
            ‖S.ellCLM (rieszP D.res (S.eig i : ℂ) (S.rad i) g)‖) := by ring
    linarith only [hsm, hadd, hle]
  have hPair_obs : ∀ (i₁ i₂ : ModeIdx), i₁ ∈ unstableModes.erase j → i₂ ∈ unstableModes.erase j →
      R10.y0Norm D.ha D.prof (refP ν β) C.M
          (QpCLM ((((S.eig j - S.eig i₁ : ℝ) : ℂ)⁻¹) • rieszP D.res (S.eig i₁ : ℂ) (S.rad i₁) g +
            (((S.eig j - S.eig i₂ : ℝ) : ℂ)⁻¹) • rieszP D.res (S.eig i₂ : ℂ) (S.rad i₂) g)) +
        ‖S.ellCLM ((((S.eig j - S.eig i₁ : ℝ) : ℂ)⁻¹) • rieszP D.res (S.eig i₁ : ℂ) (S.rad i₁) g +
            (((S.eig j - S.eig i₂ : ℝ) : ℂ)⁻¹) • rieszP D.res (S.eig i₂ : ℂ) (S.rad i₂) g)‖ ≤
        2 * sjCres Ω₁ * B := fun i₁ i₂ hi₁ hi₂ => by
    rw [map_add, map_add]
    have hpf1 : R10.pairFormDomain D.ha
        (QpCLM ((((S.eig j - S.eig i₁ : ℝ) : ℂ)⁻¹) • rieszP D.res (S.eig i₁ : ℂ) (S.rad i₁) g)) := by
      rw [map_smul]; exact (R10.pairFormDomain.of_ouDomain (hQpP_dom i₁)).smul _
    have hpf2 : R10.pairFormDomain D.ha
        (QpCLM ((((S.eig j - S.eig i₂ : ℝ) : ℂ)⁻¹) • rieszP D.res (S.eig i₂ : ℂ) (S.rad i₂) g)) := by
      rw [map_smul]; exact (R10.pairFormDomain.of_ouDomain (hQpP_dom i₂)).smul _
    have hY := R10.y0Norm_add_le (Pr := D.prof) (P := refP ν β) (M := C.M) hP0 hpf1 hpf2
    have hE := norm_add_le
      (S.ellCLM ((((S.eig j - S.eig i₁ : ℝ) : ℂ)⁻¹) • rieszP D.res (S.eig i₁ : ℂ) (S.rad i₁) g))
      (S.ellCLM ((((S.eig j - S.eig i₂ : ℝ) : ℂ)⁻¹) • rieszP D.res (S.eig i₂ : ℂ) (S.rad i₂) g))
    linarith only [hY, hE, hTerm_obs i₁ hi₁, hTerm_obs i₂ hi₂]
  have hSum_obs : R10.y0Norm D.ha D.prof (refP ν β) C.M
        (QpCLM (∑ i ∈ unstableModes.erase j,
          (((S.eig j - S.eig i : ℝ) : ℂ)⁻¹) • rieszP D.res (S.eig i : ℂ) (S.rad i) g)) +
      ‖S.ellCLM (∑ i ∈ unstableModes.erase j,
          (((S.eig j - S.eig i : ℝ) : ℂ)⁻¹) • rieszP D.res (S.eig i : ℂ) (S.rad i) g)‖ ≤
      2 * sjCres Ω₁ * B := by
    simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · have he : unstableModes.erase .frame1 = {.frame2, .fast} := by decide
      rw [he, Finset.sum_pair (by decide)]
      exact hPair_obs .frame2 .fast (by decide) (by decide)
    · have he : unstableModes.erase .frame2 = {.frame1, .fast} := by decide
      rw [he, Finset.sum_pair (by decide)]
      exact hPair_obs .frame1 .fast (by decide) (by decide)
  rw [hQp_eq_pinProj _ hSjA_pf,
    R10.pinX_eq_pinCLM S.hP_pos S.hwPin.1.continuous S.hwPin.2.1 hSjA_pf.2, hEq, map_add, map_add]
  have hY_tri : R10.y0Norm D.ha D.prof (refP ν β) C.M
        (QpCLM I_g + QpCLM (∑ i ∈ unstableModes.erase j,
          (((S.eig j - S.eig i : ℝ) : ℂ)⁻¹) • rieszP D.res (S.eig i : ℂ) (S.rad i) g)) ≤
      R10.y0Norm D.ha D.prof (refP ν β) C.M (QpCLM I_g) +
      R10.y0Norm D.ha D.prof (refP ν β) C.M (QpCLM (∑ i ∈ unstableModes.erase j,
        (((S.eig j - S.eig i : ℝ) : ℂ)⁻¹) • rieszP D.res (S.eig i : ℂ) (S.rad i) g)) :=
    R10.y0Norm_add_le (Pr := D.prof) (P := refP ν β) (M := C.M) hP0
      (hIg_pf.sub ((R10.pairFormDomain.of_ouDomain S.hFa_dom).smul (S.ellCLM I_g)))
      (hSum_pf.sub ((R10.pairFormDomain.of_ouDomain S.hFa_dom).smul (S.ellCLM (∑ i ∈ unstableModes.erase j,
        (((S.eig j - S.eig i : ℝ) : ℂ)⁻¹) • rieszP D.res (S.eig i : ℂ) (S.rad i) g))))
  have hEll_tri := norm_add_le (S.ellCLM I_g)
    (S.ellCLM (∑ i ∈ unstableModes.erase j,
      (((S.eig j - S.eig i : ℝ) : ℂ)⁻¹) • rieszP D.res (S.eig i : ℂ) (S.rad i) g))
  have hCBnn : 0 ≤ sjCres Ω₁ * B := mul_nonneg hCres_pos.le hBnn
  exact (add_le_add hY_tri hEll_tri).trans (by linarith only [hInt_obs, hSum_obs, hCBnn])

private lemma sj_pin_bound_of_pin {ν β : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β (refA ν β)} (S : FiveModeData ν β (refA ν β) wPin D)
    {j : ModeIdx} (hj : j ∈ frameModes)
    {c_r b_r Ω₁ B : ℝ} (hc_r : 0 < c_r) (hb_r : 0 < b_r) (hΩ₁ : 0 < Ω₁) (hBnn : 0 ≤ B)
    (ha8 : 8 ≤ refA ν β) (hP4 : 4 ≤ refP ν β) (ha_le_P2 : refA ν β ≤ (refP ν β) ^ 2)
    (hf1_lo : 9 / 10 * refA ν β ≤ S.eig .frame1) (hf1_hi : S.eig .frame1 ≤ 11 / 10 * refA ν β)
    (hf2_lo : 18 / 10 * refA ν β ≤ S.eig .frame2) (hf2_hi : S.eig .frame2 ≤ 22 / 10 * refA ν β)
    (hfast_lo : Ω₁ / 2 * (refP ν β) ^ 2 ≤ S.eig .fast)
    (hfast_hi : S.eig .fast ≤ 3 * Ω₁ / 2 * (refP ν β) ^ 2)
    (hframe_le : 22 / 10 * refA ν β ≤ Ω₁ / 4 * (refP ν β) ^ 2)
    (hexp_tiny : Real.exp (-(Ω₁ / 2 * (refP ν β) ^ 2 / refA ν β)) ≤
      1 / (sjCsmall Ω₁ * (refP ν β) ^ 2))
    (g : H2Space (refA ν β))
    (hKneg : ∀ t < 0, S.fieldKernelA t g =
      -(∑ i ∈ unstableModes,
        (Real.exp (S.eig i * t) : ℂ) • rieszP D.res (S.eig i : ℂ) (S.rad i) g))
    (hSjA_dom : S.artRedInv' j g ∈ (ouDomain D.ha).prod (ouDomain D.ha))
    (hlam_int : IntegrableOn (fun t : ℝ => (Real.exp (-(S.eig j * t)) : ℂ) • S.fieldKernelA t g) (Ioi 0))
    (hEq : S.artRedInv' j g =
      (∫ t in Ioi (0 : ℝ), (Real.exp (-(S.eig j * t)) : ℂ) • S.fieldKernelA t g) +
        ∑ i ∈ unstableModes.erase j,
          (((S.eig j - S.eig i : ℝ) : ℂ)⁻¹) • rieszP D.res (S.eig i : ℂ) (S.rad i) g)
    (hPint : Integrable (fun t : ℝ => Real.exp (c_r * refA ν β * |t|) * ‖S.ellCLM (S.fieldKernelA t g)‖))
    (hPbd : ∀ t : ℝ, t ≠ 0 →
      (∫ s : ℝ, Real.exp (c_r * refA ν β * |s|) * ‖S.ellCLM (S.fieldKernelA s g)‖) +
        |t| * Real.exp (b_r * refA ν β * |t|) * ‖S.ellCLM (S.fieldKernelA t g)‖ ≤ B) :
    ‖R10.pinX D.ha wPin (refP ν β) (profW' ν β) (S.artRedInv' j g)‖ ≤ (2 + 4 * sjCres Ω₁) * B := by
  have ha0 : 0 < refA ν β := D.ha
  have hj_unst : j ∈ unstableModes := by
    simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> simp [unstableModes]
  have hCres_pos : 0 < sjCres Ω₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let I_g := ∫ t in Ioi (0 : ℝ), (Real.exp (-(S.eig j * t)) : ℂ) • S.fieldKernelA t g
  have hSjA_pf := R10.pairFormDomain.of_ouDomain hSjA_dom
  have hEll_I : ‖S.ellCLM I_g‖ ≤ B := by
    have hcomm : S.ellCLM I_g =
        ∫ t in Ioi (0 : ℝ), S.ellCLM ((Real.exp (-(S.eig j * t)) : ℂ) • S.fieldKernelA t g) := by
      change (S.ellCLM.restrictScalars ℝ) (∫ t in Ioi (0 : ℝ),
        (Real.exp (-(S.eig j * t)) : ℂ) • S.fieldKernelA t g) = _
      rw [← (S.ellCLM.restrictScalars ℝ).integral_comp_comm hlam_int]; rfl
    have hint_ell : IntegrableOn (fun t : ℝ =>
        ‖S.ellCLM ((Real.exp (-(S.eig j * t)) : ℂ) • S.fieldKernelA t g)‖) (Ioi 0) :=
      ((S.ellCLM.restrictScalars ℝ).integrable_comp hlam_int).norm
    rw [hcomm]
    calc ‖∫ t in Ioi (0 : ℝ), S.ellCLM ((Real.exp (-(S.eig j * t)) : ℂ) • S.fieldKernelA t g)‖
        ≤ ∫ t in Ioi (0 : ℝ), ‖S.ellCLM ((Real.exp (-(S.eig j * t)) : ℂ) • S.fieldKernelA t g)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi (0 : ℝ), Real.exp (c_r * refA ν β * |t|) * ‖S.ellCLM (S.fieldKernelA t g)‖ := by
          refine setIntegral_mono_on hint_ell hPint.integrableOn measurableSet_Ioi fun t ht => ?_
          rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
          have hle1 : Real.exp (-(S.eig j * t)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (S.heig_pos j hj_unst).le ht.out.le))
          have hle2 : 1 ≤ Real.exp (c_r * refA ν β * |t|) :=
            Real.one_le_exp (mul_nonneg (mul_nonneg hc_r.le ha0.le) (abs_nonneg t))
          exact mul_le_mul_of_nonneg_right (hle1.trans hle2) (norm_nonneg _)
      _ ≤ B := by
          have h1 := setIntegral_le_integral (s := Ioi 0) hPint (Eventually.of_forall fun t =>
            mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
          have h2 := hPbd 1 one_ne_zero
          have h3 : 0 ≤ |(1 : ℝ)| * Real.exp (b_r * refA ν β * |1|) * ‖S.ellCLM (S.fieldKernelA 1 g)‖ :=
            mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) (norm_nonneg _)
          linarith only [h1, h2, h3]
  let aP : ModeIdx → ℂ := fun i => S.ellCLM (rieszP D.res (S.eig i : ℂ) (S.rad i) g)
  have hneg_p : ∀ t < 0,
      ‖Real.exp (S.eig .frame1 * t) • aP .frame1 +
        Real.exp (S.eig .frame2 * t) • aP .frame2 +
        Real.exp (S.eig .fast * t) • aP .fast‖ ≤ B / |t| := by
    intro t ht
    have htne : t ≠ 0 := ne_of_lt ht
    have hK_t := hKneg t ht
    have hsum_ell :
        Real.exp (S.eig .frame1 * t) • aP .frame1 +
          Real.exp (S.eig .frame2 * t) • aP .frame2 +
          Real.exp (S.eig .fast * t) • aP .fast =
        -(S.ellCLM (S.fieldKernelA t g)) := by
      rw [hK_t, map_neg, neg_neg, map_sum]
      have hunst_sum : unstableModes = {.frame1, .frame2, .fast} := rfl
      rw [hunst_sum, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      simp only [aP, map_smul, Complex.real_smul, smul_eq_mul]
      ring
    have hpt_bd := hPbd t htne
    have hint_nn : 0 ≤ ∫ s : ℝ, Real.exp (c_r * refA ν β * |s|) * ‖S.ellCLM (S.fieldKernelA s g)‖ :=
      integral_nonneg fun s => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    have hexp_ge1 : 1 ≤ Real.exp (b_r * refA ν β * |t|) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg hb_r.le ha0.le) (abs_nonneg t))
    have habs_pos : 0 < |t| := abs_pos.mpr htne
    rw [hsum_ell, norm_neg, le_div_iff₀ habs_pos]
    have hstep : ‖S.ellCLM (S.fieldKernelA t g)‖ * |t| ≤
        |t| * Real.exp (b_r * refA ν β * |t|) * ‖S.ellCLM (S.fieldKernelA t g)‖ := by
      rw [mul_comm ‖S.ellCLM (S.fieldKernelA t g)‖ |t|]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (abs_nonneg t) hexp_ge1) (norm_nonneg _)
    linarith only [hpt_bd, hint_nn, hstep]
  have hRes_p := sj_vandermonde_residue (fun z : ℂ => ‖z‖) norm_nonneg norm_add_le
    (fun r z => by rw [norm_smul, Real.norm_eq_abs])
    ha8 hP4 ha_le_P2 hΩ₁ hBnn hf1_lo hf1_hi hf2_lo hf2_hi hfast_lo hfast_hi
    hframe_le hexp_tiny hneg_p j hj
  rw [R10.pinX_eq_pinCLM S.hP_pos S.hwPin.1.continuous S.hwPin.2.1 hSjA_pf.2, hEq, map_add, map_sum]
  have hcard : (unstableModes.erase j).card = 2 := by
    simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> decide
  have hsum_le : ‖∑ i ∈ unstableModes.erase j,
      S.ellCLM ((((S.eig j - S.eig i : ℝ) : ℂ)⁻¹) • rieszP D.res (S.eig i : ℂ) (S.rad i) g)‖ ≤
      2 * sjCres Ω₁ * B := by
    calc ‖∑ i ∈ unstableModes.erase j,
          S.ellCLM ((((S.eig j - S.eig i : ℝ) : ℂ)⁻¹) • rieszP D.res (S.eig i : ℂ) (S.rad i) g)‖
        ≤ ∑ i ∈ unstableModes.erase j,
            ‖S.ellCLM ((((S.eig j - S.eig i : ℝ) : ℂ)⁻¹) • rieszP D.res (S.eig i : ℂ) (S.rad i) g)‖ :=
          norm_sum_le _ _
      _ = ∑ i ∈ unstableModes.erase j, |S.eig j - S.eig i|⁻¹ * ‖aP i‖ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ _i ∈ unstableModes.erase j, sjCres Ω₁ * B := Finset.sum_le_sum hRes_p
      _ = 2 * sjCres Ω₁ * B := by simp [hcard]; ring
  have htri := norm_add_le (S.ellCLM I_g)
    (∑ i ∈ unstableModes.erase j,
      S.ellCLM ((((S.eig j - S.eig i : ℝ) : ℂ)⁻¹) • rieszP D.res (S.eig i : ℂ) (S.rad i) g))
  have hCBnn : 0 ≤ sjCres Ω₁ * B := mul_nonneg hCres_pos.le hBnn
  have h24 : B + 2 * sjCres Ω₁ * B ≤ (2 + 4 * sjCres Ω₁) * B := by
    have heq : (2 + 4 * sjCres Ω₁) * B = 2 * B + 4 * (sjCres Ω₁ * B) := by ring
    linarith only [heq, hBnn, hCBnn]
  exact htri.trans (by linarith only [hEll_I, hsum_le, h24])

end SjModular

/-- **Delivered Theorem #44 (`uc8:Sj`, paper line 27496).**
Chains `uc8_laplace_of`, `uc8_rawobs_of` (internally), `fimiv7:spectral`, `Need.frozenallv4_five`,
`Need.frozenallv4_kernel`, and `Need.artificialv4_fullkernel`. -/
theorem uc8_Sj_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData)
    (hspec : fimiv7_spectral_statement' PF)
    (hfive : Need.frozenallv4_five PF)
    (hkern : Need.frozenallv4_kernel PF)
    (hfk : Need.artificialv4_fullkernel PF C) :
    uc8_Sj_statement' PF C := by
  intro hν1 hν2
  have hlap := uc8_laplace_of PF hspec
  have hraw := uc8_rawobs_of PF C hspec hfk hν1 hν2
  obtain ⟨βlap, hβlap_min, hlapAll⟩ := hlap
  obtain ⟨c_r, b_r, Nraw, βraw, hc_r, hb_r, _, hrawAll⟩ := hraw
  obtain ⟨Ω₁, Cf, Nfive, βfive, hΩ₁, hCf, _, hfiveAll⟩ := hfive
  obtain ⟨Nkern, βkern, _, hkernAll⟩ := hkern
  obtain ⟨βL, _, hLarge⟩ := eventually_refP_large (by linarith) hν2 C.M
  obtain ⟨βasym, hβasym⟩ := sj_asym_bounds hν1 hν2 hΩ₁ (show 1 ≤ sjCsmall Ω₁ from le_max_left _ _) Nfive
  have hCres_pos : 0 < sjCres Ω₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let N_X : PosPoly := (Nkern.add (Nfive.smulPos 4 (by norm_num))).add
    (PosPoly.const (4 * Cf / Ω₁ + 1) (by positivity))
  let N_obs : PosPoly := Nraw.smulPos (2 + 4 * sjCres Ω₁) (by positivity)
  let N : PosPoly := N_X.add N_obs
  let βstar : ℝ := max (max (max βlap βraw) (max βfive βkern)) (max βL βasym)
  have hβmin : βmin ≤ βstar := le_trans hβlap_min
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  refine ⟨N, βstar, hβmin, fun β hβ hβs => ?_⟩
  intro a P D S
  have hβlap' : βlap ≤ β :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hβs
  have hβraw' : βraw ≤ β :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hβs
  have hβfive' : βfive ≤ β :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hβs
  have hβkern' : βkern ≤ β :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hβs
  have hβL' : βL ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβs
  have hβasym' : βasym ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβs
  obtain ⟨_, hKneg, _, hLapA⟩ := hlapAll β hβ hβlap'
  obtain ⟨_, hraw_prep, hraw_burn⟩ := hrawAll β hβ hβraw'
  obtain ⟨_, _, _, _, _, hamp_gt, hf1_lo, hf1_hi, hf2_lo, hf2_hi, hfast_err, hP4_norm, hPf_norm⟩ :=
    hfiveAll β hβ hβfive'
  have hkernB := hkernAll β hβ hβkern'
  obtain ⟨ha1, hP1, hci⟩ := hLarge β hβL'
  obtain ⟨ha8, hP4, ha_le_P2, hN5_le, hframe_le, hexp_tiny⟩ := hβasym β hβasym'
  have ha0 : 0 < a := D.ha
  have hP0 : 0 < P := lt_trans zero_lt_one hP1
  have hfast_lo : Ω₁ / 2 * P ^ 2 ≤ S.eig .fast := by
    have h1 := (abs_le.mp hfast_err).1
    have h2 : Ω₁ / 2 ≤ S.eig .fast / P ^ 2 := by linarith
    have := mul_le_mul_of_nonneg_right h2 (sq_nonneg P)
    rwa [div_mul_cancel₀ _ (sq_pos_of_pos hP0).ne'] at this
  have hfast_hi : S.eig .fast ≤ 3 * Ω₁ / 2 * P ^ 2 := by
    have h1 := (abs_le.mp hfast_err).2
    have h2 : S.eig .fast / P ^ 2 ≤ 3 * Ω₁ / 2 := by linarith
    have := mul_le_mul_of_nonneg_right h2 (sq_nonneg P)
    rwa [div_mul_cancel₀ _ (sq_pos_of_pos hP0).ne'] at this
  intro j hj SjA
  have hj_unst : j ∈ unstableModes := by
    simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> simp [unstableModes]
  obtain ⟨hSjA_lim, hSjA_Q, hSjA_dom, hSjA_formula⟩ :=
    sj_limit_and_formula S hj hamp_gt hLapA (fun g => (hkernB g).1)
  have hSjX : ‖SjA‖ ≤ N.eval a := by
    refine ContinuousLinearMap.opNorm_le_bound _ (N.eval_nonneg ha0.le) fun g => ?_
    obtain ⟨hlam_int, hEq⟩ := hSjA_formula g
    change ‖S.artRedInv' j g‖ ≤ _
    rw [hEq]
    have hint_bd : ‖∫ t in Ioi (0 : ℝ), (Real.exp (-(S.eig j * t)) : ℂ) • S.fieldKernelA t g‖ ≤
        Nkern.eval a * ‖g‖ := by
      calc ‖∫ t in Ioi (0 : ℝ), (Real.exp (-(S.eig j * t)) : ℂ) • S.fieldKernelA t g‖
          ≤ ∫ t in Ioi (0 : ℝ), ‖(Real.exp (-(S.eig j * t)) : ℂ) • S.fieldKernelA t g‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ t in Ioi (0 : ℝ), ‖S.fieldKernelA t g‖ := by
            refine setIntegral_mono_on hlam_int.norm (hkernB g).1 measurableSet_Ioi fun t ht => ?_
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
            have hle : Real.exp (-(S.eig j * t)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (S.heig_pos j hj_unst).le ht.out.le))
            exact mul_le_of_le_one_left (norm_nonneg _) hle
        _ ≤ Nkern.eval a * ‖g‖ := (hkernB g).2
    have hsum_bd : ‖∑ i ∈ unstableModes.erase j,
        (((S.eig j - S.eig i : ℝ) : ℂ)⁻¹) • rieszP D.res (S.eig i : ℂ) (S.rad i) g‖ ≤
        (4 * Nfive.eval a + 4 * Cf / Ω₁) * ‖g‖ := by
      have hterm : ∀ i ∈ unstableModes.erase j,
          ‖(((S.eig j - S.eig i : ℝ) : ℂ)⁻¹) • rieszP D.res (S.eig i : ℂ) (S.rad i) g‖ ≤
            (if i = .fast then 4 * Cf / Ω₁ else 2 * Nfive.eval a) * ‖g‖ := by
        intro i hi
        have hij : i ≠ j := Finset.ne_of_mem_erase hi
        have hi_unst : i ∈ unstableModes := Finset.mem_of_mem_erase hi
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
        have hPg := (rieszP D.res (S.eig i : ℂ) (S.rad i)).le_opNorm g
        split_ifs with hif
        · subst hif
          have hj_hi : S.eig j ≤ 22 / 10 * a := by
            simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl <;> linarith
          have hsep : Ω₁ / 4 * P ^ 2 ≤ |S.eig j - S.eig .fast| := by
            rw [abs_of_neg (by linarith)]; linarith
          have hinv : |S.eig j - S.eig .fast|⁻¹ ≤ 4 / Ω₁ := by
            have h1P : (1 : ℝ) ≤ P ^ 2 := by nlinarith
            have h1 : Ω₁ / 4 ≤ |S.eig j - S.eig .fast| :=
              (le_mul_of_one_le_right (by positivity : 0 ≤ Ω₁ / 4) h1P).trans hsep
            have h2 := inv_anti₀ (by positivity : 0 < Ω₁ / 4) h1
            rwa [show (Ω₁ / 4)⁻¹ = 4 / Ω₁ by ring] at h2
          calc |S.eig j - S.eig .fast|⁻¹ * ‖rieszP D.res (S.eig .fast : ℂ) (S.rad .fast) g‖
              ≤ (4 / Ω₁) * (Cf * ‖g‖) :=
                mul_le_mul hinv (hPg.trans (mul_le_mul_of_nonneg_right hPf_norm (norm_nonneg g)))
                  (norm_nonneg _) (by positivity)
            _ = (4 * Cf / Ω₁) * ‖g‖ := by ring
        · have hi_fr : i ∈ frameModes := by
            simp only [unstableModes, Finset.mem_insert, Finset.mem_singleton] at hi_unst
            rcases hi_unst with rfl | rfl | rfl
            · simp [frameModes]
            · simp [frameModes]
            · exact absurd rfl hif
          have hsep : 7 / 10 * a ≤ |S.eig j - S.eig i| := by
            simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj hi_fr
            rcases hj with rfl | rfl <;> rcases hi_fr with rfl | rfl
            · exact absurd rfl hij
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
            · exact absurd rfl hij
          have hinv : |S.eig j - S.eig i|⁻¹ ≤ 2 := by
            have h2 := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (show (1 / 2 : ℝ) ≤ |S.eig j - S.eig i| by linarith)
            rwa [show ((1 / 2 : ℝ))⁻¹ = 2 by norm_num] at h2
          have hPi : ‖rieszP D.res (S.eig i : ℂ) (S.rad i)‖ ≤ Nfive.eval a := by
            simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hi_fr
            rcases hi_fr with rfl | rfl <;>
              linarith [norm_nonneg (rieszP D.res (S.eig .weak : ℂ) (S.rad .weak)),
                norm_nonneg (rieszP D.res (S.eig .amp : ℂ) (S.rad .amp)),
                norm_nonneg (rieszP D.res (S.eig .frame1 : ℂ) (S.rad .frame1)),
                norm_nonneg (rieszP D.res (S.eig .frame2 : ℂ) (S.rad .frame2))]
          calc |S.eig j - S.eig i|⁻¹ * ‖rieszP D.res (S.eig i : ℂ) (S.rad i) g‖
              ≤ 2 * (Nfive.eval a * ‖g‖) :=
                mul_le_mul hinv (hPg.trans (mul_le_mul_of_nonneg_right hPi (norm_nonneg g)))
                  (norm_nonneg _) (by norm_num)
            _ = (2 * Nfive.eval a) * ‖g‖ := by ring
      calc ‖∑ i ∈ unstableModes.erase j,
              (((S.eig j - S.eig i : ℝ) : ℂ)⁻¹) • rieszP D.res (S.eig i : ℂ) (S.rad i) g‖
          ≤ ∑ i ∈ unstableModes.erase j,
              ‖(((S.eig j - S.eig i : ℝ) : ℂ)⁻¹) • rieszP D.res (S.eig i : ℂ) (S.rad i) g‖ :=
            norm_sum_le _ _
        _ ≤ ∑ i ∈ unstableModes.erase j,
              (if i = .fast then 4 * Cf / Ω₁ else 2 * Nfive.eval a) * ‖g‖ :=
            Finset.sum_le_sum hterm
        _ ≤ (4 * Nfive.eval a + 4 * Cf / Ω₁) * ‖g‖ := by
            simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl
            · have : unstableModes.erase .frame1 = {.frame2, .fast} := by decide
              rw [this, Finset.sum_pair (by decide)]
              simp only [show ModeIdx.frame2 ≠ ModeIdx.fast by decide, ↓reduceIte]
              have hnn := mul_nonneg (Nfive.eval_nonneg ha0.le) (norm_nonneg g)
              linarith only [hnn]
            · have : unstableModes.erase .frame2 = {.frame1, .fast} := by decide
              rw [this, Finset.sum_pair (by decide)]
              simp only [show ModeIdx.frame1 ≠ ModeIdx.fast by decide, ↓reduceIte]
              have hnn := mul_nonneg (Nfive.eval_nonneg ha0.le) (norm_nonneg g)
              linarith only [hnn]
    have hNX_le : Nkern.eval a + (4 * Nfive.eval a + 4 * Cf / Ω₁) ≤ N.eval a := by
      have h1 : N.eval a = N_X.eval a + N_obs.eval a := PosPoly.eval_add _ _ a
      have h2 : N_X.eval a = Nkern.eval a + 4 * Nfive.eval a + (4 * Cf / Ω₁ + 1) := by
        simp [N_X, PosPoly.eval_add, PosPoly.eval_smulPos, PosPoly.eval_const]
      linarith [N_obs.eval_nonneg ha0.le]
    calc ‖(∫ t in Ioi (0 : ℝ), (Real.exp (-(S.eig j * t)) : ℂ) • S.fieldKernelA t g) +
            ∑ i ∈ unstableModes.erase j,
              (((S.eig j - S.eig i : ℝ) : ℂ)⁻¹) • rieszP D.res (S.eig i : ℂ) (S.rad i) g‖
        ≤ ‖∫ t in Ioi (0 : ℝ), (Real.exp (-(S.eig j * t)) : ℂ) • S.fieldKernelA t g‖ +
          ‖∑ i ∈ unstableModes.erase j,
            (((S.eig j - S.eig i : ℝ) : ℂ)⁻¹) • rieszP D.res (S.eig i : ℂ) (S.rad i) g‖ :=
          norm_add_le _ _
      _ ≤ (Nkern.eval a + (4 * Nfive.eval a + 4 * Cf / Ω₁)) * ‖g‖ := by linarith
      _ ≤ N.eval a * ‖g‖ := mul_le_mul_of_nonneg_right hNX_le (norm_nonneg g)
  have hNobs_le_N : N_obs.eval a ≤ N.eval a := by
    rw [PosPoly.eval_add]; linarith [N_X.eval_nonneg ha0.le]
  have hNobs_eq : N_obs.eval a = (2 + 4 * sjCres Ω₁) * Nraw.eval a := by
    simp [N_obs, PosPoly.eval_smulPos]
  refine ⟨hSjA_lim, hSjA_Q, hSjX, ?_, ?_⟩
  · intro g gu gv h1 h2 hfin
    obtain ⟨hKint, hKbd⟩ := hraw_prep g gu gv h1 h2 hfin
    have hBnn : 0 ≤ Nraw.eval a / P * prepFnNorm a P C.H C.Jsp C.Kout gu gv := by
      have hbd1 := hKbd 1 one_ne_zero
      dsimp only at hbd1
      have h1nn : 0 ≤ ∫ s : ℝ, Real.exp (c_r * a * |s|) *
          (R10.y0Norm D.ha D.prof P C.M
              (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (S.fieldKernelA s g)) +
            ‖R10.pinX D.ha wPin P (profW' ν β) (S.fieldKernelA s g)‖) :=
        integral_nonneg fun s => mul_nonneg (Real.exp_pos _).le
          (add_nonneg (R10.y0Norm_nonneg _ _ _ _ _) (norm_nonneg _))
      have h2nn : 0 ≤ |(1 : ℝ)| * Real.exp (b_r * a * |1|) *
          (R10.y0Norm D.ha D.prof P C.M
              (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (S.fieldKernelA 1 g)) +
            ‖R10.pinX D.ha wPin P (profW' ν β) (S.fieldKernelA 1 g)‖) :=
        mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
          (add_nonneg (R10.y0Norm_nonneg _ _ _ _ _) (norm_nonneg _))
      exact le_trans (add_nonneg h1nn h2nn) hbd1
    have hng_nn : 0 ≤ prepFnNorm a P C.H C.Jsp C.Kout gu gv := by
      have hfac : 0 < Nraw.eval a / P := div_pos (Nraw.eval_pos ha0.le) hP0
      by_contra hneg; push Not at hneg
      have := mul_neg_of_pos_of_neg hfac hneg
      linarith only [hBnn, this]
    obtain ⟨hlam_int, hEq⟩ := hSjA_formula g
    have hobs := sj_obs_bound_of_kobs S C hj hc_r hb_r hΩ₁ hBnn ha8 hP4 ha_le_P2 hci
      hf1_lo hf1_hi hf2_lo hf2_hi hfast_lo hfast_hi hframe_le hexp_tiny g
      (fun t ht => hKneg t ht g) (hSjA_dom g) hlam_int hEq hKint hKbd
    refine hobs.trans ?_
    have heq : (2 + 4 * sjCres Ω₁) * (Nraw.eval a / P * prepFnNorm a P C.H C.Jsp C.Kout gu gv) =
        N_obs.eval a / P * prepFnNorm a P C.H C.Jsp C.Kout gu gv := by
      rw [hNobs_eq]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hNobs_le_N hP0.le) hng_nn
  · intro h
    obtain ⟨hKint, hKbd, hPint, hPbd⟩ := hraw_burn h
    have hB1nn : 0 ≤ Nraw.eval a * ‖h‖ := mul_nonneg (Nraw.eval_nonneg ha0.le) (norm_nonneg h)
    have hB2nn : 0 ≤ Nraw.eval a / P * ‖h‖ :=
      mul_nonneg (div_nonneg (Nraw.eval_nonneg ha0.le) hP0.le) (norm_nonneg h)
    obtain ⟨hlam_int, hEq⟩ := hSjA_formula (R10.burnSource ν D.prof h)
    constructor
    · have h1 := sj_obs_bound_of_kobs S C hj hc_r hb_r hΩ₁ hB1nn ha8 hP4 ha_le_P2 hci
        hf1_lo hf1_hi hf2_lo hf2_hi hfast_lo hfast_hi hframe_le hexp_tiny (R10.burnSource ν D.prof h)
        (fun t ht => hKneg t ht _) (hSjA_dom _) hlam_int hEq hKint hKbd
      have h2 : R10.y0Norm D.ha D.prof P C.M
          (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a)
            (SjA (R10.burnSource ν D.prof h))) ≤ (2 + 4 * sjCres Ω₁) * (Nraw.eval a * ‖h‖) := by
        linarith only [h1, norm_nonneg (R10.pinX D.ha wPin P (profW' ν β) (SjA (R10.burnSource ν D.prof h)))]
      refine h2.trans ?_
      rw [← mul_assoc, ← hNobs_eq]
      exact mul_le_mul_of_nonneg_right hNobs_le_N (norm_nonneg h)
    · have h1 := sj_pin_bound_of_pin S hj hc_r hb_r hΩ₁ hB2nn ha8 hP4 ha_le_P2
        hf1_lo hf1_hi hf2_lo hf2_hi hfast_lo hfast_hi hframe_le hexp_tiny (R10.burnSource ν D.prof h)
        (fun t ht => hKneg t ht _) (hSjA_dom _) hlam_int hEq hPint hPbd
      refine h1.trans ?_
      have heq : (2 + 4 * sjCres Ω₁) * (Nraw.eval a / P * ‖h‖) = N_obs.eval a / P * ‖h‖ := by
        rw [hNobs_eq]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hNobs_le_N hP0.le) (norm_nonneg h)

end ThermoBlowup.Dyn.VIIB

