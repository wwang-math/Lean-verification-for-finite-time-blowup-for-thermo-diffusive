/-
Copyright (c) 2026. All rights reserved.

# Round 11 Track A, File 3: Actual ↔ Canon Bridges, Central Modes, and Coarse Ordinary Bands
(`ordinarykernelv4:bands`)

Provides:
1. Clean bridges identifying `Canon.*` and `Actual.*` on the constructed family (`Canon.L = Actual.lin`,
   `Canon.res = Actual.res`, `Canon.rieszC = Actual.PiCen = ψ_s ⊗ φ_s + ψ_amp ⊗ φ_amp`,
   `Canon.pin = Actual.pinY0 ∘ toY0`), plus the `X²`-norm bound `‖Actual.Fa‖ ≤ C * P`.
2. **`family_central_modes_package`**: complete uniform-constant bounds for the canonical central
   modes `(Canon.phiS, Canon.psiS)` and `(Canon.phiA, Canon.psiA)`, including `PiCen = ∑ i, ψ_i ⊗ φ_i`,
   `‖φ_i‖_{X²} ≤ N`, `‖ψ_i‖ ≤ N`, `‖ψ_i ∘ embG‖ ≤ N / √P`, `‖ψ_i ∘ burnOp‖ ≤ N / P`,
   and the `centralpinv4` split `φ_{i,Y} = χ_{i,Y} + c_i F_{a,Y}` with `‖c_i‖ ≤ N / P`, `‖χ_{i,Y}‖ ≤ N / P`.
3. **`family_ordinary_obs_package`**: uniform-constant strip observation package combining
   `family_strip_ambient_burning`, `Uobs_PiCenY0_strip`, `Wave2.ordinarykernelv4_trace` (extended
   by continuity across the two removable central poles), `highv4_inverse_family`, and `Fa_family`.
4. **`ordinarykernelv4_bands_actual`** (Lemma `ordinarykernelv4:bands`, paper line 19075):
   unconditional constructed-family headline theorem with genuinely uniform constants (`b = 1 / 1024`,
   `C_* = 7200`, `C_band : ℕ → ℝ` outside `∀ β ≥ β₀, ∀ ϖ`), instantiated on `Actual.WM`, `Actual.kM`,
   `Actual.vM`, `Actual.pinM`, and `Actual.Mord`.
-/
import ThermoBlowup.ActualK0
import ThermoBlowup.ActualK1
import ThermoBlowup.ActualK2
import ThermoBlowup.Canon1
import ThermoBlowup.Canon2
import ThermoBlowup.Canon2b
import ThermoBlowup.Canon3
import ThermoBlowup.Wave2_K5
import ThermoBlowup.HighInverseFamily
import ThermoBlowup.FaFamily
import ThermoBlowup.DFaFamily
import ThermoBlowup.ActualW12
import ThermoBlowup.ActualB29
import ThermoBlowup.CentralSp12a

open MeasureTheory Set Filter Topology Complex Metric Real
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup.Actual

open ThermoBlowup ThermoBlowup.SpecChain ThermoBlowup.BurnRows ThermoBlowup.R10
open ThermoBlowup.Wave2 ThermoBlowup.Canon

/-! ### Section 1: Bridges Between `Actual.*` and `Canon.*`, `‖Fa‖_{X²}`, and Central Modes -/

section CanonBridge

/-- `Actual.prof` and `Canon.prof` have identical `E`, `F`, `μ` whenever `Canon.prof` is canonical. -/
lemma actual_prof_eq_canon_prof {K K' : ℝ → ℝ → ℝ} {ν β : ℝ}
    (hc : IsCanonProf K K' ν β (Canon.prof K K' ν β)) :
    (prof K K' ν β).E = (Canon.prof K K' ν β).E ∧
    (prof K K' ν β).μ = (Canon.prof K K' ν β).μ ∧
    ∀ x, (prof K K' ν β).F x = (Canon.prof K K' ν β).F x := by
  have hspec := prof_spec (K := K) (K' := K') (ν := ν) (β := β)
    ⟨Canon.prof K K' ν β, hc.1, hc.2.1, fun x => congrFun hc.2.2 x⟩
  exact ⟨hspec.1.trans hc.1.symm, hspec.2.1.trans hc.2.1.symm,
    fun x => (hspec.2.2 x).trans (congrFun hc.2.2 x).symm⟩

/-- `Actual.lin` equals `Canon.L`. -/
lemma actual_lin_eq_canon_L {K K' : ℝ → ℝ → ℝ} {ν β : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (ha : 0 < famA K K' ν β)
    (hc : IsCanonProf K K' ν β (Canon.prof K K' ν β)) :
    lin K K' ν β ha hν1 hν2 = Canon.L K K' ν β hν1 hν2 ha := by
  have hspec := prof_spec (K := K) (K' := K') (ν := ν) (β := β)
    ⟨Canon.prof K K' ν β, hc.1, hc.2.1, fun x => congrFun hc.2.2 x⟩
  exact Canon.coupledLin_eq_canonL hν1 hν2 ha hspec.1 hspec.2.1 hspec.2.2

/-- `Actual.res` equals `Canon.res` on `nonEig (Canon.L ...)`. -/
lemma actual_res_eq_canon_res {K K' : ℝ → ℝ → ℝ} {ν β : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (ha : 0 < famA K K' ν β)
    (hc : IsCanonProf K K' ν β (Canon.prof K K' ν β)) :
    nonEig (lin K K' ν β ha hν1 hν2) = nonEig (Canon.L K K' ν β hν1 hν2 ha) ∧
    ∀ z ∈ nonEig (Canon.L K K' ν β hν1 hν2 ha),
      res K K' ν β z = Canon.res K K' ν β hν1 hν2 ha z := by
  have hL := actual_lin_eq_canon_L hν1 hν2 ha hc
  have hNE : nonEig (lin K K' ν β ha hν1 hν2) = nonEig (Canon.L K K' ν β hν1 hν2 ha) :=
    congrArg nonEig hL
  refine ⟨hNE, fun z hz => ?_⟩
  have hres_canon := Canon.res_isResolventOn (K := K) (K' := K') hν1 hν2 ha
  have hres_act := (res_spec K K' ν β ha hν1 hν2).1
  rw [hL] at hres_act
  exact isResolventOn_unique hres_act hres_canon hz

/-- `Actual.PiCen` equals `Canon.rieszC`. -/
lemma actual_PiCen_eq_canon_rieszC {K K' : ℝ → ℝ → ℝ} {ν β : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (ha : 0 < famA K K' ν β)
    (hc : IsCanonProf K K' ν β (Canon.prof K K' ν β))
    (hS : sphere (0 : ℂ) (1 / 32 * famA K K' ν β) ⊆ nonEig (Canon.L K K' ν β hν1 hν2 ha)) :
    PiCen K K' ν β = Canon.rieszC K K' ν β hν1 hν2 ha := by
  obtain ⟨_, hReq⟩ := actual_res_eq_canon_res hν1 hν2 ha hc
  have hr : famA K K' ν β / 32 = 1 / 32 * famA K K' ν β := by ring
  unfold PiCen Canon.rieszC rieszP cInt
  rw [hr]
  refine congrArg (((2 * π * I : ℂ)⁻¹) • ·) (circleIntegral.integral_congr (by positivity) fun z hz => ?_)
  exact congrArg ((1 : ℂ) • ·) (hReq z (hS hz))

/-- Any eigenrow `ψ` of `L` with eigenvalue `lam` strictly inside `ball c r` satisfies
`ψ (rieszP R c r g) = ψ g`. -/
lemma eigenrow_rieszP_apply {a : ℝ} {ha : 0 < a} {L : (ouDomain ha).prod (ouDomain ha) →ₗ[ℂ] X2Space a}
    {R : ℂ → X2Space a →L[ℂ] X2Space a}
    (HR : IsResolventOn L (nonEig L) R) (hRd : DifferentiableOn ℂ R (nonEig L))
    {c : ℂ} {r : ℝ} (hr : 0 < r) (hSph : sphere c r ⊆ nonEig L)
    {ψ : X2Space a →L[ℂ] ℂ} {lam : ℂ}
    (hψe : ∀ U : (ouDomain ha).prod (ouDomain ha), ψ (L U) = lam * ψ U.1)
    (hlam : dist lam c < r) (g : X2Space a) :
    ψ (rieszP R c r g) = ψ g := by
  have hval : ∀ z ∈ sphere c r, ψ (R z g) = (z - lam)⁻¹ * ψ g := fun z hz => by
    have hzU : z ∈ nonEig L := hSph hz
    have hne : z - lam ≠ 0 := by
      intro h0
      have hzl : z = lam := sub_eq_zero.mp h0
      rw [hzl, mem_sphere] at hz; linarith
    let U : (ouDomain ha).prod (ouDomain ha) := ⟨R z g, HR.mem z hzU g⟩
    have hL : z • U.1 - L U = g := HR.right z hzU g
    have hψg : ψ g = (z - lam) * ψ U.1 := by
      rw [← hL, map_sub, map_smul, hψe U, smul_eq_mul]; ring
    show ψ U.1 = (z - lam)⁻¹ * ψ g
    rw [hψg, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  have hcont : ContinuousOn (fun z => R z g) (sphere c r) :=
    (hRd.continuousOn.mono hSph).clm_apply continuousOn_const
  have hint : CircleIntegrable (fun z => R z g) c r := hcont.circleIntegrable hr.le
  have happly : rieszP R c r g = ((2 * π * I : ℂ)⁻¹) • ∮ z in C(c, r), R z g := by
    unfold rieszP
    rw [FunLike.coe_smul, Pi.smul_apply]
    congr 1
    rw [cInt_apply (cInt_integrable hr.le (hRd.continuousOn.mono hSph) continuousOn_const) g]
    simp only [one_smul]
  rw [happly, map_smul, ← clm_circleIntegral ψ hint, circleIntegral.integral_congr hr.le hval]
  have hconst : (∮ z in C(c, r), (z - lam)⁻¹ * ψ g) = (∮ z in C(c, r), (z - lam)⁻¹) * ψ g := by
    simp_rw [mul_comm _ (ψ g)]
    exact circleIntegral.integral_const_mul (ψ g) (fun z => (z - lam)⁻¹) c r
  rw [hconst, circleIntegral.integral_sub_inv_of_mem_ball (mem_ball.mpr hlam), smul_eq_mul]
  have h2piI : (2 * π * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  rw [← mul_assoc, inv_mul_cancel₀ h2piI, one_mul]

/-- Any eigenvector `φ` of `L` with eigenvalue `lam` strictly inside `ball c r` satisfies
`rieszP R c r φ = φ`. -/
lemma eigenvec_rieszP_apply {a : ℝ} {ha : 0 < a} {L : (ouDomain ha).prod (ouDomain ha) →ₗ[ℂ] X2Space a}
    {R : ℂ → X2Space a →L[ℂ] X2Space a}
    (HR : IsResolventOn L (nonEig L) R) (hRd : DifferentiableOn ℂ R (nonEig L))
    {c : ℂ} {r : ℝ} (hr : 0 < r) (hSph : sphere c r ⊆ nonEig L)
    {φ : (ouDomain ha).prod (ouDomain ha)} {lam : ℂ}
    (hφe : L φ = lam • φ.1) (hlam : dist lam c < r) :
    rieszP R c r φ.1 = φ.1 := by
  have hval : ∀ z ∈ sphere c r, R z φ.1 = (z - lam)⁻¹ • φ.1 := fun z hz => by
    have hzU : z ∈ nonEig L := hSph hz
    have hne : z - lam ≠ 0 := fun h0 => by
      have hzl : z = lam := sub_eq_zero.mp h0
      rw [hzl, mem_sphere] at hz; linarith
    have hL : z • φ.1 - L φ = (z - lam) • φ.1 := by
      rw [hφe, sub_smul]
    have hleft := HR.left z hzU φ
    rw [hL, map_smul] at hleft
    have := congrArg ((z - lam)⁻¹ • ·) hleft
    rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this
  have happly : rieszP R c r φ.1 = ((2 * π * I : ℂ)⁻¹) • ∮ z in C(c, r), R z φ.1 := by
    unfold rieszP
    rw [FunLike.coe_smul, Pi.smul_apply]
    congr 1
    rw [cInt_apply (cInt_integrable hr.le (hRd.continuousOn.mono hSph) continuousOn_const) φ.1]
    simp only [one_smul]
  rw [happly, circleIntegral.integral_congr hr.le hval]
  have hsmul : (∮ z in C(c, r), (z - lam)⁻¹ • φ.1) =
      (∮ z in C(c, r), (z - lam)⁻¹) • φ.1 := by
    unfold circleIntegral
    simp [smul_smul]
  rw [hsmul, circleIntegral.integral_sub_inv_of_mem_ball (mem_ball.mpr hlam), smul_smul]
  have h2piI : (2 * π * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  rw [inv_mul_cancel₀ h2piI, one_smul]

/-- **Spectral expansion of `Actual.PiCen`**: when `range (Canon.rieszC)` has `finrank = 2` and
`(φS, ψS), (φA, ψA)` are biorthogonal eigenpairs strictly inside `ball 0 (a / 32)`, then
`Actual.PiCen g = ψS g • φS + ψA g • φA` for every `g : X2Space a`. -/
lemma actual_PiCen_eq_sum_modes {K K' : ℝ → ℝ → ℝ} {ν β : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (ha : 0 < famA K K' ν β)
    (hc : IsCanonProf K K' ν β (Canon.prof K K' ν β))
    (hS0 : sphere (0 : ℂ) (1 / 32 * famA K K' ν β) ⊆ nonEig (Canon.L K K' ν β hν1 hν2 ha))
    (hrk2 : Module.finrank ℂ (LinearMap.range
      (Canon.rieszC K K' ν β hν1 hν2 ha).toLinearMap) = 2)
    (hlamS : ‖(Canon.lamS K K' ν β : ℂ)‖ < 1 / 32 * famA K K' ν β)
    (hlamA : ‖(Canon.lamA K K' ν β : ℂ)‖ < 1 / 32 * famA K K' ν β)
    (hφSe : Canon.L K K' ν β hν1 hν2 ha (Canon.phiS K K' ν β hν1 hν2 ha) =
      (Canon.lamS K K' ν β : ℂ) • (Canon.phiS K K' ν β hν1 hν2 ha).1)
    (hφAe : Canon.L K K' ν β hν1 hν2 ha (Canon.phiA K K' ν β hν1 hν2 ha) =
      (Canon.lamA K K' ν β : ℂ) • (Canon.phiA K K' ν β hν1 hν2 ha).1)
    (hψS1 : Canon.psiS K K' ν β hν1 hν2 ha (Canon.phiS K K' ν β hν1 hν2 ha).1 = 1)
    (hψS0 : Canon.psiS K K' ν β hν1 hν2 ha (Canon.phiA K K' ν β hν1 hν2 ha).1 = 0)
    (hψA0 : Canon.psiA K K' ν β hν1 hν2 ha (Canon.phiS K K' ν β hν1 hν2 ha).1 = 0)
    (hψA1 : Canon.psiA K K' ν β hν1 hν2 ha (Canon.phiA K K' ν β hν1 hν2 ha).1 = 1)
    (hψSe : ∀ U : (ouDomain ha).prod (ouDomain ha),
      Canon.psiS K K' ν β hν1 hν2 ha (Canon.L K K' ν β hν1 hν2 ha U) =
        (Canon.lamS K K' ν β : ℂ) * Canon.psiS K K' ν β hν1 hν2 ha U.1)
    (hψAe : ∀ U : (ouDomain ha).prod (ouDomain ha),
      Canon.psiA K K' ν β hν1 hν2 ha (Canon.L K K' ν β hν1 hν2 ha U) =
        (Canon.lamA K K' ν β : ℂ) * Canon.psiA K K' ν β hν1 hν2 ha U.1)
    (g : X2Space (famA K K' ν β)) :
    PiCen K K' ν β g =
      Canon.psiS K K' ν β hν1 hν2 ha g • (Canon.phiS K K' ν β hν1 hν2 ha).1 +
      Canon.psiA K K' ν β hν1 hν2 ha g • (Canon.phiA K K' ν β hν1 hν2 ha).1 := by
  rw [actual_PiCen_eq_canon_rieszC hν1 hν2 ha hc hS0]
  let a := famA K K' ν β
  let PC : X2Space a →L[ℂ] X2Space a := Canon.rieszC K K' ν β hν1 hν2 ha
  let φS : X2Space a := (Canon.phiS K K' ν β hν1 hν2 ha).1
  let φA : X2Space a := (Canon.phiA K K' ν β hν1 hν2 ha).1
  let ψS : X2Space a →L[ℂ] ℂ := Canon.psiS K K' ν β hν1 hν2 ha
  let ψA : X2Space a →L[ℂ] ℂ := Canon.psiA K K' ν β hν1 hν2 ha
  have HR := Canon.res_isResolventOn (K := K) (K' := K') hν1 hν2 ha
  have hRd := Canon.res_differentiableOn (K := K) (K' := K') hν1 hν2 ha
  have hr : 0 < 1 / 32 * a := by positivity
  have hS_in : PC φS = φS :=
    eigenvec_rieszP_apply HR hRd hr hS0 hφSe (by simpa [dist_zero_right] using hlamS)
  have hA_in : PC φA = φA :=
    eigenvec_rieszP_apply HR hRd hr hS0 hφAe (by simpa [dist_zero_right] using hlamA)
  have hψS_P : ψS (PC g) = ψS g :=
    eigenrow_rieszP_apply HR hRd hr hS0 hψSe (by simpa [dist_zero_right] using hlamS) g
  have hψA_P : ψA (PC g) = ψA g :=
    eigenrow_rieszP_apply HR hRd hr hS0 hψAe (by simpa [dist_zero_right] using hlamA) g
  let V : Submodule ℂ (X2Space a) := LinearMap.range PC.toLinearMap
  have hrkV : Module.finrank ℂ V = 2 := hrk2
  have : FiniteDimensional ℂ V := Module.finite_of_finrank_pos (by rw [hrkV]; norm_num)
  let v : Fin 2 → V := ![⟨φS, ⟨φS, hS_in⟩⟩, ⟨φA, ⟨φA, hA_in⟩⟩]
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hval : c 0 • φS + c 1 • φA = 0 := by
      have h1 := congrArg Subtype.val hc
      simpa [Fin.sum_univ_two, v] using h1
    fin_cases i
    · have h0 := congrArg ψS hval
      rw [map_add, map_smul, map_smul, map_zero, smul_eq_mul, smul_eq_mul,
        show ψS φS = 1 from hψS1, show ψS φA = 0 from hψS0] at h0
      simpa using h0
    · have h0 := congrArg ψA hval
      rw [map_add, map_smul, map_smul, map_zero, smul_eq_mul, smul_eq_mul,
        show ψA φS = 0 from hψA0, show ψA φA = 1 from hψA1] at h0
      simpa using h0
  have hspan : Submodule.span ℂ (Set.range v) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hli, Fintype.card_fin, hrkV]
  let b : Module.Basis (Fin 2) ℂ V := Module.Basis.mk hli hspan.ge
  have hsum : b.repr ⟨PC g, ⟨g, rfl⟩⟩ 0 • φS + b.repr ⟨PC g, ⟨g, rfl⟩⟩ 1 • φA = PC g := by
    have h1 := congrArg Subtype.val (b.sum_repr ⟨PC g, ⟨g, rfl⟩⟩)
    simpa [Fin.sum_univ_two, b, v] using h1
  have hc0 : b.repr ⟨PC g, ⟨g, rfl⟩⟩ 0 = ψS g := by
    have h1 := congrArg ψS hsum
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hψS_P,
      show ψS φS = 1 from hψS1, show ψS φA = 0 from hψS0] at h1
    simpa using h1
  have hc1 : b.repr ⟨PC g, ⟨g, rfl⟩⟩ 1 = ψA g := by
    have h1 := congrArg ψA hsum
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hψA_P,
      show ψA φS = 0 from hψA0, show ψA φA = 1 from hψA1] at h1
    simpa using h1
  show PC g = ψS g • φS + ψA g • φA
  rw [← hsum, hc0, hc1]

/-- `X²`-norm bound `‖Actual.Fa K K' ν β‖ ≤ C * P` from `Fa_family` and `DFa_family`. -/
lemma norm_Fa_le_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ‖Fa K K' ν β‖ ≤ C * famP K K' ν β := by
  obtain ⟨C, hC0, β₁, hFa_fam⟩ := Fa_family hF
  obtain ⟨_, _, β₂, hDFa_fam⟩ := DFa_family hF
  obtain ⟨β_Z, hZ⟩ := mZero_spec hF
  obtain ⟨β_R, hR⟩ := rel_facts hF
  refine ⟨C, hC0, max (max β₁ β₂) (max β_Z β_R), fun β hβ ν hν => ?_⟩
  have hβ₁ : β₁ ≤ β := (le_max_left _ _).trans ((le_max_left _ _).trans hβ)
  have hβ₂ : β₂ ≤ β := (le_max_right _ _).trans ((le_max_left _ _).trans hβ)
  have hβZ : β_Z ≤ β := (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
  have hβR : β_R ≤ β := (le_max_right _ _).trans ((le_max_right _ _).trans hβ)
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν hν
  obtain ⟨F, -⟩ := hR β hβR ν hν _ hy hy0
  obtain ⟨hpt, hint, hbd⟩ := hFa_fam β hβ₁ ν hν
  obtain ⟨hDFa_int, _⟩ := hDFa_fam β hβ₂ ν hν
  let y := mZero K K' β ν
  let a := famA K K' ν β
  let P := famP K K' ν β
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) F.ha
  have hP0 : 0 < P := F.Pb_pos
  obtain ⟨hFa_dom, hFa_rep1, hFa_rep2⟩ := refCol_pairFormDomain F hpt hDFa_int
  have hou_gw : ∀ x, ouW a x = gw a x := fun x => by unfold ouW gw; congr 1; ring
  have hnorm_comp : ∀ (u : XSpace a) (hu : u ∈ formDomain ha) (g : ℝ → ℝ),
      (∀ x ≥ 0, ouRep ha u x = (g x : ℂ)) →
      (∀ x ∈ Ioi (0 : ℝ), g x ^ 2 ≤
        (x * asmF' K K' β ν y x) ^ 2 + (x * asmW' K K' β ν y x + 2) ^ 2) →
      ‖u‖ ≤ C * P := by
    intro u hu g hrep hgle
    have hsq : ‖u‖ ^ 2 = ∫ x in Ioi (0 : ℝ), g x ^ 2 * gw a x := by
      rw [norm_sq_eq_integral_ouRep ha hu, integral_ouMeasure]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [smul_eq_mul, hou_gw, mul_comm, hrep x (le_of_lt hx), Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
    have hu_int : IntegrableOn (fun x => g x ^ 2 * gw a x) (Ioi (0 : ℝ)) volume := by
      have hm : Integrable (fun x => ‖(u : ℝ → ℂ) x‖ ^ 2) (ouMeasure a) :=
        (Lp.memLp u).integrable_norm_pow (by norm_num)
      have hm' : Integrable (fun x => ‖ouRep ha u x‖ ^ 2) (ouMeasure a) :=
        hm.congr (by filter_upwards [(ouRep_spec ha hu).2.1] with x hx; rw [hx])
      have hm'' : IntegrableOn (fun x => ‖ouRep ha u x‖ ^ 2 *
          (ENNReal.ofReal (ouW a x)).toReal) (Ioi (0 : ℝ)) volume := by
        unfold ouMeasure at hm'
        exact (integrable_withDensity_iff (measurable_ouDensity _)
          (ae_of_all _ fun x => ENNReal.ofReal_lt_top)).mp hm'
      refine hm''.congr_fun (fun x hx => ?_) measurableSet_Ioi
      dsimp only
      rw [ENNReal.toReal_ofReal (hou_gw x ▸ (gw_pos a x).le), hou_gw, hrep x (le_of_lt hx),
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hsq_le : ‖u‖ ^ 2 ≤ ∫ x in Ioi (0 : ℝ),
        ((x * asmF' K K' β ν y x) ^ 2 + (x * asmW' K K' β ν y x + 2) ^ 2) * gw a x := by
      rw [hsq]
      exact setIntegral_mono_on hu_int hint measurableSet_Ioi fun x hx =>
        mul_le_mul_of_nonneg_right (hgle x hx) (gw_pos a x).le
    have hsqrt : ‖u‖ ≤ √(∫ x in Ioi (0 : ℝ),
        ((x * asmF' K K' β ν y x) ^ 2 + (x * asmW' K K' β ν y x + 2) ^ 2) * gw a x) := by
      rw [← Real.sqrt_sq (norm_nonneg u)]
      exact Real.sqrt_le_sqrt hsq_le
    exact hsqrt.trans hbd
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · exact hnorm_comp (Fa K K' ν β).1 hFa_dom.1 (fun x => -(x * asmF' K K' β ν y x)) hFa_rep1 fun x _ => by
      have : (-(x * asmF' K K' β ν y x)) ^ 2 = (x * asmF' K K' β ν y x) ^ 2 := by ring
      rw [this]; linarith [sq_nonneg (x * asmW' K K' β ν y x + 2)]
  · exact hnorm_comp (Fa K K' ν β).2 hFa_dom.2 (fun x => -(x * asmW' K K' β ν y x) - 2) hFa_rep2 fun x _ => by
      have : (-(x * asmW' K K' β ν y x) - 2) ^ 2 = (x * asmW' K K' β ν y x + 2) ^ 2 := by ring
      rw [this]; linarith [sq_nonneg (x * asmF' K K' β ν y x)]

/-- Bound `Pstar a ≤ 2 * a * exp (a / 2)` for `a > 0`. -/
lemma Pstar_le_two_mul_a_mul_exp_half {a : ℝ} (ha : 0 < a) :
    Pstar a ≤ 2 * a * Real.exp (a / 2) := by
  unfold Pstar
  have hint : ∫ t in (0 : ℝ)..1, Real.exp (-(a * t ^ 2) / 2) ≤ 1 := by
    have hle : ∫ t in (0 : ℝ)..1, Real.exp (-(a * t ^ 2) / 2) ≤ ∫ _t in (0 : ℝ)..1, (1 : ℝ) := by
      refine intervalIntegral.integral_mono_on zero_le_one ?_ intervalIntegrable_const fun t _ => ?_
      · exact (Real.continuous_exp.comp
          (((continuous_const.mul (continuous_id.pow 2)).neg).div_const 2)).intervalIntegrable 0 1
      · exact Real.exp_le_one_iff.mpr (by have := sq_nonneg t; nlinarith)
    simpa using hle
  calc 2 * a * Real.exp (a / 2) * ∫ t in (0 : ℝ)..1, Real.exp (-(a * t ^ 2) / 2)
      ≤ 2 * a * Real.exp (a / 2) * 1 := mul_le_mul_of_nonneg_left hint (by positivity)
    _ = 2 * a * Real.exp (a / 2) := mul_one _

/-- Weak-row burning integral bound retaining `lamS < 0` and `|lamS| ≤ 1` (needed to identify
`lamS = Canon.lamS` and `ψ = s • Canon.psiS`). -/
private lemma weak_row_burning_with_lamS_pub {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {ν N₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) :
    ∃ Cq : ℝ, 0 < Cq ∧ ∃ Kw : ℝ, 0 ≤ Kw ∧ ∃ Kb : ℝ, ∃ kb : ℕ, ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile) (lamS : ℝ)
        (φ : (ouDomain ha).prod (ouDomain ha))
        (ψ : X2Space (mZero K K' β ν).2.2.2.1 →L[ℂ] ℂ) (wu wv : ouDomain ha) (Pd : ℝ),
        WeakRowData K K' ν N₀ β hν1 hν2 ha Pr lamS φ ψ wu wv ∧
        ‖ψ‖ ≤ Kw * ((mZero K K' β ν).2.2.2.1 + 1) ^ 18 ∧ lamS < 0 ∧ |lamS| ≤ 1 ∧
        DirectHyp (mZero K K' β ν).2.2.2.1 ν (famMu K K' ν β) Pd innerC0 Cq
          (profE K K' β ν (mZero K K' β ν))
          (fun x => profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0))
          (asmF K K' β ν (mZero K K' β ν)) (asmF' K K' β ν (mZero K K' β ν)) ∧
        IntegrableOn (fun x => gw (mZero K K' β ν).2.2.2.1 x * Pr.E x *
          (-(ouRep ha (wu : XSpace (mZero K K' β ν).2.2.2.1) x).re +
            ν⁻¹ * (ouRep ha (wv : XSpace (mZero K K' β ν).2.2.2.1) x).re) ^ 2)
          (Ioi 0) ∧
        ∫ x in Ioi 0, gw (mZero K K' β ν).2.2.2.1 x * Pr.E x *
          (-(ouRep ha (wu : XSpace (mZero K K' β ν).2.2.2.1) x).re +
            ν⁻¹ * (ouRep ha (wv : XSpace (mZero K K' β ν).2.2.2.1) x).re) ^ 2 ≤
          Kb * ((mZero K K' β ν).2.2.2.1 + 1) ^ kb / Pstar (mZero K K' β ν).2.2.2.1 ^ 2 := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have h1ν : 0 < 1 - ν := by linarith
  obtain ⟨Kw, hKw0, βW, hW⟩ := weakRowData_exists hF hν1 hν2 hN₀
  obtain ⟨Cq, hCq, βH, hH⟩ := directHyp_family hF
  obtain ⟨βG, hG⟩ := weakRowGrowth_of_data hF (N₀ := N₀) hν1 hν2
  obtain ⟨Ksv, hKsv0, hKsv⟩ := strip_variation (ηh := 20) (by norm_num)
  obtain ⟨βE, hβE⟩ := scale_error_eventually (δ := 1 / 2) (by norm_num)
  set KS : ℝ := 720 / (1 - ν)
  have hKS0 : 0 ≤ KS := by positivity
  obtain ⟨a₀, ha₀⟩ := Filter.eventually_atTop.1
    (((eventually_poly_le_exp (10 ^ 40 * (1 + 0) * (1 + Cq)) (1 / 3) 30 (by norm_num)).and
      (eventually_poly_le_exp (clDbig Ksv Cq) (1 / 3) 12 (by norm_num))).and
      (eventually_poly_le_exp (2 * (1 + KS)) (1 / 3) 6 (by norm_num)))
  obtain ⟨βA, hAβ⟩ := Filter.eventually_atTop.1
    ((famA_tendsto_atTop hF ⟨hν1, hν2.le⟩).eventually_ge_atTop (max a₀ (2 + 400 / (ν⁻¹ - 1))))
  refine ⟨Cq, hCq, Kw, hKw0, 230400 * (10 ^ 78 * (1 + clM10) * (1 + clM4) ^ 2 * (1 + KS) ^ 2) *
    (10 ^ 14 * ((1 + 0) * (1 + Kw) ^ 2 * (1 + Cq) * (1 + Ksv))) ^ 17, 1106,
    max (max (max βW βH) (max βG βE)) βA, fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβW, hβH⟩, hβG, hβE'⟩, hβA⟩ := hβ
  obtain ⟨ha, Pr, lamS, φ, ψ, wu, wv, Ps, D, hψ, hlamS0, hPs0, hratio, hlamS⟩ := hW β hβW
  obtain ⟨Pd, H⟩ := hH β hβH ν hν1 hν2
  have G := hG β hβG ha Pr lamS φ ψ wu wv D
  have hAa : max a₀ (2 + 400 / (ν⁻¹ - 1)) ≤ (mZero K K' β ν).2.2.2.1 := hAβ β hβA
  have ha₀a : a₀ ≤ (mZero K K' β ν).2.2.2.1 := le_trans (le_max_left _ _) hAa
  have haν : 2 + 400 / (ν⁻¹ - 1) ≤ (mZero K K' β ν).2.2.2.1 := le_trans (le_max_right _ _) hAa
  obtain ⟨⟨e1, e2⟩, e3⟩ := ha₀ _ ha₀a
  obtain ⟨hPbig, hPD⟩ := fin_thresholds H.hPa.1 e1 e2
  have hPd0 : 0 < Pd := lt_of_lt_of_le (Real.exp_pos _) H.hPa.1
  have hPS2 : 2 * (1 + KS) * ((mZero K K' β ν).2.2.2.1 + 1) ^ 6 ≤ Pd := by
    have e : 1 / 3 * (mZero K K' β ν).2.2.2.1 = (mZero K K' β ν).2.2.2.1 / 3 := by ring
    rw [e] at e3; exact e3.trans H.hPa.1
  have hPS : (1 + KS) * ((mZero K K' β ν).2.2.2.1 + 1) ^ 6 ≤ Pd := by
    have : 0 ≤ (1 + KS) * ((mZero K K' β ν).2.2.2.1 + 1) ^ 6 := by
      have : 0 < (mZero K K' β ν).2.2.2.1 + 1 := by linarith
      positivity
    linarith
  have ha1 : 1 ≤ (mZero K K' β ν).2.2.2.1 := by linarith [H.ha]
  have hlS : |lamS| ≤ KS * ((mZero K K' β ν).2.2.2.1 + 1) ^ 6 / Pd := by
    have hPst : Real.exp ((mZero K K' β ν).2.2.2.1 / 2) ≤ Pstar (mZero K K' β ν).2.2.2.1 := by
      have h1 := (Pstar_bounds ha1).1
      have hsa : 1 ≤ Real.sqrt (mZero K K' β ν).2.2.2.1 := Real.one_le_sqrt.mpr ha1
      have := mul_le_mul_of_nonneg_right hsa (Real.exp_pos ((mZero K K' β ν).2.2.2.1 / 2)).le
      linarith
    exact weak_lam_bound ha1 hν2 hPs0 (hratio.trans (hβE β hβE')) hPst hPd0 H.hm1.2 hlamS
  have hlamS_le1 : |lamS| ≤ 1 := by
    refine hlS.trans ((div_le_one hPd0).mpr ?_)
    have h1 : KS * ((mZero K K' β ν).2.2.2.1 + 1) ^ 6 ≤ (1 + KS) * ((mZero K K' β ν).2.2.2.1 + 1) ^ 6 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact h1.trans hPS
  have hA0 : 0 ≤ (mZero K K' β ν).2.2.2.1 + 1 := (add_pos ha one_pos).le
  have hψ19 : ‖ψ‖ ≤ Kw * ((mZero K K' β ν).2.2.2.1 + 1) ^ 19 :=
    hψ.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by norm_num)) hKw0)
  have FH : FinHyp (mZero K K' β ν).2.2.2.1 ν (famMu K K' ν β) Pd Cq Ksv 0 Kw 0 ‖ψ‖ :=
    { ha := H.ha, hν1 := hν1, hν2 := hν2, hPa := H.hPa, hm1 := H.hm1, hμ := H.hμ,
      hCq := hCq.le, hK := hKsv0, hKA := le_rfl, hKN := hKw0,
      hlam := by simp, hNp0 := norm_nonneg _, hNp := hψ19, hPbig := hPbig, hPD := hPD }
  have R : RowODE (mZero K K' β ν).2.2.2.1 ν lamS (famMu K K' ν β)
      (profE K K' β ν (mZero K K' β ν))
      (fun x => profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0))
      (fun x => (ouRep ha (wu : XSpace (mZero K K' β ν).2.2.2.1) x).re)
      (fun x => (ouRepD ha wu x).re)
      (fun x => (ouRep ha (wv : XSpace (mZero K K' β ν).2.2.2.1) x).re)
      (fun x => (ouRepD ha wv x).re) := by
    have R0 := weakRowODE_of_data D
    have hPF' : Pr.F = fun x =>
        profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0) :=
      funext D.hPF
    rw [D.hPE, D.hPμ, hPF'] at R0; exact R0
  obtain ⟨hIu, hu⟩ := re_sq_integral_le ha wu
  obtain ⟨hIv, hv⟩ := re_sq_integral_le ha wv
  obtain ⟨hnu, hnv⟩ := density_norm_le ψ _ _ D.hrep
  have hu2 := hu.trans (pow_le_pow_left₀ (norm_nonneg _) hnu 2)
  have hv2 := hv.trans (pow_le_pow_left₀ (norm_nonneg _) hnv 2)
  obtain ⟨hint, hb⟩ := weak_burning_core R H G FH hIu hu2 hIv hv2 hKsv haν hKS0 hPS hlS
  refine ⟨ha, Pr, lamS, φ, ψ, wu, wv, Pd, D, hψ, hlamS0, hlamS_le1, H, ?_, ?_⟩
  · rwa [D.hPE]
  · rw [D.hPE]
    have hPP := Pstar_sq_le ha1 H.hm1.1
    have hPst0 : 0 < Pstar (mZero K K' β ν).2.2.2.1 :=
      lt_of_lt_of_le (mul_pos (Real.sqrt_pos.2 ha) (Real.exp_pos _)) (Pstar_bounds ha1).1
    have hT0 : 0 ≤ 10 ^ 78 * (1 + clM10) * (1 + clM4) ^ 2 * (1 + KS) ^ 2 := by
      have := clM10_nonneg; have := clM4_nonneg; positivity
    have hc0 : 0 ≤ 10 ^ 14 * ((1 + 0) * (1 + Kw) ^ 2 * (1 + Cq) * (1 + Ksv)) := by
      have := hCq.le; positivity
    have hR : finR (mZero K K' β ν).2.2.2.1 Cq Ksv 0 Kw ^ 17 =
        (10 ^ 14 * ((1 + 0) * (1 + Kw) ^ 2 * (1 + Cq) * (1 + Ksv))) ^ 17 *
          ((mZero K K' β ν).2.2.2.1 + 1) ^ 1105 := by
      rw [finR_zero_eq]; exact pow17_aux _ _
    rw [hR] at hb
    rw [pow1106_aux]
    exact hb.trans (weak_final_aux (T := 10 ^ 78 * (1 + clM10) * (1 + clM4) ^ 2 * (1 + KS) ^ 2)
      (c := 10 ^ 14 * ((1 + 0) * (1 + Kw) ^ 2 * (1 + Cq) * (1 + Ksv))) hT0 hc0
      (pow_nonneg hA0 _) hPd0 hPst0 (le_add_of_nonneg_right zero_le_one) hPP)

set_option maxHeartbeats 1600000 in
/-- **Complete uniform canonical central modes package**:
Combines `Canon2.canon_central_static_family`, `Canon2b.centralpinv4_theorem_canon`,
`Canon3.canon_domain_pert_bundle`, `weak_row_burning_with_lamS_pub`, `ActualB29.amp_burning_family`,
and `CentralSp12a.norm_row_comp_burnSource_le` to provide BOTH canonical central modes
`(Canon.phiS, Canon.psiS)` and `(Canon.phiA, Canon.psiA)` with all uniform bounds needed by
`artificialv4:impulse`, `ordinarykernelv4:theorem`, `ordinarykernelv4:field`, and
`ambientkernelv4:theorem`. -/
theorem family_central_modes_package {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {ν M : ℝ} {ω : ℝ → ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hM : 0 < M)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ (KN : ℝ) (DN : ℕ) (β₀ : ℝ), 1 ≤ KN ∧
      ∀ β ≥ β₀,
        ∃ (ha : 0 < famA K K' ν β) (hP0 : 0 < famP K K' ν β),
          let a := famA K K' ν β
          let P := famP K K' ν β
          let N := KN * (a + 1) ^ DN
          let φS := Canon.phiS K K' ν β hν1 hν2.le ha
          let φA := Canon.phiA K K' ν β hν1 hν2.le ha
          let ψS := Canon.psiS K K' ν β hν1 hν2.le ha
          let ψA := Canon.psiA K K' ν β hν1 hν2.le ha
          let φX : Fin 2 → X2Space a := ![φS.1, φA.1]
          let ψ : Fin 2 → X2Space a →L[ℂ] ℂ := ![ψS, ψA]
          1 ≤ a ∧ 1 ≤ P ∧ 2 * a ≤ P ∧
          IsCanonProf K K' ν β (Canon.prof K K' ν β) ∧
          (∀ x, |innerC0 + P * (x - 1)| ≤ 1 → x ∈ R10.obsStrip P M) ∧
          R10.pairFormDomain ha (Fa K K' ν β) ∧
          (∀ i : Fin 2, R10.pairFormDomain ha (φX i)) ∧
          (∀ g : X2Space a, PiCen K K' ν β g = ∑ i : Fin 2, ψ i g • φX i) ∧
          lin K K' ν β ha hν1 hν2.le φS = (Canon.lamS K K' ν β : ℂ) • φS.1 ∧
          lin K K' ν β ha hν1 hν2.le φA = (Canon.lamA K K' ν β : ℂ) • φA.1 ∧
          Aart K K' ν β ha hν1 hν2.le φS = -(a : ℂ) • φS.1 ∧
          Aart K K' ν β ha hν1 hν2.le φA = -(a : ℂ) • φA.1 ∧
          (∀ i : Fin 2, ‖φX i‖ ≤ N) ∧
          (∀ i : Fin 2, ‖ψ i‖ ≤ N) ∧
          (∀ i : Fin 2, ‖(ψ i).comp (burnOp K K' ν β)‖ ≤ N / P) ∧
          (∀ (H J Kg : ℝ) (i : Fin 2),
            ‖(ψ i).comp (embG K K' ν β H J Kg)‖ ≤ N * P ^ (-(1 / 2 : ℝ))) ∧
          (∀ i : Fin 2,
            ∀ (hφi : R10.pairFormDomain ha (φX i)),
              let φY := toY0 (M := M) ha (prof K K' ν β) hP0 (φX i) hφi
              let c_i := pinY0 K K' ν β M ω φY
              let χ_i := φY - c_i • FaY0 K K' ν β M
              ‖c_i‖ ≤ N / P ∧ ‖χ_i‖ ≤ N / P) := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨Kw, KN_st, _, hKw0, hKNst0, _, β_st, hst⟩ :=
    Canon.canon_central_static_family hF hν1 hν2
  obtain ⟨C_pin, β_pin, hCpin0, hpin_fam⟩ :=
    Canon.centralpinv4_theorem_canon hF hν1 hν2 hM hω hωs hd₀
  obtain ⟨β_pert, hpert⟩ :=
    Canon.canon_domain_pert_bundle hF hν1 hν2 (le_refl pocketN0)
  obtain ⟨Cq, _, Kw_w, _, KbS, kbS, β_w, hw_fam⟩ :=
    weak_row_burning_with_lamS_pub hF hν1 hν2 (le_refl pocketN0)
  obtain ⟨_, C_left, k_left, _, hCleft0, β_left, hleft_fam⟩ :=
    CentralSp.centralgraphv4_left_family hF hν1 hν2 (le_refl pocketN0) one_pos
  obtain ⟨KbA, kbA, β_bA, hbA_fam⟩ :=
    amp_burning_family (N₀ := pocketN0) hF hν1 hν2 3 KN_st
  obtain ⟨_, _, hhc_eps⟩ := highv4_coefficients_family hF hω hωs hd₀ hM
  obtain ⟨β_hc, hhc_fam⟩ := hhc_eps (1 / 2) (by norm_num)
  obtain ⟨β_Z, hZ⟩ := mZero_spec hF
  obtain ⟨β_R, hR⟩ := rel_facts hF
  let KN_val : ℝ := max 1 (max (Real.sqrt 2 * Kw + KN_st + C_pin + 2)
    (max (Real.sqrt 2 * Real.sqrt (max KbS 0) + 1)
         (Real.sqrt (max KbA 0) * (24 * 10 ^ 6) + 1)))
  let DN_val : ℕ := max 50 (max (kbS / 2 + 1) (kbA / 2 + 8))
  have hKN1 : 1 ≤ KN_val := le_max_left _ _
  refine ⟨KN_val, DN_val,
    max (max (max β_st β_pin) (max β_pert β_w)) (max (max β_left β_bA) (max β_hc (max β_Z β_R))),
    hKN1, fun β hβ => ?_⟩
  have hβ1 : max (max β_st β_pin) (max β_pert β_w) ≤ β := (le_max_left _ _).trans hβ
  have hβ2 : max (max β_left β_bA) (max β_hc (max β_Z β_R)) ≤ β := (le_max_right _ _).trans hβ
  have hβ_st : β_st ≤ β := (le_max_left _ _).trans ((le_max_left _ _).trans hβ1)
  have hβ_pin : β_pin ≤ β := (le_max_right _ _).trans ((le_max_left _ _).trans hβ1)
  have hβ_pert : β_pert ≤ β := (le_max_left _ _).trans ((le_max_right _ _).trans hβ1)
  have hβ_w : β_w ≤ β := (le_max_right _ _).trans ((le_max_right _ _).trans hβ1)
  have hβ_left : β_left ≤ β := (le_max_left _ _).trans ((le_max_left _ _).trans hβ2)
  have hβ_bA : β_bA ≤ β := (le_max_right _ _).trans ((le_max_left _ _).trans hβ2)
  have hβ_hc : β_hc ≤ β := (le_max_left _ _).trans ((le_max_right _ _).trans hβ2)
  have hβ_Z : β_Z ≤ β := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ2))
  have hβ_R : β_R ≤ β := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ2))
  obtain ⟨ha, hst_β⟩ := hst β hβ_st
  obtain ⟨ha800, hc_prof, _, _, hμ0, hμ1, _, hP0, _, _,
    hlamS_neg, hlamS_1, hlamA_pos, hlamA_1, _,
    hSs, hdistS, hks, _, hSa, habsA, hka, _, hS0, huniqC,
    hφSe, hφSn, _, _, _, _, hφAe, hφA0, _,
    hψS1, hψS0, hψA0, hψA1, hrieszS_fac, hrieszA_fac, hψSe, hψAe,
    hψS_bd, hψA_bd, hφA_bd⟩ := hst_β ha
  obtain ⟨_, hpin_β⟩ := hpin_fam β hβ_pin
  obtain ⟨hFa_dom, hden_ne, _, _, _, hℓS_bd, _, hχS_bd, _, hℓA_bd, _, hχA_bd, _⟩ := hpin_β ha
  obtain ⟨_, _, hpert_β⟩ := hpert β hβ_pert
  obtain ⟨_, _, hpin_in_raw, -, -, -, -, -, -⟩ := hhc_fam β hβ_hc ν hνI
  obtain ⟨hy, hy0⟩ := hZ β hβ_Z ν hνI
  obtain ⟨F_asm, _⟩ := hR β hβ_R ν hνI _ hy hy0
  let a := famA K K' ν β
  let P := famP K K' ν β
  let N := KN_val * (a + 1) ^ DN_val
  have ha0' : 0 < a := ha
  have hP0' : 0 < P := hP0
  have ha800' : 800 ≤ a := ha800
  have ha1 : 1 ≤ a := by linarith
  have ha1_pos : 1 ≤ a + 1 := by linarith
  have hP_ge : (10 ^ 8 : ℝ) ≤ P := F_asm.hPb
  have hP1 : 1 ≤ P := by linarith
  have h2aP : 2 * a ≤ P := by
    have h1 : β * a - 4 * β ≤ P := by
      have := (abs_le.mp F_asm.hPβ).1
      change -(4 * β) ≤ P - β * a at this
      linarith
    have hβ_ge3 : 3 ≤ β := by
      have h10 : (10 ^ 6 : ℝ) ≤ Real.log β := F_asm.hlog
      have h2 := Real.add_one_le_exp (Real.log β)
      rw [Real.exp_log F_asm.hβ] at h2
      linarith
    have h5 : (50000 : ℝ) ≤ a := F_asm.ha
    nlinarith
  have hpin_in : ∀ x, |innerC0 + P * (x - 1)| ≤ 1 → x ∈ R10.obsStrip P M := fun x hx =>
    ⟨(hpin_in_raw x hx).1.le, (hpin_in_raw x hx).2⟩
  have hrk2 : Module.finrank ℂ (LinearMap.range
      (Canon.rieszC K K' ν β hν1 hν2.le ha).toLinearMap) = 2 := by
    have h2 := (hpert_β.hball_spec β (mem_ball_self hpert_β.hδ)).2.2.2.2.2.2.2.2.2.2.2.2.2
    rwa [hpert_β.hPiC_0] at h2
  have hlamS_in32 : ‖(Canon.lamS K K' ν β : ℂ)‖ < 1 / 32 * a := by
    rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hlamS_1, ha800']
  have hlamA_in32 : ‖(Canon.lamA K K' ν β : ℂ)‖ < 1 / 32 * a := by
    rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hlamA_1, ha800']
  have hPi_sum : ∀ g : X2Space a, PiCen K K' ν β g =
      Canon.psiS K K' ν β hν1 hν2.le ha g • (Canon.phiS K K' ν β hν1 hν2.le ha).1 +
      Canon.psiA K K' ν β hν1 hν2.le ha g • (Canon.phiA K K' ν β hν1 hν2.le ha).1 :=
    actual_PiCen_eq_sum_modes hν1 hν2.le ha hc_prof hS0 hrk2 hlamS_in32 hlamA_in32
      hφSe hφAe hψS1 hψS0 hψA0 hψA1 hψSe hψAe
  have hL_eq := actual_lin_eq_canon_L hν1 hν2.le ha hc_prof
  have hφSe_act : lin K K' ν β ha hν1 hν2.le (Canon.phiS K K' ν β hν1 hν2.le ha) =
      (Canon.lamS K K' ν β : ℂ) • (Canon.phiS K K' ν β hν1 hν2.le ha).1 := by
    rw [hL_eq]; exact hφSe
  have hφAe_act : lin K K' ν β ha hν1 hν2.le (Canon.phiA K K' ν β hν1 hν2.le ha) =
      (Canon.lamA K K' ν β : ℂ) • (Canon.phiA K K' ν β hν1 hν2.le ha).1 := by
    rw [hL_eq]; exact hφAe
  have hPi_φS : PiCen K K' ν β (Canon.phiS K K' ν β hν1 hν2.le ha).1 =
      (Canon.phiS K K' ν β hν1 hν2.le ha).1 := by
    have h1 := hPi_sum (Canon.phiS K K' ν β hν1 hν2.le ha).1
    have hS1 : Canon.psiS K K' ν β hν1 hν2.le ha (Canon.phiS K K' ν β hν1 hν2.le ha).1 = 1 := hψS1
    have hA0 : Canon.psiA K K' ν β hν1 hν2.le ha (Canon.phiS K K' ν β hν1 hν2.le ha).1 = 0 := hψA0
    rw [hS1, hA0, one_smul, zero_smul, add_zero] at h1
    exact h1
  have hPi_φA : PiCen K K' ν β (Canon.phiA K K' ν β hν1 hν2.le ha).1 =
      (Canon.phiA K K' ν β hν1 hν2.le ha).1 := by
    have h1 := hPi_sum (Canon.phiA K K' ν β hν1 hν2.le ha).1
    have hS0' : Canon.psiS K K' ν β hν1 hν2.le ha (Canon.phiA K K' ν β hν1 hν2.le ha).1 = 0 := hψS0
    have hA1 : Canon.psiA K K' ν β hν1 hν2.le ha (Canon.phiA K K' ν β hν1 hν2.le ha).1 = 1 := hψA1
    rw [hS0', hA1, zero_smul, one_smul, zero_add] at h1
    exact h1
  have hS0_act : sphere (0 : ℂ) (a / 32) ⊆ nonEig (lin K K' ν β ha hν1 hν2.le) := by
    rw [hL_eq, show a / 32 = 1 / 32 * a by ring]; exact hS0
  have hAart_φS : Aart K K' ν β ha hν1 hν2.le (Canon.phiS K K' ν β hν1 hν2.le ha) =
      -(a : ℂ) • (Canon.phiS K K' ν β hν1 hν2.le ha).1 := by
    have h1 := (Aart_spec ha hν1 hν2.le hS0_act).2.2.1 (Canon.phiS K K' ν β hν1 hν2.le ha) hPi_φS
    exact h1.trans (neg_smul _ _).symm
  have hAart_φA : Aart K K' ν β ha hν1 hν2.le (Canon.phiA K K' ν β hν1 hν2.le ha) =
      -(a : ℂ) • (Canon.phiA K K' ν β hν1 hν2.le ha).1 := by
    have h1 := (Aart_spec ha hν1 hν2.le hS0_act).2.2.1 (Canon.phiA K K' ν β hν1 hν2.le ha) hPi_φA
    exact h1.trans (neg_smul _ _).symm
  -- Extract `DirectHyp` + weak burning row bound (`‖Canon.psiS ∘ burnOp‖ ≤ N / P`)
  obtain ⟨_, Pr_w, lamS_w, φS_w, ψS_w, wuS_w, wvS_w, Pd_w, D_w, _, hlamSw_neg, hlamSw_1, H_dir,
    hI_w, hB_w⟩ := hw_fam β hβ_w
  have hψS_burn : ‖(Canon.psiS K K' ν β hν1 hν2.le ha).comp (burnOp K K' ν β)‖ ≤ N / P := by
    have hL_w : coupledLin ha hν1 hν2.le Pr_w.Vm Pr_w.Bm (Pr_w.Cm hν0) (Pr_w.Rm hν0) =
        Canon.L K K' ν β hν1 hν2.le ha :=
      Canon.coupledLin_eq_canonL hν1 hν2.le ha D_w.hPE D_w.hPμ D_w.hPF
    have hφSw_ne : φS_w.1 ≠ 0 := fun h0 => by
      have := D_w.hφn; rw [h0, norm_zero] at this; norm_num at this
    have hφSw_eig : Canon.L K K' ν β hν1 hν2.le ha φS_w = (lamS_w : ℂ) • φS_w.1 := by
      rw [← hL_w]; exact D_w.hφe
    have hlamSw_eq : lamS_w = Canon.lamS K K' ν β := by
      have h32 : ‖(lamS_w : ℂ)‖ < 1 / 32 * a := by
        rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hlamSw_1, ha800']
      rcases huniqC φS_w (lamS_w : ℂ) hφSw_ne hφSw_eig h32 with h | h
      · exact Complex.ofReal_injective h
      · exfalso; have := Complex.ofReal_injective h; linarith
    have hψSw_e : ∀ U : (ouDomain ha).prod (ouDomain ha),
        ψS_w (Canon.L K K' ν β hν1 hν2.le ha U) = (Canon.lamS K K' ν β : ℂ) * ψS_w U.1 := by
      intro U; rw [← hL_w, ← hlamSw_eq]; exact D_w.hψe U
    have hr_s : 0 < 1 / 4 * ‖pocketZ0 (Canon.a K K' ν β) ν‖ := by
      have h1 := norm_pocketZ0 ha hν2
      have h2 := kumG_pos (half_pos ha)
      have h1ν : 0 < 1 - ν := by linarith
      rw [h1]; positivity
    have hψSw_riesz : ∀ g : X2Space a, ψS_w g =
        Canon.psiS K K' ν β hν1 hν2.le ha g * ψS_w (Canon.phiS K K' ν β hν1 hν2.le ha).1 := by
      intro g
      have h1 : ψS_w (Canon.rieszS K K' ν β hν1 hν2.le ha g) = ψS_w g :=
        eigenrow_rieszP_apply (Canon.res_isResolventOn hν1 hν2.le ha)
          (Canon.res_differentiableOn hν1 hν2.le ha) hr_s hSs hψSw_e hdistS g
      have h2 : Canon.rieszS K K' ν β hν1 hν2.le ha g =
          Canon.psiS K K' ν β hν1 hν2.le ha g • (Canon.phiS K K' ν β hν1 hν2.le ha).1 := hrieszS_fac g
      have h3 : ψS_w (Canon.psiS K K' ν β hν1 hν2.le ha g • (Canon.phiS K K' ν β hν1 hν2.le ha).1) =
          Canon.psiS K K' ν β hν1 hν2.le ha g * ψS_w (Canon.phiS K K' ν β hν1 hν2.le ha).1 :=
        ψS_w.map_smul _ _
      rw [h2] at h1
      exact h1.symm.trans h3
    -- `‖ψS_w (Canon.phiS)‖ ≥ 1 / √2` since `φS_w = s • Canon.phiS` with `|s| ≤ √2`
    have hφSw_in : Canon.rieszS K K' ν β hν1 hν2.le ha φS_w.1 = φS_w.1 := by
      rw [hlamSw_eq] at hφSw_eig
      exact eigenvec_rieszP_apply (Canon.res_isResolventOn hν1 hν2.le ha)
        (Canon.res_differentiableOn hν1 hν2.le ha) hr_s hSs hφSw_eig hdistS
    let s : ℂ := Canon.psiS K K' ν β hν1 hν2.le ha φS_w.1
    have hφSw_smul : φS_w.1 = s • (Canon.phiS K K' ν β hν1 hν2.le ha).1 := by
      have h2 : Canon.rieszS K K' ν β hν1 hν2.le ha φS_w.1 =
          s • (Canon.phiS K K' ν β hν1 hν2.le ha).1 := hrieszS_fac φS_w.1
      exact hφSw_in.symm.trans h2
    have hφS_norm_ge : 1 / Real.sqrt 2 ≤ ‖(Canon.phiS K K' ν β hν1 hν2.le ha).1‖ := by
      have h1 := hilbNorm_le_sqrt_two_mul_norm (Canon.phiS K K' ν β hν1 hν2.le ha).1
      have hhn : hilbNorm (Canon.phiS K K' ν β hν1 hν2.le ha).1 = 1 := by
        unfold hilbNorm; rw [hφSn, Real.sqrt_one]
      rw [hhn] at h1
      exact (div_le_iff₀ (Real.sqrt_pos.mpr two_pos)).mpr (by linarith)
    have hs_le : ‖s‖ ≤ Real.sqrt 2 := by
      have hn : ‖s‖ * ‖(Canon.phiS K K' ν β hν1 hν2.le ha).1‖ = 1 := by
        have h1 : ‖s • (Canon.phiS K K' ν β hν1 hν2.le ha).1‖ = 1 := by
          rw [← hφSw_smul]; exact D_w.hφn
        rwa [norm_smul] at h1
      have hpos : 0 < ‖(Canon.phiS K K' ν β hν1 hν2.le ha).1‖ :=
        lt_of_lt_of_le (by positivity) hφS_norm_ge
      calc ‖s‖ = 1 / ‖(Canon.phiS K K' ν β hν1 hν2.le ha).1‖ := by
            rw [eq_div_iff hpos.ne']; exact hn
        _ ≤ 1 / (1 / Real.sqrt 2) := div_le_div_of_nonneg_left zero_le_one (by positivity) hφS_norm_ge
        _ = Real.sqrt 2 := by field_simp
    have hψS_eq_s : ∀ g : X2Space a, Canon.psiS K K' ν β hν1 hν2.le ha g = s * ψS_w g := by
      intro g
      have h1 : 1 = s * ψS_w (Canon.phiS K K' ν β hν1 hν2.le ha).1 := by
        have h2 := hψSw_riesz φS_w.1
        have h3 : ψS_w φS_w.1 = 1 := D_w.hψ1
        exact h3.symm.trans h2
      rw [hψSw_riesz g]
      calc Canon.psiS K K' ν β hν1 hν2.le ha g
          = Canon.psiS K K' ν β hν1 hν2.le ha g * 1 := (mul_one _).symm
        _ = Canon.psiS K K' ν β hν1 hν2.le ha g *
              (s * ψS_w (Canon.phiS K K' ν β hν1 hν2.le ha).1) := by rw [← h1]
        _ = s * (Canon.psiS K K' ν β hν1 hν2.le ha g *
              ψS_w (Canon.phiS K K' ν β hν1 hν2.le ha).1) := by ring
    let Bw : ℝ := Real.sqrt (max KbS 0) * (a + 1) ^ (kbS / 2 + 1) / P
    have hBw0 : 0 ≤ Bw := by positivity
    have hB_sq : KbS * (a + 1) ^ kbS / P ^ 2 ≤ Bw ^ 2 := by
      have hk_le : kbS ≤ 2 * (kbS / 2 + 1) := by omega
      have hpow : (a + 1) ^ kbS ≤ ((a + 1) ^ (kbS / 2 + 1)) ^ 2 := by
        rw [← pow_mul, mul_comm]; exact pow_le_pow_right₀ ha1_pos hk_le
      have hKb_le : KbS ≤ (Real.sqrt (max KbS 0)) ^ 2 := by
        rw [Real.sq_sqrt (le_max_right KbS 0)]; exact le_max_left KbS 0
      calc KbS * (a + 1) ^ kbS / P ^ 2
          ≤ (Real.sqrt (max KbS 0)) ^ 2 * ((a + 1) ^ (kbS / 2 + 1)) ^ 2 / P ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul hKb_le hpow (by positivity) (by positivity)) (by positivity)
        _ = Bw ^ 2 := by unfold Bw; ring
    have hburn_w : ‖ψS_w.comp (R10.burnSource ν Pr_w)‖ ≤ Bw :=
      CentralSp.norm_row_comp_burnSource_le ha hν0 hBw0 Pr_w ψS_w wuS_w wvS_w D_w.hrep D_w.hwu D_w.hwv
        hI_w (hB_w.trans hB_sq)
    have hPr_E : (prof K K' ν β).E = profE K K' β ν (mZero K K' β ν) :=
      (actual_prof_eq_canon_prof hc_prof).1.trans hc_prof.1
    have hburn_eq : R10.burnSource (a := a) ν Pr_w = burnOp K K' ν β :=
      burnSource_congr_E (D_w.hPE.trans hPr_E.symm)
    have hcomp_norm : ‖(Canon.psiS K K' ν β hν1 hν2.le ha).comp (burnOp K K' ν β)‖ ≤
        ‖s‖ * ‖ψS_w.comp (R10.burnSource ν Pr_w)‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
      change ‖Canon.psiS K K' ν β hν1 hν2.le ha (burnOp K K' ν β u)‖ ≤ _
      rw [hψS_eq_s, ← hburn_eq, norm_mul]
      calc ‖s‖ * ‖ψS_w (R10.burnSource ν Pr_w u)‖
          ≤ ‖s‖ * (‖ψS_w.comp (R10.burnSource ν Pr_w)‖ * ‖u‖) :=
            mul_le_mul_of_nonneg_left ((ψS_w.comp (R10.burnSource ν Pr_w)).le_opNorm u) (norm_nonneg s)
        _ = ‖s‖ * ‖ψS_w.comp (R10.burnSource ν Pr_w)‖ * ‖u‖ := by ring
    refine hcomp_norm.trans ?_
    calc ‖s‖ * ‖ψS_w.comp (R10.burnSource ν Pr_w)‖
        ≤ Real.sqrt 2 * Bw := mul_le_mul hs_le hburn_w (norm_nonneg _) (Real.sqrt_nonneg 2)
      _ = (Real.sqrt 2 * Real.sqrt (max KbS 0)) * (a + 1) ^ (kbS / 2 + 1) / P := by unfold Bw; ring
      _ ≤ KN_val * (a + 1) ^ DN_val / P := by
          refine div_le_div_of_nonneg_right (mul_le_mul ?_ ?_ (by positivity) (by positivity)) hP0'.le
          · have h1 : Real.sqrt 2 * Real.sqrt (max KbS 0) ≤ Real.sqrt 2 * Real.sqrt (max KbS 0) + 1 := by linarith
            exact h1.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
          · exact pow_le_pow_right₀ ha1_pos ((le_max_left _ _).trans (le_max_right _ _))
  -- Amplitude burning row bound (`‖Canon.psiA ∘ burnOp‖ ≤ N / P`)
  have hψA_burn : ‖(Canon.psiA K K' ν β hν1 hν2.le ha).comp (burnOp K K' ν β)‖ ≤ N / P := by
    obtain ⟨_, Pr_l, _, _, lamA_l, _, φA_l, _, ψA_l, _, _, wuA_l, wvA_l, _, _, _, _,
      _, _, _, D_A, hlamAl_pos, hlamAl_3μ, -⟩ :=
      hleft_fam β hβ_left
    have hL_l : coupledLin ha hν1 hν2.le Pr_l.Vm Pr_l.Bm (Pr_l.Cm hν0) (Pr_l.Rm hν0) =
        Canon.L K K' ν β hν1 hν2.le ha :=
      Canon.coupledLin_eq_canonL hν1 hν2.le ha D_A.hPE D_A.hPμ D_A.hPF
    have hφAl_ne : φA_l.1 ≠ 0 := fun h0 => by
      have h1 : ouRep ha φA_l.1.1 0 = 1 := D_A.hφ0
      have h0fst : φA_l.1.1 = 0 := congrArg Prod.fst h0
      have h00 : ouRep ha (0 : Lp ℂ 2 (ouMeasure a)) 0 = 0 := CentralSp.ouRep_zero ha le_rfl
      rw [h0fst] at h1
      rw [show ouRep ha (0 : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) 0 = 0 from h00] at h1
      norm_num at h1
    have hφAl_eig : Canon.L K K' ν β hν1 hν2.le ha φA_l = (lamA_l : ℂ) • φA_l.1 := by
      rw [← hL_l]; exact D_A.hφe
    have hlamAl_eq : lamA_l = Canon.lamA K K' ν β := by
      have h32 : ‖(lamA_l : ℂ)‖ < 1 / 32 * a := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlamAl_pos]
        have : Pr_l.μ = Canon.mu K K' ν β := D_A.hPμ
        linarith [ha800', hμ1]
      rcases huniqC φA_l (lamA_l : ℂ) hφAl_ne hφAl_eig h32 with h | h
      · exfalso; have := Complex.ofReal_injective h; linarith
      · exact Complex.ofReal_injective h
    have hφAl_eq : φA_l = Canon.phiA K K' ν β hν1 hν2.le ha :=
      (Canon.phiA_eq hν1 hν2 ha hSa hka habsA (by rw [← hlamAl_eq]; exact hφAl_eig) D_A.hφ0).symm
    have hψAl_e : ∀ U : (ouDomain ha).prod (ouDomain ha),
        ψA_l (Canon.L K K' ν β hν1 hν2.le ha U) = (Canon.lamA K K' ν β : ℂ) * ψA_l U.1 := by
      intro U; rw [← hL_l, ← hlamAl_eq]; exact D_A.hψe U
    have hψAl_eq : ∀ g : X2Space a, ψA_l g = Canon.psiA K K' ν β hν1 hν2.le ha g := by
      intro g
      have hN0_pos : 0 < pocketN0 := lt_of_lt_of_le (by norm_num) four_le_pocketN0
      have hr_a : 0 < 2 * a * pocketN0 / kumG (a / 2) := by
        have := kumG_pos (half_pos ha0'); positivity
      have hdistA : dist (Canon.lamA K K' ν β : ℂ) 0 < 2 * a * pocketN0 / kumG (a / 2) := by
        rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
        exact habsA
      have h1 := eigenrow_rieszP_apply (Canon.res_isResolventOn hν1 hν2.le ha)
        (Canon.res_differentiableOn hν1 hν2.le ha) hr_a hSa hψAl_e hdistA g
      have h2 : Canon.rieszA K K' ν β hν1 hν2.le ha g =
          Canon.psiA K K' ν β hν1 hν2.le ha g • (Canon.phiA K K' ν β hν1 hν2.le ha).1 := hrieszA_fac g
      have h3 : ψA_l (Canon.psiA K K' ν β hν1 hν2.le ha g • (Canon.phiA K K' ν β hν1 hν2.le ha).1) =
          Canon.psiA K K' ν β hν1 hν2.le ha g * ψA_l (Canon.phiA K K' ν β hν1 hν2.le ha).1 :=
        ψA_l.map_smul _ _
      change ψA_l (Canon.rieszA K K' ν β hν1 hν2.le ha g) = ψA_l g at h1
      rw [h2] at h1
      have h4 : ψA_l (Canon.phiA K K' ν β hν1 hν2.le ha).1 = 1 := by
        rw [← hφAl_eq]; exact D_A.hψ1
      rw [h4, mul_one] at h3
      exact h1.symm.trans h3
    have hψAl_bd : ‖ψA_l‖ ≤ KN_st * (a + 1) ^ 19 := by
      have hEq : ψA_l = (Canon.psiA K K' ν β hν1 hν2.le ha : X2Space a →L[ℂ] ℂ) :=
        ContinuousLinearMap.ext hψAl_eq
      have hN_eq : ‖ψA_l‖ = ‖Canon.psiA K K' ν β hν1 hν2.le ha‖ := congrArg norm hEq
      rw [hN_eq]; exact hψA_bd
    have hlamAl_bd : |lamA_l| ≤ 3 * (a + 1) ^ 21 * famMu K K' ν β := by
      rw [abs_of_pos hlamAl_pos]
      have hμ_eq : Pr_l.μ = famMu K K' ν β := D_A.hPμ
      have h1 : (1 : ℝ) ≤ (a + 1) ^ 21 := one_le_pow₀ ha1_pos
      calc lamA_l ≤ 3 * Pr_l.μ := hlamAl_3μ
        _ = 3 * 1 * famMu K K' ν β := by rw [hμ_eq]; ring
        _ ≤ 3 * (a + 1) ^ 21 * famMu K K' ν β :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) hμ0.le
    obtain ⟨hIA, hBA⟩ := hbA_fam β hβ_bA ha Pr_l lamA_l φA_l ψA_l wuA_l wvA_l D_A hψAl_bd hlamAl_bd
    -- Bound `famMu ≤ 24 * 10^6 * a^7 / P` from `H_dir.hμ.2`, `H_dir.hm1.1`, `Pstar_le_two_mul_a_mul_exp_half`
    have hPd0 : 0 < Pd_w := lt_of_lt_of_le (Real.exp_pos _) H_dir.hPa.1
    have hPd1 : 1 ≤ Pd_w := (Real.one_le_exp (by positivity)).trans H_dir.hPa.1
    have hPd_ge : P ≤ 240 * a * Pd_w := by
      have hexp : Real.exp (a / 2) ≤ 120 * Pd_w := by
        have h1 : 1 / 120 ≤ Pd_w * Real.exp (-(a / 2)) := H_dir.hm1.1
        have h2 : Real.exp (-(a / 2)) = (Real.exp (a / 2))⁻¹ := Real.exp_neg (a / 2)
        rw [h2] at h1
        have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (a / 2)).le
        rw [mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one] at h3
        linarith
      calc P ≤ 2 * a * Real.exp (a / 2) := Pstar_le_two_mul_a_mul_exp_half ha
        _ ≤ 2 * a * (120 * Pd_w) := mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = 240 * a * Pd_w := by ring
    have hμ_le_P : famMu K K' ν β ≤ 24 * 10 ^ 6 * (a + 1) ^ 7 / P := by
      have h1 : Pd_w ^ (-(1 / ν)) ≤ Pd_w ^ (-(1 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hPd1 (by
          have : 1 ≤ 1 / ν := (one_le_div hν0).mpr hν2.le
          linarith)
      rw [Real.rpow_neg_one] at h1
      have h2 : Pd_w⁻¹ ≤ 240 * a / P := by
        rw [inv_eq_one_div, div_le_div_iff₀ hPd0 hP0']
        linarith [hPd_ge]
      calc famMu K K' ν β ≤ 10 ^ 5 * a ^ 6 * Pd_w ^ (-(1 / ν)) := H_dir.hμ.2
        _ ≤ 10 ^ 5 * a ^ 6 * Pd_w⁻¹ := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ 10 ^ 5 * a ^ 6 * (240 * a / P) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 24 * 10 ^ 6 * a ^ 7 / P := by ring
        _ ≤ 24 * 10 ^ 6 * (a + 1) ^ 7 / P :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ ha0'.le (by linarith) 7) (by positivity)) hP0'.le
    let BA : ℝ := Real.sqrt (max KbA 0) * (a + 1) ^ (kbA / 2 + 1) * famMu K K' ν β
    have hBA0 : 0 ≤ BA := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (by linarith) _)) hμ0.le
    have hBA_sq : KbA * (a + 1) ^ kbA * famMu K K' ν β ^ 2 ≤ BA ^ 2 := by
      have hk_le : kbA ≤ 2 * (kbA / 2 + 1) := by omega
      have hpow : (a + 1) ^ kbA ≤ ((a + 1) ^ (kbA / 2 + 1)) ^ 2 := by
        rw [← pow_mul, mul_comm]; exact pow_le_pow_right₀ ha1_pos hk_le
      have hKb_le : KbA ≤ (Real.sqrt (max KbA 0)) ^ 2 := by
        rw [Real.sq_sqrt (le_max_right KbA 0)]; exact le_max_left KbA 0
      calc KbA * (a + 1) ^ kbA * famMu K K' ν β ^ 2
          ≤ (Real.sqrt (max KbA 0)) ^ 2 * ((a + 1) ^ (kbA / 2 + 1)) ^ 2 * famMu K K' ν β ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul hKb_le hpow (by positivity) (by positivity)) (sq_nonneg _)
        _ = BA ^ 2 := by unfold BA; ring
    have hburn_A : ‖ψA_l.comp (R10.burnSource ν Pr_l)‖ ≤ BA :=
      CentralSp.norm_row_comp_burnSource_le ha hν0 hBA0 Pr_l ψA_l wuA_l wvA_l D_A.hrep D_A.hwu D_A.hwv
        hIA (hBA.trans hBA_sq)
    have hPr_E : (prof K K' ν β).E = profE K K' β ν (mZero K K' β ν) :=
      (actual_prof_eq_canon_prof hc_prof).1.trans hc_prof.1
    have hburn_eq : R10.burnSource (a := a) ν Pr_l = burnOp K K' ν β :=
      burnSource_congr_E (D_A.hPE.trans hPr_E.symm)
    have hcompA_le : ‖(Canon.psiA K K' ν β hν1 hν2.le ha).comp (burnOp K K' ν β)‖ ≤
        ‖ψA_l.comp (R10.burnSource ν Pr_l)‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_
      change ‖Canon.psiA K K' ν β hν1 hν2.le ha (burnOp K K' ν β u)‖ ≤ _
      rw [← hψAl_eq, ← hburn_eq]
      exact (ψA_l.comp (R10.burnSource ν Pr_l)).le_opNorm u
    refine (hcompA_le.trans hburn_A).trans ?_
    calc BA = Real.sqrt (max KbA 0) * (a + 1) ^ (kbA / 2 + 1) * famMu K K' ν β := rfl
      _ ≤ Real.sqrt (max KbA 0) * (a + 1) ^ (kbA / 2 + 1) * (24 * 10 ^ 6 * (a + 1) ^ 7 / P) :=
          mul_le_mul_of_nonneg_left hμ_le_P (by positivity)
      _ = (Real.sqrt (max KbA 0) * (24 * 10 ^ 6)) * (a + 1) ^ (kbA / 2 + 8) / P := by
          rw [show kbA / 2 + 8 = (kbA / 2 + 1) + 7 by omega, pow_add]; ring
      _ ≤ KN_val * (a + 1) ^ DN_val / P := by
          refine div_le_div_of_nonneg_right (mul_le_mul ?_ ?_ (by positivity) (by positivity)) hP0'.le
          · have h1 : Real.sqrt (max KbA 0) * (24 * 10 ^ 6) ≤
                Real.sqrt (max KbA 0) * (24 * 10 ^ 6) + 1 := by linarith
            exact h1.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
          · exact pow_le_pow_right₀ ha1_pos ((le_max_right _ _).trans (le_max_right _ _))
  -- Assemble all uniform bounds on `φX`, `ψ`, `c_i`, `χ_i`
  have hKN_st_le : Real.sqrt 2 * Kw + KN_st + C_pin + 2 ≤ KN_val :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hDN50 : 50 ≤ DN_val := le_max_left _ _
  have hφS_bd : ‖(Canon.phiS K K' ν β hν1 hν2.le ha).1‖ ≤ N := by
    have h1 : ‖(Canon.phiS K K' ν β hν1 hν2.le ha).1‖ ≤ 1 := by
      refine (norm_le_hilbNorm _).trans_eq ?_
      unfold hilbNorm; rw [hφSn, Real.sqrt_one]
    exact h1.trans (one_le_mul_of_one_le_of_one_le hKN1 (one_le_pow₀ ha1_pos))
  have hφA_N : ‖(Canon.phiA K K' ν β hν1 hν2.le ha).1‖ ≤ N :=
    hφA_bd.trans (mul_le_mul (by linarith [Real.sqrt_nonneg 2, mul_nonneg (Real.sqrt_nonneg 2) hKw0])
      (pow_le_pow_right₀ ha1_pos (by omega : 2 ≤ DN_val)) (by positivity) (by positivity))
  have hψS_N : ‖Canon.psiS K K' ν β hν1 hν2.le ha‖ ≤ N :=
    hψS_bd.trans (mul_le_mul (by linarith)
      (pow_le_pow_right₀ ha1_pos (by omega : 18 ≤ DN_val)) (by positivity) (by positivity))
  have hψA_N : ‖Canon.psiA K K' ν β hν1 hν2.le ha‖ ≤ N :=
    hψA_bd.trans (mul_le_mul (by linarith [mul_nonneg (Real.sqrt_nonneg 2) hKw0])
      (pow_le_pow_right₀ ha1_pos (by omega : 19 ≤ DN_val)) (by positivity) (by positivity))
  have hψ_all : ∀ i : Fin 2, ‖(![Canon.psiS K K' ν β hν1 hν2.le ha,
      Canon.psiA K K' ν β hν1 hν2.le ha] : Fin 2 → X2Space a →L[ℂ] ℂ) i‖ ≤ N := by
    intro i; fin_cases i <;> assumption
  have hPr_E_eq : (prof K K' ν β).E = (Canon.prof K K' ν β).E := (actual_prof_eq_canon_prof hc_prof).1
  refine ⟨ha, hP0, ha1, hP1, h2aP, hc_prof, hpin_in, hFa_dom, ?_, ?_, hφSe_act, hφAe_act,
    hAart_φS, hAart_φA, ?_, hψ_all, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact ⟨mem_formDomain_of_ouDomain ha ⟨(Canon.phiS K K' ν β hν1 hν2.le ha).1.1,
          (Canon.phiS K K' ν β hν1 hν2.le ha).2.1⟩,
        mem_formDomain_of_ouDomain ha ⟨(Canon.phiS K K' ν β hν1 hν2.le ha).1.2,
          (Canon.phiS K K' ν β hν1 hν2.le ha).2.2⟩⟩
    · exact ⟨mem_formDomain_of_ouDomain ha ⟨(Canon.phiA K K' ν β hν1 hν2.le ha).1.1,
          (Canon.phiA K K' ν β hν1 hν2.le ha).2.1⟩,
        mem_formDomain_of_ouDomain ha ⟨(Canon.phiA K K' ν β hν1 hν2.le ha).1.2,
          (Canon.phiA K K' ν β hν1 hν2.le ha).2.2⟩⟩
  · intro g; rw [Fin.sum_univ_two]; exact hPi_sum g
  · intro i; fin_cases i
    · exact hφS_bd
    · exact hφA_N
  · intro i; fin_cases i
    · exact hψS_burn
    · exact hψA_burn
  · intro H J Kg i
    have hemb : ‖embG K K' ν β H J Kg‖ ≤ P ^ (-(1 / 2 : ℝ)) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      have h1 := BurnRows.norm_embX_le (a := a) (H := H) (J := J) (Kg := Kg) hP0' v
      calc ‖embG K K' ν β H J Kg v‖ ≤ ‖v‖ / Real.sqrt P := h1
        _ = P ^ (-(1 / 2 : ℝ)) * ‖v‖ := by
            rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hP0'.le, mul_comm]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hψ_all i) hemb (norm_nonneg _) (by positivity))
  · intro i hφi
    have hci_eq : pinY0 K K' ν β M ω (toY0 (M := M) ha0' (prof K K' ν β) hP0'
        ((![(Canon.phiS K K' ν β hν1 hν2.le ha).1,
            (Canon.phiA K K' ν β hν1 hν2.le ha).1] : Fin 2 → X2Space a) i) hφi) =
        Canon.pin K K' ω ν β ((![(Canon.phiS K K' ν β hν1 hν2.le ha).1,
            (Canon.phiA K K' ν β hν1 hν2.le ha).1] : Fin 2 → X2Space a) i) := by
      rw [pinY0_toY0_eq_pinX ha0' hP0' hω hωs hpin_in hφi]
      exact (Canon.pin_eq_pinX ha hP0 hω hωs hφi.2).symm
    have hFa_dom' : R10.pairFormDomain ha0' (Fa K K' ν β) := hFa_dom
    have hχ_norm : ∀ (U : X2Space a) (hU : R10.pairFormDomain ha0' U),
        ‖toY0 (M := M) ha0' (prof K K' ν β) hP0' U hU -
          Canon.pin K K' ω ν β U • FaY0 K K' ν β M‖ ≤
        R10.y0Norm ha0' (Canon.prof K K' ν β) P M (U - Canon.pin K K' ω ν β U • Fa K K' ν β) := by
      intro U hU
      rw [FaY0_eq ha0' hP0' hFa_dom', ← toY0_smul _ hFa_dom', ← toY0_sub hU (hFa_dom'.smul _)]
      refine (norm_toY0_le (hU.sub (hFa_dom'.smul _))).trans_eq ?_
      unfold R10.y0Norm
      have hPr_E_eq : (prof K K' ν β).E = (Canon.prof K K' ν β).E :=
        (actual_prof_eq_canon_prof hc_prof).1
      have hSE : ((prof K K' ν β).SE.op : XSpace a →L[ℂ] XSpace a) = (Canon.prof K K' ν β).SE.op := by
        apply ContinuousLinearMap.ext; intro f; apply Lp.ext
        filter_upwards [(prof K K' ν β).SE.op_ae f, (Canon.prof K K' ν β).SE.op_ae f] with x h1 h2
        rw [h1, h2]
        change ((Real.sqrt ((prof K K' ν β).E x) : ℝ) : ℂ) * f x =
          ((Real.sqrt ((Canon.prof K K' ν β).E x) : ℝ) : ℂ) * f x
        rw [hPr_E_eq]
      rw [hSE]
    have hCpin_N : C_pin * (a + 1) ^ 50 / P ≤ N / P :=
      div_le_div_of_nonneg_right (mul_le_mul (by linarith [mul_nonneg (Real.sqrt_nonneg 2) hKw0])
        (pow_le_pow_right₀ ha1_pos hDN50) (by positivity) (by positivity)) hP0'.le
    fin_cases i
    · dsimp only [Matrix.cons_val_zero] at hci_eq ⊢
      rw [hci_eq]
      exact ⟨hℓS_bd.trans hCpin_N, (hχ_norm _ hφi).trans (hχS_bd.trans hCpin_N)⟩
    · dsimp only [Matrix.cons_val_one, Matrix.head_cons] at hci_eq ⊢
      rw [hci_eq]
      exact ⟨hℓA_bd.trans hCpin_N, (hχ_norm _ hφi).trans (hχA_bd.trans hCpin_N)⟩

end CanonBridge

/-! ### Section 2: Strip Ordinary Observation Package (`family_ordinary_obs_package`) -/

section OrdinaryObsPackage

/-- Per-parameter helper for the coarse trace observation bound (`hobs_low`) in
`family_ordinary_obs_package`, kept opaque to the kernel so the parent theorem checks fast. -/
private lemma ordinary_obs_low_at {K K' : ℝ → ℝ → ℝ} {ν β M N_ab N : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hM0 : 0 < M)
    (ha : 0 < famA K K' ν β) (ha1 : 1 ≤ famA K K' ν β) (hP1 : 1 ≤ famP K K' ν β)
    (hNab1 : 1 ≤ N_ab)
    (h39 : 30 * (famA K K' ν β + 1) + 9 ≤ N) (h6N : 6 * N_ab ≤ N)
    (hQ_bd : ‖QCen K K' ν β‖ ≤ N_ab)
    (hRQ_eq : ∀ z : ℂ, z ∈ nonEig (lin K K' ν β ha hν1 hν2.le) →
      RQ K K' ν β z = (res K K' ν β z).comp (QCen K K' ν β))
    (hRQ_diff : DifferentiableOn ℂ (RQ K K' ν β) {z : ℂ | |z.re| < famA K K' ν β / 64})
    (hUobs_spec : ∀ z ∈ {z : ℂ | |z.re| < famA K K' ν β / 64}, ∀ g : X2Space (famA K K' ν β),
      ∃ hU : R10.pairFormDomain ha (RQ K K' ν β z g),
        Uobs K K' ν β M z g = toY0 (M := M) ha (prof K K' ν β) (by linarith) (RQ K K' ν β z g) hU)
    (hUobs_diff : DifferentiableOn ℂ (Uobs K K' ν β M) {z : ℂ | |z.re| < famA K K' ν β / 64})
    (hspec_strip : ∃ lamS lamA : ℝ, ∀ z : ℂ, |z.re| < famA K K' ν β / 64 →
      z ∉ nonEig (lin K K' ν β ha hν1 hν2.le) → z = (lamS : ℂ) ∨ z = (lamA : ℂ))
    (hPr_E : (prof K K' ν β).E = profE K K' β ν (mZero K K' β ν))
    (F_asm : AsmFacts K K' β ν (mZero K K' β ν))
    (hco : ∀ ξ ≥ 0, Real.exp (asmW K K' β ν (mZero K K' β ν) ξ) +
      Real.exp (asmW K K' β ν (mZero K K' β ν) ξ) * asmF K K' β ν (mZero K K' β ν) ξ +
      mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ≤ 73 * famP K K' ν β ^ 2)
    (hMa : 384 * (M + |innerC0|) ≤ famA K K' ν β ^ 2)
    (hPM2 : 16 * M ^ 2 + 2 * |innerC0| ≤ famP K K' ν β) :
    ∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * famA K K' ν β →
      ‖Uobs K K' ν β M z‖ ≤ N * (famP K K' ν β * ‖RQ K K' ν β z‖ +
        √(famP K K' ν β) * ‖RQ K K' ν β z‖ ^ ((3 : ℝ) / 4)) := by
  let y := mZero K K' β ν
  let a := famA K K' ν β
  let P := famP K K' ν β
  let U_strip : Set ℂ := {z : ℂ | |z.re| < a / 64}
  have hν0 : 0 < ν := by linarith
  have hP0 : 0 < P := by linarith
  have ha1_pos : 1 ≤ a + 1 := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hcW : ContinuousOn (asmW K K' β ν y) (Ici 0) := fun x hx =>
    (F_asm.ode x hx).2.2.1.continuousAt.continuousWithinAt
  have hcf : ContinuousOn (asmF K K' β ν y) (Ici 0) := fun x hx =>
    (F_asm.ode x hx).1.continuousAt.continuousWithinAt
  have hEc : Continuous (profE K K' β ν y) :=
    Real.continuous_exp.comp (hcW.comp_continuous (continuous_id.max continuous_const) fun x => le_max_right x 0)
  have hFc : Continuous (fun x => profE K K' β ν y x * asmF K K' β ν y (max x 0)) :=
    hEc.mul (hcf.comp_continuous (continuous_id.max continuous_const) fun x => le_max_right x 0)
  have hEb : ∀ x, profE K K' β ν y x ≤ 73 * P ^ 2 := fun x => by
    have h := hco (max x 0) (le_max_right x 0)
    have := mul_pos (Real.exp_pos (asmW K K' β ν y (max x 0))) (F_asm.fpos (max x 0) (le_max_right x 0))
    show Real.exp (asmW K K' β ν y (max x 0)) ≤ 73 * P ^ 2
    linarith [F_asm.hμ.1]
  have hFb : ∀ x, profE K K' β ν y x * asmF K K' β ν y (max x 0) ≤ 73 * P ^ 2 := fun x => by
    have h := hco (max x 0) (le_max_right x 0)
    have := Real.exp_pos (asmW K K' β ν y (max x 0))
    show Real.exp (asmW K K' β ν y (max x 0)) * asmF K K' β ν y (max x 0) ≤ 73 * P ^ 2
    linarith [F_asm.hμ.1]
  have hF0 : ∀ x, 0 ≤ profE K K' β ν y x * asmF K K' β ν y (max x 0) := fun x =>
    mul_nonneg (profE_nonneg K K' β ν y x) (F_asm.fpos (max x 0) (le_max_right x 0)).le
  let Pr_tr : CoupledProfile := ⟨profE K K' β ν y,
    fun x => profE K K' β ν y x * asmF K K' β ν y (max x 0), mMu K ν y.2.2.2.1 y.2.2.1,
    hEc.measurable, hFc.measurable, 73 * P ^ 2, 73 * P ^ 2, profE_nonneg K K' β ν y, hEb, hF0, hFb⟩
  have hK_bd : Pr_tr.Vm.K + Pr_tr.Bm.K + (Pr_tr.Cm hν0).K + (Pr_tr.Rm hν0).K ≤ 512 * P ^ 2 := by
    have hμ73 : mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ≤ 73 * P ^ 2 := by
      have h := hco 0 le_rfl
      have := mul_pos (Real.exp_pos (asmW K K' β ν y 0)) (F_asm.fpos 0 le_rfl)
      have := Real.exp_pos (asmW K K' β ν y 0)
      linarith
    have hνi : ν⁻¹ ≤ 2 := (inv_le_comm₀ hν0 (by norm_num)).mpr (by linarith)
    have h1 : ν⁻¹ * (73 * P ^ 2) ≤ 2 * (73 * P ^ 2) := mul_le_mul_of_nonneg_right hνi (by positivity)
    change |mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1| + 73 * P ^ 2 + 73 * P ^ 2 +
      ν⁻¹ * (73 * P ^ 2) + ν⁻¹ * (73 * P ^ 2) ≤ 512 * P ^ 2
    rw [abs_of_pos F_asm.hμ.1]; linarith only [hμ73, h1, sq_nonneg P]
  have hL_tr : coupledLin ha hν1 hν2.le Pr_tr.Vm Pr_tr.Bm (Pr_tr.Cm hν0) (Pr_tr.Rm hν0) =
      lin K K' ν β ha hν1 hν2.le := by
    have hsp := prof_spec (K := K) (K' := K') (ν := ν) (β := β) ⟨Pr_tr, rfl, rfl, fun _ => rfl⟩
    exact LinearMap.ext fun w =>
      CentralSp.coupledOp_eq_of_eq_EFmu ha hν1 hν2.le hsp.1.symm (fun x => (hsp.2.2 x).symm)
        hsp.2.1.symm w
  have hSE_op_le : ‖((prof K K' ν β).SE.op : XSpace a →L[ℂ] XSpace a)‖ ≤ 9 * P := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    have hSE_tr : ((prof K K' ν β).SE.op : XSpace a →L[ℂ] XSpace a) = Pr_tr.SE.op :=
      prof_SE_eq hPr_E
    rw [hSE_tr]
    refine (Pr_tr.SE.op.le_opNorm u).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg u))
    refine Pr_tr.SE.norm_op_le.trans ?_
    change Real.sqrt (73 * P ^ 2) ≤ 9 * P
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hP0.le]
    have h73 : Real.sqrt 73 ≤ 9 := by
      calc Real.sqrt 73 ≤ Real.sqrt (9 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = 9 := Real.sqrt_sq (by norm_num)
    exact mul_le_mul_of_nonneg_right h73 hP0.le
  have htrace_nonEig : ∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a →
      z ∈ nonEig (lin K K' ν β ha hν1 hν2.le) →
      ‖Uobs K K' ν β M z‖ ≤ N * (P * ‖RQ K K' ν β z‖ + √P * ‖RQ K K' ν β z‖ ^ ((3 : ℝ) / 4)) := by
    intro z hzre hzNE
    have hzU : z ∈ U_strip := by
      change |z.re| < a / 64; linarith
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
    obtain ⟨hUdom, hUobs_g⟩ := hUobs_spec z hzU g
    rw [hUobs_g]
    refine (norm_toY0_le hUdom).trans ?_
    have hU_eq : RQ K K' ν β z g = res K K' ν β z (QCen K K' ν β g) := by
      rw [hRQ_eq z hzNE]; rfl
    obtain ⟨HR0, -, -, -, -⟩ := res_spec K K' ν β ha hν1 hν2.le
    let Udom : (ouDomain ha).prod (ouDomain ha) :=
      ⟨res K K' ν β z (QCen K K' ν β g), HR0.mem z hzNE (QCen K K' ν β g)⟩
    let Udom1 : ouDomain ha := ⟨Udom.1.1, Udom.2.1⟩
    let Udom2 : ouDomain ha := ⟨Udom.1.2, Udom.2.2⟩
    have hU_coe : Udom.1 = RQ K K' ν β z g := hU_eq.symm
    have hres_eq : z • Udom.1 - lin K K' ν β ha hν1 hν2.le Udom = QCen K K' ν β g :=
      HR0.right z hzNE (QCen K K' ν β g)
    rw [← hL_tr] at hres_eq
    have hQ_g : ‖QCen K K' ν β g‖ ≤ N_ab * ‖g‖ :=
      ((QCen K K' ν β).le_opNorm g).trans (mul_le_mul_of_nonneg_right hQ_bd (norm_nonneg g))
    have hg1 : ‖z • (Udom1 : XSpace a) -
        commonOp ha hν1 hν2.le Pr_tr.Vm.f Pr_tr.Vm.meas Pr_tr.Vm.K0 Pr_tr.Vm.bound Udom1 -
        Pr_tr.Bm.op (Udom2 : XSpace a)‖ ≤ N_ab * ‖g‖ := by
      have hfst := congrArg Prod.fst hres_eq
      have heq : z • (Udom1 : XSpace a) -
          commonOp ha hν1 hν2.le Pr_tr.Vm.f Pr_tr.Vm.meas Pr_tr.Vm.K0 Pr_tr.Vm.bound Udom1 -
          Pr_tr.Bm.op (Udom2 : XSpace a) = (QCen K K' ν β g).1 := by
        simpa [coupledLin, coupledOp, couplingOp, blockOp, sub_sub, Udom1, Udom2] using hfst
      rw [heq]; exact (norm_fst_le _).trans hQ_g
    have hg2 : ‖z • (Udom2 : XSpace a) - ouGen ha Udom2 -
        (Pr_tr.Cm hν0).op (Udom1 : XSpace a) - (Pr_tr.Rm hν0).op (Udom2 : XSpace a)‖ ≤
        N_ab * ‖g‖ := by
      have hsnd := congrArg Prod.snd hres_eq
      have heq : z • (Udom2 : XSpace a) - ouGen ha Udom2 -
          (Pr_tr.Cm hν0).op (Udom1 : XSpace a) - (Pr_tr.Rm hν0).op (Udom2 : XSpace a) =
          (QCen K K' ν β g).2 := by
        simpa [coupledLin, coupledOp, couplingOp, blockOp, sub_sub, add_assoc, Udom1, Udom2] using hsnd
      rw [heq]; exact (norm_snd_le _).trans hQ_g
    have hME_le : (4 * (4 * ((1 / 1024 : ℝ) * a + a + 512) + a / 2)) ^ ((1 : ℝ) / 4) ≤ 10 * (a + 1) := by
      have h1 : 4 * (4 * ((1 / 1024 : ℝ) * a + a + 512) + a / 2) ≤ (10 * (a + 1)) ^ 4 := by
        have ha4 : a + 1 ≤ (a + 1) ^ 4 := le_self_pow₀ ha1_pos (by norm_num)
        have hlin : 4 * (4 * ((1 / 1024 : ℝ) * a + a + 512) + a / 2) ≤ 10000 * (a + 1) := by
          linarith only [ha1]
        have hmul : 10000 * (a + 1) ≤ (10 * (a + 1)) ^ 4 := by
          rw [mul_pow]; norm_num; linarith only [ha4]
        exact hlin.trans hmul
      calc (4 * (4 * ((1 / 1024 : ℝ) * a + a + 512) + a / 2)) ^ ((1 : ℝ) / 4)
          ≤ ((10 * (a + 1)) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        _ = 10 * (a + 1) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have h16Q : (16 * N_ab) ^ ((1 : ℝ) / 4) ≤ 2 * N_ab := by
      have h1 : 16 * N_ab ≤ (2 * N_ab) ^ 4 := by
        have h4 : N_ab ≤ N_ab ^ 4 := le_self_pow₀ hNab1 (by norm_num)
        rw [mul_pow]; norm_num; linarith only [h4]
      calc (16 * N_ab) ^ ((1 : ℝ) / 4) ≤ ((2 * N_ab) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        _ = 2 * N_ab := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hU_norm : ‖Udom.1‖ ≤ ‖RQ K K' ν β z‖ * ‖g‖ := by
      rw [hU_coe]; exact (RQ K K' ν β z).le_opNorm g
    have hsup_le : R10.stripSup ha P M (RQ K K' ν β z g) ≤
        (30 * (a + 1) * P * ‖RQ K K' ν β z‖ + 6 * N_ab * √P * ‖RQ K K' ν β z‖ ^ ((3 : ℝ) / 4)) * ‖g‖ := by
      refine R10.stripSup_le (by positivity) fun x hx => ?_
      have hm_inv : Real.exp (a * x ^ 2 / 4) ≤ 3 * Real.sqrt P :=
        F_asm.mInv_IM_le hM0 hPM2 hMa hx.1 hx.2
      have htr := Wave2.ordinarykernelv4_trace ha1 hν1 hν2.le (by norm_num : (0 : ℝ) ≤ 1 / 1024)
        hP1 (by norm_num : (0 : ℝ) ≤ 512) (by positivity) (by norm_num : (0 : ℝ) ≤ 3)
        Pr_tr.Vm Pr_tr.Bm (Pr_tr.Cm hν0) (Pr_tr.Rm hν0) hK_bd z hzre Udom1 Udom2 hg1 hg2 hx.1 hm_inv
      have hterm2 : (16 * (N_ab * ‖g‖)) ^ ((1 : ℝ) / 4) * √P * ‖Udom.1‖ ^ ((3 : ℝ) / 4) ≤
          (2 * N_ab * √P * ‖RQ K K' ν β z‖ ^ ((3 : ℝ) / 4)) * ‖g‖ := by
        have hpowU : ‖Udom.1‖ ^ ((3 : ℝ) / 4) ≤ ‖RQ K K' ν β z‖ ^ ((3 : ℝ) / 4) * ‖g‖ ^ ((3 : ℝ) / 4) := by
          rw [← Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
          exact Real.rpow_le_rpow (norm_nonneg _) hU_norm (by norm_num)
        have hsplit : (16 * (N_ab * ‖g‖)) ^ ((1 : ℝ) / 4) = (16 * N_ab) ^ ((1 : ℝ) / 4) * ‖g‖ ^ ((1 : ℝ) / 4) := by
          rw [← mul_assoc, Real.mul_rpow (by positivity) (norm_nonneg g)]
        have hg1434 : ‖g‖ ^ ((1 : ℝ) / 4) * ‖g‖ ^ ((3 : ℝ) / 4) = ‖g‖ := by
          by_cases hg0 : ‖g‖ = 0
          · simp [hg0]
          · rw [← Real.rpow_add (lt_of_le_of_ne (norm_nonneg g) (Ne.symm hg0))]; norm_num
        calc (16 * (N_ab * ‖g‖)) ^ ((1 : ℝ) / 4) * √P * ‖Udom.1‖ ^ ((3 : ℝ) / 4)
            ≤ ((2 * N_ab) * ‖g‖ ^ ((1 : ℝ) / 4)) * √P * (‖RQ K K' ν β z‖ ^ ((3 : ℝ) / 4) * ‖g‖ ^ ((3 : ℝ) / 4)) := by
              rw [hsplit]
              exact mul_le_mul (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right h16Q (by positivity)) (Real.sqrt_nonneg P))
                hpowU (by positivity) (by positivity)
          _ = (2 * N_ab * √P * ‖RQ K K' ν β z‖ ^ ((3 : ℝ) / 4)) * (‖g‖ ^ ((1 : ℝ) / 4) * ‖g‖ ^ ((3 : ℝ) / 4)) := by ring
          _ = (2 * N_ab * √P * ‖RQ K K' ν β z‖ ^ ((3 : ℝ) / 4)) * ‖g‖ := by rw [hg1434]
      have hterm1 : (4 * (4 * ((1 / 1024 : ℝ) * a + a + 512) + a / 2)) ^ ((1 : ℝ) / 4) * P *
          ‖Udom.1‖ ≤ (10 * (a + 1) * P * ‖RQ K K' ν β z‖) * ‖g‖ := by
        calc _ ≤ (10 * (a + 1)) * P * (‖RQ K K' ν β z‖ * ‖g‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hME_le hP0.le) hU_norm (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have hpair : ∀ v : ℝ, v ≤ 3 * ((4 * (4 * ((1 / 1024 : ℝ) * a + a + 512) + a / 2)) ^ ((1 : ℝ) / 4) * P *
            ‖Udom.1‖ +
            (16 * (N_ab * ‖g‖)) ^ ((1 : ℝ) / 4) * √P * ‖Udom.1‖ ^ ((3 : ℝ) / 4)) →
          v ≤ (30 * (a + 1) * P * ‖RQ K K' ν β z‖ + 6 * N_ab * √P * ‖RQ K K' ν β z‖ ^ ((3 : ℝ) / 4)) * ‖g‖ := by
        intro v hv; linarith
      rw [← hU_coe]
      exact ⟨hpair _ htr.1, hpair _ htr.2⟩
    have hSE_le : a ^ (-(1 / 4 : ℝ)) * ‖(prof K K' ν β).SE.op (RQ K K' ν β z g).1‖ ≤
        (9 * P * ‖RQ K K' ν β z‖) * ‖g‖ := by
      have ha14 : a ^ (-(1 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha1 (by norm_num)
      have h1 : ‖(prof K K' ν β).SE.op (RQ K K' ν β z g).1‖ ≤ 9 * P * (‖RQ K K' ν β z‖ * ‖g‖) :=
        ((prof K K' ν β).SE.op.le_opNorm _).trans
          (mul_le_mul hSE_op_le ((norm_fst_le _).trans ((RQ K K' ν β z).le_opNorm g))
            (norm_nonneg _) (by positivity))
      calc a ^ (-(1 / 4 : ℝ)) * ‖(prof K K' ν β).SE.op (RQ K K' ν β z g).1‖
          ≤ 1 * (9 * P * (‖RQ K K' ν β z‖ * ‖g‖)) := mul_le_mul ha14 h1 (norm_nonneg _) zero_le_one
        _ = (9 * P * ‖RQ K K' ν β z‖) * ‖g‖ := by ring
    unfold R10.y0Norm
    calc R10.stripSup ha P M (RQ K K' ν β z g) +
            a ^ (-(1 / 4 : ℝ)) * ‖(prof K K' ν β).SE.op (RQ K K' ν β z g).1‖
        ≤ ((30 * (a + 1) + 9) * P * ‖RQ K K' ν β z‖ +
            (6 * N_ab) * √P * ‖RQ K K' ν β z‖ ^ ((3 : ℝ) / 4)) * ‖g‖ := by linarith
      _ ≤ (N * P * ‖RQ K K' ν β z‖ + N * √P * ‖RQ K K' ν β z‖ ^ ((3 : ℝ) / 4)) * ‖g‖ :=
          mul_le_mul_of_nonneg_right
            (add_le_add
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h39 hP0.le) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h6N (Real.sqrt_nonneg P))
                (Real.rpow_nonneg (norm_nonneg _) _))) (norm_nonneg g)
      _ = N * (P * ‖RQ K K' ν β z‖ + √P * ‖RQ K K' ν β z‖ ^ ((3 : ℝ) / 4)) * ‖g‖ := by ring
  intro z hzre
  obtain ⟨lamS, lamA, hsp⟩ := hspec_strip
  let sgn : ℝ := if 0 ≤ z.im then 1 else -1
  let wseq : ℕ → ℂ := fun n => z + ((sgn / ((n : ℝ) + 1) : ℝ) : ℂ) * I
  have hw_tend : Tendsto wseq atTop (𝓝 z) := by
    have hdiv : Tendsto (fun n : ℕ => sgn / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := sgn)).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun n : ℕ => ((sgn / ((n : ℝ) + 1) : ℝ) : ℂ) * I) atTop (𝓝 0) := by
      have h2 := (Complex.continuous_ofReal.continuousAt.tendsto.comp hdiv).mul_const I
      simpa only [Function.comp_def, Complex.ofReal_zero, zero_mul] using h2
    have h3 := (tendsto_const_nhds (x := z)).add h1
    simpa only [add_zero] using h3
  have hw_bd : ∀ n : ℕ, ‖Uobs K K' ν β M (wseq n)‖ ≤
      N * (P * ‖RQ K K' ν β (wseq n)‖ + √P * ‖RQ K K' ν β (wseq n)‖ ^ ((3 : ℝ) / 4)) := fun n => by
    have hre_n : |(wseq n).re| ≤ (1 / 1024 : ℝ) * a := by
      have hre_eq : (wseq n).re = z.re := by
        simp only [wseq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
      rw [hre_eq]; exact hzre
    have him_ne : (wseq n).im ≠ 0 := by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hneg : (-1 : ℝ) / ((n : ℝ) + 1) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
      simp only [wseq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, sgn]
      split_ifs with hz0
      · linarith
      · push Not at hz0; linarith
    have hNE_n : wseq n ∈ nonEig (lin K K' ν β ha hν1 hν2.le) := by
      by_contra hnot
      rcases hsp (wseq n) (by linarith) hnot with h | h
      · exact him_ne (by rw [h]; simp)
      · exact him_ne (by rw [h]; simp)
    exact htrace_nonEig (wseq n) hre_n hNE_n
  have hzU : z ∈ U_strip := by change |z.re| < a / 64; linarith
  have hU_cont : ContinuousAt (fun w => ‖Uobs K K' ν β M w‖) z :=
    (hUobs_diff.continuousOn.continuousAt ((SpecChain.isOpen_vstrip (a / 64)).mem_nhds hzU)).norm
  have hR_cont : ContinuousAt (fun w => ‖RQ K K' ν β w‖) z :=
    (hRQ_diff.continuousOn.continuousAt ((SpecChain.isOpen_vstrip (a / 64)).mem_nhds hzU)).norm
  have hrhs_cont : ContinuousAt (fun w =>
      N * (P * ‖RQ K K' ν β w‖ + √P * ‖RQ K K' ν β w‖ ^ ((3 : ℝ) / 4))) z :=
    continuousAt_const.mul
      ((continuousAt_const.mul hR_cont).add
        (continuousAt_const.mul (hR_cont.rpow_const (Or.inr (by norm_num)))))
  exact le_of_tendsto_of_tendsto (hU_cont.tendsto.comp hw_tend) (hrhs_cont.tendsto.comp hw_tend)
    (Eventually.of_forall hw_bd)

/-- Helper isolating `frozenallv4_five_family` + `canon_central_static_family` so their large
tuple types stay opaque to `family_ordinary_obs_package`. -/
private lemma family_strip_64_data {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') :
    ∃ ε_five : ℝ, 0 < ε_five ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_five →
        ∃ (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (β_64 : ℝ),
          ∀ β ≥ β_64, ∀ (ha : 0 < famA K K' ν β),
            let a := famA K K' ν β
            sphere (0 : ℂ) (a / 32) ⊆ nonEig (lin K K' ν β ha hν1 hν2.le) →
            (∃ lamS lamA : ℝ, ∀ z : ℂ, |z.re| < a / 64 →
              z ∉ nonEig (lin K K' ν β ha hν1 hν2.le) → z = (lamS : ℂ) ∨ z = (lamA : ℂ)) ∧
            sphere (0 : ℂ) (a / 64) ⊆ nonEig (lin K K' ν β ha hν1 hν2.le) ∧
            rieszP (res K K' ν β) 0 (a / 64) = PiCen K K' ν β := by
  obtain ⟨ε_five, hε_five, hfive_all⟩ := SpecChain.frozenallv4_five_family hF
  refine ⟨ε_five, hε_five, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨hν1, hν2, _, _, _, _, _, _, β_five, _, _, _, _, _, _, _, _, lamS_5, lamA_5, lam1_5, lam2_5, lamF_5, _, _, _, _, hfive_fam⟩ :=
    hfive_all hL1 hL2
  obtain ⟨_, _, _, _, _, _, β_st, hst⟩ := Canon.canon_central_static_family hF hν1 hν2
  refine ⟨hν1, hν2, max β_five β_st, fun β hβ ha hSph32 => ?_⟩
  have hβ_five : β_five ≤ β := (le_max_left _ _).trans hβ
  have hβ_st : β_st ≤ β := (le_max_right _ _).trans hβ
  let a := famA K K' ν β
  obtain ⟨_, hst_β⟩ := hst β hβ_st
  obtain ⟨ha800, hc_prof, _, _, _, _, _, _, _, _,
    _, hlamS_1, _, hlamA_1, _, _, _, _, _, _, _, _, _, _, huniqC, -⟩ := hst_β ha
  have hL_canon := actual_lin_eq_canon_L hν1 hν2.le ha hc_prof
  have ha800' : 800 ≤ a := ha800
  have hspec_strip : ∃ lamS lamA : ℝ, ∀ z : ℂ, |z.re| < a / 64 →
      z ∉ nonEig (lin K K' ν β ha hν1 hν2.le) → z = (lamS : ℂ) ∨ z = (lamA : ℂ) := by
    obtain ⟨_, Pr_5, R_5, hPE_5, hPμ_5, hPF_5, HR_5, _, _, _, _, _, h12, h2F, hexh,
      _, _, _, _, _, _, _, _, _, hd1, -⟩ := hfive_fam β hβ_five
    obtain ⟨_, hNE_5, -⟩ := res_eq_of_isResolventOn ha hν1 hν2.le hPE_5 hPμ_5 hPF_5 HR_5
    have hlam1_gt : a / 2 < lam1_5 β := by
      have hd1' : dist (lam1_5 β : ℂ) (a : ℂ) < a / 8 := hd1
      rw [dist_eq_norm] at hd1'
      have h1 : (lam1_5 β : ℂ) - (a : ℂ) = ((lam1_5 β - a : ℝ) : ℂ) := by push_cast; ring
      rw [h1, Complex.norm_real, Real.norm_eq_abs] at hd1'
      linarith [(abs_lt.mp hd1').1]
    refine ⟨lamS_5 β, lamA_5 β, fun z hz hnot => ?_⟩
    have hnot5 := mt (Set.ext_iff.mp hNE_5 z).mp hnot
    have hre : -(a / 32) ≤ z.re := by linarith [(abs_lt.mp hz).1]
    rcases (hexh z hre).mp hnot5 with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exfalso; rw [h, Complex.ofReal_re] at hz; linarith [(abs_lt.mp hz).2]
    · exfalso; rw [h, Complex.ofReal_re] at hz; linarith [(abs_lt.mp hz).2, h12]
    · exfalso; rw [h, Complex.ofReal_re] at hz; linarith [(abs_lt.mp hz).2, h12, h2F]
  have hSph64 : sphere (0 : ℂ) (a / 64) ⊆ nonEig (lin K K' ν β ha hν1 hν2.le) := by
    intro z hz
    rw [mem_sphere, dist_zero_right] at hz
    rw [hL_canon]
    intro u hu
    by_contra hne
    have hlt32 : ‖z‖ < 1 / 32 * Canon.a K K' ν β := by
      change ‖z‖ < 1 / 32 * a; linarith
    rcases huniqC u z hne hu hlt32 with h | h
    · rw [h, Complex.norm_real, Real.norm_eq_abs] at hz; linarith [hlamS_1, ha800']
    · rw [h, Complex.norm_real, Real.norm_eq_abs] at hz; linarith [hlamA_1, ha800']
  have hP64_eq : rieszP (res K K' ν β) 0 (a / 64) = PiCen K K' ν β := by
    obtain ⟨HR0, hRd0, hOpen0, hCpt0, -⟩ := res_spec K K' ν β ha hν1 hν2.le
    symm
    refine BurnRows.rieszP_eq_of_no_eigenvalues_annulus HR0 hOpen0 hRd0 hCpt0
      (by positivity) (by linarith) hSph64 hSph32 fun u lam hu hTu hlam32 => ?_
    rw [hL_canon] at hTu
    have hlt32 : ‖lam‖ < 1 / 32 * Canon.a K K' ν β := by
      change ‖lam‖ < 1 / 32 * a; linarith
    rcases huniqC u lam hu hTu hlt32 with h | h
    · rw [h, Complex.norm_real, Real.norm_eq_abs]; linarith [hlamS_1, ha800']
    · rw [h, Complex.norm_real, Real.norm_eq_abs]; linarith [hlamA_1, ha800']
  exact ⟨hspec_strip, hSph64, hP64_eq⟩

set_option maxHeartbeats 1600000 in
/-- **Uniform ordinary observation package** on the constructed family:
provides `Uobs` holomorphicity and derivative ODE on `{|Re z| < a / 64}`, the coarse trace
observation bound `‖Uobs z‖ ≤ N (P ‖RQ z‖ + √P ‖RQ z‖^{3/4})` on `{|Re z| ≤ (1/1024) a}`,
the high-frequency observation bound `‖Uobs z‖ ≤ N √P (a + |z.im|)^{-3/4}` for `7200 P² ≤ a + |z.im|`,
plus `‖RQ z‖`, `‖RQ z ∘ burnOp‖`, `‖Fa‖_{X²}`, `‖FaY0‖`, `‖pinY0‖`, `‖burnOp‖`, and `‖embG‖` bounds. -/
theorem family_ordinary_obs_package {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {M : ℝ} {ω : ℝ → ℝ} (hM0 : 0 < M)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ ε_star : ℝ, 0 < ε_star ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
        ∃ (_hν1 : 1 / 2 ≤ ν) (_hν2 : ν < 1),
        ∃ KN : ℝ, ∃ DN : ℕ, ∃ β₀ : ℝ, 1 ≤ KN ∧
          ∀ β ≥ β₀,
            ∃ (_ha : 0 < famA K K' ν β) (_hP0 : 0 < famP K K' ν β),
              let a := famA K K' ν β
              let P := famP K K' ν β
              let U_strip : Set ℂ := {z : ℂ | |z.re| < a / 64}
              let N := KN * (a + 1) ^ DN
              1 ≤ a ∧ 1 ≤ P ∧ 2 * a ≤ P ∧
              IsOpen U_strip ∧
              (∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a → z ∈ U_strip) ∧
              (∀ z ∈ U_strip, HasDerivAt (RQ K K' ν β) (-(RQ K K' ν β z * RQ K K' ν β z)) z) ∧
              (∀ z ∈ U_strip,
                HasDerivAt (Uobs K K' ν β M) (-((Uobs K K' ν β M z).comp (RQ K K' ν β z))) z) ∧
              DifferentiableOn ℂ (RQ K K' ν β) U_strip ∧
              DifferentiableOn ℂ (Uobs K K' ν β M) U_strip ∧
              ‖pinY0 K K' ν β M ω‖ ≤ N / P ∧
              ‖Fa K K' ν β‖ ≤ N * P ∧
              ‖FaY0 K K' ν β M‖ ≤ N * P ∧
              ‖burnOp K K' ν β‖ ≤ N * P ∧
              (∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a → a + |z.im| ≤ 7200 * P ^ 2 →
                ‖RQ K K' ν β z‖ ≤ N * (a + |z.im|) ^ (-(3 : ℝ) / 4)) ∧
              (∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a → 7200 * P ^ 2 ≤ a + |z.im| →
                ‖RQ K K' ν β z‖ ≤ N * (a + |z.im|) ^ (-(1 : ℝ))) ∧
              (∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a → a + |z.im| ≤ 7200 * P ^ 2 →
                ‖(RQ K K' ν β z).comp (burnOp K K' ν β)‖ ≤ N * (a + |z.im|) ^ (-(1 : ℝ) / 2)) ∧
              (∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a → 7200 * P ^ 2 ≤ a + |z.im| →
                ‖(RQ K K' ν β z).comp (burnOp K K' ν β)‖ ≤ N * P * (a + |z.im|) ^ (-(1 : ℝ))) ∧
              (∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a → a + |z.im| ≤ 7200 * P ^ 2 →
                ‖Uobs K K' ν β M z‖ ≤ N * (P * ‖RQ K K' ν β z‖ + √P * ‖RQ K K' ν β z‖ ^ ((3 : ℝ) / 4))) ∧
              (∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a → 7200 * P ^ 2 ≤ a + |z.im| →
                ‖Uobs K K' ν β M z‖ ≤ N * √P * (a + |z.im|) ^ (-(3 : ℝ) / 4)) := by
  obtain ⟨ε_ab, hε_ab, hab_all⟩ := family_strip_ambient_burning hF
  obtain ⟨ε_five, hε_five, h64_all⟩ := family_strip_64_data hF
  obtain ⟨β_hinv, hhinv_fam⟩ := highv4_inverse_family hF hM0
  obtain ⟨β_hco, hhco_fam⟩ := high_coefficients_family hF
  obtain ⟨C_FaX, hCFaX0, β_FaX, hFaX_fam⟩ := norm_Fa_le_family hF
  obtain ⟨β_Z, hZ_fam⟩ := mZero_spec hF
  obtain ⟨β_R, hR_fam⟩ := rel_facts hF
  refine ⟨min ε_ab ε_five, lt_min hε_ab hε_five, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨hν1, hν2, KN_ab, DN_ab, β_ab, hKNab1, hab_fam⟩ :=
    hab_all hL1 (hL2.trans_le (add_le_add le_rfl (min_le_left _ _)))
  obtain ⟨_, _, β_64, h64_fam⟩ :=
    h64_all hL1 (hL2.trans_le (add_le_add le_rfl (min_le_right _ _)))
  obtain ⟨C_FaY, C_pin_c, β_rf, hCFaY0, hCpinc0, hrf_fam⟩ :=
    BurnRows.refCol_y0_pin_family hF hν1 hν2.le (M₁ := max M 1) (le_max_right _ _) hω hωs hd₀
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨β_hi_a, hhi_a⟩ := Filter.eventually_atTop.1
    ((famA_tendsto_atTop hF hνI).eventually_ge_atTop (max 100 (Real.sqrt (384 * (M + |innerC0|)) + 1)))
  -- Uniform polynomial amplitude constant absorbing all trace, high-freq, Fa, pin, and strip bounds
  -- (kept opaque via `obtain` so `whnf` never unfolds sums/powers in the final `refine`)
  obtain ⟨KN_tr, hKN_tr_def⟩ : ∃ x : ℝ, x = 30 * KN_ab + 250 * KN_ab + C_FaX + C_FaY + C_pin_c + 100 := ⟨_, rfl⟩
  obtain ⟨DN_tr, hDN_tr_def⟩ : ∃ d : ℕ, d = DN_ab + 2 := ⟨_, rfl⟩
  have hKNtr1 : 1 ≤ KN_tr := by linarith only [hKN_tr_def, hKNab1, hCFaX0, hCFaY0, hCpinc0]
  have hKNab_le : KN_ab ≤ KN_tr := by linarith only [hKN_tr_def, hKNab1, hCFaX0, hCFaY0, hCpinc0]
  have hCFaX_le : C_FaX ≤ KN_tr := by linarith only [hKN_tr_def, hKNab1, hCFaX0, hCFaY0, hCpinc0]
  have hCFaY_le : C_FaY ≤ KN_tr := by linarith only [hKN_tr_def, hKNab1, hCFaX0, hCFaY0, hCpinc0]
  have hCpinc_le : C_pin_c ≤ KN_tr := by linarith only [hKN_tr_def, hKNab1, hCFaX0, hCFaY0, hCpinc0]
  have h39_le : (39 : ℝ) ≤ KN_tr := by linarith only [hKN_tr_def, hKNab1, hCFaX0, hCFaY0, hCpinc0]
  have h6KN_le : 6 * KN_ab ≤ KN_tr := by linarith only [hKN_tr_def, hKNab1, hCFaX0, hCFaY0, hCpinc0]
  have h246KN_le : 246 * KN_ab ≤ KN_tr := by linarith only [hKN_tr_def, hKNab1, hCFaX0, hCFaY0, hCpinc0]
  have hDN_le : DN_ab ≤ DN_tr := by omega
  have hDN_ge1 : 1 ≤ DN_tr := by omega
  let β_M : ℝ := max (16 * M ^ 2 + 2 * |innerC0|) (Real.exp (384 * (M + |innerC0|) + 6))
  refine ⟨hν1, hν2, KN_tr, DN_tr,
    max (max (max β_ab β_64) (max β_hinv β_hco))
        (max (max β_FaX β_rf) (max (max β_Z β_R) (max β_hi_a β_M))),
    hKNtr1, fun β hβ => ?_⟩
  have hβ1 : max (max β_ab β_64) (max β_hinv β_hco) ≤ β := (le_max_left _ _).trans hβ
  have hβ2 : max (max β_FaX β_rf) (max (max β_Z β_R) (max β_hi_a β_M)) ≤ β :=
    (le_max_right _ _).trans hβ
  have hβ_ab : β_ab ≤ β := (le_max_left _ _).trans ((le_max_left _ _).trans hβ1)
  have hβ_64 : β_64 ≤ β := (le_max_right _ _).trans ((le_max_left _ _).trans hβ1)
  have hβ_hinv : β_hinv ≤ β := (le_max_left _ _).trans ((le_max_right _ _).trans hβ1)
  have hβ_hco : β_hco ≤ β := (le_max_right _ _).trans ((le_max_right _ _).trans hβ1)
  have hβ_FaX : β_FaX ≤ β := (le_max_left _ _).trans ((le_max_left _ _).trans hβ2)
  have hβ_rf : β_rf ≤ β := (le_max_right _ _).trans ((le_max_left _ _).trans hβ2)
  have hβ_Z : β_Z ≤ β := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ2))
  have hβ_R : β_R ≤ β := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ2))
  have hβ_hia : β_hi_a ≤ β :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ2))
  have hβ_M : β_M ≤ β :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ2))
  obtain ⟨ha, ha1, hP1, haP, h2aP, hSph32, hU_out, hRQ_eq, hRQ_diff, hRQ_deriv,
    hPi_bd, hQ_bd, hburn_bd, hRQ_lo, hRQ_hi, hburn_lo, hburn_hi, -, -, -⟩ := hab_fam β hβ_ab
  let y := mZero K K' β ν
  let a := famA K K' ν β
  let P := famP K K' ν β
  let U_strip : Set ℂ := {z : ℂ | |z.re| < a / 64}
  let N_ab := KN_ab * (a + 1) ^ DN_ab
  let N := KN_tr * (a + 1) ^ DN_tr
  have hP0 : 0 < P := by linarith
  have ha1_pos : 1 ≤ a + 1 := by linarith
  have hNab1 : 1 ≤ N_ab := one_le_mul_of_one_le_of_one_le hKNab1 (one_le_pow₀ ha1_pos)
  have hNab_le_N : N_ab ≤ N :=
    mul_le_mul hKNab_le (pow_le_pow_right₀ ha1_pos hDN_le) (by positivity) (by positivity)
  -- `highv4_inverse_family` package
  obtain ⟨_, Pr_hi, SE_hi, hPE_hi, hPF_hi, hPμ_hi, hSE_hi, R_hi, HR_hi, hhi_z⟩ :=
    hhinv_fam β hβ_hinv ν hνI
  obtain ⟨_, hNE_hi, hR_hi⟩ :=
    res_eq_of_isResolventOn ha hν1 hν2.le hPE_hi hPμ_hi hPF_hi HR_hi
  have hPr_E : (prof K K' ν β).E = profE K K' β ν y :=
    (prof_spec ⟨Pr_hi, hPE_hi, hPμ_hi, hPF_hi⟩).1
  have hSE_eq : (SE_hi.op : XSpace a →L[ℂ] XSpace a) = (prof K K' ν β).SE.op := by
    refine ContinuousLinearMap.ext fun u => Lp.ext ?_
    filter_upwards [SE_hi.op_ae u, (prof K K' ν β).SE.op_ae u] with x hx1 hx2
    rw [hx1, hx2, hSE_hi x]
    exact congrArg (fun r : ℝ => (r : ℂ) * u x) (congrArg (fun f : ℝ → ℝ => Real.sqrt (f x)) hPr_E.symm)
  obtain ⟨hspec_strip, hSph64, hP64_eq⟩ := h64_fam β hβ_64 ha hSph32
  -- High-frequency `y0Norm` bound from `highv4_inverse_family`
  have hhi_y0 : ∀ z : ℂ, 3600 * P ^ 2 ≤ |z.im| → |z.re| ≤ |z.im| / 4 →
      z ∈ nonEig (lin K K' ν β ha hν1 hν2.le) ∧
      ∀ g : X2Space a,
        R10.stripSup ha P M (res K K' ν β z g) ≤ 51 * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖g‖ ∧
        R10.y0Norm ha (prof K K' ν β) P M (res K K' ν β z g) ≤
          123 * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖g‖ := by
    intro z hzim hzre
    obtain ⟨hz_hi, _, hvg⟩ := hhi_z z hzim hzre
    have hzL : z ∈ nonEig (lin K K' ν β ha hν1 hν2.le) := by rwa [← hNE_hi]
    have hReq := hR_hi z hzL
    refine ⟨hzL, fun g => ?_⟩
    obtain ⟨_, _, hpt, hse⟩ := hvg g
    rw [hReq] at hpt hse
    have hsup : R10.stripSup ha P M (res K K' ν β z g) ≤
        51 * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖g‖ :=
      R10.stripSup_le (by positivity) fun x hx => hpt x hx.1 hx.2
    change a ^ (-(1 / 4 : ℝ)) * ‖(SE_hi.op : XSpace a →L[ℂ] XSpace a) (res K K' ν β z g).1‖ ≤
      72 * Real.sqrt P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖g‖ at hse
    rw [hSE_eq] at hse
    refine ⟨hsup, ?_⟩
    unfold R10.y0Norm
    dsimp only [a] at hse
    linarith
  have hz0_im : ((((3600 * P ^ 2 : ℝ) : ℂ) * I)).im = 3600 * P ^ 2 := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have hz0_re : ((((3600 * P ^ 2 : ℝ) : ℂ) * I)).re = 0 := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have hz0_hi := hhi_y0 (((3600 * P ^ 2 : ℝ) : ℂ) * I)
    (by rw [hz0_im, abs_of_pos (by positivity)])
    (by rw [hz0_re, hz0_im, abs_zero, abs_of_pos (by positivity)]; positivity)
  -- `Uobs` characterization & derivative ODE on `U_strip` via `ActualK2.Uobs_PiCenY0_strip`
  obtain ⟨hUobs_spec, hUobs_deriv, hUobs_diff, -⟩ :=
    Uobs_PiCenY0_strip ha hν1 hν2 hP0 hSph32 hSph64 hP64_eq hU_out hspec_strip hz0_hi.1
      (by positivity : 0 ≤ 51 * Real.sqrt P * (3600 * P ^ 2) ^ (-(3 / 4 : ℝ)))
      (fun g => by
        have h1 := (hz0_hi.2 g).1
        rw [hz0_im, abs_of_pos (by positivity)] at h1
        exact h1)
  -- `Fa`, `FaY0`, `pinY0` bounds
  have hFaX_bd : ‖Fa K K' ν β‖ ≤ N * P := by
    have h1 := hFaX_fam β hβ_FaX ν hνI
    exact h1.trans (mul_le_mul_of_nonneg_right
      (hCFaX_le.trans (le_mul_of_one_le_right (by linarith only [hKNtr1]) (one_le_pow₀ ha1_pos))) hP0.le)
  obtain ⟨_, _, _, -, -, -, -, -, -, -, -, -, -, -, _, hpin_c_le, hFa_dom_rf, hFa_y0_M1⟩ :=
    hrf_fam β hβ_rf
  have hpin_bd : ‖pinY0 K K' ν β M ω‖ ≤ N / P := by
    have h1 := (norm_pinY0_le (M := M) hP0 hω hωs).trans (div_le_div_of_nonneg_right hpin_c_le hP0.le)
    refine h1.trans (div_le_div_of_nonneg_right ?_ hP0.le)
    exact hCpinc_le.trans (le_mul_of_one_le_right (by linarith only [hKNtr1]) (one_le_pow₀ ha1_pos))
  have hFaY_bd : ‖FaY0 K K' ν β M‖ ≤ N * P := by
    rw [FaY0_eq ha hP0 hFa_dom_rf]
    refine (norm_toY0_le hFa_dom_rf).trans ?_
    have hM_le : M ≤ max M 1 := le_max_left M 1
    have hlogP0 : 0 ≤ Real.log P := Real.log_nonneg hP1
    have hsub : R10.obsStrip P M ⊆ R10.obsStrip P (max M 1) := fun x hx =>
      ⟨hx.1, hx.2.trans (mul_le_mul_of_nonneg_right hM_le hlogP0)⟩
    have hsup_mono : R10.stripSup ha P M (Fa K K' ν β) ≤ R10.stripSup ha P (max M 1) (Fa K K' ν β) :=
      R10.stripSup_le (R10.stripSup_nonneg _ _ _ _) fun x hx =>
        ⟨R10.norm_ouRep_fst_le_stripSup hP0 hFa_dom_rf (hsub hx),
         R10.norm_ouRep_snd_le_stripSup hP0 hFa_dom_rf (hsub hx)⟩
    have hy0_mono : R10.y0Norm ha (prof K K' ν β) P M (Fa K K' ν β) ≤
        R10.y0Norm ha (prof K K' ν β) P (max M 1) (Fa K K' ν β) := by
      unfold R10.y0Norm; linarith
    refine (hy0_mono.trans (hFa_y0_M1 (prof K K' ν β) hPr_E)).trans ?_
    exact mul_le_mul_of_nonneg_right
      (hCFaY_le.trans (le_mul_of_one_le_right (by linarith only [hKNtr1]) (one_le_pow₀ ha1_pos))) hP0.le
  -- Coarse trace observation bound `hobs_low` via opaque helper `ordinary_obs_low_at`
  have hobs_low : ∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a → a + |z.im| ≤ 7200 * P ^ 2 →
      ‖Uobs K K' ν β M z‖ ≤ N * (P * ‖RQ K K' ν β z‖ + √P * ‖RQ K K' ν β z‖ ^ ((3 : ℝ) / 4)) := by
    obtain ⟨hy, hy0⟩ := hZ_fam β hβ_Z ν hνI
    obtain ⟨F_asm, _⟩ := hR_fam β hβ_R ν hνI _ hy hy0
    obtain ⟨hco, -, -⟩ := hhco_fam β hβ_hco ν hνI
    have ha_big : max 100 (Real.sqrt (384 * (M + |innerC0|)) + 1) ≤ a := hhi_a β hβ_hia
    have hMa : 384 * (M + |innerC0|) ≤ a ^ 2 := by
      have h1 : Real.sqrt (384 * (M + |innerC0|)) ≤ a := by linarith [le_max_right 100 (Real.sqrt (384 * (M + |innerC0|)) + 1)]
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by positivity)] at h2
    have hPM2 : 16 * M ^ 2 + 2 * |innerC0| ≤ P := by
      have hPβ : β ≤ P := by
        have h1 : -(4 * β) ≤ P - β * a := (abs_le.mp F_asm.hPβ).1
        have h2 : β * 50000 ≤ β * a := mul_le_mul_of_nonneg_left F_asm.ha F_asm.hβ.le
        linarith
      exact ((le_max_left _ _).trans hβ_M).trans hPβ
    have h39 : 30 * (a + 1) + 9 ≤ N := by
      have h1 : 30 * (a + 1) + 9 ≤ 39 * (a + 1) := by linarith only [ha1]
      have h3 : (a + 1) ≤ (a + 1) ^ DN_tr := le_self_pow₀ ha1_pos (by omega)
      calc 30 * (a + 1) + 9 ≤ 39 * (a + 1) := h1
        _ ≤ KN_tr * (a + 1) ^ DN_tr := mul_le_mul h39_le h3 (by positivity) (by positivity)
    have h6N : 6 * N_ab ≤ N := by
      calc 6 * N_ab = (6 * KN_ab) * (a + 1) ^ DN_ab := by unfold N_ab; ring
        _ ≤ KN_tr * (a + 1) ^ DN_tr :=
            mul_le_mul h6KN_le (pow_le_pow_right₀ ha1_pos hDN_le) (by positivity) (by positivity)
    intro z hzre _
    exact ordinary_obs_low_at hν1 hν2 hM0 ha ha1 hP1 hNab1 h39 h6N hQ_bd hRQ_eq hRQ_diff
      hUobs_spec hUobs_diff hspec_strip hPr_E F_asm hco hMa hPM2 z hzre
  -- High-frequency observed bound `hobs_high`
  have hobs_high : ∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a → 7200 * P ^ 2 ≤ a + |z.im| →
      ‖Uobs K K' ν β M z‖ ≤ N * √P * (a + |z.im|) ^ (-(3 : ℝ) / 4) := by
    intro z hzre hR
    have haP2 : a ≤ P ^ 2 := by
      calc a ≤ P := by linarith only [h2aP, ha]
        _ = P * 1 := (mul_one P).symm
        _ ≤ P * P := mul_le_mul_of_nonneg_left hP1 hP0.le
        _ = P ^ 2 := (sq P).symm
    have hzim : 3600 * P ^ 2 ≤ |z.im| := by linarith
    have hzre_im : |z.re| ≤ |z.im| / 4 := by linarith
    have hR_le_2im : a + |z.im| ≤ 2 * |z.im| := by linarith
    have hzU : z ∈ U_strip := by change |z.re| < a / 64; linarith
    obtain ⟨hzNE, hhi_g⟩ := hhi_y0 z hzim hzre_im
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
    obtain ⟨hUdom, hUobs_g⟩ := hUobs_spec z hzU g
    rw [hUobs_g]
    refine (norm_toY0_le hUdom).trans ?_
    have hU_eq : RQ K K' ν β z g = res K K' ν β z (QCen K K' ν β g) := by
      rw [hRQ_eq z hzNE]; rfl
    rw [hU_eq]
    have hhi2 := (hhi_g (QCen K K' ν β g)).2
    rw [show -(3 / 4 : ℝ) = -(3 : ℝ) / 4 by ring] at hhi2
    refine hhi2.trans ?_
    have hQ_g : ‖QCen K K' ν β g‖ ≤ N_ab * ‖g‖ :=
      ((QCen K K' ν β).le_opNorm g).trans (mul_le_mul_of_nonneg_right hQ_bd (norm_nonneg g))
    have him_pow : |z.im| ^ (-(3 : ℝ) / 4) ≤ 2 * (a + |z.im|) ^ (-(3 : ℝ) / 4) := by
      have him0 : 0 < |z.im| := lt_of_lt_of_le (by positivity) hzim
      have h234 : (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 := by
        calc (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      have h1 : (2 * |z.im|) ^ (-(3 : ℝ) / 4) ≤ (a + |z.im|) ^ (-(3 : ℝ) / 4) := by
        rw [show -(3 : ℝ) / 4 = -((3 : ℝ) / 4) by ring, Real.rpow_neg (by positivity),
          Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_le_rpow (by positivity) hR_le_2im (by norm_num))
      rw [Real.mul_rpow (by norm_num) him0.le] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((3 : ℝ) / 4))
      rw [← mul_assoc, ← Real.rpow_add two_pos, show (3 : ℝ) / 4 + -(3 : ℝ) / 4 = 0 by ring,
        Real.rpow_zero, one_mul] at hmul
      exact hmul.trans (mul_le_mul_of_nonneg_right h234 (Real.rpow_nonneg (by positivity) _))
    have h246 : 246 * N_ab ≤ N := by
      calc 246 * N_ab = (246 * KN_ab) * (a + 1) ^ DN_ab := by unfold N_ab; ring
        _ ≤ KN_tr * (a + 1) ^ DN_tr :=
            mul_le_mul h246KN_le (pow_le_pow_right₀ ha1_pos hDN_le) (by positivity) (by positivity)
    calc 123 * Real.sqrt P * |z.im| ^ (-(3 : ℝ) / 4) * ‖QCen K K' ν β g‖
        ≤ 123 * Real.sqrt P * (2 * (a + |z.im|) ^ (-(3 : ℝ) / 4)) * (N_ab * ‖g‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left him_pow (by positivity)) hQ_g
            (norm_nonneg _) (by positivity)
      _ = (246 * N_ab) * Real.sqrt P * (a + |z.im|) ^ (-(3 : ℝ) / 4) * ‖g‖ := by ring
      _ ≤ N * Real.sqrt P * (a + |z.im|) ^ (-(3 : ℝ) / 4) * ‖g‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h246 (Real.sqrt_nonneg P))
            (Real.rpow_nonneg (by positivity) _)) (norm_nonneg g)
  -- Assemble final package
  refine ⟨ha, hP0, ?_⟩
  refine ⟨ha1, hP1, h2aP, SpecChain.isOpen_vstrip (a / 64), ?_, hRQ_deriv, hUobs_deriv,
    hRQ_diff, hUobs_diff, hpin_bd, hFaX_bd, hFaY_bd, ?_, ?_, ?_, ?_, ?_, hobs_low, hobs_high⟩
  · intro z hz; change |z.re| < a / 64; linarith only [hz, ha]
  · exact hburn_bd.trans (mul_le_mul_of_nonneg_right hNab_le_N hP0.le)
  · intro z hz _
    rw [show -(3 : ℝ) / 4 = -(3 / 4 : ℝ) by ring]
    exact (hRQ_lo z (by linarith only [hz, ha])).trans
      (mul_le_mul_of_nonneg_right hNab_le_N (Real.rpow_nonneg (by positivity) _))
  · intro z hz hR
    rw [Real.rpow_neg_one, ← div_eq_mul_inv]
    exact (hRQ_hi z (by linarith only [hz, ha]) hR).trans
      (div_le_div_of_nonneg_right hNab_le_N (by positivity))
  · intro z hz hR
    rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring]
    exact (hburn_lo z hz hR).trans
      (mul_le_mul_of_nonneg_right hNab_le_N (Real.rpow_nonneg (by positivity) _))
  · intro z hz hR
    rw [Real.rpow_neg_one, ← div_eq_mul_inv]
    exact (hburn_hi z hz hR).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hNab_le_N hP0.le) (by positivity))

end OrdinaryObsPackage

/-! ### Section 3: Uniform-Constant Bands and `ordinarykernelv4:bands` Headline Theorem -/

section OrdinaryBands

/-- Explicit uniform band constant for `ordinarykernelv4:bands` (independent of `a, P, ϖ, N`). -/
noncomputable def ordinaryBandConst (c₂ Cstar : ℝ) (j : ℕ) : ℝ :=
  (3 + c₂) * ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ j * (j.factorial : ℝ) * (4 : ℝ) ^ (j + 1) *
    (1 + Cstar ^ ((3 : ℝ) / 16))

lemma ordinaryBandConst_pos {c₂ Cstar : ℝ} (hc₂ : 0 < c₂) (hCs : 0 < Cstar) (j : ℕ) :
    0 < ordinaryBandConst c₂ Cstar j := by
  unfold ordinaryBandConst; positivity

set_option maxHeartbeats 1600000 in
/-- **Uniform-constant version of `Wave2.ordinarykernelv4_bands`**:
gives the exact explicit constant `ordinaryBandConst c₂ Cstar j` (completely independent of
`a, P, ϖ, N`) so constants stay strictly outside `∀ β ≥ β₀, ∀ ϖ`. -/
lemma ordinarykernelv4_bands_uniform
    {𝒳 Y₀ : Type*} [NormedAddCommGroup 𝒳] [NormedSpace ℂ 𝒳]
    [NormedAddCommGroup Y₀] [NormedSpace ℂ Y₀] [CompleteSpace Y₀]
    {a b P ϖ c₂ Cstar N : ℝ}
    (ha : 1 ≤ a) (hP : 1 ≤ P) (hb : b ≤ 1 / 4) (hϖa : 2 * a ≤ ϖ) (hϖ2 : ϖ ≤ c₂ * P)
    (hCs : 0 < Cstar) (hN : 1 ≤ N)
    {U : Set ℂ} (hU : IsOpen U) (hU_sub : ∀ z : ℂ, |z.re| ≤ b * a → z ∈ U)
    (RQ : ℂ → 𝒳 →L[ℂ] 𝒳) (U_obs : ℂ → 𝒳 →L[ℂ] Y₀)
    (hRQ_d : ∀ z ∈ U, HasDerivAt RQ (-(RQ z * RQ z)) z)
    (hU_d : ∀ z ∈ U, HasDerivAt U_obs (-((U_obs z).comp (RQ z))) z)
    (ℓ : Y₀ →L[ℂ] ℂ) (Fa : Y₀)
    (hℓ : ‖ℓ‖ ≤ N / P) (hFa : ‖Fa‖ ≤ N * P)
    (hRQ_low : ∀ z : ℂ, |z.re| ≤ b * a → a + |z.im| ≤ Cstar * P ^ 2 →
      ‖RQ z‖ ≤ N * (a + |z.im|) ^ (-(3 : ℝ) / 4))
    (hRQ_high : ∀ z : ℂ, |z.re| ≤ b * a → Cstar * P ^ 2 ≤ a + |z.im| →
      ‖RQ z‖ ≤ N * (a + |z.im|) ^ (-(1 : ℝ)))
    (hobs_low : ∀ z : ℂ, |z.re| ≤ b * a → a + |z.im| ≤ Cstar * P ^ 2 →
      ‖U_obs z‖ ≤ N * (P * ‖RQ z‖ + √P * ‖RQ z‖ ^ ((3 : ℝ) / 4)))
    (hobs_high : ∀ z : ℂ, |z.re| ≤ b * a → Cstar * P ^ 2 ≤ a + |z.im| →
      ‖U_obs z‖ ≤ N * √P * (a + |z.im|) ^ (-(3 : ℝ) / 4)) :
    let V : Set ℂ := U ∩ {z : ℂ | -(ϖ / 2) < z.re}
    let pinM : ℂ → 𝒳 →L[ℂ] ℂ := fun z => ℓ.comp (U_obs z)
    let kM : ℂ → 𝒳 →L[ℂ] ℂ := fun z => ((ϖ : ℂ) / (z + (ϖ : ℂ))) • pinM z
    let vM : ℂ → 𝒳 →L[ℂ] ℂ := fun z => (z * (ϖ : ℂ) / (z + (ϖ : ℂ))) • pinM z
    let WM : ℂ → 𝒳 →L[ℂ] Y₀ := fun z => U_obs z - (kM z).smulRight Fa
    IsOpen V ∧
    (∀ z : ℂ, |z.re| ≤ b * a → z ∈ V) ∧
    DifferentiableOn ℂ WM V ∧ DifferentiableOn ℂ kM V ∧ DifferentiableOn ℂ vM V ∧
    DifferentiableOn ℂ pinM V ∧
    ∀ j : ℕ, ∀ z : ℂ, |z.re| ≤ b * a →
      let R := a + |z.im|
      (R ≤ Cstar * P ^ 2 →
        ‖iteratedDeriv j WM z‖ + ‖iteratedDeriv j kM z‖ + ‖iteratedDeriv j vM z‖ ≤
          ordinaryBandConst c₂ Cstar j * N ^ (j + 4) * P * R ^ (-(3 * ((j : ℝ) + 1) / 4)) ∧
        ‖iteratedDeriv j pinM z‖ ≤
          ordinaryBandConst c₂ Cstar j * N ^ (j + 4) * R ^ (-(3 * ((j : ℝ) + 1) / 4))) ∧
      (Cstar * P ^ 2 ≤ R →
        ‖iteratedDeriv j WM z‖ + ‖iteratedDeriv j kM z‖ + ‖iteratedDeriv j vM z‖ ≤
          ordinaryBandConst c₂ Cstar j * N ^ (j + 4) * √P * R ^ (-(3 : ℝ) / 4 - (j : ℝ)) ∧
        ‖iteratedDeriv j pinM z‖ ≤
          ordinaryBandConst c₂ Cstar j * N ^ (j + 4) * P ^ (-(1 : ℝ) / 2) * R ^ (-(3 : ℝ) / 4 - (j : ℝ))) := by
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < P := by linarith
  have hϖ0 : 0 < ϖ := by linarith
  have hc₂ : 0 < c₂ := pos_of_mul_pos_left (by linarith : 0 < c₂ * P) hP0.le
  obtain ⟨hUf_open, hUf_sub, hφ1_diff, hφ2_diff, hfilt_bd⟩ := scalar_filter_deriv_bounds ha0 hb hϖa
  set V : Set ℂ := U ∩ {z : ℂ | -(ϖ / 2) < z.re}
  have hV_open : IsOpen V := hU.inter hUf_open
  have hV_sub : ∀ z : ℂ, |z.re| ≤ b * a → z ∈ V := fun z hz => ⟨hU_sub z hz, hUf_sub z hz⟩
  have hV_U : V ⊆ U := inter_subset_left
  have hV_Uf : V ⊆ {z : ℂ | -(ϖ / 2) < z.re} := inter_subset_right
  set pinM : ℂ → 𝒳 →L[ℂ] ℂ := fun z => ℓ.comp (U_obs z)
  set kM : ℂ → 𝒳 →L[ℂ] ℂ := fun z => ((ϖ : ℂ) / (z + (ϖ : ℂ))) • pinM z
  set vM : ℂ → 𝒳 →L[ℂ] ℂ := fun z => (z * (ϖ : ℂ) / (z + (ϖ : ℂ))) • pinM z
  set WM : ℂ → 𝒳 →L[ℂ] Y₀ := fun z => U_obs z - (kM z).smulRight Fa
  have hU_diff : DifferentiableOn ℂ U_obs V := fun z hz =>
    (hU_d z (hV_U hz)).differentiableAt.differentiableWithinAt
  have hpin_d : ∀ z ∈ U, HasDerivAt pinM (-((pinM z).comp (RQ z))) z := fun z hz => by
    have hcomp := (ContinuousLinearMap.compL ℂ 𝒳 Y₀ ℂ ℓ).hasFDerivAt.comp_hasDerivAt z (hU_d z hz)
    refine hcomp.congr_deriv ?_; ext x; simp [pinM, ContinuousLinearMap.compL_apply]
  have hpin_diff : DifferentiableOn ℂ pinM V := fun z hz =>
    (hpin_d z (hV_U hz)).differentiableAt.differentiableWithinAt
  have hk_diff : DifferentiableOn ℂ kM V := (hφ1_diff.mono hV_Uf).smul hpin_diff
  have hv_diff : DifferentiableOn ℂ vM V := (hφ2_diff.mono hV_Uf).smul hpin_diff
  have hW_diff : DifferentiableOn ℂ WM V := by
    let L : (𝒳 →L[ℂ] ℂ) →L[ℂ] (𝒳 →L[ℂ] Y₀) := (ContinuousLinearMap.smulRightL ℂ 𝒳 Y₀).flip Fa
    exact hU_diff.sub (L.differentiable.comp_differentiableOn hk_diff)
  refine ⟨hV_open, hV_sub, hW_diff, hk_diff, hv_diff, hpin_diff, fun j z hz => ?_⟩
  have hiter_U := iteratedDeriv_comp_resolvent_right hU hRQ_d hU_d
  have hiter_pin := iteratedDeriv_comp_resolvent_right hU hRQ_d hpin_d
  set K_low0 : ℝ := 1 + Cstar ^ ((3 : ℝ) / 16)
  have hU_low0 : ∀ w : ℂ, |w.re| ≤ b * a → a + |w.im| ≤ Cstar * P ^ 2 →
      ‖U_obs w‖ ≤ K_low0 * N ^ 2 * P * (a + |w.im|) ^ (-(3 : ℝ) / 4) := fun w hw hRw => by
    set Rw := a + |w.im|
    have hRw0 : 0 < Rw := by unfold Rw; linarith [abs_nonneg w.im]
    have hRQ := hRQ_low w hw hRw
    have hRQ34 : ‖RQ w‖ ^ ((3 : ℝ) / 4) ≤ N * Rw ^ (-(9 : ℝ) / 16) := by
      have hN34 : N ^ ((3 : ℝ) / 4) ≤ N := by
        calc N ^ ((3 : ℝ) / 4) ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
          _ = N := Real.rpow_one N
      calc ‖RQ w‖ ^ ((3 : ℝ) / 4) ≤ (N * Rw ^ (-(3 : ℝ) / 4)) ^ ((3 : ℝ) / 4) :=
            Real.rpow_le_rpow (norm_nonneg _) hRQ (by norm_num)
        _ = N ^ ((3 : ℝ) / 4) * Rw ^ (-(9 : ℝ) / 16) := by
            rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul hRw0.le]; norm_num
        _ ≤ N * Rw ^ (-(9 : ℝ) / 16) := mul_le_mul_of_nonneg_right hN34 (by positivity)
    have hbr : P ^ ((1 : ℝ) / 2) * Rw ^ (-(9 : ℝ) / 16) ≤
        Cstar ^ ((3 : ℝ) / 16) * P ^ ((7 : ℝ) / 8) * Rw ^ (-(3 : ℝ) / 4) := by
      have h1 : Rw ^ ((3 : ℝ) / 16) ≤ Cstar ^ ((3 : ℝ) / 16) * P ^ ((3 : ℝ) / 8) := by
        calc Rw ^ ((3 : ℝ) / 16) ≤ (Cstar * P ^ (2 : ℕ)) ^ ((3 : ℝ) / 16) :=
              Real.rpow_le_rpow hRw0.le hRw (by norm_num)
          _ = Cstar ^ ((3 : ℝ) / 16) * P ^ ((3 : ℝ) / 8) := by
              rw [Real.mul_rpow hCs.le (by positivity), ← Real.rpow_natCast,
                ← Real.rpow_mul hP0.le]; norm_num
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ P ^ ((1 : ℝ) / 2) * Rw ^ (-(3 : ℝ) / 4))
      have hL : P ^ ((1 : ℝ) / 2) * Rw ^ (-(3 : ℝ) / 4) * Rw ^ ((3 : ℝ) / 16) =
          P ^ ((1 : ℝ) / 2) * Rw ^ (-(9 : ℝ) / 16) := by
        rw [mul_assoc, ← Real.rpow_add hRw0]; norm_num
      have hR : P ^ ((1 : ℝ) / 2) * Rw ^ (-(3 : ℝ) / 4) * (Cstar ^ ((3 : ℝ) / 16) * P ^ ((3 : ℝ) / 8)) =
          Cstar ^ ((3 : ℝ) / 16) * P ^ ((7 : ℝ) / 8) * Rw ^ (-(3 : ℝ) / 4) := by
        calc _ = Cstar ^ ((3 : ℝ) / 16) * (P ^ ((1 : ℝ) / 2) * P ^ ((3 : ℝ) / 8)) * Rw ^ (-(3 : ℝ) / 4) := by ring
          _ = _ := by rw [← Real.rpow_add hP0]; norm_num
      rw [hL, hR] at h2; exact h2
    have hP78 : P ^ ((7 : ℝ) / 8) ≤ P := by
      calc P ^ ((7 : ℝ) / 8) ≤ P ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP (by norm_num)
        _ = P := Real.rpow_one P
    have hterm2 : √P * ‖RQ w‖ ^ ((3 : ℝ) / 4) ≤ Cstar ^ ((3 : ℝ) / 16) * N * P * Rw ^ (-(3 : ℝ) / 4) := by
      calc √P * ‖RQ w‖ ^ ((3 : ℝ) / 4)
          ≤ P ^ ((1 : ℝ) / 2) * (N * Rw ^ (-(9 : ℝ) / 16)) := by
            rw [Real.sqrt_eq_rpow]; exact mul_le_mul_of_nonneg_left hRQ34 (by positivity)
        _ = N * (P ^ ((1 : ℝ) / 2) * Rw ^ (-(9 : ℝ) / 16)) := by ring
        _ ≤ N * (Cstar ^ ((3 : ℝ) / 16) * P ^ ((7 : ℝ) / 8) * Rw ^ (-(3 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left hbr (by linarith)
        _ ≤ N * (Cstar ^ ((3 : ℝ) / 16) * P * Rw ^ (-(3 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hP78 (by positivity)) (by positivity)) (by linarith)
        _ = Cstar ^ ((3 : ℝ) / 16) * N * P * Rw ^ (-(3 : ℝ) / 4) := by ring
    have hterm1 : P * ‖RQ w‖ ≤ N * P * Rw ^ (-(3 : ℝ) / 4) := by
      calc P * ‖RQ w‖ ≤ P * (N * Rw ^ (-(3 : ℝ) / 4)) := mul_le_mul_of_nonneg_left hRQ hP0.le
        _ = N * P * Rw ^ (-(3 : ℝ) / 4) := by ring
    calc ‖U_obs w‖ ≤ N * (P * ‖RQ w‖ + √P * ‖RQ w‖ ^ ((3 : ℝ) / 4)) := hobs_low w hw hRw
      _ ≤ N * (N * P * Rw ^ (-(3 : ℝ) / 4) + Cstar ^ ((3 : ℝ) / 16) * N * P * Rw ^ (-(3 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by linarith)
      _ = K_low0 * N ^ 2 * P * Rw ^ (-(3 : ℝ) / 4) := by unfold K_low0; ring
  set R := a + |z.im|
  have hR1 : 1 ≤ R := by unfold R; linarith [abs_nonneg z.im]
  have hR0 : 0 < R := by linarith
  have hN_pow : ∀ m : ℕ, m ≤ j + 4 → N ^ m ≤ N ^ (j + 4) := fun m hm => pow_le_pow_right₀ hN hm
  have hleib : ∀ {φ : ℂ → ℂ} {Aφ Bpin α : ℝ},
      DifferentiableOn ℂ φ V → 0 ≤ Aφ → 0 ≤ Bpin →
      (∀ k ≤ j, ‖iteratedDeriv k φ z‖ ≤ (k.factorial : ℝ) * (4 : ℝ) ^ (k + 1) * Aφ * R ^ (-(k : ℝ))) →
      (∀ m ≤ j, ‖iteratedDeriv m pinM z‖ ≤
          (m.factorial : ℝ) * Bpin * R ^ (-(3 : ℝ) / 4 - α * (m : ℝ))) →
      α ≤ 1 →
      ‖iteratedDeriv j (fun w => φ w • pinM w) z‖ ≤
        ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ j * (j.factorial : ℝ) * (4 : ℝ) ^ (j + 1) *
          Aφ * Bpin * R ^ (-(3 : ℝ) / 4 - α * (j : ℝ)) := by
    intro φ Aφ Bpin α hφ_d hAφ hBpin hφ_bd hpin_bd hα1
    rw [iteratedDeriv_smul_holo hV_open hφ_d hpin_diff j z (hV_sub z hz)]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ k ∈ Finset.range (j + 1),
        ‖(j.choose k : ℂ) • (iteratedDeriv k φ z • iteratedDeriv (j - k) pinM z)‖ ≤
          (2 : ℝ) ^ j * (j.factorial : ℝ) * (4 : ℝ) ^ (j + 1) *
            Aφ * Bpin * R ^ (-(3 : ℝ) / 4 - α * (j : ℝ)) := by
      intro k hk
      have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [norm_smul, norm_smul, Complex.norm_natCast]
      have h1 := hφ_bd k hkj
      have h2 := hpin_bd (j - k) (Nat.sub_le j k)
      have hchoose : (j.choose k : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast Nat.choose_le_two_pow j k
      have hfac : (k.factorial : ℝ) * ((j - k).factorial : ℝ) ≤ (j.factorial : ℝ) := by
        have hmul : k.factorial * (j - k).factorial ≤ j.factorial := by
          have := Nat.choose_mul_factorial_mul_factorial hkj
          have hpos : 1 ≤ j.choose k := Nat.choose_pos hkj
          nlinarith
        exact_mod_cast hmul
      have h4pow : (4 : ℝ) ^ (k + 1) ≤ (4 : ℝ) ^ (j + 1) :=
        pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hkj)
      have hRexp : R ^ (-(k : ℝ)) * R ^ (-(3 : ℝ) / 4 - α * ((j - k : ℕ) : ℝ)) ≤
          R ^ (-(3 : ℝ) / 4 - α * (j : ℝ)) := by
        rw [← Real.rpow_add hR0]
        refine Real.rpow_le_rpow_of_exponent_le hR1 ?_
        rw [Nat.cast_sub hkj]; have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; nlinarith
      calc (j.choose k : ℝ) * (‖iteratedDeriv k φ z‖ * ‖iteratedDeriv (j - k) pinM z‖)
          ≤ (2 : ℝ) ^ j *
              (((k.factorial : ℝ) * (4 : ℝ) ^ (k + 1) * Aφ * R ^ (-(k : ℝ))) *
               (((j - k).factorial : ℝ) * Bpin * R ^ (-(3 : ℝ) / 4 - α * ((j - k : ℕ) : ℝ)))) :=
            mul_le_mul hchoose (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
        _ = (2 : ℝ) ^ j * ((k.factorial : ℝ) * ((j - k).factorial : ℝ)) * (4 : ℝ) ^ (k + 1) *
              Aφ * Bpin * (R ^ (-(k : ℝ)) * R ^ (-(3 : ℝ) / 4 - α * ((j - k : ℕ) : ℝ))) := by ring
        _ ≤ (2 : ℝ) ^ j * (j.factorial : ℝ) * (4 : ℝ) ^ (j + 1) *
              Aφ * Bpin * R ^ (-(3 : ℝ) / 4 - α * (j : ℝ)) := by
            have hA : (2 : ℝ) ^ j * ((k.factorial : ℝ) * ((j - k).factorial : ℝ)) * (4 : ℝ) ^ (k + 1) ≤
                (2 : ℝ) ^ j * (j.factorial : ℝ) * (4 : ℝ) ^ (j + 1) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hfac (by positivity)) h4pow (by positivity) (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hAφ) hBpin)
              hRexp (by positivity) (by positivity)
    exact (Finset.sum_le_sum hterm).trans (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring_nf; rfl)
  have hW_iter : ‖iteratedDeriv j WM z‖ ≤ ‖iteratedDeriv j U_obs z‖ + ‖iteratedDeriv j kM z‖ * ‖Fa‖ := by
    let L : (𝒳 →L[ℂ] ℂ) →L[ℂ] (𝒳 →L[ℂ] Y₀) := (ContinuousLinearMap.smulRightL ℂ 𝒳 Y₀).flip Fa
    have hiter_sub : ∀ n : ℕ, ∀ w ∈ V,
        iteratedDeriv n WM w = iteratedDeriv n U_obs w - L (iteratedDeriv n kM w) := by
      intro n
      induction n with
      | zero => intro w _; simp [iteratedDeriv_zero, WM, L]
      | succ n ih =>
        intro w hw
        rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ]
        have hev : iteratedDeriv n WM =ᶠ[𝓝 w] fun u => iteratedDeriv n U_obs u - L (iteratedDeriv n kM u) := by
          filter_upwards [hV_open.mem_nhds hw] with u hu; exact ih u hu
        rw [hev.deriv_eq]
        have hU_n : DifferentiableOn ℂ (iteratedDeriv n U_obs) V := by
          clear ih hev; induction n with
          | zero => simpa [iteratedDeriv_zero] using hU_diff
          | succ m ihm => simpa [iteratedDeriv_succ] using ihm.deriv hV_open
        have hk_n : DifferentiableOn ℂ (iteratedDeriv n kM) V := by
          clear ih hev hU_n; induction n with
          | zero => simpa [iteratedDeriv_zero] using hk_diff
          | succ m ihm => simpa [iteratedDeriv_succ] using ihm.deriv hV_open
        exact ((hU_n.differentiableAt (hV_open.mem_nhds hw)).hasDerivAt.sub
          (L.hasFDerivAt.comp_hasDerivAt w (hk_n.differentiableAt (hV_open.mem_nhds hw)).hasDerivAt)).deriv
    rw [hiter_sub j z (hV_sub z hz)]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_smulRight_le' (iteratedDeriv j kM z) Fa))
  set Mj := ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ j * (j.factorial : ℝ) * (4 : ℝ) ^ (j + 1) * K_low0
  have hKlow0_ge1 : 1 ≤ K_low0 := by unfold K_low0; linarith [Real.rpow_nonneg hCs.le ((3 : ℝ) / 16)]
  have hMj_ge_fac : (j.factorial : ℝ) * K_low0 ≤ Mj := by
    unfold Mj
    have h1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ j * (4 : ℝ) ^ (j + 1) := by
      have h_j1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
      have h_2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have h_4j : (1 : ℝ) ≤ (4 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h_j1 h_2j) h_4j
    calc (j.factorial : ℝ) * K_low0 = 1 * ((j.factorial : ℝ) * K_low0) := (one_mul _).symm
      _ ≤ (((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ j * (4 : ℝ) ^ (j + 1)) * ((j.factorial : ℝ) * K_low0) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  have hMj0 : 0 ≤ Mj := by unfold Mj; positivity
  have hCB_eq : ordinaryBandConst c₂ Cstar j = (3 + c₂) * Mj := by
    unfold ordinaryBandConst Mj K_low0; ring
  have hpow_clm : ∀ (T : 𝒳 →L[ℂ] 𝒳) {B : ℝ}, ‖T‖ ≤ B → ∀ m : ℕ, ‖T ^ m‖ ≤ B ^ m := by
    intro T B hT m
    have hB0 : 0 ≤ B := (norm_nonneg T).trans hT
    induction m with
    | zero =>
        rw [pow_zero, pow_zero]
        exact ContinuousLinearMap.norm_id_le
    | succ k ih =>
        rw [pow_succ, pow_succ]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul ih hT (norm_nonneg T) (pow_nonneg hB0 k))
  constructor
  · -- Low/intermediate band: `R ≤ C_* P²`
    intro hR_low
    have hRQ_z := hRQ_low z hz hR_low
    have hU_z := hU_low0 z hz hR_low
    have hU_m : ∀ m ≤ j, ‖iteratedDeriv m U_obs z‖ ≤
        (m.factorial : ℝ) * K_low0 * N ^ (m + 2) * P * R ^ (-(3 : ℝ) / 4 - (3 : ℝ) / 4 * (m : ℝ)) := by
      intro m _
      rw [hiter_U m z (hU_sub z hz), norm_smul, norm_mul, norm_pow, norm_neg, norm_one,
        one_pow, one_mul, Complex.norm_natCast]
      have hpow : ‖RQ z ^ m‖ ≤ N ^ m * R ^ (-(3 : ℝ) / 4 * (m : ℝ)) := by
        have h1 : ‖RQ z ^ m‖ ≤ (N * R ^ (-(3 : ℝ) / 4)) ^ m := hpow_clm (RQ z) hRQ_z m
        rw [mul_pow, ← Real.rpow_natCast (R ^ (-(3 : ℝ) / 4)), ← Real.rpow_mul hR0.le] at h1
        exact h1
      calc (m.factorial : ℝ) * ‖(U_obs z).comp (RQ z ^ m)‖
          ≤ (m.factorial : ℝ) * (‖U_obs z‖ * ‖RQ z ^ m‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (by positivity)
        _ ≤ (m.factorial : ℝ) * ((K_low0 * N ^ 2 * P * R ^ (-(3 : ℝ) / 4)) *
              (N ^ m * R ^ (-(3 : ℝ) / 4 * (m : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hU_z hpow (norm_nonneg _) (by positivity)) (by positivity)
        _ = (m.factorial : ℝ) * K_low0 * (N ^ m * N ^ 2) * P *
              (R ^ (-(3 : ℝ) / 4) * R ^ (-(3 : ℝ) / 4 * (m : ℝ))) := by ring
        _ = (m.factorial : ℝ) * K_low0 * N ^ (m + 2) * P * R ^ (-(3 : ℝ) / 4 - (3 : ℝ) / 4 * (m : ℝ)) := by
            rw [← pow_add, ← Real.rpow_add hR0, sub_eq_add_neg]; ring_nf
    have hpin_m : ∀ m ≤ j, ‖iteratedDeriv m pinM z‖ ≤
        (m.factorial : ℝ) * (K_low0 * N ^ (j + 3)) * R ^ (-(3 : ℝ) / 4 - (3 : ℝ) / 4 * (m : ℝ)) := by
      intro m hm
      rw [hiter_pin m z (hU_sub z hz), norm_smul, norm_mul, norm_pow, norm_neg, norm_one,
        one_pow, one_mul, Complex.norm_natCast]
      have hpin0 : ‖pinM z‖ ≤ K_low0 * N ^ 3 * R ^ (-(3 : ℝ) / 4) := by
        calc ‖ℓ.comp (U_obs z)‖ ≤ ‖ℓ‖ * ‖U_obs z‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (N / P) * (K_low0 * N ^ 2 * P * R ^ (-(3 : ℝ) / 4)) :=
              mul_le_mul hℓ hU_z (norm_nonneg _) (by positivity)
          _ = K_low0 * N ^ 3 * R ^ (-(3 : ℝ) / 4) := by field_simp [hP0.ne']
      have hpow : ‖RQ z ^ m‖ ≤ N ^ m * R ^ (-(3 : ℝ) / 4 * (m : ℝ)) := by
        have h1 : ‖RQ z ^ m‖ ≤ (N * R ^ (-(3 : ℝ) / 4)) ^ m := hpow_clm (RQ z) hRQ_z m
        rw [mul_pow, ← Real.rpow_natCast (R ^ (-(3 : ℝ) / 4)), ← Real.rpow_mul hR0.le] at h1
        exact h1
      have hNm : N ^ (m + 3) ≤ N ^ (j + 3) := pow_le_pow_right₀ hN (by omega)
      calc (m.factorial : ℝ) * ‖(pinM z).comp (RQ z ^ m)‖
          ≤ (m.factorial : ℝ) * (‖pinM z‖ * ‖RQ z ^ m‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (by positivity)
        _ ≤ (m.factorial : ℝ) * ((K_low0 * N ^ 3 * R ^ (-(3 : ℝ) / 4)) *
              (N ^ m * R ^ (-(3 : ℝ) / 4 * (m : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hpin0 hpow (norm_nonneg _) (by positivity)) (by positivity)
        _ = (m.factorial : ℝ) * K_low0 * (N ^ m * N ^ 3) *
              (R ^ (-(3 : ℝ) / 4) * R ^ (-(3 : ℝ) / 4 * (m : ℝ))) := by ring
        _ = (m.factorial : ℝ) * K_low0 * N ^ (m + 3) * R ^ (-(3 : ℝ) / 4 - (3 : ℝ) / 4 * (m : ℝ)) := by
            rw [← pow_add, ← Real.rpow_add hR0, sub_eq_add_neg]; ring_nf
        _ ≤ (m.factorial : ℝ) * (K_low0 * N ^ (j + 3)) * R ^ (-(3 : ℝ) / 4 - (3 : ℝ) / 4 * (m : ℝ)) := by
            have h1 := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hNm (by positivity : 0 ≤ (m.factorial : ℝ) * K_low0))
              (Real.rpow_nonneg hR0.le (-(3 : ℝ) / 4 - (3 : ℝ) / 4 * (m : ℝ)))
            linarith [h1]
    have hexp_eq : -(3 : ℝ) / 4 - (3 : ℝ) / 4 * (j : ℝ) = -(3 * ((j : ℝ) + 1) / 4) := by ring
    have hk_bd : ‖iteratedDeriv j kM z‖ ≤ Mj * N ^ (j + 3) * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by
      have h1 := hleib (φ := fun w => (ϖ : ℂ) / (w + (ϖ : ℂ))) (Aφ := 1) (Bpin := K_low0 * N ^ (j + 3))
        (α := 3 / 4) (hφ1_diff.mono hV_Uf) zero_le_one (by positivity)
        (fun k _ => by simpa [mul_one] using (hfilt_bd k z hz).1) hpin_m (by norm_num)
      rw [hexp_eq] at h1; exact h1.trans_eq (by unfold Mj; ring)
    have hv_bd : ‖iteratedDeriv j vM z‖ ≤ c₂ * Mj * N ^ (j + 3) * P * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by
      have h1 := hleib (φ := fun w => w * (ϖ : ℂ) / (w + (ϖ : ℂ))) (Aφ := ϖ) (Bpin := K_low0 * N ^ (j + 3))
        (α := 3 / 4) (hφ2_diff.mono hV_Uf) hϖ0.le (by positivity)
        (fun k _ => (hfilt_bd k z hz).2) hpin_m (by norm_num)
      rw [hexp_eq] at h1
      calc ‖iteratedDeriv j vM z‖ ≤ ϖ * Mj * N ^ (j + 3) * R ^ (-(3 * ((j : ℝ) + 1) / 4)) :=
            h1.trans_eq (by unfold Mj; ring)
        _ ≤ (c₂ * P) * Mj * N ^ (j + 3) * R ^ (-(3 * ((j : ℝ) + 1) / 4)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hϖ2 (by positivity)) (by positivity)) (by positivity)
        _ = c₂ * Mj * N ^ (j + 3) * P * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by ring
    have hU_j : ‖iteratedDeriv j U_obs z‖ ≤ Mj * N ^ (j + 4) * P * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by
      have h1 := hU_m j le_rfl; rw [hexp_eq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul hMj_ge_fac (hN_pow (j + 2) (by omega)) (by positivity) (by positivity)) hP0.le) (by positivity))
    have hkFa_j : ‖iteratedDeriv j kM z‖ * ‖Fa‖ ≤ Mj * N ^ (j + 4) * P * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by
      calc ‖iteratedDeriv j kM z‖ * ‖Fa‖
          ≤ (Mj * N ^ (j + 3) * R ^ (-(3 * ((j : ℝ) + 1) / 4))) * (N * P) :=
            mul_le_mul hk_bd hFa (norm_nonneg _) (by positivity)
        _ = Mj * (N ^ (j + 3) * N) * P * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by ring
        _ = Mj * N ^ (j + 4) * P * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by rw [← pow_succ]
    have hk_j : ‖iteratedDeriv j kM z‖ ≤ Mj * N ^ (j + 4) * P * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by
      calc ‖iteratedDeriv j kM z‖ ≤ Mj * N ^ (j + 3) * 1 * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by
            simpa [mul_one] using hk_bd
        _ ≤ Mj * N ^ (j + 4) * P * R ^ (-(3 * ((j : ℝ) + 1) / 4)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul
              (mul_le_mul_of_nonneg_left (hN_pow (j + 3) (by omega)) (by positivity)) hP zero_le_one (by positivity))
              (by positivity)
    have hv_j : ‖iteratedDeriv j vM z‖ ≤ c₂ * Mj * N ^ (j + 4) * P * R ^ (-(3 * ((j : ℝ) + 1) / 4)) :=
      hv_bd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hN_pow (j + 3) (by omega)) (by positivity)) hP0.le) (by positivity))
    have hpin_j : ‖iteratedDeriv j pinM z‖ ≤
        ordinaryBandConst c₂ Cstar j * N ^ (j + 4) * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by
      have h1 := hpin_m j le_rfl; rw [hexp_eq] at h1
      have h2 : (j.factorial : ℝ) * K_low0 ≤ ordinaryBandConst c₂ Cstar j := by
        rw [hCB_eq]; nlinarith [hMj_ge_fac, hMj0, hc₂]
      calc ‖iteratedDeriv j pinM z‖
          ≤ ((j.factorial : ℝ) * K_low0) * N ^ (j + 3) * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by
            linarith [h1]
        _ ≤ ordinaryBandConst c₂ Cstar j * N ^ (j + 4) * R ^ (-(3 * ((j : ℝ) + 1) / 4)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul h2 (hN_pow (j + 3) (by omega))
              (by positivity) (ordinaryBandConst_pos hc₂ hCs j).le) (by positivity)
    refine ⟨?_, hpin_j⟩
    rw [hCB_eq]; linarith
  · -- High-frequency band: `C_* P² ≤ R`
    intro hR_hi
    have hRQ_z := hRQ_high z hz hR_hi
    have hU_z := hobs_high z hz hR_hi
    have hU_m : ∀ m ≤ j, ‖iteratedDeriv m U_obs z‖ ≤
        (m.factorial : ℝ) * N ^ (m + 1) * √P * R ^ (-(3 : ℝ) / 4 - (m : ℝ)) := by
      intro m _
      rw [hiter_U m z (hU_sub z hz), norm_smul, norm_mul, norm_pow, norm_neg, norm_one,
        one_pow, one_mul, Complex.norm_natCast]
      have hpow : ‖RQ z ^ m‖ ≤ N ^ m * R ^ (-(m : ℝ)) := by
        have h1 : ‖RQ z ^ m‖ ≤ (N * R ^ (-(1 : ℝ))) ^ m := hpow_clm (RQ z) hRQ_z m
        rw [mul_pow, ← Real.rpow_natCast (R ^ (-(1 : ℝ))), ← Real.rpow_mul hR0.le] at h1
        simpa using h1
      calc (m.factorial : ℝ) * ‖(U_obs z).comp (RQ z ^ m)‖
          ≤ (m.factorial : ℝ) * (‖U_obs z‖ * ‖RQ z ^ m‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (by positivity)
        _ ≤ (m.factorial : ℝ) * ((N * √P * R ^ (-(3 : ℝ) / 4)) * (N ^ m * R ^ (-(m : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hU_z hpow (norm_nonneg _) (by positivity)) (by positivity)
        _ = (m.factorial : ℝ) * (N ^ m * N) * √P * (R ^ (-(3 : ℝ) / 4) * R ^ (-(m : ℝ))) := by ring
        _ = (m.factorial : ℝ) * N ^ (m + 1) * √P * R ^ (-(3 : ℝ) / 4 - (m : ℝ)) := by
            rw [← pow_succ, ← Real.rpow_add hR0, sub_eq_add_neg]
    have hpin_m : ∀ m ≤ j, ‖iteratedDeriv m pinM z‖ ≤
        (m.factorial : ℝ) * (N ^ (j + 2) * P ^ (-(1 : ℝ) / 2)) * R ^ (-(3 : ℝ) / 4 - (1 : ℝ) * (m : ℝ)) := by
      intro m hm
      rw [hiter_pin m z (hU_sub z hz), norm_smul, norm_mul, norm_pow, norm_neg, norm_one,
        one_pow, one_mul, Complex.norm_natCast]
      have hpin0 : ‖pinM z‖ ≤ N ^ 2 * P ^ (-(1 : ℝ) / 2) * R ^ (-(3 : ℝ) / 4) := by
        have hPcomb : P⁻¹ * √P = P ^ (-(1 : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_add hP0]; norm_num
        calc ‖ℓ.comp (U_obs z)‖ ≤ ‖ℓ‖ * ‖U_obs z‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (N / P) * (N * √P * R ^ (-(3 : ℝ) / 4)) :=
              mul_le_mul hℓ hU_z (norm_nonneg _) (by positivity)
          _ = N ^ 2 * (P⁻¹ * √P) * R ^ (-(3 : ℝ) / 4) := by rw [div_eq_mul_inv]; ring
          _ = N ^ 2 * P ^ (-(1 : ℝ) / 2) * R ^ (-(3 : ℝ) / 4) := by rw [hPcomb]
      have hpow : ‖RQ z ^ m‖ ≤ N ^ m * R ^ (-(m : ℝ)) := by
        have h1 : ‖RQ z ^ m‖ ≤ (N * R ^ (-(1 : ℝ))) ^ m := hpow_clm (RQ z) hRQ_z m
        rw [mul_pow, ← Real.rpow_natCast (R ^ (-(1 : ℝ))), ← Real.rpow_mul hR0.le] at h1
        simpa using h1
      have hNm : N ^ (m + 2) ≤ N ^ (j + 2) := pow_le_pow_right₀ hN (by omega)
      calc (m.factorial : ℝ) * ‖(pinM z).comp (RQ z ^ m)‖
          ≤ (m.factorial : ℝ) * (‖pinM z‖ * ‖RQ z ^ m‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (by positivity)
        _ ≤ (m.factorial : ℝ) * ((N ^ 2 * P ^ (-(1 : ℝ) / 2) * R ^ (-(3 : ℝ) / 4)) *
              (N ^ m * R ^ (-(m : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hpin0 hpow (norm_nonneg _) (by positivity)) (by positivity)
        _ = (m.factorial : ℝ) * ((N ^ m * N ^ 2) * P ^ (-(1 : ℝ) / 2)) *
              (R ^ (-(3 : ℝ) / 4) * R ^ (-(m : ℝ))) := by ring
        _ = (m.factorial : ℝ) * (N ^ (m + 2) * P ^ (-(1 : ℝ) / 2)) * R ^ (-(3 : ℝ) / 4 - (1 : ℝ) * (m : ℝ)) := by
            rw [← pow_add, ← Real.rpow_add hR0, one_mul, sub_eq_add_neg]
        _ ≤ (m.factorial : ℝ) * (N ^ (j + 2) * P ^ (-(1 : ℝ) / 2)) * R ^ (-(3 : ℝ) / 4 - (1 : ℝ) * (m : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hNm (Real.rpow_nonneg hP0.le _)) (Nat.cast_nonneg _))
              (Real.rpow_nonneg hR0.le _)
    have hPmul : P ^ (-(1 : ℝ) / 2) * P = √P := by
      calc P ^ (-(1 : ℝ) / 2) * P = P ^ (-(1 : ℝ) / 2) * P ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = P ^ (-(1 : ℝ) / 2 + 1) := (Real.rpow_add hP0 _ _).symm
        _ = √P := by rw [Real.sqrt_eq_rpow]; norm_num
    have hPinv_le : P ^ (-(1 : ℝ) / 2) ≤ √P := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hP (by norm_num)
    have hMj_ge_unit : ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ j * (j.factorial : ℝ) * (4 : ℝ) ^ (j + 1) ≤ Mj := by
      unfold Mj; exact le_mul_of_one_le_right (by positivity) hKlow0_ge1
    have hk_bd : ‖iteratedDeriv j kM z‖ ≤ Mj * N ^ (j + 2) * P ^ (-(1 : ℝ) / 2) * R ^ (-(3 : ℝ) / 4 - (j : ℝ)) := by
      have h1 := hleib (φ := fun w => (ϖ : ℂ) / (w + (ϖ : ℂ))) (Aφ := 1)
        (Bpin := N ^ (j + 2) * P ^ (-(1 : ℝ) / 2)) (α := 1)
        (hφ1_diff.mono hV_Uf) zero_le_one (by positivity)
        (fun k _ => by simpa [mul_one] using (hfilt_bd k z hz).1) hpin_m le_rfl
      rw [one_mul] at h1
      calc ‖iteratedDeriv j kM z‖
          ≤ (((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ j * (j.factorial : ℝ) * (4 : ℝ) ^ (j + 1)) *
              (N ^ (j + 2) * P ^ (-(1 : ℝ) / 2) * R ^ (-(3 : ℝ) / 4 - (j : ℝ))) := by linarith [h1]
        _ ≤ Mj * (N ^ (j + 2) * P ^ (-(1 : ℝ) / 2) * R ^ (-(3 : ℝ) / 4 - (j : ℝ))) :=
            mul_le_mul_of_nonneg_right hMj_ge_unit (by positivity)
        _ = Mj * N ^ (j + 2) * P ^ (-(1 : ℝ) / 2) * R ^ (-(3 : ℝ) / 4 - (j : ℝ)) := by ring
    have hv_bd : ‖iteratedDeriv j vM z‖ ≤ c₂ * Mj * N ^ (j + 2) * √P * R ^ (-(3 : ℝ) / 4 - (j : ℝ)) := by
      have h1 := hleib (φ := fun w => w * (ϖ : ℂ) / (w + (ϖ : ℂ))) (Aφ := ϖ)
        (Bpin := N ^ (j + 2) * P ^ (-(1 : ℝ) / 2)) (α := 1)
        (hφ2_diff.mono hV_Uf) hϖ0.le (by positivity)
        (fun k _ => (hfilt_bd k z hz).2) hpin_m le_rfl
      rw [one_mul] at h1
      calc ‖iteratedDeriv j vM z‖
          ≤ (((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ j * (j.factorial : ℝ) * (4 : ℝ) ^ (j + 1)) *
              (ϖ * (N ^ (j + 2) * P ^ (-(1 : ℝ) / 2)) * R ^ (-(3 : ℝ) / 4 - (j : ℝ))) := by linarith [h1]
        _ ≤ Mj * ((c₂ * P) * (N ^ (j + 2) * P ^ (-(1 : ℝ) / 2)) * R ^ (-(3 : ℝ) / 4 - (j : ℝ))) :=
            mul_le_mul hMj_ge_unit (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hϖ2 (by positivity)) (by positivity)) (by positivity) (by positivity)
        _ = c₂ * Mj * N ^ (j + 2) * (P ^ (-(1 : ℝ) / 2) * P) * R ^ (-(3 : ℝ) / 4 - (j : ℝ)) := by ring
        _ = c₂ * Mj * N ^ (j + 2) * √P * R ^ (-(3 : ℝ) / 4 - (j : ℝ)) := by rw [hPmul]
    have hU_j : ‖iteratedDeriv j U_obs z‖ ≤ Mj * N ^ (j + 4) * √P * R ^ (-(3 : ℝ) / 4 - (j : ℝ)) := by
      have h1 := hU_m j le_rfl
      have hfac_Mj : (j.factorial : ℝ) ≤ Mj :=
        (le_mul_of_one_le_right (by positivity) hKlow0_ge1).trans hMj_ge_fac
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul hfac_Mj (hN_pow (j + 1) (by omega)) (by positivity) (by positivity))
        (Real.sqrt_nonneg P)) (by positivity))
    have hkFa_j : ‖iteratedDeriv j kM z‖ * ‖Fa‖ ≤ Mj * N ^ (j + 4) * √P * R ^ (-(3 : ℝ) / 4 - (j : ℝ)) := by
      calc ‖iteratedDeriv j kM z‖ * ‖Fa‖
          ≤ (Mj * N ^ (j + 2) * P ^ (-(1 : ℝ) / 2) * R ^ (-(3 : ℝ) / 4 - (j : ℝ))) * (N * P) :=
            mul_le_mul hk_bd hFa (norm_nonneg _) (by positivity)
        _ = Mj * (N ^ (j + 2) * N) * (P ^ (-(1 : ℝ) / 2) * P) * R ^ (-(3 : ℝ) / 4 - (j : ℝ)) := by ring
        _ = Mj * N ^ (j + 3) * √P * R ^ (-(3 : ℝ) / 4 - (j : ℝ)) := by rw [← pow_succ, hPmul]
        _ ≤ Mj * N ^ (j + 4) * √P * R ^ (-(3 : ℝ) / 4 - (j : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hN_pow (j + 3) (by omega)) (by positivity)) (Real.sqrt_nonneg P))
              (by positivity)
    have hk_j : ‖iteratedDeriv j kM z‖ ≤ Mj * N ^ (j + 4) * √P * R ^ (-(3 : ℝ) / 4 - (j : ℝ)) :=
      hk_bd.trans (mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_left (hN_pow (j + 2) (by omega)) (by positivity))
        hPinv_le (by positivity) (by positivity)) (by positivity))
    have hv_j : ‖iteratedDeriv j vM z‖ ≤ c₂ * Mj * N ^ (j + 4) * √P * R ^ (-(3 : ℝ) / 4 - (j : ℝ)) :=
      hv_bd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hN_pow (j + 2) (by omega)) (by positivity)) (Real.sqrt_nonneg P))
        (by positivity))
    have hpin_j : ‖iteratedDeriv j pinM z‖ ≤
        ordinaryBandConst c₂ Cstar j * N ^ (j + 4) * P ^ (-(1 : ℝ) / 2) * R ^ (-(3 : ℝ) / 4 - (j : ℝ)) := by
      have h1 := hpin_m j le_rfl; rw [one_mul] at h1
      have hfac_CB : (j.factorial : ℝ) ≤ ordinaryBandConst c₂ Cstar j := by
        rw [hCB_eq]
        have : (j.factorial : ℝ) ≤ Mj := (le_mul_of_one_le_right (by positivity) hKlow0_ge1).trans hMj_ge_fac
        nlinarith [hMj0, hc₂]
      calc ‖iteratedDeriv j pinM z‖
          ≤ (j.factorial : ℝ) * N ^ (j + 2) * P ^ (-(1 : ℝ) / 2) * R ^ (-(3 : ℝ) / 4 - (j : ℝ)) := by
            linarith [h1]
        _ ≤ ordinaryBandConst c₂ Cstar j * N ^ (j + 4) * P ^ (-(1 : ℝ) / 2) * R ^ (-(3 : ℝ) / 4 - (j : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul hfac_CB (hN_pow (j + 2) (by omega)) (by positivity)
                (ordinaryBandConst_pos hc₂ hCs j).le) (by positivity)) (by positivity)
    refine ⟨?_, hpin_j⟩
    rw [hCB_eq]; linarith

/-- **Headline Theorem (`ordinarykernelv4:bands`, paper line 19075)** (*Coarse ordinary observation
bounds on every band*):
Unconditional on the constructed family `hF : ColdFamily K K'`, with genuinely uniform constants
(`b = 1 / 1024`, `C_* = 7200`, `C_band : ℕ → ℝ` outside `∀ β ≥ β₀, ∀ ϖ`), instantiated on the
canonical named multipliers `Actual.WM`, `Actual.kM`, `Actual.vM`, `Actual.pinM`, `Actual.Mord`.
Every existential binder is a constant or proof only (Rule 5). -/
theorem ordinarykernelv4_bands_actual {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {M c₁ c₂ : ℝ} {ω : ℝ → ℝ}
    (hM0 : 0 < M) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ ε_star : ℝ, 0 < ε_star ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
        ∃ (b Cstar KN : ℝ) (DN : ℕ) (C_band : ℕ → ℝ) (β₀ : ℝ),
          0 < b ∧ b ≤ 1 / 4 ∧ 0 < Cstar ∧ 1 ≤ KN ∧ (∀ j, 0 < C_band j) ∧
          ∀ β ≥ β₀,
            ∃ (_ : 0 < famA K K' ν β) (_ : 0 < famP K K' ν β),
              let a := famA K K' ν β
              let P := famP K K' ν β
              let N := KN * (a + 1) ^ DN
              1 ≤ a ∧ 1 ≤ P ∧ 2 * a ≤ P ∧
              ∀ ϖ : ℝ, 2 * a ≤ ϖ → c₁ * P ≤ ϖ → ϖ ≤ c₂ * P →
                let V : Set ℂ := {z : ℂ | |z.re| < a / 64} ∩ {z : ℂ | -(ϖ / 2) < z.re}
                IsOpen V ∧
                (∀ z : ℂ, |z.re| ≤ b * a → z ∈ V) ∧
                DifferentiableOn ℂ (WM K K' ν β M ω ϖ) V ∧
                DifferentiableOn ℂ (kM K K' ν β M ω ϖ) V ∧
                DifferentiableOn ℂ (vM K K' ν β M ω ϖ) V ∧
                DifferentiableOn ℂ (pinM K K' ν β M ω) V ∧
                DifferentiableOn ℂ (Mord K K' ν β M ω ϖ) V ∧
                ∀ j : ℕ, ∀ z : ℂ, |z.re| ≤ b * a →
                  let R := a + |z.im|
                  (R ≤ Cstar * P ^ 2 →
                    ‖iteratedDeriv j (WM K K' ν β M ω ϖ) z‖ +
                      ‖iteratedDeriv j (kM K K' ν β M ω ϖ) z‖ +
                      ‖iteratedDeriv j (vM K K' ν β M ω ϖ) z‖ ≤
                      C_band j * N ^ (j + 4) * P * R ^ (-(3 * ((j : ℝ) + 1) / 4)) ∧
                    ‖iteratedDeriv j (pinM K K' ν β M ω) z‖ ≤
                      C_band j * N ^ (j + 4) * R ^ (-(3 * ((j : ℝ) + 1) / 4))) ∧
                  (Cstar * P ^ 2 ≤ R →
                    ‖iteratedDeriv j (WM K K' ν β M ω ϖ) z‖ +
                      ‖iteratedDeriv j (kM K K' ν β M ω ϖ) z‖ +
                      ‖iteratedDeriv j (vM K K' ν β M ω ϖ) z‖ ≤
                      C_band j * N ^ (j + 4) * √P * R ^ (-(3 : ℝ) / 4 - (j : ℝ)) ∧
                    ‖iteratedDeriv j (pinM K K' ν β M ω) z‖ ≤
                      C_band j * N ^ (j + 4) * P ^ (-(1 : ℝ) / 2) * R ^ (-(3 : ℝ) / 4 - (j : ℝ))) := by
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  obtain ⟨ε_star, hε, hobs_all⟩ := family_ordinary_obs_package hF hM0 hω hωs hd₀
  refine ⟨ε_star, hε, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨_, _, KN, DN, β₀, hKN1, hobs_fam⟩ := hobs_all hL1 hL2
  refine ⟨1 / 1024, 7200, KN, DN, ordinaryBandConst c₂ 7200, β₀,
    by norm_num, by norm_num, by norm_num, hKN1,
    fun j => ordinaryBandConst_pos hc₂ (by norm_num) j, fun β hβ => ?_⟩
  obtain ⟨ha, hP0, ha1, hP1, h2aP, hU_open, hU_sub, hRQ_d, hU_d, _, _, hpin_bd, _, hFaY_bd, _,
    hRQ_lo, hRQ_hi, _, _, hobs_lo, hobs_hi⟩ := hobs_fam β hβ
  let a := famA K K' ν β
  let P := famP K K' ν β
  let N := KN * (a + 1) ^ DN
  have hN1 : 1 ≤ N := one_le_mul_of_one_le_of_one_le hKN1 (one_le_pow₀ (by linarith : 1 ≤ a + 1))
  refine ⟨ha, hP0, ha1, hP1, h2aP, fun ϖ hϖa _ hϖ2 => ?_⟩
  obtain ⟨hV_open, hV_sub, hW_d, hk_d, hv_d, hpin_d, hbands⟩ :=
    ordinarykernelv4_bands_uniform ha1 hP1 (by norm_num : (1 / 1024 : ℝ) ≤ 1 / 4)
      hϖa hϖ2 (by norm_num : (0 : ℝ) < 7200) hN1 hU_open hU_sub
      (RQ K K' ν β) (Uobs K K' ν β M) hRQ_d hU_d
      (pinY0 K K' ν β M ω) (FaY0 K K' ν β M) hpin_bd hFaY_bd
      hRQ_lo hRQ_hi hobs_lo hobs_hi
  exact ⟨hV_open, hV_sub, hW_d, hk_d, hv_d, hpin_d, triple_differentiableOn hW_d hk_d hv_d, hbands⟩

end OrdinaryBands

end ThermoBlowup.Actual

