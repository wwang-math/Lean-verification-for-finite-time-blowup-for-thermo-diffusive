/-
Copyright (c) 2026. All rights reserved.

# Track R (Item 0, Part 1a): Canonical Static Identification and First Two Static Headline Theorems

This file provides:
1. Canonical Riesz-representation densities `Canon.rowDensityU`, `Canon.rowDensityV` of any
   bounded functional `ψ : H2 a →L[ℂ] ℂ` (eliminating existential density binders).
2. Master static central-mode identification bundle `Canon.canon_central_static_family` and
   `N₀`-independence `Canon.actualLamA_and_rieszAN0_eq_family`.
3. Two static headline theorems of Track R Item 0:
   * `centralspacev4_dilationnorm_canon` (`centralspacev4:dilationnorm`, paper line 11147)
   * `centralspacev4_ampdrift_canon` (`centralspacev4:ampdrift`, paper line 11108)
   (`ampparamv4_lambda_canon` and `geompairv4_theorem_canon` are in `Canon2.lean`, which
   imports and re-exports this file; `centralpinv4:theorem` is in `Canon2b.lean`.)
-/
import ThermoBlowup.Canon1
import ThermoBlowup.Wave2_W15

open MeasureTheory Set Filter Topology Metric Complex ThermoBlowup.Wave2
open scoped Real ComplexConjugate InnerProductSpace

namespace ThermoBlowup.Canon

/-! ### Section 1: Canonical Riesz Densities for Bounded Functionals on `X_a²` -/

section RowDensities

/-- First (fuel) Riesz-representation density `w_u ∈ L²(m_a)` of a bounded functional
`ψ : H2 a →L[ℂ] ℂ`, uniquely characterized by `ψ (g₁, 0) = ⟪w_u, g₁⟫`. -/
noncomputable def rowDensityU {a : ℝ} (ψ : H2 a →L[ℂ] ℂ) : Lp ℂ 2 (ouMeasure a) :=
  (InnerProductSpace.toDual ℂ (Lp ℂ 2 (ouMeasure a))).symm
    (ψ.comp (ContinuousLinearMap.inl ℂ (Lp ℂ 2 (ouMeasure a)) (Lp ℂ 2 (ouMeasure a))))

/-- Second (thermal) Riesz-representation density `w_v ∈ L²(m_a)` of a bounded functional
`ψ : H2 a →L[ℂ] ℂ`, uniquely characterized by `ψ (0, g₂) = ⟪w_v, g₂⟫`. -/
noncomputable def rowDensityV {a : ℝ} (ψ : H2 a →L[ℂ] ℂ) : Lp ℂ 2 (ouMeasure a) :=
  (InnerProductSpace.toDual ℂ (Lp ℂ 2 (ouMeasure a))).symm
    (ψ.comp (ContinuousLinearMap.inr ℂ (Lp ℂ 2 (ouMeasure a)) (Lp ℂ 2 (ouMeasure a))))

lemma rowDensity_repr {a : ℝ} (ψ : H2 a →L[ℂ] ℂ) (g : H2 a) :
    ψ g = inner ℂ (rowDensityU ψ) g.1 + inner ℂ (rowDensityV ψ) g.2 := by
  have h1 : inner ℂ (rowDensityU ψ) g.1 = ψ (g.1, 0) := by
    unfold rowDensityU
    have := InnerProductSpace.toDual_symm_apply (𝕜 := ℂ)
      (y := ψ.comp (ContinuousLinearMap.inl ℂ (Lp ℂ 2 (ouMeasure a)) (Lp ℂ 2 (ouMeasure a))))
      (x := g.1)
    exact this
  have h2 : inner ℂ (rowDensityV ψ) g.2 = ψ (0, g.2) := by
    unfold rowDensityV
    have := InnerProductSpace.toDual_symm_apply (𝕜 := ℂ)
      (y := ψ.comp (ContinuousLinearMap.inr ℂ (Lp ℂ 2 (ouMeasure a)) (Lp ℂ 2 (ouMeasure a))))
      (x := g.2)
    exact this
  rw [h1, h2, ← map_add]
  congr 1
  exact Prod.ext (add_zero g.1).symm (zero_add g.2).symm

lemma rowDensity_eq {a : ℝ} {ψ : H2 a →L[ℂ] ℂ} {wu wv : Lp ℂ 2 (ouMeasure a)}
    (hrep : ∀ g : H2 a, ψ g = inner ℂ wu g.1 + inner ℂ wv g.2) :
    rowDensityU ψ = wu ∧ rowDensityV ψ = wv := by
  constructor
  · apply ext_inner_right ℂ
    intro x
    have h1 := rowDensity_repr ψ (x, 0)
    have h2 := hrep (x, 0)
    simp only [inner_zero_right, add_zero] at h1 h2
    exact h1.symm.trans h2
  · apply ext_inner_right ℂ
    intro x
    have h1 := rowDensity_repr ψ (0, x)
    have h2 := hrep (0, x)
    simp only [inner_zero_right, zero_add] at h1 h2
    exact h1.symm.trans h2

end RowDensities

/-! ### Section 2: Master Static Central-Mode Identification Bundle -/

section StaticBundle

variable {K K' : ℝ → ℝ → ℝ}

/-- Helper: align any `(Pr, R, lamS, lamA, φS, φA, ψS, ψA)` satisfying the central spectral
equations and pocket isolation with the canonical named objects `Canon.*`. -/
lemma align_static_central_at {ν β : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (ha : 0 < Canon.a K K' ν β)
    {Pr : CoupledProfile}
    (hPE : Pr.E = profE K K' β ν (mZero K K' β ν))
    (hPμ : Pr.μ = Canon.mu K K' ν β)
    (hPF : ∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
      asmF K K' β ν (mZero K K' β ν) (max x 0))
    {lamS lamA : ℝ}
    {φS φA : (ouDomain ha).prod (ouDomain ha)}
    {ψS ψA : H2 (Canon.a K K' ν β) →L[ℂ] ℂ}
    (hSs : sphere (pocketZ0 (Canon.a K K' ν β) ν) (1 / 4 * ‖pocketZ0 (Canon.a K K' ν β) ν‖) ⊆
      nonEig (Canon.L K K' ν β hν1 hν2.le ha))
    (hks : Module.finrank ℂ (LinearMap.range
      (Canon.rieszS K K' ν β hν1 hν2.le ha : H2 (Canon.a K K' ν β) →ₗ[ℂ] H2 (Canon.a K K' ν β))) = 1)
    (hdistS : dist (lamS : ℂ) (pocketZ0 (Canon.a K K' ν β) ν) <
      1 / 4 * ‖pocketZ0 (Canon.a K K' ν β) ν‖)
    (honlyS : ∀ (w : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ),
      (w : H2 (Canon.a K K' ν β)) ≠ 0 →
      Canon.L K K' ν β hν1 hν2.le ha w = μ • (w : H2 (Canon.a K K' ν β)) →
      dist μ (pocketZ0 (Canon.a K K' ν β) ν) < 1 / 4 * ‖pocketZ0 (Canon.a K K' ν β) ν‖ →
      μ = (lamS : ℂ))
    (hSa : sphere (0 : ℂ) (2 * Canon.a K K' ν β * pocketN0 / kumG (Canon.a K K' ν β / 2)) ⊆
      nonEig (Canon.L K K' ν β hν1 hν2.le ha))
    (hka : Module.finrank ℂ (LinearMap.range
      (Canon.rieszA K K' ν β hν1 hν2.le ha : H2 (Canon.a K K' ν β) →ₗ[ℂ] H2 (Canon.a K K' ν β))) = 1)
    (habsA : |lamA| < 2 * Canon.a K K' ν β * pocketN0 / kumG (Canon.a K K' ν β / 2))
    (honlyA : ∀ (w : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ),
      (w : H2 (Canon.a K K' ν β)) ≠ 0 →
      Canon.L K K' ν β hν1 hν2.le ha w = μ • (w : H2 (Canon.a K K' ν β)) →
      ‖μ‖ < 2 * Canon.a K K' ν β * pocketN0 / kumG (Canon.a K K' ν β / 2) →
      μ = (lamA : ℂ))
    (hφS_eig : coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm
      (Pr.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
      (Pr.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) φS = (lamS : ℂ) • (φS : H2 _))
    (hφS_r : star (φS : H2 (Canon.a K K' ν β)) = φS)
    (hφS_ne : (φS : H2 (Canon.a K K' ν β)) ≠ 0)
    (hφA_eig : coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm
      (Pr.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
      (Pr.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) φA = (lamA : ℂ) • (φA : H2 _))
    (hφA_0 : ouRep ha (φA : H2 (Canon.a K K' ν β)).1 0 = 1)
    (hψS_1 : ψS (φS : H2 (Canon.a K K' ν β)) = 1)
    (hψS_eig : ∀ U : (ouDomain ha).prod (ouDomain ha),
      ψS (coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm
        (Pr.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
        (Pr.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) U) = (lamS : ℂ) * ψS (U : H2 _))
    (hψA_1 : ψA (φA : H2 (Canon.a K K' ν β)) = 1)
    (hψA_eig : ∀ U : (ouDomain ha).prod (ouDomain ha),
      ψA (coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm
        (Pr.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
        (Pr.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) U) = (lamA : ℂ) * ψA (U : H2 _)) :
    Canon.lamS K K' ν β = lamS ∧
    Canon.lamA K K' ν β = lamA ∧
    Canon.phiA K K' ν β hν1 hν2.le ha = φA ∧
    Canon.psiA K K' ν β hν1 hν2.le ha = ψA ∧
    (∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      (φS : H2 (Canon.a K K' ν β)) =
        ((s * hilbNorm (φS : H2 (Canon.a K K' ν β)) : ℝ) : ℂ) •
          (Canon.phiS K K' ν β hν1 hν2.le ha : H2 (Canon.a K K' ν β)) ∧
      Canon.psiS K K' ν β hν1 hν2.le ha =
        ((s * hilbNorm (φS : H2 (Canon.a K K' ν β)) : ℝ) : ℂ) • ψS) := by
  have hc := isCanonProf_of_exists hPE hPμ hPF
  have hL_eq : ∀ w : (ouDomain ha).prod (ouDomain ha),
      coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm
        (Pr.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
        (Pr.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) w =
        Canon.L K K' ν β hν1 hν2.le ha w :=
    coupledOp_eq_canonL hν1 hν2.le ha hPE hPμ hPF
  have hφS_L : Canon.L K K' ν β hν1 hν2.le ha φS = (lamS : ℂ) • (φS : H2 _) := by
    rw [← hL_eq]; exact hφS_eig
  have hφA_L : Canon.L K K' ν β hν1 hν2.le ha φA = (lamA : ℂ) • (φA : H2 _) := by
    rw [← hL_eq]; exact hφA_eig
  have hφA_ne : (φA : H2 (Canon.a K K' ν β)) ≠ 0 := by
    intro h0; have := hφA_0
    rw [h0, Prod.fst_zero, CentralSp.ouRep_zero ha le_rfl] at this; exact zero_ne_one this
  have hlamS_eq : Canon.lamS K K' ν β = lamS :=
    lamS_eq hν1 hν2.le hc ⟨φS, hφS_ne, hφS_L⟩ hdistS honlyS
  have hlamA_eq : Canon.lamA K K' ν β = lamA :=
    lamA_eq hν1 hν2.le hc ⟨φA, hφA_ne, hφA_L⟩ habsA honlyA
  have hphiA_eq : Canon.phiA K K' ν β hν1 hν2.le ha = φA :=
    phiA_eq hν1 hν2 ha hSa hka (by rwa [hlamA_eq]) (by rwa [hlamA_eq]) hφA_0
  have hrs_pos : 0 < 1 / 4 * ‖pocketZ0 (Canon.a K K' ν β) ν‖ :=
    lt_of_le_of_lt dist_nonneg hdistS
  have hra_pos : 0 < 2 * Canon.a K K' ν β * pocketN0 / kumG (Canon.a K K' ν β / 2) :=
    lt_of_le_of_lt (abs_nonneg _) habsA
  have hdistA : dist (lamA : ℂ) 0 <
      2 * Canon.a K K' ν β * pocketN0 / kumG (Canon.a K K' ν β / 2) := by
    rwa [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
  -- Align `psiA = ψA` via `rank_one_eigenrow`
  obtain ⟨ψA_r, hψAr_fac, hψAr_1, _, hψAr_uniq⟩ :=
    rank_one_eigenrow (res_isResolventOn hν1 hν2.le ha) (nonEig_L_isOpen hν1 hν2.le ha)
      (res_differentiableOn hν1 hν2.le ha) (res_isCompact hν1 hν2.le ha)
      hra_pos hSa hka (fun u μ hne heig hd =>
        honlyA u μ hne heig (by rwa [dist_zero_right] at hd))
      hdistA φA hφA_ne hφA_L
  have hψA_eq_r : ψA = ψA_r := by
    have h := hψAr_uniq ψA (fun U => by rw [← hL_eq]; exact hψA_eig U)
    rwa [hψA_1, one_smul] at h
  have hpsiA_eq : Canon.psiA K K' ν β hν1 hν2.le ha = ψA := by
    unfold Canon.psiA
    rw [hphiA_eq, hψA_eq_r]
    exact rankOneDual_eq hφA_ne hψAr_fac
  -- Align `phiS` and `psiS` up to a sign `s ∈ {1, -1}` and `hilbNorm φS`
  obtain ⟨s, hs_pm, hφS_sc⟩ :=
    real_eigen_eq_smul_canonUnitEigen hν1 hν2.le ha hrs_pos hSs hks hdistS hφS_L hφS_r hφS_ne
  have hφS_sc' : (φS : H2 (Canon.a K K' ν β)) =
      ((s * hilbNorm (φS : H2 (Canon.a K K' ν β)) : ℝ) : ℂ) •
        (Canon.phiS K K' ν β hν1 hν2.le ha : H2 (Canon.a K K' ν β)) := by
    unfold Canon.phiS; rwa [hlamS_eq]
  obtain ⟨ψS_r, hψSr_fac, hψSr_1, _, hψSr_uniq⟩ :=
    rank_one_eigenrow (res_isResolventOn hν1 hν2.le ha) (nonEig_L_isOpen hν1 hν2.le ha)
      (res_differentiableOn hν1 hν2.le ha) (res_isCompact hν1 hν2.le ha)
      hrs_pos hSs hks honlyS hdistS φS hφS_ne hφS_L
  have hψS_eq_r : ψS = ψS_r := by
    have h := hψSr_uniq ψS (fun U => by rw [← hL_eq]; exact hψS_eig U)
    rwa [hψS_1, one_smul] at h
  have hphiS_ne : (Canon.phiS K K' ν β hν1 hν2.le ha : H2 (Canon.a K K' ν β)) ≠ 0 := by
    intro h0; rw [h0, smul_zero] at hφS_sc'; exact hφS_ne hφS_sc'
  have hpsiS_eq : Canon.psiS K K' ν β hν1 hν2.le ha =
      ((s * hilbNorm (φS : H2 (Canon.a K K' ν β)) : ℝ) : ℂ) • ψS := by
    unfold Canon.psiS
    refine rankOneDual_eq hphiS_ne fun g => ?_
    unfold Canon.rieszS
    rw [hψSr_fac g, ← hψS_eq_r]
    conv_lhs => rw [hφS_sc']
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, smul_smul, mul_comm]
  exact ⟨hlamS_eq, hlamA_eq, hphiA_eq, hpsiA_eq, s, hs_pm, hφS_sc', hpsiS_eq⟩

set_option maxHeartbeats 1600000 in
/-- **Master static central-mode bundle for the constructed family**:
for every `ν ∈ [1/2, 1)` and all sufficiently large `β`, establishes EVERY static characterization,
biorthogonality, realness, normalization, Riesz factorization, and polynomial norm bound directly
for the named canonical objects `Canon.prof`, `Canon.L`, `Canon.res`, `Canon.lamS`, `Canon.lamA`,
`Canon.rieszS`, `Canon.rieszA`, `Canon.rieszC`, `Canon.phiS`, `Canon.phiA`, `Canon.psiS`,
`Canon.psiA`, `Canon.Ps`, `Canon.Pb`. -/
theorem canon_central_static_family (hF : ColdFamily K K') {ν : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ (Kw KN N_D : ℝ), 0 ≤ Kw ∧ 0 ≤ KN ∧ 0 ≤ N_D ∧
      ∃ β_min : ℝ, ∀ β ≥ β_min,
        0 < Canon.a K K' ν β ∧
        ∀ (ha : 0 < Canon.a K K' ν β),
          let a := Canon.a K K' ν β
          let H := H2 a
          let L := Canon.L K K' ν β hν1 hν2.le ha
          let φS := Canon.phiS K K' ν β hν1 hν2.le ha
          let φA := Canon.phiA K K' ν β hν1 hν2.le ha
          let ψS := Canon.psiS K K' ν β hν1 hν2.le ha
          let ψA := Canon.psiA K K' ν β hν1 hν2.le ha
          800 ≤ a ∧
          IsCanonProf K K' ν β (Canon.prof K K' ν β) ∧
          Continuous (Canon.prof K K' ν β).E ∧
          Continuous (Canon.prof K K' ν β).F ∧
          0 < Canon.mu K K' ν β ∧ Canon.mu K K' ν β ≤ 1 ∧
          0 < Canon.Ps K K' ν β ∧ 0 < Canon.Pb K K' ν β ∧
          Canon.Ps K K' ν β ≤ 2 * Canon.Pb K K' ν β ∧
          Canon.Pb K K' ν β ≤ 2 * Canon.Ps K K' ν β ∧
          -- Eigenvalue signs, sizes, isolation circles, and ranks
          Canon.lamS K K' ν β < 0 ∧ |Canon.lamS K K' ν β| ≤ 1 ∧
          0 < Canon.lamA K K' ν β ∧ |Canon.lamA K K' ν β| ≤ 1 ∧
          Canon.lamS K K' ν β ≠ Canon.lamA K K' ν β ∧
          sphere (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖) ⊆ nonEig L ∧
          dist (Canon.lamS K K' ν β : ℂ) (pocketZ0 a ν) < 1 / 4 * ‖pocketZ0 a ν‖ ∧
          Module.finrank ℂ (LinearMap.range
            (Canon.rieszS K K' ν β hν1 hν2.le ha : H →ₗ[ℂ] H)) = 1 ∧
          (∀ (w : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ), (w : H) ≠ 0 →
            L w = μ • (w : H) → dist μ (pocketZ0 a ν) < 1 / 4 * ‖pocketZ0 a ν‖ →
            μ = (Canon.lamS K K' ν β : ℂ)) ∧
          sphere (0 : ℂ) (2 * a * pocketN0 / kumG (a / 2)) ⊆ nonEig L ∧
          |Canon.lamA K K' ν β| < 2 * a * pocketN0 / kumG (a / 2) ∧
          Module.finrank ℂ (LinearMap.range
            (Canon.rieszA K K' ν β hν1 hν2.le ha : H →ₗ[ℂ] H)) = 1 ∧
          (∀ (w : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ), (w : H) ≠ 0 →
            L w = μ • (w : H) → ‖μ‖ < 2 * a * pocketN0 / kumG (a / 2) →
            μ = (Canon.lamA K K' ν β : ℂ)) ∧
          sphere (0 : ℂ) (1 / 32 * a) ⊆ nonEig L ∧
          (∀ (w : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ), (w : H) ≠ 0 →
            L w = μ • (w : H) → ‖μ‖ < 1 / 32 * a →
            μ = (Canon.lamS K K' ν β : ℂ) ∨ μ = (Canon.lamA K K' ν β : ℂ)) ∧
          -- Canonical columns: eigen-equations, normalizations, realness, canonical sign
          L φS = (Canon.lamS K K' ν β : ℂ) • (φS : H) ∧
          hilbNormSq (φS : H) = 1 ∧
          star (φS : H) = φS ∧
          HasCanonSign ha (φS : H) ∧
          formNormSq ha (φS : H).1 ≤ (N_D * (a + 1) ^ 17) ^ 2 ∧
          formNormSq ha (φS : H).2 ≤ (N_D * (a + 1) ^ 17) ^ 2 ∧
          L φA = (Canon.lamA K K' ν β : ℂ) • (φA : H) ∧
          ouRep ha (φA : H).1 0 = 1 ∧
          star (φA : H) = φA ∧
          -- Canonical dual rows: biorthogonality, Riesz factorizations, eigenrows, norm bounds
          ψS (φS : H) = 1 ∧ ψS (φA : H) = 0 ∧
          ψA (φS : H) = 0 ∧ ψA (φA : H) = 1 ∧
          (∀ g : H, Canon.rieszS K K' ν β hν1 hν2.le ha g = ψS g • (φS : H)) ∧
          (∀ g : H, Canon.rieszA K K' ν β hν1 hν2.le ha g = ψA g • (φA : H)) ∧
          (∀ U : (ouDomain ha).prod (ouDomain ha), ψS (L U) = (Canon.lamS K K' ν β : ℂ) * ψS (U : H)) ∧
          (∀ U : (ouDomain ha).prod (ouDomain ha), ψA (L U) = (Canon.lamA K K' ν β : ℂ) * ψA (U : H)) ∧
          ‖ψS‖ ≤ Real.sqrt 2 * Kw * (a + 1) ^ 18 ∧
          ‖ψA‖ ≤ KN * (a + 1) ^ 19 ∧
          ‖(φA : H)‖ ≤ KN * (a + 1) ^ 2 := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨_, _, _, _, Kw, KN, N_D, _, _, _, _, _, _, _, _, hKw0, hKN0, hND0, β_wg, hwg⟩ :=
    weakgaugev4_theorem_family hF hν1 hν2 (le_refl pocketN0)
  obtain ⟨β_pk, hpk⟩ := pocketv4_two_family hF hν1 hν2 (le_refl pocketN0)
    (ρ := 1 / 32) (by norm_num) le_rfl (ε := 1 / 2) (by norm_num)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, β_br, hbr⟩ :=
    BurnRows.burnlowv4_theorem_family hF (ρ := 1 / 32) (M := 1) (ω := tentBump) hν1 hν2
      (by norm_num) le_rfl zero_le_one tentBump_continuous tentBump_support tentBump_integral_ne_zero
  obtain ⟨β_sc, hsc⟩ := assembled_scales hF
  obtain ⟨β_Z, hZ⟩ := mZero_spec hF
  obtain ⟨β_asm, hasm⟩ := asm_facts hF
  refine ⟨Kw, KN, N_D, hKw0, hKN0, hND0,
    max (max (max (max β_wg β_pk) β_br) (max (max β_sc β_Z) β_asm)) 1, fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨⟨hβ_wg, hβ_pk⟩, hβ_br⟩, ⟨⟨hβ_sc, hβ_Z⟩, hβ_asm⟩⟩, hβ1⟩ := hβ
  obtain ⟨ha0, Pr₀, _, Pi_s_dom, Pi_amp_dom, _, _, ψ_s_phys, lamS₀, lamA₀, φS₀, φA₀, ψA₀,
    _, ha800, hPE₀, hPμ₀, hPF₀, hEc₀, hFc₀, hμ0, hμ1,
    hlamS₀_neg, hlamS₀_le1, hlamA₀_pos, hlamA₀_le1, hlam_ne, hactS₀, hactA₀,
    hφS₀_eig, hφS₀_hilb, hφS₀_star, hφS₀_f1, hφS₀_f2,
    hφA₀_eig, hφA₀_0, hφA₀_star,
    hψS₀_1, hψS₀_A, hψA₀_S, hψA₀_1, hψS₀_n, hψA₀_n, hφA₀_n,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hψS₀_eig, hψA₀_eig⟩ :=
    hwg β hβ_wg
  refine ⟨ha0, fun ha => ?_⟩
  obtain ⟨ha_pk, Pr_pk, R_pk, Ps_pk, lamS_pk, lamA_pk, hPE_pk, hPμ_pk, hPF_pk,
    _, hPs_pk_max, HR_pk,
    hlamS_pk_ex, hlamS_pk_neg, _, hSs_pk, hks_pk, hdistS_pk, honlyS_pk,
    hlamA_pk_ex, habsA_pk, _, hSa_pk, hka_pk, honlyA_pk,
    _, _, _, honly2_pk⟩ := hpk β hβ_pk
  obtain ⟨ha_br, Pr_br, _, _, _, _, _, hPE_br, hPμ_br, hPF_br, _,
    hS0_br, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hbr β hβ_br
  have hc := isCanonProf_of_exists hPE₀ hPμ₀ hPF₀
  have hL_pk : coupledLin ha_pk hν1 hν2.le Pr_pk.Vm Pr_pk.Bm (Pr_pk.Cm hν0) (Pr_pk.Rm hν0) =
      Canon.L K K' ν β hν1 hν2.le ha :=
    coupledLin_eq_canonL hν1 hν2.le ha hPE_pk hPμ_pk hPF_pk
  have hL_br : coupledLin ha_br hν1 hν2.le Pr_br.Vm Pr_br.Bm (Pr_br.Cm hν0) (Pr_br.Rm hν0) =
      Canon.L K K' ν β hν1 hν2.le ha :=
    coupledLin_eq_canonL hν1 hν2.le ha hPE_br hPμ_br hPF_br
  have hL_0 : coupledLin ha hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0) =
      Canon.L K K' ν β hν1 hν2.le ha :=
    coupledLin_eq_canonL hν1 hν2.le ha hPE₀ hPμ₀ hPF₀
  have hSs : sphere (pocketZ0 (Canon.a K K' ν β) ν) (1 / 4 * ‖pocketZ0 (Canon.a K K' ν β) ν‖) ⊆
      nonEig (Canon.L K K' ν β hν1 hν2.le ha) := by rw [← hL_pk]; exact hSs_pk
  have hSa : sphere (0 : ℂ) (2 * Canon.a K K' ν β * pocketN0 / kumG (Canon.a K K' ν β / 2)) ⊆
      nonEig (Canon.L K K' ν β hν1 hν2.le ha) := by rw [← hL_pk]; exact hSa_pk
  have hS0 : sphere (0 : ℂ) (1 / 32 * Canon.a K K' ν β) ⊆
      nonEig (Canon.L K K' ν β hν1 hν2.le ha) := by rw [← hL_br]; exact hS0_br
  have hHR_pk : IsResolventOn (Canon.L K K' ν β hν1 hν2.le ha)
      (nonEig (Canon.L K K' ν β hν1 hν2.le ha)) R_pk := by rw [← hL_pk]; exact HR_pk
  have hks : Module.finrank ℂ (LinearMap.range
      (Canon.rieszS K K' ν β hν1 hν2.le ha : H2 (Canon.a K K' ν β) →ₗ[ℂ] H2 (Canon.a K K' ν β))) = 1 := by
    unfold Canon.rieszS
    rw [← rieszP_res_eq hν1 hν2.le ha hHR_pk (by positivity) hSs]
    exact hks_pk
  have hka : Module.finrank ℂ (LinearMap.range
      (Canon.rieszA K K' ν β hν1 hν2.le ha : H2 (Canon.a K K' ν β) →ₗ[ℂ] H2 (Canon.a K K' ν β))) = 1 := by
    unfold Canon.rieszA
    have hra0 : 0 ≤ 2 * Canon.a K K' ν β * pocketN0 / kumG (Canon.a K K' ν β / 2) :=
      (abs_nonneg _).trans habsA_pk.le
    rw [← rieszP_res_eq hν1 hν2.le ha hHR_pk hra0 hSa]
    exact hka_pk
  -- Identify `lamS_pk = lamS₀` and `lamA_pk = lamA₀`
  have hlamS_pk_eq : Canon.lamS K K' ν β = lamS_pk :=
    actualLamS_eq hν1 hν2.le hPE_pk hPμ_pk hPF_pk hlamS_pk_ex hdistS_pk honlyS_pk
  have hlamA_pk_eq : Canon.lamA K K' ν β = lamA_pk :=
    actualLamA_eq hν1 hν2.le hPE_pk hPμ_pk hPF_pk hlamA_pk_ex habsA_pk honlyA_pk
  have hlamS_eq0 : lamS₀ = lamS_pk := hactS₀.symm.trans hlamS_pk_eq
  have hlamA_eq0 : lamA₀ = lamA_pk := hactA₀.symm.trans hlamA_pk_eq
  let φS₀' : (ouDomain ha).prod (ouDomain ha) := φS₀
  let φA₀' : (ouDomain ha).prod (ouDomain ha) := φA₀
  let ψS₀' : H2 (Canon.a K K' ν β) →L[ℂ] ℂ := ψ_s_phys β
  let ψA₀' : H2 (Canon.a K K' ν β) →L[ℂ] ℂ := ψA₀
  have hφS₀_hilb' : hilbNormSq (φS₀' : H2 (Canon.a K K' ν β)) = 1 := hφS₀_hilb
  have hφS₀_ne : (φS₀' : H2 (Canon.a K K' ν β)) ≠ 0 := by
    intro h0
    have h1 := hφS₀_hilb'
    rw [h0] at h1
    have h0sq : hilbNormSq (0 : H2 (Canon.a K K' ν β)) = 0 := (hilbNormSq_eq_zero_iff 0).mpr rfl
    linarith only [h1, h0sq]
  have honlyS : ∀ (w : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ), (w : H2 (Canon.a K K' ν β)) ≠ 0 →
      Canon.L K K' ν β hν1 hν2.le ha w = μ • (w : H2 (Canon.a K K' ν β)) →
      dist μ (pocketZ0 (Canon.a K K' ν β) ν) < 1 / 4 * ‖pocketZ0 (Canon.a K K' ν β) ν‖ →
      μ = (lamS₀ : ℂ) := by
    intro w μ hne heig hd
    rw [hlamS_eq0]
    exact honlyS_pk w μ hne (by rw [← hL_pk] at heig; exact heig) hd
  have honlyA : ∀ (w : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ), (w : H2 (Canon.a K K' ν β)) ≠ 0 →
      Canon.L K K' ν β hν1 hν2.le ha w = μ • (w : H2 (Canon.a K K' ν β)) →
      ‖μ‖ < 2 * Canon.a K K' ν β * pocketN0 / kumG (Canon.a K K' ν β / 2) →
      μ = (lamA₀ : ℂ) := by
    intro w μ hne heig hd
    rw [hlamA_eq0]
    exact honlyA_pk w μ hne (by rw [← hL_pk] at heig; exact heig) hd
  obtain ⟨hlamS_c, hlamA_c, hphiA_c, hpsiA_c, s, hs_pm, hφS_sc, hpsiS_c⟩ :=
    align_static_central_at hν1 hν2 ha hPE₀ hPμ₀ hPF₀
      hSs hks (by rwa [hlamS_eq0]) honlyS
      hSa hka (by rwa [hlamA_eq0]) honlyA
      (φS := φS₀') (φA := φA₀') (ψS := ψS₀') (ψA := ψA₀')
      hφS₀_eig hφS₀_star hφS₀_ne hφA₀_eig hφA₀_0
      hψS₀_1 hψS₀_eig hψA₀_1 hψA₀_eig
  have hhilb1 : hilbNorm (φS₀' : H2 (Canon.a K K' ν β)) = 1 := by
    unfold hilbNorm; rw [hφS₀_hilb', Real.sqrt_one]
  rw [hhilb1, mul_one] at hφS_sc hpsiS_c
  have hs_sq : s * s = 1 := by rcases hs_pm with rfl | rfl <;> norm_num
  have hs_norm : ‖(s : ℂ)‖ = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; rcases hs_pm with rfl | rfl <;> norm_num
  have hφS_eq_s : (Canon.phiS K K' ν β hν1 hν2.le ha : H2 (Canon.a K K' ν β)) =
      (s : ℂ) • (φS₀' : H2 (Canon.a K K' ν β)) := by
    rw [hφS_sc, smul_smul, ← Complex.ofReal_mul, hs_sq, Complex.ofReal_one, one_smul]
  have hφS_dom_eq : Canon.phiS K K' ν β hν1 hν2.le ha = (s : ℂ) • φS₀' :=
    Subtype.ext hφS_eq_s
  -- Canonical unit-eigen properties of `Canon.phiS`
  have hφS_L0 : Canon.L K K' ν β hν1 hν2.le ha φS₀' = (Canon.lamS K K' ν β : ℂ) • (φS₀' : H2 (Canon.a K K' ν β)) := by
    rw [hlamS_c, ← hL_0]; exact hφS₀_eig
  obtain ⟨hcS_eig, hcS_r, hcS_n, hcS_s⟩ :=
    canonUnitEigen_spec hν1 hν2.le ha ⟨φS₀', hφS_L0, hφS₀_star, hφS₀_ne⟩
  -- Scale comparison `Ps` vs `Pb`
  obtain ⟨hy, hG⟩ := hZ β hβ_Z ν hνI
  have hAsm := hasm β hβ_asm ν hνI _ hy hG
  obtain ⟨_, _, ξm, hξm0, hξm_max, hξm_sc⟩ := hsc β hβ_sc ν hνI _ hy hG
  have hPs_eq : Canon.Ps K K' ν β = asmP K K' β ν (mZero K K' β ν) ξm :=
    Ps_eq_of_maximizer hξm0 hξm_max
  have hPb_pos : 0 < Canon.Pb K K' ν β :=
    lt_of_lt_of_le (by norm_num) (show (10 : ℝ) ^ 8 ≤ Canon.Pb K K' ν β from hAsm.hPb)
  have hPs_pos : 0 < Canon.Ps K K' ν β := by
    rw [hPs_eq]; unfold asmP; exact Real.sqrt_pos.mpr (div_pos (mul_pos two_pos (Real.exp_pos _)) hν0)
  have hPs_Pb_bounds : Canon.Ps K K' ν β ≤ 2 * Canon.Pb K K' ν β ∧
      Canon.Pb K K' ν β ≤ 2 * Canon.Ps K K' ν β := by
    have hβ0 : 0 < β := by linarith only [hβ1]
    have hw_diff_half : |asmW K K' β ν (mZero K K' β ν) ξm -
        Real.log (ν * Canon.Pb K K' ν β ^ 2 / 2)| ≤ 1 / 2 := by
      have hcz2 : 2 ≤ cutZ β := by unfold cutZ; linarith only [hAsm.hlog]
      have hcz5 : 32 ≤ cutZ β ^ 5 := by
        calc (32 : ℝ) = 2 ^ 5 := by norm_num
          _ ≤ cutZ β ^ 5 := pow_le_pow_left₀ zero_le_two hcz2 5
      have h1 : 10 ^ 28 * asmEps K K' β ν ≤ 2 * 10 ^ 28 * cutZ β ^ 2 / β := by
        calc 10 ^ 28 * asmEps K K' β ν ≤ 10 ^ 28 * (2 * cutZ β ^ 2 / β) :=
              mul_le_mul_of_nonneg_left hAsm.hεβ (by positivity)
          _ = 2 * 10 ^ 28 * cutZ β ^ 2 / β := by ring
      have h2 : 2 * 10 ^ 28 * cutZ β ^ 2 / β ≤ 1 / 32 := by
        rw [div_le_iff₀ hβ0]
        have h7 : 2 * 10 ^ 28 * cutZ β ^ 2 * 32 ≤ 2 * 10 ^ 28 * cutZ β ^ 7 := by
          calc 2 * 10 ^ 28 * cutZ β ^ 2 * 32
              ≤ 2 * 10 ^ 28 * cutZ β ^ 2 * cutZ β ^ 5 :=
                mul_le_mul_of_nonneg_left hcz5 (by positivity)
            _ = 2 * 10 ^ 28 * cutZ β ^ 7 := by ring
        linarith only [h7, hAsm.hbig]
      exact hξm_sc.trans (h1.trans (h2.trans (by norm_num)))
    have hPs_exp : Canon.Ps K K' ν β = Canon.Pb K K' ν β *
        Real.exp ((asmW K K' β ν (mZero K K' β ν) ξm - Real.log (ν * Canon.Pb K K' ν β ^ 2 / 2)) / 2) := by
      rw [hPs_eq]; unfold asmP
      have hpos : 0 < ν * Canon.Pb K K' ν β ^ 2 / 2 := by positivity
      have hsq : (Canon.Pb K K' ν β * Real.exp ((asmW K K' β ν (mZero K K' β ν) ξm -
          Real.log (ν * Canon.Pb K K' ν β ^ 2 / 2)) / 2)) ^ 2 =
          2 * Real.exp (asmW K K' β ν (mZero K K' β ν) ξm) / ν := by
        rw [mul_pow, ← Real.exp_nat_mul]
        have he : (2 : ℕ) * ((asmW K K' β ν (mZero K K' β ν) ξm -
            Real.log (ν * Canon.Pb K K' ν β ^ 2 / 2)) / 2) =
            asmW K K' β ν (mZero K K' β ν) ξm - Real.log (ν * Canon.Pb K K' ν β ^ 2 / 2) := by
          push_cast; ring
        rw [he, Real.exp_sub, Real.exp_log hpos]
        field_simp [hν0.ne', hPb_pos.ne']
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Canon.Pb K K' ν β *
        Real.exp ((asmW K K' β ν (mZero K K' β ν) ξm - Real.log (ν * Canon.Pb K K' ν β ^ 2 / 2)) / 2)), hsq]
    let u := (asmW K K' β ν (mZero K K' β ν) ξm - Real.log (ν * Canon.Pb K K' ν β ^ 2 / 2)) / 2
    have hu14 : |u| ≤ 1 / 4 := by
      simp only [u]; rw [abs_div, abs_two]; linarith only [hw_diff_half]
    have hexp_le : Real.exp u ≤ 2 := by
      have h1m : 1 / 2 ≤ 1 - u := by linarith only [(abs_le.mp hu14).2]
      have h2 := Real.add_one_le_exp (-u)
      have h3 : Real.exp u ≤ (1 - u)⁻¹ := by
        rw [← inv_inv (Real.exp u), ← Real.exp_neg]
        exact inv_anti₀ (by linarith only [h1m]) (by linarith only [h2])
      have h4 : (1 - u)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith only [h1m]) two_pos]; linarith only [h1m]
      exact h3.trans h4
    have hexp_ge : 1 / 2 ≤ Real.exp u := by
      have h1 := Real.add_one_le_exp u
      linarith only [h1, (abs_le.mp hu14).1]
    constructor
    · rw [hPs_exp]; exact (mul_le_mul_of_nonneg_left hexp_le hPb_pos.le).trans_eq (mul_comm _ _)
    · rw [hPs_exp]
      have h1 := mul_le_mul_of_nonneg_left hexp_ge hPb_pos.le
      linarith only [h1]
  -- Form norms of `Canon.phiS` = `(s : ℂ) • φS₀`
  have hfm_s1 : formNormSq ha (Canon.phiS K K' ν β hν1 hν2.le ha : H2 _).1 ≤
      (N_D * (Canon.a K K' ν β + 1) ^ 17) ^ 2 := by
    rw [hφS_eq_s, Prod.smul_fst, formNormSq_smul, hs_norm, one_pow, one_mul]
    exact hφS₀_f1
  have hfm_s2 : formNormSq ha (Canon.phiS K K' ν β hν1 hν2.le ha : H2 _).2 ≤
      (N_D * (Canon.a K K' ν β + 1) ^ 17) ^ 2 := by
    rw [hφS_eq_s, Prod.smul_snd, formNormSq_smul, hs_norm, one_pow, one_mul]
    exact hφS₀_f2
  -- Riesz factorizations for `rieszS` and `rieszA`
  have hrieszS_fac : ∀ g : H2 (Canon.a K K' ν β),
      Canon.rieszS K K' ν β hν1 hν2.le ha g =
        Canon.psiS K K' ν β hν1 hν2.le ha g • (Canon.phiS K K' ν β hν1 hν2.le ha : H2 _) := by
    intro g
    have hrs_pos : 0 < 1 / 4 * ‖pocketZ0 (Canon.a K K' ν β) ν‖ :=
      lt_of_le_of_lt dist_nonneg hdistS_pk
    obtain ⟨ψ, hψ_fac, _, _, _⟩ :=
      rank_one_eigenrow (res_isResolventOn hν1 hν2.le ha) (nonEig_L_isOpen hν1 hν2.le ha)
        (res_differentiableOn hν1 hν2.le ha) (res_isCompact hν1 hν2.le ha)
        hrs_pos hSs hks (by rw [hlamS_c]; exact honlyS)
        (by rw [hlamS_c, hlamS_eq0]; exact hdistS_pk)
        (Canon.phiS K K' ν β hν1 hν2.le ha)
        (by rw [hφS_eq_s]; exact smul_ne_zero (by rcases hs_pm with rfl | rfl <;> norm_num) hφS₀_ne)
        hcS_eig
    exact rankOneDual_spec ⟨ψ, hψ_fac⟩ g
  have hφA₀_0' : ouRep ha (φA₀' : H2 (Canon.a K K' ν β)).1 0 = 1 := hφA₀_0
  have hφA₀_eig' : coupledOp ha hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0) φA₀' =
      (lamA₀ : ℂ) • (φA₀' : H2 (Canon.a K K' ν β)) := hφA₀_eig
  have hφA₀_star' : star (φA₀' : H2 (Canon.a K K' ν β)) = (φA₀' : H2 (Canon.a K K' ν β)) := hφA₀_star
  have hψS₀_1' : ψS₀' (φS₀' : H2 (Canon.a K K' ν β)) = 1 := hψS₀_1
  have hψS₀_A' : ψS₀' (φA₀' : H2 (Canon.a K K' ν β)) = 0 := hψS₀_A
  have hψA₀_S' : ψA₀' (φS₀' : H2 (Canon.a K K' ν β)) = 0 := hψA₀_S
  have hψA₀_1' : ψA₀' (φA₀' : H2 (Canon.a K K' ν β)) = 1 := hψA₀_1
  have hψS₀_eig' : ∀ U : (ouDomain ha).prod (ouDomain ha),
      ψS₀' (coupledLin ha hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0) U) =
        (lamS₀ : ℂ) * ψS₀' (U : H2 (Canon.a K K' ν β)) := hψS₀_eig
  have hψA₀_eig' : ∀ U : (ouDomain ha).prod (ouDomain ha),
      ψA₀' (coupledLin ha hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0) U) =
        (lamA₀ : ℂ) * ψA₀' (U : H2 (Canon.a K K' ν β)) := hψA₀_eig
  have hψS₀_n' : ‖ψS₀'‖ ≤ Real.sqrt 2 * Kw * (Canon.a K K' ν β + 1) ^ 18 := hψS₀_n
  have hψA₀_n' : ‖ψA₀'‖ ≤ KN * (Canon.a K K' ν β + 1) ^ 19 := hψA₀_n
  have hφA₀_n' : ‖(φA₀' : H2 (Canon.a K K' ν β))‖ ≤ KN * (Canon.a K K' ν β + 1) ^ 2 := hφA₀_n
  have hrieszA_fac : ∀ g : H2 (Canon.a K K' ν β),
      Canon.rieszA K K' ν β hν1 hν2.le ha g =
        Canon.psiA K K' ν β hν1 hν2.le ha g • (Canon.phiA K K' ν β hν1 hν2.le ha : H2 (Canon.a K K' ν β)) := by
    intro g
    have hra_pos : 0 < 2 * Canon.a K K' ν β * pocketN0 / kumG (Canon.a K K' ν β / 2) :=
      lt_of_le_of_lt (abs_nonneg _) habsA_pk
    have hφA_ne : (φA₀' : H2 (Canon.a K K' ν β)) ≠ 0 := by
      intro h0; have := hφA₀_0'
      rw [h0, Prod.fst_zero, CentralSp.ouRep_zero ha le_rfl] at this; exact zero_ne_one this
    obtain ⟨ψ, hψ_fac, _, _, _⟩ :=
      rank_one_eigenrow (res_isResolventOn hν1 hν2.le ha) (nonEig_L_isOpen hν1 hν2.le ha)
        (res_differentiableOn hν1 hν2.le ha) (res_isCompact hν1 hν2.le ha)
        hra_pos hSa hka
        (lam := (Canon.lamA K K' ν β : ℂ))
        (fun u μ hne heig hd => by rw [hlamA_c]; exact honlyA u μ hne heig (by rwa [dist_zero_right] at hd))
        (by rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, hlamA_c, hlamA_eq0]; exact habsA_pk)
        (Canon.phiA K K' ν β hν1 hν2.le ha) (by rw [hphiA_c]; exact hφA_ne)
        (by rw [hphiA_c, hlamA_c, ← hL_0]; exact hφA₀_eig')
    exact rankOneDual_spec ⟨ψ, hψ_fac⟩ g
  refine ⟨ha800, hc, ?_, ?_, ?_, ?_, hPs_pos, hPb_pos, hPs_Pb_bounds.1, hPs_Pb_bounds.2,
    ?_, ?_, ?_, ?_, ?_,
    hSs, ?_, hks, ?_,
    hSa, ?_, hka, ?_,
    hS0, ?_,
    hcS_eig, hcS_n, hcS_r, hcS_s, hfm_s1, hfm_s2,
    ?_, ?_, ?_,
    ?_, ?_, ?_, ?_,
    hrieszS_fac, hrieszA_fac,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hc.1, ← hPE₀]; exact hEc₀
  · have hFeq : (Canon.prof K K' ν β).F = Pr₀.F := funext fun x => (congrFun hc.2.2 x).trans (hPF₀ x).symm
    rw [hFeq]; exact hFc₀
  · have hPμ₀' : Pr₀.μ = Canon.mu K K' ν β := hPμ₀; rwa [← hPμ₀']
  · have hPμ₀' : Pr₀.μ = Canon.mu K K' ν β := hPμ₀; rwa [← hPμ₀']
  · rwa [hlamS_c]
  · rwa [hlamS_c]
  · rwa [hlamA_c]
  · rwa [hlamA_c]
  · rwa [hlamS_c, hlamA_c]
  · rwa [hlamS_c, hlamS_eq0]
  · intro w μ hne heig hd; rw [hlamS_c]; exact honlyS w μ hne heig hd
  · rwa [hlamA_c, hlamA_eq0]
  · intro w μ hne heig hd; rw [hlamA_c]; exact honlyA w μ hne heig hd
  · intro w μ hne heig hd
    rw [hlamS_c, hlamA_c, hlamS_eq0, hlamA_eq0]
    exact honly2_pk w μ hne (by rw [← hL_pk] at heig; exact heig) hd
  · rw [hphiA_c, hlamA_c, ← hL_0]; exact hφA₀_eig'
  · rw [hphiA_c]; exact hφA₀_0'
  · rw [hphiA_c]; exact hφA₀_star'
  · rw [hpsiS_c, hφS_eq_s, FunLike.coe_smul, Pi.smul_apply, map_smul, hψS₀_1', smul_eq_mul,
      smul_eq_mul, mul_one, ← Complex.ofReal_mul, hs_sq, Complex.ofReal_one]
  · rw [hpsiS_c, hphiA_c, FunLike.coe_smul, Pi.smul_apply, hψS₀_A', smul_zero]
  · rw [hpsiA_c, hφS_eq_s, map_smul, hψA₀_S', smul_zero]
  · rw [hpsiA_c, hphiA_c, hψA₀_1']
  · intro U
    simp only [hpsiS_c, hlamS_c, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [← hL_0, hψS₀_eig' U]
    ring
  · intro U; rw [hpsiA_c, hlamA_c, ← hL_0, hψA₀_eig' U]
  · rw [hpsiS_c, norm_smul, hs_norm, one_mul]; exact hψS₀_n'
  · rw [hpsiA_c]; exact hψA₀_n'
  · rw [hphiA_c]; exact hφA₀_n'

/-- Independence of `actualLamA` and `Canon.rieszAN0` from `N₀ ≥ pocketN0` for all large `β`. -/
lemma actualLamA_and_rieszAN0_eq_family (hF : ColdFamily K K') {ν N₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) :
    ∃ β_min : ℝ, ∀ β ≥ β_min,
      actualLamA K K' ν N₀ β = Canon.lamA K K' ν β ∧
      ∀ (ha : 0 < Canon.a K K' ν β),
        sphere (0 : ℂ) (2 * Canon.a K K' ν β * N₀ / kumG (Canon.a K K' ν β / 2)) ⊆
          nonEig (Canon.L K K' ν β hν1 hν2.le ha) ∧
        Canon.rieszAN0 K K' ν N₀ β hν1 hν2.le ha = Canon.rieszA K K' ν β hν1 hν2.le ha := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  obtain ⟨_, _, _, _, _, _, β_st, hst⟩ := canon_central_static_family hF hν1 hν2
  obtain ⟨β_pk, hpk⟩ := pocketv4_two_family hF hν1 hν2 hN₀
    (ρ := 1 / 32) (by norm_num) le_rfl (ε := 1 / 2) (by norm_num)
  refine ⟨max β_st β_pk, fun β hβ => ?_⟩
  obtain ⟨ha0, hstβ⟩ := hst β ((le_max_left _ _).trans hβ)
  obtain ⟨ha_pk, Pr_pk, R_pk, _, _, lamA_pk, hPE_pk, hPμ_pk, hPF_pk, _, _, HR_pk,
    _, _, _, _, _, _, _,
    _, habsA_pk, _, hSa_pk, hka_pk, honlyA_pk, _, _, _, _⟩ :=
    hpk β ((le_max_right _ _).trans hβ)
  have hS := hstβ ha0
  obtain ⟨_, hc, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, hSa0, habsA0, hka0, honlyA0, _, _,
    _, _, _, _, _, _, hφA_eig, hφA0, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hS
  have hL_pk : coupledLin ha_pk hν1 hν2.le Pr_pk.Vm Pr_pk.Bm (Pr_pk.Cm hν0) (Pr_pk.Rm hν0) =
      Canon.L K K' ν β hν1 hν2.le ha0 :=
    coupledLin_eq_canonL hν1 hν2.le ha0 hPE_pk hPμ_pk hPF_pk
  have hOp_pk : ∀ w : (ouDomain ha0).prod (ouDomain ha0),
      coupledOp ha0 hν1 hν2.le Pr_pk.Vm Pr_pk.Bm (Pr_pk.Cm hν0) (Pr_pk.Rm hν0) w =
      Canon.L K K' ν β hν1 hν2.le ha0 w :=
    coupledOp_eq_canonL hν1 hν2.le ha0 hPE_pk hPμ_pk hPF_pk
  have hHR_pk : IsResolventOn (Canon.L K K' ν β hν1 hν2.le ha0)
      (nonEig (Canon.L K K' ν β hν1 hν2.le ha0)) R_pk := by rw [← hL_pk]; exact HR_pk
  have hSaN : sphere (0 : ℂ) (2 * Canon.a K K' ν β * N₀ / kumG (Canon.a K K' ν β / 2)) ⊆
      nonEig (Canon.L K K' ν β hν1 hν2.le ha0) := by rw [← hL_pk]; exact hSa_pk
  have hφA_ne : (Canon.phiA K K' ν β hν1 hν2.le ha0 : H2 (Canon.a K K' ν β)) ≠ 0 := by
    intro h0; have := hφA0
    rw [h0, Prod.fst_zero, CentralSp.ouRep_zero ha0 le_rfl] at this; exact zero_ne_one this
  have hrad_le : 2 * Canon.a K K' ν β * pocketN0 / kumG (Canon.a K K' ν β / 2) ≤
      2 * Canon.a K K' ν β * N₀ / kumG (Canon.a K K' ν β / 2) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN₀ (by positivity))
      (kumG_pos (half_pos ha0)).le
  have hlamA_eq_pk : Canon.lamA K K' ν β = lamA_pk :=
    Complex.ofReal_injective (honlyA_pk (Canon.phiA K K' ν β hν1 hν2.le ha0)
      (Canon.lamA K K' ν β : ℂ) hφA_ne
      ((hOp_pk _).trans hφA_eig)
      (by rw [Complex.norm_real, Real.norm_eq_abs]; exact lt_of_lt_of_le habsA0 hrad_le))
  have honlyAN : ∀ (w : (ouDomain ha0).prod (ouDomain ha0)) (μ : ℂ),
      (w : H2 (Canon.a K K' ν β)) ≠ 0 →
      Canon.L K K' ν β hν1 hν2.le ha0 w = μ • (w : H2 (Canon.a K K' ν β)) →
      ‖μ‖ < 2 * Canon.a K K' ν β * N₀ / kumG (Canon.a K K' ν β / 2) →
      μ = (Canon.lamA K K' ν β : ℂ) := by
    intro w μ hne heig hlt
    rw [hlamA_eq_pk]
    exact honlyA_pk w μ hne ((hOp_pk w).trans heig) hlt
  have hact_eq : actualLamA K K' ν N₀ β = Canon.lamA K K' ν β :=
    actualLamA_eq_lamA hν1 hν2.le hN₀ hc ⟨_, hφA_ne, hφA_eig⟩ habsA0 honlyAN
  refine ⟨hact_eq, fun ha => ⟨hSaN, ?_⟩⟩
  have hr0_pos : 0 < 2 * Canon.a K K' ν β * pocketN0 / kumG (Canon.a K K' ν β / 2) :=
    lt_of_le_of_lt (abs_nonneg _) habsA0
  have hrN_pos : 0 < 2 * Canon.a K K' ν β * N₀ / kumG (Canon.a K K' ν β / 2) :=
    lt_of_lt_of_le hr0_pos hrad_le
  have hkaN : Module.finrank ℂ (LinearMap.range
      (Canon.rieszAN0 K K' ν N₀ β hν1 hν2.le ha :
        H2 (Canon.a K K' ν β) →ₗ[ℂ] H2 (Canon.a K K' ν β))) = 1 := by
    unfold Canon.rieszAN0
    rw [← rieszP_res_eq hν1 hν2.le ha hHR_pk hrN_pos.le hSaN]
    exact hka_pk
  exact rieszP_eq_of_same_simple_eigen (res_isResolventOn hν1 hν2.le ha)
    (nonEig_L_isOpen hν1 hν2.le ha) (res_differentiableOn hν1 hν2.le ha)
    (res_isCompact hν1 hν2.le ha) hrN_pos hr0_pos hSaN hSa0 hkaN hka0
    (fun u μ hne heig hd => honlyAN u μ hne heig (by rwa [dist_zero_right] at hd))
    (fun u μ hne heig hd => honlyA0 u μ hne heig (by rwa [dist_zero_right] at hd))
    (by rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact lt_of_lt_of_le habsA0 hrad_le)
    (by rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact habsA0)
    hφA_ne hφA_eig

end StaticBundle

/-! ### Section 3: Four Static Headline Theorems (Track R Item 0) -/

section StaticHeadlines

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 800000 in
/-- **Corollary `centralspacev4:dilationnorm`** (`paper.txt` lines 11147–11162) for the named
canonical central columns `Canon.phiS` and `Canon.phiA`:
for every fixed `ν ∈ [1/2, 1)`, there exist `C_dil ≥ 0` and `β_min` such that for all `β ≥ β_min`,
both `D φ_s` and `D φ_amp` satisfy `‖D φ_i‖_{X²} ≤ C_dil (a + 1)^22` (in both `Prod` norm and
Hilbert `X²` norm `hilbNorm`). -/
theorem centralspacev4_dilationnorm_canon (hF : ColdFamily K K') {ν : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ (C_dil β_min : ℝ), 0 ≤ C_dil ∧ ∀ β ≥ β_min,
      0 < Canon.a K K' ν β ∧
      ∀ (ha : 0 < Canon.a K K' ν β),
        let a := Canon.a K K' ν β
        let DφS := -dom0Dil ha (dom0OfDom ha (Canon.phiS K K' ν β hν1 hν2.le ha))
        let DφA := -dom0Dil ha (dom0OfDom ha (Canon.phiA K K' ν β hν1 hν2.le ha))
        ‖DφS‖ ≤ C_dil * (a + 1) ^ 22 ∧
        hilbNorm DφS ≤ Real.sqrt 2 * C_dil * (a + 1) ^ 22 ∧
        ‖DφA‖ ≤ C_dil * (a + 1) ^ 22 ∧
        hilbNorm DφA ≤ Real.sqrt 2 * C_dil * (a + 1) ^ 22 := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  obtain ⟨K_h, C_h, _, N_D, _, _, _, _, _, hCh0, _, hND0, _, _, _, β_hot, hhot⟩ :=
    CentralSp.centralspacev4_hot_family hF hν1 hν2 (le_refl pocketN0) (r := 1 / 4) (by norm_num)
      le_rfl (K_strip := 0) le_rfl (Hexp := 1) one_pos (q := 0) le_rfl
  obtain ⟨_, _, _, _, _, _, β_st, hst⟩ := canon_central_static_family hF hν1 hν2
  refine ⟨2 * N_D + 6 * C_h, max β_hot β_st, by positivity, fun β hβ => ?_⟩
  obtain ⟨ha0, hstβ⟩ := hst β ((le_max_right _ _).trans hβ)
  refine ⟨ha0, fun ha => ?_⟩
  obtain ⟨ha', Pr, R, Ps, lamS, lamA, φS_raw, φA_raw, ψA, hPE, hPμ, hPF, _, _, ha800_raw, _, hDir, HR,
    hlamS_neg, hlamS_le1, _, hφS_eig_raw, hφS_norm_raw, hφS_star_raw, _, _, hlamA_lt_raw, _, hlamA_le1,
    hφA_eig_raw, hφA0_raw, _, _, hφA_star_raw, _, _, _, _, _, hφS_f1_raw, hφS_f2_raw, hφA_f1_raw, hφA_f2_raw,
    _, hxh2, hS_pt_raw, hA_pt_raw, _, _, _, _, _, _, _, _⟩ := hhot β ((le_max_left _ _).trans hβ)
  let φS : (ouDomain ha).prod (ouDomain ha) := φS_raw
  let φA : (ouDomain ha).prod (ouDomain ha) := φA_raw
  have ha800 : 800 ≤ Canon.a K K' ν β := ha800_raw
  have hlamA_lt : |lamA| < 2 * Canon.a K K' ν β * pocketN0 / kumG (Canon.a K K' ν β / 2) := hlamA_lt_raw
  have hφS_eig : coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) φS =
      (lamS : ℂ) • (φS : H2 (Canon.a K K' ν β)) := hφS_eig_raw
  have hφS_norm : ‖(φS : H2 (Canon.a K K' ν β))‖ = 1 := hφS_norm_raw
  have hφS_star : star (φS : H2 (Canon.a K K' ν β)) = (φS : H2 (Canon.a K K' ν β)) := hφS_star_raw
  have hφA_eig : coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) φA =
      (lamA : ℂ) • (φA : H2 (Canon.a K K' ν β)) := hφA_eig_raw
  have hφA0 : ouRep ha (φA : H2 (Canon.a K K' ν β)).1 0 = 1 := hφA0_raw
  have hφS_f1 : formNormSq ha (φS : H2 (Canon.a K K' ν β)).1 ≤ (N_D * (Canon.a K K' ν β + 1) ^ 17) ^ 2 := hφS_f1_raw
  have hφS_f2 : formNormSq ha (φS : H2 (Canon.a K K' ν β)).2 ≤ (N_D * (Canon.a K K' ν β + 1) ^ 17) ^ 2 := hφS_f2_raw
  have hφA_f1 : formNormSq ha (φA : H2 (Canon.a K K' ν β)).1 ≤ (N_D * (Canon.a K K' ν β + 1) ^ 17) ^ 2 := hφA_f1_raw
  have hφA_f2 : formNormSq ha (φA : H2 (Canon.a K K' ν β)).2 ≤ (N_D * (Canon.a K K' ν β + 1) ^ 17) ^ 2 := hφA_f2_raw
  have hS_pt : ∀ x ≥ xof Ps innerC0 (K_h * Real.log Ps),
      ‖ouRepD ha (φS : H2 (Canon.a K K' ν β)).1 x‖ ≤ C_h * (Canon.a K K' ν β + 1) ^ 22 * Ps ^ (-(1 : ℝ)) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
      ‖ouRepD ha (φS : H2 (Canon.a K K' ν β)).2 x‖ ≤ C_h * (Canon.a K K' ν β + 1) ^ 22 * (|lamS| + Ps ^ (-(1 : ℝ))) * (1 + x) ^ (-(1 / 2 : ℝ)) :=
    fun x hx => ⟨(hS_pt_raw x hx).2.2.1, (hS_pt_raw x hx).2.2.2.2⟩
  have hA_pt : ∀ x ≥ xof Ps innerC0 (K_h * Real.log Ps),
      ‖ouRepD ha (φA : H2 (Canon.a K K' ν β)).1 x‖ ≤ C_h * (Canon.a K K' ν β + 1) ^ 22 * Ps ^ (-(1 : ℝ)) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
      ‖ouRepD ha (φA : H2 (Canon.a K K' ν β)).2 x‖ ≤ C_h * (Canon.a K K' ν β + 1) ^ 22 * (|lamA| + Ps ^ (-(1 : ℝ))) * (1 + x) ^ (-(1 / 2 : ℝ)) :=
    fun x hx => ⟨(hA_pt_raw x hx).2.2.1, (hA_pt_raw x hx).2.2.2.2⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _,
    hlamS_c_neg, _, hlamA_c_pos, _, _,
    hSs, hdistS, hks, honlyS, hSa, habsA, hka, honlyA, _, honly2,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hstβ ha
  have hL_eq : ∀ w, coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) w =
      Canon.L K K' ν β hν1 hν2.le ha w :=
    coupledOp_eq_canonL hν1 hν2.le ha hPE hPμ hPF
  have hφS_ne : (φS : H2 (Canon.a K K' ν β)) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hφS_norm; exact zero_ne_one hφS_norm
  have hφA_ne : (φA : H2 (Canon.a K K' ν β)) ≠ 0 := by
    intro h0; have := hφA0
    rw [h0, Prod.fst_zero, CentralSp.ouRep_zero ha le_rfl] at this; exact zero_ne_one this
  have hlamA_eq : lamA = Canon.lamA K K' ν β :=
    Complex.ofReal_injective (honlyA φA (lamA : ℂ) hφA_ne (by rw [← hL_eq]; exact hφA_eig)
      (by rwa [Complex.norm_real, Real.norm_eq_abs]))
  have hlamS_eq : lamS = Canon.lamS K K' ν β := by
    have hlt : ‖(lamS : ℂ)‖ < 1 / 32 * Canon.a K K' ν β := by
      rw [Complex.norm_real, Real.norm_eq_abs]; linarith only [hlamS_le1, ha800]
    rcases honly2 φS (lamS : ℂ) hφS_ne (by rw [← hL_eq]; exact hφS_eig) hlt with h | h
    · exact Complex.ofReal_injective h
    · exfalso; have := Complex.ofReal_injective h; linarith only [this, hlamS_neg, hlamA_c_pos]
  have hphiA_eq : Canon.phiA K K' ν β hν1 hν2.le ha = φA :=
    phiA_eq hν1 hν2 ha hSa hka habsA (by rw [← hlamA_eq, ← hL_eq]; exact hφA_eig) hφA0
  have hrs_pos : 0 < 1 / 4 * ‖pocketZ0 (Canon.a K K' ν β) ν‖ := lt_of_le_of_lt dist_nonneg hdistS
  obtain ⟨s, hs_pm, hφS_sc⟩ := real_eigen_eq_smul_canonUnitEigen hν1 hν2.le ha hrs_pos hSs hks
    hdistS (by rw [← hlamS_eq, ← hL_eq]; exact hφS_eig) hφS_star hφS_ne
  have hhilb_ge1 : 1 ≤ hilbNorm (φS : H2 (Canon.a K K' ν β)) :=
    hφS_norm.symm.trans_le (norm_le_hilbNorm (a := Canon.a K K' ν β) (φS : H2 (Canon.a K K' ν β)))
  have hhilb_pos : 0 < hilbNorm (φS : H2 (Canon.a K K' ν β)) := lt_of_lt_of_le zero_lt_one hhilb_ge1
  set cS : ℝ := (s * hilbNorm (φS : H2 (Canon.a K K' ν β)))⁻¹
  have hc_inv_le : ‖(cS : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    simp only [cS, abs_inv, abs_mul]
    have hs1 : |s| = 1 := by rcases hs_pm with rfl | rfl <;> norm_num
    rw [hs1, one_mul, abs_of_pos hhilb_pos]
    exact inv_le_one_of_one_le₀ hhilb_ge1
  have hphiS_eq_sc : Canon.phiS K K' ν β hν1 hν2.le ha = (cS : ℂ) • φS := by
    apply Subtype.ext
    change (Canon.phiS K K' ν β hν1 hν2.le ha : H2 (Canon.a K K' ν β)) =
      (cS : ℂ) • (φS : H2 (Canon.a K K' ν β))
    have hne : s * hilbNorm (φS : H2 (Canon.a K K' ν β)) ≠ 0 :=
      mul_ne_zero (by rcases hs_pm with rfl | rfl <;> norm_num) hhilb_pos.ne'
    conv_rhs => rw [hφS_sc]
    rw [smul_smul, ← Complex.ofReal_mul]
    simp only [cS, inv_mul_cancel₀ hne, Complex.ofReal_one, one_smul]
    rfl
  -- Apply `CentralSp.dilation_norm_comp_at` to `φS` and `φA`
  have ha1 : 1 ≤ Canon.a K K' ν β := by linarith only [ha800]
  have ha1' : 1 ≤ Canon.a K K' ν β + 1 := by linarith only [ha800]
  have hP1 : 1 ≤ Ps := by linarith only [P_large hDir.ha hDir.hPa.1]
  have hPm1 : Ps ^ (-(1 : ℝ)) ≤ 1 := by
    have := Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num : -(1 : ℝ) ≤ 0)
    rwa [Real.rpow_zero] at this
  have hp17 : (Canon.a K K' ν β + 1) ^ 17 ≤ (Canon.a K K' ν β + 1) ^ 22 :=
    pow_le_pow_right₀ ha1' (by norm_num)
  have hcol : ∀ (φ : (ouDomain ha).prod (ouDomain ha)) (lam : ℝ), |lam| ≤ 1 →
      formNormSq ha (φ : H2 (Canon.a K K' ν β)).1 ≤ (N_D * (Canon.a K K' ν β + 1) ^ 17) ^ 2 →
      formNormSq ha (φ : H2 (Canon.a K K' ν β)).2 ≤ (N_D * (Canon.a K K' ν β + 1) ^ 17) ^ 2 →
      (∀ x ≥ xof Ps innerC0 (K_h * Real.log Ps),
        ‖ouRepD ha (φ : H2 (Canon.a K K' ν β)).1 x‖ ≤ C_h * (Canon.a K K' ν β + 1) ^ 22 * Ps ^ (-(1 : ℝ)) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
        ‖ouRepD ha (φ : H2 (Canon.a K K' ν β)).2 x‖ ≤ C_h * (Canon.a K K' ν β + 1) ^ 22 * (|lam| + Ps ^ (-(1 : ℝ))) * (1 + x) ^ (-(1 / 2 : ℝ))) →
      ‖-dom0Dil ha (dom0OfDom ha φ)‖ ≤ (2 * N_D + 6 * C_h) * (Canon.a K K' ν β + 1) ^ 22 := by
    intro φ lam hlam1 hf1 hf2 hpt
    rw [norm_neg, dom0Dil_apply, dom0ToDom_dom0OfDom, Prod.norm_def]
    refine max_le ?_ ?_
    · have h1 := CentralSp.dilation_norm_comp_at ha ha1 (by positivity) (by positivity)
        ⟨(φ : H2 (Canon.a K K' ν β)).1, (Submodule.mem_prod.mp φ.2).1⟩ hf1
        (fun x hx => (hpt x (by linarith only [hxh2, hx])).1.trans
          (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hPm1)
            (Real.rpow_nonneg (by linarith only [hx]) _)))
      have h2 := mul_le_mul_of_nonneg_left hp17 (by linarith only [hND0] : 0 ≤ 2 * N_D)
      have h3 : 0 ≤ 3 * C_h * (Canon.a K K' ν β + 1) ^ 22 := by positivity
      change ‖dilOp ha ⟨(φ : H2 (Canon.a K K' ν β)).1, (Submodule.mem_prod.mp φ.2).1⟩‖ ≤ _
      generalize (Canon.a K K' ν β + 1) ^ 17 = P17 at h1 h2
      generalize (Canon.a K K' ν β + 1) ^ 22 = P22 at h1 h2 h3 ⊢
      linarith only [h1, h2, h3]
    · have h1 := CentralSp.dilation_norm_comp_at
        (F := N_D * (Canon.a K K' ν β + 1) ^ 17) (D_h := 2 * C_h * (Canon.a K K' ν β + 1) ^ 22)
        ha ha1 (by positivity) (by positivity)
        ⟨(φ : H2 (Canon.a K K' ν β)).2, (Submodule.mem_prod.mp φ.2).2⟩ hf2
        (fun x hx => (hpt x (by linarith only [hxh2, hx])).2.trans
          (mul_le_mul_of_nonneg_right (by
            calc C_h * (Canon.a K K' ν β + 1) ^ 22 * (|lam| + Ps ^ (-(1 : ℝ)))
                ≤ C_h * (Canon.a K K' ν β + 1) ^ 22 * 2 :=
                  mul_le_mul_of_nonneg_left (by linarith only [hlam1, hPm1]) (by positivity)
              _ = 2 * C_h * (Canon.a K K' ν β + 1) ^ 22 := by
                  rw [mul_comm (C_h * _), ← mul_assoc])
            (Real.rpow_nonneg (by linarith only [hx]) _)))
      have h2 := mul_le_mul_of_nonneg_left hp17 (by linarith only [hND0] : 0 ≤ 2 * N_D)
      change ‖dilOp ha ⟨(φ : H2 (Canon.a K K' ν β)).2, (Submodule.mem_prod.mp φ.2).2⟩‖ ≤ _
      generalize (Canon.a K K' ν β + 1) ^ 17 = P17 at h1 h2
      generalize (Canon.a K K' ν β + 1) ^ 22 = P22 at h1 h2 ⊢
      linarith only [h1, h2]
  have hS_bd_raw := hcol φS lamS hlamS_le1 hφS_f1 hφS_f2 hS_pt
  have hA_bd : ‖-dom0Dil ha (dom0OfDom ha (Canon.phiA K K' ν β hν1 hν2.le ha))‖ ≤
      (2 * N_D + 6 * C_h) * (Canon.a K K' ν β + 1) ^ 22 := by
    rw [hphiA_eq]
    exact hcol φA lamA hlamA_le1 hφA_f1 hφA_f2 hA_pt
  have hS_bd : ‖-dom0Dil ha (dom0OfDom ha (Canon.phiS K K' ν β hν1 hν2.le ha))‖ ≤
      (2 * N_D + 6 * C_h) * (Canon.a K K' ν β + 1) ^ 22 := by
    have hdom_sc : dom0OfDom ha (Canon.phiS K K' ν β hν1 hν2.le ha) =
        (((s * hilbNorm (φS : H2 (Canon.a K K' ν β)))⁻¹ : ℝ) : ℂ) • dom0OfDom ha φS :=
      dom0Incl_injective ha (by rw [dom0Incl_dom0OfDom, map_smul, dom0Incl_dom0OfDom, hphiS_eq_sc]; rfl)
    rw [hdom_sc, map_smul, ← smul_neg, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc_inv_le).trans hS_bd_raw
  refine ⟨hS_bd, ?_, hA_bd, ?_⟩
  · exact (hilbNorm_le_sqrt_two_mul_norm _).trans
      ((mul_le_mul_of_nonneg_left hS_bd (Real.sqrt_nonneg 2)).trans_eq (mul_assoc _ _ _).symm)
  · exact (hilbNorm_le_sqrt_two_mul_norm _).trans
      ((mul_le_mul_of_nonneg_left hA_bd (Real.sqrt_nonneg 2)).trans_eq (mul_assoc _ _ _).symm)

set_option maxHeartbeats 1200000 in
/-- **Corollary `centralspacev4:ampdrift`** (`paper.txt` lines 11108–11145) for the named
canonical central columns `Canon.phiS`, `Canon.phiA` and amplitude eigenrow `Canon.psiA`:
for every fixed `ν ∈ [1/2, 1)`, there exist `C_drift ≥ 0` and `β_min` such that for all `β ≥ β_min`,
the canonical Riesz densities `(rowDensityU ψ_amp, rowDensityV ψ_amp)` lie in `ouDomain ha`,
both dilation pairings `ψ_amp(D φ_s)` and `ψ_amp(D φ_amp)` are absolutely convergent on `(0, ∞)`,
and `|ψ_amp(D φ_s)| + |ψ_amp(D φ_amp)| ≤ C_drift * (a + 1)^291 * μ`. -/
theorem centralspacev4_ampdrift_canon (hF : ColdFamily K K') {ν : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ (C_drift β_min : ℝ), 0 ≤ C_drift ∧ ∀ β ≥ β_min,
      0 < Canon.a K K' ν β ∧
      ∀ (ha : 0 < Canon.a K K' ν β),
        let a := Canon.a K K' ν β
        let φS := Canon.phiS K K' ν β hν1 hν2.le ha
        let φA := Canon.phiA K K' ν β hν1 hν2.le ha
        let ψA := Canon.psiA K K' ν β hν1 hν2.le ha
        let wu := rowDensityU ψA
        let wv := rowDensityV ψA
        wu ∈ ouDomain ha ∧ wv ∈ ouDomain ha ∧
        IntegrableOn (fun x => gw a x * ‖ouRep ha wu x‖ *
          ‖(x : ℂ) * ouRepD ha (φS : H2 a).1 x‖) (Ioi 0) ∧
        IntegrableOn (fun x => gw a x * ‖ouRep ha wv x‖ *
          ‖(x : ℂ) * ouRepD ha (φS : H2 a).2 x‖) (Ioi 0) ∧
        IntegrableOn (fun x => gw a x * ‖ouRep ha wu x‖ *
          ‖(x : ℂ) * ouRepD ha (φA : H2 a).1 x‖) (Ioi 0) ∧
        IntegrableOn (fun x => gw a x * ‖ouRep ha wv x‖ *
          ‖(x : ℂ) * ouRepD ha (φA : H2 a).2 x‖) (Ioi 0) ∧
        ‖ψA (-dom0Dil ha (dom0OfDom ha φS))‖ +
          ‖ψA (-dom0Dil ha (dom0OfDom ha φA))‖ ≤
          C_drift * (a + 1) ^ 291 * Canon.mu K K' ν β := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨K_h, C_h, C_tv2, _, C_v1, C_nat, _, _, _, _, hCh0, hCtv20, _, hCv10, hCnat0, _, _, _,
    β_var, hvar⟩ := CentralSp.centralspacev4_variation_family hF hν1 hν2 (le_refl pocketN0)
    (r := 1 / 4) (by norm_num) le_rfl (R_end := 2) two_pos (J := 1) zero_le_one
    (Hexp := 3) (by norm_num) (q := 2) (by norm_num)
  obtain ⟨_, _, Kp, _, _, _, hKp0, _, hamp_eps⟩ := ampadjv4_theorem_family hF hν1 hν2 (le_refl pocketN0)
  obtain ⟨β_amp, hamp⟩ := hamp_eps (1 / 2) (by norm_num)
  obtain ⟨_, _, _, _, _, _, β_st, hst⟩ := canon_central_static_family hF hν1 hν2
  obtain ⟨β_core, hcore⟩ := core_facts hF
  obtain ⟨A₀, hA₀⟩ := CentralSp.variation_scale_thresholds hν1 hν2 (C₁ := 0) (C₂ := 0) (C₃ := 0)
    le_rfl le_rfl le_rfl
  set C_one : ℝ := Kp * (C_nat + 6 * 10 ^ 5 * 14400 * C_tv2 + 10 ^ 5 * (27 * C_h)) +
    Kp * (C_tv2 + 2160 * C_tv2 + 27 * C_h + 14400 * C_v1)
  have hCone0 : 0 ≤ C_one := by positivity
  refine ⟨2 * C_one, max (max (max β_var β_amp) (max β_st β_core)) (Real.exp (max A₀ 800)),
    by positivity, fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβ_var, hβ_amp⟩, hβ_st, hβ_core⟩, hβe⟩ := hβ
  have hβ0 : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβe
  obtain ⟨ha0, hstβ⟩ := hst β hβ_st
  refine ⟨ha0, fun ha => ?_⟩
  obtain ⟨ha', Pr, R_raw, Ps, lamS, lamA, φS_raw, φA_raw, ψA_raw, hPE, hPμ, hPF, _, _, ha800_raw, _, hDir_raw, HR_raw,
    hlamS_neg, hlamS_le1, _, hφS_eig_raw, hφS_norm_raw, hφS_star_raw, _, hlamA_lt_raw, hφA_eig_raw, hφA0_raw, hφA_star_raw,
    hψA1_raw, hψAP_raw, hxh1, hxh2, hS_tv2_raw, _, hA_tv2_raw, _, hS_tvv_raw, hA_tvv_raw, hS_nat_raw, hA_nat_raw,
    hS_hotu'_raw, hA_hotu'_raw⟩ := hvar β hβ_var
  obtain ⟨ha'', P', lamA', φ'_raw, ψ'_raw, wu'_raw, wv'_raw, _, _, Pd, hD_raw, honly_raw, _, _, _, Hpd_raw, _, _, _, _, _, _, _,
    _, hc_hi_raw, hJu_cold_raw, hwv_cold_raw, hJu_hot_raw, hwv_hot_raw, _, _, _, hc_pos_raw, _⟩ := hamp β hβ_amp
  let φS : (ouDomain ha).prod (ouDomain ha) := φS_raw
  let φA : (ouDomain ha).prod (ouDomain ha) := φA_raw
  let ψA : H2 (Canon.a K K' ν β) →L[ℂ] ℂ := ψA_raw
  let R : ℂ → (H2 (Canon.a K K' ν β) →L[ℂ] H2 (Canon.a K K' ν β)) := R_raw
  let φ' : (ouDomain ha).prod (ouDomain ha) := φ'_raw
  let ψ' : H2 (Canon.a K K' ν β) →L[ℂ] ℂ := ψ'_raw
  let wu' : ouDomain ha := wu'_raw
  let wv' : ouDomain ha := wv'_raw
  have ha800 : 800 ≤ Canon.a K K' ν β := ha800_raw
  have hDir : DirectHyp (Canon.a K K' ν β) ν Pr.μ Ps innerC0 _ Pr.E Pr.F
      (asmF K K' β ν (mZero K K' β ν)) (asmF' K K' β ν (mZero K K' β ν)) := hDir_raw
  have Hpd := Hpd_raw
  have HR : IsResolventOn (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))
      (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))) R := HR_raw
  have hlamA_lt : |lamA| < 2 * Canon.a K K' ν β * pocketN0 / kumG (Canon.a K K' ν β / 2) := hlamA_lt_raw
  have hφS_eig : coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) φS =
      (lamS : ℂ) • (φS : H2 (Canon.a K K' ν β)) := hφS_eig_raw
  have hφS_norm : ‖(φS : H2 (Canon.a K K' ν β))‖ = 1 := hφS_norm_raw
  have hφS_star : star (φS : H2 (Canon.a K K' ν β)) = (φS : H2 (Canon.a K K' ν β)) := hφS_star_raw
  have hφA_eig : coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) φA =
      (lamA : ℂ) • (φA : H2 (Canon.a K K' ν β)) := hφA_eig_raw
  have hφA0 : ouRep ha (φA : H2 (Canon.a K K' ν β)).1 0 = 1 := hφA0_raw
  have hψAP : ∀ g : H2 (Canon.a K K' ν β),
      rieszP R 0 (2 * Canon.a K K' ν β * pocketN0 / kumG (Canon.a K K' ν β / 2)) g =
        ψA g • (φA : H2 (Canon.a K K' ν β)) := hψAP_raw
  have hD : AmpRowData K K' ν pocketN0 β hν1 hν2 ha P' lamA' φ' ψ' wu' wv' := hD_raw
  have honly : ∀ (w : (ouDomain ha).prod (ouDomain ha)) (z : ℂ), (w : H2 (Canon.a K K' ν β)) ≠ 0 →
      coupledOp ha hν1 hν2.le P'.Vm P'.Bm (P'.Cm hν0) (P'.Rm hν0) w = z • (w : H2 (Canon.a K K' ν β)) →
      ‖z‖ < 2 * Canon.a K K' ν β * pocketN0 / kumG (Canon.a K K' ν β / 2) → z = (lamA' : ℂ) := honly_raw
  have hc_hi : (ouRep ha (wu' : Lp ℂ 2 (ouMeasure (Canon.a K K' ν β))) 0).re ≤ Kp * (Canon.a K K' ν β + 1) ^ 65 := hc_hi_raw
  have hc_pos : 0 < (ouRep ha (wu' : Lp ℂ 2 (ouMeasure (Canon.a K K' ν β))) 0).re := hc_pos_raw
  have hJu_cold : ∀ x ∈ Icc 0 (stripX Pd (-(100 * Real.log Pd))),
      gw (Canon.a K K' ν β) x * |(ouRep ha (wu' : Lp ℂ 2 (ouMeasure (Canon.a K K' ν β))) x).re -
        (ouRep ha (wu' : Lp ℂ 2 (ouMeasure (Canon.a K K' ν β))) 0).re *
          (asmF K K' β ν (mZero K K' β ν) x / asmF K K' β ν (mZero K K' β ν) 0) /
          hRat (Canon.a K K' ν β) ν x| ≤ Kp * (Canon.a K K' ν β + 1) ^ 130 * Canon.mu K K' ν β := hJu_cold_raw
  have hwv_cold : ∀ x ∈ Icc 0 (stripX Pd (-(100 * Real.log Pd))),
      |(ouRep ha (wv' : Lp ℂ 2 (ouMeasure (Canon.a K K' ν β))) x).re| ≤
        Kp * (Canon.a K K' ν β + 1) ^ 260 * Canon.mu K K' ν β * Pd := hwv_cold_raw
  have hJu_hot : ∀ x ≥ stripX Pd (-(100 * Real.log Pd)),
      |(ouRep ha (wu' : Lp ℂ 2 (ouMeasure (Canon.a K K' ν β))) x).re -
        (ouRep ha (wu' : Lp ℂ 2 (ouMeasure (Canon.a K K' ν β))) 0).re *
          (asmF K K' β ν (mZero K K' β ν) x / asmF K K' β ν (mZero K K' β ν) 0) /
          hRat (Canon.a K K' ν β) ν x| ≤
        Kp * (Canon.a K K' ν β + 1) ^ 260 * Canon.mu K K' ν β * Pd * (1 + x) := hJu_hot_raw
  have hwv_hot : ∀ x ≥ stripX Pd (-(100 * Real.log Pd)),
      |(ouRep ha (wv' : Lp ℂ 2 (ouMeasure (Canon.a K K' ν β))) x).re| ≤
        Kp * (Canon.a K K' ν β + 1) ^ 260 * Canon.mu K K' ν β * Pd * (1 + x) := hwv_hot_raw
  have hS_tv2 := hS_tv2_raw
  have hA_tv2 := hA_tv2_raw
  have hS_tvv := hS_tvv_raw
  have hA_tvv := hA_tvv_raw
  have hS_nat := hS_nat_raw
  have hA_nat := hA_nat_raw
  have hS_hotu' := hS_hotu'_raw
  have hA_hotu' := hA_hotu'_raw
  obtain ⟨_, _, _, _, hμ0, _, _, _, _, _, _, _, hlamA_c_pos, _, _,
    hSs, hdistS, hks, _, hSa, habsA, hka, honlyA, _, honly2,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hstβ ha
  obtain ⟨-, hla, -, -, -, -, hμpos, -, -⟩ := hcore β hβ_core ν hνI
  have ha_need : max A₀ 800 ≤ Canon.a K K' ν β :=
    ((Real.le_log_iff_exp_le hβ0).mpr hβe).trans hla
  have hA0_a : A₀ ≤ Canon.a K K' ν β := (le_max_left _ _).trans ha_need
  have ha1 : 1 ≤ Canon.a K K' ν β + 1 := by linarith only [ha800]
  have hL_Pr : ∀ w, coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) w =
      Canon.L K K' ν β hν1 hν2.le ha w := coupledOp_eq_canonL hν1 hν2.le ha hPE hPμ hPF
  have hL_P' : ∀ w, coupledOp ha hν1 hν2.le P'.Vm P'.Bm (P'.Cm hν0) (P'.Rm hν0) w =
      Canon.L K K' ν β hν1 hν2.le ha w := coupledOp_eq_canonL hν1 hν2.le ha hD.hPE hD.hPμ hD.hPF
  have hφS_ne : (φS : H2 (Canon.a K K' ν β)) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hφS_norm; exact zero_ne_one hφS_norm
  have hφA_ne : (φA : H2 (Canon.a K K' ν β)) ≠ 0 := by
    intro h0; have := hφA0
    rw [h0, Prod.fst_zero, CentralSp.ouRep_zero ha le_rfl] at this; exact zero_ne_one this
  -- Align `φA = Canon.phiA`, `ψ' = ψA = Canon.psiA`, and `Canon.phiS = c • φS` (`|c| ≤ 1`)
  have hlamA_eq : lamA = Canon.lamA K K' ν β :=
    Complex.ofReal_injective (honlyA φA (lamA : ℂ) hφA_ne (by rw [← hL_Pr]; exact hφA_eig)
      (by rwa [Complex.norm_real, Real.norm_eq_abs]))
  have hlamS_eq : lamS = Canon.lamS K K' ν β := by
    have hlt : ‖(lamS : ℂ)‖ < 1 / 32 * Canon.a K K' ν β := by
      rw [Complex.norm_real, Real.norm_eq_abs]; linarith only [hlamS_le1, ha800]
    rcases honly2 φS (lamS : ℂ) hφS_ne (by rw [← hL_Pr]; exact hφS_eig) hlt with h | h
    · exact Complex.ofReal_injective h
    · exfalso; have := Complex.ofReal_injective h; linarith only [this, hlamS_neg, hlamA_c_pos]
  have hphiA_eq : Canon.phiA K K' ν β hν1 hν2.le ha = φA :=
    phiA_eq hν1 hν2 ha hSa hka habsA (by rw [← hlamA_eq, ← hL_Pr]; exact hφA_eig) hφA0
  have hra0 : 0 < 2 * Canon.a K K' ν β * pocketN0 / kumG (Canon.a K K' ν β / 2) :=
    lt_of_le_of_lt (abs_nonneg _) hlamA_lt
  have hSa_Pr : sphere (0 : ℂ) (2 * Canon.a K K' ν β * pocketN0 / kumG (Canon.a K K' ν β / 2)) ⊆
      nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) := by
    rw [coupledLin_eq_canonL hν1 hν2.le ha hPE hPμ hPF]; exact hSa
  obtain ⟨_, _, hψ_eq⟩ := CentralSp.amp_row_align ha hν1 hν2.le HR hra0 hSa_Pr hφA_eig hφA0 hlamA_lt
    hψAP (fun w z hne heig hz => honly w z hne (by rw [hL_P', ← hL_Pr]; exact heig) hz)
    (by rw [hL_Pr, ← hL_P']; exact hD.hφe) hD.hφ0 hD.hψ1
    (fun U => by rw [hL_Pr, ← hL_P']; exact hD.hψe U)
  have hψA_canon : Canon.psiA K K' ν β hν1 hν2.le ha = ψA := by
    unfold Canon.psiA
    rw [hphiA_eq]
    refine rankOneDual_eq hφA_ne fun g => ?_
    unfold Canon.rieszA
    have hHR_c : IsResolventOn (Canon.L K K' ν β hν1 hν2.le ha)
        (nonEig (Canon.L K K' ν β hν1 hν2.le ha)) R := by
      rw [← coupledLin_eq_canonL hν1 hν2.le ha hPE hPμ hPF]; exact HR
    rw [← rieszP_res_eq hν1 hν2.le ha hHR_c hra0.le hSa]
    exact hψAP g
  have hrep_ψA : ∀ g : H2 (Canon.a K K' ν β),
      Canon.psiA K K' ν β hν1 hν2.le ha g = inner ℂ (wu' : Lp ℂ 2 (ouMeasure _)) g.1 +
        inner ℂ (wv' : Lp ℂ 2 (ouMeasure _)) g.2 := fun g => by
    rw [hψA_canon, ← hψ_eq]; exact hD.hrep g
  obtain ⟨hwu_eq, hwv_eq⟩ := rowDensity_eq hrep_ψA
  have hrs_pos : 0 < 1 / 4 * ‖pocketZ0 (Canon.a K K' ν β) ν‖ := lt_of_le_of_lt dist_nonneg hdistS
  obtain ⟨s, hs_pm, hφS_sc⟩ := real_eigen_eq_smul_canonUnitEigen hν1 hν2.le ha hrs_pos hSs hks
    hdistS (by rw [← hlamS_eq, ← hL_Pr]; exact hφS_eig) hφS_star hφS_ne
  have hhilb_ge1 : 1 ≤ hilbNorm (φS : H2 (Canon.a K K' ν β)) :=
    hφS_norm.symm.trans_le (norm_le_hilbNorm (a := Canon.a K K' ν β) (φS : H2 (Canon.a K K' ν β)))
  have hhilb_pos : 0 < hilbNorm (φS : H2 (Canon.a K K' ν β)) := lt_of_lt_of_le zero_lt_one hhilb_ge1
  set cS : ℝ := (s * hilbNorm (φS : H2 (Canon.a K K' ν β)))⁻¹
  have hcS_le1 : ‖(cS : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    simp only [cS, abs_inv, abs_mul]
    have hs1 : |s| = 1 := by rcases hs_pm with rfl | rfl <;> norm_num
    rw [hs1, one_mul, abs_of_pos hhilb_pos]
    exact inv_le_one_of_one_le₀ hhilb_ge1
  have hphiS_eq_sc : Canon.phiS K K' ν β hν1 hν2.le ha = (cS : ℂ) • φS := by
    apply Subtype.ext
    change (Canon.phiS K K' ν β hν1 hν2.le ha : H2 (Canon.a K K' ν β)) =
      (cS : ℂ) • (φS : H2 (Canon.a K K' ν β))
    have hne : s * hilbNorm (φS : H2 (Canon.a K K' ν β)) ≠ 0 :=
      mul_ne_zero (by rcases hs_pm with rfl | rfl <;> norm_num) hhilb_pos.ne'
    conv_rhs => rw [hφS_sc]
    rw [smul_smul, ← Complex.ofReal_mul]
    simp only [cS, inv_mul_cancel₀ hne, Complex.ofReal_one, one_smul]
    rfl
  -- Run `CentralSp.amp_drift_pairing_at` on `φS` and `φA`
  obtain ⟨hPs_xc_a, _, _, _, hPs_mu⟩ := hA₀ _ hA0_a Ps hDir.hPa.1 hDir.hPa.2
  obtain ⟨hPd_xc_a', _, _, _, _⟩ := hA₀ _ hA0_a Pd Hpd.hPa.1 Hpd.hPa.2
  have hPd_big : 160801 ≤ Pd := P_large Hpd.ha Hpd.hPa.1
  have hPd_xc_a : Canon.a K K' ν β * (200 * Real.log Pd + 4) ≤ Pd :=
    hPd_xc_a'.trans (by nlinarith only [hν2, hPd_big])
  have hp130 : (Canon.a K K' ν β + 1) ^ 130 ≤ (Canon.a K K' ν β + 1) ^ 260 :=
    pow_le_pow_right₀ ha1 (by norm_num)
  have hPμ' : Pr.μ = Canon.mu K K' ν β := hPμ
  have hJu_cold' : ∀ x ∈ Icc 0 (stripX Pd (-(100 * Real.log Pd))),
      gw (Canon.a K K' ν β) x * |(ouRep ha (wu' : Lp ℂ 2 (ouMeasure (Canon.a K K' ν β))) x).re -
        (ouRep ha (wu' : Lp ℂ 2 (ouMeasure (Canon.a K K' ν β))) 0).re *
          (asmF K K' β ν (mZero K K' β ν) x / asmF K K' β ν (mZero K K' β ν) 0) /
          hRat (Canon.a K K' ν β) ν x| ≤
        Kp * (Canon.a K K' ν β + 1) ^ 260 * Pr.μ := fun x hx => by
    rw [hPμ']
    exact (hJu_cold x hx).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp130 hKp0) hμpos.le)
  have h3cube : (3 : ℝ) ^ ((2 : ℝ) + 1) = 27 := by
    rw [show (2 : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have hμ0_Pr : 0 < Pr.μ := by rw [hPμ']; exact hμpos
  have hS_drift := CentralSp.amp_drift_pairing_at
    (N_c := Kp * (Canon.a K K' ν β + 1) ^ 65)
    (N_J := Kp * (Canon.a K K' ν β + 1) ^ 260)
    (N_tv := C_tv2 * (Canon.a K K' ν β + 1) ^ 28)
    (N_nat := C_nat * (Canon.a K K' ν β + 1) ^ 35)
    (N_hot := 27 * C_h * (Canon.a K K' ν β + 1) ^ 22)
    (N_v := C_v1 * (Canon.a K K' ν β + 1) ^ 29)
    ha ha800 hν1 hν2 hDir Hpd.hm1.2 hPd_big hPd_xc_a hPs_xc_a hPs_mu hμ0_Pr
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (xi_minus_facts hDir).1 (xi_minus_le_one hDir).1
    (xi_minus_facts Hpd).1 (xi_minus_le_one Hpd).1 hxh1 hxh2
    (Canon.psiA K K' ν β hν1 hν2.le ha) wu' wv' hrep_ψA hD.hwu hD.hwv rfl ⟨hc_pos.le, hc_hi⟩
    hJu_cold' (fun x hx => by rw [hPμ']; exact hJu_hot x hx)
    (fun x hx => by rw [hPμ']; exact hwv_cold x hx)
    (fun x hx => by rw [hPμ']; exact hwv_hot x hx)
    φS hS_nat hS_tv2 ⟨hS_hotu'.1, by rw [← h3cube]; exact hS_hotu'.2⟩ hS_tvv
  have hA_drift := CentralSp.amp_drift_pairing_at
    (N_c := Kp * (Canon.a K K' ν β + 1) ^ 65)
    (N_J := Kp * (Canon.a K K' ν β + 1) ^ 260)
    (N_tv := C_tv2 * (Canon.a K K' ν β + 1) ^ 28)
    (N_nat := C_nat * (Canon.a K K' ν β + 1) ^ 35)
    (N_hot := 27 * C_h * (Canon.a K K' ν β + 1) ^ 22)
    (N_v := C_v1 * (Canon.a K K' ν β + 1) ^ 29)
    ha ha800 hν1 hν2 hDir Hpd.hm1.2 hPd_big hPd_xc_a hPs_xc_a hPs_mu hμ0_Pr
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (xi_minus_facts hDir).1 (xi_minus_le_one hDir).1
    (xi_minus_facts Hpd).1 (xi_minus_le_one Hpd).1 hxh1 hxh2
    (Canon.psiA K K' ν β hν1 hν2.le ha) wu' wv' hrep_ψA hD.hwu hD.hwv rfl ⟨hc_pos.le, hc_hi⟩
    hJu_cold' (fun x hx => by rw [hPμ']; exact hJu_hot x hx)
    (fun x hx => by rw [hPμ']; exact hwv_cold x hx)
    (fun x hx => by rw [hPμ']; exact hwv_hot x hx)
    φA hA_nat hA_tv2 ⟨hA_hotu'.1, by rw [← h3cube]; exact hA_hotu'.2⟩ hA_tvv
  have hB_le := amp_drift_poly_collapse ha hKp0 hCnat0 hCtv20 hCh0 hCv10
  have hS_bd_raw : ‖Canon.psiA K K' ν β hν1 hν2.le ha (-dom0Dil ha (dom0OfDom ha φS))‖ ≤
      C_one * (Canon.a K K' ν β + 1) ^ 291 * Canon.mu K K' ν β := by
    rw [map_neg, norm_neg, dom0Dil_apply, dom0ToDom_dom0OfDom, ← hPμ']
    exact hS_drift.2.2.2.trans (mul_le_mul_of_nonneg_right hB_le hμ0_Pr.le)
  have hA_bd : ‖Canon.psiA K K' ν β hν1 hν2.le ha
      (-dom0Dil ha (dom0OfDom ha (Canon.phiA K K' ν β hν1 hν2.le ha)))‖ ≤
      C_one * (Canon.a K K' ν β + 1) ^ 291 * Canon.mu K K' ν β := by
    rw [hphiA_eq, map_neg, norm_neg, dom0Dil_apply, dom0ToDom_dom0OfDom, ← hPμ']
    exact hA_drift.2.2.2.trans (mul_le_mul_of_nonneg_right hB_le hμ0_Pr.le)
  have hS_bd : ‖Canon.psiA K K' ν β hν1 hν2.le ha
      (-dom0Dil ha (dom0OfDom ha (Canon.phiS K K' ν β hν1 hν2.le ha)))‖ ≤
      C_one * (Canon.a K K' ν β + 1) ^ 291 * Canon.mu K K' ν β := by
    have hdom_sc : dom0OfDom ha (Canon.phiS K K' ν β hν1 hν2.le ha) =
        (cS : ℂ) • dom0OfDom ha φS :=
      dom0Incl_injective ha (by rw [dom0Incl_dom0OfDom, map_smul, dom0Incl_dom0OfDom, hphiS_eq_sc]; rfl)
    rw [hdom_sc, map_smul, ← smul_neg, map_smul, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hcS_le1).trans hS_bd_raw
  -- Transfer `IntegrableOn` of `φS` to `Canon.phiS = (cS : ℂ) • φS`
  have houRepD_sc1 : ∀ x ≥ 0,
      ouRepD ha (Canon.phiS K K' ν β hν1 hν2.le ha : H2 (Canon.a K K' ν β)).1 x =
        (cS : ℂ) * ouRepD ha (φS : H2 (Canon.a K K' ν β)).1 x := by
    intro x hx
    have h1 : (Canon.phiS K K' ν β hν1 hν2.le ha : H2 (Canon.a K K' ν β)).1 =
        (cS : ℂ) • (φS : H2 (Canon.a K K' ν β)).1 :=
      congrArg Prod.fst (congrArg Subtype.val hphiS_eq_sc)
    have hdom1 : (φS : H2 (Canon.a K K' ν β)).1 ∈ ouDomain ha := (Submodule.mem_prod.mp φS.2).1
    have hdom1c : ((cS : ℂ) • (φS : H2 (Canon.a K K' ν β)).1) ∈ ouDomain ha := Submodule.smul_mem _ _ hdom1
    have hD_eq := ouRep_domain ha ⟨(cS : ℂ) • (φS : H2 (Canon.a K K' ν β)).1, hdom1c⟩
    have hD_base := ouRep_domain ha ⟨(φS : H2 (Canon.a K K' ν β)).1, hdom1⟩
    rw [h1]
    by_cases hx0 : x = 0
    · subst hx0
      rw [hD_eq.2.1, hD_base.2.1, mul_zero]
    · have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      have hd1 := hD_eq.2.2.1 x hpos
      have hd2 := (hD_base.2.2.1 x hpos).const_mul (cS : ℂ)
      have hev : ouRep ha ((cS : ℂ) • (φS : H2 (Canon.a K K' ν β)).1) =ᶠ[𝓝 x]
          fun y => (cS : ℂ) * ouRep ha (φS : H2 (Canon.a K K' ν β)).1 y := by
        filter_upwards [Ioi_mem_nhds hpos] with y hy
        exact ouRep_smul_of_mem ha (cS : ℂ) (mem_formDomain_of_ouDomain ha ⟨_, hdom1⟩)
          (mem_formDomain_of_ouDomain ha ⟨_, hdom1c⟩) (mem_Ioi.mp hy).le
      exact (hd1.congr_of_eventuallyEq hev.symm).unique hd2
  have houRepD_sc2 : ∀ x ≥ 0,
      ouRepD ha (Canon.phiS K K' ν β hν1 hν2.le ha : H2 (Canon.a K K' ν β)).2 x =
        (cS : ℂ) * ouRepD ha (φS : H2 (Canon.a K K' ν β)).2 x := by
    intro x hx
    have h2 : (Canon.phiS K K' ν β hν1 hν2.le ha : H2 (Canon.a K K' ν β)).2 =
        (cS : ℂ) • (φS : H2 (Canon.a K K' ν β)).2 :=
      congrArg Prod.snd (congrArg Subtype.val hphiS_eq_sc)
    have hdom2 : (φS : H2 (Canon.a K K' ν β)).2 ∈ ouDomain ha := (Submodule.mem_prod.mp φS.2).2
    have hdom2c : ((cS : ℂ) • (φS : H2 (Canon.a K K' ν β)).2) ∈ ouDomain ha := Submodule.smul_mem _ _ hdom2
    have hD_eq := ouRep_domain ha ⟨(cS : ℂ) • (φS : H2 (Canon.a K K' ν β)).2, hdom2c⟩
    have hD_base := ouRep_domain ha ⟨(φS : H2 (Canon.a K K' ν β)).2, hdom2⟩
    rw [h2]
    by_cases hx0 : x = 0
    · subst hx0
      rw [hD_eq.2.1, hD_base.2.1, mul_zero]
    · have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      have hd1 := hD_eq.2.2.1 x hpos
      have hd2 := (hD_base.2.2.1 x hpos).const_mul (cS : ℂ)
      have hev : ouRep ha ((cS : ℂ) • (φS : H2 (Canon.a K K' ν β)).2) =ᶠ[𝓝 x]
          fun y => (cS : ℂ) * ouRep ha (φS : H2 (Canon.a K K' ν β)).2 y := by
        filter_upwards [Ioi_mem_nhds hpos] with y hy
        exact ouRep_smul_of_mem ha (cS : ℂ) (mem_formDomain_of_ouDomain ha ⟨_, hdom2⟩)
          (mem_formDomain_of_ouDomain ha ⟨_, hdom2c⟩) (mem_Ioi.mp hy).le
      exact (hd1.congr_of_eventuallyEq hev.symm).unique hd2
  refine ⟨by rw [hwu_eq]; exact wu'.2, by rw [hwv_eq]; exact wv'.2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hwu_eq]
    refine IntegrableOn.congr_fun (Integrable.const_mul hS_drift.1 ‖(cS : ℂ)‖) (fun x hx => ?_) measurableSet_Ioi
    rw [houRepD_sc1 x (mem_Ioi.mp hx).le, norm_mul, norm_mul, norm_mul]
    ring
  · rw [hwv_eq]
    refine IntegrableOn.congr_fun (Integrable.const_mul hS_drift.2.1 ‖(cS : ℂ)‖) (fun x hx => ?_) measurableSet_Ioi
    rw [houRepD_sc2 x (mem_Ioi.mp hx).le, norm_mul, norm_mul, norm_mul]
    ring
  · rw [hwu_eq, hphiA_eq]; exact hA_drift.1
  · rw [hwv_eq, hphiA_eq]; exact hA_drift.2.1
  · exact (add_le_add hS_bd hA_bd).trans_eq (by
      rw [← two_mul, ← mul_assoc, ← mul_assoc])

end StaticHeadlines

end ThermoBlowup.Canon
