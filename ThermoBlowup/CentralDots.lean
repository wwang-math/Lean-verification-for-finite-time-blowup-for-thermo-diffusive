/-
Copyright (c) 2026. All rights reserved.

# The differentiated operator on the central modes

For the central modes `φ_s, φ_amp` and their rows `ψ_s, ψ_amp` of the constructed family, every realization of
`𝓛_β` and `𝓛̇ = β∂_β𝓛_β` on the fixed domain (`P = P_b`, `N = Ca^n`, `r₀ = a/32`,
`R_c(z) = (2πi)⁻¹∮_{|ζ| = r₀}(ζ − z)⁻¹(ζ − 𝓛)⁻¹dζ`):

* `central_left_family`: `|ψ_i(𝓛̇w)| ≤ N‖w‖`;
* `central_num_family`: `|ψ_s(𝓛̇φ_i)| ≤ N/P`, `|ψ_amp(𝓛̇φ_i)| ≤ Nμ`;
* `central_red_family`: `‖R_c(λ_i)‖ ≤ N`, `‖R_c(λ_i)𝓛̇φ_i‖ ≤ N`;
* `central_diag_family`: `|ψ_amp(φ̇)| ≤ NμP` for the solution of the differentiated equation with `φ̇_u(0) = 0`.
-/
import ThermoBlowup.ExactFast
import ThermoBlowup.AmpDiagPinned
import ThermoBlowup.CentralSp12

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.Exact

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol ThermoBlowup.Reg ThermoBlowup.DynCold

/-! ### Comparison of two normalized eigenpairs of a simple eigenvalue -/

section Match

variable {ν β : ℝ} {D : ProfileCoupledData ν β (refA ν β)}

/-- Two eigenpairs with unit columns: the columns differ by a unimodular factor and the rows have equal
moduli. -/
lemma weak_match {l : ℝ} (hc : ∃ (c : ℂ) (r : ℝ), 0 < r ∧ sphere c r ⊆ nonEig D.linOp ∧ dist (l : ℂ) c < r ∧
      Module.finrank ℂ (LinearMap.range (rieszP D.res c r :
        H2Space (refA ν β) →ₗ[ℂ] H2Space (refA ν β))) = 1)
    {φ φ' : (ouDomain D.ha).prod (ouDomain D.ha)} {ψ ψ' : H2Space (refA ν β) →L[ℂ] ℂ}
    (e : D.linOp φ = (l : ℂ) • (φ : H2Space (refA ν β)))
    (e' : D.linOp φ' = (l : ℂ) • (φ' : H2Space (refA ν β)))
    (n : ‖(φ : H2Space (refA ν β))‖ = 1) (n' : ‖(φ' : H2Space (refA ν β))‖ = 1)
    (r1 : ∀ u : (ouDomain D.ha).prod (ouDomain D.ha), ψ (D.linOp u) = (l : ℂ) * ψ (u : H2Space (refA ν β)))
    (r1' : ∀ u : (ouDomain D.ha).prod (ouDomain D.ha), ψ' (D.linOp u) = (l : ℂ) * ψ' (u : H2Space (refA ν β)))
    (o : ψ (φ : H2Space (refA ν β)) = 1) (o' : ψ' (φ' : H2Space (refA ν β)) = 1) :
    (∃ t : ℂ, ‖t‖ = 1 ∧ φ = t • φ') ∧ (∀ U, ‖ψ' U‖ = ‖ψ U‖) ∧
      ∀ U, ψ' U • (φ' : H2Space (refA ν β)) = ψ U • (φ : H2Space (refA ν β)) := by
  obtain ⟨c, r, r0, s1, s2, s3⟩ := hc
  have h0 : (φ : H2Space (refA ν β)) ≠ 0 := norm_pos_iff.mp (by rw [n]; exact one_pos)
  have h0' : (φ' : H2Space (refA ν β)) ≠ 0 := norm_pos_iff.mp (by rw [n']; exact one_pos)
  obtain ⟨ψ₀, -, -, u3, -, u5⟩ := FimiSpec.exists_row_of_rank_one D.hres D.hres_open D.hres_diff
    D.hres_cpt r0 s1 s2 s3 h0 e
  obtain ⟨ψ₁, -, -, v3, v4, v5⟩ := FimiSpec.exists_row_of_rank_one D.hres D.hres_open D.hres_diff
    D.hres_cpt r0 s1 s2 s3 h0' e'
  rw [← u5 ψ o r1] at u3
  rw [← v5 ψ' o' r1'] at v3 v4
  constructor
  · refine ⟨ψ' (φ : H2Space (refA ν β)), ?_, Subtype.ext (v4 φ e)⟩
    have h1 := congrArg norm (v4 φ e)
    rw [norm_smul, n, n', mul_one] at h1
    exact h1.symm
  · refine ⟨fun U => ?_, fun U => (v3 U).symm.trans (u3 U)⟩
    have h1 := congrArg norm ((v3 U).symm.trans (u3 U))
    rw [norm_smul, norm_smul, n, n', mul_one, mul_one] at h1
    exact h1

/-- Two eigenpairs with `φ_u(0) = 1` agree. -/
lemma amp_match {l : ℝ} (hc : ∃ (c : ℂ) (r : ℝ), 0 < r ∧ sphere c r ⊆ nonEig D.linOp ∧ dist (l : ℂ) c < r ∧
      Module.finrank ℂ (LinearMap.range (rieszP D.res c r :
        H2Space (refA ν β) →ₗ[ℂ] H2Space (refA ν β))) = 1)
    {φ φ' : (ouDomain D.ha).prod (ouDomain D.ha)} {ψ ψ' : H2Space (refA ν β) →L[ℂ] ℂ}
    (e : D.linOp φ = (l : ℂ) • (φ : H2Space (refA ν β)))
    (e' : D.linOp φ' = (l : ℂ) • (φ' : H2Space (refA ν β)))
    (n : ouRep D.ha (φ : H2Space (refA ν β)).1 0 = 1) (n' : ouRep D.ha (φ' : H2Space (refA ν β)).1 0 = 1)
    (r1 : ∀ u : (ouDomain D.ha).prod (ouDomain D.ha), ψ (D.linOp u) = (l : ℂ) * ψ (u : H2Space (refA ν β)))
    (r1' : ∀ u : (ouDomain D.ha).prod (ouDomain D.ha), ψ' (D.linOp u) = (l : ℂ) * ψ' (u : H2Space (refA ν β)))
    (o : ψ (φ : H2Space (refA ν β)) = 1) (o' : ψ' (φ' : H2Space (refA ν β)) = 1) :
    φ' = φ ∧ ψ' = ψ := by
  obtain ⟨c, r, r0, s1, s2, s3⟩ := hc
  have ne : ∀ {φ : (ouDomain D.ha).prod (ouDomain D.ha)}, ouRep D.ha (φ : H2Space (refA ν β)).1 0 = 1 →
      (φ : H2Space (refA ν β)) ≠ 0 := by
    intro φ hw h0
    rw [h0, Prod.fst_zero, CentralSp.ouRep_zero D.ha le_rfl] at hw
    exact zero_ne_one hw
  obtain ⟨ψ₀, -, -, -, u4, u5⟩ := FimiSpec.exists_row_of_rank_one D.hres D.hres_open D.hres_diff
    D.hres_cpt r0 s1 s2 s3 (ne n) e
  have h1 := u4 φ' e'
  have h2 : ψ₀ (φ' : H2Space (refA ν β)) = 1 := by
    have h3 := (ouRep_smul_dom D.ha (ψ₀ (φ' : H2Space (refA ν β))) φ le_rfl).1
    rw [← h1, n, n', mul_one] at h3
    exact h3.symm
  have h4 : φ' = φ := Subtype.ext (by rw [h1, h2, one_smul])
  refine ⟨h4, ?_⟩
  rw [h4] at o'
  rw [u5 ψ o r1, u5 ψ' o' r1']

end Match

/-- `C(a + 1)^k ≤ C2^k a^k`. -/
lemma add_one_pow_le {a C : ℝ} (ha : 1 ≤ a) (hC : 0 ≤ C) (k : ℕ) : C * (a + 1) ^ k ≤ C * 2 ^ k * a ^ k := by
  have h1 : (a + 1) ^ k ≤ (2 * a) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
  calc C * (a + 1) ^ k ≤ C * (2 * a) ^ k := mul_le_mul_of_nonneg_left h1 hC
    _ = _ := by rw [mul_pow]; ring

variable {ν : ℝ} {lamS lamA : ℝ → ℝ}

/-- The central circles of `CentralEigenvalues`. -/
lemma central_basic (h : CentralEigenvalues ν lamS lamA) : ∃ β₀ : ℝ, ∀ β ≥ β₀,
    lamS β < 0 ∧ 0 < lamA β ∧ |lamS β| ≤ refA ν β / 32 ∧ lamA β ≤ refA ν β / 32 ∧
    ∀ D : ProfileCoupledData ν β (refA ν β),
      (∀ (l : ℝ) (φ : (ouDomain D.ha).prod (ouDomain D.ha)), (φ : H2Space (refA ν β)) ≠ 0 →
        D.linOp φ = (l : ℂ) • (φ : H2Space (refA ν β)) → |l| ≤ refA ν β / 32 →
        (l < 0 → l = lamS β) ∧ (0 < l → l = lamA β)) ∧
      ∀ l : ℝ, l = lamS β ∨ l = lamA β → ∃ (c : ℂ) (r : ℝ), 0 < r ∧ sphere c r ⊆ nonEig D.linOp ∧
        dist (l : ℂ) c < r ∧ Module.finrank ℂ (LinearMap.range (rieszP D.res c r :
          H2Space (refA ν β) →ₗ[ℂ] H2Space (refA ν β))) = 1 := by
  obtain ⟨C, n, β₁, -, h1⟩ := h.eig
  refine ⟨β₁, fun β hβ => ?_⟩
  obtain ⟨-, h2, h3, h4, h5, h6⟩ := h1 β hβ
  refine ⟨h2, h3, h4, h5, fun D => ?_⟩
  obtain ⟨h7, h8⟩ := h6 D
  refine ⟨fun l φ hφ0 hφ hl => ?_, fun l hl => ?_⟩
  · have h9 : (l : ℂ) ∉ nonEig D.linOp := fun h10 => hφ0 (h10 φ hφ)
    have h11 := (h7 _ (by rw [Complex.ofReal_re]; exact hl)).mp h9
    constructor
    · intro hneg
      rcases h11 with h | h
      · exact Complex.ofReal_injective h
      · have := Complex.ofReal_injective h; linarith
    · intro hpos
      rcases h11 with h | h
      · have := Complex.ofReal_injective h; linarith
      · exact Complex.ofReal_injective h
  · obtain ⟨c, r, k1, k2, k3, k4, -⟩ := h8 l hl
    exact ⟨c, r, k1, k2, k3, k4⟩

/-- The comparison of raw weak data with the weak mode of a realization. -/
lemma raw_weak {β : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hν0 : 0 < ν) (D : ProfileCoupledData ν β (refA ν β))
    (hid : ∀ (l : ℝ) (φ : (ouDomain D.ha).prod (ouDomain D.ha)), (φ : H2Space (refA ν β)) ≠ 0 →
        D.linOp φ = (l : ℂ) • (φ : H2Space (refA ν β)) → |l| ≤ refA ν β / 32 →
        (l < 0 → l = lamS β) ∧ (0 < l → l = lamA β))
    (hcirc : ∀ l : ℝ, l = lamS β ∨ l = lamA β → ∃ (c : ℂ) (r : ℝ), 0 < r ∧ sphere c r ⊆ nonEig D.linOp ∧
        dist (l : ℂ) c < r ∧ Module.finrank ℂ (LinearMap.range (rieszP D.res c r :
          H2Space (refA ν β) →ₗ[ℂ] H2Space (refA ν β))) = 1)
    (ha : 0 < refA ν β) (Pr : CoupledProfile)
    (hE : Pr.E = profE canonK canonK' β ν (mZero canonK canonK' β ν)) (hμ : Pr.μ = refMu ν β)
    (hF : ∀ x, Pr.F x = profE canonK canonK' β ν (mZero canonK canonK' β ν) x *
      asmF canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0))
    {l : ℝ} (φ : (ouDomain ha).prod (ouDomain ha)) (ψ : H2Space (refA ν β) →L[ℂ] ℂ)
    (hφe : coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) φ =
      (l : ℂ) • (φ : H2Space (refA ν β))) (hφn : ‖(φ : H2Space (refA ν β))‖ = 1)
    (hψ1 : ψ (φ : H2Space (refA ν β)) = 1)
    (hψe : ∀ U : (ouDomain ha).prod (ouDomain ha),
      ψ (coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) U) = (l : ℂ) * ψ (U : H2Space (refA ν β)))
    (hl0 : l < 0) (hl1 : |l| ≤ refA ν β / 32)
    {φS φA : (ouDomain D.ha).prod (ouDomain D.ha)} {ψS ψA : H2Space (refA ν β) →L[ℂ] ℂ}
    (H : CentralPair D (lamS β) (lamA β) φS φA ψS ψA) :
    l = lamS β ∧ (∃ t : ℂ, ‖t‖ = 1 ∧ φS = t • φ) ∧ (∀ U, ‖ψ U‖ = ‖ψS U‖) ∧
      ∀ U, ψ U • (φ : H2Space (refA ν β)) = ψS U • (φS : H2Space (refA ν β)) := by
  have hop : D.linOp = coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) :=
    linOp_eq_of_profile hν1 hν2 hν0 ha Pr hE hμ hF D
  have hopU : ∀ U : (ouDomain D.ha).prod (ouDomain D.ha), D.linOp U =
      coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) U := fun U => by rw [hop]; rfl
  have h0 : (φ : H2Space (refA ν β)) ≠ 0 := norm_pos_iff.mp (by rw [hφn]; exact one_pos)
  have e' : D.linOp φ = (l : ℂ) • (φ : H2Space (refA ν β)) := (hopU φ).trans hφe
  have el : l = lamS β := (hid l φ h0 e' hl1).1 hl0
  have r' : ∀ u : (ouDomain D.ha).prod (ouDomain D.ha),
      ψ (D.linOp u) = (l : ℂ) * ψ (u : H2Space (refA ν β)) := fun u => by rw [hopU]; exact hψe u
  rw [el] at e' r'
  exact ⟨el, weak_match (hcirc _ (Or.inl rfl)) H.eigS e' H.normS hφn H.rowS r' H.SS hψ1⟩

/-- The comparison of raw amplitude data with the amplitude mode of a realization. -/
lemma raw_amp {β : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hν0 : 0 < ν) (D : ProfileCoupledData ν β (refA ν β))
    (hid : ∀ (l : ℝ) (φ : (ouDomain D.ha).prod (ouDomain D.ha)), (φ : H2Space (refA ν β)) ≠ 0 →
        D.linOp φ = (l : ℂ) • (φ : H2Space (refA ν β)) → |l| ≤ refA ν β / 32 →
        (l < 0 → l = lamS β) ∧ (0 < l → l = lamA β))
    (hcirc : ∀ l : ℝ, l = lamS β ∨ l = lamA β → ∃ (c : ℂ) (r : ℝ), 0 < r ∧ sphere c r ⊆ nonEig D.linOp ∧
        dist (l : ℂ) c < r ∧ Module.finrank ℂ (LinearMap.range (rieszP D.res c r :
          H2Space (refA ν β) →ₗ[ℂ] H2Space (refA ν β))) = 1)
    (ha : 0 < refA ν β) (Pr : CoupledProfile)
    (hE : Pr.E = profE canonK canonK' β ν (mZero canonK canonK' β ν)) (hμ : Pr.μ = refMu ν β)
    (hF : ∀ x, Pr.F x = profE canonK canonK' β ν (mZero canonK canonK' β ν) x *
      asmF canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0))
    {l : ℝ} (φ : (ouDomain ha).prod (ouDomain ha))
    (hφe : coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) φ =
      (l : ℂ) • (φ : H2Space (refA ν β))) (hφn : ouRep ha (φ : H2Space (refA ν β)).1 0 = 1)
    (hl0 : 0 < l) (hl1 : |l| ≤ refA ν β / 32)
    {φS φA : (ouDomain D.ha).prod (ouDomain D.ha)} {ψS ψA : H2Space (refA ν β) →L[ℂ] ℂ}
    (H : CentralPair D (lamS β) (lamA β) φS φA ψS ψA) :
    l = lamA β ∧ φ = φA ∧ ∀ ψ : H2Space (refA ν β) →L[ℂ] ℂ, ψ (φ : H2Space (refA ν β)) = 1 →
      (∀ U : (ouDomain ha).prod (ouDomain ha), ψ (coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) U) =
        (l : ℂ) * ψ (U : H2Space (refA ν β))) → ψ = ψA := by
  have hop : D.linOp = coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) :=
    linOp_eq_of_profile hν1 hν2 hν0 ha Pr hE hμ hF D
  have hopU : ∀ U : (ouDomain D.ha).prod (ouDomain D.ha), D.linOp U =
      coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) U := fun U => by rw [hop]; rfl
  have h0 : (φ : H2Space (refA ν β)) ≠ 0 := by
    intro h0
    rw [h0, Prod.fst_zero, CentralSp.ouRep_zero ha le_rfl] at hφn
    exact zero_ne_one hφn
  have e' : D.linOp φ = (l : ℂ) • (φ : H2Space (refA ν β)) := (hopU φ).trans hφe
  have el : l = lamA β := (hid l φ h0 e' hl1).2 hl0
  have hφ : φ = φA := by
    rw [el] at e'
    obtain ⟨c, r, r0, s1, s2, s3⟩ := hcirc _ (Or.inr rfl)
    obtain ⟨ψ₀, w1, w2, -, w4, -⟩ := FimiSpec.exists_row_of_rank_one D.hres D.hres_open D.hres_diff
      D.hres_cpt r0 s1 s2 s3 h0 e'
    exact ((amp_match (hcirc _ (Or.inr rfl)) H.eigA e' H.normA hφn H.rowA w2 H.AA w1).1)
  refine ⟨el, hφ, fun ψ hψ1 hψe => ?_⟩
  have r' : ∀ u : (ouDomain D.ha).prod (ouDomain D.ha),
      ψ (D.linOp u) = (l : ℂ) * ψ (u : H2Space (refA ν β)) := fun u => by rw [hopU]; exact hψe u
  rw [el] at e' r'
  exact (amp_match (hcirc _ (Or.inr rfl)) H.eigA e' H.normA hφn H.rowA r' H.AA hψ1).2

set_option maxHeartbeats 1600000 in
/-- **`|ψ_i(𝓛̇w)| ≤ N(a)‖w‖`** for the two central rows (`centralgraphv4:left`). -/
theorem central_left_family (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (h : CentralEigenvalues ν lamS lamA) :
    ∃ (C : ℝ) (n : ℕ), 1 ≤ C ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ D : ProfileCoupledData ν β (refA ν β),
      ∀ (φS φA : (ouDomain D.ha).prod (ouDomain D.ha)) (ψS ψA : H2Space (refA ν β) →L[ℂ] ℂ),
        CentralPair D (lamS β) (lamA β) φS φA ψS ψA → ∀ w : dom0Submodule D.ha,
        ‖ψS (opDot D w)‖ ≤ C * refA ν β ^ n * ‖dom0Incl D.ha w‖ ∧
        ‖ψA (opDot D w)‖ ≤ C * refA ν β ^ n * ‖dom0Incl D.ha w‖ := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨CB, CL, k, -, hCL, β₁, h1⟩ := CentralSp.centralgraphv4_left_family canonColdFamily hν1 hν2
    (N₀ := pocketN0) (A := 1) le_rfl one_pos
  obtain ⟨β₂, h2⟩ := central_basic h
  obtain ⟨β₃, h3⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β₄, h4⟩ := family_a_mu_large canonColdFamily 1 (μ₀ := 1) one_pos
  refine ⟨max 1 (CL * 2 ^ k), k, le_max_left _ _, max (max β₁ β₂) (max β₃ β₄),
    fun β hβ D φS φA ψS ψA H w => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hβ
  have ha5 : (50000 : ℝ) ≤ refA ν β := (h3 β b3 ν hνI).ha
  obtain ⟨-, hμ0, hμ1⟩ := h4 β b4 ν hνI
  obtain ⟨-, -, hS1, hA1, hD⟩ := h2 β b2
  obtain ⟨hid, hcirc⟩ := hD D
  obtain ⟨ha, Pr, Ps, lS, lA, φS', φA', ψS', ψA', wuS, wvS, wuA, wvA, Bl, Ef, ψSL, ψAL, DS, hlS0, hlS1, DA,
    hlA0, hlA3, -, -, -, -, qS, qA, nS, nA, -⟩ := h1 β b1
  have hμ1' : Pr.μ ≤ 1 := by rw [DS.hPμ]; exact hμ1
  have ha' : 3 ≤ refA ν β / 32 := by linarith
  obtain ⟨-, -, kS, -⟩ := raw_weak hν1 hν2 hν0 D hid hcirc ha Pr DS.hPE DS.hPμ DS.hPF φS' ψS' DS.hφe DS.hφn
    DS.hψ1 DS.hψe hlS0 (by linarith) H
  obtain ⟨-, -, kA⟩ := raw_amp hν1 hν2 hν0 D hid hcirc ha Pr DA.hPE DA.hPμ DA.hPF φA' DA.hφe DA.hφ0
    hlA0 (by rw [abs_of_pos hlA0]; linarith) H
  have kA' := kA ψA' DA.hψ1 DA.hψe
  have hN : CL * (refA ν β + 1) ^ k ≤ max 1 (CL * 2 ^ k) * refA ν β ^ k :=
    (add_one_pow_le (by linarith) hCL k).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (by linarith) _))
  have e1 : ‖ψS (opDot D w)‖ = ‖ψSL (dom0Incl ha w)‖ :=
    (kS (opDot D w)).symm.trans (congrArg norm (qS w)).symm
  have e2 : ‖ψA (opDot D w)‖ = ‖ψAL (dom0Incl ha w)‖ :=
    (congrArg (fun ψ : H2Space (refA ν β) →L[ℂ] ℂ => ‖ψ (opDot D w)‖) kA').symm.trans
      (congrArg norm (qA w)).symm
  exact ⟨e1.le.trans ((ContinuousLinearMap.le_opNorm ψSL _).trans
      (mul_le_mul_of_nonneg_right (nS.trans hN) (norm_nonneg _))),
    e2.le.trans ((ContinuousLinearMap.le_opNorm ψAL _).trans
      (mul_le_mul_of_nonneg_right (nA.trans hN) (norm_nonneg _)))⟩

/-- A unimodular change of the column. -/
lemma opDot_smul_dom {β : ℝ} (D : ProfileCoupledData ν β (refA ν β)) {t : ℂ}
    {φ φ' : (ouDomain D.ha).prod (ouDomain D.ha)} (h : φ = t • φ') :
    opDot D (dom0OfDom D.ha φ) = t • opDot D (dom0OfDom D.ha φ') := by
  have e : dom0OfDom D.ha φ = t • dom0OfDom D.ha φ' := by
    apply dom0Incl_injective D.ha
    rw [map_smul, dom0Incl_dom0OfDom, dom0Incl_dom0OfDom, h]; rfl
  rw [e, map_smul]

set_option maxHeartbeats 1600000 in
/-- **The numerators of the central modes**: `|ψ_s(𝓛̇φ_i)| ≤ N/P` (`ampdiagv4:weaknumerator`) and
`|ψ_amp(𝓛̇φ_i)| ≤ Nμ` (`ampparamv4:numerator`), `i ∈ {s, amp}`. -/
theorem central_num_family (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (h : CentralEigenvalues ν lamS lamA) :
    ∃ (C : ℝ) (n : ℕ), 1 ≤ C ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ D : ProfileCoupledData ν β (refA ν β),
      ∀ (φS φA : (ouDomain D.ha).prod (ouDomain D.ha)) (ψS ψA : H2Space (refA ν β) →L[ℂ] ℂ),
        CentralPair D (lamS β) (lamA β) φS φA ψS ψA →
        ‖ψS (opDot D (dom0OfDom D.ha φS))‖ ≤ C * refA ν β ^ n / Dyn.refP ν β ∧
        ‖ψS (opDot D (dom0OfDom D.ha φA))‖ ≤ C * refA ν β ^ n / Dyn.refP ν β ∧
        ‖ψA (opDot D (dom0OfDom D.ha φS))‖ ≤ C * refA ν β ^ n * refMu ν β ∧
        ‖ψA (opDot D (dom0OfDom D.ha φA))‖ ≤ C * refA ν β ^ n * refMu ν β := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨C₁, k₁, hC₁, β₁, h1⟩ := ampdiagv4_weaknumerator_family canonColdFamily hν1 hν2
    (N₀ := pocketN0) le_rfl
  obtain ⟨C₂, k₂, hC₂, β₂, h2⟩ := amp_numerator_pinned_family canonColdFamily hν1 hν2
    (N₀ := pocketN0) le_rfl
  obtain ⟨β₃, h3⟩ := central_basic h
  obtain ⟨A, -, hA⟩ := pocket_cluster_geometry hν1 hν2
    (N₀ := pocketN0) (le_trans (by norm_num) four_le_pocketN0) (ρ := 1 / 32) (by norm_num)
  obtain ⟨β₄, h4⟩ := family_a_mu_large canonColdFamily (max A 50000) (μ₀ := 1) one_pos
  obtain ⟨β₅, h5⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  refine ⟨max 1 (max (C₁ * 2 ^ k₁) (C₂ * 2 ^ k₂)), k₁ + k₂, le_max_left _ _,
    max (max β₁ β₂) (max β₃ (max β₄ β₅)), fun β hβ D φS φA ψS ψA H => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨b1, b2⟩, b3, b4, b5⟩ := hβ
  obtain ⟨haA, hμ0, hμ1⟩ := h4 β b4 ν hνI
  have haA' : A ≤ refA ν β := (le_max_left _ _).trans haA
  have ha5 : (50000 : ℝ) ≤ refA ν β := (le_max_right _ _).trans haA
  have hP8 : (10 : ℝ) ^ 8 ≤ Dyn.refP ν β := (h5 β b5 ν hνI).hPb
  have hP0 : 0 < Dyn.refP ν β := by linarith
  have hμ0' : 0 < refMu ν β := hμ0
  obtain ⟨-, hgA, -⟩ := hA _ haA'
  obtain ⟨-, -, -, -, hD⟩ := h3 β b3
  obtain ⟨hid, hcirc⟩ := hD D
  obtain ⟨ha', Pr', lS', lA', φS', φA', ψA', hE', hμ', hF', eS', nS', -, eA', vA', -, oA', rA', lS0', lS1',
    lA0', lA1', gS, gA, numS, numA, -⟩ := h2 β b2
  obtain ⟨ha, Pr, Ps, lS, lA, φS'', φA'', ψS'', ψA'', hE, hμ, hF, -, lS0, eS, nS, -, eA, vA, -, oS, -, rS, -,
    aS, aA, wS, wA, -⟩ := h1 β b1
  have ha32 : 1 ≤ refA ν β / 32 := by linarith
  have el1 : lS = lS' := by rw [← aS, gS]
  have el2 : lA = lA' := by rw [← aA, gA]
  have hlA' : |lA'| ≤ refA ν β / 32 := by
    refine lA1'.le.trans (hgA.le.trans (le_of_eq ?_))
    show 1 / 32 * refA ν β = refA ν β / 32
    ring
  -- the weak row
  obtain ⟨-, ⟨t, ht, hφS⟩, kS, -⟩ := raw_weak hν1 hν2 hν0 D hid hcirc ha Pr hE hμ hF φS'' ψS'' eS nS oS rS lS0
    (by rw [el1]; linarith) H
  obtain ⟨-, hφA, -⟩ := raw_amp hν1 hν2 hν0 D hid hcirc ha Pr hE hμ hF φA'' eA vA (by rw [el2]; exact lA0')
    (by rw [el2]; exact hlA') H
  -- the amplitude row
  obtain ⟨-, hφA', kA⟩ := raw_amp hν1 hν2 hν0 D hid hcirc ha' Pr' hE' hμ' hF' φA' eA' vA' lA0' hlA' H
  have kA' := kA ψA' oA' rA'
  obtain ⟨⟨t', ht', hφS'⟩⟩ : Nonempty (∃ t : ℂ, ‖t‖ = 1 ∧ φS = t • φS') := by
    have hop : D.linOp = coupledLin ha' hν1 hν2.le Pr'.Vm Pr'.Bm (Pr'.Cm hν0) (Pr'.Rm hν0) :=
      linOp_eq_of_profile hν1 hν2 hν0 ha' Pr' hE' hμ' hF' D
    have h0 : (φS'.1 : H2Space (refA ν β)) ≠ 0 := by
      have : ‖(φS'.1 : H2Space (refA ν β))‖ = 1 := nS'
      exact norm_pos_iff.mp (by rw [this]; exact one_pos)
    have e' : D.linOp φS' = (lS' : ℂ) • (φS'.1 : H2Space (refA ν β)) := by rw [hop]; exact eS'
    have el : lS' = lamS β := (hid lS' φS' h0 e' (by linarith)).1 lS0'
    rw [el] at e'
    obtain ⟨c, r, r0, s1, s2, s3⟩ := hcirc _ (Or.inl rfl)
    obtain ⟨ψ₀, w1, w2, -, w4, -⟩ := FimiSpec.exists_row_of_rank_one D.hres D.hres_open D.hres_diff
      D.hres_cpt r0 s1 s2 s3 h0 e'
    exact ⟨(weak_match (hcirc _ (Or.inl rfl)) H.eigS e' H.normS nS' H.rowS w2 H.SS w1).1⟩
  have ha1 : (1 : ℝ) ≤ refA ν β := by linarith
  have han : ∀ m : ℕ, (1 : ℝ) ≤ refA ν β ^ m := fun m => one_le_pow₀ ha1
  have hM0 : 0 ≤ max 1 (max (C₁ * 2 ^ k₁) (C₂ * 2 ^ k₂)) := le_trans zero_le_one (le_max_left _ _)
  have hN1 : C₁ * (refA ν β + 1) ^ k₁ ≤ max 1 (max (C₁ * 2 ^ k₁) (C₂ * 2 ^ k₂)) * refA ν β ^ (k₁ + k₂) := by
    refine (add_one_pow_le ha1 hC₁ k₁).trans ?_
    rw [pow_add]
    exact mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
      (le_mul_of_one_le_right (by linarith [han k₁]) (han k₂)) (by linarith [han k₁]) hM0
  have hN2 : C₂ * (refA ν β + 1) ^ k₂ ≤ max 1 (max (C₁ * 2 ^ k₁) (C₂ * 2 ^ k₂)) * refA ν β ^ (k₁ + k₂) := by
    refine (add_one_pow_le ha1 hC₂ k₂).trans ?_
    rw [pow_add]
    exact mul_le_mul ((le_max_right _ _).trans (le_max_right _ _))
      (le_mul_of_one_le_left (by linarith [han k₂]) (han k₁)) (by linarith [han k₂]) hM0
  have hμeq : Pr'.μ = refMu ν β := hμ'
  -- transport
  have hsm : ∀ (ψ : H2Space (refA ν β) →L[ℂ] ℂ) {t : ℂ} {φ φ' : (ouDomain D.ha).prod (ouDomain D.ha)},
      ‖t‖ = 1 → φ = t • φ' → ‖ψ (opDot D (dom0OfDom D.ha φ))‖ = ‖ψ (opDot D (dom0OfDom D.ha φ'))‖ := by
    intro ψ t φ φ' ht hφ
    rw [opDot_smul_dom D hφ, map_smul, norm_smul, ht, one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsm ψS ht hφS, ← kS]
    exact wS.trans (div_le_div_of_nonneg_right hN1 hP0.le)
  · rw [← hφA, ← kS]
    exact wA.trans (div_le_div_of_nonneg_right hN1 hP0.le)
  · rw [hsm ψA ht' hφS', ← kA']
    refine numS.trans ?_
    rw [hμeq]
    exact mul_le_mul_of_nonneg_right hN2 hμ0'.le
  · rw [← hφA', ← kA']
    refine numA.trans ?_
    rw [hμeq]
    exact mul_le_mul_of_nonneg_right hN2 hμ0'.le

/-- The bound of an operator on a structured vector `g + e`. -/
lemma struct_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
    {T : E →L[ℂ] E} {g e : E} {h : F} {A B X : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (q1 : ‖T‖ ≤ A)
    (q2 : ‖T e‖ ≤ B * ‖h‖) (q3 : ‖g‖ + ‖h‖ ≤ X) : ‖T (g + e)‖ ≤ A * X + B * X := by
  have g0 := norm_nonneg g
  have h0 := norm_nonneg h
  rw [map_add]
  have t1 := (T.le_opNorm g).trans (mul_le_mul q1 (by linarith : ‖g‖ ≤ X) g0 hA)
  have t2 := q2.trans (mul_le_mul_of_nonneg_left (by linarith : ‖h‖ ≤ X) hB)
  exact (norm_add_le _ _).trans (add_le_add t1 t2)

/-- The constants of `central_red_family`. -/
lemma red_arith {a C₁ C₂ K : ℝ} {k₁ k₂ : ℕ} (ha : 1 ≤ a) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hK2 : (C₁ * 2 ^ k₁) * (C₂ * 2 ^ k₂) + C₁ * (C₂ * 2 ^ k₂) ≤ K) :
    C₁ * (a + 1) ^ k₁ * (C₂ * (a + 1) ^ k₂) + C₁ * a ^ (-(1 / 2 : ℝ)) * (C₂ * (a + 1) ^ k₂) ≤
      K * a ^ (k₁ + k₂) := by
  have han : ∀ m : ℕ, (1 : ℝ) ≤ a ^ m := fun m => one_le_pow₀ ha
  have hr : a ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha (by norm_num)
  have e1 := add_one_pow_le ha hC₁ k₁
  have e2 := add_one_pow_le ha hC₂ k₂
  have p2 : 0 ≤ C₂ * (a + 1) ^ k₂ := by positivity
  have p3 : 0 ≤ C₁ * 2 ^ k₁ * a ^ k₁ := by positivity
  have t1 : C₁ * (a + 1) ^ k₁ * (C₂ * (a + 1) ^ k₂) ≤ (C₁ * 2 ^ k₁) * (C₂ * 2 ^ k₂) * a ^ (k₁ + k₂) := by
    refine (mul_le_mul e1 e2 p2 p3).trans (le_of_eq ?_)
    rw [pow_add]; ring
  have t2 : C₁ * a ^ (-(1 / 2 : ℝ)) * (C₂ * (a + 1) ^ k₂) ≤ C₁ * (C₂ * 2 ^ k₂) * a ^ (k₁ + k₂) := by
    calc C₁ * a ^ (-(1 / 2 : ℝ)) * (C₂ * (a + 1) ^ k₂) ≤ C₁ * 1 * (C₂ * 2 ^ k₂ * a ^ k₂) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hr hC₁) e2 p2 (by linarith)
      _ = C₁ * (C₂ * 2 ^ k₂) * a ^ k₂ := by ring
      _ ≤ C₁ * (C₂ * 2 ^ k₂) * a ^ (k₁ + k₂) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [pow_add]
          exact le_mul_of_one_le_left (by linarith [han k₂]) (han k₁)
  have t3 := mul_le_mul_of_nonneg_right hK2 (by linarith [han (k₁ + k₂)] : 0 ≤ a ^ (k₁ + k₂))
  linarith

set_option maxHeartbeats 1600000 in
/-- **The reduced resolvent of the two central modes** (`centralgraphv4:reduced`): the circle `|z| = a/32` lies
in the resolvent set, `Π_c = ψ_s ⊗ φ_s + ψ_amp ⊗ φ_amp` is its Riesz projection, and
`‖R_c(λ_i)‖ ≤ N`, `‖R_c(λ_i)𝓛̇φ_i‖ ≤ N` for the Cauchy transform `R_c`. -/
theorem central_red_family (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (h : CentralEigenvalues ν lamS lamA) :
    ∃ (C : ℝ) (n : ℕ), 1 ≤ C ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ D : ProfileCoupledData ν β (refA ν β),
      ∀ (φS φA : (ouDomain D.ha).prod (ouDomain D.ha)) (ψS ψA : H2Space (refA ν β) →L[ℂ] ℂ),
        CentralPair D (lamS β) (lamA β) φS φA ψS ψA →
        sphere (0 : ℂ) (1 / 32 * refA ν β) ⊆ nonEig D.linOp ∧
        dist (lamS β : ℂ) 0 < 1 / 32 * refA ν β ∧ dist (lamA β : ℂ) 0 < 1 / 32 * refA ν β ∧
        (∀ U, rieszP D.res 0 (1 / 32 * refA ν β) U = ψS U • (φS : H2Space (refA ν β)) +
          ψA U • (φA : H2Space (refA ν β))) ∧
        ‖cauchyRes D.res 0 (1 / 32 * refA ν β) (lamS β : ℂ)‖ ≤ C * refA ν β ^ n ∧
        ‖cauchyRes D.res 0 (1 / 32 * refA ν β) (lamA β : ℂ)‖ ≤ C * refA ν β ^ n ∧
        ‖cauchyRes D.res 0 (1 / 32 * refA ν β) (lamS β : ℂ) (opDot D (dom0OfDom D.ha φS))‖ ≤
          C * refA ν β ^ n ∧
        ‖cauchyRes D.res 0 (1 / 32 * refA ν β) (lamA β : ℂ) (opDot D (dom0OfDom D.ha φA))‖ ≤
          C * refA ν β ^ n := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨C₁, C₂, C₃, k₁, k₂, k₃, hC₁, hC₂, -, β₁, h1⟩ :=
    CentralSp.centralgraphv4_projections_family canonColdFamily hν1 hν2 (N₀ := pocketN0) le_rfl
  obtain ⟨β₂, h2⟩ := central_basic h
  obtain ⟨β₃, h3⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨K, hK⟩ : ∃ K, K = C₁ * 2 ^ k₁ + (C₁ * 2 ^ k₁) * (C₂ * 2 ^ k₂) + C₁ * (C₂ * 2 ^ k₂) := ⟨_, rfl⟩
  have hc1 : 0 ≤ C₁ * 2 ^ k₁ := by positivity
  have hc2 : 0 ≤ C₂ * 2 ^ k₂ := by positivity
  have hc3 : 0 ≤ (C₁ * 2 ^ k₁) * (C₂ * 2 ^ k₂) := mul_nonneg hc1 hc2
  have hc4 : 0 ≤ C₁ * (C₂ * 2 ^ k₂) := mul_nonneg hC₁ hc2
  have hK1 : C₁ * 2 ^ k₁ ≤ K := by rw [hK]; linarith
  have hK2 : (C₁ * 2 ^ k₁) * (C₂ * 2 ^ k₂) + C₁ * (C₂ * 2 ^ k₂) ≤ K := by rw [hK]; linarith
  refine ⟨max 1 K, k₁ + k₂, le_max_left _ _, max (max β₁ β₂) β₃, fun β hβ D φS φA ψS ψA H => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨b1, b2⟩, b3⟩ := hβ
  have ha5 : (50000 : ℝ) ≤ refA ν β := (h3 β b3 ν hνI).ha
  obtain ⟨-, -, -, -, hD⟩ := h2 β b2
  obtain ⟨hid, hcirc⟩ := hD D
  obtain ⟨ha, Pr, R, δ, lS, lA, φS', φA', ψS', ψA', wuS, wvS, wuA, wvA, Pis, Pia, -, hE, hμ, hF, HR, hRc, hS,
    -, -, DS, hlS0, DA, hlA0, -, hbS, hbA, -, -, -, hPs, hPa, hsplit, rs, ra, hred, ⟨gS, gA, hhS, hhA, eS, nS, eA,
    nA⟩, -⟩ := h1 β b1
  have hop : D.linOp = coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) :=
    linOp_eq_of_profile hν1 hν2 hν0 ha Pr hE hμ hF D
  have ha0 : 0 < refA ν β := by linarith
  have hbS' : |lS| ≤ refA ν β / 64 := by
    have h5 := mem_closedBall_zero_iff.mp hbS
    rw [Complex.norm_real, Real.norm_eq_abs] at h5
    have h6 : (1 / 32 * refA ν β) / 2 = refA ν β / 64 := by ring
    exact h5.trans (le_of_eq h6)
  have hbA' : |lA| ≤ refA ν β / 64 := by
    have h5 := mem_closedBall_zero_iff.mp hbA
    rw [Complex.norm_real, Real.norm_eq_abs] at h5
    have h6 : (1 / 32 * refA ν β) / 2 = refA ν β / 64 := by ring
    exact h5.trans (le_of_eq h6)
  obtain ⟨elS, ⟨t, ht, hφS⟩, -, kS⟩ := raw_weak hν1 hν2 hν0 D hid hcirc ha Pr DS.hPE DS.hPμ DS.hPF φS' ψS'
    DS.hφe DS.hφn DS.hψ1 DS.hψe hlS0 (by linarith) H
  obtain ⟨elA, hφA, kA⟩ := raw_amp hν1 hν2 hν0 D hid hcirc ha Pr DA.hPE DA.hPμ DA.hPF φA' DA.hφe DA.hφ0
    hlA0 (by linarith) H
  have kA' := kA ψA' DA.hψ1 DA.hψe
  have HR' : IsResolventOn D.linOp (nonEig D.linOp) R := by rw [hop]; exact HR
  have hS' : sphere (0 : ℂ) (1 / 32 * refA ν β) ⊆ nonEig D.linOp := by rw [hop]; exact hS
  have hr0 : 0 < 1 / 32 * refA ν β := by linarith
  have hcr : ∀ z, cauchyRes D.res 0 (1 / 32 * refA ν β) z = cauchyRes R 0 (1 / 32 * refA ν β) z := fun z =>
    cauchyRes_congr_res D.hres HR' hr0.le hS' z
  have hrz : rieszP D.res 0 (1 / 32 * refA ν β) = rieszP R 0 (1 / 32 * refA ν β) :=
    rieszP_congr hr0.le fun z hz => D.hres.eq_of_isResolventOn HR' (hS' hz)
  have ha1 : (1 : ℝ) ≤ refA ν β := by linarith
  have han : ∀ m : ℕ, (1 : ℝ) ≤ refA ν β ^ m := fun m => one_le_pow₀ ha1
  have hKn : ∀ {x : ℝ}, x ≤ K * refA ν β ^ (k₁ + k₂) → x ≤ max 1 K * refA ν β ^ (k₁ + k₂) := fun hx =>
    hx.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg ha0.le _))
  have hN1 : C₁ * (refA ν β + 1) ^ k₁ ≤ K * refA ν β ^ (k₁ + k₂) := by
    refine (add_one_pow_le ha1 hC₁ k₁).trans ?_
    rw [pow_add]
    refine mul_le_mul hK1 (le_mul_of_one_le_right (by linarith [han k₁]) (han k₂)) (by linarith [han k₁]) ?_
    exact le_trans (by positivity) hK1
  obtain ⟨n1, m1⟩ := hred (lS : ℂ) hbS
  obtain ⟨n2, m2⟩ := hred (lA : ℂ) hbA
  have hred0 := red_arith (a := refA ν β) (k₁ := k₁) (k₂ := k₂) ha1 hC₁ hC₂ hK2
  have hA0 : 0 ≤ C₁ * (refA ν β + 1) ^ k₁ := by positivity
  have hB0 : 0 ≤ C₁ * refA ν β ^ (-(1 / 2 : ℝ)) := mul_nonneg hC₁ (Real.rpow_nonneg ha0.le _)
  refine ⟨hS', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← elS, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith
  · rw [← elA, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith
  · intro U
    rw [hrz]
    have e1 := congrArg (fun T : H2Space (refA ν β) →L[ℂ] H2Space (refA ν β) => T U) hsplit
    refine e1.trans ?_
    have e2 := rs U
    have e3 := ra U
    rw [← kS U, ← kA', ← hφA]
    exact congrArg₂ (· + ·) e2 e3
  · rw [hcr, ← elS]; exact hKn (n1.trans hN1)
  · rw [hcr, ← elA]; exact hKn (n2.trans hN1)
  · rw [opDot_smul_dom D hφS, map_smul, norm_smul, ht, one_mul, hcr, ← elS]
    have e1 : opDot D (dom0OfDom D.ha φS') = gS + R10.burnSource ν Pr hhS := eS
    rw [e1]
    exact hKn ((struct_bound hA0 hB0 n1 (m1 hhS) nS).trans hred0)
  · rw [← hφA, hcr, ← elA]
    have e1 : opDot D (dom0OfDom D.ha φA') = gA + R10.burnSource ν Pr hhA := eA
    rw [e1]
    exact hKn ((struct_bound hA0 hB0 n2 (m2 hhA) nA).trans hred0)

/-- The fixed-domain operator does not depend on the bounds stored in the profile. -/
lemma opDom_eq_of_profile {β : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hν0 : 0 < ν)
    (D : ProfileCoupledData ν β (refA ν β)) (ha : 0 < refA ν β) (Pr : CoupledProfile)
    (hE : Pr.E = profE canonK canonK' β ν (mZero canonK canonK' β ν)) (hμ : Pr.μ = refMu ν β)
    (hF : ∀ x, Pr.F x = profE canonK canonK' β ν (mZero canonK canonK' β ν) x *
      asmF canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0)) (t : ℝ) (w : dom0Submodule D.ha) :
    opDom D t w = physOpDom canonK canonK' β ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) t w := by
  have hop : D.linOp = coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) :=
    linOp_eq_of_profile hν1 hν2 hν0 ha Pr hE hμ hF D
  unfold opDom
  rw [physOpDom_apply_eq_driftFamily, physOpDom_apply_eq_driftFamily]
  unfold driftFamily
  have e := congrArg (fun L : (ouDomain D.ha).prod (ouDomain D.ha) →ₗ[ℂ] H2Space (refA ν β) =>
    L (dom0ToDom D.ha w)) hop
  exact congrArg (fun x : H2Space (refA ν β) => x -
    ((ProfileC1.refA canonK canonK' ν t - refA ν β : ℝ) : ℂ) • dilProd D.ha (dom0ToDom D.ha w) +
      physMultPert canonK canonK' ν β D.ha t (dom0Incl D.ha w)) e

set_option maxHeartbeats 1600000 in
/-- **The amplitude connection** (`ampdiagv4:theorem`): if `φ̇ ∈ 𝒟₀` solves the differentiated equation
`𝓛̇φ_amp + 𝓛φ̇ = cφ_amp + λ_ampφ̇` with `φ̇_u(0) = 0`, then `|ψ_amp(φ̇)| ≤ NμP`. -/
theorem central_diag_family (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (h : CentralEigenvalues ν lamS lamA) :
    ∃ (C : ℝ) (n : ℕ), 1 ≤ C ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ D : ProfileCoupledData ν β (refA ν β),
      ∀ (φS φA : (ouDomain D.ha).prod (ouDomain D.ha)) (ψS ψA : H2Space (refA ν β) →L[ℂ] ℂ),
        CentralPair D (lamS β) (lamA β) φS φA ψS ψA → ∀ (φd : dom0Submodule D.ha) (c : ℂ),
        opDot D (dom0OfDom D.ha φA) + D.linOp (dom0ToDom D.ha φd) =
          c • (φA : H2Space (refA ν β)) + (lamA β : ℂ) • dom0Incl D.ha φd →
        dom0EvalU0 D.ha φd = 0 →
        ‖ψA (dom0Incl D.ha φd)‖ ≤ C * refA ν β ^ n * (refMu ν β * Dyn.refP ν β) := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨C₁, k₁, hC₁, β₁, h1⟩ := amp_diag_pinned_family canonColdFamily hν1 hν2
    (N₀ := pocketN0) le_rfl
  obtain ⟨_, _, _, β₂, h2⟩ := amp_numerator_pinned_family canonColdFamily hν1 hν2
    (N₀ := pocketN0) le_rfl
  obtain ⟨β₃, h3⟩ := central_basic h
  obtain ⟨A, -, hA⟩ := pocket_cluster_geometry hν1 hν2
    (N₀ := pocketN0) (le_trans (by norm_num) four_le_pocketN0) (ρ := 1 / 32) (by norm_num)
  obtain ⟨β₄, h4⟩ := family_a_mu_large canonColdFamily (max A 50000) (μ₀ := 1) one_pos
  obtain ⟨β₅, h5⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β₆, h6⟩ := opDom_C1 hνI
  refine ⟨max 1 (C₁ * 2 ^ k₁), k₁, le_max_left _ _,
    max (max β₁ β₂) (max β₃ (max β₄ (max β₅ (β₆ + 1)))), fun β hβ D φS φA ψS ψA H φd c hφd hev => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨b1, b2⟩, b3, b4, b5, b6⟩ := hβ
  obtain ⟨haA, hμ0, hμ1⟩ := h4 β b4 ν hνI
  have haA' : A ≤ refA ν β := (le_max_left _ _).trans haA
  have ha5 : (50000 : ℝ) ≤ refA ν β := (le_max_right _ _).trans haA
  have hP8 : (10 : ℝ) ^ 8 ≤ Dyn.refP ν β := (h5 β b5 ν hνI).hPb
  have hP0 : 0 < Dyn.refP ν β := by linarith
  have hμ0' : 0 < refMu ν β := hμ0
  obtain ⟨-, hgA, -⟩ := hA _ haA'
  obtain ⟨-, -, -, -, hD⟩ := h3 β b3
  obtain ⟨hid, hcirc⟩ := hD D
  obtain ⟨_, _, _, lA', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, lA0', lA1', _, gA, _, _,
    hdA, _, _⟩ := h2 β b2
  obtain ⟨ha, Pr, δ, Pia, φt, lA, φA', ψA', hδ, hE, hμ, hF, -, hφt, -, -, hprops, hφβ, aA, eA, vA, oA, rA, hbd, -,
    -⟩ := h1 β b1
  have el2 : lA = lA' := by rw [← aA, gA]
  have hlA' : |lA'| ≤ refA ν β / 32 := by
    refine lA1'.le.trans (hgA.le.trans (le_of_eq ?_))
    show 1 / 32 * refA ν β = refA ν β / 32
    ring
  obtain ⟨elA, hφA, kA⟩ := raw_amp hν1 hν2 hν0 D hid hcirc ha Pr hE hμ hF φA' eA vA (by rw [el2]; exact lA0')
    (by rw [el2]; exact hlA') H
  have kA' := kA ψA' oA rA
  -- the differentiated equation of the branch
  obtain ⟨φ₁, hφ₁⟩ : ∃ φ₁ : ℝ → dom0Submodule D.ha, φ₁ = φt := ⟨_, rfl⟩
  have hnhds : ball β δ ∈ 𝓝 β := isOpen_ball.mem_nhds (mem_ball_self hδ)
  have d1 : HasDerivAt φ₁ (deriv φ₁ β) β := by
    rw [hφ₁]
    exact ((hφt.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have d2 : HasDerivAt (actualLamA canonK canonK' ν pocketN0) (deriv (actualLamA canonK canonK' ν pocketN0) β) β :=
    hdA.hasDerivAt
  have d3 := (h6 β D).2 β (by linarith)
  have hval : φ₁ β = dom0OfDom D.ha φA := by rw [hφ₁, ← hφA]; exact hφβ
  have hpr : ∀ t ∈ ball β δ, opDom D t (φ₁ t) =
      (actualLamA canonK canonK' ν pocketN0 t : ℂ) • dom0Incl D.ha (φ₁ t) ∧ dom0EvalU0 D.ha (φ₁ t) = 1 := by
    intro t ht
    obtain ⟨p1, -, p3⟩ := hprops t ht
    rw [opDom_eq_of_profile hν1 hν2 hν0 D ha Pr hE hμ hF, hφ₁]
    exact ⟨p1, p3⟩
  have d4 := hasDerivAt_clm_apply d3 d1
  have d5 : HasDerivAt (fun t => (actualLamA canonK canonK' ν pocketN0 t : ℂ) • dom0Incl D.ha (φ₁ t))
      ((actualLamA canonK canonK' ν pocketN0 β : ℂ) • dom0Incl D.ha (deriv φ₁ β) +
        ((deriv (actualLamA canonK canonK' ν pocketN0) β : ℝ) : ℂ) • dom0Incl D.ha (φ₁ β)) β :=
    d2.ofReal_comp.smul (hasDerivAt_clm_const (T := dom0Incl D.ha) d1)
  have he := d4.unique (d5.congr_of_eventuallyEq
    (Filter.eventually_of_mem hnhds fun t ht => (hpr t ht).1))
  have d6 : HasDerivAt (fun t => dom0EvalU0 D.ha (φ₁ t)) (dom0EvalU0 D.ha (deriv φ₁ β)) β :=
    hasDerivAt_clm_const (T := dom0EvalU0 D.ha) d1
  have hev0 : dom0EvalU0 D.ha (deriv φ₁ β) = 0 :=
    d6.unique ((hasDerivAt_const β (1 : ℂ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem hnhds fun t ht => (hpr t ht).2))
  have hacA : actualLamA canonK canonK' ν pocketN0 β = lamA β := by rw [aA, elA]
  rw [hacA, hval, dom0Incl_dom0OfDom] at he
  -- the difference is an eigenvector vanishing at the centre
  obtain ⟨dd, hdd⟩ : ∃ dd, dd = φd - ((β : ℝ) : ℂ) • deriv φ₁ β := ⟨_, rfl⟩
  have hβ0 : 0 < β := by have := (h5 β b5 ν hνI).hβ; linarith
  have e1 : opDot D (dom0OfDom D.ha φA) + D.linOp (dom0ToDom D.ha (((β : ℝ) : ℂ) • deriv φ₁ β)) =
      (((β * deriv (actualLamA canonK canonK' ν pocketN0) β : ℝ)) : ℂ) • (φA : H2Space (refA ν β)) +
        (lamA β : ℂ) • dom0Incl D.ha (((β : ℝ) : ℂ) • deriv φ₁ β) := by
    rw [← opDom_self, map_smul, map_smul]
    have e2 : opDot D (dom0OfDom D.ha φA) = ((β : ℝ) : ℂ) • physOpDomDeriv canonK canonK' ν D.ha β
      (dom0OfDom D.ha φA) := rfl
    rw [e2, ← smul_add, he]
    push_cast
    module
  have e3 : D.linOp (dom0ToDom D.ha dd) = (c - ((β * deriv (actualLamA canonK canonK' ν pocketN0) β : ℝ) : ℂ)) •
      (φA : H2Space (refA ν β)) + (lamA β : ℂ) • dom0Incl D.ha dd := by
    have e4 : D.linOp (dom0ToDom D.ha dd) = D.linOp (dom0ToDom D.ha φd) -
        D.linOp (dom0ToDom D.ha (((β : ℝ) : ℂ) • deriv φ₁ β)) := by
      rw [← opDom_self, ← opDom_self, ← opDom_self, hdd, map_sub]
    rw [e4, hdd, map_sub]
    linear_combination (norm := module) hφd - e1
  have hc0 : c - ((β * deriv (actualLamA canonK canonK' ν pocketN0) β : ℝ) : ℂ) = 0 := by
    have e4 := congrArg ψA e3
    rw [H.rowA, map_add, map_smul, map_smul, H.AA, smul_eq_mul, smul_eq_mul, mul_one] at e4
    have e5 : ((dom0ToDom D.ha dd : (ouDomain D.ha).prod (ouDomain D.ha)) : H2Space (refA ν β)) =
      dom0Incl D.ha dd := rfl
    rw [e5] at e4
    linear_combination -e4
  rw [hc0, zero_smul, zero_add] at e3
  have hdd0 : dom0Incl D.ha dd = 0 := by
    obtain ⟨cc, r, r0, s1, s2, s3⟩ := hcirc _ (Or.inr rfl)
    have hA0 : (φA : H2Space (refA ν β)) ≠ 0 := by
      intro h0
      have := H.normA
      rw [h0, Prod.fst_zero, CentralSp.ouRep_zero D.ha le_rfl] at this
      exact zero_ne_one this
    obtain ⟨ψ₀, -, -, -, u4, -⟩ := FimiSpec.exists_row_of_rank_one D.hres D.hres_open D.hres_diff
      D.hres_cpt r0 s1 s2 s3 hA0 H.eigA
    have e5 : dom0Incl D.ha dd = ψ₀ (dom0Incl D.ha dd) • (φA : H2Space (refA ν β)) :=
      u4 (dom0ToDom D.ha dd) e3
    have e6 : dom0EvalU0 D.ha dd = 0 := by rw [hdd, map_sub, map_smul, hev0, hev, smul_zero, sub_zero]
    have e7 : dom0EvalU0 D.ha dd = ouRep D.ha (dom0Incl D.ha dd).1 0 := rfl
    have e8 := (ouRep_smul_dom D.ha (ψ₀ (dom0Incl D.ha dd)) φA le_rfl).1
    rw [← e5, H.normA, mul_one, ← e7, e6] at e8
    rw [e5, ← e8, zero_smul]
  have hfin : dom0Incl D.ha φd = dom0Incl D.ha (((β : ℝ) : ℂ) • deriv φ₁ β) := by
    rw [hdd, map_sub] at hdd0
    exact sub_eq_zero.mp hdd0
  have hb1 : ‖ψA (dom0Incl D.ha (((β : ℝ) : ℂ) • deriv φ₁ β))‖ ≤
      C₁ * (refA ν β + 1) ^ k₁ * refMu ν β * Dyn.refP ν β := by
    rw [← kA', hφ₁]
    have hμeq : Pr.μ = refMu ν β := hμ
    rw [← hμeq]
    exact hbd
  rw [hfin]
  refine hb1.trans ?_
  have ha1 : (1 : ℝ) ≤ refA ν β := by linarith
  have hN : C₁ * (refA ν β + 1) ^ k₁ ≤ max 1 (C₁ * 2 ^ k₁) * refA ν β ^ k₁ :=
    (add_one_pow_le ha1 hC₁ k₁).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (by linarith) _))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right hN (by positivity)

end ThermoBlowup.Exact
