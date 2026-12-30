/-
Copyright (c) 2026. All rights reserved.

# The central modes with their dual rows

* `central_amp_lower`: `‖φ_amp‖ ≥ 1/(24a)` for the amplitude column with `φ_{amp,u}(0) = 1`;
* `CentralPair`: the normalized central modes `φ_s, φ_amp` and their dual rows `ψ_s, ψ_amp`;
* **`central_rows_family`**: they exist, the rows are those of the Riesz projections, `‖ψ_i‖ ≤ N(a)` and
  `|ψ_iF_a| ≤ N(a)μP`.
-/
import ThermoBlowup.CentralRaw
import ThermoBlowup.FimiLambda2

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.CentralCol

open ThermoBlowup.FastCol ThermoBlowup.Dyn ThermoBlowup.FimiSpec ThermoBlowup.BurnRows
open ThermoBlowup.SemigroupReal ThermoBlowup.FrameCol

/-! ### The amplitude column is not small -/

set_option maxHeartbeats 1000000 in
/-- The amplitude column normalized by `φ_{amp,u}(0) = 1` has `‖φ_amp‖ ≥ 1/(24a)`. -/
theorem central_amp_lower {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) {lamS lamA : ℝ → ℝ}
    (h : CentralEigenvalues ν lamS lamA) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ D : ProfileCoupledData ν β (refA ν β),
      ∀ φ : (ouDomain D.ha).prod (ouDomain D.ha),
        D.linOp φ = (lamA β : ℂ) • (φ : H2Space (refA ν β)) →
        ouRep D.ha (φ : H2Space (refA ν β)).1 0 = 1 →
        1 / (24 * refA ν β) ≤ ‖(φ : H2Space (refA ν β))‖ := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  obtain ⟨Kh, Ch, Nm, ND, KA, KN, Cq, hKh, -, hCh, hNm, -, -, hKN, hCq, β₁, hh⟩ :=
    CentralSp.centralspacev4_hot_family canonColdFamily (N₀ := pocketN0) (r := 1 / 4)
      (K_strip := 1) (Hexp := 1) (q := 0) hν1 hν2 le_rfl (by norm_num) le_rfl (by norm_num)
      (by norm_num) le_rfl
  obtain ⟨β₂, hid⟩ := h.ident
  obtain ⟨β₃, hs1⟩ := direct_scale_near (Cq := Cq) (ε := 1 / 2) hCq.le (by norm_num)
  obtain ⟨β₄, hC⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β₅, hA⟩ := family_a_mu_large canonColdFamily (48 * pocketN0 + 1) one_pos
  refine ⟨max (max β₁ β₂) (max β₃ (max β₄ β₅)), fun β hβ D φ hφ hφ0 => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨b1, b2⟩, b3, b4, b5⟩ := hβ
  have F0 := hC β b4 ν hνI
  have ha5 : 50000 ≤ refA ν β := F0.ha
  have hPβ : β ≤ Dyn.refP ν β := F0.hPβ
  have hlogβ : 10 ^ 6 ≤ Real.log β := F0.hlogβ
  have hβ1 : 1 < β := F0.hβ
  obtain ⟨hAa, -, -⟩ := hA β b5 ν hνI
  have hAa' : 48 * pocketN0 + 1 ≤ refA ν β := hAa
  have hN₀4 : 4 ≤ pocketN0 := four_le_pocketN0
  obtain ⟨P, hP⟩ : ∃ P, P = Dyn.refP ν β := ⟨_, rfl⟩
  have hP0 : 0 < P := by rw [hP]; linarith
  have ha1 : 1 ≤ refA ν β := by linarith
  have ha0 : 0 < refA ν β := by linarith
  have ha2 : 48 * pocketN0 < refA ν β ^ 2 := by
    have : refA ν β ≤ refA ν β ^ 2 := le_self_pow₀ ha1 (by norm_num)
    linarith
  obtain ⟨ha', Pr, R, Ps, l1, l2, φS, φA, ψA, e1, e2, e3, -, -, -, hPs0, hDir, -, n1, n2, n3, n4, n5,
    -, -, -, m2, m3, m4, m5, m6, m7, -⟩ := hh β b1
  have hL := linOp_eq_of_profile hν1 hν2 hν0 ha' Pr e1 e2 e3 D
  have hEF : Pr.F = fun x => profE canonK canonK' β ν (mZero canonK canonK' β ν) x *
      asmF canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0) := funext e3
  rw [e1, hEF, e2] at hDir
  have hnear := hs1 β b3 ν hν1 hν2 Ps hDir
  rw [← hP] at hnear
  obtain ⟨p1, p2⟩ : P / 2 ≤ Ps ∧ Ps ≤ 2 * P := by
    obtain ⟨h3, h4⟩ := abs_le.mp hnear
    have h5 : 1 / 2 ≤ Ps / P := by linarith
    have h6 : Ps / P ≤ 2 := by linarith
    rw [le_div_iff₀ hP0] at h5
    rw [div_le_iff₀ hP0] at h6
    exact ⟨by linarith, h6⟩
  have hl2 : |l2| ≤ 12 * pocketN0 * refA ν β ^ 2 / Ps := m2.le.trans m3
  have hto : 12 * pocketN0 * refA ν β ^ 2 / Ps ≤ 24 * pocketN0 * refA ν β ^ 2 / P := by
    rw [div_le_div_iff₀ hPs0 hP0]
    have := mul_le_mul_of_nonneg_left (by linarith : P ≤ 2 * Ps)
      (by positivity : 0 ≤ 12 * pocketN0 * refA ν β ^ 2)
    linarith
  obtain ⟨g1, -⟩ := weak_size ha1 hν1 hν2 hP0 hPs0 p2 n3 (hl2.trans hto) ha2
  have q1 : D.linOp φS = (l1 : ℂ) • (φS.1 : H2Space (refA ν β)) := by rw [hL]; exact n4
  have q2 : D.linOp φA = (l2 : ℂ) • (φA.1 : H2Space (refA ν β)) := by rw [hL]; exact m5
  have nS : ‖(φS.1 : H2Space (refA ν β))‖ = 1 := n5
  have vA : ouRep D.ha (φA.1 : H2Space (refA ν β)).1 0 = 1 := m6
  have hS0 : (φS.1 : H2Space (refA ν β)) ≠ 0 := norm_pos_iff.mp (by rw [nS]; exact one_pos)
  have ne0 : ∀ w : H2Space (refA ν β), ouRep D.ha w.1 0 = 1 → w ≠ 0 := by
    intro w hw h0
    rw [h0, Prod.fst_zero, CentralSp.ouRep_zero D.ha le_rfl] at hw
    exact zero_ne_one hw
  have hA0 : (φA.1 : H2Space (refA ν β)) ≠ 0 := ne0 _ vA
  have ha32 : 1 ≤ refA ν β / 32 := by linarith
  obtain ⟨-, -, -, i4⟩ := hid β b2 D l1 l2 φS φA q1 hS0 q2 hA0 n1 (n2.trans ha32)
    (m4.trans ha32) g1
  obtain ⟨c, hc⟩ := i4 φ hφ
  have hf : R10.pairFormDomain D.ha (φA.1 : H2Space (refA ν β)) := R10.pairFormDomain.of_ouDomain φA.2
  have hc1 : c = 1 := by
    rw [hc, Prod.smul_fst, ouRep_smul_of_mem D.ha c hf.1 (hf.smul c).1 le_rfl, vA, mul_one] at hφ0
    exact hφ0
  have h7 : 1 / (12 * (refA ν β + 1)) ≤ ‖(φA.1 : H2Space (refA ν β))‖ := m7
  rw [hc, hc1, one_smul]
  refine le_trans ?_ h7
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-! ### The central modes with their dual rows -/

/-- **The central modes and their dual rows**, normalized as in Section `centralspacev4:section`:
`𝓛φ_s = λ_sφ_s`, `‖φ_s‖ = 1`, `𝓛φ_amp = λ_ampφ_amp`, `φ_{amp,u}(0) = 1`, and the bounded left
eigenrows `ψ_i∘𝓛 = λ_iψ_i` with `ψ_iφ_i = 1`. -/
structure CentralPair {ν β : ℝ} (D : ProfileCoupledData ν β (refA ν β)) (lS lA : ℝ)
    (φS φA : (ouDomain D.ha).prod (ouDomain D.ha)) (ψS ψA : H2Space (refA ν β) →L[ℂ] ℂ) : Prop where
  eigS : D.linOp φS = (lS : ℂ) • (φS : H2Space (refA ν β))
  eigA : D.linOp φA = (lA : ℂ) • (φA : H2Space (refA ν β))
  normS : ‖(φS : H2Space (refA ν β))‖ = 1
  normA : ouRep D.ha (φA : H2Space (refA ν β)).1 0 = 1
  rowS : ∀ u : (ouDomain D.ha).prod (ouDomain D.ha),
    ψS (D.linOp u) = (lS : ℂ) * ψS (u : H2Space (refA ν β))
  rowA : ∀ u : (ouDomain D.ha).prod (ouDomain D.ha),
    ψA (D.linOp u) = (lA : ℂ) * ψA (u : H2Space (refA ν β))
  SS : ψS (φS : H2Space (refA ν β)) = 1
  AA : ψA (φA : H2Space (refA ν β)) = 1

variable {ν β : ℝ} {D : ProfileCoupledData ν β (refA ν β)} {lS lA : ℝ}
  {φS φA : (ouDomain D.ha).prod (ouDomain D.ha)} {ψS ψA : H2Space (refA ν β) →L[ℂ] ℂ}

/-- Biorthogonality of the central modes. -/
lemma CentralPair.biorth (h : CentralPair D lS lA φS φA ψS ψA) (hne : lS ≠ lA) :
    ψS (φA : H2Space (refA ν β)) = 0 ∧ ψA (φS : H2Space (refA ν β)) = 0 := by
  have hne' : (lA : ℂ) - (lS : ℂ) ≠ 0 := by
    rw [sub_ne_zero]; exact fun h' => hne (Complex.ofReal_injective h').symm
  constructor
  · have h1 := h.rowS φA
    rw [h.eigA, map_smul, smul_eq_mul] at h1
    have h2 : ((lA : ℂ) - (lS : ℂ)) * ψS (φA : H2Space (refA ν β)) = 0 := by
      rw [sub_mul, h1, sub_self]
    exact (mul_eq_zero.mp h2).resolve_left hne'
  · have h1 := h.rowA φS
    rw [h.eigS, map_smul, smul_eq_mul] at h1
    have h2 : ((lA : ℂ) - (lS : ℂ)) * ψA (φS : H2Space (refA ν β)) = 0 := by
      rw [sub_mul, h1, sub_self]
    exact (mul_eq_zero.mp h2).resolve_left hne'

set_option maxHeartbeats 1000000 in
/-- **The dual rows of the constructed family.** For the central eigenvalues `λ_s, λ_amp` there are
`C, n` such that for all large `β` and every realization of `𝓛_β`: the normalized central modes and
their dual rows exist, and for every such choice `λ_s ≠ λ_amp`, `ψ_s, ψ_amp` are the rows of the
Riesz projections (`Π_i g = ψ_i(g)φ_i` for every admissible circle around `λ_i`), `‖ψ_i‖ ≤ Ca^n` and
`|ψ_iF_a| ≤ Ca^nμP` (`(filteredprepv6:compatibility)`, `(centralspacev4:pinpair)`). -/
theorem central_rows_family {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) {lamS lamA : ℝ → ℝ}
    (h : CentralEigenvalues ν lamS lamA) :
    ∃ (C : ℝ) (n : ℕ), 1 ≤ C ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ D : ProfileCoupledData ν β (refA ν β),
      lamS β ≠ lamA β ∧
      (∃ (φS φA : (ouDomain D.ha).prod (ouDomain D.ha)) (ψS ψA : H2Space (refA ν β) →L[ℂ] ℂ),
        CentralPair D (lamS β) (lamA β) φS φA ψS ψA) ∧
      ∀ (φS φA : (ouDomain D.ha).prod (ouDomain D.ha)) (ψS ψA : H2Space (refA ν β) →L[ℂ] ℂ),
        CentralPair D (lamS β) (lamA β) φS φA ψS ψA →
        (∀ (c : ℂ) (r : ℝ), 0 < r → sphere c r ⊆ nonEig D.linOp → dist (lamS β : ℂ) c < r →
          Module.finrank ℂ (LinearMap.range (rieszP D.res c r :
            H2Space (refA ν β) →ₗ[ℂ] H2Space (refA ν β))) = 1 →
          ∀ g, rieszP D.res c r g = ψS g • (φS : H2Space (refA ν β))) ∧
        (∀ (c : ℂ) (r : ℝ), 0 < r → sphere c r ⊆ nonEig D.linOp → dist (lamA β : ℂ) c < r →
          Module.finrank ℂ (LinearMap.range (rieszP D.res c r :
            H2Space (refA ν β) →ₗ[ℂ] H2Space (refA ν β))) = 1 →
          ∀ g, rieszP D.res c r g = ψA g • (φA : H2Space (refA ν β))) ∧
        ‖ψS‖ ≤ C * refA ν β ^ n ∧ ‖ψA‖ ≤ C * refA ν β ^ n ∧
        ‖ψS (refColAt ν β (refA ν β))‖ ≤ C * refA ν β ^ n * (refMu ν β * Dyn.refP ν β) ∧
        ‖ψA (refColAt ν β (refA ν β))‖ ≤ C * refA ν β ^ n * (refMu ν β * Dyn.refP ν β) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨C₁, n, β₁, hC₁, hE⟩ := h.eig
  obtain ⟨β₂, h2⟩ := central_amp_lower hν1 hν2 h
  obtain ⟨β₃, h3⟩ := FimiTwo.linOp_refCol
  obtain ⟨C₂, hC₂, β₄, h4⟩ := FimiTwo.refF0_prepared (H := 0) (J := 1) (K := 26) le_rfl le_rfl
    (by norm_num)
  obtain ⟨β₅, hC⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β₆, h6⟩ := central_columns_exist hν1 hν2 h
  refine ⟨24 * C₁ * (2 * C₂), n + 1, by
      have := one_le_mul_of_one_le_of_one_le hC₁ hC₂; nlinarith,
    max (max β₁ β₂) (max (max β₃ β₄) (max β₅ β₆)), fun β hβ D => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩, b5, b6⟩ := hβ
  have F0 := hC β b5 ν hνI
  have ha5 : 50000 ≤ refA ν β := F0.ha
  have hPβ : β ≤ Dyn.refP ν β := F0.hPβ
  have hβ1 : 1 < β := F0.hβ
  have hμ0 : 0 < refMu ν β := F0.hmu
  have ha0 : 0 < refA ν β := by linarith
  have ha1 : 1 ≤ refA ν β := by linarith
  have hP0 : 0 < Dyn.refP ν β := by linarith
  obtain ⟨-, hS0, hA0, hSa, hAa, hD⟩ := hE β b1
  obtain ⟨-, hr⟩ := hD D
  have hne : lamS β ≠ lamA β := by linarith
  -- the existence
  obtain ⟨⟨φS₀, s1, s2⟩, φA₀, t1, t2⟩ := h6 β b6 D
  have hφS0 : ∀ {φ : (ouDomain D.ha).prod (ouDomain D.ha)}, ‖(φ : H2Space (refA ν β))‖ = 1 →
      (φ : H2Space (refA ν β)) ≠ 0 := fun h => norm_pos_iff.mp (by rw [h]; exact one_pos)
  have hφA0 : ∀ {φ : (ouDomain D.ha).prod (ouDomain D.ha)},
      ouRep D.ha (φ : H2Space (refA ν β)).1 0 = 1 → (φ : H2Space (refA ν β)) ≠ 0 := by
    intro φ hw h0
    rw [h0, Prod.fst_zero, CentralSp.ouRep_zero D.ha le_rfl] at hw
    exact zero_ne_one hw
  refine ⟨hne, ?_, ?_⟩
  · obtain ⟨c, r, r0, r1, r2, r3, -⟩ := hr (lamS β) (Or.inl rfl)
    obtain ⟨ψS, u1, u2, -, -, -⟩ := FimiSpec.exists_row_of_rank_one D.hres D.hres_open D.hres_diff
      D.hres_cpt r0 r1 r2 r3 (hφS0 s2) s1
    obtain ⟨c', r', r0', r1', r2', r3', -⟩ := hr (lamA β) (Or.inr rfl)
    obtain ⟨ψA, u1', u2', -, -, -⟩ := FimiSpec.exists_row_of_rank_one D.hres D.hres_open D.hres_diff
      D.hres_cpt r0' r1' r2' r3' (hφA0 t2) t1
    exact ⟨φS₀, φA₀, ψS, ψA, s1, t1, s2, t2, u2, u2', u1, u1'⟩
  intro φS φA ψS ψA H
  have rS : ∀ (c : ℂ) (r : ℝ), 0 < r → sphere c r ⊆ nonEig D.linOp → dist (lamS β : ℂ) c < r →
      Module.finrank ℂ (LinearMap.range (rieszP D.res c r :
        H2Space (refA ν β) →ₗ[ℂ] H2Space (refA ν β))) = 1 →
      ∀ g, rieszP D.res c r g = ψS g • (φS : H2Space (refA ν β)) := by
    intro c r r0 r1 r2 r3 g
    obtain ⟨ψ, -, -, u3, -, u5⟩ := FimiSpec.exists_row_of_rank_one D.hres D.hres_open D.hres_diff
      D.hres_cpt r0 r1 r2 r3 (hφS0 H.normS) H.eigS
    rw [u5 ψS H.SS H.rowS]; exact u3 g
  have rA : ∀ (c : ℂ) (r : ℝ), 0 < r → sphere c r ⊆ nonEig D.linOp → dist (lamA β : ℂ) c < r →
      Module.finrank ℂ (LinearMap.range (rieszP D.res c r :
        H2Space (refA ν β) →ₗ[ℂ] H2Space (refA ν β))) = 1 →
      ∀ g, rieszP D.res c r g = ψA g • (φA : H2Space (refA ν β)) := by
    intro c r r0 r1 r2 r3 g
    obtain ⟨ψ, -, -, u3, -, u5⟩ := FimiSpec.exists_row_of_rank_one D.hres D.hres_open D.hres_diff
      D.hres_cpt r0 r1 r2 r3 (hφA0 H.normA) H.eigA
    rw [u5 ψA H.AA H.rowA]; exact u3 g
  -- the row norms
  have hCa : 0 ≤ C₁ * refA ν β ^ n := by positivity
  have nS : ‖ψS‖ ≤ 24 * C₁ * refA ν β ^ (n + 1) := by
    obtain ⟨c, r, r0, r1, r2, r3, r4⟩ := hr (lamS β) (Or.inl rfl)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
    have e := congrArg norm (rS c r r0 r1 r2 r3 g)
    rw [norm_smul, H.normS, mul_one] at e
    rw [← e]
    refine ((rieszP D.res c r).le_opNorm g).trans (mul_le_mul_of_nonneg_right (r4.trans ?_)
      (norm_nonneg _))
    rw [pow_succ]
    have : C₁ * refA ν β ^ n * 1 ≤ C₁ * refA ν β ^ n * (24 * refA ν β) :=
      mul_le_mul_of_nonneg_left (by linarith) hCa
    linarith
  have nA : ‖ψA‖ ≤ 24 * C₁ * refA ν β ^ (n + 1) := by
    obtain ⟨c, r, r0, r1, r2, r3, r4⟩ := hr (lamA β) (Or.inr rfl)
    have hlow := h2 β b2 D φA H.eigA H.normA
    rw [div_le_iff₀ (by positivity)] at hlow
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
    have e := congrArg norm (rA c r r0 r1 r2 r3 g)
    rw [norm_smul] at e
    have e2 : ‖ψA g‖ * ‖(φA : H2Space (refA ν β))‖ ≤ C₁ * refA ν β ^ n * ‖g‖ := by
      rw [← e]
      exact ((rieszP D.res c r).le_opNorm g).trans (mul_le_mul_of_nonneg_right r4 (norm_nonneg _))
    calc ‖ψA g‖ = ‖ψA g‖ * 1 := (mul_one _).symm
      _ ≤ ‖ψA g‖ * (‖(φA : H2Space (refA ν β))‖ * (24 * refA ν β)) :=
          mul_le_mul_of_nonneg_left hlow (norm_nonneg _)
      _ = (‖ψA g‖ * ‖(φA : H2Space (refA ν β))‖) * (24 * refA ν β) := by ring
      _ ≤ (C₁ * refA ν β ^ n * ‖g‖) * (24 * refA ν β) :=
          mul_le_mul_of_nonneg_right e2 (by positivity)
      _ = 24 * C₁ * refA ν β ^ (n + 1) * ‖g‖ := by rw [pow_succ]; ring
  -- the pairing with the scaling column
  obtain ⟨hdom, hLF⟩ := h3 β b3 ν hνI D
  obtain ⟨-, hF0⟩ := h4 β b4 ν hνI _ rfl
  have pair : ∀ (ψ : H2Space (refA ν β) →L[ℂ] ℂ) (l : ℝ), |l| ≤ refA ν β / 32 →
      (∀ u : (ouDomain D.ha).prod (ouDomain D.ha),
        ψ (D.linOp u) = (l : ℂ) * ψ (u : H2Space (refA ν β))) →
      ‖ψ‖ ≤ 24 * C₁ * refA ν β ^ (n + 1) →
      ‖ψ (refColAt ν β (refA ν β))‖ ≤
        24 * C₁ * (2 * C₂) * refA ν β ^ (n + 1) * (refMu ν β * Dyn.refP ν β) := by
    intro ψ l hl hrow hn
    have e := hrow ⟨refColAt ν β (refA ν β), hdom⟩
    rw [hLF, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at e
    have e2 : ((l : ℂ) - ((2 * refA ν β : ℝ) : ℂ)) * ψ (refColAt ν β (refA ν β)) =
        ((2 * refMu ν β : ℝ) : ℂ) * ψ (FimiTwo.refF0At ν β (refA ν β)) := by
      linear_combination -e
    have e3 := congrArg norm e2
    rw [norm_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 2 * refMu ν β)] at e3
    have e4 : refA ν β ≤ |l - 2 * refA ν β| := by
      rw [abs_sub_comm]
      have := le_abs_self (2 * refA ν β - l)
      have := (abs_le.mp hl).2
      linarith
    have e5 : ‖ψ (FimiTwo.refF0At ν β (refA ν β))‖ ≤
        24 * C₁ * refA ν β ^ (n + 1) * (C₂ * refA ν β * Dyn.refP ν β) :=
      (ψ.le_opNorm _).trans (mul_le_mul hn hF0 (norm_nonneg _) (by positivity))
    have e6 := mul_le_mul_of_nonneg_right e4 (norm_nonneg (ψ (refColAt ν β (refA ν β))))
    have e7 : 2 * refMu ν β * ‖ψ (FimiTwo.refF0At ν β (refA ν β))‖ ≤
        refA ν β * (24 * C₁ * (2 * C₂) * refA ν β ^ (n + 1) * (refMu ν β * Dyn.refP ν β)) := by
      have := mul_le_mul_of_nonneg_left e5 (by linarith : 0 ≤ 2 * refMu ν β)
      refine this.trans (le_of_eq (by ring))
    exact le_of_mul_le_mul_left (e6.trans (e3.le.trans e7)) ha0
  have hup : ∀ {t : ℝ}, t ≤ 24 * C₁ * refA ν β ^ (n + 1) →
      t ≤ 24 * C₁ * (2 * C₂) * refA ν β ^ (n + 1) := by
    intro t ht
    refine ht.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  exact ⟨rS, rA, hup nS, hup nA, pair ψS _ hSa H.rowS nS,
    pair ψA _ (by rw [abs_of_pos hA0]; exact hAa) H.rowA nA⟩

end ThermoBlowup.CentralCol
