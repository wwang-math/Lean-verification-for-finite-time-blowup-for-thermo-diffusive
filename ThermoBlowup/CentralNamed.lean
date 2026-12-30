/-
Copyright (c) 2026. All rights reserved.

# The central eigenvalues of the constructed family and the scale of their columns

* `CentralEigenvalues`, **`central_eigenvalues_family`**: `λ_s(β) < 0 < λ_amp(β)`, the only
  eigenvalues with `|Re z| ≤ a/32`, each isolated by a circle whose Riesz projection has rank one and
  polynomial norm (Theorem `frozenallv4:five`);
* `direct_scale_near`: every scale of `DirectHyp` is `P_b(1 + o(1))`;
* `cut_compare`: comparison of the logarithmic cuts at two close scales.
-/
import ThermoBlowup.FramePinned
import ThermoBlowup.CentralSp8
import ThermoBlowup.UC8Scale

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.CentralCol

open ThermoBlowup.FastCol ThermoBlowup.Dyn ThermoBlowup.FimiSpec ThermoBlowup.BurnRows
open ThermoBlowup.SemigroupReal ThermoBlowup.FrameCol

/-! ### The central eigenvalues -/

/-- **The central eigenvalues** `λ_s(β) < 0 < λ_amp(β)` of the constructed family (Theorem
`frozenallv4:five`): `λ_s(1 − ν)P/a⁴ → −1`, `λ_amp/μ → ν⁻¹`; for all large `β` and every realization
of `𝓛_β` they are the only eigenvalues with `|Re z| ≤ a/32`, and each is isolated by a circle whose
Riesz projection has rank one and norm at most `Ca^n`. -/
structure CentralEigenvalues (ν : ℝ) (lamS lamA : ℝ → ℝ) : Prop where
  asympS : Tendsto (fun β => lamS β * ((1 - ν) * Dyn.refP ν β / refA ν β ^ 4)) atTop (𝓝 (-1))
  asympA : Tendsto (fun β => lamA β / refMu ν β) atTop (𝓝 ν⁻¹)
  eig : ∃ (C : ℝ) (n : ℕ) (β₁ : ℝ), 1 ≤ C ∧ ∀ β ≥ β₁,
    Nonempty (ProfileCoupledData ν β (refA ν β)) ∧ lamS β < 0 ∧ 0 < lamA β ∧
      |lamS β| ≤ refA ν β / 32 ∧ lamA β ≤ refA ν β / 32 ∧
    ∀ D : ProfileCoupledData ν β (refA ν β),
      (∀ z : ℂ, |z.re| ≤ refA ν β / 32 →
        (z ∉ nonEig D.linOp ↔ z = (lamS β : ℂ) ∨ z = (lamA β : ℂ))) ∧
      ∀ l : ℝ, l = lamS β ∨ l = lamA β → ∃ (c : ℂ) (r : ℝ), 0 < r ∧ sphere c r ⊆ nonEig D.linOp ∧
        dist (l : ℂ) c < r ∧
        Module.finrank ℂ (LinearMap.range (rieszP D.res c r :
          H2Space (refA ν β) →ₗ[ℂ] H2Space (refA ν β))) = 1 ∧
        ‖rieszP D.res c r‖ ≤ C * refA ν β ^ n

set_option maxHeartbeats 1000000 in
/-- The central eigenvalues exist for every fixed `ν` with `1 < ν⁻¹ < 1 + ε_*`. -/
theorem central_eigenvalues_family :
    ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
      ν ∈ Ico (1 / 2 : ℝ) 1 ∧ ∃ lamS lamA : ℝ → ℝ, CentralEigenvalues ν lamS lamA := by
  obtain ⟨ε_star, hε, h5⟩ := SpecChain.frozenallv4_five_family canonColdFamily
  refine ⟨ε_star, hε, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨hν1, hν2, Ω₁, ρ_f, C_f, CN_f, KN, DN, β₀, hΩ₁, hρ_f, -, -, hCN, hKN, huniq, Ps, lamS, lamA,
    lam1, lam2, lamF, htS, htA, ht1, ht2, hall⟩ := h5 hL1 hL2
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  -- `Ps` is the maximum-defined scale
  have hPsmax : ∀ β ≥ β₀, Ps β = ThermoBlowup.refP canonK canonK' ν β := by
    intro β hβ
    obtain ⟨-, -, -, -, -, -, -, -, ⟨ξm, hξm, hmax, hPs⟩, -⟩ := hall β hβ
    rw [hPs]
    unfold ThermoBlowup.refP asmP
    rw [refWmax_eq hξm hmax]
  have hPspos : ∀ β ≥ β₀, 0 < Ps β := by
    intro β hβ
    obtain ⟨-, -, -, -, -, -, -, h, -⟩ := hall β hβ
    exact h
  obtain ⟨βa, hβa⟩ := refA_lt_refP
  have hrat := maxScale_ratio hνI
  have hS' : Tendsto (fun β => lamS β * ((1 - ν) * Dyn.refP ν β / refA ν β ^ 4)) atTop (𝓝 (-1)) := by
    have h1 := htS.mul (hrat.inv₀ one_ne_zero)
    rw [inv_one, mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop β₀, eventually_ge_atTop βa] with β hβ hβ'
    obtain ⟨h1, h2⟩ := hβa β hβ' ν hνI
    have hP0 : 0 < Dyn.refP ν β := by linarith
    have hPs0 := hPspos β hβ
    have ha0 : 0 < refA ν β := by linarith
    rw [← hPsmax β hβ]
    show lamS β * ((1 - ν) * Ps β / refA ν β ^ 4) * (Ps β / Dyn.refP ν β)⁻¹ = _
    field_simp
  obtain ⟨A, -, hA⟩ := pocket_cluster_geometry hν1 hν2
    (N₀ := pocketN0) (le_trans (by norm_num) four_le_pocketN0) (ρ := 1 / 32) (by norm_num)
  obtain ⟨β₂, hβ₂⟩ := family_a_mu_large canonColdFamily A (μ₀ := 1) one_pos
  refine ⟨⟨hν1, hν2⟩, lamS, lamA, hS', htA, KN * 2 ^ DN, DN, max (max β₀ βa) β₂,
    one_le_mul_of_one_le_of_one_le hKN (one_le_pow₀ (by norm_num)), fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hb0, hba⟩, hb2⟩ := hβ
  obtain ⟨ha, P, R, hPE, hPμ, hPF, HR, hPs0, -, o1, o2, o3, o4, o5, hex, s1, d1, -, r1, s2, d2, -,
    r2, s3, d3, -, r3, -, -, -, -, -, -, -, -, hnorm, -⟩ := hall β hb0
  obtain ⟨ha5, haP⟩ := hβa β hba ν hνI
  obtain ⟨hAa, -, -⟩ := hβ₂ β hb2 ν hνI
  obtain ⟨g1, g2, -⟩ := hA _ hAa
  -- a realization
  obtain ⟨R', HR', hRd', hU', hcpt'⟩ := coupled_resolvent ha hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0)
  obtain ⟨D₀, hD₀⟩ : ∃ D₀ : ProfileCoupledData ν β (refA ν β),
      D₀.linOp = coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0) :=
    ⟨⟨⟨rfl, ha, hν1, hν2.le, P, hPE, funext hPF, hPμ⟩, ⟨R', HR', hRd', hU', hcpt'⟩⟩, rfl⟩
  have hdr : ∀ x y : ℝ, dist (x : ℂ) (y : ℂ) = |x - y| := fun x y => by
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hS32 : |lamS β| ≤ refA ν β / 32 := by
    have h1 : ‖(lamS β : ℂ)‖ ≤ dist (lamS β : ℂ) (pocketZ0 (refA ν β) ν) +
        ‖pocketZ0 (refA ν β) ν‖ := by
      rw [dist_eq_norm]
      calc ‖(lamS β : ℂ)‖ = ‖((lamS β : ℂ) - pocketZ0 (refA ν β) ν) + pocketZ0 (refA ν β) ν‖ := by
            rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    have h2 : dist (lamS β : ℂ) (pocketZ0 (refA ν β) ν) < 1 / 4 * ‖pocketZ0 (refA ν β) ν‖ := d1
    have h3 : 5 / 4 * ‖pocketZ0 (refA ν β) ν‖ < 1 / 32 * refA ν β := g1
    linarith
  have hA32 : lamA β ≤ refA ν β / 32 := by
    have h1 : |lamA β| < 2 * refA ν β * pocketN0 / kumG (refA ν β / 2) := d2
    have h2 : 2 * refA ν β * pocketN0 / kumG (refA ν β / 2) < 1 / 32 * refA ν β := g2
    linarith [le_abs_self (lamA β)]
  have h1a : |lam1 β - refA ν β| < refA ν β / 8 := by rw [← hdr]; exact d3
  have h1a' := abs_lt.mp h1a
  have ha0 : 0 < refA ν β := by linarith
  refine ⟨⟨D₀⟩, o1, o2, hS32, hA32, fun D => ?_⟩
  have hL : D.linOp = coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0) :=
    (linOp_eq D D₀).trans hD₀
  have HR2 : IsResolventOn D.linOp (nonEig D.linOp) R := by rw [hL]; exact HR
  have hcong : ∀ (c : ℂ) (r : ℝ), 0 ≤ r → sphere c r ⊆ nonEig D.linOp →
      rieszP R c r = rieszP D.res c r := fun c r hr hS =>
    rieszP_congr hr fun z hz => resolvent_eq_of_isResolventOn HR2 D.hres (hS hz) (hS hz)
  have hex' : ∀ z : ℂ, -(refA ν β / 32) ≤ z.re →
      (z ∉ nonEig D.linOp ↔ z = (lamS β : ℂ) ∨ z = (lamA β : ℂ) ∨ z = (lam1 β : ℂ) ∨
        z = (lam2 β : ℂ) ∨ z = (lamF β : ℂ)) := by rw [hL]; exact hex
  have hKNa : KN * (refA ν β + 1) ^ DN ≤ KN * 2 ^ DN * refA ν β ^ DN := by
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _) (by linarith)
  have hnorm' : ‖rieszP R (pocketZ0 (refA ν β) ν) (1 / 4 * ‖pocketZ0 (refA ν β) ν‖)‖ +
      ‖rieszP R 0 (2 * refA ν β * pocketN0 / kumG (refA ν β / 2))‖ +
      ‖rieszP R (refA ν β : ℂ) (refA ν β / 8)‖ +
      ‖rieszP R (2 * (refA ν β : ℂ)) (refA ν β / 8)‖ ≤ KN * (refA ν β + 1) ^ DN := hnorm
  have n1 := norm_nonneg (rieszP R (pocketZ0 (refA ν β) ν) (1 / 4 * ‖pocketZ0 (refA ν β) ν‖))
  have n2 := norm_nonneg (rieszP R 0 (2 * refA ν β * pocketN0 / kumG (refA ν β / 2)))
  have n3 := norm_nonneg (rieszP R (refA ν β : ℂ) (refA ν β / 8))
  have n4 := norm_nonneg (rieszP R (2 * (refA ν β : ℂ)) (refA ν β / 8))
  have n5 : ‖rieszP R (pocketZ0 (refA ν β) ν) (1 / 4 * ‖pocketZ0 (refA ν β) ν‖)‖ ≤
      KN * 2 ^ DN * refA ν β ^ DN := by linarith
  have n6 : ‖rieszP R 0 (2 * refA ν β * pocketN0 / kumG (refA ν β / 2))‖ ≤
      KN * 2 ^ DN * refA ν β ^ DN := by linarith
  constructor
  · intro z hz
    have hzre := abs_le.mp hz
    refine (hex' z hzre.1).trans ⟨?_, ?_⟩
    · rintro (h | h | h | h | h)
      · exact Or.inl h
      · exact Or.inr h
      · exfalso; rw [h, Complex.ofReal_re] at hzre; linarith [hzre.2]
      · exfalso; rw [h, Complex.ofReal_re] at hzre; linarith [hzre.2]
      · exfalso; rw [h, Complex.ofReal_re] at hzre; linarith [hzre.2]
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  · have a1 : 0 < 1 / 4 * ‖pocketZ0 (refA ν β) ν‖ := lt_of_le_of_lt dist_nonneg d1
    have a2 : 0 < 2 * refA ν β * pocketN0 / kumG (refA ν β / 2) := lt_of_le_of_lt (abs_nonneg _) d2
    have s1' : sphere (pocketZ0 (refA ν β) ν) (1 / 4 * ‖pocketZ0 (refA ν β) ν‖) ⊆ nonEig D.linOp := by
      rw [hL]; exact s1
    have s2' : sphere (0 : ℂ) (2 * refA ν β * pocketN0 / kumG (refA ν β / 2)) ⊆ nonEig D.linOp := by
      rw [hL]; exact s2
    rintro l (rfl | rfl)
    · refine ⟨_, _, a1, s1', d1, ?_, ?_⟩
      · rw [← hcong _ _ a1.le s1']; exact r1
      · rw [← hcong _ _ a1.le s1']; exact n5
    · refine ⟨_, _, a2, s2', ?_, ?_, ?_⟩
      · rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact d2
      · rw [← hcong _ _ a2.le s2']; exact r2
      · rw [← hcong _ _ a2.le s2']; exact n6

/-! ### The scale of the direct hypotheses -/

set_option maxHeartbeats 1000000 in
/-- **Every scale of `DirectHyp` is close to `P_b`**: `|P_s/P_b − 1| ≤ ε` for all large `β`. -/
lemma direct_scale_near {Cq ε : ℝ} (hCq : 0 ≤ Cq) (hε : 0 < ε) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν, 1 / 2 ≤ ν → ν < 1 → ∀ Ps : ℝ,
      DirectHyp (refA ν β) ν (refMu ν β) Ps innerC0 Cq
        (profE canonK canonK' β ν (mZero canonK canonK' β ν))
        (fun x => profE canonK canonK' β ν (mZero canonK canonK' β ν) x *
          asmF canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0))
        (asmF canonK canonK' β ν (mZero canonK canonK' β ν))
        (asmF' canonK canonK' β ν (mZero canonK canonK' β ν)) →
      |Ps / Dyn.refP ν β - 1| ≤ ε := by
  obtain ⟨C₂, hC₂, βD, hD⟩ := directHyp_family_max canonColdFamily
  obtain ⟨βN, hN⟩ := maxScale_near (ε := min (ε / 2) (1 / 2)) (lt_min (by positivity) (by norm_num))
  obtain ⟨P₁, -, hP₁⟩ := exists_log_pow_le (18 * (Cq + C₂) * 3 ^ 6 / ε) 6
  obtain ⟨βC, hC⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨βA, hA⟩ := family_a_mu_large canonColdFamily (12 * Cq * 11022480 + 1) one_pos
  refine ⟨max (max βD βN) (max (max βC βA) (max P₁ (4 * 10 ^ 5))), fun β hβ ν hν1 hν2 Ps hDir => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβD, hβN⟩, ⟨hβC, hβA⟩, hβP, hβ4⟩ := hβ
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  have F0 := hC β hβC ν hνI
  have hPβ : β ≤ Dyn.refP ν β := F0.hPβ
  have ha5 : 50000 ≤ refA ν β := F0.ha
  have ha1 : 0 < refA ν β := by linarith
  obtain ⟨hAa, -, -⟩ := hA β hβA ν hνI
  have hAa' : 12 * Cq * 11022480 + 1 ≤ refA ν β := hAa
  obtain ⟨ξm, hξm, hmax, H₂⟩ := hD β hβD ν hν1 hν2
  have hn := hN β hβN ν hνI
  have hPm : ThermoBlowup.refP canonK canonK' ν β =
      asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm := by
    unfold ThermoBlowup.refP asmP
    rw [refWmax_eq hξm hmax]
  obtain ⟨P, hP⟩ : ∃ P, P = Dyn.refP ν β := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm := ⟨_, rfl⟩
  rw [← hQ] at hPm H₂
  rw [hPm, ← hP] at hn
  rw [← hP] at hPβ ⊢
  have hP0 : 0 < P := by linarith
  have hQP : |Q - P| ≤ min (ε / 2) (1 / 2) * P := by
    have h1 : Q - P = (Q / P - 1) * P := by field_simp
    rw [h1, abs_mul, abs_of_pos hP0]
    exact mul_le_mul_of_nonneg_right hn hP0.le
  have hQP1 : |Q - P| ≤ ε / 2 * P := hQP.trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hP0.le)
  have hQP2 : |Q - P| ≤ 1 / 2 * P := hQP.trans
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hP0.le)
  have hQ1000 : 1000 ≤ Q := by linarith [(abs_le.mp hQP2).1]
  have hQe : Q = √(2 * Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) ξm) / ν) := by
    rw [hQ]; rfl
  have hPs_big := P_large hDir.ha hDir.hPa.1
  have hPs0 : 0 < Ps := by linarith
  have hsm : Cq * refA ν β ^ 6 / Ps ≤ 1 / 12 := by
    rw [div_le_iff₀ hPs0]
    have h1 : (refA ν β / 3) ^ 7 / (Nat.factorial 7 : ℕ) ≤ Real.exp (refA ν β / 3) :=
      Real.pow_div_factorial_le_exp _ (by positivity) 7
    have h2 : (refA ν β / 3) ^ 7 / (Nat.factorial 7 : ℕ) = refA ν β ^ 7 / 11022480 := by
      norm_num [Nat.factorial]; ring
    rw [h2] at h1
    have h3 : refA ν β ^ 7 / 11022480 ≤ Ps := h1.trans hDir.hPa.1
    have h4 : 12 * Cq * 11022480 * refA ν β ^ 6 ≤ refA ν β * refA ν β ^ 6 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h5 : refA ν β * refA ν β ^ 6 = refA ν β ^ 7 := by ring
    rw [div_le_iff₀ (by norm_num)] at h3
    linarith
  have hal := CentralSp.scale_align_Ps_Pan_at (a := refA ν β) (ν := ν) (μ := refMu ν β) (Ps := Ps) (Cq := Cq)
    (C_an := C₂) (ξm := ξm) (w := asmW canonK canonK' β ν (mZero canonK canonK' β ν)) hDir hCq
    hC₂.le hξm hmax (fun x hx => by unfold profE; rw [max_eq_left hx])
    (by rw [← hQe]; exact hQ1000) hsm (fun η hη => by
      rw [← hQe] at hη ⊢
      have h1 := H₂.hH2 η hη
      have hx0 : 0 ≤ 1 + (η - innerC0) / Q :=
        xi_nonneg_of_cut (P_large H₂.ha H₂.hPa.1) (by linarith)
      unfold profE at h1
      rw [max_eq_left hx0] at h1
      exact h1)
  obtain ⟨-, -, h3⟩ := hal
  rw [← hQe] at h3
  have h4 : 9 * (Cq + C₂) * refA ν β ^ 6 ≤ ε / 2 * P := by
    have h5 := hP₁ P (hβP.trans hPβ)
    rw [div_mul_eq_mul_div, div_le_iff₀ hε] at h5
    have hal : refA ν β ≤ 3 * Real.log P := by
      have h6 : refA ν β ≤ 3 * Real.log β := F0.halog
      have h7 := Real.log_le_log (by linarith : 0 < β) hPβ
      linarith
    have h6 : refA ν β ^ 6 ≤ (3 * Real.log P) ^ 6 := pow_le_pow_left₀ ha1.le hal 6
    have h7 := mul_le_mul_of_nonneg_left h6 (by linarith : 0 ≤ 18 * (Cq + C₂))
    have h8 : 18 * (Cq + C₂) * (3 * Real.log P) ^ 6 =
        18 * (Cq + C₂) * 3 ^ 6 * Real.log P ^ 6 := by ring
    linarith
  have h5 : |Ps - P| ≤ ε * P := by
    have h6 := abs_add_le (Ps - Q) (Q - P)
    rw [sub_add_sub_cancel] at h6
    linarith
  rw [div_sub_one hP0.ne', abs_div, abs_of_pos hP0, div_le_iff₀ hP0]
  exact h5

/-- Comparison of the cuts at two close scales: if `|P_s/P − 1| ≤ 1/(100(κ + 1))`, `log P ≥ 100`,
then `[x_s(−κ), x_s(κ)]` lies between the cuts `x(±(κ − 1))` and `x(±(κ + 1))`. -/
lemma cut_compare {κ P Ps : ℝ} (hκ : 2 ≤ κ) (hP : 0 < P) (hlog : 100 ≤ Real.log P)
    (h : |Ps / P - 1| ≤ 1 / (100 * (κ + 1))) :
    cutPoint (-(κ + 1)) P ≤ xof Ps innerC0 (-(κ * Real.log Ps)) ∧
      xof Ps innerC0 (-(κ * Real.log Ps)) ≤ cutPoint (-(κ - 1)) P ∧
      cutPoint (κ - 1) P ≤ xof Ps innerC0 (κ * Real.log Ps) ∧
      xof Ps innerC0 (κ * Real.log Ps) ≤ cutPoint (κ + 1) P := by
  obtain ⟨c1, c2⟩ := innerC0_bounds
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1 / (100 * (κ + 1)) := ⟨_, rfl⟩
  rw [← hδ] at h
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδκ : δ * (κ + 1) = 1 / 100 := by rw [hδ]; field_simp
  have hδ1 : δ ≤ 1 / 200 := by
    have := mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ) ≤ κ + 1) hδ0.le
    linarith
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have hr1 : (1 - δ) * P ≤ Ps := by
    have h3 : 1 - δ ≤ Ps / P := by linarith
    rwa [le_div_iff₀ hP] at h3
  have hr2 : Ps ≤ (1 + δ) * P := by
    have h3 : Ps / P ≤ 1 + δ := by linarith
    rwa [div_le_iff₀ hP] at h3
  have hPs0 : 0 < Ps := lt_of_lt_of_le (mul_pos (by linarith) hP) hr1
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log P := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = Real.log Ps := ⟨_, rfl⟩
  have hl1 : l ≤ L + δ := by
    have h3 := Real.log_le_log hPs0 hr2
    rw [Real.log_mul (by linarith) hP.ne'] at h3
    have h4 := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + δ)
    rw [hl, hL]; linarith
  have hl2 : L - 2 * δ ≤ l := by
    have h3 := Real.log_le_log (mul_pos (by linarith) hP) hr1
    rw [Real.log_mul (by linarith) hP.ne'] at h3
    have h4 := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + 2 * δ)
    have h5 : -Real.log (1 - δ) ≤ 2 * δ := by
      rw [← Real.log_inv]
      have h6 : (1 - δ)⁻¹ ≤ 1 + 2 * δ := by
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        have : δ * δ ≤ δ * (1 / 200) := mul_le_mul_of_nonneg_left hδ1 hδ0.le
        linarith
      have h7 := Real.log_le_log (inv_pos.mpr (by linarith : 0 < 1 - δ)) h6
      linarith
    rw [hl, hL]; linarith
  rw [← hL] at hlog
  have hδL : δ * κ * L ≤ 1 / 100 * L := by
    have h3 : δ * κ ≤ 1 / 100 := by linarith
    exact mul_le_mul_of_nonneg_right h3 (by linarith)
  have hδκ' : δ * κ ≤ 1 / 100 := by linarith
  have hδδ : δ * (δ * κ) ≤ 1 / 100 := by
    have := mul_le_mul hδ1 hδκ' (by positivity) (by norm_num); linarith
  have hκl1 : κ * l ≤ κ * L + 1 / 100 := by
    have := mul_le_mul_of_nonneg_left hl1 (by linarith : 0 ≤ κ)
    linarith
  have hκl2 : κ * L - 1 / 50 ≤ κ * l := by
    have := mul_le_mul_of_nonneg_left hl2 (by linarith : 0 ≤ κ)
    linarith
  have hκL : 100 ≤ κ * L := by
    have := mul_le_mul (by linarith : 1 ≤ κ) hlog (by norm_num) (by linarith); linarith
  have hδL' : δ * L ≤ 1 / 100 * L := by
    have := mul_le_mul_of_nonneg_right (by linarith : δ ≤ 1 / 100) (by linarith : 0 ≤ L)
    linarith
  -- upper and lower comparison of quotients
  have up : ∀ {s t : ℝ}, 0 ≤ s → s * (1 + 2 * δ) ≤ t → s / Ps ≤ t / P := by
    intro s t hs hst
    rw [div_le_div_iff₀ hPs0 hP]
    have h3 : s * P ≤ s * ((1 + 2 * δ) * Ps) := by
      refine mul_le_mul_of_nonneg_left ?_ hs
      have h4 := mul_le_mul_of_nonneg_left hr1 (by linarith : 0 ≤ 1 + 2 * δ)
      have h5 : δ * δ ≤ δ * (1 / 200) := mul_le_mul_of_nonneg_left hδ1 hδ0.le
      have h6 : 1 * P ≤ (1 + 2 * δ) * (1 - δ) * P :=
        mul_le_mul_of_nonneg_right (by linarith) hP.le
      linarith
    have h4 := mul_le_mul_of_nonneg_right hst hPs0.le
    linarith
  have dn : ∀ {s t : ℝ}, 0 ≤ s → s * (1 + δ) ≤ t → s / P ≤ t / Ps := by
    intro s t hs hst
    rw [div_le_div_iff₀ hP hPs0]
    have h3 := mul_le_mul_of_nonneg_left hr2 hs
    have h4 := mul_le_mul_of_nonneg_right hst hP.le
    linarith
  unfold cutPoint xof
  rw [← hL, ← hl]
  have e1 : ∀ s : ℝ, 1 + (-(κ * l) - innerC0) / s = 1 - (κ * l + innerC0) / s := fun s => by ring
  have e2 : ∀ (k s : ℝ), 1 + (-k * L - innerC0) / s = 1 - (k * L + innerC0) / s := fun k s => by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1, e2]
    have := up (s := κ * l + innerC0) (t := (κ + 1) * L + innerC0) (by linarith) (by
      have h3 : 0 ≤ κ * l + innerC0 := by linarith
      have h4 : κ * l + innerC0 ≤ κ * L + 3 := by linarith
      have h5 := mul_le_mul_of_nonneg_right h4 (by linarith : 0 ≤ 2 * δ)
      linarith)
    linarith
  · rw [e1, e2]
    have := dn (s := (κ - 1) * L + innerC0) (t := κ * l + innerC0) (by
      have : 1 * 100 ≤ (κ - 1) * L := mul_le_mul (by linarith) hlog (by norm_num) (by linarith)
      linarith) (by
      have h4 : innerC0 * δ ≤ 3 * δ := mul_le_mul_of_nonneg_right (by linarith) hδ0.le
      have h5 : 0 ≤ δ * L := by positivity
      linarith)
    linarith
  · have := dn (s := (κ - 1) * L - innerC0) (t := κ * l - innerC0) (by
      have : 1 * 100 ≤ (κ - 1) * L := mul_le_mul (by linarith) hlog (by norm_num) (by linarith)
      linarith) (by
      have h4 : -(innerC0 * δ) ≤ 3 * δ := by
        have := mul_le_mul_of_nonneg_right (by linarith : -innerC0 ≤ 3) hδ0.le
        linarith
      have h5 : 0 ≤ δ * L := by positivity
      linarith)
    linarith
  · have := up (s := κ * l - innerC0) (t := (κ + 1) * L - innerC0) (by linarith) (by
      have h4 : κ * l - innerC0 ≤ κ * L + 3 := by linarith
      have h5 := mul_le_mul_of_nonneg_right h4 (by linarith : 0 ≤ 2 * δ)
      linarith)
    linarith

end ThermoBlowup.CentralCol
