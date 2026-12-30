/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track K (Part 8a): K3 Direct Consumers (S5 `fimiv7:reduced` & S6 `fimiv7:identification`)

Re-proves the repaired `IsPrepFinite`-guarded versions of:
1. `fimiv7_reduced_final_of` and `fimiv7_reduced_final` (valid on all of `canonEpsStar`),
2. `fimiv7_identification_and_pointwise_final_of`, `fimiv7_identification_full_final_of`,
   `fimiv7_identification_final_of`, and their `Φ.PF` specializations
   `fimiv7_identification_full_final` and `fimiv7_identification_final` (from `KernelWindow wPin ε`).
-/
import ThermoBlowup.FinStmt1
import ThermoBlowup.DynVIIA3
import ThermoBlowup.FinK5

open Real Set Filter Topology MeasureTheory Metric Complex
open scoped Real
open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.VIIA ThermoBlowup.Dyn.Final

namespace ThermoBlowup.Dyn.Final.K

set_option maxHeartbeats 2400000 in
private lemma reduced_core_final_of {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D) (C : CutsData)
    {ε Ω₁ : ℝ} {N₀ : PosPoly} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4) (_hΩ₁ : 0 < Ω₁)
    (hΩP2_ge : 3 * a ≤ Ω₁ * (refP ν β) ^ 2)
    (hlamw : -(a / 64) ≤ S.eig .weak)
    (hlama : |S.eig .amp| ≤ a / 64)
    (hlam1_lo : (9 / 10 : ℝ) * a ≤ S.eig .frame1)
    (hlam1_hi : S.eig .frame1 ≤ (11 / 10 : ℝ) * a)
    (hlam2_lo : (18 / 10 : ℝ) * a ≤ S.eig .frame2)
    (hlam2_hi : S.eig .frame2 ≤ (22 / 10 : ℝ) * a)
    (hlamf_lo : Ω₁ * (refP ν β) ^ 2 ≤ S.eig .fast)
    (j : ModeIdx) (hj : j ∈ ({ModeIdx.frame1, ModeIdx.frame2} : Finset ModeIdx))
    (hS_r : sphere (S.eig j : ℂ) (ε * a) ⊆ nonEig D.linOp)
    (hbd_r : ∀ ζ ∈ sphere (S.eig j : ℂ) (ε * a),
      ‖D.res ζ‖ ≤ N₀.eval a ∧
      ∀ (g : H2Space a) (gu gv : ℝ → ℝ),
        Measurable gu → Measurable gv →
        IsPrepFinite (refP ν β) C.Jsp C.Kout gu gv →
        (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gu x : ℂ)) →
        (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gv x : ℂ)) →
        R10.y0Norm D.ha D.prof (refP ν β) C.M
            (R10.pinProj D.ha wPin (refP ν β) (profW' ν β) (refColAt ν β a) (D.res ζ g)) +
          ‖R10.pinX D.ha wPin (refP ν β) (profW' ν β) (D.res ζ g)‖ ≤
          N₀.eval a * (refP ν β)⁻¹ * prepFnNorm a (refP ν β) C.H C.Jsp C.Kout gu gv) :
    let P := refP ν β
    let N : PosPoly := (PosPoly.linear 6 (4 * ε) (by norm_num) (by positivity)).mul N₀
    let Pij := rieszP D.res (S.eig j : ℂ) (S.rad j)
    let Qj := ContinuousLinearMap.id ℂ (H2Space a) - Pij
    ‖S.reducedRes j‖ ≤ N.eval a ∧
    (∀ (g : H2Space a) (gu gv : ℝ → ℝ),
      Measurable gu → Measurable gv →
      IsPrepFinite P C.Jsp C.Kout gu gv →
      (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gu x : ℂ)) →
      (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gv x : ℂ)) →
      let ng := prepFnNorm a P C.H C.Jsp C.Kout gu gv
      R10.y0Norm D.ha D.prof P C.M
          (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (S.reducedRes j g)) +
        ‖R10.pinX D.ha wPin P (profW' ν β) (S.reducedRes j g)‖ ≤ N.eval a * P⁻¹ * ng ∧
      R10.y0Norm D.ha D.prof P C.M
          (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (Pij g)) +
        ‖R10.pinX D.ha wPin P (profW' ν β) (Pij g)‖ ≤ N.eval a * P⁻¹ * ng) ∧
    ∀ (z : ℂ), ‖z - (S.eig j : ℂ)‖ ≤ ε * a / 2 →
      z ∈ nonEig D.linOp →
      let Rred := D.res z * Qj
      ‖Rred‖ ≤ N.eval a ∧
      ∀ (g : H2Space a) (gu gv : ℝ → ℝ),
        Measurable gu → Measurable gv →
        IsPrepFinite (refP ν β) C.Jsp C.Kout gu gv →
        (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gu x : ℂ)) →
        (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gv x : ℂ)) →
        let ng := prepFnNorm a P C.H C.Jsp C.Kout gu gv
        R10.y0Norm D.ha D.prof P C.M
            (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (Rred g)) +
          ‖R10.pinX D.ha wPin P (profW' ν β) (Rred g)‖ ≤ N.eval a * P⁻¹ * ng := by
  dsimp only
  set P := refP ν β
  set N : PosPoly := (PosPoly.linear 6 (4 * ε) (by norm_num) (by positivity)).mul N₀
  have ha_pos : 0 < a := D.ha
  have hP_pos : 0 < P := S.hP_pos
  set lam : ℂ := (S.eig j : ℂ)
  set r : ℝ := ε * a
  have hr_pos : 0 < r := mul_pos hε_pos ha_pos
  have hN₀_pos : 0 < N₀.eval a := N₀.eval_pos ha_pos.le
  have hRc_r : ContinuousOn D.res (sphere lam r) := D.hres_diff.continuousOn.mono hS_r
  -- Punctured closed disc `closedBall lam (max r (S.rad j)) \ {lam} ⊆ nonEig D.linOp`
  have hlamj_bounds : (9 / 10 : ℝ) * a ≤ S.eig j ∧ S.eig j ≤ (22 / 10 : ℝ) * a := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact ⟨hlam1_lo, by linarith⟩
    · exact ⟨by linarith, hlam2_hi⟩
  have hrad_lt_sep : ∀ k : ModeIdx, k ≠ j → S.rad j < |S.eig j - S.eig k| := fun k hk => by
    have := S.hdisj j k hk.symm
    linarith [S.hrad_pos k]
  have hdisc_neig : ∀ R : ℝ,
      (∀ k : ModeIdx, k ≠ j → R < |S.eig j - S.eig k|) →
      R < S.eig j + a / 32 →
      closedBall lam R \ {lam} ⊆ nonEig D.linOp := by
    intro R hRsep hRre z hz u hu
    by_contra hu0
    have hz_cb : z ∈ closedBall lam R := hz.1
    have hz_ne : z ≠ lam := hz.2
    have hre : -(a / 32) ≤ z.re := by
      rw [mem_closedBall, dist_eq_norm] at hz_cb
      have h1 : |z.re - S.eig j| ≤ R := by
        have := Complex.abs_re_le_norm (z - lam)
        simpa only [lam, Complex.sub_re, Complex.ofReal_re] using this.trans hz_cb
      linarith [(abs_le.mp h1).1]
    obtain ⟨k, rfl⟩ := S.hspec_only u z hu0 hu hre
    have hkj : k ≠ j := fun h => hz_ne (by subst h; rfl)
    have h1 := hRsep k hkj
    rw [mem_closedBall, dist_eq_norm, show (S.eig k : ℂ) - lam = ((S.eig k - S.eig j : ℝ) : ℂ) by
      dsimp only [lam]; push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at hz_cb
    linarith
  have hr_sep : ∀ k : ModeIdx, k ≠ j → r < |S.eig j - S.eig k| := by
    intro k hkj
    have hr_le : r ≤ a / 4 := by dsimp only [r]; nlinarith
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    cases k with
    | weak =>
      have h1 : S.eig .weak < 0 := S.heig_weak_neg
      rw [abs_of_pos (by linarith)]; linarith
    | amp =>
      have h1 : S.eig .amp ≤ a / 64 := (abs_le.mp hlama).2
      rw [abs_of_pos (by linarith)]; linarith
    | frame1 =>
      rcases hj with rfl | rfl
      · exact absurd rfl hkj
      · rw [abs_of_pos (by linarith)]; linarith
    | frame2 =>
      rcases hj with rfl | rfl
      · rw [abs_of_neg (by linarith)]; linarith
      · exact absurd rfl hkj
    | fast =>
      rw [abs_of_neg (by linarith)]; linarith
  have hr_re : r < S.eig j + a / 32 := by dsimp only [r]; nlinarith
  have hrad_re : S.rad j < S.eig j + a / 32 := by
    have h1 := hrad_lt_sep .weak (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> decide)
    rw [abs_of_pos (by linarith [S.heig_weak_neg])] at h1
    linarith
  have hmax_disc : closedBall lam (max r (S.rad j)) \ {lam} ⊆ nonEig D.linOp :=
    hdisc_neig (max r (S.rad j))
      (fun k hk => max_lt (hr_sep k hk) (hrad_lt_sep k hk))
      (max_lt hr_re hrad_re)
  -- Annulus invariance: `Pij` and `S.reducedRes j` agree on `C(lam, r)` and `C(lam, S.rad j)`!
  have hPij_eq : rieszP D.res lam (S.rad j) = rieszP D.res lam r := by
    unfold rieszP; congr 1
    rcases le_total r (S.rad j) with hle | hle
    · refine cInt_annulus hr_pos hle D.hres_open ?_ D.hres_diff (differentiableOn_const (1 : ℂ))
      intro z hz
      refine hmax_disc ⟨closedBall_subset_closedBall (le_max_right _ _) hz.1, ?_⟩
      intro hzl; rw [hzl] at hz; exact hz.2 (mem_ball_self hr_pos)
    · refine (cInt_annulus (S.hrad_pos j) hle D.hres_open ?_ D.hres_diff (differentiableOn_const (1 : ℂ))).symm
      intro z hz
      refine hmax_disc ⟨closedBall_subset_closedBall (le_max_left _ _) hz.1, ?_⟩
      intro hzl; rw [hzl] at hz; exact hz.2 (mem_ball_self (S.hrad_pos j))
  have hRed_eq : S.reducedRes j =
      (2 * Real.pi * Complex.I)⁻¹ • cInt D.res (fun ζ => (ζ - lam)⁻¹) lam r := by
    unfold FiveModeData.reducedRes; congr 1
    have hdiff_inv : DifferentiableOn ℂ (fun ζ => (ζ - lam)⁻¹) (nonEig D.linOp) := by
      refine (differentiableOn_id.sub (differentiableOn_const lam)).inv fun ζ hζ => ?_
      intro h0
      have hzl : ζ = lam := sub_eq_zero.mp h0
      rw [hzl] at hζ
      exact fiveMode_phi_ne_zero S j (hζ (S.phi j) (S.hphi_eig j))
    rcases le_total r (S.rad j) with hle | hle
    · refine cInt_annulus hr_pos hle D.hres_open ?_ D.hres_diff hdiff_inv
      intro z hz
      refine hmax_disc ⟨closedBall_subset_closedBall (le_max_right _ _) hz.1, ?_⟩
      intro hzl; rw [hzl] at hz; exact hz.2 (mem_ball_self hr_pos)
    · refine (cInt_annulus (S.hrad_pos j) hle D.hres_open ?_ D.hres_diff hdiff_inv).symm
      intro z hz
      refine hmax_disc ⟨closedBall_subset_closedBall (le_max_left _ _) hz.1, ?_⟩
      intro hzl; rw [hzl] at hz; exact hz.2 (mem_ball_self (S.hrad_pos j))
  -- Universal contour representation for `z ∈ closedBall lam (r / 2) ∩ nonEig D.linOp`:
  -- `D.res z * (1 - Pij) = (2πi)⁻¹ • cInt D.res (fun ζ => (ζ - z)⁻¹) lam r`!
  have hRred_contour : ∀ z : ℂ, ‖z - lam‖ ≤ r / 2 → z ∈ nonEig D.linOp →
      D.res z * (ContinuousLinearMap.id ℂ (H2Space a) - rieszP D.res lam (S.rad j)) =
        (2 * Real.pi * Complex.I)⁻¹ • cInt D.res (fun ζ => (ζ - z)⁻¹) lam r := by
    intro z hz_le hz_neig
    have hz_in : dist z lam < r := by rw [dist_eq_norm]; linarith
    have hζ_ne : ∀ ζ ∈ sphere lam r, ζ - z ≠ 0 := fun ζ hζ => by
      have h1 : ‖ζ - lam‖ = r := mem_sphere_iff_norm.mp hζ
      have h2 : r / 2 ≤ ‖ζ - z‖ := by
        have := norm_sub_norm_le (ζ - lam) (z - lam)
        rw [sub_sub_sub_cancel_right] at this
        linarith
      exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) h2)
    have hinv_c : ContinuousOn (fun ζ : ℂ => (ζ - z)⁻¹) (sphere lam r) :=
      (continuousOn_id.sub continuousOn_const).inv₀ hζ_ne
    -- Resolvent identity: `(ζ - z)⁻¹ • D.res ζ = (ζ - z)⁻¹ • D.res z - D.res ζ * D.res z`
    have hpt : ∀ ζ ∈ sphere lam r,
        (ζ - z)⁻¹ • D.res ζ = (ζ - z)⁻¹ • D.res z - D.res ζ * D.res z := by
      intro ζ hζ
      have hid := D.hres.identity (hS_r hζ) hz_neig
      -- `D.res ζ - D.res z = (z - ζ) • (D.res ζ * D.res z)`
      have h1 : (ζ - z) • (D.res ζ * D.res z) = D.res z - D.res ζ := by
        have hneg : (ζ - z) • (D.res ζ * D.res z) = -((z - ζ) • (D.res ζ * D.res z)) := by
          rw [show ζ - z = -(z - ζ) by ring]; exact neg_smul (z - ζ) (D.res ζ * D.res z)
        rw [hneg, ← hid, neg_sub]
      have h2 := congrArg (fun A : H2Space a →L[ℂ] H2Space a => (ζ - z)⁻¹ • A) h1
      rw [smul_smul, inv_mul_cancel₀ (hζ_ne ζ hζ), one_smul, smul_sub] at h2
      exact eq_sub_of_add_eq (by rw [h2]; abel)
    have hi1 : CircleIntegrable (fun ζ => (ζ - z)⁻¹ • D.res z) lam r :=
      (hinv_c.smul continuousOn_const).circleIntegrable hr_pos.le
    have hi2 : CircleIntegrable (fun ζ => D.res ζ * D.res z) lam r :=
      ((ContinuousLinearMap.mul ℂ (H2Space a →L[ℂ] H2Space a)).flip (D.res z)).continuous.comp_continuousOn hRc_r
        |>.circleIntegrable hr_pos.le
    have hcint : cInt D.res (fun ζ => (ζ - z)⁻¹) lam r =
        (2 * Real.pi * Complex.I) • D.res z - cInt D.res (fun _ => 1) lam r * D.res z := by
      unfold cInt
      rw [circleIntegral.integral_congr hr_pos.le hpt, circleIntegral.integral_sub hi1 hi2,
        circleIntegral.integral_smul_const, circleIntegral_sub_inv_in hz_in]
      congr 1
      have hiR : CircleIntegrable (fun ζ => (1 : ℂ) • D.res ζ) lam r :=
        cInt_integrable hr_pos.le hRc_r continuousOn_const
      have hcomm := clm_circleIntegral
        ((ContinuousLinearMap.mul ℂ (H2Space a →L[ℂ] H2Space a)).flip (D.res z)) hiR
      simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', one_smul] at hcomm
      simpa only [one_smul] using hcomm
    rw [hcint, smul_sub, smul_smul, inv_mul_cancel₀ two_pi_I_ne, one_smul, hPij_eq,
      mul_sub, ← smul_mul_assoc]
    have hmul_id : D.res z * ContinuousLinearMap.id ℂ (H2Space a) = D.res z := rfl
    rw [hmul_id]
    show D.res z - D.res z * rieszP D.res lam r = D.res z - rieszP D.res lam r * D.res z
    rw [rieszP_comm D.hres hr_pos.le hS_r hRc_r hz_neig]
  -- Helper: bound `y0Norm (Q_p U) + ‖pinX U‖` for ANY Cauchy integral `U = (2πi)⁻¹ • cInt D.res (fun ζ => (ζ - z)⁻¹) lam r g`
  -- with `‖z - lam‖ ≤ r / 2`!
  let QpCLM : H2Space a →L[ℂ] H2Space a :=
    ContinuousLinearMap.id ℂ (H2Space a) - S.ellCLM.smulRight (refColAt ν β a)
  have hQp_eq : ∀ U : H2Space a, U.2 ∈ formDomain D.ha →
      R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) U = QpCLM U := fun U hU2 => by
    unfold R10.pinProj
    rw [R10.pinX_eq_pinCLM S.hP_pos S.hwPin.1.continuous S.hwPin.2.1 hU2]
    rfl
  have hQp_form : ∀ U : H2Space a, U ∈ (ouDomain D.ha).prod (ouDomain D.ha) →
      QpCLM U ∈ (ouDomain D.ha).prod (ouDomain D.ha) := fun U hU =>
    Submodule.sub_mem _ hU (Submodule.smul_mem _ _ S.hFa_dom)
  -- Uniform `formNormSq` bound for `QpCLM (D.res ζ g)` on `sphere lam r`
  have hform_Qp : ∀ g : H2Space a, ∃ MD1 MD2 : ℝ, 0 ≤ MD1 ∧ 0 ≤ MD2 ∧
      ∀ ζ ∈ sphere lam r,
        (QpCLM (D.res ζ g)).1 ∈ formDomain D.ha ∧ formNormSq D.ha (QpCLM (D.res ζ g)).1 ≤ MD1 ^ 2 ∧
        (QpCLM (D.res ζ g)).2 ∈ formDomain D.ha ∧ formNormSq D.ha (QpCLM (D.res ζ g)).2 ≤ MD2 ^ 2 := by
    intro g
    set K1 := D.prof.Vm.K + D.prof.Bm.K
    set K2 := (D.prof.Cm (ν := ν) (by linarith [D.hν1])).K + (D.prof.Rm (ν := ν) (by linarith [D.hν1])).K
    set Mζ := ‖lam‖ + r
    set B_res := N₀.eval a * ‖g‖
    set B_L := Mζ * B_res + ‖g‖
    have hFa_f1 : (refColAt ν β a).1 ∈ formDomain D.ha :=
      mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp S.hFa_dom).1⟩
    have hFa_f2 : (refColAt ν β a).2 ∈ formDomain D.ha :=
      mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp S.hFa_dom).2⟩
    set B_ell := ‖S.ellCLM‖ * B_res
    set M1_R := 4 * (B_res + B_L + K1 * B_res)
    set M2_R := B_res + B_L + K2 * B_res
    set MD1 := √2 * (M1_R + B_ell * √(formNormSq D.ha (refColAt ν β a).1))
    set MD2 := √2 * (M2_R + B_ell * √(formNormSq D.ha (refColAt ν β a).2))
    have hMD1_nn : 0 ≤ MD1 := by
      have : 0 ≤ K1 := add_nonneg D.prof.Vm.K0 D.prof.Bm.K0
      positivity
    have hMD2_nn : 0 ≤ MD2 := by
      have : 0 ≤ K2 := add_nonneg (D.prof.Cm (ν := ν) (by linarith [D.hν1])).K0
        (D.prof.Rm (ν := ν) (by linarith [D.hν1])).K0
      positivity
    refine ⟨MD1, MD2, hMD1_nn, hMD2_nn, fun ζ hζ => ?_⟩
    have hmem := D.hres.mem ζ (hS_r hζ) g
    have hqmem := hQp_form (D.res ζ g) hmem
    have hdom1 : (QpCLM (D.res ζ g)).1 ∈ formDomain D.ha :=
      mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp hqmem).1⟩
    have hdom2 : (QpCLM (D.res ζ g)).2 ∈ formDomain D.ha :=
      mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp hqmem).2⟩
    have hres_n : ‖D.res ζ g‖ ≤ B_res :=
      ((D.res ζ).le_opNorm g).trans (mul_le_mul_of_nonneg_right (hbd_r ζ hζ).1 (norm_nonneg _))
    have hζ_n : ‖ζ‖ ≤ Mζ := by
      have h1 : ‖ζ - lam‖ = r := mem_sphere_iff_norm.mp hζ
      calc ‖ζ‖ = ‖(ζ - lam) + lam‖ := by ring_nf
        _ ≤ ‖ζ - lam‖ + ‖lam‖ := norm_add_le _ _
        _ = Mζ := by rw [h1]; ring
    have hL_n : ‖D.linOp ⟨D.res ζ g, hmem⟩‖ ≤ B_L := by
      have hright := D.hres.right ζ (hS_r hζ) g
      have heq : D.linOp ⟨D.res ζ g, hmem⟩ = ζ • D.res ζ g - g := by
        linear_combination (norm := module) (-1 : ℂ) • hright
      rw [heq]
      calc ‖ζ • D.res ζ g - g‖ ≤ ‖ζ • D.res ζ g‖ + ‖g‖ := norm_sub_le _ _
        _ = ‖ζ‖ * ‖D.res ζ g‖ + ‖g‖ := by rw [norm_smul]
        _ ≤ Mζ * B_res + ‖g‖ := add_le_add_left (mul_le_mul hζ_n hres_n (norm_nonneg _) (by positivity)) _
    obtain ⟨hf1, hf2⟩ := formNormSq_le_of_coupledLin D ⟨D.res ζ g, hmem⟩
    have hform_sub : ∀ {u v : HSpace a} (hu : u ∈ formDomain D.ha) (hv : v ∈ formDomain D.ha),
        formNormSq D.ha (u - v) ≤ 2 * (formNormSq D.ha u + formNormSq D.ha v) := fun {u v} hu hv => by
      have hsub : u - v ∈ formDomain D.ha := by
        rw [show u - v = u + (-1 : ℂ) • v by rw [neg_one_smul, sub_eq_add_neg]]
        exact add_mem_formDomain D.ha hu (smul_mem_formDomain D.ha (-1) hv)
      unfold formNormSq
      rw [← hu.tsum_add hv, ← tsum_mul_left]
      refine hsub.tsum_le_tsum (fun n => ?_) ((hu.add hv).mul_left 2)
      rw [map_sub, lp.coeFn_sub, Pi.sub_apply]
      have hsq : ‖((hermiteBasis D.ha).repr u : ℕ → ℂ) n - ((hermiteBasis D.ha).repr v : ℕ → ℂ) n‖ ^ 2 ≤
          2 * (‖((hermiteBasis D.ha).repr u : ℕ → ℂ) n‖ ^ 2 +
            ‖((hermiteBasis D.ha).repr v : ℕ → ℂ) n‖ ^ 2) := by
        have htri := norm_sub_le (((hermiteBasis D.ha).repr u : ℕ → ℂ) n)
          (((hermiteBasis D.ha).repr v : ℕ → ℂ) n)
        nlinarith [sq_nonneg (‖((hermiteBasis D.ha).repr u : ℕ → ℂ) n‖ -
          ‖((hermiteBasis D.ha).repr v : ℕ → ℂ) n‖),
          norm_nonneg (((hermiteBasis D.ha).repr u : ℕ → ℂ) n - ((hermiteBasis D.ha).repr v : ℕ → ℂ) n),
          norm_nonneg (((hermiteBasis D.ha).repr u : ℕ → ℂ) n),
          norm_nonneg (((hermiteBasis D.ha).repr v : ℕ → ℂ) n)]
      have hnn : 0 ≤ 2 * a * (n : ℝ) := by positivity
      calc 2 * a * ↑n * ‖((hermiteBasis D.ha).repr u : ℕ → ℂ) n - ((hermiteBasis D.ha).repr v : ℕ → ℂ) n‖ ^ 2
          ≤ 2 * a * ↑n * (2 * (‖((hermiteBasis D.ha).repr u : ℕ → ℂ) n‖ ^ 2 +
              ‖((hermiteBasis D.ha).repr v : ℕ → ℂ) n‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hsq hnn
        _ = 2 * (2 * a * ↑n * ‖((hermiteBasis D.ha).repr u : ℕ → ℂ) n‖ ^ 2 +
              2 * a * ↑n * ‖((hermiteBasis D.ha).repr v : ℕ → ℂ) n‖ ^ 2) := by ring
    have hform_smul : ∀ (c : ℂ) {v : HSpace a}, formNormSq D.ha (c • v) = ‖c‖ ^ 2 * formNormSq D.ha v := by
      intro c v; unfold formNormSq; rw [← tsum_mul_left]
      congr 1; funext n
      rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]; ring
    have hRf1 : (D.res ζ g).1 ∈ formDomain D.ha :=
      mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp hmem).1⟩
    have hRf2 : (D.res ζ g).2 ∈ formDomain D.ha :=
      mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp hmem).2⟩
    have hℓ_n : ‖S.ellCLM (D.res ζ g)‖ ≤ B_ell :=
      (S.ellCLM.le_opNorm _).trans (mul_le_mul_of_nonneg_left hres_n (norm_nonneg _))
    have hf1_le : formNormSq D.ha (D.res ζ g).1 ≤ M1_R ^ 2 := by
      have hK1 : 0 ≤ K1 := add_nonneg D.prof.Vm.K0 D.prof.Bm.K0
      have hbase : ‖(D.res ζ g).1‖ + ‖(D.linOp ⟨D.res ζ g, hmem⟩).1‖ + K1 * ‖D.res ζ g‖ ≤
          B_res + B_L + K1 * B_res :=
        add_le_add (add_le_add ((norm_fst_le _).trans hres_n) ((norm_fst_le _).trans hL_n))
          (mul_le_mul_of_nonneg_left hres_n hK1)
      calc formNormSq D.ha (D.res ζ g).1
          ≤ 16 * (‖(D.res ζ g).1‖ + ‖(D.linOp ⟨D.res ζ g, hmem⟩).1‖ + K1 * ‖D.res ζ g‖) ^ 2 := hf1
        _ ≤ 16 * (B_res + B_L + K1 * B_res) ^ 2 := by gcongr
        _ = M1_R ^ 2 := by dsimp only [M1_R]; ring
    have hf2_le : formNormSq D.ha (D.res ζ g).2 ≤ M2_R ^ 2 := by
      have hK2 : 0 ≤ K2 := add_nonneg (D.prof.Cm (ν := ν) (by linarith [D.hν1])).K0
        (D.prof.Rm (ν := ν) (by linarith [D.hν1])).K0
      have hbase : ‖(D.res ζ g).2‖ + ‖(D.linOp ⟨D.res ζ g, hmem⟩).2‖ + K2 * ‖D.res ζ g‖ ≤
          B_res + B_L + K2 * B_res :=
        add_le_add (add_le_add ((norm_snd_le _).trans hres_n) ((norm_snd_le _).trans hL_n))
          (mul_le_mul_of_nonneg_left hres_n hK2)
      calc formNormSq D.ha (D.res ζ g).2
          ≤ (‖(D.res ζ g).2‖ + ‖(D.linOp ⟨D.res ζ g, hmem⟩).2‖ + K2 * ‖D.res ζ g‖) ^ 2 := hf2
        _ ≤ M2_R ^ 2 := by gcongr
    have hfn_nn : ∀ v : HSpace a, 0 ≤ formNormSq D.ha v := fun v =>
      tsum_nonneg fun n => by positivity
    refine ⟨hdom1, ?_, hdom2, ?_⟩
    · have h1 := hform_sub hRf1 (smul_mem_formDomain D.ha (S.ellCLM (D.res ζ g)) hFa_f1)
      rw [hform_smul] at h1
      have hM1_nn : 0 ≤ M1_R := by
        have : 0 ≤ K1 := add_nonneg D.prof.Vm.K0 D.prof.Bm.K0; positivity
      have h2 : ‖S.ellCLM (D.res ζ g)‖ ^ 2 * formNormSq D.ha (refColAt ν β a).1 ≤
          (B_ell * √(formNormSq D.ha (refColAt ν β a).1)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (hfn_nn _)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hℓ_n 2) (hfn_nn _)
      calc formNormSq D.ha (QpCLM (D.res ζ g)).1
          ≤ 2 * (formNormSq D.ha (D.res ζ g).1 + ‖S.ellCLM (D.res ζ g)‖ ^ 2 * formNormSq D.ha (refColAt ν β a).1) := h1
        _ ≤ 2 * (M1_R ^ 2 + (B_ell * √(formNormSq D.ha (refColAt ν β a).1)) ^ 2) := by linarith
        _ ≤ 2 * (M1_R + B_ell * √(formNormSq D.ha (refColAt ν β a).1)) ^ 2 := by
            have : 0 ≤ M1_R * (B_ell * √(formNormSq D.ha (refColAt ν β a).1)) := by positivity
            nlinarith
        _ = MD1 ^ 2 := by dsimp only [MD1]; rw [mul_pow, Real.sq_sqrt (by norm_num)]
    · have h1 := hform_sub hRf2 (smul_mem_formDomain D.ha (S.ellCLM (D.res ζ g)) hFa_f2)
      rw [hform_smul] at h1
      have hM2_nn : 0 ≤ M2_R := by
        have : 0 ≤ K2 := add_nonneg (D.prof.Cm (ν := ν) (by linarith [D.hν1])).K0
          (D.prof.Rm (ν := ν) (by linarith [D.hν1])).K0; positivity
      have h2 : ‖S.ellCLM (D.res ζ g)‖ ^ 2 * formNormSq D.ha (refColAt ν β a).2 ≤
          (B_ell * √(formNormSq D.ha (refColAt ν β a).2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (hfn_nn _)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hℓ_n 2) (hfn_nn _)
      calc formNormSq D.ha (QpCLM (D.res ζ g)).2
          ≤ 2 * (formNormSq D.ha (D.res ζ g).2 + ‖S.ellCLM (D.res ζ g)‖ ^ 2 * formNormSq D.ha (refColAt ν β a).2) := h1
        _ ≤ 2 * (M2_R ^ 2 + (B_ell * √(formNormSq D.ha (refColAt ν β a).2)) ^ 2) := by linarith
        _ ≤ 2 * (M2_R + B_ell * √(formNormSq D.ha (refColAt ν β a).2)) ^ 2 := by
            have : 0 ≤ M2_R * (B_ell * √(formNormSq D.ha (refColAt ν β a).2)) := by positivity
            nlinarith
        _ = MD2 ^ 2 := by dsimp only [MD2]; rw [mul_pow, Real.sq_sqrt (by norm_num)]
  -- Master contour estimate for `H(z) := (2πi)⁻¹ • cInt D.res (fun ζ => (ζ - z)⁻¹) lam r` when `‖z - lam‖ ≤ r / 2`!
  have hCauchy_master : ∀ (z : ℂ), ‖z - lam‖ ≤ r / 2 →
      let Hz := (2 * Real.pi * Complex.I)⁻¹ • cInt D.res (fun ζ => (ζ - z)⁻¹) lam r
      ‖Hz‖ ≤ 2 * N₀.eval a ∧
      ∀ (g : H2Space a) (gu gv : ℝ → ℝ),
        Measurable gu → Measurable gv →
        IsPrepFinite (refP ν β) C.Jsp C.Kout gu gv →
        (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gu x : ℂ)) →
        (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gv x : ℂ)) →
        let ng := prepFnNorm a P C.H C.Jsp C.Kout gu gv
        R10.y0Norm D.ha D.prof P C.M (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (Hz g)) +
          ‖R10.pinX D.ha wPin P (profW' ν β) (Hz g)‖ ≤ 6 * N₀.eval a * P⁻¹ * ng := by
    intro z hz_le Hz
    have hζ_ge : ∀ ζ ∈ sphere lam r, r / 2 ≤ ‖ζ - z‖ := fun ζ hζ => by
      have h1 : ‖ζ - lam‖ = r := mem_sphere_iff_norm.mp hζ
      have := norm_sub_norm_le (ζ - lam) (z - lam)
      rw [sub_sub_sub_cancel_right] at this
      linarith
    have hζ_ne : ∀ ζ ∈ sphere lam r, ζ - z ≠ 0 := fun ζ hζ =>
      norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hζ_ge ζ hζ))
    have hinv_le : ∀ ζ ∈ sphere lam r, ‖(ζ - z)⁻¹‖ ≤ 2 / r := fun ζ hζ => by
      rw [norm_inv, show (2 : ℝ) / r = (r / 2)⁻¹ by field_simp]
      exact inv_anti₀ (by positivity) (hζ_ge ζ hζ)
    have hinv_c : ContinuousOn (fun ζ : ℂ => (ζ - z)⁻¹) (sphere lam r) :=
      (continuousOn_id.sub continuousOn_const).inv₀ hζ_ne
    have hci_op : CircleIntegrable (fun ζ => (ζ - z)⁻¹ • D.res ζ) lam r :=
      cInt_integrable hr_pos.le hRc_r hinv_c
    have hnorm2pi : ‖(2 * Real.pi * Complex.I : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
      simp [abs_of_pos Real.pi_pos]
    refine ⟨?_, fun g gu gv hgu hgv hfin h1g h2g => ?_⟩
    · -- Operator norm bound `‖Hz‖ ≤ 2 * N₀.eval a`
      have h1 : ∀ ζ ∈ sphere lam r, ‖(ζ - z)⁻¹ • D.res ζ‖ ≤ (2 / r) * N₀.eval a := fun ζ hζ => by
        rw [norm_smul]
        exact mul_le_mul (hinv_le ζ hζ) (hbd_r ζ hζ).1 (norm_nonneg _) (by positivity)
      have h2 := circleIntegral.norm_integral_le_of_norm_le_const hr_pos.le h1
      dsimp only [Hz]; unfold cInt
      rw [norm_smul, hnorm2pi]
      calc (2 * Real.pi)⁻¹ * ‖∮ ζ in C(lam, r), (ζ - z)⁻¹ • D.res ζ‖
          ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * r * ((2 / r) * N₀.eval a)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 2 * N₀.eval a := by field_simp [Real.pi_ne_zero, hr_pos.ne']
    · -- Observed bound: split into `stripSup`, `a^{-1/4} ‖√E ·‖`, and `‖pinX ·‖` (each ≤ `2 * M_obs`)
      dsimp only
      set ng := prepFnNorm a P C.H C.Jsp C.Kout gu gv
      have hng_nn : 0 ≤ ng := by
        have hζ0 : circleMap lam r 0 ∈ sphere lam r := circleMap_mem_sphere lam hr_pos.le 0
        have hb0 := (hbd_r _ hζ0).2 g gu gv hgu hgv hfin h1g h2g
        have h0 : 0 ≤ R10.y0Norm D.ha D.prof P C.M
            (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (D.res (circleMap lam r 0) g)) +
            ‖R10.pinX D.ha wPin P (profW' ν β) (D.res (circleMap lam r 0) g)‖ :=
          add_nonneg (R10.y0Norm_nonneg _ _ _ _ _) (norm_nonneg _)
        have hpos : 0 < N₀.eval a * P⁻¹ := mul_pos hN₀_pos (inv_pos.mpr hP_pos)
        exact nonneg_of_mul_nonneg_right (h0.trans hb0) hpos
      set M_obs := N₀.eval a * P⁻¹ * ng
      have hM_nn : 0 ≤ M_obs := mul_nonneg (mul_nonneg hN₀_pos.le (inv_nonneg.mpr hP_pos.le)) hng_nn
      have hHz_dom : Hz g ∈ (ouDomain D.ha).prod (ouDomain D.ha) := by
        have hζ0 : circleMap lam r 0 ∈ sphere lam r := circleMap_mem_sphere lam hr_pos.le 0
        obtain ⟨hmem, _⟩ := cInt_mem_T D.hres hr_pos.le (hS_r hζ0) hS_r hRc_r hinv_c g
        exact Submodule.smul_mem _ _ hmem
      have hHz_f2 : (Hz g).2 ∈ formDomain D.ha :=
        mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp hHz_dom).2⟩
      have hci_g : CircleIntegrable (fun ζ => (ζ - z)⁻¹ • D.res ζ g) lam r :=
        (hinv_c.smul (hRc_r.clm_apply continuousOn_const)).circleIntegrable hr_pos.le
      -- (1) `‖pinX (Hz g)‖ ≤ 2 * M_obs`
      have hbd_ell : ‖R10.pinX D.ha wPin P (profW' ν β) (Hz g)‖ ≤ 2 * M_obs := by
        rw [R10.pinX_eq_pinCLM S.hP_pos S.hwPin.1.continuous S.hwPin.2.1 hHz_f2]
        change ‖S.ellCLM (Hz g)‖ ≤ 2 * M_obs
        dsimp only [Hz]
        rw [smul_apply, cInt_apply hci_op g, map_smul, ← clm_circleIntegral S.ellCLM hci_g,
          norm_smul, hnorm2pi]
        have hpt_ell : ∀ ζ ∈ sphere lam r, ‖S.ellCLM ((ζ - z)⁻¹ • D.res ζ g)‖ ≤ (2 / r) * M_obs := fun ζ hζ => by
          rw [map_smul, norm_smul]
          have hζ_f2 : (D.res ζ g).2 ∈ formDomain D.ha :=
            mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp (D.hres.mem ζ (hS_r hζ) g)).2⟩
          have h1 : ‖S.ellCLM (D.res ζ g)‖ ≤ M_obs := by
            have hpin := (R10.pinX_eq_pinCLM (w' := profW' ν β) S.hP_pos S.hwPin.1.continuous S.hwPin.2.1 hζ_f2).symm
            change S.ellCLM (D.res ζ g) = R10.pinX D.ha wPin P (profW' ν β) (D.res ζ g) at hpin
            rw [hpin]
            have hb := (hbd_r ζ hζ).2 g gu gv hgu hgv hfin h1g h2g
            linarith [R10.y0Norm_nonneg D.ha D.prof P C.M
              (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (D.res ζ g))]
          exact mul_le_mul (hinv_le ζ hζ) h1 (norm_nonneg _) (by positivity)
        have h2 := circleIntegral.norm_integral_le_of_norm_le_const hr_pos.le hpt_ell
        calc (2 * Real.pi)⁻¹ * ‖∮ ζ in C(lam, r), S.ellCLM ((ζ - z)⁻¹ • D.res ζ g)‖
            ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * r * ((2 / r) * M_obs)) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = 2 * M_obs := by field_simp [Real.pi_ne_zero, hr_pos.ne']
      -- (2) `a^{-1/4} ‖SE.op (Qp (Hz g)).1‖ ≤ 2 * M_obs`
      have hbd_SE : a ^ (-(1 / 4 : ℝ)) *
          ‖(D.prof.SE.op : HSpace a →L[ℂ] HSpace a)
            (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (Hz g)).1‖ ≤ 2 * M_obs := by
        rw [hQp_eq (Hz g) hHz_f2]
        let L_SE : H2Space a →L[ℂ] HSpace a :=
          (D.prof.SE.op : HSpace a →L[ℂ] HSpace a).comp
            ((ContinuousLinearMap.fst ℂ (HSpace a) (HSpace a)).comp QpCLM)
        change a ^ (-(1 / 4 : ℝ)) * ‖L_SE (Hz g)‖ ≤ 2 * M_obs
        dsimp only [Hz]
        rw [smul_apply, cInt_apply hci_op g, map_smul, ← clm_circleIntegral L_SE hci_g,
          norm_smul, hnorm2pi]
        have hpt_SE : ∀ ζ ∈ sphere lam r,
            ‖L_SE ((ζ - z)⁻¹ • D.res ζ g)‖ ≤ (2 / r) * (a ^ (1 / 4 : ℝ) * M_obs) := fun ζ hζ => by
          rw [map_smul, norm_smul]
          have hζ_f2 : (D.res ζ g).2 ∈ formDomain D.ha :=
            mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp (D.hres.mem ζ (hS_r hζ) g)).2⟩
          have hb := (hbd_r ζ hζ).2 g gu gv hgu hgv hfin h1g h2g
          have h1 : a ^ (-(1 / 4 : ℝ)) * ‖L_SE (D.res ζ g)‖ ≤ M_obs := by
            have hle1 := R10.weightedFuel_le_y0Norm D.ha D.prof P C.M
              (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (D.res ζ g))
            rw [hQp_eq (D.res ζ g) hζ_f2] at hle1 hb
            change a ^ (-(1 / 4 : ℝ)) * ‖(D.prof.SE.op : HSpace a →L[ℂ] HSpace a) (QpCLM (D.res ζ g)).1‖ ≤ M_obs
            linarith [norm_nonneg (R10.pinX D.ha wPin P (profW' ν β) (D.res ζ g))]
          have h2 : ‖L_SE (D.res ζ g)‖ ≤ a ^ (1 / 4 : ℝ) * M_obs := by
            have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ha_pos.le (1 / 4 : ℝ))
            rw [← mul_assoc, ← Real.rpow_add ha_pos, show (1 / 4 : ℝ) + -(1 / 4 : ℝ) = 0 by ring,
              Real.rpow_zero, one_mul] at hmul
            exact hmul
          exact mul_le_mul (hinv_le ζ hζ) h2 (norm_nonneg _) (by positivity)
        have h2 := circleIntegral.norm_integral_le_of_norm_le_const hr_pos.le hpt_SE
        have hpow : a ^ (-(1 / 4 : ℝ)) * a ^ (1 / 4 : ℝ) = 1 := by
          rw [← Real.rpow_add ha_pos]; simp
        calc a ^ (-(1 / 4 : ℝ)) * ((2 * Real.pi)⁻¹ * ‖∮ ζ in C(lam, r), L_SE ((ζ - z)⁻¹ • D.res ζ g)‖)
            ≤ a ^ (-(1 / 4 : ℝ)) * ((2 * Real.pi)⁻¹ * (2 * Real.pi * r * ((2 / r) * (a ^ (1 / 4 : ℝ) * M_obs)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity))
                (Real.rpow_nonneg ha_pos.le _)
          _ = (a ^ (-(1 / 4 : ℝ)) * a ^ (1 / 4 : ℝ)) * (2 * M_obs) := by
              field_simp [Real.pi_ne_zero, hr_pos.ne']
          _ = 2 * M_obs := by rw [hpow, one_mul]
      -- (3) `stripSup (Qp (Hz g)) ≤ 2 * M_obs` via `Wave2.ouRep_circleIntegral_comm`!
      have hbd_strip : R10.stripSup D.ha P C.M
          (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (Hz g)) ≤ 2 * M_obs := by
        rw [hQp_eq (Hz g) hHz_f2]
        obtain ⟨MD1, MD2, hMD1, hMD2, hMD⟩ := hform_Qp g
        let F1 : ℂ → HSpace a := fun w => (QpCLM (D.res (w + lam) g)).1
        let F2 : ℂ → HSpace a := fun w => (QpCLM (D.res (w + lam) g)).2
        have hshift_mem : ∀ w ∈ sphere (0 : ℂ) r, w + lam ∈ sphere lam r := fun w hw => by
          rw [mem_sphere_zero_iff_norm] at hw
          rw [mem_sphere, dist_eq_norm, add_sub_cancel_right]; exact hw
        have hFc_pair : ContinuousOn (fun w : ℂ => QpCLM (D.res (w + lam) g)) (sphere (0 : ℂ) r) :=
          QpCLM.continuous.comp_continuousOn
            ((hRc_r.clm_apply continuousOn_const).comp
              (continuousOn_id.add continuousOn_const) hshift_mem)
        have hF1c : ContinuousOn F1 (sphere (0 : ℂ) r) := continuous_fst.comp_continuousOn hFc_pair
        have hF2c : ContinuousOn F2 (sphere (0 : ℂ) r) := continuous_snd.comp_continuousOn hFc_pair
        have hF1dom : ∀ w ∈ sphere (0 : ℂ) r, F1 w ∈ formDomain D.ha ∧ formNormSq D.ha (F1 w) ≤ MD1 ^ 2 :=
          fun w hw => ⟨(hMD _ (hshift_mem w hw)).1, (hMD _ (hshift_mem w hw)).2.1⟩
        have hF2dom : ∀ w ∈ sphere (0 : ℂ) r, F2 w ∈ formDomain D.ha ∧ formNormSq D.ha (F2 w) ≤ MD2 ^ 2 :=
          fun w hw => ⟨(hMD _ (hshift_mem w hw)).2.2.1, (hMD _ (hshift_mem w hw)).2.2.2⟩
        obtain ⟨_, _, hcomm1⟩ := Wave2.ouRep_circleIntegral_comm D.ha hr_pos hMD1 hF1c hF1dom (z := z - lam) hz_le
        obtain ⟨_, _, hcomm2⟩ := Wave2.ouRep_circleIntegral_comm D.ha hr_pos hMD2 hF2c hF2dom (z := z - lam) hz_le
        -- Match `(QpCLM (Hz g)).k` with `(2πi)⁻¹ • ∮_{C(0, r)} (w - (z - lam))⁻¹ • Fk w`
        have hQp_int1 : (QpCLM (Hz g)).1 =
            (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ w in C(0, r), (w - (z - lam))⁻¹ • F1 w := by
          let L1 : H2Space a →L[ℂ] HSpace a :=
            (ContinuousLinearMap.fst ℂ (HSpace a) (HSpace a)).comp QpCLM
          change L1 (Hz g) = _
          dsimp only [Hz]
          rw [smul_apply, cInt_apply hci_op g, map_smul, ← clm_circleIntegral L1 hci_g]
          congr 1
          unfold circleIntegral
          refine intervalIntegral.integral_congr fun θ _ => ?_
          have h1 : circleMap (0 : ℂ) r θ + lam = circleMap lam r θ := by unfold circleMap; ring
          have h2 : deriv (circleMap (0 : ℂ) r) θ = deriv (circleMap lam r) θ := by
            rw [deriv_circleMap, deriv_circleMap]
          have h3 : circleMap (0 : ℂ) r θ - (z - lam) = circleMap lam r θ - z := by
            rw [← h1]; ring
          dsimp only [F1, L1]
          rw [h2, map_smul, h3, h1]; rfl
        have hQp_int2 : (QpCLM (Hz g)).2 =
            (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ w in C(0, r), (w - (z - lam))⁻¹ • F2 w := by
          let L2 : H2Space a →L[ℂ] HSpace a :=
            (ContinuousLinearMap.snd ℂ (HSpace a) (HSpace a)).comp QpCLM
          change L2 (Hz g) = _
          dsimp only [Hz]
          rw [smul_apply, cInt_apply hci_op g, map_smul, ← clm_circleIntegral L2 hci_g]
          congr 1
          unfold circleIntegral
          refine intervalIntegral.integral_congr fun θ _ => ?_
          have h1 : circleMap (0 : ℂ) r θ + lam = circleMap lam r θ := by unfold circleMap; ring
          have h2 : deriv (circleMap (0 : ℂ) r) θ = deriv (circleMap lam r) θ := by
            rw [deriv_circleMap, deriv_circleMap]
          have h3 : circleMap (0 : ℂ) r θ - (z - lam) = circleMap lam r θ - z := by
            rw [← h1]; ring
          dsimp only [F2, L2]
          rw [h2, map_smul, h3, h1]; rfl
        refine R10.stripSup_le (by positivity) fun x hx => ?_
        have hpt_bd : ∀ w ∈ sphere (0 : ℂ) r,
            ‖ouRep D.ha (F1 w) x‖ ≤ M_obs ∧ ‖ouRep D.ha (F2 w) x‖ ≤ M_obs := fun w hw => by
          have hζ := hshift_mem w hw
          have hmem := D.hres.mem (w + lam) (hS_r hζ) g
          have hqdom : R10.pairFormDomain D.ha (QpCLM (D.res (w + lam) g)) :=
            R10.pairFormDomain.of_ouDomain (hQp_form _ hmem)
          have hζ_f2 : (D.res (w + lam) g).2 ∈ formDomain D.ha :=
            mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp hmem).2⟩
          have hb := (hbd_r _ hζ).2 g gu gv hgu hgv hfin h1g h2g
          have hss : R10.stripSup D.ha P C.M (QpCLM (D.res (w + lam) g)) ≤ M_obs := by
            rw [← hQp_eq _ hζ_f2]
            have hle := R10.stripSup_le_y0Norm D.ha D.prof P C.M
              (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (D.res (w + lam) g))
            linarith [norm_nonneg (R10.pinX D.ha wPin P (profW' ν β) (D.res (w + lam) g))]
          exact ⟨(R10.norm_ouRep_fst_le_stripSup hP_pos hqdom hx).trans hss,
            (R10.norm_ouRep_snd_le_stripSup hP_pos hqdom hx).trans hss⟩
        rw [hQp_int1, hQp_int2]
        exact ⟨hcomm1 hx.1 fun w hw => (hpt_bd w hw).1, hcomm2 hx.1 fun w hw => (hpt_bd w hw).2⟩
      have htot : R10.y0Norm D.ha D.prof P C.M
            (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (Hz g)) +
          ‖R10.pinX D.ha wPin P (profW' ν β) (Hz g)‖ ≤ 6 * M_obs := by
        unfold R10.y0Norm; linarith only [hbd_strip, hbd_SE, hbd_ell]
      exact htot.trans (by dsimp only [M_obs]; ring_nf; exact le_rfl)
  -- Also bound `Pij = rieszP D.res lam r` (`‖Pij g‖_obs ≤ 3 * r * M_obs`) via `Wave2.ouRep_circleIntegral_comm`!
  -- Notice `Pij g = (2πi)⁻¹ • ∮_{C(0, r)} w⁻¹ • (w • D.res (w + lam) g) dw`!
  have hPij_obs : ∀ (g : H2Space a) (gu gv : ℝ → ℝ),
      Measurable gu → Measurable gv →
      IsPrepFinite P C.Jsp C.Kout gu gv →
      (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gu x : ℂ)) →
      (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gv x : ℂ)) →
      let ng := prepFnNorm a P C.H C.Jsp C.Kout gu gv
      R10.y0Norm D.ha D.prof P C.M
          (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (rieszP D.res lam (S.rad j) g)) +
        ‖R10.pinX D.ha wPin P (profW' ν β) (rieszP D.res lam (S.rad j) g)‖ ≤
        4 * r * N₀.eval a * P⁻¹ * ng := by
    intro g gu gv hgu hgv hfin h1g h2g
    dsimp only
    set ng := prepFnNorm a P C.H C.Jsp C.Kout gu gv
    have hng_nn : 0 ≤ ng := by
      have hζ0 : circleMap lam r 0 ∈ sphere lam r := circleMap_mem_sphere lam hr_pos.le 0
      have hb0 := (hbd_r _ hζ0).2 g gu gv hgu hgv hfin h1g h2g
      have h0 : 0 ≤ R10.y0Norm D.ha D.prof P C.M
          (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (D.res (circleMap lam r 0) g)) +
          ‖R10.pinX D.ha wPin P (profW' ν β) (D.res (circleMap lam r 0) g)‖ :=
        add_nonneg (R10.y0Norm_nonneg _ _ _ _ _) (norm_nonneg _)
      exact nonneg_of_mul_nonneg_right (h0.trans hb0) (mul_pos hN₀_pos (inv_pos.mpr hP_pos))
    set M_obs := N₀.eval a * P⁻¹ * ng
    have hM_nn : 0 ≤ M_obs := mul_nonneg (mul_nonneg hN₀_pos.le (inv_nonneg.mpr hP_pos.le)) hng_nn
    rw [hPij_eq]
    have hP_dom : rieszP D.res lam r g ∈ (ouDomain D.ha).prod (ouDomain D.ha) :=
      (rieszP_mem_T D.hres hr_pos.le hS_r hRc_r g).1
    have hP_f2 : (rieszP D.res lam r g).2 ∈ formDomain D.ha :=
      mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp hP_dom).2⟩
    have hci_1 : CircleIntegrable (fun ζ => (1 : ℂ) • D.res ζ) lam r :=
      cInt_integrable hr_pos.le hRc_r continuousOn_const
    have hci_g : CircleIntegrable (fun ζ => (1 : ℂ) • D.res ζ g) lam r :=
      ((hRc_r.clm_apply continuousOn_const).const_smul (1 : ℂ)).circleIntegrable hr_pos.le
    -- (1) `‖pinX (Pij g)‖ ≤ r * M_obs`
    have hnorm2pi : ‖(2 * Real.pi * Complex.I : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
      simp [abs_of_pos Real.pi_pos]
    have hbd_ell : ‖R10.pinX D.ha wPin P (profW' ν β) (rieszP D.res lam r g)‖ ≤ r * M_obs := by
      rw [R10.pinX_eq_pinCLM (w' := profW' ν β) S.hP_pos S.hwPin.1.continuous S.hwPin.2.1 hP_f2]
      change ‖S.ellCLM (rieszP D.res lam r g)‖ ≤ r * M_obs
      unfold rieszP
      rw [smul_apply, cInt_apply hci_1 g, map_smul, ← clm_circleIntegral S.ellCLM hci_g,
        norm_smul, hnorm2pi]
      have hpt : ∀ ζ ∈ sphere lam r, ‖S.ellCLM ((1 : ℂ) • D.res ζ g)‖ ≤ M_obs := fun ζ hζ => by
        rw [one_smul]
        have hζ_f2 : (D.res ζ g).2 ∈ formDomain D.ha :=
          mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp (D.hres.mem ζ (hS_r hζ) g)).2⟩
        have hpin := (R10.pinX_eq_pinCLM (w' := profW' ν β) S.hP_pos S.hwPin.1.continuous S.hwPin.2.1 hζ_f2).symm
        change S.ellCLM (D.res ζ g) = R10.pinX D.ha wPin P (profW' ν β) (D.res ζ g) at hpin
        rw [hpin]
        have hb := (hbd_r ζ hζ).2 g gu gv hgu hgv hfin h1g h2g
        linarith only [hb, R10.y0Norm_nonneg D.ha D.prof P C.M
          (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (D.res ζ g))]
      have h2 := circleIntegral.norm_integral_le_of_norm_le_const hr_pos.le hpt
      calc (2 * Real.pi)⁻¹ * ‖∮ ζ in C(lam, r), S.ellCLM ((1 : ℂ) • D.res ζ g)‖
          ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * r * M_obs) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = r * M_obs := by field_simp [Real.pi_ne_zero]
    -- (2) `a^{-1/4} ‖SE.op (Qp (Pij g)).1‖ ≤ r * M_obs`
    have hbd_SE : a ^ (-(1 / 4 : ℝ)) *
        ‖(D.prof.SE.op : HSpace a →L[ℂ] HSpace a)
          (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (rieszP D.res lam r g)).1‖ ≤ r * M_obs := by
      rw [hQp_eq _ hP_f2]
      let L_SE : H2Space a →L[ℂ] HSpace a :=
        (D.prof.SE.op : HSpace a →L[ℂ] HSpace a).comp
          ((ContinuousLinearMap.fst ℂ (HSpace a) (HSpace a)).comp QpCLM)
      change a ^ (-(1 / 4 : ℝ)) * ‖L_SE (rieszP D.res lam r g)‖ ≤ r * M_obs
      have h1 : ‖L_SE (rieszP D.res lam r g)‖ ≤ r * (a ^ (1 / 4 : ℝ) * M_obs) := by
        unfold rieszP
        rw [smul_apply, cInt_apply hci_1 g, map_smul, ← clm_circleIntegral L_SE hci_g,
          norm_smul, hnorm2pi]
        have hpt : ∀ ζ ∈ sphere lam r,
            ‖L_SE ((1 : ℂ) • D.res ζ g)‖ ≤ a ^ (1 / 4 : ℝ) * M_obs := fun ζ hζ => by
          rw [one_smul]
          have hζ_f2 : (D.res ζ g).2 ∈ formDomain D.ha :=
            mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp (D.hres.mem ζ (hS_r hζ) g)).2⟩
          have hb := (hbd_r ζ hζ).2 g gu gv hgu hgv hfin h1g h2g
          have hle1 := R10.weightedFuel_le_y0Norm D.ha D.prof P C.M
            (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (D.res ζ g))
          rw [hQp_eq (D.res ζ g) hζ_f2] at hle1 hb
          have hle2 : a ^ (-(1 / 4 : ℝ)) * ‖L_SE (D.res ζ g)‖ ≤ M_obs := by
            change a ^ (-(1 / 4 : ℝ)) * ‖(D.prof.SE.op : HSpace a →L[ℂ] HSpace a) (QpCLM (D.res ζ g)).1‖ ≤ M_obs
            linarith only [hb, hle1, norm_nonneg (R10.pinX D.ha wPin P (profW' ν β) (D.res ζ g))]
          have hmul := mul_le_mul_of_nonneg_left hle2 (Real.rpow_nonneg ha_pos.le (1 / 4 : ℝ))
          rw [← mul_assoc, ← Real.rpow_add ha_pos, show (1 / 4 : ℝ) + -(1 / 4 : ℝ) = 0 by ring,
            Real.rpow_zero, one_mul] at hmul
          exact hmul
        have h2 := circleIntegral.norm_integral_le_of_norm_le_const hr_pos.le hpt
        calc (2 * Real.pi)⁻¹ * ‖∮ ζ in C(lam, r), L_SE ((1 : ℂ) • D.res ζ g)‖
            ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * r * (a ^ (1 / 4 : ℝ) * M_obs)) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = r * (a ^ (1 / 4 : ℝ) * M_obs) := by field_simp [Real.pi_ne_zero]
      have hpow : a ^ (-(1 / 4 : ℝ)) * a ^ (1 / 4 : ℝ) = 1 := by
        rw [← Real.rpow_add ha_pos]; simp
      calc a ^ (-(1 / 4 : ℝ)) * ‖L_SE (rieszP D.res lam r g)‖
          ≤ a ^ (-(1 / 4 : ℝ)) * (r * (a ^ (1 / 4 : ℝ) * M_obs)) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ha_pos.le _)
        _ = (a ^ (-(1 / 4 : ℝ)) * a ^ (1 / 4 : ℝ)) * (r * M_obs) := by ring
        _ = r * M_obs := by rw [hpow, one_mul]
    -- (3) `stripSup (Qp (Pij g)) ≤ 2 * r * M_obs` via `Wave2.ouRep_circleIntegral_comm` on `w ↦ w • QpCLM (D.res (w + lam) g)` at `z = 0`!
    have hbd_strip : R10.stripSup D.ha P C.M
        (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (rieszP D.res lam r g)) ≤ 2 * r * M_obs := by
      rw [hQp_eq _ hP_f2]
      obtain ⟨MD1, MD2, hMD1, hMD2, hMD⟩ := hform_Qp g
      let F1 : ℂ → HSpace a := fun w => w • (QpCLM (D.res (w + lam) g)).1
      let F2 : ℂ → HSpace a := fun w => w • (QpCLM (D.res (w + lam) g)).2
      have hshift_mem : ∀ w ∈ sphere (0 : ℂ) r, w + lam ∈ sphere lam r := fun w hw => by
        rw [mem_sphere_zero_iff_norm] at hw
        rw [mem_sphere, dist_eq_norm, add_sub_cancel_right]; exact hw
      have hFc_pair : ContinuousOn (fun w : ℂ => QpCLM (D.res (w + lam) g)) (sphere (0 : ℂ) r) :=
        QpCLM.continuous.comp_continuousOn
          ((hRc_r.clm_apply continuousOn_const).comp
            (continuousOn_id.add continuousOn_const) hshift_mem)
      have hF1c : ContinuousOn F1 (sphere (0 : ℂ) r) :=
        continuousOn_id.smul (continuous_fst.comp_continuousOn hFc_pair)
      have hF2c : ContinuousOn F2 (sphere (0 : ℂ) r) :=
        continuousOn_id.smul (continuous_snd.comp_continuousOn hFc_pair)
      have hform_smul : ∀ (c : ℂ) {v : HSpace a}, formNormSq D.ha (c • v) = ‖c‖ ^ 2 * formNormSq D.ha v := by
        intro c v; unfold formNormSq; rw [← tsum_mul_left]
        congr 1; funext n
        rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]; ring
      have hF1dom : ∀ w ∈ sphere (0 : ℂ) r, F1 w ∈ formDomain D.ha ∧ formNormSq D.ha (F1 w) ≤ (r * MD1) ^ 2 := by
        intro w hw
        have hwn : ‖w‖ = r := mem_sphere_zero_iff_norm.mp hw
        obtain ⟨hd1, hle1, _, _⟩ := hMD _ (hshift_mem w hw)
        refine ⟨smul_mem_formDomain D.ha w hd1, ?_⟩
        calc formNormSq D.ha (F1 w) = r ^ 2 * formNormSq D.ha (QpCLM (D.res (w + lam) g)).1 := by
              dsimp only [F1]; rw [hform_smul, hwn]
          _ ≤ r ^ 2 * MD1 ^ 2 := mul_le_mul_of_nonneg_left hle1 (sq_nonneg r)
          _ = (r * MD1) ^ 2 := by ring
      have hF2dom : ∀ w ∈ sphere (0 : ℂ) r, F2 w ∈ formDomain D.ha ∧ formNormSq D.ha (F2 w) ≤ (r * MD2) ^ 2 := by
        intro w hw
        have hwn : ‖w‖ = r := mem_sphere_zero_iff_norm.mp hw
        obtain ⟨_, _, hd2, hle2⟩ := hMD _ (hshift_mem w hw)
        refine ⟨smul_mem_formDomain D.ha w hd2, ?_⟩
        calc formNormSq D.ha (F2 w) = r ^ 2 * formNormSq D.ha (QpCLM (D.res (w + lam) g)).2 := by
              dsimp only [F2]; rw [hform_smul, hwn]
          _ ≤ r ^ 2 * MD2 ^ 2 := mul_le_mul_of_nonneg_left hle2 (sq_nonneg r)
          _ = (r * MD2) ^ 2 := by ring
      obtain ⟨_, _, hcomm1⟩ := Wave2.ouRep_circleIntegral_comm D.ha hr_pos (mul_nonneg hr_pos.le hMD1)
        hF1c hF1dom (z := 0) (by rw [norm_zero]; positivity)
      obtain ⟨_, _, hcomm2⟩ := Wave2.ouRep_circleIntegral_comm D.ha hr_pos (mul_nonneg hr_pos.le hMD2)
        hF2c hF2dom (z := 0) (by rw [norm_zero]; positivity)
      have hQp_int1 : (QpCLM (rieszP D.res lam r g)).1 =
          (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ w in C(0, r), (w - 0)⁻¹ • F1 w := by
        let L1 : H2Space a →L[ℂ] HSpace a :=
          (ContinuousLinearMap.fst ℂ (HSpace a) (HSpace a)).comp QpCLM
        change L1 (rieszP D.res lam r g) = _
        unfold rieszP
        rw [smul_apply, cInt_apply hci_1 g, map_smul, ← clm_circleIntegral L1 hci_g]
        congr 1
        unfold circleIntegral
        refine intervalIntegral.integral_congr fun θ _ => ?_
        have h1 : circleMap (0 : ℂ) r θ + lam = circleMap lam r θ := by unfold circleMap; ring
        have h2 : deriv (circleMap (0 : ℂ) r) θ = deriv (circleMap lam r) θ := by
          rw [deriv_circleMap, deriv_circleMap]
        have hne : circleMap (0 : ℂ) r θ ≠ 0 := by
          have := norm_circleMap_zero r θ
          intro h0; rw [h0, norm_zero] at this; linarith [abs_of_pos hr_pos]
        dsimp only [F1, L1]
        rw [h2, sub_zero, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hne, mul_one, one_smul, h1]; rfl
      have hQp_int2 : (QpCLM (rieszP D.res lam r g)).2 =
          (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ w in C(0, r), (w - 0)⁻¹ • F2 w := by
        let L2 : H2Space a →L[ℂ] HSpace a :=
          (ContinuousLinearMap.snd ℂ (HSpace a) (HSpace a)).comp QpCLM
        change L2 (rieszP D.res lam r g) = _
        unfold rieszP
        rw [smul_apply, cInt_apply hci_1 g, map_smul, ← clm_circleIntegral L2 hci_g]
        congr 1
        unfold circleIntegral
        refine intervalIntegral.integral_congr fun θ _ => ?_
        have h1 : circleMap (0 : ℂ) r θ + lam = circleMap lam r θ := by unfold circleMap; ring
        have h2 : deriv (circleMap (0 : ℂ) r) θ = deriv (circleMap lam r) θ := by
          rw [deriv_circleMap, deriv_circleMap]
        have hne : circleMap (0 : ℂ) r θ ≠ 0 := by
          have := norm_circleMap_zero r θ
          intro h0; rw [h0, norm_zero] at this; linarith [abs_of_pos hr_pos]
        dsimp only [F2, L2]
        rw [h2, sub_zero, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hne, mul_one, one_smul, h1]; rfl
      refine R10.stripSup_le (by positivity) fun x hx => ?_
      have hpt_bd : ∀ w ∈ sphere (0 : ℂ) r,
          ‖ouRep D.ha (F1 w) x‖ ≤ r * M_obs ∧ ‖ouRep D.ha (F2 w) x‖ ≤ r * M_obs := fun w hw => by
        have hζ := hshift_mem w hw
        have hwn : ‖w‖ = r := mem_sphere_zero_iff_norm.mp hw
        have hmem := D.hres.mem (w + lam) (hS_r hζ) g
        have hqdom : R10.pairFormDomain D.ha (QpCLM (D.res (w + lam) g)) :=
          R10.pairFormDomain.of_ouDomain (hQp_form _ hmem)
        have hζ_f2 : (D.res (w + lam) g).2 ∈ formDomain D.ha :=
          mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp hmem).2⟩
        have hb := (hbd_r _ hζ).2 g gu gv hgu hgv hfin h1g h2g
        have hss : R10.stripSup D.ha P C.M (QpCLM (D.res (w + lam) g)) ≤ M_obs := by
          rw [← hQp_eq _ hζ_f2]
          have hle := R10.stripSup_le_y0Norm D.ha D.prof P C.M
            (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (D.res (w + lam) g))
          linarith [norm_nonneg (R10.pinX D.ha wPin P (profW' ν β) (D.res (w + lam) g))]
        dsimp only [F1, F2]
        rw [ouRep_smul_of_mem D.ha w hqdom.1 (smul_mem_formDomain D.ha w hqdom.1) hx.1,
          ouRep_smul_of_mem D.ha w hqdom.2 (smul_mem_formDomain D.ha w hqdom.2) hx.1,
          norm_mul, norm_mul, hwn]
        exact ⟨mul_le_mul_of_nonneg_left ((R10.norm_ouRep_fst_le_stripSup hP_pos hqdom hx).trans hss) hr_pos.le,
          mul_le_mul_of_nonneg_left ((R10.norm_ouRep_snd_le_stripSup hP_pos hqdom hx).trans hss) hr_pos.le⟩
      rw [hQp_int1, hQp_int2]
      have h1 := hcomm1 hx.1 fun w hw => (hpt_bd w hw).1
      have h2 := hcomm2 hx.1 fun w hw => (hpt_bd w hw).2
      exact ⟨by linarith, by linarith⟩
    unfold R10.y0Norm
    have htot : R10.stripSup D.ha P C.M
          (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (rieszP D.res lam r g)) +
        a ^ (-(1 / 4 : ℝ)) *
          ‖(D.prof.SE.op : HSpace a →L[ℂ] HSpace a)
            (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (rieszP D.res lam r g)).1‖ +
        ‖R10.pinX D.ha wPin P (profW' ν β) (rieszP D.res lam r g)‖ ≤
        4 * r * M_obs := by linarith only [hbd_strip, hbd_SE, hbd_ell]
    exact htot.trans (by dsimp only [M_obs]; ring_nf; exact le_rfl)
  -- Now assemble all three conclusions of `fimiv7_reduced_statement'`!
  have hN_ge_6 : 6 * N₀.eval a ≤ N.eval a := by
    dsimp only [N]
    rw [PosPoly.eval_mul, PosPoly.eval_linear]
    nlinarith only [hN₀_pos, mul_pos hε_pos ha_pos]
  have hN_ge_4r : 4 * r * N₀.eval a ≤ N.eval a := by
    dsimp only [N, r]
    rw [PosPoly.eval_mul, PosPoly.eval_linear]
    nlinarith only [hN₀_pos, mul_pos hε_pos ha_pos]
  obtain ⟨hRed_op, hRed_obs⟩ := hCauchy_master lam (by rw [sub_self, norm_zero]; positivity)
  refine ⟨?_, fun g gu gv hgu hgv hfin h1g h2g => ?_, fun z hz_le hz_neig => ?_⟩
  · rw [hRed_eq]
    exact hRed_op.trans (by linarith only [hN_ge_6, hN₀_pos])
  · have hng_nn : 0 ≤ prepFnNorm a P C.H C.Jsp C.Kout gu gv := by
      have hζ0 : circleMap lam r 0 ∈ sphere lam r := circleMap_mem_sphere lam hr_pos.le 0
      have hb0 := (hbd_r _ hζ0).2 g gu gv hgu hgv hfin h1g h2g
      have h0 : 0 ≤ R10.y0Norm D.ha D.prof P C.M
          (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (D.res (circleMap lam r 0) g)) +
          ‖R10.pinX D.ha wPin P (profW' ν β) (D.res (circleMap lam r 0) g)‖ :=
        add_nonneg (R10.y0Norm_nonneg _ _ _ _ _) (norm_nonneg _)
      exact nonneg_of_mul_nonneg_right (h0.trans hb0) (mul_pos hN₀_pos (inv_pos.mpr hP_pos))
    have h1 := hRed_obs g gu gv hgu hgv hfin h1g h2g
    have h2 := hPij_obs g gu gv hgu hgv hfin h1g h2g
    rw [hRed_eq]
    refine ⟨h1.trans ?_, h2.trans ?_⟩
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN_ge_6 (inv_nonneg.mpr hP_pos.le)) hng_nn
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN_ge_4r (inv_nonneg.mpr hP_pos.le)) hng_nn
  · obtain ⟨hz_op, hz_obs⟩ := hCauchy_master z hz_le
    rw [hRred_contour z hz_le hz_neig]
    refine ⟨hz_op.trans (by linarith only [hN_ge_6, hN₀_pos]), fun g gu gv hgu hgv hfin h1g h2g => ?_⟩
    have hng_nn : 0 ≤ prepFnNorm a P C.H C.Jsp C.Kout gu gv := by
      have hζ0 : circleMap lam r 0 ∈ sphere lam r := circleMap_mem_sphere lam hr_pos.le 0
      have hb0 := (hbd_r _ hζ0).2 g gu gv hgu hgv hfin h1g h2g
      have h0 : 0 ≤ R10.y0Norm D.ha D.prof P C.M
          (R10.pinProj D.ha wPin P (profW' ν β) (refColAt ν β a) (D.res (circleMap lam r 0) g)) +
          ‖R10.pinX D.ha wPin P (profW' ν β) (D.res (circleMap lam r 0) g)‖ :=
        add_nonneg (R10.y0Norm_nonneg _ _ _ _ _) (norm_nonneg _)
      exact nonneg_of_mul_nonneg_right (h0.trans hb0) (mul_pos hN₀_pos (inv_pos.mpr hP_pos))
    exact (hz_obs g gu gv hgu hgv hfin h1g h2g).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN_ge_6 (inv_nonneg.mpr hP_pos.le)) hng_nn)


theorem fimiv7_reduced_final_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData)
    (heig : ThermoBlowup.Dyn.VIIA.Need.frozenallv4_eig_loc PF)
    (hcirc_bd : prelowv4_circle_final PF C) :
    fimiv7_reduced_final_statement PF C := by
  obtain ⟨Ω₁, βe, hΩ₁, hβe_ge, hloc⟩ := heig
  obtain ⟨ε, N₀, βc, hε_pos, hε_le, hβc_ge, hcbd⟩ := hcirc_bd
  obtain ⟨βF, _hβF1, hF⟩ := refA_facts_eventually
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  set β_fast : ℝ := max 2 (3 / Ω₁ + 1)
  set βstar : ℝ := max (max βe βc) (max βF β_fast)
  have hβstar_ge : βmin ≤ βstar :=
    le_trans hβe_ge (le_trans (le_max_left _ _) (le_max_left _ _))
  set N : PosPoly := (PosPoly.linear 6 (4 * ε) (by norm_num) (by positivity)).mul N₀
  refine ⟨ε, N, βstar, hε_pos, hβstar_ge, fun β hβ hβs => ?_⟩
  have hβ_e : βe ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβs
  have hβ_c : βc ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβs
  have hβ_F : βF ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβs
  have hβ_fast : β_fast ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβs
  have hFs := hF β hβ_F ν hν
  have ha_ge : 50000 ≤ refA ν β := hFs.1
  have hP_ge_β : β ≤ refP ν β := hFs.2.2.2.2.1
  have ha_le_P : refA ν β ≤ refP ν β := by
    have h1 := hFs.2.2.2.2.2.2.1
    have h3 := lt_exp_half_of_ge (by linarith : 10 ≤ refA ν β)
    linarith
  have hΩP2_ge : 3 * refA ν β ≤ Ω₁ * (refP ν β) ^ 2 := by
    have hP_ge : 3 / Ω₁ + 1 ≤ refP ν β := le_trans (le_trans (le_max_right _ _) hβ_fast) hP_ge_β
    have hΩP : 3 ≤ Ω₁ * refP ν β := by
      have := mul_le_mul_of_nonneg_left hP_ge hΩ₁.le
      rw [mul_add, mul_div_cancel₀ _ hΩ₁.ne'] at this
      linarith
    nlinarith
  obtain ⟨hlamw, hlama, hlam1_lo, hlam1_hi, hlam2_lo, hlam2_hi, hlamf_lo, _⟩ := hloc β hβ hβ_e
  dsimp only
  intro j hj
  obtain ⟨hS_r, hbd_r⟩ := hcbd β hβ hβ_c j hj
  exact reduced_core_final_of (PF.five β hβ) C hε_pos hε_le hΩ₁ hΩP2_ge hlamw hlama
    hlam1_lo hlam1_hi hlam2_lo hlam2_hi hlamf_lo j hj hS_r hbd_r


private lemma ident_parts13_final_of {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D)
    {c₁ : ℂ} {r₁ : ℝ} (hr₁_pos : 0 < r₁)
    (hcirc : sphere c₁ r₁ ⊆ nonEig S.augLinOp)
    (hspec_out : ∀ z : ℂ, -(a / 64) < z.re → r₁ < dist z c₁ → z ∈ nonEig S.augLinOp)
    (himag : ∀ ω' : ℝ, (ω' : ℂ) * Complex.I ∈ nonEig S.augLinOp)
    (hPiB_eq : rieszP S.resB c₁ r₁ = S.projUnstable)
    (hsplit_eq : ∀ (x : AugSpace a) (t : ℝ), t ≠ 0 →
      S.splitKernel t x =
        KernelIdent.semigroupKernel S.resB S.ωB S.θB c₁ r₁
          (fun j : {j : ModeIdx // j ∈ unstableModes} => S.eig j.1)
          (fun j : {j : ModeIdx // j ∈ unstableModes} =>
            (S.PsiAug j.1).smulRight (S.PhiAug j.1)) x t)
    (hFa_eig : ∃ hdomF : (-(refColAt ν β a), 1) ∈ SemigroupReal.augDom D.ha,
      S.augLinOp ⟨(-(refColAt ν β a), 1), hdomF⟩ = -(refP ν β : ℂ) • (-(refColAt ν β a), 1))
    (hspec_unst : ∀ j ∈ unstableModes,
      (∃ hdom : S.PhiAug j ∈ SemigroupReal.augDom D.ha,
        S.augLinOp ⟨S.PhiAug j, hdom⟩ = (S.eig j : ℂ) • S.PhiAug j) ∧
      (∀ u : SemigroupReal.augDom D.ha, S.PsiAug j (S.augLinOp u) = (S.eig j : ℂ) * S.PsiAug j u) ∧
      S.PsiAug j (S.PhiAug j) = 1 ∧
      (∀ (W : H2Space a) (k : ℂ), S.PsiAug j (W, k) = S.psi j W + k * S.psi j (refColAt ν β a)) ∧
      (S.PhiAug j).1 = S.chiX2 j +
        ((S.eig j / (S.eig j + refP ν β) * S.pinCoeff j : ℝ) : ℂ) • refColAt ν β a ∧
      (refP ν β : ℂ) * S.ellCLM (S.PhiAug j).1 = ((S.eig j * S.kMode j : ℝ) : ℂ))
    (hℓFa : S.ellCLM (refColAt ν β a) = 1) :
    (∀ (ξ : ℝ) (g : H2Space a),
      let z : ℂ := Complex.I * (ξ : ℂ)
      Integrable (fun t : ℝ => Complex.exp (-(z * (t : ℂ))) • S.splitKernel t (g, 0)) ∧
      (∫ t : ℝ, Complex.exp (-(z * (t : ℂ))) • S.splitKernel t (g, 0)) = S.resB z (g, 0) ∧
      S.resB z (g, 0) =
        let RAg := (S.resB z (g, 0)).1 + (S.resB z (g, 0)).2 • refColAt ν β a
        (R10.filterW D.ha wPin (refP ν β) (profW' ν β) (refColAt ν β a) z RAg,
         R10.filterK D.ha wPin (refP ν β) (profW' ν β) z RAg)) ∧
    (∀ t : ℝ, S.splitKernel t (-(refColAt ν β a), 1) =
      if 0 < t then (Real.exp (-(refP ν β * t)) : ℂ) • (-(refColAt ν β a), 1) else 0) := by
  let ι := {j : ModeIdx // j ∈ unstableModes}
  let lam : ι → ℝ := fun j => S.eig j.1
  let Pj : ι → AugSpace a →L[ℂ] AugSpace a := fun j => (S.PsiAug j.1).smulRight (S.PhiAug j.1)
  have hlam_pos : ∀ j : ι, 0 < lam j := fun j => S.heig_pos j.1 j.2
  have hsum : rieszP S.resB c₁ r₁ = ∑ j : ι, Pj j := by
    rw [hPiB_eq]; unfold FiveModeData.projUnstable
    exact (Finset.sum_coe_sort unstableModes (fun j => (S.PsiAug j).smulRight (S.PhiAug j))).symm
  have heig_P : ∀ (j : ι) (y : AugSpace a), ∃ h : Pj j y ∈ SemigroupReal.augDom D.ha,
      S.augLinOp ⟨Pj j y, h⟩ = (lam j : ℂ) • Pj j y := fun j y => by
    have hdom := Submodule.smul_mem _ (S.PsiAug j.1 y) (hspec_unst j.1 j.2).1.choose
    refine ⟨hdom, ?_⟩
    have heq : (⟨Pj j y, hdom⟩ : SemigroupReal.augDom D.ha) =
        S.PsiAug j.1 y • ⟨S.PhiAug j.1, (hspec_unst j.1 j.2).1.choose⟩ := Subtype.ext rfl
    rw [heq, map_smul, (hspec_unst j.1 j.2).1.choose_spec, smul_comm]; rfl
  constructor
  · intro ξ g
    set z : ℂ := Complex.I * (ξ : ℂ)
    have hz_eq : z = (ξ : ℂ) * Complex.I := mul_comm _ _
    have hz_neig : z ∈ nonEig S.augLinOp := by rw [hz_eq]; exact himag ξ
    have hzP : z + (refP ν β : ℂ) ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp only [z, Complex.add_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im,
        Complex.ofReal_im, mul_zero, sub_self, Complex.ofReal_re, zero_add, Complex.zero_re] at this
      linarith [S.hP_pos]
    have hint_sg := KernelIdent.integrable_semigroupKernel S.hresB hr₁_pos hcirc hspec_out
      (by linarith [D.ha] : 0 < a / 64) hlam_pos Pj (g, 0)
    have hae_eq : (fun t : ℝ => Complex.exp (-(z * (t : ℂ))) • S.splitKernel t (g, 0)) =ᵐ[volume]
        (fun t : ℝ => Complex.exp (-((ξ : ℂ) * (t : ℂ) * Complex.I)) •
          KernelIdent.semigroupKernel S.resB S.ωB S.θB c₁ r₁ lam Pj (g, 0) t) := by
      filter_upwards [(ae_iff.mpr (by simp) : ∀ᵐ t ∂volume, t ≠ (0 : ℝ))] with t ht
      rw [hsplit_eq (g, 0) t ht, hz_eq]
      congr 2; ring
    have hint_exp : Integrable (fun t : ℝ => Complex.exp (-((ξ : ℂ) * (t : ℂ) * Complex.I)) •
        KernelIdent.semigroupKernel S.resB S.ωB S.θB c₁ r₁ lam Pj (g, 0) t) := by
      have hcont_exp : Continuous (fun t : ℝ => Complex.exp (-((ξ : ℂ) * (t : ℂ) * Complex.I))) :=
        Complex.continuous_exp.comp (((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).neg)
      refine hint_sg.norm.mono'
        (hcont_exp.aestronglyMeasurable.smul hint_sg.aestronglyMeasurable)
        (Eventually.of_forall fun t => ?_)
      rw [norm_smul, Complex.norm_exp]; simp
    have hres_P : ∀ j : ι, S.resB ((ξ : ℂ) * Complex.I) * Pj j =
        ((ξ : ℂ) * Complex.I - (lam j : ℂ))⁻¹ • Pj j := fun j => by
      refine KernelIdent.resolvent_comp_of_eigen S.hresB.resolvent (heig_P j) (himag ξ) ?_
      intro h0
      have := congrArg Complex.re h0
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, Complex.ofReal_re] at this
      linarith [hlam_pos j]
    refine ⟨hint_exp.congr hae_eq.symm, ?_, fiveMode_resB_formula S hℓFa hz_neig hzP g⟩
    have hf := KernelIdent.fourier_semigroupKernel S.hresB hr₁_pos hcirc hspec_out
      (by linarith [D.ha] : 0 < a / 64) hlam_pos hsum (himag ξ) hres_P (g, 0)
    exact (integral_congr_ae hae_eq).trans (hf.trans (by rw [← hz_eq]))
  · intro t
    have hPsi_zero : ∀ j ∈ unstableModes, S.PsiAug j (-(refColAt ν β a), 1) = 0 := fun j hj => by
      rw [(hspec_unst j hj).2.2.2.1, map_neg, one_mul, neg_add_cancel]
    have hPst : S.projStable (-(refColAt ν β a), 1) = (-(refColAt ν β a), 1) := by
      unfold FiveModeData.projStable FiveModeData.projUnstable
      simp only [sub_apply, ContinuousLinearMap.id_apply, sum_apply,
        ContinuousLinearMap.smulRight_apply]
      have hsum0 : ∑ j ∈ unstableModes, S.PsiAug j (-(refColAt ν β a), 1) • S.PhiAug j = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [hPsi_zero j hj, zero_smul]
      rw [hsum0, sub_zero]
    unfold FiveModeData.splitKernel
    by_cases hpos : 0 < t
    · simp only [hpos, ↓reduceIte, hPst]
      obtain ⟨hdomF, heigF⟩ := hFa_eig
      have hDense : Dense ((SemigroupReal.augDom D.ha : Submodule ℂ (AugSpace a)) : Set (AugSpace a)) :=
        SemigroupReal.dense_prod_submodule (SemigroupReal.coupledDomain_dense D.ha) dense_univ
      have heigF' : S.augLinOp ⟨(-(refColAt ν β a), 1), hdomF⟩ = ((-refP ν β : ℝ) : ℂ) • (-(refColAt ν β a), 1) := by
        rw [Complex.ofReal_neg]; exact heigF
      have hsg := SemigroupReal.semigroup_eigen_of_sectorial S.hresB hDense
        ⟨(-(refColAt ν β a), 1), hdomF⟩ hpos.le heigF'
      change Sectorial.semigroup S.resB S.ωB S.θB t (-(refColAt ν β a), 1) = _
      rw [hsg, ← Complex.coe_algebraMap, algebraMap_smul]
      congr 2; ring
    · simp only [hpos, ↓reduceIte]
      split_ifs
      · have hsum0 : ∑ j ∈ unstableModes, (Real.exp (S.eig j * t) : ℂ) •
            (S.PsiAug j (-(refColAt ν β a), 1) • S.PhiAug j) = 0 :=
          Finset.sum_eq_zero fun j hj => by rw [hPsi_zero j hj, zero_smul, smul_zero]
        rw [hsum0, neg_zero]
      · rfl

set_option maxHeartbeats 1200000 in
/-- **Pointwise `t = -τ < 0` kernel identification & bound** (shared core for #30 and #36):
uses `fiveMode_aug_rieszP_eq_projUnstable` and `KernelIdent.kernel_ident_of_eigen` to identify
the Track A Fourier kernel `K` of `Need.artificialv4_fullkernel` with `S.splitKernel` at EVERY
`t ≠ 0` (and a.e.), transferring both the weighted moment bounds and the pointwise `t < 0`
observed bound. -/
theorem fimiv7_identification_and_pointwise_final_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData)
    (hArt : artificialv4_fullkernel_final PF C) :
    fimiv7_identification_full_final_statement PF C ∧
    ∃ (σ : ℝ) (Npt : PosPoly) (βstar : ℝ), 0 < σ ∧ βmin ≤ βstar ∧
      ∀ β (hβ : βmin ≤ β), βstar ≤ β →
        let a := refA ν β
        let P := refP ν β
        let D := PF.coupled β hβ
        let S := PF.five β hβ
        (∀ (g : H2Space a) (gu gv : ℝ → ℝ),
          Measurable gu → Measurable gv →
          IsPrepFinite P C.Jsp C.Kout gu gv →
          (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gu x : ℂ)) →
          (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (gv x : ℂ)) →
          ∀ τ > 0, S.augYNorm C.M (S.splitKernel (-τ) (g, 0)) ≤
            Npt.eval a * Real.exp (-(σ * a * τ)) / (P * τ) *
              prepFnNorm a P C.H C.Jsp C.Kout gu gv) ∧
        (∀ (h : HSpace a) (τ : ℝ), 0 < τ →
          S.augYNorm C.M (S.splitKernel (-τ) (R10.burnSource ν D.prof h, 0)) ≤
            Npt.eval a * Real.exp (-(σ * a * τ)) / τ * ‖h‖) := by
  obtain ⟨βspec, hβspec_ge, hspec⟩ := fimiv7_spectral_proved PF
  obtain ⟨βrp, hβrp_ge, hrp⟩ := fiveMode_aug_rieszP_eq_projUnstable PF
  obtain ⟨βFa, _hβFa1, hFa_ell⟩ := refColAt_ouRep_and_ell_eq_one PF.hwPin
  obtain ⟨σ, Npt, β₀, hσ_pos, hβ₀_ge, NqFam, hK_art⟩ := hArt
  set βstar : ℝ := max (max βspec βrp) (max βFa β₀)
  have hβstar_ge : βmin ≤ βstar :=
    le_trans hβ₀_ge (le_trans (le_max_right _ _) (le_max_right _ _))
  -- Common identification helper for any `β ≥ βstar` and `x : AugSpace a`
  have hident : ∀ β (hβ : βmin ≤ β), βstar ≤ β →
      let a := refA ν β
      let D := PF.coupled β hβ
      let S := PF.five β hβ
      ∀ (x : AugSpace a) (K : ℝ → AugSpace a),
        Integrable K →
        (∀ t ≠ 0, ContinuousAt K t) →
        (∀ ω' : ℝ, (∫ t : ℝ, Complex.exp (-((ω' : ℂ) * (t : ℂ) * Complex.I)) • K t) =
          S.resB ((ω' : ℂ) * Complex.I) x) →
        (∀ t ≠ 0, K t = S.splitKernel t x) ∧ K =ᵐ[volume] (fun t => S.splitKernel t x) := by
    intro β hβ hβs a D S x K hK hKcont hKF
    have hβ_spec : βspec ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβs
    have hβ_rp : βrp ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβs
    obtain ⟨_, _, _, hspec_unst⟩ := hspec β hβ hβ_spec
    obtain ⟨c₁, r₁, hr₁_pos, hcirc, hspec_out, himag, hPiB_eq, _, hsplit_eq⟩ := hrp β hβ hβ_rp
    let ι := {j : ModeIdx // j ∈ unstableModes}
    let lam : ι → ℝ := fun j => S.eig j.1
    let Pj : ι → AugSpace a →L[ℂ] AugSpace a := fun j => (S.PsiAug j.1).smulRight (S.PhiAug j.1)
    have hsum : rieszP S.resB c₁ r₁ = ∑ j : ι, Pj j := by
      rw [hPiB_eq]; unfold FiveModeData.projUnstable
      exact (Finset.sum_coe_sort unstableModes (fun j => (S.PsiAug j).smulRight (S.PhiAug j))).symm
    have heig_P : ∀ (j : ι) (y : AugSpace a), ∃ h : Pj j y ∈ SemigroupReal.augDom D.ha,
        S.augLinOp ⟨Pj j y, h⟩ = (lam j : ℂ) • Pj j y := fun j y => by
      have hdom := Submodule.smul_mem _ (S.PsiAug j.1 y) (hspec_unst j.1 j.2).1.choose
      refine ⟨hdom, ?_⟩
      have heq : (⟨Pj j y, hdom⟩ : SemigroupReal.augDom D.ha) =
          S.PsiAug j.1 y • ⟨S.PhiAug j.1, (hspec_unst j.1 j.2).1.choose⟩ := Subtype.ext rfl
      rw [heq, map_smul, (hspec_unst j.1 j.2).1.choose_spec, smul_comm]; rfl
    obtain ⟨hae, hpos, hneg⟩ := KernelIdent.kernel_ident_of_eigen S.hresB hr₁_pos hcirc hspec_out
      (by linarith [D.ha] : 0 < a / 64) himag (fun j => S.heig_pos j.1 j.2) hsum heig_P x hK hKF
    have hpt : ∀ t ≠ 0, K t = S.splitKernel t x := fun t ht => by
      rcases lt_or_gt_of_ne ht with hlt | hgt
      · rw [hneg t hlt (hKcont t ht)]
        unfold FiveModeData.splitKernel
        simp only [hlt, not_lt.mpr hlt.le, ↓reduceIte]
        refine congrArg Neg.neg ?_
        rw [← Finset.sum_coe_sort unstableModes]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [Pj, lam]
        rw [ContinuousLinearMap.smulRight_apply]
        have hsm : (Real.exp (S.eig j.1 * t) : ℂ) • (S.PsiAug j.1 x • S.PhiAug j.1) =
            Real.exp (S.eig j.1 * t) • (S.PsiAug j.1 x • S.PhiAug j.1) := by
          rw [← Complex.coe_algebraMap, algebraMap_smul]
        exact hsm.symm
      · rw [hpos t hgt (hKcont t ht)]
        unfold FiveModeData.splitKernel FiveModeData.augSemigroup FiveModeData.projStable
        simp only [hgt, ↓reduceIte]
        rw [hPiB_eq]; rfl
    have hae_split : K =ᵐ[volume] (fun t => S.splitKernel t x) := by
      filter_upwards [(ae_iff.mpr (by simp) : ∀ᵐ t ∂volume, t ≠ (0 : ℝ))] with t ht
      exact hpt t ht
    exact ⟨hpt, hae_split⟩
  refine ⟨⟨σ, βstar, hσ_pos, hβstar_ge, fun β hβ hβs => ?_, fun q => ⟨NqFam q, fun β hβ hβs => ?_⟩⟩,
    ⟨σ, Npt, βstar, hσ_pos, hβstar_ge, fun β hβ hβs => ?_⟩⟩
  · -- Parts 1 & 3 (100% unconditional via `ident_parts13_final_of`)
    have hβ_spec : βspec ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβs
    have hβ_rp : βrp ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβs
    have hβ_Fa : βFa ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβs
    obtain ⟨_, hFa_eig, _, hspec_unst⟩ := hspec β hβ hβ_spec
    obtain ⟨c₁, r₁, hr₁_pos, hcirc, hspec_out, himag, hPiB_eq, _, hsplit_eq⟩ := hrp β hβ hβ_rp
    exact ident_parts13_final_of (PF.five β hβ) hr₁_pos hcirc hspec_out himag hPiB_eq hsplit_eq
      hFa_eig hspec_unst (hFa_ell (PF.five β hβ) hβ_Fa).2.2.2
  · -- Part 2 (uniform `∀ q, ∃ Nq` moment bounds transferred via `hident`)
    have hβ_0 : β₀ ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβs
    obtain ⟨hK_prep, hK_burn⟩ := hK_art β hβ hβ_0
    constructor
    · intro g gu gv hgu hgv hfin h1g h2g
      obtain ⟨K, hK, hKcont, hKF, hKmom, _⟩ := hK_prep g gu gv hgu hgv hfin h1g h2g
      obtain ⟨_, hae⟩ := hident β hβ hβs (g, 0) K hK hKcont hKF
      obtain ⟨hiY, hiX, hbY, hbX⟩ := hKmom q
      have haeY : (fun t => |t| ^ q * Real.exp (σ * refA ν β * |t|) *
            (PF.five β hβ).augYNorm C.M (K t)) =ᵐ[volume]
          (fun t => |t| ^ q * Real.exp (σ * refA ν β * |t|) *
            (PF.five β hβ).augYNorm C.M ((PF.five β hβ).splitKernel t (g, 0))) := by
        filter_upwards [hae] with t ht; rw [ht]
      have haeX : (fun t => |t| ^ q * Real.exp (σ * refA ν β * |t|) * ‖(K t).1‖) =ᵐ[volume]
          (fun t => |t| ^ q * Real.exp (σ * refA ν β * |t|) *
            ‖((PF.five β hβ).splitKernel t (g, 0)).1‖) := by
        filter_upwards [hae] with t ht; rw [ht]
      exact ⟨hiY.congr haeY, hiX.congr haeX,
        by rwa [← integral_congr_ae haeY], by rwa [← integral_congr_ae haeX]⟩
    · intro h
      obtain ⟨K, hK, hKcont, hKF, hKmom, _⟩ := hK_burn h
      obtain ⟨_, hae⟩ := hident β hβ hβs (R10.burnSource ν (PF.coupled β hβ).prof h, 0) K hK hKcont hKF
      obtain ⟨hiY, hiX, hbY, hbX⟩ := hKmom q
      have haeY : (fun t => |t| ^ q * Real.exp (σ * refA ν β * |t|) *
            (PF.five β hβ).augYNorm C.M (K t)) =ᵐ[volume]
          (fun t => |t| ^ q * Real.exp (σ * refA ν β * |t|) *
            (PF.five β hβ).augYNorm C.M ((PF.five β hβ).splitKernel t
              (R10.burnSource ν (PF.coupled β hβ).prof h, 0))) := by
        filter_upwards [hae] with t ht; rw [ht]
      have haeX : (fun t => |t| ^ q * Real.exp (σ * refA ν β * |t|) * ‖(K t).1‖) =ᵐ[volume]
          (fun t => |t| ^ q * Real.exp (σ * refA ν β * |t|) *
            ‖((PF.five β hβ).splitKernel t (R10.burnSource ν (PF.coupled β hβ).prof h, 0)).1‖) := by
        filter_upwards [hae] with t ht; rw [ht]
      exact ⟨hiY.congr haeY, hiX.congr haeX,
        by rwa [← integral_congr_ae haeY], by rwa [← integral_congr_ae haeX]⟩
  · -- Pointwise `t = -τ < 0` bound transferred at EVERY `τ > 0` via `hident`!
    have hβ_0 : β₀ ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβs
    obtain ⟨hK_prep, hK_burn⟩ := hK_art β hβ hβ_0
    constructor
    · intro g gu gv hgu hgv hfin h1g h2g τ hτ
      obtain ⟨K, hK, hKcont, hKF, _, hKpt⟩ := hK_prep g gu gv hgu hgv hfin h1g h2g
      obtain ⟨hpt, _⟩ := hident β hβ hβs (g, 0) K hK hKcont hKF
      rw [← hpt (-τ) (neg_ne_zero.mpr hτ.ne')]
      exact hKpt τ hτ
    · intro h τ hτ
      obtain ⟨K, hK, hKcont, hKF, _, hKpt⟩ := hK_burn h
      obtain ⟨hpt, _⟩ := hident β hβ hβs (R10.burnSource ν (PF.coupled β hβ).prof h, 0) K hK hKcont hKF
      rw [← hpt (-τ) (neg_ne_zero.mpr hτ.ne')]
      exact hKpt τ hτ


/-- **Repaired `#30 fimiv7:identification` (uniform-in-`β` `_full` version, abstract `PF`)**. -/
theorem fimiv7_identification_full_final_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData)
    (hArt : artificialv4_fullkernel_final PF C) :
    fimiv7_identification_full_final_statement PF C :=
  (fimiv7_identification_and_pointwise_final_of PF C hArt).1

/-- **Repaired `#30 fimiv7:identification` (abstract `PF`)**. -/
theorem fimiv7_identification_final_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (C : CutsData)
    (hArt : artificialv4_fullkernel_final PF C) :
    fimiv7_identification_final_statement PF C :=
  fimiv7_identification_full_final_imp (fimiv7_identification_full_final_of PF C hArt)

/-! ### Specializations to `Φ.PF` -/

/-- **K3 Consumer (`fimiv7:reduced` for `Φ.PF`, paper line 26785)**:
valid on the full `canonEpsStar` window (no smaller diffusivity window needed). -/
theorem fimiv7_reduced_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) (C : CutsData) :
    fimiv7_reduced_final_statement Φ.PF C :=
  fimiv7_reduced_final_of Φ.PF C
    (frozenallv4_eig_loc_final Φ)
    (prelowv4_circle_final_proved Φ C)

/-- **K3 Consumer (`fimiv7:identification` uniform `_full` for `Φ.PF`, paper line 26165)**. -/
theorem fimiv7_identification_full_final {ν ε : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (hker : KernelWindow wPin ε) (hν : ν⁻¹ < 1 + ε) (C : CutsData) :
    fimiv7_identification_full_final_statement Φ.PF C :=
  fimiv7_identification_full_final_of Φ.PF C (hker.artFullVIIA hν C)

/-- **K3 Consumer (`fimiv7:identification` for `Φ.PF`, paper line 26165)**. -/
theorem fimiv7_identification_final {ν ε : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (hker : KernelWindow wPin ε) (hν : ν⁻¹ < 1 + ε) (C : CutsData) :
    fimiv7_identification_final_statement Φ.PF C :=
  fimiv7_identification_final_of Φ.PF C (hker.artFullVIIA hν C)

end ThermoBlowup.Dyn.Final.K
