import ThermoBlowup.FinC6
import ThermoBlowup.FinStmt2
import ThermoBlowup.DynVIIB2a
import Batteries.Tactic.OpenPrivate

/-!
# Lemma `rc9:tubeimplies` (b) with the constant `3/2`, and the tube at the initial time

Lemma `rc9:tubeimplies` (b) says that the tube conditions (P1)–(P5) imply
`sup_{I_M}|V| + a^{−1/4}‖√E V_u‖_X ≤ (3/2)Δ`. The formal statement `rc9_tubeimplies_final_statement` contains this in the
form (TI2), with the constant `2`, which is what Theorem `rc9:closure` uses. The sharper constant is proved here (`tube_strip_bound`).

The last sentence of Proposition `rc9:initialstate`, "(P1)–(P5) hold at `s₀`", is `initial_tube_of_initialstate`.
-/

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup.Dyn.Final

open ThermoBlowup ThermoBlowup.Dyn

open private xNorm_const_mul_C6 xNorm_add_le_C6 stripSupFn_const_mul_C6 stripSupFn_add_le_C6 y0FnNorm_const_mul_C6
  y0FnNorm_add_le_C6 cutVu_eq_filtWu_add_C6 cutVv_eq_filtWv_add_C6 bddAbove_const_mul_max_C6 bddAbove_add_max_C6
  integrableOn_add_sq_gw_C6_2 from ThermoBlowup.FinC6

set_option maxHeartbeats 1600000 in
/-- **Lemma `rc9:tubeimplies` (b).** At every time at which the constraint `d = 0` and the tube conditions (P1)–(P5) hold,
`sup_{I_M}|V| + a^{−1/4}‖√E V_u‖_X ≤ (3/2)Δ`. -/
theorem tube_strip_bound {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (χ : ℝ → ℝ)
    (sc : ShootingConstants) (hIn : Dyn.VIIC.Need.TubeImpliesInputs PF ρ sc.cuts χ)
    (hν1 : 2 / 3 < ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hpL : pExp ρ < ν⁻¹) (hχ : IsPhysCutoff sc.cuts.R χ)
    (hK2 : CutsK2 PF sc.cuts) {Ncent : PosPoly} {βcent : ℝ} (hMain : IsMainsecBound PF sc.cuts Ncent βcent)
    (hStepI : ∀ a ≥ 0, Ncent.eval a * (sc.Ps.recip a + sc.Pamp.recip a) ≤ 1 / 2) :
    ∃ βstar : ℝ, βmin ≤ βstar ∧
      ∀ (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (I : Set ℝ) (s : ℝ) (hβ : βmin ≤ y.β s),
        βstar ≤ y.β s → 1 < y.β s → Continuous (F (y.τ s)) → Continuous (T (y.τ s)) →
        (y.state s).gaugeG PF ρ χ F T hβ = 0 →
        TubeP1_P5On PF ρ χ sc F T y I s hβ →
        y0FnNorm ((y.state s).a ν) ((y.state s).P ν) sc.cuts.M (profEvalE ν (y.β s))
          ((y.state s).cutVu ν ρ χ F) ((y.state s).cutVv ν ρ χ T) ≤
          (3 / 2) * deltaScale sc.M0 ρ ((y.state s).a ν) (y.β s) := by
  obtain ⟨_, βt, hβt, hIn_prof, hIn_W, _⟩ := hIn hν1 hν2 hρ hpL hχ hK2
  refine ⟨max βt βcent, hβt.trans (le_max_left _ _), ?_⟩
  intro F T y I s hβ hβs hβ_gt1 hF_cont hT_cont hG0 hT
  have hβs_t : βt ≤ y.β s := (le_max_left _ _).trans hβs
  have hβs_cent : βcent ≤ y.β s := (le_max_right _ _).trans hβs
  have hMs := hMain.2 (y.β s) hβ hβs_cent
  have ha1 : 1 ≤ (y.state s).a ν := hMs.1
  have ha0 : 0 ≤ (y.state s).a ν := by linarith only [ha1]
  have hP2 : 2 ≤ (y.state s).P ν := hMs.2.2.2.2.2.1
  have hP_pos : 0 < (y.state s).P ν := by linarith only [hP2]
  have hβ_pos : 0 < y.β s := by linarith only [hβ_gt1]
  have hΔ_pos : 0 < deltaScale sc.M0 ρ ((y.state s).a ν) (y.β s) := by
    unfold deltaScale; exact mul_pos (sc.M0.eval_pos ha0) (Real.rpow_pos_of_pos hβ_pos _)
  have hP5 := (shootingY_mem_cube_iff PF hβ ha0 hP_pos hΔ_pos).mp hT.1
  have hP14 := (shootingPhiOn_le_one_iff PF hβ ha0 hP_pos hΔ_pos).mp hT.2
  have hInP := hIn_prof (y.β s) hβ hβs_t
  have hW_reg := hIn_W F T (y.state s) hβ hβs_t hF_cont hT_cont
  have hcs_reg := hInP.2 .weak (by simp [centralModes])
  have hca_reg := hInP.2 .amp (by simp [centralModes])
  set M₀ := sc.M0
  set Ps := sc.Ps
  set Pamp := sc.Pamp
  set C := sc.cuts
  set qs := (y.state s).modeQ PF ρ χ F T hβ .weak
  set qa := (y.state s).modeQ PF ρ χ F T hβ .amp
  set S := PF.five (y.β s) hβ
  set E := profEvalE ν (y.β s)
  set a := (y.state s).a ν
  set P := (y.state s).P ν
  have hB_sum := bddAbove_add_max_C6 (bddAbove_const_mul_max_C6 (c := qs) hcs_reg.1)
    (bddAbove_const_mul_max_C6 (c := qa) hca_reg.1)
  rw [cutVu_eq_filtWu_add_C6 PF hG0, cutVv_eq_filtWv_add_C6 PF hG0]
  have hms : AEStronglyMeasurable (fun x => √(E x) * (qs * S.chiU .weak x)) (volume.restrict (Ioi 0)) := by
    rw [show (fun x => √(E x) * (qs * S.chiU .weak x)) = fun x => qs * (√(E x) * S.chiU .weak x) by funext x; ring]
    exact hcs_reg.2.1.const_mul qs
  have hma : AEStronglyMeasurable (fun x => √(E x) * (qa * S.chiU .amp x)) (volume.restrict (Ioi 0)) := by
    rw [show (fun x => √(E x) * (qa * S.chiU .amp x)) = fun x => qa * (√(E x) * S.chiU .amp x) by funext x; ring]
    exact hca_reg.2.1.const_mul qa
  have hIs : IntegrableOn (fun x => (√(E x) * (qs * S.chiU .weak x)) ^ 2 * gw a x) (Ioi 0) := by
    rw [show (fun x => (√(E x) * (qs * S.chiU .weak x)) ^ 2 * gw a x) =
        fun x => qs ^ 2 * ((√(E x) * S.chiU .weak x) ^ 2 * gw a x) by funext x; ring]
    exact hcs_reg.2.2.const_mul (qs ^ 2)
  have hIa : IntegrableOn (fun x => (√(E x) * (qa * S.chiU .amp x)) ^ 2 * gw a x) (Ioi 0) := by
    rw [show (fun x => (√(E x) * (qa * S.chiU .amp x)) ^ 2 * gw a x) =
        fun x => qa ^ 2 * ((√(E x) * S.chiU .amp x) ^ 2 * gw a x) by funext x; ring]
    exact hca_reg.2.2.const_mul (qa ^ 2)
  have hm_sum : AEStronglyMeasurable (fun x => √(E x) * (qs * S.chiU .weak x + qa * S.chiU .amp x))
      (volume.restrict (Ioi 0)) := by
    rw [show (fun x => √(E x) * (qs * S.chiU .weak x + qa * S.chiU .amp x)) =
        fun x => √(E x) * (qs * S.chiU .weak x) + √(E x) * (qa * S.chiU .amp x) by funext x; ring]
    exact hms.add hma
  have hI_sum : IntegrableOn (fun x => (√(E x) * (qs * S.chiU .weak x + qa * S.chiU .amp x)) ^ 2 * gw a x) (Ioi 0) := by
    rw [show (fun x => (√(E x) * (qs * S.chiU .weak x + qa * S.chiU .amp x)) ^ 2 * gw a x) =
        fun x => (√(E x) * (qs * S.chiU .weak x) + √(E x) * (qa * S.chiU .amp x)) ^ 2 * gw a x by funext x; ring]
    exact integrableOn_add_sq_gw_C6_2 hms hma hIs hIa
  have hstep1 := y0FnNorm_add_le_C6 (by linarith only [ha1]) hW_reg.1 hB_sum hW_reg.2.1 hm_sum hW_reg.2.2 hI_sum
  have hstep2 := y0FnNorm_add_le_C6 (by linarith only [ha1])
    (bddAbove_const_mul_max_C6 (c := qs) hcs_reg.1) (bddAbove_const_mul_max_C6 (c := qa) hca_reg.1)
    hms hma hIs hIa
  rw [y0FnNorm_const_mul_C6, y0FnNorm_const_mul_C6] at hstep2
  have hys_bd : y0FnNorm a P C.M E (S.chiU .weak) (S.chiV .weak) ≤ Ncent.eval a / P := by
    rw [le_div_iff₀ hP_pos, mul_comm]; exact (hMs.2.2.2.2.2.2.1 .weak (by simp [centralModes])).1
  have hya_bd : y0FnNorm a P C.M E (S.chiU .amp) (S.chiV .amp) ≤ Ncent.eval a / P := by
    rw [le_div_iff₀ hP_pos, mul_comm]; exact (hMs.2.2.2.2.2.2.1 .amp (by simp [centralModes])).1
  have hqys : |qs| * y0FnNorm a P C.M E (S.chiU .weak) (S.chiV .weak) ≤
      Ncent.eval a * Ps.recip a * deltaScale M₀ ρ a (y.β s) := by
    calc |qs| * y0FnNorm a P C.M E (S.chiU .weak) (S.chiV .weak)
        ≤ (Ps.recip a * P * deltaScale M₀ ρ a (y.β s)) * (Ncent.eval a / P) :=
          mul_le_mul hP14.2.2.2.2.2 hys_bd
            (y0FnNorm_nonneg (by linarith only [ha1]) _ _ _ _ _)
            (mul_nonneg (mul_nonneg (Ps.recip_pos ha0).le hP_pos.le) hΔ_pos.le)
      _ = Ncent.eval a * Ps.recip a * deltaScale M₀ ρ a (y.β s) := by field_simp [hP_pos.ne']
  have hqya : |qa| * y0FnNorm a P C.M E (S.chiU .amp) (S.chiV .amp) ≤
      Ncent.eval a * Pamp.recip a * deltaScale M₀ ρ a (y.β s) := by
    calc |qa| * y0FnNorm a P C.M E (S.chiU .amp) (S.chiV .amp)
        ≤ (Pamp.recip a * P * deltaScale M₀ ρ a (y.β s)) * (Ncent.eval a / P) :=
          mul_le_mul hP5.2.2.2 hya_bd
            (y0FnNorm_nonneg (by linarith only [ha1]) _ _ _ _ _)
            (mul_nonneg (mul_nonneg (Pamp.recip_pos ha0).le hP_pos.le) hΔ_pos.le)
      _ = Ncent.eval a * Pamp.recip a * deltaScale M₀ ρ a (y.β s) := by field_simp [hP_pos.ne']
  have hSI := mul_le_mul_of_nonneg_right (hStepI a ha0) hΔ_pos.le
  have hdist : Ncent.eval a * (Ps.recip a + Pamp.recip a) * deltaScale M₀ ρ a (y.β s) =
      Ncent.eval a * Ps.recip a * deltaScale M₀ ρ a (y.β s) +
      Ncent.eval a * Pamp.recip a * deltaScale M₀ ρ a (y.β s) := by ring
  have hW_y0 : y0FnNorm a P C.M E ((y.state s).filtWu PF ρ χ F T hβ)
      ((y.state s).filtWv PF ρ χ F T hβ) ≤ deltaScale M₀ ρ a (y.β s) := hP14.2.1
  have hstep1' : y0FnNorm a P C.M E
      (fun x => (y.state s).filtWu PF ρ χ F T hβ x + (qs * S.chiU .weak x + qa * S.chiU .amp x))
      (fun x => (y.state s).filtWv PF ρ χ F T hβ x + (qs * S.chiV .weak x + qa * S.chiV .amp x)) ≤
      y0FnNorm a P C.M E ((y.state s).filtWu PF ρ χ F T hβ) ((y.state s).filtWv PF ρ χ F T hβ) +
      y0FnNorm a P C.M E (fun x => qs * S.chiU .weak x + qa * S.chiU .amp x)
        (fun x => qs * S.chiV .weak x + qa * S.chiV .amp x) := hstep1
  have hstep2' : y0FnNorm a P C.M E (fun x => qs * S.chiU .weak x + qa * S.chiU .amp x)
        (fun x => qs * S.chiV .weak x + qa * S.chiV .amp x) ≤
      |qs| * y0FnNorm a P C.M E (S.chiU .weak) (S.chiV .weak) +
      |qa| * y0FnNorm a P C.M E (S.chiU .amp) (S.chiV .amp) := hstep2
  change y0FnNorm a P C.M E
      (fun x => (y.state s).filtWu PF ρ χ F T hβ x + (qs * S.chiU .weak x + qa * S.chiU .amp x))
      (fun x => (y.state s).filtWv PF ρ χ F T hβ x + (qs * S.chiV .weak x + qa * S.chiV .amp x)) ≤
      3 / 2 * deltaScale M₀ ρ a (y.β s)
  linarith only [hstep1', hstep2', hW_y0, hqys, hqya, hSI, hdist]

set_option maxHeartbeats 1600000 in
/-- **Proposition `rc9:initialstate`, last sentence.** For `β₀` large and every `θ ∈ 𝒬` the tube conditions (P1)–(P5)
hold at the initial time (here `s₀ = 0`). -/
theorem initial_tube_of_initialstate {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) (hI : rc9_initialstate_final_statement PF ρ C χ) :
  2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ → CutsK2 PF C →
  ∀ (Ncent : PosPoly) (βcent : ℝ), IsMainsecBound PF C Ncent βcent →
  ∀ (sc : ShootingConstants),
    sc.cuts = C →
    (∀ a ≥ 0, Ncent.eval a * (sc.Ps.recip a + sc.Pamp.recip a) ≤ 1 / 2) →
    (∀ a ≥ 0, Ncent.eval a * sc.Pf.recip a ≤ 1 / 4) →
    (∀ a ≥ 0, 4 * a + 4 ≤ sc.Nc.eval a) →
    1 ≤ sc.Xstar.coeff 0 →
    ∃ βstar : ℝ, βmin ≤ βstar ∧
      ∀ (β₀ K₀ : ℝ) (hβ₀ : βmin ≤ β₀),
        βstar ≤ β₀ → C.Kminus ≤ K₀ → K₀ ≤ C.Kplus →
        ∀ (αOf : (Fin 4 → ℝ) → (Fin 4 → ℝ)),
          (∀ θ ∈ cube 4, InAlphaRange ρ sc.M0 sc.Pf sc.Pamp (refA ν β₀) (refP ν β₀) β₀ (αOf θ)) →
          (∀ θ ∈ cube 4,
            let Fconst := fun (_ : ℝ) X => familyF0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ) X
            let Tconst := fun (_ : ℝ) X => familyT0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ) X
            let y₀ := initStateOfAlpha PF β₀ K₀ hβ₀ (αOf θ)
            let k₀ := pinFnAt wPin ν β₀
              (y₀.remRu PF ρ χ Fconst Tconst hβ₀) (y₀.remRv PF ρ χ Fconst Tconst hβ₀)
            let y₀m : ChartState := ⟨β₀, K₀, familyH0 PF β₀ hβ₀ (αOf θ), k₀, 0⟩
            shootingY PF ρ χ sc Fconst Tconst y₀m hβ₀ = θ) →
          ∀ (θ : Fin 4 → ℝ) (_hθ : θ ∈ cube 4) (F T : ℝ → ℝ → ℝ) (τmax : ℝ)
            (y : ChartTraj) (s₁ : ℝ) (hβ0_eq : y.β 0 = β₀),
            let F₀ := familyF0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ)
            let T₀ := familyT0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ)
            ChartCtx ν ρ F₀ T₀ τmax F T y 0 s₁ →
            y.IsChartTrajOn' PF ρ χ βmin K₀ (τmax : EReal) F T 0 (Icc 0 s₁) →
            y.K 0 = K₀ → y.h 0 = familyH0 PF β₀ hβ₀ (αOf θ) → y.τ 0 = 0 →
            y.k 0 = pinFnAt wPin ν β₀
              ((y.state 0).remRu PF ρ χ F T (by change βmin ≤ y.β 0; rw [hβ0_eq]; exact hβ₀))
              ((y.state 0).remRv PF ρ χ F T (by change βmin ≤ y.β 0; rw [hβ0_eq]; exact hβ₀)) →
            (∀ hβ : βmin ≤ y.β 0, TubeP1_P5On PF ρ χ sc F T y (Icc 0 s₁) 0 hβ) := by
  intro hν1 hν2 hρ hp hχ hK2 Ncent βcent hMain sc hsc h1 h2 h3 h4
  obtain ⟨Ninit, βstar, hβ, hall⟩ := hI hν1 hν2 hρ hp hχ hK2 Ncent βcent hMain sc hsc h1 h2 h3 h4
  have hν12 : 1 / 2 ≤ ν := by linarith only [hν1]
  have hp1 : 1 < pExp ρ := VIIB.pExp_gt_one hρ
  have hp2 : pExp ρ ≤ 2 := by
    have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
    unfold pExp; rw [div_le_iff₀ (by linarith only [hρ2])]; linarith only [hρ2]
  obtain ⟨βsm, hsm⟩ := VIIB.eventually_poly_rpow_neg_le hν12 hν2 one_pos sc.M0.pos_zero sc.Ps
  obtain ⟨βsc, _, hscale⟩ := VIIB.ref_profile_scales hν12 hν2
  refine ⟨max βstar (max βsm βsc), hβ.trans (le_max_left _ _),
    fun β₀ K₀ hβ₀ h5 h6 h7 αOf h8 h9 θ hθ F T τmax y s₁ hβ0 hctx htr hK hH hT hk hβ' => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, _⟩ :=
    hall β₀ K₀ hβ₀ ((le_max_left _ _).trans h5) h6 h7 αOf h8 h9 θ hθ F T τmax y s₁ hβ0 hctx htr hK hH hT hk hβ'
  have hs := hscale (y.β 0) (by rw [hβ0]; exact ((le_max_right _ _).trans (le_max_right _ _)).trans h5)
  have hs2 := hsm (y.β 0) (by rw [hβ0]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans h5)
  have hβ1 : 1 < y.β 0 := hctx.β_gt_one 0 (left_mem_Icc.mpr hctx.s₀_lt_s₁.le)
  have hβpos : 0 < y.β 0 := by linarith only [hβ1]
  have ha0 : 0 ≤ (y.state 0).a ν := by
    have : 50000 ≤ (y.state 0).a ν := hs.1
    linarith only [this]
  have hP8 : (10 : ℝ) ^ 8 ≤ (y.state 0).P ν := hs.2.2.2.2.1
  have hP0 : 0 < (y.state 0).P ν := by linarith only [hP8]
  have hPβ : y.β 0 ≤ (y.state 0).P ν := hs.2.2.2.2.2.1
  have hbr : 0 < y.β 0 ^ (1 - pExp ρ) := Real.rpow_pos_of_pos hβpos _
  have hΔ : 0 < deltaScale sc.M0 ρ ((y.state 0).a ν) (y.β 0) := mul_pos (sc.M0.eval_pos ha0) hbr
  refine ⟨by rw [a6]; exact hθ, (shootingPhiOn_le_one_iff PF hβ' ha0 hP0 hΔ).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · refine a9.trans ?_
    have := mul_nonneg (sc.Nc.eval_nonneg ha0) hΔ.le
    linarith only [this]
  · rw [hsc]; refine a1.trans ?_; linarith only [hΔ]
  · refine a2.trans ?_; linarith only [hΔ]
  · rw [a3, abs_zero]; exact hΔ.le
  · refine a4.trans ?_
    have hS : 0 ≤ ambientS ((y.state 0).P ν) (deltaScale sc.M0 ρ ((y.state 0).a ν) (y.β 0)) := by
      unfold ambientS; positivity
    have := mul_nonneg (sc.Xstar.eval_nonneg ha0) hS
    linarith only [this]
  · refine a5.trans ?_
    have hPs : 0 < sc.Ps.eval ((y.state 0).a ν) := sc.Ps.eval_pos ha0
    have e1 : (y.state 0).P ν ^ (-C.H0) ≤ y.β 0 ^ (-(8 : ℝ)) := by
      calc (y.state 0).P ν ^ (-C.H0) ≤ (y.state 0).P ν ^ (-(8 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hP8]) (by linarith only [C.hH0])
        _ ≤ y.β 0 ^ (-(8 : ℝ)) := by
            rw [Real.rpow_neg hP0.le, Real.rpow_neg hβpos.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hβpos _) (Real.rpow_le_rpow hβpos.le hPβ (by norm_num))
    have e2 : sc.Ps.eval ((y.state 0).a ν) * y.β 0 ^ (-(8 : ℝ)) ≤ sc.M0.coeff 0 * y.β 0 ^ (-(7 : ℝ)) := by
      have hsplit : y.β 0 ^ (-(8 : ℝ)) = y.β 0 ^ (-(1 : ℝ)) * y.β 0 ^ (-(7 : ℝ)) := by
        rw [← Real.rpow_add hβpos]; norm_num
      rw [hsplit, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hs2 (Real.rpow_nonneg hβpos.le _)
    have e3 : y.β 0 ^ (-(7 : ℝ)) ≤ (y.state 0).P ν * y.β 0 ^ (1 - pExp ρ) := by
      have f1 : y.β 0 ^ (-(7 : ℝ)) ≤ y.β 0 ^ (1 - pExp ρ) :=
        Real.rpow_le_rpow_of_exponent_le hβ1.le (by linarith only [hp2])
      exact f1.trans (le_mul_of_one_le_left hbr.le (by linarith only [hP8]))
    have e4 : sc.M0.coeff 0 * ((y.state 0).P ν * y.β 0 ^ (1 - pExp ρ)) ≤
        (y.state 0).P ν * deltaScale sc.M0 ρ ((y.state 0).a ν) (y.β 0) := by
      unfold deltaScale
      have := mul_le_mul_of_nonneg_right (sc.M0.eval_ge_const ha0) (mul_nonneg hP0.le hbr.le)
      linarith only [this]
    unfold PosPoly.recip
    rw [mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hPs]
    calc (y.state 0).P ν ^ (-C.H0) * sc.Ps.eval ((y.state 0).a ν)
        ≤ sc.Ps.eval ((y.state 0).a ν) * y.β 0 ^ (-(8 : ℝ)) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left e1 hPs.le
      _ ≤ sc.M0.coeff 0 * y.β 0 ^ (-(7 : ℝ)) := e2
      _ ≤ sc.M0.coeff 0 * ((y.state 0).P ν * y.β 0 ^ (1 - pExp ρ)) := mul_le_mul_of_nonneg_left e3 sc.M0.pos_zero.le
      _ ≤ _ := e4

end ThermoBlowup.Dyn.Final
