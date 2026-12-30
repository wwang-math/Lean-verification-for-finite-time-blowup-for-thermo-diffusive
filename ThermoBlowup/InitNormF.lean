import ThermoBlowup.InitNormE

/-!
# Proposition `rc9:initialstate`: `‖W₀‖_{Y₀} ≤ Δ₀/8` and `‖R₀‖_{X²} ≤ ½𝒮₀` at the datum
-/

open Set Filter Topology MeasureTheory
open scoped Real

namespace ThermoBlowup.Datum

open ThermoBlowup.Dyn ThermoBlowup.DynCold ThermoBlowup.ChartC1 ThermoBlowup.Terminal ThermoBlowup.Dyn.Final
open ThermoBlowup.Exact

lemma decomp_alg {a0 a1 a2 c1 c2 cf k1 k2 kf l p1 p2 pf Fa q W : ℝ}
    (h : W = a0 * (p1 - k1 * Fa) + a1 * (p2 - k2 * Fa) + a2 * (pf - kf * Fa) -
      (a0 * (c1 - k1) + a1 * (c2 - k2) + a2 * (cf - kf) + l) * Fa + q) :
    W = a0 * (p1 - c1 * Fa) + a1 * (p2 - c2 * Fa) + a2 * (pf - cf * Fa) + (q + -l * Fa) := by rw [h]; ring

lemma decomp_alg2 {a0 a1 a2 c1 c2 cf k1 k2 kf l p1 p2 pf Fa q W k R : ℝ}
    (h : W = a0 * (p1 - k1 * Fa) + a1 * (p2 - k2 * Fa) + a2 * (pf - kf * Fa) -
      (a0 * (c1 - k1) + a1 * (c2 - k2) + a2 * (cf - kf) + l) * Fa + q)
    (hk : k = a0 * k1 + a1 * k2 + a2 * kf + (a0 * (c1 - k1) + a1 * (c2 - k2) + a2 * (cf - kf) + l))
    (hR : R = W + k * Fa) : R = a0 * p1 + a1 * p2 + a2 * pf + q := by rw [hR, h, hk]; ring

/-- The exact decomposition of the filtered field and of the remainder at the datum. -/
theorem datum_decomp {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) {ρ : ℕ} (hρ : 2 ≤ ρ) (hp : pExp ρ < ν⁻¹)
    (C : CutsData) {χ : ℝ → ℝ} (hχ : IsPhysCutoff C.R χ) (hFam : uc8_familylemma_statement' Φ.PF ρ C χ)
    (M₀ Pf Pamp : PosPoly) (hPf : 1 ≤ Pf.coeff 0) (hPamp : 1 ≤ Pamp.coeff 0) :
    ∀ᶠ β₀ in atTop, ∀ hβ₀ : Φ.β₁ ≤ β₀, ∀ K₀, C.Kminus ≤ K₀ → K₀ ≤ C.Kplus → ∀ α : Fin 4 → ℝ,
      InAlphaRange ρ M₀ Pf Pamp (refA ν β₀) (Dyn.refP ν β₀) β₀ α → ∀ (k : ℝ) (y : ChartState) (F T : ℝ → ℝ → ℝ),
      y = yD Φ.PF K₀ hβ₀ α k → (F = fun _ X => familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X) →
      (T = fun _ X => familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X) →
      k = pinFnAt wPin ν β₀ ((initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α).remRu Φ.PF ρ χ F T hβ₀)
        ((initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α).remRv Φ.PF ρ χ F T hβ₀) → ∀ hβ : Φ.β₁ ≤ y.β, ∃ u0 v0 qu qv : ℝ → ℝ,
      (u0 = fun x => y.augUu ν ρ χ F x - (α 0 * (Φ.PF.five β₀ hβ₀).phiU .frame1 x + α 1 * (Φ.PF.five β₀ hβ₀).phiU .frame2 x +
          α 2 * (Φ.PF.five β₀ hβ₀).phiU .fast x + α 3 * (Φ.PF.five β₀ hβ₀).phiU .amp x)) ∧
      (v0 = fun x => y.augUv ν ρ χ T x - (α 0 * (Φ.PF.five β₀ hβ₀).phiV .frame1 x + α 1 * (Φ.PF.five β₀ hβ₀).phiV .frame2 x +
          α 2 * (Φ.PF.five β₀ hβ₀).phiV .fast x + α 3 * (Φ.PF.five β₀ hβ₀).phiV .amp x)) ∧
      (qu = fun x => u0 x - (Φ.PF.five β₀ hβ₀).psiFn .weak u0 v0 * (Φ.PF.five β₀ hβ₀).phiU .weak x -
          (Φ.PF.five β₀ hβ₀).psiFn .amp u0 v0 * (Φ.PF.five β₀ hβ₀).phiU .amp x) ∧
      (qv = fun x => v0 x - (Φ.PF.five β₀ hβ₀).psiFn .weak u0 v0 * (Φ.PF.five β₀ hβ₀).phiV .weak x -
          (Φ.PF.five β₀ hβ₀).psiFn .amp u0 v0 * (Φ.PF.five β₀ hβ₀).phiV .amp x) ∧
      IsNegligible Φ.PF C β₀ u0 v0 ∧ IsNegligible Φ.PF C β₀ qu qv ∧
      (∀ x, y.filtWu Φ.PF ρ χ F T hβ x = α 0 * (Φ.PF.five β₀ hβ₀).chiU .frame1 x + α 1 * (Φ.PF.five β₀ hβ₀).chiU .frame2 x +
        α 2 * (Φ.PF.five β₀ hβ₀).chiU .fast x + (qu x + -(pinFnAt wPin ν β₀ qu qv) * refFaU ν β₀ x)) ∧
      (∀ x, y.filtWv Φ.PF ρ χ F T hβ x = α 0 * (Φ.PF.five β₀ hβ₀).chiV .frame1 x + α 1 * (Φ.PF.five β₀ hβ₀).chiV .frame2 x +
        α 2 * (Φ.PF.five β₀ hβ₀).chiV .fast x + (qv x + -(pinFnAt wPin ν β₀ qu qv) * refFaV ν β₀ x)) ∧
      (∀ x, y.remRu Φ.PF ρ χ F T hβ x = α 0 * (Φ.PF.five β₀ hβ₀).phiU .frame1 x + α 1 * (Φ.PF.five β₀ hβ₀).phiU .frame2 x +
        α 2 * (Φ.PF.five β₀ hβ₀).phiU .fast x + qu x) ∧
      (∀ x, y.remRv Φ.PF ρ χ F T hβ x = α 0 * (Φ.PF.five β₀ hβ₀).phiV .frame1 x + α 1 * (Φ.PF.five β₀ hβ₀).phiV .frame2 x +
        α 2 * (Φ.PF.five β₀ hβ₀).phiV .fast x + qv x) := by
  obtain ⟨Nb, Ninit, β₆, hβ₆, h6⟩ := hFam Φ.two_thirds_lt Φ.hν2 hρ hp hχ M₀ Pf Pamp hPf hPamp
  filter_upwards [eventually_ge_atTop β₆] with β₀ q6 hβ₀ K₀ hK1 hK2' α hα k y F T hy hF hT hk hβ
  obtain ⟨-, -, -, -, -, hbox, -⟩ := h6 β₀ K₀ hβ₀ q6 hK1 hK2'
  obtain ⟨-, -, -, n1, n2, -, w1, w2, hkk, -⟩ := hbox α hα
  subst hF hT hk hy
  refine ⟨_, _, _, _, rfl, rfl, rfl, rfl, n1, n2, ?_, ?_, ?_, ?_⟩
  · intro x
    unfold FiveModeData.chiU
    exact decomp_alg (w1 x)
  · intro x
    unfold FiveModeData.chiV
    exact decomp_alg (w2 x)
  · intro x
    refine decomp_alg2 (w1 x) hkk ?_
    unfold ChartState.filtWu
    exact (sub_add_cancel _ _).symm
  · intro x
    refine decomp_alg2 (w2 x) hkk ?_
    unfold ChartState.filtWv
    exact (sub_add_cancel _ _).symm

/-- The bookkeeping of the `Y₀` bound. -/
lemma y0_arith {Δ P Db Nc w a0 a1 a2 bf rf nc e7 : ℝ} (hΔ : 0 ≤ Δ) (hP : 0 < P) (hNc : 0 ≤ Nc) (hw : 0 ≤ w)
    (h0 : |a0| ≤ 2 * Db) (h1 : |a1| ≤ 2 * Db) (h2 : |a2| ≤ 2 * rf * Δ / P) (hrf : 0 ≤ rf) (hbf0 : 0 ≤ bf)
    (hbf : 8 * bf ≤ nc * P) (hnr : nc * rf ≤ 1 / 4) (hsm : Db * (Nc * w) ≤ Δ / 128) (he : e7 ≤ Δ / 32) :
    |a0| * (Nc * w) + |a1| * (Nc * w) + |a2| * bf + e7 ≤ Δ / 8 := by
  have hNw : 0 ≤ Nc * w := mul_nonneg hNc hw
  have k0 := mul_le_mul_of_nonneg_right h0 hNw
  have k1 := mul_le_mul_of_nonneg_right h1 hNw
  have k2 : |a2| * bf ≤ Δ / 16 := by
    calc |a2| * bf ≤ 2 * rf * Δ / P * (nc * P / 8) :=
          mul_le_mul h2 (by linarith) hbf0 (div_nonneg (mul_nonneg (mul_nonneg two_pos.le hrf) hΔ) hP.le)
      _ = Δ / 4 * (nc * rf) := by field_simp; ring
      _ ≤ Δ / 4 * (1 / 4) := mul_le_mul_of_nonneg_left hnr (by linarith)
      _ = _ := by ring
  linarith

/-- The bookkeeping of the `X²` bound. -/
lemma x2_arith {Δ P Db Nc a0 a1 a2 e8 : ℝ} (hΔ : 0 ≤ Δ) (hP : 1 ≤ P) (hNc : 0 ≤ Nc) (hDb : Db ≤ Δ)
    (h0 : |a0| ≤ 2 * Db) (h1 : |a1| ≤ 2 * Db) (h2 : |a2| ≤ 2 * Δ / P) (hs : 64 * Nc + 1 ≤ √P * Δ) (he : e8 ≤ Δ / 4) :
    |a0| * (Nc * √P) + |a1| * (Nc * √P) + |a2| * (Nc * P) + e8 ≤ 1 / 2 * (Δ + P * Δ ^ 2) := by
  have hP0 : 0 < P := by linarith
  have hsq : 1 ≤ √P := Real.one_le_sqrt.mpr hP
  have hsP : √P * √P = P := Real.mul_self_sqrt hP0.le
  have hNs : 0 ≤ Nc * √P := mul_nonneg hNc (Real.sqrt_nonneg _)
  have k0 : |a0| * (Nc * √P) ≤ 2 * Δ * (Nc * √P) := mul_le_mul_of_nonneg_right (by linarith) hNs
  have k1 : |a1| * (Nc * √P) ≤ 2 * Δ * (Nc * √P) := mul_le_mul_of_nonneg_right (by linarith) hNs
  have k2 : |a2| * (Nc * P) ≤ 2 * Δ * Nc := by
    calc |a2| * (Nc * P) ≤ 2 * Δ / P * (Nc * P) := mul_le_mul_of_nonneg_right h2 (mul_nonneg hNc hP0.le)
      _ = _ := by field_simp
  have k3 : 2 * Δ * Nc ≤ 2 * Δ * (Nc * √P) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hNc hsq) (by linarith)
  have hsD : 0 ≤ √P * Δ := mul_nonneg (Real.sqrt_nonneg _) hΔ
  have k4 : 64 * (Δ * (Nc * √P)) ≤ P * Δ ^ 2 := by
    calc 64 * (Δ * (Nc * √P)) = 64 * Nc * (√P * Δ) := by ring
      _ ≤ √P * Δ * (√P * Δ) := mul_le_mul_of_nonneg_right (by linarith) hsD
      _ = √P * √P * Δ ^ 2 := by ring
      _ = P * Δ ^ 2 := by rw [hsP]
  have k5 : 0 ≤ Δ * (Nc * √P) := mul_nonneg hΔ hNs
  linarith

set_option maxHeartbeats 2000000 in
/-- **The size of the datum in the output norms**: `‖W₀‖_{Y₀} ≤ Δ₀/8` and `‖R₀‖_{X²} ≤ ½𝒮₀`. -/
theorem datum_WR {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) (hF : FinalColumns Φ.PF) {ρ : ℕ} (hρ : 2 ≤ ρ)
    (hp : pExp ρ < ν⁻¹) (C : CutsData) {χ : ℝ → ℝ} (hχ : IsPhysCutoff C.R χ) (hK2 : CutsK2 Φ.PF C)
    (hAdm : rc9_admissible_statement' Φ.PF ρ C χ) (hFam : uc8_familylemma_statement' Φ.PF ρ C χ)
    (M₀ Pf Pamp : PosPoly) (hPf : 1 ≤ Pf.coeff 0) (hPamp : 1 ≤ Pamp.coeff 0) {Ncent : PosPoly} {βcent : ℝ}
    (hMain : IsMainsecBound Φ.PF C Ncent βcent) (hiii : ∀ a ≥ 0, Ncent.eval a * Pf.recip a ≤ 1 / 4) :
    ∀ᶠ β₀ in atTop, ∀ hβ₀ : Φ.β₁ ≤ β₀, ∀ K₀, C.Kminus ≤ K₀ → K₀ ≤ C.Kplus → ∀ α : Fin 4 → ℝ,
      InAlphaRange ρ M₀ Pf Pamp (refA ν β₀) (Dyn.refP ν β₀) β₀ α → ∀ (k : ℝ) (y : ChartState) (F T : ℝ → ℝ → ℝ),
      y = yD Φ.PF K₀ hβ₀ α k → (F = fun _ X => familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X) →
      (T = fun _ X => familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X) →
      k = pinFnAt wPin ν β₀ ((initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α).remRu Φ.PF ρ χ F T hβ₀)
        ((initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α).remRv Φ.PF ρ χ F T hβ₀) → ∀ hβ : Φ.β₁ ≤ y.β,
      y0FnNorm (refA ν β₀) (Dyn.refP ν β₀) C.M (profEvalE ν β₀) (y.filtWu Φ.PF ρ χ F T hβ) (y.filtWv Φ.PF ρ χ F T hβ) ≤
        deltaScale M₀ ρ (refA ν β₀) β₀ / 8 ∧
      x2Norm (refA ν β₀) (y.remRu Φ.PF ρ χ F T hβ) (y.remRv Φ.PF ρ χ F T hβ) ≤
        1 / 2 * ambientS (Dyn.refP ν β₀) (deltaScale M₀ ρ (refA ν β₀) β₀) := by
  have hν := hνI Φ
  have hν0 : 0 < ν := by linarith [hν.1]
  have hp32 : pExp ρ < 3 / 2 := by
    refine hp.trans ?_
    rw [inv_lt_comm₀ hν0 (by norm_num)]
    linarith [Φ.two_thirds_lt]
  have hω : 0 < omega0 ρ := by
    have := (pExp_nat_bounds hρ).1
    unfold omega0; linarith
  obtain ⟨Nc, h1⟩ := ev_columns Φ hF C.M (κ := omega0 ρ / 2) (by linarith)
  obtain ⟨Ne, h2⟩ := datum_err Φ hρ hp C hχ hK2 hAdm M₀ Pf Pamp hPf hPamp
  obtain ⟨β₆, -, h6⟩ := columns_contDiff Φ.PF
  obtain ⟨β₇, h7⟩ := refFa_memLp hν
  obtain ⟨β₈, -, h8⟩ := VIIA.profEvalE_and_profF_global_upper
  filter_upwards [h1, h2, datum_decomp Φ hρ hp C hχ hFam M₀ Pf Pamp hPf hPamp, eventually_ge_atTop βcent,
    eventually_ge_atTop β₆, eventually_gt_atTop β₇, eventually_ge_atTop β₈, ev_scales hν,
    ev_poly hν Nc (κ := omega0 ρ / 2) (η := 1 / 128) (by linarith) (by norm_num),
    ev_deltaScale hν hρ M₀ (PosPoly.const 1 one_pos) (η := 1) one_pos,
    ev_Pinv_delta hν (by linarith : pExp ρ < 2) M₀ (Ne.add (PosPoly.const 1 one_pos)) (η := 1 / 32) (by norm_num),
    ev_sqrtP_delta hν hp32 M₀ (((PosPoly.const 64 (by norm_num)).mul Nc).add (PosPoly.const 1 one_pos))]
    with β₀ q1 q2 q3 q4 q6 q7 q8 ⟨s1, s2, s3, _, s5, _⟩ q9 ⟨d0, _⟩ q10 q11 hβ₀ K₀ hK1 hK2' α hα k y F T hy hF' hT hk hβ
  have ha0 : 0 ≤ refA ν β₀ := by linarith
  have ha1 : 1 ≤ refA ν β₀ := by linarith
  have hapos : 0 < refA ν β₀ := by linarith
  have hβ0 : 0 < β₀ := by linarith
  have hP1 : 1 ≤ Dyn.refP ν β₀ := by linarith
  have hP0 : 0 < Dyn.refP ν β₀ := by linarith
  obtain ⟨hfr, -, -, hφf⟩ := q1 hβ₀
  obtain ⟨-, -, g1, g2⟩ := hfr .frame1 (by simp [frameModes])
  obtain ⟨-, -, g3, g4⟩ := hfr .frame2 (by simp [frameModes])
  obtain ⟨-, -, -, -, -, -, -, hfast⟩ := hMain.2 β₀ hβ₀ q4
  obtain ⟨u0, v0, qu, qv, e1, e2, e3, e4, n1, n2, w1, w2, r1, r2⟩ := q3 hβ₀ K₀ hK1 hK2' α hα k y F T hy hF' hT hk hβ
  obtain ⟨bq, bg⟩ := q2 hβ₀ K₀ hK1 hK2' α hα k y F T hy hF' hT u0 v0 qu qv e1 e2 e3 e4 n1 n2
  obtain ⟨c1, c2, -, -, hcol⟩ := h6 β₀ hβ₀ q6
  obtain ⟨hE1, -⟩ := h8 ν hν β₀ q8
  have hE : Continuous (profEvalE ν β₀) := Real.continuous_exp.comp c2.continuous
  have hE1' : ∀ x, 0 ≤ x → 0 ≤ profEvalE ν β₀ x ∧ profEvalE ν β₀ x ≤ Real.exp 10 * Dyn.refP ν β₀ ^ 2 := fun x hx =>
    ⟨(hE1 x hx).1.le, (hE1 x hx).2⟩
  obtain ⟨f1, f2, -, -⟩ := h7 β₀ q7 (refA ν β₀) hapos
  have nc := Nc.eval_nonneg ha0
  have ne := Ne.eval_nonneg ha0
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = deltaScale M₀ ρ (refA ν β₀) β₀ := ⟨_, rfl⟩
  obtain ⟨a0, a1, a2, -⟩ := hα
  rw [← hΔ] at a0 a1 a2 d0 q10 q11 ⊢
  -- the columns in `Y₀`
  have hχY : ∀ j : ModeIdx, ∀ B : ℝ, y0FnNorm (refA ν β₀) (Dyn.refP ν β₀) C.M (profEvalE ν β₀) ((Φ.PF.five β₀ hβ₀).chiU j)
      ((Φ.PF.five β₀ hβ₀).chiV j) ≤ B → YB (refA ν β₀) (Dyn.refP ν β₀) C.M (profEvalE ν β₀) ((Φ.PF.five β₀ hβ₀).chiU j)
      ((Φ.PF.five β₀ hβ₀).chiV j) B := by
    intro j B hB
    refine ⟨(hcol j).2.2.1.continuous, (hcol j).2.2.2.continuous, ?_, hB⟩
    refine sqrtE_l2 hP0 hE hE1' (hcol j).2.2.1.continuous ?_
    refine l2_congr (l2_add (VI.memLp_phiUV (Φ.PF.five β₀ hβ₀) j).1 (l2_smul (-(Φ.PF.five β₀ hβ₀).pinCoeff j) f1)) fun x => ?_
    unfold FiveModeData.chiU; ring
  have hrf := Pf.recip_le_one hPf ha0
  have hrf0 := (Pf.recip_pos ha0).le
  have hPp : Dyn.refP ν β₀ ^ (-(1 : ℝ)) = (Dyn.refP ν β₀)⁻¹ := Real.rpow_neg_one _
  rw [PosPoly.eval_add, PosPoly.eval_const] at q10
  have hPi0 : 0 ≤ (Dyn.refP ν β₀)⁻¹ := inv_nonneg.mpr hP0.le
  constructor
  · have b1 := (hχY .frame1 _ g1).smul (α 0)
    have b2 := (hχY .frame2 _ g3).smul (α 1)
    have b3 := (hχY .fast _ le_rfl).smul (α 2)
    have hsum := ((b1.add hapos hP0 hE b2).add hapos hP0 hE b3).add hapos hP0 hE bg
    rw [show y.filtWu Φ.PF ρ χ F T hβ = _ from funext w1, show y.filtWv Φ.PF ρ χ F T hβ = _ from funext w2]
    refine hsum.2.2.2.trans ?_
    have hdb : deltaFlat ρ (Dyn.refP ν β₀) Δ * (Nc.eval (refA ν β₀) * Dyn.refP ν β₀ ^ (omega0 ρ / 2)) ≤ Δ / 128 := by
      unfold deltaFlat
      have k1 : Dyn.refP ν β₀ ^ (-omega0 ρ) * Dyn.refP ν β₀ ^ (omega0 ρ / 2) = Dyn.refP ν β₀ ^ (-(omega0 ρ / 2)) := by
        rw [← Real.rpow_add hP0]; congr 1; ring
      have k2 : Dyn.refP ν β₀ ^ (-(omega0 ρ / 2)) ≤ β₀ ^ (-(omega0 ρ / 2)) :=
        Real.rpow_le_rpow_of_nonpos hβ0 s5 (by linarith)
      calc Δ * Dyn.refP ν β₀ ^ (-omega0 ρ) * (Nc.eval (refA ν β₀) * Dyn.refP ν β₀ ^ (omega0 ρ / 2)) =
          Δ * (Nc.eval (refA ν β₀) * (Dyn.refP ν β₀ ^ (-omega0 ρ) * Dyn.refP ν β₀ ^ (omega0 ρ / 2))) := by ring
        _ ≤ Δ * (1 / 128) := by
            rw [k1]
            exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left k2 nc).trans q9) d0.le
        _ = _ := by ring
    refine y0_arith (rf := Pf.recip (refA ν β₀)) (nc := Ncent.eval (refA ν β₀)) (Db := deltaFlat ρ (Dyn.refP ν β₀) Δ) d0.le hP0 nc
      (Real.rpow_nonneg hP0.le _) a0 a1 a2 hrf0 (y0FnNorm_nonneg hapos _ _ _ _ _) hfast (hiii _ ha0) hdb ?_
    have k3 : Dyn.refP ν β₀ ^ (-(7 : ℝ)) ≤ (Dyn.refP ν β₀)⁻¹ := by
      rw [← hPp]; exact Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
    have k4 := mul_le_mul_of_nonneg_left k3 ne
    linarith
  · have hφX : ∀ j : ModeIdx, ∀ B : ℝ, x2Norm (refA ν β₀) ((Φ.PF.five β₀ hβ₀).phiU j) ((Φ.PF.five β₀ hβ₀).phiV j) ≤ B →
        XB (refA ν β₀) ((Φ.PF.five β₀ hβ₀).phiU j) ((Φ.PF.five β₀ hβ₀).phiV j) B := fun j B hB =>
      ⟨(VI.memLp_phiUV (Φ.PF.five β₀ hβ₀) j).1, (VI.memLp_phiUV (Φ.PF.five β₀ hβ₀) j).2, hB⟩
    have hsum := (((hφX .frame1 _ g2).smul (α 0)).add ((hφX .frame2 _ g4).smul (α 1))).add ((hφX .fast _ hφf).smul (α 2)) |>.add bq
    rw [show y.remRu Φ.PF ρ χ F T hβ = _ from funext r1, show y.remRv Φ.PF ρ χ F T hβ = _ from funext r2]
    refine hsum.2.2.trans ?_
    rw [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_const] at q11
    have hb : deltaFlat ρ (Dyn.refP ν β₀) Δ ≤ Δ := by
      unfold deltaFlat
      exact mul_le_of_le_one_right d0.le (Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith))
    unfold ambientS
    refine x2_arith d0.le hP1 nc hb a0 a1 (a2.trans ?_) q11 ?_
    · refine div_le_div_of_nonneg_right ?_ hP0.le
      have := mul_le_mul_of_nonneg_right hrf d0.le
      linarith
    · have k3 : Dyn.refP ν β₀ ^ (-(8 : ℝ)) ≤ (Dyn.refP ν β₀)⁻¹ := by
        rw [← hPp]; exact Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
      have k4 := mul_nonneg ne hPi0
      linarith

end ThermoBlowup.Datum
