import ThermoBlowup.InitNormD

/-!
# Proposition `rc9:initialstate`: the error part `Qu₀ − ℓ(Qu₀)F_a` in `Y₀`
-/

open Set Filter Topology MeasureTheory
open scoped Real

namespace ThermoBlowup.Datum

open ThermoBlowup.Dyn ThermoBlowup.DynCold ThermoBlowup.ChartC1 ThermoBlowup.Terminal ThermoBlowup.Dyn.Final
open ThermoBlowup.Exact

lemma l2_congr {a : ℝ} {u u' : ℝ → ℝ} (h : L2a a u) (h' : ∀ x, u' x = u x) : L2a a u' := by
  rw [show u' = u from funext h']; exact h

lemma strip_le_y0 (a P M : ℝ) (E u v : ℝ → ℝ) (ha : 0 ≤ a) : stripSupFn P M u v ≤ y0FnNorm a P M E u v := by
  unfold y0FnNorm
  have := mul_nonneg (Real.rpow_nonneg ha (-(1 / 4 : ℝ))) (xNorm_nonneg a fun x => √(E x) * u x)
  linarith

set_option maxHeartbeats 2000000 in
/-- **The error part `Qu₀ − ℓ(Qu₀)F_a` of the datum**: it is `O(N(a)P^{−7})` in `Y₀`, and `Qu₀ = O(P^{−H₀})` in `X²`. -/
theorem datum_err {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) {ρ : ℕ} (hρ : 2 ≤ ρ) (hp : pExp ρ < ν⁻¹)
    (C : CutsData) {χ : ℝ → ℝ} (hχ : IsPhysCutoff C.R χ) (hK2 : CutsK2 Φ.PF C)
    (hAdm : rc9_admissible_statement' Φ.PF ρ C χ) (M₀ Pf Pamp : PosPoly) (hPf : 1 ≤ Pf.coeff 0)
    (hPamp : 1 ≤ Pamp.coeff 0) :
    ∃ N : PosPoly, ∀ᶠ β₀ in atTop, ∀ hβ₀ : Φ.β₁ ≤ β₀, ∀ K₀, C.Kminus ≤ K₀ → K₀ ≤ C.Kplus → ∀ α : Fin 4 → ℝ,
      InAlphaRange ρ M₀ Pf Pamp (refA ν β₀) (Dyn.refP ν β₀) β₀ α → ∀ (k : ℝ) (y : ChartState) (F T : ℝ → ℝ → ℝ),
      y = yD Φ.PF K₀ hβ₀ α k → (F = fun _ X => familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X) →
      (T = fun _ X => familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X) → ∀ u0 v0 qu qv : ℝ → ℝ,
      (u0 = fun x => y.augUu ν ρ χ F x - (α 0 * (Φ.PF.five β₀ hβ₀).phiU .frame1 x + α 1 * (Φ.PF.five β₀ hβ₀).phiU .frame2 x +
          α 2 * (Φ.PF.five β₀ hβ₀).phiU .fast x + α 3 * (Φ.PF.five β₀ hβ₀).phiU .amp x)) →
      (v0 = fun x => y.augUv ν ρ χ T x - (α 0 * (Φ.PF.five β₀ hβ₀).phiV .frame1 x + α 1 * (Φ.PF.five β₀ hβ₀).phiV .frame2 x +
          α 2 * (Φ.PF.five β₀ hβ₀).phiV .fast x + α 3 * (Φ.PF.five β₀ hβ₀).phiV .amp x)) →
      (qu = fun x => u0 x - (Φ.PF.five β₀ hβ₀).psiFn .weak u0 v0 * (Φ.PF.five β₀ hβ₀).phiU .weak x -
          (Φ.PF.five β₀ hβ₀).psiFn .amp u0 v0 * (Φ.PF.five β₀ hβ₀).phiU .amp x) →
      (qv = fun x => v0 x - (Φ.PF.five β₀ hβ₀).psiFn .weak u0 v0 * (Φ.PF.five β₀ hβ₀).phiV .weak x -
          (Φ.PF.five β₀ hβ₀).psiFn .amp u0 v0 * (Φ.PF.five β₀ hβ₀).phiV .amp x) →
      IsNegligible Φ.PF C β₀ u0 v0 → IsNegligible Φ.PF C β₀ qu qv →
      XB (refA ν β₀) qu qv (Dyn.refP ν β₀ ^ (-(8 : ℝ))) ∧
      YB (refA ν β₀) (Dyn.refP ν β₀) C.M (profEvalE ν β₀) (fun x => qu x + -(pinFnAt wPin ν β₀ qu qv) * refFaU ν β₀ x)
        (fun x => qv x + -(pinFnAt wPin ν β₀ qu qv) * refFaV ν β₀ x) (N.eval (refA ν β₀) * Dyn.refP ν β₀ ^ (-(7 : ℝ))) := by
  have hν := hνI Φ
  have hν0 : 0 < ν := by linarith [hν.1]
  obtain ⟨N1, h1⟩ := sigma_bound Φ
  obtain ⟨N2, h2⟩ := datum_strip Φ hρ hp C hχ hK2 hAdm M₀ Pf Pamp hPf hPamp C.M
  obtain ⟨N3, h3⟩ := datum_norms Φ hρ hp C hχ hK2 hAdm M₀ Pf Pamp hPf hPamp (H := 1) zero_le_one
  obtain ⟨Nc, βc, -, h4⟩ := final_mainsec Φ C
  obtain ⟨NH, h5⟩ := PF.profileHypH1_H9_unif
  obtain ⟨β₅, h5⟩ := h5 C
  obtain ⟨β₆, -, h6⟩ := columns_contDiff Φ.PF
  obtain ⟨β₇, h7⟩ := refFa_memLp hν
  obtain ⟨β₈, -, h8⟩ := VIIA.profEvalE_and_profF_global_upper
  obtain ⟨c5, hc5⟩ : ∃ c5, c5 = Real.exp 5 := ⟨_, rfl⟩
  have hc50 : 0 < c5 := by rw [hc5]; exact Real.exp_pos _
  refine ⟨((N2.add ((PosPoly.const 2 two_pos).mul (N1.mul (Nc.add ((PosPoly.const 3 three_pos).mul (N1.mul NH)))))).add
    ((PosPoly.const 3 three_pos).mul NH)).add ((PosPoly.const c5 hc50).mul (PosPoly.add (PosPoly.const 1 one_pos) NH)), ?_⟩
  filter_upwards [h1, h2, h3, eventually_ge_atTop βc, eventually_ge_atTop β₅, eventually_ge_atTop β₆, eventually_gt_atTop β₇,
    eventually_ge_atTop β₈, ev_scales hν, ev_strip_le hν C.M, ev_negl Φ C]
    with β₀ q1 q2 q3 q4 q5 q6 q7 q8 ⟨s1, s2, s3, _, s5, _⟩ q9 q10 hβ₀ K₀ hK1 hK2' α hα k y F T hy hF hT u0 v0 qu qv hu0 hv0
      hqu hqv hn1 hn2
  have ha0 : 0 ≤ refA ν β₀ := by linarith
  have ha1 : 1 ≤ refA ν β₀ := by linarith
  have hapos : 0 < refA ν β₀ := by linarith
  have hP1 : 1 ≤ Dyn.refP ν β₀ := by linarith
  have hP0 : 0 < Dyn.refP ν β₀ := by linarith
  have hyβ : y.β = β₀ := by rw [hy]; rfl
  obtain ⟨hψ, -⟩ := q1 hβ₀
  obtain ⟨-, -, -, -, -, ⟨v1, v2, -⟩, -, -⟩ := q3 hβ₀ K₀ hK1 hK2' α hα k y F T hy hF hT
  have hstrip := q2 hβ₀ K₀ hK1 hK2' α hα k y F T hy hF hT
  have hprof := h5 β₀ q5 ν hν
  obtain ⟨-, -, -, -, -, -, ⟨H7a, -, -⟩, -, ⟨-, H9⟩⟩ := hprof
  obtain ⟨-, -, -, -, -, -, hcen, -⟩ := h4 β₀ hβ₀ q4
  obtain ⟨c1, c2, -, -, hcol⟩ := h6 β₀ hβ₀ q6
  obtain ⟨hE1, -⟩ := h8 ν hν β₀ q8
  have hE : Continuous (profEvalE ν β₀) := Real.continuous_exp.comp c2.continuous
  have hE1' : ∀ x, 0 ≤ x → 0 ≤ profEvalE ν β₀ x ∧ profEvalE ν β₀ x ≤ Real.exp 10 * Dyn.refP ν β₀ ^ 2 := fun x hx =>
    ⟨(hE1 x hx).1.le, (hE1 x hx).2⟩
  -- constants
  have n1 := N1.eval_nonneg ha0
  have n2 := N2.eval_nonneg ha0
  have nc := Nc.eval_nonneg ha0
  have nH := NH.eval_nonneg ha0
  obtain ⟨p8, hp8⟩ : ∃ p8, p8 = Dyn.refP ν β₀ ^ (-(8 : ℝ)) := ⟨_, rfl⟩
  have hp80 : 0 ≤ p8 := by rw [hp8]; exact Real.rpow_nonneg hP0.le _
  have hPH : Dyn.refP ν β₀ ^ (-C.H0) ≤ p8 := by
    rw [hp8]; exact Real.rpow_le_rpow_of_exponent_le hP1 (by linarith [C.hH0])
  have hp7 : Dyn.refP ν β₀ * p8 = Dyn.refP ν β₀ ^ (-(7 : ℝ)) := by
    rw [hp8]
    nth_rewrite 1 [← Real.rpow_one (Dyn.refP ν β₀)]
    rw [← Real.rpow_add hP0]; norm_num
  have hp87 : p8 ≤ Dyn.refP ν β₀ ^ (-(7 : ℝ)) := by
    rw [hp8]; exact Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
  obtain ⟨-, w2⟩ := q10 hβ₀ u0 v0 hn1
  obtain ⟨r1, r2⟩ := q10 hβ₀ qu qv hn2
  replace w2 := w2.trans hPH
  replace r1 := r1.trans hPH
  replace r2 := r2.trans hPH
  -- square integrability
  obtain ⟨f1, f2, -, -⟩ := h7 β₀ q7 (refA ν β₀) hapos
  have φw := VI.memLp_phiUV (Φ.PF.five β₀ hβ₀) .weak
  have φa := VI.memLp_phiUV (Φ.PF.five β₀ hβ₀) .amp
  have φ1 := VI.memLp_phiUV (Φ.PF.five β₀ hβ₀) .frame1
  have φ2 := VI.memLp_phiUV (Φ.PF.five β₀ hβ₀) .frame2
  have φf := VI.memLp_phiUV (Φ.PF.five β₀ hβ₀) .fast
  have hU1 : L2a (refA ν β₀) (y.augUu ν ρ χ F) :=
    l2_congr (l2_add (v1 _ hapos) (l2_smul y.b f1)) fun x => by unfold ChartState.augUu; rw [hyβ]
  have hU2 : L2a (refA ν β₀) (y.augUv ν ρ χ T) :=
    l2_congr (l2_add (v2 _ hapos) (l2_smul y.b f2)) fun x => by unfold ChartState.augUv; rw [hyβ]
  have m1 : L2a (refA ν β₀) u0 :=
    l2_congr (l2_add hU1 (l2_smul (-1) (l2_add (l2_add (l2_add (l2_smul (α 0) φ1.1) (l2_smul (α 1) φ2.1))
      (l2_smul (α 2) φf.1)) (l2_smul (α 3) φa.1)))) fun x => by rw [hu0]; ring
  have m2 : L2a (refA ν β₀) v0 :=
    l2_congr (l2_add hU2 (l2_smul (-1) (l2_add (l2_add (l2_add (l2_smul (α 0) φ1.2) (l2_smul (α 1) φ2.2))
      (l2_smul (α 2) φf.2)) (l2_smul (α 3) φa.2)))) fun x => by rw [hv0]; ring
  obtain ⟨pw, hpw⟩ : ∃ pw, pw = (Φ.PF.five β₀ hβ₀).psiFn .weak u0 v0 := ⟨_, rfl⟩
  obtain ⟨pa, hpa⟩ : ∃ pa, pa = (Φ.PF.five β₀ hβ₀).psiFn .amp u0 v0 := ⟨_, rfl⟩
  rw [← hpw, ← hpa] at hqu hqv
  have m3 : L2a (refA ν β₀) qu :=
    l2_congr (l2_add (l2_add m1 (l2_smul (-pw) φw.1)) (l2_smul (-pa) φa.1)) fun x => by rw [hqu]; ring
  have m4 : L2a (refA ν β₀) qv :=
    l2_congr (l2_add (l2_add m2 (l2_smul (-pw) φw.2)) (l2_smul (-pa) φa.2)) fun x => by rw [hqv]; ring
  have bq : XB (refA ν β₀) qu qv p8 := ⟨m3, m4, r2⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = pinFnAt wPin ν β₀ qu qv := ⟨_, rfl⟩
  rw [← hℓ] at r1 ⊢
  -- the modal coefficients of the error
  have bw : |pw| ≤ N1.eval (refA ν β₀) * p8 := by
    rw [hpw]
    exact (VIIA.abs_psiFn_le_opNorm_mul_x2Norm (Φ.PF.five β₀ hβ₀) .weak m1 m2).trans
      (mul_le_mul (hψ .weak (by simp [centralModes])).1 w2 (x2Norm_nonneg _ _ _) n1)
  have ba : |pa| ≤ N1.eval (refA ν β₀) * p8 := by
    rw [hpa]
    exact (VIIA.abs_psiFn_le_opNorm_mul_x2Norm (Φ.PF.five β₀ hβ₀) .amp m1 m2).trans
      (mul_le_mul (hψ .amp (by simp [centralModes])).1 w2 (x2Norm_nonneg _ _ _) n1)
  -- the scaling column
  have x1 := x2Norm_nonneg (refA ν β₀) (refFaU ν β₀) (refFaV ν β₀)
  have x2 := x2Norm_nonneg (refA ν β₀) (refF0U ν β₀) (refF0V ν β₀)
  have x3 := x2Norm_nonneg (refA ν β₀) (refSdotU ν β₀) (refSdotV ν β₀)
  have bFa : XB (refA ν β₀) (refFaU ν β₀) (refFaV ν β₀) (NH.eval (refA ν β₀) * Dyn.refP ν β₀) := ⟨f1, f2, by linarith⟩
  have cFa1 : Continuous (refFaU ν β₀) := by
    have k1 := (hcol .frame1).1.continuous
    have k2 := (hcol .frame1).2.2.1.continuous
    have e : refFaU ν β₀ = fun x => (Φ.PF.five β₀ hβ₀).phiU .frame1 x - (Φ.PF.five β₀ hβ₀).chiU .frame1 x := by
      funext x
      have hc1 : (Φ.PF.five β₀ hβ₀).pinCoeff .frame1 = 1 := (Φ.PF.five β₀ hβ₀).hnorm_frame1
      unfold FiveModeData.chiU; rw [hc1]; ring
    rw [e]; exact k1.sub k2
  have cFa2 : Continuous (refFaV ν β₀) := by
    have k1 := (hcol .frame1).2.1.continuous
    have k2 := (hcol .frame1).2.2.2.continuous
    have e : refFaV ν β₀ = fun x => (Φ.PF.five β₀ hβ₀).phiV .frame1 x - (Φ.PF.five β₀ hβ₀).chiV .frame1 x := by
      funext x
      have hc1 : (Φ.PF.five β₀ hβ₀).pinCoeff .frame1 = 1 := (Φ.PF.five β₀ hβ₀).hnorm_frame1
      unfold FiveModeData.chiV; rw [hc1]; ring
    rw [e]; exact k1.sub k2
  -- the central columns on the strip
  have hcs : ∀ i ∈ centralModes, ∀ x ∈ stripSet (Dyn.refP ν β₀) C.M,
      |(Φ.PF.five β₀ hβ₀).phiU i x| ≤ Nc.eval (refA ν β₀) + 3 * (N1.eval (refA ν β₀) * NH.eval (refA ν β₀)) ∧
      |(Φ.PF.five β₀ hβ₀).phiV i x| ≤ Nc.eval (refA ν β₀) + 3 * (N1.eval (refA ν β₀) * NH.eval (refA ν β₀)) := by
    intro i hi x hx
    obtain ⟨hx0, hx2⟩ := q9 x hx
    obtain ⟨g1, g2⟩ := le_stripSup hP0 (hcol i).2.2.1.continuous.continuousOn (hcol i).2.2.2.continuous.continuousOn hx
    have g3 := strip_le_y0 (refA ν β₀) (Dyn.refP ν β₀) C.M (profEvalE ν β₀) ((Φ.PF.five β₀ hβ₀).chiU i)
      ((Φ.PF.five β₀ hβ₀).chiV i) ha0
    have g4 := (hcen i hi).1
    have g5 : y0FnNorm (refA ν β₀) (Dyn.refP ν β₀) C.M (profEvalE ν β₀) ((Φ.PF.five β₀ hβ₀).chiU i)
        ((Φ.PF.five β₀ hβ₀).chiV i) ≤ Nc.eval (refA ν β₀) :=
      le_trans (le_mul_of_one_le_left (y0FnNorm_nonneg hapos _ _ _ _ _) hP1) g4
    have g6 := H9 x hx0
    have g7 := (hψ i hi).2
    have g8 : |(Φ.PF.five β₀ hβ₀).pinCoeff i| * (|refFaU ν β₀ x| + |refFaV ν β₀ x|) ≤
        3 * (N1.eval (refA ν β₀) * NH.eval (refA ν β₀)) := by
      calc |(Φ.PF.five β₀ hβ₀).pinCoeff i| * (|refFaU ν β₀ x| + |refFaV ν β₀ x|) ≤
          N1.eval (refA ν β₀) / Dyn.refP ν β₀ * (NH.eval (refA ν β₀) * Dyn.refP ν β₀ * 3) := by
            refine mul_le_mul g7 (g6.trans ?_) (add_nonneg (abs_nonneg _) (abs_nonneg _)) (div_nonneg n1 hP0.le)
            exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg nH hP0.le)
        _ = _ := by field_simp
    have a1 := abs_nonneg (refFaU ν β₀ x)
    have a2 := abs_nonneg (refFaV ν β₀ x)
    have a3 := abs_nonneg ((Φ.PF.five β₀ hβ₀).pinCoeff i)
    rw [mul_add] at g8
    have a4 := mul_nonneg a3 a1
    have a5 := mul_nonneg a3 a2
    constructor
    · have e : (Φ.PF.five β₀ hβ₀).phiU i x = (Φ.PF.five β₀ hβ₀).chiU i x + (Φ.PF.five β₀ hβ₀).pinCoeff i * refFaU ν β₀ x := by
        unfold FiveModeData.chiU; ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]; linarith
    · have e : (Φ.PF.five β₀ hβ₀).phiV i x = (Φ.PF.five β₀ hβ₀).chiV i x + (Φ.PF.five β₀ hβ₀).pinCoeff i * refFaV ν β₀ x := by
        unfold FiveModeData.chiV; ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]; linarith
  obtain ⟨q, hqdef⟩ : ∃ q, q = Nc.eval (refA ν β₀) + 3 * (N1.eval (refA ν β₀) * NH.eval (refA ν β₀)) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hqdef]; positivity
  rw [← hqdef] at hcs
  have hℓP : |ℓ| * Dyn.refP ν β₀ ≤ p8 := by rw [mul_comm]; exact r1
  have bg := (bq.add (bFa.smul (-ℓ)))
  have bg' := bg.mono (M' := (1 + NH.eval (refA ν β₀)) * p8) (by
    rw [abs_neg]
    have := mul_le_mul_of_nonneg_right hℓP nH
    linarith)
  have hS0 : 0 ≤ (N2.eval (refA ν β₀) + 2 * (N1.eval (refA ν β₀) * q) + 3 * NH.eval (refA ν β₀)) * p8 := by positivity
  have key := YB.of_strip (P := Dyn.refP ν β₀) (M := C.M) (E := profEvalE ν β₀) ha1 hP0 hS0 hE hE1'
    (hn2.1.continuous.add (continuous_const.mul cFa1)) (hn2.2.1.continuous.add (continuous_const.mul cFa2)) bg' (by
      intro x hx
      obtain ⟨hx0, hx2⟩ := q9 x hx
      obtain ⟨u1, u2⟩ := hstrip x hx
      obtain ⟨ew1, ew2⟩ := hcs .weak (by simp [centralModes]) x hx
      obtain ⟨ea1, ea2⟩ := hcs .amp (by simp [centralModes]) x hx
      have g6 := H9 x hx0
      have a1 := abs_nonneg (refFaU ν β₀ x)
      have a2 := abs_nonneg (refFaV ν β₀ x)
      have g7 : |ℓ| * (|refFaU ν β₀ x| + |refFaV ν β₀ x|) ≤ 3 * NH.eval (refA ν β₀) * p8 := by
        have g8 : |refFaU ν β₀ x| + |refFaV ν β₀ x| ≤ NH.eval (refA ν β₀) * Dyn.refP ν β₀ * 3 :=
          g6.trans (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg nH hP0.le))
        calc |ℓ| * (|refFaU ν β₀ x| + |refFaV ν β₀ x|) ≤ |ℓ| * (NH.eval (refA ν β₀) * Dyn.refP ν β₀ * 3) :=
              mul_le_mul_of_nonneg_left g8 (abs_nonneg _)
          _ = 3 * NH.eval (refA ν β₀) * (|ℓ| * Dyn.refP ν β₀) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hℓP (by linarith)
      rw [mul_add] at g7
      have g9 := mul_nonneg (abs_nonneg ℓ) a1
      have g10 := mul_nonneg (abs_nonneg ℓ) a2
      have t1 : ∀ z : ℝ, |z| ≤ q → |pw * z| ≤ N1.eval (refA ν β₀) * p8 * q := fun z hz => by
        rw [abs_mul]; exact mul_le_mul bw hz (abs_nonneg _) (mul_nonneg n1 hp80)
      have t2 : ∀ z : ℝ, |z| ≤ q → |pa * z| ≤ N1.eval (refA ν β₀) * p8 * q := fun z hz => by
        rw [abs_mul]; exact mul_le_mul ba hz (abs_nonneg _) (mul_nonneg n1 hp80)
      have tri : ∀ a b c d : ℝ, |a - b - c + -ℓ * d| ≤ |a| + |b| + |c| + |ℓ| * |d| := by
        intro a b c d
        have i1 := abs_add_le (a - b - c) (-ℓ * d)
        have i2 := abs_sub (a - b) c
        have i3 := abs_sub a b
        rw [abs_mul, abs_neg] at i1
        linarith
      rw [← hp8] at u1
      constructor
      · have e : qu x = u0 x - pw * (Φ.PF.five β₀ hβ₀).phiU .weak x - pa * (Φ.PF.five β₀ hβ₀).phiU .amp x := by rw [hqu]
        have e0 : |u0 x| ≤ N2.eval (refA ν β₀) * p8 := by rw [hu0]; exact u1
        show |qu x + -ℓ * refFaU ν β₀ x| ≤ _
        rw [e]
        refine (tri _ _ _ _).trans ?_
        have i1 := t1 _ ew1
        have i2 := t2 _ ea1
        linarith
      · have e : qv x = v0 x - pw * (Φ.PF.five β₀ hβ₀).phiV .weak x - pa * (Φ.PF.five β₀ hβ₀).phiV .amp x := by rw [hqv]
        have e0 : |v0 x| ≤ N2.eval (refA ν β₀) * p8 := by
          have : v0 x = 0 := by rw [hv0]; exact u2
          rw [this, abs_zero]; positivity
        show |qv x + -ℓ * refFaV ν β₀ x| ≤ _
        rw [e]
        refine (tri _ _ _ _).trans ?_
        have i1 := t1 _ ew2
        have i2 := t2 _ ea2
        linarith)
  refine ⟨bq.mono hp8.le, key.mono ?_⟩
  simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]
  rw [← hc5, hqdef]
  obtain ⟨p7, hp7'⟩ : ∃ p7, p7 = Dyn.refP ν β₀ ^ (-(7 : ℝ)) := ⟨_, rfl⟩
  rw [← hp7'] at hp7 hp87 ⊢
  have e1 : c5 * Dyn.refP ν β₀ * ((1 + NH.eval (refA ν β₀)) * p8) = c5 * (1 + NH.eval (refA ν β₀)) * p7 := by
    rw [← hp7]; ring
  rw [e1]
  have h0 : 0 ≤ N2.eval (refA ν β₀) + 2 * (N1.eval (refA ν β₀) * (Nc.eval (refA ν β₀) + 3 * (N1.eval (refA ν β₀) * NH.eval (refA ν β₀)))) +
      3 * NH.eval (refA ν β₀) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hp87 h0
  refine (add_le_add_left h1 _).trans (le_of_eq ?_)
  ring

end ThermoBlowup.Datum
