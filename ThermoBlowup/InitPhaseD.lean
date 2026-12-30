import ThermoBlowup.InitPhaseC

/-!
# Proposition `rc9:initialstate`: the source of `𝔥⁰` at the datum in `X²`
-/

open Set Filter Topology MeasureTheory
open scoped Real

namespace ThermoBlowup.Datum

open ThermoBlowup.Dyn ThermoBlowup.DynCold ThermoBlowup.ChartC1 ThermoBlowup.Terminal ThermoBlowup.Dyn.Final
open ThermoBlowup.Exact

section RawCont

variable {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}

lemma rawZu_cont (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) {χ : ℝ → ℝ} (cχ : Continuous χ) {β₀ : ℝ}
    (hβ₀ : βmin ≤ β₀) (K₀ : ℝ) (α : Fin 4 → ℝ) (y : ChartState) (hyβ : y.β = β₀) (cf : Continuous (Dyn.profF ν β₀))
    (cz : Continuous (familyZ PF C β₀ hβ₀ α).1) :
    Continuous (y.rawZu ν ρ fun _ X => familyF0 PF ρ C χ β₀ K₀ hβ₀ α X) := by
  have cF : Continuous fun X => familyF0 PF ρ C χ β₀ K₀ hβ₀ α X := by
    have h : Continuous fun X : ℝ => |X| / (initStateOfAlpha PF β₀ K₀ hβ₀ α).lam ρ := continuous_abs.div_const _
    exact (continuous_const.mul cχ).mul ((cf.comp h).add (cz.comp h))
  have h1 : Continuous fun x : ℝ => y.lam ρ * x := continuous_const.mul continuous_id
  have h2 : Continuous fun x => Dyn.profF ν y.β x := by rw [hyβ]; exact cf
  exact (continuous_const.mul (cF.comp h1)).sub h2

lemma rawZv_cont (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) {χ : ℝ → ℝ} (cχ : Continuous χ) {β₀ : ℝ}
    (hβ₀ : βmin ≤ β₀) (K₀ : ℝ) (α : Fin 4 → ℝ) (y : ChartState) (hyβ : y.β = β₀) (cw : Continuous (Dyn.profW ν β₀))
    (cz : Continuous (familyZ PF C β₀ hβ₀ α).2) :
    Continuous (y.rawZv ν ρ fun _ X => familyT0 PF ρ C χ β₀ K₀ hβ₀ α X) := by
  have cT : Continuous fun X => familyT0 PF ρ C χ β₀ K₀ hβ₀ α X := by
    have h : Continuous fun X : ℝ => |X| / (initStateOfAlpha PF β₀ K₀ hβ₀ α).lam ρ := continuous_abs.div_const _
    have h1 : Continuous fun X : ℝ => (initStateOfAlpha PF β₀ K₀ hβ₀ α).yh ν (|X| / (initStateOfAlpha PF β₀ K₀ hβ₀ α).lam ρ) :=
      (cw.comp h).sub continuous_const
    exact cχ.mul (continuous_const.add ((h1.add (cz.comp h)).div_const _))
  have h1 : Continuous fun x : ℝ => y.lam ρ * x := continuous_const.mul continuous_id
  have h2 : Continuous fun x => Dyn.profW ν y.β x := by rw [hyβ]; exact cw
  exact ((continuous_const.mul ((cT.comp h1).sub continuous_const)).sub h2).add continuous_const

end RawCont

set_option maxHeartbeats 1000000 in
/-- The commutator of the cutoff at the datum: `‖[Δ, χ(λ·)]Z‖_{X²} ≤ P^{−H}`. -/
theorem datum_comm {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) {ρ : ℕ} (hρ : 2 ≤ ρ)
    (C : CutsData) {χ : ℝ → ℝ} (hχ : IsPhysCutoff C.R χ) {H : ℝ} (hH : 0 ≤ H) :
    ∀ᶠ β₀ in atTop, ∀ hβ₀ : Φ.β₁ ≤ β₀, ∀ K₀, C.Kminus ≤ K₀ → K₀ ≤ C.Kplus → ∀ α : Fin 4 → ℝ, ∀ (k : ℝ) (y : ChartState)
      (F T : ℝ → ℝ → ℝ), y = yD Φ.PF K₀ hβ₀ α k → |y.h| ≤ 1 →
      (F = fun _ X => familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X) → (T = fun _ X => familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X) →
      XB (refA ν β₀) (cmU ν χ (y.lam ρ) (y.rawZu ν ρ F)) (cmV χ (y.lam ρ) (y.rawZv ν ρ T)) (Dyn.refP ν β₀ ^ (-H)) := by
  have hν := hνI Φ
  have hν0 : 0 < ν := by linarith [hν.1]
  have hKp : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
  obtain ⟨β₅, -, h5⟩ := columns_contDiff Φ.PF
  filter_upwards [eventually_ge_atTop β₅, ev_scales hν,
    comm_small hν hρ C.hR_pos hKp hχ hH, annulus_envelope hν hρ (R := C.R) (Kplus := C.Kplus) (Xc := C.Xc + 1) C.hR_pos hKp]
    with β₀ q5 ⟨s1, s2, s3, _⟩ q6 q10 hβ₀ K₀ hK1 hK2' α k y F T hy hh1 hF hT
  have hβ0 : 0 < β₀ := by linarith
  have hK0 : 0 < K₀ := lt_of_lt_of_le C.hKminus_pos hK1
  have hapos : 0 < refA ν β₀ := by linarith
  have hyβ : y.β = β₀ := by rw [hy]; rfl
  have hyK : y.K = K₀ := by rw [hy]; rfl
  obtain ⟨c1, c2, -, -, hc⟩ := h5 β₀ hβ₀ q5
  have hcol : ∀ i : ModeIdx, ContDiff ℝ 1 ((Φ.PF.five β₀ hβ₀).chiU i) ∧ ContDiff ℝ 1 ((Φ.PF.five β₀ hβ₀).chiV i) := by
    intro i
    exact ⟨by exact_mod_cast contDiff_infty.mp (hc i).2.2.1 1, by exact_mod_cast contDiff_infty.mp (hc i).2.2.2 1⟩
  obtain ⟨sz1, sz2⟩ := familyZ_smooth Φ.PF C hβ₀ hcol α
  have cu : Continuous (y.rawZu ν ρ F) := by
    rw [hF]; exact rawZu_cont Φ.PF ρ C hχ.1.continuous hβ₀ K₀ α y hyβ c1.continuous sz1.continuous
  have cv : Continuous (y.rawZv ν ρ T) := by
    rw [hT]; exact rawZv_cont Φ.PF ρ C hχ.1.continuous hβ₀ K₀ α y hyβ c2.continuous sz2.continuous
  have hXi2 : C.Xc + 2 ≤ y.Xi ρ C.R := by
    have h1 := (q10 K₀ hK0 hK2' y.h hh1).1
    have e0 : (⟨β₀, K₀, y.h, 0, 0⟩ : ChartState).Xi ρ C.R = y.Xi ρ C.R := by rw [hy]; rfl
    rw [e0] at h1
    linarith
  have hey : y = ⟨β₀, K₀, y.h, y.k, y.τ⟩ := by rw [hy]; rfl
  obtain ⟨k1, k2, k3⟩ := q6 K₀ hK0 hK2' y.h hh1 y.k y.τ y hey (y.rawZu ν ρ F) (y.rawZv ν ρ T) cu cv (by
    intro x hx
    have hx1 : C.Xc + 1 < x := by linarith
    have hx0 : 0 < x := lt_trans (by linarith [C.hXc_pos]) hx1
    filter_upwards [lt_mem_nhds hx1, lt_mem_nhds hx0] with t ht1 ht0
    have hr := datum_raw Φ.PF ρ C (χ := χ) hν0 hβ₀ hβ0 hK0 α k ht0.le
    rw [← hy, ← hF, ← hT] at hr
    rw [VIIC.familyZ_far_fuel_zero Φ.PF C β₀ hβ₀ α ht1.le, VIIC.familyZ_far_temp_zero Φ.PF C β₀ hβ₀ α ht1.le] at hr
    rw [hr.1, hr.2]
    constructor <;> ring)
  exact ⟨k1 _ hapos, k2 _ hapos, k3⟩

set_option maxHeartbeats 4000000 in
/-- **The source of the phase equation at the datum**: `‖𝒢⁰‖_{X²} ≤ N(a)P(Δ² + B⁻¹) + …`, the bound of `σ(𝒢⁰)`. -/
theorem datum_src {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) {ρ : ℕ} (hρ : 2 ≤ ρ) (hp : pExp ρ < ν⁻¹)
    (C : CutsData) {χ : ℝ → ℝ} (hχ : IsPhysCutoff C.R χ) (hK2 : CutsK2 Φ.PF C)
    (hAdm : rc9_admissible_statement' Φ.PF ρ C χ) (M₀ Pf Pamp : PosPoly) (hPf : 1 ≤ Pf.coeff 0)
    (hPamp : 1 ≤ Pamp.coeff 0) :
    ∃ N : PosPoly, ∀ᶠ β₀ in atTop, ∀ hβ₀ : Φ.β₁ ≤ β₀, ∀ K₀, C.Kminus ≤ K₀ → K₀ ≤ C.Kplus → ∀ α : Fin 4 → ℝ,
      InAlphaRange ρ M₀ Pf Pamp (refA ν β₀) (Dyn.refP ν β₀) β₀ α → ∀ (k : ℝ) (y : ChartState) (F T : ℝ → ℝ → ℝ),
      y = yD Φ.PF K₀ hβ₀ α k → (F = fun _ X => familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X) →
      (T = fun _ X => familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X) →
      ∀ m : ℝ, N.eval (refA ν β₀) ≤ m →
      XB (refA ν β₀) (srcU ν ρ χ F T y) (srcV ν ρ χ F T y)
        (m * Dyn.refP ν β₀ * (deltaScale M₀ ρ (refA ν β₀) β₀ ^ 2 + (y.B ρ)⁻¹) + (Dyn.refP ν β₀)⁻¹ + (Dyn.refP ν β₀)⁻¹ +
          (y.speedE ν ρ * (m * Dyn.refP ν β₀) + y.speedE ν ρ * (m * Dyn.refP ν β₀) + y.eps ν ρ * (m * Dyn.refP ν β₀)) +
          refMu ν β₀ * (m * Dyn.refP ν β₀ * deltaScale M₀ ρ (refA ν β₀) β₀ + (Dyn.refP ν β₀)⁻¹) +
          2 * refMu ν β₀ * (m * deltaScale M₀ ρ (refA ν β₀) β₀) * (m * Dyn.refP ν β₀)) := by
  have hν := hνI Φ
  have hν0 : 0 < ν := by linarith [hν.1]
  have hKp : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
  obtain ⟨N1, h1⟩ := datum_nonlin Φ hρ hp C hχ hK2 hAdm M₀ Pf Pamp hPf hPamp
  obtain ⟨N2, h2⟩ := datum_norms Φ hρ hp C hχ hK2 hAdm M₀ Pf Pamp hPf hPamp (H := 1) zero_le_one
  obtain ⟨NH, h3⟩ := PF.profileHypH1_H9_unif
  obtain ⟨β₃, h3⟩ := h3 C
  obtain ⟨β₄, -, h4⟩ := VIIA.memLp_refSdot_eventually hν.1 Φ.hν2 C
  obtain ⟨β₅, -, h5⟩ := columns_contDiff Φ.PF
  obtain ⟨βF, -, qf⟩ := V.profF_global_upper
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = √(∫ x in Ioi (0 : ℝ), (1 + x) ^ ((2 * 1 : ℕ) : ℝ) * gw 1 x) := ⟨_, rfl⟩
  have hc₁0 : 0 ≤ c₁ := by rw [hc₁]; exact Real.sqrt_nonneg _
  refine ⟨(N1.add N2).add (NH.add (PosPoly.const (3 * c₁ + 1) (by linarith))), ?_⟩
  filter_upwards [h1, h2, eventually_ge_atTop β₃, eventually_ge_atTop β₄, eventually_ge_atTop β₅, ev_scales hν,
    datum_comm Φ hρ C hχ (H := 1) zero_le_one, yh_le hν Φ.hν2, ev_speed Φ hρ hp C.hKminus_pos C.hKmp,
    ev_mu hν one_pos, eventually_ge_atTop βF]
    with β₀ q1 q2 q3 q4 q5 ⟨s1, s2, s3, s4, s5, _⟩ q6 q7 q8 ⟨q9, _⟩ q12 hβ₀ K₀ hK1 hK2' α hα k y F T hy hF hT m hm
  obtain ⟨hB0, n1, n2, n3⟩ := q1 hβ₀ K₀ hK1 hK2' α hα k y F T hy hF hT
  obtain ⟨hΔ, hh1, -, hb, hXi, ⟨v1, v2, v3⟩, -, -⟩ := q2 hβ₀ K₀ hK1 hK2' α hα k y F T hy hF hT
  have hβ0 : 0 < β₀ := by linarith
  have hK0 : 0 < K₀ := lt_of_lt_of_le C.hKminus_pos hK1
  have ha0 : 0 ≤ refA ν β₀ := by linarith
  have hapos : 0 < refA ν β₀ := by linarith
  have hP1 : 1 ≤ Dyn.refP ν β₀ := by linarith
  have hP0 : 0 < Dyn.refP ν β₀ := by linarith
  have hyβ : y.β = β₀ := by rw [hy]; rfl
  have hyK : y.K = K₀ := by rw [hy]; rfl
  obtain ⟨e1, -, e3, -⟩ := q8 y hyβ (by rw [hyK]; exact hK1) (by rw [hyK]; exact hK2') hh1
  -- the polynomial
  rw [PosPoly.eval_add, PosPoly.eval_add, PosPoly.eval_add, PosPoly.eval_const] at hm
  have p1 := N1.eval_nonneg ha0
  have p2 := N2.eval_nonneg ha0
  have p3 := NH.eval_nonneg ha0
  have hmc : 3 * c₁ ≤ m := by linarith
  have hm0 : 0 ≤ m := by linarith
  have hPr : Dyn.refP ν β₀ ^ (-(1 : ℝ)) = (Dyn.refP ν β₀)⁻¹ := Real.rpow_neg_one _
  rw [hPr] at v3
  -- the profile
  obtain ⟨c1, c2, -⟩ := h5 β₀ hβ₀ q5
  have c1' : Continuous (Dyn.profF ν β₀) := c1.continuous
  have c2' : Continuous (Dyn.profW ν β₀) := c2.continuous
  have cχ : Continuous χ := hχ.1.continuous
  have cl : Continuous fun x : ℝ => χ (y.lam ρ * x) := cχ.comp (continuous_const.mul continuous_id)
  obtain ⟨-, -, -, -, -, -, ⟨H7, -, -⟩, -, -⟩ := h3 β₀ q3 ν hν
  have z1 := x2Norm_nonneg (refA ν β₀) (refFaU ν β₀) (refFaV ν β₀)
  have z2 := x2Norm_nonneg (refA ν β₀) (refF0U ν β₀) (refF0V ν β₀)
  have z3 := x2Norm_nonneg (refA ν β₀) (refSdotU ν β₀) (refSdotV ν β₀)
  have hNP : NH.eval (refA ν β₀) * Dyn.refP ν β₀ ≤ m * Dyn.refP ν β₀ := mul_le_mul_of_nonneg_right (by linarith) hP0.le
  -- `F₀ = (f, 0)`
  obtain ⟨hfu, -, -, -⟩ := qf ν hν β₀ q12
  have hf2 : L2a (refA ν β₀) (refF0U ν β₀) := by
    refine VIIA.memLp_ouMeasure_of_poly_bound (M := 2 * β₀) hapos 1 c1'.measurable fun x hx => ?_
    obtain ⟨k1, k2⟩ := hfu x hx
    show |Dyn.profF ν β₀ x| ≤ _
    rw [abs_of_pos k1, pow_one]
    refine k2.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  have bF0 : XB (refA ν β₀) (refF0U ν β₀) (fun _ => 0) (m * Dyn.refP ν β₀) :=
    ⟨hf2, l2_zero, by
      have : x2Norm (refA ν β₀) (refF0U ν β₀) (refF0V ν β₀) ≤ m * Dyn.refP ν β₀ := by linarith
      exact this⟩
  obtain ⟨sd1, sd2⟩ := q4 |> fun h => h4 β₀ h
  have bSd : XB (refA ν β₀) (refSdotU ν β₀) (refSdotV ν β₀) (m * Dyn.refP ν β₀) := ⟨sd1, sd2, by linarith⟩
  have hyhc : Continuous (y.yh ν) := by
    have e0 : y.yh ν = fun x => Dyn.profW ν β₀ x - y.Wh := by funext x; rw [hy]; rfl
    rw [e0]; exact c2'.sub continuous_const
  have hyh : ∀ x ≥ 0, |y.yh ν x| ≤ 3 * Dyn.refP ν β₀ * (1 + x) := by
    intro x hx
    have := q7 y.K y.h y.k y.τ hh1 x hx
    rw [← hyβ] at this ⊢
    exact this
  have byh : XB (refA ν β₀) (fun _ => 0) (y.yh ν) (m * Dyn.refP ν β₀) := by
    refine ⟨l2_zero, VIIA.memLp_ouMeasure_of_poly_bound (M := 3 * Dyn.refP ν β₀) hapos 1 hyhc.measurable fun x hx => ?_, ?_⟩
    · rw [pow_one]; exact hyh x hx
    · refine (VIIA.x2Norm_le_of_poly_bound (M := 3 * Dyn.refP ν β₀) (by linarith) (by positivity) 1 measurable_const
        hyhc.measurable fun x hx => ?_).trans ?_
      · rw [abs_zero, zero_add, pow_one]; exact hyh x hx
      · rw [← hc₁]
        calc 3 * Dyn.refP ν β₀ * c₁ = 3 * c₁ * Dyn.refP ν β₀ := by ring
          _ ≤ m * Dyn.refP ν β₀ := mul_le_mul_of_nonneg_right hmc hP0.le
  have bcm := q6 hβ₀ K₀ hK1 hK2' α k y F T hy hh1 hF hT
  rw [hPr] at bcm
  have hP2 : (Dyn.refP ν β₀ ^ 2)⁻¹ ≤ (Dyn.refP ν β₀)⁻¹ := by
    refine inv_anti₀ hP0 ?_
    nlinarith only [hP1]
  have hDB : 0 ≤ deltaScale M₀ ρ (refA ν β₀) β₀ ^ 2 + (y.B ρ)⁻¹ := add_nonneg (sq_nonneg _) (inv_nonneg.mpr hB0.le)
  have bnl : XB (refA ν β₀) (nonlinExpU ν ρ χ F T y) (nonlinExpV ν ρ χ F T y)
      (m * Dyn.refP ν β₀ * (deltaScale M₀ ρ (refA ν β₀) β₀ ^ 2 + (y.B ρ)⁻¹) + (Dyn.refP ν β₀)⁻¹) := by
    refine ⟨n1 _ hapos, n2 _ hapos, n3.trans (add_le_add ?_ hP2)⟩
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hP0.le) hDB
    linarith
  have bV : XB (refA ν β₀) (y.cutVu ν ρ χ F) (y.cutVv ν ρ χ T)
      (m * Dyn.refP ν β₀ * deltaScale M₀ ρ (refA ν β₀) β₀ + (Dyn.refP ν β₀)⁻¹) := by
    refine ⟨v1 _ hapos, v2 _ hapos, v3.trans (add_le_add_left ?_ _)⟩
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hP0.le) hΔ.le
    linarith
  have hχ1 : ∀ x : ℝ, |χ (y.lam ρ * x)| ≤ 1 := fun x => by
    obtain ⟨h0, h1⟩ := hχ.2.2.1 (y.lam ρ * x)
    rw [abs_of_nonneg h0]; exact h1
  have hχ2 : ∀ x : ℝ, |1 - χ (y.lam ρ * x)| ≤ 1 := fun x => by
    obtain ⟨h0, h1⟩ := hχ.2.2.1 (y.lam ρ * x)
    rw [abs_le]; constructor <;> linarith
  have b3 := (((bF0.smul (y.speedE ν ρ)).add (bSd.smul (-y.speedE ν ρ))).add (byh.smul (y.eps ν ρ))).bdd cl hχ1
  have b4 := bV.fst.smul (-y.mu ν)
  have b5 := (bF0.bdd (continuous_const.sub cl) hχ2).smul (-(2 * y.mu ν * y.b))
  have hall := (((bnl.add bcm).add b3).add b4).add b5
  have hμ : y.mu ν = refMu ν β₀ := by rw [hy]; rfl
  have hall' := hall.congr (u' := srcU ν ρ χ F T y) (v' := srcV ν ρ χ F T y)
    (fun x => by unfold srcU; rw [hyβ]; rfl) (fun x => by unfold srcV; rw [hyβ]; rfl)
  refine hall'.mono ?_
  rw [abs_neg, abs_neg, abs_neg, hμ, abs_of_nonneg e1, abs_of_nonneg e3, abs_of_pos q9, abs_mul, abs_mul, abs_two,
    abs_of_pos q9]
  have hbm : |y.b| ≤ m * deltaScale M₀ ρ (refA ν β₀) β₀ := hb.trans (mul_le_mul_of_nonneg_right (by linarith) hΔ.le)
  have hlast : 2 * refMu ν β₀ * |y.b| * (m * Dyn.refP ν β₀) ≤
      2 * refMu ν β₀ * (m * deltaScale M₀ ρ (refA ν β₀) β₀) * (m * Dyn.refP ν β₀) := by gcongr
  linarith

end ThermoBlowup.Datum
