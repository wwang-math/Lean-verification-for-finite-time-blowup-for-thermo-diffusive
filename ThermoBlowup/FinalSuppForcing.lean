import ThermoBlowup.DynVIIB3c3
import ThermoBlowup.FinM5
import ThermoBlowup.FinK5
import Batteries.Tactic.OpenPrivate

/-!
# Proposition `uc8:forcing`: the factors `ϑ_u` and `ϑ_f` tend to zero

`uc8_forcing_statement'` bounds the forcing of the unstable coordinates by the explicit factors `ϑ_u` and `ϑ_f`. The
proposition also says that `ϑ_u → 0` and `ϑ_f → 0`. This is proved here, uniformly in the chart gauge `(H1)` and also after
multiplication by the tube constant `𝔆`: `uc8_forcing_factors_small`.
-/

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup.Dyn.Final

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.VIIB

open private outgoing_frame_dom outgoing_fast_dom outgoing_smallness_β from ThermoBlowup.DynVIIB3c3

set_option maxHeartbeats 1600000 in
/-- **The limits in Proposition `uc8:forcing`.** For every `η > 0` there is a threshold such that, for every chart
trajectory in the gauge `(H1)` and at every time with `β ≥ β_*`,
`ϑ_u 𝔆 = N(a) ϖ_j P^{ω₀} [Δ + 1/(BΔ) + (e + μ)√P/Δ + eP + e𝒮/Δ + ε] 𝔆 ≤ η` for `j ∈ {1, 2}` and
`ϑ_f 𝔆 = N(a) [Δ + 1/(BΔ) + (e + μ)/Δ + e + e𝒮/(PΔ)] 𝔆 ≤ η`. In particular `ϑ_u → 0` and `ϑ_f → 0`, since `𝔆 ≥ 1`. -/
theorem uc8_forcing_factors_small {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) {ρ : ℕ}
    (hν23 : 2 / 3 < ν) (hν1 : ν < 1) (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹)
    (hfive : VIIB.Need.frozenallv4_five PF)
    (hlam1 : Tendsto (fun β => if h : βmin ≤ β then (PF.five β h).eig .frame1 / refA ν β else 1) atTop (𝓝 1))
    (C : CutsData) (M₀ Ng Np N : PosPoly) (sp : SharpTubeParams) {η : ℝ} (hη : 0 < η) :
    ∃ βstar : ℝ, βmin ≤ βstar ∧
      ∀ (y : ChartTraj) (I : Set ℝ) (s₀ S : ℝ),
        ChartGaugeH1On ν ρ C.Kminus C.Kplus M₀ Ng y I s₀ S →
        ∀ s ∈ Icc s₀ S, βstar ≤ y.β s → ∀ hβ : βmin ≤ y.β s,
          let ys := y.state s
          let a := ys.a ν
          let P := ys.P ν
          let e := ys.speedE ν ρ
          let μ := ys.mu ν
          let ε := ys.eps ν ρ
          let B := ys.B ρ
          let Δ := deltaScale M₀ ρ a (y.β s)
          let calS := ambientS P Δ
          let Ss := PF.five (y.β s) hβ
          (∀ j ∈ frameModes,
            N.eval a * frameVarpi ν (y.β s) (Ss.eig j) Np * P ^ (omega0 ρ) *
              (Δ + (B * Δ)⁻¹ + (e + μ) * √P / Δ + e * P + e * calS / Δ + ε) * sp.frakC a ≤ η) ∧
          N.eval a * (Δ + (B * Δ)⁻¹ + (e + μ) / Δ + e + e * calS / (P * Δ)) * sp.frakC a ≤ η := by
  have hν12 : 1 / 2 ≤ ν := by linarith only [hν23]
  have hν0 : 0 < ν := by linarith only [hν23]
  have hp1 : 1 < pExp ρ := pExp_gt_one hρ
  have hp32 : pExp ρ < 3 / 2 := by
    have hνinv : ν⁻¹ < 3 / 2 := by rw [inv_lt_comm₀ hν0 (by norm_num)]; linarith only [hν23]
    linarith only [hpν, hνinv]
  have hω0 : 0 < omega0 ρ := by unfold omega0; linarith only [hp1]
  have hω_lt : omega0 ρ < 1 / 8 := by unfold omega0; linarith only [hp32]
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
  let Np₀ : PosPoly := Np.add (PosPoly.const 1 one_pos)
  have hNp₀_eval : ∀ x, Np₀.eval x = Np.eval x + 1 := fun x => by
    dsimp only [Np₀]; rw [PosPoly.eval_add, PosPoly.eval_const]
  obtain ⟨_, _, Nfive, βfive, _, _, _, hfive_all⟩ := hfive
  obtain ⟨βsc, _, hsc_all⟩ := ref_profile_scales hν12 hν1
  obtain ⟨βreg, _, hreg_all⟩ := profile_baseline_large hν12 hν1
  let ce_hi : ℝ := 8 * (pExp ρ)⁻¹ * ((ρ : ℝ) * C.Kplus) ^ pExp ρ
  obtain ⟨_, hce_hi_raw, _, βsp, _, hsp_all⟩ :=
    chart_speed_bounds_explicit hν12 hν1 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  have hce_hi : 0 < ce_hi := hce_hi_raw
  have hε_lam : 0 < ν * omega0 ρ / 8 := by positivity
  obtain ⟨βlam1, hβlam1⟩ := (Metric.tendsto_atTop.mp hlam1) (ν * omega0 ρ / 8) hε_lam
  let L_log : ℝ := 16 / (ν * omega0 ρ) + 10
  let βlog : ℝ := Real.exp L_log
  have hKm : 0 < C.Kminus := C.hKminus_pos
  have hKp : 0 < C.Kplus := lt_of_lt_of_le hKm C.hKmp
  let cBlo : ℝ := ((ρ : ℝ) * C.Kplus) ^ (-pExp ρ)
  have hcBlo_pos : 0 < cBlo := by unfold cBlo; positivity
  let cM0 : ℝ := (M₀.coeff 0)⁻¹
  have hcM0_pos : 0 < cM0 := inv_pos.mpr M₀.pos_zero
  let c_eμ : ℝ := ce_hi + 1024
  have hc_eμ_pos : 0 < c_eμ := by positivity
  let cf : ℝ := sp.Pf.coeff 0
  have hcf : 0 < cf := sp.Pf.pos_zero
  have hΩ : 0 < 4 * cf * η := by positivity
  obtain ⟨βsm, hβsm⟩ := outgoing_smallness_β hν12 hν1 hp1 M₀ Np₀ (PosPoly.const 1 one_pos) (PosPoly.const 1 one_pos) N
    Nfive sp (4 * cf * η) ce_hi cBlo cM0 c_eμ 1 1 (η / 2) (ν * omega0 ρ / 8)
    hΩ hce_hi hcBlo_pos hcM0_pos hc_eμ_pos one_pos one_pos (half_pos hη) hε_lam
  refine ⟨max (max (max βmin βfive) (max βsc βreg)) (max (max βsp βlam1) (max βlog (max βsm 2))),
    (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun y I s₀ S hH1 s hs hβs hβ => ?_⟩
  have hbL := (le_max_left _ _).trans hβs
  have hbR := (le_max_right _ _).trans hβs
  have hβs_five : βfive ≤ y.β s := (le_max_right _ _).trans ((le_max_left _ _).trans hbL)
  have hβs_sc : βsc ≤ y.β s := (le_max_left _ _).trans ((le_max_right _ _).trans hbL)
  have hβs_reg : βreg ≤ y.β s := (le_max_right _ _).trans ((le_max_right _ _).trans hbL)
  have hβs_sp : βsp ≤ y.β s := (le_max_left _ _).trans ((le_max_left _ _).trans hbR)
  have hβs_lam1 : βlam1 ≤ y.β s := (le_max_right _ _).trans ((le_max_left _ _).trans hbR)
  have hβs_log : βlog ≤ y.β s := (le_max_left _ _).trans ((le_max_right _ _).trans hbR)
  have hβs_sm : βsm ≤ y.β s := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hbR))
  have hβs_2 : 2 ≤ y.β s := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hbR))
  dsimp only
  set ys := y.state s
  set β := y.β s
  have ha_st : ys.a ν = refA ν β := rfl
  have hP_st : ys.P ν = refP ν β := rfl
  have hμ_st : ys.mu ν = refMu ν β := rfl
  rw [ha_st, hP_st, hμ_st]
  set a := refA ν β
  set P := refP ν β
  set μ := refMu ν β
  set e := ys.speedE ν ρ
  set ε := ys.eps ν ρ
  set B := ys.B ρ
  set Δ := deltaScale M₀ ρ a β
  set calS := ambientS P Δ
  set Δb := deltaFlat ρ P Δ
  set Ss := PF.five β hβ
  have hsc_s := hsc_all β hβs_sc
  have hreg_s := hreg_all β hβs_reg
  have hsp_s := hsp_all y I s₀ S hH1 s hs hβs_sp
  have hfive_s := hfive_all β hβ hβs_five
  have ha5 : 50000 ≤ a := hreg_s.1
  have ha1 : 1 ≤ a := by linarith only [ha5]
  have ha0 : 0 < a := by linarith only [ha5]
  have hP8 : 10 ^ 8 ≤ P := hreg_s.2.1
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hP0 : 0 < P := by linarith only [hP8]
  have hβpos : 0 < β := by linarith only [hβs_2]
  have hβ1 : 1 ≤ β := by linarith only [hβs_2]
  have hβP : β ≤ P := hreg_s.2.2.1
  have hP_ub : P ≤ 2 * β * a := hsc_s.2.2.2.2.2.2.1
  have hμ0 : 0 < μ := hreg_s.2.2.2.2.2.2.1
  have he_nn : 0 ≤ e := (hH1 s hs).2.2.1
  have he_ub : e ≤ ce_hi * a * β ^ (-pExp ρ) := hsp_s.2.2.2.2.2.2.1
  have hε_nn : 0 ≤ ε := add_nonneg he_nn (mul_nonneg (Real.exp_pos _).le hμ0.le)
  have hε_le : ε ≤ 2 * (e + μ) := by
    have hA2 : ys.A ≤ 2 := hsp_s.2.2.1
    change e + ys.A * μ ≤ 2 * (e + μ); nlinarith only [hA2, he_nn, hμ0]
  have hBpos : 0 < B := lt_of_lt_of_le (Real.rpow_pos_of_pos (div_pos hβpos (mul_pos hρ0 hKp)) _) hsp_s.2.2.2.1
  have hBlo : cBlo * β ^ pExp ρ ≤ B := by
    refine le_trans (le_of_eq ?_) hsp_s.2.2.2.1
    dsimp only [cBlo]
    rw [div_eq_mul_inv, Real.mul_rpow hβpos.le (by positivity), Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity), mul_comm]
  obtain ⟨hsm_μ, _, hsm_Δ1, hkap_sm', hfr_sm', hgam_sm', hfa_sm'⟩ := hβsm β hβs_sm
  have hΔpos : 0 < Δ := mul_pos (M₀.eval_pos ha0.le) (Real.rpow_pos_of_pos hβpos _)
  have hΔ_le1 : Δ ≤ 1 := by
    rwa [show -(pExp ρ - 1) = 1 - pExp ρ by ring] at hsm_Δ1
  have hΔb_pos : 0 < Δb := mul_pos hΔpos (Real.rpow_pos_of_pos hP0 _)
  have hM0_ge : M₀.coeff 0 ≤ M₀.eval a := M₀.eval_ge_const ha0.le
  have hΔinv_le : Δ⁻¹ ≤ cM0 * β ^ (pExp ρ - 1) := by
    dsimp only [Δ, deltaScale, cM0]
    rw [mul_inv, ← Real.rpow_neg hβpos.le, show -(1 - pExp ρ) = pExp ρ - 1 by ring]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ M₀.pos_zero hM0_ge) (Real.rpow_nonneg hβpos.le _)
  have hμ_ub : μ ≤ 1024 * a ^ 3 * β ^ (-pExp ρ) := by
    have h1 : μ * P ^ (1 / ν) ≤ 1024 * a ^ 3 := hsc_s.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hP_ge : β ^ (pExp ρ) ≤ P ^ (1 / ν) :=
      (Real.rpow_le_rpow hβpos.le hβP (by linarith only [hp1])).trans
        (Real.rpow_le_rpow_of_exponent_le hP1 (by rw [one_div]; exact hpν.le))
    have hμβ : μ * β ^ (pExp ρ) ≤ 1024 * a ^ 3 :=
      (mul_le_mul_of_nonneg_left hP_ge hμ0.le).trans h1
    rw [Real.rpow_neg hβpos.le, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hβpos _)).mpr hμβ
  have hμ_le_a4 : μ ≤ a / 4 := hreg_s.2.2.2.2.2.2.2.1
  have hNp_nn : 0 ≤ Np.eval a := Np.eval_nonneg ha0.le
  have hNp0_ge1 : 1 ≤ Np₀.eval a := by rw [hNp₀_eval]; linarith only [hNp_nn]
  have hfrak1 : 0 ≤ sp.frakC a := by
    unfold SharpTubeParams.frakC
    have h1 := sp.CP.eval_nonneg ha0.le
    have h2 := sp.CG.eval_nonneg ha0.le
    have h3 := sp.K1.eval_nonneg ha0.le
    have h4 := sp.Xstar.eval_nonneg ha0.le
    positivity
  have hN_nn : 0 ≤ N.eval a := N.eval_nonneg ha0.le
  have hexp_nn : ∀ j, 0 ≤ ν⁻¹ * frameDelta ν β (Ss.eig j) := fun j =>
    mul_nonneg (inv_nonneg.mpr hν0.le) (add_nonneg (le_max_left _ _)
      (div_nonneg zero_le_two (Real.log_nonneg hP1)))
  have hbr_u : 0 ≤ Δ + (B * Δ)⁻¹ + (e + μ) * √P / Δ + e * P + e * calS / Δ + ε := by
    have : 0 ≤ calS := add_nonneg hΔpos.le (mul_nonneg hP0.le (sq_nonneg _))
    positivity
  have hbr_f : 0 ≤ Δ + (B * Δ)⁻¹ + (e + μ) / Δ + e + e * calS / (P * Δ) := by
    have : 0 ≤ calS := add_nonneg hΔpos.le (mul_nonneg hP0.le (sq_nonneg _))
    positivity
  constructor
  · intro j hj
    -- the frame factor `ϖ_j P^{ω₀}`
    have hϖP_le : frameVarpi ν β (Ss.eig j) Np₀ * P ^ (omega0 ρ) ≤
        2 * Np₀.eval a * (1 + a) * β ^ ((3 / 8 : ℝ) * (pExp ρ - 1)) := by
      have hlogP_pos : 0 < Real.log P := Real.log_pos (by linarith only [hP8])
      have hlogP_ge : L_log ≤ Real.log P := by
        have h1 : L_log ≤ Real.log β := by
          rw [← Real.log_exp L_log]; exact Real.log_le_log (Real.exp_pos _) hβs_log
        exact h1.trans (Real.log_le_log hβpos hβP)
      have h2log_le : 2 / Real.log P ≤ ν * omega0 ρ / 8 := by
        have h1 : 16 / (ν * omega0 ρ) ≤ Real.log P := by dsimp only [L_log] at hlogP_ge; linarith only [hlogP_ge]
        rw [div_le_iff₀ hlogP_pos]
        have h2 := mul_le_mul_of_nonneg_left h1 hε_lam.le
        have h3 : ν * omega0 ρ / 8 * (16 / (ν * omega0 ρ)) = 2 := by
          have hνω : ν * omega0 ρ ≠ 0 := (mul_pos hν0 hω0).ne'
          field_simp [hνω]; ring
        linarith only [h2, h3]
      have hμa_le : μ / a ≤ ν * omega0 ρ / 8 := by
        have h2 : μ / a ≤ 1024 * a ^ 2 * β ^ (-pExp ρ) := by
          rw [div_le_iff₀ ha0]
          calc μ ≤ 1024 * a ^ 3 * β ^ (-pExp ρ) := hμ_ub
            _ = 1024 * a ^ 2 * β ^ (-pExp ρ) * a := by ring
        have h3 : 1024 * a ^ 2 * β ^ (-pExp ρ) ≤ 1024 * (1 + a) ^ 2 * β ^ (-pExp ρ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0.le (by linarith only) 2)
            (by norm_num)) (Real.rpow_nonneg hβpos.le _)
        exact h2.trans (h3.trans hsm_μ)
      have hmax_le : max 0 (1 - (Ss.eig j - μ) / a) ≤ ν * omega0 ρ / 4 := by
        refine max_le (by positivity) ?_
        simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · have hdist := hβlam1 β hβs_lam1
          simp only [hβ, ↓reduceDIte, Real.dist_eq] at hdist
          have hlam1_sub : 1 - Ss.eig .frame1 / a ≤ ν * omega0 ρ / 8 := by
            have := (abs_lt.mp hdist).1; linarith only [this]
          have hsplit : 1 - (Ss.eig .frame1 - μ) / a = (1 - Ss.eig .frame1 / a) + μ / a := by
            field_simp [ha0.ne']; ring
          rw [hsplit]; linarith only [hlam1_sub, hμa_le]
        · have hlam2 : 18 / 10 * a ≤ Ss.eig .frame2 := hfive_s.2.2.2.2.2.2.2.2.1
          have h1 : 1 ≤ (Ss.eig .frame2 - μ) / a := by
            rw [one_le_div ha0]; linarith only [hlam2, hμ_le_a4, ha0]
          linarith only [h1, mul_pos hν0 hω0]
      have hδ_le : ν⁻¹ * frameDelta ν β (Ss.eig j) ≤ omega0 ρ / 2 := by
        have hfd : frameDelta ν β (Ss.eig j) ≤ ν * omega0 ρ / 2 := by
          change max 0 (1 - (Ss.eig j - μ) / a) + 2 / Real.log P ≤ ν * omega0 ρ / 2
          linarith only [hmax_le, h2log_le, mul_pos hν0 hω0]
        have h1 := mul_le_mul_of_nonneg_left hfd (inv_nonneg.mpr hν0.le)
        have h2 : ν⁻¹ * (ν * omega0 ρ / 2) = omega0 ρ / 2 := by field_simp [hν0.ne']
        linarith only [h1, h2]
      have hbase1 : 1 ≤ Np₀.eval a * P := one_le_mul_of_one_le_of_one_le hNp0_ge1 hP1
      have hϖ_le : frameVarpi ν β (Ss.eig j) Np₀ ≤ (Np₀.eval a * P) ^ (omega0 ρ / 2) :=
        Real.rpow_le_rpow_of_exponent_le hbase1 hδ_le
      have h32ω_eq : (3 / 2 : ℝ) * omega0 ρ = (3 / 8 : ℝ) * (pExp ρ - 1) := by unfold omega0; ring
      have h32ω_nn : 0 ≤ (3 / 2 : ℝ) * omega0 ρ := by positivity
      have h32ω_le1 : (3 / 2 : ℝ) * omega0 ρ ≤ 1 := by linarith only [hω_lt]
      have h2a_ge1 : 1 ≤ 2 * a := by linarith only [ha1]
      calc frameVarpi ν β (Ss.eig j) Np₀ * P ^ (omega0 ρ)
          ≤ (Np₀.eval a * P) ^ (omega0 ρ / 2) * P ^ (omega0 ρ) :=
            mul_le_mul_of_nonneg_right hϖ_le (Real.rpow_nonneg hP0.le _)
        _ = (Np₀.eval a) ^ (omega0 ρ / 2) * (P ^ (omega0 ρ / 2) * P ^ (omega0 ρ)) := by
            rw [Real.mul_rpow (by linarith only [hNp0_ge1]) hP0.le]; ring
        _ = (Np₀.eval a) ^ (omega0 ρ / 2) * P ^ ((3 / 2 : ℝ) * omega0 ρ) := by
            rw [← Real.rpow_add hP0]; congr 2; ring
        _ ≤ Np₀.eval a * (2 * β * a) ^ ((3 / 2 : ℝ) * omega0 ρ) := by
            have h1 : (Np₀.eval a) ^ (omega0 ρ / 2) ≤ Np₀.eval a := by
              simpa only [Real.rpow_one] using
                Real.rpow_le_rpow_of_exponent_le hNp0_ge1 (by linarith only [hω_lt] : omega0 ρ / 2 ≤ 1)
            have h2 : P ^ ((3 / 2 : ℝ) * omega0 ρ) ≤ (2 * β * a) ^ ((3 / 2 : ℝ) * omega0 ρ) :=
              Real.rpow_le_rpow hP0.le hP_ub h32ω_nn
            exact mul_le_mul h1 h2 (Real.rpow_nonneg hP0.le _) (by linarith only [hNp0_ge1])
        _ = Np₀.eval a * (2 * a) ^ ((3 / 2 : ℝ) * omega0 ρ) * β ^ ((3 / 8 : ℝ) * (pExp ρ - 1)) := by
            rw [show 2 * β * a = (2 * a) * β by ring, Real.mul_rpow (by positivity) hβpos.le, h32ω_eq]; ring
        _ ≤ Np₀.eval a * (2 * a) * β ^ ((3 / 8 : ℝ) * (pExp ρ - 1)) := by
            have h1 : (2 * a) ^ ((3 / 2 : ℝ) * omega0 ρ) ≤ 2 * a := by
              simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h2a_ge1 h32ω_le1
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by linarith only [hNp0_ge1]))
              (Real.rpow_nonneg hβpos.le _)
        _ ≤ 2 * Np₀.eval a * (1 + a) * β ^ ((3 / 8 : ℝ) * (pExp ρ - 1)) := by
            have h1 : Np₀.eval a * (2 * a) ≤ 2 * Np₀.eval a * (1 + a) := by nlinarith only [hNp0_ge1]
            exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hβpos.le _)
    have hϖ_nn : 0 ≤ frameVarpi ν β (Ss.eig j) Np₀ :=
      Real.rpow_nonneg (mul_nonneg (by linarith only [hNp0_ge1]) hP0.le) _
    have hlam_lo : 9 / 10 * a ≤ Ss.eig j := by
      simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact hfive_s.2.2.2.2.2.2.1
      · have := hfive_s.2.2.2.2.2.2.2.2.1; linarith only [this, ha0]
    have hlam_hi : Ss.eig j ≤ 22 / 10 * a := by
      simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · have := hfive_s.2.2.2.2.2.2.2.1; linarith only [this, ha0]
      · exact hfive_s.2.2.2.2.2.2.2.2.2.1
    set X : ℝ := N.eval a * frameVarpi ν β (Ss.eig j) Np₀ * P ^ (omega0 ρ) *
      (Δ + (B * Δ)⁻¹ + (e + μ) * √P / Δ + e * P + e * calS / Δ + ε) * sp.frakC a with hX
    have hX0 : 0 ≤ X := by
      rw [hX]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hN_nn hϖ_nn) (Real.rpow_nonneg hP0.le _)) hbr_u) hfrak1
    have hdom := outgoing_frame_dom (ν := ν) (M₀ := M₀) (Np₀ := Np₀) (Nkap := PosPoly.const 1 one_pos) (Nforc := N)
      (sp := sp) (ce_hi := ce_hi) (cBlo := cBlo) (cM0 := cM0) (c_eμ := c_eμ) (Crb := 1) (eps_min := η / 2)
      (β := β) (a := a) (P := P) (μ := μ) (e := e) (ε := ε) (B := B) (Δ := Δ) (Δb := Δb) (calS := calS)
      (lam := Ss.eig j) (kap := 0) (rb := 0) (Fval := X * a * Δb) (epsj := η / 2)
      hp1 hp32 hce_hi hcBlo_pos hcM0_pos hc_eμ_pos one_pos (half_pos hη) hβ1 hβpos ha1 ha0 hP0 hP_ub hμ_ub he_nn he_ub
      hε_nn hε_le rfl hBlo hBpos hΔpos hΔ_le1 rfl hΔinv_le rfl hΔb_pos hμ0 le_rfl hlam_lo
      (by rw [abs_zero]; exact mul_nonneg ((PosPoly.const 1 one_pos).eval_nonneg ha0.le) hP0.le)
      (by rw [abs_zero]; exact zero_le_one)
      (by rw [abs_of_nonneg (mul_nonneg (mul_nonneg hX0 ha0.le) hΔb_pos.le)])
      hϖ_nn hϖP_le hkap_sm' hfr_sm'
    rw [abs_zero, mul_zero, zero_add, zero_add, abs_of_nonneg (mul_nonneg (mul_nonneg hX0 ha0.le) hΔb_pos.le),
      mul_div_mul_right _ _ hΔb_pos.ne', div_le_iff₀ (half_pos hη)] at hdom
    have hXη : X ≤ η := by
      have h1 : X * a ≤ 11 / 10 * a * (η / 2) :=
        hdom.trans (mul_le_mul_of_nonneg_right (by linarith only [hlam_hi]) (half_pos hη).le)
      have h2 : X * a ≤ η * a := by nlinarith only [h1, hη, ha0]
      exact le_of_mul_le_mul_right h2 ha0
    -- monotonicity in the polynomial `N_p`
    have hϖ_mono : frameVarpi ν β (Ss.eig j) Np ≤ frameVarpi ν β (Ss.eig j) Np₀ := by
      unfold frameVarpi
      refine Real.rpow_le_rpow (mul_nonneg hNp_nn hP0.le) ?_ (hexp_nn j)
      exact mul_le_mul_of_nonneg_right (by change Np.eval a ≤ Np₀.eval a; rw [hNp₀_eval]; linarith only) hP0.le
    refine le_trans ?_ hXη
    rw [hX]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hϖ_mono hN_nn) (Real.rpow_nonneg hP0.le _)) hbr_u) hfrak1
  · set X : ℝ := N.eval a * (Δ + (B * Δ)⁻¹ + (e + μ) / Δ + e + e * calS / (P * Δ)) * sp.frakC a with hX
    have hX0 : 0 ≤ X := by rw [hX]; exact mul_nonneg (mul_nonneg hN_nn hbr_f) hfrak1
    have hPf_ge : cf ≤ sp.Pf.eval a := sp.Pf.eval_ge_const ha0.le
    have hPf0 : 0 < sp.Pf.eval a := lt_of_lt_of_le hcf hPf_ge
    have hdom := outgoing_fast_dom (M₀ := M₀) (Nfast := PosPoly.const 1 one_pos) (Nforc := N) (sp := sp)
      (Ω₁ := 4 * cf * η) (ce_hi := ce_hi) (cBlo := cBlo) (cM0 := cM0) (c_eμ := c_eμ) (Crf := 1)
      (β := β) (a := a) (P := P) (μ := μ) (e := e) (B := B) (Δ := Δ) (calS := calS)
      (lam := (4 * cf * η / 2) * P ^ 2) (gam := 0) (rf := 0) (Fval := X * P * Δ)
      hp1 hp32 hΩ hce_hi hcBlo_pos hcM0_pos hc_eμ_pos one_pos hβ1 hβpos ha1 ha0 hP1 hP0 hμ_ub he_ub rfl hBlo hΔpos
      hΔ_le1 rfl hΔinv_le rfl le_rfl
      (by rw [abs_zero]; exact (PosPoly.const 1 one_pos).eval_nonneg ha0.le)
      (by rw [abs_zero]; exact zero_le_one)
      (by rw [abs_of_nonneg (mul_nonneg (mul_nonneg hX0 hP0.le) hΔpos.le)])
      hgam_sm' hfa_sm'
    rw [abs_zero, mul_zero, zero_add, zero_add, abs_of_nonneg (mul_nonneg (mul_nonneg hX0 hP0.le) hΔpos.le)] at hdom
    have heq : P / Δ * (X * P * Δ) / sp.Pf.recip a = X * sp.Pf.eval a * P ^ 2 := by
      unfold PosPoly.recip
      field_simp [hΔpos.ne', hPf0.ne']
    rw [heq] at hdom
    have h1 : X * sp.Pf.eval a ≤ cf * η := by
      have h2 : X * sp.Pf.eval a * P ^ 2 ≤ cf * η * P ^ 2 := by linarith only [hdom]
      exact le_of_mul_le_mul_right h2 (pow_pos hP0 2)
    have h3 : X * cf ≤ η * cf := by
      have h4 := mul_le_mul_of_nonneg_left hPf_ge hX0
      linarith only [h1, h4]
    exact le_of_mul_le_mul_right h3 hcf

/-- **The limits in Proposition `uc8:forcing` for the final family**: `ϑ_u𝔆 → 0` and `ϑ_f𝔆 → 0`, uniformly over the chart
trajectories in the gauge `(H1)`. -/
theorem uc8_forcing_factors_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) {ρ : ℕ}
    (hν23 : 2 / 3 < ν) (hν1 : ν < 1) (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹)
    (C : CutsData) (M₀ Ng Np N : PosPoly) (sp : SharpTubeParams) {η : ℝ} (hη : 0 < η) :
    ∃ βstar : ℝ, Φ.β₁ ≤ βstar ∧
      ∀ (y : ChartTraj) (I : Set ℝ) (s₀ S : ℝ),
        ChartGaugeH1On ν ρ C.Kminus C.Kplus M₀ Ng y I s₀ S →
        ∀ s ∈ Icc s₀ S, βstar ≤ y.β s → ∀ hβ : Φ.β₁ ≤ y.β s,
          let ys := y.state s
          let a := ys.a ν
          let P := ys.P ν
          let e := ys.speedE ν ρ
          let μ := ys.mu ν
          let ε := ys.eps ν ρ
          let B := ys.B ρ
          let Δ := deltaScale M₀ ρ a (y.β s)
          let calS := ambientS P Δ
          let Ss := Φ.PF.five (y.β s) hβ
          (∀ j ∈ frameModes,
            N.eval a * frameVarpi ν (y.β s) (Ss.eig j) Np * P ^ (omega0 ρ) *
              (Δ + (B * Δ)⁻¹ + (e + μ) * √P / Δ + e * P + e * calS / Δ + ε) * sp.frakC a ≤ η) ∧
          N.eval a * (Δ + (B * Δ)⁻¹ + (e + μ) / Δ + e + e * calS / (P * Δ)) * sp.frakC a ≤ η := by
  obtain ⟨_, _, _, hlam1⟩ := M.unstableparamv4_rows_part1_final Φ
  exact uc8_forcing_factors_small Φ.PF hν23 hν1 hρ hpν (K.frozenallv4_five_final Φ) hlam1 C M₀ Ng Np N sp hη

end ThermoBlowup.Dyn.Final
