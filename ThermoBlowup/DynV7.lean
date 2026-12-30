/-
Copyright (c) 2026. All rights reserved.

# Track EV, File 7: Theorem `rawprepv5:theorem` (#12, paper line 24221)

Proves `rawprepv5_theorem_statement''` (repaired `rawprepv5:theorem` restoring the paper's
initial hot derivative hypotheses of L24225–24226: `hottempgradv5:initialnear`,
`hottempgradv5:initialfar`, and barrier-weighted `hotfuelgradv5:initialgradient`) conditional
ONLY on #3 (`coldgradv5_theorem_statement'`, already proved by Track G in `GradTransport6.olean`),
with zero dependence on #1 (`coldtrajv5:depth`) and zero `Need.*` axioms.

Combines:
1. Cold region `[0, ζ]` (`ζ = cutPoint (-Kc') P`, `Kc' = max C.Kc 100`):
   `DynV5.coldgradv5_physical_of_depth_bound` using `(N1)` of `RegionalHypH2`.
2. Reaction strip `[ζ, bg']` (`bg' = cutPoint Kg' P`, `Kg' = max C.Kg 110`):
   `DynV3.coldgradv5_strip_of` on `(max C.Kin Kc', C.M)`, supplying both the cold edge trace
   at `ζ` and the uniform strip gradient bound on `[ζ, bg']`.
3. Hot region `[bg', ∞)`:
   `DynV6.hot_temp_cutoff_chart` and `DynV6.hot_fuel_cutoff_chart`, plus Gaussian polynomial
   tail integrals `gaussian_poly_tail_Ici_one` and `gaussian_nu_poly_tail_Ici_one`.
-/
import ThermoBlowup.DynV5
import ThermoBlowup.DynV6
import ThermoBlowup.PreparedFamily

open Real Set MeasureTheory Filter Topology Metric
open ThermoBlowup
open ThermoBlowup.Dyn

namespace ThermoBlowup.Dyn.V

/-! ### Section 1: Repaired statement `rawprepv5_theorem_statement''` -/

/-- **Strengthened repaired Theorem `rawprepv5:theorem` (paper line 24221).**
Matches `DynStmtR2.rawprepv5_theorem_statement'` verbatim except that the coarse initial
fuel gradient bound (lines 612–615 of `DynStmtR2.lean`, which omits initial hot `∂_x v` bounds
and allows `P₀^H |g_u(s₀, x(K_in))| ∼ P₀^{H+p} → ∞` at `s = s₀`) is replaced by the paper's
actual initial hot derivative hypotheses (`paper.txt` L24225–24226):
`hottempgradv5:initialnear`, `hottempgradv5:initialfar`, and barrier-weighted
`hotfuelgradv5:initialgradient`. -/
def rawprepv5_theorem_statement'' (ν : ℝ) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  1 / 2 ≤ ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ →
  ∀ (M₀ Ng Nδ Nn Ngi : PosPoly) (Cstar CF S0 Ccap : ℝ),
    0 < Cstar → 0 < CF → 4 ≤ S0 → 0 < Ccap →
    ∃ (N : PosPoly) (βstar : ℝ), 1 < βstar ∧
      (∀ q : ℕ, ∃ Nq : PosPoly,
        ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
          ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
          ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
          βstar ≤ y.β s₀ →
          ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ s₁ →
          RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ s₁ →
          -- Wider strip value bound on `stripSet P C.M` and hot value bounds through `4 R`
          (∀ s ∈ Icc s₀ s₁,
            let ys := y.state s
            let a := ys.a ν
            let P := ys.P ν
            let B := ys.B ρ
            let Δ := deltaScale M₀ ρ a (y.β s)
            let δ := Nδ.eval a * Δ
            let bh := cutPoint C.Kh P
            (∀ x ∈ stripSet P C.M,
              |ys.rawZu ν ρ F x| + |ys.rawZv ν ρ T x| ≤ Nn.eval a * Δ) ∧
            (∀ x ∈ Icc bh (4 * ys.Xi ρ C.R),
              let E0 := profEvalE ν (y.β s) x * Real.exp (lawQB ρ B (ys.yh ν x))
              ys.fullFuel ν ρ F x ≤ Cstar * a * δ ^ 2 * P ^ (-C.Jf) * E0⁻¹ * √(bh / x) ∧
              -(Nn.eval a * δ * √(x / bh)) ≤ ys.rawZv ν ρ T x ∧
              ys.rawZv ν ρ T x ≤ 2 * δ) ∧
            (∀ X : ℝ, ys.q * ν * F (y.τ s) X ≤ CF * y.β s)) →
          -- Initial cold, strip, and hot gradient bounds (paper L24225–24226)
          (∀ x ∈ Icc 0 (cutPoint (-C.Kc) ((y.state s₀).P ν)),
            let ys₀ := y.state s₀
            let a₀ := ys₀.a ν
            let P₀ := ys₀.P ν
            let μ₀ := ys₀.mu ν
            let Δ₀ := deltaScale M₀ ρ a₀ (y.β s₀)
            gwNu a₀ ν x * |deriv (ys₀.rawZu ν ρ F) x| ≤ Ngi.eval a₀ * μ₀ * P₀ * Δ₀ ∧
            gw a₀ x * |deriv (ys₀.rawZv ν ρ T) x| ≤ Ngi.eval a₀ * Δ₀) →
          (∀ x ∈ stripSet ((y.state s₀).P ν) C.M,
            |deriv ((y.state s₀).rawZu ν ρ F) x| + |deriv ((y.state s₀).rawZv ν ρ T) x| ≤
              Ngi.eval ((y.state s₀).a ν) * (y.state s₀).P ν *
                deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀)) →
          (let ys₀ := y.state s₀
           let a₀ := ys₀.a ν
           let P₀ := ys₀.P ν
           let B₀ := ys₀.B ρ
           let Δ₀ := deltaScale M₀ ρ a₀ (y.β s₀)
           let δ₀ := Nδ.eval a₀ * Δ₀
           let bh₀ := cutPoint C.Kh P₀
           (∀ x ∈ Ioo bh₀ (bh₀ + 3 / a₀), |deriv (ys₀.rawZv ν ρ T) x| ≤ Ngi.eval a₀ * P₀ * δ₀) ∧
           (∀ x ∈ Ioo (bh₀ + 1 / a₀) (4 * ys₀.Xi ρ C.R),
             |deriv (ys₀.rawZv ν ρ T) x| ≤ Ngi.eval a₀ * δ₀ * (1 + x) ^ (3 / 2 : ℝ)) ∧
           (∀ x ∈ Ioo bh₀ (4 * ys₀.Xi ρ C.R),
             let E0 := profEvalE ν (y.β s₀) x * Real.exp (lawQB ρ B₀ (ys₀.yh ν x))
             |deriv (ys₀.fullFuel ν ρ F) x| ≤
               Ngi.eval a₀ * (P₀ + a₀ * x) * (Cstar * a₀ * δ₀ ^ 2 * P₀ ^ (-C.Jf) * E0⁻¹ * √(bh₀ / x)))) →
          ∀ s ∈ Icc s₀ s₁,
            let ys := y.state s
            let a := ys.a ν
            let P := ys.P ν
            let μ := ys.mu ν
            let Δ := deltaScale M₀ ρ a (y.β s)
            let DVu := dilOp (ys.cutVu ν ρ χ F)
            let DVv := dilOp (ys.cutVv ν ρ χ T)
            let gu := fun x => DVu x / (P * Δ)
            let gv := fun x => DVv x / (P * Δ)
            prepFnNorm a P C.H C.Jsp C.Kin gu gv ≤ N.eval a ∧
            x2Norm a DVu DVv ≤ N.eval a * √P * Δ ∧
            (∀ x ∈ Icc 0 3, |DVu x| + |DVv x| ≤ N.eval a * P * Δ) ∧
            xNuMass a ν DVu ≤ N.eval a * μ * P * Δ ∧
            xNuNorm a ν DVu ≤ N.eval a * √μ * P * Δ ∧
            (∀ x ≥ 0, |gu x| + |gv x| ≤ N.eval a * (1 + x) ^ 4) ∧
            x2Norm a (fun x => (1 + x) ^ q * gu x) (fun x => (1 + x) ^ q * gv x) ≤
              Nq.eval a / √P)

/-! ### Section 2: Cutoff identity, strip membership, `Ξ ≥ 4`, and reference weight scales -/

/-- Inside the physical radius `|x| < Ξ = R / λ`, `χ(λ z) = 1` on a neighborhood of `x`, so
`dilOp (cutVu) x = dilOp (rawZu) x` and `dilOp (cutVv) x = dilOp (rawZv) x`. -/
lemma dilOp_cut_eq_raw_of_lt_Xi {ν R : ℝ} {ρ : ℕ} {χ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ}
    {ys : ChartState} (hχ : IsPhysCutoff R χ) {x : ℝ}
    (hx : |x| < ys.Xi ρ R) :
    dilOp (ys.cutVu ν ρ χ F) x = dilOp (ys.rawZu ν ρ F) x ∧
    dilOp (ys.cutVv ν ρ χ T) x = dilOp (ys.rawZv ν ρ T) x := by
  have hlam0 : 0 < ys.lam ρ := Real.exp_pos _
  have hltR : ys.lam ρ * |x| < R := by
    unfold ChartState.Xi at hx
    rwa [lt_div_iff₀ hlam0, mul_comm] at hx
  have hopen : IsOpen {z : ℝ | ys.lam ρ * |z| < R} :=
    isOpen_lt (continuous_const.mul continuous_abs) continuous_const
  have hmem : {z : ℝ | ys.lam ρ * |z| < R} ∈ 𝓝 x := hopen.mem_nhds hltR
  have hχ1 : ∀ z ∈ {z : ℝ | ys.lam ρ * |z| < R}, χ (ys.lam ρ * z) = 1 := fun z hz => by
    have hle : |ys.lam ρ * z| ≤ R := by
      rw [abs_mul, abs_of_pos hlam0]; exact le_of_lt hz
    exact hχ.2.2.2.1 _ hle
  have hev_u : ys.cutVu ν ρ χ F =ᶠ[𝓝 x] ys.rawZu ν ρ F :=
    Filter.eventually_of_mem hmem fun z hz => by
      unfold ChartState.cutVu; rw [hχ1 z hz, one_mul]
  have hev_v : ys.cutVv ν ρ χ T =ᶠ[𝓝 x] ys.rawZv ν ρ T :=
    Filter.eventually_of_mem hmem fun z hz => by
      unfold ChartState.cutVv; rw [hχ1 z hz, one_mul]
  exact ⟨by unfold dilOp; rw [hev_u.deriv_eq], by unfold dilOp; rw [hev_v.deriv_eq]⟩

/-- Beyond `2 * Ξ`, both `dilOp (cutVu)` and `dilOp (cutVv)` vanish identically. -/
lemma dilOp_cut_zero_of_gt_two_Xi {ν R : ℝ} {ρ : ℕ} {χ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ}
    {ys : ChartState} (hR : 0 < R) (hχ : IsPhysCutoff R χ) {x : ℝ}
    (hx : 2 * ys.Xi ρ R < x) :
    dilOp (ys.cutVu ν ρ χ F) x = 0 ∧ dilOp (ys.cutVv ν ρ χ T) x = 0 := by
  have hlam0 : 0 < ys.lam ρ := Real.exp_pos _
  have h2R : 2 * R < ys.lam ρ * x := by
    unfold ChartState.Xi at hx
    have h1 : 2 * R / ys.lam ρ < x := by rw [mul_div_assoc]; exact hx
    have := (div_lt_iff₀ hlam0).mp h1
    linarith
  have hmem : {z : ℝ | 2 * R < ys.lam ρ * z} ∈ 𝓝 x :=
    (isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds h2R
  have hχ0 : ∀ z ∈ {z : ℝ | 2 * R < ys.lam ρ * z}, χ (ys.lam ρ * z) = 0 := fun z hz => by
    have hgt : 2 * R < ys.lam ρ * z := hz
    have hpos : 0 < ys.lam ρ * z := lt_trans (by positivity) hgt
    exact hχ.2.2.2.2 _ (by rw [abs_of_pos hpos]; exact hgt.le)
  have hev_u : ys.cutVu ν ρ χ F =ᶠ[𝓝 x] fun _ => 0 :=
    Filter.eventually_of_mem hmem fun z hz => by unfold ChartState.cutVu; rw [hχ0 z hz, zero_mul]
  have hev_v : ys.cutVv ν ρ χ T =ᶠ[𝓝 x] fun _ => 0 :=
    Filter.eventually_of_mem hmem fun z hz => by unfold ChartState.cutVv; rw [hχ0 z hz, zero_mul]
  exact ⟨by unfold dilOp; rw [hev_u.deriv_eq, deriv_const, mul_zero, neg_zero],
    by unfold dilOp; rw [hev_v.deriv_eq, deriv_const, mul_zero, neg_zero]⟩

/-- Any `x ≥ 0` between `cutPoint (-M) P` and `cutPoint M P` lies in `stripSet P M`. -/
lemma mem_stripSet_of_Icc_cutPoint {P M x : ℝ} (hP : 0 < P) (hx0 : 0 ≤ x)
    (hlo : cutPoint (-M) P ≤ x) (hhi : x ≤ cutPoint M P) :
    x ∈ stripSet P M := by
  refine ⟨hx0, ?_⟩
  unfold cutPoint at hlo hhi
  unfold etaCoord
  rw [abs_le]
  have h1 : (-M * Real.log P - innerC0) / P ≤ x - 1 := by linarith
  have h2 : x - 1 ≤ (M * Real.log P - innerC0) / P := by linarith
  rw [div_le_iff₀ hP] at h1
  rw [le_div_iff₀ hP] at h2
  constructor <;> linarith

/-- Large-`β` lower bound `4 ≤ ys.Xi ρ R` whenever `K ∈ [Kminus/2, Kplus]` and `|h| ≤ 1`. -/
lemma chart_Xi_ge_four {ρ : ℕ} {Kminus Kplus R : ℝ}
    (hρ : 2 ≤ ρ) (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus) (hR : 0 < R) :
    ∃ βΞ : ℝ, 100 < βΞ ∧
      ∀ (ys : ChartState), βΞ ≤ ys.β → ys.K ∈ Icc (Kminus / 2) Kplus → |ys.h| ≤ 1 →
        4 ≤ ys.Xi ρ R := by
  have hp1 : 1 < pExp ρ := one_lt_pExp_of_ge_two hρ
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hρ)
  have hKp0 : 0 < Kplus := lt_of_lt_of_le hKm hKmp
  set cK : ℝ := (1 / ((ρ : ℝ) * Kplus)) ^ pExp ρ
  have hcK : 0 < cK := by positivity
  obtain ⟨βS, _, hS⟩ := ref_scale_bounds
  set C0 : ℝ := 4 + 2 * |Real.log R| + 10
  obtain ⟨βB, _, hB_sm⟩ := posPoly_refA_mul_rpow_neg_le (PosPoly.oneAddPow C0 (by positivity) 1)
    (by linarith : 0 < pExp ρ) (by positivity : 0 < cK / 2)
  set βΞ : ℝ := max (max βS βB) 200
  refine ⟨βΞ, lt_of_lt_of_le (by norm_num) (le_max_right _ _), fun ys hβ hK hh => ?_⟩
  have hβS : βS ≤ ys.β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβB : βB ≤ ys.β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβ200 : 200 ≤ ys.β := le_trans (le_max_right _ _) hβ
  have hνhalf : (1 / 2 : ℝ) ∈ Icc (1 / 2 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hSt := hS (1 / 2) hνhalf ys.β hβS
  have hB1 := (chartB_bounds hρ hKm hK.1 hK.2 (by linarith : 0 < ys.β)).1
  have hBlo : cK * ys.β ^ pExp ρ ≤ ys.B ρ := by
    unfold ChartState.B
    have hrew : (ys.β / ((ρ : ℝ) * Kplus)) ^ pExp ρ = cK * ys.β ^ pExp ρ := by
      rw [show ys.β / ((ρ : ℝ) * Kplus) = (1 / ((ρ : ℝ) * Kplus)) * ys.β by ring,
        Real.mul_rpow (by positivity) (by linarith)]
    rwa [hrew] at hB1
  have hsm := hB_sm (1 / 2) hνhalf ys.β hβB
  rw [PosPoly.eval_oneAddPow, pow_one] at hsm
  have hC0_le : C0 * (1 + refA (1 / 2) ys.β) ≤ cK / 2 * ys.β ^ pExp ρ := by
    have hmul := mul_le_mul_of_nonneg_right hsm (Real.rpow_pos_of_pos (by linarith : 0 < ys.β) (pExp ρ)).le
    rw [mul_assoc, ← Real.rpow_add (by linarith : 0 < ys.β), neg_add_cancel, Real.rpow_zero, mul_one] at hmul
    linarith
  have hcalW_le : calW ys.β ≤ 4 * refA (1 / 2) ys.β := by
    unfold calW
    have hlogβ : Real.log ys.β ≤ refA (1 / 2) ys.β := hSt.2.1
    have hll : Real.log (Real.log ys.β) ≤ Real.log ys.β := by
      have h1 : 0 < Real.log ys.β := Real.log_pos (by linarith)
      linarith [Real.log_le_sub_one_of_pos h1]
    linarith
  have hdiff : 2 * |Real.log R| + 10 ≤ ys.B ρ - calW ys.β := by
    have ha0 : 0 ≤ refA (1 / 2) ys.β := by linarith [hSt.1]
    have hC0_ge : 4 * refA (1 / 2) ys.β + (2 * |Real.log R| + 10) ≤ C0 * (1 + refA (1 / 2) ys.β) := by
      dsimp only [C0]
      nlinarith only [ha0, abs_nonneg (Real.log R)]
    have hpos : 0 ≤ cK / 2 * ys.β ^ pExp ρ := by positivity
    linarith
  have hlogΞ : Real.log 4 ≤ Real.log (ys.Xi ρ R) := by
    unfold ChartState.Xi ChartState.lam
    unfold ChartState.B at hdiff
    rw [Real.log_div hR.ne' (Real.exp_pos _).ne', Real.log_exp]
    have hlog4 : Real.log 4 ≤ 4 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
    linarith [neg_abs_le (Real.log R), (abs_le.mp hh).2]
  exact (Real.log_le_log_iff (by norm_num) (div_pos hR (Real.exp_pos _))).mp hlogΞ

set_option maxHeartbeats 1400000 in
/-- Reference weight and cut-point scales needed to assemble cold, strip, and hot estimates
for fixed `Kc' ≥ 30` and `Kg' ≥ 110`. -/
private lemma prep_ref_weight_scales {Kc' Kg' : ℝ} (hKc' : 30 ≤ Kc') (hKg' : 110 ≤ Kg') :
    ∃ (Cref βref : ℝ), 1 ≤ Cref ∧ 100 < βref ∧
      ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ β ≥ βref,
        let a := refA ν β
        let P := refP ν β
        let μ := refMu ν β
        let ζ := cutPoint (-Kc') P
        let bg' := cutPoint Kg' P
        50000 ≤ a ∧ 1 ≤ β ∧ β ≤ P ∧ Real.log P ≤ a ∧ a ≤ P ∧
        Real.exp (a / 2) ≤ P ∧ P ≤ 4 * √a * Real.exp (a / 2) ∧
        5 / 8 ≤ ζ ∧ ζ < 1 ∧ 1 ≤ bg' ∧ bg' ≤ 2 ∧
        0 < μ ∧ μ ≤ Cref * a ^ 6 * Real.exp (-(a / (2 * ν))) ∧
        Real.exp (-(a / 2)) ≤ 4 * a / P ∧
        gw a ζ ≤ Cref * a / P ∧
        Real.exp (-(a / (2 * ν))) ≤ Cref * a * μ ∧
        gwNu a ν ζ ≤ Cref * a ^ 6 * μ := by
  obtain ⟨βCF, hCF⟩ := cold_facts canonColdFamily (Kc := Kc') (by linarith)
  obtain ⟨βH1, hH1⟩ := profile_H1_scales canonColdFamily
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βS, _, hS⟩ := ref_scale_bounds
  obtain ⟨Qcut, hQcut_eval⟩ : ∃ Q : PosPoly, ∀ a,
      Q.eval a = 16 * (Kc' + Kg' + |innerC0| + 1) * (1 + a) ^ 2 :=
    ⟨PosPoly.oneAddPow (16 * (Kc' + Kg' + |innerC0| + 1)) (by positivity) 2,
      fun a => PosPoly.eval_oneAddPow _ _ _ _⟩
  obtain ⟨βcut, _, hcut_sm⟩ := posPoly_refA_mul_rpow_neg_le Qcut one_pos (show (0 : ℝ) < 1 / 4 by norm_num)
  set Cref : ℝ := 10 ^ 8
  set βref : ℝ := max (max (max βCF βH1) (max βZ βS)) (max βcut (Real.exp 20))
  have hβref100 : 100 < βref := by
    have he20 : (100 : ℝ) < Real.exp 20 := by
      have h2 : (2 : ℝ) ^ 20 ≤ Real.exp 20 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc (2 : ℝ) ^ 20 ≤ Real.exp 1 ^ 20 := pow_le_pow_left₀ (by norm_num) h1 20
          _ = Real.exp (20 : ℝ) := by rw [← Real.exp_nat_mul]; norm_num
      linarith [show (100 : ℝ) < (2 : ℝ) ^ 20 by norm_num]
    exact lt_of_lt_of_le he20 (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨Cref, βref, by dsimp only [Cref]; norm_num, hβref100, fun ν hν β hβ => ?_⟩
  have hν0 : 0 < ν := by linarith [hν.1]
  have hL2 : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith [hν.1]
  have h1 := le_max_left (max (max βCF βH1) (max βZ βS)) (max βcut (Real.exp 20))
  have h2 := le_max_right (max (max βCF βH1) (max βZ βS)) (max βcut (Real.exp 20))
  have hF := hCF β (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h1) hβ) ν hν
  obtain ⟨hy, hy0⟩ := hZ β (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h1) hβ) ν hν
  obtain ⟨ξm, hξm, hmax, _, _, _, _, hμlo1, hμhi1, _⟩ :=
    hH1 β (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h1) hβ) ν hν _ hy hy0
  have hSt := hS ν hν β (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h1) hβ)
  have hq := hcut_sm ν hν β (le_trans (le_trans (le_max_left _ _) h2) hβ)
  have hβe20 : Real.exp 20 ≤ β := le_trans (le_trans (le_max_right _ _) h2) hβ
  set a := refA ν β
  set P := refP ν β
  set μ := refMu ν β
  set ζ := cutPoint (-Kc') P
  set bg' := cutPoint Kg' P
  have ha50 : 50000 ≤ a := hSt.1
  have ha0 : 0 < a := by linarith
  have hβ1 : 1 ≤ β := by linarith [lt_of_lt_of_le hβref100 hβ]
  have hβ0 : 0 < β := by linarith
  have hβP : β ≤ P := hSt.2.2.2.2.2.1
  have hP0 : 0 < P := lt_of_lt_of_le hβ0 hβP
  have haP : a ≤ P := hSt.2.2.2.2.2.2.1
  have hlogP : Real.log P ≤ a := hF.hlogP
  have hlogP_ge20 : 20 ≤ Real.log P := by
    rw [← Real.log_exp 20]; exact Real.log_le_log (Real.exp_pos _) (hβe20.trans hβP)
  have hPb' : √a * Real.exp (a / 2) ≤ P ∧ P ≤ 4 * √a * Real.exp (a / 2) := Pstar_bounds (by linarith : 1 ≤ a)
  have hPb : Real.exp (a / 2) ≤ P ∧ P ≤ 4 * √a * Real.exp (a / 2) :=
    ⟨(le_mul_of_one_le_left (Real.exp_pos _).le (by rw [Real.le_sqrt zero_le_one ha0.le]; linarith)).trans hPb'.1, hPb'.2⟩
  have hfrac : a * ((Kc' + Kg') * Real.log P + |innerC0|) / P ≤ 1 / 4 := by
    rw [hQcut_eval, Real.rpow_neg_one, ← div_eq_mul_inv] at hq
    have hnum : a * ((Kc' + Kg') * Real.log P + |innerC0|) ≤
        16 * (Kc' + Kg' + |innerC0| + 1) * (1 + a) ^ 2 := by
      have h1' : (Kc' + Kg') * Real.log P + |innerC0| ≤ (Kc' + Kg' + |innerC0| + 1) * (1 + a) := by
        have hm := mul_le_mul_of_nonneg_left (by linarith : Real.log P ≤ 1 + a) (by linarith : 0 ≤ Kc' + Kg')
        have hc := le_mul_of_one_le_right (abs_nonneg innerC0) (by linarith : 1 ≤ 1 + a)
        linarith
      have h2' : a * ((Kc' + Kg') * Real.log P + |innerC0|) ≤ (1 + a) * ((Kc' + Kg' + |innerC0| + 1) * (1 + a)) :=
        mul_le_mul (by linarith) h1' (by positivity) (by positivity)
      nlinarith [sq_nonneg (1 + a), show (0 : ℝ) ≤ Kc' + Kg' + |innerC0| + 1 by positivity]
    calc a * ((Kc' + Kg') * Real.log P + |innerC0|) / P
        ≤ 16 * (Kc' + Kg' + |innerC0| + 1) * (1 + a) ^ 2 / P := div_le_div_of_nonneg_right hnum hP0.le
      _ ≤ 16 * (Kc' + Kg' + |innerC0| + 1) * (1 + a) ^ 2 / β := div_le_div_of_nonneg_left (by positivity) hβ0 hβP
      _ ≤ 1 / 4 := hq
  have hζ_ge : 5 / 8 ≤ ζ := by
    unfold ζ cutPoint
    have h1' : (Kc' * Real.log P + |innerC0|) / P ≤ 1 / 4 := by
      have hle : Kc' * Real.log P + |innerC0| ≤ a * ((Kc' + Kg') * Real.log P + |innerC0|) := by
        have h' : Kc' * Real.log P + |innerC0| ≤ (Kc' + Kg') * Real.log P + |innerC0| := by
          have : 0 ≤ Kg' * Real.log P := by positivity
          linarith
        exact h'.trans (le_mul_of_one_le_left (by positivity) (by linarith))
      exact (div_le_div_of_nonneg_right hle hP0.le).trans hfrac
    have h2' : -((Kc' * Real.log P + |innerC0|) / P) ≤ (-Kc' * Real.log P - innerC0) / P := by
      rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith [le_abs_self innerC0]) hP0.le
    linarith
  have hζ_lt1 : ζ < 1 := by
    have heq : coldZeta Kc' a = ζ := by unfold coldZeta ζ cutPoint P a refP; ring
    rw [← heq]; exact hF.hζ1
  have hbg_ge1 : 1 ≤ bg' := by
    unfold bg' cutPoint
    have hnum : 0 ≤ Kg' * Real.log P - innerC0 := by
      have : 110 * 20 ≤ Kg' * Real.log P := mul_le_mul hKg' hlogP_ge20 (by norm_num) (by linarith)
      linarith [innerC0_bounds.2]
    linarith [div_nonneg hnum hP0.le]
  have hbg_le2 : bg' ≤ 2 := by
    unfold bg' cutPoint
    have hle : Kg' * Real.log P - innerC0 ≤ a * ((Kc' + Kg') * Real.log P + |innerC0|) := by
      have h' : Kg' * Real.log P - innerC0 ≤ (Kc' + Kg') * Real.log P + |innerC0| := by
        have : 0 ≤ Kc' * Real.log P := by positivity
        linarith [neg_abs_le innerC0]
      exact h'.trans (le_mul_of_one_le_left (by positivity) (by linarith))
    have hd : (Kg' * Real.log P - innerC0) / P ≤ 1 / 4 := (div_le_div_of_nonneg_right hle hP0.le).trans hfrac
    linarith
  set Q := asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm
  have hQ_eq : Q = ThermoBlowup.refP canonK canonK' ν β := by
    unfold Q ThermoBlowup.refP asmP; rw [refWmax_eq hξm hmax]
  have hQP : P / 2 ≤ Q ∧ Q ≤ 2 * P := by rw [hQ_eq]; exact hF.hP
  have hQ0 : 0 < Q := by linarith [hQP.1]
  have hLpos : 0 < 1 / ν := div_pos one_pos hν0
  have hμ_lo : (1 / (4 * 10 ^ 5)) * P ^ (-(1 / ν)) ≤ μ := by
    have h1' : (2 * P) ^ (-(1 / ν)) ≤ Q ^ (-(1 / ν)) :=
      Real.rpow_le_rpow_of_nonpos hQ0 hQP.2 (by linarith)
    have h2' : (2 * P) ^ (-(1 / ν)) = (2 : ℝ) ^ (-(1 / ν)) * P ^ (-(1 / ν)) :=
      Real.mul_rpow (by norm_num) hP0.le
    have h2_ge : (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (-(1 / ν)) := by
      calc (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) := by
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]; norm_num
        _ ≤ (2 : ℝ) ^ (-(1 / ν)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hμ_eq : μ = mMu canonK ν (mZero canonK canonK' β ν).2.2.2.1 (mZero canonK canonK' β ν).2.2.1 := rfl
    rw [hμ_eq]
    have h3 : (1 / 4 : ℝ) * P ^ (-(1 / ν)) / 10 ^ 5 ≤ Q ^ (-(1 / ν)) / 10 ^ 5 :=
      div_le_div_of_nonneg_right (by
        calc (1 / 4 : ℝ) * P ^ (-(1 / ν)) ≤ (2 : ℝ) ^ (-(1 / ν)) * P ^ (-(1 / ν)) :=
              mul_le_mul_of_nonneg_right h2_ge (Real.rpow_pos_of_pos hP0 _).le
          _ = (2 * P) ^ (-(1 / ν)) := h2'.symm
          _ ≤ Q ^ (-(1 / ν)) := h1') (by norm_num)
    linarith
  have hμ_hi : μ ≤ 4 * 10 ^ 5 * a ^ 6 * P ^ (-(1 / ν)) := by
    have h1' : Q ^ (-(1 / ν)) ≤ (P / 2) ^ (-(1 / ν)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hQP.1 (by linarith)
    have h2' : (P / 2) ^ (-(1 / ν)) = (2 : ℝ) ^ (1 / ν) * P ^ (-(1 / ν)) := by
      rw [Real.div_rpow hP0.le (by norm_num), show (2 : ℝ) ^ (-(1 / ν)) = ((2 : ℝ) ^ (1 / ν))⁻¹ from Real.rpow_neg (by norm_num) _,
        div_inv_eq_mul, mul_comm]
    have h2_le : (2 : ℝ) ^ (1 / ν) ≤ 4 := by
      calc (2 : ℝ) ^ (1 / ν) ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hL2
        _ = 4 := by rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
    have hμ_eq : μ = mMu canonK ν (mZero canonK canonK' β ν).2.2.2.1 (mZero canonK canonK' β ν).2.2.1 := rfl
    rw [hμ_eq]
    have h3 : Q ^ (-(1 / ν)) ≤ 4 * P ^ (-(1 / ν)) := by
      calc Q ^ (-(1 / ν)) ≤ (2 : ℝ) ^ (1 / ν) * P ^ (-(1 / ν)) := by rwa [h2'] at h1'
        _ ≤ 4 * P ^ (-(1 / ν)) := mul_le_mul_of_nonneg_right h2_le (Real.rpow_pos_of_pos hP0 _).le
    calc mMu canonK ν (mZero canonK canonK' β ν).2.2.2.1 (mZero canonK canonK' β ν).2.2.1
        ≤ 10 ^ 5 * a ^ 6 * Q ^ (-(1 / ν)) := hμhi1
      _ ≤ 10 ^ 5 * a ^ 6 * (4 * P ^ (-(1 / ν))) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 4 * 10 ^ 5 * a ^ 6 * P ^ (-(1 / ν)) := by ring
  have hμ_exp : μ ≤ Cref * a ^ 6 * Real.exp (-(a / (2 * ν))) := by
    have hP_exp : P ^ (-(1 / ν)) ≤ Real.exp (-(a / (2 * ν))) := by
      have h1' : P ^ (-(1 / ν)) ≤ (Real.exp (a / 2)) ^ (-(1 / ν)) :=
        Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hPb.1 (by linarith)
      rwa [← Real.exp_mul, show a / 2 * -(1 / ν) = -(a / (2 * ν)) by ring] at h1'
    calc μ ≤ 4 * 10 ^ 5 * a ^ 6 * P ^ (-(1 / ν)) := hμ_hi
      _ ≤ Cref * a ^ 6 * Real.exp (-(a / (2 * ν))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by dsimp only [Cref]; norm_num) (by positivity))
            hP_exp (Real.rpow_pos_of_pos hP0 _).le (by positivity)
  have hexp_a2 : Real.exp (-(a / 2)) ≤ 4 * a / P := by
    have hsq : √a ≤ a := by rw [Real.sqrt_le_left ha0.le]; exact le_self_pow₀ (by linarith) two_ne_zero
    have hmul := mul_le_mul_of_nonneg_left hPb.2 (Real.exp_pos (-(a / 2))).le
    have hinv : Real.exp (-(a / 2)) * (4 * √a * Real.exp (a / 2)) = 4 * √a := by
      calc Real.exp (-(a / 2)) * (4 * √a * Real.exp (a / 2))
          = 4 * √a * (Real.exp (-(a / 2)) * Real.exp (a / 2)) := by ring
        _ = 4 * √a := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [le_div_iff₀ hP0]; linarith
  have h1mζ2 : a * (1 - ζ ^ 2) / 2 ≤ 1 / 2 := by
    have h1m : 1 - ζ ≤ (Kc' * Real.log P + |innerC0|) / P := by
      unfold ζ cutPoint
      have h' : -(Kc' * Real.log P + |innerC0|) ≤ -Kc' * Real.log P - innerC0 := by linarith [le_abs_self innerC0]
      have hd := div_le_div_of_nonneg_right h' hP0.le
      rw [neg_div] at hd; linarith
    have h1m_le : a * (1 - ζ) ≤ 1 / 4 := by
      have h1' : a * (1 - ζ) ≤ a * ((Kc' * Real.log P + |innerC0|) / P) :=
        mul_le_mul_of_nonneg_left h1m ha0.le
      have h2' : a * ((Kc' * Real.log P + |innerC0|) / P) ≤ a * ((Kc' + Kg') * Real.log P + |innerC0|) / P := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (by nlinarith : Kc' * Real.log P + |innerC0| ≤ (Kc' + Kg') * Real.log P + |innerC0|) ha0.le) hP0.le
      exact h1'.trans (h2'.trans hfrac)
    have hfac : a * (1 - ζ ^ 2) / 2 = a * (1 - ζ) * ((1 + ζ) / 2) := by ring
    rw [hfac]
    have h1m_nn : 0 ≤ a * (1 - ζ) := mul_nonneg ha0.le (by linarith)
    nlinarith
  have hgw_ζ : gw a ζ ≤ Cref * a / P := by
    unfold gw
    have h1' : Real.exp (-(a * ζ ^ 2) / 2) ≤ Real.exp (1 / 2 : ℝ) * Real.exp (-(a / 2)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have : -(a * ζ ^ 2) / 2 = a * (1 - ζ ^ 2) / 2 - a / 2 := by ring
      linarith
    have hehalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
      exact le_of_lt (lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq)
    calc Real.exp (-(a * ζ ^ 2) / 2) ≤ 2 * (4 * a / P) :=
          h1'.trans (mul_le_mul hehalf hexp_a2 (Real.exp_pos _).le (by norm_num))
      _ = 8 * a / P := by ring
      _ ≤ Cref * a / P := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp only [Cref]; norm_num) ha0.le) hP0.le
  have hexp_nu : Real.exp (-(a / (2 * ν))) ≤ (16 * a) * P ^ (-(1 / ν)) := by
    have h3 : P ^ (1 / ν) ≤ (4 * √a * Real.exp (a / 2)) ^ (1 / ν) :=
      Real.rpow_le_rpow hP0.le hPb.2 (by positivity)
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul,
      show a / 2 * (1 / ν) = a / (2 * ν) by ring] at h3
    have h4sq : (4 * √a) ^ (1 / ν) ≤ 16 * a := by
      have hge1 : 1 ≤ 4 * √a := by
        have : 1 ≤ √a := by rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt (by linarith)
        linarith
      calc (4 * √a) ^ (1 / ν) ≤ (4 * √a) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge1 hL2
        _ = 16 * a := by rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, mul_pow, Real.sq_sqrt ha0.le]; norm_num
    have h3' : P ^ (1 / ν) ≤ (16 * a) * Real.exp (a / (2 * ν)) :=
      h3.trans (mul_le_mul_of_nonneg_right h4sq (Real.exp_pos _).le)
    have hmul := mul_le_mul_of_nonneg_left h3' (mul_pos (Real.exp_pos (-(a / (2 * ν)))) (Real.rpow_pos_of_pos hP0 (-(1 / ν)))).le
    have hL : Real.exp (-(a / (2 * ν))) * P ^ (-(1 / ν)) * P ^ (1 / ν) = Real.exp (-(a / (2 * ν))) := by
      rw [mul_assoc, ← Real.rpow_add hP0, neg_add_cancel, Real.rpow_zero, mul_one]
    have hR : Real.exp (-(a / (2 * ν))) * P ^ (-(1 / ν)) * (16 * a * Real.exp (a / (2 * ν))) =
        16 * a * P ^ (-(1 / ν)) := by
      calc Real.exp (-(a / (2 * ν))) * P ^ (-(1 / ν)) * (16 * a * Real.exp (a / (2 * ν)))
          = (Real.exp (-(a / (2 * ν))) * Real.exp (a / (2 * ν))) * (16 * a * P ^ (-(1 / ν))) := by ring
        _ = 16 * a * P ^ (-(1 / ν)) := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    linarith
  have hPinv_μ : P ^ (-(1 / ν)) ≤ 4 * 10 ^ 5 * μ := by linarith
  have hexp_nu_μ : Real.exp (-(a / (2 * ν))) ≤ Cref * a * μ := by
    calc Real.exp (-(a / (2 * ν))) ≤ 16 * a * (4 * 10 ^ 5 * μ) :=
          hexp_nu.trans (mul_le_mul_of_nonneg_left hPinv_μ (by positivity))
      _ = 64 * 10 ^ 5 * a * μ := by ring
      _ ≤ Cref * a * μ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (by dsimp only [Cref]; norm_num) ha0.le) hF.hmu.le
  have hgwNu_ζ : gwNu a ν ζ ≤ Cref * a ^ 6 * μ := by
    unfold gwNu
    have h1' : Real.exp (-(a / ν * ζ ^ 2) / 2) ≤ Real.exp 1 * Real.exp (-(a / (2 * ν))) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have hdiv : a * (1 - ζ ^ 2) / (2 * ν) ≤ 1 := by
        have h1m_nn : 0 ≤ a * (1 - ζ ^ 2) / 2 := by
          have : ζ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (by linarith) hζ_lt1.le 2
          exact div_nonneg (mul_nonneg ha0.le (by linarith)) (by norm_num)
        rw [show a * (1 - ζ ^ 2) / (2 * ν) = (a * (1 - ζ ^ 2) / 2) * (1 / ν) by ring]
        exact (mul_le_mul h1mζ2 hL2 (by positivity) (by norm_num)).trans (by norm_num)
      have heq : -(a / ν * ζ ^ 2) / 2 = a * (1 - ζ ^ 2) / (2 * ν) - a / (2 * ν) := by ring
      linarith
    have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have h3a : 3 * a ≤ a ^ 6 := by
      have ha5 : (3 : ℝ) ≤ a ^ 5 := (by norm_num : (3 : ℝ) ≤ 50000 ^ 5).trans (pow_le_pow_left₀ (by norm_num) ha50 5)
      have := mul_le_mul_of_nonneg_left ha5 ha0.le
      linarith [pow_succ' a 5]
    calc Real.exp (-(a / ν * ζ ^ 2) / 2)
        ≤ 3 * (Cref * a * μ) := h1'.trans (mul_le_mul he1 hexp_nu_μ (Real.exp_pos _).le (by norm_num))
      _ = Cref * (3 * a) * μ := by ring
      _ ≤ Cref * a ^ 6 * μ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3a (by positivity)) hF.hmu.le
  exact ⟨ha50, hβ1, hβP, hlogP, haP, hPb.1, hPb.2, hζ_ge, hζ_lt1, hbg_ge1, hbg_le2,
    hF.hmu, hμ_exp, hexp_a2, hgw_ζ, hexp_nu_μ, hgwNu_ζ⟩

/-! ### Section 3: Modular single-time assembly across cold `[0, ζ]`, strip `[ζ, bg']`, and hot `[bg', ∞)` -/

/-- Splits a nonnegative integral over `Ioi 0` into `Ioc 0 ζ`, `Ioc ζ bg'`, and `Ioi bg'`. -/
private lemma integral_Ioi_split3 {ζ bg' : ℝ} (h0ζ : 0 < ζ) (hζb : ζ < bg') {f : ℝ → ℝ}
    (h1 : IntegrableOn f (Ioc 0 ζ)) (h2 : IntegrableOn f (Ioc ζ bg')) (h3 : IntegrableOn f (Ioi bg')) :
    ∫ x in Ioi (0 : ℝ), f x = (∫ x in Ioc 0 ζ, f x) + ((∫ x in Ioc ζ bg', f x) + ∫ x in Ioi bg', f x) := by
  have hunion2 : Ioc ζ bg' ∪ Ioi bg' = Ioi ζ := Ioc_union_Ioi_eq_Ioi hζb.le
  have hdisj2 : Disjoint (Ioc ζ bg') (Ioi bg') := Ioc_disjoint_Ioi_same
  have hunion1 : Ioc 0 ζ ∪ Ioi ζ = Ioi 0 := Ioc_union_Ioi_eq_Ioi h0ζ.le
  have hdisj1 : Disjoint (Ioc 0 ζ) (Ioi ζ) := Ioc_disjoint_Ioi_same
  have h23 : IntegrableOn f (Ioi ζ) := by rw [← hunion2]; exact h2.union h3
  rw [← hunion1, setIntegral_union hdisj1 measurableSet_Ioi h1 h23,
    ← hunion2, setIntegral_union hdisj2 measurableSet_Ioi h2 h3]

set_option maxHeartbeats 1200000 in
/-- Single-time assembly of the 6 `q`-independent conclusions of `rawprepv5:theorem` from
cold (`[0, ζ]`), strip (`[ζ, bg']`), and hot (`[bg', ∞)`) estimates. -/
private lemma prep_combine_base
    {ν a P μ Δ ζ bg' Kin H Jsp Jf Ksum Cref Ccold Cstrip Ctv Ctf C8 Cnu4 Cnu8 : ℝ}
    {DVu DVv : ℝ → ℝ}
    (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (ha : 50000 ≤ a) (hP : 1 ≤ P)
    (hlogP : Real.log P ≤ a) (haP : a ≤ P) (hexpP : Real.exp (a / 2) ≤ P)
    (hμ0 : 0 < μ) (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (hζ0 : 5 / 8 ≤ ζ) (hζ1 : ζ < 1) (hbg1 : 1 ≤ bg') (hbg2 : bg' ≤ 2)
    (hKin : bg' ≤ cutPoint Kin P) (hH : 0 ≤ H) (hHJf : H ≤ Jf) (hJsp : 4 ≤ Jsp)
    (hKsum : 0 ≤ Ksum) (hCref : 1 ≤ Cref)
    (hCcold : 0 ≤ Ccold) (hCstrip : 0 ≤ Cstrip) (hCtv : 0 ≤ Ctv) (hCtf : 0 ≤ Ctf)
    (hC8 : 0 < C8) (hCnu4 : 0 < Cnu4) (hCnu8 : 0 < Cnu8)
    (hμ_exp : μ ≤ Cref * a ^ 6 * Real.exp (-(a / (2 * ν))))
    (hexp_a2 : Real.exp (-(a / 2)) ≤ 4 * a / P)
    (hgw_ζ : gw a ζ ≤ Cref * a / P)
    (hexp_nu : Real.exp (-(a / (2 * ν))) ≤ Cref * a * μ)
    (hgwNu_ζ : gwNu a ν ζ ≤ Cref * a ^ 6 * μ)
    (hstrip_len : bg' - ζ ≤ Ksum * Real.log P / P)
    (htail8 : IntegrableOn (fun x => (1 + x) ^ 8 * gw a x) (Ioi bg') ∧
      ∫ x in Ioi bg', (1 + x) ^ 8 * gw a x ≤ C8 * Real.exp (-(a / 2)))
    (htailnu4 : IntegrableOn (fun x => (1 + x) ^ 4 * gwNu a ν x) (Ioi bg') ∧
      ∫ x in Ioi bg', (1 + x) ^ 4 * gwNu a ν x ≤ Cnu4 * Real.exp (-(a / (2 * ν))))
    (htailnu8 : IntegrableOn (fun x => (1 + x) ^ 8 * gwNu a ν x) (Ioi bg') ∧
      ∫ x in Ioi bg', (1 + x) ^ 8 * gwNu a ν x ≤ Cnu8 * Real.exp (-(a / (2 * ν))))
    (hDVu_c0 : ContinuousOn DVu (Icc 0 bg')) (hDVv_c0 : ContinuousOn DVv (Icc 0 bg'))
    (hDVu_ci : ContinuousOn DVu (Ioi 0)) (hDVv_ci : ContinuousOn DVv (Ioi 0))
    (hc_pt : ∀ x ∈ Icc 0 ζ, |DVu x| ≤ Ccold * μ * P * Δ / gwNu a ν x ∧ |DVv x| ≤ Ccold * Δ * (1 + x ^ 2 / gw a x))
    (hc_x2 : √(∫ x in Icc 0 ζ, (DVu x ^ 2 + DVv x ^ 2) * gw a x) ≤ Ccold * √P * Δ)
    (hc_m1 : (∫ x in Icc 0 ζ, gwNu a ν x * |DVu x|) ≤ Ccold * μ * P * Δ)
    (hc_m2 : √(∫ x in Icc 0 ζ, DVu x ^ 2 * gwNu a ν x) ≤ Ccold * √μ * P * Δ)
    (hs_pt : ∀ x ∈ Icc ζ bg', |DVu x| + |DVv x| ≤ Cstrip * P * Δ)
    (hh_v3 : ∀ x ∈ Icc bg' 3, |DVv x| ≤ Ctv * P * Δ)
    (hh_v : ∀ x ≥ bg', |DVv x| ≤ Ctv * P * Δ * (1 + x) ^ (5 / 2 : ℝ))
    (hh_u : ∀ x ≥ bg', |DVu x| ≤ Ctf * Δ ^ 2 * P ^ (-Jf - 1) * (1 + x) ^ (7 / 2 : ℝ)) :
    let gu := fun x => DVu x / (P * Δ)
    let gv := fun x => DVv x / (P * Δ)
    let Msup := (Cref * a ^ 6 + 2) * Ccold + Cstrip + 256 * Ctf + Ctv
    let Mx2 := Ccold + √(Ksum * Cref) * Cstrip * a + 2 * √C8 * (Ctf + Ctv) * a
    let Mm1 := Ccold + Ksum * Cref * Cstrip * a ^ 7 + Cnu4 * Cref * Ctf * a
    let Mm2 := Ccold + √(Ksum * Cref) * Cstrip * a ^ 3 + √(Cnu8 * Cref) * Ctf * a
    prepFnNorm a P H Jsp Kin gu gv ≤ Mx2 + Msup + Ctf ∧
    x2Norm a DVu DVv ≤ Mx2 * √P * Δ ∧
    (∀ x ∈ Icc 0 3, |DVu x| + |DVv x| ≤ Msup * P * Δ) ∧
    xNuMass a ν DVu ≤ Mm1 * μ * P * Δ ∧
    xNuNorm a ν DVu ≤ Mm2 * √μ * P * Δ ∧
    (∀ x ≥ 0, |gu x| + |gv x| ≤ Msup * (1 + x) ^ 4) := by
  intro gu gv Msup Mx2 Mm1 Mm2
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < P := by linarith
  have hν0 : 0 < ν := by linarith [hν.1]
  have hPΔ0 : 0 < P * Δ := mul_pos hP0 hΔ0
  have h0ζ : 0 < ζ := by linarith
  have hζb : ζ < bg' := by linarith
  -- Step 1: Hot simplified fuel & temp bounds on `x ≥ bg'`
  have hhu_tail : ∀ x ≥ bg', |gu x| ≤ Ctf * P ^ (-H) * (1 + x) ^ (4 : ℝ) := fun x hx => by
    have h1x : 1 ≤ 1 + x := by linarith
    have hpow : (1 + x) ^ (7 / 2 : ℝ) ≤ (1 + x) ^ (4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1x (by norm_num)
    have hPexp : P ^ (-Jf - 2) ≤ P ^ (-H) :=
      Real.rpow_le_rpow_of_exponent_le hP (by linarith)
    have hDVu_div : |gu x| = |DVu x| / (P * Δ) := by dsimp only [gu]; rw [abs_div, abs_of_pos hPΔ0]
    rw [hDVu_div]
    have hrew : Ctf * Δ ^ 2 * P ^ (-Jf - 1) * (1 + x) ^ (7 / 2 : ℝ) / (P * Δ) =
        Ctf * Δ * P ^ (-Jf - 2) * (1 + x) ^ (7 / 2 : ℝ) := by
      have hPr : P ^ (-Jf - 1) / P = P ^ (-Jf - 2) := by
        rw [← Real.rpow_sub_one hP0.ne']; congr 1; ring
      calc Ctf * Δ ^ 2 * P ^ (-Jf - 1) * (1 + x) ^ (7 / 2 : ℝ) / (P * Δ)
          = Ctf * (Δ ^ 2 / Δ) * (P ^ (-Jf - 1) / P) * (1 + x) ^ (7 / 2 : ℝ) := by ring
        _ = Ctf * Δ * P ^ (-Jf - 2) * (1 + x) ^ (7 / 2 : ℝ) := by rw [sq, mul_div_cancel_right₀ _ hΔ0.ne', hPr]
    calc |DVu x| / (P * Δ) ≤ Ctf * Δ ^ 2 * P ^ (-Jf - 1) * (1 + x) ^ (7 / 2 : ℝ) / (P * Δ) :=
          div_le_div_of_nonneg_right (hh_u x hx) hPΔ0.le
      _ = Ctf * Δ * P ^ (-Jf - 2) * (1 + x) ^ (7 / 2 : ℝ) := hrew
      _ ≤ Ctf * 1 * P ^ (-H) * (1 + x) ^ (4 : ℝ) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hΔ1 hCtf) hPexp
            (Real.rpow_pos_of_pos hP0 _).le (by positivity)) hpow
            (Real.rpow_nonneg (by linarith) _) (by positivity)
      _ = Ctf * P ^ (-H) * (1 + x) ^ (4 : ℝ) := by ring
  have hhu_4 : ∀ x ≥ bg', |DVu x| ≤ Ctf * P * Δ * (1 + x) ^ 4 := fun x hx => by
    have h1 := hhu_tail x hx
    have hPH1 : P ^ (-H) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP (by linarith)
    have h4eq : (1 + x) ^ (4 : ℝ) = (1 + x) ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h4eq] at h1
    have hgu_le : |gu x| ≤ Ctf * (1 + x) ^ 4 :=
      h1.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hCtf hPH1) (pow_nonneg (by linarith) _))
    have hmul := mul_le_mul_of_nonneg_right hgu_le hPΔ0.le
    have hL : |gu x| * (P * Δ) = |DVu x| := by
      dsimp only [gu]; rw [abs_div, abs_of_pos hPΔ0, div_mul_cancel₀ _ hPΔ0.ne']
    linarith
  have hhv_4 : ∀ x ≥ bg', |DVv x| ≤ Ctv * P * Δ * (1 + x) ^ 4 := fun x hx => by
    have hpow : (1 + x) ^ (5 / 2 : ℝ) ≤ (1 + x) ^ 4 := by
      calc (1 + x) ^ (5 / 2 : ℝ) ≤ (1 + x) ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = (1 + x) ^ 4 := by rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact (hh_v x hx).trans (mul_le_mul_of_nonneg_left hpow (by positivity))
  -- Step 2: Pointwise sup on `Icc 0 3` and global `(1 + x)^4` envelope
  have hsup3 : ∀ x ∈ Icc (0 : ℝ) 3, |DVu x| + |DVv x| ≤ Msup * P * Δ := fun x hx => by
    by_cases hxζ : x ≤ ζ
    · have hcx := hc_pt x ⟨hx.1, hxζ⟩
      have hx2 : x ^ 2 ≤ 1 := by
        have : x ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hx.1 (hxζ.trans hζ1.le) 2
        linarith
      have hgw_ge : Real.exp (-(a / 2)) ≤ gw a x := by
        unfold gw; apply Real.exp_le_exp.mpr; nlinarith
      have hgwNu_ge : Real.exp (-(a / (2 * ν))) ≤ gwNu a ν x := by
        unfold gwNu; apply Real.exp_le_exp.mpr
        have hrew1 : -(a / (2 * ν)) = -(a / ν) / 2 := by ring
        have hrew2 : -(a / ν * x ^ 2) / 2 = -(a / ν) / 2 * x ^ 2 := by ring
        have haν : 0 ≤ a / ν := div_nonneg ha0.le hν0.le
        nlinarith
      have hDu_le : |DVu x| ≤ Cref * a ^ 6 * Ccold * P * Δ := by
        have hμ_div : μ / gwNu a ν x ≤ Cref * a ^ 6 := by
          rw [div_le_iff₀ (by unfold gwNu; exact Real.exp_pos _)]
          exact hμ_exp.trans (mul_le_mul_of_nonneg_left hgwNu_ge (by positivity))
        calc |DVu x| ≤ Ccold * μ * P * Δ / gwNu a ν x := hcx.1
          _ = Ccold * P * Δ * (μ / gwNu a ν x) := by ring
          _ ≤ Ccold * P * Δ * (Cref * a ^ 6) := mul_le_mul_of_nonneg_left hμ_div (by positivity)
          _ = Cref * a ^ 6 * Ccold * P * Δ := by ring
      have hDv_le : |DVv x| ≤ 2 * Ccold * P * Δ := by
        have hx2_gw : x ^ 2 / gw a x ≤ P := by
          rw [div_le_iff₀ (gw_pos a x)]
          have h1 : 1 ≤ P * Real.exp (-(a / 2)) := by
            have := mul_le_mul_of_nonneg_right hexpP (Real.exp_pos (-(a / 2))).le
            rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
          calc x ^ 2 ≤ 1 := hx2
            _ ≤ P * Real.exp (-(a / 2)) := h1
            _ ≤ P * gw a x := mul_le_mul_of_nonneg_left hgw_ge hP0.le
        calc |DVv x| ≤ Ccold * Δ * (1 + x ^ 2 / gw a x) := hcx.2
          _ ≤ Ccold * Δ * (1 + P) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ ≤ Ccold * Δ * (2 * P) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = 2 * Ccold * P * Δ := by ring
      have htot : |DVu x| + |DVv x| ≤ ((Cref * a ^ 6 + 2) * Ccold) * P * Δ := by linarith
      have hM : (Cref * a ^ 6 + 2) * Ccold ≤ Msup := by dsimp only [Msup]; linarith
      exact htot.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM hP0.le) hΔ0.le)
    · push Not at hxζ
      by_cases hxbg : x ≤ bg'
      · have hs := hs_pt x ⟨hxζ.le, hxbg⟩
        have hM : Cstrip ≤ Msup := by
          dsimp only [Msup]
          have hnn : 0 ≤ (Cref * a ^ 6 + 2) * Ccold := by positivity
          linarith
        exact hs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM hP0.le) hΔ0.le)
      · push Not at hxbg
        have hv := hh_v3 x ⟨hxbg.le, hx.2⟩
        have hu : |DVu x| ≤ 256 * Ctf * P * Δ := by
          have h4 : (1 + x) ^ 4 ≤ 256 := by
            have : (1 + x) ^ 4 ≤ (4 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith [hx.1]) (by linarith [hx.2]) 4
            linarith [show (4 : ℝ) ^ 4 = 256 by norm_num]
          calc |DVu x| ≤ Ctf * P * Δ * (1 + x) ^ 4 := hhu_4 x hxbg.le
            _ ≤ Ctf * P * Δ * 256 := mul_le_mul_of_nonneg_left h4 (by positivity)
            _ = 256 * Ctf * P * Δ := by ring
        have hM : 256 * Ctf + Ctv ≤ Msup := by
          dsimp only [Msup]
          have hnn : 0 ≤ (Cref * a ^ 6 + 2) * Ccold := by positivity
          linarith
        have htot : |DVu x| + |DVv x| ≤ (256 * Ctf + Ctv) * P * Δ := by linarith
        exact htot.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM hP0.le) hΔ0.le)
  have hsup3_g : ∀ x ∈ Icc (0 : ℝ) 3, |gu x| + |gv x| ≤ Msup := fun x hx => by
    dsimp only [gu, gv]
    rw [abs_div, abs_div, abs_of_pos hPΔ0, ← add_div, div_le_iff₀ hPΔ0]
    linarith [hsup3 x hx]
  have hglob_g : ∀ x ≥ 0, |gu x| + |gv x| ≤ Msup * (1 + x) ^ 4 := fun x hx => by
    by_cases hx3 : x ≤ 3
    · have h14 : 1 ≤ (1 + x) ^ 4 := one_le_pow₀ (by linarith)
      have hMnn : 0 ≤ Msup := by dsimp only [Msup]; positivity
      exact (hsup3_g x ⟨hx, hx3⟩).trans (le_mul_of_one_le_right hMnn h14)
    · push Not at hx3
      have hxbg : bg' ≤ x := by linarith
      dsimp only [gu, gv]
      rw [abs_div, abs_div, abs_of_pos hPΔ0, ← add_div, div_le_iff₀ hPΔ0]
      have hsum : |DVu x| + |DVv x| ≤ (Ctf + Ctv) * (1 + x) ^ 4 * (P * Δ) := by
        linarith [hhu_4 x hxbg, hhv_4 x hxbg]
      have hM : Ctf + Ctv ≤ Msup := by
        dsimp only [Msup]
        have hnn : 0 ≤ (Cref * a ^ 6 + 2) * Ccold := by positivity
        linarith
      exact hsum.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM (pow_nonneg (by linarith) _)) hPΔ0.le)
  -- Step 3: Common `x2Norm a DVu DVv ≤ Mx2 * √P * Δ`
  have hmeas_x2 : AEStronglyMeasurable (fun x => (DVu x ^ 2 + DVv x ^ 2) * gw a x) (volume.restrict (Ioi bg')) :=
    (((hDVu_ci.mono (Ioi_subset_Ioi (by linarith))).pow 2).add
      ((hDVv_ci.mono (Ioi_subset_Ioi (by linarith))).pow 2)).mul (continuous_gw a).continuousOn
      |>.aestronglyMeasurable measurableSet_Ioi
  have hint_x2_1 : IntegrableOn (fun x => (DVu x ^ 2 + DVv x ^ 2) * gw a x) (Ioc 0 ζ) :=
    ((((hDVu_c0.mono (Icc_subset_Icc_right hζb.le)).pow 2).add
      ((hDVv_c0.mono (Icc_subset_Icc_right hζb.le)).pow 2)).mul (continuous_gw a).continuousOn).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hint_x2_2 : IntegrableOn (fun x => (DVu x ^ 2 + DVv x ^ 2) * gw a x) (Ioc ζ bg') :=
    ((((hDVu_c0.mono (Icc_subset_Icc_left h0ζ.le)).pow 2).add
      ((hDVv_c0.mono (Icc_subset_Icc_left h0ζ.le)).pow 2)).mul (continuous_gw a).continuousOn).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hdom_x2_3 : ∀ x ∈ Ioi bg', (DVu x ^ 2 + DVv x ^ 2) * gw a x ≤
      ((Ctf + Ctv) ^ 2 * P ^ 2 * Δ ^ 2) * ((1 + x) ^ 8 * gw a x) := fun x hx => by
    have h1 := hhu_4 x hx.le
    have h2 := hhv_4 x hx.le
    have hsq1 : DVu x ^ 2 ≤ (Ctf * P * Δ * (1 + x) ^ 4) ^ 2 := by
      rw [← sq_abs (DVu x)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hsq2 : DVv x ^ 2 ≤ (Ctv * P * Δ * (1 + x) ^ 4) ^ 2 := by
      rw [← sq_abs (DVv x)]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have hsum : DVu x ^ 2 + DVv x ^ 2 ≤ (Ctf + Ctv) ^ 2 * P ^ 2 * Δ ^ 2 * (1 + x) ^ 8 := by
      have hcross : 0 ≤ 2 * Ctf * Ctv * P ^ 2 * Δ ^ 2 * (1 + x) ^ 8 := by positivity
      linarith [show (Ctf * P * Δ * (1 + x) ^ 4) ^ 2 + (Ctv * P * Δ * (1 + x) ^ 4) ^ 2 +
          2 * Ctf * Ctv * P ^ 2 * Δ ^ 2 * (1 + x) ^ 8 = (Ctf + Ctv) ^ 2 * P ^ 2 * Δ ^ 2 * (1 + x) ^ 8 by ring]
    calc (DVu x ^ 2 + DVv x ^ 2) * gw a x
        ≤ ((Ctf + Ctv) ^ 2 * P ^ 2 * Δ ^ 2 * (1 + x) ^ 8) * gw a x := mul_le_mul_of_nonneg_right hsum (gw_pos a x).le
      _ = ((Ctf + Ctv) ^ 2 * P ^ 2 * Δ ^ 2) * ((1 + x) ^ 8 * gw a x) := by ring
  have hint_x2_3 : IntegrableOn (fun x => (DVu x ^ 2 + DVv x ^ 2) * gw a x) (Ioi bg') := by
    refine Integrable.mono' (htail8.1.const_mul ((Ctf + Ctv) ^ 2 * P ^ 2 * Δ ^ 2)) hmeas_x2 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le)]
    exact hdom_x2_3 x hx
  have hx2_piece1 : √(∫ x in Ioc 0 ζ, (DVu x ^ 2 + DVv x ^ 2) * gw a x) ≤ Ccold * √P * Δ := by
    rw [← MeasureTheory.integral_Icc_eq_integral_Ioc]; exact hc_x2
  have hx2_piece2 : √(∫ x in Ioc ζ bg', (DVu x ^ 2 + DVv x ^ 2) * gw a x) ≤
      √(Ksum * Cref) * Cstrip * a * √P * Δ := by
    have hpt : ∀ x ∈ Ioc ζ bg', (DVu x ^ 2 + DVv x ^ 2) * gw a x ≤
        (Cstrip * P * Δ) ^ 2 * (Cref * a / P) := fun x hx => by
      have hs := hs_pt x ⟨hx.1.le, hx.2⟩
      have hsq : DVu x ^ 2 + DVv x ^ 2 ≤ (Cstrip * P * Δ) ^ 2 := by
        have h1 : DVu x ^ 2 + DVv x ^ 2 ≤ (|DVu x| + |DVv x|) ^ 2 := by
          nlinarith [sq_abs (DVu x), sq_abs (DVv x), abs_nonneg (DVu x), abs_nonneg (DVv x)]
        exact h1.trans (pow_le_pow_left₀ (by positivity) hs 2)
      have hgw_le : gw a x ≤ Cref * a / P := by
        have hdec : gw a x ≤ gw a ζ := by
          unfold gw; apply Real.exp_le_exp.mpr
          have : ζ ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ h0ζ.le hx.1.le 2
          nlinarith
        exact hdec.trans hgw_ζ
      exact mul_le_mul hsq hgw_le (gw_pos a x).le (sq_nonneg _)
    have hint_c : IntegrableOn (fun _ : ℝ => (Cstrip * P * Δ) ^ 2 * (Cref * a / P)) (Ioc ζ bg') :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hmono := setIntegral_mono_on hint_x2_2 hint_c measurableSet_Ioc hpt
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hζb.le] at hmono
    have hlogP_nn : 0 ≤ Real.log P := Real.log_nonneg hP
    have hbound : (bg' - ζ) * ((Cstrip * P * Δ) ^ 2 * (Cref * a / P)) ≤
        (√(Ksum * Cref) * Cstrip * a * √P * Δ) ^ 2 := by
      have h1 : (bg' - ζ) * ((Cstrip * P * Δ) ^ 2 * (Cref * a / P)) ≤
          (Ksum * Real.log P / P) * ((Cstrip * P * Δ) ^ 2 * (Cref * a / P)) :=
        mul_le_mul_of_nonneg_right hstrip_len (by positivity)
      have h2 : (Ksum * Real.log P / P) * ((Cstrip * P * Δ) ^ 2 * (Cref * a / P)) =
          (Ksum * Cref) * Cstrip ^ 2 * a * Real.log P * Δ ^ 2 := by
        field_simp [hP0.ne']
      have h3 : (Ksum * Cref) * Cstrip ^ 2 * a * Real.log P * Δ ^ 2 ≤
          (Ksum * Cref) * Cstrip ^ 2 * a ^ 2 * P * Δ ^ 2 := by
        have hlp : a * Real.log P ≤ a ^ 2 * P := by
          have : a * Real.log P ≤ a * a := mul_le_mul_of_nonneg_left hlogP ha0.le
          have : a * a = a ^ 2 := (sq a).symm
          have : a ^ 2 ≤ a ^ 2 * P := le_mul_of_one_le_right (sq_nonneg a) hP
          linarith
        have hfac : 0 ≤ Ksum * Cref * Cstrip ^ 2 * Δ ^ 2 := by positivity
        have hm := mul_le_mul_of_nonneg_left hlp hfac
        linarith only [hm]
      have h4 : (√(Ksum * Cref) * Cstrip * a * √P * Δ) ^ 2 =
          (Ksum * Cref) * Cstrip ^ 2 * a ^ 2 * P * Δ ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hP0.le]
      linarith
    calc √(∫ x in Ioc ζ bg', (DVu x ^ 2 + DVv x ^ 2) * gw a x)
        ≤ √((√(Ksum * Cref) * Cstrip * a * √P * Δ) ^ 2) := Real.sqrt_le_sqrt (hmono.trans hbound)
      _ = √(Ksum * Cref) * Cstrip * a * √P * Δ := Real.sqrt_sq (by positivity)
  have hx2_piece3 : √(∫ x in Ioi bg', (DVu x ^ 2 + DVv x ^ 2) * gw a x) ≤
      2 * √C8 * (Ctf + Ctv) * a * √P * Δ := by
    have hmono := setIntegral_mono_on hint_x2_3 (htail8.1.const_mul ((Ctf + Ctv) ^ 2 * P ^ 2 * Δ ^ 2))
      measurableSet_Ioi hdom_x2_3
    rw [integral_const_mul] at hmono
    have htail_le : ∫ x in Ioi bg', (1 + x) ^ 8 * gw a x ≤ 4 * C8 * a / P :=
      htail8.2.trans (by
        have := mul_le_mul_of_nonneg_left hexp_a2 hC8.le
        linarith [show C8 * (4 * a / P) = 4 * C8 * a / P by ring])
    have hbound : (Ctf + Ctv) ^ 2 * P ^ 2 * Δ ^ 2 * (4 * C8 * a / P) ≤
        (2 * √C8 * (Ctf + Ctv) * a * √P * Δ) ^ 2 := by
      have hL : (Ctf + Ctv) ^ 2 * P ^ 2 * Δ ^ 2 * (4 * C8 * a / P) =
          4 * C8 * (Ctf + Ctv) ^ 2 * a * P * Δ ^ 2 := by field_simp [hP0.ne']
      have hR : (2 * √C8 * (Ctf + Ctv) * a * √P * Δ) ^ 2 =
          4 * C8 * (Ctf + Ctv) ^ 2 * a ^ 2 * P * Δ ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hC8.le, Real.sq_sqrt hP0.le]; ring
      have ha12 : a ≤ a ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
      have hfac : 0 ≤ 4 * C8 * (Ctf + Ctv) ^ 2 * P * Δ ^ 2 := by positivity
      have hm := mul_le_mul_of_nonneg_left ha12 hfac
      linarith only [hL, hR, hm]
    calc √(∫ x in Ioi bg', (DVu x ^ 2 + DVv x ^ 2) * gw a x)
        ≤ √((2 * √C8 * (Ctf + Ctv) * a * √P * Δ) ^ 2) :=
          Real.sqrt_le_sqrt (hmono.trans ((mul_le_mul_of_nonneg_left htail_le (by positivity)).trans hbound))
      _ = 2 * √C8 * (Ctf + Ctv) * a * √P * Δ := Real.sqrt_sq (by positivity)
  have hx2_all : x2Norm a DVu DVv ≤ Mx2 * √P * Δ := by
    unfold x2Norm
    rw [integral_Ioi_split3 h0ζ hζb hint_x2_1 hint_x2_2 hint_x2_3]
    have hnn1 : 0 ≤ ∫ x in Ioc 0 ζ, (DVu x ^ 2 + DVv x ^ 2) * gw a x :=
      setIntegral_nonneg measurableSet_Ioc fun x _ => mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le
    have hnn2 : 0 ≤ ∫ x in Ioc ζ bg', (DVu x ^ 2 + DVv x ^ 2) * gw a x :=
      setIntegral_nonneg measurableSet_Ioc fun x _ => mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le
    have hnn3 : 0 ≤ ∫ x in Ioi bg', (DVu x ^ 2 + DVv x ^ 2) * gw a x :=
      setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le
    have h1 := sqrt_add_le_add hnn1 (add_nonneg hnn2 hnn3)
    have h2 := sqrt_add_le_add hnn2 hnn3
    dsimp only [Mx2]; linarith
  -- Step 4: `prepFnNorm a P H Jsp Kin gu gv ≤ Mx2 + Msup + Ctf`
  have hprep : prepFnNorm a P H Jsp Kin gu gv ≤ Mx2 + Msup + Ctf := by
    change prepNorm a P H Jsp Kin gu gv ≤ _
    have hx2_g : √(∫ x in Ioi (0 : ℝ), (gu x ^ 2 + gv x ^ 2) * gw a x) ≤ Mx2 / √P := by
      have hsc := sqrt_integral_div_sq (a := a) hPΔ0 DVu DVv
      have h1 : x2Norm a DVu DVv / (P * Δ) ≤ Mx2 * √P * Δ / (P * Δ) :=
        div_le_div_of_nonneg_right hx2_all hPΔ0.le
      have h2 : Mx2 * √P * Δ / (P * Δ) = Mx2 / √P := by
        have hsq : √P * √P = P := Real.mul_self_sqrt hP0.le
        have hsq0 : √P ≠ 0 := (Real.sqrt_pos.mpr hP0).ne'
        calc Mx2 * √P * Δ / (P * Δ) = Mx2 * √P * Δ / ((√P * √P) * Δ) := by rw [hsq]
          _ = Mx2 / √P := by field_simp [hsq0, hΔ0.ne']
      dsimp only [gu, gv]; rw [hsc]; exact h1.trans h2.le
    have htail_g : ∀ x ≥ 1 + (Kin * Real.log P - innerC0) / P, (1 + x) ^ (-Jsp) * |gu x| ≤ Ctf * P ^ (-H) := fun x hx => by
      have hxbg : bg' ≤ x := hKin.trans hx
      have h1x : 1 ≤ 1 + x := by linarith
      have h1 := hhu_tail x hxbg
      have hpow : (1 + x) ^ (-Jsp) * (1 + x) ^ (4 : ℝ) ≤ 1 := by
        rw [← Real.rpow_add (by linarith)]
        exact Real.rpow_le_one_of_one_le_of_nonpos h1x (by linarith)
      calc (1 + x) ^ (-Jsp) * |gu x|
          ≤ (1 + x) ^ (-Jsp) * (Ctf * P ^ (-H) * (1 + x) ^ (4 : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by linarith) _)
        _ = Ctf * P ^ (-H) * ((1 + x) ^ (-Jsp) * (1 + x) ^ (4 : ℝ)) := by ring
        _ ≤ Ctf * P ^ (-H) * 1 := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = Ctf * P ^ (-H) := mul_one _
    have hple := prepNorm_le (H := H) hP0.le hx2_g hsup3_g htail_g
    have h1 : √P * (Mx2 / √P) = Mx2 := mul_div_cancel₀ _ (Real.sqrt_pos.mpr hP0).ne'
    have h2 : P ^ H * (Ctf * P ^ (-H)) = Ctf := by
      calc P ^ H * (Ctf * P ^ (-H)) = Ctf * (P ^ H * P ^ (-H)) := by ring
        _ = Ctf := by rw [← Real.rpow_add hP0, add_neg_cancel, Real.rpow_zero, mul_one]
    linarith
  -- Step 5: Natural `L¹` mass `xNuMass a ν DVu ≤ Mm1 * μ * P * Δ`
  have hgwNu_cont : Continuous (gwNu a ν) := by
    unfold gwNu; fun_prop
  have hint_m1_1 : IntegrableOn (fun x => |DVu x| * gwNu a ν x) (Ioc 0 ζ) :=
    ((continuous_abs.comp_continuousOn (hDVu_c0.mono (Icc_subset_Icc_right hζb.le))).mul
      hgwNu_cont.continuousOn).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint_m1_2 : IntegrableOn (fun x => |DVu x| * gwNu a ν x) (Ioc ζ bg') :=
    ((continuous_abs.comp_continuousOn (hDVu_c0.mono (Icc_subset_Icc_left h0ζ.le))).mul
      hgwNu_cont.continuousOn).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hdom_m1_3 : ∀ x ∈ Ioi bg', |DVu x| * gwNu a ν x ≤ (Ctf * P * Δ) * ((1 + x) ^ 4 * gwNu a ν x) := fun x hx => by
    calc |DVu x| * gwNu a ν x ≤ (Ctf * P * Δ * (1 + x) ^ 4) * gwNu a ν x :=
          mul_le_mul_of_nonneg_right (hhu_4 x hx.le) (Real.exp_pos _).le
      _ = (Ctf * P * Δ) * ((1 + x) ^ 4 * gwNu a ν x) := by ring
  have hint_m1_3 : IntegrableOn (fun x => |DVu x| * gwNu a ν x) (Ioi bg') := by
    refine Integrable.mono' (htailnu4.1.const_mul (Ctf * P * Δ))
      ((continuous_abs.comp_continuousOn (hDVu_ci.mono (Ioi_subset_Ioi (by linarith)))).mul
        hgwNu_cont.continuousOn |>.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (by unfold gwNu; exact (Real.exp_pos _).le))]
    exact hdom_m1_3 x hx
  have hm1_all : xNuMass a ν DVu ≤ Mm1 * μ * P * Δ := by
    unfold xNuMass
    rw [integral_Ioi_split3 h0ζ hζb hint_m1_1 hint_m1_2 hint_m1_3]
    have hp1 : ∫ x in Ioc 0 ζ, |DVu x| * gwNu a ν x ≤ Ccold * μ * P * Δ := by
      rw [← MeasureTheory.integral_Icc_eq_integral_Ioc]
      simpa only [mul_comm (|DVu _|)] using hc_m1
    have hp2 : ∫ x in Ioc ζ bg', |DVu x| * gwNu a ν x ≤ Ksum * Cref * Cstrip * a ^ 7 * μ * P * Δ := by
      have hpt : ∀ x ∈ Ioc ζ bg', |DVu x| * gwNu a ν x ≤ (Cstrip * P * Δ) * (Cref * a ^ 6 * μ) := fun x hx => by
        have h1 : |DVu x| ≤ Cstrip * P * Δ := by linarith [hs_pt x ⟨hx.1.le, hx.2⟩, abs_nonneg (DVv x)]
        have h2 : gwNu a ν x ≤ Cref * a ^ 6 * μ := by
          have hdec : gwNu a ν x ≤ gwNu a ν ζ := by
            unfold gwNu; apply Real.exp_le_exp.mpr
            have : ζ ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ h0ζ.le hx.1.le 2
            have haν : 0 ≤ a / ν := div_nonneg ha0.le hν0.le
            nlinarith
          exact hdec.trans hgwNu_ζ
        exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
      have hmono := setIntegral_mono_on hint_m1_2
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hpt
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hζb.le] at hmono
      calc ∫ x in Ioc ζ bg', |DVu x| * gwNu a ν x
          ≤ (Ksum * Real.log P / P) * ((Cstrip * P * Δ) * (Cref * a ^ 6 * μ)) :=
            hmono.trans (mul_le_mul_of_nonneg_right hstrip_len (by positivity))
        _ = Ksum * Cref * Cstrip * a ^ 6 * Real.log P * μ * Δ := by field_simp [hP0.ne']
        _ ≤ Ksum * Cref * Cstrip * a ^ 7 * μ * P * Δ := by
            have h1 : a ^ 6 * Real.log P ≤ a ^ 7 * P := by
              have : a ^ 6 * Real.log P ≤ a ^ 6 * a := mul_le_mul_of_nonneg_left hlogP (pow_nonneg ha0.le 6)
              have : a ^ 6 * a = a ^ 7 := by ring
              have : a ^ 7 ≤ a ^ 7 * P := le_mul_of_one_le_right (pow_nonneg ha0.le 7) hP
              linarith
            have hfac : 0 ≤ Ksum * Cref * Cstrip * μ * Δ := by positivity
            have hm := mul_le_mul_of_nonneg_left h1 hfac
            linarith only [hm]
    have hp3 : ∫ x in Ioi bg', |DVu x| * gwNu a ν x ≤ Cnu4 * Cref * Ctf * a * μ * P * Δ := by
      have hmono := setIntegral_mono_on hint_m1_3 (htailnu4.1.const_mul (Ctf * P * Δ)) measurableSet_Ioi hdom_m1_3
      rw [integral_const_mul] at hmono
      calc ∫ x in Ioi bg', |DVu x| * gwNu a ν x
          ≤ (Ctf * P * Δ) * (Cnu4 * (Cref * a * μ)) :=
            hmono.trans (mul_le_mul_of_nonneg_left (htailnu4.2.trans (mul_le_mul_of_nonneg_left hexp_nu hCnu4.le)) (by positivity))
        _ = Cnu4 * Cref * Ctf * a * μ * P * Δ := by ring
    dsimp only [Mm1]; linarith
  -- Step 6: Natural `L²` norm `xNuNorm a ν DVu ≤ Mm2 * √μ * P * Δ`
  have hint_m2_1 : IntegrableOn (fun x => DVu x ^ 2 * gwNu a ν x) (Ioc 0 ζ) :=
    (((hDVu_c0.mono (Icc_subset_Icc_right hζb.le)).pow 2).mul
      hgwNu_cont.continuousOn).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint_m2_2 : IntegrableOn (fun x => DVu x ^ 2 * gwNu a ν x) (Ioc ζ bg') :=
    (((hDVu_c0.mono (Icc_subset_Icc_left h0ζ.le)).pow 2).mul
      hgwNu_cont.continuousOn).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hdom_m2_3 : ∀ x ∈ Ioi bg', DVu x ^ 2 * gwNu a ν x ≤ (Ctf ^ 2 * P ^ 2 * Δ ^ 2) * ((1 + x) ^ 8 * gwNu a ν x) := fun x hx => by
    have hsq : DVu x ^ 2 ≤ (Ctf * P * Δ * (1 + x) ^ 4) ^ 2 := by
      rw [← sq_abs (DVu x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hhu_4 x hx.le) 2
    calc DVu x ^ 2 * gwNu a ν x ≤ (Ctf * P * Δ * (1 + x) ^ 4) ^ 2 * gwNu a ν x :=
          mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
      _ = (Ctf ^ 2 * P ^ 2 * Δ ^ 2) * ((1 + x) ^ 8 * gwNu a ν x) := by ring
  have hint_m2_3 : IntegrableOn (fun x => DVu x ^ 2 * gwNu a ν x) (Ioi bg') := by
    refine Integrable.mono' (htailnu8.1.const_mul (Ctf ^ 2 * P ^ 2 * Δ ^ 2))
      ((((hDVu_ci.mono (Ioi_subset_Ioi (by linarith))).pow 2).mul
        hgwNu_cont.continuousOn).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (by unfold gwNu; exact (Real.exp_pos _).le))]
    exact hdom_m2_3 x hx
  have hm2_all : xNuNorm a ν DVu ≤ Mm2 * √μ * P * Δ := by
    unfold xNuNorm
    rw [integral_Ioi_split3 h0ζ hζb hint_m2_1 hint_m2_2 hint_m2_3]
    have hnn1 : 0 ≤ ∫ x in Ioc 0 ζ, DVu x ^ 2 * gwNu a ν x :=
      setIntegral_nonneg measurableSet_Ioc fun x _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    have hnn2 : 0 ≤ ∫ x in Ioc ζ bg', DVu x ^ 2 * gwNu a ν x :=
      setIntegral_nonneg measurableSet_Ioc fun x _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    have hnn3 : 0 ≤ ∫ x in Ioi bg', DVu x ^ 2 * gwNu a ν x :=
      setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    have hp1 : √(∫ x in Ioc 0 ζ, DVu x ^ 2 * gwNu a ν x) ≤ Ccold * √μ * P * Δ := by
      rw [← MeasureTheory.integral_Icc_eq_integral_Ioc]; exact hc_m2
    have hp2 : √(∫ x in Ioc ζ bg', DVu x ^ 2 * gwNu a ν x) ≤ √(Ksum * Cref) * Cstrip * a ^ 3 * √μ * P * Δ := by
      have hpt : ∀ x ∈ Ioc ζ bg', DVu x ^ 2 * gwNu a ν x ≤ (Cstrip * P * Δ) ^ 2 * (Cref * a ^ 6 * μ) := fun x hx => by
        have h1 : |DVu x| ≤ Cstrip * P * Δ := by linarith [hs_pt x ⟨hx.1.le, hx.2⟩, abs_nonneg (DVv x)]
        have hsq : DVu x ^ 2 ≤ (Cstrip * P * Δ) ^ 2 := by
          rw [← sq_abs (DVu x)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        have h2 : gwNu a ν x ≤ Cref * a ^ 6 * μ := by
          have hdec : gwNu a ν x ≤ gwNu a ν ζ := by
            unfold gwNu; apply Real.exp_le_exp.mpr
            have : ζ ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ h0ζ.le hx.1.le 2
            have haν : 0 ≤ a / ν := div_nonneg ha0.le hν0.le
            nlinarith
          exact hdec.trans hgwNu_ζ
        exact mul_le_mul hsq h2 (Real.exp_pos _).le (sq_nonneg _)
      have hmono := setIntegral_mono_on hint_m2_2
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hpt
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hζb.le] at hmono
      have hbound : (bg' - ζ) * ((Cstrip * P * Δ) ^ 2 * (Cref * a ^ 6 * μ)) ≤
          (√(Ksum * Cref) * Cstrip * a ^ 3 * √μ * P * Δ) ^ 2 := by
        have h1 : (bg' - ζ) * ((Cstrip * P * Δ) ^ 2 * (Cref * a ^ 6 * μ)) ≤
            (Ksum * Real.log P / P) * ((Cstrip * P * Δ) ^ 2 * (Cref * a ^ 6 * μ)) :=
          mul_le_mul_of_nonneg_right hstrip_len (by positivity)
        have h2 : (Ksum * Real.log P / P) * ((Cstrip * P * Δ) ^ 2 * (Cref * a ^ 6 * μ)) =
            (Ksum * Cref) * Cstrip ^ 2 * a ^ 6 * μ * (P * Real.log P) * Δ ^ 2 := by
          field_simp [hP0.ne']
        have hPlogP : P * Real.log P ≤ P ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_left (hlogP.trans haP) hP0.le
        have h3 : (Ksum * Cref) * Cstrip ^ 2 * a ^ 6 * μ * (P * Real.log P) * Δ ^ 2 ≤
            (Ksum * Cref) * Cstrip ^ 2 * a ^ 6 * μ * P ^ 2 * Δ ^ 2 := by
          have hfac : 0 ≤ Ksum * Cref * Cstrip ^ 2 * a ^ 6 * μ * Δ ^ 2 := by positivity
          have hm := mul_le_mul_of_nonneg_left hPlogP hfac
          linarith only [hm]
        have h4 : (√(Ksum * Cref) * Cstrip * a ^ 3 * √μ * P * Δ) ^ 2 =
            (Ksum * Cref) * Cstrip ^ 2 * a ^ 6 * μ * P ^ 2 * Δ ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hμ0.le]; ring
        linarith
      calc √(∫ x in Ioc ζ bg', DVu x ^ 2 * gwNu a ν x)
          ≤ √((√(Ksum * Cref) * Cstrip * a ^ 3 * √μ * P * Δ) ^ 2) := Real.sqrt_le_sqrt (hmono.trans hbound)
        _ = √(Ksum * Cref) * Cstrip * a ^ 3 * √μ * P * Δ := Real.sqrt_sq (by positivity)
    have hp3 : √(∫ x in Ioi bg', DVu x ^ 2 * gwNu a ν x) ≤ √(Cnu8 * Cref) * Ctf * a * √μ * P * Δ := by
      have hmono := setIntegral_mono_on hint_m2_3 (htailnu8.1.const_mul (Ctf ^ 2 * P ^ 2 * Δ ^ 2)) measurableSet_Ioi hdom_m2_3
      rw [integral_const_mul] at hmono
      have hbound : Ctf ^ 2 * P ^ 2 * Δ ^ 2 * (Cnu8 * (Cref * a * μ)) ≤
          (√(Cnu8 * Cref) * Ctf * a * √μ * P * Δ) ^ 2 := by
        have hR : (√(Cnu8 * Cref) * Ctf * a * √μ * P * Δ) ^ 2 =
            Cnu8 * Cref * Ctf ^ 2 * a ^ 2 * μ * P ^ 2 * Δ ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hμ0.le]
        have ha12 : a ≤ a ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
        have hfac : 0 ≤ Cnu8 * Cref * Ctf ^ 2 * μ * P ^ 2 * Δ ^ 2 := by positivity
        have hm := mul_le_mul_of_nonneg_left ha12 hfac
        linarith only [hR, hm]
      calc √(∫ x in Ioi bg', DVu x ^ 2 * gwNu a ν x)
          ≤ √((√(Cnu8 * Cref) * Ctf * a * √μ * P * Δ) ^ 2) :=
            Real.sqrt_le_sqrt (hmono.trans ((mul_le_mul_of_nonneg_left
              (htailnu8.2.trans (mul_le_mul_of_nonneg_left hexp_nu hCnu8.le)) (by positivity)).trans hbound))
        _ = √(Cnu8 * Cref) * Ctf * a * √μ * P * Δ := Real.sqrt_sq (by positivity)
    have h1 := sqrt_add_le_add hnn1 (add_nonneg hnn2 hnn3)
    have h2 := sqrt_add_le_add hnn2 hnn3
    dsimp only [Mm2]; linarith
  exact ⟨hprep, hx2_all, hsup3, hm1_all, hm2_all, hglob_g⟩

set_option maxHeartbeats 1000000 in
/-- Single-time assembly of the `q`-weighted `x2Norm` conclusion for any `q : ℕ`. -/
private lemma prep_combine_q (q : ℕ)
    {a P Δ ζ bg' Jf Ksum Cref Ccold Cstrip Ctv Ctf Cq : ℝ} {DVu DVv : ℝ → ℝ}
    (ha : 50000 ≤ a) (hP : 1 ≤ P) (hlogP : Real.log P ≤ a)
    (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (hζ0 : 5 / 8 ≤ ζ) (hζ1 : ζ < 1) (hbg1 : 1 ≤ bg') (hbg2 : bg' ≤ 2) (hJf : 0 ≤ Jf)
    (hKsum : 0 ≤ Ksum) (hCref : 1 ≤ Cref)
    (hCcold : 0 ≤ Ccold) (hCstrip : 0 ≤ Cstrip) (hCtv : 0 ≤ Ctv) (hCtf : 0 ≤ Ctf) (hCq : 0 < Cq)
    (hexp_a2 : Real.exp (-(a / 2)) ≤ 4 * a / P)
    (hgw_ζ : gw a ζ ≤ Cref * a / P)
    (hstrip_len : bg' - ζ ≤ Ksum * Real.log P / P)
    (htailq : IntegrableOn (fun x => (1 + x) ^ (2 * q + 8) * gw a x) (Ioi bg') ∧
      ∫ x in Ioi bg', (1 + x) ^ (2 * q + 8) * gw a x ≤ Cq * Real.exp (-(a / 2)))
    (hDVu_c0 : ContinuousOn DVu (Icc 0 bg')) (hDVv_c0 : ContinuousOn DVv (Icc 0 bg'))
    (hDVu_ci : ContinuousOn DVu (Ioi 0)) (hDVv_ci : ContinuousOn DVv (Ioi 0))
    (hc_x2 : √(∫ x in Icc 0 ζ, (DVu x ^ 2 + DVv x ^ 2) * gw a x) ≤ Ccold * √P * Δ)
    (hs_pt : ∀ x ∈ Icc ζ bg', |DVu x| + |DVv x| ≤ Cstrip * P * Δ)
    (hh_v : ∀ x ≥ bg', |DVv x| ≤ Ctv * P * Δ * (1 + x) ^ (5 / 2 : ℝ))
    (hh_u : ∀ x ≥ bg', |DVu x| ≤ Ctf * Δ ^ 2 * P ^ (-Jf - 1) * (1 + x) ^ (7 / 2 : ℝ)) :
    let gu := fun x => DVu x / (P * Δ)
    let gv := fun x => DVv x / (P * Δ)
    x2Norm a (fun x => (1 + x) ^ q * gu x) (fun x => (1 + x) ^ q * gv x) ≤
      (2 ^ q * Ccold + 3 ^ q * √(Ksum * Cref) * Cstrip * a + 2 * √Cq * (Ctf + Ctv) * a) / √P := by
  intro gu gv
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < P := by linarith
  have hPΔ0 : 0 < P * Δ := mul_pos hP0 hΔ0
  have h0ζ : 0 < ζ := by linarith
  have hζb : ζ < bg' := by linarith
  set Fq : ℝ → ℝ := fun x => (((1 + x) ^ q * gu x) ^ 2 + ((1 + x) ^ q * gv x) ^ 2) * gw a x
  have hFq_eq : ∀ x : ℝ, Fq x = (1 + x) ^ (2 * q) / (P * Δ) ^ 2 * ((DVu x ^ 2 + DVv x ^ 2) * gw a x) := fun x => by
    dsimp only [Fq, gu, gv]
    have hp2 : ((1 + x) ^ q) ^ 2 = (1 + x) ^ (2 * q) := by rw [← pow_mul, mul_comm]
    rw [mul_pow, mul_pow, div_pow, div_pow, hp2]; ring
  have hFq_nn : ∀ x, 0 ≤ Fq x := fun x => mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le
  have hFq_c0 : ContinuousOn Fq (Icc 0 bg') := by
    have hc : ContinuousOn (fun x => (1 + x) ^ (2 * q) / (P * Δ) ^ 2 * ((DVu x ^ 2 + DVv x ^ 2) * gw a x)) (Icc 0 bg') :=
      ((((continuousOn_const.add continuousOn_id).pow (2 * q)).div_const _).mul
        (((hDVu_c0.pow 2).add (hDVv_c0.pow 2)).mul (continuous_gw a).continuousOn))
    exact hc.congr fun x _ => hFq_eq x
  have hint1 : IntegrableOn Fq (Ioc 0 ζ) :=
    (hFq_c0.mono (Icc_subset_Icc_right hζb.le)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint2 : IntegrableOn Fq (Ioc ζ bg') :=
    (hFq_c0.mono (Icc_subset_Icc_left h0ζ.le)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hdom3 : ∀ x ∈ Ioi bg', Fq x ≤ (Ctf + Ctv) ^ 2 * ((1 + x) ^ (2 * q + 8) * gw a x) := fun x hx => by
    have hxbg : bg' ≤ x := (mem_Ioi.mp hx).le
    have h1x : 1 ≤ 1 + x := by linarith
    have hgu_le : |gu x| ≤ Ctf * (1 + x) ^ 4 := by
      have hP1 : P ^ (-Jf - 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP (by linarith)
      have hpow : (1 + x) ^ (7 / 2 : ℝ) ≤ (1 + x) ^ 4 := by
        calc (1 + x) ^ (7 / 2 : ℝ) ≤ (1 + x) ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1x (by norm_num)
          _ = (1 + x) ^ 4 := by rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      dsimp only [gu]; rw [abs_div, abs_of_pos hPΔ0]
      have hrew : Ctf * Δ ^ 2 * P ^ (-Jf - 1) * (1 + x) ^ (7 / 2 : ℝ) / (P * Δ) =
          Ctf * Δ * P ^ (-Jf - 2) * (1 + x) ^ (7 / 2 : ℝ) := by
        have hPr : P ^ (-Jf - 1) / P = P ^ (-Jf - 2) := by
          rw [← Real.rpow_sub_one hP0.ne']; congr 1; ring
        calc Ctf * Δ ^ 2 * P ^ (-Jf - 1) * (1 + x) ^ (7 / 2 : ℝ) / (P * Δ)
            = Ctf * (Δ ^ 2 / Δ) * (P ^ (-Jf - 1) / P) * (1 + x) ^ (7 / 2 : ℝ) := by ring
          _ = Ctf * Δ * P ^ (-Jf - 2) * (1 + x) ^ (7 / 2 : ℝ) := by rw [sq, mul_div_cancel_right₀ _ hΔ0.ne', hPr]
      calc |DVu x| / (P * Δ) ≤ Ctf * Δ * P ^ (-Jf - 2) * (1 + x) ^ (7 / 2 : ℝ) := by
            rw [← hrew]; exact div_le_div_of_nonneg_right (hh_u x hxbg) hPΔ0.le
        _ ≤ Ctf * 1 * 1 * (1 + x) ^ 4 :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hΔ1 hCtf) hP1 (Real.rpow_pos_of_pos hP0 _).le (by positivity))
              hpow (Real.rpow_nonneg (by linarith) _) (by positivity)
        _ = Ctf * (1 + x) ^ 4 := by ring
    have hgv_le : |gv x| ≤ Ctv * (1 + x) ^ 4 := by
      have hpow : (1 + x) ^ (5 / 2 : ℝ) ≤ (1 + x) ^ 4 := by
        calc (1 + x) ^ (5 / 2 : ℝ) ≤ (1 + x) ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1x (by norm_num)
          _ = (1 + x) ^ 4 := by rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      dsimp only [gv]; rw [abs_div, abs_of_pos hPΔ0, div_le_iff₀ hPΔ0]
      exact (hh_v x hxbg).trans (by
        calc Ctv * P * Δ * (1 + x) ^ (5 / 2 : ℝ) ≤ Ctv * P * Δ * (1 + x) ^ 4 := mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = Ctv * (1 + x) ^ 4 * (P * Δ) := by ring)
    have hsq : gu x ^ 2 + gv x ^ 2 ≤ (Ctf + Ctv) ^ 2 * (1 + x) ^ 8 := by
      have h1 : gu x ^ 2 ≤ (Ctf * (1 + x) ^ 4) ^ 2 := by
        rw [← sq_abs (gu x)]; exact pow_le_pow_left₀ (abs_nonneg _) hgu_le 2
      have h2 : gv x ^ 2 ≤ (Ctv * (1 + x) ^ 4) ^ 2 := by
        rw [← sq_abs (gv x)]; exact pow_le_pow_left₀ (abs_nonneg _) hgv_le 2
      have hc : 0 ≤ 2 * Ctf * Ctv * (1 + x) ^ 8 := by positivity
      linarith [show (Ctf * (1 + x) ^ 4) ^ 2 + (Ctv * (1 + x) ^ 4) ^ 2 + 2 * Ctf * Ctv * (1 + x) ^ 8 =
          (Ctf + Ctv) ^ 2 * (1 + x) ^ 8 by ring]
    have hpow_add : (1 + x) ^ (2 * q) * (1 + x) ^ 8 = (1 + x) ^ (2 * q + 8) := (pow_add (1 + x) (2 * q) 8).symm
    have hFq_g : Fq x = (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw a x := by
      dsimp only [Fq]
      have hp2 : ((1 + x) ^ q) ^ 2 = (1 + x) ^ (2 * q) := by rw [← pow_mul, mul_comm]
      rw [mul_pow, mul_pow, hp2]; ring
    rw [hFq_g]
    calc (1 + x) ^ (2 * q) * (gu x ^ 2 + gv x ^ 2) * gw a x
        ≤ (1 + x) ^ (2 * q) * ((Ctf + Ctv) ^ 2 * (1 + x) ^ 8) * gw a x :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (pow_nonneg (by linarith) _)) (gw_pos a x).le
      _ = (Ctf + Ctv) ^ 2 * (((1 + x) ^ (2 * q) * (1 + x) ^ 8) * gw a x) := by ring
      _ = (Ctf + Ctv) ^ 2 * ((1 + x) ^ (2 * q + 8) * gw a x) := by rw [hpow_add]
  have hint3 : IntegrableOn Fq (Ioi bg') := by
    have hmeas : AEStronglyMeasurable Fq (volume.restrict (Ioi bg')) := by
      have hc : ContinuousOn (fun x => (1 + x) ^ (2 * q) / (P * Δ) ^ 2 * ((DVu x ^ 2 + DVv x ^ 2) * gw a x)) (Ioi bg') :=
        ((((continuousOn_const.add continuousOn_id).pow (2 * q)).div_const _).mul
          ((((hDVu_ci.mono (Ioi_subset_Ioi (by linarith))).pow 2).add
            ((hDVv_ci.mono (Ioi_subset_Ioi (by linarith))).pow 2)).mul (continuous_gw a).continuousOn))
      exact (hc.congr fun x _ => hFq_eq x).aestronglyMeasurable measurableSet_Ioi
    refine Integrable.mono' (htailq.1.const_mul ((Ctf + Ctv) ^ 2)) hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hFq_nn x)]
    exact hdom3 x hx
  -- Bound the 3 pieces
  have hp1 : √(∫ x in Ioc 0 ζ, Fq x) ≤ 2 ^ q * Ccold / √P := by
    have hint_raw : IntegrableOn (fun x => (DVu x ^ 2 + DVv x ^ 2) * gw a x) (Ioc 0 ζ) :=
      ((((hDVu_c0.mono (Icc_subset_Icc_right hζb.le)).pow 2).add
        ((hDVv_c0.mono (Icc_subset_Icc_right hζb.le)).pow 2)).mul (continuous_gw a).continuousOn).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hpt : ∀ x ∈ Ioc 0 ζ, Fq x ≤ ((2 : ℝ) ^ q / (P * Δ)) ^ 2 * ((DVu x ^ 2 + DVv x ^ 2) * gw a x) := fun x hx => by
      rw [hFq_eq x]
      have h1x : (1 + x) ^ (2 * q) ≤ (2 : ℝ) ^ (2 * q) := pow_le_pow_left₀ (by linarith [hx.1]) (by linarith [hx.2]) _
      have h2q : ((2 : ℝ) ^ q / (P * Δ)) ^ 2 = (2 : ℝ) ^ (2 * q) / (P * Δ) ^ 2 := by
        rw [div_pow, ← pow_mul, mul_comm]
      rw [h2q]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1x (sq_nonneg _))
        (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le)
    have hmono := setIntegral_mono_on hint1 (hint_raw.const_mul _) measurableSet_Ioc hpt
    rw [integral_const_mul] at hmono
    simp only [← MeasureTheory.integral_Icc_eq_integral_Ioc] at hmono ⊢
    have hsq_c : ∫ x in Icc 0 ζ, (DVu x ^ 2 + DVv x ^ 2) * gw a x ≤ (Ccold * √P * Δ) ^ 2 := by
      have hnn : 0 ≤ ∫ x in Icc 0 ζ, (DVu x ^ 2 + DVv x ^ 2) * gw a x :=
        setIntegral_nonneg measurableSet_Icc fun x _ =>
          mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hc_x2 2
      rwa [Real.sq_sqrt hnn] at h2
    have hR : ((2 : ℝ) ^ q / (P * Δ)) ^ 2 * (Ccold * √P * Δ) ^ 2 = (2 ^ q * Ccold / √P) ^ 2 := by
      have hsqP : √P ^ 2 = P := Real.sq_sqrt hP0.le
      rw [div_pow, mul_pow, mul_pow, div_pow, mul_pow, mul_pow, hsqP]
      field_simp [hP0.ne', hΔ0.ne']
    calc √(∫ x in Icc 0 ζ, Fq x)
        ≤ √((2 ^ q * Ccold / √P) ^ 2) :=
          Real.sqrt_le_sqrt (hmono.trans ((mul_le_mul_of_nonneg_left hsq_c (sq_nonneg _)).trans hR.le))
      _ = 2 ^ q * Ccold / √P := Real.sqrt_sq (by positivity)
  have hp2 : √(∫ x in Ioc ζ bg', Fq x) ≤ 3 ^ q * √(Ksum * Cref) * Cstrip * a / √P := by
    have hpt : ∀ x ∈ Ioc ζ bg', Fq x ≤ (3 : ℝ) ^ (2 * q) * Cstrip ^ 2 * (Cref * a / P) := fun x hx => by
      rw [hFq_eq x]
      have h1x : (1 + x) ^ (2 * q) ≤ (3 : ℝ) ^ (2 * q) := pow_le_pow_left₀ (by linarith [hx.1]) (by linarith [hx.2]) _
      have hs := hs_pt x ⟨hx.1.le, hx.2⟩
      have hsq : DVu x ^ 2 + DVv x ^ 2 ≤ (Cstrip * P * Δ) ^ 2 := by
        have h1 : DVu x ^ 2 + DVv x ^ 2 ≤ (|DVu x| + |DVv x|) ^ 2 := by
          nlinarith [sq_abs (DVu x), sq_abs (DVv x), abs_nonneg (DVu x), abs_nonneg (DVv x)]
        exact h1.trans (pow_le_pow_left₀ (by positivity) hs 2)
      have hgw_le : gw a x ≤ Cref * a / P := by
        have hdec : gw a x ≤ gw a ζ := by
          unfold gw; apply Real.exp_le_exp.mpr
          have : ζ ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ h0ζ.le hx.1.le 2
          nlinarith
        exact hdec.trans hgw_ζ
      calc (1 + x) ^ (2 * q) / (P * Δ) ^ 2 * ((DVu x ^ 2 + DVv x ^ 2) * gw a x)
          ≤ (3 : ℝ) ^ (2 * q) / (P * Δ) ^ 2 * ((Cstrip * P * Δ) ^ 2 * (Cref * a / P)) :=
            mul_le_mul (div_le_div_of_nonneg_right h1x (sq_nonneg _))
              (mul_le_mul hsq hgw_le (gw_pos a x).le (sq_nonneg _))
              (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le) (by positivity)
        _ = (3 : ℝ) ^ (2 * q) * Cstrip ^ 2 * (Cref * a / P) := by field_simp [hP0.ne', hΔ0.ne']
    have hmono := setIntegral_mono_on hint2
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hpt
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hζb.le] at hmono
    have hbound : (bg' - ζ) * ((3 : ℝ) ^ (2 * q) * Cstrip ^ 2 * (Cref * a / P)) ≤
        (3 ^ q * √(Ksum * Cref) * Cstrip * a / √P) ^ 2 := by
      have h1 : (bg' - ζ) * ((3 : ℝ) ^ (2 * q) * Cstrip ^ 2 * (Cref * a / P)) ≤
          (Ksum * Real.log P / P) * ((3 : ℝ) ^ (2 * q) * Cstrip ^ 2 * (Cref * a / P)) :=
        mul_le_mul_of_nonneg_right hstrip_len (by positivity)
      have h2 : (Ksum * Real.log P / P) * ((3 : ℝ) ^ (2 * q) * Cstrip ^ 2 * (Cref * a / P)) =
          (3 : ℝ) ^ (2 * q) * (Ksum * Cref) * Cstrip ^ 2 * (a * Real.log P) / P ^ 2 := by ring
      have h3 : (3 : ℝ) ^ (2 * q) * (Ksum * Cref) * Cstrip ^ 2 * (a * Real.log P) / P ^ 2 ≤
          (3 : ℝ) ^ (2 * q) * (Ksum * Cref) * Cstrip ^ 2 * a ^ 2 / P := by
        have hlp : a * Real.log P ≤ a ^ 2 * P := by
          have : a * Real.log P ≤ a * a := mul_le_mul_of_nonneg_left hlogP ha0.le
          have : a * a = a ^ 2 := (sq a).symm
          have : a ^ 2 ≤ a ^ 2 * P := le_mul_of_one_le_right (sq_nonneg a) hP
          linarith
        rw [div_le_div_iff₀ (sq_pos_of_pos hP0) hP0]
        have hfac : 0 ≤ (3 : ℝ) ^ (2 * q) * (Ksum * Cref) * Cstrip ^ 2 * P := by positivity
        have hm := mul_le_mul_of_nonneg_left hlp hfac
        linarith only [hm, sq P]
      have hR : (3 ^ q * √(Ksum * Cref) * Cstrip * a / √P) ^ 2 =
          (3 : ℝ) ^ (2 * q) * (Ksum * Cref) * Cstrip ^ 2 * a ^ 2 / P := by
        rw [div_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm q 2,
          Real.sq_sqrt (by positivity), Real.sq_sqrt hP0.le]
      linarith
    calc √(∫ x in Ioc ζ bg', Fq x)
        ≤ √((3 ^ q * √(Ksum * Cref) * Cstrip * a / √P) ^ 2) := Real.sqrt_le_sqrt (hmono.trans hbound)
      _ = 3 ^ q * √(Ksum * Cref) * Cstrip * a / √P := Real.sqrt_sq (by positivity)
  have hp3 : √(∫ x in Ioi bg', Fq x) ≤ 2 * √Cq * (Ctf + Ctv) * a / √P := by
    have hmono := setIntegral_mono_on hint3 (htailq.1.const_mul ((Ctf + Ctv) ^ 2)) measurableSet_Ioi hdom3
    rw [integral_const_mul] at hmono
    have htail_le : ∫ x in Ioi bg', (1 + x) ^ (2 * q + 8) * gw a x ≤ 4 * Cq * a / P :=
      htailq.2.trans (by
        have := mul_le_mul_of_nonneg_left hexp_a2 hCq.le
        linarith [show Cq * (4 * a / P) = 4 * Cq * a / P by ring])
    have hbound : (Ctf + Ctv) ^ 2 * (4 * Cq * a / P) ≤ (2 * √Cq * (Ctf + Ctv) * a / √P) ^ 2 := by
      have hR : (2 * √Cq * (Ctf + Ctv) * a / √P) ^ 2 =
          4 * Cq * (Ctf + Ctv) ^ 2 * a ^ 2 / P := by
        rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hCq.le, Real.sq_sqrt hP0.le]; ring
      have ha12 : a ≤ a ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
      rw [hR, show (Ctf + Ctv) ^ 2 * (4 * Cq * a / P) = 4 * Cq * (Ctf + Ctv) ^ 2 * a / P by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha12 (by positivity)) hP0.le
    calc √(∫ x in Ioi bg', Fq x)
        ≤ √((2 * √Cq * (Ctf + Ctv) * a / √P) ^ 2) :=
          Real.sqrt_le_sqrt (hmono.trans ((mul_le_mul_of_nonneg_left htail_le (sq_nonneg _)).trans hbound))
      _ = 2 * √Cq * (Ctf + Ctv) * a / √P := Real.sqrt_sq (by positivity)
  unfold x2Norm
  change √(∫ x in Ioi (0 : ℝ), Fq x) ≤ _
  rw [integral_Ioi_split3 h0ζ hζb hint1 hint2 hint3]
  have hnn1 : 0 ≤ ∫ x in Ioc 0 ζ, Fq x := setIntegral_nonneg measurableSet_Ioc fun x _ => hFq_nn x
  have hnn2 : 0 ≤ ∫ x in Ioc ζ bg', Fq x := setIntegral_nonneg measurableSet_Ioc fun x _ => hFq_nn x
  have hnn3 : 0 ≤ ∫ x in Ioi bg', Fq x := setIntegral_nonneg measurableSet_Ioi fun x _ => hFq_nn x
  have h1 := sqrt_add_le_add hnn1 (add_nonneg hnn2 hnn3)
  have h2 := sqrt_add_le_add hnn2 hnn3
  rw [add_div, add_div]; linarith

/-! ### Section 4: Main theorem `rawprepv5_theorem_of` (#12 `rawprepv5:theorem`) -/

set_option maxHeartbeats 2800000 in
/-- **Theorem `rawprepv5:theorem` (#12, paper line 24221)**: conditional ONLY on #3
(`coldgradv5_theorem_statement'`, already proved by Track G in `GradTransport6.olean`),
with zero dependence on #1 (`coldtrajv5:depth`) and zero `Need.*` axioms. -/
theorem rawprepv5_theorem_of (ν : ℝ) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hGrad : coldgradv5_theorem_statement') :
    rawprepv5_theorem_statement'' ν ρ C χ := by
  intro hν1 hν2 hρ hpL hχ M₀ Ng Nδ Nn Ngi Cstar CF S0 Ccap hCstar hCF hS0 _hCcap
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  have hp1 : 1 < pExp ρ := one_lt_pExp_of_ge_two hρ
  have hp2 : pExp ρ ≤ 2 := by
    unfold pExp
    have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < (ρ : ℝ) - 1)]; linarith
  have h1ν2 : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith
  -- Common cut choices compatible with `C : CutsData`
  set Kc' : ℝ := max C.Kc 100
  set Kg' : ℝ := max C.Kg 110
  set Kin_s : ℝ := max C.Kin Kc'
  have hKc'_100 : 100 ≤ Kc' := le_max_right _ _
  have hKc'_ge : max 30 (10 * (1 / ν + pExp ρ + 4)) ≤ Kc' :=
    max_le (by linarith) (by linarith)
  have hKg'_110 : 110 ≤ Kg' := le_max_right _ _
  have hKin_146 : 146 ≤ C.Kin := by linarith [C.hH, C.hKin_gt_prof]
  have hKg'_lt_Kin : Kg' < C.Kin := max_lt C.hKin_gt_Kg (by linarith)
  have hKin_s_pos : 0 < Kin_s := lt_of_lt_of_le (by norm_num) (le_trans hKc'_100 (le_max_right _ _))
  have hKin_s_lt_M : Kin_s < C.M :=
    max_lt (by linarith [C.hM_gt_Kin]) (max_lt (by linarith [C.hM_gt_Kc]) (by linarith [C.hM_gt_Kin]))
  have hKh_pos : 0 < C.Kh := by linarith [C.hKf, C.hKh]
  have hJf_nn : 0 ≤ C.Jf := by linarith [C.hH, C.hJf]
  -- 1. Strip gradient engine on `(Kin_s, C.M)`
  obtain ⟨Nstrip, βstrip, hβstrip, hStrip⟩ :=
    coldgradv5_strip_of ν ρ C.Kminus C.Kplus hν1 hν2 hρ hpL C.hKminus_pos C.hKmp
      M₀ Ng Nn Ngi Kin_s C.M hKin_s_pos hKin_s_lt_M
  -- 2. Cold physical gradient engine on `[0, cutPoint (-Kc') P]` (conditional ONLY on `hGrad`)
  obtain ⟨Ncold, βcold, hβcold, hCold⟩ :=
    coldgradv5_physical_of_depth_bound ν ρ C.Kminus C.Kplus hGrad hν1 hν2 hρ hpL
      C.hKminus_pos C.hKmp M₀ Ng Nn Nstrip Ngi CF Kc' hCF hKc'_ge
  -- 3. Hot temperature cutoff engine (`Kg' = max C.Kg 110`)
  obtain ⟨Ntv, βtv, hβtv, hTV⟩ :=
    hot_temp_cutoff_chart hν hν2 hρ hpL C.hKminus_pos C.hKmp C.hR_pos hχ hKh_pos C.hKhg
      hCstar hJf_nn M₀ Ng Nδ Nn Ngi
  -- 4. Hot fuel cutoff engine (`K₁' = max C.Kg 110 = Kg'`)
  obtain ⟨Ntf, βtf, hβtf, hTF⟩ :=
    hot_fuel_cutoff_chart hν hν2 hρ C.hKminus_pos C.hKmp C.hR_pos hχ hKh_pos C.hKhg
      hCstar hJf_nn M₀ Ng Nδ Ngi
  -- 5. Auxiliary reference scales, regularity, `Ξ ≥ 4`, `Δ ≤ 1`, `|h| ≤ 1`, and Gaussian tails
  obtain ⟨Cref, βref, hCref, hβref, hRef⟩ := prep_ref_weight_scales (by linarith : 30 ≤ Kc') hKg'_110
  obtain ⟨βreg, hβreg, hReg⟩ := hot_chart_regularity hν hρ
  obtain ⟨βΞ, hβΞ, hΞ4⟩ := chart_Xi_ge_four hρ C.hKminus_pos C.hKmp C.hR_pos
  obtain ⟨βΔ, _, hΔ_sm⟩ := posPoly_refA_mul_rpow_neg_le M₀ (by linarith : 0 < pExp ρ - 1) one_pos
  obtain ⟨βh, _, hh_sm⟩ := posPoly_refA_mul_rpow_neg_le (Ng.mul M₀) (by linarith : 0 < pExp ρ - 1) one_pos
  obtain ⟨C8, hC8, htail8⟩ := gaussian_poly_tail_Ici_one 8
  obtain ⟨Cnu4, hCnu4, htailnu4⟩ := gaussian_nu_poly_tail_Ici_one 4
  obtain ⟨Cnu8, hCnu8, htailnu8⟩ := gaussian_nu_poly_tail_Ici_one 8
  -- Assemble the `q`-independent envelope polynomial `N : PosPoly`
  set Ksum : ℝ := Kc' + Kg'
  have hKsum_nn : 0 ≤ Ksum := by dsimp only [Ksum]; linarith
  -- Build `N` dominating `Mx2 + Msup + Ctf`, `Mx2`, `Msup`, `Mm1`, `Mm2` simultaneously
  set K0 : ℝ := Cref + 2 + 256 + 1 + 2 * √(Ksum * Cref) + 2 * √C8 + Ksum * Cref + Cnu4 * Cref + √(Cnu8 * Cref) + 2
  have hK0_pos : 0 < K0 := by dsimp only [K0]; positivity
  set Nsum : PosPoly := Ncold.add ((PosPoly.const 2 (by norm_num)).mul Nstrip |>.add (Ntf.add Ntv))
  set N : PosPoly := (PosPoly.oneAddPow (3 * K0) (by positivity) 7).mul Nsum
  set βstar : ℝ := max (max (max βstrip βcold) (max βtv βtf))
    (max (max βref βreg) (max βΞ (max βΔ βh)))
  have hβstar : 1 < βstar :=
    lt_of_lt_of_le hβstrip (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _))
  refine ⟨N, βstar, hβstar, fun q => ?_⟩
  obtain ⟨Cq, hCq, htailq⟩ := gaussian_poly_tail_Ici_one (2 * q + 8)
  set Kq : ℝ := (2 : ℝ) ^ q + 2 * (3 : ℝ) ^ q * √(Ksum * Cref) + 2 * √Cq + 1
  have hKq_pos : 0 < Kq := by dsimp only [Kq]; positivity
  set Nq : PosPoly := (PosPoly.oneAddPow Kq hKq_pos 1).mul Nsum
  refine ⟨Nq, fun F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ hβ₀ hH1 hH2 hwide hinitC hinitS hinitH => ?_⟩
  -- Unpack sub-thresholds from `βstar ≤ y.β s₀`
  have hL := le_max_left (max (max βstrip βcold) (max βtv βtf)) (max (max βref βreg) (max βΞ (max βΔ βh)))
  have hR' := le_max_right (max (max βstrip βcold) (max βtv βtf)) (max (max βref βreg) (max βΞ (max βΔ βh)))
  have hβstrip0 : βstrip ≤ y.β s₀ := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL) hβ₀
  have hβcold0 : βcold ≤ y.β s₀ := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL) hβ₀
  have hβtv0 : βtv ≤ y.β s₀ := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL) hβ₀
  have hβtf0 : βtf ≤ y.β s₀ := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL) hβ₀
  have hpath : ChartPathCtx ν ρ y s₀ s₁ :=
    ⟨hctx.s₀_lt_s₁, hctx.β_gt_one, hctx.K_pos, hctx.denom_pos, hctx.deriv_β, hctx.deriv_K, hctx.contDiff_h⟩
  have hβ_ge : ∀ s ∈ Icc s₀ s₁, βstar ≤ y.β s := fun s hs =>
    hβ₀.trans (ChartPathCtx.β_ge_initial hpath (fun t ht => (hH1 t ht).2.2.1) hs)
  have hβref_all : ∀ s ∈ Icc s₀ s₁, βref ≤ y.β s := fun s hs =>
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR') (hβ_ge s hs)
  have hβreg_all : ∀ s ∈ Icc s₀ s₁, βreg ≤ y.β s := fun s hs =>
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR') (hβ_ge s hs)
  have hβΞ_all : ∀ s ∈ Icc s₀ s₁, βΞ ≤ y.β s := fun s hs =>
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hR')) (hβ_ge s hs)
  have hβΔ_all : ∀ s ∈ Icc s₀ s₁, βΔ ≤ y.β s := fun s hs =>
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hR'))) (hβ_ge s hs)
  have hβh_all : ∀ s ∈ Icc s₀ s₁, βh ≤ y.β s := fun s hs =>
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hR'))) (hβ_ge s hs)
  -- Global `|h| ≤ 1`, `Δ ≤ 1`, `4 ≤ Ξ` on `Icc s₀ s₁`
  have hΔ1_all : ∀ s ∈ Icc s₀ s₁, deltaScale M₀ ρ ((y.state s).a ν) (y.β s) ≤ 1 := fun s hs => by
    have h := hΔ_sm ν hν (y.β s) (hβΔ_all s hs)
    rw [show -(pExp ρ - 1) = 1 - pExp ρ by ring] at h
    exact h
  have hΞ_all : ∀ s ∈ Icc s₀ s₁, 4 ≤ (y.state s).Xi ρ C.R := fun s hs => by
    have hh1 : |y.h s| ≤ 1 := by
      have h1 := (hH1 s hs).2.2.2.2
      have h2 := hh_sm ν hν (y.β s) (hβh_all s hs)
      rw [PosPoly.eval_mul, show -(pExp ρ - 1) = 1 - pExp ρ by ring] at h2
      have hΔ_eq : Ng.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) =
          Ng.eval (refA ν (y.β s)) * M₀.eval (refA ν (y.β s)) * y.β s ^ (1 - pExp ρ) := by
        have haeq : (y.state s).a ν = refA ν (y.β s) := rfl
        unfold deltaScale; rw [haeq]; ring
      linarith [abs_nonneg (y.state s).b, abs_nonneg (y.cVelWithin ν s₀ s₁ s)]
    exact hΞ4 (y.state s) (hβΞ_all s hs) ⟨(hH1 s hs).1, (hH1 s hs).2.1⟩ hh1
  -- Fire the 4 regional engines!
  have hStrip_res := hStrip F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ hβstrip0 hH1
    (fun s hs => (hwide s hs).1) hinitS
  have hCold_res := hCold F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ hβcold0 hH1
    (fun s hs x hx => by
      have hR_s := hRef ν hν (y.β s) (hβref_all s hs)
      have hP1 : 1 ≤ (y.state s).P ν := hR_s.2.1.trans hR_s.2.2.1
      have hcut_le : cutPoint (-Kc') ((y.state s).P ν) ≤ cutPoint (-C.Kc) ((y.state s).P ν) :=
        cutPoint_mono hP1 (by linarith [le_max_left C.Kc 100])
      have hH2s := hH2 s hs
      have hβ0 : 0 < y.β s := lt_trans zero_lt_one (hctx.β_gt_one s hs)
      have hK0 : 0 < y.K s := hctx.K_pos s hs
      refine ⟨mul_nonneg (mul_nonneg (div_pos hβ0 hK0).le hν0.le) (hH2s.2.2 _),
        (hwide s hs).2.2 _, (hH2s.1.1.2 x ⟨hx.1, hx.2.trans hcut_le⟩).1⟩)
    (fun s hs => by
      obtain ⟨_, hβ1, hβP, _, _, _, _, hζ_ge, _⟩ := hRef ν hν (y.β s) (hβref_all s hs)
      have hP1 : 1 ≤ (y.state s).P ν := hβ1.trans hβP
      have hP0 : 0 < (y.state s).P ν := lt_of_lt_of_le one_pos hP1
      have hζ0 : 0 ≤ cutPoint (-Kc') ((y.state s).P ν) := by
        show 0 ≤ cutPoint (-Kc') (refP ν (y.β s)); linarith
      have hmem : cutPoint (-Kc') ((y.state s).P ν) ∈ stripSet ((y.state s).P ν) Kin_s :=
        mem_stripSet_of_Icc_cutPoint hP0 hζ0
          (cutPoint_mono hP1 (by linarith [le_max_right C.Kin Kc']))
          (cutPoint_mono hP1 (by linarith [le_max_right C.Kin Kc', hKc'_100]))
      exact hStrip_res s hs _ hmem)
    (fun x hx => by
      have hs0 : s₀ ∈ Icc s₀ s₁ := ⟨le_rfl, hctx.s₀_lt_s₁.le⟩
      have hR_0 := hRef ν hν (y.β s₀) (hβref_all s₀ hs0)
      have hP1 : 1 ≤ (y.state s₀).P ν := hR_0.2.1.trans hR_0.2.2.1
      have hcut_le : cutPoint (-Kc') ((y.state s₀).P ν) ≤ cutPoint (-C.Kc) ((y.state s₀).P ν) :=
        cutPoint_mono hP1 (by linarith [le_max_left C.Kc 100])
      exact hinitC x ⟨hx.1, hx.2.trans hcut_le⟩)
  have hTV_res := hTV F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ hβtv0 hH1
    (fun s hs => ⟨fun X => ⟨((hH2 s hs).2.1 X).1, (hH2 s hs).2.2 X⟩, (hwide s hs).2.1⟩)
    ⟨hinitH.1, hinitH.2.1⟩
  have hTF_res := hTF F₀ T₀ F T τmax y s₀ s₁ hctx hF₀ hT₀ hβtf0 hH1
    (fun s hs => by
      have hR_s := hRef ν hν (y.β s) (hβref_all s hs)
      have hP1 : 1 ≤ (y.state s).P ν := hR_s.2.1.trans hR_s.2.2.1
      refine ⟨fun X => ⟨((hH2 s hs).2.1 X).1, (hH2 s hs).2.2 X⟩,
        fun x hx => ⟨((hwide s hs).2.1 x hx).1, ((hwide s hs).2.1 x hx).2.2⟩,
        fun x hx => ((hH2 s hs).1.2.2.1 x ⟨(cutPoint_mono hP1 C.hKhg.le).trans hx.1, hx.2⟩).2.2.1⟩)
    hinitH.2.2
  -- Extract spatial continuity of `DVu` and `DVv` on `Icc 0 bg'` and `Ioi 0` via `hot_chart_regularity`
  have hχ'_c : Continuous (deriv χ) := by
    have hcd2 : ContDiff ℝ 2 χ := hχ.1.of_le (by simp)
    have heq : deriv χ = fun X => fderiv ℝ χ X 1 := funext fun X =>
      ((hcd2.differentiable (by simp)).differentiableAt (x := X)).hasFDerivAt.hasDerivAt.deriv
    rw [heq]; exact (hcd2.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨_, _, hχ_d⟩ := physCutoff_deriv_bound C.hR_pos hχ
  -- Now prove all 7 conclusions at any `s ∈ Icc s₀ s₁`!
  intro s hs
  obtain ⟨ha50, hβ1, hβP, hlogP, haP, hexpP, _, hζ_ge, hζ_lt1, hbg_ge1, hbg_le2,
    hμ0, hμ_exp, hexp_a2, hgw_ζ, hexp_nu, hgwNu_ζ⟩ := hRef ν hν (y.β s) (hβref_all s hs)
  set ys := y.state s
  set a := ys.a ν
  set P := ys.P ν
  set μ := ys.mu ν
  set Δ := deltaScale M₀ ρ a (y.β s)
  set ζ := cutPoint (-Kc') P
  set bg' := cutPoint Kg' P
  set DVu := dilOp (ys.cutVu ν ρ χ F)
  set DVv := dilOp (ys.cutVv ν ρ χ T)
  have ha0 : 0 < a := by show 0 < refA ν (y.β s); linarith
  have hP1 : 1 ≤ P := hβ1.trans hβP
  have hP0 : 0 < P := lt_of_lt_of_le one_pos hP1
  have hΔ0 : 0 < Δ := mul_pos (M₀.eval_pos ha0.le) (Real.rpow_pos_of_pos (lt_trans zero_lt_one (hctx.β_gt_one s hs)) _)
  have hΔ1 : Δ ≤ 1 := hΔ1_all s hs
  have hΞs : 4 ≤ ys.Xi ρ C.R := hΞ_all s hs
  have hζ_ge' : 5 / 8 ≤ ζ := hζ_ge
  have hζ_lt1' : ζ < 1 := hζ_lt1
  have hbg_ge1' : 1 ≤ bg' := hbg_ge1
  have hbg_le2' : bg' ≤ 2 := hbg_le2
  -- Continuity of `DVu, DVv` on `Icc 0 bg'` and `Ioi 0`
  set Xmax : ℝ := 4 * ys.Xi ρ C.R + 8
  have hXmax0 : 0 < Xmax := by dsimp only [Xmax]; linarith
  obtain ⟨_, _, _, _, _, hu_r, hv_r, _, hdu_r, hdv_r, _, _, _, _, hd1_r, _, _, _, _⟩ :=
    hReg F₀ T₀ F T τmax y s₀ s₁ Xmax hctx hF₀ hT₀ hβreg_all hXmax0
  have hcut_eq_3 : ∀ x ∈ Icc (0 : ℝ) 3, DVu x = dilOp (ys.rawZu ν ρ F) x ∧ DVv x = dilOp (ys.rawZv ν ρ T) x :=
    fun x hx => dilOp_cut_eq_raw_of_lt_Xi hχ (by rw [abs_of_nonneg hx.1]; linarith [hx.2])
  have hDVu_c0 : ContinuousOn DVu (Icc 0 bg') := by
    have h1 : ContinuousOn (fun x => -(x * dSpace (fun t z => (y.state t).rawZu ν ρ F z) s x)) (Icc 0 bg') :=
      (continuousOn_id.mul (hdu_r.comp (f := fun x : ℝ => (s, x))
        (continuousOn_const.prodMk continuousOn_id) fun x (hx : x ∈ Icc 0 bg') =>
          ⟨hs, ⟨hx.1, by dsimp only [Xmax]; linarith [hx.2, hbg_le2']⟩⟩)).neg
    exact h1.congr fun x hx => (hcut_eq_3 x ⟨hx.1, hx.2.trans (by linarith)⟩).1
  have hDVv_c0 : ContinuousOn DVv (Icc 0 bg') := by
    have h1 : ContinuousOn (fun x => -(x * dSpace (fun t z => (y.state t).rawZv ν ρ T z) s x)) (Icc 0 bg') :=
      (continuousOn_id.mul (hdv_r.comp (f := fun x : ℝ => (s, x))
        (continuousOn_const.prodMk continuousOn_id) fun x (hx : x ∈ Icc 0 bg') =>
          ⟨hs, ⟨hx.1, by dsimp only [Xmax]; linarith [hx.2, hbg_le2']⟩⟩)).neg
    exact h1.congr fun x hx => (hcut_eq_3 x ⟨hx.1, hx.2.trans (by linarith)⟩).2
  have hDVu_ci : ContinuousOn DVu (Ioi 0) := by
    have hA : ContinuousOn DVu (Ioo 0 Xmax) := by
      have h1 : ContinuousOn (fun x => -(x * (deriv χ (ys.lam ρ * x) * ys.lam ρ * ys.rawZu ν ρ F x +
          χ (ys.lam ρ * x) * dSpace (fun t z => (y.state t).rawZu ν ρ F z) s x))) (Ioo 0 Xmax) :=
        (continuousOn_id.mul ((((hχ'_c.comp_continuousOn (continuousOn_const.mul continuousOn_id)).mul
          continuousOn_const).mul (hu_r.comp (f := fun x : ℝ => (s, x))
            (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hs, Ioo_subset_Icc_self hx⟩)).add
          ((hχ.1.continuous.comp_continuousOn (continuousOn_const.mul continuousOn_id)).mul
            (hdu_r.comp (f := fun x : ℝ => (s, x))
              (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hs, Ioo_subset_Icc_self hx⟩)))).neg
      refine h1.congr fun x hx => ?_
      have hdχ : HasDerivAt (fun z => χ (ys.lam ρ * z)) (deriv χ (ys.lam ρ * x) * ys.lam ρ) x := by
        have h := (hχ_d (ys.lam ρ * x)).1.comp x ((hasDerivAt_id x).const_mul (ys.lam ρ))
        refine h.congr_deriv ?_; ring
      have hprod : HasDerivAt (fun z => χ (ys.lam ρ * z) * ys.rawZu ν ρ F z)
          ((deriv χ (ys.lam ρ * x) * ys.lam ρ) * ys.rawZu ν ρ F x +
            χ (ys.lam ρ * x) * deriv (ys.rawZu ν ρ F) x) x := hdχ.mul (hd1_r s hs x hx).1
      dsimp only [DVu]; unfold dilOp ChartState.cutVu; rw [hprod.deriv]; rfl
    have hB : ContinuousOn DVu (Ioi (2 * ys.Xi ρ C.R)) :=
      continuousOn_const.congr fun x hx => (dilOp_cut_zero_of_gt_two_Xi (T := T) C.hR_pos hχ hx).1
    have hU : Ioo 0 Xmax ∪ Ioi (2 * ys.Xi ρ C.R) = Ioi 0 := by
      ext x; simp only [mem_union, mem_Ioo, mem_Ioi]; constructor
      · rintro (⟨h1, _⟩ | h2); exact h1; linarith
      · intro hx0; by_cases hx : x < Xmax; exact Or.inl ⟨hx0, hx⟩; exact Or.inr (by dsimp only [Xmax] at hx; linarith)
    rw [← hU]; exact hA.union_of_isOpen hB isOpen_Ioo isOpen_Ioi
  have hDVv_ci : ContinuousOn DVv (Ioi 0) := by
    have hA : ContinuousOn DVv (Ioo 0 Xmax) := by
      have h1 : ContinuousOn (fun x => -(x * (deriv χ (ys.lam ρ * x) * ys.lam ρ * ys.rawZv ν ρ T x +
          χ (ys.lam ρ * x) * dSpace (fun t z => (y.state t).rawZv ν ρ T z) s x))) (Ioo 0 Xmax) :=
        (continuousOn_id.mul ((((hχ'_c.comp_continuousOn (continuousOn_const.mul continuousOn_id)).mul
          continuousOn_const).mul (hv_r.comp (f := fun x : ℝ => (s, x))
            (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hs, Ioo_subset_Icc_self hx⟩)).add
          ((hχ.1.continuous.comp_continuousOn (continuousOn_const.mul continuousOn_id)).mul
            (hdv_r.comp (f := fun x : ℝ => (s, x))
              (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hs, Ioo_subset_Icc_self hx⟩)))).neg
      refine h1.congr fun x hx => ?_
      have hdχ : HasDerivAt (fun z => χ (ys.lam ρ * z)) (deriv χ (ys.lam ρ * x) * ys.lam ρ) x := by
        have h := (hχ_d (ys.lam ρ * x)).1.comp x ((hasDerivAt_id x).const_mul (ys.lam ρ))
        refine h.congr_deriv ?_; ring
      have hprod : HasDerivAt (fun z => χ (ys.lam ρ * z) * ys.rawZv ν ρ T z)
          ((deriv χ (ys.lam ρ * x) * ys.lam ρ) * ys.rawZv ν ρ T x +
            χ (ys.lam ρ * x) * deriv (ys.rawZv ν ρ T) x) x := hdχ.mul (hd1_r s hs x hx).2.1
      dsimp only [DVv]; unfold dilOp ChartState.cutVv; rw [hprod.deriv]; rfl
    have hB : ContinuousOn DVv (Ioi (2 * ys.Xi ρ C.R)) :=
      continuousOn_const.congr fun x hx => (dilOp_cut_zero_of_gt_two_Xi (F := F) C.hR_pos hχ hx).2
    have hU : Ioo 0 Xmax ∪ Ioi (2 * ys.Xi ρ C.R) = Ioi 0 := by
      ext x; simp only [mem_union, mem_Ioo, mem_Ioi]; constructor
      · rintro (⟨h1, _⟩ | h2); exact h1; linarith
      · intro hx0; by_cases hx : x < Xmax; exact Or.inl ⟨hx0, hx⟩; exact Or.inr (by dsimp only [Xmax] at hx; linarith)
    rw [← hU]; exact hA.union_of_isOpen hB isOpen_Ioo isOpen_Ioi
  -- Bridge cold/strip/hot bounds on `DVu, DVv`
  have hCold_s := hCold_res s hs
  have hTV_s := hTV_res s hs
  have hTF_s := hTF_res s hs
  have hCold_pt : ∀ x ∈ Icc 0 ζ, |DVu x| ≤ Ncold.eval a * μ * P * Δ / gwNu a ν x ∧
      |DVv x| ≤ Ncold.eval a * Δ * (1 + x ^ 2 / gw a x) := fun x hx => by
    have heq := hcut_eq_3 x ⟨hx.1, hx.2.trans (by linarith)⟩
    rw [heq.1, heq.2]; exact hCold_s.1 x hx
  have hCold_x2 : √(∫ x in Icc 0 ζ, (DVu x ^ 2 + DVv x ^ 2) * gw a x) ≤ Ncold.eval a * √P * Δ := by
    have hcongr : ∫ x in Icc 0 ζ, (DVu x ^ 2 + DVv x ^ 2) * gw a x =
        ∫ x in Icc 0 ζ, (dilOp (ys.rawZu ν ρ F) x ^ 2 + dilOp (ys.rawZv ν ρ T) x ^ 2) * gw a x :=
      setIntegral_congr_fun measurableSet_Icc fun x hx => by
        have heq := hcut_eq_3 x ⟨hx.1, hx.2.trans (by linarith)⟩
        rw [heq.1, heq.2]
    rw [hcongr]; exact hCold_s.2.1
  have hCold_m1 : (∫ x in Icc 0 ζ, gwNu a ν x * |DVu x|) ≤ Ncold.eval a * μ * P * Δ := by
    have hcongr : ∫ x in Icc 0 ζ, gwNu a ν x * |DVu x| =
        ∫ x in Icc 0 ζ, gwNu a ν x * |dilOp (ys.rawZu ν ρ F) x| :=
      setIntegral_congr_fun measurableSet_Icc fun x hx => by
        rw [(hcut_eq_3 x ⟨hx.1, hx.2.trans (by linarith)⟩).1]
    rw [hcongr]; exact hCold_s.2.2.1
  have hCold_m2 : √(∫ x in Icc 0 ζ, DVu x ^ 2 * gwNu a ν x) ≤ Ncold.eval a * √μ * P * Δ := by
    have hcongr : ∫ x in Icc 0 ζ, DVu x ^ 2 * gwNu a ν x =
        ∫ x in Icc 0 ζ, dilOp (ys.rawZu ν ρ F) x ^ 2 * gwNu a ν x :=
      setIntegral_congr_fun measurableSet_Icc fun x hx => by
        rw [(hcut_eq_3 x ⟨hx.1, hx.2.trans (by linarith)⟩).1]
    rw [hcongr]; exact hCold_s.2.2.2
  have hStrip_pt : ∀ x ∈ Icc ζ bg', |DVu x| + |DVv x| ≤ (2 * Nstrip.eval a) * P * Δ := fun x hx => by
    have hx0 : 0 ≤ x := by linarith [hx.1]
    have hx2 : x ≤ 2 := hx.2.trans hbg_le2'
    have heq := hcut_eq_3 x ⟨hx0, by linarith⟩
    rw [heq.1, heq.2]
    have hmem : x ∈ stripSet P Kin_s := mem_stripSet_of_Icc_cutPoint hP0 hx0
      ((cutPoint_mono hP1 (by linarith [le_max_right C.Kin Kc'])).trans hx.1)
      (hx.2.trans (cutPoint_mono hP1 (hKg'_lt_Kin.le.trans (le_max_left C.Kin Kc'))))
    have hst := hStrip_res s hs x hmem
    unfold dilOp
    rw [abs_neg, abs_neg, abs_mul, abs_mul, abs_of_nonneg hx0]
    calc x * |deriv (ys.rawZu ν ρ F) x| + x * |deriv (ys.rawZv ν ρ T) x|
        = x * (|deriv (ys.rawZu ν ρ F) x| + |deriv (ys.rawZv ν ρ T) x|) := by ring
      _ ≤ 2 * (Nstrip.eval a * P * Δ) := mul_le_mul hx2 hst (by positivity) (by norm_num)
      _ = 2 * Nstrip.eval a * P * Δ := by ring
  have hstrip_len : bg' - ζ ≤ Ksum * Real.log P / P := by
    dsimp only [bg', ζ, Ksum]; unfold cutPoint
    have heq : 1 + (Kg' * Real.log P - innerC0) / P - (1 + (-Kc' * Real.log P - innerC0) / P) =
        (Kc' + Kg') * Real.log P / P := by ring
    rw [heq]
  have ha1 : 1 ≤ a := by show 1 ≤ refA ν (y.β s); linarith
  have hbase := prep_combine_base (a := a) (μ := μ) hν ha50 hP1 hlogP haP hexpP hμ0 hΔ0 hΔ1
    hζ_ge' hζ_lt1' hbg_ge1' hbg_le2' (cutPoint_mono hP1 hKg'_lt_Kin.le)
    (by linarith [C.hH]) C.hJf C.hJsp hKsum_nn hCref
    (Ncold.eval_nonneg ha0.le) (mul_nonneg (by norm_num) (Nstrip.eval_nonneg ha0.le))
    (Ntv.eval_nonneg ha0.le) (Ntf.eval_nonneg ha0.le) hC8 hCnu4 hCnu8
    hμ_exp hexp_a2 hgw_ζ hexp_nu hgwNu_ζ hstrip_len
    (htail8 ha1 hbg_ge1') (htailnu4 ha1 hν hbg_ge1') (htailnu8 ha1 hν hbg_ge1')
    hDVu_c0 hDVv_c0 hDVu_ci hDVv_ci hCold_pt hCold_x2 hCold_m1 hCold_m2 hStrip_pt
    hTV_s.1 hTV_s.2 hTF_s.2
  have hq_res := prep_combine_q (a := a) q ha50 hP1 hlogP hΔ0 hΔ1
    hζ_ge' hζ_lt1' hbg_ge1' hbg_le2' hJf_nn hKsum_nn hCref
    (Ncold.eval_nonneg ha0.le) (mul_nonneg (by norm_num) (Nstrip.eval_nonneg ha0.le))
    (Ntv.eval_nonneg ha0.le) (Ntf.eval_nonneg ha0.le) hCq
    hexp_a2 hgw_ζ hstrip_len (htailq ha1 hbg_ge1')
    hDVu_c0 hDVv_c0 hDVu_ci hDVv_ci hCold_x2 hStrip_pt hTV_s.2 hTF_s.2
  -- Compare each of `Mx2 + Msup + Ctf`, `Mx2`, `Msup`, `Mm1`, `Mm2` against `N.eval a`, and `Mq` against `Nq.eval a`
  have hN_eval : N.eval a = 3 * K0 * (1 + a) ^ 7 *
      (Ncold.eval a + 2 * Nstrip.eval a + Ntf.eval a + Ntv.eval a) := by
    dsimp only [N, Nsum]
    simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const, PosPoly.eval_oneAddPow]; ring
  have hNq_eval : Nq.eval a = Kq * (1 + a) *
      (Ncold.eval a + 2 * Nstrip.eval a + Ntf.eval a + Ntv.eval a) := by
    dsimp only [Nq, Nsum]
    simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const, PosPoly.eval_oneAddPow, pow_one]; ring
  have h1a : 1 ≤ 1 + a := by linarith
  have h1a7_nn : 0 ≤ (1 + a) ^ 7 := pow_nonneg (by linarith) 7
  have ha_le : a ≤ (1 + a) ^ 7 := (by linarith : a ≤ (1 + a) ^ 1).trans (pow_le_pow_right₀ h1a (by norm_num))
  have ha3_le : a ^ 3 ≤ (1 + a) ^ 7 :=
    (pow_le_pow_left₀ ha0.le (by linarith) 3).trans (pow_le_pow_right₀ h1a (by norm_num))
  have ha6_le : a ^ 6 ≤ (1 + a) ^ 7 :=
    (pow_le_pow_left₀ ha0.le (by linarith) 6).trans (pow_le_pow_right₀ h1a (by norm_num))
  have ha7_le : a ^ 7 ≤ (1 + a) ^ 7 := pow_le_pow_left₀ ha0.le (by linarith) 7
  have h1_le : (1 : ℝ) ≤ (1 + a) ^ 7 := one_le_pow₀ h1a
  have hNc0 : 0 ≤ Ncold.eval a := Ncold.eval_nonneg ha0.le
  have hNs0 : 0 ≤ Nstrip.eval a := Nstrip.eval_nonneg ha0.le
  have hNtf0 : 0 ≤ Ntf.eval a := Ntf.eval_nonneg ha0.le
  have hNtv0 : 0 ≤ Ntv.eval a := Ntv.eval_nonneg ha0.le
  set S : ℝ := Ncold.eval a + 2 * Nstrip.eval a + Ntf.eval a + Ntv.eval a
  have hS0' : 0 ≤ S := by dsimp only [S]; positivity
  set Msup := (Cref * a ^ 6 + 2) * Ncold.eval a + 2 * Nstrip.eval a + 256 * Ntf.eval a + Ntv.eval a
  set Mx2 := Ncold.eval a + √(Ksum * Cref) * (2 * Nstrip.eval a) * a + 2 * √C8 * (Ntf.eval a + Ntv.eval a) * a
  set Mm1 := Ncold.eval a + Ksum * Cref * (2 * Nstrip.eval a) * a ^ 7 + Cnu4 * Cref * Ntf.eval a * a
  set Mm2 := Ncold.eval a + √(Ksum * Cref) * (2 * Nstrip.eval a) * a ^ 3 + √(Cnu8 * Cref) * Ntf.eval a * a
  have hK0_nn_terms : 0 ≤ 2 * √(Ksum * Cref) ∧ 0 ≤ 2 * √C8 ∧ 0 ≤ Ksum * Cref ∧ 0 ≤ Cnu4 * Cref ∧ 0 ≤ √(Cnu8 * Cref) :=
    ⟨by positivity, by positivity, by positivity, by positivity, by positivity⟩
  have hK_1 : 1 ≤ K0 := by dsimp only [K0]; linarith [hCref, hK0_nn_terms.1, hK0_nn_terms.2.1, hK0_nn_terms.2.2.1, hK0_nn_terms.2.2.2.1, hK0_nn_terms.2.2.2.2]
  have hK_256 : 256 ≤ K0 := by dsimp only [K0]; linarith [hCref, hK0_nn_terms.1, hK0_nn_terms.2.1, hK0_nn_terms.2.2.1, hK0_nn_terms.2.2.2.1, hK0_nn_terms.2.2.2.2]
  have hK_Cref2 : Cref + 2 ≤ K0 := by dsimp only [K0]; linarith [hCref, hK0_nn_terms.1, hK0_nn_terms.2.1, hK0_nn_terms.2.2.1, hK0_nn_terms.2.2.2.1, hK0_nn_terms.2.2.2.2]
  have hK_s : √(Ksum * Cref) ≤ K0 := by dsimp only [K0]; linarith [hCref, hK0_nn_terms.1, hK0_nn_terms.2.1, hK0_nn_terms.2.2.1, hK0_nn_terms.2.2.2.1, hK0_nn_terms.2.2.2.2]
  have hK_8 : 2 * √C8 ≤ K0 := by dsimp only [K0]; linarith [hCref, hK0_nn_terms.1, hK0_nn_terms.2.1, hK0_nn_terms.2.2.1, hK0_nn_terms.2.2.2.1, hK0_nn_terms.2.2.2.2]
  have hK_m : Ksum * Cref ≤ K0 := by dsimp only [K0]; linarith [hCref, hK0_nn_terms.1, hK0_nn_terms.2.1, hK0_nn_terms.2.2.1, hK0_nn_terms.2.2.2.1, hK0_nn_terms.2.2.2.2]
  have hK_4 : Cnu4 * Cref ≤ K0 := by dsimp only [K0]; linarith [hCref, hK0_nn_terms.1, hK0_nn_terms.2.1, hK0_nn_terms.2.2.1, hK0_nn_terms.2.2.2.1, hK0_nn_terms.2.2.2.2]
  have hK_n8 : √(Cnu8 * Cref) ≤ K0 := by dsimp only [K0]; linarith [hCref, hK0_nn_terms.1, hK0_nn_terms.2.1, hK0_nn_terms.2.2.1, hK0_nn_terms.2.2.2.1, hK0_nn_terms.2.2.2.2]
  have h1_le_K : 1 ≤ K0 * (1 + a) ^ 7 := by exact_mod_cast one_le_mul_of_one_le_of_one_le hK_1 h1_le
  have hMsup_le : Msup ≤ K0 * (1 + a) ^ 7 * S := by
    have h1 : (Cref * a ^ 6 + 2) * Ncold.eval a ≤ K0 * (1 + a) ^ 7 * Ncold.eval a := by
      have ha6' : Cref * a ^ 6 + 2 ≤ (Cref + 2) * (1 + a) ^ 7 := by
        have hm1 : Cref * a ^ 6 ≤ Cref * (1 + a) ^ 7 := mul_le_mul_of_nonneg_left ha6_le (by linarith)
        have hm2 : (2 : ℝ) ≤ 2 * (1 + a) ^ 7 := by linarith
        linarith
      exact mul_le_mul_of_nonneg_right (ha6'.trans (mul_le_mul_of_nonneg_right hK_Cref2 h1a7_nn)) hNc0
    have h2 : 2 * Nstrip.eval a ≤ K0 * (1 + a) ^ 7 * (2 * Nstrip.eval a) := le_mul_of_one_le_left (by positivity) h1_le_K
    have h3 : 256 * Ntf.eval a ≤ K0 * (1 + a) ^ 7 * Ntf.eval a :=
      mul_le_mul_of_nonneg_right (hK_256.trans (le_mul_of_one_le_right hK0_pos.le h1_le)) hNtf0
    have h4 : Ntv.eval a ≤ K0 * (1 + a) ^ 7 * Ntv.eval a := le_mul_of_one_le_left hNtv0 h1_le_K
    dsimp only [Msup, S]; linarith
  have hMx2_le : Mx2 ≤ K0 * (1 + a) ^ 7 * S := by
    have h1 : Ncold.eval a ≤ K0 * (1 + a) ^ 7 * Ncold.eval a := le_mul_of_one_le_left hNc0 h1_le_K
    have h2 : √(Ksum * Cref) * (2 * Nstrip.eval a) * a ≤ K0 * (1 + a) ^ 7 * (2 * Nstrip.eval a) := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul hK_s ha_le ha0.le hK0_pos.le) (show 0 ≤ 2 * Nstrip.eval a by positivity)
      linarith only [hm]
    have h3 : 2 * √C8 * (Ntf.eval a + Ntv.eval a) * a ≤ K0 * (1 + a) ^ 7 * (Ntf.eval a + Ntv.eval a) := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul hK_8 ha_le ha0.le hK0_pos.le) (add_nonneg hNtf0 hNtv0)
      linarith only [hm]
    dsimp only [Mx2, S]; linarith
  have hCtf_le : Ntf.eval a ≤ K0 * (1 + a) ^ 7 * S :=
    (show Ntf.eval a ≤ S by dsimp only [S]; linarith).trans (le_mul_of_one_le_left hS0' h1_le_K)
  have hMm1_le : Mm1 ≤ K0 * (1 + a) ^ 7 * S := by
    have h1 : Ncold.eval a ≤ K0 * (1 + a) ^ 7 * Ncold.eval a := le_mul_of_one_le_left hNc0 h1_le_K
    have h2 : Ksum * Cref * (2 * Nstrip.eval a) * a ^ 7 ≤ K0 * (1 + a) ^ 7 * (2 * Nstrip.eval a) := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul hK_m ha7_le (pow_nonneg ha0.le 7) hK0_pos.le) (show 0 ≤ 2 * Nstrip.eval a by positivity)
      linarith only [hm]
    have h3 : Cnu4 * Cref * Ntf.eval a * a ≤ K0 * (1 + a) ^ 7 * Ntf.eval a := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul hK_4 ha_le ha0.le hK0_pos.le) hNtf0
      linarith only [hm]
    have h4 : 0 ≤ K0 * (1 + a) ^ 7 * Ntv.eval a := by positivity
    dsimp only [Mm1, S]; linarith
  have hMm2_le : Mm2 ≤ K0 * (1 + a) ^ 7 * S := by
    have h1 : Ncold.eval a ≤ K0 * (1 + a) ^ 7 * Ncold.eval a := le_mul_of_one_le_left hNc0 h1_le_K
    have h2 : √(Ksum * Cref) * (2 * Nstrip.eval a) * a ^ 3 ≤ K0 * (1 + a) ^ 7 * (2 * Nstrip.eval a) := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul hK_s ha3_le (pow_nonneg ha0.le 3) hK0_pos.le) (show 0 ≤ 2 * Nstrip.eval a by positivity)
      linarith only [hm]
    have h3 : √(Cnu8 * Cref) * Ntf.eval a * a ≤ K0 * (1 + a) ^ 7 * Ntf.eval a := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul hK_n8 ha_le ha0.le hK0_pos.le) hNtf0
      linarith only [hm]
    have h4 : 0 ≤ K0 * (1 + a) ^ 7 * Ntv.eval a := by positivity
    dsimp only [Mm2, S]; linarith
  have hK0S_nn : 0 ≤ K0 * (1 + a) ^ 7 * S := by positivity
  have hMq_le : 2 ^ q * Ncold.eval a + 3 ^ q * √(Ksum * Cref) * (2 * Nstrip.eval a) * a +
      2 * √Cq * (Ntf.eval a + Ntv.eval a) * a ≤ Nq.eval a := by
    rw [hNq_eval]
    have hKq_nn : 0 ≤ (2 : ℝ) ^ q ∧ 0 ≤ (3 : ℝ) ^ q * √(Ksum * Cref) ∧ 0 ≤ 2 * √Cq :=
      ⟨by positivity, by positivity, by positivity⟩
    have h1 : 2 ^ q * Ncold.eval a ≤ Kq * (1 + a) * Ncold.eval a := by
      have hK2 : (2 : ℝ) ^ q ≤ Kq := by dsimp only [Kq]; linarith [hKq_nn.2.1, hKq_nn.2.2]
      exact mul_le_mul_of_nonneg_right (hK2.trans (le_mul_of_one_le_right hKq_pos.le h1a)) hNc0
    have h2 : 3 ^ q * √(Ksum * Cref) * (2 * Nstrip.eval a) * a ≤ Kq * (1 + a) * (2 * Nstrip.eval a) := by
      have hK3 : (3 : ℝ) ^ q * √(Ksum * Cref) ≤ Kq := by dsimp only [Kq]; linarith [hKq_nn.1, hKq_nn.2.1, hKq_nn.2.2]
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul hK3 (show a ≤ 1 + a by linarith) ha0.le hKq_pos.le) (show 0 ≤ 2 * Nstrip.eval a by positivity)
      linarith only [hm]
    have h3 : 2 * √Cq * (Ntf.eval a + Ntv.eval a) * a ≤ Kq * (1 + a) * (Ntf.eval a + Ntv.eval a) := by
      have hKc : 2 * √Cq ≤ Kq := by dsimp only [Kq]; linarith [hKq_nn.1, hKq_nn.2.1]
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul hKc (show a ≤ 1 + a by linarith) ha0.le hKq_pos.le) (add_nonneg hNtf0 hNtv0)
      linarith only [hm]
    dsimp only [S]; linarith
  refine ⟨hbase.1.trans (by rw [hN_eval]; dsimp only [S]; linarith),
    hbase.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by rw [hN_eval]; linarith) (Real.sqrt_nonneg _)) hΔ0.le),
    fun x hx => (hbase.2.2.1 x hx).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by rw [hN_eval]; linarith) hP0.le) hΔ0.le),
    hbase.2.2.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by rw [hN_eval]; linarith) hμ0.le) hP0.le) hΔ0.le),
    hbase.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by rw [hN_eval]; linarith) (Real.sqrt_nonneg _)) hP0.le) hΔ0.le),
    fun x hx => (hbase.2.2.2.2.2 x hx).trans (mul_le_mul_of_nonneg_right (by rw [hN_eval]; linarith) (pow_nonneg (by linarith) _)),
    hq_res.trans (div_le_div_of_nonneg_right hMq_le (Real.sqrt_nonneg _))⟩

end ThermoBlowup.Dyn.V
