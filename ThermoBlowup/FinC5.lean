/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track C (File 5): **C3 — `ClosureInputs_final'` (N19, SEAMS S1, S2, S8, S12)**

Assembles all regional bootstrap barriers `(R1)–(R7)` (`FinC4c`), `hottempv5:reserve` (`DynV2`),
`rawprepv5:theorem` (`DynV9`), `filteredprepv6:theorem` (`FinC1`), hot tail `(T3^+)` (`FinC5a`,
`FinC5b`), and degenerate `s₀ = s₁` initial-slice package (`FinC5b`) to prove `ClosureInputs_final'`
for `Φ.PF` taking ONLY Track F's `rc9_admissible_statement' Φ.PF ρ C χ` plus explicit paper-order
cut lower bounds:
- `21 ≤ C.Kc`
- `200 * (C.Jf + 7) + 1 ≤ C.Kh` (implies `20 * (C.Jf + 2 * pExp ρ + 4) + 7 ≤ C.Kh`)
- `K_hot(Φ, Hmax) ≤ C.Kin` (from `FinC5a.finalData_centralspacev4_hot`, alongside `22 + 220 * (C.H + 10) ≤ C.Kin`)
- `C.Kh + 200 * (C.Jf + 7) ≤ C.M`

### SEAM S12 Repair (`ClosureInputs_final'`)
Exact copy of `FinStmt2.ClosureInputs_final` adding ONLY the missing initial-phase hypothesis
`y.h s₀ = familyH0 PF β₀ hβ₀ α` (without which `FinStmt2.ClosureInputs_final` is mathematically
false, as `h_bad = -exp(-B₀/4)` shifts the chart origin into the hot region; in `FinC6.lean`,
`rc9_tubeimplies_final` discharges `y.h s₀ = familyH0` automatically from the initial pin condition
so `FinStmt2.rc9_tubeimplies_final_statement` requires ZERO modification!).
-/
import ThermoBlowup.FinC4c
import ThermoBlowup.FinC5c
import ThermoBlowup.FinStmt2

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ThermoBlowup.Dyn.Final.C

open ThermoBlowup
open ThermoBlowup.Dyn
open ThermoBlowup.Dyn.Final

/-! ### 1. SEAM S12-repaired `ClosureInputs_final'` -/

/-- **SEAM S12-repaired `ClosureInputs_final`**: exact copy of `FinStmt2.ClosureInputs_final`
adding ONLY `y.h s₀ = familyH0 PF β₀ hβ₀ α →` right after `y.τ s₀ = 0 →`. -/
def ClosureInputs_final' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ →
  20 * (C.Jf + 2 * pExp ρ + 4) + 7 ≤ C.Kh →
  22 + 220 * (C.H + 10) ≤ C.Kin →
  IsPhysCutoff C.R χ → CutsK2 PF C →
  ∀ (M₀ Pf Pamp Ng : PosPoly), 1 ≤ Pf.coeff 0 → 1 ≤ Pamp.coeff 0 →
    (∃ ell : ℝ → ℝ, IsHotFlattening C.R ell ∧
      ∃ (Nδ Nn Ngi Ncut₀ CG CPr CD₀ : PosPoly) (Cstar S0 βbar : ℝ),
        0 < Cstar ∧ 4 ≤ S0 ∧ βmin ≤ βbar ∧
        ∀ (β₀ K₀ : ℝ) (hβ₀ : βmin ≤ β₀) (α : Fin 4 → ℝ),
          βbar ≤ β₀ → C.Kminus ≤ K₀ → K₀ ≤ C.Kplus →
          InAlphaRange ρ M₀ Pf Pamp (refA ν β₀) (refP ν β₀) β₀ α →
          ∀ (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ s_ext : ℝ),
            let F₀ := familyF0 PF ρ C χ β₀ K₀ hβ₀ α
            let T₀ := familyT0 PF ρ C χ β₀ K₀ hβ₀ α
            ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s_ext →
            s₀ ≤ s₁ → s₁ ≤ s_ext → y.β s₀ = β₀ → y.K s₀ = K₀ → y.τ s₀ = 0 →
            y.h s₀ = familyH0 PF β₀ hβ₀ α →
            y.IsChartTrajOn' PF ρ χ βmin K₀ (τmax : EReal) F T s₀ (Icc s₀ s_ext) →
            TubeInputsTIOn PF ρ C χ M₀ Ng F T y (Icc s₀ s_ext) s₀ s₁ →
            -- (1) `(N1)–(N5)` on `[s₀, s₁]`
            (∀ s ∈ Icc s₀ s₁, NonlinearInputsN1_N5 ν ρ C χ M₀ Nδ Nn Cstar S0 F T (y.state s)) ∧
            -- (2) Upper barrier `(R6)` at `ell` for `hottempv5:reserve`
            (∀ s ∈ Icc s₀ s₁,
              let ys := y.state s
              let a := ys.a ν
              let P := ys.P ν
              let δ := Nδ.eval a * deltaScale M₀ ρ a (y.β s)
              let bh := cutPoint C.Kh P
              ∀ X ≥ ys.lam ρ * bh,
                let z := ell X / ys.lam ρ
                T (y.τ s) X ≤ ys.Theta ρ + (ys.yh ν z + δ * (2 - √(bh / z))) / ys.q) ∧
            -- (3) Wider strip and `4 R` hot value/fuel bounds for `filteredprepv6:theorem` / `fimiv7:cutprepared`
            (∀ s ∈ Icc s₀ s₁,
              let ys := y.state s
              let a := ys.a ν
              let P := ys.P ν
              let B := ys.B ρ
              let Δ := deltaScale M₀ ρ a (y.β s)
              let δ := Nδ.eval a * Δ
              let bh := cutPoint C.Kh P
              (∀ x ∈ stripSet P C.M, |ys.rawZu ν ρ F x| + |ys.rawZv ν ρ T x| ≤ Nn.eval a * Δ) ∧
              ∀ x ∈ Icc bh (4 * ys.Xi ρ C.R),
                let E0 := profEvalE ν (y.β s) x * Real.exp (lawQB ρ B (ys.yh ν x))
                0 ≤ ys.fullFuel ν ρ F x ∧
                ys.fullFuel ν ρ F x ≤ Cstar * a * δ ^ 2 * P ^ (-C.Jf) * E0⁻¹ * √(bh / x) ∧
                -(Nn.eval a * δ * √(x / bh)) ≤ ys.rawZv ν ρ T x ∧
                ys.rawZv ν ρ T x ≤ δ * (2 - √(bh / x))) ∧
            -- (4) Initial cold, strip, and S1 hot derivative bounds at `s₀`
            (∀ x ∈ Icc 0 (cutPoint (-C.Kc) ((y.state s₀).P ν)),
              let ys₀ := y.state s₀
              let a₀ := ys₀.a ν; let P₀ := ys₀.P ν; let μ₀ := ys₀.mu ν
              let Δ₀ := deltaScale M₀ ρ a₀ (y.β s₀)
              gwNu a₀ ν x * |deriv (ys₀.rawZu ν ρ F) x| ≤ Ngi.eval a₀ * μ₀ * P₀ * Δ₀ ∧
              gw a₀ x * |deriv (ys₀.rawZv ν ρ T) x| ≤ Ngi.eval a₀ * Δ₀) ∧
            (∀ x ∈ stripSet ((y.state s₀).P ν) C.M,
              |deriv ((y.state s₀).rawZu ν ρ F) x| + |deriv ((y.state s₀).rawZv ν ρ T) x| ≤
                Ngi.eval ((y.state s₀).a ν) * (y.state s₀).P ν *
                  deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀)) ∧
            (let ys₀ := y.state s₀
             let a₀ := ys₀.a ν; let P₀ := ys₀.P ν; let B₀ := ys₀.B ρ
             let Δ₀ := deltaScale M₀ ρ a₀ (y.β s₀)
             let δ₀ := Nδ.eval a₀ * Δ₀
             let bh₀ := cutPoint C.Kh P₀
             (∀ x ∈ Ioo bh₀ (bh₀ + 3 / a₀), |deriv (ys₀.rawZv ν ρ T) x| ≤ Ngi.eval a₀ * P₀ * δ₀) ∧
             (∀ x ∈ Ioo (bh₀ + 1 / a₀) (4 * ys₀.Xi ρ C.R),
               |deriv (ys₀.rawZv ν ρ T) x| ≤ Ngi.eval a₀ * δ₀ * (1 + x) ^ (3 / 2 : ℝ)) ∧
             (∀ x ∈ Ioo bh₀ (4 * ys₀.Xi ρ C.R),
               let E0 := profEvalE ν (y.β s₀) x * Real.exp (lawQB ρ B₀ (ys₀.yh ν x))
               |deriv (ys₀.fullFuel ν ρ F) x| ≤
                 Ngi.eval a₀ * (P₀ + a₀ * x) *
                   (Cstar * a₀ * δ₀ ^ 2 * P₀ ^ (-C.Jf) * E0⁻¹ * √(bh₀ / x)))) ∧
            -- (5) `(T9)`, remainder `(T3)` for `R`, and hot tail `(T3^+)`
            (∀ s ∈ Icc s₀ s₁, ∀ hβ : βmin ≤ y.β s,
              let ys := y.state s; let a := ys.a ν; let P := ys.P ν
              let Δ := deltaScale M₀ ρ a (y.β s)
              let Wu := ys.filtWu PF ρ χ F T hβ
              let Ru := ys.remRu PF ρ χ F T hβ
              let Rv := ys.remRv PF ρ χ F T hβ
              let DVu := dilOp (ys.cutVu ν ρ χ F)
              let DVv := dilOp (ys.cutVv ν ρ χ T)
              let xc := cutPoint (-C.K) P
              (∀ x ≥ 0, |Ru x| + |Rv x| ≤ CPr.eval a * P * Δ * (1 + x) ^ 2) ∧
              (∀ x ≥ cutPoint C.Kin P,
                P ^ C.H * (1 + x) ^ (-C.Jsp) * (|Wu x| + |Ru x|) ≤ CPr.eval a * P * Δ) ∧
              (∀ x ∈ Icc 0 xc,
                |DVu x| ≤ CG.eval a * ys.mu ν * P * Δ / gwNu a ν x ∧
                |DVv x| ≤ CG.eval a * Δ * (1 + x ^ 2 / gw a x)) ∧
              (∀ x ≥ xc, |DVu x| + |DVv x| ≤ CG.eval a * P * Δ * (1 + x) ^ 4)) ∧
            -- (6) Degenerate single-point `s₀ = s₁` initial-slice `(T1)`, `|W|`, and `(R10)` (`CutResSmallOn'`)
            (s₀ = s₁ →
              CutResSmallOn' ν ρ C χ C.H Ncut₀ F T y (Icc s₀ s_ext) s₀ s₀ ∧
              ∀ hβ : βmin ≤ y.β s₀,
                let ys := y.state s₀; let a := ys.a ν; let P := ys.P ν
                let Δ := deltaScale M₀ ρ a (y.β s₀)
                let Wu := ys.filtWu PF ρ χ F T hβ
                let Wv := ys.filtWv PF ρ χ F T hβ
                let DWu := dilOp Wu; let DWv := dilOp Wv
                prepFnNorm a P C.H C.Jsp C.Kin (fun x => DWu x / (P * Δ)) (fun x => DWv x / (P * Δ)) ≤
                  CD₀.eval a ∧
                (∀ x ≥ 0, |DWu x| + |DWv x| ≤ CD₀.eval a * P * Δ * (1 + x) ^ 4) ∧
                (∀ x ≥ 0, |Wu x| + |Wv x| ≤ CPr.eval a * P * Δ * (1 + x) ^ 2)))

/-! ### 2. Proof of C3 (`ClosureInputs_final'`) -/

private lemma two_mul_pExp_lt_H_C {ν : ℝ} {ρ : ℕ} {C : CutsData}
    (hν1 : 2 / 3 < ν) (hpL : pExp ρ < ν⁻¹) :
    2 * pExp ρ < C.H := by
  have hν0 : 0 < ν := by linarith only [hν1]
  have hinv : ν⁻¹ < 3 / 2 := by
    rw [inv_lt_comm₀ hν0 (by norm_num : (0 : ℝ) < 3 / 2)]
    linarith only [hν1]
  linarith only [hpL, hinv, C.hH]

private lemma scaled_fuel_cap_C {ν Cbd Kminus β K Fval : ℝ}
    (hν : 0 < ν) (hKm : 0 < Kminus) (hβ : 0 < β)
    (hK : Kminus / 2 ≤ K) (hF0 : 0 ≤ Fval) (hF : Fval ≤ Cbd) :
    (β / K) * ν * Fval ≤ (2 * ν * Cbd / Kminus) * β := by
  have hK0 : 0 < K := by linarith only [hKm, hK]
  have hinv : K⁻¹ ≤ 2 / Kminus := by
    rw [le_div_iff₀ hKm]
    have h1 : K⁻¹ * Kminus ≤ K⁻¹ * (2 * K) :=
      mul_le_mul_of_nonneg_left (by linarith only [hK]) (inv_nonneg.mpr hK0.le)
    have h2 : K⁻¹ * (2 * K) = 2 := by field_simp [hK0.ne']
    linarith only [h1, h2]
  have hβν : 0 ≤ β * ν := mul_nonneg hβ.le hν.le
  calc (β / K) * ν * Fval = (β * ν) * K⁻¹ * Fval := by ring
    _ ≤ (β * ν) * (2 / Kminus) * Cbd :=
        mul_le_mul (mul_le_mul_of_nonneg_left hinv hβν) hF hF0 (mul_nonneg hβν (by positivity))
    _ = (2 * ν * Cbd / Kminus) * β := by ring

set_option maxHeartbeats 3000000 in
/-- **C3 (`ClosureInputs_final'`, N19)**: proved for `Φ.PF` from Track F's
`rc9_admissible_statement' Φ.PF ρ C χ`, `Dyn.VIIA.Need.centralspacev4_hot Φ.PF C`, and
explicit paper-order cut lower bounds `21 ≤ C.Kc`, `200 * (C.Jf + 7) + 1 ≤ C.Kh`,
`C.Kh + 200 * (C.Jf + 7) ≤ C.M`. -/
theorem closureInputs_final_of_hot {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hKc : 21 ≤ C.Kc)
    (hKh : 200 * (C.Jf + 7) + 1 ≤ C.Kh)
    (hM : C.Kh + 200 * (C.Jf + 7) ≤ C.M)
    (hHot : Dyn.VIIA.Need.centralspacev4_hot Φ.PF C)
    (hAdm : rc9_admissible_statement' Φ.PF ρ C χ) :
    ClosureInputs_final' Φ.PF ρ C χ := by
  intro hν1 hν2 hρ hpL hKh_s1 hKin hχ hK2 M₀ Pf Pamp Ng hPf1 hPamp1
  have hν_half : 1 / 2 ≤ ν := by linarith only [hν1]
  have hν0 : 0 < ν := by linarith only [hν1]
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν_half, hν2.le⟩
  have hρ2 : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := by linarith only [hρ2]
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith only [hρ2])
  have hp0 : 0 < pExp ρ := by linarith only [hp1]
  have hKp : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
  have hKh_pos : 0 < C.Kh := lt_trans (by linarith only [C.hKf]) C.hKh
  -- 1. Regional barriers `(R1)–(R7)` & Clauses (1)–(4) + `(R3)` cold `dilOp`
  obtain ⟨Nδ, Nn, Ngi, CG_cold, Cbd, βreg, hCbd0, hβreg_m, hReg⟩ :=
    regional_barriers_of_adm Φ hρ hpL hKc hKh hM hχ hK2 hAdm M₀ Pf Pamp Ng hPf1 hPamp1
  -- 2. `hottempv5:reserve` (`DynV2`)
  obtain ⟨Ccap_res, _, _, hCcap_res, _, hRes_H⟩ :=
    Dyn.V.hottempv5_reserve_of ν ρ C.Kminus C.Kplus hν_half hν2 hρ hpL
      C.hKminus_pos C.hKmp M₀ Ng Nδ Nn Nn C.R C.Kc C.Kh 2 Cbd
      C.hR_pos C.hKc hKh_pos (by norm_num) hCbd0
  obtain ⟨βres, _, hRes_main⟩ := hRes_H C.H (two_mul_pExp_lt_H_C hν1 hpL)
  set Ccap : ℝ := max Ccap_res Cbd
  have hCcap0 : 0 < Ccap := lt_of_lt_of_le hCcap_res (le_max_left _ _)
  set CF : ℝ := 2 * ν * Cbd / C.Kminus
  have hCF0 : 0 < CF := div_pos (mul_pos (mul_pos two_pos hν0) hCbd0) C.hKminus_pos
  -- 3. `filteredprepv6:theorem` (`FinC1`) & `rawprepv5:theorem` (`DynV9`)
  obtain ⟨Nfilt, βfilt, _, hFilt_q⟩ :=
    filteredprepv6_theorem_final Φ ρ C χ hpL hKin hχ M₀ Ng Nδ Nn Ngi (PosPoly.const 1 one_pos)
      1 CF 4 Ccap one_pos hCF0 le_rfl hCcap0
  obtain ⟨_, hFilt_main⟩ := hFilt_q 0
  obtain ⟨Nraw, βraw, _, hRaw_q⟩ :=
    Dyn.V.rawprepv5_theorem_proved ν ρ C χ hν_half hν2 hρ hpL hχ M₀ Ng Nδ Nn Ngi
      1 CF 4 Ccap one_pos hCF0 le_rfl hCcap0
  obtain ⟨_, hRaw_main⟩ := hRaw_q 0
  -- 4. Hot tail `(T3^+)` (`FinC5b`), degenerate single-point `CutResSmallOn'` & initial `(T1)/(T3)/(T9)`
  obtain ⟨N_T3p, β_T3p, _, hT3p⟩ := hot_tail_T3p_of_hot Φ hρ hχ hHot M₀ Ng Nδ
  obtain ⟨Ncut₀, βcut0, _, hCut0⟩ :=
    cutResSmallOn'_single_point hν_half hν2 hρ hKh_s1 hχ M₀ Ng Nδ Nn Ngi
  obtain ⟨CD₀, CPr₀, CG₀, βinit0, _, hInit0⟩ :=
    init_slice_T1_T3_T9_at_s0 Φ hν1 hρ hpL hKin hχ hK2 hAdm M₀ Pf Pamp hPf1 hPamp1
  -- 5. Auxiliary bounds for `|k|`, `|refFa|`, `|h| ≤ 1/8`, `Xi ≥ 2`, `cutPoint (-C.K) P ≤ 1`
  obtain ⟨Npin, βpin, _, hPin_bd⟩ := finalData_centralpinv4_theorem_all Φ 1 le_rfl
  obtain ⟨βfa, _, hFa_poly⟩ := refFa_poly_bound hν_half hν2
  obtain ⟨βcf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨βng, _, hng_sm⟩ := DynCold.posPoly_prod_small Ng M₀ 0 1 zero_le_one
    (κ := pExp ρ - 1) (η := 1 / 8) (by linarith only [hp1]) (by norm_num)
  set cB : ℝ := (1 / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ
  have hcB0 : 0 < cB := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨β_Xi, hXi_ev⟩ := Filter.eventually_atTop.mp
    (eventually_poly_le_rpow ((6 + 2 * |Real.log (C.R / 2)|) / cB) 1 hp0)
  -- Fix final polynomials BEFORE the trajectory
  let CG : PosPoly := (CG_cold.maxPoly Nraw).maxPoly CG₀
  let CPr : PosPoly := (((Nfilt.smulPos 2 two_pos).add CPr₀).add N_T3p).add
    ((Ng.add Npin).smulPos 60 (by norm_num))
  set βA_K : ℝ := Real.exp (192 * (C.K + |innerC0| + 1))
  set βbar : ℝ := max (max (max βreg βres) (max βfilt βraw))
    (max (max (max β_T3p βcut0) (max βinit0 βpin))
      (max (max βfa βcf) (max (max βng β_Xi) (max βA_K (Real.exp 25)))))
  have hβbar_m : Φ.β₁ ≤ βbar :=
    hβreg_m.trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  refine ⟨flatEll C.R, flatEll_isHotFlattening C.hR_pos,
    Nδ, Nn, Ngi, Ncut₀, CG, CPr, CD₀, 1, 4, βbar, one_pos, le_rfl, hβbar_m, ?_⟩
  intro β₀ K₀ hβ₀ α hβ₀_bar hKlo hKhi hα F T τmax y s₀ s₁ s_ext F₀ T₀
    hctx hs01 hs1e hyβ₀ hyK₀ hyτ₀ hyh₀ htraj hTI
  have hsub : Icc s₀ s₁ ⊆ Icc s₀ s_ext := Icc_subset_Icc le_rfl hs1e
  -- Threshold unpack
  have hb_reg : βreg ≤ β₀ := (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans hβ₀_bar
  have hb_res : βres ≤ β₀ := (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans hβ₀_bar
  have hb_filt : βfilt ≤ β₀ := (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans hβ₀_bar
  have hb_raw : βraw ≤ β₀ := (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans hβ₀_bar
  have hb_T3p : β_T3p ≤ β₀ := (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))).trans hβ₀_bar
  have hb_cut0 : βcut0 ≤ β₀ := (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))).trans hβ₀_bar
  have hb_init0 : βinit0 ≤ β₀ := (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))).trans hβ₀_bar
  have hb_pin : βpin ≤ β₀ := (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))).trans hβ₀_bar
  have hb_fa : βfa ≤ β₀ := (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))).trans hβ₀_bar
  have hb_cf : βcf ≤ β₀ := (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))).trans hβ₀_bar
  have hb_ng : βng ≤ β₀ := (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))).trans hβ₀_bar
  have hb_Xi : β_Xi ≤ β₀ := (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))).trans hβ₀_bar
  have hb_AK : βA_K ≤ β₀ := (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))).trans hβ₀_bar
  have hb_e25 : Real.exp 25 ≤ β₀ := (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))).trans hβ₀_bar
  have hβ₀_gt2 : 2 ≤ β₀ := by linarith only [Real.add_one_le_exp (25 : ℝ), hb_e25]
  -- Monotonicity `β₀ ≤ y.β s` on `Icc s₀ s₁`
  have hβ_mono : ∀ s ∈ Icc s₀ s₁, β₀ ≤ y.β s := by
    rw [← hyβ₀]
    rcases hs01.eq_or_lt with rfl | hlt
    · intro s hs; rw [le_antisymm hs.2 hs.1]
    · exact DynCold.beta_mono (chartCtx_toDynCold_sub hctx hlt hs1e)
        (by rw [hyβ₀]; linarith only [hβ₀_gt2]) (fun s hs => (hTI.1 s hs).2.2.1)
  -- Unpack `regional_barriers_of_adm` (Clauses (0)–(4) + `(R3)` cold `dilOp`)
  obtain ⟨⟨hAdmF, hAdmT, hFcap, hT0cap⟩, hN15, hUpper, hWide,
      ⟨hInitCold, hInitStrip, hInitHot⟩, hR3_cold⟩ :=
    hReg β₀ K₀ hβ₀ α hb_reg hKlo hKhi hα F T τmax y s₀ s₁ s_ext
      hctx hs01 hs1e hyβ₀ hyK₀ hyτ₀ hyh₀ hTI
  have hF0_c1 : ContDiff ℝ 1 F₀ := hAdmF.smooth.of_le (by simp)
  have hT0_c1 : ContDiff ℝ 1 T₀ := hAdmT.smooth.of_le (by simp)
  -- Helper bounds at any `s ∈ Icc s₀ s₁`
  have hCF_s : ∀ s ∈ Icc s₀ s₁, ColdFacts canonK canonK' ν 7 (y.β s) := fun s hs =>
    hcf (y.β s) (hb_cf.trans (hβ_mono s hs)) ν hνI
  have hh_le_18 : ∀ s ∈ Icc s₀ s₁, |y.h s| ≤ 1 / 8 := fun s hs => by
    have hFc := hCF_s s hs
    have ha50 : 50000 ≤ (y.state s).a ν := hFc.ha
    have h1 := hng_sm (y.β s) (hb_ng.trans (hβ_mono s hs)) ((y.state s).a ν) (by linarith only [ha50]) hFc.halog
    simp only [pow_zero, mul_one] at h1
    have heq : Ng.eval ((y.state s).a ν) * M₀.eval ((y.state s).a ν) * (y.β s) ^ (-(pExp ρ - 1)) =
        Ng.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := by
      unfold deltaScale; rw [show -(pExp ρ - 1) = 1 - pExp ρ by ring]; ring
    rw [heq] at h1
    have hH := (hTI.1 s hs).2.2.2.2
    linarith only [hH, h1, abs_nonneg (y.state s).b, abs_nonneg (y.cVelOn ν (Icc s₀ s_ext) s)]
  have hXi_ge2 : ∀ s ∈ Icc s₀ s₁, 2 ≤ (y.state s).Xi ρ C.R := fun s hs => by
    have hFc := hCF_s s hs
    have ha50 : 50000 ≤ (y.state s).a ν := hFc.ha
    have ha1 : 1 ≤ (y.state s).a ν := by linarith only [ha50]
    have hβ0 : 0 < y.β s := by linarith only [hβ₀_gt2, hβ_mono s hs]
    have hK0 := hctx.K_pos s (hsub hs)
    have hB_lo : cB * (y.β s) ^ pExp ρ ≤ (y.state s).B ρ := by
      dsimp only [cB]; show (1 / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ * (y.β s) ^ pExp ρ ≤ chartB ρ (y.β s) (y.K s)
      unfold chartB; rw [← Real.mul_rpow (by positivity) hβ0.le]
      apply Real.rpow_le_rpow (by positivity) _ hp0.le
      rw [one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_left hβ0.le (mul_pos hρ0 hK0) (mul_le_mul_of_nonneg_left (hTI.1 s hs).2.1 hρ0.le)
    have hlog25 : 25 ≤ Real.log (y.β s) := by
      have hl := Real.log_le_log (Real.exp_pos 25) (hb_e25.trans (hβ_mono s hs)); rwa [Real.log_exp] at hl
    have hll : Real.log (Real.log (y.β s)) ≤ Real.log (y.β s) := by
      linarith only [Real.log_le_sub_one_of_pos (by linarith only [hlog25] : 0 < Real.log (y.β s))]
    have hloga : Real.log (y.β s) ≤ (y.state s).a ν := hFc.hloga
    have hW4 : calW (y.β s) ≤ 4 * (y.state s).a ν := by unfold calW; linarith only [hll, hloga]
    have h := hXi_ev (y.β s) (hb_Xi.trans (hβ_mono s hs)) ((y.state s).a ν) (by linarith only [ha1]) hFc.halog
    rw [pow_one, div_mul_eq_mul_div, div_le_iff₀ hcB0] at h
    have h1 : 4 * (y.state s).a ν + 2 + 2 * |Real.log (C.R / 2)| ≤
        (6 + 2 * |Real.log (C.R / 2)|) * (y.state s).a ν := by
      nlinarith only [ha1, abs_nonneg (Real.log (C.R / 2))]
    have h2 : (calW (y.β s) - (y.state s).B ρ) / 2 + y.h s ≤ Real.log (C.R / 2) := by
      linarith only [h, h1, hW4, hB_lo, (abs_le.mp (hh_le_18 s hs)).2, neg_abs_le (Real.log (C.R / 2))]
    have hlam_le : (y.state s).lam ρ ≤ C.R / 2 := by
      have he := Real.exp_le_exp.mpr h2; rwa [Real.exp_log (div_pos C.hR_pos two_pos)] at he
    show 2 ≤ C.R / (y.state s).lam ρ
    rw [le_div_iff₀ (show 0 < (y.state s).lam ρ from Real.exp_pos _)]; linarith only [hlam_le]
  have hxc_nonneg : ∀ s ∈ Icc s₀ s₁, 0 ≤ cutPoint (-C.K) ((y.state s).P ν) := fun s hs => by
    have hFc := hCF_s s hs
    set a_s := (y.state s).a ν
    set P_s := (y.state s).P ν
    have ha50 : 50000 ≤ a_s := hFc.ha
    have ha1 : 1 ≤ a_s := by linarith only [ha50]
    have ha0 : 0 ≤ a_s := by linarith only [ha1]
    have hP8 : (10 : ℝ) ^ 8 ≤ P_s := hFc.hPb
    have hP0 : 0 < P_s := by linarith only [hP8]
    have hloga : Real.log (y.β s) ≤ a_s := hFc.hloga
    have hlogP : Real.log P_s ≤ a_s := hFc.hlogP
    have hP3 : a_s ^ 3 / 48 ≤ P_s := by
      have h1 : a_s ^ 4 / 384 ≤ P_s := Pstar_ge_pow4 ha1
      have h2 : a_s ^ 3 / 48 ≤ a_s ^ 4 / 384 := by nlinarith only [ha50, pow_nonneg ha0 3]
      linarith only [h1, h2]
    have hCK_pos : 0 < C.K := by linarith only [C.hKf, C.hK_ge_Kf]
    have hAK_le : 192 * (C.K + |innerC0| + 1) ≤ a_s := by
      have hl := Real.log_le_log (Real.exp_pos _) (hb_AK.trans (hβ_mono s hs))
      rw [Real.log_exp] at hl; exact hl.trans hloga
    have hkpK : 4 * (C.K * Real.log P_s + |innerC0|) ≤ P_s :=
      VIIC.kp_small_of_a3 ha50 hCK_pos.le hAK_le (by linarith only [hlogP, ha1]) hP3
    unfold cutPoint
    have h1 : (C.K * Real.log P_s + innerC0) / P_s ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hP0 (by norm_num)]; linarith only [hkpK, le_abs_self innerC0]
    have e : 1 + (-C.K * Real.log P_s - innerC0) / P_s = 1 - (C.K * Real.log P_s + innerC0) / P_s := by ring
    linarith only [h1, e]
  -- Helper: `(T9)` cold on `[0, cutPoint (-C.K) P]` from `hR3_cold` + `dilOp_cut_eq_raw_of_lt_Xi`
  have hT9_cold : ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (cutPoint (-C.K) ((y.state s).P ν)),
      let ys := y.state s; let a := ys.a ν; let P := ys.P ν
      let Δ := deltaScale M₀ ρ a (y.β s)
      |dilOp (ys.cutVu ν ρ χ F) x| ≤ CG.eval a * ys.mu ν * P * Δ / gwNu a ν x ∧
      |dilOp (ys.cutVv ν ρ χ T) x| ≤ CG.eval a * Δ * (1 + x ^ 2 / gw a x) := by
    intro s hs x hx
    have hFc := hCF_s s hs
    have ha50 : 50000 ≤ (y.state s).a ν := hFc.ha
    have ha0 : 0 ≤ (y.state s).a ν := by linarith only [ha50]
    have hP8 : (10 : ℝ) ^ 8 ≤ (y.state s).P ν := hFc.hPb
    have hP1 : 1 ≤ (y.state s).P ν := by linarith only [hP8]
    have hP0 : 0 < (y.state s).P ν := by linarith only [hP1]
    have hβ0 : 0 < y.β s := by linarith only [hβ₀_gt2, hβ_mono s hs]
    have hΔ0 : 0 ≤ deltaScale M₀ ρ ((y.state s).a ν) (y.β s) :=
      mul_nonneg (M₀.eval_nonneg ha0) (Real.rpow_nonneg hβ0.le _)
    have hKc_lt_K : C.Kc < C.K := by linarith only [C.hM_gt_Kc, C.hK_ge_M, C.hM_pos, abs_nonneg innerC0]
    have hK_le_Kc : cutPoint (-C.K) ((y.state s).P ν) ≤ cutPoint (-C.Kc) ((y.state s).P ν) :=
      cutPoint_mono hP1 (by linarith only [hKc_lt_K])
    have hxKc : x ∈ Icc 0 (cutPoint (-C.Kc) ((y.state s).P ν)) := ⟨hx.1, hx.2.trans hK_le_Kc⟩
    have hx_lt_Xi : |x| < (y.state s).Xi ρ C.R := by
      rw [abs_of_nonneg hx.1]
      have hlogP_pos : 0 < Real.log ((y.state s).P ν) := Real.log_pos (by linarith only [hP8])
      have hKc_lt1 : cutPoint (-C.Kc) ((y.state s).P ν) < 1 := by
        unfold cutPoint
        have hnum : 0 < C.Kc * Real.log ((y.state s).P ν) + innerC0 := by
          have : 1 ≤ Real.log ((y.state s).P ν) := by
            have he : Real.exp 1 ≤ (y.state s).P ν := by linarith [Real.exp_one_lt_d9, hP8]
            have hl := Real.log_le_log (Real.exp_pos 1) he; rwa [Real.log_exp] at hl
          nlinarith only [hKc, this, innerC0_bounds.1]
        have hdiv : 0 < (C.Kc * Real.log ((y.state s).P ν) + innerC0) / (y.state s).P ν := div_pos hnum hP0
        have e : 1 + (-C.Kc * Real.log ((y.state s).P ν) - innerC0) / (y.state s).P ν =
            1 - (C.Kc * Real.log ((y.state s).P ν) + innerC0) / (y.state s).P ν := by ring
        linarith only [hdiv, e]
      linarith only [hxKc.2, hKc_lt1, hXi_ge2 s hs]
    obtain ⟨heU, heV⟩ := Dyn.V.dilOp_cut_eq_raw_of_lt_Xi hχ hx_lt_Xi
    dsimp only; rw [heU, heV]
    obtain ⟨h1, h2⟩ := hR3_cold s hs x hxKc
    have hCG_ge : CG_cold.eval ((y.state s).a ν) ≤ CG.eval ((y.state s).a ν) :=
      (PosPoly.eval_le_maxPoly_left CG_cold Nraw ha0).trans (PosPoly.eval_le_maxPoly_left _ CG₀ ha0)
    have hμ0 : 0 ≤ (y.state s).mu ν := hFc.hmu.le
    exact ⟨h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCG_ge hμ0) hP0.le) hΔ0) (Real.exp_pos _).le),
      h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCG_ge hΔ0)
        (add_nonneg zero_le_one (div_nonneg (sq_nonneg x) (Real.exp_pos _).le)))⟩
  -- Helper: `(T3^+)` at every `s ∈ Icc s₀ s₁` from `hT3p`
  have hT3p_all : ∀ s ∈ Icc s₀ s₁, ∀ hβ : Φ.β₁ ≤ y.β s,
      ∀ x ≥ cutPoint C.Kin ((y.state s).P ν),
        ((y.state s).P ν) ^ C.H * (1 + x) ^ (-C.Jsp) *
          (|(y.state s).filtWu Φ.PF ρ χ F T hβ x| + |(y.state s).remRu Φ.PF ρ χ F T hβ x|) ≤
          CPr.eval ((y.state s).a ν) * (y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := by
    intro s hs hβ x hx
    have hG := hTI.1 s hs
    obtain ⟨_, hG0, hQ_le⟩ := hTI.2 s hs hβ
    have hb_le : |(y.state s).b| ≤ Ng.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := by
      linarith only [hG.2.2.2.2, abs_nonneg (y.h s), abs_nonneg (y.cVelOn ν (Icc s₀ s_ext) s)]
    have h1 := hT3p F T (y.state s) hβ (hb_T3p.trans (hβ_mono s hs)) (hh_le_18 s hs) hG.1 hG.2.1
      hG0 hb_le hQ_le (fun z hz => ⟨((hN15 s hs).2.2.1 z hz).1, ((hN15 s hs).2.2.1 z hz).2.1,
        ((hN15 s hs).2.2.1 z hz).2.2.1⟩) x hx
    have ha50 : 50000 ≤ (y.state s).a ν := (hCF_s s hs).ha
    have ha0 : 0 ≤ (y.state s).a ν := by linarith only [ha50]
    have hP8 : (10 : ℝ) ^ 8 ≤ (y.state s).P ν := (hCF_s s hs).hPb
    have hP0 : 0 < (y.state s).P ν := by linarith only [hP8]
    have hβ0 : 0 < y.β s := by linarith only [hβ₀_gt2, hβ_mono s hs]
    have hΔ0 : 0 ≤ deltaScale M₀ ρ ((y.state s).a ν) (y.β s) :=
      mul_nonneg (M₀.eval_nonneg ha0) (Real.rpow_nonneg hβ0.le _)
    have hle : N_T3p.eval ((y.state s).a ν) ≤ CPr.eval ((y.state s).a ν) := by
      dsimp only [CPr]; simp only [PosPoly.eval_add, PosPoly.eval_smulPos]
      have := Nfilt.eval_nonneg ha0; have := CPr₀.eval_nonneg ha0
      have := Ng.eval_nonneg ha0; have := Npin.eval_nonneg ha0
      linarith only [‹0 ≤ Nfilt.eval _›, ‹0 ≤ CPr₀.eval _›, ‹0 ≤ Ng.eval _›, ‹0 ≤ Npin.eval _›]
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hP0.le) hΔ0)
  -- Helper: `|k| * (|refFaU| + |refFaV|) ≤ 60 (Ng + Npin) P Δ (1 + x)^2` at every `s ∈ Icc s₀ s₁`
  have hkFa_all : ∀ s ∈ Icc s₀ s₁, ∀ hβ : Φ.β₁ ≤ y.β s, ∀ x ≥ 0,
      |y.k s| * (|refFaU ν (y.β s) x| + |refFaV ν (y.β s) x|) ≤
        60 * (Ng.eval ((y.state s).a ν) + Npin.eval ((y.state s).a ν)) *
          (y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) * (1 + x) ^ 2 := by
    intro s hs hβ x hx0
    have hFc := hCF_s s hs
    have ha50 : 50000 ≤ (y.state s).a ν := hFc.ha
    have ha0 : 0 ≤ (y.state s).a ν := by linarith only [ha50]
    have hP8 : (10 : ℝ) ^ 8 ≤ (y.state s).P ν := hFc.hPb
    have hP0 : 0 < (y.state s).P ν := by linarith only [hP8]
    have hβ0 : 0 < y.β s := by linarith only [hβ₀_gt2, hβ_mono s hs]
    have hΔ0 : 0 ≤ deltaScale M₀ ρ ((y.state s).a ν) (y.β s) :=
      mul_nonneg (M₀.eval_nonneg ha0) (Real.rpow_nonneg hβ0.le _)
    have hG := hTI.1 s hs
    obtain ⟨_, hG0, hQ_le⟩ := hTI.2 s hs hβ
    have hb_le : |(y.state s).b| ≤ Ng.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := by
      linarith only [hG.2.2.2.2, abs_nonneg (y.h s), abs_nonneg (y.cVelOn ν (Icc s₀ s_ext) s)]
    have hcw := (hPin_bd (y.β s) hβ (hb_pin.trans (hβ_mono s hs)) .weak (by simp [centralModes])).1
    have hca := (hPin_bd (y.β s) hβ (hb_pin.trans (hβ_mono s hs)) .amp (by simp [centralModes])).1
    have hk_bd : |y.k s| ≤ (Ng.eval ((y.state s).a ν) + Npin.eval ((y.state s).a ν)) *
        deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := by
      have hk1 : |y.k s| ≤ |(y.state s).b| +
          |(Φ.PF.five (y.β s) hβ).pinCoeff .weak| * |(y.state s).modeQ Φ.PF ρ χ F T hβ .weak| +
          |(Φ.PF.five (y.β s) hβ).pinCoeff .amp| * |(y.state s).modeQ Φ.PF ρ χ F T hβ .amp| :=
        abs_k_le_of_gaugeG_zero Φ.PF hG0
      have hcq : |(Φ.PF.five (y.β s) hβ).pinCoeff .weak| * |(y.state s).modeQ Φ.PF ρ χ F T hβ .weak| +
          |(Φ.PF.five (y.β s) hβ).pinCoeff .amp| * |(y.state s).modeQ Φ.PF ρ χ F T hβ .amp| ≤
          Npin.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := by
        calc |(Φ.PF.five (y.β s) hβ).pinCoeff .weak| * |(y.state s).modeQ Φ.PF ρ χ F T hβ .weak| +
              |(Φ.PF.five (y.β s) hβ).pinCoeff .amp| * |(y.state s).modeQ Φ.PF ρ χ F T hβ .amp|
            ≤ (Npin.eval ((y.state s).a ν) / (y.state s).P ν) * |(y.state s).modeQ Φ.PF ρ χ F T hβ .weak| +
              (Npin.eval ((y.state s).a ν) / (y.state s).P ν) * |(y.state s).modeQ Φ.PF ρ χ F T hβ .amp| :=
              add_le_add (mul_le_mul_of_nonneg_right hcw (abs_nonneg _))
                (mul_le_mul_of_nonneg_right hca (abs_nonneg _))
          _ = (Npin.eval ((y.state s).a ν) / (y.state s).P ν) *
                (|(y.state s).modeQ Φ.PF ρ χ F T hβ .weak| + |(y.state s).modeQ Φ.PF ρ χ F T hβ .amp|) := by ring
          _ ≤ (Npin.eval ((y.state s).a ν) / (y.state s).P ν) *
                ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) :=
              mul_le_mul_of_nonneg_left hQ_le (div_nonneg (Npin.eval_nonneg ha0) hP0.le)
          _ = Npin.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := by field_simp [hP0.ne']
      linarith only [hk1, hb_le, hcq]
    have hfa := hFa_poly (y.β s) (hb_fa.trans (hβ_mono s hs)) x hx0
    have h1x2 : 1 + x ≤ (1 + x) ^ 2 := by nlinarith only [hx0]
    have hfa2 : |refFaU ν (y.β s) x| + |refFaV ν (y.β s) x| ≤ 60 * (y.state s).P ν * (1 + x) ^ 2 :=
      hfa.trans (mul_le_mul_of_nonneg_left h1x2 (mul_nonneg (by norm_num) hP0.le))
    calc |y.k s| * (|refFaU ν (y.β s) x| + |refFaV ν (y.β s) x|)
        ≤ ((Ng.eval ((y.state s).a ν) + Npin.eval ((y.state s).a ν)) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) *
            (60 * (y.state s).P ν * (1 + x) ^ 2) :=
          mul_le_mul hk_bd hfa2 (add_nonneg (abs_nonneg _) (abs_nonneg _))
            (mul_nonneg (add_nonneg (Ng.eval_nonneg ha0) (Npin.eval_nonneg ha0)) hΔ0)
      _ = 60 * (Ng.eval ((y.state s).a ν) + Npin.eval ((y.state s).a ν)) *
            (y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) * (1 + x) ^ 2 := by ring
  -- Assemble all 6 clauses of `ClosureInputs_final'`
  refine ⟨hN15, hUpper, hWide, hInitCold, hInitStrip, hInitHot, ?_, ?_⟩
  · -- Clause (5): `(T3)` for `R`, `(T3^+)`, `(T9)` cold & hot
    rcases hs01.eq_or_lt with h01 | hlt
    · -- Degenerate `s₀ = s₁`
      intro s hs hβ
      have hse : s = s₀ := le_antisymm (hs.2.trans h01.ge) hs.1
      subst s
      have hs0 : s₀ ∈ Icc s₀ s₁ := left_mem_Icc.mpr hs01
      obtain ⟨_, hG0, hQ_le⟩ := hTI.2 s₀ hs0 hβ
      obtain ⟨_, _, hW0, hDV0⟩ := hInit0 β₀ K₀ hβ₀ α hb_init0 hKlo hKhi hα F T τmax y s₀ s_ext
        hctx hyβ₀ hyK₀ hyτ₀ hyh₀ hβ hG0 hQ_le
      have ha50 : 50000 ≤ (y.state s₀).a ν := (hCF_s s₀ hs0).ha
      have ha0 : 0 ≤ (y.state s₀).a ν := by linarith only [ha50]
      have hP8 : (10 : ℝ) ^ 8 ≤ (y.state s₀).P ν := (hCF_s s₀ hs0).hPb
      have hP0 : 0 < (y.state s₀).P ν := by linarith only [hP8]
      have hβ0 : 0 < y.β s₀ := by linarith only [hβ₀_gt2, hβ_mono s₀ hs0]
      have hΔ0 : 0 ≤ deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀) :=
        mul_nonneg (M₀.eval_nonneg ha0) (Real.rpow_nonneg hβ0.le _)
      refine ⟨fun x hx0 => ?_, hT3p_all s₀ hs0 hβ, hT9_cold s₀ hs0, fun x hx => ?_⟩
      · have hR : (y.state s₀).remRu Φ.PF ρ χ F T hβ x =
            (y.state s₀).filtWu Φ.PF ρ χ F T hβ x + y.k s₀ * refFaU ν (y.β s₀) x ∧
          (y.state s₀).remRv Φ.PF ρ χ F T hβ x =
            (y.state s₀).filtWv Φ.PF ρ χ F T hβ x + y.k s₀ * refFaV ν (y.β s₀) x :=
          remR_eq_filtW_add Φ.PF (ρ := ρ) (χ := χ) (F := F) (T := T) (ys := y.state s₀) (hβ := hβ) x
        have htri : |(y.state s₀).remRu Φ.PF ρ χ F T hβ x| + |(y.state s₀).remRv Φ.PF ρ χ F T hβ x| ≤
            (|(y.state s₀).filtWu Φ.PF ρ χ F T hβ x| + |(y.state s₀).filtWv Φ.PF ρ χ F T hβ x|) +
            |y.k s₀| * (|refFaU ν (y.β s₀) x| + |refFaV ν (y.β s₀) x|) := by
          rw [hR.1, hR.2]
          have a1 := abs_add_le ((y.state s₀).filtWu Φ.PF ρ χ F T hβ x) (y.k s₀ * refFaU ν (y.β s₀) x)
          have a2 := abs_add_le ((y.state s₀).filtWv Φ.PF ρ χ F T hβ x) (y.k s₀ * refFaV ν (y.β s₀) x)
          rw [abs_mul] at a1 a2; linarith only [a1, a2]
        have hCPr_ge : CPr₀.eval ((y.state s₀).a ν) +
            60 * (Ng.eval ((y.state s₀).a ν) + Npin.eval ((y.state s₀).a ν)) ≤ CPr.eval ((y.state s₀).a ν) := by
          dsimp only [CPr]; simp only [PosPoly.eval_add, PosPoly.eval_smulPos]
          linarith only [Nfilt.eval_nonneg ha0, N_T3p.eval_nonneg ha0]
        have hfac := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCPr_ge hP0.le) hΔ0) (sq_nonneg (1 + x))
        linarith only [htri, hW0 x hx0, hkFa_all s₀ hs0 hβ x hx0, hfac]
      · have hx0 : 0 ≤ x := (hxc_nonneg s₀ hs0).trans hx
        have hCG_ge : CG₀.eval ((y.state s₀).a ν) ≤ CG.eval ((y.state s₀).a ν) :=
          PosPoly.eval_le_maxPoly_right _ CG₀ ha0
        exact (hDV0 x hx0).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCG_ge hP0.le) hΔ0) (by positivity))
    · -- Nondegenerate `s₀ < s₁`: chain `hottempv5:reserve`, `filteredprepv6:theorem`, `rawprepv5:theorem`
      have hctx_sub := chartCtx_restrict hctx hlt hs1e
      have hH1_sub := (chartGaugeH1On_restrict hctx.contDiff_h hlt hs1e hTI.1).1
      have hF_le_Cbd : ∀ s ∈ Icc s₀ s₁, ∀ X : ℝ, F (y.τ s) X ≤ Cbd :=
        fun s hs X => (hFcap (y.τ s) (hctx.τ_mem s (hsub hs)) X).2
      have hFuel_scaled : ∀ s ∈ Icc s₀ s₁, ∀ X : ℝ, (y.state s).q * ν * F (y.τ s) X ≤ CF * y.β s :=
        fun s hs X => by
          have hτm := hctx.τ_mem s (hsub hs)
          have hFnn := hctx.nonneg_F (y.τ s) hτm X
          have hβ1 := hctx.β_gt_one s (hsub hs)
          unfold ChartState.q; dsimp only [ChartTraj.state]
          exact scaled_fuel_cap_C hν0 C.hKminus_pos (by linarith only [hβ1])
            (hTI.1 s hs).1 hFnn (hF_le_Cbd s hs X)
      have hRes_out := hRes_main (flatEll C.R) F₀ T₀ F T τmax y s₀ s₁
        (flatEll_isHotFlattening C.hR_pos) hctx_sub (by rw [hyβ₀]; exact hb_res) hH1_sub hF_le_Cbd
        (fun s hs => ⟨fun x hx => ((hN15 s hs).1.2 x hx).1,
          fun x hx => by
            have h1 : |(y.state s).rawZu ν ρ F x| + |(y.state s).rawZv ν ρ T x| ≤
                Nn.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) :=
              ((hN15 s hs).2.1 x hx).1
            linarith only [h1, abs_nonneg ((y.state s).rawZu ν ρ F x)],
          hUpper s hs⟩)
      have hH2 : RegionalHypH2 ν ρ C χ M₀ Nδ Nn 1 4 Ccap F T y s₀ s₁ := by
        intro s hs
        have hτm := hctx.τ_mem s (hsub hs)
        have hTh_nn : 0 ≤ (y.state s).Theta ρ := by
          unfold ChartState.Theta; dsimp only [ChartTraj.state]
          exact Real.rpow_nonneg (div_nonneg (by linarith only [hctx.β_gt_one s (hsub hs)])
            (mul_nonneg hρ0.le (hctx.K_pos s (hsub hs)).le)) _
        exact ⟨hN15 s hs, fun X => ⟨((hRes_out s hs).1 X).1,
            ((hRes_out s hs).1 X).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hTh_nn)⟩,
          fun X => hctx.nonneg_F (y.τ s) hτm X⟩
      have hWide_filt : ∀ s ∈ Icc s₀ s₁,
          let ys := y.state s; let a := ys.a ν; let P := ys.P ν; let B := ys.B ρ
          let Δ := deltaScale M₀ ρ a (y.β s); let δ := Nδ.eval a * Δ; let bh := cutPoint C.Kh P
          (∀ x ∈ stripSet P C.M, |ys.rawZu ν ρ F x| + |ys.rawZv ν ρ T x| ≤ Nn.eval a * Δ) ∧
          (∀ x ∈ Icc bh (4 * ys.Xi ρ C.R),
            let E0 := profEvalE ν (y.β s) x * Real.exp (lawQB ρ B (ys.yh ν x))
            ys.fullFuel ν ρ F x ≤ 1 * a * δ ^ 2 * P ^ (-C.Jf) * E0⁻¹ * √(bh / x) ∧
            -(Nn.eval a * δ * √(x / bh)) ≤ ys.rawZv ν ρ T x ∧
            ys.rawZv ν ρ T x ≤ 2 * δ) ∧
          (∀ X : ℝ, ys.q * ν * F (y.τ s) X ≤ CF * y.β s) := fun s hs => by
        refine ⟨(hWide s hs).1, fun x hx => ?_, hFuel_scaled s hs⟩
        obtain ⟨_, h2, h3, h4⟩ := (hWide s hs).2 x hx
        have ha50 : 50000 ≤ (y.state s).a ν := (hCF_s s hs).ha
        have ha0 : 0 ≤ (y.state s).a ν := by linarith only [ha50]
        have hβ0 : 0 < y.β s := by linarith only [hβ₀_gt2, hβ_mono s hs]
        have hδ0 : 0 ≤ Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) :=
          mul_nonneg (Nδ.eval_nonneg ha0) (mul_nonneg (M₀.eval_nonneg ha0) (Real.rpow_nonneg hβ0.le _))
        exact ⟨h2, h3, h4.trans (by nlinarith only [hδ0, Real.sqrt_nonneg (cutPoint C.Kh ((y.state s).P ν) / x)])⟩
      have hFilt_out := hFilt_main F₀ T₀ F T τmax y s₀ s₁ hctx_sub hF0_c1 hT0_c1
        (by rw [hyβ₀]; exact hb_filt) (fun s hs => htraj.1.2.1 s (hsub hs)) hH1_sub hH2
        hWide_filt hInitCold hInitStrip hInitHot
      have hRaw_out := hRaw_main F₀ T₀ F T τmax y s₀ s₁ hctx_sub hF0_c1 hT0_c1
        (by rw [hyβ₀]; exact hb_raw) hH1_sub hH2 hWide_filt hInitCold hInitStrip hInitHot
      intro s hs hβ
      have ha50 : 50000 ≤ (y.state s).a ν := (hCF_s s hs).ha
      have ha0 : 0 ≤ (y.state s).a ν := by linarith only [ha50]
      have hP8 : (10 : ℝ) ^ 8 ≤ (y.state s).P ν := (hCF_s s hs).hPb
      have hP0 : 0 < (y.state s).P ν := by linarith only [hP8]
      have hβ0 : 0 < y.β s := by linarith only [hβ₀_gt2, hβ_mono s hs]
      have hΔ0 : 0 < deltaScale M₀ ρ ((y.state s).a ν) (y.β s) :=
        mul_pos (M₀.eval_pos ha0) (Real.rpow_pos_of_pos hβ0 _)
      obtain ⟨_, hG0, hQ_le⟩ := hTI.2 s hs hβ
      have hW_s := (hFilt_out s hs hβ).2.2.2.2.1
      have hRaw_s := (hRaw_out s hs).2.2.2.2.2.1
      refine ⟨fun x hx0 => ?_, hT3p_all s hs hβ, hT9_cold s hs, fun x hx => ?_⟩
      · have hW_le : |(y.state s).filtWu Φ.PF ρ χ F T hβ x| + |(y.state s).filtWv Φ.PF ρ χ F T hβ x| ≤
            2 * Nfilt.eval ((y.state s).a ν) * (y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) * (1 + x) ^ 2 := by
          have h1 := hW_s x hx0
          rw [hG0, abs_zero, mul_zero, add_zero] at h1
          have h2 : (y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) +
              (|(y.state s).modeQ Φ.PF ρ χ F T hβ .weak| + |(y.state s).modeQ Φ.PF ρ χ F T hβ .amp|) ≤
              2 * ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) := by linarith only [hQ_le]
          calc |(y.state s).filtWu Φ.PF ρ χ F T hβ x| + |(y.state s).filtWv Φ.PF ρ χ F T hβ x|
              ≤ Nfilt.eval ((y.state s).a ν) *
                  ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) +
                    (|(y.state s).modeQ Φ.PF ρ χ F T hβ .weak| + |(y.state s).modeQ Φ.PF ρ χ F T hβ .amp|)) *
                  (1 + x) ^ 2 := h1
            _ ≤ Nfilt.eval ((y.state s).a ν) *
                  (2 * ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))) * (1 + x) ^ 2 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (Nfilt.eval_nonneg ha0)) (sq_nonneg _)
            _ = 2 * Nfilt.eval ((y.state s).a ν) * (y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) * (1 + x) ^ 2 := by ring
        have hR : (y.state s).remRu Φ.PF ρ χ F T hβ x =
            (y.state s).filtWu Φ.PF ρ χ F T hβ x + y.k s * refFaU ν (y.β s) x ∧
          (y.state s).remRv Φ.PF ρ χ F T hβ x =
            (y.state s).filtWv Φ.PF ρ χ F T hβ x + y.k s * refFaV ν (y.β s) x :=
          remR_eq_filtW_add Φ.PF (ρ := ρ) (χ := χ) (F := F) (T := T) (ys := y.state s) (hβ := hβ) x
        have htri : |(y.state s).remRu Φ.PF ρ χ F T hβ x| + |(y.state s).remRv Φ.PF ρ χ F T hβ x| ≤
            (|(y.state s).filtWu Φ.PF ρ χ F T hβ x| + |(y.state s).filtWv Φ.PF ρ χ F T hβ x|) +
            |y.k s| * (|refFaU ν (y.β s) x| + |refFaV ν (y.β s) x|) := by
          rw [hR.1, hR.2]
          have a1 := abs_add_le ((y.state s).filtWu Φ.PF ρ χ F T hβ x) (y.k s * refFaU ν (y.β s) x)
          have a2 := abs_add_le ((y.state s).filtWv Φ.PF ρ χ F T hβ x) (y.k s * refFaV ν (y.β s) x)
          rw [abs_mul] at a1 a2; linarith only [a1, a2]
        have hCPr_ge : 2 * Nfilt.eval ((y.state s).a ν) +
            60 * (Ng.eval ((y.state s).a ν) + Npin.eval ((y.state s).a ν)) ≤ CPr.eval ((y.state s).a ν) := by
          dsimp only [CPr]; simp only [PosPoly.eval_add, PosPoly.eval_smulPos]
          linarith only [CPr₀.eval_nonneg ha0, N_T3p.eval_nonneg ha0]
        have hfac := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCPr_ge hP0.le) hΔ0.le) (sq_nonneg (1 + x))
        linarith only [htri, hW_le, hkFa_all s hs hβ x hx0, hfac]
      · have hx0 : 0 ≤ x := (hxc_nonneg s hs).trans hx
        have h1 := hRaw_s x hx0
        have hPΔ0 : 0 < (y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := mul_pos hP0 hΔ0
        rw [abs_div, abs_div, abs_of_pos hPΔ0, ← add_div, div_le_iff₀ hPΔ0] at h1
        have hCG_ge : Nraw.eval ((y.state s).a ν) ≤ CG.eval ((y.state s).a ν) :=
          (PosPoly.eval_le_maxPoly_right CG_cold Nraw ha0).trans (PosPoly.eval_le_maxPoly_left _ CG₀ ha0)
        calc |dilOp ((y.state s).cutVu ν ρ χ F) x| + |dilOp ((y.state s).cutVv ν ρ χ T) x|
            ≤ Nraw.eval ((y.state s).a ν) * (1 + x) ^ 4 * ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) := h1
          _ = Nraw.eval ((y.state s).a ν) * (y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) * (1 + x) ^ 4 := by ring
          _ ≤ CG.eval ((y.state s).a ν) * (y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) * (1 + x) ^ 4 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hCG_ge hP0.le) hΔ0.le) (by positivity)
  · -- Clause (6): Degenerate `s₀ = s₁`
    rintro rfl
    have hs0 : s₀ ∈ Icc s₀ s₀ := left_mem_Icc.mpr le_rfl
    have hCut_s0 := hCut0 F₀ T₀ F T τmax y s₀ s_ext hctx hF0_c1 hT0_c1
      (by rw [hyβ₀]; exact hb_cut0) hTI.1 (hWide s₀ hs0).2 hInitHot
    refine ⟨hCut_s0, fun hβ => ?_⟩
    obtain ⟨_, hG0, hQ_le⟩ := hTI.2 s₀ hs0 hβ
    obtain ⟨h1, h2, h3, _⟩ := hInit0 β₀ K₀ hβ₀ α hb_init0 hKlo hKhi hα F T τmax y s₀ s_ext
      hctx hyβ₀ hyK₀ hyτ₀ hyh₀ hβ hG0 hQ_le
    have ha50 : 50000 ≤ (y.state s₀).a ν := (hCF_s s₀ hs0).ha
    have ha0 : 0 ≤ (y.state s₀).a ν := by linarith only [ha50]
    have hP8 : (10 : ℝ) ^ 8 ≤ (y.state s₀).P ν := (hCF_s s₀ hs0).hPb
    have hP0 : 0 < (y.state s₀).P ν := by linarith only [hP8]
    have hβ0 : 0 < y.β s₀ := by linarith only [hβ₀_gt2, hβ_mono s₀ hs0]
    have hΔ0 : 0 ≤ deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀) :=
      mul_nonneg (M₀.eval_nonneg ha0) (Real.rpow_nonneg hβ0.le _)
    have hCPr_ge : CPr₀.eval ((y.state s₀).a ν) ≤ CPr.eval ((y.state s₀).a ν) := by
      dsimp only [CPr]; simp only [PosPoly.eval_add, PosPoly.eval_smulPos]
      have := Nfilt.eval_nonneg ha0; have := N_T3p.eval_nonneg ha0
      have := Ng.eval_nonneg ha0; have := Npin.eval_nonneg ha0
      linarith only [‹0 ≤ Nfilt.eval _›, ‹0 ≤ N_T3p.eval _›, ‹0 ≤ Ng.eval _›, ‹0 ≤ Npin.eval _›]
    exact ⟨h1, h2, fun x hx0 => (h3 x hx0).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCPr_ge hP0.le) hΔ0) (sq_nonneg _))⟩

/-- **Paper-cut-order C3 (`ClosureInputs_final'`)**: for fixed `Hmax ≥ 6`, produces `K_hot ≥ 20`
(depending only on `Φ` and `Hmax`) such that for every `C : CutsData` with `C.H ≤ Hmax`,
`21 ≤ C.Kc`, `200 * (C.Jf + 7) + 1 ≤ C.Kh`, `K_hot ≤ C.Kin`, `C.Kh + 200 * (C.Jf + 7) ≤ C.M`,
and Track F's `rc9_admissible_statement' Φ.PF ρ C χ`, `ClosureInputs_final' Φ.PF ρ C χ` holds. -/
theorem closureInputs_final_exists_Kin {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    {Hmax : ℝ} (hHmax : 6 ≤ Hmax) :
    ∃ K_hot : ℝ, 20 ≤ K_hot ∧
      ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
        C.H ≤ Hmax →
        21 ≤ C.Kc →
        200 * (C.Jf + 7) + 1 ≤ C.Kh →
        K_hot ≤ C.Kin →
        C.Kh + 200 * (C.Jf + 7) ≤ C.M →
        rc9_admissible_statement' Φ.PF ρ C χ →
        ClosureInputs_final' Φ.PF ρ C χ := by
  obtain ⟨K_hot, hK20, hHot⟩ := finalData_centralspacev4_hot Φ hHmax
  exact ⟨K_hot, hK20, fun ρ C χ hCH hKc hKh hKin hM hAdm =>
    closureInputs_final_of_hot Φ ρ C χ hKc hKh hM (hHot C hCH hKin) hAdm⟩

end ThermoBlowup.Dyn.Final.C
