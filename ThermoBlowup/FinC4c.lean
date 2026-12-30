/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track C (File 4c): Regional Bootstrap Assembly `(R1)–(R7)` & Clauses (1)–(4)

Chains all regional dynamic barriers `(R1)–(R7)` (`FinC3`, `FinC4a`, `FinC4b`, `FinC4c1`, `DynV3`)
for `Φ.PF` under `rc9_admissible_statement' Φ.PF ρ C χ` (Track F) and `TubeInputsTIOn`, producing:
- Clause (1): `NonlinearInputsN1_N5` on `[s₀, s₁]`,
- Clause (2): upper barrier `(R6)` at `flatEll C.R` for `hottempv5:reserve`,
- Clause (3): wider strip value bound `|rawZu| + |rawZv| ≤ Nn Δ` on `stripSet P C.M` and
  `4 Ξ` hot bounds (`0 ≤ fullFuel ≤ Fbar`, `-(Nn δ √(x/bh)) ≤ rawZv ≤ δ(2 - √(bh/x))`),
- Clause (4): initial cold, strip, and three S1 hot derivative bounds at `s₀`,
- `(R3)` cold dilation bounds `|dilOp rawZu| ≤ CG_cold μ P Δ / gwNu`,
  `|dilOp rawZv| ≤ CG_cold Δ (1 + x² / gw)` on `[0, cutPoint (-C.Kc) P]` (feeding `(T9)`),
- admissibility `IsAdmissibleDatum F₀ ∧ IsAdmissibleDatum T₀`, global fuel cap `0 ≤ F ≤ Cbd`,
  and initial temperature cap `T 0 X ≤ Cbd * Θ₀`.

Cut requirements (strict paper cut order):
- `21 ≤ C.Kc`
- `200 * (C.Jf + 7) + 1 ≤ C.Kh` (implies `20 * (C.Jf + 2 * pExp ρ + 4) + 7 ≤ C.Kh`)
- `C.Kh + 200 * (C.Jf + 7) ≤ C.M`
-/
import ThermoBlowup.FinC4b
import ThermoBlowup.FinC4c1

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ThermoBlowup.Dyn.Final.C

open ThermoBlowup
open ThermoBlowup.Dyn
open ThermoBlowup.Dyn.Final

/-- Scaled fuel cap `(β / K) * ν * Fval ≤ max (2 * ν * Cbd / Kminus) 1 * β` when `K ≥ Kminus / 2`. -/
private lemma scaled_fullFuel_le {ν Cbd Kminus β K Fval : ℝ}
    (hν : 0 < ν) (hKm : 0 < Kminus) (hβ : 0 < β)
    (hK : Kminus / 2 ≤ K) (hF0 : 0 ≤ Fval) (hF : Fval ≤ Cbd) :
    (β / K) * ν * Fval ≤ max (2 * ν * Cbd / Kminus) 1 * β := by
  have hK0 : 0 < K := by linarith only [hKm, hK]
  have hinv : K⁻¹ ≤ 2 / Kminus := by
    rw [le_div_iff₀ hKm]
    have h2 : K⁻¹ * Kminus ≤ K⁻¹ * (2 * K) :=
      mul_le_mul_of_nonneg_left (by linarith only [hK]) (inv_nonneg.mpr hK0.le)
    have h3 : K⁻¹ * (2 * K) = 2 := by field_simp [hK0.ne']
    linarith only [h2, h3]
  have hβν : 0 ≤ β * ν := mul_nonneg hβ.le hν.le
  have h1 : (β / K) * ν * Fval ≤ (2 * ν * Cbd / Kminus) * β := by
    calc (β / K) * ν * Fval = (β * ν) * K⁻¹ * Fval := by ring
      _ ≤ (β * ν) * (2 / Kminus) * Cbd :=
          mul_le_mul (mul_le_mul_of_nonneg_left hinv hβν) hF hF0 (mul_nonneg hβν (by positivity))
      _ = (2 * ν * Cbd / Kminus) * β := by ring
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hβ.le)

set_option maxHeartbeats 3800000 in
/-- **Full Regional Bootstrap Package (`(R1)–(R7)` + Clauses (1)–(4) + `(R3)` cold `dilOp`)**:
under explicit paper-order cut bounds `21 ≤ C.Kc`, `200 * (C.Jf + 7) + 1 ≤ C.Kh`,
`C.Kh + 200 * (C.Jf + 7) ≤ C.M`, and `hAdm : rc9_admissible_statement' Φ.PF ρ C χ` (Track F),
fixes all regional constants BEFORE the trajectory (depending only on `Φ, ρ, C, χ, M₀, Pf, Pamp, Ng`)
and proves Clauses (1)–(4) of `ClosureInputs_final'`, `(R3)` cold dilation bounds, admissibility
of `(F₀, T₀)`, and the physical fuel/initial-temperature caps `Cbd`. -/
theorem regional_barriers_of_adm {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    (hρ : 2 ≤ ρ) (hpL : pExp ρ < ν⁻¹)
    (hKc : 21 ≤ C.Kc)
    (hKh : 200 * (C.Jf + 7) + 1 ≤ C.Kh)
    (hM : C.Kh + 200 * (C.Jf + 7) ≤ C.M)
    (hχ : IsPhysCutoff C.R χ) (hK2 : CutsK2 Φ.PF C)
    (hAdm : rc9_admissible_statement' Φ.PF ρ C χ)
    (M₀ Pf Pamp Ng : PosPoly) (hPf1 : 1 ≤ Pf.coeff 0) (hPamp1 : 1 ≤ Pamp.coeff 0) :
    ∃ (Nδ Nn Ngi CG_cold : PosPoly) (Cbd βreg : ℝ),
      0 < Cbd ∧ Φ.β₁ ≤ βreg ∧
      ∀ (β₀ K₀ : ℝ) (hβ₀ : Φ.β₁ ≤ β₀) (α : Fin 4 → ℝ),
        βreg ≤ β₀ → C.Kminus ≤ K₀ → K₀ ≤ C.Kplus →
        InAlphaRange ρ M₀ Pf Pamp (refA ν β₀) (refP ν β₀) β₀ α →
        ∀ (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ s_ext : ℝ),
          let F₀ := familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ α
          let T₀ := familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ α
          ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s_ext →
          s₀ ≤ s₁ → s₁ ≤ s_ext →
          y.β s₀ = β₀ → y.K s₀ = K₀ → y.τ s₀ = 0 → y.h s₀ = familyH0 Φ.PF β₀ hβ₀ α →
          TubeInputsTIOn Φ.PF ρ C χ M₀ Ng F T y (Icc s₀ s_ext) s₀ s₁ →
          -- (0) Admissibility & physical caps
          (IsAdmissibleDatum F₀ ∧ IsAdmissibleDatum T₀ ∧
            (∀ τ ∈ Ico 0 τmax, ∀ X : ℝ, 0 ≤ F τ X ∧ F τ X ≤ Cbd) ∧
            (∀ X : ℝ, T 0 X ≤ Cbd * (y.state s₀).Theta ρ)) ∧
          -- (1) `(N1)–(N5)` on `[s₀, s₁]` with `Cstar = 1`, `S0 = 4`
          (∀ s ∈ Icc s₀ s₁, NonlinearInputsN1_N5 ν ρ C χ M₀ Nδ Nn 1 4 F T (y.state s)) ∧
          -- (2) Upper barrier `(R6)` at `flatEll C.R` for `hottempv5:reserve`
          (∀ s ∈ Icc s₀ s₁,
            let ys := y.state s; let a := ys.a ν; let P := ys.P ν
            let δ := Nδ.eval a * deltaScale M₀ ρ a (y.β s); let bh := cutPoint C.Kh P
            ∀ X ≥ ys.lam ρ * bh,
              let z := flatEll C.R X / ys.lam ρ
              T (y.τ s) X ≤ ys.Theta ρ + (ys.yh ν z + δ * (2 - √(bh / z))) / ys.q) ∧
          -- (3) Wider strip and `4 Ξ` hot bounds for `filteredprepv6:theorem` / `fimiv7:cutprepared`
          (∀ s ∈ Icc s₀ s₁,
            let ys := y.state s; let a := ys.a ν; let P := ys.P ν; let B := ys.B ρ
            let Δ := deltaScale M₀ ρ a (y.β s); let δ := Nδ.eval a * Δ; let bh := cutPoint C.Kh P
            (∀ x ∈ stripSet P C.M, |ys.rawZu ν ρ F x| + |ys.rawZv ν ρ T x| ≤ Nn.eval a * Δ) ∧
            ∀ x ∈ Icc bh (4 * ys.Xi ρ C.R),
              let E0 := profEvalE ν (y.β s) x * Real.exp (lawQB ρ B (ys.yh ν x))
              0 ≤ ys.fullFuel ν ρ F x ∧
              ys.fullFuel ν ρ F x ≤ 1 * a * δ ^ 2 * P ^ (-C.Jf) * E0⁻¹ * √(bh / x) ∧
              -(Nn.eval a * δ * √(x / bh)) ≤ ys.rawZv ν ρ T x ∧
              ys.rawZv ν ρ T x ≤ δ * (2 - √(bh / x))) ∧
          -- (4) Initial cold, strip, and three S1 hot derivative bounds at `s₀`
          ((∀ x ∈ Icc 0 (cutPoint (-C.Kc) ((y.state s₀).P ν)),
              let ys₀ := y.state s₀; let a₀ := ys₀.a ν; let P₀ := ys₀.P ν; let μ₀ := ys₀.mu ν
              let Δ₀ := deltaScale M₀ ρ a₀ (y.β s₀)
              gwNu a₀ ν x * |deriv (ys₀.rawZu ν ρ F) x| ≤ Ngi.eval a₀ * μ₀ * P₀ * Δ₀ ∧
              gw a₀ x * |deriv (ys₀.rawZv ν ρ T) x| ≤ Ngi.eval a₀ * Δ₀) ∧
            (∀ x ∈ stripSet ((y.state s₀).P ν) C.M,
              |deriv ((y.state s₀).rawZu ν ρ F) x| + |deriv ((y.state s₀).rawZv ν ρ T) x| ≤
                Ngi.eval ((y.state s₀).a ν) * (y.state s₀).P ν *
                  deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀)) ∧
            (let ys₀ := y.state s₀; let a₀ := ys₀.a ν; let P₀ := ys₀.P ν; let B₀ := ys₀.B ρ
             let Δ₀ := deltaScale M₀ ρ a₀ (y.β s₀); let δ₀ := Nδ.eval a₀ * Δ₀
             let bh₀ := cutPoint C.Kh P₀
             (∀ x ∈ Ioo bh₀ (bh₀ + 3 / a₀), |deriv (ys₀.rawZv ν ρ T) x| ≤ Ngi.eval a₀ * P₀ * δ₀) ∧
             (∀ x ∈ Ioo (bh₀ + 1 / a₀) (4 * ys₀.Xi ρ C.R),
               |deriv (ys₀.rawZv ν ρ T) x| ≤ Ngi.eval a₀ * δ₀ * (1 + x) ^ (3 / 2 : ℝ)) ∧
             (∀ x ∈ Ioo bh₀ (4 * ys₀.Xi ρ C.R),
               let E0 := profEvalE ν (y.β s₀) x * Real.exp (lawQB ρ B₀ (ys₀.yh ν x))
               |deriv (ys₀.fullFuel ν ρ F) x| ≤
                 Ngi.eval a₀ * (P₀ + a₀ * x) *
                   (1 * a₀ * δ₀ ^ 2 * P₀ ^ (-C.Jf) * E0⁻¹ * √(bh₀ / x))))) ∧
          -- (5) `(R3)` cold dilation bounds on `[0, cutPoint (-C.Kc) P]` (feeding `(T9)`)
          (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (cutPoint (-C.Kc) ((y.state s).P ν)),
            let ys := y.state s; let a := ys.a ν; let P := ys.P ν; let μ := ys.mu ν
            let Δ := deltaScale M₀ ρ a (y.β s)
            |dilOp (ys.rawZu ν ρ F) x| ≤ CG_cold.eval a * μ * P * Δ / gwNu a ν x ∧
            |dilOp (ys.rawZv ν ρ T) x| ≤ CG_cold.eval a * Δ * (1 + x ^ 2 / gw a x)) := by
  have hν1 : 1 / 2 ≤ ν := Φ.hν1
  have hν2 : ν < 1 := Φ.hν2
  have hν0 : 0 < ν := by linarith only [hν1]
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ2 : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := by linarith only [hρ2]
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith only [hρ2])
  have hp0 : 0 < pExp ρ := by linarith only [hp1]
  have hp_le2 : pExp ρ ≤ 2 := by
    unfold pExp; rw [div_le_iff₀ (by linarith only [hρ2])]; linarith only [hρ2]
  have hJf0 : 0 ≤ C.Jf := by linarith only [C.hH, C.hJf]
  have hKh_s1 : 20 * (C.Jf + 2 * pExp ρ + 4) + 7 ≤ C.Kh := by linarith only [hKh, hp_le2, hJf0]
  have hKh1 : 1 ≤ C.Kh := by linarith only [hKh, hJf0]
  have hKp : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
  have hKc_pos : 0 < C.Kc := by linarith only [hKc]
  have hKc_lt_M : C.Kc < C.M := by linarith only [C.hM_gt_Kc]
  have hKh_lt_M : C.Kh < C.M := by linarith only [hM, hJf0]
  -- 1. Initial-slice package from Track F (`rc9_admissible_statement'`)
  obtain ⟨Cbd, Nδ0, Ngi0, βinit, hCbd0, hβinit_ge, hInit_all⟩ :=
    init_slice_bounds_of_adm Φ hρ hpL hKh_s1 hχ hK2 hAdm M₀ Pf Pamp hPf1 hPamp1
      (Cstar := 1) (Cminus := 1) one_pos le_rfl
  -- Fix `Nδ := Nδ0 + Ng + 4`
  let Nδ : PosPoly := (Nδ0.add Ng).add (PosPoly.const 4 (by norm_num))
  have hNδ_ge0 : ∀ a ≥ 0, Nδ0.eval a ≤ Nδ.eval a := fun a ha => by
    dsimp only [Nδ]; rw [PosPoly.eval_add, PosPoly.eval_add, PosPoly.eval_const]
    linarith only [Ng.eval_nonneg ha]
  have hNδ_geNg : ∀ a ≥ 0, Ng.eval a + 4 ≤ Nδ.eval a := fun a ha => by
    dsimp only [Nδ]; rw [PosPoly.eval_add, PosPoly.eval_add, PosPoly.eval_const]
    linarith only [Nδ0.eval_nonneg ha]
  -- Scaled fuel cap `Cf`
  set Cf : ℝ := max (2 * ν * Cbd / C.Kminus) 1
  have hCf0 : 0 < Cf := lt_of_lt_of_le one_pos (le_max_right _ _)
  -- 2. Static `(N1)/(N2)/(N5)` and `(N3)` reference fuel bounds
  obtain ⟨Nn_stat, βstat, hβstat1, hStat⟩ := static_N1_N2_N5_profile hν1 hν2 hKc hKh1
  set cδ : ℝ := Nδ.coeff 0 * M₀.coeff 0
  have hcδ0 : 0 < cδ := mul_pos Nδ.pos_zero M₀.pos_zero
  obtain ⟨B_N3, β_N3, _, hN3_ref⟩ := static_N3_profF_le_Fbar (ν := ν) (ρ := ρ) (Jf := C.Jf)
    (Cstar := 1) (R := C.R) (cδ := cδ) (Kh := C.Kh) hν1 hν2 hρ hJf0 one_pos C.hR_pos hcδ0 hKh_s1
  -- 3. `(R1)` Cold depth (`coldtrajv5_depth_chart_explicit_Kc`, explicit `Kc ≥ 21 ≥ 18`)
  obtain ⟨Ndep, hdep_δ⟩ := coldtrajv5_depth_chart_explicit_Kc hν1 hν2 hρ hpL
    C.hKminus_pos C.hKmp M₀ Ng (PosPoly.const 4 (by norm_num)) Ngi0 hCf0 (J := 4) (by norm_num)
    (Kc := C.Kc) (by rw [max_le_iff]; constructor <;> linarith only [hKc])
  obtain ⟨βdep, _, hDep⟩ := hdep_δ 1 one_pos
  -- 4. `(R2)` Strip gradient (`Dyn.V.coldgradv5_strip_of`, `Kin := max C.Kc C.Kh`, `Kout := C.M`)
  have hKin_pos : 0 < max C.Kc C.Kh := lt_of_lt_of_le hKc_pos (le_max_left _ _)
  have hKin_lt_M : max C.Kc C.Kh < C.M := max_lt hKc_lt_M hKh_lt_M
  obtain ⟨Ntr, βstrip, _, hStrip⟩ := Dyn.V.coldgradv5_strip_of ν ρ C.Kminus C.Kplus
    hν1 hν2 hρ hpL C.hKminus_pos C.hKmp M₀ Ng (PosPoly.const 4 (by norm_num)) Ngi0
    (max C.Kc C.Kh) C.M hKin_pos hKin_lt_M
  -- 5. `(R3)` Cold weighted scalar gradient & dilation (`coldgradv5_gradient_chart_explicit_Kc`, `Kc ≥ 21`)
  obtain ⟨Ncg, βcg, _, hCG⟩ := coldgradv5_gradient_chart_explicit_Kc hν1 hν2 hρ hpL
    C.hKminus_pos C.hKmp M₀ Ng (PosPoly.const 4 (by norm_num)) Ngi0 Ngi0 Ntr hCf0 hKc
  -- 6. `(R4)–(R7)` Dynamic hot barriers
  obtain ⟨βR4, _, hR4⟩ := hot_strip_trace_chart hν1 hν2 hρ hpL hKh hM M₀ Ng hCbd0
  obtain ⟨βR5, _, hR5⟩ := hot_fuel_reaction_chart hν1 hν2 hρ hpL hKh_s1 M₀ Ng Nδ one_pos hCbd0
  obtain ⟨βR6, _, hR6⟩ := hot_upper_barrier_chart hν1 hν2 hρ hpL hKh_s1 M₀ Ng Nδ hNδ_geNg one_pos hCbd0
  obtain ⟨βR7, _, hR7⟩ := hot_lower_barrier_chart hν1 hν2 hρ hpL hKh_s1 M₀ Ng Nδ hNδ_geNg (Cminus := 1) le_rfl
  -- 7. Auxiliary profile smoothness, strip-in-Xi, and small-Δ thresholds
  obtain ⟨βode, _, hode_all⟩ := Dyn.V.prof_physODE_and_smooth
  obtain ⟨βcfM, hcfM⟩ := cold_facts canonColdFamily (Kc := C.M) (by linarith only [hKc, C.hM_gt_Kc])
  obtain ⟨βB7, _, hB7⟩ := DynCold.chartB_ge_seven hρ hKp
  set cB : ℝ := (1 / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ
  have hcB0 : 0 < cB := Real.rpow_pos_of_pos (by positivity) _
  -- Polynomial `Ndep_eff` for `(N1)` and `(N5)`, and `CG_cold` for `(R3)`
  let Ndep_eff : PosPoly := Ndep.maxPoly Ngi0
  let Nn : PosPoly := (((Nn_stat.maxPoly Ndep_eff).maxPoly Ncg).maxPoly (PosPoly.const 20 (by norm_num)))
  let Lin2a : PosPoly := PosPoly.linear 2 2 (by norm_num) (by norm_num)
  let CG_cold : PosPoly := Ncg.maxPoly (Lin2a.mul Ngi0)
  -- Smallness of `Δ`: `(4 + Ndep_eff + Ng) * Δ ≤ 1/8`
  let Nsm : PosPoly := ((Ndep_eff.add Ng).add (PosPoly.const 4 (by norm_num)))
  obtain ⟨βsm, _, hsm_Δ⟩ := DynCold.posPoly_prod_small Nsm M₀ 0 1 zero_le_one
    (κ := pExp ρ - 1) (η := 1 / 8) (by linarith only [hp1]) (by norm_num)
  -- `cutPoint C.M P ≤ 2 ≤ y.Xi ρ C.R` and `B_N3 ≤ y.B ρ`
  obtain ⟨β_Xi, hXi_ev⟩ := Filter.eventually_atTop.mp
    (eventually_poly_le_rpow ((6 + 2 * |Real.log (C.R / 2)|) / cB) 1 hp0)
  obtain ⟨β_M2, hM2_ev⟩ := Filter.eventually_atTop.mp
    (eventually_poly_le_exp (4 * (C.M + |innerC0| + 2)) (1 / 2) 2 (by norm_num))
  set β_aux : ℝ := max (max (max βode βcfM) (max βB7 βsm))
    (max (max β_Xi (Real.exp (max β_M2 25))) (max (max (B_N3 / cB) (1 / cB)) (Real.exp 25)))
  set βreg : ℝ := max (max (max βinit βstat) (max β_N3 βdep))
    (max (max (max βstrip βcg) (max βR4 βR5)) (max (max βR6 βR7) β_aux))
  have hβreg_ge : Φ.β₁ ≤ βreg :=
    hβinit_ge.trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  refine ⟨Nδ, Nn, Ngi0, CG_cold, Cbd, βreg, hCbd0, hβreg_ge, ?_⟩
  intro β₀ K₀ hβ₀ α hβ₀_reg hKlo hKhi hα F T τmax y s₀ s₁ s_ext F₀ T₀ hctx hs01 hs1e
    hyβ₀ hyK₀ hyτ₀ hyh₀ hTI
  have hβreg_gt2 : 2 ≤ βreg := by
    have h1 : Real.exp 25 ≤ β_aux :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have h2 : β_aux ≤ βreg :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    linarith only [Real.add_one_le_exp (25 : ℝ), h1, h2]
  -- Monotonicity of `y.β` on `Icc s₀ s₁`
  have hβ_mono : ∀ s ∈ Icc s₀ s₁, β₀ ≤ y.β s := by
    rw [← hyβ₀]
    rcases hs01.eq_or_lt with rfl | hlt
    · intro s hs; rw [le_antisymm hs.2 hs.1]
    · exact DynCold.beta_mono (chartCtx_toDynCold_sub hctx hlt hs1e)
        (by rw [hyβ₀]; linarith only [hβreg_gt2, hβ₀_reg])
        (fun s hs => (hTI.1 s hs).2.2.1)
  have hβge : ∀ s ∈ Icc s₀ s₁, βreg ≤ y.β s := fun s hs => hβ₀_reg.trans (hβ_mono s hs)
  have hβs₀_ge : βreg ≤ y.β s₀ := by rw [hyβ₀]; exact hβ₀_reg
  -- Threshold unpack helpers on `Icc s₀ s₁`
  have hβ_init : βinit ≤ β₀ :=
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans hβ₀_reg
  have hβ_stat : ∀ s ∈ Icc s₀ s₁, βstat ≤ y.β s := fun s hs =>
    (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans (hβge s hs)
  have hβ_N3 : ∀ s ∈ Icc s₀ s₁, β_N3 ≤ y.β s := fun s hs =>
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans (hβge s hs)
  have hβ_dep : βdep ≤ y.β s₀ :=
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans hβs₀_ge
  have hβ_strip : βstrip ≤ y.β s₀ :=
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))).trans hβs₀_ge
  have hβ_cg : βcg ≤ y.β s₀ :=
    (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))).trans hβs₀_ge
  have hβ_R4 : βR4 ≤ y.β s₀ :=
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))).trans hβs₀_ge
  have hβ_R5 : βR5 ≤ y.β s₀ :=
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))).trans hβs₀_ge
  have hβ_R6 : βR6 ≤ y.β s₀ :=
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))).trans hβs₀_ge
  have hβ_R7 : βR7 ≤ y.β s₀ :=
    (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))).trans hβs₀_ge
  have hβ_aux : ∀ s ∈ Icc s₀ s₁, β_aux ≤ y.β s := fun s hs =>
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans (hβge s hs)
  -- Step A: Initial-slice package at `s₀`
  obtain ⟨⟨hAdmF, hAdmT, hFcap, hT0cap⟩, hInit_cold, hInit_strip, hInit_hot,
      ⟨hInit_R4, hInit_R5, hInit_R6, hInit_R7⟩⟩ :=
    hInit_all Nδ hNδ_ge0 β₀ K₀ hβ₀ α hβ_init hKlo hKhi hα F T τmax y s₀ s_ext hctx hyβ₀ hyK₀ hyτ₀ hyh₀
  -- Common bounds at every `s ∈ Icc s₀ s₁`
  have hCFM : ∀ s ∈ Icc s₀ s₁, ColdFacts canonK canonK' ν C.M (y.β s) := fun s hs =>
    hcfM (y.β s) ((le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans (hβ_aux s hs)) ν hνI
  have hSm_all : ∀ s ∈ Icc s₀ s₁,
      Nsm.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) ≤ 1 / 8 := by
    intro s hs
    have hFc := hCFM s hs
    have ha1 : 1 ≤ (y.state s).a ν := by have : 50000 ≤ (y.state s).a ν := hFc.ha; linarith only [this]
    have h1 := hsm_Δ (y.β s) ((le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans (hβ_aux s hs))
      ((y.state s).a ν) ha1 hFc.halog
    simp only [pow_zero, mul_one] at h1
    have heq : Nsm.eval ((y.state s).a ν) * M₀.eval ((y.state s).a ν) * (y.β s) ^ (-(pExp ρ - 1)) =
        Nsm.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := by
      unfold deltaScale; rw [show -(pExp ρ - 1) = 1 - pExp ρ by ring]; ring
    rwa [heq] at h1
  have hΔ_le_small : ∀ s ∈ Icc s₀ s₁,
      let a := (y.state s).a ν; let Δ := deltaScale M₀ ρ a (y.β s)
      4 * Δ ≤ 1 / 8 ∧ Ndep_eff.eval a * Δ ≤ 1 / 8 ∧ Ng.eval a * Δ ≤ 1 / 8 := by
    intro s hs; dsimp only
    have ha0 : 0 ≤ (y.state s).a ν := by have : 50000 ≤ (y.state s).a ν := (hCFM s hs).ha; linarith only [this]
    have hβ0 : 0 < y.β s := lt_of_lt_of_le (by norm_num) (hβreg_gt2.trans (hβge s hs))
    have hΔ0 : 0 ≤ deltaScale M₀ ρ ((y.state s).a ν) (y.β s) :=
      mul_nonneg (M₀.eval_nonneg ha0) (Real.rpow_nonneg hβ0.le _)
    have hsm := hSm_all s hs
    have hNsm : Nsm.eval ((y.state s).a ν) =
        Ndep_eff.eval ((y.state s).a ν) + Ng.eval ((y.state s).a ν) + 4 := by
      dsimp only [Nsm]; rw [PosPoly.eval_add, PosPoly.eval_add, PosPoly.eval_const]
    rw [hNsm] at hsm
    have h1 := Ndep_eff.eval_nonneg ha0; have h2 := Ng.eval_nonneg ha0
    exact ⟨by nlinarith only [hsm, h1, h2, hΔ0],
      by nlinarith only [hsm, h1, h2, hΔ0],
      by nlinarith only [hsm, h1, h2, hΔ0]⟩
  have hhh_le : ∀ s ∈ Icc s₀ s₁, |y.h s| ≤ 1 / 8 := fun s hs => by
    have hH := (hTI.1 s hs).2.2.2.2
    have hNg := (hΔ_le_small s hs).2.2
    linarith only [hH, hNg, abs_nonneg (y.state s).b, abs_nonneg (y.cVelOn ν (Icc s₀ s_ext) s)]
  have hB_lo_all : ∀ s ∈ Icc s₀ s₁, cB * (y.β s) ^ pExp ρ ≤ (y.state s).B ρ ∧ B_N3 ≤ (y.state s).B ρ := by
    intro s hs
    have hβ0 : 0 < y.β s := lt_of_lt_of_le (by norm_num) (hβreg_gt2.trans (hβge s hs))
    have hK0 := hctx.K_pos s (Icc_subset_Icc_right hs1e hs)
    have hKp_s := (hTI.1 s hs).2.1
    have h1 : cB * (y.β s) ^ pExp ρ ≤ (y.state s).B ρ := by
      dsimp only [cB]; show (1 / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ * (y.β s) ^ pExp ρ ≤ chartB ρ (y.β s) (y.K s)
      unfold chartB; rw [← Real.mul_rpow (by positivity) hβ0.le]
      apply Real.rpow_le_rpow (by positivity) _ hp0.le
      rw [one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_left hβ0.le (mul_pos hρ0 hK0) (mul_le_mul_of_nonneg_left hKp_s hρ0.le)
    have h2 : B_N3 ≤ (y.state s).B ρ := by
      have hBreq : B_N3 / cB ≤ y.β s :=
        (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))).trans (hβ_aux s hs)
      rw [div_le_iff₀ hcB0] at hBreq
      have hβp : y.β s ≤ (y.β s) ^ pExp ρ := Real.self_le_rpow_of_one_le (by linarith only [hβreg_gt2, hβge s hs]) hp1.le
      nlinarith only [hBreq, hβp, h1, hcB0]
    exact ⟨h1, h2⟩
  have hXi_ge2 : ∀ s ∈ Icc s₀ s₁, 2 ≤ (y.state s).Xi ρ C.R := by
    intro s hs
    have hFc := hCFM s hs
    have ha50k : 50000 ≤ (y.state s).a ν := hFc.ha
    have ha1 : 1 ≤ (y.state s).a ν := by linarith only [ha50k]
    have ha0 : 0 < (y.state s).a ν := by linarith only [ha1]
    have hlog25 : 25 ≤ Real.log (y.β s) := by
      have h1 : Real.exp 25 ≤ y.β s :=
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans (hβ_aux s hs)
      have hl := Real.log_le_log (Real.exp_pos 25) h1; rwa [Real.log_exp] at hl
    have hll : Real.log (Real.log (y.β s)) ≤ Real.log (y.β s) := by
      linarith only [Real.log_le_sub_one_of_pos (by linarith only [hlog25] : 0 < Real.log (y.β s))]
    have hloga : Real.log (y.β s) ≤ (y.state s).a ν := hFc.hloga
    have hW4 : calW (y.β s) ≤ 4 * (y.state s).a ν := by unfold calW; linarith only [hll, hloga]
    have h := hXi_ev (y.β s) ((le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans (hβ_aux s hs))
      ((y.state s).a ν) ha0.le hFc.halog
    rw [pow_one, div_mul_eq_mul_div, div_le_iff₀ hcB0] at h
    have h1 : 4 * (y.state s).a ν + 2 + 2 * |Real.log (C.R / 2)| ≤
        (6 + 2 * |Real.log (C.R / 2)|) * (y.state s).a ν := by
      nlinarith only [ha1, abs_nonneg (Real.log (C.R / 2))]
    have h2 : (calW (y.β s) - (y.state s).B ρ) / 2 + y.h s ≤ Real.log (C.R / 2) := by
      linarith only [h, h1, hW4, (hB_lo_all s hs).1, (abs_le.mp (hhh_le s hs)).2, neg_abs_le (Real.log (C.R / 2))]
    have hlam_le : (y.state s).lam ρ ≤ C.R / 2 := by
      have he := Real.exp_le_exp.mpr h2
      rwa [Real.exp_log (div_pos C.hR_pos two_pos)] at he
    show 2 ≤ C.R / (y.state s).lam ρ
    rw [le_div_iff₀ (show 0 < (y.state s).lam ρ from Real.exp_pos _)]
    linarith only [hlam_le]
  have hcutM_bounds : ∀ s ∈ Icc s₀ s₁,
      0 ≤ cutPoint (-C.M) ((y.state s).P ν) ∧ cutPoint C.M ((y.state s).P ν) ≤ 2 := by
    intro s hs
    have hFc := hCFM s hs
    have hζM : coldZeta C.M (famA canonK canonK' ν (y.β s)) = cutPoint (-C.M) ((y.state s).P ν) :=
      (DynCold.cutPoint_eq_coldZeta C.M ν (y.β s)).symm
    have hlo : 0 ≤ cutPoint (-C.M) ((y.state s).P ν) := by rw [← hζM]; linarith only [hFc.hζ0]
    have hP8 : (10 : ℝ) ^ 8 ≤ (y.state s).P ν := hFc.hPb
    have hP0 : 0 < (y.state s).P ν := by linarith only [hP8]
    have ha_ge : β_M2 ≤ (y.state s).a ν := by
      have h1 : Real.exp (max β_M2 25) ≤ y.β s :=
        (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans (hβ_aux s hs)
      have hl := Real.log_le_log (Real.exp_pos _) h1; rw [Real.log_exp] at hl
      exact (le_max_left _ _).trans (hl.trans hFc.hloga)
    have hbig := hM2_ev ((y.state s).a ν) ha_ge
    have ha1 : 1 ≤ (y.state s).a ν := by have : 50000 ≤ (y.state s).a ν := hFc.ha; linarith only [this]
    have hnum : C.M * Real.log ((y.state s).P ν) - innerC0 ≤ (y.state s).P ν := by
      have h1 : C.M * Real.log ((y.state s).P ν) ≤ C.M * (y.state s).a ν :=
        mul_le_mul_of_nonneg_left hFc.hlogP C.hM_pos.le
      have h2 : C.M * (y.state s).a ν - innerC0 ≤ 4 * (C.M + |innerC0| + 2) * ((y.state s).a ν + 1) ^ 2 := by
        have hsq : (y.state s).a ν ≤ ((y.state s).a ν + 1) ^ 2 := by nlinarith only [ha1]
        have hsq1 : 1 ≤ ((y.state s).a ν + 1) ^ 2 := by nlinarith only [ha1]
        nlinarith only [hsq, hsq1, C.hM_pos, neg_le_abs innerC0, abs_nonneg innerC0]
      have hexp : Real.exp (1 / 2 * (y.state s).a ν) ≤ (y.state s).P ν := by
        rw [show (1 / 2 : ℝ) * (y.state s).a ν = (y.state s).a ν / 2 by ring]; exact hFc.hexpP
      linarith only [h1, h2, hbig, hexp]
    have hhi : cutPoint C.M ((y.state s).P ν) ≤ 2 := by
      unfold cutPoint; have : (C.M * Real.log ((y.state s).P ν) - innerC0) / (y.state s).P ν ≤ 1 :=
        (div_le_one hP0).mpr hnum
      linarith only [this]
    exact ⟨hlo, hhi⟩
  -- Step B: Strip value bound `|rawZu| + |rawZv| ≤ 4 Δ` on `stripSet P C.M` from `(TI2)`
  have hStripVal : ∀ s ∈ Icc s₀ s₁, ∀ x ∈ stripSet ((y.state s).P ν) C.M,
      |(y.state s).rawZu ν ρ F x| + |(y.state s).rawZv ν ρ T x| ≤
        4 * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := by
    intro s hs
    have hFc := hCFM s hs
    have ha0 : 0 < (y.state s).a ν := by have : 50000 ≤ (y.state s).a ν := hFc.ha; linarith only [this]
    have hP8 : (10 : ℝ) ^ 8 ≤ (y.state s).P ν := hFc.hPb
    have hP0 : 0 < (y.state s).P ν := by linarith only [hP8]
    have hβs_min : Φ.β₁ ≤ y.β s := hβreg_ge.trans (hβge s hs)
    have hy0 := (hTI.2 s hs hβs_min).1
    have hode_s := hode_all ν hνI (y.β s)
      ((le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans (hβ_aux s hs))
    have hFT_cont : Continuous (F (y.τ s)) ∧ Continuous (T (y.τ s)) := by
      have hτm := hctx.τ_mem s (Icc_subset_Icc_right hs1e hs)
      rcases hτm.1.eq_or_lt with hτ0 | hτpos
      · have hFeq : F (y.τ s) = F₀ := funext fun X => by rw [← hτ0]; exact hctx.sol.initial_F X
        have hTeq : T (y.τ s) = T₀ := funext fun X => by rw [← hτ0]; exact hctx.sol.initial_T X
        rw [hFeq, hTeq]
        exact ⟨hAdmF.smooth.continuous, hAdmT.smooth.continuous⟩
      · exact ⟨(hctx.sol.contDiffSpace_F _ ⟨hτpos, hτm.2⟩).continuous,
          (hctx.sol.contDiffSpace_T _ ⟨hτpos, hτm.2⟩).continuous⟩
    have hcu : ContinuousOn ((y.state s).rawZu ν ρ F)
        (Icc (cutPoint (-C.M) ((y.state s).P ν)) (cutPoint C.M ((y.state s).P ν))) :=
      ((continuous_const.mul (hFT_cont.1.comp (continuous_const.mul continuous_id))).sub
        hode_s.2.1.continuous).continuousOn
    have hcv : ContinuousOn ((y.state s).rawZv ν ρ T)
        (Icc (cutPoint (-C.M) ((y.state s).P ν)) (cutPoint C.M ((y.state s).P ν))) :=
      ((((continuous_const.mul ((hFT_cont.2.comp (continuous_const.mul continuous_id)).sub continuous_const)).sub
        hode_s.2.2.continuous)).add continuous_const).continuousOn
    exact strip_bound_of_y0FnNorm hχ ha0 hP0 (Real.exp_pos _) (hcutM_bounds s hs).1
      ((hcutM_bounds s hs).2.trans (hXi_ge2 s hs)) hcu hcv hy0
  -- Helper: `cutPoint (-C.Kc) P` and `cutPoint C.Kh P` lie in `stripSet P C.M` (and `stripSet P (max C.Kc C.Kh)`)
  have hζ_mem_strip : ∀ s ∈ Icc s₀ s₁,
      cutPoint (-C.Kc) ((y.state s).P ν) ∈ stripSet ((y.state s).P ν) (max C.Kc C.Kh) ∧
      cutPoint (-C.Kc) ((y.state s).P ν) ∈ stripSet ((y.state s).P ν) C.M ∧
      cutPoint C.Kh ((y.state s).P ν) ∈ stripSet ((y.state s).P ν) C.M := by
    intro s hs
    have hSt := hStat (y.β s) (hβ_stat s hs)
    have hP8 : (10 : ℝ) ^ 8 ≤ (y.state s).P ν := hSt.1.2.2.2.2.1
    have hP0 : 0 < (y.state s).P ν := by linarith only [hP8]
    have hlogP0 : 0 ≤ Real.log ((y.state s).P ν) := Real.log_nonneg (by linarith only [hP8])
    have hbh1 : 1 ≤ cutPoint C.Kh ((y.state s).P ν) := hSt.1.2.2.1
    have heta_eq : ∀ K : ℝ, etaCoord ((y.state s).P ν) (cutPoint K ((y.state s).P ν)) =
        K * Real.log ((y.state s).P ν) := fun K => by unfold etaCoord cutPoint; field_simp [hP0.ne']; ring
    refine ⟨⟨hSt.1.1, ?_⟩, ⟨hSt.1.1, ?_⟩, ⟨by linarith only [hbh1], ?_⟩⟩
    · rw [heta_eq, abs_mul, abs_neg, abs_of_pos hKc_pos, abs_of_nonneg hlogP0]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hlogP0
    · rw [heta_eq, abs_mul, abs_neg, abs_of_pos hKc_pos, abs_of_nonneg hlogP0]
      exact mul_le_mul_of_nonneg_right hKc_lt_M.le hlogP0
    · rw [heta_eq, abs_mul, abs_of_pos (by linarith only [hKh1]), abs_of_nonneg hlogP0]
      exact mul_le_mul_of_nonneg_right hKh_lt_M.le hlogP0
  -- Scaled fuel cap `0 ≤ fullFuel ≤ Cf * β` at all `s ∈ Icc s₀ s₁` and all `x`
  have hFullCap : ∀ s ∈ Icc s₀ s₁, ∀ x : ℝ,
      0 ≤ (y.state s).fullFuel ν ρ F x ∧ (y.state s).fullFuel ν ρ F x ≤ Cf * y.β s := fun s hs x => by
    have hβ0 : 0 < y.β s := lt_of_lt_of_le (by norm_num) (hβreg_gt2.trans (hβge s hs))
    have hK0 := hctx.K_pos s (Icc_subset_Icc_right hs1e hs)
    have hFc := hFcap (y.τ s) (hctx.τ_mem s (Icc_subset_Icc_right hs1e hs)) ((y.state s).lam ρ * x)
    exact ⟨mul_nonneg (mul_nonneg (div_pos hβ0 hK0).le hν0.le) hFc.1,
      scaled_fullFuel_le hν0 C.hKminus_pos hβ0 (hTI.1 s hs).1 hFc.1 hFc.2⟩
  -- Step C: `(R1)` Cold depth bound on `[0, cutPoint (-C.Kc) P]`
  have hR1_all : ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (cutPoint (-C.Kc) ((y.state s).P ν)),
      |(y.state s).rawZv ν ρ T x| ≤
        Ndep_eff.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) *
          (1 + refDepth ν (y.β s) x) := by
    rcases hs01.eq_or_lt with h01 | hlt
    · intro s hs x hx
      have hs_eq : s = s₀ := le_antisymm (hs.2.trans h01.ge) hs.1
      rw [hs_eq] at hx ⊢
      have hs0 : s₀ ∈ Icc s₀ s₁ := left_mem_Icc.mpr hs01
      have h1 := (hInit_cold x hx).1
      rw [← hyβ₀] at h1
      have ha0 : 0 ≤ (y.state s₀).a ν := by have : 50000 ≤ (y.state s₀).a ν := (hCFM s₀ hs0).ha; linarith only [this]
      have hβ0 : 0 < y.β s₀ := lt_of_lt_of_le (by norm_num) (hβreg_gt2.trans (hβge s₀ hs0))
      have hΔ0 : 0 ≤ deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀) :=
        mul_nonneg (M₀.eval_nonneg ha0) (Real.rpow_nonneg hβ0.le _)
      have hd0 : 0 ≤ refDepth ν (y.β s₀) x := (hStat (y.β s₀) (hβ_stat s₀ hs0)).1.2.2.2.2.2.2.2 x hx.1
      have hle : Ngi0.eval ((y.state s₀).a ν) ≤ Ndep_eff.eval ((y.state s₀).a ν) :=
        PosPoly.eval_le_maxPoly_right Ndep Ngi0 ha0
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hΔ0) (by linarith only [hd0]))
    · have hctx_sub := chartCtx_restrict hctx hlt hs1e
      have hH1_sub := (chartGaugeH1On_restrict hctx.contDiff_h hlt hs1e hTI.1).1
      have hres := hDep F₀ T₀ F T τmax y s₀ s₁ hβ_dep hctx_sub hH1_sub
        (fun s hs x _ => hFullCap s hs x)
        (fun s hs => by
          have h1 := hStripVal s hs _ (hζ_mem_strip s hs).2.1
          rw [PosPoly.eval_const]; linarith only [h1, abs_nonneg ((y.state s).rawZu ν ρ F (cutPoint (-C.Kc) ((y.state s).P ν)))])
        (fun x hx => by
          have h1 := (hInit_cold x hx).1; rwa [← hyβ₀] at h1)
      intro s hs x hx
      have h1 := (hres s hs x hx).1
      have ha0 : 0 ≤ (y.state s).a ν := by have : 50000 ≤ (y.state s).a ν := (hCFM s hs).ha; linarith only [this]
      have hβ0 : 0 < y.β s := lt_of_lt_of_le (by norm_num) (hβreg_gt2.trans (hβge s hs))
      have hΔ0 : 0 ≤ deltaScale M₀ ρ ((y.state s).a ν) (y.β s) :=
        mul_nonneg (M₀.eval_nonneg ha0) (Real.rpow_nonneg hβ0.le _)
      have hd0 : 0 ≤ refDepth ν (y.β s) x := (hStat (y.β s) (hβ_stat s hs)).1.2.2.2.2.2.2.2 x hx.1
      have hle : Ndep.eval ((y.state s).a ν) ≤ Ndep_eff.eval ((y.state s).a ν) :=
        PosPoly.eval_le_maxPoly_left Ndep Ngi0 ha0
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hΔ0) (by linarith only [hd0]))
  -- Step D & E: `(R2)` Strip gradient + `(R3)` Cold weighted scalar & dilation gradients
  have hR3_all : ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (cutPoint (-C.Kc) ((y.state s).P ν)),
      let ys := y.state s; let a := ys.a ν; let P := ys.P ν; let μ := ys.mu ν
      let Δ := deltaScale M₀ ρ a (y.β s)
      gwNu a ν x * |deriv (ys.rawZu ν ρ F) x| ≤ Nn.eval a * μ * P * Δ ∧
      |dilOp (ys.rawZu ν ρ F) x| ≤ CG_cold.eval a * μ * P * Δ / gwNu a ν x ∧
      |dilOp (ys.rawZv ν ρ T) x| ≤ CG_cold.eval a * Δ * (1 + x ^ 2 / gw a x) := by
    rcases hs01.eq_or_lt with h01 | hlt
    · intro s hs; dsimp only; intro x hx
      have hs_eq : s = s₀ := le_antisymm (hs.2.trans h01.ge) hs.1
      rw [hs_eq] at hx ⊢
      have hs0 : s₀ ∈ Icc s₀ s₁ := left_mem_Icc.mpr hs01
      have hSt := hStat (y.β s₀) (hβ_stat s₀ hs0)
      have ha50k : 50000 ≤ (y.state s₀).a ν := hSt.1.2.2.2.2.2.1
      have ha1 : 1 ≤ (y.state s₀).a ν := by linarith only [ha50k]
      have ha0 : 0 ≤ (y.state s₀).a ν := by linarith only [ha1]
      have hβ0 : 0 < y.β s₀ := lt_of_lt_of_le (by norm_num) (hβreg_gt2.trans (hβge s₀ hs0))
      have hP8 : (10 : ℝ) ^ 8 ≤ (y.state s₀).P ν := hSt.1.2.2.2.2.1
      have hP0 : 0 ≤ (y.state s₀).P ν := by linarith only [hP8]
      have hμ0 : 0 ≤ (y.state s₀).mu ν := (hCFM s₀ hs0).hmu.le
      have hΔ0 : 0 ≤ deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀) :=
        mul_nonneg (M₀.eval_nonneg ha0) (Real.rpow_nonneg hβ0.le _)
      have hinit_pt : ∀ z ∈ Icc 0 (cutPoint (-C.Kc) ((y.state s₀).P ν)),
          gwNu ((y.state s₀).a ν) ν z * |deriv ((y.state s₀).rawZu ν ρ F) z| ≤
            Ngi0.eval ((y.state s₀).a ν) * (y.state s₀).mu ν * (y.state s₀).P ν *
              deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀) ∧
          gw ((y.state s₀).a ν) z * |deriv ((y.state s₀).rawZv ν ρ T) z| ≤
            Ngi0.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀) := fun z hz => by
        have h := hInit_cold z hz; rw [← hyβ₀] at h; exact ⟨h.2.1, h.2.2⟩
      have hNgi_le_Nn : Ngi0.eval ((y.state s₀).a ν) ≤ Nn.eval ((y.state s₀).a ν) :=
        (PosPoly.eval_le_maxPoly_right Ndep Ngi0 ha0).trans
          ((PosPoly.eval_le_maxPoly_right Nn_stat Ndep_eff ha0).trans
            ((PosPoly.eval_le_maxPoly_left _ Ncg ha0).trans (PosPoly.eval_le_maxPoly_left _ _ ha0)))
      have hNgi_le_CG : Ngi0.eval ((y.state s₀).a ν) ≤ CG_cold.eval ((y.state s₀).a ν) := by
        have h1 : Ngi0.eval ((y.state s₀).a ν) ≤ (Lin2a.mul Ngi0).eval ((y.state s₀).a ν) := by
          rw [PosPoly.eval_mul]; dsimp only [Lin2a]; rw [PosPoly.eval_linear]
          nlinarith only [Ngi0.eval_nonneg ha0, ha1]
        exact h1.trans (PosPoly.eval_le_maxPoly_right Ncg _ ha0)
      have h2aNgi_le_CG : 2 * (y.state s₀).a ν * Ngi0.eval ((y.state s₀).a ν) ≤ CG_cold.eval ((y.state s₀).a ν) := by
        have h1 : 2 * (y.state s₀).a ν * Ngi0.eval ((y.state s₀).a ν) ≤ (Lin2a.mul Ngi0).eval ((y.state s₀).a ν) := by
          rw [PosPoly.eval_mul]; dsimp only [Lin2a]; rw [PosPoly.eval_linear]
          nlinarith only [Ngi0.eval_nonneg ha0, ha1]
        exact h1.trans (PosPoly.eval_le_maxPoly_right Ncg _ ha0)
      have hBu0 : 0 ≤ Ngi0.eval ((y.state s₀).a ν) * (y.state s₀).mu ν * (y.state s₀).P ν *
          deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀) :=
        mul_nonneg (mul_nonneg (mul_nonneg (Ngi0.eval_nonneg ha0) hμ0) hP0) hΔ0
      have hBv0 : 0 ≤ Ngi0.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀) :=
        mul_nonneg (Ngi0.eval_nonneg ha0) hΔ0
      have eNu : ∀ z, Real.exp (-((y.state s₀).a ν * z ^ 2 / (2 * ν))) = gwNu ((y.state s₀).a ν) ν z := fun z => by
        unfold gwNu; congr 1; field_simp
      have eG : ∀ z, Real.exp (-((y.state s₀).a ν * z ^ 2 / 2)) = gw ((y.state s₀).a ν) z := fun z => by
        unfold gw; congr 1; ring
      obtain ⟨hpt, -, -, -⟩ := cold_physical_conclusions (ν := ν) (a := (y.state s₀).a ν)
        (ζ := cutPoint (-C.Kc) ((y.state s₀).P ν))
        (Bu := Ngi0.eval ((y.state s₀).a ν) * (y.state s₀).mu ν * (y.state s₀).P ν *
          deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀))
        (Bv := Ngi0.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀))
        (ux := deriv ((y.state s₀).rawZu ν ρ F)) (vx := deriv ((y.state s₀).rawZv ν ρ T))
        hν1 hν2.le ha1 hSt.1.1 hSt.1.2.1.le hBu0 hBv0
        (fun z hz0 hz => by rw [eNu z]; exact (hinit_pt z ⟨hz0, hz⟩).1)
        (fun z hz0 hz => by rw [eG z]; exact (hinit_pt z ⟨hz0, hz⟩).2)
      obtain ⟨hDu, hDv⟩ := hpt x hx.1 hx.2
      rw [eNu x] at hDu; rw [eG x] at hDv
      refine ⟨(hinit_pt x hx).1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hNgi_le_Nn hμ0) hP0) hΔ0), ?_, ?_⟩
      · change |-(x * deriv ((y.state s₀).rawZu ν ρ F) x)| ≤ _
        rw [abs_neg]
        exact hDu.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hNgi_le_CG hμ0) hP0) hΔ0) (Real.exp_pos _).le)
      · change |-(x * deriv ((y.state s₀).rawZv ν ρ T) x)| ≤ _
        rw [abs_neg]
        have hmul : 2 * (y.state s₀).a ν * (Ngi0.eval ((y.state s₀).a ν) *
            deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀)) ≤
            CG_cold.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h2aNgi_le_CG hΔ0
        exact hDv.trans (mul_le_mul_of_nonneg_right hmul
          (add_nonneg zero_le_one (div_nonneg (sq_nonneg x) (Real.exp_pos _).le)))
    · have hctx_sub := chartCtx_restrict hctx hlt hs1e
      have hH1_sub := (chartGaugeH1On_restrict hctx.contDiff_h hlt hs1e hTI.1).1
      -- (R2) Strip gradient on `stripSet P (max C.Kc C.Kh)`
      have hTr := hStrip F₀ T₀ F T τmax y s₀ s₁ hctx_sub
        (hAdmF.smooth.of_le (by simp)) (hAdmT.smooth.of_le (by simp)) hβ_strip hH1_sub
        (fun s hs x hx => by rw [PosPoly.eval_const]; exact hStripVal s hs x hx)
        (fun x hx => by have h := hInit_strip x hx; rwa [← hyβ₀] at h)
      -- Initial differentiability of `rawZu s₀, rawZv s₀` on `[0, cutPoint (-C.Kc) P₀]`
      have hode0 := hode_all ν hνI (y.β s₀)
        ((le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans (hβ_aux s₀ (left_mem_Icc.mpr hs01)))
      have hdiff0 : ∀ x, DifferentiableAt ℝ ((y.state s₀).rawZu ν ρ F) x ∧
          DifferentiableAt ℝ ((y.state s₀).rawZv ν ρ T) x := fun x => by
        have hF0_diff : Differentiable ℝ (F (y.τ s₀)) := by
          have heq : F (y.τ s₀) = F₀ := funext fun X => by rw [hyτ₀]; exact hctx.sol.initial_F X
          rw [heq]; exact hAdmF.smooth.differentiable (by simp)
        have hT0_diff : Differentiable ℝ (T (y.τ s₀)) := by
          have heq : T (y.τ s₀) = T₀ := funext fun X => by rw [hyτ₀]; exact hctx.sol.initial_T X
          rw [heq]; exact hAdmT.smooth.differentiable (by simp)
        have hlin : DifferentiableAt ℝ (fun z : ℝ => (y.state s₀).lam ρ * z) x := differentiableAt_id.const_mul _
        exact ⟨(((hF0_diff _).comp x hlin).const_mul _).sub (hode0.2.1.differentiable (by simp) x),
          ((((hT0_diff _).comp x hlin).sub_const _).const_mul _).sub (hode0.2.2.differentiable (by simp) x)
            |>.add_const _⟩
      -- (R3) Cold gradient
      have hcg_res := hCG F₀ T₀ F T τmax y s₀ s₁ hβ_cg hctx_sub hH1_sub
        (fun s hs x _ => hFullCap s hs x)
        (fun s hs => by
          have h1 := hStripVal s hs _ (hζ_mem_strip s hs).2.1
          rw [PosPoly.eval_const]; linarith only [h1, abs_nonneg ((y.state s).rawZu ν ρ F (cutPoint (-C.Kc) ((y.state s).P ν)))])
        (fun s hs => hTr s (Ioo_subset_Icc_self hs) _ (hζ_mem_strip s (Ioo_subset_Icc_self hs)).1)
        (fun x hx => by
          have h := hInit_cold x hx; rw [← hyβ₀] at h
          exact ⟨(hdiff0 x).1, (hdiff0 x).2, h.1, h.2.1, h.2.2⟩)
      intro s hs; dsimp only; intro x hx
      obtain ⟨g1, _, d1, d2⟩ := hcg_res s hs x hx
      have ha0 : 0 ≤ (y.state s).a ν := by have : 50000 ≤ (y.state s).a ν := (hCFM s hs).ha; linarith only [this]
      have hβ0 : 0 < y.β s := lt_of_lt_of_le (by norm_num) (hβreg_gt2.trans (hβge s hs))
      have hP8 : (10 : ℝ) ^ 8 ≤ (y.state s).P ν := (hCFM s hs).hPb
      have hP0 : 0 ≤ (y.state s).P ν := by linarith only [hP8]
      have hμ0 : 0 ≤ (y.state s).mu ν := (hCFM s hs).hmu.le
      have hΔ0 : 0 ≤ deltaScale M₀ ρ ((y.state s).a ν) (y.β s) :=
        mul_nonneg (M₀.eval_nonneg ha0) (Real.rpow_nonneg hβ0.le _)
      have hNcg_Nn : Ncg.eval ((y.state s).a ν) ≤ Nn.eval ((y.state s).a ν) :=
        (PosPoly.eval_le_maxPoly_right _ Ncg ha0).trans (PosPoly.eval_le_maxPoly_left _ _ ha0)
      have hNcg_CG : Ncg.eval ((y.state s).a ν) ≤ CG_cold.eval ((y.state s).a ν) :=
        PosPoly.eval_le_maxPoly_left Ncg _ ha0
      refine ⟨g1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hNcg_Nn hμ0) hP0) hΔ0),
        d1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hNcg_CG hμ0) hP0) hΔ0) (Real.exp_pos _).le),
        d2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNcg_CG hΔ0)
          (add_nonneg zero_le_one (div_nonneg (sq_nonneg x) (Real.exp_pos _).le)))⟩
  -- Step F: `(R4)` Hot strip trace
  have hR4_all := hR4 F₀ T₀ F T τmax y s₀ s₁ s_ext hctx hs01 hs1e hyτ₀ hβ_R4 hTI.1 hFcap
    (fun s hs x hx => by
      have h1 := hStripVal s hs x hx
      have h2 := (hΔ_le_small s hs).1
      linarith only [h1, h2, abs_nonneg ((y.state s).rawZu ν ρ F x)])
    (by intro x hx; rw [hyβ₀]; exact hInit_R4 x hx)
  -- Step G: `(R5)` Hot fuel & reaction on `[bh(s), 8 Ξ(s)]`
  have hR5_all := hR5 F₀ T₀ F T τmax y s₀ s₁ s_ext hctx hs01 hs1e hyτ₀ hβ_R5 hTI.1 hFcap hR4_all
    (by intro x hx; dsimp only; rw [hyβ₀]; exact (hInit_R5 x hx).2)
  -- Step H: `(R6)` Hot upper temperature barrier at `flatEll C.R` & on `[bh(s), 4 Ξ(s)]`
  have hR6_all := hR6 F₀ T₀ F T τmax y s₀ s₁ s_ext hctx hs01 hs1e hyτ₀ hβ_R6 hTI.1 hFcap
    (fun s hs => by
      dsimp only; intro x hx v hv hphys
      have hx8 : x ∈ Icc (cutPoint C.Kh ((y.state s).P ν)) (8 * (y.state s).Xi ρ C.R) :=
        ⟨hx.1, hx.2.trans (by have : 0 ≤ (y.state s).Xi ρ C.R := div_nonneg C.hR_pos.le (Real.exp_pos _).le; linarith only [this])⟩
      exact (hR5_all s hs x hx8).2.2 v hv hphys)
    (fun s hs => by
      dsimp only
      have h1 := hStripVal s hs _ (hζ_mem_strip s hs).2.2
      linarith only [h1, abs_nonneg ((y.state s).rawZu ν ρ F (cutPoint C.Kh ((y.state s).P ν)))])
    (by intro X hX; dsimp only; rw [hyτ₀, hyβ₀]; exact hInit_R6 X hX)
  -- Step I: `(R7)` Hot lower temperature barrier on `[bh(s), 4 Ξ(s)]`
  have hR7_all := hR7 F₀ T₀ F T τmax y s₀ s₁ s_ext hctx hs01 hs1e hyτ₀ hβ_R7 hTI.1
    (fun s hs => by
      dsimp only
      have h1 := hStripVal s hs _ (hζ_mem_strip s hs).2.2
      linarith only [h1, abs_nonneg ((y.state s).rawZu ν ρ F (cutPoint C.Kh ((y.state s).P ν)))])
    (by intro x hx; dsimp only; rw [hyβ₀]; exact hInit_R7 x hx)
  -- Step J: Assemble all outputs
  refine ⟨⟨hAdmF, hAdmT, hFcap, hT0cap⟩, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) `NonlinearInputsN1_N5` on `[s₀, s₁]`
    intro s hs
    have hSt := hStat (y.β s) (hβ_stat s hs)
    have ha50k : 50000 ≤ (y.state s).a ν := hSt.1.2.2.2.2.2.1
    have ha0 : 0 ≤ (y.state s).a ν := by linarith only [ha50k]
    have hP8 : (10 : ℝ) ^ 8 ≤ (y.state s).P ν := hSt.1.2.2.2.2.1
    have hP0 : 0 < (y.state s).P ν := by linarith only [hP8]
    have hβ0 : 0 < y.β s := lt_of_lt_of_le (by norm_num) (hβreg_gt2.trans (hβge s hs))
    have hΔ0 : 0 ≤ deltaScale M₀ ρ ((y.state s).a ν) (y.β s) :=
      mul_nonneg (M₀.eval_nonneg ha0) (Real.rpow_nonneg hβ0.le _)
    have hNn_stat_le : Nn_stat.eval ((y.state s).a ν) ≤ Nn.eval ((y.state s).a ν) :=
      (PosPoly.eval_le_maxPoly_left Nn_stat Ndep_eff ha0).trans
        ((PosPoly.eval_le_maxPoly_left _ Ncg ha0).trans (PosPoly.eval_le_maxPoly_left _ _ ha0))
    have hNdep_le : Ndep_eff.eval ((y.state s).a ν) ≤ Nn.eval ((y.state s).a ν) :=
      (PosPoly.eval_le_maxPoly_right Nn_stat Ndep_eff ha0).trans
        ((PosPoly.eval_le_maxPoly_left _ Ncg ha0).trans (PosPoly.eval_le_maxPoly_left _ _ ha0))
    have h20_le : 20 ≤ Nn.eval ((y.state s).a ν) := by
      have := PosPoly.eval_le_maxPoly_right ((Nn_stat.maxPoly Ndep_eff).maxPoly Ncg) (PosPoly.const 20 (by norm_num)) ha0
      rwa [PosPoly.eval_const] at this
    refine ⟨⟨le_rfl, fun x hx => ?_⟩, fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
    · -- (N1) Cold
      have hr1 := hR1_all s hs x hx
      have hr3 := (hR3_all s hs x hx).1
      have hst1 := hSt.2.1 x hx
      have hd0 : 0 ≤ refDepth ν (y.β s) x := hSt.1.2.2.2.2.2.2.2 x hx.1
      exact ⟨hr1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNdep_le hΔ0) (by linarith only [hd0])),
        hst1.1.trans (mul_le_mul_of_nonneg_right hNn_stat_le hP0.le),
        hr3, hst1.2⟩
    · -- (N2) Strip
      have hx_strip : x ∈ stripSet ((y.state s).P ν) C.M := by
        have hlogP0 : 0 ≤ Real.log ((y.state s).P ν) := Real.log_nonneg (by linarith only [hP8])
        refine ⟨le_trans hSt.1.1 hx.1, ?_⟩
        rw [abs_le]
        have hlo : -C.Kc * Real.log ((y.state s).P ν) ≤ etaCoord ((y.state s).P ν) x := by
          unfold etaCoord; have h1 := hx.1; unfold cutPoint at h1
          have := (div_le_iff₀ hP0).mp (show (-C.Kc * Real.log ((y.state s).P ν) - innerC0) / (y.state s).P ν ≤ x - 1 by linarith only [h1])
          linarith only [this, show (x - 1) * (y.state s).P ν = (y.state s).P ν * (x - 1) by ring]
        have hhi : etaCoord ((y.state s).P ν) x ≤ C.Kh * Real.log ((y.state s).P ν) := by
          unfold etaCoord; have h2 := hx.2; unfold cutPoint at h2
          have := (le_div_iff₀ hP0).mp (show x - 1 ≤ (C.Kh * Real.log ((y.state s).P ν) - innerC0) / (y.state s).P ν by linarith only [h2])
          linarith only [this, show (x - 1) * (y.state s).P ν = (y.state s).P ν * (x - 1) by ring]
        exact ⟨by nlinarith only [hlo, hKc_lt_M, hlogP0], by nlinarith only [hhi, hKh_lt_M, hlogP0]⟩
      have hv4 := hStripVal s hs x hx_strip
      have hst2 := hSt.2.2.1 x hx
      exact ⟨hv4.trans (mul_le_mul_of_nonneg_right (by linarith only [h20_le]) hΔ0),
        hst2.1.trans (div_le_div_of_nonneg_right hNn_stat_le hP0.le),
        hst2.2.1.trans (mul_le_mul_of_nonneg_right hNn_stat_le (sq_nonneg _)),
        hst2.2.2.trans hNn_stat_le⟩
    · -- (N3) Hot on `[bh, 2 Ξ]`
      have hXi0 : 0 ≤ (y.state s).Xi ρ C.R := div_nonneg C.hR_pos.le (Real.exp_pos _).le
      have hx4 : x ∈ Icc (cutPoint C.Kh ((y.state s).P ν)) (4 * (y.state s).Xi ρ C.R) := ⟨hx.1, by linarith only [hx.2, hXi0]⟩
      have hx8 : x ∈ Icc (cutPoint C.Kh ((y.state s).P ν)) (8 * (y.state s).Xi ρ C.R) := ⟨hx.1, by linarith only [hx.2, hXi0]⟩
      have hr5 := hR5_all s hs x hx8
      have hr6 := (hR6_all s hs).2 x hx4
      have hr7 := hR7_all s hs x hx4
      have hδ_ge : cδ * (y.β s) ^ (1 - pExp ρ) ≤ Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := by
        dsimp only [cδ]; unfold deltaScale
        have h1 := mul_le_mul (Nδ.eval_ge_const ha0) (M₀.eval_ge_const ha0) M₀.pos_zero.le (Nδ.eval_nonneg ha0)
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hβ0.le (1 - pExp ρ))
        linarith only [h2, show Nδ.eval ((y.state s).a ν) * M₀.eval ((y.state s).a ν) * (y.β s) ^ (1 - pExp ρ) =
          Nδ.eval ((y.state s).a ν) * (M₀.eval ((y.state s).a ν) * (y.β s) ^ (1 - pExp ρ)) by ring]
      have hf_bar := hN3_ref (y.state s) (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))
        (hβ_N3 s hs) (hB_lo_all s hs).2 (by change |y.h s| ≤ 1; linarith only [hhh_le s hs]) hδ_ge x hx
      have hδ0 : 0 ≤ Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) :=
        mul_nonneg (Nδ.eval_nonneg ha0) hΔ0
      have hlo_v : -(Nn.eval ((y.state s).a ν) * (Nδ.eval ((y.state s).a ν) *
          deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) * √(x / cutPoint C.Kh ((y.state s).P ν))) ≤
          (y.state s).rawZv ν ρ T x := by
        have h1 : 1 * (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) *
            √(x / cutPoint C.Kh ((y.state s).P ν)) ≤
            Nn.eval ((y.state s).a ν) * (Nδ.eval ((y.state s).a ν) *
              deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) * √(x / cutPoint C.Kh ((y.state s).P ν)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [h20_le]) hδ0) (Real.sqrt_nonneg _)
        linarith only [hr7, h1]
      exact ⟨hr5.1, hr5.2.1, hf_bar, hlo_v, hr6.2,
        hctx.nonneg_T _ (hctx.τ_mem s (Icc_subset_Icc_right hs1e hs)) _⟩
    · -- (N4) Depth observation
      have hWc : Continuous (profW ν (y.β s)) :=
        (hode_all ν hνI (y.β s)
          ((le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans (hβ_aux s hs))).2.2.continuous
      exact static_N4_depth_obs hχ hWc (Real.exp_pos _) hP0
    · -- (N5) Reference fuel & `|yh + v| / B ≤ Nn (1 + d) / B` on `[0, bh]`
      refine ⟨hSt.2.2.2.1.trans (mul_le_mul_of_nonneg_right hNn_stat_le hP0.le),
        hSt.2.2.2.2.trans hNn_stat_le, fun x hx _ => ?_⟩
      have hd0 : 0 ≤ refDepth ν (y.β s) x := hSt.1.2.2.2.2.2.2.2 x hx.1
      have hB0 : 0 < (y.state s).B ρ := lt_of_lt_of_le (mul_pos hcB0 (Real.rpow_pos_of_pos hβ0 _)) (hB_lo_all s hs).1
      have hyh_le : |(y.state s).yh ν x| ≤ 16 + refDepth ν (y.β s) x := by
        have h14 := hSt.1.2.2.2.2.2.2.1
        have hh := hhh_le s hs
        have hsp : sSup (profW ν (y.β s) '' Ici 0) - (y.state s).Wh =
            (sSup (profW ν (y.β s) '' Ici 0) - calW (y.β s)) - 2 * y.h s := by
          unfold ChartState.Wh; dsimp only [ChartTraj.state]; ring
        have hA : |sSup (profW ν (y.β s) '' Ici 0) - (y.state s).Wh| ≤ 16 := by
          rw [hsp]
          have htri := abs_sub (sSup (profW ν (y.β s) '' Ici 0) - calW (y.β s)) (2 * y.h s)
          rw [abs_mul, abs_two] at htri; linarith only [htri, h14, hh]
        have hyh_eq : (y.state s).yh ν x =
            (sSup (profW ν (y.β s) '' Ici 0) - (y.state s).Wh) - refDepth ν (y.β s) x := by
          unfold ChartState.yh refDepth; dsimp only [ChartTraj.state]; ring
        rw [hyh_eq]
        have htri := abs_sub (sSup (profW ν (y.β s) '' Ici 0) - (y.state s).Wh) (refDepth ν (y.β s) x)
        rw [abs_of_nonneg hd0] at htri; linarith only [htri, hA]
      have hv_le : |(y.state s).rawZv ν ρ T x| ≤ 1 + refDepth ν (y.β s) x := by
        rcases le_or_gt x (cutPoint (-C.Kc) ((y.state s).P ν)) with hle | hgt
        · have hr1 := hR1_all s hs x ⟨hx.1, hle⟩
          have hsm := (hΔ_le_small s hs).2.1
          nlinarith only [hr1, hsm, hd0]
        · have hx_strip : x ∈ stripSet ((y.state s).P ν) C.M := by
            have hlogP0 : 0 ≤ Real.log ((y.state s).P ν) := Real.log_nonneg (by linarith only [hP8])
            refine ⟨hx.1, ?_⟩
            rw [abs_le]
            have hlo : -C.Kc * Real.log ((y.state s).P ν) ≤ etaCoord ((y.state s).P ν) x := by
              unfold etaCoord; have h1 := hgt.le; unfold cutPoint at h1
              have := (div_le_iff₀ hP0).mp (show (-C.Kc * Real.log ((y.state s).P ν) - innerC0) / (y.state s).P ν ≤ x - 1 by linarith only [h1])
              linarith only [this, show (x - 1) * (y.state s).P ν = (y.state s).P ν * (x - 1) by ring]
            have hhi : etaCoord ((y.state s).P ν) x ≤ C.Kh * Real.log ((y.state s).P ν) := by
              unfold etaCoord; have h2 := hx.2; unfold cutPoint at h2
              have := (le_div_iff₀ hP0).mp (show x - 1 ≤ (C.Kh * Real.log ((y.state s).P ν) - innerC0) / (y.state s).P ν by linarith only [h2])
              linarith only [this, show (x - 1) * (y.state s).P ν = (y.state s).P ν * (x - 1) by ring]
            exact ⟨by nlinarith only [hlo, hKc_lt_M, hlogP0], by nlinarith only [hhi, hKh_lt_M, hlogP0]⟩
          have hv4 := hStripVal s hs x hx_strip
          have hsm := (hΔ_le_small s hs).1
          linarith only [hv4, hsm, hd0, abs_nonneg ((y.state s).rawZu ν ρ F x)]
      have hnum : |(y.state s).yh ν x + (y.state s).rawZv ν ρ T x| ≤
          Nn.eval ((y.state s).a ν) * (1 + refDepth ν (y.β s) x) := by
        have htri := abs_add_le ((y.state s).yh ν x) ((y.state s).rawZv ν ρ T x)
        nlinarith only [htri, hyh_le, hv_le, h20_le, hd0]
      exact div_le_div_of_nonneg_right hnum hB0.le
  · -- (2) Upper barrier `(R6)` at `flatEll C.R`
    exact fun s hs => (hR6_all s hs).1
  · -- (3) Wider strip and `4 Ξ` hot bounds
    intro s hs; dsimp only
    have hSt := hStat (y.β s) (hβ_stat s hs)
    have ha50k : 50000 ≤ (y.state s).a ν := hSt.1.2.2.2.2.2.1
    have ha0 : 0 ≤ (y.state s).a ν := by linarith only [ha50k]
    have hβ0 : 0 < y.β s := lt_of_lt_of_le (by norm_num) (hβreg_gt2.trans (hβge s hs))
    have hΔ0 : 0 ≤ deltaScale M₀ ρ ((y.state s).a ν) (y.β s) :=
      mul_nonneg (M₀.eval_nonneg ha0) (Real.rpow_nonneg hβ0.le _)
    have hδ0 : 0 ≤ Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) :=
      mul_nonneg (Nδ.eval_nonneg ha0) hΔ0
    have h20_le : 20 ≤ Nn.eval ((y.state s).a ν) := by
      have := PosPoly.eval_le_maxPoly_right ((Nn_stat.maxPoly Ndep_eff).maxPoly Ncg) (PosPoly.const 20 (by norm_num)) ha0
      rwa [PosPoly.eval_const] at this
    refine ⟨fun x hx => (hStripVal s hs x hx).trans (mul_le_mul_of_nonneg_right (by linarith only [h20_le]) hΔ0),
      fun x hx => ?_⟩
    have hXi0 : 0 ≤ (y.state s).Xi ρ C.R := div_nonneg C.hR_pos.le (Real.exp_pos _).le
    have hx8 : x ∈ Icc (cutPoint C.Kh ((y.state s).P ν)) (8 * (y.state s).Xi ρ C.R) := ⟨hx.1, by linarith only [hx.2, hXi0]⟩
    have hr5 := hR5_all s hs x hx8
    have hr6 := (hR6_all s hs).2 x hx
    have hr7 := hR7_all s hs x hx
    refine ⟨hr5.1, hr5.2.1, ?_, hr6.1⟩
    have h1 : 1 * (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) *
        √(x / cutPoint C.Kh ((y.state s).P ν)) ≤
        Nn.eval ((y.state s).a ν) * (Nδ.eval ((y.state s).a ν) *
          deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) * √(x / cutPoint C.Kh ((y.state s).P ν)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [h20_le]) hδ0) (Real.sqrt_nonneg _)
    linarith only [hr7, h1]
  · -- (4) Initial cold, strip, and three S1 hot derivative bounds at `s₀`
    refine ⟨fun x hx => ?_, fun x hx => ?_, ?_⟩
    · dsimp only
      have h := hInit_cold x hx
      rw [← hyβ₀] at h; exact ⟨h.2.1, h.2.2⟩
    · have h := hInit_strip x hx
      rwa [← hyβ₀] at h
    · dsimp only
      rw [hyβ₀]
      exact hInit_hot
  · -- (5) `(R3)` cold dilation bounds on `[0, cutPoint (-C.Kc) P]`
    intro s hs x hx
    exact ⟨(hR3_all s hs x hx).2.1, (hR3_all s hs x hx).2.2⟩

end ThermoBlowup.Dyn.Final.C
