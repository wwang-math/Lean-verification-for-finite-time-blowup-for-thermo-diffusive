import ThermoBlowup.FinalTheoremA
import ThermoBlowup.DatumPersist
import ThermoBlowup.RemainingTime

/-!
# Theorem `rc9:main` with its corollaries, in the form of the paper

`FinZ2a.shooting_family_of_final` proves the shooting argument, but its conclusion does not say which datum is used.
This file repeats that proof with a more precise conclusion (`shooting_family_full`): the data are the data `D(α(θ))` of
`(rc9:datum)`, and along the trapped trajectory `K(s)` converges, the temperature at the origin has the expansion of
Corollary `evo:origin`, and the terminal temperature has the expansion of Corollary `evo:terminal`.

* `partVII_general`: the statements of Part VII for every cutoff radius, cutoff function and range `[K_-, K_+]`;
* `rc9_main_full_statement`, **`rc9_main_full`**: Theorem `rc9:main`, Corollary `evo:origin`, Corollary `evo:terminal`
  and Proposition `ct20:intervals` for one and the same selected solution with the datum `D(α(θ*))`, `θ* ∈ [−1, 1]⁴`;
  the physical time is the integral of `λ²`, and the blowup set is exactly `{0}`. The statement also contains the
  description of the datum (`DatumShape.DatumForm`) and of the solution in the chart (`DatumShape.KeepsForm`) from the
  subsection "Fuel and temperature in the selected datum".
-/

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ThermoBlowup.Dyn.Final

open ThermoBlowup ThermoBlowup.Dyn
open ThermoBlowup.Dyn.DatumShape (DatumForm KeepsForm datum_description keepsForm_of_regional)

/-! ### 1. Local helpers (matching `DynStmtR7`) -/

private lemma calWdot_pos_of_one_lt' {β : ℝ} (hβ : 1 < β) : 0 < calWdot β := by
  unfold calWdot
  have hlog : 0 < Real.log β := Real.log_pos hβ
  positivity

private lemma uniqueDiffWithinAt_chartDom' {smax : EReal} {t : ℝ}
    (ht0 : 0 ≤ t) (ht : (t : EReal) < smax) :
    UniqueDiffWithinAt ℝ {r : ℝ | 0 ≤ r ∧ (r : EReal) < smax} t := by
  have hopen : IsOpen {r : ℝ | (r : EReal) < smax} :=
    isOpen_Iio.preimage continuous_coe_real_ereal
  have hmem : {r : ℝ | (r : EReal) < smax} ∈ 𝓝 t := hopen.mem_nhds ht
  have heq : {r : ℝ | 0 ≤ r ∧ (r : EReal) < smax} =
      Ici (0 : ℝ) ∩ {r : ℝ | (r : EReal) < smax} := by
    ext r; simp [mem_Ici]
  rw [heq]
  exact (uniqueDiffOn_Ici (0 : ℝ) t ht0).inter hmem

private lemma exactGaugeH3On_Icc_eq_exactGaugeH3' {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartTraj) (s₀ s₁ : ℝ) :
    ExactGaugeH3On PF ρ χ F T y (Icc s₀ s₁) s₀ s₁ = ExactGaugeH3 PF ρ χ F T y s₀ s₁ := rfl

/-! ### 2. Generalized shooting family from repaired Part VII statements (with `rc9_tubeimplies_statement''`) -/

set_option maxHeartbeats 4000000 in
/-- **Repaired final shooting-family construction** accepting the SEAMS S7, S8, & S12 statements
(`uc8_ambient_final_statement`, `uc8_familylemma_final_statement`, `rc9_tubeimplies_final_statement`,
`rc9_initialstate_final_statement`, `rc9_chart_above_statement`, `G.rc9_cont_at_threshold`) and
discharging both `rc9_physical_statement'` (via `rc9_physical_proved`) and scalar regularity
(via `Reg.scalars_C1`) unconditionally, uniformly over all `β₀ ≥ βstar` and
`K₀ ∈ [C.Kminus, C.Kplus]`. -/
theorem shooting_family_full {ν : ℝ} {ρ : ℕ}
    (hν1 : 2 / 3 < ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hpL : pExp ρ < ν⁻¹)
    {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (C : CutsData) (χ : ℝ → ℝ) (β_floor : ℝ)
    (hKh : 20 * (C.Jf + 2 * pExp ρ + 4) + 7 ≤ C.Kh)
    (hKin : 22 + 220 * (C.H + 10) ≤ C.Kin)
    (hχ : IsPhysCutoff C.R χ)
    (hK2 : CutsK2 PF C)
    (hProf : ProfileMainsecBounds PF C)
    (hPhase : fimiv7_phase_statement' PF ρ C χ)
    (hWeak : uc8_weak_statement' PF ρ C χ)
    (hAmp : uc8_amp_statement' PF ρ C χ)
    (hOut : uc8_outgoing_statement' PF ρ C χ)
    (hAmb : uc8_ambient_final_statement PF ρ C χ)
    (hFam : uc8_familylemma_final_statement PF ρ C χ)
    (hAdm : rc9_admissible_statement' PF ρ C χ)
    (hChart : rc9_chart_above_statement PF ρ C χ β_floor)
    (hCont : G.rc9_cont_at_threshold PF ρ C χ β_floor)
    (hTube : rc9_tubeimplies_final_statement PF ρ C χ)
    (hInit : rc9_initialstate_final_statement PF ρ C χ)
    (hOrig : evo_origin_statement' PF ρ C χ)
    (hTerm : evo_terminal_statement' PF ρ C χ) :
    ∃ (sc : ShootingConstants) (Nδ Nn : PosPoly) (Cstar S0 Ccap Cbd βstar : ℝ),
      sc.cuts = C ∧ 0 < Cstar ∧ 4 ≤ S0 ∧ 0 < Ccap ∧ 0 < Cbd ∧ βmin < βstar ∧
      ∀ (β₀ K₀ : ℝ), βstar ≤ β₀ → C.Kminus ≤ K₀ → K₀ ≤ C.Kplus →
        ∃ (hβ₀ : βmin ≤ β₀) (αOf : (Fin 4 → ℝ) → (Fin 4 → ℝ))
          (fw : BlowupFramework ν ρ) (y : (Fin 4 → ℝ) → ChartTraj),
          -- the parameter map `θ ↦ α(θ)` of `(uc8:theta)` and the datum `D(α(θ))`
          ContinuousOn αOf (cube 4) ∧
          (∀ θ ∈ cube 4,
            InAlphaRange ρ sc.M0 sc.Pf sc.Pamp (refA ν β₀) (refP ν β₀) β₀ (αOf θ)) ∧
          (∀ θ ∈ cube 4, fw.F₀ θ = familyF0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ) ∧
            fw.T₀ θ = familyT0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ)) ∧
          (∀ θ ∈ cube 4, (y θ).h 0 = familyH0 PF β₀ hβ₀ (αOf θ) ∧
            ∀ hβ : βmin ≤ (y θ).β 0,
              shootingY PF ρ χ sc (fw.F θ) (fw.T θ) ((y θ).state 0) hβ = θ) ∧
          fw.shoot.s₀ = 0 ∧
          fw.K₀ = K₀ ∧
          fw.β = (fun θ => (y θ).β) ∧
          fw.K = (fun θ => (y θ).K) ∧
          fw.τ = (fun θ => (y θ).τ) ∧
          (∀ θ ∈ cube 4, (y θ).β 0 = β₀ ∧ (y θ).K 0 = K₀ ∧ (y θ).τ 0 = 0) ∧
          (∀ θ ∈ cube 4, ∀ X, fw.F₀ θ X ≤ Cbd ∧ fw.T₀ θ X ≤ Cbd * ((y θ).state 0).Theta ρ) ∧
          (∀ θ ∈ cube 4, (∀ s ≥ fw.shoot.s₀, fw.shoot.tube θ s) →
            ∀ τinf : ℝ, Tendsto (y θ).τ atTop (𝓝 τinf) →
              (y θ).IsChartTrajOn' PF ρ χ βmin K₀ (τinf : EReal) (fw.F θ) (fw.T θ) 0 (Ici 0) ∧
              (∀ s ≥ 0, ∃ hβ : βmin ≤ (y θ).β s,
                TubeP1_P5On PF ρ χ sc (fw.F θ) (fw.T θ) (y θ) (Ici 0) s hβ) ∧
              (∀ s ≥ 0, RegionalHypH2 ν ρ C χ sc.M0 Nδ Nn Cstar S0 Ccap
                (fw.F θ) (fw.T θ) (y θ) 0 s) ∧
              (∀ s ≥ 0, β₀ ≤ (y θ).β s) ∧
              -- the time that remains until the blowup is `λ²/2a` to leading order
              Tendsto (fun s => (τinf - (y θ).τ s) * (2 * refA ν ((y θ).β s)) / ((y θ).state s).lam ρ ^ 2)
                atTop (𝓝 1) ∧
              -- Corollaries `evo:origin` and `evo:terminal` along the trapped trajectory
              ∃ Kinf : ℝ, 0 < Kinf ∧ Tendsto (y θ).K atTop (𝓝 Kinf) ∧
                Tendsto (fun τ => fw.T θ τ 0 - (Real.log (1 / (τinf - τ))) ^ (1 / (ρ : ℝ)))
                  (𝓝[<] τinf) (𝓝 (-Kinf)) ∧
                (∀ r > 0, ∃ M : ℝ, ∀ τ ∈ Ico 0 τinf, ∀ X : ℝ, r ≤ |X| → |fw.T θ τ X| ≤ M) ∧
                ∃ Tstar : ℝ → ℝ,
                  (∀ X : ℝ, X ≠ 0 → Tendsto (fun τ => fw.T θ τ X) (𝓝[<] τinf) (𝓝 (Tstar X))) ∧
                  Tendsto (fun X => Tstar X - (Real.log (1 / |X| ^ 2)) ^ (1 / (ρ : ℝ)))
                    (𝓝[≠] 0) (𝓝 0) ∧
                  Tendsto (fun X =>
                    let U := Real.log (1 / |X| ^ 2)
                    Tstar X ^ ρ -
                      (U + (2 / pExp ρ) * Real.log U + 2 * Real.log (Real.log U) +
                        Real.log (2 * ν * ((ρ : ℝ) * Kinf / pExp ρ) ^ 2)))
                    (𝓝[≠] 0) (𝓝 0)) := by
  have hν0 : 0 < ν := by linarith
  have hν23 : 2 / 3 ≤ ν := hν1.le
  have hρ1 : (1 : ℝ) < (ρ : ℝ) := by
    have : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
    linarith
  have hp1 : 1 < pExp ρ := one_lt_pExp hρ1
  have hp2 : pExp ρ ≤ 2 := by
    unfold pExp
    have hρ2 : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hpm1_pos : 0 < pExp ρ - 1 := sub_pos.mpr hp1
  have hCH_ge2 : (2 : ℝ) ≤ C.H := by linarith [C.hH]
  -- Extract profile & independent polynomials BEFORE choosing any tube constants
  obtain ⟨Ncent, βcent, hMainsec⟩ := (profileMainsecBounds_iff PF C).mp hProf
  have hProf' := hMainsec.2
  obtain ⟨Nh, _Nb, Nem, _Nς, hPhase'⟩ := hPhase hχ
  obtain ⟨Ns, hWeak'⟩ := hWeak hν1 hν2 hρ hpL hχ
  obtain ⟨Na, hAmp'⟩ := hAmp hν1 hν2 hρ hpL hχ
  obtain ⟨Nf, NX, hAmb'⟩ := hAmb hν1 hν2 hρ hpL hχ
  -- **Step (i)**: choose `Pamp` and `Ps`
  let Pamp : PosPoly :=
    PosPoly.add (PosPoly.const 2 (by norm_num)) ((PosPoly.const 4 (by norm_num)).mul Ncent)
  have hPamp1 : 1 ≤ Pamp.coeff 0 := by
    change 1 ≤ (PosPoly.const 2 (by norm_num)).coeff 0 +
      ((PosPoly.const 4 (by norm_num)).mul Ncent).coeff 0
    have hnn := ((PosPoly.const 4 (by norm_num)).mul Ncent).nonneg 0
    simp only [PosPoly.const, ↓reduceIte] at hnn ⊢
    linarith
  let cp : ℝ := 8 / (pExp ρ - 1)
  have hcp_pos : 0 < cp := div_pos (by norm_num) hpm1_pos
  let Ps : PosPoly :=
    PosPoly.add (PosPoly.const 2 (by norm_num))
      (PosPoly.add ((PosPoly.const 4 (by norm_num)).mul Ncent)
        ((PosPoly.const cp hcp_pos).mul (Na.mul Pamp)))
  have hPs1 : 1 ≤ Ps.coeff 0 := by
    change 1 ≤ (PosPoly.const 2 (by norm_num)).coeff 0 +
      (PosPoly.add ((PosPoly.const 4 (by norm_num)).mul Ncent)
        ((PosPoly.const cp hcp_pos).mul (Na.mul Pamp))).coeff 0
    have hnn := (PosPoly.add ((PosPoly.const 4 (by norm_num)).mul Ncent)
      ((PosPoly.const cp hcp_pos).mul (Na.mul Pamp))).nonneg 0
    simp only [PosPoly.const, ↓reduceIte] at hnn ⊢
    linarith
  have hStep_i_cent : ∀ a ≥ 0, Ncent.eval a * (Ps.recip a + Pamp.recip a) ≤ 1 / 2 := by
    intro a ha
    have hPamp_ge : 4 * Ncent.eval a ≤ Pamp.eval a := by
      simp only [Pamp, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]
      linarith
    have hPs_ge : 4 * Ncent.eval a ≤ Ps.eval a := by
      simp only [Ps, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]
      have h1 : 0 ≤ cp * (Na.eval a * Pamp.eval a) :=
        mul_nonneg hcp_pos.le (mul_nonneg (Na.eval_pos ha).le (Pamp.eval_pos ha).le)
      linarith
    have h1 : Ncent.eval a * Pamp.recip a ≤ 1 / 4 := by
      unfold PosPoly.recip
      rw [← div_eq_mul_inv, div_le_iff₀ (Pamp.eval_pos ha)]
      linarith
    have h2 : Ncent.eval a * Ps.recip a ≤ 1 / 4 := by
      unfold PosPoly.recip
      rw [← div_eq_mul_inv, div_le_iff₀ (Ps.eval_pos ha)]
      linarith
    linarith
  have hStep_i_amp : ∀ a ≥ 1, Na.eval a * Ps.recip a ≤ (pExp ρ - 1) / 8 * Pamp.recip a := by
    intro a ha1
    have ha : 0 ≤ a := by linarith
    have hPs_ge : cp * (Na.eval a * Pamp.eval a) ≤ Ps.eval a := by
      simp only [Ps, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]
      have h1 : 0 ≤ 4 * Ncent.eval a := mul_nonneg (by norm_num) (Ncent.eval_pos ha).le
      linarith
    have hPs_pos : 0 < Ps.eval a := Ps.eval_pos ha
    have hPamp_pos : 0 < Pamp.eval a := Pamp.eval_pos ha
    unfold PosPoly.recip
    rw [← div_eq_mul_inv, div_le_iff₀ hPs_pos]
    have hcp_mul : (pExp ρ - 1) / 8 * cp = 1 := by unfold cp; field_simp
    calc Na.eval a = 1 * Na.eval a := (one_mul _).symm
      _ = ((pExp ρ - 1) / 8 * cp) * Na.eval a := by rw [hcp_mul]
      _ = ((pExp ρ - 1) / 8 * (Pamp.eval a)⁻¹) * (cp * (Na.eval a * Pamp.eval a)) := by
          field_simp
      _ ≤ ((pExp ρ - 1) / 8 * (Pamp.eval a)⁻¹) * Ps.eval a :=
          mul_le_mul_of_nonneg_left hPs_ge (by positivity)
  -- **Step (ii)**: choose `M0`
  let M0 : PosPoly :=
    PosPoly.add (PosPoly.const 1 one_pos) ((PosPoly.const 8 (by norm_num)).mul (Ns.mul Ps))
  have hM0_ge1 : ∀ a ≥ 0, 1 ≤ M0.eval a := by
    intro a ha
    simp only [M0, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]
    have h1 : 0 ≤ 8 * (Ns.eval a * Ps.eval a) :=
      mul_nonneg (by norm_num) (mul_nonneg (Ns.eval_pos ha).le (Ps.eval_pos ha).le)
    linarith
  have hStep_ii : ∀ a ≥ 1, 8 * Ns.eval a ≤ a ^ 2 * M0.eval a * Ps.recip a := by
    intro a ha1
    have ha : 0 ≤ a := by linarith
    have ha2 : 1 ≤ a ^ 2 := by nlinarith
    have hM_ge : 8 * (Ns.eval a * Ps.eval a) ≤ M0.eval a := by
      simp only [M0, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]
      linarith
    have hPs_pos : 0 < Ps.eval a := Ps.eval_pos ha
    unfold PosPoly.recip
    rw [← div_eq_mul_inv, le_div_iff₀ hPs_pos]
    have hmul : 8 * (Ns.eval a * Ps.eval a) ≤ a ^ 2 * M0.eval a := by
      calc 8 * (Ns.eval a * Ps.eval a) = 1 * (8 * (Ns.eval a * Ps.eval a)) := (one_mul _).symm
        _ ≤ a ^ 2 * M0.eval a :=
            mul_le_mul ha2 hM_ge
              (mul_nonneg (by norm_num) (mul_nonneg (Ns.eval_pos ha).le hPs_pos.le))
              (by positivity)
    linarith
  -- **Step (iii)**: choose `Pf`
  let Pf : PosPoly :=
    PosPoly.add (PosPoly.const 1 one_pos)
      ((PosPoly.const 4 (by norm_num)).mul (PosPoly.add Nf Ncent))
  have hPf1 : 1 ≤ Pf.coeff 0 := by
    change 1 ≤ (PosPoly.const 1 one_pos).coeff 0 +
      ((PosPoly.const 4 (by norm_num)).mul (PosPoly.add Nf Ncent)).coeff 0
    have hnn := ((PosPoly.const 4 (by norm_num)).mul (PosPoly.add Nf Ncent)).nonneg 0
    simp only [PosPoly.const, ↓reduceIte] at hnn ⊢
    linarith
  have hStep_iii : ∀ a ≥ 0, Nf.eval a * Pf.recip a ≤ 1 / 4 := by
    intro a ha
    have hPf_ge : 4 * Nf.eval a ≤ Pf.eval a := by
      simp only [Pf, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]
      have h1 : 0 ≤ Ncent.eval a := (Ncent.eval_pos ha).le
      linarith
    unfold PosPoly.recip
    rw [← div_eq_mul_inv, div_le_iff₀ (Pf.eval_pos ha)]
    linarith
  have hStep_iii_cent : ∀ a ≥ 0, Ncent.eval a * Pf.recip a ≤ 1 / 4 := by
    intro a ha
    have hPf_ge : 4 * Ncent.eval a ≤ Pf.eval a := by
      simp only [Pf, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]
      have h1 : 0 ≤ Nf.eval a := (Nf.eval_pos ha).le
      linarith
    unfold PosPoly.recip
    rw [← div_eq_mul_inv, div_le_iff₀ (Pf.eval_pos ha)]
    linarith
  -- **Step (iv)**: choose `Nc` and `Ng`
  let Nc : PosPoly :=
    PosPoly.add (PosPoly.linear 4 4 (by norm_num) (by norm_num))
      ((PosPoly.const 2 (by norm_num)).mul Nh)
  have hStep_iv_Nc : ∀ a ≥ 0, 2 * a + Nh.eval a + 1 < (1 / 2) * Nc.eval a := by
    intro a _
    simp only [Nc, PosPoly.eval_add, PosPoly.eval_linear, PosPoly.eval_mul, PosPoly.eval_const]
    linarith
  have hStep_iv_Nc4 : ∀ a ≥ 0, 4 * a + 4 ≤ Nc.eval a := by
    intro a ha
    simp only [Nc, PosPoly.eval_add, PosPoly.eval_linear, PosPoly.eval_mul, PosPoly.eval_const]
    have hNh := (Nh.eval_pos ha).le
    linarith
  let Ng : PosPoly :=
    PosPoly.add Nc (PosPoly.linear 4 (8 * ((ρ : ℝ) * C.Kplus) ^ pExp ρ) (by norm_num)
      (by have : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp; positivity))
  have hStep_iv_Ng : ∀ a ≥ 0, Nc.eval a + 4 + 8 * a * ((ρ : ℝ) * C.Kplus) ^ pExp ρ ≤ Ng.eval a := by
    intro a _
    simp only [Ng, PosPoly.eval_add, PosPoly.eval_linear]
    linarith
  -- **Step (v)**: regional constants (including `Ncut`) from `rc9:tubeimplies` (final), then `Xstar`
  obtain ⟨CD, CP, CG, Nδ, Nn, Ncut, Cstar, S0, Ccap, βtube, hCstar, hS0, hCcap, _hβtube_min, hTube'⟩ :=
    hTube hν1 hν2 hρ hpL hKh hKin hχ hK2 Ncent βcent hMainsec M0 Pf Pamp Ps Nc Ng
      hPf1 hPamp1 hPs1 hStep_i_cent hStep_iv_Ng
  let C0poly : PosPoly :=
    PosPoly.add (PosPoly.const 6 (by norm_num)) ((PosPoly.const 3 (by norm_num)).mul CD)
  let Xstar : PosPoly :=
    PosPoly.add (PosPoly.const 1 one_pos) ((PosPoly.const 2 (by norm_num)).mul (NX.mul C0poly))
  have hXstar1 : 1 ≤ Xstar.coeff 0 := by
    change 1 ≤ (PosPoly.const 1 one_pos).coeff 0 +
      ((PosPoly.const 2 (by norm_num)).mul (NX.mul C0poly)).coeff 0
    have hnn := ((PosPoly.const 2 (by norm_num)).mul (NX.mul C0poly)).nonneg 0
    simp only [PosPoly.const, ↓reduceIte] at hnn ⊢
    linarith
  let sc : ShootingConstants :=
    ⟨C, Pamp, Ps, M0, Pf, Nc, Ng, CD, CP, CG, Xstar, hPamp1, hPs1, hPf1⟩
  let sp : SharpTubeParams := sc.toSharpParams
  let tp : CoarseTubeParams :=
    ⟨CD, PosPoly.const 1 one_pos, CP, PosPoly.const 1 one_pos,
     PosPoly.const 1 one_pos, PosPoly.const 1 one_pos, Xstar⟩
  have hfrakC0_eq : ∀ a, sp.frakC0 a = C0poly.eval a := by
    intro a
    simp only [sp, sc, ShootingConstants.toSharpParams, SharpTubeParams.frakC0, C0poly,
      PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]
    ring
  have hXstar_eq : ∀ a, Xstar.eval a = 1 + 2 * NX.eval a * sp.frakC0 a := by
    intro a
    rw [hfrakC0_eq a]
    simp only [Xstar, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]
    ring
  -- Obtain thresholds from every primed Part VII statement
  obtain ⟨ϑh, βphase, hϑh_lim, _hβphase_min, hPhase''⟩ :=
    hPhase' M0 Ng Nδ Nn Cstar S0 Ccap tp hCstar hS0 hCcap
  obtain ⟨_ϑc, βweak, _hϑc_cont, _hϑc_nn, _hϑc_lim, _hβweak_min, hWeak''⟩ :=
    hWeak' M0 Ng Nδ Nn Cstar S0 Ccap C.H sp hCstar hS0 hCcap hCH_ge2
  obtain ⟨_ϑa, βamp, _hϑa_lim, _hβamp_min, hAmp''⟩ :=
    hAmp' M0 Ng Nδ Nn Cstar S0 Ccap C.H sp hCstar hS0 hCcap hCH_ge2
  obtain ⟨βout, _hβout_min, hOut'⟩ :=
    hOut hν1 hν2 hρ hpL hχ M0 Ng Nδ Nn Cstar S0 Ccap C.H sp hCstar hS0 hCcap hCH_ge2
  obtain ⟨_Nb_fam, _Ninit_fam, βfam, _hβfam_min, hFam'⟩ :=
    hFam hν1 hν2 hρ hpL hχ M0 Pf Pamp hPf1 hPamp1
  obtain ⟨Cbd_adm, _N_adm, _Ninit_adm, _Np_adm, βadm, hCbd_adm, _hβadm_min, hAdm'⟩ :=
    hAdm hν1 hν2 hρ hpL hχ hK2 M0 Pf Pamp hPf1 hPamp1
  obtain ⟨Ninit_init, βinit, _hβinit_min, hInit'⟩ :=
    hInit hν1 hν2 hρ hpL hχ hK2 Ncent βcent hMainsec sc rfl
      hStep_i_cent hStep_iii_cent hStep_iv_Nc4 hXstar1
  obtain ⟨ϑo, _η_amb, _Ntube_amb, βamb, hϑo_lim, _hη_amb, _hβamb_min, hAmb''⟩ :=
    hAmb' M0 Ng Nδ Nn Ncut Ninit_init Cstar S0 Ccap C.H sp hCstar hS0 hCcap hCH_ge2
  obtain ⟨βreg, ha_C1, _, hP_C1, hda_pos, -⟩ :=
    Reg.scalars_C1 (show ν ∈ Icc (1 / 2 : ℝ) 1 from ⟨by linarith, hν2.le⟩)
  obtain ⟨βch, hβch_max, hβch_prop, hChart'⟩ :=
    hChart hν1 hν2 hρ hpL hχ hK2 M0 Pf Pamp hPf1 hPamp1
  have hβch_min : βmin ≤ βch := le_trans ((le_max_left _ _).trans (le_max_left _ _)) hβch_max.le
  have hβch_min_lt : βmin < βch := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hβch_max
  have hβch_one : 1 ≤ βch := le_trans ((le_max_right _ _).trans (le_max_left _ _)) hβch_max.le
  have hβch_floor : β_floor < βch := lt_of_le_of_lt (le_max_right _ _) hβch_max
  obtain ⟨βorig, _hβorig_min, hOrig'⟩ :=
    hOrig hν1 hν2 hρ hpL hχ sc Nδ Nn Cstar S0 Ccap rfl hCstar hS0 hCcap
  obtain ⟨βterm, _hβterm_min, hTerm'⟩ :=
    hTerm hν1 hν2 hρ hpL hχ sc Nδ Nn Cstar S0 Ccap rfl hCstar hS0 hCcap
  -- **Step (vi)**: choose `βstar` independent of `(β₀, K₀)`
  have h1 : ∀ᶠ β in atTop, ϑo β * sp.frakC (refA ν β) ≤ 1 / 4 :=
    hϑo_lim.eventually (Iic_mem_nhds (by norm_num))
  have h2 : ∀ᶠ β in atTop,
      ϑh β * (tp.CD.eval (refA ν β) + tp.Qstar.eval (refA ν β) + tp.K.eval (refA ν β)) ≤ 1 / 2 :=
    hϑh_lim.eventually (Iic_mem_nhds (by norm_num))
  have h3 : ∀ᶠ β in atTop, (Nem.mul Ng).eval (3 * Real.log β) * β ^ (-(1 : ℝ)) ≤ 1 / 4 :=
    ((Nem.mul Ng).tendsto_eval_three_log_mul_rpow_neg one_pos).eventually (Iic_mem_nhds (by norm_num))
  have h4 : ∀ᶠ β in atTop,
      (Nem.mul Ncent).eval (3 * Real.log β) * β ^ (-(ν⁻¹ - pExp ρ + 1)) ≤ 1 / 4 :=
    ((Nem.mul Ncent).tendsto_eval_three_log_mul_rpow_neg (by linarith)).eventually
      (Iic_mem_nhds (by norm_num))
  have h5 : ∀ᶠ β in atTop, Ng.eval (3 * Real.log β) * β ^ (-(pExp ρ - 1)) ≤ 1 :=
    (Ng.tendsto_eval_three_log_mul_rpow_neg hpm1_pos).eventually (Iic_mem_nhds one_pos)
  have h6 : ∀ᶠ β in atTop, M0.eval (3 * Real.log β) * β ^ (-(pExp ρ - 1)) ≤ 1 / 16 :=
    (M0.tendsto_eval_three_log_mul_rpow_neg hpm1_pos).eventually (Iic_mem_nhds (by norm_num))
  have h7 : ∀ᶠ β in atTop, Ps.eval (3 * Real.log β) * β ^ (-(7 : ℝ)) ≤ 3 / 4 :=
    (Ps.tendsto_eval_three_log_mul_rpow_neg (by norm_num : (0 : ℝ) < 7)).eventually
      (Iic_mem_nhds (by norm_num))
  have hall := h1.and (h2.and (h3.and (h4.and (h5.and (h6.and h7)))))
  rw [eventually_atTop] at hall
  obtain ⟨βasy, hβasy⟩ := hall
  let βstar : ℝ :=
    max (max (max (max βmin βcent) (max βphase βweak))
      (max (max βamp βout) (max βfam βadm)))
      (max (max (max βinit βamb) (max (βreg + 1) (βch + 1)))
        (max (max βtube βorig) (max βterm (max βasy 2))))
  have hβs_min : βmin ≤ βstar := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) (le_max_left _ _))
  have hβs_cent : βcent ≤ βstar := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) (le_max_left _ _))
  have hβs_phase : βphase ≤ βstar := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) (le_max_left _ _))
  have hβs_weak : βweak ≤ βstar := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) (le_max_left _ _))
  have hβs_amp : βamp ≤ βstar := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_right _ _) (le_max_left _ _))
  have hβs_out : βout ≤ βstar := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_right _ _) (le_max_left _ _))
  have hβs_fam : βfam ≤ βstar := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_right _ _) (le_max_left _ _))
  have hβs_adm : βadm ≤ βstar := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_trans (le_max_right _ _) (le_max_left _ _))
  have hβs_init : βinit ≤ βstar := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) (le_max_right _ _))
  have hβs_amb : βamb ≤ βstar := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) (le_max_right _ _))
  have hβs_reg : βreg < βstar := by
    have h1' : βreg + 1 ≤ βstar := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_trans (le_max_left _ _) (le_max_right _ _))
    linarith
  have hβs_ch : βch < βstar := by
    have h1' : βch + 1 ≤ βstar := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
      (le_trans (le_max_left _ _) (le_max_right _ _))
    linarith
  have hβs_tube : βtube ≤ βstar := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_right _ _) (le_max_right _ _))
  have hβs_orig : βorig ≤ βstar := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_right _ _) (le_max_right _ _))
  have hβs_term : βterm ≤ βstar := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_right _ _) (le_max_right _ _))
  have hβs_asy : βasy ≤ βstar := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hβs_two : 2 ≤ βstar := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hβs_gt_min : βmin < βstar := lt_trans hβch_min_lt hβs_ch
  refine ⟨sc, Nδ, Nn, Cstar, S0, Ccap, Cbd_adm, βstar,
    rfl, hCstar, hS0, hCcap, hCbd_adm, hβs_gt_min, ?_⟩
  -- Now work uniformly for arbitrary `β₀ ≥ βstar`, `K₀ ∈ [C.Kminus, C.Kplus]`
  intro β₀ K₀ hβ₀_star hK₀_lo hK₀_hi
  have hβ₀_min : βmin ≤ β₀ := le_trans hβs_min hβ₀_star
  have hβ₀_cent : βcent ≤ β₀ := le_trans hβs_cent hβ₀_star
  have hβ₀_phase : βphase ≤ β₀ := le_trans hβs_phase hβ₀_star
  have hβ₀_weak : βweak ≤ β₀ := le_trans hβs_weak hβ₀_star
  have hβ₀_amp : βamp ≤ β₀ := le_trans hβs_amp hβ₀_star
  have hβ₀_out : βout ≤ β₀ := le_trans hβs_out hβ₀_star
  have hβ₀_fam : βfam ≤ β₀ := le_trans hβs_fam hβ₀_star
  have hβ₀_adm : βadm ≤ β₀ := le_trans hβs_adm hβ₀_star
  have hβ₀_init : βinit ≤ β₀ := le_trans hβs_init hβ₀_star
  have hβ₀_amb : βamb ≤ β₀ := le_trans hβs_amb hβ₀_star
  have hβ₀_reg : βreg < β₀ := lt_of_lt_of_le hβs_reg hβ₀_star
  have hβ₀_ch : βch < β₀ := lt_of_lt_of_le hβs_ch hβ₀_star
  have hβ₀_tube : βtube ≤ β₀ := le_trans hβs_tube hβ₀_star
  have hβ₀_orig : βorig ≤ β₀ := le_trans hβs_orig hβ₀_star
  have hβ₀_term : βterm ≤ β₀ := le_trans hβs_term hβ₀_star
  have hβ₀_asy : βasy ≤ β₀ := le_trans hβs_asy hβ₀_star
  have hβ₀_two : 2 ≤ β₀ := le_trans hβs_two hβ₀_star
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le C.hKminus_pos hK₀_lo
  -- Obtain the inverted parameter map `αOf : cube 4 → Fin 4 → ℝ` from `uc8:familylemma'`
  obtain ⟨_, _, _, _, _, _hFam_box, αOf, _hαOf_lip, hαOf_cont, hαOf_range, hαOf_Y, _hαOf_uniq⟩ :=
    hFam' β₀ K₀ hβ₀_min hβ₀_fam hK₀_lo hK₀_hi
  let F₀ : (Fin 4 → ℝ) → ℝ → ℝ := fun θ => familyF0 PF ρ C χ β₀ K₀ hβ₀_min (αOf θ)
  let T₀ : (Fin 4 → ℝ) → ℝ → ℝ := fun θ => familyT0 PF ρ C χ β₀ K₀ hβ₀_min (αOf θ)
  have hαOf_Y_eq : ∀ θ ∈ cube 4,
      let Fconst := fun (_ : ℝ) X => familyF0 PF ρ C χ β₀ K₀ hβ₀_min (αOf θ) X
      let Tconst := fun (_ : ℝ) X => familyT0 PF ρ C χ β₀ K₀ hβ₀_min (αOf θ) X
      let y₀ := initStateOfAlpha PF β₀ K₀ hβ₀_min (αOf θ)
      let k₀ := pinFnAt wPin ν β₀
        (y₀.remRu PF ρ χ Fconst Tconst hβ₀_min) (y₀.remRv PF ρ χ Fconst Tconst hβ₀_min)
      let y₀m : ChartState := ⟨β₀, K₀, familyH0 PF β₀ hβ₀_min (αOf θ), k₀, 0⟩
      shootingY PF ρ χ sc Fconst Tconst y₀m hβ₀_min = θ := by
    intro θ hθ
    obtain ⟨e0, e1, e2, e3⟩ := hαOf_Y θ hθ
    funext i
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
    · exact e3
  -- Admissibility, initial caps, and `C_b^4` continuity of `D(α(θ))` from `rc9:admissible'`
  obtain ⟨hAdm_cont, hAdm_pt⟩ := hAdm' β₀ K₀ hβ₀_min hβ₀_adm hK₀_lo hK₀_hi
  have hdatum_F : ∀ θ ∈ cube 4, IsAdmissibleDatum (F₀ θ) := fun θ hθ =>
    (hAdm_pt (αOf θ) (hαOf_range θ hθ)).1
  have hdatum_T : ∀ θ ∈ cube 4, IsAdmissibleDatum (T₀ θ) := fun θ hθ =>
    (hAdm_pt (αOf θ) (hαOf_range θ hθ)).2.1
  have hdata_caps_init : ∀ θ ∈ cube 4, ∀ X,
      F₀ θ X ≤ Cbd_adm ∧ T₀ θ X ≤ Cbd_adm * (initStateOfAlpha PF β₀ K₀ hβ₀_min (αOf θ)).Theta ρ :=
    fun θ hθ => (hAdm_pt (αOf θ) (hαOf_range θ hθ)).2.2.1
  have hdata_cont : ∀ θ0 ∈ cube 4, ∀ ε > 0, ∃ δ > 0, ∀ θ ∈ cube 4, (∀ i, |θ i - θ0 i| < δ) →
      ∀ k ≤ 4, ∀ X : ℝ,
        |iteratedDeriv k (F₀ θ) X - iteratedDeriv k (F₀ θ0) X| < ε ∧
        |iteratedDeriv k (T₀ θ) X - iteratedDeriv k (T₀ θ0) X| < ε := by
    intro θ0 hθ0 ε hε
    obtain ⟨δ1, hδ1, hδ1_spec⟩ := hAdm_cont 4 (αOf θ0) (hαOf_range θ0 hθ0) ε hε
    have hcontAt : ContinuousWithinAt αOf (cube 4) θ0 := hαOf_cont θ0 hθ0
    rw [Metric.continuousWithinAt_iff] at hcontAt
    obtain ⟨δ, hδ, hδ_spec⟩ := hcontAt δ1 hδ1
    refine ⟨δ, hδ, fun θ hθ hθdist => ?_⟩
    have hdist : dist θ θ0 < δ := by
      rw [dist_pi_lt_iff hδ]
      intro i
      simpa [Real.dist_eq] using hθdist i
    have hαdist := hδ_spec hθ hdist
    refine hδ1_spec (αOf θ) (hαOf_range θ hθ) (fun i => ?_)
    have hi : dist (αOf θ i) (αOf θ0 i) < δ1 :=
      lt_of_le_of_lt (dist_le_pi_dist (αOf θ) (αOf θ0) i) hαdist
    simpa [Real.dist_eq] using hi
  -- Full parametric physical flow `(F θ, T θ)` on `[0, τmax θ)` from `rc9:physical'`
  obtain ⟨τmax, F, T, hParamPhys⟩ :=
    (rc9_physical_proved ν ρ hν0 hρ).2 F₀ T₀ (fun θ hθ => ⟨hdatum_F θ hθ, hdatum_T θ hθ⟩) hdata_cont
  have hPhys_sol : ∀ θ ∈ cube 4, IsFullPhysicalSol ν ρ (F₀ θ) (T₀ θ) (τmax θ) (F θ) (T θ) :=
    hParamPhys.1
  -- Unique maximal chart trajectories `y θ` on `[0, smax θ)` from `rc9:chart'`
  obtain ⟨smax, y, hChart_traj, hD_open, hcβ, hcK, hch, hck, hcτ, hcdh, hcdk⟩ :=
    hChart' β₀ K₀ hβ₀_min hβ₀_ch hK₀_lo hK₀_hi αOf hαOf_cont hαOf_range τmax F T hParamPhys
  let Dset : Set ((Fin 4 → ℝ) × ℝ) :=
    {p | p.1 ∈ cube 4 ∧ 0 ≤ p.2 ∧ (p.2 : EReal) < smax p.1}
  -- Continuity of all tube quantities on `Dset` from `rc9:cont` (`G.rc9_cont_at_threshold`)
  have hdenom_Dset : ∀ θ ∈ cube 4, ∀ s : ℝ, 0 ≤ s → (s : EReal) < smax θ →
      calWdot ((y θ).β s) < pExp ρ * ((y θ).state s).B ρ := by
    intro θ hθ s hs hlt
    have hdom_s := (hChart_traj θ hθ).2.2.2.2.2.2.2.1.1.1 s ⟨hs, hlt⟩
    have hβ_gt : βch < (y θ).β s := hdom_s.1
    have hK_lo_dom : K₀ / 4 < (y θ).K s := hdom_s.2.1
    have hK_hi_dom : (y θ).K s < 2 * K₀ := hdom_s.2.2.1
    have hK_lo : C.Kminus / 4 ≤ (y θ).K s := by linarith [hK_lo_dom, hK₀_lo]
    have hK_hi : (y θ).K s ≤ 2 * C.Kplus := by linarith [hK_hi_dom, hK₀_hi]
    have h2W := (hβch_prop ((y θ).β s) hβ_gt.le ((y θ).K s) ⟨hK_lo, hK_hi⟩).1
    have hWpos : 0 < calWdot ((y θ).β s) := calWdot_pos_of_one_lt' (lt_of_le_of_lt hβch_one hβ_gt)
    change calWdot ((y θ).β s) < pExp ρ * chartB ρ ((y θ).β s) ((y θ).K s)
    linarith
  obtain ⟨hcc, _hcdG, hcW, hcR, hcq, hca, hcz, _hcC1⟩ :=
    hCont hν1 hν2 hρ hpL hχ βch K₀ F₀ T₀ τmax smax F T y hβch_floor hParamPhys
      (fun θ hθ => (hChart_traj θ hθ).2.2.2.2.2.2.2.1) hdenom_Dset
      hcβ hcK hch hck hcτ hcdh hcdk
  -- Define `Y` and non-junk `φ` on `Dset`
  let Yfn : (Fin 4 → ℝ) → ℝ → (Fin 4 → ℝ) := fun θ s =>
    if hβ : βmin ≤ (y θ).β s then shootingY PF ρ χ sc (F θ) (T θ) ((y θ).state s) hβ else 0
  let φfn : (Fin 4 → ℝ) → ℝ → ℝ := fun θ s =>
    if hβ : βmin ≤ (y θ).β s then shootingPhiOn PF ρ χ sc (F θ) (T θ) (y θ) (Ici 0) s hβ else 2
  have hβ_ge_β0 : ∀ p ∈ Dset, β₀ ≤ (y p.1).β p.2 := fun p hp =>
    (hChart_traj p.1 hp.1).2.2.2.2.2.2.1 p.2 hp.2.1 hp.2.2
  have hβ_ge_min : ∀ p ∈ Dset, βmin ≤ (y p.1).β p.2 := fun p hp =>
    le_trans hβ₀_min (hβ_ge_β0 p hp)
  have hProf_on : ∀ p ∈ Dset,
      let β := (y p.1).β p.2
      let a := refA ν β
      let P := refP ν β
      1 ≤ a ∧ a ≤ 3 * Real.log β ∧ 0 ≤ refMu ν β ∧
      refMu ν β ≤ Ncent.eval a * β ^ (-ν⁻¹) ∧ β ≤ P ∧ 2 ≤ P ∧
      0 < deltaScale M0 ρ a β := by
    intro p hp
    have hβ0 : β₀ ≤ (y p.1).β p.2 := hβ_ge_β0 p hp
    have hβmin' : βmin ≤ (y p.1).β p.2 := le_trans hβ₀_min hβ0
    have hP := hProf' ((y p.1).β p.2) hβmin' (le_trans hβ₀_cent hβ0)
    have hβpos : 0 < (y p.1).β p.2 := by linarith [hβ₀_two]
    have ha_nn : 0 ≤ refA ν ((y p.1).β p.2) := by linarith [hP.1]
    exact ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2.1,
      mul_pos (M0.eval_pos ha_nn) (rpow_pos_of_pos hβpos _)⟩
  have hexists_ext : ∀ θ ∈ cube 4, ∀ s : ℝ, (s : EReal) < smax θ →
      ∃ s' : ℝ, s < s' ∧ (s' : EReal) < smax θ := by
    intro θ _ s hlt
    cases hsm : smax θ with
    | bot => rw [hsm] at hlt; exact absurd hlt not_lt_bot
    | top => exact ⟨s + 1, by linarith, EReal.coe_lt_top (s + 1)⟩
    | coe r =>
      rw [hsm, EReal.coe_lt_coe_iff] at hlt
      exact ⟨(s + r) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  have hChartCtx_of : ∀ θ ∈ cube 4, ∀ s₁ : ℝ, 0 < s₁ → (s₁ : EReal) < smax θ →
      ∃ τ' : ℝ, 0 < τ' ∧ (τ' : EReal) < τmax θ ∧
        (∀ t ∈ Icc 0 s₁, (y θ).τ t < τ') ∧
        ChartCtx ν ρ (F₀ θ) (T₀ θ) τ' (F θ) (T θ) (y θ) 0 s₁ := by
    intro θ hθ s₁ hs₁ hs₁_lt
    have hC := hChart_traj θ hθ
    have hP := hPhys_sol θ hθ
    have hsub : Icc 0 s₁ ⊆ {t | 0 ≤ t ∧ (t : EReal) < smax θ} := fun t ht =>
      ⟨ht.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ht.2) hs₁_lt⟩
    have hTraj' : (y θ).IsChartTrajOn' PF ρ χ βch K₀ (τmax θ) (F θ) (T θ) 0 (Icc 0 s₁) :=
      hC.2.2.2.2.2.2.2.1.mono hsub le_rfl
    have hcont_τ : ContinuousOn (y θ).τ (Icc 0 s₁) := hTraj'.1.2.2.2.2.2.2.1
    have hτ0 : ∀ t ∈ Icc 0 s₁, 0 ≤ (y θ).τ t := fun t ht => (hTraj'.1.1 t ht).2.2.2.2.2.1
    have hτlt : ∀ t ∈ Icc 0 s₁, ((y θ).τ t : EReal) < τmax θ := fun t ht =>
      (hTraj'.1.1 t ht).2.2.2.2.2.2
    obtain ⟨τ', hτ'_pos, hτ'_lt, hτ_lt'⟩ :=
      ChartCtx.exists_finite_tau_bound hs₁.le hcont_τ hτ0 hτlt
    have hsol' := hP.2.1 τ' hτ'_pos hτ'_lt
    have hpt' := hP.2.2.2.2.2.2.2.2.1
    have hdenom : ∀ t ∈ Icc 0 s₁, calWdot ((y θ).β t) < pExp ρ * ((y θ).state t).B ρ := by
      intro t ht
      have hdom_t := hTraj'.1.1 t ht
      have hβ_gt : βch < (y θ).β t := hdom_t.1
      have hK_lo : C.Kminus / 4 ≤ (y θ).K t := by
        have h1 : K₀ / 4 < (y θ).K t := hdom_t.2.1
        linarith
      have hK_hi : (y θ).K t ≤ 2 * C.Kplus := by
        have h2 : (y θ).K t < 2 * K₀ := hdom_t.2.2.1
        linarith
      have h2W := (hβch_prop ((y θ).β t) hβ_gt.le ((y θ).K t) ⟨hK_lo, hK_hi⟩).1
      have hWpos : 0 < calWdot ((y θ).β t) := calWdot_pos_of_one_lt' (lt_of_le_of_lt hβch_one hβ_gt)
      change calWdot ((y θ).β t) < pExp ρ * chartB ρ ((y θ).β t) ((y θ).K t)
      linarith
    have hctx : ChartCtx ν ρ (F₀ θ) (T₀ θ) τ' (F θ) (T θ) (y θ) 0 s₁ :=
      ChartCtx.of_isChartTrajOn' hs₁ hTraj' hsol'
        (fun τ hτ X => (hpt' τ hτ.1 (lt_trans (EReal.coe_lt_coe_iff.mpr hτ.2) hτ'_lt) X).1)
        (fun τ hτ X => (hpt' τ hτ.1 (lt_trans (EReal.coe_lt_coe_iff.mpr hτ.2) hτ'_lt) X).2.1)
        (fun τ hτ X => (hpt' τ hτ.1 (lt_trans (EReal.coe_lt_coe_iff.mpr hτ.2) hτ'_lt) X).2.2.1)
        (fun τ hτ X => (hpt' τ hτ.1 (lt_trans (EReal.coe_lt_coe_iff.mpr hτ.2) hτ'_lt) X).2.2.2.2)
        hτ_lt' hβch_one hK₀_pos hdenom
    exact ⟨τ', hτ'_pos, hτ'_lt, hτ_lt', hctx⟩
  have hDeriv_Icc_eq_Ici : ∀ θ ∈ cube 4, ∀ s₁ : ℝ, 0 < s₁ → (s₁ : EReal) < smax θ →
      ∀ t ∈ Icc 0 s₁,
        derivWithin (y θ).h (Icc 0 s₁) t = derivWithin (y θ).h (Ici 0) t ∧
        derivWithin (y θ).k (Icc 0 s₁) t = derivWithin (y θ).k (Ici 0) t ∧
        (y θ).cVelOn ν (Icc 0 s₁) t = (y θ).cVelOn ν (Ici 0) t := by
    intro θ hθ s₁ hs₁ hs₁_lt t ht
    have hC := hChart_traj θ hθ
    let dom := {r : ℝ | 0 ≤ r ∧ (r : EReal) < smax θ}
    have hsub : Icc 0 s₁ ⊆ dom := fun r hr =>
      ⟨hr.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hr.2) hs₁_lt⟩
    have ht_dom : t ∈ dom := hsub ht
    have huIcc : UniqueDiffWithinAt ℝ (Icc 0 s₁) t := uniqueDiffOn_Icc hs₁ t ht
    have huDom : UniqueDiffWithinAt ℝ dom t := uniqueDiffWithinAt_chartDom' ht.1 ht_dom.2
    obtain ⟨h', hh'⟩ := hC.2.2.2.2.2.2.2.1.1.2.2.2.2.2.2.2.2.2.1 t ht_dom
    have hβt : βmin ≤ (y θ).β t := hβ_ge_min (θ, t) ⟨hθ, ht_dom⟩
    have hk' := hC.2.2.2.2.2.2.2.1.1.2.2.2.2.2.2.2.2.2.2.1 t ht_dom hβt
    have hdh_eq : derivWithin (y θ).h (Icc 0 s₁) t = derivWithin (y θ).h (Ici 0) t := by
      rw [ChartTraj.derivWithin_eq_of_subset hh' hsub huIcc huDom]
      exact ChartTraj.derivWithin_chartDom_eq_Ici ht.1 ht_dom.2
    have hdk_eq : derivWithin (y θ).k (Icc 0 s₁) t = derivWithin (y θ).k (Ici 0) t := by
      rw [ChartTraj.derivWithin_eq_of_subset hk' hsub huIcc huDom]
      exact ChartTraj.derivWithin_chartDom_eq_Ici ht.1 ht_dom.2
    refine ⟨hdh_eq, hdk_eq, ?_⟩
    unfold ChartTraj.cVelOn
    rw [hdh_eq]
  -- Continuity of `a ∘ β`, `P ∘ β`, `Δ`, `Δ_♭`, `𝒮`, `Y`, `φ` on `Dset`
  have hca_cont : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => refA ν ((y p.1).β p.2)) Dset := by
    intro p hp
    have hβp : βreg < (y p.1).β p.2 := lt_of_lt_of_le hβ₀_reg (hβ_ge_β0 p hp)
    have hAt : ContinuousAt (refA ν) ((y p.1).β p.2) :=
      ha_C1.continuousOn.continuousAt (Ioi_mem_nhds hβp)
    exact hAt.tendsto.comp (hcβ p hp)
  have hcP_cont : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => refP ν ((y p.1).β p.2)) Dset := by
    intro p hp
    have hβp : βreg < (y p.1).β p.2 := lt_of_lt_of_le hβ₀_reg (hβ_ge_β0 p hp)
    have hAt : ContinuousAt (refP ν) ((y p.1).β p.2) :=
      hP_C1.continuousOn.continuousAt (Ioi_mem_nhds hβp)
    exact hAt.tendsto.comp (hcβ p hp)
  have hcΔ_cont : ContinuousOn
      (fun p : (Fin 4 → ℝ) × ℝ => deltaScale M0 ρ (refA ν ((y p.1).β p.2)) ((y p.1).β p.2)) Dset := by
    unfold deltaScale
    refine (M0.continuous_eval.comp_continuousOn hca_cont).mul ?_
    exact hcβ.rpow_const fun p hp => Or.inl (by linarith [hβ_ge_β0 p hp, hβ₀_two])
  have hcΔb_cont : ContinuousOn
      (fun p : (Fin 4 → ℝ) × ℝ =>
        deltaFlat ρ (refP ν ((y p.1).β p.2))
          (deltaScale M0 ρ (refA ν ((y p.1).β p.2)) ((y p.1).β p.2))) Dset := by
    unfold deltaFlat
    refine hcΔ_cont.mul ?_
    exact hcP_cont.rpow_const fun p hp => Or.inl (by linarith [(hProf_on p hp).2.2.2.2.2.1])
  have hcS_cont : ContinuousOn
      (fun p : (Fin 4 → ℝ) × ℝ =>
        ambientS (refP ν ((y p.1).β p.2))
          (deltaScale M0 ρ (refA ν ((y p.1).β p.2)) ((y p.1).β p.2))) Dset := by
    unfold ambientS
    exact hcΔ_cont.add (hcP_cont.mul (hcΔ_cont.pow 2))
  have hcontY : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => Yfn p.1 p.2) Dset := by
    rw [continuousOn_pi]
    intro i
    fin_cases i
    · have hc0 : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
          (if hβ : βmin ≤ (y p.1).β p.2 then
            ((y p.1).state p.2).frameA PF ρ χ (F p.1) (T p.1) hβ .frame1 else 0) /
          deltaFlat ρ (refP ν ((y p.1).β p.2))
            (deltaScale M0 ρ (refA ν ((y p.1).β p.2)) ((y p.1).β p.2))) Dset :=
        (hca .frame1 (by simp [frameModes])).div hcΔb_cont fun p hp => by
          unfold deltaFlat
          have hP := (hProf_on p hp).2.2.2.2.2.1
          have hΔ := (hProf_on p hp).2.2.2.2.2.2
          exact (mul_pos hΔ (rpow_pos_of_pos (by linarith) _)).ne'
      refine hc0.congr fun p hp => ?_
      simp [Yfn, shootingY, ChartState.a, ChartState.P, ChartTraj.state, sc, hβ_ge_min p hp]
    · have hc1 : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
          (if hβ : βmin ≤ (y p.1).β p.2 then
            ((y p.1).state p.2).frameA PF ρ χ (F p.1) (T p.1) hβ .frame2 else 0) /
          deltaFlat ρ (refP ν ((y p.1).β p.2))
            (deltaScale M0 ρ (refA ν ((y p.1).β p.2)) ((y p.1).β p.2))) Dset :=
        (hca .frame2 (by simp [frameModes])).div hcΔb_cont fun p hp => by
          unfold deltaFlat
          have hP := (hProf_on p hp).2.2.2.2.2.1
          have hΔ := (hProf_on p hp).2.2.2.2.2.2
          exact (mul_pos hΔ (rpow_pos_of_pos (by linarith) _)).ne'
      refine hc1.congr fun p hp => ?_
      simp [Yfn, shootingY, ChartState.a, ChartState.P, ChartTraj.state, sc, hβ_ge_min p hp]
    · have hc2 : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
          Pf.eval (refA ν ((y p.1).β p.2)) *
            (refP ν ((y p.1).β p.2) *
              (if hβ : βmin ≤ (y p.1).β p.2 then
                ((y p.1).state p.2).fastZf PF ρ χ (F p.1) (T p.1) hβ else 0) /
              deltaScale M0 ρ (refA ν ((y p.1).β p.2)) ((y p.1).β p.2))) Dset :=
        (Pf.continuous_eval.comp_continuousOn hca_cont).mul
          ((hcP_cont.mul hcz).div hcΔ_cont fun p hp => (hProf_on p hp).2.2.2.2.2.2.ne')
      refine hc2.congr fun p hp => ?_
      simp [Yfn, shootingY, ChartState.a, ChartState.P, ChartTraj.state, sc, hβ_ge_min p hp]
    · have hc3 : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
          Pamp.eval (refA ν ((y p.1).β p.2)) *
            ((if hβ : βmin ≤ (y p.1).β p.2 then
                ((y p.1).state p.2).modeQ PF ρ χ (F p.1) (T p.1) hβ .amp else 0) /
              (refP ν ((y p.1).β p.2) *
                deltaScale M0 ρ (refA ν ((y p.1).β p.2)) ((y p.1).β p.2)))) Dset :=
        (Pamp.continuous_eval.comp_continuousOn hca_cont).mul
          ((hcq .amp).div (hcP_cont.mul hcΔ_cont) fun p hp => by
            have hP := (hProf_on p hp).2.2.2.2.2.1
            have hΔ := (hProf_on p hp).2.2.2.2.2.2
            exact (mul_pos (by linarith) hΔ).ne')
      refine hc3.congr fun p hp => ?_
      simp [Yfn, shootingY, ChartState.a, ChartState.P, ChartTraj.state, sc, hβ_ge_min p hp]
  have hcontφ : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ => φfn p.1 p.2) Dset := by
    have h1c : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
        |(y p.1).cVelOn ν (Ici 0) p.2| /
          (Nc.eval (refA ν ((y p.1).β p.2)) *
            deltaScale M0 ρ (refA ν ((y p.1).β p.2)) ((y p.1).β p.2))) Dset :=
      hcc.abs.div ((Nc.continuous_eval.comp_continuousOn hca_cont).mul hcΔ_cont) fun p hp =>
        (mul_pos (Nc.eval_pos (by linarith [(hProf_on p hp).1])) (hProf_on p hp).2.2.2.2.2.2).ne'
    have h2c : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
        (if hβ : βmin ≤ (y p.1).β p.2 then
          let ys := (y p.1).state p.2
          y0FnNorm (ys.a ν) (ys.P ν) C.M (profEvalE ν ((y p.1).β p.2))
            (ys.filtWu PF ρ χ (F p.1) (T p.1) hβ) (ys.filtWv PF ρ χ (F p.1) (T p.1) hβ)
        else 0) / deltaScale M0 ρ (refA ν ((y p.1).β p.2)) ((y p.1).β p.2)) Dset :=
      hcW.div hcΔ_cont fun p hp => (hProf_on p hp).2.2.2.2.2.2.ne'
    have h3c : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
        |(y p.1).k p.2| / deltaScale M0 ρ (refA ν ((y p.1).β p.2)) ((y p.1).β p.2)) Dset :=
      hck.abs.div hcΔ_cont fun p hp => (hProf_on p hp).2.2.2.2.2.2.ne'
    have h4c : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
        |derivWithin (y p.1).k (Ici 0) p.2| /
          deltaScale M0 ρ (refA ν ((y p.1).β p.2)) ((y p.1).β p.2)) Dset :=
      hcdk.abs.div hcΔ_cont fun p hp => (hProf_on p hp).2.2.2.2.2.2.ne'
    have h5c : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
        (if hβ : βmin ≤ (y p.1).β p.2 then
          let ys := (y p.1).state p.2
          x2Norm (ys.a ν)
            (ys.remRu PF ρ χ (F p.1) (T p.1) hβ) (ys.remRv PF ρ χ (F p.1) (T p.1) hβ)
        else 0) /
          (Xstar.eval (refA ν ((y p.1).β p.2)) *
            ambientS (refP ν ((y p.1).β p.2))
              (deltaScale M0 ρ (refA ν ((y p.1).β p.2)) ((y p.1).β p.2)))) Dset :=
      hcR.div ((Xstar.continuous_eval.comp_continuousOn hca_cont).mul hcS_cont) fun p hp => by
        have hP := (hProf_on p hp).2.2.2.2.2.1
        have hΔ := (hProf_on p hp).2.2.2.2.2.2
        have hS : 0 < ambientS (refP ν ((y p.1).β p.2))
            (deltaScale M0 ρ (refA ν ((y p.1).β p.2)) ((y p.1).β p.2)) := by
          unfold ambientS; positivity
        exact (mul_pos (Xstar.eval_pos (by linarith [(hProf_on p hp).1])) hS).ne'
    have h6c : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ =>
        Ps.eval (refA ν ((y p.1).β p.2)) *
          |(if hβ : βmin ≤ (y p.1).β p.2 then
              ((y p.1).state p.2).modeQ PF ρ χ (F p.1) (T p.1) hβ .weak else 0)| /
          (refP ν ((y p.1).β p.2) *
            deltaScale M0 ρ (refA ν ((y p.1).β p.2)) ((y p.1).β p.2))) Dset :=
      ((Ps.continuous_eval.comp_continuousOn hca_cont).mul (hcq .weak).abs).div
        (hcP_cont.mul hcΔ_cont) fun p hp => by
          have hP := (hProf_on p hp).2.2.2.2.2.1
          have hΔ := (hProf_on p hp).2.2.2.2.2.2
          exact (mul_pos (by linarith) hΔ).ne'
    have hmax_cont : ∀ {f g : ((Fin 4 → ℝ) × ℝ) → ℝ},
        ContinuousOn f Dset → ContinuousOn g Dset →
        ContinuousOn (fun p => max (f p) (g p)) Dset := by
      intro f g hf hg
      refine (((hf.add hg).add (hf.sub hg).abs).div_const 2).congr fun p _ => ?_
      change max (f p) (g p) = (f p + g p + |f p - g p|) / 2
      rcases le_total (f p) (g p) with h | h
      · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
    refine (hmax_cont h1c (hmax_cont h2c (hmax_cont h3c
      (hmax_cont h4c (hmax_cont h5c h6c))))).congr fun p hp => ?_
    simp [φfn, shootingPhiOn, ChartState.a, ChartState.P, ChartTraj.state, sc, hβ_ge_min p hp]
  -- Initial state helper from `rc9:initialstate'`
  have hInit_at : ∀ θ ∈ cube 4, ∀ hβ : βmin ≤ (y θ).β 0,
      let ys := (y θ).state 0
      let a₀ := ys.a ν
      let P₀ := ys.P ν
      let Δ₀ := deltaScale sc.M0 ρ a₀ ((y θ).β 0)
      let calS₀ := ambientS P₀ Δ₀
      let Wu := ys.filtWu PF ρ χ (F θ) (T θ) hβ
      let Wv := ys.filtWv PF ρ χ (F θ) (T θ) hβ
      let Ru := ys.remRu PF ρ χ (F θ) (T θ) hβ
      let Rv := ys.remRv PF ρ χ (F θ) (T θ) hβ
      y0FnNorm a₀ P₀ C.M (profEvalE ν ((y θ).β 0)) Wu Wv ≤ Δ₀ / 8 ∧
      |(y θ).k 0| ≤ Δ₀ / 8 ∧
      derivWithin (y θ).k (Ici 0) 0 = 0 ∧
      x2Norm a₀ Ru Rv ≤ (1 / 2) * sc.Xstar.eval a₀ * calS₀ ∧
      |ys.modeQ PF ρ χ (F θ) (T θ) hβ .weak| ≤ P₀ ^ (-C.H0) ∧
      shootingY PF ρ χ sc (F θ) (T θ) ys hβ = θ ∧
      |ys.b| ≤ (3 / 4) * Δ₀ ∧
      1 / 2 ≤ ys.dPhaseG PF ρ χ (F θ) (T θ) hβ ∧
      |(y θ).cVelOn ν (Ici 0) 0| ≤ (1 / 2) * sc.Nc.eval a₀ * Δ₀ ∧
      InitFormI0' PF ρ C χ Ninit_init (F θ) (T θ) ys hβ (αOf θ 0) (αOf θ 1) (αOf θ 2) := by
    intro θ hθ hβ
    have hC := hChart_traj θ hθ
    obtain ⟨s₁, hs₁_pos, hs₁_lt⟩ := hexists_ext θ hθ 0 hC.1
    obtain ⟨τ', _hτ'_pos, hτ'_lt, hτ_lt', hctx⟩ := hChartCtx_of θ hθ s₁ hs₁_pos hs₁_lt
    have hsub : Icc 0 s₁ ⊆ {t | 0 ≤ t ∧ (t : EReal) < smax θ} := fun t ht =>
      ⟨ht.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ht.2) hs₁_lt⟩
    have hTraj_Icc : (y θ).IsChartTrajOn' PF ρ χ βmin K₀ (τ' : EReal) (F θ) (T θ) 0 (Icc 0 s₁) := by
      have h1 := hC.2.2.2.2.2.2.2.1.mono (s₀' := 0) hsub hβch_min
      refine ⟨⟨fun t ht => ?_, h1.1.2.1, h1.1.2.2.1, h1.1.2.2.2.1, h1.1.2.2.2.2.1,
        h1.1.2.2.2.2.2.1, h1.1.2.2.2.2.2.2.1, h1.1.2.2.2.2.2.2.2.1, h1.1.2.2.2.2.2.2.2.2.1,
        h1.1.2.2.2.2.2.2.2.2.2.1, h1.1.2.2.2.2.2.2.2.2.2.2.1, h1.1.2.2.2.2.2.2.2.2.2.2.2.1,
        h1.1.2.2.2.2.2.2.2.2.2.2.2.2.1, h1.1.2.2.2.2.2.2.2.2.2.2.2.2.2⟩, h1.2⟩
      obtain ⟨d1, d2, d3, d4, d5, d6, _⟩ := h1.1.1 t ht
      exact ⟨d1, d2, d3, d4, d5, d6, EReal.coe_lt_coe_iff.mpr (hτ_lt' t ht)⟩
    have hres := hInit' β₀ K₀ hβ₀_min hβ₀_init hK₀_lo hK₀_hi αOf hαOf_range hαOf_Y_eq
      θ hθ (F θ) (T θ) τ' (y θ) s₁ hC.2.1 hctx hTraj_Icc
      hC.2.2.1 hC.2.2.2.1 hC.2.2.2.2.1
      (hC.2.2.2.2.2.1 (by rw [hC.2.1]; exact hβ₀_min)) hβ
    have hdeq := hDeriv_Icc_eq_Ici θ hθ s₁ hs₁_pos hs₁_lt 0 ⟨le_rfl, hs₁_pos.le⟩
    rw [hdeq.2.1, hdeq.2.2] at hres
    exact hres
  have hqs_init_le : ∀ θ ∈ cube 4, ∀ hβ : βmin ≤ (y θ).β 0,
      let ys := (y θ).state 0
      let a₀ := ys.a ν
      let P₀ := ys.P ν
      let Δ₀ := deltaScale M0 ρ a₀ ((y θ).β 0)
      |ys.modeQ PF ρ χ (F θ) (T θ) hβ .weak| ≤ (3 / 4) * Ps.recip a₀ * P₀ * Δ₀ := by
    intro θ hθ hβ
    have hI := hInit_at θ hθ hβ
    have hβeq : (y θ).β 0 = β₀ := (hChart_traj θ hθ).2.1
    have hp0 : (θ, (0 : ℝ)) ∈ Dset := ⟨hθ, le_rfl, (hChart_traj θ hθ).1⟩
    have hPr := hProf_on (θ, 0) hp0
    have hβ_two : (2 : ℝ) ≤ (y θ).β 0 := by rw [hβeq]; exact hβ₀_two
    have hβ_pos : (0 : ℝ) < (y θ).β 0 := by linarith
    have ha_nn : 0 ≤ refA ν ((y θ).β 0) := by linarith [hPr.1]
    have hP_ge_β : (y θ).β 0 ≤ refP ν ((y θ).β 0) := hPr.2.2.2.2.1
    have hP_pos : 0 < refP ν ((y θ).β 0) := by linarith [hPr.2.2.2.2.2.1]
    have hPH0 : (refP ν ((y θ).β 0)) ^ (-C.H0) ≤ ((y θ).β 0) ^ (-(7 : ℝ)) := by
      calc (refP ν ((y θ).β 0)) ^ (-C.H0)
          ≤ ((y θ).β 0) ^ (-C.H0) :=
            rpow_le_rpow_of_nonpos hβ_pos hP_ge_β (by linarith [C.hH0])
        _ ≤ ((y θ).β 0) ^ (-(7 : ℝ)) :=
            rpow_le_rpow_of_exponent_le (by linarith) (by linarith [C.hH0])
    have hasy7 : Ps.eval (3 * Real.log ((y θ).β 0)) * ((y θ).β 0) ^ (-(7 : ℝ)) ≤ 3 / 4 := by
      rw [hβeq]; exact (hβasy β₀ hβ₀_asy).2.2.2.2.2.2
    have hPs_mono : Ps.eval (refA ν ((y θ).β 0)) ≤ Ps.eval (3 * Real.log ((y θ).β 0)) :=
      Ps.eval_mono ha_nn hPr.2.1
    have hPs_pos : 0 < Ps.eval (refA ν ((y θ).β 0)) := Ps.eval_pos ha_nn
    have h7' : ((y θ).β 0) ^ (-(7 : ℝ)) ≤ (3 / 4) * Ps.recip (refA ν ((y θ).β 0)) := by
      unfold PosPoly.recip
      rw [← div_eq_mul_inv, le_div_iff₀ hPs_pos]
      have h1' : ((y θ).β 0) ^ (-(7 : ℝ)) * Ps.eval (refA ν ((y θ).β 0)) ≤
          Ps.eval (3 * Real.log ((y θ).β 0)) * ((y θ).β 0) ^ (-(7 : ℝ)) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hPs_mono (rpow_pos_of_pos hβ_pos _).le
      linarith
    have hPΔ_ge1 : 1 ≤ refP ν ((y θ).β 0) * deltaScale M0 ρ (refA ν ((y θ).β 0)) ((y θ).β 0) := by
      unfold deltaScale
      have hM : 1 ≤ M0.eval (refA ν ((y θ).β 0)) := hM0_ge1 _ ha_nn
      have hβp : ((y θ).β 0) ^ (-(1 : ℝ)) ≤ ((y θ).β 0) ^ (1 - pExp ρ) :=
        rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h1' : ((y θ).β 0) * ((y θ).β 0) ^ (-(1 : ℝ)) = 1 := by
        rw [rpow_neg hβ_pos.le, rpow_one, mul_inv_cancel₀ hβ_pos.ne']
      calc (1 : ℝ) = (y θ).β 0 * (1 * ((y θ).β 0) ^ (-(1 : ℝ))) := by linarith
        _ ≤ refP ν ((y θ).β 0) * (M0.eval (refA ν ((y θ).β 0)) * ((y θ).β 0) ^ (1 - pExp ρ)) :=
            mul_le_mul hP_ge_β (mul_le_mul hM hβp (rpow_pos_of_pos hβ_pos _).le (by linarith))
              (by positivity) hP_pos.le
    calc |((y θ).state 0).modeQ PF ρ χ (F θ) (T θ) hβ .weak|
        ≤ (refP ν ((y θ).β 0)) ^ (-C.H0) := hI.2.2.2.2.1
      _ ≤ ((y θ).β 0) ^ (-(7 : ℝ)) := hPH0
      _ ≤ (3 / 4) * Ps.recip (refA ν ((y θ).β 0)) := h7'
      _ = ((3 / 4) * Ps.recip (refA ν ((y θ).β 0))) * 1 := (mul_one _).symm
      _ ≤ ((3 / 4) * Ps.recip (refA ν ((y θ).β 0))) *
            (refP ν ((y θ).β 0) * deltaScale M0 ρ (refA ν ((y θ).β 0)) ((y θ).β 0)) :=
          mul_le_mul_of_nonneg_left hPΔ_ge1 (mul_nonneg (by norm_num) (Ps.recip_pos ha_nn).le)
      _ = (3 / 4) * Ps.recip (refA ν ((y θ).β 0)) * refP ν ((y θ).β 0) *
            deltaScale M0 ρ (refA ν ((y θ).β 0)) ((y θ).β 0) := by ring
  -- Helper calling `rc9:tubeimplies''` (passing `hH3_ext.2.2.2` for the initial pin!)
  have hTube_on : ∀ θ ∈ cube 4, ∀ (s s_ext : ℝ), 0 ≤ s → s ≤ s_ext → 0 < s_ext →
      (s_ext : EReal) < smax θ →
      (∀ t ∈ Icc 0 s, (θ, t) ∈ Dset ∧ Yfn θ t ∈ cube 4 ∧ φfn θ t ≤ 1) →
      ∃ τ' : ℝ,
        ChartCtx ν ρ (F₀ θ) (T₀ θ) τ' (F θ) (T θ) (y θ) 0 s_ext ∧
        ExactGaugeH3On PF ρ χ (F θ) (T θ) (y θ) (Icc 0 s_ext) 0 s_ext ∧
        TubeInputsTIOn PF ρ C χ sc.M0 sc.Ng (F θ) (T θ) (y θ) (Icc 0 s_ext) 0 s ∧
        RegionalHypH2 ν ρ C χ sc.M0 Nδ Nn Cstar S0 Ccap (F θ) (T θ) (y θ) 0 s ∧
        CutResSmallOn' ν ρ C χ C.H Ncut (F θ) (T θ) (y θ) (Icc 0 s_ext) 0 s ∧
        ExactGaugeH3On PF ρ χ (F θ) (T θ) (y θ) (Icc 0 s_ext) 0 s ∧
        SharpTubeOn PF ρ C χ sc.M0 sp (F θ) (T θ) (y θ) (Icc 0 s_ext) 0 s ∧
        CoarseTubeOn PF ρ C χ sc.M0 tp (F θ) (T θ) (y θ) (Icc 0 s_ext) 0 s ∧
        ∀ t ∈ Icc 0 s, ∀ hβ : βmin ≤ (y θ).β t,
          let yt := (y θ).state t
          let a := yt.a ν
          let Δ := deltaScale sc.M0 ρ a ((y θ).β t)
          |yt.b| ≤ (3 / 2) * Δ ∧
          |(y θ).h t| ≤ 2 * Δ ∧
          1 / 2 ≤ yt.A ∧ yt.A ≤ 2 ∧
          K₀ / 2 < (y θ).K t ∧ (y θ).K t ≤ K₀ ∧
          0 < yt.speedE ν ρ ∧ yt.speedE ν ρ ≤ sc.Ng.eval a * ((y θ).β t) ^ (-pExp ρ) ∧
          pExp ρ * yt.B ρ * yt.mu ν ≤ a ∧
          2 * calWdot ((y θ).β t) ≤ pExp ρ * yt.B ρ ∧
          1 / 2 ≤ yt.dPhaseG PF ρ χ (F θ) (T θ) hβ ∧
          (∀ X : ℝ, 0 ≤ T θ ((y θ).τ t) X ∧ T θ ((y θ).τ t) X ≤ Ccap * yt.Theta ρ) := by
    intro θ hθ s s_ext hs hs_le hs_ext_pos hs_ext_lt hg
    have hC := hChart_traj θ hθ
    obtain ⟨τ', _hτ'_pos, _hτ'_lt, hτ_lt', hctx⟩ := hChartCtx_of θ hθ s_ext hs_ext_pos hs_ext_lt
    have hsub : Icc 0 s_ext ⊆ {t | 0 ≤ t ∧ (t : EReal) < smax θ} := fun t ht =>
      ⟨ht.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ht.2) hs_ext_lt⟩
    have hTraj_Icc : (y θ).IsChartTrajOn' PF ρ χ βmin K₀ (τ' : EReal) (F θ) (T θ) 0 (Icc 0 s_ext) := by
      have h1 := hC.2.2.2.2.2.2.2.1.mono (s₀' := 0) hsub hβch_min
      refine ⟨⟨fun t ht => ?_, h1.1.2.1, h1.1.2.2.1, h1.1.2.2.2.1, h1.1.2.2.2.2.1,
        h1.1.2.2.2.2.2.1, h1.1.2.2.2.2.2.2.1, h1.1.2.2.2.2.2.2.2.1, h1.1.2.2.2.2.2.2.2.2.1,
        h1.1.2.2.2.2.2.2.2.2.2.1, h1.1.2.2.2.2.2.2.2.2.2.2.1, h1.1.2.2.2.2.2.2.2.2.2.2.2.1,
        h1.1.2.2.2.2.2.2.2.2.2.2.2.2.1, h1.1.2.2.2.2.2.2.2.2.2.2.2.2.2⟩, h1.2⟩
      obtain ⟨d1, d2, d3, d4, d5, d6, _⟩ := h1.1.1 t ht
      exact ⟨d1, d2, d3, d4, d5, d6, EReal.coe_lt_coe_iff.mpr (hτ_lt' t ht)⟩
    have hH3_ext : ExactGaugeH3On PF ρ χ (F θ) (T θ) (y θ) (Icc 0 s_ext) 0 s_ext := by
      refine ⟨hTraj_Icc.1.2.1, hTraj_Icc.1.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hTraj_Icc.1.2.2.2.2.2.2.2.2.2.2.1, fun hβ0' => ?_⟩
      simpa only [hC.2.1] using hC.2.2.2.2.2.1 hβ0'
    have htube_Icc : ∀ t ∈ Icc 0 s, ∀ hβ : βmin ≤ (y θ).β t,
        TubeP1_P5On PF ρ χ sc (F θ) (T θ) (y θ) (Icc 0 s_ext) t hβ := by
      intro t ht hβ
      have hgt := hg t ht
      have hdeq := hDeriv_Icc_eq_Ici θ hθ s_ext hs_ext_pos hs_ext_lt t ⟨ht.1, le_trans ht.2 hs_le⟩
      refine ⟨?_, ?_⟩
      · simpa [Yfn, hβ] using hgt.2.1
      · have hφt : shootingPhiOn PF ρ χ sc (F θ) (T θ) (y θ) (Ici 0) t hβ ≤ 1 := by
          simpa [φfn, hβ] using hgt.2.2
        unfold shootingPhiOn at hφt ⊢
        rw [hdeq.2.1, hdeq.2.2]
        exact hφt
    have hT := hTube' Xstar β₀ K₀ hβ₀_min (αOf θ) hβ₀_tube hK₀_lo hK₀_hi (hαOf_range θ hθ)
      (F θ) (T θ) τ' (y θ) 0 s s_ext hctx hs hs_le hC.2.1 hC.2.2.1 hC.2.2.2.2.1
      hH3_ext.2.2.2 hTraj_Icc htube_Icc
    exact ⟨τ', hctx, hH3_ext, hT⟩
  -- Strict initial `φfn θ 0 < 1`
  have hφ_zero_lt : ∀ θ ∈ cube 4, φfn θ 0 < 1 := by
    intro θ hθ
    have hp0 : (θ, (0 : ℝ)) ∈ Dset := ⟨hθ, le_rfl, (hChart_traj θ hθ).1⟩
    have hβ0 : βmin ≤ (y θ).β 0 := hβ_ge_min (θ, 0) hp0
    have hPr := hProf_on (θ, 0) hp0
    rcases hInit_at θ hθ hβ0 with
      ⟨hI_W, hI_k, hI_k', hI_R, _hI_qs, _hI_Y, _hI_b, _hI_dG, hI_c, _hI_I0⟩
    have hqs := hqs_init_le θ hθ hβ0
    have hstβ0 : ((y θ).state 0).β = (y θ).β 0 := rfl
    simp only [φfn, hβ0, ↓reduceDIte]
    unfold shootingPhiOn
    dsimp only [ChartState.a, ChartState.P, sc] at hI_W hI_k hI_k' hI_R hI_c hqs ⊢
    simp only [hstβ0] at hI_W hI_k hI_k' hI_R hI_c hqs ⊢
    have ha_nn : 0 ≤ refA ν ((y θ).β 0) := by linarith [hPr.1]
    have hΔpos : 0 < deltaScale M0 ρ (refA ν ((y θ).β 0)) ((y θ).β 0) := hPr.2.2.2.2.2.2
    have hNcpos : 0 < Nc.eval (refA ν ((y θ).β 0)) *
        deltaScale M0 ρ (refA ν ((y θ).β 0)) ((y θ).β 0) :=
      mul_pos (Nc.eval_pos ha_nn) hΔpos
    have hPpos : 0 < refP ν ((y θ).β 0) := by linarith [hPr.2.2.2.2.2.1]
    have hSpos : 0 < ambientS (refP ν ((y θ).β 0))
        (deltaScale M0 ρ (refA ν ((y θ).β 0)) ((y θ).β 0)) := by unfold ambientS; positivity
    have hXpos : 0 < Xstar.eval (refA ν ((y θ).β 0)) *
        ambientS (refP ν ((y θ).β 0))
          (deltaScale M0 ρ (refA ν ((y θ).β 0)) ((y θ).β 0)) :=
      mul_pos (Xstar.eval_pos ha_nn) hSpos
    have hPΔpos : 0 < refP ν ((y θ).β 0) *
        deltaScale M0 ρ (refA ν ((y θ).β 0)) ((y θ).β 0) :=
      mul_pos hPpos hΔpos
    have hPs_pos : 0 < Ps.eval (refA ν ((y θ).β 0)) := Ps.eval_pos ha_nn
    simp only [max_lt_iff, div_lt_one hNcpos, div_lt_one hΔpos, div_lt_one hXpos,
      div_lt_one hPΔpos]
    rw [mul_assoc] at hI_c hI_R
    have hqs' : Ps.eval (refA ν ((y θ).β 0)) *
        |((y θ).state 0).modeQ PF ρ χ (F θ) (T θ) hβ0 .weak| ≤
        (3 / 4) * (refP ν ((y θ).β 0) *
          deltaScale M0 ρ (refA ν ((y θ).β 0)) ((y θ).β 0)) := by
      unfold PosPoly.recip at hqs
      calc Ps.eval (refA ν ((y θ).β 0)) *
            |((y θ).state 0).modeQ PF ρ χ (F θ) (T θ) hβ0 .weak|
          ≤ Ps.eval (refA ν ((y θ).β 0)) *
              ((3 / 4) * (Ps.eval (refA ν ((y θ).β 0)))⁻¹ * refP ν ((y θ).β 0) *
                deltaScale M0 ρ (refA ν ((y θ).β 0)) ((y θ).β 0)) :=
            mul_le_mul_of_nonneg_left hqs hPs_pos.le
        _ = (3 / 4) * (refP ν ((y θ).β 0) *
              deltaScale M0 ρ (refA ν ((y θ).β 0)) ((y θ).β 0)) := by
            field_simp
    refine ⟨by linarith [hI_c, hNcpos], by linarith [hI_W], by linarith [hI_k],
      by rw [hI_k', abs_zero]; linarith, by linarith [hI_R, hXpos], by linarith [hqs', hPΔpos]⟩
  -- Construct `ShootingData 4`
  let shootData : ShootingData 4 :=
    { s₀ := 0
      D := Dset
      Y := Yfn
      φ := φfn
      mem_init := fun θ hθ => ⟨hθ, le_rfl, (hChart_traj θ hθ).1⟩
      relOpen := hD_open
      contY := hcontY
      contφ := hcontφ
      Y_init := fun θ hθ => by
        have hβ0 : βmin ≤ (y θ).β 0 := by rw [(hChart_traj θ hθ).2.1]; exact hβ₀_min
        simpa [Yfn, hβ0] using (hInit_at θ hθ hβ0).2.2.2.2.2.1
      φ_init := fun θ hθ => (hφ_zero_lt θ hθ).le
      exists_of_tube := fun θ hθ s hs hico => by
        have hC := hChart_traj θ hθ
        rcases hC.2.2.2.2.2.2.2.1.1 with
          ⟨_, _, hC_cβ, _, _, _, _, hC_dβ, _, _, _, _, _, _⟩
        have hlt_smax : ∀ t ∈ Ico 0 s, (t : EReal) < smax θ := fun t ht => (hico t ht).1.2.2
        have hβ_bdd : ∀ t ∈ Ico 0 s, (y θ).β t ≤ β₀ + s := by
          intro t ht
          have hIcc_sub : Icc 0 t ⊆ Ico 0 s := fun r hr => ⟨hr.1, lt_of_le_of_lt hr.2 ht.2⟩
          obtain ⟨s_ext, ht_lt_ext, hs_ext_lt⟩ := hexists_ext θ hθ t (hlt_smax t ht)
          obtain ⟨_, _, _, _, _, _, _, _, _, hT_pt⟩ :=
            hTube_on θ hθ t s_ext ht.1 ht_lt_ext.le (lt_of_le_of_lt ht.1 ht_lt_ext) hs_ext_lt
              (fun r hr => hico r (hIcc_sub hr))
          have hsub_dom : Icc 0 t ⊆ {r | 0 ≤ r ∧ (r : EReal) < smax θ} := fun r hr =>
            ⟨hr.1, hlt_smax r (hIcc_sub hr)⟩
          have hcont_β : ContinuousOn (y θ).β (Icc 0 t) := hC_cβ.mono hsub_dom
          have hderiv_le : ∀ r ∈ Ioo 0 t,
              HasDerivAt (fun x => x - (y θ).β x) (1 - ((y θ).state r).phiBeta ν ρ) r ∧
              0 ≤ 1 - ((y θ).state r).phiBeta ν ρ := by
            intro r hr
            have hrIcc : r ∈ Icc 0 t := ⟨hr.1.le, hr.2.le⟩
            have hd_in := hC_dβ r (hsub_dom hrIcc)
            have hd_at : HasDerivAt (y θ).β (((y θ).state r).phiBeta ν ρ) r :=
              hd_in.hasDerivAt (Filter.mem_of_superset (Ioo_mem_nhds hr.1 hr.2)
                (fun x hx => hsub_dom ⟨hx.1.le, hx.2.le⟩))
            have hβr_min : βmin ≤ (y θ).β r := hβ_ge_min (θ, r) (hico r (hIcc_sub hrIcc)).1
            have hβr_0 : β₀ ≤ (y θ).β r := hβ_ge_β0 (θ, r) (hico r (hIcc_sub hrIcc)).1
            have hPrr := hProf_on (θ, r) (hico r (hIcc_sub hrIcc)).1
            have hTr := hT_pt r hrIcc hβr_min
            have hβr_pos : 0 < (y θ).β r := by linarith [hβ₀_two]
            have hNg_mono : Ng.eval (refA ν ((y θ).β r)) ≤ Ng.eval (3 * Real.log ((y θ).β r)) :=
              Ng.eval_mono (by linarith [hPrr.1]) hPrr.2.1
            have hasy5 : Ng.eval (3 * Real.log ((y θ).β r)) *
                ((y θ).β r) ^ (-(pExp ρ - 1)) ≤ 1 :=
              (hβasy ((y θ).β r) (le_trans hβ₀_asy hβr_0)).2.2.2.2.1
            have hphi_le : ((y θ).state r).phiBeta ν ρ ≤ 1 := by
              unfold ChartState.phiBeta
              dsimp only [ChartTraj.state] at hTr ⊢
              calc (y θ).β r * ((y θ).state r).speedE ν ρ
                  ≤ (y θ).β r * (Ng.eval (refA ν ((y θ).β r)) * ((y θ).β r) ^ (-pExp ρ)) :=
                    mul_le_mul_of_nonneg_left hTr.2.2.2.2.2.2.2.1 hβr_pos.le
                _ = Ng.eval (refA ν ((y θ).β r)) *
                      ((y θ).β r * ((y θ).β r) ^ (-pExp ρ)) := by ring
                _ = Ng.eval (refA ν ((y θ).β r)) * ((y θ).β r) ^ (-(pExp ρ - 1)) := by
                    congr 1
                    rw [← rpow_one_add' hβr_pos.le (by linarith),
                      show (1 : ℝ) + -pExp ρ = -(pExp ρ - 1) by ring]
                _ ≤ Ng.eval (3 * Real.log ((y θ).β r)) * ((y θ).β r) ^ (-(pExp ρ - 1)) :=
                    mul_le_mul_of_nonneg_right hNg_mono (rpow_pos_of_pos hβr_pos _).le
                _ ≤ 1 := hasy5
            exact ⟨(hasDerivAt_id r).sub hd_at, by linarith⟩
          have hmono : MonotoneOn (fun x => x - (y θ).β x) (Icc 0 t) := by
            refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
              (continuousOn_id.sub hcont_β)
              (fun r hr => by
                rw [interior_Icc] at hr
                exact (hderiv_le r hr).1.differentiableAt.differentiableWithinAt)
              (fun r hr => by
                rw [interior_Icc] at hr
                rw [(hderiv_le r hr).1.deriv]
                exact (hderiv_le r hr).2)
          have h0t := hmono ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
          simp only at h0t
          linarith [hC.2.1, ht.2]
        have hhk : ∀ t ∈ Ico 0 s, |(y θ).h t| ≤ 1 / 8 ∧ |(y θ).k t| ≤ 1 := by
          intro t ht
          have hIcc_sub : Icc 0 t ⊆ Ico 0 s := fun r hr => ⟨hr.1, lt_of_le_of_lt hr.2 ht.2⟩
          obtain ⟨s_ext, ht_lt_ext, hs_ext_lt⟩ := hexists_ext θ hθ t (hlt_smax t ht)
          obtain ⟨_, _, _, _, _, _, _, _, _, hT_pt⟩ :=
            hTube_on θ hθ t s_ext ht.1 ht_lt_ext.le (lt_of_le_of_lt ht.1 ht_lt_ext) hs_ext_lt
              (fun r hr => hico r (hIcc_sub hr))
          have hβt_min : βmin ≤ (y θ).β t := hβ_ge_min (θ, t) (hico t ht).1
          have hβt_0 : β₀ ≤ (y θ).β t := hβ_ge_β0 (θ, t) (hico t ht).1
          have hPrt := hProf_on (θ, t) (hico t ht).1
          have hTt := hT_pt t ⟨ht.1, le_rfl⟩ hβt_min
          have hΔle : deltaScale M0 ρ (refA ν ((y θ).β t)) ((y θ).β t) ≤ 1 / 16 := by
            unfold deltaScale
            have hM_mono : M0.eval (refA ν ((y θ).β t)) ≤ M0.eval (3 * Real.log ((y θ).β t)) :=
              M0.eval_mono (by linarith [hPrt.1]) hPrt.2.1
            have hasy6 := (hβasy ((y θ).β t) (le_trans hβ₀_asy hβt_0)).2.2.2.2.2.1
            have hexp : (1 : ℝ) - pExp ρ = -(pExp ρ - 1) := by ring
            rw [hexp]
            exact le_trans (mul_le_mul_of_nonneg_right hM_mono
              (rpow_pos_of_pos (by linarith [hβ₀_two]) _).le) hasy6
          have hkle : |(y θ).k t| ≤ deltaScale M0 ρ (refA ν ((y θ).β t)) ((y θ).β t) := by
            have hφt : φfn θ t ≤ 1 := (hico t ht).2.2
            simp only [φfn, hβt_min, ↓reduceDIte] at hφt
            have hiff := shootingPhiOn_le_one_iff PF (ρ := ρ) (χ := χ) (sc := sc)
              (F := F θ) (T := T θ) (y := y θ) (I := Ici 0) (s := t) hβt_min
              (show 0 ≤ refA ν ((y θ).β t) by linarith [hPrt.1])
              (show 0 < refP ν ((y θ).β t) by linarith [hPrt.2.2.2.2.2.1])
              hPrt.2.2.2.2.2.2
            exact (hiff.mp hφt).2.2.1
          have hht_le : |(y θ).h t| ≤ 2 * deltaScale M0 ρ (refA ν ((y θ).β t)) ((y θ).β t) :=
            hTt.2.1
          exact ⟨by linarith, by linarith⟩
        have hdG : ∀ t ∈ Ico 0 s, ∀ ht' : βmin ≤ (y θ).β t,
            1 / 4 ≤ ((y θ).state t).dPhaseG PF ρ χ (F θ) (T θ) ht' := by
          intro t ht ht'
          have hIcc_sub : Icc 0 t ⊆ Ico 0 s := fun r hr => ⟨hr.1, lt_of_le_of_lt hr.2 ht.2⟩
          obtain ⟨s_ext, ht_lt_ext, hs_ext_lt⟩ := hexists_ext θ hθ t (hlt_smax t ht)
          obtain ⟨_, _, _, _, _, _, _, _, _, hT_pt⟩ :=
            hTube_on θ hθ t s_ext ht.1 ht_lt_ext.le (lt_of_le_of_lt ht.1 ht_lt_ext) hs_ext_lt
              (fun r hr => hico r (hIcc_sub hr))
          linarith [(hT_pt t ⟨ht.1, le_rfl⟩ ht').2.2.2.2.2.2.2.2.2.2.1]
        have hTcap : ∃ M : ℝ, ∀ t ∈ Ico 0 s, ∀ X : ℝ, |T θ ((y θ).τ t) X| ≤ M := by
          let M : ℝ := Ccap * ((β₀ + s) / ((ρ : ℝ) * (K₀ / 2))) ^ (1 / ((ρ : ℝ) - 1))
          refine ⟨M, fun t ht X => ?_⟩
          have hIcc_sub : Icc 0 t ⊆ Ico 0 s := fun r hr => ⟨hr.1, lt_of_le_of_lt hr.2 ht.2⟩
          obtain ⟨s_ext, ht_lt_ext, hs_ext_lt⟩ := hexists_ext θ hθ t (hlt_smax t ht)
          obtain ⟨_, _, _, _, _, _, _, _, _, hT_pt⟩ :=
            hTube_on θ hθ t s_ext ht.1 ht_lt_ext.le (lt_of_le_of_lt ht.1 ht_lt_ext) hs_ext_lt
              (fun r hr => hico r (hIcc_sub hr))
          have hβt_min : βmin ≤ (y θ).β t := hβ_ge_min (θ, t) (hico t ht).1
          have hTt := hT_pt t ⟨ht.1, le_rfl⟩ hβt_min
          have hTX := hTt.2.2.2.2.2.2.2.2.2.2.2 X
          rw [abs_of_nonneg hTX.1]
          have hTheta_le : ((y θ).state t).Theta ρ ≤
              ((β₀ + s) / ((ρ : ℝ) * (K₀ / 2))) ^ (1 / ((ρ : ℝ) - 1)) := by
            unfold ChartState.Theta
            have hKpos : 0 < K₀ / 2 := half_pos hK₀_pos
            have hKtpos : 0 < (y θ).K t := lt_trans hKpos hTt.2.2.2.2.1
            have hβt_pos : 0 < (y θ).β t := by
              linarith [hβ₀_two, hβ_ge_β0 (θ, t) (hico t ht).1]
            have hρ_pos : (0 : ℝ) < (ρ : ℝ) := by linarith
            have hρm1_pos : (0 : ℝ) < (ρ : ℝ) - 1 := sub_pos.mpr hρ1
            refine rpow_le_rpow
              (div_nonneg hβt_pos.le (mul_pos hρ_pos hKtpos).le) ?_
              (div_nonneg zero_le_one hρm1_pos.le)
            exact div_le_div₀ (by linarith [hβ₀_two]) (hβ_bdd t ht)
              (mul_pos hρ_pos hKpos) (mul_le_mul_of_nonneg_left hTt.2.2.2.2.1.le hρ_pos.le)
          exact le_trans hTX.2 (mul_le_mul_of_nonneg_left hTheta_le hCcap.le)
        exact ⟨hθ, hs.le, hC.2.2.2.2.2.2.2.2.2.2 s hs hlt_smax ⟨β₀ + s, hβ_bdd⟩ hhk hdG hTcap⟩
      strict := fun θ hθ s hs hg => by
        rcases eq_or_lt_of_le hs with rfl | hs_pos
        · exact hφ_zero_lt θ hθ
        have hC := hChart_traj θ hθ
        have hps : (θ, s) ∈ Dset := (hg s ⟨hs, le_rfl⟩).1
        obtain ⟨τ', hctx, _hH3_ext, hTI, hH2, hCut, hH3, hST, hCT, hT_pt⟩ :=
          hTube_on θ hθ s s hs le_rfl hs_pos hps.2.2 hg
        have hβs_min : βmin ≤ (y θ).β s := hβ_ge_min (θ, s) hps
        have hβs_0 : β₀ ≤ (y θ).β s := hβ_ge_β0 (θ, s) hps
        have hβ0_min : βmin ≤ (y θ).β 0 := hβ_ge_min (θ, 0) (hg 0 ⟨le_rfl, hs⟩).1
        have hPrs := hProf_on (θ, s) hps
        have hasy_s := hβasy ((y θ).β s) (le_trans hβ₀_asy hβs_0)
        have hβall : ∀ t ∈ Icc 0 s, βmin ≤ (y θ).β t := fun t ht => hβ_ge_min (θ, t) (hg t ht).1
        have hβ0_eq : (y θ).β 0 = β₀ := hC.2.1
        have hF0_c1 : ContDiff ℝ 1 (F₀ θ) := (hdatum_F θ hθ).smooth.of_le (by simp)
        have hT0_c1 : ContDiff ℝ 1 (T₀ θ) := (hdatum_T θ hθ).smooth.of_le (by simp)
        have hdeq_s := hDeriv_Icc_eq_Ici θ hθ s hs_pos hps.2.2 s ⟨hs, le_rfl⟩
        -- (1) `uc8:ambient'`
        have hAmb_s := hAmb'' (F₀ θ) (T₀ θ) (F θ) (T θ) τ' (y θ) 0 s
          (αOf θ 0) (αOf θ 1) (αOf θ 2) hctx hF0_c1 hT0_c1
          (by rw [hβ0_eq]; exact hβ₀_amb) hTI.1 hH2 hCut hH3 hST
          (fun hβ0' => (hInit_at θ hθ hβ0').2.2.2.2.2.2.2.2.2) s ⟨hs, le_rfl⟩ hβs_min
        have hNf_le : Nf.eval (refA ν ((y θ).β s)) * Pf.recip (refA ν ((y θ).β s)) ≤ 1 / 4 :=
          hStep_iii _ (by linarith [hPrs.1])
        have hY_half : y0FnNorm (refA ν ((y θ).β s)) (refP ν ((y θ).β s)) C.M
            (profEvalE ν ((y θ).β s))
            (((y θ).state s).filtWu PF ρ χ (F θ) (T θ) hβs_min)
            (((y θ).state s).filtWv PF ρ χ (F θ) (T θ) hβs_min) +
            |(y θ).k s| + |derivWithin (y θ).k (Ici 0) s| ≤
            (1 / 2) * deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := by
          rw [← hdeq_s.2.1]
          calc _ ≤ (Nf.eval (refA ν ((y θ).β s)) * sp.Pf.recip (refA ν ((y θ).β s)) +
                    ϑo ((y θ).β s) * sp.frakC (refA ν ((y θ).β s))) *
                    deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := hAmb_s.1
            _ ≤ (1 / 4 + 1 / 4) * deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := by
                have h1' : Nf.eval (refA ν ((y θ).β s)) * sp.Pf.recip (refA ν ((y θ).β s)) ≤ 1 / 4 :=
                  hNf_le
                exact mul_le_mul_of_nonneg_right (by linarith [h1', hasy_s.1]) hPrs.2.2.2.2.2.2.le
            _ = (1 / 2) * deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := by ring
        have hW_nn : 0 ≤ y0FnNorm (refA ν ((y θ).β s)) (refP ν ((y θ).β s)) C.M
            (profEvalE ν ((y θ).β s))
            (((y θ).state s).filtWu PF ρ χ (F θ) (T θ) hβs_min)
            (((y θ).state s).filtWv PF ρ χ (F θ) (T θ) hβs_min) := by
          unfold y0FnNorm
          have h1' : 0 ≤ stripSupFn (refP ν ((y θ).β s)) C.M
              (((y θ).state s).filtWu PF ρ χ (F θ) (T θ) hβs_min)
              (((y θ).state s).filtWv PF ρ χ (F θ) (T θ) hβs_min) := by
            unfold stripSupFn
            refine Real.sSup_nonneg ?_
            rintro _ ⟨x, -, rfl⟩
            positivity
          have h2' : 0 ≤ (refA ν ((y θ).β s)) ^ (-(1 / 4 : ℝ)) *
              xNorm (refA ν ((y θ).β s)) (fun x => √(profEvalE ν ((y θ).β s) x) *
                ((y θ).state s).filtWu PF ρ χ (F θ) (T θ) hβs_min x) := by
            unfold xNorm
            exact mul_nonneg (rpow_pos_of_pos (by linarith [hPrs.1]) _).le (Real.sqrt_nonneg _)
          linarith
        have hW_half : y0FnNorm (refA ν ((y θ).β s)) (refP ν ((y θ).β s)) C.M
            (profEvalE ν ((y θ).β s))
            (((y θ).state s).filtWu PF ρ χ (F θ) (T θ) hβs_min)
            (((y θ).state s).filtWv PF ρ χ (F θ) (T θ) hβs_min) ≤
            (1 / 2) * deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := by
          linarith [abs_nonneg ((y θ).k s), abs_nonneg (derivWithin (y θ).k (Ici 0) s)]
        have hk_half : |(y θ).k s| ≤ (1 / 2) * deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := by
          linarith [abs_nonneg (derivWithin (y θ).k (Ici 0) s)]
        have hk'_half : |derivWithin (y θ).k (Ici 0) s| ≤
            (1 / 2) * deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := by
          linarith [abs_nonneg ((y θ).k s)]
        have hR_34 : x2Norm (refA ν ((y θ).β s))
            (((y θ).state s).remRu PF ρ χ (F θ) (T θ) hβs_min)
            (((y θ).state s).remRv PF ρ χ (F θ) (T θ) hβs_min) ≤
            (3 / 4) * Xstar.eval (refA ν ((y θ).β s)) *
              ambientS (refP ν ((y θ).β s))
                (deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s)) := by
          have hS_pos : 0 < ambientS (refP ν ((y θ).β s))
              (deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s)) := by
            unfold ambientS
            have hP := hPrs.2.2.2.2.2.1
            have hΔ := hPrs.2.2.2.2.2.2
            positivity
          have hW2_nn : 0 ≤ x2Norm (refA ν ((y θ).β s))
              (((y θ).state s).filtWu PF ρ χ (F θ) (T θ) hβs_min)
              (((y θ).state s).filtWv PF ρ χ (F θ) (T θ) hβs_min) := by
            unfold x2Norm; exact Real.sqrt_nonneg _
          have hXeq := hXstar_eq (refA ν ((y θ).β s))
          have hXge1 : 1 ≤ Xstar.eval (refA ν ((y θ).β s)) := by
            have h1' : 0 ≤ NX.eval (refA ν ((y θ).β s)) := (NX.eval_pos (by linarith [hPrs.1])).le
            have h2' : 0 ≤ sp.frakC0 (refA ν ((y θ).β s)) := by
              rw [hfrakC0_eq]; exact (C0poly.eval_pos (by linarith [hPrs.1])).le
            have h3' : 0 ≤ NX.eval (refA ν ((y θ).β s)) * sp.frakC0 (refA ν ((y θ).β s)) :=
              mul_nonneg h1' h2'
            linarith
          have hcoef : NX.eval (refA ν ((y θ).β s)) * sp.frakC0 (refA ν ((y θ).β s)) +
              ϑo ((y θ).β s) * sp.frakC (refA ν ((y θ).β s)) ≤
              (3 / 4) * Xstar.eval (refA ν ((y θ).β s)) := by
            linarith [hasy_s.1]
          calc x2Norm (refA ν ((y θ).β s))
                (((y θ).state s).remRu PF ρ χ (F θ) (T θ) hβs_min)
                (((y θ).state s).remRv PF ρ χ (F θ) (T θ) hβs_min)
              ≤ x2Norm (refA ν ((y θ).β s))
                  (((y θ).state s).filtWu PF ρ χ (F θ) (T θ) hβs_min)
                  (((y θ).state s).filtWv PF ρ χ (F θ) (T θ) hβs_min) +
                x2Norm (refA ν ((y θ).β s))
                  (((y θ).state s).remRu PF ρ χ (F θ) (T θ) hβs_min)
                  (((y θ).state s).remRv PF ρ χ (F θ) (T θ) hβs_min) := by linarith
            _ ≤ (NX.eval (refA ν ((y θ).β s)) * sp.frakC0 (refA ν ((y θ).β s)) +
                  ϑo ((y θ).β s) * sp.frakC (refA ν ((y θ).β s))) *
                  ambientS (refP ν ((y θ).β s))
                    (deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s)) := hAmb_s.2.1
            _ ≤ ((3 / 4) * Xstar.eval (refA ν ((y θ).β s))) *
                  ambientS (refP ν ((y θ).β s))
                    (deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s)) :=
                mul_le_mul_of_nonneg_right hcoef hS_pos.le
        -- (2) `uc8:weak'`
        have hqs_34 : |((y θ).state s).modeQ PF ρ χ (F θ) (T θ) hβs_min .weak| ≤
            (3 / 4) * Ps.recip (refA ν ((y θ).β s)) * refP ν ((y θ).β s) *
              deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := by
          have hW_all := hWeak'' (F₀ θ) (T₀ θ) (F θ) (T θ) τ' (y θ) 0 s hctx hF0_c1 hT0_c1
            (by rw [hβ0_eq]; exact hβ₀_weak) hTI.1 hH2 hCut.toCutResSmallOn hH3 hST hβall
          exact hW_all.2 hStep_ii hβ0_min (hqs_init_le θ hθ hβ0_min) s ⟨hs, le_rfl⟩ hβs_min
        -- (3) `|b(s)| ≤ Δ`
        have hb_le : |((y θ).state s).b| ≤ deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := by
          have hG0 : ((y θ).state s).gaugeG PF ρ χ (F θ) (T θ) hβs_min = 0 :=
            hH3.2.1 s ⟨hs, le_rfl⟩ hβs_min
          unfold ChartState.gaugeG FiveModeData.sigmaFn at hG0
          dsimp only [ChartTraj.state] at hG0
          have hbeq : ((y θ).state s).b = (y θ).k s +
              (PF.five ((y θ).β s) hβs_min).pinCoeff .weak *
                ((y θ).state s).modeQ PF ρ χ (F θ) (T θ) hβs_min .weak +
              (PF.five ((y θ).β s) hβs_min).pinCoeff .amp *
                ((y θ).state s).modeQ PF ρ χ (F θ) (T θ) hβs_min .amp := by
            unfold ChartState.modeQ
            dsimp only [ChartTraj.state]
            linarith
          have hPr_full := hProf' ((y θ).β s) hβs_min (le_trans hβ₀_cent hβs_0)
          have hcw : refP ν ((y θ).β s) * |(PF.five ((y θ).β s) hβs_min).pinCoeff .weak| ≤
              Ncent.eval (refA ν ((y θ).β s)) :=
            (hPr_full.2.2.2.2.2.2.1 .weak (by simp [centralModes])).2
          have hca' : refP ν ((y θ).β s) * |(PF.five ((y θ).β s) hβs_min).pinCoeff .amp| ≤
              Ncent.eval (refA ν ((y θ).β s)) :=
            (hPr_full.2.2.2.2.2.2.1 .amp (by simp [centralModes])).2
          have hPpos : 0 < refP ν ((y θ).β s) := by linarith [hPrs.2.2.2.2.2.1]
          have hcw' : |(PF.five ((y θ).β s) hβs_min).pinCoeff .weak| ≤
              Ncent.eval (refA ν ((y θ).β s)) / refP ν ((y θ).β s) :=
            (le_div_iff₀' hPpos).mpr hcw
          have hca'' : |(PF.five ((y θ).β s) hβs_min).pinCoeff .amp| ≤
              Ncent.eval (refA ν ((y θ).β s)) / refP ν ((y θ).β s) :=
            (le_div_iff₀' hPpos).mpr hca'
          have hST_s := hST s ⟨hs, le_rfl⟩ hβs_min
          have hqw : |((y θ).state s).modeQ PF ρ χ (F θ) (T θ) hβs_min .weak| ≤
              Ps.recip (refA ν ((y θ).β s)) * refP ν ((y θ).β s) *
                deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) :=
            hST_s.2.2.2.2.2.2.2.2.1
          have hqa : |((y θ).state s).modeQ PF ρ χ (F θ) (T θ) hβs_min .amp| ≤
              Pamp.recip (refA ν ((y θ).β s)) * refP ν ((y θ).β s) *
                deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) :=
            hST_s.2.2.2.2.2.2.2.2.2.1
          have hΔnn : 0 ≤ deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := hPrs.2.2.2.2.2.2.le
          have hsum_le :
              |(PF.five ((y θ).β s) hβs_min).pinCoeff .weak *
                ((y θ).state s).modeQ PF ρ χ (F θ) (T θ) hβs_min .weak| +
              |(PF.five ((y θ).β s) hβs_min).pinCoeff .amp *
                ((y θ).state s).modeQ PF ρ χ (F θ) (T θ) hβs_min .amp| ≤
              (1 / 2) * deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := by
            rw [abs_mul, abs_mul]
            have hNP_nn : 0 ≤ Ncent.eval (refA ν ((y θ).β s)) / refP ν ((y θ).β s) :=
              div_nonneg (Ncent.eval_pos (by linarith [hPrs.1])).le hPpos.le
            have t1 : |(PF.five ((y θ).β s) hβs_min).pinCoeff .weak| *
                |((y θ).state s).modeQ PF ρ χ (F θ) (T θ) hβs_min .weak| ≤
                Ncent.eval (refA ν ((y θ).β s)) * Ps.recip (refA ν ((y θ).β s)) *
                  deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := by
              calc _ ≤ (Ncent.eval (refA ν ((y θ).β s)) / refP ν ((y θ).β s)) *
                    (Ps.recip (refA ν ((y θ).β s)) * refP ν ((y θ).β s) *
                      deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s)) :=
                  mul_le_mul hcw' hqw (abs_nonneg _) hNP_nn
                _ = _ := by field_simp
            have t2 : |(PF.five ((y θ).β s) hβs_min).pinCoeff .amp| *
                |((y θ).state s).modeQ PF ρ χ (F θ) (T θ) hβs_min .amp| ≤
                Ncent.eval (refA ν ((y θ).β s)) * Pamp.recip (refA ν ((y θ).β s)) *
                  deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := by
              calc _ ≤ (Ncent.eval (refA ν ((y θ).β s)) / refP ν ((y θ).β s)) *
                    (Pamp.recip (refA ν ((y θ).β s)) * refP ν ((y θ).β s) *
                      deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s)) :=
                  mul_le_mul hca'' hqa (abs_nonneg _) hNP_nn
                _ = _ := by field_simp
            have hcent_i := hStep_i_cent (refA ν ((y θ).β s)) (by linarith [hPrs.1])
            calc _ ≤ Ncent.eval (refA ν ((y θ).β s)) * Ps.recip (refA ν ((y θ).β s)) *
                    deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) +
                  Ncent.eval (refA ν ((y θ).β s)) * Pamp.recip (refA ν ((y θ).β s)) *
                    deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := add_le_add t1 t2
              _ = Ncent.eval (refA ν ((y θ).β s)) *
                    (Ps.recip (refA ν ((y θ).β s)) + Pamp.recip (refA ν ((y θ).β s))) *
                    deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := by ring
              _ ≤ (1 / 2) * deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) :=
                  mul_le_mul_of_nonneg_right hcent_i hΔnn
          rw [hbeq]
          calc |(y θ).k s +
                (PF.five ((y θ).β s) hβs_min).pinCoeff .weak *
                  ((y θ).state s).modeQ PF ρ χ (F θ) (T θ) hβs_min .weak +
                (PF.five ((y θ).β s) hβs_min).pinCoeff .amp *
                  ((y θ).state s).modeQ PF ρ χ (F θ) (T θ) hβs_min .amp|
              ≤ |(y θ).k s| +
                |(PF.five ((y θ).β s) hβs_min).pinCoeff .weak *
                  ((y θ).state s).modeQ PF ρ χ (F θ) (T θ) hβs_min .weak| +
                |(PF.five ((y θ).β s) hβs_min).pinCoeff .amp *
                  ((y θ).state s).modeQ PF ρ χ (F θ) (T θ) hβs_min .amp| := by
                have := abs_add_le ((y θ).k s + (PF.five ((y θ).β s) hβs_min).pinCoeff .weak *
                  ((y θ).state s).modeQ PF ρ χ (F θ) (T θ) hβs_min .weak)
                  ((PF.five ((y θ).β s) hβs_min).pinCoeff .amp *
                  ((y θ).state s).modeQ PF ρ χ (F θ) (T θ) hβs_min .amp)
                have := abs_add_le ((y θ).k s) ((PF.five ((y θ).β s) hβs_min).pinCoeff .weak *
                  ((y θ).state s).modeQ PF ρ χ (F θ) (T θ) hβs_min .weak)
                linarith
            _ ≤ deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := by linarith
        -- (4) `fimiv7:phase'`
        have hstβs : ((y θ).state s).β = (y θ).β s := rfl
        have hc_half : |(y θ).cVelOn ν (Ici 0) s| <
            (1 / 2) * Nc.eval (refA ν ((y θ).β s)) *
              deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := by
          have hPh_all := hPhase'' (F₀ θ) (T₀ θ) (F θ) (T θ) τ' (y θ) 0 s hctx hF0_c1 hT0_c1
            (by rw [hβ0_eq]; exact hβ₀_phase) hβall hTI.1 hH2
            (by rwa [← exactGaugeH3On_Icc_eq_exactGaugeH3']) hCT
          have hPh_s := hPh_all.2 s ⟨hs, le_rfl⟩ hβs_min
          have hTs := hT_pt s ⟨hs, le_rfl⟩ hβs_min
          have ha_nn : 0 ≤ refA ν ((y θ).β s) := by linarith [hPrs.1]
          have hβs_pos : 0 < (y θ).β s := by linarith [hβ₀_two]
          have hM0_1 : 1 ≤ M0.eval (refA ν ((y θ).β s)) := hM0_ge1 _ ha_nn
          have hNem_e : Nem.eval (refA ν ((y θ).β s)) * ((y θ).state s).speedE ν ρ ≤
              (1 / 4) * deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := by
            have hmono := (Nem.mul Ng).eval_mono ha_nn hPrs.2.1
            have hasy3 := hasy_s.2.2.1
            have h1' : Nem.eval (refA ν ((y θ).β s)) * ((y θ).state s).speedE ν ρ ≤
                (Nem.mul Ng).eval (refA ν ((y θ).β s)) * ((y θ).β s) ^ (-pExp ρ) := by
              rw [PosPoly.eval_mul, mul_assoc]
              exact mul_le_mul_of_nonneg_left hTs.2.2.2.2.2.2.2.1 (Nem.eval_pos ha_nn).le
            have h2' : ((y θ).β s) ^ (-pExp ρ) =
                ((y θ).β s) ^ (-(1 : ℝ)) * ((y θ).β s) ^ (1 - pExp ρ) := by
              rw [← rpow_add hβs_pos]; congr 1; ring
            calc Nem.eval (refA ν ((y θ).β s)) * ((y θ).state s).speedE ν ρ
                ≤ ((Nem.mul Ng).eval (refA ν ((y θ).β s)) * ((y θ).β s) ^ (-(1 : ℝ))) *
                    ((y θ).β s) ^ (1 - pExp ρ) := by rw [h2'] at h1'; linarith
              _ ≤ ((Nem.mul Ng).eval (3 * Real.log ((y θ).β s)) * ((y θ).β s) ^ (-(1 : ℝ))) *
                    ((y θ).β s) ^ (1 - pExp ρ) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hmono (rpow_pos_of_pos hβs_pos _).le)
                    (rpow_pos_of_pos hβs_pos _).le
              _ ≤ (1 / 4) * ((y θ).β s) ^ (1 - pExp ρ) :=
                  mul_le_mul_of_nonneg_right hasy3 (rpow_pos_of_pos hβs_pos _).le
              _ ≤ (1 / 4) * (M0.eval (refA ν ((y θ).β s)) * ((y θ).β s) ^ (1 - pExp ρ)) :=
                  mul_le_mul_of_nonneg_left
                    (le_mul_of_one_le_left (rpow_pos_of_pos hβs_pos (1 - pExp ρ)).le hM0_1)
                    (by norm_num)
          have hNem_μ : Nem.eval (refA ν ((y θ).β s)) * refMu ν ((y θ).β s) ≤
              (1 / 4) * deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := by
            have hmono := (Nem.mul Ncent).eval_mono ha_nn hPrs.2.1
            have hasy4 := hasy_s.2.2.2.1
            have h1' : Nem.eval (refA ν ((y θ).β s)) * refMu ν ((y θ).β s) ≤
                (Nem.mul Ncent).eval (refA ν ((y θ).β s)) * ((y θ).β s) ^ (-ν⁻¹) := by
              rw [PosPoly.eval_mul, mul_assoc]
              exact mul_le_mul_of_nonneg_left hPrs.2.2.2.1 (Nem.eval_pos ha_nn).le
            have h2' : ((y θ).β s) ^ (-ν⁻¹) =
                ((y θ).β s) ^ (-(ν⁻¹ - pExp ρ + 1)) * ((y θ).β s) ^ (1 - pExp ρ) := by
              rw [← rpow_add hβs_pos]; congr 1; ring
            calc Nem.eval (refA ν ((y θ).β s)) * refMu ν ((y θ).β s)
                ≤ ((Nem.mul Ncent).eval (refA ν ((y θ).β s)) *
                    ((y θ).β s) ^ (-(ν⁻¹ - pExp ρ + 1))) * ((y θ).β s) ^ (1 - pExp ρ) := by
                  rw [h2'] at h1'; linarith
              _ ≤ ((Nem.mul Ncent).eval (3 * Real.log ((y θ).β s)) *
                    ((y θ).β s) ^ (-(ν⁻¹ - pExp ρ + 1))) * ((y θ).β s) ^ (1 - pExp ρ) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hmono (rpow_pos_of_pos hβs_pos _).le)
                    (rpow_pos_of_pos hβs_pos _).le
              _ ≤ (1 / 4) * ((y θ).β s) ^ (1 - pExp ρ) :=
                  mul_le_mul_of_nonneg_right hasy4 (rpow_pos_of_pos hβs_pos _).le
              _ ≤ (1 / 4) * (M0.eval (refA ν ((y θ).β s)) * ((y θ).β s) ^ (1 - pExp ρ)) :=
                  mul_le_mul_of_nonneg_left
                    (le_mul_of_one_le_left (rpow_pos_of_pos hβs_pos (1 - pExp ρ)).le hM0_1)
                    (by norm_num)
          have hhs_le : |derivWithin (y θ).h (Icc 0 s) s| ≤
              (Nh.eval (refA ν ((y θ).β s)) + 1) *
                deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := by
            have h1' := hPh_s.1
            dsimp only [ChartState.a, ChartState.mu] at h1'
            simp only [hstβs] at h1'
            have hCZ : tp.CZ.eval (refA ν ((y θ).β s)) = 1 := by
              simp [tp, PosPoly.eval_const]
            rw [hCZ, mul_one] at h1'
            have h2' : ϑh ((y θ).β s) *
                (tp.CD.eval (refA ν ((y θ).β s)) + 1 + 1) *
                deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) ≤
                (1 / 2) * deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := by
              have h2'' : ϑh ((y θ).β s) *
                  (tp.CD.eval (refA ν ((y θ).β s)) + 1 + 1) ≤ 1 / 2 := by
                simpa [tp, PosPoly.eval_const] using hasy_s.2.1
              have hΔ_nn : 0 ≤ deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) :=
                hPrs.2.2.2.2.2.2.le
              exact mul_le_mul_of_nonneg_right h2'' hΔ_nn
            have h3' : Nem.eval (refA ν ((y θ).β s)) *
                (((y θ).state s).speedE ν ρ + refMu ν ((y θ).β s)) ≤
                (1 / 2) * deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := by
              rw [mul_add]; linarith
            linarith
          have hc_le : |(y θ).cVelOn ν (Ici 0) s| ≤
              (2 * refA ν ((y θ).β s) + Nh.eval (refA ν ((y θ).β s)) + 1) *
                deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := by
            rw [← hdeq_s.2.2]
            have h1' := hPh_s.2.1
            dsimp only [ChartState.a, ChartTraj.cVelWithin] at h1'
            simp only [hstβs] at h1'
            have h2a_nn : 0 ≤ 2 * refA ν ((y θ).β s) := by linarith [hPrs.1]
            have h2' : 2 * refA ν ((y θ).β s) * |((y θ).state s).b| ≤
                2 * refA ν ((y θ).β s) * deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) :=
              mul_le_mul_of_nonneg_left hb_le h2a_nn
            linarith
          have hstrict_Nc := hStep_iv_Nc (refA ν ((y θ).β s)) ha_nn
          exact lt_of_le_of_lt hc_le
            (mul_lt_mul_of_pos_right hstrict_Nc hPrs.2.2.2.2.2.2)
        simp only [φfn, hβs_min, ↓reduceDIte]
        unfold shootingPhiOn
        dsimp only [ChartState.a, ChartState.P, sc]
        simp only [hstβs]
        have ha_nn : 0 ≤ refA ν ((y θ).β s) := by linarith [hPrs.1]
        have hPpos : 0 < refP ν ((y θ).β s) := by linarith [hPrs.2.2.2.2.2.1]
        have hΔpos : 0 < deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := hPrs.2.2.2.2.2.2
        have hNcpos : 0 < Nc.eval (refA ν ((y θ).β s)) *
            deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) :=
          mul_pos (Nc.eval_pos ha_nn) hΔpos
        have hSpos : 0 < ambientS (refP ν ((y θ).β s))
            (deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s)) := by
          unfold ambientS; positivity
        have hXpos : 0 < Xstar.eval (refA ν ((y θ).β s)) *
            ambientS (refP ν ((y θ).β s))
              (deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s)) :=
          mul_pos (Xstar.eval_pos ha_nn) hSpos
        have hPΔpos : 0 < refP ν ((y θ).β s) *
            deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) :=
          mul_pos hPpos hΔpos
        have hPs_pos : 0 < Ps.eval (refA ν ((y θ).β s)) := Ps.eval_pos ha_nn
        simp only [max_lt_iff, div_lt_one hNcpos, div_lt_one hΔpos, div_lt_one hXpos,
          div_lt_one hPΔpos]
        refine ⟨by linarith [mul_pos (Nc.eval_pos ha_nn) hΔpos],
          by linarith, by linarith, by linarith, by linarith, ?_⟩
        unfold PosPoly.recip at hqs_34
        have h1' : Ps.eval (refA ν ((y θ).β s)) *
            |((y θ).state s).modeQ PF ρ χ (F θ) (T θ) hβs_min .weak| ≤
            (3 / 4) * (refP ν ((y θ).β s) *
              deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s)) := by
          calc Ps.eval (refA ν ((y θ).β s)) *
                |((y θ).state s).modeQ PF ρ χ (F θ) (T θ) hβs_min .weak|
              ≤ Ps.eval (refA ν ((y θ).β s)) *
                  ((3 / 4) * (Ps.eval (refA ν ((y θ).β s)))⁻¹ * refP ν ((y θ).β s) *
                    deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s)) :=
                mul_le_mul_of_nonneg_left hqs_34 hPs_pos.le
            _ = (3 / 4) * (refP ν ((y θ).β s) *
                  deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s)) := by
                field_simp
        linarith
      outgoing := fun θ hθ s hs hg i hi => by
        have hC := hChart_traj θ hθ
        have hps : (θ, s) ∈ Dset := (hg s ⟨hs, le_rfl⟩).1
        have hβs_min : βmin ≤ (y θ).β s := hβ_ge_min (θ, s) hps
        have hβs_0 : β₀ ≤ (y θ).β s := hβ_ge_β0 (θ, s) hps
        have hPrs := hProf_on (θ, s) hps
        have hstβ : ∀ t, ((y θ).state t).β = (y θ).β t := fun _ => rfl
        have ha_nn : 0 ≤ refA ν ((y θ).β s) := by linarith [hPrs.1]
        have hPpos : 0 < refP ν ((y θ).β s) := by linarith [hPrs.2.2.2.2.2.1]
        have hΔpos : 0 < deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := hPrs.2.2.2.2.2.2
        obtain ⟨s', hs_lt_s', hs'_lt_smax⟩ := hexists_ext θ hθ s hps.2.2
        have hs'_pos : 0 < s' := lt_of_le_of_lt hs hs_lt_s'
        obtain ⟨τ', hctx, hH3_ext, hTI, hH2, hCut, _hH3, hST, _hCT, hT_pt⟩ :=
          hTube_on θ hθ s s' hs hs_lt_s'.le hs'_pos hs'_lt_smax hg
        have ha_deriv_nonneg : ∃ a' ≥ 0,
            HasDerivWithinAt (fun t => refA ν ((y θ).β t)) a' (Ici s) s := by
          have hβs_reg : βreg < (y θ).β s := lt_of_lt_of_le hβ₀_reg hβs_0
          have hda : HasDerivAt (refA ν) (deriv (refA ν) ((y θ).β s)) ((y θ).β s) :=
            ((ha_C1.differentiableOn one_ne_zero _ hβs_reg).differentiableAt
              (Ioi_mem_nhds hβs_reg)).hasDerivAt
          have hda_pos' : 0 < deriv (refA ν) ((y θ).β s) := hda_pos _ hβs_reg
          have hβd_Icc : HasDerivWithinAt (y θ).β (((y θ).state s).phiBeta ν ρ) (Icc 0 s') s :=
            hctx.deriv_β s ⟨hs, hs_lt_s'.le⟩
          have hβd_Ici : HasDerivWithinAt (y θ).β (((y θ).state s).phiBeta ν ρ) (Ici s) s := by
            refine hβd_Icc.mono_of_mem_nhdsWithin ?_
            exact Filter.mem_of_superset (Ico_mem_nhdsGE hs_lt_s')
              (fun t ht => ⟨le_trans hs ht.1, ht.2.le⟩)
          have hcomp := hda.comp_hasDerivWithinAt s hβd_Ici
          have hTs := hT_pt s ⟨hs, le_rfl⟩ hβs_min
          have hφpos : 0 < ((y θ).state s).phiBeta ν ρ := by
            change 0 < (y θ).β s * ((y θ).state s).speedE ν ρ
            exact mul_pos (by linarith [hβ₀_two]) hTs.2.2.2.2.2.2.1
          exact ⟨deriv (refA ν) ((y θ).β s) * ((y θ).state s).phiBeta ν ρ,
            mul_nonneg hda_pos'.le hφpos.le, hcomp⟩
        have hOut_s := hOut' (F₀ θ) (T₀ θ) (F θ) (T θ) τ' (y θ) 0 s s'
          hctx (hdatum_F θ hθ) (hdatum_T θ hθ) hs hs_lt_s'
          (by rw [hC.2.1]; exact hβ₀_out) hH3_ext hTI.1 hH2 hCut.toCutResSmallOn hST hβs_min
        have hAmp_s := hAmp'' (F₀ θ) (T₀ θ) (F θ) (T θ) τ' (y θ) 0 s s'
          hctx (hdatum_F θ hθ) (hdatum_T θ hθ) hs hs_lt_s'
          (by rw [hC.2.1]; exact hβ₀_amp) hH3_ext hTI.1 hH2 hCut.toCutResSmallOn hST hβs_min
        fin_cases i
        · have hΔb_pos : 0 < deltaFlat ρ (refP ν ((y θ).β s))
              (deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s)) :=
            mul_pos hΔpos (rpow_pos_of_pos hPpos _)
          have hfa : |((y θ).state s).frameA PF ρ χ (F θ) (T θ) hβs_min .frame1| =
              sp.eps1 * deltaFlat ρ (refP ν ((y θ).β s))
                (deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s)) := by
            simp only [Yfn, hβs_min, ↓reduceDIte, shootingY, ChartState.a, ChartState.P, sc,
              hstβ, abs_div, abs_of_pos hΔb_pos] at hi
            have : |((y θ).state s).frameA PF ρ χ (F θ) (T θ) hβs_min .frame1| =
                deltaFlat ρ (refP ν ((y θ).β s))
                  (deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s)) :=
              (div_eq_one_iff_eq hΔb_pos.ne').mp hi
            simpa [sp, ShootingConstants.toSharpParams] using this
          obtain ⟨d, _, hd_pos, hd⟩ := hOut_s.1 hfa
          refine ⟨d, hd_pos, hd.congr (fun t _ => ?_) ?_⟩
          · by_cases ht : βmin ≤ (y θ).β t <;>
              simp [Yfn, ht, shootingY, ChartState.a, ChartState.P, sc, hstβ]
          · simp [Yfn, hβs_min, shootingY, ChartState.a, ChartState.P, sc, hstβ]
        · have hΔb_pos : 0 < deltaFlat ρ (refP ν ((y θ).β s))
              (deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s)) :=
            mul_pos hΔpos (rpow_pos_of_pos hPpos _)
          have hfa : |((y θ).state s).frameA PF ρ χ (F θ) (T θ) hβs_min .frame2| =
              sp.eps2 * deltaFlat ρ (refP ν ((y θ).β s))
                (deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s)) := by
            simp only [Yfn, hβs_min, ↓reduceDIte, shootingY, ChartState.a, ChartState.P, sc,
              hstβ, abs_div, abs_of_pos hΔb_pos] at hi
            have : |((y θ).state s).frameA PF ρ χ (F θ) (T θ) hβs_min .frame2| =
                deltaFlat ρ (refP ν ((y θ).β s))
                  (deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s)) :=
              (div_eq_one_iff_eq hΔb_pos.ne').mp hi
            simpa [sp, ShootingConstants.toSharpParams] using this
          obtain ⟨d, _, hd_pos, hd⟩ := hOut_s.2.1 hfa
          refine ⟨d, hd_pos, hd.congr (fun t _ => ?_) ?_⟩
          · by_cases ht : βmin ≤ (y θ).β t <;>
              simp [Yfn, ht, shootingY, ChartState.a, ChartState.P, sc, hstβ]
          · simp [Yfn, hβs_min, shootingY, ChartState.a, ChartState.P, sc, hstβ]
        · have hPf_pos : 0 < Pf.eval (refA ν ((y θ).β s)) := Pf.eval_pos ha_nn
          have hzf : |((y θ).state s).fastZf PF ρ χ (F θ) (T θ) hβs_min| =
              sp.Pf.recip (refA ν ((y θ).β s)) *
                deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) / refP ν ((y θ).β s) := by
            simp only [Yfn, hβs_min, ↓reduceDIte, shootingY, ChartState.a, ChartState.P, sc,
              hstβ, abs_mul, abs_div, abs_of_pos hPf_pos, abs_of_pos hPpos, abs_of_pos hΔpos] at hi
            change |((y θ).state s).fastZf PF ρ χ (F θ) (T θ) hβs_min| =
              (Pf.eval (refA ν ((y θ).β s)))⁻¹ *
                deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) / refP ν ((y θ).β s)
            field_simp [hPpos.ne', hΔpos.ne', hPf_pos.ne'] at hi ⊢
            linarith
          obtain ⟨d, _, hd_pos, hd⟩ := hOut_s.2.2 hzf
          obtain ⟨a', ha'_nn, ha_der⟩ := ha_deriv_nonneg
          have hgs_nn : 0 ≤ (if ht : βmin ≤ (y θ).β s then
              (refP ν ((y θ).β s) * ((y θ).state s).fastZf PF ρ χ (F θ) (T θ) ht /
                deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s)) ^ 2 else 0) := by
            simp only [hβs_min, ↓reduceDIte]; positivity
          obtain ⟨d', hd'_pos, hd'⟩ :=
            Pf.hasDerivWithinAt_mul_sq_pos (a := fun t => refA ν ((y θ).β t))
              ha_nn ha_der ha'_nn hgs_nn hd hd_pos
          refine ⟨d', hd'_pos, hd'.congr (fun t _ => ?_) ?_⟩
          · by_cases ht : βmin ≤ (y θ).β t
            · simp only [Yfn, ht, ↓reduceDIte, shootingY, ChartState.a, ChartState.P, sc, hstβ]
              ring
            · simp [Yfn, ht]
          · simp only [Yfn, hβs_min, ↓reduceDIte, shootingY, ChartState.a, ChartState.P, sc, hstβ]
            ring
        · have hPamp_pos : 0 < Pamp.eval (refA ν ((y θ).β s)) := Pamp.eval_pos ha_nn
          have hPΔ_pos : 0 < refP ν ((y θ).β s) *
              deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := mul_pos hPpos hΔpos
          have hqa : |((y θ).state s).modeQ PF ρ χ (F θ) (T θ) hβs_min .amp| =
              sp.Pamp.recip (refA ν ((y θ).β s)) * refP ν ((y θ).β s) *
                deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := by
            simp only [Yfn, hβs_min, ↓reduceDIte, shootingY, ChartState.a, ChartState.P, sc,
              hstβ, abs_mul, abs_div, abs_of_pos hPamp_pos, abs_of_pos hPΔ_pos] at hi
            change |((y θ).state s).modeQ PF ρ χ (F θ) (T θ) hβs_min .amp| =
              (Pamp.eval (refA ν ((y θ).β s)))⁻¹ * refP ν ((y θ).β s) *
                deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s)
            field_simp [hPamp_pos.ne', hPpos.ne', hΔpos.ne'] at hi ⊢
            linarith
          obtain ⟨d, _, hd_pos, hd⟩ := hAmp_s.2 hStep_i_amp hqa
          obtain ⟨a', ha'_nn, ha_der⟩ := ha_deriv_nonneg
          have hgs_nn : 0 ≤ (if ht : βmin ≤ (y θ).β s then
              (((y θ).state s).modeQ PF ρ χ (F θ) (T θ) ht .amp /
                (refP ν ((y θ).β s) *
                  deltaScale M0 ρ (refA ν ((y θ).β s)) ((y θ).β s))) ^ 2 else 0) := by
            simp only [hβs_min, ↓reduceDIte]; positivity
          obtain ⟨d', hd'_pos, hd'⟩ :=
            Pamp.hasDerivWithinAt_mul_sq_pos (a := fun t => refA ν ((y θ).β t))
              ha_nn ha_der ha'_nn hgs_nn hd hd_pos
          refine ⟨d', hd'_pos, hd'.congr (fun t _ => ?_) ?_⟩
          · by_cases ht : βmin ≤ (y θ).β t
            · simp only [Yfn, ht, ↓reduceDIte, shootingY, ChartState.a, ChartState.P, sc, hstβ]
              ring
            · simp [Yfn, ht]
          · simp only [Yfn, hβs_min, ↓reduceDIte, shootingY, ChartState.a, ChartState.P, sc, hstβ]
            ring }
  -- Helper: along any trapped trajectory, `ChartTrajectory` holds on `[0, ∞)`
  have hChart_trapped : ∀ θ ∈ cube 4, (∀ s ≥ shootData.s₀, shootData.tube θ s) →
      ChartTrajectory ρ 0 (y θ).β (y θ).K (fun s => ((y θ).state s).A)
        (fun s => ((y θ).state s).a ν) (fun s => ((y θ).state s).mu ν) (y θ).τ K₀ 1 := by
    intro θ hθ htrap
    have hC := hChart_traj θ hθ
    have hIci_sub : Ici (0 : ℝ) ⊆ {s | 0 ≤ s ∧ (s : EReal) < smax θ} := fun s hs =>
      ⟨hs, (htrap s hs).1.2.2⟩
    have hTraj_Ici := hC.2.2.2.2.2.2.2.1.mono (s₀' := 0) hIci_sub hβch_min
    rcases hTraj_Ici.1 with ⟨_, _, hIci_cβ, _, _, _, hIci_cτ, hIci_dβ, _, _, _, hIci_dτ, _, _⟩
    have hTube_s : ∀ s ≥ 0,
        let ys := (y θ).state s
        1 / 2 ≤ ys.A ∧ ys.A ≤ 2 ∧ K₀ / 2 < (y θ).K s ∧ (y θ).K s ≤ K₀ ∧
        pExp ρ * ys.B ρ * ys.mu ν ≤ ys.a ν ∧
        2 * calWdot ((y θ).β s) ≤ pExp ρ * ys.B ρ := by
      intro s hs
      obtain ⟨_, _, _, _, _, _, _, _, _, hT_pt⟩ :=
        hTube_on θ hθ s (s + 1) hs (by linarith) (by linarith) (htrap (s + 1) (by linarith)).1.2.2
          (fun t ht => htrap t ht.1)
      have hβs := hβ_ge_min (θ, s) (htrap s hs).1
      have hTs := hT_pt s ⟨hs, le_rfl⟩ hβs
      exact ⟨hTs.2.2.1, hTs.2.2.2.1, hTs.2.2.2.2.1, hTs.2.2.2.2.2.1,
        hTs.2.2.2.2.2.2.2.2.1, hTs.2.2.2.2.2.2.2.2.2.1⟩
    refine
      { two_le_rho := hρ
        K₀_pos := hK₀_pos
        a₀_pos := one_pos
        cont_β := hIci_cβ
        cont_τ := hIci_cτ
        deriv_β := fun s hs => (hIci_dβ s hs.le).hasDerivAt (Ici_mem_nhds hs)
        deriv_τ := fun s hs => by
          have hAt := (hIci_dτ s hs.le).hasDerivAt (Ici_mem_nhds hs)
          refine hAt.congr_deriv ?_
          unfold ChartState.phiTau ChartState.lam ChartState.A
          dsimp only [ChartTraj.state]
          rw [sq, ← Real.exp_add, ← Real.exp_add]
          congr 1; ring
        β_gt_one := fun s hs => by
          have := hβ_ge_β0 (θ, s) (htrap s hs).1
          linarith [hβ₀_two]
        A_bounds := fun s hs => ⟨(hTube_s s hs).1, (hTube_s s hs).2.1⟩
        K_bounds := fun s hs => ⟨(hTube_s s hs).2.2.1, (hTube_s s hs).2.2.2.1⟩
        μ_nonneg := fun s hs => (hProf_on (θ, s) (htrap s hs).1).2.2.1
        a_lower := fun s hs => (hProf_on (θ, s) (htrap s hs).1).1
        small_μ := fun s hs => (hTube_s s hs).2.2.2.2.1
        small_W := fun s hs => (hTube_s s hs).2.2.2.2.2 }
  -- Classical solution along `Dset` for `s > 0`
  have hSol_on : ∀ θ ∈ cube 4, ∀ s > 0, (θ, s) ∈ Dset →
      IsClassicalSolution ν (expPow ρ) (F₀ θ) (T₀ θ) ((y θ).τ s) (F θ) (T θ) := by
    intro θ hθ s hs hp
    have hC := hChart_traj θ hθ
    have hP := hPhys_sol θ hθ
    rcases hC.2.2.2.2.2.2.2.1.1 with
      ⟨hC_dom, _, _, _, _, _, hC_cτ, _, _, _, _, hC_dτ, _, _⟩
    have hτ_lt : ((y θ).τ s : EReal) < τmax θ :=
      (hC_dom s ⟨hs.le, hp.2.2⟩).2.2.2.2.2.2
    have hIcc_sub : Icc 0 s ⊆ {t | 0 ≤ t ∧ (t : EReal) < smax θ} := fun t ht =>
      ⟨ht.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ht.2) hp.2.2⟩
    have hcont_τ : ContinuousOn (y θ).τ (Icc 0 s) := hC_cτ.mono hIcc_sub
    have hmono_τ : StrictMonoOn (y θ).τ (Icc 0 s) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 s) hcont_τ ?_
      intro t ht
      rw [interior_Icc] at ht
      have hd := hC_dτ t (hIcc_sub ⟨ht.1.le, ht.2.le⟩)
      have hAt : HasDerivAt (y θ).τ (((y θ).state t).phiTau ρ) t :=
        hd.hasDerivAt (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2)
          (fun r hr => hIcc_sub ⟨hr.1.le, hr.2.le⟩))
      rw [hAt.deriv]
      unfold ChartState.phiTau ChartState.lam
      exact pow_pos (Real.exp_pos _) 2
    have hτ_pos : 0 < (y θ).τ s := by
      have hlt := hmono_τ ⟨le_rfl, hs.le⟩ ⟨hs.le, le_rfl⟩ hs
      rwa [hC.2.2.2.2.1] at hlt
    exact hP.2.1 ((y θ).τ s) hτ_pos hτ_lt
  -- Trapped trajectory extras: `ChartCtx`, `IsChartTrajOn'` on `Ici 0`, `RegionalHypH2`
  have hTrapped_extras : ∀ θ ∈ cube 4, (∀ s ≥ shootData.s₀, shootData.tube θ s) →
      ∀ τinf : ℝ, Tendsto (y θ).τ atTop (𝓝 τinf) →
      (∀ s > 0, ChartCtx ν ρ (F₀ θ) (T₀ θ) ((y θ).τ (s + 1)) (F θ) (T θ) (y θ) 0 s) ∧
      (y θ).IsChartTrajOn' PF ρ χ βmin ((y θ).K 0) (τinf : EReal) (F θ) (T θ) 0 (Ici 0) ∧
      (∀ s ≥ 0, RegionalHypH2 ν ρ C χ sc.M0 Nδ Nn Cstar S0 Ccap (F θ) (T θ) (y θ) 0 s) := by
    intro θ hθ htrap τinf hτlim
    have hC := hChart_traj θ hθ
    have hP := hPhys_sol θ hθ
    have hIci_sub : Ici (0 : ℝ) ⊆ {s | 0 ≤ s ∧ (s : EReal) < smax θ} := fun s hs =>
      ⟨hs, (htrap s hs).1.2.2⟩
    have hTraj_Ici := hC.2.2.2.2.2.2.2.1.mono (s₀' := 0) hIci_sub hβch_min
    have hstrict_τ : StrictMonoOn (y θ).τ (Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0) hTraj_Ici.1.2.2.2.2.2.2.1 ?_
      intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 < t := ht
      have hd := (hTraj_Ici.1.2.2.2.2.2.2.2.2.2.2.2.1 t (Set.mem_Ici.mpr ht0.le)).hasDerivAt
        (Ici_mem_nhds ht0)
      rw [hd.deriv]
      unfold ChartState.phiTau ChartState.lam
      exact pow_pos (Real.exp_pos _) 2
    have hτ_lt_inf : ∀ s ≥ 0, (y θ).τ s < τinf := by
      intro s hs
      have hle : (y θ).τ (s + 1) ≤ τinf := by
        refine ge_of_tendsto hτlim ?_
        filter_upwards [eventually_ge_atTop (s + 1)] with t ht
        rcases eq_or_lt_of_le ht with rfl | hlt
        · exact le_rfl
        · exact (hstrict_τ (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) hlt).le
      exact lt_of_lt_of_le
        (hstrict_τ (Set.mem_Ici.mpr hs) (Set.mem_Ici.mpr (by linarith)) (by linarith)) hle
    refine ⟨fun s hs => ?_, ?_, fun s hs => ?_⟩
    · have hTraj_s := hC.2.2.2.2.2.2.2.1.mono (s₀' := 0)
        (fun t (ht : t ∈ Icc 0 s) => ⟨ht.1, (htrap t ht.1).1.2.2⟩) le_rfl
      have hsol_s1 := hSol_on θ hθ (s + 1) (by linarith) (htrap (s + 1) (by linarith)).1
      have hτs1_lt : ((y θ).τ (s + 1) : EReal) < τmax θ :=
        (hTraj_Ici.1.1 (s + 1) (Set.mem_Ici.mpr (by linarith))).2.2.2.2.2.2
      have hpt' := hP.2.2.2.2.2.2.2.2.1
      have hdenom : ∀ t ∈ Icc 0 s, calWdot ((y θ).β t) < pExp ρ * ((y θ).state t).B ρ := by
        intro t ht
        have hdom_t := hTraj_s.1.1 t ht
        have hβ_gt : βch < (y θ).β t := hdom_t.1
        have hK_lo : C.Kminus / 4 ≤ (y θ).K t := by
          have h1 : K₀ / 4 < (y θ).K t := hdom_t.2.1
          linarith
        have hK_hi : (y θ).K t ≤ 2 * C.Kplus := by
          have h2 : (y θ).K t < 2 * K₀ := hdom_t.2.2.1
          linarith
        have h2W := (hβch_prop ((y θ).β t) hβ_gt.le ((y θ).K t) ⟨hK_lo, hK_hi⟩).1
        have hWpos : 0 < calWdot ((y θ).β t) := calWdot_pos_of_one_lt' (lt_of_le_of_lt hβch_one hβ_gt)
        change calWdot ((y θ).β t) < pExp ρ * chartB ρ ((y θ).β t) ((y θ).K t)
        linarith
      exact ChartCtx.of_isChartTrajOn' hs hTraj_s hsol_s1
        (fun τ hτ X => (hpt' τ hτ.1 (lt_trans (EReal.coe_lt_coe_iff.mpr hτ.2) hτs1_lt) X).1)
        (fun τ hτ X => (hpt' τ hτ.1 (lt_trans (EReal.coe_lt_coe_iff.mpr hτ.2) hτs1_lt) X).2.1)
        (fun τ hτ X => (hpt' τ hτ.1 (lt_trans (EReal.coe_lt_coe_iff.mpr hτ.2) hτs1_lt) X).2.2.1)
        (fun τ hτ X => (hpt' τ hτ.1 (lt_trans (EReal.coe_lt_coe_iff.mpr hτ.2) hτs1_lt) X).2.2.2.2)
        (fun t ht => hstrict_τ (Set.mem_Ici.mpr ht.1) (Set.mem_Ici.mpr (by linarith))
          (by linarith [ht.2]))
        hβch_one hK₀_pos hdenom
    · rw [hC.2.2.1]
      refine ⟨⟨fun s hs => ?_, hTraj_Ici.1.2.1, hTraj_Ici.1.2.2.1, hTraj_Ici.1.2.2.2.1,
        hTraj_Ici.1.2.2.2.2.1, hTraj_Ici.1.2.2.2.2.2.1, hTraj_Ici.1.2.2.2.2.2.2.1,
        hTraj_Ici.1.2.2.2.2.2.2.2.1, hTraj_Ici.1.2.2.2.2.2.2.2.2.1,
        hTraj_Ici.1.2.2.2.2.2.2.2.2.2.1, hTraj_Ici.1.2.2.2.2.2.2.2.2.2.2.1,
        hTraj_Ici.1.2.2.2.2.2.2.2.2.2.2.2.1, hTraj_Ici.1.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hTraj_Ici.1.2.2.2.2.2.2.2.2.2.2.2.2.2⟩, hTraj_Ici.2⟩
      obtain ⟨d1, d2, d3, d4, d5, d6, _⟩ := hTraj_Ici.1.1 s hs
      exact ⟨d1, d2, d3, d4, d5, d6, EReal.coe_lt_coe_iff.mpr (hτ_lt_inf s hs)⟩
    · obtain ⟨_, _, _, _, hH2, _, _, _, _, _⟩ :=
        hTube_on θ hθ s (s + 1) hs (by linarith) (by linarith) (htrap (s + 1) (by linarith)).1.2.2
          (fun t ht => htrap t ht.1)
      exact hH2
  -- the remaining time along a trapped trajectory
  have hRemain : ∀ θ ∈ cube 4, (∀ s ≥ shootData.s₀, shootData.tube θ s) →
      ∀ τinf : ℝ, Tendsto (y θ).τ atTop (𝓝 τinf) →
      Tendsto (fun s => (τinf - (y θ).τ s) * (2 * refA ν ((y θ).β s)) / ((y θ).state s).lam ρ ^ 2) atTop (𝓝 1) := by
    intro θ hθ htrap τinf hτlim
    have hC := hChart_traj θ hθ
    obtain ⟨_, hTraj_inf, _⟩ := hTrapped_extras θ hθ htrap τinf hτlim
    have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith only [hν1], hν2.le⟩
    have hch := Terminal.tchart_of hTraj_inf (by rw [hC.2.2.1]; exact hChart_trapped θ hθ htrap)
    refine Terminal.remaining_time hνI hch hτlim ?_
    have hβlim : Tendsto (y θ).β atTop atTop := hch.ch.tendsto_beta
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨S, hS⟩ := eventually_atTop.mp ((hβlim.eventually (DatumShape.ev_poly_delta hνI hρ sc.M0
      (PosPoly.const 2 two_pos) (half_pos hη))).and (eventually_ge_atTop (0 : ℝ)))
    refine ⟨S, fun s hs => ?_⟩
    obtain ⟨h1, hs0⟩ := hS s hs
    obtain ⟨_, _, _, _, _, _, _, _, _, hT_pt⟩ :=
      hTube_on θ hθ s (s + 1) hs0 (by linarith only) (by linarith only [hs0])
        (htrap (s + 1) (by linarith only [hs0])).1.2.2 (fun t ht => htrap t ht.1)
    have h2 := (hT_pt s ⟨hs0, le_rfl⟩ (hβ_ge_min (θ, s) (htrap s hs0).1)).2.1
    rw [PosPoly.eval_const] at h1
    rw [Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (h2.trans h1) (half_lt_self hη)
  -- `K_∞`, the expansion at the origin and the terminal profile along a trapped trajectory
  have hLimits : ∀ θ ∈ cube 4, (∀ s ≥ shootData.s₀, shootData.tube θ s) →
      ∀ τinf : ℝ, Tendsto (y θ).τ atTop (𝓝 τinf) →
      ∃ Kinf : ℝ, 0 < Kinf ∧ Tendsto (y θ).K atTop (𝓝 Kinf) ∧
        Tendsto (fun τ => T θ τ 0 - (Real.log (1 / (τinf - τ))) ^ (1 / (ρ : ℝ)))
          (𝓝[<] τinf) (𝓝 (-Kinf)) ∧
        (∀ r > 0, ∃ M : ℝ, ∀ τ ∈ Ico 0 τinf, ∀ X : ℝ, r ≤ |X| → |T θ τ X| ≤ M) ∧
        ∃ Tstar : ℝ → ℝ,
          (∀ X : ℝ, X ≠ 0 → Tendsto (fun τ => T θ τ X) (𝓝[<] τinf) (𝓝 (Tstar X))) ∧
          Tendsto (fun X => Tstar X - (Real.log (1 / |X| ^ 2)) ^ (1 / (ρ : ℝ)))
            (𝓝[≠] 0) (𝓝 0) ∧
          Tendsto (fun X =>
            let U := Real.log (1 / |X| ^ 2)
            Tstar X ^ ρ -
              (U + (2 / pExp ρ) * Real.log U + 2 * Real.log (Real.log U) +
                Real.log (2 * ν * ((ρ : ℝ) * Kinf / pExp ρ) ^ 2)))
            (𝓝[≠] 0) (𝓝 0) := by
    intro θ hθ htrap τinf hτlim
    have hC := hChart_traj θ hθ
    have hβ0_min' : βmin ≤ (y θ).β 0 := by rw [hC.2.1]; exact hβ₀_min
    have htube_all : ∀ s ≥ 0, ∃ hβ : βmin ≤ (y θ).β s,
        TubeP1_P5On PF ρ χ sc (F θ) (T θ) (y θ) (Ici 0) s hβ := fun s hs => by
      have hβs := hβ_ge_min (θ, s) (htrap s hs).1
      refine ⟨hβs, ?_, ?_⟩
      · simpa [shootData, Yfn, hβs] using (htrap s hs).2.1
      · simpa [shootData, φfn, hβs] using (htrap s hs).2.2
    have hdatum_fam : ∃ α : Fin 4 → ℝ,
        InAlphaRange ρ sc.M0 sc.Pf sc.Pamp (refA ν ((y θ).β 0)) (refP ν ((y θ).β 0)) ((y θ).β 0) α ∧
        ∀ X, F₀ θ X = familyF0 PF ρ C χ ((y θ).β 0) ((y θ).K 0) hβ0_min' α X ∧
             T₀ θ X = familyT0 PF ρ C χ ((y θ).β 0) ((y θ).K 0) hβ0_min' α X := by
      refine ⟨αOf θ, ?_, fun X => ?_⟩
      · change InAlphaRange ρ M0 Pf Pamp (refA ν ((y θ).β 0)) (refP ν ((y θ).β 0)) ((y θ).β 0) (αOf θ)
        rw [hC.2.1]
        exact hαOf_range θ hθ
      · simp [F₀, T₀, hC.2.1, hC.2.2.1]
    obtain ⟨hCtx_all, hTraj_inf, hH2_all⟩ := hTrapped_extras θ hθ htrap τinf hτlim
    obtain ⟨Kinf, hKinf_pos, hKlim, hTlim⟩ :=
      hOrig' (F₀ θ) (T₀ θ) (F θ) (T θ) τinf (y θ) hβ0_min'
        (hdatum_F θ hθ) (hdatum_T θ hθ)
        (by rw [hC.2.1]; exact hβ₀_orig) (by rw [hC.2.2.1]; exact hK₀_lo)
        (by rw [hC.2.2.1]; exact hK₀_hi) hC.2.2.2.2.1
        hdatum_fam hCtx_all hTraj_inf htube_all hH2_all
        (by rw [hC.2.2.1]; exact hChart_trapped θ hθ htrap)
        hτlim
    exact ⟨Kinf, hKinf_pos, hKlim, hTlim,
      hTerm' (F₀ θ) (T₀ θ) (F θ) (T θ) τinf Kinf (y θ) hβ0_min'
        (hdatum_F θ hθ) (hdatum_T θ hθ)
        (by rw [hC.2.1]; exact hβ₀_term) (by rw [hC.2.2.1]; exact hK₀_lo)
        (by rw [hC.2.2.1]; exact hK₀_hi) hC.2.2.2.2.1 hKinf_pos hKlim
        hdatum_fam hCtx_all hTraj_inf htube_all hH2_all
        (by rw [hC.2.2.1]; exact hChart_trapped θ hθ htrap)
        hτlim⟩
  -- Assemble `BlowupFramework ν ρ` + extra data
  let fw : BlowupFramework ν ρ :=
    { F₀ := F₀
      T₀ := T₀
      datum_F := hdatum_F
      datum_T := hdatum_T
      F := F
      T := T
      shoot := shootData
      β := fun θ => (y θ).β
      K := fun θ => (y θ).K
      A := fun θ s => ((y θ).state s).A
      a := fun θ s => ((y θ).state s).a ν
      μ := fun θ s => ((y θ).state s).mu ν
      τ := fun θ => (y θ).τ
      K₀ := K₀
      a₀ := 1
      solution := hSol_on
      tau_init := fun θ hθ => (hChart_traj θ hθ).2.2.2.2.1
      chart := hChart_trapped
      origin := fun θ hθ htrap τinf hτlim => by
        obtain ⟨Kinf, hKinf_pos, _, hTlim, _⟩ := hLimits θ hθ htrap τinf hτlim
        exact ⟨Kinf, hKinf_pos, hTlim⟩
      terminal := fun θ hθ htrap τinf hτlim => by
        obtain ⟨_, _, _, _, hbdd, _⟩ := hLimits θ hθ htrap τinf hτlim
        exact hbdd }
  refine ⟨hβ₀_min, αOf, fw, y, hαOf_cont, hαOf_range, fun θ _ => ⟨rfl, rfl⟩,
    fun θ hθ => ⟨(hChart_traj θ hθ).2.2.2.1, fun hβ => (hInit_at θ hθ hβ).2.2.2.2.2.1⟩,
    rfl, rfl, rfl, rfl, rfl,
    fun θ hθ => ⟨(hChart_traj θ hθ).2.1, (hChart_traj θ hθ).2.2.1, (hChart_traj θ hθ).2.2.2.2.1⟩,
    fun θ hθ X => ?_, fun θ hθ htrap τinf hτlim => ?_⟩
  · have hcap := hdata_caps_init θ hθ X
    have hTh_eq : (initStateOfAlpha PF β₀ K₀ hβ₀_min (αOf θ)).Theta ρ =
        ((y θ).state 0).Theta ρ := by
      unfold ChartState.Theta initStateOfAlpha
      simp only [ChartTraj.state, (hChart_traj θ hθ).2.1, (hChart_traj θ hθ).2.2.1]
    rw [← hTh_eq]
    exact hcap
  · obtain ⟨_, hTraj_inf, hH2_all⟩ := hTrapped_extras θ hθ htrap τinf hτlim
    rw [(hChart_traj θ hθ).2.2.1] at hTraj_inf
    refine ⟨hTraj_inf, fun s hs => ?_, hH2_all, fun s hs => hβ_ge_β0 (θ, s) (htrap s hs).1,
      hRemain θ hθ htrap τinf hτlim, hLimits θ hθ htrap τinf hτlim⟩
    have hβs := hβ_ge_min (θ, s) (htrap s hs).1
    refine ⟨hβs, ?_, ?_⟩
    · simpa [fw, shootData, Yfn, hβs] using (htrap s hs).2.1
    · simpa [fw, shootData, φfn, hβs] using (htrap s hs).2.2

/-! ### Continuity of `λ²` along a chart trajectory -/

/-- `s ↦ λ(s)²` is continuous along a chart trajectory with `β > 1`, `K > 0`. -/
lemma chart_lam_sq_continuousOn {ρ : ℕ} {y : ChartTraj} {J : Set ℝ} (hρ : 0 < (ρ : ℝ))
    (hβ : ContinuousOn y.β J) (hK : ContinuousOn y.K J) (hh : ContinuousOn y.h J)
    (hβ1 : ∀ r ∈ J, 1 < y.β r) (hK0 : ∀ r ∈ J, 0 < y.K r) :
    ContinuousOn (fun r => (y.state r).lam ρ ^ 2) J := by
  have hB : ContinuousOn (fun r => chartB ρ (y.β r) (y.K r)) J := by
    unfold chartB
    refine (hβ.div (continuousOn_const.mul hK) fun r hr => (mul_pos hρ (hK0 r hr)).ne').rpow_const
      fun r hr => Or.inl (div_pos (lt_trans one_pos (hβ1 r hr)) (mul_pos hρ (hK0 r hr))).ne'
  have hW : ContinuousOn (fun r => calW (y.β r)) J := by
    unfold calW
    have hl : ContinuousOn (fun r => Real.log (y.β r)) J :=
      hβ.log fun r hr => (lt_trans one_pos (hβ1 r hr)).ne'
    exact (continuousOn_const.mul hl).add
      (continuousOn_const.mul (hl.log fun r hr => (Real.log_pos (hβ1 r hr)).ne'))
  exact ((Real.continuous_exp.comp_continuousOn (((hW.sub hB).div_const 2).add hh)).pow 2)

/-! ### The statements of Part VII for every range `[K_-, K_+]`, radius and cutoff -/

/-- **All statements of Part VII** for one profile family and for every radius `R`, every cutoff function and every
compact range `[K_-, K_+] ⊂ (0, ∞)`, with cuts `(K1)`–`(K4)` chosen in the order of the paper; and the description of the
data `D(α)` for all tube constants. -/
theorem partVII_general :
    ∃ εstar : ℝ, 0 < εstar ∧
      ∀ (ν : ℝ) (ρ : ℕ), 2 / 3 < ν → ν < 1 → ν⁻¹ < 1 + εstar → 2 ≤ ρ → pExp ρ < ν⁻¹ →
        ∃ (wPin : ℝ → ℝ) (βmin : ℝ) (PF : ProfileFamily ν wPin βmin),
          Dyn.VIIC.Need.OriginInputs ν βmin ∧
          ∀ (R Km Kp : ℝ) (χ : ℝ → ℝ), 0 < R → 0 < Km → Km ≤ Kp → IsPhysCutoff R χ →
            ∃ C : CutsData, C.R = R ∧ C.Kminus = Km ∧ C.Kplus = Kp ∧
              FinalPartVIIStatements PF ρ C χ ∧
              ∀ M₀ Pf Pamp : PosPoly, 1 ≤ Pf.coeff 0 → 1 ≤ Pamp.coeff 0 → DatumForm PF ρ C χ M₀ Pf Pamp := by
  obtain ⟨wPin₀, hwPin₀⟩ := exists_pinWeight
  obtain ⟨ε_fam, hε_fam_pos, hfam_all⟩ := final_columns
  obtain ⟨ε_ker, hker_win⟩ := K.kernelWindow_proved hwPin₀
  refine ⟨min ε_fam (min ε_ker K.kernelEpsStar),
    lt_min hε_fam_pos (lt_min hker_win.pos K.kernelEpsStar_pos), ?_⟩
  intro ν ρ hν1 hν2 hε_lt hρ hpL
  have hν0 : 0 < ν := by linarith only [hν1]
  have hL1 : 1 < ν⁻¹ := one_lt_inv_iff₀.mpr ⟨hν0, hν2⟩
  have hL2_fam : ν⁻¹ < 1 + ε_fam :=
    lt_of_lt_of_le hε_lt (by linarith [min_le_left ε_fam (min ε_ker K.kernelEpsStar)])
  have hL2_ker : ν⁻¹ < 1 + K.kernelEpsStar :=
    lt_of_lt_of_le hε_lt
      (by linarith [min_le_right ε_fam (min ε_ker K.kernelEpsStar),
                    min_le_right ε_ker K.kernelEpsStar])
  obtain ⟨⟨Φ⟩, hcol⟩ := hfam_all hL1 hL2_fam hwPin₀
  have hF : FinalColumns Φ.PF := hcol Φ
  have hH : (6 : ℝ) ≤ 6 := le_rfl
  have hJsp : (4 : ℝ) ≤ 4 := le_rfl
  have hH0 : (8 : ℝ) ≤ 8 := le_rfl
  obtain ⟨Kf_S, hKf_S⟩ := S.cutsK2_final Φ 6 8
  obtain ⟨K_hot, _, hTube_all⟩ := C.rc9_tubeimplies_final_exists_Kin Φ hH
  obtain ⟨K_phase, _, hPhase_all⟩ := A.fimiv7_phase_final Φ hH
  obtain ⟨K_o, hOut_all⟩ := uc8_outgoing_of_tracks Φ hL2_ker hH
  obtain ⟨K_amb, hAmb_all⟩ := uc8_ambient_of_tracks Φ hL2_ker hH
  refine ⟨wPin₀, Φ.β₁, Φ.PF, K.originInputs_final Φ, fun R Km Kp χ hR hKm hKmp hχ => ?_⟩
  let Kin_lb : ℝ := max (max K_hot K_phase) (max K_o K_amb)
  let Ccut : CutsData :=
    mkCutsData_final 6 4 8 R Km Kp hH hJsp hH0 hR hKm hKmp Kf_S Kin_lb 0 0
  have hCH : Ccut.H = 6 := mkCutsData_final_H ..
  have hCH0 : Ccut.H0 = 8 := mkCutsData_final_H0 ..
  have hCR : Ccut.R = R := rfl
  have hKf_lb : Kf_S ≤ Ccut.Kf := le_mkCutsData_final_Kf ..
  have hKin_lb : Kin_lb ≤ Ccut.Kin := le_mkCutsData_final_Kin ..
  have hK2 : CutsK2 Φ.PF Ccut := hKf_S Ccut hCH hCH0 hKf_lb
  have hFamC : uc8_familylemma_final_statement Φ.PF ρ Ccut χ :=
    B.uc8_familylemma_final_of_cutsK2 Φ ρ Ccut χ hK2
  have hAdmC : rc9_admissible_statement' Φ.PF ρ Ccut χ :=
    rc9_admissible_final Φ hF ρ Ccut χ (uc8_familylemma_final_imp hFamC)
  have hTubeC : rc9_tubeimplies_final_statement Φ.PF ρ Ccut χ :=
    hTube_all ρ Ccut χ hCH.le
      (mkCutsData_final_Kc_ge21 ..)
      (mkCutsData_final_Kh_hot ..)
      (((le_max_left K_hot K_phase).trans (le_max_left _ _)).trans hKin_lb)
      (mkCutsData_final_M_hot ..)
      hAdmC
      (S.tubeImpliesInputs_part1_final Φ ρ Ccut χ)
  have hPhaseC : fimiv7_phase_statement' Φ.PF ρ Ccut χ :=
    hPhase_all ρ Ccut χ hCH (((le_max_right K_hot K_phase).trans (le_max_left _ _)).trans hKin_lb)
  have hOutC : uc8_outgoing_statement' Φ.PF ρ Ccut χ :=
    hOut_all ρ Ccut χ hCH (((le_max_left K_o K_amb).trans (le_max_right _ _)).trans hKin_lb)
  have hAmbC : uc8_ambient_final_statement Φ.PF ρ Ccut χ :=
    hAmb_all ρ Ccut χ hCH (((le_max_right K_o K_amb).trans (le_max_right _ _)).trans hKin_lb)
  exact ⟨Ccut, hCR, rfl, rfl,
    ⟨mkCutsData_final_Kh_cut _ _ _ _ _ _ hH hJsp hH0 hR hKm hKmp _ _ _ _ hν1 hpL,
     mkCutsData_final_Kin_ge_pin ..,
     hχ,
     hK2,
     K.profileMainsecBounds_final Φ Ccut,
     hPhaseC,
     B.uc8_weak_final Φ ρ Ccut χ,
     B.uc8_amp_final Φ ρ Ccut χ,
     hOutC,
     hAmbC,
     hFamC,
     hAdmC,
     ⟨G.betaCont Φ,
      G.rc9_chart_above_final Φ ρ Ccut χ hAdmC (G.betaCont Φ),
      G.rc9_cont_at_betaCont Φ ρ Ccut χ⟩,
     hTubeC,
     G.rc9_initialstate_final Φ hFamC hAdmC,
     K.evo_origin_final Φ ρ Ccut χ,
     E.evo_terminal_final Φ ρ Ccut χ⟩,
    fun M₀ Pf Pamp hPf hPamp => datum_description Φ hF hρ hpL Ccut hχ hK2 hAdmC M₀ Pf Pamp hPf hPamp⟩

/-! ### The main theorem with its corollaries -/

/-- **The blowup set** of a temperature `T` at the time `τ_∞`: the points near which `T` is not bounded on
`[0, τ_∞)`. -/
def blowupSet (T : ℝ → ℝ → ℝ) (τinf : ℝ) : Set ℝ :=
  {X | ∀ ε > 0, ¬ ∃ M : ℝ, ∀ τ ∈ Ico 0 τinf, ∀ X' : ℝ, |X' - X| < ε → |T τ X'| ≤ M}

/-- If `T(τ, 0) → ∞` as `τ ↑ τ_∞` and `T` is bounded for `|X| ≥ r`, for every `r > 0`, then the blowup set is `{0}`. -/
theorem blowupSet_eq_zero {T : ℝ → ℝ → ℝ} {τinf : ℝ} (hτ : 0 < τinf)
    (h0 : Tendsto (fun τ => T τ 0) (𝓝[<] τinf) atTop)
    (hb : ∀ r > 0, ∃ M : ℝ, ∀ τ ∈ Ico 0 τinf, ∀ X : ℝ, r ≤ |X| → |T τ X| ≤ M) :
    blowupSet T τinf = {0} := by
  ext X
  rw [mem_singleton_iff]
  constructor
  · intro hX
    by_contra hne
    have hpos : 0 < |X| / 2 := half_pos (abs_pos.mpr hne)
    obtain ⟨M, hM⟩ := hb (|X| / 2) hpos
    refine hX (|X| / 2) hpos ⟨M, fun τ hτ' X' hX' => hM τ hτ' X' ?_⟩
    have h1 := abs_sub_abs_le_abs_sub X X'
    rw [abs_sub_comm X X'] at h1
    linarith only [h1, hX']
  · rintro rfl ε hε ⟨M, hM⟩
    have h1 : ∀ᶠ τ in 𝓝[<] τinf, M + 1 ≤ T τ 0 := h0.eventually (eventually_ge_atTop _)
    have h2 : ∀ᶠ τ in 𝓝[<] τinf, τ ∈ Ioo 0 τinf := Ioo_mem_nhdsLT hτ
    obtain ⟨τ, h3, h4⟩ := (h1.and h2).exists
    have h5 := hM τ ⟨h4.1.le, h4.2⟩ 0 (by rw [sub_zero, abs_zero]; exact hε)
    linarith only [h3, h5, le_abs_self (T τ 0)]

/-- **The conclusion of Proposition `ct20:intervals`** for the data `(F₀, T₀)` with support in `[-r, r]`: for every family
`(F^R, T^R)`, `R > r`, of classical solutions of the Neumann problem on `(-R, R)` with these data on `[0, τ_R)` which are
maximal (if `τ_R < ∞` then `T^R` is unbounded), `sup_{τ < τ_R} ‖T^R(τ)‖_{L^∞(-R, R)} → ∞` as `R → ∞`. -/
def NeumannIntervalsBlowup (ν : ℝ) (ρ : ℕ) (F₀ T₀ : ℝ → ℝ) (r : ℝ) : Prop :=
  ∀ (τR : ℝ → EReal) (FR TR : ℝ → ℝ → ℝ → ℝ),
    (∀ R > r, ∀ τ' : ℝ, 0 < τ' → (τ' : EReal) ≤ τR R →
      IsNeumannSolution ν (expPow ρ) F₀ T₀ R τ' (FR R) (TR R)) →
    (∀ R > r, τR R ≠ ⊤ → ∀ M : ℝ,
      ∃ τ : ℝ, 0 ≤ τ ∧ (τ : EReal) < τR R ∧ ∃ X ∈ Icc (-R) R, M < TR R τ X) →
    ∀ N : ℝ, ∃ R₀, ∀ R ≥ R₀,
      ∃ τ : ℝ, 0 ≤ τ ∧ (τ : EReal) < τR R ∧ ∃ X ∈ Icc (-R) R, N ≤ TR R τ X

/-- Proposition `ct20:intervals` for every solution on the line whose temperature tends to infinity at the origin. -/
theorem neumannIntervalsBlowup_of_solution {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) {ρ : ℕ} {F₀ T₀ : ℝ → ℝ}
    (hF₀ : IsAdmissibleDatum F₀) (hT₀ : IsAdmissibleDatum T₀) {τinf : ℝ} {F T : ℝ → ℝ → ℝ}
    (hsol : IsClassicalSolution ν (expPow ρ) F₀ T₀ τinf F T)
    (hlim : Tendsto (fun τ => T τ 0) (𝓝[<] τinf) atTop)
    {r : ℝ} (hr : 0 ≤ r) (hsupp : ∀ X, r < |X| → F₀ X = 0 ∧ T₀ X = 0) :
    NeumannIntervalsBlowup ν ρ F₀ T₀ r := by
  intro τR FR TR hN halt
  have hbdd : ∀ u : ℝ → ℝ, IsAdmissibleDatum u → ∃ K, ∀ X, 0 ≤ u X ∧ u X ≤ K := by
    intro u hu
    have hb := hu.smooth.continuous.bddAbove_range_of_hasCompactSupport hu.compactSupport
    exact ⟨⨆ x, u x, fun X => ⟨hu.nonneg X, le_ciSup hb X⟩⟩
  obtain ⟨K₁, hK₁⟩ := hbdd F₀ hF₀
  obtain ⟨K₂, hK₂⟩ := hbdd T₀ hT₀
  have hblow : ∀ N : ℝ, ∃ τ ∈ Ico 0 τinf, ∃ X, N ≤ T τ X := by
    intro N
    obtain ⟨τ, hτ1, hτ2⟩ :=
      ((hlim.eventually (eventually_ge_atTop N)).and (Ioo_mem_nhdsLT hsol.pos_time)).exists
    exact ⟨τ, ⟨hτ2.1.le, hτ2.2⟩, 0, hτ1⟩
  exact neumann_intervals hν0 hν1 (fun y => (expPow_pos ρ y).le) (contDiff_expPow ρ) hr hK₁ hK₂
    (fun X hX => (hsupp X hX).1) (fun X hX => (hsupp X hX).2) hsol hblow τR FR TR hN halt

/-- **Theorem `rc9:main` with Corollaries `evo:origin` and `evo:terminal` and Proposition `ct20:intervals`** (paper
lines 30584, 30669, 30707, 30905).

There is `ε_* > 0` such that for `ν ∈ (2/3, 1)` with `ν⁻¹ < 1 + ε_*` and every integer `ρ ≥ 2` with
`p = ρ/(ρ − 1) < ν⁻¹` there is a profile family with the following property. Let `R > 0`, let `χ` be a cutoff function of
radius `R`, and let `0 < K_- ≤ K_+`. There are cuts, tube constants and `β_*` such that for all `β₀ ≥ β_*` and
`K₀ ∈ [K_-, K_+]` there are a continuous parameter map `θ ↦ α(θ)` with values in the range `(rc9:ranges)` and a point
`θ* ∈ [−1, 1]⁴` such that the solution with the datum `D(α(θ*))` of `(rc9:datum)` has these properties.

* The datum is smooth, even, nonnegative and compactly supported, `‖F₀‖_∞ ≤ C`, `‖T₀‖_∞ ≤ C Θ₀`. As `β₀ → ∞` it has the
  form described in `DatumShape.DatumDescription`: the fuel is `K₀ + o(1)` in a pocket `|X| < λ₀`,
  `λ₀ ≤ exp(−cβ₀^p)`, and exponentially small for `|X| ≥ 2λ₀`, and the temperature is `Θ₀ − q₀⁻¹[2 log(|X|/λ₀) + O(1)]`
  outside the pocket.
* `[0, τ_∞)`, `τ_∞ < ∞`, is the maximal interval of existence of the classical solution `(F, T)`, and
  `0 ≤ F ≤ ‖F₀‖_∞`.
* The chart trajectory exists for all `s ≥ 0`, starts at `(β₀, K₀, h₀(α(θ*)))` with `Y(0) = θ*`, and satisfies
  `(P1)`–`(P5)` for all `s ≥ 0`; `β(s) → ∞`; the physical time `τ(s) = ∫₀ˢ λ²` increases to `τ_∞`, and
  `τ_∞ − τ(s) = (1 + o(1))λ(s)²/(2a(s))`.
* `Θ(s) − N(a(s)) ≤ sup_X T(τ(s), X) ≤ C Θ(s)`, `Θ(s) → ∞` and `‖T(τ)‖_∞ → ∞` as `τ ↑ τ_∞`.
* The solution keeps this form in the chart (`DatumShape.KeepsForm`): `F = K(s) + o(1)` for `|X| ≤ (1 − δ)λ(s)`,
  `F = o(1)` for `(1 + δ)λ(s) ≤ |X| ≤ Mλ(s)`, `T(τ(s), ±λ(s)) = Θ(s) + o(1)`, and `λ(s) → 0`.
* Proposition `ct20:intervals` holds for the datum.
* `K(s) → K_∞ > 0` and `T(τ, 0) = (log (1/(τ_∞ − τ)))^{1/ρ} − K_∞ + o(1)`.
* `T` is bounded on `[0, τ_∞) × {|X| ≥ r}` for every `r > 0`, the blowup set is `{0}`, the limit
  `T_*(X) = lim_{τ ↑ τ_∞} T(τ, X)` exists for `X ≠ 0`, `T_*(X) = (log (1/|X|²))^{1/ρ} + o(1)`, and
  `T_*(X)^ρ = U + (2/p) log U + 2 log log U + log (2ν (ρ K_∞/p)²) + o(1)`, `U = log (1/|X|²)`, as `X → 0`. -/
def rc9_main_full_statement : Prop :=
  ∃ εstar : ℝ, 0 < εstar ∧
    ∀ (ν : ℝ) (ρ : ℕ), 2 / 3 < ν → ν < 1 → ν⁻¹ < 1 + εstar → 2 ≤ ρ → pExp ρ < ν⁻¹ →
      ∃ (wPin : ℝ → ℝ) (βmin : ℝ) (PF : ProfileFamily ν wPin βmin),
        ∀ (R Km Kp : ℝ) (χ : ℝ → ℝ), 0 < R → 0 < Km → Km ≤ Kp → IsPhysCutoff R χ →
          ∃ (C : CutsData) (sc : ShootingConstants) (Nlow : PosPoly) (Cbd Ccap βstar : ℝ),
            C.R = R ∧ C.Kminus = Km ∧ C.Kplus = Kp ∧
            sc.cuts = C ∧ 0 < Cbd ∧ 0 < Ccap ∧ βmin < βstar ∧
            -- fuel and temperature in the data `D(α)`
            DatumForm PF ρ C χ sc.M0 sc.Pf sc.Pamp ∧
            ∀ (β₀ K₀ : ℝ), βstar ≤ β₀ → Km ≤ K₀ → K₀ ≤ Kp →
              ∃ (hβ₀ : βmin ≤ β₀) (αOf : (Fin 4 → ℝ) → (Fin 4 → ℝ)),
                ContinuousOn αOf (cube 4) ∧
                (∀ θ ∈ cube 4,
                  InAlphaRange ρ sc.M0 sc.Pf sc.Pamp (refA ν β₀) (refP ν β₀) β₀ (αOf θ)) ∧
                ∃ θstar ∈ cube 4,
                  let F₀ := familyF0 PF ρ C χ β₀ K₀ hβ₀ (αOf θstar)
                  let T₀ := familyT0 PF ρ C χ β₀ K₀ hβ₀ (αOf θstar)
                  ∃ (F T : ℝ → ℝ → ℝ) (τinf : ℝ) (y : ChartTraj),
                    IsAdmissibleDatum F₀ ∧ IsAdmissibleDatum T₀ ∧
                    (∀ X, F₀ X ≤ Cbd ∧ T₀ X ≤ Cbd * (y.state 0).Theta ρ) ∧
                    IsMaximalClassicalSolution ν (expPow ρ) F₀ T₀ τinf F T ∧
                    (∀ τ ∈ Ico 0 τinf, ∀ X, 0 ≤ F τ X ∧ F τ X ≤ ⨆ x, F₀ x) ∧
                    -- the chart trajectory
                    y.β 0 = β₀ ∧ y.K 0 = K₀ ∧ y.h 0 = familyH0 PF β₀ hβ₀ (αOf θstar) ∧ y.τ 0 = 0 ∧
                    (∀ hβ : βmin ≤ y.β 0, shootingY PF ρ χ sc F T (y.state 0) hβ = θstar) ∧
                    y.IsChartTrajOn' PF ρ χ βmin K₀ (τinf : EReal) F T 0 (Ici 0) ∧
                    (∀ s ≥ 0, ∃ hβ : βmin ≤ y.β s, TubeP1_P5On PF ρ χ sc F T y (Ici 0) s hβ) ∧
                    Tendsto y.β atTop atTop ∧
                    (∀ s ≥ 0, y.τ s = ∫ r in (0 : ℝ)..s, (y.state r).lam ρ ^ 2) ∧
                    StrictMonoOn y.τ (Ici 0) ∧ Tendsto y.τ atTop (𝓝 τinf) ∧
                    -- the time that remains until the blowup is `λ²/2a` to leading order
                    Tendsto (fun s => (τinf - y.τ s) * (2 * refA ν (y.β s)) / (y.state s).lam ρ ^ 2) atTop (𝓝 1) ∧
                    -- the size of the temperature
                    (∀ s ≥ 0,
                      (y.state s).Theta ρ - Nlow.eval ((y.state s).a ν) ≤ ⨆ X, T (y.τ s) X ∧
                      ∀ X, T (y.τ s) X ≤ Ccap * (y.state s).Theta ρ) ∧
                    Tendsto (fun s => (y.state s).Theta ρ) atTop atTop ∧
                    Tendsto (fun τ => ⨆ X, T τ X) (𝓝[<] τinf) atTop ∧
                    -- the solution keeps the form of the datum
                    KeepsForm ρ Kp F T y ∧
                    -- Proposition `ct20:intervals`
                    (∀ r : ℝ, 0 ≤ r → (∀ X, r < |X| → F₀ X = 0 ∧ T₀ X = 0) →
                      NeumannIntervalsBlowup ν ρ F₀ T₀ r) ∧
                    -- Corollary `evo:origin`
                    ∃ Kinf : ℝ, 0 < Kinf ∧ Tendsto y.K atTop (𝓝 Kinf) ∧
                      Tendsto (fun τ => T τ 0 - (Real.log (1 / (τinf - τ))) ^ (1 / (ρ : ℝ)))
                        (𝓝[<] τinf) (𝓝 (-Kinf)) ∧
                      -- Corollary `evo:terminal`
                      (∀ r > 0, ∃ M : ℝ, ∀ τ ∈ Ico 0 τinf, ∀ X : ℝ, r ≤ |X| → |T τ X| ≤ M) ∧
                      blowupSet T τinf = {0} ∧
                      ∃ Tstar : ℝ → ℝ,
                        (∀ X : ℝ, X ≠ 0 → Tendsto (fun τ => T τ X) (𝓝[<] τinf) (𝓝 (Tstar X))) ∧
                        Tendsto (fun X => Tstar X - (Real.log (1 / |X| ^ 2)) ^ (1 / (ρ : ℝ)))
                          (𝓝[≠] 0) (𝓝 0) ∧
                        Tendsto (fun X =>
                          let U := Real.log (1 / |X| ^ 2)
                          Tstar X ^ ρ -
                            (U + (2 / pExp ρ) * Real.log U + 2 * Real.log (Real.log U) +
                              Real.log (2 * ν * ((ρ : ℝ) * Kinf / pExp ρ) ^ 2)))
                          (𝓝[≠] 0) (𝓝 0)

set_option maxHeartbeats 1600000 in
/-- **Theorem `rc9:main` with Corollaries `evo:origin` and `evo:terminal`**, without hypotheses. -/
theorem rc9_main_full : rc9_main_full_statement := by
  obtain ⟨εstar, hε, hMain⟩ := partVII_general
  refine ⟨εstar, hε, fun ν ρ hν1 hν2 hε' hρ hpL => ?_⟩
  have hν0 : 0 < ν := by linarith
  have hρ1 : (1 : ℝ) < (ρ : ℝ) := by
    have : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
    linarith
  have hp1 : 1 < pExp ρ := one_lt_pExp hρ1
  obtain ⟨wPin, βmin, PF, hOrigIn, hall⟩ := hMain ν ρ hν1 hν2 hε' hρ hpL
  refine ⟨wPin, βmin, PF, fun R Km Kp χ hR hKm hKmp hχR => ?_⟩
  obtain ⟨C, hCR, hCKm, hCKp, ⟨hKh, hKin, hχ, hK2, hProf, hPhase, hWeak, hAmp, hOut, hAmb, hFam,
     hAdm, ⟨β_floor, hChart, hCont⟩, hTube, hInit, hOrig, hTerm⟩, hForm⟩ := hall R Km Kp χ hR hKm hKmp hχR
  obtain ⟨sc, Nδ, Nn, Cstar, S0, Ccap, Cbd, βstar0,
    hsc_cuts, hCstar, _hS0, hCcap, hCbd, hβs0_gt, hfam⟩ :=
    shooting_family_full hν1 hν2 hρ hpL PF C χ β_floor hKh hKin hχ hK2 hProf hPhase hWeak hAmp
      hOut hAmb hFam hAdm hChart hCont hTube hInit hOrig hTerm
  -- Use `Need.OriginInputs` to construct a uniform constant `Nlow := 2 * C.Kplus + 1` and threshold `βlow`
  obtain ⟨hw_lim, NP, βo, hβo_gt, hprof_o⟩ := hOrigIn hν1 hν2
  have hKp_pos : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
  let Nlow : PosPoly := PosPoly.const (2 * C.Kplus + 1) (by positivity)
  let Qv : PosPoly :=
    (PosPoly.const C.Kplus hKp_pos).mul
      (Nn.mul (sc.M0.mul (PosPoly.add (PosPoly.const 1 one_pos) (Nn.mul NP))))
  have hQv_lim : Tendsto (fun β => Qv.eval (3 * Real.log β) * β ^ (-(pExp ρ - 1))) atTop (𝓝 0) :=
    Qv.tendsto_eval_three_log_mul_rpow_neg (sub_pos.mpr hp1)
  have hlogP_lim : Tendsto (fun P : ℝ => (|C.Kc| * Real.log P + |innerC0|) / P) atTop (𝓝 0) := by
    have h1 : Tendsto (fun P : ℝ => |C.Kc| * (Real.log P / P)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ((isLittleO_log_rpow_atTop (r := 1) one_pos).tendsto_div_nhds_zero.congr'
          (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _; simp [rpow_one])).const_mul |C.Kc|
    have h2 : Tendsto (fun P : ℝ => |innerC0| / P) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [add_zero] using (h1.add h2).congr (fun P => by ring)
  obtain ⟨Pcut, hPcut⟩ := eventually_atTop.mp (hlogP_lim.eventually (Iic_mem_nhds one_pos))
  obtain ⟨βw, hβw⟩ := eventually_atTop.mp
    (hw_lim.eventually (Ici_mem_nhds (by norm_num : (-2 : ℝ) < -1)))
  obtain ⟨βv, hβv⟩ := eventually_atTop.mp
    (hQv_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let βstar : ℝ := max (max βstar0 (max βo (max Pcut 1))) (max (max βw βv) C.Kplus)
  have hβs_0 : βstar0 ≤ βstar := (le_max_left _ _).trans (le_max_left _ _)
  have hβs_o : βo ≤ βstar := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hβs_P : Pcut ≤ βstar :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hβs_1 : 1 ≤ βstar :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hβs_w : βw ≤ βstar := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hβs_v : βv ≤ βstar := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hβs_K : C.Kplus ≤ βstar := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, sc, Nlow, Cbd, Ccap, βstar, hCR, hCKm, hCKp,
    hsc_cuts, hCbd, hCcap, lt_of_lt_of_le hβs0_gt hβs_0, hForm sc.M0 sc.Pf sc.Pamp sc.hPf1 sc.hPamp1, ?_⟩
  intro β₀ K₀ hβ₀_star hK₀_lo' hK₀_hi'
  have hK₀_lo : C.Kminus ≤ K₀ := by rw [hCKm]; exact hK₀_lo'
  have hK₀_hi : K₀ ≤ C.Kplus := by rw [hCKp]; exact hK₀_hi'
  obtain ⟨hβ₀, αOf, fw, y, hα_cont, hα_range, hdat_eq, hh0_eq, hs0_eq, hK0_eq, hβ_eq, hK_eq, hτ_eq,
      hinit_eq, hcaps, htrapped_ext⟩ :=
    hfam β₀ K₀ (le_trans hβs_0 hβ₀_star) hK₀_lo hK₀_hi
  -- Brouwer selection of a trapped trajectory `θ ∈ cube 4`
  obtain ⟨θ, hθ, htrap⟩ := fw.shoot.exists_trapped'
  have hchart := fw.chart θ hθ htrap
  obtain ⟨τinf, hτlim_fw, hτlt_fw⟩ := hchart.tendsto_tau
  have hτlim : Tendsto (y θ).τ atTop (𝓝 τinf) := by rwa [hτ_eq] at hτlim_fw
  have hτinf_pos : 0 < τinf := by
    have := hτlt_fw fw.shoot.s₀ le_rfl
    rwa [fw.tau_init θ hθ] at this
  -- Classical solution on `[0, τinf)`
  have hsol : IsClassicalSolution ν (expPow ρ) (fw.F₀ θ) (fw.T₀ θ) τinf (fw.F θ) (fw.T θ) := by
    refine IsClassicalSolution.of_forall_lt hτinf_pos fun t ht => ?_
    obtain ⟨s₁, hs₁⟩ := eventually_atTop.mp (hτlim_fw.eventually (lt_mem_nhds ht.2))
    set s := max s₁ (fw.shoot.s₀ + 1)
    have hs0 : fw.shoot.s₀ < s := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    exact ⟨fw.τ θ s, hs₁ s (le_max_left _ _), fw.solution θ hθ s hs0 (htrap s hs0.le).1⟩
  -- Divergence at the origin `T(τ, 0) → ∞` as `τ ↑ τinf`
  have hblow : Tendsto (fun t => fw.T θ t 0) (𝓝[<] τinf) atTop := by
    obtain ⟨Kinf, -, hKinf⟩ := fw.origin θ hθ htrap τinf hτlim_fw
    have hρpos : (0 : ℝ) < 1 / (ρ : ℝ) := by positivity
    have := hKinf.add_atTop (tendsto_log_inv_rpow_atTop (τinf := τinf) hρpos)
    refine this.congr' (Eventually.of_forall fun t => ?_)
    simp
  have hdatF := fw.datum_F θ hθ
  have hdatT := fw.datum_T θ hθ
  obtain ⟨hTraj_inf, htube_all, hH2_all, hβ_ge_β0, hremain, Kinf, hKinf_pos, hKlim, hTlim, hbdd, hTstar⟩ :=
    htrapped_ext θ hθ htrap τinf hτlim
  -- the physical time is the integral of `λ²`
  have hτ_cont : ContinuousOn (y θ).τ (Ici 0) := hTraj_inf.1.2.2.2.2.2.2.1
  have hτ_der : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt (y θ).τ (((y θ).state s).phiTau ρ) (Ici 0) s :=
    hTraj_inf.1.2.2.2.2.2.2.2.2.2.2.2.1
  have hτ_mono : StrictMonoOn (y θ).τ (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hτ_cont ?_
    intro t ht
    rw [interior_Ici] at ht
    have ht0 : 0 < t := ht
    have hd := (hτ_der t (Set.mem_Ici.mpr ht0.le)).hasDerivAt (Ici_mem_nhds ht0)
    rw [hd.deriv]
    unfold ChartState.phiTau ChartState.lam
    exact pow_pos (Real.exp_pos _) 2
  have hτ_int : ∀ s ≥ 0, (y θ).τ s = ∫ r in (0 : ℝ)..s, ((y θ).state r).lam ρ ^ 2 := by
    intro s hs
    have hlam_cont : ContinuousOn (fun r => ((y θ).state r).lam ρ ^ 2) (Icc 0 s) :=
      chart_lam_sq_continuousOn (by linarith only [hρ1])
        (hTraj_inf.1.2.2.1.mono fun r hr => hr.1) (hTraj_inf.1.2.2.2.1.mono fun r hr => hr.1)
        (hTraj_inf.1.2.2.2.2.1.mono fun r hr => hr.1)
        (fun r hr => lt_of_lt_of_le (lt_of_lt_of_le PF.hβmin hβ₀) (hβ_ge_β0 r hr.1))
        (fun r hr => by
          have h1 := (hTraj_inf.1.1 r (Set.mem_Ici.mpr hr.1)).2.1
          have h2 : 0 < K₀ := lt_of_lt_of_le C.hKminus_pos hK₀_lo
          exact lt_trans (by linarith only [h2]) h1)
    have h1 := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs
      (hτ_cont.mono fun r hr => hr.1)
      (fun r hr => ((hτ_der r (Set.mem_Ici.mpr hr.1.le)).mono (Ioi_subset_Ici hr.1.le)))
      (hlam_cont.intervalIntegrable_of_Icc hs)
    rw [show (∫ r in (0 : ℝ)..s, ((y θ).state r).lam ρ ^ 2) = (y θ).τ s - (y θ).τ 0 from h1,
      (hinit_eq θ hθ).2.2, sub_zero]
  have hβlim : Tendsto (y θ).β atTop atTop := by
    have := hchart.tendsto_beta
    rwa [hβ_eq] at this
  have hTheta_lim : Tendsto (fun s => ((y θ).state s).Theta ρ) atTop atTop := by
    have hK₀_pos : 0 < K₀ := lt_of_lt_of_le C.hKminus_pos hK₀_lo
    have hρ_pos : (0 : ℝ) < (ρ : ℝ) := by linarith
    have hexp_pos : (0 : ℝ) < 1 / ((ρ : ℝ) - 1) := div_pos one_pos (sub_pos.mpr hρ1)
    have hbase : Tendsto (fun s => (y θ).β s / ((ρ : ℝ) * K₀)) atTop atTop :=
      hβlim.atTop_div_const (mul_pos hρ_pos hK₀_pos)
    have hlow_lim : Tendsto (fun s => ((y θ).β s / ((ρ : ℝ) * K₀)) ^ (1 / ((ρ : ℝ) - 1)))
        atTop atTop := (tendsto_rpow_atTop hexp_pos).comp hbase
    refine tendsto_atTop_mono' atTop ?_ hlow_lim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    have hKs := hchart.K_bounds s (by rwa [hs0_eq])
    rw [hK_eq, hK0_eq] at hKs
    have hKt_pos : 0 < (y θ).K s := lt_trans (half_pos hK₀_pos) hKs.1
    have hβs_pos : 0 < (y θ).β s := by
      have : 1 ≤ β₀ := le_trans hβs_1 hβ₀_star
      linarith [hβ_ge_β0 s hs]
    unfold ChartState.Theta
    dsimp only [ChartTraj.state]
    exact rpow_le_rpow (div_nonneg hβs_pos.le (mul_pos hρ_pos hK₀_pos).le)
      (div_le_div_of_nonneg_left hβs_pos.le (mul_pos hρ_pos hKt_pos)
        (mul_le_mul_of_nonneg_left hKs.2 hρ_pos.le)) hexp_pos.le
  have hsup_lim : Tendsto (fun τ => ⨆ X, fw.T θ τ X) (𝓝[<] τinf) atTop := by
    refine tendsto_atTop_mono' (𝓝[<] τinf) ?_ hblow
    have hIoo_mem : Ioo 0 τinf ∈ 𝓝[<] τinf := Ioo_mem_nhdsLT hτinf_pos
    filter_upwards [hIoo_mem] with τ hτ
    obtain ⟨s_hi, hs_hi⟩ := eventually_atTop.mp (hτlim.eventually (lt_mem_nhds hτ.2))
    let s1 : ℝ := max s_hi 1
    have hs1_pos : 0 ≤ s1 := le_trans zero_le_one (le_max_right _ _)
    have hτ_le_s1 : τ ≤ (y θ).τ s1 := (hs_hi s1 (le_max_left _ _)).le
    have hcont_τ : ContinuousOn (y θ).τ (Icc 0 s1) :=
      hTraj_inf.1.2.2.2.2.2.2.1.mono fun r hr => hr.1
    have hmem_im : τ ∈ (y θ).τ '' Icc 0 s1 :=
      intermediate_value_Icc hs1_pos hcont_τ ⟨by rw [(hinit_eq θ hθ).2.2]; exact hτ.1.le, hτ_le_s1⟩
    obtain ⟨s, hs, hs_eq⟩ := hmem_im
    have hbdd : BddAbove (Set.range (fw.T θ τ)) := by
      refine ⟨Ccap * ((y θ).state s).Theta ρ, ?_⟩
      rintro _ ⟨X, rfl⟩
      rw [← hs_eq]
      exact ((hH2_all s hs.1 s ⟨hs.1, le_rfl⟩).2.1 X).2
    exact le_ciSup hbdd 0
  have henv : ∀ s ≥ 0,
      ((y θ).state s).Theta ρ - Nlow.eval (((y θ).state s).a ν) ≤ ⨆ X, fw.T θ ((y θ).τ s) X ∧
      ∀ X, fw.T θ ((y θ).τ s) X ≤ Ccap * ((y θ).state s).Theta ρ := by
    intro s hs
    have hupper : ∀ X, fw.T θ ((y θ).τ s) X ≤ Ccap * ((y θ).state s).Theta ρ :=
      fun X => ((hH2_all s hs s ⟨hs, le_rfl⟩).2.1 X).2
    refine ⟨?_, hupper⟩
    have hbdd : BddAbove (Set.range (fw.T θ ((y θ).τ s))) :=
      ⟨Ccap * ((y θ).state s).Theta ρ, by rintro _ ⟨X, rfl⟩; exact hupper X⟩
    refine le_trans ?_ (le_ciSup hbdd 0)
    have hβ_ge_s : βstar ≤ (y θ).β s := le_trans hβ₀_star (hβ_ge_β0 s hs)
    have hβ_o : βo ≤ (y θ).β s := le_trans hβs_o hβ_ge_s
    have hβ_P : Pcut ≤ (y θ).β s := le_trans hβs_P hβ_ge_s
    have hβ_1 : 1 ≤ (y θ).β s := le_trans hβs_1 hβ_ge_s
    have hβ_w : βw ≤ (y θ).β s := le_trans hβs_w hβ_ge_s
    have hβ_v : βv ≤ (y θ).β s := le_trans hβs_v hβ_ge_s
    have hβ_K : C.Kplus ≤ (y θ).β s := le_trans hβs_K hβ_ge_s
    have hβpos : 0 < (y θ).β s := by linarith
    have hpr := hprof_o ((y θ).β s) hβ_o
    have hPpos : 0 < refP ν ((y θ).β s) := lt_of_lt_of_le hβpos hpr.2.2.1
    have hK₀_pos : 0 < K₀ := lt_of_lt_of_le C.hKminus_pos hK₀_lo
    have hKs := hchart.K_bounds s (by rwa [hs0_eq])
    rw [hK_eq, hK0_eq] at hKs
    have hKpos : 0 < (y θ).K s := lt_trans (half_pos hK₀_pos) hKs.1
    have hK_le_Kp : (y θ).K s ≤ C.Kplus := le_trans hKs.2 hK₀_hi
    have hqpos : 0 < ((y θ).state s).q := div_pos hβpos hKpos
    have hdecomp : fw.T θ ((y θ).τ s) 0 - ((y θ).state s).Theta ρ =
        (y θ).K s * ((profW ν ((y θ).β s) 0 - calW ((y θ).β s)) / (y θ).β s) -
          2 * (y θ).h s * (y θ).K s / (y θ).β s +
          ((y θ).state s).rawZv ν ρ (fw.T θ) 0 / ((y θ).state s).q := by
      have hzv : ((y θ).state s).rawZv ν ρ (fw.T θ) 0 =
          ((y θ).state s).q * (fw.T θ ((y θ).τ s) 0 - ((y θ).state s).Theta ρ) -
            profW ν ((y θ).β s) 0 + (calW ((y θ).β s) + 2 * (y θ).h s) := by
        unfold ChartState.rawZv ChartState.Wh
        simp only [ChartTraj.state, mul_zero]
      have hq_def : ((y θ).state s).q = (y θ).β s / (y θ).K s := rfl
      rw [hzv, hq_def]
      field_simp [hβpos.ne', hKpos.ne']
      ring
    have hterm1 : -(2 * C.Kplus) ≤
        (y θ).K s * ((profW ν ((y θ).β s) 0 - calW ((y θ).β s)) / (y θ).β s) := by
      have hw1 : (-2 : ℝ) ≤ (profW ν ((y θ).β s) 0 - calW ((y θ).β s)) / (y θ).β s :=
        hβw ((y θ).β s) hβ_w
      have h1 : (y θ).K s * (-2) ≤
          (y θ).K s * ((profW ν ((y θ).β s) 0 - calW ((y θ).β s)) / (y θ).β s) :=
        mul_le_mul_of_nonneg_left hw1 hKpos.le
      nlinarith
    have hterm2 : |2 * (y θ).h s * (y θ).K s / (y θ).β s| ≤ 1 / 2 := by
      have hdom_s := hTraj_inf.1.1 s hs
      dsimp only [ChartState.memDomain, ChartTraj.state] at hdom_s
      have hh : |(y θ).h s| ≤ 1 / 4 :=
        abs_le.mpr ⟨by linarith [hdom_s.2.2.2.1], by linarith [hdom_s.2.2.2.2.1]⟩
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos hKpos, abs_of_pos hβpos, div_le_iff₀ hβpos]
      nlinarith
    have hterm3 : |((y θ).state s).rawZv ν ρ (fw.T θ) 0 / ((y θ).state s).q| ≤ 1 / 2 := by
      have h0_le_ζ : 0 ≤ cutPoint (-C.Kc) (refP ν ((y θ).β s)) := by
        unfold cutPoint
        have hPge : Pcut ≤ refP ν ((y θ).β s) := le_trans hβ_P hpr.2.2.1
        have h1 := hPcut (refP ν ((y θ).β s)) hPge
        have hlog_nn : 0 ≤ Real.log (refP ν ((y θ).β s)) :=
          Real.log_nonneg (le_trans hβ_1 hpr.2.2.1)
        have hnum : -(|C.Kc| * Real.log (refP ν ((y θ).β s)) + |innerC0|) ≤
            -C.Kc * Real.log (refP ν ((y θ).β s)) - innerC0 := by
          have := le_abs_self C.Kc; have := neg_abs_le C.Kc
          have := le_abs_self innerC0; have := neg_abs_le innerC0
          nlinarith
        have hdiv := div_le_div_of_nonneg_right hnum hPpos.le
        rw [neg_div] at hdiv
        linarith
      have hN1 := ((hH2_all s hs s ⟨hs, le_rfl⟩).1.1).2 0 ⟨le_rfl, h0_le_ζ⟩
      rw [abs_div, abs_of_pos hqpos]
      have h1d : 1 + (sSup (profW ν ((y θ).β s) '' Ici 0) - profW ν ((y θ).β s) 0) ≤
          (1 + Nn.eval (refA ν ((y θ).β s)) * NP.eval (refA ν ((y θ).β s))) * (y θ).β s := by
        have hd_le : sSup (profW ν ((y θ).β s) '' Ici 0) - profW ν ((y θ).β s) 0 ≤
            Nn.eval (refA ν ((y θ).β s)) * refP ν ((y θ).β s) := hN1.2.1
        have hmul := mul_le_mul_of_nonneg_left hpr.2.2.2 (Nn.eval_pos hpr.1).le
        nlinarith
      have hΔ_nn : 0 ≤ deltaScale sc.M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) := by
        unfold deltaScale
        exact mul_nonneg (sc.M0.eval_pos hpr.1).le (rpow_pos_of_pos hβpos _).le
      have hv_le : |((y θ).state s).rawZv ν ρ (fw.T θ) 0| ≤
          Nn.eval (refA ν ((y θ).β s)) * deltaScale sc.M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) *
            ((1 + Nn.eval (refA ν ((y θ).β s)) * NP.eval (refA ν ((y θ).β s))) * (y θ).β s) :=
        hN1.1.trans (mul_le_mul_of_nonneg_left h1d (mul_nonneg (Nn.eval_pos hpr.1).le hΔ_nn))
      have hq_inv : (((y θ).state s).q)⁻¹ ≤ C.Kplus / (y θ).β s := by
        change ((y θ).β s / (y θ).K s)⁻¹ ≤ C.Kplus / (y θ).β s
        rw [inv_div]
        exact div_le_div_of_nonneg_right hK_le_Kp hβpos.le
      have hcalc : |((y θ).state s).rawZv ν ρ (fw.T θ) 0| / ((y θ).state s).q ≤
          Qv.eval (refA ν ((y θ).β s)) * ((y θ).β s) ^ (-(pExp ρ - 1)) := by
        rw [div_eq_mul_inv]
        have hstep1 := mul_le_mul hv_le hq_inv (inv_nonneg.mpr hqpos.le) (by
          have : 0 ≤ Nn.eval (refA ν ((y θ).β s)) := (Nn.eval_pos hpr.1).le
          have : 0 ≤ NP.eval (refA ν ((y θ).β s)) := (NP.eval_pos hpr.1).le
          positivity)
        have hstep2 : Nn.eval (refA ν ((y θ).β s)) *
              deltaScale sc.M0 ρ (refA ν ((y θ).β s)) ((y θ).β s) *
              ((1 + Nn.eval (refA ν ((y θ).β s)) * NP.eval (refA ν ((y θ).β s))) * (y θ).β s) *
              (C.Kplus / (y θ).β s) =
            Qv.eval (refA ν ((y θ).β s)) * ((y θ).β s) ^ (-(pExp ρ - 1)) := by
          unfold deltaScale
          have hexp : (1 : ℝ) - pExp ρ = -(pExp ρ - 1) := by ring
          rw [hexp]
          simp only [Qv, PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]
          field_simp [hβpos.ne']
        linarith
      exact hcalc.trans ((mul_le_mul_of_nonneg_right (Qv.eval_mono hpr.1 hpr.2.1)
        (rpow_pos_of_pos hβpos _).le).trans (hβv ((y θ).β s) hβ_v))
    have hNlow_eval : Nlow.eval (((y θ).state s).a ν) = 2 * C.Kplus + 1 := by
      simp only [Nlow, PosPoly.eval_const]
    rw [hNlow_eval]
    have h2' := (abs_le.mp hterm2).2
    have h3' := (abs_le.mp hterm3).1
    linarith
  have hF₀ : fw.F₀ θ = familyF0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ) := (hdat_eq θ hθ).1
  have hT₀ : fw.T₀ θ = familyT0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ) := (hdat_eq θ hθ).2
  have hfuel : ∀ τ ∈ Ico 0 τinf, ∀ X, 0 ≤ fw.F θ τ X ∧ fw.F θ τ X ≤ ⨆ x, fw.F₀ θ x :=
    hsol.fuel_bound hν0.le (fun z => (expPow_pos ρ z).le) hdatF.nonneg
      hdatF.smooth.continuous hdatF.compactSupport
  have hmax := isMaximal_of_tendsto_atTop hsol hblow
  have hcaps' := hcaps θ hθ
  rw [hF₀, hT₀] at hcaps' hmax
  rw [hF₀] at hfuel hdatF
  rw [hT₀] at hdatT
  -- the solution keeps the form of the datum
  have hkeep : KeepsForm ρ Kp (fw.F θ) (fw.T θ) (y θ) := by
    have hτ_nn : ∀ s ≥ 0, 0 ≤ (y θ).τ s := fun s hs => by
      have h1 := hτ_mono.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs
      rwa [(hinit_eq θ hθ).2.2] at h1
    have hτ_lt : ∀ s ≥ 0, (y θ).τ s < τinf := fun s hs => by
      have h1 := hτlt_fw s (by rwa [hs0_eq])
      rwa [hτ_eq] at h1
    refine keepsForm_of_regional (by linarith only [hν1]) hν2 hρ C hCstar (lt_of_lt_of_le hKm hKmp) hdatF hdatT
      hmax.1 (fun s hs => ⟨hτ_nn s hs, hτ_lt s hs⟩) (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_) hβlim hH2_all
    · have h1 := hτ_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs.le) hs
      rwa [(hinit_eq θ hθ).2.2] at h1
    · have hKs := hchart.K_bounds s (by rwa [hs0_eq])
      rw [hK_eq, hK0_eq] at hKs
      have h2 : 0 < K₀ := lt_of_lt_of_le hKm hK₀_lo'
      exact ⟨lt_trans (half_pos h2) hKs.1, hKs.2.trans hK₀_hi'⟩
    · have hdom_s := hTraj_inf.1.1 s hs
      dsimp only [ChartState.memDomain, ChartTraj.state] at hdom_s
      exact abs_le.mpr ⟨by linarith only [hdom_s.2.2.2.1], by linarith only [hdom_s.2.2.2.2.1]⟩
  exact ⟨hβ₀, αOf, hα_cont, hα_range, θ, hθ, fw.F θ, fw.T θ, τinf, y θ,
    hdatF, hdatT, hcaps', hmax, hfuel,
    (hinit_eq θ hθ).1, (hinit_eq θ hθ).2.1, (hh0_eq θ hθ).1, (hinit_eq θ hθ).2.2,
    (hh0_eq θ hθ).2, hTraj_inf, htube_all, hβlim, hτ_int, hτ_mono, hτlim, hremain, henv, hTheta_lim, hsup_lim, hkeep,
    fun r hr hsupp => neumannIntervalsBlowup_of_solution hν0 hν2.le hdatF hdatT hmax.1 hblow hr hsupp,
    Kinf, hKinf_pos, hKlim, hTlim, hbdd, blowupSet_eq_zero hτinf_pos hblow hbdd, hTstar⟩

end ThermoBlowup.Dyn.Final
