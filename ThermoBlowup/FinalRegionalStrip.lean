import ThermoBlowup.FinC4a
import Batteries.Tactic.OpenPrivate

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ThermoBlowup.Dyn.Final.C

open ThermoBlowup
open ThermoBlowup.Dyn
open private hotstrip_refinit_helper from ThermoBlowup.FinC4a

set_option maxHeartbeats 4000000 in
/-- **`(R4)` on every interior hot cut** (`hotstripv5:smalltrace` on a chart trajectory, table of Section `rc9:regional`):
for every fixed `J' > 0` and all cuts `K₁ ≤ K_x ≤ K₂` with `200(J' + 2) + 1 ≤ K₁`, `K₂ + 200(J' + 2) ≤ M`,
`𝓕(s, x(K_x)) ≤ P^{−J'}` on `[s₀, s₁]`. Parallel copy of `C.hot_strip_trace_chart` (the case `K₁ = K₂ = K_h`,
`J' = J_f + 5`) with a range of cuts. -/
theorem hot_strip_trace_general {ν : ℝ} {ρ : ℕ} {C : CutsData} {K₁ K₂ J' : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hpL : pExp ρ < ν⁻¹)
    (hJ' : 0 < J') (hK₁₂ : K₁ ≤ K₂)
    (hKh : 200 * (J' + 2) + 1 ≤ K₁) (hM : K₂ + 200 * (J' + 2) ≤ C.M)
    (M₀ Ng : PosPoly) {Cbd : ℝ} (hCbd : 0 < Cbd) :
    ∃ βstar : ℝ, 2 ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ s_ext : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s_ext →
        s₀ ≤ s₁ → s₁ ≤ s_ext → y.τ s₀ = 0 → βstar ≤ y.β s₀ →
        ChartGaugeH1On ν ρ C.Kminus C.Kplus M₀ Ng y (Icc s₀ s_ext) s₀ s₁ →
        (∀ τ ∈ Ico 0 τmax, ∀ X : ℝ, 0 ≤ F τ X ∧ F τ X ≤ Cbd) →
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ stripSet ((y.state s).P ν) C.M,
          |(y.state s).rawZv ν ρ T x| ≤ 1) →
        (∀ x ∈ Ico 0 ((y.state s₀).Xi ρ C.R),
          0 ≤ (y.state s₀).fullFuel ν ρ F x ∧ (y.state s₀).fullFuel ν ρ F x ≤ 2 * profF ν (y.β s₀) x) →
        ∀ s ∈ Icc s₀ s₁, ∀ Kx ∈ Icc K₁ K₂,
          (y.state s).fullFuel ν ρ F (cutPoint Kx ((y.state s).P ν)) ≤
            ((y.state s).P ν) ^ (-J') := by
  have _ := hpL; have _ := hCbd
  have hν0 : 0 < ν := by linarith only [hν1]
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ2 : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := by linarith only [hρ2]
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith only [hρ2])
  have hp0 : 0 < pExp ρ := by linarith only [hp1]
  have hJf0 : 0 ≤ J' := hJ'.le
  have hKp : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
  set CF : ℝ := max (2 * Cbd / C.Kminus) 1
  have hCF0 : 0 < CF := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hνσ : ν * (1 / 200 : ℝ) ^ 2 ≤ Real.exp (-1) * (1 / 1000) / 8 := by
    have he1 : Real.exp 1 < 3 := by linarith only [Real.exp_one_lt_d9]
    have hinv : (1 / 3 : ℝ) < Real.exp (-1) := by
      rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (Real.exp_pos 1) he1
    nlinarith only [hν2, hinv]
  have hσd : J' + 2 ≤ (1 / 200 : ℝ) * min (K₁ - 1) (C.M - K₂) := by
    rw [mul_min_of_nonneg _ _ (by norm_num), le_min_iff]; constructor <;> linarith only [hKh, hM]
  obtain ⟨P₀, β₁, hP₀2, hstrip⟩ := hotstrip_refinit_helper
    (ν := ν) (CF := CF) (cE := 1 / 1000) (σ := 1 / 200) (kL := 1) (kR := C.M)
    (c0 := innerC0) (Cl := 10) (ρ := (ρ : ℝ)) (J := J') (k1 := K₁) (k2 := K₂)
    hν0 hν2.le hCF0 (by norm_num) (by norm_num) hνσ (by norm_num) one_pos
    (by linarith only [hKh, hM, hJf0, hK₁₂]) (by norm_num) (by linarith only [hρ2]) hJ'
    (by linarith only [hKh, hJf0]) hK₁₂ (by linarith only [hM, hJf0]) hσd
  obtain ⟨βraw, hβraw1, hraw⟩ := DynCold.raw_equations_full hρ
  obtain ⟨βcf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βAH, hAH⟩ := assembled_hot_hyp canonColdFamily
  obtain ⟨βRB, hRB⟩ := assembled_reference_bound canonColdFamily
  obtain ⟨βFu, _, hFu⟩ := Dyn.V.profF_global_upper
  obtain ⟨βB7, _, hB7⟩ := DynCold.chartB_ge_seven hρ hKp
  obtain ⟨βsm_e, _, hsm_e⟩ := DynCold.posPoly_prod_small Ng (PosPoly.const 1 one_pos) 0 1 zero_le_one
    (κ := pExp ρ) (η := 1 / 4) hp0 (by norm_num)
  obtain ⟨βsm_g, _, hsm_g⟩ := DynCold.posPoly_prod_small Ng M₀ 0 1 zero_le_one
    (κ := pExp ρ - 1) (η := 1 / 4) (by linarith only [hp1]) (by norm_num)
  obtain ⟨β_Xi, hXi_ev⟩ := Filter.eventually_atTop.mp
    (eventually_poly_le_rpow ((6 + 2 * |Real.log (C.R / 3)|) / ((1 / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ)) 1 hp0)
  obtain ⟨A_M, hA_M⟩ := eventually_atTop.mp
    (eventually_poly_le_exp (C.M + |innerC0| + 1) (1 / 2) 1 (by norm_num))
  set β_Pbig : ℝ := max (max P₀ (4 * CF)) (max (Real.exp 25) (max (Real.exp A_M) (max (8 * (ρ : ℝ) * C.Kplus) (max βFu (Real.exp (30 * J'))))))
  set βstar : ℝ := max (max (max β₁ βraw) (max βcf βZ))
    (max (max (max βAH βRB) (max βB7 βsm_e)) (max (max βsm_g β_Xi) β_Pbig))
  have hβstar2 : 2 ≤ βstar := by
    have h1 : P₀ ≤ β_Pbig := le_trans (le_max_left _ _) (le_max_left _ _)
    have h2 : β_Pbig ≤ βstar := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    exact hP₀2.trans (h1.trans h2)
  refine ⟨βstar, hβstar2, fun F₀ T₀ F T τmax y s₀ s₁ s_ext hctx hs01 hs1e hτ0 hβs₀ hH1 hFcap hv1 hinit => ?_⟩
  -- Helper: `β` lower bounds along `[s₀, s₁]`
  have hβ_mono : ∀ s ∈ Icc s₀ s₁, y.β s₀ ≤ y.β s := by
    rcases hs01.eq_or_lt with rfl | hlt
    · intro s hs; rw [le_antisymm hs.2 hs.1]
    · exact DynCold.beta_mono (chartCtx_toDynCold_sub hctx hlt hs1e) (by linarith only [hβstar2, hβs₀])
        (fun s hs => (hH1 s hs).2.2.1)
  have hβge : ∀ s ∈ Icc s₀ s₁, βstar ≤ y.β s := fun s hs => hβs₀.trans (hβ_mono s hs)
  -- Core argument on any subinterval `[s₀, s_end]` where either `s_end = s₀` or `s₀ < s_end < s₁`
  have hcore : ∀ s_end ∈ Icc s₀ s₁, (s_end = s₀ ∨ s_end < s₁) →
      ∀ s ∈ Icc s₀ s_end, ∀ Kx ∈ Icc K₁ K₂,
        (y.state s).fullFuel ν ρ F (cutPoint Kx ((y.state s).P ν)) ≤
          ((y.state s).P ν) ^ (-J') := by
    intro s_end hs_end hcase
    have hs_sub : Icc s₀ s_end ⊆ Icc s₀ s₁ := Icc_subset_Icc_right hs_end.2
    have hCF_on : ∀ t ∈ Icc s₀ s_end, ColdFacts canonK canonK' ν 7 (y.β t) := fun t ht =>
      hcf (y.β t) ((le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans
        (hβge t (hs_sub ht))) ν hνI
    have hβ_Pbig_on : ∀ t ∈ Icc s₀ s_end, β_Pbig ≤ y.β t := fun t ht =>
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans (hβge t (hs_sub ht))
    have hP_ge_P0 : ∀ t ∈ Icc s₀ s_end, P₀ ≤ (y.state t).P ν := fun t ht =>
      (le_trans (le_max_left _ _) (le_max_left _ _)).trans ((hβ_Pbig_on t ht).trans (hCF_on t ht).hPβ)
    have hPc : ContinuousOn (fun t => (y.state t).P ν) (Icc s₀ s_end) := fun t ht => by
      obtain ⟨_, hdP, _⟩ := (hCF_on t ht).hdP
      exact ContinuousAt.comp_continuousWithinAt (g := fun b => Pstar (famA canonK canonK' ν b))
        hdP.continuousAt (hctx.cont_β.mono (Icc_subset_Icc_right (hs_end.2.trans hs1e)) t ht)
    have hβc : ContinuousOn y.β (Icc s₀ s_end) := hctx.cont_β.mono (Icc_subset_Icc_right (hs_end.2.trans hs1e))
    have hβ0_on : ∀ t ∈ Icc s₀ s_end, 0 < y.β t := fun t ht =>
      lt_of_lt_of_le (by norm_num) (hβstar2.trans (hβge t (hs_sub ht)))
    -- Derivative helper on `Ioc s₀ s_end` (vacuous if `s_end = s₀`, inside `Ioo s₀ s₁` if `s_end < s₁`)
    have hIoc_sub : Ioc s₀ s_end ⊆ Ioo s₀ s₁ := by
      intro t ht
      rcases hcase with rfl | hlt
      · exact absurd (lt_of_lt_of_le ht.1 ht.2) (lt_irrefl _)
      · exact ⟨ht.1, lt_of_le_of_lt ht.2 hlt⟩
    have hIoc_ext : Ioc s₀ s_end ⊆ Ioo s₀ s_ext := fun t ht =>
      ⟨(hIoc_sub ht).1, lt_of_lt_of_le (hIoc_sub ht).2 hs1e⟩
    have hIc : ContinuousOn (fun t => ∫ σ in s₀..t, (y.state σ).P ν ^ 2) (Icc s₀ s_end) := by
      have hsq : ContinuousOn (fun σ => (y.state σ).P ν ^ 2) (Icc s₀ s_end) := hPc.pow 2
      have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := s₀) (b := s_end)
        (by rw [uIcc_of_le hs_end.1]; exact hsq.integrableOn_Icc)
      rwa [uIcc_of_le hs_end.1] at h1
    have hPd : ∀ t ∈ Ioc s₀ s_end,
        HasDerivAt (fun σ => (y.state σ).P ν) (deriv (fun b => refP ν b) (y.β t) * ((y.state t).speedE ν ρ * y.β t)) t ∧
        |(deriv (fun b => refP ν b) (y.β t) * ((y.state t).speedE ν ρ * y.β t)) / (y.state t).P ν| ≤
          10 * (y.state t).speedE ν ρ := by
      intro t ht
      have htI := Ioc_subset_Icc_self ht
      have hFc := hCF_on t htI
      obtain ⟨P', hP', hP'b⟩ := hFc.hdP
      have hdβ : HasDerivAt y.β ((y.state t).speedE ν ρ * y.β t) t := by
        have h := (hctx.deriv_β t (Ioo_subset_Icc_self (hIoc_ext ht))).hasDerivAt
          (Icc_mem_nhds (hIoc_ext ht).1 (hIoc_ext ht).2)
        rwa [show (y.state t).phiBeta ν ρ = (y.state t).speedE ν ρ * y.β t from mul_comm _ _] at h
      have hP'eq : deriv (fun b => refP ν b) (y.β t) = P' := hP'.deriv
      have hcomp : HasDerivAt (fun σ => (y.state σ).P ν) (P' * ((y.state t).speedE ν ρ * y.β t)) t :=
        HasDerivAt.comp (h₂ := fun b => refP ν b) t hP' hdβ
      rw [hP'eq]
      refine ⟨hcomp, ?_⟩
      have hP0 : 0 < (y.state t).P ν := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) hFc.hPb
      have he0 : 0 ≤ (y.state t).speedE ν ρ := (hH1 t (hs_sub htI)).2.2.1
      have h1 : |P' * ((y.state t).speedE ν ρ * y.β t)| = |y.β t * P'| * (y.state t).speedE ν ρ := by
        rw [show P' * ((y.state t).speedE ν ρ * y.β t) = (y.β t * P') * (y.state t).speedE ν ρ by ring,
          abs_mul, abs_of_nonneg he0]
      rw [abs_div, abs_of_pos hP0, div_le_iff₀ hP0, h1]
      have hP'b' : |y.β t * P'| ≤ 3 * (y.state t).P ν := hP'b
      have h2 := mul_le_mul_of_nonneg_right hP'b' he0
      nlinarith only [h2, hP0, he0]
    have hβd : ∀ t ∈ Ioc s₀ s_end, HasDerivAt y.β ((y.state t).speedE ν ρ * y.β t) t := fun t ht => by
      have h := (hctx.deriv_β t (Ioo_subset_Icc_self (hIoc_ext ht))).hasDerivAt
        (Icc_mem_nhds (hIoc_ext ht).1 (hIoc_ext ht).2)
      rwa [show (y.state t).phiBeta ν ρ = (y.state t).speedE ν ρ * y.β t from mul_comm _ _] at h
    have hId : ∀ t ∈ Ioc s₀ s_end,
        HasDerivAt (fun σ => ∫ u in s₀..σ, (y.state u).P ν ^ 2) ((y.state t).P ν ^ 2) t := by
      intro t ht
      have hts := hIoc_sub ht
      have hlt : s₀ < s₁ := lt_trans hts.1 hts.2
      have hP_cont_all : ContinuousOn (fun σ => (y.state σ).P ν ^ 2) (Icc s₀ s₁) := by
        refine (ContinuousOn.pow (n := 2) fun σ hσ => ?_)
        have hFc := hcf (y.β σ) ((le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans
          (hβge σ hσ)) ν hνI
        obtain ⟨_, hdP, _⟩ := hFc.hdP
        exact ContinuousAt.comp_continuousWithinAt (g := fun b => Pstar (famA canonK canonK' ν b))
          hdP.continuousAt (hctx.cont_β.mono (Icc_subset_Icc_right hs1e) σ hσ)
      have hint : IntervalIntegrable (fun u => (y.state u).P ν ^ 2) volume s₀ t :=
        (hP_cont_all.mono (by rw [uIcc_of_le ht.1.le]; exact Icc_subset_Icc_right (ht.2.trans hs_end.2))).intervalIntegrable
      have hmeas : StronglyMeasurableAtFilter (fun u => (y.state u).P ν ^ 2) (𝓝 t) volume :=
        ContinuousOn.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo (hP_cont_all.mono Ioo_subset_Icc_self) t hts
      exact intervalIntegral.integral_hasDerivAt_right hint hmeas
        (hP_cont_all.continuousAt (Icc_mem_nhds hts.1 hts.2))
    -- Smallness on `Ioc s₀ s_end`
    have hslow : ∀ t ∈ Ioc s₀ s_end,
        0 ≤ (y.state t).speedE ν ρ ∧ (y.state t).speedE ν ρ ≤ 1 ∧
        |y.aEff ν t| ≤ 2 * √((y.state t).P ν) ∧ |(y.state t).eps ν ρ| ≤ 1 ∧
        0 ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ 1 ∧ 0 < (y.state t).B ρ := by
      intro t ht
      have htI := Ioc_subset_Icc_self ht
      have hts := hIoc_sub ht
      have hlt : s₀ < s₁ := lt_trans hts.1 hts.2
      have hH := hH1 t (hs_sub htI)
      have hFc := hCF_on t htI
      have hβt := hβge t (hs_sub htI)
      have ha50 : (50000 : ℝ) ≤ refA ν (y.β t) := hFc.ha
      have ha1 : 1 ≤ refA ν (y.β t) := by linarith only [ha50]
      have hP0 : 0 < (y.state t).P ν := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) hFc.hPb
      have he_le : (y.state t).speedE ν ρ ≤ 1 / 4 := by
        have h1 := hsm_e (y.β t) ((le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_left _ _) (le_max_right _ _)))).trans hβt) (refA ν (y.β t)) ha1 hFc.halog
        simp only [PosPoly.eval_const, mul_one, pow_zero] at h1
        exact hH.2.2.2.1.trans h1
      have hbg_le : |(y.state t).b| + |y.h t| + |y.cVelOn ν (Icc s₀ s_ext) t| ≤ 1 / 4 := by
        have h1 := hsm_g (y.β t) ((le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _)))).trans hβt) (refA ν (y.β t)) ha1 hFc.halog
        simp only [pow_zero, mul_one] at h1
        have heq : Ng.eval (refA ν (y.β t)) * M₀.eval (refA ν (y.β t)) * (y.β t) ^ (-(pExp ρ - 1)) =
            Ng.eval (refA ν (y.β t)) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) := by
          unfold deltaScale; rw [show -(pExp ρ - 1) = 1 - pExp ρ by ring]; ring
        rw [heq] at h1; exact hH.2.2.2.2.trans h1
      have hc_eq := (chartGaugeH1On_restrict hctx.contDiff_h hlt hs1e hH1).2 t hts
      have hc_le : |y.cVel ν t| ≤ 1 / 4 := by
        rw [← hc_eq]; linarith only [hbg_le, abs_nonneg (y.state t).b, abs_nonneg (y.h t)]
      have hmu_pos : 0 < refMu ν (y.β t) := hFc.hmu
      have hμ_le : refMu ν (y.β t) ≤ 1 / 4 := by
        have h1 : refMu ν (y.β t) * (y.state t).P ν ≤
            16 * Real.exp 7 * (refA ν (y.β t)) ^ 3 * (y.β t) ^ (1 - 1 / ν) := hFc.hmuP
        have hβ1 : 1 ≤ y.β t := by linarith only [hFc.hβ]
        have hbr : (y.β t) ^ (1 - 1 / ν) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hβ1 (by have : 1 ≤ 1 / ν := (one_le_div hν0).mpr hν2.le; linarith only [this])
        have ha3 : 16 * Real.exp 7 * (refA ν (y.β t)) ^ 3 ≤ (1 / 4) * (y.state t).P ν := by
          have hexpP : Real.exp (refA ν (y.β t) / 2) ≤ (y.state t).P ν := hFc.hexpP
          have hP5 : (refA ν (y.β t) / 2) ^ 5 / (Nat.factorial 5 : ℝ) ≤ Real.exp (refA ν (y.β t) / 2) :=
            Real.pow_div_factorial_le_exp _ (by linarith only [ha1]) 5
          norm_num [Nat.factorial] at hP5
          have he7 : Real.exp 7 < 3 ^ 7 := by
            have h3 : Real.exp 1 < 3 := by linarith only [Real.exp_one_lt_d9]
            rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
            exact pow_lt_pow_left₀ h3 (Real.exp_pos 1).le (by norm_num)
          have ha3nn : 0 ≤ (refA ν (y.β t)) ^ 3 := pow_nonneg (by linarith only [ha1]) 3
          have hpow5 : (refA ν (y.β t) / 2) ^ 5 = (refA ν (y.β t)) ^ 2 / 32 * (refA ν (y.β t)) ^ 3 := by ring
          have ha2ge : (50000 : ℝ) ^ 2 ≤ (refA ν (y.β t)) ^ 2 := by nlinarith only [ha50]
          nlinarith only [ha2ge, hexpP, hP5, he7, ha3nn, hpow5]
        have h2 : refMu ν (y.β t) * (y.state t).P ν ≤ 16 * Real.exp 7 * (refA ν (y.β t)) ^ 3 :=
          h1.trans (mul_le_of_le_one_right (by positivity) hbr)
        nlinarith only [h2, ha3, hP0]
      have hε_le : |(y.state t).eps ν ρ| ≤ 1 := by
        have hb1 : |y.h t| ≤ 1 / 4 := by linarith only [hbg_le, abs_nonneg (y.state t).b, abs_nonneg (y.cVelOn ν (Icc s₀ s_ext) t)]
        have hexp2 : Real.exp (2 * y.h t) ≤ 2 := by
          have h1 : 2 * y.h t ≤ 1 / 2 := by linarith only [(abs_le.mp hb1).2]
          exact (Real.exp_le_exp.mpr h1).trans exp_half_lt_two.le
        have hnn : 0 ≤ (y.state t).eps ν ρ := add_nonneg hH.2.2.1 (mul_nonneg (Real.exp_pos _).le hmu_pos.le)
        rw [abs_of_nonneg hnn]
        show (y.state t).speedE ν ρ + Real.exp (2 * y.h t) * refMu ν (y.β t) ≤ 1
        nlinarith only [he_le, hexp2, hμ_le, hmu_pos]
      have haeff_le : |y.aEff ν t| ≤ 2 * √((y.state t).P ν) := by
        have hP4 : (refA ν (y.β t)) ^ 4 / 384 ≤ (y.state t).P ν := Pstar_ge_pow4 ha1
        have ha2P : (refA ν (y.β t)) ^ 2 ≤ (y.state t).P ν := by
          have hpow4 : (refA ν (y.β t)) ^ 4 = (refA ν (y.β t)) ^ 2 * (refA ν (y.β t)) ^ 2 := by ring
          have ha2ge : 384 ≤ (refA ν (y.β t)) ^ 2 := by nlinarith only [ha50]
          nlinarith only [hP4, hpow4, ha2ge, sq_nonneg (refA ν (y.β t))]
        have ha_le_sq : refA ν (y.β t) ≤ √((y.state t).P ν) :=
          (Real.le_sqrt (by linarith only [ha1]) hP0.le).mpr ha2P
        have h1 : |refA ν (y.β t) + y.cVel ν t| ≤ refA ν (y.β t) + 1 / 4 :=
          (abs_add_le _ _).trans (by rw [abs_of_pos (by linarith only [ha1])]; linarith only [hc_le])
        show |refA ν (y.β t) + y.cVel ν t| ≤ 2 * √((y.state t).P ν)
        linarith only [h1, ha_le_sq, ha1]
      have hB0 : 0 < (y.state t).B ρ := Real.rpow_pos_of_pos
        (div_pos (hβ0_on t htI) (mul_pos hρ0 (hctx.K_pos t ⟨htI.1, htI.2.trans (hs_end.2.trans hs1e)⟩))) _
      exact ⟨hH.2.2.1, by linarith only [he_le], haeff_le, hε_le, zero_le_one, le_rfl, hB0⟩
    -- Continuity of `(t, x) ↦ fullFuel t x` on `[s₀, s_end] × ℝ`
    have hFc_cont : ContinuousOn (Function.uncurry fun t x => (y.state t).fullFuel ν ρ F x)
        {p : ℝ × ℝ | p.1 ∈ Icc s₀ s_end ∧ stripCut 1 innerC0 ((y.state p.1).P ν) ≤ p.2 ∧
          p.2 ≤ stripCut C.M innerC0 ((y.state p.1).P ν)} := by
      have hsubI : Icc s₀ s_end ⊆ Icc s₀ s_ext := Icc_subset_Icc_right (hs_end.2.trans hs1e)
      have hq_c : ContinuousOn (fun t => (y.state t).q * ν) (Icc s₀ s_end) :=
        ((hctx.cont_β.mono hsubI).div (hctx.cont_K.mono hsubI)
          (fun t ht => (hctx.K_pos t (hsubI ht)).ne')).mul continuousOn_const
      have hlam_c : ContinuousOn (fun t => (y.state t).lam ρ) (Icc s₀ s_end) := by
        have hW_c : ContinuousOn (fun t => calW (y.β t)) (Icc s₀ s_end) := by
          unfold calW
          have hlog1 : ContinuousOn (fun t => Real.log (y.β t)) (Icc s₀ s_end) :=
            (hctx.cont_β.mono hsubI).log (fun t ht => (hβ0_on t ht).ne')
          refine (continuousOn_const.mul hlog1).add (continuousOn_const.mul (hlog1.log fun t ht => ?_))
          exact (Real.log_pos (hctx.β_gt_one t (hsubI ht))).ne'
        have hB_c : ContinuousOn (fun t => (y.state t).B ρ) (Icc s₀ s_end) := by
          unfold ChartState.B chartB
          exact ((hctx.cont_β.mono hsubI).div (continuousOn_const.mul (hctx.cont_K.mono hsubI))
            (fun t ht => (mul_pos hρ0 (hctx.K_pos t (hsubI ht))).ne')).rpow_const
            (fun t ht => Or.inl (div_pos (hβ0_on t ht) (mul_pos hρ0 (hctx.K_pos t (hsubI ht)))).ne')
        exact Real.continuous_exp.comp_continuousOn (((hW_c.sub hB_c).div_const 2).add (hctx.cont_h.mono hsubI))
      set D : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Icc s₀ s_end ∧ stripCut 1 innerC0 ((y.state p.1).P ν) ≤ p.2 ∧
        p.2 ≤ stripCut C.M innerC0 ((y.state p.1).P ν)}
      have hmap : ContinuousOn (fun p : ℝ × ℝ => (y.τ p.1, (y.state p.1).lam ρ * p.2)) D :=
        ((hctx.cont_τ.mono hsubI).comp (continuousOn_fst (s := D)) (fun _ hp => hp.1)).prodMk
          ((hlam_c.comp (continuousOn_fst (s := D)) (fun _ hp => hp.1)).mul continuousOn_snd)
      have hF_comp : ContinuousOn (fun p : ℝ × ℝ => F (y.τ p.1) ((y.state p.1).lam ρ * p.2)) D :=
        hctx.sol.cont_F.comp hmap fun p hp => ⟨hctx.τ_mem p.1 (hsubI hp.1), mem_univ _⟩
      exact (hq_c.comp (continuousOn_fst (s := D)) (fun _ hp => hp.1)).mul hF_comp
    -- Apply `hotstrip_refinit_helper`
    have hJP : ∀ t ∈ Ioc s₀ s_end,
        J' * |(deriv (fun b => refP ν b) (y.β t) * ((y.state t).speedE ν ρ * y.β t)) / (y.state t).P ν| ≤
          Real.exp (-1) * (1 / 1000) / 4 * (y.state t).P ν ^ 2 := by
      intro t ht
      have h1 := (hPd t ht).2
      have he1 : (y.state t).speedE ν ρ ≤ 1 := (hslow t ht).2.1
      have hFc := hCF_on t (Ioc_subset_Icc_self ht)
      have hP_big : Real.exp (30 * J') ≤ (y.state t).P ν :=
        ((le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _))))).trans
          (hβ_Pbig_on t (Ioc_subset_Icc_self ht))).trans hFc.hPβ
      have hP_ge : 30 * J' ≤ (y.state t).P ν :=
        (by linarith only [Real.add_one_le_exp (30 * J')] : 30 * J' ≤ Real.exp (30 * J')).trans hP_big
      have hP8 : (10 : ℝ) ^ 8 ≤ (y.state t).P ν := hFc.hPb
      have heinv : (1 / 3 : ℝ) < Real.exp (-1) := by
        rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (Real.exp_pos 1) (by linarith only [Real.exp_one_lt_d9])
      have h2 : J' * |(deriv (fun b => refP ν b) (y.β t) * ((y.state t).speedE ν ρ * y.β t)) / (y.state t).P ν| ≤
          10 * J' := by
        have h1' : |(deriv (fun b => refP ν b) (y.β t) * ((y.state t).speedE ν ρ * y.β t)) / (y.state t).P ν| ≤ 10 :=
          h1.trans (by linarith only [he1])
        have := mul_le_mul_of_nonneg_left h1' (by linarith only [hJf0] : 0 ≤ J')
        linarith only [this]
      nlinarith only [h2, hP_ge, hP8, heinv, hJf0]
    have hres := hstrip (s0 := s₀) (s1 := s_end)
      (P := fun t => (y.state t).P ν)
      (Pd := fun t => deriv (fun b => refP ν b) (y.β t) * ((y.state t).speedE ν ρ * y.β t))
      (β := y.β) (e := fun t => (y.state t).speedE ν ρ)
      (aeff := y.aEff ν) (ε := fun t => (y.state t).eps ν ρ)
      (I := fun t => ∫ σ in s₀..t, (y.state σ).P ν ^ 2)
      (δs := fun _ => 1) (Bf := fun t => (y.state t).B ρ)
      (f := profF ν (y.β s₀))
      (F := fun t x => (y.state t).fullFuel ν ρ F x)
      (E := fun t x => profEvalE ν (y.β t) x)
      (v := fun t x => (y.state t).rawZv ν ρ T x)
      (yh := fun t x => (y.state t).yh ν x)
      hs_end.1 hPc hP_ge_P0 hPd hβc hβ0_on hβd hIc intervalIntegral.integral_same hId hslow hFc_cont
      -- PDE + lower bound on `E` + `-1 ≤ v` + `0 ≤ 1 + (yh + v)/(ρ B)` on `Ioc s₀ s_end`
      (fun t ht x hx1 hx2 => by
        have htI := Ioc_subset_Icc_self ht
        have hts := hIoc_sub ht
        have hlt : s₀ < s₁ := lt_trans hts.1 hts.2
        have hFc := hCF_on t htI
        have hβt := hβge t (hs_sub htI)
        have hK0 := hctx.K_pos t (Ioo_subset_Icc_self (hIoc_ext ht))
        have hτpos := (chartCtx_tau_pos_Ioc hctx hlt hs1e hτ0 t ⟨hts.1, hts.2.le⟩).1
        have hBW : 2 * calWdot (y.β t) ≤ pExp ρ * chartB ρ (y.β t) (y.K t) := by
          have h8 : 8 * (ρ : ℝ) * C.Kplus ≤ y.β t :=
            (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))).trans
              (hβ_Pbig_on t htI)
          have he1 : Real.exp 1 ≤ y.β t :=
            (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 25)).trans
              ((le_trans (le_max_left _ _) (le_max_right _ _)).trans (hβ_Pbig_on t htI))
          exact DynCold.two_calWdot_le hρ he1 hK0 (hH1 t (hs_sub htI)).2.1 h8
        obtain ⟨Φx, Φxx, hΦx, hΦxx, hΦs⟩ := (hraw ν hνI (chartCtx_toDynCold_sub hctx hlt hs1e) t hts
          ((le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans hβt)
          hK0 hτpos hBW x).1
        have hd1 : deriv ((y.state t).fullFuel ν ρ F) =ᶠ[𝓝 x] Φx := hΦx.mono fun z hz => hz.deriv
        have hΦxx' := hΦxx.congr_of_eventuallyEq hd1
        have hΦx0 := hΦx.self_of_nhds
        -- `x ∈ stripSet P C.M` and `1 ≤ x ≤ 2`
        have hP0 : 0 < (y.state t).P ν := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) hFc.hPb
        have hlogP_ge25 : 25 ≤ Real.log ((y.state t).P ν) := by
          have h1 : Real.exp 25 ≤ y.β t := (le_trans (le_max_left _ _) (le_max_right _ _)).trans (hβ_Pbig_on t htI)
          have hl := Real.log_le_log (Real.exp_pos 25) (h1.trans hFc.hPβ)
          rwa [Real.log_exp] at hl
        have hx_strip : x ∈ stripSet ((y.state t).P ν) C.M := by
          have h1 : stripCut 1 innerC0 ((y.state t).P ν) = cutPoint 1 ((y.state t).P ν) := rfl
          have h2 : stripCut C.M innerC0 ((y.state t).P ν) = cutPoint C.M ((y.state t).P ν) := rfl
          rw [h1] at hx1; rw [h2] at hx2
          have hx1_ge1 : 1 ≤ x := by
            unfold cutPoint at hx1
            have hnum : 0 ≤ 1 * Real.log ((y.state t).P ν) - innerC0 := by linarith only [hlogP_ge25, innerC0_bounds.2]
            linarith only [hx1, div_nonneg hnum hP0.le]
          refine ⟨by linarith only [hx1_ge1], ?_⟩
          rw [abs_le]
          have heta1 : 1 * Real.log ((y.state t).P ν) ≤ etaCoord ((y.state t).P ν) x := by
            unfold etaCoord; unfold cutPoint at hx1
            have := (div_le_iff₀ hP0).mp (show (1 * Real.log ((y.state t).P ν) - innerC0) / (y.state t).P ν ≤ x - 1 by linarith only [hx1])
            linarith only [this]
          have heta2 : etaCoord ((y.state t).P ν) x ≤ C.M * Real.log ((y.state t).P ν) := by
            unfold etaCoord; unfold cutPoint at hx2
            have := (le_div_iff₀ hP0).mp (show x - 1 ≤ (C.M * Real.log ((y.state t).P ν) - innerC0) / (y.state t).P ν by linarith only [hx2])
            linarith only [this]
          exact ⟨by nlinarith only [heta1, hlogP_ge25, C.hM_pos], heta2⟩
        have hx_le2 : x ≤ 2 := by
          unfold stripCut at hx2
          have ha_ge : A_M ≤ refA ν (y.β t) := by
            have h1 : Real.exp A_M ≤ y.β t :=
              (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans (hβ_Pbig_on t htI)
            have hl := Real.log_le_log (Real.exp_pos A_M) h1; rw [Real.log_exp] at hl
            exact hl.trans hFc.hloga
          have hbig := hA_M (refA ν (y.β t)) ha_ge
          have hexpP : Real.exp (1 / 2 * refA ν (y.β t)) ≤ (y.state t).P ν := by
            rw [show (1 / 2 : ℝ) * refA ν (y.β t) = refA ν (y.β t) / 2 by ring]; exact hFc.hexpP
          have hnum : C.M * Real.log ((y.state t).P ν) - innerC0 ≤ (y.state t).P ν := by
            have h1 : C.M * Real.log ((y.state t).P ν) ≤ C.M * refA ν (y.β t) :=
              mul_le_mul_of_nonneg_left hFc.hlogP C.hM_pos.le
            have ha50 : (50000 : ℝ) ≤ refA ν (y.β t) := hFc.ha
            have ha1 : 1 ≤ refA ν (y.β t) := by linarith only [ha50]
            have h2 : C.M * Real.log ((y.state t).P ν) - innerC0 ≤
                (C.M + |innerC0| + 1) * (refA ν (y.β t) + 1) ^ 1 := by
              rw [pow_one]; nlinarith only [h1, neg_le_abs innerC0, abs_nonneg innerC0, ha1, C.hM_pos]
            exact h2.trans (hbig.trans hexpP)
          have hdiv : (C.M * Real.log ((y.state t).P ν) - innerC0) / (y.state t).P ν ≤ 1 := by
            rw [div_le_one hP0]; exact hnum
          linarith only [hx2, hdiv]
        -- `E t x ≥ (1/1000) * P^2` from `assembled_hot_hyp` `(H3a)`
        have hE_low : (1 / 1000 : ℝ) * (y.state t).P ν ^ 2 ≤ profEvalE ν (y.β t) x := by
          obtain ⟨hy, hG⟩ := hZ (y.β t)
            ((le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans hβt) ν hνI
          obtain ⟨ξm, _, _, ⟨_, hPm_lo, _⟩, hH3a, _, _, _⟩ := hAH (y.β t)
            ((le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))).trans hβt)
            ν hνI _ hy hG
          set Pm := asmP canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) ξm
          have hPm_lo' : 99 / 100 * (y.state t).P ν ≤ Pm := hPm_lo
          have hx1_ge1 : 1 ≤ x := by
            unfold stripCut at hx1
            have hnum : 0 ≤ 1 * Real.log ((y.state t).P ν) - innerC0 := by linarith only [hlogP_ge25, innerC0_bounds.2]
            linarith only [hx1, div_nonneg hnum hP0.le]
          have h20 : 20 ≤ innerC0 + Pm * (x - 1) := by
            unfold stripCut at hx1
            have hPx : Real.log ((y.state t).P ν) - innerC0 ≤ (y.state t).P ν * (x - 1) := by
              have := (div_le_iff₀ hP0).mp (show (1 * Real.log ((y.state t).P ν) - innerC0) / (y.state t).P ν ≤ x - 1 by linarith only [hx1])
              linarith only [this]
            have hPm_x : 99 / 100 * ((y.state t).P ν * (x - 1)) ≤ Pm * (x - 1) := by
              have := mul_le_mul_of_nonneg_right hPm_lo' (by linarith only [hx1_ge1] : 0 ≤ x - 1); linarith only [this]
            linarith only [hPx, hPm_x, hlogP_ge25, innerC0_bounds.1, innerC0_bounds.2]
          have h3a := hH3a x h20 hx_le2
          have hf_nn : 0 ≤ asmF canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x := by
            have hβFu : βFu ≤ y.β t :=
              (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
                (le_trans (le_max_right _ _) (le_max_right _ _))))).trans (hβ_Pbig_on t htI)
            have h1 := ((hFu ν hνI (y.β t) hβFu).1 x (by linarith only [hx1_ge1])).1.le
            have hfeq : profF ν (y.β t) x = asmF canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x := by
              show asmF canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) |x| = _
              rw [abs_of_nonneg (by linarith only [hx1_ge1])]
            rwa [hfeq] at h1
          have hPm_pos : 0 < Pm := by linarith only [hPm_lo', hP0]
          have h1mf : 1 - asmF canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x ≤ 1 := by
            linarith only [hf_nn]
          have hE_eq : Real.exp (asmW canonK canonK' (y.β t) ν (mZero canonK canonK' (y.β t) ν) x) =
              profEvalE ν (y.β t) x := by
            unfold profEvalE profW; congr 2; rw [abs_of_nonneg (by linarith only [hx1_ge1])]
          rw [hE_eq] at h3a
          have hE_ge : (1 / 400 : ℝ) * (ν * Pm ^ 2) ≤ profEvalE ν (y.β t) x := by
            have h1 : (1 / 400 : ℝ) ≤ profEvalE ν (y.β t) x / (ν * Pm ^ 2) :=
              h3a.trans (mul_le_of_le_one_right (div_nonneg (Real.exp_pos _).le (by positivity)) h1mf)
            rwa [le_div_iff₀ (by positivity)] at h1
          have hsq : (99 / 100 : ℝ) ^ 2 * (y.state t).P ν ^ 2 ≤ Pm ^ 2 := by
            have := pow_le_pow_left₀ (by positivity) hPm_lo' 2; linarith only [this]
          nlinarith only [hE_ge, hsq, hν1, sq_nonneg ((y.state t).P ν)]
        -- Physical positivity `0 ≤ 1 + (yh + v) / (ρ B)` from `T ≥ 0`
        have hphys : 0 ≤ 1 + ((y.state t).yh ν x + (y.state t).rawZv ν ρ T x) / ((ρ : ℝ) * (y.state t).B ρ) := by
          have hTnn : 0 ≤ T (y.τ t) ((y.state t).lam ρ * x) :=
            hctx.nonneg_T _ (hctx.τ_mem t (Ioo_subset_Icc_self (hIoc_ext ht))) _
          have hq0 : 0 < (y.state t).q := div_pos (hβ0_on t htI) hK0
          have hqΘ : (y.state t).q * (y.state t).Theta ρ = (ρ : ℝ) * (y.state t).B ρ := by
            obtain ⟨hTh0, h2, h3⟩ := DynCold.theta_facts hρ (hβ0_on t htI) hK0
            show (y.β t / y.K t) * ((y.β t / ((ρ : ℝ) * y.K t)) ^ (1 / ((ρ : ℝ) - 1))) =
              (ρ : ℝ) * chartB ρ (y.β t) (y.K t)
            rw [h2, mul_assoc, ← Real.rpow_add_one hTh0.ne', sub_add_cancel, h3]
          have hsum : (ρ : ℝ) * (y.state t).B ρ + ((y.state t).yh ν x + (y.state t).rawZv ν ρ T x) =
              (y.state t).q * T (y.τ t) ((y.state t).lam ρ * x) := by
            have hvdef : (y.state t).rawZv ν ρ T x =
                (y.state t).q * (T (y.τ t) ((y.state t).lam ρ * x) - (y.state t).Theta ρ) - (y.state t).yh ν x := by
              unfold ChartState.rawZv ChartState.yh ChartState.Wh; dsimp only [ChartTraj.state]; ring
            linarith only [hvdef, hqΘ]
          have hρB0 : 0 < (ρ : ℝ) * (y.state t).B ρ := mul_pos hρ0 (hslow t ht).2.2.2.2.2.2
          have hfrac : 1 + ((y.state t).yh ν x + (y.state t).rawZv ν ρ T x) / ((ρ : ℝ) * (y.state t).B ρ) =
              ((ρ : ℝ) * (y.state t).B ρ + ((y.state t).yh ν x + (y.state t).rawZv ν ρ T x)) /
                ((ρ : ℝ) * (y.state t).B ρ) := one_add_div hρB0.ne'
          rw [hfrac, hsum]
          exact div_nonneg (mul_nonneg hq0.le hTnn) hρB0.le
        refine ⟨hΦs.differentiableAt, hΦx0.differentiableAt, hΦxx'.differentiableAt, ?_, hE_low,
          by linarith only [(abs_le.mp (hv1 t (hs_sub htI) x hx_strip)).1], hphys⟩
        rw [hΦs.deriv, hΦxx'.deriv, hΦx0.deriv]
        have hEeq : Real.exp (refW canonK canonK' ν (y.β t) x) = profEvalE ν (y.β t) x := rfl
        have hyheq : refW canonK canonK' ν (y.β t) x - calW (y.β t) - 2 * y.h t = (y.state t).yh ν x := by
          show profW ν (y.β t) x - calW (y.β t) - 2 * y.h t = profW ν (y.β t) x - (calW (y.β t) + 2 * y.h t); ring
        have hrexp : rawExp ρ (chartB ρ (y.β t) (y.K t)) ((y.state t).yh ν x) ((y.state t).rawZv ν ρ T x) =
            Real.exp ((y.state t).rawZv ν ρ T x + QBf (ρ : ℝ) ((y.state t).B ρ)
              ((y.state t).yh ν x + (y.state t).rawZv ν ρ T x)) := rfl
        rw [hEeq, hyheq, hrexp]; rfl)
      -- Fuel cap `0 ≤ fullFuel ≤ CF * β`
      (fun t ht x _ _ => by
        have hH := hH1 t (hs_sub ht)
        have hF := hFcap (y.τ t) (hctx.τ_mem t ⟨ht.1, ht.2.trans (hs_end.2.trans hs1e)⟩) ((y.state t).lam ρ * x)
        have hq0 : 0 < (y.state t).q := div_pos (hβ0_on t ht) (hctx.K_pos t ⟨ht.1, ht.2.trans (hs_end.2.trans hs1e)⟩)
        refine ⟨mul_nonneg (mul_nonneg hq0.le hν0.le) hF.1, ?_⟩
        show (y.β t / y.K t) * ν * F (y.τ t) ((y.state t).lam ρ * x) ≤ CF * y.β t
        have hKm2 : 0 < C.Kminus / 2 := by linarith only [C.hKminus_pos]
        have h1 : y.β t / y.K t ≤ y.β t / (C.Kminus / 2) :=
          div_le_div_of_nonneg_left (hβ0_on t ht).le hKm2 hH.1
        have h2 : (y.β t / y.K t) * ν * F (y.τ t) ((y.state t).lam ρ * x) ≤ (y.β t / (C.Kminus / 2)) * 1 * Cbd :=
          mul_le_mul (mul_le_mul h1 hν2.le hν0.le (div_nonneg (hβ0_on t ht).le hKm2.le)) hF.2 hF.1
            (mul_nonneg (div_nonneg (hβ0_on t ht).le hKm2.le) zero_le_one)
        have h3 : (y.β t / (C.Kminus / 2)) * 1 * Cbd = (2 * Cbd / C.Kminus) * y.β t := by ring
        have h4 : 2 * Cbd / C.Kminus ≤ CF := le_max_left _ _
        nlinarith only [h2, h3, h4, hβ0_on t ht])
      -- Initial fuel domination `0 ≤ fullFuel s₀ ≤ 2 * profF` on `[stripCut 1, stripCut M]`
      (fun x hx1 hx2 => by
        have hs0I : s₀ ∈ Icc s₀ s_end := left_mem_Icc.mpr hs_end.1
        have hFc := hCF_on s₀ hs0I
        have hP0 : 0 < (y.state s₀).P ν := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) hFc.hPb
        have hlogP_ge25 : 25 ≤ Real.log ((y.state s₀).P ν) := by
          have h1 : Real.exp 25 ≤ y.β s₀ := (le_trans (le_max_left _ _) (le_max_right _ _)).trans (hβ_Pbig_on s₀ hs0I)
          have hl := Real.log_le_log (Real.exp_pos 25) (h1.trans hFc.hPβ); rwa [Real.log_exp] at hl
        have hx0 : 0 ≤ x := by
          unfold stripCut at hx1
          have hnum : 0 ≤ 1 * Real.log ((y.state s₀).P ν) - innerC0 := by linarith only [hlogP_ge25, innerC0_bounds.2]
          linarith only [hx1, div_nonneg hnum hP0.le]
        have ha50 : (50000 : ℝ) ≤ refA ν (y.β s₀) := hFc.ha
        have ha1 : 1 ≤ refA ν (y.β s₀) := by linarith only [ha50]
        have hx_le2 : x ≤ 2 := by
          unfold stripCut at hx2
          have ha_ge : A_M ≤ refA ν (y.β s₀) := by
            have h1 : Real.exp A_M ≤ y.β s₀ :=
              (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))).trans (hβ_Pbig_on s₀ hs0I)
            have hl := Real.log_le_log (Real.exp_pos A_M) h1; rw [Real.log_exp] at hl
            exact hl.trans hFc.hloga
          have hbig := hA_M (refA ν (y.β s₀)) ha_ge
          have hexpP : Real.exp (1 / 2 * refA ν (y.β s₀)) ≤ (y.state s₀).P ν := by
            rw [show (1 / 2 : ℝ) * refA ν (y.β s₀) = refA ν (y.β s₀) / 2 by ring]; exact hFc.hexpP
          have hnum : C.M * Real.log ((y.state s₀).P ν) - innerC0 ≤ (y.state s₀).P ν := by
            have h1 : C.M * Real.log ((y.state s₀).P ν) ≤ C.M * refA ν (y.β s₀) :=
              mul_le_mul_of_nonneg_left hFc.hlogP C.hM_pos.le
            exact (by rw [pow_one]; nlinarith only [h1, neg_le_abs innerC0, abs_nonneg innerC0, ha1, C.hM_pos] :
              C.M * Real.log ((y.state s₀).P ν) - innerC0 ≤ (C.M + |innerC0| + 1) * (refA ν (y.β s₀) + 1) ^ 1).trans
              (hbig.trans hexpP)
          have hdiv : (C.M * Real.log ((y.state s₀).P ν) - innerC0) / (y.state s₀).P ν ≤ 1 := by
            rw [div_le_one hP0]; exact hnum
          linarith only [hx2, hdiv]
        -- `3 ≤ Ξ(s₀)`, so `x < Ξ(s₀)`
        have hXi3 : 3 ≤ (y.state s₀).Xi ρ C.R := by
          have hβs := hβge s₀ (hs_sub hs0I)
          have hc₁0 : 0 < (1 / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ := Real.rpow_pos_of_pos (by positivity) _
          have hBlow : (1 / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ * y.β s₀ ^ pExp ρ ≤ (y.state s₀).B ρ := by
            unfold ChartState.B chartB
            rw [← Real.mul_rpow (by positivity) (hβ0_on s₀ hs0I).le]
            apply Real.rpow_le_rpow (mul_nonneg (by positivity) (hβ0_on s₀ hs0I).le) _ hp0.le
            rw [one_div, inv_mul_eq_div]
            exact div_le_div_of_nonneg_left (hβ0_on s₀ hs0I).le (mul_pos hρ0 (hctx.K_pos s₀ (Icc_subset_Icc_right (hs_end.2.trans hs1e) hs0I)))
              (mul_le_mul_of_nonneg_left (hH1 s₀ (hs_sub hs0I)).2.1 hρ0.le)
          have hlogβ : 25 ≤ Real.log (y.β s₀) := by
            have h1 : Real.exp 25 ≤ y.β s₀ := (le_trans (le_max_left _ _) (le_max_right _ _)).trans (hβ_Pbig_on s₀ hs0I)
            have hl := Real.log_le_log (Real.exp_pos 25) h1; rwa [Real.log_exp] at hl
          have hloga : Real.log (y.β s₀) ≤ refA ν (y.β s₀) := hFc.hloga
          have hW4 : calW (y.β s₀) ≤ 4 * refA ν (y.β s₀) := by
            unfold calW
            have hll : Real.log (Real.log (y.β s₀)) ≤ Real.log (y.β s₀) := by
              linarith only [Real.log_le_sub_one_of_pos (by linarith only [hlogβ] : 0 < Real.log (y.β s₀))]
            linarith only [hll, hloga]
          have hh1 : |y.h s₀| ≤ 1 := by
            have h1 := hsm_g (y.β s₀) ((le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
              (le_trans (le_max_right _ _) (le_max_right _ _)))).trans hβs) (refA ν (y.β s₀)) ha1 hFc.halog
            simp only [pow_zero, mul_one] at h1
            have heq : Ng.eval (refA ν (y.β s₀)) * M₀.eval (refA ν (y.β s₀)) * (y.β s₀) ^ (-(pExp ρ - 1)) =
                Ng.eval (refA ν (y.β s₀)) * deltaScale M₀ ρ (refA ν (y.β s₀)) (y.β s₀) := by
              unfold deltaScale; rw [show -(pExp ρ - 1) = 1 - pExp ρ by ring]; ring
            rw [heq] at h1
            have hH := (hH1 s₀ (hs_sub hs0I)).2.2.2.2.trans h1
            linarith only [hH, abs_nonneg (y.state s₀).b, abs_nonneg (y.cVelOn ν (Icc s₀ s_ext) s₀)]
          have h := hXi_ev (y.β s₀) ((le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
            (le_trans (le_max_right _ _) (le_max_right _ _)))).trans hβs) (refA ν (y.β s₀)) (by linarith only [ha1]) hFc.halog
          rw [pow_one, div_mul_eq_mul_div, div_le_iff₀ hc₁0] at h
          have h1 : 4 * refA ν (y.β s₀) + 2 + 2 * |Real.log (C.R / 3)| ≤
              (6 + 2 * |Real.log (C.R / 3)|) * refA ν (y.β s₀) := by
            nlinarith only [ha1, abs_nonneg (Real.log (C.R / 3))]
          have h2 : (calW (y.β s₀) - (y.state s₀).B ρ) / 2 + y.h s₀ ≤ Real.log (C.R / 3) := by
            linarith only [h, h1, hW4, hBlow, (abs_le.mp hh1).2, neg_abs_le (Real.log (C.R / 3))]
          have hlam_le : (y.state s₀).lam ρ ≤ C.R / 3 := by
            have he := Real.exp_le_exp.mpr h2; rwa [Real.exp_log (div_pos C.hR_pos (by norm_num))] at he
          show 3 ≤ C.R / (y.state s₀).lam ρ
          have hlam0 : 0 < (y.state s₀).lam ρ := Real.exp_pos _
          rw [le_div_iff₀ hlam0]
          linarith only [hlam_le]
        exact hinit x ⟨hx0, by linarith only [hx_le2, hXi3]⟩)
      -- Reference bound `assembled_reference_bound` at `s₀`
      (fun x hx22 hx2 => by
        have hs0I : s₀ ∈ Icc s₀ s_end := left_mem_Icc.mpr hs_end.1
        have hβs := hβge s₀ (hs_sub hs0I)
        obtain ⟨hy, hG⟩ := hZ (y.β s₀) ((le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans hβs) ν hνI
        have hrb := (hRB (y.β s₀) ((le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
          (le_trans (le_max_left _ _) (le_max_right _ _)))).trans hβs) ν hνI _ hy hG).2 x hx22 hx2
        have hx1 : 0 ≤ x := by
          have hP0 : 0 < (y.state s₀).P ν := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) (hCF_on s₀ hs0I).hPb
          have : 0 ≤ x - 1 := by by_contra hlt; push Not at hlt; nlinarith only [hx22, hP0, hlt]
          linarith only [this]
        have hf_eq : profF ν (y.β s₀) x = asmF canonK canonK' (y.β s₀) ν (mZero canonK canonK' (y.β s₀) ν) x := by
          show asmF canonK canonK' (y.β s₀) ν (mZero canonK canonK' (y.β s₀) ν) |x| = _; rw [abs_of_nonneg hx1]
        rw [hf_eq]; exact hrb)
      ((le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans (hβge s₀ (left_mem_Icc.mpr hs01)))
      -- `4 * (CF * β) ≤ P^2`
      (fun t ht => by
        have hFc := hCF_on t ht
        have h4CF : 4 * CF ≤ y.β t := (le_trans (le_max_right _ _) (le_max_left _ _)).trans (hβ_Pbig_on t ht)
        have hPβ : y.β t ≤ (y.state t).P ν := hFc.hPβ
        nlinarith only [h4CF, hPβ, hβ0_on t ht])
      hJP
    intro s hs Kx hKx
    have hP1 : 1 ≤ (y.state s).P ν := by
      have h8 : (10 : ℝ) ^ 8 ≤ (y.state s).P ν := (hCF_on s hs).hPb
      linarith only [h8]
    exact hres s hs (cutPoint Kx ((y.state s).P ν)) (cutPoint_mono hP1 hKx.1) (cutPoint_mono hP1 hKx.2)
  -- Now cover all `s ∈ Icc s₀ s₁` (including `s = s₁` when `s₀ < s₁` by continuity)
  rcases hs01.eq_or_lt with rfl | hlt
  · intro s hs Kx hKx
    exact hcore s₀ ⟨le_rfl, le_rfl⟩ (Or.inl rfl) s hs Kx hKx
  · intro s hs Kx hKx
    rcases hs.2.eq_or_lt with hs_eq | hs_lt
    · -- Transfer from `Ico s₀ s₁` to `s₁` by continuity
      rw [hs_eq]
      have hF_on : ∀ t ∈ Ico s₀ s₁,
          (y.state t).fullFuel ν ρ F (cutPoint Kx ((y.state t).P ν)) ≤
            ((y.state t).P ν) ^ (-J') := fun t ht =>
        hcore t ⟨ht.1, ht.2.le⟩ (Or.inr ht.2) t ⟨ht.1, le_rfl⟩ Kx hKx
      have hCF_all : ∀ t ∈ Icc s₀ s₁, ColdFacts canonK canonK' ν 7 (y.β t) := fun t ht =>
        hcf (y.β t) ((le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))).trans
          (hβge t ht)) ν hνI
      have hP_cont : ContinuousOn (fun t => (y.state t).P ν) (Icc s₀ s₁) := fun t ht => by
        obtain ⟨_, hdP, _⟩ := (hCF_all t ht).hdP
        exact ContinuousAt.comp_continuousWithinAt (g := fun b => Pstar (famA canonK canonK' ν b))
          hdP.continuousAt (hctx.cont_β.mono (Icc_subset_Icc_right hs1e) t ht)
      have hbh_cont : ContinuousOn (fun t => cutPoint Kx ((y.state t).P ν)) (Icc s₀ s₁) :=
        continuousOn_const.add (((continuousOn_const.mul (hP_cont.log fun t ht =>
          (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) (hCF_all t ht).hPb).ne')).sub continuousOn_const).div
          hP_cont fun t ht => (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) (hCF_all t ht).hPb).ne')
      have hq_cont : ContinuousOn (fun t => (y.state t).q * ν) (Icc s₀ s₁) :=
        ((hctx.cont_β.mono (Icc_subset_Icc_right hs1e)).div (hctx.cont_K.mono (Icc_subset_Icc_right hs1e))
          (fun t ht => (hctx.K_pos t (Icc_subset_Icc_right hs1e ht)).ne')).mul continuousOn_const
      have hlam_cont : ContinuousOn (fun t => (y.state t).lam ρ) (Icc s₀ s₁) := by
        have hsubI : Icc s₀ s₁ ⊆ Icc s₀ s_ext := Icc_subset_Icc_right hs1e
        have hW_c : ContinuousOn (fun t => calW (y.β t)) (Icc s₀ s₁) := by
          unfold calW
          have hlog1 : ContinuousOn (fun t => Real.log (y.β t)) (Icc s₀ s₁) :=
            (hctx.cont_β.mono hsubI).log (fun t ht => (lt_trans zero_lt_one (hctx.β_gt_one t (hsubI ht))).ne')
          exact (continuousOn_const.mul hlog1).add (continuousOn_const.mul (hlog1.log fun t ht =>
            (Real.log_pos (hctx.β_gt_one t (hsubI ht))).ne'))
        have hB_c : ContinuousOn (fun t => (y.state t).B ρ) (Icc s₀ s₁) := by
          unfold ChartState.B chartB
          exact ((hctx.cont_β.mono hsubI).div (continuousOn_const.mul (hctx.cont_K.mono hsubI))
            (fun t ht => (mul_pos hρ0 (hctx.K_pos t (hsubI ht))).ne')).rpow_const
            (fun t ht => Or.inl (div_pos (lt_trans zero_lt_one (hctx.β_gt_one t (hsubI ht)))
              (mul_pos hρ0 (hctx.K_pos t (hsubI ht)))).ne')
        exact Real.continuous_exp.comp_continuousOn (((hW_c.sub hB_c).div_const 2).add (hctx.cont_h.mono hsubI))
      have hlhs_cont : ContinuousOn (fun t => (y.state t).fullFuel ν ρ F (cutPoint Kx ((y.state t).P ν))) (Icc s₀ s₁) := by
        have hmap : ContinuousOn (fun t => (y.τ t, (y.state t).lam ρ * cutPoint Kx ((y.state t).P ν))) (Icc s₀ s₁) :=
          (hctx.cont_τ.mono (Icc_subset_Icc_right hs1e)).prodMk (hlam_cont.mul hbh_cont)
        exact hq_cont.mul (hctx.sol.cont_F.comp hmap fun t ht => ⟨hctx.τ_mem t (Icc_subset_Icc_right hs1e ht), mem_univ _⟩)
      have hrhs_cont : ContinuousOn (fun t => ((y.state t).P ν) ^ (-J')) (Icc s₀ s₁) :=
        hP_cont.rpow_const fun t ht => Or.inl (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 ^ 8) (hCF_all t ht).hPb).ne'
      have hne : (𝓝[Ico s₀ s₁] s₁).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hlt.ne]; exact right_mem_Icc.mpr hlt.le
      exact le_of_tendsto_of_tendsto
        ((hlhs_cont s₁ (right_mem_Icc.mpr hlt.le)).tendsto.mono_left (nhdsWithin_mono s₁ Ico_subset_Icc_self))
        ((hrhs_cont s₁ (right_mem_Icc.mpr hlt.le)).tendsto.mono_left (nhdsWithin_mono s₁ Ico_subset_Icc_self))
        (eventually_nhdsWithin_of_forall hF_on)
    · exact hcore s ⟨hs.1, hs.2⟩ (Or.inr hs_lt) s ⟨hs.1, le_rfl⟩ Kx hKx

end ThermoBlowup.Dyn.Final.C
