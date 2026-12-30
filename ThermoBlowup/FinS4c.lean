/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track S (Part 4c): `Need.interior_parts34` Parts (3_static) & (4) (N11)

Completes Track S Item S-d (`Dyn.VIIA.Need.interior_parts34`, N11):
1. `interior_parts34_part3_static_final`: in exact cut order
   `∀ {H : ℝ}, 6 ≤ H → ∃ K₀ : ℝ, ∀ (C : CutsData), C.H = H → K₀ ≤ C.Kin → interior_parts34_part3_static Φ.PF C`,
   combining `CentralCore.central_core_family`, `FinS4b.projPhiDot_bounds_final`, and
   `FinS4b0.psiDotFn_bound_final`.
2. `interior_parts34_part4_final`: unconditional `interior_parts34_part4 Φ.PF` (zero `C`
   dependence), via pointwise Gaussian-weight transfer at `a_min = min as at'`,
   `FinS4b0.hasDerivAt_psiFn_of_memLp_lt`, `FinS4b0.modes_central_dot_bounds`, and
   `FinS4a.mvt_log_beta`.
-/
import ThermoBlowup.FinS4a
import ThermoBlowup.FinS4b

open Real Set Filter Topology MeasureTheory Metric Complex
open scoped Real

namespace ThermoBlowup.Dyn.Final.S

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Modes ThermoBlowup.CentralCol
open ThermoBlowup.Exact

/-! ### 1. N11 Part (3_static): `interior_parts34_part3_static_final` -/

set_option maxHeartbeats 1600000 in
/-- **N11 Part (3_static) (`interior_parts34_part3_static Φ.PF C`)** in exact cut order
`C.H = H → K₀ ≤ C.Kin`: central column quadratic envelopes, `projPhiDot` prepared-norm &
quadratic envelopes, and unconditional `psiDotFn` operator bound. -/
theorem interior_parts34_part3_static_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    {H : ℝ} (hH6 : 6 ≤ H) :
    ∃ K₀ : ℝ, ∀ (C : CutsData), C.H = H → K₀ ≤ C.Kin → interior_parts34_part3_static Φ.PF C := by
  have hν1 : 1 / 2 ≤ ν := Φ.hν1
  have hν2 : ν < 1 := Φ.hν2
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hω : Continuous wPin := Φ.hwPin.1.continuous
  have hωs : ∀ η, 1 ≤ |η| → wPin η = 0 := Φ.hwPin.2.1
  have hd₀ : ∫ η, wPin η * deriv innerTheta η ≠ 0 := Φ.hwPin.2.2
  obtain ⟨K₀, _, hproj_all⟩ := projPhiDot_bounds_final Φ hH6
  obtain ⟨N_pd, β_pd, hβ_pd1, hpd⟩ := psiDotFn_bound_final Φ
  obtain ⟨K_cc, _, hcc_all⟩ :=
    CentralCol.central_core_family hν1 hν2 Φ.isNamed.named.central hω hωs hd₀ (H := 0) le_rfl
  obtain ⟨_, _, C_cc, n_cc, _, _, hCcc1, β_cc, hcc⟩ := hcc_all K_cc le_rfl
  obtain ⟨β_cf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  refine ⟨K₀, fun C hCH hCKin => ?_⟩
  obtain ⟨N_pr, β_pr, hβ_pr1, hβ_pr4, hpr⟩ := hproj_all C hCH hCKin
  let N_phi : PosPoly := (PosPoly.const (2 * C_cc) (by positivity)).mul
    ((PosPoly.linear 1 1 one_pos zero_le_one).pow n_cc)
  let N : PosPoly := (N_pr.add N_pd).add N_phi
  let β₀ : ℝ := max (max β_pr β_pd) (max β_cc β_cf)
  refine ⟨N, β₀, hβ_pr1.trans ((le_max_left _ _).trans (le_max_left _ _)),
    lt_of_lt_of_le hβ_pr4 ((le_max_left _ _).trans (le_max_left _ _)),
    fun β hβ hβ0 => ?_⟩
  have hβ_pr : β_pr ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans hβ0
  have hβ_pd : β_pd ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ0
  have hβ_cc : β_cc ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hβ0
  have hβ_cf : β_cf ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ0
  have hCF := hcf β hβ_cf ν hνI
  have ha50 : (50000 : ℝ) ≤ refA ν β := hCF.ha
  have ha0 : 0 < refA ν β := by linarith only [ha50]
  have hP8 : (10 : ℝ) ^ 8 ≤ refP ν β := hCF.hPb
  have hP1 : 1 ≤ refP ν β := by linarith only [hP8]
  have hsP1 : 1 ≤ √(refP ν β) := Real.one_le_sqrt.mpr hP1
  have hN_ge : N_pr.eval (refA ν β) ≤ N.eval (refA ν β) ∧
      N_pd.eval (refA ν β) ≤ N.eval (refA ν β) ∧
      N_phi.eval (refA ν β) ≤ N.eval (refA ν β) := by
    simp only [N, PosPoly.eval_add]
    have e1 := N_pr.eval_nonneg ha0.le
    have e2 := N_pd.eval_nonneg ha0.le
    have e3 := N_phi.eval_nonneg ha0.le
    exact ⟨by linarith only [e2, e3], by linarith only [e1, e3], by linarith only [e1, e2]⟩
  obtain ⟨_, _, _, _, _, hcc₀⟩ := hcc β hβ_cc
  let D := Φ.PF.coupled β hβ
  let S := Φ.PF.five β hβ
  dsimp only
  intro i hi
  obtain ⟨_, _, hprep, hquad, _⟩ := hpr β hβ hβ_pr i hi
  have hpsi := hpd β hβ hβ_pd i hi
  -- Pointwise bound on `S.phiU i` and `S.phiV i` via `CentralCore.central_core_family`
  have hphi_bd : ∀ x ≥ 0, |S.phiU i x| + |S.phiV i x| ≤ N.eval (refA ν β) * √(refP ν β) * (1 + x) ^ 2 := by
    have hcases : i = .weak ∨ i = .amp := by simpa [centralModes] using hi
    have hnorm_or : (S.eig i = Φ.lam .weak β ∧ ‖(S.phi i : H2Space (refA ν β))‖ = 1) ∨
        (S.eig i = Φ.lam .amp β ∧ ouRep D.ha (S.phi i : H2Space (refA ν β)).1 0 = 1) := by
      rcases hcases with rfl | rfl
      · left; exact ⟨Φ.isNamed.eig_eq β hβ .weak, S.hnorm_weak⟩
      · right
        refine ⟨Φ.isNamed.eig_eq β hβ .amp, ?_⟩
        have hre : (ouRep D.ha (S.phi .amp : H2Space (refA ν β)).1 0).re = 1 := by
          have := S.hnorm_amp; simpa using this
        have him : (ouRep D.ha (S.phi .amp : H2Space (refA ν β)).1 0).im = 0 :=
          (S.hphi_real .amp 0 le_rfl).1
        exact Complex.ext hre him
    have hcb := (hcc₀ D (S.eig i) (S.phi i) (S.hphi_eig i) hnorm_or _ rfl).2.2.2
    intro x hx
    obtain ⟨hu, hv⟩ := hcb.val x hx
    have h12 : (1 + x) ^ (1 / 2 : ℝ) ≤ (1 + x) ^ 2 := by
      calc (1 + x) ^ (1 / 2 : ℝ) ≤ (1 + x) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = (1 + x) ^ (2 : ℕ) := Real.rpow_natCast _ 2
    have hpa : refA ν β ^ n_cc ≤ (refA ν β + 1) ^ n_cc :=
      pow_le_pow_left₀ ha0.le (by linarith) _
    have hNeval : N_phi.eval (refA ν β) = 2 * C_cc * (refA ν β + 1) ^ n_cc := by
      simp only [N_phi, PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_pow, PosPoly.eval_linear]
      ring
    have hreU : |S.phiU i x| ≤ ‖ouRep D.ha (S.phi i : H2Space (refA ν β)).1 x‖ := by
      unfold FiveModeData.phiU; rw [abs_of_nonneg hx]; exact Complex.abs_re_le_norm _
    have hreV : |S.phiV i x| ≤ ‖ouRep D.ha (S.phi i : H2Space (refA ν β)).2 x‖ := by
      unfold FiveModeData.phiV; rw [abs_of_nonneg hx]; exact Complex.abs_re_le_norm _
    calc |S.phiU i x| + |S.phiV i x|
        ≤ 2 * C_cc * refA ν β ^ n_cc * (1 + x) ^ (1 / 2 : ℝ) := by linarith only [hreU, hreV, hu, hv]
      _ ≤ 2 * C_cc * (refA ν β + 1) ^ n_cc * (1 + x) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpa (by positivity)) h12 (Real.rpow_nonneg (by linarith) _) (by positivity)
      _ = N_phi.eval (refA ν β) * (1 + x) ^ 2 := by rw [hNeval]
      _ ≤ N.eval (refA ν β) * √(refP ν β) * (1 + x) ^ 2 :=
          mul_le_mul_of_nonneg_right (hN_ge.2.2.trans (le_mul_of_one_le_right (N.eval_nonneg ha0.le) hsP1)) (sq_nonneg _)
  exact ⟨hphi_bd,
    hprep.trans hN_ge.1,
    fun x hx => (hquad x hx).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hN_ge.1 (Real.sqrt_nonneg _)) (sq_nonneg _)),
    fun u v hu hv => (hpsi u v hu hv).trans (mul_le_mul_of_nonneg_right hN_ge.2.1 (x2Norm_nonneg _ _ _))⟩

/-! ### 2. N11 Part (4): `interior_parts34_part4_final` -/

set_option maxHeartbeats 1600000 in
/-- **N11 Part (4) (`interior_parts34_part4 Φ.PF`)** — unconditional (zero `C` dependence):
if `(Φ.PF.five βt hβt).psiFn i Ru Rv = 0` and `|refA ν βt - refA ν βs| ≤ 1`, then
`|(Φ.PF.five βs hβs).psiFn i Ru Rv| ≤ N.eval as * |log βt - log βs| * (Xbd + Ebd)`. -/
theorem interior_parts34_part4_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    interior_parts34_part4 Φ.PF := by
  have hν1 : 1 / 2 ≤ ν := Φ.hν1
  have hν2 : ν < 1 := Φ.hν2
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨N_md, β_md, hβ_md1, _, hmd⟩ := modes_central_dot_bounds Φ
  obtain ⟨β_hd, hβ_hd1, _, hhd⟩ := hasDerivAt_psiFn_of_memLp_lt Φ
  obtain ⟨β_pc1, hpc1⟩ := ProfileC1.assemblev3_theorem canonColdFamily
  have hA_pc1 := (hpc1 ν hνI).1
  have hA_vel_pc1 := (hpc1 ν hνI).2.2.2.2.2.2.2
  obtain ⟨β_cf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  have hI4 : IntegrableOn (fun x => (1 + x) ^ 4 * gw 1 x) (Ioi 0) :=
    integrableOn_one_add_pow_gw1 4
  let M4 : ℝ := ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x
  have hM4_nn : 0 ≤ M4 := setIntegral_nonneg measurableSet_Ioi fun x hx =>
    mul_nonneg (pow_nonneg (by have : 0 < x := hx; linarith) 4) (Real.exp_pos _).le
  -- Bound `N_md.eval (as + 1)` by a PosPoly in `as`: `N_md.eval (as + 1) ≤ 2^deg * (N_md.eval as + N_md.eval 1)`
  -- Even simpler: `N_md.eval (as + 1) ≤ (2 ^ N_md.deg) * (N_md.eval as)` when `1 ≤ as`!
  let C_tr : ℝ := (Real.exp 1 + √M4) * (2 : ℝ) ^ N_md.deg + 1
  have hCtr0 : 0 < C_tr := by positivity
  let N : PosPoly := (PosPoly.const C_tr hCtr0).mul N_md
  let β₀ : ℝ := max (max (max Φ.β₁ 5) (max β_md β_hd)) (max (β_pc1 + 1) β_cf)
  refine ⟨N, β₀,
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)),
    lt_of_lt_of_le (by norm_num : (4 : ℝ) < 5)
      (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)),
    fun βs hβs βt hβt hβs0 hβt0 hnear i hi Ru Rv Xbd Ebd hX hE hRu_t hRv_t _ _ hzero hXbd hEbd => ?_⟩
  have hβ_md_le : β_md ≤ β₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hβ_hd_le : β_hd ≤ β₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hβ_pc1_le : β_pc1 + 1 ≤ β₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hβ_cf_le : β_cf ≤ β₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hβ1_le : Φ.β₁ ≤ β₀ := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  have hβ0_pos : 0 < β₀ := by
    have : (5 : ℝ) ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
    linarith
  have hβs_pos : 0 < βs := lt_of_lt_of_le hβ0_pos hβs0
  have hβt_pos : 0 < βt := lt_of_lt_of_le hβ0_pos hβt0
  let as := refA ν βs
  let at' := refA ν βt
  have has50 : (50000 : ℝ) ≤ as := (hcf βs (hβ_cf_le.trans hβs0) ν hνI).ha
  have hat50 : (50000 : ℝ) ≤ at' := (hcf βt (hβ_cf_le.trans hβt0) ν hνI).ha
  have has1 : 1 ≤ as := by linarith only [has50]
  have hat0 : 0 < at' := by linarith only [hat50]
  -- Monotonicity of `refA ν` on `Ici β₀`
  have ha_mono : MonotoneOn (refA ν) (Ici β₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici β₀) ?_ ?_ ?_
    · exact hA_pc1.continuousOn.mono fun s hs => by
        change β_pc1 ≤ s; have : β₀ ≤ s := hs; linarith only [this, hβ_pc1_le]
    · intro s hs
      have hsp : β_pc1 < s := by
        have : β₀ ≤ s := interior_subset hs; linarith only [this, hβ_pc1_le]
      exact (hA_pc1.contDiffAt (Ici_mem_nhds hsp)).differentiableAt one_ne_zero |>.differentiableWithinAt
    · intro s hs
      have hsp : β₀ ≤ s := interior_subset hs
      have hs_pc1 : β_pc1 ≤ s := by linarith only [hsp, hβ_pc1_le]
      have hs_pos : 0 < s := lt_of_lt_of_le hβ0_pos hsp
      have h19 : 19 / 10 ≤ s * deriv (refA ν) s := (hA_vel_pc1 s hs_pc1).2.2.2.2.2.2.2.2.1.1
      exact nonneg_of_mul_nonneg_right (by linarith only [h19]) hs_pos
  let a_min : ℝ := min as at'
  let a_lo : ℝ := a_min - 1
  have hamin_50 : (50000 : ℝ) ≤ a_min := le_min has50 hat50
  have halo_1 : 1 ≤ a_lo := by dsimp only [a_lo]; linarith only [hamin_50]
  have halo_pos : 0 < a_lo := by linarith only [halo_1]
  have hamin_pos : 0 < a_min := by linarith only [hamin_50]
  -- For every `β ∈ Icc (min βs βt) (max βs βt)`, `a_lo < a_min ≤ refA ν β ≤ as + 1`
  have hmid_a : ∀ β ∈ Icc (min βs βt) (max βs βt),
      β₀ ≤ β ∧ a_lo < refA ν β ∧ a_min ≤ refA ν β ∧ refA ν β ≤ as + 1 := by
    intro β hβ
    have hβ0' : β₀ ≤ β := (le_min hβs0 hβt0).trans hβ.1
    have hlo : a_min ≤ refA ν β := by
      rcases le_total βs βt with hst | hts
      · rw [min_eq_left hst] at hβ
        exact (min_le_left as at').trans (ha_mono hβs0 hβ0' hβ.1)
      · rw [min_eq_right hts] at hβ
        exact (min_le_right as at').trans (ha_mono hβt0 hβ0' hβ.1)
    have hhi : refA ν β ≤ as + 1 := by
      have hmax_le : max as at' ≤ as + 1 := max_le (by linarith) (by linarith [(abs_le.mp hnear).2])
      rcases le_total βs βt with hst | hts
      · rw [max_eq_right hst] at hβ
        exact (ha_mono hβ0' hβt0 hβ.2).trans ((le_max_right as at').trans hmax_le)
      · rw [max_eq_left hts] at hβ
        exact (ha_mono hβ0' hβs0 hβ.2).trans ((le_max_left as at').trans hmax_le)
    exact ⟨hβ0', by dsimp only [a_lo]; linarith only [hlo], hlo, hhi⟩
  -- `Ru, Rv ∈ L²(ouMeasure a_lo)` from the quadratic envelope and `MemLp` at `at'`
  have hmem_lo : MemLp (fun x => (Ru x : ℂ)) 2 (ouMeasure a_lo) ∧
      MemLp (fun x => (Rv x : ℂ)) 2 (ouMeasure a_lo) := by
    have hmk : ∀ (g : ℝ → ℝ),
        MemLp (fun x => (g x : ℂ)) 2 (ouMeasure at') →
        (∀ x ≥ 0, |g x| ≤ Ebd * (1 + x) ^ 2) →
        MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a_lo) := by
      intro g hg hgb
      have hmeas : AEStronglyMeasurable (fun x => (g x : ℂ)) (ouMeasure a_lo) :=
        hg.aestronglyMeasurable.mono_ac ((ouMeasure_ac' a_lo).trans (ouMeasure_ac at'))
      refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
      have hdom_Ioi : IntegrableOn (fun x => (Ebd ^ 2 * ((1 + x) ^ 4 * gw 1 x))) (Ioi 0) :=
        hI4.const_mul (Ebd ^ 2)
      have hdom_ou : Integrable (fun x => ‖(g x : ℂ)‖ ^ 2) (ouMeasure a_lo) := by
        unfold ouMeasure
        rw [integrable_withDensity_iff_integrable_smul₀' (continuous_ouW a_lo).measurable.ennreal_ofReal.aemeasurable
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        refine hdom_Ioi.mono' ?_ ?_
        · exact ((continuous_ouW a_lo).measurable.ennreal_ofReal.ennreal_toReal.aestronglyMeasurable).smul
            ((hg.aestronglyMeasurable.mono_ac (ouMeasure_ac at')).norm.pow 2)
        · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
          have hx0 : 0 < x := hx
          rw [Real.norm_eq_abs, abs_of_nonneg (by
            have : 0 ≤ (ENNReal.ofReal (ouW a_lo x)).toReal := ENNReal.toReal_nonneg
            exact mul_nonneg this (sq_nonneg _))]
          rw [ENNReal.toReal_ofReal (ouW_pos a_lo x).le, smul_eq_mul, Complex.norm_real,
            Real.norm_eq_abs, sq_abs, ouW_eq_gw]
          have hgw : gw a_lo x ≤ gw 1 x := by
            unfold gw; exact Real.exp_le_exp.mpr (by nlinarith only [halo_1, sq_nonneg x])
          have hg2 : g x ^ 2 ≤ Ebd ^ 2 * (1 + x) ^ 4 := by
            have h1 := hgb x hx0.le
            have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
            rw [sq_abs, mul_pow, ← pow_mul] at h2; exact h2
          calc gw a_lo x * g x ^ 2 ≤ gw 1 x * (Ebd ^ 2 * (1 + x) ^ 4) :=
                mul_le_mul hgw hg2 (sq_nonneg _) (Real.exp_pos _).le
            _ = Ebd ^ 2 * ((1 + x) ^ 4 * gw 1 x) := by ring
      exact hdom_ou
    exact ⟨hmk Ru hRu_t (fun x hx => by linarith [hEbd x hx, abs_nonneg (Rv x)]),
      hmk Rv hRv_t (fun x hx => by linarith [hEbd x hx, abs_nonneg (Ru x)])⟩
  -- Helper: `MemLp` in `ouMeasure a` implies `IntegrableOn ((Ru^2 + Rv^2) * gw a) (Ioi 0)`
  have hint_of : ∀ {a : ℝ} (ha : 0 < a),
      MemLp (fun x => (Ru x : ℂ)) 2 (ouMeasure a) →
      MemLp (fun x => (Rv x : ℂ)) 2 (ouMeasure a) →
      IntegrableOn (fun x => (Ru x ^ 2 + Rv x ^ 2) * gw a x) (Ioi 0) := by
    intro a ha h1 h2
    have i1 : IntegrableOn (fun x => Ru x ^ 2 * gw a x) (Ioi 0) := by
      have h' : Integrable (fun x => Ru x ^ 2) (ouMeasure a) :=
        ((memLp_two_iff_integrable_sq_norm h1.aestronglyMeasurable).mp h1).congr
          (Eventually.of_forall fun x => by dsimp only; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs])
      exact (integrableOn_ouW_mul ha h').congr_fun
        (fun x _ => by dsimp only; rw [ouW_eq_gw, mul_comm]) measurableSet_Ioi
    have i2 : IntegrableOn (fun x => Rv x ^ 2 * gw a x) (Ioi 0) := by
      have h' : Integrable (fun x => Rv x ^ 2) (ouMeasure a) :=
        ((memLp_two_iff_integrable_sq_norm h2.aestronglyMeasurable).mp h2).congr
          (Eventually.of_forall fun x => by dsimp only; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs])
      exact (integrableOn_ouW_mul ha h').congr_fun
        (fun x _ => by dsimp only; rw [ouW_eq_gw, mul_comm]) measurableSet_Ioi
    exact (i1.add i2).congr_fun (fun x _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi
  -- Pointwise Gaussian-weight transfer: `x2Norm a_min Ru Rv ≤ (exp 1 + √M4) * (Xbd + Ebd)`
  have hx2_min : x2Norm a_min Ru Rv ≤ (Real.exp 1 + √M4) * (Xbd + Ebd) := by
    have hRu_min : MemLp (fun x => (Ru x : ℂ)) 2 (ouMeasure a_min) :=
      memLp_ouMeasure_mono (by dsimp only [a_lo]; linarith) hmem_lo.1
    have hRv_min : MemLp (fun x => (Rv x : ℂ)) 2 (ouMeasure a_min) :=
      memLp_ouMeasure_mono (by dsimp only [a_lo]; linarith) hmem_lo.2
    have hI_min := hint_of hamin_pos hRu_min hRv_min
    have hI_t := hint_of hat0 hRu_t hRv_t
    have hpt : ∀ x ∈ Ioi (0 : ℝ),
        (Ru x ^ 2 + Rv x ^ 2) * gw a_min x ≤
          Real.exp 2 * ((Ru x ^ 2 + Rv x ^ 2) * gw at' x) + Ebd ^ 2 * ((1 + x) ^ 4 * gw 1 x) := by
      intro x hx
      have hx0 : 0 < x := hx
      have hterm1_nn : 0 ≤ Real.exp 2 * ((Ru x ^ 2 + Rv x ^ 2) * gw at' x) := by
        unfold gw; positivity
      have hterm2_nn : 0 ≤ Ebd ^ 2 * ((1 + x) ^ 4 * gw 1 x) := by
        unfold gw; positivity
      rcases le_total x 2 with hx2 | hx2
      · have hgw : gw a_min x ≤ Real.exp 2 * gw at' x := by
          unfold gw
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hdiff : at' - a_min ≤ 1 := by
            have : as - at' ≥ -1 := (abs_le.mp hnear).2 |> fun h => by linarith
            dsimp only [a_min]
            rcases min_cases as at' with ⟨hm, _⟩ | ⟨hm, _⟩
            · rw [hm]; linarith [(abs_le.mp hnear).2]
            · rw [hm]; linarith
          have hx2_le : x ^ 2 ≤ 4 := by nlinarith only [hx0, hx2]
          have hdiff0 : 0 ≤ at' - a_min := sub_nonneg.mpr (min_le_right as at')
          nlinarith only [hdiff, hdiff0, hx2_le]
        have h1 : (Ru x ^ 2 + Rv x ^ 2) * gw a_min x ≤ Real.exp 2 * ((Ru x ^ 2 + Rv x ^ 2) * gw at' x) := by
          calc _ ≤ (Ru x ^ 2 + Rv x ^ 2) * (Real.exp 2 * gw at' x) :=
                mul_le_mul_of_nonneg_left hgw (by positivity)
            _ = _ := by ring
        linarith only [h1, hterm2_nn]
      · have hgw : gw a_min x ≤ gw 1 x := by
          unfold gw; apply Real.exp_le_exp.mpr; nlinarith only [hamin_50, sq_nonneg x]
        have hsq : Ru x ^ 2 + Rv x ^ 2 ≤ Ebd ^ 2 * (1 + x) ^ 4 := by
          have h1 := hEbd x hx0.le
          have h2 : Ru x ^ 2 + Rv x ^ 2 ≤ (|Ru x| + |Rv x|) ^ 2 := by
            rw [add_sq, sq_abs, sq_abs]; nlinarith [abs_nonneg (Ru x), abs_nonneg (Rv x)]
          have h3 := pow_le_pow_left₀ (by positivity) h1 2
          rw [mul_pow, ← pow_mul] at h3
          exact h2.trans h3
        have h2 : (Ru x ^ 2 + Rv x ^ 2) * gw a_min x ≤ Ebd ^ 2 * ((1 + x) ^ 4 * gw 1 x) := by
          calc _ ≤ (Ebd ^ 2 * (1 + x) ^ 4) * gw 1 x :=
                mul_le_mul hsq hgw (Real.exp_pos _).le (by positivity)
            _ = _ := by ring
        linarith only [h2, hterm1_nn]
    have hint_le : ∫ x in Ioi (0 : ℝ), (Ru x ^ 2 + Rv x ^ 2) * gw a_min x ≤
        Real.exp 2 * (∫ x in Ioi (0 : ℝ), (Ru x ^ 2 + Rv x ^ 2) * gw at' x) + Ebd ^ 2 * M4 := by
      have h1 := setIntegral_mono_on hI_min ((hI_t.const_mul (Real.exp 2)).add (hI4.const_mul (Ebd ^ 2)))
        measurableSet_Ioi hpt
      have h2 : ∫ x in Ioi (0 : ℝ), (Real.exp 2 * ((Ru x ^ 2 + Rv x ^ 2) * gw at' x) +
            Ebd ^ 2 * ((1 + x) ^ 4 * gw 1 x)) =
          Real.exp 2 * (∫ x in Ioi (0 : ℝ), (Ru x ^ 2 + Rv x ^ 2) * gw at' x) + Ebd ^ 2 * M4 := by
        rw [integral_add (hI_t.const_mul _) (hI4.const_mul _), integral_const_mul, integral_const_mul]
      exact h1.trans_eq h2
    have hXt_sq : ∫ x in Ioi (0 : ℝ), (Ru x ^ 2 + Rv x ^ 2) * gw at' x ≤ Xbd ^ 2 := by
      have hnn : 0 ≤ ∫ x in Ioi (0 : ℝ), (Ru x ^ 2 + Rv x ^ 2) * gw at' x :=
        setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (by positivity) (Real.exp_pos _).le
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hXbd 2
      rwa [Real.sq_sqrt hnn] at h1
    have he2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
    have hsq_tot : ∫ x in Ioi (0 : ℝ), (Ru x ^ 2 + Rv x ^ 2) * gw a_min x ≤
        ((Real.exp 1 + √M4) * (Xbd + Ebd)) ^ 2 := by
      have h1 : Real.exp 2 * (∫ x in Ioi (0 : ℝ), (Ru x ^ 2 + Rv x ^ 2) * gw at' x) + Ebd ^ 2 * M4 ≤
          (Real.exp 1 * Xbd) ^ 2 + (√M4 * Ebd) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hM4_nn, ← he2]
        have := mul_le_mul_of_nonneg_left hXt_sq (Real.exp_pos 2).le
        linarith only [this]
      have h2 : (Real.exp 1 * Xbd) ^ 2 + (√M4 * Ebd) ^ 2 ≤ ((Real.exp 1 + √M4) * (Xbd + Ebd)) ^ 2 := by
        have hp1 : 0 ≤ Real.exp 1 * Xbd := mul_nonneg (Real.exp_pos 1).le hX
        have hp2 : 0 ≤ √M4 * Ebd := mul_nonneg (Real.sqrt_nonneg M4) hE
        have hsum : Real.exp 1 * Xbd + √M4 * Ebd ≤ (Real.exp 1 + √M4) * (Xbd + Ebd) := by
          nlinarith [Real.exp_pos 1, Real.sqrt_nonneg M4, hX, hE]
        calc (Real.exp 1 * Xbd) ^ 2 + (√M4 * Ebd) ^ 2
            ≤ (Real.exp 1 * Xbd + √M4 * Ebd) ^ 2 := by nlinarith only [hp1, hp2]
          _ ≤ ((Real.exp 1 + √M4) * (Xbd + Ebd)) ^ 2 := pow_le_pow_left₀ (by positivity) hsum 2
      exact hint_le.trans (h1.trans h2)
    unfold x2Norm
    exact (Real.sqrt_le_sqrt hsq_tot).trans_eq (Real.sqrt_sq (by positivity))
  -- Polynomial shift bound `N_md.eval (as + 1) ≤ 2 ^ N_md.deg * N_md.eval as` (since `1 ≤ as`)
  have hNmd_shift : N_md.eval (as + 1) ≤ (2 : ℝ) ^ N_md.deg * N_md.eval as := by
    unfold PosPoly.eval
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk_le : k ≤ N_md.deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow : (as + 1) ^ k ≤ (2 : ℝ) ^ N_md.deg * as ^ k := by
      calc (as + 1) ^ k ≤ (2 * as) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
        _ = (2 : ℝ) ^ k * as ^ k := mul_pow 2 as k
        _ ≤ (2 : ℝ) ^ N_md.deg * as ^ k :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk_le) (pow_nonneg (by linarith) k)
    calc N_md.coeff k * (as + 1) ^ k ≤ N_md.coeff k * ((2 : ℝ) ^ N_md.deg * as ^ k) :=
          mul_le_mul_of_nonneg_left hpow (N_md.nonneg k)
      _ = (2 : ℝ) ^ N_md.deg * (N_md.coeff k * as ^ k) := by ring
  -- Apply `mvt_log_beta` to `g(β) = if h : Φ.β₁ ≤ β then (Φ.PF.five β h).psiFn i Ru Rv else 0`
  let g : ℝ → ℝ := fun β => if h : Φ.β₁ ≤ β then (Φ.PF.five β h).psiFn i Ru Rv else 0
  let g' : ℝ → ℝ := fun β => if h : Φ.β₁ ≤ β then
    (deriv (Φ.modes.Ψ i β h) β
      (R10.toLpOU (refA ν β) (fun x => (Ru x : ℂ)), R10.toLpOU (refA ν β) (fun x => (Rv x : ℂ)))).re else 0
  let B : ℝ := N.eval as * (Xbd + Ebd)
  have hB0 : 0 ≤ B := mul_nonneg (N.eval_nonneg (by linarith)) (by linarith)
  have hmvt : |g βt - g βs| ≤ B * |Real.log βt - Real.log βs| :=
    mvt_log_beta (g := g) (g' := g') (β₁ := βs) (β₂ := βt) (M := B) hβs_pos hβt_pos hB0
      (fun β hβ => by
        obtain ⟨hβ0', halo_lt, _, _⟩ := hmid_a β hβ
        have hβ1 : Φ.β₁ ≤ β := hβ1_le.trans hβ0'
        have hβ_hd' : β_hd ≤ β := hβ_hd_le.trans hβ0'
        have hd := hhd β hβ1 hβ_hd' i hi a_lo Ru Rv halo_pos halo_lt hmem_lo.1 hmem_lo.2
        simpa only [g', hβ1, ↓reduceDIte] using hd)
      (fun β hβ => by
        obtain ⟨hβ0', halo_lt, hamin_le, ha_hi⟩ := hmid_a β hβ
        have hβ1 : Φ.β₁ ≤ β := hβ1_le.trans hβ0'
        have hβ_md' : β_md ≤ β := hβ_md_le.trans hβ0'
        let Uβ : H2Space (refA ν β) :=
          (R10.toLpOU (refA ν β) (fun x => (Ru x : ℂ)), R10.toLpOU (refA ν β) (fun x => (Rv x : ℂ)))
        have hg'_eq : g' β = (deriv (Φ.modes.Ψ i β hβ1) β Uβ).re := by simp only [g', hβ1, ↓reduceDIte, Uβ]
        rw [hg'_eq]
        have hψdot_bd : ‖Φ.modes.psiDot i hβ1‖ ≤ N_md.eval (refA ν β) := (hmd β hβ1 hβ_md' i hi).1
        have haβ_pos : 0 < refA ν β := lt_trans halo_pos halo_lt
        have hRu_β : MemLp (fun x => (Ru x : ℂ)) 2 (ouMeasure (refA ν β)) :=
          memLp_ouMeasure_mono halo_lt.le hmem_lo.1
        have hRv_β : MemLp (fun x => (Rv x : ℂ)) 2 (ouMeasure (refA ν β)) :=
          memLp_ouMeasure_mono halo_lt.le hmem_lo.2
        have hx2_mono : x2Norm (refA ν β) Ru Rv ≤ x2Norm a_min Ru Rv := by
          unfold x2Norm
          apply Real.sqrt_le_sqrt
          have hint_β := hint_of haβ_pos hRu_β hRv_β
          have hint_m := hint_of hamin_pos
            (memLp_ouMeasure_mono (by dsimp only [a_lo]; linarith) hmem_lo.1)
            (memLp_ouMeasure_mono (by dsimp only [a_lo]; linarith) hmem_lo.2)
          refine setIntegral_mono_on hint_β hint_m measurableSet_Ioi fun x _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          unfold gw; exact Real.exp_le_exp.mpr (by nlinarith only [hamin_le, sq_nonneg x])
        have hNeval_β : N_md.eval (refA ν β) ≤ N_md.eval (as + 1) :=
          N_md.eval_mono haβ_pos.le ha_hi
        have hNeval_N : N.eval as = C_tr * N_md.eval as := by
          simp only [N, PosPoly.eval_mul, PosPoly.eval_const]
        have hprod_eq : β * (deriv (Φ.modes.Ψ i β hβ1) β Uβ).re = (Φ.modes.psiDot i hβ1 Uβ).re := by
          unfold SmoothModes.psiDot
          change _ = (((β : ℝ) : ℂ) * deriv (Φ.modes.Ψ i β hβ1) β Uβ).re
          rw [Complex.re_ofReal_mul]
        rw [hprod_eq]
        calc |(Φ.modes.psiDot i hβ1 Uβ).re|
            ≤ ‖Φ.modes.psiDot i hβ1 Uβ‖ := Complex.abs_re_le_norm _
          _ ≤ ‖Φ.modes.psiDot i hβ1‖ * ‖Uβ‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ N_md.eval (as + 1) * x2Norm a_min Ru Rv :=
              mul_le_mul (hψdot_bd.trans hNeval_β)
                ((norm_toX2_le_x2Norm haβ_pos hRu_β hRv_β).trans hx2_mono)
                (norm_nonneg _) (N_md.eval_nonneg (by linarith))
          _ ≤ ((2 : ℝ) ^ N_md.deg * N_md.eval as) * ((Real.exp 1 + √M4) * (Xbd + Ebd)) :=
              mul_le_mul hNmd_shift hx2_min (x2Norm_nonneg _ _ _)
                (mul_nonneg (by positivity) (N_md.eval_nonneg (by linarith)))
          _ = ((Real.exp 1 + √M4) * (2 : ℝ) ^ N_md.deg) * N_md.eval as * (Xbd + Ebd) := by ring
          _ ≤ C_tr * N_md.eval as * (Xbd + Ebd) := by
              have hc : (Real.exp 1 + √M4) * (2 : ℝ) ^ N_md.deg ≤ C_tr := by dsimp only [C_tr]; linarith
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hc (N_md.eval_nonneg (by linarith))) (by linarith)
          _ = B := by dsimp only [B]; rw [hNeval_N])
  have hgs : g βs = (Φ.PF.five βs hβs).psiFn i Ru Rv := by simp only [g, hβs, ↓reduceDIte]
  have hgt : g βt = 0 := by simp only [g, hβt, ↓reduceDIte, hzero]
  rw [hgs, hgt, zero_sub, abs_neg] at hmvt
  calc |(Φ.PF.five βs hβs).psiFn i Ru Rv|
      ≤ B * |Real.log βt - Real.log βs| := hmvt
    _ = N.eval as * |Real.log βt - Real.log βs| * (Xbd + Ebd) := by dsimp only [B]; ring

end ThermoBlowup.Dyn.Final.S
