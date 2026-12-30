/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track C (File 3): Static & Initial-Slice Package for C3 (`ClosureInputs_final`)

Provides the static, explicit-cut, and initial-slice building blocks for C3 (`ClosureInputs_final'`):
1. `flatEll_isHotFlattening`: `IsHotFlattening R (flatEll R)` for `R > 0`.
2. `le_at_right_endpoint_Icc`, `le_at_right_endpoint_Ici`: moving-endpoint continuity transfer
   from `Ico s₀ s₁` to `s₁` (avoids needing two-sided `HasDerivAt` at `s₁ = s_ext`).
3. `finalData_frameVarpi_le`, `finalData_alphaEpsStar_le`: `frameVarpi ≤ P^{ω₀/2}` and
   `alphaEpsStar ≤ 8 * N(a₀)` for `Φ : FinalData ν wPin` on `InAlphaRange`.
4. `coldtrajv5_depth_chart_explicit_Kc`: explicit-`Kc` (`max 7 (2 * (J + 1) + 8) ≤ Kc`) version
   of `DynCold.coldtrajv5_depth_chart`, plus `Dyn.ChartCtx` + `ChartGaugeH1'` wrapper via
   `FinC2.extendH`.
5. `hot_fuel_initial_gradient_wide`, `hot_temp_initial_gradient_wide`: explicit-`Kh` versions of
   `HotFuelInitialFamily.hot_fuel_initial_gradient_family` and
   `HotTempInitialFamily.hot_temp_initial_gradient_family`.
6. `init_slice_bounds_of_adm`: derives all initial-slice bounds at `s₀` for `(familyF0, familyT0)`
   with `y.h s₀ = familyH0 Φ.PF β₀ hβ₀ α` from `rc9_admissible_statement' Φ.PF ρ C χ` (Track F):
   Clause (4) (cold/strip/3 S1 hot derivatives), initial `(R1)`/`(R4)`/`(R5)`/`(R6)`/`(R7)`
   comparisons, and global fuel cap `0 ≤ F ≤ Cbd`.
-/
import ThermoBlowup.FinStmt2
import ThermoBlowup.FinC2
import ThermoBlowup.DynPF2
import ThermoBlowup.DynColdDepth
import ThermoBlowup.HotFlatTheorem
import ThermoBlowup.HotFuelInitialWide
import ThermoBlowup.HotTempInitialFamily
import ThermoBlowup.DynHotInitialData

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ThermoBlowup.Dyn.Final.C

open ThermoBlowup
open ThermoBlowup.Dyn
open ThermoBlowup.Dyn.Final

/-! ### 1. Hot flattening & moving-endpoint continuity transfer -/

/-- `flatEll R` (`HotFlatTheorem.lean`) satisfies `Dyn.IsHotFlattening R`. -/
theorem flatEll_isHotFlattening {R : ℝ} (hR : 0 < R) : IsHotFlattening R (flatEll R) := by
  obtain ⟨_, C, _, _, hcd, _, hle, hge, hder, _⟩ :=
    hot_flat_theorem (ρ := 2) (R := R) (Fs := 0) (Cd := 0) (Cw := 0) le_rfl hR le_rfl le_rfl
  exact ⟨hcd, fun X hX => hle X hX.2, fun X hX => hge X hX,
    fun X _ => ⟨(hder X).1, (hder X).2.1⟩, C, fun X _ => (hder X).2.2⟩

/-- Right-endpoint continuity transfer on a moving closed interval `[L t, U t]`: if `f t x ≤ g t x`
holds on `{t ∈ [s₀, s₁), L t ≤ x ≤ U t}`, and `L, U, f, g` are continuous up to `s₁` with
`L s₁ < U s₁`, then `f s₁ x ≤ g s₁ x` for all `x ∈ [L s₁, U s₁]`. -/
lemma le_at_right_endpoint_Icc {s₀ s₁ : ℝ} (hs : s₀ < s₁) {L U : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}
    (hLc : ContinuousOn L (Icc s₀ s₁)) (hUc : ContinuousOn U (Icc s₀ s₁))
    (hLU : ∀ t ∈ Icc s₀ s₁, L t ≤ U t) (hLU1 : L s₁ < U s₁)
    (hfc : ContinuousOn (Function.uncurry f) {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ L p.1 ≤ p.2 ∧ p.2 ≤ U p.1})
    (hgc : ContinuousOn (Function.uncurry g) {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ L p.1 ≤ p.2 ∧ p.2 ≤ U p.1})
    (hle : ∀ t ∈ Ico s₀ s₁, ∀ x ∈ Icc (L t) (U t), f t x ≤ g t x) :
    ∀ x ∈ Icc (L s₁) (U s₁), f s₁ x ≤ g s₁ x := by
  intro x hx
  set θ : ℝ := (x - L s₁) / (U s₁ - L s₁) with hθ_def
  have hden : 0 < U s₁ - L s₁ := sub_pos.mpr hLU1
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hx.1) hden.le
  have hθ1 : θ ≤ 1 := (div_le_one hden).mpr (by linarith only [hx.2])
  let γ : ℝ → ℝ × ℝ := fun t => (t, L t + θ * (U t - L t))
  have hγ_s1 : γ s₁ = (s₁, x) := by
    refine Prod.ext rfl ?_
    dsimp only [γ, hθ_def]
    rw [div_mul_cancel₀ _ hden.ne']
    ring
  have hγ_mem : ∀ t ∈ Icc s₀ s₁, γ t ∈ {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ L p.1 ≤ p.2 ∧ p.2 ≤ U p.1} := by
    intro t ht
    have hdiff : 0 ≤ U t - L t := sub_nonneg.mpr (hLU t ht)
    refine ⟨ht, ?_, ?_⟩
    · dsimp only [γ]; nlinarith only [hθ0, hdiff]
    · dsimp only [γ]; nlinarith only [hθ1, hdiff]
  have hγ_cont : ContinuousOn γ (Icc s₀ s₁) :=
    continuousOn_id.prodMk (hLc.add (continuousOn_const.mul (hUc.sub hLc)))
  have hft : Tendsto (fun t => f t (γ t).2) (𝓝[Ico s₀ s₁] s₁) (𝓝 (f s₁ x)) := by
    have h1 := (hfc.comp hγ_cont hγ_mem s₁ (right_mem_Icc.mpr hs.le)).tendsto.mono_left
      (nhdsWithin_mono s₁ Ico_subset_Icc_self)
    have hval : (Function.uncurry f ∘ γ) s₁ = f s₁ x := by
      show f (γ s₁).1 (γ s₁).2 = f s₁ x; rw [hγ_s1]
    rw [hval] at h1
    exact h1
  have hgt : Tendsto (fun t => g t (γ t).2) (𝓝[Ico s₀ s₁] s₁) (𝓝 (g s₁ x)) := by
    have h1 := (hgc.comp hγ_cont hγ_mem s₁ (right_mem_Icc.mpr hs.le)).tendsto.mono_left
      (nhdsWithin_mono s₁ Ico_subset_Icc_self)
    have hval : (Function.uncurry g ∘ γ) s₁ = g s₁ x := by
      show g (γ s₁).1 (γ s₁).2 = g s₁ x; rw [hγ_s1]
    rw [hval] at h1
    exact h1
  have hne : (𝓝[Ico s₀ s₁] s₁).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hs.ne]
    exact right_mem_Icc.mpr hs.le
  exact le_of_tendsto_of_tendsto hft hgt
    (eventually_nhdsWithin_of_forall fun t ht =>
      hle t ht (γ t).2 ⟨(hγ_mem t (Ico_subset_Icc_self ht)).2.1, (hγ_mem t (Ico_subset_Icc_self ht)).2.2⟩)

/-- Right-endpoint continuity transfer on a moving half-line `[L t, ∞)`. -/
lemma le_at_right_endpoint_Ici {s₀ s₁ : ℝ} (hs : s₀ < s₁) {L : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}
    (hLc : ContinuousOn L (Icc s₀ s₁))
    (hfc : ContinuousOn (Function.uncurry f) {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ L p.1 ≤ p.2})
    (hgc : ContinuousOn (Function.uncurry g) {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ L p.1 ≤ p.2})
    (hle : ∀ t ∈ Ico s₀ s₁, ∀ x ≥ L t, f t x ≤ g t x) :
    ∀ x ≥ L s₁, f s₁ x ≤ g s₁ x := by
  intro x hx
  let γ : ℝ → ℝ × ℝ := fun t => (t, L t + (x - L s₁))
  have hγ_s1 : γ s₁ = (s₁, x) := Prod.ext rfl (by dsimp only [γ]; ring)
  have hγ_mem : ∀ t ∈ Icc s₀ s₁, γ t ∈ {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ L p.1 ≤ p.2} :=
    fun t ht => ⟨ht, by dsimp only [γ]; linarith only [hx]⟩
  have hγ_cont : ContinuousOn γ (Icc s₀ s₁) :=
    continuousOn_id.prodMk (hLc.add continuousOn_const)
  have hft : Tendsto (fun t => f t (γ t).2) (𝓝[Ico s₀ s₁] s₁) (𝓝 (f s₁ x)) := by
    have h1 := (hfc.comp hγ_cont hγ_mem s₁ (right_mem_Icc.mpr hs.le)).tendsto.mono_left
      (nhdsWithin_mono s₁ Ico_subset_Icc_self)
    have hval : (Function.uncurry f ∘ γ) s₁ = f s₁ x := by
      show f (γ s₁).1 (γ s₁).2 = f s₁ x; rw [hγ_s1]
    rw [hval] at h1
    exact h1
  have hgt : Tendsto (fun t => g t (γ t).2) (𝓝[Ico s₀ s₁] s₁) (𝓝 (g s₁ x)) := by
    have h1 := (hgc.comp hγ_cont hγ_mem s₁ (right_mem_Icc.mpr hs.le)).tendsto.mono_left
      (nhdsWithin_mono s₁ Ico_subset_Icc_self)
    have hval : (Function.uncurry g ∘ γ) s₁ = g s₁ x := by
      show g (γ s₁).1 (γ s₁).2 = g s₁ x; rw [hγ_s1]
    rw [hval] at h1
    exact h1
  have hne : (𝓝[Ico s₀ s₁] s₁).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hs.ne]
    exact right_mem_Icc.mpr hs.le
  exact le_of_tendsto_of_tendsto hft hgt
    (eventually_nhdsWithin_of_forall fun t ht =>
      hle t ht (γ t).2 (hγ_mem t (Ico_subset_Icc_self ht)).2)

/-! ### 2. `frameVarpi` and `alphaEpsStar` bounds for `Φ : FinalData ν wPin` -/

/-- For `Φ : FinalData ν wPin` and `ρ ≥ 2`, `frameVarpi (S.eig .frame1) Np ≤ P^{ω₀/2}`
for all sufficiently large `β`. -/
theorem finalData_frameVarpi_le {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    {ρ : ℕ} (hρ : 2 ≤ ρ) (Np : PosPoly) :
    ∃ βstar : ℝ, Φ.β₁ ≤ βstar ∧
      ∀ β (hβ : Φ.β₁ ≤ β), βstar ≤ β →
        frameVarpi ν β ((Φ.PF.five β hβ).eig .frame1) Np ≤ refP ν β ^ (omega0 ρ / 2) := by
  have hν1 : 1 / 2 ≤ ν := Φ.hν1
  have hν2 : ν < 1 := Φ.hν2
  have hν0 : 0 < ν := by linarith only [hν1]
  have hρ2 : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith only [hρ2])
  have hω0 : 0 < omega0 ρ := by unfold omega0; linarith only [hp1]
  have hε : 0 < ν * (omega0 ρ / 4) := by positivity
  obtain ⟨_, _, _, _, β5, _, _, _, _, _, _, _, ht1, _, _⟩ :=
    PF.canonPF'_frozenall_five Φ.hL1 Φ.hL2 Φ.hwPin
  obtain ⟨β_lam, hβ_lam⟩ := Filter.eventually_atTop.mp
    (ht1.eventually (Metric.ball_mem_nhds 1 (by positivity : (0 : ℝ) < ν * (omega0 ρ / 16))))
  obtain ⟨β_cf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨A_mu, hA_mu⟩ := eventually_atTop.mp
    (eventually_poly_le_exp (16 * Real.exp 7 / (ν * (omega0 ρ / 16))) (1 / 2) 3 (by norm_num))
  obtain ⟨A_Np, hA_Np⟩ := eventually_atTop.mp
    (eventually_poly_le_exp (∑ k ∈ Finset.range (Np.deg + 1), Np.coeff k) (1 / 2) Np.deg (by norm_num))
  obtain ⟨β_A, hβ_A⟩ := PF.refA_eventually_ge hν1 hν2.le (max (max A_mu A_Np) 100)
  set β_log : ℝ := Real.exp (2 / (ν * (omega0 ρ / 16)))
  set βstar : ℝ := max (max Φ.β₁ β5) (max (max β_lam β_cf) (max β_A (max β_log 4)))
  refine ⟨βstar, le_trans (le_max_left _ _) (le_max_left _ _), fun β hβ hβs => ?_⟩
  have hβ_lam' : β_lam ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)) |>.trans hβs
  have hβ_cf' : β_cf ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)) |>.trans hβs
  have hβ_A' : β_A ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)) |>.trans hβs
  have hβ_log' : β_log ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) |>.trans hβs
  have hβ4 : 4 ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) |>.trans hβs
  have hCF := hcf β hβ_cf' ν ⟨hν1, hν2.le⟩
  set a := refA ν β
  set P := refP ν β
  have ha_ge : max (max A_mu A_Np) 100 ≤ a := hβ_A β hβ_A'
  have ha1 : 1 ≤ a := by linarith only [le_trans (le_max_right _ _) ha_ge]
  have ha0 : 0 < a := by linarith only [ha1]
  have hPβ : β ≤ P := hCF.hPβ
  have hP1 : 1 < P := by linarith only [hβ4, hPβ]
  have hP0 : 0 < P := by linarith only [hP1]
  have hexp_le : Real.exp (1 / 2 * a) ≤ P := by
    rw [show (1 / 2 : ℝ) * a = a / 2 by ring]; exact hCF.hexpP
  -- `Np.eval a ≤ P`
  have hNp_le_P : Np.eval a ≤ P := by
    have h1 := DynCold.posPoly_eval_le Np ha1
    have h2 : a ^ Np.deg ≤ (a + 1) ^ Np.deg := pow_le_pow_left₀ ha0.le (by linarith only) Np.deg
    have h3 := hA_Np a (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) ha_ge))
    exact (h1.trans (mul_le_mul_of_nonneg_left h2 (DynCold.posPoly_sum_nonneg Np))).trans
      (h3.trans hexp_le)
  -- `refMu ν β / a ≤ ν * (ω₀ / 16)`
  have hmu_div : refMu ν β / a ≤ ν * (omega0 ρ / 16) := by
    have hmuP : refMu ν β * P ≤ 16 * Real.exp 7 * a ^ 3 * β ^ (1 - 1 / ν) := hCF.hmuP
    have hβr : β ^ (1 - 1 / ν) ≤ 1 := by
      refine Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hβ4]) ?_
      have : 1 ≤ 1 / ν := (one_le_div hν0).mpr hν2.le
      linarith only [this]
    have hmu_le : refMu ν β * P ≤ 16 * Real.exp 7 * a ^ 3 :=
      hmuP.trans (by
        have h := mul_le_mul_of_nonneg_left hβr (by positivity : (0 : ℝ) ≤ 16 * Real.exp 7 * a ^ 3)
        simpa only [mul_one] using h)
    have hAmu := hA_mu a (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) ha_ge))
    have h3 : 16 * Real.exp 7 / (ν * (omega0 ρ / 16)) * a ^ 3 ≤ P :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0.le (by linarith only) 3) (by positivity)).trans
        (hAmu.trans hexp_le)
    have h4 : 16 * Real.exp 7 * a ^ 3 ≤ (ν * (omega0 ρ / 16)) * P := by
      have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ ν * (omega0 ρ / 16))
      rwa [← mul_assoc, mul_div_cancel₀ _ (by positivity)] at h5
    have hmu_small : refMu ν β ≤ ν * (omega0 ρ / 16) := by nlinarith only [hmu_le, h4, hP0]
    exact (div_le_self hCF.hmu.le ha1).trans hmu_small
  -- `2 / log P ≤ ν * (ω₀ / 16)`
  have hlogP_pos : 0 < Real.log P := Real.log_pos hP1
  have h2_logP : 2 / Real.log P ≤ ν * (omega0 ρ / 16) := by
    have hle : Real.exp (2 / (ν * (omega0 ρ / 16))) ≤ P := hβ_log'.trans hPβ
    have hl := Real.log_le_log (Real.exp_pos _) hle
    rw [Real.log_exp] at hl
    rw [div_le_iff₀ hlogP_pos]
    have h1 := mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ ν * (omega0 ρ / 16))
    rwa [mul_div_cancel₀ _ (by positivity)] at h1
  -- `frameDelta ≤ ν * (ω₀ / 4)`
  have heig : (Φ.PF.five β hβ).eig .frame1 = Canon.lam1 canonK canonK' ν β := by
    rw [Φ.eig_eq β hβ .frame1]; rfl
  have hball := hβ_lam β hβ_lam'
  rw [Real.dist_eq, abs_lt] at hball
  have hfd_le : frameDelta ν β ((Φ.PF.five β hβ).eig .frame1) ≤ ν * (omega0 ρ / 4) := by
    unfold frameDelta
    rw [heig]
    have hsub : 1 - (Canon.lam1 canonK canonK' ν β - refMu ν β) / a =
        (1 - Canon.lam1 canonK canonK' ν β / a) + refMu ν β / a := by
      field_simp [ha0.ne']; ring
    rw [hsub]
    have hmax : max 0 ((1 - Canon.lam1 canonK canonK' ν β / a) + refMu ν β / a) ≤
        ν * (omega0 ρ / 16) + ν * (omega0 ρ / 16) :=
      max_le (by positivity) (by linarith only [hball.1, hmu_div])
    have h2_logP' : 2 / Real.log (refP ν β) ≤ ν * (omega0 ρ / 16) := h2_logP
    linarith only [hmax, h2_logP', hε]
  have hfd_nn : 0 ≤ frameDelta ν β ((Φ.PF.five β hβ).eig .frame1) := by
    unfold frameDelta
    exact add_nonneg (le_max_left _ _) (div_nonneg (by norm_num) hlogP_pos.le)
  have hexp_bound : ν⁻¹ * frameDelta ν β ((Φ.PF.five β hβ).eig .frame1) ≤ omega0 ρ / 4 := by
    have h1 := mul_le_mul_of_nonneg_left hfd_le (inv_nonneg.mpr hν0.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hν0.ne', one_mul] at h1
  have hNp_pos : 0 < Np.eval a := Np.eval_pos ha0.le
  unfold frameVarpi
  have hbase : Np.eval a * P ≤ P ^ (2 : ℝ) := by
    rw [Real.rpow_two, sq]
    exact mul_le_mul_of_nonneg_right hNp_le_P hP0.le
  calc (Np.eval a * P) ^ (ν⁻¹ * frameDelta ν β ((Φ.PF.five β hβ).eig .frame1))
      ≤ (P ^ (2 : ℝ)) ^ (ν⁻¹ * frameDelta ν β ((Φ.PF.five β hβ).eig .frame1)) :=
        Real.rpow_le_rpow (mul_pos hNp_pos hP0).le hbase (mul_nonneg (inv_nonneg.mpr hν0.le) hfd_nn)
    _ = P ^ (2 * (ν⁻¹ * frameDelta ν β ((Φ.PF.five β hβ).eig .frame1))) := by
        rw [← Real.rpow_mul hP0.le]
    _ ≤ P ^ (omega0 ρ / 2) :=
        Real.rpow_le_rpow_of_exponent_le hP1.le (by linarith only [hexp_bound])

/-- For `Φ : FinalData ν wPin`, on `InAlphaRange` we have `alphaEpsStar ≤ 8 * N(a₀)`
for all sufficiently large `β₀`. -/
theorem finalData_alphaEpsStar_le {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    {ρ : ℕ} (hρ : 2 ≤ ρ) (M₀ Pf Pamp Np N : PosPoly)
    (hPf1 : 1 ≤ Pf.coeff 0) (hPamp1 : 1 ≤ Pamp.coeff 0) :
    ∃ βstar : ℝ, Φ.β₁ ≤ βstar ∧
      ∀ β₀ (hβ₀ : Φ.β₁ ≤ β₀), βstar ≤ β₀ →
        ∀ α : Fin 4 → ℝ, InAlphaRange ρ M₀ Pf Pamp (refA ν β₀) (refP ν β₀) β₀ α →
          let S₀ := Φ.PF.five β₀ hβ₀
          alphaEpsStar ν β₀ ρ M₀ Np N (S₀.eig .frame1) (S₀.pinCoeff .frame1)
            (S₀.pinCoeff .frame2) α ≤ 8 * N.eval (refA ν β₀) := by
  have hρ2 : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith only [hρ2])
  have hω0 : 0 < omega0 ρ := by unfold omega0; linarith only [hp1]
  obtain ⟨βv, hβv_ge, hfv⟩ := finalData_frameVarpi_le Φ hρ Np
  obtain ⟨βcf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  refine ⟨max βv (max βcf 2), le_trans hβv_ge (le_max_left _ _), fun β₀ hβ₀ hβs α hα => ?_⟩
  have hβv' : βv ≤ β₀ := le_trans (le_max_left _ _) hβs
  have hβcf' : βcf ≤ β₀ := le_trans (le_max_left _ _) (le_max_right _ _) |>.trans hβs
  have hβ2 : 2 ≤ β₀ := le_trans (le_max_right _ _) (le_max_right _ _) |>.trans hβs
  have hCF := hcf β₀ hβcf' ν ⟨Φ.hν1, Φ.hν2.le⟩
  set a := refA ν β₀
  set P := refP ν β₀
  set Δ := deltaScale M₀ ρ a β₀
  set S₀ := Φ.PF.five β₀ hβ₀
  have ha50 : 50000 ≤ a := hCF.ha
  have hPβ : β₀ ≤ P := hCF.hPβ
  have ha0 : 0 < a := by linarith only [ha50]
  have hP1 : 1 ≤ P := by linarith only [hβ2, hPβ]
  have hP0 : 0 < P := by linarith only [hP1]
  have hΔ0 : 0 < Δ := mul_pos (M₀.eval_pos ha0.le) (Real.rpow_pos_of_pos (by linarith only [hβ2]) _)
  have hN0 : 0 ≤ N.eval a := N.eval_nonneg ha0.le
  have hc1 : |S₀.pinCoeff .frame1| = 1 := by
    have h : S₀.pinCoeff .frame1 = 1 := S₀.hnorm_frame1
    rw [h, abs_one]
  have hc2 : |S₀.pinCoeff .frame2| = 1 := by
    have h : S₀.pinCoeff .frame2 = 1 := S₀.hnorm_frame2
    rw [h, abs_one]
  have hϖ := hfv β₀ hβ₀ hβv'
  have hPω1 : P ^ (-omega0 ρ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith only [hω0])
  have hPω2 : P ^ (-omega0 ρ) * P ^ (omega0 ρ / 2) ≤ 1 := by
    rw [← Real.rpow_add hP0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith only [hω0])
  have hPf_le : Pf.recip a ≤ 1 := Pf.recip_le_one hPf1 ha0.le
  have hPamp_le : Pamp.recip a ≤ 1 := Pamp.recip_le_one hPamp1 ha0.le
  obtain ⟨hα0, hα1, hα2, hα3⟩ := hα
  unfold deltaFlat at hα0 hα1
  have t0 : |α 0| * colScale ν β₀ Np N (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .frame1 ≤
      2 * N.eval a * Δ := by
    unfold colScale; dsimp only; rw [hc1, mul_one]
    have hϖ0 : 0 ≤ frameVarpi ν β₀ (S₀.eig .frame1) Np := by
      unfold frameVarpi
      exact Real.rpow_nonneg (mul_nonneg (Np.eval_nonneg ha0.le) hP0.le) _
    calc |α 0| * (N.eval a * frameVarpi ν β₀ (S₀.eig .frame1) Np)
        ≤ (2 * (Δ * P ^ (-omega0 ρ))) * (N.eval a * P ^ (omega0 ρ / 2)) :=
          mul_le_mul hα0 (mul_le_mul_of_nonneg_left hϖ hN0) (mul_nonneg hN0 hϖ0) (by positivity)
      _ = 2 * N.eval a * Δ * (P ^ (-omega0 ρ) * P ^ (omega0 ρ / 2)) := by ring
      _ ≤ 2 * N.eval a * Δ * 1 := mul_le_mul_of_nonneg_left hPω2 (by positivity)
      _ = 2 * N.eval a * Δ := mul_one _
  have t1 : |α 1| * colScale ν β₀ Np N (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .frame2 ≤
      2 * N.eval a * Δ := by
    unfold colScale; dsimp only; rw [hc2, mul_one]
    calc |α 1| * N.eval a
        ≤ (2 * (Δ * P ^ (-omega0 ρ))) * N.eval a := mul_le_mul_of_nonneg_right hα1 hN0
      _ = 2 * N.eval a * Δ * P ^ (-omega0 ρ) := by ring
      _ ≤ 2 * N.eval a * Δ * 1 := mul_le_mul_of_nonneg_left hPω1 (by positivity)
      _ = 2 * N.eval a * Δ := mul_one _
  have t2 : |α 2| * colScale ν β₀ Np N (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .fast ≤
      2 * N.eval a * Δ := by
    unfold colScale; dsimp only
    have hα2' : |α 2| ≤ 2 * Δ / P :=
      hα2.trans (div_le_div_of_nonneg_right
        (by nlinarith only [hPf_le, hΔ0]) hP0.le)
    calc |α 2| * (N.eval a * P)
        ≤ (2 * Δ / P) * (N.eval a * P) := mul_le_mul_of_nonneg_right hα2' (mul_nonneg hN0 hP0.le)
      _ = 2 * N.eval a * Δ := by field_simp [hP0.ne']
  have t3 : |α 3| * colScale ν β₀ Np N (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .amp ≤
      2 * N.eval a * Δ := by
    unfold colScale; dsimp only
    have hα3' : |α 3| ≤ 2 * P * Δ :=
      hα3.trans (by
        have h : 2 * Pamp.recip a * P ≤ 2 * 1 * P :=
          mul_le_mul_of_nonneg_right (by linarith only [hPamp_le]) hP0.le
        nlinarith only [h, hΔ0])
    calc |α 3| * (N.eval a / P)
        ≤ (2 * P * Δ) * (N.eval a / P) := mul_le_mul_of_nonneg_right hα3' (div_nonneg hN0 hP0.le)
      _ = 2 * N.eval a * Δ := by field_simp [hP0.ne']
  unfold alphaEpsStar; dsimp only
  have hsum : |α 0| * colScale ν β₀ Np N (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .frame1 +
      |α 1| * colScale ν β₀ Np N (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .frame2 +
      |α 2| * colScale ν β₀ Np N (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .fast +
      |α 3| * colScale ν β₀ Np N (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) .amp ≤
      8 * N.eval a * Δ := by linarith only [t0, t1, t2, t3]
  calc Δ⁻¹ * _ ≤ Δ⁻¹ * (8 * N.eval a * Δ) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hΔ0.le)
    _ = 8 * N.eval a := by field_simp [hΔ0.ne']

/-! ### 3. Explicit-`Kc` version of `coldtrajv5:depth` (`(R1)`) -/

private lemma cold_depth_lipschitz_helper {K K' : ℝ → ℝ → ℝ} {ρ : ℕ} (hρ0 : 1 ≤ ρ)
    (hρ : 2 ≤ ρ) {ν L Km Kp Cf Kc Cβ : ℝ} (hL0 : 0 ≤ L) (hL2 : L ≤ 2)
    (hKm : 0 < Km) (hKmp : Km ≤ Kp) (hCf : 0 ≤ Cf) (hKc7 : 7 ≤ Kc)
    {s₀ s₁ : ℝ} {β Kf h b c e : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hpt : ∀ s ∈ Icc s₀ s₁, ColdFacts K K' ν Kc (β s) ∧ 0 < β s ∧
      1 ≤ famA K K' ν (β s) ∧ 0 < Pstar (famA K K' ν (β s)) ∧
      0 < β s ^ (1 - pExp ρ))
    (hβle : ∀ s ∈ Icc s₀ s₁, β s ≤ Cβ)
    (hK : ∀ s ∈ Icc s₀ s₁, Km ≤ Kf s ∧ Kf s ≤ Kp)
    (hh1 : ∀ s ∈ Icc s₀ s₁, |h s| ≤ 1)
    (hfu : ∀ s ∈ Icc s₀ s₁, ∀ x, |x| ≤ coldZeta Kc (famA K K' ν (β s)) →
      0 ≤ refF K K' ν (β s) x + u s x ∧ refF K K' ν (β s) x + u s x ≤ Cf * β s)
    (R : ℝ) :
    ∃ Lip : ℝ, ∀ s ∈ Ioo s₀ s₁, ∀ x, -coldZeta Kc (famA K K' ν (β s)) < x →
      x < coldZeta Kc (famA K K' ν (β s)) → ∀ w₁ w₂, |w₁| ≤ R → |w₂| ≤ R →
      |(c s * (-(x * refW' K K' ν (β s) x) - 2) +
          (e s + (1 + 2 * b s) * famMu K K' ν (β s)) *
            (refW K K' ν (β s) x - calW (β s) - 2 * h s) -
          e s * (β s * deriv (fun β' => refW K K' ν β' x) (β s)) +
          L * (exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
            rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s) w₁ -
            refF K K' ν (β s) x))) -
        (c s * (-(x * refW' K K' ν (β s) x) - 2) +
          (e s + (1 + 2 * b s) * famMu K K' ν (β s)) *
            (refW K K' ν (β s) x - calW (β s) - 2 * h s) -
          e s * (β s * deriv (fun β' => refW K K' ν β' x) (β s)) +
          L * (exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
            rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s) w₂ -
            refF K K' ν (β s) x)))| ≤ Lip * |w₁ - w₂| := by
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith only [hρ2])
  have hKp : 0 < Kp := lt_of_lt_of_le hKm hKmp
  set Q : ℝ := ((ρ : ℝ) * Kp) ^ pExp ρ
  have hQ0 : 0 < Q := by positivity
  obtain ⟨LipR, _, hLipR⟩ := rawExp_lipschitz (ρ := ρ) hρ0 (B₁ := 1 / Q) (by positivity)
    (Cβ ^ pExp ρ / ((ρ : ℝ) * Km) ^ pExp ρ) (17 + 6 * Cβ ^ 2) R
  refine ⟨2 * (2 * (6 * Cβ ^ 2) ^ 2) * (Cf * Cβ) * LipR,
    fun s hs x h1 h2 w₁ w₂ hw₁ hw₂ => ?_⟩
  have hsI : s ∈ Icc s₀ s₁ := Ioo_subset_Icc_self hs
  have hx : |x| ≤ coldZeta Kc (famA K K' ν (β s)) := abs_le.mpr ⟨h1.le, h2.le⟩
  obtain ⟨Fs, hβ0, _, hPb0, _⟩ := hpt s hsI
  have hβC := hβle s hsI
  have hβ1 := Fs.hβ
  have hCβ1 : 1 ≤ Cβ := by linarith only [hβ1, hβC]
  have hPbC : Pstar (famA K K' ν (β s)) ≤ 6 * Cβ ^ 2 := by
    have h3 := Fs.hPβa
    have h4 := Fs.halog
    have h5 := Real.log_le_sub_one_of_pos hβ0
    have h6 : famA K K' ν (β s) ≤ 3 * β s := by linarith only [h4, h5]
    have h7 : 2 * β s * famA K K' ν (β s) ≤ 2 * β s * (3 * β s) :=
      mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ 2 * β s)
    have h8 : β s ^ 2 ≤ Cβ ^ 2 := pow_le_pow_left₀ hβ0.le hβC 2
    nlinarith only [h3, h7, h8]
  obtain ⟨hBlo, hBhi⟩ := chartB_bounds hρ hβ0 hKm (hK s hsI).1 (hK s hsI).2
  have hβp1 : 1 ≤ β s ^ pExp ρ := Real.one_le_rpow hβ1.le (by linarith only [hp1])
  have hB1 : 1 / Q ≤ chartB ρ (β s) (Kf s) :=
    (div_le_div_of_nonneg_right hβp1 hQ0.le).trans hBlo
  have hB2 : chartB ρ (β s) (Kf s) ≤ Cβ ^ pExp ρ / ((ρ : ℝ) * Km) ^ pExp ρ :=
    hBhi.trans (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow hβ0.le hβC (by linarith only [hp1])) (by positivity))
  obtain ⟨-, -, -, -, hbar⟩ := cold_barrier_bounds Fs hKc7
  obtain ⟨-, -, -, hdup, -⟩ := hbar x hx
  have hd0 := Fs.hd0 x
  have hyh : |refW K K' ν (β s) x - calW (β s) - 2 * h s| ≤ 17 + 6 * Cβ ^ 2 := by
    obtain ⟨w1, w2⟩ := abs_le.mp Fs.hW
    obtain ⟨g1, g2⟩ := abs_le.mp (hh1 s hsI)
    rw [abs_le]
    constructor <;> linarith only [w1, w2, g1, g2, hd0, hdup, hPbC]
  have hL' := hLipR (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s)
    w₁ w₂ hB1 hB2 hyh hw₁ hw₂
  have hE : exp (refW K K' ν (β s) x) ≤ 2 * (6 * Cβ ^ 2) ^ 2 := by
    have h3 : exp (refW K K' ν (β s) x) ≤ exp (refWmax K K' ν (β s)) :=
      exp_le_exp.mpr (by linarith only [hd0])
    have h4 := Fs.hEmax
    have h5 : Pstar (famA K K' ν (β s)) ^ 2 ≤ (6 * Cβ ^ 2) ^ 2 :=
      pow_le_pow_left₀ hPb0.le hPbC 2
    linarith only [h3, h4, h5]
  obtain ⟨hfu0, hfu1⟩ := hfu s hsI x hx
  have hfuC : refF K K' ν (β s) x + u s x ≤ Cf * Cβ :=
    hfu1.trans (mul_le_mul_of_nonneg_left hβC hCf)
  have e1 : (c s * (-(x * refW' K K' ν (β s) x) - 2) +
      (e s + (1 + 2 * b s) * famMu K K' ν (β s)) *
        (refW K K' ν (β s) x - calW (β s) - 2 * h s) -
      e s * (β s * deriv (fun β' => refW K K' ν β' x) (β s)) +
      L * (exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
        rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s) w₁ -
        refF K K' ν (β s) x))) -
      (c s * (-(x * refW' K K' ν (β s) x) - 2) +
      (e s + (1 + 2 * b s) * famMu K K' ν (β s)) *
        (refW K K' ν (β s) x - calW (β s) - 2 * h s) -
      e s * (β s * deriv (fun β' => refW K K' ν β' x) (β s)) +
      L * (exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
        rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s) w₂ -
        refF K K' ν (β s) x))) =
      L * (exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
        (rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s) w₁ -
          rawExp ρ (chartB ρ (β s) (Kf s))
            (refW K K' ν (β s) x - calW (β s) - 2 * h s) w₂))) := by ring
  rw [e1, abs_mul, abs_mul, abs_mul, abs_of_nonneg hL0, abs_of_pos (exp_pos _), abs_of_nonneg hfu0]
  have hCfCβ : 0 ≤ Cf * Cβ := mul_nonneg hCf (by linarith only [hCβ1])
  calc L * (exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
        |rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s) w₁ -
          rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s) w₂|))
      ≤ 2 * (2 * (6 * Cβ ^ 2) ^ 2 * (Cf * Cβ * (LipR * |w₁ - w₂|))) :=
        mul_le_mul hL2 (mul_le_mul hE (mul_le_mul hfuC hL' (abs_nonneg _) hCfCβ)
          (mul_nonneg hfu0 (abs_nonneg _)) (by positivity))
          (mul_nonneg (exp_pos _).le (mul_nonneg hfu0 (abs_nonneg _))) (by norm_num)
    _ = 2 * (2 * (6 * Cβ ^ 2) ^ 2) * (Cf * Cβ) * LipR * |w₁ - w₂| := by ring

set_option maxHeartbeats 4000000 in
/-- Explicit-`Kc` version of `ColdDepthFamily.coldtrajv5_depth_family` (the proof of
`coldtrajv5_depth_family` fixes `Kc₀ = max 7 (2 * J + 8)`). -/
theorem coldtrajv5_depth_family_explicit_Kc {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {ρ : ℕ} (hρ : 2 ≤ ρ) {ν L : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hνL : ν * L = 1) (hpL : pExp ρ < L) {Km Kp : ℝ} (hKm : 0 < Km) (hKmp : Km ≤ Kp)
    {Cg : ℝ} (hCg : 0 ≤ Cg) (Dg : ℕ) {M₀ : ℝ → ℝ} {aM cM CM : ℝ} (hcM : 0 < cM) (DM : ℕ)
    (hM₀ : ∀ a : ℝ, aM ≤ a → cM ≤ M₀ a ∧ M₀ a ≤ CM * a ^ DM)
    {Cf : ℝ} (hCf : 0 ≤ Cf) {Cbd : ℝ} (hCbd : 0 ≤ Cbd) (Dbd : ℕ)
    {Cin : ℝ} (hCin : 0 ≤ Cin) (Din : ℕ) {J Kc : ℝ} (hJ : 0 < J)
    (hKc : max 7 (2 * J + 8) ≤ Kc) :
    ∃ Cdep : ℝ, 0 ≤ Cdep ∧ ∃ Ddep : ℕ, ∀ δ > 0, ∃ β₀ : ℝ,
      ∀ (s₀ s₁ : ℝ) (β Kf h b c e : ℝ → ℝ) (u v : ℝ → ℝ → ℝ),
      ContinuousOn β (Icc s₀ s₁) → (∀ s ∈ Icc s₀ s₁, β₀ ≤ β s) →
      (∀ s ∈ Ioo s₀ s₁, HasDerivAt β (e s * β s) s) →
      (∀ s ∈ Icc s₀ s₁, Km ≤ Kf s ∧ Kf s ≤ Kp) →
      (∀ s ∈ Icc s₀ s₁, 0 ≤ e s ∧ e s ≤ Cg * famA K K' ν (β s) ^ Dg * β s ^ (-pExp ρ)) →
      (∀ s ∈ Icc s₀ s₁, |b s| + |h s| + |c s| ≤
        Cg * famA K K' ν (β s) ^ Dg * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))) →
      ContinuousOn (Function.uncurry v)
        {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁ ∧ |q.2| ≤ coldZeta Kc (famA K K' ν (β q.1))} →
      (∀ s ∈ Ioo s₀ s₁, ∀ x, |x| < coldZeta Kc (famA K K' ν (β s)) →
        DifferentiableAt ℝ (fun σ => v σ x) s ∧ DifferentiableAt ℝ (v s) x ∧
        DifferentiableAt ℝ (deriv (v s)) x ∧
        deriv (fun σ => v σ x) s =
          deriv (deriv (v s)) x - (famA K K' ν (β s) + c s) * x * deriv (v s) x +
            (e s + (1 + 2 * b s) * famMu K K' ν (β s)) * v s x +
            c s * (-(x * refW' K K' ν (β s) x) - 2) +
            (e s + (1 + 2 * b s) * famMu K K' ν (β s)) *
              (refW K K' ν (β s) x - calW (β s) - 2 * h s) -
            e s * (β s * deriv (fun β' => refW K K' ν β' x) (β s)) +
            L * (exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
              rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s)
                (v s x) - refF K K' ν (β s) x))) →
      (∀ s ∈ Icc s₀ s₁, ∀ x, |x| ≤ coldZeta Kc (famA K K' ν (β s)) →
        0 ≤ refF K K' ν (β s) x + u s x ∧ refF K K' ν (β s) x + u s x ≤ Cf * β s) →
      (∀ s ∈ Icc s₀ s₁,
        |v s (coldZeta Kc (famA K K' ν (β s)))| ≤ Cbd * famA K K' ν (β s) ^ Dbd *
          (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) ∧
        |v s (-coldZeta Kc (famA K K' ν (β s)))| ≤ Cbd * famA K K' ν (β s) ^ Dbd *
          (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))) →
      (∀ x, |x| ≤ coldZeta Kc (famA K K' ν (β s₀)) →
        |v s₀ x| ≤ Cin * famA K K' ν (β s₀) ^ Din *
          (M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ)) *
          (1 + (refWmax K K' ν (β s₀) - refW K K' ν (β s₀) x))) →
      ∀ s ∈ Icc s₀ s₁, ∀ x, |x| ≤ coldZeta Kc (famA K K' ν (β s)) →
        |v s x| ≤ Cdep * famA K K' ν (β s) ^ Ddep *
            (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) *
            (1 + (refWmax K K' ν (β s) - refW K K' ν (β s) x)) ∧
          |exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
              rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s)
                (v s x) - refF K K' ν (β s) x)| ≤ ThermoBlowup.refP K K' ν (β s) ^ (-J) ∧
          |refW K K' ν (β s) x - calW (β s) - 2 * h s + v s x| ≤
            δ * chartB ρ (β s) (Kf s) := by
  have hν0 : 0 < ν := by linarith only [hν1]
  have hL : L = 1 / ν := by field_simp; linarith only [hνL]
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have hL2 : L ≤ 2 := by rw [hL, div_le_iff₀ hν0]; linarith only [hν1]
  obtain ⟨hp1, _⟩ := pExp_nat_bounds hρ
  have hρ0 : 1 ≤ ρ := by omega
  have hρ2 : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hCM : 0 ≤ CM := by
    obtain ⟨h1, h2⟩ := hM₀ (max aM 1) (le_max_left _ _)
    have hpos : 0 < (max aM 1) ^ DM := pow_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) _
    by_contra hneg
    have := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hpos
    linarith only [h1, h2, hcM, this]
  have hKc7 : 7 ≤ Kc := le_trans (le_max_left _ _) hKc
  have hKcJ : 2 * J + 8 ≤ Kc := le_trans (le_max_right _ _) hKc
  set n : ℕ := Dg + DM + Dbd + Din + 1
  set CMm : ℝ := Cbd * CM + Cin * CM * (Kc + 14) + 4 * Cg * CM + 1208 * Cg + 5
  have hp_a := mul_nonneg hCbd hCM
  have hp_b := mul_nonneg (mul_nonneg hCin hCM) (by linarith only [hKc7] : (0 : ℝ) ≤ Kc + 14)
  have hp_c := mul_nonneg hCg hCM
  have hCMm1 : 1 ≤ CMm := by dsimp only [CMm]; linarith only [hp_a, hp_b, hp_c, hCg]
  have hCMm0 : 0 ≤ CMm := by linarith only [hCMm1]
  have hCMmF : 2 * (2 * Cg * CM + 604 * Cg + 2) ≤ CMm := by dsimp only [CMm]; linarith only [hp_a, hp_b]
  have hCMmB : Cbd * CM ≤ CMm := by dsimp only [CMm]; linarith only [hp_b, hp_c, hCg]
  have hCMmI : Cin * CM * (Kc + 14) ≤ CMm := by dsimp only [CMm]; linarith only [hp_a, hp_c, hCg]
  have hnF : Dg + DM + 1 ≤ n := by omega
  have hnB : Dbd + DM ≤ n := by omega
  have hnI : Din + DM + 1 ≤ n := by omega
  refine ⟨40 * CMm / cM, by positivity, n, fun δ hδ => ?_⟩
  set Kq : ℝ := (ρ : ℝ) * (ρ - 1) * ((1 / 2 : ℝ) ^ ((ρ : ℝ) - 2) + (3 / 2 : ℝ) ^ ((ρ : ℝ) - 2))
  have hKq0 : 0 ≤ Kq := by
    dsimp only [Kq]
    exact mul_nonneg (mul_nonneg (by linarith only [hρ2]) (by linarith only [hρ2])) (by positivity)
  set N3 : ℝ := 12 * n + 4 * pExp ρ + 24 * Kc + 12
  have hN30 : 0 ≤ N3 := by dsimp only [N3]; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith only [this, hp1, hKc7]
  have hN312 : 12 ≤ N3 := by dsimp only [N3]; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith only [this, hp1, hKc7]
  obtain ⟨β₀, hth⟩ := cold_thresholds hF hρ hν1 hν2.le hνL hpL hKm hKmp hKc7 (Cg := Cg)
    (CM := CM) (Cf := Cf) (CMm := CMm) (J := J) (δ := δ) (N3 := N3) (Kq := Kq) Dg DM n hCf hN30
    hKq0 hJ hδ
  refine ⟨max β₀ (exp aM), fun s₀ s₁ β Kf h b c e u v hβc hββ0 hβd hK he hg hvc hpde hfu hbd hinit => ?_⟩
  rcases lt_or_ge s₁ s₀ with hlt | hle
  · intro s hs; exact absurd (hs.1.trans hs.2) (not_le.mpr hlt)
  have hββ : ∀ s ∈ Icc s₀ s₁, β₀ ≤ β s := fun s hs => le_trans (le_max_left _ _) (hββ0 s hs)
  have hMa : ∀ s ∈ Icc s₀ s₁, cM ≤ M₀ (famA K K' ν (β s)) ∧
      M₀ (famA K K' ν (β s)) ≤ CM * famA K K' ν (β s) ^ DM := by
    intro s hs
    obtain ⟨Fs, -⟩ := hth (β s) (hββ s hs)
    have h1 := Real.log_le_log (exp_pos aM) (le_trans (le_max_right _ _) (hββ0 s hs))
    rw [Real.log_exp] at h1
    exact hM₀ _ (h1.trans Fs.hloga)
  have hpt : ∀ s ∈ Icc s₀ s₁, ColdFacts K K' ν Kc (β s) ∧ 0 < β s ∧
      1 ≤ famA K K' ν (β s) ∧ 0 < Pstar (famA K K' ν (β s)) ∧
      0 < β s ^ (1 - pExp ρ) ∧
      Cg * famA K K' ν (β s) ^ Dg * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) ≤
        1 / famA K K' ν (β s) ∧
      (e s + famMu K K' ν (β s)) * Pstar (famA K K' ν (β s)) * N3 ≤ 1 / 2 := by
    intro s hs
    obtain ⟨Fs, S1, S2, S3, -⟩ := hth (β s) (hββ s hs)
    have hβ0 : 0 < β s := by linarith only [Fs.hβ]
    have hPb0 : 0 < Pstar (famA K K' ν (β s)) := by linarith only [Fs.hPb]
    have hD1 : 0 < β s ^ (1 - pExp ρ) := Real.rpow_pos_of_pos hβ0 _
    obtain ⟨_, hM2⟩ := hMa s hs
    obtain ⟨_, he1⟩ := he s hs
    refine ⟨Fs, hβ0, by linarith only [Fs.ha], hPb0, hD1,
      gauge_small (by linarith only [Fs.ha]) hD1.le hCg hM2 S1, ?_⟩
    have hDpβ : β s ^ (-pExp ρ) * β s = β s ^ (1 - pExp ρ) := by
      rw [← Real.rpow_add_one hβ0.ne']; congr 1; ring
    have h1 : e s * Pstar (famA K K' ν (β s)) ≤
        Cg * famA K K' ν (β s) ^ Dg * β s ^ (-pExp ρ) * (2 * β s * famA K K' ν (β s)) :=
      mul_le_mul he1 Fs.hPβa hPb0.le
        (mul_nonneg (mul_nonneg hCg (pow_nonneg (by linarith only [Fs.ha]) Dg)) (Real.rpow_nonneg hβ0.le _))
    have h2 : Cg * famA K K' ν (β s) ^ Dg * β s ^ (-pExp ρ) * (2 * β s * famA K K' ν (β s)) =
        2 * Cg * famA K K' ν (β s) ^ (Dg + 1) * (β s ^ (-pExp ρ) * β s) := by ring
    rw [h2, hDpβ] at h1
    have h3 := mul_le_mul_of_nonneg_right h1 hN30
    linarith only [h3, S2, S3]
  obtain ⟨Cβ, hCβ⟩ := isCompact_Icc.exists_bound_of_continuousOn hβc
  have hβle : ∀ s ∈ Icc s₀ s₁, β s ≤ Cβ := fun s hs =>
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hCβ s hs)
  have hgb : ∀ s ∈ Icc s₀ s₁, |b s| ≤ 1 ∧ |h s| ≤ 1 ∧ |c s| ≤ 1 / famA K K' ν (β s) := by
    intro s hs
    obtain ⟨-, -, ha1, -, -, hg1, -⟩ := hpt s hs
    have hgs := hg s hs
    have hinv : 1 / famA K K' ν (β s) ≤ 1 := by rw [div_le_one (by linarith only [ha1])]; exact ha1
    refine ⟨?_, ?_, ?_⟩ <;> linarith only [hgs, hg1, hinv, abs_nonneg (b s), abs_nonneg (h s), abs_nonneg (c s)]
  have haSc : ContinuousOn (fun s => famA K K' ν (β s)) (Icc s₀ s₁) := fun s hs => by
    obtain ⟨_, hda, -, -⟩ := (hpt s hs).1.hda
    exact hda.continuousAt.comp_continuousWithinAt (hβc s hs)
  have hPSc : ContinuousOn (fun s => Pstar (famA K K' ν (β s))) (Icc s₀ s₁) := fun s hs => by
    obtain ⟨_, hdP, -⟩ := (hpt s hs).1.hdP
    exact ContinuousAt.comp_continuousWithinAt (g := fun b => Pstar (famA K K' ν b))
      hdP.continuousAt (hβc s hs)
  have hαc : ContinuousOn (fun s => famA K K' ν (β s) + 1 / famA K K' ν (β s)) (Icc s₀ s₁) :=
    haSc.add (continuousOn_const.div haSc fun s hs =>
      (by linarith only [(hpt s hs).2.2.1] : (0 : ℝ) < famA K K' ν (β s)).ne')
  have hζc : ContinuousOn (fun s => coldZeta Kc (famA K K' ν (β s))) (Icc s₀ s₁) :=
    continuousOn_const.sub (((continuousOn_const.mul (hPSc.log fun s hs =>
      ((hpt s hs).2.2.2.1).ne')).add continuousOn_const).div hPSc fun s hs => ((hpt s hs).2.2.2.1).ne')
  have hmc : ContinuousOn (fun s => CMm * famA K K' ν (β s) ^ n * β s ^ (1 - pExp ρ)) (Icc s₀ s₁) :=
    (continuousOn_const.mul (haSc.pow n)).mul (hβc.rpow_const fun s hs => Or.inl ((hpt s hs).2.1).ne')
  have hder : ∀ s ∈ Ioo s₀ s₁, ∃ α' ζ' m' : ℝ,
      HasDerivAt (fun σ => famA K K' ν (β σ) + 1 / famA K K' ν (β σ)) α' s ∧
      HasDerivAt (fun σ => coldZeta Kc (famA K K' ν (β σ))) ζ' s ∧
      HasDerivAt (fun σ => CMm * famA K K' ν (β σ) ^ n * β σ ^ (1 - pExp ρ)) m' s ∧
      |α'| ≤ 3 * e s ∧
      |ζ'| ≤ 3 * e s * (2 * Kc * famA K K' ν (β s)) / Pstar (famA K K' ν (β s)) ∧
      |m'| ≤ (3 * n + pExp ρ) * e s * (CMm * famA K K' ν (β s) ^ n * β s ^ (1 - pExp ρ)) :=
    fun s hs => cold_chart_derivs n (hpt s (Ioo_subset_Icc_self hs)).1 (hβd s hs)
      (he s (Ioo_subset_Icc_self hs)).1 hKc7 hCMm0 hp1.le
  have hcmp := depth_comparison (s₀ := s₀) (s₁ := s₁) (Ab := 3 * Cβ + 1) (Eb := 3)
    (α := fun s => famA K K' ν (β s) + 1 / famA K K' ν (β s))
    (ζ := fun s => coldZeta Kc (famA K K' ν (β s)))
    (m := fun s => CMm * famA K K' ν (β s) ^ n * β s ^ (1 - pExp ρ))
    (aeff := fun s => famA K K' ν (β s) + c s)
    (ε := fun s => e s + (1 + 2 * b s) * famMu K K' ν (β s))
    (α' := fun s => deriv (fun σ => famA K K' ν (β σ) + 1 / famA K K' ν (β σ)) s)
    (ζ' := fun s => deriv (fun σ => coldZeta Kc (famA K K' ν (β σ))) s)
    (m' := fun s => deriv (fun σ => CMm * famA K K' ν (β σ) ^ n * β σ ^ (1 - pExp ρ)) s)
    (v := v)
    (Φ := fun s x w => c s * (-(x * refW' K K' ν (β s) x) - 2) +
      (e s + (1 + 2 * b s) * famMu K K' ν (β s)) * (refW K K' ν (β s) x - calW (β s) - 2 * h s) -
      e s * (β s * deriv (fun β' => refW K K' ν β' x) (β s)) +
      L * (exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
        rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s) w -
        refF K K' ν (β s) x)))
    hαc hζc hmc
    (fun s hs => (hder s hs).choose_spec.choose_spec.choose_spec.1.differentiableAt.hasDerivAt)
    (fun s hs => (hder s hs).choose_spec.choose_spec.choose_spec.2.1.differentiableAt.hasDerivAt)
    (fun s hs => (hder s hs).choose_spec.choose_spec.choose_spec.2.2.1.differentiableAt.hasDerivAt)
    (fun s hs => by linarith only [(hpt s hs).1.hζ0])
    (fun s hs => (hpt s hs).1.hζ1.le)
    (fun s hs => by
      obtain ⟨-, _, ha1, -, hD1, -, -⟩ := hpt s hs
      exact mul_nonneg (mul_nonneg hCMm0 (pow_nonneg (by linarith only [ha1]) n)) hD1.le)
    (fun s hs => by
      have := (hgb s (Ioo_subset_Icc_self hs)).2.2
      linarith only [le_abs_self (c s), this])
    (fun s hs => by
      have hsI := Ioo_subset_Icc_self hs
      obtain ⟨Fs, hβ0, ha1, -, -, -, -⟩ := hpt s hsI
      obtain ⟨-, -, hc1⟩ := hgb s hsI
      have hinv : 1 / famA K K' ν (β s) ≤ 1 := by rw [div_le_one (by linarith only [ha1])]; exact ha1
      have h1 : famA K K' ν (β s) ≤ 3 * Cβ := by
        linarith only [Fs.halog, Real.log_le_sub_one_of_pos hβ0, hβle s hsI]
      obtain ⟨c1, c2⟩ := abs_le.mp hc1
      rw [abs_le]; constructor <;> linarith only [ha1, h1, hinv, c1, c2])
    (fun s hs => by
      have hsI := Ioo_subset_Icc_self hs
      obtain ⟨Fs, _, _, _, -, -, hsc⟩ := hpt s hsI
      obtain ⟨hb1, -, -⟩ := hgb s hsI
      obtain ⟨he0, -⟩ := he s hsI
      have hP1 : 1 ≤ Pstar (famA K K' ν (β s)) := by linarith only [Fs.hPb]
      have h1 : e s + famMu K K' ν (β s) ≤ (e s + famMu K K' ν (β s)) * Pstar (famA K K' ν (β s)) * N3 := by
        have h2 := mul_le_mul_of_nonneg_left (show 1 ≤ Pstar (famA K K' ν (β s)) * N3 by nlinarith only [hP1, hN312])
          (add_nonneg he0 Fs.hmu.le)
        linarith only [h2]
      obtain ⟨b1, b2⟩ := abs_le.mp hb1
      have hbμ1 := mul_le_mul_of_nonneg_right b2 Fs.hmu.le
      have hbμ2 := mul_le_mul_of_nonneg_right b1 Fs.hmu.le
      rw [abs_le]; constructor <;> linarith only [he0, Fs.hmu, h1, hsc, hbμ1, hbμ2])
    (hvc.mono fun q hq => ⟨hq.1, abs_le.mpr ⟨hq.2.1, hq.2.2⟩⟩)
    (fun s hs x h1 h2 => (hpde s hs x (abs_lt.mpr ⟨h1, h2⟩)).1)
    (fun s hs x h1 h2 => (hpde s hs x (abs_lt.mpr ⟨h1, h2⟩)).2.1)
    (fun s hs x h1 h2 => (hpde s hs x (abs_lt.mpr ⟨h1, h2⟩)).2.2.1)
    (fun s hs x h1 h2 => by rw [(hpde s hs x (abs_lt.mpr ⟨h1, h2⟩)).2.2.2]; ring)
    (fun s hs => by
      have hsI := Ioo_subset_Icc_self hs
      obtain ⟨Fs, _, ha1, _, hD1, -, hsc⟩ := hpt s hsI
      obtain ⟨α', ζ', m', h1, h2, h3, b1, b2, b3⟩ := hder s hs
      obtain ⟨hG0, hG0P, hφ0, hφP, -⟩ := cold_barrier_bounds Fs hKc7
      obtain ⟨hb1, -, -⟩ := hgb s hsI
      obtain ⟨he0, -⟩ := he s hsI
      rw [h1.deriv, h2.deriv, h3.deriv]
      have hε : |e s + (1 + 2 * b s) * famMu K K' ν (β s)| ≤ e s + 3 * famMu K K' ν (β s) := by
        obtain ⟨c1, c2⟩ := abs_le.mp hb1
        have h1' := mul_le_mul_of_nonneg_right c2 Fs.hmu.le
        have h2' := mul_le_mul_of_nonneg_right c1 Fs.hmu.le
        rw [abs_le]; constructor <;> linarith only [he0, Fs.hmu, h1', h2']
      have hm0 : 0 ≤ CMm * famA K K' ν (β s) ^ n * β s ^ (1 - pExp ρ) :=
        mul_nonneg (mul_nonneg hCMm0 (pow_nonneg (by linarith only [ha1]) n)) hD1.le
      exact cold_small_arith hm0 he0 Fs.hmu.le ha1 (a_le_Pstar Fs.ha) (by linarith only [hKc7])
        (by linarith only [hp1]) hG0 hG0P hφ0 hφP b1 b2 b3 hε rfl hsc)
    (fun s hs x h1 h2 => by
      have hsI := Ioo_subset_Icc_self hs
      have hx : |x| ≤ coldZeta Kc (famA K K' ν (β s)) := abs_le.mpr ⟨h1.le, h2.le⟩
      obtain ⟨Fs, S1, _, _, S4, S5, S6, _, S7⟩ := hth (β s) (hββ s hsI)
      obtain ⟨hB0, S7a, S7b, _⟩ := S7 (Kf s) (hK s hsI).1 (hK s hsI).2
      obtain ⟨-, _, ha1, _, hD1, -, -⟩ := hpt s hsI
      obtain ⟨-, -, -, -, hbar⟩ := cold_barrier_bounds Fs hKc7
      obtain ⟨-, -, -, -, hG0⟩ := hbar x hx
      have hZ0 : 0 ≤ depthZ (fun s => CMm * famA K K' ν (β s) ^ n * β s ^ (1 - pExp ρ))
          (fun s => famA K K' ν (β s) + 1 / famA K K' ν (β s))
          (fun s => coldZeta Kc (famA K K' ν (β s))) s x :=
        mul_nonneg (mul_nonneg (mul_nonneg hCMm0 (pow_nonneg (by linarith only [ha1]) n)) hD1.le)
          (by linarith only [hG0])
      have hp := (cold_depth_forcing hρ hν1 hνL hKc7 hKcJ hCg hCM hCf
        (by linarith only [(hMa s hsI).1, hcM]) (hMa s hsI).2 hnF hCMmF rfl Fs S1 S4 S5 S6 hB0 S7a S7b
        hx (hg s hsI) (he s hsI).1 (he s hsI).2 (hfu s hsI x hx).1 (hfu s hsI x hx).2
        (w := depthZ (fun s => CMm * famA K K' ν (β s) ^ n * β s ^ (1 - pExp ρ))
          (fun s => famA K K' ν (β s) + 1 / famA K K' ν (β s))
          (fun s => coldZeta Kc (famA K K' ν (β s))) s x)
        (by rw [abs_of_nonneg hZ0]; rfl)).1
      have hm := (cold_depth_forcing hρ hν1 hνL hKc7 hKcJ hCg hCM hCf
        (by linarith only [(hMa s hsI).1, hcM]) (hMa s hsI).2 hnF hCMmF rfl Fs S1 S4 S5 S6 hB0 S7a S7b
        hx (hg s hsI) (he s hsI).1 (he s hsI).2 (hfu s hsI x hx).1 (hfu s hsI x hx).2
        (w := -depthZ (fun s => CMm * famA K K' ν (β s) ^ n * β s ^ (1 - pExp ρ))
          (fun s => famA K K' ν (β s) + 1 / famA K K' ν (β s))
          (fun s => coldZeta Kc (famA K K' ν (β s))) s x)
        (by rw [abs_neg, abs_of_nonneg hZ0]; rfl)).1
      exact ⟨(le_abs_self _).trans hp, (neg_le_abs _).trans hm⟩)
    (fun R => cold_depth_lipschitz_helper hρ0 hρ hL0 hL2 hKm hKmp hCf hKc7
      (fun s hs => let p := hpt s hs; ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1⟩)
      hβle hK (fun s hs => (hgb s hs).2.1) hfu R)
    (fun x h1 h2 => by
      have hs0 : s₀ ∈ Icc s₀ s₁ := ⟨le_rfl, hle⟩
      have hx : |x| ≤ coldZeta Kc (famA K K' ν (β s₀)) := abs_le.mpr ⟨h1, h2⟩
      obtain ⟨Fs, _, ha1, _, hD1, -, -⟩ := hpt s₀ hs0
      obtain ⟨-, -, -, -, hbar⟩ := cold_barrier_bounds Fs hKc7
      obtain ⟨-, hdG, -, -, hG0⟩ := hbar x hx
      obtain ⟨_, hM2⟩ := hMa s₀ hs0
      have hi := hinit x hx
      have hk : famA K K' ν (β s₀) ^ (Din + DM + 1) ≤ famA K K' ν (β s₀) ^ n :=
        pow_le_pow_right₀ ha1 hnI
      set dB := depthBarrier (famA K K' ν (β s₀) + 1 / famA K K' ν (β s₀))
        (coldZeta Kc (famA K K' ν (β s₀))) x
      have t1 := mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM2 hD1.le)
        (mul_nonneg hCin (pow_nonneg (by linarith only [ha1]) Din))) hdG
        (by linarith only [Fs.hd0 x]) (by positivity)
      have t3 : Cin * CM * (Kc + 14) * famA K K' ν (β s₀) ^ (Din + DM + 1) ≤
          CMm * famA K K' ν (β s₀) ^ n :=
        mul_le_mul hCMmI hk (by positivity) hCMm0
      have t4 := mul_le_mul_of_nonneg_right t3 (mul_nonneg hD1.le
        (show 0 ≤ 1 + dB by linarith only [hG0]))
      have t2 : Cin * famA K K' ν (β s₀) ^ Din * (CM * famA K K' ν (β s₀) ^ DM * β s₀ ^ (1 - pExp ρ)) *
          ((Kc + 14) * famA K K' ν (β s₀) * (1 + dB)) =
          Cin * CM * (Kc + 14) * famA K K' ν (β s₀) ^ (Din + DM + 1) *
            (β s₀ ^ (1 - pExp ρ) * (1 + dB)) := by
        rw [pow_add, pow_add, pow_one]; ring
      have t5 : CMm * famA K K' ν (β s₀) ^ n * (β s₀ ^ (1 - pExp ρ) * (1 + dB)) =
          CMm * famA K K' ν (β s₀) ^ n * β s₀ ^ (1 - pExp ρ) * (1 + dB) := by ring
      show |v s₀ x| ≤ CMm * famA K K' ν (β s₀) ^ n * β s₀ ^ (1 - pExp ρ) * (1 + dB)
      linarith only [hi, t1, t2, t4, t5])
    (fun s hs => by
      obtain ⟨_, _, ha1, _, hD1, -, -⟩ := hpt s hs
      obtain ⟨_, hM2⟩ := hMa s hs
      obtain ⟨hb1, hb2⟩ := hbd s hs
      have hk : famA K K' ν (β s) ^ (Dbd + DM) ≤ famA K K' ν (β s) ^ n := pow_le_pow_right₀ ha1 hnB
      have t1 : Cbd * famA K K' ν (β s) ^ Dbd * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) ≤
          CMm * famA K K' ν (β s) ^ n * β s ^ (1 - pExp ρ) := by
        have a1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM2 hD1.le)
          (mul_nonneg hCbd (pow_nonneg (by linarith only [ha1]) Dbd))
        have a3 := mul_le_mul_of_nonneg_right (mul_le_mul hCMmB hk (by positivity) hCMm0) hD1.le
        have a2 : Cbd * famA K K' ν (β s) ^ Dbd * (CM * famA K K' ν (β s) ^ DM * β s ^ (1 - pExp ρ)) =
            Cbd * CM * famA K K' ν (β s) ^ (Dbd + DM) * β s ^ (1 - pExp ρ) := by ring
        linarith only [a1, a2, a3]
      exact ⟨hb1.trans t1, hb2.trans t1⟩)
  intro s hs x hx
  obtain ⟨Fs, S1, _, _, S4, S5, S6, S8, S7⟩ := hth (β s) (hββ s hs)
  obtain ⟨hB0, S7a, S7b, S7c⟩ := S7 (Kf s) (hK s hs).1 (hK s hs).2
  obtain ⟨-, _, ha1, hPb0, hD1, -, -⟩ := hpt s hs
  have hZ := hcmp s hs x (neg_le_of_abs_le hx) (le_of_abs_le hx)
  obtain ⟨-, hreact, hyv, _⟩ := cold_depth_forcing hρ hν1 hνL hKc7 hKcJ hCg hCM hCf
    (by linarith only [(hMa s hs).1, hcM]) (hMa s hs).2 hnF hCMmF rfl Fs S1 S4 S5 S6 hB0 S7a S7b
    hx (hg s hs) (he s hs).1 (he s hs).2 (hfu s hs x hx).1 (hfu s hs x hx).2 hZ
  obtain ⟨-, -, -, -, hbar⟩ := cold_barrier_bounds Fs hKc7
  obtain ⟨hG40, -, -, -, -⟩ := hbar x hx
  obtain ⟨hM1, -⟩ := hMa s hs
  refine ⟨?_, ?_, hyv.trans S7c⟩
  · have h1 := mul_le_mul_of_nonneg_left hG40
      (mul_nonneg (mul_nonneg hCMm0 (pow_nonneg (by linarith only [ha1]) n)) hD1.le)
    have h2 : β s ^ (1 - pExp ρ) ≤ M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ) / cM := by
      rw [le_div_iff₀ hcM]; nlinarith only [hM1, hD1]
    have h3 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h2 (mul_nonneg hCMm0 (pow_nonneg (by linarith only [ha1]) n)))
      (show 0 ≤ 40 * (1 + (refWmax K K' ν (β s) - refW K K' ν (β s) x)) by linarith only [Fs.hd0 x])
    have h4 : CMm * famA K K' ν (β s) ^ n * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ) / cM) *
        (40 * (1 + (refWmax K K' ν (β s) - refW K K' ν (β s) x))) =
        40 * CMm / cM * famA K K' ν (β s) ^ n * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) *
          (1 + (refWmax K K' ν (β s) - refW K K' ν (β s) x)) := by field_simp
    have hZ' : |v s x| ≤ CMm * famA K K' ν (β s) ^ n * β s ^ (1 - pExp ρ) *
        (1 + depthBarrier _ _ x) := hZ
    linarith only [hZ', h1, h3, h4]
  · refine hreact.trans ?_
    obtain ⟨hP1, hP2⟩ := Fs.hP
    have hP0 : 0 < ThermoBlowup.refP K K' ν (β s) := by linarith only [hP1, hPb0]
    have h1 := Real.rpow_le_rpow_of_nonpos hP0 hP2 (by linarith only [hJ] : -J ≤ 0)
    have h2 : (2 * Pstar (famA K K' ν (β s))) ^ (-J) =
        (2 : ℝ) ^ (-J) * Pstar (famA K K' ν (β s)) ^ (-J) := Real.mul_rpow (by norm_num) hPb0.le
    have h3 : Pstar (famA K K' ν (β s)) ^ (-(J + 1)) =
        Pstar (famA K K' ν (β s)) ^ (-J) / Pstar (famA K K' ν (β s)) := by
      rw [show -(J + 1) = -J - 1 by ring, Real.rpow_sub_one hPb0.ne']
    have h4 : (2 : ℝ) ^ (-J) = 1 / (2 : ℝ) ^ J := by rw [Real.rpow_neg (by norm_num), one_div]
    rw [h3]; refine le_trans ?_ h1; rw [h2, h4]
    rw [show 4 * (Cf + 1) * exp 8 * (Pstar (famA K K' ν (β s)) ^ (-J) / Pstar (famA K K' ν (β s))) =
        (4 * (Cf + 1) * exp 8 / Pstar (famA K K' ν (β s))) * Pstar (famA K K' ν (β s)) ^ (-J) by field_simp]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hPb0 _).le
    rw [div_le_div_iff₀ hPb0 (Real.rpow_pos_of_pos (by norm_num) _)]; linarith only [S8]

set_option maxHeartbeats 4000000 in
/-- Explicit-`Kc` (`max 7 (2 * (J + 1) + 8) ≤ Kc`) chart depth theorem (`(R1)`) for `Dyn.ChartCtx`
+ `ChartGaugeH1'` via `FinC2.extendH`. -/
theorem coldtrajv5_depth_chart_explicit_Kc {ν : ℝ} {ρ : ℕ} {Kminus Kplus : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hp : pExp ρ < ν⁻¹)
    (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus)
    (M₀ Ng Nbd Nin : PosPoly) {Cf J Kc : ℝ} (hCf : 0 < Cf) (hJ : 0 < J)
    (hKc : max 7 (2 * (J + 1) + 8) ≤ Kc) :
    ∃ Ndep : PosPoly, ∀ δ > 0, ∃ βstar : ℝ, 1 < βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        βstar ≤ y.β s₀ →
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ChartGaugeH1' ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (cutPoint (-Kc) ((y.state s).P ν)),
          0 ≤ (y.state s).fullFuel ν ρ F x ∧ (y.state s).fullFuel ν ρ F x ≤ Cf * y.β s) →
        (∀ s ∈ Icc s₀ s₁,
          |(y.state s).rawZv ν ρ T (cutPoint (-Kc) ((y.state s).P ν))| ≤
            Nbd.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) →
        (∀ x ∈ Icc 0 (cutPoint (-Kc) ((y.state s₀).P ν)),
          |(y.state s₀).rawZv ν ρ T x| ≤
            Nin.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀) *
              (1 + refDepth ν (y.β s₀) x)) →
        ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (cutPoint (-Kc) ((y.state s).P ν)),
          |(y.state s).rawZv ν ρ T x| ≤
            Ndep.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) *
              (1 + refDepth ν (y.β s) x) ∧
          |rawReactRem ν ρ F T (y.state s) x| ≤ ((y.state s).P ν) ^ (-J) ∧
          |(y.state s).yh ν x + (y.state s).rawZv ν ρ T x| ≤ δ * (y.state s).B ρ := by
  have hν0 : 0 < ν := by linarith only [hν1]
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ2 : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := by linarith only [hρ2]
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith only [hρ2])
  have hKc7 : 7 ≤ Kc := le_trans (le_max_left _ _) hKc
  set Cg := ∑ k ∈ Finset.range (Ng.deg + 1), Ng.coeff k
  set Cbd := ∑ k ∈ Finset.range (Nbd.deg + 1), Nbd.coeff k
  set Cin := ∑ k ∈ Finset.range (Nin.deg + 1), Nin.coeff k
  set CM := ∑ k ∈ Finset.range (M₀.deg + 1), M₀.coeff k
  have hM₀ : ∀ a : ℝ, 1 ≤ a → M₀.coeff 0 ≤ M₀.eval a ∧ M₀.eval a ≤ CM * a ^ M₀.deg :=
    fun a ha => ⟨M₀.eval_ge_const (by linarith only [ha]), DynCold.posPoly_eval_le M₀ ha⟩
  obtain ⟨Cdep, _, Ddep, hdep⟩ := coldtrajv5_depth_family_explicit_Kc canonColdFamily hρ hν1 hν2
    (L := ν⁻¹) (mul_inv_cancel₀ hν0.ne') hp (Km := Kminus / 2) (Kp := Kplus) (by positivity)
    (by linarith only [hKm, hKmp]) (Cg := Cg) (DynCold.posPoly_sum_nonneg Ng) Ng.deg
    (M₀ := M₀.eval) (aM := 1) (cM := M₀.coeff 0) (CM := CM) M₀.pos_zero M₀.deg hM₀
    (Cf := Cf) hCf.le (Cbd := Cbd) (DynCold.posPoly_sum_nonneg Nbd) Nbd.deg
    (Cin := Cin) (DynCold.posPoly_sum_nonneg Nin) Nin.deg (J := J + 1) (by linarith only [hJ]) hKc
  obtain ⟨Ndep, hNdep⟩ := DynCold.exists_posPoly_ge Cdep Ddep
  refine ⟨Ndep, fun δ hδ => ?_⟩
  obtain ⟨β₀, hmain⟩ := hdep δ hδ
  obtain ⟨β₁, hβ₁1, hrawv⟩ := DynCold.raw_v_equation hρ
  obtain ⟨β₂, hfacts⟩ := cold_facts canonColdFamily (Kc := Kc) hKc7
  obtain ⟨βc, hβc1, hcont⟩ := DynCold.rawZv_continuousOn hρ
  set β₃ : ℝ := max (max (Real.exp 1) (8 * (ρ : ℝ) * Kplus)) ((2 : ℝ) ^ (J + 1))
  set βstar : ℝ := max (max β₀ β₁) (max β₂ (max β₃ βc))
  refine ⟨βstar, lt_of_lt_of_le hβ₁1 (le_trans (le_max_right _ _) (le_max_left _ _)),
    fun F₀ T₀ F T τmax y s₀ s₁ hβs₀ hctx hH1 hfuel hbd hin => ?_⟩
  let y' := extendH y s₀ s₁
  have hctx' : DynCold.ChartCtx ν ρ F₀ T₀ τmax F T y' s₀ s₁ := extendH_toDynCold hctx
  have hH1' : ChartGaugeH1 ν ρ Kminus Kplus M₀ Ng y' s₀ s₁ := extendH_chartGaugeH1 hctx hH1
  have hst : ∀ s ∈ Icc s₀ s₁, y'.state s = y.state s := fun _ hs => extendH_state_eq hs
  have hβeq : ∀ s, y'.β s = y.β s := fun _ => rfl
  have hKeq : ∀ s, y'.K s = y.K s := fun _ => rfl
  have hheq : ∀ s ∈ Icc s₀ s₁, y'.h s = y.h s := fun s hs => by
    have := congrArg ChartState.h (hst s hs); exact this
  have hβ₀pos : 0 < y'.β s₀ := by
    rw [hβeq]
    have h1 : 1 < βstar := lt_of_lt_of_le hβ₁1 (le_trans (le_max_right _ _) (le_max_left _ _))
    linarith only [h1, hβs₀]
  have hmono : ∀ s ∈ Icc s₀ s₁, y'.β s₀ ≤ y'.β s :=
    DynCold.beta_mono hctx' hβ₀pos (fun s hs => (hH1' s hs).2.2.1)
  have hβge : ∀ s ∈ Icc s₀ s₁, βstar ≤ y'.β s := fun s hs =>
    (show βstar ≤ y'.β s₀ by rw [hβeq]; exact hβs₀).trans (hmono s hs)
  have hβ0' : ∀ s ∈ Icc s₀ s₁, β₀ ≤ y'.β s := fun s hs =>
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (hβge s hs)
  have hβ1' : ∀ s ∈ Icc s₀ s₁, β₁ ≤ y'.β s := fun s hs =>
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (hβge s hs)
  have hβ2' : ∀ s ∈ Icc s₀ s₁, β₂ ≤ y'.β s := fun s hs =>
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (hβge s hs)
  have hβ3' : ∀ s ∈ Icc s₀ s₁, β₃ ≤ y'.β s := fun s hs =>
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) (hβge s hs)
  have hβc' : ∀ s ∈ Icc s₀ s₁, βc ≤ y'.β s := fun s hs =>
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) (hβge s hs)
  have hCF : ∀ s ∈ Icc s₀ s₁, ColdFacts canonK canonK' ν Kc (y'.β s) :=
    fun s hs => hfacts (y'.β s) (hβ2' s hs) ν hνI
  have ha1 : ∀ s ∈ Icc s₀ s₁, 1 ≤ refA ν (y'.β s) := fun s hs => by
    have : 50000 ≤ refA ν (y'.β s) := (hCF s hs).ha; linarith only [this]
  have hK0 : ∀ s ∈ Icc s₀ s₁, 0 < y'.K s := fun s hs => by linarith only [(hH1' s hs).1, hKm]
  have hBW : ∀ s ∈ Icc s₀ s₁, 2 * calWdot (y'.β s) ≤ pExp ρ * chartB ρ (y'.β s) (y'.K s) := by
    intro s hs
    have he1 : Real.exp 1 ≤ y'.β s := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (hβ3' s hs)
    have h8 : 8 * (ρ : ℝ) * Kplus ≤ y'.β s := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (hβ3' s hs)
    have hlog : 1 ≤ Real.log (y'.β s) := by
      have := Real.log_le_log (Real.exp_pos 1) he1; rwa [Real.log_exp] at this
    have hWd : calWdot (y'.β s) ≤ 4 := by
      unfold calWdot; have : 2 / Real.log (y'.β s) ≤ 2 := by rw [div_le_iff₀ (by linarith only [hlog])]; linarith only [hlog]
      linarith only [this]
    have hx8 : 8 ≤ y'.β s / ((ρ : ℝ) * y'.K s) := by
      rw [le_div_iff₀ (mul_pos hρ0 (hK0 s hs))]
      have := mul_le_mul_of_nonneg_left (hH1' s hs).2.1 hρ0.le; linarith only [h8, this]
    have hB8 : 8 ≤ chartB ρ (y'.β s) (y'.K s) :=
      hx8.trans (Real.self_le_rpow_of_one_le (by linarith only [hx8]) hp1.le)
    nlinarith only [hWd, hB8, hp1]
  have hvcont : ContinuousOn (Function.uncurry fun s x => (y'.state s).rawZv ν ρ T x)
      {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁ ∧ |q.2| ≤ coldZeta Kc (famA canonK canonK' ν (y'.β q.1))} :=
    (hcont ν hνI hctx' hβc' hK0).mono fun q hq => ⟨hq.1, hq.2.trans (hCF q.1 hq.1).hζ1.le⟩
  have hzeta : ∀ s, coldZeta Kc (famA canonK canonK' ν (y'.β s)) = cutPoint (-Kc) ((y'.state s).P ν) :=
    fun s => (DynCold.cutPoint_eq_coldZeta Kc ν (y'.β s)).symm
  have hv_even : ∀ s ∈ Icc s₀ s₁, ∀ x, (y'.state s).rawZv ν ρ T (-x) = (y'.state s).rawZv ν ρ T x := by
    intro s hs x
    show (y'.state s).q * (T (y'.τ s) ((y'.state s).lam ρ * -x) - (y'.state s).Theta ρ) -
        profW ν (y'.β s) (-x) + (y'.state s).Wh = _
    rw [mul_neg, hctx'.even_T _ (hctx'.τ_mem s hs)]
    have : profW ν (y'.β s) (-x) = profW ν (y'.β s) x := by
      show asmW canonK canonK' (y'.β s) ν (mZero canonK canonK' (y'.β s) ν) |(-x)| = _
      rw [abs_neg]; rfl
    rw [this]; rfl
  have hu_even : ∀ s ∈ Icc s₀ s₁, ∀ x, (y'.state s).rawZu ν ρ F (-x) = (y'.state s).rawZu ν ρ F x := by
    intro s hs x
    show (y'.state s).q * ν * F (y'.τ s) ((y'.state s).lam ρ * -x) - Dyn.profF ν (y'.β s) (-x) = _
    rw [mul_neg, hctx'.even_F _ (hctx'.τ_mem s hs)]
    have : Dyn.profF ν (y'.β s) (-x) = Dyn.profF ν (y'.β s) x := by
      show asmF canonK canonK' (y'.β s) ν (mZero canonK canonK' (y'.β s) ν) |(-x)| = _
      rw [abs_neg]; rfl
    rw [this]; rfl
  have hres := hmain s₀ s₁ y'.β y'.K y'.h (fun s => (y'.state s).b) (y'.cVel ν)
    (fun s => (y'.state s).speedE ν ρ) (fun s x => (y'.state s).rawZu ν ρ F x)
    (fun s x => (y'.state s).rawZv ν ρ T x)
    hctx'.cont_β hβ0'
    (fun s hs => by
      have := hctx'.dβ s hs
      rwa [show (y'.state s).phiBeta ν ρ = (y'.state s).speedE ν ρ * y'.β s from mul_comm _ _] at this)
    (fun s hs => ⟨(hH1' s hs).1, (hH1' s hs).2.1⟩)
    (fun s hs => ⟨(hH1' s hs).2.2.1, (hH1' s hs).2.2.2.1.trans
      (mul_le_mul_of_nonneg_right (DynCold.posPoly_eval_le Ng (ha1 s hs))
        (Real.rpow_nonneg (lt_of_lt_of_le hβ₀pos (hmono s hs)).le _))⟩)
    (fun s hs => (hH1' s hs).2.2.2.2.trans
      (mul_le_mul_of_nonneg_right (DynCold.posPoly_eval_le Ng (ha1 s hs))
        (mul_nonneg (M₀.eval_nonneg (show 0 ≤ famA canonK canonK' ν (y'.β s) by
            have h1 : 1 ≤ famA canonK canonK' ν (y'.β s) := ha1 s hs; linarith only [h1]))
          (Real.rpow_nonneg (lt_of_lt_of_le hβ₀pos (hmono s hs)).le _))))
    hvcont
    (fun s hs x hxa => by
      have hsI := Ioo_subset_Icc_self hs
      have hτ0 := DynCold.tau_pos hctx' s ⟨hs.1, hs.2.le⟩
      obtain ⟨vx, vxx, hvx, hvxx, hvs⟩ := hrawv ν hνI hctx' s hs (hβ1' s hsI) (hK0 s hsI) hτ0 (hBW s hsI) x
      have hd1 : deriv ((y'.state s).rawZv ν ρ T) =ᶠ[𝓝 x] vx := hvx.mono fun z hz => hz.deriv
      have hvxx' := hvxx.congr_of_eventuallyEq hd1
      have hvx0 := hvx.self_of_nhds
      refine ⟨hvs.differentiableAt, hvx0.differentiableAt, hvxx'.differentiableAt, ?_⟩
      rw [hvs.deriv, hvxx'.deriv, hvx0.deriv]
      have hA : Real.exp (2 * y'.h s) = 1 + 2 * (y'.state s).b := by
        show Real.exp (2 * y'.h s) = 1 + 2 * ((Real.exp (2 * y'.h s) - 1) / 2); ring
      have heps : (y'.state s).eps ν ρ =
          (y'.state s).speedE ν ρ + (1 + 2 * (y'.state s).b) * famMu canonK canonK' ν (y'.β s) := by
        show (y'.state s).speedE ν ρ + Real.exp (2 * y'.h s) * refMu ν (y'.β s) = _; rw [hA]; rfl
      rw [heps]; simp only [refA])
    (fun s hs x hxa => by
      have h1 := hfuel s hs |x| ⟨abs_nonneg x, by rw [← hst s hs, ← hzeta]; exact hxa⟩
      rw [← hst s hs] at h1
      have hev : (y'.state s).fullFuel ν ρ F |x| = (y'.state s).fullFuel ν ρ F x := by
        rw [← DynCold.fullFuel_eq, ← DynCold.fullFuel_eq]
        rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h]
        · rw [h, hu_even s hs x, show refF canonK canonK' ν (y'.β s) (-x) = refF canonK canonK' ν (y'.β s) x by
            rw [refF_eq_abs, refF_eq_abs, abs_neg]]
      rw [DynCold.fullFuel_eq, ← hev]; exact h1)
    (fun s hs => by
      have h1 := hbd s hs
      rw [← hst s hs, ← hβeq s] at h1
      have h2 := h1.trans (mul_le_mul_of_nonneg_right (DynCold.posPoly_eval_le Nbd (ha1 s hs))
        (mul_nonneg (M₀.eval_nonneg (show 0 ≤ famA canonK canonK' ν (y'.β s) by
            have h1a : 1 ≤ famA canonK canonK' ν (y'.β s) := ha1 s hs; linarith only [h1a]))
          (Real.rpow_nonneg (lt_of_lt_of_le hβ₀pos (hmono s hs)).le _)))
      rw [hzeta s]
      exact ⟨h2, by rw [hv_even s hs]; exact h2⟩)
    (fun x hxa => by
      have hs0 : s₀ ∈ Icc s₀ s₁ := left_mem_Icc.mpr hctx.s₀_lt_s₁.le
      have h1 := hin |x| ⟨abs_nonneg x, by rw [← hst s₀ hs0, ← hzeta]; exact hxa⟩
      rw [← hst s₀ hs0, ← hβeq s₀, DynCold.refDepth_eq] at h1
      have hv_abs : (y'.state s₀).rawZv ν ρ T |x| = (y'.state s₀).rawZv ν ρ T x := by
        rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h]
        · rw [h, hv_even s₀ hs0 x]
      have hw_abs : refW canonK canonK' ν (y'.β s₀) |x| = refW canonK canonK' ν (y'.β s₀) x := by
        rw [refW_eq_abs, refW_eq_abs, abs_abs]
      rw [hv_abs, hw_abs] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (DynCold.posPoly_eval_le Nin (ha1 s₀ hs0))
          (mul_nonneg (M₀.eval_nonneg (show 0 ≤ famA canonK canonK' ν (y'.β s₀) by
              have h1a : 1 ≤ famA canonK canonK' ν (y'.β s₀) := ha1 s₀ hs0; linarith only [h1a]))
            (Real.rpow_nonneg hβ₀pos.le _)))
        (by linarith only [(hCF s₀ hs0).hd0 x])))
  intro s hs x hx
  have hCFs := hCF s hs
  have hxa : |x| ≤ coldZeta Kc (famA canonK canonK' ν (y'.β s)) := by
    rw [abs_of_nonneg hx.1, hzeta s, hst s hs]; exact hx.2
  obtain ⟨h1, h2, h3⟩ := hres s hs x hxa
  have hβpos : 0 < y'.β s := lt_of_lt_of_le hβ₀pos (hmono s hs)
  rw [hst s hs, hβeq s] at h1 h2 h3
  have ha_ge1 : 1 ≤ famA canonK canonK' ν (y.β s) := ha1 s hs
  have hd0x : 0 ≤ refWmax canonK canonK' ν (y.β s) - refW canonK canonK' ν (y.β s) x := hCFs.hd0 x
  refine ⟨?_, ?_, ?_⟩
  · rw [DynCold.refDepth_eq]
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hNdep _ (by linarith only [ha_ge1]))
        (mul_nonneg (M₀.eval_nonneg (by linarith only [ha_ge1])) (Real.rpow_nonneg hβpos.le _)))
      (by linarith only [hd0x]))
  · have hrem : rawReactRem ν ρ F T (y.state s) x =
        Real.exp (refW canonK canonK' ν (y.β s) x) *
          ((refF canonK canonK' ν (y.β s) x + (y.state s).rawZu ν ρ F x) *
            rawExp ρ (chartB ρ (y.β s) (y.K s))
              (refW canonK canonK' ν (y.β s) x - calW (y.β s) - 2 * y.h s)
              ((y.state s).rawZv ν ρ T x) - refF canonK canonK' ν (y.β s) x) := by
      rw [← DynCold.exp_lawQB]
      show Real.exp (profW ν (y.β s) x) * ((Dyn.profF ν (y.β s) x + (y.state s).rawZu ν ρ F x) *
          Real.exp ((y.state s).rawZv ν ρ T x + lawQB ρ (chartB ρ (y.β s) (y.K s))
            (profW ν (y.β s) x - (calW (y.β s) + 2 * y.h s) + (y.state s).rawZv ν ρ T x)) -
          Dyn.profF ν (y.β s) x) = _
      rw [DynCold.profW_eq, DynCold.profF_eq]
      congr 3; congr 2; ring
    rw [hrem, ← hKeq s, ← hheq s hs]
    refine h2.trans ?_
    set Pb := Pstar (famA canonK canonK' ν (y.β s))
    have hPb8 : (10 : ℝ) ^ 8 ≤ Pb := hCFs.hPb
    have hPb0 : 0 < Pb := by linarith only [hPb8]
    have hhalf0 : 0 < Pb / 2 := by positivity
    have hPm : Pb / 2 ≤ ThermoBlowup.refP canonK canonK' ν (y.β s) := hCFs.hP.1
    have hPmax0 : 0 < ThermoBlowup.refP canonK canonK' ν (y.β s) := lt_of_lt_of_le hhalf0 hPm
    have h2J : (2 : ℝ) ^ (J + 1) ≤ Pb :=
      (le_trans (le_max_right _ _) (hβ3' s hs)).trans hCFs.hPβ
    have hstep1 : ThermoBlowup.refP canonK canonK' ν (y.β s) ^ (-(J + 1)) ≤ (Pb / 2) ^ (-(J + 1)) := by
      rw [Real.rpow_neg hPmax0.le, Real.rpow_neg hhalf0.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hhalf0 _) (Real.rpow_le_rpow hhalf0.le hPm (by linarith only [hJ]))
    have hstep2 : (Pb / 2) ^ (-(J + 1)) ≤ Pb ^ (-J) := by
      have hPJ : 0 < Pb ^ J := Real.rpow_pos_of_pos hPb0 _
      rw [Real.rpow_neg hhalf0.le, Real.rpow_neg hPb0.le,
        Real.div_rpow hPb0.le (by norm_num : (0 : ℝ) ≤ 2), inv_div, Real.rpow_add hPb0,
        Real.rpow_one, div_le_iff₀ (mul_pos hPJ hPb0), ← mul_assoc, inv_mul_cancel₀ hPJ.ne', one_mul]
      exact h2J
    exact hstep1.trans hstep2
  · have hyh : (y.state s).yh ν x + (y.state s).rawZv ν ρ T x =
        refW canonK canonK' ν (y.β s) x - calW (y.β s) - 2 * y.h s + (y.state s).rawZv ν ρ T x := by
      show profW ν (y.β s) x - (calW (y.β s) + 2 * y.h s) + _ = _
      rw [DynCold.profW_eq]; ring
    rw [hyh, ← hheq s hs]; exact h3

/-! ### 4. Explicit-`Kh` initial hot derivative bounds for base data -/

/-- Explicit-`Kh` version of `HotFuelInitialFamily.hot_fuel_initial_gradient_family`, taking any
`Kh ≥ 20 * (J + 2 * (ρ / (ρ - 1)) + 4) + 7`. -/
theorem hot_fuel_initial_gradient_wide {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {ρ J Cs Re cδ Cχ Kh : ℝ} (hρ : 2 ≤ ρ) (hJ : 0 ≤ J) (hCs : 0 < Cs) (hRe : 0 < Re)
    (hcδ : 0 < cδ) (hCχ : 0 ≤ Cχ)
    (hKh : 20 * (J + 2 * (ρ / (ρ - 1)) + (0 : ℕ) + 1 + 3) + 7 ≤ Kh)
    {χ χ' : ℝ → ℝ} (hχd : ∀ X, HasDerivAt χ (χ' X) X) (hχ0 : ∀ X, 0 ≤ χ X)
    (hχ1 : ∀ X, χ X ≤ 1) (hχb : ∀ X, |χ' X| ≤ Cχ) :
    ∃ B₁ β₀ N : ℝ, 0 < N ∧ ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ B ≥ B₁, calW β + 2 ≤ B →
      ∀ h ∈ Icc (-1 : ℝ) 1, ∀ δ ≥ cδ * β ^ (1 - ρ / (ρ - 1)),
      ∀ x ∈ Icc (hfiCut K K' Kh β ν) (Re / exp ((calW β + 2 * h - B) / 2)),
        HasDerivAt (fun y => χ (exp ((calW β + 2 * h - B) / 2) * y) *
            asmF K K' β ν (mZero K K' β ν) y)
          (exp ((calW β + 2 * h - B) / 2) * χ' (exp ((calW β + 2 * h - B) / 2) * x) *
              asmF K K' β ν (mZero K K' β ν) x +
            χ (exp ((calW β + 2 * h - B) / 2) * x) * asmF' K K' β ν (mZero K K' β ν) x) x ∧
        |exp ((calW β + 2 * h - B) / 2) * χ' (exp ((calW β + 2 * h - B) / 2) * x) *
              asmF K K' β ν (mZero K K' β ν) x +
            χ (exp ((calW β + 2 * h - B) / 2) * x) * asmF' K K' β ν (mZero K K' β ν) x| ≤
          N * (Pstar (famA K K' ν β) + famA K K' ν β * x) *
            hfiBar K K' ρ B (calW β + 2 * h) Cs J δ Kh β ν x := by
  obtain ⟨B₁, β₁, hI⟩ := hot_fuel_initial_family_wide hF (Cin := 1) (cδ := cδ) 0 hρ hJ hCs hRe
    zero_le_one hcδ hKh
  obtain ⟨βH, hH⟩ := hot_profile_family hF (B := 1) one_pos
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hAf⟩ := asm_facts hF
  refine ⟨B₁, max (max β₁ βH) (max βZ βA), max Cχ 5, lt_of_lt_of_le (by norm_num) (le_max_right _ _),
    fun β hβ ν hν B hB hBW h hh δ hδ x hx => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβ1, hβH⟩, hβZ, hβA⟩ := hβ
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν hν
  have Fa := hAf β hβA ν hν _ hy hy0
  obtain ⟨-, hpt⟩ := hH β hβH ν hν
  obtain ⟨⟨hc1, hcCut⟩, hmain⟩ := hI β hβ1 ν hν
  have hP0 : 0 < Pstar (famA K K' ν β) := Fa.Pb_pos
  have ha1 : (1 : ℝ) ≤ famA K K' ν β := le_trans (by norm_num) Fa.ha
  have hx1 : 1 ≤ x := le_trans hc1 hx.1
  have hx0 : 0 < x := by linarith only [hx1]
  have hP8 : (10 : ℝ) ^ 8 ≤ Pstar (famA K K' ν β) := Fa.hPb
  have hlog0 : 0 ≤ log (Pstar (famA K K' ν β)) := log_nonneg (by linarith only [hP8])
  have hp_pos : 0 < ρ / (ρ - 1) := div_pos (by linarith only [hρ]) (by linarith only [hρ])
  have hxcut : x ≥ aR β (mZero K K' β ν) + 20 * 1 * log (Pstar (mZero K K' β ν).2.2.2.1) /
      Pstar (mZero K K' β ν).2.2.2.1 := by
    have h1 : 20 * 1 * log (Pstar (famA K K' ν β)) / Pstar (famA K K' ν β) ≤
        20 * (J + 2 * (ρ / (ρ - 1)) + (0 : ℕ) + 1 + 3) * log (Pstar (famA K K' ν β)) /
          Pstar (famA K K' ν β) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by push_cast; linarith only [hJ, hp_pos]) hlog0) hP0.le
    exact (add_le_add le_rfl h1).trans (hcCut.trans hx.1)
  obtain ⟨-, hfd, -, -⟩ := hpt x hxcut
  have hf0 : 0 < asmF K K' β ν (mZero K K' β ν) x := Fa.fpos x hx0.le
  have hfF := hmain B hB h hh δ hδ (fun y => asmF K K' β ν (mZero K K' β ν) y)
    (fun y hy => ⟨(Fa.fpos y (by linarith only [hc1, hy.1])).le, by simp⟩) x hx
  set lam := exp ((calW β + 2 * h - B) / 2)
  have hlam0 : 0 ≤ lam := (exp_pos _).le
  have hlam1 : lam ≤ 1 := by rw [exp_le_one_iff]; linarith only [hBW, hh.2]
  have hC : 0 ≤ max Cχ 5 := le_trans hCχ (le_max_left _ _)
  have hfd' : |asmF' K K' β ν (mZero K K' β ν) x| ≤
      max Cχ 5 * Pstar (famA K K' ν β) / x * asmF K K' β ν (mZero K K' β ν) x := by
    have h1 : |asmF' K K' β ν (mZero K K' β ν) x| = |x * asmF' K K' β ν (mZero K K' β ν) x| / x := by
      rw [abs_mul, abs_of_pos hx0]; field_simp
    rw [h1, div_le_iff₀ hx0]
    have h2 : 5 * Pstar (famA K K' ν β) * asmF K K' β ν (mZero K K' β ν) x ≤
        max Cχ 5 * Pstar (famA K K' ν β) * asmF K K' β ν (mZero K K' β ν) x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hP0.le) hf0.le
    have e : max Cχ 5 * Pstar (famA K K' ν β) / x * asmF K K' β ν (mZero K K' β ν) x * x =
        max Cχ 5 * Pstar (famA K K' ν β) * asmF K K' β ν (mZero K K' β ν) x := by field_simp
    rw [e]; exact hfd.trans h2
  refine ⟨cutoff_fuel_deriv (hχd _) (Fa.ode x hx0.le).1, ?_⟩
  exact initial_cutoff_gradient hC (hχ0 _) (hχ1 _) (le_trans (hχb _) (le_max_left _ _)) hfd'
    hf0.le hfF hx1 hlam0 hlam1 ha1 hP0.le

set_option maxHeartbeats 4000000 in
/-- Explicit-`Kh` far-region derivative bound for `baseV0` on `[Ξ, 4 Ξ]` (for any `Kh` — does not
need a fixed existential `Kh` because `x > Ξ ≥ 2` is automatically past `aR + 80 log P / P`). -/
theorem baseV0_deriv_bound_on_Xi {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {ρ R Cχ cδ : ℝ} (hρ : 2 ≤ ρ) (hR : 0 < R) (hCχ : 0 ≤ Cχ) (hcδ : 0 < cδ)
    {χ χ' : ℝ → ℝ} (hχd : ∀ X, HasDerivAt χ (χ' X) X) (hχ0 : ∀ X, 0 ≤ χ X)
    (hχ1 : ∀ X, χ X ≤ 1) (hχR : ∀ X, |X| ≤ R → χ X = 1) (hχb : ∀ X, |χ' X| ≤ Cχ) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ B ≥ β, ∀ h ∈ Icc (-1 : ℝ) 1,
      ∀ δ ≥ cδ * β ^ (1 - ρ / (ρ - 1)), ∀ q > 0,
      let Wh := calW β + 2 * h
      let lam := exp ((Wh - B) / 2)
      let Ξ := R / lam
      (∀ x, 0 < x → x ≤ Ξ → HasDerivAt (baseV0 K K' χ β ν Wh q (ρ * B / q) lam) 0 x) ∧
      (∀ x ∈ Icc Ξ (4 * Ξ),
        ∃ d, HasDerivAt (baseV0 K K' χ β ν Wh q (ρ * B / q) lam) d x ∧
          |d| ≤ δ * (1 + x) ^ (3 / 2 : ℝ)) := by
  obtain ⟨βH, hH⟩ := hot_profile_family hF (B := 1) one_pos
  obtain ⟨βF, hFp⟩ := hot_fuel_profile_family hF (Astar := 1) le_rfl
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hAf⟩ := asm_facts hF
  set C' : ℝ := (R * Cχ * (ρ + 2) + 3) / cδ
  set K₀ : ℝ := 8 * 5040 / R ^ 2
  have hC'0 : 0 ≤ C' := by positivity
  have hK₀0 : 0 < K₀ := by positivity
  refine ⟨max (max (max βH βF) (max βZ βA)) (max (exp 2) (K₀ * (C' + 9) + 100 + 2 * |log R|)),
    fun β hβ ν hν B hB h hh δ hδ q hq => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβH, hβF⟩, hβZ, hβA⟩, hβe, hβK⟩ := hβ
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν hν
  have Fa := hAf β hβA ν hν _ hy hy0
  obtain ⟨-, hpt⟩ := hH β hβH ν hν
  obtain ⟨-, -, hptF⟩ := hFp β hβF ν hν
  have hanc : |2 * log (Pstar (famA K K' ν β)) - calW β - 2 * log 2| ≤ 1 := anchor_scale Fa
  have hP0 : 0 < Pstar (famA K K' ν β) := Fa.Pb_pos
  have hβ0 : 0 < β := lt_of_lt_of_le (exp_pos _) hβe
  have hlogβ : 2 ≤ log β := by rw [← log_exp 2]; exact log_le_log (exp_pos _) hβe
  have hB1 : 1 ≤ B := by have : (1 : ℝ) ≤ exp 2 := one_le_exp (by norm_num); linarith only [this, hβe, hB]
  have hB0 : 0 < B := by linarith only [hB1]
  set Wh := calW β + 2 * h
  have hll : log (log β) ≤ log β := by linarith only [log_le_sub_one_of_pos (by linarith only [hlogβ] : 0 < log β)]
  have hll0 : 0 ≤ log (log β) := log_nonneg (by linarith only [hlogβ])
  have hWh0 : 0 ≤ Wh := by dsimp only [Wh]; unfold calW; linarith only [hlogβ, hll0, hh.1]
  have hWhu : Wh ≤ 4 * log β + 2 := by dsimp only [Wh]; unfold calW; linarith only [hll, hh.2]
  set lam := exp ((Wh - B) / 2)
  have hlam0 : 0 < lam := exp_pos _
  set Ξ := R / lam
  have hΞ0 : 0 < Ξ := div_pos hR hlam0
  have hlamΞ : lam = R / Ξ := by dsimp only [Ξ]; field_simp
  have hΞsq : B ^ 3 / K₀ ≤ Ξ ^ 2 := by
    have e1 : Ξ ^ 2 = R ^ 2 * exp B / exp Wh := by
      dsimp only [Ξ, lam]; rw [div_pow, ← exp_nat_mul]
      rw [show ((2 : ℕ) : ℝ) * ((Wh - B) / 2) = Wh - B by push_cast; ring, exp_sub]; field_simp
    have e2 : exp Wh ≤ exp 2 * β ^ 4 := by
      calc exp Wh ≤ exp (4 * log β + 2) := exp_le_exp.mpr hWhu
        _ = exp 2 * β ^ 4 := by
          rw [exp_add, show 4 * log β = (4 : ℕ) * log β by norm_num, exp_nat_mul, exp_log hβ0]; ring
    have e3 : B ^ 7 / 5040 ≤ exp B := by
      have := Real.pow_div_factorial_le_exp B hB0.le 7; norm_num [Nat.factorial] at this ⊢; linarith only [this]
    have e4 : β ^ 4 ≤ B ^ 4 := pow_le_pow_left₀ hβ0.le hB 4
    have e5 : exp 2 < 8 := by
      have := Real.exp_one_lt_d9
      have h2 : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
      rw [h2]; nlinarith only [this, exp_pos 1]
    rw [e1, div_le_div_iff₀ hK₀0 (exp_pos _)]
    have k1 : B ^ 3 * exp Wh ≤ B ^ 3 * (8 * B ^ 4) :=
      mul_le_mul_of_nonneg_left (e2.trans (mul_le_mul e5.le e4 (by positivity) (by norm_num))) (by positivity)
    have k2 : B ^ 3 * (8 * B ^ 4) ≤ 8 * 5040 * exp B := by
      have := mul_le_mul_of_nonneg_left e3 (by norm_num : (0 : ℝ) ≤ 8 * 5040); nlinarith only [this]
    dsimp only [K₀]; field_simp; nlinarith only [k1, k2]
  have hΞ3 : 3 ≤ Ξ := by
    have h1 : (9 : ℝ) ≤ Ξ ^ 2 := by
      have hB3 : B ≤ B ^ 3 := by nlinarith only [hB1, sq_nonneg (B - 1)]
      have hK9 : 9 * K₀ ≤ B := by
        have : 0 ≤ K₀ * C' := by positivity
        linarith only [hβK, hB, abs_nonneg (log R), this]
      have : 9 ≤ B ^ 3 / K₀ := by rw [le_div_iff₀ hK₀0]; linarith only [hK9, hB3]
      linarith only [this, hΞsq]
    nlinarith only [h1, hΞ0]
  have hqne : q ≠ 0 := hq.ne'
  have hd : ∀ x, 0 < x → HasDerivAt (baseV0 K K' χ β ν Wh q (ρ * B / q) lam)
      (lam * χ' (lam * x) * (ρ * B + (asmW K K' β ν (mZero K K' β ν) x - Wh)) +
        (χ (lam * x) - 1) * asmW' K K' β ν (mZero K K' β ν) x) x := fun x hx => by
    have h := baseV0_hasDerivAt (Θ := ρ * B / q) (Wh := Wh) hqne hlam0 hx (hχd (lam * x))
      (Fa.ode x hx.le).2.2.1
    rwa [mul_div_cancel₀ _ hqne] at h
  have hzero : ∀ x, 0 < x → x ≤ Ξ → HasDerivAt (baseV0 K K' χ β ν Wh q (ρ * B / q) lam) 0 x := by
    intro x hx hxΞ
    have hlx : |lam * x| ≤ R := by
      rw [abs_of_pos (mul_pos hlam0 hx), hlamΞ, div_mul_eq_mul_div, div_le_iff₀ hΞ0]
      exact mul_le_mul_of_nonneg_left hxΞ hR.le
    have h1 := cutoff_deriv_zero (hχd (lam * x)) hχ1 hχR hlx
    have h2 := hχR (lam * x) hlx
    have h := hd x hx
    rw [h1, h2] at h; simpa using h
  refine ⟨hzero, fun x hx => ?_⟩
  have hx3 : 3 ≤ x := le_trans hΞ3 hx.1
  have hx0 : 0 < x := by linarith only [hx3]
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hpow : 1 + x ≤ (1 + x) ^ (3 / 2 : ℝ) := by
    calc 1 + x = (1 + x) ^ (1 : ℝ) := (rpow_one _).symm
      _ ≤ (1 + x) ^ (3 / 2 : ℝ) := rpow_le_rpow_of_exponent_le (by linarith only [hx3]) (by norm_num)
  rcases le_or_gt x Ξ with hxΞ | hxΞ
  · refine ⟨0, hzero x hx0 hxΞ, ?_⟩; rw [abs_zero]; positivity
  refine ⟨_, hd x hx0, ?_⟩
  have h80 : 80 * log (Pstar (famA K K' ν β)) / Pstar (famA K K' ν β) ≤ 1 := by
    rw [div_le_one hP0]; exact DynCold.eighty_log_le Fa.hPb
  have hxcut : aR β (mZero K K' β ν) + 80 * log (Pstar (famA K K' ν β)) / Pstar (famA K K' ν β) ≤ x := by
    linarith only [Fa.hR2, h80, hx3]
  have hxH : x ≥ aR β (mZero K K' β ν) + 20 * 1 * log (Pstar (mZero K K' β ν).2.2.2.1) /
      Pstar (mZero K K' β ν).2.2.2.1 := by
    have hP8 : (10 : ℝ) ^ 8 ≤ Pstar (famA K K' ν β) := Fa.hPb
    have hlog0 : 0 ≤ log (Pstar (famA K K' ν β)) := log_nonneg (by linarith only [hP8])
    have h1 : 20 * 1 * log (Pstar (famA K K' ν β)) / Pstar (famA K K' ν β) ≤
        80 * log (Pstar (famA K K' ν β)) / Pstar (famA K K' ν β) :=
      div_le_div_of_nonneg_right (by linarith only [hlog0]) hP0.le
    exact (add_le_add le_rfl h1).trans hxcut
  obtain ⟨-, -, hxw, -⟩ := hpt x hxH
  obtain ⟨-, -, hwsh, -⟩ := hptF x (by convert hxcut using 2; norm_num)
  have hlx : log x ≤ 3 + |log R| + B / 2 := by
    have h := log_le_log hx0 hx.2
    rw [log_mul (by norm_num) hΞ0.ne', show Ξ = R / lam from rfl, log_div hR.ne' hlam0.ne',
      show lam = exp ((Wh - B) / 2) from rfl, log_exp] at h
    have hl4 : log 4 ≤ 3 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith only [h, hl4, le_abs_self (log R), hWh0]
  have hlx0 : 0 ≤ log x := log_nonneg (by linarith only [hx3])
  have hl2 : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hl20 : 0 ≤ log 2 := log_nonneg (by norm_num)
  have hl50 : log 50 ≤ 49 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 50)]
  have hl500 : 0 ≤ log 50 := log_nonneg (by norm_num)
  have hyb : |ρ * B + (asmW K K' β ν (mZero K K' β ν) x - Wh)| ≤ (ρ + 2) * B := by
    rw [abs_le] at hwsh hanc ⊢
    have hBR : 100 + 2 * |log R| ≤ B := by
      have : 0 ≤ K₀ * (C' + 9) := by positivity
      linarith only [hβK, hB, this]
    dsimp only [Wh]
    have h2B := mul_le_mul_of_nonneg_right hρ hB0.le
    constructor <;> nlinarith only [hwsh.1, hwsh.2, hanc.1, hanc.2, hlx, hlx0, hl2, hl20, hl50, hl500, hBR, h2B, hh.1, hh.2]
  have hw'b : |asmW' K K' β ν (mZero K K' β ν) x| ≤ 3 / Ξ := by
    have h1 : |asmW' K K' β ν (mZero K K' β ν) x| ≤ 3 / x := by
      rw [le_div_iff₀ hx0]
      have e : |x * asmW' K K' β ν (mZero K K' β ν) x| = |asmW' K K' β ν (mZero K K' β ν) x| * x := by
        rw [abs_mul, abs_of_pos hx0, mul_comm]
      linarith only [hxw, e]
    exact h1.trans (div_le_div_of_nonneg_left (by norm_num) hΞ0 hxΞ.le)
  have hχm : |χ (lam * x) - 1| ≤ 1 := abs_le.mpr ⟨by linarith only [hχ0 (lam * x)], by linarith only [hχ1 (lam * x)]⟩
  have hdb : |lam * χ' (lam * x) * (ρ * B + (asmW K K' β ν (mZero K K' β ν) x - Wh)) +
      (χ (lam * x) - 1) * asmW' K K' β ν (mZero K K' β ν) x| ≤ (R * Cχ * (ρ + 2) * B + 3) / Ξ := by
    have k1 : |lam * χ' (lam * x) * (ρ * B + (asmW K K' β ν (mZero K K' β ν) x - Wh))| ≤
        lam * Cχ * ((ρ + 2) * B) := by
      rw [abs_mul, abs_mul, abs_of_pos hlam0]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hχb _) hlam0.le) hyb (abs_nonneg _) (by positivity)
    have k2 : |(χ (lam * x) - 1) * asmW' K K' β ν (mZero K K' β ν) x| ≤ 3 / Ξ := by
      rw [abs_mul]
      calc |χ (lam * x) - 1| * |asmW' K K' β ν (mZero K K' β ν) x| ≤ 1 * (3 / Ξ) :=
            mul_le_mul hχm hw'b (abs_nonneg _) zero_le_one
        _ = 3 / Ξ := one_mul _
    have e : lam * Cχ * ((ρ + 2) * B) + 3 / Ξ = (R * Cχ * (ρ + 2) * B + 3) / Ξ := by rw [hlamΞ]; field_simp
    exact (abs_add_le _ _).trans ((add_le_add k1 k2).trans (le_of_eq e))
  refine hdb.trans ?_
  have hδβ : cδ / β ≤ δ := by
    have hρ1 : 0 < ρ - 1 := by linarith only [hρ]
    have hp2 : ρ / (ρ - 1) ≤ 2 := by rw [div_le_iff₀ hρ1]; linarith only [hρ]
    have hβ1 : 1 ≤ β := by linarith only [hlogβ, log_le_sub_one_of_pos hβ0]
    have h1 := rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hp2] : (-1 : ℝ) ≤ 1 - ρ / (ρ - 1))
    rw [rpow_neg_one] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hcδ.le
    rw [div_eq_mul_inv]; linarith only [h2, hδ]
  have hkey : (R * Cχ * (ρ + 2) * B + 3) / Ξ ≤ cδ / β * Ξ := by
    rw [div_le_iff₀ hΞ0]
    have k1 : R * Cχ * (ρ + 2) * B + 3 ≤ cδ * C' * B := by
      dsimp only [C']; rw [mul_div_cancel₀ _ hcδ.ne']; nlinarith only [hB1]
    have k2 : C' * β * B ≤ Ξ ^ 2 := by
      have h1 : C' * β * B ≤ C' * B * B := by
        have := mul_le_mul_of_nonneg_left hB (mul_nonneg hC'0 hB0.le); nlinarith only [this]
      have h2 : C' * B * B ≤ B ^ 3 / K₀ := by
        rw [le_div_iff₀ hK₀0]
        have : K₀ * C' ≤ B := by linarith only [hβK, hB, abs_nonneg (log R), hK₀0]
        have := mul_le_mul_of_nonneg_left this (mul_nonneg hB0.le hB0.le); nlinarith only [this]
      linarith only [h1, h2, hΞsq]
    have e : cδ / β * Ξ * Ξ = cδ * Ξ ^ 2 / β := by ring
    rw [e, le_div_iff₀ hβ0]
    have h3 := mul_le_mul_of_nonneg_left k2 hcδ.le
    have h4 := mul_le_mul_of_nonneg_right k1 hβ0.le
    nlinarith only [h3, h4]
  calc (R * Cχ * (ρ + 2) * B + 3) / Ξ ≤ cδ / β * Ξ := hkey
    _ ≤ δ * x := mul_le_mul hδβ hxΞ.le hΞ0.le hδ0.le
    _ ≤ δ * (1 + x) := by nlinarith only [hδ0]
    _ ≤ δ * (1 + x) ^ (3 / 2 : ℝ) := mul_le_mul_of_nonneg_left hpow hδ0.le

/-! ### 5. Initial-slice package from `rc9_admissible_statement'` -/

/-- Clean bound: `|Real.log (1 + 2 * b) / 2| ≤ 2 * |b|` for `|b| ≤ 1 / 4`. -/
lemma abs_familyH0_le_two_abs_b {b : ℝ} (hb : |b| ≤ 1 / 4) :
    |Real.log (1 + 2 * b) / 2| ≤ 2 * |b| := by
  have h12 : (1 / 2 : ℝ) ≤ 1 + 2 * b := by linarith only [(abs_le.mp hb).1]
  have hpos : 0 < 1 + 2 * b := by linarith only [h12]
  have hup : Real.log (1 + 2 * b) ≤ 4 * |b| := by
    have h := Real.log_le_sub_one_of_pos hpos
    linarith only [h, le_abs_self b, abs_nonneg b]
  have hlo : -(4 * |b|) ≤ Real.log (1 + 2 * b) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at h
    have h2 : (1 + 2 * b)⁻¹ - 1 = -(2 * b) / (1 + 2 * b) := by field_simp [hpos.ne']; ring
    rw [h2] at h
    have h3 : -(2 * b) / (1 + 2 * b) ≤ 4 * |b| := by
      rw [div_le_iff₀ hpos]
      have h4 : -(2 * b) ≤ 2 * |b| := by linarith only [neg_abs_le b]
      nlinarith only [h4, h12, abs_nonneg b]
    linarith only [h, h3]
  rw [abs_div, abs_two, div_le_iff₀ two_pos, abs_le]
  exact ⟨by linarith only [hlo], by linarith only [hup]⟩

/-- For any even function `g : ℝ → ℝ`, `deriv g 0 = 0`. -/
lemma deriv_zero_of_even {g : ℝ → ℝ} (hg : ∀ x, g (-x) = g x) : deriv g 0 = 0 := by
  have h := deriv_comp_neg g 0
  have he : (fun x => g (-x)) = g := funext hg
  rw [he, neg_zero] at h
  linarith only [h]

/-- Uniform derivative bound on any smooth physical cutoff `χ`. -/
lemma isPhysCutoff_deriv_bound {R : ℝ} (hR : 0 < R) {χ : ℝ → ℝ} (hχ : IsPhysCutoff R χ) :
    ∃ Cχ : ℝ, 0 ≤ Cχ ∧ ∀ X : ℝ, |deriv χ X| ≤ Cχ := by
  have hcd : ContDiff ℝ 1 χ := hχ.1.of_le (by simp)
  have hcont : Continuous (deriv χ) := hcd.continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.continuousOn (s := Icc (-(2 * R)) (2 * R)))
  refine ⟨max M 0, le_max_right _ _, fun X => ?_⟩
  by_cases hX : X ∈ Icc (-(2 * R)) (2 * R)
  · exact (by simpa [Real.norm_eq_abs] using hM X hX : |deriv χ X| ≤ M).trans (le_max_left _ _)
  · have h0 : deriv χ X = 0 := by
      have hgt : 2 * R < |X| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hX
        rcases hX with h1 | h2
        · rw [abs_of_neg (by linarith only [h1, hR])]; linarith only [h1]
        · rw [abs_of_pos (by linarith only [h2, hR])]; linarith only [h2]
      have hev : χ =ᶠ[𝓝 X] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_abs).mem_nhds hgt)
          fun Y hY => hχ.2.2.2.2 Y hY.le
      rw [hev.deriv_eq]; simp
    rw [h0, abs_zero]; exact le_max_right _ _

/-- `etaCoord P (cutPoint K P) = K * log P`. -/
private lemma etaCoord_cutPoint {P : ℝ} (hP : 0 < P) (K : ℝ) :
    etaCoord P (cutPoint K P) = K * Real.log P := by
  unfold etaCoord cutPoint; field_simp [hP.ne']; ring

set_option maxHeartbeats 4000000 in
/-- **Initial-slice package from `rc9_admissible_statement'` (Track F)**:
under `y.β s₀ = β₀`, `y.K s₀ = K₀`, `y.τ s₀ = 0`, `y.h s₀ = familyH0 Φ.PF β₀ hβ₀ α`, supplies:
- physical fuel cap `0 ≤ F ≤ Cbd` on `[0, τmax)` and initial temperature cap `T₀ ≤ Cbd * Θ₀`,
- Clause (4) of `ClosureInputs_final'`: initial cold weighted derivatives on `[0, cutPoint (-C.Kc) P₀]`,
  initial strip derivatives on `stripSet P₀ C.M`, and all three S1 initial hot derivatives,
- initial comparisons for `(R1)`, `(R4)`, `(R5)` (on `[bh₀, 8 Ξ₀]`), `(R6)` (at `flatEll C.R`),
  and `(R7)` (on `[bh₀, 4 Ξ₀]`), valid for ANY `Nδ ≥ Nδ0`. -/
theorem init_slice_bounds_of_adm {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    (hρ : 2 ≤ ρ) (hpL : pExp ρ < ν⁻¹)
    (hKh : 20 * (C.Jf + 2 * pExp ρ + 4) + 7 ≤ C.Kh)
    (hχ : IsPhysCutoff C.R χ) (hK2 : CutsK2 Φ.PF C)
    (hAdm : rc9_admissible_statement' Φ.PF ρ C χ)
    (M₀ Pf Pamp : PosPoly) (hPf1 : 1 ≤ Pf.coeff 0) (hPamp1 : 1 ≤ Pamp.coeff 0)
    {Cstar Cminus : ℝ} (hCstar : 0 < Cstar) (hCminus : 1 ≤ Cminus) :
    ∃ (Cbd : ℝ) (Nδ0 Ngi0 : PosPoly) (βinit : ℝ),
      0 < Cbd ∧ Φ.β₁ ≤ βinit ∧
      ∀ (Nδ : PosPoly), (∀ a ≥ 0, Nδ0.eval a ≤ Nδ.eval a) →
        ∀ (β₀ K₀ : ℝ) (hβ₀ : Φ.β₁ ≤ β₀) (α : Fin 4 → ℝ),
          βinit ≤ β₀ → C.Kminus ≤ K₀ → K₀ ≤ C.Kplus →
          InAlphaRange ρ M₀ Pf Pamp (refA ν β₀) (refP ν β₀) β₀ α →
          ∀ (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s_ext : ℝ),
            let F₀ := familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ α
            let T₀ := familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ α
            ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s_ext →
            y.β s₀ = β₀ → y.K s₀ = K₀ → y.τ s₀ = 0 → y.h s₀ = familyH0 Φ.PF β₀ hβ₀ α →
            let ys₀ := y.state s₀
            let a₀ := ys₀.a ν; let P₀ := ys₀.P ν; let μ₀ := ys₀.mu ν; let B₀ := ys₀.B ρ
            let Δ₀ := deltaScale M₀ ρ a₀ β₀
            let δ₀ := Nδ.eval a₀ * Δ₀
            let bh₀ := cutPoint C.Kh P₀
            -- (A) Global physical fuel cap & initial T cap & admissibility
            (IsAdmissibleDatum F₀ ∧ IsAdmissibleDatum T₀ ∧
             (∀ τ ∈ Ico 0 τmax, ∀ X : ℝ, 0 ≤ F τ X ∧ F τ X ≤ Cbd) ∧
             (∀ X : ℝ, T 0 X ≤ Cbd * ys₀.Theta ρ)) ∧
            -- (B) Initial cold value & weighted derivatives on `[0, cutPoint (-C.Kc) P₀]`
            (∀ x ∈ Icc 0 (cutPoint (-C.Kc) P₀),
              |ys₀.rawZv ν ρ T x| ≤ Ngi0.eval a₀ * Δ₀ * (1 + refDepth ν β₀ x) ∧
              gwNu a₀ ν x * |deriv (ys₀.rawZu ν ρ F) x| ≤ Ngi0.eval a₀ * μ₀ * P₀ * Δ₀ ∧
              gw a₀ x * |deriv (ys₀.rawZv ν ρ T) x| ≤ Ngi0.eval a₀ * Δ₀) ∧
            -- (C) Initial strip derivatives on `stripSet P₀ C.M`
            (∀ x ∈ stripSet P₀ C.M,
              |deriv (ys₀.rawZu ν ρ F) x| + |deriv (ys₀.rawZv ν ρ T) x| ≤
                Ngi0.eval a₀ * P₀ * Δ₀) ∧
            -- (D) Three S1 initial hot derivative bounds
            ((∀ x ∈ Ioo bh₀ (bh₀ + 3 / a₀), |deriv (ys₀.rawZv ν ρ T) x| ≤ Ngi0.eval a₀ * P₀ * δ₀) ∧
             (∀ x ∈ Ioo (bh₀ + 1 / a₀) (4 * ys₀.Xi ρ C.R),
               |deriv (ys₀.rawZv ν ρ T) x| ≤ Ngi0.eval a₀ * δ₀ * (1 + x) ^ (3 / 2 : ℝ)) ∧
             (∀ x ∈ Ioo bh₀ (4 * ys₀.Xi ρ C.R),
               let E0 := profEvalE ν β₀ x * Real.exp (lawQB ρ B₀ (ys₀.yh ν x))
               |deriv (ys₀.fullFuel ν ρ F) x| ≤
                 Ngi0.eval a₀ * (P₀ + a₀ * x) *
                   (Cstar * a₀ * δ₀ ^ 2 * P₀ ^ (-C.Jf) * E0⁻¹ * √(bh₀ / x)))) ∧
            -- (E) Initial comparisons for `(R4)`, `(R5)` (on `[bh₀, 8 Ξ₀]`), `(R6)`, `(R7)`
            ((∀ x ∈ Ico 0 (ys₀.Xi ρ C.R), 0 ≤ ys₀.fullFuel ν ρ F x ∧ ys₀.fullFuel ν ρ F x ≤ 2 * profF ν β₀ x) ∧
             (∀ x ∈ Icc bh₀ (8 * ys₀.Xi ρ C.R),
               let E0 := profEvalE ν β₀ x * Real.exp (lawQB ρ B₀ (ys₀.yh ν x))
               0 ≤ ys₀.fullFuel ν ρ F x ∧
               ys₀.fullFuel ν ρ F x ≤ Cstar * a₀ * δ₀ ^ 2 * P₀ ^ (-C.Jf) * E0⁻¹ * √(bh₀ / x)) ∧
             (∀ X ≥ ys₀.lam ρ * bh₀,
               let z := flatEll C.R X / ys₀.lam ρ
               T 0 X ≤ ys₀.Theta ρ + (ys₀.yh ν z + δ₀ * (2 - √(bh₀ / z))) / ys₀.q) ∧
             (∀ x ∈ Icc bh₀ (4 * ys₀.Xi ρ C.R),
               -(Cminus * δ₀ * √(x / bh₀)) ≤ ys₀.rawZv ν ρ T x)) := by
  have hν_twothirds : 2 / 3 < ν := Φ.two_thirds_lt
  have hν1 : 1 / 2 ≤ ν := Φ.hν1
  have hν2 : ν < 1 := Φ.hν2
  have hν0 : 0 < ν := by linarith only [hν1]
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ2 : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := by linarith only [hρ2]
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith only [hρ2])
  have hp0 : 0 < pExp ρ := by linarith only [hp1]
  have hJf0 : 0 ≤ C.Jf := by linarith only [C.hH, C.hJf]
  have hKh_pos : 0 < C.Kh := lt_trans (by linarith only [C.hKf]) C.hKh
  have hKp : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
  obtain ⟨Cbd, Nadm, _Ninit, Np, βadm, hCbd, hβadm, hAdm_main⟩ :=
    hAdm hν_twothirds hν2 hρ hpL hχ hK2 M₀ Pf Pamp hPf1 hPamp1
  obtain ⟨βeps, hβeps_ge, hEps_le⟩ := finalData_alphaEpsStar_le Φ hρ M₀ Pf Pamp Np Nadm hPf1 hPamp1
  -- Fixed polynomials `Nδ0`, `Ngi0`, `Nh`
  let N1 : PosPoly := Nadm.add (PosPoly.const 1 one_pos)
  let Nδ0 : PosPoly := ((N1.mul Nadm).smulPos 8 (by norm_num)).add (PosPoly.const 2 two_pos)
  let Nh : PosPoly := (Nadm.smulPos 2 two_pos).add (PosPoly.const 1 one_pos)
  -- Profile `(H1)` scale bounds (`P * gw a 1 ≤ Np0`, `Np0⁻¹ P^(-L) ≤ μ`) for `[xc, cutPoint (-Kc)]`
  obtain ⟨βH1, hH1_prof⟩ := profile_H1_scales canonColdFamily
  obtain ⟨βZ0, hZ0⟩ := mZero_spec canonColdFamily
  obtain ⟨βAH, hAH⟩ := assembled_hot_hyp canonColdFamily
  let Np0 : PosPoly := PosPoly.oneAddPow 400000 (by norm_num) 2
  obtain ⟨Cχ, hCχ0, hCχb⟩ := isPhysCutoff_deriv_bound C.hR_pos hχ
  have hχd : ∀ X, HasDerivAt χ (deriv χ X) X := fun X =>
    ((hχ.1.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiable one_ne_zero X).hasDerivAt
  -- Explicit-`Kh` fuel domination and fuel derivative on `[bh₀, 8 Ξ₀]`
  set cδ : ℝ := Nδ0.coeff 0 * M₀.coeff 0
  have hcδ : 0 < cδ := mul_pos Nδ0.pos_zero M₀.pos_zero
  have hR0 : 0 < C.R := C.hR_pos
  have hKhw : 20 * (C.Jf + 2 * ((ρ : ℝ) / ((ρ : ℝ) - 1)) + (0 : ℕ) + 1 + 3) + 7 ≤ C.Kh := by
    unfold pExp at hKh; push_cast; linarith only [hKh]
  obtain ⟨B_f1, β_f1, hf_wide⟩ := hot_fuel_initial_family_wide canonColdFamily
    (ρ := (ρ : ℝ)) (J := C.Jf) (Cs := Cstar) (Re := 8 * C.R) (Cin := 1) (cδ := cδ) 0
    hρ2 hJf0 hCstar (by positivity) zero_le_one hcδ hKhw
  obtain ⟨B_fg, β_fg, N_fg, hNfg0, hfg_wide⟩ := hot_fuel_initial_gradient_wide canonColdFamily
    (ρ := (ρ : ℝ)) (J := C.Jf) (Cs := Cstar) (Re := 4 * C.R) (cδ := cδ) (Cχ := Cχ) (Kh := C.Kh)
    hρ2 hJf0 hCstar (by positivity) hcδ hCχ0 hKhw hχd (fun X => (hχ.2.2.1 X).1)
    (fun X => (hχ.2.2.1 X).2) hCχb
  obtain ⟨β_tv, htv_wide⟩ := baseV0_deriv_bound_on_Xi canonColdFamily
    (ρ := (ρ : ℝ)) (R := C.R) (Cχ := Cχ) (cδ := cδ) hρ2 C.hR_pos hCχ0 hcδ hχd
    (fun X => (hχ.2.2.1 X).1) (fun X => (hχ.2.2.1 X).2) hχ.2.2.2.1 hCχb
  -- Base initial data comparisons (`hottempv5_initialdata_holds`) at `flatEll C.R`
  obtain ⟨_, β_hi, _, _, h_base_init_all⟩ := DynCold.hottempv5_initialdata_holds
    hν1 hν2 hρ hpL C.hKminus_pos C.hKmp C.hR_pos hχ M₀ Nh Nδ0 C.Kh Cminus hKh_pos hCminus
  have h_base_init := h_base_init_all (flatEll C.R) (flatEll_isHotFlattening C.hR_pos)
  -- Choose `Ngi0` dominating all initial derivative coefficients
  let Np3 : PosPoly := (Np0.add (PosPoly.const 1 one_pos)).pow 3
  let Ngi0 : PosPoly :=
    ((((Np3.mul Nadm).mul Nadm).smulPos 24 (by norm_num)).add
      (((Nadm.mul Nadm).add Nadm).smulPos 8 (by norm_num))).add
      (PosPoly.const (max N_fg 1) (lt_of_lt_of_le one_pos (le_max_right _ _)))
  -- Thresholds for `β₀`
  obtain ⟨β_cf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β_h1, hβ_h1, hh_small⟩ := DynCold.posPoly_prod_small Nh M₀ 0 1 zero_le_one
    (κ := pExp ρ - 1) (η := 1 / 4) (by linarith only [hp1]) (by norm_num)
  set c₁ : ℝ := (1 / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ
  have hc₁0 : 0 < c₁ := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨β_Xi, hXi_ev⟩ := Filter.eventually_atTop.mp
    (eventually_poly_le_rpow ((6 + 2 * |Real.log (C.R / (C.Xc + 2))|) / c₁) 1 hp0)
  obtain ⟨β_B7, _, hB7⟩ := DynCold.chartB_ge_seven hρ hKp
  obtain ⟨β_A, hβ_A⟩ := PF.refA_eventually_ge hν1 hν2.le (max (192 * (C.K + |innerC0| + 1)) 100)
  obtain ⟨β_Pgap, hPgap_ev⟩ := Filter.eventually_atTop.mp
    (eventually_poly_le_exp (4 * (C.K + C.Kh + |innerC0| + 2)) (1 / 2) 2 (by norm_num))
  obtain ⟨β_A2, hβ_A2⟩ := PF.refA_eventually_ge hν1 hν2.le (max β_Pgap 100)
  obtain ⟨β_baseF, _, h_base_dom⟩ := DynCold.base_fuel_dominated hν1 hν2.le
  set B_req : ℝ := max (max B_f1 B_fg) 10
  set β_Breq : ℝ := max (B_req / c₁) (max (1 / c₁) (max (Real.exp 2) (max βZ0 βAH)))
  set βinit : ℝ := max (max (max βadm βeps) (max (max βH1 β_f1) (max β_fg β_tv)))
    (max (max (max β_hi β_cf) (max β_h1 β_Xi)) (max (max β_B7 β_A) (max β_A2 (max β_baseF β_Breq))))
  have hβinit_ge : Φ.β₁ ≤ βinit :=
    hβadm.trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  refine ⟨Cbd, Nδ0, Ngi0, βinit, hCbd, hβinit_ge,
    fun Nδ hNδ β₀ K₀ hβ₀ α hβs hKlo hKhi hα F T τmax y s₀ s_ext hctx hβ0 hK0 hτ0 hh0 => ?_⟩
  -- Extract individual thresholds from `βinit ≤ β₀`
  have hb_adm : βadm ≤ β₀ := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)) |>.trans hβs
  have hb_eps : βeps ≤ β₀ := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)) |>.trans hβs
  have hb_H1 : βH1 ≤ β₀ := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) |>.trans hβs
  have hb_f1 : β_f1 ≤ β₀ := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) |>.trans hβs
  have hb_fg : β_fg ≤ β₀ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) |>.trans hβs
  have hb_tv : β_tv ≤ β₀ := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) |>.trans hβs
  have hb_hi : β_hi ≤ β₀ := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) |>.trans hβs
  have hb_cf : β_cf ≤ β₀ := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) |>.trans hβs
  have hb_h1 : β_h1 ≤ β₀ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) |>.trans hβs
  have hb_Xi : β_Xi ≤ β₀ := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) |>.trans hβs
  have hb_B7 : β_B7 ≤ β₀ := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) |>.trans hβs
  have hb_A : β_A ≤ β₀ := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) |>.trans hβs
  have hb_A2 : β_A2 ≤ β₀ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) |>.trans hβs
  have hb_dom : β_baseF ≤ β₀ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) |>.trans hβs
  have hb_Breq : β_Breq ≤ β₀ := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) |>.trans hβs
  have hb_Z0 : βZ0 ≤ β₀ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) |>.trans hb_Breq
  have hb_AH : βAH ≤ β₀ := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) |>.trans hb_Breq
  -- Unpack `rc9_admissible` and basic scalars
  obtain ⟨hAdm_F0, hAdm_T0, hAdm_cap, hAdm_fuel_mid, hAdm_fuel_zero1, hAdm_cold, hAdm_strip,
    hAdm_hot_fuel, hAdm_hot_T, hAdm_hot_T_far, hAdm_hot_T_zero, _, _, hAdm_b0, _⟩ :=
    (hAdm_main β₀ K₀ hβ₀ hb_adm hKlo hKhi).2 α hα
  have hCF := hcf β₀ hb_cf ν hνI
  set ys₀ := y.state s₀
  set y₀ := initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α
  set z := familyZ Φ.PF C β₀ hβ₀ α
  set a₀ := refA ν β₀
  set P₀ := refP ν β₀
  set μ₀ := refMu ν β₀
  set B₀ := chartB ρ β₀ K₀
  set Δ₀ := deltaScale M₀ ρ a₀ β₀
  set δ₀ := Nδ.eval a₀ * Δ₀
  set bh₀ := cutPoint C.Kh P₀
  set S₀ := Φ.PF.five β₀ hβ₀
  set epsStar := alphaEpsStar ν β₀ ρ M₀ Np Nadm (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) α
  -- Scalar identities between `ys₀` and `y₀`
  have hys_a : ys₀.a ν = a₀ := by show refA ν (y.β s₀) = _; rw [hβ0]
  have hys_P : ys₀.P ν = P₀ := by show refP ν (y.β s₀) = _; rw [hβ0]
  have hys_μ : ys₀.mu ν = μ₀ := by show refMu ν (y.β s₀) = _; rw [hβ0]
  have hys_B : ys₀.B ρ = B₀ := by show chartB ρ (y.β s₀) (y.K s₀) = _; rw [hβ0, hK0]
  have hys_q : ys₀.q = y₀.q := by show y.β s₀ / y.K s₀ = _; rw [hβ0, hK0]; rfl
  have hys_Th : ys₀.Theta ρ = y₀.Theta ρ := by show (y.β s₀ / ((ρ : ℝ) * y.K s₀)) ^ _ = _; rw [hβ0, hK0]; rfl
  have hys_Wh : ys₀.Wh = y₀.Wh := by show calW (y.β s₀) + 2 * y.h s₀ = _; rw [hβ0, hh0]; rfl
  have hys_lam : ys₀.lam ρ = y₀.lam ρ := by
    show Real.exp ((calW (y.β s₀) - chartB ρ (y.β s₀) (y.K s₀)) / 2 + y.h s₀) = _
    rw [hβ0, hK0, hh0]; rfl
  have hys_Xi : ys₀.Xi ρ C.R = y₀.Xi ρ C.R := by show C.R / ys₀.lam ρ = C.R / y₀.lam ρ; rw [hys_lam]
  have hys_yh : ∀ x, ys₀.yh ν x = y₀.yh ν x := fun x => by
    show profW ν (y.β s₀) x - ys₀.Wh = profW ν β₀ x - y₀.Wh; rw [hβ0, hys_Wh]
  have hβ_e2 : Real.exp 2 ≤ β₀ :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)) |>.trans hb_Breq
  have hβ0_pos : 0 < β₀ := lt_of_lt_of_le (Real.exp_pos 2) hβ_e2
  have hβ0_gt1 : 1 < β₀ := hCF.hβ
  have ha50 : 50000 ≤ a₀ := hCF.ha
  have ha1 : 1 ≤ a₀ := by linarith only [ha50]
  have ha0 : 0 < a₀ := by linarith only [ha1]
  have hP8 : (10 : ℝ) ^ 8 ≤ P₀ := hCF.hPb
  have hP0 : 0 < P₀ := by linarith only [hP8]
  have hP1 : 1 < P₀ := by linarith only [hP8]
  have hlogP_pos : 0 < Real.log P₀ := Real.log_pos hP1
  have hlogP_ge1 : 1 ≤ Real.log P₀ := by
    have : Real.exp 2 ≤ P₀ := hβ_e2.trans hCF.hPβ
    have hl := Real.log_le_log (Real.exp_pos 2) this; rw [Real.log_exp] at hl; linarith only [hl]
  have hK0_pos : 0 < K₀ := lt_of_lt_of_le C.hKminus_pos hKlo
  have hq0 : 0 < y₀.q := div_pos hβ0_pos hK0_pos
  have hlam0 : 0 < y₀.lam ρ := Real.exp_pos _
  have hΔ0 : 0 < Δ₀ := mul_pos (M₀.eval_pos ha0.le) (Real.rpow_pos_of_pos hβ0_pos _)
  have hδ0_pos : 0 < δ₀ := mul_pos (Nδ.eval_pos ha0.le) hΔ0
  have hEps : epsStar ≤ 8 * Nadm.eval a₀ := hEps_le β₀ hβ₀ hb_eps α hα
  have hEps_nn : 0 ≤ epsStar := by
    unfold epsStar alphaEpsStar
    have hϖ0 : 0 ≤ frameVarpi ν β₀ (S₀.eig .frame1) Np := by
      unfold frameVarpi; exact Real.rpow_nonneg (mul_nonneg (Np.eval_nonneg ha0.le) hP0.le) _
    have hcs := fun i => VIIC.colScale_nonneg (N := Nadm) (Np := Np)
      (lam1 := S₀.eig .frame1) (c1 := S₀.pinCoeff .frame1) (c2 := S₀.pinCoeff .frame2) (i := i)
      ha0.le hP0 hϖ0
    exact mul_nonneg (inv_nonneg.mpr hΔ0.le) (by positivity [hcs .frame1, hcs .frame2, hcs .fast, hcs .amp])
  -- Phase bound `|h₀| ≤ Nh.eval a₀ * Δ₀ ≤ 1/4`
  have hB0_bd : |familyB0 Φ.PF β₀ hβ₀ α| ≤ (Nadm.eval a₀ * Pamp.recip a₀ + 1 / 4) * Δ₀ :=
    hAdm_b0
  have hNh_small : Nh.eval a₀ * Δ₀ ≤ 1 / 4 := by
    have h := hh_small β₀ hb_h1 a₀ ha1 hCF.halog
    have heq : Nh.eval a₀ * Δ₀ = Nh.eval a₀ * M₀.eval a₀ * (1 * a₀ ^ 0) * β₀ ^ (-(pExp ρ - 1)) := by
      unfold Δ₀ deltaScale; rw [pow_zero, mul_one, mul_one, show -(pExp ρ - 1) = 1 - pExp ρ by ring]; ring
    rw [heq]; exact h
  have hB0_le_half : |familyB0 Φ.PF β₀ hβ₀ α| ≤ 1 / 4 := by
    have h1 : (Nadm.eval a₀ * Pamp.recip a₀ + 1 / 4) * Δ₀ ≤ Nh.eval a₀ * Δ₀ := by
      refine mul_le_mul_of_nonneg_right ?_ hΔ0.le
      have hp := Pamp.recip_le_one hPamp1 ha0.le
      dsimp only [Nh]; rw [PosPoly.eval_add, PosPoly.eval_smulPos, PosPoly.eval_const]
      nlinarith only [hp, Nadm.eval_nonneg ha0.le]
    exact (hB0_bd.trans h1).trans hNh_small
  have hh0_Nh : |familyH0 Φ.PF β₀ hβ₀ α| ≤ Nh.eval a₀ * Δ₀ := by
    have h1 := abs_familyH0_le_two_abs_b hB0_le_half
    have h2 : 2 * (Nadm.eval a₀ * Pamp.recip a₀ + 1 / 4) ≤ Nh.eval a₀ := by
      have hp := Pamp.recip_le_one hPamp1 ha0.le
      dsimp only [Nh]; rw [PosPoly.eval_add, PosPoly.eval_smulPos, PosPoly.eval_const]
      nlinarith only [hp, Nadm.eval_nonneg ha0.le]
    exact h1.trans ((mul_le_mul_of_nonneg_left hB0_bd zero_le_two).trans
      (by nlinarith only [h2, hΔ0]))
  have hh0_le1 : |familyH0 Φ.PF β₀ hβ₀ α| ≤ 1 := by linarith only [hh0_Nh, hNh_small]
  -- `B₀` lower bounds & `Ξ₀ ≥ C.Xc + 2`
  have hBlow : c₁ * β₀ ^ pExp ρ ≤ B₀ := by
    dsimp only [B₀, c₁]; unfold chartB
    rw [← Real.mul_rpow (by positivity) hβ0_pos.le]
    apply Real.rpow_le_rpow (by positivity) _ hp0.le
    rw [one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_left hβ0_pos.le (by positivity) (mul_le_mul_of_nonneg_left hKhi hρ0.le)
  have hβp_ge : β₀ ≤ β₀ ^ pExp ρ := Real.self_le_rpow_of_one_le hβ0_gt1.le hp1.le
  have hB0_ge_req : B_req ≤ B₀ := by
    have h1 : B_req / c₁ ≤ β₀ := le_trans (le_max_left _ _) hb_Breq
    rw [div_le_iff₀ hc₁0] at h1
    nlinarith only [h1, hβp_ge, hBlow, hc₁0]
  have hB0_ge_β : β₀ ≤ B₀ := by
    have h7 := hB7 β₀ hb_B7 K₀ hK0_pos hKhi
    have hlog1 : 1 ≤ Real.log β₀ := by
      have hl := Real.log_le_log (Real.exp_pos 2) hβ_e2; rw [Real.log_exp] at hl; linarith only [hl]
    nlinarith only [h7, hlog1, hβ0_pos]
  have hcalW_B : calW β₀ + 2 ≤ B₀ := by
    have h7 := hB7 β₀ hb_B7 K₀ hK0_pos hKhi
    have hlog1 : 2 ≤ Real.log β₀ := by
      have hl := Real.log_le_log (Real.exp_pos 2) hβ_e2; rw [Real.log_exp] at hl; exact hl
    have hll : Real.log (Real.log β₀) ≤ Real.log β₀ := by
      linarith only [Real.log_le_sub_one_of_pos (by linarith only [hlog1] : 0 < Real.log β₀)]
    have hW4 : calW β₀ ≤ 4 * Real.log β₀ := by unfold calW; linarith only [hll]
    nlinarith only [h7, hW4, hβ0_gt1, hlog1]
  have hXi_ge : C.Xc + 2 ≤ y₀.Xi ρ C.R := by
    have hlog1 : 2 ≤ Real.log β₀ := by
      have hl := Real.log_le_log (Real.exp_pos 2) hβ_e2; rw [Real.log_exp] at hl; exact hl
    have hll : Real.log (Real.log β₀) ≤ Real.log β₀ := by
      linarith only [Real.log_le_sub_one_of_pos (by linarith only [hlog1] : 0 < Real.log β₀)]
    have hloga : Real.log β₀ ≤ a₀ := hCF.hloga
    have hW4 : calW β₀ ≤ 4 * a₀ := by unfold calW; linarith only [hll, hloga]
    have h := hXi_ev β₀ hb_Xi a₀ ha0.le hCF.halog
    rw [pow_one, div_mul_eq_mul_div, div_le_iff₀ hc₁0] at h
    have h1 : 4 * a₀ + 2 + 2 * |Real.log (C.R / (C.Xc + 2))| ≤
        (6 + 2 * |Real.log (C.R / (C.Xc + 2))|) * a₀ := by
      nlinarith only [ha1, abs_nonneg (Real.log (C.R / (C.Xc + 2)))]
    have h2 : (calW β₀ - B₀) / 2 + familyH0 Φ.PF β₀ hβ₀ α ≤ Real.log (C.R / (C.Xc + 2)) := by
      linarith only [h, h1, hW4, hBlow, (abs_le.mp hh0_le1).2, neg_abs_le (Real.log (C.R / (C.Xc + 2)))]
    have hlam_le : y₀.lam ρ ≤ C.R / (C.Xc + 2) := by
      have he := Real.exp_le_exp.mpr h2
      rwa [Real.exp_log (div_pos C.hR_pos (by linarith only [C.hXc_pos]))] at he
    show C.Xc + 2 ≤ C.R / y₀.lam ρ
    rw [le_div_iff₀ hlam0]
    have := (le_div_iff₀ (show (0 : ℝ) < C.Xc + 2 by linarith only [C.hXc_pos])).mp hlam_le
    linarith only [this]
  -- Explicit formulas for `rawZu, rawZv, fullFuel` at `s₀` on `x ≥ 0`
  have hF_init : ∀ X, F (y.τ s₀) X = familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X := fun X => by
    rw [hτ0, hctx.sol.initial_F]
  have hT_init : ∀ X, T (y.τ s₀) X = familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X := fun X => by
    rw [hτ0, hctx.sol.initial_T]
  have hfull_eq : ∀ x ≥ 0, ys₀.fullFuel ν ρ F x = χ (y₀.lam ρ * x) * (profF ν β₀ x + z.1 x) := by
    intro x hx
    show ys₀.q * ν * F (y.τ s₀) (ys₀.lam ρ * x) = _
    rw [hF_init, hys_q, hys_lam]
    unfold familyF0; dsimp only
    rw [show initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α = y₀ from rfl,
      abs_of_nonneg (mul_nonneg hlam0.le hx), mul_div_cancel_left₀ _ hlam0.ne']
    field_simp [hν0.ne', hq0.ne']; ring
  have hrawZu_eq : ∀ x ≥ 0, ys₀.rawZu ν ρ F x =
      χ (y₀.lam ρ * x) * z.1 x + (χ (y₀.lam ρ * x) - 1) * profF ν β₀ x := by
    intro x hx
    have h : ys₀.rawZu ν ρ F x = ys₀.fullFuel ν ρ F x - profF ν β₀ x := by
      show ys₀.q * ν * F (y.τ s₀) (ys₀.lam ρ * x) - profF ν (y.β s₀) x = _; rw [hβ0]; rfl
    rw [h, hfull_eq x hx]; ring
  have hrawZv_eq : ∀ x ≥ 0, ys₀.rawZv ν ρ T x =
      χ (y₀.lam ρ * x) * z.2 x + (χ (y₀.lam ρ * x) - 1) * (y₀.q * y₀.Theta ρ + y₀.yh ν x) := by
    intro x hx
    show ys₀.q * (T (y.τ s₀) (ys₀.lam ρ * x) - ys₀.Theta ρ) - profW ν (y.β s₀) x + ys₀.Wh = _
    rw [hT_init, hys_q, hys_Th, hys_lam, hβ0, hys_Wh]
    unfold familyT0; dsimp only
    rw [show initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α = y₀ from rfl,
      abs_of_nonneg (mul_nonneg hlam0.le hx), mul_div_cancel_left₀ _ hlam0.ne']
    have hyh_def : y₀.yh ν x = profW ν β₀ x - y₀.Wh := rfl
    rw [hyh_def]; field_simp [hq0.ne']; ring
  -- Evenness of `rawZu` and `rawZv` at `s₀` (giving `deriv = 0` at `x = 0`)
  have hrawZu_even : ∀ t, ys₀.rawZu ν ρ F (-t) = ys₀.rawZu ν ρ F t := fun t => by
    show ys₀.q * ν * F (y.τ s₀) (ys₀.lam ρ * -t) - profF ν (y.β s₀) (-t) = _
    rw [mul_neg, hctx.even_F _ (hctx.τ_mem s₀ (left_mem_Icc.mpr hctx.s₀_lt_s₁.le))]
    have : profF ν (y.β s₀) (-t) = profF ν (y.β s₀) t := by
      rw [← DynCold.profF_abs, abs_neg, DynCold.profF_abs]
    rw [this]; rfl
  have hrawZv_even : ∀ t, ys₀.rawZv ν ρ T (-t) = ys₀.rawZv ν ρ T t := fun t => by
    show ys₀.q * (T (y.τ s₀) (ys₀.lam ρ * -t) - ys₀.Theta ρ) - profW ν (y.β s₀) (-t) + ys₀.Wh = _
    rw [mul_neg, hctx.even_T _ (hctx.τ_mem s₀ (left_mem_Icc.mpr hctx.s₀_lt_s₁.le))]
    have : profW ν (y.β s₀) (-t) = profW ν (y.β s₀) t := by
      rw [← DynCold.profW_abs, abs_neg, DynCold.profW_abs]
    rw [this]; rfl
  -- Near any `x ∈ (0, Ξ₀)`, `ys₀.rawZu = z.1` and `ys₀.rawZv = z.2`
  have hraw_eq_z_pos : ∀ x ∈ Ioo 0 (y₀.Xi ρ C.R),
      ys₀.rawZu ν ρ F =ᶠ[𝓝 x] z.1 ∧ ys₀.rawZv ν ρ T =ᶠ[𝓝 x] z.2 := by
    intro x hx
    have hmem : Ioo 0 (y₀.Xi ρ C.R) ∈ 𝓝 x := Ioo_mem_nhds hx.1 hx.2
    have hχ1 : ∀ t ∈ Ioo 0 (y₀.Xi ρ C.R), χ (y₀.lam ρ * t) = 1 := fun t ht => by
      have htR : y₀.lam ρ * t < C.R := by
        have := (lt_div_iff₀ hlam0).mp ht.2; linarith only [this]
      exact hχ.2.2.2.1 _ (by rw [abs_of_pos (mul_pos hlam0 ht.1)]; exact htR.le)
    refine ⟨Filter.eventually_of_mem hmem fun t ht => ?_, Filter.eventually_of_mem hmem fun t ht => ?_⟩
    · rw [hrawZu_eq t ht.1.le, hχ1 t ht]; ring
    · rw [hrawZv_eq t ht.1.le, hχ1 t ht]; ring
  -- Scale & cut location helpers
  have hP3 : a₀ ^ 3 / 48 ≤ P₀ := by
    have h1 : a₀ ^ 4 / 384 ≤ P₀ := Pstar_ge_pow4 ha1
    have h2 : a₀ ^ 3 / 48 ≤ a₀ ^ 4 / 384 := by nlinarith only [ha50, pow_nonneg ha0.le 3]
    linarith only [h1, h2]
  have hlogP_le2a : Real.log P₀ ≤ 2 * a₀ := by
    have h1 : Real.log P₀ ≤ a₀ := hCF.hlogP
    linarith only [h1, ha1]
  have hA_K : 192 * (C.K + |innerC0| + 1) ≤ a₀ :=
    (le_max_left _ _).trans (hβ_A β₀ hb_A)
  have hCK_pos : 0 < C.K := by linarith only [C.hKf, C.hK_ge_Kf]
  have hkpK : 4 * (C.K * Real.log P₀ + |innerC0|) ≤ P₀ :=
    VIIC.kp_small_of_a3 ha50 hCK_pos.le hA_K hlogP_le2a hP3
  set xc := cutPoint (-C.K) P₀
  set xZ := cutPoint C.K P₀
  have hc0_bd := innerC0_bounds
  have hxc_pos : 0 < xc := by
    unfold xc cutPoint
    have h1 : (C.K * Real.log P₀ + innerC0) / P₀ ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hP0 (by norm_num)]
      linarith only [hkpK, le_abs_self innerC0]
    have e : 1 + (-C.K * Real.log P₀ - innerC0) / P₀ = 1 - (C.K * Real.log P₀ + innerC0) / P₀ := by ring
    linarith only [h1, e]
  have hxc_lt1 : xc < 1 := by
    unfold xc cutPoint
    have hCK8 : 8 ≤ C.K := by linarith only [C.hKf, C.hK_ge_Kf]
    have hnum : 0 < C.K * Real.log P₀ + innerC0 := by nlinarith only [hCK8, hlogP_ge1, hc0_bd.1]
    have hdiv : 0 < (C.K * Real.log P₀ + innerC0) / P₀ := div_pos hnum hP0
    have e : 1 + (-C.K * Real.log P₀ - innerC0) / P₀ = 1 - (C.K * Real.log P₀ + innerC0) / P₀ := by ring
    linarith only [hdiv, e]
  have hxZ_le2 : xZ ≤ 2 := by
    unfold xZ cutPoint
    have h1 : (C.K * Real.log P₀ - innerC0) / P₀ ≤ 1 := by
      rw [div_le_one hP0]; linarith only [hkpK, neg_le_abs innerC0, hP0]
    linarith only [h1]
  have hKc_lt_K : C.Kc < C.K := by
    have := abs_nonneg innerC0
    linarith only [C.hM_gt_Kc, C.hK_ge_M, C.hM_pos, this]
  have hKh_lt_K : C.Kh < C.K := by
    have := abs_nonneg innerC0
    linarith only [C.hKhg, C.hKin_gt_Kg, C.hM_gt_Kin, C.hK_ge_M, C.hM_pos, this]
  have hM_le_K : C.M ≤ C.K := by
    have := abs_nonneg innerC0
    linarith only [C.hK_ge_M, C.hM_pos, this]
  have hxc_le_Kc : xc ≤ cutPoint (-C.Kc) P₀ := cutPoint_mono hP1.le (by linarith only [hKc_lt_K])
  have hKc_le_xZ : cutPoint (-C.Kc) P₀ ≤ xZ := cutPoint_mono hP1.le (by linarith only [C.hKc, hCK_pos])
  have hbh_ge1 : 1 ≤ bh₀ := by
    unfold bh₀ cutPoint
    have hKh2 : 2 < C.Kh := by linarith only [C.hKf, C.hKh]
    have hnum : 0 ≤ C.Kh * Real.log P₀ - innerC0 := by nlinarith only [hKh2, hlogP_ge1, hc0_bd.2]
    linarith only [div_nonneg hnum hP0.le]
  have hbh_le_xZ : bh₀ ≤ xZ := cutPoint_mono hP1.le hKh_lt_K.le
  have h5_Xc : 5 < C.Xc := C.five_lt_Xc
  -- `xZ + (2 a₀)⁻¹ ≤ bh₀ + 1 / a₀`
  have hxZ_gap : xZ + (2 * a₀)⁻¹ ≤ bh₀ + 1 / a₀ := by
    have hA2_ge : max β_Pgap 100 ≤ a₀ := hβ_A2 β₀ hb_A2
    have hPgap := hPgap_ev a₀ ((le_max_left _ _).trans hA2_ge)
    have hexp_le : Real.exp (1 / 2 * a₀) ≤ P₀ := by
      rw [show (1 / 2 : ℝ) * a₀ = a₀ / 2 by ring]; exact hCF.hexpP
    have hPbig : 4 * (C.K + C.Kh + |innerC0| + 2) * a₀ ^ 2 ≤ P₀ := by
      have h1 : a₀ ^ 2 ≤ (a₀ + 1) ^ 2 := pow_le_pow_left₀ ha0.le (by linarith only) 2
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 * (C.K + C.Kh + |innerC0| + 2))
      exact h2.trans (hPgap.trans hexp_le)
    have hdiff : xZ - bh₀ = (C.K - C.Kh) * Real.log P₀ / P₀ := by
      unfold xZ bh₀ cutPoint; ring
    have hbound : (C.K - C.Kh) * Real.log P₀ / P₀ ≤ (2 * a₀)⁻¹ := by
      rw [div_le_iff₀ hP0, inv_mul_eq_div, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * a₀)]
      have h1 : (C.K - C.Kh) * Real.log P₀ ≤ (C.K + C.Kh + |innerC0| + 2) * (2 * a₀) :=
        mul_le_mul (by linarith only [hKh_pos, abs_nonneg innerC0]) hlogP_le2a hlogP_pos.le (by positivity)
      nlinarith only [h1, hPbig, ha0]
    have hhalf : (2 * a₀)⁻¹ + (2 * a₀)⁻¹ = 1 / a₀ := by field_simp [ha0.ne']; ring
    linarith only [hdiff, hbound, hhalf]
  -- Profile `(H1)` scale bounds at `β₀` for `[xc, cutPoint (-C.Kc) P₀]`
  have hH1_scales : P₀ * gw a₀ 1 ≤ Np0.eval a₀ ∧ (Np0.eval a₀)⁻¹ * P₀ ^ (-ν⁻¹) ≤ μ₀ := by
    obtain ⟨hy, hG⟩ := hZ0 β₀ hb_Z0 ν hνI
    obtain ⟨ξ1, hξ1_nn, hmax1, _, _, _, hPm_gw, hPm_mu, _, _, _, _⟩ := hH1_prof β₀ hb_H1 ν hνI _ hy hG
    obtain ⟨ξ2, hξ2_nn, hmax2, ⟨_, hPm_lo, hPm_hi⟩, _, _, _, _⟩ := hAH β₀ hb_AH ν hνI _ hy hG
    have hPm_eq : asmP canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) ξ1 =
        asmP canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) ξ2 := by
      unfold asmP
      have hweq : asmW canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) ξ1 =
          asmW canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) ξ2 :=
        le_antisymm (hmax2 ξ1 hξ1_nn) (hmax1 ξ2 hξ2_nn)
      rw [hweq]
    rw [hPm_eq] at hPm_gw hPm_mu
    set Pm := asmP canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) ξ2
    have hPm_lo' : 99 / 100 * P₀ ≤ Pm := hPm_lo
    have hPm_hi' : Pm ≤ 101 / 100 * P₀ := hPm_hi
    have hNp0_eval : Np0.eval a₀ = 400000 * (1 + a₀) ^ 2 := PosPoly.eval_oneAddPow _ _ 2 a₀
    have hNp0_pos : 0 < Np0.eval a₀ := Np0.eval_pos ha0.le
    constructor
    · have hgw1 : gw a₀ 1 = Real.exp (-(a₀ / 2)) := by unfold gw; congr 1; ring
      rw [hgw1]
      have h1 : P₀ * Real.exp (-(a₀ / 2)) ≤ (100 / 99) * (Pm * Real.exp (-(a₀ / 2))) := by
        have hP' : P₀ ≤ (100 / 99) * Pm := by linarith only [hPm_lo']
        have := mul_le_mul_of_nonneg_right hP' (Real.exp_pos (-(a₀ / 2))).le
        linarith only [this]
      have h2 : (100 / 99 : ℝ) * (120 * a₀ ^ 2) ≤ 400000 * (1 + a₀) ^ 2 := by
        nlinarith only [ha1, sq_nonneg a₀]
      have h3 : (100 / 99 : ℝ) * (Pm * Real.exp (-(a₀ / 2))) ≤ (100 / 99) * (120 * a₀ ^ 2) :=
        mul_le_mul_of_nonneg_left hPm_gw (by norm_num)
      rw [hNp0_eval]; linarith only [h1, h2, h3]
    · have hPm_pos : 0 < Pm := by linarith only [hPm_lo', hP0]
      have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith only [hν1]
      have hPm2 : Pm ≤ 2 * P₀ := by linarith only [hPm_hi', hP0]
      have hpow : (2 * P₀) ^ (-ν⁻¹) ≤ Pm ^ (-ν⁻¹) :=
        Real.rpow_le_rpow_of_nonpos hPm_pos hPm2 (by linarith only [inv_pos.mpr hν0])
      rw [Real.mul_rpow (by norm_num) hP0.le] at hpow
      have h2L : (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (-ν⁻¹) := by
        calc (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) := by norm_num [Real.rpow_neg]
          _ ≤ (2 : ℝ) ^ (-ν⁻¹) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hL2])
      have hP_le : P₀ ^ (-ν⁻¹) ≤ 4 * Pm ^ (-ν⁻¹) := by
        have h1 := mul_le_mul_of_nonneg_right h2L (Real.rpow_pos_of_pos hP0 (-ν⁻¹)).le
        linarith only [h1, hpow]
      have hmu_eq : mMu canonK ν (mZero canonK canonK' β₀ ν).2.2.2.1 (mZero canonK canonK' β₀ ν).2.2.1 = μ₀ := rfl
      rw [hmu_eq, one_div] at hPm_mu
      have hNp0_ge : (400000 : ℝ) ≤ Np0.eval a₀ := by
        rw [hNp0_eval]; nlinarith only [ha1, sq_nonneg a₀]
      have hinv : (Np0.eval a₀)⁻¹ ≤ (400000 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hNp0_ge
      calc (Np0.eval a₀)⁻¹ * P₀ ^ (-ν⁻¹)
          ≤ (400000 : ℝ)⁻¹ * (4 * Pm ^ (-ν⁻¹)) :=
            mul_le_mul hinv hP_le (Real.rpow_pos_of_pos hP0 _).le (by positivity)
        _ = Pm ^ (-ν⁻¹) / 10 ^ 5 := by ring
        _ ≤ μ₀ := hPm_mu
  -- Edge Gaussian bounds on `x ≥ xc`
  have hsmall_xc : a₀ / ν * (1 - xc) ≤ 1 :=
    VIIC.xc_small_of_a3 ha50 hν_twothirds.le hCK_pos.le hP0 hA_K hlogP_le2a hP3 hxc_lt1
      (by unfold xc cutPoint; ring)
  have hgwNu_xc : gwNu a₀ ν xc ≤ 3 * (1 + Np0.eval a₀) ^ 3 * μ₀ :=
    VIIC.gwNu_xc_le_3mu ha0 hν_twothirds.le hν2 hP1 (Np0.eval_pos ha0.le) hxc_pos.le hxc_lt1.le
      hsmall_xc hH1_scales.1 hH1_scales.2
  have hgw_xc : gw a₀ xc ≤ 3 * Np0.eval a₀ / P₀ :=
    VIIC.gw_xc_le_3Np_div_P ha0 hν0 hν2.le hP0 (Np0.eval_pos ha0.le) hxc_pos.le hxc_lt1.le
      hsmall_xc hH1_scales.1
  -- Polynomial domination helpers
  have hNgi_ge_8N : 8 * Nadm.eval a₀ ≤ Ngi0.eval a₀ := by
    dsimp only [Ngi0]
    simp only [PosPoly.eval_add, PosPoly.eval_smulPos, PosPoly.eval_mul, PosPoly.eval_const]
    have h1 := Np3.eval_nonneg ha0.le; have h2 := Nadm.eval_nonneg ha0.le
    have h3 : 0 ≤ max N_fg 1 := le_trans zero_le_one (le_max_right _ _)
    nlinarith only [h1, h2, h3]
  have hNgi_ge_8N2 : 8 * Nadm.eval a₀ ^ 2 ≤ Ngi0.eval a₀ := by
    dsimp only [Ngi0]
    simp only [PosPoly.eval_add, PosPoly.eval_smulPos, PosPoly.eval_mul, PosPoly.eval_const]
    have h1 := Np3.eval_nonneg ha0.le; have h2 := Nadm.eval_nonneg ha0.le
    have h3 : 0 ≤ max N_fg 1 := le_trans zero_le_one (le_max_right _ _)
    nlinarith only [h1, h2, h3]
  have hNgi_ge_24 : 24 * (1 + Np0.eval a₀) ^ 3 * Nadm.eval a₀ ^ 2 ≤ Ngi0.eval a₀ := by
    dsimp only [Ngi0, Np3]
    simp only [PosPoly.eval_add, PosPoly.eval_smulPos, PosPoly.eval_mul, PosPoly.eval_pow, PosPoly.eval_const]
    have h1 := Nadm.eval_nonneg ha0.le; have h2 := Np0.eval_nonneg ha0.le
    have h3 : 0 ≤ max N_fg 1 := le_trans zero_le_one (le_max_right _ _)
    have h4 : (Np0.eval a₀ + 1) ^ 3 = (1 + Np0.eval a₀) ^ 3 := by ring
    rw [h4]; nlinarith only [h1, h2, h3]
  have hNgi_ge_1 : 1 ≤ Ngi0.eval a₀ := by
    dsimp only [Ngi0]
    simp only [PosPoly.eval_add, PosPoly.eval_smulPos, PosPoly.eval_mul, PosPoly.eval_const]
    have h1 := Np3.eval_nonneg ha0.le; have h2 := Nadm.eval_nonneg ha0.le
    have h3 : 1 ≤ max N_fg 1 := le_max_right _ _
    nlinarith only [h1, h2, h3]
  have hNgi_ge_Nfg : N_fg ≤ Ngi0.eval a₀ := by
    dsimp only [Ngi0]
    simp only [PosPoly.eval_add, PosPoly.eval_smulPos, PosPoly.eval_mul, PosPoly.eval_const]
    have h1 := Np3.eval_nonneg ha0.le; have h2 := Nadm.eval_nonneg ha0.le
    have h3 : N_fg ≤ max N_fg 1 := le_max_left _ _
    nlinarith only [h1, h2, h3]
  have hNδ0_le : Nδ0.eval a₀ ≤ Nδ.eval a₀ := hNδ a₀ ha0.le
  have hNadm_eps_le_δ : max 1 (Nadm.eval a₀) * epsStar * Δ₀ ≤ δ₀ := by
    have h1 : max 1 (Nadm.eval a₀) ≤ N1.eval a₀ := by
      dsimp only [N1]; rw [PosPoly.eval_add, PosPoly.eval_const]
      exact max_le (by linarith only [Nadm.eval_nonneg ha0.le]) (by linarith only)
    have h2 : max 1 (Nadm.eval a₀) * epsStar ≤ Nδ0.eval a₀ := by
      dsimp only [Nδ0]; simp only [PosPoly.eval_add, PosPoly.eval_smulPos, PosPoly.eval_mul, PosPoly.eval_const]
      have h3 := mul_le_mul h1 hEps hEps_nn (N1.eval_nonneg ha0.le)
      linarith only [h3]
    exact mul_le_mul_of_nonneg_right (h2.trans hNδ0_le) hΔ0.le
  have hδ0_ge_cδ : cδ * β₀ ^ (1 - (ρ : ℝ) / ((ρ : ℝ) - 1)) ≤ δ₀ := by
    have h1 : cδ ≤ Nδ.eval a₀ * M₀.eval a₀ := by
      dsimp only [cδ]
      exact mul_le_mul ((Nδ0.eval_ge_const ha0.le).trans hNδ0_le) (M₀.eval_ge_const ha0.le)
        M₀.pos_zero.le (Nδ.eval_nonneg ha0.le)
    have h2 : δ₀ = Nδ.eval a₀ * M₀.eval a₀ * β₀ ^ (1 - pExp ρ) := by unfold δ₀ Δ₀ deltaScale; ring
    rw [h2]; exact mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hβ0_pos _).le
  -- `z.1 t = 0` for `t ≥ bh₀` (and in fact on an open neighborhood of `bh₀`)
  have hbh_eta : 2 * C.Kf * Real.log P₀ + 2 < etaCoord P₀ bh₀ := by
    rw [etaCoord_cutPoint hP0]
    have h1 : (2 * C.Kf + 2) * Real.log P₀ < C.Kh * Real.log P₀ :=
      mul_lt_mul_of_pos_right C.hKh hlogP_pos
    nlinarith only [h1, hlogP_ge1]
  have hz1_zero_ge_bh : ∀ t ≥ bh₀, z.1 t = 0 := fun t ht => by
    have hη : 2 * C.Kf * Real.log P₀ + 2 ≤ etaCoord P₀ t := by
      have hmono : etaCoord P₀ bh₀ ≤ etaCoord P₀ t := by
        unfold etaCoord; nlinarith only [ht, hP0]
      linarith only [hbh_eta, hmono]
    exact hAdm_hot_fuel t (by linarith only [hbh_ge1, ht]) hη
  -- Rewrite `ys₀` scalar aliases in goal
  dsimp only
  rw [hys_a, hys_P, hys_μ, hys_B, hys_Th, hys_Xi, hys_lam, hys_q]
  simp_rw [hys_yh]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (A) Admissibility, global fuel cap `0 ≤ F ≤ Cbd`, and initial T cap
    refine ⟨hAdm_F0, hAdm_T0, fun τ hτ X => ⟨hctx.nonneg_F τ hτ X, ?_⟩, fun X => ?_⟩
    · exact hctx.sol.fuel_le hν0.le (fun r => by unfold expPow; positivity)
        hAdm_F0.nonneg (fun Y => (hAdm_cap Y).1) τ hτ X
    · rw [← hτ0, hT_init]; exact (hAdm_cap X).2
  · -- (B) Initial cold value & weighted derivatives on `[0, cutPoint (-C.Kc) P₀]`
    intro x hx
    have hx_lt_Xi : x < y₀.Xi ρ C.R := by
      have hx2 : x ≤ 2 := hx.2.trans (hKc_le_xZ.trans hxZ_le2)
      linarith only [hx2, h5_Xc, hXi_ge]
    have hχ1_x : χ (y₀.lam ρ * x) = 1 := by
      have hxR : y₀.lam ρ * x < C.R := by have := (lt_div_iff₀ hlam0).mp hx_lt_Xi; linarith only [this]
      exact hχ.2.2.2.1 _ (by rw [abs_of_nonneg (mul_nonneg hlam0.le hx.1)]; exact hxR.le)
    have hv_eq : ys₀.rawZv ν ρ T x = z.2 x := by rw [hrawZv_eq x hx.1, hχ1_x]; ring
    have hd_nn : 0 ≤ refDepth ν β₀ x := by rw [DynCold.refDepth_eq]; exact hCF.hd0 x
    rcases le_or_gt x xc with hle | hgt
    · have hb := hAdm_cold x ⟨hx.1, hle⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [hv_eq]
        exact hb.1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hEps.trans hNgi_ge_8N) hΔ0.le) (by linarith only [hd_nn]))
      · rcases hx.1.eq_or_lt with rfl | hx_pos
        · rw [deriv_zero_of_even hrawZu_even, abs_zero, mul_zero]
          exact mul_nonneg (mul_nonneg (mul_nonneg (Ngi0.eval_nonneg ha0.le) hCF.hmu.le) hP0.le) hΔ0.le
        · rw [(hraw_eq_z_pos x ⟨hx_pos, hx_lt_Xi⟩).1.deriv_eq]
          exact hb.2.1.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hEps.trans hNgi_ge_8N) hCF.hmu.le) hP0.le) hΔ0.le)
      · rcases hx.1.eq_or_lt with rfl | hx_pos
        · rw [deriv_zero_of_even hrawZv_even, abs_zero, mul_zero]
          exact mul_nonneg (Ngi0.eval_nonneg ha0.le) hΔ0.le
        · rw [(hraw_eq_z_pos x ⟨hx_pos, hx_lt_Xi⟩).2.deriv_eq]
          exact hb.2.2.trans (mul_le_mul_of_nonneg_right (hEps.trans hNgi_ge_8N) hΔ0.le)
    · have hη_le : |etaCoord P₀ x| ≤ C.K * Real.log P₀ := by
        rw [abs_le]
        have hlo : etaCoord P₀ xc ≤ etaCoord P₀ x := by unfold etaCoord; nlinarith only [hgt, hP0]
        have hhi : etaCoord P₀ x ≤ etaCoord P₀ xZ := by
          unfold etaCoord; nlinarith only [hx.2.trans hKc_le_xZ, hP0]
        rw [etaCoord_cutPoint hP0, neg_mul] at hlo
        rw [etaCoord_cutPoint hP0] at hhi
        exact ⟨hlo, hhi⟩
      have hc := hAdm_strip x hx.1 hη_le
      have hx_pos : 0 < x := lt_trans hxc_pos hgt
      have hgwNu_x : gwNu a₀ ν x ≤ 3 * (1 + Np0.eval a₀) ^ 3 * μ₀ := by
        have hmono : gwNu a₀ ν x ≤ gwNu a₀ ν xc := by
          unfold gwNu; apply Real.exp_le_exp.mpr
          have hsq : xc ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hxc_pos.le hgt.le 2
          have : 0 ≤ a₀ / ν := div_nonneg ha0.le hν0.le
          nlinarith only [hsq, this]
        exact hmono.trans hgwNu_xc
      have hgw_x : gw a₀ x ≤ 3 * Np0.eval a₀ / P₀ := by
        have hmono : gw a₀ x ≤ gw a₀ xc := by
          unfold gw; apply Real.exp_le_exp.mpr
          have hsq : xc ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hxc_pos.le hgt.le 2
          nlinarith only [hsq, ha0]
        exact hmono.trans hgw_xc
      refine ⟨?_, ?_, ?_⟩
      · rw [hv_eq]
        have hv_le : |z.2 x| ≤ epsStar * Δ₀ := le_trans (le_add_of_nonneg_left (abs_nonneg _)) hc.1
        exact hv_le.trans ((le_mul_of_one_le_right (mul_nonneg hEps_nn hΔ0.le) (by linarith only [hd_nn])).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hEps.trans hNgi_ge_8N) hΔ0.le)
            (by linarith only [hd_nn])))
      · rw [(hraw_eq_z_pos x ⟨hx_pos, hx_lt_Xi⟩).1.deriv_eq]
        have hμ0 : 0 < μ₀ := hCF.hmu
        have hNp0_nn : 0 ≤ Np0.eval a₀ := Np0.eval_nonneg ha0.le
        have hdu : |deriv z.1 x| ≤ Nadm.eval a₀ * epsStar * P₀ * Δ₀ :=
          le_trans (le_add_of_nonneg_right (abs_nonneg _)) hc.2
        calc gwNu a₀ ν x * |deriv z.1 x|
            ≤ (3 * (1 + Np0.eval a₀) ^ 3 * μ₀) * (Nadm.eval a₀ * epsStar * P₀ * Δ₀) :=
              mul_le_mul hgwNu_x hdu (abs_nonneg _) (by positivity)
          _ ≤ (3 * (1 + Np0.eval a₀) ^ 3 * μ₀) * (Nadm.eval a₀ * (8 * Nadm.eval a₀) * P₀ * Δ₀) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hEps (Nadm.eval_nonneg ha0.le)) hP0.le) hΔ0.le) (by positivity)
          _ = (24 * (1 + Np0.eval a₀) ^ 3 * Nadm.eval a₀ ^ 2) * μ₀ * P₀ * Δ₀ := by ring
          _ ≤ Ngi0.eval a₀ * μ₀ * P₀ * Δ₀ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNgi_ge_24 hμ0.le) hP0.le) hΔ0.le
      · rw [(hraw_eq_z_pos x ⟨hx_pos, hx_lt_Xi⟩).2.deriv_eq]
        have hNp0_nn : 0 ≤ Np0.eval a₀ := Np0.eval_nonneg ha0.le
        have hNadm_nn : 0 ≤ Nadm.eval a₀ := Nadm.eval_nonneg ha0.le
        have hdv : |deriv z.2 x| ≤ Nadm.eval a₀ * epsStar * P₀ * Δ₀ :=
          le_trans (le_add_of_nonneg_left (abs_nonneg _)) hc.2
        have hNp_le3 : 3 * Np0.eval a₀ ≤ 3 * (1 + Np0.eval a₀) ^ 3 := by
          have h1 := Np0.eval_nonneg ha0.le
          have h2 : Np0.eval a₀ ≤ (1 + Np0.eval a₀) ^ 3 :=
            (by linarith only : Np0.eval a₀ ≤ 1 + Np0.eval a₀).trans (le_self_pow₀ (by linarith only [h1]) (by norm_num))
          linarith only [h2]
        calc gw a₀ x * |deriv z.2 x|
            ≤ (3 * Np0.eval a₀ / P₀) * (Nadm.eval a₀ * epsStar * P₀ * Δ₀) :=
              mul_le_mul hgw_x hdv (abs_nonneg _) (by positivity)
          _ = 3 * Np0.eval a₀ * Nadm.eval a₀ * epsStar * Δ₀ := by field_simp [hP0.ne']
          _ ≤ 3 * (1 + Np0.eval a₀) ^ 3 * Nadm.eval a₀ * (8 * Nadm.eval a₀) * Δ₀ := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul
                (mul_le_mul_of_nonneg_right hNp_le3 hNadm_nn) hEps hEps_nn (by positivity)) hΔ0.le
          _ = (24 * (1 + Np0.eval a₀) ^ 3 * Nadm.eval a₀ ^ 2) * Δ₀ := by ring
          _ ≤ Ngi0.eval a₀ * Δ₀ := mul_le_mul_of_nonneg_right hNgi_ge_24 hΔ0.le
  · -- (C) Initial strip derivatives on `stripSet P₀ C.M`
    intro x hx
    have hη_K : |etaCoord P₀ x| ≤ C.K * Real.log P₀ :=
      hx.2.trans (mul_le_mul_of_nonneg_right hM_le_K hlogP_pos.le)
    have hx_le_xZ : x ≤ xZ := by
      have h1 := (abs_le.mp hη_K).2
      unfold etaCoord at h1; unfold xZ cutPoint
      rw [← sub_le_iff_le_add', le_div_iff₀ hP0]; linarith only [h1]
    have hx_lt_Xi : x < y₀.Xi ρ C.R := by linarith only [hx_le_xZ, hxZ_le2, h5_Xc, hXi_ge]
    rcases hx.1.eq_or_lt with rfl | hx_pos
    · rw [deriv_zero_of_even hrawZu_even, deriv_zero_of_even hrawZv_even, abs_zero, add_zero]
      exact mul_nonneg (mul_nonneg (Ngi0.eval_nonneg ha0.le) hP0.le) hΔ0.le
    · rw [(hraw_eq_z_pos x ⟨hx_pos, hx_lt_Xi⟩).1.deriv_eq, (hraw_eq_z_pos x ⟨hx_pos, hx_lt_Xi⟩).2.deriv_eq]
      have hc := (hAdm_strip x hx.1 hη_K).2
      calc |deriv z.1 x| + |deriv z.2 x|
          ≤ Nadm.eval a₀ * epsStar * P₀ * Δ₀ := hc
        _ ≤ Nadm.eval a₀ * (8 * Nadm.eval a₀) * P₀ * Δ₀ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hEps (Nadm.eval_nonneg ha0.le)) hP0.le) hΔ0.le
        _ = (8 * Nadm.eval a₀ ^ 2) * P₀ * Δ₀ := by ring
        _ ≤ Ngi0.eval a₀ * P₀ * Δ₀ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNgi_ge_8N2 hP0.le) hΔ0.le
  · -- (D) Three S1 initial hot derivative bounds
    refine ⟨?_, ?_, ?_⟩
    · -- (D1) `x ∈ Ioo bh₀ (bh₀ + 3 / a₀)`
      intro x hx
      have hx_pos : 0 < x := by linarith only [hbh_ge1, hx.1]
      have hx_lt_Xi : x < y₀.Xi ρ C.R := by
        have h3a : 3 / a₀ ≤ 1 := by rw [div_le_one ha0]; linarith only [ha50]
        linarith only [hx.2, hbh_le_xZ, hxZ_le2, h3a, h5_Xc, hXi_ge]
      rw [(hraw_eq_z_pos x ⟨hx_pos, hx_lt_Xi⟩).2.deriv_eq]
      have hdz : |deriv z.2 x| ≤ Nadm.eval a₀ * epsStar * P₀ * Δ₀ := by
        rcases le_or_gt x xZ with hle | hgt
        · have hη_K : |etaCoord P₀ x| ≤ C.K * Real.log P₀ := by
            rw [abs_le]
            have hlo : etaCoord P₀ xc ≤ etaCoord P₀ x := by
              unfold etaCoord; nlinarith only [hxc_lt1, hbh_ge1, hx.1, hP0]
            have hhi : etaCoord P₀ x ≤ etaCoord P₀ xZ := by unfold etaCoord; nlinarith only [hle, hP0]
            rw [etaCoord_cutPoint hP0, neg_mul] at hlo; rw [etaCoord_cutPoint hP0] at hhi
            exact ⟨hlo, hhi⟩
          exact le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hAdm_strip x hx_pos.le hη_K).2
        · exact (hAdm_hot_T x hgt.le).2
      have h1 : Nadm.eval a₀ * epsStar * Δ₀ ≤ δ₀ := by
        have hm : Nadm.eval a₀ ≤ max 1 (Nadm.eval a₀) := le_max_right _ _
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm hEps_nn) hΔ0.le).trans hNadm_eps_le_δ
      show |deriv z.2 x| ≤ Ngi0.eval a₀ * P₀ * δ₀
      calc |deriv z.2 x| ≤ P₀ * (Nadm.eval a₀ * epsStar * Δ₀) := by linarith only [hdz]
        _ ≤ P₀ * δ₀ := mul_le_mul_of_nonneg_left h1 hP0.le
        _ ≤ Ngi0.eval a₀ * P₀ * δ₀ := by
            have hPδ := mul_pos hP0 hδ0_pos
            nlinarith only [hNgi_ge_1, hPδ]
    · -- (D2) `x ∈ Ioo (bh₀ + 1 / a₀) (4 * y₀.Xi ρ C.R)`
      intro x hx
      have hx1 : bh₀ + 1 / a₀ < x := hx.1
      have hx_pos : 0 < x := by
        have h1a : 0 < 1 / a₀ := by positivity
        linarith only [hbh_ge1, hx1, h1a]
      have h1x_ge1 : 1 ≤ (1 + x) ^ (3 / 2 : ℝ) := Real.one_le_rpow (by linarith only [hx_pos]) (by norm_num)
      rcases lt_or_ge x (y₀.Xi ρ C.R) with hlt | hge
      · rw [(hraw_eq_z_pos x ⟨hx_pos, hlt⟩).2.deriv_eq]
        have hx_far : xZ + (2 * a₀)⁻¹ ≤ x := by linarith only [hxZ_gap, hx1]
        have hdz := hAdm_hot_T_far x hx_far
        have h1 : Nadm.eval a₀ * epsStar * Δ₀ ≤ δ₀ :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right 1 _) hEps_nn) hΔ0.le).trans
            hNadm_eps_le_δ
        show |deriv z.2 x| ≤ Ngi0.eval a₀ * δ₀ * (1 + x) ^ (3 / 2 : ℝ)
        calc |deriv z.2 x| ≤ δ₀ := hdz.trans h1
          _ ≤ Ngi0.eval a₀ * δ₀ := le_mul_of_one_le_left hδ0_pos.le hNgi_ge_1
          _ ≤ Ngi0.eval a₀ * δ₀ * (1 + x) ^ (3 / 2 : ℝ) :=
              le_mul_of_one_le_right (mul_nonneg (Ngi0.eval_nonneg ha0.le) hδ0_pos.le) h1x_ge1
      · -- `x ≥ Ξ₀ > C.Xc + 1`, so `ys₀.rawZv =ᶠ[𝓝 x] baseV0`
        have hx_gt_Xc : C.Xc + 1 < x := by linarith only [hXi_ge, hge]
        have hqΘ : y₀.q * y₀.Theta ρ = (ρ : ℝ) * B₀ := by
          obtain ⟨_, h2, h3⟩ := DynCold.theta_facts hρ hβ0_pos hK0_pos
          have h1 : y₀.q * y₀.Theta ρ = (ρ : ℝ) * (y₀.Theta ρ) ^ (ρ : ℝ) := by
            show y₀.q * y₀.Theta ρ = _
            have hTh0 : 0 < y₀.Theta ρ := (DynCold.theta_facts hρ hβ0_pos hK0_pos).1
            rw [show y₀.q = (ρ : ℝ) * (y₀.Theta ρ) ^ ((ρ : ℝ) - 1) from h2, mul_assoc,
              ← Real.rpow_add_one hTh0.ne', sub_add_cancel]
          have h3' : (y₀.Theta ρ) ^ (ρ : ℝ) = B₀ := h3
          rw [h1, h3']
        have hTh_eq : y₀.Theta ρ = (ρ : ℝ) * B₀ / y₀.q := by
          rw [eq_div_iff hq0.ne']; linarith only [hqΘ]
        have hy0_Wh : y₀.Wh = calW β₀ + 2 * familyH0 Φ.PF β₀ hβ₀ α := rfl
        have hlam_eq : y₀.lam ρ = Real.exp ((calW β₀ + 2 * familyH0 Φ.PF β₀ hβ₀ α - B₀) / 2) := by
          show Real.exp ((calW β₀ - B₀) / 2 + familyH0 Φ.PF β₀ hβ₀ α) = _
          congr 1; ring
        have hev_base : ys₀.rawZv ν ρ T =ᶠ[𝓝 x]
            baseV0 canonK canonK' χ β₀ ν (calW β₀ + 2 * familyH0 Φ.PF β₀ hβ₀ α)
              y₀.q ((ρ : ℝ) * B₀ / y₀.q) (y₀.lam ρ) := by
          have hmem : Ioi (C.Xc + 1) ∈ 𝓝 x := Ioi_mem_nhds hx_gt_Xc
          filter_upwards [hmem] with t ht
          have ht1 : C.Xc + 1 < t := ht
          have ht0 : 0 < t := by linarith only [C.hXc_pos, ht1]
          have hz2 : z.2 t = 0 := hAdm_hot_T_zero t ht1.le
          rw [hrawZv_eq t ht0.le, hz2, mul_zero, zero_add]
          unfold baseV0 baseT0
          rw [abs_of_pos (mul_pos hlam0 ht0), mul_div_cancel_left₀ _ hlam0.ne', ← hTh_eq]
          have hw_eq : asmW canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) t = profW ν β₀ t := by
            show _ = asmW canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) |t|
            rw [abs_of_pos ht0]
          rw [hw_eq, ← hy0_Wh]
          have hyh_def : y₀.yh ν t = profW ν β₀ t - y₀.Wh := rfl
          rw [hyh_def]; field_simp [hq0.ne']; ring
        have htv := (htv_wide β₀ hb_tv ν hνI B₀ hB0_ge_β (familyH0 Φ.PF β₀ hβ₀ α) (abs_le.mp hh0_le1)
          δ₀ hδ0_ge_cδ y₀.q hq0).2 x (by
            have hXi_eq : y₀.Xi ρ C.R = C.R / Real.exp ((calW β₀ + 2 * familyH0 Φ.PF β₀ hβ₀ α - B₀) / 2) := by
              show C.R / y₀.lam ρ = _; rw [hlam_eq]
            rw [← hXi_eq]; exact ⟨hge, hx.2.le⟩)
        obtain ⟨d, hd, hdb⟩ := htv
        rw [hev_base.deriv_eq, hlam_eq, hd.deriv]
        show |d| ≤ Ngi0.eval a₀ * δ₀ * (1 + x) ^ (3 / 2 : ℝ)
        exact hdb.trans (by
          have : 0 ≤ δ₀ * (1 + x) ^ (3 / 2 : ℝ) := by positivity
          nlinarith only [hNgi_ge_1, this])
    · -- (D3) `x ∈ Ioo bh₀ (4 * y₀.Xi ρ C.R)`
      intro x hx
      have hx1 : bh₀ < x := hx.1
      have hx0 : 0 < x := by linarith only [hbh_ge1, hx1]
      have hlam_eq : y₀.lam ρ = Real.exp ((calW β₀ + 2 * familyH0 Φ.PF β₀ hβ₀ α - B₀) / 2) := by
        show Real.exp ((calW β₀ - B₀) / 2 + familyH0 Φ.PF β₀ hβ₀ α) = _
        congr 1; ring
      have hev_fuel : ys₀.fullFuel ν ρ F =ᶠ[𝓝 x]
          fun t => χ (Real.exp ((calW β₀ + 2 * familyH0 Φ.PF β₀ hβ₀ α - B₀) / 2) * t) *
            asmF canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) t := by
        filter_upwards [Ioi_mem_nhds hx1] with t ht
        have ht1 : bh₀ < t := ht
        have ht0 : 0 < t := by linarith only [hbh_ge1, ht1]
        rw [hfull_eq t ht0.le, hz1_zero_ge_bh t ht1.le, add_zero, hlam_eq]
        show χ _ * asmF canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) |t| = _
        rw [abs_of_pos ht0]
      have hbh_hfi : bh₀ = hfiCut canonK canonK' C.Kh β₀ ν := rfl
      have hx_mem : x ∈ Icc (hfiCut canonK canonK' C.Kh β₀ ν)
          (4 * C.R / Real.exp ((calW β₀ + 2 * familyH0 Φ.PF β₀ hβ₀ α - B₀) / 2)) := by
        rw [← hbh_hfi, ← hlam_eq, show 4 * C.R / y₀.lam ρ = 4 * y₀.Xi ρ C.R by show _ = 4 * (C.R / y₀.lam ρ); ring]
        exact ⟨hx.1.le, hx.2.le⟩
      have hB_fg : B_fg ≤ B₀ := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hB0_ge_req
      obtain ⟨hd, hdb⟩ := hfg_wide β₀ hb_fg ν hνI B₀ hB_fg hcalW_B (familyH0 Φ.PF β₀ hβ₀ α)
        (abs_le.mp hh0_le1) δ₀ hδ0_ge_cδ x hx_mem
      rw [hev_fuel.deriv_eq, hd.deriv]
      have hbar_eq : hfiBar canonK canonK' (ρ : ℝ) B₀ (calW β₀ + 2 * familyH0 Φ.PF β₀ hβ₀ α)
          Cstar C.Jf δ₀ C.Kh β₀ ν x =
          Cstar * a₀ * δ₀ ^ 2 * P₀ ^ (-C.Jf) *
            (profEvalE ν β₀ x * Real.exp (lawQB ρ B₀ (y₀.yh ν x)))⁻¹ * √(bh₀ / x) := by
        unfold hfiBar hfiE0 hfQ
        have hw_eq : asmW canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x = profW ν β₀ x := by
          show _ = asmW canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) |x|; rw [abs_of_pos hx0]
        rw [hw_eq, Real.rpow_natCast, div_eq_mul_inv]
        rfl
      rw [hbar_eq] at hdb
      have hdb' : |exp ((calW β₀ + 2 * familyH0 Φ.PF β₀ hβ₀ α - B₀) / 2) *
            deriv χ (exp ((calW β₀ + 2 * familyH0 Φ.PF β₀ hβ₀ α - B₀) / 2) * x) *
              asmF canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x +
            χ (exp ((calW β₀ + 2 * familyH0 Φ.PF β₀ hβ₀ α - B₀) / 2) * x) *
              asmF' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x| ≤
          N_fg * (P₀ + a₀ * x) *
            (Cstar * a₀ * δ₀ ^ 2 * P₀ ^ (-C.Jf) *
              (profEvalE ν β₀ x * Real.exp (lawQB ρ B₀ (y₀.yh ν x)))⁻¹ * √(bh₀ / x)) := hdb
      have hfac_nn : 0 ≤ (P₀ + a₀ * x) * (Cstar * a₀ * δ₀ ^ 2 * P₀ ^ (-C.Jf) *
          (profEvalE ν β₀ x * Real.exp (lawQB ρ B₀ (y₀.yh ν x)))⁻¹ * √(bh₀ / x)) := by
        have hE0_pos : 0 < profEvalE ν β₀ x * Real.exp (lawQB ρ B₀ (y₀.yh ν x)) :=
          mul_pos (Real.exp_pos _) (Real.exp_pos _)
        positivity
      show _ ≤ Ngi0.eval a₀ * (P₀ + a₀ * x) *
        (Cstar * a₀ * δ₀ ^ 2 * P₀ ^ (-C.Jf) *
          (profEvalE ν β₀ x * Real.exp (lawQB ρ B₀ (y₀.yh ν x)))⁻¹ * √(bh₀ / x))
      refine hdb'.trans ?_
      have hfac2_nn : 0 ≤ Cstar * a₀ * δ₀ ^ 2 * P₀ ^ (-C.Jf) *
          (profEvalE ν β₀ x * Real.exp (lawQB ρ B₀ (y₀.yh ν x)))⁻¹ * √(bh₀ / x) := by
        have hE0_pos : 0 < profEvalE ν β₀ x * Real.exp (lawQB ρ B₀ (y₀.yh ν x)) :=
          mul_pos (Real.exp_pos _) (Real.exp_pos _)
        positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNgi_ge_Nfg (by positivity)) hfac2_nn
  · -- (E) Initial comparisons for `(R4)`, `(R5)`, `(R6)`, `(R7)`
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- (E1) `0 ≤ fullFuel ≤ 2 * profF` on `[0, Ξ₀)`
      intro x hx
      have hχ1 : χ (y₀.lam ρ * x) = 1 := by
        have hxR : y₀.lam ρ * x < C.R := by have := (lt_div_iff₀ hlam0).mp hx.2; linarith only [this]
        exact hχ.2.2.2.1 _ (by rw [abs_of_nonneg (mul_nonneg hlam0.le hx.1)]; exact hxR.le)
      rw [hfull_eq x hx.1, hχ1, one_mul]
      have hf_nn : 0 ≤ profF ν β₀ x := by
        have hdom := h_base_dom ρ χ hχ.2.2.1 β₀ K₀ (familyH0 Φ.PF β₀ hβ₀ α) hb_dom hK0_pos x
        have h0 := hdom.1; have h1 := hdom.2
        linarith only [h0, h1]
      rcases le_or_gt (etaCoord P₀ x) (2 * C.Kf * Real.log P₀ + 1) with hle | hgt
      · have ha := hAdm_fuel_mid x hx.1 hle
        exact ⟨by linarith only [ha.1, hf_nn], ha.2⟩
      · rw [hAdm_fuel_zero1 x hx.1 hgt.le, add_zero]
        exact ⟨hf_nn, by linarith only [hf_nn]⟩
    · -- (E2) `0 ≤ fullFuel ≤ Fbar` on `[bh₀, 8 Ξ₀]`
      intro x hx
      have hx0 : 0 < x := by linarith only [hbh_ge1, hx.1]
      have hf_pos : 0 ≤ profF ν β₀ x := by
        have hdom := h_base_dom ρ χ hχ.2.2.1 β₀ K₀ (familyH0 Φ.PF β₀ hβ₀ α) hb_dom hK0_pos x
        linarith only [hdom.1, hdom.2]
      rw [hfull_eq x hx0.le, hz1_zero_ge_bh x hx.1, add_zero]
      refine ⟨mul_nonneg (hχ.2.2.1 _).1 hf_pos, ?_⟩
      have hlam_eq : y₀.lam ρ = Real.exp ((calW β₀ + 2 * familyH0 Φ.PF β₀ hβ₀ α - B₀) / 2) := by
        show Real.exp ((calW β₀ - B₀) / 2 + familyH0 Φ.PF β₀ hβ₀ α) = _; congr 1; ring
      have hB_f1 : B_f1 ≤ B₀ := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hB0_ge_req
      have hx_mem : x ∈ Icc (hfiCut canonK canonK' C.Kh β₀ ν)
          (8 * C.R / Real.exp ((calW β₀ + 2 * familyH0 Φ.PF β₀ hβ₀ α - B₀) / 2)) := by
        rw [← hlam_eq, show 8 * C.R / y₀.lam ρ = 8 * y₀.Xi ρ C.R by show _ = 8 * (C.R / y₀.lam ρ); ring]
        exact hx
      have hmain := (hf_wide β₀ hb_f1 ν hνI).2 B₀ hB_f1 (familyH0 Φ.PF β₀ hβ₀ α) (abs_le.mp hh0_le1)
        δ₀ hδ0_ge_cδ (fun t => χ (y₀.lam ρ * t) * profF ν β₀ t) (fun t ht => by
          have ht1 : 1 ≤ t := (hf_wide β₀ hb_f1 ν hνI).1.1.trans ht.1
          have ht_fnn : 0 ≤ profF ν β₀ t := by
            have hdom := h_base_dom ρ χ hχ.2.2.1 β₀ K₀ (familyH0 Φ.PF β₀ hβ₀ α) hb_dom hK0_pos t
            linarith only [hdom.1, hdom.2]
          refine ⟨mul_nonneg (hχ.2.2.1 _).1 ht_fnn, ?_⟩
          have h1 : χ (y₀.lam ρ * t) * profF ν β₀ t ≤ profF ν β₀ t := by
            nlinarith only [(hχ.2.2.1 (y₀.lam ρ * t)).2, ht_fnn]
          have h2 : profF ν β₀ t = asmF canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) t := by
            show asmF canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) |t| = _
            rw [abs_of_nonneg (by linarith only [ht1])]
          rw [pow_zero, one_mul, one_mul, ← h2]; exact h1) x hx_mem
      have hbar_eq : hfiBar canonK canonK' (ρ : ℝ) B₀ (calW β₀ + 2 * familyH0 Φ.PF β₀ hβ₀ α)
          Cstar C.Jf δ₀ C.Kh β₀ ν x =
          Cstar * a₀ * δ₀ ^ 2 * P₀ ^ (-C.Jf) *
            (profEvalE ν β₀ x * Real.exp (lawQB ρ B₀ (y₀.yh ν x)))⁻¹ * √(bh₀ / x) := by
        unfold hfiBar hfiE0 hfQ
        have hw_eq : asmW canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x = profW ν β₀ x := by
          show _ = asmW canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) |x|; rw [abs_of_pos hx0]
        rw [hw_eq, Real.rpow_natCast, div_eq_mul_inv]; rfl
      rwa [hbar_eq] at hmain
    · -- (E3) Initial upper barrier `(R6)` at `flatEll C.R`
      intro X hX
      have hX0 : 0 ≤ X := le_trans (mul_nonneg hlam0.le (by linarith only [hbh_ge1])) hX
      rcases lt_or_ge X (y₀.lam ρ * (C.Xc + 1)) with hlt | hge
      · have hX_le_R : X ≤ C.R := by
          have : y₀.lam ρ * (C.Xc + 1) ≤ y₀.lam ρ * y₀.Xi ρ C.R :=
            mul_le_mul_of_nonneg_left (by linarith only [hXi_ge]) hlam0.le
          have hXi_mul : y₀.lam ρ * y₀.Xi ρ C.R = C.R := by
            show y₀.lam ρ * (C.R / y₀.lam ρ) = C.R; field_simp [hlam0.ne']
          linarith only [hlt, this, hXi_mul]
        have hell : flatEll C.R X = X := flatEll_of_le C.hR_pos (by linarith only [hX_le_R, C.hR_pos])
        rw [hell]
        set x := X / y₀.lam ρ
        have hxbh : bh₀ ≤ x := (le_div_iff₀ hlam0).mpr (by linarith only [hX])
        have hx0 : 0 < x := by linarith only [hbh_ge1, hxbh]
        have hχ1 : χ X = 1 := hχ.2.2.2.1 X (by rw [abs_of_nonneg hX0]; exact hX_le_R)
        rw [← hτ0, hT_init]
        unfold familyT0; dsimp only
        rw [hχ1, one_mul, abs_of_nonneg hX0]
        have hz2_le : |z.2 x| ≤ δ₀ := by
          rcases le_or_gt x xZ with hxle | hxgt
          · have hη_K : |etaCoord P₀ x| ≤ C.K * Real.log P₀ := by
              rw [abs_le]
              have hlo : etaCoord P₀ xc ≤ etaCoord P₀ x := by
                unfold etaCoord; nlinarith only [hxc_lt1, hbh_ge1, hxbh, hP0]
              have hhi : etaCoord P₀ x ≤ etaCoord P₀ xZ := by unfold etaCoord; nlinarith only [hxle, hP0]
              rw [etaCoord_cutPoint hP0, neg_mul] at hlo; rw [etaCoord_cutPoint hP0] at hhi
              exact ⟨hlo, hhi⟩
            have hc := (hAdm_strip x hx0.le hη_K).1
            have hme : epsStar ≤ max 1 (Nadm.eval a₀) * epsStar := by
              simpa [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 (Nadm.eval a₀)) hEps_nn
            exact (le_trans (le_add_of_nonneg_left (abs_nonneg _)) hc).trans
              ((mul_le_mul_of_nonneg_right hme hΔ0.le).trans hNadm_eps_le_δ)
          · have he := (hAdm_hot_T x hxgt.le).1
            exact he.trans
              ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right 1 _) hEps_nn) hΔ0.le).trans
                hNadm_eps_le_δ)
        have hbar := (initial_barriers hδ0_pos.le (by linarith only [hbh_ge1]) hxbh hCminus).1
        have h2 : z.2 x ≤ δ₀ * (2 - √(bh₀ / x)) := (le_abs_self _).trans (hz2_le.trans hbar)
        have h3 : (y₀.yh ν x + z.2 x) / y₀.q ≤ (y₀.yh ν x + δ₀ * (2 - √(bh₀ / x))) / y₀.q :=
          div_le_div_of_nonneg_right (by linarith only [h2]) hq0.le
        linarith only [h3]
      · -- `X ≥ λ₀ (C.Xc + 1)`: `z.2 = 0`, so `T₀ X = baseT0Fn X`
        have hx_ge : C.Xc + 1 ≤ |X| / y₀.lam ρ := by
          rw [abs_of_nonneg hX0, le_div_iff₀ hlam0]; linarith only [hge]
        have hz2 : z.2 (|X| / y₀.lam ρ) = 0 := hAdm_hot_T_zero _ hx_ge
        have hT_eq_base : T 0 X = baseT0Fn ν ρ χ β₀ K₀ (familyH0 Φ.PF β₀ hβ₀ α) X := by
          rw [← hτ0, hT_init]; unfold familyT0 baseT0Fn; dsimp only
          rw [show initStateOfAlpha Φ.PF β₀ K₀ hβ₀ α = y₀ from rfl, hz2, add_zero]; rfl
        rw [hT_eq_base]
        have hbase := (h_base_init β₀ K₀ (familyH0 Φ.PF β₀ hβ₀ α) hb_hi hKlo hKhi hh0_Nh).2.2.2.2.1 X hX
        set z_ell := flatEll C.R X / y₀.lam ρ
        have hz_ge_bh : bh₀ ≤ z_ell := by
          dsimp only [z_ell]
          rw [le_div_iff₀ hlam0]
          have hX' : y₀.lam ρ * bh₀ ≤ X := hX
          have h4R_ge : y₀.lam ρ * bh₀ ≤ 4 * C.R := by
            have hXi_mul : y₀.lam ρ * y₀.Xi ρ C.R = C.R := by
              show y₀.lam ρ * (C.R / y₀.lam ρ) = C.R; field_simp [hlam0.ne']
            have hbh_lt : bh₀ ≤ y₀.Xi ρ C.R := by linarith only [hbh_le_xZ, hxZ_le2, h5_Xc, hXi_ge]
            have := mul_le_mul_of_nonneg_left hbh_lt hlam0.le
            linarith only [this, hXi_mul, C.hR_pos]
          rcases le_or_gt X (4 * C.R) with h4 | h4
          · rw [flatEll_of_le C.hR_pos h4]; linarith only [hX']
          · linarith only [(flatEll_range C.hR_pos h4.le).1, h4R_ge]
        have hfac_pos : 0 ≤ 2 - √(bh₀ / z_ell) := by
          have hz0 : 0 < z_ell := by linarith only [hbh_ge1, hz_ge_bh]
          have hsq : √(bh₀ / z_ell) ≤ 1 := by
            rw [Real.sqrt_le_one]; exact (div_le_one hz0).mpr hz_ge_bh
          linarith only [hsq]
        have hδ_mono : Nδ0.eval a₀ * Δ₀ ≤ δ₀ := mul_le_mul_of_nonneg_right hNδ0_le hΔ0.le
        have hstep : (y₀.yh ν z_ell + Nδ0.eval a₀ * Δ₀ * (2 - √(bh₀ / z_ell))) / y₀.q ≤
            (y₀.yh ν z_ell + δ₀ * (2 - √(bh₀ / z_ell))) / y₀.q :=
          div_le_div_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_right hδ_mono hfac_pos)) hq0.le
        exact hbase.trans (add_le_add le_rfl hstep)
    · -- (E4) Initial lower barrier `(R7)` on `[bh₀, 4 Ξ₀]`
      intro x hx
      have hx0 : 0 < x := by linarith only [hbh_ge1, hx.1]
      rcases le_or_gt x (C.Xc + 1) with hle | hgt
      · have hx_lt_Xi : x < y₀.Xi ρ C.R := by linarith only [hle, hXi_ge]
        have hχ1 : χ (y₀.lam ρ * x) = 1 := by
          have hxR : y₀.lam ρ * x < C.R := by have := (lt_div_iff₀ hlam0).mp hx_lt_Xi; linarith only [this]
          exact hχ.2.2.2.1 _ (by rw [abs_of_pos (mul_pos hlam0 hx0)]; exact hxR.le)
        rw [hrawZv_eq x hx0.le, hχ1, one_mul, sub_self, zero_mul, add_zero]
        have hz2_le : |z.2 x| ≤ δ₀ := by
          rcases le_or_gt x xZ with hxle | hxgt
          · have hη_K : |etaCoord P₀ x| ≤ C.K * Real.log P₀ := by
              rw [abs_le]
              have hlo : etaCoord P₀ xc ≤ etaCoord P₀ x := by
                unfold etaCoord; nlinarith only [hxc_lt1, hbh_ge1, hx.1, hP0]
              have hhi : etaCoord P₀ x ≤ etaCoord P₀ xZ := by unfold etaCoord; nlinarith only [hxle, hP0]
              rw [etaCoord_cutPoint hP0, neg_mul] at hlo; rw [etaCoord_cutPoint hP0] at hhi
              exact ⟨hlo, hhi⟩
            have hc := (hAdm_strip x hx0.le hη_K).1
            have hme : epsStar ≤ max 1 (Nadm.eval a₀) * epsStar := by
              simpa [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 (Nadm.eval a₀)) hEps_nn
            exact (le_trans (le_add_of_nonneg_left (abs_nonneg _)) hc).trans
              ((mul_le_mul_of_nonneg_right hme hΔ0.le).trans hNadm_eps_le_δ)
          · have he := (hAdm_hot_T x hxgt.le).1
            exact he.trans
              ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right 1 _) hEps_nn) hΔ0.le).trans
                hNadm_eps_le_δ)
        have hbar := (initial_barriers hδ0_pos.le (by linarith only [hbh_ge1]) hx.1 hCminus).2
        linarith only [(abs_le.mp hz2_le).1, hbar]
      · have hz2 : z.2 x = 0 := hAdm_hot_T_zero x hgt.le
        have hv_eq_base : ys₀.rawZv ν ρ T x =
            y₀.rawZv ν ρ (fun _ X => baseT0Fn ν ρ χ β₀ K₀ (familyH0 Φ.PF β₀ hβ₀ α) X) x := by
          rw [hrawZv_eq x hx0.le, hz2, mul_zero, zero_add]
          exact (DynCold.base_rawZv hq0.ne' x).symm
        rw [hv_eq_base]
        have hbase : -(Cminus * (Nδ0.eval a₀ * Δ₀) * √(x / bh₀)) ≤
            y₀.rawZv ν ρ (fun _ X => baseT0Fn ν ρ χ β₀ K₀ (familyH0 Φ.PF β₀ hβ₀ α) X) x :=
          (h_base_init β₀ K₀ (familyH0 Φ.PF β₀ hβ₀ α) hb_hi hKlo hKhi hh0_Nh).2.2.2.2.2.1 x hx
        have hδ_mono : Nδ0.eval a₀ * Δ₀ ≤ δ₀ := mul_le_mul_of_nonneg_right hNδ0_le hΔ0.le
        have hmul : Cminus * (Nδ0.eval a₀ * Δ₀) * √(x / bh₀) ≤ Cminus * δ₀ * √(x / bh₀) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_mono (by linarith only [hCminus]))
            (Real.sqrt_nonneg _)
        show -(Cminus * δ₀ * √(x / bh₀)) ≤ _
        linarith only [hbase, hmul]

end ThermoBlowup.Dyn.Final.C
