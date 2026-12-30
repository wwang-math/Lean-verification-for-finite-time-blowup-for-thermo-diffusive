/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track S (Part 3b0): Unconditional `sigmaDotFn` Bound (`Need.central_row_bounds` (2), N9)

Proves `sigmaDotFn_bound_final`:
  `|sigmaDotFn Φ.PF β u v| ≤ (N.eval a / P) * x2Norm a u v`
for all `u, v ∈ L²(ouMeasure a)` (`MemLp`) and all `β ≥ β₀`, via the fixed-space rank-two
identification `Canon.sigmaDom ... β₀ ... t U₀ = (Φ.PF.five t ht).sigmaFn u v` on `Ico β₀ (β₀ + δ')`
(`a₀ ≤ a(t)`), `Canon5.pinmodesv4_sigma_canon`, and `Φ.modes : SmoothModes Φ.PF Φ.lam`.
-/
import ThermoBlowup.FinalFamily
import ThermoBlowup.DynVIIA8
import ThermoBlowup.Canon5
import ThermoBlowup.ExactModes
import ThermoBlowup.RegKappa
import ThermoBlowup.FinS1c

open Real Set Filter Topology MeasureTheory Metric Complex
open scoped Real ContDiff ComplexConjugate

namespace ThermoBlowup.Dyn.Final.S

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Modes ThermoBlowup.Exact ThermoBlowup.Reg
open ThermoBlowup.Canon ThermoBlowup.Wave2

/-! ### 1. Helper lemmas: `MemLp` monotonicity in `a`, `‖toX2‖ ≤ x2Norm`, and `Canon.pinDom` on `colIn` -/

/-- If `a₀ ≤ a₁`, then `L²(ouMeasure a₀) ⊆ L²(ouMeasure a₁)` (since `gw a₁ x ≤ gw a₀ x`). -/
lemma memLp_ouMeasure_mono {a₀ a₁ : ℝ} (hle : a₀ ≤ a₁) {f : ℝ → ℂ}
    (hf : MemLp f 2 (ouMeasure a₀)) : MemLp f 2 (ouMeasure a₁) := by
  have hmeas : AEStronglyMeasurable f (ouMeasure a₁) :=
    hf.aestronglyMeasurable.mono_ac (ouMeasure_ac' a₁ |>.trans (ouMeasure_ac a₀))
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  have h0 : Integrable (fun x => ‖f x‖ ^ 2) (ouMeasure a₀) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hle_m : ouMeasure a₁ ≤ ouMeasure a₀ := by
    unfold ouMeasure
    refine MeasureTheory.withDensity_mono ?_
    filter_upwards with x
    exact ENNReal.ofReal_le_ofReal (by
      rw [ouW_eq_gw, ouW_eq_gw]
      unfold gw
      apply Real.exp_le_exp.mpr
      have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
      nlinarith only [hle, hx2])
  exact h0.mono_measure hle_m

/-- `‖(toLpOU a u, toLpOU a v)‖ ≤ x2Norm a u v` for real `L²(ouMeasure a)` functions. -/
lemma norm_toX2_le_x2Norm {a : ℝ} (ha : 0 < a) {u v : ℝ → ℝ}
    (hu : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a))
    (hv : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a)) :
    ‖(R10.toLpOU a (fun x => (u x : ℂ)), R10.toLpOU a (fun x => (v x : ℂ)))‖ ≤ x2Norm a u v := by
  have hsq : ∀ (g : ℝ → ℝ) (hg : MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a)),
      IntegrableOn (fun x => g x ^ 2 * gw a x) (Ioi 0) ∧
      ‖R10.toLpOU a (fun x => (g x : ℂ))‖ ^ 2 = ∫ x in Ioi (0 : ℝ), g x ^ 2 * gw a x := by
    intro g hg
    have hint_ou : Integrable (fun x => ‖(g x : ℂ)‖ ^ 2) (ouMeasure a) :=
      (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
    have hint_real : Integrable (fun x => g x ^ 2) (ouMeasure a) := by
      refine hint_ou.congr (Eventually.of_forall fun x => ?_)
      dsimp only; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hint_Ioi : IntegrableOn (fun x => g x ^ 2 * gw a x) (Ioi 0) := by
      refine (integrableOn_ouW_mul ha hint_real).congr_fun (fun x _ => ?_) measurableSet_Ioi
      dsimp only; rw [ouW_eq_gw, mul_comm]
    refine ⟨hint_Ioi, ?_⟩
    have hn : ‖R10.toLpOU a (fun x => (g x : ℂ))‖ ^ 2 = ∫ x, ‖(g x : ℂ)‖ ^ 2 ∂(ouMeasure a) := by
      have h1 : (inner ℂ (R10.toLpOU a (fun x => (g x : ℂ)))
          (R10.toLpOU a (fun x => (g x : ℂ)))).re = ‖R10.toLpOU a (fun x => (g x : ℂ))‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
        exact Complex.ofReal_re _
      have h2 : (inner ℂ (R10.toLpOU a (fun x => (g x : ℂ)))
          (R10.toLpOU a (fun x => (g x : ℂ)))).re =
          ∫ x, ‖(g x : ℂ)‖ ^ 2 ∂(ouMeasure a) := by
        rw [L2.inner_def]
        have hae : (fun x => inner ℂ ((R10.toLpOU a (fun x => (g x : ℂ)) : HSpace a) x)
            ((R10.toLpOU a (fun x => (g x : ℂ)) : HSpace a) x)) =ᵐ[ouMeasure a]
            fun x => ((‖(g x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
          filter_upwards [R10.toLpOU_coeFn_of_memLp hg] with x hx
          rw [hx, RCLike.inner_apply, Complex.mul_conj', Complex.ofReal_pow]
        rw [integral_congr_ae hae]
        have hof := Complex.ofRealCLM.integral_comp_comm hint_ou
        simpa [Complex.ofRealCLM_apply] using congrArg Complex.re hof
      linarith only [h1, h2]
    rw [hn]
    have heq_ou : (∫ x, ‖(g x : ℂ)‖ ^ 2 ∂(ouMeasure a)) = ∫ x, g x ^ 2 ∂(ouMeasure a) :=
      integral_congr_ae (Eventually.of_forall fun x => by
        dsimp only; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs])
    rw [heq_ou, integral_ouMeasure_real]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [ouW_eq_gw, mul_comm]
  obtain ⟨hiu, hnu⟩ := hsq u hu
  obtain ⟨hiv, hnv⟩ := hsq v hv
  have hadd : (∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x) =
      ‖R10.toLpOU a (fun x => (u x : ℂ))‖ ^ 2 + ‖R10.toLpOU a (fun x => (v x : ℂ))‖ ^ 2 := by
    rw [hnu, hnv, ← integral_add hiu hiv]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
  unfold x2Norm
  rw [hadd, Prod.norm_def]
  apply max_le
  · calc ‖R10.toLpOU a (fun x => (u x : ℂ))‖
        = √(‖R10.toLpOU a (fun x => (u x : ℂ))‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √(‖R10.toLpOU a (fun x => (u x : ℂ))‖ ^ 2 + ‖R10.toLpOU a (fun x => (v x : ℂ))‖ ^ 2) :=
          Real.sqrt_le_sqrt (by linarith only [sq_nonneg ‖R10.toLpOU a (fun x => (v x : ℂ))‖])
  · calc ‖R10.toLpOU a (fun x => (v x : ℂ))‖
        = √(‖R10.toLpOU a (fun x => (v x : ℂ))‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √(‖R10.toLpOU a (fun x => (u x : ℂ))‖ ^ 2 + ‖R10.toLpOU a (fun x => (v x : ℂ))‖ ^ 2) :=
          Real.sqrt_le_sqrt (by linarith only [sq_nonneg ‖R10.toLpOU a (fun x => (u x : ℂ))‖])

/-- `Canon.pinDom` evaluated on `colIn S_t i a₀` equals `(S_t.pinCoeff i : ℂ)` for any real mode `i`. -/
private lemma pinDom_colIn_eq_pinCoeff {ν β₀ t : ℝ} {wPin : ℝ → ℝ}
    {Dt : ProfileCoupledData ν t (refA ν t)} (St : FiveModeData ν t (refA ν t) wPin Dt)
    (i : ModeIdx) (ha₀ : 0 < refA ν β₀)
    {u₁ u₂ v₁ v₂ : ℝ → ℝ}
    (h1 : ClassicalNeumann (St.phiU i) u₁ u₂)
    (h2 : ClassicalNeumann (St.phiV i) v₁ v₂)
    (hPt : 0 < refP ν t) (hω : Continuous wPin) (hωs : ∀ η, 1 ≤ |η| → wPin η = 0) :
    Canon.pinDom canonK canonK' wPin ν β₀ t (colIn St i (refA ν β₀)) = (St.pinCoeff i : ℂ) := by
  have hcond : 0 < Canon.Pb canonK canonK' ν t ∧ Continuous wPin ∧ ∀ η, 1 ≤ |η| → wPin η = 0 :=
    ⟨hPt, hω, hωs⟩
  have hdenom : R10.pinNormDenom wPin (Canon.Pb canonK canonK' ν t)
      (asmW' canonK canonK' t ν (mZero canonK canonK' t ν)) =
      R10.pinNormDenom wPin (refP ν t) (profW' ν t) := by
    unfold R10.pinNormDenom pinRaw
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hpos : 0 < x := mem_Ioi.mp hx
    have hW' : profW' ν t x = asmW' canonK canonK' t ν (mZero canonK canonK' t ν) x := by
      unfold profW'
      exact ite_eq_left hpos.le
    dsimp only
    rw [hW']
    rfl
  have hf2 : (colIn St i (refA ν β₀)).2 ∈ formDomain ha₀ :=
    mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp (colIn_mem_dom St i ha₀ h1 h2)).2⟩
  have hraw : R10.pinRawX ha₀ wPin (refP ν t) (colIn St i (refA ν β₀)) =
      R10.pinRawX Dt.ha wPin (refP ν t) (St.phi i : H2Space (refA ν t)) := by
    refine Reg.pinRawC_congr fun x hx => ?_
    rw [(ouRep_colIn St i ha₀ h1 h2 x hx.le).2, (ouRep_phi St i hx.le).2]
  have him : (R10.pinX Dt.ha wPin (refP ν t) (profW' ν t) (St.phi i : H2Space (refA ν t))).im = 0 :=
    pinX_im_zero_of_real Dt.ha fun x hx => (St.hphi_real i x hx).2
  have hre : R10.pinX Dt.ha wPin (refP ν t) (profW' ν t) (St.phi i : H2Space (refA ν t)) =
      (St.pinCoeff i : ℂ) := Complex.ext rfl (by simp [him])
  unfold Canon.pinDom Canon.pinRawDom
  rw [dite_eq_left hcond, hdenom]
  change (((R10.pinNormDenom wPin (refP ν t) (profW' ν t))⁻¹ : ℝ) : ℂ) *
      R10.pinRawCLM (refA ν β₀) wPin (refP ν t) hPt hω hωs (colIn St i (refA ν β₀)) = _
  rw [← R10.pinRawX_eq_pinRawCLM (ha := ha₀) hPt hω hωs hf2, hraw, ← hre]
  unfold R10.pinX
  rw [Complex.ofReal_inv, div_eq_inv_mul]

/-- Abstract rank-1 projection factorization using `Canon1.dual_row_eq_of_eigenrow`:
if `Pi = rieszDom c r t` has rank 1, fixes `Ldom t`-eigenvectors with eigenvalue `lam`, and
`(φ, ψ)` is an eigenpair (`Ldom t φ = lam • φ`, `ψ (Ldom t w) = lam * ψ w`, `ψ φ = 1`), then
`dom0Incl (Pi g) = ψ g • dom0Incl φ` for every `g`. -/
private lemma rieszDom_rank_one_eq_smul {ν β₀ t lam : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a canonK canonK' ν β₀)
    {Pi : H2 (Canon.a canonK canonK' ν β₀) →L[ℂ] dom0Submodule ha₀}
    {φ : dom0Submodule ha₀} {ψ : H2 (Canon.a canonK canonK' ν β₀) →L[ℂ] ℂ}
    {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hres : ∀ z ∈ sphere c r,
      (∀ g, z • dom0Incl ha₀ (Canon.Rdom canonK canonK' ν β₀ hν1 hν2 ha₀ t z g) -
        Canon.Ldom canonK canonK' ν β₀ hν1 hν2 ha₀ t (Canon.Rdom canonK canonK' ν β₀ hν1 hν2 ha₀ t z g) = g) ∧
      (∀ w, Canon.Rdom canonK canonK' ν β₀ hν1 hν2 ha₀ t z
        (z • dom0Incl ha₀ w - Canon.Ldom canonK canonK' ν β₀ hν1 hν2 ha₀ t w) = w))
    (hPi_eq : Pi = Canon.rieszDom canonK canonK' ν β₀ hν1 hν2 ha₀ c r t)
    (hint : CircleIntegrable (fun z => Canon.Rdom canonK canonK' ν β₀ hν1 hν2 ha₀ t z) c r)
    (hin : dist (lam : ℂ) c < r)
    (hrank : Module.finrank ℂ (LinearMap.range
      (((dom0Incl ha₀).comp Pi) : H2 (Canon.a canonK canonK' ν β₀) →ₗ[ℂ] H2 (Canon.a canonK canonK' ν β₀))) = 1)
    (hfix : ∀ w : dom0Submodule ha₀,
      Canon.Ldom canonK canonK' ν β₀ hν1 hν2 ha₀ t w = (lam : ℂ) • dom0Incl ha₀ w →
        Pi (dom0Incl ha₀ w) = w)
    (hφ_eig : Canon.Ldom canonK canonK' ν β₀ hν1 hν2 ha₀ t φ = (lam : ℂ) • dom0Incl ha₀ φ)
    (hψ_eig : ∀ w : dom0Submodule ha₀,
      ψ (Canon.Ldom canonK canonK' ν β₀ hν1 hν2 ha₀ t w) = (lam : ℂ) * ψ (dom0Incl ha₀ w))
    (hψ_1 : ψ (dom0Incl ha₀ φ) = 1) :
    ∀ g : H2 (Canon.a canonK canonK' ν β₀), dom0Incl ha₀ (Pi g) = ψ g • dom0Incl ha₀ φ := by
  let P := (dom0Incl ha₀).comp Pi
  let V := LinearMap.range (P : H2 (Canon.a canonK canonK' ν β₀) →ₗ[ℂ] H2 (Canon.a canonK canonK' ν β₀))
  have hφ_V : dom0Incl ha₀ φ ∈ V := ⟨dom0Incl ha₀ φ, by
    change dom0Incl ha₀ (Pi (dom0Incl ha₀ φ)) = dom0Incl ha₀ φ
    rw [hfix φ hφ_eig]⟩
  have hφ_ne : dom0Incl ha₀ φ ≠ 0 := by
    intro h0; rw [h0, map_zero] at hψ_1; exact zero_ne_one hψ_1
  have hneV : (⟨dom0Incl ha₀ φ, hφ_V⟩ : V) ≠ 0 := fun h0 => hφ_ne (congrArg Subtype.val h0)
  have hfac_raw : ∀ g, dom0Incl ha₀ (Pi g) = (ψ.comp P) g • dom0Incl ha₀ φ := by
    intro g
    have hg_V : dom0Incl ha₀ (Pi g) ∈ V := ⟨g, rfl⟩
    obtain ⟨α, hα⟩ := (finrank_eq_one_iff_of_ne_zero' _ hneV).mp hrank ⟨_, hg_V⟩
    have hval : dom0Incl ha₀ (Pi g) = α • dom0Incl ha₀ φ := (congrArg Subtype.val hα).symm
    have hα_eq : (ψ.comp P) g = α := by
      change ψ (dom0Incl ha₀ (Pi g)) = α
      rw [hval, map_smul, hψ_1, smul_eq_mul, mul_one]
    rw [hα_eq, hval]
  have hdual : ψ.comp P = ψ :=
    dual_row_eq_of_eigenrow hν1 hν2 ha₀ hr hres hPi_eq hint hin hfac_raw hψ_eig hψ_1
  intro g
  rw [hfac_raw g, hdual]

/-! ### 2. Main theorem: `sigmaDotFn_bound_final` (`Need.central_row_bounds` (2), N9) -/

set_option maxHeartbeats 2400000 in
/-- **Unconditional `σ̇` operator bound (`Need.central_row_bounds` part (2), `pinmodesv4:sigma`)**:
for all `β ≥ β₀` and all `u, v ∈ L²(ouMeasure a)`,
`|sigmaDotFn Φ.PF β u v| ≤ (N.eval a / P) * x2Norm a u v`. -/
theorem sigmaDotFn_bound_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    ∃ (N : PosPoly) (β₀ : ℝ), Φ.β₁ ≤ β₀ ∧
      ∀ β (_hβ : Φ.β₁ ≤ β), β₀ ≤ β →
        let a := refA ν β
        let P := refP ν β
        ∀ (u v : ℝ → ℝ),
          MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a) →
          MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a) →
          |sigmaDotFn Φ.PF β u v| ≤ (N.eval a / P) * x2Norm a u v := by
  have hν1 : 1 / 2 ≤ ν := Φ.hν1
  have hν2 : ν < 1 := Φ.hν2
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith only [hν1]
  have hω : Continuous wPin := Φ.hwPin.1.continuous
  have hω' : Continuous (deriv wPin) := Φ.hwPin.1.continuous_deriv (by simp)
  have hωd : ∀ η, HasDerivAt wPin (deriv wPin η) η :=
    fun η => (Φ.hwPin.1.differentiable (by simp) η).hasDerivAt
  have hωs : ∀ η, 1 ≤ |η| → wPin η = 0 := Φ.hwPin.2.1
  have hd₀ : ∫ η, wPin η * deriv innerTheta η ≠ 0 := Φ.hwPin.2.2
  -- (1) Canonical bundles & static spectral identification
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, β_pm, hpm⟩ :=
    Canon.canon_pinmodes_bundle canonColdFamily hν1 hν2 (N₀ := pocketN0) le_rfl (K_strip := 0)
      le_rfl hω hω' hωd hωs hd₀
  obtain ⟨C_σ, D_σ, hC_σ0, β_σ, hσ⟩ :=
    Canon.pinmodesv4_sigma_canon canonColdFamily hν1 hν2 (N₀ := pocketN0) le_rfl hω hω' hωd hωs hd₀
  obtain ⟨_, _, _, _, _, _, β_st, hst⟩ :=
    Canon.canon_central_static_family canonColdFamily hν1 hν2
  obtain ⟨_, _, β_eig, _, heig_c⟩ := Φ.isNamed.named.central.eig
  obtain ⟨β_cl, hcl⟩ := Φ.isNamed.columns_classical
  obtain ⟨β_cf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β_pc1, hpc1⟩ := ProfileC1.assemblev3_theorem canonColdFamily
  have hA_pc1 := (hpc1 ν hνI).1
  have hA_vel_pc1 := (hpc1 ν hνI).2.2.2.2.2.2.2
  let N : PosPoly := (PosPoly.const C_σ hC_σ0).mul
    ((PosPoly.linear 1 1 one_pos zero_le_one).pow D_σ)
  let β_base : ℝ := max (max (max Φ.β₁ (Φ.modes.βs + 1)) (max β_pm β_σ))
    (max (max (β_st + 1) (β_eig + 1)) (max (max (β_cl + 1) (β_cf + 1)) (β_pc1 + 1)))
  refine ⟨N, β_base, (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)),
    fun β₀ hβ₀ hβ_base => ?_⟩
  have hβs_lt : Φ.modes.βs < β₀ := by
    have h1 : Φ.modes.βs + 1 ≤ β₀ := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβ_base
    linarith only [h1]
  have hβ_pm : β_pm ≤ β₀ := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβ_base
  have hβ_σ : β_σ ≤ β₀ := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβ_base
  have hβ_st1 : β_st + 1 ≤ β₀ := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ_base
  have hβ_eig1 : β_eig + 1 ≤ β₀ := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ_base
  have hβ_cl1 : β_cl + 1 ≤ β₀ := ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hβ_base
  have hβ_cf1 : β_cf + 1 ≤ β₀ := ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hβ_base
  have hβ_pc11 : β_pc1 + 1 ≤ β₀ := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hβ_base
  let D₀ := Φ.PF.coupled β₀ hβ₀
  let ha₀ : 0 < Canon.a canonK canonK' ν β₀ := D₀.ha
  let a₀ : ℝ := Canon.a canonK canonK' ν β₀
  let P₀ : ℝ := Canon.Pb canonK canonK' ν β₀
  have hCF₀ := hcf β₀ (by linarith only [hβ_cf1]) ν hνI
  have hβ₀_pos : 0 < β₀ := by linarith only [hCF₀.hβ]
  have ha₀_50 : (50000 : ℝ) ≤ a₀ := hCF₀.ha
  have hP₀_8 : (10 : ℝ) ^ 8 ≤ P₀ := hCF₀.hPb
  have hP₀_pos : 0 < P₀ := by linarith only [hP₀_8]
  -- Unpack `canon_pinmodes_bundle`, `pinmodesv4_sigma_canon`, and static central facts at `β₀`
  obtain ⟨_, δ_pm, M⟩ := hpm β₀ hβ_pm
  obtain ⟨_, δ_σ, hδ_σ, _, _, _, hσ_diff, _, _, _, hσ_bd_Pb, _⟩ := hσ β₀ hβ_σ
  let Pdom := M.hwg.hproj.hdom
  obtain ⟨_, hst₀⟩ := hst β₀ (by linarith only [hβ_st1])
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hdistS₀, _, _, _, habsA₀, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hst₀ ha₀
  -- Operator congruence `Exact.opDom D₀ t = Canon.Ldom ... t` for all `t`
  have hLdom_eq : ∀ t : ℝ, Exact.opDom D₀ t = Canon.Ldom canonK canonK' ν β₀ hν1 hν2.le ha₀ t := fun t =>
    (Canon.Ldom_eq_physOpDom hν1 hν2.le ha₀ D₀.hE_eq D₀.hμ_eq (fun x => congrFun D₀.hF_eq x) t).symm
  -- Eigenvalue identification `Canon.lamS t = Φ.lam .weak t`, `Canon.lamA t = Φ.lam .amp t` for `t ∈ ball β₀ 1`
  have hlam_eq : ∀ t ∈ ball β₀ 1,
      Canon.lamS canonK canonK' ν t = Φ.lam .weak t ∧
      Canon.lamA canonK canonK' ν t = Φ.lam .amp t := by
    intro t ht
    have hdist : |t - β₀| < 1 := by rwa [Metric.mem_ball, Real.dist_eq] at ht
    have ht_st : β_st ≤ t := by linarith only [(abs_lt.mp hdist).1, hβ_st1]
    have ht_eig : β_eig ≤ t := by linarith only [(abs_lt.mp hdist).1, hβ_eig1]
    have ht_cf : β_cf ≤ t := by linarith only [(abs_lt.mp hdist).1, hβ_cf1]
    have hCFt := hcf t ht_cf ν hνI
    have hat_50 : (50000 : ℝ) ≤ Canon.a canonK canonK' ν t := hCFt.ha
    have hat_pos : 0 < Canon.a canonK canonK' ν t := by linarith only [hat_50]
    obtain ⟨_, hst_t⟩ := hst t ht_st
    obtain ⟨hat800, hc_t, _, _, _, _, _, _, _, _,
      hlamS_neg, hlamS_le1, hlamA_pos, hlamA_le1, _,
      _, _, _, _, _, _, _, _, _, _,
      hφS_eig, hφS_hilb, _, _, _, _, hφA_eig, hφA_0, _,
      _, _, _, _, _, _, _, _, _, _, _⟩ := hst_t hat_pos
    obtain ⟨⟨Dt⟩, hlamS_nam_neg, hlamA_nam_pos, _, _, hspec_t⟩ := heig_c t ht_eig
    have hL_t : Dt.linOp = Canon.L canonK canonK' ν t hν1 hν2.le hat_pos := by
      have hc := hc_t
      exact coupledLin_eq_canonL hν1 hν2.le hat_pos Dt.hE_eq Dt.hμ_eq (fun x => congrFun Dt.hF_eq x)
    have hφS_ne : (Canon.phiS canonK canonK' ν t hν1 hν2.le hat_pos : H2 (Canon.a canonK canonK' ν t)) ≠ 0 := by
      intro h0
      rw [h0] at hφS_hilb
      simp only [hilbNormSq, Prod.fst_zero, Prod.snd_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero] at hφS_hilb
      norm_num at hφS_hilb
    have hφA_ne : (Canon.phiA canonK canonK' ν t hν1 hν2.le hat_pos : H2 (Canon.a canonK canonK' ν t)) ≠ 0 := by
      intro h0
      rw [h0, Prod.fst_zero, CentralSp.ouRep_zero hat_pos le_rfl] at hφA_0
      exact zero_ne_one hφA_0
    have hS_not : (Canon.lamS canonK canonK' ν t : ℂ) ∉ nonEig Dt.linOp := by
      intro hmem
      have h1 : Dt.linOp (Canon.phiS canonK canonK' ν t hν1 hν2.le hat_pos) =
          (Canon.lamS canonK canonK' ν t : ℂ) •
            (Canon.phiS canonK canonK' ν t hν1 hν2.le hat_pos : H2 (Canon.a canonK canonK' ν t)) := by
        rw [hL_t]; exact hφS_eig
      exact hφS_ne (hmem (Canon.phiS canonK canonK' ν t hν1 hν2.le hat_pos) h1)
    have hA_not : (Canon.lamA canonK canonK' ν t : ℂ) ∉ nonEig Dt.linOp := by
      intro hmem
      have h1 : Dt.linOp (Canon.phiA canonK canonK' ν t hν1 hν2.le hat_pos) =
          (Canon.lamA canonK canonK' ν t : ℂ) •
            (Canon.phiA canonK canonK' ν t hν1 hν2.le hat_pos : H2 (Canon.a canonK canonK' ν t)) := by
        rw [hL_t]; exact hφA_eig
      exact hφA_ne (hmem (Canon.phiA canonK canonK' ν t hν1 hν2.le hat_pos) h1)
    have hat800' : (800 : ℝ) ≤ refA ν t := hat800
    have hS_or := (hspec_t Dt).1 (Canon.lamS canonK canonK' ν t : ℂ)
      (by rw [Complex.ofReal_re]; linarith only [hlamS_le1, hat800']) |>.mp hS_not
    have hA_or := (hspec_t Dt).1 (Canon.lamA canonK canonK' ν t : ℂ)
      (by rw [Complex.ofReal_re]; linarith only [hlamA_le1, hat800']) |>.mp hA_not
    constructor
    · rcases hS_or with h | h
      · exact Complex.ofReal_injective h
      · exfalso; have := Complex.ofReal_injective h; linarith only [hlamS_neg, hlamA_nam_pos, this]
    · rcases hA_or with h | h
      · exfalso; have := Complex.ofReal_injective h; linarith only [hlamA_pos, hlamS_nam_neg, this]
      · exact Complex.ofReal_injective h
  -- Shrink radius `δ' > 0` so all `SmoothModes` and contour-inclusion properties hold on `ball β₀ δ'`
  have hnhds_pm : ball β₀ δ_pm ∈ 𝓝 β₀ := isOpen_ball.mem_nhds (Metric.mem_ball_self Pdom.hδ)
  have hdistS_ev : ∀ᶠ t in 𝓝 β₀,
      dist (Canon.lamS canonK canonK' ν t : ℂ) (pocketZ0 a₀ ν) < (1 / 4 : ℝ) * ‖pocketZ0 a₀ ν‖ := by
    have hc : ContinuousAt (fun t => dist (Canon.lamS canonK canonK' ν t : ℂ) (pocketZ0 a₀ ν)) β₀ :=
      (Complex.continuous_ofReal.continuousAt.comp (Pdom.hlamS_cd.continuousOn.continuousAt hnhds_pm)).dist
        continuousAt_const
    exact hc.eventually (isOpen_Iio.mem_nhds hdistS₀)
  have hdistA_ev : ∀ᶠ t in 𝓝 β₀,
      dist (Canon.lamA canonK canonK' ν t : ℂ) 0 < 2 * a₀ * pocketN0 / kumG (a₀ / 2) := by
    have hc : ContinuousAt (fun t => dist (Canon.lamA canonK canonK' ν t : ℂ) 0) β₀ :=
      (Complex.continuous_ofReal.continuousAt.comp (Pdom.hlamA_cd.continuousOn.continuousAt hnhds_pm)).dist
        continuousAt_const
    have h0 : dist (Canon.lamA canonK canonK' ν β₀ : ℂ) 0 < 2 * a₀ * pocketN0 / kumG (a₀ / 2) := by
      rwa [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact hc.eventually (isOpen_Iio.mem_nhds h0)
  have hev_all : ∀ᶠ t in 𝓝 β₀,
      t ∈ ball β₀ (min (min δ_pm δ_σ) 1) ∧
      Φ.modes.βs < t ∧
      dist (Canon.lamS canonK canonK' ν t : ℂ) (pocketZ0 a₀ ν) < (1 / 4 : ℝ) * ‖pocketZ0 a₀ ν‖ ∧
      dist (Canon.lamA canonK canonK' ν t : ℂ) 0 < 2 * a₀ * pocketN0 / kumG (a₀ / 2) ∧
      (∀ hbt : Φ.β₁ ≤ t, dom0Incl ha₀ (Φ.modes.Φ .weak β₀ hβ₀ t) =
        (Φ.modes.g .weak t : ℂ) • colIn (Φ.PF.five t hbt) .weak a₀) ∧
      (∀ hbt : Φ.β₁ ≤ t, dom0Incl ha₀ (Φ.modes.Φ .amp β₀ hβ₀ t) =
        (Φ.modes.g .amp t : ℂ) • colIn (Φ.PF.five t hbt) .amp a₀) ∧
      (∀ hbt : Φ.β₁ ≤ t, ∀ (U₀ : H2Space a₀) (U : H2Space (refA ν t)), SameFn U₀ U →
        Φ.modes.Ψ .weak β₀ hβ₀ t U₀ = (Φ.modes.g .weak t : ℂ)⁻¹ * (Φ.PF.five t hbt).psi .weak U) ∧
      (∀ hbt : Φ.β₁ ≤ t, ∀ (U₀ : H2Space a₀) (U : H2Space (refA ν t)), SameFn U₀ U →
        Φ.modes.Ψ .amp β₀ hβ₀ t U₀ = (Φ.modes.g .amp t : ℂ)⁻¹ * (Φ.PF.five t hbt).psi .amp U) ∧
      Exact.opDom D₀ t (Φ.modes.Φ .weak β₀ hβ₀ t) =
        (Φ.lam .weak t : ℂ) • dom0Incl ha₀ (Φ.modes.Φ .weak β₀ hβ₀ t) ∧
      Exact.opDom D₀ t (Φ.modes.Φ .amp β₀ hβ₀ t) =
        (Φ.lam .amp t : ℂ) • dom0Incl ha₀ (Φ.modes.Φ .amp β₀ hβ₀ t) ∧
      (∀ w : dom0Submodule ha₀, Φ.modes.Ψ .weak β₀ hβ₀ t (Exact.opDom D₀ t w) =
        (Φ.lam .weak t : ℂ) * Φ.modes.Ψ .weak β₀ hβ₀ t (dom0Incl ha₀ w)) ∧
      (∀ w : dom0Submodule ha₀, Φ.modes.Ψ .amp β₀ hβ₀ t (Exact.opDom D₀ t w) =
        (Φ.lam .amp t : ℂ) * Φ.modes.Ψ .amp β₀ hβ₀ t (dom0Incl ha₀ w)) := by
    have hball_nhds : ball β₀ (min (min δ_pm δ_σ) 1) ∈ 𝓝 β₀ :=
      isOpen_ball.mem_nhds (Metric.mem_ball_self (lt_min (lt_min Pdom.hδ hδ_σ) one_pos))
    filter_upwards [hball_nhds, Ioi_mem_nhds hβs_lt, hdistS_ev, hdistA_ev,
      Φ.modes.Φ_rep .weak β₀ hβ₀ hβs_lt, Φ.modes.Φ_rep .amp β₀ hβ₀ hβs_lt,
      Φ.modes.Ψ_rep .weak β₀ hβ₀ hβs_lt, Φ.modes.Ψ_rep .amp β₀ hβ₀ hβs_lt,
      Φ.modes.Φ_eig .weak β₀ hβ₀ hβs_lt, Φ.modes.Φ_eig .amp β₀ hβ₀ hβs_lt,
      Φ.modes.Ψ_eig .weak β₀ hβ₀ hβs_lt, Φ.modes.Ψ_eig .amp β₀ hβ₀ hβs_lt] with
      t h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  obtain ⟨δ', hδ', hball'⟩ := Metric.eventually_nhds_iff.mp hev_all
  -- Monotonicity of `refA ν` on `Ici β₀`: `a₀ ≤ refA ν t` for all `t ≥ β₀`
  have ha_mono : ∀ t ≥ β₀, a₀ ≤ refA ν t := by
    intro t ht
    have hmono : MonotoneOn (refA ν) (Icc β₀ t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc β₀ t) ?_ ?_ ?_
      · exact hA_pc1.continuousOn.mono fun s hs => by
          change β_pc1 ≤ s; linarith only [hs.1, hβ_pc11]
      · intro s hs
        rw [interior_Icc] at hs
        exact (hA_pc1.contDiffAt (Ici_mem_nhds (by linarith only [hs.1, hβ_pc11]))).differentiableAt
          one_ne_zero |>.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hs_pc1 : β_pc1 ≤ s := by linarith only [hs.1, hβ_pc11]
        have hs_pos : 0 < s := by linarith only [hs.1, hβ₀_pos]
        have h19 : 19 / 10 ≤ s * deriv (refA ν) s := (hA_vel_pc1 s hs_pc1).2.2.2.2.2.2.2.2.1.1
        have : 0 ≤ s * deriv (refA ν) s := by linarith only [h19]
        exact nonneg_of_mul_nonneg_right this hs_pos
    exact hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  -- Main bound for arbitrary `u, v ∈ L²(ouMeasure a₀)`
  dsimp only
  intro u v hu hv
  let U₀ : H2Space a₀ := (R10.toLpOU a₀ (fun x => (u x : ℂ)), R10.toLpOU a₀ (fun x => (v x : ℂ)))
  let g_phys : ℝ → ℝ := fun t => if h : Φ.β₁ ≤ t then (Φ.PF.five t h).sigmaFn u v else 0
  let σ_fun := Canon.sigmaDom canonK canonK' wPin ν pocketN0 β₀ hν1 hν2.le ha₀
  -- Show `g_phys t = (σ_fun t U₀).re` for all `t ∈ Ico β₀ (β₀ + δ')`
  have heq_right : ∀ t ∈ Ico β₀ (β₀ + δ'), g_phys t = (σ_fun t U₀).re := by
    intro t ht
    have hdt : dist t β₀ < δ' := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith only [ht.1])]; linarith only [ht.2]
    obtain ⟨ht_ball, _, hdistS_t, hdistA_t, hΦw_rep, hΦa_rep, hΨw_rep, hΨa_rep,
      hΦw_eig, hΦa_eig, hΨw_eig, hΨa_eig⟩ := hball' hdt
    have ht_pm : t ∈ ball β₀ δ_pm :=
      Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) ht_ball
    have ht_1 : t ∈ ball β₀ 1 := Metric.ball_subset_ball (min_le_right _ _) ht_ball
    have hbt : Φ.β₁ ≤ t := hβ₀.trans ht.1
    have hdist1 : |t - β₀| < 1 := by rwa [Metric.mem_ball, Real.dist_eq] at ht_1
    have ht_cf : β_cf ≤ t := by linarith only [(abs_lt.mp hdist1).1, hβ_cf1]
    have ht_cl : β_cl ≤ t := by linarith only [(abs_lt.mp hdist1).1, hβ_cl1]
    have hCFt := hcf t ht_cf ν hνI
    have hPt_8 : (10 : ℝ) ^ 8 ≤ refP ν t := hCFt.hPb
    have hPt_pos : 0 < refP ν t := by linarith only [hPt_8]
    obtain ⟨hlamS_eq, hlamA_eq⟩ := hlam_eq t ht_1
    let Dt := Φ.PF.coupled t hbt
    let St := Φ.PF.five t hbt
    have hat_ge : a₀ ≤ refA ν t := ha_mono t ht.1
    have hu_t : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure (refA ν t)) := memLp_ouMeasure_mono hat_ge hu
    have hv_t : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure (refA ν t)) := memLp_ouMeasure_mono hat_ge hv
    let U_t : H2Space (refA ν t) :=
      (R10.toLpOU (refA ν t) (fun x => (u x : ℂ)), R10.toLpOU (refA ν t) (fun x => (v x : ℂ)))
    have hSameU : SameFn U₀ U_t := sameFn_toX2 hu hv hu_t hv_t
    -- `g_i = 1` simplifies `Φ_rep` and `Ψ_rep`
    have hΦw_eq : dom0Incl ha₀ (Φ.modes.Φ .weak β₀ hβ₀ t) = colIn St .weak a₀ := by
      rw [hΦw_rep hbt, Φ.modes_g .weak t, Complex.ofReal_one, one_smul]
    have hΦa_eq : dom0Incl ha₀ (Φ.modes.Φ .amp β₀ hβ₀ t) = colIn St .amp a₀ := by
      rw [hΦa_rep hbt, Φ.modes_g .amp t, Complex.ofReal_one, one_smul]
    have hΨw_U : Φ.modes.Ψ .weak β₀ hβ₀ t U₀ = St.psi .weak U_t := by
      rw [hΨw_rep hbt U₀ U_t hSameU, Φ.modes_g .weak t, Complex.ofReal_one, inv_one, one_mul]
    have hΨa_U : Φ.modes.Ψ .amp β₀ hβ₀ t U₀ = St.psi .amp U_t := by
      rw [hΨa_rep hbt U₀ U_t hSameU, Φ.modes_g .amp t, Complex.ofReal_one, inv_one, one_mul]
    -- Classical regularity of `St.phi .weak` and `St.phi .amp`
    obtain ⟨hcl_w1, hcl_w2⟩ := hcl t hbt ht_cl .weak
    obtain ⟨hcl_a1, hcl_a2⟩ := hcl t hbt ht_cl .amp
    have hSameCol : ∀ i : ModeIdx,
        ClassicalNeumann (St.phiU i) (phiU1 St i) (phiU2 St i) →
        ClassicalNeumann (St.phiV i) (phiV1 St i) (phiV2 St i) →
        SameFn (colIn St i a₀) (St.phi i : H2Space (refA ν t)) := by
      intro i hc1 hc2
      have hfd1 := mem_formDomain_of_ouDomain Dt.ha ⟨_, (Submodule.mem_prod.mp (St.phi i).2).1⟩
      have hfd2 := mem_formDomain_of_ouDomain Dt.ha ⟨_, (Submodule.mem_prod.mp (St.phi i).2).2⟩
      have hfd1₀ := mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp (colIn_mem_dom St i ha₀ hc1 hc2)).1⟩
      have hfd2₀ := mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp (colIn_mem_dom St i ha₀ hc1 hc2)).2⟩
      constructor
      · have e1 := (ouMeasure_ac a₀).ae_le (ouRep_spec ha₀ hfd1₀).2.1
        have e2 := (ouMeasure_ac (refA ν t)).ae_le (ouRep_spec Dt.ha hfd1).2.1
        filter_upwards [e1, e2, ae_restrict_mem measurableSet_Ioi] with x hx1 hx2 hx
        rw [hx1, hx2, (ouRep_colIn St i ha₀ hc1 hc2 x (mem_Ioi.mp hx).le).1, (ouRep_phi St i (mem_Ioi.mp hx).le).1]
      · have e1 := (ouMeasure_ac a₀).ae_le (ouRep_spec ha₀ hfd2₀).2.1
        have e2 := (ouMeasure_ac (refA ν t)).ae_le (ouRep_spec Dt.ha hfd2).2.1
        filter_upwards [e1, e2, ae_restrict_mem measurableSet_Ioi] with x hx1 hx2 hx
        rw [hx1, hx2, (ouRep_colIn St i ha₀ hc1 hc2 x (mem_Ioi.mp hx).le).2, (ouRep_phi St i (mem_Ioi.mp hx).le).2]
    have hΨw_1 : Φ.modes.Ψ .weak β₀ hβ₀ t (dom0Incl ha₀ (Φ.modes.Φ .weak β₀ hβ₀ t)) = 1 := by
      rw [hΦw_eq, hΨw_rep hbt _ _ (hSameCol .weak hcl_w1 hcl_w2), Φ.modes_g .weak t,
        Complex.ofReal_one, inv_one, one_mul]
      simpa using St.hbiorth .weak .weak
    have hΨa_1 : Φ.modes.Ψ .amp β₀ hβ₀ t (dom0Incl ha₀ (Φ.modes.Φ .amp β₀ hβ₀ t)) = 1 := by
      rw [hΦa_eq, hΨa_rep hbt _ _ (hSameCol .amp hcl_a1 hcl_a2), Φ.modes_g .amp t,
        Complex.ofReal_one, inv_one, one_mul]
      simpa using St.hbiorth .amp .amp
    -- Unpack `Pdom.hball_spec t ht_pm`
    obtain ⟨_, hintS, hintA, _, _, _, hfixS, hrankS, _, _, _, hfixA, hrankA, _⟩ := Pdom.hball_spec t ht_pm
    -- Factor `Canon.PiS t` and `Canon.PiA t` through `(Φ_w, Ψ_w)` and `(Φ_a, Ψ_a)`
    have hrS_pos : 0 < (1 / 4 : ℝ) * ‖pocketZ0 a₀ ν‖ := by
      have hz_ne : pocketZ0 a₀ ν ≠ 0 := by
        intro h0
        rw [h0, norm_zero, mul_zero] at hdistS₀
        exact not_lt_of_ge dist_nonneg hdistS₀
      positivity
    have hrA_pos : 0 < 2 * a₀ * pocketN0 / kumG (a₀ / 2) :=
      div_pos (by have := four_le_pocketN0; positivity) (kumG_pos (half_pos ha₀))
    have hPiS_fac := rieszDom_rank_one_eq_smul hν1 hν2.le ha₀
      (Pi := Canon.PiS canonK canonK' ν β₀ hν1 hν2.le ha₀ t) hrS_pos
      (fun z hz => ⟨((Pdom.hRdom z (Or.inl (Or.inr hz))).2 t ht_pm).1,
        ((Pdom.hRdom z (Or.inl (Or.inr hz))).2 t ht_pm).2.1⟩)
      rfl hintS hdistS_t hrankS hfixS
      (by rw [← hLdom_eq t, hlamS_eq]; exact hΦw_eig)
      (fun w => by rw [← hLdom_eq t, hlamS_eq]; exact hΨw_eig w)
      hΨw_1
    have hPiA_fac := rieszDom_rank_one_eq_smul hν1 hν2.le ha₀
      (Pi := Canon.PiA canonK canonK' ν pocketN0 β₀ hν1 hν2.le ha₀ t) hrA_pos
      (fun z hz => ⟨((Pdom.hRdom z (Or.inr hz)).2 t ht_pm).1,
        ((Pdom.hRdom z (Or.inr hz)).2 t ht_pm).2.1⟩)
      rfl hintA hdistA_t hrankA hfixA
      (by rw [← hLdom_eq t, hlamA_eq]; exact hΦa_eig)
      (fun w => by rw [← hLdom_eq t, hlamA_eq]; exact hΨa_eig w)
      hΨa_1
    -- Evaluate `σ_fun t U₀`
    have hpin_w : Canon.pinDom canonK canonK' wPin ν β₀ t (dom0Incl ha₀ (Φ.modes.Φ .weak β₀ hβ₀ t)) =
        (St.pinCoeff .weak : ℂ) := by
      rw [hΦw_eq]; exact pinDom_colIn_eq_pinCoeff St .weak ha₀ hcl_w1 hcl_w2 hPt_pos hω hωs
    have hpin_a : Canon.pinDom canonK canonK' wPin ν β₀ t (dom0Incl ha₀ (Φ.modes.Φ .amp β₀ hβ₀ t)) =
        (St.pinCoeff .amp : ℂ) := by
      rw [hΦa_eq]; exact pinDom_colIn_eq_pinCoeff St .amp ha₀ hcl_a1 hcl_a2 hPt_pos hω hωs
    have hσ_val : σ_fun t U₀ =
        (St.pinCoeff .weak : ℂ) * St.psi .weak U_t + (St.pinCoeff .amp : ℂ) * St.psi .amp U_t := by
      change Canon.pinDom canonK canonK' wPin ν β₀ t
          (dom0Incl ha₀ (Canon.PiS canonK canonK' ν β₀ hν1 hν2.le ha₀ t U₀ +
            Canon.PiA canonK canonK' ν pocketN0 β₀ hν1 hν2.le ha₀ t U₀)) = _
      rw [map_add, hPiS_fac U₀, hPiA_fac U₀, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        hpin_w, hpin_a]
      change (Φ.modes.Ψ .weak β₀ hβ₀ t) U₀ * (St.pinCoeff .weak : ℂ) +
        (Φ.modes.Ψ .amp β₀ hβ₀ t) U₀ * (St.pinCoeff .amp : ℂ) = _
      rw [hΨw_U, hΨa_U]
      ring
    dsimp only [g_phys]
    rw [dite_eq_left hbt, hσ_val, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    rfl
  -- Differentiate on `Ici β₀` (or `deriv = 0` if not differentiable)
  change |sigmaDotFn Φ.PF β₀ u v| ≤ (N.eval a₀ / P₀) * x2Norm a₀ u v
  by_cases hd : DifferentiableAt ℝ g_phys β₀
  · have hσ_diff' : DifferentiableAt ℝ σ_fun β₀ := hσ_diff
    have hσ_U_hd : HasDerivAt (fun t => (σ_fun t U₀).re) ((deriv σ_fun β₀ U₀).re) β₀ := by
      have h1 : HasDerivAt (fun t => σ_fun t U₀) (deriv σ_fun β₀ U₀) β₀ :=
        ((ContinuousLinearMap.apply ℂ ℂ U₀).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt β₀
          hσ_diff'.hasDerivAt
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt β₀ h1
    have hev_Ici : g_phys =ᶠ[𝓝[Ici β₀] β₀] fun t => (σ_fun t U₀).re := by
      have hmem : Ico β₀ (β₀ + δ') ∈ 𝓝[Ici β₀] β₀ := Ico_mem_nhdsGE (by linarith only [hδ'])
      filter_upwards [hmem] with t ht using heq_right t ht
    have hd_within : HasDerivWithinAt g_phys ((deriv σ_fun β₀ U₀).re) (Ici β₀) β₀ :=
      hσ_U_hd.hasDerivWithinAt.congr_of_eventuallyEq hev_Ici (heq_right β₀ ⟨le_rfl, by linarith only [hδ']⟩)
    have hderiv_eq : deriv g_phys β₀ = (deriv σ_fun β₀ U₀).re :=
      (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici β₀)).symm.trans
        (hd_within.derivWithin (uniqueDiffWithinAt_Ici β₀))
    have hsd_eq : sigmaDotFn Φ.PF β₀ u v = ((β₀ • deriv σ_fun β₀) U₀).re := by
      unfold sigmaDotFn refDot
      change β₀ * deriv g_phys β₀ = _
      rw [hderiv_eq, smul_apply, Complex.real_smul, Complex.re_ofReal_mul]
    rw [hsd_eq]
    have hσdot_bd : ‖β₀ • deriv σ_fun β₀‖ ≤ C_σ * (a₀ + 1) ^ D_σ / P₀ := by
      have h1 : ‖σ_fun β₀‖ + ‖Canon.sigmaD canonK canonK' wPin ν pocketN0 β₀ hν1 hν2.le ha₀‖ +
          ‖β₀ • deriv σ_fun β₀‖ ≤ C_σ * (a₀ + 1) ^ D_σ / P₀ := hσ_bd_Pb
      have hnn1 : 0 ≤ ‖σ_fun β₀‖ := norm_nonneg _
      have hnn2 : 0 ≤ ‖Canon.sigmaD canonK canonK' wPin ν pocketN0 β₀ hν1 hν2.le ha₀‖ := norm_nonneg _
      linarith only [h1, hnn1, hnn2]
    have hNeval : N.eval a₀ = C_σ * (a₀ + 1) ^ D_σ := by
      simp only [N, PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_pow, PosPoly.eval_linear]
      ring
    rw [hNeval]
    calc |((β₀ • deriv σ_fun β₀) U₀).re|
        ≤ ‖(β₀ • deriv σ_fun β₀) U₀‖ := Complex.abs_re_le_norm _
      _ ≤ ‖β₀ • deriv σ_fun β₀‖ * ‖U₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C_σ * (a₀ + 1) ^ D_σ / P₀) * x2Norm a₀ u v :=
          mul_le_mul hσdot_bd (norm_toX2_le_x2Norm ha₀ hu hv) (norm_nonneg _)
            (div_nonneg (mul_nonneg hC_σ0.le (pow_nonneg (by linarith only [ha₀_50]) _)) hP₀_pos.le)
  · have hzero : sigmaDotFn Φ.PF β₀ u v = 0 := by
      unfold sigmaDotFn refDot
      change β₀ * deriv g_phys β₀ = 0
      rw [deriv_zero_of_not_differentiableAt hd, mul_zero]
    rw [hzero, abs_zero]
    exact mul_nonneg (div_nonneg (N.eval_nonneg (by linarith only [ha₀_50])) hP₀_pos.le)
      (x2Norm_nonneg _ _ _)

end ThermoBlowup.Dyn.Final.S
