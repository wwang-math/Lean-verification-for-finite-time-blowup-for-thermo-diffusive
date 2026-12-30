/-
Copyright (c) 2026. All rights reserved.

# Extended Fixed-Low Local Columns and Local Amplitude (`prelowv4:local-amplitude`)

Step 1 of Theorem `prelowv4:theorem` (paper lines 11588–11666) for the constructed family:
1. Local classical fuel ODE on any open interval `(a₀, b₀) ⊆ (0, ∞)` where the source is
   continuous (`ouGen_classical_Ioo`, `fuel_sol_classical_Ioo`).
2. Extension of the localized fuel column `Φ_{z₀}(√r h)` at the fixed real point `z₀ = (1/64) a`
   from the logarithmic strip `[x_c, x_h]` to `[0, x_c]` (cold Kummer comparison, `fuel_cold_extend_at`)
   and to `[x_h, 3/2]` (hot Kato barrier with zero source on the retained part, `fuel_hot_extend_at`).
3. Extension of the frame column `𝒦_{z₀}(√r h) = B_{z₀} Φ_{z₀}(√r h)` to
   `[1 - 1/(2a), 1 + 1/(2a)] ⊆ [3/4, 5/4]` directly via `BurnRows1.burnlow_frame_local_at`.
4. Exact resolvent transfer (`BurnRows3a.resolvent_transfer_Phi`, `BurnRows3a.resolvent_transfer_K`,
   `BurnRows3a.scalar_conjRep_bounds`, `FLLocalized.fixedlowv4_localized_family`) from `z₀` to
   every `z = 2 a b` with `b ∈ lowAnnulus ρ B`, yielding polynomial bounds on `[1 - 1/(2a), 1 + 1/(2a)]`
   for `Φ_z(√r h)`, `𝒦_z(√r h)`, and hence for the full coupled resolvent `R z g`:
   `‖ouRep ha (R z g).1 x‖ + ‖ouRep ha (R z g).2 x‖ ≤ C_amp * a ^ D_amp * √P * ‖g‖`
   (`prelow_local_amplitude_family`).
-/
import ThermoBlowup.BurnRows3a
import ThermoBlowup.BurnRows1
import ThermoBlowup.FLResAnnulus
import ThermoBlowup.LowTheoremP

open Complex Metric Set MeasureTheory Filter Topology InnerProductSpace
open scoped Real ComplexConjugate ENNReal

namespace ThermoBlowup.BurnRows

/-! ### Section 1: Classical fuel ODE on any open subinterval `(a₀, b₀) ⊆ (0, ∞)` -/

section ClassicalIoo

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- **The thermal operator acts classically on any open interval `(a₀, b₀) ⊆ (0, ∞)`**:
if `A₁ u = g` a.e. with `g` continuous on `(a₀, b₀)`, then `u'' = a x u' + g` on `(a₀, b₀)`. -/
theorem ouGen_classical_Ioo (ha : 0 < a) (u : ouDomain ha) {g : ℝ → ℂ} {a₀ b₀ : ℝ}
    (ha₀ : 0 ≤ a₀) (hg : ContinuousOn g (Ioo a₀ b₀))
    (hae : (ouGen ha u : ℝ → ℂ) =ᵐ[ouMeasure a] g) {x : ℝ} (hx : x ∈ Ioo a₀ b₀) :
    HasDerivAt (ouRepD ha u) (((a * x : ℝ) : ℂ) * ouRepD ha u x + g x) x := by
  have hx0 : 0 < x := lt_of_le_of_lt ha₀ hx.1
  have hgc : ContinuousOn (fun t => (ouW a t : ℂ) * g t) (Ioo a₀ b₀) :=
    ((Complex.continuous_ofReal.comp (continuous_ouW a)).continuousOn).mul hg
  -- Pick `c ∈ (a₀, x)` so `[c, x] ⊆ (a₀, b₀)`
  set c := (a₀ + x) / 2 with hcd
  have hc_lt : a₀ < c := by linarith [hx.1]
  have hcx : c < x := by linarith [hx.1]
  have hc0 : 0 ≤ c := by linarith
  have hIcc : Icc c x ⊆ Ioo a₀ b₀ := fun t ht => ⟨lt_of_lt_of_le hc_lt ht.1, lt_of_le_of_lt ht.2 hx.2⟩
  have hΦ := intervalIntegral.integral_hasDerivAt_right
    ((hgc.mono hIcc).intervalIntegrable_of_Icc hcx.le)
    (hgc.stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (hgc.continuousAt (Ioo_mem_nhds hx.1 hx.2))
  -- Add the constant `ouW a c * ouRepD ha u c`
  have hΦ' := hΦ.const_add ((ouW a c : ℂ) * ouRepD ha u c)
  have hW := (hasDerivAt_ouW_inv a x).ofReal_comp
  have hprod := hW.fun_mul hΦ'
  -- Express `ouRepD ha u t` via the flux difference on `[c, t]` for `t ∈ (c, b₀)`
  have hgu_int : ∀ t ≥ 0, IntervalIntegrable (fun s => (ouW a s : ℂ) * g s) volume 0 t := by
    intro t ht
    have hsq_int : IntegrableOn (fun s => ouW a s * ‖(ouGen ha u : ℝ → ℂ) s‖ ^ 2) (Ioi 0) :=
      AgmonScalar.integrableOn_sq_of_memLp ha (Lp.memLp (ouGen ha u))
    have hdom_int : IntegrableOn (fun s => (1 : ℝ) + ouW a s * ‖(ouGen ha u : ℝ → ℂ) s‖ ^ 2) (Ioc 0 t) :=
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)).add (hsq_int.mono_set Ioc_subset_Ioi_self)
    have h1 : IntegrableOn (fun s => (ouW a s : ℂ) * (ouGen ha u : ℝ → ℂ) s) (Ioc 0 t) := by
      refine hdom_int.mono' ?_ ?_
      · have hm1 : AEStronglyMeasurable (fun s => (ouW a s : ℂ)) (volume.restrict (Ioc 0 t)) :=
          (Complex.continuous_ofReal.comp (continuous_ouW a)).aestronglyMeasurable
        have hm2 : AEStronglyMeasurable (fun s => (ouGen ha u : ℝ → ℂ) s) (volume.restrict (Ioc 0 t)) := by
          have h := (Lp.aestronglyMeasurable (ouGen ha u)).mono_ac (ouMeasure_ac a)
          exact h.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
        exact hm1.mul hm2
      · refine Eventually.of_forall fun s => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ouW_pos a s)]
        have hw1 : ouW a s ≤ 1 := by
          unfold ouW; rw [Real.exp_le_one_iff]
          have h0 : 0 ≤ a * s ^ 2 / 2 := by positivity
          linarith only [h0]
        have hw0 := (ouW_pos a s).le
        have hn0 := norm_nonneg ((ouGen ha u : ℝ → ℂ) s)
        have hsq : 0 ≤ (1 - ‖(ouGen ha u : ℝ → ℂ) s‖) ^ 2 := sq_nonneg _
        nlinarith [mul_nonneg hw0 hsq]
    have hint_g : IntegrableOn (fun s => (ouW a s : ℂ) * g s) (Ioc 0 t) := by
      refine h1.congr ?_
      have hac : ∀ᵐ s ∂(volume.restrict (Ioc 0 t)), (ouGen ha u : ℝ → ℂ) s = g s :=
        ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self ((ouMeasure_ac a).ae_le hae)
      filter_upwards [hac] with s hs
      rw [hs]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hint_g
  have hflux_diff : ∀ t ∈ Ioo c b₀,
      (ouW a t : ℂ) * ouRepD ha u t =
        (ouW a c : ℂ) * ouRepD ha u c + ∫ s in c..t, (ouW a s : ℂ) * g s := by
    intro t ht
    have ht0 : 0 ≤ t := hc0.trans ht.1.le
    rw [ouGen_flux_of_ae ha u hae ht0, ouGen_flux_of_ae ha u hae hc0]
    have hct : IntervalIntegrable (fun s => (ouW a s : ℂ) * g s) volume c t :=
      (hgc.mono (fun s (hs : s ∈ Icc c t) =>
        ⟨lt_of_lt_of_le hc_lt hs.1, lt_of_le_of_lt hs.2 ht.2⟩)).intervalIntegrable_of_Icc ht.1.le
    exact (intervalIntegral.integral_add_adjacent_intervals (hgu_int c hc0) hct).symm
  have heq : ouRepD ha u =ᶠ[𝓝 x] fun t => (((ouW a t)⁻¹ : ℝ) : ℂ) *
      ((ouW a c : ℂ) * ouRepD ha u c + ∫ s in c..t, (ouW a s : ℂ) * g s) := by
    filter_upwards [Ioo_mem_nhds hcx hx.2] with t ht
    rw [← hflux_diff t ht, Complex.ofReal_inv, ← mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (ouW_pos a t).ne'), one_mul]
  refine (hprod.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [← hflux_diff x ⟨hcx, hx.2⟩]
  have hw : (ouW a x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ouW_pos a x).ne'
  push_cast
  field_simp

/-- **The fuel resolvent solution is classical on any open interval `(a₀, b₀) ⊆ (0, ∞)`**
where the source has a continuous representative `g`. -/
theorem fuel_sol_classical_Ioo (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) {Vm : Mult} {μ : ℝ}
    {E : ℝ → ℝ} (hVm : ∀ x, Vm.f x = μ - E x) (hVc : Continuous Vm.f) (u : ouDomain ha)
    {z : ℂ} {G : 𝓗} {g : ℝ → ℂ} (hu : z • (u : 𝓗) - commonLin ha hν1 hν2 Vm u = G)
    {a₀ b₀ : ℝ} (ha₀ : 0 ≤ a₀) (hg : ContinuousOn g (Ioo a₀ b₀))
    (hGg : (G : ℝ → ℂ) =ᵐ[ouMeasure a] g) {x : ℝ} (hx : x ∈ Ioo a₀ b₀) :
    HasDerivAt (ouRepD ha u) ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * ouRepD ha u x +
      (z - μ + E x) * ouRep ha (u : 𝓗) x - g x)) x := by
  have hν : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hform := mem_formDomain_of_ouDomain ha u
  have hrep := ouRep_spec ha hform
  have hTu : commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound u = z • (u : 𝓗) - G := by
    rw [← hu]; simp [commonLin]
  set f : ℝ → ℂ := fun t => z * ouRep ha (u : 𝓗) t - g t with hf
  have hsub : Ioo a₀ b₀ ⊆ Ici 0 := fun t ht => ha₀.trans ht.1.le
  have hfc : ContinuousOn f (Ioo a₀ b₀) :=
    (continuousOn_const.mul (hrep.1.mono hsub)).sub hg
  have hae : (commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound u : ℝ → ℂ) =ᵐ[ouMeasure a] f := by
    rw [hTu]
    filter_upwards [Lp.coeFn_sub (z • (u : 𝓗)) G, Lp.coeFn_smul z (u : 𝓗), hrep.2.1, hGg]
      with t h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul]
  have hgen : ouGen ha u = (ν : ℂ)⁻¹ • (commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound u +
      (((1 - ν) * a : ℝ) : ℂ) • dilOp ha u -
      mulOp Vm.f Vm.meas Vm.K0 Vm.bound (u : 𝓗)) := by
    rw [commonOp_eq_dil]
    rw [show (ν : ℂ) • ouGen ha u - (((1 - ν) * a : ℝ) : ℂ) • dilOp ha u +
        mulOp Vm.f Vm.meas Vm.K0 Vm.bound (u : 𝓗) + (((1 - ν) * a : ℝ) : ℂ) • dilOp ha u -
        mulOp Vm.f Vm.meas Vm.K0 Vm.bound (u : 𝓗) = (ν : ℂ) • ouGen ha u by abel,
      smul_smul, inv_mul_cancel₀ hν, one_smul]
  set g1 : ℝ → ℂ := fun t => (ν : ℂ)⁻¹ * (f t + (((1 - ν) * a : ℝ) : ℂ) * ((t : ℂ) * ouRepD ha u t) -
    (Vm.f t : ℂ) * ouRep ha (u : 𝓗) t) with hg1
  have hae' : (ouGen ha u : ℝ → ℂ) =ᵐ[ouMeasure a] g1 := by
    rw [hgen]
    filter_upwards [Lp.coeFn_smul ((ν : ℂ)⁻¹) (commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound u +
        (((1 - ν) * a : ℝ) : ℂ) • dilOp ha u - mulOp Vm.f Vm.meas Vm.K0 Vm.bound (u : 𝓗)),
      Lp.coeFn_sub (commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound u +
        (((1 - ν) * a : ℝ) : ℂ) • dilOp ha u) (mulOp Vm.f Vm.meas Vm.K0 Vm.bound (u : 𝓗)),
      Lp.coeFn_add (commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound u)
        ((((1 - ν) * a : ℝ) : ℂ) • dilOp ha u),
      Lp.coeFn_smul ((((1 - ν) * a : ℝ) : ℂ)) (dilOp ha u), hae, dilOp_ae ha u,
      mulOp_ae Vm.f Vm.meas Vm.K0 Vm.bound (u : 𝓗), hrep.2.1]
      with t h1 h2 h3 h4 h5 h6 h7 h8
    rw [h1, Pi.smul_apply, h2, Pi.sub_apply, h3, Pi.add_apply, h4, Pi.smul_apply, h5, h6, h7, h8,
      smul_eq_mul, smul_eq_mul]
  have hgc : ContinuousOn g1 (Ioo a₀ b₀) := by
    have c1 := hrep.1.mono hsub
    have c2 := (ouRep_domain ha u).1.mono hsub
    refine continuousOn_const.mul ((hfc.add (continuousOn_const.mul
      ((Complex.continuous_ofReal.continuousOn).mul c2))).sub
      ((Complex.continuous_ofReal.comp hVc).continuousOn.mul c1))
  refine (ouGen_classical_Ioo ha u ha₀ hgc hae' hx).congr_deriv ?_
  simp only [hg1, hf, hVm]
  push_cast
  field_simp
  ring

end ClassicalIoo

/-! ### Section 2: Extending `Φ_{z₀}(S h)` to `[0, x_c]` and `[x_h, 3/2]` at a fixed low point -/

section ExtendFuelAt

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- Retained multiplier on `(-∞, X₂]`: `S.f · 1_{Iic X₂}`. -/
noncomputable def multHotRetained (S : Mult) (X₂ : ℝ) : Mult where
  f := fun x => if x ≤ X₂ then S.f x else 0
  meas := Measurable.ite measurableSet_Iic S.meas measurable_const
  K := S.K
  K0 := S.K0
  bound := fun x => by
    split_ifs
    · exact S.bound x
    · simp [S.K0]

/-- Discarded hot multiplier on `(X₂, ∞)`: `S.f · 1_{Ioi X₂}`, bounded by `√ε_h`. -/
noncomputable def multHotDiscarded (S : Mult) (X₂ εh : ℝ)
    (hhot : ∀ x, X₂ < x → S.f x ^ 2 ≤ εh) : Mult where
  f := fun x => if x ≤ X₂ then 0 else S.f x
  meas := Measurable.ite measurableSet_Iic measurable_const S.meas
  K := Real.sqrt εh
  K0 := Real.sqrt_nonneg _
  bound := fun x => by
    split_ifs with hx
    · simp [Real.sqrt_nonneg]
    · push Not at hx
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (hhot x hx)

lemma mult_hot_split_op (S : Mult) {X₂ εh : ℝ} (hhot : ∀ x, X₂ < x → S.f x ^ 2 ≤ εh) (h : 𝓗) :
    ((multHotRetained S X₂).op : 𝓗 →L[ℂ] 𝓗) h +
      ((multHotDiscarded S X₂ εh hhot).op : 𝓗 →L[ℂ] 𝓗) h = (S.op : 𝓗 →L[ℂ] 𝓗) h := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add ((multHotRetained S X₂).op h) ((multHotDiscarded S X₂ εh hhot).op h),
    (multHotRetained S X₂).op_ae h, (multHotDiscarded S X₂ εh hhot).op_ae h, S.op_ae h]
    with x hadd h1 h2 h3
  rw [hadd, Pi.add_apply, h1, h2, h3]
  simp only [multHotRetained, multHotDiscarded]
  split_ifs <;> simp

set_option maxHeartbeats 1000000 in
/-- **Cold extension of `Φ_z (S h)` to `[0, x_c]`** (copying the Kummer comparison of
`BurnRows1.burnlow_frame_local_at`): if `S` is small on `[0, X₁]` (`xc < X₁`) and
`|Φ_z(S h)(xc)| ≤ Cloc * ‖h‖`, then `|Φ_z(S h)(y)| ≤ ((CK * a^3 + 1) * (Cloc + CdiscY) + CdiscY) * ‖h‖`
for all `y ∈ [0, xc]`. -/
theorem fuel_cold_extend_at (Pr : CoupledProfile) (S : Mult)
    {ν μ CK CPhi Cloc xc X₁ εE εS M₀ : ℝ} {z : ℂ}
    (ha1 : 1 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hμ : Pr.μ = μ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hPEc : Continuous Pr.E)
    (hzs : ‖z‖ ≤ a / 32)
    {Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΦ : IsResolventOn (commonLin (by linarith : 0 < a) hν1 hν2 Pr.Vm)
      (nonEig (commonLin (by linarith : 0 < a) hν1 hν2 Pr.Vm)) Φ)
    (hzΦ : z ∈ nonEig (commonLin (by linarith : 0 < a) hν1 hν2 Pr.Vm))
    (hxc0 : 0 ≤ xc) (hxc_lt : xc < X₁) (hxc1 : xc ≤ 1)
    (hεE0 : 0 ≤ εE) (hεE1 : εE ≤ 1) (hcoldE : ∀ y ∈ Icc 0 X₁, Pr.E y ≤ εE)
    (hcoldS : ∀ y ∈ Icc 0 X₁, S.f y ^ 2 ≤ εS)
    (hCPhi0 : 0 ≤ CPhi) (hΦn : ‖Φ z‖ ≤ CPhi / a)
    (_hCloc0 : 0 ≤ Cloc)
    (hloc_xc : ∀ h : 𝓗, ‖ouRep (by linarith : 0 < a) (Φ z ((S.op : 𝓗 →L[ℂ] 𝓗) h)) xc‖ ≤ Cloc * ‖h‖)
    (hM₀0 : 0 ≤ M₀)
    (hser : serSol ν a 0 (z - μ - a) xc ≠ 0)
    (hev : ‖serSol1 ν a 0 (z - μ - a) xc / serSol ν a 0 (z - μ - a) xc‖ ≤ M₀)
    (hCK0 : 0 < CK)
    (hHnz : freeH ν a (z - μ - a) xc ≠ 0)
    (hHrat : ∀ y ∈ Icc 0 xc, ‖freeH ν a (z - μ - a) y‖ ≤
      CK * a ^ 3 * Real.exp (-(a * (xc ^ 2 - y ^ 2) / (2 * ν))) * ‖freeH ν a (z - μ - a) xc‖)
    (hε_rob : 2 * εE * Real.exp (2 * (1 + 2 * (a + (a / 32 + 1) + 1))) *
      (1 + (M₀ + 2 * a)) * Real.exp a ≤ 1 / 2)
    (hε_diff : (2 * (2 * εE * Real.exp (2 * (1 + 2 * (a + (a / 32 + 1) + 1))) *
        (1 + (M₀ + 2 * a)) * Real.exp a) * (1 + (M₀ + 2 * a)) +
        2 * εE * (CK * a ^ 3)) * Real.exp (1 + 2 * (a + (a / 32 + 1) + 1)) ≤ 1)
    (hεS_exp : Real.sqrt εS * Real.exp (2 * a) ≤ 1)
    (h : 𝓗) :
    let CD := Real.sqrt (2 * (CPhi / a + (a / 32 + a / 4 + 1) * (CPhi / a) ^ 2))
    let CdiscY := 2 * Real.sqrt 2 * (CPhi / a + CD)
    ∀ y ∈ Icc (0 : ℝ) xc,
      ‖ouRep (by linarith : 0 < a) (Φ z ((S.op : 𝓗 →L[ℂ] 𝓗) h)) y‖ ≤
        ((CK * a ^ 3 + 1) * (Cloc + CdiscY) + CdiscY) * ‖h‖ := by
  intro CD CdiscY
  have ha : 0 < a := by linarith
  have hν0 : 0 < ν := by linarith
  have hCD0 : 0 ≤ CD := Real.sqrt_nonneg _
  have hCdiscY0 : 0 ≤ CdiscY := by positivity
  set S₁ := multRetained S X₁ with hS₁def
  set S₂ := multDiscarded S X₁ εS hcoldS with hS₂def
  set Y : 𝓗 := Φ z ((S.op : 𝓗 →L[ℂ] 𝓗) h) with hYdef
  set Y₁ : 𝓗 := Φ z ((S₁.op : 𝓗 →L[ℂ] 𝓗) h) with hY₁def
  set Y₂ : 𝓗 := Φ z ((S₂.op : 𝓗 →L[ℂ] 𝓗) h) with hY₂def
  have hY_add : Y = Y₁ + Y₂ := by
    simp only [hYdef, hY₁def, hY₂def, ← map_add]
    congr 1; exact mult_split_op S hcoldS h
  have hY_mem : Y ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨Y, HΦ.mem z hzΦ _⟩
  have hY₁_mem : Y₁ ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨Y₁, HΦ.mem z hzΦ _⟩
  have hY₂_mem : Y₂ ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨Y₂, HΦ.mem z hzΦ _⟩
  have hS₂h : ‖(S₂.op : 𝓗 →L[ℂ] 𝓗) h‖ ≤ Real.sqrt εS * ‖h‖ :=
    ((S₂.op : 𝓗 →L[ℂ] 𝓗).le_opNorm h).trans
      (mul_le_mul_of_nonneg_right S₂.norm_op_le (norm_nonneg h))
  have hY₂_norm : ‖Y₂‖ ≤ CPhi / a * (Real.sqrt εS * ‖h‖) :=
    ((Φ z).le_opNorm _).trans (mul_le_mul hΦn hS₂h (norm_nonneg _) (by positivity))
  have hY₂_form : Real.sqrt (formNormSq ha Y₂) ≤ CD * (Real.sqrt εS * ‖h‖) := by
    have hf := fuel_formNormSq_le_of_resolvent Pr ha hν1 hν2
      (by rw [hμ]; exact hμ1) HΦ hzΦ hzs hΦn ((S₂.op : 𝓗 →L[ℂ] 𝓗) h)
    calc Real.sqrt (formNormSq ha Y₂)
        ≤ Real.sqrt (2 * (CPhi / a + (a / 32 + a / 4 + 1) * (CPhi / a) ^ 2) *
            ‖(S₂.op : 𝓗 →L[ℂ] 𝓗) h‖ ^ 2) := Real.sqrt_le_sqrt hf
      _ = CD * ‖(S₂.op : 𝓗 →L[ℂ] 𝓗) h‖ := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
      _ ≤ CD * (Real.sqrt εS * ‖h‖) := mul_le_mul_of_nonneg_left hS₂h hCD0
  have hY₂_pt : ∀ y ∈ Icc (0 : ℝ) xc, ‖ouRep ha Y₂ y‖ ≤ CdiscY * ‖h‖ := by
    intro y hy
    have h1 := norm_ouRep_le ha hY₂_mem hy.1
    have hexp : Real.exp (a * (y + 1) ^ 2 / 4) ≤ Real.exp (2 * a) := by
      apply Real.exp_le_exp.mpr
      have : (y + 1) ^ 2 ≤ 8 := by nlinarith [hy.1, hy.2, hxc1]
      nlinarith
    calc ‖ouRep ha Y₂ y‖
        ≤ 2 * Real.sqrt 2 * (‖Y₂‖ + Real.sqrt (formNormSq ha Y₂)) * Real.exp (a * (y + 1) ^ 2 / 4) := h1
      _ ≤ 2 * Real.sqrt 2 * (CPhi / a * (Real.sqrt εS * ‖h‖) + CD * (Real.sqrt εS * ‖h‖)) *
            Real.exp (2 * a) := by gcongr
      _ = CdiscY * (Real.sqrt εS * Real.exp (2 * a)) * ‖h‖ := by ring
      _ ≤ CdiscY * 1 * ‖h‖ := by gcongr
      _ = CdiscY * ‖h‖ := by ring
  have hY₁_eq_sub : ∀ y : ℝ, 0 ≤ y → ouRep ha Y₁ y = ouRep ha Y y - ouRep ha Y₂ y := by
    intro y hy
    have := ouRep_add_of_mem ha hY₁_mem hY₂_mem (by rw [← hY_add]; exact hY_mem) hy
    rw [← hY_add] at this
    linear_combination -this
  have hY₁_xc : ‖ouRep ha Y₁ xc‖ ≤ (Cloc + CdiscY) * ‖h‖ := by
    rw [hY₁_eq_sub xc hxc0]
    calc ‖ouRep ha Y xc - ouRep ha Y₂ xc‖
        ≤ ‖ouRep ha Y xc‖ + ‖ouRep ha Y₂ xc‖ := norm_sub_le _ _
      _ ≤ Cloc * ‖h‖ + CdiscY * ‖h‖ := add_le_add (hloc_xc h) (hY₂_pt xc ⟨hxc0, le_rfl⟩)
      _ = (Cloc + CdiscY) * ‖h‖ := by ring
  -- Cold Kummer comparison for `Y₁` on `[0, xc]`
  set u₁ : ouDomain ha := ⟨Y₁, HΦ.mem z hzΦ _⟩ with hu₁def
  have hu₁_eq : z • (u₁ : 𝓗) - commonLin ha hν1 hν2 Pr.Vm u₁ = ((S₁.op : 𝓗 →L[ℂ] 𝓗) h) :=
    HΦ.right z hzΦ _
  have hVm_eq : ∀ y, Pr.Vm.f y = μ - Pr.E y := fun y => by
    show Pr.μ - Pr.E y = μ - Pr.E y; rw [hμ]
  have hVc : Continuous Pr.Vm.f := by
    have : Pr.Vm.f = fun y => μ - Pr.E y := funext hVm_eq
    rw [this]; exact continuous_const.sub hPEc
  set g₁ : ℝ → ℂ := fun y => (S₁.f y : ℂ) * (h : ℝ → ℂ) y with hg₁def
  have hGg₁ : (((S₁.op : 𝓗 →L[ℂ] 𝓗) h : 𝓗) : ℝ → ℂ) =ᵐ[ouMeasure a] g₁ := S₁.op_ae h
  have hg₁0 : ∀ y ∈ Ico 0 X₁, g₁ y = 0 := fun y hy => by
    simp [hg₁def, hS₁def, multRetained, hy.1, hy.2]
  have hL : ‖z - (μ : ℂ)‖ ≤ a / 32 + 1 := by
    calc ‖z - (μ : ℂ)‖ ≤ ‖z‖ + ‖(μ : ℂ)‖ := norm_sub_le _ _
      _ ≤ a / 32 + 1 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ0]; linarith
  have hE0_xc : ∀ y ∈ Icc 0 xc, 0 ≤ Pr.E y := fun y _ => Pr.hE0 y
  have hEε_xc : ∀ y ∈ Icc 0 xc, Pr.E y ≤ εE := fun y hy => hcoldE y ⟨hy.1, hy.2.trans hxc_lt.le⟩
  have hlogH : ‖freeH1 ν a (z - μ - a) xc / freeH ν a (z - μ - a) xc‖ ≤ M₀ + 2 * a := by
    rw [freeH1_div_freeH hν0 hser]
    have hax : ‖((a * xc / ν : ℝ) : ℂ)‖ ≤ 2 * a := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ hν0]
      nlinarith
    exact (norm_add_le _ _).trans (add_le_add hev hax)
  set L := a / 32 + 1 with hLdef
  set K := 1 + 2 * (a + L + εE) with hKdef
  set K1 := 1 + 2 * (a + L + 1) with hK1def
  have hKK1 : K ≤ K1 := by rw [hKdef, hK1def]; linarith
  have hA_le : ν⁻¹ * εE * xc * Real.exp (2 * K) *
      (1 + ‖freeH1 ν a (z - μ - a) xc / freeH ν a (z - μ - a) xc‖) *
      Real.exp (a * xc ^ 2 / (2 * ν)) ≤
      2 * εE * Real.exp (2 * K1) * (1 + (M₀ + 2 * a)) * Real.exp a := by
    have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith
    have hexp1 : Real.exp (2 * K) ≤ Real.exp (2 * K1) := Real.exp_le_exp.mpr (by linarith)
    have hexp2 : Real.exp (a * xc ^ 2 / (2 * ν)) ≤ Real.exp a := by
      apply Real.exp_le_exp.mpr; rw [div_le_iff₀ (by positivity)]
      have : xc ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hνxc : ν⁻¹ * εE * xc ≤ 2 * εE := by
      calc ν⁻¹ * εE * xc ≤ 2 * εE * 1 := by gcongr
        _ = 2 * εE := mul_one _
    gcongr
  have hrob := fuel_cold_robin_loc ha hν1 hν2 hVm_eq hVc hPEc u₁ hu₁_eq hGg₁ hxc0 hxc1 hxc_lt
    hg₁0 hE0_xc hEε_xc hL hHnz (hA_le.trans hε_rob)
  set δD : ℝ := 2 * (2 * εE * Real.exp (2 * K1) * (1 + (M₀ + 2 * a)) * Real.exp a) *
      (1 + (M₀ + 2 * a)) with hδDdef
  have hD_le : ‖ouRepD ha u₁ xc - ouRep ha Y₁ xc / freeH ν a (z - μ - a) xc *
      freeH1 ν a (z - μ - a) xc‖ ≤ δD * ‖ouRep ha Y₁ xc‖ := by
    have heq : ouRep ha Y₁ xc / freeH ν a (z - μ - a) xc * freeH1 ν a (z - μ - a) xc =
        freeH1 ν a (z - μ - a) xc / freeH ν a (z - μ - a) xc * ouRep ha Y₁ xc := by ring
    rw [heq]; refine hrob.trans ?_; rw [hδDdef]; gcongr
  have hdom := ouRep_domain ha u₁
  have hy₁_ode : ∀ y ∈ Ioc 0 xc, HasDerivAt (ouRepD ha u₁)
      ((ν : ℂ)⁻¹ * (((a * y : ℝ) : ℂ) * ouRepD ha u₁ y + (z - μ + Pr.E y) * ouRep ha Y₁ y)) y := by
    intro y hy
    have hgc : ContinuousOn g₁ (Ico 0 X₁) :=
      (continuousOn_const (c := (0 : ℂ))).congr fun t ht => hg₁0 t ht
    have h := fuel_sol_classical_loc ha hν1 hν2 hVm_eq hVc u₁ hu₁_eq hgc hGg₁ hy.1
      (lt_of_le_of_lt hy.2 hxc_lt)
    rw [hg₁0 y ⟨hy.1.le, lt_of_le_of_lt hy.2 hxc_lt⟩, sub_zero] at h
    exact h
  have hS_H : ∀ y ∈ Icc 0 xc, ‖freeH ν a (z - μ - a) y‖ ≤ CK * a ^ 3 * ‖freeH ν a (z - μ - a) xc‖ := by
    intro y hy
    refine (hHrat y hy).trans ?_
    have hexp1 : Real.exp (-(a * (xc ^ 2 - y ^ 2) / (2 * ν))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ xc ^ 2 - y ^ 2 := by nlinarith [hy.1, hy.2]
      have : 0 ≤ a * (xc ^ 2 - y ^ 2) / (2 * ν) := by positivity
      linarith
    calc CK * a ^ 3 * Real.exp (-(a * (xc ^ 2 - y ^ 2) / (2 * ν))) * ‖freeH ν a (z - μ - a) xc‖
        ≤ CK * a ^ 3 * 1 * ‖freeH ν a (z - μ - a) xc‖ := by gcongr
      _ = CK * a ^ 3 * ‖freeH ν a (z - μ - a) xc‖ := by ring
  have hdiff := cold_difference_bound hν1 hν2 ha.le hxc0 hxc1 hL
    (fun y hy => hdom.2.2.1 y hy.1) hy₁_ode
    ((ouRep_spec ha hY₁_mem).1.mono Icc_subset_Ici_self) (hdom.1.mono Icc_subset_Ici_self)
    hE0_xc hEε_xc
    (fun y _ => freeH_hasDerivAt hν0 a (z - μ - a) y)
    (fun y _ => freeH_cold_form (a := a) hν0 (z - μ) y)
    (continuous_freeH hν0 a (z - μ - a)).continuousOn
    (continuous_freeH1 hν0 a (z - μ - a)).continuousOn hS_H hHnz
  have hHxc_pos : 0 < ‖freeH ν a (z - μ - a) xc‖ := norm_pos_iff.mpr hHnz
  intro y hy
  have hmain_term : ‖ouRep ha Y₁ xc / freeH ν a (z - μ - a) xc * freeH ν a (z - μ - a) y‖ ≤
      CK * a ^ 3 * ‖ouRep ha Y₁ xc‖ := by
    rw [norm_mul, norm_div, div_mul_eq_mul_div, div_le_iff₀ hHxc_pos]
    have h1 := mul_le_mul_of_nonneg_left (hS_H y hy) (norm_nonneg (ouRep ha Y₁ xc))
    linarith [show ‖ouRep ha Y₁ xc‖ * (CK * a ^ 3 * ‖freeH ν a (z - μ - a) xc‖) =
      CK * a ^ 3 * ‖ouRep ha Y₁ xc‖ * ‖freeH ν a (z - μ - a) xc‖ by ring]
  have herr_term : ‖ouRep ha Y₁ y - ouRep ha Y₁ xc / freeH ν a (z - μ - a) xc *
      freeH ν a (z - μ - a) y‖ ≤ ‖ouRep ha Y₁ xc‖ := by
    have hd := hdiff y hy
    have hK_ge1 : 1 ≤ K := by
      rw [hKdef]
      have h0 : 0 ≤ 2 * (a + L + εE) := by positivity
      linarith only [h0]
    have hdiv_le : 2 * εE * ‖ouRep ha Y₁ xc / freeH ν a (z - μ - a) xc‖ *
        (CK * a ^ 3 * ‖freeH ν a (z - μ - a) xc‖) / K ≤
        2 * εE * (CK * a ^ 3) * ‖ouRep ha Y₁ xc‖ := by
      have hnum : 2 * εE * ‖ouRep ha Y₁ xc / freeH ν a (z - μ - a) xc‖ *
          (CK * a ^ 3 * ‖freeH ν a (z - μ - a) xc‖) =
          2 * εE * (CK * a ^ 3) * ‖ouRep ha Y₁ xc‖ := by
        rw [norm_div]; field_simp [hHxc_pos.ne']
      rw [hnum]
      exact div_le_self (by positivity) hK_ge1
    have hexp_le : Real.exp K ≤ Real.exp K1 := Real.exp_le_exp.mpr hKK1
    calc ‖ouRep ha Y₁ y - ouRep ha Y₁ xc / freeH ν a (z - μ - a) xc * freeH ν a (z - μ - a) y‖
        ≤ (‖ouRepD ha u₁ xc - ouRep ha Y₁ xc / freeH ν a (z - μ - a) xc *
              freeH1 ν a (z - μ - a) xc‖ +
            2 * εE * ‖ouRep ha Y₁ xc / freeH ν a (z - μ - a) xc‖ *
              (CK * a ^ 3 * ‖freeH ν a (z - μ - a) xc‖) / K) * Real.exp K := hd
      _ ≤ (δD * ‖ouRep ha Y₁ xc‖ + 2 * εE * (CK * a ^ 3) * ‖ouRep ha Y₁ xc‖) * Real.exp K1 :=
          mul_le_mul (add_le_add hD_le hdiv_le) hexp_le (Real.exp_pos _).le (by positivity)
      _ = ((δD + 2 * εE * (CK * a ^ 3)) * Real.exp K1) * ‖ouRep ha Y₁ xc‖ := by ring
      _ ≤ 1 * ‖ouRep ha Y₁ xc‖ := mul_le_mul_of_nonneg_right hε_diff (norm_nonneg _)
      _ = ‖ouRep ha Y₁ xc‖ := one_mul _
  have hY₁_y : ‖ouRep ha Y₁ y‖ ≤ (CK * a ^ 3 + 1) * ((Cloc + CdiscY) * ‖h‖) := by
    have htri := norm_sub_norm_le (ouRep ha Y₁ y)
      (ouRep ha Y₁ xc / freeH ν a (z - μ - a) xc * freeH ν a (z - μ - a) y)
    have h1 : ‖ouRep ha Y₁ y‖ ≤ (CK * a ^ 3 + 1) * ‖ouRep ha Y₁ xc‖ := by
      linarith only [htri, hmain_term, herr_term]
    exact h1.trans (mul_le_mul_of_nonneg_left hY₁_xc (by positivity))
  have hY_eq : ouRep ha Y y = ouRep ha Y₁ y + ouRep ha Y₂ y := by
    have := hY₁_eq_sub y hy.1; linear_combination -this
  rw [hY_eq]
  calc ‖ouRep ha Y₁ y + ouRep ha Y₂ y‖ ≤ ‖ouRep ha Y₁ y‖ + ‖ouRep ha Y₂ y‖ := norm_add_le _ _
    _ ≤ (CK * a ^ 3 + 1) * ((Cloc + CdiscY) * ‖h‖) + CdiscY * ‖h‖ :=
        add_le_add hY₁_y (hY₂_pt y hy)
    _ = ((CK * a ^ 3 + 1) * (Cloc + CdiscY) + CdiscY) * ‖h‖ := by ring

set_option maxHeartbeats 1000000 in
/-- **Hot extension of `Φ_z (S h)` to `[x_h, 3/2]`** via the Kato barrier with zero source
on the retained part: if `S.f ^ 2 ≤ ε_h` on `(x_h, ∞)` with `√ε_h * e^{3 a} ≤ 1`,
`E ≥ cE * P^2` on `[x_h, 2]`, and `|Φ_z (S h) (x_h)| ≤ Cloc * ‖h‖`, then for all `x ∈ [x_h, 3/2]`,
`‖ouRep ha (Φ_z (S h)) x‖ ≤ (Cloc + 2 * CdiscY + 1) * ‖h‖` once the right boundary barrier
`C_br * e^{-γ P / 2} ≤ 1`. -/
theorem fuel_hot_extend_at (Pr : CoupledProfile) (S : Mult)
    {ν μ Ps cE γ CPhi Cloc xh εh KS : ℝ} {z : ℂ}
    (ha1 : 1 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hμ : Pr.μ = μ) (hμ1 : μ ≤ 1) (hPEc : Continuous Pr.E)
    (hzs : ‖z‖ ≤ a / 32)
    {Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΦ : IsResolventOn (commonLin (by linarith : 0 < a) hν1 hν2 Pr.Vm)
      (nonEig (commonLin (by linarith : 0 < a) hν1 hν2 Pr.Vm)) Φ)
    (hzΦ : z ∈ nonEig (commonLin (by linarith : 0 < a) hν1 hν2 Pr.Vm))
    (hPs : 0 < Ps) (hcE : 0 < cE) (hγ : 0 < γ)
    (hxh0 : 0 < xh) (hxh_le : xh < 3 / 2)
    (hγ_small : ν * γ ^ 2 + a * 2 * γ / Ps ≤ cE / 2)
    (hE_lo : ∀ x ∈ Ioo xh 2, cE * Ps ^ 2 ≤ Pr.E x + z.re - μ)
    (hhotS : ∀ x, xh < x → S.f x ^ 2 ≤ εh)
    (hKS0 : 0 ≤ KS) (hKS : ∀ x ∈ Ioc 0 xh, |S.f x| ≤ KS)
    (hCPhi0 : 0 ≤ CPhi) (hΦn : ‖Φ z‖ ≤ CPhi / a)
    (_hCloc0 : 0 ≤ Cloc)
    (hloc_xh : ∀ h : 𝓗, ‖ouRep (by linarith : 0 < a) (Φ z ((S.op : 𝓗 →L[ℂ] 𝓗) h)) xh‖ ≤ Cloc * ‖h‖)
    (hεh_exp : Real.sqrt εh * Real.exp (3 * a) ≤ 1)
    (hright_kill :
      2 * Real.sqrt 2 * (CPhi / a + Real.sqrt (2 * (CPhi / a + (a / 32 + a / 4 + 1) * (CPhi / a) ^ 2))) *
        KS * Real.exp (3 * a) * Real.exp (-(γ * Ps / 2)) ≤ 1)
    (h : 𝓗) :
    let CD := Real.sqrt (2 * (CPhi / a + (a / 32 + a / 4 + 1) * (CPhi / a) ^ 2))
    let CdiscY := 2 * Real.sqrt 2 * (CPhi / a + CD)
    ∀ x ∈ Icc xh (3 / 2),
      ‖ouRep (by linarith : 0 < a) (Φ z ((S.op : 𝓗 →L[ℂ] 𝓗) h)) x‖ ≤
        (Cloc + 2 * CdiscY + 1) * ‖h‖ := by
  intro CD CdiscY
  have ha : 0 < a := by linarith
  have hν0 : 0 < ν := by linarith
  have hCD0 : 0 ≤ CD := Real.sqrt_nonneg _
  have hCdiscY0 : 0 ≤ CdiscY := by positivity
  set S₁ := multHotRetained S xh with hS₁def
  set S₂ := multHotDiscarded S xh εh hhotS with hS₂def
  set Y : 𝓗 := Φ z ((S.op : 𝓗 →L[ℂ] 𝓗) h) with hYdef
  set Y₁ : 𝓗 := Φ z ((S₁.op : 𝓗 →L[ℂ] 𝓗) h) with hY₁def
  set Y₂ : 𝓗 := Φ z ((S₂.op : 𝓗 →L[ℂ] 𝓗) h) with hY₂def
  have hY_add : Y = Y₁ + Y₂ := by
    simp only [hYdef, hY₁def, hY₂def, ← map_add]
    congr 1; exact (mult_hot_split_op S hhotS h).symm
  have hY_mem : Y ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨Y, HΦ.mem z hzΦ _⟩
  have hY₁_mem : Y₁ ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨Y₁, HΦ.mem z hzΦ _⟩
  have hY₂_mem : Y₂ ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨Y₂, HΦ.mem z hzΦ _⟩
  -- Helper: pointwise bound `‖ouRep ha (Φ z f) x‖ ≤ CdiscY * ‖f‖ * e^{3 a}` on `[0, 2]`
  have hpt_of_f : ∀ (f : 𝓗) (x : ℝ), x ∈ Icc (0 : ℝ) 2 →
      ‖ouRep ha (Φ z f) x‖ ≤ CdiscY * ‖f‖ * Real.exp (3 * a) := by
    intro f x hx
    have hfm : Φ z f ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨Φ z f, HΦ.mem z hzΦ f⟩
    have h1 := norm_ouRep_le ha hfm hx.1
    have hn : ‖Φ z f‖ ≤ CPhi / a * ‖f‖ :=
      ((Φ z).le_opNorm f).trans (mul_le_mul_of_nonneg_right hΦn (norm_nonneg f))
    have hform : Real.sqrt (formNormSq ha (Φ z f)) ≤ CD * ‖f‖ := by
      have hf := fuel_formNormSq_le_of_resolvent Pr ha hν1 hν2
        (by rw [hμ]; exact hμ1) HΦ hzΦ hzs hΦn f
      calc Real.sqrt (formNormSq ha (Φ z f))
          ≤ Real.sqrt (2 * (CPhi / a + (a / 32 + a / 4 + 1) * (CPhi / a) ^ 2) * ‖f‖ ^ 2) :=
            Real.sqrt_le_sqrt hf
        _ = CD * ‖f‖ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg f)]
    have hexp : Real.exp (a * (x + 1) ^ 2 / 4) ≤ Real.exp (3 * a) := by
      apply Real.exp_le_exp.mpr
      have : (x + 1) ^ 2 ≤ 12 := by nlinarith [hx.1, hx.2]
      nlinarith
    calc ‖ouRep ha (Φ z f) x‖
        ≤ 2 * Real.sqrt 2 * (‖Φ z f‖ + Real.sqrt (formNormSq ha (Φ z f))) *
            Real.exp (a * (x + 1) ^ 2 / 4) := h1
      _ ≤ 2 * Real.sqrt 2 * (CPhi / a * ‖f‖ + CD * ‖f‖) * Real.exp (3 * a) := by gcongr
      _ = CdiscY * ‖f‖ * Real.exp (3 * a) := by ring
  -- Discarded part `Y₂` on `[0, 2]`
  have hS₂h : ‖(S₂.op : 𝓗 →L[ℂ] 𝓗) h‖ ≤ Real.sqrt εh * ‖h‖ :=
    ((S₂.op : 𝓗 →L[ℂ] 𝓗).le_opNorm h).trans
      (mul_le_mul_of_nonneg_right S₂.norm_op_le (norm_nonneg h))
  have hY₂_pt : ∀ x ∈ Icc (0 : ℝ) 2, ‖ouRep ha Y₂ x‖ ≤ CdiscY * ‖h‖ := fun x hx => by
    calc ‖ouRep ha Y₂ x‖ ≤ CdiscY * ‖(S₂.op : 𝓗 →L[ℂ] 𝓗) h‖ * Real.exp (3 * a) := hpt_of_f _ x hx
      _ ≤ CdiscY * (Real.sqrt εh * ‖h‖) * Real.exp (3 * a) := by gcongr
      _ = CdiscY * (Real.sqrt εh * Real.exp (3 * a)) * ‖h‖ := by ring
      _ ≤ CdiscY * 1 * ‖h‖ := by gcongr
      _ = CdiscY * ‖h‖ := by ring
  -- Retained part `Y₁`: boundary bounds at `xh` and `2`
  have hY₁_eq_sub : ∀ x : ℝ, 0 ≤ x → ouRep ha Y₁ x = ouRep ha Y x - ouRep ha Y₂ x := by
    intro x hx
    have := ouRep_add_of_mem ha hY₁_mem hY₂_mem (by rw [← hY_add]; exact hY_mem) hx
    rw [← hY_add] at this
    linear_combination -this
  have hMbl_bd : ‖ouRep ha Y₁ xh‖ ≤ (Cloc + CdiscY) * ‖h‖ := by
    rw [hY₁_eq_sub xh hxh0.le]
    calc ‖ouRep ha Y xh - ouRep ha Y₂ xh‖
        ≤ ‖ouRep ha Y xh‖ + ‖ouRep ha Y₂ xh‖ := norm_sub_le _ _
      _ ≤ Cloc * ‖h‖ + CdiscY * ‖h‖ :=
          add_le_add (hloc_xh h) (hY₂_pt xh ⟨hxh0.le, by linarith⟩)
      _ = (Cloc + CdiscY) * ‖h‖ := by ring
  have hS₁h : ‖(S₁.op : 𝓗 →L[ℂ] 𝓗) h‖ ≤ KS * ‖h‖ := by
    have hsq_le : ‖(S₁.op : 𝓗 →L[ℂ] 𝓗) h‖ ^ 2 ≤ (KS * ‖h‖) ^ 2 := by
      rw [norm_sq_eq_integral_ouW ((S₁.op : 𝓗 →L[ℂ] 𝓗) h), mul_pow, norm_sq_eq_integral_ouW h,
        ← integral_const_mul]
      refine setIntegral_mono_ae_restrict
        ((AgmonScalar.integrableOn_sq_of_memLp ha (Lp.memLp ((S₁.op : 𝓗 →L[ℂ] 𝓗) h))).congr_fun
          (fun x _ => mul_comm _ _) measurableSet_Ioi)
        (((AgmonScalar.integrableOn_sq_of_memLp ha (Lp.memLp h)).congr_fun
          (fun x _ => mul_comm _ _) measurableSet_Ioi).const_mul (KS ^ 2)) ?_
      have hac := (ouMeasure_ac a).ae_le (S₁.op_ae h)
      filter_upwards [hac, ae_restrict_mem measurableSet_Ioi] with x hx hx0
      rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      have hbd : |S₁.f x| ≤ KS := by
        simp only [hS₁def, multHotRetained]
        split_ifs with hxle
        · exact hKS x ⟨hx0, hxle⟩
        · rw [abs_zero]; exact hKS0
      have hsq' : |S₁.f x| ^ 2 ≤ KS ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hbd 2
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq' (sq_nonneg ‖(h : ℝ → ℂ) x‖))
        (ouW_pos a x).le
      linarith [show KS ^ 2 * (‖(h : ℝ → ℂ) x‖ ^ 2 * ouW a x) =
        KS ^ 2 * ‖(h : ℝ → ℂ) x‖ ^ 2 * ouW a x by ring]
    nlinarith [norm_nonneg ((S₁.op : 𝓗 →L[ℂ] 𝓗) h), mul_nonneg hKS0 (norm_nonneg h)]
  have hMbr_bd : ‖ouRep ha Y₁ 2‖ ≤ CdiscY * KS * Real.exp (3 * a) * ‖h‖ := by
    calc ‖ouRep ha Y₁ 2‖ ≤ CdiscY * ‖(S₁.op : 𝓗 →L[ℂ] 𝓗) h‖ * Real.exp (3 * a) :=
          hpt_of_f _ 2 ⟨by norm_num, le_rfl⟩
      _ ≤ CdiscY * (KS * ‖h‖) * Real.exp (3 * a) := by gcongr
      _ = CdiscY * KS * Real.exp (3 * a) * ‖h‖ := by ring
  -- Classical homogeneous ODE for `Y₁` on `(xh, 2)`
  set u₁ : ouDomain ha := ⟨Y₁, HΦ.mem z hzΦ _⟩ with hu₁def
  have hu₁_eq : z • (u₁ : 𝓗) - commonLin ha hν1 hν2 Pr.Vm u₁ = ((S₁.op : 𝓗 →L[ℂ] 𝓗) h) :=
    HΦ.right z hzΦ _
  have hVm_eq : ∀ y, Pr.Vm.f y = μ - Pr.E y := fun y => by
    show Pr.μ - Pr.E y = μ - Pr.E y; rw [hμ]
  have hVc : Continuous Pr.Vm.f := by
    have : Pr.Vm.f = fun y => μ - Pr.E y := funext hVm_eq
    rw [this]; exact continuous_const.sub hPEc
  set g₁ : ℝ → ℂ := fun y => (S₁.f y : ℂ) * (h : ℝ → ℂ) y with hg₁def
  have hGg₁ : (((S₁.op : 𝓗 →L[ℂ] 𝓗) h : 𝓗) : ℝ → ℂ) =ᵐ[ouMeasure a] g₁ := S₁.op_ae h
  have hg₁0 : ∀ y ∈ Ioo xh 2, g₁ y = 0 := fun y hy => by
    simp [hg₁def, hS₁def, multHotRetained, not_le.mpr hy.1]
  have hgc : ContinuousOn g₁ (Ioo xh 2) :=
    (continuousOn_const (c := (0 : ℂ))).congr fun y hy => hg₁0 y hy
  have hνc : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν0.ne'
  set u'' : ℝ → ℂ := fun y =>
    (ν : ℂ)⁻¹ * (((a * y : ℝ) : ℂ) * ouRepD ha u₁ y + (z - μ + Pr.E y) * ouRep ha Y₁ y)
  have hu₁' : ∀ y ∈ Ioo xh 2, HasDerivAt (ouRepD ha u₁) (u'' y) y := fun y hy => by
    have h1 := fuel_sol_classical_Ioo ha hν1 hν2 hVm_eq hVc u₁ hu₁_eq hxh0.le hgc hGg₁ hy
    rw [hg₁0 y hy, sub_zero] at h1
    exact h1
  have hode : ∀ y ∈ Ioo xh 2,
      -(ν : ℂ) * u'' y + ((a * y : ℝ) : ℂ) * ouRepD ha u₁ y +
        (((Pr.E y + z.re - μ : ℝ) : ℂ) + (z.im : ℂ) * I) * ouRep ha Y₁ y = 0 := fun y _ => by
    simp only [u'']
    have hz_eq : z - (μ : ℂ) + (Pr.E y : ℂ) =
        ((Pr.E y + z.re - μ : ℝ) : ℂ) + (z.im : ℂ) * I := by
      have hre := Complex.re_add_im z
      push_cast; linear_combination -hre
    rw [hz_eq]; field_simp [hνc]; ring
  have hbar := hot_kato_barrier (a := a) (ν := ν) (μ := μ) (P := Ps) (cE := cE) (γ := γ)
    (s := xh) (b_end := 2) (Mbl := (Cloc + CdiscY) * ‖h‖)
    (Mbr := CdiscY * KS * Real.exp (3 * a) * ‖h‖) (Ms := 0) (z := z) (E := Pr.E)
    (u := ouRep ha Y₁) (u' := ouRepD ha u₁) (u'' := u'') (F := fun _ => 0)
    ha hν0 hPs hcE hγ hxh0 (by linarith) (by positivity) (by positivity) le_rfl
    hγ_small hE_lo (fun x hx => (ouRep_domain ha u₁).2.2.1 x hx) hu₁' hode
    (fun x _ => by rw [norm_zero]; positivity) hMbl_bd hMbr_bd
  intro x hx
  have hx0 : 0 ≤ x := hxh0.le.trans hx.1
  have hY₁_x : ‖ouRep ha Y₁ x‖ ≤ ((Cloc + CdiscY) + 1) * ‖h‖ := by
    have hb := hbar x ⟨hx.1, by linarith [hx.2]⟩
    have hexp1 : Real.exp (-(γ * Ps * (x - xh))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ γ * Ps * (x - xh) := mul_nonneg (mul_nonneg hγ.le hPs.le) (by linarith [hx.1])
      linarith
    have hexp2 : Real.exp (-(γ * Ps * (2 - x))) ≤ Real.exp (-(γ * Ps / 2)) := by
      apply Real.exp_le_exp.mpr
      have h1 : γ * Ps / 2 ≤ γ * Ps * (2 - x) := by
        have hgp := (mul_pos hγ hPs).le
        have : (1 / 2 : ℝ) ≤ 2 - x := by linarith [hx.2]
        nlinarith only [hgp, this]
      linarith
    have h1 : (Cloc + CdiscY) * ‖h‖ * Real.exp (-(γ * Ps * (x - xh))) ≤ (Cloc + CdiscY) * ‖h‖ :=
      mul_le_of_le_one_right (by positivity) hexp1
    have h2 : CdiscY * KS * Real.exp (3 * a) * ‖h‖ * Real.exp (-(γ * Ps * (2 - x))) ≤ ‖h‖ := by
      calc CdiscY * KS * Real.exp (3 * a) * ‖h‖ * Real.exp (-(γ * Ps * (2 - x)))
          ≤ CdiscY * KS * Real.exp (3 * a) * ‖h‖ * Real.exp (-(γ * Ps / 2)) :=
            mul_le_mul_of_nonneg_left hexp2 (by positivity)
        _ = (CdiscY * KS * Real.exp (3 * a) * Real.exp (-(γ * Ps / 2))) * ‖h‖ := by ring
        _ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right hright_kill (norm_nonneg h)
        _ = ‖h‖ := one_mul _
    linarith only [hb, h1, h2]
  have hY_eq : ouRep ha Y x = ouRep ha Y₁ x + ouRep ha Y₂ x := by
    have := hY₁_eq_sub x hx0; linear_combination -this
  rw [hY_eq]
  calc ‖ouRep ha Y₁ x + ouRep ha Y₂ x‖ ≤ ‖ouRep ha Y₁ x‖ + ‖ouRep ha Y₂ x‖ := norm_add_le _ _
    _ ≤ ((Cloc + CdiscY) + 1) * ‖h‖ + CdiscY * ‖h‖ :=
        add_le_add hY₁_x (hY₂_pt x ⟨hx0, by linarith [hx.2]⟩)
    _ = (Cloc + 2 * CdiscY + 1) * ‖h‖ := by ring

end ExtendFuelAt

/-! ### Section 3: Point-level transfer & coupled local amplitude on `[1 - 1/(2a), 1 + 1/(2a)]` -/

section PointAmplitude

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- Elementary Gaussian undo bound on `[0, 1 + 1/(2a)]`:
`exp(a * x^2 / 4) ≤ exp 1 * √(Pstar a)` for `a ≥ 1`. -/
lemma exp_quarter_le_exp_sqrt_Pstar {a x : ℝ} (ha1 : 1 ≤ a) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1 + 1 / (2 * a)) :
    Real.exp (a * x ^ 2 / 4) ≤ Real.exp 1 * Real.sqrt (Pstar a) := by
  have ha0 : 0 < a := by linarith
  have hP := (Pstar_bounds ha1).1
  have hsa1 : 1 ≤ Real.sqrt a := Real.one_le_sqrt.mpr ha1
  have hexp_P : Real.exp (a / 2) ≤ Pstar a := by
    calc Real.exp (a / 2) = 1 * Real.exp (a / 2) := (one_mul _).symm
      _ ≤ Real.sqrt a * Real.exp (a / 2) := mul_le_mul_of_nonneg_right hsa1 (Real.exp_pos _).le
      _ ≤ Pstar a := hP
  have hexp_q : Real.exp (a / 4) ≤ Real.sqrt (Pstar a) := by
    have hsq : Real.exp (a / 4) ^ 2 = Real.exp (a / 2) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [← Real.sqrt_sq (Real.exp_pos (a / 4)).le, hsq]
    exact Real.sqrt_le_sqrt hexp_P
  have hquad : a * x ^ 2 / 4 ≤ a / 4 + 1 := by
    have hxsq : x ^ 2 ≤ (1 + 1 / (2 * a)) ^ 2 := pow_le_pow_left₀ hx0 hx1 2
    have h1 : a * (1 + 1 / (2 * a)) ^ 2 / 4 = a / 4 + 1 / 4 + 1 / (16 * a) := by
      field_simp [ha0.ne']; ring
    have h2 : 1 / (16 * a) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h3 : a * x ^ 2 / 4 ≤ a * (1 + 1 / (2 * a)) ^ 2 / 4 := by
      apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxsq ha0.le) (by norm_num)
    linarith
  calc Real.exp (a * x ^ 2 / 4) ≤ Real.exp (a / 4 + 1) := Real.exp_le_exp.mpr hquad
    _ = Real.exp 1 * Real.exp (a / 4) := by rw [Real.exp_add, mul_comm]
    _ ≤ Real.exp 1 * Real.sqrt (Pstar a) := mul_le_mul_of_nonneg_left hexp_q (Real.exp_pos _).le

lemma sub_mem_formDomain' (ha : 0 < a) {u v : 𝓗} (hu : u ∈ formDomain ha)
    (hv : v ∈ formDomain ha) : u - v ∈ formDomain ha := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ v]
  exact add_mem_formDomain ha hu (smul_mem_formDomain ha (-1) hv)

lemma ouRep_sub_of_mem' (ha : 0 < a) {u v : 𝓗} (hu : u ∈ formDomain ha)
    (hv : v ∈ formDomain ha) (huv : u - v ∈ formDomain ha) {x : ℝ} (hx : 0 ≤ x) :
    ouRep ha (u - v) x = ouRep ha u x - ouRep ha v x := by
  have heq : u - v = u + (-1 : ℂ) • v := by rw [neg_one_smul, sub_eq_add_neg]
  have h1 := ouRep_add_of_mem ha hu (smul_mem_formDomain ha (-1) hv) (by rwa [← heq]) hx
  have h2 := ouRep_smul_of_mem ha (-1 : ℂ) hv (smul_mem_formDomain ha (-1) hv) hx
  rw [← heq] at h1
  rw [h1, h2]; ring

/-- Universal scalar row constant from `BurnRows3a.scalar_conjRep_bounds`, packaged as a
single definition to avoid unfolding nested `√√` chains during elaboration. -/
noncomputable def scalarRowConst (δ Bz A_s : ℝ) : ℝ :=
  let Dφ := 2 * (A_s + (Bz + 2) * A_s ^ 2)
  let CΓ := Real.sqrt (Real.sqrt (16 / δ ^ 3 + 32 / δ ^ 4))
  let CΦ := Real.sqrt (Real.sqrt (4 * A_s ^ 2 * (Dφ + A_s ^ 2 / 2)))
  let CK := Real.sqrt (Real.sqrt (4 * ((9 + 6 / δ) * A_s) ^ 2 *
    (16 * Dφ + ((9 + 6 / δ) * A_s) ^ 2 / 2)))
  max CΓ (max CΦ CK)

lemma scalarRowConst_nonneg (δ Bz A_s : ℝ) : 0 ≤ scalarRowConst δ Bz A_s :=
  le_trans (Real.sqrt_nonneg _) (le_max_left _ _)

/-- **Point-level transferred column bounds and full coupled local amplitude** on
`[1 - 1/(2a), 1 + 1/(2a)]`: given
* extended column bounds at `z₀` (`‖Φ z₀ (√r h)(x)‖ ≤ C₀_Φ ‖h‖`, `‖𝒦 z₀ (√r h)(x)‖ ≤ C₀_K ‖h‖`),
* global Hilbert–Schmidt column bounds at `z₀` (`‖Φ z₀ √r‖ ≤ κ₀_Φ / √P`, `‖𝒦 z₀ √r‖ ≤ κ₀_K / √P`),
* scalar resolvent norm bounds at `z` (`‖Γ z‖, ‖Φ z‖, ‖𝒦 z‖ ≤ A_s / a`),
* reaction row bounds at `z` (`‖√r Γ z‖, ‖√r 𝒦 z‖ ≤ ρ_r √P`),
* Schur inverse bound at `z` (`‖(1 - S_z)⁻¹‖ ≤ M_w`),
then for every `x ∈ [0, 1 + 1/(2a)]` where the `z₀` column bounds hold, and every `g : 𝓗 × 𝓗`,
`‖ouRep ha (R z g).1 x‖ + ‖ouRep ha (R z g).2 x‖ ≤ C_tot * √P * ‖g‖`. -/
theorem prelow_amplitude_point (Pr : CoupledProfile) (ha : 0 < a) (ha1 : 1 ≤ a) {ν : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hν0 : 0 < ν) (hμ0 : 0 ≤ Pr.μ) (hμ1 : Pr.μ ≤ 1)
    {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm) (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    {R : ℂ → (𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗)}
    (HR : IsResolventOn (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))
      (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))) R)
    {z₀ z : ℂ} {δ Bz : ℝ} (hδ : 0 < δ) (hBz : 1 ≤ Bz)
    (hz8 : -(a / 8) ≤ z.re) (hzδ : δ * a ≤ ‖z‖) (hz_norm : ‖z‖ ≤ Bz * a) (hz₀_norm : ‖z₀‖ ≤ a)
    (hz₀Γ : z₀ ∈ nonEig (ouGenLin ha)) (hz₀Φ : z₀ ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm))
    (hzΓ : z ∈ nonEig (ouGenLin ha)) (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm))
    (hzR : z ∈ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)))
    (hu : IsUnit (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z)))
    {P A_s C₀_Φ C₀_K κ₀_Φ κ₀_K ρ_r Mw : ℝ}
    (hP : 0 < P) (hA_s : 0 ≤ A_s) (hC₀_Φ : 0 ≤ C₀_Φ) (hC₀_K : 0 ≤ C₀_K)
    (hκ₀_Φ : 0 ≤ κ₀_Φ) (hκ₀_K : 0 ≤ κ₀_K) (hρ_r : 0 ≤ ρ_r) (hMw : 0 ≤ Mw)
    (hΦn : ‖Φ z‖ ≤ A_s / a)
    (hκΦ : ∀ h : 𝓗, ‖Φ z₀ (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) h)‖ ≤ κ₀_Φ / Real.sqrt P * ‖h‖)
    (hκK : ∀ h : 𝓗, ‖(Γ z₀).comp (1 - (Pr.ME.op : 𝓗 →L[ℂ] 𝓗).comp (Φ z₀))
      (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) h)‖ ≤ κ₀_K / Real.sqrt P * ‖h‖)
    (hρΓ : ∀ f : 𝓗, ‖((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) (Γ z f)‖ ≤ ρ_r * Real.sqrt P * ‖f‖)
    (hρK : ∀ f : 𝓗, ‖((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗)
      ((Γ z).comp (1 - (Pr.ME.op : 𝓗 →L[ℂ] 𝓗).comp (Φ z)) f)‖ ≤ ρ_r * Real.sqrt P * ‖f‖)
    (hW : ‖Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z))‖ ≤ Mw)
    {x : ℝ} (hx0 : 0 ≤ x) (hGx : Real.exp (a * x ^ 2 / 4) ≤ Real.exp 1 * Real.sqrt P)
    (hcol₀_Φ : ∀ h : 𝓗, ‖ouRep ha (Φ z₀ (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) h)) x‖ ≤ C₀_Φ * ‖h‖)
    (hcol₀_K : ∀ h : 𝓗, ‖ouRep ha ((Γ z₀).comp (1 - (Pr.ME.op : 𝓗 →L[ℂ] 𝓗).comp (Φ z₀))
      (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) h)) x‖ ≤ C₀_K * ‖h‖) :
    let Cs := scalarRowConst δ Bz A_s
    let Ccol_Φ := C₀_Φ + (Bz + 1) * a * (Real.exp 1 * Cs) * κ₀_Φ
    let Ccol_K := C₀_K + (Bz + 1) * a * (Real.exp 1 * Cs) * (κ₀_K + 2 * κ₀_Φ)
    (∀ h : 𝓗,
      ‖ouRep ha (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) h)) x‖ ≤ Ccol_Φ * ‖h‖ ∧
      ‖ouRep ha ((Γ z).comp (1 - (Pr.ME.op : 𝓗 →L[ℂ] 𝓗).comp (Φ z))
        (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) h)) x‖ ≤ Ccol_K * ‖h‖) ∧
    (∀ g : 𝓗 × 𝓗,
      ‖ouRep ha (R z g).1 x‖ + ‖ouRep ha (R z g).2 x‖ ≤
        (6 * Real.exp 1 * Cs + (Ccol_Φ + Ccol_K) * (5 * Mw * ρ_r)) * Real.sqrt P * ‖g‖) := by
  intro Cs Ccol_Φ Ccol_K
  set 𝒦 : ℂ → 𝓗 →L[ℂ] 𝓗 := fun w => (Γ w).comp (1 - (Pr.ME.op : 𝓗 →L[ℂ] 𝓗).comp (Φ w))
  have hPsq : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP
  have hCs0 : 0 ≤ Cs := scalarRowConst_nonneg δ Bz A_s
  -- Global scalar `ouRep` bounds at `x` from `BurnRows3a.scalar_conjRep_bounds`
  have hsc := (scalar_conjRep_bounds Pr ha ha1 hν1 hν2 hδ (by linarith) hA_s hμ0 hμ1
    HΓ HΦ hzΓ hzΦ hz8 hzδ hz_norm hΦn).2
  have ha34 : a ^ (-(3 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ha1 (by norm_num)
  have hsc_rep : ∀ f : 𝓗,
      ‖ouRep ha (Γ z f) x‖ ≤ Real.exp 1 * Cs * Real.sqrt P * ‖f‖ ∧
      ‖ouRep ha (Φ z f) x‖ ≤ Real.exp 1 * Cs * Real.sqrt P * ‖f‖ ∧
      ‖ouRep ha (𝒦 z f) x‖ ≤ Real.exp 1 * Cs * Real.sqrt P * ‖f‖ := by
    intro f
    obtain ⟨h1, h2, h3⟩ := hsc f x hx0
    have hsc_one : ∀ {u : 𝓗} {Cu : ℝ}, Cu ≤ Cs →
        ‖conjRep ha u x‖ ≤ Cu * a ^ (-(3 / 4 : ℝ)) * ‖f‖ →
        ‖ouRep ha u x‖ ≤ Real.exp 1 * Cs * Real.sqrt P * ‖f‖ := by
      intro u Cu hCu hcj
      rw [norm_ouRep_eq_exp_mul_conjRep ha u x]
      have hcj' : ‖conjRep ha u x‖ ≤ Cs * ‖f‖ := by
        calc ‖conjRep ha u x‖ ≤ Cu * a ^ (-(3 / 4 : ℝ)) * ‖f‖ := hcj
          _ ≤ (Cs * 1) * ‖f‖ := mul_le_mul_of_nonneg_right
              (mul_le_mul hCu ha34 (Real.rpow_nonneg ha.le _) hCs0) (norm_nonneg f)
          _ = Cs * ‖f‖ := by ring
      calc Real.exp (a * x ^ 2 / 4) * ‖conjRep ha u x‖
          ≤ (Real.exp 1 * Real.sqrt P) * (Cs * ‖f‖) :=
            mul_le_mul hGx hcj' (norm_nonneg _) (by positivity)
        _ = Real.exp 1 * Cs * Real.sqrt P * ‖f‖ := by ring
    exact ⟨hsc_one (le_max_left _ _) h1,
      hsc_one ((le_max_left _ _).trans (le_max_right _ _)) h2,
      hsc_one ((le_max_right _ _).trans (le_max_right _ _)) h3⟩
  -- Transfer `z₀ → z` for `Φ z (√r h)` and `𝒦 z (√r h)`
  have hdz : ‖z₀ - z‖ ≤ (Bz + 1) * a := by
    calc ‖z₀ - z‖ ≤ ‖z₀‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ a + Bz * a := add_le_add hz₀_norm hz_norm
      _ = (Bz + 1) * a := by ring
  have hΦ_tr := resolvent_transfer_Phi Pr ha hν1 hν2.le HΦ hzΦ hz₀Φ
  have hK_tr := resolvent_transfer_K Pr ha hν1 hν2.le HΓ HΦ hzΓ hz₀Γ hzΦ hz₀Φ
  have hcols : ∀ h : 𝓗,
      ‖ouRep ha (Φ z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) h)) x‖ ≤ Ccol_Φ * ‖h‖ ∧
      ‖ouRep ha (𝒦 z (((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) h)) x‖ ≤ Ccol_K * ‖h‖ := by
    intro h
    set srh : 𝓗 := ((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗) h
    have hΦ_eq : Φ z srh = Φ z₀ srh + (z₀ - z) • Φ z (Φ z₀ srh) := by
      have := congrArg (fun T : 𝓗 →L[ℂ] 𝓗 => T srh) hΦ_tr
      simpa only [add_apply, smul_apply, ContinuousLinearMap.comp_apply] using this
    have hK_eq : 𝒦 z srh = 𝒦 z₀ srh + (z₀ - z) • Γ z (𝒦 z₀ srh) -
        (z₀ - z) • (Γ z (Φ z₀ srh) - 𝒦 z (Φ z₀ srh)) := by
      have := congrArg (fun T : 𝓗 →L[ℂ] 𝓗 => T srh) hK_tr
      simpa only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply, 𝒦] using this
    have hmΦ0 : Φ z₀ srh ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, HΦ.mem z₀ hz₀Φ _⟩
    have hmΦ1 : Φ z (Φ z₀ srh) ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, HΦ.mem z hzΦ _⟩
    have hmK0 : 𝒦 z₀ srh ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, HΓ.mem z₀ hz₀Γ _⟩
    have hmG1 : Γ z (𝒦 z₀ srh) ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, HΓ.mem z hzΓ _⟩
    have hmG2 : Γ z (Φ z₀ srh) ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, HΓ.mem z hzΓ _⟩
    have hmK2 : 𝒦 z (Φ z₀ srh) ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, HΓ.mem z hzΓ _⟩
    constructor
    · have hrep : ouRep ha (Φ z srh) x =
          ouRep ha (Φ z₀ srh) x + (z₀ - z) * ouRep ha (Φ z (Φ z₀ srh)) x := by
        rw [hΦ_eq, ouRep_add_of_mem ha hmΦ0 (smul_mem_formDomain ha _ hmΦ1)
          (add_mem_formDomain ha hmΦ0 (smul_mem_formDomain ha _ hmΦ1)) hx0,
          ouRep_smul_of_mem ha (z₀ - z) hmΦ1 (smul_mem_formDomain ha _ hmΦ1) hx0]
      rw [hrep]
      have h2 : ‖ouRep ha (Φ z (Φ z₀ srh)) x‖ ≤ Real.exp 1 * Cs * κ₀_Φ * ‖h‖ := by
        calc ‖ouRep ha (Φ z (Φ z₀ srh)) x‖
            ≤ Real.exp 1 * Cs * Real.sqrt P * ‖Φ z₀ srh‖ := (hsc_rep _).2.1
          _ ≤ Real.exp 1 * Cs * Real.sqrt P * (κ₀_Φ / Real.sqrt P * ‖h‖) :=
              mul_le_mul_of_nonneg_left (hκΦ h) (by positivity)
          _ = Real.exp 1 * Cs * κ₀_Φ * ‖h‖ := by field_simp [hPsq.ne']
      calc ‖ouRep ha (Φ z₀ srh) x + (z₀ - z) * ouRep ha (Φ z (Φ z₀ srh)) x‖
          ≤ ‖ouRep ha (Φ z₀ srh) x‖ + ‖z₀ - z‖ * ‖ouRep ha (Φ z (Φ z₀ srh)) x‖ := by
            refine (norm_add_le _ _).trans ?_; rw [norm_mul]
        _ ≤ C₀_Φ * ‖h‖ + ((Bz + 1) * a) * (Real.exp 1 * Cs * κ₀_Φ * ‖h‖) :=
            add_le_add (hcol₀_Φ h) (mul_le_mul hdz h2 (norm_nonneg _) (by positivity))
        _ = Ccol_Φ * ‖h‖ := by ring
    · have hrep : ouRep ha (𝒦 z srh) x =
          ouRep ha (𝒦 z₀ srh) x + (z₀ - z) * ouRep ha (Γ z (𝒦 z₀ srh)) x -
            (z₀ - z) * (ouRep ha (Γ z (Φ z₀ srh)) x - ouRep ha (𝒦 z (Φ z₀ srh)) x) := by
        have hmA : 𝒦 z₀ srh + (z₀ - z) • Γ z (𝒦 z₀ srh) ∈ formDomain ha :=
          add_mem_formDomain ha hmK0 (smul_mem_formDomain ha _ hmG1)
        have hmD : Γ z (Φ z₀ srh) - 𝒦 z (Φ z₀ srh) ∈ formDomain ha := sub_mem_formDomain' ha hmG2 hmK2
        have hmB : (z₀ - z) • (Γ z (Φ z₀ srh) - 𝒦 z (Φ z₀ srh)) ∈ formDomain ha :=
          smul_mem_formDomain ha _ hmD
        rw [hK_eq, ouRep_sub_of_mem' ha hmA hmB (sub_mem_formDomain' ha hmA hmB) hx0,
          ouRep_add_of_mem ha hmK0 (smul_mem_formDomain ha _ hmG1) hmA hx0,
          ouRep_smul_of_mem ha (z₀ - z) hmG1 (smul_mem_formDomain ha _ hmG1) hx0,
          ouRep_smul_of_mem ha (z₀ - z) hmD hmB hx0,
          ouRep_sub_of_mem' ha hmG2 hmK2 hmD hx0]
      rw [hrep]
      have hG1 : ‖ouRep ha (Γ z (𝒦 z₀ srh)) x‖ ≤ Real.exp 1 * Cs * κ₀_K * ‖h‖ := by
        calc ‖ouRep ha (Γ z (𝒦 z₀ srh)) x‖
            ≤ Real.exp 1 * Cs * Real.sqrt P * ‖𝒦 z₀ srh‖ := (hsc_rep _).1
          _ ≤ Real.exp 1 * Cs * Real.sqrt P * (κ₀_K / Real.sqrt P * ‖h‖) :=
              mul_le_mul_of_nonneg_left (hκK h) (by positivity)
          _ = Real.exp 1 * Cs * κ₀_K * ‖h‖ := by field_simp [hPsq.ne']
      have hG2 : ‖ouRep ha (Γ z (Φ z₀ srh)) x - ouRep ha (𝒦 z (Φ z₀ srh)) x‖ ≤
          2 * (Real.exp 1 * Cs * κ₀_Φ * ‖h‖) := by
        have ha1' : ‖ouRep ha (Γ z (Φ z₀ srh)) x‖ ≤ Real.exp 1 * Cs * κ₀_Φ * ‖h‖ := by
          calc ‖ouRep ha (Γ z (Φ z₀ srh)) x‖
              ≤ Real.exp 1 * Cs * Real.sqrt P * ‖Φ z₀ srh‖ := (hsc_rep _).1
            _ ≤ Real.exp 1 * Cs * Real.sqrt P * (κ₀_Φ / Real.sqrt P * ‖h‖) :=
                mul_le_mul_of_nonneg_left (hκΦ h) (by positivity)
            _ = Real.exp 1 * Cs * κ₀_Φ * ‖h‖ := by field_simp [hPsq.ne']
        have ha2' : ‖ouRep ha (𝒦 z (Φ z₀ srh)) x‖ ≤ Real.exp 1 * Cs * κ₀_Φ * ‖h‖ := by
          calc ‖ouRep ha (𝒦 z (Φ z₀ srh)) x‖
              ≤ Real.exp 1 * Cs * Real.sqrt P * ‖Φ z₀ srh‖ := (hsc_rep _).2.2
            _ ≤ Real.exp 1 * Cs * Real.sqrt P * (κ₀_Φ / Real.sqrt P * ‖h‖) :=
                mul_le_mul_of_nonneg_left (hκΦ h) (by positivity)
            _ = Real.exp 1 * Cs * κ₀_Φ * ‖h‖ := by field_simp [hPsq.ne']
        calc ‖ouRep ha (Γ z (Φ z₀ srh)) x - ouRep ha (𝒦 z (Φ z₀ srh)) x‖
            ≤ ‖ouRep ha (Γ z (Φ z₀ srh)) x‖ + ‖ouRep ha (𝒦 z (Φ z₀ srh)) x‖ := norm_sub_le _ _
          _ ≤ Real.exp 1 * Cs * κ₀_Φ * ‖h‖ + Real.exp 1 * Cs * κ₀_Φ * ‖h‖ := add_le_add ha1' ha2'
          _ = 2 * (Real.exp 1 * Cs * κ₀_Φ * ‖h‖) := by ring
      calc ‖ouRep ha (𝒦 z₀ srh) x + (z₀ - z) * ouRep ha (Γ z (𝒦 z₀ srh)) x -
              (z₀ - z) * (ouRep ha (Γ z (Φ z₀ srh)) x - ouRep ha (𝒦 z (Φ z₀ srh)) x)‖
          ≤ ‖ouRep ha (𝒦 z₀ srh) x‖ + ‖z₀ - z‖ * ‖ouRep ha (Γ z (𝒦 z₀ srh)) x‖ +
              ‖z₀ - z‖ * ‖ouRep ha (Γ z (Φ z₀ srh)) x - ouRep ha (𝒦 z (Φ z₀ srh)) x‖ := by
            have h1 := norm_sub_le (ouRep ha (𝒦 z₀ srh) x + (z₀ - z) * ouRep ha (Γ z (𝒦 z₀ srh)) x)
              ((z₀ - z) * (ouRep ha (Γ z (Φ z₀ srh)) x - ouRep ha (𝒦 z (Φ z₀ srh)) x))
            have h2 := norm_add_le (ouRep ha (𝒦 z₀ srh) x) ((z₀ - z) * ouRep ha (Γ z (𝒦 z₀ srh)) x)
            rw [norm_mul] at h1
            rw [norm_mul] at h2
            linarith only [h1, h2]
        _ ≤ C₀_K * ‖h‖ + ((Bz + 1) * a) * (Real.exp 1 * Cs * κ₀_K * ‖h‖) +
              ((Bz + 1) * a) * (2 * (Real.exp 1 * Cs * κ₀_Φ * ‖h‖)) :=
            add_le_add
              (add_le_add (hcol₀_K h) (mul_le_mul hdz hG1 (norm_nonneg _) (by positivity)))
              (mul_le_mul hdz hG2 (norm_nonneg _) (by positivity))
        _ = Ccol_K * ‖h‖ := by ring
  refine ⟨hcols, fun g => ?_⟩
  -- Exact elimination `R z g = elimSol ν sr ME (Γ z) (Φ z) W g`
  have hReq := coupled_eq_elimSol Pr ha hν1 hν2.le hν0 HΓ HΦ HR hzΓ hzΦ hzR hu
  set sr := Pr.Sr hν0
  set W := Ring.inverse (1 - schurOp sr Pr.ME (Γ z) (Φ z))
  set v₀ : 𝓗 := Γ z g.2 + ((ν : ℂ)⁻¹) • Γ z (Pr.ME.op (Φ z g.1))
  set h : 𝓗 := W (sr.op v₀)
  have hGE_eq : Γ z (Pr.ME.op (Φ z g.1)) = Γ z g.1 - 𝒦 z g.1 := by
    simp only [𝒦, ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self, map_sub]
    abel
  have hΓX0 : Γ z (elimX0 ν Pr.ME (Φ z) g) = v₀ := by
    simp only [elimX0, v₀, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', map_add, map_smul]
  have helimH : elimH ν sr Pr.ME (Γ z) (Φ z) W g = h := by
    simp only [elimH, h, ContinuousLinearMap.comp_apply, hΓX0]
  have hU1 : (R z g).1 = Φ z g.1 - (ν : ℂ) • Φ z (sr.op h) := by
    rw [hReq]
    simp only [elimSol, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      sub_apply, smul_apply, ContinuousLinearMap.coe_fst', helimH, map_sub, map_smul]
  have hU2 : (R z g).2 = v₀ + 𝒦 z (sr.op h) := by
    rw [hReq]
    simp only [elimSol, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      add_apply, sub_apply, helimH, map_add, hΓX0, 𝒦, one_apply_eq_self]
  -- Bound `‖h‖ ≤ 5 * Mw * ρ_r * √P * ‖g‖`
  have hνi : ‖((ν : ℂ)⁻¹)‖ ≤ 2 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0, inv_le_comm₀ hν0 two_pos]
    linarith
  have hν_le : ‖(ν : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0]; exact hν2.le
  have hg1 : ‖g.1‖ ≤ ‖g‖ := norm_fst_le g
  have hg2 : ‖g.2‖ ≤ ‖g‖ := norm_snd_le g
  have hsrv0 : ‖sr.op v₀‖ ≤ 5 * ρ_r * Real.sqrt P * ‖g‖ := by
    have heq : sr.op v₀ = sr.op (Γ z g.2) + ((ν : ℂ)⁻¹) • (sr.op (Γ z g.1) - sr.op (𝒦 z g.1)) := by
      simp only [v₀, map_add, map_smul, hGE_eq, map_sub]
    rw [heq]
    have h1 := (hρΓ g.2).trans (mul_le_mul_of_nonneg_left hg2 (by positivity))
    have h2 : ‖sr.op (Γ z g.1) - sr.op (𝒦 z g.1)‖ ≤ 2 * (ρ_r * Real.sqrt P * ‖g‖) := by
      have ha' := (hρΓ g.1).trans (mul_le_mul_of_nonneg_left hg1 (by positivity))
      have hb' := (hρK g.1).trans (mul_le_mul_of_nonneg_left hg1 (by positivity))
      calc ‖sr.op (Γ z g.1) - sr.op (𝒦 z g.1)‖ ≤ ‖sr.op (Γ z g.1)‖ + ‖sr.op (𝒦 z g.1)‖ :=
            norm_sub_le _ _
        _ ≤ ρ_r * Real.sqrt P * ‖g‖ + ρ_r * Real.sqrt P * ‖g‖ := add_le_add ha' hb'
        _ = 2 * (ρ_r * Real.sqrt P * ‖g‖) := by ring
    calc ‖sr.op (Γ z g.2) + ((ν : ℂ)⁻¹) • (sr.op (Γ z g.1) - sr.op (𝒦 z g.1))‖
        ≤ ‖sr.op (Γ z g.2)‖ + ‖((ν : ℂ)⁻¹)‖ * ‖sr.op (Γ z g.1) - sr.op (𝒦 z g.1)‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_smul]
      _ ≤ ρ_r * Real.sqrt P * ‖g‖ + 2 * (2 * (ρ_r * Real.sqrt P * ‖g‖)) :=
          add_le_add h1 (mul_le_mul hνi h2 (norm_nonneg _) zero_le_two)
      _ = 5 * ρ_r * Real.sqrt P * ‖g‖ := by ring
  have hh_norm : ‖h‖ ≤ 5 * Mw * ρ_r * Real.sqrt P * ‖g‖ := by
    calc ‖h‖ ≤ ‖W‖ * ‖sr.op v₀‖ := W.le_opNorm _
      _ ≤ Mw * (5 * ρ_r * Real.sqrt P * ‖g‖) := mul_le_mul hW hsrv0 (norm_nonneg _) hMw
      _ = 5 * Mw * ρ_r * Real.sqrt P * ‖g‖ := by ring
  -- Pointwise bounds on `(R z g).1` and `(R z g).2` at `x`
  have hm_Φg1 : Φ z g.1 ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, HΦ.mem z hzΦ _⟩
  have hm_Φh : Φ z (sr.op h) ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, HΦ.mem z hzΦ _⟩
  have hm_Gg2 : Γ z g.2 ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, HΓ.mem z hzΓ _⟩
  have hm_Gg1 : Γ z g.1 ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, HΓ.mem z hzΓ _⟩
  have hm_Kg1 : 𝒦 z g.1 ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, HΓ.mem z hzΓ _⟩
  have hm_Kh : 𝒦 z (sr.op h) ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, HΓ.mem z hzΓ _⟩
  have hrep1 : ouRep ha (R z g).1 x = ouRep ha (Φ z g.1) x - (ν : ℂ) * ouRep ha (Φ z (sr.op h)) x := by
    rw [hU1, ouRep_sub_of_mem' ha hm_Φg1 (smul_mem_formDomain ha _ hm_Φh)
      (sub_mem_formDomain' ha hm_Φg1 (smul_mem_formDomain ha _ hm_Φh)) hx0,
      ouRep_smul_of_mem ha (ν : ℂ) hm_Φh (smul_mem_formDomain ha _ hm_Φh) hx0]
  have hrep2 : ouRep ha (R z g).2 x =
      ouRep ha (Γ z g.2) x + ((ν : ℂ)⁻¹) * (ouRep ha (Γ z g.1) x - ouRep ha (𝒦 z g.1) x) +
        ouRep ha (𝒦 z (sr.op h)) x := by
    have hv0_eq : v₀ = Γ z g.2 + ((ν : ℂ)⁻¹) • (Γ z g.1 - 𝒦 z g.1) := by
      simp only [v₀, hGE_eq]
    have hm_D : Γ z g.1 - 𝒦 z g.1 ∈ formDomain ha := sub_mem_formDomain' ha hm_Gg1 hm_Kg1
    have hm_v0 : v₀ ∈ formDomain ha := by
      rw [hv0_eq]; exact add_mem_formDomain ha hm_Gg2 (smul_mem_formDomain ha _ hm_D)
    rw [hU2, ouRep_add_of_mem ha hm_v0 hm_Kh (add_mem_formDomain ha hm_v0 hm_Kh) hx0]
    congr 1
    rw [hv0_eq, ouRep_add_of_mem ha hm_Gg2 (smul_mem_formDomain ha _ hm_D)
      (add_mem_formDomain ha hm_Gg2 (smul_mem_formDomain ha _ hm_D)) hx0,
      ouRep_smul_of_mem ha ((ν : ℂ)⁻¹) hm_D (smul_mem_formDomain ha _ hm_D) hx0,
      ouRep_sub_of_mem' ha hm_Gg1 hm_Kg1 hm_D hx0]
  have hU1_bd : ‖ouRep ha (R z g).1 x‖ ≤
      (Real.exp 1 * Cs + Ccol_Φ * (5 * Mw * ρ_r)) * Real.sqrt P * ‖g‖ := by
    rw [hrep1]
    have h1 : ‖ouRep ha (Φ z g.1) x‖ ≤ Real.exp 1 * Cs * Real.sqrt P * ‖g‖ :=
      (hsc_rep g.1).2.1.trans (mul_le_mul_of_nonneg_left hg1 (by positivity))
    have h2 : ‖ouRep ha (Φ z (sr.op h)) x‖ ≤ Ccol_Φ * (5 * Mw * ρ_r * Real.sqrt P * ‖g‖) :=
      (hcols h).1.trans (mul_le_mul_of_nonneg_left hh_norm (by positivity))
    calc ‖ouRep ha (Φ z g.1) x - (ν : ℂ) * ouRep ha (Φ z (sr.op h)) x‖
        ≤ ‖ouRep ha (Φ z g.1) x‖ + ‖(ν : ℂ)‖ * ‖ouRep ha (Φ z (sr.op h)) x‖ := by
          refine (norm_sub_le _ _).trans ?_; rw [norm_mul]
      _ ≤ Real.exp 1 * Cs * Real.sqrt P * ‖g‖ + 1 * (Ccol_Φ * (5 * Mw * ρ_r * Real.sqrt P * ‖g‖)) :=
          add_le_add h1 (mul_le_mul hν_le h2 (norm_nonneg _) zero_le_one)
      _ = (Real.exp 1 * Cs + Ccol_Φ * (5 * Mw * ρ_r)) * Real.sqrt P * ‖g‖ := by ring
  have hU2_bd : ‖ouRep ha (R z g).2 x‖ ≤
      (5 * Real.exp 1 * Cs + Ccol_K * (5 * Mw * ρ_r)) * Real.sqrt P * ‖g‖ := by
    rw [hrep2]
    have h1 : ‖ouRep ha (Γ z g.2) x‖ ≤ Real.exp 1 * Cs * Real.sqrt P * ‖g‖ :=
      (hsc_rep g.2).1.trans (mul_le_mul_of_nonneg_left hg2 (by positivity))
    have h2a : ‖ouRep ha (Γ z g.1) x‖ ≤ Real.exp 1 * Cs * Real.sqrt P * ‖g‖ :=
      (hsc_rep g.1).1.trans (mul_le_mul_of_nonneg_left hg1 (by positivity))
    have h2b : ‖ouRep ha (𝒦 z g.1) x‖ ≤ Real.exp 1 * Cs * Real.sqrt P * ‖g‖ :=
      (hsc_rep g.1).2.2.trans (mul_le_mul_of_nonneg_left hg1 (by positivity))
    have h3 : ‖ouRep ha (𝒦 z (sr.op h)) x‖ ≤ Ccol_K * (5 * Mw * ρ_r * Real.sqrt P * ‖g‖) :=
      (hcols h).2.trans (mul_le_mul_of_nonneg_left hh_norm (by positivity))
    have htri : ‖ouRep ha (Γ z g.2) x + ((ν : ℂ)⁻¹) * (ouRep ha (Γ z g.1) x - ouRep ha (𝒦 z g.1) x) +
        ouRep ha (𝒦 z (sr.op h)) x‖ ≤
        ‖ouRep ha (Γ z g.2) x‖ + ‖((ν : ℂ)⁻¹)‖ * (‖ouRep ha (Γ z g.1) x‖ + ‖ouRep ha (𝒦 z g.1) x‖) +
          ‖ouRep ha (𝒦 z (sr.op h)) x‖ := by
      have t1 := norm_add_le (ouRep ha (Γ z g.2) x + ((ν : ℂ)⁻¹) * (ouRep ha (Γ z g.1) x - ouRep ha (𝒦 z g.1) x))
        (ouRep ha (𝒦 z (sr.op h)) x)
      have t2 := norm_add_le (ouRep ha (Γ z g.2) x) (((ν : ℂ)⁻¹) * (ouRep ha (Γ z g.1) x - ouRep ha (𝒦 z g.1) x))
      have t3 : ‖((ν : ℂ)⁻¹) * (ouRep ha (Γ z g.1) x - ouRep ha (𝒦 z g.1) x)‖ ≤
          ‖((ν : ℂ)⁻¹)‖ * (‖ouRep ha (Γ z g.1) x‖ + ‖ouRep ha (𝒦 z g.1) x‖) := by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
      linarith
    have h2 : ‖((ν : ℂ)⁻¹)‖ * (‖ouRep ha (Γ z g.1) x‖ + ‖ouRep ha (𝒦 z g.1) x‖) ≤
        2 * (Real.exp 1 * Cs * Real.sqrt P * ‖g‖ + Real.exp 1 * Cs * Real.sqrt P * ‖g‖) :=
      mul_le_mul hνi (add_le_add h2a h2b) (by positivity) zero_le_two
    linarith
  linarith

end PointAmplitude


/-! ### Section 4: Family theorems for extended `z₀` columns and coupled local amplitude -/

section FamilyAmplitude

variable {K K' : ℝ → ℝ → ℝ}

/-- Helper: for `a ≥ 1`, `Pstar a ≥ 1`, `Pstar a ≤ 2 * Ps`, and `x ∈ [0, 1 + 1/(2a)]`,
`exp(a * x^2 / 2) ≤ 4 * exp 2 * Ps ^ 2`. -/
private lemma exp_half_sq_le_four_exp2_Ps_sq {a Ps x : ℝ} (ha1 : 1 ≤ a) (hP1 : 1 ≤ Pstar a)
    (hPs : Pstar a ≤ 2 * Ps) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 + 1 / (2 * a)) :
    Real.exp (a * x ^ 2 / 2) ≤ 4 * Real.exp 2 * Ps ^ 2 := by
  have hq := exp_quarter_le_exp_sqrt_Pstar ha1 hx0 hx1
  have hsq : Real.exp (a * x ^ 2 / 2) = Real.exp (a * x ^ 2 / 4) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h2 : Real.exp 1 ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [hsq]
  calc Real.exp (a * x ^ 2 / 4) ^ 2
      ≤ (Real.exp 1 * Real.sqrt (Pstar a)) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le hq 2
    _ = Real.exp 2 * Pstar a := by rw [mul_pow, h2, Real.sq_sqrt (by linarith)]
    _ ≤ Real.exp 2 * Pstar a ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le; nlinarith
    _ ≤ Real.exp 2 * (2 * Ps) ^ 2 := by
        apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hPs 2) (Real.exp_pos _).le
    _ = 4 * Real.exp 2 * Ps ^ 2 := by ring

/-- Helper: `innerTheta s ≤ 1 + |s|` for all `s ∈ ℝ`. -/
lemma innerTheta_le_one_add_abs (s : ℝ) : innerTheta s ≤ 1 + |s| := by
  rcases le_or_gt 0 s with hs | hs
  · linarith [innerTheta_le_one hs, abs_nonneg s]
  · have hftc : ∫ u in s..0, fundY1 u = innerTheta 0 - innerTheta s :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hasDerivAt_innerTheta u)
        ((continuous_iff_continuousAt.mpr fun u => (hasDerivAt_fundY1 u).continuousAt).intervalIntegrable _ _)
    have hlo : ∫ u in s..0, (-1 : ℝ) ≤ ∫ u in s..0, fundY1 u :=
      intervalIntegral.integral_mono_on hs.le intervalIntegrable_const
        ((continuous_iff_continuousAt.mpr fun u => (hasDerivAt_fundY1 u).continuousAt).intervalIntegrable _ _)
        fun u _ => (fundY1_bounds u).1
    rw [intervalIntegral.integral_const, smul_eq_mul] at hlo
    have h0 := innerTheta_le_one le_rfl
    rw [abs_of_neg hs]; linarith

/-- Helper: on `(0, 5/4]`, `asmF K K' β ν y t ≤ 2 * Ps` and hence `|(Pr.Sr hν0).f t| ≤ 2 * Ps ^ 2`. -/
private lemma sr_le_two_Ps_sq_of_Ioc {β ν Ps ξm : ℝ} {y : V5} (Fa : AsmFacts K K' β ν y)
    (Pr : CoupledProfile) (hν0 : 0 < ν) (hν2 : ν ≤ 1)
    (hPE : Pr.E = profE K K' β ν y)
    (hPF : ∀ x, Pr.F x = profE K K' β ν y x * asmF K K' β ν y (max x 0))
    (hPs_def : Ps = asmP K K' β ν y ξm) (hmax : ∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm)
    (hβP : β ≤ Ps) (hPs1 : 1 ≤ Ps) (hβ_1e12 : (10 : ℝ) ^ 12 ≤ β)
    (hP_le_2Ps : Pstar y.2.2.2.1 ≤ 2 * Ps) {t : ℝ} (ht0 : 0 < t) (ht54 : t ≤ 5 / 4) :
    |(Pr.Sr hν0).f t| ≤ 2 * Ps ^ 2 := by
  set a := y.2.2.2.1
  set P := Pstar a
  have hPs0 : 0 < Ps := by linarith
  have hβ0 : 0 < β := by linarith
  have hSf : (Pr.Sr hν0).f t = Real.sqrt (ν⁻¹ * (Pr.E t * asmF K K' β ν y t)) := by
    show Real.sqrt (ν⁻¹ * Pr.F t) = _; rw [hPF t, max_eq_left ht0.le, ← hPE]
  rw [hSf, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hEt_le : Pr.E t ≤ ν * Ps ^ 2 := by
    rw [hPE]; unfold profE; rw [max_eq_left ht0.le]
    have h1 : Real.exp (asmW K K' β ν y t) ≤ Real.exp (asmW K K' β ν y ξm) :=
      Real.exp_le_exp.mpr (hmax t ht0.le)
    have h2 : Real.exp (asmW K K' β ν y ξm) = (ν / 2) * Ps ^ 2 := by
      rw [hPs_def]; unfold asmP
      rw [Real.sq_sqrt (by positivity)]
      field_simp [hν0.ne']
    have h3 : (ν / 2) * Ps ^ 2 ≤ ν * Ps ^ 2 := by nlinarith [sq_nonneg Ps]
    linarith
  have hft_le : asmF K K' β ν y t ≤ 2 * Ps := by
    rcases le_or_gt t (aEll β y) with htl | htl
    · obtain ⟨hf, -, hU0, hU, -⟩ := Fa.cold t ⟨ht0.le, htl⟩
      rw [hf]
      have h1 : β * ν * (cPiece K K' β ν y).1 t ≤ β * 1 * 2 := by
        have hνU : ν * (cPiece K K' β ν y).1 t ≤ 1 * 2 :=
          mul_le_mul hν2 hU hU0.le zero_le_one
        have := mul_le_mul_of_nonneg_left hνU hβ0.le
        linarith only [this]
      linarith only [h1, hβP]
    · rcases le_or_gt t (aR β y) with htR | htR
      · obtain ⟨Δ, hfm, hΔ, -⟩ := Fa.mid t htl htR
        rw [hfm]
        set s := y.1 * (innerC0 + P * (t - 1) + Δ - y.2.1)
        have hθ_le := innerTheta_le_one_add_abs s
        have hζ_abs : |innerC0 + P * (t - 1)| ≤ cutZ β := by
          have h1 := Fa.hηℓ; have h2 := Fa.hηR
          have hP0 := Fa.Pb_pos
          exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
        have hΔ1 : |Δ| ≤ 1 := by
          have hcz : 1 ≤ cutZ β := by unfold cutZ; linarith [Fa.hlog]
          have hcz4 : 1 ≤ cutZ β ^ 4 := one_le_pow₀ hcz
          have h3 : asmEps K K' β ν * cutZ β ≤ asmEps K K' β ν * cutZ β ^ 5 := by
            have h0 : 0 ≤ asmEps K K' β ν * cutZ β := mul_nonneg Fa.hε0.le (by linarith)
            calc asmEps K K' β ν * cutZ β = asmEps K K' β ν * cutZ β * 1 := by ring
              _ ≤ asmEps K K' β ν * cutZ β * cutZ β ^ 4 := mul_le_mul_of_nonneg_left hcz4 h0
              _ = asmEps K K' β ν * cutZ β ^ 5 := by ring
          have h4 : zEps a P (cutZ β) * cutZ β ≤ 32 * asmEps K K' β ν * cutZ β := by
            have := Fa.hzEps; nlinarith
          linarith [Fa.hsmall]
        have hs_le : |s| ≤ 2 * (cutZ β + 2) := by
          have hlam_abs : |y.1| ≤ 2 := abs_le.mpr ⟨by linarith [Fa.hlam1.1], by linarith [Fa.hlam1.2]⟩
          have hs1_abs : |y.2.1| ≤ 1 := abs_le.mpr Fa.hs1
          have hinner : |innerC0 + P * (t - 1) + Δ - y.2.1| ≤ cutZ β + 2 := by
            have t1 := abs_sub (innerC0 + P * (t - 1) + Δ) y.2.1
            have t2 := abs_add_le (innerC0 + P * (t - 1)) Δ
            linarith
          calc |s| = |y.1| * |innerC0 + P * (t - 1) + Δ - y.2.1| := abs_mul _ _
            _ ≤ 2 * (cutZ β + 2) := mul_le_mul hlam_abs hinner (abs_nonneg _) zero_le_two
        linarith [Fa.hPZ]
      · have hf12 := Fa.hotf12 t ⟨htR, by linarith⟩
        have he1 : Real.exp (-(P * (t - aR β y) / 20)) ≤ 1 := by
          rw [Real.exp_le_one_iff]; have := Fa.Pb_pos; nlinarith
        have hA1 : hotA β y.1 y.2.1 ≤ 1 := by
          refine Fa.hA.2.trans ?_; rw [div_le_one (by positivity)]
          have : (10 : ℝ) ^ 12 ≤ β ^ 3 := by nlinarith [pow_nonneg hβ0.le 2]
          linarith
        have : asmF K K' β ν y t ≤ 1 := by
          calc asmF K K' β ν y t ≤ hotA β y.1 y.2.1 * Real.exp (-(P * (t - aR β y) / 20)) := hf12
            _ ≤ 1 * 1 := mul_le_mul hA1 he1 (Real.exp_pos _).le zero_le_one
            _ = 1 := one_mul 1
        linarith
  have hprod : ν⁻¹ * (Pr.E t * asmF K K' β ν y t) ≤ (2 * Ps ^ 2) ^ 2 := by
    have h1 : ν⁻¹ * (Pr.E t * asmF K K' β ν y t) ≤ ν⁻¹ * (ν * Ps ^ 2 * (2 * Ps)) := by
      have hf0' := (Fa.fpos t ht0.le).le
      have hE0' := Pr.hE0 t
      gcongr
    have h2 : ν⁻¹ * (ν * Ps ^ 2 * (2 * Ps)) = 2 * Ps ^ 3 := by field_simp [hν0.ne']
    rw [h2] at h1
    nlinarith [pow_pos hPs0 2]
  calc Real.sqrt (ν⁻¹ * (Pr.E t * asmF K K' β ν y t))
      ≤ Real.sqrt ((2 * Ps ^ 2) ^ 2) := Real.sqrt_le_sqrt hprod
    _ = 2 * Ps ^ 2 := Real.sqrt_sq (by positivity)

private lemma scale_Ps_comparable {K K' : ℝ → ℝ → ℝ} {β ν Ps : ℝ} {y : V5}
    (Fa : AsmFacts K K' β ν y) (hβ_exp20 : Real.exp 20 ≤ β)
    (hratio : |Ps / Pstar y.2.2.2.1 - 1| ≤ 10 ^ 28 * asmEps K K' β ν) :
    Pstar y.2.2.2.1 ≤ 2 * Ps ∧ Ps ≤ 2 * Pstar y.2.2.2.1 := by
  have hβ0 : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβ_exp20
  have hlog20 : 20 ≤ Real.log β := (Real.le_log_iff_exp_le hβ0).mpr hβ_exp20
  have hcz : (10 : ℝ) ≤ cutZ β := by unfold cutZ; linarith only [hlog20]
  have hcz5 : (10 : ℝ) ^ 5 ≤ cutZ β ^ 5 := by
    have := pow_le_pow_left₀ (by norm_num) hcz 5; norm_num at this ⊢; exact this
  have hεs : 10 ^ 28 * asmEps K K' β ν ≤ 1 / 2 := by
    have h1 : 10 ^ 25 * asmEps K K' β ν * 10 ^ 5 ≤ 10 ^ 25 * asmEps K K' β ν * cutZ β ^ 5 :=
      mul_le_mul_of_nonneg_left hcz5 (by have := Fa.hε0; positivity)
    linarith only [h1, Fa.hsmall]
  have hP0 := Fa.Pb_pos
  have h1 := (abs_le.mp (hratio.trans hεs)).1
  have h2 := (abs_le.mp (hratio.trans hεs)).2
  rw [div_sub_one hP0.ne', le_div_iff₀ hP0] at h1
  rw [div_sub_one hP0.ne', div_le_iff₀ hP0] at h2
  exact ⟨by linarith only [h1, hP0], by linarith only [h2, hP0]⟩

set_option maxHeartbeats 2500000 in
/-- **Extended fuel column at `z₀ = (1/64) a` on `[0, 3/2]`**:
`‖ouRep ha (Φ z₀ (√r h)) t‖ ≤ C0_Φ * a ^ 4 * ‖h‖` for all `t ∈ [0, 3/2]` and `h : 𝓗`. -/
private theorem low_z0_fuel_extended_family (hF : ColdFamily K K') {ν : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ C0_Φ : ℝ, 0 ≤ C0_Φ ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀,
      let y := mZero K K' β ν
      let a := y.2.2.2.1
      let z₀ : ℂ := (((1 / 64 : ℝ) * a : ℝ) : ℂ)
      ∃ (ha : 0 < a) (Pr : CoupledProfile)
        (Φ : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)),
        Pr.E = profE K K' β ν y ∧
        Pr.μ = mMu K ν a y.2.2.1 ∧
        (∀ x, Pr.F x = profE K K' β ν y x * asmF K K' β ν y (max x 0)) ∧
        IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm) (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ ∧
        z₀ ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) ∧
        ∀ t ∈ Icc (0 : ℝ) (3 / 2), ∀ h : Lp ℂ 2 (ouMeasure a),
          ‖ouRep ha (Φ z₀ (((Pr.Sr (lt_of_lt_of_le (by norm_num) hν1)).op :
              Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h)) t‖ ≤ C0_Φ * a ^ 4 * ‖h‖ := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ0_pos : (0 : ℝ) < 1 / 64 := by norm_num
  have hρ0_32 : (1 / 64 : ℝ) ≤ 1 / 32 := by norm_num
  obtain ⟨μ₀, hμ₀d⟩ : ∃ μ₀ : ℝ, μ₀ = (1 - ν) / 400 := ⟨_, rfl⟩
  have hμ₀ : 0 < μ₀ := by rw [hμ₀d]; linarith
  have hμ₀s : μ₀ ≤ (1 - ν) / 400 := hμ₀d.le
  have hμ₀1 : μ₀ ≤ 1 := by rw [hμ₀d]; linarith
  obtain ⟨hΩo, hΩK, hΩ0, hΩs, hΩ1, hΩ2⟩ := lowAnnulus_facts (ρ := 1 / 64) (B := 3 / 2)
    hρ0_pos (by norm_num) le_rfl
  obtain ⟨β_thr, _, _, hthr⟩ :=
    lowv4_threshold_family hF hν1 hν2 hμ₀ hμ₀s hΩo hΩK hΩ0 hΩs hΩ1 hΩ2
  obtain ⟨β_fc, hfc⟩ := fuelcommonv4_family_uniform hF
  obtain ⟨_, _, _, Kn, _, _, _, hKn0, β_loc, hloc⟩ :=
    fixedlowv4_localized_family hF hν1 hν2 (ρ := 1 / 64) (B := 3 / 2) hρ0_pos (by norm_num) le_rfl
  obtain ⟨KN, hKN0, hdata⟩ := family_scale_data hF 40 (by norm_num)
  set MW : ℝ := max KN 2000 + 2 with hMWdef
  have hMW0 : 0 ≤ MW := by rw [hMWdef]; positivity
  have hKN_MW : KN ≤ MW := by rw [hMWdef]; linarith [le_max_left KN 2000]
  have hMW2000 : 2000 ≤ MW := by rw [hMWdef]; linarith [le_max_right KN 2000]
  clear_value MW
  obtain ⟨_, _, β_dat, hdat⟩ := hdata MW hKN_MW
  obtain ⟨CL_r, hCL_r0, β_Lr, hLr⟩ :=
    burnlowv4_local_Sr_family hF hν1 hν2 hρ0_pos hρ0_32 (M := MW + 1) (by positivity)
  obtain ⟨β_scale, hscale⟩ := asm_scale hF
  obtain ⟨β_HF, hHF⟩ := hot_fuel_profile_family hF (Astar := 40) (by norm_num)
  obtain ⟨_, _, β_H1, hH1⟩ := profile_H1_fuel hF (M := 10) (by norm_num)
  obtain ⟨a_K, CK, ha_K, hCK, hKratio⟩ :=
    freeH_ratio_annulus hν0 (ρ₁ := 1 / 256) (ρ₂ := 1 / 128) (by norm_num) (by norm_num)
  obtain ⟨A₀, M₀, hA₀, hM₀1, hout⟩ := local_outer (ν := ν) (μ₀ := μ₀) hν0 hμ₀.le
    (Kb := lowAnnulusCl (1 / 64) (3 / 2)) (isCompact_lowAnnulusCl (1 / 64) (3 / 2))
    (fun b hb => lowAnnulusCl_ne hρ0_pos hb) (fun b hb => by have := hb.1; linarith)
  have hM₀0 : 0 ≤ M₀ := by linarith
  set CPhi0 : ℝ := Kn with hCPhi0def
  have hCPhi0_nn : 0 ≤ CPhi0 := hKn0
  set CD_max : ℝ := Real.sqrt (2 * (CPhi0 + 2 * CPhi0 ^ 2)) with hCDmaxdef
  have hCDmax0 : 0 ≤ CD_max := Real.sqrt_nonneg _
  set CdiscY : ℝ := 2 * Real.sqrt 2 * (CPhi0 + CD_max) with hCdiscYdef
  have hCdiscY0 : 0 ≤ CdiscY := by rw [hCdiscYdef]; positivity
  set C0_Φ_c : ℝ := (CK + 1) * (CL_r + CdiscY) + 2 * CdiscY + 1 with hC0Φc
  have hC0_Φ_c0 : 0 ≤ C0_Φ_c := by rw [hC0Φc]; positivity
  set A_rob : ℝ := 8 * (M₀ + 3) ^ 2 + 4 * CK + 8 with hArobdef
  set a_req : ℝ := max (max a_K A₀) 1200 with hareqdef
  set β_alg : ℝ := max (Real.exp a_req)
      (max (Real.exp (32 * (MW + 5)))
        (max (27 * A_rob * Real.exp 15 + 100)
          (max (10 ^ 12) (Real.exp (200 * (CdiscY + 10)))))) with hβalgdef
  set β₀ : ℝ := max
      (max (max (max β_thr β_fc) β_loc) (max β_dat β_Lr))
      (max (max β_scale β_HF) (max β_H1 β_alg)) with hβ0def
  clear_value CPhi0 CD_max CdiscY C0_Φ_c A_rob
  refine ⟨C0_Φ_c, hC0_Φ_c0, β₀, fun β hβ => ?_⟩
  have hβ1 := (le_max_left _ _).trans hβ
  have hβ2 := (le_max_right _ _).trans hβ
  have hβ_thr : β_thr ≤ β := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hβ1
  have hβ_fc : β_fc ≤ β := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hβ1
  have hβ_loc : β_loc ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ1
  have hβ_dat : β_dat ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hβ1
  have hβ_Lr : β_Lr ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ1
  have hβ_scale : β_scale ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans hβ2
  have hβ_HF : β_HF ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ2
  have hβ_H1 : β_H1 ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hβ2
  have hβ_alg : β_alg ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ2
  clear_value β₀
  set y := mZero K K' β ν
  set a := y.2.2.2.1
  set P := Pstar a
  set z₀ : ℂ := (((1 / 64 : ℝ) * a : ℝ) : ℂ) with hz₀_val
  set b₀ : ℂ := ((1 / 128 : ℝ) : ℂ) with hb₀def
  obtain ⟨ha, Pr, Γ, Φ, _, hPE, hPμ, hPμ0, hPF, hPEc, _, _, HΓ, HΦ, _, _⟩ :=
    hthr β hβ_thr
  obtain ⟨_, _, _, _, _, Hfc, _, _, _⟩ := hfc β hβ_fc ν hνI
  obtain ⟨hΩΓ, hΩΦ⟩ := frame_region_nonEig ha hν1 hν2.le (Ω := lowAnnulus (1 / 64) (3 / 2))
    (fun b hb => hb.1.le) (fun b hb => lowAnnulusCl_ne hρ0_pos (lowAnnulus_subset (1 / 64) (3 / 2) hb))
    Hfc Pr.Vm (funext fun x => by show Pr.μ - Pr.E x = _; rw [hPE, hPμ])
  obtain ⟨_, Pr_loc, Γ_loc, Φ_loc, _, _, hPE_loc, hPμ_loc, _, HΓ_loc, HΦ_loc, _, hloc_pt⟩ :=
    hloc β hβ_loc
  obtain ⟨_, Pr_Lr, Φ_Lr, Ps_Lr, _, hPE_Lr, hPμ_Lr, hPF_Lr, HΦ_Lr,
    ⟨ξm_Lr, hξm_Lr, hmax_Lr, hPs_Lr⟩, hLr_pt⟩ := hLr β hβ_Lr
  obtain ⟨ξm, hξm, hmax, hbox, hGt, Fa, hPs0, hβP, _, hla, ha3, _, _, hhot, _, _, hcold⟩ :=
    hdat β hβ_dat ν hνI
  obtain ⟨_, ξm', hξm', hmax', _, hratio⟩ := hscale β hβ_scale ν hνI y hbox hGt
  obtain ⟨_, _, hhotR⟩ := hHF β hβ_HF ν hνI
  obtain ⟨ξ1, hξ1, hmax1, hf0, _, hcoldf⟩ := hH1 β hβ_H1 ν hνI y hbox hGt
  set Ps := asmP K K' β ν y ξm with hPsdef
  have hPs_eq : ∀ ξ₁ ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξ₁) →
      asmP K K' β ν y ξ₁ = Ps := fun ξ₁ hξ₁ hm₁ => by
    simp only [hPsdef, asmP]; rw [le_antisymm (hmax ξ₁ hξ₁) (hm₁ ξm hξm)]
  have hPs_Lr_eq : Ps_Lr = Ps := hPs_Lr.trans (hPs_eq ξm_Lr hξm_Lr hmax_Lr)
  have hPs_sc : asmP K K' β ν y ξm' = Ps := hPs_eq ξm' hξm' hmax'
  have hPs_ξ1 : asmP K K' β ν y ξ1 = Ps := hPs_eq ξ1 hξ1 hmax1
  rw [hPs_ξ1] at hcoldf
  have hP_pos : 0 < P := Fa.Pb_pos
  have hβ_exp_areq : Real.exp a_req ≤ β := (le_max_left _ _).trans hβ_alg
  have hβ_exp_MW : Real.exp (32 * (MW + 5)) ≤ β :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hβ_alg
  have hP_Ps : P ≤ 2 * Ps ∧ Ps ≤ 2 * P :=
    scale_Ps_comparable Fa
      ((Real.exp_le_exp.mpr (by linarith only [hMW0])).trans hβ_exp_MW)
      (by rwa [hPs_sc] at hratio)
  have hβ_rob : 27 * A_rob * Real.exp 15 + 100 ≤ β :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβ_alg
  have hβ_1e12 : (10 : ℝ) ^ 12 ≤ β :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))).trans hβ_alg
  have hβ_exp_hot : Real.exp (200 * (CdiscY + 10)) ≤ β :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))).trans hβ_alg
  have hβ0 : 0 < β := by linarith only [hβ_1e12]
  have hPs1 : 1 ≤ Ps := by linarith only [hβ_1e12, hβP]
  have hPs_1e12 : (10 : ℝ) ^ 12 ≤ Ps := by linarith only [hβ_1e12, hβP]
  have ha_areq : a_req ≤ a := ((Real.le_log_iff_exp_le hβ0).mpr hβ_exp_areq).trans hla
  have ha_K' : a_K ≤ a := ((le_max_left _ _).trans (le_max_left _ _)).trans ha_areq
  have ha_A0 : A₀ ≤ a := ((le_max_right _ _).trans (le_max_left _ _)).trans ha_areq
  have ha12 : 1200 ≤ a := (le_max_right _ _).trans ha_areq
  clear_value a_req β_alg
  have ha1 : 1 ≤ a := by linarith only [ha12]
  have hμ0 : 0 ≤ Pr.μ := hPμ0.1
  have hμ1 : Pr.μ ≤ 1 := hPμ0.2.trans hμ₀1
  set L : ℝ := Real.log Ps with hLdef
  have hL_ge : 32 * (MW + 5) ≤ L :=
    ((Real.le_log_iff_exp_le hβ0).mpr hβ_exp_MW).trans (Real.log_le_log hβ0 hβP)
  have hL1 : 1 ≤ L := by linarith only [hL_ge, hMW0]
  have hc0_lo : -(2 : ℝ) ≤ innerC0 := by linarith only [innerC0_bounds.1]
  have hc0_hi : innerC0 ≤ 1 := innerC0_bounds.2
  have hΦ_eq_of : ∀ (P' : CoupledProfile) (Φ' : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)),
      P'.E = profE K K' β ν y → P'.μ = mMu K ν a y.2.2.1 →
      IsResolventOn (commonLin ha hν1 hν2.le P'.Vm) (nonEig (commonLin ha hν1 hν2.le P'.Vm)) Φ' →
      ∀ w ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm), Φ' w = Φ w := fun P' Φ' h1 h2 HΦ' w hw =>
    ((fuel_resolvent_eq_of_eq_profile ha hν1 hν2.le (hPE.trans h1.symm) (hPμ.trans h2.symm)
      HΦ HΦ').2 w hw).symm
  have hΓ_eq_of : ∀ (Γ' : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)),
      IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ' →
      ∀ w ∈ nonEig (ouGenLin ha), Γ' w = Γ w := fun Γ' HΓ' w hw =>
    (HΓ.eq_of_isResolventOn HΓ' hw).symm
  have hSr_eq_of : ∀ (P' : CoupledProfile),
      (∀ t, P'.F t = profE K K' β ν y t * asmF K K' β ν y (max t 0)) →
      ((P'.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) = (Pr.Sr hν0).op := fun P' h1 =>
    mult_op_eq_of_eq (P'.Sr hν0) (Pr.Sr hν0) fun t => by
      show Real.sqrt (ν⁻¹ * P'.F t) = Real.sqrt (ν⁻¹ * Pr.F t); rw [h1 t, hPF t]
  have hb₀_mem : b₀ ∈ lowAnnulus (1 / 64) (3 / 2) := by
    refine ⟨by simp [b₀]; norm_num, ?_, ?_⟩
    · rw [hb₀def, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num
    · rw [hb₀def, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num
  have hz₀_eq2 : z₀ = 2 * (a : ℂ) * b₀ := by rw [hz₀_val, hb₀def]; push_cast; ring
  have hz₀_norm : ‖z₀‖ = (1 / 64 : ℝ) * a := by
    rw [hz₀_val, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hz₀_le_32 : ‖z₀‖ ≤ a / 32 := by linarith only [hz₀_norm, ha]
  have hz₀Γ : z₀ ∈ nonEig (ouGenLin ha) := by rw [hz₀_eq2]; exact hΩΓ b₀ hb₀_mem
  have hz₀Φ : z₀ ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) := by rw [hz₀_eq2]; exact hΩΦ b₀ hb₀_mem
  have hΦz0_n : ‖Φ z₀‖ ≤ CPhi0 / a := by
    have hs : ‖Φ_loc (2 * (a : ℂ) * b₀)‖ + ‖Γ_loc (2 * (a : ℂ) * b₀)‖ +
        ‖(Γ_loc (2 * (a : ℂ) * b₀)).comp (1 - (Pr_loc.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ]
          Lp ℂ 2 (ouMeasure a)).comp (Φ_loc (2 * (a : ℂ) * b₀)))‖ ≤ CPhi0 / a :=
      (hloc_pt b₀ hb₀_mem).2.2.2.2.2
    rw [← hz₀_eq2, hΦ_eq_of Pr_loc Φ_loc hPE_loc hPμ_loc HΦ_loc z₀ hz₀Φ,
      hΓ_eq_of Γ_loc HΓ_loc z₀ hz₀Γ] at hs
    have h1 := norm_nonneg (Γ z₀)
    have h2 := norm_nonneg ((Γ z₀).comp (1 - (Pr_loc.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z₀)))
    linarith only [hs, h1, h2]
  obtain ⟨_, hstrip_in_Icc, hε_rob, hε_diff, _, hεr_exp⟩ :=
    burnlow_frame_arith ha12 hPs_1e12 hMW0 hM₀0 hCK hArobdef (by linarith only [hβ_rob, hβP]) hL_ge ha3
  set Z := MW * L with hZdef
  set xc : ℝ := xof Ps innerC0 (-(Z + 1)) with hxcdef
  set X₁ : ℝ := xof Ps innerC0 (-Z) with hX₁def
  set xh_mid : ℝ := xof Ps innerC0 0 with hxhmid
  set xh_r : ℝ := xof Ps innerC0 Z with hxhrdef
  have hxc_Icc : xc ∈ Icc (3 / 4 : ℝ) (5 / 4) := hstrip_in_Icc (-(Z + 1)) (by
    rw [abs_neg, abs_of_nonneg (by positivity), hZdef]; linarith only [hL1])
  have hxhmid_Icc : xh_mid ∈ Icc (3 / 4 : ℝ) (5 / 4) :=
    hstrip_in_Icc 0 (by rw [abs_zero]; positivity)
  have hxhr_Icc : xh_r ∈ Icc (3 / 4 : ℝ) (5 / 4) := hstrip_in_Icc Z (by
    rw [abs_of_nonneg (by positivity), hZdef]; linarith only [hL1])
  have hxc_lo : 1 / 2 ≤ xc := by linarith only [hxc_Icc.1]
  have hZ400 : 400 ≤ Z := by rw [hZdef]; nlinarith only [hMW2000, hL1]
  have hxc1 : xc ≤ 1 := by
    rw [hxcdef]; unfold xof
    have : (-(Z + 1) - innerC0) / Ps ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith only [hZ400, hc0_lo]) hPs0.le
    linarith only [this]
  have hxc_lt : xc < X₁ := by
    rw [hxcdef, hX₁def]; unfold xof
    linarith only [div_lt_div_of_pos_right (show -(Z + 1) - innerC0 < -Z - innerC0 by linarith) hPs0]
  have hX₁_le_mid : X₁ ≤ xh_mid := by
    rw [hX₁def, hxhmid]; unfold xof
    linarith only [div_le_div_of_nonneg_right (show -Z - innerC0 ≤ 0 - innerC0 by linarith only [hZ400]) hPs0.le]
  have hmid_le_r : xh_mid ≤ xh_r := by
    rw [hxhmid, hxhrdef]; unfold xof
    linarith only [div_le_div_of_nonneg_right (show 0 - innerC0 ≤ Z - innerC0 by linarith only [hZ400]) hPs0.le]
  have hLr_strip : ∀ h : Lp ℂ 2 (ouMeasure a), ∀ t ∈ Icc xc xh_r,
      ‖ouRep ha (Φ z₀ (((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h)) t‖ ≤
        CL_r * a * ‖h‖ := by
    intro h t ht
    have hLrb := hLr_pt z₀ hz₀_norm
    rw [hPs_Lr_eq, hΦ_eq_of Pr_Lr Φ_Lr hPE_Lr hPμ_Lr HΦ_Lr z₀ hz₀Φ,
      hSr_eq_of Pr_Lr hPF_Lr] at hLrb
    set η := innerC0 + Ps * (t - 1) with hηd
    have htx : t = xof Ps innerC0 η := by unfold xof; rw [hηd]; field_simp; ring
    have hη_abs : |η| ≤ (MW + 1) * L := by
      rw [hxcdef, hxhrdef] at ht; unfold xof at ht
      have h1 : -(Z + 1) ≤ η := by
        have : (-(Z + 1) - innerC0) / Ps ≤ t - 1 := by linarith only [ht.1]
        rw [div_le_iff₀ hPs0] at this; rw [hηd]; linarith only [this]
      have h2 : η ≤ Z := by
        have : t - 1 ≤ (Z - innerC0) / Ps := by linarith only [ht.2]
        rw [le_div_iff₀ hPs0] at this; rw [hηd]; linarith only [this]
      rw [hZdef] at h1 h2; exact abs_le.mpr ⟨by linarith only [h1, hL1], by linarith only [h2, hL1]⟩
    rw [htx]; exact hLrb h η hη_abs
  have hE_lo : ∀ t : ℝ, xh_mid ≤ t → Ps ^ 2 / (200 * (1 + t) ^ 2) ≤ Pr.E t := by
    intro t ht
    have ht0 : 0 ≤ t := by linarith only [hxhmid_Icc.1, ht]
    rcases le_or_gt t (xof Ps innerC0 Ps) with htle | htgt
    · let η := innerC0 + Ps * (t - 1)
      have htx : t = xof Ps innerC0 η := by unfold xof; dsimp only [η]; field_simp [hPs0.ne']; ring
      have hη_mem : η ∈ Icc 0 Ps := by
        rw [hxhmid] at ht; unfold xof at ht htle
        constructor
        · have h1 : (0 - innerC0) / Ps ≤ t - 1 := by linarith only [ht]
          rw [div_le_iff₀ hPs0] at h1; dsimp only [η]; linarith only [h1]
        · have h1 : t - 1 ≤ (Ps - innerC0) / Ps := by linarith only [htle]
          rw [le_div_iff₀ hPs0] at h1; dsimp only [η]; linarith only [h1]
      have hh := hhot η hη_mem
      rw [← profE_xof (by rw [← htx]; exact ht0), ← htx, ← hPE] at hh
      have h1 : 1 / 9 * (ν * Ps ^ 2) ≤ Pr.E t := by rwa [le_div_iff₀ (by positivity)] at hh
      have h2 : Ps ^ 2 / (200 * (1 + t) ^ 2) ≤ 1 / 9 * (ν * Ps ^ 2) := by
        have h1t : 1 ≤ (1 + t) ^ 2 := by nlinarith only [ht0]
        have h19 : Ps ^ 2 / (200 * (1 + t) ^ 2) ≤ Ps ^ 2 / 18 :=
          div_le_div_of_nonneg_left (sq_nonneg Ps) (by norm_num) (by linarith only [h1t])
        nlinarith only [h19, hν1, sq_nonneg Ps]
      exact h2.trans h1
    · have haR_le : aR β y ≤ 3 / 2 := by
        have h1 : P * (aR β y - 1) = cutZ β - innerC0 := by linarith only [Fa.hηR]
        have : P * (aR β y - 1) ≤ P * (1 / 2) := by
          linarith only [h1, Fa.hPZ, hc0_lo, hP_Ps.2, hPs_1e12]
        linarith only [le_of_mul_le_mul_left this hP_pos]
      have h32 : 3 / 2 ≤ xof Ps innerC0 Ps := by
        unfold xof
        have : (1 / 2 : ℝ) ≤ (Ps - innerC0) / Ps := by
          rw [le_div_iff₀ hPs0]; linarith only [hPs_1e12, hc0_hi]
        linarith only [this]
      have hEt := (Fa.hotE t (by linarith only [haR_le, h32, htgt])).1
      rw [hPE]; unfold profE; rw [max_eq_left ht0]
      refine le_trans ?_ hEt
      have h1 : Ps ^ 2 ≤ 4 * P ^ 2 := by nlinarith only [hP_Ps.2, hPs0, hP_pos]
      have h2 : t ^ 2 ≤ (1 + t) ^ 2 := by nlinarith only [ht0]
      have ht_pos : 0 < t := by linarith only [h32, htgt]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc Ps ^ 2 * (50 * t ^ 2) ≤ (4 * P ^ 2) * (50 * (1 + t) ^ 2) := by gcongr
        _ = P ^ 2 * (200 * (1 + t) ^ 2) := by ring
  have hcoldE : ∀ t ∈ Icc 0 X₁, Pr.E t ≤ Ps ^ (-(40 : ℝ)) := fun t ht => by
    rw [hPE]; unfold profE; rw [max_eq_left ht.1]
    refine hcold t ⟨ht.1, ht.2.trans ?_⟩
    rw [hX₁def, hZdef]; unfold xof
    have h1 : KN * L ≤ MW * L := mul_le_mul_of_nonneg_right hKN_MW (by linarith only [hL1])
    linarith only [div_le_div_of_nonneg_right
      (show -(MW * L) - innerC0 ≤ -(KN * L) - innerC0 by linarith only [h1]) hPs0.le]
  have hcoldr : ∀ t ∈ Icc 0 X₁, (Pr.Sr hν0).f t ^ 2 ≤ Ps ^ (-(38 : ℝ)) := fun t ht => by
    show Real.sqrt (ν⁻¹ * Pr.F t) ^ 2 ≤ Ps ^ (-(38 : ℝ))
    rw [Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 t)), hPF t, max_eq_left ht.1, ← hPE]
    have htr : t ∈ Icc 0 (1 + (-(10 * L) - innerC0) / Ps) := by
      refine ⟨ht.1, ht.2.trans ?_⟩
      rw [hX₁def, hZdef]; unfold xof
      linarith only [div_le_div_of_nonneg_right
        (show -(MW * L) - innerC0 ≤ -(10 * L) - innerC0 by nlinarith only [hMW2000, hL1]) hPs0.le]
    obtain ⟨_, _, _, hfx⟩ := hcoldf t htr
    rw [hf0] at hfx
    have hEx := hcoldE t ht
    have hf0_nn : 0 ≤ asmF K K' β ν y t := (Fa.fpos t ht.1).le
    have hP40 : Ps ^ (-(40 : ℝ)) = Ps ^ (-(38 : ℝ)) / Ps ^ (2 : ℝ) := by
      rw [← Real.rpow_sub hPs0]; norm_num
    have hP2 : Ps ^ (2 : ℝ) = Ps ^ 2 := by norm_cast
    calc ν⁻¹ * (Pr.E t * asmF K K' β ν y t)
        ≤ ν⁻¹ * (Ps ^ (-(40 : ℝ)) * (β * ν)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hEx hfx hf0_nn (Real.rpow_nonneg hPs0.le _))
            (inv_nonneg.mpr hν0.le)
      _ = Ps ^ (-(38 : ℝ)) * (β / Ps ^ 2) := by rw [hP40, hP2]; field_simp
      _ ≤ Ps ^ (-(38 : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one (sq_pos_of_pos hPs0)).mpr (by nlinarith only [hβP, hPs1]))
            (Real.rpow_nonneg hPs0.le _)
      _ = Ps ^ (-(38 : ℝ)) := mul_one _
  have hhotr : ∀ t, xh_r < t → (Pr.Sr hν0).f t ^ 2 ≤ Ps ^ (-(28 : ℝ)) := fun t ht => by
    have ht0 : 0 ≤ t := by linarith only [hxhr_Icc.1, ht]
    have hxr1 : 1 ≤ xh_r := by
      rw [hxhrdef]; unfold xof
      linarith only [div_nonneg (show 0 ≤ Z - innerC0 by linarith only [hZ400, hc0_hi]) hPs0.le]
    have ht1 : 1 ≤ t := by linarith only [hxr1, ht]
    have hthr_le : aR β y + 20 * (40 + 3) * Real.log P / P ≤ xh_r := by
      have haR_eq : aR β y = 1 + (cutZ β - innerC0) / P := by
        field_simp [hP_pos.ne']; linarith only [Fa.hηR]
      rw [haR_eq, hxhrdef]; unfold xof
      have hlogP_le : Real.log P ≤ L + 1 := by
        have h1 := Real.log_le_log hP_pos hP_Ps.1
        rw [Real.log_mul two_ne_zero hPs0.ne'] at h1
        linarith only [h1, Real.log_two_lt_d9]
      have hcz6 : cutZ β ≤ 6 * L := by
        unfold cutZ; linarith only [Real.log_le_log hβ0 hβP]
      have hnum0 : 0 ≤ cutZ β - innerC0 + 20 * (40 + 3) * Real.log P := by
        have hcz0 : 0 ≤ cutZ β := by unfold cutZ; linarith only [Fa.hlog]
        have hlP0 : 0 ≤ Real.log P := Real.log_nonneg (by linarith only [Fa.hPb])
        have hcz10 : 10 ≤ cutZ β := by unfold cutZ; linarith only [Fa.hlog]
        linarith only [hcz0, hlP0, hcz10, hc0_hi]
      have hadd : (cutZ β - innerC0) / P + 20 * (40 + 3) * Real.log P / P =
          (cutZ β - innerC0 + 20 * (40 + 3) * Real.log P) / P := by ring
      rw [add_assoc, hadd]
      have h1 : (cutZ β - innerC0 + 20 * (40 + 3) * Real.log P) / P ≤
          2 * (cutZ β - innerC0 + 20 * (40 + 3) * Real.log P) / Ps := by
        rw [div_le_div_iff₀ hP_pos hPs0]; nlinarith only [hP_Ps.2, hnum0]
      have hL100 : 100 ≤ L := by linarith only [hL_ge, hMW2000]
      have h2 : 2 * (cutZ β - innerC0 + 20 * (40 + 3) * Real.log P) ≤ Z - innerC0 := by
        rw [hZdef]; nlinarith only [hMW2000, hL100, hcz6, hlogP_le, hc0_lo, hc0_hi]
      linarith only [h1.trans (div_le_div_of_nonneg_right h2 hPs0.le)]
    obtain ⟨-, -, -, -, -, hR, -⟩ := hhotR t (hthr_le.trans ht.le)
    have hSf : (Pr.Sr hν0).f t ^ 2 = profR K K' ν β t := by
      show Real.sqrt (ν⁻¹ * Pr.F t) ^ 2 = profR K K' ν β t
      rw [Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 t)), hPF t, max_eq_left ht0]
      unfold profR profE; rw [max_eq_left ht0]; ring
    rw [hSf]
    refine hR.trans ?_
    have hxp : t ^ (-2 + famMu K K' ν β / famA K K' ν β) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos ht1 (by
        have h1 := Fa.hμ.2; have ha0 : 0 < a := ha
        show -2 + mMu K ν a y.2.2.1 / a ≤ 0
        have : mMu K ν a y.2.2.1 / a ≤ 1 / 4 := by rw [div_le_iff₀ ha0]; linarith only [h1]
        linarith only [this])
    have hL100 : 100 ≤ L := by linarith only [hL_ge, hMW2000]
    have hP40 : P ^ (-(40 : ℝ)) ≤ Ps ^ (-(28 : ℝ)) := by
      rw [Real.rpow_def_of_pos hP_pos, Real.rpow_def_of_pos hPs0]
      apply Real.exp_le_exp.mpr
      have h1 := Real.log_le_log hPs0 hP_Ps.2
      rw [Real.log_mul two_ne_zero hP_pos.ne', ← hLdef] at h1
      linarith only [h1, Real.log_two_lt_d9, hL100]
    show P ^ (-(40 : ℝ)) * t ^ (-2 + famMu K K' ν β / famA K K' ν β) ≤ Ps ^ (-(28 : ℝ))
    calc P ^ (-(40 : ℝ)) * t ^ (-2 + famMu K K' ν β / famA K K' ν β)
        ≤ P ^ (-(40 : ℝ)) * 1 := mul_le_mul_of_nonneg_left hxp (Real.rpow_nonneg hP_pos.le _)
      _ ≤ Ps ^ (-(28 : ℝ)) := by rw [mul_one]; exact hP40
  have hCdisc_le : 2 * Real.sqrt 2 * (CPhi0 / a +
      Real.sqrt (2 * (CPhi0 / a + (a / 32 + a / 4 + 1) * (CPhi0 / a) ^ 2))) ≤ CdiscY := by
    have hCD_le : Real.sqrt (2 * (CPhi0 / a + (a / 32 + a / 4 + 1) * (CPhi0 / a) ^ 2)) ≤ CD_max := by
      rw [hCDmaxdef]; apply Real.sqrt_le_sqrt
      have hCa : CPhi0 / a ≤ CPhi0 := div_le_self hCPhi0_nn ha1
      have h1' : (a / 32 + a / 4 + 1) / a ^ 2 ≤ 2 := by
        rw [div_le_iff₀ (sq_pos_of_pos ha)]; nlinarith only [ha1]
      have hqa : (a / 32 + a / 4 + 1) * (CPhi0 / a) ^ 2 ≤ 2 * CPhi0 ^ 2 := by
        calc (a / 32 + a / 4 + 1) * (CPhi0 / a) ^ 2 = ((a / 32 + a / 4 + 1) / a ^ 2) * CPhi0 ^ 2 := by ring
          _ ≤ 2 * CPhi0 ^ 2 := mul_le_mul_of_nonneg_right h1' (sq_nonneg _)
      linarith only [hCa, hqa]
    have hCa : CPhi0 / a ≤ CPhi0 := div_le_self hCPhi0_nn ha1
    rw [hCdiscYdef]
    exact mul_le_mul_of_nonneg_left (add_le_add hCa hCD_le) (by positivity)
  have hlam_norm : (1 / 256 : ℝ) ≤ ‖(z₀ - (Pr.μ : ℂ)) / (2 * (a : ℂ))‖ ∧
      ‖(z₀ - (Pr.μ : ℂ)) / (2 * (a : ℂ))‖ ≤ 1 / 128 := by
    have h1 : ‖(z₀ - (Pr.μ : ℂ)) / (2 * (a : ℂ))‖ = |((1 / 64 : ℝ) * a - Pr.μ) / (2 * a)| := by
      rw [hz₀_val, ← Complex.ofReal_sub, show (2 : ℂ) * (a : ℂ) = ((2 * a : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs]
    rw [h1, abs_of_nonneg (div_nonneg (by linarith only [ha12, hμ1]) (by positivity))]
    exact ⟨(le_div_iff₀ (by positivity)).mpr (by linarith only [ha12, hμ1]),
      (div_le_iff₀ (by positivity)).mpr (by linarith only [hμ0])⟩
  obtain ⟨hHnz, hHrat⟩ := hKratio a ha_K' (z₀ - (Pr.μ : ℂ)) hlam_norm.1 hlam_norm.2 xc ⟨hxc_lo, hxc1⟩
  have hser_ne : serSol ν a 0 (z₀ - (Pr.μ : ℂ) - a) xc ≠ 0 := fun h0 => by
    apply hHnz; unfold freeH; rw [h0, mul_zero]
  have hev_M0 : ‖serSol1 ν a 0 (z₀ - (Pr.μ : ℂ) - a) xc / serSol ν a 0 (z₀ - (Pr.μ : ℂ) - a) xc‖ ≤ M₀ := by
    have hb₀_cl : b₀ ∈ lowAnnulusCl (1 / 64) (3 / 2) := by
      refine ⟨by simp [b₀]; norm_num, ?_, ?_⟩
      · rw [hb₀def, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num
      · rw [hb₀def, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num
    have hout' := hout a ha_A0 b₀ hb₀_cl Pr.μ hPμ0
    have heq : 2 * (a : ℂ) * b₀ - (a : ℂ) - (Pr.μ : ℂ) = z₀ - (Pr.μ : ℂ) - (a : ℂ) := by
      rw [← hz₀_eq2]; ring
    rw [← heq]
    exact (hout'.1 xc hxc_lo).2.2.1
  refine ⟨ha, Pr, Φ, hPE, hPμ, hPF, HΦ, hz₀Φ, fun t ht h => ?_⟩
  rcases le_or_gt t xc with htc | htc
  · have h1 := fuel_cold_extend_at Pr (Pr.Sr hν0) (ν := ν) (μ := Pr.μ) (CK := CK) (CPhi := CPhi0)
      (Cloc := CL_r * a) (xc := xc) (X₁ := X₁) (εE := Ps ^ (-(40 : ℝ))) (εS := Ps ^ (-(38 : ℝ)))
      (M₀ := M₀) (z := z₀) ha1 hν1 hν2.le rfl hμ0 hμ1 hPEc hz₀_le_32 HΦ hz₀Φ
      (by linarith only [hxc_lo]) hxc_lt hxc1 (Real.rpow_nonneg hPs0.le _)
      (Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num))
      hcoldE hcoldr hCPhi0_nn hΦz0_n (by positivity)
      (fun h' => hLr_strip h' xc ⟨le_rfl, hxc_lt.le.trans (hX₁_le_mid.trans hmid_le_r)⟩)
      hM₀0 hser_ne hev_M0 hCK hHnz hHrat hε_rob hε_diff hεr_exp h t ⟨ht.1, htc⟩
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg h))
    have ha3_1 : (1 : ℝ) ≤ a ^ 3 := one_le_pow₀ ha1
    have h1_le4 : (1 : ℝ) ≤ a ^ 4 := one_le_pow₀ ha1
    have hstep1 : (CK * a ^ 3 + 1) * (CL_r * a +
        2 * Real.sqrt 2 * (CPhi0 / a + Real.sqrt (2 * (CPhi0 / a + (a / 32 + a / 4 + 1) * (CPhi0 / a) ^ 2)))) ≤
        (CK * a ^ 3 + 1 * a ^ 3) * (CL_r * a + CdiscY * a) := by
      have ha_t1 : CK * a ^ 3 + 1 ≤ CK * a ^ 3 + 1 * a ^ 3 := by linarith only [ha3_1]
      have ha_t2 : CL_r * a + 2 * Real.sqrt 2 * (CPhi0 / a + Real.sqrt (2 * (CPhi0 / a + (a / 32 + a / 4 + 1) * (CPhi0 / a) ^ 2))) ≤
          CL_r * a + CdiscY * a := by
        have := le_mul_of_one_le_right hCdiscY0 ha1
        linarith only [hCdisc_le, this]
      exact mul_le_mul ha_t1 ha_t2 (by positivity) (by positivity)
    have hstep2 : (CK * a ^ 3 + 1 * a ^ 3) * (CL_r * a + CdiscY * a) = (CK + 1) * (CL_r + CdiscY) * a ^ 4 := by
      ring
    change _ ≤ C0_Φ_c * a ^ 4
    rw [hC0Φc]; nlinarith only [hstep1, hstep2, hCdisc_le, hCdiscY0, h1_le4]
  · rcases le_or_gt t xh_r with htr | htr
    · refine (hLr_strip h t ⟨htc.le, htr⟩).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg h))
      have ha_le4 : a ≤ a ^ 4 := by
        have h2 : a ≤ a ^ 2 := by nlinarith only [ha1]
        nlinarith only [h2, ha1]
      have h1_le4 : (1 : ℝ) ≤ a ^ 4 := one_le_pow₀ ha1
      change CL_r * a ≤ C0_Φ_c * a ^ 4
      have hcoef : CL_r ≤ C0_Φ_c := by
        rw [hC0Φc]; nlinarith only [hCK, hCL_r0, hCdiscY0]
      exact mul_le_mul hcoef ha_le4 ha.le (by linarith only [hcoef, hCL_r0])
    · have hcE_lo : ∀ s ∈ Ioo xh_r 2, (1 / 2000 : ℝ) * Ps ^ 2 ≤ Pr.E s + z₀.re - Pr.μ := fun s hs => by
        have hEs := hE_lo s (hmid_le_r.trans hs.1.le)
        have h1s_pos : 0 < 1 + s := by linarith only [hxhr_Icc.1, hs.1]
        have hden : 200 * (1 + s) ^ 2 ≤ 1800 := by
          have : 1 + s ≤ 3 := by linarith only [hs.2]
          nlinarith only [h1s_pos, this]
        have h1 : Ps ^ 2 / 1800 ≤ Pr.E s :=
          (div_le_div_of_nonneg_left (sq_nonneg Ps) (by positivity) hden).trans hEs
        have hzr : 0 ≤ z₀.re := by rw [hz₀_val, Complex.ofReal_re]; positivity
        have hμ_sm' : Pr.μ ≤ Ps ^ 2 / 18000 := by nlinarith only [hPs_1e12, hμ1]
        linarith only [h1, hzr, hμ_sm']
      have hL6000 : 6000 ≤ L := by linarith only [hL_ge, hMW2000]
      have h3000L : 3000 * L ≤ Ps := by
        have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ L by linarith only [hL1])
        rw [hLdef, Real.exp_log hPs0] at hq
        nlinarith only [hq, hL6000]
      have ha3L : a ≤ 3 * L := by linarith only [ha3, Real.log_le_log hβ0 hβP]
      have hγ_sm : ν * (1 / 100 : ℝ) ^ 2 + a * 2 * (1 / 100 : ℝ) / Ps ≤ (1 / 2000 : ℝ) / 2 := by
        have haP : a / Ps ≤ 1 / 1000 := by rw [div_le_iff₀ hPs0]; linarith only [ha3L, h3000L]
        have hrew : a * 2 * (1 / 100 : ℝ) / Ps = (1 / 50 : ℝ) * (a / Ps) := by ring
        rw [hrew]; linarith only [hν2, haP]
      have hεh_exp : Real.sqrt (Ps ^ (-(28 : ℝ))) * Real.exp (3 * a) ≤ 1 := by
        have h1 : Real.sqrt (Ps ^ (-(28 : ℝ))) = Ps ^ (-(14 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hPs0.le]; norm_num
        rw [h1, Real.rpow_def_of_pos hPs0, ← Real.exp_add, Real.exp_le_one_iff, ← hLdef]
        linarith only [ha3L, hL1]
      have hright_kill :
          2 * Real.sqrt 2 * (CPhi0 / a + Real.sqrt (2 * (CPhi0 / a + (a / 32 + a / 4 + 1) * (CPhi0 / a) ^ 2))) *
            (2 * Ps ^ 2) * Real.exp (3 * a) * Real.exp (-((1 / 100 : ℝ) * Ps / 2)) ≤ 1 := by
        have hlog_C : 200 * (CdiscY + 10) ≤ L :=
          ((Real.le_log_iff_exp_le hβ0).mpr hβ_exp_hot).trans (Real.log_le_log hβ0 hβP)
        have hC_eL : CdiscY ≤ Real.exp L := by linarith only [Real.add_one_le_exp L, hlog_C, hCdiscY0]
        have h2Ps2 : 2 * Ps ^ 2 ≤ Real.exp (3 * L) := by
          have h1 : Ps ^ 2 = Real.exp (2 * L) := by
            rw [hLdef, show 2 * Real.log Ps = Real.log Ps + Real.log Ps by ring,
              Real.exp_add, Real.exp_log hPs0, sq]
          have h2 : (2 : ℝ) ≤ Real.exp L := by linarith only [Real.add_one_le_exp L, hL1]
          rw [h1, show 3 * L = L + 2 * L by ring, Real.exp_add]
          exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        have h3a : Real.exp (3 * a) ≤ Real.exp (9 * L) := Real.exp_le_exp.mpr (by linarith only [ha3L])
        have hprod1 : CdiscY * (2 * Ps ^ 2) ≤ Real.exp L * Real.exp (3 * L) :=
          mul_le_mul hC_eL h2Ps2 (by positivity) (Real.exp_pos _).le
        have hprod_le : CdiscY * (2 * Ps ^ 2) * Real.exp (3 * a) ≤ Real.exp (13 * L) := by
          calc CdiscY * (2 * Ps ^ 2) * Real.exp (3 * a)
              ≤ (Real.exp L * Real.exp (3 * L)) * Real.exp (9 * L) :=
                mul_le_mul hprod1 h3a (Real.exp_pos _).le (by positivity)
            _ = Real.exp (13 * L) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have hstep_a : 2 * Real.sqrt 2 * (CPhi0 / a + Real.sqrt (2 * (CPhi0 / a + (a / 32 + a / 4 + 1) * (CPhi0 / a) ^ 2))) *
              (2 * Ps ^ 2) * Real.exp (3 * a) ≤ CdiscY * (2 * Ps ^ 2) * Real.exp (3 * a) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCdisc_le (by positivity)) (Real.exp_pos _).le
        calc _ ≤ Real.exp (13 * L) * Real.exp (-((1 / 100 : ℝ) * Ps / 2)) :=
              mul_le_mul_of_nonneg_right (hstep_a.trans hprod_le) (Real.exp_pos _).le
          _ = Real.exp (13 * L - (1 / 100 : ℝ) * Ps / 2) := by rw [← Real.exp_add]; ring_nf
          _ ≤ 1 := by rw [Real.exp_le_one_iff]; linarith only [h3000L, hL1]
      have h1 := fuel_hot_extend_at Pr (Pr.Sr hν0) (ν := ν) (μ := Pr.μ) (Ps := Ps) (cE := 1 / 2000)
        (γ := 1 / 100) (CPhi := CPhi0) (Cloc := CL_r * a) (xh := xh_r) (εh := Ps ^ (-(28 : ℝ)))
        (KS := 2 * Ps ^ 2) (z := z₀) ha1 hν1 hν2.le rfl hμ1 hPEc hz₀_le_32 HΦ hz₀Φ
        hPs0 (by norm_num) (by norm_num) (by linarith only [hxhr_Icc.1]) (by linarith only [hxhr_Icc.2])
        hγ_sm hcE_lo hhotr (by positivity)
        (fun s hs => sr_le_two_Ps_sq_of_Ioc Fa Pr hν0 hν2.le hPE hPF hPsdef hmax hβP hPs1 hβ_1e12
          hP_Ps.1 hs.1 (hs.2.trans hxhr_Icc.2))
        hCPhi0_nn hΦz0_n (by positivity)
        (fun h' => hLr_strip h' xh_r ⟨hxc_lt.le.trans (hX₁_le_mid.trans hmid_le_r), le_rfl⟩)
        hεh_exp hright_kill h t ⟨htr.le, ht.2⟩
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg h))
      have h1_le4 : (1 : ℝ) ≤ a ^ 4 := one_le_pow₀ ha1
      have ha_le4 : a ≤ a ^ 4 := by
        have h2 : a ≤ a ^ 2 := by nlinarith only [ha1]
        nlinarith only [h2, ha1]
      change _ ≤ C0_Φ_c * a ^ 4
      have htmp : CL_r * a + 2 * (2 * Real.sqrt 2 * (CPhi0 / a +
          Real.sqrt (2 * (CPhi0 / a + (a / 32 + a / 4 + 1) * (CPhi0 / a) ^ 2)))) + 1 ≤
          CL_r * a + 2 * CdiscY + 1 := by linarith only [hCdisc_le]
      have hstep : CL_r * a + 2 * CdiscY + 1 ≤ (CL_r + 2 * CdiscY + 1) * a ^ 4 := by
        nlinarith only [ha_le4, h1_le4, hCL_r0, hCdiscY0]
      have hcoef : CL_r + 2 * CdiscY + 1 ≤ C0_Φ_c := by
        rw [hC0Φc]; nlinarith only [hCK, hCL_r0, hCdiscY0]
      exact (htmp.trans hstep).trans (mul_le_mul_of_nonneg_right hcoef (pow_nonneg ha.le 4))

private lemma low_z0_K_arith {a Ps CK Cker CPhi0 CD_max CdiscY CdiscB Chot_fac C0_Φ_c CrHS DrHS CE
    C0_K_c C0 D0 : ℝ}
    (ha : 0 < a) (ha1 : 1 ≤ a) (hPs0 : 0 < Ps) (hPs1 : 1 ≤ Ps)
    (hCK : 0 ≤ CK) (hCker : 0 ≤ Cker) (hCPhi0_nn : 0 ≤ CPhi0) (hCdiscY0 : 0 ≤ CdiscY)
    (hCdiscB0 : 0 ≤ CdiscB) (hChot0 : 0 ≤ Chot_fac) (hC0_Φ_c0 : 0 ≤ C0_Φ_c)
    (hCrHS0 : 0 ≤ CrHS) (hCE0 : 0 ≤ CE) (hC0_ge_K : C0_K_c ≤ C0) (hD0_nn : 0 ≤ D0)
    (hCDmaxdef : CD_max = Real.sqrt (2 * (CPhi0 + 2 * CPhi0 ^ 2)))
    (hCdiscBdef : CdiscB = 2 * Real.sqrt 2 * ((4 + 2 / (1 / 64 : ℝ)) * CPhi0 + 4 * CD_max))
    (hChotdef : Chot_fac = Real.sqrt (200 * hotRowConst * Cker ^ 2 * (4 * Real.exp 2)))
    (hC0Kc : C0_K_c = CdiscB + (1 + Cker * (CK + 1) + 12 * Cker) * (C0_Φ_c + CdiscY) +
      Chot_fac * (CrHS + CE))
    (hD0def : D0 = max DrHS 0 + 12)
    (hCdisc_le : 2 * Real.sqrt 2 * (CPhi0 / a +
      Real.sqrt (2 * (CPhi0 / a + (a / 32 + a / 4 + 1) * (CPhi0 / a) ^ 2))) ≤ CdiscY) :
    2 * Real.sqrt 2 * ((4 + 2 / (1 / 64 : ℝ)) * (CPhi0 / a) +
        4 * Real.sqrt (2 * (CPhi0 / a + (a / 32 + a / 4 + 1) * (CPhi0 / a) ^ 2))) +
      (1 + Cker * a ^ 4 * (CK * a ^ 3 + 1) + 12 * Cker * a) *
        (C0_Φ_c * a ^ 4 + 2 * Real.sqrt 2 * (CPhi0 / a +
          Real.sqrt (2 * (CPhi0 / a + (a / 32 + a / 4 + 1) * (CPhi0 / a) ^ 2)))) +
      Real.sqrt (200 * hotRowConst * Cker ^ 2 * a ^ 2 * (4 * Real.exp 2 * Ps ^ 2)) / Ps *
        (CrHS * a ^ DrHS + CE * Real.sqrt (Ps ^ (-(38 : ℝ)))) ≤ C0 * a ^ D0 := by
  have hCa : CPhi0 / a ≤ CPhi0 := div_le_self hCPhi0_nn ha1
  have hCD_le : Real.sqrt (2 * (CPhi0 / a + (a / 32 + a / 4 + 1) * (CPhi0 / a) ^ 2)) ≤ CD_max := by
    rw [hCDmaxdef]; apply Real.sqrt_le_sqrt
    have h1' : (a / 32 + a / 4 + 1) / a ^ 2 ≤ 2 := by rw [div_le_iff₀ (sq_pos_of_pos ha)]; nlinarith only [ha1]
    have hqa : (a / 32 + a / 4 + 1) * (CPhi0 / a) ^ 2 ≤ 2 * CPhi0 ^ 2 := by
      calc (a / 32 + a / 4 + 1) * (CPhi0 / a) ^ 2 = ((a / 32 + a / 4 + 1) / a ^ 2) * CPhi0 ^ 2 := by ring
        _ ≤ 2 * CPhi0 ^ 2 := mul_le_mul_of_nonneg_right h1' (sq_nonneg _)
    linarith only [hCa, hqa]
  have hT1 : 2 * Real.sqrt 2 * ((4 + 2 / (1 / 64 : ℝ)) * (CPhi0 / a) +
      4 * Real.sqrt (2 * (CPhi0 / a + (a / 32 + a / 4 + 1) * (CPhi0 / a) ^ 2))) ≤ CdiscB := by
    rw [hCdiscBdef]; gcongr
  have hT2_a : 1 + Cker * a ^ 4 * (CK * a ^ 3 + 1) + 12 * Cker * a ≤
      (1 + Cker * (CK + 1) + 12 * Cker) * a ^ 7 := by
    have h1 : (1 : ℝ) ≤ a ^ 7 := one_le_pow₀ ha1
    have h2 : a ^ 4 ≤ a ^ 7 := pow_le_pow_right₀ ha1 (by norm_num)
    have h3 : a ≤ a ^ 7 := (pow_one a).symm.le.trans (pow_le_pow_right₀ ha1 (by norm_num))
    have h4 : Cker * a ^ 4 * (CK * a ^ 3 + 1) = Cker * CK * a ^ 7 + Cker * a ^ 4 := by ring
    rw [h4]
    have h4' : Cker * CK * a ^ 7 + Cker * a ^ 4 ≤ Cker * (CK + 1) * a ^ 7 := by
      have h5 := mul_le_mul_of_nonneg_left h2 hCker
      linarith only [h5, show Cker * (CK + 1) * a ^ 7 = Cker * CK * a ^ 7 + Cker * a ^ 7 by ring]
    have h6 : 12 * Cker * a ≤ 12 * Cker * a ^ 7 := mul_le_mul_of_nonneg_left h3 (by linarith only [hCker])
    linarith only [h1, h4', h6, show (1 + Cker * (CK + 1) + 12 * Cker) * a ^ 7 =
      a ^ 7 + Cker * (CK + 1) * a ^ 7 + 12 * Cker * a ^ 7 by ring]
  have hT2_b : C0_Φ_c * a ^ 4 + 2 * Real.sqrt 2 * (CPhi0 / a +
      Real.sqrt (2 * (CPhi0 / a + (a / 32 + a / 4 + 1) * (CPhi0 / a) ^ 2))) ≤
      (C0_Φ_c + CdiscY) * a ^ 4 := by
    have h1 : (1 : ℝ) ≤ a ^ 4 := one_le_pow₀ ha1
    nlinarith only [hCdisc_le, hCdiscY0, h1]
  have hT3_sq : Real.sqrt (200 * hotRowConst * Cker ^ 2 * a ^ 2 * (4 * Real.exp 2 * Ps ^ 2)) / Ps =
      Chot_fac * a := by
    rw [hChotdef]
    have e : 200 * hotRowConst * Cker ^ 2 * a ^ 2 * (4 * Real.exp 2 * Ps ^ 2) =
        (200 * hotRowConst * Cker ^ 2 * (4 * Real.exp 2)) * (a * Ps) ^ 2 := by ring
    rw [e, Real.sqrt_mul (by have := hotRowConst_pos; positivity), Real.sqrt_sq (by positivity)]
    field_simp [hPs0.ne']
  have hT3_b : CrHS * a ^ DrHS + CE * Real.sqrt (Ps ^ (-(38 : ℝ))) ≤
      (CrHS + CE) * a ^ (max DrHS 0) := by
    have h1 : a ^ DrHS ≤ a ^ (max DrHS 0) := Real.rpow_le_rpow_of_exponent_le ha1 (le_max_left _ _)
    have h2 : (1 : ℝ) ≤ a ^ (max DrHS 0) := Real.one_le_rpow ha1 (le_max_right _ _)
    have h3 : Real.sqrt (Ps ^ (-(38 : ℝ))) ≤ 1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_le_sqrt (Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num))
    nlinarith only [h1, h2, h3, hCrHS0, hCE0]
  have hpow11 : a ^ 7 * a ^ 4 ≤ a ^ D0 := by
    rw [← pow_add, ← Real.rpow_natCast a 11, hD0def]
    exact Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num; linarith only [le_max_right DrHS 0])
  have hpow1 : (1 : ℝ) ≤ a ^ D0 := Real.one_le_rpow ha1 hD0_nn
  have hpow_hot : a * a ^ (max DrHS 0) ≤ a ^ D0 := by
    rw [mul_comm, ← Real.rpow_add_one ha.ne', hD0def]
    exact Real.rpow_le_rpow_of_exponent_le ha1 (by linarith)
  rw [hT3_sq]
  have hM2 := mul_le_mul hT2_a hT2_b (by positivity) (by positivity)
  have hM3 : Chot_fac * a * (CrHS * a ^ DrHS + CE * Real.sqrt (Ps ^ (-(38 : ℝ)))) ≤
      Chot_fac * (CrHS + CE) * (a * a ^ (max DrHS 0)) := by
    have := mul_le_mul_of_nonneg_left hT3_b (show 0 ≤ Chot_fac * a by positivity)
    linarith only [this, show Chot_fac * a * ((CrHS + CE) * a ^ (max DrHS 0)) =
      Chot_fac * (CrHS + CE) * (a * a ^ (max DrHS 0)) by ring]
  have hle_K : CdiscB * 1 + ((1 + Cker * (CK + 1) + 12 * Cker) * (C0_Φ_c + CdiscY)) * (a ^ 7 * a ^ 4) +
      (Chot_fac * (CrHS + CE)) * (a * a ^ (max DrHS 0)) ≤ C0_K_c * a ^ D0 := by
    rw [hC0Kc]
    have p1 := mul_le_mul_of_nonneg_left hpow1 hCdiscB0
    have p2 := mul_le_mul_of_nonneg_left hpow11
      (show 0 ≤ (1 + Cker * (CK + 1) + 12 * Cker) * (C0_Φ_c + CdiscY) by positivity)
    have p3 := mul_le_mul_of_nonneg_left hpow_hot (show 0 ≤ Chot_fac * (CrHS + CE) by positivity)
    linarith only [p1, p2, p3]
  have hK_C0 : C0_K_c * a ^ D0 ≤ C0 * a ^ D0 :=
    mul_le_mul_of_nonneg_right hC0_ge_K (Real.rpow_nonneg ha.le _)
  have heq2 : (1 + Cker * (CK + 1) + 12 * Cker) * a ^ 7 * ((C0_Φ_c + CdiscY) * a ^ 4) =
      ((1 + Cker * (CK + 1) + 12 * Cker) * (C0_Φ_c + CdiscY)) * (a ^ 7 * a ^ 4) := by ring
  linarith only [hT1, hM2, heq2, hM3, hle_K, hK_C0]

set_option maxHeartbeats 4000000 in
/-- **Extended localized columns at the single fixed real point `z₀ = (1/64) a`**:
for fixed `ν ∈ [1/2, 1)`, there exist `C0, D0 ≥ 0` and `β₀` such that for all `β ≥ β₀`:
at `z₀ = (1/64) a`, BOTH `Φ z₀ (√r h)` and `𝒦 z₀ (√r h)` satisfy
`‖ouRep ha (Φ z₀ (√r h)) x‖ ≤ C0 * a ^ D0 * ‖h‖` and
`‖ouRep ha (𝒦 z₀ (√r h)) x‖ ≤ C0 * a ^ D0 * ‖h‖`
for ALL `x ∈ [1 - 1/(2a), 1 + 1/(2a)]` and ALL `h : 𝓗`! -/
theorem low_z0_extended_columns_family (hF : ColdFamily K K') {ν : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ C0 D0 : ℝ, 0 ≤ C0 ∧ 0 ≤ D0 ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀,
      let y := mZero K K' β ν
      let a := y.2.2.2.1
      let z₀ : ℂ := (((1 / 64 : ℝ) * a : ℝ) : ℂ)
      ∃ (ha : 0 < a) (Pr : CoupledProfile)
        (Γ Φ : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)),
        Pr.E = profE K K' β ν y ∧
        Pr.μ = mMu K ν a y.2.2.1 ∧
        (∀ x, Pr.F x = profE K K' β ν y x * asmF K K' β ν y (max x 0)) ∧
        IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ ∧
        IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm) (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ ∧
        z₀ ∈ nonEig (ouGenLin ha) ∧
        z₀ ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) ∧
        ∀ x ∈ Icc (1 - 1 / (2 * a)) (1 + 1 / (2 * a)), ∀ h : Lp ℂ 2 (ouMeasure a),
          ‖ouRep ha (Φ z₀ (((Pr.Sr (lt_of_lt_of_le (by norm_num) hν1)).op :
              Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h)) x‖ ≤ C0 * a ^ D0 * ‖h‖ ∧
          ‖ouRep ha (((Γ z₀).comp (1 - (Pr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ]
              Lp ℂ 2 (ouMeasure a)).comp (Φ z₀)))
            (((Pr.Sr (lt_of_lt_of_le (by norm_num) hν1)).op :
              Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h)) x‖ ≤ C0 * a ^ D0 * ‖h‖ := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ0_pos : (0 : ℝ) < 1 / 64 := by norm_num
  have hρ0_32 : (1 / 64 : ℝ) ≤ 1 / 32 := by norm_num
  obtain ⟨μ₀, hμ₀d⟩ : ∃ μ₀ : ℝ, μ₀ = (1 - ν) / 400 := ⟨_, rfl⟩
  have hμ₀ : 0 < μ₀ := by rw [hμ₀d]; linarith
  have hμ₀s : μ₀ ≤ (1 - ν) / 400 := hμ₀d.le
  have hμ₀1 : μ₀ ≤ 1 := by rw [hμ₀d]; linarith
  obtain ⟨hΩo, hΩK, hΩ0, hΩs, hΩ1, hΩ2⟩ := lowAnnulus_facts (ρ := 1 / 64) (B := 3 / 2)
    hρ0_pos (by norm_num) le_rfl
  obtain ⟨β_thr, _, _, hthr⟩ :=
    lowv4_threshold_family hF hν1 hν2 hμ₀ hμ₀s hΩo hΩK hΩ0 hΩs hΩ1 hΩ2
  obtain ⟨β_fc, hfc⟩ := fuelcommonv4_family_uniform hF
  obtain ⟨_, _, _, Kn, _, _, _, hKn0, β_loc, hloc⟩ :=
    fixedlowv4_localized_family hF hν1 hν2 (ρ := 1 / 64) (B := 3 / 2) hρ0_pos (by norm_num) le_rfl
  obtain ⟨C0_Φ_c, hC0_Φ_c0, β_fuel, hfuel_fam⟩ := low_z0_fuel_extended_family hF hν1 hν2
  obtain ⟨KN, hKN0, hdata⟩ := family_scale_data hF 40 (by norm_num)
  obtain ⟨MW, hMWdef⟩ : ∃ MW : ℝ, MW = max KN 2000 + 2 := ⟨_, rfl⟩
  have hMW0 : 0 ≤ MW := by rw [hMWdef]; positivity
  have hKN_MW : KN ≤ MW := by rw [hMWdef]; linarith [le_max_left KN 2000]
  have hMW2000 : 2000 ≤ MW := by rw [hMWdef]; linarith [le_max_right KN 2000]
  obtain ⟨_, _, β_dat, hdat⟩ := hdata MW hKN_MW
  obtain ⟨CE, hCE0, β_E, hEn⟩ := burnlowv4_energy_family hF hν1 hν2 hρ0_pos hρ0_32
  obtain ⟨CrHS, DrHS, hCrHS0, hDrHS0, β_rE, hrEn⟩ :=
    BurnLowREnergy.burnlowv4_renergy_family hF hν1 hν2 hρ0_pos hρ0_32
  obtain ⟨_, _, _, _, β_fr, hfr⟩ :=
    burnlowv4_frame_family hF hν1 hν2 hρ0_pos hρ0_32 (M := 1) (by norm_num)
  obtain ⟨β_scale, hscale⟩ := asm_scale hF
  obtain ⟨_, _, β_H1, hH1⟩ := profile_H1_fuel hF (M := 10) (by norm_num)
  obtain ⟨a_m3, Cker, ha_m3, hCker, hm3⟩ := KummerFrame.m3_frameKernel_bounds hρ0_pos hρ0_32
  obtain ⟨a_m2, cW, _, ha_m2, hcW, _, hm2⟩ := KummerFrame.m2_wronskian_bounds hρ0_pos hρ0_32
  obtain ⟨a_K, CK, ha_K, hCK, hKratio⟩ :=
    freeH_ratio_annulus hν0 (ρ₁ := 1 / 256) (ρ₂ := 1 / 128) (by norm_num) (by norm_num)
  obtain ⟨A₀, M₀, hA₀, hM₀1, hout⟩ := local_outer (ν := ν) (μ₀ := μ₀) hν0 hμ₀.le
    (Kb := lowAnnulusCl (1 / 64) (3 / 2)) (isCompact_lowAnnulusCl (1 / 64) (3 / 2))
    (fun b hb => lowAnnulusCl_ne hρ0_pos hb) (fun b hb => by have := hb.1; linarith)
  have hM₀0 : 0 ≤ M₀ := by linarith
  obtain ⟨CPhi0, hCPhi0def⟩ : ∃ CPhi0 : ℝ, CPhi0 = Kn := ⟨_, rfl⟩
  have hCPhi0_nn : 0 ≤ CPhi0 := by rw [hCPhi0def]; exact hKn0
  obtain ⟨CD_max, hCDmaxdef⟩ : ∃ CD_max : ℝ, CD_max = Real.sqrt (2 * (CPhi0 + 2 * CPhi0 ^ 2)) := ⟨_, rfl⟩
  have hCDmax0 : 0 ≤ CD_max := by rw [hCDmaxdef]; exact Real.sqrt_nonneg _
  obtain ⟨CdiscY, hCdiscYdef⟩ : ∃ CdiscY : ℝ, CdiscY = 2 * Real.sqrt 2 * (CPhi0 + CD_max) := ⟨_, rfl⟩
  have hCdiscY0 : 0 ≤ CdiscY := by rw [hCdiscYdef]; positivity
  obtain ⟨CdiscB, hCdiscBdef⟩ : ∃ CdiscB : ℝ, CdiscB = 2 * Real.sqrt 2 * ((4 + 2 / (1 / 64 : ℝ)) * CPhi0 + 4 * CD_max) := ⟨_, rfl⟩
  have hCdiscB0 : 0 ≤ CdiscB := by rw [hCdiscBdef]; positivity
  obtain ⟨Chot_fac, hChotdef⟩ : ∃ Chot_fac : ℝ, Chot_fac = Real.sqrt (200 * hotRowConst * Cker ^ 2 * (4 * Real.exp 2)) := ⟨_, rfl⟩
  have hChot0_gl : 0 ≤ Chot_fac := by rw [hChotdef]; exact Real.sqrt_nonneg _
  obtain ⟨C0_K_c, hC0Kc⟩ : ∃ C0_K_c : ℝ, C0_K_c = CdiscB + (1 + Cker * (CK + 1) + 12 * Cker) * (C0_Φ_c + CdiscY) +
      Chot_fac * (CrHS + CE) := ⟨_, rfl⟩
  have hC0_K_c0 : 0 ≤ C0_K_c := by rw [hC0Kc]; positivity
  obtain ⟨C0, hC0def⟩ : ∃ C0 : ℝ, C0 = max C0_Φ_c C0_K_c := ⟨_, rfl⟩
  have hC0_ge_Φ : C0_Φ_c ≤ C0 := by rw [hC0def]; exact le_max_left _ _
  have hC0_ge_K : C0_K_c ≤ C0 := by rw [hC0def]; exact le_max_right _ _
  have hC0_nn : 0 ≤ C0 := le_trans hC0_Φ_c0 hC0_ge_Φ
  obtain ⟨D0, hD0def⟩ : ∃ D0 : ℝ, D0 = max DrHS 0 + 12 := ⟨_, rfl⟩
  have hD0_nn : 0 ≤ D0 := by rw [hD0def]; positivity
  obtain ⟨A_rob, hArobdef⟩ : ∃ A_rob : ℝ, A_rob = 8 * (M₀ + 3) ^ 2 + 4 * CK + 8 := ⟨_, rfl⟩
  let a_req : ℝ := max (max (max a_m3 a_m2) (max a_K A₀)) 1200
  let β_alg : ℝ := max (Real.exp a_req)
      (max (Real.exp (32 * (MW + 5))) (max (27 * A_rob * Real.exp 15 + 100) (10 ^ 12)))
  let β₀ : ℝ := max
      (max (max (max (max β_thr β_fc) β_loc) (max β_fuel β_dat)) (max (max β_E β_rE) β_fr))
      (max (max β_scale β_H1) β_alg)
  refine ⟨C0, D0, hC0_nn, hD0_nn, β₀, fun β hβ => ?_⟩
  have hβ1 := (le_max_left _ _).trans hβ
  have hβ2 := (le_max_right _ _).trans hβ
  have hβ_thr : β_thr ≤ β := ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))).trans hβ1
  have hβ_fc : β_fc ≤ β := ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))).trans hβ1
  have hβ_loc : β_loc ≤ β := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hβ1
  have hβ_fuel : β_fuel ≤ β := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hβ1
  have hβ_dat : β_dat ≤ β := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hβ1
  have hβ_E : β_E ≤ β := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hβ1
  have hβ_rE : β_rE ≤ β := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hβ1
  have hβ_fr : β_fr ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ1
  have hβ_scale : β_scale ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans hβ2
  have hβ_H1 : β_H1 ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ2
  have hβ_alg : β_alg ≤ β := (le_max_right _ _).trans hβ2
  let y := mZero K K' β ν
  let a := y.2.2.2.1
  let P := Pstar a
  let z₀ : ℂ := (((1 / 64 : ℝ) * a : ℝ) : ℂ)
  have hz₀_val : z₀ = (((1 / 64 : ℝ) * a : ℝ) : ℂ) := rfl
  let b₀ : ℂ := ((1 / 128 : ℝ) : ℂ)
  have hb₀def : b₀ = ((1 / 128 : ℝ) : ℂ) := rfl
  obtain ⟨ha, Pr, Γ, Φ, _, hPE, hPμ, hPμ0, hPF, hPEc, _, _, HΓ, HΦ, _, _⟩ :=
    hthr β hβ_thr
  obtain ⟨_, _, _, _, _, Hfc, _, _, _⟩ := hfc β hβ_fc ν hνI
  obtain ⟨hΩΓ, hΩΦ⟩ := frame_region_nonEig ha hν1 hν2.le (Ω := lowAnnulus (1 / 64) (3 / 2))
    (fun b hb => hb.1.le) (fun b hb => lowAnnulusCl_ne hρ0_pos (lowAnnulus_subset (1 / 64) (3 / 2) hb))
    Hfc Pr.Vm (funext fun x => by show Pr.μ - Pr.E x = _; rw [hPE, hPμ])
  obtain ⟨_, Pr_loc, Γ_loc, Φ_loc, _, _, hPE_loc, hPμ_loc, _, HΓ_loc, HΦ_loc, _, hloc_pt⟩ :=
    hloc β hβ_loc
  obtain ⟨_, Pr_fu, Φ_fu, hPE_fu, hPμ_fu, hPF_fu, HΦ_fu, _, hcol0_Φ_raw⟩ :=
    hfuel_fam β hβ_fuel
  obtain ⟨_, Pr_E, Φ_E, hPE_E, hPμ_E, _, HΦ_E, hE_pt⟩ := hEn β hβ_E
  obtain ⟨_, Pr_rE, Φ_rE, Ps_rE, _, hPE_rE, hPμ_rE, hPF_rE, HΦ_rE,
    ⟨ξm_rE, hξm_rE, hmax_rE, hPs_rE⟩, hrE_pt⟩ := hrEn β hβ_rE
  obtain ⟨_, Pr_fr, Γ_fr, Φ_fr, _, _, hPE_fr, hPμ_fr, _, HΓ_fr, HΦ_fr, _, hfr_pt⟩ := hfr β hβ_fr
  obtain ⟨ξm, hξm, hmax, hbox, hGt, Fa, hPs0, hβP, _, hla, ha3, _, _, hhot, _, _, hcold⟩ :=
    hdat β hβ_dat ν hνI
  obtain ⟨_, ξm', hξm', hmax', _, hratio⟩ := hscale β hβ_scale ν hνI y hbox hGt
  obtain ⟨ξ1, hξ1, hmax1, hf0, _, hcoldf⟩ := hH1 β hβ_H1 ν hνI y hbox hGt
  obtain ⟨Ps, hPsdef⟩ : ∃ Ps : ℝ, Ps = asmP K K' β ν y ξm := ⟨_, rfl⟩
  rw [← hPsdef] at hPs0 hβP ha3 hhot hcold
  have hPs_eq : ∀ ξ₁ ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξ₁) →
      asmP K K' β ν y ξ₁ = Ps := fun ξ₁ hξ₁ hm₁ => by
    simp only [hPsdef, asmP]; rw [le_antisymm (hmax ξ₁ hξ₁) (hm₁ ξm hξm)]
  have hPs_sc : asmP K K' β ν y ξm' = Ps := hPs_eq ξm' hξm' hmax'
  have hPs_ξ1 : asmP K K' β ν y ξ1 = Ps := hPs_eq ξ1 hξ1 hmax1
  rw [hPs_ξ1] at hcoldf
  have hP_pos : 0 < P := Fa.Pb_pos
  have hβ_exp_areq : Real.exp a_req ≤ β := (le_max_left _ _).trans hβ_alg
  have hβ_exp_MW : Real.exp (32 * (MW + 5)) ≤ β :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hβ_alg
  have hP_Ps : P ≤ 2 * Ps ∧ Ps ≤ 2 * P :=
    scale_Ps_comparable Fa
      ((Real.exp_le_exp.mpr (by linarith only [hMW0])).trans hβ_exp_MW)
      (by rwa [hPs_sc] at hratio)
  have hβ_rob : 27 * A_rob * Real.exp 15 + 100 ≤ β :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβ_alg
  have hβ_1e12 : (10 : ℝ) ^ 12 ≤ β :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβ_alg
  have hβ0 : 0 < β := by linarith only [hβ_1e12]
  have hPs1 : 1 ≤ Ps := by linarith only [hβ_1e12, hβP]
  have hPs_1e12 : (10 : ℝ) ^ 12 ≤ Ps := by linarith only [hβ_1e12, hβP]
  have ha_areq : a_req ≤ a := ((Real.le_log_iff_exp_le hβ0).mpr hβ_exp_areq).trans hla
  have ha_m3' : a_m3 ≤ a := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans ha_areq
  have ha_m2' : a_m2 ≤ a := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans ha_areq
  have ha_K' : a_K ≤ a := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans ha_areq
  have ha_A0 : A₀ ≤ a := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans ha_areq
  have ha12 : 1200 ≤ a := (le_max_right _ _).trans ha_areq
  have ha1 : 1 ≤ a := by linarith only [ha12]
  have hμ0 : 0 ≤ Pr.μ := hPμ0.1
  have hμ1 : Pr.μ ≤ 1 := hPμ0.2.trans hμ₀1
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.log Ps := ⟨_, rfl⟩
  have hL_ge : 32 * (MW + 5) ≤ L := by
    rw [hLdef]; exact ((Real.le_log_iff_exp_le hβ0).mpr hβ_exp_MW).trans (Real.log_le_log hβ0 hβP)
  have hL1 : 1 ≤ L := by linarith only [hL_ge, hMW0]
  have hc0_lo : -(2 : ℝ) ≤ innerC0 := by linarith only [innerC0_bounds.1]
  have hc0_hi : innerC0 ≤ 1 := innerC0_bounds.2
  have hΦ_eq_of : ∀ (P' : CoupledProfile) (Φ' : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)),
      P'.E = profE K K' β ν y → P'.μ = mMu K ν a y.2.2.1 →
      IsResolventOn (commonLin ha hν1 hν2.le P'.Vm) (nonEig (commonLin ha hν1 hν2.le P'.Vm)) Φ' →
      ∀ w ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm), Φ' w = Φ w := fun P' Φ' h1 h2 HΦ' w hw =>
    ((fuel_resolvent_eq_of_eq_profile ha hν1 hν2.le (hPE.trans h1.symm) (hPμ.trans h2.symm)
      HΦ HΦ').2 w hw).symm
  have hΓ_eq_of : ∀ (Γ' : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)),
      IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ' →
      ∀ w ∈ nonEig (ouGenLin ha), Γ' w = Γ w := fun Γ' HΓ' w hw =>
    (HΓ.eq_of_isResolventOn HΓ' hw).symm
  have hSE_eq_of : ∀ (P' : CoupledProfile), P'.E = profE K K' β ν y →
      (P'.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) = Pr.SE.op := fun P' h1 =>
    mult_op_eq_of_eq P'.SE Pr.SE fun t => by show Real.sqrt (P'.E t) = Real.sqrt (Pr.E t); rw [h1, hPE]
  have hSr_eq_of : ∀ (P' : CoupledProfile),
      (∀ t, P'.F t = profE K K' β ν y t * asmF K K' β ν y (max t 0)) →
      ((P'.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) = (Pr.Sr hν0).op := fun P' h1 =>
    mult_op_eq_of_eq (P'.Sr hν0) (Pr.Sr hν0) fun t => by
      show Real.sqrt (ν⁻¹ * P'.F t) = Real.sqrt (ν⁻¹ * Pr.F t); rw [h1 t, hPF t]
  have hb₀_mem : b₀ ∈ lowAnnulus (1 / 64) (3 / 2) := by
    refine ⟨by simp [b₀]; norm_num, ?_, ?_⟩
    · rw [hb₀def, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num
    · rw [hb₀def, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num
  have hz₀_eq2 : z₀ = 2 * (a : ℂ) * b₀ := by rw [hz₀_val, hb₀def]; push_cast; ring
  have hz₀_norm : ‖z₀‖ = (1 / 64 : ℝ) * a := by
    rw [hz₀_val, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hz₀_re : -(a / 8) ≤ z₀.re := by rw [hz₀_val, Complex.ofReal_re]; linarith only [ha]
  have hz₀_ne : z₀ ≠ 0 := fun h0 => by rw [h0, norm_zero] at hz₀_norm; linarith only [hz₀_norm, ha]
  have hz₀Γ : z₀ ∈ nonEig (ouGenLin ha) := by rw [hz₀_eq2]; exact hΩΓ b₀ hb₀_mem
  have hz₀Φ : z₀ ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) := by rw [hz₀_eq2]; exact hΩΦ b₀ hb₀_mem
  have hΦz0_n : ‖Φ z₀‖ ≤ CPhi0 / a := by
    rw [hCPhi0def]
    have hs : ‖Φ_loc (2 * (a : ℂ) * b₀)‖ + ‖Γ_loc (2 * (a : ℂ) * b₀)‖ +
        ‖(Γ_loc (2 * (a : ℂ) * b₀)).comp (1 - (Pr_loc.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ]
          Lp ℂ 2 (ouMeasure a)).comp (Φ_loc (2 * (a : ℂ) * b₀)))‖ ≤ Kn / a :=
      (hloc_pt b₀ hb₀_mem).2.2.2.2.2
    rw [← hz₀_eq2, hΦ_eq_of Pr_loc Φ_loc hPE_loc hPμ_loc HΦ_loc z₀ hz₀Φ,
      hΓ_eq_of Γ_loc HΓ_loc z₀ hz₀Γ] at hs
    have h1 := norm_nonneg (Γ z₀)
    have h2 := norm_nonneg ((Γ z₀).comp (1 - (Pr_loc.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z₀)))
    linarith only [hs, h1, h2]
  have hEΦz0 : ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z₀)‖ ≤ CE := by
    obtain ⟨hE1, _, _, _⟩ := hE_pt z₀ hz₀_norm
    rw [hΦ_eq_of Pr_E Φ_E hPE_E hPμ_E HΦ_E z₀ hz₀Φ, hSE_eq_of Pr_E hPE_E] at hE1
    exact hE1.trans (div_le_self hCE0 (Real.one_le_sqrt.mpr ha1))
  have hEYz0 : ∀ h : Lp ℂ 2 (ouMeasure a),
      ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
        (Φ z₀ (((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h))‖ ≤
        CrHS * a ^ DrHS * ‖h‖ := fun h => by
    obtain ⟨_, ⟨h1, h2⟩, _⟩ := hrE_pt z₀ hz₀_norm
    have heq : (Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
        (Φ z₀ (((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h)) =
        (((Pr_rE.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ_rE z₀)).comp
          ((Pr_rE.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))) h := by
      simp only [ContinuousLinearMap.comp_apply, hSE_eq_of Pr_rE hPE_rE,
        hSr_eq_of Pr_rE hPF_rE, hΦ_eq_of Pr_rE Φ_rE hPE_rE hPμ_rE HΦ_rE z₀ hz₀Φ]
    rw [heq]
    exact (ContinuousLinearMap.le_opNorm _ h).trans
      (mul_le_mul_of_nonneg_right ((BasisTrace.IsHS.norm_le (hermiteBasis ha) h1).trans h2) (norm_nonneg h))
  have hcol0_Φ : ∀ t ∈ Icc (0 : ℝ) (3 / 2), ∀ h : Lp ℂ 2 (ouMeasure a),
      ‖ouRep ha (Φ z₀ (((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h)) t‖ ≤
        C0_Φ_c * a ^ 4 * ‖h‖ := fun t ht h => by
    have h1 := hcol0_Φ_raw t ht h
    rwa [hΦ_eq_of Pr_fu Φ_fu hPE_fu hPμ_fu HΦ_fu z₀ hz₀Φ, hSr_eq_of Pr_fu hPF_fu] at h1
  obtain ⟨_, hstrip_in_Icc, hε_rob, hε_diff, _, hεr_exp⟩ :=
    burnlow_frame_arith ha12 hPs_1e12 hMW0 hM₀0 hCK hArobdef (by linarith only [hβ_rob, hβP]) (by rwa [hLdef] at hL_ge) ha3
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℝ, Z = MW * L := ⟨_, rfl⟩
  obtain ⟨xc, hxcdef⟩ : ∃ xc : ℝ, xc = xof Ps innerC0 (-(Z + 1)) := ⟨_, rfl⟩
  obtain ⟨X₁, hX₁def⟩ : ∃ X₁ : ℝ, X₁ = xof Ps innerC0 (-Z) := ⟨_, rfl⟩
  obtain ⟨xh_mid, hxhmid⟩ : ∃ xh_mid : ℝ, xh_mid = xof Ps innerC0 0 := ⟨_, rfl⟩
  have hxc_Icc : xc ∈ Icc (3 / 4 : ℝ) (5 / 4) := by
    rw [hxcdef]; exact hstrip_in_Icc (-(Z + 1)) (by
      rw [abs_neg, abs_of_nonneg (by rw [hZdef]; positivity), hZdef, ← hLdef]; linarith only [hL1])
  have hxhmid_Icc : xh_mid ∈ Icc (3 / 4 : ℝ) (5 / 4) := by
    rw [hxhmid]; exact hstrip_in_Icc 0 (by rw [abs_zero, ← hLdef]; positivity)
  have hxc_lo : 1 / 2 ≤ xc := by linarith only [hxc_Icc.1]
  have hZ400 : 400 ≤ Z := by rw [hZdef]; nlinarith only [hMW2000, hL1]
  have hxc1 : xc ≤ 1 := by
    rw [hxcdef]; unfold xof
    have : (-(Z + 1) - innerC0) / Ps ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith only [hZ400, hc0_lo]) hPs0.le
    linarith only [this]
  have hxc_lt : xc < X₁ := by
    rw [hxcdef, hX₁def]; unfold xof
    linarith only [div_lt_div_of_pos_right (show -(Z + 1) - innerC0 < -Z - innerC0 by linarith) hPs0]
  have hX₁_le_mid : X₁ ≤ xh_mid := by
    rw [hX₁def, hxhmid]; unfold xof
    linarith only [div_le_div_of_nonneg_right (show -Z - innerC0 ≤ 0 - innerC0 by linarith only [hZ400]) hPs0.le]
  have hE_lo : ∀ t : ℝ, xh_mid ≤ t → Ps ^ 2 / (200 * (1 + t) ^ 2) ≤ Pr.E t := by
    intro t ht
    have ht0 : 0 ≤ t := by linarith only [hxhmid_Icc.1, ht]
    rcases le_or_gt t (xof Ps innerC0 Ps) with htle | htgt
    · let η := innerC0 + Ps * (t - 1)
      have htx : t = xof Ps innerC0 η := by unfold xof; dsimp only [η]; field_simp [hPs0.ne']; ring
      have hη_mem : η ∈ Icc 0 Ps := by
        rw [hxhmid] at ht; unfold xof at ht htle
        constructor
        · have h1 : (0 - innerC0) / Ps ≤ t - 1 := by linarith only [ht]
          rw [div_le_iff₀ hPs0] at h1; dsimp only [η]; linarith only [h1]
        · have h1 : t - 1 ≤ (Ps - innerC0) / Ps := by linarith only [htle]
          rw [le_div_iff₀ hPs0] at h1; dsimp only [η]; linarith only [h1]
      have hh := hhot η hη_mem
      rw [← profE_xof (by rw [← htx]; exact ht0), ← htx, ← hPE] at hh
      have h1 : 1 / 9 * (ν * Ps ^ 2) ≤ Pr.E t := by rwa [le_div_iff₀ (by positivity)] at hh
      have h2 : Ps ^ 2 / (200 * (1 + t) ^ 2) ≤ 1 / 9 * (ν * Ps ^ 2) := by
        have h1t : 1 ≤ (1 + t) ^ 2 := by nlinarith only [ht0]
        have h19 : Ps ^ 2 / (200 * (1 + t) ^ 2) ≤ Ps ^ 2 / 18 :=
          div_le_div_of_nonneg_left (sq_nonneg Ps) (by norm_num) (by linarith only [h1t])
        nlinarith only [h19, hν1, sq_nonneg Ps]
      exact h2.trans h1
    · have haR_le : aR β y ≤ 3 / 2 := by
        have h1 : P * (aR β y - 1) = cutZ β - innerC0 := by linarith only [Fa.hηR]
        have : P * (aR β y - 1) ≤ P * (1 / 2) := by
          linarith only [h1, Fa.hPZ, hc0_lo, hP_Ps.2, hPs_1e12]
        linarith only [le_of_mul_le_mul_left this hP_pos]
      have h32 : 3 / 2 ≤ xof Ps innerC0 Ps := by
        unfold xof
        have : (1 / 2 : ℝ) ≤ (Ps - innerC0) / Ps := by
          rw [le_div_iff₀ hPs0]; linarith only [hPs_1e12, hc0_hi]
        linarith only [this]
      have hEt := (Fa.hotE t (by linarith only [haR_le, h32, htgt])).1
      rw [hPE]; unfold profE; rw [max_eq_left ht0]
      refine le_trans ?_ hEt
      have h1 : Ps ^ 2 ≤ 4 * P ^ 2 := by nlinarith only [hP_Ps.2, hPs0, hP_pos]
      have h2 : t ^ 2 ≤ (1 + t) ^ 2 := by nlinarith only [ht0]
      have ht_pos : 0 < t := by linarith only [h32, htgt]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc Ps ^ 2 * (50 * t ^ 2) ≤ (4 * P ^ 2) * (50 * (1 + t) ^ 2) := by gcongr
        _ = P ^ 2 * (200 * (1 + t) ^ 2) := by ring
  have hcoldE : ∀ t ∈ Icc 0 X₁, Pr.E t ≤ Ps ^ (-(40 : ℝ)) := fun t ht => by
    rw [hPE]; unfold profE; rw [max_eq_left ht.1]
    refine hcold t ⟨ht.1, ht.2.trans ?_⟩
    rw [hX₁def, hZdef, ← hLdef]; unfold xof
    have h1 : KN * L ≤ MW * L := mul_le_mul_of_nonneg_right hKN_MW (by linarith only [hL1])
    linarith only [div_le_div_of_nonneg_right
      (show -(MW * L) - innerC0 ≤ -(KN * L) - innerC0 by linarith only [h1]) hPs0.le]
  have hcoldr : ∀ t ∈ Icc 0 X₁, (Pr.Sr hν0).f t ^ 2 ≤ Ps ^ (-(38 : ℝ)) := fun t ht => by
    show Real.sqrt (ν⁻¹ * Pr.F t) ^ 2 ≤ Ps ^ (-(38 : ℝ))
    rw [Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 t)), hPF t, max_eq_left ht.1, ← hPE]
    have htr : t ∈ Icc 0 (1 + (-(10 * Real.log Ps) - innerC0) / Ps) := by
      refine ⟨ht.1, ht.2.trans ?_⟩
      rw [hX₁def, hZdef, ← hLdef]; unfold xof
      linarith only [div_le_div_of_nonneg_right
        (show -(MW * L) - innerC0 ≤ -(10 * L) - innerC0 by nlinarith only [hMW2000, hL1]) hPs0.le]
    obtain ⟨_, _, _, hfx⟩ := hcoldf t htr
    rw [hf0] at hfx
    have hEx := hcoldE t ht
    have hf0_nn : 0 ≤ asmF K K' β ν y t := (Fa.fpos t ht.1).le
    have hP40 : Ps ^ (-(40 : ℝ)) = Ps ^ (-(38 : ℝ)) / Ps ^ (2 : ℝ) := by
      rw [← Real.rpow_sub hPs0]; norm_num
    have hP2 : Ps ^ (2 : ℝ) = Ps ^ 2 := by norm_cast
    calc ν⁻¹ * (Pr.E t * asmF K K' β ν y t)
        ≤ ν⁻¹ * (Ps ^ (-(40 : ℝ)) * (β * ν)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hEx hfx hf0_nn (Real.rpow_nonneg hPs0.le _))
            (inv_nonneg.mpr hν0.le)
      _ = Ps ^ (-(38 : ℝ)) * (β / Ps ^ 2) := by rw [hP40, hP2]; field_simp
      _ ≤ Ps ^ (-(38 : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one (sq_pos_of_pos hPs0)).mpr (by nlinarith only [hβP, hPs1]))
            (Real.rpow_nonneg hPs0.le _)
      _ = Ps ^ (-(38 : ℝ)) := mul_one _
  have hCdisc_le : 2 * Real.sqrt 2 * (CPhi0 / a +
      Real.sqrt (2 * (CPhi0 / a + (a / 32 + a / 4 + 1) * (CPhi0 / a) ^ 2))) ≤ CdiscY := by
    have hCD_le : Real.sqrt (2 * (CPhi0 / a + (a / 32 + a / 4 + 1) * (CPhi0 / a) ^ 2)) ≤ CD_max := by
      rw [hCDmaxdef]; apply Real.sqrt_le_sqrt
      have hCa : CPhi0 / a ≤ CPhi0 := div_le_self hCPhi0_nn ha1
      have h1' : (a / 32 + a / 4 + 1) / a ^ 2 ≤ 2 := by
        rw [div_le_iff₀ (sq_pos_of_pos ha)]; nlinarith only [ha1]
      have hqa : (a / 32 + a / 4 + 1) * (CPhi0 / a) ^ 2 ≤ 2 * CPhi0 ^ 2 := by
        calc (a / 32 + a / 4 + 1) * (CPhi0 / a) ^ 2 = ((a / 32 + a / 4 + 1) / a ^ 2) * CPhi0 ^ 2 := by ring
          _ ≤ 2 * CPhi0 ^ 2 := mul_le_mul_of_nonneg_right h1' (sq_nonneg _)
      linarith only [hCa, hqa]
    have hCa : CPhi0 / a ≤ CPhi0 := div_le_self hCPhi0_nn ha1
    rw [hCdiscYdef]
    exact mul_le_mul_of_nonneg_left (add_le_add hCa hCD_le) (by positivity)
  have hlam_norm : (1 / 256 : ℝ) ≤ ‖(z₀ - (Pr.μ : ℂ)) / (2 * (a : ℂ))‖ ∧
      ‖(z₀ - (Pr.μ : ℂ)) / (2 * (a : ℂ))‖ ≤ 1 / 128 := by
    have h1 : ‖(z₀ - (Pr.μ : ℂ)) / (2 * (a : ℂ))‖ = |((1 / 64 : ℝ) * a - Pr.μ) / (2 * a)| := by
      rw [hz₀_val, ← Complex.ofReal_sub, show (2 : ℂ) * (a : ℂ) = ((2 * a : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs]
    rw [h1, abs_of_nonneg (div_nonneg (by linarith only [ha12, hμ1]) (by positivity))]
    exact ⟨(le_div_iff₀ (by positivity)).mpr (by linarith only [ha12, hμ1]),
      (div_le_iff₀ (by positivity)).mpr (by linarith only [hμ0])⟩
  obtain ⟨hHnz, hHrat⟩ := hKratio a ha_K' (z₀ - (Pr.μ : ℂ)) hlam_norm.1 hlam_norm.2 xc ⟨hxc_lo, hxc1⟩
  have hser_ne : serSol ν a 0 (z₀ - (Pr.μ : ℂ) - a) xc ≠ 0 := fun h0 => by
    apply hHnz; unfold freeH; rw [h0, mul_zero]
  have hev_M0 : ‖serSol1 ν a 0 (z₀ - (Pr.μ : ℂ) - a) xc / serSol ν a 0 (z₀ - (Pr.μ : ℂ) - a) xc‖ ≤ M₀ := by
    have hb₀_cl : b₀ ∈ lowAnnulusCl (1 / 64) (3 / 2) := by
      refine ⟨by simp [b₀]; norm_num, ?_, ?_⟩
      · rw [hb₀def, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num
      · rw [hb₀def, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num
    have hout' := hout a ha_A0 b₀ hb₀_cl Pr.μ hPμ0
    have heq : 2 * (a : ℂ) * b₀ - (a : ℂ) - (Pr.μ : ℂ) = z₀ - (Pr.μ : ℂ) - (a : ℂ) := by
      rw [← hz₀_eq2]; ring
    rw [← heq]
    exact (hout'.1 xc hxc_lo).2.2.1
  -- Frame identity and extended `𝒦 z₀ (√r h)` on `[1 - 1/(2a), 1 + 1/(2a)]`
  have hframe_id_z0 : ∀ f : Lp ℂ 2 (ouMeasure a),
      ((Γ z₀).comp (1 - (Pr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z₀))) f =
        frameB ha hz₀_re hz₀_ne ν Pr.μ (Φ z₀ f) := fun f => by
    obtain ⟨_, _, _, _, hbid, _, _, _⟩ := hfr_pt z₀ hz₀_norm
    have h1 := hbid f
    rw [hΓ_eq_of Γ_fr HΓ_fr z₀ hz₀Γ, hΦ_eq_of Pr_fr Φ_fr hPE_fr hPμ_fr HΦ_fr z₀ hz₀Φ,
      mult_op_eq_of_eq Pr_fr.ME Pr.ME (fun t => by show Pr_fr.E t = Pr.E t; rw [hPE_fr, hPE]),
      hPμ_fr, ← hPμ] at h1
    simpa only [ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self] using h1
  refine ⟨ha, Pr, Γ, Φ, hPE, hPμ, hPF, HΓ, HΦ, hz₀Γ, hz₀Φ, fun x hx h => ?_⟩
  have h12a : 1 / (2 * a) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [ha12]
  have hx_34 : x ∈ Icc (3 / 4 : ℝ) (5 / 4) := ⟨by linarith only [hx.1, h12a], by linarith only [hx.2, h12a]⟩
  have ha4_D0 : a ^ 4 ≤ a ^ D0 := by
    rw [← Real.rpow_natCast a 4, hD0def]
    exact Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num; linarith only [le_max_right DrHS 0])
  constructor
  · refine (hcol0_Φ x ⟨by linarith only [hx_34.1], by linarith only [hx_34.2]⟩ h).trans ?_
    have h1 : C0_Φ_c * a ^ 4 ≤ C0 * a ^ D0 :=
      mul_le_mul hC0_ge_Φ ha4_D0 (pow_nonneg ha.le 4) hC0_nn
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg h)
  · rw [hframe_id_z0]
    have hW_ne : KummerFrame.wronskian a (z₀ / (2 * (a : ℂ))) 1 ≠ 0 := by
      have hb_norm : ‖z₀ / (2 * (a : ℂ))‖ = (1 / 64 : ℝ) / 2 := by
        rw [norm_div, hz₀_norm, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
        field_simp [ha.ne']; ring
      obtain ⟨_, hWlo, _⟩ := hm2 a ha_m2' (z₀ / (2 * (a : ℂ))) hb_norm 1
      intro h0; rw [h0, norm_zero] at hWlo; exact not_lt_of_ge hWlo (by positivity)
    have hm3' := hm3 a ha_m3' z₀ hz₀_norm ν hνI Pr.μ ⟨hμ0, hμ1⟩ x hx_34
    have hBx := exp_half_sq_le_four_exp2_Ps_sq ha1 (by linarith only [Fa.hPb]) hP_Ps.1
      (by linarith only [hx_34.1]) hx.2
    have hbl := burnlow_frame_local_at Pr (Pr.Sr hν0) (ν := ν) (μ := Pr.μ) (ρ := 1 / 64)
      (CK := CK) (Cker := Cker) (CPhi := CPhi0) (CEY := CrHS * a ^ DrHS) (CEPhi := CE)
      (Cloc := C0_Φ_c * a ^ 4) (Ps := Ps) (xc := xc) (X₁ := X₁) (xh := xh_mid)
      (Bx := 4 * Real.exp 2 * Ps ^ 2) (εE := Ps ^ (-(40 : ℝ))) (εS := Ps ^ (-(38 : ℝ)))
      (M₀ := M₀) (x := x) (z := z₀)
      ha12 hν1 hν2.le rfl hμ0 hμ1 hPEc hρ0_pos hρ0_32 hz₀_re hz₀_ne hz₀_norm hW_ne hCker
      (fun y hy0 hy1 => (hm3' y hy0).1 hy1)
      (fun y hy1 hy2 => (hm3' y (by linarith only [hy1])).2.1 hy1 hy2)
      (fun y hy => (hm3' y (by linarith only [hx_34.1, hy])).2.2 hy) HΦ hz₀Φ hPs0 hx_34 hxc_lo hxc_lt hX₁_le_mid
      ⟨by linarith only [hxhmid_Icc.1], hxhmid_Icc.2⟩ hxc1 hBx hE_lo
      (Real.rpow_nonneg hPs0.le _) (Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num))
      hcoldE hcoldr hCPhi0_nn hΦz0_n hCE0 hEΦz0 hEYz0 (by positivity)
      (fun h' => ⟨fun t ht => hcol0_Φ t ⟨by linarith only [hxc_Icc.1, ht.1], by linarith only [hxhmid_Icc.2, ht.2]⟩ h',
        hcol0_Φ x ⟨by linarith only [hx_34.1], by linarith only [hx_34.2]⟩ h'⟩)
      hM₀0 hser_ne hev_M0 hCK hHnz hHrat hε_rob hε_diff hεr_exp h
    refine hbl.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg h))
    exact low_z0_K_arith ha ha1 hPs0 hPs1 hCK.le hCker.le hCPhi0_nn hCdiscY0 hCdiscB0 hChot0_gl
      hC0_Φ_c0 hCrHS0 hCE0 hC0_ge_K hD0_nn hCDmaxdef hCdiscBdef hChotdef hC0Kc hD0def hCdisc_le

private lemma prelow_amp_arith {a Bz Cs C0 D0 Kc Dc κ0_K_c Kr Mw_c Ccol_c Dcol C_amp D_amp : ℝ}
    (ha : 0 < a) (ha1 : 1 ≤ a) (hBz1 : 1 ≤ Bz) (hCs0 : 0 ≤ Cs) (hC0_nn : 0 ≤ C0)
    (hKc0 : 0 ≤ Kc) (hκ0_K_c0 : 0 ≤ κ0_K_c) (hKr0 : 0 ≤ Kr) (hMw_c0 : 0 ≤ Mw_c)
    (hCamp0 : 0 ≤ C_amp) (hDamp0 : 0 ≤ D_amp)
    (hDcol_ge_D0 : D0 ≤ Dcol) (hDcol_ge_Dc1 : Dc + 1 ≤ Dcol)
    (hCcolc : Ccol_c = C0 + (Bz + 1) * (Real.exp 1 * Cs) * (Real.sqrt 2 * (Kc + κ0_K_c + 2 * Kc)))
    (hCamp_ge_col : Ccol_c ≤ C_amp)
    (hCamp_ge_rhs : 6 * Real.exp 1 * Cs + 2 * Ccol_c * (5 * Mw_c * (Real.sqrt 2 * Kr)) ≤ C_amp)
    (hDampdef : D_amp = Dcol + 2) :
    (C0 * a ^ D0 + (Bz + 1) * a * (Real.exp 1 * Cs) * (Real.sqrt 2 * Kc * a ^ Dc) ≤ C_amp * a ^ D_amp) ∧
    (C0 * a ^ D0 + (Bz + 1) * a * (Real.exp 1 * Cs) *
        (Real.sqrt 2 * κ0_K_c * a ^ Dc + 2 * (Real.sqrt 2 * Kc * a ^ Dc)) ≤ C_amp * a ^ D_amp) ∧
    (6 * Real.exp 1 * Cs +
        (C0 * a ^ D0 + (Bz + 1) * a * (Real.exp 1 * Cs) * (Real.sqrt 2 * Kc * a ^ Dc) +
          (C0 * a ^ D0 + (Bz + 1) * a * (Real.exp 1 * Cs) *
            (Real.sqrt 2 * κ0_K_c * a ^ Dc + 2 * (Real.sqrt 2 * Kc * a ^ Dc)))) *
        (5 * (Mw_c * a ^ 2) * (Real.sqrt 2 * Kr)) ≤ C_amp * a ^ D_amp) := by
  have haD0_Dcol : a ^ D0 ≤ a ^ Dcol := Real.rpow_le_rpow_of_exponent_le ha1 hDcol_ge_D0
  have haDc1_Dcol : a * a ^ Dc ≤ a ^ Dcol := by
    rw [mul_comm, ← Real.rpow_add_one ha.ne']
    exact Real.rpow_le_rpow_of_exponent_le ha1 hDcol_ge_Dc1
  have hCcol_Φ_le : C0 * a ^ D0 + (Bz + 1) * a * (Real.exp 1 * Cs) *
      (Real.sqrt 2 * Kc * a ^ Dc) ≤ Ccol_c * a ^ Dcol := by
    rw [hCcolc]
    have h1 : C0 * a ^ D0 ≤ C0 * a ^ Dcol := mul_le_mul_of_nonneg_left haD0_Dcol hC0_nn
    have h2 : (Bz + 1) * a * (Real.exp 1 * Cs) * (Real.sqrt 2 * Kc * a ^ Dc) =
        (Bz + 1) * (Real.exp 1 * Cs) * (Real.sqrt 2 * Kc) * (a * a ^ Dc) := by ring
    have h3 : (Bz + 1) * (Real.exp 1 * Cs) * (Real.sqrt 2 * Kc) * (a * a ^ Dc) ≤
        (Bz + 1) * (Real.exp 1 * Cs) * (Real.sqrt 2 * (Kc + κ0_K_c + 2 * Kc)) * a ^ Dcol := by
      have : Real.sqrt 2 * Kc ≤ Real.sqrt 2 * (Kc + κ0_K_c + 2 * Kc) :=
        mul_le_mul_of_nonneg_left (by linarith only [hKc0, hκ0_K_c0]) (Real.sqrt_nonneg _)
      gcongr
    linarith only [h1, h2, h3]
  have hCcol_K_le : C0 * a ^ D0 + (Bz + 1) * a * (Real.exp 1 * Cs) *
      (Real.sqrt 2 * κ0_K_c * a ^ Dc + 2 * (Real.sqrt 2 * Kc * a ^ Dc)) ≤ Ccol_c * a ^ Dcol := by
    rw [hCcolc]
    have h1 : C0 * a ^ D0 ≤ C0 * a ^ Dcol := mul_le_mul_of_nonneg_left haD0_Dcol hC0_nn
    have h2 : (Bz + 1) * a * (Real.exp 1 * Cs) *
        (Real.sqrt 2 * κ0_K_c * a ^ Dc + 2 * (Real.sqrt 2 * Kc * a ^ Dc)) =
        (Bz + 1) * (Real.exp 1 * Cs) * (Real.sqrt 2 * (κ0_K_c + 2 * Kc)) * (a * a ^ Dc) := by ring
    have h3 : (Bz + 1) * (Real.exp 1 * Cs) * (Real.sqrt 2 * (κ0_K_c + 2 * Kc)) * (a * a ^ Dc) ≤
        (Bz + 1) * (Real.exp 1 * Cs) * (Real.sqrt 2 * (Kc + κ0_K_c + 2 * Kc)) * a ^ Dcol := by
      have : Real.sqrt 2 * (κ0_K_c + 2 * Kc) ≤ Real.sqrt 2 * (Kc + κ0_K_c + 2 * Kc) :=
        mul_le_mul_of_nonneg_left (by linarith only [hKc0]) (Real.sqrt_nonneg _)
      gcongr
    linarith only [h1, h2, h3]
  have haDcol_Damp : a ^ Dcol ≤ a ^ D_amp :=
    Real.rpow_le_rpow_of_exponent_le ha1 (by rw [hDampdef]; linarith)
  have hCcol_to_Camp : Ccol_c * a ^ Dcol ≤ C_amp * a ^ D_amp :=
    mul_le_mul hCamp_ge_col haDcol_Damp (Real.rpow_nonneg ha.le _) hCamp0
  refine ⟨hCcol_Φ_le.trans hCcol_to_Camp, hCcol_K_le.trans hCcol_to_Camp, ?_⟩
  have hpow2 : a ^ Dcol * a ^ 2 = a ^ D_amp := by
    rw [hDampdef, Real.rpow_add ha, Real.rpow_two]
  have h1_Damp : (1 : ℝ) ≤ a ^ D_amp := Real.one_le_rpow ha1 hDamp0
  have hsum_col : (C0 * a ^ D0 + (Bz + 1) * a * (Real.exp 1 * Cs) * (Real.sqrt 2 * Kc * a ^ Dc) +
      (C0 * a ^ D0 + (Bz + 1) * a * (Real.exp 1 * Cs) *
        (Real.sqrt 2 * κ0_K_c * a ^ Dc + 2 * (Real.sqrt 2 * Kc * a ^ Dc)))) ≤
      2 * Ccol_c * a ^ Dcol := by linarith only [hCcol_Φ_le, hCcol_K_le]
  have hmul := mul_le_mul_of_nonneg_right hsum_col
    (show 0 ≤ 5 * (Mw_c * a ^ 2) * (Real.sqrt 2 * Kr) by positivity)
  have hre : 2 * Ccol_c * a ^ Dcol * (5 * (Mw_c * a ^ 2) * (Real.sqrt 2 * Kr)) =
      2 * Ccol_c * (5 * Mw_c * (Real.sqrt 2 * Kr)) * a ^ D_amp := by
    rw [← hpow2]; ring
  have hfirst : 6 * Real.exp 1 * Cs ≤ (6 * Real.exp 1 * Cs) * a ^ D_amp :=
    le_mul_of_one_le_right (by positivity) h1_Damp
  have hle_amp : 6 * Real.exp 1 * Cs +
      (C0 * a ^ D0 + (Bz + 1) * a * (Real.exp 1 * Cs) * (Real.sqrt 2 * Kc * a ^ Dc) +
        (C0 * a ^ D0 + (Bz + 1) * a * (Real.exp 1 * Cs) *
          (Real.sqrt 2 * κ0_K_c * a ^ Dc + 2 * (Real.sqrt 2 * Kc * a ^ Dc)))) *
      (5 * (Mw_c * a ^ 2) * (Real.sqrt 2 * Kr)) ≤
      (6 * Real.exp 1 * Cs + 2 * Ccol_c * (5 * Mw_c * (Real.sqrt 2 * Kr))) * a ^ D_amp := by
    linarith only [hfirst, hmul, hre]
  exact hle_amp.trans (mul_le_mul_of_nonneg_right hCamp_ge_rhs (Real.rpow_nonneg ha.le _))

set_option maxHeartbeats 4000000 in
/-- **Step 1 of Theorem `prelowv4:theorem` for the constructed family** (`prelowv4:local-amplitude`
on `[1 - 1/(2a), 1 + 1/(2a)]`):
for fixed `ν ∈ [1/2, 1)`, `0 < ρ ≤ 1`, `B ≥ 3/2`, `0 < ε ≤ 1/2`, there exist `C_ord, D_ord`,
`C_amp, D_amp ≥ 0` and `β₀` such that for all `β ≥ β₀`:
at every `z = 2 a b` with `b ∈ lowAnnulus ρ B` and `|b - 1/2|, |b - 1| ≥ ε / 2`:
* `z ∈ nonEig 𝓛` and `‖R z‖ ≤ C_ord * a ^ D_ord`,
* `‖ouRep ha (Φ_z(√r h)) x‖ ≤ C_amp * a ^ D_amp * ‖h‖` and
  `‖ouRep ha (𝒦_z(√r h)) x‖ ≤ C_amp * a ^ D_amp * ‖h‖` on `[1 - 1/(2a), 1 + 1/(2a)]`,
* `‖ouRep ha (R z g).1 x‖ + ‖ouRep ha (R z g).2 x‖ ≤ C_amp * a ^ D_amp * √P * ‖g‖`
  for all `x ∈ [1 - 1/(2a), 1 + 1/(2a)]` and all `g : 𝓗 × 𝓗`. -/
theorem prelow_local_amplitude_family (hF : ColdFamily K K') {ν ρ B ε : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ0 : 0 < ρ) (_hρ1 : ρ ≤ 1) (hB : 3 / 2 ≤ B)
    (hε0 : 0 < ε) (_hε2 : ε ≤ 1 / 2) :
    ∃ C_ord D_ord C_amp D_amp : ℝ,
      0 ≤ C_ord ∧ 0 ≤ D_ord ∧ 0 ≤ C_amp ∧ 0 ≤ D_amp ∧
      ∃ β₀ : ℝ, ∀ β ≥ β₀,
        let y := mZero K K' β ν
        let a := y.2.2.2.1
        let P := Pstar a
        ∃ (ha : 0 < a) (Pr : CoupledProfile)
          (Γ Φ : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
          (R : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
            (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))),
          let 𝓛 := coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm
            (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
            (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1))
          Pr.E = profE K K' β ν y ∧
          Pr.μ = mMu K ν a y.2.2.1 ∧
          (∀ x, Pr.F x = profE K K' β ν y x * asmF K K' β ν y (max x 0)) ∧
          IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ ∧
          IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm) (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ ∧
          IsResolventOn 𝓛 (nonEig 𝓛) R ∧
          ∀ b ∈ lowAnnulus ρ B, ε / 2 ≤ ‖b - 1 / 2‖ → ε / 2 ≤ ‖b - 1‖ →
            let z := 2 * (a : ℂ) * b
            z ∈ nonEig 𝓛 ∧
            ‖R z‖ ≤ C_ord * a ^ D_ord ∧
            (∀ x ∈ Icc (1 - 1 / (2 * a)) (1 + 1 / (2 * a)), ∀ h : Lp ℂ 2 (ouMeasure a),
              ‖ouRep ha (Φ z (((Pr.Sr (lt_of_lt_of_le (by norm_num) hν1)).op :
                  Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h)) x‖ ≤
                C_amp * a ^ D_amp * ‖h‖ ∧
              ‖ouRep ha (((Γ z).comp (1 - (Pr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ]
                  Lp ℂ 2 (ouMeasure a)).comp (Φ z)))
                (((Pr.Sr (lt_of_lt_of_le (by norm_num) hν1)).op :
                  Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h)) x‖ ≤
                C_amp * a ^ D_amp * ‖h‖) ∧
            (∀ x ∈ Icc (1 - 1 / (2 * a)) (1 + 1 / (2 * a)),
              ∀ g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a),
                ‖ouRep ha (R z g).1 x‖ + ‖ouRep ha (R z g).2 x‖ ≤
                  C_amp * a ^ D_amp * Real.sqrt P * ‖g‖) := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨ρ', hρ'def⟩ : ∃ ρ' : ℝ, ρ' = min ρ (1 / 64) := ⟨_, rfl⟩
  have hρ'0 : 0 < ρ' := by rw [hρ'def]; exact lt_min hρ0 (by norm_num)
  have hρ'1 : ρ' ≤ 1 := by rw [hρ'def]; exact (min_le_right _ _).trans (by norm_num)
  have hρ'_le : ρ' ≤ ρ := by rw [hρ'def]; exact min_le_left _ _
  have hρ'_64 : ρ' ≤ 1 / 64 := by rw [hρ'def]; exact min_le_right _ _
  obtain ⟨β_low, Kci, _, hKci, _, _, hlow_fam⟩ := lowv4_theorem_family hF hν1 hν2 hρ'0 hρ'1 hB
  obtain ⟨β_fc, hfc⟩ := fuelcommonv4_family_uniform hF
  obtain ⟨β_amu, hamu⟩ := family_a_mu_large hF 0 (μ₀ := min (ε / (8 * Kci)) 1) (by positivity)
  obtain ⟨Kc, Dc, Kr, Kn, hKc0, hDc0, hKr0, hKn0, β_loc, hloc⟩ :=
    fixedlowv4_localized_family hF hν1 hν2 hρ'0 hρ'1 hB
  obtain ⟨C0, D0, hC0_nn, hD0_nn, β_z0, hz0_ext⟩ :=
    low_z0_extended_columns_family hF hν1 hν2
  obtain ⟨β_scale, hscale⟩ := asm_scale hF
  obtain ⟨KN_d, _, hdata_d⟩ := family_scale_data hF 40 (by norm_num)
  obtain ⟨_, _, β_dat, hdat⟩ := hdata_d KN_d le_rfl
  -- Constants matching `prelow_amplitude_point` with `δ = ρ' / 2`, `Bz = 2 * B`, `A_s = Kn`
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = ρ' / 2 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδdef]; positivity
  obtain ⟨Bz, hBzdef⟩ : ∃ Bz : ℝ, Bz = 2 * B := ⟨_, rfl⟩
  have hBz1 : 1 ≤ Bz := by rw [hBzdef]; linarith
  let Cs : ℝ := scalarRowConst δ Bz Kn
  have hCs0 : 0 ≤ Cs := scalarRowConst_nonneg δ Bz Kn
  obtain ⟨κ0_K_c, hκ0Kc⟩ : ∃ κ0_K_c : ℝ, κ0_K_c = (9 + 12 / ρ') * Kc := ⟨_, rfl⟩
  have hκ0_K_c0 : 0 ≤ κ0_K_c := by rw [hκ0Kc]; positivity
  obtain ⟨Ccol_c, hCcolc⟩ : ∃ Ccol_c : ℝ, Ccol_c = C0 + (Bz + 1) * (Real.exp 1 * Cs) *
      (Real.sqrt 2 * (Kc + κ0_K_c + 2 * Kc)) := ⟨_, rfl⟩
  have hCcol_c0 : 0 ≤ Ccol_c := by rw [hCcolc]; positivity
  obtain ⟨Dcol, hDcol⟩ : ∃ Dcol : ℝ, Dcol = max D0 (Dc + 1) := ⟨_, rfl⟩
  have hDcol_ge_D0 : D0 ≤ Dcol := by rw [hDcol]; exact le_max_left _ _
  have hDcol_ge_Dc1 : Dc + 1 ≤ Dcol := by rw [hDcol]; exact le_max_right _ _
  have hDcol0 : 0 ≤ Dcol := le_trans hD0_nn hDcol_ge_D0
  obtain ⟨Mw_c, hMwc⟩ : ∃ Mw_c : ℝ, Mw_c = Kci * (1 + 4 / ε) := ⟨_, rfl⟩
  have hMw_c0 : 0 ≤ Mw_c := by rw [hMwc]; positivity
  obtain ⟨C_ord, hCorddef⟩ : ∃ C_ord : ℝ, C_ord = 6 * Kn + (Kc + κ0_K_c) * (Mw_c * (5 * Kr)) := ⟨_, rfl⟩
  have hCord0 : 0 ≤ C_ord := by rw [hCorddef]; positivity
  obtain ⟨D_ord, hDorddef⟩ : ∃ D_ord : ℝ, D_ord = Dc + 2 := ⟨_, rfl⟩
  have hDord0 : 0 ≤ D_ord := by rw [hDorddef]; linarith
  obtain ⟨C_amp, hCampdef⟩ : ∃ C_amp : ℝ, C_amp = max Ccol_c (6 * Real.exp 1 * Cs + 2 * Ccol_c * (5 * Mw_c * (Real.sqrt 2 * Kr))) := ⟨_, rfl⟩
  have hCamp_ge_col : Ccol_c ≤ C_amp := by rw [hCampdef]; exact le_max_left _ _
  have hCamp_ge_rhs : 6 * Real.exp 1 * Cs + 2 * Ccol_c * (5 * Mw_c * (Real.sqrt 2 * Kr)) ≤ C_amp := by
    rw [hCampdef]; exact le_max_right _ _
  have hCamp0 : 0 ≤ C_amp := le_trans hCcol_c0 hCamp_ge_col
  obtain ⟨D_amp, hDampdef⟩ : ∃ D_amp : ℝ, D_amp = Dcol + 2 := ⟨_, rfl⟩
  have hDamp0 : 0 ≤ D_amp := by rw [hDampdef]; linarith
  let β₀ : ℝ := max
      (max (max (max β_low β_fc) (max β_amu β_loc)) (max (max β_z0 β_scale) β_dat))
      (Real.exp (max (8 * Kci / ε) 100))
  refine ⟨C_ord, D_ord, C_amp, D_amp, hCord0, hDord0, hCamp0, hDamp0, β₀, fun β hβ => ?_⟩
  have hβ1 := (le_max_left _ _).trans hβ
  have hβ_exp : Real.exp (max (8 * Kci / ε) 100) ≤ β := (le_max_right _ _).trans hβ
  have hβ_low : β_low ≤ β := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hβ1
  have hβ_fc : β_fc ≤ β := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hβ1
  have hβ_amu : β_amu ≤ β := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hβ1
  have hβ_loc : β_loc ≤ β := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hβ1
  have hβ_z0 : β_z0 ≤ β := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hβ1
  have hβ_scale : β_scale ≤ β := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hβ1
  have hβ_dat : β_dat ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ1
  let y := mZero K K' β ν
  let a := y.2.2.2.1
  let P := Pstar a
  obtain ⟨ha, Pr, Γ, Φ, _, _, hPE, hPμ, hPF, HΓ, HΦ, _, _, _, hex1, hex2, _, _, hloc_rt, hoff, hin⟩ :=
    hlow_fam β hβ_low
  obtain ⟨_, _, _, _, _, Hfc, _, _, _⟩ := hfc β hβ_fc ν hνI
  obtain ⟨hΩΓ, hΩΦ⟩ := frame_region_nonEig ha hν1 hν2.le (Ω := lowAnnulus ρ' B)
    (fun b hb => hb.1.le) (fun b hb => lowAnnulusCl_ne hρ'0 (lowAnnulus_subset ρ' B hb))
    Hfc Pr.Vm (funext fun x => by show Pr.μ - Pr.E x = _; rw [hPE, hPμ])
  obtain ⟨R, HR, -, -, -⟩ := coupled_resolvent ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
  obtain ⟨_, Pr_loc, Γ_loc, Φ_loc, Ps_loc, hPs_loc0, hPE_loc, hPμ_loc, hPF_loc, HΓ_loc, HΦ_loc,
    ⟨ξm_loc, hξm_loc, hmax_loc, hPs_loc⟩, hloc_pt⟩ := hloc β hβ_loc
  obtain ⟨_, Pr_z0, Γ_z0, Φ_z0, hPE_z0, hPμ_z0, hPF_z0, HΓ_z0, HΦ_z0, hz0Γ', hz0Φ', hz0_bd⟩ :=
    hz0_ext β hβ_z0
  obtain ⟨ξm, hξm, hmax, hbox, hGt, Fa, hPs0, _, _, hla, _, _, _, _, _, _, _⟩ :=
    hdat β hβ_dat ν hνI
  obtain ⟨_, ξm', hξm', hmax', _, hratio⟩ := hscale β hβ_scale ν hνI y hbox hGt
  obtain ⟨_, hμ_pos, hμ_sm_both⟩ := hamu β hβ_amu ν hνI
  have hμ_sm : mMu K ν a y.2.2.1 ≤ ε / (8 * Kci) := hμ_sm_both.trans (min_le_left _ _)
  have hμ0 : 0 ≤ Pr.μ := by rw [hPμ]; exact hμ_pos.le
  have hμ1 : Pr.μ ≤ 1 := by rw [hPμ]; exact hμ_sm_both.trans (min_le_right _ _)
  obtain ⟨Ps, hPsdef⟩ : ∃ Ps : ℝ, Ps = asmP K K' β ν y ξm := ⟨_, rfl⟩
  rw [← hPsdef] at hPs0
  have hPs_eq : ∀ ξ₁ ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξ₁) →
      asmP K K' β ν y ξ₁ = Ps := fun ξ₁ hξ₁ hm₁ => by
    simp only [hPsdef, asmP]; rw [le_antisymm (hmax ξ₁ hξ₁) (hm₁ ξm hξm)]
  have hPs_loc_eq : Ps_loc = Ps := hPs_loc.trans (hPs_eq ξm_loc hξm_loc hmax_loc)
  have hPs_sc : asmP K K' β ν y ξm' = Ps := hPs_eq ξm' hξm' hmax'
  have hP_pos : 0 < P := Fa.Pb_pos
  have hβ0 : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβ_exp
  have hP_Ps : P ≤ 2 * Ps ∧ Ps ≤ 2 * P :=
    scale_Ps_comparable Fa
      ((Real.exp_le_exp.mpr (by linarith only [le_max_right (8 * Kci / ε) (100 : ℝ)])).trans hβ_exp)
      (by rwa [hPs_sc] at hratio)
  have ha_req : max (8 * Kci / ε) 100 ≤ a :=
    ((Real.le_log_iff_exp_le hβ0).mpr hβ_exp).trans hla
  have ha_Kci : 8 * Kci / ε ≤ a := (le_max_left _ _).trans ha_req
  have ha100 : 100 ≤ a := (le_max_right _ _).trans ha_req
  have ha1 : 1 ≤ a := by linarith only [ha100]
  -- Resolvent & multiplier gluing
  have hΦ_eq_of : ∀ (P' : CoupledProfile) (Φ' : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)),
      P'.E = profE K K' β ν y → P'.μ = mMu K ν a y.2.2.1 →
      IsResolventOn (commonLin ha hν1 hν2.le P'.Vm) (nonEig (commonLin ha hν1 hν2.le P'.Vm)) Φ' →
      ∀ w ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm), Φ' w = Φ w := fun P' Φ' h1 h2 HΦ' w hw =>
    ((fuel_resolvent_eq_of_eq_profile ha hν1 hν2.le (hPE.trans h1.symm) (hPμ.trans h2.symm)
      HΦ HΦ').2 w hw).symm
  have hΓ_eq_of : ∀ (Γ' : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)),
      IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ' →
      ∀ w ∈ nonEig (ouGenLin ha), Γ' w = Γ w := fun Γ' HΓ' w hw =>
    (HΓ.eq_of_isResolventOn HΓ' hw).symm
  have hME_eq_of : ∀ (P' : CoupledProfile), P'.E = profE K K' β ν y →
      (P'.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) = Pr.ME.op := fun P' h1 =>
    mult_op_eq_of_eq P'.ME Pr.ME fun t => by show P'.E t = Pr.E t; rw [h1, hPE]
  have hSr_eq_of : ∀ (P' : CoupledProfile),
      (∀ t, P'.F t = profE K K' β ν y t * asmF K K' β ν y (max t 0)) →
      ((P'.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) = (Pr.Sr hν0).op := fun P' h1 =>
    mult_op_eq_of_eq (P'.Sr hν0) (Pr.Sr hν0) fun t => by
      show Real.sqrt (ν⁻¹ * P'.F t) = Real.sqrt (ν⁻¹ * Pr.F t); rw [h1 t, hPF t]
  -- `z₀ = (1/64) a` data transferred to `(Pr, Γ, Φ)`
  let b₀ : ℂ := ((1 / 128 : ℝ) : ℂ)
  have hb₀def : b₀ = ((1 / 128 : ℝ) : ℂ) := rfl
  let z₀ : ℂ := (((1 / 64 : ℝ) * a : ℝ) : ℂ)
  have hz₀_val : z₀ = (((1 / 64 : ℝ) * a : ℝ) : ℂ) := rfl
  have hz₀_eq2 : z₀ = 2 * (a : ℂ) * b₀ := by rw [hz₀_val, hb₀def]; push_cast; ring
  have hb₀_mem : b₀ ∈ lowAnnulus ρ' B := by
    refine ⟨by simp [b₀]; norm_num, ?_, ?_⟩
    · rw [hb₀def, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      linarith only [hρ'_64]
    · rw [hb₀def, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith only [hB]
  have hz₀_le_a : ‖z₀‖ ≤ a := by
    rw [hz₀_val, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith only [ha]
  have hz₀Γ : z₀ ∈ nonEig (ouGenLin ha) := by rw [hz₀_eq2]; exact hΩΓ b₀ hb₀_mem
  have hz₀Φ : z₀ ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) := by rw [hz₀_eq2]; exact hΩΦ b₀ hb₀_mem
  have hz0_bd_Pr : ∀ x ∈ Icc (1 - 1 / (2 * a)) (1 + 1 / (2 * a)), ∀ h : Lp ℂ 2 (ouMeasure a),
      ‖ouRep ha (Φ z₀ (((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h)) x‖ ≤
        C0 * a ^ D0 * ‖h‖ ∧
      ‖ouRep ha (((Γ z₀).comp (1 - (Pr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z₀)))
        (((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h)) x‖ ≤
        C0 * a ^ D0 * ‖h‖ := fun x hx h => by
    have h1 := hz0_bd x hx h
    rw [hΦ_eq_of Pr_z0 Φ_z0 hPE_z0 hPμ_z0 HΦ_z0 z₀ hz₀Φ, hΓ_eq_of Γ_z0 HΓ_z0 z₀ hz₀Γ,
      hME_eq_of Pr_z0 hPE_z0, hSr_eq_of Pr_z0 hPF_z0] at h1
    exact h1
  -- Schur roots & inverse bound on `lowAnnulus ρ' B` (already unpacked from `hlow_fam`)
  have hKμ : Kci * (1 / a + Pr.μ) ≤ ε / 4 :=
    kc_small hKci hε0 ha_Kci (by rw [hPμ]; exact hμ_sm)
  -- `√(P/Ps) ≤ √2` and `√(Ps/P) ≤ √2`
  have hsq_Ps_P : Real.sqrt P / Real.sqrt Ps ≤ Real.sqrt 2 ∧ Real.sqrt Ps / Real.sqrt P ≤ Real.sqrt 2 := by
    constructor
    · rw [← Real.sqrt_div hP_pos.le]; exact Real.sqrt_le_sqrt (by rw [div_le_iff₀ hPs0]; linarith only [hP_Ps.1])
    · rw [← Real.sqrt_div hPs0.le]; exact Real.sqrt_le_sqrt (by rw [div_le_iff₀ hP_pos]; linarith only [hP_Ps.2])
  have hκ0_P : ∀ h : Lp ℂ 2 (ouMeasure a),
      ‖Φ z₀ (((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h)‖ ≤
        (Real.sqrt 2 * Kc * a ^ Dc) / Real.sqrt P * ‖h‖ ∧
      ‖((Γ z₀).comp (1 - (Pr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z₀)))
        (((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h)‖ ≤
        (Real.sqrt 2 * κ0_K_c * a ^ Dc) / Real.sqrt P * ‖h‖ := fun h => by
    have h1 := hloc_pt b₀ hb₀_mem
    rw [hPs_loc_eq, ← hz₀_eq2, hΦ_eq_of Pr_loc Φ_loc hPE_loc hPμ_loc HΦ_loc z₀ hz₀Φ,
      hΓ_eq_of Γ_loc HΓ_loc z₀ hz₀Γ, hME_eq_of Pr_loc hPE_loc, hSr_eq_of Pr_loc hPF_loc] at h1
    have hinv : 1 / Real.sqrt Ps ≤ Real.sqrt 2 / Real.sqrt P := by
      have := hsq_Ps_P.1; rw [div_le_iff₀ (Real.sqrt_pos.mpr hPs0)] at this
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hPs0) (Real.sqrt_pos.mpr hP_pos)]; linarith only [this]
    constructor
    · have hb := (((Φ z₀).comp ((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))).le_opNorm h).trans
        (mul_le_mul_of_nonneg_right ((BasisTrace.IsHS.norm_le (hermiteBasis ha) h1.1.1).trans h1.1.2) (norm_nonneg h))
      refine hb.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg h))
      calc Kc * a ^ Dc / Real.sqrt Ps = (Kc * a ^ Dc) * (1 / Real.sqrt Ps) := by ring
        _ ≤ (Kc * a ^ Dc) * (Real.sqrt 2 / Real.sqrt P) := mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = (Real.sqrt 2 * Kc * a ^ Dc) / Real.sqrt P := by ring
    · have hb := ((((Γ z₀).comp (1 - (Pr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z₀))).comp
          ((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))).le_opNorm h).trans
        (mul_le_mul_of_nonneg_right ((BasisTrace.IsHS.norm_le (hermiteBasis ha) h1.2.1.1).trans h1.2.1.2) (norm_nonneg h))
      refine hb.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg h))
      calc (9 + 12 / ρ') * (Kc * a ^ Dc / Real.sqrt Ps) = (κ0_K_c * a ^ Dc) * (1 / Real.sqrt Ps) := by rw [hκ0Kc]; ring
        _ ≤ (κ0_K_c * a ^ Dc) * (Real.sqrt 2 / Real.sqrt P) := mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = (Real.sqrt 2 * κ0_K_c * a ^ Dc) / Real.sqrt P := by ring
  -- Assemble for every `b ∈ lowAnnulus ρ B` with `|b - 1/2|, |b - 1| ≥ ε / 2`
  refine ⟨ha, Pr, Γ, Φ, R, hPE, hPμ, hPF, HΓ, HΦ, HR, fun b hb hb12 hb1 => ?_⟩
  have hb' : b ∈ lowAnnulus ρ' B := ⟨hb.1, lt_of_le_of_lt (by linarith only [hρ'_le]) hb.2.1, hb.2.2⟩
  let z := 2 * (a : ℂ) * b
  have hzdef : z = 2 * (a : ℂ) * b := rfl
  have hz_norm_eq : ‖z‖ = 2 * a * ‖b‖ := by
    rw [hzdef, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
      show ‖(2 : ℂ)‖ = 2 by norm_num]
  have hz_norm : ‖z‖ ≤ Bz * a := by rw [hz_norm_eq, hBzdef]; nlinarith only [hb.2.2, ha]
  have hzδ : δ * a ≤ ‖z‖ := by rw [hz_norm_eq, hδdef]; nlinarith only [hb'.2.1, ha]
  have hz8 : -(a / 8) ≤ z.re := by
    rw [hzdef, show (2 * (a : ℂ) * b).re = 2 * a * b.re by
      have : 2 * (a : ℂ) * b = ((2 * a : ℝ) : ℂ) * b := by push_cast; ring
      rw [this, Complex.re_ofReal_mul]]
    nlinarith only [hb'.1, ha]
  -- Schur bound at `b`
  have hKa : 0 ≤ Kci * a ^ 2 := by positivity
  have hSchur : IsUnit (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z)) ∧
      ‖Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z))‖ ≤ Mw_c * a ^ 2 := by
    have hdisc : ∀ p : ℂ, p = 1 ∨ p = 1 / 2 → b ∈ ball p (1 / 16) → ε / 2 ≤ ‖b - p‖ →
        IsUnit (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z)) ∧
        ‖Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z))‖ ≤ Mw_c * a ^ 2 := by
      intro p hp hbp hbpε
      obtain ⟨w, hw, hwnu⟩ : ∃ w ∈ ball p (1 / 16), ¬ IsUnit (1 - schurOp (Pr.Sr hν0) Pr.ME
          (Γ (2 * a * w)) (Φ (2 * a * w))) := by
        rcases hp with rfl | rfl
        · obtain ⟨w, hw, -⟩ := hex1; exact ⟨w, hw.1, hw.2⟩
        · obtain ⟨w, hw, -⟩ := hex2; exact ⟨w, hw.1, hw.2⟩
      have hbw := dist_root_ge hbpε ((hloc_rt p hp w hw hwnu).trans hKμ)
      have hbw0 : b ≠ w := fun h => by rw [h, sub_self, norm_zero] at hbw; linarith only [hbw, hε0]
      obtain ⟨hu, hinvb⟩ := hin p hp w hw hwnu b hbp hbw0
      exact ⟨hu, (le_of_dist_mul_le hε0 hbw (norm_nonneg _) hKa hinvb).trans_eq (by rw [hMwc]; ring)⟩
    by_cases hbd : b ∈ ball (1 : ℂ) (1 / 16) ∪ ball (1 / 2 : ℂ) (1 / 16)
    · rcases hbd with h1 | h2
      · exact hdisc 1 (Or.inl rfl) h1 hb1
      · exact hdisc (1 / 2) (Or.inr rfl) h2 hb12
    · obtain ⟨hu, hinvb⟩ := hoff b hb' hbd
      have h4 : 0 ≤ 4 / ε := by positivity
      exact ⟨hu, hinvb.trans (by rw [hMwc]; nlinarith only [hKa, h4])⟩
  -- Localized HS bounds at `z`
  have hloc_b := hloc_pt b hb'
  rw [hPs_loc_eq, ← hzdef, hΦ_eq_of Pr_loc Φ_loc hPE_loc hPμ_loc HΦ_loc z (hΩΦ b hb'),
    hΓ_eq_of Γ_loc HΓ_loc z (hΩΓ b hb'), hME_eq_of Pr_loc hPE_loc, hSr_eq_of Pr_loc hPF_loc] at hloc_b
  have ha34 : 1 ≤ Real.sqrt (Real.sqrt (a ^ 3)) :=
    Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (one_le_pow₀ ha1))
  have hloc_sum : ‖Φ z‖ + ‖Γ z‖ +
      ‖(Γ z).comp (1 - (Pr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z))‖ ≤ Kn / a :=
    hloc_b.2.2.2.2.2
  have hAΦ : ‖Φ z‖ ≤ Kn / a := by
    have h1 := norm_nonneg (Γ z)
    have h2 := norm_nonneg ((Γ z).comp (1 - (Pr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z)))
    linarith only [hloc_sum, h1, h2]
  have hAΓ : ‖Γ z‖ ≤ Kn / a := by
    have h1 := norm_nonneg (Φ z)
    have h2 := norm_nonneg ((Γ z).comp (1 - (Pr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z)))
    linarith only [hloc_sum, h1, h2]
  have hAK : ‖(Γ z).comp (1 - (Pr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z))‖ ≤ Kn / a := by
    have h1 := norm_nonneg (Φ z); have h2 := norm_nonneg (Γ z)
    linarith only [hloc_sum, h1, h2]
  have hκK_hs : BasisTrace.IsHS (hermiteBasis ha) (((Γ z).comp
        (1 - (Pr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z))).comp
        ((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))) ∧
      BasisTrace.hsNorm (hermiteBasis ha) (((Γ z).comp
        (1 - (Pr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z))).comp
        ((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))) ≤
        κ0_K_c * a ^ Dc / Real.sqrt Ps :=
    ⟨hloc_b.2.1.1, hloc_b.2.1.2.trans_eq (by rw [hκ0Kc]; ring)⟩
  have hρΓ_hs : BasisTrace.IsHS (hermiteBasis ha)
        (((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Γ z)) ∧
      BasisTrace.hsNorm (hermiteBasis ha)
        (((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Γ z)) ≤
        Kr * Real.sqrt Ps :=
    ⟨hloc_b.2.2.1.1, hloc_b.2.2.1.2.trans (div_le_self (by positivity) ha34)⟩
  have hρK_hs : BasisTrace.IsHS (hermiteBasis ha)
        (((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp
          ((Γ z).comp (1 - (Pr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z)))) ∧
      BasisTrace.hsNorm (hermiteBasis ha)
        (((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp
          ((Γ z).comp (1 - (Pr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z)))) ≤
        Kr * Real.sqrt Ps :=
    ⟨hloc_b.2.2.2.1.1, hloc_b.2.2.2.1.2.trans (div_le_self (by positivity) ha34)⟩
  obtain ⟨hzR, hR_bd⟩ := fl_res_point Pr ha hν1 hν2 hν0 HΓ HΦ HR (hΩΓ b hb') (hΩΦ b hb')
    hSchur.1 hSchur.2 hAΦ hAΓ hAK hloc_b.1 hκK_hs hρΓ_hs hρK_hs
  have hR_ord : ‖R z‖ ≤ C_ord * a ^ D_ord := by
    refine hR_bd.trans ?_
    have hsq : 0 < Real.sqrt Ps := Real.sqrt_pos.mpr hPs0
    have e1 : Kn / a + (3 * (Kn / a) + 2 * (Kn / a)) +
        (Kc * a ^ Dc / Real.sqrt Ps + κ0_K_c * a ^ Dc / Real.sqrt Ps) *
          (Mw_c * a ^ 2 * (3 * (Kr * Real.sqrt Ps) + 2 * (Kr * Real.sqrt Ps))) =
        6 * Kn / a + (Kc + κ0_K_c) * (Mw_c * (5 * Kr)) * (a ^ Dc * a ^ 2) := by
      field_simp [hsq.ne', ha.ne']; ring
    rw [e1, hCorddef, hDorddef, Real.rpow_add ha, Real.rpow_two]
    have hAa : 1 ≤ a ^ Dc * a ^ 2 := by
      have : 1 ≤ a ^ Dc := Real.one_le_rpow ha1 hDc0
      nlinarith only [this, one_le_pow₀ (n := 2) ha1]
    have h6 : 6 * Kn / a ≤ 6 * Kn * (a ^ Dc * a ^ 2) :=
      (div_le_self (by positivity) ha1).trans (le_mul_of_one_le_right (by positivity) hAa)
    linarith only [h6]
  have hρΓ_P : ∀ f : Lp ℂ 2 (ouMeasure a),
      ‖((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (Γ z f)‖ ≤
        (Real.sqrt 2 * Kr) * Real.sqrt P * ‖f‖ := fun f => by
    have hb := ((((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Γ z)).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right ((BasisTrace.IsHS.norm_le (hermiteBasis ha) hρΓ_hs.1).trans hρΓ_hs.2) (norm_nonneg f))
    refine hb.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg f))
    have := hsq_Ps_P.2; rw [div_le_iff₀ (Real.sqrt_pos.mpr hP_pos)] at this
    calc Kr * Real.sqrt Ps ≤ Kr * (Real.sqrt 2 * Real.sqrt P) := mul_le_mul_of_nonneg_left this hKr0
      _ = (Real.sqrt 2 * Kr) * Real.sqrt P := by ring
  have hρK_P : ∀ f : Lp ℂ 2 (ouMeasure a),
      ‖((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
        (((Γ z).comp (1 - (Pr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z))) f)‖ ≤
        (Real.sqrt 2 * Kr) * Real.sqrt P * ‖f‖ := fun f => by
    have hb := ((((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp
        ((Γ z).comp (1 - (Pr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z)))).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right ((BasisTrace.IsHS.norm_le (hermiteBasis ha) hρK_hs.1).trans hρK_hs.2) (norm_nonneg f))
    refine hb.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg f))
    have := hsq_Ps_P.2; rw [div_le_iff₀ (Real.sqrt_pos.mpr hP_pos)] at this
    calc Kr * Real.sqrt Ps ≤ Kr * (Real.sqrt 2 * Real.sqrt P) := mul_le_mul_of_nonneg_left this hKr0
      _ = (Real.sqrt 2 * Kr) * Real.sqrt P := by ring
  -- Pointwise transfer via `prelow_amplitude_point`
  have hpt_all : ∀ x ∈ Icc (1 - 1 / (2 * a)) (1 + 1 / (2 * a)),
      (∀ h : Lp ℂ 2 (ouMeasure a),
        ‖ouRep ha (Φ z (((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h)) x‖ ≤
          C_amp * a ^ D_amp * ‖h‖ ∧
        ‖ouRep ha (((Γ z).comp (1 - (Pr.ME.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z)))
          (((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h)) x‖ ≤
          C_amp * a ^ D_amp * ‖h‖) ∧
      (∀ g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a),
        ‖ouRep ha (R z g).1 x‖ + ‖ouRep ha (R z g).2 x‖ ≤
          C_amp * a ^ D_amp * Real.sqrt P * ‖g‖) := by
    intro x hx
    have h12a : 1 / (2 * a) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [ha100]
    have hx0 : 0 ≤ x := by linarith only [hx.1, h12a]
    have hGx := exp_quarter_le_exp_sqrt_Pstar ha1 hx0 hx.2
    obtain ⟨hcols, hamp⟩ := prelow_amplitude_point Pr ha ha1 hν1 hν2 hν0 hμ0 hμ1 HΓ HΦ HR hδ0 hBz1
      hz8 hzδ hz_norm hz₀_le_a hz₀Γ hz₀Φ (hΩΓ b hb') (hΩΦ b hb') hzR hSchur.1 hP_pos hKn0
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      hAΦ (fun h => (hκ0_P h).1) (fun h => (hκ0_P h).2) hρΓ_P hρK_P hSchur.2 hx0 hGx
      (fun h => (hz0_bd_Pr x hx h).1) (fun h => (hz0_bd_Pr x hx h).2)
    obtain ⟨hC1, hC2, hC3⟩ := prelow_amp_arith ha ha1 hBz1 hCs0 hC0_nn hKc0 hκ0_K_c0 hKr0
      hMw_c0 hCamp0 hDamp0 hDcol_ge_D0 hDcol_ge_Dc1 hCcolc hCamp_ge_col hCamp_ge_rhs hDampdef
    constructor
    · intro h
      obtain ⟨hc1, hc2⟩ := hcols h
      exact ⟨hc1.trans (mul_le_mul_of_nonneg_right hC1 (norm_nonneg h)),
        hc2.trans (mul_le_mul_of_nonneg_right hC2 (norm_nonneg h))⟩
    · intro g
      exact (hamp g).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC3 (Real.sqrt_nonneg P)) (norm_nonneg g))
  exact ⟨hzR, hR_ord, fun x hx h => (hpt_all x hx).1 h, fun x hx g => (hpt_all x hx).2 g⟩

end FamilyAmplitude

end ThermoBlowup.BurnRows
