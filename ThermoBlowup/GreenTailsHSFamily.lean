/-
Copyright (c) 2026. All rights reserved.

# Corollary `greenV4:tails` for the constructed family

For the assembled reference profile at a matching zero (`P` the maximum-defined scale
`e^{max w} = νP²/2`, `η = c₀ + P(x - 1)`, `D_P = (c₀ - P, ∞)`, `r = ν⁻¹Ef = P²q_βf_β`,
`w_β = √(q_βf_β)`), the conjugate `Š = U(√r𝒦_z√r)U⁻¹` by the exact unitary `U` of
`HSTransport.lean` has the kernel `Pw_β(η)K̂_z(x, y)w_β(η')`, the tail bound
`‖Š - 1_JŠ1_J‖_HS ≤ CP(R^{-1/2} + P²R^{-3/2})(M_allM_tail)^{1/2}` for every measurable `J`
(`C = 11√2`), and `‖Š - 1_JŠ1_J‖_HS ≤ 44P^{-N}` for the logarithmic cut
`J = D_P ∩ [-K_N log P, K_N log P]` (`greenV4_tails_family_hs`).
-/
import ThermoBlowup.GreenTailsHS
import ThermoBlowup.AssemblyHot

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real ComplexConjugate ENNReal InnerProductSpace

namespace ThermoBlowup

/-- The scalar bracket `𝒦_z = Γ_z(I - EΦ_z)` on the region `greenV4:region`. -/
noncomputable def bracketW {a : ℝ} (ha : 0 < a) {z : ℂ} (hw : WideZ a z) (E : ℝ → ℝ)
    (hE : Measurable E) {KE : ℝ} (hKE0 : 0 ≤ KE) (hKE : ∀ x, |E x| ≤ KE)
    (Φ : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) :
    Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a) :=
  freeResolventW ha hw - (freeResolventW ha hw).comp ((mulOp E hE hKE0 hKE).comp Φ)

variable {K K' : ℝ → ℝ → ℝ}

/-- The weight `√r`, `r = ν⁻¹e^wf` (`r = LEf = P²q_βf_β`), evaluated at `max x 0`. -/
noncomputable def tailS (K K' : ℝ → ℝ → ℝ) (β ν : ℝ) (y : V5) (x : ℝ) : ℝ :=
  √(ν⁻¹ * asmR K K' β ν y (max x 0))

/-- The inner weight `w_β = √(q_βf_β)`. -/
noncomputable def tailW (K K' : ℝ → ℝ → ℝ) (β ν : ℝ) (y : V5) (P η : ℝ) : ℝ :=
  √(momQ K K' β ν y P η * momF K K' β ν y P η)

/-- The mass `∫_A q_βf_β dη`. -/
noncomputable def tailM (K K' : ℝ → ℝ → ℝ) (β ν : ℝ) (y : V5) (P : ℝ) (A : Set ℝ) : ℝ :=
  ∫ η in A, momQ K K' β ν y P η * momF K K' β ν y P η

namespace AsmFacts

variable {β ν : ℝ} {y : V5}

lemma tailS_sq (F : AsmFacts K K' β ν y) (x : ℝ) :
    tailS K K' β ν y x ^ 2 = ν⁻¹ * asmR K K' β ν y (max x 0) := by
  unfold tailS
  have hν0 : 0 < ν := by linarith [F.hν.1]
  rw [Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hν0.le) (F.R_nonneg (le_max_right _ _)))]

lemma continuous_R_max (F : AsmFacts K K' β ν y) :
    Continuous (fun x => asmR K K' β ν y (max x 0)) :=
  F.continuousOn_R.comp_continuous (continuous_id.max continuous_const)
    (fun x => le_max_right x 0)

lemma measurable_tailS (F : AsmFacts K K' β ν y) : Measurable (tailS K K' β ν y) := by
  unfold tailS
  exact (Real.continuous_sqrt.comp (continuous_const.mul F.continuous_R_max)).measurable

lemma tailS_bdd (F : AsmFacts K K' β ν y) (h3d : ∀ ξ ≥ 2, asmR K K' β ν y ξ ≤ 1) :
    ∃ Ks : ℝ, 0 ≤ Ks ∧ ∀ x, |tailS K K' β ν y x| ≤ Ks := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (F.continuousOn_R.mono Icc_subset_Ici_self)
  have hν0 : 0 < ν := by linarith [F.hν.1]
  refine ⟨√(ν⁻¹ * max C 1), Real.sqrt_nonneg _, fun x => ?_⟩
  unfold tailS
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hν0.le))
  by_cases h2 : max x 0 ≤ 2
  · have h := hC (max x 0) ⟨le_max_right _ _, h2⟩
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans (le_max_left _ _))
  · exact (h3d _ (le_of_lt (not_le.mp h2))).trans (le_max_right _ _)

lemma tailS_int (F : AsmFacts K K' β ν y) :
    IntegrableOn (fun x => tailS K K' β ν y x ^ 2) (Ioi 0) := by
  have h : IntegrableOn (fun x => ν⁻¹ * asmR K K' β ν y x) (Ioi 0) :=
    F.integrableOn_R_Ioi.const_mul ν⁻¹
  refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
  rw [F.tailS_sq, max_eq_left (le_of_lt (show (0 : ℝ) < x from hx))]

/-- `√r(x(η)) = Pw_β(η)` on `D_P`. -/
lemma tailS_eta (F : AsmFacts K K' β ν y) {P : ℝ} (hP : 0 < P) {η : ℝ} (hη : innerC0 - P < η) :
    tailS K K' β ν y (xIn P innerC0 η) = P * tailW K K' β ν y P η := by
  have hx : 0 < xIn P innerC0 η := (xIn_pos_iff hP).mpr hη
  have hν0 : 0 < ν := by linarith [F.hν.1]
  unfold tailS tailW
  rw [max_eq_left hx.le]
  have e : P * √(momQ K K' β ν y P η * momF K K' β ν y P η) =
      √(P ^ 2 * (momQ K K' β ν y P η * momF K K' β ν y P η)) := by
    rw [Real.sqrt_mul (sq_nonneg P), Real.sqrt_sq hP.le]
  rw [e]
  congr 1
  unfold momQ momF asmR xIn
  field_simp

/-- `∫_0^∞ r = P M_all`. -/
lemma tailS_mass_all (F : AsmFacts K K' β ν y) {P : ℝ} (hP : 0 < P) :
    ∫ x in Ioi 0, tailS K K' β ν y x ^ 2 = P * tailM K K' β ν y P (Ioi (innerC0 - P)) := by
  unfold tailM
  rw [mom_mass_eq hP, setIntegral_congr_fun (g := fun x => ν⁻¹ * asmR K K' β ν y x)
    measurableSet_Ioi (fun x hx => by rw [F.tailS_sq, max_eq_left (le_of_lt hx)]),
    integral_const_mul]
  have hν0 : 0 < ν := by linarith [F.hν.1]
  field_simp

/-- `∫_{(0, ∞) \ x(J)} r = P M_tail(J)` for every measurable `J`. -/
lemma tailS_mass_cut (F : AsmFacts K K' β ν y) {P : ℝ} (hP : 0 < P) (J : Set ℝ)
    (hJ : MeasurableSet J) :
    ∫ x in Ioi 0 \ etaIn P innerC0 ⁻¹' J, tailS K K' β ν y x ^ 2 =
      P * tailM K K' β ν y P (Ioi (innerC0 - P) \ J) := by
  unfold tailM
  have hsm : MeasurableSet (Ioi (0 : ℝ) \ etaIn P innerC0 ⁻¹' J) :=
    measurableSet_Ioi.diff (measurable_etaIn hJ)
  have h := integral_image_eq_integral_abs_deriv_smul (s := Ioi 0 \ etaIn P innerC0 ⁻¹' J)
    (f := etaIn P innerC0) (f' := fun _ => P) hsm
    (fun x _ => (hasDerivAt_etaIn x).hasDerivWithinAt) ((etaIn_injective hP).injOn)
    (fun η => momQ K K' β ν y P η * momF K K' β ν y P η)
  rw [Set.image_sdiff_preimage, etaIn_image hP] at h
  rw [h]
  have hqf : ∀ x, |P| • (momQ K K' β ν y P (etaIn P innerC0 x) *
      momF K K' β ν y P (etaIn P innerC0 x)) = P * (1 / (ν * P ^ 2) * asmR K K' β ν y x) := by
    intro x
    rw [abs_of_pos hP, smul_eq_mul]
    congr 1
    exact momQF_affine hP x
  simp_rw [hqf]
  rw [setIntegral_congr_fun (g := fun x => ν⁻¹ * asmR K K' β ν y x) hsm
    (fun x hx => by rw [F.tailS_sq, max_eq_left (le_of_lt hx.1)])]
  rw [integral_const_mul, integral_const_mul, integral_const_mul]
  have hν0 : 0 < ν := by linarith [F.hν.1]
  field_simp

/-- For the logarithmic cut `J = D_P ∩ [-L, L]`,
`M_tail = ∫_{c₀ - P}^{-L}q_βf_β + ∫_L^∞q_βf_β`. -/
lemma tailM_log (F : AsmFacts K K' β ν y) {P L : ℝ} (hP : 0 < P) (hL : 0 ≤ L)
    (hcut : innerC0 - P < -L) :
    tailM K K' β ν y P (Ioi (innerC0 - P) \ (Ioi (innerC0 - P) ∩ Icc (-L) L)) =
      (∫ η in (innerC0 - P)..(-L), momQ K K' β ν y P η * momF K K' β ν y P η) +
        ∫ η in Ioi L, momQ K K' β ν y P η * momF K K' β ν y P η := by
  have h1 := F.tailS_mass_cut hP (Ioi (innerC0 - P) ∩ Icc (-L) L)
    (measurableSet_Ioi.inter measurableSet_Icc)
  have e : ∀ x, etaIn P innerC0 x = innerC0 + P * (x - 1) := fun x => rfl
  have hset : Ioi (0 : ℝ) \ etaIn P innerC0 ⁻¹' (Ioi (innerC0 - P) ∩ Icc (-L) L) =
      Ioi 0 \ {x : ℝ | |innerC0 + P * (x - 1)| ≤ L} := by
    ext x
    simp only [Set.mem_sdiff, mem_Ioi, mem_preimage, mem_inter_iff, mem_Icc, Set.mem_ofPred_eq, abs_le, e]
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨hx, fun h' => h ⟨by nlinarith, h'.1, h'.2⟩⟩
    · rintro ⟨hx, h⟩
      exact ⟨hx, fun h' => h ⟨h'.2.1, h'.2.2⟩⟩
  rw [hset] at h1
  have h2 := F.tail_mass_cv hP hL hcut
  have hsm : MeasurableSet (Ioi (0 : ℝ) \ {x : ℝ | |innerC0 + P * (x - 1)| ≤ L}) := by
    refine measurableSet_Ioi.diff (measurableSet_le ?_ measurable_const)
    fun_prop
  have h3 : ∫ x in Ioi 0 \ {x : ℝ | |innerC0 + P * (x - 1)| ≤ L}, tailS K K' β ν y x ^ 2 =
      ∫ x in Ioi 0 \ {x : ℝ | |innerC0 + P * (x - 1)| ≤ L}, ν⁻¹ * asmR K K' β ν y x :=
    setIntegral_congr_fun hsm (fun x hx => by
      rw [F.tailS_sq, max_eq_left (le_of_lt (show (0 : ℝ) < x from hx.1))])
  have h4 := h1.symm.trans (h3.trans h2)
  exact mul_left_cancel₀ hP.ne' h4

end AsmFacts


lemma tails_arith1 {B bR P Ma MJ : ℝ} (hB0 : 0 ≤ B) (hBle : B ≤ 11 * bR) (hP : 0 < P)
    (hMa0 : 0 ≤ Ma) (hMJ0 : 0 ≤ MJ) (hbR0 : 0 ≤ bR) :
    √(2 * B ^ 2 * (P * Ma) * (P * MJ)) ≤ 11 * √2 * P * bR * √(Ma * MJ) := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hB2 : B ^ 2 ≤ (11 * bR) ^ 2 := pow_le_pow_left₀ hB0 hBle 2
  have hX : 0 ≤ P ^ 2 * (Ma * MJ) := by positivity
  have key := mul_le_mul_of_nonneg_right hB2 hX
  calc √(2 * B ^ 2 * (P * Ma) * (P * MJ))
      ≤ √((11 * √2 * P * bR) ^ 2 * (Ma * MJ)) := by
        apply Real.sqrt_le_sqrt
        have e1 : 2 * B ^ 2 * (P * Ma) * (P * MJ) = 2 * (B ^ 2 * (P ^ 2 * (Ma * MJ))) := by ring
        have e2 : (11 * √2 * P * bR) ^ 2 * (Ma * MJ) =
            2 * ((11 * bR) ^ 2 * (P ^ 2 * (Ma * MJ))) := by
          rw [mul_pow, mul_pow, mul_pow, h2]; ring
        rw [e1, e2]; linarith
    _ = 11 * √2 * P * bR * √(Ma * MJ) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

lemma tails_arith2 {B P Ma MJ N : ℝ} (hB0 : 0 ≤ B) (hB22 : B ≤ 22 * P ^ 2) (hP : 0 < P)
    (hMa0 : 0 ≤ Ma) (hMJ0 : 0 ≤ MJ) (hMa2 : Ma ≤ 2) (hMJle : MJ ≤ P ^ (-(2 * N + 6))) :
    √(2 * B ^ 2 * (P * Ma) * (P * MJ)) ≤ 44 * P ^ (-N) := by
  have hB2 : B ^ 2 ≤ (22 * P ^ 2) ^ 2 := pow_le_pow_left₀ hB0 hB22 2
  have hpow : P ^ 6 * P ^ (-(2 * N + 6)) = (P ^ (-N)) ^ 2 := by
    rw [sq, ← Real.rpow_add hP, ← Real.rpow_natCast, ← Real.rpow_add hP]
    congr 1; push_cast; ring
  have hin : B ^ 2 * (Ma * MJ) ≤ (22 * P ^ 2) ^ 2 * (2 * P ^ (-(2 * N + 6))) :=
    mul_le_mul hB2 (mul_le_mul hMa2 hMJle hMJ0 (by norm_num)) (mul_nonneg hMa0 hMJ0)
      (sq_nonneg _)
  have hP2' : 0 ≤ 2 * P ^ 2 := by positivity
  have hin2 := mul_le_mul_of_nonneg_left hin hP2'
  calc √(2 * B ^ 2 * (P * Ma) * (P * MJ))
      ≤ √((44 * P ^ (-N)) ^ 2) := by
        apply Real.sqrt_le_sqrt
        have e1 : 2 * B ^ 2 * (P * Ma) * (P * MJ) = 2 * P ^ 2 * (B ^ 2 * (Ma * MJ)) := by ring
        have e2 : 2 * P ^ 2 * ((22 * P ^ 2) ^ 2 * (2 * P ^ (-(2 * N + 6)))) =
            1936 * (P ^ 6 * P ^ (-(2 * N + 6))) := by ring
        rw [e1]
        rw [e2, hpow] at hin2
        nlinarith [hin2]
    _ = 44 * P ^ (-N) := Real.sqrt_sq (by positivity)

set_option maxHeartbeats 16000000 in
/-- **Corollary `greenV4:tails` for the constructed family.** For every `N > 0` there are a
logarithmic cut `K_N` and `β₀` such that for `β ≥ β₀`, every `ν ∈ [1/2, 1]` and every matching
zero `y` (with `a = y₄`, `P` the maximum-defined scale `e^{max w} = νP²/2`, `E = e^w`,
`r = ν⁻¹Ef = P²q_βf_β`, `√r(x(η)) = Pw_β(η)`), for every `μ ≤ a` and every `z` in
`greenV4:region` (`Re z ≥ -ca`, `¦z¦ ≥ (4c + 3)a`) the scalar fuel inverse `Φ_z` exists, and for
every such inverse the conjugate `Š = U(√r𝒦_z√r)U⁻¹` on `L²(D_P)` of the bracket
`𝒦_z = Γ_z(I - EΦ_z)` has the kernel `Pw_β(η)K̂_z(x, y)w_β(η')` (equation
`greenV4:inner-kernel`, column form) with `¦K̂_z¦ ≤ 11(R^{-1/2} + P²R^{-3/2})`; for every measurable
`J` and every Hilbert basis of `L²(D_P)`,
`‖Š - 1_JŠ1_J‖_HS ≤ 11√2·P(R^{-1/2} + P²R^{-3/2})(M_allM_tail)^{1/2}` (equation
`greenV4:tail-HS`); and for the cut `J = D_P ∩ [-K_N log P, K_N log P]`,
`M_tail = ∫_{c₀ - P}^{-K_N log P} + ∫_{K_N log P}^∞`, `M_all ≤ 2`, `M_tail ≤ P^{-(2N + 6)}` and
`‖Š - 1_JŠ1_J‖_HS ≤ 44P^{-N}`. -/
theorem greenV4_tails_family_hs (hF : ColdFamily K K') {N : ℝ} (hN : 0 < N) :
    ∃ KN : ℝ, 0 < KN ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν (hν : ν ∈ Icc (1 / 2 : ℝ) 1),
      ∀ y ∈ (matchData K K' β ν).box, (matchData K K' β ν).Gt y = 0 →
      ∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm) ∧
      ∃ (ha : 0 < y.2.2.2.1) (hP : 0 < asmP K K' β ν y ξm)
        (hEm : Measurable (profE K K' β ν y))
        (hEK : ∀ x, profE K K' β ν y x ≤ Real.exp (asmW K K' β ν y ξm))
        (hKE0 : 0 ≤ Real.exp (asmW K K' β ν y ξm))
        (hKE : ∀ x, |profE K K' β ν y x| ≤ Real.exp (asmW K K' β ν y ξm))
        (hs : Measurable (tailS K K' β ν y)) (Ks : ℝ) (hKs0 : 0 ≤ Ks)
        (hKs : ∀ x, |tailS K K' β ν y x| ≤ Ks),
        1 ≤ asmP K K' β ν y ξm ∧
        Real.exp (asmW K K' β ν y ξm) = ν * asmP K K' β ν y ξm ^ 2 / 2 ∧
        (∀ x, 0 < x → tailS K K' β ν y x ^ 2 =
          ν⁻¹ * profE K K' β ν y x * asmF K K' β ν y x) ∧
        (∀ η, innerC0 - asmP K K' β ν y ξm < η →
          tailS K K' β ν y (xIn (asmP K K' β ν y ξm) innerC0 η) =
            asmP K K' β ν y ξm * tailW K K' β ν y (asmP K K' β ν y ξm) η) ∧
        ∀ μ : ℝ, μ ≤ y.2.2.2.1 → ∀ {c : ℝ} (hc : 0 ≤ c) {z : ℂ}
          (hzre : -(c * y.2.2.2.1) ≤ z.re) (hzR : (4 * c + 3) * y.2.2.2.1 ≤ ‖z‖),
          (∃ Φ : Lp ℂ 2 (ouMeasure y.2.2.2.1) →L[ℂ] Lp ℂ 2 (ouMeasure y.2.2.2.1),
            ∃ hm : ∀ g, Φ g ∈ ouDomain ha, ∀ g, z • Φ g - commonOp ha hν.1 hν.2
              (fun x => μ - profE K K' β ν y x) (measurable_const.sub hEm)
              (fuel_K_nonneg (profE_nonneg K K' β ν y) hEK)
              (fuel_V_bound (profE_nonneg K K' β ν y) hEK) ⟨Φ g, hm g⟩ = g) ∧
          ∀ (Φ : Lp ℂ 2 (ouMeasure y.2.2.2.1) →L[ℂ] Lp ℂ 2 (ouMeasure y.2.2.2.1))
            (hm : ∀ g, Φ g ∈ ouDomain ha)
            (_hΦ : ∀ g, z • Φ g - commonOp ha hν.1 hν.2
              (fun x => μ - profE K K' β ν y x) (measurable_const.sub hEm)
              (fuel_K_nonneg (profE_nonneg K K' β ν y) hEK)
              (fuel_V_bound (profE_nonneg K K' β ν y) hEK) ⟨Φ g, hm g⟩ = g),
          ∃ JK : ℝ → Lp ℂ 2 (ouMeasure y.2.2.2.1),
            (∀ t, 0 ≤ t → JK t ∈ formDomain ha ∧ ∀ g, conjRep ha (ContinuousLinearMap.adjoint
              (bracketW ha ⟨c, hc, hzre, hzR⟩ (profE K K' β ν y) hEm hKE0 hKE Φ) g) t =
                inner ℂ (JK t) g) ∧
            (∀ x t, 0 ≤ x → 0 ≤ t → ‖conjRep ha (JK t) x‖ ≤
              11 * (1 / √‖z‖ + asmP K K' β ν y ξm ^ 2 / (‖z‖ * √‖z‖))) ∧
            (∀ g : Lp ℂ 2 (volume.restrict (Ioi (innerC0 - asmP K K' β ν y ξm))),
              ∀ᵐ η' ∂(volume.restrict (Ioi (innerC0 - asmP K K' β ν y ξm))),
              (ContinuousLinearMap.adjoint (conjOp (affU (a := y.2.2.2.1) (c₀ := innerC0) hP)
                (sandOp (tailS K K' β ν y) hs hKs0 hKs
                  (bracketW ha ⟨c, hc, hzre, hzR⟩ (profE K K' β ν y) hEm hKE0 hKE Φ))) g :
                    ℝ → ℂ) η' =
                ∫ η in Ioi (innerC0 - asmP K K' β ν y ξm),
                  conj (((asmP K K' β ν y ξm * tailW K K' β ν y (asmP K K' β ν y ξm) η *
                    tailW K K' β ν y (asmP K K' β ν y ξm) η' : ℝ) : ℂ) *
                    conjRep ha (JK (xIn (asmP K K' β ν y ξm) innerC0 η'))
                      (xIn (asmP K K' β ν y ξm) innerC0 η)) * (g : ℝ → ℂ) η) ∧
            ∀ (J : Set ℝ) (hJ : MeasurableSet J) {ι : Type*}
              (b : HilbertBasis ι ℂ
                (Lp ℂ 2 (volume.restrict (Ioi (innerC0 - asmP K K' β ν y ξm))))),
              BasisTrace.IsHS b (cutOp J hJ (conjOp (affU (a := y.2.2.2.1) (c₀ := innerC0) hP)
                (sandOp (tailS K K' β ν y) hs hKs0 hKs
                  (bracketW ha ⟨c, hc, hzre, hzR⟩ (profE K K' β ν y) hEm hKE0 hKE Φ)))) ∧
              BasisTrace.hsNorm b (cutOp J hJ (conjOp (affU (a := y.2.2.2.1) (c₀ := innerC0) hP)
                (sandOp (tailS K K' β ν y) hs hKs0 hKs
                  (bracketW ha ⟨c, hc, hzre, hzR⟩ (profE K K' β ν y) hEm hKE0 hKE Φ)))) ≤
                11 * √2 * asmP K K' β ν y ξm *
                  (1 / √‖z‖ + asmP K K' β ν y ξm ^ 2 / (‖z‖ * √‖z‖)) *
                  √(tailM K K' β ν y (asmP K K' β ν y ξm) (Ioi (innerC0 - asmP K K' β ν y ξm)) *
                    tailM K K' β ν y (asmP K K' β ν y ξm)
                      (Ioi (innerC0 - asmP K K' β ν y ξm) \ J)) ∧
              (J = Ioi (innerC0 - asmP K K' β ν y ξm) ∩
                  Icc (-(KN * Real.log (asmP K K' β ν y ξm))) (KN * Real.log (asmP K K' β ν y ξm)) →
                tailM K K' β ν y (asmP K K' β ν y ξm) (Ioi (innerC0 - asmP K K' β ν y ξm) \ J) =
                  (∫ η in (innerC0 - asmP K K' β ν y ξm)..(-(KN * Real.log (asmP K K' β ν y ξm))),
                    momQ K K' β ν y (asmP K K' β ν y ξm) η * momF K K' β ν y (asmP K K' β ν y ξm) η) +
                  (∫ η in Ioi (KN * Real.log (asmP K K' β ν y ξm)),
                    momQ K K' β ν y (asmP K K' β ν y ξm) η * momF K K' β ν y (asmP K K' β ν y ξm) η) ∧
                tailM K K' β ν y (asmP K K' β ν y ξm) (Ioi (innerC0 - asmP K K' β ν y ξm)) ≤ 2 ∧
                tailM K K' β ν y (asmP K K' β ν y ξm) (Ioi (innerC0 - asmP K K' β ν y ξm) \ J) ≤
                  asmP K K' β ν y ξm ^ (-(2 * N + 6)) ∧
                BasisTrace.hsNorm b (cutOp J hJ (conjOp (affU (a := y.2.2.2.1) (c₀ := innerC0) hP)
                  (sandOp (tailS K K' β ν y) hs hKs0 hKs
                    (bracketW ha ⟨c, hc, hzre, hzR⟩ (profE K K' β ν y) hEm hKE0 hKE Φ)))) ≤
                  44 * asmP K K' β ν y ξm ^ (-N)) := by
  obtain ⟨KN, hKN, β₁, hT⟩ := ext_tails hF (N := 2 * N + 6) (by linarith)
  obtain ⟨β₂, hA⟩ := asm_facts hF
  obtain ⟨β₃, hH⟩ := assembled_hot_hyp hF
  refine ⟨KN, hKN, max β₁ (max β₂ β₃), fun β hβ ν hν y hy hG => ?_⟩
  have hb1 : β₁ ≤ β := le_trans (le_max_left _ _) hβ
  have hb2 : β₂ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have hb3 : β₃ ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
  have F := hA β hb2 ν hν y hy hG
  obtain ⟨ξm, hξm, hmax, hcut, htail, hall, -⟩ := hT β hb1 ν hν y hy hG
  obtain ⟨ξ₂, hξ₂, hmax₂, ⟨-, hP99, -⟩, -, -, -, h3d⟩ := hH β hb3 ν hν y hy hG
  have hPeq : asmP K K' β ν y ξ₂ = asmP K K' β ν y ξm := asmP_eq_of_max hξ₂ hξm hmax₂ hmax
  have hν0 : 0 < ν := by linarith [hν.1]
  have ha5 : (50000 : ℝ) ≤ y.2.2.2.1 := F.ha
  have ha : 0 < y.2.2.2.1 := by linarith
  have hP : 0 < asmP K K' β ν y ξm := Real.sqrt_pos.mpr (by positivity)
  have hP1 : 1 ≤ asmP K K' β ν y ξm := by
    have := F.hPb
    rw [hPeq] at hP99
    linarith
  have hP2 : 0 ≤ asmP K K' β ν y ξ₂ := Real.sqrt_nonneg _
  -- the reaction coefficient
  have hEm : Measurable (profE K K' β ν y) := by
    have hwc : ∀ ξ, 0 ≤ ξ → ContinuousAt (asmW K K' β ν y) ξ := fun ξ hξ =>
      (F.ode ξ hξ).2.2.1.continuousAt
    have hEc : Continuous (profE K K' β ν y) := by
      refine continuous_iff_continuousAt.mpr fun x => ?_
      have h1 : ContinuousAt (fun x : ℝ => max x 0) x :=
        (continuous_id'.max continuous_const).continuousAt
      have h2 : ContinuousAt (asmW K K' β ν y) (max x 0) := hwc _ (le_max_right _ _)
      have h3 := h2.comp (f := fun t : ℝ => max t 0) h1
      simp only [Function.comp_def] at h3
      unfold profE
      exact h3.rexp
    exact hEc.measurable
  have hEK : ∀ x, profE K K' β ν y x ≤ Real.exp (asmW K K' β ν y ξm) := fun x =>
    Real.exp_le_exp.mpr (hmax _ (le_max_right _ _))
  have hKE0 : 0 ≤ Real.exp (asmW K K' β ν y ξm) := (Real.exp_pos _).le
  have hKE : ∀ x, |profE K K' β ν y x| ≤ Real.exp (asmW K K' β ν y ξm) := fun x => by
    rw [abs_of_nonneg (profE_nonneg K K' β ν y x)]; exact hEK x
  have h3d' : ∀ ξ ≥ 2, asmR K K' β ν y ξ ≤ 1 := by
    intro ξ hξ
    have h := h3d ξ hξ
    unfold asmR
    refine h.trans ?_
    rw [div_le_one (by linarith)]
    have : Real.exp (-(asmP K K' β ν y ξ₂ / 50)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  obtain ⟨Ks, hKs0, hKs⟩ := F.tailS_bdd h3d'
  have hs := F.measurable_tailS
  have hKEeq : Real.exp (asmW K K' β ν y ξm) = ν * asmP K K' β ν y ξm ^ 2 / 2 := by
    rw [← asmP_sq_half hν0]; ring
  refine ⟨ξm, hξm, hmax, ha, hP, hEm, hEK, hKE0, hKE, hs, Ks, hKs0, hKs, hP1, hKEeq, ?_, ?_, ?_⟩
  · intro x hx
    rw [F.tailS_sq, max_eq_left hx.le]
    unfold asmR profE
    rw [max_eq_left hx.le]
    ring
  · intro η hη
    exact F.tailS_eta hP hη
  intro μ hμa c hc z hzre hzR
  have hVμ : ∀ x, (fun x => μ - profE K K' β ν y x) x ≤ μ := fun x => by
    have := profE_nonneg K K' β ν y x
    show μ - profE K K' β ν y x ≤ μ
    linarith
  refine ⟨commonOp_green_inverse (ha := ha) (hν1 := hν.1) (hν2 := hν.2)
    (hV := measurable_const.sub hEm) (hK0 := fuel_K_nonneg (profE_nonneg K K' β ν y) hEK)
    (hK := fuel_V_bound (profE_nonneg K K' β ν y) hEK) hVμ hμa hc hzre hzR,
    fun Φ hm hΦ => ?_⟩
  obtain ⟨JK, hJK, hJKb, hker, hhs⟩ := greenV4_tails_eta (ha := ha) (hν1 := hν.1)
    (hν2 := hν.2) (hV := measurable_const.sub hEm)
    (hK0 := fuel_K_nonneg (profE_nonneg K K' β ν y) hEK)
    (hK := fuel_V_bound (profE_nonneg K K' β ν y) hEK) hVμ hμa hc hzre hzR Φ hm hΦ
    (profE K K' β ν y) hEm hKE0 hKE (tailS K K' β ν y) hs (fun x => Real.sqrt_nonneg _) hKs0
    hKs F.tailS_int (c₀ := innerC0) hP
  -- the scale of the region
  have hR1 : 1 ≤ ‖z‖ := by nlinarith
  have hR : 0 < ‖z‖ := by linarith
  have hsR : 0 < √‖z‖ := Real.sqrt_pos.mpr hR
  have hsR1 : 1 ≤ √‖z‖ := Real.one_le_sqrt.mpr hR1
  -- the kernel constant
  have hBle : 6 / √‖z‖ + 22 * Real.exp (asmW K K' β ν y ξm) / (‖z‖ * √‖z‖) ≤
      11 * (1 / √‖z‖ + asmP K K' β ν y ξm ^ 2 / (‖z‖ * √‖z‖)) := by
    have hKEle : 22 * Real.exp (asmW K K' β ν y ξm) ≤ 11 * asmP K K' β ν y ξm ^ 2 := by
      rw [hKEeq]
      have := sq_nonneg (asmP K K' β ν y ξm)
      nlinarith [hν.2]
    have e1 : 6 / √‖z‖ ≤ 11 / √‖z‖ := (div_le_div_iff_of_pos_right hsR).mpr (by norm_num)
    have e2 : 22 * Real.exp (asmW K K' β ν y ξm) / (‖z‖ * √‖z‖) ≤
        11 * asmP K K' β ν y ξm ^ 2 / (‖z‖ * √‖z‖) :=
      (div_le_div_iff_of_pos_right (by positivity)).mpr hKEle
    calc 6 / √‖z‖ + 22 * Real.exp (asmW K K' β ν y ξm) / (‖z‖ * √‖z‖)
        ≤ 11 / √‖z‖ + 11 * asmP K K' β ν y ξm ^ 2 / (‖z‖ * √‖z‖) := add_le_add e1 e2
      _ = 11 * (1 / √‖z‖ + asmP K K' β ν y ξm ^ 2 / (‖z‖ * √‖z‖)) := by ring
  have hB0 : 0 ≤ 6 / √‖z‖ + 22 * Real.exp (asmW K K' β ν y ξm) / (‖z‖ * √‖z‖) := by positivity
  have hβR : 1 / √‖z‖ + asmP K K' β ν y ξm ^ 2 / (‖z‖ * √‖z‖) ≤ 2 * asmP K K' β ν y ξm ^ 2 := by
    have e1 : 1 / √‖z‖ ≤ 1 := by rw [div_le_one hsR]; exact hsR1
    have e2 : asmP K K' β ν y ξm ^ 2 / (‖z‖ * √‖z‖) ≤ asmP K K' β ν y ξm ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : 1 ≤ ‖z‖ * √‖z‖ := by nlinarith
      nlinarith [sq_nonneg (asmP K K' β ν y ξm)]
    nlinarith
  refine ⟨JK, hJK, fun x t hx ht => (hJKb x t hx ht).trans hBle, fun g => ?_, ?_⟩
  · -- the kernel identity
    filter_upwards [hker g, ae_restrict_mem measurableSet_Ioi] with η' h1 h2
    refine h1.trans (setIntegral_congr_fun measurableSet_Ioi (fun η hη => ?_))
    rw [F.tailS_eta hP hη, F.tailS_eta hP h2]
    congr 3
    field_simp
  · intro J hJ ι b
    obtain ⟨hIs, hnorm⟩ := hhs J hJ b
    rw [F.tailS_mass_all hP, F.tailS_mass_cut hP J hJ] at hnorm
    -- nonnegativity of the masses
    have hMa0 : 0 ≤ tailM K K' β ν y (asmP K K' β ν y ξm) (Ioi (innerC0 - asmP K K' β ν y ξm)) := by
      have h := setIntegral_nonneg (μ := volume) measurableSet_Ioi
        (fun x (_ : x ∈ Ioi (0 : ℝ)) => sq_nonneg (tailS K K' β ν y x))
      rw [F.tailS_mass_all hP] at h
      exact (mul_nonneg_iff_of_pos_left hP).mp h
    have hMJ0 : 0 ≤ tailM K K' β ν y (asmP K K' β ν y ξm)
        (Ioi (innerC0 - asmP K K' β ν y ξm) \ J) := by
      have h := setIntegral_nonneg (μ := volume) (measurableSet_Ioi.diff (measurable_etaIn hJ))
        (fun x (_ : x ∈ Ioi (0 : ℝ) \ etaIn (asmP K K' β ν y ξm) innerC0 ⁻¹' J) =>
          sq_nonneg (tailS K K' β ν y x))
      rw [F.tailS_mass_cut hP J hJ] at h
      exact (mul_nonneg_iff_of_pos_left hP).mp h
    have hbR0 : 0 ≤ 1 / √‖z‖ + asmP K K' β ν y ξm ^ 2 / (‖z‖ * √‖z‖) := by positivity
    refine ⟨hIs, hnorm.trans (tails_arith1 hB0 hBle hP hMa0 hMJ0 hbR0), fun hJeq => ?_⟩
    have hL : 0 ≤ KN * Real.log (asmP K K' β ν y ξm) := mul_nonneg hKN.le (Real.log_nonneg hP1)
    have hMJeq : tailM K K' β ν y (asmP K K' β ν y ξm) (Ioi (innerC0 - asmP K K' β ν y ξm) \ J) =
        (∫ η in (innerC0 - asmP K K' β ν y ξm)..(-(KN * Real.log (asmP K K' β ν y ξm))),
          momQ K K' β ν y (asmP K K' β ν y ξm) η * momF K K' β ν y (asmP K K' β ν y ξm) η) +
        (∫ η in Ioi (KN * Real.log (asmP K K' β ν y ξm)),
          momQ K K' β ν y (asmP K K' β ν y ξm) η * momF K K' β ν y (asmP K K' β ν y ξm) η) := by
      rw [hJeq]
      exact F.tailM_log hP hL hcut
    have hMa2 : tailM K K' β ν y (asmP K K' β ν y ξm) (Ioi (innerC0 - asmP K K' β ν y ξm)) ≤ 2 := by
      unfold tailM; exact hall
    have hMJle : tailM K K' β ν y (asmP K K' β ν y ξm) (Ioi (innerC0 - asmP K K' β ν y ξm) \ J) ≤
        asmP K K' β ν y ξm ^ (-(2 * N + 6)) := by
      rw [hMJeq]; exact htail
    have hB22 : 6 / √‖z‖ + 22 * Real.exp (asmW K K' β ν y ξm) / (‖z‖ * √‖z‖) ≤
        22 * asmP K K' β ν y ξm ^ 2 := by linarith
    exact ⟨hMJeq, hMa2, hMJle,
      hnorm.trans (tails_arith2 hB0 hB22 hP hMa0 hMJ0 hMa2 hMJle)⟩

end ThermoBlowup
