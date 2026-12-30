/-
Copyright (c) 2026. All rights reserved.

# Proposition `centralprojv4:resolvent` for the constructed family

On the pocket circles of the constructed family (the weak circle `|z - z₀| = r|z₀|` and the
amplitude circle `|z| = 2aN₀/ℰ_a`) the Schur family satisfies `‖(I - S_z)⁻¹‖ ≤ M(a)` with
`M(a) = (3/2 + 4TM)²(a³/2 + 4M)` (`pocket_circle_inverse`, from the model inverse), and the
coupled resolvent obeys `‖(z - 𝓛)⁻¹‖ ≤ N(a)/|z|` with `N(a)` polynomial in `a`
(`pocketv4_resolvent_family`, `centralprojv4_family`); consequently the central Riesz projections
satisfy `‖Π_s‖ ≤ rN(a)/(1 - r)` and `‖Π_amp‖ ≤ N(a)` (equation `centralprojv4:projections`).
-/
import ThermoBlowup.CPResolventFamily
import ThermoBlowup.PocketCountData
import ThermoBlowup.GaussCloseFamily
import ThermoBlowup.CPPocketKummer
import ThermoBlowup.CentralCount
import ThermoBlowup.CentralProj

open MeasureTheory Set Filter Topology Complex Metric Real
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup

section CircleInverse

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- The explicit form of the model inverse bound with `ε = a⁻³`. -/
lemma circle_inverse_simplify {M N T c : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T) (hN : 0 ≤ N) (hc : 0 < c)
    (ha : 0 < a) (hsmall : 8 * M * (c * N + 1 / a ^ 3) ≤ 1)
    (hscal : 16 * M * (c * N + 1 / a ^ 3) ^ 2 + 1 / a ^ 3 ≤ c / 2) :
    (1 + (T + (c * N + 1 / a ^ 3)) * (4 * M)) ^ 2 * (1 / c + 4 * M) ≤
      (3 / 2 + 4 * T * M) ^ 2 * (a ^ 3 / 2 + 4 * M) := by
  have ha3 : 0 < a ^ 3 := by positivity
  have hg0 : 0 ≤ c * N + 1 / a ^ 3 := by positivity
  have h1 : (c * N + 1 / a ^ 3) * (4 * M) ≤ 1 / 2 := by nlinarith
  have hbase : 1 + (T + (c * N + 1 / a ^ 3)) * (4 * M) ≤ 3 / 2 + 4 * T * M := by nlinarith
  have hbase0 : 0 ≤ 1 + (T + (c * N + 1 / a ^ 3)) * (4 * M) := by positivity
  have hεc : 2 / a ^ 3 ≤ c := by
    have : 0 ≤ 16 * M * (c * N + 1 / a ^ 3) ^ 2 := by positivity
    have e : 2 / a ^ 3 = 2 * (1 / a ^ 3) := by ring
    rw [e]; linarith
  have hcinv : 1 / c ≤ a ^ 3 / 2 := by
    rw [div_le_div_iff₀ hc (by norm_num)]
    rw [div_le_iff₀ ha3] at hεc
    linarith
  have h2 : (1 + (T + (c * N + 1 / a ^ 3)) * (4 * M)) ^ 2 ≤ (3 / 2 + 4 * T * M) ^ 2 :=
    pow_le_pow_left₀ hbase0 hbase 2
  exact mul_le_mul h2 (by linarith) (by positivity) (by positivity)

set_option maxHeartbeats 4000000 in
/-- **The inverse of the Schur family on a pocket circle**: on the circle of pocket data,
`I - S_z` is invertible with `‖(I - S_z)⁻¹‖ ≤ (3/2 + 4TM)²(a³/2 + 4M)` and the circle lies in
the coupled resolvent set. -/
theorem pocket_circle_inverse {ha : 0 < a} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {hν : 0 < ν}
    {P : CoupledProfile} {Γ Φ : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)}
    {U : Lp ℂ 2 (ouMeasure a) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ)} {z₀ : ℂ} {r : ℝ}
    {nΓ nΦ : ℕ} {w : ℂ} (C : PocketCircle ha hν1 hν2 hν P Γ Φ U z₀ r nΓ nΦ w)
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 P.Vm) (nonEig (commonLin ha hν1 hν2 P.Vm)) Φ) :
    ∀ z ∈ sphere z₀ r, IsUnit (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z)) ∧
      ‖Ring.inverse (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z))‖ ≤
        (3 / 2 + 4 * thrT * thrM) ^ 2 * (a ^ 3 / 2 + 4 * thrM) ∧
      z ∈ nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν)) := by
  -- the threshold data transported to `X`
  have he' : ⟪U.symm eL, U.symm eL⟫_ℂ = 1 := by
    rw [LinearIsometryEquiv.inner_map_map]; exact eL_inner_self
  have hS₀e' : conjU U thresholdOp (U.symm eL) = U.symm eL := by
    rw [conjU_apply, LinearIsometryEquiv.apply_symm_apply, thresholdOp_eL]
  have hS₀l' : ∀ y, ⟪U.symm eL, conjU U thresholdOp y⟫_ℂ = ⟪U.symm eL, y⟫_ℂ := by
    intro y
    rw [conjU_apply, LinearIsometryEquiv.inner_map_map, inner_eL_thresholdOp,
      ← LinearIsometryEquiv.inner_map_map U.symm, LinearIsometryEquiv.symm_apply_apply]
  have huv' : ⟪U.symm eL, U.symm uL⟫_ℂ * ⟪U.symm vL, U.symm eL⟫_ℂ = 3 / 2 := by
    rw [LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map]; exact eL_uL_vL
  have hB : (1 - projE (U.symm eL)) * (1 - conjU U thresholdOp) * (1 - projE (U.symm eL)) +
      projE (U.symm eL) = conjU U thresholdB0 := by
    rw [projE_symm, thresholdB0, conjU_add, conjU_mul, conjU_mul, conjU_sub, conjU_sub, conjU_one]
  obtain ⟨hBu, hBinv⟩ := conjU_isUnit U (A := thresholdB0) threshold_B0_isUnit
  have hB₀' : IsUnit ((1 - projE (U.symm eL)) * (1 - conjU U thresholdOp) *
      (1 - projE (U.symm eL)) + projE (U.symm eL)) := by
    rw [hB]; exact hBu
  have hM' : ‖Ring.inverse ((1 - projE (U.symm eL)) * (1 - conjU U thresholdOp) *
      (1 - projE (U.symm eL)) + projE (U.symm eL))‖ ≤ thrM := by
    rw [hB, hBinv]
    exact norm_conjU_le U _
  have hN' : ‖U.symm uL‖ * ‖U.symm vL‖ ≤ thrN := by
    rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]; rfl
  have hT' : ‖(1 : 𝓗 →L[ℂ] 𝓗) - conjU U thresholdOp‖ ≤ thrT := by
    rw [← conjU_one U, ← conjU_sub]
    exact norm_conjU_le U _
  intro z hz
  obtain ⟨hc0, hc1, hc2, -⟩ := C.hc z hz
  have hred' : ‖schurOp (P.Sr hν) P.ME (Γ z) (Φ z) - conjU U thresholdOp -
      cOut a ν P.μ z • (innerSL ℂ (U.symm vL)).smulRight (U.symm uL)‖ ≤ 1 / a ^ 3 := by
    refine le_trans (le_of_eq ?_) ((norm_conjU_le U _).trans (C.hred z hz))
    rw [conjU_sub, conjU_sub, conjU_smul, conjU_symm_conjU, rankOne_symm]
  obtain ⟨hunit, hbound⟩ := model_inverse_small he' hS₀e' hS₀l' huv' hB₀' hM' hN' hT' hred'
    hc0 hc1 hc2
  refine ⟨hunit, hbound.trans (circle_inverse_simplify thrM_nonneg thrT_nonneg thrN_nonneg
    (norm_pos_iff.mpr hc0) ha hc1 hc2), ?_⟩
  intro w hw
  by_contra hw0
  obtain ⟨g, hg0, hSg⟩ := (coupled_eigen_iff_schur ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν)
    (P.Sr hν) P.ME (P.hβ hν) (P.hγ hν) (P.hρ hν) z (Γ z) (Φ z) (HΓ.mem z (C.hΓS hz))
    (HΓ.right z (C.hΓS hz)) (HΓ.left z (C.hΓS hz)) (HΦ.mem z (C.hΦS hz)) (HΦ.right z (C.hΦS hz))
    (C.hΦS hz)).mp ⟨w, hw0, hw⟩
  apply hg0
  apply (ContinuousLinearMap.isUnit_iff_bijective.mp hunit).1
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, hSg, sub_self,
    map_zero]

end CircleInverse

section FamilyHelpers

/-- The Gaussian closeness in the scaled form: `√(∫(f/k - 1)²m) ≤ η` gives
`∫m(f - k)² ≤ (kη)²`. -/
lemma close_scaled {a k η : ℝ} (hk : 0 < k) {f : ℝ → ℝ}
    (hA : Real.sqrt (∫ x in Ioi 0, (f x / k - 1) ^ 2 * gw a x) ≤ η) :
    ∫ x in Ioi 0, ouW a x * (f x - k) ^ 2 ≤ (k * η) ^ 2 := by
  have hk' : k ≠ 0 := hk.ne'
  have hA0 : 0 ≤ ∫ x in Ioi 0, (f x / k - 1) ^ 2 * gw a x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gw_pos a x).le
  have e : ∫ x in Ioi 0, ouW a x * (f x - k) ^ 2 =
      k ^ 2 * ∫ x in Ioi 0, (f x / k - 1) ^ 2 * gw a x := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    have hg : gw a x = ouW a x := by rw [ouW_eq_exp]; rfl
    show ouW a x * (f x - k) ^ 2 = k ^ 2 * ((f x / k - 1) ^ 2 * gw a x)
    rw [hg]
    field_simp
  rw [e, mul_pow]
  have h1 : ∫ x in Ioi 0, (f x / k - 1) ^ 2 * gw a x ≤ η ^ 2 := by
    calc ∫ x in Ioi 0, (f x / k - 1) ^ 2 * gw a x
        = Real.sqrt (∫ x in Ioi 0, (f x / k - 1) ^ 2 * gw a x) ^ 2 := (Real.sq_sqrt hA0).symm
      _ ≤ η ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hA 2
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- The derivative closeness in the scaled form. -/
lemma close_scaled' {a k η : ℝ} (hk : 0 < k) {f : ℝ → ℝ}
    (hA : Real.sqrt (∫ x in Ioi 0, (f x / k) ^ 2 * gw a x) ≤ η) :
    ∫ x in Ioi 0, ouW a x * f x ^ 2 ≤ (k * η) ^ 2 := by
  have hk' : k ≠ 0 := hk.ne'
  have hA0 : 0 ≤ ∫ x in Ioi 0, (f x / k) ^ 2 * gw a x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gw_pos a x).le
  have e : ∫ x in Ioi 0, ouW a x * f x ^ 2 = k ^ 2 * ∫ x in Ioi 0, (f x / k) ^ 2 * gw a x := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    have hg : gw a x = ouW a x := by rw [ouW_eq_exp]; rfl
    show ouW a x * f x ^ 2 = k ^ 2 * ((f x / k) ^ 2 * gw a x)
    rw [hg]
    field_simp
  rw [e, mul_pow]
  have h1 : ∫ x in Ioi 0, (f x / k) ^ 2 * gw a x ≤ η ^ 2 := by
    calc ∫ x in Ioi 0, (f x / k) ^ 2 * gw a x
        = Real.sqrt (∫ x in Ioi 0, (f x / k) ^ 2 * gw a x) ^ 2 := (Real.sq_sqrt hA0).symm
      _ ≤ η ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hA 2
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- `η = C a⁸/√P_* ≤ C₀/2` once `(4C² + 1)a¹⁶ ≤ e^{a/2}`. -/
lemma eta_small {a Cg P : ℝ} (ha1 : 1 ≤ a) (hCg : 0 ≤ Cg)
    (hP : Real.sqrt a * Real.exp (a / 2) ≤ P)
    (hexp : (4 * Cg ^ 2 + 1) * a ^ 16 ≤ Real.exp (a / 2)) :
    Cg * a ^ 8 / Real.sqrt P ≤ hermC a 0 / 2 := by
  have ha0 : 0 < a := by linarith
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hP
  have hC₀ := hermC_pos ha0 0
  have hC2 : 1 / Real.sqrt a ≤ hermC a 0 ^ 2 := by
    rw [hermC_sq ha0 0]
    simp only [mul_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
    have hpi : 2 ≤ Real.sqrt (2 * π) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [Real.pi_gt_three]
    rw [div_le_div_iff₀ hsa (by positivity)]
    nlinarith
  have hsP : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP0
  rw [div_le_iff₀ hsP]
  have h1 : (Cg * a ^ 8) ^ 2 ≤ (hermC a 0 / 2 * Real.sqrt P) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hP0.le, div_pow]
    have h2 : Real.sqrt a * ((4 * Cg ^ 2 + 1) * a ^ 16) ≤ P :=
      le_trans (mul_le_mul_of_nonneg_left hexp hsa.le) hP
    have h3 : (1 / Real.sqrt a) * (Real.sqrt a * ((4 * Cg ^ 2 + 1) * a ^ 16)) ≤
        hermC a 0 ^ 2 * P := mul_le_mul hC2 h2 (by positivity) (by positivity)
    have h4 : (1 / Real.sqrt a) * (Real.sqrt a * ((4 * Cg ^ 2 + 1) * a ^ 16)) =
        (4 * Cg ^ 2 + 1) * a ^ 16 := by field_simp
    rw [h4] at h3
    have h5 : 0 ≤ a ^ 16 := by positivity
    nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h1

/-- `η²P ≤ 2C²a¹⁶` for `P ≤ 2P_*`. -/
lemma eta_P {a Cg P Ps : ℝ} (hP0 : 0 < P) (hPs : Ps ≤ 2 * P) :
    (Cg * a ^ 8 / Real.sqrt P) ^ 2 * Ps ≤ 2 * Cg ^ 2 * a ^ 16 := by
  rw [div_pow, Real.sq_sqrt hP0.le, mul_pow, div_mul_eq_mul_div, div_le_iff₀ hP0]
  have h : 0 ≤ Cg ^ 2 * (a ^ 8) ^ 2 := by positivity
  have e : 2 * Cg ^ 2 * a ^ 16 * P = Cg ^ 2 * (a ^ 8) ^ 2 * (2 * P) := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left hPs h

variable {K K' : ℝ → ℝ → ℝ}

/-- The exact reaction mass of the constructed profile in the coupled multiplier form:
`∫_0^∞ r m = 2aC₀²`. -/
lemma family_mass_Sr {β ν : ℝ} (Pr : CoupledProfile) (hν0 : 0 < ν)
    (ha : 0 < (mZero K K' β ν).2.2.2.1)
    (hPF : ∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
      asmF K K' β ν (mZero K K' β ν) (max x 0))
    (hI : IntegrableOn (fun x => profR K K' ν β x * gw (famA K K' ν β) x) (Ioi 0))
    (hmass : ∫ x in Ioi 0, profR K K' ν β x * gw (famA K K' ν β) x =
      2 * famA K K' ν β * ∫ x in Ioi 0, gw (famA K K' ν β) x) :
    IntegrableOn (fun x => (Pr.Sr hν0).f x ^ 2 * ouW (mZero K K' β ν).2.2.2.1 x) (Ioi 0) ∧
      ∫ x in Ioi 0, (Pr.Sr hν0).f x ^ 2 * ouW (mZero K K' β ν).2.2.2.1 x =
        2 * (mZero K K' β ν).2.2.2.1 * hermC (mZero K K' β ν).2.2.2.1 0 ^ 2 := by
  have hpt : EqOn (fun x => profR K K' ν β x * gw (famA K K' ν β) x)
      (fun x => (Pr.Sr hν0).f x ^ 2 * ouW (mZero K K' β ν).2.2.2.1 x) (Ioi 0) := by
    intro x hx
    have hx0 : 0 < x := hx
    have hSf : (Pr.Sr hν0).f x ^ 2 = ν⁻¹ * Pr.F x :=
      Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 x))
    show profR K K' ν β x * gw (famA K K' ν β) x =
      (Pr.Sr hν0).f x ^ 2 * ouW (mZero K K' β ν).2.2.2.1 x
    rw [hSf, hPF x]
    unfold profE profR gw famA
    rw [max_eq_left hx0.le, ouW_eq_exp]
    ring
  refine ⟨hI.congr_fun hpt measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hpt, hmass]
  have hg : ∫ x in Ioi 0, gw (famA K K' ν β) x =
      hermC (mZero K K' β ν).2.2.2.1 0 ^ 2 := by
    rw [hermC_zero_sq ha]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    show gw (mZero K K' β ν).2.2.2.1 x = ouW (mZero K K' β ν).2.2.2.1 x
    rw [ouW_eq_exp]; rfl
  rw [hg]
  rfl

end FamilyHelpers

section PolyBound

/-- `log P ≤ a` for `P ≤ 8√a e^{a/2}`, `a ≥ 400`. -/
lemma log_Ps_le {a Ps : ℝ} (ha : 400 ≤ a) (hPs0 : 0 < Ps)
    (hP : Ps ≤ 8 * Real.sqrt a * Real.exp (a / 2)) : Real.log Ps ≤ a := by
  have ha0 : 0 < a := by linarith
  have hs20 : 20 ≤ Real.sqrt a := by
    have := Real.sqrt_le_sqrt (show (20 : ℝ) ^ 2 ≤ a by norm_num; linarith)
    rwa [Real.sqrt_sq (by norm_num)] at this
  have hsq : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha0.le
  have h8 : 8 * Real.sqrt a ≤ Real.exp (a / 2) := by
    have h := Real.add_one_le_exp (a / 2)
    nlinarith [Real.sqrt_nonneg a]
  have h1 : Ps ≤ Real.exp a := by
    calc Ps ≤ 8 * Real.sqrt a * Real.exp (a / 2) := hP
      _ ≤ Real.exp (a / 2) * Real.exp (a / 2) :=
          mul_le_mul_of_nonneg_right h8 (Real.exp_pos _).le
      _ = Real.exp a := by rw [← Real.exp_add]; congr 1; ring
  calc Real.log Ps ≤ Real.log (Real.exp a) := Real.log_le_log hPs0 h1
    _ = a := Real.log_exp a

/-- `cpNres` is monotone in the column, moment, shift, row, residue and inverse constants. -/
lemma cpNres_mono {a C₁ ρ₁ δ₁ κ₁ m₂ μ₁ R₂ τ₁ M₁ κ₁' m₂' μ₁' R₂' τ₁' M₁' : ℝ}
    (ha : 0 ≤ a) (hC₁ : 0 ≤ C₁) (hδ₁ : 0 ≤ δ₁)
    (hκ0 : 0 ≤ κ₁) (hκ : κ₁ ≤ κ₁') (hm0 : 0 ≤ m₂) (hm : m₂ ≤ m₂') (hμ0 : 0 ≤ μ₁) (hμ : μ₁ ≤ μ₁')
    (hR0 : 0 ≤ R₂) (hR : R₂ ≤ R₂') (hτ0 : 0 ≤ τ₁) (hτ : τ₁ ≤ τ₁') (hM0 : 0 ≤ M₁)
    (hM : M₁ ≤ M₁') :
    cpNres a C₁ ρ₁ δ₁ κ₁ m₂ μ₁ R₂ τ₁ M₁ ≤ cpNres a C₁ ρ₁ δ₁ κ₁' m₂' μ₁' R₂' τ₁' M₁' := by
  have hκ0' := hκ0.trans hκ
  have hm0' := hm0.trans hm
  have hμ0' := hμ0.trans hμ
  have hR0' := hR0.trans hR
  have hτ0' := hτ0.trans hτ
  have hM0' := hM0.trans hM
  unfold cpNres
  gcongr

set_option maxHeartbeats 1000000 in
/-- **The polynomial bound** `N ≤ K(a + 1)¹⁸`. -/
lemma cpNres_poly {a C₁ κ₁ m₂ μ₁ R₂ τ₁ M₁ cκ cm cR cτ cM : ℝ} (ha1 : 1 ≤ a) (hC₁ : 0 ≤ C₁)
    (hκ0 : 0 ≤ κ₁) (hκ : κ₁ ≤ cκ * (a + 1)) (hm0 : 0 ≤ m₂) (hm : m₂ ≤ cm * (a + 1) ^ 5)
    (hμ0 : 0 ≤ μ₁) (hμ : μ₁ ≤ 28 * cκ * (a + 1)) (hR0 : 0 ≤ R₂) (hR : R₂ ≤ cR * (a + 1) ^ 6)
    (hτ0 : 0 ≤ τ₁) (hτ : τ₁ ≤ cτ * (a + 1) ^ 10) (hM0 : 0 ≤ M₁) (hM : M₁ ≤ cM * (a + 1) ^ 3) :
    cpNres a C₁ (1 + C₁) (40 * C₁) κ₁ m₂ μ₁ R₂ τ₁ M₁ ≤
      ((63 + 146 * C₁) + (33 * cκ + cm) * (cM * (3 * Real.sqrt (72 * cR + 4) +
        2 * (74 * (1 + C₁) * Real.sqrt cR + cτ + 24 * (1 + C₁) + 40 * C₁)))) * (a + 1) ^ 18 := by
  have ha0 : 0 < a := by linarith
  have hs1 : 1 ≤ a + 1 := by linarith
  have hspos : 0 < a + 1 := by linarith
  have hp : ∀ k m : ℕ, k ≤ m → (a + 1) ^ k ≤ (a + 1) ^ m := fun k m h => pow_le_pow_right₀ hs1 h
  have hpk : ∀ k : ℕ, 0 < (a + 1) ^ k := fun k => pow_pos hspos k
  have hcκ : 0 ≤ cκ := (mul_nonneg_iff_of_pos_right hspos).mp (hκ0.trans hκ)
  have hcm : 0 ≤ cm := (mul_nonneg_iff_of_pos_right (hpk 5)).mp (hm0.trans hm)
  have hcR : 0 ≤ cR := (mul_nonneg_iff_of_pos_right (hpk 6)).mp (hR0.trans hR)
  have hcτ : 0 ≤ cτ := (mul_nonneg_iff_of_pos_right (hpk 10)).mp (hτ0.trans hτ)
  have hcM : 0 ≤ cM := (mul_nonneg_iff_of_pos_right (hpk 3)).mp (hM0.trans hM)
  -- square roots
  have hsq6 : Real.sqrt ((a + 1) ^ 6) = (a + 1) ^ 3 := by
    rw [show (a + 1) ^ 6 = ((a + 1) ^ 3) ^ 2 by ring, Real.sqrt_sq (hpk 3).le]
  have hA : Real.sqrt (72 * R₂ + 4 * a) ≤ Real.sqrt (72 * cR + 4) * (a + 1) ^ 3 := by
    have h1 : 72 * R₂ + 4 * a ≤ (72 * cR + 4) * (a + 1) ^ 6 := by
      have h2 : a ≤ (a + 1) ^ 6 := le_trans (by linarith) (le_trans (le_of_eq (pow_one _).symm)
        (hp 1 6 (by norm_num)))
      nlinarith
    calc Real.sqrt (72 * R₂ + 4 * a) ≤ Real.sqrt ((72 * cR + 4) * (a + 1) ^ 6) :=
          Real.sqrt_le_sqrt h1
      _ = Real.sqrt (72 * cR + 4) * (a + 1) ^ 3 := by
          rw [Real.sqrt_mul (by positivity), hsq6]
  have hRs : Real.sqrt R₂ ≤ Real.sqrt cR * (a + 1) ^ 3 := by
    calc Real.sqrt R₂ ≤ Real.sqrt (cR * (a + 1) ^ 6) := Real.sqrt_le_sqrt hR
      _ = Real.sqrt cR * (a + 1) ^ 3 := by rw [Real.sqrt_mul hcR, hsq6]
  have h2a : Real.sqrt (2 * a) ≤ a + 1 := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  -- the row factor
  have h3 : (a + 1) ^ 3 ≤ (a + 1) ^ 10 := hp 3 10 (by norm_num)
  have h1' : a + 1 ≤ (a + 1) ^ 10 := le_trans (le_of_eq (pow_one _).symm) (hp 1 10 (by norm_num))
  have hinner : 74 * (1 + C₁) * Real.sqrt R₂ + τ₁ + 24 * Real.sqrt (2 * a) * (1 + C₁) +
      Real.sqrt (2 * a) * (40 * C₁) ≤
      (74 * (1 + C₁) * Real.sqrt cR + cτ + 24 * (1 + C₁) + 40 * C₁) * (a + 1) ^ 10 := by
    have e1 : 74 * (1 + C₁) * Real.sqrt R₂ ≤ 74 * (1 + C₁) * Real.sqrt cR * (a + 1) ^ 10 := by
      calc 74 * (1 + C₁) * Real.sqrt R₂ ≤ 74 * (1 + C₁) * (Real.sqrt cR * (a + 1) ^ 3) :=
            mul_le_mul_of_nonneg_left hRs (by positivity)
        _ ≤ 74 * (1 + C₁) * (Real.sqrt cR * (a + 1) ^ 10) := by gcongr
        _ = 74 * (1 + C₁) * Real.sqrt cR * (a + 1) ^ 10 := by ring
    have e2 : 24 * Real.sqrt (2 * a) * (1 + C₁) ≤ 24 * (1 + C₁) * (a + 1) ^ 10 := by
      have : Real.sqrt (2 * a) ≤ (a + 1) ^ 10 := h2a.trans h1'
      nlinarith
    have e3 : Real.sqrt (2 * a) * (40 * C₁) ≤ 40 * C₁ * (a + 1) ^ 10 := by
      have : Real.sqrt (2 * a) ≤ (a + 1) ^ 10 := h2a.trans h1'
      nlinarith
    linarith
  have hrow : 3 * Real.sqrt (72 * R₂ + 4 * a) +
      2 * (74 * (1 + C₁) * Real.sqrt R₂ + τ₁ + 24 * Real.sqrt (2 * a) * (1 + C₁) +
        Real.sqrt (2 * a) * (40 * C₁)) ≤
      (3 * Real.sqrt (72 * cR + 4) +
        2 * (74 * (1 + C₁) * Real.sqrt cR + cτ + 24 * (1 + C₁) + 40 * C₁)) * (a + 1) ^ 10 := by
    have e1 : 3 * Real.sqrt (72 * R₂ + 4 * a) ≤ 3 * Real.sqrt (72 * cR + 4) * (a + 1) ^ 10 := by
      calc 3 * Real.sqrt (72 * R₂ + 4 * a) ≤ 3 * (Real.sqrt (72 * cR + 4) * (a + 1) ^ 3) := by
            linarith
        _ ≤ 3 * (Real.sqrt (72 * cR + 4) * (a + 1) ^ 10) := by gcongr
        _ = 3 * Real.sqrt (72 * cR + 4) * (a + 1) ^ 10 := by ring
    linarith
  have hrow0 : 0 ≤ 3 * Real.sqrt (72 * R₂ + 4 * a) +
      2 * (74 * (1 + C₁) * Real.sqrt R₂ + τ₁ + 24 * Real.sqrt (2 * a) * (1 + C₁) +
        Real.sqrt (2 * a) * (40 * C₁)) := by positivity
  have hB : 5 * κ₁ + m₂ + μ₁ ≤ (33 * cκ + cm) * (a + 1) ^ 5 := by
    have h5 : a + 1 ≤ (a + 1) ^ 5 := le_trans (le_of_eq (pow_one _).symm) (hp 1 5 (by norm_num))
    have h6 : cκ * (a + 1) ≤ cκ * (a + 1) ^ 5 := mul_le_mul_of_nonneg_left h5 hcκ
    linarith
  have hprod : (5 * κ₁ + m₂ + μ₁) * (M₁ * (3 * Real.sqrt (72 * R₂ + 4 * a) +
      2 * (74 * (1 + C₁) * Real.sqrt R₂ + τ₁ + 24 * Real.sqrt (2 * a) * (1 + C₁) +
        Real.sqrt (2 * a) * (40 * C₁)))) ≤
      (33 * cκ + cm) * (cM * (3 * Real.sqrt (72 * cR + 4) +
        2 * (74 * (1 + C₁) * Real.sqrt cR + cτ + 24 * (1 + C₁) + 40 * C₁))) * (a + 1) ^ 18 := by
    have hM' : M₁ * (3 * Real.sqrt (72 * R₂ + 4 * a) +
        2 * (74 * (1 + C₁) * Real.sqrt R₂ + τ₁ + 24 * Real.sqrt (2 * a) * (1 + C₁) +
          Real.sqrt (2 * a) * (40 * C₁))) ≤
        cM * (a + 1) ^ 3 * ((3 * Real.sqrt (72 * cR + 4) +
          2 * (74 * (1 + C₁) * Real.sqrt cR + cτ + 24 * (1 + C₁) + 40 * C₁)) * (a + 1) ^ 10) :=
      mul_le_mul hM hrow hrow0 (by positivity)
    calc (5 * κ₁ + m₂ + μ₁) * (M₁ * (3 * Real.sqrt (72 * R₂ + 4 * a) +
          2 * (74 * (1 + C₁) * Real.sqrt R₂ + τ₁ + 24 * Real.sqrt (2 * a) * (1 + C₁) +
            Real.sqrt (2 * a) * (40 * C₁))))
        ≤ (33 * cκ + cm) * (a + 1) ^ 5 * (cM * (a + 1) ^ 3 * ((3 * Real.sqrt (72 * cR + 4) +
          2 * (74 * (1 + C₁) * Real.sqrt cR + cτ + 24 * (1 + C₁) + 40 * C₁)) * (a + 1) ^ 10)) :=
          mul_le_mul hB hM' (by positivity) (by positivity)
      _ = (33 * cκ + cm) * (cM * (3 * Real.sqrt (72 * cR + 4) +
          2 * (74 * (1 + C₁) * Real.sqrt cR + cτ + 24 * (1 + C₁) + 40 * C₁))) * (a + 1) ^ 18 := by
          ring
  have h18 : 1 ≤ (a + 1) ^ 18 := one_le_pow₀ hs1
  have hA0 : (63 + 146 * C₁) * 1 ≤ (63 + 146 * C₁) * (a + 1) ^ 18 :=
    mul_le_mul_of_nonneg_left h18 (by positivity)
  unfold cpNres
  linarith

/-- The constant `K` of the polynomial bound `N(a) ≤ K(a + 1)¹⁸` for the constructed family. -/
noncomputable def cpKfin (ν KN Cf0 C₁ Cg : ℝ) : ℝ :=
  (63 + 146 * C₁) + (33 * (7 * (6 * (1 + (KN + 96)) * Real.sqrt Crho + 1) + Cf0) +
    (221 * (6 * (1 + (KN + 96)) * Real.sqrt Crho + 1) + Cf0)) *
    ((3 / 2 + 4 * thrT * thrM) ^ 2 * (1 / 2 + 4 * thrM) *
      (3 * Real.sqrt (72 * (1 + 700 * (KN + 96) / (1 - ν)) + 4) +
        2 * (74 * (1 + C₁) * Real.sqrt (1 + 700 * (KN + 96) / (1 - ν)) +
          2 * C₁ * (1 + 7 * Real.sqrt (1 / 4 + 1600 * (KN + 96) * Cg ^ 2)) +
          24 * (1 + C₁) + 40 * C₁)))

set_option maxHeartbeats 1000000 in
/-- **The polynomial `N(a)`** of the constructed family: with `Z ≤ (K_N + 96)a` and the circle
inverse bound, `N ≤ K(a + 1)¹⁸`. -/
lemma cpNfam_le {a ν KN Cf0 C₁ Cg : ℝ} (ha1 : 1 ≤ a) (hν2 : ν < 1) (hKN : 0 ≤ KN)
    (hCf0 : 0 ≤ Cf0) (hC₁ : 0 ≤ C₁) (hCg : 0 ≤ Cg) :
    cpNres a C₁ (1 + C₁) (40 * C₁)
      (7 * (6 * (1 + (KN + 96) * a) * Real.sqrt Crho + 1) + Cf0)
      (221 * (6 * (1 + (KN + 96) * a) * Real.sqrt Crho + 1) * (a + 1) ^ 4 + Cf0)
      (28 * (7 * (6 * (1 + (KN + 96) * a) * Real.sqrt Crho + 1) + Cf0))
      (a ^ 2 + 700 * ((KN + 96) * a) * a ^ 5 / (1 - ν))
      (2 * C₁ * (Real.sqrt (2 * a) + Real.sqrt (Real.sqrt (64 * (16 + 8 * a))) *
        Real.sqrt (1 / 4 + 800 * ((KN + 96) * a) * (2 * Cg ^ 2 * a ^ 16) * a)))
      ((3 / 2 + 4 * thrT * thrM) ^ 2 * (a ^ 3 / 2 + 4 * thrM)) ≤
    cpKfin ν KN Cf0 C₁ Cg * (a + 1) ^ 18 := by
  have ha0 : 0 < a := by linarith
  have h1ν : 0 < 1 - ν := by linarith
  have hs1 : 1 ≤ a + 1 := by linarith
  have hspos : 0 < a + 1 := by linarith
  have hp : ∀ k m : ℕ, k ≤ m → (a + 1) ^ k ≤ (a + 1) ^ m := fun k m h => pow_le_pow_right₀ hs1 h
  have hw := Real.sqrt_nonneg Crho
  have hT := thrT_nonneg
  have hM := thrM_nonneg
  set Kz := KN + 96 with hKzd
  have hKz : 0 ≤ Kz := by linarith
  set w := Real.sqrt Crho with hwd
  -- the column constant
  have hX : 6 * (1 + Kz * a) * w + 1 ≤ (6 * (1 + Kz) * w + 1) * (a + 1) := by
    have h1 : 1 + Kz * a ≤ (1 + Kz) * (a + 1) := by nlinarith
    have h2 : 6 * (1 + Kz * a) * w ≤ 6 * ((1 + Kz) * (a + 1)) * w := by gcongr
    nlinarith
  have hX0 : 0 ≤ 6 * (1 + Kz * a) * w + 1 := by positivity
  have hκ : 7 * (6 * (1 + Kz * a) * w + 1) + Cf0 ≤
      (7 * (6 * (1 + Kz) * w + 1) + Cf0) * (a + 1) := by
    have : Cf0 ≤ Cf0 * (a + 1) := le_mul_of_one_le_right hCf0 hs1
    nlinarith
  have hm : 221 * (6 * (1 + Kz * a) * w + 1) * (a + 1) ^ 4 + Cf0 ≤
      (221 * (6 * (1 + Kz) * w + 1) + Cf0) * (a + 1) ^ 5 := by
    have h5 : Cf0 ≤ Cf0 * (a + 1) ^ 5 := le_mul_of_one_le_right hCf0 (one_le_pow₀ hs1)
    have h6 : 221 * (6 * (1 + Kz * a) * w + 1) * (a + 1) ^ 4 ≤
        221 * ((6 * (1 + Kz) * w + 1) * (a + 1)) * (a + 1) ^ 4 := by gcongr
    have e : 221 * ((6 * (1 + Kz) * w + 1) * (a + 1)) * (a + 1) ^ 4 =
        221 * (6 * (1 + Kz) * w + 1) * (a + 1) ^ 5 := by ring
    linarith
  have hR : a ^ 2 + 700 * (Kz * a) * a ^ 5 / (1 - ν) ≤
      (1 + 700 * Kz / (1 - ν)) * (a + 1) ^ 6 := by
    have ha6 : a ^ 6 ≤ (a + 1) ^ 6 := pow_le_pow_left₀ ha0.le (by linarith) 6
    have ha2 : a ^ 2 ≤ (a + 1) ^ 6 := le_trans (pow_le_pow_left₀ ha0.le (by linarith) 2)
      (hp 2 6 (by norm_num))
    have e : 700 * (Kz * a) * a ^ 5 / (1 - ν) = 700 * Kz / (1 - ν) * a ^ 6 := by ring
    rw [e]
    have h7 : 700 * Kz / (1 - ν) * a ^ 6 ≤ 700 * Kz / (1 - ν) * (a + 1) ^ 6 :=
      mul_le_mul_of_nonneg_left ha6 (by positivity)
    nlinarith
  have hτ : 2 * C₁ * (Real.sqrt (2 * a) + Real.sqrt (Real.sqrt (64 * (16 + 8 * a))) *
      Real.sqrt (1 / 4 + 800 * (Kz * a) * (2 * Cg ^ 2 * a ^ 16) * a)) ≤
      2 * C₁ * (1 + 7 * Real.sqrt (1 / 4 + 1600 * Kz * Cg ^ 2)) * (a + 1) ^ 10 := by
    have h2a : Real.sqrt (2 * a) ≤ (a + 1) ^ 10 := by
      have : Real.sqrt (2 * a) ≤ a + 1 := by
        rw [Real.sqrt_le_left (by linarith)]; nlinarith
      exact this.trans (le_trans (le_of_eq (pow_one _).symm) (hp 1 10 (by norm_num)))
    have h4 : Real.sqrt (Real.sqrt (64 * (16 + 8 * a))) ≤ 7 * (a + 1) := by
      have h5 : 64 * (16 + 8 * a) ≤ (7 * (a + 1)) ^ 4 := by
        have h6 : (a + 1) ≤ (a + 1) ^ 4 := le_trans (le_of_eq (pow_one _).symm)
          (hp 1 4 (by norm_num))
        nlinarith
      have e : (7 * (a + 1)) ^ 4 = ((7 * (a + 1)) ^ 2) ^ 2 := by ring
      calc Real.sqrt (Real.sqrt (64 * (16 + 8 * a))) ≤ Real.sqrt (Real.sqrt ((7 * (a + 1)) ^ 4)) :=
            Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h5)
        _ = 7 * (a + 1) := by rw [e, Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
    have h8 : Real.sqrt (1 / 4 + 800 * (Kz * a) * (2 * Cg ^ 2 * a ^ 16) * a) ≤
        Real.sqrt (1 / 4 + 1600 * Kz * Cg ^ 2) * (a + 1) ^ 9 := by
      have h9 : 1 / 4 + 800 * (Kz * a) * (2 * Cg ^ 2 * a ^ 16) * a ≤
          (1 / 4 + 1600 * Kz * Cg ^ 2) * (a + 1) ^ 18 := by
        have e : 800 * (Kz * a) * (2 * Cg ^ 2 * a ^ 16) * a = 1600 * Kz * Cg ^ 2 * a ^ 18 := by
          ring
        rw [e]
        have h10 : a ^ 18 ≤ (a + 1) ^ 18 := pow_le_pow_left₀ ha0.le (by linarith) 18
        have h11 : (1 : ℝ) ≤ (a + 1) ^ 18 := one_le_pow₀ hs1
        have h12 : 1600 * Kz * Cg ^ 2 * a ^ 18 ≤ 1600 * Kz * Cg ^ 2 * (a + 1) ^ 18 :=
          mul_le_mul_of_nonneg_left h10 (by positivity)
        nlinarith
      have e2 : (a + 1) ^ 18 = ((a + 1) ^ 9) ^ 2 := by ring
      calc Real.sqrt (1 / 4 + 800 * (Kz * a) * (2 * Cg ^ 2 * a ^ 16) * a)
          ≤ Real.sqrt ((1 / 4 + 1600 * Kz * Cg ^ 2) * (a + 1) ^ 18) := Real.sqrt_le_sqrt h9
        _ = Real.sqrt (1 / 4 + 1600 * Kz * Cg ^ 2) * (a + 1) ^ 9 := by
            rw [Real.sqrt_mul (by positivity), e2, Real.sqrt_sq (by positivity)]
    have hprod : Real.sqrt (Real.sqrt (64 * (16 + 8 * a))) *
        Real.sqrt (1 / 4 + 800 * (Kz * a) * (2 * Cg ^ 2 * a ^ 16) * a) ≤
        7 * Real.sqrt (1 / 4 + 1600 * Kz * Cg ^ 2) * (a + 1) ^ 10 := by
      calc Real.sqrt (Real.sqrt (64 * (16 + 8 * a))) *
            Real.sqrt (1 / 4 + 800 * (Kz * a) * (2 * Cg ^ 2 * a ^ 16) * a)
          ≤ 7 * (a + 1) * (Real.sqrt (1 / 4 + 1600 * Kz * Cg ^ 2) * (a + 1) ^ 9) :=
            mul_le_mul h4 h8 (Real.sqrt_nonneg _) (by positivity)
        _ = 7 * Real.sqrt (1 / 4 + 1600 * Kz * Cg ^ 2) * (a + 1) ^ 10 := by ring
    have hsum : Real.sqrt (2 * a) + Real.sqrt (Real.sqrt (64 * (16 + 8 * a))) *
        Real.sqrt (1 / 4 + 800 * (Kz * a) * (2 * Cg ^ 2 * a ^ 16) * a) ≤
        (1 + 7 * Real.sqrt (1 / 4 + 1600 * Kz * Cg ^ 2)) * (a + 1) ^ 10 := by
      linarith
    calc 2 * C₁ * (Real.sqrt (2 * a) + Real.sqrt (Real.sqrt (64 * (16 + 8 * a))) *
          Real.sqrt (1 / 4 + 800 * (Kz * a) * (2 * Cg ^ 2 * a ^ 16) * a))
        ≤ 2 * C₁ * ((1 + 7 * Real.sqrt (1 / 4 + 1600 * Kz * Cg ^ 2)) * (a + 1) ^ 10) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 2 * C₁ * (1 + 7 * Real.sqrt (1 / 4 + 1600 * Kz * Cg ^ 2)) * (a + 1) ^ 10 := by ring
  have hMb : (3 / 2 + 4 * thrT * thrM) ^ 2 * (a ^ 3 / 2 + 4 * thrM) ≤
      (3 / 2 + 4 * thrT * thrM) ^ 2 * (1 / 2 + 4 * thrM) * (a + 1) ^ 3 := by
    have ha3 : a ^ 3 ≤ (a + 1) ^ 3 := pow_le_pow_left₀ ha0.le (by linarith) 3
    have h1 : (1 : ℝ) ≤ (a + 1) ^ 3 := one_le_pow₀ hs1
    have h2 : a ^ 3 / 2 + 4 * thrM ≤ (1 / 2 + 4 * thrM) * (a + 1) ^ 3 := by nlinarith
    calc (3 / 2 + 4 * thrT * thrM) ^ 2 * (a ^ 3 / 2 + 4 * thrM)
        ≤ (3 / 2 + 4 * thrT * thrM) ^ 2 * ((1 / 2 + 4 * thrM) * (a + 1) ^ 3) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have hμ : 28 * (7 * (6 * (1 + Kz * a) * w + 1) + Cf0) ≤
      28 * (7 * (6 * (1 + Kz) * w + 1) + Cf0) * (a + 1) := by linarith
  have hmain := cpNres_poly (C₁ := C₁) (μ₁ := 28 * (7 * (6 * (1 + Kz * a) * w + 1) + Cf0)) ha1 hC₁
    (by positivity) hκ (by positivity) hm (by positivity) hμ (by positivity) hR (by positivity) hτ
    (by positivity) hMb
  refine hmain.trans (le_of_eq ?_)
  unfold cpKfin
  ring

lemma cpKfin_nonneg {ν KN Cf0 C₁ Cg : ℝ} (hKN : 0 ≤ KN) (hCf0 : 0 ≤ Cf0) (hC₁ : 0 ≤ C₁) :
    0 ≤ cpKfin ν KN Cf0 C₁ Cg := by
  have := thrM_nonneg
  have := thrT_nonneg
  have := Crho_nonneg
  unfold cpKfin
  positivity

/-- Replacing `Z = (K_N + 96)log P` by `(K_N + 96)a` (`log P ≤ a`) increases `N`. -/
lemma cpNres_log_le {a ν L KN Cf0 C₁ Cg Mw : ℝ} (ha1 : 1 ≤ a) (hν2 : ν < 1) (hL0 : 0 ≤ L)
    (hLa : L ≤ a) (hKN : 0 ≤ KN) (hCf0 : 0 ≤ Cf0) (hC₁ : 0 ≤ C₁) (hMw : 0 ≤ Mw) :
    cpNres a C₁ (1 + C₁) (40 * C₁)
      (7 * (6 * (1 + (KN + 96) * L) * Real.sqrt Crho + 1) + Cf0)
      (221 * (6 * (1 + (KN + 96) * L) * Real.sqrt Crho + 1) * (a + 1) ^ 4 + Cf0)
      (28 * (7 * (6 * (1 + (KN + 96) * L) * Real.sqrt Crho + 1) + Cf0))
      (a ^ 2 + 700 * ((KN + 96) * L) * a ^ 5 / (1 - ν))
      (2 * C₁ * (Real.sqrt (2 * a) + Real.sqrt (Real.sqrt (64 * (16 + 8 * a))) *
        Real.sqrt (1 / 4 + 800 * ((KN + 96) * L) * (2 * Cg ^ 2 * a ^ 16) * a)))
      Mw ≤
    cpNres a C₁ (1 + C₁) (40 * C₁)
      (7 * (6 * (1 + (KN + 96) * a) * Real.sqrt Crho + 1) + Cf0)
      (221 * (6 * (1 + (KN + 96) * a) * Real.sqrt Crho + 1) * (a + 1) ^ 4 + Cf0)
      (28 * (7 * (6 * (1 + (KN + 96) * a) * Real.sqrt Crho + 1) + Cf0))
      (a ^ 2 + 700 * ((KN + 96) * a) * a ^ 5 / (1 - ν))
      (2 * C₁ * (Real.sqrt (2 * a) + Real.sqrt (Real.sqrt (64 * (16 + 8 * a))) *
        Real.sqrt (1 / 4 + 800 * ((KN + 96) * a) * (2 * Cg ^ 2 * a ^ 16) * a)))
      Mw := by
  have ha0 : 0 < a := by linarith
  have h1ν : 0 < 1 - ν := by linarith
  have hw := Real.sqrt_nonneg Crho
  have hKz : 0 ≤ KN + 96 := by linarith
  have hZ : (KN + 96) * L ≤ (KN + 96) * a := mul_le_mul_of_nonneg_left hLa hKz
  have hZ0 : 0 ≤ (KN + 96) * L := by positivity
  have hW : 6 * (1 + (KN + 96) * L) * Real.sqrt Crho ≤ 6 * (1 + (KN + 96) * a) * Real.sqrt Crho :=
    mul_le_mul_of_nonneg_right (by linarith) hw
  have hW0 : 0 ≤ 6 * (1 + (KN + 96) * L) * Real.sqrt Crho := by positivity
  have hκ : 7 * (6 * (1 + (KN + 96) * L) * Real.sqrt Crho + 1) + Cf0 ≤
      7 * (6 * (1 + (KN + 96) * a) * Real.sqrt Crho + 1) + Cf0 := by linarith
  have hm : 221 * (6 * (1 + (KN + 96) * L) * Real.sqrt Crho + 1) * (a + 1) ^ 4 + Cf0 ≤
      221 * (6 * (1 + (KN + 96) * a) * Real.sqrt Crho + 1) * (a + 1) ^ 4 + Cf0 := by
    have : 221 * (6 * (1 + (KN + 96) * L) * Real.sqrt Crho + 1) * (a + 1) ^ 4 ≤
        221 * (6 * (1 + (KN + 96) * a) * Real.sqrt Crho + 1) * (a + 1) ^ 4 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hR : a ^ 2 + 700 * ((KN + 96) * L) * a ^ 5 / (1 - ν) ≤
      a ^ 2 + 700 * ((KN + 96) * a) * a ^ 5 / (1 - ν) := by
    have : 700 * ((KN + 96) * L) * a ^ 5 ≤ 700 * ((KN + 96) * a) * a ^ 5 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 := div_le_div_of_nonneg_right this h1ν.le
    linarith
  have hR0 : 0 ≤ a ^ 2 + 700 * ((KN + 96) * L) * a ^ 5 / (1 - ν) :=
    add_nonneg (sq_nonneg a) (div_nonneg (by positivity) h1ν.le)
  have hs : Real.sqrt (1 / 4 + 800 * ((KN + 96) * L) * (2 * Cg ^ 2 * a ^ 16) * a) ≤
      Real.sqrt (1 / 4 + 800 * ((KN + 96) * a) * (2 * Cg ^ 2 * a ^ 16) * a) := by
    apply Real.sqrt_le_sqrt
    have h1 : 800 * ((KN + 96) * L) * (2 * Cg ^ 2 * a ^ 16) ≤
        800 * ((KN + 96) * a) * (2 * Cg ^ 2 * a ^ 16) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 ha0.le
    linarith
  have hτ : 2 * C₁ * (Real.sqrt (2 * a) + Real.sqrt (Real.sqrt (64 * (16 + 8 * a))) *
        Real.sqrt (1 / 4 + 800 * ((KN + 96) * L) * (2 * Cg ^ 2 * a ^ 16) * a)) ≤
      2 * C₁ * (Real.sqrt (2 * a) + Real.sqrt (Real.sqrt (64 * (16 + 8 * a))) *
        Real.sqrt (1 / 4 + 800 * ((KN + 96) * a) * (2 * Cg ^ 2 * a ^ 16) * a)) :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs
      (Real.sqrt_nonneg _))) (by positivity)
  exact cpNres_mono ha0.le hC₁ (by positivity) (by positivity) hκ (by positivity) hm
    (by positivity) (by linarith) hR0 hR (by positivity) hτ hMw le_rfl

/-- The Riesz projection of a circle where `‖R(z)‖ ≤ N/|z|`: `‖Π‖ ≤ ρ·sup‖R‖`. -/
lemma rieszP_le_of_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {R : ℂ → E →L[ℂ] E} {c : ℂ} {ρ C : ℝ} (hρ : 0 ≤ ρ) (hR : ∀ z ∈ sphere c ρ, ‖R z‖ ≤ C) :
    ‖rieszP R c ρ‖ ≤ ρ * C := by
  unfold rieszP cInt
  refine riesz_projection_bound hρ (fun z hz => ?_)
  rw [one_smul]
  exact hR z hz

end PolyBound

set_option maxHeartbeats 8000000 in
/-- **The coupled resolvent on the pocket annulus for the constructed family** (Proposition
`centralprojv4:resolvent`, equation `centralprojv4:coupledresolvent`): the reduction data of
`pocketv4_reduction_family` together with `‖R(2ab)‖ ≤ N/|2ab|` at every point of the annulus where
`I - S_{2ab}` is invertible with `‖(I - S_{2ab})⁻¹‖ ≤ M_w`. -/
theorem pocketv4_resolvent_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {ν N₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : 4 ≤ N₀) :
    ∃ KN Cf0 C₁ Cg : ℝ, 0 ≤ KN ∧ 0 ≤ Cf0 ∧ 0 ≤ C₁ ∧ 0 ≤ Cg ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
        (Γ Φ : ℂ → Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
        (R : ℂ → ((Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
          (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))))
        (Ps : ℝ) (hPs : 0 < Ps),
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        0 ≤ P.μ ∧ P.μ * kumG ((mZero K K' β ν).2.2.2.1 / 2) ≤ 4 ∧
        |Ps / Pstar (mZero K K' β ν).2.2.2.1 - 1| ≤ 10 ^ 28 * (2 * cutZ β ^ 2 / β) ∧
        Real.log β ≤ (mZero K K' β ν).2.2.2.1 ∧
        IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ ∧
        IsResolventOn (commonLin ha hν1 hν2.le P.Vm) (nonEig (commonLin ha hν1 hν2.le P.Vm)) Φ ∧
        IsResolventOn (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
          (P.Rm (ν := ν) (by linarith))) (nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm
          (P.Cm (ν := ν) (by linarith)) (P.Rm (ν := ν) (by linarith)))) R ∧
        (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
            asmW K K' β ν (mZero K K' β ν) ξm) ∧ Ps = (asmP K K' β ν (mZero K K' β ν) ξm)) ∧
        (∀ b : ℂ, N₀ ≤ ‖b‖ * kumG ((mZero K K' β ν).2.2.2.1 / 2) →
          ‖b‖ * kumG ((mZero K K' β ν).2.2.2.1 / 2) ≤ (mZero K K' β ν).2.2.2.1 ^ 2 / (1 - ν) →
          ‖conjU (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs).symm
              (schurOp (P.Sr (ν := ν) (by linarith)) P.ME
                (Γ (2 * (mZero K K' β ν).2.2.2.1 * b)) (Φ (2 * (mZero K K' β ν).2.2.2.1 * b))) -
            thresholdOp - cOut (mZero K K' β ν).2.2.2.1 ν P.μ (2 * (mZero K K' β ν).2.2.2.1 * b) •
              (innerSL ℂ vL).smulRight uL‖ ≤ 1 / (mZero K K' β ν).2.2.2.1 ^ 3) ∧
        1 ≤ Real.log Ps ∧ Real.log Ps ≤ (mZero K K' β ν).2.2.2.1 ∧
        ∀ b : ℂ, N₀ ≤ ‖b‖ * kumG ((mZero K K' β ν).2.2.2.1 / 2) →
          ‖b‖ * kumG ((mZero K K' β ν).2.2.2.1 / 2) ≤ (mZero K K' β ν).2.2.2.1 ^ 2 / (1 - ν) →
          ∀ Mw : ℝ,
          2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b ∈ nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm
            (P.Cm (ν := ν) (by linarith)) (P.Rm (ν := ν) (by linarith))) →
          IsUnit (1 - schurOp (P.Sr (ν := ν) (by linarith)) P.ME
            (Γ (2 * (mZero K K' β ν).2.2.2.1 * b)) (Φ (2 * (mZero K K' β ν).2.2.2.1 * b))) →
          ‖Ring.inverse (1 - schurOp (P.Sr (ν := ν) (by linarith)) P.ME
            (Γ (2 * (mZero K K' β ν).2.2.2.1 * b)) (Φ (2 * (mZero K K' β ν).2.2.2.1 * b)))‖ ≤ Mw →
          ‖R (2 * (mZero K K' β ν).2.2.2.1 * b)‖ ≤
            cpNres (mZero K K' β ν).2.2.2.1 C₁ (1 + C₁) (40 * C₁)
              (7 * (6 * (1 + (KN + 96) * Real.log Ps) * Real.sqrt Crho + 1) + Cf0)
              (221 * (6 * (1 + (KN + 96) * Real.log Ps) * Real.sqrt Crho + 1) *
                ((mZero K K' β ν).2.2.2.1 + 1) ^ 4 + Cf0)
              (28 * (7 * (6 * (1 + (KN + 96) * Real.log Ps) * Real.sqrt Crho + 1) + Cf0))
              ((mZero K K' β ν).2.2.2.1 ^ 2 + 700 * ((KN + 96) * Real.log Ps) *
                (mZero K K' β ν).2.2.2.1 ^ 5 / (1 - ν))
              (2 * C₁ * (Real.sqrt (2 * (mZero K K' β ν).2.2.2.1) +
                Real.sqrt (Real.sqrt (64 * (16 + 8 * (mZero K K' β ν).2.2.2.1))) *
                Real.sqrt (1 / 4 + 800 * ((KN + 96) * Real.log Ps) *
                  (2 * Cg ^ 2 * (mZero K K' β ν).2.2.2.1 ^ 16) * (mZero K K' β ν).2.2.2.1)))
              Mw / ‖2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b‖ := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have h1ν : 0 < 1 - ν := by linarith
  obtain ⟨hΩo, hΩK, hΩ0, hΩs, hΩ1, hΩ2⟩ := frameBall_facts
  obtain ⟨β₁, Kc, hKc, hmain⟩ := lowv4_threshold_family hF hν1 hν2 (μ₀ := (1 - ν) / 400)
    (by positivity) le_rfl hΩo hΩK hΩ0 hΩs hΩ1 hΩ2
  obtain ⟨KN, hKN0, hdata⟩ := family_scale_data hF (12 * 8 + 30) (by norm_num)
  obtain ⟨C, hC, β₂, hdat⟩ := hdata (KN + 96) (by linarith)
  obtain ⟨β₃, hfuel⟩ := fuelcommonv4_family_uniform hF
  obtain ⟨β₄, hscale⟩ := asm_scale hF
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = Real.sqrt (12 * resN) := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; exact Real.sqrt_nonneg _
  obtain ⟨Cf0, hCf0⟩ : ∃ Cf0 : ℝ, Cf0 = 2 + 5 * C₁ ^ 4 + 116352 * (1 + C₁) ^ 4 := ⟨_, rfl⟩
  have hCf00 : 0 ≤ Cf0 := by rw [hCf0]; positivity
  obtain ⟨L₀, hL₀1, herr⟩ := pocket_error_eventually innerC0 C Cf0 (KN + 96) (by linarith)
    hC.le hCf00
  obtain ⟨A₁, hA₁, hout⟩ := pocket_outer hν1 hν2 hN₀
  obtain ⟨A₂, hA₂, hsc⟩ := pocket_scalars
  obtain ⟨A₃, hA₃, hshift⟩ := muK_le_nu hF
  obtain ⟨A₄, hA₄, hsk⟩ := shift_kumG_eventually hν1 hν2
  obtain ⟨L₅, hL₅⟩ := eventually_pow_le_exp_half 3 (c := 9 * (KN + 96 + |innerC0| + 1))
    (by positivity)
  obtain ⟨Cg, hCg0, β₅, -, hclose⟩ := gauss_close_family hF
  obtain ⟨β₆, hmassF⟩ := reaction_mass_family hF
  obtain ⟨A₅, hA₅, hkumA⟩ := pocket_cut_kummer hν1 hν2 hN₀
  obtain ⟨L₆, hL₆⟩ := eventually_pow_le_exp_half 16 (c := 4 * Cg ^ 2 + 1) (by positivity)
  refine ⟨KN, Cf0, C₁, Cg, hKN0.le, hCf00, hC₁0, hCg0, ?_⟩
  set A := max (max (max A₁ A₂) (max A₃ A₄)) (max (13 * (1 + C₁)) (max L₀ (max L₅ 1))) with hAdef
  set A' := max A (max A₅ L₆) with hA'def
  refine ⟨max (max (max (max β₁ β₂) (max β₃ β₄)) (max β₅ β₆)) (Real.exp A'), fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨⟨hβ₁, hβ₂⟩, hβ₃, hβ₄⟩, hβ₅, hβ₆⟩, hβe'⟩ := hβ
  have hβe : Real.exp A ≤ β := le_trans (Real.exp_le_exp.mpr (le_max_left _ _)) hβe'
  have hβ0 : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβe
  have hlogβ : A ≤ Real.log β := by
    rw [Real.le_log_iff_exp_le hβ0]; exact hβe
  obtain ⟨ha, Pr, Γ, Φ, R, hPE, hPμ, hPμ0, hPF, hPEc, hPFc, hPFb, HΓ, HΦ, HR, -⟩ := hmain β hβ₁
  obtain ⟨ξm, hξm, hmax, hbox, hGt, Fa, hPs0, hβP, ha5, hla, ha3, hPstar, hrel, hhot, hc0, htail,
    hcold⟩ := hdat β hβ₂ ν hνI
  obtain ⟨ha', hEm, KEf, hEK, hcn, H, -, hPf, -⟩ := hfuel β hβ₃ ν hνI
  obtain ⟨-, ξm', hξm', hmax', hPs0', hratio⟩ := hscale β hβ₄ ν hνI _ hbox hGt
  have hlogP : Real.log β ≤ Real.log (asmP K K' β ν (mZero K K' β ν) ξm) := Real.log_le_log hβ0 hβP
  have hAa : A ≤ (mZero K K' β ν).2.2.2.1 := hlogβ.trans hla
  have hAL : A ≤ Real.log (asmP K K' β ν (mZero K K' β ν) ξm) := hlogβ.trans hlogP
  have hA₁a : A₁ ≤ (mZero K K' β ν).2.2.2.1 := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_left _ _)) hAa
  have hA₂a : A₂ ≤ (mZero K K' β ν).2.2.2.1 := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_left _ _)) hAa
  have hA₃a : A₃ ≤ (mZero K K' β ν).2.2.2.1 := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_left _ _)) hAa
  have hA₄a : A₄ ≤ (mZero K K' β ν).2.2.2.1 := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_left _ _)) hAa
  have hC₁a : 13 * (1 + C₁) ≤ (mZero K K' β ν).2.2.2.1 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hAa
  have hL₀L : L₀ ≤ Real.log (asmP K K' β ν (mZero K K' β ν) ξm) := le_trans (le_trans (le_trans (le_max_left _ _)
    (le_max_right _ _)) (le_max_right _ _)) hAL
  have hL₅L : L₅ ≤ Real.log (asmP K K' β ν (mZero K K' β ν) ξm) := le_trans (le_trans (le_trans (le_trans (le_max_left _ _)
    (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) hAL
  have hL1 : 1 ≤ Real.log (asmP K K' β ν (mZero K K' β ν) ξm) := le_trans (le_trans (le_trans (le_trans (le_max_right _ _)
    (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) hAL
  have ha64 : 64 ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  have ha0 : 0 < (mZero K K' β ν).2.2.2.1 := by linarith
  have hPstar0 : 0 ≤ Pstar (mZero K K' β ν).2.2.2.1 := Fa.Pb_pos.le
  -- the two maxima give the same scale, and `P ≤ 2P_*`
  have hPs' : asmP K K' β ν (mZero K K' β ν) ξm' = asmP K K' β ν (mZero K K' β ν) ξm := by
    have h1 := hmax ξm' hξm'
    have h2 := hmax' ξm hξm
    simp only [asmP]
    rw [le_antisymm h1 h2]
  have hcz : 1 ≤ cutZ β := by
    unfold cutZ; have := Fa.hlog; linarith
  have hsmall := Fa.hsmall
  have hε0 := Fa.hε0
  have hcz5 : 1 ≤ cutZ β ^ 5 := one_le_pow₀ hcz
  have hεs : 10 ^ 28 * asmEps K K' β ν ≤ 1 := by
    have : 10 ^ 25 * asmEps K K' β ν ≤ 1 / 1000 := by
      have h1 : 10 ^ 25 * asmEps K K' β ν * 1 ≤ 10 ^ 25 * asmEps K K' β ν * cutZ β ^ 5 :=
        mul_le_mul_of_nonneg_left hcz5 (by positivity)
      linarith
    linarith
  have hPup : (asmP K K' β ν (mZero K K' β ν) ξm) ≤ 2 * Pstar (mZero K K' β ν).2.2.2.1 := by
    rw [hPs'] at hratio
    have hPb := Fa.Pb_pos
    have := (abs_le.mp (hratio.trans hεs)).2
    rw [div_sub_one hPb.ne', div_le_iff₀ hPb] at this
    linarith
  -- the shift
  have hμ1 : Pr.μ ≤ 1 := hPμ0.2.trans (by linarith)
  have hzbox : |(mZero K K' β ν).2.2.1 - innerC0| ≤ 1 := by
    have h1 := Fa.hz
    have h2 : 30 * (10 ^ 25 * asmEps K K' β ν * cutZ β) ≤ 1 := by
      have h3 : 10 ^ 25 * asmEps K K' β ν * cutZ β ≤ 10 ^ 25 * asmEps K K' β ν * cutZ β ^ 5 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc cutZ β = cutZ β ^ 1 := (pow_one _).symm
          _ ≤ cutZ β ^ 5 := pow_le_pow_right₀ hcz (by norm_num)
      linarith
    linarith
  have hμE : Pr.μ * kumG ((mZero K K' β ν).2.2.2.1 / 2) ≤ 4 := by
    refine hsk (mZero K K' β ν).2.2.2.1 hA₄a Pr.μ hPμ0.1 ?_
    rw [hPμ]
    exact hshift ν hνI innerC0 (mZero K K' β ν).2.2.2.1 hA₃a _ hzbox
  -- the error bounds
  have hρ0 : 0 ≤ 10 * Pstar (mZero K K' β ν).2.2.2.1 := by positivity
  have hρP : 10 * Pstar (mZero K K' β ν).2.2.2.1 ≤ 20 * (asmP K K' β ν (mZero K K' β ν) ξm) := by linarith
  obtain ⟨hwin, -⟩ := herr (mZero K K' β ν).2.2.2.1 (asmP K K' β ν (mZero K K' β ν) ξm) ν (10 * Pstar (mZero K K' β ν).2.2.2.1) 0 0 0 hPs0 hL₀L ha64 ha3 hνI hρ0 hρP le_rfl
    (by positivity) le_rfl (by positivity) le_rfl (by positivity)
  have hfin := fun Ks Kn Cf hKs0 hKs hKn0 hKn hCfp hCf =>
    (herr (mZero K K' β ν).2.2.2.1 (asmP K K' β ν (mZero K K' β ν) ξm) ν (10 * Pstar (mZero K K' β ν).2.2.2.1) Ks Kn Cf hPs0 hL₀L ha64 ha3 hνI hρ0 hρP hKs0 hKs hKn0 hKn hCfp
      hCf).2
  -- the wide window `(mZero K K' β ν).2.2.2.1²(Z + |c₀|) ≤ P`
  have hwide : (mZero K K' β ν).2.2.2.1 ^ 2 * ((KN + 96) * Real.log (asmP K K' β ν (mZero K K' β ν) ξm) + |innerC0|) ≤ (asmP K K' β ν (mZero K K' β ν) ξm) := by
    set L := Real.log (asmP K K' β ν (mZero K K' β ν) ξm) with hLdef
    have hPexp : (asmP K K' β ν (mZero K K' β ν) ξm) = Real.exp L := (Real.exp_log hPs0).symm
    have h1 := hL₅ L hL₅L
    have h2 : Real.exp (L / 2) ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith)
    have h3 : (mZero K K' β ν).2.2.2.1 ^ 2 ≤ 9 * L ^ 2 := by nlinarith
    have h4 : (KN + 96) * L + |innerC0| ≤ (KN + 96 + |innerC0| + 1) * L := by
      have := abs_nonneg innerC0; nlinarith
    calc (mZero K K' β ν).2.2.2.1 ^ 2 * ((KN + 96) * L + |innerC0|) ≤ (9 * L ^ 2) * ((KN + 96 + |innerC0| + 1) * L) :=
          mul_le_mul h3 h4 (by positivity) (by positivity)
      _ = 9 * (KN + 96 + |innerC0| + 1) * L ^ 3 := by ring
      _ ≤ Real.exp L := h1.trans h2
      _ = (asmP K K' β ν (mZero K K' β ν) ξm) := hPexp.symm
  -- the fuel resolvent near `0`
  have hVm : Pr.Vm.f = fun x => mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 - profE K K' β ν (mZero K K' β ν) x := by
    funext x
    show Pr.μ - Pr.E x = _
    rw [hPE, hPμ]
  have hzΦ : ∀ z : ℂ, -((mZero K K' β ν).2.2.2.1 / 16) ≤ z.re → z ≠ 0 → z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) :=
    fun z hz hz0 => mem_nonEig_commonLin ha hν1 hν2.le H Pr.Vm hVm hz hz0
  have hPf' : ‖commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ ≤ C₁ := by
    rw [hC₁]; exact hPf
  have hr : ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) -
      commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ ≤ 1 + C₁ :=
    (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le hPf')
  have hP1 : 1 ≤ (asmP K K' β ν (mZero K K' β ν) ξm) := hwin.2.2.2.2.2.2.2.2.1
  have hΦadj : ∀ z : ℂ, z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) → z ≠ 0 →
      -((mZero K K' β ν).2.2.2.1 / 16) ≤ z.re → (mZero K K' β ν).2.2.2.1 ^ 2 / (asmP K K' β ν (mZero K K' β ν) ξm) ≤ ‖z‖ →
      ∀ g, ContinuousLinearMap.adjoint (Φ z) g ∈ formDomain ha ∧
        ∀ t, 0 ≤ t → ‖conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) t‖ ≤ Cf0 * (asmP K K' β ν (mZero K K' β ν) ξm) ^ 4 * ‖g‖ := by
    intro z hzΦ' hz0 hzre hzP g
    obtain ⟨hmem, hpt⟩ := fuel_adjoint_point H Pr.Vm hVm HΦ hzΦ' hz0 hzre g
    refine ⟨hmem, fun t ht => (hpt t ht).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    set p := ‖commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ with hpd
    set r := ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) -
      commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ with hrd
    have hp0 : 0 ≤ p := norm_nonneg _
    have hr0 : 0 ≤ r := norm_nonneg _
    have hzinv : 1 / ‖z‖ ≤ (asmP K K' β ν (mZero K K' β ν) ξm) / (mZero K K' β ν).2.2.2.1 ^ 2 := by
      rw [div_le_div_iff₀ hzn (by positivity)]
      have := mul_le_mul_of_nonneg_left hzP hPs0.le
      rw [mul_div_assoc', mul_div_cancel_left₀ _ hPs0.ne'] at this
      linarith
    have t1 : 5 * (mZero K K' β ν).2.2.2.1 * p ^ 4 / ‖z‖ ^ 4 ≤ 5 * C₁ ^ 4 * (asmP K K' β ν (mZero K K' β ν) ξm) ^ 4 := by
      have hz4 : 1 / ‖z‖ ^ 4 ≤ ((asmP K K' β ν (mZero K K' β ν) ξm) / (mZero K K' β ν).2.2.2.1 ^ 2) ^ 4 := by
        rw [show 1 / ‖z‖ ^ 4 = (1 / ‖z‖) ^ 4 by ring]
        exact pow_le_pow_left₀ (by positivity) hzinv 4
      have hp4 : p ^ 4 ≤ C₁ ^ 4 := pow_le_pow_left₀ hp0 hPf' 4
      have ha8 : (mZero K K' β ν).2.2.2.1 ≤ ((mZero K K' β ν).2.2.2.1 ^ 2) ^ 4 := by
        have : (mZero K K' β ν).2.2.2.1 ≤ (mZero K K' β ν).2.2.2.1 ^ 8 := le_self_pow₀ (by linarith) (by norm_num)
        calc (mZero K K' β ν).2.2.2.1 ≤ (mZero K K' β ν).2.2.2.1 ^ 8 := this
          _ = ((mZero K K' β ν).2.2.2.1 ^ 2) ^ 4 := by ring
      calc 5 * (mZero K K' β ν).2.2.2.1 * p ^ 4 / ‖z‖ ^ 4 = 5 * (mZero K K' β ν).2.2.2.1 * p ^ 4 * (1 / ‖z‖ ^ 4) := by ring
        _ ≤ 5 * ((mZero K K' β ν).2.2.2.1 ^ 2) ^ 4 * C₁ ^ 4 * ((asmP K K' β ν (mZero K K' β ν) ξm) / (mZero K K' β ν).2.2.2.1 ^ 2) ^ 4 := by gcongr
        _ = 5 * C₁ ^ 4 * (asmP K K' β ν (mZero K K' β ν) ξm) ^ 4 := by field_simp
    have t2 : 116352 * r ^ 4 / ((mZero K K' β ν).2.2.2.1 + ‖z‖) ^ 3 ≤ 116352 * (1 + C₁) ^ 4 := by
      have h1 : 1 ≤ ((mZero K K' β ν).2.2.2.1 + ‖z‖) ^ 3 := one_le_pow₀ (by linarith)
      have hr4 : r ^ 4 ≤ (1 + C₁) ^ 4 := pow_le_pow_left₀ hr0 hr 4
      calc 116352 * r ^ 4 / ((mZero K K' β ν).2.2.2.1 + ‖z‖) ^ 3 ≤ 116352 * r ^ 4 := div_le_self (by positivity) h1
        _ ≤ 116352 * (1 + C₁) ^ 4 := by gcongr
    have hP4 : 1 ≤ (asmP K K' β ν (mZero K K' β ν) ξm) ^ 4 := one_le_pow₀ hP1
    rw [hCf0]
    have hX : 0 ≤ 116352 * (1 + C₁) ^ 4 := by positivity
    nlinarith
  have hΦP : ∀ z : ℂ, z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) → z ≠ 0 →
      -((mZero K K' β ν).2.2.2.1 / 16) ≤ z.re → (mZero K K' β ν).2.2.2.1 ^ 2 / (asmP K K' β ν (mZero K K' β ν) ξm) ≤ ‖z‖ → ‖Φ z‖ ≤ (asmP K K' β ν (mZero K K' β ν) ξm) := by
    intro z hzΦ' hz0 hzre hzP
    have h1 := fuel_opNorm_le H Pr.Vm hVm HΦ hzΦ' hz0 hzre
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hnum : ‖commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ +
        12 * ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) -
          commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ ≤ 13 * (1 + C₁) := by
      linarith
    refine h1.trans ?_
    rw [div_le_iff₀ hzn]
    have h2 : 13 * (1 + C₁) ≤ (mZero K K' β ν).2.2.2.1 ^ 2 := by nlinarith
    have h3 : (mZero K K' β ν).2.2.2.1 ^ 2 ≤ (asmP K K' β ν (mZero K K' β ν) ξm) * ‖z‖ := by
      have := mul_le_mul_of_nonneg_left hzP hPs0.le
      rwa [mul_div_assoc', mul_div_cancel_left₀ _ hPs0.ne'] at this
    linarith
  -- the outer data and the scalars
  have hout' := hout (mZero K K' β ν).2.2.2.1 hA₁a Pr.μ hPμ0.1 hμE
  have hsc' : ∀ b : ℂ, N₀ ≤ ‖b‖ * kumG ((mZero K K' β ν).2.2.2.1 / 2) → _ := fun b hb =>
    hsc (mZero K K' β ν).2.2.2.1 hA₂a (asmP K K' β ν (mZero K K' β ν) ξm) ((KN + 96) * Real.log (asmP K K' β ν (mZero K K' β ν) ξm)) innerC0 N₀ b hPstar hPup hN₀ hb (by positivity)
      (by
        have h1 := hwin.2.2.2.2.1
        have h2 : |innerC0| + 1 ≤ (KN + 96) * Real.log (asmP K K' β ν (mZero K K' β ν) ξm) := hwin.2.1
        nlinarith)
      (by linarith [hwin.2.2.1])
  have htail21 : (∫ η in (innerC0 - (asmP K K' β ν (mZero K K' β ν) ξm))..(-(KN * Real.log (asmP K K' β ν (mZero K K' β ν) ξm))),
        momQ K K' β ν (mZero K K' β ν) (asmP K K' β ν (mZero K K' β ν) ξm) η * momF K K' β ν (mZero K K' β ν) (asmP K K' β ν (mZero K K' β ν) ξm) η) +
      (∫ η in Ioi (KN * Real.log (asmP K K' β ν (mZero K K' β ν) ξm)), momQ K K' β ν (mZero K K' β ν) (asmP K K' β ν (mZero K K' β ν) ξm) η * momF K K' β ν (mZero K K' β ν) (asmP K K' β ν (mZero K K' β ν) ξm) η) ≤
      (asmP K K' β ν (mZero K K' β ν) ξm) ^ (-(((20 : ℕ) : ℝ) + 1)) := by
    refine htail.trans (Real.rpow_le_rpow_of_exponent_le hP1 ?_)
    push_cast; norm_num
  have hratio' : |asmP K K' β ν (mZero K K' β ν) ξm / Pstar (mZero K K' β ν).2.2.2.1 - 1| ≤
      10 ^ 28 * (2 * cutZ β ^ 2 / β) := by
    rw [← hPs']
    exact hratio.trans (mul_le_mul_of_nonneg_left Fa.hεβ (by norm_num))
  -- the resolvent data
  have hlogβ' : A' ≤ Real.log β := by
    rw [Real.le_log_iff_exp_le hβ0]; exact hβe'
  have hA'a : A' ≤ (mZero K K' β ν).2.2.2.1 := hlogβ'.trans hla
  have hA₅a : A₅ ≤ (mZero K K' β ν).2.2.2.1 :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hA'a
  have hL₆a : L₆ ≤ (mZero K K' β ν).2.2.2.1 :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hA'a
  have ha400 : 400 ≤ (mZero K K' β ν).2.2.2.1 := hA₅.trans hA₅a
  have ha1 : 1 ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  have hPβ : asmP K K' β ν (mZero K K' β ν) ξm ≤ 2 * ((mZero K K' β ν).2.2.2.1 + 4) * β := by
    have h1 := (abs_le.mp Fa.hPβ).2
    linarith
  obtain ⟨-, -, hcl⟩ := hclose β hβ₅ ν hνI
  have hk0 : 0 < β * ν := by positivity
  have hcl1 := close_scaled hk0 (le_trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hcl)
  have hcl2 := close_scaled' hk0 (le_trans (le_add_of_nonneg_left (Real.sqrt_nonneg _)) hcl)
  obtain ⟨hPlo, -⟩ := Pstar_bounds ha1
  have hPst0 : 0 < Pstar (mZero K K' β ν).2.2.2.1 := lt_of_lt_of_le (by positivity) hPlo
  have hη := eta_small ha1 hCg0 hPlo (hL₆ _ hL₆a)
  have hηP := eta_P (Cg := Cg) (a := (mZero K K' β ν).2.2.2.1) hPst0 hPup
  obtain ⟨hmi, hm⟩ := family_mass_Sr Pr hν0 ha hPF (hmassF β hβ₆ ν hνI).1
    (hmassF β hβ₆ ν hνI).2.1
  have hFd : (((⟨hcn.toH ha', hcn.mem_ouDomain ha'⟩ : ouDomain ha) :
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) : ℝ → ℂ) =ᵐ[ouMeasure (mZero K K' β ν).2.2.2.1]
      fun x => (asmF K K' β ν (mZero K K' β ν) x : ℂ) :=
    (memLp_complex (hcn.memLp0 ha')).coeFn_toLp
  have hFform := ClassicalNeumann.formNormSq_toH ha' hcn
  have hlogPa : Real.log (asmP K K' β ν (mZero K K' β ν) ξm) ≤ (mZero K K' β ν).2.2.2.1 := by
    obtain ⟨-, hPhi⟩ := Pstar_bounds ha1
    exact log_Ps_le ha400 hPs0 (by linarith)
  refine ⟨ha, Pr, Γ, Φ, R, (asmP K K' β ν (mZero K K' β ν) ξm), hPs0, hPE, hPμ, hPF, hPμ0.1, hμE,
    hratio', hla, HΓ, HΦ, HR, ⟨ξm, hξm, hmax, rfl⟩,
    pocket_reduction_at (a := (mZero K K' β ν).2.2.2.1) (y := (mZero K K' β ν)) hν1 hν2 hN₀ ha Pr
      hPE hPμ0.1 hμ1 hPF hPEc hPFc hPFb hPstar0 HΓ HΦ hCf00 hzΦ hΦadj hΦP hout' hsc' hmax Fa hPs0
      ha64 hPstar hrel hhot hc0 htail21 hcold hKN0 hL1 hwin hwide hfin, hL1, hlogPa, ?_⟩
  intro b hb1 hb2 Mw hzR hu hMw
  exact pocket_resolvent_at (a := (mZero K K' β ν).2.2.2.1) (y := (mZero K K' β ν)) hν1 hν2 ha Pr
    hPE hPμ0.1 hμ1 hPF hPEc hPFc hPstar0 HΦ hCf00 hzΦ hΦadj hout' hsc' hmax Fa hPs0 ha64 hPstar
    hrel hhot hc0 htail21 hcold hKN0 hL1 hwin hwide hfin ha3 hPup hμE ha400
    (hkumA _ hA₅a) HΓ HR hPFb H hPμ.symm hVm hPf' hFd hFform hβ0 hPβ hcl1 hcl2 (by positivity)
    hη hηP hmi hm b hb1 hb2 hzR hu hMw


set_option maxHeartbeats 4000000 in
/-- **The resolvent and the Riesz projections on the two central circles** from a pointwise
bound `‖R(2ab)‖ ≤ N/|2ab|` on the annulus where `‖(I - S)⁻¹‖ ≤ M(a)`: `‖R(z)‖ ≤ N/|z|` on the
weak circle `|z - z₀| = r|z₀|` and on the amplitude circle `|z| = ρ`, `‖Π_s‖ ≤ rN/(1 - r)`,
`‖Π_amp‖ ≤ N`. -/
theorem central_circle_bounds {a ν : ℝ} {ha : 0 < a} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1}
    {hν : 0 < ν} {P : CoupledProfile}
    {Γ Φ : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)}
    {R : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) →L[ℂ]
      Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))}
    {U : Lp ℂ 2 (ouMeasure a) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ)} {z₀ : ℂ} {r ρ N : ℝ}
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (c1 : PocketCircle ha hν1 hν2 hν P Γ Φ U z₀ (r * ‖z₀‖) 0 0 1)
    (c3 : PocketCircle ha hν1 hν2 hν P Γ Φ U 0 ρ 1 1 (-1))
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 P.Vm) (nonEig (commonLin ha hν1 hν2 P.Vm)) Φ)
    (hz₀pos : 0 < ‖z₀‖)
    (hball : ∀ z ∈ closedBall z₀ (1 / 4 * ‖z₀‖), -(a / 16) ≤ z.re ∧ z ≠ 0 ∧
      4 ≤ ‖z / (2 * a)‖ * kumG (a / 2) ∧ ‖z / (2 * a)‖ * kumG (a / 2) ≤ a ^ 2 / (1 - ν))
    (hρpos : 0 < ρ)
    (hamp : ∀ z ∈ sphere (0 : ℂ) ρ, -(a / 16) ≤ z.re ∧ z ≠ 0 ∧
      4 ≤ ‖z / (2 * a)‖ * kumG (a / 2) ∧ ‖z / (2 * a)‖ * kumG (a / 2) ≤ a ^ 2 / (1 - ν))
    (hN : 0 ≤ N)
    (hpoint : ∀ b : ℂ, 4 ≤ ‖b‖ * kumG (a / 2) → ‖b‖ * kumG (a / 2) ≤ a ^ 2 / (1 - ν) →
      2 * (a : ℂ) * b ∈ nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν)) →
      IsUnit (1 - schurOp (P.Sr hν) P.ME (Γ (2 * a * b)) (Φ (2 * a * b))) →
      ‖Ring.inverse (1 - schurOp (P.Sr hν) P.ME (Γ (2 * a * b)) (Φ (2 * a * b)))‖ ≤
        (3 / 2 + 4 * thrT * thrM) ^ 2 * (a ^ 3 / 2 + 4 * thrM) →
      ‖R (2 * a * b)‖ ≤ N / ‖2 * (a : ℂ) * b‖) :
    (∀ z ∈ sphere z₀ (r * ‖z₀‖), ‖R z‖ ≤ N / ‖z‖) ∧
      (∀ z ∈ sphere (0 : ℂ) ρ, ‖R z‖ ≤ N / ‖z‖) ∧
      ‖rieszP R z₀ (r * ‖z₀‖)‖ ≤ r * N / (1 - r) ∧ ‖rieszP R 0 ρ‖ ≤ N := by
  have hr1 : r < 1 := by linarith
  have h1r : 0 < 1 - r := by linarith
  have ha0' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hpt : ∀ z : ℂ, 4 ≤ ‖z / (2 * a)‖ * kumG (a / 2) →
      ‖z / (2 * a)‖ * kumG (a / 2) ≤ a ^ 2 / (1 - ν) →
      z ∈ nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν)) →
      IsUnit (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z)) →
      ‖Ring.inverse (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z))‖ ≤
        (3 / 2 + 4 * thrT * thrM) ^ 2 * (a ^ 3 / 2 + 4 * thrM) →
      ‖R z‖ ≤ N / ‖z‖ := by
    intro z hb1 hb2 hzR hu hMw
    obtain ⟨b, hb⟩ : ∃ b : ℂ, b = z / (2 * a) := ⟨_, rfl⟩
    have hz2 : 2 * (a : ℂ) * b = z := by rw [hb]; field_simp
    rw [← hb] at hb1 hb2
    rw [← hz2] at hu hMw hzR ⊢
    exact hpoint b hb1 hb2 hzR hu hMw
  have hweak : ∀ z ∈ sphere z₀ (r * ‖z₀‖), ‖R z‖ ≤ N / ‖z‖ := by
    intro z hz
    have hzb : z ∈ closedBall z₀ (1 / 4 * ‖z₀‖) := by
      rw [mem_closedBall, dist_eq_norm, mem_sphere_iff_norm.mp hz]
      exact mul_le_mul_of_nonneg_right hr (norm_nonneg _)
    obtain ⟨-, -, hb1, hb2⟩ := hball z hzb
    obtain ⟨hu, hMw, hzR⟩ := pocket_circle_inverse c1 HΓ HΦ z hz
    exact hpt z hb1 hb2 hzR hu hMw
  have hampl : ∀ z ∈ sphere (0 : ℂ) ρ, ‖R z‖ ≤ N / ‖z‖ := by
    intro z hz
    obtain ⟨-, -, hb1, hb2⟩ := hamp z hz
    obtain ⟨hu, hMw, hzR⟩ := pocket_circle_inverse c3 HΓ HΦ z hz
    exact hpt z hb1 hb2 hzR hu hMw
  refine ⟨hweak, hampl, ?_, ?_⟩
  · have hz₀ne : z₀ ≠ 0 := norm_pos_iff.mp hz₀pos
    have hbd : ∀ z ∈ sphere z₀ (r * ‖z₀‖), ‖R z‖ ≤ N / ((1 - r) * ‖z₀‖) := by
      intro z hz
      have h1 := (projection_circle_chain hr0 hr1 hN hz₀ne (mem_sphere_iff_norm.mp hz)).1
      exact (hweak z hz).trans (div_le_div_of_nonneg_left hN (by positivity) h1)
    refine (rieszP_le_of_bound (by positivity) hbd).trans (le_of_eq ?_)
    field_simp
  · have hbd : ∀ z ∈ sphere (0 : ℂ) ρ, ‖R z‖ ≤ N / ρ := by
      intro z hz
      have hzn : ‖z‖ = ρ := by
        have := mem_sphere_iff_norm.mp hz
        rwa [sub_zero] at this
      rw [← hzn]; exact hampl z hz
    refine (rieszP_le_of_bound hρpos.le hbd).trans (le_of_eq ?_)
    field_simp

set_option maxHeartbeats 8000000 in
/-- **Proposition `centralprojv4:resolvent` for the constructed family** (equations
`centralprojv4:coupledresolvent` and `centralprojv4:projections`): for fixed `ν ∈ [1/2, 1)`,
`N₀ ≥ N₀*` and `0 < r ≤ 1/4`, for all large `β`, the witness of the pocket data satisfies, with
`N(a) = K(a + 1)¹⁸`, `‖(z - 𝓛)⁻¹‖ ≤ N(a)/|z|` on the weak circle `|z - z₀| = r|z₀|` and on the
amplitude circle `|z| = 2aN₀/ℰ_a`, and the two central Riesz projections satisfy
`‖Π_s‖ ≤ rN(a)/(1 - r)`, `‖Π_amp‖ ≤ N(a)`. -/
theorem centralprojv4_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {ν N₀ r : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) (hr0 : 0 < r) (hr : r ≤ 1 / 4) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
        (Γ Φ : ℂ → Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
        (R : ℂ → ((Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
          (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))))
        (Ps : ℝ) (hPs : 0 < Ps),
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ ∧
        IsResolventOn (commonLin ha hν1 hν2.le P.Vm) (nonEig (commonLin ha hν1 hν2.le P.Vm)) Φ ∧
        IsResolventOn (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
          (P.Rm (ν := ν) (by linarith))) (nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm
          (P.Cm (ν := ν) (by linarith)) (P.Rm (ν := ν) (by linarith)))) R ∧
        PocketCircle ha hν1 hν2.le (by linarith) P Γ Φ
          (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs)
          (pocketZ0 (mZero K K' β ν).2.2.2.1 ν) (r * ‖pocketZ0 (mZero K K' β ν).2.2.2.1 ν‖) 0 0 1 ∧
        PocketCircle ha hν1 hν2.le (by linarith) P Γ Φ
          (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs) 0
          (2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2)) 1 1 (-1) ∧
        (∀ z ∈ sphere (pocketZ0 (mZero K K' β ν).2.2.2.1 ν)
            (r * ‖pocketZ0 (mZero K K' β ν).2.2.2.1 ν‖),
          ‖R z‖ ≤ Kc * ((mZero K K' β ν).2.2.2.1 + 1) ^ 18 / ‖z‖) ∧
        (∀ z ∈ sphere (0 : ℂ)
            (2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2)),
          ‖R z‖ ≤ Kc * ((mZero K K' β ν).2.2.2.1 + 1) ^ 18 / ‖z‖) ∧
        ‖rieszP R (pocketZ0 (mZero K K' β ν).2.2.2.1 ν)
            (r * ‖pocketZ0 (mZero K K' β ν).2.2.2.1 ν‖)‖ ≤
          r * (Kc * ((mZero K K' β ν).2.2.2.1 + 1) ^ 18) / (1 - r) ∧
        ‖rieszP R 0
            (2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2))‖ ≤
          Kc * ((mZero K K' β ν).2.2.2.1 + 1) ^ 18 := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hN₀4 : 4 ≤ N₀ := le_trans four_le_pocketN0 hN₀
  obtain ⟨A, -, hA⟩ := pocket_circles_uniform hν1 hν2 hN₀ hr0 hr
  obtain ⟨A₃, -, hgeo⟩ := pocket_geometry hν1 hν2 hN₀4
  obtain ⟨KN, Cf0, C₁, Cg, hKN, hCf0, hC₁, hCg, β₁, hres⟩ :=
    pocketv4_resolvent_family hF hν1 hν2 (le_refl (4 : ℝ))
  obtain ⟨β₂, hfuel⟩ := fuelcommonv4_family_uniform hF
  refine ⟨cpKfin ν KN Cf0 C₁ Cg, cpKfin_nonneg hKN hCf0 hC₁,
    max (max β₁ β₂) (Real.exp (max (max A A₃) 1)), fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβ₁, hβ₂⟩, hβe⟩ := hβ
  have hβ0 : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβe
  obtain ⟨ha, P, Γ, Φ, R, Ps, hPs, hPE, hPμ, hPF, hμ0, hμE, hratio, hla, HΓ, HΦ, HR, hξ, hredb,
    hlog1, hlogPa, hresb⟩ := hres β hβ₁
  obtain ⟨ha', hEm, KEf, hEK, hcn, H, -, -, -⟩ := hfuel β hβ₂ ν hνI
  obtain ⟨Γ', HΓ', hΓ'd, hΓo, -⟩ := thermal_resolvent_family ha
  obtain ⟨Φ', HΦ', hΦ'd, hΦo, -⟩ := fuel_resolvent_family ha hν1 hν2.le P.Vm
  have hΓd : DifferentiableOn ℂ Γ (nonEig (ouGenLin ha)) :=
    hΓ'd.congr fun z hz => HΓ.eq_of_isResolventOn HΓ' hz
  have hΦd : DifferentiableOn ℂ Φ (nonEig (commonLin ha hν1 hν2.le P.Vm)) :=
    hΦ'd.congr fun z hz => HΦ.eq_of_isResolventOn HΦ' hz
  have hVm : P.Vm.f = fun x => mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 -
      profE K K' β ν (mZero K K' β ν) x := by
    funext x
    show P.μ - P.E x = _
    rw [hPE, hPμ]
  have haA' : max (max A A₃) 1 ≤ (mZero K K' β ν).2.2.2.1 := by
    have h1 : max (max A A₃) 1 ≤ Real.log β := by
      rw [Real.le_log_iff_exp_le hβ0]; exact hβe
    exact h1.trans hla
  have haA : A ≤ (mZero K K' β ν).2.2.2.1 :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) haA'
  have haA₃ : A₃ ≤ (mZero K K' β ν).2.2.2.1 :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) haA'
  have ha1 : 1 ≤ (mZero K K' β ν).2.2.2.1 := le_trans (le_max_right _ _) haA'
  have hΦne : ∀ z : ℂ, -((mZero K K' β ν).2.2.2.1 / 16) ≤ z.re → z ≠ 0 →
      z ∈ nonEig (commonLin ha hν1 hν2.le P.Vm) := fun z h1 h2 =>
    mem_nonEig_commonLin ha hν1 hν2.le H P.Vm hVm h1 h2
  have hΦrank : ∀ ρ : ℝ, 0 < ρ → ρ < (mZero K K' β ν).2.2.2.1 / 16 →
      Module.finrank ℂ (LinearMap.range (rieszP Φ 0 ρ :
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →ₗ[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) = 1 := by
    intro ρ hρ0 hρ
    rw [rieszP_fuel_eq H P.Vm hVm HΦ hρ0 hρ]
    exact finrank_range_commonProj H
  obtain ⟨c1, -, c3⟩ := hA _ ha haA P hμ0 hμE HΓ hΓd hΓo hΦd hΦo hΦne hΦrank
    (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs) hredb
  obtain ⟨hz₀pos, hball, hρpos, -, hamp⟩ := hgeo _ haA₃
  have hKc0 := cpKfin_nonneg (ν := ν) (Cg := Cg) hKN hCf0 hC₁
  have hMw0 : 0 ≤ (3 / 2 + 4 * thrT * thrM) ^ 2 * ((mZero K K' β ν).2.2.2.1 ^ 3 / 2 + 4 * thrM) := by
    have := thrM_nonneg; positivity
  obtain ⟨hweak, hampl, hPis, hPia⟩ := central_circle_bounds hr0 hr c1 c3 HΓ HΦ hz₀pos hball hρpos
    hamp (by positivity) (fun b hb1 hb2 hzR hu hMw =>
      (hresb b hb1 hb2 _ hzR hu hMw).trans (div_le_div_of_nonneg_right
        ((cpNres_log_le ha1 hν2 (by linarith) hlogPa hKN hCf0 hC₁ hMw0).trans
          (cpNfam_le ha1 hν2 hKN hCf0 hC₁ hCg)) (norm_nonneg _)))
  exact ⟨ha, P, Γ, Φ, R, Ps, hPs, hPE, hPμ, hPF, HΓ, HΦ, HR, c1, c3, hweak, hampl, hPis, hPia⟩

end ThermoBlowup
