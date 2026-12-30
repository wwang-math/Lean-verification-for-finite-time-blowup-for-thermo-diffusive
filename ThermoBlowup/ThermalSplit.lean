/-
# The thermal pole decomposition and the scalar resolvent bounds on the low regions

For the Neumann Ornstein–Uhlenbeck operator `A = 𝒜₁` on `𝓗 = L²((0, ∞), e^{-ax²/2})` with spectrum
`{0, -2a, -4a, …}`, the free resolvent splits as `Γ_z = P_t/z + R_t(z)` on `0 < |z| ≤ a/2`, with
`P_t` the orthogonal projection onto the constants, `‖R_t(z)‖ ≤ 1/a`, and `R_t` holomorphic on
`|z| < a/2` (`R_t' = -R_t²`). Together with Theorem `fuelcommonv4:resolvent` this gives, for the
constructed family, the common-space scalar decompositions with uniform bounds used in Lemma
`pocketv4:kernels`, and the scalar resolvent bounds `‖R_z‖ ≤ C/a` on the low annulus of Lemma
`lowv4:kernels`.
-/
import ThermoBlowup.CoupledOp

open Real MeasureTheory Set Filter Topology Asymptotics

namespace ThermoBlowup

section Thermal

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- The coefficients of the thermal projection `P_t` (onto `h₀ = const`). -/
noncomputable def tProjDiag (n : ℕ) : ℂ := if n = 0 then 1 else 0

lemma tProjDiag_le (n : ℕ) : ‖tProjDiag n‖ ≤ 1 := by
  unfold tProjDiag; split_ifs <;> simp

/-- **The thermal residue** `P_t`, the orthogonal projection onto the constants. -/
noncomputable def thermProj (ha : 0 < a) : 𝓗 →L[ℂ] 𝓗 :=
  hermOp ha (lpDiag tProjDiag 1 zero_le_one tProjDiag_le)

lemma norm_thermProj_le (ha : 0 < a) : ‖thermProj ha‖ ≤ 1 :=
  (norm_hermOp_le ha _).trans (lpDiag_norm_le _ _ _ _)

/-- The coefficients of the regular thermal part `R_t(z)` (`0` at `n = 0`; `(z + 2an)⁻¹` for
`n ≥ 1`, set to `0` off `|z| ≤ a/2`). -/
noncomputable def tRegDiag (a : ℝ) (z : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else if ‖z‖ ≤ a / 2 then resCoeff a z n else 0

lemma tRegDiag_le (ha : 0 < a) (z : ℂ) (n : ℕ) : ‖tRegDiag a z n‖ ≤ 1 / a := by
  unfold tRegDiag
  split_ifs with h0 hz
  · simp [ha.le]
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr h0
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    refine (resCoeff_le_small ha hz hn).trans ?_
    rw [one_div]; exact inv_anti₀ ha (by nlinarith)
  · simp [ha.le]

/-- **The regular thermal part** `R_t(z) = Γ_z(I - P_t)`. -/
noncomputable def thermReg (ha : 0 < a) (z : ℂ) : 𝓗 →L[ℂ] 𝓗 :=
  hermOp ha (lpDiag (tRegDiag a z) (1 / a) (by positivity) (tRegDiag_le ha z))

lemma norm_thermReg_le (ha : 0 < a) (z : ℂ) : ‖thermReg ha z‖ ≤ 1 / a :=
  (norm_hermOp_le ha _).trans (lpDiag_norm_le _ _ _ _)

lemma repr_thermReg (ha : 0 < a) (z : ℂ) (u : 𝓗) (n : ℕ) :
    ((hermiteBasis ha).repr (thermReg ha z u) : ℕ → ℂ) n =
      tRegDiag a z n * ((hermiteBasis ha).repr u : ℕ → ℂ) n := by
  rw [thermReg, repr_hermOp, lpDiag_apply]

lemma repr_thermProj (ha : 0 < a) (u : 𝓗) (n : ℕ) :
    ((hermiteBasis ha).repr (thermProj ha u) : ℕ → ℂ) n =
      tProjDiag n * ((hermiteBasis ha).repr u : ℕ → ℂ) n := by
  rw [thermProj, repr_hermOp, lpDiag_apply]

/-- **The thermal pole decomposition** `Γ_z = P_t/z + R_t(z)` for `0 < |z| ≤ a/2`. -/
theorem freeResolvent_split (ha : 0 < a) {z : ℂ} (hz : -(a / 8) ≤ z.re) (hz0 : z ≠ 0)
    (hzs : ‖z‖ ≤ a / 2) : freeResolvent ha hz hz0 = z⁻¹ • thermProj ha + thermReg ha z := by
  ext u : 1
  apply (hermiteBasis ha).repr.injective; apply lp.ext; funext n
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, map_add, map_smul,
    lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, repr_freeResolvent, repr_thermProj,
    repr_thermReg, smul_eq_mul]
  unfold tProjDiag tRegDiag resCoeff
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp
  · have h0 : n ≠ 0 := hpos.ne'
    simp [h0, hzs]

/-- **The thermal resolvent identity** `R_t(z) - R_t(w) = (w - z)R_t(z)R_t(w)` on `|z|, |w| ≤ a/2`. -/
theorem thermReg_identity (ha : 0 < a) {z w : ℂ} (hz : ‖z‖ ≤ a / 2) (hw : ‖w‖ ≤ a / 2) :
    thermReg ha z - thermReg ha w = (w - z) • (thermReg ha z * thermReg ha w) := by
  ext u : 1
  apply (hermiteBasis ha).repr.injective; apply lp.ext; funext n
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply, map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply,
    Pi.smul_apply, repr_thermReg, smul_eq_mul]
  unfold tRegDiag
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp
  · have h0 : n ≠ 0 := hpos.ne'
    simp only [h0, if_false, hz, hw, if_true]
    have h1 := resCoeff_mul_small ha hz hpos
    have h2 := resCoeff_mul_small ha hw hpos
    linear_combination (((hermiteBasis ha).repr u : ℕ → ℂ) n) *
      (resCoeff a w n * h1 - resCoeff a z n * h2)

/-- The regular thermal parts commute (they are diagonal). -/
lemma thermReg_comm (ha : 0 < a) (z w : ℂ) :
    thermReg ha z * thermReg ha w = thermReg ha w * thermReg ha z := by
  ext u : 1
  apply (hermiteBasis ha).repr.injective; apply lp.ext; funext n
  simp only [ContinuousLinearMap.mul_apply, repr_thermReg]
  ring

/-- **`R_t` is holomorphic on `|z| < a/2`**, with `R_t' = -R_t²`. -/
theorem hasDerivAt_thermReg (ha : 0 < a) {z : ℂ} (hz : ‖z‖ < a / 2) :
    HasDerivAt (thermReg ha) (-(thermReg ha z * thermReg ha z)) z := by
  rw [hasDerivAt_iff_isLittleO]
  set C := 1 / a with hC
  have hmem : Metric.ball (0 : ℂ) (a / 2) ∈ 𝓝 z :=
    Metric.isOpen_ball.mem_nhds (by rwa [Metric.mem_ball, dist_zero_right])
  have hO : (fun w => thermReg ha w - thermReg ha z - (w - z) • (-(thermReg ha z * thermReg ha z)))
      =O[𝓝 z] (fun w => ‖w - z‖ ^ 2) := by
    refine IsBigO.of_bound (C ^ 3) ?_
    filter_upwards [hmem] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hid := thermReg_identity ha hz.le hw.le
    set Rw := thermReg ha w
    set Rz := thermReg ha z
    have hid' : Rw - Rz = (z - w) • (Rz * Rw) := by
      rw [thermReg_identity ha hw.le hz.le, thermReg_comm ha w z]
    have hid2 : Rw = Rz + (z - w) • (Rz * Rw) := by rw [← hid']; abel
    have hcomm' : ∀ (c : ℂ) (A B : 𝓗 →L[ℂ] 𝓗), A * (c • B) = c • (A * B) := by
      intro c A B; ext g : 1
      simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply, map_smul]
    have h2 : Rz * Rw = Rz * Rz + (z - w) • (Rz * Rz * Rw) := by
      conv_lhs => rw [hid2]
      rw [mul_add, hcomm', ← mul_assoc]
    have e : Rw - Rz - (w - z) • (-(Rz * Rz)) = ((w - z) ^ 2) • (Rz * Rz * Rw) := by
      rw [hid', h2]; module
    have hnn : ‖‖w - z‖ ^ 2‖ = ‖w - z‖ ^ 2 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [e, norm_smul, norm_pow, hnn]
    have hb1 : ‖Rz‖ ≤ C := norm_thermReg_le ha z
    have hb2 : ‖Rw‖ ≤ C := norm_thermReg_le ha w
    have hC0 : 0 ≤ C := by positivity
    have h3 : ‖Rz * Rz * Rw‖ ≤ C ^ 3 := by
      calc ‖Rz * Rz * Rw‖ ≤ ‖Rz * Rz‖ * ‖Rw‖ := norm_mul_le _ _
        _ ≤ (‖Rz‖ * ‖Rz‖) * ‖Rw‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (C * C) * C := mul_le_mul (mul_le_mul hb1 hb1 (norm_nonneg _) hC0) hb2
            (norm_nonneg _) (by positivity)
        _ = C ^ 3 := by ring
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  exact hO.trans_isLittleO (isLittleO_pow_sub_sub z one_lt_two)

end Thermal

/-! ### The scalar decompositions for the constructed family -/

section Family

variable {K K' : ℝ → ℝ → ℝ}

/-- **The common-space scalar decompositions for the constructed family** (the input of Lemma
`pocketv4:kernels`): for every large `β`, uniformly in `ν ∈ [1/2, 1]`, with `C₁ = √(12N)` and
`C₂ = 12(1 + C₁)`: `Φ_z = P_f/z + R_f(z)` and `Γ_z = P_t/z + R_t(z)` for `0 < |z| ≤ a/16`,
`‖P_f‖ ≤ C₁`, `‖P_t‖ ≤ 1`, `‖R_f(z)‖ ≤ C₂/a`, `‖R_t(z)‖ ≤ 1/a`, and both regular parts are
holomorphic on `|z| < a/16`. -/
theorem pocketv4_scalar_family (hF : ColdFamily K K') :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν (hν : ν ∈ Icc (1 / 2 : ℝ) 1),
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (hEm : Measurable (profE K K' β ν (mZero K K' β ν)))
        (KE : ℝ) (hEK : ∀ x, profE K K' β ν (mZero K K' β ν) x ≤ KE)
        (hcn : ClassicalNeumann (asmF K K' β ν (mZero K K' β ν))
          (asmF' K K' β ν (mZero K K' β ν)) (profF2 K K' β ν (mZero K K' β ν)))
        (H : CommonHyp ha hν.1 hν.2
          (fun x => mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 -
            profE K K' β ν (mZero K K' β ν) x)
          (measurable_const.sub hEm) (fuel_K_nonneg (profE_nonneg K K' β ν _) hEK)
          (fuel_V_bound (profE_nonneg K K' β ν _) hEK)
          (mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1)
          ⟨hcn.toH ha, hcn.mem_ouDomain ha⟩ (nullH ha hν.1 hν.2 hcn)),
        H.Conclusions ∧
        ‖commonProj (nullH ha hν.1 hν.2 hcn) (hcn.toH ha)‖ ≤ √(12 * resN) ∧
        ‖thermProj ha‖ ≤ 1 ∧
        (∀ z : ℂ, ‖z‖ ≤ (mZero K K' β ν).2.2.2.1 / 16 →
          ‖H.Rm z‖ ≤ 12 * (1 + √(12 * resN)) / (mZero K K' β ν).2.2.2.1 ∧
          ‖thermReg ha z‖ ≤ 1 / (mZero K K' β ν).2.2.2.1) ∧
        (∀ z : ℂ, ‖z‖ < (mZero K K' β ν).2.2.2.1 / 16 →
          HasDerivAt H.Rm (-(H.Rm z * H.Rm z)) z ∧
          HasDerivAt (thermReg ha) (-(thermReg ha z * thermReg ha z)) z) ∧
        ∀ (z : ℂ) (hz : -((mZero K K' β ν).2.2.2.1 / 8) ≤ z.re) (hz0 : z ≠ 0),
          ‖z‖ ≤ (mZero K K' β ν).2.2.2.1 / 16 →
          freeResolvent ha hz hz0 = z⁻¹ • thermProj ha + thermReg ha z := by
  obtain ⟨β₀, h⟩ := fuelcommonv4_family_uniform hF
  refine ⟨β₀, fun β hβ ν hν => ?_⟩
  obtain ⟨ha, hEm, KE, hEK, hcn, H, hC, hP, hR⟩ := h β hβ ν hν
  set a := (mZero K K' β ν).2.2.2.1 with hadef
  have hre : ∀ z : ℂ, ‖z‖ ≤ a / 16 → -(a / 16) ≤ z.re := fun z hz => by
    have := Complex.abs_re_le_norm z
    rw [abs_le] at this; linarith [this.1]
  refine ⟨ha, hEm, KE, hEK, hcn, H, hC, hP, norm_thermProj_le ha, fun z hz => ⟨?_, ?_⟩,
    fun z hz => ⟨?_, ?_⟩, fun z hz hz0 hzs => ?_⟩
  · refine (hR z (hre z hz)).trans ?_
    have h1 : 0 ≤ 12 * (1 + √(12 * resN)) := by positivity
    exact div_le_div_of_nonneg_left h1 ha (by linarith [norm_nonneg z])
  · exact norm_thermReg_le ha z
  · have hre' : -(a / 16) < z.re := by
      have := Complex.abs_re_le_norm z
      rw [abs_le] at this; linarith [this.1]
    exact hC.2.2.2.1 z hre'
  · exact hasDerivAt_thermReg ha (by linarith)
  · exact freeResolvent_split ha hz hz0 (by linarith)

lemma ne_zero_of_le_norm {c : ℝ} {z : ℂ} (hc : 0 < c) (h : c ≤ ‖z‖) : z ≠ 0 := by
  intro h0; rw [h0, norm_zero] at h; linarith

/-- **The scalar resolvent bounds on the low annulus** (the input of Lemma `lowv4:kernels`): for
the constructed family at every large `β`, uniformly in `ν ∈ [1/2, 1]`, on
`Re z ≥ -a/16`, `|z| ≥ ρa`: `‖Γ_z‖ ≤ 2/(ρa)` and the fuel inverse `Φ_z = P_f/z + R_f(z)` has
`‖Φ_z‖ ≤ (C₁/ρ + C₂)/a`. -/
theorem lowv4_scalar_bounds_family (hF : ColdFamily K K') {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν (hν : ν ∈ Icc (1 / 2 : ℝ) 1),
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (hEm : Measurable (profE K K' β ν (mZero K K' β ν)))
        (KE : ℝ) (hEK : ∀ x, profE K K' β ν (mZero K K' β ν) x ≤ KE)
        (hcn : ClassicalNeumann (asmF K K' β ν (mZero K K' β ν))
          (asmF' K K' β ν (mZero K K' β ν)) (profF2 K K' β ν (mZero K K' β ν)))
        (H : CommonHyp ha hν.1 hν.2
          (fun x => mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 -
            profE K K' β ν (mZero K K' β ν) x)
          (measurable_const.sub hEm) (fuel_K_nonneg (profE_nonneg K K' β ν _) hEK)
          (fuel_V_bound (profE_nonneg K K' β ν _) hEK)
          (mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1)
          ⟨hcn.toH ha, hcn.mem_ouDomain ha⟩ (nullH ha hν.1 hν.2 hcn)),
        H.Conclusions ∧
        ∀ (z : ℂ) (hz : -((mZero K K' β ν).2.2.2.1 / 16) ≤ z.re)
          (hzρ : ρ * (mZero K K' β ν).2.2.2.1 ≤ ‖z‖),
          ‖freeResolvent ha (by linarith) (ne_zero_of_le_norm (mul_pos hρ ha) hzρ)‖ ≤
              2 / (ρ * (mZero K K' β ν).2.2.2.1) ∧
          ‖z⁻¹ • commonProj (nullH ha hν.1 hν.2 hcn) (hcn.toH ha) + H.Rm z‖ ≤
            (√(12 * resN) / ρ + 12 * (1 + √(12 * resN))) / (mZero K K' β ν).2.2.2.1 := by
  obtain ⟨β₀, h⟩ := fuelcommonv4_family_uniform hF
  refine ⟨β₀, fun β hβ ν hν => ?_⟩
  obtain ⟨ha, hEm, KE, hEK, hcn, H, hC, hP, hR⟩ := h β hβ ν hν
  set a := (mZero K K' β ν).2.2.2.1 with hadef
  refine ⟨ha, hEm, KE, hEK, hcn, H, hC, fun z hz hzρ => ⟨?_, ?_⟩⟩
  · have h1 := norm_freeResolvent_le ha (by linarith : -(a / 8) ≤ z.re)
      (ne_zero_of_le_norm (mul_pos hρ ha) hzρ)
    have hρa : 0 < ρ * a := by positivity
    rw [le_div_iff₀ hρa]
    calc _ ≤ ‖freeResolvent ha (by linarith : -(a / 8) ≤ z.re)
            (ne_zero_of_le_norm (mul_pos hρ ha) hzρ)‖ * ‖z‖ :=
          mul_le_mul_of_nonneg_left hzρ (norm_nonneg _)
      _ = ‖z‖ * ‖freeResolvent ha (by linarith : -(a / 8) ≤ z.re)
            (ne_zero_of_le_norm (mul_pos hρ ha) hzρ)‖ := by ring
      _ ≤ 2 := h1
  · have hρa : 0 < ρ * a := by positivity
    have hP' : ‖z⁻¹ • commonProj (nullH ha hν.1 hν.2 hcn) (hcn.toH ha)‖ ≤ √(12 * resN) / ρ / a := by
      rw [norm_smul, norm_inv]
      calc ‖z‖⁻¹ * ‖commonProj (nullH ha hν.1 hν.2 hcn) (hcn.toH ha)‖ ≤
            (ρ * a)⁻¹ * √(12 * resN) :=
            mul_le_mul (inv_anti₀ hρa hzρ) hP (norm_nonneg _) (by positivity)
        _ = √(12 * resN) / ρ / a := by field_simp
    have hR' : ‖H.Rm z‖ ≤ 12 * (1 + √(12 * resN)) / a := by
      refine (hR z hz).trans ?_
      exact div_le_div_of_nonneg_left (by positivity) ha (by linarith [norm_nonneg z])
    calc _ ≤ ‖z⁻¹ • commonProj (nullH ha hν.1 hν.2 hcn) (hcn.toH ha)‖ + ‖H.Rm z‖ := norm_add_le _ _
      _ ≤ √(12 * resN) / ρ / a + 12 * (1 + √(12 * resN)) / a := add_le_add hP' hR'
      _ = (√(12 * resN) / ρ + 12 * (1 + √(12 * resN))) / a := by ring

/-- **The coupled linearization of the constructed family**: for every large `β`, uniformly in
`ν ∈ [1/2, 1]`, the reaction data `E = e^w` and `F = e^wf` of the profile at the matching zero
(bounded, nonnegative, continuous; `F = e^wf(x₊) ≤ 100νP²`) form a `CoupledProfile` with `μ = μ_K(a, z)`, so
Corollary `lowv4:coupled-spectrum` (`lowv4_coupled_spectrum`) applies to its coupled operator. -/
theorem coupledProfile_family (hF : ColdFamily K K') :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∃ P : CoupledProfile,
      P.E = profE K K' β ν (mZero K K' β ν) ∧
      (∀ x, 0 ≤ x → P.F x =
        profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) x) ∧
      P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
      (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
        asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
      Continuous P.E ∧ Continuous P.F ∧
      ∀ x, P.F x ≤ 100 * ν * Pstar (mZero K K' β ν).2.2.2.1 ^ 2 := by
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  obtain ⟨Cf, -, βF, hFa⟩ := Fa_family hF
  obtain ⟨βe, -, henv⟩ := core_envelope_family hF
  obtain ⟨βr, hr⟩ := react_sup_family hF
  obtain ⟨βI, hI⟩ := input_facts hF
  obtain ⟨βN, hN⟩ := mZero_neumann hF
  refine ⟨max (max (max βZ βA) (max βF βe)) (max (max βr βI) (max βN 16400)), ?_⟩
  intro β hβ ν hν
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβZ, hβA⟩, hβF, hβe⟩, ⟨hβr, hβI⟩, hβN, hβ16⟩ := hβ
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν hν
  obtain ⟨ha, hEc, KE, hEK, hcn, -, hpos, -, -⟩ :=
    profile_data_at hν (hA β hβA ν hν _ hy hy0) (hI β hβI ν hν) hy hβ16
      (fun x hx => ((henv β hβe ν hν).2 x hx).2) (fun x hx => ((hFa β hβF ν hν).1 x hx).1)
      (hr β hβr ν hν) (hN β hβN ν hν).1
  have hfc : Continuous (fun x => asmF K K' β ν (mZero K K' β ν) (max x 0)) :=
    hcn.cont0.comp_continuous (continuous_id.max continuous_const) (fun x => mem_Ici.mpr (le_max_right _ _))
  refine ⟨⟨profE K K' β ν (mZero K K' β ν),
    fun x => profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0),
    mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1, hEc.measurable,
    (hEc.mul hfc).measurable, KE, 100 * ν * Pstar (mZero K K' β ν).2.2.2.1 ^ 2,
    profE_nonneg K K' β ν _, hEK,
    fun x => mul_nonneg (profE_nonneg K K' β ν _ x) (hpos _ (le_max_right _ _)).le,
    fun x => ?_⟩, rfl, fun x hx => ?_, rfl, fun x => rfl, hEc, hEc.mul hfc, fun x => ?_⟩
  · show exp (asmW K K' β ν (mZero K K' β ν) (max x 0)) *
      asmF K K' β ν (mZero K K' β ν) (max x 0) ≤ _
    exact hr β hβr ν hν (max x 0) (le_max_right _ _)
  · show profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0) = _
    rw [max_eq_left hx]
  · show exp (asmW K K' β ν (mZero K K' β ν) (max x 0)) *
      asmF K K' β ν (mZero K K' β ν) (max x 0) ≤ _
    exact hr β hβr ν hν (max x 0) (le_max_right _ _)

end Family

end ThermoBlowup
