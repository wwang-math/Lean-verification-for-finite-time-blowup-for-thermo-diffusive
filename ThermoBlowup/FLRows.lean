/-
Copyright (c) 2026. All rights reserved.

# The rows, the bracket column and the norms of Lemma `fixedlowv4:localized`

* `rint_window_le`, `window_rint_le`: the total reaction `∫_0^∞ r ≤ T + P(1 + δ)²C_ρ` from the tails
  and the window (`√r/P` within `δ√V` of `√V`, `∫V ≤ C_ρ`).
* `hs_sr_rows`: `‖√rA‖_HS ≤ κ(∫r)^{1/2}` when the rows of `A` are bounded by `κ`.
* `fl_point_bounds`: at a point `z` with `Re z ≥ -a/16`, `|z| ≥ δa`: the bracket
  `𝒦_z = Γ_z(I - EΦ_z) = B_zΦ_z`, the norms `‖Γ_z‖ ≤ 2/|z|`, `‖Φ_z‖`, `‖𝒦_z‖ ≤ C/|z|`, the rows of
  `Γ_z` and `𝒦_z` (through the form bound of the fuel resolvent and of the frame multiplier) and the
  Hilbert–Schmidt rows `‖√rΓ_z‖_HS`, `‖√r𝒦_z‖_HS ≤ C|z|^{-3/4}(∫r)^{1/2}`, and the bracket column
  `‖𝒦_z√r‖_HS ≤ ‖B_z‖‖Φ_z√r‖_HS`.
-/
import ThermoBlowup.FLAnnulusAt
import ThermoBlowup.GreenTailsHS
import ThermoBlowup.FastOrdinary
import ThermoBlowup.CentralTraceScalar

open MeasureTheory Set Filter Topology Complex
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup

section FLRows

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- **The total reaction through the window**: with the tails `≤ T` and the window integral in the
inner variable `≤ S`, `∫_0^∞ f ≤ T + S/P`. -/
lemma rint_window_le {f : ℝ → ℝ} (hfc : Continuous f) (hf0 : ∀ x, 0 ≤ f x) {P c₀ Z₁ T S : ℝ}
    (hP : 0 < P) (hZ₁ : 0 ≤ Z₁) (hxc : 0 < xof P c₀ (-Z₁))
    (hTi : IntegrableOn f (Ioi 0 ∩ tailSet P c₀ Z₁))
    (hT : ∫ x in Ioi 0 ∩ tailSet P c₀ Z₁, f x ≤ T)
    (hS : ∫ η in (-Z₁)..Z₁, f (xof P c₀ η) ≤ S) :
    IntegrableOn f (Ioi 0) ∧ ∫ x in Ioi 0, f x ≤ T + S / P := by
  set p := xof P c₀ (-Z₁) with hpd
  set q := xof P c₀ Z₁ with hqd
  have hpq : p ≤ q := by
    rw [hpd, hqd]; unfold xof
    have : (-Z₁ - c₀) / P ≤ (Z₁ - c₀) / P := div_le_div_of_nonneg_right (by linarith) hP.le
    linarith
  have hsplit : Ioi (0 : ℝ) = (Ioi 0 ∩ tailSet P c₀ Z₁) ∪ Ioo p q := by
    ext x
    simp only [mem_Ioi, mem_union, mem_inter_iff, tailSet, mem_Iic, mem_Ici, mem_Ioo]
    constructor
    · intro hx
      by_cases h1 : x ≤ p
      · exact Or.inl ⟨hx, Or.inl h1⟩
      · by_cases h2 : q ≤ x
        · exact Or.inl ⟨hx, Or.inr h2⟩
        · exact Or.inr ⟨lt_of_not_ge h1, lt_of_not_ge h2⟩
    · rintro (⟨hx, -⟩ | ⟨h1, -⟩)
      · exact hx
      · linarith
  have hdisj : Disjoint (Ioi 0 ∩ tailSet P c₀ Z₁) (Ioo p q) := by
    rw [Set.disjoint_left]
    rintro x ⟨-, hxt⟩ ⟨h1, h2⟩
    rcases hxt with h | h
    · exact absurd h (not_le.mpr h1)
    · exact absurd h (not_le.mpr h2)
  have hIoo : IntegrableOn f (Ioo p q) := (hfc.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hint : IntegrableOn f (Ioi 0) := by rw [hsplit]; exact hTi.union hIoo
  refine ⟨hint, ?_⟩
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioo hTi hIoo]
  -- the window integral
  have hwin : ∫ x in Ioo p q, f x = (∫ η in (-Z₁)..Z₁, f (xof P c₀ η)) / P := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpq]
    have h := intervalIntegral.integral_comp_div_add (f := f) (a := -Z₁) (b := Z₁) hP.ne'
      (1 - c₀ / P)
    have e1 : ∀ η : ℝ, η / P + (1 - c₀ / P) = xof P c₀ η := fun η => by unfold xof; ring
    have e2 : -Z₁ / P + (1 - c₀ / P) = p := by rw [hpd]; unfold xof; ring
    have e3 : Z₁ / P + (1 - c₀ / P) = q := by rw [hqd]; unfold xof; ring
    simp only [e1, e2, e3, smul_eq_mul] at h
    rw [h]; field_simp; rfl
  rw [hwin]
  have h2 : (∫ η in (-Z₁)..Z₁, f (xof P c₀ η)) / P ≤ S / P :=
    div_le_div_of_nonneg_right hS hP.le
  linarith

/-- **The window reaction**: if `√(ν⁻¹F(x(η)))/P` is within `δ√V` of `√V` on the window, then
`∫_{-Z₁}^{Z₁} ν⁻¹F(x(η))dη ≤ P²(1 + δ)²C_ρ` (`∫V ≤ C_ρ`). -/
lemma window_rint_le {F : ℝ → ℝ} {ν P c₀ Z δ : ℝ} (hP : 0 < P) (hν : 0 < ν) (hFc : Continuous F)
    (hF0 : ∀ x, 0 ≤ F x) (hδ0 : 0 ≤ δ)
    (hw : ∀ η ∈ Icc (-Z) Z, |Real.sqrt (ν⁻¹ * F (xof P c₀ η)) / P - uVec η| ≤ δ * uVec η)
    {Z₁ : ℝ} (hZ₁ : 0 ≤ Z₁) (hZ₁Z : Z₁ ≤ Z) :
    ∫ η in (-Z₁)..Z₁, ν⁻¹ * F (xof P c₀ η) ≤ P ^ 2 * (1 + δ) ^ 2 * Crho := by
  have hpt : ∀ η ∈ Icc (-Z₁) Z₁, ν⁻¹ * F (xof P c₀ η) ≤ P ^ 2 * (1 + δ) ^ 2 * gW η ^ 2 := by
    intro η hη
    have hηZ : η ∈ Icc (-Z) Z := ⟨by linarith [hη.1], by linarith [hη.2]⟩
    have h1 := hw η hηZ
    have hF0' : 0 ≤ ν⁻¹ * F (xof P c₀ η) := mul_nonneg (inv_nonneg.mpr hν.le) (hF0 _)
    have hs : Real.sqrt (ν⁻¹ * F (xof P c₀ η)) / P ≤ (1 + δ) * uVec η := by
      have := (abs_le.mp h1).2; linarith
    have hs' : Real.sqrt (ν⁻¹ * F (xof P c₀ η)) ≤ P * ((1 + δ) * gW η) := by
      rw [div_le_iff₀ hP] at hs
      have hu := uVec_le_gW η
      have h2 : (1 + δ) * uVec η ≤ (1 + δ) * gW η := mul_le_mul_of_nonneg_left hu (by linarith)
      have h3 := mul_le_mul_of_nonneg_right h2 hP.le
      linarith
    have hsq := Real.sq_sqrt hF0'
    have h0 : 0 ≤ Real.sqrt (ν⁻¹ * F (xof P c₀ η)) := Real.sqrt_nonneg _
    have := pow_le_pow_left₀ h0 hs' 2
    rw [hsq] at this
    calc ν⁻¹ * F (xof P c₀ η) ≤ (P * ((1 + δ) * gW η)) ^ 2 := this
      _ = P ^ 2 * (1 + δ) ^ 2 * gW η ^ 2 := by ring
  have hZZ : -Z₁ ≤ Z₁ := by linarith
  have hcF : Continuous fun η => ν⁻¹ * F (xof P c₀ η) :=
    continuous_const.mul (hFc.comp (by unfold xof; fun_prop))
  have hcG : Continuous fun η => P ^ 2 * (1 + δ) ^ 2 * gW η ^ 2 :=
    continuous_const.mul (continuous_gW.pow 2)
  calc ∫ η in (-Z₁)..Z₁, ν⁻¹ * F (xof P c₀ η) ≤ ∫ η in (-Z₁)..Z₁, P ^ 2 * (1 + δ) ^ 2 * gW η ^ 2 :=
        intervalIntegral.integral_mono_on hZZ (hcF.intervalIntegrable _ _)
          (hcG.intervalIntegrable _ _) hpt
    _ = P ^ 2 * (1 + δ) ^ 2 * ∫ η in (-Z₁)..Z₁, gW η ^ 2 := intervalIntegral.integral_const_mul _ _
    _ ≤ P ^ 2 * (1 + δ) ^ 2 * Crho := by
        gcongr; exact integral_gW_sq_le hZ₁

/-- **The Hilbert–Schmidt norm of `√rA` through the rows of `A`**: if `A` maps into the form
domain and `√m(x)(Ag)^(x) = ⟨k_x, g⟩` with `‖k_x‖ ≤ κ`, then `‖√rA‖_HS ≤ κ(∫_0^∞ r)^{1/2}`. -/
theorem hs_sr_rows (ha : 0 < a) (Sr : Mult) (A : 𝓗 →L[ℂ] 𝓗) (hA : ∀ g, A g ∈ formDomain ha)
    {κ R : ℝ} (hκ : 0 ≤ κ)
    (hrow : ∀ x, 0 ≤ x → ∃ k : 𝓗, ‖k‖ ≤ κ ∧ ∀ g, conjRep ha (A g) x = inner ℂ k g)
    (hRi : IntegrableOn (fun x => Sr.f x ^ 2) (Ioi 0)) (hR : ∫ x in Ioi 0, Sr.f x ^ 2 ≤ R) :
    BasisTrace.IsHS (hermiteBasis ha) ((Sr.op : 𝓗 →L[ℂ] 𝓗).comp A) ∧
      BasisTrace.hsNorm (hermiteBasis ha) ((Sr.op : 𝓗 →L[ℂ] 𝓗).comp A) ≤ κ * Real.sqrt R := by
  choose! k hkn hk using hrow
  set J : ℝ → 𝓗 := fun x => ((Sr.f x : ℝ) : ℂ) • k x with hJd
  have hJ : ∀ g, ∀ᵐ y ∂(volume.restrict (Ioi 0)),
      (Real.exp (-(a * y ^ 2) / 4) : ℂ) * (((Sr.op : 𝓗 →L[ℂ] 𝓗).comp A) g : ℝ → ℂ) y =
        inner ℂ (J y) g := by
    intro g
    obtain ⟨-, hrep, -⟩ := ouRep_spec ha (hA g)
    have e2 := Sr.op_ae (μ := ouMeasure a) (A g)
    filter_upwards [ae_restrict_of_ae_ouMeasure (a := a) e2,
      ae_restrict_of_ae_ouMeasure (a := a) hrep, ae_restrict_mem measurableSet_Ioi] with y h2 h3 hy
    rw [ContinuousLinearMap.comp_apply, h2, h3, hJd, inner_smul_left, ← hk y (le_of_lt hy) g,
      Complex.conj_ofReal]
    unfold conjRep
    ring
  have hs := hs_sum_columns ha ((Sr.op : 𝓗 →L[ℂ] 𝓗).comp A) J hJ
  have hR0 : 0 ≤ R := le_trans (setIntegral_nonneg measurableSet_Ioi fun x _ => sq_nonneg _) hR
  have hpt : ∀ y ∈ Ioi (0 : ℝ), ENNReal.ofReal (‖J y‖ ^ 2) ≤ ENNReal.ofReal (κ ^ 2 * Sr.f y ^ 2) := by
    intro y hy
    apply ENNReal.ofReal_le_ofReal
    rw [hJd, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have := pow_le_pow_left₀ (norm_nonneg _) (hkn y (le_of_lt hy)) 2
    nlinarith [sq_nonneg (Sr.f y)]
  have hint : ∫⁻ y in Ioi 0, ENNReal.ofReal (‖J y‖ ^ 2) ≤ ENNReal.ofReal (κ ^ 2 * R) := by
    refine (setLIntegral_mono' measurableSet_Ioi hpt).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hRi.const_mul (κ ^ 2))
      (ae_of_all _ fun y => mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    apply ENNReal.ofReal_le_ofReal
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hR (sq_nonneg _)
  obtain ⟨h1, h2⟩ := isHS_of_sum_le ha ((Sr.op : 𝓗 →L[ℂ] 𝓗).comp A) (by positivity)
    (hs.le.trans hint)
  refine ⟨h1, h2.trans (le_of_eq ?_)⟩
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hκ]


/-- `D(u + v) ≤ 2D(u) + 2D(v)` on the form domain. -/
lemma formNormSq_add_le2 (ha : 0 < a) {u v : 𝓗} (hu : u ∈ formDomain ha)
    (hv : v ∈ formDomain ha) :
    formNormSq ha (u + v) ≤ 2 * formNormSq ha u + 2 * formNormSq ha v := by
  have huv := add_mem_formDomain ha hu hv
  unfold formNormSq
  rw [← tsum_mul_left, ← tsum_mul_left, ← Summable.tsum_add ((show Summable _ from hu).mul_left 2)
    ((show Summable _ from hv).mul_left 2)]
  refine Summable.tsum_le_tsum (fun n => ?_) huv
    (((show Summable _ from hu).mul_left 2).add ((show Summable _ from hv).mul_left 2))
  rw [map_add, lp.coeFn_add, Pi.add_apply]
  have h := add_mem_formDomain.norm_add_sq_le (((hermiteBasis ha).repr u : ℕ → ℂ) n)
    (((hermiteBasis ha).repr v : ℕ → ℂ) n)
  have hn : 0 ≤ 2 * a * n := by have := ha.le; positivity
  nlinarith [mul_le_mul_of_nonneg_left h hn]

variable {ν : ℝ}

set_option maxHeartbeats 4000000 in
/-- **The scalar bounds of Lemma `fixedlowv4:localized` at a point** (`Re z ≥ -a/16`, `|z| ≥ δa`,
`0 ≤ μ ≤ a`): with the bracket `𝒦_z = Γ_z(I - EΦ_z) = B_zΦ_z` (`bracket_frame`), `‖Γ_z‖ ≤ 2/|z|`,
`‖Φ_z‖ ≤ N_φ = (‖P_f‖ + 12‖I - P_f‖)/|z|`, `‖𝒦_z‖ ≤ (9 + 6/δ)N_φ`; the rows give
`‖√rΓ_z‖_HS ≤ (16/|z|³ + 32a/|z|⁴)^{1/4}(∫r)^{1/2}` and
`‖√r𝒦_z‖_HS ≤ (4N²(16D_φ + aN²/2))^{1/4}(∫r)^{1/2}` (`N = (9 + 6/δ)N_φ`,
`D_φ = (6a/5)(‖P_f‖/|z|)² + 260‖I - P_f‖²/(a + |z|)`); and `‖𝒦_z√r‖_HS ≤ (9 + 6/δ)‖Φ_z√r‖_HS`. -/
theorem fl_point_bounds (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm) (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    {z : ℂ} (hzΓ : z ∈ nonEig (ouGenLin ha)) (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm))
    (hz16 : -(a / 16) ≤ z.re) (hz0 : z ≠ 0) {δ : ℝ} (hδ : 0 < δ) (hzδ : δ * a ≤ ‖z‖)
    (hμ0 : 0 ≤ Pr.μ) (hμa : Pr.μ ≤ a)
    {V : ℝ → ℝ} {hV : Measurable V} {KV : ℝ} {hK0 : 0 ≤ KV} {hK : ∀ x, |V x| ≤ KV}
    {μc : ℝ} {Fd : ouDomain ha} {hvec : 𝓗}
    (H : CommonHyp ha hν1 hν2.le V hV hK0 hK μc Fd hvec) (hVm : Pr.Vm.f = V)
    {C₁ : ℝ} (hC₁ : ‖commonProj hvec (Fd : 𝓗)‖ ≤ C₁)
    {R : ℝ} (hRi : IntegrableOn (fun x => (Pr.Sr (ν := ν) (by linarith)).f x ^ 2) (Ioi 0))
    (hR : ∫ x in Ioi 0, (Pr.Sr (ν := ν) (by linarith)).f x ^ 2 ≤ R) :
    ‖Γ z‖ ≤ 2 / ‖z‖ ∧
    ‖Φ z‖ ≤ (C₁ + 12 * (1 + C₁)) / ‖z‖ ∧
    ‖(Γ z).comp (1 - (Pr.ME.op : 𝓗 →L[ℂ] 𝓗).comp (Φ z))‖ ≤
      (9 + 6 / δ) * ((C₁ + 12 * (1 + C₁)) / ‖z‖) ∧
    (BasisTrace.IsHS (hermiteBasis ha)
        (((Pr.Sr (ν := ν) (by linarith)).op : 𝓗 →L[ℂ] 𝓗).comp (Γ z)) ∧
      BasisTrace.hsNorm (hermiteBasis ha)
        (((Pr.Sr (ν := ν) (by linarith)).op : 𝓗 →L[ℂ] 𝓗).comp (Γ z)) ≤
        Real.sqrt (Real.sqrt (16 / ‖z‖ ^ 3 + 32 * a / ‖z‖ ^ 4)) * Real.sqrt R) ∧
    (BasisTrace.IsHS (hermiteBasis ha)
        (((Pr.Sr (ν := ν) (by linarith)).op : 𝓗 →L[ℂ] 𝓗).comp
          ((Γ z).comp (1 - (Pr.ME.op : 𝓗 →L[ℂ] 𝓗).comp (Φ z)))) ∧
      BasisTrace.hsNorm (hermiteBasis ha)
        (((Pr.Sr (ν := ν) (by linarith)).op : 𝓗 →L[ℂ] 𝓗).comp
          ((Γ z).comp (1 - (Pr.ME.op : 𝓗 →L[ℂ] 𝓗).comp (Φ z)))) ≤
        Real.sqrt (Real.sqrt (4 * ((9 + 6 / δ) * ((C₁ + 12 * (1 + C₁)) / ‖z‖)) ^ 2 *
          (16 * (2 * (3 * a / 5) * (C₁ / ‖z‖) ^ 2 + 2 * (130 * (1 + C₁) ^ 2 / (a + ‖z‖))) +
            a / 2 * ((9 + 6 / δ) * ((C₁ + 12 * (1 + C₁)) / ‖z‖)) ^ 2))) * Real.sqrt R) ∧
    (BasisTrace.IsHS (hermiteBasis ha)
        ((Φ z).comp ((Pr.Sr (ν := ν) (by linarith)).op : 𝓗 →L[ℂ] 𝓗)) →
      BasisTrace.IsHS (hermiteBasis ha)
        (((Γ z).comp (1 - (Pr.ME.op : 𝓗 →L[ℂ] 𝓗).comp (Φ z))).comp
          ((Pr.Sr (ν := ν) (by linarith)).op : 𝓗 →L[ℂ] 𝓗)) ∧
      BasisTrace.hsNorm (hermiteBasis ha)
        (((Γ z).comp (1 - (Pr.ME.op : 𝓗 →L[ℂ] 𝓗).comp (Φ z))).comp
          ((Pr.Sr (ν := ν) (by linarith)).op : 𝓗 →L[ℂ] 𝓗)) ≤
        (9 + 6 / δ) * BasisTrace.hsNorm (hermiteBasis ha)
          ((Φ z).comp ((Pr.Sr (ν := ν) (by linarith)).op : 𝓗 →L[ℂ] 𝓗))) := by
  have hν0 : 0 < ν := by linarith
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hz8 : -(a / 8) ≤ z.re := by linarith
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans hC₁
  set Sr := Pr.Sr hν0 with hSrd
  set 𝒦 := (Γ z).comp (1 - (Pr.ME.op : 𝓗 →L[ℂ] 𝓗).comp (Φ z)) with h𝒦d
  -- the frame multiplier
  obtain ⟨hz0', -, -, hΓnorm, hBnorm, hBform⟩ := framev4_lemma (z := z) (ν := ν) (μ := Pr.μ) ha
    hδ hν1 hν2.le hμ0 hμa hz8 hzδ
  set Bz := frameB ha hz8 hz0 ν Pr.μ with hBzd
  have hΓeq : Γ z = freeResolvent ha hz8 hz0 := resolvent_eq_freeResolvent ha HΓ hzΓ hz8 hz0
  have hK : ∀ g, 𝒦 g = Bz (Φ z g) := by
    intro g
    rw [h𝒦d, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply, ContinuousLinearMap.comp_apply, hΓeq]
    exact bracket_frame Pr ha hν1 hν2.le hz8 hz0 (Φ z) (HΦ.mem z hzΦ) (HΦ.right z hzΦ) g
  have hKop : 𝒦 = Bz.comp (Φ z) := by ext1 g; rw [hK]; rfl
  -- the scalar norms
  have hΓn : ‖Γ z‖ ≤ 2 / ‖z‖ := by
    rw [hΓeq, le_div_iff₀ hzn, mul_comm]; exact norm_freeResolvent_le ha hz8 hz0
  have hr : ‖ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (Fd : 𝓗)‖ ≤ 1 + C₁ :=
    (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le hC₁)
  have hΦn : ‖Φ z‖ ≤ (C₁ + 12 * (1 + C₁)) / ‖z‖ := by
    refine (fuel_opNorm_le H Pr.Vm hVm HΦ hzΦ hz0 hz16).trans ?_
    exact div_le_div_of_nonneg_right (add_le_add hC₁ (mul_le_mul_of_nonneg_left hr (by norm_num)))
      hzn.le
  set Nφ := (C₁ + 12 * (1 + C₁)) / ‖z‖ with hNφd
  have hNφ0 : 0 ≤ Nφ := by positivity
  have hB0 : 0 ≤ 9 + 6 / δ := by positivity
  have hBn : ‖Bz‖ ≤ 9 + 6 / δ := hBnorm
  have hKn : ‖𝒦‖ ≤ (9 + 6 / δ) * Nφ := by
    rw [hKop]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hBn hΦn (norm_nonneg _) hB0)
  -- the form bound of the fuel resolvent
  have hΦf : ∀ g, Φ z g ∈ formDomain ha := fun g =>
    mem_formDomain_of_ouDomain ha ⟨_, HΦ.mem z hzΦ g⟩
  set Dφ := 2 * (3 * a / 5) * (C₁ / ‖z‖) ^ 2 + 2 * (130 * (1 + C₁) ^ 2 / (a + ‖z‖)) with hDφd
  have hDφ0 : 0 ≤ Dφ := by positivity
  have hΦD : ∀ g, formNormSq ha (Φ z g) ≤ Dφ * ‖g‖ ^ 2 := by
    intro g
    rw [fuel_resolvent_eq H Pr.Vm hVm HΦ hzΦ hz0 hz16, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply]
    have hP : commonProj hvec (Fd : 𝓗) g ∈ formDomain ha := by
      rw [commonProj_apply]
      exact mem_formDomain_of_ouDomain ha ⟨_, (ouDomain ha).smul_mem _ Fd.2⟩
    have hPs : z⁻¹ • commonProj hvec (Fd : 𝓗) g ∈ formDomain ha := by
      rw [commonProj_apply, smul_smul]
      exact mem_formDomain_of_ouDomain ha ⟨_, (ouDomain ha).smul_mem _ Fd.2⟩
    have hRm : H.regRes z hz16 g ∈ formDomain ha :=
      mem_formDomain_of_ouDomain ha ⟨_, (H.regRes_spec z hz16 g).1⟩
    refine (formNormSq_add_le2 ha hPs hRm).trans ?_
    have h1 : formNormSq ha (z⁻¹ • commonProj hvec (Fd : 𝓗) g) ≤
        3 * a / 5 * (C₁ / ‖z‖) ^ 2 * ‖g‖ ^ 2 := by
      rw [formNormSq_smul, norm_inv]
      have h2 := H.formNormSq_proj_le g
      have h3 : ‖commonProj hvec (Fd : 𝓗) g‖ ≤ C₁ * ‖g‖ :=
        ((commonProj hvec (Fd : 𝓗)).le_opNorm g).trans (mul_le_mul_of_nonneg_right hC₁
          (norm_nonneg _))
      have h4 : ‖commonProj hvec (Fd : 𝓗) g‖ ^ 2 ≤ (C₁ * ‖g‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h3 2
      calc ‖z‖⁻¹ ^ 2 * formNormSq ha (commonProj hvec (Fd : 𝓗) g)
          ≤ ‖z‖⁻¹ ^ 2 * (3 * a / 5 * (C₁ * ‖g‖) ^ 2) :=
            mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h4 (by positivity)))
              (by positivity)
        _ = 3 * a / 5 * (C₁ / ‖z‖) ^ 2 * ‖g‖ ^ 2 := by field_simp
    have h5 : formNormSq ha (H.regRes z hz16 g) ≤ 130 * (1 + C₁) ^ 2 / (a + ‖z‖) * ‖g‖ ^ 2 := by
      refine (H.regRes_energy z hz16 g).trans ?_
      have h6 : ‖g - commonProj hvec (Fd : 𝓗) g‖ ≤ (1 + C₁) * ‖g‖ := by
        have e : g - commonProj hvec (Fd : 𝓗) g =
            (ContinuousLinearMap.id ℂ 𝓗 - commonProj hvec (Fd : 𝓗)) g := rfl
        rw [e]
        exact (ContinuousLinearMap.le_opNorm _ g).trans (mul_le_mul_of_nonneg_right hr
          (norm_nonneg _))
      have h7 := pow_le_pow_left₀ (norm_nonneg _) h6 2
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
      calc 130 * ‖g - commonProj hvec (Fd : 𝓗) g‖ ^ 2 ≤ 130 * ((1 + C₁) * ‖g‖) ^ 2 := by gcongr
        _ = 130 * (1 + C₁) ^ 2 * ‖g‖ ^ 2 := by ring
    rw [hDφd]
    nlinarith [h1, h5]
  -- the rows of `Γ_z`
  have hΓrow : ∀ x, 0 ≤ x → ∃ k : 𝓗,
      ‖k‖ ≤ Real.sqrt (Real.sqrt (16 / ‖z‖ ^ 3 + 32 * a / ‖z‖ ^ 4)) ∧
        ∀ g, conjRep ha (Γ z g) x = inner ℂ k g := by
    intro x hx
    obtain ⟨k, hk4, hkg⟩ := freeResolvent_kernel_row ha hz8 hz0 hx
    refine ⟨k, ?_, fun g => by rw [hΓeq]; exact hkg g⟩
    have hk4' : (‖k‖ ^ 2) ^ 2 ≤ 16 / ‖z‖ ^ 3 + 32 * a / ‖z‖ ^ 4 := by
      rw [← pow_mul]; exact hk4
    have h1 : ‖k‖ ^ 2 ≤ Real.sqrt (16 / ‖z‖ ^ 3 + 32 * a / ‖z‖ ^ 4) :=
      Real.le_sqrt_of_sq_le hk4'
    exact Real.le_sqrt_of_sq_le h1
  have hΓf : ∀ g, Γ z g ∈ formDomain ha := fun g =>
    mem_formDomain_of_ouDomain ha ⟨_, HΓ.mem z hzΓ g⟩
  have hrowsΓ := hs_sr_rows ha Sr (Γ z) hΓf (by positivity) hΓrow hRi hR
  -- the rows of `𝒦_z`
  set N := (9 + 6 / δ) * Nφ with hNd
  have hN0 : 0 ≤ N := by positivity
  set C4 := 4 * N ^ 2 * (16 * Dφ + a / 2 * N ^ 2) with hC4d
  have hC40 : 0 ≤ C4 := by positivity
  have h𝒦f : ∀ g, 𝒦 g ∈ formDomain ha := fun g => by
    rw [hK]; exact (hBform _ (hΦf g)).1
  have h𝒦row : ∀ x, 0 ≤ x → ∃ k : 𝓗, ‖k‖ ≤ Real.sqrt (Real.sqrt C4) ∧
      ∀ g, conjRep ha (𝒦 g) x = inner ℂ k g := by
    intro x hx
    obtain ⟨k, hk4, hkg⟩ := point_kernel_row ha 𝒦 h𝒦f hx hC40 (fun g => by
      have hp := conjRep_pow_four_le_form ha (h𝒦f g) hx
      have hKg : ‖𝒦 g‖ ≤ N * ‖g‖ :=
        (𝒦.le_opNorm g).trans (mul_le_mul_of_nonneg_right hKn (norm_nonneg _))
      have hKD : formNormSq ha (𝒦 g) ≤ 16 * Dφ * ‖g‖ ^ 2 := by
        rw [hK]
        refine (hBform _ (hΦf g)).2.trans ?_
        have := hΦD g
        nlinarith
      have hKg2 : ‖𝒦 g‖ ^ 2 ≤ N ^ 2 * ‖g‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hKg 2
        rw [mul_pow] at this; exact this
      have hD0 := formNormSq_nonneg' ha (𝒦 g)
      calc ‖conjRep ha (𝒦 g) x‖ ^ 4 ≤ 4 * ‖𝒦 g‖ ^ 2 * (formNormSq ha (𝒦 g) + a / 2 * ‖𝒦 g‖ ^ 2) := hp
        _ ≤ 4 * (N ^ 2 * ‖g‖ ^ 2) * (16 * Dφ * ‖g‖ ^ 2 + a / 2 * (N ^ 2 * ‖g‖ ^ 2)) := by
            gcongr
        _ = C4 * ‖g‖ ^ 4 := by rw [hC4d]; ring)
    refine ⟨k, ?_, hkg⟩
    have hk4' : (‖k‖ ^ 2) ^ 2 ≤ C4 := by rw [← pow_mul]; exact hk4
    exact Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le hk4')
  have hrows𝒦 := hs_sr_rows ha Sr 𝒦 h𝒦f (by positivity) h𝒦row hRi hR
  refine ⟨hΓn, hΦn, hKn, hrowsΓ, hrows𝒦, fun hΦS => ?_⟩
  -- the column `𝒦√r = B_z(Φ_z√r)`
  have e : 𝒦.comp (Sr.op : 𝓗 →L[ℂ] 𝓗) = Bz * (Φ z).comp (Sr.op : 𝓗 →L[ℂ] 𝓗) := by
    rw [hKop]; rfl
  obtain ⟨h1, h2⟩ := BasisTrace.IsHS.mul_left (hermiteBasis ha) Bz hΦS
  rw [e]
  exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right hBn (BasisTrace.hsNorm_nonneg _ _))⟩

end FLRows

end ThermoBlowup
