/-
Copyright (c) 2026. All rights reserved.

# The localized fuel column as an operator (Lemma `centralprojv4:fuelcolumn`)

The column `Φ_z√r` is bounded on the Gaussian space with a bound that does not see the pole of
`Φ_z` at `0`: for a strip source the localized column bound `column_strip` applies; for a source
vanishing on `[-Z₁, Z₁]` the adjoint point bound of `Φ_z` and the tail mass of `r` give
`‖Φ_z√rU⁻¹h‖ ≤ C_f√T‖h‖` (`pair_point_tail`); a continuous cutoff splits every compactly
supported source, and density (`opNorm_le_of_Cc_vec`) gives the operator bounds
`‖Φ_z√r‖ ≤ Q₁√colFac + C_f√T` and `‖⟨h₁, Φ_z√r·⟩‖ ≤ C₁⁻¹Q₁momFac + C_f√T` (`column_full`).
-/
import ThermoBlowup.CPColumnRes
import ThermoBlowup.RedTailsL1

open MeasureTheory Set Filter Topology Complex
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup

local notation "L2R" => Lp ℂ 2 (volume : Measure ℝ)

set_option maxHeartbeats 1000000 in
/-- **Density for operators out of `L²(ℝ)`**: a bound on the compactly supported continuous
functions bounds the operator norm. -/
theorem opNorm_le_of_Cc_vec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : L2R →L[ℂ] E} {C R₀ : ℝ} (hC : 0 ≤ C)
    (h : ∀ R, R₀ ≤ R → ∀ (g : ℝ → ℂ) (hg : Continuous g)
      (hgs : ∀ t, t ∉ Icc (-R) R → g t = 0), ‖T (toL2 hg hgs)‖ ≤ C * ‖toL2 hg hgs‖) :
    ‖T‖ ≤ C := by
  set D : Set L2R := {F | ∃ R, R₀ ≤ R ∧ ∃ (f : ℝ → ℂ) (hf : Continuous f)
    (hfs : ∀ t, t ∉ Icc (-R) R → f t = 0), F = toL2 hf hfs} with hD
  have hDd : Dense D := by
    rw [Metric.dense_iff]
    intro F r hr
    obtain ⟨g, hgc, hgL, hgcont, -⟩ := MemLp.exists_hasCompactSupport_eLpNorm_sub_le
      ENNReal.ofNat_ne_top (Lp.memLp F) (ε := ENNReal.ofReal (r / 2)) (by
        rw [Ne, ENNReal.ofReal_eq_zero, not_le]; linarith)
    obtain ⟨R₁, -, hR₁⟩ := exists_Icc_of_hasCompactSupport hgc
    set R := max R₀ R₁ with hRd
    have hgs : ∀ t, t ∉ Icc (-R) R → g t = 0 := by
      intro t ht
      apply hR₁
      intro hm
      apply ht
      exact ⟨by linarith [hm.1, le_max_right R₀ R₁], by linarith [hm.2, le_max_right R₀ R₁]⟩
    refine ⟨toL2 hgcont hgs, ?_, ⟨R, le_max_left _ _, g, hgcont, hgs, rfl⟩⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have e1 : ‖toL2 hgcont hgs - F‖ = (eLpNorm ((F : ℝ → ℂ) - g) 2 volume).toReal := by
      rw [Lp.norm_def, eLpNorm_sub_comm]
      congr 1
      apply eLpNorm_congr_ae
      filter_upwards [Lp.coeFn_sub (toL2 hgcont hgs) F, toL2_ae hgcont hgs] with x h1 h2
      rw [h1, Pi.sub_apply, h2, Pi.sub_apply]
    rw [e1]
    have := ENNReal.toReal_le_of_le_ofReal (by linarith) hgL
    linarith
  have hS : IsClosed {F : L2R | ‖T F‖ ≤ C * ‖F‖} :=
    isClosed_le (continuous_norm.comp T.continuous) (continuous_const.mul continuous_norm)
  have hDS : D ⊆ {F : L2R | ‖T F‖ ≤ C * ‖F‖} := by
    rintro F ⟨R, hR, f, hf, hfs, rfl⟩
    exact h R hR f hf hfs
  have hall : ∀ F : L2R, ‖T F‖ ≤ C * ‖F‖ := by
    intro F
    have h1 := hS.closure_subset_iff.mpr hDS
    rw [hDd.closure_eq] at h1
    exact h1 (mem_univ F)
  exact ContinuousLinearMap.opNorm_le_bound _ hC hall

/-- `‖A‖ ≤ ‖AU⁻¹‖` for a unitary `U`. -/
lemma opNorm_le_comp_symm {H H' E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : H ≃ₗᵢ[ℂ] H') (A : H →L[ℂ] E) :
    ‖A‖ ≤ ‖A.comp (U.symm.toContinuousLinearEquiv : H' →L[ℂ] H)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  have e : A x = A.comp (U.symm.toContinuousLinearEquiv : H' →L[ℂ] H) (U x) := by
    simp
  rw [e]
  refine ((A.comp (U.symm.toContinuousLinearEquiv : H' →L[ℂ] H)).le_opNorm (U x)).trans ?_
  rw [LinearIsometryEquiv.norm_map]

section ColumnFull

variable {a ν P c₀ Z δ M Qinf ch εE : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

lemma colQ_eq (a ν P c₀ Z δ M Qinf ch εE Hn : ℝ) :
    colQ a ν P c₀ Z δ M Qinf ch εE Hn = colQ a ν P c₀ Z δ M Qinf ch εE 1 * Hn := by
  unfold colQ; ring

lemma colQ_nonneg {μ : ℝ} {z : ℂ} {E F : ℝ → ℝ} (B : BlockHyp a ν μ P c₀ Z δ M Qinf ch εE z E F) :
    0 ≤ colQ a ν P c₀ Z δ M Qinf ch εE 1 := by
  unfold colQ
  have := fuelD_nonneg B
  have := B.hν0
  have := B.hZ0
  positivity

lemma colFac_nonneg {xc xZ : ℝ} (ha : 0 < a) (hxcZ : xc ≤ xZ) (hxZ : 0 < xZ) (lam : ℂ) (T : ℝ)
    (hsc : 0 ≤ a * xc ^ 2 / (2 * ν)) :
    0 ≤ colFac a ν xc xZ lam T := by
  unfold colFac
  have := ouW_pos a xc
  have := Real.pi_pos
  have : 0 ≤ xZ - xc := by linarith
  positivity

lemma momFac_nonneg {xc xZ T : ℝ} (ha : 0 < a) (hxcZ : xc ≤ xZ) (hxZ : 0 < xZ) (hT : 0 ≤ T) :
    0 ≤ momFac a ν xc xZ T := by
  unfold momFac
  have : 0 ≤ xZ - xc := by linarith
  have := Real.pi_pos
  positivity

set_option maxHeartbeats 4000000 in
/-- **Lemma `centralprojv4:fuelcolumn`** (operator form): `‖Φ_z√r‖ ≤ Q₁√colFac + C_f√T` and
`‖⟨h₁, Φ_z√r·⟩‖ ≤ C₁⁻¹Q₁momFac + C_f√T`. -/
theorem column_full (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm) (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    {z : ℂ} (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm))
    (B : BlockHyp a ν Pr.μ P c₀ Z δ M Qinf ch εE z Pr.E Pr.F)
    {εc L : ℝ} (hEcold : ∀ x ∈ Icc 0 (xof P c₀ (-Z)), Pr.E x ≤ εc)
    (hzL : ‖z - (Pr.μ : ℂ)‖ ≤ L)
    (hAc : ν⁻¹ * εc * xof P c₀ (-Z) * Real.exp (2 * (1 + 2 * (a + L + εc))) *
      (1 + (M + 2 * a)) * Real.exp (a * xof P c₀ (-Z) ^ 2 / (2 * ν)) ≤ 1 / 2)
    (hb : ‖(z - Pr.μ) / (2 * a)‖ ≤ 1 / 4)
    (hw : 16 * ‖(z - Pr.μ) / (2 * a)‖ *
      kumW ((z - Pr.μ) / (2 * a)) (a * xof P c₀ (-Z) ^ 2 / (2 * ν)) ≤ 1)
    (hB : 4 ≤ ‖(z - Pr.μ) / (2 * a)‖ * kumG (a * xof P c₀ (-Z) ^ 2 / (2 * ν)))
    (hsX : 12 ≤ a * xof P c₀ (-Z) ^ 2 / (2 * ν))
    (hs3 : 2 * (7 * (672 * Real.exp 6 + 12) + 12) ≤ (a * xof P c₀ (-Z) ^ 2 / (2 * ν)) ^ 3)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθa : 8 * θ ≤ a)
    (hre : ∀ x ∈ Ici (xof P c₀ Z),
      0 ≤ (z - Pr.μ).re + ((2 * a * θ - 4 * ν * θ ^ 2) * x ^ 2 - 2 * ν * θ))
    {Z₁ T Cf : ℝ} (hZ₁ : 0 ≤ Z₁) (hZ₁Z : Z₁ + 1 ≤ Z)
    (hTi : IntegrableOn (fun x => ν⁻¹ * Pr.F x) (Ioi 0 ∩ tailSet P c₀ Z₁))
    (hT : ∫ x in Ioi 0 ∩ tailSet P c₀ Z₁, ν⁻¹ * Pr.F x ≤ T) (hCf0 : 0 ≤ Cf)
    (hΦadj : ∀ g, ContinuousLinearMap.adjoint (Φ z) g ∈ formDomain ha ∧
      ∀ y, 0 ≤ y → ‖conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) y‖ ≤ Cf * ‖g‖) :
    ‖(Φ z).comp ((Pr.Sr B.hν0).op : 𝓗 →L[ℂ] 𝓗)‖ ≤
      colQ a ν P c₀ Z δ M Qinf ch εE 1 * Real.sqrt (colFac a ν (xof P c₀ (-Z)) (xof P c₀ Z)
        (z - Pr.μ) (coldT a L εc (coldDelta a ν M L εc (xof P c₀ (-Z))))) +
        Cf * Real.sqrt T ∧
    ‖(innerSL ℂ (hermiteBasis ha 1 : 𝓗)).comp ((Φ z).comp ((Pr.Sr B.hν0).op : 𝓗 →L[ℂ] 𝓗))‖ ≤
      (hermC a 1)⁻¹ * (colQ a ν P c₀ Z δ M Qinf ch εE 1 * momFac a ν (xof P c₀ (-Z))
        (xof P c₀ Z) (coldT a L εc (coldDelta a ν M L εc (xof P c₀ (-Z))))) +
        Cf * Real.sqrt T := by
  have hν := B.hν0
  have hP0 := B.hP0
  have hZ0 := B.hZ0
  set Sr := Pr.Sr hν with hSrd
  set U := gaugeU (a := a) (c₀ := c₀) hP0 with hUd
  set xc := xof P c₀ (-Z) with hxcd
  set xZ := xof P c₀ Z with hxZd
  set Tc := coldT a L εc (coldDelta a ν M L εc xc) with hTcd
  set Q₁ := colQ a ν P c₀ Z δ M Qinf ch εE 1 with hQ₁d
  set cF := colFac a ν xc xZ (z - Pr.μ) Tc with hcFd
  set mF := momFac a ν xc xZ Tc with hmFd
  have hxc0 : 0 < xc := B.xc_pos
  have hxZ1 : 1 ≤ xZ := B.xZ_ge
  have hxcZ : xc ≤ xZ := B.xof_mono (by linarith)
  have hQ₁0 : 0 ≤ Q₁ := colQ_nonneg B
  have hcF0 : 0 ≤ cF := colFac_nonneg ha hxcZ (by linarith) _ _ (by linarith)
  have hεc0 : 0 ≤ εc := (B.hE0 0).trans (hEcold 0 ⟨le_rfl, hxc0.le⟩)
  have hM0 : 0 ≤ M := by linarith [B.hM]
  have hL0 : 0 ≤ L := (norm_nonneg _).trans hzL
  have hTc0 : 0 ≤ Tc := coldT_nonneg ha.le hL0 hεc0
    (by unfold coldDelta; have := hxc0.le; positivity)
  have hmF0 : 0 ≤ mF := momFac_nonneg ha hxcZ (by linarith) hTc0
  have hsT := Real.sqrt_nonneg T
  have hC1 : 0 ≤ (hermC a 1)⁻¹ := inv_nonneg.mpr (hermC_pos ha 1).le
  -- the tail data
  have hxZ12 : 1 / 2 ≤ xof P c₀ (-Z₁) := le_trans B.xc_ge (B.xof_mono (by linarith))
  have hSr0 : ∀ x, 0 ≤ Sr.f x := fun x => Real.sqrt_nonneg _
  have hSq : ∀ x, Sr.f x ^ 2 = ν⁻¹ * Pr.F x := fun x => by
    show Real.sqrt (ν⁻¹ * Pr.F x) ^ 2 = _
    rw [Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hν.le) (Pr.hF0 x))]
  have hTi' : IntegrableOn (fun x => Sr.f x ^ 2) (Ioi 0 ∩ tailSet P c₀ Z₁) := by
    simp only [hSq]; exact hTi
  have hT' : ∫ x in Ioi 0 ∩ tailSet P c₀ Z₁, Sr.f x ^ 2 ≤ T := by
    simp only [hSq]; exact hT
  set A : 𝓗 →L[ℂ] 𝓗 := (Φ z).comp (Sr.op : 𝓗 →L[ℂ] 𝓗) with hAd
  set AU : L2R →L[ℂ] 𝓗 := A.comp (U.symm.toContinuousLinearEquiv : L2R →L[ℂ] 𝓗) with hAUd
  have hAU : ∀ G : L2R, AU G = Φ z (Sr.op (U.symm G)) := fun G => rfl
  -- the tail bound
  have htail : ∀ (h : ℝ → ℂ) (hh : Continuous h) {p q : ℝ} (hhs : ∀ t, t ∉ Icc p q → h t = 0),
      (∀ t ∈ Icc (-Z₁) Z₁, h t = 0) → ‖AU (toL2 hh hhs)‖ ≤ Cf * Real.sqrt T * ‖toL2 hh hhs‖ := by
    intro h hh p q hhs hh0
    set w := AU (toL2 hh hhs) with hwd
    have hpair := pair_point_tail (c₀ := c₀) ha hP0 Sr hSr0 hxZ12 hTi' hT' (hΦadj w).1
      (hΦadj w).2 hh hhs hh0
    have e : ⟪ContinuousLinearMap.adjoint (Φ z) w, (Sr.op (U.symm (toL2 hh hhs)) : 𝓗)⟫_ℂ =
        ⟪w, w⟫_ℂ := by
      rw [ContinuousLinearMap.adjoint_inner_left]; rfl
    rw [e, inner_self_eq_norm_sq_to_K] at hpair
    simp only [norm_pow, RCLike.norm_ofReal, Complex.norm_real, abs_norm, Real.norm_eq_abs]
      at hpair
    rcases (norm_nonneg w).eq_or_lt with h0 | h0
    · rw [← h0]; exact mul_nonneg (mul_nonneg hCf0 hsT) (norm_nonneg _)
    · have : ‖w‖ * ‖w‖ ≤ (Cf * Real.sqrt T * ‖toL2 hh hhs‖) * ‖w‖ := by
        rw [← sq]; nlinarith
      exact le_of_mul_le_mul_right this h0
  -- the cutoff split of a compactly supported source
  have hsplit : ∀ R, Z ≤ R → ∀ (g : ℝ → ℂ) (hg : Continuous g)
      (hgs : ∀ t, t ∉ Icc (-R) R → g t = 0),
      ‖AU (toL2 hg hgs)‖ ≤ (Q₁ * Real.sqrt cF + Cf * Real.sqrt T) * ‖toL2 hg hgs‖ ∧
      ‖⟪(hermiteBasis ha 1 : 𝓗), AU (toL2 hg hgs)⟫_ℂ‖ ≤
        ((hermC a 1)⁻¹ * (Q₁ * mF) + Cf * Real.sqrt T) * ‖toL2 hg hgs‖ := by
    intro R hR g hg hgs
    have hRR : -R ≤ R := by linarith
    have hχc : Continuous (cutχ Z₁) := continuous_cutχ Z₁
    have hχ1 : ∀ t, ‖((cutχ Z₁ t : ℝ) : ℂ)‖ ≤ 1 := fun t => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cutχ_nonneg _ _)]
      exact cutχ_le_one _ _
    have hχ2 : ∀ t, ‖((1 - cutχ Z₁ t : ℝ) : ℂ)‖ ≤ 1 := fun t => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [cutχ_le_one Z₁ t])]
      linarith [cutχ_nonneg Z₁ t]
    have hout : ∀ t, t ∉ Icc (-Z) Z → Z₁ + 1 ≤ |t| := fun t ht => by
      by_contra hlt
      push_neg at hlt
      apply ht
      constructor <;> linarith [neg_abs_le t, le_abs_self t]
    set g₁ : ℝ → ℂ := fun t => ((cutχ Z₁ t : ℝ) : ℂ) * g t with hg₁d
    set g₂ : ℝ → ℂ := fun t => ((1 - cutχ Z₁ t : ℝ) : ℂ) * g t with hg₂d
    have hg₁c : Continuous g₁ := (Complex.continuous_ofReal.comp hχc).mul hg
    have hg₂c : Continuous g₂ := (Complex.continuous_ofReal.comp (continuous_const.sub hχc)).mul hg
    have hg₁s : ∀ t, t ∉ Icc (-R) R → g₁ t = 0 := fun t ht => by
      simp only [hg₁d]; rw [hgs t ht, mul_zero]
    have hg₂s : ∀ t, t ∉ Icc (-R) R → g₂ t = 0 := fun t ht => by
      simp only [hg₂d]; rw [hgs t ht, mul_zero]
    have hg₁Z : ∀ t, t ∉ Icc (-Z) Z → g₁ t = 0 := fun t ht => by
      simp only [hg₁d]; rw [cutχ_eq_zero (hout t ht), Complex.ofReal_zero, zero_mul]
    have hg₂0 : ∀ t ∈ Icc (-Z₁) Z₁, g₂ t = 0 := fun t ht => by
      simp only [hg₂d]
      rw [cutχ_eq_one (abs_le.mpr ⟨ht.1, ht.2⟩), sub_self, Complex.ofReal_zero, zero_mul]
    have hG : toL2 hg hgs = toL2 hg₁c hg₁s + toL2 hg₂c hg₂s :=
      toL2_split hg hgs hg₁c hg₁s hg₂c hg₂s fun t => by
        simp only [hg₁d, hg₂d]; push_cast; ring
    have hn₁ : ‖toL2 hg₁c hg₁s‖ ≤ ‖toL2 hg hgs‖ := norm_toL2_le_of hRR hg₁c hg₁s hg hgs fun t => by
      simp only [hg₁d]; rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 t)
    have hn₂ : ‖toL2 hg₂c hg₂s‖ ≤ ‖toL2 hg hgs‖ := norm_toL2_le_of hRR hg₂c hg₂s hg hgs fun t => by
      simp only [hg₂d]; rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hχ2 t)
    -- the strip part
    have hstrip := column_strip Pr ha hν1 hν2 HΦ hzΦ B hEcold hzL hAc hb hw hB hsX hs3 hθ0 hθa hre
      hg₁c hg₁Z
    have he₁ : toL2 hg₁c hg₁s = toL2 hg₁c hg₁Z := toL2_eq_of_supp hg₁c hg₁s hg₁Z
    rw [← he₁, colQ_eq] at hstrip
    obtain ⟨hs1, hs2⟩ := hstrip
    have hs1' : ‖AU (toL2 hg₁c hg₁s)‖ ≤ Q₁ * Real.sqrt cF * ‖toL2 hg hgs‖ := by
      rw [hAU]
      have h1 : ‖Φ z (Sr.op (U.symm (toL2 hg₁c hg₁s)))‖ ≤ Q₁ * ‖toL2 hg₁c hg₁s‖ * Real.sqrt cF := by
        have h2 := Real.sqrt_le_sqrt hs1
        rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq
          (mul_nonneg hQ₁0 (norm_nonneg _))] at h2
        exact h2
      calc ‖Φ z (Sr.op (U.symm (toL2 hg₁c hg₁s)))‖ ≤ Q₁ * ‖toL2 hg₁c hg₁s‖ * Real.sqrt cF := h1
        _ ≤ Q₁ * ‖toL2 hg hgs‖ * Real.sqrt cF := by gcongr
        _ = Q₁ * Real.sqrt cF * ‖toL2 hg hgs‖ := by ring
    have hs2' : ‖⟪(hermiteBasis ha 1 : 𝓗), AU (toL2 hg₁c hg₁s)⟫_ℂ‖ ≤
        (hermC a 1)⁻¹ * (Q₁ * mF) * ‖toL2 hg hgs‖ := by
      rw [hAU]
      refine hs2.trans ?_
      calc (hermC a 1)⁻¹ * (Q₁ * ‖toL2 hg₁c hg₁s‖ * mF)
          ≤ (hermC a 1)⁻¹ * (Q₁ * ‖toL2 hg hgs‖ * mF) := by gcongr
        _ = (hermC a 1)⁻¹ * (Q₁ * mF) * ‖toL2 hg hgs‖ := by ring
    -- the tail part
    have ht := htail g₂ hg₂c hg₂s hg₂0
    have ht' : ‖AU (toL2 hg₂c hg₂s)‖ ≤ Cf * Real.sqrt T * ‖toL2 hg hgs‖ :=
      ht.trans (mul_le_mul_of_nonneg_left hn₂ (mul_nonneg hCf0 hsT))
    have hh1n : ‖(hermiteBasis ha 1 : 𝓗)‖ = 1 := (hermiteBasis ha).orthonormal.1 1
    have hsum : AU (toL2 hg hgs) = AU (toL2 hg₁c hg₁s) + AU (toL2 hg₂c hg₂s) := by
      rw [hG, map_add]
    refine ⟨?_, ?_⟩
    · rw [hsum]
      refine (norm_add_le _ _).trans ?_
      have := add_le_add hs1' ht'
      linarith
    · rw [hsum, inner_add_right]
      refine (norm_add_le _ _).trans ?_
      have h3 : ‖⟪(hermiteBasis ha 1 : 𝓗), AU (toL2 hg₂c hg₂s)⟫_ℂ‖ ≤
          Cf * Real.sqrt T * ‖toL2 hg hgs‖ := by
        refine (norm_inner_le_norm _ _).trans ?_
        rw [hh1n, one_mul]; exact ht'
      have := add_le_add hs2' h3
      linarith
  refine ⟨?_, ?_⟩
  · refine (opNorm_le_comp_symm U A).trans ?_
    exact opNorm_le_of_Cc_vec (R₀ := Z) (by positivity) fun R hR g hg hgs => (hsplit R hR g hg hgs).1
  · refine (opNorm_le_comp_symm U _).trans ?_
    refine opNorm_le_of_Cc_vec (R₀ := Z) (by positivity) fun R hR g hg hgs => ?_
    have h := (hsplit R hR g hg hgs).2
    have e : ((innerSL ℂ (hermiteBasis ha 1 : 𝓗)).comp A).comp
        (U.symm.toContinuousLinearEquiv : L2R →L[ℂ] 𝓗) (toL2 hg hgs) =
        ⟪(hermiteBasis ha 1 : 𝓗), AU (toL2 hg hgs)⟫_ℂ := rfl
    rw [e]; exact h

end ColumnFull

end ThermoBlowup
