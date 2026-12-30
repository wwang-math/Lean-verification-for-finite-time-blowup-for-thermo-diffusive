/-
Copyright (c) 2026. All rights reserved.

# Shared Round 10 operator-level definitions (`ThermoBlowup.R10`)

Operator-level definitions shared across Round 10 tracks (Track B burning rows, Track C central
space / static pinned gain, Track D dynamic statements, Track W/K second wave), faithfully
matching the paper's formulas and reusing the existing snapshot objects (`CoupledProfile`,
`CoupledProfile.SE`, `ouMeasure`, `ouRep`, `formDomain`, `ouDomain`, `xof`, `innerC0`,
`innerTheta`, `HighCoeffStated.pinRaw`):

* `obsStrip`: the logarithmic observation strip `I_M = {x ≥ 0 : |c₀ + P(x - 1)| ≤ M log P}`
  (paper lines 4244, 11176).
* `pairFormDomain`, `stripSup`, `y0Norm`: the observation norm
  `‖U‖_{Y₀} = sup_{I_M} |U| + a^{-1/4} ‖√E U_u‖_X` on `X²` (paper lines 4245, 11178).
* `burnSource`: the burning source `C_r : X →L[ℂ] X²`, `C_r h = (-√E h, ν⁻¹ √E h)`
  (paper lines 4241, 11171).
* `toLpOU`, `refCol`: the reference column `F_a = (-x f', -x w' - 2)` in `X²` (paper line 4260).
* `pinRawC`, `pinRawX`, `pinNormDenom`, `pinX`, `pinRawCLM`, `pinCLM`: the raw pin functional
  `ℓ_raw U = d₀⁻¹ ∫₀^∞ ω(c₀ + P(x - 1)) U_v(x) dx` and normalized pin `ℓ = ℓ_raw / ℓ_raw F_a` on
  `X²` via the continuous representative `ouRep`, together with its continuous linear extension on
  `X²` agreeing with `pinX` on `formDomain` (paper lines 4263–4267).
* `pinProj`, `filterK`, `filterW`, `filterV`, `filterTriple`, `y0C2Norm`: the pinned projection
  `Q_p U = U - (ℓ U) F_a`, the filtered triple
  `k_z = (P/(z+P)) ℓ U`, `W_z = U - k_z F_a`, `v_z = z k_z`, and the sum norm on `Y₀ × ℂ²`
  (paper lines 4433–4439, 11460–11467, 11522, 11571–11577).
* `PreparedLow`: the prepared source unit ball of Section `prelowv4` (paper equation
  `prelowv4:inputs`, lines 11544–11551).
-/
import ThermoBlowup.HighCoeffStated
import ThermoBlowup.BurnLowEnergy

open MeasureTheory Set Filter Topology Complex Metric
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup.R10

/-! ### Logarithmic observation strip `I_M` -/

section ObsStrip

/-- The logarithmic observation strip `I_M = {x ≥ 0 : |c₀ + P(x - 1)| ≤ M log P}`
(paper lines 4244, 11176). -/
noncomputable def obsStrip (P M : ℝ) : Set ℝ :=
  {x : ℝ | 0 ≤ x ∧ |innerC0 + P * (x - 1)| ≤ M * Real.log P}

lemma obsStrip_subset_Ici (P M : ℝ) : obsStrip P M ⊆ Ici (0 : ℝ) :=
  fun _ hx => hx.1

lemma obsStrip_mono {P M₁ M₂ : ℝ} (hP : 1 ≤ P) (hM : M₁ ≤ M₂) :
    obsStrip P M₁ ⊆ obsStrip P M₂ := fun _ hx =>
  ⟨hx.1, hx.2.trans (mul_le_mul_of_nonneg_right hM (Real.log_nonneg hP))⟩

lemma mem_obsStrip_xof {P M η : ℝ} (hP : 0 < P) (hx0 : 0 ≤ xof P innerC0 η)
    (hη : |η| ≤ M * Real.log P) : xof P innerC0 η ∈ obsStrip P M := by
  refine ⟨hx0, ?_⟩
  have h1 : innerC0 + P * (xof P innerC0 η - 1) = η := by
    unfold xof; field_simp; ring
  rwa [h1]

lemma mem_obsStrip_iff_eta {P M x : ℝ} (hP : 0 < P) :
    x ∈ obsStrip P M ↔ 0 ≤ x ∧ ∃ η : ℝ, |η| ≤ M * Real.log P ∧ x = xof P innerC0 η := by
  constructor
  · intro hx
    refine ⟨hx.1, innerC0 + P * (x - 1), hx.2, ?_⟩
    unfold xof; field_simp; ring
  · rintro ⟨hx0, η, hη, rfl⟩
    exact mem_obsStrip_xof hP hx0 hη

lemma obsStrip_eq_Icc {P M : ℝ} (hP : 0 < P) :
    obsStrip P M =
      Icc (max 0 (xof P innerC0 (-(M * Real.log P)))) (xof P innerC0 (M * Real.log P)) := by
  ext x
  simp only [obsStrip, Set.mem_ofPred_eq, mem_Icc, max_le_iff, abs_le, xof]
  constructor
  · rintro ⟨hx0, hlo, hhi⟩
    refine ⟨⟨hx0, ?_⟩, ?_⟩
    · have h1 : (-(M * Real.log P) - innerC0) / P ≤ x - 1 := by
        rw [div_le_iff₀ hP]; linarith
      linarith
    · have h2 : x - 1 ≤ (M * Real.log P - innerC0) / P := by
        rw [le_div_iff₀ hP]; linarith
      linarith
  · rintro ⟨⟨hx0, hlo⟩, hhi⟩
    refine ⟨hx0, ?_, ?_⟩
    · have h1 : (-(M * Real.log P) - innerC0) / P ≤ x - 1 := by linarith
      rw [div_le_iff₀ hP] at h1; linarith
    · have h2 : x - 1 ≤ (M * Real.log P - innerC0) / P := by linarith
      rw [le_div_iff₀ hP] at h2; linarith

lemma obsStrip_isCompact {P M : ℝ} (hP : 0 < P) : IsCompact (obsStrip P M) := by
  rw [obsStrip_eq_Icc hP]
  exact isCompact_Icc

lemma obsStrip_nonempty {P M : ℝ} (hP1 : 1 ≤ P) (hM : 0 ≤ M) (hc : innerC0 ≤ P) :
    (obsStrip P M).Nonempty := by
  have hP0 : 0 < P := lt_of_lt_of_le one_pos hP1
  refine ⟨xof P innerC0 0, mem_obsStrip_xof hP0 ?_ ?_⟩
  · unfold xof
    have h1 : -(1 : ℝ) ≤ (0 - innerC0) / P := by
      rw [le_div_iff₀ hP0]; linarith
    linarith
  · rw [abs_zero]
    exact mul_nonneg hM (Real.log_nonneg hP1)

end ObsStrip

/-! ### Observation norm `Y₀` on `X²` -/

section Y0Norm

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- Membership of both components of `U ∈ X²` in the Dirichlet form domain `formDomain ha`,
where the continuous representatives `(ouRep ha U.1, ouRep ha U.2)` are genuine. -/
def pairFormDomain (ha : 0 < a) (U : 𝓗 × 𝓗) : Prop :=
  U.1 ∈ formDomain ha ∧ U.2 ∈ formDomain ha

lemma pairFormDomain.of_ouDomain {ha : 0 < a} {U : 𝓗 × 𝓗}
    (hU : U ∈ (ouDomain ha).prod (ouDomain ha)) : pairFormDomain ha U :=
  ⟨mem_formDomain_of_ouDomain ha ⟨U.1, (Submodule.mem_prod.mp hU).1⟩,
   mem_formDomain_of_ouDomain ha ⟨U.2, (Submodule.mem_prod.mp hU).2⟩⟩

lemma pairFormDomain.zero (ha : 0 < a) : pairFormDomain ha (0 : 𝓗 × 𝓗) :=
  pairFormDomain.of_ouDomain (zero_mem _)

lemma pairFormDomain.add {ha : 0 < a} {U V : 𝓗 × 𝓗}
    (hU : pairFormDomain ha U) (hV : pairFormDomain ha V) :
    pairFormDomain ha (U + V) :=
  ⟨add_mem_formDomain ha hU.1 hV.1, add_mem_formDomain ha hU.2 hV.2⟩

lemma pairFormDomain.smul {ha : 0 < a} (c : ℂ) {U : 𝓗 × 𝓗} (hU : pairFormDomain ha U) :
    pairFormDomain ha (c • U) :=
  ⟨smul_mem_formDomain ha c hU.1, smul_mem_formDomain ha c hU.2⟩

lemma pairFormDomain.neg {ha : 0 < a} {U : 𝓗 × 𝓗} (hU : pairFormDomain ha U) :
    pairFormDomain ha (-U) := by
  have h := hU.smul (-1 : ℂ)
  rwa [neg_one_smul] at h

lemma pairFormDomain.sub {ha : 0 < a} {U V : 𝓗 × 𝓗}
    (hU : pairFormDomain ha U) (hV : pairFormDomain ha V) :
    pairFormDomain ha (U - V) := by
  rw [sub_eq_add_neg]
  exact hU.add hV.neg

/-- Pointwise supremum `sup_{x ∈ I_M} |U(x)|` of the continuous representatives
`(ouRep ha U.1, ouRep ha U.2)` of `U ∈ X²` on `I_M = obsStrip P M` (using the product norm
`‖(z₁, z₂)‖ = max ‖z₁‖ ‖z₂‖` on `ℂ²`). -/
noncomputable def stripSup (ha : 0 < a) (P M : ℝ) (U : 𝓗 × 𝓗) : ℝ :=
  sSup ((fun x => ‖(ouRep ha U.1 x, ouRep ha U.2 x)‖) '' obsStrip P M)

/-- The observation norm `‖U‖_{Y₀} = sup_{I_M} |U| + a^{-1/4} ‖√E U_u‖_X` on `X²`
(paper lines 4245, 11178). Meaningful on `pairFormDomain ha` where `ouRep` is the continuous
representative. -/
noncomputable def y0Norm (ha : 0 < a) (Pr : CoupledProfile) (P M : ℝ) (U : 𝓗 × 𝓗) : ℝ :=
  stripSup ha P M U +
    a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) U.1‖

lemma stripSup_bddAbove {ha : 0 < a} {P M : ℝ} (hP : 0 < P) {U : 𝓗 × 𝓗}
    (hU : pairFormDomain ha U) :
    BddAbove ((fun x => ‖(ouRep ha U.1 x, ouRep ha U.2 x)‖) '' obsStrip P M) := by
  have hc1 : ContinuousOn (ouRep ha U.1) (obsStrip P M) :=
    (ouRep_spec ha hU.1).1.mono (obsStrip_subset_Ici P M)
  have hc2 : ContinuousOn (ouRep ha U.2) (obsStrip P M) :=
    (ouRep_spec ha hU.2).1.mono (obsStrip_subset_Ici P M)
  exact ((obsStrip_isCompact hP).image_of_continuousOn (hc1.prodMk hc2).norm).bddAbove

lemma stripSup_nonneg (ha : 0 < a) (P M : ℝ) (U : 𝓗 × 𝓗) : 0 ≤ stripSup ha P M U := by
  unfold stripSup
  exact Real.sSup_nonneg fun _ ⟨_, _, hx⟩ => hx ▸ norm_nonneg _

lemma stripSup_le {ha : 0 < a} {P M B : ℝ} (hB : 0 ≤ B) {U : 𝓗 × 𝓗}
    (h : ∀ x ∈ obsStrip P M, ‖ouRep ha U.1 x‖ ≤ B ∧ ‖ouRep ha U.2 x‖ ≤ B) :
    stripSup ha P M U ≤ B := by
  unfold stripSup
  refine Real.sSup_le ?_ hB
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  rw [Prod.norm_def]
  exact max_le (h x hx).1 (h x hx).2

lemma norm_pair_ouRep_le_stripSup {ha : 0 < a} {P M : ℝ} (hP : 0 < P) {U : 𝓗 × 𝓗}
    (hU : pairFormDomain ha U) {x : ℝ} (hx : x ∈ obsStrip P M) :
    ‖(ouRep ha U.1 x, ouRep ha U.2 x)‖ ≤ stripSup ha P M U :=
  le_csSup (stripSup_bddAbove hP hU) ⟨x, hx, rfl⟩

lemma norm_ouRep_fst_le_stripSup {ha : 0 < a} {P M : ℝ} (hP : 0 < P) {U : 𝓗 × 𝓗}
    (hU : pairFormDomain ha U) {x : ℝ} (hx : x ∈ obsStrip P M) :
    ‖ouRep ha U.1 x‖ ≤ stripSup ha P M U :=
  (norm_fst_le _).trans (norm_pair_ouRep_le_stripSup hP hU hx)

lemma norm_ouRep_snd_le_stripSup {ha : 0 < a} {P M : ℝ} (hP : 0 < P) {U : 𝓗 × 𝓗}
    (hU : pairFormDomain ha U) {x : ℝ} (hx : x ∈ obsStrip P M) :
    ‖ouRep ha U.2 x‖ ≤ stripSup ha P M U :=
  (norm_snd_le _).trans (norm_pair_ouRep_le_stripSup hP hU hx)

lemma stripSup_add_le {ha : 0 < a} {P M : ℝ} (hP : 0 < P) {U V : 𝓗 × 𝓗}
    (hU : pairFormDomain ha U) (hV : pairFormDomain ha V) :
    stripSup ha P M (U + V) ≤ stripSup ha P M U + stripSup ha P M V := by
  have hUV := hU.add hV
  refine stripSup_le (add_nonneg (stripSup_nonneg ha P M U) (stripSup_nonneg ha P M V)) fun x hx => ?_
  have hx0 : 0 ≤ x := hx.1
  constructor
  · rw [Prod.fst_add, ouRep_add_of_mem ha hU.1 hV.1 hUV.1 hx0]
    exact (norm_add_le _ _).trans
      (add_le_add (norm_ouRep_fst_le_stripSup hP hU hx) (norm_ouRep_fst_le_stripSup hP hV hx))
  · rw [Prod.snd_add, ouRep_add_of_mem ha hU.2 hV.2 hUV.2 hx0]
    exact (norm_add_le _ _).trans
      (add_le_add (norm_ouRep_snd_le_stripSup hP hU hx) (norm_ouRep_snd_le_stripSup hP hV hx))

lemma stripSup_smul_le {ha : 0 < a} {P M : ℝ} (hP : 0 < P) (c : ℂ) {U : 𝓗 × 𝓗}
    (hU : pairFormDomain ha U) :
    stripSup ha P M (c • U) ≤ ‖c‖ * stripSup ha P M U := by
  have hcU := hU.smul c
  refine stripSup_le (mul_nonneg (norm_nonneg c) (stripSup_nonneg ha P M U)) fun x hx => ?_
  have hx0 : 0 ≤ x := hx.1
  constructor
  · rw [Prod.smul_fst, ouRep_smul_of_mem ha c hU.1 hcU.1 hx0, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_ouRep_fst_le_stripSup hP hU hx) (norm_nonneg c)
  · rw [Prod.smul_snd, ouRep_smul_of_mem ha c hU.2 hcU.2 hx0, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_ouRep_snd_le_stripSup hP hU hx) (norm_nonneg c)

lemma stripSup_neg_le {ha : 0 < a} {P M : ℝ} (hP : 0 < P) {U : 𝓗 × 𝓗}
    (hU : pairFormDomain ha U) :
    stripSup ha P M (-U) ≤ stripSup ha P M U := by
  have h := stripSup_smul_le (P := P) (M := M) hP (-1 : ℂ) hU
  simpa using h

lemma stripSup_sub_le {ha : 0 < a} {P M : ℝ} (hP : 0 < P) {U V : 𝓗 × 𝓗}
    (hU : pairFormDomain ha U) (hV : pairFormDomain ha V) :
    stripSup ha P M (U - V) ≤ stripSup ha P M U + stripSup ha P M V := by
  have h1 : U - V = U + (-V) := sub_eq_add_neg U V
  rw [h1]
  have h2 := stripSup_add_le (P := P) (M := M) hP hU hV.neg
  have h3 := stripSup_neg_le (P := P) (M := M) hP hV
  linarith

lemma y0Norm_nonneg (ha : 0 < a) (Pr : CoupledProfile) (P M : ℝ) (U : 𝓗 × 𝓗) :
    0 ≤ y0Norm ha Pr P M U := by
  unfold y0Norm
  have h1 := stripSup_nonneg ha P M U
  have h2 : 0 ≤ a ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg ha.le _
  have h3 := norm_nonneg ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) U.1)
  positivity

lemma stripSup_le_y0Norm (ha : 0 < a) (Pr : CoupledProfile) (P M : ℝ) (U : 𝓗 × 𝓗) :
    stripSup ha P M U ≤ y0Norm ha Pr P M U := by
  unfold y0Norm
  have h2 : 0 ≤ a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) U.1‖ :=
    mul_nonneg (Real.rpow_nonneg ha.le _) (norm_nonneg _)
  linarith

lemma weightedFuel_le_y0Norm (ha : 0 < a) (Pr : CoupledProfile) (P M : ℝ) (U : 𝓗 × 𝓗) :
    a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) U.1‖ ≤ y0Norm ha Pr P M U := by
  unfold y0Norm
  linarith [stripSup_nonneg ha P M U]

lemma y0Norm_le {ha : 0 < a} {Pr : CoupledProfile} {P M B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) {U : 𝓗 × 𝓗}
    (h1 : ∀ x ∈ obsStrip P M, ‖ouRep ha U.1 x‖ ≤ B₁ ∧ ‖ouRep ha U.2 x‖ ≤ B₁)
    (h2 : a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) U.1‖ ≤ B₂) :
    y0Norm ha Pr P M U ≤ B₁ + B₂ :=
  add_le_add (stripSup_le hB₁ h1) h2

lemma y0Norm_add_le {ha : 0 < a} {Pr : CoupledProfile} {P M : ℝ} (hP : 0 < P) {U V : 𝓗 × 𝓗}
    (hU : pairFormDomain ha U) (hV : pairFormDomain ha V) :
    y0Norm ha Pr P M (U + V) ≤ y0Norm ha Pr P M U + y0Norm ha Pr P M V := by
  unfold y0Norm
  have h1 := stripSup_add_le (P := P) (M := M) hP hU hV
  have h2 : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (U + V).1‖ ≤
      ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) U.1‖ + ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) V.1‖ := by
    rw [Prod.fst_add, map_add]; exact norm_add_le _ _
  have ha4 : 0 ≤ a ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg ha.le _
  have h3 := mul_le_mul_of_nonneg_left h2 ha4
  linarith

lemma y0Norm_smul_le {ha : 0 < a} {Pr : CoupledProfile} {P M : ℝ} (hP : 0 < P) (c : ℂ)
    {U : 𝓗 × 𝓗} (hU : pairFormDomain ha U) :
    y0Norm ha Pr P M (c • U) ≤ ‖c‖ * y0Norm ha Pr P M U := by
  unfold y0Norm
  have h1 := stripSup_smul_le (P := P) (M := M) hP c hU
  have h2 : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) (c • U).1‖ = ‖c‖ * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) U.1‖ := by
    rw [Prod.smul_fst, map_smul, norm_smul]
  rw [h2]
  linarith

lemma y0Norm_sub_le {ha : 0 < a} {Pr : CoupledProfile} {P M : ℝ} (hP : 0 < P) {U V : 𝓗 × 𝓗}
    (hU : pairFormDomain ha U) (hV : pairFormDomain ha V) :
    y0Norm ha Pr P M (U - V) ≤ y0Norm ha Pr P M U + y0Norm ha Pr P M V := by
  have h1 : U - V = U + (-V) := sub_eq_add_neg U V
  rw [h1]
  have h2 := y0Norm_add_le (Pr := Pr) (P := P) (M := M) hP hU hV.neg
  have h3 : y0Norm ha Pr P M (-V) ≤ y0Norm ha Pr P M V := by
    have h := y0Norm_smul_le (Pr := Pr) (P := P) (M := M) hP (-1 : ℂ) hV
    simpa using h
  linarith

end Y0Norm

/-! ### The burning source `C_r` -/

section BurnSource

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- The burning source operator `C_r : X →L[ℂ] X²`, `C_r h = (-√E h, ν⁻¹ √E h)`
(paper lines 4241, 11171). -/
noncomputable def burnSource (ν : ℝ) (Pr : CoupledProfile) : 𝓗 →L[ℂ] 𝓗 × 𝓗 :=
  (-((Pr.SE.op : 𝓗 →L[ℂ] 𝓗))).prod (((ν : ℂ)⁻¹) • (Pr.SE.op : 𝓗 →L[ℂ] 𝓗))

lemma burnSource_apply (ν : ℝ) (Pr : CoupledProfile) (h : 𝓗) :
    burnSource (a := a) ν Pr h =
      (-((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) h), ((ν : ℂ)⁻¹) • ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) h)) := rfl

lemma burnSource_fst (ν : ℝ) (Pr : CoupledProfile) (h : 𝓗) :
    (burnSource (a := a) ν Pr h).1 = -((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) h) := rfl

lemma burnSource_snd (ν : ℝ) (Pr : CoupledProfile) (h : 𝓗) :
    (burnSource (a := a) ν Pr h).2 = ((ν : ℂ)⁻¹) • ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗) h) := rfl

lemma norm_burnSource_le {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (Pr : CoupledProfile) :
    ‖burnSource (a := a) ν Pr‖ ≤ 2 * Real.sqrt Pr.KE := by
  have hν0 : 0 < ν := by linarith
  have hνi : ‖((ν : ℂ)⁻¹)‖ ≤ 2 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0,
      inv_le_comm₀ hν0 two_pos]
    linarith
  have hSE : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗)‖ ≤ Real.sqrt Pr.KE := Pr.SE.norm_op_le
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  rw [burnSource_apply, Prod.norm_def, norm_neg, norm_smul]
  have h1 : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) h‖ ≤ Real.sqrt Pr.KE * ‖h‖ :=
    ((Pr.SE.op : 𝓗 →L[ℂ] 𝓗).le_opNorm h).trans
      (mul_le_mul_of_nonneg_right hSE (norm_nonneg h))
  refine max_le (by nlinarith [norm_nonneg h, Real.sqrt_nonneg Pr.KE]) ?_
  calc ‖((ν : ℂ)⁻¹)‖ * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) h‖
      ≤ 2 * (Real.sqrt Pr.KE * ‖h‖) :=
        mul_le_mul hνi h1 (norm_nonneg _) (by norm_num)
    _ = 2 * Real.sqrt Pr.KE * ‖h‖ := by ring

end BurnSource

/-! ### The reference column `F_a` in `X²` -/

section RefCol

/-- Embed `f : ℝ → ℂ` into `Lp ℂ 2 (ouMeasure a)` when `MemLp f 2 (ouMeasure a)`, returning `0`
otherwise. Always pair with an explicit `MemLp` / `pairFormDomain` assertion in theorems. -/
noncomputable def toLpOU (a : ℝ) (f : ℝ → ℂ) : Lp ℂ 2 (ouMeasure a) := by
  classical
  exact if h : MemLp f 2 (ouMeasure a) then h.toLp f else 0

lemma toLpOU_eq_of_memLp {a : ℝ} {f : ℝ → ℂ} (h : MemLp f 2 (ouMeasure a)) :
    toLpOU a f = h.toLp f := by
  classical
  simp [toLpOU, h]

lemma toLpOU_coeFn_of_memLp {a : ℝ} {f : ℝ → ℂ} (h : MemLp f 2 (ouMeasure a)) :
    (toLpOU a f : ℝ → ℂ) =ᵐ[ouMeasure a] f := by
  rw [toLpOU_eq_of_memLp h]
  exact h.coeFn_toLp

/-- The reference column `F_a = (-x f', -x w' - 2)` in `X² = (L²(ouMeasure a))²`
(paper line 4260). -/
noncomputable def refCol (a : ℝ) (f' w' : ℝ → ℝ) :
    Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) :=
  (toLpOU a (fun x => ((-(x * f' x) : ℝ) : ℂ)),
   toLpOU a (fun x => ((-(x * w' x) - 2 : ℝ) : ℂ)))

end RefCol

/-! ### The raw pin and normalized pin `ℓ` on `X²` -/

section PinFunctional

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- The complex-valued raw pin functional
`ℓ_raw(V) = d₀⁻¹ ∫₀^∞ ω(c₀ + P(x - 1)) V(x) dx`, `d₀ = ∫ ω ϑ'` (paper line 4264),
extending `ThermoBlowup.pinRaw` (`HighCoeffStated.lean`) to complex-valued functions. -/
noncomputable def pinRawC (ω : ℝ → ℝ) (P : ℝ) (V : ℝ → ℂ) : ℂ :=
  (((∫ η, ω η * deriv innerTheta η)⁻¹ : ℝ) : ℂ) *
    ∫ x in Ioi (0 : ℝ), (ω (innerC0 + P * (x - 1)) : ℂ) * V x

lemma pinRawC_ofReal (ω : ℝ → ℝ) (P : ℝ) (V : ℝ → ℝ) :
    pinRawC ω P (fun x => (V x : ℂ)) = (pinRaw ω P V : ℂ) := by
  unfold pinRawC pinRaw
  rw [Complex.ofReal_mul]
  congr 1
  have e : (fun x => (ω (innerC0 + P * (x - 1)) : ℂ) * (V x : ℂ)) =
      fun x => ((ω (innerC0 + P * (x - 1)) * V x : ℝ) : ℂ) := by
    funext x; rw [Complex.ofReal_mul]
  rw [e]
  exact integral_ofReal

/-- The raw pin functional on `X²` via the continuous representative `ouRep ha U.2`:
`ℓ_raw U = d₀⁻¹ ∫₀^∞ ω(c₀ + P(x - 1)) (ouRep ha U.2)(x) dx` (paper line 4264). -/
noncomputable def pinRawX (ha : 0 < a) (ω : ℝ → ℝ) (P : ℝ) (U : 𝓗 × 𝓗) : ℂ :=
  pinRawC ω P (ouRep ha U.2)

/-- The normalization denominator `ℓ_raw F_a = pinRaw ω P (fun x => -x w'(x) - 2)`
(paper line 4266). -/
noncomputable def pinNormDenom (ω : ℝ → ℝ) (P : ℝ) (w' : ℝ → ℝ) : ℝ :=
  pinRaw ω P (fun x => -(x * w' x) - 2)

/-- The normalized pin functional `ℓ U = ℓ_raw U / ℓ_raw F_a` on `X²` via the continuous
representative `ouRep` (paper line 4266). -/
noncomputable def pinX (ha : 0 < a) (ω : ℝ → ℝ) (P : ℝ) (w' : ℝ → ℝ) (U : 𝓗 × 𝓗) : ℂ :=
  pinRawX ha ω P U / (pinNormDenom ω P w' : ℂ)

lemma pinRawC_bound {ω : ℝ → ℝ} {V : ℝ → ℂ} {P S : ℝ} (hP : 0 < P) (hω : Continuous ω)
    (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hpos : ∀ x, |innerC0 + P * (x - 1)| ≤ 1 → 0 < x)
    (hS : ∀ x, |innerC0 + P * (x - 1)| ≤ 1 → ‖V x‖ ≤ S) :
    ‖pinRawC ω P V‖ ≤
      |∫ η, ω η * deriv innerTheta η|⁻¹ * S * (∫ η, |ω η|) / P := by
  unfold pinRawC
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv]
  have hg : Integrable (fun x => |ω (innerC0 + P * (x - 1))| * S) :=
    pin_prod_integrable (ω := fun t => |ω t|) (V := fun _ => S) hP (continuous_abs.comp hω)
      (by intro η h; simp [hωs η h]) (fun _ _ => continuousAt_const)
  have hpt : ∀ x, ‖(ω (innerC0 + P * (x - 1)) : ℂ) * V x‖ ≤
      |ω (innerC0 + P * (x - 1))| * S := by
    intro x
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hx : |innerC0 + P * (x - 1)| ≤ 1
    · exact mul_le_mul_of_nonneg_left (hS x hx) (abs_nonneg _)
    · push Not at hx; rw [hωs _ hx.le]; simp
  have hset : ∫ x in Ioi (0 : ℝ), (ω (innerC0 + P * (x - 1)) : ℂ) * V x =
      ∫ x, (ω (innerC0 + P * (x - 1)) : ℂ) * V x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have h1 : ¬ |innerC0 + P * (x - 1)| ≤ 1 := fun h => hx (hpos x h)
    push Not at h1
    rw [hωs _ h1.le, Complex.ofReal_zero, zero_mul]
  rw [hset]
  have hint := norm_integral_le_of_norm_le hg (Eventually.of_forall hpt)
  have h2 : ∫ x, |ω (innerC0 + P * (x - 1))| * S = S * (∫ η, |ω η|) / P := by
    rw [integral_mul_const, integral_comp_pin (fun t => |ω t|) innerC0 hP]; ring
  rw [h2] at hint
  calc |∫ η, ω η * deriv innerTheta η|⁻¹ * ‖∫ x, (ω (innerC0 + P * (x - 1)) : ℂ) * V x‖
      ≤ |∫ η, ω η * deriv innerTheta η|⁻¹ * (S * (∫ η, |ω η|) / P) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = |∫ η, ω η * deriv innerTheta η|⁻¹ * S * (∫ η, |ω η|) / P := by ring

lemma pinX_bound_of_stripSup {ha : 0 < a} {ω w' : ℝ → ℝ} {P M : ℝ} (hP : 0 < P)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hpos : ∀ x, |innerC0 + P * (x - 1)| ≤ 1 → 0 < x)
    (hpin : ∀ x, |innerC0 + P * (x - 1)| ≤ 1 → x ∈ obsStrip P M)
    {U : 𝓗 × 𝓗} (hU : pairFormDomain ha U) :
    ‖pinX ha ω P w' U‖ ≤
      (|pinNormDenom ω P w'|⁻¹ * |∫ η, ω η * deriv innerTheta η|⁻¹ * (∫ η, |ω η|)) / P *
        stripSup ha P M U := by
  unfold pinX pinRawX
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_inv_mul]
  have hb := pinRawC_bound (V := ouRep ha U.2) (S := stripSup ha P M U) hP hω hωs hpos
    fun x hx => norm_ouRep_snd_le_stripSup hP hU (hpin x hx)
  calc |pinNormDenom ω P w'|⁻¹ * ‖pinRawC ω P (ouRep ha U.2)‖
      ≤ |pinNormDenom ω P w'|⁻¹ *
          (|∫ η, ω η * deriv innerTheta η|⁻¹ * stripSup ha P M U * (∫ η, |ω η|) / P) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = (|pinNormDenom ω P w'|⁻¹ * |∫ η, ω η * deriv innerTheta η|⁻¹ * (∫ η, |ω η|)) / P *
          stripSup ha P M U := by ring

/-- The weighted pin test function `x ↦ ω(c₀ + P(x - 1)) / m(x)` in `L²(ouMeasure a)` representing
the raw pin functional as an inner product on `X`. -/
noncomputable def pinWeight (a : ℝ) (ω : ℝ → ℝ) (P : ℝ) (x : ℝ) : ℂ :=
  ((ω (innerC0 + P * (x - 1)) / ouW a x : ℝ) : ℂ)

lemma memLp_pinWeight (a : ℝ) {ω : ℝ → ℝ} {P : ℝ} (hP : 0 < P) (hω : Continuous ω)
    (hωs : ∀ η, 1 ≤ |η| → ω η = 0) :
    MemLp (pinWeight a ω P) 2 (ouMeasure a) := by
  have hcont : Continuous (pinWeight a ω P) :=
    Complex.continuous_ofReal.comp
      ((hω.comp (by fun_prop)).div (continuous_ouW a) fun x => (ouW_pos a x).ne')
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  have hsq : Continuous (fun x => ouW a x * ‖pinWeight a ω P x‖ ^ 2) :=
    (continuous_ouW a).mul (hcont.norm.pow 2)
  have hsupp : HasCompactSupport (fun x => ouW a x * ‖pinWeight a ω P x‖ ^ 2) := by
    have hcomp := pin_prod_hasCompactSupport (ω := ω) (V := fun _ => (1 : ℝ)) (c := innerC0) hP hωs
    refine HasCompactSupport.of_support_subset_isCompact hcomp fun x hx => ?_
    refine subset_tsupport _ ?_
    simp only [Function.mem_support, ne_eq, mul_one] at hx ⊢
    intro h0
    apply hx
    simp [pinWeight, h0]
  have hint : IntegrableOn (fun x => ouW a x * ‖pinWeight a ω P x‖ ^ 2) (Ioi 0) :=
    (hsq.integrable_of_hasCompactSupport hsupp).integrableOn
  unfold ouMeasure
  rw [integrable_withDensity_iff (measurable_ouDensity a)
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  refine hint.congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp only [ENNReal.toReal_ofReal (ouW_pos a x).le, mul_comm]

/-- The raw pin functional as a continuous linear map `X² →L[ℂ] ℂ`, agreeing with `pinRawX`
whenever `U.2 ∈ formDomain ha`. -/
noncomputable def pinRawCLM (a : ℝ) (ω : ℝ → ℝ) (P : ℝ) (hP : 0 < P) (hω : Continuous ω)
    (hωs : ∀ η, 1 ≤ |η| → ω η = 0) :
    (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] ℂ :=
  (((∫ η, ω η * deriv innerTheta η)⁻¹ : ℝ) : ℂ) •
    (innerSL ℂ ((memLp_pinWeight a hP hω hωs).toLp (pinWeight a ω P))).comp
      (ContinuousLinearMap.snd ℂ (Lp ℂ 2 (ouMeasure a)) (Lp ℂ 2 (ouMeasure a)))

/-- The normalized pin functional as a continuous linear map `X² →L[ℂ] ℂ`, agreeing with `pinX`
whenever `U.2 ∈ formDomain ha`. -/
noncomputable def pinCLM (a : ℝ) (ω : ℝ → ℝ) (P : ℝ) (w' : ℝ → ℝ) (hP : 0 < P)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0) :
    (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] ℂ :=
  (((pinNormDenom ω P w')⁻¹ : ℝ) : ℂ) • pinRawCLM a ω P hP hω hωs

lemma pinRawX_eq_pinRawCLM {ha : 0 < a} {ω : ℝ → ℝ} {P : ℝ} (hP : 0 < P) (hω : Continuous ω)
    (hωs : ∀ η, 1 ≤ |η| → ω η = 0) {U : 𝓗 × 𝓗} (hU2 : U.2 ∈ formDomain ha) :
    pinRawX ha ω P U = pinRawCLM a ω P hP hω hωs U := by
  unfold pinRawX pinRawC pinRawCLM
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_apply, smul_eq_mul]
  have hsnd : ContinuousLinearMap.snd ℂ 𝓗 𝓗 U = U.2 := rfl
  rw [hsnd]
  congr 1
  rw [L2.inner_def]
  have h1 : (fun x => inner ℂ (((memLp_pinWeight a hP hω hωs).toLp (pinWeight a ω P) : 𝓗) x)
      ((U.2 : 𝓗) x)) =ᵐ[ouMeasure a]
      fun x => conj (pinWeight a ω P x) * ouRep ha U.2 x := by
    filter_upwards [(memLp_pinWeight a hP hω hωs).coeFn_toLp, (ouRep_spec ha hU2).2.1] with x h1 h2
    rw [h1, h2, RCLike.inner_apply']
  rw [integral_congr_ae h1, integral_ouMeasure a]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  simp only [pinWeight, Complex.conj_ofReal, Complex.real_smul]
  have hne : (ouW a x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ouW_pos a x).ne'
  push_cast
  field_simp

lemma pinX_eq_pinCLM {ha : 0 < a} {ω w' : ℝ → ℝ} {P : ℝ} (hP : 0 < P) (hω : Continuous ω)
    (hωs : ∀ η, 1 ≤ |η| → ω η = 0) {U : 𝓗 × 𝓗} (hU2 : U.2 ∈ formDomain ha) :
    pinX ha ω P w' U = pinCLM a ω P w' hP hω hωs U := by
  unfold pinX pinCLM
  rw [pinRawX_eq_pinRawCLM hP hω hωs hU2]
  simp only [smul_apply, smul_eq_mul, Complex.ofReal_inv, div_eq_inv_mul]

lemma pinX_add {ha : 0 < a} {ω w' : ℝ → ℝ} {P : ℝ} (hP : 0 < P) (hω : Continuous ω)
    (hωs : ∀ η, 1 ≤ |η| → ω η = 0) {U V : 𝓗 × 𝓗}
    (hU2 : U.2 ∈ formDomain ha) (hV2 : V.2 ∈ formDomain ha) :
    pinX ha ω P w' (U + V) = pinX ha ω P w' U + pinX ha ω P w' V := by
  have hUV2 : (U + V).2 ∈ formDomain ha := by
    rw [Prod.snd_add]; exact add_mem_formDomain ha hU2 hV2
  rw [pinX_eq_pinCLM hP hω hωs hUV2,
    pinX_eq_pinCLM hP hω hωs hU2, pinX_eq_pinCLM hP hω hωs hV2, map_add]

lemma pinX_smul {ha : 0 < a} {ω w' : ℝ → ℝ} {P : ℝ} (hP : 0 < P) (hω : Continuous ω)
    (hωs : ∀ η, 1 ≤ |η| → ω η = 0) (c : ℂ) {U : 𝓗 × 𝓗} (hU2 : U.2 ∈ formDomain ha) :
    pinX ha ω P w' (c • U) = c * pinX ha ω P w' U := by
  have hcU2 : (c • U).2 ∈ formDomain ha := by
    rw [Prod.smul_snd]; exact smul_mem_formDomain ha c hU2
  rw [pinX_eq_pinCLM hP hω hωs hcU2,
    pinX_eq_pinCLM hP hω hωs hU2, map_smul, smul_eq_mul]

end PinFunctional

/-! ### Pinned projection `Q_p` and filtered outputs `(k_z, W_z, v_z)` -/

section Filtered

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- The pinned projection `Q_p U = U - (ℓ U) F_a` on `X²` (paper lines 11522, 13545). -/
noncomputable def pinProj (ha : 0 < a) (ω : ℝ → ℝ) (P : ℝ) (w' : ℝ → ℝ)
    (Fa U : 𝓗 × 𝓗) : 𝓗 × 𝓗 :=
  U - pinX ha ω P w' U • Fa

/-- The filtered scalar `k_z = (P / (z + P)) * ℓ U` (paper lines 4435, 11462, 11573). -/
noncomputable def filterK (ha : 0 < a) (ω : ℝ → ℝ) (P : ℝ) (w' : ℝ → ℝ)
    (z : ℂ) (U : 𝓗 × 𝓗) : ℂ :=
  ((P : ℂ) / (z + (P : ℂ))) * pinX ha ω P w' U

/-- The filtered field `W_z = U - k_z F_a` (paper lines 4436, 11463, 11574). -/
noncomputable def filterW (ha : 0 < a) (ω : ℝ → ℝ) (P : ℝ) (w' : ℝ → ℝ)
    (Fa : 𝓗 × 𝓗) (z : ℂ) (U : 𝓗 × 𝓗) : 𝓗 × 𝓗 :=
  U - filterK ha ω P w' z U • Fa

/-- The filtered velocity `v_z = z * k_z` (paper lines 4436, 11464, 11574). -/
noncomputable def filterV (ha : 0 < a) (ω : ℝ → ℝ) (P : ℝ) (w' : ℝ → ℝ)
    (z : ℂ) (U : 𝓗 × 𝓗) : ℂ :=
  z * filterK ha ω P w' z U

/-- The filtered output triple `(W_z, k_z, v_z)` (paper line 4438). -/
noncomputable def filterTriple (ha : 0 < a) (ω : ℝ → ℝ) (P : ℝ) (w' : ℝ → ℝ)
    (Fa : 𝓗 × 𝓗) (z : ℂ) (U : 𝓗 × 𝓗) : (𝓗 × 𝓗) × ℂ × ℂ :=
  (filterW ha ω P w' Fa z U, filterK ha ω P w' z U, filterV ha ω P w' z U)

/-- The sum norm on `Y₀ × ℂ²`: `‖(W, k, v)‖_{Y₀ × ℂ²} = ‖W‖_{Y₀} + |k| + |v|`
(paper lines 4438–4439, 11466, 11576). -/
noncomputable def y0C2Norm (ha : 0 < a) (Pr : CoupledProfile) (P M : ℝ)
    (T : (𝓗 × 𝓗) × ℂ × ℂ) : ℝ :=
  y0Norm ha Pr P M T.1 + ‖T.2.1‖ + ‖T.2.2‖

lemma y0C2Norm_nonneg (ha : 0 < a) (Pr : CoupledProfile) (P M : ℝ) (T : (𝓗 × 𝓗) × ℂ × ℂ) :
    0 ≤ y0C2Norm ha Pr P M T := by
  unfold y0C2Norm
  have h1 := y0Norm_nonneg ha Pr P M T.1
  have h2 := norm_nonneg T.2.1
  have h3 := norm_nonneg T.2.2
  linarith

/-- Exact algebraic relation `W_z = Q_p U + (z / (z + P)) (ℓ U) F_a` when `z + P ≠ 0`. -/
lemma filterW_eq_pinProj_add {ha : 0 < a} {ω w' : ℝ → ℝ} {P : ℝ} {Fa : 𝓗 × 𝓗} {z : ℂ}
    (hzP : z + (P : ℂ) ≠ 0) (U : 𝓗 × 𝓗) :
    filterW ha ω P w' Fa z U =
      pinProj ha ω P w' Fa U + ((z / (z + (P : ℂ))) * pinX ha ω P w' U) • Fa := by
  unfold filterW filterK pinProj
  have h1 : (1 : ℂ) - (P : ℂ) / (z + (P : ℂ)) = z / (z + (P : ℂ)) := by
    field_simp; ring
  have h2 : pinX ha ω P w' U - ((P : ℂ) / (z + (P : ℂ))) * pinX ha ω P w' U =
      (z / (z + (P : ℂ))) * pinX ha ω P w' U := by
    rw [← h1]; ring
  have h3 : (pinX ha ω P w' U - ((P : ℂ) / (z + (P : ℂ))) * pinX ha ω P w' U) • Fa =
      pinX ha ω P w' U • Fa - (((P : ℂ) / (z + (P : ℂ))) * pinX ha ω P w' U) • Fa :=
    sub_smul _ _ _
  rw [← h2, h3]
  abel

/-- Direct bound on the filtered triple `‖(W_z, k_z, v_z)‖_{Y₀ × ℂ²}` from `‖U‖_{Y₀}`, `|ℓ U|`,
`‖F_a‖_{Y₀}`, and `|P / (z + P)|`. -/
lemma y0C2Norm_filterTriple_le {ha : 0 < a} {Pr : CoupledProfile} {ω w' : ℝ → ℝ} {P M : ℝ}
    (hP : 0 < P) {Fa U : 𝓗 × 𝓗} (hFa : pairFormDomain ha Fa) (hU : pairFormDomain ha U) (z : ℂ) :
    y0C2Norm ha Pr P M (filterTriple ha ω P w' Fa z U) ≤
      y0Norm ha Pr P M U +
        ‖(P : ℂ) / (z + (P : ℂ))‖ * ‖pinX ha ω P w' U‖ *
          (y0Norm ha Pr P M Fa + 1 + ‖z‖) := by
  unfold y0C2Norm filterTriple filterW filterV filterK
  set k := ((P : ℂ) / (z + (P : ℂ))) * pinX ha ω P w' U with hk
  have hk_norm : ‖k‖ = ‖(P : ℂ) / (z + (P : ℂ))‖ * ‖pinX ha ω P w' U‖ := norm_mul _ _
  have hW1 := y0Norm_sub_le (Pr := Pr) (P := P) (M := M) hP hU (hFa.smul k)
  have hW2 := y0Norm_smul_le (Pr := Pr) (P := P) (M := M) hP k hFa
  have hv : ‖z * k‖ = ‖z‖ * ‖k‖ := norm_mul z k
  rw [hv, ← hk_norm]
  linarith

end Filtered

/-! ### Prepared source unit ball of Section `prelowv4` -/

section PreparedClass

/-- The prepared source unit ball of Section `prelowv4` (paper equation `prelowv4:inputs`,
lines 11544–11551): a source `g = (g_u, g_v) ∈ X²` with continuous representatives on `[0, ∞)`
obeying
* `‖g‖_{X²} ≤ N / √P`,
* `sup_{[0, 3]} |g| ≤ N`,
* `|g_u(x)| ≤ N P^{-H} (1 + x)^J` for `x ≥ x(K_g log P)` (`x ≥ 0`).
Here `N` is the polynomial amplitude `N(a)` at the given profile, and `H ≥ 6`, `J`, `K_g` are fixed
parameters. Continuity on `[0, ∞)` is strictly weaker than "even and smooth", so every even smooth
prepared source satisfies `PreparedLow`. -/
structure PreparedLow {a : ℝ} (P H J Kg N : ℝ)
    (g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) : Prop where
  exists_rep : ∃ (gu gv : ℝ → ℂ),
    ContinuousOn gu (Ici 0) ∧
    ContinuousOn gv (Ici 0) ∧
    (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] gu ∧
    (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] gv ∧
    (∀ x ∈ Icc (0 : ℝ) 3, ‖gu x‖ ≤ N ∧ ‖gv x‖ ≤ N) ∧
    (∀ x, 0 ≤ x → xof P innerC0 (Kg * Real.log P) ≤ x →
      ‖gu x‖ ≤ N * P ^ (-H) * (1 + x) ^ J)
  hnorm_fst : ‖g.1‖ ≤ N / Real.sqrt P
  hnorm_snd : ‖g.2‖ ≤ N / Real.sqrt P

lemma PreparedLow.norm_le {a P H J Kg N : ℝ}
    {g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)} (hg : PreparedLow P H J Kg N g) :
    ‖g‖ ≤ N / Real.sqrt P := by
  rw [Prod.norm_def]
  exact max_le hg.hnorm_fst hg.hnorm_snd

lemma PreparedLow.fst_norm_le {a P H J Kg N : ℝ}
    {g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)} (hg : PreparedLow P H J Kg N g) :
    ‖g.1‖ ≤ N / Real.sqrt P :=
  hg.hnorm_fst

lemma PreparedLow.snd_norm_le {a P H J Kg N : ℝ}
    {g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)} (hg : PreparedLow P H J Kg N g) :
    ‖g.2‖ ≤ N / Real.sqrt P :=
  hg.hnorm_snd

lemma PreparedLow.fst_ae_bound_three {a P H J Kg N : ℝ}
    {g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)} (hg : PreparedLow P H J Kg N g) :
    ∀ᵐ y ∂(ouMeasure a), y ≤ 3 → ‖(g.1 : ℝ → ℂ) y‖ ≤ N := by
  obtain ⟨gu, _, _, _, hgu_ae, _, hcompact, _⟩ := hg.exists_rep
  have hpos : ∀ᵐ y ∂(ouMeasure a), 0 < y :=
    (withDensity_absolutelyContinuous _ _) (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hgu_ae, hpos] with y hy h0 hy3
  rw [hy]
  exact (hcompact y ⟨h0.le, hy3⟩).1

lemma PreparedLow.snd_ae_bound_three {a P H J Kg N : ℝ}
    {g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)} (hg : PreparedLow P H J Kg N g) :
    ∀ᵐ y ∂(ouMeasure a), y ≤ 3 → ‖(g.2 : ℝ → ℂ) y‖ ≤ N := by
  obtain ⟨_, gv, _, _, _, hgv_ae, hcompact, _⟩ := hg.exists_rep
  have hpos : ∀ᵐ y ∂(ouMeasure a), 0 < y :=
    (withDensity_absolutelyContinuous _ _) (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hgv_ae, hpos] with y hy h0 hy3
  rw [hy]
  exact (hcompact y ⟨h0.le, hy3⟩).2

end PreparedClass

end ThermoBlowup.R10
