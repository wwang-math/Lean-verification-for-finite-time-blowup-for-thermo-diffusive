/-
Copyright (c) 2026. All rights reserved.

# Theorem `innerfinitev4:theorem` and Corollaries `innerfinitev4:intermediate` and `innerfinitev4:contours`

Completes all three results of Section `innerfinitev4:section` (paper lines 8235–8607):

* **`innerfinitev4_theorem_family`** (Theorem `innerfinitev4:theorem`, paper lines 8254–8271):
  for every `ν ∈ [1/2, 1]` (including `ν = 1`), every `C_* > 0`, and every `c_strip > 0`, there
  exist `β₀, CN > 0` such that for all `β ≥ β₀`, uniformly on `Re z ≥ -c_strip a`,
  `a⁻¹² ≤ ‖z‖ / Ps² ≤ C_*`, the scalar resolvents `Γ_z, Φ_z` exist and
  `‖Š_z - innerSin ν (z / Ps²)‖ ≤ CN * a ^ 44 / Ps`;
* **`innerfinitev4_intermediate_family`** (Corollary `innerfinitev4:intermediate`, paper lines
  8546–8559): for every `ν` with `1 / 2 ≤ ν < 1` and `√(ν⁻¹) - 1 < InnerCount.deltaS` (which
  covers `1 < ν⁻¹ < 1 + ε_*`), every `0 < c_strip ≤ 1 / 4` (in particular `≤ 1 / 32`), and
  every `A₀ ≥ 2`, there exist `δ_ν > 0`, `C_ν > 0`, `β₀` such that for all `β ≥ β₀`, uniformly on
  `Re z ≥ -c_strip a`, `A₀ a² ≤ ‖z‖ ≤ δ_ν Ps²`, both `1 - Š_z` and `1 - S_z` are invertible with
  inverse norm `≤ C_ν` (unconditional via `InnerCount.innercountv4_analytic` +
  `TransRed3.thresholdOp_rank_one_unit` + `SpecChain4.largeinterv4_lower_family`);
* **`innerfinitev4_contours_compact_family` & `innerfinitev4_contours_exterior_family`**
  (Corollary `innerfinitev4:contours`, paper lines 8578–8593): uniform inverse transfer on every
  compact `K ⊆ Complex.slitPlane` where `1 - innerSin ν` is invertible (for all `Ω ∈ K` inside
  the admissible strip `Re(Ps² Ω) ≥ -c_strip a`), and the universal exterior bound
  `‖Š_z‖ ≤ 1/4`, `‖(1 - Š_z)⁻¹‖ ≤ 2`, `‖(1 - S_z)⁻¹‖ ≤ 2` for `‖z‖ ≥ C_ext Ps²`,
  `Re z ≥ -c_strip a` (for all `ν ∈ [1/2, 1]` and all `c_strip > 0`).
-/
import ThermoBlowup.SpecChain7
import ThermoBlowup.InnerCountA6

open MeasureTheory Set Filter Topology Complex
open scoped Real ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup.SpecChain

open SectorGreen SectorGreen.Robin SectorGreen.Native CutIdent AgmonScalar SectorFrame GreenIdent
  SectorRed TransRed TransRedW

private noncomputable abbrev L2R := Lp ℂ 2 (volume : Measure ℝ)

private lemma uVec_nonneg (η : ℝ) : 0 ≤ uVec η := Real.sqrt_nonneg _

/-! ### Section 1: Elementary helpers and profile coefficient / weight bounds -/

section ProfileBounds

/-- `gXi P c₀` is strictly increasing on `ℝ`. -/
lemma strictMono_gXi {P c₀ : ℝ} (hP : 0 < P) : StrictMono (gXi P c₀) :=
  strictMono_of_deriv_pos fun η => by
    rw [(hasDerivAt_gXi hP η).deriv]; exact gXi'_pos hP η

/-- Elementary inequality `|√r - 1| ≤ |r - 1|` for `r ≥ 0`. -/
private lemma abs_sqrt_sub_one_le {r : ℝ} (hr : 0 ≤ r) : |Real.sqrt r - 1| ≤ |r - 1| := by
  have h1 : Real.sqrt r + 1 ≥ 1 := by linarith [Real.sqrt_nonneg r]
  have hmul : |Real.sqrt r - 1| * (Real.sqrt r + 1) = |r - 1| := by
    rw [← abs_of_pos (by linarith : 0 < Real.sqrt r + 1), ← abs_mul]
    congr 1
    have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr
    linarith [show (Real.sqrt r - 1) * (Real.sqrt r + 1) = Real.sqrt r * Real.sqrt r - 1 by ring]
  nlinarith [abs_nonneg (Real.sqrt r - 1)]

/-- `1 - t ≤ exp(-t)` for all `t : ℝ`. -/
private lemma one_sub_le_exp_neg (t : ℝ) : 1 - t ≤ Real.exp (-t) := by
  linarith [Real.add_one_le_exp (-t)]

/-- Indicator multiplication operator `Π_S` on `L²(ℝ)` for any measurable set `S`. -/
noncomputable def indOp (S : Set ℝ) (hS : MeasurableSet S) : L2R →L[ℂ] L2R :=
  InnerCount.multOp (S.indicator fun _ => (1 : ℝ)) (measurable_const.indicator hS) 1 zero_le_one
    (fun t => by by_cases h : t ∈ S <;> simp [h])

lemma indOp_ae {S : Set ℝ} (hS : MeasurableSet S) (f : L2R) :
    ∀ᵐ t ∂volume, ((indOp S hS f : L2R) : ℝ → ℂ) t =
      ((S.indicator (fun _ => (1 : ℝ)) t : ℝ) : ℂ) * (f : ℝ → ℂ) t :=
  InnerCount.multOp_ae (measurable_const.indicator hS) zero_le_one _ f

lemma norm_indOp_le {S : Set ℝ} (hS : MeasurableSet S) : ‖indOp S hS‖ ≤ 1 :=
  InnerCount.norm_multOp_le _ zero_le_one _

lemma indOp_add_compl {S : Set ℝ} (hS : MeasurableSet S) :
    indOp S hS + indOp Sᶜ hS.compl = 1 := by
  ext1 f; apply Lp.ext
  filter_upwards [Lp.coeFn_add (indOp S hS f) (indOp Sᶜ hS.compl f),
    indOp_ae hS f, indOp_ae hS.compl f] with t h1 h2 h3
  change ((indOp S hS f + indOp Sᶜ hS.compl f : L2R) : ℝ → ℂ) t = (f : ℝ → ℂ) t
  rw [h1, Pi.add_apply, h2, h3]
  by_cases h : t ∈ S
  · simp [h]
  · simp [h]

lemma indOp_mul_eq {S : Set ℝ} (hS : MeasurableSet S) {m : ℝ → ℝ} (hm : Measurable m)
    {K : ℝ} (hK : 0 ≤ K) (hb : ∀ t, |m t| ≤ K) {M : ℝ} (hM : 0 ≤ M)
    (hS_bd : ∀ t ∈ S, |m t| ≤ M) :
    ‖indOp S hS * InnerCount.multOp m hm K hK hb‖ ≤ M ∧
    ‖InnerCount.multOp m hm K hK hb * indOp S hS‖ ≤ M := by
  have h1 : indOp S hS * InnerCount.multOp m hm K hK hb =
      InnerCount.multOp (S.indicator m) (hm.indicator hS) M hM (fun t => by
        by_cases h : t ∈ S
        · rw [Set.indicator_of_mem h]; exact hS_bd t h
        · rw [Set.indicator_of_notMem h, abs_zero]; exact hM) := by
    ext1 f; apply Lp.ext
    filter_upwards [indOp_ae hS (InnerCount.multOp m hm K hK hb f),
      InnerCount.multOp_ae hm hK hb f,
      InnerCount.multOp_ae (hm.indicator hS) hM _ f] with t ht1 ht2 ht3
    change ((indOp S hS (InnerCount.multOp m hm K hK hb f) : L2R) : ℝ → ℂ) t = _
    rw [ht1, ht2, ht3]
    by_cases h : t ∈ S <;> simp [h]
  have h2 : InnerCount.multOp m hm K hK hb * indOp S hS =
      InnerCount.multOp (S.indicator m) (hm.indicator hS) M hM (fun t => by
        by_cases h : t ∈ S
        · rw [Set.indicator_of_mem h]; exact hS_bd t h
        · rw [Set.indicator_of_notMem h, abs_zero]; exact hM) := by
    ext1 f; apply Lp.ext
    filter_upwards [InnerCount.multOp_ae hm hK hb (indOp S hS f),
      indOp_ae hS f,
      InnerCount.multOp_ae (hm.indicator hS) hM _ f] with t ht1 ht2 ht3
    change ((InnerCount.multOp m hm K hK hb (indOp S hS f) : L2R) : ℝ → ℂ) t = _
    rw [ht1, ht2, ht3]
    by_cases h : t ∈ S <;> simp [h]
  rw [h1, h2]
  exact ⟨InnerCount.norm_multOp_le _ hM _, InnerCount.norm_multOp_le _ hM _⟩

lemma indOp_comp_smoothCut {Z D : ℝ} (hD : 0 < D) (hZD : Z ≤ D) :
    have hχ := smoothCut_props hD
    have hχc : Continuous (smoothCut D) := continuous_iff_continuousAt.mpr fun t => (hχ.1 t).continuousAt
    have hχb : ∀ t, |smoothCut D t| ≤ 1 := fun t => by rw [abs_of_nonneg (hχ.2.2.2.1 t).1]; exact (hχ.2.2.2.1 t).2
    indOp (Icc (-Z) Z) measurableSet_Icc *
      InnerCount.multOp (smoothCut D) hχc.measurable 1 zero_le_one hχb =
      indOp (Icc (-Z) Z) measurableSet_Icc := by
  intro hχ hχc hχb
  ext1 f; apply Lp.ext
  filter_upwards [indOp_ae measurableSet_Icc (InnerCount.multOp (smoothCut D) hχc.measurable 1 zero_le_one hχb f),
    InnerCount.multOp_ae hχc.measurable zero_le_one hχb f,
    indOp_ae measurableSet_Icc f] with t ht1 ht2 ht3
  change ((indOp (Icc (-Z) Z) measurableSet_Icc
    (InnerCount.multOp (smoothCut D) hχc.measurable 1 zero_le_one hχb f) : L2R) : ℝ → ℂ) t = _
  rw [ht1, ht2, ht3]
  by_cases hm : t ∈ Icc (-Z) Z
  · have hDle : |t| ≤ D := (abs_le.mpr hm).trans hZD
    rw [Set.indicator_of_mem hm, (hχ.2.2.2.2.1 t hDle).1]; simp
  · rw [Set.indicator_of_notMem hm]; simp

lemma indOp_mul_sub_multOp {S : Set ℝ} (hS : MeasurableSet S)
    {m₁ m₂ : ℝ → ℝ} (hm₁ : Measurable m₁) (hm₂ : Measurable m₂)
    {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hb₁ : ∀ t, |m₁ t| ≤ K₁) (hb₂ : ∀ t, |m₂ t| ≤ K₂)
    {M : ℝ} (hM : 0 ≤ M) (hdiff : ∀ t ∈ S, |m₁ t - m₂ t| ≤ M) :
    ‖indOp S hS * InnerCount.multOp m₁ hm₁ K₁ hK₁ hb₁ -
      indOp S hS * InnerCount.multOp m₂ hm₂ K₂ hK₂ hb₂‖ ≤ M := by
  have heq : indOp S hS * InnerCount.multOp m₁ hm₁ K₁ hK₁ hb₁ -
      indOp S hS * InnerCount.multOp m₂ hm₂ K₂ hK₂ hb₂ =
      InnerCount.multOp (S.indicator (m₁ - m₂)) ((hm₁.sub hm₂).indicator hS) M hM
        (fun t => by
          by_cases h : t ∈ S
          · rw [Set.indicator_of_mem h]; exact hdiff t h
          · rw [Set.indicator_of_notMem h, abs_zero]; exact hM) := by
    ext1 f; apply Lp.ext
    filter_upwards [Lp.coeFn_sub
        ((indOp S hS * InnerCount.multOp m₁ hm₁ K₁ hK₁ hb₁) f)
        ((indOp S hS * InnerCount.multOp m₂ hm₂ K₂ hK₂ hb₂) f),
      indOp_ae hS (InnerCount.multOp m₁ hm₁ K₁ hK₁ hb₁ f),
      indOp_ae hS (InnerCount.multOp m₂ hm₂ K₂ hK₂ hb₂ f),
      InnerCount.multOp_ae hm₁ hK₁ hb₁ f,
      InnerCount.multOp_ae hm₂ hK₂ hb₂ f,
      InnerCount.multOp_ae ((hm₁.sub hm₂).indicator hS) hM _ f] with t ht0 ht1 ht2 ht3 ht4 ht5
    change (((indOp S hS * InnerCount.multOp m₁ hm₁ K₁ hK₁ hb₁) f -
      (indOp S hS * InnerCount.multOp m₂ hm₂ K₂ hK₂ hb₂) f : L2R) : ℝ → ℂ) t = _
    rw [ht0, Pi.sub_apply, show ((indOp S hS * InnerCount.multOp m₁ hm₁ K₁ hK₁ hb₁) f : L2R) =
        indOp S hS (InnerCount.multOp m₁ hm₁ K₁ hK₁ hb₁ f) from rfl,
      show ((indOp S hS * InnerCount.multOp m₂ hm₂ K₂ hK₂ hb₂) f : L2R) =
        indOp S hS (InnerCount.multOp m₂ hm₂ K₂ hK₂ hb₂ f) from rfl,
      ht1, ht2, ht3, ht4, ht5]
    by_cases h : t ∈ S
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Pi.sub_apply]; push_cast; ring
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]; simp
  rw [heq]
  exact InnerCount.norm_multOp_le _ hM _

lemma norm_indOp_mul_le {S : Set ℝ} (hS : MeasurableSet S)
    {m : ℝ → ℝ} (hm : Measurable m) {K : ℝ} (hK : 0 ≤ K) (hb : ∀ t, |m t| ≤ K) :
    ‖indOp S hS * InnerCount.multOp m hm K hK hb‖ ≤ K :=
  (indOp_mul_eq hS hm hK hb hK (fun t _ => hb t)).1

lemma indOp_comm_multOp {S : Set ℝ} (hS : MeasurableSet S)
    {m : ℝ → ℝ} (hm : Measurable m) {K : ℝ} (hK : 0 ≤ K) (hb : ∀ t, |m t| ≤ K) :
    indOp S hS * InnerCount.multOp m hm K hK hb = InnerCount.multOp m hm K hK hb * indOp S hS := by
  ext1 f; apply Lp.ext
  filter_upwards [indOp_ae hS (InnerCount.multOp m hm K hK hb f),
    InnerCount.multOp_ae hm hK hb f,
    InnerCount.multOp_ae hm hK hb (indOp S hS f),
    indOp_ae hS f] with t h1 h2 h3 h4
  change ((indOp S hS (InnerCount.multOp m hm K hK hb f) : L2R) : ℝ → ℂ) t =
    ((InnerCount.multOp m hm K hK hb (indOp S hS f) : L2R) : ℝ → ℂ) t
  rw [h1, h2, h3, h4]; ring

lemma indOp_supp {S : Set ℝ} (hS : MeasurableSet S) (f : L2R) :
    ∀ᵐ t ∂volume, t ∉ S → ((indOp S hS f : L2R) : ℝ → ℂ) t = 0 := by
  filter_upwards [indOp_ae hS f] with t ht hnot
  rw [ht, Set.indicator_of_notMem hnot, Complex.ofReal_zero, zero_mul]

set_option maxHeartbeats 1200000 in
/-- **Constructed-family pointwise, tail, and coefficient bounds** for `innerfinitev4:theorem`
(covering all `ν ∈ [1/2, 1]`, including `ν = 1`).
With `Z = KZ * log Ps` (`KZ = max KN 2000`) and `D = a ^ 8`:
1. `|q_β(η)| ≤ 1/2` globally;
2. `|w_β(η)| ≤ 2 * CwDecay` globally;
3. `|w_β(η)| ≤ 1 / Ps ^ 20` for `|η| ≥ Z`;
4. `|w_β(η) - uVec η| ≤ 3 * CwDecay * C * a ^ 6 / Ps` for `|η| ≤ Z`;
5. `|q_β(xof η) - innerQ η| ≤ Cε * a ^ 8 / Ps` and `|b_β|, |d_β|, |t_β| ≤ Cε * a ^ 8 / Ps` on `|η| ≤ 2 D`. -/
lemma profile_inner_bounds {K K' : ℝ → ℝ → ℝ} {β ν : ℝ} {y : V5} {ξm Ps KZ C : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Fa : AsmFacts K K' β ν y) (Pr : CoupledProfile)
    (hPE : Pr.E = profE K K' β ν y)
    (hPμ0 : 0 ≤ Pr.μ) (hPμ1 : Pr.μ ≤ 1)
    (hPF : ∀ x, Pr.F x = profE K K' β ν y x * asmF K K' β ν y (max x 0))
    (hmax : ∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm)
    (hPs_eq : Ps = asmP K K' β ν y ξm)
    (hPs0 : 0 < Ps) (hβP : β ≤ Ps)
    (hKZ2000 : 2000 ≤ KZ) (hKN_le : ∀ ξ ∈ Icc 0 (1 + (-(KZ * Real.log Ps) - innerC0) / Ps),
      Real.exp (asmW K K' β ν y ξ) ≤ Ps ^ (-(50 : ℝ)))
    (hC0 : 0 < C)
    (hrel : ∀ η, |η| ≤ KZ * Real.log Ps →
      |momQ K K' β ν y Ps η / innerQ η - 1| ≤ C * y.2.2.2.1 ^ 6 / Ps ∧
      |momF K K' β ν y Ps η / innerTheta η - 1| ≤ C * y.2.2.2.1 ^ 6 / Ps)
    (hratio : |Ps / Pstar y.2.2.2.1 - 1| ≤ 10 ^ 28 * asmEps K K' β ν)
    (hPstar : Pstar y.2.2.2.1 ≤ 2 * Ps)
    (hPs_big : max (max (100 * KZ * Real.log Ps) (16 * y.2.2.2.1 ^ 8 + 16 * |innerC0| + 16))
        (max (8 * C * y.2.2.2.1 ^ 6) (10 ^ 32 * y.2.2.2.1 ^ 2)) ≤ Ps)
    (hCq_big : InnerCount.CqLeft ≤ Ps ^ (100 : ℝ)) :
    let a := y.2.2.2.1
    let Z := KZ * Real.log Ps
    let D := a ^ 8
    let Cε := C + 10 ^ 33
    have hν0 : 0 < ν := by linarith
    (∀ η, |Pr.E (gXi Ps innerC0 η) / (ν * Ps ^ 2)| ≤ 1 / 2) ∧
    (∀ η, |(Pr.Sr hν0).f (gXi Ps innerC0 η) / Ps| ≤ 2 * InnerCount.CwDecay) ∧
    (∀ η, Z ≤ |η| → |(Pr.Sr hν0).f (gXi Ps innerC0 η) / Ps| ≤ 1 / Ps ^ 20) ∧
    (∀ η, |η| ≤ Z → |(Pr.Sr hν0).f (gXi Ps innerC0 η) / Ps - uVec η| ≤
      3 * InnerCount.CwDecay * C * a ^ 6 / Ps) ∧
    (∀ η, |η| ≤ 2 * D →
      |Pr.E (xof Ps innerC0 η) / (ν * Ps ^ 2) - innerQ η| ≤ Cε * a ^ 8 / Ps ∧
      |a * (1 - ν) * xof Ps innerC0 η / (ν * Ps)| ≤ Cε * a ^ 8 / Ps ∧
      |a ^ 2 * (2 - ν) * xof Ps innerC0 η ^ 2 / (4 * ν * Ps ^ 2) - a / (2 * Ps ^ 2) - Pr.μ / (ν * Ps ^ 2)| ≤
        Cε * a ^ 8 / Ps ∧
      |a ^ 2 * xof Ps innerC0 η ^ 2 / (4 * Ps ^ 2) - a / (2 * Ps ^ 2)| ≤ Cε * a ^ 8 / Ps) := by
  intro a Z D Cε hν0
  have ha50 : 50000 ≤ a := Fa.ha
  have ha1 : 1 ≤ a := by linarith only [ha50]
  have ha0 : 0 < a := by linarith only [ha50]
  have hlogβ : 10 ^ 6 ≤ Real.log β := Fa.hlog
  have hβ0 : 0 < β := Fa.hβ
  have hlogPs : 10 ^ 6 ≤ Real.log Ps := hlogβ.trans (Real.log_le_log hβ0 hβP)
  have hPs1 : 1 ≤ Ps := by
    have : (16 : ℝ) ≤ Ps := by
      have := (le_max_right _ _).trans ((le_max_left _ _).trans hPs_big)
      have ha8 : (0 : ℝ) ≤ a ^ 8 := by positivity
      linarith only [this, ha8, abs_nonneg innerC0]
    linarith only [this]
  have hPs100 : 100 ≤ Ps := by
    have := (le_max_left _ _).trans ((le_max_left _ _).trans hPs_big)
    nlinarith only [this, hKZ2000, hlogPs]
  have hZpos : 2000 * 10 ^ 6 ≤ Z := by
    show 2000 * 10 ^ 6 ≤ KZ * Real.log Ps; nlinarith only [hKZ2000, hlogPs]
  have hc0_bd : |innerC0| ≤ 10 := by
    have ⟨h1, h2⟩ := innerC0_bounds
    rw [abs_le]; constructor <;> linarith only [h1, h2]
  have hPb0 : 0 < Pstar a := Fa.Pb_pos
  have hPb_ge : Ps / 2 ≤ Pstar a := by
    have hε : 10 ^ 28 * asmEps K K' β ν ≤ 1 / 2 := by
      have hcz : 2000 ≤ cutZ β ^ 5 := by
        have h6 : (6 : ℝ) ≤ cutZ β := by unfold cutZ; linarith only [hlogβ]
        calc (2000 : ℝ) ≤ 6 ^ 5 := by norm_num
          _ ≤ cutZ β ^ 5 := pow_le_pow_left₀ (by norm_num) h6 5
      have h1 : 10 ^ 25 * asmEps K K' β ν * 2000 ≤ 10 ^ 25 * asmEps K K' β ν * cutZ β ^ 5 :=
        mul_le_mul_of_nonneg_left hcz (by have := Fa.hε0; positivity)
      have h2 : 10 ^ 28 * asmEps K K' β ν = (1 / 2) * (10 ^ 25 * asmEps K K' β ν * 2000) := by ring
      linarith only [Fa.hsmall, h1, h2]
    have hr := (abs_le.mp hratio).2
    have h2 : Ps / Pstar a ≤ 2 := by linarith only [hr, hε]
    rw [div_le_iff₀ hPb0] at h2; linarith only [h2]
  -- (1) Global `|q_β(η)| ≤ 1/2`
  have hq_glob : ∀ η, |Pr.E (gXi Ps innerC0 η) / (ν * Ps ^ 2)| ≤ 1 / 2 := fun η => by
    have hE0 : 0 ≤ Pr.E (gXi Ps innerC0 η) := Pr.hE0 _
    have hEb : Pr.E (gXi Ps innerC0 η) ≤ ν * Ps ^ 2 / 2 := by
      rw [hPE, hPs_eq]; linarith only [family_hEb hν0 hmax (gXi (asmP K K' β ν y ξm) innerC0 η)]
    rw [abs_of_nonneg (div_nonneg hE0 (by positivity)), div_le_iff₀ (by positivity)]
    linarith only [hEb]
  -- Auxiliary: `Pr.E x` and `Pr.F x` evaluations for `x > 0`
  have hE_pos_eq : ∀ x, 0 ≤ x → Pr.E x = Real.exp (asmW K K' β ν y x) := fun x hx => by
    rw [hPE, profE, max_eq_left hx]
  have hF_pos_eq : ∀ x, 0 ≤ x → Pr.F x = Real.exp (asmW K K' β ν y x) * asmF K K' β ν y x := fun x hx => by
    rw [hPF, profE, max_eq_left hx]
  have hw_nonneg : ∀ x, 0 ≤ (Pr.Sr hν0).f x := fun x => Real.sqrt_nonneg _
  have hw_sq : ∀ x, ((Pr.Sr hν0).f x / Ps) ^ 2 = ν⁻¹ * Pr.F x / Ps ^ 2 := fun x => by
    rw [div_pow]
    show (Real.sqrt (ν⁻¹ * Pr.F x)) ^ 2 / Ps ^ 2 = _
    rw [Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 x))]
  -- Window comparisons: `-Z > innerC0 - Ps / 2`, `xof (-Z) < aEll`, `aR < xof Z`
  have hZ_in : innerC0 - Ps / 2 ≤ -Z := by
    have h1 : 100 * Z ≤ Ps := by
      have h0 : 100 * KZ * Real.log Ps ≤ Ps := (le_max_left _ _).trans ((le_max_left _ _).trans hPs_big)
      show 100 * (KZ * Real.log Ps) ≤ Ps; linarith only [h0]
    linarith only [h1, hZpos, hc0_bd, le_abs_self innerC0, neg_abs_le innerC0]
  have hcutZ_le : cutZ β ≤ 6 * Real.log Ps := by
    unfold cutZ; exact mul_le_mul_of_nonneg_left (Real.log_le_log hβ0 hβP) (by norm_num)
  have hxZ_lt_ell : xof Ps innerC0 (-Z) ≤ aEll β y := by
    have h1 : aEll β y = 1 - (cutZ β + innerC0) / Pstar a := by
      have := Fa.hηℓ
      field_simp [hPb0.ne'] at this ⊢; linarith only [this]
    rw [h1]; unfold xof
    have h2 : (cutZ β + innerC0) / Pstar a ≤ (Z + innerC0) / Ps := by
      have hnum : 2 * (cutZ β + innerC0) ≤ Z + innerC0 := by
        have hcz0 : 0 ≤ cutZ β := by unfold cutZ; linarith only [hlogβ]
        have : 12 * Real.log Ps ≤ Z / 2 := by show 12 * Real.log Ps ≤ KZ * Real.log Ps / 2; nlinarith only [hKZ2000, hlogPs]
        linarith only [hcutZ_le, this, hZpos, hc0_bd, le_abs_self innerC0, neg_abs_le innerC0]
      calc (cutZ β + innerC0) / Pstar a
          ≤ (cutZ β + innerC0) / (Ps / 2) := by
            have hnn : 0 ≤ cutZ β + innerC0 := by
              unfold cutZ; linarith only [hlogβ, hc0_bd, neg_abs_le innerC0]
            exact div_le_div_of_nonneg_left hnn (by positivity) hPb_ge
        _ = 2 * (cutZ β + innerC0) / Ps := by ring
        _ ≤ (Z + innerC0) / Ps := div_le_div_of_nonneg_right hnum hPs0.le
    have hneg : (-Z - innerC0) / Ps = -((Z + innerC0) / Ps) := by ring
    linarith only [h2, hneg]
  have haR_lt_xZ : aR β y < xof Ps innerC0 Z := by
    have h1 : aR β y = 1 + (cutZ β - innerC0) / Pstar a := by
      have := Fa.hηR
      field_simp [hPb0.ne'] at this ⊢; linarith only [this]
    rw [h1]; unfold xof
    have h2 : (cutZ β - innerC0) / Pstar a < (Z - innerC0) / Ps := by
      have hnum : 2 * (cutZ β - innerC0) < Z - innerC0 := by
        have : 12 * Real.log Ps ≤ Z / 2 := by show 12 * Real.log Ps ≤ KZ * Real.log Ps / 2; nlinarith only [hKZ2000, hlogPs]
        linarith only [hcutZ_le, this, hZpos, hc0_bd, le_abs_self innerC0, neg_abs_le innerC0]
      calc (cutZ β - innerC0) / Pstar a
          ≤ (cutZ β - innerC0) / (Ps / 2) := by
            have hnn : 0 ≤ cutZ β - innerC0 := by
              unfold cutZ; linarith only [hlogβ, hc0_bd, le_abs_self innerC0]
            exact div_le_div_of_nonneg_left hnn (by positivity) hPb_ge
        _ = 2 * (cutZ β - innerC0) / Ps := by ring
        _ < (Z - innerC0) / Ps := div_lt_div_of_pos_right hnum hPs0
    linarith only [h2]
  -- (3) Pointwise tail bound `|η| ≥ Z → |w_β η| ≤ 1 / Ps ^ 20`
  have hw_tail : ∀ η, Z ≤ |η| → |(Pr.Sr hν0).f (gXi Ps innerC0 η) / Ps| ≤ 1 / Ps ^ 20 := by
    intro η hη
    rw [abs_of_nonneg (div_nonneg (hw_nonneg _) hPs0.le)]
    have hsq_goal : ((Pr.Sr hν0).f (gXi Ps innerC0 η) / Ps) ^ 2 ≤ (1 / Ps ^ 20) ^ 2 := by
      rw [hw_sq, div_pow, one_pow, show (Ps ^ 20) ^ 2 = Ps ^ 40 by ring]
      set x := gXi Ps innerC0 η with hxd
      have hx0 : 0 < x := gXi_pos hPs0 η
      rw [hF_pos_eq x hx0.le]
      rcases le_or_gt 0 η with hη0 | hη0
      · -- Right tail `η ≥ Z`
        have hηZ : Z ≤ η := by rwa [abs_of_nonneg hη0] at hη
        have hge : innerC0 - Ps / 2 ≤ η := by linarith only [hZ_in, hZpos, hηZ]
        have hx_eq : x = xof Ps innerC0 η := gXi_of_ge hge
        have hx_ge_xZ : xof Ps innerC0 Z ≤ x := by
          rw [hx_eq]; unfold xof; exact add_le_add_right (div_le_div_of_nonneg_right (by linarith only [hηZ]) hPs0.le) 1
        have hx_gt_R : aR β y < x := lt_of_lt_of_le haR_lt_xZ hx_ge_xZ
        rcases le_or_gt x 2 with hx2 | hx2
        · -- Subcase `aR < x ≤ 2`
          have hE_le : ν⁻¹ * Real.exp (asmW K K' β ν y x) ≤ Ps ^ 2 / 2 := by
            have h1 : Real.exp (asmW K K' β ν y x) ≤ ν * Ps ^ 2 / 2 := by
              rw [← hE_pos_eq x hx0.le, hPE, hPs_eq]; linarith only [family_hEb hν0 hmax x]
            rw [inv_mul_eq_div, div_le_iff₀ hν0]; linarith only [h1]
          have hf_le : asmF K K' β ν y x ≤ hotA β y.1 y.2.1 * Real.exp (-(Pstar a * (x - aR β y) / 20)) :=
            Fa.hotf12 x ⟨hx_gt_R, hx2⟩
          have hA_le : hotA β y.1 y.2.1 ≤ 1 := by
            have hβ2 : 2 ≤ β := by
              have : Real.exp 1 ≤ β := by
                rw [← Real.log_le_log_iff (Real.exp_pos 1) hβ0, Real.log_exp]; linarith only [hlogβ]
              linarith only [this, Real.add_one_le_exp (1 : ℝ)]
            have h1 := Fa.hA.2
            have h2 : (6 : ℝ) / β ^ 3 ≤ 1 := by
              rw [div_le_one (by positivity)]
              have hsq : 4 ≤ β ^ 2 := by nlinarith only [hβ2]
              nlinarith only [hβ2, hsq, show β ^ 3 = β * β ^ 2 by ring]
            linarith only [h1, h2]
          have hexp_arg : 40 * Real.log Ps ≤ Pstar a * (x - aR β y) / 20 := by
            have hR_eq : Pstar a * (aR β y - 1) = cutZ β - innerC0 := by linarith only [Fa.hηR]
            have hx_sub : x - 1 = (η - innerC0) / Ps := by rw [hx_eq]; unfold xof; ring
            have hprod : Pstar a * (x - aR β y) = Pstar a / Ps * (η - innerC0) - (cutZ β - innerC0) := by
              have : Pstar a * (x - aR β y) = Pstar a * (x - 1) - Pstar a * (aR β y - 1) := by ring
              rw [this, hx_sub, hR_eq]; ring
            have hrat : 1 / 2 ≤ Pstar a / Ps := by rw [le_div_iff₀ hPs0]; linarith only [hPb_ge]
            have hηc : 0 ≤ η - innerC0 := by linarith only [hηZ, hZpos, hc0_bd, le_abs_self innerC0]
            have hmul : 1 / 2 * (Z - innerC0) ≤ Pstar a / Ps * (η - innerC0) :=
              mul_le_mul hrat (by linarith only [hηZ]) (by linarith only [hZpos, hc0_bd, le_abs_self innerC0]) (by positivity)
            have hZ1 : 2000 * Real.log Ps ≤ Z := by show 2000 * Real.log Ps ≤ KZ * Real.log Ps; nlinarith only [hKZ2000, hlogPs]
            linarith only [hprod, hmul, hZ1, hcutZ_le, hc0_bd, le_abs_self innerC0, neg_abs_le innerC0, hlogPs]
          have hexp_le : Real.exp (-(Pstar a * (x - aR β y) / 20)) ≤ 1 / Ps ^ 40 := by
            calc Real.exp (-(Pstar a * (x - aR β y) / 20))
                ≤ Real.exp (-(40 * Real.log Ps)) := Real.exp_le_exp.mpr (by linarith only [hexp_arg])
              _ = (Real.exp (40 * Real.log Ps))⁻¹ := Real.exp_neg _
              _ = ((Real.exp (Real.log Ps)) ^ 40)⁻¹ := by
                  rw [← Real.exp_nat_mul]; norm_cast
              _ = 1 / Ps ^ 40 := by rw [Real.exp_log hPs0, one_div]
          have hf_le' : asmF K K' β ν y x ≤ 1 / Ps ^ 40 := by
            calc asmF K K' β ν y x
                ≤ hotA β y.1 y.2.1 * Real.exp (-(Pstar a * (x - aR β y) / 20)) := hf_le
              _ ≤ 1 * (1 / Ps ^ 40) := mul_le_mul hA_le hexp_le (Real.exp_pos _).le zero_le_one
              _ = 1 / Ps ^ 40 := one_mul _
          calc ν⁻¹ * (Real.exp (asmW K K' β ν y x) * asmF K K' β ν y x) / Ps ^ 2
              = (ν⁻¹ * Real.exp (asmW K K' β ν y x)) * asmF K K' β ν y x / Ps ^ 2 := by ring
            _ ≤ (Ps ^ 2 / 2) * (1 / Ps ^ 40) / Ps ^ 2 := by
                have hnn : 0 ≤ asmF K K' β ν y x := (Fa.fpos x hx0.le).le
                exact div_le_div_of_nonneg_right
                  (mul_le_mul hE_le hf_le' hnn (by positivity)) (sq_nonneg Ps)
            _ = (1 / 2) * (1 / Ps ^ 40) := by field_simp
            _ ≤ 1 / Ps ^ 40 := by
                have hnn : (0 : ℝ) ≤ 1 / Ps ^ 40 := by positivity
                linarith only [hnn]
        · -- Subcase `x > 2`
          have hE_le : Real.exp (asmW K K' β ν y x) ≤ 24 * Ps ^ 2 / x ^ 2 := by
            have h1 := (Fa.hotE x hx_gt_R.le).2
            have h2 : Pstar a ^ 2 ≤ 4 * Ps ^ 2 := by nlinarith only [hPstar, hPb0, hPs0]
            calc Real.exp (asmW K K' β ν y x) ≤ 6 * Pstar a ^ 2 / x ^ 2 := h1
              _ ≤ 6 * (4 * Ps ^ 2) / x ^ 2 := by gcongr
              _ = 24 * Ps ^ 2 / x ^ 2 := by ring
          have hf_le : asmF K K' β ν y x ≤ hotA β y.1 y.2.1 * Real.exp (-(Pstar a / 25)) *
              (x / 2) ^ (mMu K ν a y.2.2.1 / a) := Fa.hotf2 x hx2.le
          have hrpow : (x / 2) ^ (mMu K ν a y.2.2.1 / a) ≤ x ^ 2 := by
            have hx1 : 1 ≤ x / 2 := by linarith only [hx2]
            have hmu_le : mMu K ν a y.2.2.1 / a ≤ 2 := by
              rw [div_le_iff₀ ha0]; linarith only [Fa.hμ.2, ha0]
            calc (x / 2) ^ (mMu K ν a y.2.2.1 / a)
                ≤ (x / 2) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hmu_le
              _ = (x / 2) ^ (2 : ℕ) := by norm_cast
              _ ≤ x ^ 2 := by nlinarith only [hx2]
          have hA_le : hotA β y.1 y.2.1 ≤ 1 := by
            have hβ2 : 2 ≤ β := by
              have : Real.exp 1 ≤ β := by
                rw [← Real.log_le_log_iff (Real.exp_pos 1) hβ0, Real.log_exp]; linarith only [hlogβ]
              linarith only [this, Real.add_one_le_exp (1 : ℝ)]
            have h1 := Fa.hA.2
            have h2 : (6 : ℝ) / β ^ 3 ≤ 1 := by
              rw [div_le_one (by positivity)]
              have hsq : 4 ≤ β ^ 2 := by nlinarith only [hβ2]
              nlinarith only [hβ2, hsq, show β ^ 3 = β * β ^ 2 by ring]
            linarith only [h1, h2]
          have hexp_le : Real.exp (-(Pstar a / 25)) ≤ 1 / Ps ^ 42 := by
            have h1 : 42 * Real.log Ps ≤ Pstar a / 25 := by
              have h2 : 100 * (2000 * Real.log Ps) ≤ Ps := by
                have := (le_max_left _ _).trans ((le_max_left _ _).trans hPs_big)
                nlinarith only [this, hKZ2000, hlogPs]
              linarith only [h2, hPb_ge, hlogPs]
            calc Real.exp (-(Pstar a / 25))
                ≤ Real.exp (-(42 * Real.log Ps)) := Real.exp_le_exp.mpr (by linarith only [h1])
              _ = (Real.exp (42 * Real.log Ps))⁻¹ := Real.exp_neg _
              _ = ((Real.exp (Real.log Ps)) ^ 42)⁻¹ := by
                  rw [← Real.exp_nat_mul]; norm_cast
              _ = 1 / Ps ^ 42 := by rw [Real.exp_log hPs0, one_div]
          have hprod_le : Real.exp (asmW K K' β ν y x) * asmF K K' β ν y x ≤ 24 * Ps ^ 2 / Ps ^ 42 := by
            have hf1 : asmF K K' β ν y x ≤ (1 / Ps ^ 42) * x ^ 2 := by
              calc asmF K K' β ν y x
                  ≤ hotA β y.1 y.2.1 * Real.exp (-(Pstar a / 25)) * (x / 2) ^ (mMu K ν a y.2.2.1 / a) := hf_le
                _ ≤ (1 * (1 / Ps ^ 42)) * x ^ 2 :=
                    mul_le_mul (mul_le_mul hA_le hexp_le (Real.exp_pos _).le zero_le_one) hrpow (by positivity) (by positivity)
                _ = (1 / Ps ^ 42) * x ^ 2 := by ring
            calc Real.exp (asmW K K' β ν y x) * asmF K K' β ν y x
                ≤ (24 * Ps ^ 2 / x ^ 2) * ((1 / Ps ^ 42) * x ^ 2) :=
                  mul_le_mul hE_le hf1 (Fa.fpos x hx0.le).le (by positivity)
              _ = 24 * Ps ^ 2 / Ps ^ 42 := by field_simp
          calc ν⁻¹ * (Real.exp (asmW K K' β ν y x) * asmF K K' β ν y x) / Ps ^ 2
              ≤ 2 * (24 * Ps ^ 2 / Ps ^ 42) / Ps ^ 2 := by
                have hνinv : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith only [hν1]
                exact div_le_div_of_nonneg_right
                  (mul_le_mul hνinv hprod_le (mul_nonneg (Real.exp_pos _).le (Fa.fpos x hx0.le).le) (by norm_num))
                  (sq_nonneg Ps)
            _ = 48 / Ps ^ 42 := by field_simp; ring
            _ ≤ 1 / Ps ^ 40 := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                have hsq : 48 ≤ Ps ^ 2 := by nlinarith only [hPs100]
                calc 48 * Ps ^ 40 ≤ Ps ^ 2 * Ps ^ 40 := mul_le_mul_of_nonneg_right hsq (by positivity)
                  _ = 1 * Ps ^ 42 := by ring
      · -- Left tail `η ≤ -Z`
        have hηZ : η ≤ -Z := by rw [abs_of_neg hη0] at hη; linarith only [hη]
        have hx_le_xZ : x ≤ xof Ps innerC0 (-Z) := by
          have h1 : gXi Ps innerC0 η ≤ gXi Ps innerC0 (-Z) := (strictMono_gXi hPs0).monotone hηZ
          rwa [gXi_of_ge hZ_in] at h1
        have hx_cold : x ∈ Icc 0 (aEll β y) := ⟨hx0.le, hx_le_xZ.trans hxZ_lt_ell⟩
        have hE_le : Real.exp (asmW K K' β ν y x) ≤ Ps ^ (-(50 : ℝ)) :=
          hKN_le x ⟨hx0.le, hx_le_xZ⟩
        have hE_le' : Real.exp (asmW K K' β ν y x) ≤ 1 / Ps ^ 50 := by
          rwa [Real.rpow_neg hPs0.le, show (50 : ℝ) = ((50 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast, ← one_div] at hE_le
        have hf_le : asmF K K' β ν y x ≤ 2 * ν * Ps := by
          obtain ⟨hfeq, -, -, hU2, -⟩ := Fa.cold x hx_cold
          rw [hfeq]
          have : β * ν * (cPiece K K' β ν y).1 x ≤ Ps * ν * 2 := by
            have h1 : β * ν ≤ Ps * ν := mul_le_mul_of_nonneg_right hβP hν0.le
            exact mul_le_mul h1 hU2 (Fa.cold x hx_cold).2.2.1.le (by positivity)
          linarith only [this]
        calc ν⁻¹ * (Real.exp (asmW K K' β ν y x) * asmF K K' β ν y x) / Ps ^ 2
            ≤ ν⁻¹ * ((1 / Ps ^ 50) * (2 * ν * Ps)) / Ps ^ 2 := by
              exact div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (mul_le_mul hE_le' hf_le (Fa.fpos x hx0.le).le (by positivity))
                  (inv_nonneg.mpr hν0.le))
                (sq_nonneg Ps)
          _ = 2 / Ps ^ 51 := by field_simp
          _ ≤ 1 / Ps ^ 40 := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have hpow : 2 ≤ Ps ^ 11 := by
                calc (2 : ℝ) ≤ Ps := by linarith only [hPs100]
                  _ = Ps ^ 1 := (pow_one Ps).symm
                  _ ≤ Ps ^ 11 := pow_le_pow_right₀ hPs1 (by norm_num)
              calc 2 * Ps ^ 40 ≤ Ps ^ 11 * Ps ^ 40 := mul_le_mul_of_nonneg_right hpow (by positivity)
                _ = 1 * Ps ^ 51 := by ring
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq_goal
  -- (4) Window weight comparison `|η| ≤ Z → |w_β η - uVec η| ≤ 3 * CwDecay * C * a^6 / Ps`
  have hw_win : ∀ η, |η| ≤ Z →
      |(Pr.Sr hν0).f (gXi Ps innerC0 η) / Ps - uVec η| ≤ 3 * InnerCount.CwDecay * C * a ^ 6 / Ps := by
    intro η hη
    have hge : innerC0 - Ps / 2 ≤ η := by linarith only [hZ_in, (abs_le.mp hη).1]
    have hx_eq : gXi Ps innerC0 η = xof Ps innerC0 η := gXi_of_ge hge
    have hx0 : 0 < xof Ps innerC0 η := by rw [← hx_eq]; exact gXi_pos hPs0 η
    obtain ⟨hqr, hfr⟩ := hrel η hη
    have hsmall : C * a ^ 6 / Ps ≤ 1 / 8 := by
      have h1 : 8 * C * a ^ 6 ≤ Ps := (le_max_left _ _).trans ((le_max_right _ _).trans hPs_big)
      rw [div_le_iff₀ hPs0]; linarith only [h1]
    have hq_pos : 0 < innerQ η := innerQ_pos' η
    have hθ_pos : 0 < innerTheta η := innerTheta_pos η
    have hmQ_nn : 0 ≤ momQ K K' β ν y Ps η := by unfold momQ; positivity
    have hmF_nn : 0 ≤ momF K K' β ν y Ps η := by unfold momF; exact (Fa.fpos _ hx0.le).le
    have hprod_eq : ((Pr.Sr hν0).f (gXi Ps innerC0 η) / Ps) =
        Real.sqrt (momQ K K' β ν y Ps η * momF K K' β ν y Ps η) := by
      have hsq1 : ((Pr.Sr hν0).f (gXi Ps innerC0 η) / Ps) ^ 2 =
          momQ K K' β ν y Ps η * momF K K' β ν y Ps η := by
        rw [hw_sq, hx_eq, hF_pos_eq _ hx0.le]; unfold momQ momF xof; field_simp
      have hL : 0 ≤ (Pr.Sr hν0).f (gXi Ps innerC0 η) / Ps := div_nonneg (hw_nonneg _) hPs0.le
      rw [← hsq1, Real.sqrt_sq hL]
    have hu_eq : uVec η = Real.sqrt (innerQ η * innerTheta η) := by
      unfold uVec thV; rw [mul_comm]
    set rq := momQ K K' β ν y Ps η / innerQ η
    set rf := momF K K' β ν y Ps η / innerTheta η
    have hrq0 : 0 ≤ rq := div_nonneg hmQ_nn hq_pos.le
    have hrf0 : 0 ≤ rf := div_nonneg hmF_nn hθ_pos.le
    have hfac : (Pr.Sr hν0).f (gXi Ps innerC0 η) / Ps = Real.sqrt (rq * rf) * uVec η := by
      rw [hprod_eq, hu_eq, ← Real.sqrt_mul (mul_nonneg hrq0 hrf0)]
      congr 1; simp only [rq, rf]; field_simp [hq_pos.ne', hθ_pos.ne']
    have hrr : |rq * rf - 1| ≤ 3 * C * a ^ 6 / Ps := by
      have h1 : rq * rf - 1 = (rq - 1) * (rf - 1) + (rq - 1) + (rf - 1) := by ring
      rw [h1]
      have htri : |(rq - 1) * (rf - 1) + (rq - 1) + (rf - 1)| ≤
          |rq - 1| * |rf - 1| + |rq - 1| + |rf - 1| := by
        calc _ ≤ |(rq - 1) * (rf - 1) + (rq - 1)| + |rf - 1| := abs_add_le _ _
          _ ≤ |(rq - 1) * (rf - 1)| + |rq - 1| + |rf - 1| := by linarith [abs_add_le ((rq - 1) * (rf - 1)) (rq - 1)]
          _ = _ := by rw [abs_mul]
      have hmul : |rq - 1| * |rf - 1| ≤ (1 / 8) * (C * a ^ 6 / Ps) :=
        mul_le_mul (hqr.trans hsmall) hfr (abs_nonneg _) (by norm_num)
      have hqr' : |rq - 1| ≤ C * a ^ 6 / Ps := hqr
      have hfr' : |rf - 1| ≤ C * a ^ 6 / Ps := hfr
      have hnn : 0 ≤ C * a ^ 6 / Ps := by positivity
      have h3 : 3 * C * a ^ 6 / Ps = 3 * (C * a ^ 6 / Ps) := by ring
      linarith only [htri, hmul, hqr', hfr', hnn, h3]
    have hu_le : uVec η ≤ InnerCount.CwDecay := by
      have h1 := InnerCount.uVec_le_exp_neg_third η
      have h2 : Real.exp (-|η| / 3) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg η])
      have h3 := InnerCount.CwDecay_pos
      nlinarith only [h1, h2, h3]
    rw [hfac, show Real.sqrt (rq * rf) * uVec η - uVec η = (Real.sqrt (rq * rf) - 1) * uVec η by ring,
      abs_mul, abs_of_nonneg (uVec_nonneg η)]
    calc |Real.sqrt (rq * rf) - 1| * uVec η
        ≤ |rq * rf - 1| * InnerCount.CwDecay :=
          mul_le_mul (abs_sqrt_sub_one_le (mul_nonneg hrq0 hrf0)) hu_le (uVec_nonneg η) (abs_nonneg _)
      _ ≤ (3 * C * a ^ 6 / Ps) * InnerCount.CwDecay :=
          mul_le_mul_of_nonneg_right hrr InnerCount.CwDecay_pos.le
      _ = 3 * InnerCount.CwDecay * C * a ^ 6 / Ps := by ring
  -- (2) Global `|w_β η| ≤ 2 * CwDecay`
  have hw_glob : ∀ η, |(Pr.Sr hν0).f (gXi Ps innerC0 η) / Ps| ≤ 2 * InnerCount.CwDecay := fun η => by
    by_cases hη : |η| ≤ Z
    · have h1 := hw_win η hη
      have hu_le : uVec η ≤ InnerCount.CwDecay := by
        have := InnerCount.uVec_le_exp_neg_third η
        have h2 : Real.exp (-|η| / 3) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg η])
        have h3 := InnerCount.CwDecay_pos
        nlinarith only [this, h2, h3]
      have hsmall : 3 * InnerCount.CwDecay * C * a ^ 6 / Ps ≤ InnerCount.CwDecay := by
        have h2 : 8 * C * a ^ 6 ≤ Ps := (le_max_left _ _).trans ((le_max_right _ _).trans hPs_big)
        rw [div_le_iff₀ hPs0]
        have hCa0 : 0 ≤ C * a ^ 6 := by positivity
        nlinarith only [h2, InnerCount.CwDecay_pos, hCa0]
      have htri : |(Pr.Sr hν0).f (gXi Ps innerC0 η) / Ps| ≤
          |(Pr.Sr hν0).f (gXi Ps innerC0 η) / Ps - uVec η| + uVec η := by
        have := abs_add_le ((Pr.Sr hν0).f (gXi Ps innerC0 η) / Ps - uVec η) (uVec η)
        rw [sub_add_cancel, abs_of_nonneg (uVec_nonneg η)] at this; exact this
      linarith only [htri, h1, hu_le, hsmall]
    · have h1 := hw_tail η (not_le.mp hη).le
      have h2 : 1 / Ps ^ 20 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ hPs1
      have h3 : (1 : ℝ) ≤ InnerCount.CwDecay := le_max_left _ _
      linarith only [h1, h2, h3]
  -- (5) Coefficient bounds on `|η| ≤ 2 * D`
  have hloc : ∀ η, |η| ≤ 2 * D →
      |Pr.E (xof Ps innerC0 η) / (ν * Ps ^ 2) - innerQ η| ≤ Cε * a ^ 8 / Ps ∧
      |a * (1 - ν) * xof Ps innerC0 η / (ν * Ps)| ≤ Cε * a ^ 8 / Ps ∧
      |a ^ 2 * (2 - ν) * xof Ps innerC0 η ^ 2 / (4 * ν * Ps ^ 2) - a / (2 * Ps ^ 2) - Pr.μ / (ν * Ps ^ 2)| ≤
        Cε * a ^ 8 / Ps ∧
      |a ^ 2 * xof Ps innerC0 η ^ 2 / (4 * Ps ^ 2) - a / (2 * Ps ^ 2)| ≤ Cε * a ^ 8 / Ps := by
    intro η hη
    have hDP : 2 * D + |innerC0| ≤ Ps / 4 := by
      have h0 : 16 * a ^ 8 + 16 * |innerC0| + 16 ≤ Ps :=
        (le_max_right _ _).trans ((le_max_left _ _).trans hPs_big)
      have ha8 : 0 ≤ a ^ 8 := by positivity
      show 2 * a ^ 8 + |innerC0| ≤ Ps / 4
      linarith only [h0, ha8, abs_nonneg innerC0]
    have hx_bd : 3 / 4 ≤ xof Ps innerC0 η ∧ xof Ps innerC0 η ≤ 5 / 4 := by
      unfold xof
      have h1 : |η - innerC0| ≤ Ps / 4 := by
        calc |η - innerC0| ≤ |η| + |innerC0| := abs_sub η innerC0
          _ ≤ 2 * D + |innerC0| := by linarith only [hη]
          _ ≤ Ps / 4 := hDP
      have h2 : |(η - innerC0) / Ps| ≤ 1 / 4 := by
        rw [abs_div, abs_of_pos hPs0, div_le_iff₀ hPs0]; linarith only [h1]
      constructor <;> linarith only [(abs_le.mp h2).1, (abs_le.mp h2).2]
    have hx0 : 0 ≤ xof Ps innerC0 η := by linarith only [hx_bd.1]
    have hCε_ge : (10 ^ 33 : ℝ) ≤ Cε := by simp only [Cε]; linarith only [hC0]
    have ha_pow : ∀ k : ℕ, k ≤ 8 → a ^ k ≤ a ^ 8 := fun k hk => pow_le_pow_right₀ ha1 hk
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- `|q_β(xof η) - innerQ η| ≤ Cε * a ^ 8 / Ps`
      by_cases hwin : |η| ≤ Z
      · have hqr := (hrel η hwin).1
        have hqeq : Pr.E (xof Ps innerC0 η) / (ν * Ps ^ 2) = momQ K K' β ν y Ps η := by
          rw [hE_pos_eq _ hx0]; rfl
        rw [hqeq]
        have hqpos := innerQ_pos' η
        have hqhalf := innerQ_le_half η
        have hfac : momQ K K' β ν y Ps η - innerQ η =
            innerQ η * (momQ K K' β ν y Ps η / innerQ η - 1) := by field_simp [hqpos.ne']
        rw [hfac, abs_mul, abs_of_pos hqpos]
        calc innerQ η * |momQ K K' β ν y Ps η / innerQ η - 1|
            ≤ (1 / 2) * (C * a ^ 6 / Ps) := mul_le_mul hqhalf hqr (abs_nonneg _) (by norm_num)
          _ = (1 / 2) * C * a ^ 6 / Ps := by ring
          _ ≤ Cε * a ^ 8 / Ps := by
              have ha68 : a ^ 6 ≤ a ^ 8 := ha_pow 6 (by norm_num)
              rw [div_le_div_iff_of_pos_right hPs0]
              have hC_le : C ≤ Cε := by simp only [Cε]; norm_num
              nlinarith only [ha68, hC0, hC_le, pow_nonneg ha0.le 8]
      · rcases le_or_gt 0 η with hη0 | hη0
        · -- Hot side `Z < η ≤ 2 D`
          have hηZ : Z < η := by rw [abs_of_nonneg hη0] at hwin; exact lt_of_not_ge hwin
          set x := xof Ps innerC0 η
          have hx_gt_R : aR β y < x := lt_of_lt_of_le haR_lt_xZ (by
            unfold xof; exact add_le_add_right (div_le_div_of_nonneg_right (by linarith only [hηZ]) hPs0.le) 1)
          have hq_up : Pr.E x / (ν * Ps ^ 2) ≤ 1 / 2 := by
            have hge : innerC0 - Ps / 2 ≤ η := by
              have hη1 := (abs_le.mp hη).1
              linarith only [hη1, hDP, le_abs_self innerC0, neg_abs_le innerC0, hPs0]
            have h1 := (abs_le.mp (hq_glob η)).2
            rwa [gXi_of_ge hge] at h1
          -- Lower bound on `asmW x` by MVT from `aR β y` using `asmW' ξ ≥ -2 / ξ ≥ -2`
          have hw_diff : -2 * (x - aR β y) ≤ asmW K K' β ν y x - asmW K K' β ν y (aR β y) := by
            have hderiv : ∀ t ∈ Icc (aR β y) x, HasDerivAt (asmW K K' β ν y) (asmW' K K' β ν y t) t :=
              fun t ht => (Fa.ode t (by linarith only [Fa.hR1, ht.1])).2.2.1
            have hcont : ContinuousOn (asmW K K' β ν y) (Icc (aR β y) x) :=
              fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
            obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (asmW K K' β ν y) (asmW' K K' β ν y)
              hx_gt_R hcont (fun t ht => hderiv t ⟨ht.1.le, ht.2.le⟩)
            have hc1 : 1 ≤ c := by linarith only [Fa.hR1, hc.1]
            have hwc : -2 ≤ asmW' K K' β ν y c := by
              have h1 := Fa.hotw' c hc.1
              have h2 : 2 / c ≤ 2 := by rw [div_le_iff₀ (by linarith only [hc1])]; linarith only [hc1]
              linarith only [h1, h2]
            rw [hslope, le_div_iff₀ (sub_pos.mpr hx_gt_R)] at hwc
            linarith only [hwc]
          have hdx : x - aR β y ≤ 3 * a ^ 8 / Ps := by
            have h1 : x - 1 ≤ (2 * D + |innerC0|) / Ps := by
              show xof Ps innerC0 η - 1 ≤ _; unfold xof
              rw [add_sub_cancel_left]
              exact div_le_div_of_nonneg_right (by linarith only [hη, abs_sub η innerC0, (abs_le.mp hη).2, neg_abs_le innerC0]) hPs0.le
            have h2 : |innerC0| ≤ a ^ 8 := by
              have : (10 : ℝ) ≤ a ^ 8 := by
                calc (10 : ℝ) ≤ a := by linarith only [ha50]
                  _ = a ^ 1 := (pow_one a).symm
                  _ ≤ a ^ 8 := ha_pow 1 (by norm_num)
              linarith only [hc0_bd, this]
            have h3 : (2 * a ^ 8 + |innerC0|) / Ps ≤ 3 * a ^ 8 / Ps :=
              div_le_div_of_nonneg_right (by linarith only [h2]) hPs0.le
            linarith only [Fa.hR1, h1, h3]
          have hε_a3 : asmEps K K' β ν ≤ 288 * a ^ 3 / Ps := by
            have h1 : cutZ β ≤ 6 * a := by
              unfold cutZ
              have h2 : Real.log β ≤ a := by
                have := (abs_le.mp Fa.haβ).1
                have hlp : 0 < Real.log β := by linarith only [hlogβ]
                have hll : Real.log (Real.log β) ≤ Real.log β / 2 := by
                  have hle := Real.log_le_sub_one_of_pos (show 0 < Real.log β / 2 by positivity)
                  have hl2 : Real.log 2 ≤ 1 := by
                    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
                  rw [Real.log_div hlp.ne' (by norm_num : (2 : ℝ) ≠ 0)] at hle
                  linarith only [hle, hl2]
                linarith only [this, hll, hlogβ]
              linarith only [h2]
            have hβ_ge : Ps / (4 * a) ≤ β := by
              have hP1 : Pstar a ≤ 2 * β * a := by
                have := (abs_le.mp Fa.hPβ).2; nlinarith only [this, ha50, hβ0]
              have hP2 : Ps ≤ 4 * β * a := by linarith only [hPb_ge, hP1]
              rw [div_le_iff₀ (by positivity)]; linarith only [hP2]
            have hcz0 : 0 ≤ cutZ β := by unfold cutZ; linarith only [hlogβ]
            calc asmEps K K' β ν ≤ 2 * cutZ β ^ 2 / β := Fa.hεβ
              _ ≤ 2 * (6 * a) ^ 2 / (Ps / (4 * a)) :=
                  div_le_div₀ (by positivity) (by nlinarith only [h1, hcz0]) (by positivity) hβ_ge
              _ = 288 * a ^ 3 / Ps := by field_simp; ring
          have hq_lo : 1 / 2 - (10 ^ 32) * a ^ 8 / Ps ≤ Pr.E x / (ν * Ps ^ 2) := by
            have hwR := Fa.hwR
            have hlam_pos : 0 < y.1 := by linarith only [Fa.hlam1.1]
            have hexp_wR : Real.exp (asmW K K' β ν y (aR β y)) =
                (ν * Pstar a ^ 2 / 2) * y.1 ^ 2 * Real.exp (-hotA β y.1 y.2.1) := by
              rw [hwR, sub_eq_add_neg, add_assoc, Real.exp_add, Real.exp_add,
                Real.exp_log (by positivity : 0 < ν * Pstar a ^ 2 / 2),
                show 2 * Real.log y.1 = Real.log (y.1 ^ 2) by rw [Real.log_pow]; ring,
                Real.exp_log (sq_pos_of_pos hlam_pos)]
              ring
            have hEx_ge : (ν * Pstar a ^ 2 / 2) * y.1 ^ 2 * Real.exp (-hotA β y.1 y.2.1 - 2 * (x - aR β y)) ≤
                Real.exp (asmW K K' β ν y x) := by
              have h1 : asmW K K' β ν y (aR β y) - 2 * (x - aR β y) ≤ asmW K K' β ν y x := by linarith only [hw_diff]
              calc _ = Real.exp (asmW K K' β ν y (aR β y)) * Real.exp (-(2 * (x - aR β y))) := by
                      rw [hexp_wR, mul_assoc ((ν * Pstar a ^ 2 / 2) * y.1 ^ 2), ← Real.exp_add, ← sub_eq_add_neg]
                _ = Real.exp (asmW K K' β ν y (aR β y) - 2 * (x - aR β y)) := by
                      rw [← Real.exp_add, ← sub_eq_add_neg]
                _ ≤ Real.exp (asmW K K' β ν y x) := Real.exp_le_exp.mpr h1
            -- Bound each factor close to `1`
            have hδ_rat : 1 - 10 ^ 28 * asmEps K K' β ν ≤ Pstar a / Ps := by
              have h1 := (abs_le.mp hratio).2
              have hε_nn : 0 ≤ 10 ^ 28 * asmEps K K' β ν := by have := Fa.hε0; positivity
              have h2 : Ps / Pstar a ≤ 1 + 10 ^ 28 * asmEps K K' β ν := by linarith only [h1]
              have hmul : (1 - 10 ^ 28 * asmEps K K' β ν) * (1 + 10 ^ 28 * asmEps K K' β ν) ≤ 1 := by
                nlinarith only [sq_nonneg (10 ^ 28 * asmEps K K' β ν)]
              have hpos : 0 < 1 + 10 ^ 28 * asmEps K K' β ν := by linarith only [hε_nn]
              calc 1 - 10 ^ 28 * asmEps K K' β ν
                  ≤ 1 / (1 + 10 ^ 28 * asmEps K K' β ν) := by rw [le_div_iff₀ hpos]; exact hmul
                _ ≤ 1 / (Ps / Pstar a) := div_le_div_of_nonneg_left zero_le_one (div_pos hPs0 hPb0) h2
                _ = Pstar a / Ps := by field_simp
            have hδ_lam : 1 - 40 * 10 ^ 25 * asmEps K K' β ν ≤ y.1 := by
              have := (abs_le.mp Fa.hlam).1; linarith only [this]
            have hA_Ps : hotA β y.1 y.2.1 ≤ 6 * a ^ 8 / Ps := by
              have h1 := Fa.hA.2
              have hβ_ge : Ps / (4 * a) ≤ β := by
                have hP1 : Pstar a ≤ 2 * β * a := by
                  have := (abs_le.mp Fa.hPβ).2; nlinarith only [this, ha50, hβ0]
                have hP2 : Ps ≤ 4 * β * a := by linarith only [hPb_ge, hP1]
                rw [div_le_iff₀ (by positivity)]; linarith only [hP2]
              have hβ2 : 4 * a ≤ β ^ 2 := by
                have hlog2 : 2 * Real.log β + 20 ≤ β := by
                  have h1 := Real.add_one_le_exp (Real.log β / 2)
                  have hsq : Real.exp (Real.log β / 2) ^ 2 = β := by
                    rw [← Real.exp_nat_mul, show (2 : ℕ) * (Real.log β / 2) = Real.log β by ring, Real.exp_log hβ0]
                  nlinarith only [h1, hsq, hlogβ]
                have ha_le : a ≤ 4 * Real.log β := by
                  have := (abs_le.mp Fa.haβ).2
                  have hll : Real.log (Real.log β) ≤ Real.log β :=
                    (Real.log_le_sub_one_of_pos (by linarith only [hlogβ])).trans (by linarith only [hlogβ])
                  linarith only [this, hll, hlogβ]
                have hβ10 : 10 ≤ β := by linarith only [hlog2, hlogβ]
                nlinarith only [hlog2, ha_le, hβ10]
              calc hotA β y.1 y.2.1 ≤ 6 / β ^ 3 := h1
                _ ≤ 6 / (Ps / (4 * a) * (4 * a)) := by
                    have h3 : Ps / (4 * a) * (4 * a) ≤ β ^ 3 := by
                      have := mul_le_mul hβ_ge hβ2 (by positivity) hβ0.le
                      linarith only [this, show β * β ^ 2 = β ^ 3 by ring]
                    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h3
                _ = 6 / Ps := by field_simp
                _ ≤ 6 * a ^ 8 / Ps := by
                    have : (1 : ℝ) ≤ a ^ 8 := one_le_pow₀ ha1
                    exact div_le_div_of_nonneg_right (by linarith only [this]) hPs0.le
            have hexp_ge : 1 - 12 * a ^ 8 / Ps ≤ Real.exp (-hotA β y.1 y.2.1 - 2 * (x - aR β y)) := by
              have h1 := one_sub_le_exp_neg (hotA β y.1 y.2.1 + 2 * (x - aR β y))
              have h2 : -hotA β y.1 y.2.1 - 2 * (x - aR β y) = -(hotA β y.1 y.2.1 + 2 * (x - aR β y)) := by ring
              have h12 : 6 * a ^ 8 / Ps + 2 * (3 * a ^ 8 / Ps) = 12 * a ^ 8 / Ps := by ring
              rw [h2]
              linarith only [h1, hA_Ps, hdx, h12]
            -- Use `1 - ε₁` directly with `10^28 * asmEps ≤ 1 / 1000` (from `Fa.hsmall`)!
            have hε100 : 10 ^ 28 * asmEps K K' β ν ≤ 1 / 1000 := by
              have hcz : 1000 ≤ cutZ β ^ 5 := by
                have : 6 ≤ cutZ β := by unfold cutZ; linarith only [hlogβ]
                calc (1000 : ℝ) ≤ 6 ^ 5 := by norm_num
                  _ ≤ cutZ β ^ 5 := pow_le_pow_left₀ (by norm_num) this 5
              have h1 : 10 ^ 28 * asmEps K K' β ν = 10 ^ 25 * asmEps K K' β ν * 1000 := by ring
              have h2 : 10 ^ 25 * asmEps K K' β ν * 1000 ≤ 10 ^ 25 * asmEps K K' β ν * cutZ β ^ 5 :=
                mul_le_mul_of_nonneg_left hcz (by have := Fa.hε0; positivity)
              linarith only [Fa.hsmall, h1, h2]
            have hsq_rat : 1 - 2 * (10 ^ 28 * asmEps K K' β ν) ≤ (Pstar a / Ps) ^ 2 := by
              have h0 : 0 ≤ 1 - 10 ^ 28 * asmEps K K' β ν := by linarith only [hε100]
              have h1 := pow_le_pow_left₀ h0 hδ_rat 2
              nlinarith only [h1, sq_nonneg (10 ^ 28 * asmEps K K' β ν)]
            have hsq_lam : 1 - 2 * (40 * 10 ^ 25 * asmEps K K' β ν) ≤ y.1 ^ 2 := by
              have h0 : 0 ≤ 1 - 40 * 10 ^ 25 * asmEps K K' β ν := by linarith only [hε100]
              have h1 := pow_le_pow_left₀ h0 hδ_lam 2
              nlinarith only [h1, sq_nonneg (40 * 10 ^ 25 * asmEps K K' β ν)]
            have hprod3 : 1 - (2 * 10 ^ 28 * asmEps K K' β ν + 80 * 10 ^ 25 * asmEps K K' β ν +
                  12 * a ^ 8 / Ps) ≤
                (Pstar a / Ps) ^ 2 * y.1 ^ 2 * Real.exp (-hotA β y.1 y.2.1 - 2 * (x - aR β y)) := by
              have h1a : 0 ≤ 1 - 2 * (10 ^ 28 * asmEps K K' β ν) := by linarith only [hε100]
              have h1b : 0 ≤ 1 - 2 * (40 * 10 ^ 25 * asmEps K K' β ν) := by linarith only [hε100]
              have h1c : 0 ≤ 1 - 12 * a ^ 8 / Ps := by
                have h2 : 16 * a ^ 8 ≤ Ps := by
                  have := (le_max_right _ _).trans ((le_max_left _ _).trans hPs_big)
                  linarith only [this, abs_nonneg innerC0]
                rw [sub_nonneg, div_le_one hPs0]; linarith only [h2, pow_nonneg ha0.le 8]
              have hm1 := mul_le_mul hsq_rat hsq_lam h1b (by positivity)
              have hm2 := mul_le_mul hm1 hexp_ge h1c (by positivity)
              have ha_nn : 0 ≤ 2 * (10 ^ 28 * asmEps K K' β ν) := by have := Fa.hε0; positivity
              have hb_nn : 0 ≤ 2 * (40 * 10 ^ 25 * asmEps K K' β ν) := by have := Fa.hε0; positivity
              have hc_nn : 0 ≤ 12 * a ^ 8 / Ps := by positivity
              have halg : 1 - (2 * (10 ^ 28 * asmEps K K' β ν) + 2 * (40 * 10 ^ 25 * asmEps K K' β ν) +
                    12 * a ^ 8 / Ps) ≤
                  (1 - 2 * (10 ^ 28 * asmEps K K' β ν)) * (1 - 2 * (40 * 10 ^ 25 * asmEps K K' β ν)) *
                    (1 - 12 * a ^ 8 / Ps) := by
                have h12 : 1 - (2 * (10 ^ 28 * asmEps K K' β ν) + 2 * (40 * 10 ^ 25 * asmEps K K' β ν)) ≤
                    (1 - 2 * (10 ^ 28 * asmEps K K' β ν)) * (1 - 2 * (40 * 10 ^ 25 * asmEps K K' β ν)) := by
                  nlinarith only [mul_nonneg ha_nn hb_nn]
                have h12_le1 : (1 - 2 * (10 ^ 28 * asmEps K K' β ν)) * (1 - 2 * (40 * 10 ^ 25 * asmEps K K' β ν)) ≤ 1 := by
                  nlinarith only [h1a, h1b, ha_nn, hb_nn]
                nlinarith only [h12, h12_le1, h1c, ha_nn, hb_nn, hc_nn]
              linarith only [halg, hm2]
            have hbig_err : 2 * 10 ^ 28 * asmEps K K' β ν + 80 * 10 ^ 25 * asmEps K K' β ν +
                12 * a ^ 8 / Ps ≤ 10 ^ 32 * a ^ 8 / Ps := by
              have hε_8 : asmEps K K' β ν ≤ 288 * (a ^ 8 / Ps) := by
                have h0 : asmEps K K' β ν ≤ 288 * a ^ 8 / Ps :=
                  hε_a3.trans (div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (ha_pow 3 (by norm_num)) (by norm_num)) hPs0.le)
                linarith only [h0, show 288 * a ^ 8 / Ps = 288 * (a ^ 8 / Ps) by ring]
              have ha8_nn : 0 ≤ a ^ 8 / Ps := by positivity
              have h12 : 12 * a ^ 8 / Ps = 12 * (a ^ 8 / Ps) := by ring
              have h32 : 10 ^ 32 * a ^ 8 / Ps = 10 ^ 32 * (a ^ 8 / Ps) := by ring
              linarith only [hε_8, ha8_nn, h12, h32]
            have hdiv : Pr.E x / (ν * Ps ^ 2) ≥
                (1 / 2) * ((Pstar a / Ps) ^ 2 * y.1 ^ 2 * Real.exp (-hotA β y.1 y.2.1 - 2 * (x - aR β y))) := by
              rw [hE_pos_eq x hx0]
              calc Real.exp (asmW K K' β ν y x) / (ν * Ps ^ 2)
                  ≥ ((ν * Pstar a ^ 2 / 2) * y.1 ^ 2 * Real.exp (-hotA β y.1 y.2.1 - 2 * (x - aR β y))) /
                      (ν * Ps ^ 2) := div_le_div_of_nonneg_right hEx_ge (by positivity)
                _ = (1 / 2) * ((Pstar a / Ps) ^ 2 * y.1 ^ 2 * Real.exp (-hotA β y.1 y.2.1 - 2 * (x - aR β y))) := by
                      field_simp [hν0.ne', hPs0.ne']
            have hnn32 : 0 ≤ 10 ^ 32 * a ^ 8 / Ps := by positivity
            linarith only [hdiv, hprod3, hbig_err, hnn32]
          have hq_id : |innerQ η - 1 / 2| ≤ 1 / Ps := by
            have h1 := InnerCount.abs_innerQ_sub_half_le hη0
            have h2 : Real.log Ps ≤ η / √2 := by
              have hs : √2 ≤ 2 := by nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
              have hZ1 : 2000 * Real.log Ps ≤ η := by
                have : 2000 * Real.log Ps ≤ Z := by show 2000 * Real.log Ps ≤ KZ * Real.log Ps; nlinarith only [hKZ2000, hlogPs]
                linarith only [this, hηZ]
              rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
              nlinarith only [hZ1, hs, hlogPs]
            calc |innerQ η - 1 / 2| ≤ Real.exp (-(η / √2)) := h1
              _ ≤ Real.exp (-Real.log Ps) := Real.exp_le_exp.mpr (by linarith only [h2])
              _ = 1 / Ps := by rw [Real.exp_neg, Real.exp_log hPs0, one_div]
          have h1 : |Pr.E x / (ν * Ps ^ 2) - 1 / 2| ≤ 10 ^ 32 * a ^ 8 / Ps := by
            rw [abs_le]; constructor <;> linarith only [hq_up, hq_lo, pow_nonneg ha0.le 8, hPs0]
          have h2 : |Pr.E x / (ν * Ps ^ 2) - innerQ η| ≤
              |Pr.E x / (ν * Ps ^ 2) - 1 / 2| + |innerQ η - 1 / 2| := by
            have := abs_sub_le (Pr.E x / (ν * Ps ^ 2)) (1 / 2) (innerQ η)
            rwa [abs_sub_comm (1 / 2) (innerQ η)] at this
          have h3 : 1 / Ps ≤ a ^ 8 / Ps := div_le_div_of_nonneg_right (one_le_pow₀ ha1) hPs0.le
          have h4 : (10 ^ 32 + 1) * a ^ 8 / Ps ≤ Cε * a ^ 8 / Ps :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hCε_ge]) (by positivity)) hPs0.le
          linarith only [h1, h2, hq_id, h3, h4,
            show 10 ^ 32 * a ^ 8 / Ps + a ^ 8 / Ps = (10 ^ 32 + 1) * a ^ 8 / Ps by ring]
        · -- Cold side `-2 D ≤ η < -Z`
          have hηZ : η ≤ -Z := by rw [abs_of_neg hη0] at hwin; linarith only [not_le.mp hwin]
          have hE_le : Pr.E (xof Ps innerC0 η) ≤ 1 / Ps ^ 50 := by
            rw [hE_pos_eq _ hx0]
            have hx_le : xof Ps innerC0 η ≤ 1 + (-Z - innerC0) / Ps := by
              unfold xof; exact add_le_add_right (div_le_div_of_nonneg_right (by linarith only [hηZ]) hPs0.le) 1
            have h1 := hKN_le (xof Ps innerC0 η) ⟨hx0, hx_le⟩
            rwa [Real.rpow_neg hPs0.le, show (50 : ℝ) = ((50 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast, ← one_div] at h1
          have hqβ_le : Pr.E (xof Ps innerC0 η) / (ν * Ps ^ 2) ≤ 1 / Ps := by
            calc Pr.E (xof Ps innerC0 η) / (ν * Ps ^ 2)
                ≤ (1 / Ps ^ 50) / ((1 / 2) * Ps ^ 2) :=
                  div_le_div₀ (by positivity) hE_le (by positivity) (by nlinarith only [hν1, sq_nonneg Ps])
              _ = 2 / Ps ^ 52 := by field_simp
              _ ≤ 1 / Ps := by
                  rw [div_le_div_iff₀ (by positivity) hPs0]
                  have : 2 ≤ Ps ^ 51 := by
                    calc (2 : ℝ) ≤ Ps := by linarith only [hPs100]
                      _ = Ps ^ 1 := (pow_one Ps).symm
                      _ ≤ Ps ^ 51 := pow_le_pow_right₀ hPs1 (by norm_num)
                  nlinarith only [this, hPs0, show Ps ^ 51 * Ps = Ps ^ 52 by ring]
          have hq_le : innerQ η ≤ 1 / Ps := by
            have h1 := InnerCount.innerQ_le_exp_neg hη0.le
            have h2 : Real.exp η ≤ 1 / Ps ^ 2000 := by
              have hZ1 : 2000 * Real.log Ps ≤ Z := by show 2000 * Real.log Ps ≤ KZ * Real.log Ps; nlinarith only [hKZ2000, hlogPs]
              calc Real.exp η ≤ Real.exp (-(2000 * Real.log Ps)) := Real.exp_le_exp.mpr (by linarith only [hηZ, hZ1])
                _ = (Real.exp (2000 * Real.log Ps))⁻¹ := Real.exp_neg _
                _ = ((Real.exp (Real.log Ps)) ^ 2000)⁻¹ := by
                    rw [← Real.exp_nat_mul]; norm_cast
                _ = 1 / Ps ^ 2000 := by rw [Real.exp_log hPs0, one_div]
            have hCq : InnerCount.CqLeft ≤ Ps ^ 100 := by
              rwa [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hCq_big
            calc innerQ η ≤ InnerCount.CqLeft * Real.exp η := h1
              _ ≤ Ps ^ 100 * (1 / Ps ^ 2000) := mul_le_mul hCq h2 (Real.exp_pos _).le (by positivity)
              _ = 1 / Ps ^ 1900 := by field_simp
              _ ≤ 1 / Ps := by
                  rw [div_le_div_iff₀ (by positivity) hPs0]
                  have : Ps ≤ Ps ^ 1900 := by
                    calc Ps = Ps ^ 1 := (pow_one Ps).symm
                      _ ≤ Ps ^ 1900 := pow_le_pow_right₀ hPs1 (by norm_num)
                  linarith only [this]
          have hqβ0 : 0 ≤ Pr.E (xof Ps innerC0 η) / (ν * Ps ^ 2) := div_nonneg (Pr.hE0 _) (by positivity)
          have hq0 : 0 ≤ innerQ η := (innerQ_pos' η).le
          have hdiff : |Pr.E (xof Ps innerC0 η) / (ν * Ps ^ 2) - innerQ η| ≤ 1 / Ps := by
            rw [abs_le]; constructor <;> linarith only [hqβ_le, hq_le, hqβ0, hq0]
          refine hdiff.trans (div_le_div_of_nonneg_right ?_ hPs0.le)
          have : (1 : ℝ) ≤ a ^ 8 := one_le_pow₀ ha1
          nlinarith only [this, hCε_ge]
    · -- `|b_β| = |a (1 - ν) x / (ν Ps)| ≤ Cε a ^ 8 / Ps`
      have hnn : 0 ≤ a * (1 - ν) * xof Ps innerC0 η / (ν * Ps) :=
        div_nonneg (mul_nonneg (mul_nonneg ha0.le (by linarith only [hν2])) hx0) (by positivity)
      rw [abs_of_nonneg hnn]
      have h1 : a * (1 - ν) * xof Ps innerC0 η ≤ 2 * a := by
        have h1ν : 1 - ν ≤ 1 := by linarith only [hν1]
        have hx2 : xof Ps innerC0 η ≤ 2 := by linarith only [hx_bd.2]
        have h12 : (1 - ν) * xof Ps innerC0 η ≤ 2 := by nlinarith only [h1ν, hx2, hx0, hν2]
        have heq : a * (1 - ν) * xof Ps innerC0 η = a * ((1 - ν) * xof Ps innerC0 η) := by ring
        nlinarith only [ha0, h12, heq]
      calc a * (1 - ν) * xof Ps innerC0 η / (ν * Ps)
          ≤ (2 * a) / ((1 / 2) * Ps) :=
            div_le_div₀ (by positivity) h1 (by positivity) (by nlinarith only [hν1, hPs0])
        _ = 4 * a / Ps := by ring
        _ ≤ Cε * a ^ 8 / Ps := div_le_div_of_nonneg_right
            (by have := ha_pow 1 (by norm_num); rw [pow_one] at this; nlinarith only [this, hCε_ge, ha0]) hPs0.le
    · -- `|d_β| ≤ Cε a ^ 8 / Ps`
      have h1 : |a ^ 2 * (2 - ν) * xof Ps innerC0 η ^ 2 / (4 * ν * Ps ^ 2)| ≤ 2 * a ^ 2 / Ps ^ 2 := by
        rw [abs_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg a) (by linarith only [hν2])) (sq_nonneg _)) (by positivity))]
        have hx2 : xof Ps innerC0 η ^ 2 ≤ 2 := by nlinarith only [hx_bd.1, hx_bd.2]
        have h2ν : 2 - ν ≤ 2 := by linarith only [hν1]
        have h12 : (2 - ν) * xof Ps innerC0 η ^ 2 ≤ 4 := by nlinarith only [hx2, h2ν, sq_nonneg (xof Ps innerC0 η)]
        have hnum : a ^ 2 * (2 - ν) * xof Ps innerC0 η ^ 2 ≤ 4 * a ^ 2 := by
          have heq : a ^ 2 * (2 - ν) * xof Ps innerC0 η ^ 2 = a ^ 2 * ((2 - ν) * xof Ps innerC0 η ^ 2) := by ring
          nlinarith only [sq_nonneg a, h12, heq]
        calc a ^ 2 * (2 - ν) * xof Ps innerC0 η ^ 2 / (4 * ν * Ps ^ 2)
            ≤ (4 * a ^ 2) / (2 * Ps ^ 2) :=
              div_le_div₀ (by positivity) hnum (by positivity) (by nlinarith only [hν1, sq_nonneg Ps])
          _ = 2 * a ^ 2 / Ps ^ 2 := by ring
      have h2 : |a / (2 * Ps ^ 2)| ≤ a ^ 2 / Ps ^ 2 := by
        rw [abs_of_nonneg (by positivity)]
        have ha12 : a ≤ a ^ 2 := by nlinarith only [ha1]
        exact div_le_div₀ (by positivity) ha12 (by positivity) (by nlinarith only [sq_nonneg Ps])
      have h3 : |Pr.μ / (ν * Ps ^ 2)| ≤ 2 * a ^ 2 / Ps ^ 2 := by
        rw [abs_of_nonneg (div_nonneg hPμ0 (by positivity))]
        have hμa : Pr.μ ≤ a ^ 2 := by linarith only [hPμ1, one_le_pow₀ ha1 (n := 2)]
        calc Pr.μ / (ν * Ps ^ 2) ≤ a ^ 2 / ((1 / 2) * Ps ^ 2) :=
              div_le_div₀ (by positivity) hμa (by positivity) (by nlinarith only [hν1, sq_nonneg Ps])
          _ = 2 * a ^ 2 / Ps ^ 2 := by ring
      have htri : |a ^ 2 * (2 - ν) * xof Ps innerC0 η ^ 2 / (4 * ν * Ps ^ 2) - a / (2 * Ps ^ 2) - Pr.μ / (ν * Ps ^ 2)| ≤
          5 * a ^ 2 / Ps ^ 2 := by
        calc _ ≤ |a ^ 2 * (2 - ν) * xof Ps innerC0 η ^ 2 / (4 * ν * Ps ^ 2) - a / (2 * Ps ^ 2)| + |Pr.μ / (ν * Ps ^ 2)| :=
              abs_sub _ _
          _ ≤ |a ^ 2 * (2 - ν) * xof Ps innerC0 η ^ 2 / (4 * ν * Ps ^ 2)| + |a / (2 * Ps ^ 2)| + |Pr.μ / (ν * Ps ^ 2)| := by
              linarith [abs_sub (a ^ 2 * (2 - ν) * xof Ps innerC0 η ^ 2 / (4 * ν * Ps ^ 2)) (a / (2 * Ps ^ 2))]
          _ ≤ 2 * a ^ 2 / Ps ^ 2 + a ^ 2 / Ps ^ 2 + 2 * a ^ 2 / Ps ^ 2 := by linarith only [h1, h2, h3]
          _ = 5 * a ^ 2 / Ps ^ 2 := by ring
      refine htri.trans ?_
      have ha28 : a ^ 2 ≤ a ^ 8 := ha_pow 2 (by norm_num)
      have hPs_le : Ps ≤ Ps ^ 2 := by nlinarith only [hPs1]
      calc 5 * a ^ 2 / Ps ^ 2 ≤ 5 * a ^ 2 / Ps := div_le_div_of_nonneg_left (by positivity) hPs0 hPs_le
        _ ≤ Cε * a ^ 8 / Ps := div_le_div_of_nonneg_right (by nlinarith only [ha28, hCε_ge, sq_nonneg a]) hPs0.le
    · -- `|t_β| ≤ Cε a ^ 8 / Ps`
      have h1 : |a ^ 2 * xof Ps innerC0 η ^ 2 / (4 * Ps ^ 2)| ≤ a ^ 2 / Ps ^ 2 := by
        rw [abs_of_nonneg (by positivity)]
        have hx2 : xof Ps innerC0 η ^ 2 ≤ 4 := by nlinarith only [hx_bd.1, hx_bd.2]
        calc a ^ 2 * xof Ps innerC0 η ^ 2 / (4 * Ps ^ 2)
            ≤ 4 * a ^ 2 / (4 * Ps ^ 2) :=
              div_le_div_of_nonneg_right (by nlinarith only [hx2, sq_nonneg a]) (by positivity)
          _ = a ^ 2 / Ps ^ 2 := by ring
      have h2 : |a / (2 * Ps ^ 2)| ≤ a ^ 2 / Ps ^ 2 := by
        rw [abs_of_nonneg (by positivity)]
        have ha12 : a ≤ a ^ 2 := by nlinarith only [ha1]
        exact div_le_div₀ (by positivity) ha12 (by positivity) (by nlinarith only [sq_nonneg Ps])
      have htri : |a ^ 2 * xof Ps innerC0 η ^ 2 / (4 * Ps ^ 2) - a / (2 * Ps ^ 2)| ≤ 2 * a ^ 2 / Ps ^ 2 := by
        calc _ ≤ |a ^ 2 * xof Ps innerC0 η ^ 2 / (4 * Ps ^ 2)| + |a / (2 * Ps ^ 2)| := abs_sub _ _
          _ ≤ a ^ 2 / Ps ^ 2 + a ^ 2 / Ps ^ 2 := add_le_add h1 h2
          _ = 2 * a ^ 2 / Ps ^ 2 := by ring
      refine htri.trans ?_
      have ha28 : a ^ 2 ≤ a ^ 8 := ha_pow 2 (by norm_num)
      have hPs_le : Ps ≤ Ps ^ 2 := by nlinarith only [hPs1]
      calc 2 * a ^ 2 / Ps ^ 2 ≤ 2 * a ^ 2 / Ps := div_le_div_of_nonneg_left (by positivity) hPs0 hPs_le
        _ ≤ Cε * a ^ 8 / Ps := div_le_div_of_nonneg_right (by nlinarith only [ha28, hCε_ge, sq_nonneg a]) hPs0.le
  exact ⟨hq_glob, hw_glob, hw_tail, hw_win, hloc⟩

end ProfileBounds

/-! ### Section 2: Theorem `innerfinitev4:theorem` -/

section InnerFiniteTheorem

/-- Elementary exponential-vs-polynomial helper: for `a ≥ 1000` and `Ps ≤ exp (2 * a)`,
`a ^ 24 * Real.exp (-(1 / 20 : ℝ) * a ^ 2) ≤ 1 / Ps`. -/
private lemma superexp_tail_le_inv_Ps {a Ps : ℝ} (ha : 1000 ≤ a) (hPs0 : 0 < Ps)
    (hPs_exp : Ps ≤ Real.exp (2 * a)) :
    a ^ 24 * Real.exp (-((1 / 20 : ℝ) * a ^ 2)) ≤ 1 / Ps := by
  have ha0 : 0 < a := by linarith only [ha]
  have hlog_a : a ^ 24 ≤ Real.exp (24 * a) := by
    have h1 : a ≤ Real.exp a := by linarith only [Real.add_one_le_exp a]
    calc a ^ 24 ≤ (Real.exp a) ^ 24 := pow_le_pow_left₀ ha0.le h1 24
      _ = Real.exp (24 * a) := by rw [← Real.exp_nat_mul]; norm_cast
  have hprod : Ps * (a ^ 24 * Real.exp (-((1 / 20 : ℝ) * a ^ 2))) ≤ 1 := by
    calc Ps * (a ^ 24 * Real.exp (-((1 / 20 : ℝ) * a ^ 2)))
        ≤ Real.exp (2 * a) * (Real.exp (24 * a) * Real.exp (-((1 / 20 : ℝ) * a ^ 2))) :=
          mul_le_mul hPs_exp (mul_le_mul_of_nonneg_right hlog_a (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le
      _ = Real.exp (2 * a + 24 * a - (1 / 20 : ℝ) * a ^ 2) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by nlinarith only [ha])
      _ = 1 := Real.exp_zero
  rw [le_div_iff₀ hPs0, mul_comm]; exact hprod

/-- Elementary scale helper: `Ps ≤ Real.exp (2 * a)` for `AsmFacts` when `Pstar a ≤ 2 * Ps` and `Ps ≤ 2 * Pstar a`. -/
private lemma Ps_le_exp_two_a {K K' : ℝ → ℝ → ℝ} {β ν : ℝ} {y : V5} {Ps : ℝ}
    (Fa : AsmFacts K K' β ν y) (hPup : Ps ≤ 2 * Pstar y.2.2.2.1) :
    Ps ≤ Real.exp (2 * y.2.2.2.1) := by
  set a := y.2.2.2.1
  have hlogβ : 10 ^ 6 ≤ Real.log β := Fa.hlog
  have hβ0 : 0 < β := Fa.hβ
  have ha50 : 50000 ≤ a := Fa.ha
  have hlog_le_a : Real.log β ≤ a := by
    have h1 := (abs_le.mp Fa.haβ).1
    have hll : Real.log (Real.log β) ≤ Real.log β / 2 := by
      have hlp : 0 < Real.log β := by linarith only [hlogβ]
      have hle := Real.log_le_sub_one_of_pos (show 0 < Real.log β / 2 by positivity)
      have hl2 : Real.log 2 ≤ 1 := by
        linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [Real.log_div hlp.ne' (by norm_num : (2 : ℝ) ≠ 0)] at hle
      linarith only [hle, hl2]
    linarith only [h1, hll, hlogβ]
  have hβ_exp : β ≤ Real.exp a := by
    calc β = Real.exp (Real.log β) := (Real.exp_log hβ0).symm
      _ ≤ Real.exp a := Real.exp_le_exp.mpr hlog_le_a
  have h4a_exp : 4 * a ≤ Real.exp a := by
    have h1 := Real.add_one_le_exp (a / 2)
    have hsq : Real.exp (a / 2) ^ 2 = Real.exp a := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    nlinarith only [h1, hsq, ha50]
  have hP1 : Pstar a ≤ 2 * a * β := by
    have := (abs_le.mp Fa.hPβ).2; nlinarith only [this, ha50, hβ0]
  calc Ps ≤ 2 * Pstar a := hPup
    _ ≤ 2 * (2 * a * β) := by linarith only [hP1]
    _ = (4 * a) * β := by ring
    _ ≤ Real.exp a * Real.exp a := mul_le_mul h4a_exp hβ_exp hβ0.le (Real.exp_pos _).le
    _ = Real.exp (2 * a) := by rw [← Real.exp_add]; congr 1; ring

set_option maxHeartbeats 2000000 in
/-- **Theorem `innerfinitev4:theorem` (paper lines 8254–8271)** for the constructed family,
covering every `ν ∈ [1/2, 1]` (including `ν = 1`), every `C_* > 0`, and every `c_strip > 0`:
uniformly on `Re z ≥ -c_strip * a`, `a⁻¹² ≤ ‖z‖ / Ps² ≤ C_*`, both scalar resolvents exist and
`‖Š_z - innerSin ν (z / Ps²)‖ ≤ CN * a ^ 44 / Ps`. -/
theorem innerfinitev4_theorem_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {ν Cstar c_strip : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (_hCstar : 0 < Cstar)
    (hcstrip : 0 < c_strip) :
    ∃ β₀ CN : ℝ, 0 < CN ∧ ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
        (Γ Φ : ℂ → Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
        (Ps : ℝ) (hPs : 0 < Ps),
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        P.μ ∈ Icc (0 : ℝ) 1 ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ ∧
        IsResolventOn (commonLin ha hν1 hν2 P.Vm)
          (nonEig (commonLin ha hν1 hν2 P.Vm)) Φ ∧
        (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
            asmW K K' β ν (mZero K K' β ν) ξm) ∧ Ps = asmP K K' β ν (mZero K K' β ν) ξm) ∧
        ∀ z : ℂ, -(c_strip * (mZero K K' β ν).2.2.2.1) ≤ z.re →
          (mZero K K' β ν).2.2.2.1 ^ (-(12 : ℤ)) ≤ ‖z‖ / Ps ^ 2 →
          ‖z‖ / Ps ^ 2 ≤ Cstar →
          z ∈ nonEig (ouGenLin ha) ∧
          z ∈ nonEig (commonLin ha hν1 hν2 P.Vm) ∧
          ‖conjU (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs).symm
              (schurOp (P.Sr (lt_of_lt_of_le (by norm_num) hν1)) P.ME (Γ z) (Φ z)) -
            innerSin ν (z / ((Ps ^ 2 : ℝ) : ℂ))‖ ≤
            CN * (mZero K K' β ν).2.2.2.1 ^ 44 / Ps := by
  have hν0 : 0 < ν := by linarith
  have hCw0 : 0 < InnerCount.CwDecay := InnerCount.CwDecay_pos
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2⟩
  obtain ⟨KN, hKN0, hdata⟩ := family_scale_data hF 50 (by norm_num)
  set KZ : ℝ := max KN 2000 with hKZd
  have hKZ_ge_KN : KN ≤ KZ := le_max_left _ _
  have hKZ2000 : 2000 ≤ KZ := le_max_right _ _
  obtain ⟨C, hC0, β₁, hdat⟩ := hdata KZ hKZ_ge_KN
  obtain ⟨β₂, hcp⟩ := coupledProfile_family hF
  obtain ⟨β₃, hmu⟩ := family_a_mu_large hF (max (1000 : ℝ) (100 * KZ)) one_pos
  obtain ⟨β₄, hscale⟩ := asm_scale hF
  -- Eventually `L ^ 40 ≤ exp(L / 2)` so all polynomial-in-`log Ps` conditions hold for large `β`
  obtain ⟨L₁, hL₁⟩ := eventually_pow_le_exp_half 40 (by norm_num : (0 : ℝ) < 1)
  set Bpoly : ℝ := max (max (100 * KZ + 1) (16 * 3 ^ 8 + 16 * |innerC0| + 16))
    (max (8 * C * 3 ^ 6 + 10 ^ 32 * 3 ^ 2)
      (max (1000 * (c_strip + 1) * 3 ^ 13) (max (1000 * InnerCount.CwDecay ^ 2) (InnerCount.CqLeft + 1))))
  set c312 : ℝ := (3 : ℝ) ^ 12 + 1
  set L₀ : ℝ := max (max L₁ 100) (max (2 * Real.log (Bpoly + 1) + 10) (2 * Real.log c312 + 10))
  set Cε : ℝ := C + 10 ^ 33
  set Emax : ℝ := Real.exp (Real.sqrt Cstar / 8)
  set CN : ℝ := 4 * InnerCount.CwDecay ^ 2 * (12000 * Cε * Emax + 20000 * Emax + 48 * C + 8) + 4
  have hCN0 : 0 < CN := by have := InnerCount.CwDecay_pos; positivity
  refine ⟨max (max (max β₁ β₂) (max β₃ β₄)) (Real.exp L₀), CN, hCN0, fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβ₁, hβ₂⟩, ⟨hβ₃, hβ₄⟩⟩, hβe⟩ := hβ
  set a := (mZero K K' β ν).2.2.2.1
  obtain ⟨ξm, hξm, hmax, hbox, hGt, Fa, hPs0, hβP, ha5, _hla, ha3, hPstar, hrel, _hhot, _hc0,
    _htail, hcold⟩ := hdat β hβ₁ ν hνI
  obtain ⟨Pr, hPE, -, hPμ, hPF, -, -, -⟩ := hcp β hβ₂ ν hνI
  obtain ⟨ha_big, hμpos, hμ1⟩ := hmu β hβ₃ ν hνI
  obtain ⟨-, ξm', hξm', hmax', -, hratio⟩ := hscale β hβ₄ ν hνI _ hbox hGt
  have ha : 0 < a := by linarith only [ha5]
  have ha1 : 1 ≤ a := by linarith only [ha5]
  have ha1000 : 1000 ≤ a := le_trans (le_max_left _ _) ha_big
  have hPμ0 : Pr.μ ∈ Icc (0 : ℝ) 1 := by rw [hPμ]; exact ⟨hμpos.le, hμ1⟩
  obtain ⟨Γ, HΓ, -, -, -⟩ := thermal_resolvent_family ha
  obtain ⟨Φ, HΦ, -, -, -⟩ := fuel_resolvent_family ha hν1 hν2 Pr.Vm
  set Ps := asmP K K' β ν (mZero K K' β ν) ξm with hPsd
  have hPs' : asmP K K' β ν (mZero K K' β ν) ξm' = Ps := by
    simp only [hPsd, asmP]; rw [le_antisymm (hmax ξm' hξm') (hmax' ξm hξm)]
  rw [hPs'] at hratio
  have hβ0 : 0 < β := Fa.hβ
  have hlogPs_ge : L₀ ≤ Real.log Ps := by
    have h1 : L₀ ≤ Real.log β := by rw [Real.le_log_iff_exp_le hβ0]; exact hβe
    exact h1.trans (Real.log_le_log hβ0 hβP)
  have hlogPs100 : 100 ≤ Real.log Ps := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlogPs_ge
  have hlogPs_pow : Real.log Ps ^ 40 ≤ Real.exp (Real.log Ps / 2) := by
    simpa [one_mul] using hL₁ (Real.log Ps) (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlogPs_ge)
  have hBpoly_le : Bpoly ≤ Real.exp (Real.log Ps / 2) := by
    have h1 : Real.log (Bpoly + 1) ≤ Real.log Ps / 2 := by
      have h2 : 2 * Real.log (Bpoly + 1) + 10 ≤ Real.log Ps :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlogPs_ge
      linarith only [h2]
    have hBp0 : 0 ≤ Bpoly := by have := InnerCount.CwDecay_pos; positivity
    calc Bpoly ≤ Bpoly + 1 := by linarith
      _ = Real.exp (Real.log (Bpoly + 1)) := (Real.exp_log (by linarith only [hBp0])).symm
      _ ≤ Real.exp (Real.log Ps / 2) := Real.exp_le_exp.mpr h1
  have hB_pow_le_Ps : Bpoly * Real.log Ps ^ 40 ≤ Ps := by
    have hBp0 : 0 ≤ Bpoly := by have := InnerCount.CwDecay_pos; positivity
    calc Bpoly * Real.log Ps ^ 40
        ≤ Real.exp (Real.log Ps / 2) * Real.exp (Real.log Ps / 2) :=
          mul_le_mul hBpoly_le hlogPs_pow (by positivity) (Real.exp_pos _).le
      _ = Real.exp (Real.log Ps) := by rw [← Real.exp_add]; congr 1; ring
      _ = Ps := Real.exp_log hPs0
  have hPs1 : 1 ≤ Ps := by
    have : 1 ≤ Real.log Ps := by linarith only [hlogPs100]
    have := Real.add_one_le_exp (Real.log Ps)
    rw [Real.exp_log hPs0] at this; linarith only [this, hlogPs100]
  have hlogPs_mono : ∀ k : ℕ, k ≤ 40 → Real.log Ps ^ k ≤ Real.log Ps ^ 40 := fun k hk =>
    pow_le_pow_right₀ (by linarith only [hlogPs100]) hk
  have hPup : Ps ≤ 2 * Pstar a := by
    have hε : 10 ^ 28 * asmEps K K' β ν ≤ 1 / 2 := by
      have hcz : 2000 ≤ cutZ β ^ 5 := by
        have h6 : (6 : ℝ) ≤ cutZ β := by unfold cutZ; linarith only [Fa.hlog]
        calc (2000 : ℝ) ≤ 6 ^ 5 := by norm_num
          _ ≤ cutZ β ^ 5 := pow_le_pow_left₀ (by norm_num) h6 5
      have h1 : 10 ^ 25 * asmEps K K' β ν * 2000 ≤ 10 ^ 25 * asmEps K K' β ν * cutZ β ^ 5 :=
        mul_le_mul_of_nonneg_left hcz (by have := Fa.hε0; positivity)
      have h2 : 10 ^ 28 * asmEps K K' β ν = (1 / 2) * (10 ^ 25 * asmEps K K' β ν * 2000) := by ring
      linarith only [Fa.hsmall, h1, h2]
    have hr := (abs_le.mp hratio).2
    have h2 : Ps / Pstar a ≤ 2 := by linarith only [hr, hε]
    rw [div_le_iff₀ Fa.Pb_pos] at h2; exact h2
  have hPs_exp : Ps ≤ Real.exp (2 * a) := Ps_le_exp_two_a Fa hPup
  -- Verify `hPs_big` and `hCq_big` for `profile_inner_bounds`
  have hPs_big : max (max (100 * KZ * Real.log Ps) (16 * a ^ 8 + 16 * |innerC0| + 16))
      (max (8 * C * a ^ 6) (10 ^ 32 * a ^ 2)) ≤ Ps := by
    have hlp1 : 1 ≤ Real.log Ps := by linarith only [hlogPs100]
    have ha_l : a ≤ 3 * Real.log Ps := ha3
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
    · have h1 : 100 * KZ ≤ Bpoly := le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_left _ _))
      have h2 : Real.log Ps ≤ Real.log Ps ^ 40 := by simpa using hlogPs_mono 1 (by norm_num)
      calc 100 * KZ * Real.log Ps ≤ Bpoly * Real.log Ps ^ 40 :=
            mul_le_mul h1 h2 (by positivity) (by have := InnerCount.CwDecay_pos; positivity)
        _ ≤ Ps := hB_pow_le_Ps
    · have ha8 : a ^ 8 ≤ 3 ^ 8 * Real.log Ps ^ 8 := by
        calc a ^ 8 ≤ (3 * Real.log Ps) ^ 8 := pow_le_pow_left₀ ha.le ha_l 8
          _ = 3 ^ 8 * Real.log Ps ^ 8 := by ring
      have h1 : 16 * 3 ^ 8 + 16 * |innerC0| + 16 ≤ Bpoly :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      have h2 : 1 ≤ Real.log Ps ^ 8 := one_le_pow₀ hlp1
      have h3 : Real.log Ps ^ 8 ≤ Real.log Ps ^ 40 := hlogPs_mono 8 (by norm_num)
      calc 16 * a ^ 8 + 16 * |innerC0| + 16
          ≤ (16 * 3 ^ 8 + 16 * |innerC0| + 16) * Real.log Ps ^ 8 := by
            nlinarith only [ha8, h2, abs_nonneg innerC0]
        _ ≤ Bpoly * Real.log Ps ^ 40 :=
            mul_le_mul h1 h3 (by positivity) (by have := InnerCount.CwDecay_pos; positivity)
        _ ≤ Ps := hB_pow_le_Ps
    · have ha6 : a ^ 6 ≤ 3 ^ 6 * Real.log Ps ^ 6 := by
        calc a ^ 6 ≤ (3 * Real.log Ps) ^ 6 := pow_le_pow_left₀ ha.le ha_l 6
          _ = 3 ^ 6 * Real.log Ps ^ 6 := by ring
      have h1 : 8 * C * 3 ^ 6 ≤ Bpoly :=
        le_trans (by linarith : (8 * C * 3 ^ 6 : ℝ) ≤ 8 * C * 3 ^ 6 + 10 ^ 32 * 3 ^ 2)
          (le_trans (le_max_left _ _) (le_max_right _ _))
      calc 8 * C * a ^ 6 ≤ (8 * C * 3 ^ 6) * Real.log Ps ^ 6 := by nlinarith only [ha6, hC0]
        _ ≤ Bpoly * Real.log Ps ^ 40 :=
            mul_le_mul h1 (hlogPs_mono 6 (by norm_num)) (by positivity) (by have := InnerCount.CwDecay_pos; positivity)
        _ ≤ Ps := hB_pow_le_Ps
    · have ha2 : a ^ 2 ≤ 3 ^ 2 * Real.log Ps ^ 2 := by
        calc a ^ 2 ≤ (3 * Real.log Ps) ^ 2 := pow_le_pow_left₀ ha.le ha_l 2
          _ = 3 ^ 2 * Real.log Ps ^ 2 := by ring
      have h1 : 10 ^ 32 * 3 ^ 2 ≤ Bpoly :=
        le_trans (by linarith only [hC0] : (10 ^ 32 * 3 ^ 2 : ℝ) ≤ 8 * C * 3 ^ 6 + 10 ^ 32 * 3 ^ 2)
          (le_trans (le_max_left _ _) (le_max_right _ _))
      calc 10 ^ 32 * a ^ 2 ≤ (10 ^ 32 * 3 ^ 2) * Real.log Ps ^ 2 := by nlinarith only [ha2]
        _ ≤ Bpoly * Real.log Ps ^ 40 :=
            mul_le_mul h1 (hlogPs_mono 2 (by norm_num)) (by positivity) (by have := InnerCount.CwDecay_pos; positivity)
        _ ≤ Ps := hB_pow_le_Ps
  have hCq_big : InnerCount.CqLeft ≤ Ps ^ (100 : ℝ) := by
    have h1 : InnerCount.CqLeft ≤ Bpoly := by
      have h0 : InnerCount.CqLeft + 1 ≤ Bpoly :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      linarith only [h0]
    have h2 : Bpoly ≤ Ps := by
      have hlp1 : 1 ≤ Real.log Ps ^ 40 := one_le_pow₀ (by linarith only [hlogPs100])
      calc Bpoly ≤ Bpoly * Real.log Ps ^ 40 := le_mul_of_one_le_right (by have := InnerCount.CwDecay_pos; positivity) hlp1
        _ ≤ Ps := hB_pow_le_Ps
    have h3 : Ps ≤ Ps ^ (100 : ℕ) := by
      calc Ps = Ps ^ 1 := (pow_one Ps).symm
        _ ≤ Ps ^ 100 := pow_le_pow_right₀ hPs1 (by norm_num)
    rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    linarith only [h1, h2, h3]
  have hKN_le' : ∀ ξ ∈ Icc 0 (1 + (-(KZ * Real.log Ps) - innerC0) / Ps),
      Real.exp (asmW K K' β ν (mZero K K' β ν) ξ) ≤ Ps ^ (-(50 : ℝ)) := fun ξ hξ => by
    apply hcold ξ
    refine ⟨hξ.1, hξ.2.trans ?_⟩
    exact add_le_add_right (div_le_div_of_nonneg_right (by nlinarith only [hKZ_ge_KN, hlogPs100]) hPs0.le) 1
  obtain ⟨hq_glob, hw_glob, hw_tail, hw_win, hloc⟩ :=
    profile_inner_bounds hν1 hν2 Fa Pr hPE hPμ0.1 hPμ0.2 hPF hmax rfl hPs0 hβP hKZ2000 hKN_le' hC0
      hrel hratio hPstar hPs_big hCq_big
  -- Package the constructed profile & resolvents
  refine ⟨ha, Pr, Γ, Φ, Ps, hPs0, hPE, hPμ, hPμ0, hPF, HΓ, HΦ, ⟨ξm, hξm, hmax, rfl⟩,
    fun z hzre hzlo hzhi => ?_⟩
  set U := gaugeU (a := a) (c₀ := innerC0) hPs0
  set Ω : ℂ := z / ((Ps ^ 2 : ℝ) : ℂ)
  have hΩ_norm : ‖Ω‖ = ‖z‖ / Ps ^ 2 := by
    simp only [Ω, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hPs0)]
  have ha12_lo : a ^ (-(12 : ℤ)) = 1 / a ^ 12 := by rw [zpow_neg, zpow_ofNat, one_div]
  rw [ha12_lo] at hzlo
  have hΩ_lo : 1 / a ^ 12 ≤ ‖Ω‖ := by rwa [hΩ_norm]
  have hΩ_hi : ‖Ω‖ ≤ Cstar := by rwa [hΩ_norm]
  have hΩ0 : 0 < ‖Ω‖ := lt_of_lt_of_le (by positivity) hΩ_lo
  have hz_lo : Ps ^ 2 / a ^ 12 ≤ ‖z‖ := by
    rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hPs0)] at hzlo
    rw [div_le_iff₀ (by positivity)]; linarith only [hzlo]
  have hz0 : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hz_lo
  -- `c_strip * a ≤ (1 / 192) * (Ps ^ 2 / a ^ 12)` and `10 * a ≤ Ps ^ 2 / a ^ 12`
  have ha13_Ps : 1000 * (c_strip + 1) * a ^ 13 ≤ Ps := by
    have ha13 : a ^ 13 ≤ 3 ^ 13 * Real.log Ps ^ 13 := by
      calc a ^ 13 ≤ (3 * Real.log Ps) ^ 13 := pow_le_pow_left₀ ha.le ha3 13
        _ = 3 ^ 13 * Real.log Ps ^ 13 := by ring
    have h1 : 1000 * (c_strip + 1) * 3 ^ 13 ≤ Bpoly :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    calc 1000 * (c_strip + 1) * a ^ 13
        ≤ (1000 * (c_strip + 1) * 3 ^ 13) * Real.log Ps ^ 13 := by nlinarith only [ha13, hcstrip]
      _ ≤ Bpoly * Real.log Ps ^ 40 :=
          mul_le_mul h1 (hlogPs_mono 13 (by norm_num)) (by positivity) (by positivity)
      _ ≤ Ps := hB_pow_le_Ps
  have hsector_re : -(1 / 16 : ℝ) * ‖z‖ ≤ z.re := by
    have h1 : c_strip * a ≤ (1 / 16 : ℝ) * (Ps ^ 2 / a ^ 12) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      have hPs_sq : Ps ≤ Ps ^ 2 := by nlinarith only [hPs1]
      have h2 : 16 * c_strip * a ^ 13 ≤ Ps := by
        nlinarith only [ha13_Ps, hcstrip, pow_nonneg ha.le 13]
      calc c_strip * a * a ^ 12 = c_strip * a ^ 13 := by ring
        _ ≤ (1 / 16 : ℝ) * Ps := by linarith only [h2]
        _ ≤ (1 / 16 : ℝ) * Ps ^ 2 := by linarith only [hPs_sq]
    linarith only [hzre, h1, hz_lo]
  have h10a : 10 * a ≤ ‖z‖ := by
    have h1 : 10 * a ^ 13 ≤ Ps := by nlinarith only [ha13_Ps, hcstrip, pow_nonneg ha.le 13]
    have hPs_sq : Ps ≤ Ps ^ 2 := by nlinarith only [hPs1]
    have h2 : 10 * a ≤ Ps ^ 2 / a ^ 12 := by
      rw [le_div_iff₀ (by positivity)]
      calc 10 * a * a ^ 12 = 10 * a ^ 13 := by ring
        _ ≤ Ps := h1
        _ ≤ Ps ^ 2 := hPs_sq
    linarith only [h2, hz_lo]
  -- Both `(thermalData ha).Good z` and `D.Good z` hold!
  have hGood : (thermalData ha).Good z := ⟨by linarith only [hsector_re, norm_nonneg z], h10a⟩
  have hVμ : ∀ x, Pr.Vm.f x ≤ Pr.μ := fun x => by show Pr.μ - Pr.E x ≤ Pr.μ; linarith [Pr.hE0 x]
  let DF : ScalarData a := {
    ha := ha, ν := ν, hν1 := hν1, hν2 := hν2,
    V := Pr.Vm.f, hV := Pr.Vm.meas, K := Pr.Vm.K, hK0 := Pr.Vm.K0, hK := Pr.Vm.bound,
    μ := Pr.μ, hVμ := hVμ, hμa := by linarith only [hPμ0.2, ha1] }
  have hzΓ : z ∈ nonEig (ouGenLin ha) := by
    intro u hu
    apply ScalarData.inj hGood u
    rw [thermal_op ha u]; change z • (u : _) - ouGenLin ha u = 0; rw [hu, sub_self]
  have hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 Pr.Vm) := fun u hu =>
    ScalarData.inj (D := DF) hGood u (by change z • (u : _) - commonLin ha hν1 hν2 Pr.Vm u = 0; rw [hu, sub_self])
  refine ⟨hzΓ, hzΦ, ?_⟩
  obtain ⟨hΦn, hΓn, -, -, -, -⟩ :=
    kOp_point_bound Pr ha ha1 hν1 hν2 hPμ0.1 hPμ0.2 HΓ HΦ hGood hzΓ hzΦ
  -- Apply `schur_eq_normalized` and `local_bracket_approx` on `J = [-Z, Z]`, `D = a^8`
  set Z : ℝ := KZ * Real.log Ps
  set D : ℝ := a ^ 8
  have hZ0 : 0 ≤ Z := by positivity
  have hD1 : 1 ≤ D := one_le_pow₀ ha1
  have hD0 : 0 < D := by linarith only [hD1]
  have h2ZD : 2 * Z ≤ D := by
    have hlog_2a : Real.log Ps ≤ 2 * a := by
      have := Real.log_le_log hPs0 hPs_exp; rwa [Real.log_exp] at this
    have h100KZ : 100 * KZ ≤ a := le_trans (le_max_right _ _) ha_big
    have ha28 : a ^ 2 ≤ a ^ 8 := pow_le_pow_right₀ ha1 (by norm_num)
    show 2 * (KZ * Real.log Ps) ≤ a ^ 8
    have hKZ0 : 0 ≤ KZ := by linarith only [hKZ2000]
    have h1 : KZ * Real.log Ps ≤ KZ * (2 * a) := mul_le_mul_of_nonneg_left hlog_2a hKZ0
    nlinarith only [h1, h100KZ, ha28, ha1000]
  have hDP : 2 * D + |innerC0| ≤ Ps / 4 := by
    have h0 := (le_max_right _ _).trans ((le_max_left _ _).trans hPs_big)
    show 2 * a ^ 8 + |innerC0| ≤ Ps / 4
    linarith only [h0, pow_nonneg ha.le 8, abs_nonneg innerC0]
  have hgXi_m : Measurable (gXi Ps innerC0) :=
    (continuous_iff_continuousAt.mpr fun η => (hasDerivAt_gXi hPs0 η).continuousAt).measurable
  set wβ := InnerCount.multOp (fun η => (Pr.Sr hν0).f (gXi Ps innerC0 η) / Ps)
    (((Pr.Sr hν0).meas.comp hgXi_m).div_const Ps) (2 * InnerCount.CwDecay)
    (by have := InnerCount.CwDecay_pos; positivity) hw_glob
  set qβ := InnerCount.multOp (fun η => Pr.E (gXi Ps innerC0 η) / (ν * Ps ^ 2))
    ((Pr.ME.meas.comp hgXi_m).div_const (ν * Ps ^ 2)) (1 / 2) (by norm_num) hq_glob
  set Gβ : L2R →L[ℂ] L2R := ((Ps ^ 2 : ℝ) : ℂ) • conjU U.symm (Γ z)
  set Rβ : L2R →L[ℂ] L2R := ((ν * Ps ^ 2 : ℝ) : ℂ) • conjU U.symm (Φ z)
  set Mβ : L2R →L[ℂ] L2R := Gβ * (1 - qβ * Rβ)
  set Min : L2R →L[ℂ] L2R := InnerCount.GRes Ω * (1 - InnerCount.qMult * InnerCount.ROmega ν⁻¹ Ω)
  have hŠ_eq : conjU U.symm (schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z)) = wβ * Mβ * wβ := by
    have h1 := schur_eq_normalized Pr ha hν0 hPs0 (by have := InnerCount.CwDecay_pos; positivity)
      hw_glob hq_glob (Γ z) (Φ z)
    dsimp only at h1
    simpa only [Mβ, mul_assoc] using h1
  have hSin_eq : innerSin ν Ω = InnerCount.wMult * Min * InnerCount.wMult := by
    unfold innerSin; simp only [Min, mul_assoc]
  -- Norms of `Gβ`, `Rβ`, `Mβ`, `Min`, `wβ`, `wMult`
  have hGβn : ‖Gβ‖ ≤ 16 / ‖Ω‖ := by
    calc ‖Gβ‖ = Ps ^ 2 * ‖conjU U.symm (Γ z)‖ := by
          simp only [Gβ, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hPs0)]
      _ ≤ Ps ^ 2 * ‖Γ z‖ := mul_le_mul_of_nonneg_left (norm_conjU_le U.symm (Γ z)) (sq_nonneg Ps)
      _ ≤ Ps ^ 2 * (16 / ‖z‖) := mul_le_mul_of_nonneg_left hΓn (sq_nonneg Ps)
      _ = 16 / ‖Ω‖ := by rw [hΩ_norm]; field_simp
  have hRβn : ‖Rβ‖ ≤ 16 / ‖Ω‖ := by
    calc ‖Rβ‖ = ν * Ps ^ 2 * ‖conjU U.symm (Φ z)‖ := by
          simp only [Rβ, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < ν * Ps ^ 2)]
      _ ≤ ν * Ps ^ 2 * ‖Φ z‖ := mul_le_mul_of_nonneg_left (norm_conjU_le U.symm (Φ z)) (by positivity)
      _ ≤ 1 * Ps ^ 2 * (16 / ‖z‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hν2 (sq_nonneg Ps)) hΦn (norm_nonneg _) (by positivity)
      _ = 16 / ‖Ω‖ := by rw [hΩ_norm]; field_simp
  have hΩ_inv : 1 / ‖Ω‖ ≤ a ^ 12 := by
    rw [div_le_iff₀ hΩ0]
    rw [div_le_iff₀ (by positivity)] at hΩ_lo
    linarith only [hΩ_lo]
  have hMβn : ‖Mβ‖ ≤ 144 * a ^ 24 := by
    have hqβn : ‖qβ‖ ≤ 1 / 2 := InnerCount.norm_multOp_le _ (by norm_num) _
    have h1 : ‖(1 : L2R →L[ℂ] L2R) - qβ * Rβ‖ ≤ 1 + 8 * a ^ 12 := by
      calc ‖(1 : L2R →L[ℂ] L2R) - qβ * Rβ‖ ≤ ‖(1 : L2R →L[ℂ] L2R)‖ + ‖qβ * Rβ‖ := norm_sub_le _ _
        _ ≤ 1 + ‖qβ‖ * ‖Rβ‖ := add_le_add ContinuousLinearMap.norm_id_le (norm_mul_le _ _)
        _ ≤ 1 + (1 / 2) * (16 / ‖Ω‖) := add_le_add le_rfl (mul_le_mul hqβn hRβn (norm_nonneg _) (by norm_num))
        _ = 1 + 8 * (1 / ‖Ω‖) := by ring
        _ ≤ 1 + 8 * a ^ 12 := by linarith only [hΩ_inv]
    have ha12 : 1 ≤ a ^ 12 := one_le_pow₀ ha1
    calc ‖Mβ‖ ≤ ‖Gβ‖ * ‖(1 : L2R →L[ℂ] L2R) - qβ * Rβ‖ := norm_mul_le _ _
      _ ≤ (16 * a ^ 12) * (1 + 8 * a ^ 12) :=
          mul_le_mul (hGβn.trans (by linarith only [hΩ_inv, show 16 / ‖Ω‖ = 16 * (1 / ‖Ω‖) by ring]))
            h1 (norm_nonneg _) (by positivity)
      _ ≤ 16 * a ^ 12 * (9 * a ^ 12) := by gcongr; linarith only [ha12]
      _ = 144 * a ^ 24 := by ring
  have hΩre : -(1 / 16 : ℝ) * ‖Ω‖ ≤ Ω.re := by
    have he : Ω.re = z.re / Ps ^ 2 := by
      simp only [Ω, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
    rw [he, hΩ_norm, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hsector_re (sq_nonneg Ps)
  have hMinn : ‖Min‖ ≤ 4 * a ^ 24 := by
    have hG := GRes_norm_sector hΩ0 hΩre
    have hR := ROmega_norm_sector hν1 hν2 hΩ0 hΩre
    have hq : ‖InnerCount.qMult‖ ≤ 1 / 2 := InnerCount.norm_multOp_le _ (by norm_num) _
    have h1 : ‖(1 : L2R →L[ℂ] L2R) - InnerCount.qMult * InnerCount.ROmega ν⁻¹ Ω‖ ≤ 1 + a ^ 12 := by
      calc ‖(1 : L2R →L[ℂ] L2R) - InnerCount.qMult * InnerCount.ROmega ν⁻¹ Ω‖
          ≤ ‖(1 : L2R →L[ℂ] L2R)‖ + ‖InnerCount.qMult * InnerCount.ROmega ν⁻¹ Ω‖ := norm_sub_le _ _
        _ ≤ 1 + ‖InnerCount.qMult‖ * ‖InnerCount.ROmega ν⁻¹ Ω‖ :=
            add_le_add ContinuousLinearMap.norm_id_le (norm_mul_le _ _)
        _ ≤ 1 + (1 / 2) * (2 / ‖Ω‖) := add_le_add le_rfl (mul_le_mul hq hR (norm_nonneg _) (by norm_num))
        _ = 1 + 1 / ‖Ω‖ := by ring
        _ ≤ 1 + a ^ 12 := by linarith only [hΩ_inv]
    have ha12 : 1 ≤ a ^ 12 := one_le_pow₀ ha1
    calc ‖Min‖ ≤ ‖InnerCount.GRes Ω‖ * ‖(1 : L2R →L[ℂ] L2R) - InnerCount.qMult * InnerCount.ROmega ν⁻¹ Ω‖ :=
          norm_mul_le _ _
      _ ≤ (2 * a ^ 12) * (1 + a ^ 12) :=
          mul_le_mul (hG.trans (by linarith only [hΩ_inv, show 2 / ‖Ω‖ = 2 * (1 / ‖Ω‖) by ring]))
            h1 (norm_nonneg _) (by positivity)
      _ ≤ 2 * a ^ 12 * (2 * a ^ 12) := by gcongr; linarith only [ha12]
      _ = 4 * a ^ 24 := by ring
  have hwβn : ‖wβ‖ ≤ 2 * InnerCount.CwDecay := InnerCount.norm_multOp_le _ (by have := InnerCount.CwDecay_pos; positivity) _
  -- Split `Š_z - S_in(Ω)` using `Π_J = indOp (Icc (-Z) Z)` and `Π_{J^c} = indOp (Icc (-Z) Z)ᶜ`
  set J : Set ℝ := Icc (-Z) Z
  have hJm : MeasurableSet J := measurableSet_Icc
  set PJ : L2R →L[ℂ] L2R := indOp J hJm
  set PJc : L2R →L[ℂ] L2R := indOp Jᶜ hJm.compl
  have hsplit_op : ∀ A : L2R →L[ℂ] L2R, A = PJ * A * PJ + PJc * A + PJ * A * PJc := fun A => by
    have h1 : PJ + PJc = 1 := indOp_add_compl hJm
    calc A = 1 * A := (one_mul A).symm
      _ = (PJ + PJc) * A := by rw [← h1]
      _ = PJ * A * 1 + PJc * A := by rw [add_mul, mul_one]
      _ = PJ * A * (PJ + PJc) + PJc * A := by rw [← h1]
      _ = PJ * A * PJ + PJc * A + PJ * A * PJc := by rw [mul_add]; abel
  -- Tail norms for `Š_z` and `S_in(Ω)`
  have hPJc_wβ : ‖PJc * wβ‖ ≤ 1 / Ps ^ 20 ∧ ‖wβ * PJc‖ ≤ 1 / Ps ^ 20 :=
    indOp_mul_eq hJm.compl _ (by have := InnerCount.CwDecay_pos; positivity) hw_glob (by positivity)
      (fun t ht => hw_tail t (by
        by_contra hlt; push Not at hlt; exact ht (abs_le.mp hlt.le)))
  have hPJc_w : ‖PJc * InnerCount.wMult‖ ≤ InnerCount.CwDecay / Ps ^ 20 ∧
      ‖InnerCount.wMult * PJc‖ ≤ InnerCount.CwDecay / Ps ^ 20 :=
    indOp_mul_eq hJm.compl continuous_uVec.measurable zero_le_one _ (by positivity)
      (fun t ht => by
        have hZle : Z ≤ |t| := by by_contra hlt; push Not at hlt; exact ht (abs_le.mp hlt.le)
        rw [abs_of_nonneg (uVec_nonneg t)]
        have h1 := InnerCount.uVec_le_exp_neg_third t
        have hZ60 : 60 * Real.log Ps ≤ Z := by show 60 * Real.log Ps ≤ KZ * Real.log Ps; nlinarith only [hKZ2000, hlogPs100]
        have h2 : Real.exp (-|t| / 3) ≤ 1 / Ps ^ 20 := by
          calc Real.exp (-|t| / 3) ≤ Real.exp (-(20 * Real.log Ps)) :=
                Real.exp_le_exp.mpr (by linarith only [hZle, hZ60])
            _ = (Real.exp (20 * Real.log Ps))⁻¹ := Real.exp_neg _
            _ = ((Real.exp (Real.log Ps)) ^ 20)⁻¹ := by
                rw [← Real.exp_nat_mul]; norm_cast
            _ = 1 / Ps ^ 20 := by rw [Real.exp_log hPs0, one_div]
        calc uVec t ≤ InnerCount.CwDecay * Real.exp (-|t| / 3) := h1
          _ ≤ InnerCount.CwDecay * (1 / Ps ^ 20) := mul_le_mul_of_nonneg_left h2 InnerCount.CwDecay_pos.le
          _ = InnerCount.CwDecay / Ps ^ 20 := by ring)
  have htail_small : 1000 * InnerCount.CwDecay ^ 2 * a ^ 24 / Ps ^ 20 ≤ 1 / Ps := by
    have ha24 : a ^ 24 ≤ 3 ^ 24 * Real.log Ps ^ 24 := by
      calc a ^ 24 ≤ (3 * Real.log Ps) ^ 24 := pow_le_pow_left₀ ha.le ha3 24
        _ = 3 ^ 24 * Real.log Ps ^ 24 := by ring
    have h1 : 1000 * InnerCount.CwDecay ^ 2 ≤ Bpoly :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have h2 : 3 ^ 24 ≤ Ps ^ 2 := by
      have h312 : (3 : ℝ) ^ 12 ≤ Real.exp (Real.log Ps / 2) := by
        have h2a : 2 * Real.log c312 + 10 ≤ Real.log Ps :=
          le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlogPs_ge
        have h2b : Real.log c312 ≤ Real.log Ps / 2 :=
          (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by
            have h0 : 2 * Real.log c312 ≤ Real.log Ps := by linarith only [h2a]
            rw [mul_comm]; exact h0)
        have hc312_pos : 0 < c312 := by simp only [c312]; positivity
        calc (3 : ℝ) ^ 12 ≤ c312 := by simp only [c312]; linarith
          _ = Real.exp (Real.log c312) := (Real.exp_log hc312_pos).symm
          _ ≤ Real.exp (Real.log Ps / 2) := Real.exp_le_exp.mpr h2b
      have h324 : (3 ^ 12 : ℝ) ^ 2 ≤ Ps := by
        calc (3 ^ 12 : ℝ) ^ 2 ≤ Real.exp (Real.log Ps / 2) ^ 2 := pow_le_pow_left₀ (by positivity) h312 2
          _ = Real.exp (Real.log Ps) := by rw [← Real.exp_nat_mul]; congr 1; ring
          _ = Ps := Real.exp_log hPs0
      have hPs_le : Ps ≤ Ps ^ 2 := by nlinarith only [hPs1]
      linarith only [h324, hPs_le, show (3 ^ 12 : ℝ) ^ 2 = 3 ^ 24 by norm_num]
    have hnum : 1000 * InnerCount.CwDecay ^ 2 * a ^ 24 ≤ Ps ^ 3 := by
      calc 1000 * InnerCount.CwDecay ^ 2 * a ^ 24
          ≤ (Bpoly * Real.log Ps ^ 24) * 3 ^ 24 := by
            have h3 : 1000 * InnerCount.CwDecay ^ 2 * (3 ^ 24 * Real.log Ps ^ 24) =
                (1000 * InnerCount.CwDecay ^ 2 * Real.log Ps ^ 24) * 3 ^ 24 := by ring
            have h4 : 1000 * InnerCount.CwDecay ^ 2 * a ^ 24 ≤
                1000 * InnerCount.CwDecay ^ 2 * (3 ^ 24 * Real.log Ps ^ 24) :=
              mul_le_mul_of_nonneg_left ha24 (by positivity)
            rw [h3] at h4
            exact h4.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity))
        _ ≤ (Bpoly * Real.log Ps ^ 40) * Ps ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hlogPs_mono 24 (by norm_num))
              (by have := InnerCount.CwDecay_pos; positivity)) h2 (by positivity) (by positivity)
        _ ≤ Ps * Ps ^ 2 := mul_le_mul_of_nonneg_right hB_pow_le_Ps (sq_nonneg Ps)
        _ = Ps ^ 3 := by ring
    rw [div_le_div_iff₀ (by positivity) hPs0]
    have hPs16 : Ps ^ 4 ≤ Ps ^ 20 := pow_le_pow_right₀ hPs1 (by norm_num)
    calc 1000 * InnerCount.CwDecay ^ 2 * a ^ 24 * Ps ≤ Ps ^ 3 * Ps := mul_le_mul_of_nonneg_right hnum hPs0.le
      _ = Ps ^ 4 := by ring
      _ ≤ 1 * Ps ^ 20 := by linarith only [hPs16]
  have hTail_Š : ‖PJc * (wβ * Mβ * wβ)‖ + ‖PJ * (wβ * Mβ * wβ) * PJc‖ ≤ 1 / Ps := by
    have h1 : ‖PJc * (wβ * Mβ * wβ)‖ ≤ 288 * InnerCount.CwDecay * a ^ 24 / Ps ^ 20 := by
      rw [show PJc * (wβ * Mβ * wβ) = (PJc * wβ) * Mβ * wβ by simp only [mul_assoc]]
      calc ‖(PJc * wβ) * Mβ * wβ‖ ≤ ‖PJc * wβ‖ * ‖Mβ‖ * ‖wβ‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ (1 / Ps ^ 20) * (144 * a ^ 24) * (2 * InnerCount.CwDecay) :=
            mul_le_mul (mul_le_mul hPJc_wβ.1 hMβn (norm_nonneg _) (by positivity)) hwβn
              (norm_nonneg _) (by positivity)
        _ = 288 * InnerCount.CwDecay * a ^ 24 / Ps ^ 20 := by ring
    have h2 : ‖PJ * (wβ * Mβ * wβ) * PJc‖ ≤ 288 * InnerCount.CwDecay * a ^ 24 / Ps ^ 20 := by
      rw [show PJ * (wβ * Mβ * wβ) * PJc = PJ * wβ * Mβ * (wβ * PJc) by simp only [mul_assoc]]
      calc ‖PJ * wβ * Mβ * (wβ * PJc)‖
          ≤ ‖PJ‖ * ‖wβ‖ * ‖Mβ‖ * ‖wβ * PJc‖ := by
            refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
            exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ 1 * (2 * InnerCount.CwDecay) * (144 * a ^ 24) * (1 / Ps ^ 20) := by
            have hP1 : ‖PJ‖ ≤ 1 := norm_indOp_le hJm
            refine mul_le_mul ?_ hPJc_wβ.2 (norm_nonneg _) (by positivity)
            refine mul_le_mul ?_ hMβn (norm_nonneg _) (by positivity)
            exact mul_le_mul hP1 hwβn (norm_nonneg _) zero_le_one
        _ = 288 * InnerCount.CwDecay * a ^ 24 / Ps ^ 20 := by ring
    have hCw1 : (1 : ℝ) ≤ InnerCount.CwDecay := le_max_left _ _
    have hCw2 : InnerCount.CwDecay ≤ InnerCount.CwDecay ^ 2 := by nlinarith only [hCw1]
    calc ‖PJc * (wβ * Mβ * wβ)‖ + ‖PJ * (wβ * Mβ * wβ) * PJc‖
        ≤ 576 * InnerCount.CwDecay * a ^ 24 / Ps ^ 20 := by
          have hs : 288 * InnerCount.CwDecay * a ^ 24 / Ps ^ 20 +
              288 * InnerCount.CwDecay * a ^ 24 / Ps ^ 20 =
              576 * InnerCount.CwDecay * a ^ 24 / Ps ^ 20 := by ring
          linarith only [h1, h2, hs]
      _ ≤ 1000 * InnerCount.CwDecay ^ 2 * a ^ 24 / Ps ^ 20 := by
          gcongr; nlinarith only [hCw2, hCw0]
      _ ≤ 1 / Ps := htail_small
  have hTail_Sin : ‖PJc * (InnerCount.wMult * Min * InnerCount.wMult)‖ +
      ‖PJ * (InnerCount.wMult * Min * InnerCount.wMult) * PJc‖ ≤ 1 / Ps := by
    have hwn2 : ‖InnerCount.wMult‖ ≤ 2 * InnerCount.CwDecay := by
      have h1 : ‖InnerCount.wMult‖ ≤ 1 := InnerCount.norm_multOp_le _ zero_le_one _
      have h2 : (1 : ℝ) ≤ InnerCount.CwDecay := le_max_left _ _
      linarith only [h1, h2]
    have h1 : ‖PJc * (InnerCount.wMult * Min * InnerCount.wMult)‖ ≤
        8 * InnerCount.CwDecay ^ 2 * a ^ 24 / Ps ^ 20 := by
      rw [show PJc * (InnerCount.wMult * Min * InnerCount.wMult) =
          (PJc * InnerCount.wMult) * Min * InnerCount.wMult by simp only [mul_assoc]]
      calc ‖(PJc * InnerCount.wMult) * Min * InnerCount.wMult‖
          ≤ ‖PJc * InnerCount.wMult‖ * ‖Min‖ * ‖InnerCount.wMult‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ (InnerCount.CwDecay / Ps ^ 20) * (4 * a ^ 24) * (2 * InnerCount.CwDecay) :=
            mul_le_mul (mul_le_mul hPJc_w.1 hMinn (norm_nonneg _) (by positivity)) hwn2
              (norm_nonneg _) (by positivity)
        _ = 8 * InnerCount.CwDecay ^ 2 * a ^ 24 / Ps ^ 20 := by ring
    have h2 : ‖PJ * (InnerCount.wMult * Min * InnerCount.wMult) * PJc‖ ≤
        8 * InnerCount.CwDecay ^ 2 * a ^ 24 / Ps ^ 20 := by
      rw [show PJ * (InnerCount.wMult * Min * InnerCount.wMult) * PJc =
          PJ * InnerCount.wMult * Min * (InnerCount.wMult * PJc) by simp only [mul_assoc]]
      calc ‖PJ * InnerCount.wMult * Min * (InnerCount.wMult * PJc)‖
          ≤ ‖PJ‖ * ‖InnerCount.wMult‖ * ‖Min‖ * ‖InnerCount.wMult * PJc‖ := by
            refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
            exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ 1 * (2 * InnerCount.CwDecay) * (4 * a ^ 24) * (InnerCount.CwDecay / Ps ^ 20) := by
            have hP1 : ‖PJ‖ ≤ 1 := norm_indOp_le hJm
            refine mul_le_mul ?_ hPJc_w.2 (norm_nonneg _) (by positivity)
            refine mul_le_mul ?_ hMinn (norm_nonneg _) (by positivity)
            exact mul_le_mul hP1 hwn2 (norm_nonneg _) zero_le_one
        _ = 8 * InnerCount.CwDecay ^ 2 * a ^ 24 / Ps ^ 20 := by ring
    calc _ ≤ 16 * InnerCount.CwDecay ^ 2 * a ^ 24 / Ps ^ 20 := by
          have hs : 8 * InnerCount.CwDecay ^ 2 * a ^ 24 / Ps ^ 20 +
              8 * InnerCount.CwDecay ^ 2 * a ^ 24 / Ps ^ 20 =
              16 * InnerCount.CwDecay ^ 2 * a ^ 24 / Ps ^ 20 := by ring
          linarith only [h1, h2, hs]
      _ ≤ 1000 * InnerCount.CwDecay ^ 2 * a ^ 24 / Ps ^ 20 := by gcongr; norm_num
      _ ≤ 1 / Ps := htail_small
  -- Main localized block `‖PJ * (Š_z - S_in(Ω)) * PJ‖`
  have hMain : ‖PJ * (wβ * Mβ * wβ - InnerCount.wMult * Min * InnerCount.wMult) * PJ‖ ≤
      4 * InnerCount.CwDecay ^ 2 * (12000 * Cε * Emax + 20000 * Emax + 48 * C) * a ^ 44 / Ps := by
    have hχ := smoothCut_props hD0
    have hχc : Continuous (smoothCut D) := continuous_iff_continuousAt.mpr fun t => (hχ.1 t).continuousAt
    have hχb : ∀ t, |smoothCut D t| ≤ 1 := fun t => by rw [abs_of_nonneg (hχ.2.2.2.1 t).1]; exact (hχ.2.2.2.1 t).2
    set χM : L2R →L[ℂ] L2R := InnerCount.multOp (smoothCut D) hχc.measurable 1 zero_le_one hχb
    have hPJ_χ : PJ * χM = PJ := indOp_comp_smoothCut hD0 (by linarith only [h2ZD, hZ0])
    set wβJ : L2R →L[ℂ] L2R := PJ * wβ
    set wJ : L2R →L[ℂ] L2R := PJ * InnerCount.wMult
    have hwβ_comm : wβ * PJ = wβJ := (indOp_comm_multOp hJm _ _ _).symm
    have hw_comm : InnerCount.wMult * PJ = wJ := (indOp_comm_multOp hJm _ _ _).symm
    have hdw : ‖wβJ - wJ‖ ≤ 3 * InnerCount.CwDecay * C * a ^ 6 / Ps :=
      indOp_mul_sub_multOp hJm _ continuous_uVec.measurable _ zero_le_one hw_glob _ (by positivity)
        (fun t ht => hw_win t (abs_le.mpr ht))
    have hwβJ_n : ‖wβJ‖ ≤ 2 * InnerCount.CwDecay := norm_indOp_mul_le hJm _ _ _
    have hwJ_n : ‖wJ‖ ≤ 2 * InnerCount.CwDecay := by
      have h1 : ‖wJ‖ ≤ 1 := norm_indOp_mul_le hJm _ zero_le_one _
      have h2 : (1 : ℝ) ≤ InnerCount.CwDecay := le_max_left _ _
      linarith only [h1, h2]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
    -- Algebraic split on `h`
    have hact : (PJ * (wβ * Mβ * wβ - InnerCount.wMult * Min * InnerCount.wMult) * PJ) h =
        wβJ (Mβ (wβJ h) - χM (Min (wβJ h))) +
          (wβJ - wJ) (Min (wβJ h)) + wJ (Min ((wβJ - wJ) h)) := by
      have hχ_act : wβJ (χM (Min (wβJ h))) = wβJ (Min (wβJ h)) := by
        have hcomm : wβJ * χM = wβJ := by
          calc wβJ * χM = (wβ * PJ) * χM := by rw [hwβ_comm]
            _ = wβ * (PJ * χM) := by rw [mul_assoc]
            _ = wβ * PJ := by rw [hPJ_χ]
            _ = wβJ := hwβ_comm
        exact congrArg (fun T : L2R →L[ℂ] L2R => T (Min (wβJ h))) hcomm
      have h1 : (PJ * (wβ * Mβ * wβ - InnerCount.wMult * Min * InnerCount.wMult) * PJ) h =
          wβJ (Mβ (wβJ h)) - wJ (Min (wJ h)) := by
        have heq1 : PJ * (wβ * Mβ * wβ) * PJ = wβJ * Mβ * wβJ := by
          calc PJ * (wβ * Mβ * wβ) * PJ = (PJ * wβ) * Mβ * (wβ * PJ) := by noncomm_ring
            _ = wβJ * Mβ * wβJ := by rw [hwβ_comm]
        have heq2 : PJ * (InnerCount.wMult * Min * InnerCount.wMult) * PJ = wJ * Min * wJ := by
          calc PJ * (InnerCount.wMult * Min * InnerCount.wMult) * PJ =
                (PJ * InnerCount.wMult) * Min * (InnerCount.wMult * PJ) := by noncomm_ring
            _ = wJ * Min * wJ := by rw [hw_comm]
        have heq : PJ * (wβ * Mβ * wβ - InnerCount.wMult * Min * InnerCount.wMult) * PJ =
            wβJ * Mβ * wβJ - wJ * Min * wJ := by
          rw [mul_sub, sub_mul, heq1, heq2]
        rw [heq]; rfl
      rw [h1, map_sub, hχ_act, sub_apply, sub_apply, map_sub, map_sub]
      abel
    rw [hact]
    -- Term 1 via `local_bracket_approx` applied to `g = wβJ h`
    set g : L2R := wβJ h
    have hgsupp : ∀ᵐ t ∂volume, t ∉ Icc (-Z) Z → (g : ℝ → ℂ) t = 0 := by
      show ∀ᵐ t ∂volume, t ∉ J → ((PJ (wβ h) : L2R) : ℝ → ℂ) t = 0
      exact indOp_supp hJm (wβ h)
    have hεc0 : 0 ≤ Cε * a ^ 8 / Ps := by positivity
    have hloc_g := local_bracket_approx Pr ha hν1 hν2 hPs0 hZ0 hD1 h2ZD hDP hεc0
      HΓ HΦ hzΓ hzΦ hΓn hΦn hz0 hsector_re hq_glob hloc g hgsupp
    dsimp only at hloc_g
    set κ : ℝ := Real.sqrt ‖Ω‖
    set Efac : ℝ := Real.exp (κ / 8)
    set tail : ℝ := Real.exp (κ / 8 - (1 / 20 : ℝ) * κ * D)
    have hκ_lo : 1 / a ^ 6 ≤ κ := by
      have hsq : (1 / a ^ 6) ^ 2 ≤ ‖Ω‖ := by
        rw [div_pow, one_pow, show (a ^ 6) ^ 2 = a ^ 12 by ring]; exact hΩ_lo
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / a ^ 6)]
      exact Real.sqrt_le_sqrt hsq
    have hκ_hi : κ ≤ Real.sqrt Cstar := Real.sqrt_le_sqrt hΩ_hi
    have hκ0 : 0 < κ := lt_of_lt_of_le (by positivity) hκ_lo
    have hκ_inv : 1 / κ ≤ a ^ 6 := by
      rw [div_le_iff₀ hκ0]
      rw [div_le_iff₀ (by positivity)] at hκ_lo; linarith only [hκ_lo]
    have hEfac_le : Efac ≤ Emax := Real.exp_le_exp.mpr (by linarith only [hκ_hi])
    have htail_le : a ^ 24 * tail ≤ Emax / Ps := by
      have hκD : a ^ 2 ≤ κ * D := by
        have h1 : (1 / a ^ 6) * a ^ 8 ≤ κ * D := mul_le_mul_of_nonneg_right hκ_lo (by positivity)
        have h2 : (1 / a ^ 6) * a ^ 8 = a ^ 2 := by field_simp
        linarith only [h1, h2]
      have ht1 : tail ≤ Emax * Real.exp (-((1 / 20 : ℝ) * a ^ 2)) := by
        calc tail = Real.exp (κ / 8) * Real.exp (-((1 / 20 : ℝ) * (κ * D))) := by
              simp only [tail]; rw [← Real.exp_add]; congr 1; ring
          _ ≤ Emax * Real.exp (-((1 / 20 : ℝ) * a ^ 2)) :=
              mul_le_mul hEfac_le (Real.exp_le_exp.mpr (by linarith only [hκD])) (Real.exp_pos _).le (by positivity)
      calc a ^ 24 * tail ≤ Emax * (a ^ 24 * Real.exp (-((1 / 20 : ℝ) * a ^ 2))) := by
            have := mul_le_mul_of_nonneg_left ht1 (pow_nonneg ha.le 24); linarith only [this]
        _ ≤ Emax * (1 / Ps) := mul_le_mul_of_nonneg_left (superexp_tail_le_inv_Ps ha1000 hPs0 hPs_exp) (by positivity)
        _ = Emax / Ps := by ring
    -- Simplify the `local_bracket_approx` coefficient to `(12000 * Cε * Emax + 20000 * Emax) * a ^ 44 / Ps`
    have hcoef_le :
        16 / ‖Ω‖ * (4 * (Cε * a ^ 8 / Ps) / ‖Ω‖ * Efac + (60 / ‖Ω‖ + 16 / κ) * tail) +
          8 / ‖Ω‖ * (16 / ‖Ω‖ * ((Cε * a ^ 8 / Ps) * (8 / ‖Ω‖ + 4 / κ) * Efac +
              (60 / ‖Ω‖ + 8 * (Cε * a ^ 8 / Ps) / ‖Ω‖ + 16 / κ) * tail)) +
          64 * (Cε * a ^ 8 / Ps) / ‖Ω‖ ^ 2 * Efac +
          16 / ‖Ω‖ * (8 * (Cε * a ^ 8 / Ps) / ‖Ω‖ ^ 2 * Efac +
              (120 / ‖Ω‖ ^ 2 + 32 / (‖Ω‖ * κ)) * tail) ≤
        (12000 * Cε * Emax + 20000 * Emax) * a ^ 44 / Ps := by
      have ha6_12 : a ^ 6 ≤ a ^ 12 := pow_le_pow_right₀ ha1 (by norm_num)
      have ha12_24 : a ^ 12 ≤ a ^ 24 := pow_le_pow_right₀ ha1 (by norm_num)
      have ha24_36 : a ^ 24 ≤ a ^ 36 := pow_le_pow_right₀ ha1 (by norm_num)
      have ha36_44 : a ^ 36 ≤ a ^ 44 := pow_le_pow_right₀ ha1 (by norm_num)
      have hΩ2 : 1 / ‖Ω‖ ^ 2 ≤ a ^ 24 := by
        have := pow_le_pow_left₀ (by positivity) hΩ_inv 2
        rwa [div_pow, one_pow, show (a ^ 12) ^ 2 = a ^ 24 by ring] at this
      have hΩ3 : 1 / ‖Ω‖ ^ 3 ≤ a ^ 36 := by
        have := pow_le_pow_left₀ (by positivity) hΩ_inv 3
        rwa [div_pow, one_pow, show (a ^ 12) ^ 3 = a ^ 36 by ring] at this
      have hΩκ : 1 / (‖Ω‖ * κ) ≤ a ^ 18 := by
        calc 1 / (‖Ω‖ * κ) = (1 / ‖Ω‖) * (1 / κ) := by ring
          _ ≤ a ^ 12 * a ^ 6 := mul_le_mul hΩ_inv hκ_inv (by positivity) (by positivity)
          _ = a ^ 18 := by ring
      have ha18_24 : a ^ 18 ≤ a ^ 24 := pow_le_pow_right₀ ha1 (by norm_num)
      have ha20_44 : a ^ 20 ≤ a ^ 44 := pow_le_pow_right₀ ha1 (by norm_num)
      have ha32_44 : a ^ 32 ≤ a ^ 44 := pow_le_pow_right₀ ha1 (by norm_num)
      have ha38_44 : a ^ 38 ≤ a ^ 44 := pow_le_pow_right₀ ha1 (by norm_num)
      have hε_small : Cε * a ^ 8 / Ps ≤ Cε := by
        have h1 : a ^ 8 ≤ Ps := by
          have := (le_max_right _ _).trans ((le_max_left _ _).trans hPs_big)
          linarith only [this, pow_nonneg ha.le 8, abs_nonneg innerC0]
        rw [div_le_iff₀ hPs0]; nlinarith only [h1, hC0, show (0 : ℝ) < Cε by positivity]
      -- Bound `Efac` terms (all ≤ `12000 * Cε * Emax * a ^ 44 / Ps`) and `tail` terms (all ≤ `20000 * Emax * a ^ 44 / Ps`)
      have ht_bd : a ^ 36 * tail ≤ a ^ 12 * (Emax / Ps) := by
        calc a ^ 36 * tail = a ^ 12 * (a ^ 24 * tail) := by ring
          _ ≤ a ^ 12 * (Emax / Ps) := mul_le_mul_of_nonneg_left htail_le (by positivity)
      have ht_bd44 : a ^ 36 * tail ≤ Emax * a ^ 44 / Ps := by
        have ha12_44 : a ^ 12 ≤ a ^ 44 := pow_le_pow_right₀ ha1 (by norm_num)
        calc a ^ 36 * tail ≤ a ^ 12 * (Emax / Ps) := ht_bd
          _ ≤ a ^ 44 * (Emax / Ps) := mul_le_mul_of_nonneg_right ha12_44 (by positivity)
          _ = Emax * a ^ 44 / Ps := by ring
      have ht_cε : Cε * (a ^ 36 * tail) ≤ Cε * Emax * a ^ 44 / Ps := by
        calc Cε * (a ^ 36 * tail) ≤ Cε * (Emax * a ^ 44 / Ps) := mul_le_mul_of_nonneg_left ht_bd44 (by positivity)
          _ = Cε * Emax * a ^ 44 / Ps := by ring
      have hP1 : 16 / ‖Ω‖ * (4 * (Cε * a ^ 8 / Ps) / ‖Ω‖ * Efac) ≤ 64 * Cε * Emax * a ^ 44 / Ps := by
        calc _ = 64 * (Cε * a ^ 8 / Ps) * (1 / ‖Ω‖ ^ 2) * Efac := by ring
          _ ≤ 64 * (Cε * a ^ 8 / Ps) * a ^ 24 * Emax :=
              mul_le_mul (mul_le_mul_of_nonneg_left hΩ2 (by positivity)) hEfac_le (by positivity) (by positivity)
          _ = 64 * Cε * Emax * a ^ 32 / Ps := by ring
          _ ≤ 64 * Cε * Emax * a ^ 44 / Ps := by gcongr
      have hP2 : 16 / ‖Ω‖ * ((60 / ‖Ω‖ + 16 / κ) * tail) ≤ 1216 * Emax * a ^ 44 / Ps := by
        have h1 : 60 / ‖Ω‖ + 16 / κ ≤ 76 * a ^ 12 := by
          calc 60 / ‖Ω‖ + 16 / κ = 60 * (1 / ‖Ω‖) + 16 * (1 / κ) := by ring
            _ ≤ 60 * a ^ 12 + 16 * a ^ 6 := by gcongr
            _ ≤ 76 * a ^ 12 := by linarith only [ha6_12]
        calc 16 / ‖Ω‖ * ((60 / ‖Ω‖ + 16 / κ) * tail)
            = 16 * (1 / ‖Ω‖) * (60 / ‖Ω‖ + 16 / κ) * tail := by ring
          _ ≤ (16 * a ^ 12) * (76 * a ^ 12) * tail :=
              mul_le_mul_of_nonneg_right (mul_le_mul (by linarith only [hΩ_inv]) h1 (by positivity) (by positivity))
                (Real.exp_pos _).le
          _ = 1216 * (a ^ 24 * tail) := by ring
          _ ≤ 1216 * (Emax / Ps) := mul_le_mul_of_nonneg_left htail_le (by norm_num)
          _ ≤ 1216 * (Emax * a ^ 44 / Ps) := by
              have : (1 : ℝ) ≤ a ^ 44 := one_le_pow₀ ha1
              have h0 : 0 ≤ Emax / Ps := by positivity
              nlinarith only [this, h0, show Emax * a ^ 44 / Ps = a ^ 44 * (Emax / Ps) by ring]
          _ = 1216 * Emax * a ^ 44 / Ps := by ring
      have hP3 : 8 / ‖Ω‖ * (16 / ‖Ω‖ * ((Cε * a ^ 8 / Ps) * (8 / ‖Ω‖ + 4 / κ) * Efac)) ≤
          1536 * Cε * Emax * a ^ 44 / Ps := by
        have h1 : 8 / ‖Ω‖ + 4 / κ ≤ 12 * a ^ 12 := by
          calc 8 / ‖Ω‖ + 4 / κ = 8 * (1 / ‖Ω‖) + 4 * (1 / κ) := by ring
            _ ≤ 8 * a ^ 12 + 4 * a ^ 6 := by gcongr
            _ ≤ 12 * a ^ 12 := by linarith only [ha6_12]
        calc _ = 128 * (1 / ‖Ω‖ ^ 2) * (Cε * a ^ 8 / Ps) * (8 / ‖Ω‖ + 4 / κ) * Efac := by ring
          _ ≤ 128 * a ^ 24 * (Cε * a ^ 8 / Ps) * (12 * a ^ 12) * Emax := by
              refine mul_le_mul ?_ hEfac_le (by positivity) (by positivity)
              refine mul_le_mul ?_ h1 (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΩ2 (by norm_num)) (by positivity)
          _ = 1536 * Cε * Emax * a ^ 44 / Ps := by ring
      have hP4 : 8 / ‖Ω‖ * (16 / ‖Ω‖ * ((60 / ‖Ω‖ + 8 * (Cε * a ^ 8 / Ps) / ‖Ω‖ + 16 / κ) * tail)) ≤
          (1024 * Cε * Emax + 9728 * Emax) * a ^ 44 / Ps := by
        have h1 : 60 / ‖Ω‖ + 8 * (Cε * a ^ 8 / Ps) / ‖Ω‖ + 16 / κ ≤ (76 + 8 * Cε) * a ^ 12 := by
          calc _ = 60 * (1 / ‖Ω‖) + 8 * (Cε * a ^ 8 / Ps) * (1 / ‖Ω‖) + 16 * (1 / κ) := by ring
            _ ≤ 60 * a ^ 12 + 8 * Cε * a ^ 12 + 16 * a ^ 6 := by
                refine add_le_add (add_le_add (by linarith only [hΩ_inv]) ?_) (by linarith only [hκ_inv])
                exact mul_le_mul (by linarith only [hε_small]) hΩ_inv (by positivity) (by positivity)
            _ ≤ (76 + 8 * Cε) * a ^ 12 := by linarith only [ha6_12]
        calc _ = 128 * (1 / ‖Ω‖ ^ 2) * (60 / ‖Ω‖ + 8 * (Cε * a ^ 8 / Ps) / ‖Ω‖ + 16 / κ) * tail := by ring
          _ ≤ 128 * a ^ 24 * ((76 + 8 * Cε) * a ^ 12) * tail :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul_of_nonneg_left hΩ2 (by norm_num)) h1 (by positivity) (by positivity))
                (Real.exp_pos _).le
          _ = 1024 * (Cε * (a ^ 36 * tail)) + 9728 * (a ^ 36 * tail) := by ring
          _ ≤ 1024 * (Cε * Emax * a ^ 44 / Ps) + 9728 * (Emax * a ^ 44 / Ps) :=
              add_le_add (mul_le_mul_of_nonneg_left ht_cε (by norm_num))
                (mul_le_mul_of_nonneg_left ht_bd44 (by norm_num))
          _ = (1024 * Cε * Emax + 9728 * Emax) * a ^ 44 / Ps := by ring
      have hP5 : 64 * (Cε * a ^ 8 / Ps) / ‖Ω‖ ^ 2 * Efac ≤ 64 * Cε * Emax * a ^ 44 / Ps := by
        calc _ = 64 * (Cε * a ^ 8 / Ps) * (1 / ‖Ω‖ ^ 2) * Efac := by ring
          _ ≤ 64 * (Cε * a ^ 8 / Ps) * a ^ 24 * Emax :=
              mul_le_mul (mul_le_mul_of_nonneg_left hΩ2 (by positivity)) hEfac_le (by positivity) (by positivity)
          _ = 64 * Cε * Emax * a ^ 32 / Ps := by ring
          _ ≤ 64 * Cε * Emax * a ^ 44 / Ps := by gcongr
      have hP6 : 16 / ‖Ω‖ * (8 * (Cε * a ^ 8 / Ps) / ‖Ω‖ ^ 2 * Efac) ≤ 128 * Cε * Emax * a ^ 44 / Ps := by
        calc _ = 128 * (Cε * a ^ 8 / Ps) * (1 / ‖Ω‖ ^ 3) * Efac := by ring
          _ ≤ 128 * (Cε * a ^ 8 / Ps) * a ^ 36 * Emax :=
              mul_le_mul (mul_le_mul_of_nonneg_left hΩ3 (by positivity)) hEfac_le (by positivity) (by positivity)
          _ = 128 * Cε * Emax * a ^ 44 / Ps := by ring
      have hP7 : 16 / ‖Ω‖ * ((120 / ‖Ω‖ ^ 2 + 32 / (‖Ω‖ * κ)) * tail) ≤ 2432 * Emax * a ^ 44 / Ps := by
        have h1 : 120 / ‖Ω‖ ^ 2 + 32 / (‖Ω‖ * κ) ≤ 152 * a ^ 24 := by
          calc _ = 120 * (1 / ‖Ω‖ ^ 2) + 32 * (1 / (‖Ω‖ * κ)) := by ring
            _ ≤ 120 * a ^ 24 + 32 * a ^ 18 := by gcongr
            _ ≤ 152 * a ^ 24 := by linarith only [ha18_24]
        calc _ = 16 * (1 / ‖Ω‖) * (120 / ‖Ω‖ ^ 2 + 32 / (‖Ω‖ * κ)) * tail := by ring
          _ ≤ 16 * a ^ 12 * (152 * a ^ 24) * tail :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (by linarith only [hΩ_inv]) h1 (by positivity) (by positivity))
                (Real.exp_pos _).le
          _ = 2432 * (a ^ 36 * tail) := by ring
          _ ≤ 2432 * (Emax * a ^ 44 / Ps) := mul_le_mul_of_nonneg_left ht_bd44 (by norm_num)
          _ = 2432 * Emax * a ^ 44 / Ps := by ring
      have hsum_eq :
          16 / ‖Ω‖ * (4 * (Cε * a ^ 8 / Ps) / ‖Ω‖ * Efac + (60 / ‖Ω‖ + 16 / κ) * tail) +
            8 / ‖Ω‖ * (16 / ‖Ω‖ * ((Cε * a ^ 8 / Ps) * (8 / ‖Ω‖ + 4 / κ) * Efac +
                (60 / ‖Ω‖ + 8 * (Cε * a ^ 8 / Ps) / ‖Ω‖ + 16 / κ) * tail)) +
            64 * (Cε * a ^ 8 / Ps) / ‖Ω‖ ^ 2 * Efac +
            16 / ‖Ω‖ * (8 * (Cε * a ^ 8 / Ps) / ‖Ω‖ ^ 2 * Efac +
                (120 / ‖Ω‖ ^ 2 + 32 / (‖Ω‖ * κ)) * tail) =
          16 / ‖Ω‖ * (4 * (Cε * a ^ 8 / Ps) / ‖Ω‖ * Efac) +
          16 / ‖Ω‖ * ((60 / ‖Ω‖ + 16 / κ) * tail) +
          8 / ‖Ω‖ * (16 / ‖Ω‖ * ((Cε * a ^ 8 / Ps) * (8 / ‖Ω‖ + 4 / κ) * Efac)) +
          8 / ‖Ω‖ * (16 / ‖Ω‖ * ((60 / ‖Ω‖ + 8 * (Cε * a ^ 8 / Ps) / ‖Ω‖ + 16 / κ) * tail)) +
          64 * (Cε * a ^ 8 / Ps) / ‖Ω‖ ^ 2 * Efac +
          16 / ‖Ω‖ * (8 * (Cε * a ^ 8 / Ps) / ‖Ω‖ ^ 2 * Efac) +
          16 / ‖Ω‖ * ((120 / ‖Ω‖ ^ 2 + 32 / (‖Ω‖ * κ)) * tail) := by
        simp only [mul_add, add_assoc]
      rw [hsum_eq]
      have hnn1 : 0 ≤ Cε * Emax * a ^ 44 / Ps := by positivity
      have hnn2 : 0 ≤ Emax * a ^ 44 / Ps := by positivity
      have hs1 : 64 * Cε * Emax * a ^ 44 / Ps = 64 * (Cε * Emax * a ^ 44 / Ps) := by ring
      have hs2 : 1216 * Emax * a ^ 44 / Ps = 1216 * (Emax * a ^ 44 / Ps) := by ring
      have hs3 : 1536 * Cε * Emax * a ^ 44 / Ps = 1536 * (Cε * Emax * a ^ 44 / Ps) := by ring
      have hs4 : (1024 * Cε * Emax + 9728 * Emax) * a ^ 44 / Ps =
          1024 * (Cε * Emax * a ^ 44 / Ps) + 9728 * (Emax * a ^ 44 / Ps) := by ring
      have hs6 : 128 * Cε * Emax * a ^ 44 / Ps = 128 * (Cε * Emax * a ^ 44 / Ps) := by ring
      have hs7 : 2432 * Emax * a ^ 44 / Ps = 2432 * (Emax * a ^ 44 / Ps) := by ring
      have htot : (12000 * Cε * Emax + 20000 * Emax) * a ^ 44 / Ps =
          12000 * (Cε * Emax * a ^ 44 / Ps) + 20000 * (Emax * a ^ 44 / Ps) := by ring
      linarith only [hP1, hP2, hP3, hP4, hP5, hP6, hP7, hnn1, hnn2, hs1, hs2, hs3, hs4, hs6, hs7, htot]
    have hT1 : ‖wβJ (Mβ g - χM (Min g))‖ ≤
        4 * InnerCount.CwDecay ^ 2 * (12000 * Cε * Emax + 20000 * Emax) * a ^ 44 / Ps * ‖h‖ := by
      have hg_n : ‖g‖ ≤ 2 * InnerCount.CwDecay * ‖h‖ :=
        (wβJ.le_opNorm h).trans (mul_le_mul_of_nonneg_right hwβJ_n (norm_nonneg h))
      have hloc_g' : ‖Mβ g - χM (Min g)‖ ≤ (12000 * Cε * Emax + 20000 * Emax) * a ^ 44 / Ps * ‖g‖ := by
        have h1 : Mβ g = Gβ (g - qβ (Rβ g)) := rfl
        have h2 : Min g = InnerCount.GRes Ω (g - InnerCount.qMult (InnerCount.ROmega ν⁻¹ Ω g)) := rfl
        rw [h1, h2]
        exact hloc_g.trans (mul_le_mul_of_nonneg_right hcoef_le (norm_nonneg g))
      calc ‖wβJ (Mβ g - χM (Min g))‖
          ≤ ‖wβJ‖ * ‖Mβ g - χM (Min g)‖ := wβJ.le_opNorm _
        _ ≤ (2 * InnerCount.CwDecay) * ((12000 * Cε * Emax + 20000 * Emax) * a ^ 44 / Ps *
              (2 * InnerCount.CwDecay * ‖h‖)) :=
            mul_le_mul hwβJ_n (hloc_g'.trans (mul_le_mul_of_nonneg_left hg_n (by positivity)))
              (norm_nonneg _) (by positivity)
        _ = 4 * InnerCount.CwDecay ^ 2 * (12000 * Cε * Emax + 20000 * Emax) * a ^ 44 / Ps * ‖h‖ := by ring
    have ha30_44 : a ^ 30 ≤ a ^ 44 := pow_le_pow_right₀ ha1 (by norm_num)
    have hT2 : ‖(wβJ - wJ) (Min (wβJ h))‖ ≤
        4 * InnerCount.CwDecay ^ 2 * (24 * C) * a ^ 44 / Ps * ‖h‖ := by
      have h1 : ‖(wβJ - wJ) (Min (wβJ h))‖ ≤ ‖wβJ - wJ‖ * ‖Min‖ * ‖wβJ‖ * ‖h‖ := by
        calc _ ≤ ‖wβJ - wJ‖ * ‖Min (wβJ h)‖ := (wβJ - wJ).le_opNorm _
          _ ≤ ‖wβJ - wJ‖ * (‖Min‖ * ‖wβJ h‖) := mul_le_mul_of_nonneg_left (Min.le_opNorm _) (norm_nonneg _)
          _ ≤ ‖wβJ - wJ‖ * (‖Min‖ * (‖wβJ‖ * ‖h‖)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (wβJ.le_opNorm h) (norm_nonneg _)) (norm_nonneg _)
          _ = _ := by ring
      calc ‖(wβJ - wJ) (Min (wβJ h))‖
          ≤ (3 * InnerCount.CwDecay * C * a ^ 6 / Ps) * (4 * a ^ 24) * (2 * InnerCount.CwDecay) * ‖h‖ :=
            h1.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul hdw hMinn (norm_nonneg _) (by positivity)) hwβJ_n (norm_nonneg _) (by positivity))
              (norm_nonneg h))
        _ = 4 * InnerCount.CwDecay ^ 2 * (6 * C) * a ^ 30 / Ps * ‖h‖ := by ring
        _ ≤ 4 * InnerCount.CwDecay ^ 2 * (24 * C) * a ^ 44 / Ps * ‖h‖ := by
            have hnn : 0 ≤ 4 * InnerCount.CwDecay ^ 2 * C / Ps * ‖h‖ := by positivity
            nlinarith only [ha30_44, hnn, pow_nonneg ha.le 30, pow_nonneg ha.le 44,
              show 4 * InnerCount.CwDecay ^ 2 * (6 * C) * a ^ 30 / Ps * ‖h‖ =
                6 * a ^ 30 * (4 * InnerCount.CwDecay ^ 2 * C / Ps * ‖h‖) by ring,
              show 4 * InnerCount.CwDecay ^ 2 * (24 * C) * a ^ 44 / Ps * ‖h‖ =
                24 * a ^ 44 * (4 * InnerCount.CwDecay ^ 2 * C / Ps * ‖h‖) by ring]
    have hT3 : ‖wJ (Min ((wβJ - wJ) h))‖ ≤
        4 * InnerCount.CwDecay ^ 2 * (24 * C) * a ^ 44 / Ps * ‖h‖ := by
      have h1 : ‖wJ (Min ((wβJ - wJ) h))‖ ≤ ‖wJ‖ * ‖Min‖ * ‖wβJ - wJ‖ * ‖h‖ := by
        calc _ ≤ ‖wJ‖ * ‖Min ((wβJ - wJ) h)‖ := wJ.le_opNorm _
          _ ≤ ‖wJ‖ * (‖Min‖ * ‖(wβJ - wJ) h‖) := mul_le_mul_of_nonneg_left (Min.le_opNorm _) (norm_nonneg _)
          _ ≤ ‖wJ‖ * (‖Min‖ * (‖wβJ - wJ‖ * ‖h‖)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((wβJ - wJ).le_opNorm h) (norm_nonneg _)) (norm_nonneg _)
          _ = _ := by ring
      calc ‖wJ (Min ((wβJ - wJ) h))‖
          ≤ (2 * InnerCount.CwDecay) * (4 * a ^ 24) * (3 * InnerCount.CwDecay * C * a ^ 6 / Ps) * ‖h‖ :=
            h1.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul hwJ_n hMinn (norm_nonneg _) (by positivity)) hdw (norm_nonneg _) (by positivity))
              (norm_nonneg h))
        _ = 4 * InnerCount.CwDecay ^ 2 * (6 * C) * a ^ 30 / Ps * ‖h‖ := by ring
        _ ≤ 4 * InnerCount.CwDecay ^ 2 * (24 * C) * a ^ 44 / Ps * ‖h‖ := by
            have hnn : 0 ≤ 4 * InnerCount.CwDecay ^ 2 * C / Ps * ‖h‖ := by positivity
            nlinarith only [ha30_44, hnn, pow_nonneg ha.le 30, pow_nonneg ha.le 44,
              show 4 * InnerCount.CwDecay ^ 2 * (6 * C) * a ^ 30 / Ps * ‖h‖ =
                6 * a ^ 30 * (4 * InnerCount.CwDecay ^ 2 * C / Ps * ‖h‖) by ring,
              show 4 * InnerCount.CwDecay ^ 2 * (24 * C) * a ^ 44 / Ps * ‖h‖ =
                24 * a ^ 44 * (4 * InnerCount.CwDecay ^ 2 * C / Ps * ‖h‖) by ring]
    calc ‖wβJ (Mβ g - χM (Min g)) + (wβJ - wJ) (Min g) + wJ (Min ((wβJ - wJ) h))‖
        ≤ ‖wβJ (Mβ g - χM (Min g))‖ + ‖(wβJ - wJ) (Min g)‖ + ‖wJ (Min ((wβJ - wJ) h))‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ 4 * InnerCount.CwDecay ^ 2 * (12000 * Cε * Emax + 20000 * Emax) * a ^ 44 / Ps * ‖h‖ +
          4 * InnerCount.CwDecay ^ 2 * (24 * C) * a ^ 44 / Ps * ‖h‖ +
          4 * InnerCount.CwDecay ^ 2 * (24 * C) * a ^ 44 / Ps * ‖h‖ :=
          add_le_add (add_le_add hT1 hT2) hT3
      _ = 4 * InnerCount.CwDecay ^ 2 * (12000 * Cε * Emax + 20000 * Emax + 48 * C) * a ^ 44 / Ps * ‖h‖ := by ring
  -- Combine main block + actual tails + model tails
  rw [hŠ_eq, hSin_eq]
  set A : L2R →L[ℂ] L2R := wβ * Mβ * wβ - InnerCount.wMult * Min * InnerCount.wMult
  rw [hsplit_op A]
  have h1 : ‖PJc * A‖ ≤ ‖PJc * (wβ * Mβ * wβ)‖ + ‖PJc * (InnerCount.wMult * Min * InnerCount.wMult)‖ := by
    simp only [A, mul_sub]; exact norm_sub_le _ _
  have h2 : ‖PJ * A * PJc‖ ≤ ‖PJ * (wβ * Mβ * wβ) * PJc‖ +
      ‖PJ * (InnerCount.wMult * Min * InnerCount.wMult) * PJc‖ := by
    simp only [A, mul_sub, sub_mul]; exact norm_sub_le _ _
  have h3 : ‖PJ * A * PJ + PJc * A + PJ * A * PJc‖ ≤ ‖PJ * A * PJ‖ + ‖PJc * A‖ + ‖PJ * A * PJc‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have h4 : 2 / Ps ≤ 4 * a ^ 44 / Ps := by
    have : (1 : ℝ) ≤ a ^ 44 := one_le_pow₀ ha1
    exact div_le_div_of_nonneg_right (by linarith only [this]) hPs0.le
  have h5 : 4 * InnerCount.CwDecay ^ 2 * (12000 * Cε * Emax + 20000 * Emax + 48 * C) * a ^ 44 / Ps +
      4 * a ^ 44 / Ps ≤ CN * a ^ 44 / Ps := by
    rw [← add_div, div_le_div_iff_of_pos_right hPs0]
    simp only [CN]
    have hnn : 0 ≤ InnerCount.CwDecay ^ 2 * a ^ 44 := by positivity
    nlinarith only [hnn]
  have h12 : 1 / Ps + 1 / Ps = 2 / Ps := by ring
  linarith only [h3, h1, h2, hMain, hTail_Š, hTail_Sin, h4, h5, h12]

end InnerFiniteTheorem

/-! ### Section 3: Holomorphy/continuity of `innerSin` and Corollary `innerfinitev4:intermediate` -/

section IntermediateCor

/-- `Ω ↦ innerSin ν Ω` is holomorphic (hence continuous) on `Complex.slitPlane` for every `ν > 0`. -/
theorem differentiableOn_innerSin {ν : ℝ} (hν : 0 < ν) :
    DifferentiableOn ℂ (innerSin ν) slitPlane := by
  have hG : DifferentiableOn ℂ InnerCount.GRes slitPlane := InnerCount.GRes_differentiableOn
  have hR : DifferentiableOn ℂ (InnerCount.ROmega ν⁻¹) slitPlane := fun Ω hΩ => by
    have h1 : DifferentiableAt ℂ InnerCount.RRes (((ν⁻¹ : ℝ) : ℂ) * Ω) :=
      InnerCount.RRes_differentiableOn.differentiableAt
        (isOpen_slitPlane.mem_nhds (InnerCount.mul_mem_slitPlane (inv_pos.mpr hν) hΩ))
    have h2 : DifferentiableAt ℂ (fun z : ℂ => ((ν⁻¹ : ℝ) : ℂ) * z) Ω :=
      (differentiableAt_const _).mul differentiableAt_id
    exact (h1.comp Ω h2).differentiableWithinAt
  have h1 : DifferentiableOn ℂ (fun Ω => (1 : L2R →L[ℂ] L2R) - InnerCount.qMult * InnerCount.ROmega ν⁻¹ Ω)
      slitPlane :=
    (differentiableOn_const _).sub ((differentiableOn_const _).mul hR)
  have h2 : DifferentiableOn ℂ
      (fun Ω => InnerCount.wMult * InnerCount.GRes Ω *
        ((1 : L2R →L[ℂ] L2R) - InnerCount.qMult * InnerCount.ROmega ν⁻¹ Ω) * InnerCount.wMult)
      slitPlane :=
    (((differentiableOn_const _).mul hG).mul h1).mul (differentiableOn_const _)
  exact h2

theorem continuousOn_innerSin {ν : ℝ} (hν : 0 < ν) :
    ContinuousOn (innerSin ν) slitPlane :=
  (differentiableOn_innerSin hν).continuousOn

/-- **Uniform invertibility of `1 - innerSin ν Ω` near `Ω = 0`** (from `InnerCount.innercountv4_analytic`
and `TransRed3.thresholdOp_rank_one_unit`): for every `ν` with `1 / 2 ≤ ν < 1` and
`√(ν⁻¹) - 1 < InnerCount.deltaS`, there exist `δ_ν > 0` and `M_ν > 0` such that for all `Ω ∈ slitPlane`
with `0 < ‖Ω‖ ≤ δ_ν`, `1 - innerSin ν Ω` is a unit with `‖Ring.inverse (1 - innerSin ν Ω)‖ ≤ M_ν`. -/
theorem isUnit_innerSin_near_zero {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hν_delta : Real.sqrt ν⁻¹ - 1 < InnerCount.deltaS) :
    ∃ δ_ν M_ν : ℝ, 0 < δ_ν ∧ 0 < M_ν ∧
      ∀ Ω : ℂ, Ω ∈ slitPlane → 0 < ‖Ω‖ → ‖Ω‖ ≤ δ_ν →
        IsUnit (1 - innerSin ν Ω) ∧ ‖Ring.inverse (1 - innerSin ν Ω)‖ ≤ M_ν := by
  have hν0 : 0 < ν := by linarith
  have hL1 : 1 < ν⁻¹ := one_lt_inv₀ hν0 |>.mpr hν2
  have hL0 : 0 < ν⁻¹ := by linarith
  have hs1 : 1 < Real.sqrt ν⁻¹ := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hL1
  have hs_ball : (Real.sqrt ν⁻¹ : ℂ) ∈ Metric.ball (1 : ℂ) InnerCount.deltaS := by
    rw [Metric.mem_ball, Complex.dist_eq, show (Real.sqrt ν⁻¹ : ℂ) - (1 : ℂ) = ((Real.sqrt ν⁻¹ - 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    exact hν_delta
  obtain ⟨-, -, -, hS_diff, -, hS_agree, hS_zero, -, -, -⟩ := InnerCount.innercountv4_analytic
  set cInf : ℂ := (((Real.sqrt ν⁻¹ - 1) / 2 : ℝ) : ℂ)
  have hcInf_ne : cInf ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  obtain ⟨U0, hU0, hU0n⟩ := thresholdOp_rank_one_unit hcInf_ne
  have hS0 : (U0 : L2R →L[ℂ] L2R) = 1 - InnerCount.S_ext 0 (Real.sqrt ν⁻¹ : ℂ) := by
    rw [hS_zero _ hs_ball, hU0]
    have hc : (((Real.sqrt ν⁻¹ : ℂ) - 1) / 2) = cInf := by simp only [cInf]; push_cast; ring
    rw [hc]; abel
  set M0 : ℝ := max ‖(↑U0⁻¹ : L2R →L[ℂ] L2R)‖ 1
  have hM0_pos : 0 < M0 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  -- Continuity of `k ↦ S_ext k (√(ν⁻¹))` at `k = 0`
  have hcont : ContinuousAt (fun k : ℂ => InnerCount.S_ext k (Real.sqrt ν⁻¹ : ℂ)) 0 := by
    have hda : DifferentiableAt ℂ (fun q : ℂ × ℂ => InnerCount.S_ext q.1 q.2) (0, (Real.sqrt ν⁻¹ : ℂ)) :=
      hS_diff.differentiableAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
        ⟨Metric.mem_ball_self InnerCount.deltaS_pos, hs_ball⟩)
    have hpair : DifferentiableAt ℂ (fun k : ℂ => (k, (Real.sqrt ν⁻¹ : ℂ))) 0 :=
      differentiableAt_id.prodMk (differentiableAt_const _)
    exact (hda.comp 0 hpair).continuousAt
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨r, hr0, hr⟩ := hcont (1 / (4 * M0)) (by positivity)
  set r0 : ℝ := min (r / 2) (InnerCount.deltaS / 2)
  have hr0_pos : 0 < r0 := lt_min (by positivity) (by have := InnerCount.deltaS_pos; positivity)
  refine ⟨r0 ^ 2, 2 * M0, sq_pos_of_pos hr0_pos, by positivity, fun Ω hΩ hΩ0 hΩ_le => ?_⟩
  set k : ℂ := InnerCount.slitSqrt Ω
  have hk_norm : ‖k‖ = Real.sqrt ‖Ω‖ := by
    have hsq : ‖k‖ ^ 2 = ‖Ω‖ := by rw [← norm_pow, InnerCount.slitSqrt_sq hΩ]
    rw [← hsq, Real.sqrt_sq (norm_nonneg k)]
  have hk_le : ‖k‖ ≤ r0 := by
    rw [hk_norm, ← Real.sqrt_sq hr0_pos.le]; exact Real.sqrt_le_sqrt hΩ_le
  have hk_r : dist k 0 < r := by
    rw [dist_zero_right]; exact hk_le.trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hk_ball : k ∈ Metric.ball (0 : ℂ) InnerCount.deltaS := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hk_le.trans_lt ((min_le_right _ _).trans_lt (by have := InnerCount.deltaS_pos; linarith))
  have hk_re : 0 < k.re := InnerCount.slitSqrt_re_pos hΩ
  have hSin_eq : innerSin ν Ω = InnerCount.S_ext k (Real.sqrt ν⁻¹ : ℂ) := by
    rw [innerSin_eq_S_raw_Omega hν0 hΩ, hS_agree k hk_ball hk_re ν⁻¹ hL0 hs_ball,
      InnerCount.S_raw, InnerCount.slitSqrt_sq hΩ]
  have hdiff : ‖InnerCount.S_ext k (Real.sqrt ν⁻¹ : ℂ) - InnerCount.S_ext 0 (Real.sqrt ν⁻¹ : ℂ)‖ < 1 / (4 * M0) := by
    simpa [dist_eq_norm] using hr hk_r
  set E : L2R →L[ℂ] L2R := InnerCount.S_ext k (Real.sqrt ν⁻¹ : ℂ) - InnerCount.S_ext 0 (Real.sqrt ν⁻¹ : ℂ)
  have hsmall : ‖(E - 0) * (↑U0⁻¹ : L2R →L[ℂ] L2R)‖ < 1 / 2 := by
    rw [sub_zero]
    calc ‖E * (↑U0⁻¹ : L2R →L[ℂ] L2R)‖ ≤ ‖E‖ * ‖(↑U0⁻¹ : L2R →L[ℂ] L2R)‖ := norm_mul_le _ _
      _ ≤ (1 / (4 * M0)) * M0 :=
          mul_le_mul hdiff.le (le_max_left _ _) (norm_nonneg _) (by positivity)
      _ = 1 / 4 := by field_simp
      _ < 1 / 2 := by norm_num
  obtain ⟨hu, hinv⟩ := perturbed_inverse_bound (L := E) (L0 := 0) U0 hsmall
  have heq : (U0 : L2R →L[ℂ] L2R) - (E - 0) = 1 - innerSin ν Ω := by
    rw [hS0, sub_zero, hSin_eq]; simp only [E]; abel
  rw [heq] at hu hinv
  refine ⟨hu, hinv.trans ?_⟩
  have h1 : ‖(1 : L2R →L[ℂ] L2R)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h2 : ‖(↑U0⁻¹ : L2R →L[ℂ] L2R)‖ ≤ M0 := le_max_left _ _
  nlinarith only [h1, h2, norm_nonneg (↑U0⁻¹ : L2R →L[ℂ] L2R)]

/-- **Corollary `innerfinitev4:intermediate` (paper lines 8546–8559)** for the constructed family:
for every `ν` with `1/2 ≤ ν < 1` and `√(ν⁻¹) - 1 < InnerCount.deltaS`, every `0 < c_strip ≤ 1/4`
(in particular every `0 < c_strip ≤ 1/32`), and every `A₀ ≥ 2`, there exist `δ_ν > 0`, `C_ν > 0`,
and `β₀` such that for all `β ≥ β₀`, uniformly on `Re z ≥ -c_strip a`, `A₀ a² ≤ ‖z‖ ≤ δ_ν Ps²`,
`1 - Š_z` and `1 - S_z` are invertible with inverse norms `≤ C_ν`, and `z` is in the coupled
resolvent set `nonEig`. -/
theorem innerfinitev4_intermediate_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {ν c_strip A₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hν_delta : Real.sqrt ν⁻¹ - 1 < InnerCount.deltaS)
    (hcs0 : 0 < c_strip) (hcs : c_strip ≤ 1 / 4) (hA₀ : 2 ≤ A₀) :
    ∃ δ_ν C_ν β₀ : ℝ, 0 < δ_ν ∧ 0 < C_ν ∧ ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
        (Γ Φ : ℂ → Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
        (R : ℂ → (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
          (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)))
        (Ps : ℝ) (hPs : 0 < Ps),
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        P.μ ∈ Icc (0 : ℝ) 1 ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ ∧
        IsResolventOn (commonLin ha hν1 hν2.le P.Vm)
          (nonEig (commonLin ha hν1 hν2.le P.Vm)) Φ ∧
        IsResolventOn (coupledLin ha hν1 hν2.le P.Vm P.Bm
            (P.Cm (lt_of_lt_of_le (by norm_num) hν1)) (P.Rm (lt_of_lt_of_le (by norm_num) hν1)))
          (nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm
            (P.Cm (lt_of_lt_of_le (by norm_num) hν1)) (P.Rm (lt_of_lt_of_le (by norm_num) hν1)))) R ∧
        (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
            asmW K K' β ν (mZero K K' β ν) ξm) ∧ Ps = asmP K K' β ν (mZero K K' β ν) ξm) ∧
        ∀ z : ℂ, -(c_strip * (mZero K K' β ν).2.2.2.1) ≤ z.re →
          A₀ * (mZero K K' β ν).2.2.2.1 ^ 2 ≤ ‖z‖ →
          ‖z‖ ≤ δ_ν * Ps ^ 2 →
          z ∈ nonEig (ouGenLin ha) ∧
          z ∈ nonEig (commonLin ha hν1 hν2.le P.Vm) ∧
          z ∈ nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm
            (P.Cm (lt_of_lt_of_le (by norm_num) hν1)) (P.Rm (lt_of_lt_of_le (by norm_num) hν1))) ∧
          IsUnit (1 - conjU (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs).symm
            (schurOp (P.Sr (lt_of_lt_of_le (by norm_num) hν1)) P.ME (Γ z) (Φ z))) ∧
          IsUnit (1 - schurOp (P.Sr (lt_of_lt_of_le (by norm_num) hν1)) P.ME (Γ z) (Φ z)) ∧
          ‖Ring.inverse (1 - conjU (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs).symm
            (schurOp (P.Sr (lt_of_lt_of_le (by norm_num) hν1)) P.ME (Γ z) (Φ z)))‖ ≤ C_ν ∧
          ‖Ring.inverse (1 - schurOp (P.Sr (lt_of_lt_of_le (by norm_num) hν1)) P.ME (Γ z) (Φ z))‖ ≤
            C_ν := by
  have hν0 : 0 < ν := by linarith
  obtain ⟨δ_ν, M_ν, hδ0, hM0, hSin_inv⟩ := isUnit_innerSin_near_zero hν1 hν2 hν_delta
  obtain ⟨β_low, _, _, C_low, -, -, hClow0, hlow⟩ :=
    largeinterv4_lower_family hF hν1 hν2 hA₀ hcs0 hcs
  obtain ⟨β_in, CN, hCN0, hin⟩ := innerfinitev4_theorem_family hF hν1 hν2.le hδ0 hcs0
  obtain ⟨KN, _, hsc'⟩ := family_scale_data hF 2 (by norm_num)
  obtain ⟨_, _, β_d, hdat⟩ := hsc' KN le_rfl
  obtain ⟨L₁, hL₁⟩ := eventually_pow_le_exp_half 44 (by norm_num : (0 : ℝ) < 1)
  set B₁ : ℝ := max (4 * CN * M_ν * 3 ^ 44 + 1) (1000 * (c_strip + 1) * 3 ^ 13 + 1)
  set L₀ : ℝ := max (max L₁ 100) (2 * Real.log (B₁ + 1) + 10)
  set C_ν : ℝ := max C_low (2 * M_ν)
  refine ⟨δ_ν, C_ν, max (max β_low β_in) (max β_d (Real.exp L₀)), hδ0,
    lt_of_lt_of_le hClow0 (le_max_left _ _), fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβ_low, hβ_in⟩, ⟨hβ_d, hβ_e⟩⟩ := hβ
  set a := (mZero K K' β ν).2.2.2.1
  obtain ⟨ha, Pr, Γ, Φ, R, Ps, hPs0, hPE, hPμ, hPμ0, hPF, HΓ, HΦ, HR, ⟨ξm, hξm, hmax, hPs_eq⟩,
    hlow_z⟩ := hlow β hβ_low
  obtain ⟨_, Pr₁, Γ₁, Φ₁, Ps₁, hPs₁0, hPE₁, hPμ₁, _, hPF₁, HΓ₁, HΦ₁, ⟨ξm₁, hξm₁, hmax₁, hPs₁_eq⟩,
    hin_z⟩ := hin β hβ_in
  obtain ⟨ξm₂, hξm₂, hmax₂, -, -, Fa, hPs₂0, hβP₂, ha5, -, ha3, -, -, -, -, -, -⟩ :=
    hdat β hβ_d ν ⟨hν1, hν2.le⟩
  have hPs_eq1 : Ps₁ = Ps := by
    rw [hPs₁_eq, hPs_eq]; unfold asmP; rw [le_antisymm (hmax₁ ξm hξm) (hmax ξm₁ hξm₁)]
  have hPs_eq2 : asmP K K' β ν (mZero K K' β ν) ξm₂ = Ps := by
    rw [hPs_eq]; unfold asmP; rw [le_antisymm (hmax₂ ξm hξm) (hmax ξm₂ hξm₂)]
  rw [hPs_eq2] at hβP₂ ha3
  have hPE_eq : Pr₁.E = Pr.E := by rw [hPE₁, hPE]
  have hPμ_eq : Pr₁.μ = Pr.μ := by rw [hPμ₁, hPμ]
  have hPF_eq : ∀ x, Pr₁.F x = Pr.F x := fun x => by rw [hPF₁ x, hPF x]
  have hlogPs : L₀ ≤ Real.log Ps := by
    have h1 : L₀ ≤ Real.log β := by rw [Real.le_log_iff_exp_le Fa.hβ]; exact hβ_e
    exact h1.trans (Real.log_le_log Fa.hβ hβP₂)
  have hB1_Ps : B₁ * Real.log Ps ^ 44 ≤ Ps := by
    have hB10 : 0 ≤ B₁ := by positivity
    have h1 : B₁ ≤ Real.exp (Real.log Ps / 2) := by
      have h2 : 2 * Real.log (B₁ + 1) + 10 ≤ Real.log Ps := le_trans (le_max_right _ _) hlogPs
      calc B₁ ≤ B₁ + 1 := by linarith
        _ = Real.exp (Real.log (B₁ + 1)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (Real.log Ps / 2) := Real.exp_le_exp.mpr (by linarith only [h2])
    have h2 : Real.log Ps ^ 44 ≤ Real.exp (Real.log Ps / 2) := by
      simpa [one_mul] using hL₁ (Real.log Ps) (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlogPs)
    calc B₁ * Real.log Ps ^ 44
        ≤ Real.exp (Real.log Ps / 2) * Real.exp (Real.log Ps / 2) :=
          mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
      _ = Real.exp (Real.log Ps) := by rw [← Real.exp_add]; congr 1; ring
      _ = Ps := Real.exp_log hPs0
  have herr_small : CN * a ^ 44 / Ps ≤ 1 / (4 * M_ν) := by
    have ha44 : a ^ 44 ≤ 3 ^ 44 * Real.log Ps ^ 44 := by
      calc a ^ 44 ≤ (3 * Real.log Ps) ^ 44 := pow_le_pow_left₀ ha.le ha3 44
        _ = 3 ^ 44 * Real.log Ps ^ 44 := by ring
    have h1 : 4 * CN * M_ν * 3 ^ 44 ≤ B₁ := le_trans (by linarith) (le_max_left _ _)
    rw [div_le_div_iff₀ hPs0 (by positivity)]
    calc CN * a ^ 44 * (4 * M_ν) = (4 * CN * M_ν) * a ^ 44 := by ring
      _ ≤ (4 * CN * M_ν * 3 ^ 44) * Real.log Ps ^ 44 := by
          have : 0 ≤ 4 * CN * M_ν := by positivity
          nlinarith only [ha44, this]
      _ ≤ B₁ * Real.log Ps ^ 44 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ 1 * Ps := by linarith only [hB1_Ps]
  refine ⟨ha, Pr, Γ, Φ, R, Ps, hPs0, hPE, hPμ, hPμ0, hPF, HΓ, HΦ, HR, ⟨ξm, hξm, hmax, hPs_eq⟩,
    fun z hzre hzlo hzhi => ?_⟩
  rcases le_or_gt ‖z‖ (Ps ^ 2 / a ^ 12) with hlo | hhi
  · -- Lower half `A₀ a² ≤ ‖z‖ ≤ Ps² / a¹²`: `largeinterv4_lower_family`
    obtain ⟨hzΓ, hzΦ, hzL, -, huŠ, huS, hinvŠ, hinvS⟩ := hlow_z z hzre hzlo hlo
    exact ⟨hzΓ, hzΦ, hzL, huŠ, huS, hinvŠ.trans (le_max_left _ _), hinvS.trans (le_max_left _ _)⟩
  · -- Upper half `Ps² / a¹² < ‖z‖ ≤ δ_ν Ps²`: `innerfinitev4_theorem_family` + `isUnit_innerSin_near_zero`
    have hzlo' : a ^ (-(12 : ℤ)) ≤ ‖z‖ / Ps₁ ^ 2 := by
      rw [hPs_eq1, show a ^ (-(12 : ℤ)) = 1 / a ^ 12 by rw [zpow_neg, one_div]; norm_cast,
        div_le_div_iff₀ (by positivity) (sq_pos_of_pos hPs0)]
      rw [div_lt_iff₀ (by positivity)] at hhi; linarith only [hhi]
    have hzhi' : ‖z‖ / Ps₁ ^ 2 ≤ δ_ν := by
      rw [hPs_eq1, div_le_iff₀ (sq_pos_of_pos hPs0)]; exact hzhi
    obtain ⟨hzΓ₁, hzΦ₁, hdiff₁⟩ := hin_z z hzre hzlo' hzhi'
    obtain ⟨hzΦ, hSeq⟩ := schurOp_eq_of_profile ha hν1 hν2.le hPE_eq hPμ_eq hPF_eq
      HΓ₁ HΓ HΦ₁ HΦ hzΓ₁ hzΦ₁
    have hUeq : gaugeU (a := a) (c₀ := innerC0) hPs₁0 = gaugeU (a := a) (c₀ := innerC0) hPs0 := by
      subst hPs_eq1; rfl
    rw [hUeq, hSeq, hPs_eq1] at hdiff₁
    set Ω : ℂ := z / ((Ps ^ 2 : ℝ) : ℂ)
    have hΩ_norm : ‖Ω‖ = ‖z‖ / Ps ^ 2 := by
      simp only [Ω, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hPs0)]
    have hzpos : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hzlo
    have hΩ0 : 0 < ‖Ω‖ := by rw [hΩ_norm]; positivity
    have hΩ_le : ‖Ω‖ ≤ δ_ν := by rw [hΩ_norm, div_le_iff₀ (sq_pos_of_pos hPs0)]; exact hzhi
    have hΩre : -(1 / 16 : ℝ) * ‖Ω‖ ≤ Ω.re := by
      have ha13_Ps : 1000 * (c_strip + 1) * a ^ 13 ≤ Ps := by
        have ha13 : a ^ 13 ≤ 3 ^ 13 * Real.log Ps ^ 13 := by
          calc a ^ 13 ≤ (3 * Real.log Ps) ^ 13 := pow_le_pow_left₀ ha.le ha3 13
            _ = 3 ^ 13 * Real.log Ps ^ 13 := by ring
        have h1 : 1000 * (c_strip + 1) * 3 ^ 13 ≤ B₁ := le_trans (by linarith) (le_max_right _ _)
        have h100 : 100 ≤ L₀ := le_trans (le_max_right L₁ 100) (le_max_left _ _)
        have hlp0 : 0 ≤ Real.log Ps := by linarith only [hlogPs, h100]
        have hlp13 : Real.log Ps ^ 13 ≤ Real.log Ps ^ 44 :=
          pow_le_pow_right₀ (by linarith only [hlogPs, h100]) (by norm_num)
        have hB10 : 0 ≤ B₁ := by linarith only [h1, show (0 : ℝ) ≤ 1000 * (c_strip + 1) * 3 ^ 13 by positivity]
        calc 1000 * (c_strip + 1) * a ^ 13
            ≤ (1000 * (c_strip + 1) * 3 ^ 13) * Real.log Ps ^ 13 := by nlinarith only [ha13, hcs0]
          _ ≤ B₁ * Real.log Ps ^ 44 := mul_le_mul h1 hlp13 (pow_nonneg hlp0 13) hB10
          _ ≤ Ps := hB1_Ps
      have hPs1 : 1 ≤ Ps := by
        have : (1 : ℝ) ≤ a ^ 13 := one_le_pow₀ (by linarith only [ha5])
        nlinarith only [ha13_Ps, this, hcs0]
      have hre_z : -(1 / 16 : ℝ) * ‖z‖ ≤ z.re := by
        have h1 : c_strip * a ≤ (1 / 16 : ℝ) * (Ps ^ 2 / a ^ 12) := by
          rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
          have hPs_sq : Ps ≤ Ps ^ 2 := by nlinarith only [hPs1]
          have h2 : 16 * c_strip * a ^ 13 ≤ Ps := by nlinarith only [ha13_Ps, hcs0, pow_nonneg ha.le 13]
          calc c_strip * a * a ^ 12 = c_strip * a ^ 13 := by ring
            _ ≤ (1 / 16 : ℝ) * Ps := by linarith only [h2]
            _ ≤ (1 / 16 : ℝ) * Ps ^ 2 := by linarith only [hPs_sq]
        linarith only [hzre, h1, hhi]
      have he : Ω.re = z.re / Ps ^ 2 := by
        simp only [Ω, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero]
      rw [he, hΩ_norm, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hre_z (sq_nonneg Ps)
    have hΩmem : Ω ∈ slitPlane := (slitSqrt_sector_bounds hΩ0 hΩre).1
    obtain ⟨hu0, hinv0⟩ := hSin_inv Ω hΩmem hΩ0 hΩ_le
    obtain ⟨U0, hU0⟩ := hu0
    set Š := conjU (gaugeU (a := a) (c₀ := innerC0) hPs0).symm (schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z))
    set E : L2R →L[ℂ] L2R := Š - innerSin ν Ω
    have hU0_inv : ‖(↑U0⁻¹ : L2R →L[ℂ] L2R)‖ ≤ M_ν := by
      have : Ring.inverse (1 - innerSin ν Ω) = (↑U0⁻¹ : L2R →L[ℂ] L2R) := by
        rw [← hU0, Ring.inverse_unit]
      rwa [← this]
    have hsmall : ‖(E - 0) * (↑U0⁻¹ : L2R →L[ℂ] L2R)‖ < 1 / 2 := by
      rw [sub_zero]
      calc ‖E * (↑U0⁻¹ : L2R →L[ℂ] L2R)‖ ≤ ‖E‖ * ‖(↑U0⁻¹ : L2R →L[ℂ] L2R)‖ := norm_mul_le _ _
        _ ≤ (1 / (4 * M_ν)) * M_ν :=
            mul_le_mul (hdiff₁.trans herr_small) hU0_inv (norm_nonneg _) (by positivity)
        _ = 1 / 4 := by field_simp
        _ < 1 / 2 := by norm_num
    obtain ⟨huŠ, hinvŠ⟩ := perturbed_inverse_bound (L := E) (L0 := 0) U0 hsmall
    have hrw : (U0 : L2R →L[ℂ] L2R) - (E - 0) = 1 - Š := by rw [hU0, sub_zero]; simp only [E]; abel
    rw [hrw] at huŠ hinvŠ
    have hinvŠ_le : ‖Ring.inverse (1 - Š)‖ ≤ 2 * M_ν := by
      refine hinvŠ.trans ?_
      have h1 : ‖(1 : L2R →L[ℂ] L2R)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      nlinarith only [h1, hU0_inv, norm_nonneg (↑U0⁻¹ : L2R →L[ℂ] L2R)]
    set U := gaugeU (a := a) (c₀ := innerC0) hPs0
    obtain ⟨huS', hinvS'⟩ := conjU_isUnit U huŠ
    have hS_eq : conjU U (1 - Š) = 1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z) := by
      simp only [Š, U, conjU_sub, conjU_one, conjU_symm_conjU]
    rw [hS_eq] at huS' hinvS'
    have hinvS_le : ‖Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z))‖ ≤ 2 * M_ν := by
      rw [hinvS']; exact (norm_conjU_le U _).trans hinvŠ_le
    have hzL := sector_coupled_nonEig Pr ha hν1 hν2.le HΓ HΦ hzΓ₁ hzΦ huS'
    exact ⟨hzΓ₁, hzΦ, hzL, huŠ, huS', hinvŠ_le.trans (le_max_right _ _),
      hinvS_le.trans (le_max_right _ _)⟩

end IntermediateCor

/-! ### Section 4: Corollary `innerfinitev4:contours` (compact transfer & exterior bound) -/

section ContoursCor

/-- Universal exterior threshold `C_ext > 0` for `innerfinitev4:contours`. -/
noncomputable def C_ext : ℝ := 512 * InnerCount.CwDecay ^ 2 + 16

lemma C_ext_pos : 0 < C_ext := by unfold C_ext; positivity

/-- **Corollary `innerfinitev4:contours`, Part 1 (compact inner contour inverse transfer,
paper lines 8578–8585)**: on every fixed compact set `K ⊆ Complex.slitPlane` (in particular
every compact subset of `{Ω ≠ 0 : |arg Ω| < 3π/4}`) on which `1 - innerSin ν Ω` is invertible,
there exist `M_K > 0` and `β₀` such that for all `β ≥ β₀` and all `Ω ∈ K` lying inside the
admissible strip `Re(Ps² Ω) ≥ -c_strip a`, both `1 - Š_{Ps² Ω}` and `1 - S_{Ps² Ω}` are
invertible with inverse norms `≤ M_K`. -/
theorem innerfinitev4_contours_compact_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {ν c_strip : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hcs0 : 0 < c_strip)
    {Kc : Set ℂ} (hKc : IsCompact Kc) (hKc_slit : Kc ⊆ slitPlane)
    (hKc_unit : ∀ Ω ∈ Kc, IsUnit (1 - innerSin ν Ω)) :
    ∃ M_K β₀ : ℝ, 0 < M_K ∧ ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
        (Γ Φ : ℂ → Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
        (R : ℂ → (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
          (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)))
        (Ps : ℝ) (hPs : 0 < Ps),
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        P.μ ∈ Icc (0 : ℝ) 1 ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ ∧
        IsResolventOn (commonLin ha hν1 hν2 P.Vm)
          (nonEig (commonLin ha hν1 hν2 P.Vm)) Φ ∧
        IsResolventOn (coupledLin ha hν1 hν2 P.Vm P.Bm
            (P.Cm (lt_of_lt_of_le (by norm_num) hν1)) (P.Rm (lt_of_lt_of_le (by norm_num) hν1)))
          (nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm
            (P.Cm (lt_of_lt_of_le (by norm_num) hν1)) (P.Rm (lt_of_lt_of_le (by norm_num) hν1)))) R ∧
        (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
            asmW K K' β ν (mZero K K' β ν) ξm) ∧ Ps = asmP K K' β ν (mZero K K' β ν) ξm) ∧
        ∀ Ω ∈ Kc, -(c_strip * (mZero K K' β ν).2.2.2.1) ≤ (((Ps ^ 2 : ℝ) : ℂ) * Ω).re →
          let z := ((Ps ^ 2 : ℝ) : ℂ) * Ω
          z ∈ nonEig (ouGenLin ha) ∧
          z ∈ nonEig (commonLin ha hν1 hν2 P.Vm) ∧
          z ∈ nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm
            (P.Cm (lt_of_lt_of_le (by norm_num) hν1)) (P.Rm (lt_of_lt_of_le (by norm_num) hν1))) ∧
          IsUnit (1 - conjU (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs).symm
            (schurOp (P.Sr (lt_of_lt_of_le (by norm_num) hν1)) P.ME (Γ z) (Φ z))) ∧
          IsUnit (1 - schurOp (P.Sr (lt_of_lt_of_le (by norm_num) hν1)) P.ME (Γ z) (Φ z)) ∧
          ‖Ring.inverse (1 - conjU (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs).symm
            (schurOp (P.Sr (lt_of_lt_of_le (by norm_num) hν1)) P.ME (Γ z) (Φ z)))‖ ≤ M_K ∧
          ‖Ring.inverse (1 - schurOp (P.Sr (lt_of_lt_of_le (by norm_num) hν1)) P.ME (Γ z) (Φ z))‖ ≤
            M_K := by
  have hν0 : 0 < ν := by linarith
  -- Continuity of `Ω ↦ Ring.inverse (1 - innerSin ν Ω)` on compact `Kc`
  have hcont_A : ContinuousOn (fun Ω => (1 : L2R →L[ℂ] L2R) - innerSin ν Ω) Kc :=
    continuousOn_const.sub ((continuousOn_innerSin hν0).mono hKc_slit)
  have hcont_inv : ContinuousOn (fun Ω => ‖Ring.inverse (1 - innerSin ν Ω)‖) Kc := by
    refine ContinuousOn.norm (fun Ω hΩ => ?_)
    have h1 := hcont_A Ω hΩ
    obtain ⟨U0, hU0⟩ := hKc_unit Ω hΩ
    have hinv_cont : ContinuousAt Ring.inverse (1 - innerSin ν Ω) := by
      -- Continuity of `Ring.inverse` at a unit in a Banach algebra
      rw [Metric.continuousAt_iff]
      intro ε hε
      set M : ℝ := max ‖(↑U0⁻¹ : L2R →L[ℂ] L2R)‖ 1
      have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      refine ⟨min (1 / (2 * M)) (ε / (2 * M ^ 2)), lt_min (by positivity) (by positivity), fun T hT => ?_⟩
      rw [dist_eq_norm] at hT ⊢
      set E : L2R →L[ℂ] L2R := (U0 : L2R →L[ℂ] L2R) - T
      have hEn : ‖E‖ < min (1 / (2 * M)) (ε / (2 * M ^ 2)) := by
        simpa only [E, hU0, norm_sub_rev] using hT
      have hsmall : ‖(E - 0) * (↑U0⁻¹ : L2R →L[ℂ] L2R)‖ < 1 / 2 := by
        rw [sub_zero]
        calc ‖E * (↑U0⁻¹ : L2R →L[ℂ] L2R)‖ ≤ ‖E‖ * ‖(↑U0⁻¹ : L2R →L[ℂ] L2R)‖ := norm_mul_le _ _
          _ < (1 / (2 * M)) * M := by
              have h1' : ‖E‖ < 1 / (2 * M) := lt_of_lt_of_le hEn (min_le_left _ _)
              have h2' : ‖(↑U0⁻¹ : L2R →L[ℂ] L2R)‖ ≤ M := le_max_left _ _
              rcases eq_or_lt_of_le (norm_nonneg (↑U0⁻¹ : L2R →L[ℂ] L2R)) with h0 | hpos
              · rw [← h0, mul_zero]; positivity
              · exact (mul_lt_mul_of_pos_right h1' hpos).trans_le
                  (mul_le_mul_of_nonneg_left h2' (by positivity))
          _ = 1 / 2 := by field_simp
      obtain ⟨huT, hinvT⟩ := perturbed_inverse_bound (L := E) (L0 := 0) U0 hsmall
      have hTeq : (U0 : L2R →L[ℂ] L2R) - (E - 0) = T := by simp only [E, sub_zero, sub_sub_cancel]
      rw [hTeq] at huT hinvT
      have hinvT_le : ‖Ring.inverse T‖ ≤ 2 * M := by
        refine hinvT.trans ?_
        have h1' : ‖(1 : L2R →L[ℂ] L2R)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
        have h2' : ‖(↑U0⁻¹ : L2R →L[ℂ] L2R)‖ ≤ M := le_max_left _ _
        nlinarith only [h1', h2', norm_nonneg (↑U0⁻¹ : L2R →L[ℂ] L2R)]
      have hres_id : Ring.inverse T - Ring.inverse (1 - innerSin ν Ω) =
          Ring.inverse T * ((1 - innerSin ν Ω) - T) * Ring.inverse (1 - innerSin ν Ω) := by
        obtain ⟨UT, hUT⟩ := huT
        rw [← hUT, ← hU0, Ring.inverse_unit, Ring.inverse_unit]
        have : (↑UT⁻¹ : L2R →L[ℂ] L2R) * ((↑U0 : L2R →L[ℂ] L2R) - (↑UT : L2R →L[ℂ] L2R)) * (↑U0⁻¹ : L2R →L[ℂ] L2R) =
            (↑UT⁻¹ : L2R →L[ℂ] L2R) * ((↑U0 : L2R →L[ℂ] L2R) * (↑U0⁻¹ : L2R →L[ℂ] L2R)) -
              ((↑UT⁻¹ : L2R →L[ℂ] L2R) * (↑UT : L2R →L[ℂ] L2R)) * (↑U0⁻¹ : L2R →L[ℂ] L2R) := by
          rw [mul_sub, sub_mul, mul_assoc, mul_assoc]
        rw [this, Units.mul_inv, Units.inv_mul, mul_one, one_mul]
      rw [hres_id]
      have hU0_eq : Ring.inverse (1 - innerSin ν Ω) = (↑U0⁻¹ : L2R →L[ℂ] L2R) := by
        rw [← hU0, Ring.inverse_unit]
      have h2' : ‖Ring.inverse (1 - innerSin ν Ω)‖ ≤ M := by rw [hU0_eq]; exact le_max_left _ _
      have hE_eps : ‖(1 - innerSin ν Ω) - T‖ < ε / (2 * M ^ 2) := by
        rw [← hU0]; exact lt_of_lt_of_le hEn (min_le_right _ _)
      calc ‖Ring.inverse T * ((1 - innerSin ν Ω) - T) * Ring.inverse (1 - innerSin ν Ω)‖
          ≤ ‖Ring.inverse T‖ * ‖(1 - innerSin ν Ω) - T‖ * ‖Ring.inverse (1 - innerSin ν Ω)‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ (2 * M) * ‖(1 - innerSin ν Ω) - T‖ * M :=
            mul_le_mul (mul_le_mul_of_nonneg_right hinvT_le (norm_nonneg _)) h2' (norm_nonneg _) (by positivity)
        _ < (2 * M) * (ε / (2 * M ^ 2)) * M := by
            have hM2 : 0 < 2 * M * M := by positivity
            nlinarith only [hE_eps, hM2,
              show (2 * M) * ‖(1 - innerSin ν Ω) - T‖ * M = (2 * M * M) * ‖(1 - innerSin ν Ω) - T‖ by ring,
              show (2 * M) * (ε / (2 * M ^ 2)) * M = (2 * M * M) * (ε / (2 * M ^ 2)) by ring]
        _ = ε := by field_simp
    exact hinv_cont.comp_continuousWithinAt (f := fun Ω => (1 : L2R →L[ℂ] L2R) - innerSin ν Ω) h1
  -- Compactness bounds `r_min ≤ ‖Ω‖ ≤ Cstar` and `‖(1 - innerSin ν Ω)⁻¹‖ ≤ M0` on `Kc`
  have hbounds : ∃ r_min Cstar M0 : ℝ, 0 < r_min ∧ 0 < Cstar ∧ 1 ≤ M0 ∧
      ∀ Ω ∈ Kc, r_min ≤ ‖Ω‖ ∧ ‖Ω‖ ≤ Cstar ∧ ‖Ring.inverse (1 - innerSin ν Ω)‖ ≤ M0 := by
    rcases Kc.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, 1, 1, one_pos, one_pos, le_rfl, fun _ h => False.elim h⟩
    · obtain ⟨Ω₁, hΩ₁, hmin⟩ := hKc.exists_isMinOn hne continuous_norm.continuousOn
      obtain ⟨Ω₂, hΩ₂, hmax⟩ := hKc.exists_isMaxOn hne continuous_norm.continuousOn
      obtain ⟨Ω₃, hΩ₃, hmaxI⟩ := hKc.exists_isMaxOn hne hcont_inv
      have hr : 0 < ‖Ω₁‖ := norm_pos_iff.mpr (InnerCount.slitPlane_ne_zero (hKc_slit hΩ₁))
      exact ⟨‖Ω₁‖, max ‖Ω₂‖ 1, max ‖Ring.inverse (1 - innerSin ν Ω₃)‖ 1, hr,
        lt_of_lt_of_le one_pos (le_max_right _ _), le_max_right _ _, fun Ω hΩ =>
          ⟨hmin hΩ, (hmax hΩ).trans (le_max_left _ _), (hmaxI hΩ).trans (le_max_left _ _)⟩⟩
  obtain ⟨r_min, Cstar, M0, hr0, hCstar0, hM01, hKbd⟩ := hbounds
  have hM0_pos : 0 < M0 := lt_of_lt_of_le one_pos hM01
  obtain ⟨β_in, CN, hCN0, hin⟩ := innerfinitev4_theorem_family hF hν1 hν2 hCstar0 hcs0
  obtain ⟨KN, _, hsc⟩ := family_scale_data hF 2 (by norm_num)
  obtain ⟨_, _, β_d, hdat⟩ := hsc KN le_rfl
  obtain ⟨L₁, hL₁⟩ := eventually_pow_le_exp_half 44 (by norm_num : (0 : ℝ) < 1)
  set B₁ : ℝ := 4 * CN * M0 * 3 ^ 44 + 1
  set L₀ : ℝ := max (max L₁ 100) (max (2 * Real.log (B₁ + 1) + 10) (1 / r_min + 1))
  refine ⟨2 * M0, max (max β_in β_d) (Real.exp L₀), by positivity, fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβ_in, hβ_d⟩, hβ_e⟩ := hβ
  set a := (mZero K K' β ν).2.2.2.1
  obtain ⟨ha, Pr, Γ, Φ, Ps, hPs0, hPE, hPμ, hPμ0, hPF, HΓ, HΦ, ⟨ξm, hξm, hmax, hPs_eq⟩,
    hin_z⟩ := hin β hβ_in
  obtain ⟨ξm₂, hξm₂, hmax₂, -, -, Fa, _, hβP₂, ha5, hla, ha3, -, -, -, -, -, -⟩ :=
    hdat β hβ_d ν ⟨hν1, hν2⟩
  have hPs_eq2 : asmP K K' β ν (mZero K K' β ν) ξm₂ = Ps := by
    rw [hPs_eq]; unfold asmP; rw [le_antisymm (hmax₂ ξm hξm) (hmax ξm₂ hξm₂)]
  rw [hPs_eq2] at hβP₂ ha3
  obtain ⟨R, HR, -, -, -⟩ := coupled_resolvent ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
  have hlogβ : L₀ ≤ Real.log β := by rw [Real.le_log_iff_exp_le Fa.hβ]; exact hβ_e
  have hlogPs : L₀ ≤ Real.log Ps := hlogβ.trans (Real.log_le_log Fa.hβ hβP₂)
  have ha_ge_inv : 1 / r_min ≤ a := by
    have h1 : 1 / r_min ≤ L₀ := le_trans (by linarith) (le_trans (le_max_right _ _) (le_max_right _ _))
    linarith only [h1, hlogβ, hla]
  have ha12_rmin : a ^ (-(12 : ℤ)) ≤ r_min := by
    rw [show a ^ (-(12 : ℤ)) = 1 / a ^ 12 by rw [zpow_neg, one_div]; norm_cast,
      div_le_iff₀ (by positivity)]
    have ha1 : 1 ≤ a := by linarith only [ha5]
    have ha12 : a ≤ a ^ 12 := by
      calc a = a ^ 1 := (pow_one a).symm
        _ ≤ a ^ 12 := pow_le_pow_right₀ ha1 (by norm_num)
    rw [div_le_iff₀ hr0] at ha_ge_inv
    nlinarith only [ha_ge_inv, ha12, hr0]
  have herr_small : CN * a ^ 44 / Ps ≤ 1 / (4 * M0) := by
    have hB1_Ps : B₁ * Real.log Ps ^ 44 ≤ Ps := by
      have h1 : B₁ ≤ Real.exp (Real.log Ps / 2) := by
        have h2 : 2 * Real.log (B₁ + 1) + 10 ≤ Real.log Ps :=
          le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlogPs
        calc B₁ ≤ B₁ + 1 := by linarith
          _ = Real.exp (Real.log (B₁ + 1)) := (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp (Real.log Ps / 2) := Real.exp_le_exp.mpr (by linarith only [h2])
      have h2 : Real.log Ps ^ 44 ≤ Real.exp (Real.log Ps / 2) := by
        simpa [one_mul] using hL₁ (Real.log Ps) (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlogPs)
      calc B₁ * Real.log Ps ^ 44
          ≤ Real.exp (Real.log Ps / 2) * Real.exp (Real.log Ps / 2) :=
            mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
        _ = Real.exp (Real.log Ps) := by rw [← Real.exp_add]; congr 1; ring
        _ = Ps := Real.exp_log hPs0
    have ha44 : a ^ 44 ≤ 3 ^ 44 * Real.log Ps ^ 44 := by
      calc a ^ 44 ≤ (3 * Real.log Ps) ^ 44 := pow_le_pow_left₀ ha.le ha3 44
        _ = 3 ^ 44 * Real.log Ps ^ 44 := by ring
    rw [div_le_div_iff₀ hPs0 (by positivity)]
    calc CN * a ^ 44 * (4 * M0) = (4 * CN * M0) * a ^ 44 := by ring
      _ ≤ (4 * CN * M0) * (3 ^ 44 * Real.log Ps ^ 44) :=
          mul_le_mul_of_nonneg_left ha44 (by positivity)
      _ = (4 * CN * M0 * 3 ^ 44) * Real.log Ps ^ 44 := by ring
      _ ≤ B₁ * Real.log Ps ^ 44 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 1 * Ps := by linarith only [hB1_Ps]
  refine ⟨ha, Pr, Γ, Φ, R, Ps, hPs0, hPE, hPμ, hPμ0, hPF, HΓ, HΦ, HR, ⟨ξm, hξm, hmax, hPs_eq⟩,
    fun Ω hΩ hzre => ?_⟩
  set z : ℂ := ((Ps ^ 2 : ℝ) : ℂ) * Ω
  have hz_div : z / ((Ps ^ 2 : ℝ) : ℂ) = Ω := by
    simp only [z]; exact mul_div_cancel_left₀ Ω (Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hPs0).ne')
  have hznorm : ‖z‖ / Ps ^ 2 = ‖Ω‖ := by
    simp only [z, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hPs0)]
    field_simp
  obtain ⟨hΩ_lo, hΩ_hi, hΩ_inv⟩ := hKbd Ω hΩ
  obtain ⟨hzΓ, hzΦ, hdiff⟩ := hin_z z hzre (by rw [hznorm]; exact ha12_rmin.trans hΩ_lo) (by rw [hznorm]; exact hΩ_hi)
  rw [hz_div] at hdiff
  obtain ⟨U0, hU0⟩ := hKc_unit Ω hΩ
  set Š := conjU (gaugeU (a := a) (c₀ := innerC0) hPs0).symm (schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z))
  set E : L2R →L[ℂ] L2R := Š - innerSin ν Ω
  have hU0_inv : ‖(↑U0⁻¹ : L2R →L[ℂ] L2R)‖ ≤ M0 := by
    have : Ring.inverse (1 - innerSin ν Ω) = (↑U0⁻¹ : L2R →L[ℂ] L2R) := by
      rw [← hU0, Ring.inverse_unit]
    rwa [← this]
  have hsmall : ‖(E - 0) * (↑U0⁻¹ : L2R →L[ℂ] L2R)‖ < 1 / 2 := by
    rw [sub_zero]
    calc ‖E * (↑U0⁻¹ : L2R →L[ℂ] L2R)‖ ≤ ‖E‖ * ‖(↑U0⁻¹ : L2R →L[ℂ] L2R)‖ := norm_mul_le _ _
      _ ≤ (1 / (4 * M0)) * M0 :=
          mul_le_mul (hdiff.trans herr_small) hU0_inv (norm_nonneg _) (by positivity)
      _ = 1 / 4 := by field_simp
      _ < 1 / 2 := by norm_num
  obtain ⟨huŠ, hinvŠ⟩ := perturbed_inverse_bound (L := E) (L0 := 0) U0 hsmall
  have hrw : (U0 : L2R →L[ℂ] L2R) - (E - 0) = 1 - Š := by rw [hU0, sub_zero]; simp only [E]; abel
  rw [hrw] at huŠ hinvŠ
  have hinvŠ_le : ‖Ring.inverse (1 - Š)‖ ≤ 2 * M0 := by
    refine hinvŠ.trans ?_
    have h1 : ‖(1 : L2R →L[ℂ] L2R)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    nlinarith only [h1, hU0_inv, norm_nonneg (↑U0⁻¹ : L2R →L[ℂ] L2R)]
  set U := gaugeU (a := a) (c₀ := innerC0) hPs0
  obtain ⟨huS', hinvS'⟩ := conjU_isUnit U huŠ
  have hS_eq : conjU U (1 - Š) = 1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z) := by
    simp only [Š, U, conjU_sub, conjU_one, conjU_symm_conjU]
  rw [hS_eq] at huS' hinvS'
  have hinvS_le : ‖Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z))‖ ≤ 2 * M0 := by
    rw [hinvS']; exact (norm_conjU_le U _).trans hinvŠ_le
  have hzL := sector_coupled_nonEig Pr ha hν1 hν2 HΓ HΦ hzΓ hzΦ huS'
  exact ⟨hzΓ, hzΦ, hzL, huŠ, huS', hinvŠ_le, hinvS_le⟩

set_option maxHeartbeats 1200000 in
/-- **Corollary `innerfinitev4:contours`, Part 2 (universal exterior bound, paper lines 8586–8607)**:
with the universal constant `C_ext = 512 * CwDecay ^ 2 + 16 > 0`, for every `ν ∈ [1/2, 1]` and
every `c_strip > 0`, there exists `β₀` such that for all `β ≥ β₀` and all `z : ℂ` with
`Re z ≥ -c_strip a` and `‖z‖ ≥ C_ext * Ps²`, both `1 - Š_z` and `1 - S_z` are invertible with
`‖Š_z‖ ≤ 1/4`, `‖S_z‖ ≤ 1/4`, `‖(1 - Š_z)⁻¹‖ ≤ 2`, `‖(1 - S_z)⁻¹‖ ≤ 2`, and `z` is in the
coupled resolvent set `nonEig`. -/
theorem innerfinitev4_contours_exterior_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {ν c_strip : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hcs0 : 0 < c_strip) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
        (Γ Φ : ℂ → Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
        (R : ℂ → (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
          (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)))
        (Ps : ℝ) (hPs : 0 < Ps),
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        P.μ ∈ Icc (0 : ℝ) 1 ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ ∧
        IsResolventOn (commonLin ha hν1 hν2 P.Vm)
          (nonEig (commonLin ha hν1 hν2 P.Vm)) Φ ∧
        IsResolventOn (coupledLin ha hν1 hν2 P.Vm P.Bm
            (P.Cm (lt_of_lt_of_le (by norm_num) hν1)) (P.Rm (lt_of_lt_of_le (by norm_num) hν1)))
          (nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm
            (P.Cm (lt_of_lt_of_le (by norm_num) hν1)) (P.Rm (lt_of_lt_of_le (by norm_num) hν1)))) R ∧
        (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
            asmW K K' β ν (mZero K K' β ν) ξm) ∧ Ps = asmP K K' β ν (mZero K K' β ν) ξm) ∧
        ∀ z : ℂ, -(c_strip * (mZero K K' β ν).2.2.2.1) ≤ z.re →
          C_ext * Ps ^ 2 ≤ ‖z‖ →
          z ∈ nonEig (ouGenLin ha) ∧
          z ∈ nonEig (commonLin ha hν1 hν2 P.Vm) ∧
          z ∈ nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm
            (P.Cm (lt_of_lt_of_le (by norm_num) hν1)) (P.Rm (lt_of_lt_of_le (by norm_num) hν1))) ∧
          ‖conjU (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs).symm
            (schurOp (P.Sr (lt_of_lt_of_le (by norm_num) hν1)) P.ME (Γ z) (Φ z))‖ ≤ 1 / 4 ∧
          ‖schurOp (P.Sr (lt_of_lt_of_le (by norm_num) hν1)) P.ME (Γ z) (Φ z)‖ ≤ 1 / 4 ∧
          IsUnit (1 - conjU (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs).symm
            (schurOp (P.Sr (lt_of_lt_of_le (by norm_num) hν1)) P.ME (Γ z) (Φ z))) ∧
          IsUnit (1 - schurOp (P.Sr (lt_of_lt_of_le (by norm_num) hν1)) P.ME (Γ z) (Φ z)) ∧
          ‖Ring.inverse (1 - conjU (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs).symm
            (schurOp (P.Sr (lt_of_lt_of_le (by norm_num) hν1)) P.ME (Γ z) (Φ z)))‖ ≤ 2 ∧
          ‖Ring.inverse (1 - schurOp (P.Sr (lt_of_lt_of_le (by norm_num) hν1)) P.ME (Γ z) (Φ z))‖ ≤
            2 := by
  have hν0 : 0 < ν := by linarith
  have hCw0 : 0 < InnerCount.CwDecay := InnerCount.CwDecay_pos
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2⟩
  obtain ⟨KN, _, hdata⟩ := family_scale_data hF 50 (by norm_num)
  set KZ : ℝ := max KN 2000
  obtain ⟨C, hC0, β₁, hdat⟩ := hdata KZ (le_max_left _ _)
  obtain ⟨β₂, hcp⟩ := coupledProfile_family hF
  obtain ⟨β₃, hmu⟩ := family_a_mu_large hF 1000 one_pos
  obtain ⟨β₄, hscale⟩ := asm_scale hF
  obtain ⟨L₁, hL₁⟩ := eventually_pow_le_exp_half 40 (by norm_num : (0 : ℝ) < 1)
  set Bpoly : ℝ := max (max (100 * KZ + 1) (16 * 3 ^ 8 + 16 * |innerC0| + 16))
    (max (8 * C * 3 ^ 6 + 10 ^ 32 * 3 ^ 2) (max (1000 * (c_strip + 1) * 3) (InnerCount.CqLeft + 1)))
  set L₀ : ℝ := max (max L₁ 100) (2 * Real.log (Bpoly + 1) + 10)
  refine ⟨max (max (max β₁ β₂) (max β₃ β₄)) (Real.exp L₀), fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβ₁, hβ₂⟩, ⟨hβ₃, hβ₄⟩⟩, hβe⟩ := hβ
  set a := (mZero K K' β ν).2.2.2.1
  obtain ⟨ξm, hξm, hmax, hbox, hGt, Fa, hPs0, hβP, ha5, _, ha3, hPstar, hrel, _, _, _, hcold⟩ :=
    hdat β hβ₁ ν hνI
  obtain ⟨Pr, hPE, -, hPμ, hPF, -, -, -⟩ := hcp β hβ₂ ν hνI
  obtain ⟨_, hμpos, hμ1⟩ := hmu β hβ₃ ν hνI
  obtain ⟨-, ξm', hξm', hmax', -, hratio⟩ := hscale β hβ₄ ν hνI _ hbox hGt
  have ha : 0 < a := by linarith only [ha5]
  have ha1 : 1 ≤ a := by linarith only [ha5]
  have hPμ0 : Pr.μ ∈ Icc (0 : ℝ) 1 := by rw [hPμ]; exact ⟨hμpos.le, hμ1⟩
  obtain ⟨Γ, HΓ, -, -, -⟩ := thermal_resolvent_family ha
  obtain ⟨Φ, HΦ, -, -, -⟩ := fuel_resolvent_family ha hν1 hν2 Pr.Vm
  obtain ⟨R, HR, -, -, -⟩ := coupled_resolvent ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
  set Ps := asmP K K' β ν (mZero K K' β ν) ξm with hPsd
  have hPs' : asmP K K' β ν (mZero K K' β ν) ξm' = Ps := by
    simp only [hPsd, asmP]; rw [le_antisymm (hmax ξm' hξm') (hmax' ξm hξm)]
  rw [hPs'] at hratio
  have hlogPs_ge : L₀ ≤ Real.log Ps :=
    ((Real.le_log_iff_exp_le Fa.hβ).mpr hβe).trans (Real.log_le_log Fa.hβ hβP)
  have hlogPs100 : 100 ≤ Real.log Ps := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlogPs_ge
  have hB_pow_le_Ps : Bpoly * Real.log Ps ^ 40 ≤ Ps := by
    have hBp0 : 0 ≤ Bpoly := by positivity
    have h1 : Bpoly ≤ Real.exp (Real.log Ps / 2) := by
      have h2 : 2 * Real.log (Bpoly + 1) + 10 ≤ Real.log Ps := le_trans (le_max_right _ _) hlogPs_ge
      calc Bpoly ≤ Bpoly + 1 := by linarith
        _ = Real.exp (Real.log (Bpoly + 1)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (Real.log Ps / 2) := Real.exp_le_exp.mpr (by linarith only [h2])
    have h2 : Real.log Ps ^ 40 ≤ Real.exp (Real.log Ps / 2) := by
      simpa [one_mul] using hL₁ (Real.log Ps) (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlogPs_ge)
    calc Bpoly * Real.log Ps ^ 40
        ≤ Real.exp (Real.log Ps / 2) * Real.exp (Real.log Ps / 2) :=
          mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
      _ = Real.exp (Real.log Ps) := by rw [← Real.exp_add]; congr 1; ring
      _ = Ps := Real.exp_log hPs0
  have hPs1 : 1 ≤ Ps := by
    have := Real.add_one_le_exp (Real.log Ps)
    rw [Real.exp_log hPs0] at this; linarith only [this, hlogPs100]
  have hlogPs_mono : ∀ k : ℕ, k ≤ 40 → Real.log Ps ^ k ≤ Real.log Ps ^ 40 := fun k hk =>
    pow_le_pow_right₀ (by linarith only [hlogPs100]) hk
  have hPs_big : max (max (100 * KZ * Real.log Ps) (16 * a ^ 8 + 16 * |innerC0| + 16))
      (max (8 * C * a ^ 6) (10 ^ 32 * a ^ 2)) ≤ Ps := by
    have hlp1 : 1 ≤ Real.log Ps := by linarith only [hlogPs100]
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
    · have h1 : 100 * KZ ≤ Bpoly := le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_left _ _))
      have h2 : Real.log Ps ≤ Real.log Ps ^ 40 := by simpa using hlogPs_mono 1 (by norm_num)
      exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans hB_pow_le_Ps
    · have ha8 : a ^ 8 ≤ 3 ^ 8 * Real.log Ps ^ 8 := by
        calc a ^ 8 ≤ (3 * Real.log Ps) ^ 8 := pow_le_pow_left₀ ha.le ha3 8
          _ = 3 ^ 8 * Real.log Ps ^ 8 := by ring
      have h1 : 16 * 3 ^ 8 + 16 * |innerC0| + 16 ≤ Bpoly := le_trans (le_max_right _ _) (le_max_left _ _)
      have h2 : 1 ≤ Real.log Ps ^ 8 := one_le_pow₀ hlp1
      calc 16 * a ^ 8 + 16 * |innerC0| + 16
          ≤ (16 * 3 ^ 8 + 16 * |innerC0| + 16) * Real.log Ps ^ 8 := by nlinarith only [ha8, h2, abs_nonneg innerC0]
        _ ≤ Bpoly * Real.log Ps ^ 40 := mul_le_mul h1 (hlogPs_mono 8 (by norm_num)) (by positivity) (by positivity)
        _ ≤ Ps := hB_pow_le_Ps
    · have ha6 : a ^ 6 ≤ 3 ^ 6 * Real.log Ps ^ 6 := by
        calc a ^ 6 ≤ (3 * Real.log Ps) ^ 6 := pow_le_pow_left₀ ha.le ha3 6
          _ = 3 ^ 6 * Real.log Ps ^ 6 := by ring
      have h1 : 8 * C * 3 ^ 6 ≤ Bpoly :=
        le_trans (by linarith : (8 * C * 3 ^ 6 : ℝ) ≤ 8 * C * 3 ^ 6 + 10 ^ 32 * 3 ^ 2)
          (le_trans (le_max_left _ _) (le_max_right _ _))
      calc 8 * C * a ^ 6 ≤ (8 * C * 3 ^ 6) * Real.log Ps ^ 6 := by nlinarith only [ha6, hC0]
        _ ≤ Bpoly * Real.log Ps ^ 40 := mul_le_mul h1 (hlogPs_mono 6 (by norm_num)) (by positivity) (by positivity)
        _ ≤ Ps := hB_pow_le_Ps
    · have ha2 : a ^ 2 ≤ 3 ^ 2 * Real.log Ps ^ 2 := by
        calc a ^ 2 ≤ (3 * Real.log Ps) ^ 2 := pow_le_pow_left₀ ha.le ha3 2
          _ = 3 ^ 2 * Real.log Ps ^ 2 := by ring
      have h1 : 10 ^ 32 * 3 ^ 2 ≤ Bpoly :=
        le_trans (by linarith only [hC0] : (10 ^ 32 * 3 ^ 2 : ℝ) ≤ 8 * C * 3 ^ 6 + 10 ^ 32 * 3 ^ 2)
          (le_trans (le_max_left _ _) (le_max_right _ _))
      calc 10 ^ 32 * a ^ 2 ≤ (10 ^ 32 * 3 ^ 2) * Real.log Ps ^ 2 := by nlinarith only [ha2]
        _ ≤ Bpoly * Real.log Ps ^ 40 := mul_le_mul h1 (hlogPs_mono 2 (by norm_num)) (by positivity) (by positivity)
        _ ≤ Ps := hB_pow_le_Ps
  have hCq_big : InnerCount.CqLeft ≤ Ps ^ (100 : ℝ) := by
    have h1 : InnerCount.CqLeft ≤ Bpoly := by
      have h0 : InnerCount.CqLeft + 1 ≤ Bpoly :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      linarith only [h0]
    have h2 : Bpoly ≤ Ps :=
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith only [hlogPs100]))).trans hB_pow_le_Ps
    have h3 : Ps ≤ Ps ^ (100 : ℕ) := by
      calc Ps = Ps ^ 1 := (pow_one Ps).symm
        _ ≤ Ps ^ 100 := pow_le_pow_right₀ hPs1 (by norm_num)
    rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    linarith only [h1, h2, h3]
  have hKN_le' : ∀ ξ ∈ Icc 0 (1 + (-(KZ * Real.log Ps) - innerC0) / Ps),
      Real.exp (asmW K K' β ν (mZero K K' β ν) ξ) ≤ Ps ^ (-(50 : ℝ)) := fun ξ hξ => by
    apply hcold ξ
    refine ⟨hξ.1, hξ.2.trans ?_⟩
    exact add_le_add_right (div_le_div_of_nonneg_right (by nlinarith only [le_max_left KN 2000, hlogPs100]) hPs0.le) 1
  obtain ⟨hq_glob, hw_glob, -, -, -⟩ :=
    profile_inner_bounds hν1 hν2 Fa Pr hPE hPμ0.1 hPμ0.2 hPF hmax rfl hPs0 hβP (le_max_right _ _)
      hKN_le' hC0 hrel hratio hPstar hPs_big hCq_big
  have ha_Ps : 1000 * (c_strip + 1) * a ≤ Ps := by
    have h1 : 1000 * (c_strip + 1) * 3 ≤ Bpoly :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have h2 : Real.log Ps ≤ Real.log Ps ^ 40 := by simpa using hlogPs_mono 1 (by norm_num)
    calc 1000 * (c_strip + 1) * a ≤ (1000 * (c_strip + 1) * 3) * Real.log Ps := by nlinarith only [ha3, hcs0]
      _ ≤ Bpoly * Real.log Ps ^ 40 := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ ≤ Ps := hB_pow_le_Ps
  refine ⟨ha, Pr, Γ, Φ, R, Ps, hPs0, hPE, hPμ, hPμ0, hPF, HΓ, HΦ, HR, ⟨ξm, hξm, hmax, rfl⟩,
    fun z hzre hzext => ?_⟩
  have hCext16 : 16 ≤ C_ext := by unfold C_ext; nlinarith only [sq_nonneg InnerCount.CwDecay]
  have hPs_sq : Ps ≤ Ps ^ 2 := by nlinarith only [hPs1]
  have hsector_re : -(1 / 16 : ℝ) * ‖z‖ ≤ z.re := by
    have h1 : c_strip * a ≤ (1 / 16 : ℝ) * (C_ext * Ps ^ 2) := by
      have h2 : 16 * c_strip * a ≤ Ps := by nlinarith only [ha_Ps, hcs0, ha]
      nlinarith only [h2, hPs_sq, hCext16]
    linarith only [hzre, h1, hzext]
  have h10a : 10 * a ≤ ‖z‖ := by
    have h1 : 10 * a ≤ Ps := by nlinarith only [ha_Ps, hcs0, ha]
    nlinarith only [h1, hPs_sq, hCext16, hzext]
  have hGood : (thermalData ha).Good z := ⟨by linarith only [hsector_re, norm_nonneg z], h10a⟩
  have hVμ : ∀ x, Pr.Vm.f x ≤ Pr.μ := fun x => by show Pr.μ - Pr.E x ≤ Pr.μ; linarith [Pr.hE0 x]
  let DF : ScalarData a := {
    ha := ha, ν := ν, hν1 := hν1, hν2 := hν2,
    V := Pr.Vm.f, hV := Pr.Vm.meas, K := Pr.Vm.K, hK0 := Pr.Vm.K0, hK := Pr.Vm.bound,
    μ := Pr.μ, hVμ := hVμ, hμa := by linarith only [hPμ0.2, ha1] }
  have hzΓ : z ∈ nonEig (ouGenLin ha) := fun u hu => by
    apply ScalarData.inj hGood u; rw [thermal_op ha u]; change z • (u : _) - ouGenLin ha u = 0; rw [hu, sub_self]
  have hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 Pr.Vm) := fun u hu =>
    ScalarData.inj (D := DF) hGood u (by change z • (u : _) - commonLin ha hν1 hν2 Pr.Vm u = 0; rw [hu, sub_self])
  obtain ⟨hΦn, hΓn, -, -, -, -⟩ :=
    kOp_point_bound Pr ha ha1 hν1 hν2 hPμ0.1 hPμ0.2 HΓ HΦ hGood hzΓ hzΦ
  -- Use `schur_eq_normalized`: `‖Š_z‖ ≤ ‖w_β‖² ‖G_β‖ (1 + (1/2) ‖R_β‖) ≤ 1/4`
  set U := gaugeU (a := a) (c₀ := innerC0) hPs0
  have hgXi_m : Measurable (gXi Ps innerC0) :=
    (continuous_iff_continuousAt.mpr fun η => (hasDerivAt_gXi hPs0 η).continuousAt).measurable
  set wβ := InnerCount.multOp (fun η => (Pr.Sr hν0).f (gXi Ps innerC0 η) / Ps)
    (((Pr.Sr hν0).meas.comp hgXi_m).div_const Ps) (2 * InnerCount.CwDecay)
    (by have := InnerCount.CwDecay_pos; positivity) hw_glob
  set qβ := InnerCount.multOp (fun η => Pr.E (gXi Ps innerC0 η) / (ν * Ps ^ 2))
    ((Pr.ME.meas.comp hgXi_m).div_const (ν * Ps ^ 2)) (1 / 2) (by norm_num) hq_glob
  set Gβ : L2R →L[ℂ] L2R := ((Ps ^ 2 : ℝ) : ℂ) • conjU U.symm (Γ z)
  set Rβ : L2R →L[ℂ] L2R := ((ν * Ps ^ 2 : ℝ) : ℂ) • conjU U.symm (Φ z)
  set Š := conjU U.symm (schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z))
  have hŠ_eq : Š = wβ * Gβ * (1 - qβ * Rβ) * wβ := by
    have h1 := schur_eq_normalized Pr ha hν0 hPs0 (by have := InnerCount.CwDecay_pos; positivity)
      hw_glob hq_glob (Γ z) (Φ z)
    exact h1
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (by have := C_ext_pos; positivity) hzext
  have hGβn : ‖Gβ‖ ≤ 16 / C_ext := by
    calc ‖Gβ‖ = Ps ^ 2 * ‖conjU U.symm (Γ z)‖ := by
          simp only [Gβ, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hPs0)]
      _ ≤ Ps ^ 2 * ‖Γ z‖ := mul_le_mul_of_nonneg_left (norm_conjU_le U.symm (Γ z)) (sq_nonneg Ps)
      _ ≤ Ps ^ 2 * (16 / ‖z‖) := mul_le_mul_of_nonneg_left hΓn (sq_nonneg Ps)
      _ ≤ Ps ^ 2 * (16 / (C_ext * Ps ^ 2)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by have := C_ext_pos; positivity) hzext)
            (sq_nonneg Ps)
      _ = 16 / C_ext := by field_simp
  have hRβn : ‖Rβ‖ ≤ 16 / C_ext := by
    calc ‖Rβ‖ = ν * Ps ^ 2 * ‖conjU U.symm (Φ z)‖ := by
          simp only [Rβ, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < ν * Ps ^ 2)]
      _ ≤ ν * Ps ^ 2 * ‖Φ z‖ := mul_le_mul_of_nonneg_left (norm_conjU_le U.symm (Φ z)) (by positivity)
      _ ≤ 1 * Ps ^ 2 * (16 / ‖z‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hν2 (sq_nonneg Ps)) hΦn (norm_nonneg _) (by positivity)
      _ ≤ Ps ^ 2 * (16 / (C_ext * Ps ^ 2)) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (by norm_num) (by have := C_ext_pos; positivity) hzext) (sq_nonneg Ps)
      _ = 16 / C_ext := by field_simp
  have hŠn : ‖Š‖ ≤ 1 / 4 := by
    have hwβn : ‖wβ‖ ≤ 2 * InnerCount.CwDecay := InnerCount.norm_multOp_le _ (by have := InnerCount.CwDecay_pos; positivity) _
    have hqβn : ‖qβ‖ ≤ 1 / 2 := InnerCount.norm_multOp_le _ (by norm_num) _
    have hmid : ‖(1 : L2R →L[ℂ] L2R) - qβ * Rβ‖ ≤ 2 := by
      have h1 : 16 / C_ext ≤ 1 := by rw [div_le_one C_ext_pos]; exact hCext16
      calc ‖(1 : L2R →L[ℂ] L2R) - qβ * Rβ‖ ≤ ‖(1 : L2R →L[ℂ] L2R)‖ + ‖qβ * Rβ‖ := norm_sub_le _ _
        _ ≤ 1 + ‖qβ‖ * ‖Rβ‖ := add_le_add ContinuousLinearMap.norm_id_le (norm_mul_le _ _)
        _ ≤ 1 + (1 / 2) * (16 / C_ext) := add_le_add le_rfl (mul_le_mul hqβn hRβn (norm_nonneg _) (by norm_num))
        _ ≤ 1 + (1 / 2) * 1 := by linarith only [h1]
        _ ≤ 2 := by norm_num
    have hmul : 4 * InnerCount.CwDecay ^ 2 * (16 / C_ext) * 2 ≤ 1 / 4 := by
      rw [show 4 * InnerCount.CwDecay ^ 2 * (16 / C_ext) * 2 = 128 * InnerCount.CwDecay ^ 2 / C_ext by ring,
        div_le_iff₀ C_ext_pos]
      unfold C_ext; linarith
    rw [hŠ_eq]
    calc ‖wβ * Gβ * (1 - qβ * Rβ) * wβ‖
        ≤ ‖wβ‖ * ‖Gβ‖ * ‖(1 : L2R →L[ℂ] L2R) - qβ * Rβ‖ * ‖wβ‖ := by
          refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (2 * InnerCount.CwDecay) * (16 / C_ext) * 2 * (2 * InnerCount.CwDecay) := by
          have h1 := mul_le_mul hwβn hGβn (norm_nonneg _) (by have := InnerCount.CwDecay_pos; positivity)
          have h2 := mul_le_mul h1 hmid (norm_nonneg _) (by have := C_ext_pos; positivity)
          exact mul_le_mul h2 hwβn (norm_nonneg _) (by have := C_ext_pos; positivity)
      _ = 4 * InnerCount.CwDecay ^ 2 * (16 / C_ext) * 2 := by ring
      _ ≤ 1 / 4 := hmul
  have hSn : ‖schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z)‖ ≤ 1 / 4 := by
    have h1 : schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z) = conjU U Š := by
      simp only [Š, conjU_symm_conjU]
    rw [h1]; exact (norm_conjU_le U Š).trans hŠn
  have hsmall : ‖(Š - 0) * (↑(1 : (L2R →L[ℂ] L2R)ˣ)⁻¹ : L2R →L[ℂ] L2R)‖ < 1 / 2 := by
    rw [sub_zero, inv_one, Units.val_one, mul_one]; linarith only [hŠn]
  obtain ⟨huŠ, hinvŠ⟩ := perturbed_inverse_bound (L := Š) (L0 := 0) (1 : (L2R →L[ℂ] L2R)ˣ) hsmall
  rw [Units.val_one, sub_zero] at huŠ hinvŠ
  have hinvŠ2 : ‖Ring.inverse (1 - Š)‖ ≤ 2 := by
    refine hinvŠ.trans ?_
    rw [inv_one, Units.val_one]
    have h1 : ‖(1 : L2R →L[ℂ] L2R)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    nlinarith only [h1, norm_nonneg (1 : L2R →L[ℂ] L2R)]
  obtain ⟨huS, hinvS⟩ := conjU_isUnit U huŠ
  have hS_eq : conjU U (1 - Š) = 1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z) := by
    simp only [Š, U, conjU_sub, conjU_one, conjU_symm_conjU]
  rw [hS_eq] at huS hinvS
  have hinvS2 : ‖Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z))‖ ≤ 2 := by
    rw [hinvS]; exact (norm_conjU_le U _).trans hinvŠ2
  have hzL := sector_coupled_nonEig Pr ha hν1 hν2 HΓ HΦ hzΓ hzΦ huS
  exact ⟨hzΓ, hzΦ, hzL, hŠn, hSn, huŠ, huS, hinvŠ2, hinvS2⟩

end ContoursCor

end ThermoBlowup.SpecChain
