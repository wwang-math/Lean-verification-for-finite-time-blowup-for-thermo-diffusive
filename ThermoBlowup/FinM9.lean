/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track M (Part 9): M6 — Joint Measurability Part (5) of `interior_parts34` (N11)

Proves **100% literally** all 13 joint measurability clauses of `Dyn.VIIA.Need.interior_parts34 Φ.PF C`
part (5) (`DynVIIA9.lean:170-192`) for `Φ : FinalData ν wPin`:
- Clauses 1–7: `Measurable ((Ici β₀ ×ˢ univ).indicator (Function.uncurry g))` for
  `g ∈ {refFaU ν, refFaV ν, refF0U ν, refSdotU ν, refSdotV ν, refFaDotU ν, refFaDotV ν}`;
- Clauses 8–11: for `i ∈ centralModes`, joint measurability on `Ici β₀ ×ˢ univ` of
  `phiU i`, `phiV i`, `projPhiDotU i`, `projPhiDotV i`;
- Clauses 12–13: for `i ∈ centralModes`, continuous `β : ℝ → ℝ` on `Icc s₀ S` with `β₀ ≤ β t`,
  and jointly measurable `(Gu, Gv)` with uniform polynomial envelope `|Gu t x| + |Gv t x| ≤ M (1 + x)^m`,
  `Measurable ((Icc s₀ S).indicator fun t => psiFn i (Gu t) (Gv t))` and
  `Measurable ((Icc s₀ S).indicator fun t => psiDotFn i (Gu t) (Gv t))`.

Method for Clauses 1–11: every function is jointly continuous on `Ioi β₁ ×ˢ univ` (evenness in `x`
reduces `ℝ` to `Ici 0`, where `profile_joint` and `FinM1.modes_continuity` give joint continuity),
and an indicator of a function continuous on a closed/measurable set `s` is `Measurable`.
Method for Clauses 12–13: compact `Icc s₀ S` is partitioned into finitely many disjoint measurable
pieces `A_k` on each of which `β t` stays in a single chart neighborhood of `Φ.modes.Ψ i β_k h_k`;
on each `A_k`, expanding `toX2 a_k (Gu t) (Gv t)` in the orthonormal `hermiteBasis` reduces
measurability to a pointwise limit of finite sums of parameter-dependent Bochner integrals
(`StronglyMeasurable.integral_prod_right'`), closed by `measurable_of_tendsto_metrizable`.
-/
import ThermoBlowup.FinM1
import ThermoBlowup.DynVIIA9

open Real Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff

namespace ThermoBlowup.Dyn.Final.M

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.Final ThermoBlowup.Dyn.PF
open ThermoBlowup.Modes ThermoBlowup.Reg ThermoBlowup.Exact ThermoBlowup.CentralCol

/-- Helper: if `f : α → ℝ` is continuous on a measurable set `s` (in a metrizable / Borel space),
then `s.indicator f` is `Measurable`. -/
private lemma measurable_indicator_of_continuousOn {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {s : Set α} {f : α → ℝ}
    (hs : MeasurableSet s) (hf : ContinuousOn f s) : Measurable (s.indicator f) := by
  classical
  have hsub : Continuous (s.domRestrict f) := continuousOn_iff_continuous_domRestrict.mp hf
  have hm : Measurable (s.domRestrict f) := hsub.measurable
  intro t ht
  have hpre : (s.indicator f) ⁻¹' t =
      (Subtype.val '' ((s.domRestrict f) ⁻¹' t)) ∪ (if (0 : ℝ) ∈ t then sᶜ else ∅) := by
    ext x
    by_cases hx : x ∈ s
    · simp only [mem_preimage, indicator_of_mem hx, mem_union, mem_image, Subtype.exists,
        exists_and_right, exists_eq_right]
      constructor
      · intro h; exact Or.inl ⟨hx, h⟩
      · rintro (⟨_, h⟩ | h)
        · exact h
        · split_ifs at h with h0
          · exact absurd hx h
          · exact absurd h (notMem_empty _)
    · simp only [mem_preimage, indicator_of_notMem hx, mem_union, mem_image, Subtype.exists,
        exists_and_right, exists_eq_right]
      constructor
      · intro h; exact Or.inr (by simp [h, hx])
      · rintro (⟨hx', _⟩ | h)
        · exact absurd hx' hx
        · split_ifs at h with h0
          · exact h0
          · exact absurd h (notMem_empty _)
  rw [hpre]
  have h1 : MeasurableSet (Subtype.val '' ((s.domRestrict f) ⁻¹' t)) :=
    hs.subtype_image (hm ht)
  have h2 : MeasurableSet (if (0 : ℝ) ∈ t then sᶜ else ∅) := by
    split_ifs <;> simp [hs.compl]
  exact h1.union h2

/-- Helper: `ouMeasure a` is a finite (hence `SFinite`) measure for `a > 0`. -/
private lemma isFiniteMeasure_ouMeasure {a : ℝ} (ha : 0 < a) :
    IsFiniteMeasure (ouMeasure a) := by
  constructor
  have h1 : IntegrableOn (fun x : ℝ => (1 + x) ^ (0 : ℝ) * gw a x) (Ioi 0) :=
    integrableOn_poly_gw' le_rfl ha
  have h2 : IntegrableOn (ouW a) (Ioi 0) := h1.congr_fun (fun x _ => by
    simp [Real.rpow_zero, ouW_eq_gw]) measurableSet_Ioi
  rw [ouMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact h2.lintegral_lt_top

/-- Core Hilbert-space measurability lemma: for fixed `a > 0`, measurable `A ⊆ ℝ`, a measurable
operator family `L : ℝ → H2Space a →L[ℂ] ℂ` (on `A`), and jointly measurable `(Gu, Gv)` with
uniform polynomial envelope on `A ×ˢ Ici 0`, `A.indicator (fun t => (L t (toX2 a (Gu t) (Gv t))).re)`
is `Measurable`. -/
private lemma measurable_indicator_clm_toX2 {a M : ℝ} (ha : 0 < a) (m : ℕ)
    {A : Set ℝ} (hA : MeasurableSet A)
    {L : ℝ → H2Space a →L[ℂ] ℂ}
    (hL_meas : ∀ v : H2Space a, Measurable (A.indicator fun t => L t v))
    {Gu Gv : ℝ → ℝ → ℝ}
    (hGu_m : Measurable (Function.uncurry Gu)) (hGv_m : Measurable (Function.uncurry Gv))
    (hbd : ∀ t ∈ A, ∀ x ≥ 0, |Gu t x| + |Gv t x| ≤ M * (1 + x) ^ m) :
    Measurable (A.indicator fun t => (L t (toX2 a (Gu t) (Gv t))).re) := by
  have : IsFiniteMeasure (ouMeasure a) := isFiniteMeasure_ouMeasure ha
  let b := hermiteBasis ha
  -- Measurability of each Hermite coordinate `t ↦ inner ℂ (b n) (R10.toLpOU a (G t))` on `A`
  have hcoord : ∀ (G : ℝ → ℝ → ℝ), Measurable (Function.uncurry G) →
      (∀ t ∈ A, ∀ x ≥ 0, |G t x| ≤ M * (1 + x) ^ m) →
      ∀ n : ℕ, Measurable (A.indicator fun t => inner ℂ (b n) (R10.toLpOU a (fun x => (G t x : ℂ)))) := by
    classical
    intro G hGm hGbd n
    have haesm_b : AEStronglyMeasurable (b n : ℝ → ℂ) (ouMeasure a) := (Lp.aestronglyMeasurable (b n))
    let e : ℝ → ℂ := haesm_b.mk (b n)
    have he_sm : StronglyMeasurable e := haesm_b.stronglyMeasurable_mk
    have he_ae : (b n : ℝ → ℂ) =ᵐ[ouMeasure a] e := haesm_b.ae_eq_mk
    let K : ℝ × ℝ → ℂ := fun p =>
      if p.1 ∈ A then star (e p.2) * (G p.1 p.2 : ℂ) else 0
    have hK_sm : StronglyMeasurable K := by
      have hm1 : Measurable (fun p : ℝ × ℝ => star (e p.2) * (G p.1 p.2 : ℂ)) :=
        (continuous_star.measurable.comp (he_sm.measurable.comp measurable_snd)).mul
          (Complex.continuous_ofReal.measurable.comp hGm)
      have hm_set : MeasurableSet {p : ℝ × ℝ | p.1 ∈ A} := hA.preimage measurable_fst
      have hK_meas : Measurable K := by
        show Measurable (fun p : ℝ × ℝ => if p.1 ∈ A then star (e p.2) * (G p.1 p.2 : ℂ) else 0)
        exact Measurable.ite hm_set hm1 measurable_const
      exact hK_meas.stronglyMeasurable
    have hint_meas : Measurable (fun t => ∫ x, K (t, x) ∂ouMeasure a) :=
      hK_sm.integral_prod_right'.measurable
    have heq : (A.indicator fun t => inner ℂ (b n) (R10.toLpOU a (fun x => (G t x : ℂ)))) =
        fun t => ∫ x, K (t, x) ∂ouMeasure a := by
      funext t
      by_cases ht : t ∈ A
      · rw [indicator_of_mem ht]
        have hGt_m : Measurable (G t) := hGm.comp (measurable_const.prodMk measurable_id)
        have hmG : MemLp (fun x => (G t x : ℂ)) 2 (ouMeasure a) :=
          memLp_of_poly_meas ha m hGt_m (hGbd t ht)
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [he_ae, R10.toLpOU_coeFn_of_memLp hmG] with x hx1 hx2
        dsimp only [K]
        rw [ite_eq_left ht, RCLike.inner_apply, hx1, hx2, starRingEnd_apply]
        ring
      · rw [indicator_of_notMem ht]
        have hzero : (fun x => K (t, x)) = fun _ => (0 : ℂ) := funext fun x => by
          dsimp only [K]; rw [ite_eq_right ht]
        rw [hzero, integral_zero]
    rw [heq]
    exact hint_meas
  have hcu := hcoord Gu hGu_m (fun t ht x hx => (le_add_of_nonneg_right (abs_nonneg _)).trans (hbd t ht x hx))
  have hcv := hcoord Gv hGv_m (fun t ht x hx => (le_add_of_nonneg_left (abs_nonneg _)).trans (hbd t ht x hx))
  -- Finite Hermite approximations `F_N(t)`
  let F : ℕ → ℝ → ℝ := fun N t =>
    (∑ n ∈ Finset.range N,
      (A.indicator (fun t => inner ℂ (b n) (R10.toLpOU a (fun x => (Gu t x : ℂ)))) t *
        A.indicator (fun t => L t (b n, 0)) t +
       A.indicator (fun t => inner ℂ (b n) (R10.toLpOU a (fun x => (Gv t x : ℂ)))) t *
        A.indicator (fun t => L t (0, b n)) t)).re
  have hF_meas : ∀ N : ℕ, Measurable (F N) := fun N =>
    Complex.continuous_re.measurable.comp
      (Finset.measurable_sum _ fun n _ =>
        ((hcu n).mul (hL_meas (b n, 0))).add ((hcv n).mul (hL_meas (0, b n))))
  have hF_lim : ∀ t : ℝ, Tendsto (fun N => F N t) atTop
      (𝓝 (A.indicator (fun t => (L t (toX2 a (Gu t) (Gv t))).re) t)) := by
    intro t
    by_cases ht : t ∈ A
    · rw [indicator_of_mem ht]
      let u := R10.toLpOU a (fun x => (Gu t x : ℂ))
      let v := R10.toLpOU a (fun x => (Gv t x : ℂ))
      have hsu : Tendsto (fun N => ∑ n ∈ Finset.range N, inner ℂ (b n) u • b n) atTop (𝓝 u) := by
        simpa only [HilbertBasis.repr_apply_apply] using (b.hasSum_repr u).tendsto_sum_nat
      have hsv : Tendsto (fun N => ∑ n ∈ Finset.range N, inner ℂ (b n) v • b n) atTop (𝓝 v) := by
        simpa only [HilbertBasis.repr_apply_apply] using (b.hasSum_repr v).tendsto_sum_nat
      have hpair : Tendsto (fun N =>
          (∑ n ∈ Finset.range N, inner ℂ (b n) u • b n,
           ∑ n ∈ Finset.range N, inner ℂ (b n) v • b n)) atTop (𝓝 (toX2 a (Gu t) (Gv t))) :=
        hsu.prodMk_nhds hsv
      have hL_lim := (Complex.continuous_re.comp (L t).continuous).continuousAt.tendsto.comp hpair
      refine hL_lim.congr fun N => ?_
      dsimp only [Function.comp, F]
      congr 1
      have hsplit : (∑ n ∈ Finset.range N, inner ℂ (b n) u • b n,
          ∑ n ∈ Finset.range N, inner ℂ (b n) v • b n) =
          ∑ n ∈ Finset.range N,
            (inner ℂ (b n) u • ((b n, (0 : HSpace a)) : H2Space a) +
             inner ℂ (b n) v • (((0 : HSpace a), b n) : H2Space a)) := by
        apply Prod.ext <;> simp [Prod.fst_sum, Prod.snd_sum]
      rw [hsplit, map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [indicator_of_mem ht, map_add, map_smul, smul_eq_mul, u, v]
    · rw [indicator_of_notMem ht]
      have h0 : ∀ N, F N t = 0 := fun N => by
        simp [F, indicator_of_notMem ht]
      simp_rw [h0]
      exact tendsto_const_nhds
  exact measurable_of_tendsto_metrizable hF_meas (tendsto_pi_nhds.mpr hF_lim)

section Pack

variable {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (Φ : SmoothPack ν wPin βmin)

set_option maxHeartbeats 1600000 in
/-- Core M6-N11 proof on any `SmoothPack`: discharges ALL 13 literal joint measurability clauses
of `Dyn.VIIA.Need.interior_parts34 Φ.PF C` part (5) (`DynVIIA9.lean:170-192`). -/
theorem interior_parts34_part5_pack :
    ∃ β₀ : ℝ, βmin ≤ β₀ ∧ 4 < β₀ ∧
      Measurable ((Ici β₀ ×ˢ univ).indicator (Function.uncurry (refFaU ν))) ∧
      Measurable ((Ici β₀ ×ˢ univ).indicator (Function.uncurry (refFaV ν))) ∧
      Measurable ((Ici β₀ ×ˢ univ).indicator (Function.uncurry (refF0U ν))) ∧
      Measurable ((Ici β₀ ×ˢ univ).indicator (Function.uncurry (refSdotU ν))) ∧
      Measurable ((Ici β₀ ×ˢ univ).indicator (Function.uncurry (refSdotV ν))) ∧
      Measurable ((Ici β₀ ×ˢ univ).indicator (Function.uncurry (refFaDotU ν))) ∧
      Measurable ((Ici β₀ ×ˢ univ).indicator (Function.uncurry (refFaDotV ν))) ∧
      (∀ i ∈ centralModes,
        Measurable ((Ici β₀ ×ˢ univ).indicator
          (Function.uncurry fun β x => if h : βmin ≤ β then (Φ.PF.five β h).phiU i x else 0)) ∧
        Measurable ((Ici β₀ ×ˢ univ).indicator
          (Function.uncurry fun β x => if h : βmin ≤ β then (Φ.PF.five β h).phiV i x else 0)) ∧
        Measurable ((Ici β₀ ×ˢ univ).indicator
          (Function.uncurry fun β x => if h : βmin ≤ β then projPhiDotU Φ.PF β h i x else 0)) ∧
        Measurable ((Ici β₀ ×ˢ univ).indicator
          (Function.uncurry fun β x => if h : βmin ≤ β then projPhiDotV Φ.PF β h i x else 0)) ∧
        (∀ (s₀ S : ℝ) (β : ℝ → ℝ) (Gu Gv : ℝ → ℝ → ℝ) (Menv : ℝ) (m : ℕ),
          s₀ < S → ContinuousOn β (Icc s₀ S) → (∀ t ∈ Icc s₀ S, β₀ ≤ β t) →
          Measurable (Function.uncurry Gu) → Measurable (Function.uncurry Gv) →
          (∀ t ∈ Icc s₀ S, ∀ x ≥ 0, |Gu t x| + |Gv t x| ≤ Menv * (1 + x) ^ m) →
          Measurable ((Icc s₀ S).indicator fun t =>
            if h : βmin ≤ β t then (Φ.PF.five (β t) h).psiFn i (Gu t) (Gv t) else 0) ∧
          Measurable ((Icc s₀ S).indicator fun t => psiDotFn Φ.PF (β t) i (Gu t) (Gv t)))) := by
  have hνI' := hνI Φ
  obtain ⟨β₁, hf_j, hf'_j, hw_j, hw'_j⟩ := profile_joint hνI'
  obtain ⟨β₂, hβ₂, hcontM, -⟩ := modes_continuity Φ
  obtain ⟨β₃, hβ₃, hpsi_lt⟩ := psiDotFn_eq_of_memLp_lt Φ
  obtain ⟨βs, hA_c1, -⟩ := scalars_C1 hνI'
  let B : ℝ := max (max βmin 5) (max (max β₁ β₂) (max β₃ (max βs Φ.modes.βs)) + 1)
  have hB_min : βmin ≤ B := (le_max_left βmin 5).trans (le_max_left _ _)
  have hB_4 : 4 < B := lt_of_lt_of_le (by norm_num : (4 : ℝ) < 5) ((le_max_right βmin 5).trans (le_max_left _ _))
  have hB_gt : ∀ β, B ≤ β → β₁ < β ∧ β₂ < β ∧ β₃ < β ∧ βs < β ∧ Φ.modes.βs < β := by
    intro β hge
    have hlt : max (max β₁ β₂) (max β₃ (max βs Φ.modes.βs)) < β := by
      have := (le_max_right (max βmin 5) _).trans hge; linarith
    simp only [max_lt_iff] at hlt
    exact ⟨hlt.1.1, hlt.1.2, hlt.2.1, hlt.2.2.1, hlt.2.2.2⟩
  have hmset : MeasurableSet (Ici B ×ˢ (univ : Set ℝ)) := measurableSet_Ici.prod MeasurableSet.univ
  have hmap_abs : MapsTo (fun p : ℝ × ℝ => (p.1, |p.2|)) (Ici B ×ˢ univ) (Ioi β₁ ×ˢ Ici 0) :=
    fun p hp => ⟨(hB_gt p.1 hp.1).1, abs_nonneg p.2⟩
  have hc_abs : ContinuousOn (fun p : ℝ × ℝ => (p.1, |p.2|)) (Ici B ×ˢ univ) :=
    (continuous_fst.prodMk (continuous_abs.comp continuous_snd)).continuousOn
  have hmap_m : MapsTo (id : ℝ × ℝ → ℝ × ℝ) (Ici B ×ˢ univ) (Ioi β₂ ×ˢ univ) :=
    fun p hp => ⟨(hB_gt p.1 hp.1).2.1, trivial⟩
  -- Helper: evenness of `refFaU/V`, `refF0U`, `refSdotU/V`, `refFaDotU/V` in `x`
  have hev_F : ∀ β x : ℝ, profF ν β x = profF ν β |x| := fun β x => by
    unfold Dyn.profF; rw [abs_abs]
  have hev_W : ∀ β x : ℝ, profW ν β x = profW ν β |x| := fun β x => by
    unfold Dyn.profW; rw [abs_abs]
  have hev_FaU : ∀ β x : ℝ, refFaU ν β x = refFaU ν β |x| := fun β x => by
    unfold refFaU Dyn.profF'
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx]
    · have hneg : x < 0 := not_le.mp hx
      have hpos : 0 ≤ -x := neg_nonneg.mpr hneg.le
      rw [abs_of_neg hneg]; simp only [hpos, hx, ↓reduceIte]; ring
  have hev_FaV : ∀ β x : ℝ, refFaV ν β x = refFaV ν β |x| := fun β x => by
    unfold refFaV Dyn.profW'
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx]
    · have hneg : x < 0 := not_le.mp hx
      have hpos : 0 ≤ -x := neg_nonneg.mpr hneg.le
      rw [abs_of_neg hneg]; simp only [hpos, hx, ↓reduceIte]; ring
  have hcf := hf_j.1.comp hc_abs hmap_abs
  have hcf' := hf'_j.1.comp hc_abs hmap_abs
  have hcw' := hw'_j.1.comp hc_abs hmap_abs
  have hcdf := hf_j.2.2.comp hc_abs hmap_abs
  have hcdw := hw_j.2.2.comp hc_abs hmap_abs
  have hcdf' := hf'_j.2.2.comp hc_abs hmap_abs
  have hcdw' := hw'_j.2.2.comp hc_abs hmap_abs
  refine ⟨B, hB_min, hB_4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Clause 1: `refFaU ν`
    refine measurable_indicator_of_continuousOn hmset ?_
    have hc : ContinuousOn (fun p : ℝ × ℝ => -(|p.2| * profF' ν p.1 |p.2|)) (Ici B ×ˢ univ) :=
      ((continuous_abs.comp continuous_snd).continuousOn.mul hcf').neg
    exact hc.congr fun p _ => hev_FaU p.1 p.2
  · -- Clause 2: `refFaV ν`
    refine measurable_indicator_of_continuousOn hmset ?_
    have hc : ContinuousOn (fun p : ℝ × ℝ => -(|p.2| * profW' ν p.1 |p.2|) - 2) (Ici B ×ˢ univ) :=
      (((continuous_abs.comp continuous_snd).continuousOn.mul hcw').neg).sub
        continuousOn_const
    exact hc.congr fun p _ => hev_FaV p.1 p.2
  · -- Clause 3: `refF0U ν` (= `profF ν`)
    refine measurable_indicator_of_continuousOn hmset ?_
    exact hcf.congr fun p _ => hev_F p.1 p.2
  · -- Clause 4: `refSdotU ν`
    refine measurable_indicator_of_continuousOn hmset ?_
    have hc : ContinuousOn (fun p : ℝ × ℝ => p.1 * deriv (fun t => profF ν t |p.2|) p.1) (Ici B ×ˢ univ) :=
      continuous_fst.continuousOn.mul hcdf
    exact hc.congr fun p _ => by
      show refSdotU ν p.1 p.2 = _
      unfold refSdotU refDot
      congr 1; congr 1; funext t; exact hev_F t p.2
  · -- Clause 5: `refSdotV ν`
    refine measurable_indicator_of_continuousOn hmset ?_
    have hc : ContinuousOn (fun p : ℝ × ℝ => p.1 * deriv (fun t => profW ν t |p.2|) p.1) (Ici B ×ˢ univ) :=
      continuous_fst.continuousOn.mul hcdw
    exact hc.congr fun p _ => by
      show refSdotV ν p.1 p.2 = _
      unfold refSdotV refDot
      congr 1; congr 1; funext t; exact hev_W t p.2
  · -- Clause 6: `refFaDotU ν`
    refine measurable_indicator_of_continuousOn hmset ?_
    have hc : ContinuousOn (fun p : ℝ × ℝ => -(p.1 * |p.2| * deriv (fun t => profF' ν t |p.2|) p.1))
        (Ici B ×ˢ univ) :=
      ((continuous_fst.continuousOn.mul (continuous_abs.comp continuous_snd).continuousOn).mul
        hcdf').neg
    refine hc.congr fun p hp => ?_
    show refFaDotU ν p.1 p.2 = _
    have hfun : (fun t => refFaU ν t p.2) = fun t => -(|p.2| * profF' ν t |p.2|) :=
      funext fun t => hev_FaU t p.2
    unfold refFaDotU refDot
    rw [hfun]
    have hd : HasDerivAt (fun t => -(|p.2| * profF' ν t |p.2|))
        (-(|p.2| * deriv (fun t => profF' ν t |p.2|) p.1)) p.1 :=
      ((hf'_j.2.1 p.1 (hB_gt p.1 hp.1).1 |p.2| (abs_nonneg p.2)).const_mul |p.2|).neg
    rw [hd.deriv]; ring
  · -- Clause 7: `refFaDotV ν`
    refine measurable_indicator_of_continuousOn hmset ?_
    have hc : ContinuousOn (fun p : ℝ × ℝ => -(p.1 * |p.2| * deriv (fun t => profW' ν t |p.2|) p.1))
        (Ici B ×ˢ univ) :=
      ((continuous_fst.continuousOn.mul (continuous_abs.comp continuous_snd).continuousOn).mul
        hcdw').neg
    refine hc.congr fun p hp => ?_
    show refFaDotV ν p.1 p.2 = _
    have hfun : (fun t => refFaV ν t p.2) = fun t => -(|p.2| * profW' ν t |p.2|) - 2 :=
      funext fun t => hev_FaV t p.2
    unfold refFaDotV refDot
    rw [hfun]
    have hd : HasDerivAt (fun t => -(|p.2| * profW' ν t |p.2|) - 2)
        (-(|p.2| * deriv (fun t => profW' ν t |p.2|) p.1)) p.1 :=
      (((hw'_j.2.1 p.1 (hB_gt p.1 hp.1).1 |p.2| (abs_nonneg p.2)).const_mul |p.2|).neg).sub_const 2
    rw [hd.deriv]; ring
  · -- Clauses 8–13 for `i ∈ centralModes`
    intro i _
    refine ⟨measurable_indicator_of_continuousOn hmset ((hcontM i).2.2.1.mono hmap_m),
      measurable_indicator_of_continuousOn hmset ((hcontM i).2.2.2.1.mono hmap_m),
      measurable_indicator_of_continuousOn hmset ((hcontM i).2.2.2.2.2.2.1.mono hmap_m),
      measurable_indicator_of_continuousOn hmset ((hcontM i).2.2.2.2.2.2.2.1.mono hmap_m), ?_⟩
    -- Clauses 12–13: measurability of `t ↦ psiFn i (Gu t) (Gv t)` and `t ↦ psiDotFn i (Gu t) (Gv t)` on `Icc s₀ S`
    intro s₀ S β Gu Gv Menv m hs₀ hβ_cont hβ_ge hGu_m hGv_m hbd
    -- Local chart representation around every `t₀ ∈ Icc s₀ S`:
    -- on an open neighborhood `V t₀` of `t₀`, `β t` lies in the chart of `Φ.modes.Ψ i (β t₀)`
    -- and both `psiFn` and `psiDotFn` equal `((L t) (toX2 a₀ (Gu t) (Gv t))).re` for continuous `L`!
    have hloc : ∀ t₀ ∈ Icc s₀ S, ∃ V : Set ℝ, IsOpen V ∧ t₀ ∈ V ∧
        ∀ (A : Set ℝ), MeasurableSet A → A ⊆ V ∩ Icc s₀ S →
          Measurable (A.indicator fun t =>
            if h : βmin ≤ β t then (Φ.PF.five (β t) h).psiFn i (Gu t) (Gv t) else 0) ∧
          Measurable (A.indicator fun t => psiDotFn Φ.PF (β t) i (Gu t) (Gv t)) := by
      intro t₀ ht₀
      let β₀ := β t₀
      have hβ₀_ge : B ≤ β₀ := hβ_ge t₀ ht₀
      have hβ₀_min : βmin ≤ β₀ := hB_min.trans hβ₀_ge
      obtain ⟨_, _, b3, bs, hbs⟩ := hB_gt β₀ hβ₀_ge
      let a₀ := refA ν β₀
      have ha₀ : 0 < a₀ := (Φ.PF.coupled β₀ hβ₀_min).ha
      -- Near `β₀`, `Ψ_rep` holds and `a₀ / 2 < refA ν β'` (so `Gu, Gv ∈ L²(a₀ / 2)` works for both `a₀` and `refA ν β'`)
      have hcA : ContinuousAt (refA ν) β₀ := (hA_c1.contDiffAt (Ioi_mem_nhds bs)).continuousAt
      have hnb_β : ∀ᶠ β' in 𝓝 β₀,
          (∀ hβ' : βmin ≤ β', ∀ U₀ U, SameFn U₀ U →
            Φ.modes.Ψ i β₀ hβ₀_min β' U₀ = (Φ.modes.g i β' : ℂ)⁻¹ * (Φ.PF.five β' hβ').psi i U) ∧
          β₃ < β' ∧ a₀ / 2 < refA ν β' ∧
          ContinuousAt (deriv (Φ.modes.Ψ i β₀ hβ₀_min)) β' ∧
          HasDerivAt (Φ.modes.Ψ i β₀ hβ₀_min) (deriv (Φ.modes.Ψ i β₀ hβ₀_min) β') β' := by
        have hΨ_c1 := Φ.modes.Ψ_C1 i β₀ hβ₀_min hbs
        have hΨ_ev_c1 : ∀ᶠ β' in 𝓝 β₀, ContDiffAt ℝ 1 (Φ.modes.Ψ i β₀ hβ₀_min) β' :=
          hΨ_c1.eventually (by decide)
        filter_upwards [Φ.modes.Ψ_rep i β₀ hβ₀_min hbs, Ioi_mem_nhds b3,
          hcA.eventually (lt_mem_nhds (half_lt_self ha₀)), hΨ_ev_c1] with β' q1 q2 q3 q4
        have hd_c : ContinuousAt (deriv (Φ.modes.Ψ i β₀ hβ₀_min)) β' := by
          have hf : ContinuousAt (fderiv ℝ (Φ.modes.Ψ i β₀ hβ₀_min)) β' :=
            (q4.fderiv_right (m := (0 : WithTop ℕ∞)) (by norm_num)).continuousAt
          have h1 : ContinuousAt (fun x => fderiv ℝ (Φ.modes.Ψ i β₀ hβ₀_min) x (1 : ℝ)) β' :=
            hf.clm_apply continuousAt_const
          exact h1.congr (Eventually.of_forall fun _ => rfl)
        exact ⟨q1, q2, q3, hd_c, (q4.differentiableAt one_ne_zero).hasDerivAt⟩
      obtain ⟨U, hU_sub, hU_open, hβ₀_U⟩ := _root_.mem_nhds_iff.mp hnb_β
      -- Pull back `U` along `β` (which is continuous on `Icc s₀ S`) to an open set `V ∋ t₀`
      have hpre_nhds : β ⁻¹' U ∈ 𝓝[Icc s₀ S] t₀ := hβ_cont t₀ ht₀ (hU_open.mem_nhds hβ₀_U)
      obtain ⟨V, hV_open, ht₀_V, hV_sub⟩ : ∃ V : Set ℝ, IsOpen V ∧ t₀ ∈ V ∧ V ∩ Icc s₀ S ⊆ β ⁻¹' U := by
        rw [mem_nhdsWithin] at hpre_nhds
        obtain ⟨V, hV_open, ht₀_V, hsub⟩ := hpre_nhds
        exact ⟨V, hV_open, ht₀_V, hsub⟩
      refine ⟨V, hV_open, ht₀_V, fun A hA hA_sub => ?_⟩
      -- Define continuous operator families `L₁(t) = Ψ(β t)` and `L₂(t) = (β t : ℂ) • deriv Ψ (β t)` on `A`
      let L₁ : ℝ → H2Space a₀ →L[ℂ] ℂ := fun t => Φ.modes.Ψ i β₀ hβ₀_min (β t)
      let L₂ : ℝ → H2Space a₀ →L[ℂ] ℂ := fun t => ((β t : ℝ) : ℂ) • deriv (Φ.modes.Ψ i β₀ hβ₀_min) (β t)
      have hA_Icc : A ⊆ Icc s₀ S := hA_sub.trans inter_subset_right
      have hβ_A : MapsTo β A U := fun t ht => hV_sub (hA_sub ht)
      have hL₁_meas : ∀ v : H2Space a₀, Measurable (A.indicator fun t => L₁ t v) := by
        intro v
        have hcont_re : ContinuousOn (fun t => (L₁ t v).re) A := by
          intro t ht
          have h1 : ContinuousAt (fun β' => Φ.modes.Ψ i β₀ hβ₀_min β' v) (β t) :=
            ((hU_sub (hβ_A ht)).2.2.2.2.continuousAt.clm_apply continuousAt_const)
          exact ((Complex.continuous_re.continuousAt.comp h1).comp_continuousWithinAt
            ((hβ_cont.mono hA_Icc) t ht))
        have hcont_im : ContinuousOn (fun t => (L₁ t v).im) A := by
          intro t ht
          have h1 : ContinuousAt (fun β' => Φ.modes.Ψ i β₀ hβ₀_min β' v) (β t) :=
            ((hU_sub (hβ_A ht)).2.2.2.2.continuousAt.clm_apply continuousAt_const)
          exact ((Complex.continuous_im.continuousAt.comp h1).comp_continuousWithinAt
            ((hβ_cont.mono hA_Icc) t ht))
        have hm_re := measurable_indicator_of_continuousOn hA hcont_re
        have hm_im := measurable_indicator_of_continuousOn hA hcont_im
        have heq : (A.indicator fun t => L₁ t v) =
            fun t => ((A.indicator (fun t => (L₁ t v).re) t : ℝ) : ℂ) +
              Complex.I * ((A.indicator (fun t => (L₁ t v).im) t : ℝ) : ℂ) := by
          funext t
          by_cases ht : t ∈ A
          · simp only [indicator_of_mem ht]; exact (Complex.re_add_im _).symm.trans (by ring)
          · simp only [indicator_of_notMem ht, Complex.ofReal_zero, mul_zero, add_zero]
        rw [heq]
        exact (Complex.continuous_ofReal.measurable.comp hm_re).add
          (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hm_im))
      have hL₂_meas : ∀ v : H2Space a₀, Measurable (A.indicator fun t => L₂ t v) := by
        intro v
        have hcont_at : ∀ t ∈ A, ContinuousAt (fun β' => (((β' : ℝ) : ℂ) • deriv (Φ.modes.Ψ i β₀ hβ₀_min) β') v) (β t) := by
          intro t ht
          have hc1 : ContinuousAt (fun β' : ℝ => ((β' : ℝ) : ℂ)) (β t) := Complex.continuous_ofReal.continuousAt
          have hc2 : ContinuousAt (fun β' => deriv (Φ.modes.Ψ i β₀ hβ₀_min) β' v) (β t) :=
            (hU_sub (hβ_A ht)).2.2.2.1.clm_apply continuousAt_const
          exact hc1.mul hc2
        have hcont_re : ContinuousOn (fun t => (L₂ t v).re) A := fun t ht =>
          (Complex.continuous_re.continuousAt.comp (hcont_at t ht)).comp_continuousWithinAt
            ((hβ_cont.mono hA_Icc) t ht)
        have hcont_im : ContinuousOn (fun t => (L₂ t v).im) A := fun t ht =>
          (Complex.continuous_im.continuousAt.comp (hcont_at t ht)).comp_continuousWithinAt
            ((hβ_cont.mono hA_Icc) t ht)
        have hm_re := measurable_indicator_of_continuousOn hA hcont_re
        have hm_im := measurable_indicator_of_continuousOn hA hcont_im
        have heq : (A.indicator fun t => L₂ t v) =
            fun t => ((A.indicator (fun t => (L₂ t v).re) t : ℝ) : ℂ) +
              Complex.I * ((A.indicator (fun t => (L₂ t v).im) t : ℝ) : ℂ) := by
          funext t
          by_cases ht : t ∈ A
          · simp only [indicator_of_mem ht]; exact (Complex.re_add_im _).symm.trans (by ring)
          · simp only [indicator_of_notMem ht, Complex.ofReal_zero, mul_zero, add_zero]
        rw [heq]
        exact (Complex.continuous_ofReal.measurable.comp hm_re).add
          (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hm_im))
      -- Identify `psiFn` with `(L₁ t (toX2 a₀ (Gu t) (Gv t))).re` and `psiDotFn` with `(L₂ t (toX2 a₀ (Gu t) (Gv t))).re` on `A`
      have hbd_A : ∀ t ∈ A, ∀ x ≥ 0, |Gu t x| + |Gv t x| ≤ Menv * (1 + x) ^ m :=
        fun t ht => hbd t (hA_Icc ht)
      have h1 := measurable_indicator_clm_toX2 ha₀ m hA hL₁_meas hGu_m hGv_m hbd_A
      have h2 := measurable_indicator_clm_toX2 ha₀ m hA hL₂_meas hGu_m hGv_m hbd_A
      have heq1 : (A.indicator fun t => if h : βmin ≤ β t then (Φ.PF.five (β t) h).psiFn i (Gu t) (Gv t) else 0) =
          A.indicator fun t => (L₁ t (toX2 a₀ (Gu t) (Gv t))).re := by
        funext t
        by_cases ht : t ∈ A
        · rw [indicator_of_mem ht, indicator_of_mem ht]
          have hbt_min : βmin ≤ β t := hB_min.trans (hβ_ge t (hA_Icc ht))
          rw [dite_eq_left hbt_min]
          obtain ⟨qΨ, _, hlt_a, _, _⟩ := hU_sub (hβ_A ht)
          have hGu_tm : Measurable (Gu t) := hGu_m.comp (measurable_const.prodMk measurable_id)
          have hGv_tm : Measurable (Gv t) := hGv_m.comp (measurable_const.prodMk measurable_id)
          have hm_half_u : MemLp (fun x => (Gu t x : ℂ)) 2 (ouMeasure (a₀ / 2)) :=
            memLp_of_poly_meas (half_pos ha₀) m hGu_tm fun x hx =>
              (le_add_of_nonneg_right (abs_nonneg _)).trans (hbd_A t ht x hx)
          have hm_half_v : MemLp (fun x => (Gv t x : ℂ)) 2 (ouMeasure (a₀ / 2)) :=
            memLp_of_poly_meas (half_pos ha₀) m hGv_tm fun x hx =>
              (le_add_of_nonneg_left (abs_nonneg _)).trans (hbd_A t ht x hx)
          have hm_a0_u := hm_half_u.mono_measure (ouMeasure_anti (half_lt_self ha₀).le)
          have hm_a0_v := hm_half_v.mono_measure (ouMeasure_anti (half_lt_self ha₀).le)
          have hm_at_u := hm_half_u.mono_measure (ouMeasure_anti hlt_a.le)
          have hm_at_v := hm_half_v.mono_measure (ouMeasure_anti hlt_a.le)
          have hrep := qΨ hbt_min _ _ (sameFn_toX2 hm_a0_u hm_a0_v hm_at_u hm_at_v)
          rw [Φ.modes_g i (β t), Complex.ofReal_one, inv_one, one_mul] at hrep
          exact congrArg Complex.re hrep.symm
        · rw [indicator_of_notMem ht, indicator_of_notMem ht]
      have heq2 : (A.indicator fun t => psiDotFn Φ.PF (β t) i (Gu t) (Gv t)) =
          A.indicator fun t => (L₂ t (toX2 a₀ (Gu t) (Gv t))).re := by
        funext t
        by_cases ht : t ∈ A
        · rw [indicator_of_mem ht, indicator_of_mem ht]
          have hbt_min : βmin ≤ β t := hB_min.trans (hβ_ge t (hA_Icc ht))
          have hU_nb : U ∈ 𝓝 (β t) := hU_open.mem_nhds (hβ_A ht)
          have hGu_tm : Measurable (Gu t) := hGu_m.comp (measurable_const.prodMk measurable_id)
          have hGv_tm : Measurable (Gv t) := hGv_m.comp (measurable_const.prodMk measurable_id)
          have hm_half_u : MemLp (fun x => (Gu t x : ℂ)) 2 (ouMeasure (a₀ / 2)) :=
            memLp_of_poly_meas (half_pos ha₀) m hGu_tm fun x hx =>
              (le_add_of_nonneg_right (abs_nonneg _)).trans (hbd_A t ht x hx)
          have hm_half_v : MemLp (fun x => (Gv t x : ℂ)) 2 (ouMeasure (a₀ / 2)) :=
            memLp_of_poly_meas (half_pos ha₀) m hGv_tm fun x hx =>
              (le_add_of_nonneg_left (abs_nonneg _)).trans (hbd_A t ht x hx)
          have hm_a0_u := hm_half_u.mono_measure (ouMeasure_anti (half_lt_self ha₀).le)
          have hm_a0_v := hm_half_v.mono_measure (ouMeasure_anti (half_lt_self ha₀).le)
          have hev_eq : (fun β' => if h : βmin ≤ β' then (Φ.PF.five β' h).psiFn i (Gu t) (Gv t) else 0) =ᶠ[𝓝 (β t)]
              fun β' => (Φ.modes.Ψ i β₀ hβ₀_min β' (toX2 a₀ (Gu t) (Gv t))).re := by
            filter_upwards [hU_nb] with β' hβ'U
            obtain ⟨qΨ, qb3, hlt_a, _, _⟩ := hU_sub hβ'U
            have hβ'_min : βmin ≤ β' := Φ.modes.hβs.trans (hβ₃.trans_lt qb3).le
            have hm_u' := hm_half_u.mono_measure (ouMeasure_anti hlt_a.le)
            have hm_v' := hm_half_v.mono_measure (ouMeasure_anti hlt_a.le)
            have hrep := qΨ hβ'_min _ _ (sameFn_toX2 hm_a0_u hm_a0_v hm_u' hm_v')
            rw [Φ.modes_g i β', Complex.ofReal_one, inv_one, one_mul] at hrep
            rw [dite_eq_left hβ'_min, hrep]; rfl
          have hd_L : HasDerivAt (fun β' => (Φ.modes.Ψ i β₀ hβ₀_min β' (toX2 a₀ (Gu t) (Gv t))).re)
              ((deriv (Φ.modes.Ψ i β₀ hβ₀_min) (β t) (toX2 a₀ (Gu t) (Gv t))).re) (β t) :=
            Complex.reCLM.hasFDerivAt.comp_hasDerivAt (β t)
              ((hasDerivAt_clm_apply (hU_sub (hβ_A ht)).2.2.2.2
                (hasDerivAt_const (β t) (toX2 a₀ (Gu t) (Gv t)))).congr_deriv (by simp))
          have hd := hd_L.congr_of_eventuallyEq hev_eq
          unfold psiDotFn refDot
          rw [hd.deriv]
          show β t * (deriv (Φ.modes.Ψ i β₀ hβ₀_min) (β t) (toX2 a₀ (Gu t) (Gv t))).re =
            (((β t : ℝ) : ℂ) * deriv (Φ.modes.Ψ i β₀ hβ₀_min) (β t) (toX2 a₀ (Gu t) (Gv t))).re
          rw [Complex.re_ofReal_mul]
        · rw [indicator_of_notMem ht, indicator_of_notMem ht]
      rw [heq1, heq2]
      exact ⟨h1, h2⟩
    -- Extract finite open cover of compact `Icc s₀ S`, disjointify into measurable pieces `A_k`, and sum
    choose V hV_open ht₀_V hV_meas using hloc
    have hopen_all : ∀ t₀ : ℝ, ∃ W : Set ℝ, IsOpen W ∧
        (∀ h : t₀ ∈ Icc s₀ S, t₀ ∈ W ∧
          ∀ (A : Set ℝ), MeasurableSet A → A ⊆ W ∩ Icc s₀ S →
            Measurable (A.indicator fun t =>
              if h : βmin ≤ β t then (Φ.PF.five (β t) h).psiFn i (Gu t) (Gv t) else 0) ∧
            Measurable (A.indicator fun t => psiDotFn Φ.PF (β t) i (Gu t) (Gv t))) := fun t₀ => by
      by_cases h : t₀ ∈ Icc s₀ S
      · exact ⟨V t₀ h, hV_open t₀ h, fun _ => ⟨ht₀_V t₀ h, hV_meas t₀ h⟩⟩
      · exact ⟨∅, isOpen_empty, fun h' => absurd h' h⟩
    choose W hW_open hW_spec using hopen_all
    have hcov : Icc s₀ S ⊆ ⋃ t₀ ∈ Icc s₀ S, W t₀ := fun t ht => mem_biUnion ht (hW_spec t ht).1
    obtain ⟨F_fin, hF_sub, hF_finite, hF_cov⟩ := isCompact_Icc.elim_finite_subcover_image (fun t _ => hW_open t) hcov
    let L_list : List ℝ := hF_finite.toFinset.toList
    let N := L_list.length
    let piece : ℕ → Set ℝ := fun k =>
      if hk : k < N then
        (W (L_list[k]'hk) ∩ Icc s₀ S) \ ⋃ j : Fin k, W (L_list[j.1]'(Nat.lt_trans j.2 hk))
      else ∅
    have hpiece_meas : ∀ k, MeasurableSet (piece k) := fun k => by
      dsimp only [piece]
      split_ifs with hk
      · exact ((hW_open _).measurableSet.inter measurableSet_Icc).diff
          (MeasurableSet.iUnion fun j => (hW_open _).measurableSet)
      · exact MeasurableSet.empty
    have hpiece_sub : ∀ (k : ℕ) (hk : k < N), piece k ⊆ W (L_list[k]'hk) ∩ Icc s₀ S := fun k hk => by
      dsimp only [piece]; rw [dite_eq_left hk]; exact Set.sdiff_subset
    have hpiece_mem : ∀ (k : ℕ) (hk : k < N), L_list[k]'hk ∈ Icc s₀ S := fun k hk =>
      hF_sub (hF_finite.mem_toFinset.mp (Finset.mem_toList.mp (List.getElem_mem hk)))
    have hpiece_part : ∀ (f : ℝ → ℝ) (t : ℝ),
        (Icc s₀ S).indicator f t = ∑ k ∈ Finset.range N, (piece k).indicator f t := by
      intro f t
      by_cases ht : t ∈ Icc s₀ S
      · rw [indicator_of_mem ht]
        obtain ⟨t₀, ht₀_F, ht_W⟩ := mem_iUnion₂.mp (hF_cov ht)
        have hex : ∃ k : ℕ, ∃ hk : k < N, t ∈ W (L_list[k]'hk) := by
          obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp
            (Finset.mem_toList.mpr (hF_finite.mem_toFinset.mpr ht₀_F))
          exact ⟨k, hk, hget.symm ▸ ht_W⟩
        classical
        let k₀ := Nat.find hex
        have hk₀_spec := Nat.find_spec hex
        obtain ⟨hk₀_lt, ht_Wk₀⟩ := hk₀_spec
        have ht_in_k₀ : t ∈ piece k₀ := by
          dsimp only [piece]; rw [dite_eq_left hk₀_lt]
          refine ⟨⟨ht_Wk₀, ht⟩, ?_⟩
          simp only [mem_iUnion, not_exists]
          intro j hj
          exact Nat.find_min hex j.2 ⟨Nat.lt_trans j.2 hk₀_lt, hj⟩
        have ht_not_other : ∀ k ∈ Finset.range N, k ≠ k₀ → t ∉ piece k := by
          intro k hk hne hmem
          have hk_lt : k < N := Finset.mem_range.mp hk
          dsimp only [piece] at hmem; rw [dite_eq_left hk_lt] at hmem
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Nat.find_min hex hlt ⟨hk_lt, hmem.1.1⟩
          · exact hmem.2 (mem_iUnion.mpr ⟨⟨k₀, hgt⟩, ht_Wk₀⟩)
        rw [Finset.sum_eq_single k₀ (fun k hk hne => indicator_of_notMem (ht_not_other k hk hne) f)
          (fun h => absurd (Finset.mem_range.mpr hk₀_lt) h), indicator_of_mem ht_in_k₀]
      · rw [indicator_of_notMem ht]
        symm
        refine Finset.sum_eq_zero fun k hk => ?_
        apply indicator_of_notMem
        intro hmem
        have hk_lt : k < N := Finset.mem_range.mp hk
        exact ht (hpiece_sub k hk_lt hmem).2
    constructor
    · have heq : ((Icc s₀ S).indicator fun t =>
          if h : βmin ≤ β t then (Φ.PF.five (β t) h).psiFn i (Gu t) (Gv t) else 0) =
          fun t => ∑ k ∈ Finset.range N, (piece k).indicator
            (fun t => if h : βmin ≤ β t then (Φ.PF.five (β t) h).psiFn i (Gu t) (Gv t) else 0) t :=
        funext fun t => hpiece_part _ t
      rw [heq]
      refine Finset.measurable_sum _ fun k hk => ?_
      have hk_lt : k < N := Finset.mem_range.mp hk
      exact ((hW_spec _ (hpiece_mem k hk_lt)).2 (piece k) (hpiece_meas k) (hpiece_sub k hk_lt)).1
    · have heq : ((Icc s₀ S).indicator fun t => psiDotFn Φ.PF (β t) i (Gu t) (Gv t)) =
          fun t => ∑ k ∈ Finset.range N, (piece k).indicator
            (fun t => psiDotFn Φ.PF (β t) i (Gu t) (Gv t)) t :=
        funext fun t => hpiece_part _ t
      rw [heq]
      refine Finset.measurable_sum _ fun k hk => ?_
      have hk_lt : k < N := Finset.mem_range.mp hk
      exact ((hW_spec _ (hpiece_mem k hk_lt)).2 (piece k) (hpiece_meas k) (hpiece_sub k hk_lt)).2

end Pack

/-! ### `FinalData` Headline Theorem (M6-N11) -/

/-- **M6-N11 (`interior_parts34` part (5), 100% literal)**: proves all 13 joint measurability
clauses of `Dyn.VIIA.Need.interior_parts34 Φ.PF C` (`DynVIIA9.lean:170-192`) for any
`Φ : FinalData ν wPin`. -/
theorem interior_parts34_part5_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    ∃ β₀ : ℝ, Φ.β₁ ≤ β₀ ∧ 4 < β₀ ∧
      Measurable ((Ici β₀ ×ˢ univ).indicator (Function.uncurry (refFaU ν))) ∧
      Measurable ((Ici β₀ ×ˢ univ).indicator (Function.uncurry (refFaV ν))) ∧
      Measurable ((Ici β₀ ×ˢ univ).indicator (Function.uncurry (refF0U ν))) ∧
      Measurable ((Ici β₀ ×ˢ univ).indicator (Function.uncurry (refSdotU ν))) ∧
      Measurable ((Ici β₀ ×ˢ univ).indicator (Function.uncurry (refSdotV ν))) ∧
      Measurable ((Ici β₀ ×ˢ univ).indicator (Function.uncurry (refFaDotU ν))) ∧
      Measurable ((Ici β₀ ×ˢ univ).indicator (Function.uncurry (refFaDotV ν))) ∧
      (∀ i ∈ centralModes,
        Measurable ((Ici β₀ ×ˢ univ).indicator
          (Function.uncurry fun β x => if h : Φ.β₁ ≤ β then (Φ.PF.five β h).phiU i x else 0)) ∧
        Measurable ((Ici β₀ ×ˢ univ).indicator
          (Function.uncurry fun β x => if h : Φ.β₁ ≤ β then (Φ.PF.five β h).phiV i x else 0)) ∧
        Measurable ((Ici β₀ ×ˢ univ).indicator
          (Function.uncurry fun β x => if h : Φ.β₁ ≤ β then projPhiDotU Φ.PF β h i x else 0)) ∧
        Measurable ((Ici β₀ ×ˢ univ).indicator
          (Function.uncurry fun β x => if h : Φ.β₁ ≤ β then projPhiDotV Φ.PF β h i x else 0)) ∧
        (∀ (s₀ S : ℝ) (β : ℝ → ℝ) (Gu Gv : ℝ → ℝ → ℝ) (Menv : ℝ) (m : ℕ),
          s₀ < S → ContinuousOn β (Icc s₀ S) → (∀ t ∈ Icc s₀ S, β₀ ≤ β t) →
          Measurable (Function.uncurry Gu) → Measurable (Function.uncurry Gv) →
          (∀ t ∈ Icc s₀ S, ∀ x ≥ 0, |Gu t x| + |Gv t x| ≤ Menv * (1 + x) ^ m) →
          Measurable ((Icc s₀ S).indicator fun t =>
            if h : Φ.β₁ ≤ β t then (Φ.PF.five (β t) h).psiFn i (Gu t) (Gv t) else 0) ∧
          Measurable ((Icc s₀ S).indicator fun t => psiDotFn Φ.PF (β t) i (Gu t) (Gv t)))) :=
  interior_parts34_part5_pack (SmoothPack.ofFinal Φ)

end ThermoBlowup.Dyn.Final.M
