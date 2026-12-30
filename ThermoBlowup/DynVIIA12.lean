/-
Copyright (c) 2026. All rights reserved.

# Track EVIIA (Part 12): Final Assembly of Theorem `#35 fimiv7:interior`

Assembles all 17 rows proved in `DynVIIA10.lean` (9 Group A rows + 2 Group B rows) and
`DynVIIA11.lean` (5 Group C rows + Group D pair-defect row & `kDeriv` atom) together with:
- Exact pointwise algebraic identity `((Js : ℝ) : ℂ) • fHJ t = ∑ k : Fin 16, rows k t` on `Icc s₀ S`,
- Joint measurability & uniform `X²`-norm bound on `(HJ t, 0)` giving
  `R10.pairFormDomain Ds.ha (∫ t in Icc s₀ S, fHJ t).1` via `splitKernel_integral_mem_pairFormDomain`,
- Minkowski's inequality `augYNorm_integral_le` + `augYNorm_finset_sum_le` + `augYNormWithDeriv_add_le`,
- `interiorTheta_tendsto_zero`,

to deliver the complete Theorem **`fimiv7_interior_of : fimiv7_interior_statement'' PF ρ C χ`**
(completing all 18 / 18 `fimiv7:*` targets `#23–#40` of Track EVIIA).
-/
import ThermoBlowup.DynVIIA11

open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff Real InnerProductSpace ComplexConjugate

namespace ThermoBlowup.Dyn.VIIA

open ThermoBlowup ThermoBlowup.Dyn

/-! ### 1. General `Finset` / `H2Space` / `AugSpace` linearity & subadditivity helpers -/

private noncomputable def toH2 (a : ℝ) (u v : ℝ → ℝ) : H2Space a :=
  (R10.toLpOU a (fun x => (u x : ℂ)), R10.toLpOU a (fun x => (v x : ℂ)))

private lemma toH2_congr_pos {a : ℝ} {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (hu : ∀ x > 0, u₁ x = u₂ x) (hv : ∀ x > 0, v₁ x = v₂ x) :
    toH2 a u₁ v₁ = toH2 a u₂ v₂ := by
  unfold toH2
  exact Prod.ext (toLpOU_congr_pos fun x hx => congrArg Complex.ofReal (hu x hx))
    (toLpOU_congr_pos fun x hx => congrArg Complex.ofReal (hv x hx))

private lemma toH2_add_of_memLp {a : ℝ} {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (hu₁ : MemLp (fun x => (u₁ x : ℂ)) 2 (ouMeasure a))
    (hv₁ : MemLp (fun x => (v₁ x : ℂ)) 2 (ouMeasure a))
    (hu₂ : MemLp (fun x => (u₂ x : ℂ)) 2 (ouMeasure a))
    (hv₂ : MemLp (fun x => (v₂ x : ℂ)) 2 (ouMeasure a)) :
    toH2 a (fun x => u₁ x + u₂ x) (fun x => v₁ x + v₂ x) = toH2 a u₁ v₁ + toH2 a u₂ v₂ := by
  unfold toH2
  have h1 : (fun x => ((u₁ x + u₂ x : ℝ) : ℂ)) = fun x => (u₁ x : ℂ) + (u₂ x : ℂ) := by
    funext x; push_cast; rfl
  have h2 : (fun x => ((v₁ x + v₂ x : ℝ) : ℂ)) = fun x => (v₁ x : ℂ) + (v₂ x : ℂ) := by
    funext x; push_cast; rfl
  rw [h1, h2, toLpOU_add_of_memLp hu₁ hu₂, toLpOU_add_of_memLp hv₁ hv₂]; rfl

private lemma toH2_smul_of_memLp {a : ℝ} (c : ℝ) {u v : ℝ → ℝ}
    (hu : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a))
    (hv : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a)) :
    toH2 a (fun x => c * u x) (fun x => c * v x) = (c : ℂ) • toH2 a u v := by
  unfold toH2
  have h1 : (fun x => ((c * u x : ℝ) : ℂ)) = fun x => (c : ℂ) * (u x : ℂ) := by
    funext x; push_cast; rfl
  have h2 : (fun x => ((c * v x : ℝ) : ℂ)) = fun x => (c : ℂ) * (v x : ℂ) := by
    funext x; push_cast; rfl
  rw [h1, h2, toLpOU_smul_of_memLp (c : ℂ) hu, toLpOU_smul_of_memLp (c : ℂ) hv]; rfl

private lemma toH2_zero (a : ℝ) : toH2 a (fun _ => 0) (fun _ => 0) = 0 := by
  unfold toH2
  have h0 : MemLp (0 : ℝ → ℂ) 2 (ouMeasure a) := MemLp.zero
  have heq : R10.toLpOU a (fun _ => ((0 : ℝ) : ℂ)) = 0 := by
    change R10.toLpOU a (0 : ℝ → ℂ) = 0
    rw [R10.toLpOU_eq_of_memLp h0]
    exact MemLp.toLp_zero h0
  exact Prod.ext heq heq

private lemma memLp_finset_sum' {ι : Type*} [DecidableEq ι] {a : ℝ} (F : Finset ι)
    {f : ι → ℝ → ℂ} (hf : ∀ i ∈ F, MemLp (f i) 2 (ouMeasure a)) :
    MemLp (fun x => ∑ i ∈ F, f i x) 2 (ouMeasure a) := by
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact MemLp.zero
  | @insert k s hks ih =>
    have hk := hf k (Finset.mem_insert_self k s)
    have hs := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert hks]
    exact hk.add hs

private lemma toH2_finset_sum_of_memLp {ι : Type*} [DecidableEq ι] {a : ℝ}
    (F : Finset ι) (u v : ι → ℝ → ℝ)
    (hu : ∀ i ∈ F, MemLp (fun x => (u i x : ℂ)) 2 (ouMeasure a))
    (hv : ∀ i ∈ F, MemLp (fun x => (v i x : ℂ)) 2 (ouMeasure a)) :
    toH2 a (fun x => ∑ i ∈ F, u i x) (fun x => ∑ i ∈ F, v i x) =
      ∑ i ∈ F, toH2 a (u i) (v i) := by
  induction F using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact toH2_zero a
  | @insert k s hks ih =>
    have hu_k := hu k (Finset.mem_insert_self k s)
    have hv_k := hv k (Finset.mem_insert_self k s)
    have hu_s : ∀ i ∈ s, MemLp (fun x => (u i x : ℂ)) 2 (ouMeasure a) :=
      fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hv_s : ∀ i ∈ s, MemLp (fun x => (v i x : ℂ)) 2 (ouMeasure a) :=
      fun i hi => hv i (Finset.mem_insert_of_mem hi)
    have hsum_u : MemLp (fun x => ((∑ i ∈ s, u i x : ℝ) : ℂ)) 2 (ouMeasure a) := by
      have heq : (fun x => ((∑ i ∈ s, u i x : ℝ) : ℂ)) = fun x => ∑ i ∈ s, (u i x : ℂ) := by
        funext x; push_cast; rfl
      rw [heq]; exact memLp_finset_sum' s hu_s
    have hsum_v : MemLp (fun x => ((∑ i ∈ s, v i x : ℝ) : ℂ)) 2 (ouMeasure a) := by
      have heq : (fun x => ((∑ i ∈ s, v i x : ℝ) : ℂ)) = fun x => ∑ i ∈ s, (v i x : ℂ) := by
        funext x; push_cast; rfl
      rw [heq]; exact memLp_finset_sum' s hv_s
    simp only [Finset.sum_insert hks]
    rw [toH2_add_of_memLp hu_k hv_k hsum_u hsum_v, ih hu_s hv_s]

private lemma psiFn_finset_sum_of_memLp {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D) (j : ModeIdx)
    {ι : Type*} [DecidableEq ι] (F : Finset ι) (u v : ι → ℝ → ℝ)
    (hu : ∀ i ∈ F, MemLp (fun x => (u i x : ℂ)) 2 (ouMeasure a))
    (hv : ∀ i ∈ F, MemLp (fun x => (v i x : ℂ)) 2 (ouMeasure a)) :
    S.psiFn j (fun x => ∑ i ∈ F, u i x) (fun x => ∑ i ∈ F, v i x) =
      ∑ i ∈ F, S.psiFn j (u i) (v i) := by
  unfold FiveModeData.psiFn
  change (S.psi j (toH2 a (fun x => ∑ i ∈ F, u i x) (fun x => ∑ i ∈ F, v i x))).re =
    ∑ i ∈ F, (S.psi j (toH2 a (u i) (v i))).re
  rw [toH2_finset_sum_of_memLp F u v hu hv, map_sum, Complex.re_sum]

private lemma psiFn_congr_pos {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D) (j : ModeIdx)
    {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (hu : ∀ x > 0, u₁ x = u₂ x) (hv : ∀ x > 0, v₁ x = v₂ x) :
    S.psiFn j u₁ v₁ = S.psiFn j u₂ v₂ := by
  unfold FiveModeData.psiFn
  change (S.psi j (toH2 a u₁ v₁)).re = (S.psi j (toH2 a u₂ v₂)).re
  rw [toH2_congr_pos hu hv]

private lemma splitKernel_finset_sum {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D) (τ : ℝ)
    {ι : Type*} [DecidableEq ι] (F : Finset ι) (v : ι → AugSpace a) :
    S.splitKernel τ (∑ i ∈ F, v i) = ∑ i ∈ F, S.splitKernel τ (v i) := by
  induction F using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact splitKernel_zero S τ
  | @insert k s hks ih =>
    simp only [Finset.sum_insert hks, splitKernel_add, ih]

private lemma memLp_of_poly_bound_pos {a M : ℝ} (ha : 0 < a) (m : ℕ) {f : ℝ → ℝ}
    (hm : Measurable (fun x => if 0 < x then f x else 0))
    (hbd : ∀ x > 0, |f x| ≤ M * (1 + x) ^ m) :
    MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a) := by
  let fm : ℝ → ℝ := fun x => if 0 < x then f x else 0
  have hM_nn : 0 ≤ M := by
    have h1 := hbd 1 one_pos
    have h2 : (0 : ℝ) < (1 + 1) ^ m := by positivity
    nlinarith only [h1, h2, abs_nonneg (f 1)]
  have hmem : MemLp (fun x => (fm x : ℂ)) 2 (ouMeasure a) :=
    memLp_ouMeasure_of_poly_bound ha m hm fun x hx => by
      dsimp only [fm]
      by_cases hpos : 0 < x
      · rw [ite_eq_left hpos]; exact hbd x hpos
      · rw [ite_eq_right hpos, abs_zero]; positivity
  refine hmem.ae_eq ?_
  have hsupp : ∀ᵐ x ∂(ouMeasure a), 0 < x := by
    rw [ae_iff]
    have hsub : {x : ℝ | ¬ 0 < x} ⊆ (Ioi (0 : ℝ))ᶜ := fun x hx => hx
    refine measure_mono_null hsub ?_
    unfold ouMeasure
    rw [withDensity_apply _ measurableSet_Ioi.compl, Measure.restrict_restrict measurableSet_Ioi.compl,
      compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]
  filter_upwards [hsupp] with x hx
  dsimp only [fm]; rw [ite_eq_left hx]

private lemma toH2_norm_le_of_poly_bound {a M : ℝ} (ha1 : 1 ≤ a) (hM : 0 ≤ M) (m : ℕ)
    {u v : ℝ → ℝ} (hu_m : Measurable u) (hv_m : Measurable v)
    (hbd : ∀ x ≥ 0, |u x| + |v x| ≤ M * (1 + x) ^ m) :
    ‖toH2 a u v‖ ≤ M * √(∫ x in Ioi (0 : ℝ), (1 + x) ^ ((2 * m : ℕ) : ℝ) * gw 1 x) := by
  have ha0 : 0 < a := by linarith only [ha1]
  have hmemU := memLp_ouMeasure_of_poly_bound ha0 m hu_m fun x hx => by
    linarith only [hbd x hx, abs_nonneg (v x)]
  have hmemV := memLp_ouMeasure_of_poly_bound ha0 m hv_m fun x hx => by
    linarith only [hbd x hx, abs_nonneg (u x)]
  have hx2 := x2Norm_le_of_poly_bound ha1 hM m hu_m hv_m hbd
  have hle : ‖toH2 a u v‖ ≤ x2Norm a u v := by
    unfold toH2; rw [Prod.norm_def, max_le_iff]
    have hsq : ∀ (f : ℝ → ℝ) (hm : MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a)),
        ‖R10.toLpOU a (fun x => (f x : ℂ))‖ ^ 2 = ∫ x in Ioi (0 : ℝ), f x ^ 2 * gw a x := fun f hm => by
      rw [norm_sq_eq_integral, integral_ouMeasure a]
      have hae : (R10.toLpOU a (fun x => (f x : ℂ)) : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (f x : ℂ)) := by
        rw [R10.toLpOU_eq_of_memLp hm]; exact hm.coeFn_toLp
      refine setIntegral_congr_ae measurableSet_Ioi ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp (ouMeasure_ac a hae)] with x hx hxi
      have hgw : ouW a x = gw a x := by unfold ouW gw; ring_nf
      rw [smul_eq_mul, hx hxi, Complex.norm_real, Real.norm_eq_abs, sq_abs, hgw, mul_comm]
    have h1i := integrableOn_sq_mul_gw_of_memLp hmemU
    have h2i := integrableOn_sq_mul_gw_of_memLp hmemV
    have hadd_i : IntegrableOn (fun x => (u x ^ 2 + v x ^ 2) * gw a x) (Ioi (0 : ℝ)) := by
      have hadd : (fun x => (u x ^ 2 + v x ^ 2) * gw a x) =
          fun x => u x ^ 2 * gw a x + v x ^ 2 * gw a x := by funext x; ring
      rw [hadd]; exact h1i.add h2i
    unfold x2Norm
    refine ⟨?_, ?_⟩
    · rw [← Real.sqrt_sq (norm_nonneg _), hsq u hmemU]
      exact Real.sqrt_le_sqrt (setIntegral_mono_on h1i hadd_i measurableSet_Ioi fun x _ => by
        have := gw_pos a x; nlinarith only [sq_nonneg (v x), this])
    · rw [← Real.sqrt_sq (norm_nonneg _), hsq v hmemV]
      exact Real.sqrt_le_sqrt (setIntegral_mono_on h2i hadd_i measurableSet_Ioi fun x _ => by
        have := gw_pos a x; nlinarith only [sq_nonneg (u x), this])
  exact hle.trans hx2

private lemma augYNorm_zero_eq {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (M : ℝ) :
    S.augYNorm M 0 = 0 := by
  unfold FiveModeData.augYNorm R10.y0C2Norm
  dsimp only
  have hy0_0 : R10.y0Norm D.ha D.prof (refP ν β) M (0 : H2Space a) = 0 := by
    refine le_antisymm ?_ ?_
    · have hsm := R10.y0Norm_smul_le (Pr := D.prof) (P := refP ν β) (M := M) S.hP_pos (0 : ℂ)
        (R10.pairFormDomain.zero (ha := D.ha))
      simpa using hsm
    · unfold R10.y0Norm
      exact add_nonneg (R10.stripSup_nonneg D.ha (refP ν β) M 0)
        (mul_nonneg (Real.rpow_nonneg D.ha.le _) (norm_nonneg _))
  simp [hy0_0]

private lemma augYNorm_finset_sum_le {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (M : ℝ) {ι : Type*} [DecidableEq ι]
    (F : Finset ι) (v : ι → AugSpace a)
    (hv : ∀ i ∈ F, R10.pairFormDomain D.ha (v i).1) :
    R10.pairFormDomain D.ha (∑ i ∈ F, v i).1 ∧
    S.augYNorm M (∑ i ∈ F, v i) ≤ ∑ i ∈ F, S.augYNorm M (v i) := by
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨R10.pairFormDomain.zero D.ha, (augYNorm_zero_eq S M).le⟩
  | @insert k s hks ih =>
    have hk := hv k (Finset.mem_insert_self k s)
    have hs : ∀ i ∈ s, R10.pairFormDomain D.ha (v i).1 :=
      fun i hi => hv i (Finset.mem_insert_of_mem hi)
    obtain ⟨hdom_s, hbd_s⟩ := ih hs
    simp only [Finset.sum_insert hks]
    exact ⟨hk.add hdom_s, (augYNorm_add_le S M hk hdom_s).trans (add_le_add le_rfl hbd_s)⟩

/-! ### 2. Exact 16-row decomposition & uniform `X²`-norm bound for `(HJ t, 0)` -/

private def fin9 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 : α) : Fin 9 → α
  | ⟨0, _⟩ => x0 | ⟨1, _⟩ => x1 | ⟨2, _⟩ => x2 | ⟨3, _⟩ => x3 | ⟨4, _⟩ => x4
  | ⟨5, _⟩ => x5 | ⟨6, _⟩ => x6 | ⟨7, _⟩ => x7 | ⟨_, _⟩ => x8

private def fin16 {α : Type*}
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : α) : Fin 16 → α
  | ⟨0, _⟩ => x0 | ⟨1, _⟩ => x1 | ⟨2, _⟩ => x2 | ⟨3, _⟩ => x3 | ⟨4, _⟩ => x4
  | ⟨5, _⟩ => x5 | ⟨6, _⟩ => x6 | ⟨7, _⟩ => x7 | ⟨8, _⟩ => x8 | ⟨9, _⟩ => x9
  | ⟨10, _⟩ => x10 | ⟨11, _⟩ => x11 | ⟨12, _⟩ => x12 | ⟨13, _⟩ => x13
  | ⟨14, _⟩ => x14 | ⟨_, _⟩ => x15

private lemma sum_fin9 {M : Type*} [AddCommMonoid M] (f : Fin 9 → M) :
    (∑ k : Fin 9, f k) = f ⟨0, by decide⟩ + (f ⟨1, by decide⟩ + (f ⟨2, by decide⟩ +
      (f ⟨3, by decide⟩ + (f ⟨4, by decide⟩ + (f ⟨5, by decide⟩ +
      (f ⟨6, by decide⟩ + (f ⟨7, by decide⟩ + f ⟨8, by decide⟩))))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; rfl

private lemma sum_fin16 {M : Type*} [AddCommMonoid M] (f : Fin 16 → M) :
    (∑ k : Fin 16, f k) = f ⟨0, by decide⟩ + (f ⟨1, by decide⟩ + (f ⟨2, by decide⟩ +
      (f ⟨3, by decide⟩ + (f ⟨4, by decide⟩ + (f ⟨5, by decide⟩ + (f ⟨6, by decide⟩ +
      (f ⟨7, by decide⟩ + (f ⟨8, by decide⟩ + (f ⟨9, by decide⟩ + (f ⟨10, by decide⟩ +
      (f ⟨11, by decide⟩ + (f ⟨12, by decide⟩ + (f ⟨13, by decide⟩ +
      (f ⟨14, by decide⟩ + f ⟨15, by decide⟩)))))))))))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; rfl

private lemma ring_c1u_inv (J da dμ dE dEf dWu Wu Wv : ℝ) :
    da * (dWu / J) + dμ * (Wu / J) - (dE * (Wu / J) + dEf * (Wv / J)) =
      J⁻¹ * (da * dWu + dμ * Wu - (dE * Wu + dEf * Wv)) := by ring

private lemma ring_c1v_inv (J νi da dE dEf dWv Wu Wv : ℝ) :
    da * (dWv / J) + νi * (dE * (Wu / J) + dEf * (Wv / J)) =
      J⁻¹ * (da * dWv + νi * (dE * Wu + dEf * Wv)) := by ring

private lemma ring_fac8 (J q b1 b2 c1 c2 c3 c4 c5 : ℝ) :
    J⁻¹ * (q - b1 - b2) + (J⁻¹ * c1 + c2 / J + J⁻¹ * c3 - c4 / J - c5 / J) =
      J⁻¹ * (q - b1 - b2 + c1 + c2 + c3 - c4 - c5) := by ring

private lemma ring16_split (J q0 q1 q2 q3 q4 q5 q6 q7 q8 b1 b2 c1 c2 c3 c4 c5 : ℝ) :
    J⁻¹ * (q0 + (q1 + (q2 + (q3 + (q4 + (q5 + (q6 + (q7 + q8))))))) - b1 - b2) +
      (c1 + c2 / J + J⁻¹ * c3 - c4 / J - c5 / J) =
    J⁻¹ * q0 + (J⁻¹ * q1 + (J⁻¹ * q2 + (J⁻¹ * q3 + (J⁻¹ * q4 + (J⁻¹ * q5 + (J⁻¹ * q6 +
      (J⁻¹ * q7 + (J⁻¹ * q8 + (J⁻¹ * -b1 + (J⁻¹ * -b2 + (c1 + (J⁻¹ * c2 +
      (J⁻¹ * c3 + (J⁻¹ * -c4 + J⁻¹ * -c5)))))))))))))) := by ring

private noncomputable def interiorHJRows {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartTraj) (s₀ S s : ℝ) (hβs : βmin ≤ y.β s) (k : Fin 16) :
    ℝ → AugSpace (refA ν (y.β s)) :=
  let as := refA ν (y.β s)
  let μs := refMu ν (y.β s)
  let Es := profEvalE ν (y.β s)
  let fs := profF ν (y.β s)
  let Ss := PF.five (y.β s) hβs
  let Js := y.factorJ ν ρ s₀ s
  fin16
    (projRowKernel PF ρ y s₀ s hβs
      (fun t x => y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVu ν ρ χ F) x)
      (fun t x => y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVv ν ρ χ T) x))
    (projRowKernel PF ρ y s₀ s hβs
      (fun t x => nonlinExpU ν ρ χ F T (y.state t) x)
      (fun t x => nonlinExpV ν ρ χ F T (y.state t) x))
    (projRowKernel PF ρ y s₀ s hβs
      (fun t x => annDiffU ν ρ χ F T (y.state t) x)
      (fun t x => annDiffV ν ρ χ F T (y.state t) x))
    (projRowKernel PF ρ y s₀ s hβs
      (fun t x => (y.state t).speedE ν ρ * (refF0U ν (y.β t) x - refSdotU ν (y.β t) x))
      (fun t x => -((y.state t).speedE ν ρ * refSdotV ν (y.β t) x)))
    (projRowKernel PF ρ y s₀ s hβs
      (fun t x => -((y.state t).mu ν * (y.state t).cutVu ν ρ χ F x))
      (fun _ _ => 0))
    (projRowKernel PF ρ y s₀ s hβs
      (fun _ _ => 0)
      (fun t x => (y.state t).eps ν ρ * (y.state t).yh ν x))
    (projRowKernel PF ρ y s₀ s hβs
      (fun t x => (y.state t).b * (y.state t).speedE ν ρ * refFaDotU ν (y.β t) x)
      (fun t x => (y.state t).b * (y.state t).speedE ν ρ * refFaDotV ν (y.β t) x))
    (projRowKernel PF ρ y s₀ s hβs
      (fun t x => (y.state t).b * (2 * derivWithin y.h (Icc s₀ S) t - (y.state t).eps ν ρ) * refFaU ν (y.β t) x)
      (fun t x => (y.state t).b * (2 * derivWithin y.h (Icc s₀ S) t - (y.state t).eps ν ρ) * refFaV ν (y.β t) x))
    (projRowKernel PF ρ y s₀ s hβs
      (fun t x => y.cutResU' ν ρ χ F T (Icc s₀ S) t x)
      (fun t x => y.cutResV' ν ρ χ F T (Icc s₀ S) t x))
    (rawRowKernel PF ρ y s₀ s hβs
      (fun t x => if ht : βmin ≤ y.β t then
        -((y.state t).speedE ν ρ * ∑ i ∈ centralModes,
          psiDotFn PF (y.β t) i ((y.state t).remRu PF ρ χ F T ht) ((y.state t).remRv PF ρ χ F T ht) *
          (PF.five (y.β t) ht).phiU i x) else 0)
      (fun t x => if ht : βmin ≤ y.β t then
        -((y.state t).speedE ν ρ * ∑ i ∈ centralModes,
          psiDotFn PF (y.β t) i ((y.state t).remRu PF ρ χ F T ht) ((y.state t).remRv PF ρ χ F T ht) *
          (PF.five (y.β t) ht).phiV i x) else 0))
    (rawRowKernel PF ρ y s₀ s hβs
      (fun t x => if ht : βmin ≤ y.β t then
        -((y.state t).speedE ν ρ * ∑ i ∈ centralModes,
          (y.state t).modeQ PF ρ χ F T ht i * projPhiDotU PF (y.β t) ht i x) else 0)
      (fun t x => if ht : βmin ≤ y.β t then
        -((y.state t).speedE ν ρ * ∑ i ∈ centralModes,
          (y.state t).modeQ PF ρ χ F T ht i * projPhiDotV PF (y.β t) ht i x) else 0))
    (fun t =>
      if ht : βmin ≤ y.β t then
        let at' := refA ν (y.β t)
        let μt := refMu ν (y.β t)
        let Et := profEvalE ν (y.β t)
        let ft := profF ν (y.β t)
        let barWu := fun z => (y.state t).filtWu PF ρ χ F T ht z / y.factorJ ν ρ s₀ t
        let barWv := fun z => (y.state t).filtWv PF ρ χ F T ht z / y.factorJ ν ρ s₀ t
        let dU := fun x => (at' - as) * dilOp barWu x + (μt - μs) * barWu x -
          ((Et x - Es x) * barWu x + (Et x * ft x - Es x * fs x) * barWv x)
        let dV := fun x => (at' - as) * dilOp barWv x +
          ν⁻¹ * ((Et x - Es x) * barWu x + (Et x * ft x - Es x * fs x) * barWv x)
        ((Js : ℝ) : ℂ) • Ss.splitKernel (s - t)
          ((R10.toLpOU as (fun x => (dU x : ℂ)), R10.toLpOU as (fun x => (dV x : ℂ))), 0)
      else 0)
    (rawRowKernel PF ρ y s₀ s hβs
      (fun t x => y.k t * (2 * refA ν (y.β t) * refFaU ν (y.β t) x + 2 * refMu ν (y.β t) * refF0U ν (y.β t) x -
        2 * as * refFaU ν (y.β s) x - 2 * μs * refF0U ν (y.β s) x))
      (fun t x => y.k t * (2 * refA ν (y.β t) * refFaV ν (y.β t) x - 2 * as * refFaV ν (y.β s) x)))
    (rawRowKernel PF ρ y s₀ s hβs
      (fun t x => if ht : βmin ≤ y.β t then
        ∑ i ∈ centralModes, (Ss.eig i + as) *
          Ss.psiFn i
            (fun z => (y.state t).remRu PF ρ χ F T ht z - y.k t * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
            (fun z => (y.state t).remRv PF ρ χ F T ht z - y.k t * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) *
          Ss.phiU i x else 0)
      (fun t x => if ht : βmin ≤ y.β t then
        ∑ i ∈ centralModes, (Ss.eig i + as) *
          Ss.psiFn i
            (fun z => (y.state t).remRu PF ρ χ F T ht z - y.k t * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
            (fun z => (y.state t).remRv PF ρ χ F T ht z - y.k t * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) *
          Ss.phiV i x else 0))
    (rawRowKernel PF ρ y s₀ s hβs
      (fun t x => -(y.k t * (y.state t).speedE ν ρ * refFaDotU ν (y.β t) x))
      (fun t x => -(y.k t * (y.state t).speedE ν ρ * refFaDotV ν (y.β t) x)))
    (rawRowKernel PF ρ y s₀ s hβs
      (fun t x => -((derivWithin y.k (Icc s₀ S) t - (y.state t).eps ν ρ * y.k t) *
        (refFaU ν (y.β t) x - refFaU ν (y.β s) x)))
      (fun t x => -((derivWithin y.k (Icc s₀ S) t - (y.state t).eps ν ρ * y.k t) *
        (refFaV ν (y.β t) x - refFaV ν (y.β s) x))))
    k

private noncomputable def interiorGroupAU (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartTraj) (s₀ S : ℝ) : Fin 9 → ℝ → ℝ → ℝ := fin9
  (fun t x => y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVu ν ρ χ F) x)
  (fun t x => nonlinExpU ν ρ χ F T (y.state t) x)
  (fun t x => annDiffU ν ρ χ F T (y.state t) x)
  (fun t x => (y.state t).speedE ν ρ * (refF0U ν (y.β t) x - refSdotU ν (y.β t) x))
  (fun t x => -((y.state t).mu ν * (y.state t).cutVu ν ρ χ F x))
  (fun _ _ => 0)
  (fun t x => (y.state t).b * (y.state t).speedE ν ρ * refFaDotU ν (y.β t) x)
  (fun t x => (y.state t).b * (2 * derivWithin y.h (Icc s₀ S) t - (y.state t).eps ν ρ) * refFaU ν (y.β t) x)
  (fun t x => y.cutResU' ν ρ χ F T (Icc s₀ S) t x)

private noncomputable def interiorGroupAV (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartTraj) (s₀ S : ℝ) : Fin 9 → ℝ → ℝ → ℝ := fin9
  (fun t x => y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVv ν ρ χ T) x)
  (fun t x => nonlinExpV ν ρ χ F T (y.state t) x)
  (fun t x => annDiffV ν ρ χ F T (y.state t) x)
  (fun t x => -((y.state t).speedE ν ρ * refSdotV ν (y.β t) x))
  (fun _ _ => 0)
  (fun t x => (y.state t).eps ν ρ * (y.state t).yh ν x)
  (fun t x => (y.state t).b * (y.state t).speedE ν ρ * refFaDotV ν (y.β t) x)
  (fun t x => (y.state t).b * (2 * derivWithin y.h (Icc s₀ S) t - (y.state t).eps ν ρ) * refFaV ν (y.β t) x)
  (fun t x => y.cutResV' ν ρ χ F T (Icc s₀ S) t x)

set_option maxHeartbeats 1600000 in
/-- **Group A decomposition, `0 < x`-masked joint measurability, uniform polynomial envelope,
and `L²(ouMeasure a)` membership** for the 9 pieces of `sourceGU_u'/v'`. -/
private lemma interior_groupA_facts {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (C : CutsData) {χ : ℝ → ℝ}
    (hThm : Dyn.VI.trajsourcev6_theorem_gen_statement PF ρ C)
    (hpinned : filteredprepv6_pinned_statement' PF C)
    (hcols : filteredprepv6_columns_statement' PF C)
    (hraw : filteredprepv6_rawreserve_statement' PF ρ C χ)
    (hcompat : filteredprepv6_compatibility_statement' PF ρ C χ)
    (hC1 : Need.mode_classical_C1 PF)
    (hcr : Need.central_row_bounds PF)
    (hP34 : Need.interior_parts34 PF C)
    (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹) (hχ : IsPhysCutoff C.R χ)
    (M₀ Ng Nδ Nn Ncut : PosPoly) (mcut : ℕ) (Cstar S0 Ccap H' : ℝ) (tp : CoarseTubeParams)
    (hCstar : 0 < Cstar) (hS0 : 4 ≤ S0) (hCcap : 0 < Ccap) (hH' : 0 < H') :
    ∃ βstar : ℝ, βmin ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ S →
        ExactGaugeH3 PF ρ χ F T y s₀ S →
        CoarseTube' PF ρ C χ M₀ tp F T y s₀ S →
        (∀ s ∈ Icc s₀ S,
          prepFnNorm ((y.state s).a ν) ((y.state s).P ν) C.H C.Jsp C.Kin
            (y.cutResU' ν ρ χ F T (Icc s₀ S) s) (y.cutResV' ν ρ χ F T (Icc s₀ S) s) ≤
            ((y.state s).P ν) ^ (-H') ∧
          ∀ x ≥ 0,
            |y.cutResU' ν ρ χ F T (Icc s₀ S) s x| + |y.cutResV' ν ρ χ F T (Icc s₀ S) s x| ≤
              Ncut.eval ((y.state s).a ν) * ((y.state s).P ν) ^ 4 * (1 + x) ^ mcut) →
        let gU := interiorGroupAU ν ρ χ F T y s₀ S
        let gV := interiorGroupAV ν ρ χ F T y s₀ S
        (∀ t ∈ Icc s₀ S, ∀ x : ℝ,
          y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t x = ∑ k : Fin 9, gU k t x ∧
          y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t x = ∑ k : Fin 9, gV k t x) ∧
        ∃ C_A : ℝ, 0 ≤ C_A ∧
          (∀ k : Fin 9,
            Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S ∧ 0 < x then gU k t x else 0) ∧
            Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S ∧ 0 < x then gV k t x else 0) ∧
            (∀ t ∈ Icc s₀ S, ∀ x ≥ 0, |gU k t x| + |gV k t x| ≤ C_A * (1 + x) ^ max mcut 4)) ∧
          (∀ k : Fin 9, ∀ t ∈ Icc s₀ S, ∀ a > 0,
            MemLp (fun x => (gU k t x : ℂ)) 2 (ouMeasure a) ∧
            MemLp (fun x => (gV k t x : ℂ)) 2 (ouMeasure a)) := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  have hν0 : 0 < ν := by linarith only [PF.hν1]
  have hp1 : 1 < pExp ρ := Dyn.V.one_lt_pExp_of_ge_two hρ
  have hKp0 : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
  have hpinned' := hpinned; obtain ⟨Npin, βpin, hβpin_min, hpin⟩ := hpinned'
  obtain ⟨_, hpin0⟩ := hpin 0
  have hcols' := hcols; obtain ⟨Ncol, βcol, _, hcol⟩ := hcols'
  have hraw' := hraw; obtain ⟨Nraw, βraw, _, hraw_bd⟩ := hraw' hχ M₀ Ng Nδ Nn Cstar S0 Ccap hCstar hS0 hCcap
  obtain ⟨_, _, Nburn, βap, _, _, _, hap_q⟩ :=
    fimiv7_allpairinterface_of PF ρ C χ hThm hχ M₀ Ng Nδ Nn Cstar S0 Ccap hCstar hS0 hCcap
  obtain ⟨_, hap0⟩ := hap_q 0
  obtain ⟨_, Nb, _, Nς, hph_0⟩ := fimiv7_phase_of PF ρ C χ hpinned hcols hraw hcompat hC1 hcr hχ
  obtain ⟨_, βph, _, _, hph_dyn⟩ := hph_0 M₀ Ng Nδ Nn Cstar S0 Ccap tp hCstar hS0 hCcap
  obtain ⟨βann, _, hann⟩ := annDiff_prep_and_env PF.hν1 PF.hν2 hρ C hχ M₀ Ng Nδ Nn hCstar hS0 hCcap hH'
  obtain ⟨Nprof, βp32, _, hp32⟩ := fimiv7_P32_profiles_proved PF.hν1 PF.hν2 C
  have hP34' := hP34; obtain ⟨N34, _, β34, _, _, _, _, h34_g, _, _, _, _⟩ := hP34'
  obtain ⟨βreg, _, _, hreg⟩ :=
    interior_regularity_and_meas PF C hχ hP34 hcols hraw M₀ Ng Nδ Nn Cstar S0 Ccap tp hCstar hS0 hCcap
  obtain ⟨_, βsc, _, _, hsc⟩ :=
    interior_scale_dominance PF.hν1 PF.hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨βhh1, _, hh1⟩ := Dyn.V.posPoly_refA_mul_rpow_neg_le (Ng.mul M₀) (r := pExp ρ - 1) (by linarith only [hp1]) one_pos
  obtain ⟨βEF, _, hEF⟩ := profEvalE_and_profF_global_upper
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  obtain ⟨βC, hC⟩ := fixedCut_C1 canonColdFamily
  set βstar : ℝ :=
    max (max (max (max βpin βcol) (max βraw βap)) (max (max βph βann) (max βp32 β34)))
      (max (max (max βreg βsc) (max βhh1 βEF)) (max (max βF βC) 16))
  have hβstar_min : βmin ≤ βstar :=
    hβpin_min.trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))))
  refine ⟨βstar, hβstar_min, fun F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβ₀ hH1 hH2 hH3 hTube hcut => ?_⟩
  have hβ_ge : ∀ t ∈ Icc s₀ S, βstar ≤ y.β t := fun t ht =>
    hβ₀.trans (chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 ht)
  have hβ_min : ∀ t ∈ Icc s₀ S, βmin ≤ y.β t := fun t ht => hβstar_min.trans (hβ_ge t ht)
  have hβ_pin : ∀ t ∈ Icc s₀ S, βpin ≤ y.β t := fun t ht =>
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
  have hβ_col : ∀ t ∈ Icc s₀ S, βcol ≤ y.β t := fun t ht =>
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
  have hβ_raw : βraw ≤ y.β s₀ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀)))
  have hβ_ap : βap ≤ y.β s₀ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀)))
  have hβ_ph : βph ≤ y.β s₀ :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀)))
  have hβ_ann : βann ≤ y.β s₀ :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀)))
  have hβ_p32 : ∀ t ∈ Icc s₀ S, βp32 ≤ y.β t := fun t ht =>
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
  have hβ_34 : ∀ t ∈ Icc s₀ S, β34 ≤ y.β t := fun t ht =>
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
  have hβ_reg : ∀ t ∈ Icc s₀ S, βreg ≤ y.β t := fun t ht =>
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))
  have hβ_sc : βsc ≤ y.β s₀ :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ₀)))
  have hβ_hh1 : ∀ t ∈ Icc s₀ S, βhh1 ≤ y.β t := fun t ht =>
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))
  have hβ_EF : ∀ t ∈ Icc s₀ S, βEF ≤ y.β t := fun t ht =>
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))
  have hβ_F : ∀ t ∈ Icc s₀ S, βF ≤ y.β t := fun t ht =>
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))
  have hβ_C : ∀ t ∈ Icc s₀ S, βC ≤ y.β t := fun t ht =>
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))
  have hβ_16 : ∀ t ∈ Icc s₀ S, 16 ≤ y.β t := fun t ht =>
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))
  have hreg_all := hreg F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβ_reg hH1 hH2 hH3 hTube
  have hsc_all := hsc y s₀ S hctx.toChartPathCtx hβ_sc hH1
  have hraw_all := hraw_bd F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβ_raw hβ_min hH1 hH2
  have hap_all := hap0 F₀ T₀ F T τmax y s₀ S hctx hβ_ap hβ_min hH1 hH2
  have hph_all := hph_dyn F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβ_ph hβ_min hH1 hH2 hH3 hTube
  have hann_all := hann F₀ T₀ F T τmax y s₀ S hctx hβ_ann hH1 hH2
  have hca : ContinuousOn (fun t => refA ν (y.β t)) (Icc s₀ S) := fun t ht => by
    obtain ⟨_, _, _, _, da, _, _, _, _, _, _, _, _⟩ := hC (y.β t) (hβ_C t ht) ν hν
    exact da.continuousAt.comp_continuousWithinAt (hctx.cont_β t ht)
  have hcμ : ContinuousOn (fun t => refMu ν (y.β t)) (Icc s₀ S) := fun t ht => by
    obtain ⟨_, _, _, _, _, _, _, _, _, dμ, _, _, _⟩ := hC (y.β t) (hβ_C t ht) ν hν
    exact dμ.continuousAt.comp_continuousWithinAt (hctx.cont_β t ht)
  have hcP : ContinuousOn (fun t => refP ν (y.β t)) (Icc s₀ S) := fun t ht => by
    obtain ⟨_, hPd, _⟩ := (hF (y.β t) (hβ_F t ht) ν hν).2.2.2.2.2.2.2.2.2.2
    exact hPd.continuousAt.comp_continuousWithinAt (hctx.cont_β t ht)
  have hmaj_cont : ContinuousOn (fun t => y.β t + refA ν (y.β t) + refP ν (y.β t) + refMu ν (y.β t)) (Icc s₀ S) :=
    ((hctx.cont_β.add hca).add hcP).add hcμ
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hmaj_cont
  set U : ℝ := max 1 M0
  have hU1 : 1 ≤ U := le_max_left 1 M0
  have hU0 : 0 < U := by linarith only [hU1]
  have hU_t : ∀ t ∈ Icc s₀ S, y.β t ≤ U ∧ refA ν (y.β t) ≤ U ∧ refP ν (y.β t) ≤ U ∧ refMu ν (y.β t) ≤ U := fun t ht => by
    have hFt := hF (y.β t) (hβ_F t ht) ν hν
    have hβt0 : 0 < y.β t := by linarith only [hβ_16 t ht]
    have hat0 : 0 < refA ν (y.β t) := by linarith only [hFt.1]
    have hPt0 : 0 < refP ν (y.β t) := by linarith only [hFt.2.2.2.1]
    have hμt0 : 0 < refMu ν (y.β t) := hFt.2.2.2.2.2.2.2.1
    have hbd : y.β t + refA ν (y.β t) + refP ν (y.β t) + refMu ν (y.β t) ≤ U :=
      ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM0 t ht)).trans (le_max_right 1 M0)
    exact ⟨by linarith only [hbd, hat0, hPt0, hμt0], by linarith only [hbd, hβt0, hPt0, hμt0],
      by linarith only [hbd, hβt0, hat0, hμt0], by linarith only [hbd, hβt0, hat0, hPt0]⟩
  have hbhc1 : ∀ t ∈ Icc s₀ S, |(y.state t).b| + |y.h t| + |y.cVelOn ν (Icc s₀ S) t| ≤ 1 := fun t ht => by
    have h1 := hh1 ν hν (y.β t) (hβ_hh1 t ht)
    rw [PosPoly.eval_mul, show -(pExp ρ - 1) = 1 - pExp ρ by ring] at h1
    have h2 := (hH1 t ht).2.2.2.2
    change |(y.state t).b| + |y.h t| + |y.cVelOn ν (Icc s₀ S) t| ≤
      Ng.eval (refA ν (y.β t)) * (M₀.eval (refA ν (y.β t)) * (y.β t) ^ (1 - pExp ρ)) at h2
    linarith only [h1, h2]
  have hm_mask : ∀ (f : ℝ → ℝ → ℝ), Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then f t x else 0) →
      Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S ∧ 0 < x then f t x else 0) := fun f hf => by
    have heq : (Function.uncurry fun t x => if t ∈ Icc s₀ S ∧ 0 < x then f t x else 0) =
        (univ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry fun t x => if t ∈ Icc s₀ S then f t x else 0) := by
      ext ⟨t, x⟩; by_cases hx : 0 < x
      · have hmem : (t, x) ∈ (univ : Set ℝ) ×ˢ Ioi (0 : ℝ) := ⟨mem_univ t, hx⟩
        by_cases ht : t ∈ Icc s₀ S
        · simp only [Function.uncurry, Set.indicator_of_mem hmem, ite_eq_left (And.intro ht hx), ite_eq_left ht]
        · simp only [Function.uncurry, Set.indicator_of_mem hmem, ite_eq_right (fun h : t ∈ Icc s₀ S ∧ 0 < x => ht h.1), ite_eq_right ht]
      · have hnmem : (t, x) ∉ (univ : Set ℝ) ×ˢ Ioi (0 : ℝ) := fun h => hx h.2
        simp only [Function.uncurry, Set.indicator_of_notMem hnmem, ite_eq_right (fun h : t ∈ Icc s₀ S ∧ 0 < x => hx h.2)]
    rw [heq]; exact hf.indicator (MeasurableSet.univ.prod measurableSet_Ioi)
  set mA : ℕ := max mcut 4
  have hmA4 : 4 ≤ mA := le_max_right mcut 4
  have hmA_cut : mcut ≤ mA := le_max_left mcut 4
  let gU := interiorGroupAU ν ρ χ F T y s₀ S
  let gV := interiorGroupAV ν ρ χ F T y s₀ S
  have hgu_sum : ∀ t ∈ Icc s₀ S, ∀ x : ℝ,
      y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t x = ∑ k : Fin 9, gU k t x ∧
      y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t x = ∑ k : Fin 9, gV k t x := fun t _ x => by
    have hnl := nonlinExpOnly_add_lawRemLh_eq_nonlinExp_add_annDiff ν ρ χ F T (y.state t) x
    simp only [state_β_eq] at hnl
    rw [sum_fin9, sum_fin9]
    simp only [gU, gV, interiorGroupAU, interiorGroupAV, fin9]
    constructor
    · unfold ChartTraj.sourceGU_u'; dsimp only; rw [hnl.1]; ring
    · unfold ChartTraj.sourceGU_v'; dsimp only; rw [hnl.2]; ring
  set C_A : ℝ :=
    (tp.CD.eval U * U + tp.Qstar.eval U * U * Npin.eval U) +
    ((1 + ν⁻¹) * Real.exp 5 * U * Nburn.eval U * (1 + ((ρ : ℝ) * C.Kplus) ^ pExp ρ) * U ^ 2) +
    1 +
    (Ng.eval U * Nprof.eval U * U ^ 2) +
    (U * Nraw.eval U * U) +
    (Nprof.eval U * U ^ 2) +
    (Ng.eval U * N34.eval U * U ^ 2) +
    ((2 * Nς.eval U * (tp.CZ.eval U + tp.K.eval U + Nb.eval U * tp.Qstar.eval U + tp.CD.eval U + 1) + 1) * Ncol.eval U * U) +
    (Ncut.eval U * U ^ 4)
  have hCA_nn : 0 ≤ C_A := by
    have := tp.CD.eval_nonneg hU0.le; have := tp.Qstar.eval_nonneg hU0.le; have := Npin.eval_nonneg hU0.le
    have := Nburn.eval_nonneg hU0.le; have := Ng.eval_nonneg hU0.le; have := Nprof.eval_nonneg hU0.le
    have := Nraw.eval_nonneg hU0.le; have := N34.eval_nonneg hU0.le; have := Nς.eval_nonneg hU0.le
    have := tp.CZ.eval_nonneg hU0.le; have := tp.K.eval_nonneg hU0.le; have := Nb.eval_nonneg hU0.le
    have := Ncol.eval_nonneg hU0.le; have := Ncut.eval_nonneg hU0.le
    have : (0 : ℝ) ≤ ((ρ : ℝ) * C.Kplus) ^ pExp ρ := Real.rpow_nonneg (by positivity) _
    positivity
  have hA_meas_bd : ∀ k : Fin 9,
      Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S ∧ 0 < x then gU k t x else 0) ∧
      Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S ∧ 0 < x then gV k t x else 0) ∧
      (∀ t ∈ Icc s₀ S, ∀ x ≥ 0, |gU k t x| + |gV k t x| ≤ C_A * (1 + x) ^ mA) := by
    have hpow_le : ∀ {d : ℕ} {x : ℝ}, d ≤ mA → 0 ≤ x → (1 + x) ^ d ≤ (1 + x) ^ mA := fun hd hx =>
      pow_le_pow_right₀ (by linarith only [hx]) hd
    have hpoly_U : ∀ (P : PosPoly) {t : ℝ}, t ∈ Icc s₀ S → P.eval (refA ν (y.β t)) ≤ P.eval U := fun P {t} ht =>
      P.eval_mono (by linarith only [(hF (y.β t) (hβ_F t ht) ν hν).1]) (hU_t t ht).2.1
    have hCA_sub : ∀ {c : ℝ},
        (c = tp.CD.eval U * U + tp.Qstar.eval U * U * Npin.eval U ∨
         c = (1 + ν⁻¹) * Real.exp 5 * U * Nburn.eval U * (1 + ((ρ : ℝ) * C.Kplus) ^ pExp ρ) * U ^ 2 ∨
         c = 1 ∨
         c = Ng.eval U * Nprof.eval U * U ^ 2 ∨
         c = U * Nraw.eval U * U ∨
         c = Nprof.eval U * U ^ 2 ∨
         c = Ng.eval U * N34.eval U * U ^ 2 ∨
         c = (2 * Nς.eval U * (tp.CZ.eval U + tp.K.eval U + Nb.eval U * tp.Qstar.eval U + tp.CD.eval U + 1) + 1) * Ncol.eval U * U ∨
         c = Ncut.eval U * U ^ 4) → c ≤ C_A := by
      have h1 : 0 ≤ tp.CD.eval U * U + tp.Qstar.eval U * U * Npin.eval U := by
        have := tp.CD.eval_nonneg hU0.le; have := tp.Qstar.eval_nonneg hU0.le; have := Npin.eval_nonneg hU0.le; positivity
      have h2 : 0 ≤ (1 + ν⁻¹) * Real.exp 5 * U * Nburn.eval U * (1 + ((ρ : ℝ) * C.Kplus) ^ pExp ρ) * U ^ 2 := by
        have := Nburn.eval_nonneg hU0.le
        have : (0 : ℝ) ≤ ((ρ : ℝ) * C.Kplus) ^ pExp ρ := Real.rpow_nonneg (by positivity) _
        positivity
      have h4 : 0 ≤ Ng.eval U * Nprof.eval U * U ^ 2 := by have := Ng.eval_nonneg hU0.le; have := Nprof.eval_nonneg hU0.le; positivity
      have h5 : 0 ≤ U * Nraw.eval U * U := by have := Nraw.eval_nonneg hU0.le; positivity
      have h6 : 0 ≤ Nprof.eval U * U ^ 2 := by have := Nprof.eval_nonneg hU0.le; positivity
      have h7 : 0 ≤ Ng.eval U * N34.eval U * U ^ 2 := by have := Ng.eval_nonneg hU0.le; have := N34.eval_nonneg hU0.le; positivity
      have h8 : 0 ≤ (2 * Nς.eval U * (tp.CZ.eval U + tp.K.eval U + Nb.eval U * tp.Qstar.eval U + tp.CD.eval U + 1) + 1) * Ncol.eval U * U := by
        have := Nς.eval_nonneg hU0.le; have := tp.CZ.eval_nonneg hU0.le; have := tp.K.eval_nonneg hU0.le
        have := Nb.eval_nonneg hU0.le; have := tp.Qstar.eval_nonneg hU0.le; have := tp.CD.eval_nonneg hU0.le; have := Ncol.eval_nonneg hU0.le; positivity
      have h9 : 0 ≤ Ncut.eval U * U ^ 4 := by have := Ncut.eval_nonneg hU0.le; positivity
      intro c hc; dsimp only [C_A]
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith only [h1, h2, h4, h5, h6, h7, h8, h9]
    intro k; fin_cases k <;> simp only [gU, gV, interiorGroupAU, interiorGroupAV, fin9]
    · -- k = 0 (A1: `c * D V`)
      refine ⟨?_, ?_, fun t ht x hx => ?_⟩
      · have heq : (Function.uncurry fun t x => if t ∈ Icc s₀ S ∧ 0 < x then y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVu ν ρ χ F) x else 0) =
            fun p => (if p.1 ∈ Icc s₀ S then y.cVelOn ν (Icc s₀ S) p.1 else 0) *
              (if p.1 ∈ Icc s₀ S ∧ 0 < p.2 then dilOp ((y.state p.1).cutVu ν ρ χ F) p.2 else 0) := by
          ext ⟨t, x⟩; by_cases htx : t ∈ Icc s₀ S ∧ 0 < x
          · simp only [Function.uncurry, ite_eq_left htx, ite_eq_left htx.1]
          · simp only [Function.uncurry, ite_eq_right htx, mul_zero]
        rw [heq]; exact (hreg_all.hm_cVel.comp measurable_fst).mul hreg_all.hm_DVu
      · have heq : (Function.uncurry fun t x => if t ∈ Icc s₀ S ∧ 0 < x then y.cVelOn ν (Icc s₀ S) t * dilOp ((y.state t).cutVv ν ρ χ T) x else 0) =
            fun p => (if p.1 ∈ Icc s₀ S then y.cVelOn ν (Icc s₀ S) p.1 else 0) *
              (if p.1 ∈ Icc s₀ S ∧ 0 < p.2 then dilOp ((y.state p.1).cutVv ν ρ χ T) p.2 else 0) := by
          ext ⟨t, x⟩; by_cases htx : t ∈ Icc s₀ S ∧ 0 < x
          · simp only [Function.uncurry, ite_eq_left htx, ite_eq_left htx.1]
          · simp only [Function.uncurry, ite_eq_right htx, mul_zero]
        rw [heq]; exact (hreg_all.hm_cVel.comp measurable_fst).mul hreg_all.hm_DVv
      · have hβt := hβ_min t ht
        have hc1 : |y.cVelOn ν (Icc s₀ S) t| ≤ 1 := by linarith only [hbhc1 t ht, abs_nonneg (y.state t).b, abs_nonneg (y.h t)]
        have hT := hTube t ht hβt; simp only [state_a_eq, state_P_eq] at hT
        have hΔ1 : deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) ≤ 1 := (hsc_all t ht).2.2.2.2.1
        have hPtU : refP ν (y.β t) ≤ U := (hU_t t ht).2.2.1
        have hPt0 : 0 < refP ν (y.β t) := by linarith only [(hF (y.β t) (hβ_F t ht) ν hν).2.2.2.1]
        have hpin_t := hpin0 (y.β t) hβt (hβ_pin t ht)
        have hDV := (hreg_all.reg_W t ht hβt).2.2 x hx
        have h1x : 1 ≤ 1 + x := by linarith only [hx]
        have hDW_le : |dilOp ((y.state t).filtWu PF ρ χ F T hβt) x| + |dilOp ((y.state t).filtWv PF ρ χ F T hβt) x| ≤
            tp.CD.eval U * U * (1 + x) ^ 4 := by
          have h1 := hT.2.1 x hx
          have h2 : tp.CD.eval (refA ν (y.β t)) * refP ν (y.β t) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) ≤ tp.CD.eval U * U := by
            have hA := mul_le_of_le_one_right (mul_nonneg (tp.CD.eval_nonneg (by linarith only [(hF (y.β t) (hβ_F t ht) ν hν).1])) hPt0.le) hΔ1
            exact hA.trans (mul_le_mul (hpoly_U tp.CD ht) hPtU hPt0.le (tp.CD.eval_nonneg hU0.le))
          exact h1.trans (mul_le_mul_of_nonneg_right h2 (pow_nonneg (by linarith only [hx]) 4))
        have hq_le : |(y.state t).modeQ PF ρ χ F T hβt .weak| + |(y.state t).modeQ PF ρ χ F T hβt .amp| ≤ tp.Qstar.eval U * U := by
          have h1 := hT.2.2.2.2.2.2.1
          have hA := mul_le_of_le_one_right (mul_nonneg (tp.Qstar.eval_nonneg (by linarith only [(hF (y.β t) (hβ_F t ht) ν hν).1])) hPt0.le) hΔ1
          exact h1.trans (hA.trans (mul_le_mul (hpoly_U tp.Qstar ht) hPtU hPt0.le (tp.Qstar.eval_nonneg hU0.le)))
        have hchi_le : ∀ i ∈ centralModes, |dilOp ((PF.five (y.β t) hβt).chiU i) x| + |dilOp ((PF.five (y.β t) hβt).chiV i) x| ≤
            Npin.eval U * (1 + x) ^ 4 := fun i hi =>
          ((hpin_t i hi).2.2.1 x hx).trans (mul_le_mul (hpoly_U Npin ht) (pow_le_pow_right₀ h1x (by norm_num : 3 ≤ 4))
            (by positivity) (Npin.eval_nonneg hU0.le))
        rw [abs_mul, abs_mul, ← mul_add, hDV.1, hDV.2]
        have htri : |dilOp ((y.state t).filtWu PF ρ χ F T hβt) x +
              (y.state t).modeQ PF ρ χ F T hβt .weak * dilOp ((PF.five (y.β t) hβt).chiU .weak) x +
              (y.state t).modeQ PF ρ χ F T hβt .amp * dilOp ((PF.five (y.β t) hβt).chiU .amp) x| +
            |dilOp ((y.state t).filtWv PF ρ χ F T hβt) x +
              (y.state t).modeQ PF ρ χ F T hβt .weak * dilOp ((PF.five (y.β t) hβt).chiV .weak) x +
              (y.state t).modeQ PF ρ χ F T hβt .amp * dilOp ((PF.five (y.β t) hβt).chiV .amp) x| ≤
            (tp.CD.eval U * U + tp.Qstar.eval U * U * Npin.eval U) * (1 + x) ^ 4 := by
          have hu1 : |dilOp ((y.state t).filtWu PF ρ χ F T hβt) x +
                (y.state t).modeQ PF ρ χ F T hβt .weak * dilOp ((PF.five (y.β t) hβt).chiU .weak) x +
                (y.state t).modeQ PF ρ χ F T hβt .amp * dilOp ((PF.five (y.β t) hβt).chiU .amp) x| ≤
              |dilOp ((y.state t).filtWu PF ρ χ F T hβt) x| +
                |(y.state t).modeQ PF ρ χ F T hβt .weak * dilOp ((PF.five (y.β t) hβt).chiU .weak) x| +
                |(y.state t).modeQ PF ρ χ F T hβt .amp * dilOp ((PF.five (y.β t) hβt).chiU .amp) x| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
          have hv1 : |dilOp ((y.state t).filtWv PF ρ χ F T hβt) x +
                (y.state t).modeQ PF ρ χ F T hβt .weak * dilOp ((PF.five (y.β t) hβt).chiV .weak) x +
                (y.state t).modeQ PF ρ χ F T hβt .amp * dilOp ((PF.five (y.β t) hβt).chiV .amp) x| ≤
              |dilOp ((y.state t).filtWv PF ρ χ F T hβt) x| +
                |(y.state t).modeQ PF ρ χ F T hβt .weak * dilOp ((PF.five (y.β t) hβt).chiV .weak) x| +
                |(y.state t).modeQ PF ρ χ F T hβt .amp * dilOp ((PF.five (y.β t) hβt).chiV .amp) x| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
          rw [abs_mul, abs_mul] at hu1 hv1
          have hw := mul_le_mul_of_nonneg_left (hchi_le .weak (by simp [centralModes]))
            (abs_nonneg ((y.state t).modeQ PF ρ χ F T hβt .weak))
          have ha := mul_le_mul_of_nonneg_left (hchi_le .amp (by simp [centralModes]))
            (abs_nonneg ((y.state t).modeQ PF ρ χ F T hβt .amp))
          have hq := mul_le_mul_of_nonneg_right hq_le
            (mul_nonneg (Npin.eval_nonneg hU0.le) (pow_nonneg (show 0 ≤ 1 + x by linarith only [hx]) 4))
          linarith only [hu1, hv1, hDW_le, hw, ha, hq]
        exact (mul_le_of_le_one_left (add_nonneg (abs_nonneg _) (abs_nonneg _)) hc1).trans
          (htri.trans (mul_le_mul (hCA_sub (Or.inl rfl)) (hpow_le hmA4 hx) (by positivity) hCA_nn))
    · -- k = 1 (A2a: `nonlinExpU/V`)
      refine ⟨hm_mask _ hreg_all.hm_NexpU, hm_mask _ hreg_all.hm_NexpV, fun t ht x hx => ?_⟩
      have hβt := hβ_min t ht
      have hPt0 : 0 < refP ν (y.β t) := by linarith only [(hF (y.β t) (hβ_F t ht) ν hν).2.2.2.1]
      have hPtU : refP ν (y.β t) ≤ U := (hU_t t ht).2.2.1
      have hE_le : √(profEvalE ν (y.β t) x) ≤ Real.exp 5 * refP ν (y.β t) := by
        have h1 := (hEF ν hν (y.β t) (hβ_EF t ht)).1 x hx |>.2
        have h2 : Real.exp 10 * refP ν (y.β t) ^ 2 = (Real.exp 5 * refP ν (y.β t)) ^ 2 := by
          rw [mul_pow, ← Real.exp_nat_mul]; norm_num
        rw [h2] at h1; exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
      have hapt := (hap_all t ht hβt).2.2.1 x hx; simp only [state_a_eq, state_P_eq] at hapt
      have hβt1 : 1 ≤ y.β t := by linarith only [hβ_16 t ht]
      have hβt0 : 0 < y.β t := by linarith only [hβt1]
      have hΔ1 : deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) ≤ 1 := (hsc_all t ht).2.2.2.2.1
      have hΔ0 : 0 ≤ deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) := by
        unfold deltaScale
        have hM0_nn : 0 ≤ M₀.eval (refA ν (y.β t)) := M₀.eval_nonneg (by linarith only [(hF (y.β t) (hβ_F t ht) ν hν).1])
        positivity
      have hAs_le : M₀.eval (refA ν (y.β t)) ^ 2 * (y.β t) ^ (2 - 2 * pExp ρ) +
          ((ρ : ℝ) * C.Kplus) ^ pExp ρ * (y.β t) ^ (-pExp ρ) ≤ 1 + ((ρ : ℝ) * C.Kplus) ^ pExp ρ := by
        have hsq : M₀.eval (refA ν (y.β t)) ^ 2 * (y.β t) ^ (2 - 2 * pExp ρ) =
            deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) ^ 2 := by
          unfold deltaScale; rw [mul_pow, ← Real.rpow_natCast ((y.β t) ^ (1 - pExp ρ)) 2, ← Real.rpow_mul hβt0.le]
          congr 2; push_cast; ring
        have hΔ2 : deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) ^ 2 ≤ 1 := by nlinarith only [hΔ0, hΔ1]
        have hbp : (y.β t) ^ (-pExp ρ) ≤ 1 := by
          rw [Real.rpow_neg hβt0.le]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hβt1 (by linarith only [hp1]))
        have hK_nn : (0 : ℝ) ≤ ((ρ : ℝ) * C.Kplus) ^ pExp ρ := Real.rpow_nonneg (by positivity) _
        have h2 := mul_le_of_le_one_right hK_nn hbp
        linarith only [hsq, hΔ2, h2]
      have hfac_le : Nburn.eval (refA ν (y.β t)) * (M₀.eval (refA ν (y.β t)) ^ 2 * (y.β t) ^ (2 - 2 * pExp ρ) +
            ((ρ : ℝ) * C.Kplus) ^ pExp ρ * (y.β t) ^ (-pExp ρ)) * refP ν (y.β t) ^ 2 ≤
          Nburn.eval U * (1 + ((ρ : ℝ) * C.Kplus) ^ pExp ρ) * U ^ 2 := by
        have hK_nn : (0 : ℝ) ≤ ((ρ : ℝ) * C.Kplus) ^ pExp ρ := Real.rpow_nonneg (by positivity) _
        have h1 := mul_le_mul (hpoly_U Nburn ht) hAs_le
          (add_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hβt0.le _))
            (mul_nonneg hK_nn (Real.rpow_nonneg hβt0.le _))) (Nburn.eval_nonneg hU0.le)
        exact mul_le_mul h1 (pow_le_pow_left₀ hPt0.le hPtU 2) (sq_nonneg _) (by have := Nburn.eval_nonneg hU0.le; positivity)
      have hnu : |nonlinExpU ν ρ χ F T (y.state t) x| = √(profEvalE ν (y.β t) x) * |burnDensity ν ρ χ F T (y.state t) x| := by
        unfold nonlinExpU; simp only [state_β_eq]; rw [abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hnv : |nonlinExpV ν ρ χ F T (y.state t) x| = ν⁻¹ * (√(profEvalE ν (y.β t) x) * |burnDensity ν ρ χ F T (y.state t) x|) := by
        unfold nonlinExpV; simp only [state_β_eq]; rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hν0), abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
      rw [hnu, hnv, show √(profEvalE ν (y.β t) x) * |burnDensity ν ρ χ F T (y.state t) x| +
        ν⁻¹ * (√(profEvalE ν (y.β t) x) * |burnDensity ν ρ χ F T (y.state t) x|) =
        (1 + ν⁻¹) * (√(profEvalE ν (y.β t) x) * |burnDensity ν ρ χ F T (y.state t) x|) by ring]
      have hbd1 : √(profEvalE ν (y.β t) x) * |burnDensity ν ρ χ F T (y.state t) x| ≤
          (Real.exp 5 * U) * (Nburn.eval U * (1 + ((ρ : ℝ) * C.Kplus) ^ pExp ρ) * U ^ 2 * (1 + x)) :=
        mul_le_mul (hE_le.trans (mul_le_mul_of_nonneg_left hPtU (by positivity)))
          (hapt.trans (mul_le_mul_of_nonneg_right hfac_le (by linarith only [hx]))) (abs_nonneg _) (by positivity)
      have hbd2 : (1 + ν⁻¹) * (√(profEvalE ν (y.β t) x) * |burnDensity ν ρ χ F T (y.state t) x|) ≤
          ((1 + ν⁻¹) * Real.exp 5 * U * Nburn.eval U * (1 + ((ρ : ℝ) * C.Kplus) ^ pExp ρ) * U ^ 2) * (1 + x) :=
        (mul_le_mul_of_nonneg_left hbd1 (show 0 ≤ 1 + ν⁻¹ by positivity)).trans_eq (by ring)
      have hpow1 : (1 + x) ≤ (1 + x) ^ mA :=
        (pow_one (1 + x)).symm.le.trans (hpow_le (by omega) hx)
      exact hbd2.trans (mul_le_mul (hCA_sub (Or.inr (Or.inl rfl))) hpow1 (by linarith only [hx]) hCA_nn)
    · -- k = 2 (A2b: `annDiffU/V`)
      refine ⟨hm_mask _ hreg_all.hm_annU, hm_mask _ hreg_all.hm_annV, fun t ht x hx => ?_⟩
      have h1 := (hann_all t ht).2 x hx; simp only [state_P_eq] at h1
      have hPt1 : 1 ≤ refP ν (y.β t) := by linarith only [(hF (y.β t) (hβ_F t ht) ν hν).2.2.2.1]
      have hPneg : refP ν (y.β t) ^ (-H') ≤ 1 := by
        rw [Real.rpow_neg (by linarith only [hPt1])]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hPt1 hH'.le)
      have h1_le : (1 : ℝ) ≤ (1 + x) ^ mA := one_le_pow₀ (by linarith only [hx])
      exact (h1.trans hPneg).trans (by
        have := mul_le_mul (hCA_sub (Or.inr (Or.inr (Or.inl rfl)))) h1_le zero_le_one hCA_nn; linarith only [this])
    · -- k = 3 (A3: `e * (F0U - SdotU), -e * SdotV`)
      refine ⟨hm_mask _ ?_, hm_mask _ ?_, fun t ht x hx => ?_⟩
      · have heq : (Function.uncurry fun t x => if t ∈ Icc s₀ S then (y.state t).speedE ν ρ * (refF0U ν (y.β t) x - refSdotU ν (y.β t) x) else 0) =
            fun p => (if p.1 ∈ Icc s₀ S then (y.state p.1).speedE ν ρ else 0) *
              ((if p.1 ∈ Icc s₀ S then refF0U ν (y.β p.1) p.2 else 0) - (if p.1 ∈ Icc s₀ S then refSdotU ν (y.β p.1) p.2 else 0)) := by
          ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
          · simp only [Function.uncurry, ite_eq_left ht]
          · simp only [Function.uncurry, ite_eq_right ht, sub_self, mul_zero]
        rw [heq]; exact (hreg_all.hm_e.comp measurable_fst).mul (hreg_all.hm_F0U.sub hreg_all.hm_SdotU)
      · have heq : (Function.uncurry fun t x => if t ∈ Icc s₀ S then -((y.state t).speedE ν ρ * refSdotV ν (y.β t) x) else 0) =
            fun p => -((if p.1 ∈ Icc s₀ S then (y.state p.1).speedE ν ρ else 0) *
              (if p.1 ∈ Icc s₀ S then refSdotV ν (y.β p.1) p.2 else 0)) := by
          ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
          · simp only [Function.uncurry, ite_eq_left ht]
          · simp only [Function.uncurry, ite_eq_right ht, mul_zero, neg_zero]
        rw [heq]; exact ((hreg_all.hm_e.comp measurable_fst).mul hreg_all.hm_SdotV).neg
      · have he_nn : 0 ≤ (y.state t).speedE ν ρ := (hH1 t ht).2.2.1
        have hβt1 : 1 ≤ y.β t := by linarith only [hβ_16 t ht]
        have he_le : (y.state t).speedE ν ρ ≤ Ng.eval U := by
          have h1 := (hH1 t ht).2.2.2.1; simp only [state_a_eq] at h1
          have hbp : (y.β t) ^ (-pExp ρ) ≤ 1 := by
            rw [Real.rpow_neg (by linarith only [hβt1])]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hβt1 (by linarith only [hp1]))
          exact (h1.trans (mul_le_of_le_one_right (Ng.eval_nonneg (by linarith only [(hF (y.β t) (hβ_F t ht) ν hν).1])) hbp)).trans (hpoly_U Ng ht)
        have hh_1 : |y.h t| ≤ 1 := by linarith only [hbhc1 t ht, abs_nonneg (y.state t).b, abs_nonneg (y.cVelOn ν (Icc s₀ S) t)]
        have hp_t := (hp32 (y.β t) (hβ_p32 t ht) (y.h t) hh_1).2 x hx
        have hPt0 : 0 < refP ν (y.β t) := by linarith only [(hF (y.β t) (hβ_F t ht) ν hν).2.2.2.1]
        have hprof : |refF0U ν (y.β t) x - refSdotU ν (y.β t) x| + |refSdotV ν (y.β t) x| ≤ Nprof.eval U * U ^ 2 * (1 + x) ^ 2 := by
          have htri := abs_sub (refF0U ν (y.β t) x) (refSdotU ν (y.β t) x)
          have h1 : |refF0U ν (y.β t) x - refSdotU ν (y.β t) x| + |refSdotV ν (y.β t) x| ≤
              Nprof.eval (refA ν (y.β t)) * refP ν (y.β t) ^ 2 * (1 + x) ^ 2 := by
            linarith only [htri, hp_t, abs_nonneg (profW ν (y.β t) x - (calW (y.β t) + 2 * y.h t))]
          exact h1.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul (hpoly_U Nprof ht) (pow_le_pow_left₀ hPt0.le (hU_t t ht).2.2.1 2) (sq_nonneg _) (Nprof.eval_nonneg hU0.le))
            (sq_nonneg _))
        rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg he_nn, ← mul_add]
        have h1 : (y.state t).speedE ν ρ * (|refF0U ν (y.β t) x - refSdotU ν (y.β t) x| + |refSdotV ν (y.β t) x|) ≤
            (Ng.eval U * Nprof.eval U * U ^ 2) * (1 + x) ^ 2 :=
          (mul_le_mul he_le hprof (add_nonneg (abs_nonneg _) (abs_nonneg _)) (Ng.eval_nonneg hU0.le)).trans_eq (by ring)
        exact h1.trans (mul_le_mul (hCA_sub (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (hpow_le (by omega) hx) (sq_nonneg _) hCA_nn)
    · -- k = 4 (A4: `-μ * Vu, 0`)
      refine ⟨hm_mask _ ?_, by simp only [ite_self]; exact measurable_const, fun t ht x hx => ?_⟩
      · have heq : (Function.uncurry fun t x => if t ∈ Icc s₀ S then -((y.state t).mu ν * (y.state t).cutVu ν ρ χ F x) else 0) =
            fun p => -((if p.1 ∈ Icc s₀ S then (y.state p.1).mu ν else 0) *
              (if p.1 ∈ Icc s₀ S then (y.state p.1).cutVu ν ρ χ F p.2 else 0)) := by
          ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
          · simp only [Function.uncurry, ite_eq_left ht]
          · simp only [Function.uncurry, ite_eq_right ht, mul_zero, neg_zero]
        rw [heq]; exact ((hreg_all.hm_μ.comp measurable_fst).mul hreg_all.hm_Vu).neg
      · have hβt := hβ_min t ht
        have hFt := hF (y.β t) (hβ_F t ht) ν hν
        have hμ0 : 0 < refMu ν (y.β t) := hFt.2.2.2.2.2.2.2.1
        have hPt0 : 0 < refP ν (y.β t) := by linarith only [hFt.2.2.2.1]
        have hV := (hraw_all t ht hβt).1 x hx; simp only [state_a_eq, state_P_eq] at hV
        have hΔ1 : deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) ≤ 1 := (hsc_all t ht).2.2.2.2.1
        have hVu_le : |(y.state t).cutVu ν ρ χ F x| ≤ Nraw.eval U * U * (1 + x) ^ 2 := by
          have h1 : |(y.state t).cutVu ν ρ χ F x| ≤ Nraw.eval (refA ν (y.β t)) * refP ν (y.β t) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) * (1 + x) ^ 2 := by
            linarith only [hV, abs_nonneg ((y.state t).cutVv ν ρ χ T x)]
          have h2 := mul_le_of_le_one_right (mul_nonneg (Nraw.eval_nonneg (by linarith only [hFt.1])) hPt0.le) hΔ1
          exact h1.trans (mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul (hpoly_U Nraw ht) (hU_t t ht).2.2.1 hPt0.le (Nraw.eval_nonneg hU0.le))) (sq_nonneg _))
        rw [abs_zero, add_zero, abs_neg, abs_mul, state_mu_eq, abs_of_pos hμ0]
        have h1 : refMu ν (y.β t) * |(y.state t).cutVu ν ρ χ F x| ≤ (U * Nraw.eval U * U) * (1 + x) ^ 2 :=
          (mul_le_mul (hU_t t ht).2.2.2 hVu_le (abs_nonneg _) hU0.le).trans_eq (by ring)
        exact h1.trans (mul_le_mul (hCA_sub (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) (hpow_le (by omega) hx) (sq_nonneg _) hCA_nn)
    · -- k = 5 (A6: `0, ε * yh`)
      refine ⟨by simp only [ite_self]; exact measurable_const, hm_mask _ ?_, fun t ht x hx => ?_⟩
      · have heq : (Function.uncurry fun t x => if t ∈ Icc s₀ S then (y.state t).eps ν ρ * (y.state t).yh ν x else 0) =
            fun p => (if p.1 ∈ Icc s₀ S then (y.state p.1).eps ν ρ else 0) *
              (if p.1 ∈ Icc s₀ S then (y.state p.1).yh ν p.2 else 0) := by
          ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
          · simp only [Function.uncurry, ite_eq_left ht]
          · simp only [Function.uncurry, ite_eq_right ht, mul_zero]
        rw [heq]; exact (hreg_all.hm_ε.comp measurable_fst).mul hreg_all.hm_yh
      · have hFt := hF (y.β t) (hβ_F t ht) ν hν
        have hPt0 : 0 < refP ν (y.β t) := by linarith only [hFt.2.2.2.1]
        have hε_nn : 0 ≤ (y.state t).eps ν ρ := add_nonneg (hH1 t ht).2.2.1 (mul_nonneg (Real.exp_pos _).le hFt.2.2.2.2.2.2.2.1.le)
        have hε_1 : (y.state t).eps ν ρ ≤ 1 := (hsc_all t ht).2.2.2.2.2.2.1
        have hh_1 : |y.h t| ≤ 1 := by linarith only [hbhc1 t ht, abs_nonneg (y.state t).b, abs_nonneg (y.cVelOn ν (Icc s₀ S) t)]
        have hp_t := (hp32 (y.β t) (hβ_p32 t ht) (y.h t) hh_1).2 x hx
        have hyh_le : |(y.state t).yh ν x| ≤ Nprof.eval U * U ^ 2 * (1 + x) ^ 2 := by
          have h1 : |(y.state t).yh ν x| ≤ Nprof.eval (refA ν (y.β t)) * refP ν (y.β t) ^ 2 * (1 + x) ^ 2 := by
            change |profW ν (y.β t) x - (calW (y.β t) + 2 * y.h t)| ≤ _
            linarith only [hp_t, abs_nonneg (refF0U ν (y.β t) x), abs_nonneg (refSdotU ν (y.β t) x), abs_nonneg (refSdotV ν (y.β t) x)]
          exact h1.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul (hpoly_U Nprof ht) (pow_le_pow_left₀ hPt0.le (hU_t t ht).2.2.1 2) (sq_nonneg _) (Nprof.eval_nonneg hU0.le)) (sq_nonneg _))
        rw [abs_zero, zero_add, abs_mul, abs_of_nonneg hε_nn]
        exact ((mul_le_of_le_one_left (abs_nonneg _) hε_1).trans hyh_le).trans
          (mul_le_mul (hCA_sub (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) (hpow_le (by omega) hx) (sq_nonneg _) hCA_nn)
    · -- k = 6 (A7: `b * e * FaDot`)
      refine ⟨hm_mask _ ?_, hm_mask _ ?_, fun t ht x hx => ?_⟩
      · have heq : (Function.uncurry fun t x => if t ∈ Icc s₀ S then (y.state t).b * (y.state t).speedE ν ρ * refFaDotU ν (y.β t) x else 0) =
            fun p => ((if p.1 ∈ Icc s₀ S then (y.state p.1).b else 0) * (if p.1 ∈ Icc s₀ S then (y.state p.1).speedE ν ρ else 0)) *
              (if p.1 ∈ Icc s₀ S then refFaDotU ν (y.β p.1) p.2 else 0) := by
          ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
          · simp only [Function.uncurry, ite_eq_left ht]
          · simp only [Function.uncurry, ite_eq_right ht, mul_zero]
        rw [heq]; exact ((hreg_all.hm_b.comp measurable_fst).mul (hreg_all.hm_e.comp measurable_fst)).mul hreg_all.hm_FaDotU
      · have heq : (Function.uncurry fun t x => if t ∈ Icc s₀ S then (y.state t).b * (y.state t).speedE ν ρ * refFaDotV ν (y.β t) x else 0) =
            fun p => ((if p.1 ∈ Icc s₀ S then (y.state p.1).b else 0) * (if p.1 ∈ Icc s₀ S then (y.state p.1).speedE ν ρ else 0)) *
              (if p.1 ∈ Icc s₀ S then refFaDotV ν (y.β p.1) p.2 else 0) := by
          ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
          · simp only [Function.uncurry, ite_eq_left ht]
          · simp only [Function.uncurry, ite_eq_right ht, mul_zero]
        rw [heq]; exact ((hreg_all.hm_b.comp measurable_fst).mul (hreg_all.hm_e.comp measurable_fst)).mul hreg_all.hm_FaDotV
      · have hb1 : |(y.state t).b| ≤ 1 := by linarith only [hbhc1 t ht, abs_nonneg (y.h t), abs_nonneg (y.cVelOn ν (Icc s₀ S) t)]
        have hβt1 : 1 ≤ y.β t := by linarith only [hβ_16 t ht]
        have he_nn : 0 ≤ (y.state t).speedE ν ρ := (hH1 t ht).2.2.1
        have he_le : (y.state t).speedE ν ρ ≤ Ng.eval U := by
          have h1 := (hH1 t ht).2.2.2.1; simp only [state_a_eq] at h1
          have hbp : (y.β t) ^ (-pExp ρ) ≤ 1 := by
            rw [Real.rpow_neg (by linarith only [hβt1])]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hβt1 (by linarith only [hp1]))
          exact (h1.trans (mul_le_of_le_one_right (Ng.eval_nonneg (by linarith only [(hF (y.β t) (hβ_F t ht) ν hν).1])) hbp)).trans (hpoly_U Ng ht)
        have hPt0 : 0 < refP ν (y.β t) := by linarith only [(hF (y.β t) (hβ_F t ht) ν hν).2.2.2.1]
        have hfd := ((h34_g (y.β t) (hβ_34 t ht)).2.2 x hx).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul (hpoly_U N34 ht) (pow_le_pow_left₀ hPt0.le (hU_t t ht).2.2.1 2) (sq_nonneg _) (N34.eval_nonneg hU0.le)) (sq_nonneg _))
        rw [abs_mul ((y.state t).b * (y.state t).speedE ν ρ), abs_mul ((y.state t).b * (y.state t).speedE ν ρ),
          ← mul_add, abs_mul (y.state t).b, abs_of_nonneg he_nn]
        have hbe : |(y.state t).b| * (y.state t).speedE ν ρ ≤ Ng.eval U := (mul_le_of_le_one_left he_nn hb1).trans he_le
        have h1 : |(y.state t).b| * (y.state t).speedE ν ρ * (|refFaDotU ν (y.β t) x| + |refFaDotV ν (y.β t) x|) ≤
            (Ng.eval U * N34.eval U * U ^ 2) * (1 + x) ^ 2 :=
          (mul_le_mul hbe hfd (add_nonneg (abs_nonneg _) (abs_nonneg _)) (Ng.eval_nonneg hU0.le)).trans_eq (by ring)
        exact h1.trans (mul_le_mul (hCA_sub (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) (hpow_le (by omega) hx) (sq_nonneg _) hCA_nn)
    · -- k = 7 (A8: `b * (2 h' - ε) * Fa`)
      refine ⟨hm_mask _ ?_, hm_mask _ ?_, fun t ht x hx => ?_⟩
      · have heq : (Function.uncurry fun t x => if t ∈ Icc s₀ S then (y.state t).b * (2 * derivWithin y.h (Icc s₀ S) t - (y.state t).eps ν ρ) * refFaU ν (y.β t) x else 0) =
            fun p => ((if p.1 ∈ Icc s₀ S then (y.state p.1).b else 0) *
              (2 * (if p.1 ∈ Icc s₀ S then derivWithin y.h (Icc s₀ S) p.1 else 0) -
                (if p.1 ∈ Icc s₀ S then (y.state p.1).eps ν ρ else 0))) *
              (if p.1 ∈ Icc s₀ S then refFaU ν (y.β p.1) p.2 else 0) := by
          ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
          · simp only [Function.uncurry, ite_eq_left ht]
          · simp only [Function.uncurry, ite_eq_right ht, mul_zero, sub_self]
        rw [heq]; exact ((hreg_all.hm_b.comp measurable_fst).mul ((measurable_const.mul (hreg_all.hm_h'.comp measurable_fst)).sub (hreg_all.hm_ε.comp measurable_fst))).mul hreg_all.hm_FaU
      · have heq : (Function.uncurry fun t x => if t ∈ Icc s₀ S then (y.state t).b * (2 * derivWithin y.h (Icc s₀ S) t - (y.state t).eps ν ρ) * refFaV ν (y.β t) x else 0) =
            fun p => ((if p.1 ∈ Icc s₀ S then (y.state p.1).b else 0) *
              (2 * (if p.1 ∈ Icc s₀ S then derivWithin y.h (Icc s₀ S) p.1 else 0) -
                (if p.1 ∈ Icc s₀ S then (y.state p.1).eps ν ρ else 0))) *
              (if p.1 ∈ Icc s₀ S then refFaV ν (y.β p.1) p.2 else 0) := by
          ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
          · simp only [Function.uncurry, ite_eq_left ht]
          · simp only [Function.uncurry, ite_eq_right ht, mul_zero, sub_self]
        rw [heq]; exact ((hreg_all.hm_b.comp measurable_fst).mul ((measurable_const.mul (hreg_all.hm_h'.comp measurable_fst)).sub (hreg_all.hm_ε.comp measurable_fst))).mul hreg_all.hm_FaV
      · have hβt := hβ_min t ht
        have hFt := hF (y.β t) (hβ_F t ht) ν hν
        have hPt0 : 0 < refP ν (y.β t) := by linarith only [hFt.2.2.2.1]
        have hb1 : |(y.state t).b| ≤ 1 := by linarith only [hbhc1 t ht, abs_nonneg (y.h t), abs_nonneg (y.cVelOn ν (Icc s₀ S) t)]
        have hε_nn : 0 ≤ (y.state t).eps ν ρ := add_nonneg (hH1 t ht).2.2.1 (mul_nonneg (Real.exp_pos _).le hFt.2.2.2.2.2.2.2.1.le)
        have hε_1 : (y.state t).eps ν ρ ≤ 1 := (hsc_all t ht).2.2.2.2.2.2.1
        have hΔ1 : deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) ≤ 1 := (hsc_all t ht).2.2.2.2.1
        have hh'_bd : |derivWithin y.h (Icc s₀ S) t| ≤
            Nς.eval U * (tp.CZ.eval U + tp.K.eval U + Nb.eval U * tp.Qstar.eval U + tp.CD.eval U + 1) := by
          have h1 := (le_add_of_nonneg_left (abs_nonneg _)).trans (hph_all.2 t ht hβt).2.2.2
          simp only [state_a_eq] at h1
          have hnn_sum : 0 ≤ tp.CZ.eval (refA ν (y.β t)) + (tp.K.eval (refA ν (y.β t)) + Nb.eval (refA ν (y.β t)) * tp.Qstar.eval (refA ν (y.β t))) +
              tp.CD.eval (refA ν (y.β t)) := by
            have hat0 : 0 ≤ refA ν (y.β t) := by linarith only [hFt.1]
            have := tp.CZ.eval_nonneg hat0; have := tp.K.eval_nonneg hat0; have := Nb.eval_nonneg hat0
            have := tp.Qstar.eval_nonneg hat0; have := tp.CD.eval_nonneg hat0; positivity
          have hβt0 : 0 < y.β t := by linarith only [hβ_16 t ht]
          have hΔ0 : 0 ≤ deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) := by
            unfold deltaScale
            have hM0_nn : 0 ≤ M₀.eval (refA ν (y.β t)) := M₀.eval_nonneg (by linarith only [hFt.1])
            positivity
          have hinner : (tp.CZ.eval (refA ν (y.β t)) + (tp.K.eval (refA ν (y.β t)) + Nb.eval (refA ν (y.β t)) * tp.Qstar.eval (refA ν (y.β t))) +
              tp.CD.eval (refA ν (y.β t))) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) + (y.state t).eps ν ρ ≤
              tp.CZ.eval U + tp.K.eval U + Nb.eval U * tp.Qstar.eval U + tp.CD.eval U + 1 := by
            have hA := mul_le_of_le_one_right hnn_sum hΔ1
            have hB := mul_le_mul (hpoly_U Nb ht) (hpoly_U tp.Qstar ht) (tp.Qstar.eval_nonneg (by linarith only [hFt.1])) (Nb.eval_nonneg hU0.le)
            linarith only [hA, hB, hpoly_U tp.CZ ht, hpoly_U tp.K ht, hpoly_U tp.CD ht, hε_1]
          exact h1.trans (mul_le_mul (hpoly_U Nς ht) hinner (add_nonneg (mul_nonneg hnn_sum hΔ0) hε_nn) (Nς.eval_nonneg hU0.le))
        have hcoef : |(y.state t).b * (2 * derivWithin y.h (Icc s₀ S) t - (y.state t).eps ν ρ)| ≤
            2 * Nς.eval U * (tp.CZ.eval U + tp.K.eval U + Nb.eval U * tp.Qstar.eval U + tp.CD.eval U + 1) + 1 := by
          rw [abs_mul]
          have h1 : |2 * derivWithin y.h (Icc s₀ S) t - (y.state t).eps ν ρ| ≤
              2 * Nς.eval U * (tp.CZ.eval U + tp.K.eval U + Nb.eval U * tp.Qstar.eval U + tp.CD.eval U + 1) + 1 := by
            have htri := abs_sub (2 * derivWithin y.h (Icc s₀ S) t) ((y.state t).eps ν ρ)
            have h2abs : |(2 : ℝ)| = 2 := by norm_num
            rw [abs_mul (2 : ℝ), h2abs, abs_of_nonneg hε_nn] at htri
            linarith only [htri, hh'_bd, hε_1]
          exact (mul_le_of_le_one_left (abs_nonneg _) hb1).trans h1
        have hFa := ((hcol (y.β t) hβt (hβ_col t ht)).2.1 x hx).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul (hpoly_U Ncol ht) (hU_t t ht).2.2.1 hPt0.le (Ncol.eval_nonneg hU0.le)) (by linarith only [hx]))
        rw [abs_mul ((y.state t).b * (2 * derivWithin y.h (Icc s₀ S) t - (y.state t).eps ν ρ)),
          abs_mul ((y.state t).b * (2 * derivWithin y.h (Icc s₀ S) t - (y.state t).eps ν ρ)), ← mul_add]
        have h1 : |(y.state t).b * (2 * derivWithin y.h (Icc s₀ S) t - (y.state t).eps ν ρ)| *
              (|refFaU ν (y.β t) x| + |refFaV ν (y.β t) x|) ≤
            ((2 * Nς.eval U * (tp.CZ.eval U + tp.K.eval U + Nb.eval U * tp.Qstar.eval U + tp.CD.eval U + 1) + 1) * Ncol.eval U * U) * (1 + x) :=
          (mul_le_mul hcoef hFa (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by
            have := Nς.eval_nonneg hU0.le; have := tp.CZ.eval_nonneg hU0.le; have := tp.K.eval_nonneg hU0.le
            have := Nb.eval_nonneg hU0.le; have := tp.Qstar.eval_nonneg hU0.le; have := tp.CD.eval_nonneg hU0.le; positivity)).trans_eq (by ring)
        have hpow1 : (1 + x) ≤ (1 + x) ^ mA :=
          (pow_one (1 + x)).symm.le.trans (hpow_le (by omega) hx)
        exact h1.trans (mul_le_mul (hCA_sub (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) hpow1 (by linarith only [hx]) hCA_nn)
    · -- k = 8 (A9: `cutResU'/V'`)
      refine ⟨hreg_all.hm_cutU, hreg_all.hm_cutV, fun t ht x hx => ?_⟩
      have hPt0 : 0 < refP ν (y.β t) := by linarith only [(hF (y.β t) (hβ_F t ht) ν hν).2.2.2.1]
      have h1 := (hcut t ht).2 x hx; simp only [state_a_eq, state_P_eq] at h1
      have h2 := h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (hpoly_U Ncut ht) (pow_le_pow_left₀ hPt0.le (hU_t t ht).2.2.1 4) (by positivity) (Ncut.eval_nonneg hU0.le))
        (pow_nonneg (by linarith only [hx]) mcut))
      exact h2.trans (mul_le_mul (hCA_sub (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))) (hpow_le hmA_cut hx) (by positivity) hCA_nn)
  refine ⟨hgu_sum, C_A, hCA_nn, hA_meas_bd, fun k t ht a ha => ?_⟩
  have hmu : Measurable (fun x => if 0 < x then gU k t x else 0) := by
    have heq : (fun x => if t ∈ Icc s₀ S ∧ 0 < x then gU k t x else 0) = fun x => if 0 < x then gU k t x else 0 := by
      funext x; by_cases hx : 0 < x
      · rw [ite_eq_left (And.intro ht hx), ite_eq_left hx]
      · rw [ite_eq_right (fun h : t ∈ Icc s₀ S ∧ 0 < x => hx h.2), ite_eq_right hx]
    exact heq ▸ (hA_meas_bd k).1.comp (measurable_const.prodMk measurable_id)
  have hmv : Measurable (fun x => if 0 < x then gV k t x else 0) := by
    have heq : (fun x => if t ∈ Icc s₀ S ∧ 0 < x then gV k t x else 0) = fun x => if 0 < x then gV k t x else 0 := by
      funext x; by_cases hx : 0 < x
      · rw [ite_eq_left (And.intro ht hx), ite_eq_left hx]
      · rw [ite_eq_right (fun h : t ∈ Icc s₀ S ∧ 0 < x => hx h.2), ite_eq_right hx]
    exact heq ▸ (hA_meas_bd k).2.1.comp (measurable_const.prodMk measurable_id)
  exact ⟨memLp_of_poly_bound_pos (M := C_A) ha mA hmu fun x hx => by linarith only [(hA_meas_bd k).2.2 t ht x hx.le, abs_nonneg (gV k t x)],
    memLp_of_poly_bound_pos (M := C_A) ha mA hmv fun x hx => by linarith only [(hA_meas_bd k).2.2 t ht x hx.le, abs_nonneg (gU k t x)]⟩

/-- Joint continuity of `profF ν (y.β t) x` and `profW ν (y.β t) x` on `Icc s₀ S ×ˢ univ`. -/
private lemma interior_profile_cont {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) :
    ∃ βpc : ℝ, 1 < βpc ∧
      ∀ (y : ChartTraj) (s₀ S : ℝ),
        ContinuousOn y.β (Icc s₀ S) →
        (∀ t ∈ Icc s₀ S, βpc ≤ y.β t) →
        ContinuousOn (Function.uncurry fun t x => profF ν (y.β t) x) (Icc s₀ S ×ˢ univ) ∧
        ContinuousOn (Function.uncurry fun t x => profW ν (y.β t) x) (Icc s₀ S ×ˢ univ) := by
  obtain ⟨βAs, hAs⟩ := ProfileC1.assemblev3_theorem canonColdFamily
  obtain ⟨βp1, hp1_c1⟩ := ProfileC1.refProfile_Icc_contDiffAt canonColdFamily
  refine ⟨max (max βAs βp1) 2, by linarith only [le_max_right (max βAs βp1) (2 : ℝ)], fun y s₀ S hcont hβ => ?_⟩
  have hβ_As : ∀ t ∈ Icc s₀ S, βAs ≤ y.β t := fun t ht => (le_max_left _ _).trans ((le_max_left _ _).trans (hβ t ht))
  have hβ_p1 : ∀ t ∈ Icc s₀ S, βp1 ≤ y.β t := fun t ht => (le_max_right _ _).trans ((le_max_left _ _).trans (hβ t ht))
  constructor
  · intro ⟨t₀, x₀⟩ hp
    have ht₀ : t₀ ∈ Icc s₀ S := hp.1
    set X : ℝ := |x₀| + 1
    have hbcf_t : ContinuousWithinAt (fun t => ProfileC1.refFBcfIcc canonK canonK' ν X (y.β t)) (Icc s₀ S) t₀ :=
      (hp1_c1 (y.β t₀) (hβ_p1 t₀ ht₀) ν hν X (by positivity)).1.continuousAt.comp_continuousWithinAt (hcont t₀ ht₀)
    have hAs0 := (hAs ν hν).2.2.2.2.2.2.2 (y.β t₀) (hβ_As t₀ ht₀)
    have hFx_c : Continuous (fun x : ℝ => profF ν (y.β t₀) x) :=
      continuousOn_univ.mp (hAs0.2.2.2.2.2.2.1.1.continuousOn.comp continuous_abs.continuousOn fun _ _ => mem_Ici.mpr (abs_nonneg _))
    rw [Metric.continuousWithinAt_iff] at hbcf_t ⊢
    intro ε hε
    obtain ⟨δ₁, hδ₁, h1⟩ := hbcf_t (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.mp hFx_c.continuousAt (ε / 2) (half_pos hε)
    refine ⟨min (min δ₁ δ₂) 1, lt_min (lt_min hδ₁ hδ₂) one_pos, fun ⟨t, x⟩ htx hdist => ?_⟩
    have hdt : dist t t₀ < δ₁ := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_left _ _)))
    have hdx2 : dist x x₀ < δ₂ := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_right _ _)))
    have hdx1 : dist x x₀ < 1 := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hdist (min_le_right _ _))
    have hxX : |x| ∈ Icc (0 : ℝ) X := ⟨abs_nonneg x, by rw [Real.dist_eq] at hdx1; linarith only [abs_sub_abs_le_abs_sub x x₀, hdx1]⟩
    have hAs_t := (hAs ν hν).2.2.2.2.2.2.2 (y.β t) (hβ_As t htx.1)
    have hcFt : ContinuousOn (ProfileC1.refF canonK canonK' ν (y.β t)) (Icc 0 X) :=
      hAs_t.2.2.2.2.2.2.1.1.continuousOn.mono fun _ hz => hz.1
    have hcF0 : ContinuousOn (ProfileC1.refF canonK canonK' ν (y.β t₀)) (Icc 0 X) :=
      hAs0.2.2.2.2.2.2.1.1.continuousOn.mono fun _ hz => hz.1
    have heval_t : ProfileC1.refFBcfIcc canonK canonK' ν X (y.β t) ⟨|x|, hxX⟩ = profF ν (y.β t) x := by
      unfold ProfileC1.refFBcfIcc; rw [dite_eq_left hcFt]; rfl
    have heval_0 : ProfileC1.refFBcfIcc canonK canonK' ν X (y.β t₀) ⟨|x|, hxX⟩ = profF ν (y.β t₀) x := by
      unfold ProfileC1.refFBcfIcc; rw [dite_eq_left hcF0]; rfl
    have hA : dist (profF ν (y.β t) x) (profF ν (y.β t₀) x) < ε / 2 := by
      rw [← heval_t, ← heval_0]; exact (BoundedContinuousFunction.dist_coe_le_dist ⟨|x|, hxX⟩).trans_lt (h1 htx.1 hdt)
    dsimp only [Function.uncurry]
    exact (dist_triangle _ (profF ν (y.β t₀) x) _).trans_lt (by linarith only [hA, h2 hdx2])
  · intro ⟨t₀, x₀⟩ hp
    have ht₀ : t₀ ∈ Icc s₀ S := hp.1
    set X : ℝ := |x₀| + 1
    have hbcf_t : ContinuousWithinAt (fun t => ProfileC1.refWBcfIcc canonK canonK' ν X (y.β t)) (Icc s₀ S) t₀ :=
      (hp1_c1 (y.β t₀) (hβ_p1 t₀ ht₀) ν hν X (by positivity)).2.2.1.continuousAt.comp_continuousWithinAt (hcont t₀ ht₀)
    have hAs0 := (hAs ν hν).2.2.2.2.2.2.2 (y.β t₀) (hβ_As t₀ ht₀)
    have hWx_c : Continuous (fun x : ℝ => profW ν (y.β t₀) x) :=
      continuousOn_univ.mp (hAs0.2.2.2.2.2.2.1.2.continuousOn.comp continuous_abs.continuousOn fun _ _ => mem_Ici.mpr (abs_nonneg _))
    rw [Metric.continuousWithinAt_iff] at hbcf_t ⊢
    intro ε hε
    obtain ⟨δ₁, hδ₁, h1⟩ := hbcf_t (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.mp hWx_c.continuousAt (ε / 2) (half_pos hε)
    refine ⟨min (min δ₁ δ₂) 1, lt_min (lt_min hδ₁ hδ₂) one_pos, fun ⟨t, x⟩ htx hdist => ?_⟩
    have hdt : dist t t₀ < δ₁ := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_left _ _)))
    have hdx2 : dist x x₀ < δ₂ := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_right _ _)))
    have hdx1 : dist x x₀ < 1 := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hdist (min_le_right _ _))
    have hxX : |x| ∈ Icc (0 : ℝ) X := ⟨abs_nonneg x, by rw [Real.dist_eq] at hdx1; linarith only [abs_sub_abs_le_abs_sub x x₀, hdx1]⟩
    have hAs_t := (hAs ν hν).2.2.2.2.2.2.2 (y.β t) (hβ_As t htx.1)
    have hcWt : ContinuousOn (ProfileC1.refW canonK canonK' ν (y.β t)) (Icc 0 X) :=
      hAs_t.2.2.2.2.2.2.1.2.continuousOn.mono fun _ hz => hz.1
    have hcW0 : ContinuousOn (ProfileC1.refW canonK canonK' ν (y.β t₀)) (Icc 0 X) :=
      hAs0.2.2.2.2.2.2.1.2.continuousOn.mono fun _ hz => hz.1
    have heval_t : ProfileC1.refWBcfIcc canonK canonK' ν X (y.β t) ⟨|x|, hxX⟩ = profW ν (y.β t) x := by
      unfold ProfileC1.refWBcfIcc; rw [dite_eq_left hcWt]; rfl
    have heval_0 : ProfileC1.refWBcfIcc canonK canonK' ν X (y.β t₀) ⟨|x|, hxX⟩ = profW ν (y.β t₀) x := by
      unfold ProfileC1.refWBcfIcc; rw [dite_eq_left hcW0]; rfl
    have hA : dist (profW ν (y.β t) x) (profW ν (y.β t₀) x) < ε / 2 := by
      rw [← heval_t, ← heval_0]; exact (BoundedContinuousFunction.dist_coe_le_dist ⟨|x|, hxX⟩).trans_lt (h1 htx.1 hdt)
    dsimp only [Function.uncurry]
    exact (dist_triangle _ (profW ν (y.β t₀) x) _).trans_lt (by linarith only [hA, h2 hdx2])

set_option maxHeartbeats 2400000 in
/-- **Part A of `interior_HJ_decomposition`: `AEStronglyMeasurable` and uniform `X²`-norm bound**
for `g_HJ t = (HJ t, 0)` on `Icc s₀ S`. -/
private lemma interior_HJ_meas_bd {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (C : CutsData) {χ : ℝ → ℝ}
    (hThm : Dyn.VI.trajsourcev6_theorem_gen_statement PF ρ C)
    (hpinned : filteredprepv6_pinned_statement' PF C)
    (hcols : filteredprepv6_columns_statement' PF C)
    (hraw : filteredprepv6_rawreserve_statement' PF ρ C χ)
    (hcompat : filteredprepv6_compatibility_statement' PF ρ C χ)
    (hC1 : Need.mode_classical_C1 PF)
    (hcr : Need.central_row_bounds PF)
    (hP34 : Need.interior_parts34 PF C)
    (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹) (hχ : IsPhysCutoff C.R χ)
    (M₀ Ng Nδ Nn Ncut : PosPoly) (mcut : ℕ) (Cstar S0 Ccap H' : ℝ) (tp : CoarseTubeParams)
    (hCstar : 0 < Cstar) (hS0 : 4 ≤ S0) (hCcap : 0 < Ccap) (hH' : 0 < H') :
    ∃ βstar : ℝ, βmin ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ S →
        ExactGaugeH3 PF ρ χ F T y s₀ S →
        CoarseTube' PF ρ C χ M₀ tp F T y s₀ S →
        (∀ s ∈ Icc s₀ S,
          prepFnNorm ((y.state s).a ν) ((y.state s).P ν) C.H C.Jsp C.Kin
            (y.cutResU' ν ρ χ F T (Icc s₀ S) s) (y.cutResV' ν ρ χ F T (Icc s₀ S) s) ≤
            ((y.state s).P ν) ^ (-H') ∧
          ∀ x ≥ 0,
            |y.cutResU' ν ρ χ F T (Icc s₀ S) s x| + |y.cutResV' ν ρ χ F T (Icc s₀ S) s x| ≤
              Ncut.eval ((y.state s).a ν) * ((y.state s).P ν) ^ 4 * (1 + x) ^ mcut) →
        ∀ s ∈ Icc s₀ S, ∀ hβs : βmin ≤ y.β s,
          let as := refA ν (y.β s)
          let gHJ : ℝ → AugSpace as := fun t =>
            if ht : βmin ≤ y.β t then
              let HJu := fun x => dividedH_u' PF ρ χ F T y (Icc s₀ S) s₀ t ht x +
                defectJstU PF ρ χ F T y (Icc s₀ S) s₀ s t hβs ht x
              let HJv := fun x => dividedH_v' PF ρ χ F T y (Icc s₀ S) s₀ t ht x +
                defectJstV PF ρ χ F T y (Icc s₀ S) s₀ s t hβs ht x
              ((R10.toLpOU as (fun x => (HJu x : ℂ)), R10.toLpOU as (fun x => (HJv x : ℂ))), 0)
            else 0
          AEStronglyMeasurable gHJ (volume.restrict (Icc s₀ S)) ∧
          (∃ M_HJ : ℝ, ∀ t ∈ Icc s₀ S, ‖gHJ t‖ ≤ M_HJ) := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  have hν0 : 0 < ν := by linarith only [PF.hν1]
  have hp1 : 1 < pExp ρ := Dyn.V.one_lt_pExp_of_ge_two hρ
  obtain ⟨βgpA, hβgpA_min, hgpA⟩ :=
    interior_groupA_facts PF C hThm hpinned hcols hraw hcompat hC1 hcr hP34 hρ hpν hχ
      M₀ Ng Nδ Nn Ncut mcut Cstar S0 Ccap H' tp hCstar hS0 hCcap hH'
  have hcols' := hcols; obtain ⟨Ncol, βcol, _, hcol⟩ := hcols'
  obtain ⟨Nprof, βp32, _, hp32⟩ := fimiv7_P32_profiles_proved PF.hν1 PF.hν2 C
  have hcr' := hcr; obtain ⟨Ncr, βcr, _, hcr_bd⟩ := hcr'
  have hP34' := hP34; obtain ⟨N34, _, β34, _, _, _, _, h34_g, _, h34_m, _, h34_meas⟩ := hP34'
  obtain ⟨βreg, _, _, hreg⟩ :=
    interior_regularity_and_meas PF C hχ hP34 hcols hraw M₀ Ng Nδ Nn Cstar S0 Ccap tp hCstar hS0 hCcap
  obtain ⟨_, βsc, _, _, hsc⟩ :=
    interior_scale_dominance PF.hν1 PF.hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨βhh1, _, hh1⟩ := Dyn.V.posPoly_refA_mul_rpow_neg_le (Ng.mul M₀) (r := pExp ρ - 1) (by linarith only [hp1]) one_pos
  obtain ⟨βEF, _, hEF⟩ := profEvalE_and_profF_global_upper
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  obtain ⟨βC, hC⟩ := fixedCut_C1 canonColdFamily
  obtain ⟨βAs, hAs⟩ := ProfileC1.assemblev3_theorem canonColdFamily
  obtain ⟨βpc, _, hpc⟩ := interior_profile_cont hν
  set βstar : ℝ :=
    max (max (max (max βgpA βcol) (max βp32 βcr)) (max (max β34 βreg) (max βsc βhh1)))
      (max (max (max βEF βF) (max βC βAs)) (max βpc 16))
  have hβstar_min : βmin ≤ βstar :=
    hβgpA_min.trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))))
  refine ⟨βstar, hβstar_min, fun F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβ₀ hH1 hH2 hH3 hTube hcut s hs hβs => ?_⟩
  have hβ_ge : ∀ t ∈ Icc s₀ S, βstar ≤ y.β t := fun t ht =>
    hβ₀.trans (chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 ht)
  have hβ_min : ∀ t ∈ Icc s₀ S, βmin ≤ y.β t := fun t ht => hβstar_min.trans (hβ_ge t ht)
  have hβ_gpA : βgpA ≤ y.β s₀ :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀)))
  have hβ_col : ∀ t ∈ Icc s₀ S, βcol ≤ y.β t := fun t ht =>
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
  have hβ_p32 : ∀ t ∈ Icc s₀ S, βp32 ≤ y.β t := fun t ht =>
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
  have hβ_cr : ∀ t ∈ Icc s₀ S, βcr ≤ y.β t := fun t ht =>
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
  have hβ_34 : ∀ t ∈ Icc s₀ S, β34 ≤ y.β t := fun t ht =>
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
  have hβ_reg : ∀ t ∈ Icc s₀ S, βreg ≤ y.β t := fun t ht =>
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
  have hβ_sc : βsc ≤ y.β s₀ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀)))
  have hβ_hh1 : ∀ t ∈ Icc s₀ S, βhh1 ≤ y.β t := fun t ht =>
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
  have hβ_EF : ∀ t ∈ Icc s₀ S, βEF ≤ y.β t := fun t ht =>
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))
  have hβ_F : ∀ t ∈ Icc s₀ S, βF ≤ y.β t := fun t ht =>
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))
  have hβ_C : ∀ t ∈ Icc s₀ S, βC ≤ y.β t := fun t ht =>
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))
  have hβ_As : ∀ t ∈ Icc s₀ S, βAs ≤ y.β t := fun t ht =>
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))
  have hβ_pc : ∀ t ∈ Icc s₀ S, βpc ≤ y.β t := fun t ht =>
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))
  have hβ_16 : ∀ t ∈ Icc s₀ S, 16 ≤ y.β t := fun t ht =>
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))
  set as := refA ν (y.β s); set Ps := refP ν (y.β s); set μs := refMu ν (y.β s)
  set Es := profEvalE ν (y.β s); set fs := profF ν (y.β s)
  set Ss := PF.five (y.β s) hβs
  have hFs := hF (y.β s) (hβ_F s hs) ν hν
  have has50 : 50000 ≤ as := hFs.1
  have has1 : 1 ≤ as := by linarith only [has50]
  have has0 : 0 < as := by linarith only [has50]
  have hPs8 : 10 ^ 8 ≤ Ps := hFs.2.2.2.1
  have hPs0 : 0 < Ps := by linarith only [hPs8]
  have hreg_all := hreg F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβ_reg hH1 hH2 hH3 hTube
  have hsc_all := hsc y s₀ S hctx.toChartPathCtx hβ_sc hH1
  obtain ⟨hgu_sum, C_A, hCA_nn, hA_meas_bd, _⟩ :=
    hgpA F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβ_gpA hH1 hH2 hH3 hTube hcut
  let gU := interiorGroupAU ν ρ χ F T y s₀ S
  let gV := interiorGroupAV ν ρ χ F T y s₀ S
  set mA : ℕ := max mcut 4
  have hmA4 : 4 ≤ mA := le_max_right mcut 4
  -- Continuity of scalar trajectory quantities and uniform compact upper bound `U ≥ 1` on `Icc s₀ S`
  have hca : ContinuousOn (fun t => refA ν (y.β t)) (Icc s₀ S) := fun t ht => by
    obtain ⟨_, _, _, _, da, _, _, _, _, _, _, _, _⟩ := hC (y.β t) (hβ_C t ht) ν hν
    exact da.continuousAt.comp_continuousWithinAt (hctx.cont_β t ht)
  have hcμ : ContinuousOn (fun t => refMu ν (y.β t)) (Icc s₀ S) := fun t ht => by
    obtain ⟨_, _, _, _, _, _, _, _, _, dμ, _, _, _⟩ := hC (y.β t) (hβ_C t ht) ν hν
    exact dμ.continuousAt.comp_continuousWithinAt (hctx.cont_β t ht)
  have hcP : ContinuousOn (fun t => refP ν (y.β t)) (Icc s₀ S) := fun t ht => by
    obtain ⟨_, hPd, _⟩ := (hF (y.β t) (hβ_F t ht) ν hν).2.2.2.2.2.2.2.2.2.2
    exact hPd.continuousAt.comp_continuousWithinAt (hctx.cont_β t ht)
  have hceps : ContinuousOn (fun t => (y.state t).eps ν ρ) (Icc s₀ S) := by
    refine chartPathCtx_continuousOn_eps hctx.toChartPathCtx (fun β hβ' => ?_) hβ_C
    obtain ⟨_, _, _, _, da, _, _, _, _, dμ, _, _, _⟩ := hC β hβ' ν hν
    exact ⟨da.continuousAt, dμ.continuousAt⟩
  have hcJ : ContinuousOn (fun t => y.factorJ ν ρ s₀ t) (Icc s₀ S) := fun t ht =>
    (chartPathCtx_hasDerivWithinAt_factorJ hctx.s₀_lt_s₁ hceps ht).continuousWithinAt
  have hcJinv : ContinuousOn (fun t => (y.factorJ ν ρ s₀ t)⁻¹) (Icc s₀ S) :=
    hcJ.inv₀ fun t _ => (Real.exp_pos _).ne'
  have hmaj_cont : ContinuousOn (fun t =>
      y.β t + refA ν (y.β t) + refP ν (y.β t) + refMu ν (y.β t) + (y.factorJ ν ρ s₀ t)⁻¹) (Icc s₀ S) :=
    (((hctx.cont_β.add hca).add hcP).add hcμ).add hcJinv
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hmaj_cont
  set U : ℝ := max (max 1 M0) (max as (max Ps (max μs (y.β s))))
  have hU1 : 1 ≤ U := (le_max_left 1 M0).trans (le_max_left _ _)
  have hU0 : 0 < U := by linarith only [hU1]
  have has_U : as ≤ U := (le_max_left _ _).trans (le_max_right _ _)
  have hPs_U : Ps ≤ U := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hμs_U : μs ≤ U := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hβs_U : y.β s ≤ U := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hU_t : ∀ t ∈ Icc s₀ S,
      y.β t ≤ U ∧ refA ν (y.β t) ≤ U ∧ refP ν (y.β t) ≤ U ∧ refMu ν (y.β t) ≤ U ∧
      (y.factorJ ν ρ s₀ t)⁻¹ ≤ U := fun t ht => by
    have hFt := hF (y.β t) (hβ_F t ht) ν hν
    have hβt0 : 0 < y.β t := by linarith only [hβ_16 t ht]
    have hat0 : 0 < refA ν (y.β t) := by linarith only [hFt.1]
    have hPt0 : 0 < refP ν (y.β t) := by linarith only [hFt.2.2.2.1]
    have hμt0 : 0 < refMu ν (y.β t) := hFt.2.2.2.2.2.2.2.1
    have hJi0 : 0 < (y.factorJ ν ρ s₀ t)⁻¹ := inv_pos.mpr (Real.exp_pos _)
    have hbd : y.β t + refA ν (y.β t) + refP ν (y.β t) + refMu ν (y.β t) + (y.factorJ ν ρ s₀ t)⁻¹ ≤ U :=
      ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM0 t ht)).trans
        ((le_max_right 1 M0).trans (le_max_left _ _))
    exact ⟨by linarith only [hbd, hat0, hPt0, hμt0, hJi0], by linarith only [hbd, hβt0, hPt0, hμt0, hJi0],
      by linarith only [hbd, hβt0, hat0, hμt0, hJi0], by linarith only [hbd, hβt0, hat0, hPt0, hJi0],
      by linarith only [hbd, hβt0, hat0, hPt0, hμt0]⟩
  have hbhc1 : ∀ t ∈ Icc s₀ S, |(y.state t).b| + |y.h t| + |y.cVelOn ν (Icc s₀ S) t| ≤ 1 := fun t ht => by
    have h1 := hh1 ν hν (y.β t) (hβ_hh1 t ht)
    rw [PosPoly.eval_mul, show -(pExp ρ - 1) = 1 - pExp ρ by ring] at h1
    have h2 := (hH1 t ht).2.2.2.2
    change |(y.state t).b| + |y.h t| + |y.cVelOn ν (Icc s₀ S) t| ≤
      Ng.eval (refA ν (y.β t)) * (M₀.eval (refA ν (y.β t)) * (y.β t) ^ (1 - pExp ρ)) at h2
    linarith only [h1, h2]
  have hm_ind1 : ∀ (g : ℝ → ℝ), ContinuousOn g (Icc s₀ S) → Measurable (fun t => if t ∈ Icc s₀ S then g t else 0) := fun g hg => by
    have h1 : Measurable ((Icc s₀ S).piecewise g (fun _ => 0)) :=
      hg.measurable_piecewise continuousOn_const measurableSet_Icc
    have heq : (Icc s₀ S).piecewise g (fun _ => 0) = fun t => if t ∈ Icc s₀ S then g t else 0 := by
      ext t; by_cases ht : t ∈ Icc s₀ S
      · simp only [Set.piecewise_eq_of_mem _ _ _ ht, ite_eq_left ht]
      · simp only [Set.piecewise_eq_of_notMem _ _ _ ht, ite_eq_right ht]
    exact heq ▸ h1
  have hjm_cont : ∀ G : ℝ → ℝ → ℝ, ContinuousOn (Function.uncurry G) (Icc s₀ S ×ˢ univ) →
      Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then G t x else 0) := fun G hG => by
    have h1 : Measurable ((Icc s₀ S ×ˢ (univ : Set ℝ)).piecewise (Function.uncurry G) (fun _ => 0)) :=
      hG.measurable_piecewise continuousOn_const (measurableSet_Icc.prod MeasurableSet.univ)
    have heq : (Icc s₀ S ×ˢ (univ : Set ℝ)).piecewise (Function.uncurry G) (fun _ => 0) =
        Function.uncurry fun t x => if t ∈ Icc s₀ S then G t x else 0 := by
      ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
      · have htx : (t, x) ∈ Icc s₀ S ×ˢ (univ : Set ℝ) := ⟨ht, mem_univ x⟩
        simp only [Set.piecewise_eq_of_mem _ _ _ htx, Function.uncurry, ite_eq_left ht]
      · have htx : (t, x) ∉ Icc s₀ S ×ˢ (univ : Set ℝ) := fun h => ht h.1
        simp only [Set.piecewise_eq_of_notMem _ _ _ htx, Function.uncurry, ite_eq_right ht]
    exact heq ▸ h1
  have hc_profFW := hpc y s₀ S hctx.cont_β hβ_pc
  have hm_Et := hjm_cont (fun t x => profEvalE ν (y.β t) x) (Real.continuous_exp.comp_continuousOn hc_profFW.2)
  have hm_ft := hjm_cont _ hc_profFW.1
  have hm_a := hm_ind1 (fun t => refA ν (y.β t)) hca
  have hm_μ := hm_ind1 (fun t => refMu ν (y.β t)) hcμ
  have hm_Jinv := hm_ind1 (fun t => (y.factorJ ν ρ s₀ t)⁻¹) hcJinv
  have hEs_m : Measurable Es := (Real.continuous_exp.comp (continuousOn_univ.mp
    (((hAs ν hν).2.2.2.2.2.2.2 (y.β s) (hβ_As s hs)).2.2.2.2.2.2.1.2.continuousOn.comp
      continuous_abs.continuousOn fun _ _ => mem_Ici.mpr (abs_nonneg _)))).measurable
  have hfs_m : Measurable fs := (continuousOn_univ.mp
    (((hAs ν hν).2.2.2.2.2.2.2 (y.β s) (hβ_As s hs)).2.2.2.2.2.2.1.1.continuousOn.comp
      continuous_abs.continuousOn fun _ _ => mem_Ici.mpr (abs_nonneg _))).measurable
  have hFaUs_m : Measurable (refFaU ν (y.β s)) := by
    have heq : (fun x => if s ∈ Icc s₀ S then refFaU ν (y.β s) x else 0) = refFaU ν (y.β s) := by
      funext x; rw [ite_eq_left hs]
    exact heq ▸ hreg_all.hm_FaU.comp (measurable_const.prodMk measurable_id)
  have hFaVs_m : Measurable (refFaV ν (y.β s)) := by
    have heq : (fun x => if s ∈ Icc s₀ S then refFaV ν (y.β s) x else 0) = refFaV ν (y.β s) := by
      funext x; rw [ite_eq_left hs]
    exact heq ▸ hreg_all.hm_FaV.comp (measurable_const.prodMk measurable_id)
  have hF0Us_m : Measurable (refF0U ν (y.β s)) := by
    have heq : (fun x => if s ∈ Icc s₀ S then refF0U ν (y.β s) x else 0) = refF0U ν (y.β s) := by
      funext x; rw [ite_eq_left hs]
    exact heq ▸ hreg_all.hm_F0U.comp (measurable_const.prodMk measurable_id)
  -- Helper: mask any `(t, x)` function to `Icc s₀ S × Ioi 0`
  have hm_mask : ∀ (f : ℝ → ℝ → ℝ), Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then f t x else 0) →
      Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S ∧ 0 < x then f t x else 0) := fun f hf => by
    have heq : (Function.uncurry fun t x => if t ∈ Icc s₀ S ∧ 0 < x then f t x else 0) =
        (univ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry fun t x => if t ∈ Icc s₀ S then f t x else 0) := by
      ext ⟨t, x⟩; by_cases hx : 0 < x
      · have hmem : (t, x) ∈ (univ : Set ℝ) ×ˢ Ioi (0 : ℝ) := ⟨mem_univ t, hx⟩
        by_cases ht : t ∈ Icc s₀ S
        · simp only [Function.uncurry, Set.indicator_of_mem hmem, ite_eq_left (And.intro ht hx), ite_eq_left ht]
        · simp only [Function.uncurry, Set.indicator_of_mem hmem, ite_eq_right (fun h : t ∈ Icc s₀ S ∧ 0 < x => ht h.1), ite_eq_right ht]
      · have hnmem : (t, x) ∉ (univ : Set ℝ) ×ˢ Ioi (0 : ℝ) := fun h => hx h.2
        simp only [Function.uncurry, Set.indicator_of_notMem hnmem, ite_eq_right (fun h : t ∈ Icc s₀ S ∧ 0 < x => hx h.2)]
    rw [heq]; exact hf.indicator (MeasurableSet.univ.prod measurableSet_Ioi)
  -- `MemLp 2 (ouMeasure as)` for `St.phiU/V i`, `projPhiDotU/V i`, `Ss.phiU/V i`
  have hphi_mem_s : ∀ t ∈ Icc s₀ S, ∀ (hβt : βmin ≤ y.β t), ∀ i ∈ centralModes,
      MemLp (fun x => ((PF.five (y.β t) hβt).phiU i x : ℂ)) 2 (ouMeasure as) ∧
      MemLp (fun x => ((PF.five (y.β t) hβt).phiV i x : ℂ)) 2 (ouMeasure as) ∧
      MemLp (fun x => (projPhiDotU PF (y.β t) hβt i x : ℂ)) 2 (ouMeasure as) ∧
      MemLp (fun x => (projPhiDotV PF (y.β t) hβt i x : ℂ)) 2 (ouMeasure as) := fun t ht hβt i hi => by
    have hm_t := hreg_all.hm_modes i hi
    have h34_t := h34_m (y.β t) hβt (hβ_34 t ht) i hi
    have h1 : Measurable ((PF.five (y.β t) hβt).phiU i) := by
      have heq : (fun x => if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then (PF.five (y.β t) h).phiU i x else 0 else 0) =
          (PF.five (y.β t) hβt).phiU i := by funext x; rw [ite_eq_left ht, dite_eq_left hβt]
      exact heq ▸ hm_t.1.comp (measurable_const.prodMk measurable_id)
    have h2 : Measurable ((PF.five (y.β t) hβt).phiV i) := by
      have heq : (fun x => if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then (PF.five (y.β t) h).phiV i x else 0 else 0) =
          (PF.five (y.β t) hβt).phiV i := by funext x; rw [ite_eq_left ht, dite_eq_left hβt]
      exact heq ▸ hm_t.2.1.comp (measurable_const.prodMk measurable_id)
    have h3 : Measurable (projPhiDotU PF (y.β t) hβt i) := by
      have heq : (fun x => if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then projPhiDotU PF (y.β t) h i x else 0 else 0) =
          projPhiDotU PF (y.β t) hβt i := by funext x; rw [ite_eq_left ht, dite_eq_left hβt]
      exact heq ▸ hm_t.2.2.1.comp (measurable_const.prodMk measurable_id)
    have h4 : Measurable (projPhiDotV PF (y.β t) hβt i) := by
      have heq : (fun x => if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then projPhiDotV PF (y.β t) h i x else 0 else 0) =
          projPhiDotV PF (y.β t) hβt i := by funext x; rw [ite_eq_left ht, dite_eq_left hβt]
      exact heq ▸ hm_t.2.2.2.comp (measurable_const.prodMk measurable_id)
    exact ⟨memLp_ouMeasure_of_poly_bound (M := N34.eval (refA ν (y.β t)) * √(refP ν (y.β t))) has0 2 h1 fun x hx => by linarith only [h34_t.1 x hx, abs_nonneg ((PF.five (y.β t) hβt).phiV i x)],
      memLp_ouMeasure_of_poly_bound (M := N34.eval (refA ν (y.β t)) * √(refP ν (y.β t))) has0 2 h2 fun x hx => by linarith only [h34_t.1 x hx, abs_nonneg ((PF.five (y.β t) hβt).phiU i x)],
      memLp_ouMeasure_of_poly_bound (M := N34.eval (refA ν (y.β t)) * √(refP ν (y.β t))) has0 2 h3 fun x hx => by linarith only [h34_t.2.2.1 x hx, abs_nonneg (projPhiDotV PF (y.β t) hβt i x)],
      memLp_ouMeasure_of_poly_bound (M := N34.eval (refA ν (y.β t)) * √(refP ν (y.β t))) has0 2 h4 fun x hx => by linarith only [h34_t.2.2.1 x hx, abs_nonneg (projPhiDotU PF (y.β t) hβt i x)]⟩
  -- Opaque `0 < x`-masked `gu_m, gv_m` (opaque existential prevents `whnf` unfolding `Fin 9` sums!)
  obtain ⟨gu_m, gv_m, hgu_m_meas, hgv_m_meas, hgu_m_bd, hgu_m_eq, hgu_m_zero⟩ :
      ∃ gu_m gv_m : ℝ → ℝ → ℝ,
        Measurable (Function.uncurry gu_m) ∧
        Measurable (Function.uncurry gv_m) ∧
        (∀ t ∈ Icc s₀ S, ∀ x ≥ 0, |gu_m t x| + |gv_m t x| ≤ (9 * C_A) * (1 + x) ^ mA) ∧
        (∀ t ∈ Icc s₀ S, ∀ x > 0,
          gu_m t x = y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t x ∧
          gv_m t x = y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t x) ∧
        (∀ t x, ¬ (t ∈ Icc s₀ S ∧ 0 < x) → gu_m t x = 0 ∧ gv_m t x = 0) := by
    refine ⟨fun t x => ∑ k : Fin 9, if t ∈ Icc s₀ S ∧ 0 < x then gU k t x else 0,
      fun t x => ∑ k : Fin 9, if t ∈ Icc s₀ S ∧ 0 < x then gV k t x else 0, ?_, ?_, ?_, ?_, ?_⟩
    · have heq : Function.uncurry (fun t x => ∑ k : Fin 9, if t ∈ Icc s₀ S ∧ 0 < x then gU k t x else 0) =
          fun p : ℝ × ℝ => ∑ k : Fin 9, Function.uncurry (fun t x => if t ∈ Icc s₀ S ∧ 0 < x then gU k t x else 0) p := by
        ext ⟨t, x⟩; rfl
      rw [heq]; exact Finset.measurable_sum Finset.univ fun k _ => (hA_meas_bd k).1
    · have heq : Function.uncurry (fun t x => ∑ k : Fin 9, if t ∈ Icc s₀ S ∧ 0 < x then gV k t x else 0) =
          fun p : ℝ × ℝ => ∑ k : Fin 9, Function.uncurry (fun t x => if t ∈ Icc s₀ S ∧ 0 < x then gV k t x else 0) p := by
        ext ⟨t, x⟩; rfl
      rw [heq]; exact Finset.measurable_sum Finset.univ fun k _ => (hA_meas_bd k).2.1
    · intro t ht x hx
      have hu : |∑ k : Fin 9, if t ∈ Icc s₀ S ∧ 0 < x then gU k t x else 0| ≤
          ∑ k : Fin 9, |if t ∈ Icc s₀ S ∧ 0 < x then gU k t x else 0| := Finset.abs_sum_le_sum_abs _ _
      have hv : |∑ k : Fin 9, if t ∈ Icc s₀ S ∧ 0 < x then gV k t x else 0| ≤
          ∑ k : Fin 9, |if t ∈ Icc s₀ S ∧ 0 < x then gV k t x else 0| := Finset.abs_sum_le_sum_abs _ _
      have hsum : (∑ k : Fin 9, |if t ∈ Icc s₀ S ∧ 0 < x then gU k t x else 0|) +
          (∑ k : Fin 9, |if t ∈ Icc s₀ S ∧ 0 < x then gV k t x else 0|) ≤
          ∑ _k : Fin 9, C_A * (1 + x) ^ mA := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ => ?_
        by_cases hpos : 0 < x
        · rw [ite_eq_left (And.intro ht hpos), ite_eq_left (And.intro ht hpos)]
          exact (hA_meas_bd k).2.2 t ht x hx
        · rw [ite_eq_right (fun h : t ∈ Icc s₀ S ∧ 0 < x => hpos h.2),
            ite_eq_right (fun h : t ∈ Icc s₀ S ∧ 0 < x => hpos h.2), abs_zero, add_zero]
          positivity
      have h9 : (∑ _k : Fin 9, C_A * (1 + x) ^ mA) = 9 * C_A * (1 + x) ^ mA := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
      linarith only [hu, hv, hsum, h9]
    · intro t ht x hx
      have hs9 := hgu_sum t ht x
      simp only [ite_eq_left (And.intro ht hx)]
      exact ⟨hs9.1.symm, hs9.2.symm⟩
    · intro t x htx
      simp only [ite_eq_right htx, Finset.sum_const_zero, and_self]
  -- Measurability & uniform bound of `St.psiFn i gu gv` (`i ∈ centralModes`)
  set CgwA : ℝ := √(∫ x in Ioi (0 : ℝ), (1 + x) ^ ((2 * mA : ℕ) : ℝ) * gw 1 x)
  have hCgwA_nn : 0 ≤ CgwA := Real.sqrt_nonneg _
  have hpsi_gu_m : ∀ i ∈ centralModes,
      Measurable (fun t => if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then
        (PF.five (y.β t) h).psiFn i (y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t)
          (y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t) else 0 else 0) := fun i hi => by
    have h1 := ((h34_meas.2.2.2.2.2.2.2 i hi).2.2.2.2 s₀ S y.β gu_m gv_m (9 * C_A) mA
      hctx.s₀_lt_s₁ hctx.cont_β hβ_34 hgu_m_meas hgv_m_meas hgu_m_bd).1
    have heq : (Icc s₀ S).indicator (fun t => if h : βmin ≤ y.β t then (PF.five (y.β t) h).psiFn i (gu_m t) (gv_m t) else 0) =
        fun t => if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then
          (PF.five (y.β t) h).psiFn i (y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t)
            (y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t) else 0 else 0 := by
      ext t; by_cases ht : t ∈ Icc s₀ S
      · have hβt := hβ_min t ht
        simp only [Set.indicator_of_mem ht, ite_eq_left ht, dite_eq_left hβt]
        exact psiFn_congr_pos (PF.five (y.β t) hβt) i (fun x hx => (hgu_m_eq t ht x hx).1)
          (fun x hx => (hgu_m_eq t ht x hx).2)
      · simp only [Set.indicator_of_notMem ht, ite_eq_right ht]
    exact heq ▸ h1
  have hpsi_gu_bd : ∀ t ∈ Icc s₀ S, ∀ (hβt : βmin ≤ y.β t), ∀ i ∈ centralModes,
      |(PF.five (y.β t) hβt).psiFn i (y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t)
        (y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t)| ≤ Ncr.eval U * (9 * C_A * CgwA) := fun t ht hβt i hi => by
    have hFt := hF (y.β t) (hβ_F t ht) ν hν
    have hat1 : 1 ≤ refA ν (y.β t) := by linarith only [hFt.1]
    have hat0 : 0 < refA ν (y.β t) := by linarith only [hFt.1]
    rw [← psiFn_congr_pos (PF.five (y.β t) hβt) i (fun x hx => (hgu_m_eq t ht x hx).1)
      (fun x hx => (hgu_m_eq t ht x hx).2)]
    have hmu : Measurable (gu_m t) := hgu_m_meas.comp (measurable_const.prodMk measurable_id)
    have hmv : Measurable (gv_m t) := hgv_m_meas.comp (measurable_const.prodMk measurable_id)
    have hmemU := memLp_ouMeasure_of_poly_bound (M := 9 * C_A) hat0 mA hmu fun x hx =>
      (le_add_of_nonneg_right (abs_nonneg _)).trans (hgu_m_bd t ht x hx)
    have hmemV := memLp_ouMeasure_of_poly_bound (M := 9 * C_A) hat0 mA hmv fun x hx =>
      (le_add_of_nonneg_left (abs_nonneg _)).trans (hgu_m_bd t ht x hx)
    have h1 := abs_psiFn_le_opNorm_mul_x2Norm (PF.five (y.β t) hβt) i hmemU hmemV
    have h2 : ‖(PF.five (y.β t) hβt).psi i‖ ≤ Ncr.eval U :=
      (((hcr_bd (y.β t) hβt (hβ_cr t ht)).1 i hi).2.2.1).trans (Ncr.eval_mono hat0.le (hU_t t ht).2.1)
    have h3 : x2Norm (refA ν (y.β t)) (gu_m t) (gv_m t) ≤ 9 * C_A * CgwA :=
      x2Norm_le_of_poly_bound hat1 (by positivity) mA hmu hmv (hgu_m_bd t ht)
    exact h1.trans (mul_le_mul h2 h3 (x2Norm_nonneg _ _ _) (Ncr.eval_nonneg hU0.le))
  -- Measurability & uniform bound for C3's `Ss.psiFn i (Ru - k*(FaUt - FaUs)) (...)`
  let c3u : ℝ → ℝ → ℝ := fun t x =>
    if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then
      (y.state t).remRu PF ρ χ F T h x - y.k t * (refFaU ν (y.β t) x - refFaU ν (y.β s) x) else 0 else 0
  let c3v : ℝ → ℝ → ℝ := fun t x =>
    if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then
      (y.state t).remRv PF ρ χ F T h x - y.k t * (refFaV ν (y.β t) x - refFaV ν (y.β s) x) else 0 else 0
  have hc3u_m : Measurable (Function.uncurry c3u) := by
    have heq : Function.uncurry c3u = fun (p : ℝ × ℝ) =>
        (if p.1 ∈ Icc s₀ S then if h : βmin ≤ y.β p.1 then (y.state p.1).remRu PF ρ χ F T h p.2 else 0 else 0) -
        (if p.1 ∈ Icc s₀ S then y.k p.1 else 0) * ((if p.1 ∈ Icc s₀ S then refFaU ν (y.β p.1) p.2 else 0) - refFaU ν (y.β s) p.2) := by
      ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
      · have hβt := hβ_min t ht
        simp only [Function.uncurry, c3u, ite_eq_left ht, dite_eq_left hβt]
      · simp only [Function.uncurry, c3u, ite_eq_right ht, zero_mul, sub_zero]
    rw [heq]; exact hreg_all.hm_Ru.sub ((hreg_all.hm_k.comp measurable_fst).mul (hreg_all.hm_FaU.sub (hFaUs_m.comp measurable_snd)))
  have hc3v_m : Measurable (Function.uncurry c3v) := by
    have heq : Function.uncurry c3v = fun (p : ℝ × ℝ) =>
        (if p.1 ∈ Icc s₀ S then if h : βmin ≤ y.β p.1 then (y.state p.1).remRv PF ρ χ F T h p.2 else 0 else 0) -
        (if p.1 ∈ Icc s₀ S then y.k p.1 else 0) * ((if p.1 ∈ Icc s₀ S then refFaV ν (y.β p.1) p.2 else 0) - refFaV ν (y.β s) p.2) := by
      ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
      · have hβt := hβ_min t ht
        simp only [Function.uncurry, c3v, ite_eq_left ht, dite_eq_left hβt]
      · simp only [Function.uncurry, c3v, ite_eq_right ht, zero_mul, sub_zero]
    rw [heq]; exact hreg_all.hm_Rv.sub ((hreg_all.hm_k.comp measurable_fst).mul (hreg_all.hm_FaV.sub (hFaVs_m.comp measurable_snd)))
  set C_c3_in : ℝ := tp.CP.eval U * U + tp.K.eval U * (2 * Ncol.eval U * U)
  have hCc3_in_nn : 0 ≤ C_c3_in := by
    have := tp.CP.eval_nonneg hU0.le; have := tp.K.eval_nonneg hU0.le; have := Ncol.eval_nonneg hU0.le; positivity
  have hc3_bd : ∀ t ∈ Icc s₀ S, ∀ x ≥ 0, |c3u t x| + |c3v t x| ≤ C_c3_in * (1 + x) ^ 2 := fun t ht x hx => by
    have hβt := hβ_min t ht
    have hFt := hF (y.β t) (hβ_F t ht) ν hν
    have hPt0 : 0 < refP ν (y.β t) := by linarith only [hFt.2.2.2.1]
    have hT := hTube t ht hβt; simp only [state_a_eq, state_P_eq] at hT
    have hΔ1 : deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) ≤ 1 := (hsc_all t ht).2.2.2.2.1
    have hR_le : |(y.state t).remRu PF ρ χ F T hβt x| + |(y.state t).remRv PF ρ χ F T hβt x| ≤ tp.CP.eval U * U * (1 + x) ^ 2 := by
      have h1 : |(y.state t).remRu PF ρ χ F T hβt x| + |(y.state t).remRv PF ρ χ F T hβt x| ≤
          tp.CP.eval (refA ν (y.β t)) * refP ν (y.β t) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) * (1 + x) ^ 2 := by
        linarith only [hT.2.2.2.1 x hx, abs_nonneg ((y.state t).filtWu PF ρ χ F T hβt x), abs_nonneg ((y.state t).filtWv PF ρ χ F T hβt x)]
      have h2 := mul_le_of_le_one_right (mul_nonneg (tp.CP.eval_nonneg (by linarith only [hFt.1])) hPt0.le) hΔ1
      exact h1.trans (mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul (tp.CP.eval_mono (by linarith only [hFt.1]) (hU_t t ht).2.1)
        (hU_t t ht).2.2.1 hPt0.le (tp.CP.eval_nonneg hU0.le))) (sq_nonneg _))
    have hk_le : |y.k t| ≤ tp.K.eval U :=
      (hT.2.2.2.2.1.trans (mul_le_of_le_one_right (tp.K.eval_nonneg (by linarith only [hFt.1])) hΔ1)).trans
        (tp.K.eval_mono (by linarith only [hFt.1]) (hU_t t ht).2.1)
    have hFat := ((hcol (y.β t) hβt (hβ_col t ht)).2.1 x hx).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (Ncol.eval_mono (by linarith only [hFt.1]) (hU_t t ht).2.1) (hU_t t ht).2.2.1 hPt0.le (Ncol.eval_nonneg hU0.le)) (by linarith only [hx]))
    have hFas := ((hcol (y.β s) hβs (hβ_col s hs)).2.1 x hx).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (Ncol.eval_mono has0.le has_U) hPs_U hPs0.le (Ncol.eval_nonneg hU0.le)) (by linarith only [hx]))
    have hFdiff : |refFaU ν (y.β t) x - refFaU ν (y.β s) x| + |refFaV ν (y.β t) x - refFaV ν (y.β s) x| ≤
        2 * Ncol.eval U * U * (1 + x) ^ 2 := by
      have h1x : 1 + x ≤ (1 + x) ^ 2 := by nlinarith only [hx]
      have h1 : |refFaU ν (y.β t) x - refFaU ν (y.β s) x| + |refFaV ν (y.β t) x - refFaV ν (y.β s) x| ≤ 2 * Ncol.eval U * U * (1 + x) := by
        linarith only [abs_sub (refFaU ν (y.β t) x) (refFaU ν (y.β s) x), abs_sub (refFaV ν (y.β t) x) (refFaV ν (y.β s) x), hFat, hFas]
      exact h1.trans (mul_le_mul_of_nonneg_left h1x (by have := Ncol.eval_nonneg hU0.le; positivity))
    simp only [c3u, c3v, ite_eq_left ht, dite_eq_left hβt]
    have htu := abs_sub ((y.state t).remRu PF ρ χ F T hβt x) (y.k t * (refFaU ν (y.β t) x - refFaU ν (y.β s) x))
    have htv := abs_sub ((y.state t).remRv PF ρ χ F T hβt x) (y.k t * (refFaV ν (y.β t) x - refFaV ν (y.β s) x))
    rw [abs_mul] at htu htv
    have hm := mul_le_mul hk_le hFdiff (add_nonneg (abs_nonneg _) (abs_nonneg _)) (tp.K.eval_nonneg hU0.le)
    rw [mul_add] at hm
    simp only [C_c3_in, add_mul, mul_assoc] at hR_le hm ⊢; linarith only [htu, htv, hR_le, hm]
  have hc3_mem_s : ∀ t ∈ Icc s₀ S,
      MemLp (fun x => (c3u t x : ℂ)) 2 (ouMeasure as) ∧ MemLp (fun x => (c3v t x : ℂ)) 2 (ouMeasure as) := fun t ht =>
    ⟨memLp_ouMeasure_of_poly_bound (M := C_c3_in) has0 2 (hc3u_m.comp (measurable_const.prodMk measurable_id))
        fun x hx => by linarith only [hc3_bd t ht x hx, abs_nonneg (c3v t x)],
     memLp_ouMeasure_of_poly_bound (M := C_c3_in) has0 2 (hc3v_m.comp (measurable_const.prodMk measurable_id))
        fun x hx => by linarith only [hc3_bd t ht x hx, abs_nonneg (c3u t x)]⟩
  have hpsi_c3_m : ∀ i ∈ centralModes,
      Measurable (fun t => if t ∈ Icc s₀ S then Ss.psiFn i (c3u t) (c3v t) else 0) := fun i hi => by
    have h1 := ((h34_meas.2.2.2.2.2.2.2 i hi).2.2.2.2 s₀ S (fun _ => y.β s) c3u c3v C_c3_in 2
      hctx.s₀_lt_s₁ continuousOn_const (fun _ _ => hβ_34 s hs) hc3u_m hc3v_m hc3_bd).1
    have heq : (Icc s₀ S).indicator (fun t => if h : βmin ≤ y.β s then (PF.five (y.β s) h).psiFn i (c3u t) (c3v t) else 0) =
        fun t => if t ∈ Icc s₀ S then Ss.psiFn i (c3u t) (c3v t) else 0 := by
      ext t; by_cases ht : t ∈ Icc s₀ S
      · simp only [Set.indicator_of_mem ht, ite_eq_left ht, dite_eq_left hβs]; rfl
      · simp only [Set.indicator_of_notMem ht, ite_eq_right ht]
    exact heq ▸ h1
  set Cgw2 : ℝ := √(∫ x in Ioi (0 : ℝ), (1 + x) ^ ((2 * 2 : ℕ) : ℝ) * gw 1 x)
  have hpsi_c3_bd : ∀ t ∈ Icc s₀ S, ∀ i ∈ centralModes,
      |Ss.psiFn i (c3u t) (c3v t)| ≤ Ncr.eval U * (C_c3_in * Cgw2) := fun t ht i hi => by
    have h1 := abs_psiFn_le_opNorm_mul_x2Norm Ss i (hc3_mem_s t ht).1 (hc3_mem_s t ht).2
    have h2 : ‖Ss.psi i‖ ≤ Ncr.eval U := (((hcr_bd (y.β s) hβs (hβ_cr s hs)).1 i hi).2.2.1).trans (Ncr.eval_mono has0.le has_U)
    have h3 : x2Norm as (c3u t) (c3v t) ≤ C_c3_in * Cgw2 :=
      x2Norm_le_of_poly_bound has1 hCc3_in_nn 2 (hc3u_m.comp (measurable_const.prodMk measurable_id))
        (hc3v_m.comp (measurable_const.prodMk measurable_id)) (hc3_bd t ht)
    exact h1.trans (mul_le_mul h2 h3 (x2Norm_nonneg _ _ _) (Ncr.eval_nonneg hU0.le))
  -- Build the 16 exact `(termU k, termV k)` terms summing to `(HJu, HJv)` on `Icc s₀ S × Ioi 0`!
  -- First prove `HJu_m, HJv_m` (masked to `Icc s₀ S × Ioi 0`) are jointly measurable and bounded by `M_HJ_pt * (1 + x) ^ mA`!
  let HJu_m : ℝ → ℝ → ℝ := fun t x =>
    if t ∈ Icc s₀ S ∧ 0 < x then
      if ht : βmin ≤ y.β t then
        dividedH_u' PF ρ χ F T y (Icc s₀ S) s₀ t ht x + defectJstU PF ρ χ F T y (Icc s₀ S) s₀ s t hβs ht x
      else 0
    else 0
  let HJv_m : ℝ → ℝ → ℝ := fun t x =>
    if t ∈ Icc s₀ S ∧ 0 < x then
      if ht : βmin ≤ y.β t then
        dividedH_v' PF ρ χ F T y (Icc s₀ S) s₀ t ht x + defectJstV PF ρ χ F T y (Icc s₀ S) s₀ s t hβs ht x
      else 0
    else 0
  -- Identity `dilOp (f / c) x = dilOp f x / c` for `c > 0`
  have hdil_div : ∀ (f : ℝ → ℝ) (c x : ℝ), dilOp (fun z => f z / c) x = dilOp f x / c := fun f c x => by
    unfold dilOp; rw [deriv_div_const]; ring
  -- C3 scaling identity `Ss.psiFn i (barR - barK*(FaUt - FaUs)) = Jt⁻¹ * Ss.psiFn i (c3u t) (c3v t)`
  have hc3_psi_eq : ∀ t ∈ Icc s₀ S, ∀ (hβt : βmin ≤ y.β t), ∀ i ∈ centralModes,
      Ss.psiFn i
        (fun z => (y.state t).remRu PF ρ χ F T hβt z / y.factorJ ν ρ s₀ t -
          (y.k t / y.factorJ ν ρ s₀ t) * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
        (fun z => (y.state t).remRv PF ρ χ F T hβt z / y.factorJ ν ρ s₀ t -
          (y.k t / y.factorJ ν ρ s₀ t) * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) =
      (y.factorJ ν ρ s₀ t)⁻¹ * Ss.psiFn i (c3u t) (c3v t) := fun t ht hβt i _ => by
    have h1 : (fun z => (y.state t).remRu PF ρ χ F T hβt z / y.factorJ ν ρ s₀ t -
        (y.k t / y.factorJ ν ρ s₀ t) * (refFaU ν (y.β t) z - refFaU ν (y.β s) z)) =
        fun z => (y.factorJ ν ρ s₀ t)⁻¹ * c3u t z := by
      funext z; dsimp only [c3u]; rw [ite_eq_left ht, dite_eq_left hβt]; ring
    have h2 : (fun z => (y.state t).remRv PF ρ χ F T hβt z / y.factorJ ν ρ s₀ t -
        (y.k t / y.factorJ ν ρ s₀ t) * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) =
        fun z => (y.factorJ ν ρ s₀ t)⁻¹ * c3v t z := by
      funext z; dsimp only [c3v]; rw [ite_eq_left ht, dite_eq_left hβt]; ring
    rw [h1, h2]
    exact psiFn_smul_of_memLp Ss i (y.factorJ ν ρ s₀ t)⁻¹ (hc3_mem_s t ht).1 (hc3_mem_s t ht).2
  -- Joint measurability of `HJu_m` and `HJv_m` via clean 6-piece sum decomposition
  have hm_s_ind : ∀ (f : ℝ → ℝ), Measurable f →
      Measurable (fun p : ℝ × ℝ => if p.1 ∈ Icc s₀ S ∧ 0 < p.2 then f p.2 else 0) := fun f hf => by
    have h1 : (fun p : ℝ × ℝ => if p.1 ∈ Icc s₀ S ∧ 0 < p.2 then f p.2 else 0) =
        (Icc s₀ S ×ˢ Ioi (0 : ℝ)).indicator (fun p : ℝ × ℝ => f p.2) := by
      ext ⟨t, x⟩; by_cases h : t ∈ Icc s₀ S ∧ 0 < x
      · have hm : (t, x) ∈ Icc s₀ S ×ˢ Ioi (0 : ℝ) := h; simp only [Set.indicator_of_mem hm, ite_eq_left h]
      · have hm : (t, x) ∉ Icc s₀ S ×ˢ Ioi (0 : ℝ) := h; simp only [Set.indicator_of_notMem hm, ite_eq_right h]
    rw [h1]; exact (hf.comp measurable_snd).indicator (measurableSet_Icc.prod measurableSet_Ioi)
  have hm_phiU_s : ∀ i ∈ centralModes, Measurable (Ss.phiU i) := fun i hi => by
    have heq' : (fun x => if s ∈ Icc s₀ S then if h : βmin ≤ y.β s then (PF.five (y.β s) h).phiU i x else 0 else 0) = Ss.phiU i := by
      funext x; rw [ite_eq_left hs, dite_eq_left hβs]
    exact heq' ▸ (hreg_all.hm_modes i hi).1.comp (measurable_const.prodMk measurable_id)
  have hm_phiV_s : ∀ i ∈ centralModes, Measurable (Ss.phiV i) := fun i hi => by
    have heq' : (fun x => if s ∈ Icc s₀ S then if h : βmin ≤ y.β s then (PF.five (y.β s) h).phiV i x else 0 else 0) = Ss.phiV i := by
      funext x; rw [ite_eq_left hs, dite_eq_left hβs]
    exact heq' ▸ (hreg_all.hm_modes i hi).2.1.comp (measurable_const.prodMk measurable_id)
  have hHJu_m_meas : Measurable (Function.uncurry HJu_m) := by
    let pJ : ℝ × ℝ → ℝ := fun p => if p.1 ∈ Icc s₀ S then (y.factorJ ν ρ s₀ p.1)⁻¹ else 0
    let mDiv : ℝ × ℝ → ℝ := fun p => pJ p *
      ((gu_m p.1 p.2 - ∑ i ∈ centralModes,
          (if p.1 ∈ Icc s₀ S then if h : βmin ≤ y.β p.1 then (PF.five (y.β p.1) h).psiFn i (y.sourceGU_u' ν ρ χ F T (Icc s₀ S) p.1) (y.sourceGU_v' ν ρ χ F T (Icc s₀ S) p.1) else 0 else 0) *
          (if p.1 ∈ Icc s₀ S ∧ 0 < p.2 then if h : βmin ≤ y.β p.1 then (PF.five (y.β p.1) h).phiU i p.2 else 0 else 0)) -
        (if p.1 ∈ Icc s₀ S then (y.state p.1).speedE ν ρ else 0) * ∑ i ∈ centralModes,
          (if p.1 ∈ Icc s₀ S then if h : βmin ≤ y.β p.1 then psiDotFn PF (y.β p.1) i ((y.state p.1).remRu PF ρ χ F T h) ((y.state p.1).remRv PF ρ χ F T h) else 0 else 0) *
          (if p.1 ∈ Icc s₀ S ∧ 0 < p.2 then if h : βmin ≤ y.β p.1 then (PF.five (y.β p.1) h).phiU i p.2 else 0 else 0) -
        (if p.1 ∈ Icc s₀ S then (y.state p.1).speedE ν ρ else 0) * ∑ i ∈ centralModes,
          (if p.1 ∈ Icc s₀ S then if h : βmin ≤ y.β p.1 then (y.state p.1).modeQ PF ρ χ F T h i else 0 else 0) *
          (if p.1 ∈ Icc s₀ S ∧ 0 < p.2 then if h : βmin ≤ y.β p.1 then projPhiDotU PF (y.β p.1) h i p.2 else 0 else 0))
    let mC1 : ℝ × ℝ → ℝ := fun p => pJ p *
      (((if p.1 ∈ Icc s₀ S then refA ν (y.β p.1) else 0) - as) *
          (if p.1 ∈ Icc s₀ S ∧ 0 < p.2 then if h : βmin ≤ y.β p.1 then dilOp ((y.state p.1).filtWu PF ρ χ F T h) p.2 else 0 else 0) +
        ((if p.1 ∈ Icc s₀ S then refMu ν (y.β p.1) else 0) - μs) *
          (if p.1 ∈ Icc s₀ S ∧ 0 < p.2 then if h : βmin ≤ y.β p.1 then (y.state p.1).filtWu PF ρ χ F T h p.2 else 0 else 0) -
        (((if p.1 ∈ Icc s₀ S then profEvalE ν (y.β p.1) p.2 else 0) - Es p.2) *
            (if p.1 ∈ Icc s₀ S ∧ 0 < p.2 then if h : βmin ≤ y.β p.1 then (y.state p.1).filtWu PF ρ χ F T h p.2 else 0 else 0) +
          ((if p.1 ∈ Icc s₀ S then profEvalE ν (y.β p.1) p.2 else 0) * (if p.1 ∈ Icc s₀ S then profF ν (y.β p.1) p.2 else 0) - Es p.2 * fs p.2) *
            (if p.1 ∈ Icc s₀ S ∧ 0 < p.2 then if h : βmin ≤ y.β p.1 then (y.state p.1).filtWv PF ρ χ F T h p.2 else 0 else 0)))
    let mC2 : ℝ × ℝ → ℝ := fun p => pJ p *
      ((if p.1 ∈ Icc s₀ S then y.k p.1 else 0) *
        (2 * (if p.1 ∈ Icc s₀ S then refA ν (y.β p.1) else 0) * (if p.1 ∈ Icc s₀ S ∧ 0 < p.2 then refFaU ν (y.β p.1) p.2 else 0) +
          2 * (if p.1 ∈ Icc s₀ S then refMu ν (y.β p.1) else 0) * (if p.1 ∈ Icc s₀ S ∧ 0 < p.2 then refF0U ν (y.β p.1) p.2 else 0) -
          2 * as * (if p.1 ∈ Icc s₀ S ∧ 0 < p.2 then refFaU ν (y.β s) p.2 else 0) -
          2 * μs * (if p.1 ∈ Icc s₀ S ∧ 0 < p.2 then refF0U ν (y.β s) p.2 else 0)))
    let mC3 : ℝ × ℝ → ℝ := fun p => pJ p *
      (∑ i ∈ centralModes, (Ss.eig i + as) * (if p.1 ∈ Icc s₀ S then Ss.psiFn i (c3u p.1) (c3v p.1) else 0) *
        (if p.1 ∈ Icc s₀ S ∧ 0 < p.2 then Ss.phiU i p.2 else 0))
    let mC4 : ℝ × ℝ → ℝ := fun p => pJ p *
      ((if p.1 ∈ Icc s₀ S then y.k p.1 else 0) * (if p.1 ∈ Icc s₀ S then (y.state p.1).speedE ν ρ else 0) *
        (if p.1 ∈ Icc s₀ S ∧ 0 < p.2 then refFaDotU ν (y.β p.1) p.2 else 0))
    let mC5 : ℝ × ℝ → ℝ := fun p => pJ p *
      (((if p.1 ∈ Icc s₀ S ∧ 0 < p.2 then refFaU ν (y.β p.1) p.2 else 0) -
          (if p.1 ∈ Icc s₀ S ∧ 0 < p.2 then refFaU ν (y.β s) p.2 else 0)) *
        ((if p.1 ∈ Icc s₀ S then derivWithin y.k (Icc s₀ S) p.1 else 0) -
          (if p.1 ∈ Icc s₀ S then (y.state p.1).eps ν ρ else 0) * (if p.1 ∈ Icc s₀ S then y.k p.1 else 0)))
    have heq : Function.uncurry HJu_m = fun p => mDiv p + (mC1 p + mC2 p + mC3 p - mC4 p - mC5 p) := by
      ext ⟨t, x⟩; by_cases htx : t ∈ Icc s₀ S ∧ 0 < x
      · have ht := htx.1; have hx := htx.2; have hβt := hβ_min t ht
        simp only [Function.uncurry, HJu_m, ite_eq_left htx, dite_eq_left hβt]
        have hD : dividedH_u' PF ρ χ F T y (Icc s₀ S) s₀ t hβt x = mDiv (t, x) := by
          dsimp only [mDiv, pJ]; simp only [ite_eq_left htx, ite_eq_left ht, dite_eq_left hβt, (hgu_m_eq t ht x hx).1]
          rfl
        have hJ : defectJstU PF ρ χ F T y (Icc s₀ S) s₀ s t hβs hβt x =
            mC1 (t, x) + mC2 (t, x) + mC3 (t, x) - mC4 (t, x) - mC5 (t, x) := by
          unfold defectJstU; dsimp only [mC1, mC2, mC3, mC4, mC5, pJ]
          simp only [ite_eq_left htx, ite_eq_left ht, dite_eq_left hβt, state_a_eq, state_mu_eq]
          have h1 : ((refA ν (y.β t) - as) * dilOp (fun z => (y.state t).filtWu PF ρ χ F T hβt z / y.factorJ ν ρ s₀ t) x +
              (refMu ν (y.β t) - μs) * ((y.state t).filtWu PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t) -
              ((profEvalE ν (y.β t) x - Es x) * ((y.state t).filtWu PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t) +
                (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * ((y.state t).filtWv PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t))) =
              (y.factorJ ν ρ s₀ t)⁻¹ * ((refA ν (y.β t) - as) * dilOp ((y.state t).filtWu PF ρ χ F T hβt) x +
                (refMu ν (y.β t) - μs) * (y.state t).filtWu PF ρ χ F T hβt x -
                ((profEvalE ν (y.β t) x - Es x) * (y.state t).filtWu PF ρ χ F T hβt x +
                  (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * (y.state t).filtWv PF ρ χ F T hβt x)) := by
            rw [hdil_div]; exact ring_c1u_inv _ _ _ _ _ _ _ _
          have h2 : y.k t / y.factorJ ν ρ s₀ t * (2 * refA ν (y.β t) * refFaU ν (y.β t) x + 2 * refMu ν (y.β t) * refF0U ν (y.β t) x -
              2 * as * refFaU ν (y.β s) x - 2 * μs * refF0U ν (y.β s) x) =
              (y.factorJ ν ρ s₀ t)⁻¹ * (y.k t * (2 * refA ν (y.β t) * refFaU ν (y.β t) x + 2 * refMu ν (y.β t) * refF0U ν (y.β t) x -
                2 * as * refFaU ν (y.β s) x - 2 * μs * refF0U ν (y.β s) x)) := by ring
          have h3 : (∑ i ∈ centralModes, (Ss.eig i + as) *
              Ss.psiFn i (fun z => (y.state t).remRu PF ρ χ F T hβt z / y.factorJ ν ρ s₀ t -
                y.k t / y.factorJ ν ρ s₀ t * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
                (fun z => (y.state t).remRv PF ρ χ F T hβt z / y.factorJ ν ρ s₀ t -
                y.k t / y.factorJ ν ρ s₀ t * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) * Ss.phiU i x) =
              (y.factorJ ν ρ s₀ t)⁻¹ * ∑ i ∈ centralModes, (Ss.eig i + as) * Ss.psiFn i (c3u t) (c3v t) * Ss.phiU i x := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_; rw [hc3_psi_eq t ht hβt i hi]; ring
          have h4 : y.k t / y.factorJ ν ρ s₀ t * (y.state t).speedE ν ρ * refFaDotU ν (y.β t) x =
              (y.factorJ ν ρ s₀ t)⁻¹ * (y.k t * (y.state t).speedE ν ρ * refFaDotU ν (y.β t) x) := by ring
          have h5 : (refFaU ν (y.β t) x - refFaU ν (y.β s) x) * ((derivWithin y.k (Icc s₀ S) t - (y.state t).eps ν ρ * y.k t) / y.factorJ ν ρ s₀ t) =
              (y.factorJ ν ρ s₀ t)⁻¹ * ((refFaU ν (y.β t) x - refFaU ν (y.β s) x) * (derivWithin y.k (Icc s₀ S) t - (y.state t).eps ν ρ * y.k t)) := by ring
          rw [h1, h2, h3, h4, h5]
        rw [hD, hJ]
      · simp only [Function.uncurry, HJu_m, ite_eq_right htx]
        have hgm0 : gu_m t x = 0 := (hgu_m_zero t x htx).1
        have hD0 : mDiv (t, x) = 0 := by dsimp only [mDiv]; simp only [hgm0, ite_eq_right htx, mul_zero, Finset.sum_const_zero, sub_self]
        have h10 : mC1 (t, x) = 0 := by dsimp only [mC1]; simp only [ite_eq_right htx, mul_zero, add_zero, sub_self]
        have h20 : mC2 (t, x) = 0 := by dsimp only [mC2]; simp only [ite_eq_right htx, mul_zero, add_zero, sub_self]
        have h30 : mC3 (t, x) = 0 := by dsimp only [mC3]; simp only [ite_eq_right htx, mul_zero, Finset.sum_const_zero]
        have h40 : mC4 (t, x) = 0 := by dsimp only [mC4]; simp only [ite_eq_right htx, mul_zero]
        have h50 : mC5 (t, x) = 0 := by dsimp only [mC5]; simp only [ite_eq_right htx, sub_self, zero_mul, mul_zero]
        rw [hD0, h10, h20, h30, h40, h50]; ring
    rw [heq]
    have hpJ : Measurable pJ := hm_Jinv.comp measurable_fst
    have hmDiv : Measurable mDiv := hpJ.mul (((hgu_m_meas.sub
      (Finset.measurable_sum centralModes fun i hi => ((hpsi_gu_m i hi).comp measurable_fst).mul (hm_mask _ (hreg_all.hm_modes i hi).1))).sub
      ((hreg_all.hm_e.comp measurable_fst).mul
        (Finset.measurable_sum centralModes fun i hi => ((hreg_all.hm_qpsi i hi).2.comp measurable_fst).mul (hm_mask _ (hreg_all.hm_modes i hi).1)))).sub
      ((hreg_all.hm_e.comp measurable_fst).mul
        (Finset.measurable_sum centralModes fun i hi => ((hreg_all.hm_qpsi i hi).1.comp measurable_fst).mul (hm_mask _ (hreg_all.hm_modes i hi).2.2.1))))
    have hmC1 : Measurable mC1 := hpJ.mul (((((hm_a.comp measurable_fst).sub measurable_const).mul hreg_all.hm_DWu).add
      (((hm_μ.comp measurable_fst).sub measurable_const).mul (hm_mask _ hreg_all.hm_Wu))).sub
      (((hm_Et.sub (hEs_m.comp measurable_snd)).mul (hm_mask _ hreg_all.hm_Wu)).add
        (((hm_Et.mul hm_ft).sub ((hEs_m.mul hfs_m).comp measurable_snd)).mul (hm_mask _ hreg_all.hm_Wv))))
    have hmC2 : Measurable mC2 := hpJ.mul ((hreg_all.hm_k.comp measurable_fst).mul
      (((((measurable_const.mul (hm_a.comp measurable_fst)).mul (hm_mask _ hreg_all.hm_FaU)).add
        ((measurable_const.mul (hm_μ.comp measurable_fst)).mul (hm_mask _ hreg_all.hm_F0U))).sub
        (measurable_const.mul (hm_s_ind _ hFaUs_m))).sub (measurable_const.mul (hm_s_ind _ hF0Us_m))))
    have hmC3 : Measurable mC3 := hpJ.mul (Finset.measurable_sum centralModes fun i hi =>
      (measurable_const.mul ((hpsi_c3_m i hi).comp measurable_fst)).mul (hm_s_ind _ (hm_phiU_s i hi)))
    have hmC4 : Measurable mC4 := hpJ.mul (((hreg_all.hm_k.comp measurable_fst).mul (hreg_all.hm_e.comp measurable_fst)).mul (hm_mask _ hreg_all.hm_FaDotU))
    have hmC5 : Measurable mC5 := hpJ.mul (((hm_mask _ hreg_all.hm_FaU).sub (hm_s_ind _ hFaUs_m)).mul
      ((hreg_all.hm_k'.comp measurable_fst).sub ((hreg_all.hm_ε.comp measurable_fst).mul (hreg_all.hm_k.comp measurable_fst))))
    exact hmDiv.add ((((hmC1.add hmC2).add hmC3).sub hmC4).sub hmC5)
  have hHJv_m_meas : Measurable (Function.uncurry HJv_m) := by
    let pJ : ℝ × ℝ → ℝ := fun p => if p.1 ∈ Icc s₀ S then (y.factorJ ν ρ s₀ p.1)⁻¹ else 0
    let mDiv : ℝ × ℝ → ℝ := fun p => pJ p *
      ((gv_m p.1 p.2 - ∑ i ∈ centralModes,
          (if p.1 ∈ Icc s₀ S then if h : βmin ≤ y.β p.1 then (PF.five (y.β p.1) h).psiFn i (y.sourceGU_u' ν ρ χ F T (Icc s₀ S) p.1) (y.sourceGU_v' ν ρ χ F T (Icc s₀ S) p.1) else 0 else 0) *
          (if p.1 ∈ Icc s₀ S ∧ 0 < p.2 then if h : βmin ≤ y.β p.1 then (PF.five (y.β p.1) h).phiV i p.2 else 0 else 0)) -
        (if p.1 ∈ Icc s₀ S then (y.state p.1).speedE ν ρ else 0) * ∑ i ∈ centralModes,
          (if p.1 ∈ Icc s₀ S then if h : βmin ≤ y.β p.1 then psiDotFn PF (y.β p.1) i ((y.state p.1).remRu PF ρ χ F T h) ((y.state p.1).remRv PF ρ χ F T h) else 0 else 0) *
          (if p.1 ∈ Icc s₀ S ∧ 0 < p.2 then if h : βmin ≤ y.β p.1 then (PF.five (y.β p.1) h).phiV i p.2 else 0 else 0) -
        (if p.1 ∈ Icc s₀ S then (y.state p.1).speedE ν ρ else 0) * ∑ i ∈ centralModes,
          (if p.1 ∈ Icc s₀ S then if h : βmin ≤ y.β p.1 then (y.state p.1).modeQ PF ρ χ F T h i else 0 else 0) *
          (if p.1 ∈ Icc s₀ S ∧ 0 < p.2 then if h : βmin ≤ y.β p.1 then projPhiDotV PF (y.β p.1) h i p.2 else 0 else 0))
    let mC1 : ℝ × ℝ → ℝ := fun p => pJ p *
      (((if p.1 ∈ Icc s₀ S then refA ν (y.β p.1) else 0) - as) *
          (if p.1 ∈ Icc s₀ S ∧ 0 < p.2 then if h : βmin ≤ y.β p.1 then dilOp ((y.state p.1).filtWv PF ρ χ F T h) p.2 else 0 else 0) +
        ν⁻¹ * (((if p.1 ∈ Icc s₀ S then profEvalE ν (y.β p.1) p.2 else 0) - Es p.2) *
            (if p.1 ∈ Icc s₀ S ∧ 0 < p.2 then if h : βmin ≤ y.β p.1 then (y.state p.1).filtWu PF ρ χ F T h p.2 else 0 else 0) +
          ((if p.1 ∈ Icc s₀ S then profEvalE ν (y.β p.1) p.2 else 0) * (if p.1 ∈ Icc s₀ S then profF ν (y.β p.1) p.2 else 0) - Es p.2 * fs p.2) *
            (if p.1 ∈ Icc s₀ S ∧ 0 < p.2 then if h : βmin ≤ y.β p.1 then (y.state p.1).filtWv PF ρ χ F T h p.2 else 0 else 0)))
    let mC2 : ℝ × ℝ → ℝ := fun p => pJ p *
      ((if p.1 ∈ Icc s₀ S then y.k p.1 else 0) *
        (2 * (if p.1 ∈ Icc s₀ S then refA ν (y.β p.1) else 0) * (if p.1 ∈ Icc s₀ S ∧ 0 < p.2 then refFaV ν (y.β p.1) p.2 else 0) -
          2 * as * (if p.1 ∈ Icc s₀ S ∧ 0 < p.2 then refFaV ν (y.β s) p.2 else 0)))
    let mC3 : ℝ × ℝ → ℝ := fun p => pJ p *
      (∑ i ∈ centralModes, (Ss.eig i + as) * (if p.1 ∈ Icc s₀ S then Ss.psiFn i (c3u p.1) (c3v p.1) else 0) *
        (if p.1 ∈ Icc s₀ S ∧ 0 < p.2 then Ss.phiV i p.2 else 0))
    let mC4 : ℝ × ℝ → ℝ := fun p => pJ p *
      ((if p.1 ∈ Icc s₀ S then y.k p.1 else 0) * (if p.1 ∈ Icc s₀ S then (y.state p.1).speedE ν ρ else 0) *
        (if p.1 ∈ Icc s₀ S ∧ 0 < p.2 then refFaDotV ν (y.β p.1) p.2 else 0))
    let mC5 : ℝ × ℝ → ℝ := fun p => pJ p *
      (((if p.1 ∈ Icc s₀ S ∧ 0 < p.2 then refFaV ν (y.β p.1) p.2 else 0) -
          (if p.1 ∈ Icc s₀ S ∧ 0 < p.2 then refFaV ν (y.β s) p.2 else 0)) *
        ((if p.1 ∈ Icc s₀ S then derivWithin y.k (Icc s₀ S) p.1 else 0) -
          (if p.1 ∈ Icc s₀ S then (y.state p.1).eps ν ρ else 0) * (if p.1 ∈ Icc s₀ S then y.k p.1 else 0)))
    have heq : Function.uncurry HJv_m = fun p => mDiv p + (mC1 p + mC2 p + mC3 p - mC4 p - mC5 p) := by
      ext ⟨t, x⟩; by_cases htx : t ∈ Icc s₀ S ∧ 0 < x
      · have ht := htx.1; have hx := htx.2; have hβt := hβ_min t ht
        simp only [Function.uncurry, HJv_m, ite_eq_left htx, dite_eq_left hβt]
        have hD : dividedH_v' PF ρ χ F T y (Icc s₀ S) s₀ t hβt x = mDiv (t, x) := by
          dsimp only [mDiv, pJ]; simp only [ite_eq_left htx, ite_eq_left ht, dite_eq_left hβt, (hgu_m_eq t ht x hx).2]
          rfl
        have hJ : defectJstV PF ρ χ F T y (Icc s₀ S) s₀ s t hβs hβt x =
            mC1 (t, x) + mC2 (t, x) + mC3 (t, x) - mC4 (t, x) - mC5 (t, x) := by
          unfold defectJstV; dsimp only [mC1, mC2, mC3, mC4, mC5, pJ]
          simp only [ite_eq_left htx, ite_eq_left ht, dite_eq_left hβt, state_a_eq]
          have h1 : ((refA ν (y.β t) - as) * dilOp (fun z => (y.state t).filtWv PF ρ χ F T hβt z / y.factorJ ν ρ s₀ t) x +
              ν⁻¹ * ((profEvalE ν (y.β t) x - Es x) * ((y.state t).filtWu PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t) +
                (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * ((y.state t).filtWv PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t))) =
              (y.factorJ ν ρ s₀ t)⁻¹ * ((refA ν (y.β t) - as) * dilOp ((y.state t).filtWv PF ρ χ F T hβt) x +
                ν⁻¹ * ((profEvalE ν (y.β t) x - Es x) * (y.state t).filtWu PF ρ χ F T hβt x +
                  (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * (y.state t).filtWv PF ρ χ F T hβt x)) := by
            rw [hdil_div]; exact ring_c1v_inv _ _ _ _ _ _ _ _
          have h2 : y.k t / y.factorJ ν ρ s₀ t * (2 * refA ν (y.β t) * refFaV ν (y.β t) x - 2 * as * refFaV ν (y.β s) x) =
              (y.factorJ ν ρ s₀ t)⁻¹ * (y.k t * (2 * refA ν (y.β t) * refFaV ν (y.β t) x - 2 * as * refFaV ν (y.β s) x)) := by ring
          have h3 : (∑ i ∈ centralModes, (Ss.eig i + as) *
              Ss.psiFn i (fun z => (y.state t).remRu PF ρ χ F T hβt z / y.factorJ ν ρ s₀ t -
                y.k t / y.factorJ ν ρ s₀ t * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
                (fun z => (y.state t).remRv PF ρ χ F T hβt z / y.factorJ ν ρ s₀ t -
                y.k t / y.factorJ ν ρ s₀ t * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) * Ss.phiV i x) =
              (y.factorJ ν ρ s₀ t)⁻¹ * ∑ i ∈ centralModes, (Ss.eig i + as) * Ss.psiFn i (c3u t) (c3v t) * Ss.phiV i x := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_; rw [hc3_psi_eq t ht hβt i hi]; ring
          have h4 : y.k t / y.factorJ ν ρ s₀ t * (y.state t).speedE ν ρ * refFaDotV ν (y.β t) x =
              (y.factorJ ν ρ s₀ t)⁻¹ * (y.k t * (y.state t).speedE ν ρ * refFaDotV ν (y.β t) x) := by ring
          have h5 : (refFaV ν (y.β t) x - refFaV ν (y.β s) x) * ((derivWithin y.k (Icc s₀ S) t - (y.state t).eps ν ρ * y.k t) / y.factorJ ν ρ s₀ t) =
              (y.factorJ ν ρ s₀ t)⁻¹ * ((refFaV ν (y.β t) x - refFaV ν (y.β s) x) * (derivWithin y.k (Icc s₀ S) t - (y.state t).eps ν ρ * y.k t)) := by ring
          rw [h1, h2, h3, h4, h5]
        rw [hD, hJ]
      · simp only [Function.uncurry, HJv_m, ite_eq_right htx]
        have hgm0 : gv_m t x = 0 := (hgu_m_zero t x htx).2
        have hD0 : mDiv (t, x) = 0 := by dsimp only [mDiv]; simp only [hgm0, ite_eq_right htx, mul_zero, Finset.sum_const_zero, sub_self]
        have h10 : mC1 (t, x) = 0 := by dsimp only [mC1]; simp only [ite_eq_right htx, mul_zero, add_zero]
        have h20 : mC2 (t, x) = 0 := by dsimp only [mC2]; simp only [ite_eq_right htx, mul_zero, sub_self]
        have h30 : mC3 (t, x) = 0 := by dsimp only [mC3]; simp only [ite_eq_right htx, mul_zero, Finset.sum_const_zero]
        have h40 : mC4 (t, x) = 0 := by dsimp only [mC4]; simp only [ite_eq_right htx, mul_zero]
        have h50 : mC5 (t, x) = 0 := by dsimp only [mC5]; simp only [ite_eq_right htx, sub_self, zero_mul, mul_zero]
        rw [hD0, h10, h20, h30, h40, h50]; ring
    rw [heq]
    have hpJ : Measurable pJ := hm_Jinv.comp measurable_fst
    have hmDiv : Measurable mDiv := hpJ.mul (((hgv_m_meas.sub
      (Finset.measurable_sum centralModes fun i hi => ((hpsi_gu_m i hi).comp measurable_fst).mul (hm_mask _ (hreg_all.hm_modes i hi).2.1))).sub
      ((hreg_all.hm_e.comp measurable_fst).mul
        (Finset.measurable_sum centralModes fun i hi => ((hreg_all.hm_qpsi i hi).2.comp measurable_fst).mul (hm_mask _ (hreg_all.hm_modes i hi).2.1)))).sub
      ((hreg_all.hm_e.comp measurable_fst).mul
        (Finset.measurable_sum centralModes fun i hi => ((hreg_all.hm_qpsi i hi).1.comp measurable_fst).mul (hm_mask _ (hreg_all.hm_modes i hi).2.2.2))))
    have hmC1 : Measurable mC1 := hpJ.mul ((((hm_a.comp measurable_fst).sub measurable_const).mul hreg_all.hm_DWv).add
      (measurable_const.mul (((hm_Et.sub (hEs_m.comp measurable_snd)).mul (hm_mask _ hreg_all.hm_Wu)).add
        (((hm_Et.mul hm_ft).sub ((hEs_m.mul hfs_m).comp measurable_snd)).mul (hm_mask _ hreg_all.hm_Wv)))))
    have hmC2 : Measurable mC2 := hpJ.mul ((hreg_all.hm_k.comp measurable_fst).mul
      (((measurable_const.mul (hm_a.comp measurable_fst)).mul (hm_mask _ hreg_all.hm_FaV)).sub
        (measurable_const.mul (hm_s_ind _ hFaVs_m))))
    have hmC3 : Measurable mC3 := hpJ.mul (Finset.measurable_sum centralModes fun i hi =>
      (measurable_const.mul ((hpsi_c3_m i hi).comp measurable_fst)).mul (hm_s_ind _ (hm_phiV_s i hi)))
    have hmC4 : Measurable mC4 := hpJ.mul (((hreg_all.hm_k.comp measurable_fst).mul (hreg_all.hm_e.comp measurable_fst)).mul (hm_mask _ hreg_all.hm_FaDotV))
    have hmC5 : Measurable mC5 := hpJ.mul (((hm_mask _ hreg_all.hm_FaV).sub (hm_s_ind _ hFaVs_m)).mul
      ((hreg_all.hm_k'.comp measurable_fst).sub ((hreg_all.hm_ε.comp measurable_fst).mul (hreg_all.hm_k.comp measurable_fst))))
    exact hmDiv.add ((((hmC1.add hmC2).add hmC3).sub hmC4).sub hmC5)
  -- Uniform pointwise bound `|HJu_m t x| + |HJv_m t x| ≤ M_HJ_pt * (1 + x) ^ mA` on `Icc s₀ S × [0, ∞)`
  set C_B1 : ℝ := 2 * Ng.eval U * (N34.eval U * tp.Xstar.eval U * U) * (N34.eval U * √U)
  set C_B2 : ℝ := 2 * Ng.eval U * (tp.Qstar.eval U * U) * (N34.eval U * √U)
  set C_Qgu : ℝ := 9 * C_A + 2 * (Ncr.eval U * (9 * C_A * CgwA)) * (N34.eval U * √U)
  set C_C1 : ℝ := (2 * U) * (tp.CD.eval U * U) +
    (2 * U + (1 + ν⁻¹) * (2 * Real.exp 10 * U ^ 2 + 4 * Real.exp 10 * U ^ 3)) * (tp.CP.eval U * U)
  set C_C2 : ℝ := tp.K.eval U * (4 * U * (Ncol.eval U * U) + 4 * U * (Nprof.eval U * U ^ 2))
  set C_C3 : ℝ := 2 * (Ncr.eval U + U) * (Ncr.eval U * (C_c3_in * Cgw2)) * (N34.eval U * √U)
  set C_C4 : ℝ := tp.K.eval U * Ng.eval U * (N34.eval U * U ^ 2)
  set C_C5 : ℝ := (tp.K1.eval U + tp.K.eval U) * (2 * Ncol.eval U * U)
  set M_HJ_pt : ℝ := U * (C_Qgu + C_B1 + C_B2 + C_C1 + C_C2 + C_C3 + C_C4 + C_C5)
  have hM_HJ_pt_nn : 0 ≤ M_HJ_pt := by
    have := Ng.eval_nonneg hU0.le; have := N34.eval_nonneg hU0.le; have := tp.Xstar.eval_nonneg hU0.le
    have := tp.Qstar.eval_nonneg hU0.le; have := Ncr.eval_nonneg hU0.le; have := tp.CD.eval_nonneg hU0.le
    have := tp.CP.eval_nonneg hU0.le; have := tp.K.eval_nonneg hU0.le; have := Ncol.eval_nonneg hU0.le
    have := Nprof.eval_nonneg hU0.le; have := tp.K1.eval_nonneg hU0.le
    have : 0 ≤ C_B1 := by positivity
    have : 0 ≤ C_B2 := by positivity
    have : 0 ≤ C_Qgu := by positivity
    have : 0 ≤ C_C1 := by positivity
    have : 0 ≤ C_C2 := by positivity
    have : 0 ≤ C_C3 := by positivity
    have : 0 ≤ C_C4 := by positivity
    have : 0 ≤ C_C5 := by positivity
    positivity
  have hHJ_m_bd : ∀ t ∈ Icc s₀ S, ∀ x ≥ 0, |HJu_m t x| + |HJv_m t x| ≤ M_HJ_pt * (1 + x) ^ mA := fun t ht x hx => by
    by_cases hpos : 0 < x
    · have htx : t ∈ Icc s₀ S ∧ 0 < x := ⟨ht, hpos⟩
      have hβt := hβ_min t ht
      have hFt := hF (y.β t) (hβ_F t ht) ν hν
      have hat0 : 0 < refA ν (y.β t) := by linarith only [hFt.1]
      have hPt0 : 0 < refP ν (y.β t) := by linarith only [hFt.2.2.2.1]
      have hβt1 : 1 ≤ y.β t := by linarith only [hβ_16 t ht]
      have hT := hTube t ht hβt; simp only [state_a_eq, state_P_eq] at hT
      have hΔ1 : deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) ≤ 1 := (hsc_all t ht).2.2.2.2.1
      have hJinv_pos : 0 < (y.factorJ ν ρ s₀ t)⁻¹ := inv_pos.mpr (Real.exp_pos _)
      have hJinv_U : (y.factorJ ν ρ s₀ t)⁻¹ ≤ U := (hU_t t ht).2.2.2.2
      have h1x : 1 ≤ 1 + x := by linarith only [hx]
      have h12 : (1 + x) ^ 2 ≤ (1 + x) ^ mA := pow_le_pow_right₀ h1x (by omega)
      have h13 : (1 + x) ^ 3 ≤ (1 + x) ^ mA := pow_le_pow_right₀ h1x (by omega)
      have h14 : (1 + x) ^ 4 ≤ (1 + x) ^ mA := pow_le_pow_right₀ h1x hmA4
      have h11 : 1 + x ≤ (1 + x) ^ mA :=
        (pow_one (1 + x)).symm.le.trans (pow_le_pow_right₀ h1x (by omega))
      have he_nn : 0 ≤ (y.state t).speedE ν ρ := (hH1 t ht).2.2.1
      have he_U : (y.state t).speedE ν ρ ≤ Ng.eval U := by
        have h1 := (hH1 t ht).2.2.2.1; simp only [state_a_eq] at h1
        have hbp : (y.β t) ^ (-pExp ρ) ≤ 1 := by
          rw [Real.rpow_neg (by linarith only [hβt1])]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hβt1 (by linarith only [hp1]))
        exact (h1.trans (mul_le_of_le_one_right (Ng.eval_nonneg hat0.le) hbp)).trans (Ng.eval_mono hat0.le (hU_t t ht).2.1)
      have hk_U : |y.k t| ≤ tp.K.eval U :=
        (hT.2.2.2.2.1.trans (mul_le_of_le_one_right (tp.K.eval_nonneg hat0.le) hΔ1)).trans (tp.K.eval_mono hat0.le (hU_t t ht).2.1)
      have hphi_t_U : ∀ i ∈ centralModes, |(PF.five (y.β t) hβt).phiU i x| + |(PF.five (y.β t) hβt).phiV i x| ≤
          N34.eval U * √U * (1 + x) ^ mA := fun i hi =>
        ((h34_m (y.β t) hβt (hβ_34 t ht) i hi).1 x hx).trans
          (mul_le_mul (mul_le_mul (N34.eval_mono hat0.le (hU_t t ht).2.1) (Real.sqrt_le_sqrt (hU_t t ht).2.2.1) (Real.sqrt_nonneg _) (N34.eval_nonneg hU0.le))
            h12 (sq_nonneg _) (by have := N34.eval_nonneg hU0.le; positivity))
      have hM_t_U : ∀ i ∈ centralModes, |projPhiDotU PF (y.β t) hβt i x| + |projPhiDotV PF (y.β t) hβt i x| ≤
          N34.eval U * √U * (1 + x) ^ mA := fun i hi =>
        ((h34_m (y.β t) hβt (hβ_34 t ht) i hi).2.2.1 x hx).trans
          (mul_le_mul (mul_le_mul (N34.eval_mono hat0.le (hU_t t ht).2.1) (Real.sqrt_le_sqrt (hU_t t ht).2.2.1) (Real.sqrt_nonneg _) (N34.eval_nonneg hU0.le))
            h12 (sq_nonneg _) (by have := N34.eval_nonneg hU0.le; positivity))
      have hphi_s_U : ∀ i ∈ centralModes, |Ss.phiU i x| + |Ss.phiV i x| ≤ N34.eval U * √U * (1 + x) ^ mA := fun i hi =>
        ((h34_m (y.β s) hβs (hβ_34 s hs) i hi).1 x hx).trans
          (mul_le_mul (mul_le_mul (N34.eval_mono has0.le has_U) (Real.sqrt_le_sqrt hPs_U) (Real.sqrt_nonneg _) (N34.eval_nonneg hU0.le))
            h12 (sq_nonneg _) (by have := N34.eval_nonneg hU0.le; positivity))
      -- Bound each of the 8 additive blocks inside `Jt⁻¹ * (...)`
      have hQgu_bd : |y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t x - ∑ i ∈ centralModes, (PF.five (y.β t) hβt).psiFn i (y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t) (y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t) * (PF.five (y.β t) hβt).phiU i x| +
          |y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t x - ∑ i ∈ centralModes, (PF.five (y.β t) hβt).psiFn i (y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t) (y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t) * (PF.five (y.β t) hβt).phiV i x| ≤
          C_Qgu * (1 + x) ^ mA := by
        have hgu := hgu_m_bd t ht x hx
        rw [(hgu_m_eq t ht x hpos).1, (hgu_m_eq t ht x hpos).2] at hgu
        have hsum_le : (∑ i ∈ centralModes, |(PF.five (y.β t) hβt).psiFn i (y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t) (y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t) * (PF.five (y.β t) hβt).phiU i x|) +
            (∑ i ∈ centralModes, |(PF.five (y.β t) hβt).psiFn i (y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t) (y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t) * (PF.five (y.β t) hβt).phiV i x|) ≤
            2 * (Ncr.eval U * (9 * C_A * CgwA)) * (N34.eval U * √U) * (1 + x) ^ mA := by
          rw [← Finset.sum_add_distrib]
          have hcard : (centralModes.card : ℝ) = 2 := by simp [centralModes]
          have h1 : ∑ i ∈ centralModes, (|(PF.five (y.β t) hβt).psiFn i (y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t) (y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t) * (PF.five (y.β t) hβt).phiU i x| +
              |(PF.five (y.β t) hβt).psiFn i (y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t) (y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t) * (PF.five (y.β t) hβt).phiV i x|) ≤
              ∑ _i ∈ centralModes, (Ncr.eval U * (9 * C_A * CgwA)) * (N34.eval U * √U * (1 + x) ^ mA) :=
            Finset.sum_le_sum fun i hi => by
              rw [abs_mul, abs_mul, ← mul_add]
              exact mul_le_mul (hpsi_gu_bd t ht hβt i hi) (hphi_t_U i hi) (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by have := Ncr.eval_nonneg hU0.le; positivity)
          exact h1.trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring)
        simp only [C_Qgu, add_mul, mul_assoc] at hgu hsum_le ⊢
        linarith only [abs_sub (y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t x)
            (∑ i ∈ centralModes, (PF.five (y.β t) hβt).psiFn i (y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t) (y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t) * (PF.five (y.β t) hβt).phiU i x),
          abs_sub (y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t x)
            (∑ i ∈ centralModes, (PF.five (y.β t) hβt).psiFn i (y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t) (y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t) * (PF.five (y.β t) hβt).phiV i x),
          Finset.abs_sum_le_sum_abs (fun i => (PF.five (y.β t) hβt).psiFn i (y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t) (y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t) * (PF.five (y.β t) hβt).phiU i x) centralModes,
          Finset.abs_sum_le_sum_abs (fun i => (PF.five (y.β t) hβt).psiFn i (y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t) (y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t) * (PF.five (y.β t) hβt).phiV i x) centralModes,
          hgu, hsum_le]
      have hB1_bd : |(y.state t).speedE ν ρ * ∑ i ∈ centralModes, psiDotFn PF (y.β t) i ((y.state t).remRu PF ρ χ F T hβt) ((y.state t).remRv PF ρ χ F T hβt) * (PF.five (y.β t) hβt).phiU i x| +
          |(y.state t).speedE ν ρ * ∑ i ∈ centralModes, psiDotFn PF (y.β t) i ((y.state t).remRu PF ρ χ F T hβt) ((y.state t).remRv PF ρ χ F T hβt) * (PF.five (y.β t) hβt).phiV i x| ≤
          C_B1 * (1 + x) ^ mA := by
        have hR_m : Measurable ((y.state t).remRu PF ρ χ F T hβt) ∧ Measurable ((y.state t).remRv PF ρ χ F T hβt) :=
          ⟨by have heq : (fun z => if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then (y.state t).remRu PF ρ χ F T h z else 0 else 0) = (y.state t).remRu PF ρ χ F T hβt := by funext z; rw [ite_eq_left ht, dite_eq_left hβt]
              exact heq ▸ hreg_all.hm_Ru.comp (measurable_const.prodMk measurable_id),
           by have heq : (fun z => if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then (y.state t).remRv PF ρ χ F T h z else 0 else 0) = (y.state t).remRv PF ρ χ F T hβt := by funext z; rw [ite_eq_left ht, dite_eq_left hβt]
              exact heq ▸ hreg_all.hm_Rv.comp (measurable_const.prodMk measurable_id)⟩
        have hRu_mem := memLp_ouMeasure_of_poly_bound (M := tp.CP.eval (refA ν (y.β t)) * refP ν (y.β t) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) hat0 2 hR_m.1 fun z hz => by
          linarith only [hT.2.2.2.1 z hz, abs_nonneg ((y.state t).filtWu PF ρ χ F T hβt z), abs_nonneg ((y.state t).filtWv PF ρ χ F T hβt z), abs_nonneg ((y.state t).remRv PF ρ χ F T hβt z)]
        have hRv_mem := memLp_ouMeasure_of_poly_bound (M := tp.CP.eval (refA ν (y.β t)) * refP ν (y.β t) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t)) hat0 2 hR_m.2 fun z hz => by
          linarith only [hT.2.2.2.1 z hz, abs_nonneg ((y.state t).filtWu PF ρ χ F T hβt z), abs_nonneg ((y.state t).filtWv PF ρ χ F T hβt z), abs_nonneg ((y.state t).remRu PF ρ χ F T hβt z)]
        have hpsidot : ∀ i ∈ centralModes, |psiDotFn PF (y.β t) i ((y.state t).remRu PF ρ χ F T hβt) ((y.state t).remRv PF ρ χ F T hβt)| ≤
            N34.eval U * tp.Xstar.eval U * U := fun i hi => by
          have h1 := (h34_m (y.β t) hβt (hβ_34 t ht) i hi).2.2.2.1 _ _ hRu_mem hRv_mem
          have h2 : x2Norm (refA ν (y.β t)) ((y.state t).remRu PF ρ χ F T hβt) ((y.state t).remRv PF ρ χ F T hβt) ≤ tp.Xstar.eval U * U :=
            (hT.2.2.2.2.2.2.2.trans (mul_le_of_le_one_right (mul_nonneg (tp.Xstar.eval_nonneg hat0.le) hPt0.le) hΔ1)).trans
              (mul_le_mul (tp.Xstar.eval_mono hat0.le (hU_t t ht).2.1) (hU_t t ht).2.2.1 hPt0.le (tp.Xstar.eval_nonneg hU0.le))
          exact (h1.trans (mul_le_mul (N34.eval_mono hat0.le (hU_t t ht).2.1) h2 (x2Norm_nonneg _ _ _) (N34.eval_nonneg hU0.le))).trans_eq (by ring)
        rw [abs_mul, abs_mul, abs_of_nonneg he_nn, ← mul_add]
        have hsum : |∑ i ∈ centralModes, psiDotFn PF (y.β t) i ((y.state t).remRu PF ρ χ F T hβt) ((y.state t).remRv PF ρ χ F T hβt) * (PF.five (y.β t) hβt).phiU i x| +
            |∑ i ∈ centralModes, psiDotFn PF (y.β t) i ((y.state t).remRu PF ρ χ F T hβt) ((y.state t).remRv PF ρ χ F T hβt) * (PF.five (y.β t) hβt).phiV i x| ≤
            2 * (N34.eval U * tp.Xstar.eval U * U) * (N34.eval U * √U * (1 + x) ^ mA) := by
          have hcard : (centralModes.card : ℝ) = 2 := by simp [centralModes]
          refine (add_le_add (Finset.abs_sum_le_sum_abs _ centralModes) (Finset.abs_sum_le_sum_abs _ centralModes)).trans ?_
          rw [← Finset.sum_add_distrib]
          refine (Finset.sum_le_sum (g := fun _ => (N34.eval U * tp.Xstar.eval U * U) * (N34.eval U * √U * (1 + x) ^ mA)) fun i hi => ?_).trans_eq
            (by rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring)
          rw [abs_mul, abs_mul, ← mul_add]
          exact mul_le_mul (hpsidot i hi) (hphi_t_U i hi) (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by have := N34.eval_nonneg hU0.le; have := tp.Xstar.eval_nonneg hU0.le; positivity)
        exact (mul_le_mul he_U hsum (add_nonneg (abs_nonneg _) (abs_nonneg _)) (Ng.eval_nonneg hU0.le)).trans_eq (by dsimp only [C_B1]; ring)
      have hB2_bd : |(y.state t).speedE ν ρ * ∑ i ∈ centralModes, (y.state t).modeQ PF ρ χ F T hβt i * projPhiDotU PF (y.β t) hβt i x| +
          |(y.state t).speedE ν ρ * ∑ i ∈ centralModes, (y.state t).modeQ PF ρ χ F T hβt i * projPhiDotV PF (y.β t) hβt i x| ≤
          C_B2 * (1 + x) ^ mA := by
        have hq_i : ∀ i ∈ centralModes, |(y.state t).modeQ PF ρ χ F T hβt i| ≤ tp.Qstar.eval U * U := fun i hi => by
          have h1 := hT.2.2.2.2.2.2.1
          have h2 : tp.Qstar.eval (refA ν (y.β t)) * refP ν (y.β t) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) ≤ tp.Qstar.eval U * U :=
            (mul_le_of_le_one_right (mul_nonneg (tp.Qstar.eval_nonneg hat0.le) hPt0.le) hΔ1).trans
              (mul_le_mul (tp.Qstar.eval_mono hat0.le (hU_t t ht).2.1) (hU_t t ht).2.2.1 hPt0.le (tp.Qstar.eval_nonneg hU0.le))
          have hmem : i = .weak ∨ i = .amp := by simpa [centralModes] using hi
          rcases hmem with rfl | rfl <;> linarith only [h1, h2, abs_nonneg ((y.state t).modeQ PF ρ χ F T hβt .weak), abs_nonneg ((y.state t).modeQ PF ρ χ F T hβt .amp)]
        rw [abs_mul, abs_mul, abs_of_nonneg he_nn, ← mul_add]
        have hsum : |∑ i ∈ centralModes, (y.state t).modeQ PF ρ χ F T hβt i * projPhiDotU PF (y.β t) hβt i x| +
            |∑ i ∈ centralModes, (y.state t).modeQ PF ρ χ F T hβt i * projPhiDotV PF (y.β t) hβt i x| ≤
            2 * (tp.Qstar.eval U * U) * (N34.eval U * √U * (1 + x) ^ mA) := by
          have hcard : (centralModes.card : ℝ) = 2 := by simp [centralModes]
          refine (add_le_add (Finset.abs_sum_le_sum_abs _ centralModes) (Finset.abs_sum_le_sum_abs _ centralModes)).trans ?_
          rw [← Finset.sum_add_distrib]
          refine (Finset.sum_le_sum (g := fun _ => (tp.Qstar.eval U * U) * (N34.eval U * √U * (1 + x) ^ mA)) fun i hi => ?_).trans_eq
            (by rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring)
          rw [abs_mul, abs_mul, ← mul_add]
          exact mul_le_mul (hq_i i hi) (hM_t_U i hi) (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by have := tp.Qstar.eval_nonneg hU0.le; positivity)
        exact (mul_le_mul he_U hsum (add_nonneg (abs_nonneg _) (abs_nonneg _)) (Ng.eval_nonneg hU0.le)).trans_eq (by dsimp only [C_B2]; ring)
      have hC1_bd : |(refA ν (y.β t) - as) * dilOp ((y.state t).filtWu PF ρ χ F T hβt) x + (refMu ν (y.β t) - μs) * (y.state t).filtWu PF ρ χ F T hβt x -
            ((profEvalE ν (y.β t) x - Es x) * (y.state t).filtWu PF ρ χ F T hβt x + (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * (y.state t).filtWv PF ρ χ F T hβt x)| +
          |(refA ν (y.β t) - as) * dilOp ((y.state t).filtWv PF ρ χ F T hβt) x +
            ν⁻¹ * ((profEvalE ν (y.β t) x - Es x) * (y.state t).filtWu PF ρ χ F T hβt x + (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * (y.state t).filtWv PF ρ χ F T hβt x)| ≤
          C_C1 * (1 + x) ^ mA := by
        have hEFt := hEF ν hν (y.β t) (hβ_EF t ht)
        have hEFs := hEF ν hν (y.β s) (hβ_EF s hs)
        have hDW_le : |dilOp ((y.state t).filtWu PF ρ χ F T hβt) x| + |dilOp ((y.state t).filtWv PF ρ χ F T hβt) x| ≤ tp.CD.eval U * U * (1 + x) ^ mA :=
          (hT.2.1 x hx).trans (mul_le_mul ((mul_le_of_le_one_right (mul_nonneg (tp.CD.eval_nonneg hat0.le) hPt0.le) hΔ1).trans
            (mul_le_mul (tp.CD.eval_mono hat0.le (hU_t t ht).2.1) (hU_t t ht).2.2.1 hPt0.le (tp.CD.eval_nonneg hU0.le))) h14 (by positivity) (by have := tp.CD.eval_nonneg hU0.le; positivity))
        have hW_le : |(y.state t).filtWu PF ρ χ F T hβt x| + |(y.state t).filtWv PF ρ χ F T hβt x| ≤ tp.CP.eval U * U * (1 + x) ^ 2 := by
          have h1 : |(y.state t).filtWu PF ρ χ F T hβt x| + |(y.state t).filtWv PF ρ χ F T hβt x| ≤
              tp.CP.eval (refA ν (y.β t)) * refP ν (y.β t) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) * (1 + x) ^ 2 := by
            linarith only [hT.2.2.2.1 x hx, abs_nonneg ((y.state t).remRu PF ρ χ F T hβt x), abs_nonneg ((y.state t).remRv PF ρ χ F T hβt x)]
          exact h1.trans (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (mul_nonneg (tp.CP.eval_nonneg hat0.le) hPt0.le) hΔ1).trans
            (mul_le_mul (tp.CP.eval_mono hat0.le (hU_t t ht).2.1) (hU_t t ht).2.2.1 hPt0.le (tp.CP.eval_nonneg hU0.le))) (sq_nonneg _))
        have ha_d : |refA ν (y.β t) - as| ≤ 2 * U := by
          rw [abs_le]; constructor <;> linarith only [hat0, has0, (hU_t t ht).2.1, has_U]
        have hμ_d : |refMu ν (y.β t) - μs| ≤ 2 * U := by
          rw [abs_le]; constructor <;> linarith only [hFt.2.2.2.2.2.2.2.1, hFs.2.2.2.2.2.2.2.1, (hU_t t ht).2.2.2.1, hμs_U]
        have hEd : |profEvalE ν (y.β t) x - Es x| ≤ 2 * Real.exp 10 * U ^ 2 := by
          have h1 := abs_sub (profEvalE ν (y.β t) x) (Es x)
          rw [abs_of_pos (hEFt.1 x hx).1, abs_of_pos (hEFs.1 x hx).1] at h1
          have hPt2 : refP ν (y.β t) ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ hPt0.le (hU_t t ht).2.2.1 2
          have hPs2 : Ps ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ hPs0.le hPs_U 2
          nlinarith only [h1, (hEFt.1 x hx).2, (hEFs.1 x hx).2, hPt2, hPs2, Real.exp_pos 10]
        have hEfd : |profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x| ≤ 4 * Real.exp 10 * U ^ 3 * (1 + x) := by
          have h1 := abs_sub (profEvalE ν (y.β t) x * profF ν (y.β t) x) (Es x * fs x)
          rw [abs_of_pos (mul_pos (hEFt.1 x hx).1 (hEFt.2 x hx).1), abs_of_pos (mul_pos (hEFs.1 x hx).1 (hEFs.2 x hx).1)] at h1
          have h2 : profEvalE ν (y.β t) x * profF ν (y.β t) x ≤ 2 * Real.exp 10 * U ^ 3 * (1 + x) := by
            have hA := mul_le_mul (hEFt.1 x hx).2 (hEFt.2 x hx).2 (hEFt.2 x hx).1.le (by positivity)
            have hB : refP ν (y.β t) ^ 2 * y.β t ≤ U ^ 3 := by
              have hP2 := pow_le_pow_left₀ hPt0.le (hU_t t ht).2.2.1 2
              exact (mul_le_mul hP2 (hU_t t ht).1 (by linarith only [hβt1]) (sq_nonneg U)).trans_eq (by ring)
            calc profEvalE ν (y.β t) x * profF ν (y.β t) x ≤ (2 * Real.exp 10 * (refP ν (y.β t) ^ 2 * y.β t)) * (1 + x) := by linarith only [hA]
              _ ≤ (2 * Real.exp 10 * U ^ 3) * (1 + x) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by positivity)) (by linarith only [hx])
              _ = 2 * Real.exp 10 * U ^ 3 * (1 + x) := by ring
          have h3 : Es x * fs x ≤ 2 * Real.exp 10 * U ^ 3 * (1 + x) := by
            have hA := mul_le_mul (hEFs.1 x hx).2 (hEFs.2 x hx).2 (hEFs.2 x hx).1.le (by positivity)
            have hB : Ps ^ 2 * y.β s ≤ U ^ 3 := by
              have hP2 := pow_le_pow_left₀ hPs0.le hPs_U 2
              exact (mul_le_mul hP2 hβs_U (by linarith only [hβ_16 s hs]) (sq_nonneg U)).trans_eq (by ring)
            calc Es x * fs x ≤ (2 * Real.exp 10 * (Ps ^ 2 * y.β s)) * (1 + x) := by linarith only [hA]
              _ ≤ (2 * Real.exp 10 * U ^ 3) * (1 + x) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by positivity)) (by linarith only [hx])
              _ = 2 * Real.exp 10 * U ^ 3 * (1 + x) := by ring
          linarith only [h1, h2, h3]
        set react := (profEvalE ν (y.β t) x - Es x) * (y.state t).filtWu PF ρ χ F T hβt x +
          (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * (y.state t).filtWv PF ρ χ F T hβt x
        have hreact : |react| ≤ (2 * Real.exp 10 * U ^ 2 + 4 * Real.exp 10 * U ^ 3) * (tp.CP.eval U * U) * (1 + x) ^ mA := by
          have htri := abs_add_le ((profEvalE ν (y.β t) x - Es x) * (y.state t).filtWu PF ρ χ F T hβt x)
            ((profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * (y.state t).filtWv PF ρ χ F T hβt x)
          rw [abs_mul, abs_mul] at htri
          have hWu : |(y.state t).filtWu PF ρ χ F T hβt x| ≤ tp.CP.eval U * U * (1 + x) ^ mA :=
            (by linarith only [hW_le, abs_nonneg ((y.state t).filtWv PF ρ χ F T hβt x)] : |(y.state t).filtWu PF ρ χ F T hβt x| ≤ tp.CP.eval U * U * (1 + x) ^ 2).trans
              (mul_le_mul_of_nonneg_left h12 (by have := tp.CP.eval_nonneg hU0.le; positivity))
          have hWv : |(y.state t).filtWv PF ρ χ F T hβt x| ≤ tp.CP.eval U * U * (1 + x) ^ 2 := by
            linarith only [hW_le, abs_nonneg ((y.state t).filtWu PF ρ χ F T hβt x)]
          have h1 := mul_le_mul hEd hWu (abs_nonneg _) (by positivity)
          have h2 : |profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x| * |(y.state t).filtWv PF ρ χ F T hβt x| ≤
              4 * Real.exp 10 * U ^ 3 * (tp.CP.eval U * U) * (1 + x) ^ mA := by
            have hA := (mul_le_mul hEfd hWv (abs_nonneg _) (by positivity)).trans_eq (by ring :
              4 * Real.exp 10 * U ^ 3 * (1 + x) * (tp.CP.eval U * U * (1 + x) ^ 2) =
              4 * Real.exp 10 * U ^ 3 * (tp.CP.eval U * U) * (1 + x) ^ 3)
            exact hA.trans (mul_le_mul_of_nonneg_left h13 (by have := tp.CP.eval_nonneg hU0.le; positivity))
          simp only [add_mul, mul_assoc] at h1 h2 ⊢
          linarith only [htri, h1, h2]
        have hu1 := (abs_sub ((refA ν (y.β t) - as) * dilOp ((y.state t).filtWu PF ρ χ F T hβt) x +
            (refMu ν (y.β t) - μs) * (y.state t).filtWu PF ρ χ F T hβt x) react).trans
          (add_le_add (abs_add_le ((refA ν (y.β t) - as) * dilOp ((y.state t).filtWu PF ρ χ F T hβt) x)
            ((refMu ν (y.β t) - μs) * (y.state t).filtWu PF ρ χ F T hβt x)) le_rfl)
        have hv1 := abs_add_le ((refA ν (y.β t) - as) * dilOp ((y.state t).filtWv PF ρ χ F T hβt) x) (ν⁻¹ * react)
        have hν_abs : |ν⁻¹| = ν⁻¹ := abs_of_pos (inv_pos.mpr hν0)
        rw [abs_mul, abs_mul] at hu1; rw [abs_mul, abs_mul, hν_abs] at hv1
        have hA := mul_le_mul ha_d hDW_le (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
        rw [mul_add] at hA
        have hB := mul_le_mul hμ_d ((by linarith only [hW_le, abs_nonneg ((y.state t).filtWv PF ρ χ F T hβt x)] :
          |(y.state t).filtWu PF ρ χ F T hβt x| ≤ tp.CP.eval U * U * (1 + x) ^ 2).trans
            (mul_le_mul_of_nonneg_left h12 (by have := tp.CP.eval_nonneg hU0.le; positivity))) (abs_nonneg _) (by positivity)
        have hC := mul_le_mul_of_nonneg_left hreact (show 0 ≤ 1 + ν⁻¹ by positivity)
        rw [add_mul, one_mul] at hC
        simp only [C_C1, add_mul, mul_assoc] at hA hB hC ⊢
        linarith only [hu1, hv1, hA, hB, hC]
      have hC2_bd : |y.k t * (2 * refA ν (y.β t) * refFaU ν (y.β t) x + 2 * refMu ν (y.β t) * refF0U ν (y.β t) x - 2 * as * refFaU ν (y.β s) x - 2 * μs * refF0U ν (y.β s) x)| +
          |y.k t * (2 * refA ν (y.β t) * refFaV ν (y.β t) x - 2 * as * refFaV ν (y.β s) x)| ≤
          C_C2 * (1 + x) ^ mA := by
        have hFat := ((hcol (y.β t) hβt (hβ_col t ht)).2.1 x hx).trans (mul_le_mul (mul_le_mul (Ncol.eval_mono hat0.le (hU_t t ht).2.1) (hU_t t ht).2.2.1 hPt0.le (Ncol.eval_nonneg hU0.le)) h11 (by linarith only [hx]) (by have := Ncol.eval_nonneg hU0.le; positivity))
        have hFas := ((hcol (y.β s) hβs (hβ_col s hs)).2.1 x hx).trans (mul_le_mul (mul_le_mul (Ncol.eval_mono has0.le has_U) hPs_U hPs0.le (Ncol.eval_nonneg hU0.le)) h11 (by linarith only [hx]) (by have := Ncol.eval_nonneg hU0.le; positivity))
        have hh_t1 : |y.h t| ≤ 1 := by linarith only [hbhc1 t ht, abs_nonneg (y.state t).b, abs_nonneg (y.cVelOn ν (Icc s₀ S) t)]
        have hh_s1 : |y.h s| ≤ 1 := by linarith only [hbhc1 s hs, abs_nonneg (y.state s).b, abs_nonneg (y.cVelOn ν (Icc s₀ S) s)]
        have hF0t : |refF0U ν (y.β t) x| ≤ Nprof.eval U * U ^ 2 * (1 + x) ^ mA := by
          have h1 : |refF0U ν (y.β t) x| ≤ Nprof.eval (refA ν (y.β t)) * refP ν (y.β t) ^ 2 * (1 + x) ^ 2 := by
            linarith only [(hp32 (y.β t) (hβ_p32 t ht) (y.h t) hh_t1).2 x hx, abs_nonneg (refSdotU ν (y.β t) x), abs_nonneg (refSdotV ν (y.β t) x), abs_nonneg (profW ν (y.β t) x - (calW (y.β t) + 2 * y.h t))]
          exact h1.trans (mul_le_mul (mul_le_mul (Nprof.eval_mono hat0.le (hU_t t ht).2.1) (pow_le_pow_left₀ hPt0.le (hU_t t ht).2.2.1 2) (sq_nonneg _) (Nprof.eval_nonneg hU0.le)) h12 (sq_nonneg _) (by have := Nprof.eval_nonneg hU0.le; positivity))
        have hF0s : |refF0U ν (y.β s) x| ≤ Nprof.eval U * U ^ 2 * (1 + x) ^ mA := by
          have h1 : |refF0U ν (y.β s) x| ≤ Nprof.eval as * Ps ^ 2 * (1 + x) ^ 2 := by
            linarith only [(hp32 (y.β s) (hβ_p32 s hs) (y.h s) hh_s1).2 x hx, abs_nonneg (refSdotU ν (y.β s) x), abs_nonneg (refSdotV ν (y.β s) x), abs_nonneg (profW ν (y.β s) x - (calW (y.β s) + 2 * y.h s))]
          exact h1.trans (mul_le_mul (mul_le_mul (Nprof.eval_mono has0.le has_U) (pow_le_pow_left₀ hPs0.le hPs_U 2) (sq_nonneg _) (Nprof.eval_nonneg hU0.le)) h12 (sq_nonneg _) (by have := Nprof.eval_nonneg hU0.le; positivity))
        rw [abs_mul, abs_mul, ← mul_add]
        have hu1 : |2 * refA ν (y.β t) * refFaU ν (y.β t) x + 2 * refMu ν (y.β t) * refF0U ν (y.β t) x - 2 * as * refFaU ν (y.β s) x - 2 * μs * refF0U ν (y.β s) x| ≤
            2 * refA ν (y.β t) * |refFaU ν (y.β t) x| + 2 * refMu ν (y.β t) * |refF0U ν (y.β t) x| + 2 * as * |refFaU ν (y.β s) x| + 2 * μs * |refF0U ν (y.β s) x| := by
          have ha1 : |2 * refA ν (y.β t)| = 2 * refA ν (y.β t) := abs_of_pos (by linarith only [hat0])
          have ha2 : |2 * refMu ν (y.β t)| = 2 * refMu ν (y.β t) := abs_of_pos (by linarith only [hFt.2.2.2.2.2.2.2.1])
          have ha3 : |2 * as| = 2 * as := abs_of_pos (by linarith only [has0])
          have ha4 : |2 * μs| = 2 * μs := abs_of_pos (by linarith only [hFs.2.2.2.2.2.2.2.1])
          refine ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)).trans_eq ?_
          rw [abs_mul (2 * refA ν (y.β t)), abs_mul (2 * refMu ν (y.β t)), abs_mul (2 * as), abs_mul (2 * μs), ha1, ha2, ha3, ha4]
        have hv1 : |2 * refA ν (y.β t) * refFaV ν (y.β t) x - 2 * as * refFaV ν (y.β s) x| ≤
            2 * refA ν (y.β t) * |refFaV ν (y.β t) x| + 2 * as * |refFaV ν (y.β s) x| := by
          have h1 := abs_sub (2 * refA ν (y.β t) * refFaV ν (y.β t) x) (2 * as * refFaV ν (y.β s) x)
          have ha1 : |2 * refA ν (y.β t)| = 2 * refA ν (y.β t) := abs_of_pos (by linarith only [hat0])
          have ha3 : |2 * as| = 2 * as := abs_of_pos (by linarith only [has0])
          rw [abs_mul (2 * refA ν (y.β t)), abs_mul (2 * as), ha1, ha3] at h1; exact h1
        have hsum : 2 * refA ν (y.β t) * (|refFaU ν (y.β t) x| + |refFaV ν (y.β t) x|) +
            2 * as * (|refFaU ν (y.β s) x| + |refFaV ν (y.β s) x|) +
            2 * refMu ν (y.β t) * |refF0U ν (y.β t) x| + 2 * μs * |refF0U ν (y.β s) x| ≤
            (4 * U * (Ncol.eval U * U) + 4 * U * (Nprof.eval U * U ^ 2)) * (1 + x) ^ mA := by
          have hA := mul_le_mul (show 2 * refA ν (y.β t) ≤ 2 * U by linarith only [(hU_t t ht).2.1]) hFat (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
          have hB := mul_le_mul (show 2 * as ≤ 2 * U by linarith only [has_U]) hFas (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
          have hC := mul_le_mul (show 2 * refMu ν (y.β t) ≤ 2 * U by linarith only [(hU_t t ht).2.2.2.1]) hF0t (abs_nonneg _) (by positivity)
          have hD := mul_le_mul (show 2 * μs ≤ 2 * U by linarith only [hμs_U]) hF0s (abs_nonneg _) (by positivity)
          simp only [add_mul, mul_assoc] at hA hB hC hD ⊢
          linarith only [hA, hB, hC, hD]
        rw [mul_add, mul_add] at hsum
        have htot : |2 * refA ν (y.β t) * refFaU ν (y.β t) x + 2 * refMu ν (y.β t) * refF0U ν (y.β t) x -
              2 * as * refFaU ν (y.β s) x - 2 * μs * refF0U ν (y.β s) x| +
            |2 * refA ν (y.β t) * refFaV ν (y.β t) x - 2 * as * refFaV ν (y.β s) x| ≤
            (4 * U * (Ncol.eval U * U) + 4 * U * (Nprof.eval U * U ^ 2)) * (1 + x) ^ mA := by
          linarith only [hu1, hv1, hsum]
        exact (mul_le_mul hk_U htot (add_nonneg (abs_nonneg _) (abs_nonneg _)) (tp.K.eval_nonneg hU0.le)).trans_eq (by dsimp only [C_C2]; ring)
      have hC3_bd : |∑ i ∈ centralModes, (Ss.eig i + as) * Ss.psiFn i (c3u t) (c3v t) * Ss.phiU i x| +
          |∑ i ∈ centralModes, (Ss.eig i + as) * Ss.psiFn i (c3u t) (c3v t) * Ss.phiV i x| ≤
          C_C3 * (1 + x) ^ mA := by
        have hcard : (centralModes.card : ℝ) = 2 := by simp [centralModes]
        refine (add_le_add (Finset.abs_sum_le_sum_abs _ centralModes) (Finset.abs_sum_le_sum_abs _ centralModes)).trans ?_
        rw [← Finset.sum_add_distrib]
        refine (Finset.sum_le_sum (g := fun _ => (Ncr.eval U + U) * (Ncr.eval U * (C_c3_in * Cgw2)) * (N34.eval U * √U * (1 + x) ^ mA)) fun i hi => ?_).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul, hcard]; dsimp only [C_C3]; ring)
        rw [abs_mul ((Ss.eig i + as) * Ss.psiFn i (c3u t) (c3v t)),
          abs_mul ((Ss.eig i + as) * Ss.psiFn i (c3u t) (c3v t)), ← mul_add, abs_mul (Ss.eig i + as)]
        have heig : |Ss.eig i + as| ≤ Ncr.eval U + U := by
          have hPs1 : 1 ≤ Ps := by linarith only [hFs.2.2.2.1]
          have h1 := (((hcr_bd (y.β s) hβs (hβ_cr s hs)).1 i hi).2.1).trans
            ((div_le_self (Ncr.eval_nonneg has0.le) hPs1).trans (Ncr.eval_mono has0.le has_U))
          exact (abs_add_le _ _).trans (add_le_add h1 (by rw [abs_of_pos has0]; exact has_U))
        have hsc := mul_le_mul heig (hpsi_c3_bd t ht i hi) (abs_nonneg _) (by have := Ncr.eval_nonneg hU0.le; positivity)
        exact mul_le_mul hsc (hphi_s_U i hi) (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by have := Ncr.eval_nonneg hU0.le; positivity)
      have hC4_bd : |y.k t * (y.state t).speedE ν ρ * refFaDotU ν (y.β t) x| + |y.k t * (y.state t).speedE ν ρ * refFaDotV ν (y.β t) x| ≤
          C_C4 * (1 + x) ^ mA := by
        have hfd := ((h34_g (y.β t) (hβ_34 t ht)).2.2 x hx).trans
          (mul_le_mul (mul_le_mul (N34.eval_mono hat0.le (hU_t t ht).2.1) (pow_le_pow_left₀ hPt0.le (hU_t t ht).2.2.1 2) (sq_nonneg _) (N34.eval_nonneg hU0.le)) h12 (sq_nonneg _) (by have := N34.eval_nonneg hU0.le; positivity))
        rw [abs_mul (y.k t * (y.state t).speedE ν ρ), abs_mul (y.k t * (y.state t).speedE ν ρ),
          ← mul_add, abs_mul (y.k t), abs_of_nonneg he_nn]
        exact (mul_le_mul (mul_le_mul hk_U he_U he_nn (tp.K.eval_nonneg hU0.le)) hfd (add_nonneg (abs_nonneg _) (abs_nonneg _))
          (by have := tp.K.eval_nonneg hU0.le; have := Ng.eval_nonneg hU0.le; positivity)).trans_eq (by dsimp only [C_C4]; ring)
      have hC5_bd : |(refFaU ν (y.β t) x - refFaU ν (y.β s) x) * (derivWithin y.k (Icc s₀ S) t - (y.state t).eps ν ρ * y.k t)| +
          |(refFaV ν (y.β t) x - refFaV ν (y.β s) x) * (derivWithin y.k (Icc s₀ S) t - (y.state t).eps ν ρ * y.k t)| ≤
          C_C5 * (1 + x) ^ mA := by
        have hε_nn : 0 ≤ (y.state t).eps ν ρ := add_nonneg he_nn (mul_nonneg (Real.exp_pos _).le hFt.2.2.2.2.2.2.2.1.le)
        have hε_1 : (y.state t).eps ν ρ ≤ 1 := (hsc_all t ht).2.2.2.2.2.2.1
        have hk'_U : |derivWithin y.k (Icc s₀ S) t - (y.state t).eps ν ρ * y.k t| ≤ tp.K1.eval U + tp.K.eval U := by
          have hk1 := (hT.2.2.2.2.2.1.trans (mul_le_of_le_one_right (tp.K1.eval_nonneg hat0.le) hΔ1)).trans (tp.K1.eval_mono hat0.le (hU_t t ht).2.1)
          have htri := abs_sub (derivWithin y.k (Icc s₀ S) t) ((y.state t).eps ν ρ * y.k t)
          rw [abs_mul, abs_of_nonneg hε_nn] at htri
          linarith only [htri, hk1, (mul_le_of_le_one_left (abs_nonneg (y.k t)) hε_1).trans hk_U]
        have hFat := ((hcol (y.β t) hβt (hβ_col t ht)).2.1 x hx).trans (mul_le_mul (mul_le_mul (Ncol.eval_mono hat0.le (hU_t t ht).2.1) (hU_t t ht).2.2.1 hPt0.le (Ncol.eval_nonneg hU0.le)) h11 (by linarith only [hx]) (by have := Ncol.eval_nonneg hU0.le; positivity))
        have hFas := ((hcol (y.β s) hβs (hβ_col s hs)).2.1 x hx).trans (mul_le_mul (mul_le_mul (Ncol.eval_mono has0.le has_U) hPs_U hPs0.le (Ncol.eval_nonneg hU0.le)) h11 (by linarith only [hx]) (by have := Ncol.eval_nonneg hU0.le; positivity))
        have hFdiff : |refFaU ν (y.β t) x - refFaU ν (y.β s) x| + |refFaV ν (y.β t) x - refFaV ν (y.β s) x| ≤ 2 * Ncol.eval U * U * (1 + x) ^ mA := by
          linarith only [abs_sub (refFaU ν (y.β t) x) (refFaU ν (y.β s) x), abs_sub (refFaV ν (y.β t) x) (refFaV ν (y.β s) x), hFat, hFas]
        rw [abs_mul, abs_mul, ← add_mul]
        exact (mul_le_mul hFdiff hk'_U (abs_nonneg _) (by have := Ncol.eval_nonneg hU0.le; positivity)).trans_eq (by dsimp only [C_C5]; ring)
      -- Combine all 8 blocks with `Jt⁻¹ ≤ U`!
      simp only [HJu_m, HJv_m, ite_eq_left htx, dite_eq_left hβt]
      unfold dividedH_u' dividedH_v' defectJstU defectJstV; dsimp only; simp only [state_a_eq, state_mu_eq]
      rw [hdil_div, hdil_div]
      have hsum3U : (∑ i ∈ centralModes, (Ss.eig i + as) *
          Ss.psiFn i (fun z => (y.state t).remRu PF ρ χ F T hβt z / y.factorJ ν ρ s₀ t -
            y.k t / y.factorJ ν ρ s₀ t * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
            (fun z => (y.state t).remRv PF ρ χ F T hβt z / y.factorJ ν ρ s₀ t -
            y.k t / y.factorJ ν ρ s₀ t * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) * Ss.phiU i x) =
          (y.factorJ ν ρ s₀ t)⁻¹ * ∑ i ∈ centralModes, (Ss.eig i + as) * Ss.psiFn i (c3u t) (c3v t) * Ss.phiU i x := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_; rw [hc3_psi_eq t ht hβt i hi]; ring
      have hsum3V : (∑ i ∈ centralModes, (Ss.eig i + as) *
          Ss.psiFn i (fun z => (y.state t).remRu PF ρ χ F T hβt z / y.factorJ ν ρ s₀ t -
            y.k t / y.factorJ ν ρ s₀ t * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
            (fun z => (y.state t).remRv PF ρ χ F T hβt z / y.factorJ ν ρ s₀ t -
            y.k t / y.factorJ ν ρ s₀ t * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) * Ss.phiV i x) =
          (y.factorJ ν ρ s₀ t)⁻¹ * ∑ i ∈ centralModes, (Ss.eig i + as) * Ss.psiFn i (c3u t) (c3v t) * Ss.phiV i x := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_; rw [hc3_psi_eq t ht hβt i hi]; ring
      rw [hsum3U, hsum3V]
      set qU := y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t x - ∑ i ∈ centralModes, (PF.five (y.β t) hβt).psiFn i (y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t) (y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t) * (PF.five (y.β t) hβt).phiU i x
      set qV := y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t x - ∑ i ∈ centralModes, (PF.five (y.β t) hβt).psiFn i (y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t) (y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t) * (PF.five (y.β t) hβt).phiV i x
      set b1U := (y.state t).speedE ν ρ * ∑ i ∈ centralModes, psiDotFn PF (y.β t) i ((y.state t).remRu PF ρ χ F T hβt) ((y.state t).remRv PF ρ χ F T hβt) * (PF.five (y.β t) hβt).phiU i x
      set b1V := (y.state t).speedE ν ρ * ∑ i ∈ centralModes, psiDotFn PF (y.β t) i ((y.state t).remRu PF ρ χ F T hβt) ((y.state t).remRv PF ρ χ F T hβt) * (PF.five (y.β t) hβt).phiV i x
      set b2U := (y.state t).speedE ν ρ * ∑ i ∈ centralModes, (y.state t).modeQ PF ρ χ F T hβt i * projPhiDotU PF (y.β t) hβt i x
      set b2V := (y.state t).speedE ν ρ * ∑ i ∈ centralModes, (y.state t).modeQ PF ρ χ F T hβt i * projPhiDotV PF (y.β t) hβt i x
      set c1U := (refA ν (y.β t) - as) * dilOp ((y.state t).filtWu PF ρ χ F T hβt) x + (refMu ν (y.β t) - μs) * (y.state t).filtWu PF ρ χ F T hβt x -
        ((profEvalE ν (y.β t) x - Es x) * (y.state t).filtWu PF ρ χ F T hβt x + (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * (y.state t).filtWv PF ρ χ F T hβt x)
      set c1V := (refA ν (y.β t) - as) * dilOp ((y.state t).filtWv PF ρ χ F T hβt) x +
        ν⁻¹ * ((profEvalE ν (y.β t) x - Es x) * (y.state t).filtWu PF ρ χ F T hβt x + (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * (y.state t).filtWv PF ρ χ F T hβt x)
      set c2U := y.k t * (2 * refA ν (y.β t) * refFaU ν (y.β t) x + 2 * refMu ν (y.β t) * refF0U ν (y.β t) x - 2 * as * refFaU ν (y.β s) x - 2 * μs * refF0U ν (y.β s) x)
      set c2V := y.k t * (2 * refA ν (y.β t) * refFaV ν (y.β t) x - 2 * as * refFaV ν (y.β s) x)
      set c3U_s := ∑ i ∈ centralModes, (Ss.eig i + as) * Ss.psiFn i (c3u t) (c3v t) * Ss.phiU i x
      set c3V_s := ∑ i ∈ centralModes, (Ss.eig i + as) * Ss.psiFn i (c3u t) (c3v t) * Ss.phiV i x
      set c4U := y.k t * (y.state t).speedE ν ρ * refFaDotU ν (y.β t) x
      set c4V := y.k t * (y.state t).speedE ν ρ * refFaDotV ν (y.β t) x
      set c5U := (refFaU ν (y.β t) x - refFaU ν (y.β s) x) * (derivWithin y.k (Icc s₀ S) t - (y.state t).eps ν ρ * y.k t)
      set c5V := (refFaV ν (y.β t) x - refFaV ν (y.β s) x) * (derivWithin y.k (Icc s₀ S) t - (y.state t).eps ν ρ * y.k t)
      have hfacU : (y.factorJ ν ρ s₀ t)⁻¹ * (qU - b1U - b2U) +
          (((refA ν (y.β t) - as) * (dilOp ((y.state t).filtWu PF ρ χ F T hβt) x / y.factorJ ν ρ s₀ t) +
            (refMu ν (y.β t) - μs) * ((y.state t).filtWu PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t) -
            ((profEvalE ν (y.β t) x - Es x) * ((y.state t).filtWu PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t) +
              (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * ((y.state t).filtWv PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t))) +
          y.k t / y.factorJ ν ρ s₀ t * (2 * refA ν (y.β t) * refFaU ν (y.β t) x + 2 * refMu ν (y.β t) * refF0U ν (y.β t) x -
            2 * as * refFaU ν (y.β s) x - 2 * μs * refF0U ν (y.β s) x) +
          (y.factorJ ν ρ s₀ t)⁻¹ * c3U_s - y.k t / y.factorJ ν ρ s₀ t * (y.state t).speedE ν ρ * refFaDotU ν (y.β t) x -
          (refFaU ν (y.β t) x - refFaU ν (y.β s) x) * ((derivWithin y.k (Icc s₀ S) t - (y.state t).eps ν ρ * y.k t) / y.factorJ ν ρ s₀ t)) =
          (y.factorJ ν ρ s₀ t)⁻¹ * (qU - b1U - b2U + c1U + c2U + c3U_s - c4U - c5U) := by
        rw [ring_c1u_inv, div_mul_eq_mul_div (y.k t), div_mul_eq_mul_div (y.k t), div_mul_eq_mul_div (y.k t * _), ← mul_div_assoc]
        exact ring_fac8 _ _ _ _ _ _ _ _ _
      have hfacV : (y.factorJ ν ρ s₀ t)⁻¹ * (qV - b1V - b2V) +
          (((refA ν (y.β t) - as) * (dilOp ((y.state t).filtWv PF ρ χ F T hβt) x / y.factorJ ν ρ s₀ t) +
            ν⁻¹ * ((profEvalE ν (y.β t) x - Es x) * ((y.state t).filtWu PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t) +
              (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * ((y.state t).filtWv PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t))) +
          y.k t / y.factorJ ν ρ s₀ t * (2 * refA ν (y.β t) * refFaV ν (y.β t) x - 2 * as * refFaV ν (y.β s) x) +
          (y.factorJ ν ρ s₀ t)⁻¹ * c3V_s - y.k t / y.factorJ ν ρ s₀ t * (y.state t).speedE ν ρ * refFaDotV ν (y.β t) x -
          (refFaV ν (y.β t) x - refFaV ν (y.β s) x) * ((derivWithin y.k (Icc s₀ S) t - (y.state t).eps ν ρ * y.k t) / y.factorJ ν ρ s₀ t)) =
          (y.factorJ ν ρ s₀ t)⁻¹ * (qV - b1V - b2V + c1V + c2V + c3V_s - c4V - c5V) := by
        rw [ring_c1v_inv, div_mul_eq_mul_div (y.k t), div_mul_eq_mul_div (y.k t), div_mul_eq_mul_div (y.k t * _), ← mul_div_assoc]
        exact ring_fac8 _ _ _ _ _ _ _ _ _
      rw [hfacU, hfacV, abs_mul, abs_mul, abs_of_pos hJinv_pos, ← mul_add]
      have htriU : |qU - b1U - b2U + c1U + c2U + c3U_s - c4U - c5U| ≤
          |qU| + |b1U| + |b2U| + |c1U| + |c2U| + |c3U_s| + |c4U| + |c5U| := by
        have h1 := abs_sub (qU - b1U - b2U + c1U + c2U + c3U_s - c4U) c5U
        have h2 := abs_sub (qU - b1U - b2U + c1U + c2U + c3U_s) c4U
        have h3 := abs_add_le (qU - b1U - b2U + c1U + c2U) c3U_s
        have h4 := abs_add_le (qU - b1U - b2U + c1U) c2U
        have h5 := abs_add_le (qU - b1U - b2U) c1U
        have h6 := abs_sub (qU - b1U) b2U
        have h7 := abs_sub qU b1U
        linarith only [h1, h2, h3, h4, h5, h6, h7]
      have htriV : |qV - b1V - b2V + c1V + c2V + c3V_s - c4V - c5V| ≤
          |qV| + |b1V| + |b2V| + |c1V| + |c2V| + |c3V_s| + |c4V| + |c5V| := by
        have h1 := abs_sub (qV - b1V - b2V + c1V + c2V + c3V_s - c4V) c5V
        have h2 := abs_sub (qV - b1V - b2V + c1V + c2V + c3V_s) c4V
        have h3 := abs_add_le (qV - b1V - b2V + c1V + c2V) c3V_s
        have h4 := abs_add_le (qV - b1V - b2V + c1V) c2V
        have h5 := abs_add_le (qV - b1V - b2V) c1V
        have h6 := abs_sub (qV - b1V) b2V
        have h7 := abs_sub qV b1V
        linarith only [h1, h2, h3, h4, h5, h6, h7]
      have hsum8 : |qU - b1U - b2U + c1U + c2U + c3U_s - c4U - c5U| + |qV - b1V - b2V + c1V + c2V + c3V_s - c4V - c5V| ≤
          (C_Qgu + C_B1 + C_B2 + C_C1 + C_C2 + C_C3 + C_C4 + C_C5) * (1 + x) ^ mA := by
        simp only [add_mul]
        linarith only [htriU, htriV, hQgu_bd, hB1_bd, hB2_bd, hC1_bd, hC2_bd, hC3_bd, hC4_bd, hC5_bd]
      exact (mul_le_mul hJinv_U hsum8 (add_nonneg (abs_nonneg _) (abs_nonneg _)) hU0.le).trans_eq (by dsimp only [M_HJ_pt]; ring)
    · dsimp only [HJu_m, HJv_m]
      rw [ite_eq_right (fun h : t ∈ Icc s₀ S ∧ 0 < x => hpos h.2),
        ite_eq_right (fun h : t ∈ Icc s₀ S ∧ 0 < x => hpos h.2), abs_zero, add_zero]
      positivity
  -- Establish all 3 conclusions!
  let gHJ : ℝ → AugSpace as := fun t =>
    if ht : βmin ≤ y.β t then
      let HJu := fun x => dividedH_u' PF ρ χ F T y (Icc s₀ S) s₀ t ht x +
        defectJstU PF ρ χ F T y (Icc s₀ S) s₀ s t hβs ht x
      let HJv := fun x => dividedH_v' PF ρ χ F T y (Icc s₀ S) s₀ t ht x +
        defectJstV PF ρ χ F T y (Icc s₀ S) s₀ s t hβs ht x
      ((R10.toLpOU as (fun x => (HJu x : ℂ)), R10.toLpOU as (fun x => (HJv x : ℂ))), 0)
    else 0
  have hgHJ_eq_m : ∀ t ∈ Icc s₀ S, gHJ t = (toH2 as (HJu_m t) (HJv_m t), (0 : ℂ)) := fun t ht => by
    have hβt := hβ_min t ht
    dsimp only [gHJ]; rw [dite_eq_left hβt]
    refine Prod.ext ?_ rfl
    exact toH2_congr_pos (fun x hx => by dsimp only [HJu_m]; rw [ite_eq_left (And.intro ht hx), dite_eq_left hβt])
      (fun x hx => by dsimp only [HJv_m]; rw [ite_eq_left (And.intro ht hx), dite_eq_left hβt])
  dsimp only
  refine ⟨?_, ?_⟩
  · -- (1) `AEStronglyMeasurable gHJ (volume.restrict (Icc s₀ S))`
    have hm1 := aestronglyMeasurable_toLpOU_pair_of_joint has0 mA hHJu_m_meas hHJv_m_meas hHJ_m_bd
    have hm2 : AEStronglyMeasurable (fun t => (toH2 as (HJu_m t) (HJv_m t), (0 : ℂ))) (volume.restrict (Icc s₀ S)) :=
      hm1.prodMk aestronglyMeasurable_const
    refine hm2.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (hgHJ_eq_m t ht).symm
  · -- (2) Uniform norm bound `‖gHJ t‖ ≤ M_HJ` on `Icc s₀ S`
    refine ⟨M_HJ_pt * CgwA, fun t ht => ?_⟩
    change ‖gHJ t‖ ≤ M_HJ_pt * CgwA
    rw [hgHJ_eq_m t ht, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    exact toH2_norm_le_of_poly_bound has1 hM_HJ_pt_nn mA
      (hHJu_m_meas.comp (measurable_const.prodMk measurable_id))
      (hHJv_m_meas.comp (measurable_const.prodMk measurable_id)) (hHJ_m_bd t ht)

set_option maxHeartbeats 2400000 in
/-- **Part B of `interior_HJ_decomposition`: exact 16-row algebraic identity**
`((Js : ℝ) : ℂ) • Ss.splitKernel (s - t) (gHJ t) = ∑ k : Fin 16, interiorHJRows ... k t`. -/
private lemma interior_HJ_sum_eq {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (C : CutsData) {χ : ℝ → ℝ}
    (hThm : Dyn.VI.trajsourcev6_theorem_gen_statement PF ρ C)
    (hpinned : filteredprepv6_pinned_statement' PF C)
    (hcols : filteredprepv6_columns_statement' PF C)
    (hraw : filteredprepv6_rawreserve_statement' PF ρ C χ)
    (hcompat : filteredprepv6_compatibility_statement' PF ρ C χ)
    (hC1 : Need.mode_classical_C1 PF)
    (hcr : Need.central_row_bounds PF)
    (hP34 : Need.interior_parts34 PF C)
    (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹) (hχ : IsPhysCutoff C.R χ)
    (M₀ Ng Nδ Nn Ncut : PosPoly) (mcut : ℕ) (Cstar S0 Ccap H' : ℝ) (tp : CoarseTubeParams)
    (hCstar : 0 < Cstar) (hS0 : 4 ≤ S0) (hCcap : 0 < Ccap) (hH' : 0 < H') :
    ∃ βstar : ℝ, βmin ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ S →
        ExactGaugeH3 PF ρ χ F T y s₀ S →
        CoarseTube' PF ρ C χ M₀ tp F T y s₀ S →
        (∀ s ∈ Icc s₀ S,
          prepFnNorm ((y.state s).a ν) ((y.state s).P ν) C.H C.Jsp C.Kin
            (y.cutResU' ν ρ χ F T (Icc s₀ S) s) (y.cutResV' ν ρ χ F T (Icc s₀ S) s) ≤
            ((y.state s).P ν) ^ (-H') ∧
          ∀ x ≥ 0,
            |y.cutResU' ν ρ χ F T (Icc s₀ S) s x| + |y.cutResV' ν ρ χ F T (Icc s₀ S) s x| ≤
              Ncut.eval ((y.state s).a ν) * ((y.state s).P ν) ^ 4 * (1 + x) ^ mcut) →
        ∀ s ∈ Icc s₀ S, ∀ hβs : βmin ≤ y.β s,
          let as := refA ν (y.β s)
          let Ss := PF.five (y.β s) hβs
          let Js := y.factorJ ν ρ s₀ s
          let gHJ : ℝ → AugSpace as := fun t =>
            if ht : βmin ≤ y.β t then
              let HJu := fun x => dividedH_u' PF ρ χ F T y (Icc s₀ S) s₀ t ht x +
                defectJstU PF ρ χ F T y (Icc s₀ S) s₀ s t hβs ht x
              let HJv := fun x => dividedH_v' PF ρ χ F T y (Icc s₀ S) s₀ t ht x +
                defectJstV PF ρ χ F T y (Icc s₀ S) s₀ s t hβs ht x
              ((R10.toLpOU as (fun x => (HJu x : ℂ)), R10.toLpOU as (fun x => (HJv x : ℂ))), 0)
            else 0
          ∀ t ∈ Icc s₀ S,
            ((Js : ℝ) : ℂ) • Ss.splitKernel (s - t) (gHJ t) =
              ∑ k : Fin 16, interiorHJRows PF ρ χ F T y s₀ S s hβs k t := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  have hν0 : 0 < ν := by linarith only [PF.hν1]
  have hp1 : 1 < pExp ρ := Dyn.V.one_lt_pExp_of_ge_two hρ
  obtain ⟨βgpA, hβgpA_min, hgpA⟩ :=
    interior_groupA_facts PF C hThm hpinned hcols hraw hcompat hC1 hcr hP34 hρ hpν hχ
      M₀ Ng Nδ Nn Ncut mcut Cstar S0 Ccap H' tp hCstar hS0 hCcap hH'
  have hcols' := hcols; obtain ⟨Ncol, βcol, _, hcol⟩ := hcols'
  obtain ⟨Nprof, βp32, _, hp32⟩ := fimiv7_P32_profiles_proved PF.hν1 PF.hν2 C
  have hP34' := hP34; obtain ⟨N34, _, β34, _, _, _, _, h34_g, _, h34_m, _, _⟩ := hP34'
  obtain ⟨βreg, _, _, hreg⟩ :=
    interior_regularity_and_meas PF C hχ hP34 hcols hraw M₀ Ng Nδ Nn Cstar S0 Ccap tp hCstar hS0 hCcap
  obtain ⟨_, βsc, _, _, hsc⟩ :=
    interior_scale_dominance PF.hν1 PF.hν2 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  obtain ⟨βhh1, _, hh1⟩ := Dyn.V.posPoly_refA_mul_rpow_neg_le (Ng.mul M₀) (r := pExp ρ - 1) (by linarith only [hp1]) one_pos
  obtain ⟨βEF, _, hEF⟩ := profEvalE_and_profF_global_upper
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  obtain ⟨βC, hC⟩ := fixedCut_C1 canonColdFamily
  obtain ⟨βAs, hAs⟩ := ProfileC1.assemblev3_theorem canonColdFamily
  obtain ⟨βpc, _, hpc⟩ := interior_profile_cont hν
  set βstar : ℝ :=
    max (max (max (max βgpA βcol) (max βp32 β34)) (max (max βreg βsc) (max βhh1 βEF)))
      (max (max βF βC) (max (max βAs βpc) 16))
  have hβstar_min : βmin ≤ βstar :=
    hβgpA_min.trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))))
  refine ⟨βstar, hβstar_min, fun F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβ₀ hH1 hH2 hH3 hTube hcut s hs hβs => ?_⟩
  have hβ_ge : ∀ t ∈ Icc s₀ S, βstar ≤ y.β t := fun t ht =>
    hβ₀.trans (chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 ht)
  have hβ_min : ∀ t ∈ Icc s₀ S, βmin ≤ y.β t := fun t ht => hβstar_min.trans (hβ_ge t ht)
  have hβ_gpA : βgpA ≤ y.β s₀ :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀)))
  have hβ_col : ∀ t ∈ Icc s₀ S, βcol ≤ y.β t := fun t ht =>
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
  have hβ_p32 : ∀ t ∈ Icc s₀ S, βp32 ≤ y.β t := fun t ht =>
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
  have hβ_34 : ∀ t ∈ Icc s₀ S, β34 ≤ y.β t := fun t ht =>
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
  have hβ_reg : ∀ t ∈ Icc s₀ S, βreg ≤ y.β t := fun t ht =>
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
  have hβ_sc : βsc ≤ y.β s₀ :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀)))
  have hβ_hh1 : ∀ t ∈ Icc s₀ S, βhh1 ≤ y.β t := fun t ht =>
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
  have hβ_EF : ∀ t ∈ Icc s₀ S, βEF ≤ y.β t := fun t ht =>
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hβ_ge t ht))))
  have hβ_F : ∀ t ∈ Icc s₀ S, βF ≤ y.β t := fun t ht =>
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))
  have hβ_C : ∀ t ∈ Icc s₀ S, βC ≤ y.β t := fun t ht =>
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))
  have hβ_As : ∀ t ∈ Icc s₀ S, βAs ≤ y.β t := fun t ht =>
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))
  have hβ_pc : ∀ t ∈ Icc s₀ S, βpc ≤ y.β t := fun t ht =>
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht))))
  have hβ_16 : ∀ t ∈ Icc s₀ S, 16 ≤ y.β t := fun t ht =>
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge t ht)))
  set as := refA ν (y.β s); set Ps := refP ν (y.β s); set μs := refMu ν (y.β s)
  set Es := profEvalE ν (y.β s); set fs := profF ν (y.β s)
  set Ss := PF.five (y.β s) hβs; set Js := y.factorJ ν ρ s₀ s
  have hFs := hF (y.β s) (hβ_F s hs) ν hν
  have has50 : 50000 ≤ as := hFs.1
  have has0 : 0 < as := by linarith only [has50]
  have hPs8 : 10 ^ 8 ≤ Ps := hFs.2.2.2.1
  have hPs0 : 0 < Ps := by linarith only [hPs8]
  have hreg_all := hreg F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβ_reg hH1 hH2 hH3 hTube
  have hsc_all := hsc y s₀ S hctx.toChartPathCtx hβ_sc hH1
  obtain ⟨hgu_sum, _, _, _, hA_mem_any⟩ :=
    hgpA F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβ_gpA hH1 hH2 hH3 hTube hcut
  let gU := interiorGroupAU ν ρ χ F T y s₀ S
  let gV := interiorGroupAV ν ρ χ F T y s₀ S
  have hA_mem : ∀ k : Fin 9, ∀ t ∈ Icc s₀ S,
      MemLp (fun x => (gU k t x : ℂ)) 2 (ouMeasure (refA ν (y.β t))) ∧
      MemLp (fun x => (gV k t x : ℂ)) 2 (ouMeasure (refA ν (y.β t))) ∧
      MemLp (fun x => (gU k t x : ℂ)) 2 (ouMeasure as) ∧
      MemLp (fun x => (gV k t x : ℂ)) 2 (ouMeasure as) := fun k t ht =>
    let hat0 : 0 < refA ν (y.β t) := by linarith only [(hF (y.β t) (hβ_F t ht) ν hν).1]
    ⟨(hA_mem_any k t ht (refA ν (y.β t)) hat0).1, (hA_mem_any k t ht (refA ν (y.β t)) hat0).2,
     (hA_mem_any k t ht as has0).1, (hA_mem_any k t ht as has0).2⟩
  have hca : ContinuousOn (fun t => refA ν (y.β t)) (Icc s₀ S) := fun t ht => by
    obtain ⟨_, _, _, _, da, _, _, _, _, _, _, _, _⟩ := hC (y.β t) (hβ_C t ht) ν hν
    exact da.continuousAt.comp_continuousWithinAt (hctx.cont_β t ht)
  have hcμ : ContinuousOn (fun t => refMu ν (y.β t)) (Icc s₀ S) := fun t ht => by
    obtain ⟨_, _, _, _, _, _, _, _, _, dμ, _, _, _⟩ := hC (y.β t) (hβ_C t ht) ν hν
    exact dμ.continuousAt.comp_continuousWithinAt (hctx.cont_β t ht)
  have hcP : ContinuousOn (fun t => refP ν (y.β t)) (Icc s₀ S) := fun t ht => by
    obtain ⟨_, hPd, _⟩ := (hF (y.β t) (hβ_F t ht) ν hν).2.2.2.2.2.2.2.2.2.2
    exact hPd.continuousAt.comp_continuousWithinAt (hctx.cont_β t ht)
  have hceps : ContinuousOn (fun t => (y.state t).eps ν ρ) (Icc s₀ S) := by
    refine chartPathCtx_continuousOn_eps hctx.toChartPathCtx (fun β hβ' => ?_) hβ_C
    obtain ⟨_, _, _, _, da, _, _, _, _, dμ, _, _, _⟩ := hC β hβ' ν hν
    exact ⟨da.continuousAt, dμ.continuousAt⟩
  have hcJ : ContinuousOn (fun t => y.factorJ ν ρ s₀ t) (Icc s₀ S) := fun t ht =>
    (chartPathCtx_hasDerivWithinAt_factorJ hctx.s₀_lt_s₁ hceps ht).continuousWithinAt
  have hcJinv : ContinuousOn (fun t => (y.factorJ ν ρ s₀ t)⁻¹) (Icc s₀ S) :=
    hcJ.inv₀ fun t _ => (Real.exp_pos _).ne'
  have hmaj_cont : ContinuousOn (fun t =>
      y.β t + refA ν (y.β t) + refP ν (y.β t) + refMu ν (y.β t) + (y.factorJ ν ρ s₀ t)⁻¹) (Icc s₀ S) :=
    (((hctx.cont_β.add hca).add hcP).add hcμ).add hcJinv
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hmaj_cont
  set U : ℝ := max (max 1 M0) (max as (max Ps (max μs (y.β s))))
  have hU1 : 1 ≤ U := (le_max_left 1 M0).trans (le_max_left _ _)
  have hU0 : 0 < U := by linarith only [hU1]
  have has_U : as ≤ U := (le_max_left _ _).trans (le_max_right _ _)
  have hPs_U : Ps ≤ U := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hμs_U : μs ≤ U := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hβs_U : y.β s ≤ U := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hU_t : ∀ t ∈ Icc s₀ S,
      y.β t ≤ U ∧ refA ν (y.β t) ≤ U ∧ refP ν (y.β t) ≤ U ∧ refMu ν (y.β t) ≤ U ∧
      (y.factorJ ν ρ s₀ t)⁻¹ ≤ U := fun t ht => by
    have hFt := hF (y.β t) (hβ_F t ht) ν hν
    have hβt0 : 0 < y.β t := by linarith only [hβ_16 t ht]
    have hat0 : 0 < refA ν (y.β t) := by linarith only [hFt.1]
    have hPt0 : 0 < refP ν (y.β t) := by linarith only [hFt.2.2.2.1]
    have hμt0 : 0 < refMu ν (y.β t) := hFt.2.2.2.2.2.2.2.1
    have hJi0 : 0 < (y.factorJ ν ρ s₀ t)⁻¹ := inv_pos.mpr (Real.exp_pos _)
    have hbd : y.β t + refA ν (y.β t) + refP ν (y.β t) + refMu ν (y.β t) + (y.factorJ ν ρ s₀ t)⁻¹ ≤ U :=
      ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM0 t ht)).trans
        ((le_max_right 1 M0).trans (le_max_left _ _))
    exact ⟨by linarith only [hbd, hat0, hPt0, hμt0, hJi0], by linarith only [hbd, hβt0, hPt0, hμt0, hJi0],
      by linarith only [hbd, hβt0, hat0, hμt0, hJi0], by linarith only [hbd, hβt0, hat0, hPt0, hJi0],
      by linarith only [hbd, hβt0, hat0, hPt0, hμt0]⟩
  have hbhc1 : ∀ t ∈ Icc s₀ S, |(y.state t).b| + |y.h t| + |y.cVelOn ν (Icc s₀ S) t| ≤ 1 := fun t ht => by
    have h1 := hh1 ν hν (y.β t) (hβ_hh1 t ht)
    rw [PosPoly.eval_mul, show -(pExp ρ - 1) = 1 - pExp ρ by ring] at h1
    have h2 := (hH1 t ht).2.2.2.2
    change |(y.state t).b| + |y.h t| + |y.cVelOn ν (Icc s₀ S) t| ≤
      Ng.eval (refA ν (y.β t)) * (M₀.eval (refA ν (y.β t)) * (y.β t) ^ (1 - pExp ρ)) at h2
    linarith only [h1, h2]
  have hjm_cont : ∀ G : ℝ → ℝ → ℝ, ContinuousOn (Function.uncurry G) (Icc s₀ S ×ˢ univ) →
      Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then G t x else 0) := fun G hG => by
    have h1 : Measurable ((Icc s₀ S ×ˢ (univ : Set ℝ)).piecewise (Function.uncurry G) (fun _ => 0)) :=
      hG.measurable_piecewise continuousOn_const (measurableSet_Icc.prod MeasurableSet.univ)
    have heq : (Icc s₀ S ×ˢ (univ : Set ℝ)).piecewise (Function.uncurry G) (fun _ => 0) =
        Function.uncurry fun t x => if t ∈ Icc s₀ S then G t x else 0 := by
      ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
      · have htx : (t, x) ∈ Icc s₀ S ×ˢ (univ : Set ℝ) := ⟨ht, mem_univ x⟩
        simp only [Set.piecewise_eq_of_mem _ _ _ htx, Function.uncurry, ite_eq_left ht]
      · have htx : (t, x) ∉ Icc s₀ S ×ˢ (univ : Set ℝ) := fun h => ht h.1
        simp only [Set.piecewise_eq_of_notMem _ _ _ htx, Function.uncurry, ite_eq_right ht]
    exact heq ▸ h1
  have hc_profFW := hpc y s₀ S hctx.cont_β hβ_pc
  have hm_Et := hjm_cont (fun t x => profEvalE ν (y.β t) x) (Real.continuous_exp.comp_continuousOn hc_profFW.2)
  have hm_ft := hjm_cont _ hc_profFW.1
  have hEs_m : Measurable Es := (Real.continuous_exp.comp (continuousOn_univ.mp
    (((hAs ν hν).2.2.2.2.2.2.2 (y.β s) (hβ_As s hs)).2.2.2.2.2.2.1.2.continuousOn.comp
      continuous_abs.continuousOn fun _ _ => mem_Ici.mpr (abs_nonneg _)))).measurable
  have hfs_m : Measurable fs := (continuousOn_univ.mp
    (((hAs ν hν).2.2.2.2.2.2.2 (y.β s) (hβ_As s hs)).2.2.2.2.2.2.1.1.continuousOn.comp
      continuous_abs.continuousOn fun _ _ => mem_Ici.mpr (abs_nonneg _))).measurable
  have hFaUs_m : Measurable (refFaU ν (y.β s)) := by
    have heq : (fun x => if s ∈ Icc s₀ S then refFaU ν (y.β s) x else 0) = refFaU ν (y.β s) := by funext x; rw [ite_eq_left hs]
    exact heq ▸ hreg_all.hm_FaU.comp (measurable_const.prodMk measurable_id)
  have hFaVs_m : Measurable (refFaV ν (y.β s)) := by
    have heq : (fun x => if s ∈ Icc s₀ S then refFaV ν (y.β s) x else 0) = refFaV ν (y.β s) := by funext x; rw [ite_eq_left hs]
    exact heq ▸ hreg_all.hm_FaV.comp (measurable_const.prodMk measurable_id)
  have hF0Us_m : Measurable (refF0U ν (y.β s)) := by
    have heq : (fun x => if s ∈ Icc s₀ S then refF0U ν (y.β s) x else 0) = refF0U ν (y.β s) := by funext x; rw [ite_eq_left hs]
    exact heq ▸ hreg_all.hm_F0U.comp (measurable_const.prodMk measurable_id)
  have hm_mask : ∀ (f : ℝ → ℝ → ℝ), Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S then f t x else 0) →
      Measurable (Function.uncurry fun t x => if t ∈ Icc s₀ S ∧ 0 < x then f t x else 0) := fun f hf => by
    have heq : (Function.uncurry fun t x => if t ∈ Icc s₀ S ∧ 0 < x then f t x else 0) =
        (univ ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry fun t x => if t ∈ Icc s₀ S then f t x else 0) := by
      ext ⟨t, x⟩; by_cases hx : 0 < x
      · have hmem : (t, x) ∈ (univ : Set ℝ) ×ˢ Ioi (0 : ℝ) := ⟨mem_univ t, hx⟩
        by_cases ht : t ∈ Icc s₀ S
        · simp only [Function.uncurry, Set.indicator_of_mem hmem, ite_eq_left (And.intro ht hx), ite_eq_left ht]
        · simp only [Function.uncurry, Set.indicator_of_mem hmem, ite_eq_right (fun h : t ∈ Icc s₀ S ∧ 0 < x => ht h.1), ite_eq_right ht]
      · have hnmem : (t, x) ∉ (univ : Set ℝ) ×ˢ Ioi (0 : ℝ) := fun h => hx h.2
        simp only [Function.uncurry, Set.indicator_of_notMem hnmem, ite_eq_right (fun h : t ∈ Icc s₀ S ∧ 0 < x => hx h.2)]
    rw [heq]; exact hf.indicator (MeasurableSet.univ.prod measurableSet_Ioi)
  have hphi_mem_s : ∀ t ∈ Icc s₀ S, ∀ (hβt : βmin ≤ y.β t), ∀ i ∈ centralModes,
      MemLp (fun x => ((PF.five (y.β t) hβt).phiU i x : ℂ)) 2 (ouMeasure as) ∧
      MemLp (fun x => ((PF.five (y.β t) hβt).phiV i x : ℂ)) 2 (ouMeasure as) ∧
      MemLp (fun x => (projPhiDotU PF (y.β t) hβt i x : ℂ)) 2 (ouMeasure as) ∧
      MemLp (fun x => (projPhiDotV PF (y.β t) hβt i x : ℂ)) 2 (ouMeasure as) := fun t ht hβt i hi => by
    have hm_t := hreg_all.hm_modes i hi
    have h34_t := h34_m (y.β t) hβt (hβ_34 t ht) i hi
    have h1 : Measurable ((PF.five (y.β t) hβt).phiU i) := by
      have heq : (fun x => if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then (PF.five (y.β t) h).phiU i x else 0 else 0) = (PF.five (y.β t) hβt).phiU i := by funext x; rw [ite_eq_left ht, dite_eq_left hβt]
      exact heq ▸ hm_t.1.comp (measurable_const.prodMk measurable_id)
    have h2 : Measurable ((PF.five (y.β t) hβt).phiV i) := by
      have heq : (fun x => if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then (PF.five (y.β t) h).phiV i x else 0 else 0) = (PF.five (y.β t) hβt).phiV i := by funext x; rw [ite_eq_left ht, dite_eq_left hβt]
      exact heq ▸ hm_t.2.1.comp (measurable_const.prodMk measurable_id)
    have h3 : Measurable (projPhiDotU PF (y.β t) hβt i) := by
      have heq : (fun x => if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then projPhiDotU PF (y.β t) h i x else 0 else 0) = projPhiDotU PF (y.β t) hβt i := by funext x; rw [ite_eq_left ht, dite_eq_left hβt]
      exact heq ▸ hm_t.2.2.1.comp (measurable_const.prodMk measurable_id)
    have h4 : Measurable (projPhiDotV PF (y.β t) hβt i) := by
      have heq : (fun x => if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then projPhiDotV PF (y.β t) h i x else 0 else 0) = projPhiDotV PF (y.β t) hβt i := by funext x; rw [ite_eq_left ht, dite_eq_left hβt]
      exact heq ▸ hm_t.2.2.2.comp (measurable_const.prodMk measurable_id)
    exact ⟨memLp_ouMeasure_of_poly_bound (M := N34.eval (refA ν (y.β t)) * √(refP ν (y.β t))) has0 2 h1 fun x hx => by linarith only [h34_t.1 x hx, abs_nonneg ((PF.five (y.β t) hβt).phiV i x)],
      memLp_ouMeasure_of_poly_bound (M := N34.eval (refA ν (y.β t)) * √(refP ν (y.β t))) has0 2 h2 fun x hx => by linarith only [h34_t.1 x hx, abs_nonneg ((PF.five (y.β t) hβt).phiU i x)],
      memLp_ouMeasure_of_poly_bound (M := N34.eval (refA ν (y.β t)) * √(refP ν (y.β t))) has0 2 h3 fun x hx => by linarith only [h34_t.2.2.1 x hx, abs_nonneg (projPhiDotV PF (y.β t) hβt i x)],
      memLp_ouMeasure_of_poly_bound (M := N34.eval (refA ν (y.β t)) * √(refP ν (y.β t))) has0 2 h4 fun x hx => by linarith only [h34_t.2.2.1 x hx, abs_nonneg (projPhiDotU PF (y.β t) hβt i x)]⟩
  let c3u : ℝ → ℝ → ℝ := fun t x =>
    if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then
      (y.state t).remRu PF ρ χ F T h x - y.k t * (refFaU ν (y.β t) x - refFaU ν (y.β s) x) else 0 else 0
  let c3v : ℝ → ℝ → ℝ := fun t x =>
    if t ∈ Icc s₀ S then if h : βmin ≤ y.β t then
      (y.state t).remRv PF ρ χ F T h x - y.k t * (refFaV ν (y.β t) x - refFaV ν (y.β s) x) else 0 else 0
  have hc3u_m : Measurable (Function.uncurry c3u) := by
    have heq : Function.uncurry c3u = fun (p : ℝ × ℝ) =>
        (if p.1 ∈ Icc s₀ S then if h : βmin ≤ y.β p.1 then (y.state p.1).remRu PF ρ χ F T h p.2 else 0 else 0) -
        (if p.1 ∈ Icc s₀ S then y.k p.1 else 0) * ((if p.1 ∈ Icc s₀ S then refFaU ν (y.β p.1) p.2 else 0) - refFaU ν (y.β s) p.2) := by
      ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
      · have hβt := hβ_min t ht; simp only [Function.uncurry, c3u, ite_eq_left ht, dite_eq_left hβt]
      · simp only [Function.uncurry, c3u, ite_eq_right ht, zero_mul, sub_zero]
    rw [heq]; exact hreg_all.hm_Ru.sub ((hreg_all.hm_k.comp measurable_fst).mul (hreg_all.hm_FaU.sub (hFaUs_m.comp measurable_snd)))
  have hc3v_m : Measurable (Function.uncurry c3v) := by
    have heq : Function.uncurry c3v = fun (p : ℝ × ℝ) =>
        (if p.1 ∈ Icc s₀ S then if h : βmin ≤ y.β p.1 then (y.state p.1).remRv PF ρ χ F T h p.2 else 0 else 0) -
        (if p.1 ∈ Icc s₀ S then y.k p.1 else 0) * ((if p.1 ∈ Icc s₀ S then refFaV ν (y.β p.1) p.2 else 0) - refFaV ν (y.β s) p.2) := by
      ext ⟨t, x⟩; by_cases ht : t ∈ Icc s₀ S
      · have hβt := hβ_min t ht; simp only [Function.uncurry, c3v, ite_eq_left ht, dite_eq_left hβt]
      · simp only [Function.uncurry, c3v, ite_eq_right ht, zero_mul, sub_zero]
    rw [heq]; exact hreg_all.hm_Rv.sub ((hreg_all.hm_k.comp measurable_fst).mul (hreg_all.hm_FaV.sub (hFaVs_m.comp measurable_snd)))
  set C_c3_in : ℝ := tp.CP.eval U * U + tp.K.eval U * (2 * Ncol.eval U * U)
  have hc3_bd : ∀ t ∈ Icc s₀ S, ∀ x ≥ 0, |c3u t x| + |c3v t x| ≤ C_c3_in * (1 + x) ^ 2 := fun t ht x hx => by
    have hβt := hβ_min t ht
    have hFt := hF (y.β t) (hβ_F t ht) ν hν
    have hPt0 : 0 < refP ν (y.β t) := by linarith only [hFt.2.2.2.1]
    have hT := hTube t ht hβt; simp only [state_a_eq, state_P_eq] at hT
    have hΔ1 : deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) ≤ 1 := (hsc_all t ht).2.2.2.2.1
    have hR_le : |(y.state t).remRu PF ρ χ F T hβt x| + |(y.state t).remRv PF ρ χ F T hβt x| ≤ tp.CP.eval U * U * (1 + x) ^ 2 := by
      have h1 : |(y.state t).remRu PF ρ χ F T hβt x| + |(y.state t).remRv PF ρ χ F T hβt x| ≤
          tp.CP.eval (refA ν (y.β t)) * refP ν (y.β t) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) * (1 + x) ^ 2 := by
        linarith only [hT.2.2.2.1 x hx, abs_nonneg ((y.state t).filtWu PF ρ χ F T hβt x), abs_nonneg ((y.state t).filtWv PF ρ χ F T hβt x)]
      have h2 := mul_le_of_le_one_right (mul_nonneg (tp.CP.eval_nonneg (by linarith only [hFt.1])) hPt0.le) hΔ1
      exact h1.trans (mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul (tp.CP.eval_mono (by linarith only [hFt.1]) (hU_t t ht).2.1)
        (hU_t t ht).2.2.1 hPt0.le (tp.CP.eval_nonneg hU0.le))) (sq_nonneg _))
    have hk_le : |y.k t| ≤ tp.K.eval U :=
      (hT.2.2.2.2.1.trans (mul_le_of_le_one_right (tp.K.eval_nonneg (by linarith only [hFt.1])) hΔ1)).trans
        (tp.K.eval_mono (by linarith only [hFt.1]) (hU_t t ht).2.1)
    have hFat := ((hcol (y.β t) hβt (hβ_col t ht)).2.1 x hx).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (Ncol.eval_mono (by linarith only [hFt.1]) (hU_t t ht).2.1) (hU_t t ht).2.2.1 hPt0.le (Ncol.eval_nonneg hU0.le)) (by linarith only [hx]))
    have hFas := ((hcol (y.β s) hβs (hβ_col s hs)).2.1 x hx).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (Ncol.eval_mono has0.le has_U) hPs_U hPs0.le (Ncol.eval_nonneg hU0.le)) (by linarith only [hx]))
    have hFdiff : |refFaU ν (y.β t) x - refFaU ν (y.β s) x| + |refFaV ν (y.β t) x - refFaV ν (y.β s) x| ≤ 2 * Ncol.eval U * U * (1 + x) ^ 2 := by
      have h1x : 1 + x ≤ (1 + x) ^ 2 := by nlinarith only [hx]
      have h1 : |refFaU ν (y.β t) x - refFaU ν (y.β s) x| + |refFaV ν (y.β t) x - refFaV ν (y.β s) x| ≤ 2 * Ncol.eval U * U * (1 + x) := by
        linarith only [abs_sub (refFaU ν (y.β t) x) (refFaU ν (y.β s) x), abs_sub (refFaV ν (y.β t) x) (refFaV ν (y.β s) x), hFat, hFas]
      exact h1.trans (mul_le_mul_of_nonneg_left h1x (by have := Ncol.eval_nonneg hU0.le; positivity))
    simp only [c3u, c3v, ite_eq_left ht, dite_eq_left hβt]
    have htu := abs_sub ((y.state t).remRu PF ρ χ F T hβt x) (y.k t * (refFaU ν (y.β t) x - refFaU ν (y.β s) x))
    have htv := abs_sub ((y.state t).remRv PF ρ χ F T hβt x) (y.k t * (refFaV ν (y.β t) x - refFaV ν (y.β s) x))
    rw [abs_mul] at htu htv
    have hm := mul_le_mul hk_le hFdiff (add_nonneg (abs_nonneg _) (abs_nonneg _)) (tp.K.eval_nonneg hU0.le)
    rw [mul_add] at hm
    simp only [C_c3_in, add_mul, mul_assoc] at hR_le hm ⊢; linarith only [htu, htv, hR_le, hm]
  have hc3_mem_s : ∀ t ∈ Icc s₀ S,
      MemLp (fun x => (c3u t x : ℂ)) 2 (ouMeasure as) ∧ MemLp (fun x => (c3v t x : ℂ)) 2 (ouMeasure as) := fun t ht =>
    ⟨memLp_ouMeasure_of_poly_bound (M := C_c3_in) has0 2 (hc3u_m.comp (measurable_const.prodMk measurable_id))
        fun x hx => by linarith only [hc3_bd t ht x hx, abs_nonneg (c3v t x)],
     memLp_ouMeasure_of_poly_bound (M := C_c3_in) has0 2 (hc3v_m.comp (measurable_const.prodMk measurable_id))
        fun x hx => by linarith only [hc3_bd t ht x hx, abs_nonneg (c3u t x)]⟩
  have hdil_div : ∀ (f : ℝ → ℝ) (c x : ℝ), dilOp (fun z => f z / c) x = dilOp f x / c := fun f c x => by
    unfold dilOp; rw [deriv_div_const]; ring
  have hc3_psi_eq : ∀ t ∈ Icc s₀ S, ∀ (hβt : βmin ≤ y.β t), ∀ i ∈ centralModes,
      Ss.psiFn i
        (fun z => (y.state t).remRu PF ρ χ F T hβt z / y.factorJ ν ρ s₀ t -
          (y.k t / y.factorJ ν ρ s₀ t) * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
        (fun z => (y.state t).remRv PF ρ χ F T hβt z / y.factorJ ν ρ s₀ t -
          (y.k t / y.factorJ ν ρ s₀ t) * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) =
      (y.factorJ ν ρ s₀ t)⁻¹ * Ss.psiFn i (c3u t) (c3v t) := fun t ht hβt i _ => by
    have h1 : (fun z => (y.state t).remRu PF ρ χ F T hβt z / y.factorJ ν ρ s₀ t -
        (y.k t / y.factorJ ν ρ s₀ t) * (refFaU ν (y.β t) z - refFaU ν (y.β s) z)) =
        fun z => (y.factorJ ν ρ s₀ t)⁻¹ * c3u t z := by
      funext z; dsimp only [c3u]; rw [ite_eq_left ht, dite_eq_left hβt]; ring
    have h2 : (fun z => (y.state t).remRv PF ρ χ F T hβt z / y.factorJ ν ρ s₀ t -
        (y.k t / y.factorJ ν ρ s₀ t) * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) =
        fun z => (y.factorJ ν ρ s₀ t)⁻¹ * c3v t z := by
      funext z; dsimp only [c3v]; rw [ite_eq_left ht, dite_eq_left hβt]; ring
    rw [h1, h2]
    exact psiFn_smul_of_memLp Ss i (y.factorJ ν ρ s₀ t)⁻¹ (hc3_mem_s t ht).1 (hc3_mem_s t ht).2
  set C_C1 : ℝ := (2 * U) * (tp.CD.eval U * U) +
    (2 * U + (1 + ν⁻¹) * (2 * Real.exp 10 * U ^ 2 + 4 * Real.exp 10 * U ^ 3)) * (tp.CP.eval U * U)
  let gHJ : ℝ → AugSpace as := fun t =>
    if ht : βmin ≤ y.β t then
      let HJu := fun x => dividedH_u' PF ρ χ F T y (Icc s₀ S) s₀ t ht x +
        defectJstU PF ρ χ F T y (Icc s₀ S) s₀ s t hβs ht x
      let HJv := fun x => dividedH_v' PF ρ χ F T y (Icc s₀ S) s₀ t ht x +
        defectJstV PF ρ χ F T y (Icc s₀ S) s₀ s t hβs ht x
      ((R10.toLpOU as (fun x => (HJu x : ℂ)), R10.toLpOU as (fun x => (HJv x : ℂ))), 0)
    else 0
  dsimp only
  intro t ht
  have hβt := hβ_min t ht
  have hFt := hF (y.β t) (hβ_F t ht) ν hν
  have hat0 : 0 < refA ν (y.β t) := by linarith only [hFt.1]
  have hPt0 : 0 < refP ν (y.β t) := by linarith only [hFt.2.2.2.1]
  have hT := hTube t ht hβt; simp only [state_a_eq, state_P_eq] at hT
  have hJt_pos : 0 < y.factorJ ν ρ s₀ t := Real.exp_pos _
  have hJt_inv_pos : 0 < (y.factorJ ν ρ s₀ t)⁻¹ := inv_pos.mpr hJt_pos
  -- Define the 16 raw unscaled (except C1 already `1/Jt`) real terms `rawU, rawV : Fin 16 → ℝ → ℝ`
  -- Wait: define `termU, termV : Fin 16 → ℝ → ℝ` = the EXACT 16 summands of `HJu, HJv`!
  let Qgu : Fin 9 → ℝ → ℝ := fun k x =>
    gU k t x - ∑ i ∈ centralModes, (PF.five (y.β t) hβt).psiFn i (gU k t) (gV k t) * (PF.five (y.β t) hβt).phiU i x
  let Qgv : Fin 9 → ℝ → ℝ := fun k x =>
    gV k t x - ∑ i ∈ centralModes, (PF.five (y.β t) hβt).psiFn i (gU k t) (gV k t) * (PF.five (y.β t) hβt).phiV i x
  have hQ_mem : ∀ k : Fin 9, MemLp (fun x => (Qgu k x : ℂ)) 2 (ouMeasure as) ∧ MemLp (fun x => (Qgv k x : ℂ)) 2 (ouMeasure as) := fun k => by
    have hA := hA_mem k t ht
    constructor
    · have h1 : (fun x => (Qgu k x : ℂ)) = fun x => (gU k t x : ℂ) -
          ∑ i ∈ centralModes, (((PF.five (y.β t) hβt).psiFn i (gU k t) (gV k t) : ℝ) : ℂ) * ((PF.five (y.β t) hβt).phiU i x : ℂ) := by
        funext x; dsimp only [Qgu]; push_cast; rfl
      rw [h1]; exact hA.2.2.1.sub (memLp_finset_sum' centralModes fun i hi => (hphi_mem_s t ht hβt i hi).1.const_mul _)
    · have h1 : (fun x => (Qgv k x : ℂ)) = fun x => (gV k t x : ℂ) -
          ∑ i ∈ centralModes, (((PF.five (y.β t) hβt).psiFn i (gU k t) (gV k t) : ℝ) : ℂ) * ((PF.five (y.β t) hβt).phiV i x : ℂ) := by
        funext x; dsimp only [Qgv]; push_cast; rfl
      rw [h1]; exact hA.2.2.2.sub (memLp_finset_sum' centralModes fun i hi => (hphi_mem_s t ht hβt i hi).2.1.const_mul _)
  -- `St.psiFn i (sourceGU_u' t) (sourceGU_v' t) = ∑ k : Fin 9, St.psiFn i (gU k t) (gV k t)`
  have hpsi_sum : ∀ i ∈ centralModes,
      (PF.five (y.β t) hβt).psiFn i (y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t) (y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t) =
        ∑ k : Fin 9, (PF.five (y.β t) hβt).psiFn i (gU k t) (gV k t) := fun i _ => by
    have hu : y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t = fun x => ∑ k : Fin 9, gU k t x := funext fun x => (hgu_sum t ht x).1
    have hv : y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t = fun x => ∑ k : Fin 9, gV k t x := funext fun x => (hgu_sum t ht x).2
    rw [hu, hv]
    exact psiFn_finset_sum_of_memLp (PF.five (y.β t) hβt) i Finset.univ (fun k => gU k t) (fun k => gV k t)
      (fun k _ => (hA_mem k t ht).1) (fun k _ => (hA_mem k t ht).2.1)
  let rawU : Fin 16 → ℝ → ℝ := fin16
    (Qgu ⟨0, by decide⟩) (Qgu ⟨1, by decide⟩) (Qgu ⟨2, by decide⟩) (Qgu ⟨3, by decide⟩)
    (Qgu ⟨4, by decide⟩) (Qgu ⟨5, by decide⟩) (Qgu ⟨6, by decide⟩) (Qgu ⟨7, by decide⟩)
    (Qgu ⟨8, by decide⟩)
    (fun x => -((y.state t).speedE ν ρ * ∑ i ∈ centralModes,
      psiDotFn PF (y.β t) i ((y.state t).remRu PF ρ χ F T hβt) ((y.state t).remRv PF ρ χ F T hβt) * (PF.five (y.β t) hβt).phiU i x))
    (fun x => -((y.state t).speedE ν ρ * ∑ i ∈ centralModes,
      (y.state t).modeQ PF ρ χ F T hβt i * projPhiDotU PF (y.β t) hβt i x))
    (fun x =>
      let barWu := fun z => (y.state t).filtWu PF ρ χ F T hβt z / y.factorJ ν ρ s₀ t
      let barWv := fun z => (y.state t).filtWv PF ρ χ F T hβt z / y.factorJ ν ρ s₀ t
      (refA ν (y.β t) - as) * dilOp barWu x + (refMu ν (y.β t) - μs) * barWu x -
        ((profEvalE ν (y.β t) x - Es x) * barWu x + (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * barWv x))
    (fun x => y.k t * (2 * refA ν (y.β t) * refFaU ν (y.β t) x + 2 * refMu ν (y.β t) * refF0U ν (y.β t) x -
      2 * as * refFaU ν (y.β s) x - 2 * μs * refF0U ν (y.β s) x))
    (fun x => ∑ i ∈ centralModes, (Ss.eig i + as) * Ss.psiFn i (c3u t) (c3v t) * Ss.phiU i x)
    (fun x => -(y.k t * (y.state t).speedE ν ρ * refFaDotU ν (y.β t) x))
    (fun x => -((derivWithin y.k (Icc s₀ S) t - (y.state t).eps ν ρ * y.k t) * (refFaU ν (y.β t) x - refFaU ν (y.β s) x)))
  let rawV : Fin 16 → ℝ → ℝ := fin16
    (Qgv ⟨0, by decide⟩) (Qgv ⟨1, by decide⟩) (Qgv ⟨2, by decide⟩) (Qgv ⟨3, by decide⟩)
    (Qgv ⟨4, by decide⟩) (Qgv ⟨5, by decide⟩) (Qgv ⟨6, by decide⟩) (Qgv ⟨7, by decide⟩)
    (Qgv ⟨8, by decide⟩)
    (fun x => -((y.state t).speedE ν ρ * ∑ i ∈ centralModes,
      psiDotFn PF (y.β t) i ((y.state t).remRu PF ρ χ F T hβt) ((y.state t).remRv PF ρ χ F T hβt) * (PF.five (y.β t) hβt).phiV i x))
    (fun x => -((y.state t).speedE ν ρ * ∑ i ∈ centralModes,
      (y.state t).modeQ PF ρ χ F T hβt i * projPhiDotV PF (y.β t) hβt i x))
    (fun x =>
      let barWu := fun z => (y.state t).filtWu PF ρ χ F T hβt z / y.factorJ ν ρ s₀ t
      let barWv := fun z => (y.state t).filtWv PF ρ χ F T hβt z / y.factorJ ν ρ s₀ t
      (refA ν (y.β t) - as) * dilOp barWv x +
        ν⁻¹ * ((profEvalE ν (y.β t) x - Es x) * barWu x + (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * barWv x))
    (fun x => y.k t * (2 * refA ν (y.β t) * refFaV ν (y.β t) x - 2 * as * refFaV ν (y.β s) x))
    (fun x => ∑ i ∈ centralModes, (Ss.eig i + as) * Ss.psiFn i (c3u t) (c3v t) * Ss.phiV i x)
    (fun x => -(y.k t * (y.state t).speedE ν ρ * refFaDotV ν (y.β t) x))
    (fun x => -((derivWithin y.k (Icc s₀ S) t - (y.state t).eps ν ρ * y.k t) * (refFaV ν (y.β t) x - refFaV ν (y.β s) x)))
  let Jinv : ℝ := (y.factorJ ν ρ s₀ t)⁻¹
  let sc : Fin 16 → ℝ := fin16 Jinv Jinv Jinv Jinv Jinv Jinv Jinv Jinv Jinv Jinv Jinv 1 Jinv Jinv Jinv Jinv
  let termU : Fin 16 → ℝ → ℝ := fun k x => sc k * rawU k x
  let termV : Fin 16 → ℝ → ℝ := fun k x => sc k * rawV k x
  -- `MemLp 2 (ouMeasure as)` for all 16 `rawU k, rawV k`
  have hraw_mem : ∀ k : Fin 16,
      MemLp (fun x => (rawU k x : ℂ)) 2 (ouMeasure as) ∧ MemLp (fun x => (rawV k x : ℂ)) 2 (ouMeasure as) := by
    have hFaUt_m : Measurable (refFaU ν (y.β t)) := by
      have heq : (fun x => if t ∈ Icc s₀ S then refFaU ν (y.β t) x else 0) = refFaU ν (y.β t) := by funext x; rw [ite_eq_left ht]
      exact heq ▸ hreg_all.hm_FaU.comp (measurable_const.prodMk measurable_id)
    have hFaVt_m : Measurable (refFaV ν (y.β t)) := by
      have heq : (fun x => if t ∈ Icc s₀ S then refFaV ν (y.β t) x else 0) = refFaV ν (y.β t) := by funext x; rw [ite_eq_left ht]
      exact heq ▸ hreg_all.hm_FaV.comp (measurable_const.prodMk measurable_id)
    have hF0Ut_m : Measurable (refF0U ν (y.β t)) := by
      have heq : (fun x => if t ∈ Icc s₀ S then refF0U ν (y.β t) x else 0) = refF0U ν (y.β t) := by funext x; rw [ite_eq_left ht]
      exact heq ▸ hreg_all.hm_F0U.comp (measurable_const.prodMk measurable_id)
    have hFaDotUt_m : Measurable (refFaDotU ν (y.β t)) := by
      have heq : (fun x => if t ∈ Icc s₀ S then refFaDotU ν (y.β t) x else 0) = refFaDotU ν (y.β t) := by funext x; rw [ite_eq_left ht]
      exact heq ▸ hreg_all.hm_FaDotU.comp (measurable_const.prodMk measurable_id)
    have hFaDotVt_m : Measurable (refFaDotV ν (y.β t)) := by
      have heq : (fun x => if t ∈ Icc s₀ S then refFaDotV ν (y.β t) x else 0) = refFaDotV ν (y.β t) := by funext x; rw [ite_eq_left ht]
      exact heq ▸ hreg_all.hm_FaDotV.comp (measurable_const.prodMk measurable_id)
    have hFa_mem : MemLp (fun x => (refFaU ν (y.β t) x : ℂ)) 2 (ouMeasure as) ∧
        MemLp (fun x => (refFaV ν (y.β t) x : ℂ)) 2 (ouMeasure as) ∧
        MemLp (fun x => (refFaU ν (y.β s) x : ℂ)) 2 (ouMeasure as) ∧
        MemLp (fun x => (refFaV ν (y.β s) x : ℂ)) 2 (ouMeasure as) := by
      have hct := (hcol (y.β t) hβt (hβ_col t ht)).2.1
      have hcs := (hcol (y.β s) hβs (hβ_col s hs)).2.1
      refine ⟨memLp_ouMeasure_of_poly_bound (M := Ncol.eval (refA ν (y.β t)) * refP ν (y.β t)) has0 1 hFaUt_m fun x hx => by rw [pow_one]; linarith only [hct x hx, abs_nonneg (refFaV ν (y.β t) x)],
        memLp_ouMeasure_of_poly_bound (M := Ncol.eval (refA ν (y.β t)) * refP ν (y.β t)) has0 1 hFaVt_m fun x hx => by rw [pow_one]; linarith only [hct x hx, abs_nonneg (refFaU ν (y.β t) x)],
        memLp_ouMeasure_of_poly_bound (M := Ncol.eval as * Ps) has0 1 hFaUs_m fun x hx => by rw [pow_one]; linarith only [hcs x hx, abs_nonneg (refFaV ν (y.β s) x)],
        memLp_ouMeasure_of_poly_bound (M := Ncol.eval as * Ps) has0 1 hFaVs_m fun x hx => by rw [pow_one]; linarith only [hcs x hx, abs_nonneg (refFaU ν (y.β s) x)]⟩
    have hF0_mem : MemLp (fun x => (refF0U ν (y.β t) x : ℂ)) 2 (ouMeasure as) ∧
        MemLp (fun x => (refF0U ν (y.β s) x : ℂ)) 2 (ouMeasure as) := by
      have hht : |y.h t| ≤ 1 := by linarith only [hbhc1 t ht, abs_nonneg (y.state t).b, abs_nonneg (y.cVelOn ν (Icc s₀ S) t)]
      have hhs : |y.h s| ≤ 1 := by linarith only [hbhc1 s hs, abs_nonneg (y.state s).b, abs_nonneg (y.cVelOn ν (Icc s₀ S) s)]
      exact ⟨memLp_ouMeasure_of_poly_bound (M := Nprof.eval (refA ν (y.β t)) * refP ν (y.β t) ^ 2) has0 2 hF0Ut_m fun x hx => by
          linarith only [(hp32 (y.β t) (hβ_p32 t ht) (y.h t) hht).2 x hx, abs_nonneg (refSdotU ν (y.β t) x), abs_nonneg (refSdotV ν (y.β t) x), abs_nonneg (profW ν (y.β t) x - (calW (y.β t) + 2 * y.h t))],
        memLp_ouMeasure_of_poly_bound (M := Nprof.eval as * Ps ^ 2) has0 2 hF0Us_m fun x hx => by
          linarith only [(hp32 (y.β s) (hβ_p32 s hs) (y.h s) hhs).2 x hx, abs_nonneg (refSdotU ν (y.β s) x), abs_nonneg (refSdotV ν (y.β s) x), abs_nonneg (profW ν (y.β s) x - (calW (y.β s) + 2 * y.h s))]⟩
    intro k; fin_cases k
    · simp only [rawU, rawV, fin16]; exact hQ_mem 0
    · simp only [rawU, rawV, fin16]; exact hQ_mem 1
    · simp only [rawU, rawV, fin16]; exact hQ_mem 2
    · simp only [rawU, rawV, fin16]; exact hQ_mem 3
    · simp only [rawU, rawV, fin16]; exact hQ_mem 4
    · simp only [rawU, rawV, fin16]; exact hQ_mem 5
    · simp only [rawU, rawV, fin16]; exact hQ_mem 6
    · simp only [rawU, rawV, fin16]; exact hQ_mem 7
    · simp only [rawU, rawV, fin16]; exact hQ_mem 8
    · -- k = 9 (B1)
      simp only [rawU, rawV, fin16, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_sum]
      exact ⟨((memLp_finset_sum' centralModes fun i hi => (hphi_mem_s t ht hβt i hi).1.const_mul _).const_mul _).neg,
        ((memLp_finset_sum' centralModes fun i hi => (hphi_mem_s t ht hβt i hi).2.1.const_mul _).const_mul _).neg⟩
    · -- k = 10 (B2)
      simp only [rawU, rawV, fin16, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_sum]
      exact ⟨((memLp_finset_sum' centralModes fun i hi => (hphi_mem_s t ht hβt i hi).2.2.1.const_mul _).const_mul _).neg,
        ((memLp_finset_sum' centralModes fun i hi => (hphi_mem_s t ht hβt i hi).2.2.2.const_mul _).const_mul _).neg⟩
    · -- k = 11 (C1)
      simp only [rawU, rawV, fin16]
      have hWu_m : Measurable (fun x => if 0 < x then (y.state t).filtWu PF ρ χ F T hβt x else 0) := by
        have heq : (fun x => if t ∈ Icc s₀ S ∧ 0 < x then if h : βmin ≤ y.β t then (y.state t).filtWu PF ρ χ F T h x else 0 else 0) =
            fun x => if 0 < x then (y.state t).filtWu PF ρ χ F T hβt x else 0 := by
          funext x; by_cases hx : 0 < x
          · rw [ite_eq_left (And.intro ht hx), dite_eq_left hβt, ite_eq_left hx]
          · rw [ite_eq_right (fun h : t ∈ Icc s₀ S ∧ 0 < x => hx h.2), ite_eq_right hx]
        exact heq ▸ (hm_mask _ hreg_all.hm_Wu).comp (measurable_const.prodMk measurable_id)
      have hWv_m : Measurable (fun x => if 0 < x then (y.state t).filtWv PF ρ χ F T hβt x else 0) := by
        have heq : (fun x => if t ∈ Icc s₀ S ∧ 0 < x then if h : βmin ≤ y.β t then (y.state t).filtWv PF ρ χ F T h x else 0 else 0) =
            fun x => if 0 < x then (y.state t).filtWv PF ρ χ F T hβt x else 0 := by
          funext x; by_cases hx : 0 < x
          · rw [ite_eq_left (And.intro ht hx), dite_eq_left hβt, ite_eq_left hx]
          · rw [ite_eq_right (fun h : t ∈ Icc s₀ S ∧ 0 < x => hx h.2), ite_eq_right hx]
        exact heq ▸ (hm_mask _ hreg_all.hm_Wv).comp (measurable_const.prodMk measurable_id)
      have hDWu_m : Measurable (fun x => if 0 < x then dilOp ((y.state t).filtWu PF ρ χ F T hβt) x else 0) := by
        have heq : (fun x => if t ∈ Icc s₀ S ∧ 0 < x then if h : βmin ≤ y.β t then dilOp ((y.state t).filtWu PF ρ χ F T h) x else 0 else 0) =
            fun x => if 0 < x then dilOp ((y.state t).filtWu PF ρ χ F T hβt) x else 0 := by
          funext x; by_cases hx : 0 < x
          · rw [ite_eq_left (And.intro ht hx), dite_eq_left hβt, ite_eq_left hx]
          · rw [ite_eq_right (fun h : t ∈ Icc s₀ S ∧ 0 < x => hx h.2), ite_eq_right hx]
        exact heq ▸ hreg_all.hm_DWu.comp (measurable_const.prodMk measurable_id)
      have hDWv_m : Measurable (fun x => if 0 < x then dilOp ((y.state t).filtWv PF ρ χ F T hβt) x else 0) := by
        have heq : (fun x => if t ∈ Icc s₀ S ∧ 0 < x then if h : βmin ≤ y.β t then dilOp ((y.state t).filtWv PF ρ χ F T h) x else 0 else 0) =
            fun x => if 0 < x then dilOp ((y.state t).filtWv PF ρ χ F T hβt) x else 0 := by
          funext x; by_cases hx : 0 < x
          · rw [ite_eq_left (And.intro ht hx), dite_eq_left hβt, ite_eq_left hx]
          · rw [ite_eq_right (fun h : t ∈ Icc s₀ S ∧ 0 < x => hx h.2), ite_eq_right hx]
        exact heq ▸ hreg_all.hm_DWv.comp (measurable_const.prodMk measurable_id)
      have hEt_m : Measurable (profEvalE ν (y.β t)) := by
        have heq : (fun x => if t ∈ Icc s₀ S then profEvalE ν (y.β t) x else 0) = profEvalE ν (y.β t) := by funext x; rw [ite_eq_left ht]
        exact heq ▸ hm_Et.comp (measurable_const.prodMk measurable_id)
      have hft_m : Measurable (profF ν (y.β t)) := by
        have heq : (fun x => if t ∈ Icc s₀ S then profF ν (y.β t) x else 0) = profF ν (y.β t) := by funext x; rw [ite_eq_left ht]
        exact heq ▸ hm_ft.comp (measurable_const.prodMk measurable_id)
      have hc1_bd : ∀ x > 0, |rawU ⟨11, by decide⟩ x| + |rawV ⟨11, by decide⟩ x| ≤ (U * C_C1) * (1 + x) ^ 4 := fun x hx => by
        simp only [rawU, rawV, fin16]
        rw [hdil_div, hdil_div]
        have h1 : |((refA ν (y.β t) - as) * (dilOp ((y.state t).filtWu PF ρ χ F T hβt) x / y.factorJ ν ρ s₀ t) +
            (refMu ν (y.β t) - μs) * ((y.state t).filtWu PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t) -
            ((profEvalE ν (y.β t) x - Es x) * ((y.state t).filtWu PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t) +
              (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * ((y.state t).filtWv PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t)))| +
          |((refA ν (y.β t) - as) * (dilOp ((y.state t).filtWv PF ρ χ F T hβt) x / y.factorJ ν ρ s₀ t) +
            ν⁻¹ * ((profEvalE ν (y.β t) x - Es x) * ((y.state t).filtWu PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t) +
              (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * ((y.state t).filtWv PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t)))| =
          (y.factorJ ν ρ s₀ t)⁻¹ * (|(refA ν (y.β t) - as) * dilOp ((y.state t).filtWu PF ρ χ F T hβt) x + (refMu ν (y.β t) - μs) * (y.state t).filtWu PF ρ χ F T hβt x -
            ((profEvalE ν (y.β t) x - Es x) * (y.state t).filtWu PF ρ χ F T hβt x + (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * (y.state t).filtWv PF ρ χ F T hβt x)| +
          |(refA ν (y.β t) - as) * dilOp ((y.state t).filtWv PF ρ χ F T hβt) x +
            ν⁻¹ * ((profEvalE ν (y.β t) x - Es x) * (y.state t).filtWu PF ρ χ F T hβt x + (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * (y.state t).filtWv PF ρ χ F T hβt x)|) := by
          rw [ring_c1u_inv, ring_c1v_inv, abs_mul, abs_mul, abs_of_pos hJt_inv_pos, ← mul_add]
        rw [h1]
        have hEFt := hEF ν hν (y.β t) (hβ_EF t ht)
        have hEFs := hEF ν hν (y.β s) (hβ_EF s hs)
        have hΔ1 : deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) ≤ 1 := (hsc_all t ht).2.2.2.2.1
        have h1x : 1 ≤ 1 + x := by linarith only [hx]
        have h12 : (1 + x) ^ 2 ≤ (1 + x) ^ 4 := pow_le_pow_right₀ h1x (by norm_num)
        have h13 : (1 + x) ^ 3 ≤ (1 + x) ^ 4 := pow_le_pow_right₀ h1x (by norm_num)
        have hDW_le : |dilOp ((y.state t).filtWu PF ρ χ F T hβt) x| + |dilOp ((y.state t).filtWv PF ρ χ F T hβt) x| ≤ tp.CD.eval U * U * (1 + x) ^ 4 :=
          (hT.2.1 x hx.le).trans (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (mul_nonneg (tp.CD.eval_nonneg hat0.le) hPt0.le) hΔ1).trans
            (mul_le_mul (tp.CD.eval_mono hat0.le (hU_t t ht).2.1) (hU_t t ht).2.2.1 hPt0.le (tp.CD.eval_nonneg hU0.le))) (by positivity))
        have hW_le : |(y.state t).filtWu PF ρ χ F T hβt x| + |(y.state t).filtWv PF ρ χ F T hβt x| ≤ tp.CP.eval U * U * (1 + x) ^ 2 := by
          have hA : |(y.state t).filtWu PF ρ χ F T hβt x| + |(y.state t).filtWv PF ρ χ F T hβt x| ≤
              tp.CP.eval (refA ν (y.β t)) * refP ν (y.β t) * deltaScale M₀ ρ (refA ν (y.β t)) (y.β t) * (1 + x) ^ 2 := by
            linarith only [hT.2.2.2.1 x hx.le, abs_nonneg ((y.state t).remRu PF ρ χ F T hβt x), abs_nonneg ((y.state t).remRv PF ρ χ F T hβt x)]
          exact hA.trans (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (mul_nonneg (tp.CP.eval_nonneg hat0.le) hPt0.le) hΔ1).trans
            (mul_le_mul (tp.CP.eval_mono hat0.le (hU_t t ht).2.1) (hU_t t ht).2.2.1 hPt0.le (tp.CP.eval_nonneg hU0.le))) (sq_nonneg _))
        have ha_d : |refA ν (y.β t) - as| ≤ 2 * U := by rw [abs_le]; constructor <;> linarith only [hat0, has0, (hU_t t ht).2.1, has_U]
        have hμ_d : |refMu ν (y.β t) - μs| ≤ 2 * U := by rw [abs_le]; constructor <;> linarith only [hFt.2.2.2.2.2.2.2.1, hFs.2.2.2.2.2.2.2.1, (hU_t t ht).2.2.2.1, hμs_U]
        have hEd : |profEvalE ν (y.β t) x - Es x| ≤ 2 * Real.exp 10 * U ^ 2 := by
          have hA := abs_sub (profEvalE ν (y.β t) x) (Es x); rw [abs_of_pos (hEFt.1 x hx.le).1, abs_of_pos (hEFs.1 x hx.le).1] at hA
          have hPt2 : refP ν (y.β t) ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ hPt0.le (hU_t t ht).2.2.1 2
          have hPs2 : Ps ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ hPs0.le hPs_U 2
          nlinarith only [hA, (hEFt.1 x hx.le).2, (hEFs.1 x hx.le).2, hPt2, hPs2, Real.exp_pos 10]
        have hEfd : |profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x| ≤ 4 * Real.exp 10 * U ^ 3 * (1 + x) := by
          have hA := abs_sub (profEvalE ν (y.β t) x * profF ν (y.β t) x) (Es x * fs x)
          rw [abs_of_pos (mul_pos (hEFt.1 x hx.le).1 (hEFt.2 x hx.le).1), abs_of_pos (mul_pos (hEFs.1 x hx.le).1 (hEFs.2 x hx.le).1)] at hA
          have h2 : profEvalE ν (y.β t) x * profF ν (y.β t) x ≤ 2 * Real.exp 10 * U ^ 3 * (1 + x) := by
            have hP2 := pow_le_pow_left₀ hPt0.le (hU_t t ht).2.2.1 2
            have hB : refP ν (y.β t) ^ 2 * y.β t ≤ U ^ 3 := (mul_le_mul hP2 (hU_t t ht).1 (by linarith only [hβ_16 t ht]) (sq_nonneg U)).trans_eq (by ring)
            have hM := mul_le_mul (hEFt.1 x hx.le).2 (hEFt.2 x hx.le).2 (hEFt.2 x hx.le).1.le (by positivity)
            calc profEvalE ν (y.β t) x * profF ν (y.β t) x ≤ (2 * Real.exp 10 * (refP ν (y.β t) ^ 2 * y.β t)) * (1 + x) := by linarith only [hM]
              _ ≤ (2 * Real.exp 10 * U ^ 3) * (1 + x) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by positivity)) (by linarith only [hx])
              _ = 2 * Real.exp 10 * U ^ 3 * (1 + x) := by ring
          have h3 : Es x * fs x ≤ 2 * Real.exp 10 * U ^ 3 * (1 + x) := by
            have hP2 := pow_le_pow_left₀ hPs0.le hPs_U 2
            have hB : Ps ^ 2 * y.β s ≤ U ^ 3 := (mul_le_mul hP2 hβs_U (by linarith only [hβ_16 s hs]) (sq_nonneg U)).trans_eq (by ring)
            have hM := mul_le_mul (hEFs.1 x hx.le).2 (hEFs.2 x hx.le).2 (hEFs.2 x hx.le).1.le (by positivity)
            calc Es x * fs x ≤ (2 * Real.exp 10 * (Ps ^ 2 * y.β s)) * (1 + x) := by linarith only [hM]
              _ ≤ (2 * Real.exp 10 * U ^ 3) * (1 + x) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by positivity)) (by linarith only [hx])
              _ = 2 * Real.exp 10 * U ^ 3 * (1 + x) := by ring
          linarith only [hA, h2, h3]
        set react := (profEvalE ν (y.β t) x - Es x) * (y.state t).filtWu PF ρ χ F T hβt x +
          (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * (y.state t).filtWv PF ρ χ F T hβt x
        have hreact : |react| ≤ (2 * Real.exp 10 * U ^ 2 + 4 * Real.exp 10 * U ^ 3) * (tp.CP.eval U * U) * (1 + x) ^ 4 := by
          have htri := abs_add_le ((profEvalE ν (y.β t) x - Es x) * (y.state t).filtWu PF ρ χ F T hβt x)
            ((profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * (y.state t).filtWv PF ρ χ F T hβt x)
          rw [abs_mul, abs_mul] at htri
          have hWu : |(y.state t).filtWu PF ρ χ F T hβt x| ≤ tp.CP.eval U * U * (1 + x) ^ 4 :=
            (by linarith only [hW_le, abs_nonneg ((y.state t).filtWv PF ρ χ F T hβt x)] : |(y.state t).filtWu PF ρ χ F T hβt x| ≤ tp.CP.eval U * U * (1 + x) ^ 2).trans
              (mul_le_mul_of_nonneg_left h12 (by have := tp.CP.eval_nonneg hU0.le; positivity))
          have hWv : |(y.state t).filtWv PF ρ χ F T hβt x| ≤ tp.CP.eval U * U * (1 + x) ^ 2 := by
            linarith only [hW_le, abs_nonneg ((y.state t).filtWu PF ρ χ F T hβt x)]
          have hA := mul_le_mul hEd hWu (abs_nonneg _) (by positivity)
          have hB : |profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x| * |(y.state t).filtWv PF ρ χ F T hβt x| ≤
              4 * Real.exp 10 * U ^ 3 * (tp.CP.eval U * U) * (1 + x) ^ 4 :=
            ((mul_le_mul hEfd hWv (abs_nonneg _) (by positivity)).trans_eq (by ring :
              4 * Real.exp 10 * U ^ 3 * (1 + x) * (tp.CP.eval U * U * (1 + x) ^ 2) =
              4 * Real.exp 10 * U ^ 3 * (tp.CP.eval U * U) * (1 + x) ^ 3)).trans
              (mul_le_mul_of_nonneg_left h13 (by have := tp.CP.eval_nonneg hU0.le; positivity))
          simp only [add_mul, mul_assoc] at hA hB ⊢
          linarith only [htri, hA, hB]
        have hu1 := (abs_sub ((refA ν (y.β t) - as) * dilOp ((y.state t).filtWu PF ρ χ F T hβt) x +
            (refMu ν (y.β t) - μs) * (y.state t).filtWu PF ρ χ F T hβt x) react).trans
          (add_le_add (abs_add_le ((refA ν (y.β t) - as) * dilOp ((y.state t).filtWu PF ρ χ F T hβt) x)
            ((refMu ν (y.β t) - μs) * (y.state t).filtWu PF ρ χ F T hβt x)) le_rfl)
        have hv1 := abs_add_le ((refA ν (y.β t) - as) * dilOp ((y.state t).filtWv PF ρ χ F T hβt) x) (ν⁻¹ * react)
        have hν_abs : |ν⁻¹| = ν⁻¹ := abs_of_pos (inv_pos.mpr hν0)
        rw [abs_mul, abs_mul] at hu1; rw [abs_mul, abs_mul, hν_abs] at hv1
        have hA := mul_le_mul ha_d hDW_le (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
        rw [mul_add] at hA
        have hB := mul_le_mul hμ_d ((by linarith only [hW_le, abs_nonneg ((y.state t).filtWv PF ρ χ F T hβt x)] :
          |(y.state t).filtWu PF ρ χ F T hβt x| ≤ tp.CP.eval U * U * (1 + x) ^ 2).trans
            (mul_le_mul_of_nonneg_left h12 (by have := tp.CP.eval_nonneg hU0.le; positivity))) (abs_nonneg _) (by positivity)
        have hC := mul_le_mul_of_nonneg_left hreact (show 0 ≤ 1 + ν⁻¹ by positivity)
        rw [add_mul, one_mul] at hC
        have htot : |(refA ν (y.β t) - as) * dilOp ((y.state t).filtWu PF ρ χ F T hβt) x +
              (refMu ν (y.β t) - μs) * (y.state t).filtWu PF ρ χ F T hβt x - react| +
            |(refA ν (y.β t) - as) * dilOp ((y.state t).filtWv PF ρ χ F T hβt) x + ν⁻¹ * react| ≤
            C_C1 * (1 + x) ^ 4 := by
          simp only [C_C1, add_mul, mul_assoc] at hA hB hC ⊢
          linarith only [hu1, hv1, hA, hB, hC]
        exact (mul_le_mul (hU_t t ht).2.2.2.2 htot (add_nonneg (abs_nonneg _) (abs_nonneg _)) hU0.le).trans_eq (by ring)
      constructor
      · refine memLp_of_poly_bound_pos (M := U * C_C1) has0 4 ?_ fun x hx => by
          have h1 := hc1_bd x hx; simp only [rawU, rawV, fin16] at h1
          linarith only [h1, abs_nonneg ((refA ν (y.β t) - as) * dilOp (fun z => (y.state t).filtWv PF ρ χ F T hβt z / y.factorJ ν ρ s₀ t) x +
            ν⁻¹ * ((profEvalE ν (y.β t) x - Es x) * ((y.state t).filtWu PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t) +
              (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * ((y.state t).filtWv PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t)))]
        have heq : (fun x => if 0 < x then
            (refA ν (y.β t) - as) * dilOp (fun z => (y.state t).filtWu PF ρ χ F T hβt z / y.factorJ ν ρ s₀ t) x +
              (refMu ν (y.β t) - μs) * ((y.state t).filtWu PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t) -
              ((profEvalE ν (y.β t) x - Es x) * ((y.state t).filtWu PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t) +
                (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * ((y.state t).filtWv PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t)) else 0) = fun x =>
            (y.factorJ ν ρ s₀ t)⁻¹ * ((refA ν (y.β t) - as) * (if 0 < x then dilOp ((y.state t).filtWu PF ρ χ F T hβt) x else 0) +
              (refMu ν (y.β t) - μs) * (if 0 < x then (y.state t).filtWu PF ρ χ F T hβt x else 0) -
              ((profEvalE ν (y.β t) x - Es x) * (if 0 < x then (y.state t).filtWu PF ρ χ F T hβt x else 0) +
                (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * (if 0 < x then (y.state t).filtWv PF ρ χ F T hβt x else 0))) := by
          funext x; rw [hdil_div]; by_cases hx : 0 < x
          · simp only [ite_eq_left hx]; exact ring_c1u_inv _ _ _ _ _ _ _ _
          · simp only [ite_eq_right hx, mul_zero, add_zero, sub_self]
        rw [heq]; exact measurable_const.mul (((measurable_const.mul hDWu_m).add (measurable_const.mul hWu_m)).sub
          (((hEt_m.sub hEs_m).mul hWu_m).add (((hEt_m.mul hft_m).sub (hEs_m.mul hfs_m)).mul hWv_m)))
      · refine memLp_of_poly_bound_pos (M := U * C_C1) has0 4 ?_ fun x hx => by
          have h1 := hc1_bd x hx; simp only [rawU, rawV, fin16] at h1
          linarith only [h1, abs_nonneg ((refA ν (y.β t) - as) * dilOp (fun z => (y.state t).filtWu PF ρ χ F T hβt z / y.factorJ ν ρ s₀ t) x +
            (refMu ν (y.β t) - μs) * ((y.state t).filtWu PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t) -
            ((profEvalE ν (y.β t) x - Es x) * ((y.state t).filtWu PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t) +
              (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * ((y.state t).filtWv PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t)))]
        have heq : (fun x => if 0 < x then
            (refA ν (y.β t) - as) * dilOp (fun z => (y.state t).filtWv PF ρ χ F T hβt z / y.factorJ ν ρ s₀ t) x +
              ν⁻¹ * ((profEvalE ν (y.β t) x - Es x) * ((y.state t).filtWu PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t) +
                (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * ((y.state t).filtWv PF ρ χ F T hβt x / y.factorJ ν ρ s₀ t)) else 0) = fun x =>
            (y.factorJ ν ρ s₀ t)⁻¹ * ((refA ν (y.β t) - as) * (if 0 < x then dilOp ((y.state t).filtWv PF ρ χ F T hβt) x else 0) +
              ν⁻¹ * ((profEvalE ν (y.β t) x - Es x) * (if 0 < x then (y.state t).filtWu PF ρ χ F T hβt x else 0) +
                (profEvalE ν (y.β t) x * profF ν (y.β t) x - Es x * fs x) * (if 0 < x then (y.state t).filtWv PF ρ χ F T hβt x else 0))) := by
          funext x; rw [hdil_div]; by_cases hx : 0 < x
          · simp only [ite_eq_left hx]; exact ring_c1v_inv _ _ _ _ _ _ _ _
          · simp only [ite_eq_right hx, mul_zero, add_zero]
        rw [heq]; exact measurable_const.mul ((measurable_const.mul hDWv_m).add
          (measurable_const.mul (((hEt_m.sub hEs_m).mul hWu_m).add (((hEt_m.mul hft_m).sub (hEs_m.mul hfs_m)).mul hWv_m))))
    · -- k = 12 (C2)
      simp only [rawU, rawV, fin16, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add]
      exact ⟨((((hFa_mem.1.const_mul _).add (hF0_mem.1.const_mul _)).sub (hFa_mem.2.2.1.const_mul _)).sub (hF0_mem.2.const_mul _)).const_mul _,
        ((hFa_mem.2.1.const_mul _).sub (hFa_mem.2.2.2.const_mul _)).const_mul _⟩
    · -- k = 13 (C3)
      simp only [rawU, rawV, fin16, Complex.ofReal_sum, Complex.ofReal_mul]
      exact ⟨memLp_finset_sum' centralModes fun i hi => (hphi_mem_s s hs hβs i hi).1.const_mul _,
        memLp_finset_sum' centralModes fun i hi => (hphi_mem_s s hs hβs i hi).2.1.const_mul _⟩
    · -- k = 14 (C4)
      simp only [rawU, rawV, fin16, Complex.ofReal_neg, Complex.ofReal_mul]
      have hfd := (h34_g (y.β t) (hβ_34 t ht)).2.2
      have hfdU := memLp_ouMeasure_of_poly_bound (M := N34.eval (refA ν (y.β t)) * refP ν (y.β t) ^ 2) has0 2 hFaDotUt_m fun x hx => by linarith only [hfd x hx, abs_nonneg (refFaDotV ν (y.β t) x)]
      have hfdV := memLp_ouMeasure_of_poly_bound (M := N34.eval (refA ν (y.β t)) * refP ν (y.β t) ^ 2) has0 2 hFaDotVt_m fun x hx => by linarith only [hfd x hx, abs_nonneg (refFaDotU ν (y.β t) x)]
      exact ⟨(hfdU.const_mul _).neg, (hfdV.const_mul _).neg⟩
    · -- k = 15 (C5)
      simp only [rawU, rawV, fin16, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_sub]
      exact ⟨((hFa_mem.1.sub hFa_mem.2.2.1).const_mul _).neg,
        ((hFa_mem.2.1.sub hFa_mem.2.2.2).const_mul _).neg⟩
  have hterm_mem : ∀ k : Fin 16,
      MemLp (fun x => (termU k x : ℂ)) 2 (ouMeasure as) ∧ MemLp (fun x => (termV k x : ℂ)) 2 (ouMeasure as) := fun k => by
    have hu : (fun x => (termU k x : ℂ)) = fun x => ((sc k : ℝ) : ℂ) * (rawU k x : ℂ) := by funext x; dsimp only [termU]; push_cast; rfl
    have hv : (fun x => (termV k x : ℂ)) = fun x => ((sc k : ℝ) : ℂ) * (rawV k x : ℂ) := by funext x; dsimp only [termV]; push_cast; rfl
    rw [hu, hv]; exact ⟨(hraw_mem k).1.const_mul _, (hraw_mem k).2.const_mul _⟩
  -- Pointwise equality `HJu = ∑ k : Fin 16, termU k` and `HJv = ∑ k : Fin 16, termV k`
  have hHJ_eq_sum : (fun x => dividedH_u' PF ρ χ F T y (Icc s₀ S) s₀ t hβt x + defectJstU PF ρ χ F T y (Icc s₀ S) s₀ s t hβs hβt x) =
      (fun x => ∑ k : Fin 16, termU k x) ∧
      (fun x => dividedH_v' PF ρ χ F T y (Icc s₀ S) s₀ t hβt x + defectJstV PF ρ χ F T y (Icc s₀ S) s₀ s t hβs hβt x) =
      (fun x => ∑ k : Fin 16, termV k x) := by
    constructor <;> funext x
    · have hQsum : y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t x -
          ∑ i ∈ centralModes, (PF.five (y.β t) hβt).psiFn i (y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t)
            (y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t) * (PF.five (y.β t) hβt).phiU i x =
          ∑ k : Fin 9, Qgu k x := by
        rw [(hgu_sum t ht x).1]
        have h1 : (∑ i ∈ centralModes, (PF.five (y.β t) hβt).psiFn i (y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t)
            (y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t) * (PF.five (y.β t) hβt).phiU i x) =
            ∑ k : Fin 9, ∑ i ∈ centralModes, (PF.five (y.β t) hβt).psiFn i (gU k t) (gV k t) * (PF.five (y.β t) hβt).phiU i x := by
          calc ∑ i ∈ centralModes, (PF.five (y.β t) hβt).psiFn i (y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t)
                (y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t) * (PF.five (y.β t) hβt).phiU i x
              = ∑ i ∈ centralModes, (∑ k : Fin 9, (PF.five (y.β t) hβt).psiFn i (gU k t) (gV k t)) * (PF.five (y.β t) hβt).phiU i x :=
                Finset.sum_congr rfl fun i hi => by rw [hpsi_sum i hi]
            _ = ∑ i ∈ centralModes, ∑ k : Fin 9, (PF.five (y.β t) hβt).psiFn i (gU k t) (gV k t) * (PF.five (y.β t) hβt).phiU i x :=
                Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
            _ = _ := Finset.sum_comm
        rw [h1, ← Finset.sum_sub_distrib]
      have hsum3 : (∑ i ∈ centralModes, (Ss.eig i + as) *
          Ss.psiFn i (fun z => (y.state t).remRu PF ρ χ F T hβt z / y.factorJ ν ρ s₀ t -
            y.k t / y.factorJ ν ρ s₀ t * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
            (fun z => (y.state t).remRv PF ρ χ F T hβt z / y.factorJ ν ρ s₀ t -
            y.k t / y.factorJ ν ρ s₀ t * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) * Ss.phiU i x) =
          (y.factorJ ν ρ s₀ t)⁻¹ * ∑ i ∈ centralModes, (Ss.eig i + as) * Ss.psiFn i (c3u t) (c3v t) * Ss.phiU i x := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_; rw [hc3_psi_eq t ht hβt i hi]; ring
      unfold dividedH_u' defectJstU; dsimp only; simp only [state_a_eq, state_mu_eq]
      rw [hQsum, hsum3, sum_fin9, sum_fin16]
      simp only [termU, sc, rawU, Jinv, fin16, one_mul]
      rw [div_mul_eq_mul_div (y.k t), div_mul_eq_mul_div (y.k t), div_mul_eq_mul_div (y.k t * _),
        mul_comm (refFaU ν (y.β t) x - refFaU ν (y.β s) x), div_mul_eq_mul_div]
      exact ring16_split _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    · have hQsum : y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t x -
          ∑ i ∈ centralModes, (PF.five (y.β t) hβt).psiFn i (y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t)
            (y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t) * (PF.five (y.β t) hβt).phiV i x =
          ∑ k : Fin 9, Qgv k x := by
        rw [(hgu_sum t ht x).2]
        have h1 : (∑ i ∈ centralModes, (PF.five (y.β t) hβt).psiFn i (y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t)
            (y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t) * (PF.five (y.β t) hβt).phiV i x) =
            ∑ k : Fin 9, ∑ i ∈ centralModes, (PF.five (y.β t) hβt).psiFn i (gU k t) (gV k t) * (PF.five (y.β t) hβt).phiV i x := by
          calc ∑ i ∈ centralModes, (PF.five (y.β t) hβt).psiFn i (y.sourceGU_u' ν ρ χ F T (Icc s₀ S) t)
                (y.sourceGU_v' ν ρ χ F T (Icc s₀ S) t) * (PF.five (y.β t) hβt).phiV i x
              = ∑ i ∈ centralModes, (∑ k : Fin 9, (PF.five (y.β t) hβt).psiFn i (gU k t) (gV k t)) * (PF.five (y.β t) hβt).phiV i x :=
                Finset.sum_congr rfl fun i hi => by rw [hpsi_sum i hi]
            _ = ∑ i ∈ centralModes, ∑ k : Fin 9, (PF.five (y.β t) hβt).psiFn i (gU k t) (gV k t) * (PF.five (y.β t) hβt).phiV i x :=
                Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
            _ = _ := Finset.sum_comm
        rw [h1, ← Finset.sum_sub_distrib]
      have hsum3 : (∑ i ∈ centralModes, (Ss.eig i + as) *
          Ss.psiFn i (fun z => (y.state t).remRu PF ρ χ F T hβt z / y.factorJ ν ρ s₀ t -
            y.k t / y.factorJ ν ρ s₀ t * (refFaU ν (y.β t) z - refFaU ν (y.β s) z))
            (fun z => (y.state t).remRv PF ρ χ F T hβt z / y.factorJ ν ρ s₀ t -
            y.k t / y.factorJ ν ρ s₀ t * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) * Ss.phiV i x) =
          (y.factorJ ν ρ s₀ t)⁻¹ * ∑ i ∈ centralModes, (Ss.eig i + as) * Ss.psiFn i (c3u t) (c3v t) * Ss.phiV i x := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_; rw [hc3_psi_eq t ht hβt i hi]; ring
      unfold dividedH_v' defectJstV; dsimp only; simp only [state_a_eq]
      rw [hQsum, hsum3, sum_fin9, sum_fin16]
      simp only [termV, sc, rawV, Jinv, fin16, one_mul]
      rw [div_mul_eq_mul_div (y.k t), div_mul_eq_mul_div (y.k t), div_mul_eq_mul_div (y.k t * _),
        mul_comm (refFaV ν (y.β t) x - refFaV ν (y.β s) x), div_mul_eq_mul_div]
      exact ring16_split _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  -- Now distribute `toH2`, `Ss.splitKernel`, and `((Js : ℝ) : ℂ) •` across `∑ k : Fin 16`!
  rw [dite_eq_left hβt]
  change ((Js : ℝ) : ℂ) • Ss.splitKernel (s - t)
    (toH2 as (fun x => dividedH_u' PF ρ χ F T y (Icc s₀ S) s₀ t hβt x + defectJstU PF ρ χ F T y (Icc s₀ S) s₀ s t hβs hβt x)
      (fun x => dividedH_v' PF ρ χ F T y (Icc s₀ S) s₀ t hβt x + defectJstV PF ρ χ F T y (Icc s₀ S) s₀ s t hβs hβt x), 0) = _
  rw [hHJ_eq_sum.1, hHJ_eq_sum.2,
    toH2_finset_sum_of_memLp Finset.univ termU termV (fun k _ => (hterm_mem k).1) (fun k _ => (hterm_mem k).2)]
  have hprod_sum : (∑ k : Fin 16, toH2 as (termU k) (termV k), (0 : ℂ)) =
      ∑ k : Fin 16, (toH2 as (termU k) (termV k), (0 : ℂ)) :=
    Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
  rw [hprod_sum, splitKernel_finset_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsm_k : ((Js : ℝ) : ℂ) • Ss.splitKernel (s - t) (toH2 as (termU k) (termV k), 0) =
      (((Js * sc k : ℝ)) : ℂ) • Ss.splitKernel (s - t) (toH2 as (rawU k) (rawV k), 0) := by
    have h1 : (toH2 as (termU k) (termV k), (0 : ℂ)) = ((sc k : ℝ) : ℂ) • (toH2 as (rawU k) (rawV k), (0 : ℂ)) := by
      dsimp only [termU, termV]
      rw [toH2_smul_of_memLp (sc k) (hraw_mem k).1 (hraw_mem k).2]
      exact Prod.ext rfl (by simp)
    rw [h1, splitKernel_smul, smul_smul, ← Complex.ofReal_mul]
  rw [hsm_k]
  have hJs_div : Js * (y.factorJ ν ρ s₀ t)⁻¹ = Js / y.factorJ ν ρ s₀ t := div_eq_mul_inv _ _ |>.symm
  have hc3_fn_eq : (c3u t = fun z => (y.state t).remRu PF ρ χ F T hβt z - y.k t * (refFaU ν (y.β t) z - refFaU ν (y.β s) z)) ∧
      (c3v t = fun z => (y.state t).remRv PF ρ χ F T hβt z - y.k t * (refFaV ν (y.β t) z - refFaV ν (y.β s) z)) :=
    ⟨funext fun z => by dsimp only [c3u]; rw [ite_eq_left ht, dite_eq_left hβt],
     funext fun z => by dsimp only [c3v]; rw [ite_eq_left ht, dite_eq_left hβt]⟩
  fin_cases k
  · simp only [interiorHJRows, projRowKernel, toH2, sc, Jinv, rawU, rawV, Qgu, Qgv, gU, gV, interiorGroupAU, interiorGroupAV, fin16, fin9, dite_eq_left hβt]; rw [hJs_div]
  · simp only [interiorHJRows, projRowKernel, toH2, sc, Jinv, rawU, rawV, Qgu, Qgv, gU, gV, interiorGroupAU, interiorGroupAV, fin16, fin9, dite_eq_left hβt]; rw [hJs_div]
  · simp only [interiorHJRows, projRowKernel, toH2, sc, Jinv, rawU, rawV, Qgu, Qgv, gU, gV, interiorGroupAU, interiorGroupAV, fin16, fin9, dite_eq_left hβt]; rw [hJs_div]
  · simp only [interiorHJRows, projRowKernel, toH2, sc, Jinv, rawU, rawV, Qgu, Qgv, gU, gV, interiorGroupAU, interiorGroupAV, fin16, fin9, dite_eq_left hβt]; rw [hJs_div]
  · simp only [interiorHJRows, projRowKernel, toH2, sc, Jinv, rawU, rawV, Qgu, Qgv, gU, gV, interiorGroupAU, interiorGroupAV, fin16, fin9, dite_eq_left hβt]; rw [hJs_div]
  · simp only [interiorHJRows, projRowKernel, toH2, sc, Jinv, rawU, rawV, Qgu, Qgv, gU, gV, interiorGroupAU, interiorGroupAV, fin16, fin9, dite_eq_left hβt]; rw [hJs_div]
  · simp only [interiorHJRows, projRowKernel, toH2, sc, Jinv, rawU, rawV, Qgu, Qgv, gU, gV, interiorGroupAU, interiorGroupAV, fin16, fin9, dite_eq_left hβt]; rw [hJs_div]
  · simp only [interiorHJRows, projRowKernel, toH2, sc, Jinv, rawU, rawV, Qgu, Qgv, gU, gV, interiorGroupAU, interiorGroupAV, fin16, fin9, dite_eq_left hβt]; rw [hJs_div]
  · simp only [interiorHJRows, projRowKernel, toH2, sc, Jinv, rawU, rawV, Qgu, Qgv, gU, gV, interiorGroupAU, interiorGroupAV, fin16, fin9, dite_eq_left hβt]; rw [hJs_div]
  · simp only [interiorHJRows, rawRowKernel, toH2, sc, Jinv, rawU, rawV, fin16, dite_eq_left hβt]; rw [hJs_div]
  · simp only [interiorHJRows, rawRowKernel, toH2, sc, Jinv, rawU, rawV, fin16, dite_eq_left hβt]; rw [hJs_div]
  · simp only [interiorHJRows, toH2, sc, rawU, rawV, fin16, dite_eq_left hβt, mul_one]; rfl
  · simp only [interiorHJRows, rawRowKernel, toH2, sc, Jinv, rawU, rawV, fin16]; rw [hJs_div]
  · simp only [interiorHJRows, rawRowKernel, toH2, sc, Jinv, rawU, rawV, fin16, dite_eq_left hβt, hc3_fn_eq.1, hc3_fn_eq.2]; rw [hJs_div]
  · simp only [interiorHJRows, rawRowKernel, toH2, sc, Jinv, rawU, rawV, fin16]; rw [hJs_div]
  · simp only [interiorHJRows, rawRowKernel, toH2, sc, Jinv, rawU, rawV, fin16]; rw [hJs_div]

/-- **Algebraic 16-row decomposition, `AEStronglyMeasurable`, and uniform `X²`-norm bound**
for the forcing `g_HJ t = (HJ t, 0)` on `Icc s₀ S`. -/
private lemma interior_HJ_decomposition {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (C : CutsData) {χ : ℝ → ℝ}
    (hThm : Dyn.VI.trajsourcev6_theorem_gen_statement PF ρ C)
    (hpinned : filteredprepv6_pinned_statement' PF C)
    (hcols : filteredprepv6_columns_statement' PF C)
    (hraw : filteredprepv6_rawreserve_statement' PF ρ C χ)
    (hcompat : filteredprepv6_compatibility_statement' PF ρ C χ)
    (hC1 : Need.mode_classical_C1 PF)
    (hcr : Need.central_row_bounds PF)
    (hP34 : Need.interior_parts34 PF C)
    (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹) (hχ : IsPhysCutoff C.R χ)
    (M₀ Ng Nδ Nn Ncut : PosPoly) (mcut : ℕ) (Cstar S0 Ccap H' : ℝ) (tp : CoarseTubeParams)
    (hCstar : 0 < Cstar) (hS0 : 4 ≤ S0) (hCcap : 0 < Ccap) (hH' : 0 < H') :
    ∃ βstar : ℝ, βmin ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
        βstar ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ S →
        ExactGaugeH3 PF ρ χ F T y s₀ S →
        CoarseTube' PF ρ C χ M₀ tp F T y s₀ S →
        (∀ s ∈ Icc s₀ S,
          prepFnNorm ((y.state s).a ν) ((y.state s).P ν) C.H C.Jsp C.Kin
            (y.cutResU' ν ρ χ F T (Icc s₀ S) s) (y.cutResV' ν ρ χ F T (Icc s₀ S) s) ≤
            ((y.state s).P ν) ^ (-H') ∧
          ∀ x ≥ 0,
            |y.cutResU' ν ρ χ F T (Icc s₀ S) s x| + |y.cutResV' ν ρ χ F T (Icc s₀ S) s x| ≤
              Ncut.eval ((y.state s).a ν) * ((y.state s).P ν) ^ 4 * (1 + x) ^ mcut) →
        ∀ s ∈ Icc s₀ S, ∀ hβs : βmin ≤ y.β s,
          let as := refA ν (y.β s)
          let Ss := PF.five (y.β s) hβs
          let Js := y.factorJ ν ρ s₀ s
          let gHJ : ℝ → AugSpace as := fun t =>
            if ht : βmin ≤ y.β t then
              let HJu := fun x => dividedH_u' PF ρ χ F T y (Icc s₀ S) s₀ t ht x +
                defectJstU PF ρ χ F T y (Icc s₀ S) s₀ s t hβs ht x
              let HJv := fun x => dividedH_v' PF ρ χ F T y (Icc s₀ S) s₀ t ht x +
                defectJstV PF ρ χ F T y (Icc s₀ S) s₀ s t hβs ht x
              ((R10.toLpOU as (fun x => (HJu x : ℂ)), R10.toLpOU as (fun x => (HJv x : ℂ))), 0)
            else 0
          AEStronglyMeasurable gHJ (volume.restrict (Icc s₀ S)) ∧
          (∃ M_HJ : ℝ, ∀ t ∈ Icc s₀ S, ‖gHJ t‖ ≤ M_HJ) ∧
          (∀ t ∈ Icc s₀ S,
            ((Js : ℝ) : ℂ) • Ss.splitKernel (s - t) (gHJ t) =
              ∑ k : Fin 16, interiorHJRows PF ρ χ F T y s₀ S s hβs k t) := by
  obtain ⟨β₁, hβ₁, h1⟩ :=
    interior_HJ_meas_bd PF C hThm hpinned hcols hraw hcompat hC1 hcr hP34 hρ hpν hχ
      M₀ Ng Nδ Nn Ncut mcut Cstar S0 Ccap H' tp hCstar hS0 hCcap hH'
  obtain ⟨β₂, _, h2⟩ :=
    interior_HJ_sum_eq PF C hThm hpinned hcols hraw hcompat hC1 hcr hP34 hρ hpν hχ
      M₀ Ng Nδ Nn Ncut mcut Cstar S0 Ccap H' tp hCstar hS0 hCcap hH'
  refine ⟨max β₁ β₂, hβ₁.trans (le_max_left _ _), fun F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβ₀ hH1 hH2 hH3 hTube hcut s hs hβs => ?_⟩
  have hA := h1 F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ ((le_max_left _ _).trans hβ₀) hH1 hH2 hH3 hTube hcut s hs hβs
  have hB := h2 F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ ((le_max_right _ _).trans hβ₀) hH1 hH2 hH3 hTube hcut s hs hβs
  exact ⟨hA.1, hA.2, hB⟩

private lemma integrableOn_finset_sum' {ι : Type*} [DecidableEq ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set ℝ} (F : Finset ι) (f : ι → ℝ → E)
    (hf : ∀ i ∈ F, IntegrableOn (f i) S) :
    IntegrableOn (fun t => ∑ i ∈ F, f i t) S := by
  induction F using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact integrableOn_zero
  | @insert k s hks ih =>
    simp only [Finset.sum_insert hks]
    exact (hf k (Finset.mem_insert_self k s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma projRowKernel_mem_pairFormDomain {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (y : ChartTraj) (s₀ s : ℝ) (hβs : βmin ≤ y.β s)
    (Gu Gv : ℝ → ℝ → ℝ) {t : ℝ} (hne : s - t ≠ 0) :
    R10.pairFormDomain (PF.coupled (y.β s) hβs).ha
      (projRowKernel PF ρ y s₀ s hβs Gu Gv t).1 := by
  have hPhi : ∀ j ∈ unstableModes, (PF.five (y.β s) hβs).PhiAug j ∈ SemigroupReal.augDom (PF.coupled (y.β s) hβs).ha :=
    fun j _ => Submodule.mem_prod.mpr ⟨Submodule.sub_mem _ ((PF.five (y.β s) hβs).phi j).2 (Submodule.smul_mem _ _ (PF.five (y.β s) hβs).hFa_dom), Submodule.mem_top⟩
  exact (splitKernel_mem_pairFormDomain (PF.five (y.β s) hβs) hPhi hne _).smul _

private lemma rawRowKernel_mem_pairFormDomain {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (y : ChartTraj) (s₀ s : ℝ) (hβs : βmin ≤ y.β s)
    (Gu Gv : ℝ → ℝ → ℝ) {t : ℝ} (hne : s - t ≠ 0) :
    R10.pairFormDomain (PF.coupled (y.β s) hβs).ha
      (rawRowKernel PF ρ y s₀ s hβs Gu Gv t).1 := by
  have hPhi : ∀ j ∈ unstableModes, (PF.five (y.β s) hβs).PhiAug j ∈ SemigroupReal.augDom (PF.coupled (y.β s) hβs).ha :=
    fun j _ => Submodule.mem_prod.mpr ⟨Submodule.sub_mem _ ((PF.five (y.β s) hβs).phi j).2 (Submodule.smul_mem _ _ (PF.five (y.β s) hβs).hFa_dom), Submodule.mem_top⟩
  exact (splitKernel_mem_pairFormDomain (PF.five (y.β s) hβs) hPhi hne _).smul _

private lemma setIntegral_finset_sum' {ι : Type*} [DecidableEq ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {S : Set ℝ} (F : Finset ι)
    (f : ι → ℝ → E) (hf : ∀ i ∈ F, IntegrableOn (f i) S) :
    (∫ t in S, ∑ i ∈ F, f i t) = ∑ i ∈ F, ∫ t in S, f i t := by
  induction F using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, integral_zero]
  | @insert k s hks ih =>
    have hk := hf k (Finset.mem_insert_self k s)
    have hs : ∀ i ∈ s, IntegrableOn (f i) S := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert hks]
    rw [integral_add hk (integrableOn_finset_sum' s f hs), ih hs]

private lemma interiorHJRows_mem_pairFormDomain {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartTraj) (s₀ S s : ℝ) (hβs : βmin ≤ y.β s) (k : Fin 16)
    {t : ℝ} (hβt : βmin ≤ y.β t) (hne : s - t ≠ 0) :
    R10.pairFormDomain (PF.coupled (y.β s) hβs).ha
      (interiorHJRows PF ρ χ F T y s₀ S s hβs k t).1 := by
  have hPhi : ∀ j ∈ unstableModes, (PF.five (y.β s) hβs).PhiAug j ∈ SemigroupReal.augDom (PF.coupled (y.β s) hβs).ha :=
    fun j _ => Submodule.mem_prod.mpr ⟨Submodule.sub_mem _ ((PF.five (y.β s) hβs).phi j).2 (Submodule.smul_mem _ _ (PF.five (y.β s) hβs).hFa_dom), Submodule.mem_top⟩
  fin_cases k <;> simp only [interiorHJRows, fin16]
  · exact projRowKernel_mem_pairFormDomain PF ρ y s₀ s hβs _ _ hne
  · exact projRowKernel_mem_pairFormDomain PF ρ y s₀ s hβs _ _ hne
  · exact projRowKernel_mem_pairFormDomain PF ρ y s₀ s hβs _ _ hne
  · exact projRowKernel_mem_pairFormDomain PF ρ y s₀ s hβs _ _ hne
  · exact projRowKernel_mem_pairFormDomain PF ρ y s₀ s hβs _ _ hne
  · exact projRowKernel_mem_pairFormDomain PF ρ y s₀ s hβs _ _ hne
  · exact projRowKernel_mem_pairFormDomain PF ρ y s₀ s hβs _ _ hne
  · exact projRowKernel_mem_pairFormDomain PF ρ y s₀ s hβs _ _ hne
  · exact projRowKernel_mem_pairFormDomain PF ρ y s₀ s hβs _ _ hne
  · exact rawRowKernel_mem_pairFormDomain PF ρ y s₀ s hβs _ _ hne
  · exact rawRowKernel_mem_pairFormDomain PF ρ y s₀ s hβs _ _ hne
  · rw [dite_eq_left hβt]
    exact (splitKernel_mem_pairFormDomain (PF.five (y.β s) hβs) hPhi hne _).smul _
  · exact rawRowKernel_mem_pairFormDomain PF ρ y s₀ s hβs _ _ hne
  · exact rawRowKernel_mem_pairFormDomain PF ρ y s₀ s hβs _ _ hne
  · exact rawRowKernel_mem_pairFormDomain PF ρ y s₀ s hβs _ _ hne
  · exact rawRowKernel_mem_pairFormDomain PF ρ y s₀ s hβs _ _ hne

/-! ### 3. Final Theorem `#35 fimiv7:interior` (`fimiv7_interior_of`) -/

set_option maxHeartbeats 2400000 in
/-- **Delivered Theorem `#35 fimiv7:interior` (paper line 26625).**
Assembles all 17 rows (Group A: 9 rows, Group B: 2 rows, Group C: 5 rows, Group D: pair-defect
row + `kDeriv` atom) into the complete interior forcing estimate for `frozenForcingF'` on `Icc s₀ S`. -/
theorem fimiv7_interior_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hThm : Dyn.VI.trajsourcev6_theorem_gen_statement PF ρ C)
    (hDiff : Dyn.VI.trajsourcev6_difference_gen_statement PF ρ C)
    (hpinned : filteredprepv6_pinned_statement' PF C)
    (hcols : filteredprepv6_columns_statement' PF C)
    (hraw : filteredprepv6_rawreserve_statement' PF ρ C χ)
    (hcompat : filteredprepv6_compatibility_statement' PF ρ C χ)
    (hnear_prep : filteredprepv6_nearby_statement' ν C)
    (hC1 : Need.mode_classical_C1 PF)
    (hEig : Need.frozenallv4_eig_loc PF)
    (hOp : Need.artificialv4_opnorm_kernel PF C)
    (hchi_hot : Need.centralspacev4_hot PF C)
    (hcr : Need.central_row_bounds PF)
    (hFaRows : Need.centralspacev4_Fa_rows PF C)
    (hFaDiff : Need.geomprepv4_Fa_diff ν C)
    (hP34 : Need.interior_parts34 PF C) :
    fimiv7_interior_statement'' PF ρ C χ := by
  intro hρ hpν hχ M₀ Ng Nδ Nn Ncut mcut Cstar S0 Ccap H' tp hCstar hS0 hCcap hH'
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  -- Invoke all 15 row theorems + `interior_HJ_decomposition` + `refA_facts_eventually`
  obtain ⟨N_A1, β_A1, hβA1_min, hA1⟩ :=
    interior_row_A1 PF C hThm hpinned hcols hraw hcompat hC1 hcr hFaRows hP34 hρ hpν hχ M₀ Ng Nδ Nn Cstar S0 Ccap H' tp hCstar hS0 hCcap hH'
  obtain ⟨N_A2a, β_A2a, _, hA2a⟩ :=
    interior_row_A2a PF C hThm hcols hraw hcr hFaRows hP34 hρ hpν hχ M₀ Ng Nδ Nn Cstar S0 Ccap H' tp hCstar hS0 hCcap hH'
  obtain ⟨N_A2b, β_A2b, _, hA2b⟩ :=
    interior_row_A2b PF C hThm hcols hraw hcr hFaRows hP34 hρ hpν hχ M₀ Ng Nδ Nn Cstar S0 Ccap H' tp hCstar hS0 hCcap hH'
  obtain ⟨N_A3, β_A3, _, hA3⟩ :=
    interior_row_A3 PF C hThm hcols hraw hcr hFaRows hP34 hρ hpν hχ M₀ Ng Nδ Nn Cstar S0 Ccap H' tp hCstar hS0 hCcap hH'
  obtain ⟨N_A4, β_A4, _, hA4⟩ :=
    interior_row_A4 PF C hThm hcols hraw hchi_hot hcr hFaRows hP34 hρ hpν hχ M₀ Ng Nδ Nn Cstar S0 Ccap H' tp hCstar hS0 hCcap hH'
  obtain ⟨N_A6, β_A6, _, hA6⟩ :=
    interior_row_A6 PF C hThm hcols hraw hcr hFaRows hP34 hρ hpν hχ M₀ Ng Nδ Nn Cstar S0 Ccap H' tp hCstar hS0 hCcap hH'
  obtain ⟨N_A7, β_A7, _, hA7⟩ :=
    interior_row_A7 PF C hThm hcols hraw hcr hFaRows hP34 hρ hpν hχ M₀ Ng Nδ Nn Cstar S0 Ccap H' tp hCstar hS0 hCcap hH'
  obtain ⟨N_A8, β_A8, _, hA8⟩ :=
    interior_row_A8 PF C hThm hpinned hcols hraw hcompat hnear_prep hC1 hEig hOp hcr hFaRows hFaDiff hP34 hρ hpν hχ M₀ Ng Nδ Nn Cstar S0 Ccap H' tp hCstar hS0 hCcap hH'
  obtain ⟨N_A9, β_A9, _, hA9⟩ :=
    interior_row_A9 PF C hThm hcols hraw hcr hFaRows hP34 hρ hpν hχ M₀ Ng Nδ Nn Ncut mcut Cstar S0 Ccap H' tp hCstar hS0 hCcap hH'
  obtain ⟨N_B, β_B, _, hB⟩ :=
    interior_rows_B PF C hThm hcols hraw hcr hFaRows hP34 hρ hpν hχ M₀ Ng Nδ Nn Cstar S0 Ccap H' tp hCstar hS0 hCcap hH'
  obtain ⟨N_C1, β_C1, _, hC1_row⟩ :=
    interior_row_C1 PF C hDiff hcols hraw hP34 hρ hpν hχ M₀ Ng Nδ Nn Cstar S0 Ccap H' tp hCstar hS0 hCcap hH'
  obtain ⟨N_C2, β_C2, _, hC2⟩ :=
    interior_row_C2 PF C hThm hcols hraw hOp hcr hFaRows hP34 hρ hpν hχ M₀ Ng Nδ Nn Cstar S0 Ccap H' tp hCstar hS0 hCcap hH'
  obtain ⟨N_C3, β_C3, _, hC3⟩ :=
    interior_row_C3 PF C hcols hraw hcr hP34 hρ hpν hχ M₀ Ng Nδ Nn Cstar S0 Ccap H' tp hCstar hS0 hCcap hH'
  obtain ⟨N_C45, β_C45, _, hC45⟩ :=
    interior_rows_C4_C5 PF C hThm hcols hraw hOp hcr hFaRows hFaDiff hP34 hρ hpν hχ M₀ Ng Nδ Nn Cstar S0 Ccap H' tp hCstar hS0 hCcap hH'
  obtain ⟨N_D, β_D, _, hD⟩ :=
    interior_row_D PF C hcols hC1 hρ hpν hχ M₀ Ng H' tp hH'
  obtain ⟨β_dec, _, hdec⟩ :=
    interior_HJ_decomposition PF C hThm hpinned hcols hraw hcompat hC1 hcr hP34 hρ hpν hχ M₀ Ng Nδ Nn Ncut mcut Cstar S0 Ccap H' tp hCstar hS0 hCcap hH'
  obtain ⟨β_F, _, hF⟩ := refA_facts_eventually
  -- Total `PosPoly` `Nθ = N_HJ + N_D` and threshold `βstar`
  let N_HJ : PosPoly :=
    ((((N_A1.add N_A2a).add (N_A2b.add N_A3)).add ((N_A4.add N_A6).add (N_A7.add N_A8))).add
      ((N_A9.add (N_B.add N_B)).add ((N_C1.add N_C2).add (N_C3.add (N_C45.add N_C45)))))
  let Nθ : PosPoly := N_HJ.add N_D
  set βstar : ℝ :=
    max (max (max (max β_A1 β_A2a) (max β_A2b β_A3)) (max (max β_A4 β_A6) (max β_A7 β_A8)))
      (max (max (max β_A9 β_B) (max β_C1 β_C2)) (max (max β_C3 β_C45) (max (max β_D β_dec) (max β_F 16))))
  have hβstar_min : βmin ≤ βstar :=
    hβA1_min.trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))))
  refine ⟨Nθ, βstar, hβstar_min, interiorTheta_tendsto_zero PF.hν1 PF.hν2 hρ hpν C.hKminus_pos hH' M₀ Nθ, ?_⟩
  intro F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβ₀ hβ_min hH1 hH2 hH3 hTube hcut s hs hβs
  have hβ_ge : ∀ t ∈ Icc s₀ S, βstar ≤ y.β t := fun t ht =>
    hβ₀.trans (chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 ht)
  set as := refA ν (y.β s); set Ps := refP ν (y.β s)
  set Δs := deltaScale M₀ ρ as (y.β s); set Js := y.factorJ ν ρ s₀ s
  set Ds := PF.coupled (y.β s) hβs; set Ss := PF.five (y.β s) hβs
  have hFs := hF (y.β s) ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hβ_ge s hs)))))) ν hν
  have has0 : 0 < as := by linarith only [hFs.1]
  have hPs8 : 10 ^ 8 ≤ Ps := hFs.2.2.2.1
  have hPs0 : 0 < Ps := by linarith only [hPs8]
  have hJs0 : 0 < Js := Real.exp_pos _
  -- Instantiate all 17 row results + decomposition at `s`
  have rA1 := hA1 F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀)))) hH1 hH2 hH3 hTube s hs hβs
  have rA2a := hA2a F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀)))) hH1 hH2 hH3 hTube s hs hβs
  have rA2b := hA2b F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀)))) hH1 hH2 hH3 hTube s hs hβs
  have rA3 := hA3 F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hβ₀)))) hH1 hH2 hH3 hTube s hs hβs
  have rA4 := hA4 F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀)))) hH1 hH2 hH3 hTube s hs hβs
  have rA6 := hA6 F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀)))) hH1 hH2 hH3 hTube s hs hβs
  have rA7 := hA7 F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀)))) hH1 hH2 hH3 hTube s hs hβs
  have rA8 := hA8 F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hβ₀)))) hH1 hH2 hH3 hTube s hs hβs
  have rA9 := hA9 F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ₀)))) hH1 hH2 hH3 hTube hcut s hs hβs
  have rB := hB F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ₀)))) hH1 hH2 hH3 hTube s hs hβs
  have rC1 := hC1_row F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ₀)))) hH1 hH2 hH3 hTube s hs hβs
  have rC2 := hC2 F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hβ₀)))) hH1 hH2 hH3 hTube s hs hβs
  have rC3 := hC3 F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ₀)))) hH1 hH2 hH3 hTube s hs hβs
  have rC45 := hC45 F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ₀)))) hH1 hH2 hH3 hTube s hs hβs
  have rD := hD F₀ T₀ F T τmax y s₀ S hctx ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ₀))))) hH1 hH3 hTube s hs hβs
  obtain ⟨hgHJ_m, ⟨M_HJ, hgHJ_bd⟩, hgHJ_eq⟩ :=
    hdec F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hβ₀))))) hH1 hH2 hH3 hTube hcut s hs hβs
  -- Bundle the 16 rows + their polynomial bounds
  let rows : Fin 16 → ℝ → AugSpace as := interiorHJRows PF ρ χ F T y s₀ S s hβs
  let Nrow : Fin 16 → PosPoly :=
    fin16 N_A1 N_A2a N_A2b N_A3 N_A4 N_A6 N_A7 N_A8 N_A9 N_B N_B N_C1 N_C2 N_C3 N_C45 N_C45
  have hrow_all : ∀ k : Fin 16,
      IntegrableOn (rows k) (Icc s₀ S) ∧
      IntegrableOn (fun t => Ss.augYNorm C.M (rows k t)) (Icc s₀ S) ∧
      IntegrableOn (fun t => ‖(rows k t).1‖) (Icc s₀ S) ∧
      (∫ t in Icc s₀ S, Ss.augYNorm C.M (rows k t)) ≤ (Nrow k).eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Δs ∧
      (∫ t in Icc s₀ S, ‖(rows k t).1‖) ≤ (Nrow k).eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Ps * Δs := by
    intro k; fin_cases k <;> simp only [rows, Nrow, interiorHJRows, fin16]
    · exact rA1
    · exact rA2a
    · exact rA2b
    · exact rA3
    · exact rA4
    · exact rA6
    · exact rA7
    · exact rA8
    · exact rA9
    · exact rB.1
    · exact rB.2
    · exact rC1
    · exact rC2
    · exact rC3
    · exact rC45.1
    · exact rC45.2
  -- Define `fInt`, `fHJ`, `fHJ_sum`, `fD`
  let gHJ : ℝ → AugSpace as := fun t =>
    if ht : βmin ≤ y.β t then
      let HJu := fun x => dividedH_u' PF ρ χ F T y (Icc s₀ S) s₀ t ht x +
        defectJstU PF ρ χ F T y (Icc s₀ S) s₀ s t hβs ht x
      let HJv := fun x => dividedH_v' PF ρ χ F T y (Icc s₀ S) s₀ t ht x +
        defectJstV PF ρ χ F T y (Icc s₀ S) s₀ s t hβs ht x
      ((R10.toLpOU as (fun x => (HJu x : ℂ)), R10.toLpOU as (fun x => (HJv x : ℂ))), 0)
    else 0
  let fHJ : ℝ → AugSpace as := fun t => Ss.splitKernel (s - t) (gHJ t)
  let fHJ_sum : ℝ → AugSpace as := fun t => ∑ k : Fin 16, rows k t
  let fD : ℝ → AugSpace as := fun t =>
    if ht : βmin ≤ y.β t then
      let Est := pairDefectE PF ρ χ F T y s₀ s t ht
      Ss.splitKernel (s - t) (-((Est : ℝ) : ℂ) • refColAt ν (y.β s) as, (Est : ℂ))
    else 0
  let fInt : ℝ → AugSpace as := fun t =>
    if ht : βmin ≤ y.β t then
      Ss.splitKernel (s - t) (frozenForcingF' PF ρ χ F T y (Icc s₀ S) s₀ s t hβs ht)
    else 0
  have hfHJ_smul : ∀ t ∈ Icc s₀ S, fHJ t = ((Js⁻¹ : ℝ) : ℂ) • fHJ_sum t := fun t ht => by
    have h1 := hgHJ_eq t ht
    have h2 : ((Js⁻¹ : ℝ) : ℂ) • (((Js : ℝ) : ℂ) • fHJ t) = fHJ t := by
      rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hJs0.ne', Complex.ofReal_one, one_smul]
    rw [← h2]; exact congrArg (((Js⁻¹ : ℝ) : ℂ) • ·) h1
  have hfInt_eq : ∀ t ∈ Icc s₀ S, fInt t = fHJ t + fD t := fun t ht => by
    have hβt := hβ_min t ht
    dsimp only [fInt, fHJ, gHJ, fD]
    rw [dite_eq_left hβt, dite_eq_left hβt, dite_eq_left hβt]
    have hsplit : frozenForcingF' PF ρ χ F T y (Icc s₀ S) s₀ s t hβs hβt =
        ((R10.toLpOU as (fun x => ((dividedH_u' PF ρ χ F T y (Icc s₀ S) s₀ t hβt x + defectJstU PF ρ χ F T y (Icc s₀ S) s₀ s t hβs hβt x : ℝ) : ℂ)),
          R10.toLpOU as (fun x => ((dividedH_v' PF ρ χ F T y (Icc s₀ S) s₀ t hβt x + defectJstV PF ρ χ F T y (Icc s₀ S) s₀ s t hβs hβt x : ℝ) : ℂ))), 0) +
        (-((pairDefectE PF ρ χ F T y s₀ s t hβt : ℝ) : ℂ) • refColAt ν (y.β s) as, (pairDefectE PF ρ χ F T y s₀ s t hβt : ℂ)) :=
      Prod.ext (by unfold frozenForcingF'; dsimp only; rw [sub_eq_add_neg, neg_smul]; rfl) (by unfold frozenForcingF'; simp)
    rw [hsplit, splitKernel_add]
  -- Integrability of `fHJ_sum`, `fHJ`, `fInt`
  have hfHJ_sum_int : IntegrableOn fHJ_sum (Icc s₀ S) :=
    integrableOn_finset_sum' Finset.univ rows fun k _ => (hrow_all k).1
  have hfHJ_int : IntegrableOn fHJ (Icc s₀ S) := by
    have hsm : IntegrableOn (fun t => ((Js⁻¹ : ℝ) : ℂ) • fHJ_sum t) (Icc s₀ S) :=
      Integrable.smul (((Js⁻¹ : ℝ)) : ℂ) hfHJ_sum_int
    exact hsm.congr_fun (fun t ht => (hfHJ_smul t ht).symm) measurableSet_Icc
  have hfD_int : IntegrableOn fD (Icc s₀ S) := rD.1
  have hfInt_int : IntegrableOn fInt (Icc s₀ S) :=
    (hfHJ_int.add hfD_int).congr_fun (fun t ht => (hfInt_eq t ht).symm) measurableSet_Icc
  -- `pairFormDomain` of `intHJ`, `intHJ_sum`, `intD`, and a.e. `rows k t` / `fHJ_sum t`
  set intHJ : AugSpace as := ∫ t in Icc s₀ S, fHJ t
  set intHJ_sum : AugSpace as := ∫ t in Icc s₀ S, fHJ_sum t
  set intD : AugSpace as := ∫ t in Icc s₀ S, fD t
  set intOut : AugSpace as := ∫ t in Icc s₀ S, fInt t
  have hintHJ_dom : R10.pairFormDomain Ds.ha intHJ.1 :=
    splitKernel_integral_mem_pairFormDomain Ss hctx.s₀_lt_s₁ hs hgHJ_m hgHJ_bd hfHJ_int
  have hintHJ_eq_smul : intHJ = ((Js⁻¹ : ℝ) : ℂ) • intHJ_sum := by
    dsimp only [intHJ, intHJ_sum]
    rw [setIntegral_congr_fun measurableSet_Icc hfHJ_smul, integral_smul]
  have hintHJ_sum_eq : intHJ_sum = ((Js : ℝ) : ℂ) • intHJ := by
    rw [hintHJ_eq_smul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hJs0.ne', Complex.ofReal_one, one_smul]
  have hintHJ_sum_dom : R10.pairFormDomain Ds.ha intHJ_sum.1 := by
    rw [hintHJ_sum_eq]; exact hintHJ_dom.smul _
  have hintOut_eq : intOut = intHJ + intD := by
    dsimp only [intOut, intHJ, intD]
    rw [setIntegral_congr_fun measurableSet_Icc hfInt_eq, integral_add hfHJ_int hfD_int]
  have hPhi_dom : ∀ j ∈ unstableModes, Ss.PhiAug j ∈ SemigroupReal.augDom Ds.ha := fun j _ =>
    Submodule.mem_prod.mpr ⟨Submodule.sub_mem _ (Ss.phi j).2 (Submodule.smul_mem _ _ Ss.hFa_dom), Submodule.mem_top⟩
  have hne_ae : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)), s - t ≠ 0 := by
    have hsing : volume ({s} : Set ℝ) = 0 := Real.volume_singleton
    have h1 : ∀ᵐ t ∂volume, t ∉ ({s} : Set ℝ) := by rw [ae_iff]; simp [hsing]
    filter_upwards [ae_restrict_of_ae h1] with t ht hst
    exact ht (by simp [sub_eq_zero.mp hst])
  have hrow_dom_ae : ∀ k : Fin 16, ∀ᵐ t ∂(volume.restrict (Icc s₀ S)), R10.pairFormDomain Ds.ha (rows k t).1 := fun k => by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hne_ae] with t ht hne
    exact interiorHJRows_mem_pairFormDomain PF ρ χ F T y s₀ S s hβs k (hβ_min t ht) hne
  have hfHJ_sum_dom_ae : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)),
      R10.pairFormDomain Ds.ha (fHJ_sum t).1 ∧ Ss.augYNorm C.M (fHJ_sum t) ≤ ∑ k : Fin 16, Ss.augYNorm C.M (rows k t) := by
    have hall : ∀ᵐ t ∂(volume.restrict (Icc s₀ S)), ∀ k : Fin 16, R10.pairFormDomain Ds.ha (rows k t).1 :=
      ae_all_iff.mpr hrow_dom_ae
    filter_upwards [hall] with t ht
    exact augYNorm_finset_sum_le Ss C.M Finset.univ (fun k => rows k t) fun k _ => ht k
  -- Bound `Ss.augYNorm C.M intHJ_sum` and `‖intHJ_sum.1‖` by `N_HJ.eval as * thetaCore * tp.frakC as * Δs` (and `× Ps`)
  have hNHJ_eq : (∑ k : Fin 16, (Nrow k).eval as) = N_HJ.eval as := by
    rw [sum_fin16]
    simp only [Nrow, N_HJ, fin16, PosPoly.eval_add]
    ring
  have hY_sum_int : IntegrableOn (fun t => Ss.augYNorm C.M (fHJ_sum t)) (Icc s₀ S) := by
    have hsum_int : IntegrableOn (fun t => ∑ k : Fin 16, Ss.augYNorm C.M (rows k t)) (Icc s₀ S) :=
      integrableOn_finset_sum' Finset.univ (fun k t => Ss.augYNorm C.M (rows k t)) fun k _ => (hrow_all k).2.1
    have hY_m := aestronglyMeasurable_augYNorm_of_aestronglyMeasurable Ss C
      (by linarith only [hPs8]) (by linarith only [hPs8, innerC0_bounds.2]) hfHJ_sum_int.aestronglyMeasurable
      (hfHJ_sum_dom_ae.mono fun _ h => h.1)
    refine hsum_int.mono' hY_m ?_
    filter_upwards [hfHJ_sum_dom_ae] with t ht
    rw [Real.norm_of_nonneg (augYNorm_nonneg_of Ss C.M _)]
    exact ht.2
  have hintHJ_sum_Y : Ss.augYNorm C.M intHJ_sum ≤ N_HJ.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Δs := by
    have h1 := augYNorm_integral_le Ss C (by linarith only [hPs8]) (by linarith only [hPs8, innerC0_bounds.2])
      hfHJ_sum_int (hfHJ_sum_dom_ae.mono fun _ h => h.1) hintHJ_sum_dom hY_sum_int
    have h2 : (∫ t in Icc s₀ S, Ss.augYNorm C.M (fHJ_sum t)) ≤
        ∑ k : Fin 16, ∫ t in Icc s₀ S, Ss.augYNorm C.M (rows k t) := by
      have hA := integral_mono_ae hY_sum_int
        (integrableOn_finset_sum' Finset.univ (fun k t => Ss.augYNorm C.M (rows k t)) fun k _ => (hrow_all k).2.1)
        (hfHJ_sum_dom_ae.mono fun _ h => h.2)
      rw [setIntegral_finset_sum' Finset.univ (fun k t => Ss.augYNorm C.M (rows k t)) fun k _ => (hrow_all k).2.1] at hA; exact hA
    have h3 : (∑ k : Fin 16, ∫ t in Icc s₀ S, Ss.augYNorm C.M (rows k t)) ≤
        (∑ k : Fin 16, (Nrow k).eval as) * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Δs := by
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_le_sum fun k _ => (hrow_all k).2.2.2.1
    rw [hNHJ_eq] at h3; exact h1.trans (h2.trans h3)
  have hintHJ_sum_X : ‖intHJ_sum.1‖ ≤ N_HJ.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Ps * Δs := by
    have hfst : intHJ_sum.1 = ∫ t in Icc s₀ S, (fHJ_sum t).1 :=
      (((ContinuousLinearMap.fst ℂ (H2Space as) ℂ).restrictScalars ℝ).integral_comp_comm hfHJ_sum_int).symm
    have h1 : ‖intHJ_sum.1‖ ≤ ∫ t in Icc s₀ S, ‖(fHJ_sum t).1‖ := by
      rw [hfst]; exact norm_integral_le_integral_norm _
    have hX_int : IntegrableOn (fun t => ‖(fHJ_sum t).1‖) (Icc s₀ S) :=
      (((ContinuousLinearMap.fst ℂ (H2Space as) ℂ).restrictScalars ℝ).integrable_comp hfHJ_sum_int).norm
    have htri : ∀ t, ‖(fHJ_sum t).1‖ ≤ ∑ k : Fin 16, ‖(rows k t).1‖ := fun t => by
      have heq : (fHJ_sum t).1 = ∑ k : Fin 16, (rows k t).1 := by
        dsimp only [fHJ_sum]; rw [Prod.fst_sum]
      rw [heq]; exact norm_sum_le _ _
    have h2 : (∫ t in Icc s₀ S, ‖(fHJ_sum t).1‖) ≤ ∑ k : Fin 16, ∫ t in Icc s₀ S, ‖(rows k t).1‖ := by
      have hA := integral_mono_ae hX_int
        (integrableOn_finset_sum' Finset.univ (fun k t => ‖(rows k t).1‖) fun k _ => (hrow_all k).2.2.1)
        (Eventually.of_forall htri)
      rw [setIntegral_finset_sum' Finset.univ (fun k t => ‖(rows k t).1‖) fun k _ => (hrow_all k).2.2.1] at hA; exact hA
    have h3 : (∑ k : Fin 16, ∫ t in Icc s₀ S, ‖(rows k t).1‖) ≤
        (∑ k : Fin 16, (Nrow k).eval as) * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Ps * Δs := by
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_le_sum fun k _ => (hrow_all k).2.2.2.2
    rw [hNHJ_eq] at h3; exact h1.trans (h2.trans h3)
  -- Final assembly of `intOut = intHJ + intD` for both `augYNormWithDeriv` and `X²`!
  have hNθ_eq : Nθ.eval as = N_HJ.eval as + N_D.eval as := PosPoly.eval_add N_HJ N_D as
  set atomK' : ℂ := ((pairDefectE PF ρ χ F T y s₀ s s hβs : ℝ) : ℂ)
  set kDerivD : ℂ := (Ps : ℂ) * Ss.ellCLM intD.1 + atomK'
  have hrD_Y : Js * Ss.augYNormWithDeriv C.M intD kDerivD ≤ N_D.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Δs := rD.2.2.1
  have hrD_X : Js * ‖intD.1‖ ≤ N_D.eval as * thetaCore ν ρ M₀ H' (y.state s) * tp.frakC as * Ps * Δs := rD.2.2.2
  have hθ_rew : interiorTheta ν ρ M₀ Nθ H' (y.state s) = (N_HJ.eval as + N_D.eval as) * thetaCore ν ρ M₀ H' (y.state s) := by
    rw [interiorTheta_eq_mul_thetaCore, state_a_eq, hNθ_eq]
  refine ⟨hfInt_int, ?_, ?_⟩
  · -- (1) `Js * Ss.augYNormWithDeriv C.M intOut kDeriv ≤ interiorTheta * tp.frakC as * Δs`
    have hkDeriv_eq : (Ps : ℂ) * Ss.ellCLM intOut.1 + atomK' = (Ps : ℂ) * Ss.ellCLM intHJ.1 + kDerivD := by
      rw [hintOut_eq, Prod.fst_add, map_add, mul_add]; dsimp only [kDerivD]; ring
    have hadd : Ss.augYNormWithDeriv C.M intOut ((Ps : ℂ) * Ss.ellCLM intOut.1 + atomK') ≤
        Ss.augYNorm C.M intHJ + Ss.augYNormWithDeriv C.M intD kDerivD := by
      rw [hkDeriv_eq, hintOut_eq]
      exact augYNormWithDeriv_add_le Ss C.M hintHJ_dom rD.2.1
    have hHJ_sc : Js * Ss.augYNorm C.M intHJ ≤ Ss.augYNorm C.M intHJ_sum := by
      have h1 := augYNormWithDeriv_mul_le_smul Ss C.M hJs0 ((Ps : ℂ) * Ss.ellCLM intHJ.1) hintHJ_dom
      have h2 : ((Js : ℝ) : ℂ) * ((Ps : ℂ) * Ss.ellCLM intHJ.1) = (Ps : ℂ) * Ss.ellCLM intHJ_sum.1 := by
        rw [hintHJ_sum_eq, Prod.smul_fst, map_smul, smul_eq_mul]; ring
      rw [← hintHJ_sum_eq, h2] at h1
      exact h1
    have hY_comb : Js * Ss.augYNormWithDeriv C.M intOut ((Ps : ℂ) * Ss.ellCLM intOut.1 + atomK') ≤
        Js * Ss.augYNorm C.M intHJ + Js * Ss.augYNormWithDeriv C.M intD kDerivD := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left hadd hJs0.le
    change Js * Ss.augYNormWithDeriv C.M intOut ((Ps : ℂ) * Ss.ellCLM intOut.1 + atomK') ≤
      interiorTheta ν ρ M₀ Nθ H' (y.state s) * tp.frakC as * Δs
    exact (hY_comb.trans (add_le_add (hHJ_sc.trans hintHJ_sum_Y) hrD_Y)).trans_eq (by rw [hθ_rew]; ring)
  · -- (2) `Js * ‖intOut.1‖ ≤ interiorTheta * tp.frakC as * Ps * Δs`
    have h1 : Js * ‖intOut.1‖ ≤ Js * ‖intHJ.1‖ + Js * ‖intD.1‖ := by
      rw [hintOut_eq, Prod.fst_add, ← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le intHJ.1 intD.1) hJs0.le
    have hHJ_X : Js * ‖intHJ.1‖ = ‖intHJ_sum.1‖ := by
      rw [hintHJ_sum_eq, Prod.smul_fst, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hJs0]
    change Js * ‖intOut.1‖ ≤ interiorTheta ν ρ M₀ Nθ H' (y.state s) * tp.frakC as * Ps * Δs
    exact (h1.trans (add_le_add (hHJ_X.le.trans hintHJ_sum_X) hrD_X)).trans_eq (by rw [hθ_rew]; ring)

end ThermoBlowup.Dyn.VIIA
