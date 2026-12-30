/-
Copyright (c) 2026. All rights reserved.

# Track I, Part 2: Compactness, Assertion 4 of Lemma `innercountv4:analytic`, and the Resolvent of `𝓛_L`

This file proves:
* `kerOp_compact_of_continuous_complex`: complex continuous Hilbert–Schmidt kernels define compact
  operators on `L²(ℝ)`.
* `L2R2` (`L²(ℝ²)`) and `kerOpLp : L2R2 →L[ℂ] (L2R →L[ℂ] L2R)`: the Hilbert–Schmidt integral
  operator map, with `‖kerOpLp K‖ ≤ ‖K‖`, `BasisTrace.IsHS b (kerOpLp K)`, and
  `BasisTrace.hsNorm b (kerOpLp K) ≤ ‖K‖` for every Hilbert basis `b` of `L²(ℝ)`.
* Compactness of `wMult * GRes Ω`, `wMult * RRes z`, and the Birman–Schwinger operator
  `S_raw_Omega Ω L = w [I + (L - 1) Ω G_Ω] R_Ω w` (`S_raw k L = S_raw_Omega (k^2) L`) for all
  `Ω ∈ Complex.slitPlane` and `L > 0`.
* Joint continuity of `(Ω, L) ↦ S_raw_Omega Ω L` on `slitPlane × (0, ∞)` and holomorphy in `Ω`
  for fixed `L > 0`.
* **Assertion 4 of Lemma `innercountv4:analytic`** (`isInnerEigenvalue_iff_not_isUnit_S_raw`): for
  all `L > 0` and `Re k > 0`, `k²` is an eigenvalue of `𝓛_L` iff `I - S(k, L)` is not invertible
  (more generally, for all `Ω ∈ Complex.slitPlane`, `Ω` is an eigenvalue of `𝓛_L` iff
  `I - S_raw_Omega Ω L` is not invertible).
* Exact inhomogeneous resolvent `innerRes L Ω = innerResD L Ω + innerResA L Ω ∘L (1 - S_Ω)⁻¹ ∘L innerResB L Ω`
  for `𝓛_L` on the open set `slitPlane ∩ nonEig (innerLin L)`, together with `IsResolventOn` and
  holomorphy.
-/
import ThermoBlowup.InnerCountA1

open Complex MeasureTheory Filter Topology Set Metric
open scoped Real ENNReal InnerProductSpace ComplexConjugate

namespace ThermoBlowup.InnerCount

/-- The Hilbert–Schmidt kernel space `L²(ℝ²) = Lp ℂ 2 (volume × volume)`. -/
noncomputable abbrev L2R2 := Lp ℂ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ))

/-! ### Complex Hilbert–Schmidt integral operators `kerOpLp` -/

/-- A continuous complex Hilbert–Schmidt kernel on `ℝ²` defines a compact operator on `L²(ℝ)`. -/
theorem kerOp_compact_of_continuous_complex {k : ℝ × ℝ → ℂ} (hk : Continuous k)
    (hk2 : MemLp k 2 (volume.prod volume)) :
    IsCompactOperator (kerOp (μ := volume) k hk.measurable (lintegral_sq_lt_top_of_memLp hk2)) := by
  let kr : ℝ × ℝ → ℝ := fun p => (k p).re
  let ki : ℝ × ℝ → ℝ := fun p => (k p).im
  have hkr_c : Continuous kr := Complex.continuous_re.comp hk
  have hki_c : Continuous ki := Complex.continuous_im.comp hk
  have hkr_m : Measurable (fun p : ℝ × ℝ => (kr p : ℂ)) :=
    (Complex.continuous_ofReal.comp hkr_c).measurable
  have hki_m : Measurable (fun p : ℝ × ℝ => (ki p : ℂ)) :=
    (Complex.continuous_ofReal.comp hki_c).measurable
  have hkr2 : MemLp (fun p : ℝ × ℝ => (kr p : ℂ)) 2 (volume.prod volume) := by
    refine hk2.norm.mono' hkr_m.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Complex.abs_re_le_norm (k p)
  have hki2 : MemLp (fun p : ℝ × ℝ => (ki p : ℂ)) 2 (volume.prod volume) := by
    refine hk2.norm.mono' hki_m.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Complex.abs_im_le_norm (k p)
  have hcr := kerOp_compact_of_continuous hkr_c hkr2
  have hci := kerOp_compact_of_continuous hki_c hki2
  have hEq : kerOp (μ := volume) k hk.measurable (lintegral_sq_lt_top_of_memLp hk2) =
      kerOp (μ := volume) (fun p => (kr p : ℂ)) hkr_m (lintegral_sq_lt_top_of_memLp hkr2) +
        Complex.I • kerOp (μ := volume) (fun p => (ki p : ℂ)) hki_m
          (lintegral_sq_lt_top_of_memLp hki2) := by
    ext1 g
    apply Lp.ext
    filter_upwards [kerOp_apply_ae (μ := volume) k hk.measurable _ g,
      Lp.coeFn_add (kerOp (μ := volume) (fun p => (kr p : ℂ)) hkr_m _ g)
        (Complex.I • kerOp (μ := volume) (fun p => (ki p : ℂ)) hki_m _ g),
      Lp.coeFn_smul Complex.I (kerOp (μ := volume) (fun p => (ki p : ℂ)) hki_m _ g),
      kerOp_apply_ae (μ := volume) (fun p => (kr p : ℂ)) hkr_m _ g,
      kerOp_apply_ae (μ := volume) (fun p => (ki p : ℂ)) hki_m _ g,
      kernel_integrable_ae (μ := volume) hkr_m (lintegral_sq_lt_top_of_memLp hkr2) (Lp.memLp g),
      kernel_integrable_ae (μ := volume) hki_m (lintegral_sq_lt_top_of_memLp hki2) (Lp.memLp g)]
      with x h1 h2 h3 h4 h5 hir hii
    change (kerOp (μ := volume) k hk.measurable _ g : ℝ → ℂ) x =
      ((kerOp (μ := volume) (fun p => (kr p : ℂ)) hkr_m _ g +
        Complex.I • kerOp (μ := volume) (fun p => (ki p : ℂ)) hki_m _ g : L2R) : ℝ → ℂ) x
    rw [h1, h2, Pi.add_apply, h3, Pi.smul_apply, smul_eq_mul, h4, h5, ← integral_const_mul,
      ← integral_add hir (hii.const_mul Complex.I)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    have hsplit : k (x, y) = (kr (x, y) : ℂ) + Complex.I * (ki (x, y) : ℂ) := by
      simpa [kr, ki, mul_comm] using (Complex.re_add_im (k (x, y))).symm
    rw [hsplit]; ring
  rw [hEq]
  exact hcr.add (hci.smul Complex.I)

/-- A measurable representative of an element `K ∈ L²(ℝ²)`. -/
noncomputable def kerRep (K : L2R2) : ℝ × ℝ → ℂ :=
  (Lp.aestronglyMeasurable K).aemeasurable.mk (K : ℝ × ℝ → ℂ)

lemma kerRep_measurable (K : L2R2) : Measurable (kerRep K) :=
  (Lp.aestronglyMeasurable K).aemeasurable.measurable_mk

lemma kerRep_ae_eq (K : L2R2) :
    (K : ℝ × ℝ → ℂ) =ᵐ[volume.prod volume] kerRep K :=
  (Lp.aestronglyMeasurable K).aemeasurable.ae_eq_mk

lemma kerRep_memLp (K : L2R2) :
    MemLp (kerRep K) 2 (volume.prod volume) :=
  (Lp.memLp K).ae_eq (kerRep_ae_eq K)

lemma kerRep_lintegral_eq_norm (K : L2R2) :
    ((∫⁻ p, ‖kerRep K p‖ₑ ^ (2 : ℝ) ∂(volume.prod volume)) ^ (1 / (2 : ℝ))).toReal = ‖K‖ := by
  have h1 : eLpNorm (kerRep K) 2 (volume.prod volume) = eLpNorm (K : ℝ × ℝ → ℂ) 2 (volume.prod volume) :=
    eLpNorm_congr_ae (kerRep_ae_eq K).symm
  rw [Lp.norm_def, ← h1, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (kerRep_measurable K).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]

lemma kerOp_ae_congr {k₁ k₂ : ℝ × ℝ → ℂ} (hk₁ : Measurable k₁)
    (hk₁2 : ∫⁻ p, ‖k₁ p‖ₑ ^ (2 : ℝ) ∂(volume.prod volume) < ∞)
    (hk₂ : Measurable k₂)
    (hk₂2 : ∫⁻ p, ‖k₂ p‖ₑ ^ (2 : ℝ) ∂(volume.prod volume) < ∞)
    (hae : k₁ =ᵐ[volume.prod volume] k₂) :
    kerOp (μ := volume) k₁ hk₁ hk₁2 = kerOp (μ := volume) k₂ hk₂ hk₂2 := by
  ext1 g
  apply Lp.ext
  have hrow : ∀ᵐ x ∂volume, ∀ᵐ y ∂volume, k₁ (x, y) = k₂ (x, y) :=
    Measure.ae_ae_of_ae_prod hae
  filter_upwards [kerOp_apply_ae (μ := volume) k₁ hk₁ hk₁2 g,
    kerOp_apply_ae (μ := volume) k₂ hk₂ hk₂2 g, hrow] with x h1 h2 hx
  rw [h1, h2]
  refine integral_congr_ae ?_
  filter_upwards [hx] with y hy
  rw [hy]

/-- **The Hilbert–Schmidt integral operator map** `L²(ℝ²) →L[ℂ] (L²(ℝ) →L[ℂ] L²(ℝ))`. -/
noncomputable def kerOpLp : L2R2 →L[ℂ] (L2R →L[ℂ] L2R) :=
  LinearMap.mkContinuous
    { toFun := fun K =>
        kerOp (μ := volume) (kerRep K) (kerRep_measurable K)
          (lintegral_sq_lt_top_of_memLp (kerRep_memLp K))
      map_add' := fun K₁ K₂ => by
        have hadd := kerOp_add (μ := volume) (kerRep_measurable K₁)
          (lintegral_sq_lt_top_of_memLp (kerRep_memLp K₁)) (kerRep_measurable K₂)
          (lintegral_sq_lt_top_of_memLp (kerRep_memLp K₂))
          ((kerRep_measurable K₁).add (kerRep_measurable K₂))
          (lintegral_sq_lt_top_of_memLp ((kerRep_memLp K₁).add (kerRep_memLp K₂)))
        rw [← hadd]
        refine kerOp_ae_congr _ _ _ _ ?_
        filter_upwards [(kerRep_ae_eq (K₁ + K₂)).symm, Lp.coeFn_add K₁ K₂,
          kerRep_ae_eq K₁, kerRep_ae_eq K₂] with p h0 h1 h2 h3
        rw [h0, h1, Pi.add_apply, h2, h3, Pi.add_apply]
      map_smul' := fun c K => by
        rw [RingHom.id_apply]
        ext1 g
        apply Lp.ext
        have hae : kerRep (c • K) =ᵐ[volume.prod volume] fun p => c * kerRep K p := by
          filter_upwards [(kerRep_ae_eq (c • K)).symm, Lp.coeFn_smul c K, kerRep_ae_eq K]
            with p h0 h1 h2
          rw [h0, h1, Pi.smul_apply, smul_eq_mul, h2]
        have hrow := Measure.ae_ae_of_ae_prod hae
        filter_upwards [kerOp_apply_ae (μ := volume) (kerRep (c • K)) _ _ g,
          Lp.coeFn_smul c (kerOp (μ := volume) (kerRep K) _ _ g),
          kerOp_apply_ae (μ := volume) (kerRep K) _ _ g, hrow] with x h1 h2 h3 hx
        change (kerOp (μ := volume) (kerRep (c • K)) _ _ g : ℝ → ℂ) x =
          ((c • kerOp (μ := volume) (kerRep K) _ _ g : L2R) : ℝ → ℂ) x
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [hx] with y hy
        rw [hy, mul_assoc] }
    1
    (fun K => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      calc ‖kerOp (μ := volume) (kerRep K) (kerRep_measurable K)
            (lintegral_sq_lt_top_of_memLp (kerRep_memLp K))‖ ≤
          ((∫⁻ p, ‖kerRep K p‖ₑ ^ (2 : ℝ) ∂(volume.prod volume)) ^ (1 / (2 : ℝ))).toReal :=
            norm_kerOp_le _ _ _
        _ = ‖K‖ := kerRep_lintegral_eq_norm K)

lemma norm_kerOpLp_le (K : L2R2) : ‖kerOpLp K‖ ≤ ‖K‖ := by
  have h : ‖kerOpLp‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  calc ‖kerOpLp K‖ ≤ ‖kerOpLp‖ * ‖K‖ := kerOpLp.le_opNorm K
    _ ≤ 1 * ‖K‖ := mul_le_mul_of_nonneg_right h (norm_nonneg K)
    _ = ‖K‖ := one_mul _

lemma kerOpLp_toLp {k : ℝ × ℝ → ℂ} (hk : Measurable k) (hk2 : MemLp k 2 (volume.prod volume)) :
    kerOpLp (hk2.toLp k) = kerOp (μ := volume) k hk (lintegral_sq_lt_top_of_memLp hk2) := by
  change kerOp (μ := volume) (kerRep (hk2.toLp k)) (kerRep_measurable (hk2.toLp k))
      (lintegral_sq_lt_top_of_memLp (kerRep_memLp (hk2.toLp k))) =
    kerOp (μ := volume) k hk (lintegral_sq_lt_top_of_memLp hk2)
  refine kerOp_ae_congr _ _ _ _ ?_
  exact (kerRep_ae_eq (hk2.toLp k)).symm.trans hk2.coeFn_toLp

/-- Every integral operator `kerOpLp K` (`K ∈ L²(ℝ²)`) is Hilbert–Schmidt with respect to any
Hilbert basis `b` of `L²(ℝ)`, with `hsNorm b (kerOpLp K) ≤ ‖K‖`. -/
theorem kerOpLp_isHS_and_hsNorm_le {ι : Type*} (b : HilbertBasis ι ℂ L2R) (K : L2R2) :
    BasisTrace.IsHS b (kerOpLp K) ∧ BasisTrace.hsNorm b (kerOpLp K) ≤ ‖K‖ := by
  set k := kerRep K with hkdef
  have hkm : Measurable k := kerRep_measurable K
  have hk2 : MemLp k 2 (volume.prod volume) := kerRep_memLp K
  have hkint : ∫⁻ p, ‖k p‖ₑ ^ (2 : ℝ) ∂(volume.prod volume) < ∞ :=
    lintegral_sq_lt_top_of_memLp hk2
  have hrow_fin : ∀ᵐ x ∂volume, ∫⁻ y, ‖k (x, y)‖ₑ ^ (2 : ℝ) < ∞ := by
    have hm : Measurable fun x => ∫⁻ y, ‖k (x, y)‖ₑ ^ (2 : ℝ) :=
      (hkm.eNorm.pow_const _).lintegral_prod_right'
    have hlt : ∫⁻ x, ∫⁻ y, ‖k (x, y)‖ₑ ^ (2 : ℝ) ≠ ∞ := by
      rw [← lintegral_prod _ (hkm.eNorm.pow_const _).aemeasurable]
      exact hkint.ne
    exact ae_lt_top hm hlt
  have hsum_le : ∀ s : Finset ι, ∑ i ∈ s, ‖kerOpLp K (b i)‖ ^ 2 ≤ ‖K‖ ^ 2 := by
    intro s
    have hterm : ∀ i : ι, ENNReal.ofReal (‖kerOpLp K (b i)‖ ^ 2) =
        ∫⁻ x, ‖(kerOpLp K (b i) : ℝ → ℂ) x‖ₑ ^ (2 : ℝ) := by
      intro i
      rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable _)]
      simp only [ENNReal.toReal_ofNat]
      have hfin : ∫⁻ x, ‖(kerOpLp K (b i) : ℝ → ℂ) x‖ₑ ^ (2 : ℝ) < ∞ :=
        lintegral_sq_lt_top_of_memLp (Lp.memLp _)
      rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin.ne)]
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    have hKsq : ENNReal.ofReal (‖K‖ ^ 2) =
        ∫⁻ p, ‖k p‖ₑ ^ (2 : ℝ) ∂(volume.prod volume) := by
      rw [← kerRep_lintegral_eq_norm K, ← hkdef, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hkint.ne)]
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    have hae_s : ∀ᵐ x ∂volume, ∀ i ∈ s,
        (kerOpLp K (b i) : ℝ → ℂ) x = ∫ y, k (x, y) * (b i : ℝ → ℂ) y :=
      (ae_ball_iff s.countable_toSet).mpr fun i _ =>
        kerOp_apply_ae (μ := volume) k hkm hkint (b i)
    have hpt_ae : ∀ᵐ x ∂volume,
        ∑ i ∈ s, ‖(kerOpLp K (b i) : ℝ → ℂ) x‖ₑ ^ (2 : ℝ) ≤ ∫⁻ y, ‖k (x, y)‖ₑ ^ (2 : ℝ) := by
      filter_upwards [hrow_fin, hae_s] with x hxfin hxs
      have hkx_m : Measurable (fun y => conj (k (x, y))) :=
        Complex.conjCLE.continuous.measurable.comp (hkm.comp measurable_prodMk_left)
      have hkx_lp : MemLp (fun y => conj (k (x, y))) 2 volume := by
        show eLpNorm _ 2 volume < ∞
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          hkx_m.aestronglyMeasurable]
        simp only [ENNReal.toReal_ofNat]
        refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
        have heq : (∫⁻ y, ‖conj (k (x, y))‖ₑ ^ (2 : ℝ)) = ∫⁻ y, ‖k (x, y)‖ₑ ^ (2 : ℝ) := by
          refine lintegral_congr fun y => ?_
          rw [← ofReal_norm, ← ofReal_norm, Complex.norm_conj]
        rw [heq]; exact hxfin.ne
      set rx : L2R := hkx_lp.toLp (fun y => conj (k (x, y)))
      have hrx_norm : ENNReal.ofReal (‖rx‖ ^ 2) = ∫⁻ y, ‖k (x, y)‖ₑ ^ (2 : ℝ) := by
        rw [Lp.norm_toLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          hkx_m.aestronglyMeasurable]
        simp only [ENNReal.toReal_ofNat]
        have heq : (∫⁻ y, ‖conj (k (x, y))‖ₑ ^ (2 : ℝ)) = ∫⁻ y, ‖k (x, y)‖ₑ ^ (2 : ℝ) := by
          refine lintegral_congr fun y => ?_
          rw [← ofReal_norm, ← ofReal_norm, Complex.norm_conj]
        rw [heq, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hxfin.ne)]
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
      have hinner : ∀ i ∈ s, (kerOpLp K (b i) : ℝ → ℂ) x = ⟪rx, b i⟫_ℂ := by
        intro i hi
        rw [hxs i hi, MeasureTheory.L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hkx_lp.coeFn_toLp] with y hy
        rw [hy, RCLike.inner_apply, Complex.conj_conj, mul_comm]
      have hbessel : ∑ i ∈ s, ‖⟪b i, rx⟫_ℂ‖ ^ 2 ≤ ‖rx‖ ^ 2 :=
        b.orthonormal.sum_inner_products_le rx
      have hsum_eq : ∑ i ∈ s, ‖(kerOpLp K (b i) : ℝ → ℂ) x‖ₑ ^ (2 : ℝ) =
          ENNReal.ofReal (∑ i ∈ s, ‖⟪b i, rx⟫_ℂ‖ ^ 2) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hinner i hi, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, norm_inner_symm]
      rw [hsum_eq, ← hrx_norm]
      exact ENNReal.ofReal_le_ofReal hbessel
    have hle_enn : ENNReal.ofReal (∑ i ∈ s, ‖kerOpLp K (b i)‖ ^ 2) ≤ ENNReal.ofReal (‖K‖ ^ 2) := by
      calc ENNReal.ofReal (∑ i ∈ s, ‖kerOpLp K (b i)‖ ^ 2) =
            ∑ i ∈ s, ENNReal.ofReal (‖kerOpLp K (b i)‖ ^ 2) :=
              ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _
        _ = ∑ i ∈ s, ∫⁻ x, ‖(kerOpLp K (b i) : ℝ → ℂ) x‖ₑ ^ (2 : ℝ) := by
              refine Finset.sum_congr rfl fun i _ => hterm i
        _ = ∫⁻ x, ∑ i ∈ s, ‖(kerOpLp K (b i) : ℝ → ℂ) x‖ₑ ^ (2 : ℝ) := by
              classical
              clear hae_s hpt_ae
              induction s using Finset.induction_on with
              | empty => simp
              | insert a t hat ih =>
                simp only [Finset.sum_insert hat]
                rw [ih, ← lintegral_add_left'
                  (((Lp.aestronglyMeasurable (kerOpLp K (b a))).aemeasurable.eNorm).pow_const _)]
        _ ≤ ∫⁻ x, ∫⁻ y, ‖k (x, y)‖ₑ ^ (2 : ℝ) := lintegral_mono_ae hpt_ae
        _ = ∫⁻ p, ‖k p‖ₑ ^ (2 : ℝ) ∂(volume.prod volume) := by
              rw [lintegral_prod _ (hkm.eNorm.pow_const _).aemeasurable]
        _ = ENNReal.ofReal (‖K‖ ^ 2) := hKsq.symm
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hle_enn
  have hsum : Summable fun i => ‖kerOpLp K (b i)‖ ^ 2 :=
    summable_of_sum_le (fun i => sq_nonneg _) hsum_le
  refine ⟨hsum, ?_⟩
  unfold BasisTrace.hsNorm
  calc Real.sqrt (∑' i, ‖kerOpLp K (b i)‖ ^ 2) ≤ Real.sqrt (‖K‖ ^ 2) :=
        Real.sqrt_le_sqrt (hsum.tsum_le_of_sum_le hsum_le)
    _ = ‖K‖ := Real.sqrt_sq (norm_nonneg K)

/-! ### Compactness of `w G_Ω`, `w R_z`, and the Birman–Schwinger operator `S(k, L)` -/

lemma w_freeGKer_memLp {k : ℂ} (hk : 0 < k.re) :
    MemLp (fun p : ℝ × ℝ => (uVec p.1 : ℂ) * freeGKer k p.1 p.2) 2 (volume.prod volume) := by
  have hcont : Continuous (fun p : ℝ × ℝ => (uVec p.1 : ℂ) * freeGKer k p.1 p.2) :=
    (Complex.continuous_ofReal.comp (continuous_uVec.comp continuous_fst)).mul (continuous_freeGKer k)
  show eLpNorm _ 2 (volume.prod volume) < ∞
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hcont.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
  have hlin : ∫⁻ p : ℝ × ℝ, ‖(uVec p.1 : ℂ) * freeGKer k p.1 p.2‖ₑ ^ (2 : ℝ) ∂(volume.prod volume) < ∞ := by
    rw [lintegral_prod _ (hcont.measurable.eNorm.pow_const _).aemeasurable]
    have hinner : ∀ x : ℝ,
        ∫⁻ y : ℝ, ‖(uVec x : ℂ) * freeGKer k x y‖ₑ ^ (2 : ℝ) =
          ENNReal.ofReal (thV x * ((2 * ‖k‖)⁻¹ ^ 2 * (1 / k.re))) := by
      intro x
      have hVx : 0 ≤ thV x := (thV_pos x).le
      have e : ∀ y : ℝ, ‖(uVec x : ℂ) * freeGKer k x y‖ₑ ^ (2 : ℝ) =
          ENNReal.ofReal (thV x * (2 * ‖k‖)⁻¹ ^ 2) *
            ENNReal.ofReal (Real.exp (-(2 * k.re) * |x - y|)) := fun y => by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_freeGKer,
          mul_pow, sq_abs, mul_pow, ← Real.exp_nat_mul]
        have hu : uVec x ^ 2 = thV x := by
          unfold uVec; rw [sq]; exact sqrt_thV_mul_self x
        rw [hu, ← mul_assoc, ENNReal.ofReal_mul (by positivity)]
        congr 3; push_cast; ring
      simp_rw [e]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_exp_neg_abs_sub (a := 2 * k.re) (by linarith) x,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp
    simp_rw [hinner]
    have hC : 0 ≤ (2 * ‖k‖)⁻¹ ^ 2 * (1 / k.re) := by positivity
    have hint : Integrable (fun x => thV x * ((2 * ‖k‖)⁻¹ ^ 2 * (1 / k.re))) volume :=
      integrable_thV.mul_const _
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun x => mul_nonneg (thV_pos x).le hC)]
    exact ENNReal.ofReal_lt_top
  exact hlin.ne

lemma wMult_comp_freeG_eq_kerOp {k : ℂ} (hk : 0 < k.re) :
    wMult * freeG k hk =
      kerOp (μ := volume) (fun p : ℝ × ℝ => (uVec p.1 : ℂ) * freeGKer k p.1 p.2)
        ((Complex.continuous_ofReal.comp (continuous_uVec.comp continuous_fst)).mul
          (continuous_freeGKer k)).measurable
        (lintegral_sq_lt_top_of_memLp (w_freeGKer_memLp hk)) := by
  ext1 g
  apply Lp.ext
  filter_upwards [wMult_ae (freeG k hk g), freeG_ae hk g,
    kerOp_apply_ae (μ := volume) (fun p : ℝ × ℝ => (uVec p.1 : ℂ) * freeGKer k p.1 p.2) _ _ g]
    with x h1 h2 h3
  change (wMult (freeG k hk g) : ℝ → ℂ) x = _
  rw [h1, h2, h3, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  ring

theorem wMult_comp_GRes_compact {Ω : ℂ} (hΩ : Ω ∈ slitPlane) :
    IsCompactOperator (wMult * GRes Ω) := by
  rw [GRes_eq_freeG_of_mem hΩ, wMult_comp_freeG_eq_kerOp (slitSqrt_re_pos hΩ)]
  exact kerOp_compact_of_continuous_complex
    ((Complex.continuous_ofReal.comp (continuous_uVec.comp continuous_fst)).mul
      (continuous_freeGKer (slitSqrt Ω)))
    (w_freeGKer_memLp (slitSqrt_re_pos hΩ))

theorem wMult_comp_RRes_compact {z : ℂ} (hz : z ∈ slitPlane) :
    IsCompactOperator (wMult * RRes z) := by
  have heq : wMult * RRes z = (wMult * GRes z) * (1 - qMult * RRes z) := by
    conv_lhs => rw [RRes_eq_GRes_sub hz]
    rw [mul_assoc]
  rw [heq]
  exact (wMult_comp_GRes_compact hz).comp_clm (1 - qMult * RRes z)

/-- The paper's operator `M_Ω = [I + (L - 1) Ω G_Ω] R_Ω` (`R_Ω = (LΩ - ∂² + q)⁻¹`). -/
noncomputable def innerM (L : ℝ) (Ω : ℂ) : L2R →L[ℂ] L2R :=
  (1 + (((L : ℂ) - 1) * Ω) • GRes Ω) * ROmega L Ω

/-- The Birman–Schwinger operator `S(Ω, L) = w [I + (L - 1) Ω G_Ω] R_Ω w` on `Complex.slitPlane`. -/
noncomputable def S_raw_Omega (Ω : ℂ) (L : ℝ) : L2R →L[ℂ] L2R :=
  wMult * innerM L Ω * wMult

/-- The Birman–Schwinger operator `S(k, L) = w [I + (L - 1) k² G_{k²}] R_{k²} w` (paper line 4901). -/
noncomputable def S_raw (k : ℂ) (L : ℝ) : L2R →L[ℂ] L2R :=
  S_raw_Omega (k ^ 2) L

theorem S_raw_Omega_compact {Ω : ℂ} (hΩ : Ω ∈ slitPlane) {L : ℝ} (hL : 0 < L) :
    IsCompactOperator (S_raw_Omega Ω L) := by
  have hexp : S_raw_Omega Ω L =
      (wMult * ROmega L Ω) * wMult +
        (((L : ℂ) - 1) * Ω) • ((wMult * GRes Ω) * (ROmega L Ω * wMult)) := by
    ext1 g
    change wMult (ROmega L Ω (wMult g) + (((L : ℂ) - 1) * Ω) • GRes Ω (ROmega L Ω (wMult g))) =
      wMult (ROmega L Ω (wMult g)) +
        (((L : ℂ) - 1) * Ω) • wMult (GRes Ω (ROmega L Ω (wMult g)))
    rw [map_add, map_smul]
  rw [hexp]
  have h1 : IsCompactOperator ((wMult * ROmega L Ω) * wMult) :=
    (wMult_comp_RRes_compact (mul_mem_slitPlane hL hΩ)).comp_clm wMult
  have h2 : IsCompactOperator ((wMult * GRes Ω) * (ROmega L Ω * wMult)) :=
    (wMult_comp_GRes_compact hΩ).comp_clm (ROmega L Ω * wMult)
  exact h1.add (h2.smul _)

theorem S_raw_compact {k : ℂ} (hk : 0 < k.re) {L : ℝ} (hL : 0 < L) :
    IsCompactOperator (S_raw k L) :=
  S_raw_Omega_compact (sq_mem_slitPlane hk) hL

/-! ### Continuity and holomorphy of `S_raw_Omega` and `S_raw` -/

lemma ROmega_differentiableOn {L : ℝ} (hL : 0 < L) :
    DifferentiableOn ℂ (ROmega L) slitPlane := by
  intro Ω hΩ
  have hmul : DifferentiableAt ℂ (fun z : ℂ => (L : ℂ) * z) Ω :=
    (differentiableAt_const _).mul differentiableAt_id
  have hR : DifferentiableAt ℂ RRes ((L : ℂ) * Ω) :=
    RRes_differentiableOn.differentiableAt (isOpen_slitPlane.mem_nhds (mul_mem_slitPlane hL hΩ))
  exact (hR.comp Ω hmul).differentiableWithinAt

lemma innerM_differentiableOn {L : ℝ} (hL : 0 < L) :
    DifferentiableOn ℂ (innerM L) slitPlane := by
  unfold innerM
  refine (differentiableOn_const (1 : L2R →L[ℂ] L2R) |>.add ?_).mul (ROmega_differentiableOn hL)
  exact ((differentiableOn_const _).mul differentiableOn_id).smul GRes_differentiableOn

theorem S_raw_Omega_differentiableOn {L : ℝ} (hL : 0 < L) :
    DifferentiableOn ℂ (fun Ω => S_raw_Omega Ω L) slitPlane :=
  ((differentiableOn_const wMult).mul (innerM_differentiableOn hL)).mul
    (differentiableOn_const wMult)

theorem S_raw_differentiableOn {L : ℝ} (hL : 0 < L) :
    DifferentiableOn ℂ (fun k => S_raw k L) {k : ℂ | 0 < k.re} := by
  intro k hk
  have hsq : DifferentiableAt ℂ (fun z : ℂ => z ^ 2) k := differentiableAt_id.pow 2
  have hS : DifferentiableAt ℂ (fun Ω => S_raw_Omega Ω L) (k ^ 2) :=
    (S_raw_Omega_differentiableOn hL).differentiableAt
      (isOpen_slitPlane.mem_nhds (sq_mem_slitPlane hk))
  exact (hS.comp k hsq).differentiableWithinAt

/-- Joint norm-continuity of `(Ω, L) ↦ S_raw_Omega Ω L` on `slitPlane × (0, ∞)`. -/
theorem S_raw_Omega_continuousOn :
    ContinuousOn (fun p : ℂ × ℝ => S_raw_Omega p.1 p.2) (slitPlane ×ˢ Ioi 0) := by
  have hG : ContinuousOn (fun p : ℂ × ℝ => GRes p.1) (slitPlane ×ˢ Ioi 0) :=
    GRes_differentiableOn.continuousOn.comp continuousOn_fst fun p hp => hp.1
  have hLΩ_c : Continuous (fun p : ℂ × ℝ => (p.2 : ℂ) * p.1) :=
    (Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst
  have hR : ContinuousOn (fun p : ℂ × ℝ => ROmega p.2 p.1) (slitPlane ×ˢ Ioi 0) :=
    RRes_differentiableOn.continuousOn.comp hLΩ_c.continuousOn fun p hp =>
      mul_mem_slitPlane hp.2 hp.1
  have hcoef : Continuous (fun p : ℂ × ℝ => ((p.2 : ℂ) - 1) * p.1) :=
    ((Complex.continuous_ofReal.comp continuous_snd).sub continuous_const).mul continuous_fst
  have hM : ContinuousOn (fun p : ℂ × ℝ => innerM p.2 p.1) (slitPlane ×ˢ Ioi 0) :=
    (continuousOn_const.add (hcoef.continuousOn.smul hG)).mul hR
  exact (continuousOn_const.mul hM).mul continuousOn_const

/-! ### Assertion 4 of Lemma `innercountv4:analytic`: Birman–Schwinger equivalence -/

/-- For a compact operator `K`, `1 - K` is invertible iff `1` is not an eigenvalue of `K`. -/
lemma isUnit_one_sub_iff_of_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {K : E →L[ℂ] E} (hK : IsCompactOperator K) :
    IsUnit (1 - K) ↔ ∀ η : E, K η = η → η = 0 := by
  constructor
  · intro hU η hη
    obtain ⟨u, hu⟩ := hU
    have h0 : (1 - K) η = 0 := by
      change η - K η = 0
      rw [hη, sub_self]
    have h1 : (u⁻¹ : (E →L[ℂ] E)ˣ).val ((1 - K) η) = η := by
      rw [← hu]
      change ((u⁻¹ : (E →L[ℂ] E)ˣ).val * (u : E →L[ℂ] E)) η = η
      rw [u.inv_mul]; rfl
    rw [h0, map_zero] at h1
    exact h1.symm
  · intro hinj
    rcases IsCompactOperator.hasEigenvalue_or_mem_resolventSet hK one_ne_zero with hev | hres
    · exfalso
      obtain ⟨η, hη⟩ := hev.exists_hasEigenvector
      have hKη : K η = η := by
        have := hη.apply_eq_smul
        rwa [one_smul] at this
      exact hη.2 (hinj η hKη)
    · rw [spectrum.mem_resolventSet_iff] at hres
      convert hres using 2
      simp

/-- **Birman–Schwinger equivalence on `Complex.slitPlane`**: for all `L > 0` and
`Ω ∈ Complex.slitPlane`, `Ω` is an eigenvalue of `𝓛_L` iff `I - S_raw_Omega Ω L` is not
invertible. -/
theorem isInnerEigenvalue_iff_not_isUnit_S_raw_Omega {L : ℝ} (hL : 0 < L) {Ω : ℂ}
    (hΩ : Ω ∈ slitPlane) :
    IsInnerEigenvalue L Ω ↔ ¬ IsUnit (1 - S_raw_Omega Ω L) := by
  rw [isUnit_one_sub_iff_of_compact (S_raw_Omega_compact hΩ hL)]
  push Not
  constructor
  · rintro ⟨⟨⟨φ, ψ⟩, ⟨hφ, hψ⟩⟩, hne, heig⟩
    have h1 : ((L⁻¹ : ℝ) : ℂ) • (d2Op ⟨φ, hφ⟩ - qMult φ - vMult ψ) = Ω • φ :=
      congrArg Prod.fst heig
    have h2 : d2Op ⟨ψ, hψ⟩ + qMult φ + vMult ψ = Ω • ψ :=
      congrArg Prod.snd heig
    have h1L : ((L : ℂ) * Ω) • φ - d2SubQ ⟨φ, hφ⟩ = -vMult ψ := by
      have hm := congrArg ((L : ℂ) • ·) h1
      simp only [smul_smul] at hm
      have hLL : (L : ℂ) * ((L⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ hL.ne', Complex.ofReal_one]
      rw [hLL, one_smul] at hm
      simp only [d2SubQ, LinearMap.coe_mk, AddHom.coe_mk]
      linear_combination (norm := module) (-1 : ℂ) • hm
    have hφ_eq : φ = -ROmega L Ω (vMult ψ) := by
      have hl := ROmega_left hL hΩ ⟨φ, hφ⟩
      rw [h1L, map_neg] at hl
      exact hl.symm
    have hφψ_mem : φ + ψ ∈ H2Domain := H2Domain.add_mem hφ hψ
    have hsum : Ω • (φ + ψ) - d2Op ⟨φ + ψ, hφψ_mem⟩ = -((((L : ℂ) - 1) * Ω) • φ) := by
      have hd : d2Op ⟨φ + ψ, hφψ_mem⟩ = d2Op ⟨φ, hφ⟩ + d2Op ⟨ψ, hψ⟩ := by
        change d2Op (⟨φ, hφ⟩ + ⟨ψ, hψ⟩ : H2Domain) = _
        rw [map_add]
      rw [hd]
      simp only [d2SubQ, LinearMap.coe_mk, AddHom.coe_mk] at h1L
      have hLsplit : (((L : ℂ) - 1) * Ω) • φ = ((L : ℂ) * Ω) • φ - Ω • φ := by
        rw [sub_mul, one_mul, sub_smul]
      rw [hLsplit, smul_add]
      linear_combination (norm := module) h1L + (-1 : ℂ) • h2
    have hφψ_eq : φ + ψ = -((((L : ℂ) - 1) * Ω) • GRes Ω φ) := by
      have hl := GRes_isResolventOn.left Ω hΩ ⟨φ + ψ, hφψ_mem⟩
      rw [hsum, map_neg, map_smul] at hl
      exact hl.symm
    have hψ_eq : ψ = innerM L Ω (vMult ψ) := by
      have hψ1 : ψ = -φ - (((L : ℂ) - 1) * Ω) • GRes Ω φ := by
        linear_combination (norm := module) hφψ_eq
      conv_lhs => rw [hψ1, hφ_eq, neg_neg, map_neg, smul_neg, sub_neg_eq_add]
      rfl
    refine ⟨wMult ψ, ?_, ?_⟩
    · have hSψ : S_raw_Omega Ω L (wMult ψ) = wMult (innerM L Ω (vMult ψ)) := by
        unfold S_raw_Omega
        change wMult (innerM L Ω (wMult (wMult ψ))) = _
        have hv : wMult (wMult ψ) = vMult ψ :=
          congrArg (fun T : L2R →L[ℂ] L2R => T ψ) wMult_mul_wMult
        rw [hv]
      rw [hSψ, ← hψ_eq]
    · intro hw0
      have hψ0 : ψ = 0 := wMult_injective (by rw [hw0, map_zero])
      have hφ0 : φ = 0 := by rw [hφ_eq, hψ0, map_zero, map_zero, neg_zero]
      exact hne (Prod.ext hφ0 hψ0)
  · rintro ⟨η, hSη, hη0⟩
    set φ : L2R := -ROmega L Ω (wMult η) with hφdef
    set ψ : L2R := innerM L Ω (wMult η) with hψdef
    have hφ_mem : φ ∈ H2Domain := H2Domain.neg_mem (ROmega_mem_H2 hL hΩ (wMult η))
    have hφψ_eq : φ + ψ = -((((L : ℂ) - 1) * Ω) • GRes Ω φ) := by
      rw [hφdef, hψdef]
      unfold innerM
      change -ROmega L Ω (wMult η) +
          (ROmega L Ω (wMult η) + (((L : ℂ) - 1) * Ω) • GRes Ω (ROmega L Ω (wMult η))) =
        -((((L : ℂ) - 1) * Ω) • GRes Ω (-ROmega L Ω (wMult η)))
      rw [map_neg, smul_neg, neg_neg, neg_add_cancel_left]
    have hφψ_mem : φ + ψ ∈ H2Domain := by
      rw [hφψ_eq]
      exact H2Domain.neg_mem (H2Domain.smul_mem _ (GRes_isResolventOn.mem Ω hΩ φ))
    have hψ_mem : ψ ∈ H2Domain := by
      have : ψ = (φ + ψ) - φ := by abel
      rw [this]
      exact H2Domain.sub_mem hφψ_mem hφ_mem
    have hwψ : wMult ψ = η := by
      rw [hψdef]
      exact hSη
    have hvψ : vMult ψ = wMult η := by
      have := congrArg (fun T : L2R →L[ℂ] L2R => T ψ) wMult_mul_wMult
      change wMult (wMult ψ) = vMult ψ at this
      rw [← this, hwψ]
    have h1L : ((L : ℂ) * Ω) • φ - d2SubQ ⟨φ, hφ_mem⟩ = -vMult ψ := by
      have hr := ROmega_right hL hΩ (wMult η)
      have hneg : (⟨φ, hφ_mem⟩ : H2Domain) = -⟨ROmega L Ω (wMult η), ROmega_mem_H2 hL hΩ (wMult η)⟩ :=
        Subtype.ext rfl
      rw [hneg, map_neg, hvψ, hφdef, smul_neg]
      linear_combination (norm := module) (-1 : ℂ) • hr
    have h1 : ((L⁻¹ : ℝ) : ℂ) • (d2Op ⟨φ, hφ_mem⟩ - qMult φ - vMult ψ) = Ω • φ := by
      simp only [d2SubQ, LinearMap.coe_mk, AddHom.coe_mk] at h1L
      have hraw : d2Op ⟨φ, hφ_mem⟩ - qMult φ - vMult ψ = ((L : ℂ) * Ω) • φ := by
        linear_combination (norm := module) (-1 : ℂ) • h1L
      rw [hraw, smul_smul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hL.ne',
        Complex.ofReal_one, one_mul]
    have h2 : d2Op ⟨ψ, hψ_mem⟩ + qMult φ + vMult ψ = Ω • ψ := by
      have hG := GRes_isResolventOn.right Ω hΩ φ
      have hsub : (⟨φ + ψ, hφψ_mem⟩ : H2Domain) =
          -((((L : ℂ) - 1) * Ω) • ⟨GRes Ω φ, GRes_isResolventOn.mem Ω hΩ φ⟩) :=
        Subtype.ext hφψ_eq
      have hsum : Ω • (φ + ψ) - d2Op ⟨φ + ψ, hφψ_mem⟩ = -((((L : ℂ) - 1) * Ω) • φ) := by
        rw [hsub, map_neg, map_smul, hφψ_eq, smul_neg, smul_comm Ω]
        linear_combination (norm := module) (-((((L : ℂ) - 1) * Ω))) • hG
      have hd : d2Op ⟨φ + ψ, hφψ_mem⟩ = d2Op ⟨φ, hφ_mem⟩ + d2Op ⟨ψ, hψ_mem⟩ := by
        change d2Op (⟨φ, hφ_mem⟩ + ⟨ψ, hψ_mem⟩ : H2Domain) = _
        rw [map_add]
      rw [hd, smul_add] at hsum
      simp only [d2SubQ, LinearMap.coe_mk, AddHom.coe_mk] at h1L
      have hLsplit : (((L : ℂ) - 1) * Ω) • φ = ((L : ℂ) * Ω) • φ - Ω • φ := by
        rw [sub_mul, one_mul, sub_smul]
      rw [hLsplit] at hsum
      linear_combination (norm := module) h1L + (-1 : ℂ) • hsum
    refine ⟨⟨(φ, ψ), ⟨hφ_mem, hψ_mem⟩⟩, ?_, ?_⟩
    · intro h0
      have hψ0 : ψ = 0 := congrArg Prod.snd h0
      rw [hψ0, map_zero] at hwψ
      exact hη0 hwψ.symm
    · exact Prod.ext h1 h2

/-- **Assertion 4 of Lemma `innercountv4:analytic`** (paper line 4908): for all `L > 0` and
`Re k > 0`, `k²` is an eigenvalue of `𝓛_L` iff `I - S(k, L)` is not invertible. -/
theorem isInnerEigenvalue_iff_not_isUnit_S_raw {L : ℝ} (hL : 0 < L) {k : ℂ} (hk : 0 < k.re) :
    IsInnerEigenvalue L (k ^ 2) ↔ ¬ IsUnit (1 - S_raw k L) :=
  isInnerEigenvalue_iff_not_isUnit_S_raw_Omega hL (sq_mem_slitPlane hk)

lemma mem_slitPlane_inter_nonEig_iff {L : ℝ} (hL : 0 < L) {Ω : ℂ} :
    Ω ∈ slitPlane ∩ nonEig (innerLin L) ↔ Ω ∈ slitPlane ∧ IsUnit (1 - S_raw_Omega Ω L) := by
  constructor
  · rintro ⟨hΩ, hne⟩
    refine ⟨hΩ, ?_⟩
    by_contra hnu
    have heig := (isInnerEigenvalue_iff_not_isUnit_S_raw_Omega hL hΩ).mpr hnu
    exact ((isInnerEigenvalue_iff_not_mem_nonEig L Ω).mp heig) hne
  · rintro ⟨hΩ, hu⟩
    refine ⟨hΩ, ?_⟩
    by_contra hne
    have heig := (isInnerEigenvalue_iff_not_mem_nonEig L Ω).mpr hne
    exact ((isInnerEigenvalue_iff_not_isUnit_S_raw_Omega hL hΩ).mp heig) hu

/-- The invertible operators on a complex Banach space form an open set. -/
lemma isOpen_isUnit_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] :
    IsOpen {T : E →L[ℂ] E | IsUnit T} := by
  rw [Metric.isOpen_iff]
  intro T hT
  obtain ⟨u, rfl⟩ := hT
  refine ⟨1 / (‖(u⁻¹ : (E →L[ℂ] E)ˣ).val‖ + 1), by positivity, fun S hS => ?_⟩
  have hlt : ‖(u⁻¹ : (E →L[ℂ] E)ˣ).val * ((u : E →L[ℂ] E) - S)‖ < 1 := by
    have hd : ‖(u : E →L[ℂ] E) - S‖ < 1 / (‖(u⁻¹ : (E →L[ℂ] E)ˣ).val‖ + 1) := by
      rw [← dist_eq_norm, dist_comm]; exact hS
    calc ‖(u⁻¹ : (E →L[ℂ] E)ˣ).val * ((u : E →L[ℂ] E) - S)‖ ≤
          ‖(u⁻¹ : (E →L[ℂ] E)ˣ).val‖ * ‖(u : E →L[ℂ] E) - S‖ := norm_mul_le _ _
      _ ≤ ‖(u⁻¹ : (E →L[ℂ] E)ˣ).val‖ * (1 / (‖(u⁻¹ : (E →L[ℂ] E)ˣ).val‖ + 1)) :=
          mul_le_mul_of_nonneg_left hd.le (norm_nonneg _)
      _ < 1 := by
          rw [mul_one_div, div_lt_one (by positivity)]; linarith
  have hU : IsUnit (1 - (u⁻¹ : (E →L[ℂ] E)ˣ).val * ((u : E →L[ℂ] E) - S)) :=
    Units.isUnit (Units.oneSub _ hlt)
  have heq : S = (u : E →L[ℂ] E) * (1 - (u⁻¹ : (E →L[ℂ] E)ˣ).val * ((u : E →L[ℂ] E) - S)) := by
    rw [mul_sub, mul_one, ← mul_assoc, u.mul_inv, one_mul, sub_sub_cancel]
  rw [heq]
  exact (Units.isUnit u).mul hU

theorem isOpen_slitPlane_inter_nonEig {L : ℝ} (hL : 0 < L) :
    IsOpen (slitPlane ∩ nonEig (innerLin L)) := by
  have heq : slitPlane ∩ nonEig (innerLin L) =
      slitPlane ∩ (fun Ω => (1 : L2R →L[ℂ] L2R) - S_raw_Omega Ω L) ⁻¹' {T | IsUnit T} := by
    ext Ω
    simp only [mem_inter_iff, mem_preimage, Set.mem_ofPred_eq]
    exact mem_slitPlane_inter_nonEig_iff hL
  rw [heq]
  have hcont : ContinuousOn (fun Ω => (1 : L2R →L[ℂ] L2R) - S_raw_Omega Ω L) slitPlane :=
    continuousOn_const.sub (S_raw_Omega_differentiableOn hL).continuousOn
  exact hcont.isOpen_inter_preimage isOpen_slitPlane isOpen_isUnit_clm

/-! ### Exact inhomogeneous resolvent of `𝓛_L` on `slitPlane ∩ nonEig (innerLin L)` -/

/-- Auxiliary map `b_Ω(f, g) = G_Ω(Lf + g) - M_Ω(Lf)` for solving `(Ω - 𝓛_L)(φ, ψ) = (f, g)`. -/
noncomputable def innerB0 (L : ℝ) (Ω : ℂ) : L2R × L2R →L[ℂ] L2R :=
  (GRes Ω).comp ((L : ℂ) • ContinuousLinearMap.fst ℂ L2R L2R + ContinuousLinearMap.snd ℂ L2R L2R) -
    (innerM L Ω).comp ((L : ℂ) • ContinuousLinearMap.fst ℂ L2R L2R)

/-- The holomorphic direct part `D_Ω(f, g) = (R_Ω(Lf), b_Ω(f, g))` of `(Ω - 𝓛_L)⁻¹`. -/
noncomputable def innerResD (L : ℝ) (Ω : ℂ) : L2R × L2R →L[ℂ] L2R × L2R :=
  (ContinuousLinearMap.inl ℂ L2R L2R).comp
      ((ROmega L Ω).comp ((L : ℂ) • ContinuousLinearMap.fst ℂ L2R L2R)) +
    (ContinuousLinearMap.inr ℂ L2R L2R).comp (innerB0 L Ω)

/-- The left coupling `A_Ω(η) = (-R_Ω(wη), M_Ω(wη))` in `(Ω - 𝓛_L)⁻¹ = D_Ω + A_Ω (1 - S_Ω)⁻¹ B_Ω`. -/
noncomputable def innerResA (L : ℝ) (Ω : ℂ) : L2R →L[ℂ] L2R × L2R :=
  (ContinuousLinearMap.inl ℂ L2R L2R).comp (-(ROmega L Ω * wMult)) +
    (ContinuousLinearMap.inr ℂ L2R L2R).comp (innerM L Ω * wMult)

/-- The right coupling `B_Ω(f, g) = w b_Ω(f, g)` in `(Ω - 𝓛_L)⁻¹ = D_Ω + A_Ω (1 - S_Ω)⁻¹ B_Ω`. -/
noncomputable def innerResB (L : ℝ) (Ω : ℂ) : L2R × L2R →L[ℂ] L2R :=
  wMult.comp (innerB0 L Ω)

/-- **The resolvent `(Ω - 𝓛_L)⁻¹`** on `Complex.slitPlane ∩ nonEig (innerLin L)`:
`(Ω - 𝓛_L)⁻¹ = D_Ω + A_Ω (1 - S_Ω)⁻¹ B_Ω`. -/
noncomputable def innerRes (L : ℝ) (Ω : ℂ) : L2R × L2R →L[ℂ] L2R × L2R :=
  innerResD L Ω + (innerResA L Ω).comp ((Ring.inverse (1 - S_raw_Omega Ω L)).comp (innerResB L Ω))

lemma innerB0_apply (L : ℝ) (Ω : ℂ) (f g : L2R) :
    innerB0 L Ω (f, g) = GRes Ω ((L : ℂ) • f + g) - innerM L Ω ((L : ℂ) • f) := rfl

lemma innerResD_apply (L : ℝ) (Ω : ℂ) (f g : L2R) :
    innerResD L Ω (f, g) = (ROmega L Ω ((L : ℂ) • f), innerB0 L Ω (f, g)) := by
  apply Prod.ext
  · change ROmega L Ω ((L : ℂ) • f) + 0 = _; rw [add_zero]
  · change 0 + innerB0 L Ω (f, g) = _; rw [zero_add]

lemma innerResA_apply (L : ℝ) (Ω : ℂ) (η : L2R) :
    innerResA L Ω η = (-ROmega L Ω (wMult η), innerM L Ω (wMult η)) := by
  apply Prod.ext
  · change -ROmega L Ω (wMult η) + 0 = _; rw [add_zero]
  · change 0 + innerM L Ω (wMult η) = _; rw [zero_add]

lemma innerResB_apply (L : ℝ) (Ω : ℂ) (f g : L2R) :
    innerResB L Ω (f, g) = wMult (innerB0 L Ω (f, g)) := rfl

lemma innerB0_differentiableOn {L : ℝ} (hL : 0 < L) :
    DifferentiableOn ℂ (innerB0 L) slitPlane := by
  unfold innerB0
  exact (GRes_differentiableOn.clm_comp (differentiableOn_const _)).sub
    ((innerM_differentiableOn hL).clm_comp (differentiableOn_const _))

theorem innerResD_differentiableOn {L : ℝ} (hL : 0 < L) :
    DifferentiableOn ℂ (innerResD L) slitPlane := by
  unfold innerResD
  exact ((differentiableOn_const _).clm_comp
      ((ROmega_differentiableOn hL).clm_comp (differentiableOn_const _))).add
    ((differentiableOn_const _).clm_comp (innerB0_differentiableOn hL))

theorem innerResA_differentiableOn {L : ℝ} (hL : 0 < L) :
    DifferentiableOn ℂ (innerResA L) slitPlane := by
  unfold innerResA
  exact ((differentiableOn_const _).clm_comp
      ((ROmega_differentiableOn hL).mul (differentiableOn_const _)).neg).add
    ((differentiableOn_const _).clm_comp
      ((innerM_differentiableOn hL).mul (differentiableOn_const _)))

theorem innerResB_differentiableOn {L : ℝ} (hL : 0 < L) :
    DifferentiableOn ℂ (innerResB L) slitPlane := by
  unfold innerResB
  exact (differentiableOn_const _).clm_comp (innerB0_differentiableOn hL)

lemma innerRes_mem_and_right {L : ℝ} (hL : 0 < L) {Ω : ℂ}
    (hΩU : Ω ∈ slitPlane ∩ nonEig (innerLin L)) (p : L2R × L2R) :
    ∃ hmem : innerRes L Ω p ∈ H2Domain.prod H2Domain,
      Ω • innerRes L Ω p - innerLin L ⟨innerRes L Ω p, hmem⟩ = p := by
  rcases p with ⟨f, g⟩
  obtain ⟨hΩ, hU⟩ := (mem_slitPlane_inter_nonEig_iff hL).mp hΩU
  set η : L2R := Ring.inverse (1 - S_raw_Omega Ω L) (innerResB L Ω (f, g)) with hηdef
  have h1Sη : (1 - S_raw_Omega Ω L) η = innerResB L Ω (f, g) := by
    rw [hηdef]
    change ((1 - S_raw_Omega Ω L) * Ring.inverse (1 - S_raw_Omega Ω L)) (innerResB L Ω (f, g)) = _
    rw [Ring.mul_inverse_cancel _ hU]; rfl
  set φ : L2R := ROmega L Ω ((L : ℂ) • f) - ROmega L Ω (wMult η) with hφdef
  set ψ : L2R := innerB0 L Ω (f, g) + innerM L Ω (wMult η) with hψdef
  have hres_eq : innerRes L Ω (f, g) = (φ, ψ) := by
    change innerResD L Ω (f, g) + innerResA L Ω η = (φ, ψ)
    rw [innerResD_apply, innerResA_apply]
    apply Prod.ext
    · change ROmega L Ω ((L : ℂ) • f) + -ROmega L Ω (wMult η) = φ
      rw [hφdef, sub_eq_add_neg]
    · rfl
  have hwψ : wMult ψ = η := by
    rw [hψdef, map_add]
    have hS : wMult (innerM L Ω (wMult η)) = S_raw_Omega Ω L η := rfl
    rw [hS, ← innerResB_apply L Ω f g]
    have hsub : η - S_raw_Omega Ω L η = innerResB L Ω (f, g) := h1Sη
    linear_combination (norm := module) (-1 : ℂ) • hsub
  have hvψ : vMult ψ = wMult η := by
    have := congrArg (fun T : L2R →L[ℂ] L2R => T ψ) wMult_mul_wMult
    change wMult (wMult ψ) = vMult ψ at this
    rw [← this, hwψ]
  have hφ_eq : φ = ROmega L Ω ((L : ℂ) • f - wMult η) := by
    rw [hφdef, map_sub]
  have hφ_mem : φ ∈ H2Domain := by
    rw [hφ_eq]; exact ROmega_mem_H2 hL hΩ _
  have hφψ_eq : φ + ψ = GRes Ω ((L : ℂ) • f + g - (((L : ℂ) - 1) * Ω) • φ) := by
    have hMdiff : ∀ x : L2R, ROmega L Ω x - innerM L Ω x =
        -((((L : ℂ) - 1) * Ω) • GRes Ω (ROmega L Ω x)) := by
      intro x
      unfold innerM
      change ROmega L Ω x - (ROmega L Ω x + (((L : ℂ) - 1) * Ω) • GRes Ω (ROmega L Ω x)) = _
      abel
    have e1 := hMdiff ((L : ℂ) • f)
    have e2 := hMdiff (wMult η)
    have hGrhs : GRes Ω ((L : ℂ) • f + g - (((L : ℂ) - 1) * Ω) • φ) =
        GRes Ω ((L : ℂ) • f + g) -
          (((L : ℂ) - 1) * Ω) • (GRes Ω (ROmega L Ω ((L : ℂ) • f)) - GRes Ω (ROmega L Ω (wMult η))) := by
      rw [map_sub, map_smul, hφdef, map_sub]
    rw [hGrhs, smul_sub, hφdef, hψdef, innerB0_apply]
    linear_combination (norm := module) e1 + (-1 : ℂ) • e2
  have hφψ_mem : φ + ψ ∈ H2Domain := by
    rw [hφψ_eq]; exact GRes_isResolventOn.mem Ω hΩ _
  have hψ_mem : ψ ∈ H2Domain := by
    have : ψ = (φ + ψ) - φ := by abel
    rw [this]; exact H2Domain.sub_mem hφψ_mem hφ_mem
  have hmem : innerRes L Ω (f, g) ∈ H2Domain.prod H2Domain := by
    rw [hres_eq]; exact ⟨hφ_mem, hψ_mem⟩
  refine ⟨hmem, ?_⟩
  have hsub_eq : (⟨innerRes L Ω (f, g), hmem⟩ : H2Domain.prod H2Domain) =
      ⟨(φ, ψ), ⟨hφ_mem, hψ_mem⟩⟩ := Subtype.ext hres_eq
  rw [hsub_eq, hres_eq]
  have h1L : ((L : ℂ) * Ω) • φ - d2SubQ ⟨φ, hφ_mem⟩ = (L : ℂ) • f - vMult ψ := by
    have hr := ROmega_right hL hΩ ((L : ℂ) • f - wMult η)
    have hsubφ : (⟨φ, hφ_mem⟩ : H2Domain) =
        ⟨ROmega L Ω ((L : ℂ) • f - wMult η), ROmega_mem_H2 hL hΩ _⟩ := Subtype.ext hφ_eq
    rw [hsubφ, hφ_eq, hvψ]
    exact hr
  have h1 : Ω • φ - ((L⁻¹ : ℝ) : ℂ) • (d2Op ⟨φ, hφ_mem⟩ - qMult φ - vMult ψ) = f := by
    simp only [d2SubQ, LinearMap.coe_mk, AddHom.coe_mk] at h1L
    have hraw : ((L : ℂ) * Ω) • φ - (d2Op ⟨φ, hφ_mem⟩ - qMult φ - vMult ψ) = (L : ℂ) • f := by
      linear_combination (norm := module) h1L
    have hm := congrArg (((L⁻¹ : ℝ) : ℂ) • ·) hraw
    rw [smul_sub, smul_smul, smul_smul, ← mul_assoc, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hL.ne', Complex.ofReal_one, one_mul, one_smul] at hm
    exact hm
  have h2 : Ω • ψ - (d2Op ⟨ψ, hψ_mem⟩ + qMult φ + vMult ψ) = g := by
    have hG := GRes_isResolventOn.right Ω hΩ ((L : ℂ) • f + g - (((L : ℂ) - 1) * Ω) • φ)
    have hsubφψ : (⟨φ + ψ, hφψ_mem⟩ : H2Domain) =
        ⟨GRes Ω ((L : ℂ) • f + g - (((L : ℂ) - 1) * Ω) • φ),
          GRes_isResolventOn.mem Ω hΩ _⟩ := Subtype.ext hφψ_eq
    have hsum : Ω • (φ + ψ) - d2Op ⟨φ + ψ, hφψ_mem⟩ =
        (L : ℂ) • f + g - (((L : ℂ) - 1) * Ω) • φ := by
      rw [hsubφψ, hφψ_eq]; exact hG
    have hd : d2Op ⟨φ + ψ, hφψ_mem⟩ = d2Op ⟨φ, hφ_mem⟩ + d2Op ⟨ψ, hψ_mem⟩ := by
      change d2Op (⟨φ, hφ_mem⟩ + ⟨ψ, hψ_mem⟩ : H2Domain) = _
      rw [map_add]
    rw [hd, smul_add] at hsum
    simp only [d2SubQ, LinearMap.coe_mk, AddHom.coe_mk] at h1L
    have hLsplit : (((L : ℂ) - 1) * Ω) • φ = ((L : ℂ) * Ω) • φ - Ω • φ := by
      rw [sub_mul, one_mul, sub_smul]
    rw [hLsplit] at hsum
    linear_combination (norm := module) hsum + (-1 : ℂ) • h1L
  exact Prod.ext h1 h2

lemma eq_of_innerLin_eq {L : ℝ} {Ω : ℂ} (hΩ : Ω ∈ nonEig (innerLin L))
    (v u : H2Domain.prod H2Domain)
    (h : Ω • (v : L2R × L2R) - innerLin L v = Ω • (u : L2R × L2R) - innerLin L u) :
    (v : L2R × L2R) = u := by
  have heig : innerLin L (v - u) = Ω • ((v - u : H2Domain.prod H2Domain) : L2R × L2R) := by
    rw [map_sub, Submodule.coe_sub, smul_sub]
    linear_combination (norm := module) (-1 : ℂ) • h
  have hzero := hΩ (v - u) heig
  rw [Submodule.coe_sub, sub_eq_zero] at hzero
  exact hzero

/-- **`innerRes L` is the two-sided resolvent of `𝓛_L` on `slitPlane ∩ nonEig (innerLin L)`**. -/
theorem innerRes_isResolventOn {L : ℝ} (hL : 0 < L) :
    IsResolventOn (innerLin L) (slitPlane ∩ nonEig (innerLin L)) (innerRes L) :=
  ⟨fun _ hΩ p => (innerRes_mem_and_right hL hΩ p).1,
   fun _ hΩ p => (innerRes_mem_and_right hL hΩ p).2,
   fun Ω hΩ u => eq_of_innerLin_eq hΩ.2
     ⟨innerRes L Ω (Ω • (u : L2R × L2R) - innerLin L u), (innerRes_mem_and_right hL hΩ _).1⟩ u
     (innerRes_mem_and_right hL hΩ _).2⟩

theorem innerRes_differentiableOn {L : ℝ} (hL : 0 < L) :
    DifferentiableOn ℂ (innerRes L) (slitPlane ∩ nonEig (innerLin L)) :=
  differentiableOn_of_isResolventOn (innerRes_isResolventOn hL) (isOpen_slitPlane_inter_nonEig hL)

end ThermoBlowup.InnerCount
