/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track T (Part 2a): Transfer Bridges & Nearby Regime for `(F)` and `(fast r₁)`

Proves:
1. Monotonicity and `R10.PreparedLow` conversion bridges for `IsPrepFinite` and `prepFnNorm`,
   real-valued dilation derivative identities for eigen-columns, `ellCLM` / `pinFnAt` exact
   identities, parameter increments `|Ps - P₀|`, `|μ_s - μ₀|`, and the wrapped
   `ReactBridgeNear.reactbridge_near_family` bound.
2. Prepared bounds for the scaling & base-fuel columns (`F0`, `E₁₁ F0`, `D F0`, `F⁰_s`,
   `F⁰_s - F⁰₀`, `Fs - F0`) in the nearby regime `as - a₀ ≤ 1`.
3. `ct17_transfer_near_F`: nearby regime for column `(F)` (unconditional in `C : CutsData`).
4. `ct17_transfer_near_fast`: nearby regime for column `(fast r₁)` (with `K_fast` depending only
   on `(Φ, Htarget)`).
-/
import ThermoBlowup.FinT1
import ThermoBlowup.GeomPrepFamily
import ThermoBlowup.PreparedFamily
import ThermoBlowup.FastColumnNorms
import ThermoBlowup.FrameNorms

open Real Set Filter Topology MeasureTheory Metric Complex
open scoped Real NNReal ENNReal ContDiff
open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.PF ThermoBlowup.Dyn.Final
open ThermoBlowup.Modes ThermoBlowup.Exact ThermoBlowup.CentralCol ThermoBlowup.FastCol
open ThermoBlowup.FrameCol ThermoBlowup.Reg

namespace ThermoBlowup.Dyn.Final.T

/-! ### Section 1: Prepared-norm bridges, dilation derivatives, pin identities, and reaction bridge -/

/-- Monotonicity of `IsPrepFinite` and `prepFnNorm` when moving from profile `(a₀, P₀, H₀, J₀, K₀)`
to a nearby profile `(as, Ps, H, J, Ks)` with `0 < a₀ ≤ as`, `1 ≤ P₀ ≤ Ps ≤ 4 P₀`, `0 ≤ H ≤ H₀`,
`J₀ ≤ J`, and `0 ≤ cutPoint K₀ P₀ ≤ cutPoint Ks Ps`. -/
lemma prepFnNorm_mono_profile {a₀ as P₀ Ps H₀ H J₀ J K₀ Ks : ℝ}
    (ha₀ : 0 < a₀) (ha_le : a₀ ≤ as) (hP₀1 : 1 ≤ P₀) (hP_le : P₀ ≤ Ps) (hP_near : Ps ≤ 4 * P₀)
    (hH : 0 ≤ H) (hH_le : H ≤ H₀) (hJ_le : J₀ ≤ J)
    (hcut0 : 0 ≤ cutPoint K₀ P₀) (hcut_le : cutPoint K₀ P₀ ≤ cutPoint Ks Ps)
    {u v : ℝ → ℝ}
    (hmu : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a₀))
    (hmv : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a₀))
    (hf : IsPrepFinite P₀ J₀ K₀ u v) :
    IsPrepFinite Ps J Ks u v ∧
    prepFnNorm as Ps H J Ks u v ≤ 2 * (4 : ℝ) ^ H * prepFnNorm a₀ P₀ H₀ J₀ K₀ u v := by
  have hP₀0 : 0 < P₀ := by linarith
  have hPs0 : 0 < Ps := by linarith
  have h4H : (1 : ℝ) ≤ (4 : ℝ) ^ H := Real.one_le_rpow (by norm_num) hH
  obtain ⟨⟨S₀, hS₀⟩, ⟨T₀, hT₀⟩⟩ := hf
  have hbdS : BddAbove ((fun x => |u x| + |v x|) '' Icc (0 : ℝ) 3) :=
    ⟨S₀, by rintro _ ⟨x, hx, rfl⟩; exact hS₀ x hx⟩
  have hbdT0 : BddAbove ((fun x => (1 + x) ^ (-J₀) * |u x|) '' Ici (cutPoint K₀ P₀)) :=
    ⟨T₀, by rintro _ ⟨x, hx, rfl⟩; exact hT₀ x hx⟩
  have hT_pt : ∀ x ≥ cutPoint Ks Ps,
      (1 + x) ^ (-J) * |u x| ≤
        sSup ((fun x => (1 + x) ^ (-J₀) * |u x|) '' Ici (cutPoint K₀ P₀)) := by
    intro x hx
    have hx0 : cutPoint K₀ P₀ ≤ x := hcut_le.trans hx
    have hx_nn : 0 ≤ x := hcut0.trans hx0
    have hpow : (1 + x) ^ (-J) ≤ (1 + x) ^ (-J₀) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    calc (1 + x) ^ (-J) * |u x|
        ≤ (1 + x) ^ (-J₀) * |u x| := mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
      _ ≤ sSup ((fun x => (1 + x) ^ (-J₀) * |u x|) '' Ici (cutPoint K₀ P₀)) :=
          le_csSup hbdT0 ⟨x, hx0, rfl⟩
  have hf_s : IsPrepFinite Ps J Ks u v :=
    ⟨⟨S₀, hS₀⟩, ⟨sSup ((fun x => (1 + x) ^ (-J₀) * |u x|) '' Ici (cutPoint K₀ P₀)), hT_pt⟩⟩
  refine ⟨hf_s, ?_⟩
  obtain ⟨hmu_s, hnu_le⟩ := norm_toLpOU_mono ha₀ ha_le hmu
  obtain ⟨hmv_s, hnv_le⟩ := norm_toLpOU_mono ha₀ ha_le hmv
  have hX : √(∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw as x) ≤
      √(∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a₀ x) := by
    rw [sqrt_int_sq_add_eq hmu_s hmv_s, sqrt_int_sq_add_eq hmu hmv]
    exact Real.sqrt_le_sqrt (add_le_add
      (pow_le_pow_left₀ (norm_nonneg _) hnu_le 2)
      (pow_le_pow_left₀ (norm_nonneg _) hnv_le 2))
  have hS_nn : 0 ≤ sSup ((fun x => |u x| + |v x|) '' Icc (0 : ℝ) 3) :=
    Real.sSup_nonneg fun _ ⟨_, _, hx⟩ => hx ▸ by positivity
  have hT_nn : 0 ≤ sSup ((fun x => (1 + x) ^ (-J₀) * |u x|) '' Ici (cutPoint K₀ P₀)) :=
    Real.sSup_nonneg fun _ ⟨x, hx, hxy⟩ => hxy ▸ mul_nonneg
      (Real.rpow_nonneg (by have : cutPoint K₀ P₀ ≤ x := hx; linarith) _) (abs_nonneg _)
  have hsqPs : √Ps ≤ 2 * √P₀ := by
    calc √Ps ≤ √(4 * P₀) := Real.sqrt_le_sqrt hP_near
      _ = √(2 ^ 2 * P₀) := by norm_num
      _ = 2 * √P₀ := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hPsH : Ps ^ H ≤ (4 : ℝ) ^ H * P₀ ^ H₀ := by
    calc Ps ^ H ≤ (4 * P₀) ^ H := Real.rpow_le_rpow hPs0.le hP_near hH
      _ = (4 : ℝ) ^ H * P₀ ^ H := Real.mul_rpow (by norm_num) hP₀0.le
      _ ≤ (4 : ℝ) ^ H * P₀ ^ H₀ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hP₀1 hH_le) (by positivity)
  have hle := prepNorm_le (a := as) (P := Ps) (H := H) (J := J) (Kc := Ks) hPs0.le hX
    (fun x hx => le_csSup hbdS ⟨x, hx, rfl⟩)
    (fun x hx => hT_pt x hx)
  unfold prepFnNorm prepNorm at hle ⊢
  unfold cutPoint at hle
  have hX0 : 0 ≤ √(∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a₀ x) := Real.sqrt_nonneg _
  have h1 : √Ps * √(∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a₀ x) ≤
      2 * (4 : ℝ) ^ H * (√P₀ * √(∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a₀ x)) := by
    have t1 : √Ps ≤ 2 * (4 : ℝ) ^ H * √P₀ := by nlinarith [Real.sqrt_nonneg P₀]
    nlinarith [mul_le_mul_of_nonneg_right t1 hX0]
  have h2 : sSup ((fun x => |u x| + |v x|) '' Icc (0 : ℝ) 3) ≤
      2 * (4 : ℝ) ^ H * sSup ((fun x => |u x| + |v x|) '' Icc (0 : ℝ) 3) := by nlinarith
  have h3 : Ps ^ H * sSup ((fun x => (1 + x) ^ (-J₀) * |u x|) '' Ici (cutPoint K₀ P₀)) ≤
      2 * (4 : ℝ) ^ H * (P₀ ^ H₀ * sSup ((fun x => (1 + x) ^ (-J₀) * |u x|) '' Ici (cutPoint K₀ P₀))) := by
    have t1 : Ps ^ H ≤ 2 * (4 : ℝ) ^ H * P₀ ^ H₀ := by
      have : 0 ≤ (4 : ℝ) ^ H * P₀ ^ H₀ := by positivity
      linarith
    have := mul_le_mul_of_nonneg_right t1 hT_nn
    linarith
  unfold cutPoint at h3
  linarith

/-- Two continuous complex functions on `Ici 0` that agree a.e. w.r.t. `ouMeasure a`
agree everywhere on `Ici 0`. -/
lemma eqOn_Ici_of_ae_ouMeasure {a : ℝ} {f g : ℝ → ℂ}
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (hae : f =ᵐ[ouMeasure a] g) : ∀ x ≥ (0 : ℝ), f x = g x := by
  have hae_vol : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), f x = g x :=
    (ouMeasure_ac a).ae_le hae
  have hIoi : EqOn f g (Ioi (0 : ℝ)) := by
    intro x hx
    have hnot : ∀ ε > 0, ∃ y ∈ Ioi (0 : ℝ), dist y x < ε ∧ f y = g y := by
      intro ε hε
      have hpos : volume.restrict (Ioi (0 : ℝ)) (Ioo (max 0 (x - ε)) (x + ε)) ≠ 0 := by
        rw [Measure.restrict_apply measurableSet_Ioo]
        have hsub : Ioo (max 0 (x - ε)) (x + ε) ⊆ Ioi (0 : ℝ) := fun t ht =>
          lt_of_le_of_lt (le_max_left _ _) ht.1
        rw [inter_eq_left.mpr hsub, Real.volume_Ioo]
        exact (ENNReal.ofReal_pos.mpr (by
          have : max 0 (x - ε) < x + ε := max_lt (by linarith [mem_Ioi.mp hx]) (by linarith)
          linarith)).ne'
      have hne : (Ioo (max 0 (x - ε)) (x + ε) ∩ {y | f y = g y}).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        have hsub2 : Ioo (max 0 (x - ε)) (x + ε) ⊆ {y | f y ≠ g y} := by
          intro y hy heq
          have : y ∈ Ioo (max 0 (x - ε)) (x + ε) ∩ {y | f y = g y} := ⟨hy, heq⟩
          rw [hempty] at this; exact this
        have hzero : volume.restrict (Ioi (0 : ℝ)) {y | f y ≠ g y} = 0 := hae_vol
        exact hpos (measure_mono_null hsub2 hzero)
      obtain ⟨y, hy1, hy2⟩ := hne
      refine ⟨y, lt_of_le_of_lt (le_max_left _ _) hy1.1, ?_, hy2⟩
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right (0 : ℝ) (x - ε), hy1.1], by linarith [hy1.2]⟩
    have hseq : ∀ n : ℕ, ∃ y ∈ Ioi (0 : ℝ), dist y x < 1 / ((n : ℝ) + 1) ∧ f y = g y :=
      fun n => hnot (1 / ((n : ℝ) + 1)) (by positivity)
    choose u hu_mem hu_dist hu_eq using hseq
    have htend : Tendsto u atTop (𝓝 x) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn => (hu_dist n).trans_le ?_⟩
      exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)).trans hN.le
    have hft : Tendsto (f ∘ u) atTop (𝓝 (f x)) :=
      ((hf x (mem_Ici.mpr (le_of_lt hx))).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u htend
          (Eventually.of_forall fun n => mem_Ici.mpr (le_of_lt (hu_mem n)))))
    have hgt : Tendsto (g ∘ u) atTop (𝓝 (g x)) :=
      ((hg x (mem_Ici.mpr (le_of_lt hx))).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u htend
          (Eventually.of_forall fun n => mem_Ici.mpr (le_of_lt (hu_mem n)))))
    exact tendsto_nhds_unique hft (hgt.congr fun n => (hu_eq n).symm)
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · have hcl : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by rw [closure_Ioi]; exact mem_Ici.mpr le_rfl
    have hne : (𝓝[Ioi (0 : ℝ)] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
    have hft : Tendsto f (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (f 0)) :=
      (hf 0 (mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hgt : Tendsto g (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (g 0)) :=
      (hg 0 (mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    exact tendsto_nhds_unique hft (hgt.congr' (eventually_nhdsWithin_of_forall fun y hy => (hIoi hy).symm))
  · exact hIoi hxpos

/-- Convert `R10.PreparedLow P₀ H₀ J₀ K₀ G (toX2 a₀ u v)` for continuous real `(u, v)` into
`IsPrepFinite` and `prepFnNorm` at a nearby profile `(as, Ps, H, J, Ks)`. -/
lemma isPrepFinite_and_prepFnNorm_of_preparedLow {a₀ as P₀ Ps H₀ H J₀ J K₀ Ks G : ℝ}
    (ha₀ : 0 < a₀) (ha_le : a₀ ≤ as) (hP₀1 : 1 ≤ P₀) (hP_le : P₀ ≤ Ps) (hP_near : Ps ≤ 4 * P₀)
    (hH : 0 ≤ H) (hH_le : H ≤ H₀) (hJ_le : J₀ ≤ J)
    (hcut0 : 0 ≤ cutPoint K₀ P₀) (hcut_le : cutPoint K₀ P₀ ≤ cutPoint Ks Ps)
    {u v : ℝ → ℝ} (hcu : ContinuousOn u (Ici 0)) (hcv : ContinuousOn v (Ici 0))
    (hmu : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a₀))
    (hmv : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a₀))
    (hpl : R10.PreparedLow P₀ H₀ J₀ K₀ G (toX2 a₀ u v)) :
    IsPrepFinite Ps J Ks u v ∧
    prepFnNorm as Ps H J Ks u v ≤ 10 * (4 : ℝ) ^ H * G := by
  have hP₀0 : 0 < P₀ := by linarith
  have hG0 : 0 ≤ G := by
    have h1 := norm_nonneg (toX2 a₀ u v).1
    have h2 := hpl.hnorm_fst
    have hs : 0 < √P₀ := Real.sqrt_pos.mpr hP₀0
    have := mul_nonneg (h1.trans h2) hs.le
    rwa [div_mul_cancel₀ _ hs.ne'] at this
  obtain ⟨gu, gv, hgu_c, hgv_c, hgu_ae, hgv_ae, hS_g, hT_g⟩ := hpl.exists_rep
  have hu_ae : (fun x => (u x : ℂ)) =ᵐ[ouMeasure a₀] gu :=
    (R10.toLpOU_coeFn_of_memLp hmu).symm.trans hgu_ae
  have hv_ae : (fun x => (v x : ℂ)) =ᵐ[ouMeasure a₀] gv :=
    (R10.toLpOU_coeFn_of_memLp hmv).symm.trans hgv_ae
  have hu_eq : ∀ x ≥ (0 : ℝ), (u x : ℂ) = gu x :=
    eqOn_Ici_of_ae_ouMeasure (Complex.continuous_ofReal.comp_continuousOn hcu) hgu_c hu_ae
  have hv_eq : ∀ x ≥ (0 : ℝ), (v x : ℂ) = gv x :=
    eqOn_Ici_of_ae_ouMeasure (Complex.continuous_ofReal.comp_continuousOn hcv) hgv_c hv_ae
  have hX0 : √(∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a₀ x) ≤ √2 * (G / √P₀) := by
    rw [sqrt_int_sq_add_eq hmu hmv]
    have h1 : ‖R10.toLpOU a₀ (fun x => (u x : ℂ))‖ ≤ G / √P₀ := hpl.hnorm_fst
    have h2 : ‖R10.toLpOU a₀ (fun x => (v x : ℂ))‖ ≤ G / √P₀ := hpl.hnorm_snd
    have hsq : ‖R10.toLpOU a₀ (fun x => (u x : ℂ))‖ ^ 2 + ‖R10.toLpOU a₀ (fun x => (v x : ℂ))‖ ^ 2 ≤
        2 * (G / √P₀) ^ 2 := by
      have q1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have q2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      linarith
    calc √(‖R10.toLpOU a₀ (fun x => (u x : ℂ))‖ ^ 2 + ‖R10.toLpOU a₀ (fun x => (v x : ℂ))‖ ^ 2)
        ≤ √(2 * (G / √P₀) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = √2 * (G / √P₀) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
  have hS0 : ∀ x ∈ Icc (0 : ℝ) 3, |u x| + |v x| ≤ 2 * G := fun x hx => by
    have h1 : |u x| = ‖gu x‖ := by rw [← hu_eq x hx.1, Complex.norm_real, Real.norm_eq_abs]
    have h2 : |v x| = ‖gv x‖ := by rw [← hv_eq x hx.1, Complex.norm_real, Real.norm_eq_abs]
    rw [h1, h2]
    linarith [(hS_g x hx).1, (hS_g x hx).2]
  have hT0 : ∀ x ≥ cutPoint K₀ P₀, (1 + x) ^ (-J₀) * |u x| ≤ G * P₀ ^ (-H₀) := fun x hx => by
    have hx_nn : 0 ≤ x := hcut0.trans hx
    have hxof : xof P₀ innerC0 (K₀ * Real.log P₀) ≤ x := by unfold xof; exact hx
    have h1 : |u x| ≤ G * P₀ ^ (-H₀) * (1 + x) ^ J₀ := by
      have h2 : |u x| = ‖gu x‖ := by rw [← hu_eq x hx_nn, Complex.norm_real, Real.norm_eq_abs]
      rw [h2]; exact hT_g x hx_nn hxof
    calc (1 + x) ^ (-J₀) * |u x|
        ≤ (1 + x) ^ (-J₀) * (G * P₀ ^ (-H₀) * (1 + x) ^ J₀) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by linarith) _)
      _ = G * P₀ ^ (-H₀) * ((1 + x) ^ (-J₀) * (1 + x) ^ J₀) := by ring
      _ = G * P₀ ^ (-H₀) := by
          rw [← Real.rpow_add (by linarith), neg_add_cancel, Real.rpow_zero, mul_one]
  have hprep0 := prepFnNorm_and_finite_of_parts (H := H₀) hP₀0.le hX0 hS0 hT0
  have hbound0 : prepFnNorm a₀ P₀ H₀ J₀ K₀ u v ≤ 5 * G := by
    refine hprep0.2.trans ?_
    have h1 : √P₀ * (√2 * (G / √P₀)) = √2 * G := by
      have hs : √P₀ ≠ 0 := (Real.sqrt_pos.mpr hP₀0).ne'
      field_simp [hs]
    have h2 : P₀ ^ H₀ * (G * P₀ ^ (-H₀)) = G := by
      rw [mul_comm G, ← mul_assoc, ← Real.rpow_add hP₀0, add_neg_cancel, Real.rpow_zero, one_mul]
    have hsq2 : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    rw [h1, h2]
    nlinarith
  have hmono := prepFnNorm_mono_profile ha₀ ha_le hP₀1 hP_le hP_near hH hH_le hJ_le hcut0 hcut_le
    hmu hmv hprep0.1
  refine ⟨hmono.1, hmono.2.trans ?_⟩
  have := mul_le_mul_of_nonneg_left hbound0 (by positivity : (0 : ℝ) ≤ 2 * (4 : ℝ) ^ H)
  linarith

/-- Measurability helper for a function defined via `ContinuousOn` on `Ici 0`. -/
lemma measurable_abs_comp_of_continuousOn {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) :
    Measurable (fun x : ℝ => g |x|) :=
  (continuousOn_univ.mp
    (hg.comp continuous_abs.continuousOn fun x _ => mem_Ici.mpr (abs_nonneg x))).measurable

/-- Measurability of `profF ν β` for large `β`. -/
lemma measurable_profF_of_contOn {ν β : ℝ}
    (hc : ContinuousOn (fun x => asmF canonK canonK' β ν (mZero canonK canonK' β ν) x) (Ici 0)) :
    Measurable (Dyn.profF ν β) :=
  measurable_abs_comp_of_continuousOn hc

/-- Measurability of `refFaU ν β` and `refFaV ν β` when `asmF'` and `asmW'` are continuous on `Ici 0`. -/
lemma measurable_refFa_of_contOn {ν β : ℝ}
    (hcf : ContinuousOn (fun x => asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x) (Ici 0))
    (hcw : ContinuousOn (fun x => asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) (Ici 0)) :
    Measurable (refFaU ν β) ∧ Measurable (refFaV ν β) := by
  have hm1 : Measurable (Dyn.profF' ν β) := by
    have e : Dyn.profF' ν β = fun x => if x ∈ Ici (0 : ℝ) then
        asmF' canonK canonK' β ν (mZero canonK canonK' β ν) |x|
      else -(asmF' canonK canonK' β ν (mZero canonK canonK' β ν) |x|) := by
      funext x
      unfold Dyn.profF'
      by_cases hx : 0 ≤ x
      · simp [hx, abs_of_nonneg hx]
      · simp [hx, abs_of_neg (lt_of_not_ge hx)]
    rw [e]
    exact Measurable.ite measurableSet_Ici (measurable_abs_comp_of_continuousOn hcf)
      (measurable_abs_comp_of_continuousOn hcf).neg
  have hm2 : Measurable (Dyn.profW' ν β) := by
    have e : Dyn.profW' ν β = fun x => if x ∈ Ici (0 : ℝ) then
        asmW' canonK canonK' β ν (mZero canonK canonK' β ν) |x|
      else -(asmW' canonK canonK' β ν (mZero canonK canonK' β ν) |x|) := by
      funext x
      unfold Dyn.profW'
      by_cases hx : 0 ≤ x
      · simp [hx, abs_of_nonneg hx]
      · simp [hx, abs_of_neg (lt_of_not_ge hx)]
    rw [e]
    exact Measurable.ite measurableSet_Ici (measurable_abs_comp_of_continuousOn hcw)
      (measurable_abs_comp_of_continuousOn hcw).neg
  exact ⟨(measurable_id.mul hm1).neg, ((measurable_id.mul hm2).neg).sub measurable_const⟩

/-- Measurability of `S.phiU j` and `S.phiV j` for every mode `j`. -/
lemma measurable_phi {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (j : ModeIdx) :
    Measurable (S.phiU j) ∧ Measurable (S.phiV j) := by
  have hfd := R10.pairFormDomain.of_ouDomain (S.phi j).2
  have hc1 : ContinuousOn (fun x => (ouRep D.ha (S.phi j : H2Space a).1 x).re) (Ici 0) :=
    Complex.continuous_re.comp_continuousOn (ouRep_spec D.ha hfd.1).1
  have hc2 : ContinuousOn (fun x => (ouRep D.ha (S.phi j : H2Space a).2 x).re) (Ici 0) :=
    Complex.continuous_re.comp_continuousOn (ouRep_spec D.ha hfd.2).1
  exact ⟨measurable_abs_comp_of_continuousOn hc1, measurable_abs_comp_of_continuousOn hc2⟩

/-- Continuity of `S.phiU j` and `S.phiV j` on `Ici 0`. -/
lemma continuousOn_phi {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (j : ModeIdx) :
    ContinuousOn (S.phiU j) (Ici 0) ∧ ContinuousOn (S.phiV j) (Ici 0) := by
  have hfd := R10.pairFormDomain.of_ouDomain (S.phi j).2
  exact ⟨(Complex.continuous_re.comp_continuousOn (ouRep_spec D.ha hfd.1).1).congr
      fun x hx => by unfold FiveModeData.phiU; rw [abs_of_nonneg (mem_Ici.mp hx)]; rfl,
    (Complex.continuous_re.comp_continuousOn (ouRep_spec D.ha hfd.2).1).congr
      fun x hx => by unfold FiveModeData.phiV; rw [abs_of_nonneg (mem_Ici.mp hx)]; rfl⟩

/-- Measurability of `dilOp u` for any `u : ℝ → ℝ`. -/
lemma measurable_dilOp (u : ℝ → ℝ) : Measurable (dilOp u) :=
  (measurable_id.mul (measurable_deriv u)).neg

/-- `dilOp u` belongs to `L²(ouMeasure a)` whenever `u` is a classical Neumann function (`a > 0`). -/
lemma dilOp_memLp_of_classical {a : ℝ} (ha : 0 < a) {u u₁ u₂ : ℝ → ℝ}
    (hu : ClassicalNeumann u u₁ u₂) :
    MemLp (fun x => (dilOp u x : ℂ)) 2 (ouMeasure a) := by
  obtain ⟨C, k, hC⟩ := hu.growth
  have hC0 : 0 ≤ C := by
    have h0 := (hC 1 zero_lt_one).1
    have h1 : (0 : ℝ) < (1 + (1 : ℝ)) ^ k := by positivity
    nlinarith [abs_nonneg (u 1)]
  have hpoly : IntegrableOn (fun x : ℝ => (1 + x) ^ (2 * (k + 1) : ℝ) * gw a x) (Ioi 0) :=
    integrableOn_poly_gw' (by positivity) ha
  refine memLp_ouMeasure_of_gw (measurable_dilOp u).aestronglyMeasurable ?_
  refine Integrable.mono' (hpoly.const_mul (C ^ 2))
    (((measurable_dilOp u).pow_const 2).mul (continuous_gw a).measurable).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := mem_Ioi.mp hx
  have hd : deriv u x = u₁ x := (ClassicalNeumann.deriv_eq hu hx0).1
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
  have h1 : |dilOp u x| ≤ C * (1 + x) ^ (k + 1) := by
    unfold dilOp; rw [hd, abs_neg, abs_mul, abs_of_pos hx0]
    have h2 : |u₁ x| ≤ C * (1 + x) ^ k := (hC x hx0).2.1
    calc x * |u₁ x| ≤ (1 + x) * (C * (1 + x) ^ k) :=
          mul_le_mul (by linarith) h2 (abs_nonneg _) (by linarith)
      _ = C * (1 + x) ^ (k + 1) := by rw [pow_succ]; ring
  have hsq : dilOp u x ^ 2 ≤ C ^ 2 * (1 + x) ^ (2 * (k + 1) : ℝ) := by
    rw [← sq_abs]
    calc |dilOp u x| ^ 2 ≤ (C * (1 + x) ^ (k + 1)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = C ^ 2 * ((1 + x) ^ (k + 1)) ^ 2 := mul_pow _ _ _
      _ = C ^ 2 * (1 + x) ^ (2 * ((k : ℝ) + 1)) := by
          have hexp : (((k + 1) * 2 : ℕ) : ℝ) = 2 * ((k : ℝ) + 1) := by push_cast; ring
          rw [← pow_mul, ← Real.rpow_natCast (1 + x), hexp]
  calc dilOp u x ^ 2 * gw a x ≤ (C ^ 2 * (1 + x) ^ (2 * (k + 1) : ℝ)) * gw a x :=
        mul_le_mul_of_nonneg_right hsq (gw_pos a x).le
    _ = C ^ 2 * ((1 + x) ^ (2 * (k + 1) : ℝ) * gw a x) := by ring

/-- For every eigen-column `S.phi j`, `dilOp (S.phiU j)` and `dilOp (S.phiV j)` are continuous
on `[0, ∞)` and agree with `-x * ouRepD` on `[0, ∞)`. -/
lemma dilOp_phi_eq_ouRepD {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (j : ModeIdx) :
    let Du : ℝ → ℂ := fun x => -((x : ℂ) * ouRepD D.ha (S.phi j : H2Space a).1 x)
    let Dv : ℝ → ℂ := fun x => -((x : ℂ) * ouRepD D.ha (S.phi j : H2Space a).2 x)
    (∀ x ≥ (0 : ℝ), ((dilOp (S.phiU j) x : ℝ) : ℂ) = Du x ∧
      ((dilOp (S.phiV j) x : ℝ) : ℂ) = Dv x) ∧
    ContinuousOn (dilOp (S.phiU j)) (Ici 0) ∧
    ContinuousOn (dilOp (S.phiV j)) (Ici 0) := by
  obtain ⟨p1, p2⟩ := Submodule.mem_prod.mp (S.phi j).2
  have hkey : ∀ (u : ouDomain D.ha) (f : ℝ → ℝ),
      (∀ x ≥ (0 : ℝ), ouRep D.ha (u : HSpace a) x = (f x : ℂ)) →
      (∀ x ≥ (0 : ℝ), ((dilOp f x : ℝ) : ℂ) = -((x : ℂ) * ouRepD D.ha (u : HSpace a) x)) ∧
      ContinuousOn (dilOp f) (Ici 0) := by
    intro u f hf
    have hd := ouRep_domain D.ha u
    have hpt : ∀ x ≥ (0 : ℝ), ((dilOp f x : ℝ) : ℂ) = -((x : ℂ) * ouRepD D.ha (u : HSpace a) x) := by
      intro x hx
      rcases eq_or_lt_of_le hx with rfl | hxpos
      · simp [dilOp]
      · have hderC : HasDerivAt (ouRep D.ha (u : HSpace a)) (ouRepD D.ha (u : HSpace a) x) x :=
          hd.2.2.1 x hxpos
        have hder_eq : HasDerivAt (fun t : ℝ => (f t : ℂ)) (ouRepD D.ha (u : HSpace a) x) x :=
          hderC.congr_of_eventuallyEq ((eventually_gt_nhds hxpos).mono fun t ht => (hf t ht.le).symm)
        have hre : HasDerivAt f (ouRepD D.ha (u : HSpace a) x).re x := by
          have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hder_eq
          exact h1.congr_of_eventuallyEq (Eventually.of_forall fun t => Complex.ofReal_re (f t))
        have him : HasDerivAt (fun _ : ℝ => (0 : ℝ)) (ouRepD D.ha (u : HSpace a) x).im x := by
          have h1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hder_eq
          exact h1.congr_of_eventuallyEq (Eventually.of_forall fun t => Complex.ofReal_im (f t))
        have him0 : (ouRepD D.ha (u : HSpace a) x).im = 0 :=
          him.unique (hasDerivAt_const x (0 : ℝ))
        have hd_real : ((deriv f x : ℝ) : ℂ) = ouRepD D.ha (u : HSpace a) x := by
          rw [hre.deriv]
          exact Complex.ext rfl (by simp [him0])
        unfold dilOp
        push_cast
        rw [hd_real]
    refine ⟨hpt, ?_⟩
    have hc : ContinuousOn (fun x : ℝ => (-((x : ℂ) * ouRepD D.ha (u : HSpace a) x)).re) (Ici 0) :=
      Complex.continuous_re.comp_continuousOn ((Complex.continuous_ofReal.continuousOn.mul hd.1).neg)
    exact hc.congr fun x hx => by
      have h := congrArg Complex.re (hpt x (mem_Ici.mp hx))
      simpa only [Complex.ofReal_re] using h
  have k1 := hkey ⟨(S.phi j : H2Space a).1, p1⟩ (S.phiU j) (fun x hx => (ouRep_phi S j hx).1)
  have k2 := hkey ⟨(S.phi j : H2Space a).2, p2⟩ (S.phiV j) (fun x hx => (ouRep_phi S j hx).2)
  exact ⟨fun x hx => ⟨k1.1 x hx, k2.1 x hx⟩, k1.2, k2.2⟩

/-- Exact identity `S.ellCLM (toX2 a u v) = (pinFnAt wPin ν β u v : ℂ)` when `v ∈ L²(ouMeasure a)`. -/
lemma ellCLM_toX2_eq_pinFnAt {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D) {u v : ℝ → ℝ}
    (hv : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a)) :
    S.ellCLM (toX2 a u v) = (pinFnAt wPin ν β u v : ℂ) := by
  unfold FiveModeData.ellCLM R10.pinCLM R10.pinRawCLM pinFnAt pinRaw toX2 R10.toLpOU
  simp only [dite_eq_left, hv, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', innerSL_apply_apply, smul_eq_mul]
  rw [L2.inner_def]
  have h1 : (fun x => inner ℂ (((R10.memLp_pinWeight a S.hP_pos S.hwPin.1.continuous S.hwPin.2.1).toLp
      (R10.pinWeight a wPin (refP ν β)) : HSpace a) x) ((hv.toLp (fun x => (v x : ℂ)) : HSpace a) x))
      =ᵐ[ouMeasure a]
      fun x => starRingEnd ℂ (R10.pinWeight a wPin (refP ν β) x) * (v x : ℂ) := by
    filter_upwards [(R10.memLp_pinWeight a S.hP_pos S.hwPin.1.continuous S.hwPin.2.1).coeFn_toLp,
      hv.coeFn_toLp] with x h1 h2
    rw [h1, h2, RCLike.inner_apply']
  rw [integral_congr_ae h1, integral_ouMeasure a]
  have h2 : (∫ x in Ioi (0 : ℝ), ouW a x • (starRingEnd ℂ (R10.pinWeight a wPin (refP ν β) x) * (v x : ℂ))) =
      ((∫ x in Ioi (0 : ℝ), wPin (innerC0 + refP ν β * (x - 1)) * v x : ℝ) : ℂ) := by
    have hfun : (fun x => ouW a x • (starRingEnd ℂ (R10.pinWeight a wPin (refP ν β) x) * (v x : ℂ))) =
        fun x => ((wPin (innerC0 + refP ν β * (x - 1)) * v x : ℝ) : ℂ) := by
      funext x
      simp only [R10.pinWeight, Complex.conj_ofReal, Complex.real_smul]
      have hne : (ouW a x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ouW_pos a x).ne'
      push_cast; field_simp
    rw [hfun]
    exact integral_ofReal (μ := volume.restrict (Ioi (0 : ℝ)))
  rw [h2]; push_cast; ring

/-- `pinFnAt wPin ν β (refFaU ν β) (refFaV ν β) = 1` whenever `pinNormDenom ≠ 0`. -/
lemma pinFnAt_refFa_eq_one_of_ne_zero {ν β : ℝ} {wPin : ℝ → ℝ}
    (hd : R10.pinNormDenom wPin (refP ν β) (profW' ν β) ≠ 0) :
    pinFnAt wPin ν β (refFaU ν β) (refFaV ν β) = 1 := by
  unfold pinFnAt R10.pinNormDenom
  exact div_self hd

/-- `R10.pinX`, `S.ellCLM`, and `pinFnAt` on `S.phi j` all equal `S.pinCoeff j`. -/
lemma pinX_and_ellCLM_phi_eq {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D) (j : ModeIdx) :
    R10.pinX D.ha wPin (refP ν β) (profW' ν β) (S.phi j : H2Space a) = (S.pinCoeff j : ℂ) ∧
    S.ellCLM (S.phi j : H2Space a) = (S.pinCoeff j : ℂ) ∧
    pinFnAt wPin ν β (S.phiU j) (S.phiV j) = S.pinCoeff j := by
  have hphi := phi_eq_toX2 S j
  have hfd := R10.pairFormDomain.of_ouDomain (S.phi j).2
  have hv_mem : MemLp (fun x => (S.phiV j x : ℂ)) 2 (ouMeasure a) := by
    refine (memLp_congr_ae ?_).mp (Lp.memLp (S.phi j : H2Space a).2)
    filter_upwards [(ouRep_spec D.ha hfd.2).2.1, CentralCol.ae_pos_ouMeasure a] with x h1 h2
    rw [h1, (ouRep_phi S j h2.le).2]
  have h1 : R10.pinX D.ha wPin (refP ν β) (profW' ν β) (S.phi j : H2Space a) = S.ellCLM (S.phi j : H2Space a) :=
    R10.pinX_eq_pinCLM S.hP_pos S.hwPin.1.continuous S.hwPin.2.1 hfd.2
  have h2 : S.ellCLM (S.phi j : H2Space a) = (pinFnAt wPin ν β (S.phiU j) (S.phiV j) : ℂ) := by
    rw [hphi]; exact ellCLM_toX2_eq_pinFnAt S hv_mem
  have h3 : S.pinCoeff j = pinFnAt wPin ν β (S.phiU j) (S.phiV j) := by
    unfold FiveModeData.pinCoeff
    rw [h1, h2, Complex.ofReal_re]
  exact ⟨by rw [h1, h2, h3], by rw [h2, h3], h3.symm⟩

/-- Nearby increment bound on `refP`: `|refP ν β - refP ν β₀| ≤ 6 * refP ν β₀ * log (β / β₀)`
for `β₁ ≤ β₀ ≤ β` with `refA ν β - refA ν β₀ ≤ 1`. -/
lemma abs_refP_sub_le :
    ∃ β₁ : ℝ, 1 ≤ β₁ ∧
      ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ β₀ β : ℝ, β₁ ≤ β₀ → β₀ ≤ β →
        refA ν β - refA ν β₀ ≤ 1 →
        |refP ν β - refP ν β₀| ≤ 6 * refP ν β₀ * Real.log (β / β₀) := by
  obtain ⟨βs, hβs1, hsc⟩ := scale_monotone_and_near
  refine ⟨βs, hβs1.le, fun ν hν β₀ β hβ₀ hβ0s hnear => ?_⟩
  have h := hsc ν hν β₀ β hβ₀ hβ0s
  have hδ0 : 0 ≤ Real.log (β / β₀) := h.2.1.1
  have hPle : refP ν β₀ ≤ refP ν β := h.2.1.2.2.1
  have hPsub : refP ν β - refP ν β₀ ≤ 3 * refP ν β * Real.log (β / β₀) := h.2.1.2.2.2.2.2.1
  have hP2 : refP ν β ≤ 2 * refP ν β₀ := (h.2.2 hnear).2.1
  rw [abs_of_nonneg (sub_nonneg.mpr hPle)]
  nlinarith

/-- If a classical Neumann pair `(u, v)` satisfies `D₀.linOp ⟨toX2 a₀ u v, _⟩ = toX2 a₀ wu wv`,
then at any `as ≥ a₀` with `wu, wv ∈ L²(ouMeasure a₀)`, the pointwise `β₀`-operator equals
`toX2 as wu wv` in `H2Space as`. -/
lemma linOpPt_toX2_eq_of_linOp {ν β₀ β : ℝ}
    {D₀ : ProfileCoupledData ν β₀ (refA ν β₀)}
    (ha_le : refA ν β₀ ≤ refA ν β)
    {u u₁ u₂ v v₁ v₂ wu wv : ℝ → ℝ}
    (hu : ClassicalNeumann u u₁ u₂) (hv : ClassicalNeumann v v₁ v₂)
    (hm_wu0 : MemLp (fun x => (wu x : ℂ)) 2 (ouMeasure (refA ν β₀)))
    (hm_wv0 : MemLp (fun x => (wv x : ℂ)) 2 (ouMeasure (refA ν β₀)))
    (hdom0 : toX2 (refA ν β₀) u v ∈ (ouDomain D₀.ha).prod (ouDomain D₀.ha))
    (heq0 : D₀.linOp ⟨toX2 (refA ν β₀) u v, hdom0⟩ = toX2 (refA ν β₀) wu wv) :
    MemLp (fun x => (linOpPtU ν β₀ u v x : ℂ)) 2 (ouMeasure (refA ν β)) ∧
    MemLp (fun x => (linOpPtV ν β₀ u v x : ℂ)) 2 (ouMeasure (refA ν β)) ∧
    toX2 (refA ν β) (linOpPtU ν β₀ u v) (linOpPtV ν β₀ u v) = toX2 (refA ν β) wu wv := by
  obtain ⟨hm_ptU0, hm_ptV0, hdom0', hpt0⟩ := Exact.linOp_classical D₀ hu hv
  have hlin_eq : toX2 (refA ν β₀) (linOpPtU ν β₀ u v) (linOpPtV ν β₀ u v) =
      toX2 (refA ν β₀) wu wv := by
    have hs : (⟨toX2 (refA ν β₀) u v, hdom0'⟩ : (ouDomain D₀.ha).prod (ouDomain D₀.ha)) =
        ⟨toX2 (refA ν β₀) u v, hdom0⟩ := rfl
    rw [← hpt0, hs, heq0]
  have haeU0 : (fun x => (linOpPtU ν β₀ u v x : ℂ)) =ᵐ[ouMeasure (refA ν β₀)] (fun x => (wu x : ℂ)) := by
    have h := congrArg Prod.fst hlin_eq
    dsimp only [toX2] at h
    have h1 := R10.toLpOU_coeFn_of_memLp hm_ptU0
    have h2 := R10.toLpOU_coeFn_of_memLp hm_wu0
    exact (h1.symm.trans (by rw [h])).trans h2
  have haeV0 : (fun x => (linOpPtV ν β₀ u v x : ℂ)) =ᵐ[ouMeasure (refA ν β₀)] (fun x => (wv x : ℂ)) := by
    have h := congrArg Prod.snd hlin_eq
    dsimp only [toX2] at h
    have h1 := R10.toLpOU_coeFn_of_memLp hm_ptV0
    have h2 := R10.toLpOU_coeFn_of_memLp hm_wv0
    exact (h1.symm.trans (by rw [h])).trans h2
  have haeUs : (fun x => (linOpPtU ν β₀ u v x : ℂ)) =ᵐ[ouMeasure (refA ν β)] (fun x => (wu x : ℂ)) :=
    (ouMeasure_ac' (refA ν β)).ae_le ((ouMeasure_ac (refA ν β₀)).ae_le haeU0)
  have haeVs : (fun x => (linOpPtV ν β₀ u v x : ℂ)) =ᵐ[ouMeasure (refA ν β)] (fun x => (wv x : ℂ)) :=
    (ouMeasure_ac' (refA ν β)).ae_le ((ouMeasure_ac (refA ν β₀)).ae_le haeV0)
  have hm_ptUs := (norm_toLpOU_mono D₀.ha ha_le hm_ptU0).1
  have hm_ptVs := (norm_toLpOU_mono D₀.ha ha_le hm_ptV0).1
  have hm_wus := (norm_toLpOU_mono D₀.ha ha_le hm_wu0).1
  have hm_wvs := (norm_toLpOU_mono D₀.ha ha_le hm_wv0).1
  refine ⟨hm_ptUs, hm_ptVs, Prod.ext ?_ ?_⟩
  · dsimp only [toX2]
    refine Lp.ext ?_
    filter_upwards [R10.toLpOU_coeFn_of_memLp hm_ptUs, R10.toLpOU_coeFn_of_memLp hm_wus, haeUs] with x h1 h2 h3
    rw [h1, h2, h3]
  · dsimp only [toX2]
    refine Lp.ext ?_
    filter_upwards [R10.toLpOU_coeFn_of_memLp hm_ptVs, R10.toLpOU_coeFn_of_memLp hm_wvs, haeVs] with x h1 h2 h3
    rw [h1, h2, h3]

/-- Exact integral representation of `‖D.prof.SE.op (toLpOU a u)‖`. -/
lemma norm_SE_op_eq_sqrt_int {ν β : ℝ} (D : ProfileCoupledData ν β (refA ν β)) {u : ℝ → ℝ}
    (hmu : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure (refA ν β))) :
    ‖(D.prof.SE.op : HSpace (refA ν β) →L[ℂ] HSpace (refA ν β))
        (R10.toLpOU (refA ν β) (fun x => (u x : ℂ)))‖ =
      √(∫ x in Ioi (0 : ℝ), Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) *
        u x ^ 2 * gw (refA ν β) x) := by
  let w : HSpace (refA ν β) := D.prof.SE.op (R10.toLpOU (refA ν β) (fun x => (u x : ℂ)))
  have hw_eq : R10.toLpOU (refA ν β) (w : ℝ → ℂ) = w :=
    Lp.ext (R10.toLpOU_coeFn_of_memLp (Lp.memLp w))
  have h1 := (EnergyDom.norm_sq_int (Lp.memLp w)).2
  rw [hw_eq] at h1
  have h2 : ∫ x in Ioi (0 : ℝ), ‖(w : ℝ → ℂ) x‖ ^ 2 * gw (refA ν β) x =
      ∫ x in Ioi (0 : ℝ), Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) *
        u x ^ 2 * gw (refA ν β) x := by
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    have hae : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))),
        (w : ℝ → ℂ) x = (D.prof.SE.f x : ℂ) * (R10.toLpOU (refA ν β) (fun x => (u x : ℂ)) : ℝ → ℂ) x ∧
        (R10.toLpOU (refA ν β) (fun x => (u x : ℂ)) : ℝ → ℂ) x = (u x : ℂ) :=
      (ouMeasure_ac (refA ν β)).ae_le
        ((D.prof.SE.op_ae (R10.toLpOU (refA ν β) (fun x => (u x : ℂ)))).and
          (R10.toLpOU_coeFn_of_memLp hmu))
    rw [ae_restrict_iff' measurableSet_Ioi] at hae
    filter_upwards [hae] with x hx_imp hx
    obtain ⟨q1, q2⟩ := hx_imp hx
    have hxpos : (0 : ℝ) < x := hx
    rw [q1, q2]
    have hEf : D.prof.SE.f x = √(Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x)) := by
      show √(D.prof.E x) = _
      rw [(Exact.prof_eval D hxpos).1]
      unfold profEvalE profW
      rw [abs_of_pos hxpos]
    rw [hEf, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (Real.exp_pos _).le, sq_abs]
  rw [h2] at h1
  rw [← h1, Real.sqrt_sq (norm_nonneg _)]

/-- Wrapped `ReactBridgeNear.reactbridge_near_family` (at `H = 1`, `K_H = 4000`) for `hReactFn`. -/
theorem hReact_bound_of_near :
    ∃ (C₀ β₁ : ℝ), 0 ≤ C₀ ∧ 1 ≤ β₁ ∧
      ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ β₀ β : ℝ, β₁ ≤ β₀ → β₀ ≤ β →
        refA ν β - refA ν β₀ ≤ 1 →
        ∀ (u v : ℝ → ℝ), Measurable u → Measurable v →
          IntegrableOn (fun x => u x ^ 2 * gw (refA ν β₀ / 2) x) (Ioi 0) →
          IntegrableOn (fun x => v x ^ 2 * gw (refA ν β₀ / 2) x) (Ioi 0) →
          ∀ S : ℝ, 0 ≤ S →
            (∀ x ∈ Icc (0 : ℝ) 2, |v x| ≤ S) →
            MemLp (fun x => (hReactFn ν β₀ β u v x : ℂ)) 2 (ouMeasure (refA ν β)) ∧
            ‖R10.toLpOU (refA ν β) (fun x => (hReactFn ν β₀ β u v x : ℂ))‖ ≤
              C₀ * refA ν β ^ 3 * Real.log (β / β₀) *
                Real.exp (2000 * refP ν β * Real.log (β / β₀)) *
                (S + √(∫ x in Ioi (0 : ℝ), Real.exp (asmW canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x) *
                    u x ^ 2 * gw (refA ν β₀) x) +
                  (refP ν β₀)⁻¹ *
                    √((∫ x in Ioi (0 : ℝ), u x ^ 2 * gw (refA ν β₀ / 2) x) +
                      ∫ x in Ioi (0 : ℝ), v x ^ 2 * gw (refA ν β₀ / 2) x)) := by
  obtain ⟨C₀, hC₀, βR, hβR1, hRB⟩ := reactbridge_near_family canonColdFamily (H := 1) one_pos
  obtain ⟨βC, hCF⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨βcont, hCont⟩ := near_continuousOn canonColdFamily
  obtain ⟨βs, hβs1, hsc⟩ := scale_monotone_and_near
  obtain ⟨P_lim, -, hPlim⟩ := exists_log_pow_le (8000 : ℝ) 1
  refine ⟨C₀, max (max (max βR βC) βcont) (max βs (max P_lim 10)), hC₀,
    le_trans hβR1 (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)),
    fun ν hν β₀ β hβ₀ hβ0s hnear u v hu hv hIu hIv S hS0 hS => ?_⟩
  have hL := (le_max_left _ _).trans hβ₀
  have hR := (le_max_right _ _).trans hβ₀
  have bR0 : βR ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have bRs : βR ≤ β := bR0.trans hβ0s
  have bC0 : βC ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have bK0 : βcont ≤ β₀ := (le_max_right _ _).trans hL
  have bs0 : βs ≤ β₀ := (le_max_left _ _).trans hR
  have bP0 : max P_lim 10 ≤ β₀ := (le_max_right _ _).trans hR
  have hsc0 := hsc ν hν β₀ β bs0 hβ0s
  have Fc0 := hCF β₀ bC0 ν hν
  have hP₀_ge : max P_lim 10 ≤ refP ν β₀ := bP0.trans Fc0.hPβ
  have hP₀8 : 10 ^ 8 ≤ refP ν β₀ := hsc0.1.2.1
  have hP₀0 : 0 < refP ν β₀ := by linarith
  have hβ₀_pos : 0 < β₀ := by linarith [Fc0.hβ]
  have hβ_pos : 0 < β := lt_of_lt_of_le hβ₀_pos hβ0s
  have hdiff_abs : |famA canonK canonK' ν β - famA canonK canonK' ν β₀| ≤ 1 := by
    change |refA ν β - refA ν β₀| ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr hsc0.2.1.2.1)]
    exact hnear
  have hstrip2 : ∀ x, 0 ≤ x →
      |innerC0 + Pstar (famA canonK canonK' ν β₀) * (x - 1)| ≤
        800 * ((1 : ℝ) + 4) * Real.log (Pstar (famA canonK canonK' ν β₀)) →
      |v x| ≤ S := by
    intro x hx hη
    refine hS x ⟨hx, ?_⟩
    have h1 := (abs_le.mp hη).2
    have hlog := hPlim (refP ν β₀) ((le_max_left _ _).trans hP₀_ge)
    rw [pow_one] at hlog
    have hc0 : -(5 / 4 : ℝ) ≤ innerC0 := by linarith [innerC0_bounds.1]
    have h1' : refP ν β₀ * (x - 1) ≤ 4000 * Real.log (refP ν β₀) - innerC0 := by
      change innerC0 + refP ν β₀ * (x - 1) ≤ 800 * (1 + 4) * Real.log (refP ν β₀) at h1
      linarith
    have h2 : refP ν β₀ * (x - 1) ≤ refP ν β₀ * 1 := by linarith
    nlinarith
  obtain ⟨hInt, hBd⟩ := hRB ν hν β β₀ bRs bR0 hdiff_abs u v hu hv hIu hIv S hS0 hstrip2
  have hm_real : Measurable (hReactFn ν β₀ β u v) := by
    unfold hReactFn profEvalE profF profW
    obtain ⟨hcW0, hcF0⟩ := hCont β₀ bK0 ν hν
    obtain ⟨hcWs, hcFs⟩ := hCont β (bK0.trans hβ0s) ν hν
    have mW0 := measurable_abs_comp_of_continuousOn hcW0
    have mWs := measurable_abs_comp_of_continuousOn hcWs
    have mF0 := measurable_abs_comp_of_continuousOn hcF0
    have mFs := measurable_abs_comp_of_continuousOn hcFs
    exact (Real.continuous_sqrt.measurable.comp (Real.continuous_exp.measurable.comp mWs)).inv.mul
      (((Real.continuous_exp.measurable.comp mW0).sub (Real.continuous_exp.measurable.comp mWs)).mul hu |>.add
        ((((Real.continuous_exp.measurable.comp mW0).mul mF0).sub
          ((Real.continuous_exp.measurable.comp mWs).mul mFs)).mul hv))
  have hInt_eq : IntegrableOn (fun x => hReactFn ν β₀ β u v x ^ 2 * gw (refA ν β) x) (Ioi 0) :=
    hInt.congr_fun (fun x hx => by rw [hReactFn_eq_near hx]; rfl) measurableSet_Ioi
  have hmem : MemLp (fun x => (hReactFn ν β₀ β u v x : ℂ)) 2 (ouMeasure (refA ν β)) :=
    memLp_ouMeasure_of_gw hm_real.aestronglyMeasurable hInt_eq
  refine ⟨hmem, ?_⟩
  rw [Exact.norm_toLpOU_real hmem]
  have hint_congr : ∫ x in Ioi (0 : ℝ), hReactFn ν β₀ β u v x ^ 2 * gw (refA ν β) x =
      ∫ x in Ioi (0 : ℝ),
        ((√(Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x)))⁻¹ *
          ((Real.exp (asmW canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x) -
              Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x)) * u x +
            (Real.exp (asmW canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x) *
                asmF canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x -
              Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) *
                asmF canonK canonK' β ν (mZero canonK canonK' β ν) x) * v x)) ^ 2 *
          gw (refA ν β) x :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx => by rw [hReactFn_eq_near hx]
  rw [hint_congr]
  have hlog_eq : |Real.log β₀ - Real.log β| = Real.log (β / β₀) := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hβ₀_pos hβ0s)),
      ← Real.log_div hβ_pos.ne' hβ₀_pos.ne']
  have hrpow : (Pstar (famA canonK canonK' ν β₀)) ^ (-(1 : ℝ)) = (refP ν β₀)⁻¹ := by
    rw [Real.rpow_neg_one]; rfl
  rw [hlog_eq, hrpow] at hBd
  exact hBd

/-- For any `B ≥ 0` and large `β`, the hot cut `aR β (mZero β) + 20 B log P / P` is bounded by
`cutPoint (20 * B + 6) P`. -/
lemma hot_cut_le_cutPoint :
    ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ B : ℝ, 0 ≤ B →
      aR β (mZero canonK canonK' β ν) +
          20 * B * Real.log (refP ν β) / refP ν β ≤
        cutPoint (20 * B + 6) (refP ν β) := by
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βA, hA⟩ := asm_facts canonColdFamily
  obtain ⟨βC, hCF⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  refine ⟨max (max βZ βA) βC, fun β hβ ν hν B hB => ?_⟩
  obtain ⟨hy, hy0⟩ := hZ β (((le_max_left _ _).trans (le_max_left _ _)).trans hβ) ν hν
  have F := hA β (((le_max_right _ _).trans (le_max_left _ _)).trans hβ) ν hν _ hy hy0
  have Fc := hCF β ((le_max_right _ _).trans hβ) ν hν
  have hP0 : 0 < refP ν β := F.Pb_pos
  have hβ0 : 0 < β := F.hβ
  have hPβ : β ≤ refP ν β := Fc.hPβ
  have hlogβP : Real.log β ≤ Real.log (refP ν β) := Real.log_le_log hβ0 hPβ
  have hR := F.hηR
  have hRe : aR β (mZero canonK canonK' β ν) = 1 + (6 * Real.log β - innerC0) / refP ν β := by
    change innerC0 + refP ν β * (aR β (mZero canonK canonK' β ν) - 1) = 6 * Real.log β at hR
    field_simp [hP0.ne']; linarith
  unfold cutPoint
  rw [hRe, add_assoc]
  have h1 : (6 * Real.log β - innerC0) / refP ν β + 20 * B * Real.log (refP ν β) / refP ν β =
      (6 * Real.log β - innerC0 + 20 * B * Real.log (refP ν β)) / refP ν β := by ring
  rw [h1]
  have h2 : 6 * Real.log β - innerC0 + 20 * B * Real.log (refP ν β) ≤
      (20 * B + 6) * Real.log (refP ν β) - innerC0 := by linarith
  linarith [div_le_div_of_nonneg_right h2 hP0.le]

/-! ### Section 2: Prepared bounds for scaling & base-fuel columns in the nearby regime -/

set_option maxHeartbeats 2400000 in
/-- Nearby-regime prepared bounds (`IsPrepFinite` + `prepFnNorm` + `X²`) for `F0`, `E₁₁ F0`, `D F0`,
`F⁰_s`, `F⁰_s - F⁰₀`, and `Fs - F0` at ANY `C : CutsData` (no `Kstar ≤ C.Kin` needed!). -/
theorem Fa_and_F0_prep_near {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (C : CutsData) :
    ∃ (C_Fa : ℝ) (β₁ : ℝ), 1 ≤ C_Fa ∧ 2 ≤ β₁ ∧
      ∀ β₀ β : ℝ, β₁ ≤ β₀ → β₀ ≤ β →
        refA ν β - refA ν β₀ ≤ 1 →
        let a₀ := refA ν β₀
        let P₀ := refP ν β₀
        let as := refA ν β
        let Ps := refP ν β
        let δ := Real.log (β / β₀)
        -- (1) `F0 = (refFaU β₀, refFaV β₀)`
        (IsPrepFinite Ps C.Jsp C.Kout (refFaU ν β₀) (refFaV ν β₀) ∧
         prepFnNorm as Ps C.H C.Jsp C.Kout (refFaU ν β₀) (refFaV ν β₀) ≤ C_Fa * P₀ ^ 2) ∧
        -- (2) `E₁₁ F0 = (refFaU β₀, 0)`
        (IsPrepFinite Ps C.Jsp C.Kout (refFaU ν β₀) (fun _ => 0) ∧
         prepFnNorm as Ps C.H C.Jsp C.Kout (refFaU ν β₀) (fun _ => 0) ≤ C_Fa * P₀ ^ 2) ∧
        -- (3) `D F0 = (dilOp (refFaU β₀), dilOp (refFaV β₀))`
        (IsPrepFinite Ps C.Jsp C.Kout (dilOp (refFaU ν β₀)) (dilOp (refFaV ν β₀)) ∧
         prepFnNorm as Ps C.H C.Jsp C.Kout (dilOp (refFaU ν β₀)) (dilOp (refFaV ν β₀)) ≤
           C_Fa * a₀ ^ 8 * P₀ ^ 2) ∧
        -- (4) `F⁰_s = (profF β, 0)`
        (IsPrepFinite Ps C.Jsp C.Kout (Dyn.profF ν β) (fun _ => 0) ∧
         prepFnNorm as Ps C.H C.Jsp C.Kout (Dyn.profF ν β) (fun _ => 0) ≤
           C_Fa * a₀ * P₀ ^ 2) ∧
        -- (5) `F⁰_s - F⁰₀ = (profF β - profF β₀, 0)`
        (IsPrepFinite Ps C.Jsp C.Kout (fun x => Dyn.profF ν β x - Dyn.profF ν β₀ x) (fun _ => 0) ∧
         prepFnNorm as Ps C.H C.Jsp C.Kout (fun x => Dyn.profF ν β x - Dyn.profF ν β₀ x) (fun _ => 0) ≤
           C_Fa * a₀ * δ * P₀ ^ 2) ∧
        -- (6) `Fs - F0 = (refFaU β - refFaU β₀, refFaV β - refFaV β₀)`
        (‖refColAt ν β as - toX2 as (refFaU ν β₀) (refFaV ν β₀)‖ ≤ C_Fa * a₀ ^ 7 * δ * P₀ ∧
         IsPrepFinite Ps C.Jsp C.Kout
           (fun x => refFaU ν β x - refFaU ν β₀ x) (fun x => refFaV ν β x - refFaV ν β₀ x) ∧
         prepFnNorm as Ps C.H C.Jsp C.Kout
           (fun x => refFaU ν β x - refFaU ν β₀ x) (fun x => refFaV ν β x - refFaV ν β₀ x) ≤
           C_Fa * a₀ ^ 7 * δ * P₀ ^ 2) := by
  have hCH : 6 ≤ C.H := C.hH
  have hCJ : 4 ≤ C.Jsp := C.hJsp
  have hB1_pos : (0 : ℝ) < C.H + 1 := by linarith
  have hB3_pos : (0 : ℝ) < C.H + 3 := by linarith
  have hKout_ge : 2 * (20 * (C.H + 3) + 6) + 2 ≤ C.Kout := by
    have h1 := C.hKin_gt_prof
    have h2 := C.hKout_eq
    have h3 : 0 ≤ |innerC0| := abs_nonneg _
    linarith
  obtain ⟨CFa, hCFa, βFa, hFa⟩ := Fa_family canonColdFamily
  obtain ⟨CD, hCD, βD, hDFa⟩ := DFa_family canonColdFamily
  obtain ⟨βDq, hDq⟩ := DFa_pointwise_family canonColdFamily hB3_pos
  obtain ⟨C7, hC7, β7, -, hH7⟩ := H7_family canonColdFamily
  obtain ⟨βfd, hFdHot⟩ := fadot_hot_family canonColdFamily hB3_pos
  obtain ⟨CF0, hCF0, βF0, hF0⟩ := F0_family canonColdFamily
  obtain ⟨βF0p, -, hF0pt⟩ := F0_pt_family
  obtain ⟨βhp1, hHot1⟩ := hot_profile_family canonColdFamily hB1_pos
  obtain ⟨βhp3, hHot3⟩ := hot_profile_family canonColdFamily hB3_pos
  obtain ⟨βhfd1, hFdot1⟩ := hot_fdot_family canonColdFamily hB1_pos
  obtain ⟨βcut, hHotCut⟩ := hot_cut_le_cutPoint
  obtain ⟨βsc, hβsc1, hsc⟩ := scale_monotone_and_near
  obtain ⟨βC, hCF⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βA, hA⟩ := asm_facts canonColdFamily
  obtain ⟨β_f0d, hf0d⟩ := Exact.F0_deriv_family hν
  obtain ⟨β_f0m, hf0m⟩ := Exact.F0_memLp_family hν
  obtain ⟨β_f0c, hJcF0, -⟩ := Exact.F0_cont_family hν
  obtain ⟨_, β_scC1, -, _, hJcU, hJcV, hScDeriv⟩ := scaling_column_C1 hν
  let K3 : ℝ := 20 * (C.H + 3) + 6
  have hK3_nn : 0 ≤ K3 := by dsimp only [K3]; linarith
  let C4H : ℝ := (4 : ℝ) ^ C.H
  have hC4H1 : 1 ≤ C4H := Real.one_le_rpow (by norm_num) (by linarith)
  let C_Fa : ℝ := 10000 * C4H * (CFa + CD + C7 + CF0 + 10 ^ 8)
  have hCFa_ge1 : 1 ≤ C_Fa := by dsimp only [C_Fa]; nlinarith only [hC4H1, hCFa, hCD, hC7, hCF0]
  let B_a : ℝ := max (max (max βFa βD) (max βDq β7)) (max (max βfd βF0) (max βF0p βhp1))
  let B_b : ℝ := max (max (max βhp3 βhfd1) (max βcut βsc)) (max (max βC βZ) βA)
  let B_c : ℝ := max (max (β_f0d + 1) (β_f0m + 1)) (max (max (β_f0c + 1) (β_scC1 + 1)) 2)
  let β₁ : ℝ := max (max B_a B_b) B_c
  have hβ₁2 : 2 ≤ β₁ :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨C_Fa, β₁, hCFa_ge1, hβ₁2, fun β₀ β hβ₀ hβ0s hnear => ?_⟩
  have hβr : ∀ r, β₀ ≤ r →
      (βFa ≤ r ∧ βD ≤ r ∧ βDq ≤ r ∧ β7 ≤ r ∧ βfd ≤ r ∧ βF0 ≤ r ∧ βF0p ≤ r ∧ βhp1 ≤ r) ∧
      (βhp3 ≤ r ∧ βhfd1 ≤ r ∧ βcut ≤ r ∧ βsc ≤ r ∧ βC ≤ r ∧ βZ ≤ r ∧ βA ≤ r) ∧
      (β_f0d < r ∧ β_f0m < r ∧ β_f0c < r ∧ β_scC1 < r ∧ 2 ≤ r) := by
    intro r hr
    have h1 : β₁ ≤ r := hβ₀.trans hr
    have hA' : B_a ≤ r := ((le_max_left _ _).trans (le_max_left _ _)).trans h1
    have hB' : B_b ≤ r := ((le_max_right _ _).trans (le_max_left _ _)).trans h1
    have hC' : B_c ≤ r := (le_max_right _ _).trans h1
    refine ⟨⟨(((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hA',
        (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hA',
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hA',
        (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hA',
        (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hA',
        (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hA',
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hA',
        (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hA'⟩,
      ⟨(((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hB',
        (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hB',
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hB',
        (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hB',
        (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hB',
        (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hB',
        ((le_max_right _ _).trans (le_max_right _ _)).trans hB'⟩,
      ⟨by linarith [((le_max_left _ _).trans (le_max_left _ _)).trans hC'],
        by linarith [((le_max_right _ _).trans (le_max_left _ _)).trans hC'],
        by linarith [(((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hC'],
        by linarith [(((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hC'],
        ((le_max_right _ _).trans (le_max_right _ _)).trans hC'⟩⟩
  set a₀ := refA ν β₀
  set P₀ := refP ν β₀
  set as := refA ν β
  set Ps := refP ν β
  set δ := Real.log (β / β₀)
  obtain ⟨hb0A, hb0B, hb0C⟩ := hβr β₀ le_rfl
  obtain ⟨hbsA, hbsB, hbsC⟩ := hβr β hβ0s
  have hsc0s := hsc ν hν β₀ β hb0B.2.2.2.1 hβ0s
  have ha0_le_as : a₀ ≤ as := hsc0s.2.1.2.1
  have hP0_le_Ps : P₀ ≤ Ps := hsc0s.2.1.2.2.1
  have hPs_le_2P0 : Ps ≤ 2 * P₀ := (hsc0s.2.2 hnear).2.1
  have hPs_le_4P0 : Ps ≤ 4 * P₀ := by linarith [hsc0s.1.2.1]
  have ha₀5 : 50000 ≤ a₀ := hsc0s.1.1
  have ha₀1 : 1 ≤ a₀ := by linarith
  have has5 : 50000 ≤ as := hsc0s.1.2.2.2.2.1
  have has0 : 0 < as := by linarith
  have has_le_2a0 : as ≤ 2 * a₀ := by linarith
  have hP₀8 : 10 ^ 8 ≤ P₀ := hsc0s.1.2.1
  have hP₀1 : 1 ≤ P₀ := by linarith
  have hP₀0 : 0 < P₀ := by linarith
  have hPs8 : 10 ^ 8 ≤ Ps := hsc0s.1.2.2.2.2.2.1
  have hPs1 : 1 ≤ Ps := by linarith
  have hPs0 : 0 < Ps := by linarith
  have hβ₀_pos : 0 < β₀ := by linarith [hb0C.2.2.2.2]
  have hβ_pos : 0 < β := lt_of_lt_of_le hβ₀_pos hβ0s
  have hlog_le : Real.log β₀ ≤ Real.log β := Real.log_le_log hβ₀_pos hβ0s
  have hδ_eq : δ = Real.log β - Real.log β₀ := Real.log_div hβ_pos.ne' hβ₀_pos.ne'
  have hδ0 : 0 ≤ δ := hsc0s.2.1.1
  have hsqPs : √Ps ≤ 2 * √P₀ := by
    calc √Ps ≤ √(4 * P₀) := Real.sqrt_le_sqrt hPs_le_4P0
      _ = √(2 ^ 2 * P₀) := by norm_num
      _ = 2 * √P₀ := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hsqP₀_le : √P₀ ≤ P₀ := by rw [Real.sqrt_le_left hP₀0.le]; nlinarith only [hP₀1]
  have hPsH : Ps ^ C.H ≤ C4H * P₀ ^ C.H := by
    calc Ps ^ C.H ≤ (4 * P₀) ^ C.H := Real.rpow_le_rpow hPs0.le hPs_le_4P0 (by linarith)
      _ = C4H * P₀ ^ C.H := Real.mul_rpow (by norm_num) hP₀0.le
  -- Hot cut comparison for any `r ∈ Icc β₀ β`
  have hcut_r : ∀ r ∈ Icc β₀ β,
      0 < cutPoint K3 (refP ν r) ∧
      cutPoint K3 (refP ν r) ≤ cutPoint C.Kout Ps ∧
      aR r (mZero canonK canonK' r ν) + 20 * (C.H + 3) * Real.log (refP ν r) / refP ν r ≤
        cutPoint C.Kout Ps ∧
      aR r (mZero canonK canonK' r ν) + 20 * (C.H + 1) * Real.log (refP ν r) / refP ν r ≤
        cutPoint C.Kout Ps := by
    intro r hr
    obtain ⟨_, hbrB, _⟩ := hβr r hr.1
    have hPr_bds := hsc0s.2.1.2.2.2.2.2.2 r hr
    have hPr8 : 10 ^ 8 ≤ refP ν r := hP₀8.trans hPr_bds.2.2.1
    have hPr_le_Ps : refP ν r ≤ Ps := hPr_bds.2.2.2
    have hPs_le_2Pr : Ps ≤ 2 * refP ν r := ((hsc0s.2.2 hnear).2.2.2 r hr).1
    have hcp_pos : 0 < cutPoint K3 (refP ν r) := cutPoint_pos_of_large hK3_nn hPr8
    have hmono := cutPoint_mono_of_near hPr8 hPr_le_Ps hPs_le_2Pr hK3_nn hKout_ge
    have hhc3 := hHotCut r hbrB.2.2.1 ν hν (C.H + 3) (by linarith)
    have hhc1 := hHotCut r hbrB.2.2.1 ν hν (C.H + 1) (by linarith)
    have h20 : cutPoint (20 * (C.H + 1) + 6) (refP ν r) ≤ cutPoint K3 (refP ν r) := by
      unfold cutPoint; dsimp only [K3]
      have hlog : 0 ≤ Real.log (refP ν r) := Real.log_nonneg (by linarith)
      gcongr; linarith
    exact ⟨hcp_pos, hmono, hhc3.trans hmono, (hhc1.trans h20).trans hmono⟩
  have hcut_pos_s : 0 ≤ cutPoint C.Kout Ps :=
    (hcut_r β₀ ⟨le_rfl, hβ0s⟩).1.le.trans (hcut_r β₀ ⟨le_rfl, hβ0s⟩).2.1
  have hexpJ : ∀ {x e : ℝ}, 0 ≤ x → e ≤ 4 → (1 + x) ^ (-C.Jsp) * (1 + x) ^ e ≤ 1 := fun hx he => by
    rw [← Real.rpow_add (by linarith)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hr_of_b : ∀ {b : ℝ}, b ∈ Icc (Real.log β₀) (Real.log β) →
      let r := Real.exp b
      r ∈ Icc β₀ β ∧ a₀ ≤ refA ν r ∧ refA ν r ≤ as ∧ P₀ ≤ refP ν r ∧ refP ν r ≤ 4 * P₀ := by
    intro b hb
    set r := Real.exp b
    have hr0 : β₀ ≤ r := by
      calc β₀ = Real.exp (Real.log β₀) := (Real.exp_log hβ₀_pos).symm
        _ ≤ Real.exp b := Real.exp_le_exp.mpr hb.1
    have hrs : r ≤ β := by
      calc Real.exp b ≤ Real.exp (Real.log β) := Real.exp_le_exp.mpr hb.2
        _ = β := Real.exp_log hβ_pos
    have hrb := hsc0s.2.1.2.2.2.2.2.2 r ⟨hr0, hrs⟩
    exact ⟨⟨hr0, hrs⟩, hrb.1, hrb.2.1, hrb.2.2.1, hrb.2.2.2.trans hPs_le_4P0⟩
  -- (1) & (2): `F0` and `E₁₁ F0`
  obtain ⟨hF0_pt, hF0_int, hF0_X⟩ := hFa β₀ hb0A.1 ν hν
  have hF0_int_eq : IntegrableOn (fun x => (refFaU ν β₀ x ^ 2 + refFaV ν β₀ x ^ 2) * gw a₀ x) (Ioi 0) :=
    hF0_int.congr_fun (fun x hx => by
      have hx0 : 0 ≤ x := le_of_lt hx
      unfold refFaU refFaV Dyn.profF' Dyn.profW'
      simp only [hx0, ↓reduceIte]
      have e : (-(x * asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x) - 2) ^ 2 =
          (x * asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x + 2) ^ 2 := by ring
      rw [neg_sq, e]; rfl) measurableSet_Ioi
  have hF0_X_s : √(∫ x in Ioi (0 : ℝ), (refFaU ν β₀ x ^ 2 + refFaV ν β₀ x ^ 2) * gw as x) ≤
      CFa * P₀ := by
    have hmono := integrableOn_gw_mono ha0_le_as (fun _ _ => by positivity) hF0_int_eq
    refine (Real.sqrt_le_sqrt hmono.2).trans ?_
    refine (le_of_eq (congrArg Real.sqrt (setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_))).trans hF0_X
    have hx0 : 0 ≤ x := le_of_lt hx
    unfold refFaU refFaV Dyn.profF' Dyn.profW'
    simp only [hx0, ↓reduceIte]
    have e : (-(x * asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x) - 2) ^ 2 =
        (x * asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x + 2) ^ 2 := by ring
    rw [neg_sq, e]; rfl
  have hF0_S : ∀ x ∈ Icc (0 : ℝ) 3, |refFaU ν β₀ x| + |refFaV ν β₀ x| ≤ 240 * P₀ := fun x hx => by
    obtain ⟨p1, p2⟩ := hF0_pt x hx.1
    unfold refFaU refFaV Dyn.profF' Dyn.profW'
    simp only [hx.1, ↓reduceIte, abs_neg]
    have e : |-(x * asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x) - 2| =
        |x * asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x + 2| := by
      rw [show -(x * asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x) - 2 =
        -(x * asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x + 2) by ring, abs_neg]
    rw [e]
    change |x * asmF' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x| ≤ 30 * P₀ * (1 + x) at p1
    change |x * asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x + 2| ≤ 30 * P₀ * (1 + x) at p2
    have h4 : 1 + x ≤ 4 := by linarith only [hx.2]
    nlinarith only [p1, p2, h4, hP₀0]
  have hF0_T : ∀ x ≥ cutPoint C.Kout Ps, (1 + x) ^ (-C.Jsp) * |refFaU ν β₀ x| ≤ 5 * P₀ ^ (-C.H) := by
    intro x hx
    have hx_nn : 0 ≤ x := hcut_pos_s.trans hx
    obtain ⟨hμa, hhot⟩ := hHot1 β₀ hb0A.2.2.2.2.2.2.2 ν hν
    obtain ⟨hf, hfp, -, -⟩ := hhot x ((hcut_r β₀ ⟨le_rfl, hβ0s⟩).2.2.2.trans hx)
    have h1 : |refFaU ν β₀ x| ≤ 5 * P₀ * (P₀ ^ (-(C.H + 1)) * (1 + x) ^ (1 / 4 : ℝ)) := by
      unfold refFaU Dyn.profF'
      simp only [hx_nn, ↓reduceIte, abs_neg]
      have hpow : (1 + x) ^ (mMu canonK ν (mZero canonK canonK' β₀ ν).2.2.2.1
          (mZero canonK canonK' β₀ ν).2.2.1 / (mZero canonK canonK' β₀ ν).2.2.2.1) ≤
          (1 + x) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hμa
      exact hfp.trans (mul_le_mul_of_nonneg_left
        (hf.trans (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hP₀0.le _))) (mul_nonneg (by norm_num) hP₀0.le))
    have hPmul : P₀ * P₀ ^ (-(C.H + 1)) = P₀ ^ (-C.H) := by
      calc P₀ * P₀ ^ (-(C.H + 1)) = P₀ ^ (1 : ℝ) * P₀ ^ (-(C.H + 1)) := by rw [Real.rpow_one]
        _ = P₀ ^ (-C.H) := by rw [← Real.rpow_add hP₀0]; congr 1; ring
    calc (1 + x) ^ (-C.Jsp) * |refFaU ν β₀ x|
        ≤ (1 + x) ^ (-C.Jsp) * (5 * P₀ ^ (-C.H) * (1 + x) ^ (1 / 4 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by linarith) _)
          calc |refFaU ν β₀ x| ≤ 5 * (P₀ * P₀ ^ (-(C.H + 1))) * (1 + x) ^ (1 / 4 : ℝ) := by linarith
            _ = 5 * P₀ ^ (-C.H) * (1 + x) ^ (1 / 4 : ℝ) := by rw [hPmul]
      _ = 5 * P₀ ^ (-C.H) * ((1 + x) ^ (-C.Jsp) * (1 + x) ^ (1 / 4 : ℝ)) := by ring
      _ ≤ 5 * P₀ ^ (-C.H) * 1 := mul_le_mul_of_nonneg_left (hexpJ hx_nn (by norm_num)) (by positivity)
      _ = 5 * P₀ ^ (-C.H) := mul_one _
  have hF0_prep := prepFnNorm_and_finite_of_parts (H := C.H) hPs0.le hF0_X_s hF0_S hF0_T
  have hPsH_P₀ : Ps ^ C.H * P₀ ^ (-C.H) ≤ C4H := by
    calc Ps ^ C.H * P₀ ^ (-C.H) ≤ (C4H * P₀ ^ C.H) * P₀ ^ (-C.H) :=
          mul_le_mul_of_nonneg_right hPsH (Real.rpow_nonneg hP₀0.le _)
      _ = C4H * (P₀ ^ C.H * P₀ ^ (-C.H)) := by ring
      _ = C4H := by rw [← Real.rpow_add hP₀0, add_neg_cancel, Real.rpow_zero, mul_one]
  have hF0_bd : prepFnNorm as Ps C.H C.Jsp C.Kout (refFaU ν β₀) (refFaV ν β₀) ≤ C_Fa * P₀ ^ 2 := by
    refine hF0_prep.2.trans ?_
    have h1 : √Ps * (CFa * P₀) ≤ 2 * CFa * P₀ ^ 2 := by
      have hsq : √Ps ≤ 2 * P₀ := by linarith only [hsqPs, hsqP₀_le]
      calc √Ps * (CFa * P₀) ≤ (2 * P₀) * (CFa * P₀) :=
            mul_le_mul_of_nonneg_right hsq (mul_nonneg hCFa hP₀0.le)
        _ = 2 * CFa * P₀ ^ 2 := by ring
    have h2 : Ps ^ C.H * (5 * P₀ ^ (-C.H)) ≤ 5 * C4H := by
      calc Ps ^ C.H * (5 * P₀ ^ (-C.H)) = 5 * (Ps ^ C.H * P₀ ^ (-C.H)) := by ring
        _ ≤ 5 * C4H := by linarith only [hPsH_P₀]
    have hP2 : 1 ≤ P₀ ^ 2 := one_le_pow₀ hP₀1
    have hPP2 : P₀ ≤ P₀ ^ 2 := by nlinarith only [hP₀1]
    have hcoef : 2 * CFa + 240 + 5 * C4H ≤ C_Fa := by
      dsimp only [C_Fa]; nlinarith only [hC4H1, hCFa, hCD, hC7, hCF0]
    nlinarith only [h1, h2, hP2, hPP2, hcoef, hC4H1]
  have hE11_X_s : √(∫ x in Ioi (0 : ℝ), (refFaU ν β₀ x ^ 2 + (0 : ℝ) ^ 2) * gw as x) ≤ CFa * P₀ := by
    refine (Real.sqrt_le_sqrt ?_).trans hF0_X_s
    have hInt_s := (integrableOn_gw_mono ha0_le_as (fun _ _ => by positivity) hF0_int_eq).1
    have hcu0 : ContinuousOn (refFaU ν β₀) (Ici 0) := (JointC1.slices hJcU hb0C.2.2.2.1).1
    have hInt_u : IntegrableOn (fun x => (refFaU ν β₀ x ^ 2 + (0 : ℝ) ^ 2) * gw as x) (Ioi 0) :=
      Integrable.mono' hInt_s
        ((((hcu0.mono Ioi_subset_Ici_self).pow 2).add continuousOn_const).mul
          (continuous_gw as).continuousOn |>.aestronglyMeasurable measurableSet_Ioi)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
            rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (gw_pos as x).le)]
            exact mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg (refFaV ν β₀ x)]) (gw_pos as x).le)
    exact setIntegral_mono_on hInt_u hInt_s measurableSet_Ioi fun x _ =>
      mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg (refFaV ν β₀ x)]) (gw_pos as x).le
  have hE11_prep := prepFnNorm_and_finite_of_parts (H := C.H) (S := 240 * P₀) hPs0.le hE11_X_s
    (fun x hx => by simp only [abs_zero, add_zero]; linarith only [hF0_S x hx, abs_nonneg (refFaV ν β₀ x)])
    hF0_T
  have hE11_bd : prepFnNorm as Ps C.H C.Jsp C.Kout (refFaU ν β₀) (fun _ => 0) ≤ C_Fa * P₀ ^ 2 := by
    refine hE11_prep.2.trans ?_
    have h1 : √Ps * (CFa * P₀) ≤ 2 * CFa * P₀ ^ 2 := by
      have hsq : √Ps ≤ 2 * P₀ := by linarith only [hsqPs, hsqP₀_le]
      calc √Ps * (CFa * P₀) ≤ (2 * P₀) * (CFa * P₀) :=
            mul_le_mul_of_nonneg_right hsq (mul_nonneg hCFa hP₀0.le)
        _ = 2 * CFa * P₀ ^ 2 := by ring
    have h2 : Ps ^ C.H * (5 * P₀ ^ (-C.H)) ≤ 5 * C4H := by linarith only [hPsH_P₀]
    have hP2 : 1 ≤ P₀ ^ 2 := one_le_pow₀ hP₀1
    have hPP2 : P₀ ≤ P₀ ^ 2 := by nlinarith only [hP₀1]
    have hcoef : 2 * CFa + 240 + 5 * C4H ≤ C_Fa := by
      dsimp only [C_Fa]; nlinarith only [hC4H1, hCFa, hCD, hC7, hCF0]
    nlinarith only [h1, h2, hP2, hPP2, hcoef, hC4H1]
  -- (3) `D F0 = (dilOp (refFaU β₀), dilOp (refFaV β₀))`
  have hdilU_eq : ∀ x > (0 : ℝ), dilOp (refFaU ν β₀) x =
      x * deriv (fun t => t * asmF' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) t) x := by
    intro x hx; unfold dilOp
    have h1 : deriv (refFaU ν β₀) x =
        -(deriv (fun t => t * asmF' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) t) x) := by
      have hev : refFaU ν β₀ =ᶠ[𝓝 x]
          fun t => -(t * asmF' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) t) :=
        (eventually_gt_nhds hx).mono fun t ht => by unfold refFaU Dyn.profF'; simp [ht.le]
      rw [hev.deriv_eq, deriv.fun_neg]
    rw [h1]; ring
  have hdilV_eq : ∀ x > (0 : ℝ), dilOp (refFaV ν β₀) x =
      x * deriv (fun t => t * asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) t + 2) x := by
    intro x hx; unfold dilOp
    have h1 : deriv (refFaV ν β₀) x =
        -(deriv (fun t => t * asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) t + 2) x) := by
      have hev : refFaV ν β₀ =ᶠ[𝓝 x]
          fun t => -(t * asmW' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) t + 2) :=
        (eventually_gt_nhds hx).mono fun t ht => by unfold refFaV Dyn.profW'; simp [ht.le]; ring
      rw [hev.deriv_eq, deriv.fun_neg]
    rw [h1]; ring
  obtain ⟨hDF_int, hDF_X⟩ := hDFa β₀ hb0A.2.1 ν hν
  obtain ⟨hDq_S, hDq_T⟩ := hDq β₀ hb0A.2.2.1 ν hν
  have hDF_X_s : √(∫ x in Ioi (0 : ℝ), (dilOp (refFaU ν β₀) x ^ 2 + dilOp (refFaV ν β₀) x ^ 2) * gw as x) ≤
      CD * a₀ ^ 7 * P₀ := by
    have hInt_eq : IntegrableOn (fun x => (dilOp (refFaU ν β₀) x ^ 2 + dilOp (refFaV ν β₀) x ^ 2) * gw a₀ x) (Ioi 0) :=
      hDF_int.congr_fun (fun x hx => by rw [hdilU_eq x hx, hdilV_eq x hx]; rfl) measurableSet_Ioi
    have hmono := integrableOn_gw_mono ha0_le_as (fun _ _ => by positivity) hInt_eq
    refine (Real.sqrt_le_sqrt hmono.2).trans ?_
    refine (le_of_eq (congrArg Real.sqrt (setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_))).trans hDF_X
    rw [hdilU_eq x hx, hdilV_eq x hx]; rfl
  have hDF_S : ∀ x ∈ Icc (0 : ℝ) 3,
      |dilOp (refFaU ν β₀) x| + |dilOp (refFaV ν β₀) x| ≤ 6000 * a₀ * P₀ ^ 2 := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hxpos
    · simp only [dilOp, zero_mul, neg_zero, abs_zero, add_zero]; positivity
    · rw [hdilU_eq x hxpos, hdilV_eq x hxpos]; exact hDq_S x hx
  have hDF_T : ∀ x ≥ cutPoint C.Kout Ps,
      (1 + x) ^ (-C.Jsp) * |dilOp (refFaU ν β₀) x| ≤ 28 * a₀ * P₀ ^ (-C.H) := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le (hcut_r β₀ ⟨le_rfl, hβ0s⟩).1
      ((hcut_r β₀ ⟨le_rfl, hβ0s⟩).2.1.trans hx)
    rw [hdilU_eq x hxpos]
    have hcut3 := (hcut_r β₀ ⟨le_rfl, hβ0s⟩).2.2.1.trans hx
    have h1 := hDq_T x hcut3
    obtain ⟨hμa, hhot3⟩ := hHot3 β₀ hb0B.1 ν hν
    obtain ⟨hf, -, -, -⟩ := hhot3 x hcut3
    have hf_le : asmF canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x ≤
        P₀ ^ (-(C.H + 3)) * (1 + x) ^ (1 / 4 : ℝ) :=
      hf.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by linarith) hμa) (Real.rpow_nonneg hP₀0.le _))
    have hPmul : P₀ ^ 2 * P₀ ^ (-(C.H + 3)) ≤ P₀ ^ (-C.H) := by
      rw [← Real.rpow_natCast P₀ 2, ← Real.rpow_add hP₀0]
      exact Real.rpow_le_rpow_of_exponent_le hP₀1 (by push_cast; linarith)
    calc (1 + x) ^ (-C.Jsp) * |x * deriv (fun t => t * asmF' canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) t) x|
        ≤ (1 + x) ^ (-C.Jsp) * (28 * a₀ * P₀ ^ 2 * (1 + x) ^ 2 *
            (P₀ ^ (-(C.H + 3)) * (1 + x) ^ (1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (h1.trans (mul_le_mul_of_nonneg_left hf_le
              (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (show 0 ≤ a₀ by linarith only [ha₀1])) (sq_nonneg P₀)) (sq_nonneg (1 + x)))))
            (Real.rpow_nonneg (by linarith only [hxpos]) _)
      _ = 28 * a₀ * (P₀ ^ 2 * P₀ ^ (-(C.H + 3))) * ((1 + x) ^ (-C.Jsp) * (1 + x) ^ (9 / 4 : ℝ)) := by
          have e : (1 + x) ^ (2 : ℕ) * (1 + x) ^ (1 / 4 : ℝ) = (1 + x) ^ (9 / 4 : ℝ) := by
            rw [← Real.rpow_natCast (1 + x) 2, ← Real.rpow_add (by linarith)]; congr 1; norm_num
          calc _ = 28 * a₀ * (P₀ ^ 2 * P₀ ^ (-(C.H + 3))) *
                ((1 + x) ^ (-C.Jsp) * ((1 + x) ^ (2 : ℕ) * (1 + x) ^ (1 / 4 : ℝ))) := by ring
            _ = _ := by rw [e]
      _ ≤ 28 * a₀ * P₀ ^ (-C.H) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hPmul (by positivity))
            (hexpJ hxpos.le (by norm_num)) (by positivity) (by positivity)
      _ = 28 * a₀ * P₀ ^ (-C.H) := mul_one _
  have hDF_prep := prepFnNorm_and_finite_of_parts (H := C.H) hPs0.le hDF_X_s hDF_S hDF_T
  have hDF_bd : prepFnNorm as Ps C.H C.Jsp C.Kout (dilOp (refFaU ν β₀)) (dilOp (refFaV ν β₀)) ≤
      C_Fa * a₀ ^ 8 * P₀ ^ 2 := by
    refine hDF_prep.2.trans ?_
    have ha78 : a₀ ^ 7 ≤ a₀ ^ 8 := pow_le_pow_right₀ ha₀1 (by norm_num)
    have ha18 : a₀ ≤ a₀ ^ 8 := le_self_pow₀ ha₀1 (by norm_num)
    have h1 : √Ps * (CD * a₀ ^ 7 * P₀) ≤ 2 * CD * a₀ ^ 8 * P₀ ^ 2 := by
      calc √Ps * (CD * a₀ ^ 7 * P₀) ≤ (2 * P₀) * (CD * a₀ ^ 8 * P₀) :=
            mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left ha78 hCD) hP₀0.le) (by positivity) (by positivity)
        _ = 2 * CD * a₀ ^ 8 * P₀ ^ 2 := by ring
    have h2 : Ps ^ C.H * (28 * a₀ * P₀ ^ (-C.H)) ≤ 28 * C4H * a₀ ^ 8 * P₀ ^ 2 := by
      have hP2 : 1 ≤ P₀ ^ 2 := one_le_pow₀ hP₀1
      calc Ps ^ C.H * (28 * a₀ * P₀ ^ (-C.H)) = 28 * a₀ * (Ps ^ C.H * P₀ ^ (-C.H)) := by ring
        _ ≤ 28 * a₀ * C4H := by nlinarith only [hPsH_P₀, ha₀1]
        _ ≤ 28 * C4H * a₀ ^ 8 * P₀ ^ 2 := by
            have h1' : a₀ ≤ a₀ ^ 8 * P₀ ^ 2 := by nlinarith only [ha18, hP2, ha₀1]
            nlinarith only [h1', hC4H1]
    have h3 : 6000 * a₀ * P₀ ^ 2 ≤ 6000 * a₀ ^ 8 * P₀ ^ 2 := by nlinarith only [ha18, sq_nonneg P₀]
    have hcoef : 2 * CD + 6000 + 28 * C4H ≤ C_Fa := by
      dsimp only [C_Fa]; nlinarith only [hC4H1, hCFa, hCD, hC7, hCF0]
    have haP : 0 ≤ a₀ ^ 8 * P₀ ^ 2 := mul_nonneg (pow_nonneg (by linarith only [ha₀1]) 8) (sq_nonneg P₀)
    nlinarith only [h1, h2, h3, hcoef, haP]
  -- (4) `F⁰_s = (profF β, 0)`
  obtain ⟨-, -, hF0s_X⟩ := hF0 β hbsA.2.2.2.2.2.1 ν hν
  have hF0s_X_s : √(∫ x in Ioi (0 : ℝ), (Dyn.profF ν β x ^ 2 + (0 : ℝ) ^ 2) * gw as x) ≤
      CF0 * (1 + as) * Ps := by
    have heq : ∫ x in Ioi (0 : ℝ), (Dyn.profF ν β x ^ 2 + (0 : ℝ) ^ 2) * gw as x =
        ∫ x in Ioi (0 : ℝ), asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ^ 2 * gw as x :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx => by
        unfold Dyn.profF; rw [abs_of_pos hx]; ring
    rw [heq]
    have hnn := Real.sqrt_nonneg (∫ x in Ioi (0 : ℝ),
      (β * deriv (fun β' => asmF canonK canonK' β' ν (mZero canonK canonK' β' ν) x) β) ^ 2 * gw as x)
    change √(∫ x in Ioi (0 : ℝ), asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ^ 2 * gw as x) +
      √(∫ x in Ioi (0 : ℝ), (β * deriv (fun β' => asmF canonK canonK' β' ν (mZero canonK canonK' β' ν) x) β) ^ 2 * gw as x) ≤
      CF0 * (1 + as) * Ps at hF0s_X
    linarith only [hF0s_X, hnn]
  have hF0s_S : ∀ x ∈ Icc (0 : ℝ) 3, |Dyn.profF ν β x| + |(0 : ℝ)| ≤ 720000 * 64 * (as * Ps) := fun x hx => by
    rw [abs_zero, add_zero]
    have h1 := (hF0pt β hbsA.2.2.2.2.2.2.1 ν hν x hx.1).1
    have h4 : (1 + x) ^ 3 ≤ 64 := by
      calc (1 + x) ^ 3 ≤ 4 ^ 3 := pow_le_pow_left₀ (by linarith only [hx.1]) (by linarith only [hx.2]) 3
        _ = 64 := by norm_num
    calc |Dyn.profF ν β x| ≤ 720000 * (as * Ps) * (1 + x) ^ 3 := h1
      _ ≤ 720000 * (as * Ps) * 64 := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 720000 * 64 * (as * Ps) := by ring
  have hF0s_T : ∀ x ≥ cutPoint C.Kout Ps, (1 + x) ^ (-C.Jsp) * |Dyn.profF ν β x| ≤ Ps ^ (-C.H) := by
    intro x hx
    have hx_nn : 0 ≤ x := hcut_pos_s.trans hx
    obtain ⟨hμa, hhot⟩ := hHot1 β hbsA.2.2.2.2.2.2.2 ν hν
    obtain ⟨hf, -, -, -⟩ := hhot x ((hcut_r β ⟨hβ0s, le_rfl⟩).2.2.2.trans hx)
    have hpos : 0 ≤ Dyn.profF ν β x := by
      obtain ⟨hy, hy0⟩ := hZ β hbsB.2.2.2.2.2.1 ν hν
      have FA := hA β hbsB.2.2.2.2.2.2 ν hν _ hy hy0
      unfold Dyn.profF; rw [abs_of_nonneg hx_nn]; exact (FA.fpos x hx_nn).le
    rw [abs_of_nonneg hpos]
    unfold Dyn.profF; rw [abs_of_nonneg hx_nn]
    have hpow : (1 + x) ^ (mMu canonK ν (mZero canonK canonK' β ν).2.2.2.1
        (mZero canonK canonK' β ν).2.2.1 / (mZero canonK canonK' β ν).2.2.2.1) ≤
        (1 + x) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hμa
    have hPinv : Ps ^ (-(C.H + 1)) ≤ Ps ^ (-C.H) :=
      Real.rpow_le_rpow_of_exponent_le hPs1 (by linarith)
    calc (1 + x) ^ (-C.Jsp) * asmF canonK canonK' β ν (mZero canonK canonK' β ν) x
        ≤ (1 + x) ^ (-C.Jsp) * (Ps ^ (-C.H) * (1 + x) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hf.trans (mul_le_mul hPinv hpow (by positivity) (by positivity)))
            (Real.rpow_nonneg (by linarith) _)
      _ = Ps ^ (-C.H) * ((1 + x) ^ (-C.Jsp) * (1 + x) ^ (1 / 4 : ℝ)) := by ring
      _ ≤ Ps ^ (-C.H) * 1 := mul_le_mul_of_nonneg_left (hexpJ hx_nn (by norm_num)) (by positivity)
      _ = Ps ^ (-C.H) := mul_one _
  have hF0s_prep := prepFnNorm_and_finite_of_parts (H := C.H) hPs0.le hF0s_X_s hF0s_S hF0s_T
  have hF0s_bd : prepFnNorm as Ps C.H C.Jsp C.Kout (Dyn.profF ν β) (fun _ => 0) ≤ C_Fa * a₀ * P₀ ^ 2 := by
    refine hF0s_prep.2.trans ?_
    have h1 : √Ps * (CF0 * (1 + as) * Ps) ≤ 24 * CF0 * a₀ * P₀ ^ 2 := by
      have ha1s : 1 + as ≤ 3 * a₀ := by linarith
      calc √Ps * (CF0 * (1 + as) * Ps)
          ≤ (2 * P₀) * (CF0 * (3 * a₀) * (4 * P₀)) :=
            mul_le_mul (by linarith) (mul_le_mul (mul_le_mul_of_nonneg_left ha1s hCF0) hPs_le_4P0
              hPs0.le (by positivity)) (by positivity) (by positivity)
        _ = 24 * CF0 * a₀ * P₀ ^ 2 := by ring
    have h2 : Ps ^ C.H * Ps ^ (-C.H) = 1 := by
      rw [← Real.rpow_add hPs0, add_neg_cancel, Real.rpow_zero]
    rw [h2]
    have h3 : 720000 * 64 * (as * Ps) ≤ 720000 * 64 * (8 * a₀ * P₀ ^ 2) := by
      have haP : as * Ps ≤ 8 * a₀ * P₀ := by nlinarith only [has_le_2a0, hPs_le_4P0, ha₀1, hP₀1, has0, hPs0]
      have hPP2 : P₀ ≤ P₀ ^ 2 := by nlinarith only [hP₀1]
      nlinarith only [haP, hPP2, ha₀1]
    have hP2 : 1 ≤ a₀ * P₀ ^ 2 := by nlinarith only [ha₀1, hP₀1]
    have hcoef : 24 * CF0 + 720000 * 64 * 8 + 1 ≤ C_Fa := by
      dsimp only [C_Fa]; nlinarith only [hC4H1, hCFa, hCD, hC7, hCF0]
    nlinarith only [h1, h3, hP2, hcoef]
  -- (5) `F⁰_s - F⁰₀ = (profF β - profF β₀, 0)` via MVT in `b = log r`
  have hF0d_X_s : √(∫ x in Ioi (0 : ℝ), ((Dyn.profF ν β x - Dyn.profF ν β₀ x) ^ 2 + (0 : ℝ) ^ 2) * gw as x) ≤
      12 * CF0 * a₀ * δ * P₀ := by
    have hm_s := (hf0m β hbsC.2.1 as has0).1
    have hm_0 := (hf0m β₀ hb0C.2.1 as has0).1
    have hsub_mem : MemLp (fun x => ((Dyn.profF ν β x - Dyn.profF ν β₀ x : ℝ) : ℂ)) 2 (ouMeasure as) := by
      convert hm_s.sub hm_0 using 1; ext x; simp
    have hzero_mem : MemLp (fun _ : ℝ => ((0 : ℝ) : ℂ)) 2 (ouMeasure as) := by
      simpa only [Complex.ofReal_zero, Pi.zero_def] using (MemLp.zero : MemLp (0 : ℝ → ℂ) 2 (ouMeasure as))
    rw [sqrt_int_sq_add_eq hsub_mem hzero_mem]
    have hz0 : R10.toLpOU as (fun _ : ℝ => ((0 : ℝ) : ℂ)) = 0 := by
      refine Lp.ext ?_
      filter_upwards [R10.toLpOU_coeFn_of_memLp hzero_mem, Lp.coeFn_zero ℂ 2 (ouMeasure as)] with x h1 h2
      rw [h1, h2]; rfl
    rw [hz0, norm_zero, sq (0 : ℝ), mul_zero, add_zero, Real.sqrt_sq (norm_nonneg _)]
    have hsub_eq : R10.toLpOU as (fun x => ((Dyn.profF ν β x - Dyn.profF ν β₀ x : ℝ) : ℂ)) =
        (FimiTwo.refF0At ν β as - FimiTwo.refF0At ν β₀ as).1 := by
      refine Lp.ext ?_
      filter_upwards [R10.toLpOU_coeFn_of_memLp hsub_mem,
        Lp.coeFn_sub (FimiTwo.refF0At ν β as).1 (FimiTwo.refF0At ν β₀ as).1,
        R10.toLpOU_coeFn_of_memLp hm_s, R10.toLpOU_coeFn_of_memLp hm_0] with x q1 q2 q3 q4
      rw [q1, Prod.fst_sub, q2, Pi.sub_apply]
      change ((Dyn.profF ν β x - Dyn.profF ν β₀ x : ℝ) : ℂ) =
        (R10.toLpOU as (fun x => (Dyn.profF ν β x : ℂ)) : ℝ → ℂ) x -
        (R10.toLpOU as (fun x => (Dyn.profF ν β₀ x : ℂ)) : ℝ → ℂ) x
      rw [q3, q4, Complex.ofReal_sub]
    rw [hsub_eq]
    refine (norm_fst_le _).trans ?_
    have hmv := norm_sub_le_of_hasDerivAt_bound (f := fun b => FimiTwo.refF0At ν (Real.exp b) as)
      hlog_le (M := 12 * CF0 * a₀ * P₀) fun b hb => ?_
    · rw [Real.exp_log hβ_pos, Real.exp_log hβ₀_pos, ← hδ_eq] at hmv
      linarith
    · obtain ⟨hr_mem, ha_r_ge, ha_r_le, _, hP_r_le⟩ := hr_of_b hb
      set r := Real.exp b
      obtain ⟨hbrA, _, hbrC⟩ := hβr r hr_mem.1
      have hd_r : HasDerivAt (fun t => FimiTwo.refF0At ν t as) (r⁻¹ • Exact.refF0DotAt ν r as) (Real.exp b) :=
        hf0d r hbrC.1 as has0
      have hd_exp : HasDerivAt (fun b' => FimiTwo.refF0At ν (Real.exp b') as)
          (Exact.refF0DotAt ν r as) b := by
        have hcomp := HasDerivAt.scomp b hd_r (Real.hasDerivAt_exp b)
        refine hcomp.congr_deriv ?_
        rw [smul_smul, mul_inv_cancel₀ (Real.exp_pos b).ne', one_smul]
      refine ⟨Exact.refF0DotAt ν r as, hd_exp, ?_⟩
      have har0 : 0 < refA ν r := by linarith
      have hm_dot := (hf0m r hbrC.2.1 (refA ν r) har0).2
      have hn_eq : ‖Exact.refF0DotAt ν r as‖ =
          ‖R10.toLpOU as (fun x => ((refDot (fun s => Dyn.profF ν s x) r : ℝ) : ℂ))‖ := by
        unfold Exact.refF0DotAt; rw [Prod.norm_def, norm_zero]; exact max_eq_left (norm_nonneg _)
      rw [hn_eq]
      refine (norm_toLpOU_mono har0 ha_r_le hm_dot).2.trans ?_
      rw [Exact.norm_toLpOU_real hm_dot]
      have hint_eq : ∫ x in Ioi (0 : ℝ), refDot (fun s => Dyn.profF ν s x) r ^ 2 * gw (refA ν r) x =
          ∫ x in Ioi (0 : ℝ), (r * deriv (fun s => asmF canonK canonK' s ν (mZero canonK canonK' s ν) x) r) ^ 2 *
            gw (refA ν r) x :=
        setIntegral_congr_fun measurableSet_Ioi fun x hx => by
          unfold refDot Dyn.profF
          have hfn : (fun s => asmF canonK canonK' s ν (mZero canonK canonK' s ν) |x|) =
              (fun s => asmF canonK canonK' s ν (mZero canonK canonK' s ν) x) :=
            funext fun _ => by rw [abs_of_pos hx]
          rw [hfn]
      rw [hint_eq]
      have hF0_r := (hF0 r hbrA.2.2.2.2.2.1 ν hν).2.2
      have hnn := Real.sqrt_nonneg (∫ x in Ioi (0 : ℝ),
        asmF canonK canonK' r ν (mZero canonK canonK' r ν) x ^ 2 * gw (refA ν r) x)
      change √(∫ x in Ioi (0 : ℝ), asmF canonK canonK' r ν (mZero canonK canonK' r ν) x ^ 2 * gw (refA ν r) x) +
        √(∫ x in Ioi (0 : ℝ), (r * deriv (fun s => asmF canonK canonK' s ν (mZero canonK canonK' s ν) x) r) ^ 2 * gw (refA ν r) x) ≤
        CF0 * (1 + refA ν r) * refP ν r at hF0_r
      have hbd_r : √(∫ x in Ioi (0 : ℝ), (r * deriv (fun s => asmF canonK canonK' s ν (mZero canonK canonK' s ν) x) r) ^ 2 *
          gw (refA ν r) x) ≤ CF0 * (1 + refA ν r) * refP ν r := by linarith only [hF0_r, hnn]
      refine hbd_r.trans ?_
      have h1a : 1 + refA ν r ≤ 3 * a₀ := by linarith
      calc CF0 * (1 + refA ν r) * refP ν r ≤ CF0 * (3 * a₀) * (4 * P₀) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1a hCF0) hP_r_le (by linarith) (by positivity)
        _ = 12 * CF0 * a₀ * P₀ := by ring
  have hF0d_S : ∀ x ∈ Icc (0 : ℝ) 3,
      |Dyn.profF ν β x - Dyn.profF ν β₀ x| + |(0 : ℝ)| ≤ 720000 * 512 * a₀ * P₀ * δ := by
    intro x hx
    rw [abs_zero, add_zero]
    have hmv := abs_sub_le_of_hasDerivAt_bound (f := fun b => Dyn.profF ν (Real.exp b) x)
      hlog_le (M := 720000 * 512 * a₀ * P₀) fun b hb => ?_
    · rw [Real.exp_log hβ_pos, Real.exp_log hβ₀_pos, ← hδ_eq] at hmv; exact hmv
    · obtain ⟨hr_mem, ha_r_ge, ha_r_le, _, hP_r_le⟩ := hr_of_b hb
      set r := Real.exp b
      obtain ⟨hbrA, _, hbrC⟩ := hβr r hr_mem.1
      have hd : HasDerivAt (fun s => Dyn.profF ν s x) (deriv (fun s => Dyn.profF ν s x) r) (Real.exp b) :=
        hJcF0.2.1 r hbrC.2.2.1 x hx.1
      refine ⟨deriv (fun s => Dyn.profF ν s x) r * r,
        HasDerivAt.comp b hd (Real.hasDerivAt_exp b), ?_⟩
      rw [mul_comm]
      have hpt := (hF0pt r hbrA.2.2.2.2.2.2.1 ν hν x hx.1).2
      have h4 : (1 + x) ^ 3 ≤ 64 := by
        calc (1 + x) ^ 3 ≤ 4 ^ 3 := pow_le_pow_left₀ (by linarith only [hx.1]) (by linarith only [hx.2]) 3
          _ = 64 := by norm_num
      have haP : refA ν r * refP ν r ≤ 8 * a₀ * P₀ := by
        nlinarith only [ha_r_ge, ha_r_le, hP_r_le, has_le_2a0, ha₀1, hP₀1]
      calc |r * deriv (fun s => Dyn.profF ν s x) r|
          ≤ 720000 * (refA ν r * refP ν r) * (1 + x) ^ 3 := hpt
        _ ≤ 720000 * (8 * a₀ * P₀) * 64 :=
            mul_le_mul (by linarith only [haP]) h4 (pow_nonneg (by linarith only [hx.1]) 3) (by nlinarith only [ha₀1, hP₀1])
        _ = 720000 * 512 * a₀ * P₀ := by ring
  have hF0d_T : ∀ x ≥ cutPoint C.Kout Ps,
      (1 + x) ^ (-C.Jsp) * |Dyn.profF ν β x - Dyn.profF ν β₀ x| ≤ 100000 * P₀ ^ (-C.H) * δ := by
    intro x hx
    have hx_nn : 0 ≤ x := hcut_pos_s.trans hx
    have hmv := abs_sub_le_of_hasDerivAt_bound (f := fun b => Dyn.profF ν (Real.exp b) x)
      hlog_le (M := 100000 * P₀ ^ (-C.H) * (1 + x) ^ (5 / 4 : ℝ)) fun b hb => ?_
    · rw [Real.exp_log hβ_pos, Real.exp_log hβ₀_pos, ← hδ_eq] at hmv
      calc (1 + x) ^ (-C.Jsp) * |Dyn.profF ν β x - Dyn.profF ν β₀ x|
          ≤ (1 + x) ^ (-C.Jsp) * (100000 * P₀ ^ (-C.H) * (1 + x) ^ (5 / 4 : ℝ) * δ) :=
            mul_le_mul_of_nonneg_left hmv (Real.rpow_nonneg (by linarith) _)
        _ = 100000 * P₀ ^ (-C.H) * δ * ((1 + x) ^ (-C.Jsp) * (1 + x) ^ (5 / 4 : ℝ)) := by ring
        _ ≤ 100000 * P₀ ^ (-C.H) * δ * 1 :=
            mul_le_mul_of_nonneg_left (hexpJ hx_nn (by norm_num)) (by positivity)
        _ = 100000 * P₀ ^ (-C.H) * δ := mul_one _
    · obtain ⟨hr_mem, _, _, hP_r_ge, _⟩ := hr_of_b hb
      set r := Real.exp b
      obtain ⟨hbrA, hbrB, _⟩ := hβr r hr_mem.1
      obtain ⟨fd, hfd, hfd_bd, -⟩ := hFdot1 r hbrB.2.1 ν hν x ((hcut_r r hr_mem).2.2.2.trans hx)
      obtain ⟨hμa, -⟩ := hHot1 r hbrA.2.2.2.2.2.2.2 ν hν
      have hfd' : HasDerivAt (fun s => Dyn.profF ν s x) fd (Real.exp b) := by
        have e : (fun s => Dyn.profF ν s x) = fun s => asmF canonK canonK' s ν (mZero canonK canonK' s ν) x :=
          funext fun _ => by unfold Dyn.profF; rw [abs_of_nonneg hx_nn]
        rw [e]; exact hfd
      refine ⟨fd * r, HasDerivAt.comp b hfd' (Real.hasDerivAt_exp b), ?_⟩
      rw [mul_comm]
      have hexp : 1 - (C.H + 1) = -C.H := by ring
      rw [hexp] at hfd_bd
      have hPr_neg : refP ν r ^ (-C.H) ≤ P₀ ^ (-C.H) :=
        Real.rpow_le_rpow_of_nonpos hP₀0 hP_r_ge (by linarith)
      have hpow : (1 + x) ^ (1 + mMu canonK ν (mZero canonK canonK' r ν).2.2.2.1
          (mZero canonK canonK' r ν).2.2.1 / (mZero canonK canonK' r ν).2.2.2.1) ≤
          (1 + x) ^ (5 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      exact hfd_bd.trans (mul_le_mul (mul_le_mul_of_nonneg_left hPr_neg (by norm_num)) hpow
        (by positivity) (by positivity))
  have hF0d_prep := prepFnNorm_and_finite_of_parts (H := C.H) hPs0.le hF0d_X_s hF0d_S hF0d_T
  have hF0d_bd : prepFnNorm as Ps C.H C.Jsp C.Kout
      (fun x => Dyn.profF ν β x - Dyn.profF ν β₀ x) (fun _ => 0) ≤ C_Fa * a₀ * δ * P₀ ^ 2 := by
    refine hF0d_prep.2.trans ?_
    have h1 : √Ps * (12 * CF0 * a₀ * δ * P₀) ≤ 24 * CF0 * a₀ * δ * P₀ ^ 2 := by
      calc √Ps * (12 * CF0 * a₀ * δ * P₀) ≤ (2 * P₀) * (12 * CF0 * a₀ * δ * P₀) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 24 * CF0 * a₀ * δ * P₀ ^ 2 := by ring
    have h2 : Ps ^ C.H * (100000 * P₀ ^ (-C.H) * δ) ≤ 100000 * C4H * a₀ * δ * P₀ ^ 2 := by
      have hP2 : 1 ≤ a₀ * P₀ ^ 2 := by nlinarith only [ha₀1, hP₀1]
      have hδC : 0 ≤ 100000 * δ * C4H := by positivity
      calc Ps ^ C.H * (100000 * P₀ ^ (-C.H) * δ) = 100000 * δ * (Ps ^ C.H * P₀ ^ (-C.H)) := by ring
        _ ≤ 100000 * δ * C4H := by nlinarith only [hPsH_P₀, hδ0]
        _ ≤ 100000 * C4H * a₀ * δ * P₀ ^ 2 := by nlinarith only [hP2, hδC]
    have h3 : 720000 * 512 * a₀ * P₀ * δ ≤ 720000 * 512 * a₀ * δ * P₀ ^ 2 := by
      have hPP2 : P₀ ≤ P₀ ^ 2 := by nlinarith only [hP₀1]
      have haδ : 0 ≤ a₀ * δ := mul_nonneg (by linarith only [ha₀1]) hδ0
      nlinarith only [hPP2, haδ]
    have hcoef : 24 * CF0 + 720000 * 512 + 100000 * C4H ≤ C_Fa := by
      dsimp only [C_Fa]; nlinarith only [hC4H1, hCFa, hCD, hC7, hCF0]
    have haδP : 0 ≤ a₀ * δ * P₀ ^ 2 := by positivity
    nlinarith only [h1, h2, h3, hcoef, haδP]
  -- (6) `Fs - F0 = (refFaU β - refFaU β₀, refFaV β - refFaV β₀)` via MVT in `b = log r`
  have hFad_norm : ‖refColAt ν β as - toX2 as (refFaU ν β₀) (refFaV ν β₀)‖ ≤
      512 * C7 * a₀ ^ 7 * δ * P₀ := by
    have hmv := norm_sub_le_of_hasDerivAt_bound (f := fun b => refColAt ν (Real.exp b) as)
      hlog_le (M := 512 * C7 * a₀ ^ 7 * P₀) fun b hb => ?_
    · rw [Real.exp_log hβ_pos, Real.exp_log hβ₀_pos, ← hδ_eq] at hmv
      change ‖refColAt ν β as - toX2 as (refFaU ν β₀) (refFaV ν β₀)‖ ≤ _ at hmv
      linarith
    · obtain ⟨hr_mem, ha_r_ge, ha_r_le, _, hP_r_le⟩ := hr_of_b hb
      set r := Real.exp b
      obtain ⟨hbrA, _, hbrC⟩ := hβr r hr_mem.1
      have hd_r : HasDerivAt (fun t => refColAt ν t as) (r⁻¹ • toX2 as (refFaDotU ν r) (refFaDotV ν r)) (Real.exp b) :=
        (hScDeriv as has0 r hbrC.2.2.2.1).1
      have hd_exp : HasDerivAt (fun b' => refColAt ν (Real.exp b') as)
          (toX2 as (refFaDotU ν r) (refFaDotV ν r)) b := by
        have hcomp := HasDerivAt.scomp b hd_r (Real.hasDerivAt_exp b)
        refine hcomp.congr_deriv ?_
        rw [smul_smul, mul_inv_cancel₀ (Real.exp_pos b).ne', one_smul]
      refine ⟨toX2 as (refFaDotU ν r) (refFaDotV ν r), hd_exp, ?_⟩
      obtain ⟨-, hH7_int, hH7_X, -, -⟩ := hH7 r hbrA.2.2.2.1 ν hν
      have hdot_eq : ∀ x > (0 : ℝ),
          refFaDotU ν r x ^ 2 + refFaDotV ν r x ^ 2 =
            (x * (r * deriv (fun s => asmF' canonK canonK' s ν (mZero canonK canonK' s ν) x) r)) ^ 2 +
            (x * (r * deriv (fun s => asmW' canonK canonK' s ν (mZero canonK canonK' s ν) x) r)) ^ 2 := by
        intro x hx
        have eU : refFaDotU ν r x = -(x * (r * deriv (fun s => asmF' canonK canonK' s ν (mZero canonK canonK' s ν) x) r)) := by
          unfold refFaDotU refDot
          have hfun : (fun s => refFaU ν s x) =
              fun s => -(x * asmF' canonK canonK' s ν (mZero canonK canonK' s ν) x) :=
            funext fun s => by unfold refFaU Dyn.profF'; simp [hx.le]
          rw [hfun, deriv.fun_neg, deriv_const_mul_field x]; ring
        have eV : refFaDotV ν r x = -(x * (r * deriv (fun s => asmW' canonK canonK' s ν (mZero canonK canonK' s ν) x) r)) := by
          unfold refFaDotV refDot
          have hfun : (fun s => refFaV ν s x) =
              fun s => -(x * asmW' canonK canonK' s ν (mZero canonK canonK' s ν) x) - 2 :=
            funext fun s => by unfold refFaV Dyn.profW'; simp [hx.le]
          rw [hfun, deriv_sub_const, deriv.fun_neg, deriv_const_mul_field x]; ring
        rw [eU, eV, neg_sq, neg_sq]
      have hdot_int_r : IntegrableOn (fun x => (refFaDotU ν r x ^ 2 + refFaDotV ν r x ^ 2) * gw (refA ν r) x) (Ioi 0) :=
        hH7_int.congr_fun (fun x hx => by rw [hdot_eq x hx]; rfl) measurableSet_Ioi
      have hcu_r := (JointC1.slices hJcU hbrC.2.2.2.1).2
      have hcv_r := (JointC1.slices hJcV hbrC.2.2.2.1).2
      have har0 : 0 < refA ν r := by linarith
      have hmu_r : MemLp (fun x => (refFaDotU ν r x : ℂ)) 2 (ouMeasure (refA ν r)) :=
        memLp_ouMeasure_of_gw ((hcu_r.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
          (Integrable.mono' hdot_int_r
            (((hcu_r.mono Ioi_subset_Ici_self).pow 2).mul (continuous_gw _).continuousOn
              |>.aestronglyMeasurable measurableSet_Ioi)
            (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
                rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos _ _).le)]
                exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (refFaDotV ν r x)]) (gw_pos _ _).le))
      have hmv_r : MemLp (fun x => (refFaDotV ν r x : ℂ)) 2 (ouMeasure (refA ν r)) :=
        memLp_ouMeasure_of_gw ((hcv_r.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
          (Integrable.mono' hdot_int_r
            (((hcv_r.mono Ioi_subset_Ici_self).pow 2).mul (continuous_gw _).continuousOn
              |>.aestronglyMeasurable measurableSet_Ioi)
            (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
                rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos _ _).le)]
                exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (refFaDotU ν r x)]) (gw_pos _ _).le))
      refine (norm_toX2_mono har0 ha_r_le hmu_r hmv_r).trans ?_
      have hprod_le : ‖toX2 (refA ν r) (refFaDotU ν r) (refFaDotV ν r)‖ ≤
          √(∫ x in Ioi (0 : ℝ), (refFaDotU ν r x ^ 2 + refFaDotV ν r x ^ 2) * gw (refA ν r) x) := by
        rw [sqrt_int_sq_add_eq hmu_r hmv_r]
        unfold toX2; rw [Prod.norm_def]
        refine max_le ?_ ?_
        · exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
        · exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
      refine hprod_le.trans ?_
      have hX_r : √(∫ x in Ioi (0 : ℝ), (refFaDotU ν r x ^ 2 + refFaDotV ν r x ^ 2) * gw (refA ν r) x) ≤
          C7 * refA ν r ^ 7 * refP ν r := by
        rw [setIntegral_congr_fun measurableSet_Ioi fun x hx => by rw [hdot_eq x hx]]
        exact hH7_X
      refine hX_r.trans ?_
      have har7 : refA ν r ^ 7 ≤ 128 * a₀ ^ 7 := by
        calc refA ν r ^ 7 ≤ (2 * a₀) ^ 7 := pow_le_pow_left₀ har0.le (by linarith) 7
          _ = 128 * a₀ ^ 7 := by ring
      calc C7 * refA ν r ^ 7 * refP ν r ≤ C7 * (128 * a₀ ^ 7) * (4 * P₀) :=
            mul_le_mul (mul_le_mul_of_nonneg_left har7 hC7) hP_r_le (by linarith) (by positivity)
        _ = 512 * C7 * a₀ ^ 7 * P₀ := by ring
  have hFad_X_s : √(∫ x in Ioi (0 : ℝ),
      ((refFaU ν β x - refFaU ν β₀ x) ^ 2 + (refFaV ν β x - refFaV ν β₀ x) ^ 2) * gw as x) ≤
      1024 * C7 * a₀ ^ 7 * δ * P₀ := by
    have hFs_int_eq : IntegrableOn (fun x => (refFaU ν β x ^ 2 + refFaV ν β x ^ 2) * gw as x) (Ioi 0) :=
      (hFa β hbsA.1 ν hν).2.1.congr_fun (fun x hx => by
        have hx0 : 0 ≤ x := le_of_lt hx
        unfold refFaU refFaV Dyn.profF' Dyn.profW'; simp only [hx0, ↓reduceIte]
        have e : (-(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) - 2) ^ 2 =
            (x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2) ^ 2 := by ring
        rw [neg_sq, e]; rfl) measurableSet_Ioi
    have hmu_s : MemLp (fun x => (refFaU ν β x : ℂ)) 2 (ouMeasure as) :=
      memLp_ouMeasure_of_gw (((JointC1.slices hJcU hbsC.2.2.2.1).1.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
        (Integrable.mono' hFs_int_eq
          ((((JointC1.slices hJcU hbsC.2.2.2.1).1.mono Ioi_subset_Ici_self).pow 2).mul (continuous_gw _).continuousOn
            |>.aestronglyMeasurable measurableSet_Ioi)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
              rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos _ _).le)]
              exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (refFaV ν β x)]) (gw_pos _ _).le))
    have hmv_s : MemLp (fun x => (refFaV ν β x : ℂ)) 2 (ouMeasure as) :=
      memLp_ouMeasure_of_gw (((JointC1.slices hJcV hbsC.2.2.2.1).1.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
        (Integrable.mono' hFs_int_eq
          ((((JointC1.slices hJcV hbsC.2.2.2.1).1.mono Ioi_subset_Ici_self).pow 2).mul (continuous_gw _).continuousOn
            |>.aestronglyMeasurable measurableSet_Ioi)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
              rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos _ _).le)]
              exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (refFaU ν β x)]) (gw_pos _ _).le))
    have hmu_0_0 : MemLp (fun x => (refFaU ν β₀ x : ℂ)) 2 (ouMeasure a₀) :=
      memLp_ouMeasure_of_gw (((JointC1.slices hJcU hb0C.2.2.2.1).1.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
        (Integrable.mono' hF0_int_eq
          ((((JointC1.slices hJcU hb0C.2.2.2.1).1.mono Ioi_subset_Ici_self).pow 2).mul (continuous_gw _).continuousOn
            |>.aestronglyMeasurable measurableSet_Ioi)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
              rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos _ _).le)]
              exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (refFaV ν β₀ x)]) (gw_pos _ _).le))
    have hmv_0_0 : MemLp (fun x => (refFaV ν β₀ x : ℂ)) 2 (ouMeasure a₀) :=
      memLp_ouMeasure_of_gw (((JointC1.slices hJcV hb0C.2.2.2.1).1.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
        (Integrable.mono' hF0_int_eq
          ((((JointC1.slices hJcV hb0C.2.2.2.1).1.mono Ioi_subset_Ici_self).pow 2).mul (continuous_gw _).continuousOn
            |>.aestronglyMeasurable measurableSet_Ioi)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
              rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos _ _).le)]
              exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (refFaU ν β₀ x)]) (gw_pos _ _).le))
    have hmu_0 := (norm_toLpOU_mono (by linarith : 0 < a₀) ha0_le_as hmu_0_0).1
    have hmv_0 := (norm_toLpOU_mono (by linarith : 0 < a₀) ha0_le_as hmv_0_0).1
    have hsubU : MemLp (fun x => ((refFaU ν β x - refFaU ν β₀ x : ℝ) : ℂ)) 2 (ouMeasure as) := by
      convert hmu_s.sub hmu_0 using 1; ext x; simp
    have hsubV : MemLp (fun x => ((refFaV ν β x - refFaV ν β₀ x : ℝ) : ℂ)) 2 (ouMeasure as) := by
      convert hmv_s.sub hmv_0 using 1; ext x; simp
    have hsub_eq : toX2 as (fun x => refFaU ν β x - refFaU ν β₀ x) (fun x => refFaV ν β x - refFaV ν β₀ x) =
        refColAt ν β as - toX2 as (refFaU ν β₀) (refFaV ν β₀) := by
      have h := toX2_add_smul (a := as) 1 (-1) hmu_s hmv_s hmu_0 hmv_0
      have e1 : (fun x => 1 * refFaU ν β x + -1 * refFaU ν β₀ x) = fun x => refFaU ν β x - refFaU ν β₀ x :=
        funext fun _ => by ring
      have e2 : (fun x => 1 * refFaV ν β x + -1 * refFaV ν β₀ x) = fun x => refFaV ν β x - refFaV ν β₀ x :=
        funext fun _ => by ring
      rw [e1, e2] at h; rw [h]
      have hrc : toX2 as (refFaU ν β) (refFaV ν β) = refColAt ν β as := by
        refine Prod.ext (congrArg (R10.toLpOU as) (funext fun x => ?_))
          (congrArg (R10.toLpOU as) (funext fun x => ?_))
        · unfold refFaU; push_cast; ring
        · unfold refFaV; push_cast; ring
      rw [hrc]; simp [sub_eq_add_neg]
    refine (sqrt_int_sq_add_le_norm_toX2 hsubU hsubV).trans ?_
    rw [hsub_eq]
    have hsq2 : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    calc √2 * ‖refColAt ν β as - toX2 as (refFaU ν β₀) (refFaV ν β₀)‖
        ≤ 2 * (512 * C7 * a₀ ^ 7 * δ * P₀) :=
          mul_le_mul hsq2 hFad_norm (norm_nonneg _) (by norm_num)
      _ = 1024 * C7 * a₀ ^ 7 * δ * P₀ := by ring
  have hFad_S : ∀ x ∈ Icc (0 : ℝ) 3,
      |refFaU ν β x - refFaU ν β₀ x| + |refFaV ν β x - refFaV ν β₀ x| ≤
        1024 * C7 * a₀ ^ 7 * P₀ * δ := by
    intro x hx
    have hmvU := abs_sub_le_of_hasDerivAt_bound (f := fun b => refFaU ν (Real.exp b) x)
      hlog_le (M := 512 * C7 * a₀ ^ 7 * P₀) fun b hb => ?_
    · have hmvV := abs_sub_le_of_hasDerivAt_bound (f := fun b => refFaV ν (Real.exp b) x)
        hlog_le (M := 512 * C7 * a₀ ^ 7 * P₀) fun b hb => ?_
      · rw [Real.exp_log hβ_pos, Real.exp_log hβ₀_pos, ← hδ_eq] at hmvU hmvV
        linarith
      · obtain ⟨hr_mem, ha_r_ge, ha_r_le, _, hP_r_le⟩ := hr_of_b hb
        set r := Real.exp b
        obtain ⟨hbrA, _, hbrC⟩ := hβr r hr_mem.1
        have hd : HasDerivAt (fun s => refFaV ν s x) (deriv (fun s => refFaV ν s x) r) (Real.exp b) :=
          hJcV.2.1 r hbrC.2.2.2.1 x hx.1
        refine ⟨deriv (fun s => refFaV ν s x) r * r, HasDerivAt.comp b hd (Real.hasDerivAt_exp b), ?_⟩
        rw [mul_comm]
        have hpt := (hH7 r hbrA.2.2.2.1 ν hν).1 x hx
        have eV : |r * deriv (fun s => refFaV ν s x) r| =
            |x * (r * deriv (fun s => asmW' canonK canonK' s ν (mZero canonK canonK' s ν) x) r)| := by
          have hfun : (fun s => refFaV ν s x) =
              fun s => -(x * asmW' canonK canonK' s ν (mZero canonK canonK' s ν) x) - 2 :=
            funext fun s => by unfold refFaV Dyn.profW'; simp [hx.1]
          rw [hfun, deriv_sub_const, deriv.fun_neg, deriv_const_mul_field x]
          rw [show r * -(x * deriv (fun s => asmW' canonK canonK' s ν (mZero canonK canonK' s ν) x) r) =
            -(x * (r * deriv (fun s => asmW' canonK canonK' s ν (mZero canonK canonK' s ν) x) r)) by ring, abs_neg]
        rw [eV]
        change |x * (r * deriv (fun s => asmF' canonK canonK' s ν (mZero canonK canonK' s ν) x) r)| +
          |x * (r * deriv (fun s => asmW' canonK canonK' s ν (mZero canonK canonK' s ν) x) r)| ≤
          C7 * refA ν r ^ 7 * refP ν r at hpt
        have h1 : |x * (r * deriv (fun s => asmW' canonK canonK' s ν (mZero canonK canonK' s ν) x) r)| ≤
            C7 * refA ν r ^ 7 * refP ν r := by
          linarith only [hpt, abs_nonneg (x * (r * deriv (fun s => asmF' canonK canonK' s ν (mZero canonK canonK' s ν) x) r))]
        have har7 : refA ν r ^ 7 ≤ 128 * a₀ ^ 7 := by
          calc refA ν r ^ 7 ≤ (2 * a₀) ^ 7 := pow_le_pow_left₀ (by linarith) (by linarith) 7
            _ = 128 * a₀ ^ 7 := by ring
        calc _ ≤ C7 * refA ν r ^ 7 * refP ν r := h1
          _ ≤ C7 * (128 * a₀ ^ 7) * (4 * P₀) :=
              mul_le_mul (mul_le_mul_of_nonneg_left har7 hC7) hP_r_le (by linarith) (by positivity)
          _ = 512 * C7 * a₀ ^ 7 * P₀ := by ring
    · obtain ⟨hr_mem, ha_r_ge, ha_r_le, _, hP_r_le⟩ := hr_of_b hb
      set r := Real.exp b
      obtain ⟨hbrA, _, hbrC⟩ := hβr r hr_mem.1
      have hd : HasDerivAt (fun s => refFaU ν s x) (deriv (fun s => refFaU ν s x) r) (Real.exp b) :=
        hJcU.2.1 r hbrC.2.2.2.1 x hx.1
      refine ⟨deriv (fun s => refFaU ν s x) r * r, hd.comp b (Real.hasDerivAt_exp b), ?_⟩
      rw [mul_comm]
      have hpt := (hH7 r hbrA.2.2.2.1 ν hν).1 x hx
      have eU : |r * deriv (fun s => refFaU ν s x) r| =
          |x * (r * deriv (fun s => asmF' canonK canonK' s ν (mZero canonK canonK' s ν) x) r)| := by
        have hfun : (fun s => refFaU ν s x) =
            fun s => -(x * asmF' canonK canonK' s ν (mZero canonK canonK' s ν) x) :=
          funext fun s => by unfold refFaU Dyn.profF'; simp [hx.1]
        rw [hfun, deriv.fun_neg, deriv_const_mul_field x]
        rw [show r * -(x * deriv (fun s => asmF' canonK canonK' s ν (mZero canonK canonK' s ν) x) r) =
          -(x * (r * deriv (fun s => asmF' canonK canonK' s ν (mZero canonK canonK' s ν) x) r)) by ring, abs_neg]
      rw [eU]
      change |x * (r * deriv (fun s => asmF' canonK canonK' s ν (mZero canonK canonK' s ν) x) r)| +
        |x * (r * deriv (fun s => asmW' canonK canonK' s ν (mZero canonK canonK' s ν) x) r)| ≤
        C7 * refA ν r ^ 7 * refP ν r at hpt
      have h1 : |x * (r * deriv (fun s => asmF' canonK canonK' s ν (mZero canonK canonK' s ν) x) r)| ≤
          C7 * refA ν r ^ 7 * refP ν r := by
        linarith only [hpt, abs_nonneg (x * (r * deriv (fun s => asmW' canonK canonK' s ν (mZero canonK canonK' s ν) x) r))]
      have har7 : refA ν r ^ 7 ≤ 128 * a₀ ^ 7 := by
        calc refA ν r ^ 7 ≤ (2 * a₀) ^ 7 := pow_le_pow_left₀ (by linarith) (by linarith) 7
          _ = 128 * a₀ ^ 7 := by ring
      calc _ ≤ C7 * refA ν r ^ 7 * refP ν r := h1
        _ ≤ C7 * (128 * a₀ ^ 7) * (4 * P₀) :=
            mul_le_mul (mul_le_mul_of_nonneg_left har7 hC7) hP_r_le (by linarith) (by positivity)
        _ = 512 * C7 * a₀ ^ 7 * P₀ := by ring
  have hFad_T : ∀ x ≥ cutPoint C.Kout Ps,
      (1 + x) ^ (-C.Jsp) * |refFaU ν β x - refFaU ν β₀ x| ≤ 2000000 * P₀ ^ (-C.H) * δ := by
    intro x hx
    have hx_nn : 0 ≤ x := hcut_pos_s.trans hx
    have hmv := abs_sub_le_of_hasDerivAt_bound (f := fun b => refFaU ν (Real.exp b) x)
      hlog_le (M := 2000000 * P₀ ^ (-C.H) * (1 + x) ^ 3) fun b hb => ?_
    · rw [Real.exp_log hβ_pos, Real.exp_log hβ₀_pos, ← hδ_eq] at hmv
      calc (1 + x) ^ (-C.Jsp) * |refFaU ν β x - refFaU ν β₀ x|
          ≤ (1 + x) ^ (-C.Jsp) * (2000000 * P₀ ^ (-C.H) * (1 + x) ^ 3 * δ) :=
            mul_le_mul_of_nonneg_left hmv (Real.rpow_nonneg (by linarith) _)
        _ = 2000000 * P₀ ^ (-C.H) * δ * ((1 + x) ^ (-C.Jsp) * (1 + x) ^ (3 : ℝ)) := by
            rw [show (1 + x) ^ (3 : ℝ) = (1 + x) ^ (3 : ℕ) from by rw [← Real.rpow_natCast]; norm_num]; ring
        _ ≤ 2000000 * P₀ ^ (-C.H) * δ * 1 :=
            mul_le_mul_of_nonneg_left (hexpJ hx_nn (by norm_num)) (by positivity)
        _ = 2000000 * P₀ ^ (-C.H) * δ := mul_one _
    · obtain ⟨hr_mem, _, _, hP_r_ge, _⟩ := hr_of_b hb
      set r := Real.exp b
      obtain ⟨hbrA, _, hbrC⟩ := hβr r hr_mem.1
      have hd : HasDerivAt (fun s => refFaU ν s x) (deriv (fun s => refFaU ν s x) r) (Real.exp b) :=
        hJcU.2.1 r hbrC.2.2.2.1 x hx_nn
      refine ⟨deriv (fun s => refFaU ν s x) r * r, hd.comp b (Real.hasDerivAt_exp b), ?_⟩
      rw [mul_comm]
      have eU : |r * deriv (fun s => refFaU ν s x) r| =
          |x * (r * deriv (fun s => asmF' canonK canonK' s ν (mZero canonK canonK' s ν) x) r)| := by
        have hfun : (fun s => refFaU ν s x) =
            fun s => -(x * asmF' canonK canonK' s ν (mZero canonK canonK' s ν) x) :=
          funext fun s => by unfold refFaU Dyn.profF'; simp [hx_nn]
        rw [hfun, deriv.fun_neg, deriv_const_mul_field x]
        rw [show r * -(x * deriv (fun s => asmF' canonK canonK' s ν (mZero canonK canonK' s ν) x) r) =
          -(x * (r * deriv (fun s => asmF' canonK canonK' s ν (mZero canonK canonK' s ν) x) r)) by ring, abs_neg]
      rw [eU]
      have hhot := hFdHot r hbrA.2.2.2.2.1 ν hν x ((hcut_r r hr_mem).2.2.1.trans hx)
      have hPr0 : 0 < refP ν r := lt_of_lt_of_le hP₀0 hP_r_ge
      have hPmul : refP ν r ^ 3 * refP ν r ^ (-(C.H + 3)) = refP ν r ^ (-C.H) := by
        rw [← Real.rpow_natCast (refP ν r) 3, ← Real.rpow_add hPr0]; congr 1; push_cast; ring
      have hPr_neg : refP ν r ^ (-C.H) ≤ P₀ ^ (-C.H) :=
        Real.rpow_le_rpow_of_nonpos hP₀0 hP_r_ge (by linarith)
      change |x * (r * deriv (fun s => asmF' canonK canonK' s ν (mZero canonK canonK' s ν) x) r)| ≤
        2000000 * refP ν r ^ 3 * refP ν r ^ (-(C.H + 3)) * (1 + x) ^ 3 at hhot
      calc _ ≤ 2000000 * (refP ν r ^ 3 * refP ν r ^ (-(C.H + 3))) * (1 + x) ^ 3 := by
            linarith only [hhot]
        _ = 2000000 * refP ν r ^ (-C.H) * (1 + x) ^ 3 := by rw [hPmul]
        _ ≤ 2000000 * P₀ ^ (-C.H) * (1 + x) ^ 3 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPr_neg (by norm_num)) (by positivity)
  have hFad_prep := prepFnNorm_and_finite_of_parts (H := C.H) hPs0.le hFad_X_s hFad_S hFad_T
  have hFad_bd : prepFnNorm as Ps C.H C.Jsp C.Kout
      (fun x => refFaU ν β x - refFaU ν β₀ x) (fun x => refFaV ν β x - refFaV ν β₀ x) ≤
      C_Fa * a₀ ^ 7 * δ * P₀ ^ 2 := by
    refine hFad_prep.2.trans ?_
    have h1 : √Ps * (1024 * C7 * a₀ ^ 7 * δ * P₀) ≤ 2048 * C7 * a₀ ^ 7 * δ * P₀ ^ 2 := by
      calc √Ps * (1024 * C7 * a₀ ^ 7 * δ * P₀) ≤ (2 * P₀) * (1024 * C7 * a₀ ^ 7 * δ * P₀) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 2048 * C7 * a₀ ^ 7 * δ * P₀ ^ 2 := by ring
    have h2 : Ps ^ C.H * (2000000 * P₀ ^ (-C.H) * δ) ≤ 2000000 * C4H * a₀ ^ 7 * δ * P₀ ^ 2 := by
      have ha7 : 1 ≤ a₀ ^ 7 := one_le_pow₀ ha₀1
      have hP2 : 1 ≤ a₀ ^ 7 * P₀ ^ 2 := by nlinarith only [ha7, hP₀1]
      have hδC : 0 ≤ 2000000 * δ * C4H := by positivity
      calc Ps ^ C.H * (2000000 * P₀ ^ (-C.H) * δ) = 2000000 * δ * (Ps ^ C.H * P₀ ^ (-C.H)) := by ring
        _ ≤ 2000000 * δ * C4H := by nlinarith only [hPsH_P₀, hδ0]
        _ ≤ 2000000 * C4H * a₀ ^ 7 * δ * P₀ ^ 2 := by nlinarith only [hP2, hδC]
    have h3 : 1024 * C7 * a₀ ^ 7 * P₀ * δ ≤ 1024 * C7 * a₀ ^ 7 * δ * P₀ ^ 2 := by
      have hPP2 : P₀ ≤ P₀ ^ 2 := by nlinarith only [hP₀1]
      have haδ : 0 ≤ C7 * a₀ ^ 7 * δ := by positivity
      nlinarith only [hPP2, haδ]
    have hcoef : 2048 * C7 + 1024 * C7 + 2000000 * C4H ≤ C_Fa := by
      dsimp only [C_Fa]; nlinarith only [hC4H1, hCFa, hCD, hC7, hCF0]
    have haδP : 0 ≤ a₀ ^ 7 * δ * P₀ ^ 2 := by positivity
    nlinarith only [h1, h2, h3, hcoef, haδP]
  have hFad_norm_bd : ‖refColAt ν β as - toX2 as (refFaU ν β₀) (refFaV ν β₀)‖ ≤
      C_Fa * a₀ ^ 7 * δ * P₀ := by
    refine hFad_norm.trans ?_
    have h512 : 512 * C7 ≤ C_Fa := by dsimp only [C_Fa]; nlinarith only [hC4H1, hCFa, hCD, hC7, hCF0]
    have hpos : 0 ≤ a₀ ^ 7 * δ * P₀ := by positivity
    nlinarith only [h512, hpos]
  exact ⟨⟨hF0_prep.1, hF0_bd⟩, ⟨hE11_prep.1, hE11_bd⟩, ⟨hDF_prep.1, hDF_bd⟩,
    ⟨hF0s_prep.1, hF0s_bd⟩, ⟨hF0d_prep.1, hF0d_bd⟩, ⟨hFad_norm_bd, hFad_prep.1, hFad_bd⟩⟩

end ThermoBlowup.Dyn.Final.T
