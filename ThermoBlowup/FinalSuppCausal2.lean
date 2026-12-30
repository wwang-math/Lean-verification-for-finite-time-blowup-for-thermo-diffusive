import ThermoBlowup.FinA1
import ThermoBlowup.FinB5a
import ThermoBlowup.DynVIIA10
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Batteries.Tactic.OpenPrivate

/-!
# Proposition `ct17:causal`, part (iii): row A8

The identity `(ct17:A8)` for the causal kernel of the source `(Q_sF_s, 0)` and the bound of the causal integral of the
row `γ_tQ_tF_t`, `|γ_t| ≤ γ_*`, in `𝒴_s` and in `X²_s` (supplement to `FinB5a.lean`).
-/

open Real Set Filter Topology MeasureTheory
open scoped Convolution

namespace ThermoBlowup.Dyn.Final

open ThermoBlowup ThermoBlowup.Dyn
open private refF0_prep_at_Kout from ThermoBlowup.DynVIIA5

/-- Tonelli's theorem in the form used for `(ct17:A8)`: for `g ≥ 0` integrable on `(0, ∞)`,
`∫_0^∞ ∫_0^∞ e^{−2aσ} g(τ + σ) dσ dτ ≤ (2a)⁻¹ ∫_0^∞ g`. -/
theorem tail_convolution_bound {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ} (hg0 : ∀ u, 0 ≤ g u)
    (hg : IntegrableOn g (Ioi 0)) :
    IntegrableOn (fun τ => ∫ σ in Ioi (0 : ℝ), Real.exp (-(2 * a * σ)) * g (τ + σ)) (Ioi 0) ∧
    (∫ τ in Ioi (0 : ℝ), ∫ σ in Ioi (0 : ℝ), Real.exp (-(2 * a * σ)) * g (τ + σ)) ≤
      (2 * a)⁻¹ * ∫ u in Ioi (0 : ℝ), g u := by
  have h2a : 0 < 2 * a := by positivity
  set f : ℝ → ℝ := (Iic (0 : ℝ)).indicator fun t => Real.exp (2 * a * t)
  set G : ℝ → ℝ := (Ioi (0 : ℝ)).indicator g
  have hf : Integrable f := (integrable_indicator_iff measurableSet_Iic).mpr (integrableOn_exp_mul_Iic h2a 0)
  have hG : Integrable G := (integrable_indicator_iff measurableSet_Ioi).mpr hg
  have hf0 : ∀ t, 0 ≤ f t := fun t => indicator_nonneg (fun _ _ => (Real.exp_pos _).le) t
  have hG0 : ∀ t, 0 ≤ G t := fun t => indicator_nonneg (fun _ _ => hg0 _) t
  have hconv : ∀ τ > 0, (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] G) τ =
      ∫ σ in Ioi (0 : ℝ), Real.exp (-(2 * a * σ)) * g (τ + σ) := by
    intro τ hτ
    rw [convolution_def]
    have h1 : (fun t => (ContinuousLinearMap.mul ℝ ℝ) (f t) (G (τ - t))) =
        (Iic (0 : ℝ)).indicator fun t => Real.exp (2 * a * t) * G (τ - t) := by
      funext t
      simp only [ContinuousLinearMap.mul_apply']
      by_cases ht : t ∈ Iic (0 : ℝ)
      · simp only [f, indicator_of_mem ht]
      · simp only [f, indicator_of_notMem ht, zero_mul]
    rw [h1, integral_indicator measurableSet_Iic]
    have h2 := integral_comp_neg_Ioi (0 : ℝ) fun t => Real.exp (2 * a * t) * G (τ - t)
    rw [neg_zero] at h2
    rw [← h2]
    refine setIntegral_congr_fun measurableSet_Ioi fun σ hσ => ?_
    have hσ0 : (0 : ℝ) < σ := hσ
    have hmem : τ + σ ∈ Ioi (0 : ℝ) := by rw [mem_Ioi]; linarith
    rw [show G (τ - -σ) = g (τ + σ) by rw [sub_neg_eq_add]; exact indicator_of_mem hmem _]
    congr 2; ring
  have hci : Integrable (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] G) := hf.integrable_convolution _ hG
  have hc0 : ∀ τ, 0 ≤ (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] G) τ := fun τ =>
    integral_nonneg fun t => mul_nonneg (hf0 t) (hG0 _)
  have hint : ∫ τ, (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] G) τ = (2 * a)⁻¹ * ∫ u in Ioi (0 : ℝ), g u := by
    rw [integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hf hG]
    simp only [ContinuousLinearMap.mul_apply']
    rw [integral_indicator measurableSet_Iic, integral_indicator measurableSet_Ioi,
      integral_exp_mul_Iic h2a 0]
    simp
  refine ⟨hci.integrableOn.congr_fun (fun τ hτ => hconv τ hτ) measurableSet_Ioi, ?_⟩
  rw [← hint, ← setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : τ ∈ Ioi (0 : ℝ)) => hconv τ hτ]
  exact setIntegral_le_integral hci (Eventually.of_forall hc0)

section CausalA8

variable {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}

/-- The projected source `(QF, 0)` in the frozen kernel, against `(F, 0)` and the central impulses `(φ_i, 0)`. -/
theorem splitKernel_projComp (S : FiveModeData ν β a wPin D) (F : H2Space a) (τ : ℝ) :
    S.splitKernel τ (S.projComp F, 0) = S.splitKernel τ (F, 0) +
      ((-(S.psi .weak F)) • S.splitKernel τ ((S.phi .weak : H2Space a), 0) +
        (-(S.psi .amp F)) • S.splitKernel τ ((S.phi .amp : H2Space a), 0)) := by
  have hpc : S.projComp F = F - (S.psi .weak F • (S.phi .weak : H2Space a) + S.psi .amp F • (S.phi .amp : H2Space a)) := by
    unfold FiveModeData.projComp
    rw [sub_apply, ContinuousLinearMap.id_apply, VIIA.projCentral_eq_sum]
    simp [centralModes]
  have hpair : (S.projComp F, (0 : ℂ)) = (F, (0 : ℂ)) +
      ((-(S.psi .weak F)) • ((S.phi .weak : H2Space a), (0 : ℂ)) +
        (-(S.psi .amp F)) • ((S.phi .amp : H2Space a), (0 : ℂ))) := by
    rw [hpc]
    ext1
    · change F - (S.psi .weak F • (S.phi .weak : H2Space a) + S.psi .amp F • (S.phi .amp : H2Space a)) =
        F + ((-(S.psi .weak F)) • (S.phi .weak : H2Space a) + (-(S.psi .amp F)) • (S.phi .amp : H2Space a))
      rw [neg_smul, neg_smul]; abel
    · simp
  rw [hpair, VIIA.splitKernel_add, VIIA.splitKernel_add, VIIA.splitKernel_smul, VIIA.splitKernel_smul]

/-- Triangle inequality for the `𝒴` norm in the form used for projected sources. -/
theorem augYNorm_three_le (S : FiveModeData ν β a wPin D) (M : ℝ) {v₀ v₁ v₂ : AugSpace a} {c₁ c₂ : ℂ} {d : ℝ}
    (h₀ : R10.pairFormDomain D.ha v₀.1) (h₁ : R10.pairFormDomain D.ha v₁.1) (h₂ : R10.pairFormDomain D.ha v₂.1)
    (hc₁ : ‖c₁‖ ≤ d) (hc₂ : ‖c₂‖ ≤ d) :
    S.augYNorm M (v₀ + (c₁ • v₁ + c₂ • v₂)) ≤ S.augYNorm M v₀ + (d * S.augYNorm M v₁ + d * S.augYNorm M v₂) := by
  have e₁ : R10.pairFormDomain D.ha (c₁ • v₁).1 := h₁.smul c₁
  have e₂ : R10.pairFormDomain D.ha (c₂ • v₂).1 := h₂.smul c₂
  have e₁₂ : R10.pairFormDomain D.ha (c₁ • v₁ + c₂ • v₂).1 := e₁.add e₂
  have t₁ := VIIA.augYNorm_add_le S M h₀ e₁₂
  have t₂ := VIIA.augYNorm_add_le S M e₁ e₂
  have t₃ := (VIIA.augYNorm_smul_le_of S M c₁ h₁).trans
    (mul_le_mul_of_nonneg_right hc₁ (VIIA.augYNorm_nonneg_of S M v₁))
  have t₄ := (VIIA.augYNorm_smul_le_of S M c₂ h₂).trans
    (mul_le_mul_of_nonneg_right hc₂ (VIIA.augYNorm_nonneg_of S M v₂))
  linarith only [t₁, t₂, t₃, t₄]

/-- The `𝒴` norm is absolutely homogeneous on form-domain vectors. -/
theorem augYNorm_smul_eq (S : FiveModeData ν β a wPin D) (M : ℝ) (c : ℂ) {x : AugSpace a}
    (hx : R10.pairFormDomain D.ha x.1) : S.augYNorm M (c • x) = ‖c‖ * S.augYNorm M x := by
  refine le_antisymm (VIIA.augYNorm_smul_le_of S M c hx) ?_
  by_cases hc : c = 0
  · rw [hc, norm_zero, zero_mul]; exact VIIA.augYNorm_nonneg_of S M _
  · have hcx : R10.pairFormDomain D.ha (c • x).1 := hx.smul c
    have h := VIIA.augYNorm_smul_le_of S M c⁻¹ hcx
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul, norm_inv] at h
    have hn : 0 < ‖c‖ := norm_pos_iff.mpr hc
    calc ‖c‖ * S.augYNorm M x ≤ ‖c‖ * (‖c‖⁻¹ * S.augYNorm M (c • x)) := mul_le_mul_of_nonneg_left h hn.le
      _ = S.augYNorm M (c • x) := by rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]

private lemma integral_three {f g h : ℝ → ℝ} (d : ℝ) (hf : Integrable f) (hg : Integrable g) (hh : Integrable h) :
    (∫ t, (f t + (d * g t + d * h t))) = (∫ t, f t) + (d * (∫ t, g t) + d * ∫ t, h t) := by
  have h1 : Integrable (fun t => d * g t + d * h t) := (hg.const_mul d).add (hh.const_mul d)
  rw [integral_add hf h1, integral_add (hg.const_mul d) (hh.const_mul d), integral_const_mul, integral_const_mul]

/-- Kernel moments of the projected source from those of the source and of the central impulses. -/
theorem projected_kernel_moments (S : FiveModeData ν β a wPin D) (C : CutsData)
    (hP : 1 < refP ν β) (hc : innerC0 < refP ν β) (F : H2Space a) {IY IX JY JX d : ℝ}
    (hd : ∀ i ∈ centralModes, ‖S.psi i F‖ ≤ d)
    (h1 : Integrable fun τ => S.augYNorm C.M (S.splitKernel τ (F, 0)))
    (h2 : Integrable fun τ => ‖(S.splitKernel τ (F, 0)).1‖)
    (h1' : (∫ τ, S.augYNorm C.M (S.splitKernel τ (F, 0))) ≤ IY)
    (h2' : (∫ τ, ‖(S.splitKernel τ (F, 0)).1‖) ≤ IX)
    (h3 : ∀ i ∈ centralModes, Integrable fun τ => S.augYNorm C.M (S.splitKernel τ ((S.phi i : H2Space a), 0)))
    (h4 : ∀ i ∈ centralModes, Integrable fun τ => ‖(S.splitKernel τ ((S.phi i : H2Space a), 0)).1‖)
    (h3' : ∀ i ∈ centralModes, (∫ τ, S.augYNorm C.M (S.splitKernel τ ((S.phi i : H2Space a), 0))) ≤ JY)
    (h4' : ∀ i ∈ centralModes, (∫ τ, ‖(S.splitKernel τ ((S.phi i : H2Space a), 0)).1‖) ≤ JX) :
    Integrable (fun τ => S.augYNorm C.M (S.splitKernel τ (S.projComp F, 0))) ∧
    Integrable (fun τ => ‖(S.splitKernel τ (S.projComp F, 0)).1‖) ∧
    (∫ τ, S.augYNorm C.M (S.splitKernel τ (S.projComp F, 0))) ≤ IY + 2 * (d * JY) ∧
    (∫ τ, ‖(S.splitKernel τ (S.projComp F, 0)).1‖) ≤ IX + 2 * (d * JX) := by
  have hw : ModeIdx.weak ∈ centralModes := by simp [centralModes]
  have hamp : ModeIdx.amp ∈ centralModes := by simp [centralModes]
  have hd0 : 0 ≤ d := (norm_nonneg _).trans (hd _ hw)
  have hPhi : ∀ j ∈ unstableModes, S.PhiAug j ∈ SemigroupReal.augDom D.ha := fun j _ =>
    Submodule.mem_prod.mpr ⟨Submodule.sub_mem _ (S.phi j).2 (Submodule.smul_mem _ _ S.hFa_dom), Submodule.mem_top⟩
  have hne : ∀ᵐ τ : ℝ, τ ≠ 0 := by
    rw [ae_iff]; simp
  -- pointwise bounds
  have hYpt : ∀ᵐ τ : ℝ, S.augYNorm C.M (S.splitKernel τ (S.projComp F, 0)) ≤
      S.augYNorm C.M (S.splitKernel τ (F, 0)) +
        (d * S.augYNorm C.M (S.splitKernel τ ((S.phi .weak : H2Space a), 0)) +
          d * S.augYNorm C.M (S.splitKernel τ ((S.phi .amp : H2Space a), 0))) := by
    filter_upwards [hne] with τ hτ
    rw [splitKernel_projComp]
    exact augYNorm_three_le S C.M (VIIA.splitKernel_mem_pairFormDomain S hPhi hτ _)
      (VIIA.splitKernel_mem_pairFormDomain S hPhi hτ _) (VIIA.splitKernel_mem_pairFormDomain S hPhi hτ _)
      (by rw [norm_neg]; exact hd _ hw) (by rw [norm_neg]; exact hd _ hamp)
  have hXpt : ∀ τ : ℝ, ‖(S.splitKernel τ (S.projComp F, 0)).1‖ ≤
      ‖(S.splitKernel τ (F, 0)).1‖ +
        (d * ‖(S.splitKernel τ ((S.phi .weak : H2Space a), 0)).1‖ +
          d * ‖(S.splitKernel τ ((S.phi .amp : H2Space a), 0)).1‖) := by
    intro τ
    rw [splitKernel_projComp, Prod.fst_add, Prod.fst_add, Prod.smul_fst, Prod.smul_fst]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans (add_le_add ?_ ?_)))
    · rw [norm_smul, norm_neg]; exact mul_le_mul_of_nonneg_right (hd _ hw) (norm_nonneg _)
    · rw [norm_smul, norm_neg]; exact mul_le_mul_of_nonneg_right (hd _ hamp) (norm_nonneg _)
  -- measurability
  have hker : AEStronglyMeasurable (fun τ : ℝ => S.splitKernel τ (S.projComp F, 0)) volume := by
    have h := VIIA.aestronglyMeasurable_splitKernel_of S 0 MeasurableSet.univ
      (g := fun _ => ((S.projComp F, 0) : AugSpace a)) aestronglyMeasurable_const
    rw [Measure.restrict_univ] at h
    have h' := h.comp_quasiMeasurePreserving (quasiMeasurePreserving_neg volume)
    refine h'.congr (Eventually.of_forall fun τ => ?_)
    simp only [Function.comp_apply, zero_sub, neg_neg]
  have hmY : AEStronglyMeasurable (fun τ => S.augYNorm C.M (S.splitKernel τ (S.projComp F, 0))) volume := by
    have h := VIIA.aestronglyMeasurable_augYNorm_of_aestronglyMeasurable S C hP hc (E := univ)
      (f := fun τ => S.splitKernel τ (S.projComp F, 0)) (by rwa [Measure.restrict_univ])
      (by rw [Measure.restrict_univ]; exact hne.mono fun τ hτ => VIIA.splitKernel_mem_pairFormDomain S hPhi hτ _)
    rwa [Measure.restrict_univ] at h
  have hmX : AEStronglyMeasurable (fun τ => ‖(S.splitKernel τ (S.projComp F, 0)).1‖) volume :=
    (continuous_fst.comp_aestronglyMeasurable hker).norm
  have hdomY := h1.add (((h3 _ hw).const_mul d).add ((h3 _ hamp).const_mul d))
  have hdomX := h2.add (((h4 _ hw).const_mul d).add ((h4 _ hamp).const_mul d))
  have hiY : Integrable (fun τ => S.augYNorm C.M (S.splitKernel τ (S.projComp F, 0))) :=
    hdomY.mono' hmY (hYpt.mono fun τ h => by rw [Real.norm_of_nonneg (VIIA.augYNorm_nonneg_of S C.M _)]; exact h)
  have hiX : Integrable (fun τ => ‖(S.splitKernel τ (S.projComp F, 0)).1‖) :=
    hdomX.mono' hmX (Eventually.of_forall fun τ => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hXpt τ)
  refine ⟨hiY, hiX, ?_, ?_⟩
  · refine (integral_mono_ae hiY hdomY hYpt).trans ?_
    refine (le_of_eq (integral_three d h1 (h3 _ hw) (h3 _ hamp))).trans ?_
    have e1 := mul_le_mul_of_nonneg_left (h3' _ hw) hd0
    have e2 := mul_le_mul_of_nonneg_left (h3' _ hamp) hd0
    linarith only [h1', e1, e2]
  · refine (integral_mono hiX hdomX fun τ => hXpt τ).trans ?_
    refine (le_of_eq (integral_three d h2 (h4 _ hw) (h4 _ hamp))).trans ?_
    have e1 := mul_le_mul_of_nonneg_left (h4' _ hw) hd0
    have e2 := mul_le_mul_of_nonneg_left (h4' _ hamp) hd0
    linarith only [h2', e1, e2]

/-- The ambient half of `(ct17:A8)`: from the exact identity, the causal kernel of `(QF, 0)` has `X²`-mass at most
`‖j_F‖(2a + P)⁻¹‖F‖P⁻¹ + μa⁻¹I₀`, where `I₀` is the `X²`-mass of the causal kernel of `(QF⁰, 0)`. -/
theorem A8_causal_X_bound (S : FiveModeData ν β a wPin D) {P μ I₀ : ℝ} {Fa QF QF0 : H2Space a} {jF : ℂ}
    (ha : 0 < a) (hP : 0 < P) (hμ : 0 ≤ μ)
    (hid : ∀ τ > 0,
      IntegrableOn (fun σ : ℝ => Real.exp (-(2 * a * σ)) • S.augSemigroup (τ + σ) (S.projStable (QF0, 0)))
        (Ioi (0 : ℝ)) ∧
      S.augSemigroup τ (S.projStable (QF, 0)) =
        (jF / ((2 * a + P : ℝ) : ℂ) * (Real.exp (-(P * τ)) : ℂ)) • (-Fa, 1) -
        ((2 * μ : ℝ) : ℂ) • ∫ σ in Ioi (0 : ℝ),
          Real.exp (-(2 * a * σ)) • S.augSemigroup (τ + σ) (S.projStable (QF0, 0)))
    (hg : IntegrableOn (fun u => ‖(S.splitKernel u (QF0, 0)).1‖) (Ioi 0))
    (hI : (∫ u in Ioi (0 : ℝ), ‖(S.splitKernel u (QF0, 0)).1‖) ≤ I₀)
    (hQ : IntegrableOn (fun τ => ‖(S.splitKernel τ (QF, 0)).1‖) (Ioi 0)) :
    (∫ τ in Ioi (0 : ℝ), ‖(S.splitKernel τ (QF, 0)).1‖) ≤ ‖jF‖ / (2 * a + P) * ‖Fa‖ / P + μ / a * I₀ := by
  have h2aP : 0 < 2 * a + P := by positivity
  set g : ℝ → ℝ := fun u => ‖(S.splitKernel u (QF0, 0)).1‖
  obtain ⟨hTi, hTb⟩ := tail_convolution_bound ha (g := g) (fun u => norm_nonneg _) hg
  have hexp : IntegrableOn (fun τ : ℝ => Real.exp (-P * τ)) (Ioi 0) := integrableOn_exp_mul_Ioi (by linarith) 0
  have hexpv : ∫ τ in Ioi (0 : ℝ), Real.exp (-P * τ) = P⁻¹ := by
    rw [integral_exp_mul_Ioi (by linarith : -P < 0) 0]; simp
  set c : ℝ := ‖jF‖ / (2 * a + P) * ‖Fa‖
  have hpt : ∀ τ ∈ Ioi (0 : ℝ), ‖(S.splitKernel τ (QF, 0)).1‖ ≤
      c * Real.exp (-P * τ) + 2 * μ * ∫ σ in Ioi (0 : ℝ), Real.exp (-(2 * a * σ)) * g (τ + σ) := by
    intro τ hτ
    have hτ0 : (0 : ℝ) < τ := hτ
    obtain ⟨hint, heq⟩ := hid τ hτ0
    have hk : S.splitKernel τ (QF, 0) = S.augSemigroup τ (S.projStable (QF, 0)) := by
      unfold FiveModeData.splitKernel; rw [ite_eq_left hτ0]
    rw [hk, heq, Prod.fst_sub, Prod.smul_fst, Prod.smul_fst]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, norm_neg, norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos h2aP, abs_of_pos (Real.exp_pos _), show -(P * τ) = -P * τ by ring]
      exact le_of_eq (by dsimp only [c]; ring)
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 2 * μ)]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      have hfst : (∫ σ in Ioi (0 : ℝ), Real.exp (-(2 * a * σ)) • S.augSemigroup (τ + σ) (S.projStable (QF0, 0))).1 =
          ∫ σ in Ioi (0 : ℝ), (Real.exp (-(2 * a * σ)) • S.augSemigroup (τ + σ) (S.projStable (QF0, 0))).1 :=
        ((ContinuousLinearMap.fst ℝ (H2Space a) ℂ).integral_comp_comm hint).symm
      rw [hfst]
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      refine setIntegral_congr_fun measurableSet_Ioi fun σ hσ => ?_
      have hσ0 : (0 : ℝ) < σ := hσ
      have hk2 : S.splitKernel (τ + σ) (QF0, 0) = S.augSemigroup (τ + σ) (S.projStable (QF0, 0)) := by
        unfold FiveModeData.splitKernel; rw [ite_eq_left (by linarith : 0 < τ + σ)]
      simp only [g, hk2, Prod.smul_fst, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hR : IntegrableOn (fun τ => c * Real.exp (-P * τ) +
      2 * μ * ∫ σ in Ioi (0 : ℝ), Real.exp (-(2 * a * σ)) * g (τ + σ)) (Ioi 0) :=
    (hexp.const_mul c).add (hTi.const_mul (2 * μ))
  refine (setIntegral_mono_on hQ hR measurableSet_Ioi hpt).trans ?_
  rw [integral_add (hexp.const_mul c) (hTi.const_mul (2 * μ)), integral_const_mul, integral_const_mul, hexpv]
  have h1 : 2 * μ * (∫ τ in Ioi (0 : ℝ), ∫ σ in Ioi (0 : ℝ), Real.exp (-(2 * a * σ)) * g (τ + σ)) ≤
      2 * μ * ((2 * a)⁻¹ * I₀) :=
    mul_le_mul_of_nonneg_left (hTb.trans (mul_le_mul_of_nonneg_left hI (by positivity))) (by linarith)
  have h2 : 2 * μ * ((2 * a)⁻¹ * I₀) = μ / a * I₀ := by field_simp
  have h3 : c * P⁻¹ = ‖jF‖ / (2 * a + P) * ‖Fa‖ / P := by dsimp only [c]; rw [div_eq_mul_inv _ P]
  linarith only [h1, h2, h3]

/-- From the static mass of a causal kernel to a row `γ_t𝖪(s − t)x`, `|γ_t| ≤ γ_*`, on a time interval. -/
theorem causal_row_of_static (S : FiveModeData ν β a wPin D) (x : H2Space a) {N : AugSpace a → ℝ}
    (hN0 : ∀ v, 0 ≤ N v) (hNs : ∀ (c : ℝ) (τ : ℝ), 0 < τ → N ((c : ℂ) • S.splitKernel τ (x, 0)) = |c| * N (S.splitKernel τ (x, 0)))
    {I₀ γstar : ℝ} (hi : IntegrableOn (fun τ => N (S.splitKernel τ (x, 0))) (Ioi 0))
    (hI : (∫ τ in Ioi (0 : ℝ), N (S.splitKernel τ (x, 0))) ≤ I₀)
    {γ : ℝ → ℝ} (hγm : Measurable γ) (hγ : ∀ t, |γ t| ≤ γstar) {s₀ s : ℝ} :
    IntegrableOn (fun t => N (S.causalKernel (s - t) (((γ t : ℝ) : ℂ) • x, 0))) (Ico s₀ s) ∧
    (∫ t in Ico s₀ s, N (S.causalKernel (s - t) (((γ t : ℝ) : ℂ) • x, 0))) ≤ γstar * I₀ := by
  have hγ0 : 0 ≤ γstar := (abs_nonneg _).trans (hγ 0)
  have heq : ∀ t ∈ Ico s₀ s, |γ t| * N (S.splitKernel (s - t) (x, 0)) =
      N (S.causalKernel (s - t) (((γ t : ℝ) : ℂ) • x, 0)) := by
    intro t ht
    have hpos : 0 < s - t := sub_pos.mpr ht.2
    have h1 : S.causalKernel (s - t) (((γ t : ℝ) : ℂ) • x, 0) = ((γ t : ℝ) : ℂ) • S.splitKernel (s - t) (x, 0) := by
      have h2 : S.causalKernel (s - t) (((γ t : ℝ) : ℂ) • x, 0) = S.splitKernel (s - t) (((γ t : ℝ) : ℂ) • x, 0) := by
        unfold FiveModeData.causalKernel FiveModeData.splitKernel; rw [ite_eq_left hpos, ite_eq_left hpos]
      rw [h2, ← VIIA.splitKernel_smul]
      exact congrArg _ (Prod.ext rfl (smul_zero _).symm)
    rw [h1, hNs _ _ hpos]
  have hcomp : IntegrableOn (fun t => N (S.splitKernel (s - t) (x, 0))) (Iio s) ∧
      (∫ t in Iio s, N (S.splitKernel (s - t) (x, 0))) = ∫ τ in Ioi (0 : ℝ), N (S.splitKernel τ (x, 0)) := by
    have hmp : MeasurePreserving (fun t : ℝ => s - t) volume volume := Measure.measurePreserving_sub_left volume s
    have hemb : MeasurableEmbedding fun t : ℝ => s - t := (Homeomorph.subLeft s).measurableEmbedding
    have hpre : (fun t : ℝ => s - t) ⁻¹' Ioi 0 = Iio s := by ext t; simp
    refine ⟨?_, ?_⟩
    · have := (hmp.integrableOn_comp_preimage hemb (f := fun τ => N (S.splitKernel τ (x, 0))) (s := Ioi 0)).mpr hi
      rwa [hpre] at this
    · have := hmp.setIntegral_preimage_emb hemb (fun τ => N (S.splitKernel τ (x, 0))) (Ioi 0)
      rwa [hpre] at this
  have hsub : Ico s₀ s ⊆ Iio s := fun t ht => ht.2
  have hbase : IntegrableOn (fun t => N (S.splitKernel (s - t) (x, 0))) (Ico s₀ s) := hcomp.1.mono_set hsub
  have hdom : IntegrableOn (fun t => γstar * N (S.splitKernel (s - t) (x, 0))) (Ico s₀ s) := hbase.const_mul γstar
  have hint : IntegrableOn (fun t => |γ t| * N (S.splitKernel (s - t) (x, 0))) (Ico s₀ s) :=
    hdom.mono' ((continuous_abs.measurable.comp hγm).aestronglyMeasurable.mul hbase.aestronglyMeasurable)
      (Eventually.of_forall fun t => by
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hN0 _))]
        exact mul_le_mul_of_nonneg_right (hγ t) (hN0 _))
  refine ⟨hint.congr_fun heq measurableSet_Ico, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ico heq]
  refine (setIntegral_mono_on hint hdom measurableSet_Ico fun t _ =>
    mul_le_mul_of_nonneg_right (hγ t) (hN0 _)).trans ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ hγ0
  refine (setIntegral_mono_set hcomp.1 (Eventually.of_forall fun t => hN0 _)
    (Eventually.of_forall fun t ht => hsub ht)).trans ?_
  rw [hcomp.2]; exact hI

end CausalA8

/-- A cut `K ≥ 1` lies at a nonnegative abscissa as soon as `P ≥ 10⁸`. -/
theorem cutPoint_nonneg_of_large {K P : ℝ} (hK : 1 ≤ K) (hP : 10 ^ 8 ≤ P) : 0 ≤ cutPoint K P := by
  have hP0 : 0 < P := by linarith only [hP]
  have hlogP8 : 8 ≤ Real.log P := by
    have h1' : Real.exp 8 ≤ P := by
      have he3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith only [this]
      have : Real.exp 1 ^ 8 < 3 ^ 8 := pow_lt_pow_left₀ he3 (Real.exp_pos 1).le (by norm_num)
      rw [← Real.exp_nat_mul] at this; norm_num at this; linarith only [this, hP]
    have := Real.log_le_log (Real.exp_pos 8) h1'; rwa [Real.log_exp] at this
  unfold cutPoint
  linarith only [div_nonneg (by nlinarith only [innerC0_bounds.2, hK, hlogP8] : 0 ≤ K * Real.log P - innerC0) hP0.le]

/-- Removing the weight `|t|^0e^{c|t|}` from a moment bound. -/
theorem unweight_moment {c : ℝ} (hc : 0 ≤ c) {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t)
    (h : Integrable fun t => |t| ^ 0 * Real.exp (c * |t|) * f t) :
    Integrable f ∧ (∫ t, f t) ≤ ∫ t, |t| ^ 0 * Real.exp (c * |t|) * f t := by
  have hle : ∀ t : ℝ, f t ≤ |t| ^ 0 * Real.exp (c * |t|) * f t := fun t => by
    rw [pow_zero, one_mul]
    exact le_mul_of_one_le_left (hf t) (Real.one_le_exp (by positivity))
  have hm : AEStronglyMeasurable f volume := by
    have hrew : f = fun t => Real.exp (-(c * |t|)) * (|t| ^ 0 * Real.exp (c * |t|) * f t) := by
      funext t
      rw [pow_zero, one_mul, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [hrew]
    exact (Real.continuous_exp.comp ((continuous_const.mul continuous_abs).neg)).aestronglyMeasurable.mul
      h.aestronglyMeasurable
  have hi : Integrable f := h.mono' hm (Eventually.of_forall fun t => by
    rw [Real.norm_of_nonneg (hf t)]; exact hle t)
  exact ⟨hi, integral_mono hi h hle⟩

set_option maxHeartbeats 1600000 in
/-- **Proposition `ct17:causal`, (iii).** Row A8 in causal form: for `|γ_t| ≤ γ_*` the causal integral of
`γ_te^{(s−t)B_s}P_s^−(Q_sF_s, 0)` is at most `Nγ_*` in `𝒴_s` and `Nγ_*(P^{−1/2} + μP^{3/2})` in `X_s²`. The exact identity
`(ct17:A8)` is the first part of `B.ct17_causal_final`; the cost of replacing `Q_tF_t` by `Q_sF_s` at nearby times is
the last part of `A.fimiv7_Farow_final`. -/
theorem ct17_A8_causal_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) (hν23 : 2 / 3 < ν)
    (hν : ν⁻¹ < 1 + K.kernelEpsStar) {H : ℝ} (hH : 0 ≤ H) :
    ∃ K₀ : ℝ, ∀ C : CutsData, C.H = H → K₀ ≤ C.Kin →
      ∃ (N : PosPoly) (βstar : ℝ), Φ.β₁ ≤ βstar ∧
        ∀ β (hβ : Φ.β₁ ≤ β), βstar ≤ β →
          let a := refA ν β
          let P := refP ν β
          let μ := refMu ν β
          let S := Φ.PF.five β hβ
          let QF : H2Space a := S.projComp (refColAt ν β a)
          ∀ (γ : ℝ → ℝ) (γstar s₀ s : ℝ), Measurable γ → (∀ t, |γ t| ≤ γstar) →
            IntegrableOn (fun t => S.augYNorm C.M (S.causalKernel (s - t) (((γ t : ℝ) : ℂ) • QF, 0))) (Icc s₀ s) ∧
            IntegrableOn (fun t => ‖(S.causalKernel (s - t) (((γ t : ℝ) : ℂ) • QF, 0)).1‖) (Icc s₀ s) ∧
            (∫ t in Icc s₀ s, S.augYNorm C.M (S.causalKernel (s - t) (((γ t : ℝ) : ℂ) • QF, 0))) ≤
              N.eval a * γstar ∧
            (∫ t in Icc s₀ s, ‖(S.causalKernel (s - t) (((γ t : ℝ) : ℂ) • QF, 0)).1‖) ≤
              N.eval a * γstar * (P ^ (-(1 / 2) : ℝ) + μ * P ^ (3 / 2 : ℝ)) := by
  have hker := K.kernelWindow_at_kernelEpsStar Φ.hwPin
  obtain ⟨K₀, hFarow⟩ := A.fimiv7_Farow_final Φ hν hH
  refine ⟨K₀, fun C hCH hKin => ?_⟩
  obtain ⟨σF, βF, hσF, hβF, _, hmom, _⟩ := hFarow 2 C hCH hKin
  obtain ⟨NF, hNF⟩ := hmom 0
  obtain ⟨σi, βi, Nimp, hσi, hβi, _, himp⟩ := K.central_impulse_moments_final Φ C
  obtain ⟨NFa, βn, hβn, hnorm⟩ := K.ct17_norms_final Φ C
  obtain ⟨σo, βo, hσo, hβo, _, hidq⟩ := K.fimiv7_identification_full_final Φ hker hν C
  obtain ⟨Nq, hNq⟩ := hidq 0
  obtain ⟨Nr, βr, hβr, hrow⟩ := S.central_row_bounds_static_final Φ
  obtain ⟨Np32, βp, _, hp32⟩ := refF0_prep_at_Kout Φ.hν1 Φ.hν2 C
  obtain ⟨Npar, βq, hβq, hpar⟩ := S.fasttransferv4_contour_part4_final Φ hν23.le Φ.hν2
  obtain ⟨N0, βA, hβA, hA8⟩ := B.ct17_causal_part1_final Φ.PF C (VIIA.fimiv7_spectral_proved Φ.PF)
    (K.fimiv7_identification_final Φ hker hν C) (S.fasttransferv4_contour_part4_final Φ)
    (S.uc8_pairings_PF_final Φ C) hν23 Φ.hν2
  obtain ⟨βell, _, hell⟩ := VIIA.refColAt_ouRep_and_ell_eq_one Φ.hwPin
  obtain ⟨βsc, _, hsc⟩ := VIIB.ref_profile_scales Φ.hν1 Φ.hν2
  -- the constants
  let one : PosPoly := PosPoly.const 1 one_pos
  let two : PosPoly := PosPoly.const 2 two_pos
  let NY : PosPoly := NF.add (two.mul ((Nr.mul NFa).mul (Nimp 0)))
  let Nj : PosPoly := one.add (two.mul ((Nr.mul NFa).mul Nr))
  let NI : PosPoly := (Nq.mul Np32).add (two.mul ((Nr.mul Np32).mul (Nimp 0)))
  let NX : PosPoly := (Nj.mul NFa).add NI
  let N : PosPoly := NY.add NX
  set βstar : ℝ := max (max (max (max βF βi) (max βn βo)) (max (max βr βp) (max βq βA))) (max βell βsc)
  refine ⟨N, βstar, hβF.trans ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))),
    fun β hβ hβs => ?_⟩
  have hβF' : βF ≤ β := ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))).trans hβs
  have hβi' : βi ≤ β := ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))).trans hβs
  have hβn' : βn ≤ β := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))).trans hβs
  have hβo' : βo ≤ β := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))).trans hβs
  have hβr' : βr ≤ β := ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))).trans hβs
  have hβp' : βp ≤ β := ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))).trans hβs
  have hβq' : βq ≤ β := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))).trans hβs
  have hβA' : βA ≤ β := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))).trans hβs
  have hβell' : βell ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hβs
  have hβsc' : βsc ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβs
  have hscs := hsc β hβsc'
  have hrows := (hrow β hβ hβr').1
  have hA8s := hA8 β hβ hβA'
  have hnorms := hnorm β hβ hβn'
  have hells := (hell (Φ.PF.five β hβ) hβell').2.2.2
  have hNFs := hNF β hβ hβF'
  have himps := himp β hβ hβi'
  have hNqs := (hNq β hβ hβo').1
  have hp32s := hp32 β hβp'
  have henv := (hpar β hβ hβq').2.2.1
  clear hsc hrow hA8 hnorm hell hNF himp hNq hp32 hpar hmom hidq hFarow
  have ha1 : 1 ≤ refA ν β := by linarith only [hscs.1]
  have ha0 : 0 < refA ν β := by linarith only [ha1]
  have hP8 : 10 ^ 8 ≤ refP ν β := hscs.2.2.2.2.1
  have hP1 : 1 ≤ refP ν β := by linarith only [hP8]
  have hcuts : 0 ≤ cutPoint C.Kout (refP ν β) := cutPoint_nonneg_of_large (by
    rw [C.hKout_eq]; linarith only [C.hKin_gt_prof, C.hH, abs_nonneg innerC0]) hP8
  have hP0 : 0 < refP ν β := by linarith only [hP1]
  have hμ0 : 0 < refMu ν β := hscs.2.2.2.2.2.2.2.2.2.2.1
  have hsq1 : 1 ≤ √(refP ν β) := by rw [Real.one_le_sqrt]; exact hP1
  have hsq0 : 0 < √(refP ν β) := by linarith only [hsq1]
  have hsqsq : √(refP ν β) * √(refP ν β) = refP ν β := Real.mul_self_sqrt hP0.le
  have hPhalf : refP ν β ^ (-(1 / 2) : ℝ) = (√(refP ν β))⁻¹ := by
    rw [Real.rpow_neg hP0.le, Real.sqrt_eq_rpow]
  have hP32 : refP ν β ^ (3 / 2 : ℝ) = refP ν β * √(refP ν β) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hP0, Real.rpow_one, Real.sqrt_eq_rpow]
  have hinn : innerC0 < refP ν β := by linarith only [innerC0_bounds.2, hP8]
  have hP1' : 1 < refP ν β := by linarith only [hP8]
  -- abbreviations
  dsimp only
  set a := refA ν β with ha_def
  set P := refP ν β with hP_def
  set μ := refMu ν β with hμ_def
  set D := Φ.PF.coupled β hβ
  set S₁ := Φ.PF.five β hβ with hS₁
  set Fa : H2Space a := refColAt ν β a with hFa_def
  set F0 : H2Space a := (R10.toLpOU a (fun x => (refF0U ν β x : ℂ)), 0) with hF0_def
  have eNr := Nr.eval_nonneg ha0.le
  have eNFa := NFa.eval_nonneg ha0.le
  have eNi := (Nimp 0).eval_nonneg ha0.le
  have eNq := Nq.eval_nonneg ha0.le
  have eNp := Np32.eval_nonneg ha0.le
  have eNF := NF.eval_nonneg ha0.le
  have hw : ModeIdx.weak ∈ centralModes := by simp [centralModes]
  have hamp : ModeIdx.amp ∈ centralModes := by simp [centralModes]
  -- central impulses without weight
  have hcent : ∀ i ∈ centralModes,
      Integrable (fun τ => S₁.augYNorm C.M (S₁.splitKernel τ ((S₁.phi i : H2Space a), 0))) ∧
      Integrable (fun τ => ‖(S₁.splitKernel τ ((S₁.phi i : H2Space a), 0)).1‖) ∧
      (∫ τ, S₁.augYNorm C.M (S₁.splitKernel τ ((S₁.phi i : H2Space a), 0))) ≤ (Nimp 0).eval a / P ∧
      (∫ τ, ‖(S₁.splitKernel τ ((S₁.phi i : H2Space a), 0)).1‖) ≤ (Nimp 0).eval a := by
    intro i hi
    obtain ⟨h1, h2, h3, h4⟩ := himps i hi 0
    obtain ⟨i1, l1⟩ := unweight_moment (mul_nonneg hσi.le ha0.le) (fun t => VIIA.augYNorm_nonneg_of S₁ C.M _) h1
    obtain ⟨i2, l2⟩ := unweight_moment (mul_nonneg hσi.le ha0.le) (fun t => norm_nonneg _) h2
    rw [pow_zero, mul_one] at h3
    rw [pow_zero, div_one] at h4
    exact ⟨i1, i2, l1.trans h3, l2.trans h4⟩
  -- the source `(F_a, 0)`
  obtain ⟨iFY, lFY⟩ := unweight_moment (mul_nonneg hσF.le ha0.le) (fun t => VIIA.augYNorm_nonneg_of S₁ C.M _) hNFs.1
  obtain ⟨iFX, lFX⟩ := unweight_moment (mul_nonneg hσF.le ha0.le) (fun t => norm_nonneg _) hNFs.2.1
  have bFY := lFY.trans hNFs.2.2.1
  have bFX := lFX.trans hNFs.2.2.2
  rw [pow_zero, div_one] at bFY bFX
  have hdF : ∀ i ∈ centralModes, ‖S₁.psi i Fa‖ ≤ Nr.eval a * (NFa.eval a * √P) := fun i hi =>
    ((S₁.psi i).le_opNorm Fa).trans (mul_le_mul (hrows i hi).2.2.1 hnorms.2.1 (norm_nonneg _) eNr)
  obtain ⟨iQY, iQX, bQY, _⟩ := projected_kernel_moments S₁ C hP1' hinn Fa hdF iFY iFX bFY bFX
    (fun i hi => (hcent i hi).1) (fun i hi => (hcent i hi).2.1) (fun i hi => (hcent i hi).2.2.1)
    (fun i hi => (hcent i hi).2.2.2)
  have bQY' : (∫ τ, S₁.augYNorm C.M (S₁.splitKernel τ (S₁.projComp Fa, 0))) ≤ NY.eval a := by
    refine bQY.trans ?_
    have h1 : Nr.eval a * (NFa.eval a * √P) * ((Nimp 0).eval a / P) =
        Nr.eval a * NFa.eval a * (Nimp 0).eval a * (√P)⁻¹ := by
      rw [← Real.sqrt_div_self (x := P)]; ring
    have h2 : (√P)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsq1
    have h3 : Nr.eval a * NFa.eval a * (Nimp 0).eval a * (√P)⁻¹ ≤ Nr.eval a * NFa.eval a * (Nimp 0).eval a :=
      mul_le_of_le_one_right (by positivity) h2
    have h4 : NY.eval a = NF.eval a + 2 * (Nr.eval a * NFa.eval a * (Nimp 0).eval a) := by
      simp only [NY, two, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]
    rw [h4, h1]; linarith only [h3]
  -- the source `(F⁰, 0)`
  have hprepF0 : IsPrepFinite P C.Jsp C.Kout (refF0U ν β) (fun _ => 0) := by
    refine VIIA.isPrepFinite_of_poly_bound (M := Npar.eval a * P ^ 2) (k := 2)
      (mul_nonneg (Npar.eval_nonneg ha0.le) (sq_nonneg _)) (by push_cast; linarith only [C.hJsp]) hcuts fun x hx => ?_
    rw [abs_zero, add_zero]; exact henv x hx
  have hF0mom := hNqs F0 (refF0U ν β) (fun _ => 0) hp32s.1 measurable_const hprepF0 hp32s.2.1
    (by
      have h0 : ((0 : HSpace a) : ℝ → ℂ) =ᵐ[ouMeasure a] 0 := Lp.coeFn_zero _ _ _
      filter_upwards [h0] with x hx
      rw [hF0_def]; simpa using hx)
  obtain ⟨g1, g2, g3, g4⟩ := hF0mom
  obtain ⟨iGY, lGY⟩ := unweight_moment (mul_nonneg hσo.le ha0.le) (fun t => VIIA.augYNorm_nonneg_of S₁ C.M _) g1
  obtain ⟨iGX, lGX⟩ := unweight_moment (mul_nonneg hσo.le ha0.le) (fun t => norm_nonneg _) g2
  have hng := hp32s.2.2
  have bGX : (∫ τ, ‖(S₁.splitKernel τ (F0, 0)).1‖) ≤ Nq.eval a * Np32.eval a * P := by
    refine (lGX.trans g4).trans ?_
    rw [pow_zero, mul_one]
    calc Nq.eval a / √P * prepFnNorm a P C.H C.Jsp C.Kout (refF0U ν β) (fun _ => 0)
        ≤ Nq.eval a / √P * (Np32.eval a * P ^ (3 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hng (by positivity)
      _ = Nq.eval a * Np32.eval a * P := by rw [hP32]; field_simp
  have hF0n : ‖F0‖ ≤ Np32.eval a * P := by
    have h1 : ‖F0‖ ≤ xNorm a (refF0U ν β) := by
      rw [hF0_def, Prod.norm_def]
      refine max_le (VIIB.norm_toLpOU_le_xNorm a _) ?_
      rw [norm_zero]; exact xNorm_nonneg _ _
    have h2 : √P * xNorm a (refF0U ν β) ≤ prepFnNorm a P C.H C.Jsp C.Kout (refF0U ν β) (fun _ => 0) := by
      unfold prepFnNorm prepNorm xNorm
      have hx0 : 0 ≤ cutPoint C.Kout P := hcuts
      have s1 : 0 ≤ sSup ((fun x => |refF0U ν β x| + |(0 : ℝ)|) '' Icc (0 : ℝ) 3) :=
        Real.sSup_nonneg fun r hr => by rcases hr with ⟨x, _, rfl⟩; positivity
      have s2 : 0 ≤ sSup ((fun x => (1 + x) ^ (-C.Jsp) * |refF0U ν β x|) ''
          Ici (1 + (C.Kout * Real.log P - innerC0) / P)) :=
        Real.sSup_nonneg fun r hr => by
          rcases hr with ⟨x, hx, rfl⟩
          exact mul_nonneg (Real.rpow_nonneg (by linarith only [le_trans hx0 hx]) _) (abs_nonneg _)
      have s3 : 0 ≤ P ^ C.H * sSup ((fun x => (1 + x) ^ (-C.Jsp) * |refF0U ν β x|) ''
          Ici (1 + (C.Kout * Real.log P - innerC0) / P)) := mul_nonneg (Real.rpow_nonneg hP0.le _) s2
      have s4 : (∫ x in Ioi (0 : ℝ), refF0U ν β x ^ 2 * gw a x) =
          ∫ x in Ioi (0 : ℝ), (refF0U ν β x ^ 2 + (0 : ℝ) ^ 2) * gw a x := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp
      have key : ∀ A B D : ℝ, 0 ≤ B → 0 ≤ D → A ≤ A + B + D := fun A B D hB hD => by linarith only [hB, hD]
      rw [s4]
      exact key _ _ _ s1 s3
    have h3 : √P * ‖F0‖ ≤ √P * (Np32.eval a * P) := by
      calc √P * ‖F0‖ ≤ √P * xNorm a (refF0U ν β) := mul_le_mul_of_nonneg_left h1 hsq0.le
        _ ≤ Np32.eval a * P ^ (3 / 2 : ℝ) := h2.trans hng
        _ = √P * (Np32.eval a * P) := by rw [hP32]; ring
    exact le_of_mul_le_mul_left h3 hsq0
  have hdF0 : ∀ i ∈ centralModes, ‖S₁.psi i F0‖ ≤ Nr.eval a * (Np32.eval a * P) := fun i hi =>
    ((S₁.psi i).le_opNorm F0).trans (mul_le_mul (hrows i hi).2.2.1 hF0n (norm_nonneg _) eNr)
  obtain ⟨_, iHX, _, bHX⟩ := projected_kernel_moments S₁ C hP1' hinn F0 hdF0 iGY iGX le_rfl bGX
    (fun i hi => (hcent i hi).1) (fun i hi => (hcent i hi).2.1) (fun i hi => (hcent i hi).2.2.1)
    (fun i hi => (hcent i hi).2.2.2)
  have bHX' : (∫ u in Ioi (0 : ℝ), ‖(S₁.splitKernel u (S₁.projComp F0, 0)).1‖) ≤ NI.eval a * P := by
    refine (setIntegral_le_integral iHX (Eventually.of_forall fun u => norm_nonneg _)).trans (bHX.trans (le_of_eq ?_))
    simp only [NI, two, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]; ring
  -- `j_F`
  have hjF : ‖-((P : ℂ) * S₁.ellCLM (S₁.projComp Fa))‖ ≤ P * Nj.eval a := by
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP0]
    refine mul_le_mul_of_nonneg_left ?_ hP0.le
    have hpc : S₁.projComp Fa = Fa - (S₁.psi .weak Fa • (S₁.phi .weak : H2Space a) +
        S₁.psi .amp Fa • (S₁.phi .amp : H2Space a)) := by
      unfold FiveModeData.projComp
      rw [sub_apply, ContinuousLinearMap.id_apply, VIIA.projCentral_eq_sum]
      simp [centralModes]
    rw [hpc, map_sub, map_add, map_smul, map_smul, hells, VIIA.fiveMode_ellCLM_phi_eq_pinCoeff,
      VIIA.fiveMode_ellCLM_phi_eq_pinCoeff, smul_eq_mul, smul_eq_mul]
    have hterm : ∀ i ∈ centralModes, ‖S₁.psi i Fa * ((S₁.pinCoeff i : ℝ) : ℂ)‖ ≤
        Nr.eval a * NFa.eval a * Nr.eval a := by
      intro i hi
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine (mul_le_mul (hdF i hi) (hrows i hi).1 (abs_nonneg _) (by positivity)).trans ?_
      have h1 : Nr.eval a * (NFa.eval a * √P) * (Nr.eval a / P) = Nr.eval a * NFa.eval a * Nr.eval a * (√P)⁻¹ := by
        rw [← Real.sqrt_div_self (x := P)]; ring
      rw [h1]
      exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hsq1)
    have h1 := hterm _ hw
    have h2 := hterm _ hamp
    have h3 : Nj.eval a = 1 + 2 * (Nr.eval a * NFa.eval a * Nr.eval a) := by
      simp only [Nj, one, two, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]
    rw [h3]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    have h4 := norm_add_le (S₁.psi .weak Fa * ((S₁.pinCoeff .weak : ℝ) : ℂ)) (S₁.psi .amp Fa * ((S₁.pinCoeff .amp : ℝ) : ℂ))
    linarith only [h1, h2, h4]
  have hXb := A8_causal_X_bound S₁ ha0 hP0 hμ0.le hA8s.2 iHX.integrableOn bHX' iQX.integrableOn
  have eNj := Nj.eval_nonneg ha0.le
  have eNI := NI.eval_nonneg ha0.le
  have bQX' : (∫ τ in Ioi (0 : ℝ), ‖(S₁.splitKernel τ (S₁.projComp Fa, 0)).1‖) ≤
      NX.eval a * (P ^ (-(1 / 2) : ℝ) + μ * P ^ (3 / 2 : ℝ)) := by
    refine hXb.trans ?_
    have h2aP : 0 < 2 * a + P := by positivity
    have t1 : ‖-((P : ℂ) * S₁.ellCLM (S₁.projComp Fa))‖ / (2 * a + P) * ‖Fa‖ / P ≤
        Nj.eval a * NFa.eval a * P ^ (-(1 / 2) : ℝ) := by
      have q1 : ‖-((P : ℂ) * S₁.ellCLM (S₁.projComp Fa))‖ / (2 * a + P) ≤ Nj.eval a := by
        rw [div_le_iff₀ h2aP]
        refine hjF.trans ?_
        nlinarith only [eNj, ha0]
      calc _ ≤ Nj.eval a * (NFa.eval a * √P) / P :=
            div_le_div_of_nonneg_right (mul_le_mul q1 hnorms.2.1 (norm_nonneg _) eNj) hP0.le
        _ = Nj.eval a * NFa.eval a * P ^ (-(1 / 2) : ℝ) := by
            rw [hPhalf]; nth_rewrite 2 [← hsqsq]; field_simp
    have t2 : μ / a * (NI.eval a * P) ≤ NI.eval a * (μ * P ^ (3 / 2 : ℝ)) := by
      have q1 : μ / a ≤ μ := div_le_self hμ0.le ha1
      have q2 : P ≤ P ^ (3 / 2 : ℝ) := by rw [hP32]; exact le_mul_of_one_le_right hP0.le hsq1
      calc μ / a * (NI.eval a * P) ≤ μ * (NI.eval a * P ^ (3 / 2 : ℝ)) :=
            mul_le_mul q1 (mul_le_mul_of_nonneg_left q2 eNI) (by positivity) hμ0.le
        _ = _ := by ring
    have h4 : NX.eval a = Nj.eval a * NFa.eval a + NI.eval a := by
      simp only [NX, PosPoly.eval_add, PosPoly.eval_mul]
    have p1 : 0 ≤ P ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hP0.le _
    have p2 : 0 ≤ μ * P ^ (3 / 2 : ℝ) := mul_nonneg hμ0.le (Real.rpow_nonneg hP0.le _)
    have c1 : 0 ≤ Nj.eval a * NFa.eval a * (μ * P ^ (3 / 2 : ℝ)) := by positivity
    have c2 : 0 ≤ NI.eval a * P ^ (-(1 / 2) : ℝ) := by positivity
    rw [h4]; nlinarith only [t1, t2, c1, c2]
  -- rows on `[s₀, s]`
  intro γ γstar s₀ s hγm hγ
  have hγ0 : 0 ≤ γstar := (abs_nonneg _).trans (hγ 0)
  have hPhi : ∀ j ∈ unstableModes, S₁.PhiAug j ∈ SemigroupReal.augDom D.ha := fun j _ =>
    Submodule.mem_prod.mpr ⟨Submodule.sub_mem _ (S₁.phi j).2 (Submodule.smul_mem _ _ S₁.hFa_dom), Submodule.mem_top⟩
  have rY := causal_row_of_static S₁ (S₁.projComp Fa) (N := S₁.augYNorm C.M)
    (fun v => VIIA.augYNorm_nonneg_of S₁ C.M v)
    (fun c τ hτ => by
      rw [augYNorm_smul_eq S₁ C.M _ (VIIA.splitKernel_mem_pairFormDomain S₁ hPhi hτ.ne' _), Complex.norm_real,
        Real.norm_eq_abs])
    iQY.integrableOn ((setIntegral_le_integral iQY (Eventually.of_forall fun u => VIIA.augYNorm_nonneg_of S₁ C.M _)).trans bQY')
    hγm hγ (s₀ := s₀) (s := s)
  have rX := causal_row_of_static S₁ (S₁.projComp Fa) (N := fun v => ‖v.1‖) (fun v => norm_nonneg _)
    (fun c τ _ => by rw [Prod.smul_fst, norm_smul, Complex.norm_real, Real.norm_eq_abs])
    iQX.integrableOn bQX' hγm hγ (s₀ := s₀) (s := s)
  have hae : Icc s₀ s =ᵐ[volume] Ico s₀ s := Ico_ae_eq_Icc.symm
  have eNY := NY.eval_nonneg ha0.le
  have eNX := NX.eval_nonneg ha0.le
  have hNe : N.eval a = NY.eval a + NX.eval a := by simp only [N, PosPoly.eval_add]
  refine ⟨rY.1.congr_set_ae hae, rX.1.congr_set_ae hae, ?_, ?_⟩
  · rw [setIntegral_congr_set hae]
    refine rY.2.trans ?_
    rw [hNe]; nlinarith only [hγ0, eNX, eNY]
  · rw [setIntegral_congr_set hae]
    refine rX.2.trans ?_
    have hb : 0 ≤ P ^ (-(1 / 2) : ℝ) + μ * P ^ (3 / 2 : ℝ) :=
      add_nonneg (Real.rpow_nonneg hP0.le _) (mul_nonneg hμ0.le (Real.rpow_nonneg hP0.le _))
    rw [hNe]
    have := mul_nonneg (mul_nonneg eNY hγ0) hb
    nlinarith only [this]

end ThermoBlowup.Dyn.Final
