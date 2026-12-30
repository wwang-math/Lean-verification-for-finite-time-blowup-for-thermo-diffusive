/-
Copyright (c) 2026. All rights reserved.

# Track W, File 7: Lemma `ampparamv4:domain` and Theorem `ampparamv4:lambda`

Full formalization for the constructed family (`ColdFamily K K'`) of:

1. **Lemma `ampparamv4:domain`** (`ampparamv4_domain_family`, `paper.txt` lines 15002–15028):
   - Fixed Gaussian space `𝓗₀ = L²((0, ∞), e^{-a₀ x² / 2} dx)²` and common closed domain
     `𝒟₀ = dom0Submodule ha₀ ≃ (ouDomain ha₀)²` equipped with the oscillator graph norm
     `max ‖U‖ ‖(𝒜₁ ⊕ 𝒜₁) U‖` (Banach space via `ouGen_closed`).
   - `C¹` multiplier operators `multOfBcfL ha₀ : BoundedContinuousFunction (Ici 0) ℝ →L[ℝ] (𝓗 →L[ℂ] 𝓗)`
     and `ContDiffOn ℝ 1` realization `physOpDom` of the physical differential expression `𝓛_β`
     from `𝒟₀` to `𝓗₀`, with exact `β ∂_β` derivative (`ampparamv4:Ldot`):
     `𝓛̇_β U = ȧ D U + μ̇ M U + C_r ℬ_β U` (`D = -x ∂_x`, `M(u, v) = (u, 0)`,
     `C_r h = (-√E h, ν⁻¹ √E h)`).
   - Closedness and local `ContDiffOn ℝ 1` resolvent `R_β(z) ∈ ℒ(𝓗₀, 𝒟₀)` on every base contour
     with `Ṙ(z) = R(z) 𝓛̇ R(z)`, local `ContDiffOn ℝ 1` individual Riesz projections
     `Π_s(β), Π_amp(β) ∈ ℒ(𝓗₀, 𝒟₀)` with locally constant rank `1`, and constant rank `2` of the
     base central contour `|z| = ρ a₀`.
   - Classical polynomial-growth embedding (`classical_eigen_mem_fixedDomain`) of actual central
     eigenvectors into `𝒟₀`, identifying the fixed-domain branches with the actual central
     eigenvalues `actualLamS`, `actualLamA` (`ContDiffOn ℝ 1` near `β₀`) and the core-normalized
     actual amplitude column `φ_amp(β)` (`ContDiffOn ℝ 1` into `𝒟₀` with `φ_{amp,u}(0) = 1`).

2. **Theorem `ampparamv4:lambda`** (`ampparamv4_lambda_family`, `paper.txt` lines 15119–15164):
   - Sharp amplitude-row numerator bound (`ampparamv4:numerator`) for BOTH central columns:
     `‖ψ_amp (𝓛̇_β φ_s)‖ ≤ C_num * (a + 1)^384 * μ` and
     `‖ψ_amp (𝓛̇_β φ_amp)‖ ≤ C_num * (a + 1)^384 * μ`, combining `centralspacev4_ampdrift_family`,
     `ampparamv4_reaction_family`, `assemblev3_theorem`, `ampadjv4_theorem_family`, and
     `ActualB29.amp_burning_family`.
   - Exact Hellmann–Feynman derivative identity `β₀ ∂_β λ_amp(β₀) = ψ_amp (𝓛̇_{β₀} φ_amp)` and
     sharp physical amplitude eigenvalue derivative bound (`ampparamv4:lambdabound`):
     `|β₀ ∂_β λ_amp(β₀)| ≤ C_num * (a₀ + 1)^384 * μ(β₀)`.
-/
import ThermoBlowup.FixedDomain
import ThermoBlowup.ProfileC1_11
import ThermoBlowup.Wave2_W6
import ThermoBlowup.CentralSp7
import ThermoBlowup.ActualB29
import ThermoBlowup.PocketTwoFamily
import ThermoBlowup.AmpAdjFinal

open MeasureTheory Set Filter Topology Metric Real
open scoped ComplexConjugate InnerProductSpace

namespace ThermoBlowup.Wave2

/-! ### Section 1: The fixed-domain Banach space `𝒟₀ = dom0Submodule ha₀` -/

section Dom0Space

variable {a₀ : ℝ}

/-- The diagonal Ornstein–Uhlenbeck generator `𝒜₁ ⊕ 𝒜₁` on `(ouDomain ha₀)²`. -/
noncomputable def ouGenProd (ha₀ : 0 < a₀) :
    (ouDomain ha₀).prod (ouDomain ha₀) →ₗ[ℂ]
      Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀) where
  toFun w :=
    (ouGen ha₀ ⟨(w : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)).1,
        (Submodule.mem_prod.mp w.2).1⟩,
      ouGen ha₀ ⟨(w : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)).2,
        (Submodule.mem_prod.mp w.2).2⟩)
  map_add' w₁ w₂ := by
    refine Prod.ext ?_ ?_
    · let u₁ : ouDomain ha₀ := ⟨w₁.1.1, (Submodule.mem_prod.mp w₁.2).1⟩
      let u₂ : ouDomain ha₀ := ⟨w₂.1.1, (Submodule.mem_prod.mp w₂.2).1⟩
      have h : (⟨(w₁ + w₂).1.1, (Submodule.mem_prod.mp (w₁ + w₂).2).1⟩ : ouDomain ha₀) = u₁ + u₂ :=
        Subtype.ext rfl
      rw [h]; exact ouGen_add ha₀ u₁ u₂
    · let v₁ : ouDomain ha₀ := ⟨w₁.1.2, (Submodule.mem_prod.mp w₁.2).2⟩
      let v₂ : ouDomain ha₀ := ⟨w₂.1.2, (Submodule.mem_prod.mp w₂.2).2⟩
      have h : (⟨(w₁ + w₂).1.2, (Submodule.mem_prod.mp (w₁ + w₂).2).2⟩ : ouDomain ha₀) = v₁ + v₂ :=
        Subtype.ext rfl
      rw [h]; exact ouGen_add ha₀ v₁ v₂
  map_smul' c w := by
    refine Prod.ext ?_ ?_
    · let u : ouDomain ha₀ := ⟨w.1.1, (Submodule.mem_prod.mp w.2).1⟩
      have h : (⟨(c • w).1.1, (Submodule.mem_prod.mp (c • w).2).1⟩ : ouDomain ha₀) = c • u :=
        Subtype.ext rfl
      rw [h]; exact ouGen_smul ha₀ c u
    · let v : ouDomain ha₀ := ⟨w.1.2, (Submodule.mem_prod.mp w.2).2⟩
      have h : (⟨(c • w).1.2, (Submodule.mem_prod.mp (c • w).2).2⟩ : ouDomain ha₀) = c • v :=
        Subtype.ext rfl
      rw [h]; exact ouGen_smul ha₀ c v

/-- The common fixed domain `𝒟₀ = (ouDomain ha₀)²` realized as the closed graph submodule of
`ouGenProd ha₀` inside `𝓗₀ × 𝓗₀`, inheriting the graph norm `‖w‖ = max ‖U‖ ‖(𝒜₁ ⊕ 𝒜₁) U‖`
and Banach space structure (`CompleteSpace`). -/
noncomputable def dom0Submodule (ha₀ : 0 < a₀) :
    Submodule ℂ ((Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) ×
      (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀))) where
  carrier := {p | ∃ h : p.1 ∈ (ouDomain ha₀).prod (ouDomain ha₀), p.2 = ouGenProd ha₀ ⟨p.1, h⟩}
  add_mem' := by
    rintro ⟨u₁, g₁⟩ ⟨u₂, g₂⟩ ⟨h₁, hg₁⟩ ⟨h₂, hg₂⟩
    dsimp only at h₁ hg₁ h₂ hg₂
    subst hg₁; subst hg₂
    refine ⟨(Submodule.prod (ouDomain ha₀) (ouDomain ha₀)).add_mem h₁ h₂, ?_⟩
    exact (ouGenProd ha₀).map_add ⟨u₁, h₁⟩ ⟨u₂, h₂⟩ |>.symm
  zero_mem' := ⟨Submodule.zero_mem _, ((ouGenProd ha₀).map_zero).symm⟩
  smul_mem' := by
    rintro c ⟨u, g⟩ ⟨h, hg⟩
    dsimp only at h hg
    subst hg
    refine ⟨(Submodule.prod (ouDomain ha₀) (ouDomain ha₀)).smul_mem c h, ?_⟩
    exact (ouGenProd ha₀).map_smul c ⟨u, h⟩ |>.symm

/-- `dom0Submodule ha₀` is closed in `𝓗₀ × 𝓗₀` (from `ouGen_closed`). -/
lemma isClosed_dom0Submodule (ha₀ : 0 < a₀) :
    IsClosed (dom0Submodule ha₀ : Set ((Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) ×
      (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)))) := by
  rw [← isSeqClosed_iff_isClosed]
  intro seq p hseq hlim
  have h1 : Tendsto (fun k => (seq k).1.1) atTop (𝓝 p.1.1) :=
    ((continuous_fst.comp continuous_fst).tendsto p).comp hlim
  have h2 : Tendsto (fun k => (seq k).1.2) atTop (𝓝 p.1.2) :=
    ((continuous_snd.comp continuous_fst).tendsto p).comp hlim
  have hg1 : Tendsto (fun k => (seq k).2.1) atTop (𝓝 p.2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto p).comp hlim
  have hg2 : Tendsto (fun k => (seq k).2.2) atTop (𝓝 p.2.2) :=
    ((continuous_snd.comp continuous_snd).tendsto p).comp hlim
  have hmem : ∀ k, (seq k).1 ∈ (ouDomain ha₀).prod (ouDomain ha₀) := fun k => (hseq k).choose
  have hge1 : ∀ k, (seq k).2.1 = ouGen ha₀ ⟨(seq k).1.1, (Submodule.mem_prod.mp (hmem k)).1⟩ :=
    fun k => congrArg Prod.fst (hseq k).choose_spec
  have hge2 : ∀ k, (seq k).2.2 = ouGen ha₀ ⟨(seq k).1.2, (Submodule.mem_prod.mp (hmem k)).2⟩ :=
    fun k => congrArg Prod.snd (hseq k).choose_spec
  have hg1' : Tendsto (fun k => ouGen ha₀ ⟨(seq k).1.1, (Submodule.mem_prod.mp (hmem k)).1⟩)
      atTop (𝓝 p.2.1) := by simpa only [← hge1] using hg1
  have hg2' : Tendsto (fun k => ouGen ha₀ ⟨(seq k).1.2, (Submodule.mem_prod.mp (hmem k)).2⟩)
      atTop (𝓝 p.2.2) := by simpa only [← hge2] using hg2
  obtain ⟨hp1, he1⟩ := ouGen_closed ha₀
    (u := fun k => ⟨(seq k).1.1, (Submodule.mem_prod.mp (hmem k)).1⟩) h1 hg1'
  obtain ⟨hp2, he2⟩ := ouGen_closed ha₀
    (u := fun k => ⟨(seq k).1.2, (Submodule.mem_prod.mp (hmem k)).2⟩) h2 hg2'
  refine ⟨Submodule.mem_prod.mpr ⟨hp1, hp2⟩, Prod.ext he1.symm he2.symm⟩

noncomputable instance instCompleteSpaceDom0 (ha₀ : 0 < a₀) :
    CompleteSpace (dom0Submodule ha₀) :=
  (isClosed_dom0Submodule ha₀).completeSpace_coe

noncomputable instance instIsBoundedSMulRealDom0Hom {ha₀ : 0 < a₀} :
    IsBoundedSMul ℝ (dom0Submodule ha₀ →L[ℂ] (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀))) :=
  NormedSpace.toIsBoundedSMul (𝕜 := ℝ)
    (E := dom0Submodule ha₀ →L[ℂ] (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)))

noncomputable instance instContinuousSMulRealDom0Hom {ha₀ : 0 < a₀} :
    ContinuousSMul ℝ (dom0Submodule ha₀ →L[ℂ] (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀))) :=
  @IsBoundedSMul.continuousSMul ℝ
    (dom0Submodule ha₀ →L[ℂ] (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀))) _ _ _ _ _
    (NormedSpace.toIsBoundedSMul (𝕜 := ℝ)
      (E := dom0Submodule ha₀ →L[ℂ] (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀))))

noncomputable instance instIsBoundedSMulRealHomDom0 {ha₀ : 0 < a₀} :
    IsBoundedSMul ℝ ((Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ] dom0Submodule ha₀) :=
  NormedSpace.toIsBoundedSMul (𝕜 := ℝ)
    (E := (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ] dom0Submodule ha₀)

noncomputable instance instContinuousSMulRealHomDom0 {ha₀ : 0 < a₀} :
    ContinuousSMul ℝ ((Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ] dom0Submodule ha₀) :=
  @IsBoundedSMul.continuousSMul ℝ
    ((Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ] dom0Submodule ha₀) _ _ _ _ _
    (NormedSpace.toIsBoundedSMul (𝕜 := ℝ)
      (E := (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ] dom0Submodule ha₀))

/-- Continuous inclusion `𝒟₀ ↪ 𝓗₀` (norm `≤ 1`). -/
noncomputable def dom0Incl (ha₀ : 0 < a₀) :
    dom0Submodule ha₀ →L[ℂ] (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) :=
  (ContinuousLinearMap.fst ℂ _ _).comp (dom0Submodule ha₀).subtypeL

/-- Continuous generator map `𝒜₁ ⊕ 𝒜₁ : 𝒟₀ →L[ℂ] 𝓗₀` (norm `≤ 1`). -/
noncomputable def dom0Gen (ha₀ : 0 < a₀) :
    dom0Submodule ha₀ →L[ℂ] (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) :=
  (ContinuousLinearMap.snd ℂ _ _).comp (dom0Submodule ha₀).subtypeL

/-- Underlying element of `(ouDomain ha₀).prod (ouDomain ha₀)` for `w : dom0Submodule ha₀`. -/
noncomputable def dom0ToDom (ha₀ : 0 < a₀) (w : dom0Submodule ha₀) :
    (ouDomain ha₀).prod (ouDomain ha₀) :=
  ⟨dom0Incl ha₀ w, w.2.choose⟩

/-- Embedding `(ouDomain ha₀).prod (ouDomain ha₀) → dom0Submodule ha₀`. -/
noncomputable def dom0OfDom (ha₀ : 0 < a₀) (w : (ouDomain ha₀).prod (ouDomain ha₀)) :
    dom0Submodule ha₀ :=
  ⟨(w.1, ouGenProd ha₀ w), ⟨w.2, rfl⟩⟩

lemma dom0Incl_dom0OfDom (ha₀ : 0 < a₀) (w : (ouDomain ha₀).prod (ouDomain ha₀)) :
    dom0Incl ha₀ (dom0OfDom ha₀ w) = w.1 := rfl

lemma dom0Gen_dom0OfDom (ha₀ : 0 < a₀) (w : (ouDomain ha₀).prod (ouDomain ha₀)) :
    dom0Gen ha₀ (dom0OfDom ha₀ w) = ouGenProd ha₀ w := rfl

lemma dom0ToDom_dom0OfDom (ha₀ : 0 < a₀) (w : (ouDomain ha₀).prod (ouDomain ha₀)) :
    dom0ToDom ha₀ (dom0OfDom ha₀ w) = w := Subtype.ext rfl

lemma dom0ToDom_smul (ha₀ : 0 < a₀) (c : ℂ) (w : dom0Submodule ha₀) :
    dom0ToDom ha₀ (c • w) = c • dom0ToDom ha₀ w := Subtype.ext rfl

lemma dom0OfDom_dom0ToDom (ha₀ : 0 < a₀) (w : dom0Submodule ha₀) :
    dom0OfDom ha₀ (dom0ToDom ha₀ w) = w :=
  Subtype.ext (Prod.ext rfl w.2.choose_spec.symm)

lemma dom0Gen_eq_ouGenProd (ha₀ : 0 < a₀) (w : dom0Submodule ha₀) :
    dom0Gen ha₀ w = ouGenProd ha₀ (dom0ToDom ha₀ w) := w.2.choose_spec

lemma dom0Incl_injective (ha₀ : 0 < a₀) : Function.Injective (dom0Incl ha₀) := by
  intro w₁ w₂ h
  have h1 : dom0ToDom ha₀ w₁ = dom0ToDom ha₀ w₂ := Subtype.ext h
  rw [← dom0OfDom_dom0ToDom ha₀ w₁, ← dom0OfDom_dom0ToDom ha₀ w₂, h1]

lemma norm_dom0Incl_le (ha₀ : 0 < a₀) (w : dom0Submodule ha₀) :
    ‖dom0Incl ha₀ w‖ ≤ ‖w‖ := le_max_left _ _

lemma norm_dom0Gen_le (ha₀ : 0 < a₀) (w : dom0Submodule ha₀) :
    ‖dom0Gen ha₀ w‖ ≤ ‖w‖ := le_max_right _ _

/-- Continuous dilation map `x ∂_x ⊕ x ∂_x : 𝒟₀ →L[ℂ] 𝓗₀`, bounded by `2 / a₀` via
`FixedDomain.norm_dilOp_le`. -/
noncomputable def dom0Dil (ha₀ : 0 < a₀) :
    dom0Submodule ha₀ →L[ℂ] (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) :=
  LinearMap.mkContinuous
    { toFun := fun w => dilProd ha₀ (dom0ToDom ha₀ w)
      map_add' := fun w₁ w₂ => by
        have h : dom0ToDom ha₀ (w₁ + w₂) = dom0ToDom ha₀ w₁ + dom0ToDom ha₀ w₂ := Subtype.ext rfl
        rw [h, map_add]
      map_smul' := fun c w => by
        have h : dom0ToDom ha₀ (c • w) = c • dom0ToDom ha₀ w := Subtype.ext rfl
        rw [RingHom.id_apply, h, map_smul] }
    (2 / a₀) fun w => by
      change ‖dilProd ha₀ (dom0ToDom ha₀ w)‖ ≤ 2 / a₀ * ‖w‖
      rw [dilProd, LinearMap.coe_mk, AddHom.coe_mk, Prod.norm_def]
      have hgen := dom0Gen_eq_ouGenProd ha₀ w
      have h1 : ‖dilOp ha₀ ⟨(dom0Incl ha₀ w).1, (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).1⟩‖ ≤
          2 / a₀ * ‖w‖ := by
        calc ‖dilOp ha₀ _‖
            ≤ 2 / a₀ * ‖ouGen ha₀ ⟨(dom0Incl ha₀ w).1,
                (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).1⟩‖ := norm_dilOp_le ha₀ _
          _ = 2 / a₀ * ‖(dom0Gen ha₀ w).1‖ := by rw [hgen]; rfl
          _ ≤ 2 / a₀ * ‖dom0Gen ha₀ w‖ :=
              mul_le_mul_of_nonneg_left (norm_fst_le _) (by positivity)
          _ ≤ 2 / a₀ * ‖w‖ := mul_le_mul_of_nonneg_left (norm_dom0Gen_le ha₀ w) (by positivity)
      have h2 : ‖dilOp ha₀ ⟨(dom0Incl ha₀ w).2, (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).2⟩‖ ≤
          2 / a₀ * ‖w‖ := by
        calc ‖dilOp ha₀ _‖
            ≤ 2 / a₀ * ‖ouGen ha₀ ⟨(dom0Incl ha₀ w).2,
                (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).2⟩‖ := norm_dilOp_le ha₀ _
          _ = 2 / a₀ * ‖(dom0Gen ha₀ w).2‖ := by rw [hgen]; rfl
          _ ≤ 2 / a₀ * ‖dom0Gen ha₀ w‖ :=
              mul_le_mul_of_nonneg_left (norm_snd_le _) (by positivity)
          _ ≤ 2 / a₀ * ‖w‖ := mul_le_mul_of_nonneg_left (norm_dom0Gen_le ha₀ w) (by positivity)
      exact max_le h1 h2

lemma dom0Dil_apply (ha₀ : 0 < a₀) (w : dom0Submodule ha₀) :
    dom0Dil ha₀ w = dilProd ha₀ (dom0ToDom ha₀ w) := rfl

/-- Graph-norm control of the Hermite form norm: `formNormSq ha₀ u ≤ ‖u‖² + ‖ouGen ha₀ u‖²`. -/
lemma formNormSq_le_graph_sq (ha₀ : 0 < a₀) (u : ouDomain ha₀) :
    formNormSq ha₀ (u : Lp ℂ 2 (ouMeasure a₀)) ≤
      ‖(u : Lp ℂ 2 (ouMeasure a₀))‖ ^ 2 + ‖ouGen ha₀ u‖ ^ 2 := by
  set c := ((hermiteBasis ha₀).repr (u : Lp ℂ 2 (ouMeasure a₀)) : ℕ → ℂ) with hc
  have hs0 : Summable fun n : ℕ => ‖c n‖ ^ 2 := by
    have hmem : Memℓp c 2 := lp.memℓp ((hermiteBasis ha₀).repr (u : Lp ℂ 2 (ouMeasure a₀)))
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hmem
    simpa using hmem
  have hs2 : Summable fun n : ℕ => 4 * a₀ ^ 2 * (n : ℝ) ^ 2 * ‖c n‖ ^ 2 := by
    have h := (summable_nsq ha₀ u).mul_left (4 * a₀ ^ 2)
    refine h.congr fun n => ?_; rw [hc]; ring
  have hle : ∀ n : ℕ, 2 * a₀ * (n : ℝ) * ‖c n‖ ^ 2 ≤
      ‖c n‖ ^ 2 + 4 * a₀ ^ 2 * (n : ℝ) ^ 2 * ‖c n‖ ^ 2 := fun n => by
    have h1 : 0 ≤ (2 * a₀ * (n : ℝ) - 1) ^ 2 := sq_nonneg _
    have h2 : 2 * a₀ * (n : ℝ) ≤ 1 + 4 * a₀ ^ 2 * (n : ℝ) ^ 2 := by nlinarith only [h1]
    have := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖c n‖)
    linarith only [this, show (1 + 4 * a₀ ^ 2 * (n : ℝ) ^ 2) * ‖c n‖ ^ 2 =
      ‖c n‖ ^ 2 + 4 * a₀ ^ 2 * (n : ℝ) ^ 2 * ‖c n‖ ^ 2 by ring]
  have hs1 : Summable fun n : ℕ => 2 * a₀ * (n : ℝ) * ‖c n‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun n => by positivity) hle (hs0.add hs2)
  have hform : formNormSq ha₀ (u : Lp ℂ 2 (ouMeasure a₀)) =
      ∑' n : ℕ, 2 * a₀ * (n : ℝ) * ‖c n‖ ^ 2 := rfl
  have hnorm0 : ‖(u : Lp ℂ 2 (ouMeasure a₀))‖ ^ 2 = ∑' n : ℕ, ‖c n‖ ^ 2 :=
    norm_sq_eq_tsum_repr ha₀ _
  have hnorm2 : ‖ouGen ha₀ u‖ ^ 2 = ∑' n : ℕ, 4 * a₀ ^ 2 * (n : ℝ) ^ 2 * ‖c n‖ ^ 2 := by
    rw [norm_sq_ouGen ha₀ u, ← tsum_mul_left]
    refine tsum_congr fun n => ?_; rw [hc]; ring
  rw [hform, hnorm0, hnorm2, ← Summable.tsum_add hs0 hs2]
  exact Summable.tsum_le_tsum hle hs1 (hs0.add hs2)

/-- Core evaluation `w ↦ ouRep ha₀ w.1 0` is a bounded linear functional `𝒟₀ →L[ℂ] ℂ`. -/
noncomputable def dom0EvalU0 (ha₀ : 0 < a₀) : dom0Submodule ha₀ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun w => ouRep ha₀ (dom0Incl ha₀ w).1 0
      map_add' := fun w₁ w₂ => by
        rw [map_add, Prod.fst_add]
        have h1 := mem_formDomain_of_ouDomain ha₀
          ⟨(dom0Incl ha₀ w₁).1, (Submodule.mem_prod.mp (dom0ToDom ha₀ w₁).2).1⟩
        have h2 := mem_formDomain_of_ouDomain ha₀
          ⟨(dom0Incl ha₀ w₂).1, (Submodule.mem_prod.mp (dom0ToDom ha₀ w₂).2).1⟩
        exact ouRep_add_of_mem ha₀ h1 h2 (add_mem_formDomain ha₀ h1 h2) le_rfl
      map_smul' := fun c w => by
        rw [RingHom.id_apply, map_smul, Prod.smul_fst]
        have h1 := mem_formDomain_of_ouDomain ha₀
          ⟨(dom0Incl ha₀ w).1, (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).1⟩
        exact ouRep_smul_of_mem ha₀ c h1 (smul_mem_formDomain ha₀ c h1) le_rfl }
    (8 * Real.exp (a₀ / 4)) fun w => by
      let u : ouDomain ha₀ := ⟨(dom0Incl ha₀ w).1, (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).1⟩
      have h1 := norm_ouRep_le ha₀ (mem_formDomain_of_ouDomain ha₀ u) (x := 0) le_rfl
      have h2 := formNormSq_le_graph_sq ha₀ u
      have hu1 : ‖(u : Lp ℂ 2 (ouMeasure a₀))‖ ≤ ‖w‖ :=
        (norm_fst_le (dom0Incl ha₀ w)).trans (norm_dom0Incl_le ha₀ w)
      have hu2 : ‖ouGen ha₀ u‖ ≤ ‖w‖ := by
        have hg : ouGen ha₀ u = (dom0Gen ha₀ w).1 := (congrArg Prod.fst (dom0Gen_eq_ouGenProd ha₀ w)).symm
        rw [hg]
        exact (norm_fst_le (dom0Gen ha₀ w)).trans (norm_dom0Gen_le ha₀ w)
      have hexp : Real.exp (a₀ * (0 + 1) ^ 2 / 4) = Real.exp (a₀ / 4) := by congr 1; ring
      rw [hexp] at h1
      have hsq2 : formNormSq ha₀ (u : Lp ℂ 2 (ouMeasure a₀)) ≤ (Real.sqrt 2 * ‖w‖) ^ 2 := by
        have h1' := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg w)).mpr hu1
        have h2' := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg w)).mpr hu2
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        linarith only [h2, h1', h2']
      have hrt' : Real.sqrt (formNormSq ha₀ (u : Lp ℂ 2 (ouMeasure a₀))) ≤ Real.sqrt 2 * ‖w‖ := by
        calc Real.sqrt (formNormSq ha₀ (u : Lp ℂ 2 (ouMeasure a₀)))
            ≤ Real.sqrt ((Real.sqrt 2 * ‖w‖) ^ 2) := Real.sqrt_le_sqrt hsq2
          _ = Real.sqrt 2 * ‖w‖ := Real.sqrt_sq (by positivity)
      have hsum : ‖(u : Lp ℂ 2 (ouMeasure a₀))‖ +
          Real.sqrt (formNormSq ha₀ (u : Lp ℂ 2 (ouMeasure a₀))) ≤ (1 + Real.sqrt 2) * ‖w‖ := by
        linarith only [hu1, hrt']
      have hc : 2 * Real.sqrt 2 * (1 + Real.sqrt 2) ≤ 8 := by
        have h2s : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have h2le : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        nlinarith only [h2s, h2le]
      calc ‖ouRep ha₀ (u : Lp ℂ 2 (ouMeasure a₀)) 0‖
          ≤ 2 * Real.sqrt 2 * (‖(u : Lp ℂ 2 (ouMeasure a₀))‖ +
              Real.sqrt (formNormSq ha₀ (u : Lp ℂ 2 (ouMeasure a₀)))) * Real.exp (a₀ / 4) := h1
        _ ≤ 2 * Real.sqrt 2 * ((1 + Real.sqrt 2) * ‖w‖) * Real.exp (a₀ / 4) := by gcongr
        _ = (2 * Real.sqrt 2 * (1 + Real.sqrt 2)) * Real.exp (a₀ / 4) * ‖w‖ := by ring
        _ ≤ 8 * Real.exp (a₀ / 4) * ‖w‖ := by gcongr

lemma dom0EvalU0_apply (ha₀ : 0 < a₀) (w : dom0Submodule ha₀) :
    dom0EvalU0 ha₀ w = ouRep ha₀ (dom0Incl ha₀ w).1 0 := rfl

/-- Any bounded operator `S : X →L[ℂ] 𝓗₀` mapping into `(ouDomain ha₀)²` lifts uniquely to a
bounded operator `dom0Lift ha₀ S hS : X →L[ℂ] dom0Submodule ha₀` (via `ouGen_comp_bounded`). -/
noncomputable def dom0Lift (ha₀ : 0 < a₀)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (S : X →L[ℂ] (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)))
    (hS : ∀ g, S g ∈ (ouDomain ha₀).prod (ouDomain ha₀)) :
    X →L[ℂ] dom0Submodule ha₀ :=
  let G₁ := (ouGen_comp_bounded ha₀
    ((ContinuousLinearMap.fst ℂ _ _).comp S)
    (fun g => (Submodule.mem_prod.mp (hS g)).1)).choose
  let G₂ := (ouGen_comp_bounded ha₀
    ((ContinuousLinearMap.snd ℂ _ _).comp S)
    (fun g => (Submodule.mem_prod.mp (hS g)).2)).choose
  (S.prod (G₁.prod G₂)).codRestrict (dom0Submodule ha₀) fun g => by
    refine ⟨hS g, Prod.ext ?_ ?_⟩
    · exact (ouGen_comp_bounded ha₀ ((ContinuousLinearMap.fst ℂ _ _).comp S)
        (fun g => (Submodule.mem_prod.mp (hS g)).1)).choose_spec g
    · exact (ouGen_comp_bounded ha₀ ((ContinuousLinearMap.snd ℂ _ _).comp S)
        (fun g => (Submodule.mem_prod.mp (hS g)).2)).choose_spec g

lemma dom0Incl_comp_dom0Lift (ha₀ : 0 < a₀)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (S : X →L[ℂ] (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)))
    (hS : ∀ g, S g ∈ (ouDomain ha₀).prod (ouDomain ha₀)) :
    (dom0Incl ha₀).comp (dom0Lift ha₀ S hS) = S := by
  ext1 g; rfl

end Dom0Space

/-! ### Section 2: `C¹` multiplier operators and the fixed-domain operator family `physOpDom` -/

section MultAndPhysOp

variable {a₀ : ℝ}

/-- Multiplication operator on `Lp ℂ 2 (ouMeasure a₀)` induced by `g : BoundedContinuousFunction (Ici 0) ℝ`,
extended continuously to `ℝ` via `max x 0`. -/
noncomputable def multOfBcf (_ha₀ : 0 < a₀) (g : BoundedContinuousFunction (Ici (0 : ℝ)) ℝ) :
    Lp ℂ 2 (ouMeasure a₀) →L[ℂ] Lp ℂ 2 (ouMeasure a₀) :=
  mulOp (fun x => g ⟨max x 0, le_max_right x 0⟩)
    (g.continuous.comp ((continuous_id.max continuous_const).subtype_mk fun x =>
      le_max_right x 0)).measurable
    (norm_nonneg g)
    (fun x => by
      have h := g.norm_coe_le_norm ⟨max x 0, le_max_right x 0⟩
      rwa [Real.norm_eq_abs] at h)

lemma multOfBcf_ae (ha₀ : 0 < a₀) (g : BoundedContinuousFunction (Ici (0 : ℝ)) ℝ)
    (u : Lp ℂ 2 (ouMeasure a₀)) :
    ((multOfBcf ha₀ g u : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) =ᵐ[ouMeasure a₀]
      fun x => (g ⟨max x 0, le_max_right x 0⟩ : ℂ) * u x :=
  mulOp_ae _ _ _ _ u

/-- `multOfBcf` as a continuous `ℝ`-linear map of operator norm `≤ 1`. -/
noncomputable def multOfBcfL (ha₀ : 0 < a₀) :
    BoundedContinuousFunction (Ici (0 : ℝ)) ℝ →L[ℝ]
      (Lp ℂ 2 (ouMeasure a₀) →L[ℂ] Lp ℂ 2 (ouMeasure a₀)) :=
  LinearMap.mkContinuous
    { toFun := multOfBcf ha₀
      map_add' := fun g₁ g₂ => by
        ext1 u; apply Lp.ext
        filter_upwards [multOfBcf_ae ha₀ (g₁ + g₂) u, multOfBcf_ae ha₀ g₁ u,
          multOfBcf_ae ha₀ g₂ u,
          Lp.coeFn_add (multOfBcf ha₀ g₁ u) (multOfBcf ha₀ g₂ u)] with x h12 h1 h2 hadd
        change ((multOfBcf ha₀ (g₁ + g₂) u : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) x =
          ((multOfBcf ha₀ g₁ u + multOfBcf ha₀ g₂ u : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) x
        rw [h12, hadd, Pi.add_apply, h1, h2]
        simp only [add_apply, Complex.ofReal_add, add_mul]
      map_smul' := fun c g => by
        ext1 u; apply Lp.ext
        filter_upwards [multOfBcf_ae ha₀ (c • g) u, multOfBcf_ae ha₀ g u,
          Lp.coeFn_smul (c : ℂ) (multOfBcf ha₀ g u)] with x hcg hg hsm
        rw [hcg, RingHom.id_apply]
        change _ = ((c • multOfBcf ha₀ g) u : ℝ → ℂ) x
        have hsm' : ((c • multOfBcf ha₀ g) u : Lp ℂ 2 (ouMeasure a₀)) =
            (c : ℂ) • multOfBcf ha₀ g u := rfl
        rw [hsm', hsm, Pi.smul_apply, hg, smul_eq_mul]
        simp only [smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc] }
    1 fun g => by
      rw [one_mul]
      change ‖multOfBcf ha₀ g‖ ≤ ‖g‖
      exact norm_mulOp_le _ _ _ _

/-- Helper: `ContDiffOn ℝ 1` on an open set from `HasDerivAt` + continuous derivative. -/
lemma contDiffOn_one_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set ℝ} (hs : IsOpen s) {f f' : ℝ → E}
    (hd : ∀ x ∈ s, HasDerivAt f (f' x) x) (hc : ContinuousOn f' s) :
    ContDiffOn ℝ 1 f s := by
  rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
    contDiffOn_succ_iff_derivWithin hs.uniqueDiffOn]
  refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt,
    fun h => absurd h (by simp), ?_⟩
  rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiffOn_zero]
  refine hc.congr fun x hx => ?_
  rw [derivWithin_of_isOpen hs hx, (hd x hx).deriv]

/-- Helper: if `f` is `ContDiffOn ℝ 1` on an open set `s`, then `deriv f` is continuous at every `x ∈ s`. -/
lemma continuousAt_deriv_of_contDiffOn_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set ℝ} (hs : IsOpen s) {f : ℝ → E} (hf : ContDiffOn ℝ 1 f s) {x : ℝ} (hx : x ∈ s) :
    ContinuousAt (deriv f) x := by
  have h1 := (contDiffOn_succ_iff_derivWithin (𝕜 := ℝ) hs.uniqueDiffOn (n := (0 : ℕ))).mp
    (by rwa [show (((0 : ℕ) : WithTop ℕ∞) + 1 : WithTop ℕ∞) = 1 by norm_num])
  have hc : ContinuousOn (derivWithin f s) s :=
    (contDiffOn_zero (𝕜 := ℝ)).mp (by simpa using h1.2.2)
  have hca : ContinuousAt (derivWithin f s) x := hc.continuousAt (hs.mem_nhds hx)
  refine hca.congr ?_
  filter_upwards [hs.mem_nhds hx] with y hy
  exact derivWithin_of_isOpen hs hy

lemma hasDerivAt_comp_left_clm {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (A : Y →L[ℂ] Z) {f : ℝ → X →L[ℂ] Y} {f' : X →L[ℂ] Y} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => A.comp (f s)) (A.comp f') t :=
  ((ContinuousLinearMap.compL ℂ X Y Z A).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hf

lemma continuousAt_comp_left_clm {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (A : Y →L[ℂ] Z) {f : ℝ → X →L[ℂ] Y} {t : ℝ}
    (hf : ContinuousAt f t) :
    ContinuousAt (fun s => A.comp (f s)) t :=
  ((ContinuousLinearMap.compL ℂ X Y Z A).restrictScalars ℝ).continuous.continuousAt.comp hf

lemma hasDerivAt_comp_right_clm {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (B : X →L[ℂ] Y) {f : ℝ → Y →L[ℂ] Z} {f' : Y →L[ℂ] Z} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).comp B) (f'.comp B) t :=
  (((ContinuousLinearMap.compL ℂ X Y Z).flip B).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hf

lemma hasDerivAt_add_clm {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {f g : ℝ → X →L[ℂ] Y} {f' g' : X →L[ℂ] Y} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => f s + g s) (f' + g') t :=
  hf.add hg

lemma hasDerivAt_const_sub_smul_clm {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (C D : X →L[ℂ] Y) {a : ℝ → ℝ} {a' a₀ t : ℝ}
    (ha : HasDerivAt a a' t) :
    HasDerivAt (fun s => C - (a s - a₀) • D) ((-a') • D) t := by
  have h := ((ha.sub_const a₀).smul_const D).const_sub C
  rwa [← neg_smul] at h

lemma hasDerivAt_clm_apply_clm {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {L : ℝ → X →L[ℂ] Y} {L' : X →L[ℂ] Y} {f : ℝ → X} {f' : X} {t : ℝ}
    (hL : HasDerivAt L L' t) (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => L s (f s)) (L' (f t) + L t f') t := by
  let R : (X →L[ℂ] Y) →L[ℝ] (X →L[ℝ] Y) :=
    LinearMap.mkContinuous
      { toFun := fun A => A.restrictScalars ℝ
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1 fun A => by
        rw [one_mul]
        exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x => A.le_opNorm x
  exact (R.hasFDerivAt.comp_hasDerivAt t hL).clm_apply hf

lemma contDiffOn_comp_right_clm {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (B : X →L[ℂ] Y) {f : ℝ → Y →L[ℂ] Z} {s : Set ℝ}
    (hf : ContDiffOn ℝ 1 f s) :
    ContDiffOn ℝ 1 (fun t => (f t).comp B) s :=
  (((ContinuousLinearMap.compL ℂ X Y Z).flip B).restrictScalars ℝ).contDiff.comp_contDiffOn hf

lemma contDiffOn_apply_clm {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (x : X) {f : ℝ → X →L[ℂ] Y} {s : Set ℝ}
    (hf : ContDiffOn ℝ 1 f s) :
    ContDiffOn ℝ 1 (fun t => f t x) s :=
  ((ContinuousLinearMap.apply ℂ Y x).restrictScalars ℝ).contDiff.comp_contDiffOn hf

lemma contDiffOn_clm_map {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (A : X →L[ℂ] Y) {f : ℝ → X} {s : Set ℝ}
    (hf : ContDiffOn ℝ 1 f s) :
    ContDiffOn ℝ 1 (fun t => A (f t)) s :=
  (A.restrictScalars ℝ).contDiff.comp_contDiffOn hf

lemma hasDerivAt_clm_map {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (A : X →L[ℂ] Y) {f : ℝ → X} {f' : X} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => A (f s)) (A f') t :=
  (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hf

/-- Helper: assemble a `2 × 2` block CLM on `𝓗 × 𝓗` linearly from 4 operator entries. -/
noncomputable def block2x2L (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] :
    ((H →L[ℂ] H) × (H →L[ℂ] H) × (H →L[ℂ] H) × (H →L[ℂ] H)) →L[ℝ]
      (H × H →L[ℂ] H × H) :=
  let f11 : (H →L[ℂ] H) →L[ℝ] (H × H →L[ℂ] H × H) :=
    ((ContinuousLinearMap.compL ℂ (H × H) H (H × H) (ContinuousLinearMap.inl ℂ H H)).comp
      ((ContinuousLinearMap.compL ℂ (H × H) H H).flip (ContinuousLinearMap.fst ℂ H H))).restrictScalars ℝ
  let f12 : (H →L[ℂ] H) →L[ℝ] (H × H →L[ℂ] H × H) :=
    ((ContinuousLinearMap.compL ℂ (H × H) H (H × H) (ContinuousLinearMap.inl ℂ H H)).comp
      ((ContinuousLinearMap.compL ℂ (H × H) H H).flip (ContinuousLinearMap.snd ℂ H H))).restrictScalars ℝ
  let f21 : (H →L[ℂ] H) →L[ℝ] (H × H →L[ℂ] H × H) :=
    ((ContinuousLinearMap.compL ℂ (H × H) H (H × H) (ContinuousLinearMap.inr ℂ H H)).comp
      ((ContinuousLinearMap.compL ℂ (H × H) H H).flip (ContinuousLinearMap.fst ℂ H H))).restrictScalars ℝ
  let f22 : (H →L[ℂ] H) →L[ℝ] (H × H →L[ℂ] H × H) :=
    ((ContinuousLinearMap.compL ℂ (H × H) H (H × H) (ContinuousLinearMap.inr ℂ H H)).comp
      ((ContinuousLinearMap.compL ℂ (H × H) H H).flip (ContinuousLinearMap.snd ℂ H H))).restrictScalars ℝ
  f11.comp (ContinuousLinearMap.fst ℝ _ _) +
    f12.comp ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) +
    f21.comp ((ContinuousLinearMap.fst ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))) +
    f22.comp ((ContinuousLinearMap.snd ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))

lemma block2x2L_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (A B C D : H →L[ℂ] H) (w : H × H) :
    block2x2L H (A, B, C, D) w = (A w.1 + B w.2, C w.1 + D w.2) := by
  ext1 <;> simp [block2x2L]

/-- The `2 × 2` multiplier perturbation `M(β)` for the constructed family relative to base `β₀`:
`M(β)(u, v) = ((μ(β) - μ(β₀)) u - (E(β) - E(β₀)) u - ν (r(β) - r(β₀)) v,
               ν⁻¹ (E(β) - E(β₀)) u + (r(β) - r(β₀)) v)`. -/
noncomputable def physMultPert (K K' : ℝ → ℝ → ℝ) (ν β₀ : ℝ) (ha₀ : 0 < a₀) (β : ℝ) :
    (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) :=
  let H := Lp ℂ 2 (ouMeasure a₀)
  let dμ : ℝ := ProfileC1.refMu K K' ν β - ProfileC1.refMu K K' ν β₀
  let dE : H →L[ℂ] H := multOfBcfL ha₀ (ProfileC1.refEBcf K K' ν β - ProfileC1.refEBcf K K' ν β₀)
  let dR : H →L[ℂ] H := multOfBcfL ha₀ (ProfileC1.refRBcf K K' ν β - ProfileC1.refRBcf K K' ν β₀)
  block2x2L H (dμ • (1 : H →L[ℂ] H) - dE, (-ν) • dR, ν⁻¹ • dE, dR)

lemma physMultPert_self (K K' : ℝ → ℝ → ℝ) (ν β₀ : ℝ) (ha₀ : 0 < a₀) :
    physMultPert K K' ν β₀ ha₀ β₀ = 0 := by
  apply ContinuousLinearMap.ext; intro w; simp [physMultPert, block2x2L_apply]

/-- Derivative of `physMultPert` at `β` in `ℒ(𝓗₀, 𝓗₀)`. -/
noncomputable def physMultPertDeriv (K K' : ℝ → ℝ → ℝ) (ν : ℝ) (ha₀ : 0 < a₀) (β : ℝ) :
    (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) :=
  let H := Lp ℂ 2 (ouMeasure a₀)
  let μ' : ℝ := deriv (ProfileC1.refMu K K' ν) β
  let E' : H →L[ℂ] H := multOfBcfL ha₀ (deriv (ProfileC1.refEBcf K K' ν) β)
  let R' : H →L[ℂ] H := multOfBcfL ha₀ (deriv (ProfileC1.refRBcf K K' ν) β)
  block2x2L H (μ' • (1 : H →L[ℂ] H) - E', (-ν) • R', ν⁻¹ • E', R')

/-- `physMultPert` is `ContDiffOn ℝ 1` on `Ioi β₁` with explicit derivative `physMultPertDeriv`. -/
lemma physMultPert_C1 {K K' : ℝ → ℝ → ℝ} {ν β₁ β₀ : ℝ} (ha₀ : 0 < a₀)
    (hMu : ContDiffOn ℝ 1 (ProfileC1.refMu K K' ν) (Ici β₁))
    (hE : ContDiffOn ℝ 1 (ProfileC1.refEBcf K K' ν) (Ici β₁))
    (hR : ContDiffOn ℝ 1 (ProfileC1.refRBcf K K' ν) (Ici β₁)) :
    ContDiffOn ℝ 1 (physMultPert K K' ν β₀ ha₀) (Ioi β₁) ∧
      ∀ β ∈ Ioi β₁, HasDerivAt (physMultPert K K' ν β₀ ha₀)
        (physMultPertDeriv K K' ν ha₀ β) β ∧
      ContinuousAt (physMultPertDeriv K K' ν ha₀) β := by
  set H := Lp ℂ 2 (ouMeasure a₀)
  have hsub : Ioi β₁ ⊆ Ici β₁ := Ioi_subset_Ici_self
  have hMuO : ContDiffOn ℝ 1 (ProfileC1.refMu K K' ν) (Ioi β₁) := hMu.mono hsub
  have hEO : ContDiffOn ℝ 1 (ProfileC1.refEBcf K K' ν) (Ioi β₁) := hE.mono hsub
  have hRO : ContDiffOn ℝ 1 (ProfileC1.refRBcf K K' ν) (Ioi β₁) := hR.mono hsub
  have hcd_dE : ContDiffOn ℝ 1 (fun β => multOfBcfL ha₀ (ProfileC1.refEBcf K K' ν β -
      ProfileC1.refEBcf K K' ν β₀)) (Ioi β₁) :=
    (multOfBcfL ha₀).contDiff.comp_contDiffOn (hEO.sub contDiffOn_const)
  have hcd_dR : ContDiffOn ℝ 1 (fun β => multOfBcfL ha₀ (ProfileC1.refRBcf K K' ν β -
      ProfileC1.refRBcf K K' ν β₀)) (Ioi β₁) :=
    (multOfBcfL ha₀).contDiff.comp_contDiffOn (hRO.sub contDiffOn_const)
  have hcd_dμ : ContDiffOn ℝ 1 (fun β => (ProfileC1.refMu K K' ν β -
      ProfileC1.refMu K K' ν β₀) • (1 : H →L[ℂ] H)) (Ioi β₁) :=
    (hMuO.sub contDiffOn_const).smul contDiffOn_const
  have hcd_M : ContDiffOn ℝ 1 (physMultPert K K' ν β₀ ha₀) (Ioi β₁) := by
    unfold physMultPert
    exact (block2x2L H).contDiff.comp_contDiffOn
      ((hcd_dμ.sub hcd_dE).prodMk
        (((contDiffOn_const (c := (-ν : ℝ))).smul hcd_dR).prodMk
          (((contDiffOn_const (c := (ν⁻¹ : ℝ))).smul hcd_dE).prodMk hcd_dR)))
  refine ⟨hcd_M, fun β hβ => ?_⟩
  have hnhds : Ioi β₁ ∈ 𝓝 β := isOpen_Ioi.mem_nhds hβ
  have hd_at : ∀ t ∈ Ioi β₁, HasDerivAt (physMultPert K K' ν β₀ ha₀)
      (physMultPertDeriv K K' ν ha₀ t) t := fun t ht => by
    have htn : Ioi β₁ ∈ 𝓝 t := isOpen_Ioi.mem_nhds ht
    have hdMu : HasDerivAt (ProfileC1.refMu K K' ν) (deriv (ProfileC1.refMu K K' ν) t) t :=
      ((hMuO.contDiffAt htn).differentiableAt one_ne_zero).hasDerivAt
    have hdE : HasDerivAt (ProfileC1.refEBcf K K' ν) (deriv (ProfileC1.refEBcf K K' ν) t) t :=
      ((hEO.contDiffAt htn).differentiableAt one_ne_zero).hasDerivAt
    have hdR : HasDerivAt (ProfileC1.refRBcf K K' ν) (deriv (ProfileC1.refRBcf K K' ν) t) t :=
      ((hRO.contDiffAt htn).differentiableAt one_ne_zero).hasDerivAt
    have hd1 := (multOfBcfL ha₀).hasFDerivAt.comp_hasDerivAt t
      (hdE.sub_const (ProfileC1.refEBcf K K' ν β₀))
    have hd2 := (multOfBcfL ha₀).hasFDerivAt.comp_hasDerivAt t
      (hdR.sub_const (ProfileC1.refRBcf K K' ν β₀))
    have hd0 := (hdMu.sub_const (ProfileC1.refMu K K' ν β₀)).smul_const (1 : H →L[ℂ] H)
    unfold physMultPert physMultPertDeriv
    exact (block2x2L H).hasFDerivAt.comp_hasDerivAt t
      ((hd0.sub hd1).prodMk ((hd2.const_smul (-ν)).prodMk ((hd1.const_smul ν⁻¹).prodMk hd2)))
  have hcM : ContinuousAt (physMultPertDeriv K K' ν ha₀) β := by
    have hcd0 : ContinuousAt (deriv (physMultPert K K' ν β₀ ha₀)) β :=
      continuousAt_deriv_of_contDiffOn_one isOpen_Ioi hcd_M hβ
    refine hcd0.congr ?_
    filter_upwards [hnhds] with t ht
    exact (hd_at t ht).deriv
  exact ⟨hd_at β hβ, hcM⟩

/-- The base coupled operator lifted to a bounded linear map `𝒟₀ →L[ℂ] 𝓗₀`. -/
noncomputable def baseCoupledDom (ha₀ : 0 < a₀) {ν : ℝ} (_hν1 : 1 / 2 ≤ ν) (_hν2 : ν ≤ 1)
    (Vm βm γm ρm : Mult) :
    dom0Submodule ha₀ →L[ℂ] (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) :=
  let H := Lp ℂ 2 (ouMeasure a₀)
  let L₁ : dom0Submodule ha₀ →L[ℂ] H :=
    (ν : ℂ) • ((ContinuousLinearMap.fst ℂ H H).comp (dom0Gen ha₀)) -
      (((1 - ν) * a₀ : ℝ) : ℂ) • ((ContinuousLinearMap.fst ℂ H H).comp (dom0Dil ha₀)) +
      Vm.op.comp ((ContinuousLinearMap.fst ℂ H H).comp (dom0Incl ha₀)) +
      βm.op.comp ((ContinuousLinearMap.snd ℂ H H).comp (dom0Incl ha₀))
  let L₂ : dom0Submodule ha₀ →L[ℂ] H :=
    (ContinuousLinearMap.snd ℂ H H).comp (dom0Gen ha₀) +
      γm.op.comp ((ContinuousLinearMap.fst ℂ H H).comp (dom0Incl ha₀)) +
      ρm.op.comp ((ContinuousLinearMap.snd ℂ H H).comp (dom0Incl ha₀))
  L₁.prod L₂

lemma baseCoupledDom_apply (ha₀ : 0 < a₀) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Vm βm γm ρm : Mult) (w : dom0Submodule ha₀) :
    baseCoupledDom ha₀ hν1 hν2 Vm βm γm ρm w =
      coupledLin ha₀ hν1 hν2 Vm βm γm ρm (dom0ToDom ha₀ w) := by
  have hg := dom0Gen_eq_ouGenProd ha₀ w
  refine Prod.ext ?_ ?_
  · change (ν : ℂ) • (dom0Gen ha₀ w).1 - (((1 - ν) * a₀ : ℝ) : ℂ) • (dom0Dil ha₀ w).1 +
        Vm.op (dom0Incl ha₀ w).1 + βm.op (dom0Incl ha₀ w).2 =
      commonOp ha₀ hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound
        ⟨(dom0Incl ha₀ w).1, (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).1⟩ +
      βm.op (dom0Incl ha₀ w).2
    rw [commonOp_eq_dil ha₀ hν1 hν2 Vm.meas Vm.K0 Vm.bound, hg]; rfl
  · change (dom0Gen ha₀ w).2 + γm.op (dom0Incl ha₀ w).1 + ρm.op (dom0Incl ha₀ w).2 =
      ouGen ha₀ ⟨(dom0Incl ha₀ w).2, (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).2⟩ +
      (γm.op (dom0Incl ha₀ w).1 + ρm.op (dom0Incl ha₀ w).2)
    rw [hg, add_assoc]; rfl

/-- The full physical operator family `β ↦ 𝓛_β ∈ ℒ(𝒟₀, 𝓗₀)` on the fixed domain `𝒟₀`. -/
noncomputable def physOpDom (K K' : ℝ → ℝ → ℝ) {ν : ℝ} (β₀ : ℝ) (ha₀ : 0 < a₀)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm βm γm ρm : Mult) (β : ℝ) :
    dom0Submodule ha₀ →L[ℂ] (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) :=
  baseCoupledDom ha₀ hν1 hν2 Vm βm γm ρm -
    (ProfileC1.refA K K' ν β - a₀) • dom0Dil ha₀ +
    (physMultPert K K' ν β₀ ha₀ β).comp (dom0Incl ha₀)

lemma physOpDom_apply_eq_driftFamily (K K' : ℝ → ℝ → ℝ) {ν : ℝ} (β₀ : ℝ) (ha₀ : 0 < a₀)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm βm γm ρm : Mult) (β : ℝ) (w : dom0Submodule ha₀) :
    physOpDom K K' β₀ ha₀ hν1 hν2 Vm βm γm ρm β w =
      driftFamily ha₀ hν1 hν2 Vm βm γm ρm (ProfileC1.refA K K' ν)
        (physMultPert K K' ν β₀ ha₀) β (dom0ToDom ha₀ w) := by
  simp only [physOpDom, add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    baseCoupledDom_apply, dom0Dil_apply, driftFamily, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, Submodule.subtype_apply,
    ContinuousLinearMap.coe_coe]
  rfl

/-- Physical `∂_β`-derivative of `physOpDom` in `ℒ(𝒟₀, 𝓗₀)`:
`(∂_β 𝓛_β) U = -a'(β) (x ∂_x ⊕ x ∂_x) U + M'(β) U`. -/
noncomputable def physOpDomDeriv (K K' : ℝ → ℝ → ℝ) (ν : ℝ) (ha₀ : 0 < a₀) (β : ℝ) :
    dom0Submodule ha₀ →L[ℂ] (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) :=
  (-(deriv (ProfileC1.refA K K' ν) β)) • dom0Dil ha₀ +
    (physMultPertDeriv K K' ν ha₀ β).comp (dom0Incl ha₀)

set_option maxHeartbeats 800000 in
/-- `physOpDom` is `ContDiffOn ℝ 1` on `Ioi β₁` with derivative `physOpDomDeriv`. -/
lemma physOpDom_C1 {K K' : ℝ → ℝ → ℝ} {ν β₁ β₀ : ℝ} (ha₀ : 0 < a₀)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm βm γm ρm : Mult)
    (hA : ContDiffOn ℝ 1 (ProfileC1.refA K K' ν) (Ici β₁))
    (hMu : ContDiffOn ℝ 1 (ProfileC1.refMu K K' ν) (Ici β₁))
    (hE : ContDiffOn ℝ 1 (ProfileC1.refEBcf K K' ν) (Ici β₁))
    (hR : ContDiffOn ℝ 1 (ProfileC1.refRBcf K K' ν) (Ici β₁)) :
    ContDiffOn ℝ 1 (physOpDom K K' β₀ ha₀ hν1 hν2 Vm βm γm ρm) (Ioi β₁) ∧
      ∀ β ∈ Ioi β₁, HasDerivAt (physOpDom K K' β₀ ha₀ hν1 hν2 Vm βm γm ρm)
        (physOpDomDeriv K K' ν ha₀ β) β := by
  have hAO : ContDiffOn ℝ 1 (ProfileC1.refA K K' ν) (Ioi β₁) := hA.mono Ioi_subset_Ici_self
  obtain ⟨hM_cd, hM_d⟩ := physMultPert_C1 ha₀ (β₀ := β₀) hMu hE hR
  have hcd : ContDiffOn ℝ 1 (physOpDom K K' β₀ ha₀ hν1 hν2 Vm βm γm ρm) (Ioi β₁) := by
    unfold physOpDom
    exact (contDiffOn_const.sub ((hAO.sub contDiffOn_const).smul contDiffOn_const)).add
      (contDiffOn_comp_right_clm (dom0Incl ha₀) hM_cd)
  refine ⟨hcd, fun β hβ => ?_⟩
  have hdA : HasDerivAt (ProfileC1.refA K K' ν) (deriv (ProfileC1.refA K K' ν) β) β :=
    ((hAO.contDiffAt (isOpen_Ioi.mem_nhds hβ)).differentiableAt one_ne_zero).hasDerivAt
  have hd1 : HasDerivAt (fun t => baseCoupledDom ha₀ hν1 hν2 Vm βm γm ρm -
      (ProfileC1.refA K K' ν t - a₀) • dom0Dil ha₀)
      (-(deriv (ProfileC1.refA K K' ν) β) • dom0Dil ha₀) β :=
    hasDerivAt_const_sub_smul_clm (baseCoupledDom ha₀ hν1 hν2 Vm βm γm ρm) (dom0Dil ha₀) hdA
  have hd2 : HasDerivAt (fun t => (physMultPert K K' ν β₀ ha₀ t).comp (dom0Incl ha₀))
      ((physMultPertDeriv K K' ν ha₀ β).comp (dom0Incl ha₀)) β :=
    hasDerivAt_comp_right_clm (dom0Incl ha₀) (hM_d β hβ).1
  exact hasDerivAt_add_clm hd1 hd2

set_option maxHeartbeats 800000 in
/-- **Equation `ampparamv4:Ldot`**: for any `U ∈ 𝒟₀` whose reaction-derivative factor
`ℬ_β(U) = reactionDerivFactor K K' ν β (ouRep U.1) (ouRep U.2)` lies in `L²(ouMeasure a₀)`,
the physical `β ∂_β` derivative `β • physOpDomDeriv ... β U` equals
`ȧ (-dilProd ha₀ U) + μ̇ (U.1, 0) + C_r (ℬ_β U)` where `C_r h = (-√E h, ν⁻¹ √E h)`. -/
lemma physOpDom_Ldot_eq {K K' : ℝ → ℝ → ℝ} {ν β₁ β : ℝ} (ha₀ : 0 < a₀)
    (hν0 : 0 < ν) (hβ : β₁ < β)
    (hE_cd : ContDiffOn ℝ 1 (ProfileC1.refEBcf K K' ν) (Ici β₁))
    (hR_cd : ContDiffOn ℝ 1 (ProfileC1.refRBcf K K' ν) (Ici β₁))
    (hE_val : ∀ t ≥ β₁, ∀ ξ : Ici (0 : ℝ), ProfileC1.refEBcf K K' ν t ξ = ProfileC1.refE K K' ν t ξ)
    (hR_val : ∀ t ≥ β₁, ∀ ξ : Ici (0 : ℝ), ProfileC1.refRBcf K K' ν t ξ = ProfileC1.refR K K' ν t ξ)
    (hF_pos : ∀ ξ ≥ 0, 0 < ProfileC1.refF K K' ν β ξ)
    (hW_pt : ∀ ξ ≥ 0, DifferentiableAt ℝ (fun t => ProfileC1.refW K K' ν t ξ) β)
    (w : dom0Submodule ha₀)
    {Bφ : Lp ℂ 2 (ouMeasure a₀)}
    (hBφ : (Bφ : ℝ → ℂ) =ᵐ[ouMeasure a₀]
      reactionDerivFactor K K' ν β
        (ouRep ha₀ (dom0Incl ha₀ w).1) (ouRep ha₀ (dom0Incl ha₀ w).2))
    {CrB : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)}
    (hCr1 : (CrB.1 : ℝ → ℂ) =ᵐ[ouMeasure a₀]
      fun x => -((Real.sqrt (ProfileC1.refE K K' ν β x) : ℝ) : ℂ) * (Bφ : ℝ → ℂ) x)
    (hCr2 : (CrB.2 : ℝ → ℂ) =ᵐ[ouMeasure a₀]
      fun x => ((ν⁻¹ * Real.sqrt (ProfileC1.refE K K' ν β x) : ℝ) : ℂ) * (Bφ : ℝ → ℂ) x) :
    β • physOpDomDeriv K K' ν ha₀ β w =
      ((β * deriv (ProfileC1.refA K K' ν) β : ℝ) : ℂ) • (-dom0Dil ha₀ w) +
      ((β * deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) • ((dom0Incl ha₀ w).1, 0) + CrB := by
  have hnhds : Ici β₁ ∈ 𝓝 β := Filter.mem_of_superset (Ioi_mem_nhds hβ) Ioi_subset_Ici_self
  have hEd : HasDerivAt (ProfileC1.refEBcf K K' ν) (deriv (ProfileC1.refEBcf K K' ν) β) β :=
    ((hE_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hRd : HasDerivAt (ProfileC1.refRBcf K K' ν) (deriv (ProfileC1.refRBcf K K' ν) β) β :=
    ((hR_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hE_pt : ∀ x : Ici (0 : ℝ),
      deriv (ProfileC1.refEBcf K K' ν) β x =
        ProfileC1.refE K K' ν β x * deriv (fun t => ProfileC1.refW K K' ν t x) β := fun x => by
    let ev : BoundedContinuousFunction (Ici (0 : ℝ)) ℝ →L[ℝ] ℝ :=
      BoundedContinuousFunction.evalCLM ℝ x
    have h1 : HasDerivAt (fun t => ProfileC1.refEBcf K K' ν t x)
        (deriv (ProfileC1.refEBcf K K' ν) β x) β := ev.hasFDerivAt.comp_hasDerivAt β hEd
    have heq : (fun t => ProfileC1.refEBcf K K' ν t x) =ᶠ[𝓝 β]
        (fun t => ProfileC1.refE K K' ν t x) := by
      filter_upwards [hnhds] with t ht; exact hE_val t ht x
    have h2 : HasDerivAt (fun t => ProfileC1.refE K K' ν t x)
        (ProfileC1.refE K K' ν β x * deriv (fun t => ProfileC1.refW K K' ν t x) β) β := by
      unfold ProfileC1.refE; exact (hW_pt x x.2).hasDerivAt.exp
    exact (h1.congr_of_eventuallyEq heq.symm).unique h2
  have hR_pt : ∀ x : Ici (0 : ℝ),
      deriv (ProfileC1.refRBcf K K' ν) β x = deriv (fun t => ProfileC1.refR K K' ν t x) β := fun x => by
    let ev : BoundedContinuousFunction (Ici (0 : ℝ)) ℝ →L[ℝ] ℝ :=
      BoundedContinuousFunction.evalCLM ℝ x
    have h1 : HasDerivAt (fun t => ProfileC1.refRBcf K K' ν t x)
        (deriv (ProfileC1.refRBcf K K' ν) β x) β := ev.hasFDerivAt.comp_hasDerivAt β hRd
    have heq : (fun t => ProfileC1.refRBcf K K' ν t x) =ᶠ[𝓝 β]
        (fun t => ProfileC1.refR K K' ν t x) := by
      filter_upwards [hnhds] with t ht; exact hR_val t ht x
    exact (h1.congr_of_eventuallyEq heq.symm).deriv.symm
  have hform1 := mem_formDomain_of_ouDomain ha₀
    ⟨(dom0Incl ha₀ w).1, (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).1⟩
  have hform2 := mem_formDomain_of_ouDomain ha₀
    ⟨(dom0Incl ha₀ w).2, (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).2⟩
  have hE_ae := multOfBcf_ae ha₀ (deriv (ProfileC1.refEBcf K K' ν) β) (dom0Incl ha₀ w).1
  have hR_ae := multOfBcf_ae ha₀ (deriv (ProfileC1.refRBcf K K' ν) β) (dom0Incl ha₀ w).2
  have h_reac_ae : ∀ x > 0,
      (ProfileC1.refE K K' ν β x : ℂ) *
        ((β * deriv (fun t => ProfileC1.refW K K' ν t x) β : ℝ) : ℂ) *
        ouRep ha₀ (dom0Incl ha₀ w).1 x +
      (ν : ℂ) * ((β * deriv (fun t => ProfileC1.refR K K' ν t x) β : ℝ) : ℂ) *
        ouRep ha₀ (dom0Incl ha₀ w).2 x =
      ((Real.sqrt (ProfileC1.refE K K' ν β x) : ℝ) : ℂ) *
        reactionDerivFactor K K' ν β
          (ouRep ha₀ (dom0Incl ha₀ w).1) (ouRep ha₀ (dom0Incl ha₀ w).2) x := fun x hx => by
    have hEpos : 0 < ProfileC1.refE K K' ν β x := Real.exp_pos _
    have hFpos : 0 < ProfileC1.refF K K' ν β x := hF_pos x hx.le
    have hsq : Real.sqrt (ProfileC1.refE K K' ν β x) * Real.sqrt (ProfileC1.refE K K' ν β x) =
        ProfileC1.refE K K' ν β x := Real.mul_self_sqrt hEpos.le
    have hRdef : ProfileC1.refR K K' ν β x =
        1 / ν * ProfileC1.refE K K' ν β x * ProfileC1.refF K K' ν β x := rfl
    have h2 : ProfileC1.refE K K' ν β x * (ProfileC1.refF K K' ν β x *
        (β * deriv (fun t => ProfileC1.refR K K' ν t x) β / ProfileC1.refR K K' ν β x)) =
        ν * (β * deriv (fun t => ProfileC1.refR K K' ν t x) β) := by
      rw [hRdef]; field_simp [hν0.ne', hEpos.ne', hFpos.ne']
    unfold reactionDerivFactor
    have hsqC : ((Real.sqrt (ProfileC1.refE K K' ν β x) : ℝ) : ℂ) *
        ((Real.sqrt (ProfileC1.refE K K' ν β x) : ℝ) : ℂ) =
        (ProfileC1.refE K K' ν β x : ℂ) := by exact_mod_cast hsq
    have h2C : (ProfileC1.refE K K' ν β x : ℂ) *
        ((ProfileC1.refF K K' ν β x *
          (β * deriv (fun t => ProfileC1.refR K K' ν t x) β / ProfileC1.refR K K' ν β x) : ℝ) : ℂ) =
        (ν : ℂ) * ((β * deriv (fun t => ProfileC1.refR K K' ν t x) β : ℝ) : ℂ) := by
      exact_mod_cast h2
    calc (ProfileC1.refE K K' ν β x : ℂ) *
            ((β * deriv (fun t => ProfileC1.refW K K' ν t x) β : ℝ) : ℂ) *
            ouRep ha₀ (dom0Incl ha₀ w).1 x +
          (ν : ℂ) * ((β * deriv (fun t => ProfileC1.refR K K' ν t x) β : ℝ) : ℂ) *
            ouRep ha₀ (dom0Incl ha₀ w).2 x
        = (ProfileC1.refE K K' ν β x : ℂ) *
            (((β * deriv (fun t => ProfileC1.refW K K' ν t x) β : ℝ) : ℂ) *
              ouRep ha₀ (dom0Incl ha₀ w).1 x +
            ((ProfileC1.refF K K' ν β x *
              (β * deriv (fun t => ProfileC1.refR K K' ν t x) β / ProfileC1.refR K K' ν β x) : ℝ) : ℂ) *
              ouRep ha₀ (dom0Incl ha₀ w).2 x) := by
            rw [mul_add, ← mul_assoc, ← mul_assoc, h2C]
      _ = ((Real.sqrt (ProfileC1.refE K K' ν β x) : ℝ) : ℂ) *
            (((Real.sqrt (ProfileC1.refE K K' ν β x) : ℝ) : ℂ) *
              (((β * deriv (fun t => ProfileC1.refW K K' ν t x) β : ℝ) : ℂ) *
                ouRep ha₀ (dom0Incl ha₀ w).1 x +
              ((ProfileC1.refF K K' ν β x *
                (β * deriv (fun t => ProfileC1.refR K K' ν t x) β / ProfileC1.refR K K' ν β x) : ℝ) : ℂ) *
                ouRep ha₀ (dom0Incl ha₀ w).2 x)) := by
            rw [← mul_assoc, hsqC]
  let E'u : Lp ℂ 2 (ouMeasure a₀) := multOfBcf ha₀ (deriv (ProfileC1.refEBcf K K' ν) β) (dom0Incl ha₀ w).1
  let R'v : Lp ℂ 2 (ouMeasure a₀) := multOfBcf ha₀ (deriv (ProfileC1.refRBcf K K' ν) β) (dom0Incl ha₀ w).2
  let M1 : Lp ℂ 2 (ouMeasure a₀) :=
    ((deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) • (dom0Incl ha₀ w).1 - E'u + ((-ν : ℝ) : ℂ) • R'v
  let M2 : Lp ℂ 2 (ouMeasure a₀) := ((ν⁻¹ : ℝ) : ℂ) • E'u + R'v
  have hM_comp : physMultPertDeriv K K' ν ha₀ β (dom0Incl ha₀ w) = (M1, M2) := by
    unfold physMultPertDeriv; rw [block2x2L_apply]; rfl
  have h1_part : (β • (physMultPertDeriv K K' ν ha₀ β (dom0Incl ha₀ w))).1 =
      ((β * deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) • (dom0Incl ha₀ w).1 + CrB.1 := by
    rw [Prod.smul_fst, hM_comp]
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (β : ℂ) M1,
      Lp.coeFn_add (((deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) • (dom0Incl ha₀ w).1 - E'u)
        (((-ν : ℝ) : ℂ) • R'v),
      Lp.coeFn_sub (((deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) • (dom0Incl ha₀ w).1) E'u,
      Lp.coeFn_smul ((deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) (dom0Incl ha₀ w).1,
      Lp.coeFn_smul ((-ν : ℝ) : ℂ) R'v,
      Lp.coeFn_add (((β * deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) • (dom0Incl ha₀ w).1) CrB.1,
      Lp.coeFn_smul ((β * deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) (dom0Incl ha₀ w).1,
      hE_ae, hR_ae, hCr1, hBφ, (ouRep_spec ha₀ hform1).2.1, (ouRep_spec ha₀ hform2).2.1,
      ae_ouMeasure_of_pos (b := a₀) fun x hx => hx] with
      x hs1 ha1 hs2 hsm1 hsm2 ha2 hsm3 hEa hRa hC1 hB hu1 hu2 hpos
    change (((β : ℂ) • M1 : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) x = _
    rw [hs1, Pi.smul_apply, ha1, Pi.add_apply, hs2, Pi.sub_apply, hsm1, Pi.smul_apply,
      hsm2, Pi.smul_apply, ha2, Pi.add_apply, hsm3, Pi.smul_apply]
    simp only [E'u, R'v]
    rw [hEa, hRa, hC1, hB, hu1, hu2, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hx_max : (⟨max x 0, le_max_right x 0⟩ : Ici (0 : ℝ)) = ⟨x, hpos.le⟩ :=
      Subtype.ext (max_eq_left hpos.le)
    rw [hx_max, hE_pt ⟨x, hpos.le⟩, hR_pt ⟨x, hpos.le⟩]
    have hrec := h_reac_ae x hpos
    simp only [Complex.ofReal_mul, Complex.ofReal_neg] at hrec ⊢
    linear_combination -hrec
  have h2_part : (β • (physMultPertDeriv K K' ν ha₀ β (dom0Incl ha₀ w))).2 = CrB.2 := by
    rw [Prod.smul_snd, hM_comp]
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (β : ℂ) M2,
      Lp.coeFn_add (((ν⁻¹ : ℝ) : ℂ) • E'u) R'v,
      Lp.coeFn_smul ((ν⁻¹ : ℝ) : ℂ) E'u, hE_ae, hR_ae, hCr2, hBφ,
      (ouRep_spec ha₀ hform1).2.1, (ouRep_spec ha₀ hform2).2.1,
      ae_ouMeasure_of_pos (b := a₀) fun x hx => hx] with
      x hs1 ha1 hsm1 hEa hRa hC2 hB hu1 hu2 hpos
    change (((β : ℂ) • M2 : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) x = _
    rw [hs1, Pi.smul_apply, ha1, Pi.add_apply, hsm1, Pi.smul_apply]
    simp only [E'u, R'v]
    rw [hEa, hRa, hC2, hB, hu1, hu2, smul_eq_mul, smul_eq_mul]
    have hx_max : (⟨max x 0, le_max_right x 0⟩ : Ici (0 : ℝ)) = ⟨x, hpos.le⟩ :=
      Subtype.ext (max_eq_left hpos.le)
    rw [hx_max, hE_pt ⟨x, hpos.le⟩, hR_pt ⟨x, hpos.le⟩]
    have hrec := h_reac_ae x hpos
    have hνC : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν0.ne'
    have hinv : (ν : ℂ)⁻¹ * (ν : ℂ) = 1 := inv_mul_cancel₀ hνC
    have h1 := congrArg (fun z : ℂ => (ν : ℂ)⁻¹ * z) hrec
    have hinv_t : (ν : ℂ)⁻¹ * ((ν : ℂ) * ((β * deriv (fun t => ProfileC1.refR K K' ν t x) β : ℝ) : ℂ) *
        ouRep ha₀ (dom0Incl ha₀ w).2 x) =
        ((β * deriv (fun t => ProfileC1.refR K K' ν t x) β : ℝ) : ℂ) *
        ouRep ha₀ (dom0Incl ha₀ w).2 x := by
      rw [← mul_assoc, ← mul_assoc, hinv, one_mul]
    rw [mul_add, hinv_t] at h1
    simp only [Complex.ofReal_mul, Complex.ofReal_inv] at h1 ⊢
    linear_combination h1
  have h_dil_smul : β • ((-(deriv (ProfileC1.refA K K' ν) β)) • dom0Dil ha₀ w) =
      ((β * deriv (ProfileC1.refA K K' ν) β : ℝ) : ℂ) • (-dom0Dil ha₀ w) := by
    rw [smul_neg, Complex.coe_smul, smul_smul, mul_neg, neg_smul]
    rfl
  rw [physOpDomDeriv, add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_add, h_dil_smul]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, h1_part]; abel
  · simp only [Prod.snd_add, Prod.smul_snd, h2_part, smul_zero, add_zero]

end MultAndPhysOp

/-! ### Section 3: Lifting `R_β(z)` and `Π_β` to `C¹` maps `ℝ → ℒ(𝓗₀, 𝒟₀)` and `C¹` eigenvalue branches -/

section PertDomC1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Left-multiplied perturbed contour integral
`(2πi)⁻¹ ∮ L(z) (1 - relComp R X z₀ z)⁻¹ dz`. -/
noncomputable def leftPertInt (L R : ℂ → E →L[ℂ] E) (X : E →L[ℂ] E) (z₀ c : ℂ) (r : ℝ) :
    E →L[ℂ] E :=
  (2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(c, r), L z * Ring.inverse (1 - relComp R X z₀ z)

/-- Derivative integrand for `leftPertInt`. -/
noncomputable def leftPertDot (L R : ℂ → E →L[ℂ] E) (X Xd : E →L[ℂ] E) (z₀ c : ℂ) (r : ℝ) :
    E →L[ℂ] E :=
  (2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(c, r),
    L z * Ring.inverse (1 - relComp R X z₀ z) * relComp R Xd z₀ z *
      Ring.inverse (1 - relComp R X z₀ z)

/-- Differentiability of `leftPertInt` at a parameter `β₁` with small Neumann factor. -/
lemma leftPertInt_hasDerivAt_at {L R : ℂ → E →L[ℂ] E} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hLc : ContinuousOn L (sphere c r)) (hRc : ContinuousOn R (sphere c r))
    (z₀ : ℂ) {K : ℝ → E →L[ℂ] E} {Kd : E →L[ℂ] E} {β₁ : ℝ}
    (hK : HasDerivAt K Kd β₁) (hsmall : ∀ z ∈ sphere c r, ‖relComp R (K β₁) z₀ z‖ ≤ 1 / 4) :
    HasDerivAt (fun β => leftPertInt L R (K β) z₀ c r)
      (leftPertDot L R (K β₁) Kd z₀ c r) β₁ := by
  have hGc : ContinuousOn (fun z => 1 + (z₀ - z) • R z) (sphere c r) :=
    continuousOn_const.add ((continuousOn_const.sub continuousOn_id).smul hRc)
  obtain ⟨M, hM⟩ := (isCompact_sphere c r).exists_bound_of_continuousOn hLc
  obtain ⟨N, hN⟩ := (isCompact_sphere c r).exists_bound_of_continuousOn hGc
  obtain ⟨M₁, hM1, hMb⟩ : ∃ M₁ : ℝ, 1 ≤ M₁ ∧ ∀ z ∈ sphere c r, ‖L z‖ ≤ M₁ :=
    ⟨max M 1, le_max_right _ _, fun z hz => (hM z hz).trans (le_max_left _ _)⟩
  obtain ⟨N₁, hN1, hNb⟩ : ∃ N₁ : ℝ, 1 ≤ N₁ ∧ ∀ z ∈ sphere c r, ‖1 + (z₀ - z) • R z‖ ≤ N₁ :=
    ⟨max N 1, le_max_right _ _, fun z hz => (hN z hz).trans (le_max_left _ _)⟩
  have hM0 : 0 < M₁ := by linarith
  have hN0 : 0 < N₁ := by linarith
  have hone : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hKo := hasDerivAt_iff_isLittleO.mp hK
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨C₁, hC₁, hC0⟩ : ∃ C₁ : ℝ, C₁ = ‖Kd‖ + 1 ∧ 0 < C₁ := ⟨_, rfl, by positivity⟩
  have hε₁pos : 0 < ε / (8 * r * M₁ * N₁) := by positivity
  have hA := Asymptotics.isLittleO_iff.mp hKo hε₁pos
  have hB := Asymptotics.isLittleO_iff.mp hKo one_pos
  obtain ⟨δ, hδpos, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * (8 * C₁ * N₁) ≤ 1 ∧
      δ * (16 * r * M₁ * C₁ ^ 2 * N₁ ^ 2) ≤ ε := by
    refine ⟨min (1 / (8 * C₁ * N₁)) (ε / (16 * r * M₁ * C₁ ^ 2 * N₁ ^ 2)), by positivity, ?_, ?_⟩
    · calc min (1 / (8 * C₁ * N₁)) (ε / (16 * r * M₁ * C₁ ^ 2 * N₁ ^ 2)) * (8 * C₁ * N₁)
          ≤ 1 / (8 * C₁ * N₁) * (8 * C₁ * N₁) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ = 1 := div_mul_cancel₀ _ (by positivity)
    · calc min (1 / (8 * C₁ * N₁)) (ε / (16 * r * M₁ * C₁ ^ 2 * N₁ ^ 2)) *
            (16 * r * M₁ * C₁ ^ 2 * N₁ ^ 2)
          ≤ ε / (16 * r * M₁ * C₁ ^ 2 * N₁ ^ 2) * (16 * r * M₁ * C₁ ^ 2 * N₁ ^ 2) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = ε := div_mul_cancel₀ _ (by positivity)
  filter_upwards [hA, hB, Metric.ball_mem_nhds β₁ hδpos] with β hβA hβB hβδ
  rw [Metric.mem_ball, Real.dist_eq] at hβδ
  simp only [Real.norm_eq_abs] at hβA hβB ⊢
  have hsm : ∀ X : E →L[ℂ] E, (β - β₁) • X = ((β - β₁ : ℝ) : ℂ) • X :=
    fun X => (Complex.coe_smul _ X).symm
  rw [hsm] at hβA hβB
  set tc : ℂ := ((β - β₁ : ℝ) : ℂ) with htc
  have hnt : ‖tc‖ = |β - β₁| := by rw [htc, Complex.norm_real, Real.norm_eq_abs]
  have hKn : ‖K β - K β₁‖ ≤ C₁ * |β - β₁| := by
    calc ‖K β - K β₁‖ = ‖(K β - K β₁ - tc • Kd) + tc • Kd‖ := by rw [sub_add_cancel]
      _ ≤ ‖K β - K β₁ - tc • Kd‖ + ‖tc • Kd‖ := norm_add_le _ _
      _ ≤ 1 * |β - β₁| + |β - β₁| * ‖Kd‖ := by rw [norm_smul, hnt]; linarith
      _ = C₁ * |β - β₁| := by rw [hC₁]; ring
  have ht1 : |β - β₁| * (8 * C₁ * N₁) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hβδ.le (by positivity)).trans hδ1
  have ht2 : |β - β₁| * (16 * r * M₁ * C₁ ^ 2 * N₁ ^ 2) ≤ ε :=
    (mul_le_mul_of_nonneg_right hβδ.le (by positivity)).trans hδ2
  have hΔ : ∀ z ∈ sphere c r,
      ‖K β - K β₁‖ * ‖1 + (z₀ - z) • R z‖ ≤ C₁ * |β - β₁| * N₁ := fun z hz =>
    mul_le_mul hKn (hNb z hz) (norm_nonneg _) (by positivity)
  have hQ1 : ∀ z ∈ sphere c r, ‖K β₁ * (1 + (z₀ - z) • R z)‖ < 1 / 2 := fun z hz =>
    lt_of_le_of_lt (hsmall z hz) (by norm_num)
  have hQ2 : ∀ z ∈ sphere c r, ‖K β * (1 + (z₀ - z) • R z)‖ < 1 / 2 := by
    intro z hz
    have e : K β * (1 + (z₀ - z) • R z) =
        K β₁ * (1 + (z₀ - z) • R z) + (K β - K β₁) * (1 + (z₀ - z) • R z) := by
      rw [← add_mul, add_sub_cancel]
    rw [e]
    calc ‖K β₁ * (1 + (z₀ - z) • R z) + (K β - K β₁) * (1 + (z₀ - z) • R z)‖
        ≤ ‖K β₁ * (1 + (z₀ - z) • R z)‖ + ‖(K β - K β₁) * (1 + (z₀ - z) • R z)‖ :=
          norm_add_le _ _
      _ ≤ 1 / 4 + C₁ * |β - β₁| * N₁ :=
          add_le_add (hsmall z hz) ((norm_mul_le _ _).trans (hΔ z hz))
      _ < 1 / 2 := by nlinarith
  have hpt : ∀ z ∈ sphere c r,
      ‖L z * Ring.inverse (1 - relComp R (K β) z₀ z) -
          L z * Ring.inverse (1 - relComp R (K β₁) z₀ z) -
          tc • (L z * Ring.inverse (1 - relComp R (K β₁) z₀ z) *
            relComp R Kd z₀ z * Ring.inverse (1 - relComp R (K β₁) z₀ z))‖ ≤
        M₁ * 2 ^ 3 * (C₁ * |β - β₁| * N₁) ^ 2 +
          M₁ * 2 ^ 2 * (ε / (8 * r * M₁ * N₁) * |β - β₁| * N₁) := by
    intro z hz
    have h := pert_remainder_at (L z) (K β₁) (K β) Kd (1 + (z₀ - z) • R z) tc (hQ1 z hz) (hQ2 z hz)
    refine h.trans ?_
    have hLz := hMb z hz
    have hGz := hNb z hz
    have h12 : ‖(1 : E →L[ℂ] E)‖ + 1 ≤ 2 := by linarith
    have hΔz := hΔ z hz
    have hAz : ‖K β - K β₁ - tc • Kd‖ * ‖1 + (z₀ - z) • R z‖ ≤
        ε / (8 * r * M₁ * N₁) * |β - β₁| * N₁ :=
      mul_le_mul hβA hGz (norm_nonneg _) (by positivity)
    gcongr
  have hu1 : ∀ z ∈ sphere c r, IsUnit (1 - relComp R (K β₁) z₀ z) := fun z hz =>
    isUnit_one_sub_of_norm_lt_one ((hQ1 z hz).trans (by norm_num))
  have hu2 : ∀ z ∈ sphere c r, IsUnit (1 - relComp R (K β) z₀ z) := fun z hz =>
    isUnit_one_sub_of_norm_lt_one ((hQ2 z hz).trans (by norm_num))
  have hinv1 := inv_relComp_continuousOn hRc hu1
  have hinv2 := inv_relComp_continuousOn hRc hu2
  have iβ : CircleIntegrable (fun z => L z * Ring.inverse (1 - relComp R (K β) z₀ z)) c r :=
    (hLc.mul hinv2).circleIntegrable hr.le
  have iβ₁ : CircleIntegrable (fun z => L z * Ring.inverse (1 - relComp R (K β₁) z₀ z)) c r :=
    (hLc.mul hinv1).circleIntegrable hr.le
  have idot : CircleIntegrable (fun z => tc • (L z * Ring.inverse (1 - relComp R (K β₁) z₀ z) *
      relComp R Kd z₀ z * Ring.inverse (1 - relComp R (K β₁) z₀ z))) c r :=
    ((((hLc.mul hinv1).mul (continuousOn_const.mul hGc)).mul hinv1).const_smul tc).circleIntegrable hr.le
  have hident : leftPertInt L R (K β) z₀ c r - leftPertInt L R (K β₁) z₀ c r -
      (β - β₁) • leftPertDot L R (K β₁) Kd z₀ c r =
      (2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(c, r),
        (L z * Ring.inverse (1 - relComp R (K β) z₀ z) -
          L z * Ring.inverse (1 - relComp R (K β₁) z₀ z) -
          tc • (L z * Ring.inverse (1 - relComp R (K β₁) z₀ z) *
            relComp R Kd z₀ z * Ring.inverse (1 - relComp R (K β₁) z₀ z))) := by
    have i12 : CircleIntegrable (fun z =>
        L z * Ring.inverse (1 - relComp R (K β) z₀ z) -
        L z * Ring.inverse (1 - relComp R (K β₁) z₀ z)) c r := iβ.sub iβ₁
    rw [hsm, circleIntegral.integral_sub i12 idot, circleIntegral.integral_sub iβ iβ₁,
      circleIntegral.integral_smul]
    simp only [leftPertInt, leftPertDot, smul_sub]
    rw [smul_comm tc ((2 * π * Complex.I : ℂ)⁻¹)]
  rw [hident]
  refine (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le hpt).trans ?_
  have e2 : r * (M₁ * 2 ^ 2 * (ε / (8 * r * M₁ * N₁) * |β - β₁| * N₁)) = ε / 2 * |β - β₁| := by
    field_simp; ring
  have e1 : r * (M₁ * 2 ^ 3 * (C₁ * |β - β₁| * N₁) ^ 2) ≤ ε / 2 * |β - β₁| := by
    have := mul_le_mul_of_nonneg_left ht2 (abs_nonneg (β - β₁))
    nlinarith [abs_nonneg (β - β₁)]
  nlinarith [abs_nonneg (β - β₁)]

/-- Continuity of `leftPertDot` at `β₁`. -/
lemma leftPertDot_continuousAt {L R : ℂ → E →L[ℂ] E} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hLc : ContinuousOn L (sphere c r)) (hRc : ContinuousOn R (sphere c r))
    (z₀ : ℂ) {X Xd : ℝ → E →L[ℂ] E} {β₁ : ℝ} (hX : ContinuousAt X β₁)
    (hXd : ContinuousAt Xd β₁) (hsmall : ∀ z ∈ sphere c r, ‖relComp R (X β₁) z₀ z‖ ≤ 1 / 4) :
    ContinuousAt (fun β => leftPertDot L R (X β) (Xd β) z₀ c r) β₁ := by
  have hGc : ContinuousOn (fun z => 1 + (z₀ - z) • R z) (sphere c r) :=
    continuousOn_const.add ((continuousOn_const.sub continuousOn_id).smul hRc)
  obtain ⟨M, hM⟩ := (isCompact_sphere c r).exists_bound_of_continuousOn hLc
  obtain ⟨N, hN⟩ := (isCompact_sphere c r).exists_bound_of_continuousOn hGc
  obtain ⟨M₁, hM1, hMb⟩ : ∃ M₁ : ℝ, 1 ≤ M₁ ∧ ∀ z ∈ sphere c r, ‖L z‖ ≤ M₁ :=
    ⟨max M 1, le_max_right _ _, fun z hz => (hM z hz).trans (le_max_left _ _)⟩
  obtain ⟨N₁, hN1, hNb⟩ : ∃ N₁ : ℝ, 1 ≤ N₁ ∧ ∀ z ∈ sphere c r, ‖1 + (z₀ - z) • R z‖ ≤ N₁ :=
    ⟨max N 1, le_max_right _ _, fun z hz => (hN z hz).trans (le_max_left _ _)⟩
  have hM0 : 0 < M₁ := by linarith
  have hN0 : 0 < N₁ := by linarith
  have hone : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h1 : ContinuousAt (fun β => ‖X β - X β₁‖) β₁ := (hX.sub continuousAt_const).norm
  have h2 : ContinuousAt (fun β => ‖Xd β - Xd β₁‖) β₁ := (hXd.sub continuousAt_const).norm
  have h3 : ContinuousAt (fun β => ‖Xd β‖) β₁ := hXd.norm
  have hFc : ContinuousAt (fun β => r * (M₁ * (2 ^ 3 * (‖X β - X β₁‖ * N₁) * (‖Xd β‖ * N₁) +
      2 ^ 2 * (‖Xd β - Xd β₁‖ * N₁) + 2 ^ 3 * (‖Xd β₁‖ * N₁) * (‖X β - X β₁‖ * N₁)))) β₁ := by
    fun_prop
  have hFt : Tendsto (fun β => r * (M₁ * (2 ^ 3 * (‖X β - X β₁‖ * N₁) * (‖Xd β‖ * N₁) +
      2 ^ 2 * (‖Xd β - Xd β₁‖ * N₁) + 2 ^ 3 * (‖Xd β₁‖ * N₁) * (‖X β - X β₁‖ * N₁))))
      (𝓝 β₁) (𝓝 0) := by
    have := hFc.tendsto
    simp only [sub_self, norm_zero, zero_mul, mul_zero, add_zero] at this
    exact this
  have hev : ∀ᶠ β in 𝓝 β₁, ‖X β - X β₁‖ < 1 / (8 * N₁) := by
    have h := h1.tendsto
    simp only [sub_self, norm_zero] at h
    exact h.eventually (gt_mem_nhds (by positivity))
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun β => norm_nonneg _) ?_ hFt
  filter_upwards [hev] with β hβ
  have hQ1 : ∀ z ∈ sphere c r, ‖X β₁ * (1 + (z₀ - z) • R z)‖ < 1 / 2 := fun z hz =>
    lt_of_le_of_lt (hsmall z hz) (by norm_num)
  have hQ2 : ∀ z ∈ sphere c r, ‖X β * (1 + (z₀ - z) • R z)‖ < 1 / 2 := by
    intro z hz
    have e : X β * (1 + (z₀ - z) • R z) =
        X β₁ * (1 + (z₀ - z) • R z) + (X β - X β₁) * (1 + (z₀ - z) • R z) := by
      rw [← add_mul, add_sub_cancel]
    have hd : ‖(X β - X β₁) * (1 + (z₀ - z) • R z)‖ ≤ 1 / (8 * N₁) * N₁ :=
      (norm_mul_le _ _).trans (mul_le_mul hβ.le (hNb z hz) (norm_nonneg _) (by positivity))
    have hq : 1 / (8 * N₁) * N₁ = 1 / 8 := by field_simp
    rw [e]
    calc ‖X β₁ * (1 + (z₀ - z) • R z) + (X β - X β₁) * (1 + (z₀ - z) • R z)‖
        ≤ ‖X β₁ * (1 + (z₀ - z) • R z)‖ + ‖(X β - X β₁) * (1 + (z₀ - z) • R z)‖ :=
          norm_add_le _ _
      _ ≤ 1 / 4 + 1 / 8 := add_le_add (hsmall z hz) (hd.trans hq.le)
      _ < 1 / 2 := by norm_num
  have hpt : ∀ z ∈ sphere c r,
      ‖L z * Ring.inverse (1 - relComp R (X β) z₀ z) * relComp R (Xd β) z₀ z *
          Ring.inverse (1 - relComp R (X β) z₀ z) -
        L z * Ring.inverse (1 - relComp R (X β₁) z₀ z) * relComp R (Xd β₁) z₀ z *
          Ring.inverse (1 - relComp R (X β₁) z₀ z)‖ ≤
        M₁ * (2 ^ 3 * (‖X β - X β₁‖ * N₁) * (‖Xd β‖ * N₁) + 2 ^ 2 * (‖Xd β - Xd β₁‖ * N₁) +
          2 ^ 3 * (‖Xd β₁‖ * N₁) * (‖X β - X β₁‖ * N₁)) := by
    intro z hz
    have h := pdot_integrand_diff (L z) (X β₁) (X β) (Xd β₁) (Xd β) (1 + (z₀ - z) • R z)
      (hQ1 z hz) (hQ2 z hz)
    refine h.trans ?_
    have hLz := hMb z hz
    have hGz := hNb z hz
    have h12 : ‖(1 : E →L[ℂ] E)‖ + 1 ≤ 2 := by linarith
    gcongr
  have hcont : ∀ Y : E →L[ℂ] E, (∀ z ∈ sphere c r, ‖Y * (1 + (z₀ - z) • R z)‖ < 1 / 2) →
      ∀ Yd : E →L[ℂ] E, ContinuousOn (fun z => L z * Ring.inverse (1 - relComp R Y z₀ z) *
        relComp R Yd z₀ z * Ring.inverse (1 - relComp R Y z₀ z)) (sphere c r) := by
    intro Y hY Yd
    have hu : ∀ z ∈ sphere c r, IsUnit (1 - relComp R Y z₀ z) := fun z hz =>
      isUnit_one_sub_of_norm_lt_one ((hY z hz).trans (by norm_num))
    exact (((hLc.mul (inv_relComp_continuousOn hRc hu)).mul
      (continuousOn_const.mul hGc)).mul (inv_relComp_continuousOn hRc hu))
  have iβ := (hcont (X β) hQ2 (Xd β)).circleIntegrable hr.le
  have iβ₁ := (hcont (X β₁) hQ1 (Xd β₁)).circleIntegrable hr.le
  have hident : leftPertDot L R (X β) (Xd β) z₀ c r - leftPertDot L R (X β₁) (Xd β₁) z₀ c r =
      (2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(c, r),
        (L z * Ring.inverse (1 - relComp R (X β) z₀ z) * relComp R (Xd β) z₀ z *
            Ring.inverse (1 - relComp R (X β) z₀ z) -
          L z * Ring.inverse (1 - relComp R (X β₁) z₀ z) * relComp R (Xd β₁) z₀ z *
            Ring.inverse (1 - relComp R (X β₁) z₀ z)) := by
    simp only [leftPertDot]
    rw [← smul_sub, circleIntegral.integral_sub iβ iβ₁]
  rw [hident]
  exact circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le hpt

/-- **`C¹` regularity of `leftPertInt`**. -/
theorem leftPertInt_C1 {L R : ℂ → E →L[ℂ] E} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hLc : ContinuousOn L (sphere c r)) (hRc : ContinuousOn R (sphere c r))
    (z₀ : ℂ) {K Kd : ℝ → E →L[ℂ] E} {β₀ : ℝ} (hK0 : K β₀ = 0)
    (hK : ∀ᶠ β in 𝓝 β₀, HasDerivAt K (Kd β) β) (hKd : ∀ᶠ β in 𝓝 β₀, ContinuousAt Kd β) :
    ∀ᶠ β in 𝓝 β₀, HasDerivAt (fun β => leftPertInt L R (K β) z₀ c r)
        (leftPertDot L R (K β) (Kd β) z₀ c r) β ∧
      ContinuousAt (fun β => leftPertDot L R (K β) (Kd β) z₀ c r) β := by
  have hGc : ContinuousOn (fun z => 1 + (z₀ - z) • R z) (sphere c r) :=
    continuousOn_const.add ((continuousOn_const.sub continuousOn_id).smul hRc)
  obtain ⟨N, hN⟩ := (isCompact_sphere c r).exists_bound_of_continuousOn hGc
  have hN1 : 0 < max N 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hKc : Tendsto K (𝓝 β₀) (𝓝 0) := by
    have := hK.self_of_nhds.continuousAt.tendsto
    rwa [hK0] at this
  have hev : ∀ᶠ β in 𝓝 β₀, ‖K β‖ < 1 / (4 * max N 1) := by
    have h := hKc.norm
    rw [norm_zero] at h
    exact h.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hK, hKd, hev] with β hβ hβd hβs
  have hsm : ∀ z ∈ sphere c r, ‖relComp R (K β) z₀ z‖ ≤ 1 / 4 := fun z hz => by
    calc ‖relComp R (K β) z₀ z‖ ≤ ‖K β‖ * ‖1 + (z₀ - z) • R z‖ := norm_mul_le _ _
      _ ≤ 1 / (4 * max N 1) * max N 1 :=
          mul_le_mul hβs.le ((hN z hz).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
      _ = 1 / 4 := by field_simp
  exact ⟨leftPertInt_hasDerivAt_at hr hLc hRc z₀ hβ hsm,
    leftPertDot_continuousAt hr hLc hRc z₀ hβ.continuousAt hβd hsm⟩

omit [CompleteSpace E] in
/-- **Rebasing identity for `pertRes`**:
`pertRes R K z₀ z = R z₀ * ((1 + (z₀ - z) • R z) * Ring.inverse (1 - relComp R K z₀ z))`. -/
lemma pertRes_rebase {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}
    (H : IsResolventOn T U R) {z₀ z : ℂ} (hz₀ : z₀ ∈ U) (hz : z ∈ U) (K : E →L[ℂ] E) :
    pertRes R K z₀ z = R z₀ * ((1 + (z₀ - z) • R z) * Ring.inverse (1 - relComp R K z₀ z)) := by
  ext g
  simp only [pertRes]
  exact resolvent_rebase H hz₀ hz _

/-- **Rebasing identity for `rieszP`**:
`rieszP (pertRes R K z₀) c r = R z₀ * leftPertInt (fun z => 1 + (z₀ - z) • R z) R K z₀ c r`. -/
lemma rieszP_pert_rebase {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}
    (H : IsResolventOn T U R) {z₀ c : ℂ} {r : ℝ} (hr : 0 < r) (hz₀ : z₀ ∈ U)
    (hS : sphere c r ⊆ U) (hRc : ContinuousOn R (sphere c r)) {K : E →L[ℂ] E}
    (hQ : ∀ z ∈ sphere c r, IsUnit (1 - relComp R K z₀ z)) :
    rieszP (pertRes R K z₀) c r =
      R z₀ * leftPertInt (fun z => 1 + (z₀ - z) • R z) R K z₀ c r := by
  have hGc : ContinuousOn (fun z => 1 + (z₀ - z) • R z) (sphere c r) :=
    continuousOn_const.add ((continuousOn_const.sub continuousOn_id).smul hRc)
  have hci : CircleIntegrable
      (fun z => (1 + (z₀ - z) • R z) * Ring.inverse (1 - relComp R K z₀ z)) c r :=
    (hGc.mul (inv_relComp_continuousOn hRc hQ)).circleIntegrable hr.le
  let leftMul : (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E) := ContinuousLinearMap.compL ℂ E E E (R z₀)
  have hcomm := clm_circleIntegral leftMul hci
  have hpt : EqOn (fun z => R z₀ * ((1 + (z₀ - z) • R z) * Ring.inverse (1 - relComp R K z₀ z)))
      (fun z => pertRes R K z₀ z) (sphere c r) := fun z hz => (pertRes_rebase H hz₀ (hS hz) K).symm
  unfold rieszP cInt leftPertInt
  simp only [one_smul]
  calc (2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(c, r), pertRes R K z₀ z
      = (2 * π * Complex.I : ℂ)⁻¹ •
          ∮ z in C(c, r), leftMul ((1 + (z₀ - z) • R z) * Ring.inverse (1 - relComp R K z₀ z)) := by
          congr 1; exact (circleIntegral.integral_congr hr.le hpt).symm
    _ = (2 * π * Complex.I : ℂ)⁻¹ •
          leftMul (∮ z in C(c, r), (1 + (z₀ - z) • R z) * Ring.inverse (1 - relComp R K z₀ z)) := by
          rw [hcomm]
    _ = R z₀ * ((2 * π * Complex.I : ℂ)⁻¹ •
          ∮ z in C(c, r), (1 + (z₀ - z) • R z) * Ring.inverse (1 - relComp R K z₀ z)) := by
          rw [← map_smul]; rfl

/-- Derivative of the rebased resolvent factor `(1 + (z₀ - z) R(z)) (1 - relComp R K_β z₀ z)⁻¹`. -/
lemma pertRes_hasDerivAt_at {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}
    (_H : IsResolventOn T U R) {z₀ z : ℂ} (_hz₀ : z₀ ∈ U) (_hz : z ∈ U)
    {K : ℝ → E →L[ℂ] E} {Kd : E →L[ℂ] E} {β₁ : ℝ}
    (hK : HasDerivAt K Kd β₁) (hsmall : ‖relComp R (K β₁) z₀ z‖ < 1) :
    HasDerivAt
      (fun β => (1 + (z₀ - z) • R z) * Ring.inverse (1 - relComp R (K β) z₀ z))
      ((1 + (z₀ - z) • R z) * Ring.inverse (1 - relComp R (K β₁) z₀ z) *
        relComp R Kd z₀ z * Ring.inverse (1 - relComp R (K β₁) z₀ z)) β₁ := by
  have hu : IsUnit (1 - relComp R (K β₁) z₀ z) := isUnit_one_sub_of_norm_lt_one hsmall
  obtain ⟨u, hu_eq⟩ := hu
  have hA : HasDerivAt (fun β => 1 - relComp R (K β) z₀ z) (-relComp R Kd z₀ z) β₁ := by
    unfold relComp
    exact (hK.mul_const (1 + (z₀ - z) • R z)).const_sub 1
  have hinv := ring_inverse_hasDerivAt u hA hu_eq.symm
  have hinv' : HasDerivAt (fun β => Ring.inverse (1 - relComp R (K β) z₀ z))
      (Ring.inverse (1 - relComp R (K β₁) z₀ z) * relComp R Kd z₀ z *
        Ring.inverse (1 - relComp R (K β₁) z₀ z)) β₁ := by
    refine hinv.congr_deriv ?_
    have hui : ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) = Ring.inverse (1 - relComp R (K β₁) z₀ z) := by
      rw [← hu_eq, Ring.inverse_unit]
    rw [hui, mul_neg, neg_mul, neg_neg]
  have hmul := hinv'.const_mul (1 + (z₀ - z) • R z)
  refine hmul.congr_deriv ?_
  simp only [mul_assoc]

omit [CompleteSpace E] in
/-- Exact resolvent derivative identity `Ṙ(z) = R(z) 𝓛̇ R(z)` for the rebased resolvent. -/
lemma pertRes_deriv_eq_RLdR {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}
    (H : IsResolventOn T U R) {z₀ z : ℂ} (hz₀ : z₀ ∈ U) (hz : z ∈ U)
    {Ld : D →ₗ[ℂ] E} {Kd X : E →L[ℂ] E}
    (hKd : ∀ g, Kd g = Ld ⟨R z₀ g, H.mem z₀ hz₀ g⟩)
    (_hX : IsUnit (1 - relComp R X z₀ z)) (g : E) :
    (pertRes R X z₀ z * relComp R Kd z₀ z * Ring.inverse (1 - relComp R X z₀ z)) g =
      pertRes R X z₀ z (Ld ⟨pertRes R X z₀ z g,
        by
          rw [pertRes_rebase H hz₀ hz X]
          change R z₀ _ ∈ D
          exact H.mem z₀ hz₀ _⟩) := by
  change pertRes R X z₀ z ((relComp R Kd z₀ z) (Ring.inverse (1 - relComp R X z₀ z) g)) = _
  congr 1
  exact relComp_apply H hz₀ hKd hz (Ring.inverse (1 - relComp R X z₀ z) g)

/-- Local constancy of the rank of a perturbed Riesz projection for ANY base rank `k`. -/
lemma rieszP_pert_eventually_finrank {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ}
    {R : ℂ → E →L[ℂ] E} (H : IsResolventOn T U R) (hU : IsOpen U)
    (hRd : DifferentiableOn ℂ R U) (hcpt : ∀ z, IsCompactOperator (R z))
    {c : ℂ} {r : ℝ} (hr : 0 < r) (hS : sphere c r ⊆ U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) {Tβ : ℝ → D →ₗ[ℂ] E} {K : ℝ → E →L[ℂ] E} {β₀ : ℝ}
    (hK : ∀ β g, K β g = Tβ β ⟨R z₀ g, H.mem z₀ hz₀ g⟩ - T ⟨R z₀ g, H.mem z₀ hz₀ g⟩)
    (hKc : ContinuousAt K β₀) (hK0 : K β₀ = 0) :
    ∀ᶠ β in 𝓝 β₀,
      (∀ z ∈ sphere c r, ‖relComp R (K β) z₀ z‖ < 1 / 2) ∧
      sphere c r ⊆ {z | z ∈ U ∧ IsUnit (1 - relComp R (K β) z₀ z)} ∧
      Module.finrank ℂ (LinearMap.range (rieszP (pertRes R (K β) z₀) c r : E →ₗ[ℂ] E)) =
        Module.finrank ℂ (LinearMap.range (rieszP R c r : E →ₗ[ℂ] E)) := by
  have hRc : ContinuousOn R (sphere c r) := hRd.continuousOn.mono hS
  have hGc : ContinuousOn (fun z => 1 + (z₀ - z) • R z) (sphere c r) :=
    continuousOn_const.add ((continuousOn_const.sub continuousOn_id).smul hRc)
  obtain ⟨M, hM⟩ := (isCompact_sphere c r).exists_bound_of_continuousOn hRc
  obtain ⟨N, hN⟩ := (isCompact_sphere c r).exists_bound_of_continuousOn hGc
  set M₁ := max M 1
  set N₁ := max N 1
  have hM1 : 0 < M₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hN1 : 0 < N₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hKt : Tendsto K (𝓝 β₀) (𝓝 0) := by simpa [hK0] using hKc.tendsto
  have hbound : ∀ᶠ β in 𝓝 β₀, ‖K β‖ < min (1 / (2 * N₁)) (1 / (8 * r * M₁ * N₁)) := by
    have h := hKt.norm; rw [norm_zero] at h
    exact h.eventually (gt_mem_nhds (by positivity))
  obtain ⟨hid0, hfin0, -, -, -, -, -⟩ := riesz_package H hU hRd hcpt hr hS
  filter_upwards [hbound] with β hβ
  have hβ1 : ‖K β‖ < 1 / (2 * N₁) := lt_of_lt_of_le hβ (min_le_left _ _)
  have hβ2 : ‖K β‖ < 1 / (8 * r * M₁ * N₁) := lt_of_lt_of_le hβ (min_le_right _ _)
  have hsm : ∀ z ∈ sphere c r, ‖relComp R (K β) z₀ z‖ < 1 / 2 := fun z hz => by
    calc ‖relComp R (K β) z₀ z‖ ≤ ‖K β‖ * ‖1 + (z₀ - z) • R z‖ := norm_mul_le _ _
      _ ≤ ‖K β‖ * N₁ := mul_le_mul_of_nonneg_left ((hN z hz).trans (le_max_left _ _)) (norm_nonneg _)
      _ < 1 / (2 * N₁) * N₁ := mul_lt_mul_of_pos_right hβ1 hN1
      _ = 1 / 2 := by field_simp
  have hsub : sphere c r ⊆ {z | z ∈ U ∧ IsUnit (1 - relComp R (K β) z₀ z)} := fun z hz =>
    ⟨hS hz, isUnit_one_sub_of_norm_lt_one ((hsm z hz).trans (by norm_num))⟩
  have hres := pert_isResolventOn H hz₀ (hK β)
  obtain ⟨hVo, hVd, hVc⟩ := pert_open_diff hU hRd hcpt z₀ (K β)
  obtain ⟨hidβ, -, -, -, -, -, -⟩ := riesz_package hres hVo hVd hVc hr hsub
  have hdiff : ‖rieszP (pertRes R (K β) z₀) c r - rieszP R c r‖ < 1 := by
    have hpt : ∀ z ∈ sphere c r, ‖pertRes R (K β) z₀ z - R z‖ ≤ M₁ * (2 * (‖K β‖ * N₁)) := by
      intro z hz
      have hq := hsm z hz
      obtain ⟨hu, hY⟩ := neumann_bound hq
      have hdiffY : Ring.inverse (1 - relComp R (K β) z₀ z) - 1 =
          Ring.inverse (1 - relComp R (K β) z₀ z) * relComp R (K β) z₀ z := by
        have h1 : Ring.inverse (1 - relComp R (K β) z₀ z) * (1 - relComp R (K β) z₀ z) = 1 :=
          Ring.inverse_mul_cancel _ hu
        rw [mul_sub, mul_one] at h1
        set Y := Ring.inverse (1 - relComp R (K β) z₀ z)
        set Q := relComp R (K β) z₀ z
        calc Y - 1 = Y - (Y - Y * Q) := congrArg (Y - ·) h1.symm
          _ = Y * Q := by abel
      have e : pertRes R (K β) z₀ z - R z =
          R z * (Ring.inverse (1 - relComp R (K β) z₀ z) * relComp R (K β) z₀ z) := by
        unfold pertRes; rw [← hdiffY, mul_sub, mul_one]
      rw [e]
      have h1 : ‖(1 : E →L[ℂ] E)‖ + 1 ≤ 2 := by
        have hid1 : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
        linarith only [hid1]
      have hRK : ‖relComp R (K β) z₀ z‖ ≤ ‖K β‖ * N₁ :=
        (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left ((hN z hz).trans (le_max_left _ _)) (norm_nonneg _))
      calc ‖R z * (Ring.inverse (1 - relComp R (K β) z₀ z) * relComp R (K β) z₀ z)‖
          ≤ ‖R z‖ * (‖Ring.inverse (1 - relComp R (K β) z₀ z)‖ * ‖relComp R (K β) z₀ z‖) :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ M₁ * (2 * (‖K β‖ * N₁)) := by
            have hMz : ‖R z‖ ≤ M₁ := (hM z hz).trans (le_max_left _ _)
            have hY2 : ‖Ring.inverse (1 - relComp R (K β) z₀ z)‖ ≤ 2 := hY.trans h1
            gcongr
    have iβ := (pertRes_continuousOn hRc fun z hz => (hsub hz).2).circleIntegrable hr.le
    have i0 := hRc.circleIntegrable hr.le
    have hid : rieszP (pertRes R (K β) z₀) c r - rieszP R c r =
        (2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(c, r), (pertRes R (K β) z₀ z - R z) := by
      simp only [rieszP, cInt, one_smul, ← smul_sub, circleIntegral.integral_sub iβ i0]
    rw [hid]
    refine (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le hpt).trans_lt ?_
    calc r * (M₁ * (2 * (‖K β‖ * N₁)))
        = ‖K β‖ * (2 * r * M₁ * N₁) := by ring
      _ < 1 / (8 * r * M₁ * N₁) * (2 * r * M₁ * N₁) :=
          mul_lt_mul_of_pos_right hβ2 (by positivity)
      _ = 1 / 4 := by field_simp; ring
      _ < 1 := by norm_num
  exact ⟨hsm, hsub, finrank_range_eq_of_idem hidβ hid0 hdiff⟩

/-- **`C¹` eigenvalue branch on a neighborhood of `β₀`** for any rank-one circle `C(c, r)`. -/
lemma rank_one_eigen_C1 {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}
    (H : IsResolventOn T U R) (hU : IsOpen U) (hRd : DifferentiableOn ℂ R U)
    (hcpt : ∀ z, IsCompactOperator (R z)) {c : ℂ} {r : ℝ} (hr : 0 < r) (hS : sphere c r ⊆ U)
    (hrank : Module.finrank ℂ (LinearMap.range (rieszP R c r : E →ₗ[ℂ] E)) = 1)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) {Tβ : ℝ → D →ₗ[ℂ] E} {K Kd : ℝ → E →L[ℂ] E} {β₀ : ℝ}
    (hK : ∀ β g, K β g = Tβ β ⟨R z₀ g, H.mem z₀ hz₀ g⟩ - T ⟨R z₀ g, H.mem z₀ hz₀ g⟩)
    (hK0 : K β₀ = 0) (hKd : ∀ᶠ β in 𝓝 β₀, HasDerivAt K (Kd β) β)
    (hKdc : ∀ᶠ β in 𝓝 β₀, ContinuousAt Kd β) :
    ∃ δ > 0, ∃ μ : ℝ → ℂ, ContDiffOn ℝ 1 μ (ball β₀ δ) ∧
      ∀ β ∈ ball β₀ δ,
        sphere c r ⊆ {z | z ∈ U ∧ IsUnit (1 - relComp R (K β) z₀ z)} ∧
        Module.finrank ℂ (LinearMap.range (rieszP (pertRes R (K β) z₀) c r : E →ₗ[ℂ] E)) = 1 ∧
        dist (μ β) c < r ∧
        (∃ u : D, (u : E) ≠ 0 ∧ Tβ β u = μ β • (u : E)) ∧
        (∀ (u : D) (z : ℂ), (u : E) ≠ 0 → Tβ β u = z • (u : E) → dist z c < r → z = μ β) := by
  have hRc : ContinuousOn R (sphere c r) := hRd.continuousOn.mono hS
  have hP_c1 := rieszP_pert_C1 hr hRc z₀ hK0 hKd hKdc
  have hfr := rieszP_pert_eventually_finrank H hU hRd hcpt hr hS hz₀ hK
    hKd.self_of_nhds.continuousAt hK0
  have hP0 : rieszP R c r ≠ 0 := by
    intro h0
    rw [h0, ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero, finrank_bot] at hrank
    exact zero_ne_one hrank
  obtain ⟨φ₀, hφ₀⟩ : ∃ φ₀, rieszP R c r φ₀ ≠ 0 := by
    by_contra h; push Not at h; exact hP0 (ContinuousLinearMap.ext h)
  obtain ⟨ψ₀, -, hψ₀⟩ := exists_dual_vector ℂ (rieszP R c r φ₀) (norm_ne_zero_iff.mpr hφ₀)
  have hψ₀_ne : ψ₀ (rieszP R c r φ₀) ≠ 0 := by
    rw [hψ₀]; exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hφ₀)
  set z₁ : ℂ := c + r
  have hz₁s : z₁ ∈ sphere c r := by
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr]
  have hz₁U : z₁ ∈ U := hS hz₁s
  obtain ⟨lam₀, -, -, hlam₀_eq⟩ := rank_one_eigenvalue H hU hRd hcpt hr hS hrank
  have hbase_den : ψ₀ (R z₁ (rieszP R c r φ₀)) ≠ 0 := by
    intro h0
    have h1 := congrArg ψ₀ (hlam₀_eq φ₀ z₁ hz₁U)
    rw [map_smul, smul_eq_mul, h0, mul_zero] at h1
    exact hψ₀_ne h1.symm
  have hR_c1_at : ∀ᶠ β in 𝓝 β₀,
      HasDerivAt (fun t => pertRes R (K t) z₀ z₁)
        (R z₀ * ((1 + (z₀ - z₁) • R z₁) * Ring.inverse (1 - relComp R (K β) z₀ z₁) *
          relComp R (Kd β) z₀ z₁ * Ring.inverse (1 - relComp R (K β) z₀ z₁))) β ∧
      ContinuousAt (fun t => R z₀ * ((1 + (z₀ - z₁) • R z₁) *
          Ring.inverse (1 - relComp R (K t) z₀ z₁) * relComp R (Kd t) z₀ z₁ *
          Ring.inverse (1 - relComp R (K t) z₀ z₁))) β := by
    filter_upwards [hKd, hKdc, hfr] with β hβd hβdc ⟨hsm, _, _⟩
    have hsm1 : ‖relComp R (K β) z₀ z₁‖ < 1 := (hsm z₁ hz₁s).trans (by norm_num)
    have hdQ := pertRes_hasDerivAt_at H hz₀ hz₁U hβd hsm1
    have hdR : HasDerivAt (fun t => pertRes R (K t) z₀ z₁)
        (R z₀ * ((1 + (z₀ - z₁) • R z₁) * Ring.inverse (1 - relComp R (K β) z₀ z₁) *
          relComp R (Kd β) z₀ z₁ * Ring.inverse (1 - relComp R (K β) z₀ z₁))) β := by
      have heq : (fun t => pertRes R (K t) z₀ z₁) =
          fun t => R z₀ * ((1 + (z₀ - z₁) • R z₁) * Ring.inverse (1 - relComp R (K t) z₀ z₁)) := by
        funext t; exact pertRes_rebase H hz₀ hz₁U (K t)
      rw [heq]; exact hdQ.const_mul (R z₀)
    have hinv_c : ContinuousAt (fun t => Ring.inverse (1 - relComp R (K t) z₀ z₁)) β := by
      obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one hsm1
      have hc1 : ContinuousAt (fun t => 1 - relComp R (K t) z₀ z₁) β :=
        continuousAt_const.sub (hβd.continuousAt.mul continuousAt_const)
      have hc2 : ContinuousAt Ring.inverse (1 - relComp R (K β) z₀ z₁) := by
        rw [← hu]; exact NormedRing.inverse_continuousAt u
      exact ContinuousAt.comp (g := Ring.inverse) (f := fun t => 1 - relComp R (K t) z₀ z₁) hc2 hc1
    have hc_dot : ContinuousAt (fun t => R z₀ * ((1 + (z₀ - z₁) • R z₁) *
        Ring.inverse (1 - relComp R (K t) z₀ z₁) * relComp R (Kd t) z₀ z₁ *
        Ring.inverse (1 - relComp R (K t) z₀ z₁))) β :=
      continuousAt_const.mul ((((continuousAt_const.mul hinv_c).mul
        (hβdc.mul continuousAt_const)).mul hinv_c))
    exact ⟨hdR, hc_dot⟩
  have hden_ne : ∀ᶠ β in 𝓝 β₀,
      ψ₀ (pertRes R (K β) z₀ z₁ (rieszP (pertRes R (K β) z₀) c r φ₀)) ≠ 0 := by
    have hR0 : pertRes R (K β₀) z₀ z₁ = R z₁ := by simp [pertRes, relComp, hK0]
    have hP0' : rieszP (pertRes R (K β₀) z₀) c r = rieszP R c r := by
      have : pertRes R (K β₀) z₀ = R := by funext z; simp [pertRes, relComp, hK0]
      rw [this]
    have hcR : ContinuousAt (fun β => pertRes R (K β) z₀ z₁) β₀ :=
      hR_c1_at.self_of_nhds.1.continuousAt
    have hcP : ContinuousAt (fun β => rieszP (pertRes R (K β) z₀) c r) β₀ :=
      hP_c1.self_of_nhds.1.continuousAt
    have hc : ContinuousAt (fun β => ψ₀ ((pertRes R (K β) z₀ z₁ *
        rieszP (pertRes R (K β) z₀) c r) φ₀)) β₀ :=
      ψ₀.continuous.continuousAt.comp
        (((ContinuousLinearMap.apply ℂ E φ₀).continuous.continuousAt).comp (hcR.mul hcP))
    refine hc.eventually_ne ?_
    change ψ₀ (pertRes R (K β₀) z₀ z₁ (rieszP (pertRes R (K β₀) z₀) c r φ₀)) ≠ 0
    rw [hR0, hP0']; exact hbase_den
  have hall := hP_c1.and (hfr.and (hR_c1_at.and hden_ne))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hall
  let μ : ℝ → ℂ := fun β =>
    z₁ - ψ₀ (rieszP (pertRes R (K β) z₀) c r φ₀) /
      ψ₀ (pertRes R (K β) z₀ z₁ (rieszP (pertRes R (K β) z₀) c r φ₀))
  have hcd_P : ContDiffOn ℝ 1 (fun β => rieszP (pertRes R (K β) z₀) c r) (ball β₀ δ) :=
    contDiffOn_one_of_hasDerivAt isOpen_ball
      (fun β hβ => (hball hβ).1.1) (fun β hβ => (hball hβ).1.2.continuousWithinAt)
  have hcd_R : ContDiffOn ℝ 1 (fun β => pertRes R (K β) z₀ z₁) (ball β₀ δ) :=
    contDiffOn_one_of_hasDerivAt isOpen_ball
      (fun β hβ => (hball hβ).2.2.1.1) (fun β hβ => (hball hβ).2.2.1.2.continuousWithinAt)
  have hcd_num : ContDiffOn ℝ 1 (fun β => ψ₀ (rieszP (pertRes R (K β) z₀) c r φ₀)) (ball β₀ δ) := by
    let ev : (E →L[ℂ] E) →L[ℝ] ℂ :=
      (ψ₀.comp (ContinuousLinearMap.apply ℂ E φ₀)).restrictScalars ℝ
    exact ev.contDiff.comp_contDiffOn hcd_P
  have hcd_den : ContDiffOn ℝ 1
      (fun β => ψ₀ (pertRes R (K β) z₀ z₁ (rieszP (pertRes R (K β) z₀) c r φ₀))) (ball β₀ δ) := by
    let ev : (E →L[ℂ] E) →L[ℝ] ℂ :=
      (ψ₀.comp (ContinuousLinearMap.apply ℂ E φ₀)).restrictScalars ℝ
    exact ev.contDiff.comp_contDiffOn (hcd_R.mul hcd_P)
  have hcd_μ : ContDiffOn ℝ 1 μ (ball β₀ δ) := by
    have hinv : ContDiffOn ℝ 1 (fun β => (ψ₀ (pertRes R (K β) z₀ z₁
        (rieszP (pertRes R (K β) z₀) c r φ₀)))⁻¹) (ball β₀ δ) :=
      hcd_den.inv fun β hβ => (hball hβ).2.2.2
    have hq : ContDiffOn ℝ 1 (fun β => ψ₀ (rieszP (pertRes R (K β) z₀) c r φ₀) /
        ψ₀ (pertRes R (K β) z₀ z₁ (rieszP (pertRes R (K β) z₀) c r φ₀))) (ball β₀ δ) :=
      (hcd_num.mul hinv).congr fun β _ => div_eq_mul_inv _ _
    exact contDiffOn_const.sub hq
  refine ⟨δ, hδ, μ, hcd_μ, fun β hβ => ?_⟩
  obtain ⟨-, ⟨-, hsub, hfrβ⟩, -, hdenβ⟩ := hball hβ
  rw [hrank] at hfrβ
  have hres := pert_isResolventOn H hz₀ (hK β)
  obtain ⟨hVo, hVd, hVc⟩ := pert_open_diff hU hRd hcpt z₀ (K β)
  obtain ⟨l, hl_dist, hl_ex, hl_only⟩ := rank_one_eigen hres hVo hVd hVc hr hsub hfrβ
  obtain ⟨-, hl_res⟩ := rieszP_eigen_range hres hVo hVd hVc hr hsub hfrβ hl_only φ₀ (hsub hz₁s)
  have hμ_eq : μ β = l := by
    have h1 := congrArg ψ₀ hl_res
    rw [map_smul, smul_eq_mul] at h1
    change z₁ - ψ₀ (rieszP (pertRes R (K β) z₀) c r φ₀) /
        ψ₀ (pertRes R (K β) z₀ z₁ (rieszP (pertRes R (K β) z₀) c r φ₀)) = l
    rw [← h1, mul_div_cancel_right₀ _ hdenβ]
    ring
  rw [hμ_eq]
  exact ⟨hsub, hfrβ, hl_dist, hl_ex, hl_only⟩

end PertDomC1

/-! ### Section 4: Classical polynomial-growth embedding of actual central eigenvectors into `𝒟₀` -/

section ClassicalEmbedding

/-- Two functions continuous on `[0, ∞)` agreeing a.e. w.r.t. `ouMeasure b` agree everywhere on `[0, ∞)`. -/
lemma eqOn_Ici_of_ae_ouMeasure {b : ℝ} {f g : ℝ → ℂ}
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (hae : f =ᵐ[ouMeasure b] g) : ∀ x ≥ 0, f x = g x := by
  have hae_vol : f =ᵐ[volume.restrict (Ioi (0 : ℝ))] g := (ouMeasure_ac b).ae_le hae
  have hIoi : EqOn f g (Ioi (0 : ℝ)) :=
    Measure.eqOn_open_of_ae_eq hae_vol isOpen_Ioi (hf.mono Ioi_subset_Ici_self)
      (hg.mono Ioi_subset_Ici_self)
  intro x hx
  rcases lt_or_eq_of_le hx with hpos | rfl
  · exact hIoi hpos
  · have hf0 : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) :=
      (hf 0 self_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hg0 : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (g 0)) :=
      (hg 0 self_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hev : f =ᶠ[𝓝[>] (0 : ℝ)] g := eventually_nhdsWithin_of_forall fun y hy => hIoi hy
    exact tendsto_nhds_unique hf0 (hg0.congr' hev.symm)

/-- If `h : ClassicalNeumann φ φ₁ φ₂` and `hb : 0 < b`, then `ouRep hb (h.toH hb) x = φ x` on `[0, ∞)`
and `ouRepD hb (h.toH hb) x = φ₁ x` on `(0, ∞)`. -/
lemma classicalNeumann_ouRep_eq {b : ℝ} (hb : 0 < b) {φ φ₁ φ₂ : ℝ → ℝ}
    (h : ClassicalNeumann φ φ₁ φ₂) :
    (∀ x ≥ 0, ouRep hb (h.toH hb) x = (φ x : ℂ)) ∧
      (∀ x > 0, ouRepD hb (h.toH hb) x = (φ₁ x : ℂ)) := by
  let u : ouDomain hb := ⟨h.toH hb, h.mem_ouDomain hb⟩
  have hform := mem_formDomain_of_ouDomain hb u
  have hc1 : ContinuousOn (ouRep hb u.1) (Ici 0) := (ouRep_spec hb hform).1
  have hc2 : ContinuousOn (fun x => (φ x : ℂ)) (Ici 0) :=
    Complex.continuous_ofReal.comp_continuousOn h.cont0
  have hae : ouRep hb u.1 =ᵐ[ouMeasure b] fun x => (φ x : ℂ) :=
    (ouRep_spec hb hform).2.1.symm.trans (memLp_complex (h.memLp0 hb)).coeFn_toLp
  have hpt : ∀ x ≥ 0, ouRep hb u.1 x = (φ x : ℂ) := eqOn_Ici_of_ae_ouMeasure hc1 hc2 hae
  refine ⟨hpt, fun x hx => ?_⟩
  have hd1 : HasDerivAt (ouRep hb u.1) (ouRepD hb u.1 x) x := (ouRep_domain hb u).2.2.1 x hx
  have hd2 : HasDerivAt (fun t => (φ t : ℂ)) (φ₁ x : ℂ) x := (h.deriv1 x hx).ofReal_comp
  have hev : ouRep hb u.1 =ᶠ[𝓝 x] fun t => (φ t : ℂ) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht; exact hpt t ht.le
  exact (hd1.congr_of_eventuallyEq hev.symm).unique hd2

set_option maxHeartbeats 1000000 in
/-- **Polynomial-growth embedding of an actual real central eigenvector at parameter `β` into the
fixed base domain `𝒟₀ = (ouDomain ha₀)²`**: if `φ` is a real eigenvector of `coupledOp ha_β` with
eigenvalue `lam ∈ ℝ` and polynomial growth of `ouRep` and `ouRepD` on `[0, ∞)` (plus bounded
continuous `E, F` matching `refE, refR`), then `φ` embeds into `(ouDomain ha₀)²` as a nonzero
eigenvector of `driftFamily ha₀ ... β` with the SAME eigenvalue `lam` and the SAME classical
representatives on `[0, ∞)`. -/
theorem classical_eigen_mem_fixedDomain {K K' : ℝ → ℝ → ℝ} {a₀ a ν β₀ β lam : ℝ}
    (ha₀ : 0 < a₀) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    {Pr₀ Pr : CoupledProfile}
    (hE0_val : ∀ x (hx : 0 < x), Pr₀.E x = ProfileC1.refEBcf K K' ν β₀ ⟨x, hx.le⟩)
    (hF0_val : ∀ x (hx : 0 < x), ν⁻¹ * Pr₀.F x = ProfileC1.refRBcf K K' ν β₀ ⟨x, hx.le⟩)
    (hμ0_val : Pr₀.μ = ProfileC1.refMu K K' ν β₀)
    (hE_val : ∀ x (hx : 0 < x), Pr.E x = ProfileC1.refEBcf K K' ν β ⟨x, hx.le⟩)
    (hF_val : ∀ x (hx : 0 < x), ν⁻¹ * Pr.F x = ProfileC1.refRBcf K K' ν β ⟨x, hx.le⟩)
    (hμ_val : Pr.μ = ProfileC1.refMu K K' ν β)
    (ha_val : ProfileC1.refA K K' ν β = a)
    (hEc : Continuous Pr.E) (hFc : Continuous Pr.F)
    (φ : (ouDomain ha).prod (ouDomain ha))
    (hφ_ne : (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ≠ 0)
    (hφ_star : star (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = φ)
    (hφ_eig : coupledOp ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
      (Pr.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) φ =
      (lam : ℂ) • (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    {C_g : ℝ} {k_g : ℕ}
    (hpoly : ∀ x ≥ 0,
      ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤ C_g * (1 + x) ^ k_g ∧
      ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤ C_g * (1 + x) ^ k_g ∧
      ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤ C_g * (1 + x) ^ k_g ∧
      ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤ C_g * (1 + x) ^ k_g) :
    ∃ W : (ouDomain ha₀).prod (ouDomain ha₀),
      (W : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) ≠ 0 ∧
      driftFamily ha₀ hν1 hν2 Pr₀.Vm Pr₀.Bm (Pr₀.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
        (Pr₀.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) (ProfileC1.refA K K' ν)
        (physMultPert K K' ν β₀ ha₀) β W =
        (lam : ℂ) • (W : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) ∧
      (∀ x ≥ 0, ouRep ha₀ (W : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)).1 x =
        ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x) ∧
      (∀ x ≥ 0, ouRep ha₀ (W : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)).2 x =
        ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x) := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  set φ₁ : ouDomain ha := ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1,
    (Submodule.mem_prod.mp φ.2).1⟩
  set φ₂ : ouDomain ha := ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2,
    (Submodule.mem_prod.mp φ.2).2⟩
  have hstar1 : star (φ₁ : Lp ℂ 2 (ouMeasure a)) = φ₁ := congrArg Prod.fst hφ_star
  have hstar2 : star (φ₂ : Lp ℂ 2 (ouMeasure a)) = φ₂ := congrArg Prod.snd hφ_star
  set u : ℝ → ℝ := fun x => (ouRep ha (φ₁ : Lp ℂ 2 (ouMeasure a)) x).re
  set u' : ℝ → ℝ := fun x => (ouRepD ha φ₁ x).re
  set v : ℝ → ℝ := fun x => (ouRep ha (φ₂ : Lp ℂ 2 (ouMeasure a)) x).re
  set v' : ℝ → ℝ := fun x => (ouRepD ha φ₂ x).re
  set u'' : ℝ → ℝ := fun x => ν⁻¹ * (a * x * u' x + (lam * u x - Pr.Bm.f x * v x) - Pr.Vm.f x * u x)
  set v'' : ℝ → ℝ := fun x => a * x * v' x + (lam * v x - (Pr.Cm hν0).f x * u x - (Pr.Rm hν0).f x * v x)
  have hu_real : ∀ x ≥ 0, ouRep ha (φ₁ : Lp ℂ 2 (ouMeasure a)) x = (u x : ℂ) :=
    fun x hx => ouRep_eq_re_of_star ha φ₁ hstar1 hx
  have hv_real : ∀ x ≥ 0, ouRep ha (φ₂ : Lp ℂ 2 (ouMeasure a)) x = (v x : ℂ) :=
    fun x hx => ouRep_eq_re_of_star ha φ₂ hstar2 hx
  have hVc : Continuous Pr.Vm.f := continuous_const.sub hEc
  have hBc : Continuous Pr.Bm.f := hFc.neg
  have hCc : Continuous (Pr.Cm hν0).f := continuous_const.mul hEc
  have hRc : Continuous (Pr.Rm hν0).f := continuous_const.mul hFc
  have hre_deriv : ∀ {f : ℝ → ℂ} {d : ℂ} {x : ℝ}, HasDerivAt f d x →
      HasDerivAt (fun t => (f t).re) d.re x := fun hd =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ hd
  have hu_d1 : ∀ x > 0, HasDerivAt u (u' x) x := fun x hx =>
    hre_deriv ((ouRep_domain ha φ₁).2.2.1 x hx)
  have hv_d1 : ∀ x > 0, HasDerivAt v (v' x) x := fun x hx =>
    hre_deriv ((ouRep_domain ha φ₂).2.2.1 x hx)
  have hu_d2 : ∀ x > 0, HasDerivAt u' (u'' x) x := fun x hx => by
    have hd := hre_deriv (coupled_fuel_classical ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
      hVc hBc φ hφ_eig hx)
    refine hd.congr_deriv ?_
    change ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * ouRepD ha φ₁ x +
      ((lam : ℂ) * ouRep ha (φ₁ : Lp ℂ 2 (ouMeasure a)) x -
        (Pr.Bm.f x : ℂ) * ouRep ha (φ₂ : Lp ℂ 2 (ouMeasure a)) x) -
      (Pr.Vm.f x : ℂ) * ouRep ha (φ₁ : Lp ℂ 2 (ouMeasure a)) x)).re = u'' x
    rw [hu_real x hx.le, hv_real x hx.le]
    simp [u'', u', u, v, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  have hv_d2 : ∀ x > 0, HasDerivAt v' (v'' x) x := fun x hx => by
    have hd := hre_deriv (coupled_thermal_classical ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
      hCc hRc φ hφ_eig hx)
    refine hd.congr_deriv ?_
    change ((((a * x : ℝ) : ℂ) * ouRepD ha φ₂ x +
      ((lam : ℂ) * ouRep ha (φ₂ : Lp ℂ 2 (ouMeasure a)) x -
        ((Pr.Cm hν0).f x : ℂ) * ouRep ha (φ₁ : Lp ℂ 2 (ouMeasure a)) x -
        ((Pr.Rm hν0).f x : ℂ) * ouRep ha (φ₂ : Lp ℂ 2 (ouMeasure a)) x))).re = v'' x
    rw [hu_real x hx.le, hv_real x hx.le]
    simp [v'', v', u, v, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  have hu_c0 : ContinuousOn u (Ici 0) :=
    Complex.continuous_re.comp_continuousOn (ouRep_spec ha (mem_formDomain_of_ouDomain ha φ₁)).1
  have hv_c0 : ContinuousOn v (Ici 0) :=
    Complex.continuous_re.comp_continuousOn (ouRep_spec ha (mem_formDomain_of_ouDomain ha φ₂)).1
  have hu_c1 : ContinuousOn u' (Ici 0) :=
    Complex.continuous_re.comp_continuousOn (ouRep_domain ha φ₁).1
  have hv_c1 : ContinuousOn v' (Ici 0) :=
    Complex.continuous_re.comp_continuousOn (ouRep_domain ha φ₂).1
  have hu_c2 : ContinuousOn u'' (Ici 0) :=
    continuousOn_const.mul ((((continuousOn_const.mul continuousOn_id).mul hu_c1).add
      ((continuousOn_const.mul hu_c0).sub (hBc.continuousOn.mul hv_c0))).sub
      (hVc.continuousOn.mul hu_c0))
  have hv_c2 : ContinuousOn v'' (Ici 0) :=
    ((continuousOn_const.mul continuousOn_id).mul hv_c1).add
      (((continuousOn_const.mul hv_c0).sub (hCc.continuousOn.mul hu_c0)).sub
        (hRc.continuousOn.mul hv_c0))
  have hCg0 : 0 ≤ C_g := by
    have h0 := (hpoly 0 le_rfl).1
    simp only [add_zero, one_pow, mul_one] at h0
    exact (norm_nonneg _).trans h0
  set K_bnd : ℝ := (1 + ν⁻¹) * (1 + a + |lam| + Pr.Vm.K + Pr.Bm.K + (Pr.Cm hν0).K + (Pr.Rm hν0).K) *
    (C_g + 1)
  have hpoly_all : ∀ x > 0,
      (|u x| ≤ K_bnd * (1 + x) ^ (k_g + 1) ∧ |u' x| ≤ K_bnd * (1 + x) ^ (k_g + 1) ∧
        |u'' x| ≤ K_bnd * (1 + x) ^ (k_g + 1)) ∧
      (|v x| ≤ K_bnd * (1 + x) ^ (k_g + 1) ∧ |v' x| ≤ K_bnd * (1 + x) ^ (k_g + 1) ∧
        |v'' x| ≤ K_bnd * (1 + x) ^ (k_g + 1)) := fun x hx => by
    obtain ⟨p1, p2, p3, p4⟩ := hpoly x hx.le
    have h1x : 1 ≤ 1 + x := by linarith
    have hpow : (1 + x) ^ k_g ≤ (1 + x) ^ (k_g + 1) := pow_le_pow_right₀ h1x (Nat.le_succ k_g)
    have hx_le : x ≤ 1 + x := by linarith
    have hu_b : |u x| ≤ C_g * (1 + x) ^ k_g := (Complex.abs_re_le_norm _).trans p1
    have hu'_b : |u' x| ≤ C_g * (1 + x) ^ k_g := (Complex.abs_re_le_norm _).trans p2
    have hv_b : |v x| ≤ C_g * (1 + x) ^ k_g := (Complex.abs_re_le_norm _).trans p3
    have hv'_b : |v' x| ≤ C_g * (1 + x) ^ k_g := (Complex.abs_re_le_norm _).trans p4
    have hK_ge : C_g ≤ K_bnd := by
      have hM1 : 1 ≤ (1 + ν⁻¹) := by have : 0 < ν⁻¹ := inv_pos.mpr hν0; linarith
      have hM2 : 1 ≤ 1 + a + |lam| + Pr.Vm.K + Pr.Bm.K + (Pr.Cm hν0).K + (Pr.Rm hν0).K := by
        have := Pr.Vm.K0; have := Pr.Bm.K0; have := (Pr.Cm hν0).K0; have := (Pr.Rm hν0).K0
        linarith [abs_nonneg lam]
      have hM : 1 ≤ (1 + ν⁻¹) * (1 + a + |lam| + Pr.Vm.K + Pr.Bm.K + (Pr.Cm hν0).K + (Pr.Rm hν0).K) :=
        one_le_mul_of_one_le_of_one_le hM1 hM2
      nlinarith
    have hKb0 : 0 ≤ K_bnd := hCg0.trans hK_ge
    have hbase : ∀ y : ℝ, |y| ≤ C_g * (1 + x) ^ k_g → |y| ≤ K_bnd * (1 + x) ^ (k_g + 1) :=
      fun y hy => hy.trans (mul_le_mul hK_ge hpow (by positivity) hKb0)
    have hA_b : ∀ {M₁ M₂ M₃ : ℝ}, 0 ≤ M₁ → 0 ≤ M₂ → 0 ≤ M₃ →
        M₁ + M₂ + M₃ ≤ Pr.Vm.K + Pr.Bm.K + (Pr.Cm hν0).K + (Pr.Rm hν0).K →
        (a + |lam| + M₁ + M₂ + M₃) * C_g ≤
          (1 + a + |lam| + Pr.Vm.K + Pr.Bm.K + (Pr.Cm hν0).K + (Pr.Rm hν0).K) * (C_g + 1) := by
      intro M₁ M₂ M₃ _ _ _ hM; nlinarith [abs_nonneg lam]
    have hu''_b : |u'' x| ≤ K_bnd * (1 + x) ^ (k_g + 1) := by
      have htr : |a * x * u' x + (lam * u x - Pr.Bm.f x * v x) - Pr.Vm.f x * u x| ≤
          a * (1 + x) * (C_g * (1 + x) ^ k_g) + |lam| * (C_g * (1 + x) ^ k_g) +
            Pr.Bm.K * (C_g * (1 + x) ^ k_g) + Pr.Vm.K * (C_g * (1 + x) ^ k_g) := by
        have h1 : |a * x * u' x| ≤ a * (1 + x) * (C_g * (1 + x) ^ k_g) := by
          rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hx]; gcongr
        have h2 : |lam * u x| ≤ |lam| * (C_g * (1 + x) ^ k_g) := by rw [abs_mul]; gcongr
        have h3 : |Pr.Bm.f x * v x| ≤ Pr.Bm.K * (C_g * (1 + x) ^ k_g) := by
          rw [abs_mul]; exact mul_le_mul (Pr.Bm.bound x) hv_b (abs_nonneg _) Pr.Bm.K0
        have h4 : |Pr.Vm.f x * u x| ≤ Pr.Vm.K * (C_g * (1 + x) ^ k_g) := by
          rw [abs_mul]; exact mul_le_mul (Pr.Vm.bound x) hu_b (abs_nonneg _) Pr.Vm.K0
        calc |a * x * u' x + (lam * u x - Pr.Bm.f x * v x) - Pr.Vm.f x * u x|
            ≤ |a * x * u' x + (lam * u x - Pr.Bm.f x * v x)| + |Pr.Vm.f x * u x| := abs_sub _ _
          _ ≤ |a * x * u' x| + |lam * u x - Pr.Bm.f x * v x| + |Pr.Vm.f x * u x| := by
              gcongr; exact abs_add_le _ _
          _ ≤ |a * x * u' x| + (|lam * u x| + |Pr.Bm.f x * v x|) + |Pr.Vm.f x * u x| := by
              gcongr; exact abs_sub _ _
          _ ≤ _ := by linarith
      have hfac : a * (1 + x) * (C_g * (1 + x) ^ k_g) + |lam| * (C_g * (1 + x) ^ k_g) +
            Pr.Bm.K * (C_g * (1 + x) ^ k_g) + Pr.Vm.K * (C_g * (1 + x) ^ k_g) ≤
          (a + |lam| + Pr.Bm.K + Pr.Vm.K) * C_g * (1 + x) ^ (k_g + 1) := by
        have h0 : a * (1 + x) * (C_g * (1 + x) ^ k_g) = a * C_g * (1 + x) ^ (k_g + 1) := by ring
        have h1 : |lam| * (C_g * (1 + x) ^ k_g) ≤ |lam| * C_g * (1 + x) ^ (k_g + 1) := by
          rw [← mul_assoc]; gcongr
        have h2 : Pr.Bm.K * (C_g * (1 + x) ^ k_g) ≤ Pr.Bm.K * C_g * (1 + x) ^ (k_g + 1) := by
          have := Pr.Bm.K0; rw [← mul_assoc]; gcongr
        have h3 : Pr.Vm.K * (C_g * (1 + x) ^ k_g) ≤ Pr.Vm.K * C_g * (1 + x) ^ (k_g + 1) := by
          have := Pr.Vm.K0; rw [← mul_assoc]; gcongr
        have hsum : (a + |lam| + Pr.Bm.K + Pr.Vm.K) * C_g * (1 + x) ^ (k_g + 1) =
            a * C_g * (1 + x) ^ (k_g + 1) + |lam| * C_g * (1 + x) ^ (k_g + 1) +
            Pr.Bm.K * C_g * (1 + x) ^ (k_g + 1) + Pr.Vm.K * C_g * (1 + x) ^ (k_g + 1) := by ring
        linarith only [h0, h1, h2, h3, hsum]
      have hcoef : ν⁻¹ * ((a + |lam| + Pr.Bm.K + Pr.Vm.K) * C_g) ≤ K_bnd := by
        have hC := Pr.Vm.K0; have hB := Pr.Bm.K0; have hCm := (Pr.Cm hν0).K0; have hRm := (Pr.Rm hν0).K0
        have h1 : (a + |lam| + Pr.Bm.K + Pr.Vm.K) * C_g ≤
            (1 + a + |lam| + Pr.Vm.K + Pr.Bm.K + (Pr.Cm hν0).K + (Pr.Rm hν0).K) * (C_g + 1) := by
          nlinarith only [hCg0, ha, hC, hB, hCm, hRm, abs_nonneg lam]
        have h2 : ν⁻¹ ≤ 1 + ν⁻¹ := by linarith
        have hK_eq : K_bnd = (1 + ν⁻¹) *
            ((1 + a + |lam| + Pr.Vm.K + Pr.Bm.K + (Pr.Cm hν0).K + (Pr.Rm hν0).K) * (C_g + 1)) := by
          simp only [K_bnd]; ring
        rw [hK_eq]
        exact mul_le_mul h2 h1 (by positivity) (by positivity)
      simp only [u'', abs_mul, abs_of_pos (inv_pos.mpr hν0)]
      calc ν⁻¹ * |a * x * u' x + (lam * u x - Pr.Bm.f x * v x) - Pr.Vm.f x * u x|
          ≤ ν⁻¹ * ((a + |lam| + Pr.Bm.K + Pr.Vm.K) * C_g * (1 + x) ^ (k_g + 1)) :=
            mul_le_mul_of_nonneg_left (htr.trans hfac) (inv_pos.mpr hν0).le
        _ = (ν⁻¹ * ((a + |lam| + Pr.Bm.K + Pr.Vm.K) * C_g)) * (1 + x) ^ (k_g + 1) := by ring
        _ ≤ K_bnd * (1 + x) ^ (k_g + 1) := mul_le_mul_of_nonneg_right hcoef (by positivity)
    have hv''_b : |v'' x| ≤ K_bnd * (1 + x) ^ (k_g + 1) := by
      have htr : |a * x * v' x + (lam * v x - (Pr.Cm hν0).f x * u x - (Pr.Rm hν0).f x * v x)| ≤
          a * (1 + x) * (C_g * (1 + x) ^ k_g) + |lam| * (C_g * (1 + x) ^ k_g) +
            (Pr.Cm hν0).K * (C_g * (1 + x) ^ k_g) + (Pr.Rm hν0).K * (C_g * (1 + x) ^ k_g) := by
        have h1 : |a * x * v' x| ≤ a * (1 + x) * (C_g * (1 + x) ^ k_g) := by
          rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hx]; gcongr
        have h2 : |lam * v x| ≤ |lam| * (C_g * (1 + x) ^ k_g) := by rw [abs_mul]; gcongr
        have h3 : |(Pr.Cm hν0).f x * u x| ≤ (Pr.Cm hν0).K * (C_g * (1 + x) ^ k_g) := by
          rw [abs_mul]; exact mul_le_mul ((Pr.Cm hν0).bound x) hu_b (abs_nonneg _) (Pr.Cm hν0).K0
        have h4 : |(Pr.Rm hν0).f x * v x| ≤ (Pr.Rm hν0).K * (C_g * (1 + x) ^ k_g) := by
          rw [abs_mul]; exact mul_le_mul ((Pr.Rm hν0).bound x) hv_b (abs_nonneg _) (Pr.Rm hν0).K0
        calc |a * x * v' x + (lam * v x - (Pr.Cm hν0).f x * u x - (Pr.Rm hν0).f x * v x)|
            ≤ |a * x * v' x| + |lam * v x - (Pr.Cm hν0).f x * u x - (Pr.Rm hν0).f x * v x| :=
              abs_add_le _ _
          _ ≤ |a * x * v' x| + (|lam * v x - (Pr.Cm hν0).f x * u x| + |(Pr.Rm hν0).f x * v x|) := by
              gcongr; exact abs_sub _ _
          _ ≤ |a * x * v' x| + ((|lam * v x| + |(Pr.Cm hν0).f x * u x|) + |(Pr.Rm hν0).f x * v x|) := by
              gcongr; exact abs_sub _ _
          _ ≤ _ := by linarith
      have hfac : a * (1 + x) * (C_g * (1 + x) ^ k_g) + |lam| * (C_g * (1 + x) ^ k_g) +
            (Pr.Cm hν0).K * (C_g * (1 + x) ^ k_g) + (Pr.Rm hν0).K * (C_g * (1 + x) ^ k_g) ≤
          (a + |lam| + (Pr.Cm hν0).K + (Pr.Rm hν0).K) * C_g * (1 + x) ^ (k_g + 1) := by
        have h0 : a * (1 + x) * (C_g * (1 + x) ^ k_g) = a * C_g * (1 + x) ^ (k_g + 1) := by ring
        have h1 : |lam| * (C_g * (1 + x) ^ k_g) ≤ |lam| * C_g * (1 + x) ^ (k_g + 1) := by
          rw [← mul_assoc]; gcongr
        have h2 : (Pr.Cm hν0).K * (C_g * (1 + x) ^ k_g) ≤ (Pr.Cm hν0).K * C_g * (1 + x) ^ (k_g + 1) := by
          have := (Pr.Cm hν0).K0; rw [← mul_assoc]; gcongr
        have h3 : (Pr.Rm hν0).K * (C_g * (1 + x) ^ k_g) ≤ (Pr.Rm hν0).K * C_g * (1 + x) ^ (k_g + 1) := by
          have := (Pr.Rm hν0).K0; rw [← mul_assoc]; gcongr
        have hsum : (a + |lam| + (Pr.Cm hν0).K + (Pr.Rm hν0).K) * C_g * (1 + x) ^ (k_g + 1) =
            a * C_g * (1 + x) ^ (k_g + 1) + |lam| * C_g * (1 + x) ^ (k_g + 1) +
            (Pr.Cm hν0).K * C_g * (1 + x) ^ (k_g + 1) + (Pr.Rm hν0).K * C_g * (1 + x) ^ (k_g + 1) := by ring
        linarith only [h0, h1, h2, h3, hsum]
      have hcoef : (a + |lam| + (Pr.Cm hν0).K + (Pr.Rm hν0).K) * C_g ≤ K_bnd := by
        have hC := Pr.Vm.K0; have hB := Pr.Bm.K0; have hCm := (Pr.Cm hν0).K0; have hRm := (Pr.Rm hν0).K0
        have h1 : (a + |lam| + (Pr.Cm hν0).K + (Pr.Rm hν0).K) * C_g ≤
            (1 + a + |lam| + Pr.Vm.K + Pr.Bm.K + (Pr.Cm hν0).K + (Pr.Rm hν0).K) * (C_g + 1) := by
          nlinarith only [hCg0, ha, hC, hB, hCm, hRm, abs_nonneg lam]
        have h2 : (1 : ℝ) ≤ 1 + ν⁻¹ := by have : 0 < ν⁻¹ := inv_pos.mpr hν0; linarith
        have hK_eq : K_bnd = (1 + ν⁻¹) *
            ((1 + a + |lam| + Pr.Vm.K + Pr.Bm.K + (Pr.Cm hν0).K + (Pr.Rm hν0).K) * (C_g + 1)) := by
          simp only [K_bnd]; ring
        rw [hK_eq]
        exact (one_mul _).symm.le.trans (mul_le_mul h2 h1 (by positivity) (by positivity))
      exact (htr.trans hfac).trans (mul_le_mul_of_nonneg_right hcoef (by positivity))
    exact ⟨⟨hbase _ hu_b, hbase _ hu'_b, hu''_b⟩, ⟨hbase _ hv_b, hbase _ hv'_b, hv''_b⟩⟩
  have hCNu : ClassicalNeumann u u' u'' :=
    { deriv1 := hu_d1, deriv2 := hu_d2, cont0 := hu_c0, cont1 := hu_c1, cont2 := hu_c2,
      neumann := by simp only [u', (ouRep_domain ha φ₁).2.1, Complex.zero_re],
      growth := ⟨K_bnd, k_g + 1, fun x hx => (hpoly_all x hx).1⟩ }
  have hCNv : ClassicalNeumann v v' v'' :=
    { deriv1 := hv_d1, deriv2 := hv_d2, cont0 := hv_c0, cont1 := hv_c1, cont2 := hv_c2,
      neumann := by simp only [v', (ouRep_domain ha φ₂).2.1, Complex.zero_re],
      growth := ⟨K_bnd, k_g + 1, fun x hx => (hpoly_all x hx).2⟩ }
  let W₁ : ouDomain ha₀ := ⟨hCNu.toH ha₀, hCNu.mem_ouDomain ha₀⟩
  let W₂ : ouDomain ha₀ := ⟨hCNv.toH ha₀, hCNv.mem_ouDomain ha₀⟩
  let W : (ouDomain ha₀).prod (ouDomain ha₀) := ⟨(W₁.1, W₂.1), Submodule.mem_prod.mpr ⟨W₁.2, W₂.2⟩⟩
  obtain ⟨hW₁_rep, hW₁_repD⟩ := classicalNeumann_ouRep_eq ha₀ hCNu
  obtain ⟨hW₂_rep, hW₂_repD⟩ := classicalNeumann_ouRep_eq ha₀ hCNv
  -- Nonzero check: if `W = 0`, then `u = 0` and `v = 0` on `[0, ∞)`, so `φ = 0`
  have hW_ne : (W : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) ≠ 0 := by
    intro hW0
    have h1 : hCNu.toH ha₀ = 0 := congrArg Prod.fst hW0
    have h2 : hCNv.toH ha₀ = 0 := congrArg Prod.snd hW0
    apply hφ_ne
    refine Prod.ext (Lp.ext ?_) (Lp.ext ?_)
    · filter_upwards [(ouRep_spec ha (mem_formDomain_of_ouDomain ha φ₁)).2.1, Lp.coeFn_zero ℂ 2 (ouMeasure a),
        ae_ouMeasure_of_pos (b := a) fun x hx => hx] with x hx1 hx0 hpos
      rw [Prod.fst_zero, hx1, hx0, Pi.zero_apply, hu_real x hpos.le, ← hW₁_rep x hpos.le, h1, CentralSp.ouRep_zero ha₀ hpos.le]
    · filter_upwards [(ouRep_spec ha (mem_formDomain_of_ouDomain ha φ₂)).2.1, Lp.coeFn_zero ℂ 2 (ouMeasure a),
        ae_ouMeasure_of_pos (b := a) fun x hx => hx] with x hx1 hx0 hpos
      rw [Prod.snd_zero, hx1, hx0, Pi.zero_apply, hv_real x hpos.le, ← hW₂_rep x hpos.le, h2, CentralSp.ouRep_zero ha₀ hpos.le]
  -- Check eigenvalue equation `driftFamily ... β W = lam • W` a.e. on `ouMeasure a₀`
  have hW₁_ou : (ouGen ha₀ W₁ : ℝ → ℂ) =ᵐ[ouMeasure a₀]
      fun x => ((u'' x - a₀ * x * u' x : ℝ) : ℂ) := by
    rw [hCNu.ouGen_eq ha₀]; exact (memLp_complex (hCNu.memLpOU ha₀)).coeFn_toLp
  have hW₂_ou : (ouGen ha₀ W₂ : ℝ → ℂ) =ᵐ[ouMeasure a₀]
      fun x => ((v'' x - a₀ * x * v' x : ℝ) : ℂ) := by
    rw [hCNv.ouGen_eq ha₀]; exact (memLp_complex (hCNv.memLpOU ha₀)).coeFn_toLp
  have hW₁_dil : (dilOp ha₀ W₁ : ℝ → ℂ) =ᵐ[ouMeasure a₀] fun x => ((x * u' x : ℝ) : ℂ) := by
    filter_upwards [dilOp_ae ha₀ W₁, ae_ouMeasure_of_pos (b := a₀) fun x hx => hx] with x hx hpos
    rw [hx, hW₁_repD x hpos]; push_cast; ring
  have hW₂_dil : (dilOp ha₀ W₂ : ℝ → ℂ) =ᵐ[ouMeasure a₀] fun x => ((x * v' x : ℝ) : ℂ) := by
    filter_upwards [dilOp_ae ha₀ W₂, ae_ouMeasure_of_pos (b := a₀) fun x hx => hx] with x hx hpos
    rw [hx, hW₂_repD x hpos]; push_cast; ring
  have hW₁_coe : (W₁.1 : ℝ → ℂ) =ᵐ[ouMeasure a₀] fun x => (u x : ℂ) :=
    (memLp_complex (hCNu.memLp0 ha₀)).coeFn_toLp
  have hW₂_coe : (W₂.1 : ℝ → ℂ) =ᵐ[ouMeasure a₀] fun x => (v x : ℂ) :=
    (memLp_complex (hCNv.memLp0 ha₀)).coeFn_toLp
  let dE_op : Lp ℂ 2 (ouMeasure a₀) :=
    multOfBcf ha₀ (ProfileC1.refEBcf K K' ν β - ProfileC1.refEBcf K K' ν β₀) W₁.1
  let dR_op : Lp ℂ 2 (ouMeasure a₀) :=
    multOfBcf ha₀ (ProfileC1.refRBcf K K' ν β - ProfileC1.refRBcf K K' ν β₀) W₂.1
  let dE_op1 : Lp ℂ 2 (ouMeasure a₀) :=
    multOfBcf ha₀ (ProfileC1.refEBcf K K' ν β - ProfileC1.refEBcf K K' ν β₀) W₁.1
  let M1_W : Lp ℂ 2 (ouMeasure a₀) :=
    ((ProfileC1.refMu K K' ν β - ProfileC1.refMu K K' ν β₀ : ℝ) : ℂ) • W₁.1 - dE_op + ((-ν : ℝ) : ℂ) • dR_op
  let M2_W : Lp ℂ 2 (ouMeasure a₀) := ((ν⁻¹ : ℝ) : ℂ) • dE_op1 + dR_op
  have hM_comp : physMultPert K K' ν β₀ ha₀ β W.1 = (M1_W, M2_W) := by
    unfold physMultPert; rw [block2x2L_apply]; rfl
  have hW_eig : driftFamily ha₀ hν1 hν2 Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0)
      (ProfileC1.refA K K' ν) (physMultPert K K' ν β₀ ha₀) β W = (lam : ℂ) • W.1 := by
    refine Prod.ext (Lp.ext ?_) (Lp.ext ?_)
    · -- Component 1
      have hfst : (driftFamily ha₀ hν1 hν2 Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0)
          (ProfileC1.refA K K' ν) (physMultPert K K' ν β₀ ha₀) β W).1 =
          (((ν : ℂ) • ouGen ha₀ W₁ - (((1 - ν) * a₀ : ℝ) : ℂ) • dilOp ha₀ W₁ + Pr₀.Vm.op W₁.1) +
            Pr₀.Bm.op W₂.1) -
            (((ProfileC1.refA K K' ν β - a₀ : ℝ) : ℂ) • dilOp ha₀ W₁) + M1_W := by
        simp only [driftFamily, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
          LinearMap.comp_apply, Submodule.subtype_apply, ContinuousLinearMap.coe_coe,
          coupledLin, coupledOp, blockOp, couplingOp, dilProd, LinearMap.coe_mk, AddHom.coe_mk,
          Prod.fst_add, Prod.fst_sub, Prod.smul_fst, hM_comp]
        have hW1 : (⟨W.1.1, (Submodule.mem_prod.mp W.2).1⟩ : ouDomain ha₀) = W₁ := Subtype.ext rfl
        rw [hW1, commonOp_eq_dil ha₀ hν1 hν2 Pr₀.Vm.meas Pr₀.Vm.K0 Pr₀.Vm.bound W₁]
        rfl
      rw [hfst, Prod.smul_fst]
      let T1 := (ν : ℂ) • ouGen ha₀ W₁ - (((1 - ν) * a₀ : ℝ) : ℂ) • dilOp ha₀ W₁ + Pr₀.Vm.op W₁.1
      let T2 := T1 + Pr₀.Bm.op W₂.1
      let T3 := T2 - (((ProfileC1.refA K K' ν β - a₀ : ℝ) : ℂ) • dilOp ha₀ W₁)
      filter_upwards [Lp.coeFn_add T3 M1_W,
        Lp.coeFn_sub T2 (((ProfileC1.refA K K' ν β - a₀ : ℝ) : ℂ) • dilOp ha₀ W₁),
        Lp.coeFn_add T1 (Pr₀.Bm.op W₂.1),
        Lp.coeFn_add ((ν : ℂ) • ouGen ha₀ W₁ - (((1 - ν) * a₀ : ℝ) : ℂ) • dilOp ha₀ W₁) (Pr₀.Vm.op W₁.1),
        Lp.coeFn_sub ((ν : ℂ) • ouGen ha₀ W₁) ((((1 - ν) * a₀ : ℝ) : ℂ) • dilOp ha₀ W₁),
        Lp.coeFn_smul (ν : ℂ) (ouGen ha₀ W₁),
        Lp.coeFn_smul (((1 - ν) * a₀ : ℝ) : ℂ) (dilOp ha₀ W₁),
        Lp.coeFn_smul (((ProfileC1.refA K K' ν β - a₀ : ℝ) : ℂ)) (dilOp ha₀ W₁),
        Lp.coeFn_add (((ProfileC1.refMu K K' ν β - ProfileC1.refMu K K' ν β₀ : ℝ) : ℂ) • W₁.1 - dE_op)
          (((-ν : ℝ) : ℂ) • dR_op),
        Lp.coeFn_sub (((ProfileC1.refMu K K' ν β - ProfileC1.refMu K K' ν β₀ : ℝ) : ℂ) • W₁.1) dE_op,
        Lp.coeFn_smul (((ProfileC1.refMu K K' ν β - ProfileC1.refMu K K' ν β₀ : ℝ) : ℂ)) W₁.1,
        Lp.coeFn_smul ((-ν : ℝ) : ℂ) dR_op, Lp.coeFn_smul (lam : ℂ) W₁.1,
        Pr₀.Vm.op_ae W₁.1, Pr₀.Bm.op_ae W₂.1,
        multOfBcf_ae ha₀ (ProfileC1.refEBcf K K' ν β - ProfileC1.refEBcf K K' ν β₀) W₁.1,
        multOfBcf_ae ha₀ (ProfileC1.refRBcf K K' ν β - ProfileC1.refRBcf K K' ν β₀) W₂.1,
        hW₁_ou, hW₁_dil, hW₁_coe, hW₂_coe,
        ae_ouMeasure_of_pos (b := a₀) fun x hx => hx] with
        x e1 e2 e3 e4 e5 s1 s2 s3 e6 e7 s4 s5 s6 hV0 hB0 hdE hdR hou hdil hu_c hv_c hpos
      change ((T3 + M1_W : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) x = (((lam : ℂ) • W₁.1 : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) x
      rw [e1, Pi.add_apply, e2, Pi.sub_apply, e3, Pi.add_apply, e4, Pi.add_apply, e5, Pi.sub_apply,
        s1, Pi.smul_apply, s2, Pi.smul_apply, s3, Pi.smul_apply, e6, Pi.add_apply, e7, Pi.sub_apply,
        s4, Pi.smul_apply, s5, Pi.smul_apply, s6, Pi.smul_apply]
      simp only [dE_op, dR_op]
      rw [hV0, hB0, hdE, hdR, hou, hdil, hu_c, hv_c]
      simp only [smul_eq_mul, sub_apply]
      have hmax : (⟨max x 0, le_max_right x 0⟩ : Ici (0 : ℝ)) = ⟨x, hpos.le⟩ :=
        Subtype.ext (max_eq_left hpos.le)
      rw [hmax, ha_val]
      have hE0' := hE0_val x hpos
      have hF0' := hF0_val x hpos
      have hE' := hE_val x hpos
      have hF' := hF_val x hpos
      have hνne : ν ≠ 0 := hν0.ne'
      have hF0_eq : Pr₀.F x = ν * ProfileC1.refRBcf K K' ν β₀ ⟨x, hpos.le⟩ := by
        rw [← hF0']; field_simp [hνne]
      have hF_eq : Pr.F x = ν * ProfileC1.refRBcf K K' ν β ⟨x, hpos.le⟩ := by
        rw [← hF']; field_simp [hνne]
      have hVm0 : Pr₀.Vm.f x = ProfileC1.refMu K K' ν β₀ - ProfileC1.refEBcf K K' ν β₀ ⟨x, hpos.le⟩ := by
        simp only [CoupledProfile.Vm, hμ0_val, hE0']
      have hBm0 : Pr₀.Bm.f x = -(ν * ProfileC1.refRBcf K K' ν β₀ ⟨x, hpos.le⟩) := by
        simp only [CoupledProfile.Bm, hF0_eq]
      have hVm : Pr.Vm.f x = ProfileC1.refMu K K' ν β - ProfileC1.refEBcf K K' ν β ⟨x, hpos.le⟩ := by
        simp only [CoupledProfile.Vm, hμ_val, hE']
      have hBm : Pr.Bm.f x = -(ν * ProfileC1.refRBcf K K' ν β ⟨x, hpos.le⟩) := by
        simp only [CoupledProfile.Bm, hF_eq]
      rw [hVm0, hBm0]
      simp only [u'', hVm, hBm]
      have hνC : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hνne
      push_cast; field_simp [hνC]; ring
    · -- Component 2
      have hsnd : (driftFamily ha₀ hν1 hν2 Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0)
          (ProfileC1.refA K K' ν) (physMultPert K K' ν β₀ ha₀) β W).2 =
          (ouGen ha₀ W₂ + ((Pr₀.Cm hν0).op W₁.1 + (Pr₀.Rm hν0).op W₂.1)) -
            (((ProfileC1.refA K K' ν β - a₀ : ℝ) : ℂ) • dilOp ha₀ W₂) + M2_W := by
        simp only [driftFamily, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
          LinearMap.comp_apply, Submodule.subtype_apply, ContinuousLinearMap.coe_coe,
          coupledLin, coupledOp, blockOp, couplingOp, dilProd, LinearMap.coe_mk, AddHom.coe_mk,
          Prod.snd_add, Prod.snd_sub, Prod.smul_snd, hM_comp]
        have hW2 : (⟨W.1.2, (Submodule.mem_prod.mp W.2).2⟩ : ouDomain ha₀) = W₂ := Subtype.ext rfl
        rw [hW2]
        rfl
      rw [hsnd, Prod.smul_snd]
      let S1 := ouGen ha₀ W₂ + ((Pr₀.Cm hν0).op W₁.1 + (Pr₀.Rm hν0).op W₂.1)
      let S2 := S1 - (((ProfileC1.refA K K' ν β - a₀ : ℝ) : ℂ) • dilOp ha₀ W₂)
      filter_upwards [Lp.coeFn_add S2 M2_W,
        Lp.coeFn_sub S1 (((ProfileC1.refA K K' ν β - a₀ : ℝ) : ℂ) • dilOp ha₀ W₂),
        Lp.coeFn_add (ouGen ha₀ W₂) ((Pr₀.Cm hν0).op W₁.1 + (Pr₀.Rm hν0).op W₂.1),
        Lp.coeFn_add ((Pr₀.Cm hν0).op W₁.1) ((Pr₀.Rm hν0).op W₂.1),
        Lp.coeFn_smul (((ProfileC1.refA K K' ν β - a₀ : ℝ) : ℂ)) (dilOp ha₀ W₂),
        Lp.coeFn_add (((ν⁻¹ : ℝ) : ℂ) • dE_op1) dR_op,
        Lp.coeFn_smul ((ν⁻¹ : ℝ) : ℂ) dE_op1, Lp.coeFn_smul (lam : ℂ) W₂.1,
        (Pr₀.Cm hν0).op_ae W₁.1, (Pr₀.Rm hν0).op_ae W₂.1,
        multOfBcf_ae ha₀ (ProfileC1.refEBcf K K' ν β - ProfileC1.refEBcf K K' ν β₀) W₁.1,
        multOfBcf_ae ha₀ (ProfileC1.refRBcf K K' ν β - ProfileC1.refRBcf K K' ν β₀) W₂.1,
        hW₂_ou, hW₂_dil, hW₁_coe, hW₂_coe,
        ae_ouMeasure_of_pos (b := a₀) fun x hx => hx] with
        x e1 e2 e3 e4 s1 e5 s2 s3 hC0 hR0 hdE hdR hou hdil hu_c hv_c hpos
      change ((S2 + M2_W : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) x = (((lam : ℂ) • W₂.1 : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) x
      rw [e1, Pi.add_apply, e2, Pi.sub_apply, e3, Pi.add_apply, e4, Pi.add_apply, s1, Pi.smul_apply,
        e5, Pi.add_apply, s2, Pi.smul_apply, s3, Pi.smul_apply]
      simp only [dE_op1, dR_op]
      rw [hC0, hR0, hdE, hdR, hou, hdil, hu_c, hv_c]
      simp only [smul_eq_mul, sub_apply]
      have hmax : (⟨max x 0, le_max_right x 0⟩ : Ici (0 : ℝ)) = ⟨x, hpos.le⟩ :=
        Subtype.ext (max_eq_left hpos.le)
      rw [hmax, ha_val]
      have hCm0 : (Pr₀.Cm hν0).f x = ν⁻¹ * ProfileC1.refEBcf K K' ν β₀ ⟨x, hpos.le⟩ := by
        simp only [CoupledProfile.Cm, hE0_val x hpos]
      have hRm0 : (Pr₀.Rm hν0).f x = ProfileC1.refRBcf K K' ν β₀ ⟨x, hpos.le⟩ := by
        simp only [CoupledProfile.Rm, hF0_val x hpos]
      have hCm : (Pr.Cm hν0).f x = ν⁻¹ * ProfileC1.refEBcf K K' ν β ⟨x, hpos.le⟩ := by
        simp only [CoupledProfile.Cm, hE_val x hpos]
      have hRm : (Pr.Rm hν0).f x = ProfileC1.refRBcf K K' ν β ⟨x, hpos.le⟩ := by
        simp only [CoupledProfile.Rm, hF_val x hpos]
      rw [hCm0, hRm0]
      simp only [v'', hCm, hRm]
      push_cast; ring
  exact ⟨W, hW_ne, hW_eig, fun x hx => (hW₁_rep x hx).trans (hu_real x hx).symm,
    fun x hx => (hW₂_rep x hx).trans (hv_real x hx).symm⟩

end ClassicalEmbedding

/-! ### Section 5: Canonical actual eigenvalues and **Lemma `ampparamv4:domain`** -/

section AmpParamDomain

variable {K K' : ℝ → ℝ → ℝ}

/-- Predicate characterizing the canonical actual weak eigenvalue `λ_s` at parameter `β`:
`lamS < 0` is an eigenvalue of the constructed coupled operator inside the weak disc
`|z - pocketZ0 a ν| < (1/4) ‖pocketZ0 a ν‖`. -/
def IsActualLamS (K K' : ℝ → ℝ → ℝ) (ν β lamS : ℝ) : Prop :=
  ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Pr : CoupledProfile) (w : (ouDomain ha).prod (ouDomain ha)),
    Pr.E = profE K K' β ν (mZero K K' β ν) ∧
    Pr.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
    (∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
      asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
    (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 ∧
    coupledOp ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
      (Pr.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) w =
      (lamS : ℂ) • (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ∧
    dist (lamS : ℂ) (pocketZ0 (mZero K K' β ν).2.2.2.1 ν) <
      1 / 4 * ‖pocketZ0 (mZero K K' β ν).2.2.2.1 ν‖

/-- Predicate characterizing the canonical actual amplitude eigenvalue `λ_amp` at parameter `β`:
`lamA` is an eigenvalue of the constructed coupled operator inside the pocket disc
`|z| < 2 a N₀ / kumG (a / 2)`. -/
def IsActualLamA (K K' : ℝ → ℝ → ℝ) (ν N₀ β lamA : ℝ) : Prop :=
  ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Pr : CoupledProfile) (w : (ouDomain ha).prod (ouDomain ha)),
    Pr.E = profE K K' β ν (mZero K K' β ν) ∧
    Pr.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
    (∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
      asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
    (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 ∧
    coupledOp ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
      (Pr.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) w =
      (lamA : ℂ) • (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ∧
    |lamA| < 2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2)

/-- The canonical actual weak eigenvalue function `β ↦ λ_s(β)` of the constructed family. -/
noncomputable def actualLamS (K K' : ℝ → ℝ → ℝ) (ν β : ℝ) : ℝ := by
  classical
  exact if h : ∃ lamS : ℝ, IsActualLamS K K' ν β lamS then h.choose else 0

/-- The canonical actual amplitude eigenvalue function `β ↦ λ_amp(β)` of the constructed family. -/
noncomputable def actualLamA (K K' : ℝ → ℝ → ℝ) (ν N₀ β : ℝ) : ℝ := by
  classical
  exact if h : ∃ lamA : ℝ, IsActualLamA K K' ν N₀ β lamA then h.choose else 0

/-- Uniqueness of `actualLamS`: whenever the weak disc contains a unique eigenvalue `lamS`,
`actualLamS K K' ν β = lamS`. -/
lemma actualLamS_eq {ν β lamS : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    {ha : 0 < (mZero K K' β ν).2.2.2.1} {Pr : CoupledProfile}
    (hPE : Pr.E = profE K K' β ν (mZero K K' β ν))
    (hPμ : Pr.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1)
    (hPF : ∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
      asmF K K' β ν (mZero K K' β ν) (max x 0))
    (hex : ∃ w : (ouDomain ha).prod (ouDomain ha),
      (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 ∧
      coupledOp ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
        (Pr.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) w =
        (lamS : ℂ) • (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)))
    (hdist : dist (lamS : ℂ) (pocketZ0 (mZero K K' β ν).2.2.2.1 ν) <
      1 / 4 * ‖pocketZ0 (mZero K K' β ν).2.2.2.1 ν‖)
    (honly : ∀ (w : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ),
      (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 →
      coupledOp ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
        (Pr.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) w = μ • (w : Lp ℂ 2 (ouMeasure
          (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →
      dist μ (pocketZ0 (mZero K K' β ν).2.2.2.1 ν) <
        1 / 4 * ‖pocketZ0 (mZero K K' β ν).2.2.2.1 ν‖ → μ = lamS) :
    actualLamS K K' ν β = lamS := by
  classical
  obtain ⟨w0, hw0_ne, hw0_eig⟩ := hex
  have hex' : ∃ l : ℝ, IsActualLamS K K' ν β l :=
    ⟨lamS, ha, hν1, hν2, Pr, w0, hPE, hPμ, hPF, hw0_ne, hw0_eig, hdist⟩
  simp only [actualLamS, hex', ↓reduceDIte]
  obtain ⟨ha', _, _, Pr', w', hPE', hPμ', hPF', hw'_ne, hw'_eig, hdist'⟩ := hex'.choose_spec
  have heq_op : coupledOp ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
      (Pr.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) w' =
      coupledOp ha hν1 hν2 Pr'.Vm Pr'.Bm (Pr'.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
        (Pr'.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) w' :=
    CentralSp.coupledOp_eq_of_eq_EFmu ha hν1 hν2 (hPE.trans hPE'.symm)
      (fun x => (hPF x).trans (hPF' x).symm) (hPμ.trans hPμ'.symm) w'
  exact Complex.ofReal_injective (honly w' _ hw'_ne (heq_op.trans hw'_eig) hdist')

/-- Uniqueness of `actualLamA`: whenever the pocket disc contains a unique eigenvalue `lamA`,
`actualLamA K K' ν N₀ β = lamA`. -/
lemma actualLamA_eq {ν N₀ β lamA : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    {ha : 0 < (mZero K K' β ν).2.2.2.1} {Pr : CoupledProfile}
    (hPE : Pr.E = profE K K' β ν (mZero K K' β ν))
    (hPμ : Pr.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1)
    (hPF : ∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
      asmF K K' β ν (mZero K K' β ν) (max x 0))
    (hex : ∃ w : (ouDomain ha).prod (ouDomain ha),
      (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 ∧
      coupledOp ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
        (Pr.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) w =
        (lamA : ℂ) • (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)))
    (habs : |lamA| < 2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2))
    (honly : ∀ (w : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ),
      (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 →
      coupledOp ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
        (Pr.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) w = μ • (w : Lp ℂ 2 (ouMeasure
          (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →
      ‖μ‖ < 2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2) →
      μ = lamA) :
    actualLamA K K' ν N₀ β = lamA := by
  classical
  obtain ⟨w0, hw0_ne, hw0_eig⟩ := hex
  have hex' : ∃ l : ℝ, IsActualLamA K K' ν N₀ β l :=
    ⟨lamA, ha, hν1, hν2, Pr, w0, hPE, hPμ, hPF, hw0_ne, hw0_eig, habs⟩
  simp only [actualLamA, hex', ↓reduceDIte]
  obtain ⟨ha', _, _, Pr', w', hPE', hPμ', hPF', hw'_ne, hw'_eig, habs'⟩ := hex'.choose_spec
  have heq_op : coupledOp ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
      (Pr.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) w' =
      coupledOp ha hν1 hν2 Pr'.Vm Pr'.Bm (Pr'.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
        (Pr'.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) w' :=
    CentralSp.coupledOp_eq_of_eq_EFmu ha hν1 hν2 (hPE.trans hPE'.symm)
      (fun x => (hPF x).trans (hPF' x).symm) (hPμ.trans hPμ'.symm) w'
  exact Complex.ofReal_injective
    (honly w' _ hw'_ne (heq_op.trans hw'_eig) (by rwa [Complex.norm_real, Real.norm_eq_abs]))

lemma ampparamv4_poly_of_hot {a x_h C_bnd : ℝ} (ha : 0 < a)
    (φ : (ouDomain ha).prod (ouDomain ha))
    (hhot_b : ∀ x ≥ x_h,
      ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤ C_bnd * (1 + x) ∧
      ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤ C_bnd * (1 + x) ∧
      ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤ C_bnd * (1 + x) ∧
      ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤ C_bnd * (1 + x)) :
    ∃ C_g : ℝ, ∀ x ≥ 0,
      ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤ C_g * (1 + x) ^ 1 ∧
      ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤ C_g * (1 + x) ^ 1 ∧
      ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤ C_g * (1 + x) ^ 1 ∧
      ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤ C_g * (1 + x) ^ 1 := by
  let φ₁ : ouDomain ha := ⟨φ.1.1, (Submodule.mem_prod.mp φ.2).1⟩
  let φ₂ : ouDomain ha := ⟨φ.1.2, (Submodule.mem_prod.mp φ.2).2⟩
  have hc1 : ContinuousOn (fun x => ‖ouRep ha φ₁.1 x‖) (Icc 0 x_h) :=
    ((ouRep_spec ha (mem_formDomain_of_ouDomain ha φ₁)).1.mono Icc_subset_Ici_self).norm
  have hc2 : ContinuousOn (fun x => ‖ouRepD ha φ₁.1 x‖) (Icc 0 x_h) :=
    ((ouRep_domain ha φ₁).1.mono Icc_subset_Ici_self).norm
  have hc3 : ContinuousOn (fun x => ‖ouRep ha φ₂.1 x‖) (Icc 0 x_h) :=
    ((ouRep_spec ha (mem_formDomain_of_ouDomain ha φ₂)).1.mono Icc_subset_Ici_self).norm
  have hc4 : ContinuousOn (fun x => ‖ouRepD ha φ₂.1 x‖) (Icc 0 x_h) :=
    ((ouRep_domain ha φ₂).1.mono Icc_subset_Ici_self).norm
  obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn hc1
  obtain ⟨M2, hM2⟩ := isCompact_Icc.exists_bound_of_continuousOn hc2
  obtain ⟨M3, hM3⟩ := isCompact_Icc.exists_bound_of_continuousOn hc3
  obtain ⟨M4, hM4⟩ := isCompact_Icc.exists_bound_of_continuousOn hc4
  set C_g : ℝ := max (max (max |M1| |M2|) (max |M3| |M4|)) (max C_bnd 0)
  have hCg0 : 0 ≤ C_g := (le_max_right C_bnd 0).trans (le_max_right _ _)
  refine ⟨C_g, fun x hx => ?_⟩
  simp only [pow_one]
  by_cases hle : x ≤ x_h
  · have h1x : 1 ≤ 1 + x := by linarith
    have hm1 : ‖ouRep ha φ₁.1 x‖ ≤ |M1| := by
      have := hM1 x ⟨hx, hle⟩; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
      exact this.trans (le_abs_self M1)
    have hm2 : ‖ouRepD ha φ₁.1 x‖ ≤ |M2| := by
      have := hM2 x ⟨hx, hle⟩; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
      exact this.trans (le_abs_self M2)
    have hm3 : ‖ouRep ha φ₂.1 x‖ ≤ |M3| := by
      have := hM3 x ⟨hx, hle⟩; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
      exact this.trans (le_abs_self M3)
    have hm4 : ‖ouRepD ha φ₂.1 x‖ ≤ |M4| := by
      have := hM4 x ⟨hx, hle⟩; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
      exact this.trans (le_abs_self M4)
    refine ⟨hm1.trans (((le_max_left _ _).trans (le_max_left _ _) |>.trans (le_max_left _ _)).trans
        (le_mul_of_one_le_right hCg0 h1x)),
      hm2.trans (((le_max_right _ _).trans (le_max_left _ _) |>.trans (le_max_left _ _)).trans
        (le_mul_of_one_le_right hCg0 h1x)),
      hm3.trans (((le_max_left _ _).trans (le_max_right _ _) |>.trans (le_max_left _ _)).trans
        (le_mul_of_one_le_right hCg0 h1x)),
      hm4.trans (((le_max_right _ _).trans (le_max_right _ _) |>.trans (le_max_left _ _)).trans
        (le_mul_of_one_le_right hCg0 h1x))⟩
  · push Not at hle
    obtain ⟨b1, b2, b3, b4⟩ := hhot_b x hle.le
    have hC_le : C_bnd ≤ C_g := (le_max_left C_bnd 0).trans (le_max_right _ _)
    have h1x0 : 0 ≤ 1 + x := by linarith
    exact ⟨b1.trans (mul_le_mul_of_nonneg_right hC_le h1x0),
      b3.trans (mul_le_mul_of_nonneg_right hC_le h1x0),
      b2.trans (mul_le_mul_of_nonneg_right hC_le h1x0),
      b4.trans (mul_le_mul_of_nonneg_right hC_le h1x0)⟩

set_option maxHeartbeats 800000 in
lemma ampparamv4_contour_res_C1 {K K' : ℝ → ℝ → ℝ} {a₀ ν β₀ δ : ℝ} (ha₀ : 0 < a₀)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) {Pr₀ : CoupledProfile}
    {R₀ : ℂ → (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀))}
    {z₀ z : ℂ}
    (HR₀ : IsResolventOn
      (coupledLin ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
        (Pr₀.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)))
      (nonEig (coupledLin ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
        (Pr₀.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)))) R₀)
    (hz₀ : z₀ ∈ nonEig (coupledLin ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
      (Pr₀.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))))
    (hzU : z ∈ nonEig (coupledLin ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
      (Pr₀.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))))
    {K_op Kd_op : ℝ → (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀))}
    (hK_eq : ∀ β g, K_op β g =
      driftFamily ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
        (Pr₀.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) (ProfileC1.refA K K' ν)
        (physMultPert K K' ν β₀ ha₀) β ⟨R₀ z₀ g, HR₀.mem z₀ hz₀ g⟩ -
      coupledLin ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
        (Pr₀.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) ⟨R₀ z₀ g, HR₀.mem z₀ hz₀ g⟩)
    (hKd_eq : ∀ β g, Kd_op β g =
      physOpDomDeriv K K' ν ha₀ β (dom0Lift ha₀ (R₀ z₀) (HR₀.mem z₀ hz₀) g))
    (hK_ball : ∀ β ∈ ball β₀ δ, HasDerivAt K_op (Kd_op β) β ∧ ContinuousAt Kd_op β)
    (hsm_all : ∀ β ∈ ball β₀ δ, ‖relComp R₀ (K_op β) z₀ z‖ < 1 / 2) :
    let R₀_dom := dom0Lift ha₀ (R₀ z₀) (HR₀.mem z₀ hz₀)
    let R_dom_z : ℝ → (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ] dom0Submodule ha₀ :=
      fun β => R₀_dom.comp ((1 + (z₀ - z) • R₀ z) * Ring.inverse (1 - relComp R₀ (K_op β) z₀ z))
    ContDiffOn ℝ 1 R_dom_z (ball β₀ δ) ∧
      ∀ β ∈ ball β₀ δ,
        (∀ g, z • dom0Incl ha₀ (R_dom_z β g) -
          physOpDom K K' β₀ ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm
            (Pr₀.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) (Pr₀.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) β (R_dom_z β g) = g) ∧
        (∀ w : dom0Submodule ha₀, R_dom_z β (z • dom0Incl ha₀ w -
          physOpDom K K' β₀ ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm
            (Pr₀.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) (Pr₀.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) β w) = w) ∧
        HasDerivAt (fun t => (dom0Incl ha₀).comp (R_dom_z t))
          (((dom0Incl ha₀).comp (R_dom_z β)).comp
            ((physOpDomDeriv K K' ν ha₀ β).comp (R_dom_z β))) β := by
  intro R₀_dom R_dom_z
  set H₀ := Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)
  have hRdom_hd : ∀ β ∈ ball β₀ δ,
      HasDerivAt R_dom_z
        (R₀_dom.comp ((1 + (z₀ - z) • R₀ z) * Ring.inverse (1 - relComp R₀ (K_op β) z₀ z) *
          relComp R₀ (Kd_op β) z₀ z * Ring.inverse (1 - relComp R₀ (K_op β) z₀ z))) β := by
    intro β hβ
    have hKdβ := (hK_ball β hβ).1
    have hsm1 : ‖relComp R₀ (K_op β) z₀ z‖ < 1 := (hsm_all β hβ).trans (by norm_num)
    exact hasDerivAt_comp_left_clm R₀_dom (pertRes_hasDerivAt_at HR₀ hz₀ hzU hKdβ hsm1)
  have hRdom_hc : ContinuousOn (fun β => R₀_dom.comp ((1 + (z₀ - z) • R₀ z) *
      Ring.inverse (1 - relComp R₀ (K_op β) z₀ z) * relComp R₀ (Kd_op β) z₀ z *
      Ring.inverse (1 - relComp R₀ (K_op β) z₀ z))) (ball β₀ δ) := by
    intro β hβ
    have hKdβ := (hK_ball β hβ).1
    have hKdcβ := (hK_ball β hβ).2
    have hsm1 : ‖relComp R₀ (K_op β) z₀ z‖ < 1 := (hsm_all β hβ).trans (by norm_num)
    obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one hsm1
    have hinv_c : ContinuousAt (fun t => Ring.inverse (1 - relComp R₀ (K_op t) z₀ z)) β := by
      have hc1 : ContinuousAt (fun t => 1 - relComp R₀ (K_op t) z₀ z) β :=
        continuousAt_const.sub (hKdβ.continuousAt.mul continuousAt_const)
      have hc2 : ContinuousAt Ring.inverse (1 - relComp R₀ (K_op β) z₀ z) := by
        rw [← hu]; exact NormedRing.inverse_continuousAt u
      exact ContinuousAt.comp (g := Ring.inverse) (f := fun t => 1 - relComp R₀ (K_op t) z₀ z) hc2 hc1
    have hc : ContinuousAt (fun t => (1 + (z₀ - z) • R₀ z) *
        Ring.inverse (1 - relComp R₀ (K_op t) z₀ z) * relComp R₀ (Kd_op t) z₀ z *
        Ring.inverse (1 - relComp R₀ (K_op t) z₀ z)) β :=
      (((continuousAt_const.mul hinv_c).mul (hKdcβ.mul continuousAt_const)).mul hinv_c)
    exact (continuousAt_comp_left_clm R₀_dom hc).continuousWithinAt
  refine ⟨contDiffOn_one_of_hasDerivAt isOpen_ball hRdom_hd hRdom_hc, fun β hβ => ?_⟩
  have hsm1 : ‖relComp R₀ (K_op β) z₀ z‖ < 1 := (hsm_all β hβ).trans (by norm_num)
  have hu : IsUnit (1 - relComp R₀ (K_op β) z₀ z) := isUnit_one_sub_of_norm_lt_one hsm1
  have hresβ := pert_isResolventOn HR₀ hz₀ (hK_eq β)
  have hR_incl : (dom0Incl ha₀).comp (R_dom_z β) = pertRes R₀ (K_op β) z₀ z := by
    rw [pertRes_rebase HR₀ hz₀ hzU (K_op β)]
    change (dom0Incl ha₀).comp (R₀_dom.comp _) = R₀ z₀ * _
    rw [← ContinuousLinearMap.comp_assoc, dom0Incl_comp_dom0Lift]; rfl
  have hR_incl_app : ∀ g : H₀, dom0Incl ha₀ (R_dom_z β g) = pertRes R₀ (K_op β) z₀ z g := fun g =>
    congrArg (fun T : H₀ →L[ℂ] H₀ => T g) hR_incl
  refine ⟨fun g => ?_, fun w => ?_, ?_⟩
  · rw [physOpDom_apply_eq_driftFamily]
    have h1 : dom0ToDom ha₀ (R_dom_z β g) =
        ⟨pertRes R₀ (K_op β) z₀ z g, hresβ.mem z ⟨hzU, hu⟩ g⟩ := Subtype.ext (hR_incl_app g)
    rw [hR_incl_app g, h1]; exact hresβ.right z ⟨hzU, hu⟩ g
  · apply dom0Incl_injective ha₀
    rw [physOpDom_apply_eq_driftFamily, hR_incl_app]
    exact hresβ.left z ⟨hzU, hu⟩ (dom0ToDom ha₀ w)
  · have hd := hasDerivAt_comp_left_clm (dom0Incl ha₀) (hRdom_hd β hβ)
    refine hd.congr_deriv ?_
    apply ContinuousLinearMap.ext; intro g
    have hcomp : (dom0Incl ha₀).comp R₀_dom = R₀ z₀ := dom0Incl_comp_dom0Lift ha₀ _ _
    have hleft : ((dom0Incl ha₀).comp (R₀_dom.comp ((1 + (z₀ - z) • R₀ z) *
        Ring.inverse (1 - relComp R₀ (K_op β) z₀ z) * relComp R₀ (Kd_op β) z₀ z *
        Ring.inverse (1 - relComp R₀ (K_op β) z₀ z)))) g =
        (pertRes R₀ (K_op β) z₀ z * relComp R₀ (Kd_op β) z₀ z *
          Ring.inverse (1 - relComp R₀ (K_op β) z₀ z)) g := by
      rw [← ContinuousLinearMap.comp_assoc, hcomp, pertRes_rebase HR₀ hz₀ hzU (K_op β)]
      simp only [ContinuousLinearMap.comp_apply, mul_assoc]
      rfl
    rw [hleft]
    let Ld_lin : (ouDomain ha₀).prod (ouDomain ha₀) →ₗ[ℂ] H₀ :=
      (physOpDomDeriv K K' ν ha₀ β).toLinearMap.comp
        { toFun := dom0OfDom ha₀
          map_add' := fun u v => dom0Incl_injective ha₀ (by
            rw [dom0Incl_dom0OfDom, (dom0Incl ha₀).map_add, dom0Incl_dom0OfDom, dom0Incl_dom0OfDom]; rfl)
          map_smul' := fun c u => dom0Incl_injective ha₀ (by
            rw [RingHom.id_apply, dom0Incl_dom0OfDom, (dom0Incl ha₀).map_smul, dom0Incl_dom0OfDom]; rfl) }
    have hLd : ∀ g', Kd_op β g' = Ld_lin ⟨R₀ z₀ g', HR₀.mem z₀ hz₀ g'⟩ := fun g' => by
      rw [hKd_eq β g']
      change physOpDomDeriv K K' ν ha₀ β (dom0Lift ha₀ (R₀ z₀) (HR₀.mem z₀ hz₀) g') =
        physOpDomDeriv K K' ν ha₀ β (dom0OfDom ha₀ ⟨R₀ z₀ g', HR₀.mem z₀ hz₀ g'⟩)
      congr 1
      exact dom0Incl_injective ha₀
        (congrArg (fun T : H₀ →L[ℂ] H₀ => T g') (dom0Incl_comp_dom0Lift ha₀ (R₀ z₀) (HR₀.mem z₀ hz₀)))
    have hRL := pertRes_deriv_eq_RLdR HR₀ hz₀ hzU hLd hu g
    rw [hRL]
    simp only [ContinuousLinearMap.comp_apply, Ld_lin, LinearMap.comp_apply,
      LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.coe_coe]
    have h2 : R_dom_z β g = dom0OfDom ha₀ ⟨pertRes R₀ (K_op β) z₀ z g, hresβ.mem z ⟨hzU, hu⟩ g⟩ :=
      dom0Incl_injective ha₀ (by rw [dom0Incl_dom0OfDom]; exact hR_incl_app g)
    rw [hR_incl_app]
    congr 2; exact h2.symm

/-- Rank-1 uniqueness of core-normalized amplitude columns inside `ball 0 ra`. -/
lemma ampparamv4_ampCol_unique {a ν ra lam₁ lam₂ : ℝ} (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {Pr : CoupledProfile}
    {R : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))}
    (HR : IsResolventOn (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
        (Pr.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)))
      (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
        (Pr.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)))) R)
    (hra : 0 < ra)
    (hSa : sphere (0 : ℂ) ra ⊆ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm
      (Pr.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) (Pr.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))))
    (hka : Module.finrank ℂ (LinearMap.range (rieszP R 0 ra :
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →ₗ[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))) = 1)
    {φ₁ φ₂ : (ouDomain ha).prod (ouDomain ha)}
    (hφ₁_eig : coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
      (Pr.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) φ₁ =
      (lam₁ : ℂ) • (φ₁ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hφ₂_eig : coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
      (Pr.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) φ₂ =
      (lam₂ : ℂ) • (φ₂ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hφ₁0 : ouRep ha (φ₁ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 0 = 1)
    (hφ₂0 : ouRep ha (φ₂ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 0 = 1)
    (hlam₁ : |lam₁| < ra) (hlam₂ : |lam₂| < ra) :
    (φ₁ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = φ₂ := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  obtain ⟨R₀, HR₀, hR₀d, hU₀, hcpt₀⟩ :=
    coupled_resolvent ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
  have hka0 : Module.finrank ℂ (LinearMap.range (rieszP R₀ 0 ra :
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →ₗ[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))) = 1 := by
    rw [rieszP_congr_res HR₀ HR hra.le hSa]; exact hka
  obtain ⟨-, -, -, -, -, hin, -⟩ := riesz_package HR₀ hU₀ hR₀d hcpt₀ hra hSa
  have h1 : rieszP R₀ 0 ra (φ₁ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = φ₁ :=
    hin φ₁ (lam₁ : ℂ) hφ₁_eig (by rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hlam₁)
  have h2 : rieszP R₀ 0 ra (φ₂ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = φ₂ :=
    hin φ₂ (lam₂ : ℂ) hφ₂_eig (by rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hlam₂)
  set V := LinearMap.range (rieszP R₀ 0 ra :
    (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →ₗ[ℂ]
    (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
  have hφ₂_ne : (φ₂ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ≠ 0 := by
    intro h0; have := hφ₂0; rw [h0, Prod.fst_zero, CentralSp.ouRep_zero ha le_rfl] at this; exact zero_ne_one this
  have hne : (⟨φ₂.1, ⟨φ₂.1, h2⟩⟩ : V) ≠ 0 := fun h0 => hφ₂_ne (congrArg Subtype.val h0)
  obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_ne_zero' _ hne).mp hka0 ⟨φ₁.1, ⟨φ₁.1, h1⟩⟩
  have hsc : (φ₁ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = t • φ₂.1 := (congrArg Subtype.val ht).symm
  have ht1 : t = 1 := by
    have h0 : ouRep ha (φ₁ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 0 =
        t * ouRep ha (φ₂ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 0 := by
      have hfm := mem_formDomain_of_ouDomain ha ⟨φ₂.1.1, (Submodule.mem_prod.mp φ₂.2).1⟩
      rw [hsc, Prod.smul_fst, ouRep_smul_of_mem ha t hfm (smul_mem_formDomain ha t hfm) le_rfl]
    rw [hφ₁0, hφ₂0, mul_one] at h0; exact h0.symm
  rw [hsc, ht1, one_smul]

/-- Rank-1 unit-circle alignment of unit-norm weak columns inside `ball cs rs`. -/
lemma ampparamv4_weakCol_scale {a ν rs lam₁ lam₂ : ℝ} {cs : ℂ} (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {Pr : CoupledProfile}
    {R : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))}
    (HR : IsResolventOn (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
        (Pr.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)))
      (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
        (Pr.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)))) R)
    (hrs : 0 < rs)
    (hSs : sphere cs rs ⊆ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm
      (Pr.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) (Pr.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))))
    (hks : Module.finrank ℂ (LinearMap.range (rieszP R cs rs :
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →ₗ[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))) = 1)
    {φ₁ φ₂ : (ouDomain ha).prod (ouDomain ha)}
    (hφ₁_eig : coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
      (Pr.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) φ₁ =
      (lam₁ : ℂ) • (φ₁ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hφ₂_eig : coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
      (Pr.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) φ₂ =
      (lam₂ : ℂ) • (φ₂ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hφ₁_norm : ‖(φ₁ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ = 1)
    (hφ₂_norm : ‖(φ₂ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ = 1)
    (hlam₁ : dist (lam₁ : ℂ) cs < rs) (hlam₂ : dist (lam₂ : ℂ) cs < rs) :
    ∃ t : ℂ, ‖t‖ = 1 ∧ (φ₁ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = t • φ₂.1 := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  obtain ⟨R₀, HR₀, hR₀d, hU₀, hcpt₀⟩ :=
    coupled_resolvent ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
  have hks0 : Module.finrank ℂ (LinearMap.range (rieszP R₀ cs rs :
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →ₗ[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))) = 1 := by
    rw [rieszP_congr_res HR₀ HR hrs.le hSs]; exact hks
  obtain ⟨-, -, -, -, -, hin, -⟩ := riesz_package HR₀ hU₀ hR₀d hcpt₀ hrs hSs
  have h1 : rieszP R₀ cs rs (φ₁ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = φ₁ :=
    hin φ₁ (lam₁ : ℂ) hφ₁_eig hlam₁
  have h2 : rieszP R₀ cs rs (φ₂ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = φ₂ :=
    hin φ₂ (lam₂ : ℂ) hφ₂_eig hlam₂
  set V := LinearMap.range (rieszP R₀ cs rs :
    (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →ₗ[ℂ]
    (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
  have hφ₂_ne : (φ₂ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hφ₂_norm; exact zero_ne_one hφ₂_norm
  have hne : (⟨φ₂.1, ⟨φ₂.1, h2⟩⟩ : V) ≠ 0 := fun h0 => hφ₂_ne (congrArg Subtype.val h0)
  obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_ne_zero' _ hne).mp hks0 ⟨φ₁.1, ⟨φ₁.1, h1⟩⟩
  have hsc : (φ₁ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = t • φ₂.1 := (congrArg Subtype.val ht).symm
  have hnt : ‖t‖ = 1 := by
    have := congrArg norm hsc
    rw [hφ₁_norm, norm_smul, hφ₂_norm, mul_one] at this; exact this.symm
  exact ⟨t, hnt, hsc⟩


end AmpParamDomain

end ThermoBlowup.Wave2
