/-
# Actual forcing for the differentiated eigen-equation:
Lemma `centralenvv4:forcing` (`paper.txt` lines 17762–17843)

Proves for the constructed family (`hF : ColdFamily K K'`), uniformly over every fixed
`ν ∈ [1/2, 1)`, `N₀ ≥ pocketN0`, `r ∈ (0, 1/4]`, strip width `K_strip ≥ 0`, hot decay exponent
`H > 0`, and real eigenvalue-derivative bound `|λ̇_i| ≤ C_ld (a + 1)^{k_ld} / P`:

- exact differentiated eigen-equation `(λ_i - 𝓛) W_i = F_i = (𝓛̇ - λ̇_i) φ_i`
  (`forcing_eq_diff_eigen`, via `CentralEnv.diff_eigen_equation`);
- continuity on `[0, ∞)` of `Ė = E ẇ`, `ṙ`, `F_{i,u}`, and `F_{i,v}`
  (`dot_continuousOn_family`, via `ProfileC1_11.assemblev3_step8_Linfty_C1`);
- reaction-derivative density bound `‖𝓑_β φ_i‖_X ≤ N(a)` (`ampparamv4:reaction`);
- global Gaussian norm `‖F_i‖_{X²} ≤ N(a) P`;
- sharp hot forcing `|F_{i,u}(x)| ≤ N_H(a) P^{-H} (1 + x)^{1/2}`,
  `|F_{i,v}(x)| ≤ N_H(a) P^{-1} (1 + x)^{1/2}` on the entire half-line `x ≥ x_h`;
- cold forcing `|F_{i,u}(x)| + |F_{i,v}(x)| ≤ N(a)` on `[0, x_c]`;
- strip forcing `|F_{i,u}(x)| + |F_{i,v}(x)| ≤ N(a) P^2` on `I_{K_strip}`.
-/
import ThermoBlowup.CentralSp8
import ThermoBlowup.CentralEnv
import ThermoBlowup.ProfileMult
import ThermoBlowup.AmpGamma
import ThermoBlowup.ProfileC1_11

open Real Set Filter Topology MeasureTheory
open scoped ComplexConjugate BoundedContinuousFunction

namespace ThermoBlowup.CentralSp

/-! ### Section 1: Pointwise and `L²` forcing `F = (𝓛̇ - λ̇) φ`, continuity of `Ė` and `ṙ` -/

section ForcingDefs

/-- Ordinary part of the forcing `F = (𝓛̇ - λ̇) φ`:
`F^{ord} = ȧ D φ + μ̇ M φ - λ̇ φ`, with `D = -x ∂_x` (`-dilOp`) and `M (u, v) = (u, 0)`. -/
noncomputable def forcingOrd {a : ℝ} (ha : 0 < a) (aDot μDot lamDot : ℝ)
    (φ : (ouDomain ha).prod (ouDomain ha)) :
    Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) :=
  let φ1 : ouDomain ha := ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1,
    (Submodule.mem_prod.mp φ.2).1⟩
  let φ2 : ouDomain ha := ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2,
    (Submodule.mem_prod.mp φ.2).2⟩
  ((aDot : ℂ) • (-dilOp ha φ1) + ((μDot - lamDot : ℝ) : ℂ) • (φ1 : Lp ℂ 2 (ouMeasure a)),
   (aDot : ℂ) • (-dilOp ha φ2) - (lamDot : ℂ) • (φ2 : Lp ℂ 2 (ouMeasure a)))

/-- Reaction-derivative density `𝓑_β(u, v) = (E ẇ u + ν ṙ v) / √E`. -/
noncomputable def forcingReactDensity (ν : ℝ) (E wDot rDot u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  (E x * wDot x * u x + ν * rDot x * v x) / √(E x)

/-- Pointwise fuel component of `F = (𝓛̇ - λ̇) φ` (`paper.txt` line 17785, `D = -x ∂_x`). -/
noncomputable def forcingFu (aDot μDot lamDot ν : ℝ) (E wDot rDot u u' v : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(aDot * (x * u' x)) + (μDot - lamDot) * u x - E x * wDot x * u x - ν * rDot x * v x

/-- Pointwise thermal component of `F = (𝓛̇ - λ̇) φ` (`paper.txt` line 17787, `L = ν⁻¹`). -/
noncomputable def forcingFv (aDot lamDot ν : ℝ) (E wDot rDot u v v' : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(aDot * (x * v' x)) - lamDot * v x + ν⁻¹ * (E x * wDot x * u x) + rDot x * v x

/-- Full `L²` forcing vector `F = F^{ord} + C_r (𝓑_β φ)` in `X²`. -/
noncomputable def forcingVec {a : ℝ} (ha : 0 < a) (Pr : CoupledProfile)
    (ν aDot μDot lamDot : ℝ) (wDot rDot : ℝ → ℝ)
    (φ : (ouDomain ha).prod (ouDomain ha)) :
    Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) :=
  let u : ℝ → ℝ := fun x => (ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re
  let v : ℝ → ℝ := fun x => (ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re
  forcingOrd ha aDot μDot lamDot φ +
    R10.burnSource ν Pr (R10.toLpOU a (fun x => (forcingReactDensity ν Pr.E wDot rDot u v x : ℂ)))

/-- Norm of the ordinary forcing `‖F^{ord}‖_{X²}`. -/
lemma norm_forcingOrd_le {a : ℝ} (ha : 0 < a) (aDot μDot lamDot : ℝ)
    (φ : (ouDomain ha).prod (ouDomain ha)) :
    let φ1 : ouDomain ha := ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1,
      (Submodule.mem_prod.mp φ.2).1⟩
    let φ2 : ouDomain ha := ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2,
      (Submodule.mem_prod.mp φ.2).2⟩
    ‖forcingOrd ha aDot μDot lamDot φ‖ ≤
      |aDot| * max ‖dilOp ha φ1‖ ‖dilOp ha φ2‖ +
        (|μDot| + |lamDot|) * ‖(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ := by
  intro φ1 φ2
  have h1 : ‖(forcingOrd ha aDot μDot lamDot φ).1‖ ≤
      |aDot| * ‖dilOp ha φ1‖ + (|μDot| + |lamDot|) * ‖(φ1 : Lp ℂ 2 (ouMeasure a))‖ := by
    change ‖(aDot : ℂ) • (-dilOp ha φ1) + ((μDot - lamDot : ℝ) : ℂ) • (φ1 : Lp ℂ 2 (ouMeasure a))‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_neg, norm_smul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    have hml : |μDot - lamDot| ≤ |μDot| + |lamDot| := abs_sub _ _
    have h2 : |μDot - lamDot| * ‖(φ1 : Lp ℂ 2 (ouMeasure a))‖ ≤
        (|μDot| + |lamDot|) * ‖(φ1 : Lp ℂ 2 (ouMeasure a))‖ :=
      mul_le_mul_of_nonneg_right hml (norm_nonneg _)
    linarith only [h2]
  have h2 : ‖(forcingOrd ha aDot μDot lamDot φ).2‖ ≤
      |aDot| * ‖dilOp ha φ2‖ + (|μDot| + |lamDot|) * ‖(φ2 : Lp ℂ 2 (ouMeasure a))‖ := by
    change ‖(aDot : ℂ) • (-dilOp ha φ2) - (lamDot : ℂ) • (φ2 : Lp ℂ 2 (ouMeasure a))‖ ≤ _
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_neg, norm_smul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    have hl : |lamDot| * ‖(φ2 : Lp ℂ 2 (ouMeasure a))‖ ≤
        (|μDot| + |lamDot|) * ‖(φ2 : Lp ℂ 2 (ouMeasure a))‖ :=
      mul_le_mul_of_nonneg_right (by linarith only [abs_nonneg μDot]) (norm_nonneg _)
    linarith only [hl]
  rw [Prod.norm_def]
  have hn1 : ‖(φ1 : Lp ℂ 2 (ouMeasure a))‖ ≤ ‖(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ :=
    le_max_left _ _
  have hn2 : ‖(φ2 : Lp ℂ 2 (ouMeasure a))‖ ≤ ‖(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ :=
    le_max_right _ _
  refine max_le ?_ ?_
  · have ha1 : |aDot| * ‖dilOp ha φ1‖ ≤ |aDot| * max ‖dilOp ha φ1‖ ‖dilOp ha φ2‖ :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)
    have hb1 : (|μDot| + |lamDot|) * ‖(φ1 : Lp ℂ 2 (ouMeasure a))‖ ≤
        (|μDot| + |lamDot|) * ‖(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ :=
      mul_le_mul_of_nonneg_left hn1 (by positivity)
    linarith only [h1, ha1, hb1]
  · have ha2 : |aDot| * ‖dilOp ha φ2‖ ≤ |aDot| * max ‖dilOp ha φ1‖ ‖dilOp ha φ2‖ :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _)
    have hb2 : (|μDot| + |lamDot|) * ‖(φ2 : Lp ℂ 2 (ouMeasure a))‖ ≤
        (|μDot| + |lamDot|) * ‖(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ :=
      mul_le_mul_of_nonneg_left hn2 (by positivity)
    linarith only [h2, ha2, hb2]

/-- A.e. identification of `forcingVec` with the pointwise real components `(forcingFu, forcingFv)`. -/
lemma forcingVec_ae {a ν aDot μDot lamDot : ℝ} (ha : 0 < a) (hν0 : 0 < ν)
    (Pr : CoupledProfile) (wDot rDot : ℝ → ℝ)
    (φ : (ouDomain ha).prod (ouDomain ha))
    (hstar : star (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) =
      (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hEpos : ∀ x > 0, 0 < Pr.E x)
    (hB : MemLp (fun x => (forcingReactDensity ν Pr.E wDot rDot
      (fun y => (ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 y).re)
      (fun y => (ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 y).re) x : ℂ))
      2 (ouMeasure a)) :
    let u : ℝ → ℝ := fun x => (ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re
    let u' : ℝ → ℝ := fun x => (ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re
    let v : ℝ → ℝ := fun x => (ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re
    let v' : ℝ → ℝ := fun x => (ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re
    ((forcingVec ha Pr ν aDot μDot lamDot wDot rDot φ).1 : ℝ → ℂ) =ᵐ[ouMeasure a]
      (fun x => (forcingFu aDot μDot lamDot ν Pr.E wDot rDot u u' v x : ℂ)) ∧
    ((forcingVec ha Pr ν aDot μDot lamDot wDot rDot φ).2 : ℝ → ℂ) =ᵐ[ouMeasure a]
      (fun x => (forcingFv aDot lamDot ν Pr.E wDot rDot u v v' x : ℂ)) := by
  intro u u' v v'
  let φ1 : ouDomain ha := ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1,
    (Submodule.mem_prod.mp φ.2).1⟩
  let φ2 : ouDomain ha := ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2,
    (Submodule.mem_prod.mp φ.2).2⟩
  obtain ⟨h1_0, h1_d⟩ := ouRep_re_of_star ha φ1 (congrArg Prod.fst hstar)
  obtain ⟨h2_0, h2_d⟩ := ouRep_re_of_star ha φ2 (congrArg Prod.snd hstar)
  have hf1 := mem_formDomain_of_ouDomain ha φ1
  have hf2 := mem_formDomain_of_ouDomain ha φ2
  let hLp := R10.toLpOU a (fun x => (forcingReactDensity ν Pr.E wDot rDot u v x : ℂ))
  have hhLp : (hLp : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => (forcingReactDensity ν Pr.E wDot rDot u v x : ℂ) := by
    show (R10.toLpOU a _ : ℝ → ℂ) =ᵐ[ouMeasure a] _
    rw [R10.toLpOU_eq_of_memLp hB]
    exact hB.coeFn_toLp
  have hpos : ∀ᵐ x ∂(ouMeasure a), 0 < x :=
    (withDensity_absolutelyContinuous _ _) (ae_restrict_mem measurableSet_Ioi)
  have hSE_ae : ((Pr.SE.op hLp : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => ((Pr.E x * wDot x * u x + ν * rDot x * v x : ℝ) : ℂ) := by
    filter_upwards [Pr.SE.op_ae (μ := ouMeasure a) hLp, hhLp, hpos] with x h1 h2 hx
    rw [h1, h2]
    change (√(Pr.E x) : ℂ) * ((forcingReactDensity ν Pr.E wDot rDot u v x : ℝ) : ℂ) = _
    rw [← Complex.ofReal_mul]
    congr 1
    unfold forcingReactDensity
    have hs : √(Pr.E x) ≠ 0 := (Real.sqrt_pos.mpr (hEpos x hx)).ne'
    field_simp [hs]
  constructor
  · change (((forcingOrd ha aDot μDot lamDot φ).1 +
        (R10.burnSource ν Pr hLp).1 : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) =ᵐ[ouMeasure a] _
    rw [R10.burnSource_fst]
    filter_upwards [Lp.coeFn_add (forcingOrd ha aDot μDot lamDot φ).1 (-(Pr.SE.op hLp)),
      Lp.coeFn_neg (Pr.SE.op hLp),
      Lp.coeFn_add ((aDot : ℂ) • (-dilOp ha φ1)) (((μDot - lamDot : ℝ) : ℂ) • (φ1 : Lp ℂ 2 (ouMeasure a))),
      Lp.coeFn_smul (aDot : ℂ) (-dilOp ha φ1), Lp.coeFn_neg (dilOp ha φ1),
      Lp.coeFn_smul ((μDot - lamDot : ℝ) : ℂ) (φ1 : Lp ℂ 2 (ouMeasure a)),
      dilOp_ae ha φ1, (ouRep_spec ha hf1).2.1, hSE_ae, hpos] with
      x c1 c2 c3 c4 c5 c6 cd cr cse hx
    rw [c1, Pi.add_apply, c2, Pi.neg_apply, cse]
    change ((aDot : ℂ) • (-dilOp ha φ1) + ((μDot - lamDot : ℝ) : ℂ) • (φ1 : Lp ℂ 2 (ouMeasure a))) x + _ = _
    rw [c3, Pi.add_apply, c4, Pi.smul_apply, c5, Pi.neg_apply, cd, c6, Pi.smul_apply, cr]
    simp only [smul_eq_mul]
    rw [(h1_0 x hx.le).1, (h1_d x hx).2.1]
    unfold forcingFu
    push_cast; ring
  · change (((forcingOrd ha aDot μDot lamDot φ).2 +
        (R10.burnSource ν Pr hLp).2 : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) =ᵐ[ouMeasure a] _
    rw [R10.burnSource_snd]
    filter_upwards [Lp.coeFn_add (forcingOrd ha aDot μDot lamDot φ).2 (((ν : ℂ)⁻¹) • (Pr.SE.op hLp)),
      Lp.coeFn_smul ((ν : ℂ)⁻¹) (Pr.SE.op hLp),
      Lp.coeFn_sub ((aDot : ℂ) • (-dilOp ha φ2)) ((lamDot : ℂ) • (φ2 : Lp ℂ 2 (ouMeasure a))),
      Lp.coeFn_smul (aDot : ℂ) (-dilOp ha φ2), Lp.coeFn_neg (dilOp ha φ2),
      Lp.coeFn_smul (lamDot : ℂ) (φ2 : Lp ℂ 2 (ouMeasure a)),
      dilOp_ae ha φ2, (ouRep_spec ha hf2).2.1, hSE_ae, hpos] with
      x c1 c2 c3 c4 c5 c6 cd cr cse hx
    rw [c1, Pi.add_apply, c2, Pi.smul_apply, cse]
    change ((aDot : ℂ) • (-dilOp ha φ2) - (lamDot : ℂ) • (φ2 : Lp ℂ 2 (ouMeasure a))) x + _ = _
    rw [c3, Pi.sub_apply, c4, Pi.smul_apply, c5, Pi.neg_apply, cd, c6, Pi.smul_apply, cr]
    simp only [smul_eq_mul]
    rw [(h2_0 x hx.le).1, (h2_d x hx).2.1]
    unfold forcingFv
    have hνc : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν0.ne'
    push_cast; field_simp [hνc]; ring

/-- **Equation `centralenvv4:equation`**: differentiating `(𝓛 - λ) φ = 0` gives
`(λ - 𝓛) W = F = (𝓛̇ - λ̇) φ`, directly via `CentralEnv.diff_eigen_equation`. -/
lemma forcing_eq_diff_eigen {a ν lam lamDot : ℝ} (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Pr : CoupledProfile)
    (φ W : (ouDomain ha).prod (ouDomain ha))
    (Ldotφ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))
    (hdiff : Ldotφ +
        coupledOp ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
          (Pr.Rm (ν := ν) (by linarith)) W -
        lamDot • (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) -
        lam • (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = 0) :
    (lam : ℂ) • (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) -
      coupledOp ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
        (Pr.Rm (ν := ν) (by linarith)) W =
      Ldotφ - (lamDot : ℂ) • (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) := by
  have h := diff_eigen_equation hdiff
  rw [← algebraMap_smul ℂ lam, ← algebraMap_smul ℂ lamDot] at h
  exact h

/-- **Continuity on `[0, ∞)` of `Ė = E ẇ` and `ṙ`** for the constructed family, lifted directly
from Track P's `ProfileC1_11.assemblev3_step8_Linfty_C1`. -/
theorem dot_continuousOn_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ContinuousOn (fun x => exp (asmW K K' β ν (mZero K K' β ν) x) * wDot K K' ν β x) (Ici 0) ∧
      ContinuousOn (fun x => rDot K K' ν β x) (Ici 0) := by
  obtain ⟨β8, h8⟩ := ProfileC1.assemblev3_step8_Linfty_C1 hF
  obtain ⟨β6, h6⟩ := profile_H6_dot hF
  refine ⟨max (β8 + 1) β6, fun β hβ ν hν => ?_⟩
  have hβ8 : β8 < β := lt_of_lt_of_le (by linarith) (le_trans (le_max_left _ _) hβ)
  have hβ6 : β6 ≤ β := le_trans (le_max_right _ _) hβ
  obtain ⟨cE, cR, hER⟩ := h8 ν hν
  have hdE : DifferentiableAt ℝ (ProfileC1.refEBcf K K' ν) β :=
    (cE.contDiffAt (Ici_mem_nhds hβ8)).differentiableAt (by simp)
  have hdR : DifferentiableAt ℝ (ProfileC1.refRBcf K K' ν) β :=
    (cR.contDiffAt (Ici_mem_nhds hβ8)).differentiableAt (by simp)
  let dE : Ici (0 : ℝ) →ᵇ ℝ := deriv (ProfileC1.refEBcf K K' ν) β
  let dR : Ici (0 : ℝ) →ᵇ ℝ := deriv (ProfileC1.refRBcf K K' ν) β
  have hE_eq : ∀ x (hx : 0 ≤ x),
      exp (asmW K K' β ν (mZero K K' β ν) x) * wDot K K' ν β x = β * dE ⟨x, hx⟩ := by
    intro x hx
    let ev : (Ici (0 : ℝ) →ᵇ ℝ) →L[ℝ] ℝ :=
      BoundedContinuousFunction.evalCLM ℝ ⟨x, hx⟩
    have h1 : HasDerivAt (fun t => ev (ProfileC1.refEBcf K K' ν t)) (ev dE) β :=
      ev.hasFDerivAt.comp_hasDerivAt β hdE.hasDerivAt
    have h2 : HasDerivAt (fun t => exp (asmW K K' t ν (mZero K K' t ν) x))
        (exp (asmW K K' β ν (mZero K K' β ν) x) *
          deriv (fun t => asmW K K' t ν (mZero K K' t ν) x) β) β :=
      (h6 β hβ6 ν hν x hx).1.exp
    have hev : (fun t => ev (ProfileC1.refEBcf K K' ν t)) =ᶠ[𝓝 β]
        (fun t => exp (asmW K K' t ν (mZero K K' t ν) x)) := by
      filter_upwards [Ioi_mem_nhds hβ8] with t ht
      exact (hER t (le_of_lt ht) ⟨x, hx⟩).1
    have huniq := (h1.congr_of_eventuallyEq hev.symm).unique h2
    have hdE_eq : dE ⟨x, hx⟩ = exp (asmW K K' β ν (mZero K K' β ν) x) *
        deriv (fun t => asmW K K' t ν (mZero K K' t ν) x) β := huniq
    rw [hdE_eq]; unfold wDot; ring
  have hR_eq : ∀ x (hx : 0 ≤ x), rDot K K' ν β x = β * dR ⟨x, hx⟩ := by
    intro x hx
    let ev : (Ici (0 : ℝ) →ᵇ ℝ) →L[ℝ] ℝ :=
      BoundedContinuousFunction.evalCLM ℝ ⟨x, hx⟩
    have h1 : HasDerivAt (fun t => ev (ProfileC1.refRBcf K K' ν t)) (ev dR) β :=
      ev.hasFDerivAt.comp_hasDerivAt β hdR.hasDerivAt
    have h2 : HasDerivAt (fun t => 1 / ν * exp (asmW K K' t ν (mZero K K' t ν) x) *
          asmF K K' t ν (mZero K K' t ν) x)
        (deriv (fun t => 1 / ν * exp (asmW K K' t ν (mZero K K' t ν) x) *
          asmF K K' t ν (mZero K K' t ν) x) β) β :=
      (h6 β hβ6 ν hν x hx).2.1
    have hev : (fun t => ev (ProfileC1.refRBcf K K' ν t)) =ᶠ[𝓝 β]
        (fun t => 1 / ν * exp (asmW K K' t ν (mZero K K' t ν) x) *
          asmF K K' t ν (mZero K K' t ν) x) := by
      filter_upwards [Ioi_mem_nhds hβ8] with t ht
      exact (hER t (le_of_lt ht) ⟨x, hx⟩).2
    have huniq := (h1.congr_of_eventuallyEq hev.symm).unique h2
    unfold rDot
    rw [← huniq]; rfl
  constructor
  · have hc : ContinuousOn (fun x => β * dE ⟨max x 0, le_max_right x 0⟩) (Ici 0) := by
      have hcont : Continuous (fun x : ℝ => β * dE ⟨max x 0, le_max_right x 0⟩) :=
        continuous_const.mul (dE.continuous.comp (Continuous.subtype_mk (continuous_id.max continuous_const) _))
      exact hcont.continuousOn
    refine hc.congr fun x hx => ?_
    rw [hE_eq x hx]
    congr 2; ext; exact (max_eq_left hx).symm
  · have hc : ContinuousOn (fun x => β * dR ⟨max x 0, le_max_right x 0⟩) (Ici 0) := by
      have hcont : Continuous (fun x : ℝ => β * dR ⟨max x 0, le_max_right x 0⟩) :=
        continuous_const.mul (dR.continuous.comp (Continuous.subtype_mk (continuous_id.max continuous_const) _))
      exact hcont.continuousOn
    refine hc.congr fun x hx => ?_
    rw [hR_eq x hx]
    congr 2; ext; exact (max_eq_left hx).symm

/-- Elementary Gaussian fourth-moment bound `∫_0^∞ gw a x * (1 + x)^4 dx ≤ 48` for `a ≥ 800`. -/
lemma integral_gw_poly4_le {a : ℝ} (ha800 : 800 ≤ a) :
    IntegrableOn (fun x : ℝ => gw a x * (1 + x) ^ 4) (Ioi 0) ∧
    ∫ x in Ioi (0 : ℝ), gw a x * (1 + x) ^ 4 ≤ 48 := by
  have hint_exp : IntegrableOn (fun x : ℝ => 16 * Real.exp 1 * Real.exp (-x)) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).const_mul (16 * Real.exp 1)
  have hpt : ∀ x ∈ Ioi (0 : ℝ), gw a x * (1 + x) ^ 4 ≤ 16 * Real.exp 1 * Real.exp (-x) := by
    intro x hx
    have hx0 : 0 ≤ x := le_of_lt hx
    have h1 : 1 + x ≤ 2 * Real.exp x := by
      have := Real.add_one_le_exp x
      have := Real.exp_pos x
      linarith only [‹x + 1 ≤ Real.exp x›, ‹0 < Real.exp x›]
    have h2 : (1 + x) ^ 4 ≤ 16 * Real.exp (4 * x) := by
      calc (1 + x) ^ 4 ≤ (2 * Real.exp x) ^ 4 := pow_le_pow_left₀ (by linarith only [hx0]) h1 4
        _ = 16 * (Real.exp x) ^ 4 := by ring
        _ = 16 * Real.exp (4 * x) := by rw [← Real.exp_nat_mul]; norm_num
    have h3 : -(a * x ^ 2) / 2 + 4 * x ≤ 1 - x := by
      have ha_sq : 400 * x ^ 2 ≤ a * x ^ 2 / 2 := by nlinarith only [ha800, sq_nonneg x]
      nlinarith only [ha_sq, sq_nonneg (20 * x - 1 / 8)]
    unfold gw
    calc Real.exp (-(a * x ^ 2) / 2) * (1 + x) ^ 4
        ≤ Real.exp (-(a * x ^ 2) / 2) * (16 * Real.exp (4 * x)) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = 16 * Real.exp (-(a * x ^ 2) / 2 + 4 * x) := by rw [Real.exp_add]; ring
      _ ≤ 16 * Real.exp (1 - x) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h3) (by norm_num)
      _ = 16 * Real.exp 1 * Real.exp (-x) := by
          rw [sub_eq_add_neg, Real.exp_add]; ring
  have hint : IntegrableOn (fun x : ℝ => gw a x * (1 + x) ^ 4) (Ioi 0) := by
    refine Integrable.mono' hint_exp ?_ ?_
    · exact ((continuous_gw a).mul (by fun_prop : Continuous fun x : ℝ => (1 + x) ^ 4)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gw_pos a x).le (by positivity))]
      exact hpt x hx
  refine ⟨hint, ?_⟩
  have hmono := setIntegral_mono_on hint hint_exp measurableSet_Ioi hpt
  rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one] at hmono
  have he3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith only [this]
  linarith only [hmono, he3]

/-- MVT bound on `[x, y]` for a function continuous on `[x, y]` and differentiable on `(x, y)`. -/
lemma abs_sub_le_of_deriv_Ioo {f f' : ℝ → ℝ} {x y M : ℝ} (hxy : x ≤ y) (_hM : 0 ≤ M)
    (hfc : ContinuousOn f (Icc x y))
    (hfd : ∀ t ∈ Ioo x y, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Ioo x y, |f' t| ≤ M) :
    |f y - f x| ≤ M * (y - x) := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hfc hfd
    have h1 : f y - f x = f' c * (y - x) := by
      have hne : y - x ≠ 0 := sub_ne_zero.mpr hlt.ne'
      field_simp [hne] at hslope
      linarith only [hslope]
    rw [h1, abs_mul, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact mul_le_mul_of_nonneg_right (hf' c hc) (sub_nonneg.mpr hxy)

end ForcingDefs

/-! ### Section 2: Lemma `centralenvv4:forcing` (per-column core + constructed family) -/

section ForcingCore

/-- Cold region (`[0, x_c]`) bounds for Lemma `centralenvv4:forcing`. -/
private lemma forcing_cold_at
    {a ν μ Ps P_b Cq K_h C_ld N_col N_mode N_nat C_lam aDot μDot lamDot : ℝ} {k_ld : ℕ}
    {E F f f' wD rD u u' v v' : ℝ → ℝ}
    (ha : 0 < a) (ha800 : 800 ≤ a) (hν1 : 1 / 2 ≤ ν) (_hν2 : ν < 1)
    (hDir : DirectHyp a ν μ Ps innerC0 Cq E F f f')
    (hCq0 : 0 ≤ Cq) (hPs1 : 100 ≤ Ps) (hPb0 : 0 < P_b) (hPb_le : P_b ≤ 2 * Ps)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (_hKh20 : 100 ≤ K_h)
    (hCld0 : 0 ≤ C_ld) (hNcol0 : 0 < N_col) (hNmode0 : 0 ≤ N_mode)
    (hNnat0 : 0 ≤ N_nat) (hClam0 : 0 ≤ C_lam)
    (hP_xc_in : xof Ps innerC0 (-(100 * Real.log Ps)) ≤ 1)
    (_hP_xc_pos : 0 < xof Ps innerC0 (-(100 * Real.log Ps)))
    (hP_cold_E : 140000 * (Cq + 1) * Ps ^ (-40 : ℝ) ≤ 1)
    (hE_pos : ∀ x ≥ 0, 0 < E x)
    (hH6_cold : ∀ x, 0 ≤ x → x ≤ 1 →
      |E x * wD x| ≤ 650 * P_b * E x ∧ |ν * rD x| ≤ 33150 * P_b ^ 2 * E x)
    (haDot : |aDot| ≤ 3) (hμDot : |μDot| ≤ 4 * μ)
    (hlamDot : |lamDot| ≤ C_ld * (a + 1) ^ k_ld / Ps)
    (huc : ContinuousOn u (Ici 0)) (hvc : ContinuousOn v (Ici 0))
    (hu_d : ∀ x > 0, HasDerivAt u (u' x) x) (hv_d : ∀ x > 0, HasDerivAt v (v' x) x)
    (hu_xc : |u (xof Ps innerC0 (-(100 * Real.log Ps)))| ≤ N_mode * (a + 1) ^ 22)
    (hv_xc : |v (xof Ps innerC0 (-(100 * Real.log Ps)))| ≤ N_mode * (a + 1) ^ 22)
    (hφ_cold_u' : ∀ x ∈ Icc 0 (xof Ps innerC0 (-(100 * Real.log Ps))),
      Real.exp (-(a * x ^ 2 / (2 * ν))) * |u' x| ≤ N_nat * (a + 1) ^ 35 * μ)
    (hφ_cold_v' : ∀ x ∈ Icc 0 (xof Ps innerC0 (-(100 * Real.log Ps))),
      |v' x| ≤ 120 * (4 * C_lam + 2) * N_col * (a + 1) ^ 24) :
    let x_c := xof Ps innerC0 (-(100 * Real.log Ps))
    let C_cold : ℝ := 3 * 10 ^ 10 * (N_nat + (4 * C_lam + 2) * N_col + N_mode + 1) * (C_ld + 1)
    (∀ x ∈ Icc 0 x_c, |E x * wD x| + |ν * rD x| ≤ 1 ∧
      |forcingReactDensity ν E wD rD u v x| ≤ |u x| + |v x|) ∧
    (∀ x ∈ Icc 0 x_c,
      |u x| + |u' x| + |v x| + |v' x| ≤
        3 * 10 ^ 9 * (N_nat + (4 * C_lam + 2) * N_col + N_mode + 1) * (a + 1) ^ 41 ∧
      |forcingFu aDot μDot lamDot ν E wD rD u u' v x| +
        |forcingFv aDot lamDot ν E wD rD u v v' x| ≤ C_cold * (a + 1) ^ (k_ld + 41) ∧
      |E x * wD x| + |ν * rD x| ≤ 1) := by
  intro x_c C_cold
  let Fu := forcingFu aDot μDot lamDot ν E wD rD u u' v
  let Fv := forcingFv aDot lamDot ν E wD rD u v v'
  have hν0 : 0 < ν := by linarith only [hν1]
  have hPs0 : 0 < Ps := by linarith only [hPs1]
  have hPs1' : 1 ≤ Ps := by linarith only [hPs1]
  have hT1 : (1 : ℝ) ≤ a + 1 := by linarith only [ha800]
  have hνi_le2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith only [hν1]
  have hexp120 : Real.exp (a / 2) ≤ 120 * Ps := by
    have h1 : (1 : ℝ) / 120 ≤ Ps * Real.exp (-(a / 2)) := hDir.hm1.1
    have h3 : Real.exp (a / 2) * Real.exp (-(a / 2)) = 1 := by rw [← Real.exp_add]; simp
    have h4 : (1 / 120) * Real.exp (a / 2) ≤ Ps * (Real.exp (-(a / 2)) * Real.exp (a / 2)) := by
      have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (a / 2)).le
      linarith only [this]
    rw [mul_comm (Real.exp (-(a / 2))), h3, mul_one] at h4
    linarith only [h4]
  have hcold_mult : ∀ x ∈ Icc 0 x_c, |E x * wD x| + |ν * rD x| ≤ 1 ∧
      |forcingReactDensity ν E wD rD u v x| ≤ |u x| + |v x| := by
    intro x hx
    have hx1 : x ≤ 1 := hx.2.trans hP_xc_in
    have hEc : E x ≤ Cq * Ps ^ 2 * Real.exp (-(100 * Real.log Ps)) := hDir.hH4 x hx
    have hexp100 : Real.exp (-(100 * Real.log Ps)) = Ps ^ (-100 : ℝ) := by
      rw [show -(100 * Real.log Ps) = Real.log Ps * (-100 : ℝ) by ring,
        ← Real.rpow_def_of_pos hPs0]
    rw [hexp100] at hEc
    have hEc' : E x ≤ Cq * Ps ^ (-98 : ℝ) := by
      have hpow : Ps ^ (2 : ℕ) * Ps ^ (-100 : ℝ) = Ps ^ (-98 : ℝ) := by
        rw [← Real.rpow_natCast Ps 2, ← Real.rpow_add hPs0]; norm_num
      calc E x ≤ Cq * (Ps ^ 2 * Ps ^ (-100 : ℝ)) := by linarith only [hEc]
        _ = Cq * Ps ^ (-98 : ℝ) := by rw [hpow]
    obtain ⟨hw1, hr1⟩ := hH6_cold x hx.1 hx1
    have hE0 : 0 < E x := hE_pos x hx.1
    have hmult1 : |E x * wD x| + |ν * rD x| ≤ (1300 * Ps + 132600 * Ps ^ 2) * E x := by
      have hPb2 : P_b ^ 2 ≤ 4 * Ps ^ 2 := by nlinarith only [hPb0, hPb_le]
      have h1 : 650 * P_b * E x ≤ 1300 * Ps * E x :=
        mul_le_mul_of_nonneg_right (by linarith only [hPb_le]) hE0.le
      have h2 : 33150 * P_b ^ 2 * E x ≤ 132600 * Ps ^ 2 * E x :=
        mul_le_mul_of_nonneg_right (by linarith only [hPb2]) hE0.le
      linarith only [hw1, hr1, h1, h2]
    have hcoeff : (1300 * Ps + 132600 * Ps ^ 2) * √(E x) ≤ 1 := by
      have hsE : √(E x) ≤ (Cq + 1) * Ps ^ (-49 : ℝ) := by
        have h1 : E x ≤ ((Cq + 1) * Ps ^ (-49 : ℝ)) ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast (Ps ^ (-49 : ℝ)) 2, ← Real.rpow_mul hPs0.le]
          have hexp : (-49 : ℝ) * ((2 : ℕ) : ℝ) = (-98 : ℝ) := by norm_num
          rw [hexp]
          have hC1 : Cq ≤ (Cq + 1) ^ 2 := by nlinarith only [hCq0]
          exact hEc'.trans (mul_le_mul_of_nonneg_right hC1 (Real.rpow_nonneg hPs0.le _))
        calc √(E x) ≤ √(((Cq + 1) * Ps ^ (-49 : ℝ)) ^ 2) := Real.sqrt_le_sqrt h1
          _ = (Cq + 1) * Ps ^ (-49 : ℝ) := Real.sqrt_sq (by positivity)
      have hsum : 1300 * Ps + 132600 * Ps ^ 2 ≤ 140000 * Ps ^ 2 := by nlinarith only [hPs1]
      have hpow : Ps ^ (2 : ℕ) * Ps ^ (-49 : ℝ) = Ps ^ (-47 : ℝ) := by
        rw [← Real.rpow_natCast Ps 2, ← Real.rpow_add hPs0]; norm_num
      have h47 : Ps ^ (-47 : ℝ) ≤ Ps ^ (-40 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hPs1' (by norm_num)
      calc (1300 * Ps + 132600 * Ps ^ 2) * √(E x)
          ≤ (140000 * Ps ^ 2) * ((Cq + 1) * Ps ^ (-49 : ℝ)) :=
            mul_le_mul hsum hsE (Real.sqrt_nonneg _) (by positivity)
        _ = 140000 * (Cq + 1) * (Ps ^ 2 * Ps ^ (-49 : ℝ)) := by ring
        _ = 140000 * (Cq + 1) * Ps ^ (-47 : ℝ) := by rw [hpow]
        _ ≤ 140000 * (Cq + 1) * Ps ^ (-40 : ℝ) := mul_le_mul_of_nonneg_left h47 (by positivity)
        _ ≤ 1 := hP_cold_E
    have hE_le1 : √(E x) ≤ 1 := by
      have : 1 ≤ 1300 * Ps + 132600 * Ps ^ 2 := by nlinarith only [hPs1]
      nlinarith only [this, hcoeff, Real.sqrt_nonneg (E x)]
    have hmult_le1 : |E x * wD x| + |ν * rD x| ≤ 1 := by
      have hsq : E x = √(E x) * √(E x) := (Real.mul_self_sqrt hE0.le).symm
      calc |E x * wD x| + |ν * rD x| ≤ (1300 * Ps + 132600 * Ps ^ 2) * (√(E x) * √(E x)) := by
            rw [← hsq]; exact hmult1
        _ = ((1300 * Ps + 132600 * Ps ^ 2) * √(E x)) * √(E x) := by ring
        _ ≤ 1 * 1 := mul_le_mul hcoeff hE_le1 (Real.sqrt_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    refine ⟨hmult_le1, ?_⟩
    unfold forcingReactDensity
    have hs0 : 0 < √(E x) := Real.sqrt_pos.mpr hE0
    rw [abs_div, abs_of_pos hs0, div_le_iff₀ hs0]
    have htri : |E x * wD x * u x + ν * rD x * v x| ≤
        |E x * wD x| * |u x| + |ν * rD x| * |v x| := by
      calc |E x * wD x * u x + ν * rD x * v x|
          ≤ |E x * wD x * u x| + |ν * rD x * v x| := abs_add_le _ _
        _ = |E x * wD x| * |u x| + |ν * rD x| * |v x| := by
            rw [abs_mul (E x * wD x), abs_mul (ν * rD x)]
    have hE_eq : E x = √(E x) * √(E x) := (Real.mul_self_sqrt hE0.le).symm
    have h1' : |E x * wD x| ≤ √(E x) := by
      have : |E x * wD x| ≤ (1300 * Ps + 132600 * Ps ^ 2) * (√(E x) * √(E x)) := by
        rw [← hE_eq]; linarith only [hmult1, abs_nonneg (ν * rD x)]
      nlinarith only [this, hcoeff, hs0]
    have h2' : |ν * rD x| ≤ √(E x) := by
      have : |ν * rD x| ≤ (1300 * Ps + 132600 * Ps ^ 2) * (√(E x) * √(E x)) := by
        rw [← hE_eq]; linarith only [hmult1, abs_nonneg (E x * wD x)]
      nlinarith only [this, hcoeff, hs0]
    have hm1 := mul_le_mul_of_nonneg_right h1' (abs_nonneg (u x))
    have hm2 := mul_le_mul_of_nonneg_right h2' (abs_nonneg (v x))
    linarith only [htri, hm1, hm2]
  have hcold_all : ∀ x ∈ Icc 0 x_c,
      |u x| + |u' x| + |v x| + |v' x| ≤
        3 * 10 ^ 9 * (N_nat + (4 * C_lam + 2) * N_col + N_mode + 1) * (a + 1) ^ 41 ∧
      |Fu x| + |Fv x| ≤ C_cold * (a + 1) ^ (k_ld + 41) ∧
      |E x * wD x| + |ν * rD x| ≤ 1 := by
    have hμ_inv : Real.exp (a / (2 * ν)) * μ ≤ 144 * 10 ^ 7 * (a + 1) ^ 6 := by
      have h1 : Real.exp (a / (2 * ν)) = (Real.exp (a / 2)) ^ (1 / ν) := by
        rw [← Real.exp_mul]; congr 1; ring
      have h2 : (Real.exp (a / 2)) ^ (1 / ν) ≤ (120 * Ps) ^ (1 / ν) :=
        Real.rpow_le_rpow (Real.exp_pos _).le hexp120 (by positivity)
      have h3 : (120 * Ps) ^ (1 / ν) = (120 : ℝ) ^ (1 / ν) * Ps ^ (1 / ν) :=
        Real.mul_rpow (by norm_num) hPs0.le
      have h4 : (120 : ℝ) ^ (1 / ν) ≤ 14400 := by
        have hνi : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith only [hν1]
        calc (120 : ℝ) ^ (1 / ν) ≤ (120 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hνi
          _ = 14400 := by norm_num
      have h5 : μ ≤ 10 ^ 5 * a ^ 6 * Ps ^ (-(1 / ν)) := hDir.hμ.2
      have h6 : Ps ^ (1 / ν) * Ps ^ (-(1 / ν)) = 1 := by
        rw [← Real.rpow_add hPs0, add_neg_cancel, Real.rpow_zero]
      have ha6 : a ^ 6 ≤ (a + 1) ^ 6 := pow_le_pow_left₀ ha.le (by linarith only) 6
      calc Real.exp (a / (2 * ν)) * μ
          ≤ (14400 * Ps ^ (1 / ν)) * (10 ^ 5 * a ^ 6 * Ps ^ (-(1 / ν))) := by
            apply mul_le_mul _ h5 hμ0.le (by positivity)
            rw [h1]; exact h2.trans (h3.trans_le (mul_le_mul_of_nonneg_right h4 (by positivity)))
        _ = 144 * 10 ^ 7 * a ^ 6 * (Ps ^ (1 / ν) * Ps ^ (-(1 / ν))) := by ring
        _ = 144 * 10 ^ 7 * a ^ 6 := by rw [h6, mul_one]
        _ ≤ 144 * 10 ^ 7 * (a + 1) ^ 6 := mul_le_mul_of_nonneg_left ha6 (by norm_num)
    have hu'_bd : ∀ x ∈ Icc 0 x_c, |u' x| ≤ 144 * 10 ^ 7 * N_nat * (a + 1) ^ 41 := by
      intro x hx
      have hx1 : x ≤ 1 := hx.2.trans hP_xc_in
      have hx2 : x ^ 2 ≤ 1 := by nlinarith only [hx.1, hx1]
      have hexp_le : Real.exp (a * x ^ 2 / (2 * ν)) ≤ Real.exp (a / (2 * ν)) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by nlinarith only [ha, hx2]) (by positivity))
      have h1 := hφ_cold_u' x hx
      have h4 : Real.exp (a * x ^ 2 / (2 * ν)) * Real.exp (-(a * x ^ 2 / (2 * ν))) = 1 := by
        rw [← Real.exp_add]; simp
      have h2 : |u' x| ≤ Real.exp (a * x ^ 2 / (2 * ν)) * (N_nat * (a + 1) ^ 35 * μ) := by
        have h8 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (a * x ^ 2 / (2 * ν))).le
        have h6 : Real.exp (a * x ^ 2 / (2 * ν)) * (Real.exp (-(a * x ^ 2 / (2 * ν))) * |u' x|) = |u' x| := by
          rw [← mul_assoc, h4, one_mul]
        rwa [h6] at h8
      calc |u' x| ≤ Real.exp (a / (2 * ν)) * (N_nat * (a + 1) ^ 35 * μ) :=
            h2.trans (mul_le_mul_of_nonneg_right hexp_le (by positivity))
        _ = N_nat * (a + 1) ^ 35 * (Real.exp (a / (2 * ν)) * μ) := by generalize (a + 1) = T; ring
        _ ≤ N_nat * (a + 1) ^ 35 * (144 * 10 ^ 7 * (a + 1) ^ 6) :=
            mul_le_mul_of_nonneg_left hμ_inv (by positivity)
        _ = 144 * 10 ^ 7 * N_nat * (a + 1) ^ 41 := by generalize (a + 1) = T; ring
    have hv'_bd : ∀ x ∈ Icc 0 x_c, |v' x| ≤ 480 * (4 * C_lam + 2) * N_col * (a + 1) ^ 41 := by
      intro x hx
      have h1 := hφ_cold_v' x hx
      have hp24 : (a + 1) ^ 24 ≤ (a + 1) ^ 41 := pow_le_pow_right₀ hT1 (by norm_num)
      have hpos : 0 ≤ (4 * C_lam + 2) * N_col * (a + 1) ^ 24 := by positivity
      calc |v' x| ≤ 120 * (4 * C_lam + 2) * N_col * (a + 1) ^ 24 := h1
        _ ≤ 480 * (4 * C_lam + 2) * N_col * (a + 1) ^ 24 := by linarith only [hpos]
        _ ≤ 480 * (4 * C_lam + 2) * N_col * (a + 1) ^ 41 :=
            mul_le_mul_of_nonneg_left hp24 (by positivity)
    intro x hx
    have hxc_sub : x_c - x ≤ 1 := by linarith only [hx.1, hP_xc_in]
    have hu_diff : |u x_c - u x| ≤ 144 * 10 ^ 7 * N_nat * (a + 1) ^ 41 := by
      have h1 := abs_sub_le_of_deriv_Ioo hx.2 (by positivity)
        (huc.mono fun t ht => hx.1.trans ht.1)
        (fun t ht => hu_d t (lt_of_le_of_lt hx.1 ht.1))
        (fun t ht => hu'_bd t ⟨hx.1.trans ht.1.le, ht.2.le⟩)
      exact h1.trans (mul_le_of_le_one_right (by positivity) hxc_sub)
    have hv_diff : |v x_c - v x| ≤ 480 * (4 * C_lam + 2) * N_col * (a + 1) ^ 41 := by
      have h1 := abs_sub_le_of_deriv_Ioo hx.2 (by positivity)
        (hvc.mono fun t ht => hx.1.trans ht.1)
        (fun t ht => hv_d t (lt_of_le_of_lt hx.1 ht.1))
        (fun t ht => hv'_bd t ⟨hx.1.trans ht.1.le, ht.2.le⟩)
      exact h1.trans (mul_le_of_le_one_right (by positivity) hxc_sub)
    have hp22 : (a + 1) ^ 22 ≤ (a + 1) ^ 41 := pow_le_pow_right₀ hT1 (by norm_num)
    have hu_x : |u x| ≤ N_mode * (a + 1) ^ 41 + 144 * 10 ^ 7 * N_nat * (a + 1) ^ 41 := by
      have htri : |u x| ≤ |u x_c| + |u x_c - u x| := by
        have := abs_sub (u x_c) (u x_c - u x); simpa [sub_sub_cancel] using this
      have hm : N_mode * (a + 1) ^ 22 ≤ N_mode * (a + 1) ^ 41 :=
        mul_le_mul_of_nonneg_left hp22 hNmode0
      linarith only [htri, hu_xc, hu_diff, hm]
    have hv_x : |v x| ≤ N_mode * (a + 1) ^ 41 + 480 * (4 * C_lam + 2) * N_col * (a + 1) ^ 41 := by
      have htri : |v x| ≤ |v x_c| + |v x_c - v x| := by
        have := abs_sub (v x_c) (v x_c - v x); simpa [sub_sub_cancel] using this
      have hm : N_mode * (a + 1) ^ 22 ≤ N_mode * (a + 1) ^ 41 :=
        mul_le_mul_of_nonneg_left hp22 hNmode0
      linarith only [htri, hv_xc, hv_diff, hm]
    have huv_sum : |u x| + |u' x| + |v x| + |v' x| ≤
        3 * 10 ^ 9 * (N_nat + (4 * C_lam + 2) * N_col + N_mode + 1) * (a + 1) ^ 41 := by
      have h1 := hu'_bd x hx
      have h2 := hv'_bd x hx
      have hT41 : (0 : ℝ) ≤ (a + 1) ^ 41 := by positivity
      have h0 : 0 ≤ (4 * C_lam + 2) * N_col := by positivity
      have hsum_c : 288 * 10 ^ 7 * N_nat + 960 * ((4 * C_lam + 2) * N_col) + 2 * N_mode ≤
          3 * 10 ^ 9 * (N_nat + (4 * C_lam + 2) * N_col + N_mode + 1) := by
        linarith only [hNnat0, h0, hNmode0]
      have hmul := mul_le_mul_of_nonneg_right hsum_c hT41
      have hlhs : |u x| + |u' x| + |v x| + |v' x| ≤
          (288 * 10 ^ 7 * N_nat + 960 * ((4 * C_lam + 2) * N_col) + 2 * N_mode) * (a + 1) ^ 41 := by
        have heq : (288 * 10 ^ 7 * N_nat + 960 * ((4 * C_lam + 2) * N_col) + 2 * N_mode) * (a + 1) ^ 41 =
            2 * (N_mode * (a + 1) ^ 41) + 2 * (144 * 10 ^ 7 * N_nat * (a + 1) ^ 41) +
            2 * (480 * (4 * C_lam + 2) * N_col * (a + 1) ^ 41) := by generalize (a + 1) ^ 41 = T; ring
        linarith only [hu_x, hv_x, h1, h2, heq]
      exact hlhs.trans hmul
    have hm1 := (hcold_mult x hx).1
    have hld_bd : |lamDot| ≤ C_ld * (a + 1) ^ k_ld :=
      hlamDot.trans (div_le_self (by positivity) hPs1')
    have hμd_bd : |μDot| ≤ 4 := hμDot.trans (by linarith only [hμ1])
    have hx1 : |x| ≤ 1 := by rw [abs_of_nonneg hx.1]; exact hx.2.trans hP_xc_in
    have hFu_add_Fv : |Fu x| + |Fv x| ≤ (7 + C_ld * (a + 1) ^ k_ld) * (|u x| + |u' x| + |v x| + |v' x|) := by
      have t1u : |-(aDot * (x * u' x))| ≤ 3 * |u' x| := by
        rw [abs_neg, abs_mul, abs_mul]
        calc |aDot| * (|x| * |u' x|) ≤ 3 * (1 * |u' x|) :=
              mul_le_mul haDot (mul_le_mul_of_nonneg_right hx1 (abs_nonneg _)) (by positivity) (by norm_num)
          _ = 3 * |u' x| := by ring
      have t2u : |(μDot - lamDot) * u x| ≤ (4 + C_ld * (a + 1) ^ k_ld) * |u x| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add hμd_bd hld_bd)) (abs_nonneg _)
      have t3u : |E x * wD x * u x| ≤ 1 * |u x| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (by linarith only [hm1, abs_nonneg (ν * rD x)]) (abs_nonneg _)
      have t4u : |ν * rD x * v x| ≤ 1 * |v x| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (by linarith only [hm1, abs_nonneg (E x * wD x)]) (abs_nonneg _)
      have t1v : |-(aDot * (x * v' x))| ≤ 3 * |v' x| := by
        rw [abs_neg, abs_mul, abs_mul]
        calc |aDot| * (|x| * |v' x|) ≤ 3 * (1 * |v' x|) :=
              mul_le_mul haDot (mul_le_mul_of_nonneg_right hx1 (abs_nonneg _)) (by positivity) (by norm_num)
          _ = 3 * |v' x| := by ring
      have t2v : |lamDot * v x| ≤ (C_ld * (a + 1) ^ k_ld) * |v x| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hld_bd (abs_nonneg _)
      have t3v : |ν⁻¹ * (E x * wD x * u x)| ≤ 2 * |u x| := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hν0), abs_mul]
        have he1 : |E x * wD x| ≤ 1 := by linarith only [hm1, abs_nonneg (ν * rD x)]
        calc ν⁻¹ * (|E x * wD x| * |u x|) ≤ 2 * (1 * |u x|) :=
              mul_le_mul hνi_le2 (mul_le_mul_of_nonneg_right he1 (abs_nonneg _)) (by positivity) (by norm_num)
          _ = 2 * |u x| := by ring
      have t4v : |rD x * v x| ≤ 2 * |v x| := by
        rw [abs_mul]
        have hr1 : |rD x| ≤ 2 := by
          have : ν * |rD x| ≤ 1 := by rw [← abs_of_pos hν0, ← abs_mul]; linarith only [hm1, abs_nonneg (E x * wD x)]
          have h1 := mul_le_mul_of_nonneg_left this (inv_nonneg.mpr hν0.le)
          rw [← mul_assoc, inv_mul_cancel₀ hν0.ne', one_mul, mul_one] at h1
          exact h1.trans hνi_le2
        exact mul_le_mul_of_nonneg_right hr1 (abs_nonneg _)
      have hu1 := abs_sub (-(aDot * (x * u' x)) + (μDot - lamDot) * u x - E x * wD x * u x) (ν * rD x * v x)
      have hu2 := abs_sub (-(aDot * (x * u' x)) + (μDot - lamDot) * u x) (E x * wD x * u x)
      have hu3 := abs_add_le (-(aDot * (x * u' x))) ((μDot - lamDot) * u x)
      have hv1 := abs_add_le (-(aDot * (x * v' x)) - lamDot * v x + ν⁻¹ * (E x * wD x * u x)) (rD x * v x)
      have hv2 := abs_add_le (-(aDot * (x * v' x)) - lamDot * v x) (ν⁻¹ * (E x * wD x * u x))
      have hv3 := abs_sub (-(aDot * (x * v' x))) (lamDot * v x)
      have hFu_le : |Fu x| ≤ 3 * |u' x| + (5 + C_ld * (a + 1) ^ k_ld) * |u x| + 1 * |v x| := by
        unfold Fu forcingFu
        linarith only [hu1, hu2, hu3, t1u, t2u, t3u, t4u]
      have hFv_le : |Fv x| ≤ 3 * |v' x| + 2 * |u x| + (2 + C_ld * (a + 1) ^ k_ld) * |v x| := by
        unfold Fv forcingFv
        linarith only [hv1, hv2, hv3, t1v, t2v, t3v, t4v]
      have hC0 : 0 ≤ C_ld * (a + 1) ^ k_ld := by positivity
      have hp1 : 0 ≤ C_ld * (a + 1) ^ k_ld * |u' x| := mul_nonneg hC0 (abs_nonneg _)
      have hp2 : 0 ≤ C_ld * (a + 1) ^ k_ld * |v' x| := mul_nonneg hC0 (abs_nonneg _)
      have heq : (7 + C_ld * (a + 1) ^ k_ld) * (|u x| + |u' x| + |v x| + |v' x|) =
          (7 + C_ld * (a + 1) ^ k_ld) * |u x| + (7 + C_ld * (a + 1) ^ k_ld) * |u' x| +
          (7 + C_ld * (a + 1) ^ k_ld) * |v x| + (7 + C_ld * (a + 1) ^ k_ld) * |v' x| := by ring
      have heq2 : (7 + C_ld * (a + 1) ^ k_ld) * |u' x| = 7 * |u' x| + C_ld * (a + 1) ^ k_ld * |u' x| := by ring
      have heq3 : (7 + C_ld * (a + 1) ^ k_ld) * |v' x| = 7 * |v' x| + C_ld * (a + 1) ^ k_ld * |v' x| := by ring
      have heq4 : (7 + C_ld * (a + 1) ^ k_ld) * |u x| = (5 + C_ld * (a + 1) ^ k_ld) * |u x| + 2 * |u x| := by ring
      have heq5 : (7 + C_ld * (a + 1) ^ k_ld) * |v x| = (2 + C_ld * (a + 1) ^ k_ld) * |v x| + 5 * |v x| := by ring
      linarith only [hFu_le, hFv_le, hp1, hp2, heq, heq2, heq3, heq4, heq5,
        abs_nonneg (u x), abs_nonneg (u' x), abs_nonneg (v x), abs_nonneg (v' x)]
    have hF_cold : |Fu x| + |Fv x| ≤ C_cold * (a + 1) ^ (k_ld + 41) := by
      have hcoeff : 7 + C_ld * (a + 1) ^ k_ld ≤ 10 * (C_ld + 1) * (a + 1) ^ k_ld := by
        have hk : (1 : ℝ) ≤ (a + 1) ^ k_ld := one_le_pow₀ hT1
        nlinarith only [hk, hCld0]
      calc |Fu x| + |Fv x|
          ≤ (10 * (C_ld + 1) * (a + 1) ^ k_ld) *
              (3 * 10 ^ 9 * (N_nat + (4 * C_lam + 2) * N_col + N_mode + 1) * (a + 1) ^ 41) :=
            hFu_add_Fv.trans (mul_le_mul hcoeff huv_sum (by positivity) (by positivity))
        _ = C_cold * (a + 1) ^ (k_ld + 41) := by simp only [C_cold]; generalize (a + 1) = T; ring
    exact ⟨huv_sum, hF_cold, hm1⟩
  exact ⟨hcold_mult, hcold_all⟩

set_option maxHeartbeats 600000 in
/-- Strip region (`I_{K_h}`) bounds for Lemma `centralenvv4:forcing`. -/
private lemma forcing_strip_at
    {a ν μ Ps P_b Cq K_h C_ld N_mode C_cold aDot μDot lamDot : ℝ} {k_ld : ℕ}
    {E F f f' wD rD u u' v v' : ℝ → ℝ}
    (ha800 : 800 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hDir : DirectHyp a ν μ Ps innerC0 Cq E F f f')
    (hPs1 : 100 ≤ Ps) (hPb0 : 0 < P_b) (hPb_le : P_b ≤ 2 * Ps)
    (hμ1 : μ ≤ 1) (hKh20 : 100 ≤ K_h)
    (hCld0 : 0 ≤ C_ld) (hNmode0 : 0 ≤ N_mode) (hCcold0 : 0 ≤ C_cold)
    (hP_xc_pos : 0 < xof Ps innerC0 (-(100 * Real.log Ps)))
    (hP_Kh_half : K_h * Real.log Ps + 2 ≤ Ps / 2)
    (hlogPs_le : Real.log Ps ≤ a + 1)
    (hP_Cq_thr : Cq * a ^ 6 ≤ Ps)
    (hE_pos : ∀ x ≥ 0, 0 < E x)
    (hH6_strip : ∀ x ≥ 0, ∀ Y : ℝ, |innerC0 + P_b * (x - 1)| ≤ Y →
      |wD x| * (1 / ν * E x * f x) + |rD x| ≤ 10400 * (1 + Y) * (1 / ν * E x * f x))
    (haDot : |aDot| ≤ 3) (hμDot : |μDot| ≤ 4 * μ)
    (hlamDot : |lamDot| ≤ C_ld * (a + 1) ^ k_ld / Ps)
    (hφ_modes : ∀ η : ℝ, |η| ≤ K_h * Real.log Ps →
      |u (xof Ps innerC0 η)| + |v (xof Ps innerC0 η)| +
      |u' (xof Ps innerC0 η)| / Ps + |v' (xof Ps innerC0 η)| / Ps ≤ N_mode * (a + 1) ^ 22)
    (hcold_F : ∀ x ∈ Icc 0 (xof Ps innerC0 (-(100 * Real.log Ps))),
      |forcingFu aDot μDot lamDot ν E wD rD u u' v x| +
        |forcingFv aDot lamDot ν E wD rD u v v' x| ≤ C_cold * (a + 1) ^ (k_ld + 41)) :
    let x_c := xof Ps innerC0 (-(100 * Real.log Ps))
    let x_h := xof Ps innerC0 (K_h * Real.log Ps)
    let C_str : ℝ := C_cold + 4 * 10 ^ 7 * (K_h + 1) ^ 2 * (N_mode + 1) * (C_ld + 1)
    (∀ x ∈ Icc x_c x_h,
      |wD x| ≤ 42000 * (K_h + 1) * (a + 1) ∧
      |ν * rD x| ≤ 42000 * (K_h + 1) * (a + 1) * (E x * f x) ∧
      |forcingReactDensity ν E wD rD u v x| ≤
        9 * 10 ^ 6 * (K_h + 1) * N_mode * (a + 1) ^ 24 * √(E x)) ∧
    (∀ η : ℝ, |η| ≤ K_h * Real.log Ps →
      |forcingFu aDot μDot lamDot ν E wD rD u u' v (xof Ps innerC0 η)| +
        |forcingFv aDot lamDot ν E wD rD u v v' (xof Ps innerC0 η)| ≤
          C_str * (a + 1) ^ (k_ld + 41) * Ps ^ 2) := by
  intro x_c x_h C_str
  let Fu := forcingFu aDot μDot lamDot ν E wD rD u u' v
  let Fv := forcingFv aDot lamDot ν E wD rD u v v'
  have hν0 : 0 < ν := by linarith only [hν1]
  have hPs0 : 0 < Ps := by linarith only [hPs1]
  have hPs1' : 1 ≤ Ps := by linarith only [hPs1]
  have hlog0 : 0 ≤ Real.log Ps := Real.log_nonneg hPs1'
  have hT1 : (1 : ℝ) ≤ a + 1 := by linarith only [ha800]
  have hKh0 : (0 : ℝ) ≤ K_h := by linarith only [hKh20]
  have hνi_le2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith only [hν1]
  have hE_half : ∀ x ≥ 0, E x ≤ Ps ^ 2 / 2 := fun x hx => by
    have h1 := (hDir.hE x hx).2
    nlinarith only [h1, hν2, sq_nonneg Ps]
  have hc0_le2 : |innerC0| ≤ 2 := by
    have := innerC0_bounds
    exact abs_le.mpr ⟨by linarith only [this.1], by linarith only [this.2]⟩
  have hxof_bounds : ∀ η : ℝ, |η| ≤ K_h * Real.log Ps →
      1 / 2 ≤ xof Ps innerC0 η ∧ xof Ps innerC0 η ≤ 3 / 2 := by
    intro η hη
    have hsub : |η - innerC0| ≤ Ps / 2 := by
      have := abs_sub η innerC0
      linarith only [this, hη, hc0_le2, hP_Kh_half]
    have h1 := abs_le.mp hsub
    unfold xof
    constructor
    · have : -(1 / 2 : ℝ) ≤ (η - innerC0) / Ps := by rw [le_div_iff₀ hPs0]; linarith only [h1.1]
      linarith only [this]
    · have : (η - innerC0) / Ps ≤ 1 / 2 := by rw [div_le_iff₀ hPs0]; linarith only [h1.2]
      linarith only [this]
  have hP_xh_le2 : xof Ps innerC0 (K_h * Real.log Ps) ≤ 2 := by
    have h := (hxof_bounds (K_h * Real.log Ps) (by rw [abs_of_nonneg (by positivity)])).2
    linarith only [h]
  have hstrip_f_le : ∀ x ∈ Icc x_c x_h, f x ≤ 202 * (a + 1) := by
    intro x hx
    have hx0 : 0 ≤ x := hP_xc_pos.le.trans hx.1
    let η := innerC0 + Ps * (x - 1)
    have hxη : xof Ps innerC0 η = x := by unfold xof η; field_simp [hPs0.ne']; ring
    have hη_lo : -(100 * Real.log Ps) ≤ η := by
      have h1 : (-(100 * Real.log Ps) - innerC0) / Ps ≤ x - 1 := by
        have := hx.1; unfold x_c xof at this; linarith only [this]
      have h2 := (div_le_iff₀ hPs0).mp h1
      dsimp only [η]; linarith only [h2]
    by_cases h20 : 20 ≤ η
    · have hf23 := hDir.hH3iii x h20 (hx.2.trans hP_xh_le2)
      have hexp1 : Real.exp (-((η - 20) / 50)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith only [h20])
      calc f x ≤ 23 * 1 := hf23.trans (mul_le_mul_of_nonneg_left hexp1 (by norm_num))
        _ ≤ 202 * (a + 1) := by linarith only [ha800]
    · push Not at h20
      have hη100 : |η| ≤ 100 * Real.log Ps := by
        refine abs_le.mpr ⟨hη_lo, ?_⟩
        have hlog1 : 1 ≤ Real.log Ps := by
          rw [Real.le_log_iff_exp_le hPs0]
          have := Real.exp_one_lt_d9; linarith only [this, hPs1]
        linarith only [h20, hlog1]
      have h2 := hDir.hH2 η hη100
      have hη_x : 1 + (η - innerC0) / Ps = x := hxη
      rw [hη_x] at h2
      have hf_diff : |f x - innerTheta η| ≤ 1 + |η| := by
        have hCq1 : Cq * a ^ 6 / Ps ≤ 1 := (div_le_one hPs0).mpr hP_Cq_thr
        have h3 : |f x - innerTheta η| ≤ Cq * a ^ 6 / Ps * (1 + |η|) :=
          le_trans (le_add_of_nonneg_left (abs_nonneg _)) h2
        exact h3.trans (mul_le_of_le_one_left (by positivity) hCq1)
      have hth := innerTheta_le_one_add_abs η
      have hη_a : |η| ≤ 100 * (a + 1) := hη100.trans (by linarith only [hlogPs_le])
      linarith only [le_abs_self (f x - innerTheta η), hf_diff, hth, hη_a, ha800]
  have hstrip_mult : ∀ x ∈ Icc x_c x_h,
      |wD x| ≤ 42000 * (K_h + 1) * (a + 1) ∧
      |ν * rD x| ≤ 42000 * (K_h + 1) * (a + 1) * (E x * f x) ∧
      |forcingReactDensity ν E wD rD u v x| ≤
        9 * 10 ^ 6 * (K_h + 1) * N_mode * (a + 1) ^ 24 * √(E x) := by
    intro x hx
    have hx0 : 0 ≤ x := hP_xc_pos.le.trans hx.1
    let η := innerC0 + Ps * (x - 1)
    have hη_lo : -(K_h * Real.log Ps) ≤ η := by
      have h1 : (-(100 * Real.log Ps) - innerC0) / Ps ≤ x - 1 := by
        have := hx.1; unfold x_c xof at this; linarith only [this]
      have h2 := (div_le_iff₀ hPs0).mp h1
      have h3 : 100 * Real.log Ps ≤ K_h * Real.log Ps := mul_le_mul_of_nonneg_right hKh20 hlog0
      dsimp only [η]; linarith only [h2, h3]
    have hη_hi : η ≤ K_h * Real.log Ps := by
      have h1 : x - 1 ≤ (K_h * Real.log Ps - innerC0) / Ps := by
        have := hx.2; unfold x_h xof at this; linarith only [this]
      have h2 := (le_div_iff₀ hPs0).mp h1
      dsimp only [η]; linarith only [h2]
    have hη_abs : |η| ≤ K_h * Real.log Ps := abs_le.mpr ⟨hη_lo, hη_hi⟩
    have hY_bd : |innerC0 + P_b * (x - 1)| ≤ 3 * (K_h + 1) * (a + 1) := by
      have hxm1 : |x - 1| = |η - innerC0| / Ps := by
        have he : x - 1 = (η - innerC0) / Ps := by dsimp only [η]; field_simp [hPs0.ne']; ring
        rw [he, abs_div, abs_of_pos hPs0]
      have h1 : |η - innerC0| ≤ K_h * (a + 1) + 2 := by
        have := abs_sub η innerC0
        have hm : K_h * Real.log Ps ≤ K_h * (a + 1) := mul_le_mul_of_nonneg_left hlogPs_le hKh0
        linarith only [this, hη_abs, hc0_le2, hm]
      have h2 : P_b * |x - 1| ≤ 2 * (K_h * (a + 1) + 2) := by
        rw [hxm1]
        calc P_b * (|η - innerC0| / Ps) = (P_b / Ps) * |η - innerC0| := by ring
          _ ≤ 2 * (K_h * (a + 1) + 2) :=
              mul_le_mul ((div_le_iff₀ hPs0).mpr hPb_le) h1 (abs_nonneg _) (by norm_num)
      have h3 := abs_add_le innerC0 (P_b * (x - 1))
      rw [abs_mul, abs_of_pos hPb0] at h3
      nlinarith only [h3, hc0_le2, h2, ha800, hKh0]
    have h6 := hH6_strip x hx0 (3 * (K_h + 1) * (a + 1)) hY_bd
    have hC42 : 10400 * (1 + 3 * (K_h + 1) * (a + 1)) ≤ 42000 * (K_h + 1) * (a + 1) := by
      have h1 : (1 : ℝ) ≤ (K_h + 1) * (a + 1) := by nlinarith only [hKh20, ha800]
      nlinarith only [h1]
    have hE0 : 0 < E x := hE_pos x hx0
    have hf0 : 0 < f x := (hDir.henv x hx0).1
    have hr0 : 0 < 1 / ν * E x * f x := by positivity
    have h6' : |wD x| * (1 / ν * E x * f x) + |rD x| ≤
        42000 * (K_h + 1) * (a + 1) * (1 / ν * E x * f x) :=
      h6.trans (mul_le_mul_of_nonneg_right hC42 hr0.le)
    have hwD_le : |wD x| ≤ 42000 * (K_h + 1) * (a + 1) := by
      have h1 : |wD x| * (1 / ν * E x * f x) ≤ 42000 * (K_h + 1) * (a + 1) * (1 / ν * E x * f x) := by
        linarith only [h6', abs_nonneg (rD x)]
      exact le_of_mul_le_mul_right h1 hr0
    have hrD_le : |ν * rD x| ≤ 42000 * (K_h + 1) * (a + 1) * (E x * f x) := by
      have h1 : |rD x| ≤ 42000 * (K_h + 1) * (a + 1) * (1 / ν * E x * f x) := by
        linarith only [h6', mul_nonneg (abs_nonneg (wD x)) hr0.le]
      rw [abs_mul, abs_of_pos hν0]
      have h2 := mul_le_mul_of_nonneg_left h1 hν0.le
      have he : ν * (42000 * (K_h + 1) * (a + 1) * (1 / ν * E x * f x)) =
          42000 * (K_h + 1) * (a + 1) * (E x * f x) := by field_simp [hν0.ne']
      linarith only [h2, he]
    refine ⟨hwD_le, hrD_le, ?_⟩
    have hxη : xof Ps innerC0 η = x := by unfold xof η; field_simp [hPs0.ne']; ring
    have hmv := hφ_modes η hη_abs
    rw [hxη] at hmv
    have huv_le : |u x| + |v x| ≤ N_mode * (a + 1) ^ 22 := by
      linarith only [hmv, div_nonneg (abs_nonneg (u' x)) hPs0.le, div_nonneg (abs_nonneg (v' x)) hPs0.le]
    have hpt := hY_strip_point (yu := u x) (yv := v x) hE0 hf0 hν0 h6'
    have hf_le := hstrip_f_le x hx
    have hsE0 : 0 ≤ √(E x) := Real.sqrt_nonneg _
    have h1 : 42000 * (K_h + 1) * (a + 1) * √(E x) * |u x| +
        42000 * (K_h + 1) * (a + 1) * f x * √(E x) * |v x| ≤
        42000 * (K_h + 1) * (a + 1) * (202 * (a + 1)) * √(E x) * (|u x| + |v x|) := by
      have h202 : (1 : ℝ) ≤ 202 * (a + 1) := by linarith only [ha800]
      have ha_t : 42000 * (K_h + 1) * (a + 1) * √(E x) * |u x| ≤
          42000 * (K_h + 1) * (a + 1) * (202 * (a + 1)) * √(E x) * |u x| := by
        have hpos : 0 ≤ 42000 * (K_h + 1) * (a + 1) * √(E x) * |u x| := by positivity
        nlinarith only [h202, hpos]
      have hb_t : 42000 * (K_h + 1) * (a + 1) * f x * √(E x) * |v x| ≤
          42000 * (K_h + 1) * (a + 1) * (202 * (a + 1)) * √(E x) * |v x| := by
        have hpos : 0 ≤ 42000 * (K_h + 1) * (a + 1) * √(E x) * |v x| := by positivity
        have := mul_le_mul_of_nonneg_right hf_le hpos
        linarith only [this]
      linarith only [ha_t, hb_t]
    have h2 : 42000 * (K_h + 1) * (a + 1) * (202 * (a + 1)) * √(E x) * (|u x| + |v x|) ≤
        9 * 10 ^ 6 * (K_h + 1) * N_mode * (a + 1) ^ 24 * √(E x) := by
      calc 42000 * (K_h + 1) * (a + 1) * (202 * (a + 1)) * √(E x) * (|u x| + |v x|)
          ≤ 42000 * (K_h + 1) * (a + 1) * (202 * (a + 1)) * √(E x) * (N_mode * (a + 1) ^ 22) :=
            mul_le_mul_of_nonneg_left huv_le (by positivity)
        _ = 8484000 * (K_h + 1) * N_mode * (a + 1) ^ 24 * √(E x) := by generalize (a + 1) = T; ring
        _ ≤ 9 * 10 ^ 6 * (K_h + 1) * N_mode * (a + 1) ^ 24 * √(E x) := by
            have hpos : 0 ≤ (K_h + 1) * N_mode * (a + 1) ^ 24 * √(E x) := by positivity
            linarith only [hpos]
    exact hpt.trans (h1.trans h2)
  have hstrip_F : ∀ η : ℝ, |η| ≤ K_h * Real.log Ps →
      |Fu (xof Ps innerC0 η)| + |Fv (xof Ps innerC0 η)| ≤
        C_str * (a + 1) ^ (k_ld + 41) * Ps ^ 2 := by
    intro η hη
    let x := xof Ps innerC0 η
    obtain ⟨hx_lo, hx_hi⟩ := hxof_bounds η hη
    have hx_pos : 0 < x := by linarith only [hx_lo]
    have hx_le_xh : x ≤ x_h := by
      unfold x x_h xof
      have := (abs_le.mp hη).2
      linarith only [div_le_div_of_nonneg_right (show η - innerC0 ≤ K_h * Real.log Ps - innerC0 by linarith only [this]) hPs0.le]
    by_cases hxc : x ≤ x_c
    · have hc := hcold_F x ⟨hx_pos.le, hxc⟩
      have hPs2 : (1 : ℝ) ≤ Ps ^ 2 := one_le_pow₀ hPs1'
      have hCc : C_cold ≤ C_str := le_add_of_nonneg_right (by positivity)
      have hCs0 : 0 ≤ C_str := hCcold0.trans hCc
      calc |Fu x| + |Fv x| ≤ C_cold * (a + 1) ^ (k_ld + 41) := hc
        _ ≤ C_str * (a + 1) ^ (k_ld + 41) := mul_le_mul_of_nonneg_right hCc (by positivity)
        _ ≤ C_str * (a + 1) ^ (k_ld + 41) * Ps ^ 2 :=
            le_mul_of_one_le_right (mul_nonneg hCs0 (by positivity)) hPs2
    · push Not at hxc
      have hx_mem : x ∈ Icc x_c x_h := ⟨hxc.le, hx_le_xh⟩
      obtain ⟨hwD_le, hrD_le, _⟩ := hstrip_mult x hx_mem
      have hf_le := hstrip_f_le x hx_mem
      have hE_le := hE_half x hx_pos.le
      have hE0 := (hE_pos x hx_pos.le).le
      have hf0 := (hDir.henv x hx_pos.le).1.le
      have hmv := hφ_modes η hη
      have hu_m : |u x| ≤ N_mode * (a + 1) ^ 22 := by
        linarith only [hmv, abs_nonneg (v x), div_nonneg (abs_nonneg (u' x)) hPs0.le,
          div_nonneg (abs_nonneg (v' x)) hPs0.le]
      have hv_m : |v x| ≤ N_mode * (a + 1) ^ 22 := by
        linarith only [hmv, abs_nonneg (u x), div_nonneg (abs_nonneg (u' x)) hPs0.le,
          div_nonneg (abs_nonneg (v' x)) hPs0.le]
      have hu'_m : |u' x| ≤ N_mode * (a + 1) ^ 22 * Ps := by
        have h1 : |u' x| / Ps ≤ N_mode * (a + 1) ^ 22 := by
          linarith only [hmv, abs_nonneg (u x), abs_nonneg (v x), div_nonneg (abs_nonneg (v' x)) hPs0.le]
        rwa [div_le_iff₀ hPs0] at h1
      have hv'_m : |v' x| ≤ N_mode * (a + 1) ^ 22 * Ps := by
        have h1 : |v' x| / Ps ≤ N_mode * (a + 1) ^ 22 := by
          linarith only [hmv, abs_nonneg (u x), abs_nonneg (v x), div_nonneg (abs_nonneg (u' x)) hPs0.le]
        rwa [div_le_iff₀ hPs0] at h1
      have hEwD_bd : |E x * wD x| ≤ 21000 * (K_h + 1) * (a + 1) * Ps ^ 2 := by
        rw [abs_mul, abs_of_nonneg hE0]
        calc E x * |wD x| ≤ (Ps ^ 2 / 2) * (42000 * (K_h + 1) * (a + 1)) :=
              mul_le_mul hE_le hwD_le (abs_nonneg _) (by positivity)
          _ = 21000 * (K_h + 1) * (a + 1) * Ps ^ 2 := by ring
      have hνrD_bd : |ν * rD x| ≤ 4300000 * (K_h + 1) * (a + 1) ^ 2 * Ps ^ 2 := by
        have hEf : E x * f x ≤ (Ps ^ 2 / 2) * (202 * (a + 1)) :=
          mul_le_mul hE_le hf_le hf0 (by positivity)
        calc |ν * rD x| ≤ 42000 * (K_h + 1) * (a + 1) * (E x * f x) := hrD_le
          _ ≤ 42000 * (K_h + 1) * (a + 1) * ((Ps ^ 2 / 2) * (202 * (a + 1))) :=
              mul_le_mul_of_nonneg_left hEf (by positivity)
          _ = 4242000 * (K_h + 1) * (a + 1) ^ 2 * Ps ^ 2 := by ring
          _ ≤ 4300000 * (K_h + 1) * (a + 1) ^ 2 * Ps ^ 2 := by
              have : 0 ≤ (K_h + 1) * (a + 1) ^ 2 * Ps ^ 2 := by positivity
              linarith only [this]
      have hrD_bd : |rD x| ≤ 8600000 * (K_h + 1) * (a + 1) ^ 2 * Ps ^ 2 := by
        have h1 : ν * |rD x| ≤ 4300000 * (K_h + 1) * (a + 1) ^ 2 * Ps ^ 2 := by
          rw [← abs_of_pos hν0, ← abs_mul]; exact hνrD_bd
        have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hν0.le)
        rw [← mul_assoc, inv_mul_cancel₀ hν0.ne', one_mul] at h2
        calc |rD x| ≤ ν⁻¹ * (4300000 * (K_h + 1) * (a + 1) ^ 2 * Ps ^ 2) := h2
          _ ≤ 2 * (4300000 * (K_h + 1) * (a + 1) ^ 2 * Ps ^ 2) :=
              mul_le_mul_of_nonneg_right hνi_le2 (by positivity)
          _ = 8600000 * (K_h + 1) * (a + 1) ^ 2 * Ps ^ 2 := by ring
      have hld_bd : |lamDot| ≤ C_ld * (a + 1) ^ k_ld := hlamDot.trans (div_le_self (by positivity) hPs1')
      have hμd_bd : |μDot| ≤ 4 := hμDot.trans (by linarith only [hμ1])
      have hPs_le2 : Ps ≤ Ps ^ 2 := by nlinarith only [hPs1]
      have h1_le2 : (1 : ℝ) ≤ Ps ^ 2 := one_le_pow₀ hPs1'
      have hT24 : (a + 1) ^ 24 ≤ (a + 1) ^ (k_ld + 41) := pow_le_pow_right₀ hT1 (by omega)
      have hT23 : (a + 1) ^ 23 ≤ (a + 1) ^ (k_ld + 41) := pow_le_pow_right₀ hT1 (by omega)
      have hT22 : (a + 1) ^ 22 ≤ (a + 1) ^ (k_ld + 41) := pow_le_pow_right₀ hT1 (by omega)
      have hTk22 : (a + 1) ^ k_ld * (a + 1) ^ 22 ≤ (a + 1) ^ (k_ld + 41) := by
        rw [← pow_add]; exact pow_le_pow_right₀ hT1 (by omega)
      have hKh_sq : K_h + 1 ≤ (K_h + 1) ^ 2 := by nlinarith only [hKh20]
      have hM_big : 0 ≤ (K_h + 1) ^ 2 * (N_mode + 1) * (C_ld + 1) * (a + 1) ^ (k_ld + 41) * Ps ^ 2 := by
        positivity
      -- Bound every piece of `|Fu x| + |Fv x|`
      have t1u : |-(aDot * (x * u' x))| ≤ 5 * N_mode * (a + 1) ^ 22 * Ps ^ 2 := by
        rw [abs_neg, abs_mul, abs_mul, abs_of_pos hx_pos]
        calc |aDot| * (x * |u' x|) ≤ 3 * ((3 / 2) * (N_mode * (a + 1) ^ 22 * Ps)) :=
              mul_le_mul haDot (mul_le_mul hx_hi hu'_m (abs_nonneg _) (by norm_num)) (by positivity) (by norm_num)
          _ ≤ 5 * (N_mode * (a + 1) ^ 22 * Ps ^ 2) := by
              have : 0 ≤ N_mode * (a + 1) ^ 22 := by positivity
              nlinarith only [this, hPs_le2, hPs0]
          _ = 5 * N_mode * (a + 1) ^ 22 * Ps ^ 2 := by generalize (a + 1) = T; ring
      have t1v : |-(aDot * (x * v' x))| ≤ 5 * N_mode * (a + 1) ^ 22 * Ps ^ 2 := by
        rw [abs_neg, abs_mul, abs_mul, abs_of_pos hx_pos]
        calc |aDot| * (x * |v' x|) ≤ 3 * ((3 / 2) * (N_mode * (a + 1) ^ 22 * Ps)) :=
              mul_le_mul haDot (mul_le_mul hx_hi hv'_m (abs_nonneg _) (by norm_num)) (by positivity) (by norm_num)
          _ ≤ 5 * (N_mode * (a + 1) ^ 22 * Ps ^ 2) := by
              have : 0 ≤ N_mode * (a + 1) ^ 22 := by positivity
              nlinarith only [this, hPs_le2, hPs0]
          _ = 5 * N_mode * (a + 1) ^ 22 * Ps ^ 2 := by generalize (a + 1) = T; ring
      have t2u : |(μDot - lamDot) * u x| ≤ (4 + C_ld * (a + 1) ^ k_ld) * N_mode * (a + 1) ^ 22 * Ps ^ 2 := by
        rw [abs_mul]
        have h1 : |μDot - lamDot| * |u x| ≤ (4 + C_ld * (a + 1) ^ k_ld) * (N_mode * (a + 1) ^ 22) :=
          mul_le_mul ((abs_sub _ _).trans (add_le_add hμd_bd hld_bd)) hu_m (abs_nonneg _) (by positivity)
        have h2 := le_mul_of_one_le_right (by positivity : 0 ≤ (4 + C_ld * (a + 1) ^ k_ld) * (N_mode * (a + 1) ^ 22)) h1_le2
        linarith only [h1, h2]
      have t2v : |lamDot * v x| ≤ (C_ld * (a + 1) ^ k_ld) * N_mode * (a + 1) ^ 22 * Ps ^ 2 := by
        rw [abs_mul]
        have h1 : |lamDot| * |v x| ≤ (C_ld * (a + 1) ^ k_ld) * (N_mode * (a + 1) ^ 22) :=
          mul_le_mul hld_bd hv_m (abs_nonneg _) (by positivity)
        have h2 := le_mul_of_one_le_right (by positivity : 0 ≤ (C_ld * (a + 1) ^ k_ld) * (N_mode * (a + 1) ^ 22)) h1_le2
        linarith only [h1, h2]
      have t3u : |E x * wD x * u x| ≤ 21000 * (K_h + 1) * N_mode * (a + 1) ^ 23 * Ps ^ 2 := by
        rw [abs_mul]
        calc |E x * wD x| * |u x|
            ≤ (21000 * (K_h + 1) * (a + 1) * Ps ^ 2) * (N_mode * (a + 1) ^ 22) :=
              mul_le_mul hEwD_bd hu_m (abs_nonneg _) (by positivity)
          _ = 21000 * (K_h + 1) * N_mode * (a + 1) ^ 23 * Ps ^ 2 := by generalize (a + 1) = T; ring
      have t3v : |ν⁻¹ * (E x * wD x * u x)| ≤ 42000 * (K_h + 1) * N_mode * (a + 1) ^ 23 * Ps ^ 2 := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hν0)]
        calc ν⁻¹ * |E x * wD x * u x| ≤ 2 * (21000 * (K_h + 1) * N_mode * (a + 1) ^ 23 * Ps ^ 2) :=
              mul_le_mul hνi_le2 t3u (abs_nonneg _) (by norm_num)
          _ = 42000 * (K_h + 1) * N_mode * (a + 1) ^ 23 * Ps ^ 2 := by generalize (a + 1) = T; ring
      have t4u : |ν * rD x * v x| ≤ 4300000 * (K_h + 1) * N_mode * (a + 1) ^ 24 * Ps ^ 2 := by
        rw [abs_mul]
        calc |ν * rD x| * |v x|
            ≤ (4300000 * (K_h + 1) * (a + 1) ^ 2 * Ps ^ 2) * (N_mode * (a + 1) ^ 22) :=
              mul_le_mul hνrD_bd hv_m (abs_nonneg _) (by positivity)
          _ = 4300000 * (K_h + 1) * N_mode * (a + 1) ^ 24 * Ps ^ 2 := by generalize (a + 1) = T; ring
      have t4v : |rD x * v x| ≤ 8600000 * (K_h + 1) * N_mode * (a + 1) ^ 24 * Ps ^ 2 := by
        rw [abs_mul]
        calc |rD x| * |v x|
            ≤ (8600000 * (K_h + 1) * (a + 1) ^ 2 * Ps ^ 2) * (N_mode * (a + 1) ^ 22) :=
              mul_le_mul hrD_bd hv_m (abs_nonneg _) (by positivity)
          _ = 8600000 * (K_h + 1) * N_mode * (a + 1) ^ 24 * Ps ^ 2 := by generalize (a + 1) = T; ring
      have htri_u : |Fu x| ≤ |-(aDot * (x * u' x))| + |(μDot - lamDot) * u x| +
          |E x * wD x * u x| + |ν * rD x * v x| := by
        unfold Fu forcingFu
        have h1 := abs_sub (-(aDot * (x * u' x)) + (μDot - lamDot) * u x - E x * wD x * u x) (ν * rD x * v x)
        have h2 := abs_sub (-(aDot * (x * u' x)) + (μDot - lamDot) * u x) (E x * wD x * u x)
        have h3 := abs_add_le (-(aDot * (x * u' x))) ((μDot - lamDot) * u x)
        linarith only [h1, h2, h3]
      have htri_v : |Fv x| ≤ |-(aDot * (x * v' x))| + |lamDot * v x| +
          |ν⁻¹ * (E x * wD x * u x)| + |rD x * v x| := by
        unfold Fv forcingFv
        have h1 := abs_add_le (-(aDot * (x * v' x)) - lamDot * v x + ν⁻¹ * (E x * wD x * u x)) (rD x * v x)
        have h2 := abs_add_le (-(aDot * (x * v' x)) - lamDot * v x) (ν⁻¹ * (E x * wD x * u x))
        have h3 := abs_sub (-(aDot * (x * v' x))) (lamDot * v x)
        linarith only [h1, h2, h3]
      have hN1 : N_mode ≤ N_mode + 1 := by linarith only
      have hK1 : (1 : ℝ) ≤ (K_h + 1) ^ 2 := by nlinarith only [hKh20]
      have hC1 : (1 : ℝ) ≤ C_ld + 1 := by linarith only [hCld0]
      have hB_unit : N_mode * (a + 1) ^ 22 * Ps ^ 2 ≤
          (K_h + 1) ^ 2 * (N_mode + 1) * (C_ld + 1) * (a + 1) ^ (k_ld + 41) * Ps ^ 2 := by
        have h1 : N_mode * (a + 1) ^ 22 ≤ (N_mode + 1) * (a + 1) ^ (k_ld + 41) :=
          mul_le_mul hN1 hT22 (by positivity) (by positivity)
        have h2 : (N_mode + 1) * (a + 1) ^ (k_ld + 41) ≤
            (K_h + 1) ^ 2 * (N_mode + 1) * (C_ld + 1) * (a + 1) ^ (k_ld + 41) := by
          have : 1 ≤ (K_h + 1) ^ 2 * (C_ld + 1) := one_le_mul_of_one_le_of_one_le hK1 hC1
          have h3 := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ (N_mode + 1) * (a + 1) ^ (k_ld + 41))
          linarith only [h3]
        exact mul_le_mul_of_nonneg_right (h1.trans h2) (sq_nonneg Ps)
      have hB_k : C_ld * (a + 1) ^ k_ld * N_mode * (a + 1) ^ 22 * Ps ^ 2 ≤
          (K_h + 1) ^ 2 * (N_mode + 1) * (C_ld + 1) * (a + 1) ^ (k_ld + 41) * Ps ^ 2 := by
        have h1 : C_ld * N_mode ≤ (N_mode + 1) * (C_ld + 1) := by nlinarith only [hCld0, hNmode0]
        have h2 : C_ld * (a + 1) ^ k_ld * N_mode * (a + 1) ^ 22 ≤
            (N_mode + 1) * (C_ld + 1) * (a + 1) ^ (k_ld + 41) := by
          calc C_ld * (a + 1) ^ k_ld * N_mode * (a + 1) ^ 22
              = (C_ld * N_mode) * ((a + 1) ^ k_ld * (a + 1) ^ 22) := by generalize (a + 1) = T; ring
            _ ≤ ((N_mode + 1) * (C_ld + 1)) * (a + 1) ^ (k_ld + 41) :=
                mul_le_mul h1 hTk22 (by positivity) (by positivity)
        have h3 := le_mul_of_one_le_left (by positivity : 0 ≤ (N_mode + 1) * (C_ld + 1) * (a + 1) ^ (k_ld + 41)) hK1
        have h4 : C_ld * (a + 1) ^ k_ld * N_mode * (a + 1) ^ 22 ≤
            (K_h + 1) ^ 2 * (N_mode + 1) * (C_ld + 1) * (a + 1) ^ (k_ld + 41) := by linarith only [h2, h3]
        exact mul_le_mul_of_nonneg_right h4 (sq_nonneg Ps)
      have hB_23 : (K_h + 1) * N_mode * (a + 1) ^ 23 * Ps ^ 2 ≤
          (K_h + 1) ^ 2 * (N_mode + 1) * (C_ld + 1) * (a + 1) ^ (k_ld + 41) * Ps ^ 2 := by
        have h1 : (K_h + 1) * N_mode ≤ (K_h + 1) ^ 2 * (N_mode + 1) * (C_ld + 1) := by
          have : (K_h + 1) * N_mode ≤ (K_h + 1) ^ 2 * (N_mode + 1) :=
            mul_le_mul hKh_sq hN1 hNmode0 (by positivity)
          exact this.trans (le_mul_of_one_le_right (by positivity) hC1)
        exact mul_le_mul_of_nonneg_right (mul_le_mul h1 hT23 (by positivity) (by positivity)) (sq_nonneg Ps)
      have hB_24 : (K_h + 1) * N_mode * (a + 1) ^ 24 * Ps ^ 2 ≤
          (K_h + 1) ^ 2 * (N_mode + 1) * (C_ld + 1) * (a + 1) ^ (k_ld + 41) * Ps ^ 2 := by
        have h1 : (K_h + 1) * N_mode ≤ (K_h + 1) ^ 2 * (N_mode + 1) * (C_ld + 1) := by
          have : (K_h + 1) * N_mode ≤ (K_h + 1) ^ 2 * (N_mode + 1) :=
            mul_le_mul hKh_sq hN1 hNmode0 (by positivity)
          exact this.trans (le_mul_of_one_le_right (by positivity) hC1)
        exact mul_le_mul_of_nonneg_right (mul_le_mul h1 hT24 (by positivity) (by positivity)) (sq_nonneg Ps)
      have hCc0 : 0 ≤ C_cold * (a + 1) ^ (k_ld + 41) * Ps ^ 2 :=
        mul_nonneg (mul_nonneg hCcold0 (by positivity)) (sq_nonneg Ps)
      have hCstr_eq : C_str * (a + 1) ^ (k_ld + 41) * Ps ^ 2 =
          C_cold * (a + 1) ^ (k_ld + 41) * Ps ^ 2 +
          4 * 10 ^ 7 * ((K_h + 1) ^ 2 * (N_mode + 1) * (C_ld + 1) * (a + 1) ^ (k_ld + 41) * Ps ^ 2) := by
        dsimp only [C_str]; generalize (a + 1) = T; ring
      rw [hCstr_eq]
      have ht2u' : (4 + C_ld * (a + 1) ^ k_ld) * N_mode * (a + 1) ^ 22 * Ps ^ 2 =
          4 * (N_mode * (a + 1) ^ 22 * Ps ^ 2) + C_ld * (a + 1) ^ k_ld * N_mode * (a + 1) ^ 22 * Ps ^ 2 := by
        generalize (a + 1) = T; ring
      rw [ht2u'] at t2u
      have hFu_le : |Fu x| ≤ 9 * (N_mode * (a + 1) ^ 22 * Ps ^ 2) +
          C_ld * (a + 1) ^ k_ld * N_mode * (a + 1) ^ 22 * Ps ^ 2 +
          21000 * ((K_h + 1) * N_mode * (a + 1) ^ 23 * Ps ^ 2) +
          4300000 * ((K_h + 1) * N_mode * (a + 1) ^ 24 * Ps ^ 2) := by
        linarith only [htri_u, t1u, t2u, t3u, t4u]
      have hFv_le : |Fv x| ≤ 5 * (N_mode * (a + 1) ^ 22 * Ps ^ 2) +
          C_ld * (a + 1) ^ k_ld * N_mode * (a + 1) ^ 22 * Ps ^ 2 +
          42000 * ((K_h + 1) * N_mode * (a + 1) ^ 23 * Ps ^ 2) +
          8600000 * ((K_h + 1) * N_mode * (a + 1) ^ 24 * Ps ^ 2) := by
        linarith only [htri_v, t1v, t2v, t3v, t4v]
      linarith only [hFu_le, hFv_le, hB_unit, hB_k, hB_23, hB_24, hCc0, hM_big]
  exact ⟨hstrip_mult, hstrip_F⟩

set_option maxHeartbeats 600000 in
/-- Hot half-line (`x ≥ x_h`) bounds for Lemma `centralenvv4:forcing`. -/
private lemma forcing_hot_at
    {a ν μ Ps P_b Cq K_h H C_ld C_h C_lam aDot μDot lam lamDot : ℝ} {k_ld : ℕ}
    {E F f f' wD rD u u' v v' : ℝ → ℝ}
    (ha800 : 800 ≤ a) (hν1 : 1 / 2 ≤ ν)
    (hDir : DirectHyp a ν μ Ps innerC0 Cq E F f f')
    (hPs1 : 100 ≤ Ps) (hPb_le : P_b ≤ 2 * Ps)
    (hμ1 : μ ≤ 1) (hKh20 : 100 ≤ K_h) (hH0 : 0 < H) (hKh_H : 50 * (H + 5) ≤ K_h)
    (hCld0 : 0 ≤ C_ld) (hCh0 : 0 ≤ C_h) (hClam0 : 0 ≤ C_lam)
    (hP_xh_ge1 : 1 ≤ xof Ps innerC0 (K_h * Real.log Ps))
    (hP_exp50 : 10 ^ 7 * (a + 1) * Ps ^ (H + 6) * Real.exp (-(Ps / 50)) ≤ 1)
    (hP_hotE : ∀ x ≥ xof Ps innerC0 (K_h * Real.log Ps), E x ≤ 24 * Ps ^ 2 / (1 + x) ^ 2)
    (hE_pos : ∀ x ≥ 0, 0 < E x)
    (hH6_hot : ∀ x ≥ 1, |wD x| ≤ 450 ∧
      |rD x| ≤ 30600 * P_b * (1 + x) * (1 / ν * E x * f x))
    (haDot : |aDot| ≤ 3) (hμDot : |μDot| ≤ 4 * μ)
    (hlam_le : |lam| ≤ C_lam * (a + 1) ^ 4 / Ps)
    (hlamDot : |lamDot| ≤ C_ld * (a + 1) ^ k_ld / Ps)
    (hφ_hot : ∀ x ≥ xof Ps innerC0 (K_h * Real.log Ps),
      |u x| ≤ C_h * (a + 1) ^ 22 * Ps ^ (-(H + 5)) * (1 + x) ^ (1 / 2 : ℝ) ∧
      |v x| ≤ C_h * (a + 1) ^ 22 * (1 + x) ^ (1 / 4 : ℝ) ∧
      |u' x| ≤ C_h * (a + 1) ^ 22 * Ps ^ (-(H + 5)) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
      |v' x| ≤ C_h * (a + 1) ^ 22 * (|lam| + Ps ^ (-(H + 5))) * (1 + x) ^ (-(1 / 2 : ℝ))) :
    let x_h := xof Ps innerC0 (K_h * Real.log Ps)
    let C_hot : ℝ := 3 * 10 ^ 8 * (C_h + 1) * (C_lam + C_ld + 1)
    (∀ x ≥ x_h,
      |E x * wD x * u x| ≤ 10800 * C_h * (a + 1) ^ 22 * Ps ^ (-(H + 3)) * (1 + x) ^ (1 / 2 : ℝ) ∧
      |ν * rD x * v x| ≤ 6 * 10 ^ 7 * C_h * (a + 1) ^ 22 * Ps ^ (-(H + 2)) * (1 + x) ^ (1 / 2 : ℝ) ∧
      |forcingReactDensity ν E wD rD u v x| ≤
        3 * 10 ^ 7 * (C_h + 1) * (a + 1) ^ 22 * (1 + x) ^ 2) ∧
    (∀ x ≥ x_h,
      |forcingFu aDot μDot lamDot ν E wD rD u u' v x| ≤
        C_hot * (a + 1) ^ (max k_ld 4 + 22) * Ps ^ (-H) * (1 + x) ^ (1 / 2 : ℝ) ∧
      |forcingFv aDot lamDot ν E wD rD u v v' x| ≤
        C_hot * (a + 1) ^ (max k_ld 4 + 22) * Ps ^ (-1 : ℝ) * (1 + x) ^ (1 / 2 : ℝ) ∧
      |E x * wD x * u x| + |ν * rD x * v x| ≤
        7 * 10 ^ 7 * (C_h + 1) * (a + 1) ^ 22 * Ps ^ (-H) * (1 + x) ^ (1 / 2 : ℝ)) := by
  intro x_h C_hot
  let Fu := forcingFu aDot μDot lamDot ν E wD rD u u' v
  let Fv := forcingFv aDot lamDot ν E wD rD u v v'
  have hν0 : 0 < ν := by linarith only [hν1]
  have hPs0 : 0 < Ps := by linarith only [hPs1]
  have hPs1' : 1 ≤ Ps := by linarith only [hPs1]
  have hlog0 : 0 ≤ Real.log Ps := Real.log_nonneg hPs1'
  have hT1 : (1 : ℝ) ≤ a + 1 := by linarith only [ha800]
  have hνi_le2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith only [hν1]
  have hhot_mult : ∀ x ≥ x_h,
      |E x * wD x * u x| ≤ 10800 * C_h * (a + 1) ^ 22 * Ps ^ (-(H + 3)) * (1 + x) ^ (1 / 2 : ℝ) ∧
      |ν * rD x * v x| ≤ 6 * 10 ^ 7 * C_h * (a + 1) ^ 22 * Ps ^ (-(H + 2)) * (1 + x) ^ (1 / 2 : ℝ) ∧
      |forcingReactDensity ν E wD rD u v x| ≤
        3 * 10 ^ 7 * (C_h + 1) * (a + 1) ^ 22 * (1 + x) ^ 2 := by
    intro x hx
    have hx1 : 1 ≤ x := hP_xh_ge1.trans hx
    have hx0 : 0 ≤ x := by linarith only [hx1]
    have h1x_pos : 0 < 1 + x := by linarith only [hx1]
    have h1x_ge1 : 1 ≤ 1 + x := by linarith only [hx1]
    obtain ⟨hw_hot, hr_hot⟩ := hH6_hot x hx1
    obtain ⟨hu_h, hv_h, _, _⟩ := hφ_hot x hx
    have hEx_le : E x ≤ 24 * Ps ^ 2 / (1 + x) ^ 2 := hP_hotE x hx
    have hE0 : 0 < E x := hE_pos x hx0
    have hEwDu : |E x * wD x * u x| ≤
        10800 * C_h * (a + 1) ^ 22 * Ps ^ (-(H + 3)) * (1 + x) ^ (1 / 2 : ℝ) := by
      rw [abs_mul, abs_mul, abs_of_pos hE0]
      have hpow : Ps ^ (2 : ℕ) * Ps ^ (-(H + 5)) = Ps ^ (-(H + 3)) := by
        rw [← Real.rpow_natCast Ps 2, ← Real.rpow_add hPs0]; congr 1; ring
      have h1x2 : 1 / (1 + x) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith only [h1x_ge1]
      have hEx_le' : E x ≤ 24 * Ps ^ 2 := by
        calc E x ≤ 24 * Ps ^ 2 / (1 + x) ^ 2 := hEx_le
          _ = 24 * Ps ^ 2 * (1 / (1 + x) ^ 2) := by ring
          _ ≤ 24 * Ps ^ 2 * 1 := mul_le_mul_of_nonneg_left h1x2 (by positivity)
          _ = 24 * Ps ^ 2 := mul_one _
      calc E x * |wD x| * |u x|
          ≤ (24 * Ps ^ 2) * 450 * (C_h * (a + 1) ^ 22 * Ps ^ (-(H + 5)) * (1 + x) ^ (1 / 2 : ℝ)) :=
            mul_le_mul (mul_le_mul hEx_le' hw_hot (abs_nonneg _) (by positivity)) hu_h (abs_nonneg _) (by positivity)
        _ = 10800 * C_h * (a + 1) ^ 22 * (Ps ^ (2 : ℕ) * Ps ^ (-(H + 5))) * (1 + x) ^ (1 / 2 : ℝ) := by
            generalize (a + 1) = T; ring
        _ = 10800 * C_h * (a + 1) ^ 22 * Ps ^ (-(H + 3)) * (1 + x) ^ (1 / 2 : ℝ) := by rw [hpow]
    have hνrD_bd : |ν * rD x| ≤ 6 * 10 ^ 7 * Ps ^ (-(H + 2)) ∧
        |ν * rD x| / √(E x) ≤ 2 * 10 ^ 7 * (1 + x) := by
      have hr_nu : |ν * rD x| ≤ 61200 * Ps * (1 + x) * (E x * f x) := by
        rw [abs_mul, abs_of_pos hν0]
        have h1 := mul_le_mul_of_nonneg_left hr_hot hν0.le
        have he : ν * (30600 * P_b * (1 + x) * (1 / ν * E x * f x)) =
            30600 * P_b * (1 + x) * (E x * f x) := by field_simp [hν0.ne']
        have hf0 := (hDir.henv x hx0).1.le
        rw [he] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith only [hPb_le]) h1x_pos.le) (mul_nonneg hE0.le hf0))
      rcases le_or_gt x 2 with hx2 | hx2
      · -- `x_h ≤ x ≤ 2`
        have hη_ge : K_h * Real.log Ps ≤ innerC0 + Ps * (x - 1) := by
          have h1 : (K_h * Real.log Ps - innerC0) / Ps ≤ x - 1 := by
            unfold x_h xof at hx; linarith only [hx]
          have h2 := (div_le_iff₀ hPs0).mp h1
          linarith only [h2]
        have hη20 : 20 ≤ innerC0 + Ps * (x - 1) := by
          have hlog1 : 1 ≤ Real.log Ps := by
            rw [Real.le_log_iff_exp_le hPs0]; have := Real.exp_one_lt_d9; linarith only [this, hPs1]
          nlinarith only [hKh20, hlog1, hη_ge]
        have hf_exp := hDir.hH3iii x hη20 hx2
        have hf_pow : f x ≤ 40 * Ps ^ (-(H + 5)) := by
          have hexp_le : Real.exp (-((innerC0 + Ps * (x - 1) - 20) / 50)) ≤
              Real.exp (2 / 5) * Ps ^ (-(H + 5)) := by
            have h1 : -((innerC0 + Ps * (x - 1) - 20) / 50) ≤ 2 / 5 + Real.log Ps * (-(H + 5)) := by
              have hkh : (H + 5) * Real.log Ps ≤ K_h / 50 * Real.log Ps :=
                mul_le_mul_of_nonneg_right (by linarith only [hKh_H]) hlog0
              linarith only [hη_ge, hkh]
            calc Real.exp (-((innerC0 + Ps * (x - 1) - 20) / 50))
                ≤ Real.exp (2 / 5 + Real.log Ps * (-(H + 5))) := Real.exp_le_exp.mpr h1
              _ = Real.exp (2 / 5) * Real.exp (Real.log Ps * (-(H + 5))) := Real.exp_add _ _
              _ = Real.exp (2 / 5) * Ps ^ (-(H + 5)) := by rw [← Real.rpow_def_of_pos hPs0]
          have he25 : Real.exp (2 / 5 : ℝ) ≤ 40 / 23 := by
            have h1 := Real.exp_bound (x := (2 / 5 : ℝ)) (n := 3) (by norm_num) (by norm_num)
            have h2 := (abs_le.mp h1).2
            simp [Finset.sum_range_succ, Nat.factorial] at h2
            norm_num at h2 ⊢; linarith only [h2]
          calc f x ≤ 23 * (Real.exp (2 / 5) * Ps ^ (-(H + 5))) :=
                hf_exp.trans (mul_le_mul_of_nonneg_left hexp_le (by norm_num))
            _ ≤ 23 * (40 / 23 * Ps ^ (-(H + 5))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he25 (Real.rpow_nonneg hPs0.le _)) (by norm_num)
            _ = 40 * Ps ^ (-(H + 5)) := by ring
        have h1 : |ν * rD x| ≤ 6 * 10 ^ 7 * Ps ^ (-(H + 2)) := by
          have hpow : Ps * (Ps ^ (2 : ℕ) * Ps ^ (-(H + 5))) = Ps ^ (-(H + 2)) := by
            rw [← Real.rpow_natCast Ps 2, ← Real.rpow_add hPs0,
              show Ps * Ps ^ ((2 : ℕ) + -(H + 5)) = Ps ^ (1 : ℝ) * Ps ^ ((2 : ℕ) + -(H + 5)) by
                rw [Real.rpow_one],
              ← Real.rpow_add hPs0]
            congr 1; push_cast; ring
          have hEf : E x * f x ≤ 24 * Ps ^ 2 / (1 + x) ^ 2 * (40 * Ps ^ (-(H + 5))) :=
            mul_le_mul hEx_le hf_pow (hDir.henv x hx0).1.le (by positivity)
          have hdiv1 : (1 + x) / (1 + x) ^ 2 ≤ 1 := by
            rw [div_le_one (by positivity)]; nlinarith only [h1x_ge1]
          calc |ν * rD x| ≤ 61200 * Ps * (1 + x) * (24 * Ps ^ 2 / (1 + x) ^ 2 * (40 * Ps ^ (-(H + 5)))) :=
                hr_nu.trans (mul_le_mul_of_nonneg_left hEf (by positivity))
            _ = 58752000 * (Ps * (Ps ^ (2 : ℕ) * Ps ^ (-(H + 5)))) * ((1 + x) / (1 + x) ^ 2) := by ring
            _ = 58752000 * Ps ^ (-(H + 2)) * ((1 + x) / (1 + x) ^ 2) := by rw [hpow]
            _ ≤ 58752000 * Ps ^ (-(H + 2)) * 1 := mul_le_mul_of_nonneg_left hdiv1 (by positivity)
            _ ≤ 6 * 10 ^ 7 * Ps ^ (-(H + 2)) := by
                have := Real.rpow_nonneg hPs0.le (-(H + 2)); linarith only [this]
        have h2 : |ν * rD x| / √(E x) ≤ 2 * 10 ^ 7 * (1 + x) := by
          have hsE_le : √(E x) ≤ 5 * Ps / (1 + x) := by
            have hsq : E x ≤ (5 * Ps / (1 + x)) ^ 2 := by
              rw [div_pow, mul_pow]
              exact hEx_le.trans (div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg Ps]) (by positivity))
            calc √(E x) ≤ √((5 * Ps / (1 + x)) ^ 2) := Real.sqrt_le_sqrt hsq
              _ = 5 * Ps / (1 + x) := Real.sqrt_sq (by positivity)
          have hsqE : E x / √(E x) = √(E x) := by
            rw [div_eq_iff (Real.sqrt_pos.mpr hE0).ne']; exact (Real.mul_self_sqrt hE0.le).symm
          have hpow : Ps ^ (2 : ℕ) * Ps ^ (-(H + 5)) ≤ 1 := by
            rw [← Real.rpow_natCast Ps 2, ← Real.rpow_add hPs0]
            exact Real.rpow_le_one_of_one_le_of_nonpos hPs1' (by push_cast; linarith only [hH0])
          calc |ν * rD x| / √(E x)
              ≤ 61200 * Ps * (1 + x) * (E x * f x) / √(E x) :=
                div_le_div_of_nonneg_right hr_nu (Real.sqrt_nonneg _)
            _ = 61200 * Ps * (1 + x) * (E x / √(E x)) * f x := by ring
            _ = 61200 * Ps * (1 + x) * √(E x) * f x := by rw [hsqE]
            _ ≤ 61200 * Ps * (1 + x) * (5 * Ps / (1 + x)) * (40 * Ps ^ (-(H + 5))) := by
                apply mul_le_mul _ hf_pow (hDir.henv x hx0).1.le (by positivity)
                exact mul_le_mul_of_nonneg_left hsE_le (by positivity)
            _ = 12240000 * (Ps ^ (2 : ℕ) * Ps ^ (-(H + 5))) := by field_simp [h1x_pos.ne']; ring
            _ ≤ 12240000 * 1 := mul_le_mul_of_nonneg_left hpow (by norm_num)
            _ ≤ 2 * 10 ^ 7 * (1 + x) := by linarith only [h1x_ge1]
        exact ⟨h1, h2⟩
      · -- `x > 2`
        have hEf := hDir.hH3iv x hx2.le
        have hElo := (hDir.hH3ii x hx2.le).1
        have h1 : |ν * rD x| ≤ 61200 * Ps * Real.exp (-(Ps / 50)) := by
          calc |ν * rD x| ≤ 61200 * Ps * (1 + x) * (Real.exp (-(Ps / 50)) / (1 + x)) :=
                hr_nu.trans (mul_le_mul_of_nonneg_left hEf (by positivity))
            _ = 61200 * Ps * Real.exp (-(Ps / 50)) := by field_simp [h1x_pos.ne']
        have hexp_pow : 10 ^ 7 * Ps * Real.exp (-(Ps / 50)) ≤ Ps ^ (-(H + 2)) := by
          have h2 : Ps ^ (H + 2) * (10 ^ 7 * Ps * Real.exp (-(Ps / 50))) ≤ 1 := by
            have h3 : Ps ^ (H + 2) * Ps ≤ Ps ^ (H + 6) := by
              rw [show Ps ^ (H + 2) * Ps = Ps ^ (H + 2) * Ps ^ (1 : ℝ) by rw [Real.rpow_one],
                ← Real.rpow_add hPs0]
              exact Real.rpow_le_rpow_of_exponent_le hPs1' (by linarith only)
            have h4 : 10 ^ 7 * (Ps ^ (H + 2) * Ps) * Real.exp (-(Ps / 50)) ≤
                10 ^ 7 * (a + 1) * Ps ^ (H + 6) * Real.exp (-(Ps / 50)) := by
              have h5 := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 10 ^ 7)
              have h6 : 10 ^ 7 * Ps ^ (H + 6) ≤ 10 ^ 7 * (a + 1) * Ps ^ (H + 6) := by
                have := le_mul_of_one_le_right (by positivity : 0 ≤ 10 ^ 7 * Ps ^ (H + 6)) hT1
                linarith only [this]
              exact mul_le_mul_of_nonneg_right (h5.trans h6) (Real.exp_pos _).le
            linarith only [h4, hP_exp50]
          have hmul := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hPs0.le (-(H + 2)))
          have hcan : Ps ^ (-(H + 2)) * Ps ^ (H + 2) = 1 := by
            rw [← Real.rpow_add hPs0, neg_add_cancel, Real.rpow_zero]
          have heq : Ps ^ (-(H + 2)) * (Ps ^ (H + 2) * (10 ^ 7 * Ps * Real.exp (-(Ps / 50)))) =
              10 ^ 7 * Ps * Real.exp (-(Ps / 50)) := by rw [← mul_assoc, hcan, one_mul]
          linarith only [hmul, heq]
        have h1' : |ν * rD x| ≤ 6 * 10 ^ 7 * Ps ^ (-(H + 2)) := by
          have hpos : 0 ≤ Ps * Real.exp (-(Ps / 50)) := by positivity
          have : 61200 * Ps * Real.exp (-(Ps / 50)) ≤ 10 ^ 7 * Ps * Real.exp (-(Ps / 50)) := by linarith only [hpos]
          have hpow0 := Real.rpow_nonneg hPs0.le (-(H + 2))
          linarith only [h1, this, hexp_pow, hpow0]
        have h2 : |ν * rD x| / √(E x) ≤ 2 * 10 ^ 7 * (1 + x) := by
          have hsE_lo : Ps / (20 * (1 + x)) ≤ √(E x) := by
            rw [Real.le_sqrt (by positivity) hE0.le]
            calc (Ps / (20 * (1 + x))) ^ 2 = Ps ^ 2 / (400 * (1 + x) ^ 2) := by
                  rw [div_pow, mul_pow]; norm_num
              _ ≤ E x := hElo
          have hexp1 : Real.exp (-(Ps / 50)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hPs0])
          calc |ν * rD x| / √(E x)
              ≤ (61200 * Ps * Real.exp (-(Ps / 50))) / (Ps / (20 * (1 + x))) :=
                div_le_div₀ (by positivity) h1 (by positivity) hsE_lo
            _ = 1224000 * (1 + x) * Real.exp (-(Ps / 50)) := by field_simp [hPs0.ne', h1x_pos.ne']; ring
            _ ≤ 1224000 * (1 + x) * 1 := mul_le_mul_of_nonneg_left hexp1 (by positivity)
            _ ≤ 2 * 10 ^ 7 * (1 + x) := by linarith only [h1x_pos]
        exact ⟨h1', h2⟩
    have hq_le_half : (1 + x) ^ (1 / 4 : ℝ) ≤ (1 + x) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1x_ge1 (by norm_num)
    have hq_le_one : (1 + x) ^ (1 / 4 : ℝ) ≤ 1 + x := by
      have := Real.rpow_le_rpow_of_exponent_le h1x_ge1 (by norm_num : (1 / 4 : ℝ) ≤ 1)
      rwa [Real.rpow_one] at this
    have hνrDv : |ν * rD x * v x| ≤
        6 * 10 ^ 7 * C_h * (a + 1) ^ 22 * Ps ^ (-(H + 2)) * (1 + x) ^ (1 / 2 : ℝ) := by
      rw [abs_mul]
      calc |ν * rD x| * |v x|
          ≤ (6 * 10 ^ 7 * Ps ^ (-(H + 2))) * (C_h * (a + 1) ^ 22 * (1 + x) ^ (1 / 4 : ℝ)) :=
            mul_le_mul hνrD_bd.1 hv_h (abs_nonneg _) (by positivity)
        _ ≤ (6 * 10 ^ 7 * Ps ^ (-(H + 2))) * (C_h * (a + 1) ^ 22 * (1 + x) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq_le_half (by positivity)) (by positivity)
        _ = 6 * 10 ^ 7 * C_h * (a + 1) ^ 22 * Ps ^ (-(H + 2)) * (1 + x) ^ (1 / 2 : ℝ) := by
            generalize (a + 1) = T; ring
    refine ⟨hEwDu, hνrDv, ?_⟩
    unfold forcingReactDensity
    have hs0 : 0 < √(E x) := Real.sqrt_pos.mpr hE0
    have hE_div : E x / √(E x) = √(E x) := by
      rw [div_eq_iff hs0.ne']; exact (Real.mul_self_sqrt hE0.le).symm
    have hsplit : (E x * wD x * u x + ν * rD x * v x) / √(E x) =
        √(E x) * wD x * u x + (ν * rD x / √(E x)) * v x := by
      calc (E x * wD x * u x + ν * rD x * v x) / √(E x)
          = (E x / √(E x)) * wD x * u x + (ν * rD x / √(E x)) * v x := by ring
        _ = √(E x) * wD x * u x + (ν * rD x / √(E x)) * v x := by rw [hE_div]
    rw [hsplit]
    have hsE_le : √(E x) ≤ 5 * Ps / (1 + x) := by
      have hsq : E x ≤ (5 * Ps / (1 + x)) ^ 2 := by
        rw [div_pow, mul_pow]
        exact hEx_le.trans (div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg Ps]) (by positivity))
      calc √(E x) ≤ √((5 * Ps / (1 + x)) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 5 * Ps / (1 + x) := Real.sqrt_sq (by positivity)
    have ht1 : |√(E x) * wD x * u x| ≤ 2250 * C_h * (a + 1) ^ 22 * (1 + x) ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos hs0]
      have hpow : Ps * Ps ^ (-(H + 5)) ≤ 1 := by
        rw [show Ps * Ps ^ (-(H + 5)) = Ps ^ (1 : ℝ) * Ps ^ (-(H + 5)) by rw [Real.rpow_one],
          ← Real.rpow_add hPs0]
        exact Real.rpow_le_one_of_one_le_of_nonpos hPs1' (by linarith only [hH0])
      have hhalf_le : (1 + x) ^ (1 / 2 : ℝ) / (1 + x) ≤ (1 + x) ^ 2 := by
        have h1 : (1 + x) ^ (1 / 2 : ℝ) ≤ 1 + x := by
          have := Real.rpow_le_rpow_of_exponent_le h1x_ge1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
          rwa [Real.rpow_one] at this
        have h2 : (1 + x) ^ (1 / 2 : ℝ) / (1 + x) ≤ 1 := (div_le_one h1x_pos).mpr h1
        have h3 : 1 ≤ (1 + x) ^ 2 := one_le_pow₀ h1x_ge1
        linarith only [h2, h3]
      calc √(E x) * |wD x| * |u x|
          ≤ (5 * Ps / (1 + x)) * 450 * (C_h * (a + 1) ^ 22 * Ps ^ (-(H + 5)) * (1 + x) ^ (1 / 2 : ℝ)) :=
            mul_le_mul (mul_le_mul hsE_le hw_hot (abs_nonneg _) (by positivity)) hu_h (abs_nonneg _) (by positivity)
        _ = 2250 * C_h * (a + 1) ^ 22 * (Ps * Ps ^ (-(H + 5))) * ((1 + x) ^ (1 / 2 : ℝ) / (1 + x)) := by
            generalize (a + 1) = T; ring
        _ ≤ 2250 * C_h * (a + 1) ^ 22 * 1 * (1 + x) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity)) hhalf_le (by positivity) (by positivity)
        _ = 2250 * C_h * (a + 1) ^ 22 * (1 + x) ^ 2 := by generalize (a + 1) = T; ring
    have ht2 : |(ν * rD x / √(E x)) * v x| ≤ 2 * 10 ^ 7 * C_h * (a + 1) ^ 22 * (1 + x) ^ 2 := by
      rw [abs_mul, abs_div, abs_of_pos hs0]
      calc |ν * rD x| / √(E x) * |v x|
          ≤ (2 * 10 ^ 7 * (1 + x)) * (C_h * (a + 1) ^ 22 * (1 + x) ^ (1 / 4 : ℝ)) :=
            mul_le_mul hνrD_bd.2 hv_h (abs_nonneg _) (by positivity)
        _ ≤ (2 * 10 ^ 7 * (1 + x)) * (C_h * (a + 1) ^ 22 * (1 + x)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq_le_one (by positivity)) (by positivity)
        _ = 2 * 10 ^ 7 * C_h * (a + 1) ^ 22 * (1 + x) ^ 2 := by generalize (a + 1) = T; ring
    have htri := abs_add_le (√(E x) * wD x * u x) (ν * rD x / √(E x) * v x)
    have hpos : 0 ≤ (a + 1) ^ 22 * (1 + x) ^ 2 := by positivity
    nlinarith only [htri, ht1, ht2, hCh0, hpos]
  -- Sharp hot forcing `|Fu x|, |Fv x|` on `x ≥ x_h`
  have hhot_F : ∀ x ≥ x_h,
      |Fu x| ≤ C_hot * (a + 1) ^ (max k_ld 4 + 22) * Ps ^ (-H) * (1 + x) ^ (1 / 2 : ℝ) ∧
      |Fv x| ≤ C_hot * (a + 1) ^ (max k_ld 4 + 22) * Ps ^ (-1 : ℝ) * (1 + x) ^ (1 / 2 : ℝ) ∧
      |E x * wD x * u x| + |ν * rD x * v x| ≤
        7 * 10 ^ 7 * (C_h + 1) * (a + 1) ^ 22 * Ps ^ (-H) * (1 + x) ^ (1 / 2 : ℝ) := by
    intro x hx
    have hx1 : 1 ≤ x := hP_xh_ge1.trans hx
    have hx0 : 0 < x := by linarith only [hx1]
    have h1x_pos : 0 < 1 + x := by linarith only [hx1]
    have h1x_ge1 : 1 ≤ 1 + x := by linarith only [hx1]
    obtain ⟨hEwDu, hνrDv, _⟩ := hhot_mult x hx
    obtain ⟨hu_h, hv_h, hu'_h, hv'_h⟩ := hφ_hot x hx
    have hPH5 : Ps ^ (-(H + 5)) ≤ Ps ^ (-H) := Real.rpow_le_rpow_of_exponent_le hPs1' (by linarith only)
    have hPH3 : Ps ^ (-(H + 3)) ≤ Ps ^ (-H) := Real.rpow_le_rpow_of_exponent_le hPs1' (by linarith only)
    have hPH2 : Ps ^ (-(H + 2)) ≤ Ps ^ (-H) := Real.rpow_le_rpow_of_exponent_le hPs1' (by linarith only)
    have hPH5_1 : Ps ^ (-(H + 5)) ≤ Ps ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hPs1' (by linarith only [hH0])
    have hPH2_1 : Ps ^ (-(H + 2)) ≤ Ps ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hPs1' (by linarith only [hH0])
    have hPinv : Ps ^ (-1 : ℝ) = Ps⁻¹ := Real.rpow_neg_one Ps
    have hx_half : x * (1 + x) ^ (-(1 / 2 : ℝ)) ≤ (1 + x) ^ (1 / 2 : ℝ) := by
      have h1 : x ≤ 1 + x := by linarith only
      have h2 : (1 + x) * (1 + x) ^ (-(1 / 2 : ℝ)) = (1 + x) ^ (1 / 2 : ℝ) := by
        rw [show (1 + x) * (1 + x) ^ (-(1 / 2 : ℝ)) = (1 + x) ^ (1 : ℝ) * (1 + x) ^ (-(1 / 2 : ℝ)) by
          rw [Real.rpow_one], ← Real.rpow_add h1x_pos]; norm_num
      calc x * (1 + x) ^ (-(1 / 2 : ℝ)) ≤ (1 + x) * (1 + x) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg h1x_pos.le _)
        _ = (1 + x) ^ (1 / 2 : ℝ) := h2
    have hq_half : (1 + x) ^ (1 / 4 : ℝ) ≤ (1 + x) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1x_ge1 (by norm_num)
    have hreact_sum : |E x * wD x * u x| + |ν * rD x * v x| ≤
        7 * 10 ^ 7 * (C_h + 1) * (a + 1) ^ 22 * Ps ^ (-H) * (1 + x) ^ (1 / 2 : ℝ) := by
      have h1 : |E x * wD x * u x| ≤ 10800 * C_h * (a + 1) ^ 22 * Ps ^ (-H) * (1 + x) ^ (1 / 2 : ℝ) :=
        hEwDu.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPH3 (by positivity)) (by positivity))
      have h2 : |ν * rD x * v x| ≤ 6 * 10 ^ 7 * C_h * (a + 1) ^ 22 * Ps ^ (-H) * (1 + x) ^ (1 / 2 : ℝ) :=
        hνrDv.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPH2 (by positivity)) (by positivity))
      have hpos : 0 ≤ (a + 1) ^ 22 * Ps ^ (-H) * (1 + x) ^ (1 / 2 : ℝ) := by positivity
      nlinarith only [h1, h2, hCh0, hpos]
    have hT_k : (a + 1) ^ k_ld ≤ (a + 1) ^ max k_ld 4 := pow_le_pow_right₀ hT1 (le_max_left _ _)
    have hT_4 : (a + 1) ^ 4 ≤ (a + 1) ^ max k_ld 4 := pow_le_pow_right₀ hT1 (le_max_right _ _)
    have hT_22 : (a + 1) ^ 22 ≤ (a + 1) ^ (max k_ld 4 + 22) := pow_le_pow_right₀ hT1 (by omega)
    have hT_k22 : (a + 1) ^ k_ld * (a + 1) ^ 22 ≤ (a + 1) ^ (max k_ld 4 + 22) := by
      rw [← pow_add]; exact pow_le_pow_right₀ hT1 (by omega)
    have hT_422 : (a + 1) ^ 4 * (a + 1) ^ 22 ≤ (a + 1) ^ (max k_ld 4 + 22) := by
      rw [← pow_add]; exact pow_le_pow_right₀ hT1 (by omega)
    have hld_le : |lamDot| ≤ C_ld * (a + 1) ^ k_ld := hlamDot.trans (div_le_self (by positivity) hPs1')
    have hμd_le : |μDot| ≤ 4 := hμDot.trans (by linarith only [hμ1])
    -- Fuel component `|Fu x|`
    have hFu_bd : |Fu x| ≤ C_hot * (a + 1) ^ (max k_ld 4 + 22) * Ps ^ (-H) * (1 + x) ^ (1 / 2 : ℝ) := by
      have h1 : |-(aDot * (x * u' x))| ≤ 3 * C_h * (a + 1) ^ 22 * Ps ^ (-H) * (1 + x) ^ (1 / 2 : ℝ) := by
        rw [abs_neg, abs_mul, abs_mul, abs_of_pos hx0]
        calc |aDot| * (x * |u' x|)
            ≤ 3 * (x * (C_h * (a + 1) ^ 22 * Ps ^ (-(H + 5)) * (1 + x) ^ (-(1 / 2 : ℝ)))) :=
              mul_le_mul haDot (mul_le_mul_of_nonneg_left hu'_h hx0.le) (by positivity) (by norm_num)
          _ = 3 * C_h * (a + 1) ^ 22 * Ps ^ (-(H + 5)) * (x * (1 + x) ^ (-(1 / 2 : ℝ))) := by
              generalize (a + 1) = T; ring
          _ ≤ 3 * C_h * (a + 1) ^ 22 * Ps ^ (-H) * (1 + x) ^ (1 / 2 : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hPH5 (by positivity)) hx_half (by positivity) (by positivity)
      have h2 : |(μDot - lamDot) * u x| ≤
          (4 + C_ld * (a + 1) ^ k_ld) * C_h * (a + 1) ^ 22 * Ps ^ (-H) * (1 + x) ^ (1 / 2 : ℝ) := by
        rw [abs_mul]
        calc |μDot - lamDot| * |u x|
            ≤ (4 + C_ld * (a + 1) ^ k_ld) * (C_h * (a + 1) ^ 22 * Ps ^ (-(H + 5)) * (1 + x) ^ (1 / 2 : ℝ)) :=
              mul_le_mul ((abs_sub _ _).trans (add_le_add hμd_le hld_le)) hu_h (abs_nonneg _) (by positivity)
          _ ≤ (4 + C_ld * (a + 1) ^ k_ld) * (C_h * (a + 1) ^ 22 * Ps ^ (-H) * (1 + x) ^ (1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hPH5 (by positivity)) (by positivity)) (by positivity)
          _ = (4 + C_ld * (a + 1) ^ k_ld) * C_h * (a + 1) ^ 22 * Ps ^ (-H) * (1 + x) ^ (1 / 2 : ℝ) := by
              generalize (a + 1) = T; ring
      have htri : |Fu x| ≤ |-(aDot * (x * u' x))| + |(μDot - lamDot) * u x| +
          (|E x * wD x * u x| + |ν * rD x * v x|) := by
        unfold Fu forcingFu
        have a1 := abs_sub (-(aDot * (x * u' x)) + (μDot - lamDot) * u x - E x * wD x * u x) (ν * rD x * v x)
        have a2 := abs_sub (-(aDot * (x * u' x)) + (μDot - lamDot) * u x) (E x * wD x * u x)
        have a3 := abs_add_le (-(aDot * (x * u' x))) ((μDot - lamDot) * u x)
        linarith only [a1, a2, a3]
      have h12 : (7 * C_h + 7 * 10 ^ 7 * (C_h + 1)) * (a + 1) ^ 22 +
          C_ld * C_h * ((a + 1) ^ k_ld * (a + 1) ^ 22) ≤
          C_hot * (a + 1) ^ (max k_ld 4 + 22) := by
        have p1 := mul_le_mul_of_nonneg_left hT_22 (by positivity : 0 ≤ 7 * C_h + 7 * 10 ^ 7 * (C_h + 1))
        have p2 := mul_le_mul_of_nonneg_left hT_k22 (by positivity : 0 ≤ C_ld * C_h)
        have hcoeff : (7 * C_h + 7 * 10 ^ 7 * (C_h + 1)) + C_ld * C_h ≤ C_hot := by
          simp only [C_hot]; nlinarith only [hCh0, hClam0, hCld0]
        calc (7 * C_h + 7 * 10 ^ 7 * (C_h + 1)) * (a + 1) ^ 22 + C_ld * C_h * ((a + 1) ^ k_ld * (a + 1) ^ 22)
            ≤ (7 * C_h + 7 * 10 ^ 7 * (C_h + 1)) * (a + 1) ^ (max k_ld 4 + 22) +
                C_ld * C_h * (a + 1) ^ (max k_ld 4 + 22) := add_le_add p1 p2
          _ = ((7 * C_h + 7 * 10 ^ 7 * (C_h + 1)) + C_ld * C_h) * (a + 1) ^ (max k_ld 4 + 22) := by
              generalize (a + 1) = T; ring
          _ ≤ C_hot * (a + 1) ^ (max k_ld 4 + 22) := mul_le_mul_of_nonneg_right hcoeff (by positivity)
      have hpos : 0 ≤ Ps ^ (-H) * (1 + x) ^ (1 / 2 : ℝ) := by positivity
      have hsum : |Fu x| ≤ ((7 * C_h + 7 * 10 ^ 7 * (C_h + 1)) * (a + 1) ^ 22 +
          C_ld * C_h * ((a + 1) ^ k_ld * (a + 1) ^ 22)) * (Ps ^ (-H) * (1 + x) ^ (1 / 2 : ℝ)) := by
        have he1 : 3 * C_h * (a + 1) ^ 22 * Ps ^ (-H) * (1 + x) ^ (1 / 2 : ℝ) +
            (4 + C_ld * (a + 1) ^ k_ld) * C_h * (a + 1) ^ 22 * Ps ^ (-H) * (1 + x) ^ (1 / 2 : ℝ) +
            7 * 10 ^ 7 * (C_h + 1) * (a + 1) ^ 22 * Ps ^ (-H) * (1 + x) ^ (1 / 2 : ℝ) =
            ((7 * C_h + 7 * 10 ^ 7 * (C_h + 1)) * (a + 1) ^ 22 +
              C_ld * C_h * ((a + 1) ^ k_ld * (a + 1) ^ 22)) * (Ps ^ (-H) * (1 + x) ^ (1 / 2 : ℝ)) := by
          generalize (a + 1) = T; ring
        linarith only [htri, h1, h2, hreact_sum, he1]
      exact hsum.trans ((mul_le_mul_of_nonneg_right h12 hpos).trans_eq (by generalize (a + 1) = T; ring))
    -- Thermal component `|Fv x|`
    have hFv_bd : |Fv x| ≤ C_hot * (a + 1) ^ (max k_ld 4 + 22) * Ps ^ (-1 : ℝ) * (1 + x) ^ (1 / 2 : ℝ) := by
      have hlam_sum : |lam| + Ps ^ (-(H + 5)) ≤ (C_lam + 1) * (a + 1) ^ 4 * Ps ^ (-1 : ℝ) := by
        have h1 : |lam| ≤ C_lam * (a + 1) ^ 4 * Ps ^ (-1 : ℝ) := by
          rw [hPinv, ← div_eq_mul_inv]; exact hlam_le
        have h2 : Ps ^ (-(H + 5)) ≤ 1 * (a + 1) ^ 4 * Ps ^ (-1 : ℝ) := by
          have hp4 : (1 : ℝ) ≤ (a + 1) ^ 4 := one_le_pow₀ hT1
          have := mul_le_mul_of_nonneg_right hp4 (Real.rpow_nonneg hPs0.le (-1 : ℝ))
          linarith only [hPH5_1, this]
        linarith only [h1, h2]
      have h1 : |-(aDot * (x * v' x))| ≤
          3 * C_h * (C_lam + 1) * ((a + 1) ^ 4 * (a + 1) ^ 22) * Ps ^ (-1 : ℝ) * (1 + x) ^ (1 / 2 : ℝ) := by
        rw [abs_neg, abs_mul, abs_mul, abs_of_pos hx0]
        calc |aDot| * (x * |v' x|)
            ≤ 3 * (x * (C_h * (a + 1) ^ 22 * (|lam| + Ps ^ (-(H + 5))) * (1 + x) ^ (-(1 / 2 : ℝ)))) :=
              mul_le_mul haDot (mul_le_mul_of_nonneg_left hv'_h hx0.le) (by positivity) (by norm_num)
          _ = 3 * C_h * (a + 1) ^ 22 * (|lam| + Ps ^ (-(H + 5))) * (x * (1 + x) ^ (-(1 / 2 : ℝ))) := by
              generalize (a + 1) = T; ring
          _ ≤ 3 * C_h * (a + 1) ^ 22 * ((C_lam + 1) * (a + 1) ^ 4 * Ps ^ (-1 : ℝ)) * (1 + x) ^ (1 / 2 : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hlam_sum (by positivity)) hx_half (by positivity) (by positivity)
          _ = 3 * C_h * (C_lam + 1) * ((a + 1) ^ 4 * (a + 1) ^ 22) * Ps ^ (-1 : ℝ) * (1 + x) ^ (1 / 2 : ℝ) := by
              generalize (a + 1) = T; ring
      have h2 : |lamDot * v x| ≤
          C_ld * C_h * ((a + 1) ^ k_ld * (a + 1) ^ 22) * Ps ^ (-1 : ℝ) * (1 + x) ^ (1 / 2 : ℝ) := by
        rw [abs_mul]
        have hl : |lamDot| ≤ C_ld * (a + 1) ^ k_ld * Ps ^ (-1 : ℝ) := by
          rw [hPinv, ← div_eq_mul_inv]; exact hlamDot
        calc |lamDot| * |v x|
            ≤ (C_ld * (a + 1) ^ k_ld * Ps ^ (-1 : ℝ)) * (C_h * (a + 1) ^ 22 * (1 + x) ^ (1 / 4 : ℝ)) :=
              mul_le_mul hl hv_h (abs_nonneg _) (by positivity)
          _ ≤ (C_ld * (a + 1) ^ k_ld * Ps ^ (-1 : ℝ)) * (C_h * (a + 1) ^ 22 * (1 + x) ^ (1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq_half (by positivity)) (by positivity)
          _ = C_ld * C_h * ((a + 1) ^ k_ld * (a + 1) ^ 22) * Ps ^ (-1 : ℝ) * (1 + x) ^ (1 / 2 : ℝ) := by
              generalize (a + 1) = T; ring
      have h3 : |ν⁻¹ * (E x * wD x * u x)| + |rD x * v x| ≤
          14 * 10 ^ 7 * (C_h + 1) * (a + 1) ^ 22 * Ps ^ (-1 : ℝ) * (1 + x) ^ (1 / 2 : ℝ) := by
        have ha1 : |ν⁻¹ * (E x * wD x * u x)| ≤ 2 * |E x * wD x * u x| := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hν0)]
          exact mul_le_mul_of_nonneg_right hνi_le2 (abs_nonneg _)
        have ha2 : |rD x * v x| ≤ 2 * |ν * rD x * v x| := by
          have he : rD x * v x = ν⁻¹ * (ν * rD x * v x) := by field_simp [hν0.ne']
          rw [he, abs_mul, abs_of_pos (inv_pos.mpr hν0)]
          exact mul_le_mul_of_nonneg_right hνi_le2 (abs_nonneg _)
        have hPH3_1 : Ps ^ (-(H + 3)) ≤ Ps ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hPs1' (by linarith only [hH0])
        have hb1 : |E x * wD x * u x| ≤
            10800 * C_h * (a + 1) ^ 22 * Ps ^ (-1 : ℝ) * (1 + x) ^ (1 / 2 : ℝ) :=
          hEwDu.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPH3_1 (by positivity)) (by positivity))
        have hb2 : |ν * rD x * v x| ≤
            6 * 10 ^ 7 * C_h * (a + 1) ^ 22 * Ps ^ (-1 : ℝ) * (1 + x) ^ (1 / 2 : ℝ) :=
          hνrDv.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPH2_1 (by positivity)) (by positivity))
        have hpos : 0 ≤ (a + 1) ^ 22 * Ps ^ (-1 : ℝ) * (1 + x) ^ (1 / 2 : ℝ) := by positivity
        nlinarith only [ha1, ha2, hb1, hb2, hCh0, hpos]
      have htri : |Fv x| ≤ |-(aDot * (x * v' x))| + |lamDot * v x| +
          (|ν⁻¹ * (E x * wD x * u x)| + |rD x * v x|) := by
        unfold Fv forcingFv
        have a1 := abs_add_le (-(aDot * (x * v' x)) - lamDot * v x + ν⁻¹ * (E x * wD x * u x)) (rD x * v x)
        have a2 := abs_add_le (-(aDot * (x * v' x)) - lamDot * v x) (ν⁻¹ * (E x * wD x * u x))
        have a3 := abs_sub (-(aDot * (x * v' x))) (lamDot * v x)
        linarith only [a1, a2, a3]
      have h12 : 3 * C_h * (C_lam + 1) * ((a + 1) ^ 4 * (a + 1) ^ 22) +
          C_ld * C_h * ((a + 1) ^ k_ld * (a + 1) ^ 22) +
          14 * 10 ^ 7 * (C_h + 1) * (a + 1) ^ 22 ≤
          C_hot * (a + 1) ^ (max k_ld 4 + 22) := by
        have p1 := mul_le_mul_of_nonneg_left hT_422 (by positivity : 0 ≤ 3 * C_h * (C_lam + 1))
        have p2 := mul_le_mul_of_nonneg_left hT_k22 (by positivity : 0 ≤ C_ld * C_h)
        have p3 := mul_le_mul_of_nonneg_left hT_22 (by positivity : 0 ≤ 14 * 10 ^ 7 * (C_h + 1))
        have hcoeff : 3 * C_h * (C_lam + 1) + C_ld * C_h + 14 * 10 ^ 7 * (C_h + 1) ≤ C_hot := by
          simp only [C_hot]; nlinarith only [hCh0, hClam0, hCld0]
        calc 3 * C_h * (C_lam + 1) * ((a + 1) ^ 4 * (a + 1) ^ 22) +
              C_ld * C_h * ((a + 1) ^ k_ld * (a + 1) ^ 22) +
              14 * 10 ^ 7 * (C_h + 1) * (a + 1) ^ 22
            ≤ (3 * C_h * (C_lam + 1) + C_ld * C_h + 14 * 10 ^ 7 * (C_h + 1)) *
                (a + 1) ^ (max k_ld 4 + 22) := by linarith only [p1, p2, p3]
          _ ≤ C_hot * (a + 1) ^ (max k_ld 4 + 22) := mul_le_mul_of_nonneg_right hcoeff (by positivity)
      have hpos : 0 ≤ Ps ^ (-1 : ℝ) * (1 + x) ^ (1 / 2 : ℝ) := by positivity
      have hsum : |Fv x| ≤ (3 * C_h * (C_lam + 1) * ((a + 1) ^ 4 * (a + 1) ^ 22) +
          C_ld * C_h * ((a + 1) ^ k_ld * (a + 1) ^ 22) +
          14 * 10 ^ 7 * (C_h + 1) * (a + 1) ^ 22) * (Ps ^ (-1 : ℝ) * (1 + x) ^ (1 / 2 : ℝ)) := by
        have he1 : 3 * C_h * (C_lam + 1) * ((a + 1) ^ 4 * (a + 1) ^ 22) * Ps ^ (-1 : ℝ) * (1 + x) ^ (1 / 2 : ℝ) +
            C_ld * C_h * ((a + 1) ^ k_ld * (a + 1) ^ 22) * Ps ^ (-1 : ℝ) * (1 + x) ^ (1 / 2 : ℝ) +
            14 * 10 ^ 7 * (C_h + 1) * (a + 1) ^ 22 * Ps ^ (-1 : ℝ) * (1 + x) ^ (1 / 2 : ℝ) =
            (3 * C_h * (C_lam + 1) * ((a + 1) ^ 4 * (a + 1) ^ 22) +
              C_ld * C_h * ((a + 1) ^ k_ld * (a + 1) ^ 22) +
              14 * 10 ^ 7 * (C_h + 1) * (a + 1) ^ 22) * (Ps ^ (-1 : ℝ) * (1 + x) ^ (1 / 2 : ℝ)) := by
          generalize (a + 1) = T; ring
        linarith only [htri, h1, h2, h3, he1]
      exact hsum.trans ((mul_le_mul_of_nonneg_right h12 hpos).trans_eq (by generalize (a + 1) = T; ring))
    exact ⟨hFu_bd, hFv_bd, hreact_sum⟩
  exact ⟨hhot_mult, hhot_F⟩

/-- Strip integral bound `∫_{I_c..I_h} gw a x * E x ≤ 180 (K_h + 100) (a + 1)^3`. -/
lemma forcing_strip_E_int_le {a ν μ Ps Cq K_h : ℝ} {E F f f' : ℝ → ℝ}
    (ha : 0 < a) (ha800 : 800 ≤ a) (hν2 : ν < 1)
    (hDir : DirectHyp a ν μ Ps innerC0 Cq E F f f')
    (hPs1 : 100 ≤ Ps) (hKh20 : 100 ≤ K_h)
    (hP_xc_pos : 0 < xof Ps innerC0 (-(100 * Real.log Ps)))
    (hP_xc_le_xh : xof Ps innerC0 (-(100 * Real.log Ps)) ≤ xof Ps innerC0 (K_h * Real.log Ps))
    (hlogPs_le : Real.log Ps ≤ a + 1)
    (hP_aT : 102 * a * (a + 1) ≤ Ps)
    (hE_pos : ∀ x ≥ 0, 0 < E x) (hEc : ContinuousOn E (Ici 0)) :
    ∫ x in Ioi (0 : ℝ),
      (Icc (xof Ps innerC0 (-(100 * Real.log Ps))) (xof Ps innerC0 (K_h * Real.log Ps))).indicator
        (fun t => gw a t * E t) x ≤
      180 * (K_h + 100) * (a + 1) ^ 3 := by
  have hPs0 : 0 < Ps := by linarith only [hPs1]
  have hT0 : (0 : ℝ) < a + 1 := by linarith only [ha800]
  have hKh0 : (0 : ℝ) ≤ K_h := by linarith only [hKh20]
  have hc0_le2 : |innerC0| ≤ 2 := by
    have := innerC0_bounds
    exact abs_le.mpr ⟨by linarith only [this.1], by linarith only [this.2]⟩
  have hE_half : ∀ x ≥ 0, E x ≤ Ps ^ 2 / 2 := fun x hx => by
    nlinarith only [(hDir.hE x hx).2, hν2, sq_nonneg Ps]
  let x_c : ℝ := xof Ps innerC0 (-(100 * Real.log Ps))
  let x_h : ℝ := xof Ps innerC0 (K_h * Real.log Ps)
  have hsub : Icc x_c x_h ⊆ Ioi (0 : ℝ) := fun t ht => lt_of_lt_of_le hP_xc_pos ht.1
  rw [setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hsub]
  have hgw_xc : gw a x_c ≤ 360 * a ^ 2 / Ps := by
    have hxc_eq : x_c = 1 - (100 * Real.log Ps + innerC0) / Ps := by unfold x_c xof; ring
    have hδ1 : a * ((100 * Real.log Ps + innerC0) / Ps) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one hPs0]
      have h1 : 100 * Real.log Ps + innerC0 ≤ 102 * (a + 1) := by
        linarith only [hlogPs_le, (abs_le.mp hc0_le2).2, ha800]
      have h2 := mul_le_mul_of_nonneg_left h1 ha.le
      linarith only [h2, hP_aT]
    have hexp1 : -(a * x_c ^ 2) / 2 ≤ 1 - a / 2 := by
      rw [hxc_eq]
      nlinarith only [hδ1, sq_nonneg ((100 * Real.log Ps + innerC0) / Ps), ha]
    have hhm : Real.exp (-(a / 2)) ≤ 120 * a ^ 2 / Ps := by
      rw [le_div_iff₀ hPs0]; linarith only [hDir.hm1.2]
    have he3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith only [this]
    unfold gw
    calc Real.exp (-(a * x_c ^ 2) / 2) ≤ Real.exp (1 + -(a / 2)) :=
          Real.exp_le_exp.mpr (by linarith only [hexp1])
      _ = Real.exp 1 * Real.exp (-(a / 2)) := Real.exp_add _ _
      _ ≤ 3 * (120 * a ^ 2 / Ps) := mul_le_mul he3 hhm (Real.exp_pos _).le (by norm_num)
      _ = 360 * a ^ 2 / Ps := by ring
  have hmass : ∀ x ∈ Icc x_c x_h, gw a x * E x ≤ 180 * a ^ 2 * Ps := by
    intro x hx
    have hg : gw a x ≤ gw a x_c := gw_anti_x ha.le hP_xc_pos.le hx.1
    calc gw a x * E x ≤ (360 * a ^ 2 / Ps) * (Ps ^ 2 / 2) :=
          mul_le_mul (hg.trans hgw_xc) (hE_half x (hP_xc_pos.le.trans hx.1))
            (hE_pos x (hP_xc_pos.le.trans hx.1)).le (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg a)) hPs0.le)
      _ = 180 * a ^ 2 * Ps := by field_simp [hPs0.ne']; ring
  have hlen : x_h - x_c ≤ (K_h + 100) * (a + 1) / Ps := by
    have he : x_h - x_c = (K_h + 100) * Real.log Ps / Ps := by unfold x_h x_c xof; ring
    rw [he]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogPs_le (by linarith only [hKh0])) hPs0.le
  have h1 := setIntegral_Icc_le_const hP_xc_le_xh
    ((continuous_gw a).continuousOn.mul (hEc.mono fun t (ht : t ∈ Icc x_c x_h) => hP_xc_pos.le.trans ht.1)) hmass
  have ha2 : a ^ 2 ≤ (a + 1) ^ 2 := pow_le_pow_left₀ ha.le (by linarith only) 2
  calc ∫ x in Icc x_c x_h, gw a x * E x
      ≤ 180 * a ^ 2 * Ps * (x_h - x_c) := h1
    _ ≤ 180 * a ^ 2 * Ps * ((K_h + 100) * (a + 1) / Ps) :=
        mul_le_mul_of_nonneg_left hlen (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg a)) hPs0.le)
    _ = 180 * (K_h + 100) * (a ^ 2 * (a + 1)) := by field_simp [hPs0.ne']
    _ ≤ 180 * (K_h + 100) * ((a + 1) ^ 2 * (a + 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha2 hT0.le) (by linarith only [hKh0])
    _ = 180 * (K_h + 100) * (a + 1) ^ 3 := by ring

/-- Pure arithmetic combination of the four `L²` integral bounds into `C_B * (a + 1)^27`. -/
private lemma forcing_CB_sq_combine {a K_h N_col N_mode C_h I_sq u_sq v_sq I_s I_p : ℝ}
    (ha800 : 800 ≤ a) (hKh20 : 100 ≤ K_h) (hNcol0 : 0 < N_col) (hNmode0 : 0 ≤ N_mode) (hCh0 : 0 ≤ C_h)
    (hu : u_sq ≤ (N_col * (a + 1) ^ 2) ^ 2) (hv : v_sq ≤ (N_col * (a + 1) ^ 2) ^ 2)
    (hIs : I_s ≤ 180 * (K_h + 100) * (a + 1) ^ 3) (hIp : I_p ≤ 48)
    (hmono : I_sq ≤ 2 * u_sq + 2 * v_sq +
      (9 * 10 ^ 6 * (K_h + 1) * N_mode * (a + 1) ^ 24) ^ 2 * I_s +
      (3 * 10 ^ 7 * (C_h + 1) * (a + 1) ^ 22) ^ 2 * I_p) :
    I_sq ≤ (10 ^ 10 * (K_h + 1) ^ 2 * (N_col + N_mode + C_h + 1) * (a + 1) ^ 27) ^ 2 := by
  have hT1 : (1 : ℝ) ≤ a + 1 := by linarith only [ha800]
  have hT0 : (0 : ℝ) < a + 1 := by linarith only [ha800]
  have hKh0 : (0 : ℝ) ≤ K_h := by linarith only [hKh20]
  have hT54_0 : 0 ≤ (a + 1) ^ 54 := pow_nonneg hT0.le 54
  have hK40 : 0 ≤ (K_h + 1) ^ 4 := pow_nonneg (by linarith only [hKh0]) 4
  have h1 : 2 * u_sq + 2 * v_sq ≤ (4 * N_col ^ 2) * (a + 1) ^ 54 := by
    have hp : (a + 1) ^ 4 ≤ (a + 1) ^ 54 := pow_le_pow_right₀ hT1 (by norm_num)
    have h4 : 4 * (N_col * (a + 1) ^ 2) ^ 2 = (4 * N_col ^ 2) * (a + 1) ^ 4 := by ring
    calc 2 * u_sq + 2 * v_sq ≤ 4 * (N_col * (a + 1) ^ 2) ^ 2 := by linarith only [hu, hv]
      _ = (4 * N_col ^ 2) * (a + 1) ^ 4 := h4
      _ ≤ (4 * N_col ^ 2) * (a + 1) ^ 54 :=
          mul_le_mul_of_nonneg_left hp (mul_nonneg (by norm_num) (sq_nonneg N_col))
  have h2 : (9 * 10 ^ 6 * (K_h + 1) * N_mode * (a + 1) ^ 24) ^ 2 * I_s ≤
      (3 * 10 ^ 16 * (K_h + 1) ^ 4 * N_mode ^ 2) * (a + 1) ^ 54 := by
    have hKh_le : K_h + 100 ≤ 2 * (K_h + 1) ^ 2 := by nlinarith only [hKh20]
    have hp : (a + 1) ^ 51 ≤ (a + 1) ^ 54 := pow_le_pow_right₀ hT1 (by norm_num)
    have hT3_0 : 0 ≤ (a + 1) ^ 3 := pow_nonneg hT0.le 3
    have hc_le : (9 * 10 ^ 6 : ℝ) ^ 2 * (180 * 2) ≤ 3 * 10 ^ 16 := by norm_num
    have hrew : (9 * 10 ^ 6 * (K_h + 1) * N_mode * (a + 1) ^ 24) ^ 2 *
        (180 * (2 * (K_h + 1) ^ 2) * (a + 1) ^ 3) =
        ((9 * 10 ^ 6 : ℝ) ^ 2 * (180 * 2)) * ((K_h + 1) ^ 4 * N_mode ^ 2) * (a + 1) ^ 51 := by
      rw [mul_pow, mul_pow, mul_pow, ← pow_mul]
      have hpow : (a + 1) ^ (24 * 2) * (a + 1) ^ 3 = (a + 1) ^ 51 := by rw [← pow_add]
      have hkpow : (K_h + 1) ^ 2 * (K_h + 1) ^ 2 = (K_h + 1) ^ 4 := by rw [← pow_add]
      have hstep : (9 * 10 ^ 6 : ℝ) ^ 2 * (K_h + 1) ^ 2 * N_mode ^ 2 * (a + 1) ^ (24 * 2) *
          (180 * (2 * (K_h + 1) ^ 2) * (a + 1) ^ 3) =
          ((9 * 10 ^ 6 : ℝ) ^ 2 * (180 * 2)) * ((K_h + 1) ^ 2 * (K_h + 1) ^ 2 * N_mode ^ 2) *
            ((a + 1) ^ (24 * 2) * (a + 1) ^ 3) := by
        generalize (9 * 10 ^ 6 : ℝ) ^ 2 = c9; generalize (K_h + 1) ^ 2 = K2
        generalize (a + 1) ^ (24 * 2) = A48; generalize (a + 1) ^ 3 = A3; ring
      rw [hstep, hkpow, hpow]
    calc (9 * 10 ^ 6 * (K_h + 1) * N_mode * (a + 1) ^ 24) ^ 2 * I_s
        ≤ (9 * 10 ^ 6 * (K_h + 1) * N_mode * (a + 1) ^ 24) ^ 2 * (180 * (K_h + 100) * (a + 1) ^ 3) :=
          mul_le_mul_of_nonneg_left hIs (sq_nonneg _)
      _ ≤ (9 * 10 ^ 6 * (K_h + 1) * N_mode * (a + 1) ^ 24) ^ 2 * (180 * (2 * (K_h + 1) ^ 2) * (a + 1) ^ 3) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hKh_le (by norm_num)) hT3_0) (sq_nonneg _)
      _ = ((9 * 10 ^ 6 : ℝ) ^ 2 * (180 * 2)) * ((K_h + 1) ^ 4 * N_mode ^ 2) * (a + 1) ^ 51 := hrew
      _ ≤ (3 * 10 ^ 16) * ((K_h + 1) ^ 4 * N_mode ^ 2) * (a + 1) ^ 54 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hc_le (mul_nonneg hK40 (sq_nonneg N_mode)))
            hp (pow_nonneg hT0.le 51) (mul_nonneg (by norm_num) (mul_nonneg hK40 (sq_nonneg N_mode)))
      _ = (3 * 10 ^ 16 * (K_h + 1) ^ 4 * N_mode ^ 2) * (a + 1) ^ 54 := by
          rw [← mul_assoc (3 * 10 ^ 16)]
  have h3 : (3 * 10 ^ 7 * (C_h + 1) * (a + 1) ^ 22) ^ 2 * I_p ≤
      (5 * 10 ^ 16 * (C_h + 1) ^ 2) * (a + 1) ^ 54 := by
    have hp : (a + 1) ^ 44 ≤ (a + 1) ^ 54 := pow_le_pow_right₀ hT1 (by norm_num)
    have hc_le : (3 * 10 ^ 7 : ℝ) ^ 2 * 48 ≤ 5 * 10 ^ 16 := by norm_num
    have hrew : (3 * 10 ^ 7 * (C_h + 1) * (a + 1) ^ 22) ^ 2 * 48 =
        ((3 * 10 ^ 7 : ℝ) ^ 2 * 48) * (C_h + 1) ^ 2 * (a + 1) ^ 44 := by
      rw [mul_pow, mul_pow, ← pow_mul]
      generalize (3 * 10 ^ 7 : ℝ) ^ 2 = c3; generalize (a + 1) ^ (22 * 2) = A44; ring
    calc (3 * 10 ^ 7 * (C_h + 1) * (a + 1) ^ 22) ^ 2 * I_p
        ≤ (3 * 10 ^ 7 * (C_h + 1) * (a + 1) ^ 22) ^ 2 * 48 := mul_le_mul_of_nonneg_left hIp (sq_nonneg _)
      _ = ((3 * 10 ^ 7 : ℝ) ^ 2 * 48) * (C_h + 1) ^ 2 * (a + 1) ^ 44 := hrew
      _ ≤ (5 * 10 ^ 16) * (C_h + 1) ^ 2 * (a + 1) ^ 54 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hc_le (sq_nonneg _))
            hp (pow_nonneg hT0.le 44) (mul_nonneg (by norm_num) (sq_nonneg _))
  have hsum_c : 4 * N_col ^ 2 + 3 * 10 ^ 16 * (K_h + 1) ^ 4 * N_mode ^ 2 +
      5 * 10 ^ 16 * (C_h + 1) ^ 2 ≤ (10 ^ 10 * (K_h + 1) ^ 2 * (N_col + N_mode + C_h + 1)) ^ 2 := by
    have hK4 : (1 : ℝ) ≤ (K_h + 1) ^ 4 := one_le_pow₀ (by linarith only [hKh20])
    have hS1 : N_col ^ 2 ≤ (N_col + N_mode + C_h + 1) ^ 2 :=
      pow_le_pow_left₀ hNcol0.le (by linarith only [hNmode0, hCh0]) 2
    have hS2 : N_mode ^ 2 ≤ (N_col + N_mode + C_h + 1) ^ 2 :=
      pow_le_pow_left₀ hNmode0 (by linarith only [hNcol0, hCh0]) 2
    have hS3 : (C_h + 1) ^ 2 ≤ (N_col + N_mode + C_h + 1) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [hCh0]) (by linarith only [hNcol0, hNmode0]) 2
    have hA : 4 * N_col ^ 2 ≤ 4 * ((K_h + 1) ^ 4 * (N_col + N_mode + C_h + 1) ^ 2) := by
      have := mul_le_mul hK4 hS1 (sq_nonneg N_col) hK40; linarith only [this]
    have hB : 3 * 10 ^ 16 * (K_h + 1) ^ 4 * N_mode ^ 2 ≤
        (3 * 10 ^ 16) * ((K_h + 1) ^ 4 * (N_col + N_mode + C_h + 1) ^ 2) := by
      rw [mul_assoc (3 * 10 ^ 16)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS2 hK40) (by norm_num)
    have hC : 5 * 10 ^ 16 * (C_h + 1) ^ 2 ≤
        (5 * 10 ^ 16) * ((K_h + 1) ^ 4 * (N_col + N_mode + C_h + 1) ^ 2) := by
      have := mul_le_mul hK4 hS3 (sq_nonneg (C_h + 1)) hK40
      rw [one_mul] at this
      exact mul_le_mul_of_nonneg_left this (by norm_num)
    have hc_sum : (4 : ℝ) + 3 * 10 ^ 16 + 5 * 10 ^ 16 ≤ (10 ^ 10 : ℝ) ^ 2 := by norm_num
    have hsq_eq : (10 ^ 10 : ℝ) ^ 2 * ((K_h + 1) ^ 4 * (N_col + N_mode + C_h + 1) ^ 2) =
        (10 ^ 10 * (K_h + 1) ^ 2 * (N_col + N_mode + C_h + 1)) ^ 2 := by
      have hk4 : ((K_h + 1) ^ 2) ^ 2 = (K_h + 1) ^ 4 := by rw [← pow_mul]
      rw [mul_pow, mul_pow, hk4, mul_assoc]
    calc 4 * N_col ^ 2 + 3 * 10 ^ 16 * (K_h + 1) ^ 4 * N_mode ^ 2 + 5 * 10 ^ 16 * (C_h + 1) ^ 2
        ≤ 4 * ((K_h + 1) ^ 4 * (N_col + N_mode + C_h + 1) ^ 2) +
            (3 * 10 ^ 16) * ((K_h + 1) ^ 4 * (N_col + N_mode + C_h + 1) ^ 2) +
            (5 * 10 ^ 16) * ((K_h + 1) ^ 4 * (N_col + N_mode + C_h + 1) ^ 2) :=
          add_le_add (add_le_add hA hB) hC
      _ = (4 + 3 * 10 ^ 16 + 5 * 10 ^ 16) * ((K_h + 1) ^ 4 * (N_col + N_mode + C_h + 1) ^ 2) := by
          rw [← add_mul, ← add_mul]
      _ ≤ (10 ^ 10 : ℝ) ^ 2 * ((K_h + 1) ^ 4 * (N_col + N_mode + C_h + 1) ^ 2) :=
          mul_le_mul_of_nonneg_right hc_sum (mul_nonneg hK40 (sq_nonneg _))
      _ = (10 ^ 10 * (K_h + 1) ^ 2 * (N_col + N_mode + C_h + 1)) ^ 2 := hsq_eq
  calc I_sq ≤ (2 * u_sq + 2 * v_sq) +
        (9 * 10 ^ 6 * (K_h + 1) * N_mode * (a + 1) ^ 24) ^ 2 * I_s +
        (3 * 10 ^ 7 * (C_h + 1) * (a + 1) ^ 22) ^ 2 * I_p := by
        simpa only [add_assoc] using hmono
    _ ≤ (4 * N_col ^ 2) * (a + 1) ^ 54 +
        (3 * 10 ^ 16 * (K_h + 1) ^ 4 * N_mode ^ 2) * (a + 1) ^ 54 +
        (5 * 10 ^ 16 * (C_h + 1) ^ 2) * (a + 1) ^ 54 := add_le_add (add_le_add h1 h2) h3
    _ = (4 * N_col ^ 2 + 3 * 10 ^ 16 * (K_h + 1) ^ 4 * N_mode ^ 2 + 5 * 10 ^ 16 * (C_h + 1) ^ 2) *
        (a + 1) ^ 54 := by rw [← add_mul, ← add_mul]
    _ ≤ (10 ^ 10 * (K_h + 1) ^ 2 * (N_col + N_mode + C_h + 1)) ^ 2 * (a + 1) ^ 54 :=
        mul_le_mul_of_nonneg_right hsum_c hT54_0
    _ = (10 ^ 10 * (K_h + 1) ^ 2 * (N_col + N_mode + C_h + 1) * (a + 1) ^ 27) ^ 2 := by
        symm; rw [mul_pow, show ((a + 1) ^ 27) ^ 2 = (a + 1) ^ 54 by rw [← pow_mul]]

/-- Global `X²` norm bound for `forcingVec` from the `𝓑_β φ` bound. -/
private lemma forcing_F_norm_at
    {a ν μ Ps C_ld N_col N_D_dil C_B aDot μDot lamDot : ℝ} {k_ld : ℕ}
    {wD rD : ℝ → ℝ} (Pr : CoupledProfile)
    (ha : 0 < a) (ha800 : 800 ≤ a) (hν1 : 1 / 2 ≤ ν) (hPs1 : 100 ≤ Ps) (hμ1 : μ ≤ 1)
    (hCld0 : 0 ≤ C_ld) (hNcol0 : 0 < N_col) (hNDdil0 : 0 ≤ N_D_dil) (hCB0 : 0 ≤ C_B)
    (hE_pos : ∀ x ≥ 0, 0 < Pr.E x) (hE_le : ∀ x ≥ 0, Pr.E x ≤ Ps ^ 2)
    (haDot : |aDot| ≤ 3) (hμDot : |μDot| ≤ 4 * μ)
    (hlamDot : |lamDot| ≤ C_ld * (a + 1) ^ k_ld / Ps)
    (φ : (ouDomain ha).prod (ouDomain ha))
    (hφ_norm : ‖(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ N_col * (a + 1) ^ 2)
    (hφ_dil1 : ‖dilOp ha ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1,
      (Submodule.mem_prod.mp φ.2).1⟩‖ ≤ N_D_dil * (a + 1) ^ 24)
    (hφ_dil2 : ‖dilOp ha ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2,
      (Submodule.mem_prod.mp φ.2).2⟩‖ ≤ N_D_dil * (a + 1) ^ 24)
    (hB_norm : ‖R10.toLpOU a (fun x => (forcingReactDensity ν Pr.E wD rD
      (fun t => (ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 t).re)
      (fun t => (ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 t).re) x : ℂ))‖ ≤
      C_B * (a + 1) ^ 27) :
    ‖forcingVec ha Pr ν aDot μDot lamDot wD rD φ‖ ≤
      (3 * N_D_dil + (4 + C_ld) * N_col + 2 * C_B) * (a + 1) ^ (max k_ld 27 + 2) * Ps := by
  have hν0 : 0 < ν := by linarith only [hν1]
  have hPs0 : 0 < Ps := by linarith only [hPs1]
  have hPs1' : 1 ≤ Ps := by linarith only [hPs1]
  have hT1 : (1 : ℝ) ≤ a + 1 := by linarith only [ha800]
  have hT0 : (0 : ℝ) < a + 1 := by linarith only [ha800]
  have hνi_le2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith only [hν1]
  unfold forcingVec
  refine (norm_add_le _ _).trans ?_
  have hord := norm_forcingOrd_le ha aDot μDot lamDot φ
  have hmax_dil : max ‖dilOp ha ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1,
      (Submodule.mem_prod.mp φ.2).1⟩‖
      ‖dilOp ha ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2,
      (Submodule.mem_prod.mp φ.2).2⟩‖ ≤ N_D_dil * (a + 1) ^ 24 :=
    max_le hφ_dil1 hφ_dil2
  have hld_le : |lamDot| ≤ C_ld * (a + 1) ^ k_ld :=
    hlamDot.trans (div_le_self (mul_nonneg hCld0 (pow_nonneg hT0.le k_ld)) hPs1')
  have hμd_le : |μDot| ≤ 4 := hμDot.trans (by linarith only [hμ1])
  have hord_bd : ‖forcingOrd ha aDot μDot lamDot φ‖ ≤
      (3 * N_D_dil + (4 + C_ld) * N_col) * (a + 1) ^ (max k_ld 27 + 2) * Ps := by
    have ht1 : |aDot| * max ‖dilOp ha ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1,
        (Submodule.mem_prod.mp φ.2).1⟩‖
        ‖dilOp ha ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2,
        (Submodule.mem_prod.mp φ.2).2⟩‖ ≤
        3 * N_D_dil * (a + 1) ^ (max k_ld 27 + 2) * Ps := by
      have hp : (a + 1) ^ 24 ≤ (a + 1) ^ (max k_ld 27 + 2) := pow_le_pow_right₀ hT1 (by omega)
      have h1 := mul_le_mul haDot hmax_dil (le_trans (norm_nonneg _) (le_max_left _ _)) (by norm_num)
      have h2 : 3 * (N_D_dil * (a + 1) ^ 24) ≤ 3 * N_D_dil * (a + 1) ^ (max k_ld 27 + 2) := by
        have := mul_le_mul_of_nonneg_left hp (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hNDdil0)
        linarith only [this]
      exact (h1.trans h2).trans (le_mul_of_one_le_right
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hNDdil0) (pow_nonneg hT0.le _)) hPs1')
    have ht2 : (|μDot| + |lamDot|) * ‖(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤
        (4 + C_ld) * N_col * (a + 1) ^ (max k_ld 27 + 2) * Ps := by
      have hk : (a + 1) ^ k_ld * (a + 1) ^ 2 ≤ (a + 1) ^ (max k_ld 27 + 2) := by
        rw [← pow_add]; exact pow_le_pow_right₀ hT1 (by omega)
      have h1k : (1 : ℝ) ≤ (a + 1) ^ k_ld := one_le_pow₀ hT1
      have hsum : |μDot| + |lamDot| ≤ (4 + C_ld) * (a + 1) ^ k_ld := by nlinarith only [hμd_le, hld_le, h1k]
      have h1 := mul_le_mul hsum hφ_norm (norm_nonneg _)
        (mul_nonneg (by linarith only [hCld0]) (pow_nonneg hT0.le _))
      have h2 : ((4 + C_ld) * (a + 1) ^ k_ld) * (N_col * (a + 1) ^ 2) ≤
          (4 + C_ld) * N_col * (a + 1) ^ (max k_ld 27 + 2) := by
        calc ((4 + C_ld) * (a + 1) ^ k_ld) * (N_col * (a + 1) ^ 2)
            = (4 + C_ld) * N_col * ((a + 1) ^ k_ld * (a + 1) ^ 2) := by ring
          _ ≤ (4 + C_ld) * N_col * (a + 1) ^ (max k_ld 27 + 2) :=
              mul_le_mul_of_nonneg_left hk (mul_nonneg (by linarith only [hCld0]) hNcol0.le)
      exact (h1.trans h2).trans (le_mul_of_one_le_right
        (mul_nonneg (mul_nonneg (by linarith only [hCld0]) hNcol0.le) (pow_nonneg hT0.le _)) hPs1')
    have h1 := hord.trans (add_le_add ht1 ht2)
    linarith only [h1]
  have hburn_bd : ‖R10.burnSource ν Pr (R10.toLpOU a (fun x => (forcingReactDensity ν Pr.E wD rD
      (fun t => (ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 t).re)
      (fun t => (ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 t).re) x : ℂ)))‖ ≤
      2 * C_B * (a + 1) ^ (max k_ld 27 + 2) * Ps := by
    have hSE_op : ∀ h : Lp ℂ 2 (ouMeasure a),
        ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h‖ ≤ Ps * ‖h‖ := by
      intro h
      have hsq : ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h‖ ^ 2 ≤ (Ps * ‖h‖) ^ 2 := by
        rw [norm_sq_eq_integral, mul_pow, norm_sq_eq_integral, ← integral_const_mul]
        have hpos : ∀ᵐ x ∂(ouMeasure a), 0 < x :=
          (withDensity_absolutelyContinuous _ _) (ae_restrict_mem measurableSet_Ioi)
        have h1 : Integrable (fun x => ‖((Pr.SE.op h : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) x‖ ^ 2) (ouMeasure a) :=
          (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
        have h2 : Integrable (fun x => Ps ^ 2 * ‖(h : ℝ → ℂ) x‖ ^ 2) (ouMeasure a) :=
          ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)).const_mul _
        refine integral_mono_ae h1 h2 ?_
        filter_upwards [Pr.SE.op_ae (μ := ouMeasure a) h, hpos] with x hx hxp
        rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
        change |√(Pr.E x)| ^ 2 * ‖(h : ℝ → ℂ) x‖ ^ 2 ≤ Ps ^ 2 * ‖(h : ℝ → ℂ) x‖ ^ 2
        rw [sq_abs, Real.sq_sqrt (hE_pos x hxp.le).le]
        exact mul_le_mul_of_nonneg_right (hE_le x hxp.le) (sq_nonneg _)
      exact le_of_pow_le_pow_left₀ (by norm_num) (mul_nonneg hPs0.le (norm_nonneg h)) hsq
    have hCr : ‖R10.burnSource (a := a) ν Pr‖ ≤ 2 * Ps := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by linarith only [hPs0]) fun h => ?_
      rw [R10.burnSource_apply, Prod.norm_def, norm_neg, norm_smul]
      have h1 := hSE_op h
      have hν_n : ‖((ν : ℂ)⁻¹)‖ ≤ 2 := by
        rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν0]; exact hνi_le2
      refine max_le (by nlinarith only [h1, norm_nonneg h, hPs0]) ?_
      calc ‖((ν : ℂ)⁻¹)‖ * ‖(Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) h‖
          ≤ 2 * (Ps * ‖h‖) := mul_le_mul hν_n h1 (norm_nonneg _) (by norm_num)
        _ = 2 * Ps * ‖h‖ := by ring
    have hp : (a + 1) ^ 27 ≤ (a + 1) ^ (max k_ld 27 + 2) := pow_le_pow_right₀ hT1 (by omega)
    calc ‖R10.burnSource ν Pr (R10.toLpOU a _)‖
        ≤ ‖R10.burnSource (a := a) ν Pr‖ * ‖R10.toLpOU a _‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (2 * Ps) * (C_B * (a + 1) ^ 27) :=
          mul_le_mul hCr hB_norm (norm_nonneg _) (by linarith only [hPs0])
      _ = 2 * C_B * (a + 1) ^ 27 * Ps := by generalize (a + 1) = T; ring
      _ ≤ 2 * C_B * (a + 1) ^ (max k_ld 27 + 2) * Ps :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by linarith only [hCB0])) hPs0.le
  have hsum := add_le_add hord_bd hburn_bd
  have heq : (3 * N_D_dil + (4 + C_ld) * N_col) * (a + 1) ^ (max k_ld 27 + 2) * Ps +
      2 * C_B * (a + 1) ^ (max k_ld 27 + 2) * Ps =
      (3 * N_D_dil + (4 + C_ld) * N_col + 2 * C_B) * (a + 1) ^ (max k_ld 27 + 2) * Ps := by
    generalize (a + 1) = T; ring
  linarith only [hsum, heq]

set_option maxHeartbeats 800000 in
/-- Global `L²` norm bounds for `𝓑_β φ` and `forcingVec` (`centralenvv4:forcing`). -/
private lemma forcing_L2_at
    {a ν μ Ps Cq K_h C_ld N_col N_mode C_h N_D_dil aDot μDot lamDot : ℝ} {k_ld : ℕ}
    {E F f f' wD rD : ℝ → ℝ} (Pr : CoupledProfile)
    (ha : 0 < a) (ha800 : 800 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hDir : DirectHyp a ν μ Ps innerC0 Cq E F f f')
    (hPE : Pr.E = E)
    (hPs1 : 100 ≤ Ps) (hμ1 : μ ≤ 1) (hKh20 : 100 ≤ K_h)
    (hCld0 : 0 ≤ C_ld) (hNcol0 : 0 < N_col) (hNmode0 : 0 ≤ N_mode)
    (hCh0 : 0 ≤ C_h) (hNDdil0 : 0 ≤ N_D_dil)
    (hP_xc_pos : 0 < xof Ps innerC0 (-(100 * Real.log Ps)))
    (hP_xc_le_xh : xof Ps innerC0 (-(100 * Real.log Ps)) ≤ xof Ps innerC0 (K_h * Real.log Ps))
    (hlogPs_le : Real.log Ps ≤ a + 1)
    (hP_aT : 102 * a * (a + 1) ≤ Ps)
    (hE_pos : ∀ x ≥ 0, 0 < E x)
    (hEc : ContinuousOn E (Ici 0))
    (hEwD_cont : ContinuousOn (fun x => E x * wD x) (Ici 0))
    (hrD_cont : ContinuousOn rD (Ici 0))
    (haDot : |aDot| ≤ 3) (hμDot : |μDot| ≤ 4 * μ)
    (hlamDot : |lamDot| ≤ C_ld * (a + 1) ^ k_ld / Ps)
    (φ : (ouDomain ha).prod (ouDomain ha))
    (hstar : star (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) =
      (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hφ_norm : ‖(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ N_col * (a + 1) ^ 2)
    (hφ_dil1 : ‖dilOp ha ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1,
      (Submodule.mem_prod.mp φ.2).1⟩‖ ≤ N_D_dil * (a + 1) ^ 24)
    (hφ_dil2 : ‖dilOp ha ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2,
      (Submodule.mem_prod.mp φ.2).2⟩‖ ≤ N_D_dil * (a + 1) ^ 24)
    (hcold_mult : ∀ x ∈ Icc 0 (xof Ps innerC0 (-(100 * Real.log Ps))),
      |E x * wD x| + |ν * rD x| ≤ 1 ∧
      |forcingReactDensity ν E wD rD
        (fun x => (ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re)
        (fun x => (ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re) x| ≤
          |(ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re| +
          |(ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re|)
    (hstrip_mult : ∀ x ∈ Icc (xof Ps innerC0 (-(100 * Real.log Ps))) (xof Ps innerC0 (K_h * Real.log Ps)),
      |wD x| ≤ 42000 * (K_h + 1) * (a + 1) ∧
      |ν * rD x| ≤ 42000 * (K_h + 1) * (a + 1) * (E x * f x) ∧
      |forcingReactDensity ν E wD rD
        (fun x => (ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re)
        (fun x => (ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re) x| ≤
          9 * 10 ^ 6 * (K_h + 1) * N_mode * (a + 1) ^ 24 * √(E x))
    (hhot_mult : ∀ x ≥ xof Ps innerC0 (K_h * Real.log Ps),
      |forcingReactDensity ν E wD rD
        (fun x => (ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re)
        (fun x => (ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re) x| ≤
          3 * 10 ^ 7 * (C_h + 1) * (a + 1) ^ 22 * (1 + x) ^ 2) :
    let u : ℝ → ℝ := fun x => (ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re
    let v : ℝ → ℝ := fun x => (ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re
    let hB_fn : ℝ → ℂ := fun x => (forcingReactDensity ν Pr.E wD rD u v x : ℂ)
    let C_B : ℝ := 10 ^ 10 * (K_h + 1) ^ 2 * (N_col + N_mode + C_h + 1)
    let C_F : ℝ := 3 * N_D_dil + (4 + C_ld) * N_col + 2 * C_B
    MemLp hB_fn 2 (ouMeasure a) ∧
    ‖R10.toLpOU a hB_fn‖ ≤ C_B * (a + 1) ^ 27 ∧
    ‖forcingVec ha Pr ν aDot μDot lamDot wD rD φ‖ ≤ C_F * (a + 1) ^ (max k_ld 27 + 2) * Ps := by
  intro u v hB_fn C_B C_F
  have hT0 : (0 : ℝ) < a + 1 := by linarith only [ha800]
  let φ1 : ouDomain ha := ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1,
    (Submodule.mem_prod.mp φ.2).1⟩
  let φ2 : ouDomain ha := ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2,
    (Submodule.mem_prod.mp φ.2).2⟩
  obtain ⟨h1_0, _⟩ := ouRep_re_of_star ha φ1 (congrArg Prod.fst hstar)
  obtain ⟨h2_0, _⟩ := ouRep_re_of_star ha φ2 (congrArg Prod.snd hstar)
  have hu_abs : ∀ x ≥ 0, |u x| = ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ :=
    fun x hx => (h1_0 x hx).2.symm
  have hv_abs : ∀ x ≥ 0, |v x| = ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ :=
    fun x hx => (h2_0 x hx).2.symm
  have huc : ContinuousOn u (Ici 0) :=
    Complex.continuous_re.comp_continuousOn (ouRep_spec ha (mem_formDomain_of_ouDomain ha φ1)).1
  have hvc : ContinuousOn v (Ici 0) :=
    Complex.continuous_re.comp_continuousOn (ouRep_spec ha (mem_formDomain_of_ouDomain ha φ2)).1
  let x_c : ℝ := xof Ps innerC0 (-(100 * Real.log Ps))
  let x_h : ℝ := xof Ps innerC0 (K_h * Real.log Ps)
  have hB_cont : ContinuousOn (fun x => forcingReactDensity ν E wD rD u v x) (Ici 0) := by
    unfold forcingReactDensity
    exact ((hEwD_cont.mul huc).add ((continuousOn_const.mul hrD_cont).mul hvc)).div
      (Real.continuous_sqrt.comp_continuousOn hEc) (fun x hx => (Real.sqrt_pos.mpr (hE_pos x hx)).ne')
  have hB_meas : AEStronglyMeasurable hB_fn (ouMeasure a) := by
    have hc : ContinuousOn hB_fn (Ioi 0) := by
      have heq : EqOn hB_fn (fun x => (forcingReactDensity ν E wD rD u v x : ℂ)) (Ioi 0) :=
        fun x _ => by simp only [hB_fn, hPE]
      exact (Complex.continuous_ofReal.comp_continuousOn (hB_cont.mono Ioi_subset_Ici_self)).congr heq
    exact (hc.aestronglyMeasurable measurableSet_Ioi).mono_ac (withDensity_absolutelyContinuous _ _)
  let M_s : ℝ := 9 * 10 ^ 6 * (K_h + 1) * N_mode * (a + 1) ^ 24
  let M_h : ℝ := 3 * 10 ^ 7 * (C_h + 1) * (a + 1) ^ 22
  have hI_poly4 := integral_gw_poly4_le ha800
  have hI_u : IntegrableOn (fun x => gw a x * u x ^ 2) (Ioi 0) := by
    have hm := memLp_ouRep ha φ1
    have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
    refine (integrableOn_ouW_mul ha hi).congr_fun (fun x hx => ?_) measurableSet_Ioi
    change ouW a x * ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ^ 2 = gw a x * u x ^ 2
    rw [ouW_eq_gw a x, ← hu_abs x (mem_Ioi.mp hx).le, sq_abs]
  have hI_v : IntegrableOn (fun x => gw a x * v x ^ 2) (Ioi 0) := by
    have hm := memLp_ouRep ha φ2
    have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
    refine (integrableOn_ouW_mul ha hi).congr_fun (fun x hx => ?_) measurableSet_Ioi
    change ouW a x * ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ^ 2 = gw a x * v x ^ 2
    rw [ouW_eq_gw a x, ← hv_abs x (mem_Ioi.mp hx).le, sq_abs]
  have hI_strip : IntegrableOn (fun x => (Icc x_c x_h).indicator (fun t => gw a t * E t) x) (Ioi 0) := by
    have hc : IntegrableOn (fun t => gw a t * E t) (Icc x_c x_h) :=
      ((continuous_gw a).continuousOn.mul
        (hEc.mono fun t (ht : t ∈ Icc x_c x_h) => hP_xc_pos.le.trans ht.1)).integrableOn_compact isCompact_Icc
    exact ((integrable_indicator_iff measurableSet_Icc).2 hc).integrableOn
  have hI_1 : IntegrableOn (fun x => 2 * (gw a x * u x ^ 2)) (Ioi 0) := hI_u.const_mul 2
  have hI_2 : IntegrableOn (fun x => 2 * (gw a x * v x ^ 2)) (Ioi 0) := hI_v.const_mul 2
  have hI_3 : IntegrableOn (fun x => M_s ^ 2 * (Icc x_c x_h).indicator (fun t => gw a t * E t) x) (Ioi 0) :=
    hI_strip.const_mul (M_s ^ 2)
  have hI_4 : IntegrableOn (fun x => M_h ^ 2 * (gw a x * (1 + x) ^ 4)) (Ioi 0) :=
    hI_poly4.1.const_mul (M_h ^ 2)
  have hI_12 : IntegrableOn (fun x => 2 * (gw a x * u x ^ 2) + 2 * (gw a x * v x ^ 2)) (Ioi 0) :=
    hI_1.add hI_2
  have hI_123 : IntegrableOn (fun x => 2 * (gw a x * u x ^ 2) + 2 * (gw a x * v x ^ 2) +
      M_s ^ 2 * (Icc x_c x_h).indicator (fun t => gw a t * E t) x) (Ioi 0) :=
    hI_12.add hI_3
  have hG_int : IntegrableOn (fun x => 2 * (gw a x * u x ^ 2) + 2 * (gw a x * v x ^ 2) +
      M_s ^ 2 * (Icc x_c x_h).indicator (fun t => gw a t * E t) x +
      M_h ^ 2 * (gw a x * (1 + x) ^ 4)) (Ioi 0) :=
    hI_123.add hI_4
  have hpt_sq : ∀ x ∈ Ioi (0 : ℝ), gw a x * ‖hB_fn x‖ ^ 2 ≤
      2 * (gw a x * u x ^ 2) + 2 * (gw a x * v x ^ 2) +
      M_s ^ 2 * (Icc x_c x_h).indicator (fun t => gw a t * E t) x +
      M_h ^ 2 * (gw a x * (1 + x) ^ 4) := by
    intro x hx
    have hx0 : 0 < x := mem_Ioi.mp hx
    have hg0 : 0 ≤ gw a x := (gw_pos a x).le
    have hnorm : ‖hB_fn x‖ = |forcingReactDensity ν E wD rD u v x| := by
      simp only [hB_fn, hPE, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    have h0u : 0 ≤ 2 * (gw a x * u x ^ 2) + 2 * (gw a x * v x ^ 2) :=
      add_nonneg (mul_nonneg zero_le_two (mul_nonneg hg0 (sq_nonneg _)))
        (mul_nonneg zero_le_two (mul_nonneg hg0 (sq_nonneg _)))
    have h0s : 0 ≤ M_s ^ 2 * (Icc x_c x_h).indicator (fun t => gw a t * E t) x :=
      mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun t (ht : t ∈ Icc x_c x_h) =>
        mul_nonneg (gw_pos a t).le (hE_pos t (hP_xc_pos.le.trans ht.1)).le) x)
    have h0h : 0 ≤ M_h ^ 2 * (gw a x * (1 + x) ^ 4) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg hg0 (pow_nonneg (by linarith only [hx0]) 4))
    rcases le_or_gt x x_c with hxc | hxc
    · have h1 := (hcold_mult x ⟨hx.le, hxc⟩).2
      have hsq : |forcingReactDensity ν E wD rD u v x| ^ 2 ≤ 2 * u x ^ 2 + 2 * v x ^ 2 := by
        have ha1 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        have e1 : |u x| ^ 2 = u x ^ 2 := sq_abs _; have e2 : |v x| ^ 2 = v x ^ 2 := sq_abs _
        nlinarith only [ha1, e1, e2, sq_nonneg (|u x| - |v x|)]
      have h2 := mul_le_mul_of_nonneg_left hsq hg0
      linarith only [h2, h0s, h0h]
    · rcases le_or_gt x x_h with hxh | hxh
      · have hmem : x ∈ Icc x_c x_h := ⟨hxc.le, hxh⟩
        have h1 := (hstrip_mult x hmem).2.2
        have hsq : |forcingReactDensity ν E wD rD u v x| ^ 2 ≤ M_s ^ 2 * E x := by
          calc |forcingReactDensity ν E wD rD u v x| ^ 2 ≤ (M_s * √(E x)) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) h1 2
            _ = M_s ^ 2 * (√(E x)) ^ 2 := mul_pow _ _ 2
            _ = M_s ^ 2 * E x := by rw [Real.sq_sqrt (hE_pos x hx.le).le]
        have h2 : gw a x * |forcingReactDensity ν E wD rD u v x| ^ 2 ≤
            M_s ^ 2 * (Icc x_c x_h).indicator (fun t => gw a t * E t) x := by
          rw [Set.indicator_of_mem hmem]
          have := mul_le_mul_of_nonneg_left hsq hg0
          linarith only [this]
        linarith only [h2, h0u, h0h]
      · have h1 := hhot_mult x hxh.le
        have hsq : |forcingReactDensity ν E wD rD u v x| ^ 2 ≤ M_h ^ 2 * (1 + x) ^ 4 := by
          calc |forcingReactDensity ν E wD rD u v x| ^ 2 ≤ (M_h * (1 + x) ^ 2) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) h1 2
            _ = M_h ^ 2 * (1 + x) ^ 4 := by ring
        have h2 := mul_le_mul_of_nonneg_left hsq hg0
        linarith only [h2, h0u, h0s]
  have hB_sq_int : IntegrableOn (fun x => gw a x * ‖hB_fn x‖ ^ 2) (Ioi 0) := by
    refine Integrable.mono' hG_int ?_ ?_
    · have hc : ContinuousOn (fun x => gw a x * ‖hB_fn x‖ ^ 2) (Ioi 0) := by
        refine ((continuous_gw a).continuousOn.mul ((hB_cont.mono Ioi_subset_Ici_self).pow 2)).congr ?_
        intro x _
        simp only [hB_fn, hPE, Pi.mul_apply, Pi.pow_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      exact hc.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gw_pos a x).le (sq_nonneg _))]
      exact hpt_sq x hx
  have hB_mem : MemLp hB_fn 2 (ouMeasure a) := by
    rw [memLp_two_iff_integrable_sq_norm hB_meas]
    unfold ouMeasure
    rw [integrable_withDensity_iff (measurable_ouDensity a) (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
    refine hB_sq_int.congr (ae_of_all _ fun x => ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (ouW_pos a x).le, ouW_eq_gw]; ring
  have hB_norm : ‖R10.toLpOU a hB_fn‖ ≤ C_B * (a + 1) ^ 27 := by
    have hnorm_sq : ‖R10.toLpOU a hB_fn‖ ^ 2 = ∫ x in Ioi (0 : ℝ), gw a x * ‖hB_fn x‖ ^ 2 := by
      rw [R10.toLpOU_eq_of_memLp hB_mem, norm_toLp_sq hB_mem, integral_ouMeasure_real]
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [ouW_eq_gw]
    have hmono := setIntegral_mono_on hB_sq_int hG_int measurableSet_Ioi hpt_sq
    rw [integral_add hI_123 hI_4, integral_add hI_12 hI_3, integral_add hI_1 hI_2,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hmono
    have hIu_eq : ∫ x in Ioi (0 : ℝ), gw a x * u x ^ 2 = ‖(φ1 : Lp ℂ 2 (ouMeasure a))‖ ^ 2 := by
      rw [norm_sq_eq_integral_ouRep ha (mem_formDomain_of_ouDomain ha φ1), integral_ouMeasure_real]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [ouW_eq_gw a x, ← hu_abs x hx.le, sq_abs]
    have hIv_eq : ∫ x in Ioi (0 : ℝ), gw a x * v x ^ 2 = ‖(φ2 : Lp ℂ 2 (ouMeasure a))‖ ^ 2 := by
      rw [norm_sq_eq_integral_ouRep ha (mem_formDomain_of_ouDomain ha φ2), integral_ouMeasure_real]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [ouW_eq_gw a x, ← hv_abs x hx.le, sq_abs]
    rw [hIu_eq, hIv_eq, ← hnorm_sq] at hmono
    have hsq_le := forcing_CB_sq_combine ha800 hKh20 hNcol0 hNmode0 hCh0
      (pow_le_pow_left₀ (norm_nonneg _) ((le_max_left _ _).trans hφ_norm) 2)
      (pow_le_pow_left₀ (norm_nonneg _) ((le_max_right _ _).trans hφ_norm) 2)
      (forcing_strip_E_int_le ha ha800 hν2 hDir hPs1 hKh20 hP_xc_pos hP_xc_le_xh hlogPs_le hP_aT hE_pos hEc)
      hI_poly4.2 hmono
    have hCB0 : 0 ≤ C_B :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith only [hNcol0, hNmode0, hCh0])
    exact le_of_pow_le_pow_left₀ (by norm_num) (mul_nonneg hCB0 (pow_nonneg hT0.le 27)) hsq_le
  have hCB0 : 0 ≤ C_B :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith only [hNcol0, hNmode0, hCh0])
  have hF_norm := forcing_F_norm_at (k_ld := k_ld) Pr ha ha800 hν1 hPs1 hμ1 hCld0 hNcol0 hNDdil0 hCB0
    (fun x hx => by rw [hPE]; exact hE_pos x hx)
    (fun x hx => by rw [hPE]; nlinarith only [(hDir.hE x hx).2, hν2, sq_nonneg Ps])
    haDot hμDot hlamDot φ hφ_norm hφ_dil1 hφ_dil2 hB_norm
  exact ⟨hB_mem, hB_norm, hF_norm⟩

/-- **Per-column core of Lemma `centralenvv4:forcing`** (`paper.txt` lines 17762–17843):
proves all five assertions for one real central column `φ` (reaction-derivative density
`‖𝓑_β φ‖_X ≤ N(a)`, global norm `‖F‖_{X²} ≤ N(a) P`, sharp hot forcing on `x ≥ x_h`, cold
forcing on `[0, x_c]`, and strip forcing on `I_{K_h}`). -/
theorem centralenvv4_forcing_column_at
    {a ν μ Ps P_b Cq K_h H C_ld N_col N_mode C_h N_nat N_D_dil C_lam : ℝ} {k_ld : ℕ}
    {E F f f' wD rD : ℝ → ℝ} (Pr : CoupledProfile)
    (ha : 0 < a) (ha800 : 800 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hDir : DirectHyp a ν μ Ps innerC0 Cq E F f f')
    (hPE : Pr.E = E) (_hPμ : Pr.μ = μ)
    (hCq0 : 0 ≤ Cq) (hPs1 : 100 ≤ Ps) (hPb0 : 0 < P_b) (hPb_le : P_b ≤ 2 * Ps)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hKh20 : 100 ≤ K_h) (hH0 : 0 < H) (hKh_H : 50 * (H + 5) ≤ K_h)
    (hCld0 : 0 ≤ C_ld) (hNcol0 : 0 < N_col) (hNmode0 : 0 ≤ N_mode)
    (hCh0 : 0 ≤ C_h) (hNnat0 : 0 ≤ N_nat) (hNDdil0 : 0 ≤ N_D_dil) (hClam0 : 0 ≤ C_lam)
    (hP_xc_in : xof Ps innerC0 (-(100 * Real.log Ps)) ≤ 1)
    (hP_xc_pos : 0 < xof Ps innerC0 (-(100 * Real.log Ps)))
    (hP_xh_ge1 : 1 ≤ xof Ps innerC0 (K_h * Real.log Ps))
    (hP_Kh_half : K_h * Real.log Ps + 2 ≤ Ps / 2)
    (hP_xc_le_xh : xof Ps innerC0 (-(100 * Real.log Ps)) ≤ xof Ps innerC0 (K_h * Real.log Ps))
    (hlogPs_le : Real.log Ps ≤ a + 1)
    (hP_Cq_thr : Cq * a ^ 6 ≤ Ps)
    (hP_cold_E : 140000 * (Cq + 1) * Ps ^ (-40 : ℝ) ≤ 1)
    (hP_exp50 : 10 ^ 7 * (a + 1) * Ps ^ (H + 6) * Real.exp (-(Ps / 50)) ≤ 1)
    (hP_aT : 102 * a * (a + 1) ≤ Ps)
    (hP_hotE : ∀ x ≥ xof Ps innerC0 (K_h * Real.log Ps), E x ≤ 24 * Ps ^ 2 / (1 + x) ^ 2)
    (hE_pos : ∀ x ≥ 0, 0 < E x)
    (hEc : ContinuousOn E (Ici 0))
    (hEwD_cont : ContinuousOn (fun x => E x * wD x) (Ici 0))
    (hrD_cont : ContinuousOn rD (Ici 0))
    (hH6_strip : ∀ x ≥ 0, ∀ Y : ℝ, |innerC0 + P_b * (x - 1)| ≤ Y →
      |wD x| * (1 / ν * E x * f x) + |rD x| ≤ 10400 * (1 + Y) * (1 / ν * E x * f x))
    (hH6_hot : ∀ x ≥ 1, |wD x| ≤ 450 ∧
      |rD x| ≤ 30600 * P_b * (1 + x) * (1 / ν * E x * f x))
    (hH6_cold : ∀ x, 0 ≤ x → x ≤ 1 →
      |E x * wD x| ≤ 650 * P_b * E x ∧ |ν * rD x| ≤ 33150 * P_b ^ 2 * E x)
    {aDot μDot lam lamDot : ℝ}
    (haDot : |aDot| ≤ 3) (hμDot : |μDot| ≤ 4 * μ)
    (hlam_le : |lam| ≤ C_lam * (a + 1) ^ 4 / Ps)
    (hlamDot : |lamDot| ≤ C_ld * (a + 1) ^ k_ld / Ps)
    (φ : (ouDomain ha).prod (ouDomain ha))
    (hstar : star (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) =
      (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hφ_norm : ‖(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ N_col * (a + 1) ^ 2)
    (hφ_dil1 : ‖dilOp ha ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1,
      (Submodule.mem_prod.mp φ.2).1⟩‖ ≤ N_D_dil * (a + 1) ^ 24)
    (hφ_dil2 : ‖dilOp ha ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2,
      (Submodule.mem_prod.mp φ.2).2⟩‖ ≤ N_D_dil * (a + 1) ^ 24)
    (hφ_modes : ∀ η : ℝ, |η| ≤ K_h * Real.log Ps →
      ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 η)‖ +
      ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof Ps innerC0 η)‖ +
      ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 η) / (Ps : ℂ)‖ +
      ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof Ps innerC0 η) / (Ps : ℂ)‖ ≤
        N_mode * (a + 1) ^ 22)
    (hφ_hot : ∀ x ≥ xof Ps innerC0 (K_h * Real.log Ps),
      ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤
        C_h * (a + 1) ^ 22 * Ps ^ (-(H + 5)) * (1 + x) ^ (1 / 2 : ℝ) ∧
      ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤
        C_h * (a + 1) ^ 22 * (1 + x) ^ (1 / 4 : ℝ) ∧
      ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤
        C_h * (a + 1) ^ 22 * Ps ^ (-(H + 5)) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
      ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤
        C_h * (a + 1) ^ 22 * (|lam| + Ps ^ (-(H + 5))) * (1 + x) ^ (-(1 / 2 : ℝ)))
    (hφ_cold_u' : ∀ x ∈ Icc 0 (xof Ps innerC0 (-(100 * Real.log Ps))),
      Real.exp (-(a * x ^ 2 / (2 * ν))) *
        ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤
        N_nat * (a + 1) ^ 35 * μ)
    (hφ_cold_v' : ∀ x ∈ Icc 0 (xof Ps innerC0 (-(100 * Real.log Ps))),
      ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤
        120 * (4 * C_lam + 2) * N_col * (a + 1) ^ 24) :
    let u : ℝ → ℝ := fun x => (ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re
    let u' : ℝ → ℝ := fun x => (ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re
    let v : ℝ → ℝ := fun x => (ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re
    let v' : ℝ → ℝ := fun x => (ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re
    let Fu : ℝ → ℝ := forcingFu aDot μDot lamDot ν E wD rD u u' v
    let Fv : ℝ → ℝ := forcingFv aDot lamDot ν E wD rD u v v'
    let hB_fn : ℝ → ℂ := fun x => (forcingReactDensity ν Pr.E wD rD u v x : ℂ)
    let C_B : ℝ := 10 ^ 10 * (K_h + 1) ^ 2 * (N_col + N_mode + C_h + 1)
    let C_F : ℝ := 3 * N_D_dil + (4 + C_ld) * N_col + 2 * C_B
    let C_hot : ℝ := 3 * 10 ^ 8 * (C_h + 1) * (C_lam + C_ld + 1)
    let C_cold : ℝ := 3 * 10 ^ 10 * (N_nat + (4 * C_lam + 2) * N_col + N_mode + 1) * (C_ld + 1)
    let C_str : ℝ := C_cold + 4 * 10 ^ 7 * (K_h + 1) ^ 2 * (N_mode + 1) * (C_ld + 1)
    MemLp hB_fn 2 (ouMeasure a) ∧
    ContinuousOn Fu (Ici 0) ∧
    ContinuousOn Fv (Ici 0) ∧
    ‖R10.toLpOU a hB_fn‖ ≤ C_B * (a + 1) ^ 27 ∧
    ‖forcingVec ha Pr ν aDot μDot lamDot wD rD φ‖ ≤ C_F * (a + 1) ^ (max k_ld 27 + 2) * Ps ∧
    (∀ x ≥ xof Ps innerC0 (K_h * Real.log Ps),
      |Fu x| ≤ C_hot * (a + 1) ^ (max k_ld 4 + 22) * Ps ^ (-H) * (1 + x) ^ (1 / 2 : ℝ) ∧
      |Fv x| ≤ C_hot * (a + 1) ^ (max k_ld 4 + 22) * Ps ^ (-1 : ℝ) * (1 + x) ^ (1 / 2 : ℝ) ∧
      |E x * wD x * u x| + |ν * rD x * v x| ≤
        7 * 10 ^ 7 * (C_h + 1) * (a + 1) ^ 22 * Ps ^ (-H) * (1 + x) ^ (1 / 2 : ℝ)) ∧
    (∀ x ∈ Icc 0 (xof Ps innerC0 (-(100 * Real.log Ps))),
      |u x| + |u' x| + |v x| + |v' x| ≤
        3 * 10 ^ 9 * (N_nat + (4 * C_lam + 2) * N_col + N_mode + 1) * (a + 1) ^ 41 ∧
      |Fu x| + |Fv x| ≤ C_cold * (a + 1) ^ (k_ld + 41) ∧
      |E x * wD x| + |ν * rD x| ≤ 1) ∧
    (∀ η : ℝ, |η| ≤ K_h * Real.log Ps →
      |Fu (xof Ps innerC0 η)| + |Fv (xof Ps innerC0 η)| ≤
        C_str * (a + 1) ^ (k_ld + 41) * Ps ^ 2) ∧
    (∀ x ∈ Icc (xof Ps innerC0 (-(100 * Real.log Ps))) (xof Ps innerC0 (K_h * Real.log Ps)),
      |E x * wD x * u x + ν * rD x * v x| ≤
        9 * 10 ^ 6 * (K_h + 1) * N_mode * (a + 1) ^ 24 * E x) := by
  intro u u' v v' Fu Fv hB_fn C_B C_F C_hot C_cold C_str
  have hPs0 : 0 < Ps := by linarith only [hPs1]
  have hlog0 : 0 ≤ Real.log Ps := Real.log_nonneg (by linarith only [hPs1])
  let φ1 : ouDomain ha := ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1,
    (Submodule.mem_prod.mp φ.2).1⟩
  let φ2 : ouDomain ha := ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2,
    (Submodule.mem_prod.mp φ.2).2⟩
  obtain ⟨h1_0, h1_d⟩ := ouRep_re_of_star ha φ1 (congrArg Prod.fst hstar)
  obtain ⟨h2_0, h2_d⟩ := ouRep_re_of_star ha φ2 (congrArg Prod.snd hstar)
  have huc : ContinuousOn u (Ici 0) :=
    Complex.continuous_re.comp_continuousOn (ouRep_spec ha (mem_formDomain_of_ouDomain ha φ1)).1
  have hvc : ContinuousOn v (Ici 0) :=
    Complex.continuous_re.comp_continuousOn (ouRep_spec ha (mem_formDomain_of_ouDomain ha φ2)).1
  have hu'c : ContinuousOn u' (Ici 0) :=
    Complex.continuous_re.comp_continuousOn (ouRep_domain ha φ1).1
  have hv'c : ContinuousOn v' (Ici 0) :=
    Complex.continuous_re.comp_continuousOn (ouRep_domain ha φ2).1
  have hFuc : ContinuousOn Fu (Ici 0) := by
    unfold Fu forcingFu
    exact (((continuousOn_const.mul (continuousOn_id.mul hu'c)).neg).add
      (continuousOn_const.mul huc)).sub (hEwD_cont.mul huc) |>.sub
      ((continuousOn_const.mul hrD_cont).mul hvc)
  have hFvc : ContinuousOn Fv (Ici 0) := by
    unfold Fv forcingFv
    exact ((((continuousOn_const.mul (continuousOn_id.mul hv'c)).neg).sub
      (continuousOn_const.mul hvc)).add
      (continuousOn_const.mul (hEwD_cont.mul huc))).add (hrD_cont.mul hvc)
  have hmodes_re : ∀ η : ℝ, |η| ≤ K_h * Real.log Ps →
      |u (xof Ps innerC0 η)| + |v (xof Ps innerC0 η)| +
      |u' (xof Ps innerC0 η)| / Ps + |v' (xof Ps innerC0 η)| / Ps ≤ N_mode * (a + 1) ^ 22 := by
    intro η hη
    have hc0 := innerC0_bounds
    have hsub : |η - innerC0| ≤ Ps / 2 := by
      have h1 := abs_sub η innerC0
      have hc2 : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith only [hc0.1], by linarith only [hc0.2]⟩
      linarith only [h1, hη, hc2, hP_Kh_half]
    have hx_pos : 0 < xof Ps innerC0 η := by
      unfold xof
      have h1 : -(1 / 2 : ℝ) ≤ (η - innerC0) / Ps := by rw [le_div_iff₀ hPs0]; linarith only [(abs_le.mp hsub).1]
      linarith only [h1]
    have h := hφ_modes η hη
    change ‖ouRep ha (φ1 : Lp ℂ 2 (ouMeasure a)) (xof Ps innerC0 η)‖ +
      ‖ouRep ha (φ2 : Lp ℂ 2 (ouMeasure a)) (xof Ps innerC0 η)‖ +
      ‖ouRepD ha (φ1 : Lp ℂ 2 (ouMeasure a)) (xof Ps innerC0 η) / (Ps : ℂ)‖ +
      ‖ouRepD ha (φ2 : Lp ℂ 2 (ouMeasure a)) (xof Ps innerC0 η) / (Ps : ℂ)‖ ≤ _ at h
    rw [norm_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hPs0,
      (h1_0 _ hx_pos.le).2, (h2_0 _ hx_pos.le).2,
      (h1_d _ hx_pos).2.2, (h2_d _ hx_pos).2.2] at h
    exact h
  have hηc : |-(100 * Real.log Ps)| ≤ K_h * Real.log Ps := by
    rw [abs_neg, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right hKh20 hlog0
  have hxc_m := hmodes_re (-(100 * Real.log Ps)) hηc
  let x_c : ℝ := xof Ps innerC0 (-(100 * Real.log Ps))
  have hu_xc : |u x_c| ≤ N_mode * (a + 1) ^ 22 := by
    linarith only [hxc_m, abs_nonneg (v x_c), div_nonneg (abs_nonneg (u' x_c)) hPs0.le,
      div_nonneg (abs_nonneg (v' x_c)) hPs0.le]
  have hv_xc : |v x_c| ≤ N_mode * (a + 1) ^ 22 := by
    linarith only [hxc_m, abs_nonneg (u x_c), div_nonneg (abs_nonneg (u' x_c)) hPs0.le,
      div_nonneg (abs_nonneg (v' x_c)) hPs0.le]
  obtain ⟨hcold_mult, hcold_all⟩ := forcing_cold_at ha ha800 hν1 hν2 hDir hCq0 hPs1 hPb0 hPb_le
    hμ0 hμ1 hKh20 hCld0 hNcol0 hNmode0 hNnat0 hClam0 hP_xc_in hP_xc_pos hP_cold_E hE_pos hH6_cold
    haDot hμDot hlamDot huc hvc (fun x hx => (h1_d x hx).1) (fun x hx => (h2_d x hx).1)
    hu_xc hv_xc
    (fun x hx => (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (Real.exp_pos _).le).trans (hφ_cold_u' x hx))
    (fun x hx => (Complex.abs_re_le_norm _).trans (hφ_cold_v' x hx))
  have hCcold0 : 0 ≤ C_cold := by dsimp only [C_cold]; positivity
  obtain ⟨hstrip_mult, hstrip_F⟩ := forcing_strip_at ha800 hν1 hν2 hDir hPs1 hPb0 hPb_le hμ1 hKh20
    hCld0 hNmode0 hCcold0 hP_xc_pos hP_Kh_half hlogPs_le hP_Cq_thr hE_pos hH6_strip haDot hμDot
    hlamDot hmodes_re (fun x hx => (hcold_all x hx).2.1)
  have hhot_re : ∀ x ≥ xof Ps innerC0 (K_h * Real.log Ps),
      |u x| ≤ C_h * (a + 1) ^ 22 * Ps ^ (-(H + 5)) * (1 + x) ^ (1 / 2 : ℝ) ∧
      |v x| ≤ C_h * (a + 1) ^ 22 * (1 + x) ^ (1 / 4 : ℝ) ∧
      |u' x| ≤ C_h * (a + 1) ^ 22 * Ps ^ (-(H + 5)) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
      |v' x| ≤ C_h * (a + 1) ^ 22 * (|lam| + Ps ^ (-(H + 5))) * (1 + x) ^ (-(1 / 2 : ℝ)) := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one (hP_xh_ge1.trans hx)
    obtain ⟨a1, a2, a3, a4⟩ := hφ_hot x hx
    exact ⟨(h1_0 x hx0.le).2 ▸ a1, (h2_0 x hx0.le).2 ▸ a2, (h1_d x hx0).2.2 ▸ a3, (h2_d x hx0).2.2 ▸ a4⟩
  obtain ⟨hhot_mult, hhot_F⟩ := forcing_hot_at ha800 hν1 hDir hPs1 hPb_le hμ1 hKh20 hH0 hKh_H
    hCld0 hCh0 hClam0 hP_xh_ge1 hP_exp50 hP_hotE hE_pos hH6_hot haDot hμDot hlam_le hlamDot hhot_re
  obtain ⟨hB_mem, hB_norm, hF_norm⟩ := forcing_L2_at Pr ha ha800 hν1 hν2 hDir hPE hPs1 hμ1 hKh20
    hCld0 hNcol0 hNmode0 hCh0 hNDdil0 hP_xc_pos hP_xc_le_xh hlogPs_le hP_aT hE_pos hEc hEwD_cont
    hrD_cont haDot hμDot hlamDot φ hstar hφ_norm hφ_dil1 hφ_dil2 hcold_mult hstrip_mult
    (fun x hx => (hhot_mult x hx).2.2)
  have hstrip_react : ∀ x ∈ Icc (xof Ps innerC0 (-(100 * Real.log Ps))) (xof Ps innerC0 (K_h * Real.log Ps)),
      |E x * wD x * u x + ν * rD x * v x| ≤
        9 * 10 ^ 6 * (K_h + 1) * N_mode * (a + 1) ^ 24 * E x := by
    intro x hx
    have hE0 : 0 < E x := hE_pos x (hP_xc_pos.le.trans hx.1)
    have hs0 : 0 < √(E x) := Real.sqrt_pos.mpr hE0
    have h := (hstrip_mult x hx).2.2
    unfold forcingReactDensity at h
    rw [abs_div, abs_of_pos hs0, div_le_iff₀ hs0] at h
    calc |E x * wD x * u x + ν * rD x * v x|
        ≤ 9 * 10 ^ 6 * (K_h + 1) * N_mode * (a + 1) ^ 24 * √(E x) * √(E x) := h
      _ = 9 * 10 ^ 6 * (K_h + 1) * N_mode * (a + 1) ^ 24 * (√(E x) * √(E x)) := mul_assoc _ _ _
      _ = 9 * 10 ^ 6 * (K_h + 1) * N_mode * (a + 1) ^ 24 * E x := by rw [Real.mul_self_sqrt hE0.le]
  exact ⟨hB_mem, hFuc, hFvc, hB_norm, hF_norm, hhot_F, hcold_all, hstrip_F, hstrip_react⟩

/-- Scale thresholds helper for `centralenvv4_forcing_family`. -/
lemma forcing_scale_thresholds {K_h Cq H : ℝ} (hKh20 : 100 ≤ K_h) (hCq0 : 0 ≤ Cq) (_hH0 : 0 < H) :
    ∃ A₀ : ℝ, 800 ≤ A₀ ∧ ∀ a ≥ A₀, ∀ Ps : ℝ, Real.exp (a / 3) ≤ Ps → Ps ≤ Real.exp a →
      100 ≤ Ps ∧
      xof Ps innerC0 (-(100 * Real.log Ps)) ≤ 1 ∧
      0 < xof Ps innerC0 (-(100 * Real.log Ps)) ∧
      1 ≤ xof Ps innerC0 (K_h * Real.log Ps) ∧
      K_h * Real.log Ps + 2 ≤ Ps / 2 ∧
      xof Ps innerC0 (-(100 * Real.log Ps)) ≤ xof Ps innerC0 (K_h * Real.log Ps) ∧
      Real.log Ps ≤ a + 1 ∧
      Cq * a ^ 6 ≤ Ps ∧
      140000 * (Cq + 1) * Ps ^ (-40 : ℝ) ≤ 1 ∧
      10 ^ 7 * (a + 1) * Ps ^ (H + 6) * Real.exp (-(Ps / 50)) ≤ 1 ∧
      102 * a * (a + 1) ≤ Ps := by
  have h1 : ∀ᶠ a : ℝ in atTop, 100 ≤ Real.exp (a / 3) :=
    ((Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 3))).eventually
      (eventually_ge_atTop 100))
  have h2 : ∀ᶠ a : ℝ in atTop, (K_h + 102) * (a + 1) ^ 2 + 4 + Cq * a ^ 6 ≤ Real.exp (a / 3) / 2 := by
    have ht : Tendsto (fun a : ℝ => ((K_h + 102) * (a + 1) ^ 2 + 4 + Cq * a ^ 6) / Real.exp (a / 3))
        atTop (𝓝 0) := by
      have ha6 := poly_exp_decay (n := 6) (c := 1 / 3) (by norm_num)
      have ha2 := poly_exp_decay (n := 2) (c := 1 / 3) (by norm_num)
      have ha0 := poly_exp_decay (n := 0) (c := 1 / 3) (by norm_num)
      have hsum : Tendsto (fun a : ℝ =>
          4 * (K_h + 102) * (a ^ 2 * Real.exp (-(1 / 3 * a))) +
          4 * (K_h + 102) * (a ^ 0 * Real.exp (-(1 / 3 * a))) +
          4 * (a ^ 0 * Real.exp (-(1 / 3 * a))) +
          Cq * (a ^ 6 * Real.exp (-(1 / 3 * a)))) atTop (𝓝 0) := by
        simpa using (((ha2.const_mul (4 * (K_h + 102))).add (ha0.const_mul (4 * (K_h + 102)))).add
          (ha0.const_mul 4)).add (ha6.const_mul Cq)
      refine squeeze_zero' ?_ ?_ hsum
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with a ha
        have : 0 ≤ (K_h + 102) * (a + 1) ^ 2 + 4 + Cq * a ^ 6 := by positivity
        exact div_nonneg this (Real.exp_pos _).le
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with a ha
        rw [div_eq_mul_inv, ← Real.exp_neg, show -(a / 3) = -(1 / 3 * a) by ring]
        have ha1 : (a + 1) ^ 2 ≤ 4 * a ^ 2 + 4 * a ^ 0 := by nlinarith only [ha]
        have hKh : 0 ≤ K_h + 102 := by linarith only [hKh20]
        have he0 : 0 < Real.exp (-(1 / 3 * a)) := Real.exp_pos _
        have hcomb : (K_h + 102) * (a + 1) ^ 2 + 4 + Cq * a ^ 6 ≤
            4 * (K_h + 102) * a ^ 2 + 4 * (K_h + 102) * a ^ 0 + 4 * a ^ 0 + Cq * a ^ 6 := by
          nlinarith only [ha1, hKh]
        have hmul := mul_le_mul_of_nonneg_right hcomb he0.le
        linarith only [hmul]
    filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      eventually_ge_atTop (1 : ℝ)] with a ha _
    have he := Real.exp_pos (a / 3)
    have hlt := (div_lt_iff₀ he).mp ha
    linarith only [hlt]
  have h3 : ∀ᶠ a : ℝ in atTop, 140000 * (Cq + 1) ≤ (Real.exp (a / 3)) ^ (40 : ℝ) := by
    have ht : Tendsto (fun a : ℝ => Real.exp (40 * a / 3)) atTop atTop :=
      Real.tendsto_exp_atTop.comp ((tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 40)).atTop_div_const (by norm_num : (0 : ℝ) < 3))
    filter_upwards [ht.eventually (eventually_ge_atTop (140000 * (Cq + 1)))] with a ha
    rw [← Real.exp_mul]; convert ha using 2; ring
  have h4 : ∀ᶠ a : ℝ in atTop,
      10 ^ 7 * (a + 1) * (Real.exp (a / 3)) ^ (H + 6) * Real.exp (-(Real.exp (a / 3) / 50)) ≤ 1 ∧
      ∀ P : ℝ, Real.exp (a / 3) ≤ P →
        10 ^ 7 * (a + 1) * P ^ (H + 6) * Real.exp (-(P / 50)) ≤ 1 := by
    let n : ℕ := Nat.ceil (H + 6) + 2
    have hn_ge : H + 6 + 1 ≤ (n : ℝ) := by
      have := Nat.le_ceil (H + 6); push_cast [n]; linarith only [this]
    have hpow_exp : ∀ P : ℝ, 1 ≤ P → P ^ (H + 6) * Real.exp (-(P / 50)) ≤
        (50 ^ n * (n.factorial : ℝ)) * P⁻¹ := by
      intro P hP1
      have hP0 : 0 < P := by linarith only [hP1]
      have h1 : (P / 50) ^ n / (n.factorial : ℝ) ≤ Real.exp (P / 50) :=
        Real.pow_div_factorial_le_exp (P / 50) (by positivity) n
      have h2 : Real.exp (-(P / 50)) ≤ (50 ^ n * (n.factorial : ℝ)) / P ^ n := by
        have hpos : 0 < (P / 50) ^ n / (n.factorial : ℝ) := by positivity
        have hinv := inv_anti₀ hpos h1
        rw [← Real.exp_neg] at hinv
        refine hinv.trans_eq ?_
        rw [div_pow]; field_simp [hP0.ne', (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
      have hPn : P ^ (H + 6) / P ^ n ≤ P⁻¹ := by
        rw [← Real.rpow_natCast P n, ← Real.rpow_sub hP0, ← Real.rpow_neg_one P]
        exact Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hn_ge])
      calc P ^ (H + 6) * Real.exp (-(P / 50))
          ≤ P ^ (H + 6) * ((50 ^ n * (n.factorial : ℝ)) / P ^ n) :=
            mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hP0.le _)
        _ = (50 ^ n * (n.factorial : ℝ)) * (P ^ (H + 6) / P ^ n) := by ring
        _ ≤ (50 ^ n * (n.factorial : ℝ)) * P⁻¹ := mul_le_mul_of_nonneg_left hPn (by positivity)
    have ht : Tendsto (fun a : ℝ => 10 ^ 7 * (a + 1) * (50 ^ n * (n.factorial : ℝ)) / Real.exp (a / 3))
        atTop (𝓝 0) := by
      have ha1 := poly_exp_decay (n := 1) (c := 1 / 3) (by norm_num)
      have ha0 := poly_exp_decay (n := 0) (c := 1 / 3) (by norm_num)
      have hsum : Tendsto (fun a : ℝ =>
          10 ^ 7 * (50 ^ n * (n.factorial : ℝ)) * (a ^ 1 * Real.exp (-(1 / 3 * a))) +
          10 ^ 7 * (50 ^ n * (n.factorial : ℝ)) * (a ^ 0 * Real.exp (-(1 / 3 * a)))) atTop (𝓝 0) := by
        simpa using (ha1.const_mul (10 ^ 7 * (50 ^ n * (n.factorial : ℝ)))).add
          (ha0.const_mul (10 ^ 7 * (50 ^ n * (n.factorial : ℝ))))
      refine hsum.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with a _
      rw [div_eq_mul_inv (10 ^ 7 * (a + 1) * (50 ^ n * (n.factorial : ℝ))), ← Real.exp_neg,
        show -(a / 3) = -(1 / 3 * a) by ring, pow_one, pow_zero]
      ring
    filter_upwards [ht.eventually (gt_mem_nhds one_pos), eventually_ge_atTop (3 : ℝ)] with a ha ha3
    have he1 : 1 ≤ Real.exp (a / 3) := Real.one_le_exp (by linarith only [ha3])
    have hall : ∀ P : ℝ, Real.exp (a / 3) ≤ P →
        10 ^ 7 * (a + 1) * P ^ (H + 6) * Real.exp (-(P / 50)) ≤ 1 := by
      intro P hP
      have hP1 : 1 ≤ P := he1.trans hP
      have hPinv : P⁻¹ ≤ (Real.exp (a / 3))⁻¹ := inv_anti₀ (Real.exp_pos _) hP
      calc 10 ^ 7 * (a + 1) * P ^ (H + 6) * Real.exp (-(P / 50))
          = 10 ^ 7 * (a + 1) * (P ^ (H + 6) * Real.exp (-(P / 50))) := by ring
        _ ≤ 10 ^ 7 * (a + 1) * ((50 ^ n * (n.factorial : ℝ)) * P⁻¹) :=
            mul_le_mul_of_nonneg_left (hpow_exp P hP1) (by positivity)
        _ ≤ 10 ^ 7 * (a + 1) * ((50 ^ n * (n.factorial : ℝ)) * (Real.exp (a / 3))⁻¹) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPinv (by positivity)) (by positivity)
        _ = 10 ^ 7 * (a + 1) * (50 ^ n * (n.factorial : ℝ)) / Real.exp (a / 3) := by rw [div_eq_mul_inv]; ring
        _ ≤ 1 := ha.le
    exact ⟨hall _ le_rfl, hall⟩
  obtain ⟨A₀, hA₀⟩ := eventually_atTop.mp (((h1.and h2).and (h3.and h4)).and (eventually_ge_atTop (800 : ℝ)))
  refine ⟨max A₀ 800, le_max_right _ _, fun a ha Ps hPs_lo hPs_hi => ?_⟩
  obtain ⟨⟨⟨c1, c2⟩, ⟨c3, _, c4⟩⟩, ha800⟩ := hA₀ a (le_trans (le_max_left _ _) ha)
  have hPs100 : 100 ≤ Ps := c1.trans hPs_lo
  have hPs0 : 0 < Ps := by linarith only [hPs100]
  have hlog_le_a : Real.log Ps ≤ a := (Real.log_le_iff_le_exp hPs0).mpr hPs_hi
  have hlog1 : 1 ≤ Real.log Ps := by
    rw [Real.le_log_iff_exp_le hPs0]; have := Real.exp_one_lt_d9; linarith only [this, hPs100]
  have hc0 := innerC0_bounds
  have hc0_le2 : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith only [hc0.1], by linarith only [hc0.2]⟩
  have hKh_half : K_h * Real.log Ps + 2 ≤ Ps / 2 := by
    have h1' : K_h * Real.log Ps + 2 ≤ (K_h + 102) * (a + 1) ^ 2 + 4 := by
      have : K_h * Real.log Ps ≤ K_h * (a + 1) ^ 2 := by
        have ha1 : a ≤ (a + 1) ^ 2 := by nlinarith only [ha800]
        exact mul_le_mul_of_nonneg_left (hlog_le_a.trans ha1) (by linarith only [hKh20])
      nlinarith only [this, ha800, hKh20]
    have hCq : 0 ≤ Cq * a ^ 6 := by positivity
    linarith only [h1', c2, hCq, hPs_lo]
  have hxc_le1 : xof Ps innerC0 (-(100 * Real.log Ps)) ≤ 1 := by
    unfold xof
    have : -(100 * Real.log Ps) - innerC0 ≤ 0 := by linarith only [hlog1, (abs_le.mp hc0_le2).1]
    have := div_nonpos_of_nonpos_of_nonneg this hPs0.le
    linarith only [this]
  have hxc_pos : 0 < xof Ps innerC0 (-(100 * Real.log Ps)) := by
    unfold xof
    have h1' : -(Ps / 2) ≤ -(100 * Real.log Ps) - innerC0 := by
      have : 100 * Real.log Ps ≤ K_h * Real.log Ps :=
        mul_le_mul_of_nonneg_right hKh20 (by linarith only [hlog1])
      linarith only [this, hKh_half, (abs_le.mp hc0_le2).2]
    have h2' : -(1 / 2 : ℝ) ≤ (-(100 * Real.log Ps) - innerC0) / Ps := by
      rw [le_div_iff₀ hPs0]; linarith only [h1']
    linarith only [h2']
  have hxh_ge1 : 1 ≤ xof Ps innerC0 (K_h * Real.log Ps) := by
    unfold xof
    have : 0 ≤ K_h * Real.log Ps - innerC0 := by
      have : 100 ≤ K_h * Real.log Ps := by nlinarith only [hKh20, hlog1]
      linarith only [this, (abs_le.mp hc0_le2).2]
    have := div_nonneg this hPs0.le
    linarith only [this]
  have hxc_le_xh : xof Ps innerC0 (-(100 * Real.log Ps)) ≤ xof Ps innerC0 (K_h * Real.log Ps) :=
    hxc_le1.trans hxh_ge1
  have hCq_le : Cq * a ^ 6 ≤ Ps := by
    have h0 : 0 ≤ (K_h + 102) * (a + 1) ^ 2 + 4 := by positivity
    have he0 : 0 ≤ Real.exp (a / 3) := (Real.exp_pos _).le
    linarith only [c2, h0, he0, hPs_lo]
  have hcold_E : 140000 * (Cq + 1) * Ps ^ (-40 : ℝ) ≤ 1 := by
    have h1' : 140000 * (Cq + 1) ≤ Ps ^ (40 : ℝ) :=
      c3.trans (Real.rpow_le_rpow (Real.exp_pos _).le hPs_lo (by norm_num))
    have hmul := mul_le_mul_of_nonneg_right h1' (Real.rpow_nonneg hPs0.le (-40 : ℝ))
    have hcan : Ps ^ (40 : ℝ) * Ps ^ (-40 : ℝ) = 1 := by
      rw [← Real.rpow_add hPs0, add_neg_cancel, Real.rpow_zero]
    linarith only [hmul, hcan]
  have haT : 102 * a * (a + 1) ≤ Ps := by
    have h1' : 102 * a * (a + 1) ≤ (K_h + 102) * (a + 1) ^ 2 + 4 := by nlinarith only [ha800, hKh20]
    have hCq : 0 ≤ Cq * a ^ 6 := by positivity
    have he0 : 0 ≤ Real.exp (a / 3) := (Real.exp_pos _).le
    linarith only [h1', c2, hCq, he0, hPs_lo]
  exact ⟨hPs100, hxc_le1, hxc_pos, hxh_ge1, hKh_half, hxc_le_xh, by linarith only [hlog_le_a],
    hCq_le, hcold_E, c4 Ps hPs_lo, haT⟩

set_option maxHeartbeats 600000 in
/-- Bounding `‖dilOp ha u‖` from `formNormSq ha u` and a hot pointwise derivative decay bound. -/
private lemma dilOp_norm_of_hot {a Ps K_h C_h N_D N_D_dil M : ℝ}
    (ha : 0 < a) (ha800 : 800 ≤ a) (hPs100 : 100 ≤ Ps)
    (hCh0 : 0 ≤ C_h) (hND0 : 0 ≤ N_D) (hM0 : 0 ≤ M)
    (hNDdil_eq : N_D_dil = 2 * N_D + 2 * C_h + 1)
    (hKh_half : K_h * Real.log Ps + 2 ≤ Ps / 2)
    (u : ouDomain ha)
    (hfu : formNormSq ha (u : Lp ℂ 2 (ouMeasure a)) ≤ (N_D * (a + 1) ^ 17) ^ 2)
    (hpt : ∀ x ≥ xof Ps innerC0 (K_h * Real.log Ps), ‖ouRepD ha u x‖ ≤ M * (1 + x) ^ (-(1 / 2 : ℝ)))
    (hMle : M ≤ 2 * C_h * (a + 1) ^ 22) :
    ‖dilOp ha u‖ ≤ N_D_dil * (a + 1) ^ 24 := by
  have hPs0 : 0 < Ps := by linarith only [hPs100]
  have hT1 : (1 : ℝ) ≤ a + 1 := by linarith only [ha800]
  have hNDdil0 : 0 ≤ N_D_dil := by rw [hNDdil_eq]; linarith only [hND0, hCh0]
  have hxh_le2 : xof Ps innerC0 (K_h * Real.log Ps) ≤ 2 := by
    have hc0 := innerC0_bounds
    have h1 : (K_h * Real.log Ps - innerC0) / Ps ≤ 1 := by
      rw [div_le_one hPs0]; linarith only [hKh_half, hc0.1, hPs0]
    unfold xof; linarith only [h1]
  have hae : (fun x => ‖(dilOp ha u : ℝ → ℂ) x‖ ^ 2) =ᵐ[ouMeasure a]
      fun x => x ^ 2 * ‖ouRepD ha u x‖ ^ 2 :=
    (dilOp_ae ha u).mono fun x hx => by
      change ‖dilOp ha u x‖ ^ 2 = x ^ 2 * ‖ouRepD ha u x‖ ^ 2
      rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hsq : ‖dilOp ha u‖ ^ 2 = ∫ x in Ioi (0 : ℝ), gw a x * (x ^ 2 * ‖ouRepD ha u x‖ ^ 2) := by
    rw [norm_sq_eq_integral, integral_congr_ae hae, integral_ouMeasure_real]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [ouW_eq_gw]
  have hI_D : IntegrableOn (fun x => gw a x * ‖ouRepD ha u x‖ ^ 2) (Ioi 0) := by
    have hm := (ouRepD_L2 ha u).1
    have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
    exact (integrableOn_ouW_mul ha hi).congr_fun (fun x _ => by dsimp only; rw [ouW_eq_gw]) measurableSet_Ioi
  have hI_poly := integral_gw_poly4_le ha800
  have hI_maj : IntegrableOn (fun x => 4 * (gw a x * ‖ouRepD ha u x‖ ^ 2) +
      M ^ 2 * (gw a x * (1 + x) ^ 4)) (Ioi 0) :=
    (hI_D.const_mul 4).add (hI_poly.1.const_mul (M ^ 2))
  have hI_dil : IntegrableOn (fun x => gw a x * (x ^ 2 * ‖ouRepD ha u x‖ ^ 2)) (Ioi 0) := by
    have hm := Lp.memLp (dilOp ha u)
    have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
    exact (integrableOn_ouW_mul ha (hi.congr hae)).congr_fun (fun x _ => by dsimp only; rw [ouW_eq_gw]) measurableSet_Ioi
  have hpt_sq : ∀ x ∈ Ioi (0 : ℝ), gw a x * (x ^ 2 * ‖ouRepD ha u x‖ ^ 2) ≤
      4 * (gw a x * ‖ouRepD ha u x‖ ^ 2) + M ^ 2 * (gw a x * (1 + x) ^ 4) := by
    intro x hx
    have hx0 : 0 < x := hx
    have hg0 := (gw_pos a x).le
    have h10 : 0 ≤ 4 * (gw a x * ‖ouRepD ha u x‖ ^ 2) := by positivity
    have h20 : 0 ≤ M ^ 2 * (gw a x * (1 + x) ^ 4) := by
      have : 0 ≤ 1 + x := by linarith only [hx0]
      positivity
    rcases le_or_gt x 2 with hx2 | hx2
    · have hxsq : x ^ 2 ≤ 4 := by nlinarith only [hx0, hx2]
      have h1 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hxsq (sq_nonneg ‖ouRepD ha u x‖)) hg0
      linarith only [h1, h20]
    · have hx_xh : xof Ps innerC0 (K_h * Real.log Ps) ≤ x := hxh_le2.trans hx2.le
      have h1 := hpt x hx_xh
      have h1x_ge1 : 1 ≤ 1 + x := by linarith only [hx0]
      have hr1 : (1 + x) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos h1x_ge1 (by norm_num)
      have hd_le : ‖ouRepD ha u x‖ ≤ M := h1.trans (mul_le_of_le_one_right hM0 hr1)
      have hx_le : x ^ 2 ≤ (1 + x) ^ 4 := by
        have : x ≤ 1 + x := by linarith only
        have : x ^ 2 ≤ (1 + x) ^ 2 := pow_le_pow_left₀ hx0.le this 2
        exact this.trans (pow_le_pow_right₀ h1x_ge1 (by norm_num))
      have hmul : x ^ 2 * ‖ouRepD ha u x‖ ^ 2 ≤ (1 + x) ^ 4 * M ^ 2 :=
        mul_le_mul hx_le (pow_le_pow_left₀ (norm_nonneg _) hd_le 2) (sq_nonneg _) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left hmul hg0
      linarith only [h2, h10]
  have hmono := setIntegral_mono_on hI_dil hI_maj measurableSet_Ioi hpt_sq
  rw [integral_add (hI_D.const_mul 4) (hI_poly.1.const_mul (M ^ 2)),
    integral_const_mul, integral_const_mul] at hmono
  have hID_eq : ∫ x in Ioi (0 : ℝ), gw a x * ‖ouRepD ha u x‖ ^ 2 = formNormSq ha u := by
    rw [← (ouRepD_L2 ha u).2, integral_ouMeasure_real]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [ouW_eq_gw]
  rw [hID_eq] at hmono
  have hsq_le : ‖dilOp ha u‖ ^ 2 ≤ (N_D_dil * (a + 1) ^ 24) ^ 2 := by
    rw [hsq]
    have h1 : 4 * formNormSq ha u ≤ (2 * N_D * (a + 1) ^ 24) ^ 2 := by
      have hp : (a + 1) ^ 17 ≤ (a + 1) ^ 24 := pow_le_pow_right₀ hT1 (by norm_num)
      have h1' : formNormSq ha u ≤ (N_D * (a + 1) ^ 24) ^ 2 :=
        hfu.trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hp hND0) 2)
      have he : (2 * N_D * (a + 1) ^ 24) ^ 2 = 4 * (N_D * (a + 1) ^ 24) ^ 2 := by generalize (a + 1) = T; ring
      linarith only [h1', he]
    have h2 : M ^ 2 * (∫ x in Ioi (0 : ℝ), gw a x * (1 + x) ^ 4) ≤ (2 * C_h * (a + 1) ^ 24) ^ 2 := by
      have hM2 : M ^ 2 ≤ (2 * C_h * (a + 1) ^ 22) ^ 2 := pow_le_pow_left₀ hM0 hMle 2
      have h48 : 48 ≤ (a + 1) ^ 4 := by
        have : (800 : ℝ) ≤ a + 1 := by linarith only [ha800]
        have : (800 : ℝ) ^ 4 ≤ (a + 1) ^ 4 := pow_le_pow_left₀ (by norm_num) this 4
        linarith only [this]
      calc M ^ 2 * (∫ x in Ioi (0 : ℝ), gw a x * (1 + x) ^ 4)
          ≤ (2 * C_h * (a + 1) ^ 22) ^ 2 * 48 := mul_le_mul hM2 hI_poly.2
            (setIntegral_nonneg measurableSet_Ioi fun x hx => mul_nonneg (gw_pos a x).le (by positivity))
            (by positivity)
        _ ≤ (2 * C_h * (a + 1) ^ 22) ^ 2 * (a + 1) ^ 4 :=
            mul_le_mul_of_nonneg_left h48 (sq_nonneg _)
        _ = (2 * C_h * (a + 1) ^ 24) ^ 2 := by generalize (a + 1) = T; ring
    have h3 : (2 * N_D * (a + 1) ^ 24) ^ 2 + (2 * C_h * (a + 1) ^ 24) ^ 2 ≤
        (N_D_dil * (a + 1) ^ 24) ^ 2 := by
      have hc : (2 * N_D) ^ 2 + (2 * C_h) ^ 2 ≤ N_D_dil ^ 2 := by
        rw [hNDdil_eq]; nlinarith only [hND0, hCh0]
      have hmul := mul_le_mul_of_nonneg_right hc (sq_nonneg ((a + 1) ^ 24))
      have he : ((2 * N_D) ^ 2 + (2 * C_h) ^ 2) * ((a + 1) ^ 24) ^ 2 =
          (2 * N_D * (a + 1) ^ 24) ^ 2 + (2 * C_h * (a + 1) ^ 24) ^ 2 := by generalize (a + 1) ^ 24 = T; ring
      have he2 : N_D_dil ^ 2 * ((a + 1) ^ 24) ^ 2 = (N_D_dil * (a + 1) ^ 24) ^ 2 := by
        generalize (a + 1) ^ 24 = T; ring
      linarith only [hmul, he, he2]
    linarith only [hmono, h1, h2, h3]
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq_le

/-- Auxiliary large-`a` scale bounds for `centralenvv4_forcing_family`. -/
lemma forcing_aux_thresholds {Cq K_h : ℝ} (hKh100 : 100 ≤ K_h) :
    ∃ A_sc : ℝ, ∀ b ≥ A_sc,
      12 * Cq * b ^ 6 ≤ Real.exp (b / 3) ∧
      160801 ≤ Real.exp (b / 3) ∧
      64 * b ^ 3 ≤ Pstar b / 10 ^ 29 ∧
      b * (K_h + 21) * (b + 1) ≤ Real.exp (b / 3) / 4 := by
  refine eventually_atTop.mp ?_
  have h1 := poly_exp_decay (n := 6) (c := 1 / 3) (by norm_num)
  have h2 : Tendsto (fun a : ℝ => Real.exp (a / 3)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 3))
  have h3 : Tendsto (fun a : ℝ => 64 * 10 ^ 29 * a ^ 3 / Real.exp (a / 2)) atTop (𝓝 0) := by
    have ha3 := (poly_exp_decay (n := 3) (c := 1 / 2) (by norm_num)).const_mul (64 * 10 ^ 29 : ℝ)
    rw [mul_zero] at ha3
    refine ha3.congr' (Eventually.of_forall fun a => ?_)
    dsimp only
    rw [div_eq_mul_inv (64 * 10 ^ 29 * a ^ 3), ← Real.exp_neg, show -(a / 2) = -(1 / 2 * a) by ring]; ring
  have h4 := (poly_exp_decay (n := 2) (c := 1 / 3) (by norm_num)).const_mul (8 * (K_h + 21) : ℝ)
  rw [mul_zero] at h4
  filter_upwards [(h1.const_mul (12 * Cq)).eventually (gt_mem_nhds (by rw [mul_zero]; exact one_pos)),
    h2.eventually (eventually_ge_atTop (160801 : ℝ)),
    h3.eventually (gt_mem_nhds one_pos),
    h4.eventually (gt_mem_nhds one_pos),
    eventually_ge_atTop (800 : ℝ)] with a c1 c2 c3 c4 ha8
  refine ⟨?_, c2, ?_, ?_⟩
  · have h1' : 12 * Cq * (a ^ 6 * Real.exp (-(1 / 3 * a))) < 1 := c1
    have hm := mul_le_mul_of_nonneg_right h1'.le (Real.exp_pos (a / 3)).le
    have he : Real.exp (-(1 / 3 * a)) * Real.exp (a / 3) = 1 := by
      rw [← Real.exp_add, show -(1 / 3 * a) + a / 3 = 0 by ring, Real.exp_zero]
    have heq : 12 * Cq * (a ^ 6 * Real.exp (-(1 / 3 * a))) * Real.exp (a / 3) = 12 * Cq * a ^ 6 := by
      rw [show 12 * Cq * (a ^ 6 * Real.exp (-(1 / 3 * a))) * Real.exp (a / 3) =
        12 * Cq * a ^ 6 * (Real.exp (-(1 / 3 * a)) * Real.exp (a / 3)) by ring, he, mul_one]
    linarith only [hm, heq]
  · have hP : Real.exp (a / 2) ≤ Pstar a := by
      have hb := (Pstar_bounds (by linarith only [ha8])).1
      have hs : (1 : ℝ) ≤ √a := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [ha8])
      nlinarith only [hb, hs, Real.exp_pos (a / 2)]
    have h3' : 64 * 10 ^ 29 * a ^ 3 ≤ Real.exp (a / 2) := by
      have := (div_lt_iff₀ (Real.exp_pos (a / 2))).mp c3
      rw [one_mul] at this; exact this.le
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10 ^ 29)]
    exact ((show 64 * a ^ 3 * 10 ^ 29 = 64 * 10 ^ 29 * a ^ 3 by generalize (10 ^ 29 : ℝ) = c; ring).le.trans h3').trans hP
  · have h4' : 8 * (K_h + 21) * a ^ 2 ≤ Real.exp (a / 3) := by
      have hm := mul_le_mul_of_nonneg_right c4.le (Real.exp_pos (a / 3)).le
      have he : Real.exp (-(1 / 3 * a)) * Real.exp (a / 3) = 1 := by
        rw [← Real.exp_add, show -(1 / 3 * a) + a / 3 = 0 by ring, Real.exp_zero]
      have heq : 8 * (K_h + 21) * (a ^ 2 * Real.exp (-(1 / 3 * a))) * Real.exp (a / 3) =
          8 * (K_h + 21) * a ^ 2 := by
        rw [show 8 * (K_h + 21) * (a ^ 2 * Real.exp (-(1 / 3 * a))) * Real.exp (a / 3) =
          8 * (K_h + 21) * a ^ 2 * (Real.exp (-(1 / 3 * a)) * Real.exp (a / 3)) by ring, he, mul_one]
      linarith only [hm, heq]
    have ha_sq : a * (a + 1) ≤ 2 * a ^ 2 := by nlinarith only [ha8]
    have hKh21 : 0 ≤ K_h + 21 := by linarith only [hKh100]
    nlinarith only [h4', ha_sq, hKh21]

/-- Lower bound `4 ≤ |(lamS - μ) / (2 a)| * kumG (a x_c^2 / (2 ν))` for the weak mode. -/
lemma forcing_mode_S_lower {a ν μ Ps Cq lamS : ℝ} {E F f f' : ℝ → ℝ}
    (ha800 : 800 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hPs100 : 100 ≤ Ps) (hμ0 : 0 < μ)
    (hDir : DirectHyp a ν μ Ps innerC0 Cq E F f f')
    (hlamS_neg : lamS < 0) (hlamS_asymp : |lamS * ((1 - ν) * Ps / a ^ 4) + 1| ≤ 1 / 2)
    (hP_xc_diff : a * (200 * Real.log Ps + 4) ≤ ν * Ps)
    (hP_C3 : 16 * 10 ^ 17 * (a + 1) ^ 15 ≤ Ps ^ (1 / ν - 1)) :
    4 ≤ |(lamS - μ) / (2 * a)| * kumG (a * stripX Ps (-(100 * Real.log Ps)) ^ 2 / (2 * ν)) := by
  have ha : 0 < a := by linarith only [ha800]
  have hν0 : 0 < ν := by linarith only [hν1]
  have hPs0 : 0 < Ps := by linarith only [hPs100]
  have hP1 : 1 ≤ Ps := by linarith only [hPs100]
  have hT1 : (1 : ℝ) ≤ a + 1 := by linarith only [ha800]
  have hxc0 : 0 ≤ stripX Ps (-(100 * Real.log Ps)) := (xi_minus_facts hDir).1
  have hxc1 : stripX Ps (-(100 * Real.log Ps)) ≤ 1 := (xi_minus_le_one hDir).1
  have hdiff_sc : a / (2 * ν) - a * stripX Ps (-(100 * Real.log Ps)) ^ 2 / (2 * ν) ≤ 1 := by
    have hc0 := innerC0_bounds
    have h1mx : 1 - stripX Ps (-(100 * Real.log Ps)) ≤ (100 * Real.log Ps + 2) / Ps := by
      unfold stripX
      have hd : (100 * Real.log Ps + innerC0) / Ps ≤ (100 * Real.log Ps + 2) / Ps :=
        div_le_div_of_nonneg_right (by linarith only [hc0.2]) hPs0.le
      have he : 1 - (1 + (-(100 * Real.log Ps) - innerC0) / Ps) =
          (100 * Real.log Ps + innerC0) / Ps := by ring
      linarith only [hd, he]
    have h1mx2 : 1 - stripX Ps (-(100 * Real.log Ps)) ^ 2 ≤ (200 * Real.log Ps + 4) / Ps := by
      have : 1 - stripX Ps (-(100 * Real.log Ps)) ^ 2 =
          (1 + stripX Ps (-(100 * Real.log Ps))) * (1 - stripX Ps (-(100 * Real.log Ps))) := by ring
      rw [this]
      calc (1 + stripX Ps (-(100 * Real.log Ps))) * (1 - stripX Ps (-(100 * Real.log Ps)))
          ≤ 2 * ((100 * Real.log Ps + 2) / Ps) :=
            mul_le_mul (by linarith only [hxc1]) h1mx (by linarith only [hxc1]) (by norm_num)
        _ = (200 * Real.log Ps + 4) / Ps := by ring
    have heq : a / (2 * ν) - a * stripX Ps (-(100 * Real.log Ps)) ^ 2 / (2 * ν) =
        a * (1 - stripX Ps (-(100 * Real.log Ps)) ^ 2) / (2 * ν) := by ring
    rw [heq, div_le_one (by positivity)]
    calc a * (1 - stripX Ps (-(100 * Real.log Ps)) ^ 2)
        ≤ a * ((200 * Real.log Ps + 4) / Ps) := mul_le_mul_of_nonneg_left h1mx2 ha.le
      _ = a * (200 * Real.log Ps + 4) / Ps := by ring
      _ ≤ ν := by rw [div_le_iff₀ hPs0]; exact hP_xc_diff
      _ ≤ 2 * ν := by linarith only [hν0]
  obtain ⟨hμG_lo, _⟩ := kumG_sc_bounds ha800 hν1 hν2 hP1 hxc0 hxc1 hDir.hm1.1 hDir.hm1.2
    hDir.hμ.1 hDir.hμ.2 hdiff_sc
  have hlamS_lo : a ^ 4 / (2 * Ps) ≤ |lamS| := by
    have h1 := (abs_le.mp hlamS_asymp).2
    have h2 : (1 / 2 : ℝ) ≤ -lamS * ((1 - ν) * Ps / a ^ 4) := by linarith only [h1]
    rw [abs_of_neg hlamS_neg]
    have h4 : -lamS * ((1 - ν) * Ps / a ^ 4) ≤ (-lamS) * (Ps / a ^ 4) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by nlinarith only [hν0, hPs0]) (by positivity))
        (by linarith only [hlamS_neg])
    have h5 : 1 / 2 ≤ (-lamS) * (Ps / a ^ 4) := h2.trans h4
    rw [div_le_iff₀ (by positivity)]
    have hm := mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ 2 * a ^ 4)
    have he : (-lamS) * (Ps / a ^ 4) * (2 * a ^ 4) = (-lamS) * (2 * Ps) := by
      field_simp [ha.ne']
    rw [he] at hm; linarith only [hm]
  have hb_lo : a ^ 3 / (4 * Ps) ≤ |(lamS - μ) / (2 * a)| := by
    rw [abs_div, abs_of_pos (by linarith only [ha] : 0 < 2 * a), abs_of_neg (by linarith only [hlamS_neg, hμ0])]
    have h1 : |lamS| ≤ -(lamS - μ) := by rw [abs_of_neg hlamS_neg]; linarith only [hμ0]
    calc a ^ 3 / (4 * Ps) = (a ^ 4 / (2 * Ps)) / (2 * a) := by field_simp [ha.ne', hPs0.ne']; ring
      _ ≤ -(lamS - μ) / (2 * a) := div_le_div_of_nonneg_right (hlamS_lo.trans h1) (by positivity)
  have hG_lo : Ps ^ (1 / ν) / (10 ^ 17 * a ^ 11) ≤ kumG (a * stripX Ps (-(100 * Real.log Ps)) ^ 2 / (2 * ν)) := by
    have h1 : 1 / (10 ^ 12 * a ^ 5) / μ ≤ kumG (a * stripX Ps (-(100 * Real.log Ps)) ^ 2 / (2 * ν)) := by
      rw [div_le_iff₀ hμ0, mul_comm (kumG _)]; exact hμG_lo
    have h2 : Ps ^ (1 / ν) / (10 ^ 17 * a ^ 11) ≤ 1 / (10 ^ 12 * a ^ 5) / μ := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hPinv : Ps ^ (1 / ν) * Ps ^ (-(1 / ν)) = 1 := by
        rw [Real.rpow_neg hPs0.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hPs0 _).ne']
      calc Ps ^ (1 / ν) * (10 ^ 12 * a ^ 5 * μ)
          ≤ Ps ^ (1 / ν) * (10 ^ 12 * a ^ 5 * (10 ^ 5 * a ^ 6 * Ps ^ (-(1 / ν)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDir.hμ.2 (by positivity))
              (Real.rpow_nonneg hPs0.le _)
        _ = 1 * (10 ^ 17 * a ^ 11) * (Ps ^ (1 / ν) * Ps ^ (-(1 / ν))) := by ring
        _ = 1 * (10 ^ 17 * a ^ 11) := by rw [hPinv, mul_one]
    exact h2.trans h1
  have hPsub : Ps ^ (1 / ν) / Ps = Ps ^ (1 / ν - 1) := by rw [Real.rpow_sub hPs0, Real.rpow_one]
  have ha8 : a ^ 8 ≤ (a + 1) ^ 15 :=
    (pow_le_pow_left₀ ha.le (by linarith only) 8).trans (pow_le_pow_right₀ hT1 (by norm_num))
  calc (4 : ℝ) ≤ Ps ^ (1 / ν - 1) / (4 * 10 ^ 17 * a ^ 8) := by
        rw [le_div_iff₀ (by positivity)]
        calc 4 * (4 * 10 ^ 17 * a ^ 8) = 16 * 10 ^ 17 * a ^ 8 := by ring
          _ ≤ 16 * 10 ^ 17 * (a + 1) ^ 15 := mul_le_mul_of_nonneg_left ha8 (by positivity)
          _ ≤ Ps ^ (1 / ν - 1) := hP_C3
    _ = (a ^ 3 / (4 * Ps)) * (Ps ^ (1 / ν) / (10 ^ 17 * a ^ 11)) := by
        rw [← hPsub]; field_simp [ha.ne', hPs0.ne']
    _ ≤ |(lamS - μ) / (2 * a)| * kumG (a * stripX Ps (-(100 * Real.log Ps)) ^ 2 / (2 * ν)) :=
        mul_le_mul hb_lo hG_lo (by positivity) (abs_nonneg _)

/-- Scale alignment (`P_b ≤ 2 Ps`), hot `E` envelope (`E ≤ 24 Ps² / (1 + x)²`), and `μ ≤ 1`
at a single `β` for `centralenvv4_forcing_family`. -/
lemma forcing_family_scale_align {K K' : ℝ → ℝ → ℝ}
    {a ν μ Ps P_b Cq K_h C_an β ξm ξm' : ℝ} {E F f f' : ℝ → ℝ}
    (ha : 0 < a) (ha800 : 800 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hPs0 : 0 < Ps) (hPs100 : 100 ≤ Ps) (hPb0 : 0 < P_b) (hβ0 : 0 < β)
    (hCq0 : 0 < Cq) (hCan0 : 0 < C_an) (hKh100 : 100 ≤ K_h)
    (hDir : DirectHyp a ν μ Ps innerC0 Cq E F f f')
    (hAsm : AsmFacts K K' β ν (mZero K K' β ν))
    (hξm0 : 0 ≤ ξm) (hξm_max : ∀ x ≥ 0, asmW K K' β ν (mZero K K' β ν) x ≤ asmW K K' β ν (mZero K K' β ν) ξm)
    (hξm_sc : |asmW K K' β ν (mZero K K' β ν) ξm - Real.log (ν * P_b ^ 2 / 2)| ≤ 10 ^ 28 * asmEps K K' β ν)
    (hξm'0 : 0 ≤ ξm') (hξm'_max : ∀ x ≥ 0, asmW K K' β ν (mZero K K' β ν) x ≤ asmW K K' β ν (mZero K K' β ν) ξm')
    (hH1_an : Real.exp (a / 3) ≤ asmP K K' β ν (mZero K K' β ν) ξm' ∧
      asmP K K' β ν (mZero K K' β ν) ξm' ≤ Real.exp a)
    (ha_eq : (mZero K K' β ν).2.2.2.1 = a)
    (hH2_an : ∀ η, |η| ≤ (K_h + 20) * Real.log (asmP K K' β ν (mZero K K' β ν) ξm') →
      |momQ K K' β ν (mZero K K' β ν) (asmP K K' β ν (mZero K K' β ν) ξm') η - innerQ η| +
        |momF K K' β ν (mZero K K' β ν) (asmP K K' β ν (mZero K K' β ν) ξm') η - innerTheta η| ≤
        C_an * (mZero K K' β ν).2.2.2.1 ^ 6 / asmP K K' β ν (mZero K K' β ν) ξm' * (1 + |η|))
    (hEw : ∀ x ≥ 0, E x = Real.exp (asmW K K' β ν (mZero K K' β ν) x))
    (hf_eq : f = asmF K K' β ν (mZero K K' β ν))
    (hxh_ge1 : 1 ≤ xof Ps innerC0 (K_h * Real.log Ps))
    (hSc_Cq : 12 * Cq * a ^ 6 ≤ Real.exp (a / 3))
    (hSc_160 : (160801 : ℝ) ≤ Real.exp (a / 3))
    (hSc_Kh : a * (K_h + 21) * (a + 1) ≤ Real.exp (a / 3) / 4) :
    P_b ≤ 2 * Ps ∧
    (∀ x ≥ xof Ps innerC0 (K_h * Real.log Ps), E x ≤ 24 * Ps ^ 2 / (1 + x) ^ 2) ∧
    μ ≤ 1 := by
  have hν0 : 0 < ν := by linarith only [hν1]
  have hPan_le_Ps : √(2 * Real.exp (asmW K K' β ν (mZero K K' β ν) ξm) / ν) ≤ Ps := by
    have hw_max_eq : asmW K K' β ν (mZero K K' β ν) ξm = asmW K K' β ν (mZero K K' β ν) ξm' :=
      le_antisymm (hξm'_max ξm hξm0) (hξm_max ξm' hξm'0)
    have hP_an_eq : asmP K K' β ν (mZero K K' β ν) ξm' =
        √(2 * Real.exp (asmW K K' β ν (mZero K K' β ν) ξm) / ν) := by
      unfold asmP; rw [hw_max_eq]
    have hPan_lo' : Real.exp (a / 3) ≤ √(2 * Real.exp (asmW K K' β ν (mZero K K' β ν) ξm) / ν) := by
      rw [← hP_an_eq]; exact hH1_an.1
    have hPan_hi' : √(2 * Real.exp (asmW K K' β ν (mZero K K' β ν) ξm) / ν) ≤ Real.exp a := by
      rw [← hP_an_eq]; exact hH1_an.2
    have hPan_big : 160801 ≤ √(2 * Real.exp (asmW K K' β ν (mZero K K' β ν) ξm) / ν) :=
      hSc_160.trans hPan_lo'
    have hCq_div : Cq * a ^ 6 / Ps ≤ 1 / 12 := by
      rw [div_le_iff₀ hPs0]; linarith only [hSc_Cq, hDir.hPa.1]
    exact (scale_align_Ps_Pan_at hDir hCq0.le hCan0.le hξm0 hξm_max hEw
      (by linarith only [hPan_big]) hCq_div (fun η hη => by
        have hP0' : 0 < √(2 * Real.exp (asmW K K' β ν (mZero K K' β ν) ξm) / ν) := by linarith only [hPan_big]
        have hlog' : Real.log √(2 * Real.exp (asmW K K' β ν (mZero K K' β ν) ξm) / ν) ≤ a :=
          (Real.log_le_iff_le_exp hP0').mpr hPan_hi'
        have hlog0' : 0 ≤ Real.log √(2 * Real.exp (asmW K K' β ν (mZero K K' β ν) ξm) / ν) :=
          Real.log_nonneg (by linarith only [hPan_big])
        have hη_in : |η| ≤ (K_h + 20) * Real.log (asmP K K' β ν (mZero K K' β ν) ξm') := by
          rw [hP_an_eq]; exact hη.trans (mul_le_mul_of_nonneg_right (by linarith only [hKh100]) hlog0')
        have h2 := hH2_an η hη_in
        rw [hP_an_eq, ha_eq] at h2
        have hx0' : 0 ≤ xof √(2 * Real.exp (asmW K K' β ν (mZero K K' β ν) ξm) / ν) innerC0 η := by
          have hc0 := innerC0_bounds
          have hc2 : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith only [hc0.1], by linarith only [hc0.2]⟩
          have hsub : |η - innerC0| ≤ √(2 * Real.exp (asmW K K' β ν (mZero K K' β ν) ξm) / ν) / 2 := by
            have ha1 : |η - innerC0| ≤ 100 * a + 2 := by
              have := abs_sub η innerC0; linarith only [this, hη, hc2, hlog']
            have ha2 : 100 * a + 2 ≤ a * (K_h + 21) * (a + 1) := by
              have h1 : 100 * a + 2 ≤ 121 * a := by linarith only [ha800]
              have h2 : 121 * a ≤ a * (K_h + 21) := by nlinarith only [ha800, hKh100]
              have h3 : (1 : ℝ) ≤ a + 1 := by linarith only [ha800]
              exact (h1.trans h2).trans (le_mul_of_one_le_right (mul_nonneg ha.le (by linarith only [hKh100])) h3)
            have he0 : 0 ≤ Real.exp (a / 3) := (Real.exp_pos _).le
            linarith only [ha1, ha2, hSc_Kh, hPan_lo', he0]
          unfold xof
          have hdiv : -(1 : ℝ) ≤ (η - innerC0) / √(2 * Real.exp (asmW K K' β ν (mZero K K' β ν) ξm) / ν) := by
            rw [le_div_iff₀ hP0']; linarith only [(abs_le.mp hsub).1, hP0']
          linarith only [hdiv]
        simpa only [momQ, momF, hEw _ hx0', hf_eq, xof] using h2)).1
  have hPb_le_2Ps : P_b ≤ 2 * Ps := by
    have hw_diff_half : |asmW K K' β ν (mZero K K' β ν) ξm - Real.log (ν * P_b ^ 2 / 2)| ≤ 1 / 2 := by
      have hcz2 : 2 ≤ cutZ β := by unfold cutZ; linarith only [hAsm.hlog]
      have hcz5 : 32 ≤ cutZ β ^ 5 := by
        calc (32 : ℝ) = 2 ^ 5 := by norm_num
          _ ≤ cutZ β ^ 5 := pow_le_pow_left₀ zero_le_two hcz2 5
      have h1 : 10 ^ 28 * asmEps K K' β ν ≤ 2 * 10 ^ 28 * cutZ β ^ 2 / β := by
        calc 10 ^ 28 * asmEps K K' β ν ≤ 10 ^ 28 * (2 * cutZ β ^ 2 / β) :=
              mul_le_mul_of_nonneg_left hAsm.hεβ (by norm_num)
          _ = 2 * 10 ^ 28 * cutZ β ^ 2 / β := by generalize (10 ^ 28 : ℝ) = c; ring
      have h2 : 2 * 10 ^ 28 * cutZ β ^ 2 / β ≤ 1 / 32 := by
        rw [div_le_iff₀ hβ0]
        have h7 : 2 * 10 ^ 28 * cutZ β ^ 2 * 32 ≤ 2 * 10 ^ 28 * cutZ β ^ 7 := by
          calc 2 * 10 ^ 28 * cutZ β ^ 2 * 32
              ≤ 2 * 10 ^ 28 * cutZ β ^ 2 * cutZ β ^ 5 :=
                mul_le_mul_of_nonneg_left hcz5 (mul_nonneg (by norm_num) (sq_nonneg _))
            _ = 2 * 10 ^ 28 * cutZ β ^ 7 := by generalize (10 ^ 28 : ℝ) = c; ring
        have h8 := mul_le_mul_of_nonneg_left (h7.trans hAsm.hbig) (by norm_num : (0 : ℝ) ≤ 1 / 32)
        exact (show 2 * 10 ^ 28 * cutZ β ^ 2 = 1 / 32 * (2 * 10 ^ 28 * cutZ β ^ 2 * 32) by
          generalize (10 ^ 28 : ℝ) = c; ring).le.trans h8
      exact hξm_sc.trans (h1.trans (h2.trans (by norm_num)))
    have hPan_eq_exp : √(2 * Real.exp (asmW K K' β ν (mZero K K' β ν) ξm) / ν) =
        P_b * Real.exp ((asmW K K' β ν (mZero K K' β ν) ξm - Real.log (ν * P_b ^ 2 / 2)) / 2) := by
      have hpos : 0 < ν * P_b ^ 2 / 2 := div_pos (mul_pos hν0 (sq_pos_of_pos hPb0)) two_pos
      have hsq : (P_b * Real.exp ((asmW K K' β ν (mZero K K' β ν) ξm - Real.log (ν * P_b ^ 2 / 2)) / 2)) ^ 2 =
          2 * Real.exp (asmW K K' β ν (mZero K K' β ν) ξm) / ν := by
        rw [mul_pow, ← Real.exp_nat_mul]
        have he : (2 : ℕ) * ((asmW K K' β ν (mZero K K' β ν) ξm - Real.log (ν * P_b ^ 2 / 2)) / 2) =
            asmW K K' β ν (mZero K K' β ν) ξm - Real.log (ν * P_b ^ 2 / 2) := by push_cast; ring
        rw [he, Real.exp_sub, Real.exp_log hpos]
        field_simp [hν0.ne', hPb0.ne']
      rw [← hsq, Real.sqrt_sq (mul_nonneg hPb0.le (Real.exp_pos _).le)]
    have hexp_lo : (1 / 2 : ℝ) ≤
        Real.exp ((asmW K K' β ν (mZero K K' β ν) ξm - Real.log (ν * P_b ^ 2 / 2)) / 2) := by
      have h1 := Real.add_one_le_exp ((asmW K K' β ν (mZero K K' β ν) ξm - Real.log (ν * P_b ^ 2 / 2)) / 2)
      linarith only [h1, (abs_le.mp hw_diff_half).1]
    have hhalf : P_b / 2 ≤ √(2 * Real.exp (asmW K K' β ν (mZero K K' β ν) ξm) / ν) := by
      rw [hPan_eq_exp]; nlinarith only [hexp_lo, hPb0]
    linarith only [hhalf, hPan_le_Ps]
  have hP_hotE : ∀ x ≥ xof Ps innerC0 (K_h * Real.log Ps), E x ≤ 24 * Ps ^ 2 / (1 + x) ^ 2 := by
    intro x hx
    have hx1 : 1 ≤ x := hxh_ge1.trans hx
    have hx0 : 0 ≤ x := by linarith only [hx1]
    rcases le_or_gt x 2 with hx2 | hx2
    · have hE1 := (hDir.hE x hx0).2
      have h1x : (1 + x) ^ 2 ≤ 9 := by nlinarith only [hx1, hx2]
      rw [le_div_iff₀ (sq_pos_of_pos (by linarith only [hx1] : 0 < 1 + x))]
      have hEP : E x ≤ Ps ^ 2 / 2 := by nlinarith only [hE1, hν2, sq_nonneg Ps]
      nlinarith only [hEP, h1x, sq_nonneg Ps]
    · have h20 := (hDir.hH3ii x hx2.le).2
      exact h20.trans (div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg Ps]) (sq_nonneg _))
  have hμ1 : μ ≤ 1 := by
    have h1 := hDir.hμ.2
    have hνi : 1 ≤ 1 / ν := by rw [le_div_iff₀ hν0]; linarith only [hν2]
    have hP_le : Ps ^ (-(1 / ν)) ≤ Ps ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hPs100]) (by linarith only [hνi])
    rw [Real.rpow_neg_one] at hP_le
    have h3 : 10 ^ 5 * a ^ 6 ≤ Ps := by
      have h14 := Real.pow_div_factorial_le_exp (a / 3) (by linarith only [ha800]) 14
      have hf14 : (Nat.factorial 14 : ℝ) = 87178291200 := by norm_num [Nat.factorial]
      rw [hf14] at h14
      have ha6 : (266 : ℝ) ^ 8 * (a / 3) ^ 6 ≤ (a / 3) ^ 14 := by
        have h8 := pow_le_pow_left₀ (by norm_num) (show (266 : ℝ) ≤ a / 3 by linarith only [ha800]) 8
        have he : (a / 3) ^ 14 = (a / 3) ^ 8 * (a / 3) ^ 6 := by ring
        rw [he]; exact mul_le_mul_of_nonneg_right h8 (pow_nonneg (div_nonneg ha.le (by norm_num)) 6)
      have hnum : 10 ^ 5 * a ^ 6 ≤ (266 : ℝ) ^ 8 * (a / 3) ^ 6 / 87178291200 := by
        have : (266 : ℝ) ^ 8 / (3 ^ 6 * 87178291200) ≥ 10 ^ 5 := by norm_num
        have he : (266 : ℝ) ^ 8 * (a / 3) ^ 6 / 87178291200 =
            ((266 : ℝ) ^ 8 / (3 ^ 6 * 87178291200)) * a ^ 6 := by ring
        rw [he]; exact mul_le_mul_of_nonneg_right this (pow_nonneg ha.le 6)
      have hdiv := div_le_div_of_nonneg_right ha6 (by norm_num : (0 : ℝ) ≤ 87178291200)
      exact (show 10 ^ 5 * a ^ 6 ≤ Real.exp (a / 3) by linarith only [hnum, hdiv, h14]).trans hDir.hPa.1
    calc μ ≤ 10 ^ 5 * a ^ 6 * Ps ^ (-(1 / ν)) := h1
      _ ≤ 10 ^ 5 * a ^ 6 * Ps⁻¹ := mul_le_mul_of_nonneg_left hP_le (mul_nonneg (by norm_num) (pow_nonneg ha.le 6))
      _ ≤ Ps * Ps⁻¹ := mul_le_mul_of_nonneg_right h3 (inv_nonneg.mpr hPs0.le)
      _ = 1 := mul_inv_cancel₀ hPs0.ne'
  exact ⟨hPb_le_2Ps, hP_hotE, hμ1⟩

/-- Eigenvalue bounds, dilation norms, and cold derivative bounds for `φS` and `φA` at a single `β`. -/
lemma forcing_family_cold_and_dil
    {a ν Ps Cq K_h H N₀ KA KN C_h N_mode N_D N_col C_lam B_cb N_nat N_D_dil C₁_thr C₂_thr lamS lamA : ℝ}
    {f f' : ℝ → ℝ} (Pr : CoupledProfile)
    (ha : 0 < a) (ha800 : 800 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hPs0 : 0 < Ps) (hPs100 : 100 ≤ Ps) (hμ0 : 0 < Pr.μ) (hμ1 : Pr.μ ≤ 1)
    (hCq0 : 0 < Cq) (hKh100 : 100 ≤ K_h) (hH0 : 0 < H)
    (hKA0 : 0 ≤ KA) (hCh0 : 0 ≤ C_h) (hNmode0 : 0 ≤ N_mode) (hND0 : 0 ≤ N_D)
    (hNcol0 : 0 < N_col) (hNcol1 : 1 ≤ N_col) (hNcol_eq : N_col = max KN 1)
    (hClam0 : 0 ≤ C_lam) (hClam_eq : C_lam = max (2 / (1 - ν)) (12 * N₀))
    (hBcb0 : 0 ≤ B_cb) (hBcb_eq : B_cb = KA + 1)
    (hNnat_eq : N_nat = 24 * (4 * (N_mode + 1) * 10 ^ 12 + B_cb) + 1)
    (hNDdil_eq : N_D_dil = 2 * N_D + 2 * C_h + 1)
    (hC1_ge : 8 * 10 ^ 5 * Cq * (2 * N_col + 2 * N_D) ≤ C₁_thr)
    (hC2_eq : C₂_thr = 5 * (C_lam + 10 ^ 5))
    (hDir : DirectHyp a ν Pr.μ Ps innerC0 Cq Pr.E Pr.F f f')
    (hPEc : Continuous Pr.E) (hPFc : Continuous Pr.F)
    (hKh_half : K_h * Real.log Ps + 2 ≤ Ps / 2)
    (hcold_E : 140000 * (Cq + 1) * Ps ^ (-40 : ℝ) ≤ 1)
    (hP_xc_diff : a * (200 * Real.log Ps + 4) ≤ ν * Ps)
    (hP_C1 : C₁_thr * (a + 1) ^ 22 * Ps ^ (-95 : ℝ) ≤ 1)
    (hP_C2 : C₂_thr * (a + 1) ^ 22 / Ps ≤ 1 / 24)
    (hP_C3 : 16 * 10 ^ 17 * (a + 1) ^ 15 ≤ Ps ^ (1 / ν - 1))
    (φS φA : (ouDomain ha).prod (ouDomain ha))
    (hlamS_neg : lamS < 0) (hlamS_le1 : |lamS| ≤ 1)
    (hlamS_asymp : |lamS * ((1 - ν) * Ps / a ^ 4) + 1| ≤ 1 / 2)
    (hφS_eig : coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
      (Pr.Rm (ν := ν) (by linarith)) φS = (lamS : ℂ) • (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hφS_norm : ‖(φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ = 1)
    (hφS_star : star (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = φS)
    (hlamA_μ : |lamA| ≤ KA * (a + 1) ^ 21 * Pr.μ) (hlamA_le1 : |lamA| ≤ 1)
    (hlamA_rad : |lamA| < 12 * N₀ * a ^ 2 / Ps)
    (hφA_eig : coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
      (Pr.Rm (ν := ν) (by linarith)) φA = (lamA : ℂ) • (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hφA0 : ouRep ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 0 = 1)
    (hφA_hi : ‖(φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ KN * (a + 1) ^ 2)
    (hφA_star : star (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = φA)
    (hφS_modes : ∀ η, |η| ≤ K_h * Real.log Ps →
      ‖ouRep ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 η)‖ +
      ‖ouRep ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof Ps innerC0 η)‖ +
      ‖ouRepD ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 η) / (Ps : ℂ)‖ +
      ‖ouRepD ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof Ps innerC0 η) / (Ps : ℂ)‖ ≤
        N_mode * (a + 1) ^ 22)
    (hφA_modes : ∀ η, |η| ≤ K_h * Real.log Ps →
      ‖ouRep ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 η)‖ +
      ‖ouRep ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof Ps innerC0 η)‖ +
      ‖ouRepD ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 η) / (Ps : ℂ)‖ +
      ‖ouRepD ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof Ps innerC0 η) / (Ps : ℂ)‖ ≤
        N_mode * (a + 1) ^ 22)
    (hφS_f1 : formNormSq ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 ≤ (N_D * (a + 1) ^ 17) ^ 2)
    (hφS_f2 : formNormSq ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 ≤ (N_D * (a + 1) ^ 17) ^ 2)
    (hφA_f1 : formNormSq ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 ≤ (N_D * (a + 1) ^ 17) ^ 2)
    (hφA_f2 : formNormSq ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 ≤ (N_D * (a + 1) ^ 17) ^ 2)
    (hS_hot_d : ∀ x ≥ xof Ps innerC0 (K_h * Real.log Ps),
      ‖ouRepD ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤
        C_h * (a + 1) ^ 22 * Ps ^ (-(H + 5)) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
      ‖ouRepD ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤
        C_h * (a + 1) ^ 22 * (|lamS| + Ps ^ (-(H + 5))) * (1 + x) ^ (-(1 / 2 : ℝ)))
    (hA_hot_d : ∀ x ≥ xof Ps innerC0 (K_h * Real.log Ps),
      ‖ouRepD ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤
        C_h * (a + 1) ^ 22 * Ps ^ (-(H + 5)) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
      ‖ouRepD ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤
        C_h * (a + 1) ^ 22 * (|lamA| + Ps ^ (-(H + 5))) * (1 + x) ^ (-(1 / 2 : ℝ))) :
    |lamS| ≤ C_lam * (a + 1) ^ 4 / Ps ∧
    |lamA| ≤ C_lam * (a + 1) ^ 4 / Ps ∧
    ‖dilOp ha ⟨(φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1, (Submodule.mem_prod.mp φS.2).1⟩‖ ≤ N_D_dil * (a + 1) ^ 24 ∧
    ‖dilOp ha ⟨(φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2, (Submodule.mem_prod.mp φS.2).2⟩‖ ≤ N_D_dil * (a + 1) ^ 24 ∧
    ‖dilOp ha ⟨(φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1, (Submodule.mem_prod.mp φA.2).1⟩‖ ≤ N_D_dil * (a + 1) ^ 24 ∧
    ‖dilOp ha ⟨(φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2, (Submodule.mem_prod.mp φA.2).2⟩‖ ≤ N_D_dil * (a + 1) ^ 24 ∧
    ‖(φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ N_col * (a + 1) ^ 2 ∧
    ‖(φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ N_col * (a + 1) ^ 2 ∧
    (∀ x ∈ Icc 0 (xof Ps innerC0 (-(100 * Real.log Ps))),
      Real.exp (-(a * x ^ 2 / (2 * ν))) *
        ‖ouRepD ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤ N_nat * (a + 1) ^ 35 * Pr.μ) ∧
    (∀ x ∈ Icc 0 (xof Ps innerC0 (-(100 * Real.log Ps))),
      Real.exp (-(a * x ^ 2 / (2 * ν))) *
        ‖ouRepD ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤ N_nat * (a + 1) ^ 35 * Pr.μ) ∧
    (∀ x ∈ Icc 0 (xof Ps innerC0 (-(100 * Real.log Ps))),
      ‖ouRepD ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤ 120 * (4 * C_lam + 2) * N_col * (a + 1) ^ 24) ∧
    (∀ x ∈ Icc 0 (xof Ps innerC0 (-(100 * Real.log Ps))),
      ‖ouRepD ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤ 120 * (4 * C_lam + 2) * N_col * (a + 1) ^ 24) := by
  have hν0 : 0 < ν := by linarith only [hν1]
  have h1mν : 0 < 1 - ν := by linarith only [hν2]
  have hT1 : (1 : ℝ) ≤ a + 1 := by linarith only [ha800]
  have hT0 : (0 : ℝ) < a + 1 := by linarith only [ha800]
  have hP1 : 1 ≤ Ps := by linarith only [hPs100]
  have hlamS_P : |lamS| ≤ C_lam * (a + 1) ^ 4 / Ps := by
    have h1 := (abs_le.mp hlamS_asymp).1
    have h2 : |lamS| * ((1 - ν) * Ps / a ^ 4) ≤ 3 / 2 := by rw [abs_of_neg hlamS_neg]; linarith only [h1]
    have h3 : |lamS| ≤ 2 / (1 - ν) * a ^ 4 / Ps := by
      have hpos : 0 < (1 - ν) * Ps / a ^ 4 := div_pos (mul_pos h1mν hPs0) (pow_pos ha 4)
      have h4 : |lamS| ≤ (3 / 2) / ((1 - ν) * Ps / a ^ 4) := (le_div_iff₀ hpos).mpr h2
      have h5 : (3 / 2) / ((1 - ν) * Ps / a ^ 4) = (3 / 2) / (1 - ν) * a ^ 4 / Ps := by
        field_simp [h1mν.ne', hPs0.ne', ha.ne']
      rw [h5] at h4
      exact h4.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by norm_num) h1mν.le) (pow_nonneg ha.le 4)) hPs0.le)
    exact h3.trans (div_le_div_of_nonneg_right
      (mul_le_mul (by rw [hClam_eq]; exact le_max_left _ _)
        (pow_le_pow_left₀ ha.le (by linarith only) 4) (pow_nonneg ha.le 4) hClam0) hPs0.le)
  have hlamA_P : |lamA| ≤ C_lam * (a + 1) ^ 4 / Ps := by
    have ha24 : a ^ 2 ≤ (a + 1) ^ 4 :=
      (pow_le_pow_left₀ ha.le (by linarith only) 2).trans (pow_le_pow_right₀ hT1 (by norm_num))
    exact hlamA_rad.le.trans (div_le_div_of_nonneg_right
      (mul_le_mul (by rw [hClam_eq]; exact le_max_right _ _) ha24 (sq_nonneg a) hClam0) hPs0.le)
  have hP_le1 : Ps ^ (-(H + 5)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith only [hH0])
  have hCh22_0 : 0 ≤ C_h * (a + 1) ^ 22 := mul_nonneg hCh0 (pow_nonneg hT0.le 22)
  have hS_dil1 : ‖dilOp ha ⟨(φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1, (Submodule.mem_prod.mp φS.2).1⟩‖ ≤
      N_D_dil * (a + 1) ^ 24 :=
    dilOp_norm_of_hot ha ha800 hPs100 hCh0 hND0 (mul_nonneg hCh22_0 (Real.rpow_nonneg hPs0.le _))
      hNDdil_eq hKh_half _ hφS_f1 (fun x hx => (hS_hot_d x hx).1)
      (by have := mul_le_of_le_one_right hCh22_0 hP_le1; linarith only [this, hCh22_0])
  have hS_dil2 : ‖dilOp ha ⟨(φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2, (Submodule.mem_prod.mp φS.2).2⟩‖ ≤
      N_D_dil * (a + 1) ^ 24 :=
    dilOp_norm_of_hot ha ha800 hPs100 hCh0 hND0
      (mul_nonneg hCh22_0 (add_nonneg (abs_nonneg lamS) (Real.rpow_nonneg hPs0.le _)))
      hNDdil_eq hKh_half _ hφS_f2 (fun x hx => (hS_hot_d x hx).2) (by
        have h1 : |lamS| + Ps ^ (-(H + 5)) ≤ 2 := by linarith only [hlamS_le1, hP_le1]
        calc C_h * (a + 1) ^ 22 * (|lamS| + Ps ^ (-(H + 5)))
            ≤ C_h * (a + 1) ^ 22 * 2 := mul_le_mul_of_nonneg_left h1 hCh22_0
          _ = 2 * C_h * (a + 1) ^ 22 := by generalize (a + 1) = T; ring)
  have hA_dil1 : ‖dilOp ha ⟨(φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1, (Submodule.mem_prod.mp φA.2).1⟩‖ ≤
      N_D_dil * (a + 1) ^ 24 :=
    dilOp_norm_of_hot ha ha800 hPs100 hCh0 hND0 (mul_nonneg hCh22_0 (Real.rpow_nonneg hPs0.le _))
      hNDdil_eq hKh_half _ hφA_f1 (fun x hx => (hA_hot_d x hx).1)
      (by have := mul_le_of_le_one_right hCh22_0 hP_le1; linarith only [this, hCh22_0])
  have hA_dil2 : ‖dilOp ha ⟨(φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2, (Submodule.mem_prod.mp φA.2).2⟩‖ ≤
      N_D_dil * (a + 1) ^ 24 :=
    dilOp_norm_of_hot ha ha800 hPs100 hCh0 hND0
      (mul_nonneg hCh22_0 (add_nonneg (abs_nonneg lamA) (Real.rpow_nonneg hPs0.le _)))
      hNDdil_eq hKh_half _ hφA_f2 (fun x hx => (hA_hot_d x hx).2) (by
        have h1 : |lamA| + Ps ^ (-(H + 5)) ≤ 2 := by linarith only [hlamA_le1, hP_le1]
        calc C_h * (a + 1) ^ 22 * (|lamA| + Ps ^ (-(H + 5)))
            ≤ C_h * (a + 1) ^ 22 * 2 := mul_le_mul_of_nonneg_left h1 hCh22_0
          _ = 2 * C_h * (a + 1) ^ 22 := by generalize (a + 1) = T; ring)
  have hP_W_nat : 8 * 10 ^ 5 * Cq * ((2 * N_col + 2 * N_D) * (a + 1) ^ 17) * Ps ^ (-(95 : ℝ)) ≤ 1 := by
    have hp17 : (a + 1) ^ 17 ≤ (a + 1) ^ 22 := pow_le_pow_right₀ hT1 (by norm_num)
    have hC1_0 : 0 ≤ C₁_thr := le_trans (mul_nonneg (mul_nonneg (by norm_num) hCq0.le) (by linarith only [hNcol0, hND0])) hC1_ge
    calc 8 * 10 ^ 5 * Cq * ((2 * N_col + 2 * N_D) * (a + 1) ^ 17) * Ps ^ (-(95 : ℝ))
        = (8 * 10 ^ 5 * Cq * (2 * N_col + 2 * N_D)) * (a + 1) ^ 17 * Ps ^ (-(95 : ℝ)) := by
          generalize (a + 1) ^ 17 = T17; ring
      _ ≤ C₁_thr * (a + 1) ^ 22 * Ps ^ (-(95 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hC1_ge hp17 (pow_nonneg hT0.le 17) hC1_0)
            (Real.rpow_nonneg hPs0.le _)
      _ ≤ 1 := hP_C1
  have hP_W_err : 8 * 14400 * Cq * ((2 * N_col + 2 * N_D) * (a + 1) ^ 17) * Ps ^ (-(95 : ℝ)) ≤ 1 := by
    have hpos : 0 ≤ Cq * ((2 * N_col + 2 * N_D) * (a + 1) ^ 17) * Ps ^ (-(95 : ℝ)) :=
      mul_nonneg (mul_nonneg hCq0.le (mul_nonneg (by linarith only [hNcol0, hND0]) (pow_nonneg hT0.le 17)))
        (Real.rpow_nonneg hPs0.le _)
    linarith only [hP_W_nat, hpos]
  have hP_b_small_aux : ∀ {lam : ℝ}, |lam| ≤ C_lam * (a + 1) ^ 4 / Ps →
      (|lam| + Pr.μ) / (2 * a) * (4 * a + 3) ≤ 1 / 24 := by
    intro lam hlam
    have hμ_P : Pr.μ ≤ 10 ^ 5 * (a + 1) ^ 6 / Ps := by
      have hνi : 1 ≤ 1 / ν := by rw [le_div_iff₀ hν0]; linarith only [hν2]
      have hP_le : Ps ^ (-(1 / ν)) ≤ Ps ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hνi])
      rw [Real.rpow_neg_one] at hP_le
      have ha6 : a ^ 6 ≤ (a + 1) ^ 6 := pow_le_pow_left₀ ha.le (by linarith only) 6
      calc Pr.μ ≤ 10 ^ 5 * a ^ 6 * Ps ^ (-(1 / ν)) := hDir.hμ.2
        _ ≤ 10 ^ 5 * (a + 1) ^ 6 * Ps⁻¹ := mul_le_mul (mul_le_mul_of_nonneg_left ha6 (by norm_num))
            hP_le (Real.rpow_nonneg hPs0.le _) (mul_nonneg (by norm_num) (pow_nonneg hT0.le 6))
        _ = 10 ^ 5 * (a + 1) ^ 6 / Ps := by rw [div_eq_mul_inv]
    have h4a : (4 * a + 3) / (2 * a) ≤ 5 := by rw [div_le_iff₀ (by linarith only [ha])]; linarith only [ha800]
    have hp4 : (a + 1) ^ 4 ≤ (a + 1) ^ 22 := pow_le_pow_right₀ hT1 (by norm_num)
    have hp6 : (a + 1) ^ 6 ≤ (a + 1) ^ 22 := pow_le_pow_right₀ hT1 (by norm_num)
    have hsum : |lam| + Pr.μ ≤ (C_lam + 10 ^ 5) * (a + 1) ^ 22 / Ps := by
      have h1 := hlam.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp4 hClam0) hPs0.le)
      have h2 := hμ_P.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp6 (by norm_num)) hPs0.le)
      have he : (C_lam + 10 ^ 5) * (a + 1) ^ 22 / Ps = C_lam * (a + 1) ^ 22 / Ps + 10 ^ 5 * (a + 1) ^ 22 / Ps := by
        generalize (a + 1) ^ 22 = T; ring
      linarith only [h1, h2, he]
    calc (|lam| + Pr.μ) / (2 * a) * (4 * a + 3) = (|lam| + Pr.μ) * ((4 * a + 3) / (2 * a)) := by ring
      _ ≤ ((C_lam + 10 ^ 5) * (a + 1) ^ 22 / Ps) * 5 :=
          mul_le_mul hsum h4a (div_nonneg (by linarith only [ha]) (by linarith only [ha]))
            (div_nonneg (mul_nonneg (by linarith only [hClam0]) (pow_nonneg hT0.le 22)) hPs0.le)
      _ = C₂_thr * (a + 1) ^ 22 / Ps := by rw [hC2_eq]; generalize (a + 1) = T; ring
      _ ≤ 1 / 24 := hP_C2
  have hφS_nle : ‖(φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ N_col * (a + 1) ^ 2 := by
    rw [hφS_norm]; have hp : (1 : ℝ) ≤ (a + 1) ^ 2 := one_le_pow₀ hT1; nlinarith only [hNcol1, hp]
  have hφA_nle : ‖(φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ N_col * (a + 1) ^ 2 :=
    hφA_hi.trans (mul_le_mul_of_nonneg_right (by rw [hNcol_eq]; exact le_max_left _ _) (sq_nonneg _))
  have hηc_mem : |-(100 * Real.log Ps)| ≤ K_h * Real.log Ps := by
    have hlog0 : 0 ≤ Real.log Ps := Real.log_nonneg hP1
    rw [abs_neg, abs_of_nonneg (mul_nonneg (by norm_num) hlog0)]
    exact mul_le_mul_of_nonneg_right hKh100 hlog0
  have hφS_xc : ‖ouRep ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (stripX Ps (-(100 * Real.log Ps)))‖ ≤
      N_mode * (a + 1) ^ 22 := by
    have h := hφS_modes (-(100 * Real.log Ps)) hηc_mem
    change ‖ouRep ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 (-(100 * Real.log Ps)))‖ ≤ _
    linarith only [h, norm_nonneg (ouRep ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof Ps innerC0 (-(100 * Real.log Ps)))),
      norm_nonneg (ouRepD ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 (-(100 * Real.log Ps))) / (Ps : ℂ)),
      norm_nonneg (ouRepD ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof Ps innerC0 (-(100 * Real.log Ps))) / (Ps : ℂ))]
  have hφA_xc : ‖ouRep ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (stripX Ps (-(100 * Real.log Ps)))‖ ≤
      N_mode * (a + 1) ^ 22 := by
    have h := hφA_modes (-(100 * Real.log Ps)) hηc_mem
    change ‖ouRep ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 (-(100 * Real.log Ps)))‖ ≤ _
    linarith only [h, norm_nonneg (ouRep ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof Ps innerC0 (-(100 * Real.log Ps)))),
      norm_nonneg (ouRepD ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 (-(100 * Real.log Ps))) / (Ps : ℂ)),
      norm_nonneg (ouRepD ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof Ps innerC0 (-(100 * Real.log Ps))) / (Ps : ℂ))]
  have hmode_S := forcing_mode_S_lower ha800 hν1 hν2 hPs100 hμ0 hDir hlamS_neg hlamS_asymp hP_xc_diff hP_C3
  have hmode_A : |(ouRep ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 0).re *
      ((lamA - Pr.μ) / (2 * a))| ≤ B_cb * (a + 1) ^ 22 * Pr.μ := by
    rw [hφA0, Complex.one_re, one_mul, abs_div, abs_of_pos (by linarith only [ha] : 0 < 2 * a)]
    have hp21 : (a + 1) ^ 21 ≤ (a + 1) ^ 22 := pow_le_pow_right₀ hT1 (by norm_num)
    have hp0 : (1 : ℝ) ≤ (a + 1) ^ 22 := one_le_pow₀ hT1
    calc |lamA - Pr.μ| / (2 * a) ≤ |lamA - Pr.μ| := div_le_self (abs_nonneg _) (by linarith only [ha800])
      _ ≤ |lamA| + Pr.μ := (abs_sub _ _).trans_eq (by rw [abs_of_pos hμ0])
      _ ≤ KA * (a + 1) ^ 22 * Pr.μ + (a + 1) ^ 22 * Pr.μ :=
          add_le_add (hlamA_μ.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp21 hKA0) hμ0.le))
            (le_mul_of_one_le_left hμ0.le hp0)
      _ = B_cb * (a + 1) ^ 22 * Pr.μ := by rw [hBcb_eq]; generalize (a + 1) = T; ring
  obtain ⟨hS_u', _⟩ := cold_fuel_variation_at ha ha800 hν1 hν2 hDir rfl hPEc hPFc
    hμ0 hμ1 hlamS_le1 hCq0.le hNcol0.le hND0 hNmode0 hBcb0 hP_xc_diff (hP_b_small_aux hlamS_P)
    hP_W_err hP_W_nat φS hφS_eig hφS_star hφS_nle hφS_f1 hφS_f2 hφS_xc (Or.inr hmode_S)
  obtain ⟨hA_u', _⟩ := cold_fuel_variation_at ha ha800 hν1 hν2 hDir rfl hPEc hPFc
    hμ0 hμ1 hlamA_le1 hCq0.le hNcol0.le hND0 hNmode0 hBcb0 hP_xc_diff (hP_b_small_aux hlamA_P)
    hP_W_err hP_W_nat φA hφA_eig hφA_star hφA_nle hφA_f1 hφA_f2 hφA_xc (Or.inl hmode_A)
  have hCq96 : 6 * Cq * Ps ^ (-96 : ℝ) ≤ 1 := by
    have h96 : Ps ^ (-96 : ℝ) ≤ Ps ^ (-40 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
    exact (mul_le_mul (show 6 * Cq ≤ 140000 * (Cq + 1) by linarith only [hCq0]) h96
      (Real.rpow_nonneg hPs0.le _) (by linarith only [hCq0])).trans hcold_E
  have hT4 : (1 : ℝ) ≤ (a + 1) ^ 4 := one_le_pow₀ hT1
  have hT6 : (a + 1) ^ 6 ≤ (a + 1) ^ 24 := pow_le_pow_right₀ hT1 (by norm_num)
  have h2c : 4 * (C_lam * (a + 1) ^ 4) + 2 ≤ (4 * C_lam + 2) * (a + 1) ^ 4 := by nlinarith only [hClam0, hT4]
  have hNc2 : 0 ≤ N_col * (a + 1) ^ 2 := mul_nonneg hNcol0.le (sq_nonneg _)
  have hC120 : 0 ≤ 120 * (4 * C_lam + 2) * N_col :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hClam0])) hNcol0.le
  refine ⟨hlamS_P, hlamA_P, hS_dil1, hS_dil2, hA_dil1, hA_dil2, hφS_nle, hφA_nle,
    fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have h := hS_u' x hx; unfold gw at h
    have heq : -(a / ν * x ^ 2) / 2 = -(a * x ^ 2 / (2 * ν)) := by ring
    rw [heq, ← hNnat_eq] at h; exact h
  · have h := hA_u' x hx; unfold gw at h
    have heq : -(a / ν * x ^ 2) / 2 = -(a * x ^ 2 / (2 * ν)) := by ring
    rw [heq, ← hNnat_eq] at h; exact h
  · have h1 := cold_temp_deriv_bound_at ha ha800 hν1 hν2 hDir rfl hPEc hPFc hCq0.le
      (mul_pos hNcol0 (pow_pos hT0 2)) (mul_nonneg hClam0 (pow_nonneg hT0.le 4))
      hlamS_P hCq96 φS hφS_eig hφS_star hφS_nle x hx
    calc ‖ouRepD ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖
        ≤ 120 * (4 * (C_lam * (a + 1) ^ 4) + 2) * (N_col * (a + 1) ^ 2) := h1
      _ ≤ 120 * ((4 * C_lam + 2) * (a + 1) ^ 4) * (N_col * (a + 1) ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2c (by norm_num)) hNc2
      _ = 120 * (4 * C_lam + 2) * N_col * (a + 1) ^ 6 := by generalize (a + 1) = T; ring
      _ ≤ 120 * (4 * C_lam + 2) * N_col * (a + 1) ^ 24 := mul_le_mul_of_nonneg_left hT6 hC120
  · have h1 := cold_temp_deriv_bound_at ha ha800 hν1 hν2 hDir rfl hPEc hPFc hCq0.le
      (mul_pos hNcol0 (pow_pos hT0 2)) (mul_nonneg hClam0 (pow_nonneg hT0.le 4))
      hlamA_P hCq96 φA hφA_eig hφA_star hφA_nle x hx
    calc ‖ouRepD ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖
        ≤ 120 * (4 * (C_lam * (a + 1) ^ 4) + 2) * (N_col * (a + 1) ^ 2) := h1
      _ ≤ 120 * ((4 * C_lam + 2) * (a + 1) ^ 4) * (N_col * (a + 1) ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2c (by norm_num)) hNc2
      _ = 120 * (4 * C_lam + 2) * N_col * (a + 1) ^ 6 := by generalize (a + 1) = T; ring
      _ ≤ 120 * (4 * C_lam + 2) * N_col * (a + 1) ^ 24 := mul_le_mul_of_nonneg_left hT6 hC120

/-- Pack one column's `centralenvv4_forcing_column_at` + `forcingVec_ae` + opaque-constant rewrites. -/
lemma forcing_column_pack
    {a ν μ Ps P_b Cq K_h H C_ld N_col N_mode C_h N_nat N_D_dil C_lam
      C_B C_F C_hot C_cold C_str aDot μDot lam lamDot : ℝ} {k_ld : ℕ}
    {E F f f' wD rD : ℝ → ℝ} (Pr : CoupledProfile)
    (ha : 0 < a) (ha800 : 800 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hDir : DirectHyp a ν μ Ps innerC0 Cq E F f f')
    (hPE : Pr.E = E) (hPμ : Pr.μ = μ)
    (hCq0 : 0 ≤ Cq) (hPs1 : 100 ≤ Ps) (hPb0 : 0 < P_b) (hPb_le : P_b ≤ 2 * Ps)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hKh20 : 100 ≤ K_h) (hH0 : 0 < H) (hKh_H : 50 * (H + 5) ≤ K_h)
    (hCld0 : 0 ≤ C_ld) (hNcol0 : 0 < N_col) (hNmode0 : 0 ≤ N_mode)
    (hCh0 : 0 ≤ C_h) (hNnat0 : 0 ≤ N_nat) (hNDdil0 : 0 ≤ N_D_dil) (hClam0 : 0 ≤ C_lam)
    (hCB_eq : C_B = 10 ^ 10 * (K_h + 1) ^ 2 * (N_col + N_mode + C_h + 1))
    (hCF_eq : C_F = 3 * N_D_dil + (4 + C_ld) * N_col + 2 * C_B)
    (hChot_eq : C_hot = 3 * 10 ^ 8 * (C_h + 1) * (C_lam + C_ld + 1))
    (hCcold_eq : C_cold = 3 * 10 ^ 10 * (N_nat + (4 * C_lam + 2) * N_col + N_mode + 1) * (C_ld + 1))
    (hCstr_eq : C_str = C_cold + 4 * 10 ^ 7 * (K_h + 1) ^ 2 * (N_mode + 1) * (C_ld + 1))
    (hP_xc_le1 : xof Ps innerC0 (-(100 * Real.log Ps)) ≤ 1)
    (hP_xc_pos : 0 < xof Ps innerC0 (-(100 * Real.log Ps)))
    (hP_xh_ge1 : 1 ≤ xof Ps innerC0 (K_h * Real.log Ps))
    (hKh_half : K_h * Real.log Ps + 2 ≤ Ps / 2)
    (hP_xc_le_xh : xof Ps innerC0 (-(100 * Real.log Ps)) ≤ xof Ps innerC0 (K_h * Real.log Ps))
    (hlogPs_le : Real.log Ps ≤ a + 1)
    (hCq_le : Cq * a ^ 6 ≤ Ps)
    (hP_coldE : 140000 * (Cq + 1) * Ps ^ (-40 : ℝ) ≤ 1)
    (hP_exp50 : 10 ^ 7 * (a + 1) * Ps ^ (H + 6) * Real.exp (-(Ps / 50)) ≤ 1)
    (hP_aT : 102 * a * (a + 1) ≤ Ps)
    (hP_hotE : ∀ x ≥ xof Ps innerC0 (K_h * Real.log Ps), E x ≤ 24 * Ps ^ 2 / (1 + x) ^ 2)
    (hE_pos : ∀ x ≥ 0, 0 < E x)
    (hEc : ContinuousOn E (Ici 0))
    (hEwD_cont : ContinuousOn (fun x => E x * wD x) (Ici 0))
    (hrD_cont : ContinuousOn rD (Ici 0))
    (hH6_strip : ∀ x ≥ 0, ∀ Y : ℝ, |innerC0 + P_b * (x - 1)| ≤ Y →
      |wD x| * (1 / ν * E x * f x) + |rD x| ≤ 10400 * (1 + Y) * (1 / ν * E x * f x))
    (hH6_hot : ∀ x ≥ 1, |wD x| ≤ 450 ∧
      |rD x| ≤ 30600 * P_b * (1 + x) * (1 / ν * E x * f x))
    (hH6_cold : ∀ x, 0 ≤ x → x ≤ 1 →
      |E x * wD x| ≤ 650 * P_b * E x ∧ |ν * rD x| ≤ 33150 * P_b ^ 2 * E x)
    (haDot : |aDot| ≤ 3) (hμDot : |μDot| ≤ 4 * μ)
    (hlam_le : |lam| ≤ C_lam * (a + 1) ^ 4 / Ps)
    (hlamDot : |lamDot| ≤ C_ld * (a + 1) ^ k_ld / Ps)
    (φ : (ouDomain ha).prod (ouDomain ha))
    (hstar : star (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) =
      (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hφ_norm : ‖(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ N_col * (a + 1) ^ 2)
    (hφ_dil1 : ‖dilOp ha ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1,
      (Submodule.mem_prod.mp φ.2).1⟩‖ ≤ N_D_dil * (a + 1) ^ 24)
    (hφ_dil2 : ‖dilOp ha ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2,
      (Submodule.mem_prod.mp φ.2).2⟩‖ ≤ N_D_dil * (a + 1) ^ 24)
    (hφ_strip : ∀ η : ℝ, |η| ≤ K_h * Real.log Ps →
      ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 η)‖ +
      ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof Ps innerC0 η)‖ +
      ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 η) / (Ps : ℂ)‖ +
      ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof Ps innerC0 η) / (Ps : ℂ)‖ ≤
        N_mode * (a + 1) ^ 22)
    (hφ_hot : ∀ x ≥ xof Ps innerC0 (K_h * Real.log Ps),
      ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤
        C_h * (a + 1) ^ 22 * Ps ^ (-(H + 5)) * (1 + x) ^ (1 / 2 : ℝ) ∧
      ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤
        C_h * (a + 1) ^ 22 * (1 + x) ^ (1 / 4 : ℝ) ∧
      ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤
        C_h * (a + 1) ^ 22 * Ps ^ (-(H + 5)) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
      ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤
        C_h * (a + 1) ^ 22 * (|lam| + Ps ^ (-(H + 5))) * (1 + x) ^ (-(1 / 2 : ℝ)))
    (hφ_cold_u' : ∀ x ∈ Icc 0 (xof Ps innerC0 (-(100 * Real.log Ps))),
      Real.exp (-(a * x ^ 2 / (2 * ν))) *
        ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤ N_nat * (a + 1) ^ 35 * μ)
    (hφ_cold_v' : ∀ x ∈ Icc 0 (xof Ps innerC0 (-(100 * Real.log Ps))),
      ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤
        120 * (4 * C_lam + 2) * N_col * (a + 1) ^ 24) :
    let u := fun x => (ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re
    let u' := fun x => (ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re
    let v := fun x => (ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re
    let v' := fun x => (ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re
    let Fu := forcingFu aDot μDot lamDot ν Pr.E wD rD u u' v
    let Fv := forcingFv aDot lamDot ν Pr.E wD rD u v v'
    let Fv_vec := forcingVec ha Pr ν aDot μDot lamDot wD rD φ
    ContinuousOn Fu (Ici 0) ∧ ContinuousOn Fv (Ici 0) ∧
    ((Fv_vec.1 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (Fu x : ℂ)) ∧
    ((Fv_vec.2 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (Fv x : ℂ)) ∧
    ‖R10.toLpOU a (fun x => (forcingReactDensity ν Pr.E wD rD u v x : ℂ))‖ ≤ C_B * (a + 1) ^ 27 ∧
    ‖Fv_vec‖ ≤ C_F * (a + 1) ^ (max k_ld 27 + 2) * Ps ∧
    (∀ x ≥ xof Ps innerC0 (K_h * Real.log Ps),
      |Fu x| ≤ C_hot * (a + 1) ^ (max k_ld 4 + 22) * Ps ^ (-H) * (1 + x) ^ (1 / 2 : ℝ) ∧
      |Fv x| ≤ C_hot * (a + 1) ^ (max k_ld 4 + 22) * Ps ^ (-1 : ℝ) * (1 + x) ^ (1 / 2 : ℝ) ∧
      |Pr.E x * wD x * u x| + |ν * rD x * v x| ≤
        7 * 10 ^ 7 * (C_h + 1) * (a + 1) ^ 22 * Ps ^ (-H) * (1 + x) ^ (1 / 2 : ℝ)) ∧
    (∀ x ∈ Icc 0 (xof Ps innerC0 (-(100 * Real.log Ps))),
      |Fu x| + |Fv x| ≤ C_cold * (a + 1) ^ (k_ld + 41) ∧ |Pr.E x * wD x| + |ν * rD x| ≤ 1) ∧
    (∀ η : ℝ, |η| ≤ K_h * Real.log Ps →
      |Fu (xof Ps innerC0 η)| + |Fv (xof Ps innerC0 η)| ≤ C_str * (a + 1) ^ (k_ld + 41) * Ps ^ 2) ∧
    (∀ x ∈ Icc (xof Ps innerC0 (-(100 * Real.log Ps))) (xof Ps innerC0 (K_h * Real.log Ps)),
      |Pr.E x * wD x * u x + ν * rD x * v x| ≤ 9 * 10 ^ 6 * (K_h + 1) * N_mode * (a + 1) ^ 24 * Pr.E x) := by
  have hν0 : 0 < ν := by linarith only [hν1]
  have hC := centralenvv4_forcing_column_at (k_ld := k_ld) Pr ha ha800 hν1 hν2 hDir hPE hPμ
    hCq0 hPs1 hPb0 hPb_le hμ0 hμ1 hKh20 hH0 hKh_H hCld0 hNcol0 hNmode0 hCh0 hNnat0 hNDdil0 hClam0
    hP_xc_le1 hP_xc_pos hP_xh_ge1 hKh_half hP_xc_le_xh hlogPs_le hCq_le hP_coldE hP_exp50 hP_aT
    hP_hotE hE_pos hEc hEwD_cont hrD_cont hH6_strip hH6_hot hH6_cold haDot hμDot hlam_le hlamDot
    φ hstar hφ_norm hφ_dil1 hφ_dil2 hφ_strip hφ_hot hφ_cold_u' hφ_cold_v'
  obtain ⟨hB_mem, hFuc, hFvc, hB_n, hF_n, hhot_F, hcold_F, hstr_F, hstr_r⟩ := hC
  obtain ⟨hae1, hae2⟩ := forcingVec_ae ha hν0 Pr wD rD φ hstar (fun x hx => by rw [hPE]; exact hE_pos x hx.le) hB_mem
  subst hPE hCstr_eq hCcold_eq hChot_eq hCF_eq hCB_eq
  exact ⟨hFuc, hFvc, hae1, hae2, hB_n, hF_n, hhot_F,
    fun x hx => ⟨(hcold_F x hx).2.1, (hcold_F x hx).2.2⟩, hstr_F, hstr_r⟩


end ForcingCore

end ThermoBlowup.CentralSp
