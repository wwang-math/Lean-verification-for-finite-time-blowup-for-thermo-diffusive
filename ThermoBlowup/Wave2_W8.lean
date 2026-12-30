/-
Copyright (c) 2026. All rights reserved.

# Track W, File 8: Lemma `ampparamv4:domain` and Theorem `ampparamv4:lambda`

Full formalization for the constructed family (`ColdFamily K K'`) of:

1. **Lemma `ampparamv4:domain`** (`ampparamv4_domain_family`, `paper.txt` lines 15002–15028),
   built on the fixed-domain infrastructure in `Wave2_W7.lean`.
2. **Theorem `ampparamv4:lambda`** (`ampparamv4_lambda_family`, `paper.txt` lines 15119–15164).
-/
import ThermoBlowup.Wave2_W7

open MeasureTheory Set Filter Topology Metric Real
open scoped ComplexConjugate InnerProductSpace

namespace ThermoBlowup.Wave2

section AmpParamDomain

variable {K K' : ℝ → ℝ → ℝ}

/-- Opaque-operator helper: for a rank-1 perturbed Riesz projection lifted into `𝒟₀`, every vector
in its range is a `μ`-eigenvector of `L_dom`, and every `μ`-eigenvector of `L_dom` is fixed. -/
lemma ampparamv4_proj_props {a₀ r : ℝ} {c z₀ μ : ℂ} (ha₀ : 0 < a₀)
    {L₀ T_β : (ouDomain ha₀).prod (ouDomain ha₀) →ₗ[ℂ]
      (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀))}
    {L_dom : dom0Submodule ha₀ →L[ℂ] (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀))}
    (hLdom : ∀ w, L_dom w = T_β (dom0ToDom ha₀ w))
    {R₀ : ℂ → (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀))}
    (HR₀ : IsResolventOn L₀ (nonEig L₀) R₀)
    (hU₀ : IsOpen (nonEig L₀))
    (hR₀d : DifferentiableOn ℂ R₀ (nonEig L₀))
    (hcpt₀ : ∀ z, IsCompactOperator (R₀ z))
    (hz₀ : z₀ ∈ nonEig L₀)
    (hr : 0 < r)
    {K_op : (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀))}
    (hK_eq : ∀ g, K_op g = T_β ⟨R₀ z₀ g, HR₀.mem z₀ hz₀ g⟩ - L₀ ⟨R₀ z₀ g, HR₀.mem z₀ hz₀ g⟩)
    (hsub : sphere c r ⊆ {z | z ∈ nonEig L₀ ∧ IsUnit (1 - relComp R₀ K_op z₀ z)})
    (hfr : Module.finrank ℂ (LinearMap.range (rieszP (pertRes R₀ K_op z₀) c r :
      (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →ₗ[ℂ]
      (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)))) = 1)
    (hμ_dist : dist μ c < r)
    (hμ_only : ∀ (w : (ouDomain ha₀).prod (ouDomain ha₀)) (z : ℂ),
      (w : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) ≠ 0 →
      T_β w = z • (w : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →
      dist z c < r → z = μ)
    {Pi_dom : (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ] dom0Submodule ha₀}
    (hP_incl : (dom0Incl ha₀).comp Pi_dom = rieszP (pertRes R₀ K_op z₀) c r) :
    (∀ g, L_dom (Pi_dom g) = μ • dom0Incl ha₀ (Pi_dom g)) ∧
    (∀ w : dom0Submodule ha₀, L_dom w = μ • dom0Incl ha₀ w → Pi_dom (dom0Incl ha₀ w) = w) := by
  let H₀ := Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)
  have hresβ := pert_isResolventOn HR₀ hz₀ hK_eq
  obtain ⟨hVoβ, hVdβ, hVcβ⟩ := pert_open_diff hU₀ hR₀d hcpt₀ z₀ K_op
  constructor
  · intro g
    rw [hLdom]
    have h1 : dom0Incl ha₀ (Pi_dom g) = rieszP (pertRes R₀ K_op z₀) c r g :=
      congrArg (fun T : H₀ →L[ℂ] H₀ => T g) hP_incl
    have hmem : c + (r : ℂ) ∈ sphere c r := by
      rw [mem_sphere_iff_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    obtain ⟨⟨hD_p, hT_p⟩, -⟩ :=
      rieszP_eigen_range hresβ hVoβ hVdβ hVcβ hr hsub hfr hμ_only g (hsub hmem)
    have hto_p : dom0ToDom ha₀ (Pi_dom g) = ⟨rieszP (pertRes R₀ K_op z₀) c r g, hD_p⟩ :=
      Subtype.ext h1
    rw [hto_p, hT_p, ← h1]
  · intro w hw
    obtain ⟨-, -, -, -, -, hinβ, -⟩ := riesz_package hresβ hVoβ hVdβ hVcβ hr hsub
    have h1 : rieszP (pertRes R₀ K_op z₀) c r (dom0Incl ha₀ w) = dom0Incl ha₀ w :=
      hinβ (dom0ToDom ha₀ w) μ (by rw [← hLdom]; exact hw) hμ_dist
    apply dom0Incl_injective ha₀
    exact (congrArg (fun T : H₀ →L[ℂ] H₀ => T (dom0Incl ha₀ w)) hP_incl).trans h1

/-- Opaque-operator helper for base Riesz projection identification at `β₀`. -/
lemma ampparamv4_base_riesz_eq {a₀ r : ℝ} {c z₀ : ℂ} (ha₀ : 0 < a₀)
    {L₀ : (ouDomain ha₀).prod (ouDomain ha₀) →ₗ[ℂ]
      (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀))}
    {R₀ R' : ℂ → (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀))}
    (HR₀ : IsResolventOn L₀ (nonEig L₀) R₀)
    (HR' : IsResolventOn L₀ (nonEig L₀) R')
    (hr : 0 < r) (hz₀ : z₀ ∈ nonEig L₀)
    (hS : sphere c r ⊆ nonEig L₀) (hRc : ContinuousOn R₀ (sphere c r))
    {K0 : (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀))} (hK0 : K0 = 0) :
    (dom0Incl ha₀).comp ((dom0Lift ha₀ (R₀ z₀) (HR₀.mem z₀ hz₀)).comp
      (leftPertInt (fun z => 1 + (z₀ - z) • R₀ z) R₀ K0 z₀ c r)) = rieszP R' c r := by
  subst hK0
  have hbase : pertRes R₀ 0 z₀ = R₀ := by funext z; simp [pertRes, relComp]
  have hreb : rieszP R₀ c r = R₀ z₀ * leftPertInt (fun z => 1 + (z₀ - z) • R₀ z) R₀ 0 z₀ c r :=
    (congrArg (fun R => rieszP R c r) hbase.symm).trans
      (rieszP_pert_rebase HR₀ hr hz₀ hS hRc (K := 0) fun z _ => by simp [relComp])
  have h0 : (dom0Incl ha₀).comp ((dom0Lift ha₀ (R₀ z₀) (HR₀.mem z₀ hz₀)).comp
      (leftPertInt (fun z => 1 + (z₀ - z) • R₀ z) R₀ 0 z₀ c r)) = rieszP R₀ c r := by
    rw [← ContinuousLinearMap.comp_assoc, dom0Incl_comp_dom0Lift]; exact hreb.symm
  exact h0.trans (rieszP_congr_res HR₀ HR' hr.le hS)

/-- Helper for `ampparamv4_domain_family`: identify the normalized fixed-domain amplitude section
`φ_amp_dom β` with the embedded actual column `WA` inside the rank-1 perturbed Riesz range. -/
lemma ampparamv4_ident_phi_amp {a₀ r_a : ℝ} {z₀ μ_a : ℂ} (ha₀ : 0 < a₀)
    {L₀ T_β : (ouDomain ha₀).prod (ouDomain ha₀) →ₗ[ℂ]
      (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀))}
    {L_dom : dom0Submodule ha₀ →L[ℂ] (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀))}
    (hLdom : ∀ w, L_dom w = T_β (dom0ToDom ha₀ w))
    {R₀ : ℂ → (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀))}
    (HR₀ : IsResolventOn L₀ (nonEig L₀) R₀)
    (hU₀ : IsOpen (nonEig L₀))
    (hR₀d : DifferentiableOn ℂ R₀ (nonEig L₀))
    (hcpt₀ : ∀ z, IsCompactOperator (R₀ z))
    (hz₀ : z₀ ∈ nonEig L₀)
    (hr_a : 0 < r_a)
    {K_op : (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀))}
    (hK_eq : ∀ g, K_op g = T_β ⟨R₀ z₀ g, HR₀.mem z₀ hz₀ g⟩ - L₀ ⟨R₀ z₀ g, HR₀.mem z₀ hz₀ g⟩)
    (hsuba : sphere (0 : ℂ) r_a ⊆ {z | z ∈ nonEig L₀ ∧ IsUnit (1 - relComp R₀ K_op z₀ z)})
    (hfraβ : Module.finrank ℂ (LinearMap.range (rieszP (pertRes R₀ K_op z₀) 0 r_a :
      (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →ₗ[ℂ]
      (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)))) = 1)
    (hμa_dist : dist μ_a 0 < r_a)
    (hμa_only : ∀ (w : (ouDomain ha₀).prod (ouDomain ha₀)) (z : ℂ),
      (w : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) ≠ 0 →
      T_β w = z • (w : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →
      dist z 0 < r_a → z = μ_a)
    {Pi_amp_β : (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ] dom0Submodule ha₀}
    (hPa_incl : (dom0Incl ha₀).comp Pi_amp_β = rieszP (pertRes R₀ K_op z₀) 0 r_a)
    (v₀ : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀))
    (hevβ : dom0EvalU0 ha₀ (Pi_amp_β v₀) ≠ 0)
    {WA : (ouDomain ha₀).prod (ouDomain ha₀)}
    (hWA_ne : (WA : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) ≠ 0)
    (hWA_eig : T_β WA = μ_a • (WA : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)))
    (hWA_0 : ouRep ha₀ (WA : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)).1 0 = 1) :
    let φ_β : dom0Submodule ha₀ := (dom0EvalU0 ha₀ (Pi_amp_β v₀))⁻¹ • Pi_amp_β v₀
    L_dom φ_β = μ_a • dom0Incl ha₀ φ_β ∧
      dom0EvalU0 ha₀ φ_β = 1 ∧
      dom0Incl ha₀ φ_β = (WA : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) := by
  intro φ_β
  let H₀ := Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)
  have hresβ := pert_isResolventOn HR₀ hz₀ hK_eq
  obtain ⟨hVoβ, hVdβ, hVcβ⟩ := pert_open_diff hU₀ hR₀d hcpt₀ z₀ K_op
  have hφ_eig_gen : ∀ c : ℂ, L_dom (c • Pi_amp_β v₀) = μ_a • dom0Incl ha₀ (c • Pi_amp_β v₀) :=
    fun c => by
      rw [hLdom, dom0ToDom_smul, map_smul]
      have h1 : dom0Incl ha₀ (Pi_amp_β v₀) = rieszP (pertRes R₀ K_op z₀) 0 r_a v₀ :=
        congrArg (fun T : H₀ →L[ℂ] H₀ => T v₀) hPa_incl
      obtain ⟨⟨hD_p, hT_p⟩, -⟩ :=
        rieszP_eigen_range hresβ hVoβ hVdβ hVcβ hr_a hsuba hfraβ hμa_only v₀
          (hsuba (by rw [mem_sphere_zero_iff_norm]; exact Complex.norm_real r_a |>.trans (by simp [abs_of_pos hr_a])))
      have hto_p : dom0ToDom ha₀ (Pi_amp_β v₀) = ⟨rieszP (pertRes R₀ K_op z₀) 0 r_a v₀, hD_p⟩ :=
        Subtype.ext h1
      rw [hto_p, hT_p, smul_comm, ← h1, (dom0Incl ha₀).map_smul]
  have hφ_eig : L_dom φ_β = μ_a • dom0Incl ha₀ φ_β := hφ_eig_gen (dom0EvalU0 ha₀ (Pi_amp_β v₀))⁻¹
  have hφ_ev1 : dom0EvalU0 ha₀ φ_β = 1 := by
    simp only [φ_β, map_smul, smul_eq_mul]; exact inv_mul_cancel₀ hevβ
  have hφ_eq_WA : dom0Incl ha₀ φ_β = (WA : H₀) := by
    obtain ⟨-, -, -, -, -, hinβ, -⟩ := riesz_package hresβ hVoβ hVdβ hVcβ hr_a hsuba
    have hWA_in : rieszP (pertRes R₀ K_op z₀) 0 r_a (WA : H₀) = (WA : H₀) :=
      hinβ WA μ_a hWA_eig hμa_dist
    have hφ_in : rieszP (pertRes R₀ K_op z₀) 0 r_a (dom0Incl ha₀ φ_β) = dom0Incl ha₀ φ_β :=
      hinβ (dom0ToDom ha₀ φ_β) μ_a (by rw [← hLdom]; exact hφ_eig) hμa_dist
    let V := LinearMap.range (rieszP (pertRes R₀ K_op z₀) 0 r_a : H₀ →ₗ[ℂ] H₀)
    have hWA_neV : (⟨(WA : H₀), ⟨WA.1, hWA_in⟩⟩ : V) ≠ 0 := fun h0 => hWA_ne (congrArg Subtype.val h0)
    obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_ne_zero' _ hWA_neV).mp hfraβ ⟨_, ⟨_, hφ_in⟩⟩
    have hscale : dom0Incl ha₀ φ_β = t • (WA : H₀) := (congrArg Subtype.val ht).symm
    have hdom_eq : φ_β = t • dom0OfDom ha₀ WA :=
      dom0Incl_injective ha₀ (by rw [(dom0Incl ha₀).map_smul t (dom0OfDom ha₀ WA), dom0Incl_dom0OfDom]; exact hscale)
    have ht1 : t = 1 := by
      have h1 := congrArg (dom0EvalU0 ha₀) hdom_eq
      rw [hφ_ev1, map_smul, smul_eq_mul, dom0EvalU0_apply, dom0Incl_dom0OfDom, hWA_0, mul_one] at h1
      exact h1.symm
    rw [hscale, ht1, one_smul]
  exact ⟨hφ_eig, hφ_ev1, hφ_eq_WA⟩

/-- Helper for `ampparamv4_domain_family`: rank-2 exhaustion inside `ball 0 r_0` plus sign
separation of `μ_s` and `μ_a`. -/
lemma ampparamv4_exhaust_two {a₀ ν r_a : ℝ} {z₀ μ_s μ_a : ℂ}
    (ha₀ : 0 < a₀) (hν2 : ν < 1)
    {L₀ T_β : (ouDomain ha₀).prod (ouDomain ha₀) →ₗ[ℂ]
      (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀))}
    {R₀ : ℂ → (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀))}
    (HR₀ : IsResolventOn L₀ (nonEig L₀) R₀)
    (hU₀ : IsOpen (nonEig L₀))
    (hR₀d : DifferentiableOn ℂ R₀ (nonEig L₀))
    (hcpt₀ : ∀ z, IsCompactOperator (R₀ z))
    (hz₀ : z₀ ∈ nonEig L₀)
    {K_op : (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀))}
    (hK_eq : ∀ g, K_op g = T_β ⟨R₀ z₀ g, HR₀.mem z₀ hz₀ g⟩ - L₀ ⟨R₀ z₀ g, HR₀.mem z₀ hz₀ g⟩)
    (hsub0 : sphere (0 : ℂ) (1 / 32 * a₀) ⊆ {z | z ∈ nonEig L₀ ∧ IsUnit (1 - relComp R₀ K_op z₀ z)})
    (hfr0β : Module.finrank ℂ (LinearMap.range (rieszP (pertRes R₀ K_op z₀) 0 (1 / 32 * a₀) :
      (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →ₗ[ℂ]
      (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)))) = 2)
    (hgeom2 : r_a < 3 / 4 * ‖pocketZ0 a₀ ν‖)
    (hgeom3 : 5 / 4 * ‖pocketZ0 a₀ ν‖ < 1 / 32 * a₀)
    (hμs_dist : dist μ_s (pocketZ0 a₀ ν) < 1 / 4 * ‖pocketZ0 a₀ ν‖)
    (hμa_dist : dist μ_a 0 < r_a)
    {us ua : (ouDomain ha₀).prod (ouDomain ha₀)}
    (hus_ne : (us : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) ≠ 0)
    (hus_eig : T_β us = μ_s • (us : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)))
    (hua_ne : (ua : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) ≠ 0)
    (hua_eig : T_β ua = μ_a • (ua : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀))) :
    μ_s.re < 0 ∧
      ∀ (w : (ouDomain ha₀).prod (ouDomain ha₀)) (z : ℂ),
        (w : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) ≠ 0 →
        T_β w = z • (w : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →
        dist z 0 < 1 / 32 * a₀ → z = μ_s ∨ z = μ_a := by
  have hzs_neg_re : (pocketZ0 a₀ ν).re < 0 := by
    unfold pocketZ0
    simp only [Complex.ofReal_re]
    have hkg : 0 < kumG (a₀ / 2) := kumG_pos (by positivity)
    have h1 : 0 < 2 * a₀ / kumG (a₀ / 2) := by positivity
    have h1ν : 0 < 1 - ν := by linarith only [hν2]
    have h2 : 0 < 1 + a₀ ^ 2 / (2 * (1 - ν)) := by
      have hpos : 0 < a₀ ^ 2 / (2 * (1 - ν)) := by positivity
      linarith only [hpos]
    nlinarith only [h1, h2]
  have hzs_im : (pocketZ0 a₀ ν).im = 0 := by unfold pocketZ0; exact Complex.ofReal_im _
  have hzs_norm : ‖pocketZ0 a₀ ν‖ = -(pocketZ0 a₀ ν).re := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, hzs_im, zero_pow two_ne_zero, add_zero,
      Real.sqrt_sq_eq_abs, abs_of_neg hzs_neg_re]
  have hμs_re_neg : μ_s.re < 0 := by
    have h1 : |μ_s.re - (pocketZ0 a₀ ν).re| ≤ ‖μ_s - pocketZ0 a₀ ν‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (μ_s - pocketZ0 a₀ ν)
    rw [← dist_eq_norm] at h1
    have h3 := (abs_lt.mp (h1.trans_lt hμs_dist)).2
    linarith only [h3, hzs_norm, hzs_neg_re]
  have hμs_in0 : dist μ_s 0 < 1 / 32 * a₀ := by
    rw [dist_zero_right]
    calc ‖μ_s‖ ≤ ‖μ_s - pocketZ0 a₀ ν‖ + ‖pocketZ0 a₀ ν‖ := norm_le_norm_sub_add _ _
      _ < 1 / 4 * ‖pocketZ0 a₀ ν‖ + ‖pocketZ0 a₀ ν‖ := by rw [← dist_eq_norm]; linarith only [hμs_dist]
      _ = 5 / 4 * ‖pocketZ0 a₀ ν‖ := by ring
      _ < 1 / 32 * a₀ := hgeom3
  have hμa_in0 : dist μ_a 0 < 1 / 32 * a₀ := by
    rw [dist_zero_right] at hμa_dist ⊢
    exact hμa_dist.trans (hgeom2.trans (by linarith only [hgeom3, norm_nonneg (pocketZ0 a₀ ν)]))
  have hμs_ne_μa : μ_s ≠ μ_a := by
    intro heq; rw [heq] at hμs_dist
    have htri : ‖pocketZ0 a₀ ν‖ ≤ ‖μ_a‖ + dist μ_a (pocketZ0 a₀ ν) := by
      rw [dist_eq_norm, norm_sub_rev]; exact norm_le_insert' _ _
    rw [dist_zero_right] at hμa_dist
    linarith only [htri, hμa_dist, hμs_dist, hgeom2, hzs_norm, hzs_neg_re]
  refine ⟨hμs_re_neg, ?_⟩
  have hresβ := pert_isResolventOn HR₀ hz₀ hK_eq
  obtain ⟨hVoβ, hVdβ, hVcβ⟩ := pert_open_diff hU₀ hR₀d hcpt₀ z₀ K_op
  intro w z hw_ne hw_eig hz_in0
  by_contra hneither
  push Not at hneither
  let eigs : Fin 3 → ℂ := ![μ_s, μ_a, z]
  let vecs : Fin 3 → (ouDomain ha₀).prod (ouDomain ha₀) := ![us, ua, w]
  have hinj : Function.Injective eigs := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [eigs] at hij ⊢
    · exact absurd hij hμs_ne_μa
    · exact absurd hij.symm hneither.1
    · exact absurd hij.symm hμs_ne_μa
    · exact absurd hij.symm hneither.2
    · exact absurd hij hneither.1
    · exact absurd hij hneither.2
  have h3 := eigen_count_le_finrank hresβ hVoβ hVdβ hVcβ (by positivity : 0 < 1 / 32 * a₀) hsub0 eigs hinj vecs
    (fun i => by fin_cases i <;> simp [vecs, hus_ne, hua_ne, hw_ne])
    (fun i => by fin_cases i <;> simp [vecs, eigs, hus_eig, hua_eig, hw_eig])
    (fun i => by fin_cases i; exact hμs_in0; exact hμa_in0; exact hz_in0)
  omega

/-- Helper for `ampparamv4_domain_family`: embed a hot-bounded actual eigenpair `(φ, lam)` at `β`
into the fixed base domain `(ouDomain ha₀)²`. -/
lemma ampparamv4_embed_mode {K K' : ℝ → ℝ → ℝ} {a₀ a ν β₀ β lam x_h C_h Ps : ℝ}
    (ha₀ : 0 < a₀) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hν0 : 0 < ν)
    {Pr₀ Pr : CoupledProfile}
    (hE0_v : ∀ x (hx : 0 < x), Pr₀.E x = ProfileC1.refEBcf K K' ν β₀ ⟨x, hx.le⟩)
    (hF0_v : ∀ x (hx : 0 < x), ν⁻¹ * Pr₀.F x = ProfileC1.refRBcf K K' ν β₀ ⟨x, hx.le⟩)
    (hμ0_v : Pr₀.μ = ProfileC1.refMu K K' ν β₀)
    (hE_v : ∀ x (hx : 0 < x), Pr.E x = ProfileC1.refEBcf K K' ν β ⟨x, hx.le⟩)
    (hF_v : ∀ x (hx : 0 < x), ν⁻¹ * Pr.F x = ProfileC1.refRBcf K K' ν β ⟨x, hx.le⟩)
    (hμ_v : Pr.μ = ProfileC1.refMu K K' ν β)
    (ha_eq : a = ProfileC1.refA K K' ν β)
    (hEc : Continuous Pr.E) (hFc : Continuous Pr.F)
    (hCh0 : 0 ≤ C_h) (hPs0 : 0 < Ps) (hxh1 : 1 ≤ x_h)
    (φ : (ouDomain ha).prod (ouDomain ha))
    (hφ_ne : (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ≠ 0)
    (hφ_star : star (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = φ)
    (hφ_eig : coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) φ =
      (lam : ℂ) • (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hhot : ∀ x ≥ x_h,
      ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤
        C_h * (a + 1) ^ 22 * (1 + x) ^ (1 / 4 : ℝ) ∧
      ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤
        C_h * (a + 1) ^ 22 * Ps ^ (-(1 : ℝ)) * (1 + x) ^ (1 / 2 : ℝ) ∧
      ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤
        C_h * (a + 1) ^ 22 * Ps ^ (-(1 : ℝ)) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
      ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤
        C_h * (a + 1) ^ 22 * (|lam| + Ps ^ (-(1 : ℝ))) * (1 + x) ^ (-(1 / 2 : ℝ))) :
    ∃ W : (ouDomain ha₀).prod (ouDomain ha₀),
      (W : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) ≠ 0 ∧
      driftFamily ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0)
        (ProfileC1.refA K K' ν) (physMultPert K K' ν β₀ ha₀) β W =
        (lam : ℂ) • (W : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) ∧
      (∀ x ≥ 0, ouRep ha₀ (W : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)).1 x =
        ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x) ∧
      (∀ x ≥ 0, ouRep ha₀ (W : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)).2 x =
        ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x) := by
  set C_bnd : ℝ := 2 * (C_h * (a + 1) ^ 22 * (1 + |lam| + Ps ^ (-(1 : ℝ))) + 1)
  have hCb0 : 0 ≤ C_bnd := by positivity
  have hA0 : 0 ≤ C_h * (a + 1) ^ 22 := by positivity
  have hP0 : 0 ≤ Ps ^ (-(1 : ℝ)) := Real.rpow_nonneg hPs0.le _
  have hL0 : 0 ≤ |lam| := abs_nonneg _
  have h1 : C_h * (a + 1) ^ 22 ≤ C_bnd := by simp only [C_bnd]; nlinarith only [hA0, hP0, hL0]
  have h2 : C_h * (a + 1) ^ 22 * Ps ^ (-(1 : ℝ)) ≤ C_bnd := by simp only [C_bnd]; nlinarith only [hA0, hP0, hL0]
  have h3 : C_h * (a + 1) ^ 22 * (|lam| + Ps ^ (-(1 : ℝ))) ≤ C_bnd := by simp only [C_bnd]; nlinarith only [hA0, hP0, hL0]
  obtain ⟨Cg, hCg⟩ := ampparamv4_poly_of_hot ha φ (x_h := x_h) (C_bnd := C_bnd) fun x hx => by
    obtain ⟨p_v, p_u, p_du, p_dv⟩ := hhot x hx
    have h1x : 1 ≤ 1 + x := by linarith only [hxh1, hx]
    have hrp14 : (1 + x) ^ (1 / 4 : ℝ) ≤ 1 + x :=
      (Real.rpow_le_rpow_of_exponent_le h1x (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans (by rw [Real.rpow_one])
    have hrp12 : (1 + x) ^ (1 / 2 : ℝ) ≤ 1 + x :=
      (Real.rpow_le_rpow_of_exponent_le h1x (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans (by rw [Real.rpow_one])
    have hrpm : (1 + x) ^ (-(1 / 2 : ℝ)) ≤ 1 + x :=
      (Real.rpow_le_rpow_of_exponent_le h1x (by norm_num : -(1 / 2 : ℝ) ≤ 1)).trans (by rw [Real.rpow_one])
    exact ⟨p_u.trans ((mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (by linarith only [h1x]) _)).trans
        (mul_le_mul_of_nonneg_left hrp12 hCb0)),
      p_v.trans ((mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (by linarith only [h1x]) _)).trans
        (mul_le_mul_of_nonneg_left hrp14 hCb0)),
      p_du.trans ((mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (by linarith only [h1x]) _)).trans
        (mul_le_mul_of_nonneg_left hrpm hCb0)),
      p_dv.trans ((mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg (by linarith only [h1x]) _)).trans
        (mul_le_mul_of_nonneg_left hrpm hCb0))⟩
  exact classical_eigen_mem_fixedDomain ha₀ ha hν1 hν2.le hE0_v hF0_v hμ0_v hE_v hF_v hμ_v ha_eq.symm
    hEc hFc φ hφ_ne hφ_star hφ_eig hCg

set_option maxHeartbeats 1600000 in
/-- Helper for `ampparamv4_domain_family`: pointwise mode identification at `β ∈ ball β₀ δ`,
extracted to keep `ampparamv4_domain_family` modular and well under the heartbeat budget. -/
private lemma ampparamv4_ident_step {K K' : ℝ → ℝ → ℝ} {ν N₀ β₀ β : ℝ}
    {ha₀ : 0 < (mZero K K' β₀ ν).2.2.2.1} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hν0 : 0 < ν)
    (ha₀_800 : 800 ≤ (mZero K K' β₀ ν).2.2.2.1)
    {Pr₀ : CoupledProfile}
    (hPE₀ : Pr₀.E = profE K K' β₀ ν (mZero K K' β₀ ν))
    (hPμ₀ : Pr₀.μ = mMu K ν (mZero K K' β₀ ν).2.2.2.1 (mZero K K' β₀ ν).2.2.1)
    (hPF₀ : ∀ x, Pr₀.F x = profE K K' β₀ ν (mZero K K' β₀ ν) x *
      asmF K K' β₀ ν (mZero K K' β₀ ν) (max x 0))
    (hER_β₀ : ∀ ξ : Ici (0 : ℝ), ProfileC1.refEBcf K K' ν β₀ ξ = ProfileC1.refE K K' ν β₀ ξ ∧
      ProfileC1.refRBcf K K' ν β₀ ξ = ProfileC1.refR K K' ν β₀ ξ)
    (hER_β : ∀ ξ : Ici (0 : ℝ), ProfileC1.refEBcf K K' ν β ξ = ProfileC1.refE K K' ν β ξ ∧
      ProfileC1.refRBcf K K' ν β ξ = ProfileC1.refR K K' ν β ξ)
    {L₀ T_β : (ouDomain ha₀).prod (ouDomain ha₀) →ₗ[ℂ]
      (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1))}
    {L_dom : dom0Submodule ha₀ →L[ℂ]
      (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1))}
    (hLdom : ∀ w, L_dom w = T_β (dom0ToDom ha₀ w))
    (hT_eq : T_β = driftFamily ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0)
      (ProfileC1.refA K K' ν) (physMultPert K K' ν β₀ ha₀) β)
    {R₀ : ℂ → (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1))}
    (HR₀ : IsResolventOn L₀ (nonEig L₀) R₀)
    (hU₀ : IsOpen (nonEig L₀))
    (hR₀d : DifferentiableOn ℂ R₀ (nonEig L₀))
    (hcpt₀ : ∀ z, IsCompactOperator (R₀ z))
    {z₀ μ_s μ_a : ℂ}
    (hz₀ : z₀ ∈ nonEig L₀)
    (hr_a : 0 < 2 * (mZero K K' β₀ ν).2.2.2.1 * N₀ / kumG ((mZero K K' β₀ ν).2.2.2.1 / 2))
    {K_op : (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1))}
    (hK_eq : ∀ g, K_op g = T_β ⟨R₀ z₀ g, HR₀.mem z₀ hz₀ g⟩ - L₀ ⟨R₀ z₀ g, HR₀.mem z₀ hz₀ g⟩)
    (hsub0 : sphere (0 : ℂ) (1 / 32 * (mZero K K' β₀ ν).2.2.2.1) ⊆
      {z | z ∈ nonEig L₀ ∧ IsUnit (1 - relComp R₀ K_op z₀ z)})
    (hfr0β : Module.finrank ℂ (LinearMap.range (rieszP (pertRes R₀ K_op z₀) 0
      (1 / 32 * (mZero K K' β₀ ν).2.2.2.1) :
      (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) →ₗ[ℂ]
      (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)))) = 2)
    (hsuba : sphere (0 : ℂ) (2 * (mZero K K' β₀ ν).2.2.2.1 * N₀ / kumG ((mZero K K' β₀ ν).2.2.2.1 / 2)) ⊆
      {z | z ∈ nonEig L₀ ∧ IsUnit (1 - relComp R₀ K_op z₀ z)})
    (hfraβ : Module.finrank ℂ (LinearMap.range (rieszP (pertRes R₀ K_op z₀) 0
      (2 * (mZero K K' β₀ ν).2.2.2.1 * N₀ / kumG ((mZero K K' β₀ ν).2.2.2.1 / 2)) :
      (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) →ₗ[ℂ]
      (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)))) = 1)
    (hgeom2 : 2 * (mZero K K' β₀ ν).2.2.2.1 * N₀ / kumG ((mZero K K' β₀ ν).2.2.2.1 / 2) <
      3 / 4 * ‖pocketZ0 (mZero K K' β₀ ν).2.2.2.1 ν‖)
    (hgeom3 : 5 / 4 * ‖pocketZ0 (mZero K K' β₀ ν).2.2.2.1 ν‖ < 1 / 32 * (mZero K K' β₀ ν).2.2.2.1)
    (hμs_dist : dist μ_s (pocketZ0 (mZero K K' β₀ ν).2.2.2.1 ν) <
      1 / 4 * ‖pocketZ0 (mZero K K' β₀ ν).2.2.2.1 ν‖)
    (hμa_dist : dist μ_a 0 < 2 * (mZero K K' β₀ ν).2.2.2.1 * N₀ / kumG ((mZero K K' β₀ ν).2.2.2.1 / 2))
    {us ua : (ouDomain ha₀).prod (ouDomain ha₀)}
    (hus_ne : (us : Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) ≠ 0)
    (hus_eig : T_β us = μ_s • (us : Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)))
    (hua_ne : (ua : Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) ≠ 0)
    (hua_eig : T_β ua = μ_a • (ua : Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)))
    (hμa_only : ∀ (w : (ouDomain ha₀).prod (ouDomain ha₀)) (z : ℂ),
      (w : Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) ≠ 0 →
      T_β w = z • (w : Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) →
      dist z 0 < 2 * (mZero K K' β₀ ν).2.2.2.1 * N₀ / kumG ((mZero K K' β₀ ν).2.2.2.1 / 2) → z = μ_a)
    {Pi_amp_β : (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) →L[ℂ] dom0Submodule ha₀}
    (hPa_incl : (dom0Incl ha₀).comp Pi_amp_β =
      rieszP (pertRes R₀ K_op z₀) 0
        (2 * (mZero K K' β₀ ν).2.2.2.1 * N₀ / kumG ((mZero K K' β₀ ν).2.2.2.1 / 2)))
    (v₀ : Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1))
    (hevβ : dom0EvalU0 ha₀ (Pi_amp_β v₀) ≠ 0)
    -- Hot modes at `β`
    {ha_h : 0 < (mZero K K' β ν).2.2.2.1} {Pr_h : CoupledProfile} {Ps_h lamS_h lamA_h K_h C_h : ℝ}
    {φS_h φA_h : (ouDomain ha_h).prod (ouDomain ha_h)}
    (hPE_h : Pr_h.E = profE K K' β ν (mZero K K' β ν))
    (hPμ_h : Pr_h.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1)
    (hPF_h : ∀ x, Pr_h.F x = profE K K' β ν (mZero K K' β ν) x *
      asmF K K' β ν (mZero K K' β ν) (max x 0))
    (hEc_h : Continuous Pr_h.E) (hFc_h : Continuous Pr_h.F)
    (ha800_h : 800 ≤ (mZero K K' β ν).2.2.2.1) (hPs_h0 : 0 < Ps_h) (hCh0 : 0 ≤ C_h)
    (hlamS_h_neg : lamS_h < 0) (hlamS_h_le1 : |lamS_h| ≤ 1)
    (hφS_h_eig : coupledOp ha_h hν1 hν2.le Pr_h.Vm Pr_h.Bm (Pr_h.Cm hν0) (Pr_h.Rm hν0) φS_h =
      (lamS_h : ℂ) • (φS_h : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)))
    (hφS_h_norm : ‖(φS_h : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ = 1)
    (hφS_h_star : star (φS_h : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = φS_h)
    (hlamA_h_lt : |lamA_h| < 2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2))
    (hlamA_h_le1 : |lamA_h| ≤ 1)
    (hφA_h_eig : coupledOp ha_h hν1 hν2.le Pr_h.Vm Pr_h.Bm (Pr_h.Cm hν0) (Pr_h.Rm hν0) φA_h =
      (lamA_h : ℂ) • (φA_h : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)))
    (hφA_h0 : ouRep ha_h (φA_h : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 0 = 1)
    (hφA_h_star : star (φA_h : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = φA_h)
    (hxh1_h : 1 ≤ xof Ps_h innerC0 (K_h * Real.log Ps_h))
    (hS_hot : ∀ x ≥ xof Ps_h innerC0 (K_h * Real.log Ps_h),
      ‖ouRep ha_h (φS_h : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 x‖ ≤
        C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * (1 + x) ^ (1 / 4 : ℝ) ∧
      ‖ouRep ha_h (φS_h : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x‖ ≤
        C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * Ps_h ^ (-(1 : ℝ)) * (1 + x) ^ (1 / 2 : ℝ) ∧
      ‖ouRepD ha_h (φS_h : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x‖ ≤
        C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * Ps_h ^ (-(1 : ℝ)) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
      ‖ouRepD ha_h (φS_h : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 x‖ ≤
        C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * (|lamS_h| + Ps_h ^ (-(1 : ℝ))) * (1 + x) ^ (-(1 / 2 : ℝ)))
    (hA_hot : ∀ x ≥ xof Ps_h innerC0 (K_h * Real.log Ps_h),
      ‖ouRep ha_h (φA_h : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 x‖ ≤
        C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * (1 + x) ^ (1 / 4 : ℝ) ∧
      ‖ouRep ha_h (φA_h : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x‖ ≤
        C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * Ps_h ^ (-(1 : ℝ)) * (1 + x) ^ (1 / 2 : ℝ) ∧
      ‖ouRepD ha_h (φA_h : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x‖ ≤
        C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * Ps_h ^ (-(1 : ℝ)) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
      ‖ouRepD ha_h (φA_h : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 x‖ ≤
        C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * (|lamA_h| + Ps_h ^ (-(1 : ℝ))) * (1 + x) ^ (-(1 / 2 : ℝ)))
    -- Pocket data at `β`
    {ha_p : 0 < (mZero K K' β ν).2.2.2.1} {Pr_p : CoupledProfile}
    {R_p : ℂ → (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))}
    {lamS_p lamA_p : ℝ}
    (hPE_p : Pr_p.E = profE K K' β ν (mZero K K' β ν))
    (hPμ_p : Pr_p.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1)
    (hPF_p : ∀ x, Pr_p.F x = profE K K' β ν (mZero K K' β ν) x *
      asmF K K' β ν (mZero K K' β ν) (max x 0))
    (HR_p : IsResolventOn (coupledLin ha_p hν1 hν2.le Pr_p.Vm Pr_p.Bm (Pr_p.Cm hν0) (Pr_p.Rm hν0))
      (nonEig (coupledLin ha_p hν1 hν2.le Pr_p.Vm Pr_p.Bm (Pr_p.Cm hν0) (Pr_p.Rm hν0))) R_p)
    (hlamS_p_ex : ∃ w : (ouDomain ha_p).prod (ouDomain ha_p),
      (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 ∧
      coupledOp ha_p hν1 hν2.le Pr_p.Vm Pr_p.Bm (Pr_p.Cm hν0) (Pr_p.Rm hν0) w = (lamS_p : ℂ) •
        (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)))
    (hdistS_p : dist (lamS_p : ℂ) (pocketZ0 (mZero K K' β ν).2.2.2.1 ν) <
      1 / 4 * ‖pocketZ0 (mZero K K' β ν).2.2.2.1 ν‖)
    (honlyS_p : ∀ (w : (ouDomain ha_p).prod (ouDomain ha_p)) (z : ℂ),
      (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 →
      coupledOp ha_p hν1 hν2.le Pr_p.Vm Pr_p.Bm (Pr_p.Cm hν0) (Pr_p.Rm hν0) w = z •
        (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →
      dist z (pocketZ0 (mZero K K' β ν).2.2.2.1 ν) <
        1 / 4 * ‖pocketZ0 (mZero K K' β ν).2.2.2.1 ν‖ → z = (lamS_p : ℂ))
    (hlamA_p_ex : ∃ w : (ouDomain ha_p).prod (ouDomain ha_p),
      (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 ∧
      coupledOp ha_p hν1 hν2.le Pr_p.Vm Pr_p.Bm (Pr_p.Cm hν0) (Pr_p.Rm hν0) w = (lamA_p : ℂ) •
        (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)))
    (habsA_p : |lamA_p| < 2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2))
    (hSa_p : sphere (0 : ℂ) (2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2)) ⊆
      nonEig (coupledLin ha_p hν1 hν2.le Pr_p.Vm Pr_p.Bm (Pr_p.Cm hν0) (Pr_p.Rm hν0)))
    (hka_p : Module.finrank ℂ (LinearMap.range (rieszP R_p 0
      (2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2)) :
      (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →ₗ[ℂ]
      (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)))) = 1)
    (honlyA_p : ∀ (w : (ouDomain ha_p).prod (ouDomain ha_p)) (z : ℂ),
      (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 →
      coupledOp ha_p hν1 hν2.le Pr_p.Vm Pr_p.Bm (Pr_p.Cm hν0) (Pr_p.Rm hν0) w = z •
        (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →
      ‖z‖ < 2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2) → z = (lamA_p : ℂ))
    (honly_p : ∀ (w : (ouDomain ha_p).prod (ouDomain ha_p)) (z : ℂ),
      (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 →
      coupledOp ha_p hν1 hν2.le Pr_p.Vm Pr_p.Bm (Pr_p.Cm hν0) (Pr_p.Rm hν0) w = z •
        (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →
      ‖z‖ < 1 / 32 * (mZero K K' β ν).2.2.2.1 → z = (lamS_p : ℂ) ∨ z = (lamA_p : ℂ))
    -- Amplitude positivity at `β`
    {ha_a : 0 < (mZero K K' β ν).2.2.2.1} {Pr_a : CoupledProfile} {lamA_a : ℝ}
    (hPE_a : Pr_a.E = profE K K' β ν (mZero K K' β ν))
    (hPμ_a : Pr_a.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1)
    (hPF_a : ∀ x, Pr_a.F x = profE K K' β ν (mZero K K' β ν) x *
      asmF K K' β ν (mZero K K' β ν) (max x 0))
    (honly_a : ∀ (w : (ouDomain ha_a).prod (ouDomain ha_a)) (z : ℂ),
      (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 →
      coupledOp ha_a hν1 hν2.le Pr_a.Vm Pr_a.Bm (Pr_a.Cm hν0) (Pr_a.Rm hν0) w = z •
        (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →
      ‖z‖ < 2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2) → z = (lamA_a : ℂ))
    (hlamA_a_pos : 0 < lamA_a) :
    let φ_β : dom0Submodule ha₀ := (dom0EvalU0 ha₀ (Pi_amp_β v₀))⁻¹ • Pi_amp_β v₀
    (actualLamS K K' ν β : ℂ) = μ_s ∧
    (actualLamA K K' ν N₀ β : ℂ) = μ_a ∧
    L_dom φ_β = (actualLamA K K' ν N₀ β : ℂ) • dom0Incl ha₀ φ_β ∧
    dom0EvalU0 ha₀ φ_β = 1 ∧
    ∀ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile) (lamA : ℝ)
      (φA : (ouDomain ha).prod (ouDomain ha))
      (ψA : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ) (wu wv : ouDomain ha),
      AmpRowData K K' ν N₀ β hν1 hν2 ha Pr lamA φA ψA wu wv →
      |lamA| < 2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2) →
      (∀ x ≥ 0, ouRep ha₀ (dom0Incl ha₀ φ_β).1 x =
        ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x) ∧
      (∀ x ≥ 0, ouRep ha₀ (dom0Incl ha₀ φ_β).2 x =
        ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 x) := by
  intro φ_β
  obtain ⟨hμs_re_neg, hexhaust⟩ := ampparamv4_exhaust_two ha₀ hν2 HR₀ hU₀ hR₀d hcpt₀ hz₀
    hK_eq hsub0 hfr0β hgeom2 hgeom3 hμs_dist hμa_dist hus_ne hus_eig hua_ne hua_eig
  have hE0_v : ∀ x (hx : 0 < x), Pr₀.E x = ProfileC1.refEBcf K K' ν β₀ ⟨x, hx.le⟩ := fun x hx => by
    rw [(hER_β₀ ⟨x, hx.le⟩).1, hPE₀]; unfold profE ProfileC1.refE ProfileC1.refW
    rw [max_eq_left hx.le]
  have hF0_v : ∀ x (hx : 0 < x), ν⁻¹ * Pr₀.F x = ProfileC1.refRBcf K K' ν β₀ ⟨x, hx.le⟩ := fun x hx => by
    rw [(hER_β₀ ⟨x, hx.le⟩).2, hPF₀ x]; unfold profE ProfileC1.refR ProfileC1.refW ProfileC1.refF
    dsimp only; rw [max_eq_left hx.le, one_div]; ring
  have hE_v : ∀ x (hx : 0 < x), Pr_h.E x = ProfileC1.refEBcf K K' ν β ⟨x, hx.le⟩ := fun x hx => by
    rw [(hER_β ⟨x, hx.le⟩).1, hPE_h]; unfold profE ProfileC1.refE ProfileC1.refW
    rw [max_eq_left hx.le]
  have hF_v : ∀ x (hx : 0 < x), ν⁻¹ * Pr_h.F x = ProfileC1.refRBcf K K' ν β ⟨x, hx.le⟩ := fun x hx => by
    rw [(hER_β ⟨x, hx.le⟩).2, hPF_h x]; unfold profE ProfileC1.refR ProfileC1.refW ProfileC1.refF
    dsimp only; rw [max_eq_left hx.le, one_div]; ring
  have hφS_ne : (φS_h : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hφS_h_norm; exact zero_ne_one hφS_h_norm
  have hφA_ne : (φA_h : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 := by
    intro h0; have := hφA_h0; rw [h0, Prod.fst_zero, CentralSp.ouRep_zero ha_h le_rfl] at this
    exact zero_ne_one this
  obtain ⟨WS, hWS_ne, hWS_eig', _, _⟩ :=
    ampparamv4_embed_mode ha₀ ha_h hν1 hν2 hν0 hE0_v hF0_v hPμ₀ hE_v hF_v hPμ_h rfl
      hEc_h hFc_h hCh0 hPs_h0 hxh1_h φS_h hφS_ne hφS_h_star hφS_h_eig hS_hot
  obtain ⟨WA, hWA_ne, hWA_eig', hWA_rep1, hWA_rep2⟩ :=
    ampparamv4_embed_mode ha₀ ha_h hν1 hν2 hν0 hE0_v hF0_v hPμ₀ hE_v hF_v hPμ_h rfl
      hEc_h hFc_h hCh0 hPs_h0 hxh1_h φA_h hφA_ne hφA_h_star hφA_h_eig hA_hot
  have hWS_eig : T_β WS = (lamS_h : ℂ) • (WS : Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) := by rw [hT_eq]; exact hWS_eig'
  have hWA_eig : T_β WA = (lamA_h : ℂ) • (WA : Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) := by rw [hT_eq]; exact hWA_eig'
  have hlamS_eq_p : lamS_h = lamS_p := by
    have h1 := CentralSp.coupledOp_eq_of_eq_EFmu ha_h hν1 hν2.le (hPE_p.trans hPE_h.symm)
      (fun x => (hPF_p x).trans (hPF_h x).symm) (hPμ_p.trans hPμ_h.symm) φS_h
    have hlt_p : ‖(lamS_h : ℂ)‖ < 1 / 32 * (mZero K K' β ν).2.2.2.1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; linarith only [hlamS_h_le1, ha800_h]
    have hor := honly_p φS_h (lamS_h : ℂ) hφS_ne (h1.trans hφS_h_eig) hlt_p
    have hlamA_eq : lamA_p = lamA_a := by
      obtain ⟨w_p, hw_p_ne, hw_p_eig⟩ := hlamA_p_ex
      have h2 := CentralSp.coupledOp_eq_of_eq_EFmu ha_a hν1 hν2.le (hPE_a.trans hPE_p.symm)
        (fun x => (hPF_a x).trans (hPF_p x).symm) (hPμ_a.trans hPμ_p.symm) w_p
      exact Complex.ofReal_injective
        (honly_a w_p (lamA_p : ℂ) hw_p_ne (h2.trans hw_p_eig)
          (by rw [Complex.norm_real, Real.norm_eq_abs]; exact habsA_p))
    rcases hor with h | h
    · exact Complex.ofReal_injective h
    · exfalso; have := Complex.ofReal_injective h; linarith only [this, hlamS_h_neg, hlamA_eq, hlamA_a_pos]
  have hlamA_eq_p : lamA_h = lamA_p := by
    have h1 := CentralSp.coupledOp_eq_of_eq_EFmu ha_h hν1 hν2.le (hPE_p.trans hPE_h.symm)
      (fun x => (hPF_p x).trans (hPF_h x).symm) (hPμ_p.trans hPμ_h.symm) φA_h
    exact Complex.ofReal_injective
      (honlyA_p φA_h (lamA_h : ℂ) hφA_ne (h1.trans hφA_h_eig)
        (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hlamA_h_lt))
  have hlamA_pos : 0 < lamA_h := by
    have h1 := CentralSp.coupledOp_eq_of_eq_EFmu ha_a hν1 hν2.le (hPE_a.trans hPE_h.symm)
      (fun x => (hPF_a x).trans (hPF_h x).symm) (hPμ_a.trans hPμ_h.symm) φA_h
    have heq := Complex.ofReal_injective
      (honly_a φA_h (lamA_h : ℂ) hφA_ne (h1.trans hφA_h_eig)
        (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hlamA_h_lt))
    linarith only [heq, hlamA_a_pos]
  have hactS : actualLamS K K' ν β = lamS_h := by
    rw [actualLamS_eq hν1 hν2.le hPE_p hPμ_p hPF_p hlamS_p_ex hdistS_p honlyS_p, hlamS_eq_p]
  have hactA : actualLamA K K' ν N₀ β = lamA_h := by
    rw [actualLamA_eq hν1 hν2.le hPE_p hPμ_p hPF_p hlamA_p_ex habsA_p honlyA_p, hlamA_eq_p]
  have hS_in0 : dist (lamS_h : ℂ) 0 < 1 / 32 * (mZero K K' β₀ ν).2.2.2.1 := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith only [hlamS_h_le1, ha₀_800]
  have hA_in0 : dist (lamA_h : ℂ) 0 < 1 / 32 * (mZero K K' β₀ ν).2.2.2.1 := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith only [hlamA_h_le1, ha₀_800]
  have hlamA_eq_μa : (lamA_h : ℂ) = μ_a := by
    rcases hexhaust WA (lamA_h : ℂ) hWA_ne hWA_eig hA_in0 with h | h
    · exfalso; have hre := congrArg Complex.re h; simp only [Complex.ofReal_re] at hre
      linarith only [hre, hlamA_pos, hμs_re_neg]
    · exact h
  have hlamS_eq_μs : (lamS_h : ℂ) = μ_s := by
    rcases hexhaust WS (lamS_h : ℂ) hWS_ne hWS_eig hS_in0 with h | h
    · exact h
    · exfalso; have h2 := Complex.ofReal_injective (h.trans hlamA_eq_μa.symm)
      linarith only [h2, hlamS_h_neg, hlamA_pos]
  obtain ⟨hφ_amp_eig', hφ_amp_ev1, hφ_amp_eq_WA⟩ :=
    ampparamv4_ident_phi_amp ha₀ hLdom HR₀ hU₀ hR₀d hcpt₀ hz₀ hr_a hK_eq hsuba hfraβ
      hμa_dist hμa_only hPa_incl v₀ hevβ hWA_ne (by rw [← hlamA_eq_μa]; exact hWA_eig)
      (by rw [hWA_rep1 0 le_rfl, hφA_h0])
  have hφ_amp_eig : L_dom φ_β = (actualLamA K K' ν N₀ β : ℂ) • dom0Incl ha₀ φ_β := by
    rw [hactA, hlamA_eq_μa]; exact hφ_amp_eig'
  refine ⟨by rw [hactS, hlamS_eq_μs], by rw [hactA, hlamA_eq_μa], hφ_amp_eig, hφ_amp_ev1, ?_⟩
  intro ha_x Pr_x lamA_x φA_x ψA_x wu_x wv_x hD_x hlamA_x_lt
  have hop_eq : coupledOp ha_p hν1 hν2.le Pr_p.Vm Pr_p.Bm (Pr_p.Cm hν0) (Pr_p.Rm hν0) φA_x =
      (lamA_x : ℂ) • (φA_x : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) :=
    (CentralSp.coupledOp_eq_of_eq_EFmu ha_p hν1 hν2.le (hPE_p.trans hD_x.hPE.symm)
      (fun x => (hPF_p x).trans (hD_x.hPF x).symm) (hPμ_p.trans hD_x.hPμ.symm) φA_x).trans hD_x.hφe
  have hop_h : coupledOp ha_p hν1 hν2.le Pr_p.Vm Pr_p.Bm (Pr_p.Cm hν0) (Pr_p.Rm hν0) φA_h =
      (lamA_h : ℂ) • (φA_h : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) :=
    (CentralSp.coupledOp_eq_of_eq_EFmu ha_p hν1 hν2.le (hPE_p.trans hPE_h.symm)
      (fun x => (hPF_p x).trans (hPF_h x).symm) (hPμ_p.trans hPμ_h.symm) φA_h).trans hφA_h_eig
  have hφA_x_eq : (φA_x : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = φA_h :=
    ampparamv4_ampCol_unique ha_p hν1 hν2 HR_p (lt_of_le_of_lt (abs_nonneg _) hlamA_h_lt) hSa_p hka_p
      hop_eq hop_h hD_x.hφ0 hφA_h0 hlamA_x_lt hlamA_h_lt
  rw [hφ_amp_eq_WA, hφA_x_eq]
  exact ⟨hWA_rep1, hWA_rep2⟩

private lemma continuousAt_clm_comp {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (T : (X →L[ℂ] Y) →L[ℂ] Z) {f : ℝ → (X →L[ℂ] Y)} {x : ℝ} (hf : ContinuousAt f x) :
    ContinuousAt (fun t => T (f t)) x :=
  T.continuous.continuousAt.comp hf

set_option maxHeartbeats 4000000 in
/-- **Lemma `ampparamv4:domain` for the constructed family (`paper.txt` lines 15002–15028)**:
For every fixed `ν ∈ [1/2, 1)` and `N₀ ≥ pocketN0`, there exists `β_min` such that at every
base parameter `β₀ ≥ β_min`, setting `a₀ = a(β₀)` and `𝒟₀ = dom0Submodule ha₀`:
1. The physical operator map `β ↦ L_dom β := physOpDom ... β ∈ ℒ(𝒟₀, 𝓗₀)` is `ContDiffOn ℝ 1`
   on a neighborhood `ball β₀ δ` (`δ > 0`), with exact derivative `physOpDomDeriv` satisfying
   `ampparamv4:Ldot`: `β₀ • L_dom' β₀ U = ȧ (-dom0Dil U) + μ̇ (U.1, 0) + C_r (ℬ_{β₀} U)` on
   every `U ∈ 𝒟₀` with `ℬ_{β₀} U ∈ L²`.
2. For all `β ∈ ball β₀ δ`, `L_dom β` has a closed realization on `𝒟₀` with bounded resolvent
   `R_dom β z ∈ ℒ(𝓗₀, 𝒟₀)` on the three base contours `C₀ = sphere 0 ((1/32) a₀)`,
   `C_s = sphere (pocketZ0 a₀ ν) ((1/4) ‖pocketZ0 a₀ ν‖)`, and
   `C_a = sphere 0 (2 a₀ N₀ / kumG (a₀ / 2))`; for each `z` on these contours, `β ↦ R_dom β z`
   is `ContDiffOn ℝ 1` into `ℒ(𝓗₀, 𝒟₀)` with `Ṙ(z) = R(z) 𝓛̇ R(z)`.
3. The individual Riesz projections `Π_s_dom, Π_amp_dom : ℝ → (𝓗₀ →L[ℂ] 𝒟₀)` are
   `ContDiffOn ℝ 1` on `ball β₀ δ` with constant rank `1`, and `Π_0` has constant rank `2`.
4. **Actual mode identification**: on `ball β₀ δ`, both actual central eigenvalue functions
   `actualLamS K K' ν` and `actualLamA K K' ν N₀` are `ContDiffOn ℝ 1` (matching the unique
   fixed-domain eigenvalues inside `C_s` and `C_a`), and there is a `ContDiffOn ℝ 1` map
   `φ_amp_dom : ℝ → 𝒟₀` on `ball β₀ δ` satisfying:
   - `L_dom β (φ_amp_dom β) = (actualLamA K K' ν N₀ β : ℂ) • dom0Incl ha₀ (φ_amp_dom β)`,
   - `dom0EvalU0 ha₀ (φ_amp_dom β) = 1` (physical core normalization `φ_{amp,u}(0) = 1`),
   - for every `β ∈ ball β₀ δ`, `(ouRep ha₀ (dom0Incl (φ_amp_dom β)).1, ouRep ha₀ (dom0Incl (φ_amp_dom β)).2)`
     equals the actual amplitude column `(ouRep ha_β φA_β.1, ouRep ha_β φA_β.2)` on `[0, ∞)`! -/
theorem ampparamv4_domain_family (hF : ColdFamily K K') {ν N₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) :
    ∃ β_min : ℝ, ∀ β₀ ≥ β_min,
      ∃ (ha₀ : 0 < (mZero K K' β₀ ν).2.2.2.1) (Pr₀ : CoupledProfile) (δ : ℝ)
        (R_dom : ℝ → ℂ → ((Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) →L[ℂ] dom0Submodule ha₀))
        (Pi_s_dom Pi_amp_dom : ℝ → ((Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) →L[ℂ] dom0Submodule ha₀))
        (φ_amp_dom : ℝ → dom0Submodule ha₀),
        0 < δ ∧
        Pr₀.E = profE K K' β₀ ν (mZero K K' β₀ ν) ∧
        Pr₀.μ = mMu K ν (mZero K K' β₀ ν).2.2.2.1 (mZero K K' β₀ ν).2.2.1 ∧
        (∀ x, Pr₀.F x = profE K K' β₀ ν (mZero K K' β₀ ν) x *
          asmF K K' β₀ ν (mZero K K' β₀ ν) (max x 0)) ∧
        -- (1) `C¹` operator family `𝒟₀ → 𝓗₀` and derivative formula
        ContDiffOn ℝ 1 (physOpDom K K' β₀ ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm
          (Pr₀.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) (Pr₀.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))) (ball β₀ δ) ∧
        (∀ β ∈ ball β₀ δ, HasDerivAt (physOpDom K K' β₀ ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm
          (Pr₀.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) (Pr₀.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)))
          (physOpDomDeriv K K' ν ha₀ β) β) ∧
        -- (2) Closedness / resolvent `C¹` into `ℒ(𝓗₀, 𝒟₀)` with `Ṙ(z) = R(z) 𝓛̇ R(z)` on contours
        (∀ z ∈ sphere (0 : ℂ) (1 / 32 * (mZero K K' β₀ ν).2.2.2.1) ∪
            sphere (pocketZ0 (mZero K K' β₀ ν).2.2.2.1 ν)
              (1 / 4 * ‖pocketZ0 (mZero K K' β₀ ν).2.2.2.1 ν‖) ∪
            sphere (0 : ℂ) (2 * (mZero K K' β₀ ν).2.2.2.1 * N₀ /
              kumG ((mZero K K' β₀ ν).2.2.2.1 / 2)),
          ContDiffOn ℝ 1 (fun β => R_dom β z) (ball β₀ δ) ∧
          (∀ β ∈ ball β₀ δ,
            (∀ g, z • dom0Incl ha₀ (R_dom β z g) -
              physOpDom K K' β₀ ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm
                (Pr₀.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) (Pr₀.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) β (R_dom β z g) = g) ∧
            (∀ w : dom0Submodule ha₀, R_dom β z (z • dom0Incl ha₀ w -
              physOpDom K K' β₀ ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm
                (Pr₀.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) (Pr₀.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) β w) = w) ∧
            HasDerivAt (fun t => (dom0Incl ha₀).comp (R_dom t z))
              (((dom0Incl ha₀).comp (R_dom β z)).comp
                ((physOpDomDeriv K K' ν ha₀ β).comp (R_dom β z))) β)) ∧
        -- (3) `C¹` individual Riesz projections `𝓗₀ → 𝒟₀` with constant rank 1, eigen-range, fixing, and base Riesz match
        ContDiffOn ℝ 1 Pi_s_dom (ball β₀ δ) ∧
        ContDiffOn ℝ 1 Pi_amp_dom (ball β₀ δ) ∧
        (∀ β ∈ ball β₀ δ,
          Module.finrank ℂ (LinearMap.range (((dom0Incl ha₀).comp (Pi_s_dom β)) :
            (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) →ₗ[ℂ]
            (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)))) = 1 ∧
          Module.finrank ℂ (LinearMap.range (((dom0Incl ha₀).comp (Pi_amp_dom β)) :
            (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) →ₗ[ℂ]
            (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)))) = 1 ∧
          (∀ g, physOpDom K K' β₀ ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm
              (Pr₀.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
              (Pr₀.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) β (Pi_s_dom β g) =
            (actualLamS K K' ν β : ℂ) • dom0Incl ha₀ (Pi_s_dom β g)) ∧
          (∀ w : dom0Submodule ha₀, physOpDom K K' β₀ ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm
              (Pr₀.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
              (Pr₀.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) β w =
            (actualLamS K K' ν β : ℂ) • dom0Incl ha₀ w → Pi_s_dom β (dom0Incl ha₀ w) = w) ∧
          (∀ g, physOpDom K K' β₀ ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm
              (Pr₀.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
              (Pr₀.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) β (Pi_amp_dom β g) =
            (actualLamA K K' ν N₀ β : ℂ) • dom0Incl ha₀ (Pi_amp_dom β g)) ∧
          (∀ w : dom0Submodule ha₀, physOpDom K K' β₀ ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm
              (Pr₀.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
              (Pr₀.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) β w =
            (actualLamA K K' ν N₀ β : ℂ) • dom0Incl ha₀ w → Pi_amp_dom β (dom0Incl ha₀ w) = w)) ∧
        (∀ R' : ℂ → (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) →L[ℂ]
            (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)),
          IsResolventOn (coupledLin ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm
              (Pr₀.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
              (Pr₀.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)))
            (nonEig (coupledLin ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm
              (Pr₀.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
              (Pr₀.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)))) R' →
          (dom0Incl ha₀).comp (Pi_s_dom β₀) =
            rieszP R' (pocketZ0 (mZero K K' β₀ ν).2.2.2.1 ν)
              (1 / 4 * ‖pocketZ0 (mZero K K' β₀ ν).2.2.2.1 ν‖) ∧
          (dom0Incl ha₀).comp (Pi_amp_dom β₀) =
            rieszP R' 0 (2 * (mZero K K' β₀ ν).2.2.2.1 * N₀ /
              kumG ((mZero K K' β₀ ν).2.2.2.1 / 2))) ∧
        -- (4) `C¹` actual central eigenvalues and core-normalized actual amplitude column into `𝒟₀`
        ContDiffOn ℝ 1 (actualLamS K K' ν) (ball β₀ δ) ∧
        ContDiffOn ℝ 1 (actualLamA K K' ν N₀) (ball β₀ δ) ∧
        ContDiffOn ℝ 1 φ_amp_dom (ball β₀ δ) ∧
        (∀ β ∈ ball β₀ δ,
          physOpDom K K' β₀ ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm
            (Pr₀.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) (Pr₀.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) β (φ_amp_dom β) =
            (actualLamA K K' ν N₀ β : ℂ) • dom0Incl ha₀ (φ_amp_dom β) ∧
          dom0EvalU0 ha₀ (φ_amp_dom β) = 1 ∧
          ∀ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile) (lamA : ℝ)
            (φA : (ouDomain ha).prod (ouDomain ha))
            (ψA : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ) (wu wv : ouDomain ha),
            AmpRowData K K' ν N₀ β hν1 hν2 ha Pr lamA φA ψA wu wv →
            |lamA| < 2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2) →
            (∀ x ≥ 0, ouRep ha₀ (dom0Incl ha₀ (φ_amp_dom β)).1 x =
              ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x) ∧
            (∀ x ≥ 0, ouRep ha₀ (dom0Incl ha₀ (φ_amp_dom β)).2 x =
              ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 x)) := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ0 : (0 : ℝ) < 1 / 32 := by norm_num
  have hμ₀ : 0 < (1 - ν) / 400 := by positivity
  obtain ⟨β_asm, hasm_all⟩ := ProfileC1.assemblev3_theorem hF
  obtain ⟨hA_cd, hMu_cd, _, hE_cd, hR_cd, _, _, hasm⟩ := hasm_all ν hνI
  obtain ⟨β_pk, hpk⟩ := pocketv4_two_family hF hν1 hν2 hN₀ hρ0 le_rfl (ε := 1 / 2) (by norm_num)
  obtain ⟨β_cen, Kc, _, hcen⟩ := central_count_family_data hF hν1 hν2 hμ₀ le_rfl hρ0 le_rfl
  obtain ⟨K_h, C_h, _, _, _, _, _, _, _, hCh0, _, _, _, _, _, β_hot, hhot⟩ :=
    CentralSp.centralspacev4_hot_family hF hν1 hν2 hN₀ (r := 1 / 4) (by norm_num) le_rfl
      (K_strip := 0) le_rfl (Hexp := 1) one_pos (q := 0) le_rfl
  obtain ⟨_, _, _, _, _, _, _, _, hamp⟩ := ampadjv4_theorem_family hF hν1 hν2 hN₀
  obtain ⟨β_amp, hamp1⟩ := hamp (1 / 2) (by norm_num)
  obtain ⟨β_core, hcore⟩ := core_facts hF
  obtain ⟨A_geom, _, hA_geom⟩ := pocket_cluster_geometry hν1 hν2 (N₀ := N₀)
    (by linarith only [hN₀, four_le_pocketN0]) hρ0
  set β_lo : ℝ := max (max (max (β_asm + 1) β_pk) (max β_cen β_hot))
    (max (max β_amp β_core) (Real.exp (max (max (Kc + 1) A_geom) 800)))
  -- Base threshold `β_min := β_lo + 1` so every `β₀ ≥ β_min` has an open ball inside `Ioi β_lo`!
  refine ⟨β_lo + 1, fun β₀ hβ₀ => ?_⟩
  have hβ₀_gt : β_lo < β₀ := by linarith only [hβ₀]
  have hβ₀_asm : β_asm < β₀ := by
    have h1 : β_asm + 1 ≤ β_lo :=
      (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
    linarith only [h1, hβ₀_gt]
  have hβ_sub : ∀ β ∈ ball β₀ 1, β_lo < β := fun β hβ => by
    rw [Metric.mem_ball, Real.dist_eq] at hβ
    have h1 := (abs_lt.mp hβ).1; linarith only [h1, hβ₀]
  have hβ_ge : ∀ β, β_lo < β →
      β_asm < β ∧ β_pk ≤ β ∧ β_cen ≤ β ∧ β_hot ≤ β ∧ β_amp ≤ β ∧ β_core ≤ β ∧
      Real.exp (max (Kc + 1) A_geom) ≤ β := fun β hβ => by
    have hle : β_lo ≤ β := hβ.le
    simp only [β_lo, max_le_iff] at hle
    exact ⟨by linarith only [hle.1.1.1], hle.1.1.2, hle.1.2.1, hle.1.2.2, hle.2.1.1, hle.2.1.2,
      (Real.exp_le_exp.mpr (le_max_left _ _)).trans hle.2.2⟩
  obtain ⟨_, hβ₀_pk, hβ₀_cen, _, hβ₀_amp, hβ₀_core, hβ₀_exp⟩ := hβ_ge β₀ hβ₀_gt
  -- Base data at `β₀`
  obtain ⟨ha₀, Pr₀, R_pk, Ps₀, lamS₀, lamA₀, hPE₀, hPμ₀, hPF₀, _, _, HR_pk,
    hlamS₀_ex, hlamS₀_neg, _, hSs₀, hks₀, hdistS₀, honlyS₀,
    hlamA₀_ex, habsA₀, _, hSa₀, hka₀, honlyA₀,
    _, hS₀_in, hA₀_in, _⟩ := hpk β₀ hβ₀_pk
  obtain ⟨ha₀', Pr_c, _, _, R_c, _, _, _, hPE_c, hPμ_c, hPF_c, D_c⟩ := hcen β₀ hβ₀_cen
  obtain ⟨-, hla₀, -, -, -, -, -, -, -⟩ := hcore β₀ hβ₀_core ν hνI
  have hβ₀_pos : 0 < β₀ := lt_of_lt_of_le (Real.exp_pos _) hβ₀_exp
  have ha₀_big : max (Kc + 1) A_geom ≤ (mZero K K' β₀ ν).2.2.2.1 :=
    ((Real.le_log_iff_exp_le hβ₀_pos).mpr hβ₀_exp).trans hla₀
  have ha₀_Kc : Kc < (mZero K K' β₀ ν).2.2.2.1 := by
    have h1 := le_max_left (Kc + 1) A_geom; linarith only [h1, ha₀_big]
  have ha₀_geom : A_geom ≤ (mZero K K' β₀ ν).2.2.2.1 := (le_max_right (Kc + 1) A_geom).trans ha₀_big
  -- Canonical base resolvent `R₀` on `U₀ = nonEig L₀`
  let a₀ := (mZero K K' β₀ ν).2.2.2.1
  let H₀ := Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)
  let L₀ := coupledLin ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0)
  obtain ⟨R₀, HR₀, hR₀d, hU₀, hcpt₀⟩ :=
    coupled_resolvent ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0)
  -- Identify `R_pk` and `R_c` with `R₀` on all three circles
  let c_0 : ℂ := 0
  let r_0 : ℝ := 1 / 32 * a₀
  let c_s : ℂ := pocketZ0 a₀ ν
  let r_s : ℝ := 1 / 4 * ‖pocketZ0 a₀ ν‖
  let c_a : ℂ := 0
  let r_a : ℝ := 2 * a₀ * N₀ / kumG (a₀ / 2)
  have hr_0 : 0 < r_0 := mul_pos (by norm_num) ha₀
  have hzs_ne : pocketZ0 a₀ ν ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    unfold pocketZ0 at hre
    simp only [Complex.ofReal_re, Complex.zero_re] at hre
    have hkg : 0 < kumG (a₀ / 2) := kumG_pos (half_pos ha₀)
    have h1 : 0 < 2 * a₀ / kumG (a₀ / 2) := div_pos (mul_pos two_pos ha₀) hkg
    have h1ν : 0 < 1 - ν := by linarith only [hν2]
    have h2 : 0 < 1 + a₀ ^ 2 / (2 * (1 - ν)) := by
      have hpos : 0 < a₀ ^ 2 / (2 * (1 - ν)) := by positivity
      linarith only [hpos]
    nlinarith only [hre, h1, h2]
  have hr_s : 0 < r_s := mul_pos (by norm_num) (norm_pos_iff.mpr hzs_ne)
  have hr_a : 0 < r_a := by
    have hkg : 0 < kumG (a₀ / 2) := kumG_pos (half_pos ha₀)
    have hNpos : 0 < N₀ := by linarith only [hN₀, four_le_pocketN0]
    exact div_pos (mul_pos (mul_pos two_pos ha₀) hNpos) hkg
  have hS0 : sphere c_0 r_0 ⊆ nonEig L₀ := by
    have hL_eq : L₀ = coupledLin ha₀' hν1 hν2.le Pr_c.Vm Pr_c.Bm (Pr_c.Cm hν0) (Pr_c.Rm hν0) := by
      ext1 w; exact CentralSp.coupledOp_eq_of_eq_EFmu ha₀ hν1 hν2.le (hPE₀.trans hPE_c.symm)
        (fun x => (hPF₀ x).trans (hPF_c x).symm) (hPμ₀.trans hPμ_c.symm) w
    rw [hL_eq]; exact D_c.hRS
  have hrank0 : Module.finrank ℂ (LinearMap.range (rieszP R₀ c_0 r_0 : H₀ →ₗ[ℂ] H₀)) = 2 := by
    have hL_eq : L₀ = coupledLin ha₀' hν1 hν2.le Pr_c.Vm Pr_c.Bm (Pr_c.Cm hν0) (Pr_c.Rm hν0) := by
      ext1 w; exact CentralSp.coupledOp_eq_of_eq_EFmu ha₀ hν1 hν2.le (hPE₀.trans hPE_c.symm)
        (fun x => (hPF₀ x).trans (hPF_c x).symm) (hPμ₀.trans hPμ_c.symm) w
    have hHR_c : IsResolventOn L₀ (nonEig L₀) R_c := by rw [hL_eq]; exact D_c.HR
    rw [rieszP_congr_res HR₀ hHR_c hr_0.le hS0]
    exact central_count_two D_c ha₀_Kc
  have hrank_s : Module.finrank ℂ (LinearMap.range (rieszP R₀ c_s r_s : H₀ →ₗ[ℂ] H₀)) = 1 := by
    rw [rieszP_congr_res HR₀ HR_pk hr_s.le hSs₀]; exact hks₀
  have hrank_a : Module.finrank ℂ (LinearMap.range (rieszP R₀ c_a r_a : H₀ →ₗ[ℂ] H₀)) = 1 := by
    rw [rieszP_congr_res HR₀ HR_pk hr_a.le hSa₀]; exact hka₀
  -- Pick base resolvent point `z₀ = r_0 ∈ sphere 0 r_0 ⊆ nonEig L₀`
  let z₀ : ℂ := (r_0 : ℂ)
  have hz₀ : z₀ ∈ nonEig L₀ := hS0 (by
    rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_0])
  -- Lift `R₀ z₀` into `𝒟₀`
  let R₀_dom : H₀ →L[ℂ] dom0Submodule ha₀ := dom0Lift ha₀ (R₀ z₀) (HR₀.mem z₀ hz₀)
  -- Define `Tβ` and relative perturbation `K : ℝ → H₀ →L[ℂ] H₀`
  let Tβ : ℝ → ((ouDomain ha₀).prod (ouDomain ha₀) →ₗ[ℂ] H₀) :=
    driftFamily ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0)
      (ProfileC1.refA K K' ν) (physMultPert K K' ν β₀ ha₀)
  obtain ⟨L_dil, hL_dil⟩ := dilProd_comp_bounded ha₀ (R₀ z₀) (HR₀.mem z₀ hz₀)
  let K_op : ℝ → H₀ →L[ℂ] H₀ := fun β =>
    (-(ProfileC1.refA K K' ν β - a₀)) • L_dil + (physMultPert K K' ν β₀ ha₀ β) * R₀ z₀
  let Kd_op : ℝ → H₀ →L[ℂ] H₀ := fun β =>
    (-(deriv (ProfileC1.refA K K' ν) β)) • L_dil + (physMultPertDeriv K K' ν ha₀ β) * R₀ z₀
  have hK_eq : ∀ β g, K_op β g = Tβ β ⟨R₀ z₀ g, HR₀.mem z₀ hz₀ g⟩ -
      L₀ ⟨R₀ z₀ g, HR₀.mem z₀ hz₀ g⟩ := fun β g => by
    simp only [K_op, Tβ, driftFamily, add_apply, smul_apply,
      hL_dil, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      ContinuousLinearMap.coe_coe]
    have hsm : (-(ProfileC1.refA K K' ν β - a₀)) • dilProd ha₀ ⟨R₀ z₀ g, HR₀.mem z₀ hz₀ g⟩ =
        -(((ProfileC1.refA K K' ν β - a₀ : ℝ) : ℂ) • dilProd ha₀ ⟨R₀ z₀ g, HR₀.mem z₀ hz₀ g⟩) := by
      rw [neg_smul]; congr 1
    rw [hsm]; change _ + physMultPert K K' ν β₀ ha₀ β (R₀ z₀ g) = _; abel
  have hK0 : K_op β₀ = 0 := by
    apply ContinuousLinearMap.ext; intro g
    simp only [K_op, ProfileC1.refA, a₀, sub_self, neg_zero, zero_smul, physMultPert_self,
      zero_mul, add_zero, zero_apply]
  have hKd_eq : ∀ β g, Kd_op β g = physOpDomDeriv K K' ν ha₀ β (R₀_dom g) := fun β g => by
    have hR0_eq : dom0Incl ha₀ (R₀_dom g) = R₀ z₀ g :=
      congrArg (fun T : H₀ →L[ℂ] H₀ => T g) (dom0Incl_comp_dom0Lift ha₀ (R₀ z₀) (HR₀.mem z₀ hz₀))
    have hto : dom0ToDom ha₀ (R₀_dom g) = ⟨R₀ z₀ g, HR₀.mem z₀ hz₀ g⟩ := Subtype.ext hR0_eq
    simp only [Kd_op, physOpDomDeriv, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, hL_dil, dom0Dil_apply, hto, hR0_eq]; rfl
  -- `K_op` is `C¹` on `Ioi β_asm` with derivative `Kd_op`
  obtain ⟨hM_cd, hM_d⟩ := physMultPert_C1 ha₀ (β₀ := β₀) hMu_cd hE_cd hR_cd
  have hK_c1 : ∀ᶠ β in 𝓝 β₀, HasDerivAt K_op (Kd_op β) β ∧ ContinuousAt Kd_op β := by
    filter_upwards [isOpen_Ioi.mem_nhds hβ₀_asm] with β hβ
    have hAO := hA_cd.mono Ioi_subset_Ici_self
    have hdA : HasDerivAt (ProfileC1.refA K K' ν) (deriv (ProfileC1.refA K K' ν) β) β :=
      ((hAO.contDiffAt (isOpen_Ioi.mem_nhds hβ)).differentiableAt one_ne_zero).hasDerivAt
    have hcA' : ContinuousAt (deriv (ProfileC1.refA K K' ν)) β :=
      continuousAt_deriv_of_contDiffOn_one isOpen_Ioi hAO hβ
    have hd1 : HasDerivAt (fun t => (-(ProfileC1.refA K K' ν t - a₀)) • L_dil)
        ((-(deriv (ProfileC1.refA K K' ν) β)) • L_dil) β :=
      ((hdA.sub_const a₀).neg).smul_const L_dil
    have hd2 : HasDerivAt (fun t => physMultPert K K' ν β₀ ha₀ t * R₀ z₀)
        (physMultPertDeriv K K' ν ha₀ β * R₀ z₀) β :=
      (hM_d β hβ).1.mul_const (R₀ z₀)
    have hc1 : ContinuousAt (fun t => (-(deriv (ProfileC1.refA K K' ν) t)) • L_dil) β :=
      hcA'.neg.smul continuousAt_const
    have hc2 : ContinuousAt (fun t => physMultPertDeriv K K' ν ha₀ t * R₀ z₀) β :=
      (hM_d β hβ).2.mul continuousAt_const
    exact ⟨hd1.add hd2, hc1.add hc2⟩
  have hKd_ev : ∀ᶠ β in 𝓝 β₀, HasDerivAt K_op (Kd_op β) β := hK_c1.mono fun _ h => h.1
  have hKdc_ev : ∀ᶠ β in 𝓝 β₀, ContinuousAt Kd_op β := hK_c1.mono fun _ h => h.2
  -- Define lifted resolvent `R_dom` and lifted Riesz projections `Pi_s_dom, Pi_amp_dom`
  let R_dom : ℝ → ℂ → (H₀ →L[ℂ] dom0Submodule ha₀) := fun β z =>
    R₀_dom.comp ((1 + (z₀ - z) • R₀ z) * Ring.inverse (1 - relComp R₀ (K_op β) z₀ z))
  let Pi_s_dom : ℝ → (H₀ →L[ℂ] dom0Submodule ha₀) := fun β =>
    R₀_dom.comp (leftPertInt (fun z => 1 + (z₀ - z) • R₀ z) R₀ (K_op β) z₀ c_s r_s)
  let Pi_amp_dom : ℝ → (H₀ →L[ℂ] dom0Submodule ha₀) := fun β =>
    R₀_dom.comp (leftPertInt (fun z => 1 + (z₀ - z) • R₀ z) R₀ (K_op β) z₀ c_a r_a)
  -- `C¹` of `leftPertInt` on `C_s` and `C_a`
  have hRc_s : ContinuousOn R₀ (sphere c_s r_s) := hR₀d.continuousOn.mono hSs₀
  have hRc_a : ContinuousOn R₀ (sphere c_a r_a) := hR₀d.continuousOn.mono hSa₀
  have hRc_0 : ContinuousOn R₀ (sphere c_0 r_0) := hR₀d.continuousOn.mono hS0
  have hGc_s : ContinuousOn (fun z => 1 + (z₀ - z) • R₀ z) (sphere c_s r_s) :=
    continuousOn_const.add ((continuousOn_const.sub continuousOn_id).smul hRc_s)
  have hGc_a : ContinuousOn (fun z => 1 + (z₀ - z) • R₀ z) (sphere c_a r_a) :=
    continuousOn_const.add ((continuousOn_const.sub continuousOn_id).smul hRc_a)
  have hPs_c1 := leftPertInt_C1 hr_s hGc_s hRc_s z₀ hK0 hKd_ev hKdc_ev
  have hPa_c1 := leftPertInt_C1 hr_a hGc_a hRc_a z₀ hK0 hKd_ev hKdc_ev
  -- Rank constancy on `C_0`, `C_s`, `C_a` and `C¹` eigenvalue branches `μ_s, μ_a`
  have hfr0 := rieszP_pert_eventually_finrank HR₀ hU₀ hR₀d hcpt₀ hr_0 hS0 hz₀ hK_eq
    hKd_ev.self_of_nhds.continuousAt hK0
  have hfrs := rieszP_pert_eventually_finrank HR₀ hU₀ hR₀d hcpt₀ hr_s hSs₀ hz₀ hK_eq
    hKd_ev.self_of_nhds.continuousAt hK0
  have hfra := rieszP_pert_eventually_finrank HR₀ hU₀ hR₀d hcpt₀ hr_a hSa₀ hz₀ hK_eq
    hKd_ev.self_of_nhds.continuousAt hK0
  obtain ⟨δ_s, hδ_s, μ_s, hμ_s_cd, hμ_s_spec⟩ :=
    rank_one_eigen_C1 HR₀ hU₀ hR₀d hcpt₀ hr_s hSs₀ hrank_s hz₀ hK_eq hK0 hKd_ev hKdc_ev
  obtain ⟨δ_a, hδ_a, μ_a, hμ_a_cd, hμ_a_spec⟩ :=
    rank_one_eigen_C1 HR₀ hU₀ hR₀d hcpt₀ hr_a hSa₀ hrank_a hz₀ hK_eq hK0 hKd_ev hKdc_ev
  -- Base core-normalized amplitude column `φA₀` at `β₀` (from `ampadjv4_theorem_family`)
  obtain ⟨ha₀_a, Pr_a0, lamA_a0, φA₀, _, _, _, _, _, _, hD₀, honly_a0, _⟩ := hamp1 β₀ hβ₀_amp
  have hφA₀_eig' : L₀ φA₀ = (lamA_a0 : ℂ) • (φA₀ : H₀) := by
    have h1 := CentralSp.coupledOp_eq_of_eq_EFmu ha₀ hν1 hν2.le (hPE₀.trans hD₀.hPE.symm)
      (fun x => (hPF₀ x).trans (hD₀.hPF x).symm) (hPμ₀.trans hD₀.hPμ.symm) φA₀
    exact h1.trans hD₀.hφe
  have hlamA_a0_eq : lamA_a0 = lamA₀ := by
    obtain ⟨w0, hw0_ne, hw0_eig⟩ := hlamA₀_ex
    have h1 := CentralSp.coupledOp_eq_of_eq_EFmu ha₀_a hν1 hν2.le (hD₀.hPE.trans hPE₀.symm)
      (fun x => (hD₀.hPF x).trans (hPF₀ x).symm) (hD₀.hPμ.trans hPμ₀.symm) w0
    exact (Complex.ofReal_injective (honly_a0 w0 (lamA₀ : ℂ) hw0_ne (h1.trans hw0_eig)
      (by rwa [Complex.norm_real, Real.norm_eq_abs]))).symm
  -- Base projection fixes `φA₀`: `dom0EvalU0 ha₀ (Pi_amp_dom β₀ φA₀) = 1`
  have hPa₀_eq : Pi_amp_dom β₀ (φA₀ : H₀) = dom0OfDom ha₀ φA₀ := by
    apply dom0Incl_injective ha₀
    rw [dom0Incl_dom0OfDom]
    have hcomp : (dom0Incl ha₀).comp (Pi_amp_dom β₀) = rieszP (pertRes R₀ (K_op β₀) z₀) c_a r_a := by
      rw [rieszP_pert_rebase HR₀ hr_a hz₀ hSa₀ hRc_a (fun z hz => by simp [relComp, hK0])]
      change (dom0Incl ha₀).comp (R₀_dom.comp _) = R₀ z₀ * _
      rw [← ContinuousLinearMap.comp_assoc, dom0Incl_comp_dom0Lift]; rfl
    have hbase : pertRes R₀ (K_op β₀) z₀ = R₀ := by funext z; simp [pertRes, relComp, hK0]
    have hev0 : dom0Incl ha₀ (Pi_amp_dom β₀ (φA₀ : H₀)) = rieszP R₀ c_a r_a (φA₀ : H₀) := by
      have := congrArg (fun T : H₀ →L[ℂ] H₀ => T (φA₀ : H₀)) hcomp
      simpa [hbase] using this
    rw [hev0]
    obtain ⟨-, -, -, -, -, hin, -⟩ := riesz_package HR₀ hU₀ hR₀d hcpt₀ hr_a hSa₀
    refine hin φA₀ (lamA_a0 : ℂ) hφA₀_eig' ?_
    rw [hlamA_a0_eq, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact habsA₀
  have heval_base : dom0EvalU0 ha₀ (Pi_amp_dom β₀ (φA₀ : H₀)) = 1 := by
    rw [hPa₀_eq, dom0EvalU0_apply, dom0Incl_dom0OfDom]; exact hD₀.hφ0
  -- Continuity of `β ↦ dom0EvalU0 ha₀ (Pi_amp_dom β φA₀)` at `β₀` gives eventual nonvanishing
  have hPa_dom_c1 : ∀ᶠ β in 𝓝 β₀,
      HasDerivAt Pi_amp_dom
        (R₀_dom.comp (leftPertDot (fun z => 1 + (z₀ - z) • R₀ z) R₀ (K_op β) (Kd_op β) z₀ c_a r_a)) β ∧
      ContinuousAt (fun t => R₀_dom.comp
        (leftPertDot (fun z => 1 + (z₀ - z) • R₀ z) R₀ (K_op t) (Kd_op t) z₀ c_a r_a)) β := by
    filter_upwards [hPa_c1] with β ⟨hd, hc⟩
    exact ⟨hasDerivAt_comp_left_clm R₀_dom hd, continuousAt_comp_left_clm R₀_dom hc⟩
  have hPs_dom_c1 : ∀ᶠ β in 𝓝 β₀,
      HasDerivAt Pi_s_dom
        (R₀_dom.comp (leftPertDot (fun z => 1 + (z₀ - z) • R₀ z) R₀ (K_op β) (Kd_op β) z₀ c_s r_s)) β ∧
      ContinuousAt (fun t => R₀_dom.comp
        (leftPertDot (fun z => 1 + (z₀ - z) • R₀ z) R₀ (K_op t) (Kd_op t) z₀ c_s r_s)) β := by
    filter_upwards [hPs_c1] with β ⟨hd, hc⟩
    exact ⟨hasDerivAt_comp_left_clm R₀_dom hd, continuousAt_comp_left_clm R₀_dom hc⟩
  have heval_ne : ∀ᶠ β in 𝓝 β₀, dom0EvalU0 ha₀ (Pi_amp_dom β (φA₀ : H₀)) ≠ 0 := by
    let evφ : (H₀ →L[ℂ] dom0Submodule ha₀) →L[ℂ] ℂ :=
      (dom0EvalU0 ha₀).comp (ContinuousLinearMap.apply ℂ (dom0Submodule ha₀) (φA₀ : H₀))
    have hc : ContinuousAt (fun β => evφ (Pi_amp_dom β)) β₀ :=
      continuousAt_clm_comp evφ hPa_dom_c1.self_of_nhds.1.continuousAt
    refine hc.eventually_ne ?_
    change dom0EvalU0 ha₀ (Pi_amp_dom β₀ (φA₀ : H₀)) ≠ 0
    rw [heval_base]; exact one_ne_zero
  -- Continuity of `refA` at `β₀` gives `refA β < 2 * a₀` (so `(1/32) a(β)` vs `r_0`, etc.)
  have ha_close : ∀ᶠ β in 𝓝 β₀, ProfileC1.refA K K' ν β < 2 * a₀ := by
    have hc : ContinuousAt (ProfileC1.refA K K' ν) β₀ :=
      ((hA_cd.mono Ioi_subset_Ici_self).contDiffAt (isOpen_Ioi.mem_nhds hβ₀_asm)).continuousAt
    exact hc.eventually (gt_mem_nhds (by change a₀ < 2 * a₀; linarith only [ha₀]))
  -- Shrink to a single open ball `ball β₀ δ` where EVERY property holds!
  have hall_ev := hK_c1.and (hPs_dom_c1.and (hPa_dom_c1.and
    (hfr0.and (hfrs.and (hfra.and (heval_ne.and ha_close))))))
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp hall_ev
  let δ : ℝ := min (min δ₁ 1) (min δ_s δ_a)
  have hδ : 0 < δ := lt_min (lt_min hδ₁ one_pos) (lt_min hδ_s hδ_a)
  have hball_sub₁ : ball β₀ δ ⊆ ball β₀ δ₁ := Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
  have hball_sub1 : ball β₀ δ ⊆ ball β₀ 1 := Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))
  have hball_sub_s : ball β₀ δ ⊆ ball β₀ δ_s := Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have hball_sub_a : ball β₀ δ ⊆ ball β₀ δ_a := Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
  -- Define core-normalized `C¹` amplitude column `φ_amp_dom`
  let φ_amp_dom : ℝ → dom0Submodule ha₀ := fun β =>
    (dom0EvalU0 ha₀ (Pi_amp_dom β (φA₀ : H₀)))⁻¹ • Pi_amp_dom β (φA₀ : H₀)
  -- `ContDiffOn ℝ 1` of `physOpDom`, `Pi_s_dom`, `Pi_amp_dom`, `φ_amp_dom`
  obtain ⟨hOp_cd, hOp_d⟩ := physOpDom_C1 ha₀ (β₀ := β₀) hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0)
    hA_cd hMu_cd hE_cd hR_cd
  have hsub_asm : ball β₀ δ ⊆ Ioi β_asm := fun β hβ => (hβ_ge β (hβ_sub β (hball_sub1 hβ))).1
  have hPs_dom_cd : ContDiffOn ℝ 1 Pi_s_dom (ball β₀ δ) :=
    contDiffOn_one_of_hasDerivAt isOpen_ball
      (fun β hβ => (hball₁ (hball_sub₁ hβ)).2.1.1)
      (fun β hβ => (hball₁ (hball_sub₁ hβ)).2.1.2.continuousWithinAt)
  have hPa_dom_cd : ContDiffOn ℝ 1 Pi_amp_dom (ball β₀ δ) :=
    contDiffOn_one_of_hasDerivAt isOpen_ball
      (fun β hβ => (hball₁ (hball_sub₁ hβ)).2.2.1.1)
      (fun β hβ => (hball₁ (hball_sub₁ hβ)).2.2.1.2.continuousWithinAt)
  have hφ_amp_cd : ContDiffOn ℝ 1 φ_amp_dom (ball β₀ δ) := by
    have hvec : ContDiffOn ℝ 1 (fun β => Pi_amp_dom β (φA₀ : H₀)) (ball β₀ δ) :=
      contDiffOn_apply_clm (φA₀ : H₀) hPa_dom_cd
    have hsc : ContDiffOn ℝ 1 (fun β => dom0EvalU0 ha₀ (Pi_amp_dom β (φA₀ : H₀))) (ball β₀ δ) :=
      contDiffOn_clm_map (dom0EvalU0 ha₀) hvec
    have hinv : ContDiffOn ℝ 1 (fun β => (dom0EvalU0 ha₀ (Pi_amp_dom β (φA₀ : H₀)))⁻¹) (ball β₀ δ) :=
      hsc.inv fun β hβ => (hball₁ (hball_sub₁ hβ)).2.2.2.2.2.2.1
    exact hinv.smul hvec
  -- Core identification of actual modes for EVERY `β ∈ ball β₀ δ` via `ampparamv4_ident_step`!
  have ha₀_800 : 800 ≤ a₀ := by
    have h1 : Real.exp (max (max (Kc + 1) A_geom) 800) ≤ β₀ :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hβ₀_gt.le)
    have h2 := (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) h1)).mpr h1
    exact (le_max_right (max (Kc + 1) A_geom) 800).trans (h2.trans (hcore β₀ hβ₀_core ν hνI).2.1)
  have hident_all : ∀ β ∈ ball β₀ δ,
      (actualLamS K K' ν β : ℂ) = μ_s β ∧
      (actualLamA K K' ν N₀ β : ℂ) = μ_a β ∧
      physOpDom K K' β₀ ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0) β (φ_amp_dom β) =
        (actualLamA K K' ν N₀ β : ℂ) • dom0Incl ha₀ (φ_amp_dom β) ∧
      dom0EvalU0 ha₀ (φ_amp_dom β) = 1 ∧
      ∀ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile) (lamA : ℝ)
        (φA : (ouDomain ha).prod (ouDomain ha))
        (ψA : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ) (wu wv : ouDomain ha),
        AmpRowData K K' ν N₀ β hν1 hν2 ha Pr lamA φA ψA wu wv →
        |lamA| < 2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2) →
        (∀ x ≥ 0, ouRep ha₀ (dom0Incl ha₀ (φ_amp_dom β)).1 x =
          ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x) ∧
        (∀ x ≥ 0, ouRep ha₀ (dom0Incl ha₀ (φ_amp_dom β)).2 x =
          ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 x) := by
    intro β hβ
    obtain ⟨hβ_asm', hβ_pk', _, hβ_hot', hβ_amp', _, _⟩ := hβ_ge β (hβ_sub β (hball_sub1 hβ))
    obtain ⟨-, -, -, ⟨_, hsub0, hfr0β⟩, ⟨_, _, _⟩, ⟨_, hsuba, hfraβ⟩, hevβ, _⟩ :=
      hball₁ (hball_sub₁ hβ)
    rw [hrank0] at hfr0β
    rw [hrank_a] at hfraβ
    obtain ⟨-, -, hμs_dist, ⟨us, hus_ne, hus_eig⟩, _⟩ := hμ_s_spec β (hball_sub_s hβ)
    obtain ⟨-, -, hμa_dist, ⟨ua, hua_ne, hua_eig⟩, hμa_only⟩ := hμ_a_spec β (hball_sub_a hβ)
    obtain ⟨hgeom3, _, hgeom2⟩ := hA_geom a₀ ha₀_geom
    obtain ⟨ha_h, Pr_h, _, Ps_h, lamS_h, lamA_h, φS_h, φA_h, _, hPE_h, hPμ_h, hPF_h,
      hEc_h, hFc_h, ha800_h, hPs_h0, _, _, hlamS_h_neg, hlamS_h_le1, _, hφS_h_eig, hφS_h_norm, hφS_h_star, _,
      _, hlamA_h_lt, _, hlamA_h_le1, hφA_h_eig, hφA_h0, _, _, hφA_h_star, _, _, _, _, _, _, _, _, _,
      hxh1_h, _, hS_hot, hA_hot, _, _, _, _, _, _, _, _⟩ := hhot β hβ_hot'
    obtain ⟨ha_p, Pr_p, R_p, _, lamS_p, lamA_p, hPE_p, hPμ_p, hPF_p, _, _, HR_p,
      hlamS_p_ex, _, _, _, _, hdistS_p, honlyS_p,
      hlamA_p_ex, habsA_p, _, hSa_p, hka_p, honlyA_p,
      _, _, _, honly_p⟩ := hpk β hβ_pk'
    obtain ⟨ha_a, Pr_a, lamA_a, _, _, _, _, _, _, _, hD_a, honly_a, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, hlamA_a_pos, _, _⟩ := hamp1 β hβ_amp'
    have hPa_incl : (dom0Incl ha₀).comp (Pi_amp_dom β) = rieszP (pertRes R₀ (K_op β) z₀) c_a r_a := by
      rw [rieszP_pert_rebase HR₀ hr_a hz₀ hSa₀ hRc_a fun z hz => (hsuba hz).2]
      change (dom0Incl ha₀).comp (R₀_dom.comp _) = R₀ z₀ * _
      rw [← ContinuousLinearMap.comp_assoc, dom0Incl_comp_dom0Lift]; rfl
    exact ampparamv4_ident_step hν1 hν2 hν0 ha₀_800 hPE₀ hPμ₀ hPF₀
      (hasm β₀ hβ₀_asm.le).2.2.2.2.2.2.2.2.2.2.2.2.2 (hasm β hβ_asm'.le).2.2.2.2.2.2.2.2.2.2.2.2.2
      (fun w => physOpDom_apply_eq_driftFamily K K' β₀ ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0) β w)
      rfl HR₀ hU₀ hR₀d hcpt₀ hz₀ hr_a (hK_eq β) hsub0 hfr0β hsuba hfraβ hgeom2 hgeom3
      hμs_dist hμa_dist hus_ne hus_eig hua_ne hua_eig hμa_only hPa_incl (φA₀ : H₀) hevβ
      hPE_h hPμ_h hPF_h hEc_h hFc_h ha800_h hPs_h0 hCh0 hlamS_h_neg hlamS_h_le1
      hφS_h_eig hφS_h_norm hφS_h_star hlamA_h_lt hlamA_h_le1 hφA_h_eig hφA_h0 hφA_h_star hxh1_h
      (fun x hx => ⟨(hS_hot x hx).1, (hS_hot x hx).2.1, (hS_hot x hx).2.2.1, (hS_hot x hx).2.2.2.2⟩)
      (fun x hx => ⟨(hA_hot x hx).1, (hA_hot x hx).2.1, (hA_hot x hx).2.2.1, (hA_hot x hx).2.2.2.2⟩)
      hPE_p hPμ_p hPF_p HR_p hlamS_p_ex hdistS_p honlyS_p hlamA_p_ex habsA_p hSa_p hka_p honlyA_p honly_p
      hD_a.hPE hD_a.hPμ hD_a.hPF honly_a hlamA_a_pos
  -- Deduce `ContDiffOn ℝ 1` of `actualLamS` and `actualLamA` from `μ_s, μ_a`
  have hactS_cd : ContDiffOn ℝ 1 (actualLamS K K' ν) (ball β₀ δ) := by
    have hre : ContDiffOn ℝ 1 (fun β => (μ_s β).re) (ball β₀ δ) :=
      Complex.reCLM.contDiff.comp_contDiffOn (hμ_s_cd.mono hball_sub_s)
    refine hre.congr fun β hβ => ?_
    have h1 := congrArg Complex.re (hident_all β hβ).1
    simpa [Complex.ofReal_re] using h1
  have hactA_cd : ContDiffOn ℝ 1 (actualLamA K K' ν N₀) (ball β₀ δ) := by
    have hre : ContDiffOn ℝ 1 (fun β => (μ_a β).re) (ball β₀ δ) :=
      Complex.reCLM.contDiff.comp_contDiffOn (hμ_a_cd.mono hball_sub_a)
    refine hre.congr fun β hβ => ?_
    have h1 := congrArg Complex.re (hident_all β hβ).2.1
    simpa [Complex.ofReal_re] using h1
  -- Assemble the final existential
  refine ⟨ha₀, Pr₀, δ, R_dom, Pi_s_dom, Pi_amp_dom, φ_amp_dom, hδ, hPE₀, hPμ₀, hPF₀,
    hOp_cd.mono hsub_asm, fun β hβ => hOp_d β (hsub_asm hβ), ?_, hPs_dom_cd, hPa_dom_cd, ?_, ?_,
    hactS_cd, hactA_cd, hφ_amp_cd, fun β hβ => (hident_all β hβ).2.2⟩
  · -- Contour resolvent `C¹` into `ℒ(𝓗₀, 𝒟₀)` and `Ṙ(z) = R(z) 𝓛̇ R(z)`
    intro z hz
    have hz_info : z ∈ nonEig L₀ ∧ ∀ β ∈ ball β₀ δ, ‖relComp R₀ (K_op β) z₀ z‖ < 1 / 2 := by
      rcases hz with (hz0 | hzs) | hza
      · exact ⟨hS0 hz0, fun β hβ => (hball₁ (hball_sub₁ hβ)).2.2.2.1.1 z hz0⟩
      · exact ⟨hSs₀ hzs, fun β hβ => (hball₁ (hball_sub₁ hβ)).2.2.2.2.1.1 z hzs⟩
      · exact ⟨hSa₀ hza, fun β hβ => (hball₁ (hball_sub₁ hβ)).2.2.2.2.2.1.1 z hza⟩
    exact ampparamv4_contour_res_C1 ha₀ hν1 hν2 HR₀ hz₀ hz_info.1 hK_eq hKd_eq
      (fun β hβ => (hball₁ (hball_sub₁ hβ)).1) hz_info.2
  · -- Constant rank 1, eigen-range, and eigenvector-fixing of `Pi_s_dom β`, `Pi_amp_dom β`
    intro β hβ
    have hball_β := hball₁ (hball_sub₁ hβ)
    have hsubs := hball_β.2.2.2.2.1.2.1
    have hfrsβ : Module.finrank ℂ (LinearMap.range (rieszP (pertRes R₀ (K_op β) z₀) c_s r_s : H₀ →ₗ[ℂ] H₀)) = 1 :=
      hball_β.2.2.2.2.1.2.2.trans hrank_s
    have hsuba := hball_β.2.2.2.2.2.1.2.1
    have hfraβ : Module.finrank ℂ (LinearMap.range (rieszP (pertRes R₀ (K_op β) z₀) c_a r_a : H₀ →ₗ[ℂ] H₀)) = 1 :=
      hball_β.2.2.2.2.2.1.2.2.trans hrank_a
    have hPs_incl : (dom0Incl ha₀).comp (Pi_s_dom β) = rieszP (pertRes R₀ (K_op β) z₀) c_s r_s := by
      rw [rieszP_pert_rebase HR₀ hr_s hz₀ hSs₀ hRc_s fun z hz => (hsubs hz).2]
      change (dom0Incl ha₀).comp (R₀_dom.comp _) = R₀ z₀ * _
      rw [← ContinuousLinearMap.comp_assoc, dom0Incl_comp_dom0Lift]; rfl
    have hPa_incl : (dom0Incl ha₀).comp (Pi_amp_dom β) = rieszP (pertRes R₀ (K_op β) z₀) c_a r_a := by
      rw [rieszP_pert_rebase HR₀ hr_a hz₀ hSa₀ hRc_a fun z hz => (hsuba hz).2]
      change (dom0Incl ha₀).comp (R₀_dom.comp _) = R₀ z₀ * _
      rw [← ContinuousLinearMap.comp_assoc, dom0Incl_comp_dom0Lift]; rfl
    have hμs_sp := hμ_s_spec β (hball_sub_s hβ)
    have hμa_sp := hμ_a_spec β (hball_sub_a hβ)
    have hS_pr := ampparamv4_proj_props ha₀
      (fun w => physOpDom_apply_eq_driftFamily K K' β₀ ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0) β w)
      HR₀ hU₀ hR₀d hcpt₀ hz₀ hr_s (hK_eq β) hsubs hfrsβ hμs_sp.2.2.1 hμs_sp.2.2.2.2 hPs_incl
    have hA_pr := ampparamv4_proj_props ha₀
      (fun w => physOpDom_apply_eq_driftFamily K K' β₀ ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0) β w)
      HR₀ hU₀ hR₀d hcpt₀ hz₀ hr_a (hK_eq β) hsuba hfraβ hμa_sp.2.2.1 hμa_sp.2.2.2.2 hPa_incl
    have hactS_eq := (hident_all β hβ).1
    have hactA_eq := (hident_all β hβ).2.1
    refine ⟨by rw [hPs_incl]; exact hfrsβ, by rw [hPa_incl]; exact hfraβ,
      fun g => by rw [hactS_eq]; exact hS_pr.1 g,
      fun w hw => hS_pr.2 w (by rw [← hactS_eq]; exact hw),
      fun g => by rw [hactA_eq]; exact hA_pr.1 g,
      fun w hw => hA_pr.2 w (by rw [← hactA_eq]; exact hw)⟩
  · -- Base Riesz identification at `β = β₀` for any resolvent `R'` of `L₀`
    intro R' HR'
    exact ⟨ampparamv4_base_riesz_eq ha₀ HR₀ HR' hr_s hz₀ hSs₀ hRc_s hK0,
      ampparamv4_base_riesz_eq ha₀ HR₀ HR' hr_a hz₀ hSa₀ hRc_a hK0⟩

end AmpParamDomain

/-! ### Section 6: **Theorem `ampparamv4:lambda`** (sharp numerator and eigenvalue derivative bounds) -/

section AmpParamLambda

variable {K K' : ℝ → ℝ → ℝ}

/-- Reaction-adjoint Cauchy–Schwarz pairing bound:
given the burning-row bound `∫_0^∞ m E (-Re wu + ν⁻¹ Re wv)² ≤ Kb (a + 1)^k μ²`
(from `ActualB29.amp_burning_family`), for ANY `h : Lp ℂ 2 (ouMeasure a)` and
`Cr_h = (-√E h, ν⁻¹ √E h)`, we have `‖ψ (Cr_h)‖ ≤ √(max Kb 0) * (a + 1)^((k + 1)/2) * μ * ‖h‖`. -/
lemma amp_Cr_adj_pairing_le {a ν μ Kb : ℝ} {k : ℕ} (ha : 0 < a) (_hν0 : 0 < ν) (hμ0 : 0 ≤ μ)
    {E : ℝ → ℝ} (hE_nn : ∀ x, 0 ≤ E x)
    {wu wv : ouDomain ha} (hwu : star (wu : Lp ℂ 2 (ouMeasure a)) = wu)
    (hwv : star (wv : Lp ℂ 2 (ouMeasure a)) = wv)
    {ψ : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] ℂ}
    (hrep : ∀ g, ψ g = inner ℂ (wu : Lp ℂ 2 (ouMeasure a)) g.1 +
      inner ℂ (wv : Lp ℂ 2 (ouMeasure a)) g.2)
    (hint : IntegrableOn (fun x => gw a x * E x *
      (-(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re +
        ν⁻¹ * (ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re) ^ 2) (Ioi 0))
    (hbd : ∫ x in Ioi 0, gw a x * E x *
      (-(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re +
        ν⁻¹ * (ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re) ^ 2 ≤
      Kb * (a + 1) ^ k * μ ^ 2)
    (hE_meas : Measurable E)
    {h : Lp ℂ 2 (ouMeasure a)}
    {Cr_h : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)}
    (hCr1 : (Cr_h.1 : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => -((Real.sqrt (E x) : ℝ) : ℂ) * (h : ℝ → ℂ) x)
    (hCr2 : (Cr_h.2 : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => ((ν⁻¹ * Real.sqrt (E x) : ℝ) : ℂ) * (h : ℝ → ℂ) x) :
    ‖ψ Cr_h‖ ≤ Real.sqrt (max Kb 0) * (a + 1) ^ ((k + 1) / 2) * μ * ‖h‖ := by
  set adj_f : ℝ → ℂ := fun x =>
    ((Real.sqrt (E x) * (-(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re +
      ν⁻¹ * (ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re) : ℝ) : ℂ)
  have hmeas_adj : AEStronglyMeasurable adj_f (ouMeasure a) := by
    have hm1 : AEStronglyMeasurable (fun x => (ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re)
        (ouMeasure a) :=
      aestronglyMeasurable_ouMeasure_of_continuousOn
        (Complex.continuous_re.comp_continuousOn
          (ouRep_spec ha (mem_formDomain_of_ouDomain ha wu)).1)
    have hm2 : AEStronglyMeasurable (fun x => (ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re)
        (ouMeasure a) :=
      aestronglyMeasurable_ouMeasure_of_continuousOn
        (Complex.continuous_re.comp_continuousOn
          (ouRep_spec ha (mem_formDomain_of_ouDomain ha wv)).1)
    have hmE : AEStronglyMeasurable (fun x => Real.sqrt (E x)) (ouMeasure a) :=
      (Real.continuous_sqrt.measurable.comp hE_meas).aestronglyMeasurable
    exact Complex.continuous_ofReal.comp_aestronglyMeasurable
      (hmE.mul (hm1.neg.add (hm2.const_mul ν⁻¹)))
  have hsq_eq : ∀ x, ‖adj_f x‖ ^ 2 = E x *
      (-(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re +
        ν⁻¹ * (ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re) ^ 2 := fun x => by
    simp only [adj_f, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt (hE_nn x)]
  have hmem_adj : MemLp adj_f 2 (ouMeasure a) := by
    rw [memLp_two_iff_integrable_sq_norm hmeas_adj]
    unfold ouMeasure
    rw [integrable_withDensity_iff (measurable_ouDensity a)
      (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
    refine hint.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [ENNReal.toReal_ofReal (ouW_pos a x).le, hsq_eq]
    rw [show ouW a x = gw a x by unfold ouW gw; congr 1; ring]; ring
  set adjLp : Lp ℂ 2 (ouMeasure a) := hmem_adj.toLp adj_f
  have hinner_eq : ψ Cr_h = inner ℂ adjLp h := by
    rw [hrep Cr_h, L2.inner_def, L2.inner_def, L2.inner_def]
    have i1 : Integrable (fun x => inner ℂ ((wu : Lp ℂ 2 (ouMeasure a)) x) (Cr_h.1 x)) (ouMeasure a) :=
      L2.integrable_inner _ _
    have i2 : Integrable (fun x => inner ℂ ((wv : Lp ℂ 2 (ouMeasure a)) x) (Cr_h.2 x)) (ouMeasure a) :=
      L2.integrable_inner _ _
    rw [← integral_add i1 i2]
    refine integral_congr_ae ?_
    filter_upwards [(ouRep_spec ha (mem_formDomain_of_ouDomain ha wu)).2.1,
      (ouRep_spec ha (mem_formDomain_of_ouDomain ha wv)).2.1,
      hCr1, hCr2, hmem_adj.coeFn_toLp, ae_ouMeasure_of_pos (b := a) fun x hx => hx] with
      x hu hv h1 h2 hadj hpos
    rw [hu, hv, h1, h2, hadj, ouRep_eq_re_of_star ha wu hwu hpos.le,
      ouRep_eq_re_of_star ha wv hwv hpos.le]
    simp only [adj_f, RCLike.inner_apply, Complex.conj_ofReal]
    push_cast; ring
  have hnorm_sq : ‖adjLp‖ ^ 2 = ∫ x in Ioi 0, gw a x * E x *
      (-(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re +
        ν⁻¹ * (ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re) ^ 2 := by
    rw [norm_sq_eq_integral]
    have hae : (fun x => ‖(adjLp : ℝ → ℂ) x‖ ^ 2) =ᵐ[ouMeasure a]
        fun x => E x * (-(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re +
          ν⁻¹ * (ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re) ^ 2 := by
      filter_upwards [hmem_adj.coeFn_toLp] with x hx; rw [hx, hsq_eq]
    rw [integral_congr_ae hae, integral_ouMeasure_real]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [show ouW a x = gw a x by unfold ouW gw; congr 1; ring]; ring
  have hnorm_adj : ‖adjLp‖ ≤ Real.sqrt (max Kb 0) * (a + 1) ^ ((k + 1) / 2) * μ := by
    have ha1 : 1 ≤ a + 1 := by linarith only [ha]
    have hk_le : k ≤ 2 * ((k + 1) / 2) := by omega
    have hpow : (a + 1) ^ k ≤ (a + 1) ^ (2 * ((k + 1) / 2)) := pow_le_pow_right₀ ha1 hk_le
    have hsq_le : ‖adjLp‖ ^ 2 ≤ (Real.sqrt (max Kb 0) * (a + 1) ^ ((k + 1) / 2) * μ) ^ 2 := by
      rw [hnorm_sq, mul_pow, mul_pow, Real.sq_sqrt (le_max_right Kb 0), ← pow_mul, mul_comm ((k + 1) / 2) 2]
      calc ∫ x in Ioi 0, gw a x * E x *
            (-(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re +
              ν⁻¹ * (ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re) ^ 2
          ≤ Kb * (a + 1) ^ k * μ ^ 2 := hbd
        _ ≤ max Kb 0 * (a + 1) ^ k * μ ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left Kb 0) (by positivity)) (sq_nonneg μ)
        _ ≤ max Kb 0 * (a + 1) ^ (2 * ((k + 1) / 2)) * μ ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow (le_max_right Kb 0)) (sq_nonneg μ)
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq_le
  rw [hinner_eq]
  exact (norm_inner_le_norm adjLp h).trans (mul_le_mul_of_nonneg_right hnorm_adj (norm_nonneg h))

/-- Standalone polynomial collapse for `CentralSp.amp_drift_pairing_at` (zero `Lp` overhead). -/
lemma amp_drift_poly_collapse {a Kp C_nat C_tv2 C_h C_v1 : ℝ}
    (ha : 0 < a) (hKp0 : 0 ≤ Kp) (hCnat0 : 0 ≤ C_nat) (hCtv20 : 0 ≤ C_tv2)
    (hCh0 : 0 ≤ C_h) (hCv10 : 0 ≤ C_v1) :
    Kp * (a + 1) ^ 65 *
      (C_nat * (a + 1) ^ 35 +
        6 * 10 ^ 5 * (120 * a ^ 2) ^ 2 * (C_tv2 * (a + 1) ^ 28) +
        10 ^ 5 * (27 * C_h * (a + 1) ^ 22)) +
    Kp * (a + 1) ^ 260 *
      (C_tv2 * (a + 1) ^ 28 +
        2160 * a ^ 2 * (C_tv2 * (a + 1) ^ 28) +
        27 * C_h * (a + 1) ^ 22 +
        14400 * a ^ 2 * (C_v1 * (a + 1) ^ 29)) ≤
    (Kp * (C_nat + 6 * 10 ^ 5 * 14400 * C_tv2 + 10 ^ 5 * (27 * C_h)) +
      Kp * (C_tv2 + 2160 * C_tv2 + 27 * C_h + 14400 * C_v1)) * (a + 1) ^ 291 := by
  set T := a + 1
  have ha1 : 1 ≤ T := by linarith only [ha]
  have ha_le : a ≤ T := le_add_of_nonneg_right zero_le_one
  have ha2 : a ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ ha.le ha_le 2
  have ha4 : a ^ 4 ≤ T ^ 4 := pow_le_pow_left₀ ha.le ha_le 4
  have hp := fun (m : ℕ) (hm : m ≤ 291) => pow_le_pow_right₀ ha1 hm
  have h1 : Kp * T ^ 65 * (C_nat * T ^ 35) ≤ Kp * C_nat * T ^ 291 := by
    calc Kp * T ^ 65 * (C_nat * T ^ 35) = Kp * C_nat * (T ^ 65 * T ^ 35) := by
          generalize T ^ 65 = A1; generalize T ^ 35 = A2; ring
      _ = Kp * C_nat * T ^ 100 := by rw [← pow_add]
      _ ≤ Kp * C_nat * T ^ 291 := mul_le_mul_of_nonneg_left (hp 100 (by norm_num)) (by positivity)
  have h2 : Kp * T ^ 65 * (6 * 10 ^ 5 * (120 * a ^ 2) ^ 2 * (C_tv2 * T ^ 28)) ≤
      Kp * (6 * 10 ^ 5 * 14400 * C_tv2) * T ^ 291 := by
    have hsq : T ^ 65 * a ^ 4 * T ^ 28 ≤ T ^ 291 := by
      calc T ^ 65 * a ^ 4 * T ^ 28 ≤ T ^ 65 * T ^ 4 * T ^ 28 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha4 (by positivity)) (by positivity)
        _ = T ^ 97 := by rw [← pow_add, ← pow_add]
        _ ≤ T ^ 291 := hp 97 (by norm_num)
    calc _ = Kp * (6 * 10 ^ 5 * 14400 * C_tv2) * (T ^ 65 * a ^ 4 * T ^ 28) := by
          generalize T ^ 65 = A1; generalize T ^ 28 = A2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)
  have h3 : Kp * T ^ 65 * (10 ^ 5 * (27 * C_h * T ^ 22)) ≤ Kp * (10 ^ 5 * (27 * C_h)) * T ^ 291 := by
    calc _ = Kp * (10 ^ 5 * (27 * C_h)) * (T ^ 65 * T ^ 22) := by
          generalize T ^ 65 = A1; generalize T ^ 22 = A2; ring
      _ = Kp * (10 ^ 5 * (27 * C_h)) * T ^ 87 := by rw [← pow_add]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hp 87 (by norm_num)) (by positivity)
  have h4 : Kp * T ^ 260 * (C_tv2 * T ^ 28) ≤ Kp * C_tv2 * T ^ 291 := by
    calc _ = Kp * C_tv2 * (T ^ 260 * T ^ 28) := by
          generalize T ^ 260 = A1; generalize T ^ 28 = A2; ring
      _ = Kp * C_tv2 * T ^ 288 := by rw [← pow_add]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hp 288 (by norm_num)) (by positivity)
  have h5 : Kp * T ^ 260 * (2160 * a ^ 2 * (C_tv2 * T ^ 28)) ≤
      Kp * (2160 * C_tv2) * T ^ 291 := by
    have hsq : T ^ 260 * a ^ 2 * T ^ 28 ≤ T ^ 291 := by
      calc T ^ 260 * a ^ 2 * T ^ 28 ≤ T ^ 260 * T ^ 2 * T ^ 28 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha2 (by positivity)) (by positivity)
        _ = T ^ 290 := by rw [← pow_add, ← pow_add]
        _ ≤ T ^ 291 := hp 290 (by norm_num)
    calc _ = Kp * (2160 * C_tv2) * (T ^ 260 * a ^ 2 * T ^ 28) := by
          generalize T ^ 260 = A1; generalize T ^ 28 = A2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)
  have h6 : Kp * T ^ 260 * (27 * C_h * T ^ 22) ≤ Kp * (27 * C_h) * T ^ 291 := by
    calc _ = Kp * (27 * C_h) * (T ^ 260 * T ^ 22) := by
          generalize T ^ 260 = A1; generalize T ^ 22 = A2; ring
      _ = Kp * (27 * C_h) * T ^ 282 := by rw [← pow_add]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hp 282 (by norm_num)) (by positivity)
  have h7 : Kp * T ^ 260 * (14400 * a ^ 2 * (C_v1 * T ^ 29)) ≤
      Kp * (14400 * C_v1) * T ^ 291 := by
    have hsq : T ^ 260 * a ^ 2 * T ^ 29 ≤ T ^ 291 := by
      calc T ^ 260 * a ^ 2 * T ^ 29 ≤ T ^ 260 * T ^ 2 * T ^ 29 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha2 (by positivity)) (by positivity)
        _ = T ^ 291 := by rw [← pow_add, ← pow_add]
    calc _ = Kp * (14400 * C_v1) * (T ^ 260 * a ^ 2 * T ^ 29) := by
          generalize T ^ 260 = A1; generalize T ^ 29 = A2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)
  have hsum := add_le_add (add_le_add (add_le_add h1 h2) h3)
    (add_le_add (add_le_add (add_le_add h4 h5) h6) h7)
  have heq_l :
      Kp * T ^ 65 * (C_nat * T ^ 35 + 6 * 10 ^ 5 * (120 * a ^ 2) ^ 2 * (C_tv2 * T ^ 28) +
        10 ^ 5 * (27 * C_h * T ^ 22)) +
      Kp * T ^ 260 * (C_tv2 * T ^ 28 + 2160 * a ^ 2 * (C_tv2 * T ^ 28) +
        27 * C_h * T ^ 22 + 14400 * a ^ 2 * (C_v1 * T ^ 29)) =
      (Kp * T ^ 65 * (C_nat * T ^ 35) +
        Kp * T ^ 65 * (6 * 10 ^ 5 * (120 * a ^ 2) ^ 2 * (C_tv2 * T ^ 28)) +
        Kp * T ^ 65 * (10 ^ 5 * (27 * C_h * T ^ 22))) +
      (Kp * T ^ 260 * (C_tv2 * T ^ 28) +
        Kp * T ^ 260 * (2160 * a ^ 2 * (C_tv2 * T ^ 28)) +
        Kp * T ^ 260 * (27 * C_h * T ^ 22) +
        Kp * T ^ 260 * (14400 * a ^ 2 * (C_v1 * T ^ 29))) := by simp only [mul_add]
  have heq_r :
      (Kp * C_nat * T ^ 291 + Kp * (6 * 10 ^ 5 * 14400 * C_tv2) * T ^ 291 +
        Kp * (10 ^ 5 * (27 * C_h)) * T ^ 291) +
      (Kp * C_tv2 * T ^ 291 + Kp * (2160 * C_tv2) * T ^ 291 +
        Kp * (27 * C_h) * T ^ 291 + Kp * (14400 * C_v1) * T ^ 291) =
      (Kp * (C_nat + 6 * 10 ^ 5 * 14400 * C_tv2 + 10 ^ 5 * (27 * C_h)) +
        Kp * (C_tv2 + 2160 * C_tv2 + 27 * C_h + 14400 * C_v1)) * T ^ 291 := by
    generalize T ^ 291 = A291; ring
  exact heq_l.trans_le (hsum.trans_eq heq_r)

set_option maxHeartbeats 800000 in
/-- Point-level numerator bound helper for `ampparamv4_lambda_family`:
combines `physOpDom_Ldot_eq`, drift pairing, mass bound, and `amp_Cr_adj_pairing_le`. -/
lemma ampparamv4_lambda_num_at {K K' : ℝ → ℝ → ℝ} {a ν β₁ β μ KN C_dr Kb C_R : ℝ} {k_b : ℕ}
    (ha : 0 < a) (hν0 : 0 < ν) (hμ0 : 0 ≤ μ) (hKN0 : 0 ≤ KN) (hCdr0 : 0 ≤ C_dr) (hCR0 : 0 ≤ C_R)
    (hβ_lt : β₁ < β)
    (hE_cd : ContDiffOn ℝ 1 (ProfileC1.refEBcf K K' ν) (Ici β₁))
    (hR_cd : ContDiffOn ℝ 1 (ProfileC1.refRBcf K K' ν) (Ici β₁))
    (hE_val : ∀ t ≥ β₁, ∀ ξ : Ici (0 : ℝ), ProfileC1.refEBcf K K' ν t ξ = ProfileC1.refE K K' ν t ξ)
    (hR_val : ∀ t ≥ β₁, ∀ ξ : Ici (0 : ℝ), ProfileC1.refRBcf K K' ν t ξ = ProfileC1.refR K K' ν t ξ)
    (hf_pos : ∀ ξ ≥ 0, 0 < ProfileC1.refF K K' ν β ξ)
    (hW_pt : ∀ ξ ≥ 0, DifferentiableAt ℝ (fun t => ProfileC1.refW K K' ν t ξ) β)
    (ha_vel : |β * deriv (ProfileC1.refA K K' ν) β| ≤ 21 / 10)
    (hμ_vel : |β * deriv (ProfileC1.refMu K K' ν) β| ≤ 9 * μ)
    {P' : CoupledProfile} (hP'E_eq : ∀ x > 0, P'.E x = ProfileC1.refE K K' ν β x)
    {ψA : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] ℂ}
    {wu' wv' : ouDomain ha}
    (hwu' : star (wu' : Lp ℂ 2 (ouMeasure a)) = wu')
    (hwv' : star (wv' : Lp ℂ 2 (ouMeasure a)) = wv')
    (hrep_ψA : ∀ g, ψA g = inner ℂ (wu' : Lp ℂ 2 (ouMeasure a)) g.1 +
      inner ℂ (wv' : Lp ℂ 2 (ouMeasure a)) g.2)
    (hψn : ‖ψA‖ ≤ KN * (a + 1) ^ 19)
    (hint_burn : IntegrableOn (fun x => gw a x * P'.E x *
      (-(ouRep ha (wu' : Lp ℂ 2 (ouMeasure a)) x).re +
        ν⁻¹ * (ouRep ha (wv' : Lp ℂ 2 (ouMeasure a)) x).re) ^ 2) (Ioi 0))
    (hbd_burn : ∫ x in Ioi 0, gw a x * P'.E x *
      (-(ouRep ha (wu' : Lp ℂ 2 (ouMeasure a)) x).re +
        ν⁻¹ * (ouRep ha (wv' : Lp ℂ 2 (ouMeasure a)) x).re) ^ 2 ≤
      Kb * (a + 1) ^ k_b * μ ^ 2)
    (φ : (ouDomain ha).prod (ouDomain ha)) (Bφ : Lp ℂ 2 (ouMeasure a))
    (hφn : ‖(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ max KN 1 * (a + 1) ^ 2)
    (hdrB : ‖ψA (dom0Dil ha (dom0OfDom ha φ))‖ ≤ C_dr * (a + 1) ^ 291 * μ)
    (hBφ_ae : (Bφ : ℝ → ℂ) =ᵐ[ouMeasure a]
      reactionDerivFactor K K' ν β
        (ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1)
        (ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2))
    (hBn : ‖Bφ‖ ≤ C_R * (a + 1) ^ 26) :
    ‖ψA (β • physOpDomDeriv K K' ν ha β (dom0OfDom ha φ))‖ ≤
      ((21 / 10) * C_dr + 9 * KN * max KN 1 + Real.sqrt (max Kb 0) * C_R) *
        (a + 1) ^ (max 291 ((k_b + 1) / 2 + 26)) * μ := by
  have ha1 : 1 ≤ a + 1 := by linarith only [ha]
  set k_num : ℕ := max 291 ((k_b + 1) / 2 + 26)
  let sqrtE_m : Mult :=
    ⟨fun x => Real.sqrt (P'.E x), Real.continuous_sqrt.measurable.comp P'.hE,
      Real.sqrt P'.KE, Real.sqrt_nonneg _, fun x => by
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt (P'.hEb x)⟩
  let CrB : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) :=
    (-(sqrtE_m.op Bφ), ((ν⁻¹ : ℝ) : ℂ) • sqrtE_m.op Bφ)
  have hCr1 : (CrB.1 : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => -((Real.sqrt (ProfileC1.refE K K' ν β x) : ℝ) : ℂ) * (Bφ : ℝ → ℂ) x := by
    filter_upwards [Lp.coeFn_neg (sqrtE_m.op Bφ), sqrtE_m.op_ae Bφ,
      ae_ouMeasure_of_pos (b := a) fun x hx => hx] with x hn hop hpos
    rw [hn, Pi.neg_apply, hop]; simp only [sqrtE_m, hP'E_eq x hpos, neg_mul]
  have hCr2 : (CrB.2 : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => ((ν⁻¹ * Real.sqrt (ProfileC1.refE K K' ν β x) : ℝ) : ℂ) * (Bφ : ℝ → ℂ) x := by
    filter_upwards [Lp.coeFn_smul ((ν⁻¹ : ℝ) : ℂ) (sqrtE_m.op Bφ), sqrtE_m.op_ae Bφ,
      ae_ouMeasure_of_pos (b := a) fun x hx => hx] with x hs hop hpos
    rw [hs, Pi.smul_apply, hop, smul_eq_mul]; simp only [sqrtE_m, hP'E_eq x hpos]; push_cast; rw [mul_assoc]
  have hCr1_P : (CrB.1 : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => -((Real.sqrt (P'.E x) : ℝ) : ℂ) * (Bφ : ℝ → ℂ) x := by
    filter_upwards [Lp.coeFn_neg (sqrtE_m.op Bφ), sqrtE_m.op_ae Bφ] with x hn hop
    rw [hn, Pi.neg_apply, hop]; simp only [sqrtE_m, neg_mul]
  have hCr2_P : (CrB.2 : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => ((ν⁻¹ * Real.sqrt (P'.E x) : ℝ) : ℂ) * (Bφ : ℝ → ℂ) x := by
    filter_upwards [Lp.coeFn_smul ((ν⁻¹ : ℝ) : ℂ) (sqrtE_m.op Bφ), sqrtE_m.op_ae Bφ] with x hs hop
    rw [hs, Pi.smul_apply, hop, smul_eq_mul]; simp only [sqrtE_m]; push_cast; rw [mul_assoc]
  have hLdot := physOpDom_Ldot_eq ha hν0 hβ_lt hE_cd hR_cd hE_val hR_val hf_pos hW_pt
    (dom0OfDom ha φ) hBφ_ae hCr1 hCr2
  rw [hLdot, map_add, map_add, map_smul, map_smul, map_neg]
  have hT1 : ‖((β * deriv (ProfileC1.refA K K' ν) β : ℝ) : ℂ) •
      (-ψA (dom0Dil ha (dom0OfDom ha φ)))‖ ≤ (21 / 10) * C_dr * (a + 1) ^ k_num * μ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_neg]
    have hp : (a + 1) ^ 291 ≤ (a + 1) ^ k_num := pow_le_pow_right₀ ha1 (le_max_left _ _)
    calc |β * deriv (ProfileC1.refA K K' ν) β| * ‖ψA (dom0Dil ha (dom0OfDom ha φ))‖
        ≤ (21 / 10) * (C_dr * (a + 1) ^ 291 * μ) :=
          mul_le_mul ha_vel hdrB (norm_nonneg _) (by norm_num)
      _ = (21 / 10) * C_dr * (a + 1) ^ 291 * μ := by generalize (a + 1) ^ 291 = T; ring
      _ ≤ (21 / 10) * C_dr * (a + 1) ^ k_num * μ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) hμ0
  have hT2 : ‖((β * deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) •
      ψA ((dom0Incl ha (dom0OfDom ha φ)).1, (0 : Lp ℂ 2 (ouMeasure a)))‖ ≤
      9 * KN * max KN 1 * (a + 1) ^ k_num * μ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, dom0Incl_dom0OfDom]
    have hφ1_le : ‖((φ.1.1 : Lp ℂ 2 (ouMeasure a)), (0 : Lp ℂ 2 (ouMeasure a)))‖ ≤ ‖φ.1‖ := by
      rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]; exact norm_fst_le φ.1
    have hp21 : (a + 1) ^ 21 ≤ (a + 1) ^ k_num :=
      pow_le_pow_right₀ ha1 ((by norm_num : 21 ≤ 291).trans (le_max_left _ _))
    have hψφ : ‖ψA (φ.1.1, (0 : Lp ℂ 2 (ouMeasure a)))‖ ≤ KN * max KN 1 * (a + 1) ^ 21 := by
      calc ‖ψA (φ.1.1, (0 : Lp ℂ 2 (ouMeasure a)))‖
          ≤ ‖ψA‖ * ‖(φ.1.1, (0 : Lp ℂ 2 (ouMeasure a)))‖ := ψA.le_opNorm _
        _ ≤ (KN * (a + 1) ^ 19) * (max KN 1 * (a + 1) ^ 2) :=
            mul_le_mul hψn (hφ1_le.trans hφn) (norm_nonneg _) (by positivity)
        _ = KN * max KN 1 * ((a + 1) ^ 19 * (a + 1) ^ 2) := by
            generalize (a + 1) ^ 19 = T1; generalize (a + 1) ^ 2 = T2; ring
        _ = KN * max KN 1 * (a + 1) ^ 21 := by rw [← pow_add]
    calc |β * deriv (ProfileC1.refMu K K' ν) β| * ‖ψA (φ.1.1, (0 : Lp ℂ 2 (ouMeasure a)))‖
        ≤ (9 * μ) * (KN * max KN 1 * (a + 1) ^ 21) :=
          mul_le_mul hμ_vel hψφ (norm_nonneg _) (by positivity)
      _ = 9 * KN * max KN 1 * (a + 1) ^ 21 * μ := by generalize (a + 1) ^ 21 = T; ring
      _ ≤ 9 * KN * max KN 1 * (a + 1) ^ k_num * μ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp21 (by positivity)) hμ0
  have hT3 : ‖ψA CrB‖ ≤ Real.sqrt (max Kb 0) * C_R * (a + 1) ^ k_num * μ := by
    have hcr := amp_Cr_adj_pairing_le ha hν0 hμ0 P'.hE0 hwu' hwv' hrep_ψA hint_burn hbd_burn P'.hE
      hCr1_P hCr2_P
    have hp : (a + 1) ^ ((k_b + 1) / 2 + 26) ≤ (a + 1) ^ k_num :=
      pow_le_pow_right₀ ha1 (le_max_right _ _)
    calc ‖ψA CrB‖ ≤ Real.sqrt (max Kb 0) * (a + 1) ^ ((k_b + 1) / 2) * μ * ‖Bφ‖ := hcr
      _ ≤ Real.sqrt (max Kb 0) * (a + 1) ^ ((k_b + 1) / 2) * μ * (C_R * (a + 1) ^ 26) :=
          mul_le_mul_of_nonneg_left hBn (by positivity)
      _ = Real.sqrt (max Kb 0) * C_R * ((a + 1) ^ ((k_b + 1) / 2) * (a + 1) ^ 26) * μ := by
          generalize (a + 1) ^ ((k_b + 1) / 2) = T1; generalize (a + 1) ^ 26 = T2; ring
      _ = Real.sqrt (max Kb 0) * C_R * (a + 1) ^ ((k_b + 1) / 2 + 26) * μ := by rw [← pow_add]
      _ ≤ Real.sqrt (max Kb 0) * C_R * (a + 1) ^ k_num * μ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) hμ0
  have htri : ‖((β * deriv (ProfileC1.refA K K' ν) β : ℝ) : ℂ) • (-ψA (dom0Dil ha (dom0OfDom ha φ))) +
        ((β * deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) •
          ψA ((dom0Incl ha (dom0OfDom ha φ)).1, (0 : Lp ℂ 2 (ouMeasure a))) + ψA CrB‖ ≤
      ‖((β * deriv (ProfileC1.refA K K' ν) β : ℝ) : ℂ) • (-ψA (dom0Dil ha (dom0OfDom ha φ)))‖ +
        ‖((β * deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) •
          ψA ((dom0Incl ha (dom0OfDom ha φ)).1, (0 : Lp ℂ 2 (ouMeasure a)))‖ + ‖ψA CrB‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  refine htri.trans ?_
  have hsum := add_le_add (add_le_add hT1 hT2) hT3
  exact hsum.trans_eq (by generalize (a + 1) ^ k_num = A; ring)

set_option maxHeartbeats 4000000 in
/-- **Theorem `ampparamv4:lambda` for the constructed family (`paper.txt` lines 15119–15164)**:
For every fixed `ν ∈ [1/2, 1)` and `N₀ ≥ pocketN0`, there exists `C_num ≥ 0` and `β₀` such that
for every `β ≥ β₀`:
1. Both normalized actual central columns `φS` and `φA` satisfy the sharp amplitude-row
   numerator bound (`ampparamv4:numerator`):
   `‖ψA (β • physOpDomDeriv K K' ν ha β (dom0OfDom ha φS))‖ ≤ C_num * (a + 1)^384 * μ` and
   `‖ψA (β • physOpDomDeriv K K' ν ha β (dom0OfDom ha φA))‖ ≤ C_num * (a + 1)^384 * μ`.
2. The actual amplitude eigenvalue `actualLamA K K' ν N₀` is differentiable at `β` with the exact
   Hellmann–Feynman formula
   `((β * deriv (actualLamA K K' ν N₀) β : ℝ) : ℂ) = ψA (β • physOpDomDeriv K K' ν ha β (dom0OfDom ha φA))`
   and the sharp derivative bound (`ampparamv4:lambdabound`):
   `|β * deriv (actualLamA K K' ν N₀) β| ≤ C_num * (a + 1)^384 * μ`. -/
theorem ampparamv4_lambda_family (hF : ColdFamily K K') {ν N₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) :
    ∃ C_num : ℝ, ∃ k_num : ℕ, 0 ≤ C_num ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile) (lamS lamA : ℝ)
        (φS φA : (ouDomain ha).prod (ouDomain ha))
        (ψA : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ),
        Pr.E = profE K K' β ν (mZero K K' β ν) ∧
        Pr.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        (∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
          (Pr.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) φS = (lamS : ℂ) •
          (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ∧
        ‖(φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ = 1 ∧
        star (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = φS ∧
        coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
          (Pr.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) φA = (lamA : ℂ) •
          (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ∧
        ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 0 = 1 ∧
        star (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = φA ∧
        ψA (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = 1 ∧
        lamS = actualLamS K K' ν β ∧ lamA = actualLamA K K' ν N₀ β ∧
        -- Equation `ampparamv4:numerator` for BOTH central columns `φS` and `φA`
        ‖ψA (β • physOpDomDeriv K K' ν ha β (dom0OfDom ha φS))‖ ≤
          C_num * ((mZero K K' β ν).2.2.2.1 + 1) ^ k_num * Pr.μ ∧
        ‖ψA (β • physOpDomDeriv K K' ν ha β (dom0OfDom ha φA))‖ ≤
          C_num * ((mZero K K' β ν).2.2.2.1 + 1) ^ k_num * Pr.μ ∧
        -- Differentiability, Hellmann–Feynman identity, and equation `ampparamv4:lambdabound`
        DifferentiableAt ℝ (actualLamA K K' ν N₀) β ∧
        ((β * deriv (actualLamA K K' ν N₀) β : ℝ) : ℂ) =
          ψA (β • physOpDomDeriv K K' ν ha β (dom0OfDom ha φA)) ∧
        |β * deriv (actualLamA K K' ν N₀) β| ≤
          C_num * ((mZero K K' β ν).2.2.2.1 + 1) ^ k_num * Pr.μ := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨β_dom, hdom⟩ := ampparamv4_domain_family hF hν1 hν2 hN₀
  obtain ⟨K_h, C_h, C_tv2, _, C_v1, C_nat, _, _, _, _, hCh0, hCtv20, _, hCv10, hCnat0, _, _, _,
    β_var, hvar⟩ := CentralSp.centralspacev4_variation_family hF hν1 hν2 hN₀ (r := 1 / 4)
    (by norm_num) le_rfl (R_end := 2) two_pos (J := 1) zero_le_one (Hexp := 3) (by norm_num)
    (q := 2) (by norm_num)
  obtain ⟨C_R, hCR0, β_re, hreac⟩ :=
    ampparamv4_reaction_family hF hν1 hν2 hN₀ (r := 1 / 4) (by norm_num) le_rfl
  obtain ⟨KA, KN, Kp, _, _, hKN0, hKp0, _, hamp_all⟩ := ampadjv4_theorem_family hF hν1 hν2 hN₀
  obtain ⟨β_amp, hamp⟩ := hamp_all (1 / 2) (by norm_num)
  obtain ⟨Kb, k_b, β_burn, hburn⟩ := amp_burning_family hF (N₀ := N₀) hν1 hν2 KA KN
  obtain ⟨β_asm, hasm_all⟩ := ProfileC1.assemblev3_theorem hF
  obtain ⟨_, _, _, hE_cd, hR_cd, _, hFW_pt, hasm⟩ := hasm_all ν hνI
  obtain ⟨β_pk, hpk⟩ := pocketv4_two_family hF hν1 hν2 hN₀ (ρ := 1 / 32) (by norm_num) le_rfl
    (ε := 1 / 2) (by norm_num)
  obtain ⟨β_core, hcore⟩ := core_facts hF
  obtain ⟨A₀, hA₀⟩ := CentralSp.variation_scale_thresholds hν1 hν2 (C₁ := 0) (C₂ := 0) (C₃ := 0)
    le_rfl le_rfl le_rfl
  set C_dr : ℝ := Kp * (C_nat + 6 * 10 ^ 5 * 14400 * C_tv2 + 10 ^ 5 * (27 * C_h)) +
    Kp * (C_tv2 + 2160 * C_tv2 + 27 * C_h + 14400 * C_v1)
  have hCdr0 : 0 ≤ C_dr := by positivity
  set C_num : ℝ := (21 / 10) * C_dr + 9 * KN * max KN 1 + Real.sqrt (max Kb 0) * C_R
  set k_num : ℕ := max 291 ((k_b + 1) / 2 + 26)
  refine ⟨C_num, k_num, by positivity,
    max (max (max β_dom β_var) (max β_re β_amp))
      (max (max β_burn (β_asm + 1)) (max (max β_pk β_core) (Real.exp (max A₀ 800)))), fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβ_dom, hβ_var⟩, hβ_re, hβ_amp⟩, ⟨hβ_burn, hβ_asm⟩, ⟨hβ_pk, hβ_core⟩, hβ_exp⟩ := hβ
  have hβ_pos : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβ_exp
  have hβ_asm_lt : β_asm < β := by linarith only [hβ_asm]
  -- Unpack all upstream theorems at `β`
  obtain ⟨ha, Pr, R, Ps, lamS, lamA, φS, φA, ψA, hPE, hPμ, hPF, _, _, ha800, _, hDir, HR,
    hlamS_neg, hlamS_le1, _, hφS_eig, hφS_norm, hφS_star, _, hlamA_lt, hφA_eig, hφA0, hφA_star,
    hψA1, hψAP, hxh1, hxh2, hS_tv2, _, hA_tv2, _, hS_tvv, hA_tvv, hS_nat, hA_nat,
    hS_hotu', hA_hotu'⟩ := hvar β hβ_var
  obtain ⟨ha', P', lamA', φ', ψ', wu', wv', _, _, Pd, hD, honlyA', hφ'n, hψ'n, hlamA'b, Hpd,
    _, _, _, _, _, _, _, _, hc_hi, hJu_cold, hwv_cold, hJu_hot, hwv_hot, _, _, hlamA'_pos, hc_pos, _⟩ :=
    hamp β hβ_amp
  obtain ⟨ha_re, Pr_re, _, _, lamS_re, lamA_re, φS_re, φA_re, _, hmemS_re, hmemA_re,
    hPE_re, hPμ_re, hPF_re, _, hlamS_re_neg, hlamS_re_le1, hlamA_re_lt, hφS_re_eig, hφS_re_norm, _,
    hφA_re_eig, hφA_re_0, _, _, _, hnormS_re, hnormA_re⟩ := hreac β hβ_re
  obtain ⟨ha_pk, Pr_pk, R_pk, _, lamS_pk, lamA_pk, hPE_pk, hPμ_pk, hPF_pk, _, _, HR_pk,
    hlamS_pk_ex, _, _, hSs_pk, hks_pk, hdistS_pk, honlyS_pk,
    hlamA_pk_ex, habsA_pk, _, hSa_pk, hka_pk, honlyA_pk, _, _, _, honly2_pk⟩ := hpk β hβ_pk
  obtain ⟨ha_d, Pr_d, δ_d, _, _, _, φ_amp_dom, hδ_d, hPE_d, hPμ_d, hPF_d,
    hOp_d_cd, hOp_d_hd, _, _, _, _, _, _, hactA_cd, hφdom_cd, hφdom_spec⟩ := hdom β hβ_dom
  obtain ⟨-, hla, -, -, -, -, hμpos, -, -⟩ := hcore β hβ_core ν hνI
  obtain ⟨_, _, _, _, hf_pos, _, _, _, hvel, _, _, _, _, hER_eval⟩ := hasm β hβ_asm_lt.le
  have ha_need : max A₀ 800 ≤ (mZero K K' β ν).2.2.2.1 :=
    ((Real.le_log_iff_exp_le hβ_pos).mpr hβ_exp).trans hla
  have hA0_a : A₀ ≤ (mZero K K' β ν).2.2.2.1 := (le_max_left _ _).trans ha_need
  have ha1 : 1 ≤ (mZero K K' β ν).2.2.2.1 + 1 := by linarith only [ha800]
  have hμ0 : 0 < Pr.μ := by rw [hPμ]; exact hμpos
  -- Align operators across `Pr, P', Pr_re, Pr_pk, Pr_d`
  have hop_P' : ∀ U : (ouDomain ha).prod (ouDomain ha),
      coupledOp ha hν1 hν2.le P'.Vm P'.Bm (P'.Cm hν0) (P'.Rm hν0) U =
      coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) U := fun U =>
    CentralSp.coupledOp_eq_of_eq_EFmu ha hν1 hν2.le (hD.hPE.trans hPE.symm)
      (fun x => (hD.hPF x).trans (hPF x).symm) (hD.hPμ.trans hPμ.symm) U
  have hop_re : ∀ U : (ouDomain ha).prod (ouDomain ha),
      coupledOp ha hν1 hν2.le Pr_re.Vm Pr_re.Bm (Pr_re.Cm hν0) (Pr_re.Rm hν0) U =
      coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) U := fun U =>
    CentralSp.coupledOp_eq_of_eq_EFmu ha hν1 hν2.le (hPE_re.trans hPE.symm)
      (fun x => (hPF_re x).trans (hPF x).symm) (hPμ_re.trans hPμ.symm) U
  have hop_pk : ∀ U : (ouDomain ha).prod (ouDomain ha),
      coupledOp ha hν1 hν2.le Pr_pk.Vm Pr_pk.Bm (Pr_pk.Cm hν0) (Pr_pk.Rm hν0) U =
      coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) U := fun U =>
    CentralSp.coupledOp_eq_of_eq_EFmu ha hν1 hν2.le (hPE_pk.trans hPE.symm)
      (fun x => (hPF_pk x).trans (hPF x).symm) (hPμ_pk.trans hPμ.symm) U
  have hop_d : ∀ U : (ouDomain ha).prod (ouDomain ha),
      coupledOp ha hν1 hν2.le Pr_d.Vm Pr_d.Bm (Pr_d.Cm hν0) (Pr_d.Rm hν0) U =
      coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) U := fun U =>
    CentralSp.coupledOp_eq_of_eq_EFmu ha hν1 hν2.le (hPE_d.trans hPE.symm)
      (fun x => (hPF_d x).trans (hPF x).symm) (hPμ_d.trans hPμ.symm) U
  -- Align `(lamA', φ', ψ') = (lamA, φA, ψA)` via `CentralSp.amp_row_align`
  set ra : ℝ := 2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2)
  have hra0 : 0 < ra := lt_of_le_of_lt (abs_nonneg _) hlamA_lt
  have hSa : sphere (0 : ℂ) ra ⊆ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) := by
    intro z hz U hU
    exact hSa_pk hz U (by change coupledOp ha hν1 hν2.le Pr_pk.Vm _ _ _ U = _; rw [hop_pk]; exact hU)
  obtain ⟨hlamA'_eq, hφ'_eq, hψ'_eq⟩ :=
    CentralSp.amp_row_align ha hν1 hν2.le HR hra0 hSa hφA_eig hφA0 hlamA_lt hψAP
      (fun w z hne heig hz => honlyA' w z hne (by rw [hop_P']; exact heig) hz)
      (by rw [← hop_P']; exact hD.hφe) hD.hφ0 hD.hψ1
      (fun U => by rw [← hop_P']; exact hD.hψe U)
  -- Align `lamS = actualLamS`, `lamA = actualLamA`, `φA_re = φA`, and `φS = t • φS_re` (`‖t‖ = 1`)
  have hφS_ne : (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hφS_norm; exact zero_ne_one hφS_norm
  have hφS_re_ne : (φS_re : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hφS_re_norm; exact zero_ne_one hφS_re_norm
  have hφA_ne : (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 := by
    intro h0; have := hφA0; rw [h0, Prod.fst_zero, CentralSp.ouRep_zero ha le_rfl] at this; exact zero_ne_one this
  have hφA_re_ne : (φA_re : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 := by
    intro h0; have := hφA_re_0; rw [h0, Prod.fst_zero, CentralSp.ouRep_zero ha le_rfl] at this; exact zero_ne_one this
  have hlamA_eq_pk : lamA = lamA_pk :=
    Complex.ofReal_injective (honlyA_pk φA (lamA : ℂ) hφA_ne (by rw [hop_pk]; exact hφA_eig)
      (by rwa [Complex.norm_real, Real.norm_eq_abs]))
  have hlamA_re_eq_pk : lamA_re = lamA_pk :=
    Complex.ofReal_injective (honlyA_pk φA_re (lamA_re : ℂ) hφA_re_ne
      (by rw [hop_pk, ← hop_re]; exact hφA_re_eig)
      (by rwa [Complex.norm_real, Real.norm_eq_abs]))
  have hlamA_pos : 0 < lamA := by linarith only [hlamA'_eq, hlamA'_pos]
  have hlamS_eq_pk : lamS = lamS_pk := by
    have hlt : ‖(lamS : ℂ)‖ < 1 / 32 * (mZero K K' β ν).2.2.2.1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; linarith only [hlamS_le1, ha800]
    rcases honly2_pk φS (lamS : ℂ) hφS_ne (by rw [hop_pk]; exact hφS_eig) hlt with h | h
    · exact Complex.ofReal_injective h
    · exfalso; have := Complex.ofReal_injective h; linarith only [this, hlamS_neg, hlamA_eq_pk, hlamA_pos]
  have hlamS_re_eq_pk : lamS_re = lamS_pk := by
    have hlt : ‖(lamS_re : ℂ)‖ < 1 / 32 * (mZero K K' β ν).2.2.2.1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; linarith only [hlamS_re_le1, ha800]
    rcases honly2_pk φS_re (lamS_re : ℂ) hφS_re_ne (by rw [hop_pk, ← hop_re]; exact hφS_re_eig) hlt with h | h
    · exact Complex.ofReal_injective h
    · exfalso; have := Complex.ofReal_injective h; linarith only [this, hlamS_re_neg, hlamA_eq_pk, hlamA_pos]
  have hactS : lamS = actualLamS K K' ν β :=
    ((actualLamS_eq hν1 hν2.le hPE_pk hPμ_pk hPF_pk hlamS_pk_ex hdistS_pk honlyS_pk).trans
      hlamS_eq_pk.symm).symm
  have hactA : lamA = actualLamA K K' ν N₀ β :=
    ((actualLamA_eq hν1 hν2.le hPE_pk hPμ_pk hPF_pk hlamA_pk_ex habsA_pk honlyA_pk).trans
      hlamA_eq_pk.symm).symm
  -- Rank-1 alignment of `φA_re = φA` and `φS = t • φS_re` (`‖t‖ = 1`) via helper lemmas
  have hφA_re_eq : (φA_re : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = φA :=
    ampparamv4_ampCol_unique ha_pk hν1 hν2 HR_pk hra0 hSa_pk hka_pk
      (by rw [hop_pk, ← hop_re]; exact hφA_re_eig) (by rw [hop_pk]; exact hφA_eig)
      hφA_re_0 hφA0 hlamA_re_lt hlamA_lt
  have hφS_scale : ∃ t : ℂ, ‖t‖ = 1 ∧
      (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = t • φS_re.1 :=
    ampparamv4_weakCol_scale ha_pk hν1 hν2 HR_pk (lt_of_le_of_lt dist_nonneg hdistS_pk)
      hSs_pk hks_pk (by rw [hop_pk]; exact hφS_eig) (by rw [hop_pk, ← hop_re]; exact hφS_re_eig)
      hφS_norm hφS_re_norm (by rw [hlamS_eq_pk]; exact hdistS_pk)
      (by rw [hlamS_re_eq_pk]; exact hdistS_pk)
  -- Part A: Dilation pairing bound for `ψA` on `φS` and `φA` via `CentralSp.amp_drift_pairing_at`!
  have hrep_ψA : ∀ g, ψA g = inner ℂ (wu' : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) g.1 +
      inner ℂ (wv' : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) g.2 := fun g => by
    rw [← hψ'_eq]; exact hD.hrep g
  obtain ⟨hPs_xc_a, _, _, _, hPs_mu⟩ := hA₀ _ hA0_a Ps hDir.hPa.1 hDir.hPa.2
  obtain ⟨hPd_xc_a', _, _, _, _⟩ := hA₀ _ hA0_a Pd Hpd.hPa.1 Hpd.hPa.2
  have hPd_big : 160801 ≤ Pd := P_large Hpd.ha Hpd.hPa.1
  have hPd_xc_a : (mZero K K' β ν).2.2.2.1 * (200 * log Pd + 4) ≤ Pd :=
    hPd_xc_a'.trans (by nlinarith only [hν2, hPd_big])
  have hp130 : ((mZero K K' β ν).2.2.2.1 + 1) ^ 130 ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ 260 :=
    pow_le_pow_right₀ ha1 (by norm_num)
  have hJu_cold' : ∀ x ∈ Icc 0 (stripX Pd (-(100 * log Pd))),
      gw (mZero K K' β ν).2.2.2.1 x *
        |(ouRep ha (wu' : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re -
          (ouRep ha (wu' : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) 0).re *
            (asmF K K' β ν (mZero K K' β ν) x / asmF K K' β ν (mZero K K' β ν) 0) /
            hRat (mZero K K' β ν).2.2.2.1 ν x| ≤
        Kp * ((mZero K K' β ν).2.2.2.1 + 1) ^ 260 * Pr.μ := fun x hx => by
    rw [hPμ]
    exact (hJu_cold x hx).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp130 hKp0) hμpos.le)
  have h3cube : (3 : ℝ) ^ ((2 : ℝ) + 1) = 27 := by
    rw [show (2 : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have hPdrS := CentralSp.amp_drift_pairing_at
    (N_c := Kp * ((mZero K K' β ν).2.2.2.1 + 1) ^ 65)
    (N_J := Kp * ((mZero K K' β ν).2.2.2.1 + 1) ^ 260)
    (N_tv := C_tv2 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 28)
    (N_nat := C_nat * ((mZero K K' β ν).2.2.2.1 + 1) ^ 35)
    (N_hot := 27 * C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22)
    (N_v := C_v1 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 29)
    ha ha800 hν1 hν2 hDir Hpd.hm1.2 hPd_big hPd_xc_a hPs_xc_a hPs_mu hμ0
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (xi_minus_facts hDir).1 (xi_minus_le_one hDir).1
    (xi_minus_facts Hpd).1 (xi_minus_le_one Hpd).1 hxh1 hxh2
    ψA wu' wv' hrep_ψA hD.hwu hD.hwv rfl ⟨hc_pos.le, hc_hi⟩
    hJu_cold' (fun x hx => by rw [hPμ]; exact hJu_hot x hx)
    (fun x hx => by rw [hPμ]; exact hwv_cold x hx)
    (fun x hx => by rw [hPμ]; exact hwv_hot x hx)
    φS hS_nat hS_tv2
    ⟨hS_hotu'.1, by rw [← h3cube]; exact hS_hotu'.2⟩ hS_tvv
  have hPdrA := CentralSp.amp_drift_pairing_at
    (N_c := Kp * ((mZero K K' β ν).2.2.2.1 + 1) ^ 65)
    (N_J := Kp * ((mZero K K' β ν).2.2.2.1 + 1) ^ 260)
    (N_tv := C_tv2 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 28)
    (N_nat := C_nat * ((mZero K K' β ν).2.2.2.1 + 1) ^ 35)
    (N_hot := 27 * C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22)
    (N_v := C_v1 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 29)
    ha ha800 hν1 hν2 hDir Hpd.hm1.2 hPd_big hPd_xc_a hPs_xc_a hPs_mu hμ0
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (xi_minus_facts hDir).1 (xi_minus_le_one hDir).1
    (xi_minus_facts Hpd).1 (xi_minus_le_one Hpd).1 hxh1 hxh2
    ψA wu' wv' hrep_ψA hD.hwu hD.hwv rfl ⟨hc_pos.le, hc_hi⟩
    hJu_cold' (fun x hx => by rw [hPμ]; exact hJu_hot x hx)
    (fun x hx => by rw [hPμ]; exact hwv_cold x hx)
    (fun x hx => by rw [hPμ]; exact hwv_hot x hx)
    φA hA_nat hA_tv2
    ⟨hA_hotu'.1, by rw [← h3cube]; exact hA_hotu'.2⟩ hA_tvv
  -- Collapse the `amp_drift_pairing_at` polynomial bound to `C_dr * (a + 1)^291`
  have hBdr_le := amp_drift_poly_collapse ha hKp0 hCnat0 hCtv20 hCh0 hCv10
  have hdrS_bd : ‖ψA (dom0Dil ha (dom0OfDom ha φS))‖ ≤
      C_dr * ((mZero K K' β ν).2.2.2.1 + 1) ^ 291 * Pr.μ :=
    hPdrS.2.2.2.trans (mul_le_mul_of_nonneg_right hBdr_le hμ0.le)
  have hdrA_bd : ‖ψA (dom0Dil ha (dom0OfDom ha φA))‖ ≤
      C_dr * ((mZero K K' β ν).2.2.2.1 + 1) ^ 291 * Pr.μ :=
    hPdrA.2.2.2.trans (mul_le_mul_of_nonneg_right hBdr_le hμ0.le)
  -- Part B: Burning-row bound from `ActualB29.amp_burning_family`
  obtain ⟨hint_burn, hbd_burn⟩ := hburn β hβ_burn ha' P' lamA' φ' ψ' wu' wv' hD hψ'n hlamA'b
  have hnum_of : ∀ (φ : (ouDomain ha).prod (ouDomain ha))
      (Bφ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)),
      ‖(φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ≤
        max KN 1 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 2 →
      ‖ψA (dom0Dil ha (dom0OfDom ha φ))‖ ≤ C_dr * ((mZero K K' β ν).2.2.2.1 + 1) ^ 291 * Pr.μ →
      (Bφ : ℝ → ℂ) =ᵐ[ouMeasure (mZero K K' β ν).2.2.2.1]
        reactionDerivFactor K K' ν β
          (ouRep ha (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1)
          (ouRep ha (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2) →
      ‖Bφ‖ ≤ C_R * ((mZero K K' β ν).2.2.2.1 + 1) ^ 26 →
      ‖ψA (β • physOpDomDeriv K K' ν ha β (dom0OfDom ha φ))‖ ≤
        C_num * ((mZero K K' β ν).2.2.2.1 + 1) ^ k_num * Pr.μ :=
    fun φ Bφ hφn hdrB hBφ_ae hBn =>
      ampparamv4_lambda_num_at ha hν0 hμ0.le hKN0 (by positivity) hCR0 hβ_asm_lt hE_cd hR_cd
        (fun t ht ξ => ((hasm t ht).2.2.2.2.2.2.2.2.2.2.2.2.2 ξ).1)
        (fun t ht ξ => ((hasm t ht).2.2.2.2.2.2.2.2.2.2.2.2.2 ξ).2)
        hf_pos (fun ξ hξ => ((hFW_pt ξ hξ).2.contDiffAt
          (Filter.mem_of_superset (Ioi_mem_nhds hβ_asm_lt) Ioi_subset_Ici_self)).differentiableAt one_ne_zero)
        (abs_le.mpr ⟨by linarith only [hvel.1], hvel.2.1⟩)
        (by rw [hPμ]; exact hvel.2.2.1)
        (fun x hx => by rw [hD.hPE]; unfold profE ProfileC1.refE ProfileC1.refW; rw [max_eq_left hx.le])
        hD.hwu hD.hwv hrep_ψA (by rw [← hψ'_eq]; exact hψ'n) hint_burn
        (by rw [hPμ]; exact hbd_burn) φ Bφ hφn hdrB hBφ_ae hBn
  -- Apply `hnum_of` to `φS` and `φA`!
  obtain ⟨tS, hntS, hφS_eq_t⟩ := hφS_scale
  have hBφS_ae : ((tS • hmemS_re.toLp _ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) : ℝ → ℂ) =ᵐ[ouMeasure (mZero K K' β ν).2.2.2.1]
      reactionDerivFactor K K' ν β
        (ouRep ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1)
        (ouRep ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2) := by
    filter_upwards [Lp.coeFn_smul tS (hmemS_re.toLp _), hmemS_re.coeFn_toLp,
      ae_ouMeasure_of_pos (b := (mZero K K' β ν).2.2.2.1) fun x hx => hx] with x hsm hlp hpos
    rw [hsm, Pi.smul_apply, hlp, smul_eq_mul]
    have h1 : ouRep ha φS.1.1 x = tS * ouRep ha φS_re.1.1 x := by
      have hfm := mem_formDomain_of_ouDomain ha ⟨φS_re.1.1, (Submodule.mem_prod.mp φS_re.2).1⟩
      rw [hφS_eq_t, Prod.smul_fst, ouRep_smul_of_mem ha tS hfm (smul_mem_formDomain ha tS hfm) hpos.le]
    have h2 : ouRep ha φS.1.2 x = tS * ouRep ha φS_re.1.2 x := by
      have hfm := mem_formDomain_of_ouDomain ha ⟨φS_re.1.2, (Submodule.mem_prod.mp φS_re.2).2⟩
      rw [hφS_eq_t, Prod.smul_snd, ouRep_smul_of_mem ha tS hfm (smul_mem_formDomain ha tS hfm) hpos.le]
    unfold reactionDerivFactor; rw [h1, h2]; ring
  have hBφA_ae : ((hmemA_re.toLp _ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) : ℝ → ℂ) =ᵐ[ouMeasure (mZero K K' β ν).2.2.2.1]
      reactionDerivFactor K K' ν β
        (ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1)
        (ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2) := by
    simpa only [hφA_re_eq] using hmemA_re.coeFn_toLp
  have hφS_nle : ‖(φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ≤
      max KN 1 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 2 := by
    rw [hφS_norm]
    exact one_le_mul_of_one_le_of_one_le (le_max_right KN 1) (one_le_pow₀ ha1)
  have hφA_nle : ‖(φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ≤
      max KN 1 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 2 := by
    rw [← hφ'_eq]
    exact hφ'n.trans (mul_le_mul_of_nonneg_right (le_max_left KN 1) (sq_nonneg _))
  have hnumS := hnum_of φS (tS • hmemS_re.toLp _) hφS_nle hdrS_bd hBφS_ae
    (by rw [norm_smul, hntS, one_mul]; exact hnormS_re)
  have hnumA := hnum_of φA (hmemA_re.toLp _) hφA_nle hdrA_bd hBφA_ae hnormA_re
  -- Part C: Hellmann–Feynman differentiation of `L_dom t (φ_amp_dom t) = actualLamA t • dom0Incl (φ_amp_dom t)` at `t = β`!
  have hβ_mem : β ∈ ball β δ_d := Metric.mem_ball_self hδ_d
  have hnhds_d : ball β δ_d ∈ 𝓝 β := isOpen_ball.mem_nhds hβ_mem
  have hd_lamA : HasDerivAt (actualLamA K K' ν N₀) (deriv (actualLamA K K' ν N₀) β) β :=
    ((hactA_cd.contDiffAt hnhds_d).differentiableAt one_ne_zero).hasDerivAt
  have hd_φ : HasDerivAt φ_amp_dom (deriv φ_amp_dom β) β :=
    ((hφdom_cd.contDiffAt hnhds_d).differentiableAt one_ne_zero).hasDerivAt
  have hd_L : HasDerivAt (physOpDom K K' β ha_d hν1 hν2.le Pr_d.Vm Pr_d.Bm (Pr_d.Cm hν0) (Pr_d.Rm hν0))
      (physOpDomDeriv K K' ν ha_d β) β := hOp_d_hd β hβ_mem
  have hd_lhs : HasDerivAt (fun t => physOpDom K K' β ha_d hν1 hν2.le Pr_d.Vm Pr_d.Bm
      (Pr_d.Cm hν0) (Pr_d.Rm hν0) t (φ_amp_dom t))
      (physOpDomDeriv K K' ν ha_d β (φ_amp_dom β) +
        physOpDom K K' β ha_d hν1 hν2.le Pr_d.Vm Pr_d.Bm (Pr_d.Cm hν0) (Pr_d.Rm hν0) β
          (deriv φ_amp_dom β)) β :=
    hasDerivAt_clm_apply_clm hd_L hd_φ
  have hd_rhs : HasDerivAt (fun t => (actualLamA K K' ν N₀ t : ℂ) • dom0Incl ha_d (φ_amp_dom t))
      (((deriv (actualLamA K K' ν N₀) β : ℝ) : ℂ) • dom0Incl ha_d (φ_amp_dom β) +
        (actualLamA K K' ν N₀ β : ℂ) • dom0Incl ha_d (deriv φ_amp_dom β)) β := by
    have hd1 : HasDerivAt (fun t => (actualLamA K K' ν N₀ t : ℂ))
        ((deriv (actualLamA K K' ν N₀) β : ℝ) : ℂ) β :=
      hd_lamA.ofReal_comp
    have hd2 : HasDerivAt (fun t => dom0Incl ha_d (φ_amp_dom t)) (dom0Incl ha_d (deriv φ_amp_dom β)) β :=
      hasDerivAt_clm_map (dom0Incl ha_d) hd_φ
    exact (hd1.smul hd2).congr_deriv (add_comm _ _)
  have hev_eq : (fun t => physOpDom K K' β ha_d hν1 hν2.le Pr_d.Vm Pr_d.Bm (Pr_d.Cm hν0) (Pr_d.Rm hν0)
      t (φ_amp_dom t)) =ᶠ[𝓝 β]
      (fun t => (actualLamA K K' ν N₀ t : ℂ) • dom0Incl ha_d (φ_amp_dom t)) := by
    filter_upwards [hnhds_d] with t ht; exact (hφdom_spec t ht).1
  have hderiv_eq : physOpDomDeriv K K' ν ha_d β (φ_amp_dom β) +
      physOpDom K K' β ha_d hν1 hν2.le Pr_d.Vm Pr_d.Bm (Pr_d.Cm hν0) (Pr_d.Rm hν0) β
        (deriv φ_amp_dom β) =
      ((deriv (actualLamA K K' ν N₀) β : ℝ) : ℂ) • dom0Incl ha_d (φ_amp_dom β) +
        (actualLamA K K' ν N₀ β : ℂ) • dom0Incl ha_d (deriv φ_amp_dom β) :=
    (hd_lhs.congr_of_eventuallyEq hev_eq.symm).unique hd_rhs
  have hφdom_at_β : φ_amp_dom β = dom0OfDom ha_d φA := by
    obtain ⟨hrep1, hrep2⟩ := (hφdom_spec β hβ_mem).2.2 ha' P' lamA' φ' ψ' wu' wv' hD
      (by rw [hlamA'_eq]; exact hlamA_lt)
    apply dom0Incl_injective ha_d
    rw [dom0Incl_dom0OfDom, ← hφ'_eq]
    refine Prod.ext (Lp.ext ?_) (Lp.ext ?_)
    · filter_upwards [(ouRep_spec ha_d (mem_formDomain_of_ouDomain ha_d
          ⟨(dom0Incl ha_d (φ_amp_dom β)).1, (Submodule.mem_prod.mp (dom0ToDom ha_d (φ_amp_dom β)).2).1⟩)).2.1,
        (ouRep_spec ha' (mem_formDomain_of_ouDomain ha' ⟨φ'.1.1, (Submodule.mem_prod.mp φ'.2).1⟩)).2.1,
        ae_ouMeasure_of_pos (b := (mZero K K' β ν).2.2.2.1) fun x hx => hx] with x h1 h2 hpos
      rw [h1, h2, hrep1 x hpos.le]
    · filter_upwards [(ouRep_spec ha_d (mem_formDomain_of_ouDomain ha_d
          ⟨(dom0Incl ha_d (φ_amp_dom β)).2, (Submodule.mem_prod.mp (dom0ToDom ha_d (φ_amp_dom β)).2).2⟩)).2.1,
        (ouRep_spec ha' (mem_formDomain_of_ouDomain ha' ⟨φ'.1.2, (Submodule.mem_prod.mp φ'.2).2⟩)).2.1,
        ae_ouMeasure_of_pos (b := (mZero K K' β ν).2.2.2.1) fun x hx => hx] with x h1 h2 hpos
      rw [h1, h2, hrep2 x hpos.le]
  have hψA_L0 : ∀ w : dom0Submodule ha_d,
      ψA (physOpDom K K' β ha_d hν1 hν2.le Pr_d.Vm Pr_d.Bm (Pr_d.Cm hν0) (Pr_d.Rm hν0) β w) =
        (lamA : ℂ) * ψA (dom0Incl ha_d w) := fun w => by
    rw [physOpDom_apply_eq_driftFamily]
    have hdrift0 : driftFamily ha_d hν1 hν2.le Pr_d.Vm Pr_d.Bm (Pr_d.Cm hν0) (Pr_d.Rm hν0)
        (ProfileC1.refA K K' ν) (physMultPert K K' ν β ha_d) β (dom0ToDom ha_d w) =
        coupledOp ha_d hν1 hν2.le Pr_d.Vm Pr_d.Bm (Pr_d.Cm hν0) (Pr_d.Rm hν0) (dom0ToDom ha_d w) := by
      simp [driftFamily, ProfileC1.refA, physMultPert_self]; rfl
    rw [hdrift0, hop_d, ← hop_P', ← hψ'_eq, ← hlamA'_eq]
    exact hD.hψe (dom0ToDom ha_d w)
  have hHF_raw : ((deriv (actualLamA K K' ν N₀) β : ℝ) : ℂ) =
      ψA (physOpDomDeriv K K' ν ha β (dom0OfDom ha φA)) := by
    have h1 := congrArg ψA hderiv_eq
    rw [map_add, map_add, map_smul, map_smul, hψA_L0, hφdom_at_β, dom0Incl_dom0OfDom, hψA1,
      ← hactA, smul_eq_mul, smul_eq_mul, mul_one] at h1
    linear_combination -h1
  have hHF : ((β * deriv (actualLamA K K' ν N₀) β : ℝ) : ℂ) =
      ψA (β • physOpDomDeriv K K' ν ha β (dom0OfDom ha φA)) := by
    rw [ψA.map_smul_of_tower, ← hHF_raw, Complex.real_smul, Complex.ofReal_mul]
  have hlam_bd : |β * deriv (actualLamA K K' ν N₀) β| ≤
      C_num * ((mZero K K' β ν).2.2.2.1 + 1) ^ k_num * Pr.μ := by
    have h1 := congrArg norm hHF
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    rw [h1]; exact hnumA
  exact ⟨ha, Pr, lamS, lamA, φS, φA, ψA, hPE, hPμ, hPF, hφS_eig, hφS_norm, hφS_star,
    hφA_eig, hφA0, hφA_star, hψA1, hactS, hactA, hnumS, hnumA, hd_lamA.differentiableAt, hHF, hlam_bd⟩

end AmpParamLambda

end ThermoBlowup.Wave2
