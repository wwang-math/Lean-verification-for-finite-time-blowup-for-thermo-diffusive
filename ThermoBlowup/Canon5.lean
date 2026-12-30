/-
Copyright (c) 2026. All rights reserved.

# Track R — Pin Modes, Geometric Pairing `b`, Gram Matrix `G`, and Row `σ` (`Canon5.lean`)

Proves the rigid Rule-5 canonical versions of Items 6 and 7 of `TRACK_R_rigid_statements.md`
for the named objects in `ThermoBlowup.Canon`:

- **Named adjoint-dilation rows**: `Canon.psiSD`, `Canon.psiAD`, and `Canon.sigmaD` on `H2 a₀`
  representing `ψ_s ∘ D`, `ψ_amp ∘ D`, and `σ(β₀) ∘ D` via `DstarOp` on the canonical Riesz
  representers `Canon.psiSU/V`, `Canon.psiAU/V`, with exact adjoint identities and bounds.
- **Item 6 (`pinmodesv4_theorem_canon`)**: local strip derivative bounds `sup_{I_K} |φ̇_i| ≤ N_K(a)`
  and `(pinmodesv4:c)` for `Canon.phiSdom`, `Canon.phiAdom`, `Canon.pinDom`, and `Canon.cDom`.
- **Item 7a (`pinmodesv4_b_canon`)**: exact two-fraction identity on `ball β₀ δ`, `C¹` regularity,
  exact physical derivative formula, real-valuedness at `β₀`, and `(pinmodesv4:bbound)` for the
  literal named pairing `Canon.bDom`.
- **Item 7b (`pinmodesv4_gram_canon`)**: exact Gram pairing, invertibility `|δ| ≥ 1/2`, `G * G⁻¹ = I`,
  differentiability, exact `β₀ ∂_β` dot identities, and `(pinmodesv4:grambound)` for
  `Canon.bDomRe`, `Canon.cDomRe`, `Canon.gramDeltaDomRe`, `Canon.gramMatDomRe`, `Canon.gramMatInvDomRe`
  (reusing `Wave2.pinmodesv4_gram_abstract` as the algebra lemma).
- **Item 7c (`pinmodesv4_sigma_canon`)**: rank-two decomposition `Canon.sigmaDom = c_s ψ_s + c_a ℓ_a`
  on `ball β₀ δ`, exact `β₀ ∂_β` derivative formula, bounded dilation extension `Canon.sigmaD`, and
  `(pinmodesv4:sigmabound)`.

Every existential binder in every headline theorem is strictly a constant (`ℝ`/`ℕ`), a proof, or
the local ball radius `δ : ℝ`.
-/
import ThermoBlowup.Canon4b
import ThermoBlowup.Wave2_W14
import ThermoBlowup.Wave2_W15

open Real Set Filter Topology MeasureTheory Metric
open scoped ComplexConjugate BoundedContinuousFunction

namespace ThermoBlowup.Canon

open Wave2

/-! ### Section 1: Named Adjoint-Dilation Rows & Algebraic/Classical Helpers -/

section Helpers

variable {K K' : ℝ → ℝ → ℝ}

/-- Bounded dual row representing `Canon.psiS ∘ D` (`D = -dilOp`) on `ouDomain ha₀ × ouDomain ha₀`,
built via `DstarOp` on the canonical Riesz representers `Canon.psiSU`, `Canon.psiSV`. -/
noncomputable def psiSD (K K' : ℝ → ℝ → ℝ) (ν β₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) : H2 (Canon.a K K' ν β₀) →L[ℂ] ℂ := by
  classical
  exact if h : Canon.psiSU K K' ν β₀ hν1 hν2 ha₀ ∈ ouDomain ha₀ ∧
      Canon.psiSV K K' ν β₀ hν1 hν2 ha₀ ∈ ouDomain ha₀ then
    (innerSL ℂ (DstarOp ha₀ ⟨Canon.psiSU K K' ν β₀ hν1 hν2 ha₀, h.1⟩)).comp
        (ContinuousLinearMap.fst ℂ (Lp ℂ 2 (ouMeasure (Canon.a K K' ν β₀)))
          (Lp ℂ 2 (ouMeasure (Canon.a K K' ν β₀)))) +
      (innerSL ℂ (DstarOp ha₀ ⟨Canon.psiSV K K' ν β₀ hν1 hν2 ha₀, h.2⟩)).comp
        (ContinuousLinearMap.snd ℂ (Lp ℂ 2 (ouMeasure (Canon.a K K' ν β₀)))
          (Lp ℂ 2 (ouMeasure (Canon.a K K' ν β₀))))
  else 0

/-- Bounded dual row representing `Canon.psiA ∘ D` (`D = -dilOp`) on `ouDomain ha₀ × ouDomain ha₀`,
built via `DstarOp` on the canonical Riesz representers `Canon.psiAU`, `Canon.psiAV`. -/
noncomputable def psiAD (K K' : ℝ → ℝ → ℝ) (ν β₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) : H2 (Canon.a K K' ν β₀) →L[ℂ] ℂ := by
  classical
  exact if h : Canon.psiAU K K' ν β₀ hν1 hν2 ha₀ ∈ ouDomain ha₀ ∧
      Canon.psiAV K K' ν β₀ hν1 hν2 ha₀ ∈ ouDomain ha₀ then
    (innerSL ℂ (DstarOp ha₀ ⟨Canon.psiAU K K' ν β₀ hν1 hν2 ha₀, h.1⟩)).comp
        (ContinuousLinearMap.fst ℂ (Lp ℂ 2 (ouMeasure (Canon.a K K' ν β₀)))
          (Lp ℂ 2 (ouMeasure (Canon.a K K' ν β₀)))) +
      (innerSL ℂ (DstarOp ha₀ ⟨Canon.psiAV K K' ν β₀ hν1 hν2 ha₀, h.2⟩)).comp
        (ContinuousLinearMap.snd ℂ (Lp ℂ 2 (ouMeasure (Canon.a K K' ν β₀)))
          (Lp ℂ 2 (ouMeasure (Canon.a K K' ν β₀))))
  else 0

/-- Named bounded extension `σ_D = c_s(β₀) • psiSD + c_amp(β₀) • psiAD` representing
`Canon.sigmaDom ... β₀ ∘ D` on `ouDomain ha₀ × ouDomain ha₀`. -/
noncomputable def sigmaD (K K' : ℝ → ℝ → ℝ) (ω : ℝ → ℝ) (ν N₀ β₀ : ℝ)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (ha₀ : 0 < Canon.a K K' ν β₀) :
    H2 (Canon.a K K' ν β₀) →L[ℂ] ℂ :=
  Canon.cDom K K' ω ν N₀ β₀ hν1 hν2 ha₀ β₀ 0 • Canon.psiSD K K' ν β₀ hν1 hν2 ha₀ +
    Canon.cDom K K' ω ν N₀ β₀ hν1 hν2 ha₀ β₀ 1 • Canon.psiAD K K' ν β₀ hν1 hν2 ha₀

lemma inner_neg_dilOp_eq_Dstar {a : ℝ} (ha : 0 < a) (w u : ouDomain ha) :
    inner ℂ (w : Lp ℂ 2 (ouMeasure a)) (-dilOp ha u) =
      inner ℂ (DstarOp ha w) (u : Lp ℂ 2 (ouMeasure a)) := by
  have h := congrArg conj (DstarOp_adjoint ha u w)
  simpa only [inner_conj_symm] using h

lemma psiSD_apply_neg_dil {ν β₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀)
    (hSU : Canon.psiSU K K' ν β₀ hν1 hν2 ha₀ ∈ ouDomain ha₀)
    (hSV : Canon.psiSV K K' ν β₀ hν1 hν2 ha₀ ∈ ouDomain ha₀)
    (U₁ U₂ : ouDomain ha₀) :
    Canon.psiS K K' ν β₀ hν1 hν2 ha₀ (-dilOp ha₀ U₁, -dilOp ha₀ U₂) =
      Canon.psiSD K K' ν β₀ hν1 hν2 ha₀ (U₁.1, U₂.1) := by
  classical
  rw [psiS_riesz_rep, Canon.psiSD]
  split_ifs with h'
  swap; · exact absurd ⟨hSU, hSV⟩ h'
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', innerSL_apply_apply]
  rw [inner_neg_dilOp_eq_Dstar ha₀ ⟨_, h'.1⟩ U₁, inner_neg_dilOp_eq_Dstar ha₀ ⟨_, h'.2⟩ U₂]

lemma psiAD_apply_neg_dil {ν β₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀)
    (hAU : Canon.psiAU K K' ν β₀ hν1 hν2 ha₀ ∈ ouDomain ha₀)
    (hAV : Canon.psiAV K K' ν β₀ hν1 hν2 ha₀ ∈ ouDomain ha₀)
    (U₁ U₂ : ouDomain ha₀) :
    Canon.psiA K K' ν β₀ hν1 hν2 ha₀ (-dilOp ha₀ U₁, -dilOp ha₀ U₂) =
      Canon.psiAD K K' ν β₀ hν1 hν2 ha₀ (U₁.1, U₂.1) := by
  classical
  rw [psiA_riesz_rep, Canon.psiAD]
  split_ifs with h'
  swap; · exact absurd ⟨hAU, hAV⟩ h'
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', innerSL_apply_apply]
  rw [inner_neg_dilOp_eq_Dstar ha₀ ⟨_, h'.1⟩ U₁, inner_neg_dilOp_eq_Dstar ha₀ ⟨_, h'.2⟩ U₂]

lemma psiSD_norm_le {ν β₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀)
    (hSU : Canon.psiSU K K' ν β₀ hν1 hν2 ha₀ ∈ ouDomain ha₀)
    (hSV : Canon.psiSV K K' ν β₀ hν1 hν2 ha₀ ∈ ouDomain ha₀) :
    ‖Canon.psiSD K K' ν β₀ hν1 hν2 ha₀‖ ≤
      ‖DstarOp ha₀ ⟨Canon.psiSU K K' ν β₀ hν1 hν2 ha₀, hSU⟩‖ +
      ‖DstarOp ha₀ ⟨Canon.psiSV K K' ν β₀ hν1 hν2 ha₀, hSV⟩‖ := by
  classical
  rw [Canon.psiSD]
  split_ifs with h'
  swap; · exact absurd ⟨hSU, hSV⟩ h'
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', innerSL_apply_apply]
  have h1 := norm_inner_le_norm (𝕜 := ℂ) (DstarOp ha₀ ⟨Canon.psiSU K K' ν β₀ hν1 hν2 ha₀, hSU⟩) g.1
  have h2 := norm_inner_le_norm (𝕜 := ℂ) (DstarOp ha₀ ⟨Canon.psiSV K K' ν β₀ hν1 hν2 ha₀, hSV⟩) g.2
  have h3 : ‖g.1‖ ≤ ‖g‖ := norm_fst_le g
  have h4 : ‖g.2‖ ≤ ‖g‖ := norm_snd_le g
  refine (norm_add_le _ _).trans ?_
  calc ‖inner ℂ (DstarOp ha₀ ⟨Canon.psiSU K K' ν β₀ hν1 hν2 ha₀, hSU⟩) g.1‖ +
        ‖inner ℂ (DstarOp ha₀ ⟨Canon.psiSV K K' ν β₀ hν1 hν2 ha₀, hSV⟩) g.2‖
      ≤ ‖DstarOp ha₀ ⟨Canon.psiSU K K' ν β₀ hν1 hν2 ha₀, hSU⟩‖ * ‖g‖ +
        ‖DstarOp ha₀ ⟨Canon.psiSV K K' ν β₀ hν1 hν2 ha₀, hSV⟩‖ * ‖g‖ :=
        add_le_add (h1.trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)))
          (h2.trans (mul_le_mul_of_nonneg_left h4 (norm_nonneg _)))
    _ = (‖DstarOp ha₀ ⟨Canon.psiSU K K' ν β₀ hν1 hν2 ha₀, hSU⟩‖ +
        ‖DstarOp ha₀ ⟨Canon.psiSV K K' ν β₀ hν1 hν2 ha₀, hSV⟩‖) * ‖g‖ := by ring

lemma psiAD_norm_le {ν β₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀)
    (hAU : Canon.psiAU K K' ν β₀ hν1 hν2 ha₀ ∈ ouDomain ha₀)
    (hAV : Canon.psiAV K K' ν β₀ hν1 hν2 ha₀ ∈ ouDomain ha₀) :
    ‖Canon.psiAD K K' ν β₀ hν1 hν2 ha₀‖ ≤
      ‖DstarOp ha₀ ⟨Canon.psiAU K K' ν β₀ hν1 hν2 ha₀, hAU⟩‖ +
      ‖DstarOp ha₀ ⟨Canon.psiAV K K' ν β₀ hν1 hν2 ha₀, hAV⟩‖ := by
  classical
  rw [Canon.psiAD]
  split_ifs with h'
  swap; · exact absurd ⟨hAU, hAV⟩ h'
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', innerSL_apply_apply]
  have h1 := norm_inner_le_norm (𝕜 := ℂ) (DstarOp ha₀ ⟨Canon.psiAU K K' ν β₀ hν1 hν2 ha₀, hAU⟩) g.1
  have h2 := norm_inner_le_norm (𝕜 := ℂ) (DstarOp ha₀ ⟨Canon.psiAV K K' ν β₀ hν1 hν2 ha₀, hAV⟩) g.2
  have h3 : ‖g.1‖ ≤ ‖g‖ := norm_fst_le g
  have h4 : ‖g.2‖ ≤ ‖g‖ := norm_snd_le g
  refine (norm_add_le _ _).trans ?_
  calc ‖inner ℂ (DstarOp ha₀ ⟨Canon.psiAU K K' ν β₀ hν1 hν2 ha₀, hAU⟩) g.1‖ +
        ‖inner ℂ (DstarOp ha₀ ⟨Canon.psiAV K K' ν β₀ hν1 hν2 ha₀, hAV⟩) g.2‖
      ≤ ‖DstarOp ha₀ ⟨Canon.psiAU K K' ν β₀ hν1 hν2 ha₀, hAU⟩‖ * ‖g‖ +
        ‖DstarOp ha₀ ⟨Canon.psiAV K K' ν β₀ hν1 hν2 ha₀, hAV⟩‖ * ‖g‖ :=
        add_le_add (h1.trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)))
          (h2.trans (mul_le_mul_of_nonneg_left h4 (norm_nonneg _)))
    _ = (‖DstarOp ha₀ ⟨Canon.psiAU K K' ν β₀ hν1 hν2 ha₀, hAU⟩‖ +
        ‖DstarOp ha₀ ⟨Canon.psiAV K K' ν β₀ hν1 hν2 ha₀, hAV⟩‖) * ‖g‖ := by ring

/-- Differentiating `L_dom t (φ_dom t) = (lam_fn t : ℂ) • dom0Incl (φ_dom t)` at `β` yields
the exact forced equation `(lam_i - L₀) (β • deriv φ_dom β) = β • Ld_dom φ_i - (β * deriv lam_fn β) • φ_i`.
Reused by BOTH `Canon5` (`pinmodesv4:theorem`) and `Canon6` (`centralenvv4:equation`). -/
lemma canon_deriv_eigen_eq {a β δ lam_i : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (L₀ : (ouDomain ha).prod (ouDomain ha) →ₗ[ℂ] H2 a)
    {L_dom : ℝ → dom0Submodule ha →L[ℂ] H2 a}
    {Ld_dom : dom0Submodule ha →L[ℂ] H2 a}
    {φ_dom : ℝ → dom0Submodule ha}
    {lam_fn : ℝ → ℝ}
    {φ_i : (ouDomain ha).prod (ouDomain ha)}
    (hL_hd : HasDerivAt L_dom Ld_dom β)
    (hL_at_β : ∀ w : dom0Submodule ha, L_dom β w = L₀ (dom0ToDom ha w))
    (hφ_cd : ContDiffOn ℝ 1 φ_dom (ball β δ))
    (hlam_cd : ContDiffOn ℝ 1 lam_fn (ball β δ))
    (hφ_at_β : φ_dom β = dom0OfDom ha φ_i)
    (hlam_at : lam_fn β = lam_i)
    (heig_ball : ∀ t ∈ ball β δ, L_dom t (φ_dom t) = (lam_fn t : ℂ) • dom0Incl ha (φ_dom t)) :
    (lam_i : ℂ) • dom0Incl ha (β • deriv φ_dom β) - L₀ (dom0ToDom ha (β • deriv φ_dom β)) =
      β • Ld_dom (dom0OfDom ha φ_i) - ((β * deriv lam_fn β : ℝ) : ℂ) • (φ_i : H2 a) := by
  have hnhds : ball β δ ∈ 𝓝 β := isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)
  have hd_φ : HasDerivAt φ_dom (deriv φ_dom β) β :=
    ((hφ_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hd_lam : HasDerivAt lam_fn (deriv lam_fn β) β :=
    ((hlam_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hd_lhs : HasDerivAt (fun t => L_dom t (φ_dom t))
      (Ld_dom (φ_dom β) + L_dom β (deriv φ_dom β)) β :=
    hasDerivAt_clm_apply_clm hL_hd hd_φ
  have hd_rhs : HasDerivAt (fun t => (lam_fn t : ℂ) • dom0Incl ha (φ_dom t))
      (((deriv lam_fn β : ℝ) : ℂ) • dom0Incl ha (φ_dom β) +
        (lam_fn β : ℂ) • dom0Incl ha (deriv φ_dom β)) β := by
    have h1 := hd_lam.ofReal_comp
    have h2 := hasDerivAt_clm_map (dom0Incl ha) hd_φ
    exact (h1.smul h2).congr_deriv (add_comm _ _)
  have hev : (fun t => L_dom t (φ_dom t)) =ᶠ[𝓝 β]
      (fun t => (lam_fn t : ℂ) • dom0Incl ha (φ_dom t)) := by
    filter_upwards [hnhds] with t ht; exact heig_ball t ht
  have hraw : Ld_dom (dom0OfDom ha φ_i) + L₀ (dom0ToDom ha (deriv φ_dom β)) =
      ((deriv lam_fn β : ℝ) : ℂ) • (φ_i : H2 a) +
        (lam_i : ℂ) • dom0Incl ha (deriv φ_dom β) := by
    have h := (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
    rwa [hφ_at_β, hlam_at, hL_at_β, dom0Incl_dom0OfDom] at h
  have h1 := congrArg (β • ·) hraw
  simp only [smul_add] at h1
  have hLsm : β • L₀ (dom0ToDom ha (deriv φ_dom β)) = L₀ (dom0ToDom ha (β • deriv φ_dom β)) := by
    have hsm : dom0ToDom ha (β • deriv φ_dom β) = (β : ℂ) • dom0ToDom ha (deriv φ_dom β) := by
      apply Subtype.ext
      change dom0Incl ha (β • deriv φ_dom β) = (β : ℂ) • dom0Incl ha (deriv φ_dom β)
      exact ((dom0Incl ha).map_smul_of_tower β _).trans (IsScalarTower.algebraMap_smul ℂ β _).symm
    rw [hsm, map_smul]
    exact (IsScalarTower.algebraMap_smul ℂ β _).symm
  have hR1 : β • ((deriv lam_fn β : ℝ) : ℂ) • (φ_i : H2 a) =
      ((β * deriv lam_fn β : ℝ) : ℂ) • (φ_i : H2 a) := by
    rw [← IsScalarTower.algebraMap_smul ℂ β _, smul_smul]
    congr 1; exact (Complex.ofReal_mul β (deriv lam_fn β)).symm
  have hR2 : β • (lam_i : ℂ) • dom0Incl ha (deriv φ_dom β) =
      (lam_i : ℂ) • dom0Incl ha (β • deriv φ_dom β) := by
    rw [(dom0Incl ha).map_smul_of_tower, smul_comm]
  rw [hLsm, hR1, hR2] at h1
  exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm ((lam_i : ℂ) • _)]; exact h1.symm)

/-- Spectral decomposition of `dom0Incl ha (β • deriv φ_dom β)` using `canon_deriv_eigen_eq`
and `cauchyRes_apply_sub`. -/
lemma canon_deriv_decomp_at {a β δ r₀ lam_i lam_j : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hr₀ : 0 < r₀)
    (L₀ : (ouDomain ha).prod (ouDomain ha) →ₗ[ℂ] H2 a)
    {L_dom : ℝ → dom0Submodule ha →L[ℂ] H2 a}
    {Ld_dom : dom0Submodule ha →L[ℂ] H2 a}
    {φ_dom : ℝ → dom0Submodule ha}
    {lam_fn : ℝ → ℝ}
    {R : ℂ → H2 a →L[ℂ] H2 a}
    {φ_i φ_j : (ouDomain ha).prod (ouDomain ha)}
    {ψ_i ψ_j : H2 a →L[ℂ] ℂ}
    (hL_hd : HasDerivAt L_dom Ld_dom β)
    (hL_at_β : ∀ w : dom0Submodule ha, L_dom β w = L₀ (dom0ToDom ha w))
    (hφ_cd : ContDiffOn ℝ 1 φ_dom (ball β δ))
    (hlam_cd : ContDiffOn ℝ 1 lam_fn (ball β δ))
    (hφ_at_β : φ_dom β = dom0OfDom ha φ_i)
    (hlam_at : lam_fn β = lam_i)
    (heig_ball : ∀ t ∈ ball β δ, L_dom t (φ_dom t) = (lam_fn t : ℂ) • dom0Incl ha (φ_dom t))
    (HR : IsResolventOn L₀ (nonEig L₀) R)
    (hS0 : sphere (0 : ℂ) r₀ ⊆ nonEig L₀)
    (hRc0 : ContinuousOn R (sphere (0 : ℂ) r₀))
    (hlam_in : |lam_i| < r₀)
    (hlam_ne : lam_i ≠ lam_j)
    (hP0_split : ∀ g : H2 a, rieszP R 0 r₀ g = ψ_i g • (φ_i : H2 a) + ψ_j g • (φ_j : H2 a))
    (hφi_eig : L₀ φ_i = (lam_i : ℂ) • (φ_i : H2 a))
    (hψj_eig : ∀ U : (ouDomain ha).prod (ouDomain ha), ψ_j (L₀ U) = (lam_j : ℂ) * ψ_j (U : H2 a))
    (hψj_φi : ψ_j (φ_i : H2 a) = 0) :
    let φdot : H2 a := dom0Incl ha (β • deriv φ_dom β)
    φdot =
      (ψ_i φdot) • (φ_i : H2 a) +
      (ψ_j (β • Ld_dom (dom0OfDom ha φ_i)) / ((lam_i : ℂ) - (lam_j : ℂ))) • (φ_j : H2 a) +
      cauchyRes R 0 r₀ (lam_i : ℂ) (β • Ld_dom (dom0OfDom ha φ_i)) := by
  intro φdot
  have hβ_eq := canon_deriv_eigen_eq ha hδ L₀ hL_hd hL_at_β hφ_cd hlam_cd hφ_at_β hlam_at heig_ball
  have hψj_dot : ψ_j φdot = ψ_j (β • Ld_dom (dom0OfDom ha φ_i)) / ((lam_i : ℂ) - (lam_j : ℂ)) := by
    have h1 := congrArg ψ_j hβ_eq
    rw [map_sub, map_sub, ψ_j.map_smul (lam_i : ℂ), hψj_eig,
      ψ_j.map_smul ((β * deriv lam_fn β : ℝ) : ℂ), hψj_φi, smul_eq_mul, smul_eq_mul,
      mul_zero, sub_zero] at h1
    change (lam_i : ℂ) * ψ_j φdot - (lam_j : ℂ) * ψ_j φdot = ψ_j (β • Ld_dom (dom0OfDom ha φ_i)) at h1
    have hne : ((lam_i : ℂ) - (lam_j : ℂ)) ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_injective.ne hlam_ne)
    rw [eq_div_iff hne]; linear_combination h1
  have hdist : dist (lam_i : ℂ) 0 < r₀ := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hlam_in
  have hQ_dot : φdot - rieszP R 0 r₀ φdot =
      cauchyRes R 0 r₀ (lam_i : ℂ) (β • Ld_dom (dom0OfDom ha φ_i)) := by
    have h1 := congrArg (cauchyRes R 0 r₀ (lam_i : ℂ)) hβ_eq
    have hLHS := cauchyRes_apply_sub HR hr₀ hS0 hRc0 hdist (dom0ToDom ha (β • deriv φ_dom β))
    have hkill := cauchyRes_apply_eigen HR hr₀ hS0 hRc0 hdist hdist φ_i hφi_eig
    change cauchyRes R 0 r₀ (lam_i : ℂ) ((lam_i : ℂ) • φdot - L₀ (dom0ToDom ha (β • deriv φ_dom β))) =
      φdot - rieszP R 0 r₀ φdot at hLHS
    rw [hLHS, map_sub, (cauchyRes R 0 r₀ (lam_i : ℂ)).map_smul ((β * deriv lam_fn β : ℝ) : ℂ),
      hkill, smul_zero, sub_zero] at h1
    exact h1
  dsimp only [φdot] at hQ_dot hψj_dot ⊢
  rw [← hQ_dot, ← hψj_dot, ← hP0_split]
  abel

private lemma ouRep_comb5_bound_canon {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : 0 ≤ x)
    {c₁ c₂ c₃ c₄ : ℂ} {U₁ U₂ U₃ U₄ U₅ : H2 a}
    (h₁ : R10.pairFormDomain ha U₁) (h₂ : R10.pairFormDomain ha U₂)
    (h₃ : R10.pairFormDomain ha U₃) (h₄ : R10.pairFormDomain ha U₄) (h₅ : R10.pairFormDomain ha U₅) :
    let V := c₁ • U₁ + c₂ • U₂ + (c₃ • U₃ + c₄ • U₄ + U₅)
    ‖ouRep ha V.1 x‖ + ‖ouRep ha V.2 x‖ ≤
      ‖c₁‖ * (‖ouRep ha U₁.1 x‖ + ‖ouRep ha U₁.2 x‖) +
      ‖c₂‖ * (‖ouRep ha U₂.1 x‖ + ‖ouRep ha U₂.2 x‖) +
      ‖c₃‖ * (‖ouRep ha U₃.1 x‖ + ‖ouRep ha U₃.2 x‖) +
      ‖c₄‖ * (‖ouRep ha U₄.1 x‖ + ‖ouRep ha U₄.2 x‖) +
      (‖ouRep ha U₅.1 x‖ + ‖ouRep ha U₅.2 x‖) := by
  intro V
  have hs1 := h₁.smul c₁; have hs2 := h₂.smul c₂; have hs3 := h₃.smul c₃; have hs4 := h₄.smul c₄
  have h12 := hs1.add hs2; have h34 := hs3.add hs4; have h345 := h34.add h₅; have hV := h12.add h345
  have hfst : ouRep ha V.1 x =
      c₁ * ouRep ha U₁.1 x + c₂ * ouRep ha U₂.1 x +
        (c₃ * ouRep ha U₃.1 x + c₄ * ouRep ha U₄.1 x + ouRep ha U₅.1 x) := by
    change ouRep ha ((c₁ • U₁ + c₂ • U₂).1 + (c₃ • U₃ + c₄ • U₄ + U₅).1) x = _
    rw [ouRep_add_of_mem ha h12.1 h345.1 hV.1 hx,
      Prod.fst_add (c₁ • U₁) (c₂ • U₂), ouRep_add_of_mem ha hs1.1 hs2.1 h12.1 hx,
      Prod.fst_add (c₃ • U₃ + c₄ • U₄) U₅, ouRep_add_of_mem ha h34.1 h₅.1 h345.1 hx,
      Prod.fst_add (c₃ • U₃) (c₄ • U₄), ouRep_add_of_mem ha hs3.1 hs4.1 h34.1 hx,
      Prod.smul_fst, Prod.smul_fst, Prod.smul_fst, Prod.smul_fst,
      ouRep_smul_of_mem ha c₁ h₁.1 hs1.1 hx, ouRep_smul_of_mem ha c₂ h₂.1 hs2.1 hx,
      ouRep_smul_of_mem ha c₃ h₃.1 hs3.1 hx, ouRep_smul_of_mem ha c₄ h₄.1 hs4.1 hx]
  have hsnd : ouRep ha V.2 x =
      c₁ * ouRep ha U₁.2 x + c₂ * ouRep ha U₂.2 x +
        (c₃ * ouRep ha U₃.2 x + c₄ * ouRep ha U₄.2 x + ouRep ha U₅.2 x) := by
    change ouRep ha ((c₁ • U₁ + c₂ • U₂).2 + (c₃ • U₃ + c₄ • U₄ + U₅).2) x = _
    rw [ouRep_add_of_mem ha h12.2 h345.2 hV.2 hx,
      Prod.snd_add (c₁ • U₁) (c₂ • U₂), ouRep_add_of_mem ha hs1.2 hs2.2 h12.2 hx,
      Prod.snd_add (c₃ • U₃ + c₄ • U₄) U₅, ouRep_add_of_mem ha h34.2 h₅.2 h345.2 hx,
      Prod.snd_add (c₃ • U₃) (c₄ • U₄), ouRep_add_of_mem ha hs3.2 hs4.2 h34.2 hx,
      Prod.smul_snd, Prod.smul_snd, Prod.smul_snd, Prod.smul_snd,
      ouRep_smul_of_mem ha c₁ h₁.2 hs1.2 hx, ouRep_smul_of_mem ha c₂ h₂.2 hs2.2 hx,
      ouRep_smul_of_mem ha c₃ h₃.2 hs3.2 hx, ouRep_smul_of_mem ha c₄ h₄.2 hs4.2 hx]
  have hb1 : ‖ouRep ha V.1 x‖ ≤ ‖c₁‖ * ‖ouRep ha U₁.1 x‖ + ‖c₂‖ * ‖ouRep ha U₂.1 x‖ +
      ‖c₃‖ * ‖ouRep ha U₃.1 x‖ + ‖c₄‖ * ‖ouRep ha U₄.1 x‖ + ‖ouRep ha U₅.1 x‖ := by
    rw [hfst]
    have t1 := norm_add_le (c₁ * ouRep ha U₁.1 x + c₂ * ouRep ha U₂.1 x)
      (c₃ * ouRep ha U₃.1 x + c₄ * ouRep ha U₄.1 x + ouRep ha U₅.1 x)
    have t2 := norm_add_le (c₁ * ouRep ha U₁.1 x) (c₂ * ouRep ha U₂.1 x)
    have t3 := norm_add_le (c₃ * ouRep ha U₃.1 x + c₄ * ouRep ha U₄.1 x) (ouRep ha U₅.1 x)
    have t4 := norm_add_le (c₃ * ouRep ha U₃.1 x) (c₄ * ouRep ha U₄.1 x)
    simp only [norm_mul] at t2 t4
    linarith only [t1, t2, t3, t4]
  have hb2 : ‖ouRep ha V.2 x‖ ≤ ‖c₁‖ * ‖ouRep ha U₁.2 x‖ + ‖c₂‖ * ‖ouRep ha U₂.2 x‖ +
      ‖c₃‖ * ‖ouRep ha U₃.2 x‖ + ‖c₄‖ * ‖ouRep ha U₄.2 x‖ + ‖ouRep ha U₅.2 x‖ := by
    rw [hsnd]
    have t1 := norm_add_le (c₁ * ouRep ha U₁.2 x + c₂ * ouRep ha U₂.2 x)
      (c₃ * ouRep ha U₃.2 x + c₄ * ouRep ha U₄.2 x + ouRep ha U₅.2 x)
    have t2 := norm_add_le (c₁ * ouRep ha U₁.2 x) (c₂ * ouRep ha U₂.2 x)
    have t3 := norm_add_le (c₃ * ouRep ha U₃.2 x + c₄ * ouRep ha U₄.2 x) (ouRep ha U₅.2 x)
    have t4 := norm_add_le (c₃ * ouRep ha U₃.2 x) (c₄ * ouRep ha U₄.2 x)
    simp only [norm_mul] at t2 t4
    linarith only [t1, t2, t3, t4]
  linarith only [hb1, hb2]

private lemma obsStrip_inclusions_canon {Ps P_b M : ℝ}
    (hPs16 : 16 ≤ Ps) (hPb16 : 16 ≤ P_b) (hM1 : 1 ≤ M)
    (hlogPs4 : 4 ≤ Real.log Ps) (hlogPb4 : 4 ≤ Real.log P_b)
    (hrat : |Ps / P_b - 1| ≤ 1 / (8 * (M + 1))) :
    R10.obsStrip Ps M ⊆ R10.obsStrip P_b (M + 1) ∧
    ∀ x, |innerC0 + P_b * (x - 1)| ≤ 1 → x ∈ R10.obsStrip Ps M := by
  have hPs0 : 0 < Ps := by linarith only [hPs16]
  have hPb0 : 0 < P_b := by linarith only [hPb16]
  have hc0 : |innerC0| ≤ 2 := by
    have h := innerC0_bounds; exact abs_le.mpr ⟨by linarith only [h.1], by linarith only [h.2]⟩
  have hrat_half : |Ps / P_b - 1| ≤ 1 / 2 :=
    hrat.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hM1])
  have hPs_lo : P_b / 2 ≤ Ps := by
    have h1 := (abs_le.mp hrat_half).1
    have h2 : 1 / 2 ≤ Ps / P_b := by linarith only [h1]
    rw [le_div_iff₀ hPb0] at h2; linarith only [h2]
  have hPs_hi : Ps ≤ 2 * P_b := by
    have h1 := (abs_le.mp hrat_half).2
    have h2 : Ps / P_b ≤ 3 / 2 := by linarith only [h1]
    rw [div_le_iff₀ hPb0] at h2; linarith only [h2, hPb0]
  have hPb_rat : |P_b / Ps - 1| ≤ 1 / (4 * (M + 1)) := by
    have h1 : P_b / Ps - 1 = -(P_b / Ps) * (Ps / P_b - 1) := by field_simp [hPs0.ne', hPb0.ne']; ring
    rw [h1, abs_mul, abs_neg, abs_div, abs_of_pos hPb0, abs_of_pos hPs0]
    have hPbPs : P_b / Ps ≤ 2 := (div_le_iff₀ hPs0).mpr (by linarith only [hPs_lo])
    calc P_b / Ps * |Ps / P_b - 1| ≤ 2 * (1 / (8 * (M + 1))) :=
          mul_le_mul hPbPs hrat (abs_nonneg _) (by norm_num)
      _ = 1 / (4 * (M + 1)) := by field_simp; ring
  have hlog_diff : Real.log Ps ≤ Real.log P_b + 1 / (8 * (M + 1)) := by
    have h1 : Real.log (Ps / P_b) ≤ Ps / P_b - 1 := Real.log_le_sub_one_of_pos (div_pos hPs0 hPb0)
    rw [Real.log_div hPs0.ne' hPb0.ne'] at h1
    linarith only [h1, (abs_le.mp hrat).2]
  constructor
  · intro x ⟨hx0, hη⟩
    refine ⟨hx0, ?_⟩
    have hsplit : innerC0 + P_b * (x - 1) =
        (P_b / Ps) * (innerC0 + Ps * (x - 1)) - (P_b / Ps - 1) * innerC0 := by
      field_simp [hPs0.ne']; ring
    rw [hsplit]
    have hPbPs_le : P_b / Ps ≤ 1 + 1 / (4 * (M + 1)) := by linarith only [(abs_le.mp hPb_rat).2]
    have ht1 : |(P_b / Ps) * (innerC0 + Ps * (x - 1))| ≤ (1 + 1 / (4 * (M + 1))) * (M * Real.log Ps) := by
      rw [abs_mul, abs_of_pos (div_pos hPb0 hPs0)]
      exact mul_le_mul hPbPs_le hη (abs_nonneg _) (by positivity)
    have ht2 : |(P_b / Ps - 1) * innerC0| ≤ 1 / 2 := by
      rw [abs_mul]
      calc |P_b / Ps - 1| * |innerC0| ≤ (1 / (4 * (M + 1))) * 2 :=
            mul_le_mul hPb_rat hc0 (abs_nonneg _) (by positivity)
        _ ≤ (1 / 4) * 2 := by
            have h4 : (4 : ℝ) ≤ 4 * (M + 1) := by linarith only [hM1]
            have : 1 / (4 * (M + 1)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
            linarith only [this]
        _ = 1 / 2 := by norm_num
    have hM_div : 1 / (4 * (M + 1)) * M ≤ 1 / 4 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hM1]
    have hprod : (1 + 1 / (4 * (M + 1))) * (M * Real.log Ps) ≤ (M + 1 / 4) * Real.log P_b + 1 / 4 := by
      have h1 : (1 + 1 / (4 * (M + 1))) * M ≤ M + 1 / 4 := by
        rw [add_mul, one_mul]; linarith only [hM_div]
      have h2 : (M + 1 / 4) * (1 / (8 * (M + 1))) ≤ 1 / 4 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hM1]
      calc (1 + 1 / (4 * (M + 1))) * (M * Real.log Ps)
          = ((1 + 1 / (4 * (M + 1))) * M) * Real.log Ps := by ring
        _ ≤ (M + 1 / 4) * (Real.log P_b + 1 / (8 * (M + 1))) :=
            mul_le_mul h1 hlog_diff (by linarith only [hlogPs4]) (by positivity)
        _ = (M + 1 / 4) * Real.log P_b + (M + 1 / 4) * (1 / (8 * (M + 1))) := by ring
        _ ≤ (M + 1 / 4) * Real.log P_b + 1 / 4 := by linarith only [h2]
    have hfin : (M + 1 / 4) * Real.log P_b + 1 / 4 + 1 / 2 ≤ (M + 1) * Real.log P_b := by
      nlinarith only [hlogPb4]
    exact (abs_sub _ _).trans (by linarith only [ht1, ht2, hprod, hfin])
  · intro x hx
    have hdx : |P_b * (x - 1)| ≤ 3 := by
      have e : P_b * (x - 1) = (innerC0 + P_b * (x - 1)) - innerC0 := by ring
      rw [e]; exact (abs_sub _ _).trans (by linarith only [hx, hc0])
    rw [abs_mul, abs_of_pos hPb0] at hdx
    have hx0 : 0 ≤ x := by
      have : |x - 1| ≤ 1 / 4 := by nlinarith only [hdx, hPb16]
      linarith only [(abs_le.mp this).1]
    refine ⟨hx0, ?_⟩
    have hsplit : innerC0 + Ps * (x - 1) =
        (Ps / P_b) * (innerC0 + P_b * (x - 1)) - (Ps / P_b - 1) * innerC0 := by
      field_simp [hPb0.ne']; ring
    rw [hsplit]
    have ht1 : |(Ps / P_b) * (innerC0 + P_b * (x - 1))| ≤ 2 := by
      rw [abs_mul, abs_of_pos (div_pos hPs0 hPb0)]
      have hPsPb : Ps / P_b ≤ 2 := (div_le_iff₀ hPb0).mpr hPs_hi
      calc Ps / P_b * |innerC0 + P_b * (x - 1)| ≤ 2 * 1 := mul_le_mul hPsPb hx (abs_nonneg _) (by norm_num)
        _ = 2 := mul_one _
    have ht2 : |(Ps / P_b - 1) * innerC0| ≤ 1 := by
      rw [abs_mul]
      calc |Ps / P_b - 1| * |innerC0| ≤ (1 / 2) * 2 := mul_le_mul hrat_half hc0 (abs_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    exact (abs_sub _ _).trans (by nlinarith only [ht1, ht2, hM1, hlogPs4])

private lemma pinCLM_im_eq_zero_of_star_canon {a P : ℝ} {ω w' : ℝ → ℝ}
    (hP : 0 < P) (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    {U : H2 a} (hU : star U = U) :
    (R10.pinCLM a ω P w' hP hω hωs U).im = 0 := by
  have hU2 : star U.2 = U.2 := congrArg Prod.snd hU
  have hU2_ae : ∀ᵐ x ∂(ouMeasure a), (U.2 : ℝ → ℂ) x = conj ((U.2 : ℝ → ℂ) x) := by
    have h1 := Lp_star_ae U.2
    have h2 : ((star U.2 : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) =ᵐ[ouMeasure a] (U.2 : ℝ → ℂ) := by rw [hU2]
    filter_upwards [h1, h2] with x hx1 hx2
    exact hx2.symm.trans hx1
  have hW_mem := R10.memLp_pinWeight a hP hω hωs
  have hin_im : (inner ℂ (hW_mem.toLp (R10.pinWeight a ω P)) U.2).im = 0 := by
    rw [L2.inner_def]
    have h_ae : (fun x => inner ℂ ((hW_mem.toLp (R10.pinWeight a ω P) : Lp ℂ 2 (ouMeasure a)) x)
        ((U.2 : Lp ℂ 2 (ouMeasure a)) x)) =ᵐ[ouMeasure a]
        fun x => (((ω (innerC0 + P * (x - 1)) / ouW a x * ((U.2 : ℝ → ℂ) x).re : ℝ)) : ℂ) := by
      filter_upwards [hW_mem.coeFn_toLp, hU2_ae] with x hW hUre
      rw [hW, RCLike.inner_apply']
      have him : ((U.2 : ℝ → ℂ) x).im = 0 := by
        have := congrArg Complex.im hUre; simp only [Complex.conj_im] at this; linarith
      have hU_eq : (U.2 : ℝ → ℂ) x = (((U.2 : ℝ → ℂ) x).re : ℂ) := Complex.ext rfl (by simp [him])
      rw [R10.pinWeight, Complex.conj_ofReal]
      conv_lhs => rw [hU_eq]
      exact (Complex.ofReal_mul _ _).symm
    rw [integral_congr_ae h_ae,
      show (∫ x, (((ω (innerC0 + P * (x - 1)) / ouW a x * ((U.2 : ℝ → ℂ) x).re : ℝ)) : ℂ) ∂ouMeasure a) =
        ((∫ x, ω (innerC0 + P * (x - 1)) / ouW a x * ((U.2 : ℝ → ℂ) x).re ∂ouMeasure a : ℝ) : ℂ) from
        integral_ofReal, Complex.ofReal_im]
  unfold R10.pinCLM R10.pinRawCLM
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    innerSL_apply_apply, smul_eq_mul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    hin_im, mul_zero, zero_mul, add_zero]

private lemma continuousAt_deriv_clm_apply_canon {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {β₀ δ : ℝ} (hδ : 0 < δ)
    {ℓ : ℝ → E →L[ℂ] F} {v : ℝ → E}
    (hℓ_d : ∀ t ∈ ball β₀ δ, DifferentiableAt ℝ ℓ t)
    (hℓ'_c : ContinuousAt (deriv ℓ) β₀)
    (hv_cd : ContDiffOn ℝ 1 v (ball β₀ δ)) :
    ContinuousAt (deriv fun t => ℓ t (v t)) β₀ := by
  have hnhds : ball β₀ δ ∈ 𝓝 β₀ := isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)
  have heq : deriv (fun t => ℓ t (v t)) =ᶠ[𝓝 β₀] fun t => (deriv ℓ t) (v t) + ℓ t (deriv v t) := by
    filter_upwards [hnhds] with t ht
    have hv_d : DifferentiableAt ℝ v t :=
      (hv_cd.contDiffAt (isOpen_ball.mem_nhds ht)).differentiableAt one_ne_zero
    exact (hasDerivAt_clm_apply_clm (hℓ_d t ht).hasDerivAt hv_d.hasDerivAt).deriv
  have hℓ_c : ContinuousAt ℓ β₀ := (hℓ_d β₀ (Metric.mem_ball_self hδ)).continuousAt
  have hv_c : ContinuousAt v β₀ := (hv_cd.contDiffAt hnhds).continuousAt
  have hv'_c : ContinuousAt (deriv v) β₀ := by
    have h1 : ContinuousAt (fderiv ℝ v) β₀ := (hv_cd.contDiffAt hnhds).continuousAt_fderiv one_ne_zero
    have h2 : deriv v = fun t => fderiv ℝ v t 1 := rfl
    rw [h2]
    exact ((ContinuousLinearMap.apply ℝ E (1 : ℝ)).continuous.continuousAt).comp h1
  let app : (E →L[ℂ] F) × E → F := fun p => p.1 p.2
  have happ : Continuous app := (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := E) (F := F)).continuous
  have h1 : ContinuousAt (fun t => (deriv ℓ t) (v t)) β₀ := (happ.continuousAt).comp (hℓ'_c.prodMk hv_c)
  have h2 : ContinuousAt (fun t => ℓ t (deriv v t)) β₀ := (happ.continuousAt).comp (hℓ_c.prodMk hv'_c)
  exact (h1.add h2).congr heq.symm

private lemma hasDerivAt_re_and_log_canon {g : ℝ → ℂ} {β₀ : ℝ} (hg : DifferentiableAt ℝ g β₀) :
    HasDerivAt (fun t => (g t).re) (deriv g β₀).re β₀ ∧
    HasDerivAt (fun s => (g (β₀ * Real.exp s)).re) (β₀ * deriv (fun t => (g t).re) β₀) 0 ∧
    |β₀ * deriv (fun t => (g t).re) β₀| ≤ ‖β₀ • deriv g β₀‖ := by
  have hre : HasDerivAt (fun t => (g t).re) (deriv g β₀).re β₀ :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt β₀ hg.hasDerivAt).congr_deriv rfl
  have hexp : HasDerivAt (fun s => β₀ * Real.exp s) β₀ 0 := by
    simpa only [Real.exp_zero, mul_one] using (Real.hasDerivAt_exp 0).const_mul β₀
  have hre0 : HasDerivAt (fun t => (g t).re) (deriv g β₀).re (β₀ * Real.exp 0) := by
    simpa only [Real.exp_zero, mul_one] using hre
  have hcomp : HasDerivAt (fun s => (g (β₀ * Real.exp s)).re)
      ((deriv g β₀).re * β₀) 0 :=
    show HasDerivAt ((fun t => (g t).re) ∘ (fun s => β₀ * Real.exp s)) ((deriv g β₀).re * β₀) 0 from
      hre0.comp (0 : ℝ) hexp
  have hlog : HasDerivAt (fun s => (g (β₀ * Real.exp s)).re)
      (β₀ * deriv (fun t => (g t).re) β₀) 0 := by
    rw [hre.deriv]; exact hcomp.congr_deriv (mul_comm _ _)
  have hbd : |β₀ * deriv (fun t => (g t).re) β₀| ≤ ‖β₀ • deriv g β₀‖ := by
    rw [hre.deriv, Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg β₀)
  exact ⟨hre, hlog, hbd⟩

/-- Exact dilation identity in the fixed base space `H2 a₀`:
for ANY classical steady profile `hS` at parameter `(a_t, μ_t, ν)` and any `Pr_t` with
`Pr_t.μ = μ_t`, `Pr_t.E x = exp(w x)`, `Pr_t.F x = exp(w x) f x` on `x > 0`, the fixed-space
coupled operator `fixedCoupledOp ha₀ ... a_t Pr_t` maps `Fa_t = (cnFaU.toH ha₀, cnFaV.toH ha₀)` to
`(2 a_t : ℂ) • Fa_t + (2 μ_t : ℂ) • (cnF.toH ha₀, 0)`! -/
lemma fixedCoupledOp_Fa {a₀ a_t μ_t ν : ℝ} {f f' w w' : ℝ → ℝ}
    (ha₀ : 0 < a₀) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hν : 0 < ν)
    (hS : SteadyProfile a_t μ_t ν f f' w w') (Pr : CoupledProfile)
    (hPμ : Pr.μ = μ_t)
    (hPE : ∀ x, 0 < x → Pr.E x = Real.exp (w x))
    (hPF : ∀ x, 0 < x → Pr.F x = Real.exp (w x) * f x) :
    fixedCoupledOp ha₀ hν1 hν2 a_t Pr
      ⟨(hS.cnFaU.toH ha₀, hS.cnFaV.toH ha₀),
        Submodule.mem_prod.mpr ⟨hS.cnFaU.mem_ouDomain ha₀, hS.cnFaV.mem_ouDomain ha₀⟩⟩ =
      ((2 * a_t : ℝ) : ℂ) • (hS.cnFaU.toH ha₀, hS.cnFaV.toH ha₀) +
      ((2 * μ_t : ℝ) : ℂ) • (hS.cnF.toH ha₀, 0) := by
  have hν0 : ν ≠ 0 := hν.ne'
  let u : ouDomain ha₀ := ⟨hS.cnFaU.toH ha₀, hS.cnFaU.mem_ouDomain ha₀⟩
  let v : ouDomain ha₀ := ⟨hS.cnFaV.toH ha₀, hS.cnFaV.mem_ouDomain ha₀⟩
  have hu_gen := hS.cnFaU.ouGen_eq ha₀
  have hv_gen := hS.cnFaV.ouGen_eq ha₀
  have hu_dil := dilOp_toH_eq_dilH ha₀ hS.cnFaU
  have hv_dil := dilOp_toH_eq_dilH ha₀ hS.cnFaV
  unfold fixedCoupledOp
  dsimp only
  ext1
  · -- Row 1
    apply Lp.ext
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.smul_fst]
    let t1u : Lp ℂ 2 (ouMeasure a₀) := (ν : ℂ) • ouGen ha₀ u
    let t2u : Lp ℂ 2 (ouMeasure a₀) := (((a_t - ν * a₀ : ℝ) : ℂ)) • dilOp ha₀ u
    filter_upwards [Lp.coeFn_add (t1u - t2u + Pr.Vm.op u.1) (Pr.Bm.op v.1),
      Lp.coeFn_add (t1u - t2u) (Pr.Vm.op u.1),
      Lp.coeFn_sub t1u t2u,
      Lp.coeFn_smul (ν : ℂ) (ouGen ha₀ u),
      Lp.coeFn_smul (((a_t - ν * a₀ : ℝ) : ℂ)) (dilOp ha₀ u),
      Lp.coeFn_add (((2 * a_t : ℝ) : ℂ) • hS.cnFaU.toH ha₀) (((2 * μ_t : ℝ) : ℂ) • hS.cnF.toH ha₀),
      Lp.coeFn_smul (((2 * a_t : ℝ) : ℂ)) (hS.cnFaU.toH ha₀),
      Lp.coeFn_smul (((2 * μ_t : ℝ) : ℂ)) (hS.cnF.toH ha₀),
      Pr.Vm.op_ae u.1, Pr.Bm.op_ae v.1,
      (memLp_complex (hS.cnFaU.memLpOU ha₀)).coeFn_toLp,
      (memLp_complex (hS.cnFaU.memLpX1 ha₀)).coeFn_toLp,
      (memLp_complex (hS.cnFaU.memLp0 ha₀)).coeFn_toLp,
      (memLp_complex (hS.cnFaV.memLp0 ha₀)).coeFn_toLp,
      (memLp_complex (hS.cnF.memLp0 ha₀)).coeFn_toLp,
      ae_ouMeasure_of_pos (b := a₀) fun x hx => hx] with
      x ha1 ha2 hs1 hsm1 hsm2 hr1 hr2 hr3 hV hB hou hdil hu0 hv0 hf0 hx
    rw [ha1, Pi.add_apply, ha2, Pi.add_apply, hs1, Pi.sub_apply, hsm1, Pi.smul_apply,
      hsm2, Pi.smul_apply, hr1, Pi.add_apply, hr2, Pi.smul_apply, hr3, Pi.smul_apply,
      hV, hB]
    have hou' : ((ouGen ha₀ u : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) x =
        ((-(2 * SteadyProfile.f2 a_t μ_t ν f f' w x + x * SteadyProfile.f3 a_t μ_t ν f f' w w' x) -
          a₀ * x * -(f' x + x * SteadyProfile.f2 a_t μ_t ν f f' w x) : ℝ) : ℂ) := by
      rw [show ouGen ha₀ u = hS.cnFaU.ouH ha₀ from hu_gen]; exact hou
    have hdil' : ((dilOp ha₀ u : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) x =
        ((x * -(f' x + x * SteadyProfile.f2 a_t μ_t ν f f' w x) : ℝ) : ℂ) := by
      rw [show dilOp ha₀ u = hS.cnFaU.dilH ha₀ from hu_dil]; exact hdil
    have hu0' : ((u.1 : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) x = ((-(x * f' x) : ℝ) : ℂ) := hu0
    have hv0' : ((v.1 : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) x = ((-(x * w' x) - 2 : ℝ) : ℂ) := hv0
    have hf0' : ((hS.cnF.toH ha₀ : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) x = ((f x : ℝ) : ℂ) := hf0
    rw [hou', hdil', hu0', hv0', hf0']
    simp only [CoupledProfile.Vm, CoupledProfile.Bm, hPμ, hPE x hx, hPF x hx, smul_eq_mul]
    have hdu := SteadyProfile.dilation_u (a := a_t) (μ := μ_t) (f := f) (f' := f') (w := w) (w' := w') hν0 x
    have hcast := congrArg (fun r : ℝ => (r : ℂ)) hdu
    push_cast at hcast ⊢
    linear_combination hcast
  · -- Row 2
    apply Lp.ext
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_add, Prod.smul_snd, smul_zero, add_zero]
    let t1v : Lp ℂ 2 (ouMeasure a₀) := ouGen ha₀ v
    let t2v : Lp ℂ 2 (ouMeasure a₀) := (((a_t - a₀ : ℝ) : ℂ)) • dilOp ha₀ v
    filter_upwards [Lp.coeFn_add (t1v - t2v + (Pr.Cm hν).op u.1) ((Pr.Rm hν).op v.1),
      Lp.coeFn_add (t1v - t2v) ((Pr.Cm hν).op u.1),
      Lp.coeFn_sub t1v t2v,
      Lp.coeFn_smul (((a_t - a₀ : ℝ) : ℂ)) (dilOp ha₀ v),
      Lp.coeFn_smul (((2 * a_t : ℝ) : ℂ)) (hS.cnFaV.toH ha₀),
      (Pr.Cm hν).op_ae u.1, (Pr.Rm hν).op_ae v.1,
      (memLp_complex (hS.cnFaV.memLpOU ha₀)).coeFn_toLp,
      (memLp_complex (hS.cnFaV.memLpX1 ha₀)).coeFn_toLp,
      (memLp_complex (hS.cnFaU.memLp0 ha₀)).coeFn_toLp,
      (memLp_complex (hS.cnFaV.memLp0 ha₀)).coeFn_toLp,
      ae_ouMeasure_of_pos (b := a₀) fun x hx => hx] with
      x ha1 ha2 hs1 hsm2 hr2 hC hR hou hdil hu0 hv0 hx
    rw [ha1, Pi.add_apply, ha2, Pi.add_apply, hs1, Pi.sub_apply, hsm2, Pi.smul_apply,
      hr2, Pi.smul_apply, hC, hR]
    have hou' : ((ouGen ha₀ v : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) x =
        ((-(2 * SteadyProfile.w2 a_t ν f w w' x + x * SteadyProfile.w3 a_t ν f f' w w' x) -
          a₀ * x * -(w' x + x * SteadyProfile.w2 a_t ν f w w' x) : ℝ) : ℂ) := by
      rw [show ouGen ha₀ v = hS.cnFaV.ouH ha₀ from hv_gen]; exact hou
    have hdil' : ((dilOp ha₀ v : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) x =
        ((x * -(w' x + x * SteadyProfile.w2 a_t ν f w w' x) : ℝ) : ℂ) := by
      rw [show dilOp ha₀ v = hS.cnFaV.dilH ha₀ from hv_dil]; exact hdil
    have hu0' : ((u.1 : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) x = ((-(x * f' x) : ℝ) : ℂ) := hu0
    have hv0' : ((v.1 : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) x = ((-(x * w' x) - 2 : ℝ) : ℂ) := hv0
    rw [hou', hdil', hu0', hv0']
    simp only [CoupledProfile.Cm, CoupledProfile.Rm, hPE x hx, hPF x hx, smul_eq_mul]
    have hdv := SteadyProfile.dilation_v (a := a_t) (f := f) (f' := f') (w := w) (w' := w') hν0 x
    have hcast := congrArg (fun r : ℝ => (r : ℂ)) hdv
    push_cast at hcast ⊢
    linear_combination hcast

/-- Moving left eigenrow identity in the fixed base space: if `Rdom t z` is the two-sided inverse
of `z - Ldom t` on `sphere c r`, `Pi = rieszDom c r t` is a rank-1 projection with
`dom0Incl (Pi g) = ψ g • dom0Incl φ`, `Ldom t φ = lam • dom0Incl φ`, and `dom0Incl φ ≠ 0`, then
`ψ (Ldom t w) = lam * ψ (dom0Incl w)` for every `w : dom0Submodule ha₀`. -/
lemma moving_row_Ldom_eigen {ν β₀ t lam : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) {c : ℂ} {r : ℝ} (hr : 0 < r)
    {φ : dom0Submodule ha₀} {ψ : H2 (Canon.a K K' ν β₀) →L[ℂ] ℂ}
    (hres : ∀ z ∈ sphere c r,
      (∀ g, z • dom0Incl ha₀ (Canon.Rdom K K' ν β₀ hν1 hν2 ha₀ t z g) -
        Canon.Ldom K K' ν β₀ hν1 hν2 ha₀ t (Canon.Rdom K K' ν β₀ hν1 hν2 ha₀ t z g) = g) ∧
      (∀ w, Canon.Rdom K K' ν β₀ hν1 hν2 ha₀ t z
        (z • dom0Incl ha₀ w - Canon.Ldom K K' ν β₀ hν1 hν2 ha₀ t w) = w))
    (hint : CircleIntegrable (fun z => Canon.Rdom K K' ν β₀ hν1 hν2 ha₀ t z) c r)
    (hfac : ∀ g, dom0Incl ha₀ (Canon.rieszDom K K' ν β₀ hν1 hν2 ha₀ c r t g) =
      ψ g • dom0Incl ha₀ φ)
    (hφ_eig : Canon.Ldom K K' ν β₀ hν1 hν2 ha₀ t φ = (lam : ℂ) • dom0Incl ha₀ φ)
    (hφ_ne : dom0Incl ha₀ φ ≠ 0)
    (w : dom0Submodule ha₀) :
    ψ (Canon.Ldom K K' ν β₀ hν1 hν2 ha₀ t w) = (lam : ℂ) * ψ (dom0Incl ha₀ w) := by
  let L_t := Canon.Ldom K K' ν β₀ hν1 hν2 ha₀ t
  let R_t := Canon.Rdom K K' ν β₀ hν1 hν2 ha₀ t
  let P_t := Canon.rieszDom K K' ν β₀ hν1 hν2 ha₀ c r t
  have hcomm_z : ∀ z ∈ sphere c r, dom0Incl ha₀ (R_t z (L_t w)) = L_t (R_t z (dom0Incl ha₀ w)) := fun z hz => by
    have hL : R_t z (z • dom0Incl ha₀ w - L_t w) = w := (hres z hz).2 w
    have hR : z • dom0Incl ha₀ (R_t z (dom0Incl ha₀ w)) - L_t (R_t z (dom0Incl ha₀ w)) = dom0Incl ha₀ w :=
      (hres z hz).1 (dom0Incl ha₀ w)
    rw [map_sub, map_smul] at hL
    have h1 : R_t z (L_t w) = z • R_t z (dom0Incl ha₀ w) - w := by
      calc R_t z (L_t w)
          = z • R_t z (dom0Incl ha₀ w) - (z • R_t z (dom0Incl ha₀ w) - R_t z (L_t w)) := (sub_sub_cancel _ _).symm
        _ = z • R_t z (dom0Incl ha₀ w) - w := by rw [hL]
    rw [h1, map_sub, map_smul]
    calc z • dom0Incl ha₀ (R_t z (dom0Incl ha₀ w)) - dom0Incl ha₀ w
        = z • dom0Incl ha₀ (R_t z (dom0Incl ha₀ w)) -
            (z • dom0Incl ha₀ (R_t z (dom0Incl ha₀ w)) - L_t (R_t z (dom0Incl ha₀ w))) := by rw [hR]
      _ = L_t (R_t z (dom0Incl ha₀ w)) := sub_sub_cancel _ _
  have hcomm_P : dom0Incl ha₀ (P_t (L_t w)) = L_t (P_t (dom0Incl ha₀ w)) := by
    unfold P_t Canon.rieszDom
    change dom0Incl ha₀ ((2 * Real.pi * Complex.I : ℂ)⁻¹ • (∮ z in C(c, r), R_t z) (L_t w)) =
      L_t ((2 * Real.pi * Complex.I : ℂ)⁻¹ • (∮ z in C(c, r), R_t z) (dom0Incl ha₀ w))
    rw [map_smul, map_smul]
    congr 1
    let ev1 : (H2 (Canon.a K K' ν β₀) →L[ℂ] dom0Submodule ha₀) →L[ℂ] H2 (Canon.a K K' ν β₀) :=
      (dom0Incl ha₀).comp ((ContinuousLinearMap.apply ℂ (dom0Submodule ha₀) (L_t w)))
    let ev2 : (H2 (Canon.a K K' ν β₀) →L[ℂ] dom0Submodule ha₀) →L[ℂ] H2 (Canon.a K K' ν β₀) :=
      L_t.comp ((ContinuousLinearMap.apply ℂ (dom0Submodule ha₀) (dom0Incl ha₀ w)))
    have h1 : dom0Incl ha₀ ((∮ z in C(c, r), R_t z) (L_t w)) = ∮ z in C(c, r), dom0Incl ha₀ (R_t z (L_t w)) :=
      (clm_circleIntegral ev1 hint).symm
    have h2 : L_t ((∮ z in C(c, r), R_t z) (dom0Incl ha₀ w)) = ∮ z in C(c, r), L_t (R_t z (dom0Incl ha₀ w)) :=
      (clm_circleIntegral ev2 hint).symm
    rw [h1, h2]
    exact circleIntegral.integral_congr hr.le fun z hz => hcomm_z z hz
  have hP_smul : P_t (dom0Incl ha₀ w) = ψ (dom0Incl ha₀ w) • φ :=
    dom0Incl_injective ha₀ (by rw [map_smul]; exact hfac (dom0Incl ha₀ w))
  have hL_eq : ψ (L_t w) • dom0Incl ha₀ φ = ((lam : ℂ) * ψ (dom0Incl ha₀ w)) • dom0Incl ha₀ φ := by
    rw [← hfac (L_t w), hcomm_P, hP_smul, map_smul, hφ_eig, smul_smul, mul_comm]
  have hsub : (ψ (L_t w) - (lam : ℂ) * ψ (dom0Incl ha₀ w)) • dom0Incl ha₀ φ = 0 := by
    rw [sub_smul, hL_eq, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hφ_ne)

end Helpers

/-! ### Section 2: Item 6 — `pinmodesv4:theorem` (`Canon.phiSdom`, `Canon.phiAdom`, `Canon.cDom`) -/

section PinModesCanon

variable {K K' : ℝ → ℝ → ℝ}

/-- Opaque `Prop`-valued bundle for `pinmodesv4:theorem` on the named canonical objects
(reused by `pinmodesv4_theorem_canon`, `pinmodesv4_sigma_canon`, and `Canon6`). -/
structure CanonPinModesAt (K K' : ℝ → ℝ → ℝ) (ω : ℝ → ℝ) {ν N₀ K_strip : ℝ}
    (C_red C_rhs C_proj C_wg C_col C C_row : ℝ)
    (k_red k_rhs k_proj k_wg k_col D D_row : ℕ)
    (β₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (ha₀ : 0 < Canon.a K K' ν β₀) (δ : ℝ) : Prop where
  hwg : CanonWeakGaugeAt K K' (N₀ := N₀) C_red C_rhs C_proj C_wg C_col
    k_red k_rhs k_proj k_wg k_col β₀ hν1 hν2 ha₀ δ
  hPs0 : 0 < Canon.Ps K K' ν β₀
  hPb0 : 0 < Canon.Pb K K' ν β₀
  hPs_le_2Pb : Canon.Ps K K' ν β₀ ≤ 2 * Canon.Pb K K' ν β₀
  hPb_le_2Ps : Canon.Pb K K' ν β₀ ≤ 2 * Canon.Ps K K' ν β₀
  hpin_ball : ∀ t ∈ ball β₀ δ, DifferentiableAt ℝ (Canon.pinDom K K' ω ν β₀) t
  hpin_d : DifferentiableAt ℝ (Canon.pinDom K K' ω ν β₀) β₀
  hpin_dc : ContinuousAt (deriv (Canon.pinDom K K' ω ν β₀)) β₀
  hrow_s_bd : ‖Canon.psiS K K' ν β₀ hν1 hν2.le ha₀‖ +
    ‖β₀ • deriv (Canon.psiSdom K K' ν β₀ hν1 hν2.le ha₀) β₀‖ ≤ C_row * (Canon.a K K' ν β₀ + 1) ^ D_row
  hrow_a_bd : ‖Canon.psiA K K' ν β₀ hν1 hν2.le ha₀‖ +
    ‖β₀ • deriv (Canon.ellAdom K K' ν N₀ β₀ hν1 hν2.le ha₀) β₀‖ ≤ C_row * (Canon.a K K' ν β₀ + 1) ^ D_row
  hlocS : ∀ x ∈ R10.obsStrip (Canon.Ps K K' ν β₀) K_strip,
    ‖ouRep ha₀ (dom0Incl ha₀ (β₀ • deriv (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀) β₀)).1 x‖ +
    ‖ouRep ha₀ (dom0Incl ha₀ (β₀ • deriv (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀) β₀)).2 x‖ ≤
      C * (Canon.a K K' ν β₀ + 1) ^ D
  hlocA : ∀ x ∈ R10.obsStrip (Canon.Ps K K' ν β₀) K_strip,
    ‖ouRep ha₀ (dom0Incl ha₀ (β₀ • deriv (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀) β₀)).1 x‖ +
    ‖ouRep ha₀ (dom0Incl ha₀ (β₀ • deriv (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀) β₀)).2 x‖ ≤
      C * (Canon.a K K' ν β₀ + 1) ^ D
  hsupS : R10.stripSup ha₀ (Canon.Ps K K' ν β₀) K_strip
    (dom0Incl ha₀ (β₀ • deriv (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀) β₀)) ≤
      C * (Canon.a K K' ν β₀ + 1) ^ D
  hsupA : R10.stripSup ha₀ (Canon.Ps K K' ν β₀) K_strip
    (dom0Incl ha₀ (β₀ • deriv (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀) β₀)) ≤
      C * (Canon.a K K' ν β₀ + 1) ^ D
  hcs_d : DifferentiableAt ℝ (fun t => Canon.cDom K K' ω ν N₀ β₀ hν1 hν2.le ha₀ t 0) β₀
  hcs_dc : ContinuousAt (deriv (fun t => Canon.cDom K K' ω ν N₀ β₀ hν1 hν2.le ha₀ t 0)) β₀
  hcs_im : (Canon.cDom K K' ω ν N₀ β₀ hν1 hν2.le ha₀ β₀ 0).im = 0
  hca_d : DifferentiableAt ℝ (fun t => Canon.cDom K K' ω ν N₀ β₀ hν1 hν2.le ha₀ t 1) β₀
  hca_dc : ContinuousAt (deriv (fun t => Canon.cDom K K' ω ν N₀ β₀ hν1 hν2.le ha₀ t 1)) β₀
  hca_im : (Canon.cDom K K' ω ν N₀ β₀ hν1 hν2.le ha₀ β₀ 1).im = 0
  hcS_Pb : ‖Canon.cDom K K' ω ν N₀ β₀ hν1 hν2.le ha₀ β₀ 0‖ +
    ‖Canon.pin K K' ω ν β₀ (dom0Incl ha₀ (β₀ • deriv (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀) β₀))‖ +
    ‖β₀ • deriv (fun t => Canon.cDom K K' ω ν N₀ β₀ hν1 hν2.le ha₀ t 0) β₀‖ ≤
      C * (Canon.a K K' ν β₀ + 1) ^ D / Canon.Pb K K' ν β₀
  hcA_Pb : ‖Canon.cDom K K' ω ν N₀ β₀ hν1 hν2.le ha₀ β₀ 1‖ +
    ‖Canon.pin K K' ω ν β₀ (dom0Incl ha₀ (β₀ • deriv (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀) β₀))‖ +
    ‖β₀ • deriv (fun t => Canon.cDom K K' ω ν N₀ β₀ hν1 hν2.le ha₀ t 1) β₀‖ ≤
      C * (Canon.a K K' ν β₀ + 1) ^ D / Canon.Pb K K' ν β₀
  hcS_Ps : ‖Canon.cDom K K' ω ν N₀ β₀ hν1 hν2.le ha₀ β₀ 0‖ +
    ‖Canon.pin K K' ω ν β₀ (dom0Incl ha₀ (β₀ • deriv (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀) β₀))‖ +
    ‖β₀ • deriv (fun t => Canon.cDom K K' ω ν N₀ β₀ hν1 hν2.le ha₀ t 0) β₀‖ ≤
      2 * C * (Canon.a K K' ν β₀ + 1) ^ D / Canon.Ps K K' ν β₀
  hcA_Ps : ‖Canon.cDom K K' ω ν N₀ β₀ hν1 hν2.le ha₀ β₀ 1‖ +
    ‖Canon.pin K K' ω ν β₀ (dom0Incl ha₀ (β₀ • deriv (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀) β₀))‖ +
    ‖β₀ • deriv (fun t => Canon.cDom K K' ω ν N₀ β₀ hν1 hν2.le ha₀ t 1) β₀‖ ≤
      2 * C * (Canon.a K K' ν β₀ + 1) ^ D / Canon.Ps K K' ν β₀

set_option maxHeartbeats 3200000 in
theorem canon_pinmodes_bundle (hF : ColdFamily K K') {ν N₀ K_strip : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) (_hK_strip : 0 ≤ K_strip)
    {ω ω' : ℝ → ℝ} (hω : Continuous ω) (hω' : Continuous ω') (hωd : ∀ η, HasDerivAt ω (ω' η) η)
    (hωs : ∀ η, 1 ≤ |η| → ω η = 0) (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ (C_red C_rhs C_proj C_wg C_col C C_row : ℝ)
      (k_red k_rhs k_proj k_wg k_col D D_row : ℕ),
      0 ≤ C_red ∧ 0 ≤ C_rhs ∧ 0 ≤ C_proj ∧ 0 ≤ C_wg ∧ 0 ≤ C_col ∧ 0 < C ∧ 0 ≤ C_row ∧
      ∃ β_min : ℝ, ∀ β₀ ≥ β_min,
        ∃ (ha₀ : 0 < Canon.a K K' ν β₀) (δ : ℝ),
          CanonPinModesAt K K' ω (N₀ := N₀) (K_strip := K_strip)
            C_red C_rhs C_proj C_wg C_col C C_row
            k_red k_rhs k_proj k_wg k_col D D_row β₀ hν1 hν2 ha₀ δ := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have h1mν : 0 < 1 - ν := by linarith only [hν2]
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ0 : (0 : ℝ) < 1 / 32 := by norm_num
  let M_use : ℝ := max K_strip 1
  have hM1 : 1 ≤ M_use := le_max_right K_strip 1
  have hKM : K_strip ≤ M_use := le_max_left K_strip 1
  have hM0 : 0 ≤ M_use := by linarith only [hM1]
  -- Gather upstream bundles
  obtain ⟨C_red, C_rhs, C_proj, C_wg, C_col, k_red, k_rhs, k_proj, k_wg, k_col,
    hCred0, hCrhs0, hCproj0, hCwg0, hCcol0, β_wg, hwg⟩ :=
    canon_weakgauge_bundle hF hν1 hν2 hN₀
  obtain ⟨C_row_c, _, k_row_c, _, hCrowc0, _, β_row, hrow_c⟩ :=
    centralgraphv4_rows_canon hF hν1 hν2 hN₀
  obtain ⟨_, KN, _, _, hKN0, _, β_st, hst⟩ := canon_central_static_family hF hν1 hν2
  obtain ⟨C_pin, hCpin0, β_pin, hPin⟩ := pinparamv4_row_C1_family hF hω hω' hωd hωs hd₀
  obtain ⟨C_dr, hCdr0, D_dr, β_dr, hdr⟩ :=
    driftsourcev4_theorem_family hF hν1 hν2 hρ0 le_rfl hN₀ (r := 1 / 4) (by norm_num) le_rfl hM0
      hω hω' hωd hωs hd₀
  obtain ⟨C_ord, hCord0, D_ord, β_ord, hord⟩ :=
    pinmodesv4_ordinary_unconditional_family hF hν1 hν2 hρ0 le_rfl hM0
  obtain ⟨_, C_mix, D_mix_r, _, _, _, _, hCmix0, hDmix0, _, _, _, β_bl, hbl⟩ :=
    BurnRows.burnlowv4_theorem_family hF hν1 hν2 hρ0 le_rfl (M := M_use + 1) (by linarith only [hM1])
      hω hωs hd₀
  obtain ⟨_, _, N_mode, _, _, _, _, _, hNmode0, _, _, _, β_loc, hloc_fam⟩ :=
    CentralSp.centralspacev4_local_family hF hν1 hν2 hN₀ (r := 1 / 4) (by norm_num) le_rfl hM0
  obtain ⟨β_asm, hasm_all⟩ := ProfileC1.assemblev3_theorem hF
  obtain ⟨_, _, _, _, _, _, _, hasm⟩ := hasm_all ν hνI
  obtain ⟨β_rat, hrat_ev⟩ :=
    scale_error_eventually (δ := min (1 / (8 * (M_use + 1))) (1 / 2)) (lt_min (by positivity) (by norm_num))
  obtain ⟨β_P, hβP_all⟩ : ∃ β_P : ℝ, ∀ β ≥ β_P,
      32 ≤ Pstar (mZero K K' β ν).2.2.2.1 ∧ 5 ≤ Real.log (Pstar (mZero K K' β ν).2.2.2.1) := by
    obtain ⟨β_a, hβ_a⟩ := Filter.eventually_atTop.1
      ((famA_tendsto_atTop hF hνI).eventually_ge_atTop (20 : ℝ))
    refine ⟨β_a, fun β hβ => ?_⟩
    have ha20 : 20 ≤ (mZero K K' β ν).2.2.2.1 := hβ_a β hβ
    have h1 := (Pstar_bounds (by linarith only [ha20])).1
    have hsq : (1 : ℝ) ≤ Real.sqrt (mZero K K' β ν).2.2.2.1 := Real.one_le_sqrt.mpr (by linarith only [ha20])
    have he10 : Real.exp 10 ≤ Pstar (mZero K K' β ν).2.2.2.1 := by
      calc Real.exp 10 ≤ Real.exp ((mZero K K' β ν).2.2.2.1 / 2) := Real.exp_le_exp.mpr (by linarith only [ha20])
        _ = 1 * Real.exp ((mZero K K' β ν).2.2.2.1 / 2) := (one_mul _).symm
        _ ≤ Real.sqrt (mZero K K' β ν).2.2.2.1 * Real.exp ((mZero K K' β ν).2.2.2.1 / 2) :=
            mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
        _ ≤ Pstar (mZero K K' β ν).2.2.2.1 := h1
    have h32 : 32 ≤ Real.exp 10 := by
      have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 10 by norm_num); linarith only [this]
    refine ⟨h32.trans he10, ?_⟩
    have := Real.log_le_log (Real.exp_pos 10) he10
    rw [Real.log_exp] at this; linarith only [this]
  -- Opaque combined constants
  obtain ⟨D_mix, hDmix_def⟩ : ∃ k : ℕ, k = Nat.ceil D_mix_r := ⟨_, rfl⟩
  obtain ⟨C_ld, hCld_def⟩ : ∃ x : ℝ, x =
      2 * C_proj * (C_wg + C_col) * N_mode + (21 / 10) * (4 * C_dr) +
        36 * C_ord * (2 * 14400 * 10 ^ 5 * 480) * (1 + KN) + 4 * C_mix * C_rhs := ⟨_, rfl⟩
  obtain ⟨D_ld, hDld_def⟩ : ∃ k : ℕ, k =
      max (k_proj + max k_wg k_col + 22)
        (max D_dr (max (D_ord + 11) (D_mix + k_rhs))) := ⟨_, rfl⟩
  obtain ⟨C, hC_def⟩ : ∃ x : ℝ, x = max C_ld (C_pin * (N_mode + 2 * C_ld)) + 1 := ⟨_, rfl⟩
  obtain ⟨D, hD_def⟩ : ∃ k : ℕ, k = max 22 D_ld := ⟨_, rfl⟩
  obtain ⟨C_row, hCrow_def⟩ : ∃ x : ℝ, x = C_proj + C_row_c := ⟨_, rfl⟩
  obtain ⟨D_row, hDrow_def⟩ : ∃ k : ℕ, k = max k_proj k_row_c := ⟨_, rfl⟩
  have hCld0 : 0 ≤ C_ld := by rw [hCld_def]; positivity
  have hC0 : 0 < C := by rw [hC_def]; positivity
  have hCrow0 : 0 ≤ C_row := by rw [hCrow_def]; linarith only [hCproj0, hCrowc0]
  let β_min : ℝ :=
    max (max (max β_wg β_row) (max β_st β_pin))
      (max (max β_dr β_ord) (max (max β_bl β_loc) (max (β_asm + 1) (max β_rat β_P))))
  refine ⟨C_red, C_rhs, C_proj, C_wg, C_col, C, C_row,
    k_red, k_rhs, k_proj, k_wg, k_col, D, D_row,
    hCred0, hCrhs0, hCproj0, hCwg0, hCcol0, hC0, hCrow0, β_min, fun β₀ hβ₀ => ?_⟩
  have h1m : max (max β_wg β_row) (max β_st β_pin) ≤ β₀ := (le_max_left _ _).trans hβ₀
  have h2m : max (max β_dr β_ord) (max (max β_bl β_loc) (max (β_asm + 1) (max β_rat β_P))) ≤ β₀ :=
    (le_max_right _ _).trans hβ₀
  have h2r : max (max β_bl β_loc) (max (β_asm + 1) (max β_rat β_P)) ≤ β₀ := (le_max_right _ _).trans h2m
  have h2rr : max (β_asm + 1) (max β_rat β_P) ≤ β₀ := (le_max_right _ _).trans h2r
  have hβ_wg : β_wg ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans h1m
  have hβ_row : β_row ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans h1m
  have hβ_st : β_st ≤ β₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans h1m
  have hβ_pin : β_pin ≤ β₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans h1m
  have hβ_dr : β_dr ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans h2m
  have hβ_ord : β_ord ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans h2m
  have hβ_bl : β_bl ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans h2r
  have hβ_loc : β_loc ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans h2r
  have hβ_asm_lt : β_asm < β₀ := by have := (le_max_left _ _).trans h2rr; linarith only [this]
  have hβ_rat : β_rat ≤ β₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans h2rr
  have hβ_P : β_P ≤ β₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans h2rr
  -- Unpack upstream bundles (never `obtain rfl` on Round-10 `ha_x`!)
  obtain ⟨ha₀, δ_w, W⟩ := hwg β₀ hβ_wg
  let Prj := W.hproj
  let P := Prj.hdom
  obtain ⟨ha_r, _, _, _, _, _, _, _, _, _, hψs_dot_r, hℓa_dot_r, _, _, _, _, _, _, _⟩ := hrow_c β₀ hβ_row
  obtain rfl : ha₀ = ha_r := rfl
  obtain ⟨_, hst₀⟩ := hst β₀ hβ_st
  obtain ⟨ha800, hc₀, _, _, hμ0, _, hPs0, hPb0, _, _,
    hlamS_neg, hlamS_le1, hlamA_pos, hlamA_le1, hlam_ne,
    _, _, _, _, _, _, _, _, hS0, _,
    hφS_eig, hφS_hilb, hφS_star, _, _, _,
    hφA_eig, hφA_0, hφA_star,
    hψS_1, hψS_A, hψA_S, hψA_1,
    hrieszS_fac, hrieszA_fac, hψS_eig, hψA_eig, _, _, hφA_n⟩ := hst₀ ha₀
  obtain ⟨ha_p, _, ℓ_p, _, ℓ'_p, _, hℓ_ball, _, hℓ_hd, _, _, hℓ'_cont, _, _, _, _, _, hℓ_loc, _⟩ :=
    hPin β₀ hβ_pin ν hνI
  obtain ⟨ha_dr, Pr_dr, _, _, R_dr, Ps_dr, lamS_dr, lamA_dr, _, _, φS_dr, φA_dr,
    hPE_dr, hPμ_dr, hPF_dr, _, _, HR_dr, _, _, ⟨ξm_dr, hξm_dr0, hmax_dr, hPs_dr_eq⟩,
    hlamS_dr_neg, hlamS_dr_lt, hlamA_dr_lt, hlam_dr_ne,
    hφS_dr_eig, hφS_dr_hilb, _, hφA_dr_eig, hφA_dr_0, _, _, hDr_modes⟩ := hdr β₀ hβ_dr
  obtain ⟨ha_ord, Pr_ord, _, _, R_ord, Ps_ord, _, hPE_ord, hPμ_ord, hPF_ord, _, _, HR_ord, _, _,
    hPs_ord_max, _, hOrd_half⟩ := hord β₀ hβ_ord
  obtain ⟨ha_bl, Pr_bl, R_bl, _, _, _, _, hPE_bl, hPμ_bl, hPF_bl, HR_bl, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, hBurn_half, _, _⟩ := hbl β₀ hβ_bl
  obtain ⟨ha_loc, Pr_loc, _, Ps_loc, lamS_loc, lamA_loc, φS_loc, φA_loc, _,
    hPE_loc, hPμ_loc, hPF_loc, _, _, _, _, hrat_loc, hξ_loc, _,
    hlamS_loc_neg, hlamS_loc_le1, _, hφS_loc_eig, hφS_loc_n, hφS_loc_star, _,
    _, hlamA_loc_lt, hra_loc, hlamA_loc_le1, hφA_loc_eig, hφA_loc_0, _, _, _,
    _, _, _, _, _, _, _, hS_loc_m, hA_loc_m, _, _, _, _⟩ := hloc_fam β₀ hβ_loc
  obtain ⟨_, _, _, _, _, _, _, _, hvel, _, _, _, _, _⟩ := hasm β₀ hβ_asm_lt.le
  let a₀ : ℝ := Canon.a K K' ν β₀
  let Ps : ℝ := Canon.Ps K K' ν β₀
  let P_b : ℝ := Canon.Pb K K' ν β₀
  let H₀ := H2 a₀
  let Pr₀ := Canon.prof K K' ν β₀
  let L₀ := Canon.L K K' ν β₀ hν1 hν2.le ha₀
  let R₀ := Canon.res K K' ν β₀ hν1 hν2.le ha₀
  let r₀ : ℝ := (1 / 32 : ℝ) * a₀
  let φS := Canon.phiS K K' ν β₀ hν1 hν2.le ha₀
  let φA := Canon.phiA K K' ν β₀ hν1 hν2.le ha₀
  let ψS := Canon.psiS K K' ν β₀ hν1 hν2.le ha₀
  let ψA := Canon.psiA K K' ν β₀ hν1 hν2.le ha₀
  let φ_s := Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀
  let φ_a := Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀
  let ψ_s := Canon.psiSdom K K' ν β₀ hν1 hν2.le ha₀
  let ℓ_a := Canon.ellAdom K K' ν N₀ β₀ hν1 hν2.le ha₀
  let ℓ := Canon.pinDom K K' ω ν β₀
  let ℓ_p' : ℝ → H₀ →L[ℂ] ℂ := ℓ_p
  let ℓ'_p' : H₀ →L[ℂ] ℂ := ℓ'_p
  let R_dr' : ℂ → H₀ →L[ℂ] H₀ := R_dr
  let φS_dr' : (ouDomain ha₀).prod (ouDomain ha₀) := φS_dr
  let φA_dr' : (ouDomain ha₀).prod (ouDomain ha₀) := φA_dr
  let R_ord' : ℂ → H₀ →L[ℂ] H₀ := R_ord
  let R_bl' : ℂ → H₀ →L[ℂ] H₀ := R_bl
  let φS_loc' : (ouDomain ha₀).prod (ouDomain ha₀) := φS_loc
  let φA_loc' : (ouDomain ha₀).prod (ouDomain ha₀) := φA_loc
  have hr₀ : 0 < r₀ := by positivity
  have ha1 : 1 ≤ a₀ + 1 := by linarith only [ha800]
  have HR₀ := res_isResolventOn (K := K) (K' := K') hν1 hν2.le ha₀
  have hRc0 : ContinuousOn R₀ (sphere (0 : ℂ) r₀) := (res_differentiableOn hν1 hν2.le ha₀).continuousOn.mono hS0
  -- Align `Ps` across all upstream calls
  have hPs_dr_can : Ps_dr = Ps := hPs_dr_eq.trans (Ps_eq_of_maximizer hξm_dr0 hmax_dr).symm
  have hPs_ord_can : Ps_ord = Ps := by
    obtain ⟨ξ', hξ', hm', rfl⟩ := hPs_ord_max; exact (Ps_eq_of_maximizer hξ' hm').symm
  have hPs_loc_can : Ps_loc = Ps := by
    obtain ⟨ξ', hξ', hm', rfl⟩ := hξ_loc; exact (Ps_eq_of_maximizer hξ' hm').symm
  -- Scale ratio and observation-strip inclusions
  have hrat_full : |Ps / P_b - 1| ≤ min (1 / (8 * (M_use + 1))) (1 / 2) := by
    rw [← hPs_loc_can]; exact hrat_loc.trans (hrat_ev β₀ hβ_rat)
  have hrat_half : |Ps / P_b - 1| ≤ 1 / 2 := hrat_full.trans (min_le_right _ _)
  have hrat_M : |Ps / P_b - 1| ≤ 1 / (8 * (M_use + 1)) := hrat_full.trans (min_le_left _ _)
  have hPs_le_2Pb : Ps ≤ 2 * P_b := by
    have h := (abs_le.mp hrat_half).2; rw [div_sub_one hPb0.ne', div_le_iff₀ hPb0] at h
    linarith only [h, hPb0]
  have hPb_le_2Ps : P_b ≤ 2 * Ps := by
    have h := (abs_le.mp hrat_half).1; rw [div_sub_one hPb0.ne', le_div_iff₀ hPb0] at h
    linarith only [h, hPb0]
  obtain ⟨hPb32, hlogPb5⟩ := hβP_all β₀ hβ_P
  have hPb32' : 32 ≤ P_b := hPb32
  have hPb16 : 16 ≤ P_b := by linarith only [hPb32']
  have hPs16 : 16 ≤ Ps := by linarith only [hPb_le_2Ps, hPb32']
  have hlogPb5' : 5 ≤ Real.log P_b := hlogPb5
  have hlogPb4 : 4 ≤ Real.log P_b := by linarith only [hlogPb5']
  have hlogPs4 : 4 ≤ Real.log Ps := by
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have h1 := Real.log_le_log (show (0 : ℝ) < P_b / 2 by positivity) (by linarith only [hPb_le_2Ps] : P_b / 2 ≤ Ps)
    rw [Real.log_div hPb0.ne' (by norm_num)] at h1
    linarith only [h1, hlogPb5', hlog2]
  obtain ⟨hstrip_sub, hpin_sub⟩ := obsStrip_inclusions_canon hPs16 hPb16 hM1 hlogPs4 hlogPb4 hrat_M
  -- Align operators & resolvents
  have hL_eq_of : ∀ (Q : CoupledProfile), Q.E = profE K K' β₀ ν (mZero K K' β₀ ν) →
      Q.μ = mMu K ν a₀ (mZero K K' β₀ ν).2.2.1 →
      (∀ x, Q.F x = profE K K' β₀ ν (mZero K K' β₀ ν) x * asmF K K' β₀ ν (mZero K K' β₀ ν) (max x 0)) →
      coupledLin ha₀ hν1 hν2.le Q.Vm Q.Bm (Q.Cm hν0) (Q.Rm hν0) = L₀ := fun Q hQE hQμ hQF =>
    LinearMap.ext fun U =>
      CentralSp.coupledOp_eq_of_eq_EFmu ha₀ hν1 hν2.le (hQE.trans hc₀.1.symm)
        (fun x => (hQF x).trans (congrFun hc₀.2.2 x).symm) (hQμ.trans hc₀.2.1.symm) U
  have hL_dr := hL_eq_of Pr_dr hPE_dr hPμ_dr hPF_dr
  have hL_ord := hL_eq_of Pr_ord hPE_ord hPμ_ord hPF_ord
  have hL_bl := hL_eq_of Pr_bl hPE_bl hPμ_bl hPF_bl
  have hL_loc := hL_eq_of Pr_loc hPE_loc hPμ_loc hPF_loc
  have hR_eq_on : ∀ {R_x : ℂ → H₀ →L[ℂ] H₀} {Q : CoupledProfile},
      coupledLin ha₀ hν1 hν2.le Q.Vm Q.Bm (Q.Cm hν0) (Q.Rm hν0) = L₀ →
      IsResolventOn (coupledLin ha₀ hν1 hν2.le Q.Vm Q.Bm (Q.Cm hν0) (Q.Rm hν0))
        (nonEig (coupledLin ha₀ hν1 hν2.le Q.Vm Q.Bm (Q.Cm hν0) (Q.Rm hν0))) R_x →
      ∀ z ∈ sphere (0 : ℂ) r₀, R_x z = R₀ z := fun hLQ HRx z hz =>
    (hLQ ▸ HRx).eq_of_isResolventOn HR₀ (hS0 hz)
  have hcauchy_eq : ∀ {R_x : ℂ → H₀ →L[ℂ] H₀}, (∀ z ∈ sphere (0 : ℂ) r₀, R_x z = R₀ z) →
      ∀ z : ℂ, cauchyRes R_x 0 r₀ z = cauchyRes R₀ 0 r₀ z := fun hReq z => by
    unfold cauchyRes; congr 1
    exact circleIntegral.integral_congr hr₀.le fun ζ hζ => by rw [hReq ζ hζ]
  have hP0_split : ∀ g : H₀, rieszP R₀ 0 r₀ g = ψS g • (φS : H₀) + ψA g • (φA : H₀) := fun g => by
    have h := congrArg (fun T : H₀ →L[ℂ] H₀ => T g) Prj.hrieszC_split
    change rieszP R₀ 0 r₀ g = Canon.rieszS K K' ν β₀ hν1 hν2.le ha₀ g + Canon.rieszA K K' ν β₀ hν1 hν2.le ha₀ g at h
    rw [h, hrieszS_fac g, hrieszA_fac g]
  -- Unit-norm bounds on `φS`
  have hφS_h : ‖(φS : H₀).1‖ ^ 2 + ‖(φS : H₀).2‖ ^ 2 = 1 := hφS_hilb
  have hφS_nle : ‖(φS : H₀)‖ ≤ 1 := by
    rw [Prod.norm_def]
    exact max_le (by nlinarith only [hφS_h, sq_nonneg ‖(φS : H₀).2‖, norm_nonneg (φS : H₀).1])
      (by nlinarith only [hφS_h, sq_nonneg ‖(φS : H₀).1‖, norm_nonneg (φS : H₀).2])
  have hφS_lo : 1 / Real.sqrt 2 ≤ ‖(φS : H₀)‖ := by
    have hsq : 1 / 2 ≤ ‖(φS : H₀)‖ ^ 2 := by
      rw [Prod.norm_def]
      rcases le_total ‖(φS : H₀).1‖ ‖(φS : H₀).2‖ with hle | hle
      · rw [max_eq_right hle]
        have h1 : ‖(φS : H₀).1‖ ^ 2 ≤ ‖(φS : H₀).2‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hle 2
        linarith only [h1, hφS_h]
      · rw [max_eq_left hle]
        have h1 : ‖(φS : H₀).2‖ ^ 2 ≤ ‖(φS : H₀).1‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hle 2
        linarith only [h1, hφS_h]
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_div zero_le_one, Real.sqrt_one] at hsqrt
  have hφS_ne : (φS : H₀) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hφS_lo; have : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
    linarith only [hφS_lo, this]
  -- Eigenvalue classification in `|lam| < r₀`
  have heig_class : ∀ (U : (ouDomain ha₀).prod (ouDomain ha₀)) (lam : ℝ),
      U.1 ≠ 0 → L₀ U = (lam : ℂ) • U.1 → |lam| < r₀ →
      (lam = Canon.lamS K K' ν β₀ ∧ U.1 = ψS U.1 • (φS : H₀)) ∨
      (lam = Canon.lamA K K' ν β₀ ∧ U.1 = ψA U.1 • (φA : H₀)) := by
    intro U lam hUne hUe hlt
    have hdlam : dist (lam : ℂ) 0 < r₀ := by rwa [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    have hUeq : U.1 = ψS U.1 • (φS : H₀) + ψA U.1 • (φA : H₀) :=
      (rieszP_eigen_in HR₀ hr₀.le hS0 hRc0 U hUe hdlam).symm.trans (hP0_split U.1)
    have h1 : ((Canon.lamS K K' ν β₀ : ℂ) - (lam : ℂ)) * ψS U.1 = 0 := by
      have h := hψS_eig U; rw [hUe, ψS.map_smul (lam : ℂ), smul_eq_mul] at h; linear_combination -h
    have h2 : ((Canon.lamA K K' ν β₀ : ℂ) - (lam : ℂ)) * ψA U.1 = 0 := by
      have h := hψA_eig U; rw [hUe, ψA.map_smul (lam : ℂ), smul_eq_mul] at h; linear_combination -h
    rcases mul_eq_zero.mp h1 with hS | hS0'
    · have hlamS : lam = Canon.lamS K K' ν β₀ := Complex.ofReal_injective (sub_eq_zero.mp hS).symm
      have hA0 : ψA U.1 = 0 := (mul_eq_zero.mp h2).resolve_left (by
        rw [hlamS]; exact sub_ne_zero.mpr (Complex.ofReal_injective.ne hlam_ne.symm))
      rw [hA0, zero_smul, add_zero] at hUeq; exact Or.inl ⟨hlamS, hUeq⟩
    · rcases mul_eq_zero.mp h2 with hA | hA0'
      · have hlamA : lam = Canon.lamA K K' ν β₀ := Complex.ofReal_injective (sub_eq_zero.mp hA).symm
        rw [hS0', zero_smul, zero_add] at hUeq; exact Or.inr ⟨hlamA, hUeq⟩
      · exfalso; rw [hS0', hA0', zero_smul, zero_smul, add_zero] at hUeq; exact hUne hUeq
  -- Identify `φS_loc'`, `φA_loc'` and obtain strip bounds on `φS, φA`
  have hφS_loc_bd : ∀ x ∈ R10.obsStrip Ps M_use,
      ‖ouRep ha₀ (φS : H₀).1 x‖ + ‖ouRep ha₀ (φS : H₀).2 x‖ ≤ N_mode * (a₀ + 1) ^ 22 := by
    have hne : φS_loc'.1 ≠ 0 := by
      intro h0; have hn : ‖φS_loc'.1‖ = 1 := hφS_loc_n; rw [h0, norm_zero] at hn; exact zero_ne_one hn
    rcases heig_class φS_loc' lamS_loc hne (by rw [← hL_loc]; exact hφS_loc_eig)
        (by dsimp only [r₀]; linarith only [hlamS_loc_le1, ha800]) with ⟨_, hvec⟩ | ⟨hlam, _⟩
    · have hstar_eq : conj (ψS φS_loc'.1) = ψS φS_loc'.1 := by
        have h := congrArg star hvec
        rw [show star φS_loc'.1 = φS_loc'.1 from hφS_loc_star, Prod_Lp_star_smul, hφS_star] at h
        have hsub : (conj (ψS φS_loc'.1) - ψS φS_loc'.1) • (φS : H₀) = 0 := by
          rw [sub_smul, ← h, ← hvec, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hφS_ne)
      have him : (ψS φS_loc'.1).im = 0 := by
        have := congrArg Complex.im hstar_eq; simp only [Complex.conj_im] at this; linarith only [this]
      set s_loc : ℝ := (ψS φS_loc'.1).re
      have hsC : ψS φS_loc'.1 = (s_loc : ℂ) := Complex.ext rfl (by simp [him])
      rw [hsC] at hvec
      have hnorm_eq : |s_loc| * ‖(φS : H₀)‖ = 1 := by
        have h := congrArg norm hvec
        rw [show ‖φS_loc'.1‖ = 1 from hφS_loc_n, norm_smul, Complex.norm_real, Real.norm_eq_abs] at h; exact h.symm
      have hs_lo : 1 ≤ |s_loc| := by nlinarith only [hnorm_eq, hφS_nle, abs_nonneg s_loc]
      intro x hx
      let η : ℝ := innerC0 + Ps * (x - 1)
      have hxη : xof Ps innerC0 η = x := by simp only [xof, η]; field_simp [hPs0.ne']; ring
      have hm : ‖ouRep ha₀ φS_loc'.1.1 (xof Ps_loc innerC0 η)‖ +
          ‖ouRep ha₀ φS_loc'.1.2 (xof Ps_loc innerC0 η)‖ +
          ‖ouRepD ha₀ φS_loc'.1.1 (xof Ps_loc innerC0 η) / (Ps_loc : ℂ)‖ +
          ‖ouRepD ha₀ φS_loc'.1.2 (xof Ps_loc innerC0 η) / (Ps_loc : ℂ)‖ ≤
          N_mode * (a₀ + 1) ^ 22 := hS_loc_m η (by rw [hPs_loc_can]; exact hx.2)
      rw [hPs_loc_can, hxη] at hm
      have h1 : ‖ouRep ha₀ φS_loc'.1.1 x‖ + ‖ouRep ha₀ φS_loc'.1.2 x‖ ≤ N_mode * (a₀ + 1) ^ 22 := by
        linarith only [hm,
          norm_nonneg (ouRepD ha₀ φS_loc'.1.1 x / (Ps : ℂ)),
          norm_nonneg (ouRepD ha₀ φS_loc'.1.2 x / (Ps : ℂ))]
      have hfm1 := mem_formDomain_of_ouDomain ha₀ ⟨(φS : H₀).1, (Submodule.mem_prod.mp φS.2).1⟩
      have hfm2 := mem_formDomain_of_ouDomain ha₀ ⟨(φS : H₀).2, (Submodule.mem_prod.mp φS.2).2⟩
      have ho1 : ouRep ha₀ φS_loc'.1.1 x = (s_loc : ℂ) * ouRep ha₀ (φS : H₀).1 x := by
        rw [congrArg Prod.fst hvec]; exact ouRep_smul_of_mem ha₀ (s_loc : ℂ) hfm1 (smul_mem_formDomain ha₀ _ hfm1) hx.1
      have ho2 : ouRep ha₀ φS_loc'.1.2 x = (s_loc : ℂ) * ouRep ha₀ (φS : H₀).2 x := by
        rw [congrArg Prod.snd hvec]; exact ouRep_smul_of_mem ha₀ (s_loc : ℂ) hfm2 (smul_mem_formDomain ha₀ _ hfm2) hx.1
      rw [ho1, ho2, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_add] at h1
      have h2 : 1 * (‖ouRep ha₀ (φS : H₀).1 x‖ + ‖ouRep ha₀ (φS : H₀).2 x‖) ≤
          |s_loc| * (‖ouRep ha₀ (φS : H₀).1 x‖ + ‖ouRep ha₀ (φS : H₀).2 x‖) :=
        mul_le_mul_of_nonneg_right hs_lo (add_nonneg (norm_nonneg _) (norm_nonneg _))
      linarith only [h1, h2]
    · exfalso; linarith only [hlam, hlamS_loc_neg, hlamA_pos]
  have hφA_loc_bd : ∀ x ∈ R10.obsStrip Ps M_use,
      ‖ouRep ha₀ (φA : H₀).1 x‖ + ‖ouRep ha₀ (φA : H₀).2 x‖ ≤ N_mode * (a₀ + 1) ^ 22 := by
    have hne : φA_loc'.1 ≠ 0 := fun h0 => by
      have h1 : ouRep ha₀ φA_loc'.1.1 0 = 1 := hφA_loc_0
      rw [h0, Prod.fst_zero, CentralSp.ouRep_zero ha₀ le_rfl] at h1; exact zero_ne_one h1
    have hvec : φA_loc'.1 = (φA : H₀) := by
      rcases heig_class φA_loc' lamA_loc hne (by rw [← hL_loc]; exact hφA_loc_eig)
          (by dsimp only [r₀]; linarith only [hlamA_loc_le1, ha800]) with ⟨hlam, _⟩ | ⟨_, hve⟩
      · exfalso
        have hSa_L : sphere (0 : ℂ) (2 * a₀ * N₀ / kumG (a₀ / 2)) ⊆ nonEig L₀ := fun w hw => by
          have hmem := (P.hRdom w (Or.inr hw)).2 β₀ (Metric.mem_ball_self P.hδ)
          intro u hu
          have hinv := hmem.2.1 (dom0OfDom ha₀ u)
          rw [Ldom_self, dom0ToDom_dom0OfDom, dom0Incl_dom0OfDom, hu, sub_self, map_zero] at hinv
          have h0 := congrArg (dom0Incl ha₀) hinv
          rw [dom0Incl_dom0OfDom, map_zero] at h0; exact h0.symm
        have hN₀_pos : 0 < N₀ := lt_of_lt_of_le (by unfold pocketN0; norm_num) hN₀
        have hra0 : 0 < 2 * a₀ * N₀ / kumG (a₀ / 2) := div_pos (by positivity) (kumG_pos (half_pos ha₀))
        have h1 := congrArg (fun T : H₀ →L[ℂ] H₀ => T φA_loc'.1) (PiA_self hν1 hν2.le ha₀ hN₀_pos.le hSa_L)
        simp only [ContinuousLinearMap.comp_apply] at h1
        have hP_re : dom0Incl ha₀ (Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ β₀ φA_loc'.1) = φA_loc'.1 := by
          rw [h1]
          exact rieszP_eigen_in HR₀ hra0.le hSa_L ((res_differentiableOn hν1 hν2.le ha₀).continuousOn.mono hSa_L)
            φA_loc' (by change L₀ φA_loc' = _; rw [← hL_loc]; exact hφA_loc_eig)
            (by rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hlamA_loc_lt)
        rw [P.hPiA_fac0] at hP_re
        have hA0 : ψA φA_loc'.1 = 0 := by
          have h : ψA (L₀ φA_loc') = (Canon.lamA K K' ν β₀ : ℂ) * ψA φA_loc'.1 := hψA_eig φA_loc'
          rw [← hL_loc, show coupledLin ha₀ hν1 hν2.le Pr_loc.Vm Pr_loc.Bm (Pr_loc.Cm hν0) (Pr_loc.Rm hν0) φA_loc' = (lamA_loc : ℂ) • φA_loc'.1 from hφA_loc_eig,
            ψA.map_smul, smul_eq_mul, hlam] at h
          have hsub : ((Canon.lamS K K' ν β₀ : ℂ) - (Canon.lamA K K' ν β₀ : ℂ)) * ψA φA_loc'.1 = 0 := by linear_combination h
          exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (Complex.ofReal_injective.ne hlam_ne))
        rw [hA0, zero_smul] at hP_re; exact hne hP_re.symm
      · have hfm := mem_formDomain_of_ouDomain ha₀ ⟨(φA : H₀).1, (Submodule.mem_prod.mp φA.2).1⟩
        have hc1 : ψA φA_loc'.1 = 1 := by
          have h2 := congrArg (fun p : H₀ => ouRep ha₀ p.1 0) hve
          rw [show ouRep ha₀ φA_loc'.1.1 0 = 1 from hφA_loc_0, Prod.smul_fst,
            ouRep_smul_of_mem ha₀ _ hfm (smul_mem_formDomain ha₀ _ hfm) le_rfl,
            hφA_0, mul_one] at h2; exact h2.symm
        rw [hc1, one_smul] at hve; exact hve
    intro x hx
    let η : ℝ := innerC0 + Ps * (x - 1)
    have hxη : xof Ps innerC0 η = x := by simp only [xof, η]; field_simp [hPs0.ne']; ring
    have hm : ‖ouRep ha₀ φA_loc'.1.1 (xof Ps_loc innerC0 η)‖ +
        ‖ouRep ha₀ φA_loc'.1.2 (xof Ps_loc innerC0 η)‖ +
        ‖ouRepD ha₀ φA_loc'.1.1 (xof Ps_loc innerC0 η) / (Ps_loc : ℂ)‖ +
        ‖ouRepD ha₀ φA_loc'.1.2 (xof Ps_loc innerC0 η) / (Ps_loc : ℂ)‖ ≤
        N_mode * (a₀ + 1) ^ 22 := hA_loc_m η (by rw [hPs_loc_can]; exact hx.2)
    rw [hPs_loc_can, hxη] at hm
    have h1 : ‖ouRep ha₀ φA_loc'.1.1 x‖ + ‖ouRep ha₀ φA_loc'.1.2 x‖ ≤ N_mode * (a₀ + 1) ^ 22 := by
      linarith only [hm,
        norm_nonneg (ouRepD ha₀ φA_loc'.1.1 x / (Ps : ℂ)),
        norm_nonneg (ouRepD ha₀ φA_loc'.1.2 x / (Ps : ℂ))]
    rwa [hvec] at h1
  -- Identify `lamS_dr = Canon.lamS`, `lamA_dr = Canon.lamA` for `hDr_modes`
  have hlamS_dr_eq : lamS_dr = Canon.lamS K K' ν β₀ := by
    have hne : φS_dr'.1 ≠ 0 := by
      intro h0
      have hh : ‖φS_dr'.1.1‖ ^ 2 + ‖φS_dr'.1.2‖ ^ 2 = 1 := hφS_dr_hilb
      rw [h0] at hh; simp at hh
    rcases heig_class φS_dr' lamS_dr hne (by rw [← hL_dr]; exact hφS_dr_eig) hlamS_dr_lt with ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · exfalso; linarith only [h, hlamS_dr_neg, hlamA_pos]
  have hlamA_dr_eq : lamA_dr = Canon.lamA K K' ν β₀ := by
    have hne : φA_dr'.1 ≠ 0 := fun h0 => by
      have h1 : ouRep ha₀ φA_dr'.1.1 0 = 1 := hφA_dr_0
      rw [h0, Prod.fst_zero, CentralSp.ouRep_zero ha₀ le_rfl] at h1; exact zero_ne_one h1
    rcases heig_class φA_dr' lamA_dr hne (by rw [← hL_dr]; exact hφA_dr_eig) hlamA_dr_lt with ⟨h, _⟩ | ⟨h, _⟩
    · exfalso; exact hlam_dr_ne (hlamS_dr_eq.trans h.symm)
    · exact h
  -- Identify `CauchyRes` across `R_dr'`, `R_ord'`, `R_bl'` and `burnSource` for `Pr_bl`
  have hR_dr_c : ∀ z : ℂ, cauchyRes R_dr' 0 r₀ z = cauchyRes R₀ 0 r₀ z :=
    hcauchy_eq (hR_eq_on hL_dr HR_dr)
  have hR_ord_c : ∀ z : ℂ, cauchyRes R_ord' 0 r₀ z = cauchyRes R₀ 0 r₀ z :=
    hcauchy_eq (hR_eq_on hL_ord HR_ord)
  have hR_bl_c : ∀ z : ℂ, cauchyRes R_bl' 0 r₀ z = cauchyRes R₀ 0 r₀ z :=
    hcauchy_eq (hR_eq_on hL_bl HR_bl)
  have hburn_bl : ∀ h : Lp ℂ 2 (ouMeasure a₀), R10.burnSource ν Pr_bl h = R10.burnSource ν Pr₀ h := fun h => by
    have hSE : (Pr_bl.SE.op : Lp ℂ 2 (ouMeasure a₀) →L[ℂ] Lp ℂ 2 (ouMeasure a₀)) h =
        (Pr₀.SE.op : Lp ℂ 2 (ouMeasure a₀) →L[ℂ] Lp ℂ 2 (ouMeasure a₀)) h := by
      apply Lp.ext
      filter_upwards [Pr_bl.SE.op_ae h, Pr₀.SE.op_ae h] with x h1 h2
      rw [h1, h2]
      change ((Real.sqrt (Pr_bl.E x) : ℝ) : ℂ) * _ = ((Real.sqrt (Pr₀.E x) : ℝ) : ℂ) * _
      rw [hPE_bl, hc₀.1]
    ext1 <;> simp only [R10.burnSource_fst, R10.burnSource_snd, hSE]
  -- Common strip estimate for `φdot_i = dom0Incl (β₀ • deriv φ_i β₀)`
  have hμ_sqPs : 9 * Canon.mu K K' ν β₀ * Real.sqrt Ps ≤
      9 * (2 * 14400 * 10 ^ 5 * 480) * (a₀ + 1) ^ 9 := by
    have hsqPs : Real.sqrt Ps ≤ Ps := by
      have h1 : (1 : ℝ) ≤ Real.sqrt Ps := Real.one_le_sqrt.mpr (by linarith only [hPs16])
      nlinarith only [h1, Real.sq_sqrt hPs0.le]
    have h1 : Canon.mu K K' ν β₀ * Real.sqrt Ps ≤ Canon.mu K K' ν β₀ * (2 * P_b) :=
      mul_le_mul_of_nonneg_left (hsqPs.trans hPs_le_2Pb) hμ0.le
    have h2 : Canon.mu K K' ν β₀ * P_b ≤ 14400 * 10 ^ 5 * 480 * (a₀ + 1) ^ 9 := Prj.hμP_bd
    nlinarith only [h1, h2]
  have hstrip_of_mode : ∀ (φ_dom : ℝ → dom0Submodule ha₀) (lam_fn : ℝ → ℝ)
      (φ_i : (ouDomain ha₀).prod (ouDomain ha₀)) (lam_i : ℝ),
      ContDiffOn ℝ 1 φ_dom (ball β₀ δ_w) →
      ContDiffOn ℝ 1 lam_fn (ball β₀ δ_w) →
      φ_dom β₀ = dom0OfDom ha₀ φ_i →
      lam_fn β₀ = lam_i →
      (∀ t ∈ ball β₀ δ_w, Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t (φ_dom t) =
        (lam_fn t : ℂ) • dom0Incl ha₀ (φ_dom t)) →
      |lam_i| ≤ 1 →
      L₀ φ_i = (lam_i : ℂ) • (φ_i : H₀) →
      ((lam_i = Canon.lamS K K' ν β₀ ∧ ‖(φ_i : H₀)‖ ≤ 1) ∨
       (lam_i = Canon.lamA K K' ν β₀ ∧ ouRep ha₀ (φ_i : H₀).1 0 = 1)) →
      ‖(φ_i : H₀)‖ ≤ (1 + KN) * (a₀ + 1) ^ 2 →
      ‖dom0Incl ha₀ (β₀ • deriv φ_dom β₀)‖ ≤ (C_wg + C_col) * (a₀ + 1) ^ (max k_wg k_col) →
      ‖Canon.reactionDerivOp K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ φ_i)‖ ≤ C_rhs * (a₀ + 1) ^ k_rhs →
      ∀ x ∈ R10.obsStrip Ps M_use,
        ‖ouRep ha₀ (dom0Incl ha₀ (β₀ • deriv φ_dom β₀)).1 x‖ +
        ‖ouRep ha₀ (dom0Incl ha₀ (β₀ • deriv φ_dom β₀)).2 x‖ ≤ C_ld * (a₀ + 1) ^ D_ld := by
    intro φ_dom lam_fn φ_i lam_i hφ_cd hlam_cd hφ_0 hlam_0 heig_b hlam_1 hφi_eig hmode hφi_n hφdot_n hhi_n x hx
    let φdot : H₀ := dom0Incl ha₀ (β₀ • deriv φ_dom β₀)
    have hlam_in : |lam_i| < r₀ := by dsimp only [r₀]; linarith only [hlam_1, ha800]
    have hlam_half : (lam_i : ℂ) ∈ closedBall (0 : ℂ) (r₀ / 2) := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      dsimp only [r₀]; linarith only [hlam_1, ha800]
    have hβ_eq := canon_deriv_eigen_eq ha₀ P.hδ L₀ (P.hLdot β₀ (Metric.mem_ball_self P.hδ)).1
      (fun w => Ldom_self hν1 hν2.le ha₀ w) hφ_cd hlam_cd hφ_0 hlam_0 heig_b
    have hdist : dist (lam_i : ℂ) 0 < r₀ := by
      rwa [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    have hQ_dot : φdot - rieszP R₀ 0 r₀ φdot =
        cauchyRes R₀ 0 r₀ (lam_i : ℂ) (β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ φ_i)) := by
      have h1 := congrArg (cauchyRes R₀ 0 r₀ (lam_i : ℂ)) hβ_eq
      have hLHS := cauchyRes_apply_sub HR₀ hr₀ hS0 hRc0 hdist (dom0ToDom ha₀ (β₀ • deriv φ_dom β₀))
      have hkill := cauchyRes_apply_eigen HR₀ hr₀ hS0 hRc0 hdist hdist φ_i hφi_eig
      change cauchyRes R₀ 0 r₀ (lam_i : ℂ) ((lam_i : ℂ) • φdot - L₀ (dom0ToDom ha₀ (β₀ • deriv φ_dom β₀))) =
        φdot - rieszP R₀ 0 r₀ φdot at hLHS
      rw [hLHS, map_sub, (cauchyRes R₀ 0 r₀ (lam_i : ℂ)).map_smul ((β₀ * deriv lam_fn β₀ : ℝ) : ℂ),
        hkill, smul_zero, sub_zero] at h1
      exact h1
    let Dφ : H₀ := (-dilOp ha₀ ⟨(φ_i : H₀).1, (Submodule.mem_prod.mp φ_i.2).1⟩,
                    -dilOp ha₀ ⟨(φ_i : H₀).2, (Submodule.mem_prod.mp φ_i.2).2⟩)
    let Mφ : H₀ := ((φ_i : H₀).1, 0)
    let h_i : Lp ℂ 2 (ouMeasure a₀) := Canon.reactionDerivOp K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ φ_i)
    have hLdot_split : β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ φ_i) =
        ((β₀ * deriv (Canon.a K K' ν) β₀ : ℝ) : ℂ) • Dφ +
        ((β₀ * deriv (Canon.mu K K' ν) β₀ : ℝ) : ℂ) • Mφ +
        R10.burnSource ν Pr₀ h_i := by
      have h := (P.hLdot β₀ (Metric.mem_ball_self P.hδ)).2.2 (dom0OfDom ha₀ φ_i)
      rw [dom0Incl_dom0OfDom, dom0Dil_apply, dom0ToDom_dom0OfDom] at h
      exact h
    let c₁ : ℂ := ψS φdot
    let c₂ : ℂ := ψA φdot
    let c₃ : ℂ := ((β₀ * deriv (Canon.a K K' ν) β₀ : ℝ) : ℂ)
    let c₄ : ℂ := ((β₀ * deriv (Canon.mu K K' ν) β₀ : ℝ) : ℂ)
    let U₃ : H₀ := cauchyRes R₀ 0 r₀ (lam_i : ℂ) Dφ
    let U₄ : H₀ := cauchyRes R₀ 0 r₀ (lam_i : ℂ) Mφ
    let U₅ : H₀ := cauchyRes R₀ 0 r₀ (lam_i : ℂ) (R10.burnSource ν Pr₀ h_i)
    have hdecomp : φdot = c₁ • (φS : H₀) + c₂ • (φA : H₀) + (c₃ • U₃ + c₄ • U₄ + U₅) := by
      calc φdot = rieszP R₀ 0 r₀ φdot + (φdot - rieszP R₀ 0 r₀ φdot) := by abel
        _ = c₁ • (φS : H₀) + c₂ • (φA : H₀) + (c₃ • U₃ + c₄ • U₄ + U₅) := by
          rw [hQ_dot, hP0_split φdot, hLdot_split, map_add, map_add, map_smul, map_smul]
    -- Form-domain memberships & pointwise bounds for each of the 5 pieces
    have hfd1 : R10.pairFormDomain ha₀ (φS : H₀) :=
      ⟨mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp φS.2).1⟩,
       mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp φS.2).2⟩⟩
    have hfd2 : R10.pairFormDomain ha₀ (φA : H₀) :=
      ⟨mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp φA.2).1⟩,
       mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp φA.2).2⟩⟩
    have hDr_at := (hDr_modes φ_i (by
      rcases hmode with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by rw [hlamS_dr_eq, ← h1]; change coupledLin ha₀ hν1 hν2.le Pr_dr.Vm Pr_dr.Bm (Pr_dr.Cm hν0) (Pr_dr.Rm hν0) φ_i = _; rw [hL_dr]; exact hφi_eig, h2⟩
      · exact Or.inr ⟨by rw [hlamA_dr_eq, ← h1]; change coupledLin ha₀ hν1 hν2.le Pr_dr.Vm Pr_dr.Bm (Pr_dr.Cm hν0) (Pr_dr.Rm hν0) φ_i = _; rw [hL_dr]; exact hφi_eig, h2⟩)).2 (lam_i : ℂ) hlam_half
    have hU₃_eq : reducedResOp R_dr' ((1 / 32 : ℝ) * a₀) (lam_i : ℂ) Dφ = U₃ := by
      change cauchyRes R_dr' 0 r₀ (lam_i : ℂ) Dφ = _; rw [hR_dr_c]
    have hfd3 : R10.pairFormDomain ha₀ U₃ := hU₃_eq ▸ hDr_at.1
    have hbd3 : ‖ouRep ha₀ U₃.1 x‖ + ‖ouRep ha₀ U₃.2 x‖ ≤ 4 * C_dr * (a₀ + 1) ^ D_dr := by
      have h : ‖ouRep ha₀ (reducedResOp R_dr' ((1 / 32 : ℝ) * a₀) (lam_i : ℂ) Dφ).1 x‖ +
          ‖ouRep ha₀ (reducedResOp R_dr' ((1 / 32 : ℝ) * a₀) (lam_i : ℂ) Dφ).2 x‖ ≤
          4 * C_dr * (a₀ + 1) ^ D_dr := hDr_at.2.2.1 x (by rw [hPs_dr_can]; exact hx)
      rw [hU₃_eq] at h; exact h
    have hOrd_at := hOrd_half (lam_i : ℂ) hlam_half Mφ
    have hU₄_eq : reducedResOp R_ord' ((1 / 32 : ℝ) * a₀) (lam_i : ℂ) Mφ = U₄ := by
      change cauchyRes R_ord' 0 r₀ (lam_i : ℂ) Mφ = _; rw [hR_ord_c]
    have hfd4 : R10.pairFormDomain ha₀ U₄ := hU₄_eq ▸ hOrd_at.1
    have hbd4 : ‖ouRep ha₀ U₄.1 x‖ + ‖ouRep ha₀ U₄.2 x‖ ≤
        4 * C_ord * (a₀ + 1) ^ D_ord * Real.sqrt Ps * ‖Mφ‖ := by
      have h : ‖ouRep ha₀ (reducedResOp R_ord' ((1 / 32 : ℝ) * a₀) (lam_i : ℂ) Mφ).1 x‖ +
          ‖ouRep ha₀ (reducedResOp R_ord' ((1 / 32 : ℝ) * a₀) (lam_i : ℂ) Mφ).2 x‖ ≤
          4 * (C_ord * (a₀ + 1) ^ D_ord) * Real.sqrt Ps_ord * ‖Mφ‖ :=
        hOrd_at.2.2 x (by rw [hPs_ord_can]; exact hx)
      rw [hPs_ord_can, hU₄_eq] at h; linarith only [h]
    have hBurn_at := hBurn_half (lam_i : ℂ) hlam_half h_i
    have hU₅_eq : cauchyRes R_bl' 0 ((1 / 32 : ℝ) * a₀) (lam_i : ℂ) (R10.burnSource ν Pr_bl h_i) = U₅ := by
      change cauchyRes R_bl' 0 r₀ (lam_i : ℂ) (R10.burnSource ν Pr_bl h_i) = U₅
      rw [hR_bl_c, hburn_bl]
    have hfd5 : R10.pairFormDomain ha₀ U₅ := hU₅_eq ▸ hBurn_at.2.1
    have hbd5 : ‖ouRep ha₀ U₅.1 x‖ + ‖ouRep ha₀ U₅.2 x‖ ≤ 4 * C_mix * C_rhs * (a₀ + 1) ^ (D_mix + k_rhs) := by
      have hx_Pb : x ∈ R10.obsStrip P_b (M_use + 1) := hstrip_sub hx
      have hnorm_p := R10.norm_pair_ouRep_le_stripSup hPb0 hfd5 hx_Pb
      have hy0_le : R10.stripSup ha₀ P_b (M_use + 1) U₅ ≤ R10.y0Norm ha₀ Pr_bl P_b (M_use + 1) U₅ := by
        unfold R10.y0Norm; linarith only [mul_nonneg (Real.rpow_pos_of_pos ha₀ (-(1 / 4 : ℝ))).le (norm_nonneg ((Pr_bl.SE.op : Lp ℂ 2 (ouMeasure a₀) →L[ℂ] Lp ℂ 2 (ouMeasure a₀)) U₅.1))]
      have hy0_bd : R10.y0Norm ha₀ Pr_bl P_b (M_use + 1) U₅ ≤ 2 * C_mix * a₀ ^ D_mix_r * ‖h_i‖ := by
        have h : R10.y0Norm ha₀ Pr_bl P_b (M_use + 1)
            (cauchyRes R_bl' 0 ((1 / 32 : ℝ) * a₀) (lam_i : ℂ) (R10.burnSource ν Pr_bl h_i)) ≤
            2 * C_mix * a₀ ^ D_mix_r * ‖h_i‖ := hBurn_at.2.2.1
        rw [hU₅_eq] at h; exact h
      have h12 : ‖ouRep ha₀ U₅.1 x‖ + ‖ouRep ha₀ U₅.2 x‖ ≤ 2 * ‖(ouRep ha₀ U₅.1 x, ouRep ha₀ U₅.2 x)‖ := by
        rw [Prod.norm_def]; linarith only [le_max_left ‖ouRep ha₀ U₅.1 x‖ ‖ouRep ha₀ U₅.2 x‖,
          le_max_right ‖ouRep ha₀ U₅.1 x‖ ‖ouRep ha₀ U₅.2 x‖]
      have ha_pow : a₀ ^ D_mix_r ≤ (a₀ + 1) ^ D_mix := by
        have h1 : a₀ ^ D_mix_r ≤ (a₀ + 1) ^ D_mix_r :=
          Real.rpow_le_rpow ha₀.le (by linarith only [ha800]) hDmix0
        have h2 : (a₀ + 1) ^ D_mix_r ≤ (a₀ + 1) ^ (D_mix : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le ha1 (by rw [hDmix_def]; exact Nat.le_ceil D_mix_r)
        rw [Real.rpow_natCast] at h2
        exact h1.trans h2
      calc ‖ouRep ha₀ U₅.1 x‖ + ‖ouRep ha₀ U₅.2 x‖
          ≤ 2 * (2 * C_mix * a₀ ^ D_mix_r * ‖h_i‖) := by linarith only [h12, hnorm_p, hy0_le, hy0_bd]
        _ = 4 * C_mix * (a₀ ^ D_mix_r * ‖h_i‖) := by ring
        _ ≤ 4 * C_mix * ((a₀ + 1) ^ D_mix * (C_rhs * (a₀ + 1) ^ k_rhs)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul ha_pow hhi_n (norm_nonneg _) (by positivity)) (by positivity)
        _ = 4 * C_mix * C_rhs * (a₀ + 1) ^ (D_mix + k_rhs) := by rw [pow_add]; ring
    -- Combine all 5 terms with `ouRep_comb5_bound_canon`
    have hcomb := ouRep_comb5_bound_canon ha₀ hx.1 (c₁ := c₁) (c₂ := c₂) (c₃ := c₃) (c₄ := c₄)
      hfd1 hfd2 hfd3 hfd4 hfd5
    rw [← hdecomp] at hcomb
    have hc1_bd : ‖c₁‖ ≤ C_proj * (C_wg + C_col) * (a₀ + 1) ^ (k_proj + max k_wg k_col) := by
      calc ‖ψS φdot‖ ≤ ‖ψS‖ * ‖φdot‖ := ψS.le_opNorm φdot
        _ ≤ (C_proj * (a₀ + 1) ^ k_proj) * ((C_wg + C_col) * (a₀ + 1) ^ (max k_wg k_col)) :=
            mul_le_mul Prj.hpsiS_n hφdot_n (norm_nonneg _) (by positivity)
        _ = C_proj * (C_wg + C_col) * (a₀ + 1) ^ (k_proj + max k_wg k_col) := by rw [pow_add]; ring
    have hc2_bd : ‖c₂‖ ≤ C_proj * (C_wg + C_col) * (a₀ + 1) ^ (k_proj + max k_wg k_col) := by
      calc ‖ψA φdot‖ ≤ ‖ψA‖ * ‖φdot‖ := ψA.le_opNorm φdot
        _ ≤ (C_proj * (a₀ + 1) ^ k_proj) * ((C_wg + C_col) * (a₀ + 1) ^ (max k_wg k_col)) :=
            mul_le_mul Prj.hpsiA_n hφdot_n (norm_nonneg _) (by positivity)
        _ = C_proj * (C_wg + C_col) * (a₀ + 1) ^ (k_proj + max k_wg k_col) := by rw [pow_add]; ring
    have hc3_bd : ‖c₃‖ ≤ 21 / 10 := by
      dsimp only [c₃]; rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith only [hvel.1], hvel.2.1⟩
    have hc4_bd : ‖c₄‖ ≤ 9 * Canon.mu K K' ν β₀ := by
      dsimp only [c₄]; rw [Complex.norm_real, Real.norm_eq_abs]; exact hvel.2.2.1
    have hMφ_n : ‖Mφ‖ ≤ (1 + KN) * (a₀ + 1) ^ 2 := by
      have h1 : ‖Mφ‖ = ‖(φ_i : H₀).1‖ := by dsimp only [Mφ]; rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
      exact h1.le.trans ((norm_fst_le (φ_i : H₀)).trans hφi_n)
    have hT12 : ‖c₁‖ * (‖ouRep ha₀ (φS : H₀).1 x‖ + ‖ouRep ha₀ (φS : H₀).2 x‖) +
        ‖c₂‖ * (‖ouRep ha₀ (φA : H₀).1 x‖ + ‖ouRep ha₀ (φA : H₀).2 x‖) ≤
        2 * C_proj * (C_wg + C_col) * N_mode * (a₀ + 1) ^ D_ld := by
      have hk : k_proj + max k_wg k_col + 22 ≤ D_ld := by rw [hDld_def]; exact le_max_left _ _
      have ht1 : ‖c₁‖ * (‖ouRep ha₀ (φS : H₀).1 x‖ + ‖ouRep ha₀ (φS : H₀).2 x‖) ≤
          C_proj * (C_wg + C_col) * N_mode * (a₀ + 1) ^ D_ld :=
        calc _ ≤ (C_proj * (C_wg + C_col) * (a₀ + 1) ^ (k_proj + max k_wg k_col)) * (N_mode * (a₀ + 1) ^ 22) :=
              mul_le_mul hc1_bd (hφS_loc_bd x hx) (by positivity) (by positivity)
          _ = C_proj * (C_wg + C_col) * N_mode * (a₀ + 1) ^ (k_proj + max k_wg k_col + 22) := by rw [pow_add]; ring
          _ ≤ C_proj * (C_wg + C_col) * N_mode * (a₀ + 1) ^ D_ld :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 hk) (by positivity)
      have ht2 : ‖c₂‖ * (‖ouRep ha₀ (φA : H₀).1 x‖ + ‖ouRep ha₀ (φA : H₀).2 x‖) ≤
          C_proj * (C_wg + C_col) * N_mode * (a₀ + 1) ^ D_ld :=
        calc _ ≤ (C_proj * (C_wg + C_col) * (a₀ + 1) ^ (k_proj + max k_wg k_col)) * (N_mode * (a₀ + 1) ^ 22) :=
              mul_le_mul hc2_bd (hφA_loc_bd x hx) (by positivity) (by positivity)
          _ = C_proj * (C_wg + C_col) * N_mode * (a₀ + 1) ^ (k_proj + max k_wg k_col + 22) := by rw [pow_add]; ring
          _ ≤ C_proj * (C_wg + C_col) * N_mode * (a₀ + 1) ^ D_ld :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 hk) (by positivity)
      linarith only [ht1, ht2]
    have hT3 : ‖c₃‖ * (‖ouRep ha₀ U₃.1 x‖ + ‖ouRep ha₀ U₃.2 x‖) ≤
        (21 / 10) * (4 * C_dr) * (a₀ + 1) ^ D_ld := by
      have hk : D_dr ≤ D_ld := by rw [hDld_def]; exact (le_max_left _ _).trans (le_max_right _ _)
      calc _ ≤ (21 / 10) * (4 * C_dr * (a₀ + 1) ^ D_dr) :=
            mul_le_mul hc3_bd hbd3 (by positivity) (by positivity)
        _ = (21 / 10) * (4 * C_dr) * (a₀ + 1) ^ D_dr := by ring
        _ ≤ (21 / 10) * (4 * C_dr) * (a₀ + 1) ^ D_ld :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 hk) (by positivity)
    have hT4 : ‖c₄‖ * (‖ouRep ha₀ U₄.1 x‖ + ‖ouRep ha₀ U₄.2 x‖) ≤
        36 * C_ord * (2 * 14400 * 10 ^ 5 * 480) * (1 + KN) * (a₀ + 1) ^ D_ld := by
      have hk : D_ord + 11 ≤ D_ld := by
        rw [hDld_def]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      calc _ ≤ (9 * Canon.mu K K' ν β₀) * (4 * C_ord * (a₀ + 1) ^ D_ord * Real.sqrt Ps * ((1 + KN) * (a₀ + 1) ^ 2)) :=
            mul_le_mul hc4_bd (hbd4.trans (mul_le_mul_of_nonneg_left hMφ_n (by positivity))) (by positivity) (by positivity)
        _ = 4 * C_ord * (1 + KN) * (a₀ + 1) ^ D_ord * (a₀ + 1) ^ 2 * (9 * Canon.mu K K' ν β₀ * Real.sqrt Ps) := by ring
        _ ≤ 4 * C_ord * (1 + KN) * (a₀ + 1) ^ D_ord * (a₀ + 1) ^ 2 * (9 * (2 * 14400 * 10 ^ 5 * 480) * (a₀ + 1) ^ 9) :=
            mul_le_mul_of_nonneg_left hμ_sqPs (by positivity)
        _ = 36 * C_ord * (2 * 14400 * 10 ^ 5 * 480) * (1 + KN) * ((a₀ + 1) ^ D_ord * (a₀ + 1) ^ 11) := by ring
        _ = 36 * C_ord * (2 * 14400 * 10 ^ 5 * 480) * (1 + KN) * (a₀ + 1) ^ (D_ord + 11) := by rw [← pow_add]
        _ ≤ 36 * C_ord * (2 * 14400 * 10 ^ 5 * 480) * (1 + KN) * (a₀ + 1) ^ D_ld :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 hk) (by positivity)
    have hT5 : ‖ouRep ha₀ U₅.1 x‖ + ‖ouRep ha₀ U₅.2 x‖ ≤ 4 * C_mix * C_rhs * (a₀ + 1) ^ D_ld := by
      have hk : D_mix + k_rhs ≤ D_ld := by
        rw [hDld_def]; exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      exact hbd5.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 hk) (by positivity))
    have hsum : (2 * C_proj * (C_wg + C_col) * N_mode + (21 / 10) * (4 * C_dr) +
        36 * C_ord * (2 * 14400 * 10 ^ 5 * 480) * (1 + KN) + 4 * C_mix * C_rhs) * (a₀ + 1) ^ D_ld =
        C_ld * (a₀ + 1) ^ D_ld := by rw [hCld_def]
    linarith only [hcomb, hT12, hT3, hT4, hT5, hsum]
  -- Apply `hstrip_of_mode` to `φ_s` and `φ_a`
  have hφS_dot_n : ‖dom0Incl ha₀ (β₀ • deriv φ_s β₀)‖ ≤ (C_wg + C_col) * (a₀ + 1) ^ (max k_wg k_col) := by
    have h1 : ‖dom0Incl ha₀ (β₀ • deriv φ_s β₀)‖ ≤ C_wg * (a₀ + 1) ^ k_wg := by
      linarith only [W.hwg_bd, norm_nonneg (ψS (dom0Incl ha₀ (β₀ • deriv φ_s β₀))),
        norm_nonneg (β₀ • deriv ψ_s β₀)]
    exact h1.trans (mul_le_mul (by linarith only [hCcol0]) (pow_le_pow_right₀ ha1 (le_max_left _ _))
      (by positivity) (by positivity))
  have hφA_dot_n : ‖dom0Incl ha₀ (β₀ • deriv φ_a β₀)‖ ≤ (C_wg + C_col) * (a₀ + 1) ^ (max k_wg k_col) :=
    W.hcol_A_bd.trans (mul_le_mul (by linarith only [hCwg0]) (pow_le_pow_right₀ ha1 (le_max_right _ _))
      (by positivity) (by positivity))
  have hhs_n : ‖Canon.reactionDerivOp K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ φS)‖ ≤ C_rhs * (a₀ + 1) ^ k_rhs := by
    linarith only [Prj.hRHS_S.2, norm_nonneg (((β₀ * deriv (Canon.a K K' ν) β₀ : ℝ) : ℂ) •
      (-dom0Dil ha₀ (dom0OfDom ha₀ φS)) + ((β₀ * deriv (Canon.mu K K' ν) β₀ : ℝ) : ℂ) • ((φS : H₀).1, 0))]
  have hha_n : ‖Canon.reactionDerivOp K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ φA)‖ ≤ C_rhs * (a₀ + 1) ^ k_rhs := by
    linarith only [Prj.hRHS_A.2, norm_nonneg (((β₀ * deriv (Canon.a K K' ν) β₀ : ℝ) : ℂ) •
      (-dom0Dil ha₀ (dom0OfDom ha₀ φA)) + ((β₀ * deriv (Canon.mu K K' ν) β₀ : ℝ) : ℂ) • ((φA : H₀).1, 0))]
  have hlocS_M : ∀ x ∈ R10.obsStrip Ps M_use,
      ‖ouRep ha₀ (dom0Incl ha₀ (β₀ • deriv φ_s β₀)).1 x‖ +
      ‖ouRep ha₀ (dom0Incl ha₀ (β₀ • deriv φ_s β₀)).2 x‖ ≤ C_ld * (a₀ + 1) ^ D_ld :=
    hstrip_of_mode φ_s (Canon.lamS K K' ν) φS (Canon.lamS K K' ν β₀)
      W.hphiS_cd P.hlamS_cd W.hphiS_0 rfl (fun t ht => (W.hball t ht).2.1)
      hlamS_le1 hφS_eig (Or.inl ⟨rfl, hφS_nle⟩)
      (hφS_nle.trans (by nlinarith only [ha1, hKN0])) hφS_dot_n hhs_n
  have hlocA_M : ∀ x ∈ R10.obsStrip Ps M_use,
      ‖ouRep ha₀ (dom0Incl ha₀ (β₀ • deriv φ_a β₀)).1 x‖ +
      ‖ouRep ha₀ (dom0Incl ha₀ (β₀ • deriv φ_a β₀)).2 x‖ ≤ C_ld * (a₀ + 1) ^ D_ld :=
    hstrip_of_mode φ_a (Canon.lamA K K' ν) φA (Canon.lamA K K' ν β₀)
      P.hphiA_cd P.hlamA_cd P.hphiA_0 rfl (fun t ht => (P.hphiA_ball t ht).1)
      hlamA_le1 hφA_eig (Or.inr ⟨rfl, hφA_0⟩)
      (hφA_n.trans (mul_le_mul_of_nonneg_right (show KN ≤ 1 + KN by linarith only) (sq_nonneg (a₀ + 1)))) hφA_dot_n hha_n
  have hCld_le_C : C_ld * (a₀ + 1) ^ D_ld ≤ C * (a₀ + 1) ^ D := by
    have hC1 : C_ld ≤ C := by rw [hC_def]; linarith only [le_max_left C_ld (C_pin * (N_mode + 2 * C_ld))]
    have hD1 : D_ld ≤ D := by rw [hD_def]; exact le_max_right 22 D_ld
    exact mul_le_mul hC1 (pow_le_pow_right₀ ha1 hD1) (by positivity) hC0.le
  have hobs_sub : R10.obsStrip Ps K_strip ⊆ R10.obsStrip Ps M_use := fun x hx =>
    ⟨hx.1, hx.2.trans (mul_le_mul_of_nonneg_right hKM (by linarith only [hlogPs4]))⟩
  have hlocS : ∀ x ∈ R10.obsStrip Ps K_strip,
      ‖ouRep ha₀ (dom0Incl ha₀ (β₀ • deriv φ_s β₀)).1 x‖ +
      ‖ouRep ha₀ (dom0Incl ha₀ (β₀ • deriv φ_s β₀)).2 x‖ ≤ C * (a₀ + 1) ^ D := fun x hx =>
    (hlocS_M x (hobs_sub hx)).trans hCld_le_C
  have hlocA : ∀ x ∈ R10.obsStrip Ps K_strip,
      ‖ouRep ha₀ (dom0Incl ha₀ (β₀ • deriv φ_a β₀)).1 x‖ +
      ‖ouRep ha₀ (dom0Incl ha₀ (β₀ • deriv φ_a β₀)).2 x‖ ≤ C * (a₀ + 1) ^ D := fun x hx =>
    (hlocA_M x (hobs_sub hx)).trans hCld_le_C
  have hsupS : R10.stripSup ha₀ Ps K_strip (dom0Incl ha₀ (β₀ • deriv φ_s β₀)) ≤ C * (a₀ + 1) ^ D :=
    R10.stripSup_le (by positivity) fun x hx =>
      ⟨by linarith only [hlocS x hx, norm_nonneg (ouRep ha₀ (dom0Incl ha₀ (β₀ • deriv φ_s β₀)).2 x)],
       by linarith only [hlocS x hx, norm_nonneg (ouRep ha₀ (dom0Incl ha₀ (β₀ • deriv φ_s β₀)).1 x)]⟩
  have hsupA : R10.stripSup ha₀ Ps K_strip (dom0Incl ha₀ (β₀ • deriv φ_a β₀)) ≤ C * (a₀ + 1) ^ D :=
    R10.stripSup_le (by positivity) fun x hx =>
      ⟨by linarith only [hlocA x hx, norm_nonneg (ouRep ha₀ (dom0Incl ha₀ (β₀ • deriv φ_a β₀)).2 x)],
       by linarith only [hlocA x hx, norm_nonneg (ouRep ha₀ (dom0Incl ha₀ (β₀ • deriv φ_a β₀)).1 x)]⟩
  -- Shrink `δ` to `min δ_w (1 / 4)` and identify `Canon.pinDom = ℓ_p'` on `ball β₀ δ`
  let δ : ℝ := min δ_w (1 / 4)
  have hδ : 0 < δ := lt_min P.hδ (by norm_num)
  have hδ_le_w : δ ≤ δ_w := min_le_left _ _
  have hδ_le_q : δ ≤ 1 / 4 := min_le_right _ _
  have hpin_eq : ∀ t ∈ ball β₀ δ, ℓ t = ℓ_p' t := fun t ht => by
    obtain ⟨hP, _, hℓt, _, _⟩ := hℓ_ball t (Metric.ball_subset_ball hδ_le_q ht)
    have hraw : Canon.pinRawDom K K' ω ν β₀ t = R10.pinRawCLM a₀ ω (Canon.Pb K K' ν t) hP hω hωs :=
      pinRawDom_eq_pinRawCLM hP hω hωs
    change (((R10.pinNormDenom ω (Canon.Pb K K' ν t) (asmW' K K' t ν (mZero K K' t ν)))⁻¹ : ℝ) : ℂ) •
      Canon.pinRawDom K K' ω ν β₀ t = ℓ_p' t
    rw [hraw]
    exact hℓt.symm
  have hpin_ev : ℓ =ᶠ[𝓝 β₀] ℓ_p' :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)) hpin_eq
  have hpin_ball : ∀ t ∈ ball β₀ δ, DifferentiableAt ℝ ℓ t := fun t ht => by
    have h1 := (hℓ_ball t (Metric.ball_subset_ball hδ_le_q ht)).2.2.2.2
    have hev : ℓ =ᶠ[𝓝 t] ℓ_p' := Filter.mem_of_superset (isOpen_ball.mem_nhds ht) hpin_eq
    exact h1.congr_of_eventuallyEq hev
  have hpin_hd : HasDerivAt ℓ ℓ'_p' β₀ := hℓ_hd.congr_of_eventuallyEq hpin_ev
  have hpin_d : DifferentiableAt ℝ ℓ β₀ := hpin_hd.differentiableAt
  have hpin_dc : ContinuousAt (deriv ℓ) β₀ := by
    have hev : deriv ℓ =ᶠ[𝓝 β₀] deriv ℓ_p' := hpin_ev.deriv
    exact hℓ'_cont.congr hev.symm
  have hpin_0 : ℓ β₀ = R10.pinCLM a₀ ω P_b (asmW' K K' β₀ ν (mZero K K' β₀ ν)) hPb0 hω hωs := by
    have hraw : Canon.pinRawDom K K' ω ν β₀ β₀ = R10.pinRawCLM a₀ ω P_b hPb0 hω hωs :=
      pinRawDom_eq_pinRawCLM hPb0 hω hωs
    unfold ℓ Canon.pinDom R10.pinCLM; rw [hraw]
  -- Modal pin coefficients `c_s, c_a`
  have hc_of_mode : ∀ (φ_dom : ℝ → dom0Submodule ha₀) (φ_i : (ouDomain ha₀).prod (ouDomain ha₀)),
      ContDiffOn ℝ 1 φ_dom (ball β₀ δ_w) →
      φ_dom β₀ = dom0OfDom ha₀ φ_i →
      star (φ_i : H₀) = φ_i →
      (∀ x ∈ R10.obsStrip Ps M_use,
        ‖ouRep ha₀ (φ_i : H₀).1 x‖ + ‖ouRep ha₀ (φ_i : H₀).2 x‖ ≤ N_mode * (a₀ + 1) ^ 22) →
      (∀ x ∈ R10.obsStrip Ps M_use,
        ‖ouRep ha₀ (dom0Incl ha₀ (β₀ • deriv φ_dom β₀)).1 x‖ +
        ‖ouRep ha₀ (dom0Incl ha₀ (β₀ • deriv φ_dom β₀)).2 x‖ ≤ C_ld * (a₀ + 1) ^ D_ld) →
      let c_fn : ℝ → ℂ := fun t => ℓ t (dom0Incl ha₀ (φ_dom t))
      DifferentiableAt ℝ c_fn β₀ ∧
      ContinuousAt (deriv c_fn) β₀ ∧
      (c_fn β₀).im = 0 ∧
      ‖c_fn β₀‖ + ‖Canon.pin K K' ω ν β₀ (dom0Incl ha₀ (β₀ • deriv φ_dom β₀))‖ +
        ‖β₀ • deriv c_fn β₀‖ ≤ C * (a₀ + 1) ^ D / P_b := by
    intro φ_dom φ_i hφ_cd hφ_0 hφ_star hφ_loc hφd_loc c_fn
    have hnhds_d : ball β₀ δ ∈ 𝓝 β₀ := isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)
    have hv_cd : ContDiffOn ℝ 1 (fun t => dom0Incl ha₀ (φ_dom t)) (ball β₀ δ) :=
      ((dom0Incl ha₀).restrictScalars ℝ).contDiff.comp_contDiffOn (hφ_cd.mono (Metric.ball_subset_ball hδ_le_w))
    have hv_hd : HasDerivAt (fun t => dom0Incl ha₀ (φ_dom t)) (dom0Incl ha₀ (deriv φ_dom β₀)) β₀ :=
      hasDerivAt_clm_map (dom0Incl ha₀)
        (((hφ_cd.mono (Metric.ball_subset_ball hδ_le_w)).contDiffAt hnhds_d).differentiableAt one_ne_zero).hasDerivAt
    have hc_hd : HasDerivAt c_fn (ℓ'_p' (dom0Incl ha₀ (φ_dom β₀)) + ℓ β₀ (dom0Incl ha₀ (deriv φ_dom β₀))) β₀ :=
      hasDerivAt_clm_apply_clm hpin_hd hv_hd
    have hc_dc : ContinuousAt (deriv c_fn) β₀ :=
      continuousAt_deriv_clm_apply_canon hδ hpin_ball hpin_dc hv_cd
    have hc_im : (c_fn β₀).im = 0 := by
      dsimp only [c_fn]; rw [hφ_0, dom0Incl_dom0OfDom, hpin_0]
      exact pinCLM_im_eq_zero_of_star_canon hPb0 hω hωs hφ_star
    have h1 : ‖ℓ_p' β₀ (φ_i : H₀)‖ + ‖(β₀ • ℓ'_p') (φ_i : H₀)‖ ≤ C_pin * (N_mode * (a₀ + 1) ^ 22) / P_b :=
      hℓ_loc (φ_i : H₀) (N_mode * (a₀ + 1) ^ 22)
        (mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp φ_i.2).2⟩) fun x hx => by
          have h0 := hφ_loc x (hpin_sub x hx)
          change ‖ouRep ha₀ (φ_i : H₀).2 x‖ ≤ N_mode * (a₀ + 1) ^ 22
          linarith only [h0, norm_nonneg (ouRep ha₀ (φ_i : H₀).1 x)]
    have h2 : ‖ℓ_p' β₀ (dom0Incl ha₀ (β₀ • deriv φ_dom β₀))‖ +
        ‖(β₀ • ℓ'_p') (dom0Incl ha₀ (β₀ • deriv φ_dom β₀))‖ ≤ C_pin * (C_ld * (a₀ + 1) ^ D_ld) / P_b :=
      hℓ_loc (dom0Incl ha₀ (β₀ • deriv φ_dom β₀)) (C_ld * (a₀ + 1) ^ D_ld)
        (mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp (dom0ToDom ha₀ (β₀ • deriv φ_dom β₀)).2).2⟩)
        fun x hx => by
          have h0 := hφd_loc x (hpin_sub x hx)
          change ‖ouRep ha₀ (dom0Incl ha₀ (β₀ • deriv φ_dom β₀)).2 x‖ ≤ C_ld * (a₀ + 1) ^ D_ld
          linarith only [h0, norm_nonneg (ouRep ha₀ (dom0Incl ha₀ (β₀ • deriv φ_dom β₀)).1 x)]
    have hℓβ_eq : ℓ β₀ = ℓ_p' β₀ := hpin_eq β₀ (Metric.mem_ball_self hδ)
    have hdot_eq : β₀ • deriv c_fn β₀ = (β₀ • ℓ'_p') (φ_i : H₀) +
        ℓ_p' β₀ (dom0Incl ha₀ (β₀ • deriv φ_dom β₀)) := by
      rw [hc_hd.deriv, hφ_0, dom0Incl_dom0OfDom, hℓβ_eq, smul_add]
      congr 1
      rw [(dom0Incl ha₀).map_smul_of_tower, (ℓ_p' β₀).map_smul_of_tower]
    have hdot_le : ‖β₀ • deriv c_fn β₀‖ ≤
        ‖(β₀ • ℓ'_p') (φ_i : H₀)‖ + ‖ℓ_p' β₀ (dom0Incl ha₀ (β₀ • deriv φ_dom β₀))‖ := by
      rw [hdot_eq]; exact norm_add_le _ _
    have hpin_self : Canon.pin K K' ω ν β₀ = ℓ_p' β₀ := (pinDom_self (K := K) (K' := K') ω ν β₀).symm.trans hℓβ_eq
    have hc_val : c_fn β₀ = ℓ_p' β₀ (φ_i : H₀) := by dsimp only [c_fn]; rw [hφ_0, dom0Incl_dom0OfDom, hℓβ_eq]
    have hp22 : (a₀ + 1) ^ 22 ≤ (a₀ + 1) ^ D := pow_le_pow_right₀ ha1 (by rw [hD_def]; exact le_max_left 22 D_ld)
    have hpD : (a₀ + 1) ^ D_ld ≤ (a₀ + 1) ^ D := pow_le_pow_right₀ ha1 (by rw [hD_def]; exact le_max_right 22 D_ld)
    have hC_ge : C_pin * (N_mode + 2 * C_ld) ≤ C := by
      rw [hC_def]; linarith only [le_max_right C_ld (C_pin * (N_mode + 2 * C_ld))]
    have hbd : ‖c_fn β₀‖ + ‖Canon.pin K K' ω ν β₀ (dom0Incl ha₀ (β₀ • deriv φ_dom β₀))‖ +
        ‖β₀ • deriv c_fn β₀‖ ≤ C * (a₀ + 1) ^ D / P_b := by
      rw [hc_val, hpin_self]
      have h2' : ‖ℓ_p' β₀ (dom0Incl ha₀ (β₀ • deriv φ_dom β₀))‖ ≤ C_pin * (C_ld * (a₀ + 1) ^ D_ld) / P_b := by
        linarith only [h2, norm_nonneg ((β₀ • ℓ'_p') (dom0Incl ha₀ (β₀ • deriv φ_dom β₀)))]
      have hsum : ‖ℓ_p' β₀ (φ_i : H₀)‖ + ‖ℓ_p' β₀ (dom0Incl ha₀ (β₀ • deriv φ_dom β₀))‖ +
          ‖β₀ • deriv c_fn β₀‖ ≤
          (C_pin * N_mode * (a₀ + 1) ^ 22 + 2 * C_pin * C_ld * (a₀ + 1) ^ D_ld) / P_b := by
        have h := add_le_add h1 (mul_le_mul_of_nonneg_left h2' zero_le_two)
        have e : C_pin * (N_mode * (a₀ + 1) ^ 22) / P_b + 2 * (C_pin * (C_ld * (a₀ + 1) ^ D_ld) / P_b) =
            (C_pin * N_mode * (a₀ + 1) ^ 22 + 2 * C_pin * C_ld * (a₀ + 1) ^ D_ld) / P_b := by ring
        linarith only [h, hdot_le, e]
      have hnum : C_pin * N_mode * (a₀ + 1) ^ 22 + 2 * C_pin * C_ld * (a₀ + 1) ^ D_ld ≤ C * (a₀ + 1) ^ D := by
        calc _ ≤ C_pin * N_mode * (a₀ + 1) ^ D + 2 * C_pin * C_ld * (a₀ + 1) ^ D :=
              add_le_add (mul_le_mul_of_nonneg_left hp22 (by positivity))
                (mul_le_mul_of_nonneg_left hpD (by positivity))
          _ = C_pin * (N_mode + 2 * C_ld) * (a₀ + 1) ^ D := by ring
          _ ≤ C * (a₀ + 1) ^ D := mul_le_mul_of_nonneg_right hC_ge (by positivity)
      exact hsum.trans (div_le_div_of_nonneg_right hnum hPb0.le)
    exact ⟨hc_hd.differentiableAt, hc_dc, hc_im, hbd⟩
  obtain ⟨hcs_d, hcs_dc, hcs_im, hcS_Pb⟩ := hc_of_mode φ_s φS W.hphiS_cd W.hphiS_0 hφS_star hφS_loc_bd hlocS_M
  obtain ⟨hca_d, hca_dc, hca_im, hcA_Pb⟩ := hc_of_mode φ_a φA P.hphiA_cd P.hphiA_0 hφA_star hφA_loc_bd hlocA_M
  have hPb_to_Ps : C * (a₀ + 1) ^ D / P_b ≤ 2 * C * (a₀ + 1) ^ D / Ps := by
    rw [div_le_div_iff₀ hPb0 hPs0]
    calc C * (a₀ + 1) ^ D * Ps ≤ C * (a₀ + 1) ^ D * (2 * P_b) := mul_le_mul_of_nonneg_left hPs_le_2Pb (by positivity)
      _ = 2 * C * (a₀ + 1) ^ D * P_b := by ring
  have hrow_s_bd : ‖ψS‖ + ‖β₀ • deriv ψ_s β₀‖ ≤ C_row * (a₀ + 1) ^ D_row := by
    have h1 : ‖ψS‖ ≤ C_proj * (a₀ + 1) ^ D_row :=
      Prj.hpsiS_n.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 (by rw [hDrow_def]; exact le_max_left _ _)) hCproj0)
    have h2 : ‖β₀ • deriv ψ_s β₀‖ ≤ C_row_c * (a₀ + 1) ^ D_row :=
      hψs_dot_r.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 (by rw [hDrow_def]; exact le_max_right _ _)) hCrowc0)
    rw [hCrow_def]; linarith only [h1, h2]
  have hrow_a_bd : ‖ψA‖ + ‖β₀ • deriv ℓ_a β₀‖ ≤ C_row * (a₀ + 1) ^ D_row := by
    have h1 : ‖ψA‖ ≤ C_proj * (a₀ + 1) ^ D_row :=
      Prj.hpsiA_n.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 (by rw [hDrow_def]; exact le_max_left _ _)) hCproj0)
    have h2 : ‖β₀ • deriv ℓ_a β₀‖ ≤ C_row_c * (a₀ + 1) ^ D_row :=
      hℓa_dot_r.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 (by rw [hDrow_def]; exact le_max_right _ _)) hCrowc0)
    rw [hCrow_def]; linarith only [h1, h2]
  have hW_mono : CanonWeakGaugeAt K K' (N₀ := N₀) C_red C_rhs C_proj C_wg C_col
      k_red k_rhs k_proj k_wg k_col β₀ hν1 hν2 ha₀ δ :=
    ⟨Prj.mono hδ hδ_le_w, W.hphiS_cd.mono (Metric.ball_subset_ball hδ_le_w),
      W.hpsiS_cd.mono (Metric.ball_subset_ball hδ_le_w), W.hphiS_0, W.hpsiS_0,
      fun t ht => W.hball t (Metric.ball_subset_ball hδ_le_w ht), W.hcancel_S, W.hwg_bd, W.hcol_A_bd⟩
  exact ⟨ha₀, δ, ⟨hW_mono, hPs0, hPb0, hPs_le_2Pb, hPb_le_2Ps, hpin_ball, hpin_d, hpin_dc,
    hrow_s_bd, hrow_a_bd, hlocS, hlocA, hsupS, hsupA,
    hcs_d, hcs_dc, hcs_im, hca_d, hca_dc, hca_im,
    hcS_Pb, hcA_Pb, hcS_Pb.trans hPb_to_Ps, hcA_Pb.trans hPb_to_Ps⟩⟩

/-- **Item 6 — Theorem `pinmodesv4:theorem` (Canonical Rule-5 statement)**:
for the named moving columns `Canon.phiSdom`, `Canon.phiAdom`, named moving pin `Canon.pinDom`,
and named modal pin coefficients `Canon.cDom`:
`sup_{I_K} |φ̇_i| ≤ C (a₀ + 1)^D` and `(pinmodesv4:c)` for both `i ∈ {s, amp}`, with existential
binders strictly constants, proofs, and `δ`. -/
theorem pinmodesv4_theorem_canon (hF : ColdFamily K K') {ν N₀ K_strip : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) (hK_strip : 0 ≤ K_strip)
    {ω ω' : ℝ → ℝ} (hω : Continuous ω) (hω' : Continuous ω') (hωd : ∀ η, HasDerivAt ω (ω' η) η)
    (hωs : ∀ η, 1 ≤ |η| → ω η = 0) (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ (C C_row : ℝ) (D D_row : ℕ), 0 < C ∧ 0 ≤ C_row ∧ ∃ β_min : ℝ, ∀ β₀ ≥ β_min,
      ∃ (ha₀ : 0 < Canon.a K K' ν β₀) (δ : ℝ),
        let a₀ := Canon.a K K' ν β₀
        let Ps := Canon.Ps K K' ν β₀
        let P_b := Canon.Pb K K' ν β₀
        let φ_s := Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀
        let φ_a := Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀
        let c_s : ℝ → ℂ := fun t => Canon.cDom K K' ω ν N₀ β₀ hν1 hν2.le ha₀ t 0
        let c_a : ℝ → ℂ := fun t => Canon.cDom K K' ω ν N₀ β₀ hν1 hν2.le ha₀ t 1
        0 < δ ∧ 0 < Ps ∧ 0 < P_b ∧
        (∀ t ∈ ball β₀ δ, DifferentiableAt ℝ (Canon.pinDom K K' ω ν β₀) t) ∧
        ContinuousAt (deriv (Canon.pinDom K K' ω ν β₀)) β₀ ∧
        ‖Canon.psiS K K' ν β₀ hν1 hν2.le ha₀‖ +
          ‖β₀ • deriv (Canon.psiSdom K K' ν β₀ hν1 hν2.le ha₀) β₀‖ ≤ C_row * (a₀ + 1) ^ D_row ∧
        ‖Canon.psiA K K' ν β₀ hν1 hν2.le ha₀‖ +
          ‖β₀ • deriv (Canon.ellAdom K K' ν N₀ β₀ hν1 hν2.le ha₀) β₀‖ ≤ C_row * (a₀ + 1) ^ D_row ∧
        (∀ x ∈ R10.obsStrip Ps K_strip,
          ‖ouRep ha₀ (dom0Incl ha₀ (β₀ • deriv φ_s β₀)).1 x‖ +
          ‖ouRep ha₀ (dom0Incl ha₀ (β₀ • deriv φ_s β₀)).2 x‖ ≤ C * (a₀ + 1) ^ D) ∧
        (∀ x ∈ R10.obsStrip Ps K_strip,
          ‖ouRep ha₀ (dom0Incl ha₀ (β₀ • deriv φ_a β₀)).1 x‖ +
          ‖ouRep ha₀ (dom0Incl ha₀ (β₀ • deriv φ_a β₀)).2 x‖ ≤ C * (a₀ + 1) ^ D) ∧
        R10.stripSup ha₀ Ps K_strip (dom0Incl ha₀ (β₀ • deriv φ_s β₀)) ≤ C * (a₀ + 1) ^ D ∧
        R10.stripSup ha₀ Ps K_strip (dom0Incl ha₀ (β₀ • deriv φ_a β₀)) ≤ C * (a₀ + 1) ^ D ∧
        DifferentiableAt ℝ c_s β₀ ∧ ContinuousAt (deriv c_s) β₀ ∧ (c_s β₀).im = 0 ∧
        DifferentiableAt ℝ c_a β₀ ∧ ContinuousAt (deriv c_a) β₀ ∧ (c_a β₀).im = 0 ∧
        ‖c_s β₀‖ + ‖Canon.pin K K' ω ν β₀ (dom0Incl ha₀ (β₀ • deriv φ_s β₀))‖ +
          ‖β₀ • deriv c_s β₀‖ ≤ C * (a₀ + 1) ^ D / P_b ∧
        ‖c_a β₀‖ + ‖Canon.pin K K' ω ν β₀ (dom0Incl ha₀ (β₀ • deriv φ_a β₀))‖ +
          ‖β₀ • deriv c_a β₀‖ ≤ C * (a₀ + 1) ^ D / P_b ∧
        ‖c_s β₀‖ + ‖Canon.pin K K' ω ν β₀ (dom0Incl ha₀ (β₀ • deriv φ_s β₀))‖ +
          ‖β₀ • deriv c_s β₀‖ ≤ 2 * C * (a₀ + 1) ^ D / Ps ∧
        ‖c_a β₀‖ + ‖Canon.pin K K' ω ν β₀ (dom0Incl ha₀ (β₀ • deriv φ_a β₀))‖ +
          ‖β₀ • deriv c_a β₀‖ ≤ 2 * C * (a₀ + 1) ^ D / Ps := by
  obtain ⟨_, _, _, _, _, C, C_row, _, _, _, _, _, D, D_row,
    _, _, _, _, _, hC0, hCrow0, β_min, hpm⟩ :=
    canon_pinmodes_bundle hF hν1 hν2 hN₀ hK_strip hω hω' hωd hωs hd₀
  refine ⟨C, C_row, D, D_row, hC0, hCrow0, β_min, fun β₀ hβ₀ => ?_⟩
  obtain ⟨ha₀, δ, M⟩ := hpm β₀ hβ₀
  exact ⟨ha₀, δ, M.hwg.hproj.hdom.hδ, M.hPs0, M.hPb0, M.hpin_ball, M.hpin_dc,
    M.hrow_s_bd, M.hrow_a_bd, M.hlocS, M.hlocA, M.hsupS, M.hsupA,
    M.hcs_d, M.hcs_dc, M.hcs_im, M.hca_d, M.hca_dc, M.hca_im,
    M.hcS_Pb, M.hcA_Pb, M.hcS_Ps, M.hcA_Ps⟩

end PinModesCanon

/-! ### Section 3: Item 7a — `pinmodesv4:b` (`Canon.bDom`) -/

section PinModesBCanon

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 1200000 in
/-- Atomic-`a` engine for differentiating `b(t) = (2 μ(t) / (λ(t) - 2 a(t))) * ψ(t)(F₀(t))`. -/
private lemma canon_b_deriv_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a β δ μ P_b lam C_lam C_row C_F0 : ℝ} {D_lam D_row : ℕ}
    (ha800 : 800 ≤ a) (hδ : 0 < δ) (hμ0 : 0 < μ) (hPb0 : 0 < P_b) (hlam_le1 : |lam| ≤ 1)
    (hClam0 : 0 ≤ C_lam) (hCrow0 : 0 ≤ C_row) (hCF0 : 0 ≤ C_F0)
    {a_fn μ_fn lam_fn : ℝ → ℝ} {ψ_fn : ℝ → E →L[ℂ] ℂ} {F₀_fn : ℝ → E}
    (ha_cd : ContDiffOn ℝ 1 a_fn (ball β δ))
    (hμ_cd : ContDiffOn ℝ 1 μ_fn (ball β δ))
    (hlam_cd : ContDiffOn ℝ 1 lam_fn (ball β δ))
    (hψ_cd : ContDiffOn ℝ 1 ψ_fn (ball β δ))
    (hF0_cd : ContDiffOn ℝ 1 F₀_fn (ball β δ))
    (ha_at : a_fn β = a) (hμ_at : μ_fn β = μ) (hlam_at : lam_fn β = lam)
    (hden_ne : ∀ t ∈ ball β δ, lam_fn t - 2 * a_fn t ≠ 0)
    (hadot : |β * deriv a_fn β| ≤ 21 / 10)
    (hμdot : |β * deriv μ_fn β| ≤ 9 * μ)
    (hlamdot : |β * deriv lam_fn β| ≤ C_lam * (a + 1) ^ D_lam)
    (hψ_bd : ‖ψ_fn β‖ + ‖β • deriv ψ_fn β‖ ≤ C_row * (a + 1) ^ D_row)
    (hF0_bd : ‖F₀_fn β‖ + ‖β • deriv F₀_fn β‖ ≤ C_F0 * (1 + a) * P_b) :
    let b : ℝ → ℂ := fun t => ((2 * μ_fn t / (lam_fn t - 2 * a_fn t) : ℝ) : ℂ) * ψ_fn t (F₀_fn t)
    ContDiffOn ℝ 1 b (ball β δ) ∧
    β • deriv b β =
      ((2 * (β * deriv μ_fn β) : ℝ) : ℂ) * ψ_fn β (F₀_fn β) / ((lam - 2 * a : ℝ) : ℂ) +
      ((2 * μ : ℝ) : ℂ) * ((β • deriv ψ_fn β) (F₀_fn β) + ψ_fn β (β • deriv F₀_fn β)) /
        ((lam - 2 * a : ℝ) : ℂ) -
      ((2 * μ : ℝ) : ℂ) * ψ_fn β (F₀_fn β) *
        ((β * deriv lam_fn β - 2 * (β * deriv a_fn β) : ℝ) : ℂ) / ((lam - 2 * a : ℝ) : ℂ) ^ 2 ∧
    ‖b β‖ + ‖β • deriv b β‖ ≤
      ((22 + 2 * (C_lam + 21 / 5)) * C_row * C_F0) * (a + 1) ^ (D_row + D_lam + 1) * μ * P_b := by
  intro b
  have ha1 : 1 ≤ a + 1 := by linarith only [ha800]
  have hnhds : ball β δ ∈ 𝓝 β := isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)
  let q : ℝ → ℝ := fun t => 2 * μ_fn t / (lam_fn t - 2 * a_fn t)
  let p : ℝ → ℂ := fun t => ψ_fn t (F₀_fn t)
  have hq_cd : ContDiffOn ℝ 1 q (ball β δ) :=
    (contDiffOn_const.mul hμ_cd).div (hlam_cd.sub (contDiffOn_const.mul ha_cd)) hden_ne
  have hp_cd : ContDiffOn ℝ 1 p (ball β δ) := by
    have hbil : ContDiff ℝ 1 (fun z : (E →L[ℂ] ℂ) × E => z.1 z.2) :=
      ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := E) (F := ℂ)).contDiff.restrict_scalars ℝ).of_le le_top
    exact hbil.comp_contDiffOn (hψ_cd.prodMk hF0_cd)
  have hb_cd : ContDiffOn ℝ 1 b (ball β δ) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hq_cd).mul hp_cd
  have hd_a : HasDerivAt a_fn (deriv a_fn β) β :=
    ((ha_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hd_μ : HasDerivAt μ_fn (deriv μ_fn β) β :=
    ((hμ_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hd_lam : HasDerivAt lam_fn (deriv lam_fn β) β :=
    ((hlam_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hd_ψ : HasDerivAt ψ_fn (deriv ψ_fn β) β :=
    ((hψ_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hd_F0 : HasDerivAt F₀_fn (deriv F₀_fn β) β :=
    ((hF0_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hden_ge : a ≤ |lam - 2 * a| := by
    have h1 : lam - 2 * a ≤ -a := by linarith only [(abs_le.mp hlam_le1).2, ha800]
    rw [abs_of_neg (by linarith only [h1, ha800])]; linarith only [h1]
  have hden_ne0 : lam - 2 * a ≠ 0 := by intro h0; rw [h0, abs_zero] at hden_ge; linarith only [hden_ge, ha800]
  have hden_neC : ((lam - 2 * a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_ne0
  have hd_q : HasDerivAt q
      (2 * deriv μ_fn β / (lam - 2 * a) -
        2 * μ * (deriv lam_fn β - 2 * deriv a_fn β) / (lam - 2 * a) ^ 2) β := by
    have hnum : HasDerivAt (fun t => 2 * μ_fn t) (2 * deriv μ_fn β) β := hd_μ.const_mul 2
    have hden : HasDerivAt (fun t => lam_fn t - 2 * a_fn t) (deriv lam_fn β - 2 * deriv a_fn β) β :=
      hd_lam.sub (hd_a.const_mul 2)
    have h := hnum.div hden (by rwa [hlam_at, ha_at])
    rw [hμ_at, hlam_at, ha_at] at h
    exact h.congr_deriv (by field_simp [hden_ne0])
  have hd_p : HasDerivAt p ((deriv ψ_fn β) (F₀_fn β) + ψ_fn β (deriv F₀_fn β)) β :=
    hasDerivAt_clm_apply_clm hd_ψ hd_F0
  have hd_b : HasDerivAt b
      (((2 * deriv μ_fn β / (lam - 2 * a) -
          2 * μ * (deriv lam_fn β - 2 * deriv a_fn β) / (lam - 2 * a) ^ 2 : ℝ) : ℂ) * p β +
        ((2 * μ / (lam - 2 * a) : ℝ) : ℂ) * ((deriv ψ_fn β) (F₀_fn β) + ψ_fn β (deriv F₀_fn β))) β := by
    have h := hd_q.ofReal_comp.fun_mul hd_p
    simpa only [b, q, p, hμ_at, hlam_at, ha_at] using h
  have hformula : β • deriv b β =
      ((2 * (β * deriv μ_fn β) : ℝ) : ℂ) * ψ_fn β (F₀_fn β) / ((lam - 2 * a : ℝ) : ℂ) +
      ((2 * μ : ℝ) : ℂ) * ((β • deriv ψ_fn β) (F₀_fn β) + ψ_fn β (β • deriv F₀_fn β)) /
        ((lam - 2 * a : ℝ) : ℂ) -
      ((2 * μ : ℝ) : ℂ) * ψ_fn β (F₀_fn β) *
        ((β * deriv lam_fn β - 2 * (β * deriv a_fn β) : ℝ) : ℂ) / ((lam - 2 * a : ℝ) : ℂ) ^ 2 := by
    rw [hd_b.deriv]
    have hsm1 : (β • deriv ψ_fn β) (F₀_fn β) = (β : ℂ) * (deriv ψ_fn β) (F₀_fn β) := by
      simp [Complex.real_smul]
    have hsm2 : ψ_fn β (β • deriv F₀_fn β) = (β : ℂ) * ψ_fn β (deriv F₀_fn β) := by
      rw [← Complex.coe_smul, map_smul, smul_eq_mul]
    rw [hsm1, hsm2, Complex.real_smul]
    push_cast; field_simp [hden_neC]; ring
  let R : ℝ := C_row * (a + 1) ^ D_row
  let F : ℝ := C_F0 * (a + 1) * P_b
  have hR0 : 0 ≤ R := by positivity
  have hF0_bd' : ‖F₀_fn β‖ + ‖β • deriv F₀_fn β‖ ≤ F := by simpa only [F, add_comm 1 a] using hF0_bd
  have hp_bd : ‖ψ_fn β (F₀_fn β)‖ ≤ R * F :=
    ((ψ_fn β).le_opNorm _).trans (mul_le_mul (by linarith only [hψ_bd, norm_nonneg (β • deriv ψ_fn β)])
      (by linarith only [hF0_bd', norm_nonneg (β • deriv F₀_fn β)]) (norm_nonneg _) hR0)
  have hdp_bd : ‖(β • deriv ψ_fn β) (F₀_fn β) + ψ_fn β (β • deriv F₀_fn β)‖ ≤ R * F := by
    calc ‖(β • deriv ψ_fn β) (F₀_fn β) + ψ_fn β (β • deriv F₀_fn β)‖
        ≤ ‖β • deriv ψ_fn β‖ * ‖F₀_fn β‖ + ‖ψ_fn β‖ * ‖β • deriv F₀_fn β‖ :=
          (norm_add_le _ _).trans (add_le_add ((β • deriv ψ_fn β).le_opNorm _) ((ψ_fn β).le_opNorm _))
      _ ≤ (‖ψ_fn β‖ + ‖β • deriv ψ_fn β‖) * (‖F₀_fn β‖ + ‖β • deriv F₀_fn β‖) := by
          nlinarith only [norm_nonneg (ψ_fn β), norm_nonneg (β • deriv ψ_fn β),
            norm_nonneg (F₀_fn β), norm_nonneg (β • deriv F₀_fn β)]
      _ ≤ R * F := mul_le_mul hψ_bd hF0_bd' (add_nonneg (norm_nonneg _) (norm_nonneg _)) hR0
  have hinv_le1 : |lam - 2 * a|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hden_ge, ha800])
  have hinv2_le1 : (|lam - 2 * a| ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith only [hden_ge, ha800]))
  have hb0_bd : ‖b β‖ ≤ 2 * μ * (R * F) := by
    change ‖((2 * μ_fn β / (lam_fn β - 2 * a_fn β) : ℝ) : ℂ) * ψ_fn β (F₀_fn β)‖ ≤ 2 * μ * (R * F)
    rw [hμ_at, hlam_at, ha_at, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * μ), div_eq_mul_inv]
    calc 2 * μ * |lam - 2 * a|⁻¹ * ‖ψ_fn β (F₀_fn β)‖
        ≤ (2 * μ * 1) * (R * F) := mul_le_mul (mul_le_mul_of_nonneg_left hinv_le1 (by positivity))
          hp_bd (norm_nonneg _) (by positivity)
      _ = 2 * μ * (R * F) := by ring
  have hT1 : ‖((2 * (β * deriv μ_fn β) : ℝ) : ℂ) * ψ_fn β (F₀_fn β) / ((lam - 2 * a : ℝ) : ℂ)‖ ≤
      18 * μ * (R * F) := by
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), div_eq_mul_inv]
    calc 2 * |β * deriv μ_fn β| * ‖ψ_fn β (F₀_fn β)‖ * |lam - 2 * a|⁻¹
        ≤ (2 * (9 * μ) * (R * F)) * 1 :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hμdot (by norm_num)) hp_bd
            (norm_nonneg _) (by positivity)) hinv_le1 (by positivity) (by positivity)
      _ = 18 * μ * (R * F) := by ring
  have hT2 : ‖((2 * μ : ℝ) : ℂ) * ((β • deriv ψ_fn β) (F₀_fn β) + ψ_fn β (β • deriv F₀_fn β)) /
      ((lam - 2 * a : ℝ) : ℂ)‖ ≤ 2 * μ * (R * F) := by
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 2 * μ), div_eq_mul_inv]
    calc 2 * μ * ‖(β • deriv ψ_fn β) (F₀_fn β) + ψ_fn β (β • deriv F₀_fn β)‖ * |lam - 2 * a|⁻¹
        ≤ (2 * μ * (R * F)) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdp_bd (by positivity)) hinv_le1 (by positivity) (by positivity)
      _ = 2 * μ * (R * F) := by ring
  have hT3 : ‖((2 * μ : ℝ) : ℂ) * ψ_fn β (F₀_fn β) *
      ((β * deriv lam_fn β - 2 * (β * deriv a_fn β) : ℝ) : ℂ) / ((lam - 2 * a : ℝ) : ℂ) ^ 2‖ ≤
      2 * (C_lam + 21 / 5) * (a + 1) ^ D_lam * μ * (R * F) := by
    rw [norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * μ),
      div_eq_mul_inv]
    have hdiff : |β * deriv lam_fn β - 2 * (β * deriv a_fn β)| ≤ (C_lam + 21 / 5) * (a + 1) ^ D_lam := by
      have hp1 : (1 : ℝ) ≤ (a + 1) ^ D_lam := one_le_pow₀ ha1
      have h1 : |β * deriv lam_fn β - 2 * (β * deriv a_fn β)| ≤ |β * deriv lam_fn β| + 2 * |β * deriv a_fn β| := by
        simpa only [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] using abs_sub (β * deriv lam_fn β) (2 * (β * deriv a_fn β))
      linarith only [h1, hlamdot, hadot, hp1]
    calc 2 * μ * ‖ψ_fn β (F₀_fn β)‖ * |β * deriv lam_fn β - 2 * (β * deriv a_fn β)| * (|lam - 2 * a| ^ 2)⁻¹
        ≤ (2 * μ * (R * F) * ((C_lam + 21 / 5) * (a + 1) ^ D_lam)) * 1 :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hp_bd (by positivity)) hdiff
            (abs_nonneg _) (by positivity)) hinv2_le1 (by positivity) (by positivity)
      _ = 2 * (C_lam + 21 / 5) * (a + 1) ^ D_lam * μ * (R * F) := by ring
  have hdb_bd : ‖β • deriv b β‖ ≤ (20 + 2 * (C_lam + 21 / 5)) * (a + 1) ^ D_lam * μ * (R * F) := by
    rw [hformula]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    have hp1 : (1 : ℝ) ≤ (a + 1) ^ D_lam := one_le_pow₀ ha1
    have h20 : 20 * μ * (R * F) ≤ 20 * (a + 1) ^ D_lam * μ * (R * F) := by
      nlinarith only [hp1, show (0 : ℝ) ≤ 20 * μ * (R * F) by positivity]
    linarith only [hT1, hT2, hT3, h20]
  have htot : ‖b β‖ + ‖β • deriv b β‖ ≤
      ((22 + 2 * (C_lam + 21 / 5)) * C_row * C_F0) * (a + 1) ^ (D_row + D_lam + 1) * μ * P_b := by
    have hp1 : (1 : ℝ) ≤ (a + 1) ^ D_lam := one_le_pow₀ ha1
    have h2 : 2 * μ * (R * F) ≤ 2 * (a + 1) ^ D_lam * μ * (R * F) := by
      nlinarith only [hp1, show (0 : ℝ) ≤ 2 * μ * (R * F) by positivity]
    have hpow : (a + 1) ^ D_lam * ((a + 1) ^ D_row * (a + 1)) = (a + 1) ^ (D_row + D_lam + 1) := by
      rw [← pow_succ, ← pow_add]; congr 1; omega
    calc ‖b β‖ + ‖β • deriv b β‖
        ≤ (22 + 2 * (C_lam + 21 / 5)) * (a + 1) ^ D_lam * μ * (R * F) := by linarith only [hb0_bd, h2, hdb_bd]
      _ = ((22 + 2 * (C_lam + 21 / 5)) * C_row * C_F0) *
            ((a + 1) ^ D_lam * ((a + 1) ^ D_row * (a + 1))) * μ * P_b := by simp only [R, F]; ring
      _ = ((22 + 2 * (C_lam + 21 / 5)) * C_row * C_F0) * (a + 1) ^ (D_row + D_lam + 1) * μ * P_b := by rw [hpow]
  exact ⟨hb_cd, hformula, htot⟩

set_option maxHeartbeats 2800000 in
/-- **Item 7a — Corollary `pinmodesv4:b` (Canonical Rule-5 statement)**:
for the literal named modal pairing `Canon.bDom ... t i` (`0 = s`, `1 = amp`),
named rows `Canon.psiSdom`, `Canon.ellAdom`, and named fuel column `Canon.F0Dom`:
exact two-fraction identity on `ball β₀ δ`, real-valuedness at `β₀`, `ContDiffOn ℝ 1` on `ball β₀ δ`,
exact physical derivative formula, and `(pinmodesv4:bbound)`, with existential binders strictly
constants, proofs, and `δ`. -/
theorem pinmodesv4_b_canon (hF : ColdFamily K K') {ν N₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) :
    ∃ (C_b : ℝ) (D_b : ℕ), 0 < C_b ∧ ∃ β_min : ℝ, ∀ β₀ ≥ β_min,
      ∃ (ha₀ : 0 < Canon.a K K' ν β₀) (δ : ℝ),
        let a₀ := Canon.a K K' ν β₀
        let μ₀ := Canon.mu K K' ν β₀
        let P_b := Canon.Pb K K' ν β₀
        let lamS₀ := Canon.lamS K K' ν β₀
        let lamA₀ := Canon.lamA K K' ν β₀
        let ψ_s := Canon.psiSdom K K' ν β₀ hν1 hν2.le ha₀
        let ℓ_a := Canon.ellAdom K K' ν N₀ β₀ hν1 hν2.le ha₀
        let F₀ := Canon.F0Dom K K' ν β₀
        let b_s : ℝ → ℂ := fun t => Canon.bDom K K' ν N₀ β₀ hν1 hν2.le ha₀ t 0
        let b_a : ℝ → ℂ := fun t => Canon.bDom K K' ν N₀ β₀ hν1 hν2.le ha₀ t 1
        0 < δ ∧ 800 ≤ a₀ ∧ 0 < P_b ∧ 0 < μ₀ ∧
        (∀ t ∈ ball β₀ δ,
          b_s t = ((2 * Canon.mu K K' ν t / (Canon.lamS K K' ν t - 2 * Canon.a K K' ν t) : ℝ) : ℂ) * ψ_s t (F₀ t) ∧
          b_a t = ((2 * Canon.mu K K' ν t / (Canon.lamA K K' ν t - 2 * Canon.a K K' ν t) : ℝ) : ℂ) * ℓ_a t (F₀ t)) ∧
        (b_s β₀).im = 0 ∧ (b_a β₀).im = 0 ∧
        ContDiffOn ℝ 1 b_s (ball β₀ δ) ∧
        ContDiffOn ℝ 1 b_a (ball β₀ δ) ∧
        β₀ • deriv b_s β₀ =
          ((2 * (β₀ * deriv (Canon.mu K K' ν) β₀) : ℝ) : ℂ) * ψ_s β₀ (F₀ β₀) / ((lamS₀ - 2 * a₀ : ℝ) : ℂ) +
          ((2 * μ₀ : ℝ) : ℂ) * ((β₀ • deriv ψ_s β₀) (F₀ β₀) + ψ_s β₀ (β₀ • deriv F₀ β₀)) / ((lamS₀ - 2 * a₀ : ℝ) : ℂ) -
          ((2 * μ₀ : ℝ) : ℂ) * ψ_s β₀ (F₀ β₀) *
            ((β₀ * deriv (Canon.lamS K K' ν) β₀ - 2 * (β₀ * deriv (Canon.a K K' ν) β₀) : ℝ) : ℂ) /
            ((lamS₀ - 2 * a₀ : ℝ) : ℂ) ^ 2 ∧
        β₀ • deriv b_a β₀ =
          ((2 * (β₀ * deriv (Canon.mu K K' ν) β₀) : ℝ) : ℂ) * ℓ_a β₀ (F₀ β₀) / ((lamA₀ - 2 * a₀ : ℝ) : ℂ) +
          ((2 * μ₀ : ℝ) : ℂ) * ((β₀ • deriv ℓ_a β₀) (F₀ β₀) + ℓ_a β₀ (β₀ • deriv F₀ β₀)) / ((lamA₀ - 2 * a₀ : ℝ) : ℂ) -
          ((2 * μ₀ : ℝ) : ℂ) * ℓ_a β₀ (F₀ β₀) *
            ((β₀ * deriv (Canon.lamA K K' ν) β₀ - 2 * (β₀ * deriv (Canon.a K K' ν) β₀) : ℝ) : ℂ) /
            ((lamA₀ - 2 * a₀ : ℝ) : ℂ) ^ 2 ∧
        ‖b_s β₀‖ + ‖β₀ • deriv b_s β₀‖ ≤ C_b * (a₀ + 1) ^ D_b * μ₀ * P_b ∧
        ‖b_a β₀‖ + ‖β₀ • deriv b_a β₀‖ ≤ C_b * (a₀ + 1) ^ D_b * μ₀ * P_b := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨_, _, C_proj, _, _, _, _, k_proj, _, _, _, _, hCproj0, _, _, β_wg, hwg⟩ :=
    canon_weakgauge_bundle hF hν1 hν2 hN₀
  obtain ⟨C_row_c, _, k_row_c, _, hCrowc0, _, β_row, hrow_c⟩ :=
    centralgraphv4_rows_canon hF hν1 hν2 hN₀
  obtain ⟨_, _, _, _, _, _, β_st, hst⟩ := canon_central_static_family hF hν1 hν2
  obtain ⟨C_F0, hCF0, β_F0, hF0_fam⟩ := pinmodesv4_F0_C1_family hF
  obtain ⟨_, _, β_amp, hamp_st, _⟩ := ampv4_family_stated hF hν1 hν2
  obtain ⟨C_lamA, k_lamA, β_lamA, hClamA0, hlamA_fam⟩ := ampparamv4_lambda_canon hF hν1 hν2
  obtain ⟨C_lamS, k_lamS, hClamS0, β_lamS, hlamS_fam⟩ := ampdiagv4_weaknumerator_family hF hν1 hν2 hN₀
  obtain ⟨β_asm, hasm_all⟩ := ProfileC1.assemblev3_theorem hF
  obtain ⟨_, _, _, _, _, _, _, hasm⟩ := hasm_all ν hνI
  obtain ⟨_, _, _, β_adj, hadj⟩ := central_rows_real_and_Dstar_family hF hν1 hν2 hN₀
  obtain ⟨β_mu1, hβ_mu1⟩ := Filter.eventually_atTop.1
    ((famPoly_mul_mu_tendsto_zero hF hν1 hν2 zero_le_one 0).eventually (Metric.ball_mem_nhds (0 : ℝ) one_pos))
  obtain ⟨C_row, hCrow_def⟩ : ∃ x : ℝ, x = C_proj + C_row_c := ⟨_, rfl⟩
  obtain ⟨D_row, hDrow_def⟩ : ∃ k : ℕ, k = max k_proj k_row_c := ⟨_, rfl⟩
  obtain ⟨C_lam, hClam_def⟩ : ∃ x : ℝ, x = max C_lamS C_lamA := ⟨_, rfl⟩
  obtain ⟨D_lam, hDlam_def⟩ : ∃ k : ℕ, k = max k_lamS k_lamA := ⟨_, rfl⟩
  obtain ⟨C_b, hCb_def⟩ : ∃ x : ℝ, x = (22 + 2 * (C_lam + 21 / 5)) * C_row * C_F0 + 1 := ⟨_, rfl⟩
  obtain ⟨D_b, hDb_def⟩ : ∃ k : ℕ, k = D_row + D_lam + 1 := ⟨_, rfl⟩
  have hCrow0 : 0 ≤ C_row := by rw [hCrow_def]; linarith only [hCproj0, hCrowc0]
  have hClam0 : 0 ≤ C_lam := by rw [hClam_def]; exact le_trans hClamS0 (le_max_left _ _)
  have hCb0 : 0 < C_b := by rw [hCb_def]; positivity
  let β_min : ℝ :=
    max (max (max β_wg β_row) (max (β_st + 1) β_F0))
      (max (max (β_amp + 1) β_lamA) (max (max β_lamS (β_asm + 1)) (max β_adj β_mu1)))
  refine ⟨C_b, D_b, hCb0, β_min, fun β₀ hβ₀ => ?_⟩
  have h1m : max (max β_wg β_row) (max (β_st + 1) β_F0) ≤ β₀ := (le_max_left _ _).trans hβ₀
  have h2m : max (max (β_amp + 1) β_lamA) (max (max β_lamS (β_asm + 1)) (max β_adj β_mu1)) ≤ β₀ :=
    (le_max_right _ _).trans hβ₀
  have h2r : max (max β_lamS (β_asm + 1)) (max β_adj β_mu1) ≤ β₀ := (le_max_right _ _).trans h2m
  have hβ_wg : β_wg ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans h1m
  have hβ_row : β_row ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans h1m
  have hβ_st1 : β_st + 1 ≤ β₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans h1m
  have hβ_F0 : β_F0 ≤ β₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans h1m
  have hβ_amp1 : β_amp + 1 ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans h2m
  have hβ_lamA : β_lamA ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans h2m
  have hβ_lamS : β_lamS ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans h2r
  have hβ_asm1 : β_asm + 1 ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans h2r
  have hβ_adj : β_adj ≤ β₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans h2r
  have hβ_mu1' : β_mu1 ≤ β₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans h2r
  obtain ⟨ha₀, δ_w, W⟩ := hwg β₀ hβ_wg
  let Prj := W.hproj
  let P := Prj.hdom
  obtain ⟨ha_r, _, _, _, _, _, _, _, _, _, hψs_dot_r, hℓa_dot_r, _, _, _, _, _, _, _⟩ := hrow_c β₀ hβ_row
  obtain rfl : ha₀ = ha_r := rfl
  obtain ⟨_, hst₀⟩ := hst β₀ (by linarith only [hβ_st1])
  obtain ⟨ha800, hc₀, _, _, hμ0, _, _, hPb0, _, _,
    hlamS_neg, hlamS_le1, hlamA_pos, hlamA_le1, hlam_ne,
    _, _, _, _, _, _, _, _, _, _,
    hφS_eig, hφS_hilb, hφS_star, _, _, _,
    hφA_eig, hφA_0, hφA_star,
    hψS_1, hψS_A, hψA_S, hψA_1,
    _, _, hψS_eig, hψA_eig, _, _, _⟩ := hst₀ ha₀
  obtain ⟨F₀_fn, F₀_fn', hF0_rep, hF0_c1, hF0_cd, hF0_bd⟩ := hF0_fam β₀ hβ_F0 ν hνI
  obtain ⟨_, _, hlamA_dot_raw, _⟩ := hlamA_fam β₀ hβ_lamA
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlamS_dot_raw⟩ :=
    hlamS_fam β₀ hβ_lamS
  obtain ⟨_, _, _, _, _, _, _, _, hvel, _, _, _, _, _⟩ := hasm β₀ (by linarith only [hβ_asm1])
  let a₀ : ℝ := Canon.a K K' ν β₀
  let μ₀ : ℝ := Canon.mu K K' ν β₀
  let P_b : ℝ := Canon.Pb K K' ν β₀
  let H₀ := H2 a₀
  let Pr₀ := Canon.prof K K' ν β₀
  let φS := Canon.phiS K K' ν β₀ hν1 hν2.le ha₀
  let φA := Canon.phiA K K' ν β₀ hν1 hν2.le ha₀
  let ψS := Canon.psiS K K' ν β₀ hν1 hν2.le ha₀
  let ψA := Canon.psiA K K' ν β₀ hν1 hν2.le ha₀
  let ψ_s := Canon.psiSdom K K' ν β₀ hν1 hν2.le ha₀
  let ℓ_a := Canon.ellAdom K K' ν N₀ β₀ hν1 hν2.le ha₀
  let F₀ := Canon.F0Dom K K' ν β₀
  let F₀_fn'0 : ℝ → H₀ := F₀_fn
  have ha1 : 1 ≤ a₀ + 1 := by linarith only [ha800]
  have hPb_ge1 : 1 ≤ P_b := by
    have h1 := (Pstar_bounds (by linarith only [ha800])).1
    have hsq : (1 : ℝ) ≤ Real.sqrt a₀ := Real.one_le_sqrt.mpr (by linarith only [ha800])
    have he : (1 : ℝ) ≤ Real.exp (a₀ / 2) := Real.one_le_exp (by positivity)
    exact (one_le_mul_of_one_le_of_one_le hsq he).trans h1
  have hμ1 : Pr₀.μ ≤ 1 := by
    have h := hβ_mu1 β₀ hβ_mu1'
    have hμ_eq : famMu K K' ν β₀ = Pr₀.μ := hc₀.2.1.symm
    rw [one_mul, pow_zero, one_mul, Real.dist_eq, sub_zero, hμ_eq, abs_of_pos (by rw [hc₀.2.1]; exact hμ0)] at h
    exact h.le
  -- Realness of `ψS, ψA` from `central_rows_real_and_Dstar_family`
  obtain ⟨hrealS, hrealA, _⟩ := hadj β₀ hβ_adj ha₀ Pr₀ (Canon.lamS K K' ν β₀) (Canon.lamA K K' ν β₀)
    φS φA ψS ψA ha800 hc₀.1 hc₀.2.1 (fun x => congrFun hc₀.2.2 x) hμ1
    hlamS_neg hlamS_le1 hlamA_pos hlamA_le1 hlam_ne
    hφS_eig hφS_hilb hφS_star hφA_eig hφA_0 hφA_star hψS_1 hψS_A hψA_S hψA_1 hψS_eig hψA_eig
  -- Shrink `δ` so `ball β₀ δ ⊆ ball β₀ (min δ_w (1/4))`, `lam_i(t) - 2 a(t) < 0`
  let δ₁ : ℝ := min δ_w (1 / 4)
  have hδ₁ : 0 < δ₁ := lt_min P.hδ (by norm_num)
  have hsub₁_w : ball β₀ δ₁ ⊆ ball β₀ δ_w := Metric.ball_subset_ball (min_le_left _ _)
  have hden_ev : ∀ᶠ t in 𝓝 β₀,
      Canon.lamS K K' ν t - 2 * Canon.a K K' ν t < 0 ∧
      Canon.lamA K K' ν t - 2 * Canon.a K K' ν t < 0 := by
    have hnhds₁ : ball β₀ δ₁ ∈ 𝓝 β₀ := isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₁)
    have hcS : ContinuousAt (fun t => Canon.lamS K K' ν t - 2 * Canon.a K K' ν t) β₀ :=
      ((P.hlamS_cd.mono hsub₁_w).contDiffAt hnhds₁).continuousAt.sub
        (continuousAt_const.mul (((P.hA_cd.mono hsub₁_w).contDiffAt hnhds₁).continuousAt))
    have hcA : ContinuousAt (fun t => Canon.lamA K K' ν t - 2 * Canon.a K K' ν t) β₀ :=
      ((P.hlamA_cd.mono hsub₁_w).contDiffAt hnhds₁).continuousAt.sub
        (continuousAt_const.mul (((P.hA_cd.mono hsub₁_w).contDiffAt hnhds₁).continuousAt))
    exact (hcS.eventually (Iio_mem_nhds (by linarith only [(abs_le.mp hlamS_le1).2, ha800]))).and
      (hcA.eventually (Iio_mem_nhds (by linarith only [(abs_le.mp hlamA_le1).2, ha800])))
  obtain ⟨δ₂, hδ₂, hball_den⟩ := Metric.eventually_nhds_iff.mp hden_ev
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hsub_w : ball β₀ δ ⊆ ball β₀ δ_w := (Metric.ball_subset_ball (min_le_left _ _)).trans hsub₁_w
  have hsub_q : ball β₀ δ ⊆ ball β₀ (1 / 4) :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))
  -- Identify `Canon.F0Dom K K' ν β₀ t = F₀_fn'0 t` on `ball β₀ δ`
  have hF0_eq_on : ∀ t ∈ ball β₀ δ, F₀ t = F₀_fn'0 t := fun t ht => by
    have ht2 : t ∈ ball β₀ (1 / 2) := Metric.ball_subset_ball (by norm_num) (hsub_q ht)
    have hrep : ((F₀_fn'0 t).1 : ℝ → ℂ) =ᵐ[ouMeasure a₀]
        (fun x => ((asmF K K' t ν (mZero K K' t ν) x : ℝ) : ℂ)) ∧ (F₀_fn'0 t).2 = 0 := hF0_rep t ht2
    have hmem : MemLp (fun x => ((asmF K K' t ν (mZero K K' t ν) x : ℝ) : ℂ)) 2 (ouMeasure a₀) :=
      (Lp.memLp (F₀_fn'0 t).1).ae_eq hrep.1
    refine Prod.ext ?_ hrep.2.symm
    change R10.toLpOU a₀ (fun x => ((asmF K K' t ν (mZero K K' t ν) x : ℝ) : ℂ)) = (F₀_fn'0 t).1
    rw [R10.toLpOU_eq_of_memLp hmem]
    exact Lp.ext (hmem.coeFn_toLp.trans hrep.1.symm)
  have hF0_cd_can : ContDiffOn ℝ 1 F₀ (ball β₀ δ) :=
    (show ContDiffOn ℝ 1 F₀_fn'0 (ball β₀ (1 / 4)) from hF0_cd).mono hsub_q |>.congr hF0_eq_on
  have hF0_bd_can : ‖F₀ β₀‖ + ‖β₀ • deriv F₀ β₀‖ ≤ C_F0 * (1 + a₀) * P_b := by
    have hev : F₀ =ᶠ[𝓝 β₀] F₀_fn'0 :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)) hF0_eq_on
    have hd : deriv F₀ β₀ = F₀_fn' β₀ := by
      rw [hev.deriv_eq]; exact (hF0_c1 β₀ (Metric.mem_ball_self (by norm_num))).2.2.1.deriv
    rw [hF0_eq_on β₀ (Metric.mem_ball_self hδ), hd]
    exact hF0_bd
  -- Exact two-fraction formula for `Canon.bDom ... t 0` and `Canon.bDom ... t 1` on ALL of `ball β₀ δ`!
  have hden_ball : ∀ t ∈ ball β₀ δ,
      Canon.lamS K K' ν t - 2 * Canon.a K K' ν t ≠ 0 ∧
      Canon.lamA K K' ν t - 2 * Canon.a K K' ν t ≠ 0 := fun t ht => by
    have h := hball_den (lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_right _ _))
    exact ⟨h.1.ne, h.2.ne⟩
  have hN₀_pos : 0 < N₀ := lt_of_lt_of_le (by unfold pocketN0; norm_num) hN₀
  have hrad_s : 0 < (1 / 4 : ℝ) * ‖pocketZ0 a₀ ν‖ := by
    have hne : pocketZ0 a₀ ν ≠ 0 := by
      unfold pocketZ0; rw [Complex.ofReal_ne_zero]
      have h1 : 0 < 1 - ν := by linarith only [hν2]
      have hk : 0 < kumG (a₀ / 2) := kumG_pos (half_pos ha₀)
      exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (by positivity) hk.ne')) (by positivity)
    exact mul_pos (by norm_num) (norm_pos_iff.mpr hne)
  have hrad_a : 0 < 2 * a₀ * N₀ / kumG (a₀ / 2) := div_pos (by positivity) (kumG_pos (half_pos ha₀))
  have hb_formula_ball : ∀ t ∈ ball β₀ δ,
      Canon.bDom K K' ν N₀ β₀ hν1 hν2.le ha₀ t 0 =
        ((2 * Canon.mu K K' ν t / (Canon.lamS K K' ν t - 2 * Canon.a K K' ν t) : ℝ) : ℂ) * ψ_s t (F₀ t) ∧
      Canon.bDom K K' ν N₀ β₀ hν1 hν2.le ha₀ t 1 =
        ((2 * Canon.mu K K' ν t / (Canon.lamA K K' ν t - 2 * Canon.a K K' ν t) : ℝ) : ℂ) * ℓ_a t (F₀ t) := by
    intro t ht
    have ht_w : t ∈ ball β₀ δ_w := hsub_w ht
    have hdist_q : dist t β₀ < 1 / 4 := Metric.mem_ball.mp (hsub_q ht)
    rw [Real.dist_eq] at hdist_q
    have ht_st : β_st ≤ t := by linarith only [(abs_lt.mp hdist_q).1, hβ_st1]
    have ht_amp : β_amp ≤ t := by linarith only [(abs_lt.mp hdist_q).1, hβ_amp1]
    have ht_asm : β_asm ≤ t := by linarith only [(abs_lt.mp hdist_q).1, hβ_asm1]
    obtain ⟨ha_t_s, hst_t⟩ := hst t ht_st
    obtain ⟨_, hc_t, _⟩ := hst_t ha_t_s
    obtain ⟨_, hS_t, _⟩ := hamp_st t ht_amp
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hBcf_t⟩ := hasm t ht_asm
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hBcf_0⟩ := hasm β₀ (by linarith only [hβ_asm1])
    let Fa_dom_t : dom0Submodule ha₀ := dom0OfDom ha₀
      ⟨(hS_t.cnFaU.toH ha₀, hS_t.cnFaV.toH ha₀),
        Submodule.mem_prod.mpr ⟨hS_t.cnFaU.mem_ouDomain ha₀, hS_t.cnFaV.mem_ouDomain ha₀⟩⟩
    have hFa_eq : dom0Incl ha₀ Fa_dom_t = Canon.FaDom K K' ν β₀ t := by
      rw [dom0Incl_dom0OfDom]
      unfold Canon.FaDom R10.refCol
      ext1
      · rw [R10.toLpOU_eq_of_memLp (memLp_complex (hS_t.cnFaU.memLp0 ha₀))]
        exact Lp.ext ((memLp_complex (hS_t.cnFaU.memLp0 ha₀)).coeFn_toLp.trans
          (memLp_complex (hS_t.cnFaU.memLp0 ha₀)).coeFn_toLp.symm)
      · rw [R10.toLpOU_eq_of_memLp (memLp_complex (hS_t.cnFaV.memLp0 ha₀))]
        exact Lp.ext ((memLp_complex (hS_t.cnFaV.memLp0 ha₀)).coeFn_toLp.trans
          (memLp_complex (hS_t.cnFaV.memLp0 ha₀)).coeFn_toLp.symm)
    have hF0_t_eq : (hS_t.cnF.toH ha₀, (0 : Lp ℂ 2 (ouMeasure a₀))) = F₀ t := by
      ext1
      · change hS_t.cnF.toH ha₀ = R10.toLpOU a₀ (fun x => ((asmF K K' t ν (mZero K K' t ν) x : ℝ) : ℂ))
        rw [R10.toLpOU_eq_of_memLp (memLp_complex (hS_t.cnF.memLp0 ha₀))]
        exact Lp.ext ((memLp_complex (hS_t.cnF.memLp0 ha₀)).coeFn_toLp.trans
          (memLp_complex (hS_t.cnF.memLp0 ha₀)).coeFn_toLp.symm)
      · rfl
    have hLFa_t : Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t Fa_dom_t =
        ((2 * Canon.a K K' ν t : ℝ) : ℂ) • Canon.FaDom K K' ν β₀ t +
        ((2 * Canon.mu K K' ν t : ℝ) : ℂ) • F₀ t := by
      rw [Ldom_eq_fixedCoupledOp hν1 hν2 ha₀ (fun ξ => (hBcf_0 ξ).1) (fun ξ => (hBcf_0 ξ).2)
        (fun ξ => (hBcf_t ξ).1) (fun ξ => (hBcf_t ξ).2) hc₀ hc_t Fa_dom_t, dom0ToDom_dom0OfDom]
      have h := fixedCoupledOp_Fa ha₀ hν1 hν2.le hν0 hS_t (Canon.prof K K' ν t)
        hc_t.2.1
        (fun x hx => by rw [hc_t.1]; unfold profE; rw [max_eq_left hx.le])
        (fun x hx => by rw [congrFun hc_t.2.2 x]; unfold profE; rw [max_eq_left hx.le])
      rw [hF0_t_eq] at h
      have hFa_p : (hS_t.cnFaU.toH ha₀, hS_t.cnFaV.toH ha₀) = Canon.FaDom K K' ν β₀ t := by
        simpa only [Fa_dom_t, dom0Incl_dom0OfDom] using hFa_eq
      conv_rhs at h => rw [hFa_p]
      exact h
    have hφs_ne : dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t) ≠ 0 := by
      intro h0
      have h1 := (W.hball t ht_w).2.2.2.2.2.2.1
      rw [h0, map_zero] at h1; exact zero_ne_one h1
    have hφa_ne : dom0Incl ha₀ (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀ t) ≠ 0 := by
      intro h0
      have h1 := (P.hphiA_ball t ht_w).2.2.2.1
      rw [h0, map_zero] at h1; exact zero_ne_one h1
    have hψs_eig_t : ψ_s t (Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t Fa_dom_t) =
        (Canon.lamS K K' ν t : ℂ) * ψ_s t (dom0Incl ha₀ Fa_dom_t) :=
      moving_row_Ldom_eigen hν1 hν2.le ha₀ hrad_s
        (fun z hz => ⟨((P.hRdom z (Or.inl (Or.inr hz))).2 t ht_w).1,
                      ((P.hRdom z (Or.inl (Or.inr hz))).2 t ht_w).2.1⟩)
        (P.hball_spec t ht_w).2.1 (W.hball t ht_w).2.2.2.2.2.2.2 (W.hball t ht_w).2.1 hφs_ne Fa_dom_t
    have hℓa_eig_t : ℓ_a t (Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t Fa_dom_t) =
        (Canon.lamA K K' ν t : ℂ) * ℓ_a t (dom0Incl ha₀ Fa_dom_t) :=
      moving_row_Ldom_eigen hν1 hν2.le ha₀ hrad_a
        (fun z hz => ⟨((P.hRdom z (Or.inr hz)).2 t ht_w).1, ((P.hRdom z (Or.inr hz)).2 t ht_w).2.1⟩)
        (P.hball_spec t ht_w).2.2.1
        (fun g => by change dom0Incl ha₀ (Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ t g) = _; rw [(P.hphiA_ball t ht_w).2.2.1 g, map_smul])
        (P.hphiA_ball t ht_w).1 hφa_ne Fa_dom_t
    rw [hLFa_t, hFa_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hψs_eig_t hℓa_eig_t
    have hds_ne : ((Canon.lamS K K' ν t - 2 * Canon.a K K' ν t : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hden_ball t ht).1
    have hda_ne : ((Canon.lamA K K' ν t - 2 * Canon.a K K' ν t : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hden_ball t ht).2
    constructor
    · change ψ_s t (Canon.FaDom K K' ν β₀ t) = _
      push_cast at hds_ne hψs_eig_t ⊢; field_simp [hds_ne]; linear_combination -hψs_eig_t
    · change ℓ_a t (Canon.FaDom K K' ν β₀ t) = _
      push_cast at hda_ne hℓa_eig_t ⊢; field_simp [hda_ne]; linear_combination -hℓa_eig_t
  -- Real-valuedness at `β₀`
  have hF0_star : star (F₀ β₀) = F₀ β₀ := by
    have h1 := hF0_rep β₀ (Metric.mem_ball_self (by norm_num))
    have h1_1 : ((F₀_fn'0 β₀).1 : ℝ → ℂ) =ᵐ[ouMeasure a₀]
        (fun x => ((asmF K K' β₀ ν (mZero K K' β₀ ν) x : ℝ) : ℂ)) := h1.1
    have heq0 : F₀ β₀ = F₀_fn'0 β₀ := hF0_eq_on β₀ (Metric.mem_ball_self hδ)
    rw [heq0]
    refine Prod.ext (Lp.ext ?_) (by
      change star (F₀_fn'0 β₀).2 = (F₀_fn'0 β₀).2; rw [h1.2]
      refine Lp.ext ((Lp_star_ae (0 : Lp ℂ 2 (ouMeasure a₀))).trans ?_)
      filter_upwards [Lp.coeFn_zero ℂ 2 (ouMeasure a₀)] with x hx
      change conj (((0 : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) x) = ((0 : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) x
      rw [hx]; simp)
    filter_upwards [Lp_star_ae (F₀_fn'0 β₀).1, h1_1] with x hs hx
    change ((star (F₀_fn'0 β₀).1 : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) x = _
    rw [hs, hx, Complex.conj_ofReal]
  have hψS_F0_im : (ψS (F₀ β₀)).im = 0 := by
    have h : ψS (star (F₀ β₀)) = conj (ψS (F₀ β₀)) := hrealS (F₀ β₀)
    rw [hF0_star] at h
    have hi := congrArg Complex.im h; simp only [Complex.conj_im] at hi; linarith only [hi]
  have hψA_F0_im : (ψA (F₀ β₀)).im = 0 := by
    have h : ψA (star (F₀ β₀)) = conj (ψA (F₀ β₀)) := hrealA (F₀ β₀)
    rw [hF0_star] at h
    have hi := congrArg Complex.im h; simp only [Complex.conj_im] at hi; linarith only [hi]
  have hbs_im : (Canon.bDom K K' ν N₀ β₀ hν1 hν2.le ha₀ β₀ 0).im = 0 := by
    rw [(hb_formula_ball β₀ (Metric.mem_ball_self hδ)).1]
    dsimp only [ψ_s]; rw [W.hpsiS_0]
    have him0 : (Canon.psiS K K' ν β₀ hν1 hν2.le ha₀ (F₀ β₀)).im = 0 := hψS_F0_im
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, him0, mul_zero]
  have hba_im : (Canon.bDom K K' ν N₀ β₀ hν1 hν2.le ha₀ β₀ 1).im = 0 := by
    rw [(hb_formula_ball β₀ (Metric.mem_ball_self hδ)).2]
    dsimp only [ℓ_a]; rw [P.hellA_0]
    have him0 : (Canon.psiA K K' ν β₀ hν1 hν2.le ha₀ (F₀ β₀)).im = 0 := hψA_F0_im
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, him0, mul_zero]
  -- Apply `canon_b_deriv_at` to both modes and transfer via `hb_formula_ball`!
  have hrow_s_bd : ‖ψ_s β₀‖ + ‖β₀ • deriv ψ_s β₀‖ ≤ C_row * (a₀ + 1) ^ D_row := by
    dsimp only [ψ_s]; rw [W.hpsiS_0, hCrow_def]
    have h1 := Prj.hpsiS_n.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 (show k_proj ≤ D_row by rw [hDrow_def]; exact le_max_left _ _)) hCproj0)
    have h2 := hψs_dot_r.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 (show k_row_c ≤ D_row by rw [hDrow_def]; exact le_max_right _ _)) hCrowc0)
    linarith only [h1, h2]
  have hrow_a_bd : ‖ℓ_a β₀‖ + ‖β₀ • deriv ℓ_a β₀‖ ≤ C_row * (a₀ + 1) ^ D_row := by
    dsimp only [ℓ_a]; rw [P.hellA_0, hCrow_def]
    have h1 := Prj.hpsiA_n.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 (show k_proj ≤ D_row by rw [hDrow_def]; exact le_max_left _ _)) hCproj0)
    have h2 := hℓa_dot_r.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 (show k_row_c ≤ D_row by rw [hDrow_def]; exact le_max_right _ _)) hCrowc0)
    linarith only [h1, h2]
  have hlamS_dot : |β₀ * deriv (Canon.lamS K K' ν) β₀| ≤ C_lam * (a₀ + 1) ^ D_lam := by
    have h1 : |β₀ * deriv (Canon.lamS K K' ν) β₀| ≤ C_lamS * (a₀ + 1) ^ k_lamS / P_b := hlamS_dot_raw
    have h2 : C_lamS * (a₀ + 1) ^ k_lamS / P_b ≤ C_lamS * (a₀ + 1) ^ k_lamS :=
      div_le_self (by positivity) hPb_ge1
    exact h1.trans (h2.trans (mul_le_mul (by rw [hClam_def]; exact le_max_left _ _)
      (pow_le_pow_right₀ ha1 (by rw [hDlam_def]; exact le_max_left _ _)) (by positivity) hClam0))
  have hlamA_dot : |β₀ * deriv (Canon.lamA K K' ν) β₀| ≤ C_lam * (a₀ + 1) ^ D_lam := by
    have hμ1' : Canon.mu K K' ν β₀ ≤ 1 := by rw [← hc₀.2.1]; exact hμ1
    have h1 : C_lamA * (a₀ + 1) ^ k_lamA * Canon.mu K K' ν β₀ ≤ C_lamA * (a₀ + 1) ^ k_lamA := by
      calc _ ≤ C_lamA * (a₀ + 1) ^ k_lamA * 1 := mul_le_mul_of_nonneg_left hμ1' (by positivity)
        _ = C_lamA * (a₀ + 1) ^ k_lamA := mul_one _
    exact hlamA_dot_raw.trans (h1.trans (mul_le_mul (by rw [hClam_def]; exact le_max_right _ _)
      (pow_le_pow_right₀ ha1 (by rw [hDlam_def]; exact le_max_right _ _)) (by positivity) hClam0))
  have hadot : |β₀ * deriv (Canon.a K K' ν) β₀| ≤ 21 / 10 := abs_le.mpr ⟨by linarith only [hvel.1], hvel.2.1⟩
  have hμdot : |β₀ * deriv (Canon.mu K K' ν) β₀| ≤ 9 * μ₀ := hvel.2.2.1
  obtain ⟨hbs_cd', hbs_form', hbs_bd'⟩ := canon_b_deriv_at ha800 hδ hμ0 hPb0 hlamS_le1
    hClam0 hCrow0 hCF0 (P.hA_cd.mono hsub_w) (P.hMu_cd.mono hsub_w) (P.hlamS_cd.mono hsub_w)
    (W.hpsiS_cd.mono hsub_w) hF0_cd_can rfl rfl rfl (fun t ht => (hden_ball t ht).1)
    hadot hμdot hlamS_dot hrow_s_bd hF0_bd_can
  obtain ⟨hba_cd', hba_form', hba_bd'⟩ := canon_b_deriv_at ha800 hδ hμ0 hPb0 hlamA_le1
    hClam0 hCrow0 hCF0 (P.hA_cd.mono hsub_w) (P.hMu_cd.mono hsub_w) (P.hlamA_cd.mono hsub_w)
    (P.hellA_cd.mono hsub_w) hF0_cd_can rfl rfl rfl (fun t ht => (hden_ball t ht).2)
    hadot hμdot hlamA_dot hrow_a_bd hF0_bd_can
  have hbs_ev : (fun t => Canon.bDom K K' ν N₀ β₀ hν1 hν2.le ha₀ t 0) =ᶠ[𝓝 β₀]
      fun t => ((2 * Canon.mu K K' ν t / (Canon.lamS K K' ν t - 2 * Canon.a K K' ν t) : ℝ) : ℂ) * ψ_s t (F₀ t) :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)) fun t ht => (hb_formula_ball t ht).1
  have hba_ev : (fun t => Canon.bDom K K' ν N₀ β₀ hν1 hν2.le ha₀ t 1) =ᶠ[𝓝 β₀]
      fun t => ((2 * Canon.mu K K' ν t / (Canon.lamA K K' ν t - 2 * Canon.a K K' ν t) : ℝ) : ℂ) * ℓ_a t (F₀ t) :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)) fun t ht => (hb_formula_ball t ht).2
  have hCb_ge : (22 + 2 * (C_lam + 21 / 5)) * C_row * C_F0 ≤ C_b := by rw [hCb_def]; linarith
  refine ⟨ha₀, δ, hδ, ha800, hPb0, hμ0, hb_formula_ball, hbs_im, hba_im,
    hbs_cd'.congr fun t ht => (hb_formula_ball t ht).1,
    hba_cd'.congr fun t ht => (hb_formula_ball t ht).2,
    by rw [hbs_ev.deriv_eq]; exact hbs_form',
    by rw [hba_ev.deriv_eq]; exact hba_form', ?_, ?_⟩
  · dsimp only
    rw [hbs_ev.eq_of_nhds, hbs_ev.deriv_eq, hDb_def]
    exact hbs_bd'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCb_ge (pow_nonneg (by linarith only [ha800]) _)) hμ0.le) hPb0.le)
  · dsimp only
    rw [hba_ev.eq_of_nhds, hba_ev.deriv_eq, hDb_def]
    exact hba_bd'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCb_ge (pow_nonneg (by linarith only [ha800]) _)) hμ0.le) hPb0.le)

end PinModesBCanon

/-! ### Section 4: Item 7b — `pinmodesv4:gram` (`Canon.bDomRe`, `Canon.cDomRe`, `Canon.gramMatDomRe`, `Canon.gramMatInvDomRe`, `Canon.gramDeltaDomRe`) -/

section PinModesGramCanon

variable {K K' : ℝ → ℝ → ℝ}

private lemma log_reparam_hasDerivAt {f : ℝ → ℝ} {β₀ f' : ℝ} (hf : HasDerivAt f f' β₀) :
    HasDerivAt (fun t => f (β₀ * Real.exp (t - β₀))) (β₀ * f') β₀ := by
  have he : HasDerivAt (fun t => β₀ * Real.exp (t - β₀)) β₀ β₀ := by
    have h1 : HasDerivAt (fun t => t - β₀) 1 β₀ := (hasDerivAt_id' β₀).sub_const β₀
    have h2 := h1.exp.const_mul β₀
    simpa only [sub_self, Real.exp_zero, mul_one] using h2
  have hf' : HasDerivAt f f' (β₀ * Real.exp (β₀ - β₀)) := by
    simpa only [sub_self, Real.exp_zero, mul_one] using hf
  have hcomp : HasDerivAt (fun t => f (β₀ * Real.exp (t - β₀))) (f' * β₀) β₀ :=
    show HasDerivAt (f ∘ (fun t => β₀ * Real.exp (t - β₀))) (f' * β₀) β₀ from hf'.comp β₀ he
  exact hcomp.congr_deriv (mul_comm _ _)

private lemma hasDerivAt_of_log_reparam {f : ℝ → ℝ} {β₀ d : ℝ} (hβ₀ : β₀ ≠ 0)
    (h : HasDerivAt (fun t => f (β₀ * Real.exp (t - β₀))) d β₀) :
    HasDerivAt f (d / β₀) β₀ ∧ β₀ * deriv f β₀ = d := by
  have hβ_pos_or : Real.log (β₀ / β₀) = 0 := by rw [div_self hβ₀, Real.log_one]
  -- Directly invert `t ↦ β₀ + log (s / β₀)` locally near `β₀`!
  have hinv_d : HasDerivAt (fun s => β₀ + Real.log (s / β₀)) β₀⁻¹ β₀ := by
    have h1 : HasDerivAt (fun s : ℝ => s / β₀) β₀⁻¹ β₀ := by
      simpa only [one_div] using (hasDerivAt_id' β₀).div_const β₀
    have h2 : HasDerivAt (fun s : ℝ => Real.log (s / β₀)) β₀⁻¹ β₀ := by
      have := h1.log (by rw [div_self hβ₀]; exact one_ne_zero)
      simpa only [div_self hβ₀, div_one] using this
    exact h2.const_add β₀
  have hev : (fun s => f (β₀ * Real.exp ((β₀ + Real.log (s / β₀)) - β₀))) =ᶠ[𝓝 β₀] f := by
    have hpos : ∀ᶠ s in 𝓝 β₀, 0 < s / β₀ :=
      (continuousAt_id.div_const β₀).eventually (isOpen_Ioi.mem_nhds (mem_Ioi.mpr (show 0 < β₀ / β₀ by rw [div_self hβ₀]; exact one_pos)))
    filter_upwards [hpos] with s hs
    rw [add_sub_cancel_left, Real.exp_log hs, mul_div_cancel₀ _ hβ₀]
  have h' : HasDerivAt (fun t => f (β₀ * Real.exp (t - β₀))) d (β₀ + Real.log (β₀ / β₀)) := by
    simpa only [hβ_pos_or, add_zero] using h
  have hcomp : HasDerivAt (fun s => f (β₀ * Real.exp ((β₀ + Real.log (s / β₀)) - β₀))) (d * β₀⁻¹) β₀ :=
    show HasDerivAt ((fun t => f (β₀ * Real.exp (t - β₀))) ∘ (fun s => β₀ + Real.log (s / β₀))) (d * β₀⁻¹) β₀ from
      h'.comp β₀ hinv_d
  have hf_d : HasDerivAt f (d * β₀⁻¹) β₀ := hcomp.congr_of_eventuallyEq hev.symm
  have hf_d' : HasDerivAt f (d / β₀) β₀ := by rwa [div_eq_mul_inv]
  exact ⟨hf_d', by rw [hf_d'.deriv]; field_simp [hβ₀]⟩

set_option maxHeartbeats 2800000 in
/-- **Item 7b — Corollary `pinmodesv4:gram` (Canonical Rule-5 statement)**:
for the literal named real pairings `Canon.bDomRe`, `Canon.cDomRe`, determinant `Canon.gramDeltaDomRe`,
Gram matrix `Canon.gramMatDomRe`, and explicit inverse `Canon.gramMatInvDomRe`,
instantiating `Wave2.pinmodesv4_gram_family` (which wraps `pinmodesv4_gram_abstract`) with ZERO
operator/vector/function existentials (existential binders strictly constants, proofs, and `δ`). -/
theorem pinmodesv4_gram_canon (hF : ColdFamily K K') {ν N₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀)
    {ω ω' : ℝ → ℝ} (hω : Continuous ω) (hω' : Continuous ω') (hωd : ∀ η, HasDerivAt ω (ω' η) η)
    (hωs : ∀ η, 1 ≤ |η| → ω η = 0) (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ (Cg : ℝ) (Dg : ℕ), 0 < Cg ∧
      Tendsto (fun β => Cg * (Canon.a K K' ν β + 1) ^ Dg * Canon.mu K K' ν β) atTop (𝓝 0) ∧
      ∃ β_min : ℝ, ∀ β₀ ≥ β_min,
        ∃ (ha₀ : 0 < Canon.a K K' ν β₀) (δ : ℝ),
          let a₀ := Canon.a K K' ν β₀
          let μ₀ := Canon.mu K K' ν β₀
          let b := Canon.bDomRe K K' ν N₀ β₀ hν1 hν2.le ha₀
          let c := Canon.cDomRe K K' ω ν N₀ β₀ hν1 hν2.le ha₀
          let bdot : Fin 2 → ℝ := fun i => β₀ * deriv (fun t => b t i) β₀
          let cdot : Fin 2 → ℝ := fun i => β₀ * deriv (fun t => c t i) β₀
          let δg := Canon.gramDeltaDomRe K K' ω ν N₀ β₀ hν1 hν2.le ha₀
          let G := Canon.gramMatDomRe K K' ω ν N₀ β₀ hν1 hν2.le ha₀
          let Ginv := Canon.gramMatInvDomRe K K' ω ν N₀ β₀ hν1 hν2.le ha₀
          let δdot : ℝ := -(cdot ⬝ᵥ b β₀ + c β₀ ⬝ᵥ bdot)
          let Gdot : Matrix (Fin 2) (Fin 2) ℝ :=
            -(Matrix.vecMulVec bdot (c β₀) + Matrix.vecMulVec (b β₀) cdot)
          let Ginvdot : Matrix (Fin 2) (Fin 2) ℝ :=
            (-(δdot / δg β₀ ^ 2)) • Matrix.vecMulVec (b β₀) (c β₀) +
              (δg β₀)⁻¹ • (Matrix.vecMulVec bdot (c β₀) + Matrix.vecMulVec (b β₀) cdot)
          let N := Cg * (a₀ + 1) ^ Dg
          0 < δ ∧
          DifferentiableAt ℝ δg β₀ ∧ β₀ * deriv δg β₀ = δdot ∧
          (∀ i j : Fin 2, DifferentiableAt ℝ (fun t => G t i j) β₀ ∧
            β₀ * deriv (fun t => G t i j) β₀ = Gdot i j) ∧
          |δg β₀ - 1| + |β₀ * deriv δg β₀| + fin2MatNorm (G β₀ - 1) + fin2MatNorm Gdot ≤ N * μ₀ ∧
          1 / 2 ≤ |δg β₀| ∧ δg β₀ ≠ 0 ∧
          G β₀ * Ginv β₀ = 1 ∧ Ginv β₀ * G β₀ = 1 ∧
          DifferentiableAt ℝ (fun t => (δg t)⁻¹) β₀ ∧
          β₀ * deriv (fun t => (δg t)⁻¹) β₀ = -(δdot / δg β₀ ^ 2) ∧
          (∀ i j : Fin 2, DifferentiableAt ℝ (fun t => Ginv t i j) β₀ ∧
            β₀ * deriv (fun t => Ginv t i j) β₀ = Ginvdot i j) ∧
          fin2MatNorm (Ginv β₀ - 1) + fin2MatNorm Ginvdot + |β₀ * deriv (fun t => (δg t)⁻¹) β₀| ≤ N * μ₀ ∧
          ∀ i : Fin 2,
            let δi : ℝ → ℝ := fun t => 1 - b t i * c t i
            let δidot : ℝ := -(bdot i * c β₀ i + b β₀ i * cdot i)
            DifferentiableAt ℝ δi β₀ ∧ β₀ * deriv δi β₀ = δidot ∧
            |δi β₀ - 1| + |β₀ * deriv δi β₀| ≤ N * μ₀ ∧
            1 / 2 ≤ |δi β₀| ∧ δi β₀ ≠ 0 ∧
            DifferentiableAt ℝ (fun t => (δi t)⁻¹) β₀ ∧
            β₀ * deriv (fun t => (δi t)⁻¹) β₀ = -(δidot / δi β₀ ^ 2) ∧
            |(δi β₀)⁻¹ - 1| + |β₀ * deriv (fun t => (δi t)⁻¹) β₀| ≤ N * μ₀ := by
  obtain ⟨C_b, D_b, hCb0, β_b, hb_fam⟩ := pinmodesv4_b_canon hF hν1 hν2 hN₀
  obtain ⟨C_c, _, D_c, _, hCc0, _, β_c, hc_fam⟩ :=
    pinmodesv4_theorem_canon hF hν1 hν2 hN₀ (K_strip := 0) le_rfl hω hω' hωd hωs hd₀
  obtain ⟨hCg0, htend, β_g, hg_fam⟩ :=
    pinmodesv4_gram_family hF hν1 hν2 (Cb := 2 * C_b) (Cc := 2 * C_c) (by positivity) (by positivity) D_b D_c
  refine ⟨9 * (2 * C_b + 1) * (2 * C_c + 1), D_b + D_c, hCg0, htend,
    max (max β_b β_c) (max β_g 1), fun β₀ hβ₀ => ?_⟩
  have hβ_b : β_b ≤ β₀ := (le_max_left _ _).trans ((le_max_left _ _).trans hβ₀)
  have hβ_c : β_c ≤ β₀ := (le_max_right _ _).trans ((le_max_left _ _).trans hβ₀)
  have hβ_g : β_g ≤ β₀ := (le_max_left _ _).trans ((le_max_right _ _).trans hβ₀)
  have hβ_pos : 0 < β₀ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans ((le_max_right _ _).trans hβ₀))
  obtain ⟨ha₀, δ_b, hδ_b, _, hPb0, _, _, _, _, hbs_cd, hba_cd, _, _, hbs_bd, hba_bd⟩ := hb_fam β₀ hβ_b
  obtain ⟨ha_c, δ_c, hδ_c, _, _, _, _, _, _, _, _, _, _, hcs_d, _, _, hca_d, _, _, hcS_Pb, hcA_Pb, _, _⟩ :=
    hc_fam β₀ hβ_c
  obtain rfl : ha₀ = ha_c := rfl
  let a₀ := Canon.a K K' ν β₀
  let μ₀ := Canon.mu K K' ν β₀
  let P_b := Canon.Pb K K' ν β₀
  let b := Canon.bDomRe K K' ν N₀ β₀ hν1 hν2.le ha₀
  let c := Canon.cDomRe K K' ω ν N₀ β₀ hν1 hν2.le ha₀
  let bdot : Fin 2 → ℝ := fun i => β₀ * deriv (fun t => b t i) β₀
  let cdot : Fin 2 → ℝ := fun i => β₀ * deriv (fun t => c t i) β₀
  let b_log : ℝ → Fin 2 → ℝ := fun t i => b (β₀ * Real.exp (t - β₀)) i
  let c_log : ℝ → Fin 2 → ℝ := fun t i => c (β₀ * Real.exp (t - β₀)) i
  have hb_d : ∀ i : Fin 2, DifferentiableAt ℝ (fun t => Canon.bDom K K' ν N₀ β₀ hν1 hν2.le ha₀ t i) β₀ := by
    intro i; fin_cases i
    · exact (hbs_cd.contDiffAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_b))).differentiableAt one_ne_zero
    · exact (hba_cd.contDiffAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_b))).differentiableAt one_ne_zero
  have hc_d : ∀ i : Fin 2, DifferentiableAt ℝ (fun t => Canon.cDom K K' ω ν N₀ β₀ hν1 hν2.le ha₀ t i) β₀ := by
    intro i; fin_cases i; exact hcs_d; exact hca_d
  have hb_re_d : ∀ i : Fin 2, HasDerivAt (fun t => b t i) (deriv (fun t => b t i) β₀) β₀ := fun i =>
    have h := (hasDerivAt_re_and_log_canon (hb_d i)).1
    h.deriv ▸ h
  have hc_re_d : ∀ i : Fin 2, HasDerivAt (fun t => c t i) (deriv (fun t => c t i) β₀) β₀ := fun i =>
    have h := (hasDerivAt_re_and_log_canon (hc_d i)).1
    h.deriv ▸ h
  have hb_log_d : ∀ i : Fin 2, HasDerivAt (fun t => b_log t i) (bdot i) β₀ := fun i =>
    log_reparam_hasDerivAt (hb_re_d i)
  have hc_log_d : ∀ i : Fin 2, HasDerivAt (fun t => c_log t i) (cdot i) β₀ := fun i =>
    log_reparam_hasDerivAt (hc_re_d i)
  have hb_log_0 : b_log β₀ = b β₀ := funext fun i => by dsimp only [b_log]; rw [sub_self, Real.exp_zero, mul_one]
  have hc_log_0 : c_log β₀ = c β₀ := funext fun i => by dsimp only [c_log]; rw [sub_self, Real.exp_zero, mul_one]
  -- `fin2VecNorm` bounds from `hbs_bd, hba_bd, hcS_Pb, hcA_Pb`
  have hb_norm : fin2VecNorm (b_log β₀) + fin2VecNorm bdot ≤ 2 * C_b * (a₀ + 1) ^ D_b * μ₀ * P_b := by
    rw [hb_log_0]; unfold fin2VecNorm
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    have h0r : |b β₀ 0| ≤ ‖Canon.bDom K K' ν N₀ β₀ hν1 hν2.le ha₀ β₀ 0‖ := Complex.abs_re_le_norm _
    have h1r : |b β₀ 1| ≤ ‖Canon.bDom K K' ν N₀ β₀ hν1 hν2.le ha₀ β₀ 1‖ := Complex.abs_re_le_norm _
    have h0d : |bdot 0| ≤ ‖β₀ • deriv (fun t => Canon.bDom K K' ν N₀ β₀ hν1 hν2.le ha₀ t 0) β₀‖ :=
      (hasDerivAt_re_and_log_canon (hb_d 0)).2.2
    have h1d : |bdot 1| ≤ ‖β₀ • deriv (fun t => Canon.bDom K K' ν N₀ β₀ hν1 hν2.le ha₀ t 1) β₀‖ :=
      (hasDerivAt_re_and_log_canon (hb_d 1)).2.2
    linarith only [h0r, h1r, h0d, h1d, hbs_bd, hba_bd]
  have hc_norm : fin2VecNorm (c_log β₀) + fin2VecNorm cdot ≤ 2 * C_c * (a₀ + 1) ^ D_c / P_b := by
    rw [hc_log_0]; unfold fin2VecNorm
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    have h0r : |c β₀ 0| ≤ ‖Canon.cDom K K' ω ν N₀ β₀ hν1 hν2.le ha₀ β₀ 0‖ := Complex.abs_re_le_norm _
    have h1r : |c β₀ 1| ≤ ‖Canon.cDom K K' ω ν N₀ β₀ hν1 hν2.le ha₀ β₀ 1‖ := Complex.abs_re_le_norm _
    have h0d : |cdot 0| ≤ ‖β₀ • deriv (fun t => Canon.cDom K K' ω ν N₀ β₀ hν1 hν2.le ha₀ t 0) β₀‖ :=
      (hasDerivAt_re_and_log_canon (hc_d 0)).2.2
    have h1d : |cdot 1| ≤ ‖β₀ • deriv (fun t => Canon.cDom K K' ω ν N₀ β₀ hν1 hν2.le ha₀ t 1) β₀‖ :=
      (hasDerivAt_re_and_log_canon (hc_d 1)).2.2
    have hs : ‖Canon.cDom K K' ω ν N₀ β₀ hν1 hν2.le ha₀ β₀ 0‖ +
        ‖β₀ • deriv (fun t => Canon.cDom K K' ω ν N₀ β₀ hν1 hν2.le ha₀ t 0) β₀‖ ≤ C_c * (a₀ + 1) ^ D_c / P_b := by
      dsimp only [a₀, P_b]
      linarith only [hcS_Pb, norm_nonneg (Canon.pin K K' ω ν β₀ (dom0Incl ha₀ (β₀ • deriv (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀) β₀)))]
    have ha : ‖Canon.cDom K K' ω ν N₀ β₀ hν1 hν2.le ha₀ β₀ 1‖ +
        ‖β₀ • deriv (fun t => Canon.cDom K K' ω ν N₀ β₀ hν1 hν2.le ha₀ t 1) β₀‖ ≤ C_c * (a₀ + 1) ^ D_c / P_b := by
      dsimp only [a₀, P_b]
      linarith only [hcA_Pb, norm_nonneg (Canon.pin K K' ω ν β₀ (dom0Incl ha₀ (β₀ • deriv (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀) β₀)))]
    have hadd : C_c * (a₀ + 1) ^ D_c / P_b + C_c * (a₀ + 1) ^ D_c / P_b = 2 * C_c * (a₀ + 1) ^ D_c / P_b := by ring
    linarith only [h0r, h1r, h0d, h1d, hs, ha, hadd]
  obtain ⟨hδ_d, hG_d, hG_bd, hδ_half, hδ_ne, hGGinv, hGinvG, hδinv_d, hGinv_d, hGinv_bd, hscal⟩ :=
    hg_fam β₀ hβ_g hPb0 hb_log_d hc_log_d hb_norm hc_norm
  -- Identify `Canon.gramDeltaDomRe`, `Canon.gramMatDomRe`, `Canon.gramMatInvDomRe` with the `pinmodesv4_gram_family` expressions!
  have hδg_eq : ∀ s, 1 - c s ⬝ᵥ b s = Canon.gramDeltaDomRe K K' ω ν N₀ β₀ hν1 hν2.le ha₀ s := fun s => rfl
  have hG_eq : ∀ s, (1 - Matrix.vecMulVec (b s) (c s) : Matrix (Fin 2) (Fin 2) ℝ) =
      Canon.gramMatDomRe K K' ω ν N₀ β₀ hν1 hν2.le ha₀ s := fun s => by
    ext i j
    simp only [Canon.gramMatDomRe, Matrix.of_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply]
    rfl
  have hGinv_eq : ∀ s, (1 + (1 - c s ⬝ᵥ b s)⁻¹ • Matrix.vecMulVec (b s) (c s) : Matrix (Fin 2) (Fin 2) ℝ) =
      Canon.gramMatInvDomRe K K' ω ν N₀ β₀ hν1 hν2.le ha₀ s := fun s => by
    ext i j
    simp only [Canon.gramMatInvDomRe, Canon.gramDeltaDomRe, dotProduct, Matrix.of_apply,
      Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    rfl
  have hδ_re := hasDerivAt_of_log_reparam (f := Canon.gramDeltaDomRe K K' ω ν N₀ β₀ hν1 hν2.le ha₀) hβ_pos.ne'
    (by
      have hf : (fun t => 1 - c_log t ⬝ᵥ b_log t) =
          fun t => Canon.gramDeltaDomRe K K' ω ν N₀ β₀ hν1 hν2.le ha₀ (β₀ * Real.exp (t - β₀)) :=
        funext fun t => hδg_eq (β₀ * Real.exp (t - β₀))
      rw [hf, hb_log_0, hc_log_0] at hδ_d; exact hδ_d)
  have hδinv_re := hasDerivAt_of_log_reparam (f := fun s => (Canon.gramDeltaDomRe K K' ω ν N₀ β₀ hν1 hν2.le ha₀ s)⁻¹) hβ_pos.ne'
    (by
      have hf : (fun t => (1 - c_log t ⬝ᵥ b_log t)⁻¹) =
          fun t => (Canon.gramDeltaDomRe K K' ω ν N₀ β₀ hν1 hν2.le ha₀ (β₀ * Real.exp (t - β₀)))⁻¹ :=
        funext fun t => congrArg Inv.inv (hδg_eq (β₀ * Real.exp (t - β₀)))
      dsimp only at hδinv_d
      rw [hf, hb_log_0, hc_log_0, hδg_eq] at hδinv_d; exact hδinv_d)
  have hG_re : ∀ i j : Fin 2,
      HasDerivAt (fun t => Canon.gramMatDomRe K K' ω ν N₀ β₀ hν1 hν2.le ha₀ t i j)
        ((-(Matrix.vecMulVec bdot (c β₀) + Matrix.vecMulVec (b β₀) cdot)) i j / β₀) β₀ ∧
      β₀ * deriv (fun t => Canon.gramMatDomRe K K' ω ν N₀ β₀ hν1 hν2.le ha₀ t i j) β₀ =
        (-(Matrix.vecMulVec bdot (c β₀) + Matrix.vecMulVec (b β₀) cdot)) i j := fun i j =>
    hasDerivAt_of_log_reparam hβ_pos.ne' (by
      have h := hG_d i j
      have hf : (fun t => (1 - Matrix.vecMulVec (b_log t) (c_log t)) i j) =
          fun t => Canon.gramMatDomRe K K' ω ν N₀ β₀ hν1 hν2.le ha₀ (β₀ * Real.exp (t - β₀)) i j :=
        funext fun t => congrFun (congrFun (hG_eq (β₀ * Real.exp (t - β₀))) i) j
      simpa only [hf, hb_log_0, hc_log_0] using h)
  have hGinv_re : ∀ i j : Fin 2,
      HasDerivAt (fun t => Canon.gramMatInvDomRe K K' ω ν N₀ β₀ hν1 hν2.le ha₀ t i j)
        (((-(-(cdot ⬝ᵥ b β₀ + c β₀ ⬝ᵥ bdot) / Canon.gramDeltaDomRe K K' ω ν N₀ β₀ hν1 hν2.le ha₀ β₀ ^ 2)) •
            Matrix.vecMulVec (b β₀) (c β₀) +
          (Canon.gramDeltaDomRe K K' ω ν N₀ β₀ hν1 hν2.le ha₀ β₀)⁻¹ •
            (Matrix.vecMulVec bdot (c β₀) + Matrix.vecMulVec (b β₀) cdot)) i j / β₀) β₀ ∧
      β₀ * deriv (fun t => Canon.gramMatInvDomRe K K' ω ν N₀ β₀ hν1 hν2.le ha₀ t i j) β₀ =
        (((-(-(cdot ⬝ᵥ b β₀ + c β₀ ⬝ᵥ bdot) / Canon.gramDeltaDomRe K K' ω ν N₀ β₀ hν1 hν2.le ha₀ β₀ ^ 2)) •
            Matrix.vecMulVec (b β₀) (c β₀) +
          (Canon.gramDeltaDomRe K K' ω ν N₀ β₀ hν1 hν2.le ha₀ β₀)⁻¹ •
            (Matrix.vecMulVec bdot (c β₀) + Matrix.vecMulVec (b β₀) cdot)) i j) := fun i j =>
    hasDerivAt_of_log_reparam hβ_pos.ne' (by
      have h := hGinv_d i j
      have hf : (fun t => (1 + (1 - c_log t ⬝ᵥ b_log t)⁻¹ • Matrix.vecMulVec (b_log t) (c_log t)) i j) =
          fun t => Canon.gramMatInvDomRe K K' ω ν N₀ β₀ hν1 hν2.le ha₀ (β₀ * Real.exp (t - β₀)) i j :=
        funext fun t => congrFun (congrFun (hGinv_eq (β₀ * Real.exp (t - β₀))) i) j
      simpa only [hf, hδg_eq, hb_log_0, hc_log_0] using h)
  have hμ_eq : famMu K K' ν β₀ = Canon.mu K K' ν β₀ := rfl
  have ha_eq : (mZero K K' β₀ ν).2.2.2.1 = Canon.a K K' ν β₀ := rfl
  refine ⟨ha₀, min δ_b δ_c, lt_min hδ_b hδ_c, hδ_re.1.differentiableAt, hδ_re.2,
    fun i j => ⟨(hG_re i j).1.differentiableAt, (hG_re i j).2⟩, ?_, ?_, ?_, ?_, ?_,
    hδinv_re.1.differentiableAt, hδinv_re.2,
    fun i j => ⟨(hGinv_re i j).1.differentiableAt, (hGinv_re i j).2⟩, ?_, fun i => ?_⟩
  · rw [hδ_re.2]; simpa only [hb_log_0, hc_log_0, hδg_eq, hG_eq, hμ_eq, ha_eq] using hG_bd
  · simpa only [hb_log_0, hc_log_0, hδg_eq] using hδ_half
  · simpa only [hb_log_0, hc_log_0, hδg_eq] using hδ_ne
  · simpa only [hb_log_0, hc_log_0, hG_eq, hGinv_eq] using hGGinv
  · simpa only [hb_log_0, hc_log_0, hG_eq, hGinv_eq] using hGinvG
  · dsimp only at hGinv_bd
    rw [hb_log_0, hc_log_0, hGinv_eq, hδg_eq, hμ_eq, ha_eq] at hGinv_bd
    rw [hδinv_re.2]
    exact hGinv_bd
  · obtain ⟨hdi_d, hdi_bd, hdi_half, hdi_ne, hdiinv_d, hdiinv_bd⟩ := hscal i
    have h1 := hasDerivAt_of_log_reparam (f := fun s => 1 - b s i * c s i) hβ_pos.ne'
      (by simpa only [hb_log_0, hc_log_0] using hdi_d)
    have h2 := hasDerivAt_of_log_reparam (f := fun s => (1 - b s i * c s i)⁻¹) hβ_pos.ne'
      (by simpa only [hb_log_0, hc_log_0] using hdiinv_d)
    refine ⟨h1.1.differentiableAt, h1.2, ?_, ?_, ?_, h2.1.differentiableAt, h2.2, ?_⟩
    · rw [h1.2]; simpa only [hb_log_0, hc_log_0, hμ_eq, ha_eq] using hdi_bd
    · simpa only [hb_log_0, hc_log_0] using hdi_half
    · simpa only [hb_log_0, hc_log_0] using hdi_ne
    · rw [h2.2]; simpa only [hb_log_0, hc_log_0, hμ_eq, ha_eq] using hdiinv_bd

end PinModesGramCanon

/-! ### Section 5: Item 7c — `pinmodesv4:sigma` (`Canon.sigmaDom`, `Canon.sigmaD`) -/

section PinModesSigmaCanon

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 2000000 in
/-- **Item 7c — Corollary `pinmodesv4:sigma` (Canonical Rule-5 statement)**:
for the literal named row `Canon.sigmaDom` and named bounded dilation extension `Canon.sigmaD`:
rank-two decomposition `Canon.sigmaDom t = c_s(t) • ψ_s(t) + c_a(t) • ℓ_a(t)` on `ball β₀ δ`,
differentiability + `ContinuousAt (deriv ...) β₀`, exact `β₀ • deriv` formula, exact dilation
extension `Canon.sigmaDom β₀ (-dilOp U₁, -dilOp U₂) = Canon.sigmaD (U₁, U₂)`, and
`(pinmodesv4:sigmabound)`, with existential binders strictly constants, proofs, and `δ`. -/
theorem pinmodesv4_sigma_canon (hF : ColdFamily K K') {ν N₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀)
    {ω ω' : ℝ → ℝ} (hω : Continuous ω) (hω' : Continuous ω') (hωd : ∀ η, HasDerivAt ω (ω' η) η)
    (hωs : ∀ η, 1 ≤ |η| → ω η = 0) (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ (C_σ : ℝ) (D_σ : ℕ), 0 < C_σ ∧ ∃ β_min : ℝ, ∀ β₀ ≥ β_min,
      ∃ (ha₀ : 0 < Canon.a K K' ν β₀) (δ : ℝ),
        let a₀ := Canon.a K K' ν β₀
        let Ps := Canon.Ps K K' ν β₀
        let P_b := Canon.Pb K K' ν β₀
        let ψ_s := Canon.psiSdom K K' ν β₀ hν1 hν2.le ha₀
        let ℓ_a := Canon.ellAdom K K' ν N₀ β₀ hν1 hν2.le ha₀
        let c_s : ℝ → ℂ := fun t => Canon.cDom K K' ω ν N₀ β₀ hν1 hν2.le ha₀ t 0
        let c_a : ℝ → ℂ := fun t => Canon.cDom K K' ω ν N₀ β₀ hν1 hν2.le ha₀ t 1
        let σ := Canon.sigmaDom K K' ω ν N₀ β₀ hν1 hν2.le ha₀
        let σD := Canon.sigmaD K K' ω ν N₀ β₀ hν1 hν2.le ha₀
        0 < δ ∧ 0 < Ps ∧ 0 < P_b ∧
        (∀ t ∈ ball β₀ δ, σ t = c_s t • ψ_s t + c_a t • ℓ_a t) ∧
        DifferentiableAt ℝ σ β₀ ∧ ContinuousAt (deriv σ) β₀ ∧
        β₀ • deriv σ β₀ =
          (β₀ • deriv c_s β₀) • ψ_s β₀ + c_s β₀ • (β₀ • deriv ψ_s β₀) +
          (β₀ • deriv c_a β₀) • ℓ_a β₀ + c_a β₀ • (β₀ • deriv ℓ_a β₀) ∧
        (∀ U₁ U₂ : ouDomain ha₀, σ β₀ (-dilOp ha₀ U₁, -dilOp ha₀ U₂) = σD (U₁.1, U₂.1)) ∧
        ‖σ β₀‖ + ‖σD‖ + ‖β₀ • deriv σ β₀‖ ≤ C_σ * (a₀ + 1) ^ D_σ / P_b ∧
        ‖σ β₀‖ + ‖σD‖ + ‖β₀ • deriv σ β₀‖ ≤ 2 * C_σ * (a₀ + 1) ^ D_σ / Ps := by
  obtain ⟨_, _, C_proj, _, _, C_c, C_row, _, _, k_proj, _, _, D_c, D_row,
    _, _, hCproj0, _, _, hCc0, hCrow0, β_pm, hpm⟩ :=
    canon_pinmodes_bundle hF hν1 hν2 hN₀ (K_strip := 0) le_rfl hω hω' hωd hωs hd₀
  obtain ⟨C_σ, hCσ_def⟩ : ∃ x : ℝ, x = 2 * C_c * (2 * C_row + C_proj) + 1 := ⟨_, rfl⟩
  obtain ⟨D_σ, hDσ_def⟩ : ∃ k : ℕ, k = D_c + max D_row k_proj := ⟨_, rfl⟩
  have hCσ0 : 0 < C_σ := by rw [hCσ_def]; positivity
  refine ⟨C_σ, D_σ, hCσ0, β_pm, fun β₀ hβ₀ => ?_⟩
  obtain ⟨ha₀, δ, M⟩ := hpm β₀ hβ₀
  let W := M.hwg
  let Prj := W.hproj
  let P := Prj.hdom
  let a₀ := Canon.a K K' ν β₀
  let Ps := Canon.Ps K K' ν β₀
  let P_b := Canon.Pb K K' ν β₀
  let ψ_s := Canon.psiSdom K K' ν β₀ hν1 hν2.le ha₀
  let ℓ_a := Canon.ellAdom K K' ν N₀ β₀ hν1 hν2.le ha₀
  let c_s : ℝ → ℂ := fun t => Canon.cDom K K' ω ν N₀ β₀ hν1 hν2.le ha₀ t 0
  let c_a : ℝ → ℂ := fun t => Canon.cDom K K' ω ν N₀ β₀ hν1 hν2.le ha₀ t 1
  let σ := Canon.sigmaDom K K' ω ν N₀ β₀ hν1 hν2.le ha₀
  let σD := Canon.sigmaD K K' ω ν N₀ β₀ hν1 hν2.le ha₀
  have ha1 : 1 ≤ a₀ + 1 := by linarith only [P.ha800]
  have hnhds : ball β₀ δ ∈ 𝓝 β₀ := isOpen_ball.mem_nhds (Metric.mem_ball_self P.hδ)
  -- 1. Rank-two decomposition on `ball β₀ δ`
  have hσ_decomp : ∀ t ∈ ball β₀ δ, σ t = c_s t • ψ_s t + c_a t • ℓ_a t := fun t ht =>
    sigmaDom_eq_sum hν1 hν2.le ha₀ (W.hball t ht).2.2.2.2.2.2.2
      (fun g => by rw [(P.hphiA_ball t ht).2.2.1 g, map_smul])
  -- 2. Differentiability, exact derivative formula, and continuity of `deriv σ` at `β₀`
  have hd_ψs : HasDerivAt ψ_s (deriv ψ_s β₀) β₀ :=
    ((W.hpsiS_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hd_ℓa : HasDerivAt ℓ_a (deriv ℓ_a β₀) β₀ :=
    ((P.hellA_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hd_sum : HasDerivAt (fun t => c_s t • ψ_s t + c_a t • ℓ_a t)
      ((deriv c_s β₀ • ψ_s β₀ + c_s β₀ • deriv ψ_s β₀) +
        (deriv c_a β₀ • ℓ_a β₀ + c_a β₀ • deriv ℓ_a β₀)) β₀ :=
    ((M.hcs_d.hasDerivAt.fun_smul hd_ψs).fun_add (M.hca_d.hasDerivAt.fun_smul hd_ℓa)).congr_deriv (by abel)
  have hσ_ev : σ =ᶠ[𝓝 β₀] fun t => c_s t • ψ_s t + c_a t • ℓ_a t := Filter.mem_of_superset hnhds hσ_decomp
  have hd_σ : HasDerivAt σ
      ((deriv c_s β₀ • ψ_s β₀ + c_s β₀ • deriv ψ_s β₀) +
        (deriv c_a β₀ • ℓ_a β₀ + c_a β₀ • deriv ℓ_a β₀)) β₀ :=
    hd_sum.congr_of_eventuallyEq hσ_ev
  have hσ_form : β₀ • deriv σ β₀ =
      (β₀ • deriv c_s β₀) • ψ_s β₀ + c_s β₀ • (β₀ • deriv ψ_s β₀) +
      (β₀ • deriv c_a β₀) • ℓ_a β₀ + c_a β₀ • (β₀ • deriv ℓ_a β₀) := by
    rw [hd_σ.deriv, smul_add, smul_add, smul_add, smul_assoc, smul_comm β₀ (c_s β₀),
      smul_assoc, smul_comm β₀ (c_a β₀)]
    abel
  have hσ_dc : ContinuousAt (deriv σ) β₀ := by
    have hd_ev : deriv σ =ᶠ[𝓝 β₀] fun t =>
        (deriv c_s t • ψ_s t + c_s t • deriv ψ_s t) +
        (deriv c_a t • ℓ_a t + c_a t • deriv ℓ_a t) := by
      filter_upwards [hnhds] with t ht
      have hℓ_d_t : DifferentiableAt ℝ (Canon.pinDom K K' ω ν β₀) t := M.hpin_ball t ht
      have hφs_d_t : DifferentiableAt ℝ (fun s => dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ s)) t :=
        (((dom0Incl ha₀).restrictScalars ℝ).contDiff.comp_contDiffOn W.hphiS_cd).contDiffAt
          (isOpen_ball.mem_nhds ht) |>.differentiableAt one_ne_zero
      have hφa_d_t : DifferentiableAt ℝ (fun s => dom0Incl ha₀ (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀ s)) t :=
        (((dom0Incl ha₀).restrictScalars ℝ).contDiff.comp_contDiffOn P.hphiA_cd).contDiffAt
          (isOpen_ball.mem_nhds ht) |>.differentiableAt one_ne_zero
      have hcs_t : DifferentiableAt ℝ c_s t :=
        (hasDerivAt_clm_apply_clm hℓ_d_t.hasDerivAt hφs_d_t.hasDerivAt).differentiableAt
      have hca_t : DifferentiableAt ℝ c_a t :=
        (hasDerivAt_clm_apply_clm hℓ_d_t.hasDerivAt hφa_d_t.hasDerivAt).differentiableAt
      have hψs_t : DifferentiableAt ℝ ψ_s t := (W.hpsiS_cd.contDiffAt (isOpen_ball.mem_nhds ht)).differentiableAt one_ne_zero
      have hℓa_t : DifferentiableAt ℝ ℓ_a t := (P.hellA_cd.contDiffAt (isOpen_ball.mem_nhds ht)).differentiableAt one_ne_zero
      have hsub_t : σ =ᶠ[𝓝 t] fun s => c_s s • ψ_s s + c_a s • ℓ_a s :=
        Filter.mem_of_superset (isOpen_ball.mem_nhds ht) hσ_decomp
      exact ((((hcs_t.hasDerivAt.fun_smul hψs_t.hasDerivAt).fun_add
        (hca_t.hasDerivAt.fun_smul hℓa_t.hasDerivAt)).congr_deriv (by abel)).congr_of_eventuallyEq hsub_t).deriv
    have hψs_dc : ContinuousAt (deriv ψ_s) β₀ :=
      continuousAt_deriv_of_contDiffOn_one isOpen_ball W.hpsiS_cd (Metric.mem_ball_self P.hδ)
    have hℓa_dc : ContinuousAt (deriv ℓ_a) β₀ :=
      continuousAt_deriv_of_contDiffOn_one isOpen_ball P.hellA_cd (Metric.mem_ball_self P.hδ)
    exact (((M.hcs_dc.smul hd_ψs.continuousAt).add (M.hcs_d.continuousAt.smul hψs_dc)).add
      ((M.hca_dc.smul hd_ℓa.continuousAt).add (M.hca_d.continuousAt.smul hℓa_dc))).congr hd_ev.symm
  -- 3. Bounded dilation extension `Canon.sigmaD`
  have hσD_eq : ∀ U₁ U₂ : ouDomain ha₀, σ β₀ (-dilOp ha₀ U₁, -dilOp ha₀ U₂) = σD (U₁.1, U₂.1) := fun U₁ U₂ => by
    rw [hσ_decomp β₀ (Metric.mem_ball_self P.hδ)]
    dsimp only [ψ_s, ℓ_a]
    rw [W.hpsiS_0, P.hellA_0]
    change c_s β₀ * Canon.psiS K K' ν β₀ hν1 hν2.le ha₀ (-dilOp ha₀ U₁, -dilOp ha₀ U₂) +
        c_a β₀ * Canon.psiA K K' ν β₀ hν1 hν2.le ha₀ (-dilOp ha₀ U₁, -dilOp ha₀ U₂) =
      c_s β₀ * Canon.psiSD K K' ν β₀ hν1 hν2.le ha₀ (U₁.1, U₂.1) +
        c_a β₀ * Canon.psiAD K K' ν β₀ hν1 hν2.le ha₀ (U₁.1, U₂.1)
    rw [psiSD_apply_neg_dil hν1 hν2.le ha₀ Prj.hSU Prj.hSV U₁ U₂,
      psiAD_apply_neg_dil hν1 hν2.le ha₀ Prj.hAU Prj.hAV U₁ U₂]
  -- 4. Equation `(pinmodesv4:sigmabound)`
  let A_c : ℝ := C_c * (a₀ + 1) ^ D_c / P_b
  let R : ℝ := C_row * (a₀ + 1) ^ D_row
  let K_g : ℝ := C_proj * (a₀ + 1) ^ k_proj
  have hAc0 : 0 ≤ A_c := div_nonneg (mul_nonneg hCc0.le (pow_nonneg (by linarith only [P.ha800]) _)) M.hPb0.le
  have hcs_tot : ‖c_s β₀‖ + ‖β₀ • deriv c_s β₀‖ ≤ A_c := by
    linarith only [M.hcS_Pb, norm_nonneg (Canon.pin K K' ω ν β₀ (dom0Incl ha₀ (β₀ • deriv (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀) β₀)))]
  have hca_tot : ‖c_a β₀‖ + ‖β₀ • deriv c_a β₀‖ ≤ A_c := by
    linarith only [M.hcA_Pb, norm_nonneg (Canon.pin K K' ω ν β₀ (dom0Incl ha₀ (β₀ • deriv (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀) β₀)))]
  have hrow_s_bd' : ‖ψ_s β₀‖ + ‖β₀ • deriv ψ_s β₀‖ ≤ R := by dsimp only [ψ_s]; rw [W.hpsiS_0]; exact M.hrow_s_bd
  have hrow_a_bd' : ‖ℓ_a β₀‖ + ‖β₀ • deriv ℓ_a β₀‖ ≤ R := by dsimp only [ℓ_a]; rw [P.hellA_0]; exact M.hrow_a_bd
  have hDS_bd : ‖Canon.psiSD K K' ν β₀ hν1 hν2.le ha₀‖ ≤ K_g :=
    (psiSD_norm_le hν1 hν2.le ha₀ Prj.hSU Prj.hSV).trans (by
      linarith only [Prj.hgraphS,
        norm_nonneg (ax2Op ha₀ ⟨Canon.psiSU K K' ν β₀ hν1 hν2.le ha₀, Prj.hSU⟩),
        norm_nonneg (ax2Op ha₀ ⟨Canon.psiSV K K' ν β₀ hν1 hν2.le ha₀, Prj.hSV⟩)])
  have hDA_bd : ‖Canon.psiAD K K' ν β₀ hν1 hν2.le ha₀‖ ≤ K_g :=
    (psiAD_norm_le hν1 hν2.le ha₀ Prj.hAU Prj.hAV).trans (by
      linarith only [Prj.hgraphA,
        norm_nonneg (ax2Op ha₀ ⟨Canon.psiAU K K' ν β₀ hν1 hν2.le ha₀, Prj.hAU⟩),
        norm_nonneg (ax2Op ha₀ ⟨Canon.psiAV K K' ν β₀ hν1 hν2.le ha₀, Prj.hAV⟩)])
  have hσ_n : ‖σ β₀‖ ≤ 2 * A_c * R := by
    rw [hσ_decomp β₀ (Metric.mem_ball_self P.hδ)]
    calc ‖c_s β₀ • ψ_s β₀ + c_a β₀ • ℓ_a β₀‖
        ≤ ‖c_s β₀‖ * ‖ψ_s β₀‖ + ‖c_a β₀‖ * ‖ℓ_a β₀‖ := by
          simpa only [norm_smul] using norm_add_le (c_s β₀ • ψ_s β₀) (c_a β₀ • ℓ_a β₀)
      _ ≤ A_c * R + A_c * R := add_le_add
          (mul_le_mul (by linarith only [hcs_tot, norm_nonneg (β₀ • deriv c_s β₀)])
            (by linarith only [hrow_s_bd', norm_nonneg (β₀ • deriv ψ_s β₀)]) (norm_nonneg _) hAc0)
          (mul_le_mul (by linarith only [hca_tot, norm_nonneg (β₀ • deriv c_a β₀)])
            (by linarith only [hrow_a_bd', norm_nonneg (β₀ • deriv ℓ_a β₀)]) (norm_nonneg _) hAc0)
      _ = 2 * A_c * R := by ring
  have hσD_n : ‖σD‖ ≤ 2 * A_c * K_g := by
    calc ‖c_s β₀ • Canon.psiSD K K' ν β₀ hν1 hν2.le ha₀ + c_a β₀ • Canon.psiAD K K' ν β₀ hν1 hν2.le ha₀‖
        ≤ ‖c_s β₀‖ * ‖Canon.psiSD K K' ν β₀ hν1 hν2.le ha₀‖ + ‖c_a β₀‖ * ‖Canon.psiAD K K' ν β₀ hν1 hν2.le ha₀‖ := by
          simpa only [norm_smul] using norm_add_le
            (c_s β₀ • Canon.psiSD K K' ν β₀ hν1 hν2.le ha₀) (c_a β₀ • Canon.psiAD K K' ν β₀ hν1 hν2.le ha₀)
      _ ≤ A_c * K_g + A_c * K_g := add_le_add
          (mul_le_mul (by linarith only [hcs_tot, norm_nonneg (β₀ • deriv c_s β₀)]) hDS_bd (norm_nonneg _) hAc0)
          (mul_le_mul (by linarith only [hca_tot, norm_nonneg (β₀ • deriv c_a β₀)]) hDA_bd (norm_nonneg _) hAc0)
      _ = 2 * A_c * K_g := by ring
  have hσdot_n : ‖β₀ • deriv σ β₀‖ ≤ 2 * A_c * R := by
    rw [hσ_form]
    have htri : ‖(β₀ • deriv c_s β₀) • ψ_s β₀ + c_s β₀ • (β₀ • deriv ψ_s β₀) +
        (β₀ • deriv c_a β₀) • ℓ_a β₀ + c_a β₀ • (β₀ • deriv ℓ_a β₀)‖ ≤
        ‖β₀ • deriv c_s β₀‖ * ‖ψ_s β₀‖ + ‖c_s β₀‖ * ‖β₀ • deriv ψ_s β₀‖ +
        ‖β₀ • deriv c_a β₀‖ * ‖ℓ_a β₀‖ + ‖c_a β₀‖ * ‖β₀ • deriv ℓ_a β₀‖ := by
      have h1 := norm_add_le ((β₀ • deriv c_s β₀) • ψ_s β₀ + c_s β₀ • (β₀ • deriv ψ_s β₀) +
        (β₀ • deriv c_a β₀) • ℓ_a β₀) (c_a β₀ • (β₀ • deriv ℓ_a β₀))
      have h2 := norm_add_le ((β₀ • deriv c_s β₀) • ψ_s β₀ + c_s β₀ • (β₀ • deriv ψ_s β₀))
        ((β₀ • deriv c_a β₀) • ℓ_a β₀)
      have h3 := norm_add_le ((β₀ • deriv c_s β₀) • ψ_s β₀) (c_s β₀ • (β₀ • deriv ψ_s β₀))
      rw [norm_smul (c_a β₀)] at h1; rw [norm_smul (β₀ • deriv c_a β₀)] at h2
      rw [norm_smul (β₀ • deriv c_s β₀), norm_smul (c_s β₀)] at h3
      linarith only [h1, h2, h3]
    have hs_part : ‖β₀ • deriv c_s β₀‖ * ‖ψ_s β₀‖ + ‖c_s β₀‖ * ‖β₀ • deriv ψ_s β₀‖ ≤ A_c * R :=
      calc _ ≤ (‖c_s β₀‖ + ‖β₀ • deriv c_s β₀‖) * (‖ψ_s β₀‖ + ‖β₀ • deriv ψ_s β₀‖) := by
              nlinarith only [norm_nonneg (c_s β₀), norm_nonneg (β₀ • deriv c_s β₀),
                norm_nonneg (ψ_s β₀), norm_nonneg (β₀ • deriv ψ_s β₀)]
        _ ≤ A_c * R := mul_le_mul hcs_tot hrow_s_bd' (add_nonneg (norm_nonneg _) (norm_nonneg _)) hAc0
    have ha_part : ‖β₀ • deriv c_a β₀‖ * ‖ℓ_a β₀‖ + ‖c_a β₀‖ * ‖β₀ • deriv ℓ_a β₀‖ ≤ A_c * R :=
      calc _ ≤ (‖c_a β₀‖ + ‖β₀ • deriv c_a β₀‖) * (‖ℓ_a β₀‖ + ‖β₀ • deriv ℓ_a β₀‖) := by
              nlinarith only [norm_nonneg (c_a β₀), norm_nonneg (β₀ • deriv c_a β₀),
                norm_nonneg (ℓ_a β₀), norm_nonneg (β₀ • deriv ℓ_a β₀)]
        _ ≤ A_c * R := mul_le_mul hca_tot hrow_a_bd' (add_nonneg (norm_nonneg _) (norm_nonneg _)) hAc0
    linarith only [htri, hs_part, ha_part]
  have hbd_Pb : ‖σ β₀‖ + ‖σD‖ + ‖β₀ • deriv σ β₀‖ ≤ C_σ * (a₀ + 1) ^ D_σ / P_b := by
    have hp1 : (a₀ + 1) ^ D_row ≤ (a₀ + 1) ^ (max D_row k_proj) := pow_le_pow_right₀ ha1 (le_max_left _ _)
    have hp2 : (a₀ + 1) ^ k_proj ≤ (a₀ + 1) ^ (max D_row k_proj) := pow_le_pow_right₀ ha1 (le_max_right _ _)
    have hRK : 2 * R + K_g ≤ (2 * C_row + C_proj) * (a₀ + 1) ^ (max D_row k_proj) := by
      calc 2 * R + K_g = 2 * C_row * (a₀ + 1) ^ D_row + C_proj * (a₀ + 1) ^ k_proj := by simp only [R, K_g]; ring
        _ ≤ 2 * C_row * (a₀ + 1) ^ (max D_row k_proj) + C_proj * (a₀ + 1) ^ (max D_row k_proj) :=
            add_le_add (mul_le_mul_of_nonneg_left hp1 (by positivity)) (mul_le_mul_of_nonneg_left hp2 hCproj0)
        _ = (2 * C_row + C_proj) * (a₀ + 1) ^ (max D_row k_proj) := by ring
    have hCσ_ge : 2 * C_c * (2 * C_row + C_proj) ≤ C_σ := by rw [hCσ_def]; linarith
    calc ‖σ β₀‖ + ‖σD‖ + ‖β₀ • deriv σ β₀‖
        ≤ 2 * A_c * (2 * R + K_g) := by linarith only [hσ_n, hσD_n, hσdot_n]
      _ ≤ 2 * A_c * ((2 * C_row + C_proj) * (a₀ + 1) ^ (max D_row k_proj)) :=
          mul_le_mul_of_nonneg_left hRK (by positivity)
      _ = 2 * C_c * (2 * C_row + C_proj) * ((a₀ + 1) ^ D_c * (a₀ + 1) ^ (max D_row k_proj)) / P_b := by
          simp only [A_c]; ring
      _ = 2 * C_c * (2 * C_row + C_proj) * (a₀ + 1) ^ D_σ / P_b := by rw [← pow_add, ← hDσ_def]
      _ ≤ C_σ * (a₀ + 1) ^ D_σ / P_b :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCσ_ge (by positivity)) M.hPb0.le
  have hdiv_Ps : C_σ * (a₀ + 1) ^ D_σ / P_b ≤ 2 * C_σ * (a₀ + 1) ^ D_σ / Ps := by
    rw [div_le_div_iff₀ M.hPb0 M.hPs0]
    calc C_σ * (a₀ + 1) ^ D_σ * Ps ≤ C_σ * (a₀ + 1) ^ D_σ * (2 * P_b) :=
          mul_le_mul_of_nonneg_left M.hPs_le_2Pb (by positivity)
      _ = 2 * C_σ * (a₀ + 1) ^ D_σ * P_b := by ring
  exact ⟨ha₀, δ, P.hδ, M.hPs0, M.hPb0, hσ_decomp, hd_σ.differentiableAt, hσ_dc, hσ_form,
    hσD_eq, hbd_Pb, hbd_Pb.trans hdiv_Ps⟩

end PinModesSigmaCanon

end ThermoBlowup.Canon
