/-
Copyright (c) 2026. All rights reserved.

# Track R — Canonical Riesz Rows and `centralgraphv4:projections` (`Canon4.lean`)

Proves the rigid Rule-5 canonical versions of the named Riesz row densities and Item 5a of
`TRACK_R_rigid_statements.md`:

- **Named Riesz row densities**: `Canon.rieszRowU`, `Canon.rieszRowV`, `Canon.psiSU`, `Canon.psiSV`,
  `Canon.psiAU`, `Canon.psiAV`, and fixed-space weighted amplitude row `Canon.chiAmpRowU`,
  `Canon.chiAmpRowV`, `Canon.ellChiAmp`.
- **Shared bundle**: `structure CanonProjAt` and `canon_proj_bundle` (reused in `Canon4b`,
  `Canon5`, `Canon6`).
- **Item 5a**: `centralgraphv4_projections_canon` — reduced resolvent bounds `centralgraphv4:reduced`,
  structured right action with `Canon.reactionDerivOp`, `‖Π̇_s‖ + ‖Π̇_amp‖ ≤ C_proj (a₀ + 1)^k_proj`
  for `Canon.PiS`, `Canon.PiA`, `DstarOp`/`ax2Op` bounds on `Canon.psiSU/V`, `Canon.psiAU/V`, and
  exact amplitude action.

Every existential binder in the headline theorem is strictly a constant (`ℝ`/`ℕ`), a proof, or
the local ball radius `δ : ℝ`.
-/
import ThermoBlowup.Canon3
import ThermoBlowup.CentralSp12
import ThermoBlowup.Wave2_W11

open Real Set Filter Topology MeasureTheory Metric
open scoped ComplexConjugate BoundedContinuousFunction

namespace ThermoBlowup.Canon

open Wave2

/-! ### Section 1: Canonical Riesz Row Densities and `ax2Op`/`DstarOp` Linearity -/

section RieszRows

variable {K K' : ℝ → ℝ → ℝ}

/-- First Riesz density component `w_u ∈ L²(m_a)` of a bounded functional `ψ : H2 a →L[ℂ] ℂ`. -/
noncomputable def rieszRowU {a : ℝ} (ψ : H2 a →L[ℂ] ℂ) : Lp ℂ 2 (ouMeasure a) :=
  (InnerProductSpace.toDual ℂ (Lp ℂ 2 (ouMeasure a))).symm
    (ψ.comp (ContinuousLinearMap.inl ℂ (Lp ℂ 2 (ouMeasure a)) (Lp ℂ 2 (ouMeasure a))))

/-- Second Riesz density component `w_v ∈ L²(m_a)` of a bounded functional `ψ : H2 a →L[ℂ] ℂ`. -/
noncomputable def rieszRowV {a : ℝ} (ψ : H2 a →L[ℂ] ℂ) : Lp ℂ 2 (ouMeasure a) :=
  (InnerProductSpace.toDual ℂ (Lp ℂ 2 (ouMeasure a))).symm
    (ψ.comp (ContinuousLinearMap.inr ℂ (Lp ℂ 2 (ouMeasure a)) (Lp ℂ 2 (ouMeasure a))))

lemma rieszRow_spec {a : ℝ} (ψ : H2 a →L[ℂ] ℂ) (g : H2 a) :
    ψ g = inner ℂ (rieszRowU ψ) g.1 + inner ℂ (rieszRowV ψ) g.2 := by
  have h1 : inner ℂ (rieszRowU ψ) g.1 = ψ (g.1, 0) := by
    unfold rieszRowU
    rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℂ), LinearIsometryEquiv.apply_symm_apply]
    rfl
  have h2 : inner ℂ (rieszRowV ψ) g.2 = ψ (0, g.2) := by
    unfold rieszRowV
    rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℂ), LinearIsometryEquiv.apply_symm_apply]
    rfl
  rw [h1, h2, ← map_add]
  congr 1; ext <;> simp

lemma rieszRow_unique {a : ℝ} {ψ : H2 a →L[ℂ] ℂ} {wu wv : Lp ℂ 2 (ouMeasure a)}
    (hrep : ∀ g : H2 a, ψ g = inner ℂ wu g.1 + inner ℂ wv g.2) :
    wu = rieszRowU ψ ∧ wv = rieszRowV ψ := by
  constructor
  · refine ext_inner_right ℂ fun u => ?_
    have h1 := hrep (u, 0)
    have h2 := rieszRow_spec ψ (u, 0)
    simp only [inner_zero_right, add_zero] at h1 h2
    exact h1.symm.trans h2
  · refine ext_inner_right ℂ fun v => ?_
    have h1 := hrep (0, v)
    have h2 := rieszRow_spec ψ (0, v)
    simp only [inner_zero_right, zero_add] at h1 h2
    exact h1.symm.trans h2

lemma rieszRowU_smul {a : ℝ} (c : ℂ) (ψ : H2 a →L[ℂ] ℂ) :
    rieszRowU (c • ψ) = conj c • rieszRowU ψ := by
  refine (rieszRow_unique (ψ := c • ψ) (wu := conj c • rieszRowU ψ) (wv := conj c • rieszRowV ψ)
    fun g => ?_).1.symm
  rw [smul_apply, rieszRow_spec ψ g, inner_smul_left, inner_smul_left,
    starRingEnd_self_apply, smul_eq_mul, mul_add]

lemma rieszRowV_smul {a : ℝ} (c : ℂ) (ψ : H2 a →L[ℂ] ℂ) :
    rieszRowV (c • ψ) = conj c • rieszRowV ψ := by
  refine (rieszRow_unique (ψ := c • ψ) (wu := conj c • rieszRowU ψ) (wv := conj c • rieszRowV ψ)
    fun g => ?_).2.symm
  rw [smul_apply, rieszRow_spec ψ g, inner_smul_left, inner_smul_left,
    starRingEnd_self_apply, smul_eq_mul, mul_add]

/-- Canonical Riesz density components of `Canon.psiS` and `Canon.psiA`. -/
noncomputable def psiSU (K K' : ℝ → ℝ → ℝ) (ν β : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) : Lp ℂ 2 (ouMeasure (Canon.a K K' ν β)) :=
  rieszRowU (Canon.psiS K K' ν β hν1 hν2 ha)

noncomputable def psiSV (K K' : ℝ → ℝ → ℝ) (ν β : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) : Lp ℂ 2 (ouMeasure (Canon.a K K' ν β)) :=
  rieszRowV (Canon.psiS K K' ν β hν1 hν2 ha)

noncomputable def psiAU (K K' : ℝ → ℝ → ℝ) (ν β : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) : Lp ℂ 2 (ouMeasure (Canon.a K K' ν β)) :=
  rieszRowU (Canon.psiA K K' ν β hν1 hν2 ha)

noncomputable def psiAV (K K' : ℝ → ℝ → ℝ) (ν β : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) : Lp ℂ 2 (ouMeasure (Canon.a K K' ν β)) :=
  rieszRowV (Canon.psiA K K' ν β hν1 hν2 ha)

lemma psiS_riesz_rep {ν β : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (ha : 0 < Canon.a K K' ν β)
    (g : H2 (Canon.a K K' ν β)) :
    Canon.psiS K K' ν β hν1 hν2 ha g =
      inner ℂ (Canon.psiSU K K' ν β hν1 hν2 ha) g.1 +
      inner ℂ (Canon.psiSV K K' ν β hν1 hν2 ha) g.2 :=
  rieszRow_spec _ g

lemma psiA_riesz_rep {ν β : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (ha : 0 < Canon.a K K' ν β)
    (g : H2 (Canon.a K K' ν β)) :
    Canon.psiA K K' ν β hν1 hν2 ha g =
      inner ℂ (Canon.psiAU K K' ν β hν1 hν2 ha) g.1 +
      inner ℂ (Canon.psiAV K K' ν β hν1 hν2 ha) g.2 :=
  rieszRow_spec _ g

/-- Weighted fixed-space amplitude row density components
`χ_β(x) = (m_β(x) / m_{a₀}(x)) (psiAU(β, x), psiAV(β, x))` for any fixed base rate `a₀`. -/
noncomputable def chiAmpRowU (K K' : ℝ → ℝ → ℝ) (ν β a₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) (x : ℝ) : ℂ :=
  ((gw (Canon.a K K' ν β) x / gw a₀ x : ℝ) : ℂ) *
    ouRep ha (Canon.psiAU K K' ν β hν1 hν2 ha) x

noncomputable def chiAmpRowV (K K' : ℝ → ℝ → ℝ) (ν β a₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) (x : ℝ) : ℂ :=
  ((gw (Canon.a K K' ν β) x / gw a₀ x : ℝ) : ℂ) *
    ouRep ha (Canon.psiAV K K' ν β hν1 hν2 ha) x

/-- Total fixed-space bounded amplitude eigenrow `ℓ_χ : H2 a₀ →L[ℂ] ℂ` built from
`Canon.chiAmpRowU` and `Canon.chiAmpRowV` via `R10.toLpOU a₀`. -/
noncomputable def ellChiAmp (K K' : ℝ → ℝ → ℝ) (ν β a₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) : H2 a₀ →L[ℂ] ℂ :=
  (innerSL ℂ (R10.toLpOU a₀ (Canon.chiAmpRowU K K' ν β a₀ hν1 hν2 ha))).comp
    (ContinuousLinearMap.fst ℂ (Lp ℂ 2 (ouMeasure a₀)) (Lp ℂ 2 (ouMeasure a₀))) +
  (innerSL ℂ (R10.toLpOU a₀ (Canon.chiAmpRowV K K' ν β a₀ hν1 hν2 ha))).comp
    (ContinuousLinearMap.snd ℂ (Lp ℂ 2 (ouMeasure a₀)) (Lp ℂ 2 (ouMeasure a₀)))

lemma ax2Op_smul {a : ℝ} (ha : 0 < a) (c : ℂ) (u : ouDomain ha) :
    ax2Op ha (c • u) = c • ax2Op ha u := by
  apply (hermiteBasis ha).repr.injective
  ext n
  rw [repr_ax2Op, map_smul, lp.coeFn_smul, Pi.smul_apply, repr_ax2Op]
  change x2Coeff ((hermiteBasis ha).repr (c • (u : Lp ℂ 2 (ouMeasure a))) : ℕ → ℂ) n =
    c * x2Coeff ((hermiteBasis ha).repr (u : Lp ℂ 2 (ouMeasure a)) : ℕ → ℂ) n
  rw [map_smul]
  rcases n with _ | n <;> simp only [x2Coeff, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] <;> ring

lemma DstarOp_smul {a : ℝ} (ha : 0 < a) (c : ℂ) (u : ouDomain ha) :
    DstarOp ha (c • u) = c • DstarOp ha u := by
  apply (hermiteBasis ha).repr.injective
  ext n
  rw [repr_DstarOp, map_smul, lp.coeFn_smul, Pi.smul_apply, repr_DstarOp]
  change DCoeff ((hermiteBasis ha).repr (c • (u : Lp ℂ 2 (ouMeasure a))) : ℕ → ℂ) n =
    c * DCoeff ((hermiteBasis ha).repr (u : Lp ℂ 2 (ouMeasure a)) : ℕ → ℂ) n
  rw [map_smul]
  rcases n with _ | n <;> simp only [DCoeff, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] <;> ring

set_option maxHeartbeats 800000 in
/-- Exact amplitude projection derivative action `(β₀ • deriv (dom0Incl ∘ PiA) β₀) φA`
derived directly from the `C¹` contour projection `Canon.PiA`. -/
private lemma amp_proj_deriv_action_at {a β₀ δ r₀ lamS lamA : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (hr₀ : 0 < r₀)
    {L₀ : (ouDomain ha).prod (ouDomain ha) →ₗ[ℂ] H2 a}
    {L_dom : ℝ → dom0Submodule ha →L[ℂ] H2 a}
    {Ld_dom : dom0Submodule ha →L[ℂ] H2 a}
    {Pi_a : ℝ → H2 a →L[ℂ] dom0Submodule ha}
    {lamA_fn : ℝ → ℝ}
    {R₀ : ℂ → H2 a →L[ℂ] H2 a}
    {φS φA : (ouDomain ha).prod (ouDomain ha)}
    {ψS ψA : H2 a →L[ℂ] ℂ}
    (hL_hd : HasDerivAt L_dom Ld_dom β₀)
    (hL_at_β₀ : ∀ w : dom0Submodule ha, L_dom β₀ w = L₀ (dom0ToDom ha w))
    (hPa_cd : ContDiffOn ℝ 1 Pi_a (ball β₀ δ))
    (hlamA_cd : ContDiffOn ℝ 1 lamA_fn (ball β₀ δ))
    (hlamA_at : lamA_fn β₀ = lamA)
    (hPa_idem : ∀ t ∈ ball β₀ δ, ∀ g, Pi_a t (dom0Incl ha (Pi_a t g)) = Pi_a t g)
    (hPa_right : ∀ t ∈ ball β₀ δ, ∀ g, L_dom t (Pi_a t g) = (lamA_fn t : ℂ) • dom0Incl ha (Pi_a t g))
    (HR₀ : IsResolventOn L₀ (nonEig L₀) R₀)
    (hS0 : sphere (0 : ℂ) r₀ ⊆ nonEig L₀)
    (hRc0 : ContinuousOn R₀ (sphere (0 : ℂ) r₀))
    (hlamA_in : |lamA| < r₀) (hlam_ne : lamS ≠ lamA)
    (hPa_at : ∀ g, dom0Incl ha (Pi_a β₀ g) = ψA g • (φA : H2 a))
    (hP0_split : ∀ g, rieszP R₀ 0 r₀ g = ψS g • (φS : H2 a) + ψA g • (φA : H2 a))
    (hφA_eig : L₀ φA = (lamA : ℂ) • (φA : H2 a))
    (hψS_eig : ∀ U, ψS (L₀ U) = (lamS : ℂ) * ψS (U : H2 a))
    (hψS_A : ψS (φA : H2 a) = 0)
    (hψA_1 : ψA (φA : H2 a) = 1) :
    (β₀ • deriv (fun t => (dom0Incl ha).comp (Pi_a t)) β₀) (φA : H2 a) =
      cauchyRes R₀ 0 r₀ (lamA : ℂ) (β₀ • Ld_dom (dom0OfDom ha φA)) +
        (((lamA : ℂ) - (lamS : ℂ))⁻¹ * ψS (β₀ • Ld_dom (dom0OfDom ha φA))) • (φS : H2 a) := by
  have hnhds : ball β₀ δ ∈ 𝓝 β₀ := isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)
  have hd_Pa : HasDerivAt Pi_a (deriv Pi_a β₀) β₀ :=
    ((hPa_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hd_lamA : HasDerivAt lamA_fn (deriv lamA_fn β₀) β₀ :=
    ((hlamA_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hd_P : HasDerivAt (fun t => (dom0Incl ha).comp (Pi_a t))
      ((dom0Incl ha).comp (deriv Pi_a β₀)) β₀ :=
    hasDerivAt_comp_left_clm (dom0Incl ha) hd_Pa
  have hPa_φA : Pi_a β₀ (φA : H2 a) = dom0OfDom ha φA :=
    dom0Incl_injective ha (by rw [hPa_at, hψA_1, one_smul, dom0Incl_dom0OfDom])
  -- Differentiate `Pi_a t (dom0Incl (Pi_a t φA)) = Pi_a t φA` at `β₀` to show `ψA(v) = 0`
  let v_dom : dom0Submodule ha := β₀ • deriv Pi_a β₀ (φA : H2 a)
  let v : H2 a := dom0Incl ha v_dom
  have hv_eq : (β₀ • deriv (fun t => (dom0Incl ha).comp (Pi_a t)) β₀) (φA : H2 a) = v := by
    rw [hd_P.deriv]
    change β₀ • dom0Incl ha (deriv Pi_a β₀ (φA : H2 a)) = dom0Incl ha (β₀ • deriv Pi_a β₀ (φA : H2 a))
    rw [(dom0Incl ha).map_smul_of_tower]
  have hd_v : HasDerivAt (fun t => Pi_a t (φA : H2 a)) (deriv Pi_a β₀ (φA : H2 a)) β₀ :=
    (hasDerivAt_clm_apply_clm hd_Pa (hasDerivAt_const β₀ (φA : H2 a))).congr_deriv (by simp)
  have hd_vH : HasDerivAt (fun t => dom0Incl ha (Pi_a t (φA : H2 a)))
      (dom0Incl ha (deriv Pi_a β₀ (φA : H2 a))) β₀ :=
    ((dom0Incl ha).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt β₀ hd_v
  have hψA_v : ψA v = 0 := by
    have hcomp := hasDerivAt_clm_apply_clm hd_Pa hd_vH
    have hev : (fun t => Pi_a t (dom0Incl ha (Pi_a t (φA : H2 a)))) =ᶠ[𝓝 β₀]
        fun t => Pi_a t (φA : H2 a) :=
      Filter.eventually_of_mem hnhds fun t ht => hPa_idem t ht (φA : H2 a)
    have huniq := (hcomp.congr_of_eventuallyEq hev.symm).unique hd_v
    rw [hPa_φA, dom0Incl_dom0OfDom] at huniq
    have h1 := congrArg (fun u => ψA (dom0Incl ha (β₀ • u))) huniq
    rw [smul_add, map_add, map_add] at h1
    have h2 : dom0Incl ha (β₀ • Pi_a β₀ (dom0Incl ha (deriv Pi_a β₀ (φA : H2 a)))) = ψA v • (φA : H2 a) := by
      rw [(dom0Incl ha).map_smul_of_tower, hPa_at, ← smul_assoc]
      congr 1
      change β₀ • ψA (dom0Incl ha (deriv Pi_a β₀ (φA : H2 a))) = ψA (dom0Incl ha (β₀ • deriv Pi_a β₀ (φA : H2 a)))
      rw [(dom0Incl ha).map_smul_of_tower, ψA.map_smul_of_tower]
    rw [h2, ψA.map_smul, smul_eq_mul, hψA_1, mul_one] at h1
    have h3 : ψA v + ψA v = ψA v := h1
    linear_combination h3
  -- Differentiate `L_dom t (Pi_a t φA) = lamA_fn t • dom0Incl (Pi_a t φA)` at `β₀`
  have hdiff_eig : β₀ • Ld_dom (dom0OfDom ha φA) + L₀ (dom0ToDom ha v_dom) =
      ((β₀ * deriv lamA_fn β₀ : ℝ) : ℂ) • (φA : H2 a) + (lamA : ℂ) • v := by
    have hLHS := hasDerivAt_clm_apply_clm hL_hd hd_v
    have hRHS := (hd_lamA.ofReal_comp.smul hd_vH).congr_deriv (add_comm _ _)
    have hev : (fun t => L_dom t (Pi_a t (φA : H2 a))) =ᶠ[𝓝 β₀]
        fun t => (lamA_fn t : ℂ) • dom0Incl ha (Pi_a t (φA : H2 a)) :=
      Filter.eventually_of_mem hnhds fun t ht => hPa_right t ht (φA : H2 a)
    have hraw := (hLHS.congr_of_eventuallyEq hev.symm).unique hRHS
    rw [hPa_φA, dom0Incl_dom0OfDom, hlamA_at, hL_at_β₀] at hraw
    have h1 := congrArg (β₀ • ·) hraw
    rw [smul_add, smul_add] at h1
    have hL_sm : β₀ • L₀ (dom0ToDom ha (deriv Pi_a β₀ (φA : H2 a))) = L₀ (dom0ToDom ha v_dom) := by
      have hsc : dom0ToDom ha v_dom = (β₀ : ℂ) • dom0ToDom ha (deriv Pi_a β₀ (φA : H2 a)) :=
        Subtype.ext ((dom0Incl ha).map_smul_of_tower β₀ _ |>.trans (Complex.coe_smul β₀ _).symm)
      rw [hsc, map_smul, Complex.coe_smul]
      rfl
    have hlam_sm : β₀ • ((deriv lamA_fn β₀ : ℝ) : ℂ) • (φA : H2 a) =
        ((β₀ * deriv lamA_fn β₀ : ℝ) : ℂ) • (φA : H2 a) := by
      rw [Complex.ofReal_mul, mul_smul, Complex.coe_smul]
      rfl
    have hv_sm : β₀ • ((lamA : ℂ) • dom0Incl ha (deriv Pi_a β₀ (φA : H2 a))) = (lamA : ℂ) • v := by
      rw [smul_comm, ← (dom0Incl ha).map_smul_of_tower]
    rwa [hL_sm, hlam_sm, hv_sm] at h1
  -- Compute `ψS v` and `(1 - Π₀) v = cauchyRes R₀ 0 r₀ lamA (β₀ • Ld_dom φA)`
  have hψS_v : ψS v = ((lamA : ℂ) - (lamS : ℂ))⁻¹ * ψS (β₀ • Ld_dom (dom0OfDom ha φA)) := by
    have h1 := congrArg ψS hdiff_eig
    rw [map_add, map_add, hψS_eig, ψS.map_smul ((β₀ * deriv lamA_fn β₀ : ℝ) : ℂ), ψS.map_smul (lamA : ℂ),
      hψS_A, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at h1
    change ψS (β₀ • Ld_dom (dom0OfDom ha φA)) + (lamS : ℂ) * ψS v = (lamA : ℂ) * ψS v at h1
    have hne : (lamA : ℂ) - (lamS : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_injective.ne hlam_ne.symm)
    have h2 : ((lamA : ℂ) - (lamS : ℂ)) * ψS v = ψS (β₀ • Ld_dom (dom0OfDom ha φA)) := by
      linear_combination -h1
    rw [← h2, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  have hdistA : dist (lamA : ℂ) 0 < r₀ := by
    rwa [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
  have hQ_v : v - rieszP R₀ 0 r₀ v = cauchyRes R₀ 0 r₀ (lamA : ℂ) (β₀ • Ld_dom (dom0OfDom ha φA)) := by
    have hrew : (lamA : ℂ) • v - L₀ (dom0ToDom ha v_dom) =
        β₀ • Ld_dom (dom0OfDom ha φA) - ((β₀ * deriv lamA_fn β₀ : ℝ) : ℂ) • (φA : H2 a) := by
      have hsub := congrArg (fun x : H2 a => x - L₀ (dom0ToDom ha v_dom) - ((β₀ * deriv lamA_fn β₀ : ℝ) : ℂ) • (φA : H2 a)) hdiff_eig
      calc (lamA : ℂ) • v - L₀ (dom0ToDom ha v_dom)
          = (((β₀ * deriv lamA_fn β₀ : ℝ) : ℂ) • (φA : H2 a) + (lamA : ℂ) • v) -
              L₀ (dom0ToDom ha v_dom) - ((β₀ * deriv lamA_fn β₀ : ℝ) : ℂ) • (φA : H2 a) := by abel
        _ = (β₀ • Ld_dom (dom0OfDom ha φA) + L₀ (dom0ToDom ha v_dom)) -
              L₀ (dom0ToDom ha v_dom) - ((β₀ * deriv lamA_fn β₀ : ℝ) : ℂ) • (φA : H2 a) := hsub.symm
        _ = β₀ • Ld_dom (dom0OfDom ha φA) - ((β₀ * deriv lamA_fn β₀ : ℝ) : ℂ) • (φA : H2 a) := by abel
    have hkill : cauchyRes R₀ 0 r₀ (lamA : ℂ) (φA : H2 a) = 0 :=
      cauchyRes_apply_eigen HR₀ hr₀ hS0 hRc0 hdistA hdistA φA hφA_eig
    have hleft := cauchyRes_apply_sub HR₀ hr₀ hS0 hRc0 hdistA (dom0ToDom ha v_dom)
    change cauchyRes R₀ 0 r₀ (lamA : ℂ) ((lamA : ℂ) • v - L₀ (dom0ToDom ha v_dom)) =
      v - rieszP R₀ 0 r₀ v at hleft
    rw [hrew, map_sub, (cauchyRes R₀ 0 r₀ (lamA : ℂ)).map_smul ((β₀ * deriv lamA_fn β₀ : ℝ) : ℂ),
      hkill, smul_zero, sub_zero] at hleft
    exact hleft.symm
  rw [hv_eq]
  have hsplit := hP0_split v
  rw [hψA_v, zero_smul, add_zero, hψS_v] at hsplit
  calc v = (v - rieszP R₀ 0 r₀ v) + rieszP R₀ 0 r₀ v := (sub_add_cancel _ _).symm
    _ = _ := by rw [hQ_v, hsplit]

end RieszRows

/-! ### Section 2: Item 5a — `centralgraphv4:projections` (`Canon.PiS`, `Canon.PiA`) -/

section ProjectionsCanon

variable {K K' : ℝ → ℝ → ℝ}

/-- Opaque `Prop`-valued bundle for `centralgraphv4:projections` on the named canonical objects. -/
structure CanonProjAt (K K' : ℝ → ℝ → ℝ) {ν N₀ : ℝ}
    (C_red C_rhs C_proj : ℝ) (k_red k_rhs k_proj : ℕ) (β₀ : ℝ)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (ha₀ : 0 < Canon.a K K' ν β₀) (δ : ℝ) : Prop where
  hdom : CanonDomPertAt K K' (N₀ := N₀) β₀ hν1 hν2 ha₀ δ
  hSU : Canon.psiSU K K' ν β₀ hν1 hν2.le ha₀ ∈ ouDomain ha₀
  hSV : Canon.psiSV K K' ν β₀ hν1 hν2.le ha₀ ∈ ouDomain ha₀
  hAU : Canon.psiAU K K' ν β₀ hν1 hν2.le ha₀ ∈ ouDomain ha₀
  hAV : Canon.psiAV K K' ν β₀ hν1 hν2.le ha₀ ∈ ouDomain ha₀
  hS_red : ∀ z ∈ closedBall (0 : ℂ) ((1 / 32 : ℝ) * Canon.a K K' ν β₀ / 2),
    ‖cauchyRes (Canon.res K K' ν β₀ hν1 hν2.le ha₀) 0 ((1 / 32 : ℝ) * Canon.a K K' ν β₀) z‖ ≤
      C_red * (Canon.a K K' ν β₀ + 1) ^ k_red ∧
    ∀ h : Lp ℂ 2 (ouMeasure (Canon.a K K' ν β₀)),
      ‖cauchyRes (Canon.res K K' ν β₀ hν1 hν2.le ha₀) 0 ((1 / 32 : ℝ) * Canon.a K K' ν β₀) z
        (R10.burnSource ν (Canon.prof K K' ν β₀) h)‖ ≤
      C_red * (Canon.a K K' ν β₀) ^ (-(1 / 2 : ℝ)) * ‖h‖
  hrieszC_split : Canon.rieszC K K' ν β₀ hν1 hν2.le ha₀ =
    Canon.rieszS K K' ν β₀ hν1 hν2.le ha₀ + Canon.rieszA K K' ν β₀ hν1 hν2.le ha₀
  hRHS_S :
    let φS := Canon.phiS K K' ν β₀ hν1 hν2.le ha₀
    let gS := ((β₀ * deriv (Canon.a K K' ν) β₀ : ℝ) : ℂ) • (-dom0Dil ha₀ (dom0OfDom ha₀ φS)) +
      ((β₀ * deriv (Canon.mu K K' ν) β₀ : ℝ) : ℂ) • ((φS : H2 (Canon.a K K' ν β₀)).1, 0)
    let hS := Canon.reactionDerivOp K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ φS)
    β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ φS) =
      gS + R10.burnSource ν (Canon.prof K K' ν β₀) hS ∧
    ‖gS‖ + ‖hS‖ ≤ C_rhs * (Canon.a K K' ν β₀ + 1) ^ k_rhs
  hRHS_A :
    let φA := Canon.phiA K K' ν β₀ hν1 hν2.le ha₀
    let gA := ((β₀ * deriv (Canon.a K K' ν) β₀ : ℝ) : ℂ) • (-dom0Dil ha₀ (dom0OfDom ha₀ φA)) +
      ((β₀ * deriv (Canon.mu K K' ν) β₀ : ℝ) : ℂ) • ((φA : H2 (Canon.a K K' ν β₀)).1, 0)
    let hA := Canon.reactionDerivOp K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ φA)
    β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ φA) =
      gA + R10.burnSource ν (Canon.prof K K' ν β₀) hA ∧
    ‖gA‖ + ‖hA‖ ≤ C_rhs * (Canon.a K K' ν β₀ + 1) ^ k_rhs
  hProj_bd :
    ‖β₀ • deriv (fun t => (dom0Incl ha₀).comp (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t)) β₀‖ +
    ‖β₀ • deriv (fun t => (dom0Incl ha₀).comp (Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ t)) β₀‖ ≤
      C_proj * (Canon.a K K' ν β₀ + 1) ^ k_proj
  hpsiS_n : ‖Canon.psiS K K' ν β₀ hν1 hν2.le ha₀‖ ≤ C_proj * (Canon.a K K' ν β₀ + 1) ^ k_proj
  hpsiA_n : ‖Canon.psiA K K' ν β₀ hν1 hν2.le ha₀‖ ≤ C_proj * (Canon.a K K' ν β₀ + 1) ^ k_proj
  hgraphS : ‖DstarOp ha₀ ⟨Canon.psiSU K K' ν β₀ hν1 hν2.le ha₀, hSU⟩‖ +
    ‖DstarOp ha₀ ⟨Canon.psiSV K K' ν β₀ hν1 hν2.le ha₀, hSV⟩‖ +
    ‖ax2Op ha₀ ⟨Canon.psiSU K K' ν β₀ hν1 hν2.le ha₀, hSU⟩‖ +
    ‖ax2Op ha₀ ⟨Canon.psiSV K K' ν β₀ hν1 hν2.le ha₀, hSV⟩‖ ≤
      C_proj * (Canon.a K K' ν β₀ + 1) ^ k_proj
  hgraphA : ‖DstarOp ha₀ ⟨Canon.psiAU K K' ν β₀ hν1 hν2.le ha₀, hAU⟩‖ +
    ‖DstarOp ha₀ ⟨Canon.psiAV K K' ν β₀ hν1 hν2.le ha₀, hAV⟩‖ +
    ‖ax2Op ha₀ ⟨Canon.psiAU K K' ν β₀ hν1 hν2.le ha₀, hAU⟩‖ +
    ‖ax2Op ha₀ ⟨Canon.psiAV K K' ν β₀ hν1 hν2.le ha₀, hAV⟩‖ ≤
      C_proj * (Canon.a K K' ν β₀ + 1) ^ k_proj
  hamp_action :
    (β₀ • deriv (fun t => (dom0Incl ha₀).comp (Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ t)) β₀)
        (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)) =
      cauchyRes (Canon.res K K' ν β₀ hν1 hν2.le ha₀) 0 ((1 / 32 : ℝ) * Canon.a K K' ν β₀)
        (Canon.lamA K K' ν β₀ : ℂ)
        (β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀))) +
      (((Canon.lamA K K' ν β₀ : ℂ) - (Canon.lamS K K' ν β₀ : ℂ))⁻¹ *
        Canon.psiS K K' ν β₀ hν1 hν2.le ha₀
          (β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀
            (dom0OfDom ha₀ (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀)))) •
        (Canon.phiS K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀))
  hdA : HasDerivAt (Canon.a K K' ν) (deriv (Canon.a K K' ν) β₀) β₀
  hdA_bd : |β₀ * deriv (Canon.a K K' ν) β₀| ≤ 3
  hnum_as : ‖Canon.psiA K K' ν β₀ hν1 hν2.le ha₀
      (β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀
        (dom0OfDom ha₀ (Canon.phiS K K' ν β₀ hν1 hν2.le ha₀)))‖ ≤
      C_proj * (Canon.a K K' ν β₀ + 1) ^ k_proj * Canon.mu K K' ν β₀
  hμP_bd : Canon.mu K K' ν β₀ * Pstar (Canon.a K K' ν β₀) ≤
    14400 * 10 ^ 5 * 480 * (Canon.a K K' ν β₀ + 1) ^ 9

set_option maxHeartbeats 2400000 in
theorem canon_proj_bundle (hF : ColdFamily K K') {ν N₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) :
    ∃ (C_red C_rhs C_proj : ℝ) (k_red k_rhs k_proj : ℕ),
      0 ≤ C_red ∧ 0 ≤ C_rhs ∧ 0 ≤ C_proj ∧
      ∃ β_min : ℝ, ∀ β₀ ≥ β_min,
        ∃ (ha₀ : 0 < Canon.a K K' ν β₀) (δ : ℝ),
          CanonProjAt K K' (N₀ := N₀) C_red C_rhs C_proj k_red k_rhs k_proj β₀ hν1 hν2 ha₀ δ := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨β_dom, hdom⟩ := canon_domain_pert_bundle hF hν1 hν2 hN₀
  obtain ⟨Kw_st, KN_st, _, hKw0, hKN0, _, β_st, hst⟩ := canon_central_static_family hF hν1 hν2
  obtain ⟨C_red, C_rhs_p, C_proj_p, k_red, k_rhs_p, k_proj_p, hCred0, hCrhsP0, hCprojP0, β_cp, hcp⟩ :=
    CentralSp.centralgraphv4_projections_family hF hν1 hν2 hN₀
  obtain ⟨C_left, C_num, C_wn, _, _, k_left, k_num, k_wn,
    hCl0, hCn0, hCwn0, _, _, β_lo, hlo⟩ := central_left_and_offdiag_family hF hν1 hν2 hN₀
  obtain ⟨C_dil, β_dil, hCdil0, hdil⟩ := centralspacev4_dilationnorm_canon hF hν1 hν2
  obtain ⟨C_R, hCR0, β_re, hreac⟩ :=
    ampparamv4_reaction_family hF hν1 hν2 hN₀ (r := 1 / 4) (by norm_num) le_rfl
  obtain ⟨β_asm, hasm_all⟩ := ProfileC1.assemblev3_theorem hF
  obtain ⟨_, _, _, _, _, _, _, hasm⟩ := hasm_all ν hνI
  -- Opaque polynomial constants
  obtain ⟨C_rhs, hCrhs_eq⟩ : ∃ x : ℝ, x = 3 * C_dil + 9 * max KN_st 1 + C_R := ⟨_, rfl⟩
  obtain ⟨k_rhs, hkrhs_eq⟩ : ∃ k : ℕ, k = 26 := ⟨_, rfl⟩
  obtain ⟨C_r, hCr_eq⟩ : ∃ x : ℝ, x = (C_red + 1) * C_rhs := ⟨_, rfl⟩
  obtain ⟨k_r, hkr_eq⟩ : ∃ k : ℕ, k = k_red + k_rhs := ⟨_, rfl⟩
  obtain ⟨C_o1, hCo1_eq⟩ : ∃ x : ℝ, x = 4 * C_num * (14400 * 10 ^ 5 * 480) := ⟨_, rfl⟩
  obtain ⟨k_o1, hko1_eq⟩ : ∃ k : ℕ, k = k_num + 9 := ⟨_, rfl⟩
  obtain ⟨C_o2, hCo2_eq⟩ : ∃ x : ℝ, x = 4 * Real.sqrt 2 * C_wn := ⟨_, rfl⟩
  obtain ⟨k_o2, hko2_eq⟩ : ∃ k : ℕ, k = k_wn := ⟨_, rfl⟩
  obtain ⟨C_pS, hCpS_eq⟩ : ∃ x : ℝ, x =
      Real.sqrt 2 * Kw_st * C_r + Real.sqrt 2 * Kw_st * C_o1 * KN_st +
      Real.sqrt 2 * C_left * C_red + KN_st * C_o2 := ⟨_, rfl⟩
  obtain ⟨k_pS, hkpS_eq⟩ : ∃ k : ℕ, k =
      max (max (18 + k_r) (18 + k_o1 + 2)) (max (k_left + k_red) (19 + k_o2)) := ⟨_, rfl⟩
  obtain ⟨C_pA, hCpA_eq⟩ : ∃ x : ℝ, x =
      KN_st * C_r + KN_st * C_o2 + C_left * C_red * KN_st +
      Real.sqrt 2 * Kw_st * C_o1 * KN_st := ⟨_, rfl⟩
  obtain ⟨k_pA, hkpA_eq⟩ : ∃ k : ℕ, k =
      max (max (19 + k_r) (19 + k_o2)) (max (k_left + k_red + 2) (18 + k_o1 + 2)) := ⟨_, rfl⟩
  obtain ⟨C_proj, hCproj_eq⟩ : ∃ x : ℝ, x =
      max (max (C_pS + C_pA) (Real.sqrt 2 * C_proj_p + max (Real.sqrt 2 * Kw_st) KN_st)) C_num := ⟨_, rfl⟩
  obtain ⟨k_proj, hkproj_eq⟩ : ∃ k : ℕ, k = max (max (max k_pS k_pA) (max k_proj_p 19)) k_num := ⟨_, rfl⟩
  have hCrhs0 : 0 ≤ C_rhs := by rw [hCrhs_eq]; positivity
  have hCr0 : 0 ≤ C_r := by rw [hCr_eq]; positivity
  have hCo10 : 0 ≤ C_o1 := by rw [hCo1_eq]; positivity
  have hCo20 : 0 ≤ C_o2 := by rw [hCo2_eq]; positivity
  have hCpS0 : 0 ≤ C_pS := by rw [hCpS_eq]; positivity
  have hCpA0 : 0 ≤ C_pA := by rw [hCpA_eq]; positivity
  have hCproj0 : 0 ≤ C_proj := by
    rw [hCproj_eq]
    exact le_trans (add_nonneg hCpS0 hCpA0) ((le_max_left _ _).trans (le_max_left _ _))
  let β_min : ℝ := max (max (max β_dom β_st) (max β_cp β_lo)) (max (max β_dil β_re) (β_asm + 1))
  refine ⟨C_red, C_rhs, C_proj, k_red, k_rhs, k_proj, hCred0, hCrhs0, hCproj0, β_min, fun β₀ hβ₀ => ?_⟩
  have h1m : max (max β_dom β_st) (max β_cp β_lo) ≤ β₀ := (le_max_left _ _).trans hβ₀
  have h2m : max (max β_dil β_re) (β_asm + 1) ≤ β₀ := (le_max_right _ _).trans hβ₀
  have hβ_dom : β_dom ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans h1m
  have hβ_st : β_st ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans h1m
  have hβ_cp : β_cp ≤ β₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans h1m
  have hβ_lo : β_lo ≤ β₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans h1m
  have hβ_dil : β_dil ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans h2m
  have hβ_re : β_re ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans h2m
  have hβ_asm : β_asm < β₀ := by have := (le_max_right _ _).trans h2m; linarith only [this]
  obtain ⟨ha₀, δ, P⟩ := hdom β₀ hβ_dom
  obtain ⟨_, hst₀⟩ := hst β₀ hβ_st
  obtain ⟨ha800, hc₀, _, _, hμ0, hμ1, hPs0, hPb0, _, _,
    hlamS_neg, hlamS_le1, hlamA_pos, hlamA_le1, hlam_ne,
    hSs, hdistS₀, hks, _,
    hSa0, habsA₀, hka0, _,
    hS0, _,
    hφS_eig, hφS_hilb, hφS_star, _, _, _,
    hφA_eig, hφA_0, hφA_star,
    hψS_1, hψS_A, hψA_S, hψA_1,
    hrieszS_fac, hrieszA_fac, hψS_eig, hψA_eig,
    hψS_n_st, hψA_n_st, hφA_n_st⟩ := hst₀ ha₀
  obtain ⟨ha_cp, Pr_cp, R_cp, _, lamS_cp, lamA_cp, φS_cp, φA_cp, ψS_cp, ψA_cp,
    wuS_cp, wvS_cp, wuA_cp, wvA_cp, _, _, _,
    hPE_cp, hPμ_cp, hPF_cp, HR_cp, _, _, _, _,
    D_S_cp, hlamS_cp_neg, D_A_cp, hlamA_cp_pos, _, _, hlamA_cp_cb,
    _, _, _, hPis_cp_0, hPia_cp_0, hPic_cp_split, hPis_cp_fac, hPia_cp_fac,
    hRed_cp, _, _, _, _, hgraphS_cp, hgraphA_cp, _, hdA_cp, hdA_bd_cp⟩ := hcp β₀ hβ_cp
  obtain rfl : ha₀ = ha_cp := rfl
  obtain ⟨ha_lo, Pr_lo, _, lamS_lo, lamA_lo, φS_lo, φA_lo, ψS_lo, ψA_lo,
    hPE_lo, hPμ_lo, hPF_lo, _, _, _, _, _, _, hμP_lo,
    hlamS_lo_neg, hlamS_lo_le1, hlamA_lo_pos, hlamA_lo_le1, _, hgap_lo,
    hφS_lo_eig, hφS_lo_n, hφS_lo_star, hφA_lo_eig, hφA_lo_0, _,
    hψS_lo_1, _, _, hψA_lo_1, hψS_lo_eig, hψA_lo_eig, _, _, _,
    hleftS_lo, hleftA_lo, hoff_as_lo, hoff_sa_lo⟩ := hlo β₀ hβ_lo
  obtain rfl : ha₀ = ha_lo := rfl
  obtain ⟨_, hdil₀⟩ := hdil β₀ hβ_dil
  obtain ⟨hdilS_bd, _, hdilA_bd, _⟩ := hdil₀ ha₀
  obtain ⟨ha_re, Pr_re, _, _, lamS_re, lamA_re, φS_re, φA_re, _, hmemS_re, hmemA_re,
    hPE_re, hPμ_re, hPF_re, _, hlamS_re_neg, hlamS_re_le1, hlamA_re_lt,
    hφS_re_eig, hφS_re_n, hφS_re_star, hφA_re_eig, hφA_re_0, _, _, _, hBS_re_n, hBA_re_n⟩ := hreac β₀ hβ_re
  obtain rfl : ha₀ = ha_re := rfl
  obtain ⟨_, _, _, _, _, _, _, _, hvel, _, _, _, _, _⟩ := hasm β₀ hβ_asm.le
  let a₀ : ℝ := Canon.a K K' ν β₀
  let H₀ := H2 a₀
  let L₀ := Canon.L K K' ν β₀ hν1 hν2.le ha₀
  let R₀ := Canon.res K K' ν β₀ hν1 hν2.le ha₀
  let r₀ : ℝ := (1 / 32 : ℝ) * a₀
  let φS := Canon.phiS K K' ν β₀ hν1 hν2.le ha₀
  let φA := Canon.phiA K K' ν β₀ hν1 hν2.le ha₀
  let ψS := Canon.psiS K K' ν β₀ hν1 hν2.le ha₀
  let ψA := Canon.psiA K K' ν β₀ hν1 hν2.le ha₀
  have HR₀ := res_isResolventOn (K := K) (K' := K') hν1 hν2.le ha₀
  have hR₀d := res_differentiableOn (K := K) (K' := K') hν1 hν2.le ha₀
  have hRc0 : ContinuousOn R₀ (sphere (0 : ℂ) r₀) := hR₀d.continuousOn.mono hS0
  have hr₀ : 0 < r₀ := by positivity
  have ha1 : 1 ≤ a₀ + 1 := by linarith only [ha800]
  have hφS_nle1 : ‖(φS : H₀)‖ ≤ 1 := by
    calc ‖(φS : H₀)‖ ≤ hilbNorm (φS : H₀) := norm_le_hilbNorm (a := a₀) _
      _ = 1 := by unfold hilbNorm; rw [hφS_hilb, Real.sqrt_one]
  -- Match `Pr_cp, Pr_lo, Pr_re` operators to `L₀`, and resolvent `R_cp` to `R₀`
  have hL_eq_of : ∀ (Q : CoupledProfile), Q.E = profE K K' β₀ ν (mZero K K' β₀ ν) →
      Q.μ = Canon.mu K K' ν β₀ →
      (∀ x, Q.F x = profE K K' β₀ ν (mZero K K' β₀ ν) x * asmF K K' β₀ ν (mZero K K' β₀ ν) (max x 0)) →
      coupledLin ha₀ hν1 hν2.le Q.Vm Q.Bm (Q.Cm hν0) (Q.Rm hν0) = L₀ := fun Q hQE hQμ hQF =>
    LinearMap.ext fun U =>
      CentralSp.coupledOp_eq_of_eq_EFmu ha₀ hν1 hν2.le (hQE.trans hc₀.1.symm)
        (fun x => (hQF x).trans (congrFun hc₀.2.2 x).symm) (hQμ.trans hc₀.2.1.symm) U
  have hL_cp : coupledLin ha₀ hν1 hν2.le Pr_cp.Vm Pr_cp.Bm (Pr_cp.Cm hν0) (Pr_cp.Rm hν0) = L₀ :=
    hL_eq_of Pr_cp hPE_cp hPμ_cp hPF_cp
  have hL_lo : coupledLin ha₀ hν1 hν2.le Pr_lo.Vm Pr_lo.Bm (Pr_lo.Cm hν0) (Pr_lo.Rm hν0) = L₀ :=
    hL_eq_of Pr_lo hPE_lo hPμ_lo hPF_lo
  have hL_re : coupledLin ha₀ hν1 hν2.le Pr_re.Vm Pr_re.Bm (Pr_re.Cm hν0) (Pr_re.Rm hν0) = L₀ :=
    hL_eq_of Pr_re hPE_re hPμ_re hPF_re
  have hR_cp_eq : ∀ z ∈ nonEig L₀, R_cp z = R₀ z := fun z hz =>
    (hL_cp ▸ HR_cp).eq_of_isResolventOn HR₀ hz
  have hcauchy_cp_eq : ∀ z : ℂ, cauchyRes R_cp 0 r₀ z = cauchyRes R₀ 0 r₀ z := fun z => by
    unfold cauchyRes; congr 1
    exact circleIntegral.integral_congr hr₀.le fun ζ hζ => by congr 1; exact hR_cp_eq ζ (hS0 hζ)
  have hburn_cp_eq : ∀ h : Lp ℂ 2 (ouMeasure a₀),
      R10.burnSource ν Pr_cp h = R10.burnSource ν (Canon.prof K K' ν β₀) h := fun h => by
    have hEeq : Pr_cp.E = (Canon.prof K K' ν β₀).E := hPE_cp.trans hc₀.1.symm
    have hSE : Pr_cp.SE.op h = (Canon.prof K K' ν β₀).SE.op h := by
      apply Lp.ext
      filter_upwards [Pr_cp.SE.op_ae h, (Canon.prof K K' ν β₀).SE.op_ae h] with x h1 h2
      rw [h1, h2]; simp only [CoupledProfile.SE, hEeq]
    simp only [R10.burnSource, ContinuousLinearMap.prod_apply, neg_apply, smul_apply, hSE]
  have hS_red : ∀ z ∈ closedBall (0 : ℂ) (r₀ / 2),
      ‖cauchyRes R₀ 0 r₀ z‖ ≤ C_red * (a₀ + 1) ^ k_red ∧
      ∀ h : Lp ℂ 2 (ouMeasure a₀),
        ‖cauchyRes R₀ 0 r₀ z (R10.burnSource ν (Canon.prof K K' ν β₀) h)‖ ≤
          C_red * a₀ ^ (-(1 / 2 : ℝ)) * ‖h‖ := fun z hz => by
    obtain ⟨h1, h2⟩ := hRed_cp z hz
    change ‖cauchyRes R_cp 0 r₀ z‖ ≤ _ at h1
    change ∀ h, ‖cauchyRes R_cp 0 r₀ z _‖ ≤ _ at h2
    rw [hcauchy_cp_eq z] at h1 h2
    exact ⟨h1, fun h => by rw [← hburn_cp_eq h]; exact h2 h⟩
  -- `Canon.rieszC = Canon.rieszS + Canon.rieszA`
  have hrieszC_split : Canon.rieszC K K' ν β₀ hν1 hν2.le ha₀ =
      Canon.rieszS K K' ν β₀ hν1 hν2.le ha₀ + Canon.rieszA K K' ν β₀ hν1 hν2.le ha₀ := by
    have h1 : rieszP R_cp 0 r₀ = rieszP R₀ 0 r₀ := by
      unfold rieszP cInt; congr 1
      exact circleIntegral.integral_congr hr₀.le fun ζ hζ => by simp only [one_smul]; rw [hR_cp_eq ζ (hS0 hζ)]
    have h2 : rieszP R_cp (pocketZ0 a₀ ν) (1 / 4 * ‖pocketZ0 a₀ ν‖) =
        Canon.rieszS K K' ν β₀ hν1 hν2.le ha₀ := by
      have hrs0 : 0 ≤ 1 / 4 * ‖pocketZ0 a₀ ν‖ := by positivity
      unfold Canon.rieszS rieszP cInt; congr 1
      exact circleIntegral.integral_congr hrs0 fun ζ hζ => by simp only [one_smul]; rw [hR_cp_eq ζ (hSs hζ)]
    have h3 : rieszP R_cp 0 (2 * a₀ * N₀ / kumG (a₀ / 2)) =
        Canon.rieszA K K' ν β₀ hν1 hν2.le ha₀ := by
      have hN₀_pos : 0 < N₀ := lt_of_lt_of_le (by unfold pocketN0; norm_num) hN₀
      have hra0 : 0 ≤ 2 * a₀ * N₀ / kumG (a₀ / 2) := div_nonneg (by positivity) (kumG_pos (half_pos ha₀)).le
      have hP_N0 : rieszP R_cp 0 (2 * a₀ * N₀ / kumG (a₀ / 2)) =
          Canon.rieszAN0 K K' ν N₀ β₀ hν1 hν2.le ha₀ := by
        unfold Canon.rieszAN0 rieszP cInt; congr 1
        refine circleIntegral.integral_congr hra0 fun ζ hζ => ?_
        simp only [one_smul]
        have hSa_L : sphere (0 : ℂ) (2 * a₀ * N₀ / kumG (a₀ / 2)) ⊆ nonEig L₀ := by
          have := (P.hPiA_0).symm
          exact fun w hw => by
            -- `R_cp` is defined on `sphere 0 r_a` because `hcp` proves `sphere 0 r_a ⊆ nonEig L_cp = nonEig L₀`
            have hmem := (P.hRdom w (Or.inr hw)).2 β₀ (Metric.mem_ball_self P.hδ)
            intro u hu
            have hinv := hmem.2.1 (dom0OfDom ha₀ u)
            rw [Ldom_self, dom0ToDom_dom0OfDom, dom0Incl_dom0OfDom, hu, sub_self, map_zero] at hinv
            have h0 := congrArg (dom0Incl ha₀) hinv
            rw [dom0Incl_dom0OfDom, map_zero] at h0; exact h0.symm
        exact hR_cp_eq ζ (hSa_L hζ)
      rw [hP_N0, ← PiA_self hν1 hν2.le ha₀ hN₀_pos.le (fun w hw => by
        have hmem := (P.hRdom w (Or.inr hw)).2 β₀ (Metric.mem_ball_self P.hδ)
        intro u hu
        have hinv := hmem.2.1 (dom0OfDom ha₀ u)
        rw [Ldom_self, dom0ToDom_dom0OfDom, dom0Incl_dom0OfDom, hu, sub_self, map_zero] at hinv
        have h0 := congrArg (dom0Incl ha₀) hinv
        rw [dom0Incl_dom0OfDom, map_zero] at h0; exact h0.symm)]
      exact P.hPiA_0
    exact h1.symm.trans (hPic_cp_split.trans (congrArg₂ (· + ·) (hPis_cp_0.trans h2) (hPia_cp_0.trans h3)))
  have hP0_split : ∀ g : H₀, rieszP R₀ 0 r₀ g = ψS g • (φS : H₀) + ψA g • (φA : H₀) := fun g => by
    change Canon.rieszC K K' ν β₀ hν1 hν2.le ha₀ g = _
    rw [hrieszC_split, add_apply, hrieszS_fac g, hrieszA_fac g]
  -- Helper: align any central eigenbasis `(φS', φA', ψS', ψA')` of `L₀` with `(φS, φA, ψS, ψA)`
  have halign_S : ∀ (φ' : (ouDomain ha₀).prod (ouDomain ha₀)) (lam' : ℝ),
      L₀ φ' = (lam' : ℂ) • (φ' : H₀) → lam' < 0 → |lam'| ≤ 1 →
      ‖(φ' : H₀)‖ = 1 → star (φ' : H₀) = φ' →
      ∃ s : ℝ, 1 ≤ |s| ∧ |s| ≤ Real.sqrt 2 ∧ s ≠ 0 ∧ (φ' : H₀) = (s : ℂ) • (φS : H₀) := by
    intro φ' lam' hφ'e hneg hle1 hnorm hst
    have hdist : dist (lam' : ℂ) 0 < r₀ := by
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; dsimp only [r₀]; linarith only [hle1, ha800]
    have hU := (rieszP_eigen_in HR₀ hr₀.le hS0 hRc0 φ' hφ'e hdist).symm.trans (hP0_split (φ' : H₀))
    have hA0 : ψA (φ' : H₀) = 0 := by
      have h := hψA_eig φ'; rw [hφ'e, map_smul, smul_eq_mul] at h
      have hsub : ((Canon.lamA K K' ν β₀ : ℂ) - (lam' : ℂ)) * ψA (φ' : H₀) = 0 := by linear_combination -h
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (Complex.ofReal_injective.ne (by linarith only [hlamA_pos, hneg])))
    rw [hA0, zero_smul, add_zero] at hU
    have hφS_bd : 1 / Real.sqrt 2 ≤ ‖(φS : H₀)‖ ∧ ‖(φS : H₀)‖ ≤ 1 := by
      have h1 : ‖(φS : H₀).1‖ ^ 2 + ‖(φS : H₀).2‖ ^ 2 = 1 := hφS_hilb
      have hm1 : ‖(φS : H₀).1‖ ≤ ‖(φS : H₀)‖ := le_max_left _ _
      have hm2 : ‖(φS : H₀).2‖ ≤ ‖(φS : H₀)‖ := le_max_right _ _
      have hsq : 1 ≤ 2 * ‖(φS : H₀)‖ ^ 2 := by nlinarith only [h1, hm1, hm2, norm_nonneg (φS : H₀).1, norm_nonneg (φS : H₀).2]
      have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
      refine ⟨?_, hφS_nle1⟩
      rw [div_le_iff₀ hsq2]
      have hsq' : (1 : ℝ) ^ 2 ≤ (‖(φS : H₀)‖ * Real.sqrt 2) ^ 2 := by
        rw [one_pow, mul_pow, Real.sq_sqrt two_pos.le]; linarith only [hsq]
      nlinarith only [hsq', mul_nonneg (norm_nonneg (φS : H₀)) hsq2.le]
    have hφS_ne : (φS : H₀) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hφS_bd; have : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
      linarith only [hφS_bd.1, this]
    have hstar : conj (ψS (φ' : H₀)) = ψS (φ' : H₀) := by
      have h := congrArg star hU; rw [hst, Prod_Lp_star_smul, hφS_star] at h
      have hsub : (conj (ψS (φ' : H₀)) - ψS (φ' : H₀)) • (φS : H₀) = 0 := by rw [sub_smul, ← h, ← hU, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hφS_ne)
    have him : (ψS (φ' : H₀)).im = 0 := by
      have := congrArg Complex.im hstar; simp only [Complex.conj_im] at this; linarith
    let s : ℝ := (ψS (φ' : H₀)).re
    have hsC : ψS (φ' : H₀) = (s : ℂ) := Complex.ext rfl (by simp [him])
    rw [hsC] at hU
    have hn_eq : |s| * ‖(φS : H₀)‖ = 1 := by
      have := congrArg norm hU; rw [hnorm, norm_smul, Complex.norm_real, Real.norm_eq_abs] at this; exact this.symm
    have hs_lo : 1 ≤ |s| := by nlinarith only [hn_eq, hφS_bd.2, abs_nonneg s]
    have hs_hi : |s| ≤ Real.sqrt 2 := by
      have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
      have h1 : |s| * (1 / Real.sqrt 2) ≤ 1 := (mul_le_mul_of_nonneg_left hφS_bd.1 (abs_nonneg s)).trans hn_eq.le
      rwa [mul_one_div, div_le_one hsq2] at h1
    exact ⟨s, hs_lo, hs_hi, by intro h0; rw [h0, abs_zero] at hs_lo; linarith only [hs_lo], hU⟩
  have halign_A : ∀ (φ' : (ouDomain ha₀).prod (ouDomain ha₀)) (lam' : ℝ),
      L₀ φ' = (lam' : ℂ) • (φ' : H₀) → 0 < lam' → |lam'| < r₀ → ouRep ha₀ (φ' : H₀).1 0 = 1 →
      (φ' : H₀) = (φA : H₀) := by
    intro φ' lam' hφ'e hpos hlt hu0
    have hdist : dist (lam' : ℂ) 0 < r₀ := by rwa [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    have hU := (rieszP_eigen_in HR₀ hr₀.le hS0 hRc0 φ' hφ'e hdist).symm.trans (hP0_split (φ' : H₀))
    have hS0' : ψS (φ' : H₀) = 0 := by
      have h := hψS_eig φ'; rw [hφ'e, map_smul, smul_eq_mul] at h
      have hsub : ((Canon.lamS K K' ν β₀ : ℂ) - (lam' : ℂ)) * ψS (φ' : H₀) = 0 := by linear_combination -h
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (Complex.ofReal_injective.ne (by linarith only [hlamS_neg, hpos])))
    rw [hS0', zero_smul, zero_add] at hU
    have hfm := mem_formDomain_of_ouDomain ha₀ ⟨(φA : H₀).1, (Submodule.mem_prod.mp φA.2).1⟩
    have hc : ψA (φ' : H₀) = 1 := by
      have h1 := congrArg (fun p : H₀ => ouRep ha₀ p.1 0) hU
      rw [hu0, Prod.smul_fst, ouRep_smul_of_mem ha₀ _ hfm (smul_mem_formDomain ha₀ _ hfm) le_rfl,
        hφA_0, mul_one] at h1; exact h1.symm
    rwa [hc, one_smul] at hU
  have halign_ψS : ∀ (ψ' : H₀ →L[ℂ] ℂ) (s : ℝ),
      (∀ U, ψ' (L₀ U) = (Canon.lamS K K' ν β₀ : ℂ) * ψ' (U : H₀)) →
      ψ' ((s : ℂ) • (φS : H₀)) = 1 → ψS = (s : ℂ) • ψ' := fun ψ' s hψ'e hψ'1 => by
    have hdistS0 : dist (Canon.lamS K K' ν β₀ : ℂ) 0 < r₀ := by
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; dsimp only [r₀]; linarith only [hlamS_le1, ha800]
    have hA0 : ψ' (φA : H₀) = 0 := by
      have h := hψ'e φA; rw [hφA_eig, map_smul, smul_eq_mul] at h
      have hsub : ((Canon.lamA K K' ν β₀ : ℂ) - (Canon.lamS K K' ν β₀ : ℂ)) * ψ' (φA : H₀) = 0 := by linear_combination h
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (Complex.ofReal_injective.ne hlam_ne.symm))
    have hS1 : (s : ℂ) * ψ' (φS : H₀) = 1 := by rwa [map_smul, smul_eq_mul] at hψ'1
    refine ContinuousLinearMap.ext fun g => ?_
    have hP := left_eig_rieszP_eq HR₀ hr₀ hS0 hRc0 hdistS0 hψ'e g
    rw [hP0_split g, map_add, map_smul, map_smul, hA0, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hP
    change ψS g = (s : ℂ) * ψ' g
    calc ψS g = ψS g * ((s : ℂ) * ψ' (φS : H₀)) := by rw [hS1, mul_one]
      _ = (s : ℂ) * (ψS g * ψ' (φS : H₀)) := by ring
      _ = (s : ℂ) * ψ' g := by rw [hP]
  have halign_ψA : ∀ (ψ' : H₀ →L[ℂ] ℂ),
      (∀ U, ψ' (L₀ U) = (Canon.lamA K K' ν β₀ : ℂ) * ψ' (U : H₀)) →
      ψ' (φA : H₀) = 1 → ψA = ψ' := fun ψ' hψ'e hψ'1 => by
    have hdistA0 : dist (Canon.lamA K K' ν β₀ : ℂ) 0 < r₀ := by
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; dsimp only [r₀]; linarith only [hlamA_le1, ha800]
    have hS0' : ψ' (φS : H₀) = 0 := by
      have h := hψ'e φS; rw [hφS_eig, map_smul, smul_eq_mul] at h
      have hsub : ((Canon.lamS K K' ν β₀ : ℂ) - (Canon.lamA K K' ν β₀ : ℂ)) * ψ' (φS : H₀) = 0 := by linear_combination h
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (Complex.ofReal_injective.ne hlam_ne))
    refine ContinuousLinearMap.ext fun g => ?_
    have hP := left_eig_rieszP_eq HR₀ hr₀ hS0 hRc0 hdistA0 hψ'e g
    rw [hP0_split g, map_add, map_smul, map_smul, hS0', smul_eq_mul, mul_zero, zero_add,
      hψ'1, smul_eq_mul, mul_one] at hP
    exact hP
  -- Align `cp` rows (for `DstarOp`/`ax2Op` bounds on `Canon.psiSU/V`, `Canon.psiAU/V`)
  have hlamS_cp_eq : lamS_cp = Canon.lamS K K' ν β₀ := by
    have hne : φS_cp.1 ≠ 0 := by intro h0; have := D_S_cp.hφn; rw [h0, norm_zero] at this; exact zero_ne_one this
    have h1 : Canon.rieszS K K' ν β₀ hν1 hν2.le ha₀ φS_cp.1 = φS_cp.1 := by
      have h2 := (hPis_cp_fac φS_cp.1).symm.trans (congrArg (fun T : H₀ →L[ℂ] H₀ => T φS_cp.1) hPis_cp_0)
      rw [D_S_cp.hψ1, one_smul] at h2
      have h3 : rieszP R_cp (pocketZ0 a₀ ν) (1 / 4 * ‖pocketZ0 a₀ ν‖) = Canon.rieszS K K' ν β₀ hν1 hν2.le ha₀ := by
        unfold Canon.rieszS rieszP cInt; congr 1
        exact circleIntegral.integral_congr (by positivity) fun ζ hζ => by simp only [one_smul]; rw [hR_cp_eq ζ (hSs hζ)]
      exact (congrArg (fun T : H₀ →L[ℂ] H₀ => T φS_cp.1) h3).symm.trans h2.symm
    have h1' : ψS φS_cp.1 • (φS : H₀) = φS_cp.1 := (hrieszS_fac φS_cp.1).symm.trans h1
    have h2 : (Canon.lamS K K' ν β₀ : ℂ) * ψS φS_cp.1 = (lamS_cp : ℂ) * ψS φS_cp.1 :=
      (hψS_eig φS_cp).symm.trans
        ((congrArg ψS (by rw [← hL_cp]; exact D_S_cp.hφe : L₀ φS_cp = (lamS_cp : ℂ) • φS_cp.1)).trans
          (ψS.map_smul (lamS_cp : ℂ) φS_cp.1))
    have hψne : ψS φS_cp.1 ≠ 0 := fun h0 => hne (h1'.symm.trans (by rw [h0, zero_smul]; rfl))
    exact Complex.ofReal_injective (mul_right_cancel₀ hψne h2.symm)
  have hlamA_cp_eq : lamA_cp = Canon.lamA K K' ν β₀ := by
    have habs_cp : |lamA_cp| < r₀ := by
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] at hlamA_cp_cb
      change |lamA_cp| ≤ r₀ / 2 at hlamA_cp_cb
      linarith only [hlamA_cp_cb, hr₀]
    have h1 : φA_cp.1 = (φA : H₀) :=
      halign_A φA_cp lamA_cp (by rw [← hL_cp]; exact D_A_cp.hφe) hlamA_cp_pos habs_cp D_A_cp.hφ0
    have h2 : L₀ φA_cp = L₀ φA := by
      have : φA_cp = φA := Subtype.ext h1; rw [this]
    have h3 : (lamA_cp : ℂ) • (φA : H₀) = (Canon.lamA K K' ν β₀ : ℂ) • (φA : H₀) := by
      have he : L₀ φA_cp = (lamA_cp : ℂ) • φA_cp.1 := by rw [← hL_cp]; exact D_A_cp.hφe
      exact ((congrArg ((lamA_cp : ℂ) • ·) h1).symm).trans (he.symm.trans (h2.trans hφA_eig))
    have hφA_ne : (φA : H₀) ≠ 0 := by
      intro h0; have := hφA_0; rw [h0, Prod.fst_zero, CentralSp.ouRep_zero ha₀ le_rfl] at this; exact zero_ne_one this
    have hsub : ((lamA_cp : ℂ) - (Canon.lamA K K' ν β₀ : ℂ)) • (φA : H₀) = 0 := by
      rw [sub_smul, h3, sub_self]
    exact Complex.ofReal_injective (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hφA_ne))
  obtain ⟨s_cp, hs_cp_lo, hs_cp_hi, _, hφS_cp_eq⟩ := halign_S φS_cp lamS_cp
    (by rw [← hL_cp]; exact D_S_cp.hφe) hlamS_cp_neg (by rw [hlamS_cp_eq]; exact hlamS_le1)
    D_S_cp.hφn D_S_cp.hφr
  have hφA_cp_eq : φA_cp.1 = (φA : H₀) :=
    halign_A φA_cp lamA_cp (by rw [← hL_cp]; exact D_A_cp.hφe) hlamA_cp_pos
      (by rw [hlamA_cp_eq]; dsimp only [r₀]; linarith only [hlamA_le1, ha800]) D_A_cp.hφ0
  have hψS_cp_eq : ψS = (s_cp : ℂ) • ψS_cp :=
    halign_ψS ψS_cp s_cp (fun U => by rw [← hL_cp, ← hlamS_cp_eq]; exact D_S_cp.hψe U)
      (by rw [← hφS_cp_eq]; exact D_S_cp.hψ1)
  have hψA_cp_eq : ψA = ψA_cp :=
    halign_ψA ψA_cp (fun U => by rw [← hL_cp, ← hlamA_cp_eq]; exact D_A_cp.hψe U)
      (by rw [← hφA_cp_eq]; exact D_A_cp.hψ1)
  have hwuS_eq : wuS_cp.1 = rieszRowU ψS_cp ∧ wvS_cp.1 = rieszRowV ψS_cp := rieszRow_unique D_S_cp.hrep
  have hwuA_eq : wuA_cp.1 = rieszRowU ψA_cp ∧ wvA_cp.1 = rieszRowV ψA_cp := rieszRow_unique D_A_cp.hrep
  have hpsiSU_eq : Canon.psiSU K K' ν β₀ hν1 hν2.le ha₀ = (s_cp : ℂ) • wuS_cp.1 :=
    (congrArg (rieszRowU (a := a₀)) hψS_cp_eq).trans
      ((rieszRowU_smul (s_cp : ℂ) ψS_cp).trans (by rw [Complex.conj_ofReal, ← hwuS_eq.1]))
  have hpsiSV_eq : Canon.psiSV K K' ν β₀ hν1 hν2.le ha₀ = (s_cp : ℂ) • wvS_cp.1 :=
    (congrArg (rieszRowV (a := a₀)) hψS_cp_eq).trans
      ((rieszRowV_smul (s_cp : ℂ) ψS_cp).trans (by rw [Complex.conj_ofReal, ← hwuS_eq.2]))
  have hpsiAU_eq : Canon.psiAU K K' ν β₀ hν1 hν2.le ha₀ = wuA_cp.1 :=
    (congrArg (rieszRowU (a := a₀)) hψA_cp_eq).trans hwuA_eq.1.symm
  have hpsiAV_eq : Canon.psiAV K K' ν β₀ hν1 hν2.le ha₀ = wvA_cp.1 :=
    (congrArg (rieszRowV (a := a₀)) hψA_cp_eq).trans hwuA_eq.2.symm
  have hSU : Canon.psiSU K K' ν β₀ hν1 hν2.le ha₀ ∈ ouDomain ha₀ := by
    rw [hpsiSU_eq]; exact Submodule.smul_mem _ _ wuS_cp.2
  have hSV : Canon.psiSV K K' ν β₀ hν1 hν2.le ha₀ ∈ ouDomain ha₀ := by
    rw [hpsiSV_eq]; exact Submodule.smul_mem _ _ wvS_cp.2
  have hAU : Canon.psiAU K K' ν β₀ hν1 hν2.le ha₀ ∈ ouDomain ha₀ := by
    rw [hpsiAU_eq]; exact wuA_cp.2
  have hAV : Canon.psiAV K K' ν β₀ hν1 hν2.le ha₀ ∈ ouDomain ha₀ := by
    rw [hpsiAV_eq]; exact wvA_cp.2
  have hCproj_ge_graph : Real.sqrt 2 * C_proj_p ≤ C_proj := by
    rw [hCproj_eq]
    have h1 : Real.sqrt 2 * C_proj_p ≤ Real.sqrt 2 * C_proj_p + max (Real.sqrt 2 * Kw_st) KN_st := by
      have : 0 ≤ max (Real.sqrt 2 * Kw_st) KN_st := le_trans hKN0 (le_max_right _ _)
      linarith only [this]
    exact h1.trans ((le_max_right _ _).trans (le_max_left _ _))
  have hkproj_ge_p : k_proj_p ≤ k_proj := by
    rw [hkproj_eq]; exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hgraphS : ‖DstarOp ha₀ ⟨Canon.psiSU K K' ν β₀ hν1 hν2.le ha₀, hSU⟩‖ +
      ‖DstarOp ha₀ ⟨Canon.psiSV K K' ν β₀ hν1 hν2.le ha₀, hSV⟩‖ +
      ‖ax2Op ha₀ ⟨Canon.psiSU K K' ν β₀ hν1 hν2.le ha₀, hSU⟩‖ +
      ‖ax2Op ha₀ ⟨Canon.psiSV K K' ν β₀ hν1 hν2.le ha₀, hSV⟩‖ ≤
      C_proj * (a₀ + 1) ^ k_proj := by
    have hU : (⟨Canon.psiSU K K' ν β₀ hν1 hν2.le ha₀, hSU⟩ : ouDomain ha₀) = (s_cp : ℂ) • wuS_cp :=
      Subtype.ext hpsiSU_eq
    have hV : (⟨Canon.psiSV K K' ν β₀ hν1 hν2.le ha₀, hSV⟩ : ouDomain ha₀) = (s_cp : ℂ) • wvS_cp :=
      Subtype.ext hpsiSV_eq
    have hD1 : DstarOp ha₀ ((s_cp : ℂ) • wuS_cp) = (s_cp : ℂ) • DstarOp ha₀ wuS_cp := DstarOp_smul ha₀ (s_cp : ℂ) wuS_cp
    have hD2 : DstarOp ha₀ ((s_cp : ℂ) • wvS_cp) = (s_cp : ℂ) • DstarOp ha₀ wvS_cp := DstarOp_smul ha₀ (s_cp : ℂ) wvS_cp
    have hA1 : ax2Op ha₀ ((s_cp : ℂ) • wuS_cp) = (s_cp : ℂ) • ax2Op ha₀ wuS_cp := ax2Op_smul ha₀ (s_cp : ℂ) wuS_cp
    have hA2 : ax2Op ha₀ ((s_cp : ℂ) • wvS_cp) = (s_cp : ℂ) • ax2Op ha₀ wvS_cp := ax2Op_smul ha₀ (s_cp : ℂ) wvS_cp
    rw [hU, hV, hD1, hD2, hA1, hA2, norm_smul, norm_smul, norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |s_cp| * (‖DstarOp ha₀ wuS_cp‖ + ‖DstarOp ha₀ wvS_cp‖ + ‖ax2Op ha₀ wuS_cp‖ + ‖ax2Op ha₀ wvS_cp‖) ≤
        Real.sqrt 2 * (C_proj_p * (a₀ + 1) ^ k_proj_p) :=
      mul_le_mul hs_cp_hi hgraphS_cp (by positivity) (by positivity)
    have hpow : (a₀ + 1) ^ k_proj_p ≤ (a₀ + 1) ^ k_proj := pow_le_pow_right₀ ha1 hkproj_ge_p
    have h2 : Real.sqrt 2 * C_proj_p * (a₀ + 1) ^ k_proj_p ≤ C_proj * (a₀ + 1) ^ k_proj :=
      mul_le_mul hCproj_ge_graph hpow (by positivity) hCproj0
    linarith only [h1, h2]
  have hgraphA : ‖DstarOp ha₀ ⟨Canon.psiAU K K' ν β₀ hν1 hν2.le ha₀, hAU⟩‖ +
      ‖DstarOp ha₀ ⟨Canon.psiAV K K' ν β₀ hν1 hν2.le ha₀, hAV⟩‖ +
      ‖ax2Op ha₀ ⟨Canon.psiAU K K' ν β₀ hν1 hν2.le ha₀, hAU⟩‖ +
      ‖ax2Op ha₀ ⟨Canon.psiAV K K' ν β₀ hν1 hν2.le ha₀, hAV⟩‖ ≤
      C_proj * (a₀ + 1) ^ k_proj := by
    have hU : (⟨Canon.psiAU K K' ν β₀ hν1 hν2.le ha₀, hAU⟩ : ouDomain ha₀) = wuA_cp := Subtype.ext hpsiAU_eq
    have hV : (⟨Canon.psiAV K K' ν β₀ hν1 hν2.le ha₀, hAV⟩ : ouDomain ha₀) = wvA_cp := Subtype.ext hpsiAV_eq
    rw [hU, hV]
    have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hC1 : C_proj_p ≤ C_proj := by nlinarith only [hCproj_ge_graph, hsq2, hCprojP0]
    have hpow : (a₀ + 1) ^ k_proj_p ≤ (a₀ + 1) ^ k_proj := pow_le_pow_right₀ ha1 hkproj_ge_p
    exact hgraphA_cp.trans (mul_le_mul hC1 hpow (by positivity) hCproj0)
  -- Structured right actions `hRHS_S`, `hRHS_A` using `P.hLdot` + `hdil` + `hreac`
  obtain ⟨s_re, hs_re_lo, _, _, hφS_re_eq⟩ := halign_S φS_re lamS_re
    (by rw [← hL_re]; exact hφS_re_eig) hlamS_re_neg hlamS_re_le1 hφS_re_n hφS_re_star
  have hlamA_re_eq : lamA_re = Canon.lamA K K' ν β₀ := by
    have hdist : dist (lamA_re : ℂ) 0 < 2 * a₀ * N₀ / kumG (a₀ / 2) := by
      rwa [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    have hSa_L : sphere (0 : ℂ) (2 * a₀ * N₀ / kumG (a₀ / 2)) ⊆ nonEig L₀ := fun w hw => by
      have hmem := (P.hRdom w (Or.inr hw)).2 β₀ (Metric.mem_ball_self P.hδ)
      intro u hu
      have hinv := hmem.2.1 (dom0OfDom ha₀ u)
      rw [Ldom_self, dom0ToDom_dom0OfDom, dom0Incl_dom0OfDom, hu, sub_self, map_zero] at hinv
      have h0 := congrArg (dom0Incl ha₀) hinv
      rw [dom0Incl_dom0OfDom, map_zero] at h0; exact h0.symm
    have hN₀_pos : 0 < N₀ := lt_of_lt_of_le (by unfold pocketN0; norm_num) hN₀
    have hra0 : 0 < 2 * a₀ * N₀ / kumG (a₀ / 2) := div_pos (by positivity) (kumG_pos (half_pos ha₀))
    have hP_re : dom0Incl ha₀ (Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ β₀ φA_re.1) = φA_re.1 := by
      have h1 : dom0Incl ha₀ (Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ β₀ φA_re.1) =
          rieszP R₀ 0 (2 * a₀ * N₀ / kumG (a₀ / 2)) φA_re.1 :=
        congrArg (fun T : H₀ →L[ℂ] H₀ => T φA_re.1) (PiA_self hν1 hν2.le ha₀ hN₀_pos.le hSa_L)
      rw [h1]
      exact rieszP_eigen_in HR₀ hra0.le hSa_L (hR₀d.continuousOn.mono hSa_L) φA_re
        (by change L₀ φA_re = _; rw [← hL_re]; exact hφA_re_eig) hdist
    have hP_re' : ψA φA_re.1 • (φA : H₀) = φA_re.1 := (P.hPiA_fac0 φA_re.1).symm.trans hP_re
    have hne : φA_re.1 ≠ 0 := by
      intro h0
      have h1 : ouRep ha₀ (0 : Lp ℂ 2 (ouMeasure a₀)) 0 = 1 :=
        (congrArg (fun u => ouRep ha₀ u 0) (congrArg Prod.fst h0)).symm.trans hφA_re_0
      rw [CentralSp.ouRep_zero ha₀ le_rfl] at h1; exact zero_ne_one h1
    have hψne : ψA φA_re.1 ≠ 0 := fun h0 => hne (hP_re'.symm.trans (by rw [h0, zero_smul]; rfl))
    have h2 : (Canon.lamA K K' ν β₀ : ℂ) * ψA φA_re.1 = (lamA_re : ℂ) * ψA φA_re.1 :=
      (hψA_eig φA_re).symm.trans
        ((congrArg ψA (by rw [← hL_re]; exact hφA_re_eig : L₀ φA_re = (lamA_re : ℂ) • φA_re.1)).trans
          (ψA.map_smul (lamA_re : ℂ) φA_re.1))
    exact Complex.ofReal_injective (mul_right_cancel₀ hψne h2.symm)
  have hφA_re_eq : φA_re.1 = (φA : H₀) :=
    halign_A φA_re lamA_re (by rw [← hL_re]; exact hφA_re_eig)
      (by rw [hlamA_re_eq]; exact hlamA_pos)
      (by rw [hlamA_re_eq]; dsimp only [r₀]; linarith only [hlamA_le1, ha800]) hφA_re_0
  have hRHS_re_S : ‖Canon.reactionDerivOp K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ φS)‖ ≤ C_R * (a₀ + 1) ^ 26 := by
    have hB_ae := (P.hLdot β₀ (Metric.mem_ball_self P.hδ)).2.1 (dom0OfDom ha₀ φS)
    have hsm : (s_re : ℂ) • Canon.reactionDerivOp K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ φS) = hmemS_re.toLp _ := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_smul (s_re : ℂ) (Canon.reactionDerivOp K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ φS)), hB_ae, hmemS_re.coeFn_toLp,
        ae_ouMeasure_of_pos (b := a₀) fun x hx => hx] with x h1 h2 h3 hx
      have hfm1 : (φS : H₀).1 ∈ formDomain ha₀ := mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp φS.2).1⟩
      have hfm2 : (φS : H₀).2 ∈ formDomain ha₀ := mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp φS.2).2⟩
      have hu : ouRep ha₀ φS_re.1.1 x = (s_re : ℂ) * ouRep ha₀ (φS : H₀).1 x := by
        rw [hφS_re_eq, Prod.smul_fst]; exact ouRep_smul_of_mem ha₀ (s_re : ℂ) hfm1 (smul_mem_formDomain ha₀ _ hfm1) hx.le
      have hv : ouRep ha₀ φS_re.1.2 x = (s_re : ℂ) * ouRep ha₀ (φS : H₀).2 x := by
        rw [hφS_re_eq, Prod.smul_snd]; exact ouRep_smul_of_mem ha₀ (s_re : ℂ) hfm2 (smul_mem_formDomain ha₀ _ hfm2) hx.le
      refine (h1.trans ?_).trans h3.symm
      rw [Pi.smul_apply, smul_eq_mul, h2, dom0Incl_dom0OfDom]
      change (s_re : ℂ) * reactionDerivFactor K K' ν β₀ (ouRep ha₀ (φS : H₀).1) (ouRep ha₀ (φS : H₀).2) x =
        reactionDerivFactor K K' ν β₀ (ouRep ha₀ φS_re.1.1) (ouRep ha₀ φS_re.1.2) x
      unfold reactionDerivFactor; rw [hu, hv]; ring
    have hn : |s_re| * ‖Canon.reactionDerivOp K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ φS)‖ ≤ C_R * (a₀ + 1) ^ 26 := by
      have := congrArg norm hsm
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs] at this
      rw [this]; exact hBS_re_n
    nlinarith only [hn, hs_re_lo, norm_nonneg (Canon.reactionDerivOp K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ φS))]
  have hRHS_re_A : ‖Canon.reactionDerivOp K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ φA)‖ ≤ C_R * (a₀ + 1) ^ 26 := by
    have hB_ae := (P.hLdot β₀ (Metric.mem_ball_self P.hδ)).2.1 (dom0OfDom ha₀ φA)
    have heq : Canon.reactionDerivOp K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ φA) = hmemA_re.toLp _ := by
      apply Lp.ext
      filter_upwards [hB_ae, hmemA_re.coeFn_toLp] with x h1 h2
      refine h1.trans ((?_ : _ = _).trans h2.symm)
      rw [dom0Incl_dom0OfDom]
      exact congrArg (fun p : H₀ => reactionDerivFactor K K' ν β₀ (ouRep ha₀ p.1) (ouRep ha₀ p.2) x) hφA_re_eq.symm
    rw [heq]; exact hBA_re_n
  have hμ_vel : |β₀ * deriv (Canon.mu K K' ν) β₀| ≤ 9 := by
    have h1 : |β₀ * deriv (Canon.mu K K' ν) β₀| ≤ 9 * Canon.mu K K' ν β₀ := hvel.2.2.1
    nlinarith only [h1, hμ1]
  have hpow22 : (a₀ + 1) ^ 22 ≤ (a₀ + 1) ^ 26 := pow_le_pow_right₀ ha1 (by norm_num)
  have hpow2 : (a₀ + 1) ^ 2 ≤ (a₀ + 1) ^ 26 := pow_le_pow_right₀ ha1 (by norm_num)
  have hRHS_S :
      let gS := ((β₀ * deriv (Canon.a K K' ν) β₀ : ℝ) : ℂ) • (-dom0Dil ha₀ (dom0OfDom ha₀ φS)) +
        ((β₀ * deriv (Canon.mu K K' ν) β₀ : ℝ) : ℂ) • ((φS : H₀).1, 0)
      let hS := Canon.reactionDerivOp K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ φS)
      β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ φS) =
        gS + R10.burnSource ν (Canon.prof K K' ν β₀) hS ∧
      ‖gS‖ + ‖hS‖ ≤ C_rhs * (a₀ + 1) ^ k_rhs := by
    refine ⟨(P.hLdot β₀ (Metric.mem_ball_self P.hδ)).2.2 (dom0OfDom ha₀ φS), ?_⟩
    have h1 : ‖((β₀ * deriv (Canon.a K K' ν) β₀ : ℝ) : ℂ) • (-dom0Dil ha₀ (dom0OfDom ha₀ φS))‖ ≤
        3 * C_dil * (a₀ + 1) ^ 26 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      calc |β₀ * deriv (Canon.a K K' ν) β₀| * ‖-dom0Dil ha₀ (dom0OfDom ha₀ φS)‖
          ≤ 3 * (C_dil * (a₀ + 1) ^ 22) := mul_le_mul hdA_bd_cp hdilS_bd (norm_nonneg _) (by norm_num)
        _ ≤ 3 * (C_dil * (a₀ + 1) ^ 26) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow22 hCdil0) (by norm_num)
        _ = 3 * C_dil * (a₀ + 1) ^ 26 := by ring
    have h2 : ‖((β₀ * deriv (Canon.mu K K' ν) β₀ : ℝ) : ℂ) • (((φS : H₀).1, (0 : Lp ℂ 2 (ouMeasure a₀))) : H₀)‖ ≤
        9 * max KN_st 1 * (a₀ + 1) ^ 26 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      have hf1 : ‖(((φS : H₀).1, (0 : Lp ℂ 2 (ouMeasure a₀))) : H₀)‖ ≤ 1 := by
        rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
        exact (le_max_left _ _).trans hφS_nle1
      have hpow0 : (1 : ℝ) ≤ (a₀ + 1) ^ 26 := one_le_pow₀ ha1
      have hm1 : (1 : ℝ) ≤ max KN_st 1 := le_max_right _ _
      calc |β₀ * deriv (Canon.mu K K' ν) β₀| * ‖(((φS : H₀).1, (0 : Lp ℂ 2 (ouMeasure a₀))) : H₀)‖
          ≤ 9 * 1 := mul_le_mul hμ_vel hf1 (norm_nonneg _) (by norm_num)
        _ ≤ 9 * max KN_st 1 * (a₀ + 1) ^ 26 := by nlinarith only [hm1, hpow0]
    have htri := norm_add_le
      (((β₀ * deriv (Canon.a K K' ν) β₀ : ℝ) : ℂ) • (-dom0Dil ha₀ (dom0OfDom ha₀ φS)))
      (((β₀ * deriv (Canon.mu K K' ν) β₀ : ℝ) : ℂ) • (((φS : H₀).1, (0 : Lp ℂ 2 (ouMeasure a₀))) : H₀))
    rw [hCrhs_eq, hkrhs_eq]; linarith only [htri, h1, h2, hRHS_re_S]
  have hRHS_A :
      let gA := ((β₀ * deriv (Canon.a K K' ν) β₀ : ℝ) : ℂ) • (-dom0Dil ha₀ (dom0OfDom ha₀ φA)) +
        ((β₀ * deriv (Canon.mu K K' ν) β₀ : ℝ) : ℂ) • ((φA : H₀).1, 0)
      let hA := Canon.reactionDerivOp K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ φA)
      β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ φA) =
        gA + R10.burnSource ν (Canon.prof K K' ν β₀) hA ∧
      ‖gA‖ + ‖hA‖ ≤ C_rhs * (a₀ + 1) ^ k_rhs := by
    refine ⟨(P.hLdot β₀ (Metric.mem_ball_self P.hδ)).2.2 (dom0OfDom ha₀ φA), ?_⟩
    have h1 : ‖((β₀ * deriv (Canon.a K K' ν) β₀ : ℝ) : ℂ) • (-dom0Dil ha₀ (dom0OfDom ha₀ φA))‖ ≤
        3 * C_dil * (a₀ + 1) ^ 26 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      calc |β₀ * deriv (Canon.a K K' ν) β₀| * ‖-dom0Dil ha₀ (dom0OfDom ha₀ φA)‖
          ≤ 3 * (C_dil * (a₀ + 1) ^ 22) := mul_le_mul hdA_bd_cp hdilA_bd (norm_nonneg _) (by norm_num)
        _ ≤ 3 * (C_dil * (a₀ + 1) ^ 26) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow22 hCdil0) (by norm_num)
        _ = 3 * C_dil * (a₀ + 1) ^ 26 := by ring
    have h2 : ‖((β₀ * deriv (Canon.mu K K' ν) β₀ : ℝ) : ℂ) • (((φA : H₀).1, (0 : Lp ℂ 2 (ouMeasure a₀))) : H₀)‖ ≤
        9 * max KN_st 1 * (a₀ + 1) ^ 26 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      have hf1 : ‖(((φA : H₀).1, (0 : Lp ℂ 2 (ouMeasure a₀))) : H₀)‖ ≤ KN_st * (a₀ + 1) ^ 2 := by
        rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
        exact (le_max_left ‖(φA : H₀).1‖ ‖(φA : H₀).2‖).trans hφA_n_st
      have hm1 : KN_st ≤ max KN_st 1 := le_max_left _ _
      calc |β₀ * deriv (Canon.mu K K' ν) β₀| * ‖(((φA : H₀).1, (0 : Lp ℂ 2 (ouMeasure a₀))) : H₀)‖
          ≤ 9 * (KN_st * (a₀ + 1) ^ 2) := mul_le_mul hμ_vel hf1 (norm_nonneg _) (by norm_num)
        _ ≤ 9 * (max KN_st 1 * (a₀ + 1) ^ 26) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hm1 hpow2 (by positivity) (by positivity)) (by norm_num)
        _ = 9 * max KN_st 1 * (a₀ + 1) ^ 26 := by ring
    have htri := norm_add_le
      (((β₀ * deriv (Canon.a K K' ν) β₀ : ℝ) : ℂ) • (-dom0Dil ha₀ (dom0OfDom ha₀ φA)))
      (((β₀ * deriv (Canon.mu K K' ν) β₀ : ℝ) : ℂ) • (((φA : H₀).1, (0 : Lp ℂ 2 (ouMeasure a₀))) : H₀))
    rw [hCrhs_eq, hkrhs_eq]; linarith only [htri, h1, h2, hRHS_re_A]
  -- Align `hlo` for left actions and off-diagonal numerators
  obtain ⟨s_lo, hs_lo_lo, hs_lo_hi, _, hφS_lo_eq⟩ := halign_S φS_lo lamS_lo
    (by rw [← hL_lo]; exact hφS_lo_eig) hlamS_lo_neg hlamS_lo_le1 hφS_lo_n hφS_lo_star
  have hφA_lo_eq : φA_lo.1 = (φA : H₀) :=
    halign_A φA_lo lamA_lo (by rw [← hL_lo]; exact hφA_lo_eig) hlamA_lo_pos
      (by dsimp only [r₀]; linarith only [hlamA_lo_le1, ha800]) hφA_lo_0
  have hlamS_lo_eq : lamS_lo = Canon.lamS K K' ν β₀ := by
    have h1 : (Canon.lamS K K' ν β₀ : ℂ) * ψS φS_lo.1 = (lamS_lo : ℂ) * ψS φS_lo.1 :=
      (hψS_eig φS_lo).symm.trans
        ((congrArg ψS (by rw [← hL_lo]; exact hφS_lo_eig : L₀ φS_lo = (lamS_lo : ℂ) • φS_lo.1)).trans
          (ψS.map_smul (lamS_lo : ℂ) φS_lo.1))
    rw [hφS_lo_eq, ψS.map_smul (s_lo : ℂ), smul_eq_mul, hψS_1, mul_one] at h1
    exact Complex.ofReal_injective (mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (by intro h0; rw [h0, abs_zero] at hs_lo_lo; linarith only [hs_lo_lo])) h1.symm)
  have hlamA_lo_eq : lamA_lo = Canon.lamA K K' ν β₀ := by
    have h1 : (Canon.lamA K K' ν β₀ : ℂ) * ψA φA_lo.1 = (lamA_lo : ℂ) * ψA φA_lo.1 :=
      (hψA_eig φA_lo).symm.trans
        ((congrArg ψA (by rw [← hL_lo]; exact hφA_lo_eig : L₀ φA_lo = (lamA_lo : ℂ) • φA_lo.1)).trans
          (ψA.map_smul (lamA_lo : ℂ) φA_lo.1))
    rw [hφA_lo_eq, hψA_1, mul_one, mul_one] at h1
    exact Complex.ofReal_injective h1.symm
  have hψS_lo_eq : ψS = (s_lo : ℂ) • ψS_lo :=
    halign_ψS ψS_lo s_lo (fun U => by rw [← hL_lo, ← hlamS_lo_eq]; exact hψS_lo_eig U)
      (by rw [← hφS_lo_eq]; exact hψS_lo_1)
  have hψA_lo_eq : ψA = ψA_lo :=
    halign_ψA ψA_lo (fun U => by rw [← hL_lo, ← hlamA_lo_eq]; exact hψA_lo_eig U)
      (by rw [← hφA_lo_eq]; exact hψA_lo_1)
  have hgap : a₀ ^ 4 / (4 * (1 - ν) * Pstar a₀) ≤ |Canon.lamS K K' ν β₀ - Canon.lamA K K' ν β₀| := by
    rwa [hlamS_lo_eq, hlamA_lo_eq] at hgap_lo
  have hμP_bd : Canon.mu K K' ν β₀ * Pstar a₀ ≤ 14400 * 10 ^ 5 * 480 * (a₀ + 1) ^ 9 := by
    rwa [hPμ_lo] at hμP_lo
  have hleftS : ∀ w : dom0Submodule ha₀,
      ‖ψS (β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ w)‖ ≤
        Real.sqrt 2 * C_left * (a₀ + 1) ^ k_left * ‖dom0Incl ha₀ w‖ := fun w => by
    rw [hψS_lo_eq]
    change ‖(s_lo : ℂ) * ψS_lo (β₀ • physOpDomDeriv K K' ν ha₀ β₀ w)‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |s_lo| * ‖ψS_lo (β₀ • physOpDomDeriv K K' ν ha₀ β₀ w)‖
        ≤ Real.sqrt 2 * (C_left * (a₀ + 1) ^ k_left * ‖dom0Incl ha₀ w‖) :=
          mul_le_mul hs_lo_hi (hleftS_lo w) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hleftA : ∀ w : dom0Submodule ha₀,
      ‖ψA (β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ w)‖ ≤
        C_left * (a₀ + 1) ^ k_left * ‖dom0Incl ha₀ w‖ := fun w => by
    rw [hψA_lo_eq]; exact hleftA_lo w
  have hnum_as_raw : ‖ψA (β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ φS))‖ ≤
      C_num * (a₀ + 1) ^ k_num * Canon.mu K K' ν β₀ := by
    have hdom_eq : dom0OfDom ha₀ φS_lo = (s_lo : ℂ) • dom0OfDom ha₀ φS :=
      dom0Incl_injective ha₀ ((dom0Incl_dom0OfDom ha₀ φS_lo).trans (by rw [map_smul, dom0Incl_dom0OfDom, hφS_lo_eq]))
    have h1 : ‖ψA (β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ φS_lo))‖ ≤
        C_num * (a₀ + 1) ^ k_num * Canon.mu K K' ν β₀ := by
      rw [hψA_lo_eq]
      change ‖ψA_lo (β₀ • physOpDomDeriv K K' ν ha₀ β₀ (dom0OfDom ha₀ φS_lo))‖ ≤
        C_num * ((mZero K K' β₀ ν).2.2.2.1 + 1) ^ k_num * mMu K ν (mZero K K' β₀ ν).2.2.2.1 (mZero K K' β₀ ν).2.2.1
      rw [← hPμ_lo]; exact hoff_as_lo
    rw [hdom_eq, (Canon.LdomDeriv K K' ν β₀ ha₀ β₀).map_smul (s_lo : ℂ), smul_comm β₀ (s_lo : ℂ),
      ψA.map_smul (s_lo : ℂ), norm_smul, Complex.norm_real, Real.norm_eq_abs] at h1
    nlinarith only [h1, hs_lo_lo, norm_nonneg (ψA (β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ φS)))]
  have hnum_sa_raw : ‖ψS (β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ φA))‖ ≤
      Real.sqrt 2 * C_wn * (a₀ + 1) ^ k_wn / Pstar a₀ := by
    have hdom_eq : dom0OfDom ha₀ φA_lo = dom0OfDom ha₀ φA :=
      dom0Incl_injective ha₀ ((dom0Incl_dom0OfDom ha₀ φA_lo).trans (by rw [dom0Incl_dom0OfDom, hφA_lo_eq]))
    rw [hψS_lo_eq, ← hdom_eq]
    change ‖(s_lo : ℂ) * ψS_lo (β₀ • physOpDomDeriv K K' ν ha₀ β₀ (dom0OfDom ha₀ φA_lo))‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |s_lo| * ‖ψS_lo (β₀ • physOpDomDeriv K K' ν ha₀ β₀ (dom0OfDom ha₀ φA_lo))‖
        ≤ Real.sqrt 2 * (C_wn * (a₀ + 1) ^ k_wn / Pstar a₀) :=
          mul_le_mul hs_lo_hi hoff_sa_lo (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hPst_pos : 0 < Pstar a₀ := by
    have h1 := (Pstar_bounds (by linarith only [ha800] : (1 : ℝ) ≤ a₀)).1
    have h2 : 0 < Real.sqrt a₀ * Real.exp (a₀ / 2) := by positivity
    nlinarith only [h1, h2]
  have h1mν : 0 < 1 - ν := by linarith only [hν2]
  have hgap_pos : 0 < |Canon.lamS K K' ν β₀ - Canon.lamA K K' ν β₀| :=
    lt_of_lt_of_le (by positivity) hgap
  have ha4_ge1 : (1 : ℝ) ≤ a₀ ^ 4 := one_le_pow₀ (by linarith only [ha800])
  have hoff_as : ‖ψA (β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ φS))‖ /
      |Canon.lamS K K' ν β₀ - Canon.lamA K K' ν β₀| ≤ C_o1 * (a₀ + 1) ^ k_o1 := by
    rw [div_le_iff₀ hgap_pos]
    have h1 : ‖ψA (β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ φS))‖ ≤
        C_o1 * (a₀ + 1) ^ k_o1 * (a₀ ^ 4 / (4 * (1 - ν) * Pstar a₀)) := by
      have hmul : C_num * (a₀ + 1) ^ k_num * Canon.mu K K' ν β₀ * (4 * (1 - ν) * Pstar a₀) ≤
          C_o1 * (a₀ + 1) ^ k_o1 * a₀ ^ 4 := by
        rw [hCo1_eq, hko1_eq, pow_add]
        have h1ν1 : 1 - ν ≤ 1 := by linarith only [hν0]
        have h2 : (4 * (1 - ν)) * (Canon.mu K K' ν β₀ * Pstar a₀) ≤
            4 * (14400 * 10 ^ 5 * 480 * (a₀ + 1) ^ 9) :=
          mul_le_mul (by linarith only [h1ν1]) hμP_bd (by positivity) (by norm_num)
        have h3 : C_num * (a₀ + 1) ^ k_num * ((4 * (1 - ν)) * (Canon.mu K K' ν β₀ * Pstar a₀)) ≤
            C_num * (a₀ + 1) ^ k_num * (4 * (14400 * 10 ^ 5 * 480 * (a₀ + 1) ^ 9)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        have h4 : 4 * C_num * (14400 * 10 ^ 5 * 480) * ((a₀ + 1) ^ k_num * (a₀ + 1) ^ 9) ≤
            4 * C_num * (14400 * 10 ^ 5 * 480) * ((a₀ + 1) ^ k_num * (a₀ + 1) ^ 9) * a₀ ^ 4 :=
          le_mul_of_one_le_right (by positivity) ha4_ge1
        linarith only [h3, h4]
      rw [← mul_div_assoc]; exact hnum_as_raw.trans ((le_div_iff₀ (by positivity)).mpr hmul)
    exact h1.trans (mul_le_mul_of_nonneg_left hgap (by positivity))
  have hoff_sa : ‖ψS (β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ φA))‖ /
      |Canon.lamS K K' ν β₀ - Canon.lamA K K' ν β₀| ≤ C_o2 * (a₀ + 1) ^ k_o2 := by
    rw [div_le_iff₀ hgap_pos]
    have h1 : ‖ψS (β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ φA))‖ ≤
        C_o2 * (a₀ + 1) ^ k_o2 * (a₀ ^ 4 / (4 * (1 - ν) * Pstar a₀)) := by
      rw [hCo2_eq, hko2_eq]
      have h1ν1 : 1 - ν ≤ 1 := by linarith only [hν0]
      have hmul : Real.sqrt 2 * C_wn * (a₀ + 1) ^ k_wn / Pstar a₀ * (4 * (1 - ν) * Pstar a₀) ≤
          4 * Real.sqrt 2 * C_wn * (a₀ + 1) ^ k_wn * a₀ ^ 4 := by
        have hcancel : Real.sqrt 2 * C_wn * (a₀ + 1) ^ k_wn / Pstar a₀ * (4 * (1 - ν) * Pstar a₀) =
            4 * Real.sqrt 2 * C_wn * (a₀ + 1) ^ k_wn * (1 - ν) := by field_simp [hPst_pos.ne']
        rw [hcancel]
        exact mul_le_mul_of_nonneg_left (h1ν1.trans ha4_ge1) (by positivity)
      rw [← mul_div_assoc]; exact hnum_sa_raw.trans ((le_div_iff₀ (by positivity)).mpr hmul)
    exact h1.trans (mul_le_mul_of_nonneg_left hgap (by positivity))
  -- Reduced resolvent action bounds `hrightS`, `hrightA`
  have hlamS_cb : (Canon.lamS K K' ν β₀ : ℂ) ∈ closedBall (0 : ℂ) (r₀ / 2) := by
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    dsimp only [r₀]; linarith only [hlamS_le1, ha800]
  have hlamA_cb : (Canon.lamA K K' ν β₀ : ℂ) ∈ closedBall (0 : ℂ) (r₀ / 2) := by
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    dsimp only [r₀]; linarith only [hlamA_le1, ha800]
  have ha_mhalf : a₀ ^ (-(1 / 2 : ℝ)) ≤ (a₀ + 1) ^ k_red := by
    have h1 : a₀ ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [ha800]) (by norm_num)
    exact h1.trans (one_le_pow₀ ha1)
  have hright_of : ∀ (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) (r₀ / 2)) (g : H₀) (h : Lp ℂ 2 (ouMeasure a₀)),
      ‖g‖ + ‖h‖ ≤ C_rhs * (a₀ + 1) ^ k_rhs →
      ‖cauchyRes R₀ 0 r₀ z (g + R10.burnSource ν (Canon.prof K K' ν β₀) h)‖ ≤ C_r * (a₀ + 1) ^ k_r := by
    intro z hz g h hgh
    obtain ⟨hRc1, hRc2⟩ := hS_red z hz
    rw [map_add]
    have ht1 : ‖cauchyRes R₀ 0 r₀ z g‖ ≤ C_red * (a₀ + 1) ^ k_red * ‖g‖ :=
      ((cauchyRes R₀ 0 r₀ z).le_opNorm g).trans (mul_le_mul_of_nonneg_right hRc1 (norm_nonneg g))
    have ht2 : ‖cauchyRes R₀ 0 r₀ z (R10.burnSource ν (Canon.prof K K' ν β₀) h)‖ ≤
        C_red * (a₀ + 1) ^ k_red * ‖h‖ :=
      (hRc2 h).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha_mhalf hCred0) (norm_nonneg h))
    calc ‖cauchyRes R₀ 0 r₀ z g + cauchyRes R₀ 0 r₀ z (R10.burnSource ν (Canon.prof K K' ν β₀) h)‖
        ≤ ‖cauchyRes R₀ 0 r₀ z g‖ + ‖cauchyRes R₀ 0 r₀ z (R10.burnSource ν (Canon.prof K K' ν β₀) h)‖ :=
          norm_add_le _ _
      _ ≤ C_red * (a₀ + 1) ^ k_red * (‖g‖ + ‖h‖) := by linarith only [ht1, ht2]
      _ ≤ (C_red + 1) * (a₀ + 1) ^ k_red * (C_rhs * (a₀ + 1) ^ k_rhs) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [hCred0]) (by positivity)) hgh (by positivity) (by positivity)
      _ = C_r * (a₀ + 1) ^ k_r := by rw [hCr_eq, hkr_eq, pow_add]; ring
  have hrightS : ‖cauchyRes R₀ 0 r₀ (Canon.lamS K K' ν β₀ : ℂ)
      (β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ φS))‖ ≤ C_r * (a₀ + 1) ^ k_r := by
    rw [hRHS_S.1]; exact hright_of _ hlamS_cb _ _ hRHS_S.2
  have hrightA : ‖cauchyRes R₀ 0 r₀ (Canon.lamA K K' ν β₀ : ℂ)
      (β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ φA))‖ ≤ C_r * (a₀ + 1) ^ k_r := by
    rw [hRHS_A.1]; exact hright_of _ hlamA_cb _ _ hRHS_A.2
  -- Projection derivative bounds via `Wave2.central_proj_deriv_block_at`
  have hlamS_in : |Canon.lamS K K' ν β₀| < r₀ := by dsimp only [r₀]; linarith only [hlamS_le1, ha800]
  have hlamA_in : |Canon.lamA K K' ν β₀| < r₀ := by dsimp only [r₀]; linarith only [hlamA_le1, ha800]
  have hdistS0 : dist (Canon.lamS K K' ν β₀ : ℂ) 0 < r₀ := by
    rwa [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
  have hdistA0 : dist (Canon.lamA K K' ν β₀ : ℂ) 0 < r₀ := by
    rwa [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
  have hPiS_bd_raw := central_proj_deriv_block_at ha₀ P.hδ hr₀ L₀
    (P.hLdot β₀ (Metric.mem_ball_self P.hδ)).1
    (fun w => Ldom_self hν1 hν2.le ha₀ w)
    P.hPiS_cd P.hlamS_cd rfl
    (fun t ht => (P.hball_spec t ht).2.2.2.1)
    (fun t ht => (P.hball_spec t ht).2.2.2.2.1)
    (fun t ht => (P.hball_spec t ht).2.2.2.2.2.1)
    HR₀ hS0 hRc0 hlamS_in hlam_ne P.hPiS_fac0 hP0_split
    hφS_eig hφA_eig hψS_eig hψA_eig hψS_1 hψS_A hψA_S hψA_1
    (cauchyRes_apply_eigen HR₀ hr₀ hS0 hRc0 hdistS0 hdistS0 φS hφS_eig)
    hleftS hrightS (hS_red _ hlamS_cb).1 hoff_as hoff_sa
    hψS_n_st hψA_n_st hφS_nle1 hφA_n_st
  have hoff_sa' : ‖ψS (β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ φA))‖ /
      |Canon.lamA K K' ν β₀ - Canon.lamS K K' ν β₀| ≤ C_o2 * (a₀ + 1) ^ k_o2 := by
    rw [abs_sub_comm]; exact hoff_sa
  have hoff_as' : ‖ψA (β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ φS))‖ /
      |Canon.lamA K K' ν β₀ - Canon.lamS K K' ν β₀| ≤ C_o1 * (a₀ + 1) ^ k_o1 := by
    rw [abs_sub_comm]; exact hoff_as
  have hPiA_bd_raw := central_proj_deriv_block_at ha₀ P.hδ hr₀ L₀
    (P.hLdot β₀ (Metric.mem_ball_self P.hδ)).1
    (fun w => Ldom_self hν1 hν2.le ha₀ w)
    P.hPiA_cd P.hlamA_cd rfl
    (fun t ht => (P.hball_spec t ht).2.2.2.2.2.2.2.2.1)
    (fun t ht => (P.hball_spec t ht).2.2.2.2.2.2.2.2.2.1)
    (fun t ht => (P.hball_spec t ht).2.2.2.2.2.2.2.2.2.2.1)
    HR₀ hS0 hRc0 hlamA_in hlam_ne.symm P.hPiA_fac0
    (fun g => (hP0_split g).trans (add_comm _ _))
    hφA_eig hφS_eig hψA_eig hψS_eig hψA_1 hψA_S hψS_A hψS_1
    (cauchyRes_apply_eigen HR₀ hr₀ hS0 hRc0 hdistA0 hdistA0 φA hφA_eig)
    hleftA hrightA (hS_red _ hlamA_cb).1 hoff_sa' hoff_as'
    hψA_n_st hψS_n_st hφA_n_st hφS_nle1
  have hPiS_bd : ‖β₀ • deriv (fun t => (dom0Incl ha₀).comp (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t)) β₀‖ ≤
      C_pS * (a₀ + 1) ^ k_pS := by
    have hpow_le : ∀ n : ℕ, n ≤ k_pS → (a₀ + 1) ^ n ≤ (a₀ + 1) ^ k_pS := fun n hn => pow_le_pow_right₀ ha1 hn
    have h1 : Real.sqrt 2 * Kw_st * (a₀ + 1) ^ 18 * (C_r * (a₀ + 1) ^ k_r) ≤
        Real.sqrt 2 * Kw_st * C_r * (a₀ + 1) ^ k_pS := by
      calc _ = Real.sqrt 2 * Kw_st * C_r * (a₀ + 1) ^ (18 + k_r) := by rw [pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hpow_le _ (by rw [hkpS_eq]; exact (le_max_left _ _).trans (le_max_left _ _))) (by positivity)
    have h2 : Real.sqrt 2 * Kw_st * (a₀ + 1) ^ 18 * (C_o1 * (a₀ + 1) ^ k_o1) * (KN_st * (a₀ + 1) ^ 2) ≤
        Real.sqrt 2 * Kw_st * C_o1 * KN_st * (a₀ + 1) ^ k_pS := by
      calc _ = Real.sqrt 2 * Kw_st * C_o1 * KN_st * (a₀ + 1) ^ (18 + k_o1 + 2) := by rw [pow_add, pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hpow_le _ (by rw [hkpS_eq]; exact (le_max_right _ _).trans (le_max_left _ _))) (by positivity)
    have h3 : Real.sqrt 2 * C_left * (a₀ + 1) ^ k_left * (C_red * (a₀ + 1) ^ k_red) * 1 ≤
        Real.sqrt 2 * C_left * C_red * (a₀ + 1) ^ k_pS := by
      calc _ = Real.sqrt 2 * C_left * C_red * (a₀ + 1) ^ (k_left + k_red) := by rw [pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hpow_le _ (by rw [hkpS_eq]; exact (le_max_left _ _).trans (le_max_right _ _))) (by positivity)
    have h4 : KN_st * (a₀ + 1) ^ 19 * (C_o2 * (a₀ + 1) ^ k_o2) * 1 ≤
        KN_st * C_o2 * (a₀ + 1) ^ k_pS := by
      calc _ = KN_st * C_o2 * (a₀ + 1) ^ (19 + k_o2) := by rw [pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hpow_le _ (by rw [hkpS_eq]; exact (le_max_right _ _).trans (le_max_right _ _))) (by positivity)
    rw [hCpS_eq]; linarith only [hPiS_bd_raw, h1, h2, h3, h4]
  have hPiA_bd : ‖β₀ • deriv (fun t => (dom0Incl ha₀).comp (Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ t)) β₀‖ ≤
      C_pA * (a₀ + 1) ^ k_pA := by
    have hpow_le : ∀ n : ℕ, n ≤ k_pA → (a₀ + 1) ^ n ≤ (a₀ + 1) ^ k_pA := fun n hn => pow_le_pow_right₀ ha1 hn
    have h1 : KN_st * (a₀ + 1) ^ 19 * (C_r * (a₀ + 1) ^ k_r) ≤
        KN_st * C_r * (a₀ + 1) ^ k_pA := by
      calc _ = KN_st * C_r * (a₀ + 1) ^ (19 + k_r) := by rw [pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hpow_le _ (by rw [hkpA_eq]; exact (le_max_left _ _).trans (le_max_left _ _))) (by positivity)
    have h2 : KN_st * (a₀ + 1) ^ 19 * (C_o2 * (a₀ + 1) ^ k_o2) * 1 ≤
        KN_st * C_o2 * (a₀ + 1) ^ k_pA := by
      calc _ = KN_st * C_o2 * (a₀ + 1) ^ (19 + k_o2) := by rw [pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hpow_le _ (by rw [hkpA_eq]; exact (le_max_right _ _).trans (le_max_left _ _))) (by positivity)
    have h3 : C_left * (a₀ + 1) ^ k_left * (C_red * (a₀ + 1) ^ k_red) * (KN_st * (a₀ + 1) ^ 2) ≤
        C_left * C_red * KN_st * (a₀ + 1) ^ k_pA := by
      calc _ = C_left * C_red * KN_st * (a₀ + 1) ^ (k_left + k_red + 2) := by rw [pow_add, pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hpow_le _ (by rw [hkpA_eq]; exact (le_max_left _ _).trans (le_max_right _ _))) (by positivity)
    have h4 : Real.sqrt 2 * Kw_st * (a₀ + 1) ^ 18 * (C_o1 * (a₀ + 1) ^ k_o1) * (KN_st * (a₀ + 1) ^ 2) ≤
        Real.sqrt 2 * Kw_st * C_o1 * KN_st * (a₀ + 1) ^ k_pA := by
      calc _ = Real.sqrt 2 * Kw_st * C_o1 * KN_st * (a₀ + 1) ^ (18 + k_o1 + 2) := by rw [pow_add, pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hpow_le _ (by rw [hkpA_eq]; exact (le_max_right _ _).trans (le_max_right _ _))) (by positivity)
    rw [hCpA_eq]; linarith only [hPiA_bd_raw, h1, h2, h3, h4]
  have hProj_bd :
      ‖β₀ • deriv (fun t => (dom0Incl ha₀).comp (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t)) β₀‖ +
      ‖β₀ • deriv (fun t => (dom0Incl ha₀).comp (Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ t)) β₀‖ ≤
        C_proj * (a₀ + 1) ^ k_proj := by
    have hkS : k_pS ≤ k_proj := by rw [hkproj_eq]; exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
    have hkA : k_pA ≤ k_proj := by rw [hkproj_eq]; exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
    have hCS : C_pS + C_pA ≤ C_proj := by rw [hCproj_eq]; exact (le_max_left _ _).trans (le_max_left _ _)
    calc _ ≤ C_pS * (a₀ + 1) ^ k_pS + C_pA * (a₀ + 1) ^ k_pA := add_le_add hPiS_bd hPiA_bd
      _ ≤ C_pS * (a₀ + 1) ^ k_proj + C_pA * (a₀ + 1) ^ k_proj :=
          add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 hkS) hCpS0)
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 hkA) hCpA0)
      _ = (C_pS + C_pA) * (a₀ + 1) ^ k_proj := by ring
      _ ≤ C_proj * (a₀ + 1) ^ k_proj := mul_le_mul_of_nonneg_right hCS (by positivity)
  have hpsiS_n : ‖ψS‖ ≤ C_proj * (a₀ + 1) ^ k_proj := by
    have hC : Real.sqrt 2 * Kw_st ≤ C_proj := by
      rw [hCproj_eq]
      have h1 : Real.sqrt 2 * Kw_st ≤ max (Real.sqrt 2 * Kw_st) KN_st := le_max_left _ _
      have h2 : 0 ≤ Real.sqrt 2 * C_proj_p := by positivity
      exact (by linarith only [h1, h2] : Real.sqrt 2 * Kw_st ≤ Real.sqrt 2 * C_proj_p + max (Real.sqrt 2 * Kw_st) KN_st).trans
        ((le_max_right _ _).trans (le_max_left _ _))
    have hk : 18 ≤ k_proj := by
      rw [hkproj_eq]; exact (by norm_num : 18 ≤ 19).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
    exact hψS_n_st.trans (mul_le_mul hC (pow_le_pow_right₀ ha1 hk) (by positivity) hCproj0)
  have hpsiA_n : ‖ψA‖ ≤ C_proj * (a₀ + 1) ^ k_proj := by
    have hC : KN_st ≤ C_proj := by
      rw [hCproj_eq]
      have h1 : KN_st ≤ max (Real.sqrt 2 * Kw_st) KN_st := le_max_right _ _
      have h2 : 0 ≤ Real.sqrt 2 * C_proj_p := by positivity
      exact (by linarith only [h1, h2] : KN_st ≤ Real.sqrt 2 * C_proj_p + max (Real.sqrt 2 * Kw_st) KN_st).trans
        ((le_max_right _ _).trans (le_max_left _ _))
    have hk : 19 ≤ k_proj := by
      rw [hkproj_eq]; exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
    exact hψA_n_st.trans (mul_le_mul hC (pow_le_pow_right₀ ha1 hk) (by positivity) hCproj0)
  have hnum_as : ‖ψA (β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ φS))‖ ≤
      C_proj * (a₀ + 1) ^ k_proj * Canon.mu K K' ν β₀ := by
    have hC : C_num ≤ C_proj := by rw [hCproj_eq]; exact le_max_right _ _
    have hk : k_num ≤ k_proj := by rw [hkproj_eq]; exact le_max_right _ _
    exact hnum_as_raw.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hC (pow_le_pow_right₀ ha1 hk) (by positivity) hCproj0) hμ0.le)
  have hamp_action := amp_proj_deriv_action_at ha₀ P.hδ hr₀
    (P.hLdot β₀ (Metric.mem_ball_self P.hδ)).1
    (fun w => Ldom_self hν1 hν2.le ha₀ w)
    P.hPiA_cd P.hlamA_cd rfl
    (fun t ht => (P.hball_spec t ht).2.2.2.2.2.2.2.2.1)
    (fun t ht => (P.hball_spec t ht).2.2.2.2.2.2.2.2.2.1)
    HR₀ hS0 hRc0 hlamA_in hlam_ne P.hPiA_fac0 hP0_split
    hφA_eig hψS_eig hψS_A hψA_1
  exact ⟨ha₀, δ, ⟨P, hSU, hSV, hAU, hAV, hS_red, hrieszC_split, hRHS_S, hRHS_A,
    hProj_bd, hpsiS_n, hpsiA_n, hgraphS, hgraphA, hamp_action, hdA_cp, hdA_bd_cp, hnum_as, hμP_bd⟩⟩

/-- **Item 5a — Lemma `centralgraphv4:projections` (Canonical Rule-5 statement)**:
all reduced resolvent bounds, structured right actions with `Canon.reactionDerivOp`,
projection derivative bounds `‖Π̇_s‖ + ‖Π̇_amp‖ ≤ C_proj (a₀ + 1)^k_proj` for `Canon.PiS`,
`Canon.PiA`, `DstarOp`/`ax2Op` graph bounds on `Canon.psiSU/V`, `Canon.psiAU/V`, and exact
amplitude action, with existential binders restricted strictly to constants, proofs, and `δ`. -/
theorem centralgraphv4_projections_canon (hF : ColdFamily K K') {ν N₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) :
    ∃ (C_red C_rhs C_proj : ℝ) (k_red k_rhs k_proj : ℕ),
      0 ≤ C_red ∧ 0 ≤ C_rhs ∧ 0 ≤ C_proj ∧
      ∃ β_min : ℝ, ∀ β₀ ≥ β_min,
        ∃ (ha₀ : 0 < Canon.a K K' ν β₀) (δ : ℝ),
          let a₀ := Canon.a K K' ν β₀
          let H₀ := H2 a₀
          let R_c := cauchyRes (Canon.res K K' ν β₀ hν1 hν2.le ha₀) 0 ((1 / 32 : ℝ) * a₀)
          let Pi_s : ℝ → H₀ →L[ℂ] H₀ := fun t => (dom0Incl ha₀).comp (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t)
          let Pi_a : ℝ → H₀ →L[ℂ] H₀ := fun t => (dom0Incl ha₀).comp (Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ t)
          let φS := Canon.phiS K K' ν β₀ hν1 hν2.le ha₀
          let φA := Canon.phiA K K' ν β₀ hν1 hν2.le ha₀
          let ψS := Canon.psiS K K' ν β₀ hν1 hν2.le ha₀
          let ψA := Canon.psiA K K' ν β₀ hν1 hν2.le ha₀
          0 < δ ∧
          -- (1) `C¹` projections & base decompositions
          ContDiffOn ℝ 1 (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀) (ball β₀ δ) ∧
          ContDiffOn ℝ 1 (Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀) (ball β₀ δ) ∧
          (∀ t ∈ ball β₀ δ, Pi_s t * Pi_s t = Pi_s t ∧ Pi_a t * Pi_a t = Pi_a t) ∧
          Pi_s β₀ = Canon.rieszS K K' ν β₀ hν1 hν2.le ha₀ ∧
          Pi_a β₀ = Canon.rieszA K K' ν β₀ hν1 hν2.le ha₀ ∧
          Canon.rieszC K K' ν β₀ hν1 hν2.le ha₀ = Pi_s β₀ + Pi_a β₀ ∧
          -- (2) Reduced resolvent bounds `centralgraphv4:reduced` on `|z| ≤ r₀ / 2`
          (∀ z ∈ closedBall (0 : ℂ) ((1 / 32 : ℝ) * a₀ / 2),
            ‖R_c z‖ ≤ C_red * (a₀ + 1) ^ k_red ∧
            ∀ h : Lp ℂ 2 (ouMeasure a₀),
              ‖R_c z (R10.burnSource ν (Canon.prof K K' ν β₀) h)‖ ≤
                C_red * a₀ ^ (-(1 / 2 : ℝ)) * ‖h‖) ∧
          -- (3) Structured right actions with named `Canon.reactionDerivOp`
          (let gS := ((β₀ * deriv (Canon.a K K' ν) β₀ : ℝ) : ℂ) • (-dom0Dil ha₀ (dom0OfDom ha₀ φS)) +
            ((β₀ * deriv (Canon.mu K K' ν) β₀ : ℝ) : ℂ) • ((φS : H₀).1, 0)
           let hS := Canon.reactionDerivOp K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ φS)
           β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ φS) =
             gS + R10.burnSource ν (Canon.prof K K' ν β₀) hS ∧
           ‖gS‖ + ‖hS‖ ≤ C_rhs * (a₀ + 1) ^ k_rhs) ∧
          (let gA := ((β₀ * deriv (Canon.a K K' ν) β₀ : ℝ) : ℂ) • (-dom0Dil ha₀ (dom0OfDom ha₀ φA)) +
            ((β₀ * deriv (Canon.mu K K' ν) β₀ : ℝ) : ℂ) • ((φA : H₀).1, 0)
           let hA := Canon.reactionDerivOp K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ φA)
           β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ φA) =
             gA + R10.burnSource ν (Canon.prof K K' ν β₀) hA ∧
           ‖gA‖ + ‖hA‖ ≤ C_rhs * (a₀ + 1) ^ k_rhs) ∧
          -- (4) `centralgraphv4:projection-est`, row norms, graph bounds, and amplitude action
          ‖β₀ • deriv Pi_s β₀‖ + ‖β₀ • deriv Pi_a β₀‖ ≤ C_proj * (a₀ + 1) ^ k_proj ∧
          ‖ψS‖ ≤ C_proj * (a₀ + 1) ^ k_proj ∧
          ‖ψA‖ ≤ C_proj * (a₀ + 1) ^ k_proj ∧
          (∃ (hSU : Canon.psiSU K K' ν β₀ hν1 hν2.le ha₀ ∈ ouDomain ha₀)
             (hSV : Canon.psiSV K K' ν β₀ hν1 hν2.le ha₀ ∈ ouDomain ha₀)
             (hAU : Canon.psiAU K K' ν β₀ hν1 hν2.le ha₀ ∈ ouDomain ha₀)
             (hAV : Canon.psiAV K K' ν β₀ hν1 hν2.le ha₀ ∈ ouDomain ha₀),
            ‖DstarOp ha₀ ⟨Canon.psiSU K K' ν β₀ hν1 hν2.le ha₀, hSU⟩‖ +
            ‖DstarOp ha₀ ⟨Canon.psiSV K K' ν β₀ hν1 hν2.le ha₀, hSV⟩‖ +
            ‖ax2Op ha₀ ⟨Canon.psiSU K K' ν β₀ hν1 hν2.le ha₀, hSU⟩‖ +
            ‖ax2Op ha₀ ⟨Canon.psiSV K K' ν β₀ hν1 hν2.le ha₀, hSV⟩‖ ≤ C_proj * (a₀ + 1) ^ k_proj ∧
            ‖DstarOp ha₀ ⟨Canon.psiAU K K' ν β₀ hν1 hν2.le ha₀, hAU⟩‖ +
            ‖DstarOp ha₀ ⟨Canon.psiAV K K' ν β₀ hν1 hν2.le ha₀, hAV⟩‖ +
            ‖ax2Op ha₀ ⟨Canon.psiAU K K' ν β₀ hν1 hν2.le ha₀, hAU⟩‖ +
            ‖ax2Op ha₀ ⟨Canon.psiAV K K' ν β₀ hν1 hν2.le ha₀, hAV⟩‖ ≤ C_proj * (a₀ + 1) ^ k_proj) ∧
          (β₀ • deriv Pi_a β₀) (φA : H₀) =
            R_c (Canon.lamA K K' ν β₀ : ℂ) (β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ φA)) +
            (((Canon.lamA K K' ν β₀ : ℂ) - (Canon.lamS K K' ν β₀ : ℂ))⁻¹ *
              ψS (β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ φA))) • (φS : H₀) ∧
          HasDerivAt (Canon.a K K' ν) (deriv (Canon.a K K' ν) β₀) β₀ ∧
          |β₀ * deriv (Canon.a K K' ν) β₀| ≤ 3 := by
  obtain ⟨C_red, C_rhs, C_proj, k_red, k_rhs, k_proj, h1, h2, h3, β_min, hpr⟩ :=
    canon_proj_bundle hF hν1 hν2 hN₀
  refine ⟨C_red, C_rhs, C_proj, k_red, k_rhs, k_proj, h1, h2, h3, β_min, fun β₀ hβ₀ => ?_⟩
  obtain ⟨ha₀, δ, Prj⟩ := hpr β₀ hβ₀
  refine ⟨ha₀, δ, Prj.hdom.hδ, Prj.hdom.hPiS_cd, Prj.hdom.hPiA_cd, fun t ht => ⟨?_, ?_⟩,
    Prj.hdom.hPiS_0, Prj.hdom.hPiA_0, ?_, Prj.hS_red, Prj.hRHS_S, Prj.hRHS_A,
    Prj.hProj_bd, Prj.hpsiS_n, Prj.hpsiA_n,
    ⟨Prj.hSU, Prj.hSV, Prj.hAU, Prj.hAV, Prj.hgraphS, Prj.hgraphA⟩,
    Prj.hamp_action, Prj.hdA, Prj.hdA_bd⟩
  · refine ContinuousLinearMap.ext fun g => ?_
    exact congrArg (dom0Incl ha₀) ((Prj.hdom.hball_spec t ht).2.2.2.1 g)
  · refine ContinuousLinearMap.ext fun g => ?_
    exact congrArg (dom0Incl ha₀) ((Prj.hdom.hball_spec t ht).2.2.2.2.2.2.2.2.1 g)
  · dsimp only
    rw [Prj.hrieszC_split, Prj.hdom.hPiS_0, Prj.hdom.hPiA_0]

end ProjectionsCanon

end ThermoBlowup.Canon
