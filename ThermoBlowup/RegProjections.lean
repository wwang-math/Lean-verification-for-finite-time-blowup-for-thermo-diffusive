/-
Copyright (c) 2026. All rights reserved.

# Lemma `rc9:reg`(c): `C¹` Riesz projections on the fixed space

* `SameFn`: two fields of different Gaussian spaces are the same function on `(0, ∞)`;
* **`IsNamed.local_projections`**: near every large `β₀` the Riesz projection `Π_{i,β}` extends to a map
  `Π⁰_{i,β} ∈ ℬ(𝓗₀, 𝒟₀)` that is `C¹` in `β`, has the form `Ψ_β(·)φ_{i,β}`, and agrees with `Π_{i,β}` on the
  functions common to `𝓗₀` and `X²_β`; the functional `Ψ_β` extends the row `ψ_{i,β}`.
-/
import ThermoBlowup.RegSpectrum

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.Reg

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol

/-! ### The same function in two Gaussian spaces -/

section SameFunction

variable {a b : ℝ}

/-- `U ∈ X²_a` and `V ∈ X²_b` are the same pair of functions on `(0, ∞)`. -/
def SameFn (U : H2Space a) (V : H2Space b) : Prop :=
  (U.1 : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] (V.1 : ℝ → ℂ) ∧
    (U.2 : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] (V.2 : ℝ → ℂ)

lemma SameFn.symm {U : H2Space a} {V : H2Space b} (h : SameFn U V) : SameFn V U :=
  ⟨h.1.symm, h.2.symm⟩

lemma SameFn.trans {c : ℝ} {U : H2Space a} {V : H2Space b} {W : H2Space c} (h : SameFn U V)
    (h' : SameFn V W) : SameFn U W := ⟨h.1.trans h'.1, h.2.trans h'.2⟩

/-- In one space the same function is the same element. -/
lemma SameFn.eq {U V : H2Space a} (h : SameFn U V) : U = V :=
  Prod.ext (Lp.ext ((ouMeasure_ac' a).ae_le h.1)) (Lp.ext ((ouMeasure_ac' a).ae_le h.2))

lemma sameFn_refl (U : H2Space a) : SameFn U U := ⟨EventuallyEq.rfl, EventuallyEq.rfl⟩

lemma sameFn_incl2 (h : a ≤ b) (U : H2Space a) : SameFn U (incl2 h U) := by
  have h1 : (incl h U.1 : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] (U.1 : ℝ → ℂ) :=
    (ouMeasure_ac b).ae_le (incl_ae h U.1)
  have h2 : (incl h U.2 : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] (U.2 : ℝ → ℂ) :=
    (ouMeasure_ac b).ae_le (incl_ae h U.2)
  exact ⟨h1.symm, h2.symm⟩

lemma SameFn.incl2_eq (h : a ≤ b) {U : H2Space a} {V : H2Space b} (hUV : SameFn U V) :
    incl2 h U = V := ((sameFn_incl2 h U).symm.trans hUV).eq

lemma SameFn.smul {U : H2Space a} {V : H2Space b} (h : SameFn U V) (c : ℂ) :
    SameFn (c • U) (c • V) := by
  constructor
  · filter_upwards [h.1, (ouMeasure_ac a).ae_le (Lp.coeFn_smul c U.1),
      (ouMeasure_ac b).ae_le (Lp.coeFn_smul c V.1)] with x h1 h2 h3
    show ((c • U.1 : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) x = ((c • V.1 : Lp ℂ 2 (ouMeasure b)) : ℝ → ℂ) x
    rw [h2, h3, Pi.smul_apply, Pi.smul_apply, h1]
  · filter_upwards [h.2, (ouMeasure_ac a).ae_le (Lp.coeFn_smul c U.2),
      (ouMeasure_ac b).ae_le (Lp.coeFn_smul c V.2)] with x h1 h2 h3
    show ((c • U.2 : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) x = ((c • V.2 : Lp ℂ 2 (ouMeasure b)) : ℝ → ℂ) x
    rw [h2, h3, Pi.smul_apply, Pi.smul_apply, h1]

lemma SameFn.add {U U' : H2Space a} {V V' : H2Space b} (h : SameFn U V) (h' : SameFn U' V') :
    SameFn (U + U') (V + V') := by
  constructor
  · filter_upwards [h.1, h'.1, (ouMeasure_ac a).ae_le (Lp.coeFn_add U.1 U'.1),
      (ouMeasure_ac b).ae_le (Lp.coeFn_add V.1 V'.1)] with x h1 h1' h2 h3
    show ((U.1 + U'.1 : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) x =
      ((V.1 + V'.1 : Lp ℂ 2 (ouMeasure b)) : ℝ → ℂ) x
    rw [h2, h3, Pi.add_apply, Pi.add_apply, h1, h1']
  · filter_upwards [h.2, h'.2, (ouMeasure_ac a).ae_le (Lp.coeFn_add U.2 U'.2),
      (ouMeasure_ac b).ae_le (Lp.coeFn_add V.2 V'.2)] with x h1 h1' h2 h3
    show ((U.2 + U'.2 : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) x =
      ((V.2 + V'.2 : Lp ℂ 2 (ouMeasure b)) : ℝ → ℂ) x
    rw [h2, h3, Pi.add_apply, Pi.add_apply, h1, h1']

/-- The classes of one pair of functions in two spaces. -/
lemma sameFn_toX2 {u v : ℝ → ℝ} (h1 : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a))
    (h2 : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a)) (k1 : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure b))
    (k2 : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure b)) : SameFn (toX2 a u v) (toX2 b u v) := by
  have e1 : (R10.toLpOU a (fun x => (u x : ℂ)) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)]
      (fun x => (u x : ℂ)) := (ouMeasure_ac a).ae_le (R10.toLpOU_coeFn_of_memLp h1)
  have e2 : (R10.toLpOU a (fun x => (v x : ℂ)) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)]
      (fun x => (v x : ℂ)) := (ouMeasure_ac a).ae_le (R10.toLpOU_coeFn_of_memLp h2)
  have e3 : (R10.toLpOU b (fun x => (u x : ℂ)) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)]
      (fun x => (u x : ℂ)) := (ouMeasure_ac b).ae_le (R10.toLpOU_coeFn_of_memLp k1)
  have e4 : (R10.toLpOU b (fun x => (v x : ℂ)) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)]
      (fun x => (v x : ℂ)) := (ouMeasure_ac b).ae_le (R10.toLpOU_coeFn_of_memLp k2)
  exact ⟨e1.trans e3.symm, e2.trans e4.symm⟩

end SameFunction

/-- A rank-one projection `ψ(·)φ` with `ψ(φ) = 1` has rank one. -/
lemma finrank_of_row {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {P : E →L[ℂ] E}
    {ψ : E →L[ℂ] ℂ} {φ : E} (h1 : ψ φ = 1) (hP : ∀ U, P U = ψ U • φ) :
    Module.finrank ℂ (LinearMap.range (P : E →ₗ[ℂ] E)) = 1 := by
  have hφ : φ ≠ 0 := by
    intro h
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have e : LinearMap.range (P : E →ₗ[ℂ] E) = Submodule.span ℂ {φ} := by
    ext x
    rw [LinearMap.mem_range, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨U, hU⟩; exact ⟨ψ U, by rw [← hU]; exact (hP U).symm⟩
    · rintro ⟨c, hc⟩
      refine ⟨c • φ, ?_⟩
      show P (c • φ) = x
      rw [hP, map_smul, h1, smul_eq_mul, mul_one, hc]
  rw [e, finrank_span_singleton hφ]

section Family

variable {ν : ℝ} {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}

/-- The column `φ_i^{(β)}` read in the Gaussian space with parameter `b`. -/
noncomputable def colIn {β a : ℝ} {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a ω D)
    (i : ModeIdx) (b : ℝ) : H2Space b := toX2 b (S.phiU i) (S.phiV i)

set_option maxHeartbeats 2000000 in
/-- **Lemma `rc9:reg`(c), the projections**: for every large `β₀` and every mode `i` there is a family
`Π⁰_{i,β} ∈ ℬ(𝓗₀, 𝒟₀)`, `C¹` in `β` near `β₀`, with `Π⁰_{i,β}U = Ψ_β(U)φ_{i,β}` where the functional `Ψ_β` on
`𝓗₀` agrees with the row `ψ_{i,β}` on the functions common to `𝓗₀` and `X²_β`; hence `Π⁰_{i,β}U = Π_{i,β}U`
for these functions; `Ψ_β` is an eigenrow of the realization of `𝓛_β` on `𝓗₀`. -/
theorem _root_.ThermoBlowup.Modes.IsNamed.local_projections (h : IsNamed PF lam) :
    ∃ β₁ : ℝ, βmin ≤ β₁ ∧ ∀ β₀ (h₀ : βmin ≤ β₀), β₁ < β₀ → ∀ i : ModeIdx,
      ContDiffAt ℝ 1 (lam i) β₀ ∧
      ∃ P : ℝ → H2Space (refA ν β₀) →L[ℂ] dom0Submodule (PF.coupled β₀ h₀).ha,
        ContDiffAt ℝ 1 P β₀ ∧
        (∀ U, dom0Incl (PF.coupled β₀ h₀).ha (P β₀ U) =
          rieszP (PF.coupled β₀ h₀).res ((PF.five β₀ h₀).eig i : ℂ) ((PF.five β₀ h₀).rad i) U) ∧
        ∀ᶠ β in 𝓝 β₀, ∀ hβ : βmin ≤ β, ∃ Ψ : H2Space (refA ν β₀) →L[ℂ] ℂ,
          (∀ U₀, dom0Incl (PF.coupled β₀ h₀).ha (P β U₀) =
            Ψ U₀ • colIn (PF.five β hβ) i (refA ν β₀)) ∧
          Ψ (colIn (PF.five β hβ) i (refA ν β₀)) = 1 ∧
          (∀ (U₀ : H2Space (refA ν β₀)) (U : H2Space (refA ν β)), SameFn U₀ U →
            Ψ U₀ = (PF.five β hβ).psi i U) ∧
          (∀ (U₀ : H2Space (refA ν β₀)) (U : H2Space (refA ν β)), SameFn U₀ U →
            SameFn (dom0Incl (PF.coupled β₀ h₀).ha (P β U₀))
              (rieszP (PF.coupled β hβ).res ((PF.five β hβ).eig i : ℂ) ((PF.five β hβ).rad i) U)) ∧
          ∀ W : (ouDomain (PF.coupled β₀ h₀).ha).prod (ouDomain (PF.coupled β₀ h₀).ha),
            Ψ (fixedOp (PF.coupled β₀ h₀) β W) = (lam i β : ℂ) * Ψ (W : H2Space (refA ν β₀)) := by
  have hν1 := PF.hν1
  have hν2 := PF.hν2
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨β₁, h1⟩ := h.local_spectrum
  obtain ⟨β₂, h2⟩ := h.columns_fixed
  obtain ⟨β₃, h3⟩ := h.columns_transfer
  obtain ⟨β₄, h4⟩ := fixedOp_up hνI
  obtain ⟨β₅, h5⟩ := fixedOp_down hνI
  refine ⟨max βmin (max β₁ (max (max β₂ β₃) (max β₄ β₅))), le_max_left _ _, fun β₀ h₀ hβ₀ i => ?_⟩
  simp only [max_lt_iff] at hβ₀
  obtain ⟨-, b1, ⟨b2, b3⟩, b4, b5⟩ := hβ₀
  obtain ⟨r, hr, hr1, hrad, hsph₀, hC1, z₀, hz₀, K, Kd, hK, hK0, hKd1, hKd2, hev⟩ := h1 β₀ h₀ b1
  refine ⟨hC1 i, ?_⟩
  obtain ⟨P, hP1, hP2, hP3⟩ := exists_dom_branch hz₀ hK0 hKd1 hKd2 hr (hsph₀ i)
  -- the base projection and the ranks near the base parameter
  have hev₀ := hev.self_of_nhds h₀ i
  have hbase : ∀ U, rieszP (PF.coupled β₀ h₀).res (lam i β₀ : ℂ) r U =
      (PF.five β₀ h₀).psi i U • ((PF.five β₀ h₀).phi i : H2Space (refA ν β₀)) :=
    riesz_five (PF.five β₀ h₀) i hr (hsph₀ i) (by rw [h.eig_eq, dist_self]; exact hr)
      (fun z hz hzn => by rw [h.eig_eq]; exact hev₀.2.2.1 z hz hzn)
  have hrk₀ := finrank_of_row (P := rieszP (PF.coupled β₀ h₀).res (lam i β₀ : ℂ) r)
    (ψ := (PF.five β₀ h₀).psi i) (φ := ((PF.five β₀ h₀).phi i : H2Space (refA ν β₀)))
    (by rw [(PF.five β₀ h₀).hbiorth, ite_eq_left rfl]) hbase
  have hrkev := rieszP_pert_eventually_finrank (PF.coupled β₀ h₀).hres (PF.coupled β₀ h₀).hres_open
    (PF.coupled β₀ h₀).hres_diff (PF.coupled β₀ h₀).hres_cpt hr (hsph₀ i) hz₀ hK
    hKd1.self_of_nhds.continuousAt hK0
  refine ⟨P, hP1, fun U => ?_, ?_⟩
  · -- at the base parameter
    have e1 : dom0Incl (PF.coupled β₀ h₀).ha (P β₀ U) =
        rieszP (PF.coupled β₀ h₀).res (lam i β₀ : ℂ) r U :=
      congrArg (fun T : H2Space (refA ν β₀) →L[ℂ] H2Space (refA ν β₀) => T U) hP2
    rw [e1, hbase, (PF.five β₀ h₀).hpsi_riesz]
  · filter_upwards [hev, hP3, Ioi_mem_nhds b2, Ioi_mem_nhds b3, Ioi_mem_nhds b4, Ioi_mem_nhds b5,
      hrkev] with β g1 g2 g3 g4 g5 g6 g7 hβ
    obtain ⟨m1, m2, m3, m4⟩ := g1 hβ i
    -- the resolvent on the fixed space
    have H0 := pert_isResolventOn (PF.coupled β₀ h₀).hres hz₀ (hK β)
    obtain ⟨hU0, hRd0, hcpt0⟩ := pert_open_diff (PF.coupled β₀ h₀).hres_open
      (PF.coupled β₀ h₀).hres_diff (PF.coupled β₀ h₀).hres_cpt z₀ (K β)
    have hP3' : ∀ U, dom0Incl (PF.coupled β₀ h₀).ha (P β U) =
        rieszP (pertRes (PF.coupled β₀ h₀).res (K β) z₀) (lam i β₀ : ℂ) r U := fun U =>
      congrArg (fun T : H2Space (refA ν β₀) →L[ℂ] H2Space (refA ν β₀) => T U) g2
    -- the column in both spaces
    obtain ⟨W, hW, hW0, hWe⟩ := h2 β₀ b2.le β hβ (le_of_lt g3) (PF.coupled β₀ h₀) i
    have hW' : (W : H2Space (refA ν β₀)) = colIn (PF.five β hβ) i (refA ν β₀) := hW
    have hφ : ((PF.five β hβ).phi i : H2Space (refA ν β)) =
        colIn (PF.five β hβ) i (refA ν β) := phi_eq_toX2 _ i
    have hφ0 := phi_ne_zero (PF.five β hβ) i
    have hsame : SameFn (W : H2Space (refA ν β₀)) ((PF.five β hβ).phi i : H2Space (refA ν β)) := by
      rw [hW', hφ]
      obtain ⟨q1, q2, -⟩ := (h3 β hβ (le_of_lt g4) (refA ν β₀) (PF.coupled β₀ h₀).ha).1 i
      obtain ⟨q3, q4, -⟩ := (h3 β hβ (le_of_lt g4) (refA ν β) (PF.coupled β hβ).ha).1 i
      exact sameFn_toX2 q1 q2 q3 q4
    -- both Riesz projections of the circle
    have hdist : dist (lam i β : ℂ) (lam i β₀ : ℂ) < r := by rw [dist_ofReal']; exact m1
    have hR : ∀ U, rieszP (PF.coupled β hβ).res (lam i β₀ : ℂ) r U =
        (PF.five β hβ).psi i U • ((PF.five β hβ).phi i : H2Space (refA ν β)) :=
      riesz_five (PF.five β hβ) i hr m2 (by rw [h.eig_eq]; exact hdist)
        (fun z hz hzn => by rw [h.eig_eq]; exact m3 z hz hzn)
    have hcX : ContinuousOn (PF.coupled β hβ).res (sphere (lam i β₀ : ℂ) r) :=
      (PF.coupled β hβ).hres_diff.continuousOn.mono m2
    have hc0 : ContinuousOn (pertRes (PF.coupled β₀ h₀).res (K β) z₀) (sphere (lam i β₀ : ℂ) r) :=
      hRd0.continuousOn.mono m4
    -- the projection on the fixed space, on the common functions
    have key : ∀ (U₀ : H2Space (refA ν β₀)) (U : H2Space (refA ν β)), SameFn U₀ U →
        rieszP (pertRes (PF.coupled β₀ h₀).res (K β) z₀) (lam i β₀ : ℂ) r U₀ =
          (PF.five β hβ).psi i U • (W : H2Space (refA ν β₀)) := by
      intro U₀ U hU
      rcases le_total (refA ν β₀) (refA ν β) with hab | hab
      · have q1 := rieszP_intertwine H0 (PF.coupled β hβ).hres (incl2 hab)
          (fun w => h4 β₀ b4.le β (le_of_lt g5) (PF.coupled β₀ h₀) (PF.coupled β hβ) hab w)
          hr.le m4 m2 hc0 hcX U₀
        rw [hU.incl2_eq hab, hR] at q1
        refine SameFn.eq (((sameFn_incl2 hab _).trans ?_))
        rw [q1]
        exact hsame.symm.smul _
      · have q1 := rieszP_intertwine (PF.coupled β hβ).hres H0 (incl2 hab)
          (fun w => h5 β₀ b5.le β (le_of_lt g6) (PF.coupled β₀ h₀) (PF.coupled β hβ) hab w)
          hr.le m2 m4 hcX hc0 U
        rw [hU.symm.incl2_eq hab, hR, map_smul, hsame.symm.incl2_eq hab] at q1
        exact q1.symm
    -- the functional on the fixed space
    have hfix : rieszP (pertRes (PF.coupled β₀ h₀).res (K β) z₀) (lam i β₀ : ℂ) r
        (W : H2Space (refA ν β₀)) = W := by
      have q1 := key _ _ hsame
      rwa [(PF.five β hβ).hbiorth, ite_eq_left rfl, one_smul] at q1
    have hrk : Module.finrank ℂ (LinearMap.range
        (rieszP (pertRes (PF.coupled β₀ h₀).res (K β) z₀) (lam i β₀ : ℂ) r :
          H2Space (refA ν β₀) →ₗ[ℂ] H2Space (refA ν β₀))) = 1 := g7.2.2.trans hrk₀
    obtain ⟨Ψ, hΨ1, hΨT, hΨ2, -, -⟩ := FimiSpec.exists_row_of_rank_one H0 hU0 hRd0 hcpt0 hr m4 hdist hrk hW0 hWe
    have hΨs : ∀ (U₀ : H2Space (refA ν β₀)) (U : H2Space (refA ν β)), SameFn U₀ U →
        Ψ U₀ = (PF.five β hβ).psi i U := by
      intro U₀ U hU
      have q1 := (hΨ2 U₀).symm.trans (key U₀ U hU)
      exact smul_left_injective ℂ hW0 q1
    refine ⟨Ψ, fun U₀ => ?_, by rw [← hW']; exact hΨ1, hΨs, fun U₀ U hU => ?_, hΨT⟩
    · rw [hP3', hΨ2, hW']
    · rw [hP3', hΨ2, hΨs U₀ U hU, (PF.five β hβ).hpsi_riesz]
      exact hsame.smul _

end Family

end ThermoBlowup.Reg
