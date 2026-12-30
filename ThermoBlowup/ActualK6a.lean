/-
Copyright (c) 2026. All rights reserved.

# Track A — Item 3a (`outerrowsv4:C1`): Named Outer Own-Pole Inverses, Dilation Rows, and Local `C¹` Outer Mode Families

This file constructs the named outer-mode operators and proves **Lemma `outerrowsv4:C1`**
(`paper.txt` lines 18191–18322) for the constructed `ColdFamily K K'`:

1. **Named outer own-pole reduced inverses** `Actual.Rown1`, `Actual.Rown2`, `Actual.RownF`
   (`𝓡_j = (𝓛 - λ_j)⁻¹ (I - Π_j) = -cauchyRes (Canon.res) c_j r_j λ_j`), with algebraic
   characterization, left/right inversion, circle independence, realness, and uniqueness
   (`rown_spec_and_unique`, `rown_star_comm`).
2. **Named outer dilation rows** `Actual.rowDilCLM`, `Actual.ell1D`, `Actual.ell2D`, `Actual.ellFD`
   (the unique continuous linear extensions of `ℓ_j ∘ D` from `(ouDomain ha)²` to `X_β²`), with
   characterization and uniqueness (`rowDilCLM_spec_and_unique`).
3. **Actual-tail boundedness, backward Gaussian flux derivative bound, and reverse cross-space
   embedding**: `backward_flux_deriv_le` and `outer_fixedBase_tail_embed`, proving that every
   fixed-base outer eigenmode in `dom0Submodule ha₀` near `β₀` is uniformly bounded on
   `ball β₀ δ × [0, ∞)` with `O(x⁻¹)` derivatives and embeds into the actual natural space
   `(ouDomain ha_t)²` as a real eigenmode of `Canon.L t`, identifying the perturbed eigenvalue
   branch with `Canon.lam1`, `Canon.lam2`, `Canon.lamF`.
4. **Shared local `C¹` outer-mode bundle** `structure OuterC1At` and `outer_C1_bundle` (reused in
   `ActualK6.lean` and `ActualK7.lean`), packaging all `C¹` regularities, moving-Gaussian norms,
   continuous signs, cross-parameter identifications, and differentiated row/column/norm/projection
   identities at `β₀`.
5. **Headline Theorem `outerrowsv4_C1_actual`** (`outerrowsv4:C1`): instantiated on the constructed
   family `hF : ColdFamily K K'` and named canonical objects `Canon.lam1/2/F`, `Canon.Pi1/2/F`,
   `Canon.phi1dom/2dom/Fdom`, `Canon.Phi1dom/2dom/Fdom`, `Canon.ell1dom/2dom/Fdom`, with
   existential binders restricted strictly to constants, proofs, and the local ball radius `δ`.
-/
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import ThermoBlowup.Canon3
import ThermoBlowup.Canon4
import ThermoBlowup.Canon7
import ThermoBlowup.Wave2_K7
import ThermoBlowup.Wave2_W12
import ThermoBlowup.RieszLaurent
import ThermoBlowup.CentralAdj
import ThermoBlowup.OuterClassical
import ThermoBlowup.HotFuelFamily
import ThermoBlowup.SemigroupReal

open MeasureTheory Set Filter Topology Metric Complex
open ThermoBlowup.Canon ThermoBlowup.Wave2
open scoped Real ComplexConjugate InnerProductSpace

namespace ThermoBlowup.Actual

/-! ### Section 1: Named Outer Own-Pole Reduced Inverses `Actual.Rown1/2/F` and Dilation Rows `Actual.ell1D/2D/FD` -/

section NamedOuterOperators

variable (K K' : ℝ → ℝ → ℝ)

/-- Canonical first frame own-pole reduced inverse
`𝓡₁ = (𝓛 - λ₁)⁻¹ (I - Π₁) = -cauchyRes (Canon.res) a (a / 8) λ₁` on `X_β²`. -/
noncomputable def Rown1 (ν β : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) :
    H2 (Canon.a K K' ν β) →L[ℂ] H2 (Canon.a K K' ν β) :=
  -cauchyRes (Canon.res K K' ν β hν1 hν2 ha)
    (Canon.a K K' ν β : ℂ) (Canon.a K K' ν β / 8) (Canon.lam1 K K' ν β : ℂ)

/-- Canonical second frame own-pole reduced inverse
`𝓡₂ = (𝓛 - λ₂)⁻¹ (I - Π₂) = -cauchyRes (Canon.res) (2a) (a / 8) λ₂` on `X_β²`. -/
noncomputable def Rown2 (ν β : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) :
    H2 (Canon.a K K' ν β) →L[ℂ] H2 (Canon.a K K' ν β) :=
  -cauchyRes (Canon.res K K' ν β hν1 hν2 ha)
    (2 * (Canon.a K K' ν β : ℂ)) (Canon.a K K' ν β / 8) (Canon.lam2 K K' ν β : ℂ)

/-- Canonical fast own-pole reduced inverse
`𝓡_f = (𝓛 - λ_f)⁻¹ (I - Π_f) = -cauchyRes (Canon.res) (Ps² Ω₁) (ρ_f Ps²) λ_f` on `X_β²`. -/
noncomputable def RownF (ν β : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) (ρ_f : ℝ) :
    H2 (Canon.a K K' ν β) →L[ℂ] H2 (Canon.a K K' ν β) :=
  -cauchyRes (Canon.res K K' ν β hν1 hν2 ha)
    (((Canon.Ps K K' ν β ^ 2 * innerOmega1 ν : ℝ) : ℂ)) (ρ_f * Canon.Ps K K' ν β ^ 2)
    (Canon.lamF K K' ν β : ℂ)

/-- Total bounded extension of `ψ ∘ (-dilProd ha)` on `H2 a` obtained via `DstarOp` on the Riesz
densities `(Canon.rieszRowU ψ, Canon.rieszRowV ψ)` when both lie in `ouDomain ha` (and `0`
otherwise). -/
noncomputable def rowDilCLM {a : ℝ} (ha : 0 < a) (ψ : H2 a →L[ℂ] ℂ) : H2 a →L[ℂ] ℂ := by
  classical
  exact if h : Canon.rieszRowU ψ ∈ ouDomain ha ∧ Canon.rieszRowV ψ ∈ ouDomain ha then
    (innerSL ℂ (DstarOp ha ⟨Canon.rieszRowU ψ, h.1⟩)).comp
      (ContinuousLinearMap.fst ℂ (Lp ℂ 2 (ouMeasure a)) (Lp ℂ 2 (ouMeasure a))) +
    (innerSL ℂ (DstarOp ha ⟨Canon.rieszRowV ψ, h.2⟩)).comp
      (ContinuousLinearMap.snd ℂ (Lp ℂ 2 (ouMeasure a)) (Lp ℂ 2 (ouMeasure a)))
  else 0

/-- Canonical bounded extension of `ℓ₁ ∘ D` on `X_β²`. -/
noncomputable def ell1D (ν β : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) : H2 (Canon.a K K' ν β) →L[ℂ] ℂ :=
  rowDilCLM ha (Canon.ell1 K K' ν β hν1 hν2 ha)

/-- Canonical bounded extension of `ℓ₂ ∘ D` on `X_β²`. -/
noncomputable def ell2D (ν β : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) : H2 (Canon.a K K' ν β) →L[ℂ] ℂ :=
  rowDilCLM ha (Canon.ell2 K K' ν β hν1 hν2 ha)

/-- Canonical bounded extension of `ℓ_f ∘ D` on `X_β²`. -/
noncomputable def ellFD (ν β : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) (ρ_f : ℝ) : H2 (Canon.a K K' ν β) →L[ℂ] ℂ :=
  rowDilCLM ha (Canon.ellF K K' ν β hν1 hν2 ha ρ_f)

variable {K K'}

/-- **Characterization and uniqueness of `rowDilCLM`**: whenever the Riesz densities of `ψ` lie in
`ouDomain ha`, `rowDilCLM ha ψ` agrees with `ψ ∘ (-dilProd ha)` on `(ouDomain ha)²`, is the unique
continuous linear functional doing so, and has operator norm bounded by
`‖DstarOp wu‖ + ‖DstarOp wv‖`. -/
lemma rowDilCLM_spec_and_unique {a : ℝ} (ha : 0 < a) {ψ : H2 a →L[ℂ] ℂ}
    (hu : Canon.rieszRowU ψ ∈ ouDomain ha) (hv : Canon.rieszRowV ψ ∈ ouDomain ha) :
    (∀ w : (ouDomain ha).prod (ouDomain ha),
      rowDilCLM ha ψ (w : H2 a) = ψ (-dilProd ha w)) ∧
    ‖rowDilCLM ha ψ‖ ≤
      ‖DstarOp ha ⟨Canon.rieszRowU ψ, hu⟩‖ + ‖DstarOp ha ⟨Canon.rieszRowV ψ, hv⟩‖ ∧
    (∀ T : H2 a →L[ℂ] ℂ,
      (∀ w : (ouDomain ha).prod (ouDomain ha), T (w : H2 a) = ψ (-dilProd ha w)) →
      T = rowDilCLM ha ψ) := by
  classical
  have hmem : Canon.rieszRowU ψ ∈ ouDomain ha ∧ Canon.rieszRowV ψ ∈ ouDomain ha := ⟨hu, hv⟩
  have hval : ∀ g : H2 a, rowDilCLM ha ψ g =
      inner ℂ (DstarOp ha ⟨Canon.rieszRowU ψ, hu⟩) g.1 +
      inner ℂ (DstarOp ha ⟨Canon.rieszRowV ψ, hv⟩) g.2 := fun g => by
    unfold rowDilCLM
    rw [dite_eq_left_of_eq_true (eq_true hmem)]
    rfl
  have hpair : ∀ w : (ouDomain ha).prod (ouDomain ha),
      rowDilCLM ha ψ (w : H2 a) = ψ (-dilProd ha w) := fun w => by
    let u₁ : ouDomain ha := ⟨(w : H2 a).1, (Submodule.mem_prod.mp w.2).1⟩
    let u₂ : ouDomain ha := ⟨(w : H2 a).2, (Submodule.mem_prod.mp w.2).2⟩
    have h1 := row_dil_pairing ha ψ ⟨Canon.rieszRowU ψ, hu⟩ ⟨Canon.rieszRowV ψ, hv⟩
      (fun g => Canon.rieszRow_spec ψ g) u₁ u₂
    have hd : (-dilProd ha w : H2 a) = (-dilOp ha u₁, -dilOp ha u₂) := by
      ext <;> simp [dilProd, u₁, u₂]
    rw [hd, h1, hval]
  have hnorm : ‖rowDilCLM ha ψ‖ ≤
      ‖DstarOp ha ⟨Canon.rieszRowU ψ, hu⟩‖ + ‖DstarOp ha ⟨Canon.rieszRowV ψ, hv⟩‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
    rw [hval g]
    calc ‖inner ℂ (DstarOp ha ⟨Canon.rieszRowU ψ, hu⟩) g.1 +
            inner ℂ (DstarOp ha ⟨Canon.rieszRowV ψ, hv⟩) g.2‖
        ≤ ‖inner ℂ (DstarOp ha ⟨Canon.rieszRowU ψ, hu⟩) g.1‖ +
          ‖inner ℂ (DstarOp ha ⟨Canon.rieszRowV ψ, hv⟩) g.2‖ := norm_add_le _ _
      _ ≤ ‖DstarOp ha ⟨Canon.rieszRowU ψ, hu⟩‖ * ‖g.1‖ +
          ‖DstarOp ha ⟨Canon.rieszRowV ψ, hv⟩‖ * ‖g.2‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
      _ ≤ ‖DstarOp ha ⟨Canon.rieszRowU ψ, hu⟩‖ * ‖g‖ +
          ‖DstarOp ha ⟨Canon.rieszRowV ψ, hv⟩‖ * ‖g‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le g) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (norm_snd_le g) (norm_nonneg _))
      _ = (‖DstarOp ha ⟨Canon.rieszRowU ψ, hu⟩‖ +
          ‖DstarOp ha ⟨Canon.rieszRowV ψ, hv⟩‖) * ‖g‖ := by ring
  refine ⟨hpair, hnorm, fun T hT => ?_⟩
  have hdense : Dense (((ouDomain ha).prod (ouDomain ha) : Submodule ℂ (H2 a)) : Set (H2 a)) :=
    SemigroupReal.dense_prod_submodule (SemigroupReal.ouDomain_dense ha) (SemigroupReal.ouDomain_dense ha)
  apply ContinuousLinearMap.ext
  exact fun g => congrFun (Continuous.ext_on hdense T.continuous (rowDilCLM ha ψ).continuous
    fun x hx => (hT ⟨x, hx⟩).trans (hpair ⟨x, hx⟩).symm) g

set_option maxHeartbeats 1200000 in
/-- **Algebraic characterization, left/right inversion, circle independence, and uniqueness** of
the own-pole reduced inverse `S = -cauchyRes R c r lam` at a simple eigenvalue `lam` inside
`sphere c r`. -/
lemma rown_spec_and_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {R : ℂ → E →L[ℂ] E}
    (H : IsResolventOn T (nonEig T) R) (hU : IsOpen (nonEig T))
    (hRd : DifferentiableOn ℂ R (nonEig T)) (hcpt : ∀ z, IsCompactOperator (R z))
    {c lam : ℂ} {r : ℝ} (hr : 0 < r) (hS : sphere c r ⊆ nonEig T)
    (hrank : Module.finrank ℂ (LinearMap.range (rieszP R c r : E →ₗ[ℂ] E)) = 1)
    (hin : dist lam c < r)
    (honly : ∀ (u : D) (μ : ℂ), (u : E) ≠ 0 → T u = μ • (u : E) → dist μ c < r → μ = lam)
    {φ : D} (hφ0 : (φ : E) ≠ 0) (hφ : T φ = lam • (φ : E)) :
    let P_proj := rieszP R c r
    let S := -cauchyRes R c r lam
    (∀ g : E, ∃ h : S g ∈ D, T ⟨S g, h⟩ - lam • S g = g - P_proj g) ∧
    P_proj * S = 0 ∧ S * P_proj = 0 ∧
    (∀ u : D, S (T u - lam • (u : E)) = (u : E) - P_proj (u : E)) ∧
    (∀ S' : E →L[ℂ] E,
      (∀ g : E, ∃ h : S' g ∈ D, T ⟨S' g, h⟩ - lam • S' g = g - P_proj g) →
      P_proj * S' = 0 → S' = S) ∧
    (∀ r' : ℝ, 0 < r' → sphere lam r' ⊆ nonEig T →
      (∀ z : ℂ, dist z lam ≤ r' → z ≠ lam → z ∈ nonEig T) →
      rieszP R lam r' = P_proj ∧ -cauchyRes R lam r' lam = S) := by
  intro P_proj S
  have hRc : ContinuousOn R (sphere c r) := hRd.continuousOn.mono hS
  obtain ⟨hid, -, -, hPmem, hPcomm, hPfix, -⟩ := riesz_package H hU hRd hcpt hr hS
  obtain ⟨ψ, hψ_fac, hψ_1, hψ_eig, -⟩ :=
    rank_one_eigenrow H hU hRd hcpt hr hS hrank honly hin φ hφ0 hφ
  -- (1) Right inverse `(T - lam) S = I - P_proj`
  have hright : ∀ g : E, ∃ h : S g ∈ D, T ⟨S g, h⟩ - lam • S g = g - P_proj g := fun g => by
    obtain ⟨hC, hCT⟩ := cauchyRes_T H hr hS hRc hin g
    have hD : S g ∈ D := by
      change -(cauchyRes R c r lam g) ∈ D; exact D.neg_mem hC
    refine ⟨hD, ?_⟩
    have hsub : (⟨S g, hD⟩ : D) = -⟨cauchyRes R c r lam g, hC⟩ := Subtype.ext rfl
    rw [hsub, map_neg]
    change -T ⟨cauchyRes R c r lam g, hC⟩ - lam • (-(cauchyRes R c r lam g)) = g - P_proj g
    rw [smul_neg, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
    exact hCT
  -- Helper: `P_proj (R z g) = (z - lam)⁻¹ • P_proj g` and `R z (P_proj g) = (z - lam)⁻¹ • P_proj g`
  have hPR_all : ∀ z ∈ nonEig T, z ≠ lam → ∀ g : E,
      P_proj (R z g) = (z - lam)⁻¹ • P_proj g ∧ R z (P_proj g) = (z - lam)⁻¹ • P_proj g := fun z hzU hne g => by
    have hzl : z - lam ≠ 0 := sub_ne_zero.mpr hne
    have hψR : (z - lam) * ψ (R z g) = ψ g := by
      have hr_eq := H.right z hzU g
      have h1 := congrArg ψ hr_eq
      rw [map_sub, map_smul, smul_eq_mul, hψ_eig ⟨R z g, H.mem z hzU g⟩] at h1
      linear_combination h1
    have hψR' : ψ (R z g) = (z - lam)⁻¹ * ψ g := by
      apply mul_left_cancel₀ hzl
      rw [← mul_assoc, mul_inv_cancel₀ hzl, one_mul]; exact hψR
    have h1 : P_proj (R z g) = (z - lam)⁻¹ • P_proj g := by
      rw [hψ_fac (R z g), hψ_fac g, smul_smul, hψR']
    have h2 : R z (P_proj g) = (z - lam)⁻¹ • P_proj g := by
      have h := (rieszP_eigen_range H hU hRd hcpt hr hS hrank honly g hzU).2
      rw [eq_inv_smul_iff₀ hzl]; exact h
    exact ⟨h1, h2⟩
  -- Helper: `P_proj * (-cauchyRes R c' r' lam) = 0` for any circle `(c', r')` enclosing only `lam`
  have hPS_of_circle : ∀ (c' : ℂ) (r' : ℝ), 0 < r' → sphere c' r' ⊆ nonEig T →
      dist lam c' < r' → (∀ z : ℂ, dist z c' < r' → z ≠ lam → z ∈ nonEig T) →
      rieszP R c' r' = P_proj →
      P_proj * (-cauchyRes R c' r' lam) = 0 ∧ (-cauchyRes R c' r' lam) * P_proj = 0 := by
    intro c' r' hr' hS' hin' hdisc' hPeq'
    have hRc' : ContinuousOn R (sphere c' r') := hRd.continuousOn.mono hS'
    have hgap : 0 < r' - dist lam c' := sub_pos.mpr hin'
    have hmem_ball : ∀ᶠ n : ℕ in atTop,
        let z : ℂ := lam + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
        dist z c' < r' ∧ z ≠ lam ∧ z ∈ nonEig T := by
      have htend : Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      filter_upwards [htend.eventually (gt_mem_nhds hgap)] with n hn
      have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
      set z : ℂ := lam + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
      have hdz : dist z lam = ((n : ℝ) + 1)⁻¹ := by
        rw [dist_eq_norm]; simp only [z, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hpos]
      have hdc : dist z c' < r' := by
        have htri := dist_triangle z lam c'; linarith only [htri, hdz, hn]
      have hne : z ≠ lam := by
        intro h0; rw [h0, dist_self] at hdz; linarith only [hpos, hdz]
      exact ⟨hdc, hne, hdisc' z hdc hne⟩
    have hztend : Tendsto (fun n : ℕ => lam + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝 lam) := by
      have h1 : Tendsto (fun n : ℕ => ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 0).comp
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      simpa only [add_zero] using tendsto_const_nhds.add h1
    have hc_cont : ContinuousAt (cauchyRes R c' r') lam :=
      (differentiableAt_cauchyRes hr'.le hRc' (fun hm => by rw [mem_sphere] at hm; linarith)).continuousAt
    constructor
    · ext g
      have hzero_ev : ∀ᶠ n : ℕ in atTop,
          P_proj (cauchyRes R c' r' (lam + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) g) = 0 := by
        filter_upwards [hmem_ball] with n ⟨hdc, hne, hzU⟩
        set z : ℂ := lam + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
        rw [← resolvent_sub_rieszP H hr' hS' hRc' hdc hzU, hPeq']
        obtain ⟨h1, h2⟩ := hPR_all z hzU hne g
        have hPP : P_proj (P_proj g) = P_proj g := congrArg (fun A : E →L[ℂ] E => A g) hid
        change P_proj (R z g - R z (P_proj g)) = 0
        rw [map_sub, h1, h2, map_smul, hPP, sub_self]
      have htend : Tendsto (fun n : ℕ => P_proj (cauchyRes R c' r' (lam + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) g))
          atTop (𝓝 (P_proj (cauchyRes R c' r' lam g))) :=
        (P_proj.continuous.continuousAt.comp
          ((ContinuousLinearMap.apply ℂ E g).continuous.continuousAt.comp hc_cont)).tendsto.comp hztend
      have h0 : P_proj (cauchyRes R c' r' lam g) = 0 :=
        tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hzero_ev.mono fun _ h => h.symm))
      change P_proj (-(cauchyRes R c' r' lam g)) = 0
      rw [map_neg, h0, neg_zero]
    · ext g
      have hzero_ev : ∀ᶠ n : ℕ in atTop,
          cauchyRes R c' r' (lam + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) (P_proj g) = 0 := by
        filter_upwards [hmem_ball] with n ⟨hdc, _, hzU⟩
        set z : ℂ := lam + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
        rw [← resolvent_sub_rieszP H hr' hS' hRc' hdc hzU, hPeq']
        have hPP : P_proj (P_proj g) = P_proj g := congrArg (fun A : E →L[ℂ] E => A g) hid
        change R z (P_proj g) - R z (P_proj (P_proj g)) = 0
        rw [hPP, sub_self]
      have htend : Tendsto (fun n : ℕ => cauchyRes R c' r' (lam + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) (P_proj g))
          atTop (𝓝 (cauchyRes R c' r' lam (P_proj g))) :=
        ((ContinuousLinearMap.apply ℂ E (P_proj g)).continuous.continuousAt.comp hc_cont).tendsto.comp hztend
      have h0 : cauchyRes R c' r' lam (P_proj g) = 0 :=
        tendsto_nhds_unique htend (tendsto_const_nhds.congr' (hzero_ev.mono fun _ h => h.symm))
      change -(cauchyRes R c' r' lam (P_proj g)) = 0
      rw [h0, neg_zero]
  have hdisc_base : ∀ z : ℂ, dist z c < r → z ≠ lam → z ∈ nonEig T := fun z hz hne u hu => by
    by_contra hu0; exact hne (honly u z hu0 hu hz)
  obtain ⟨hPS, hSP⟩ := hPS_of_circle c r hr hS hin hdisc_base rfl
  -- (3) Left inverse `S (T u - lam • u) = u - P_proj u`
  have hleft : ∀ u : D, S (T u - lam • (u : E)) = (u : E) - P_proj (u : E) := fun u => by
    obtain ⟨hSD, hST⟩ := hright (T u - lam • (u : E))
    have hP0_u : P_proj (T u - lam • (u : E)) = 0 := by
      rw [hψ_fac, map_sub, map_smul, smul_eq_mul, hψ_eig u, sub_self, zero_smul]
    let d : D := ⟨S (T u - lam • (u : E)) - ((u : E) - P_proj (u : E)),
      D.sub_mem hSD (D.sub_mem u.2 (hPmem (u : E)))⟩
    have hTd : T d = lam • (d : E) := by
      have hTP : T ⟨P_proj (u : E), hPmem (u : E)⟩ = lam • P_proj (u : E) :=
        (rieszP_eigen_range H hU hRd hcpt hr hS hrank honly (u : E)
          (hS (circleMap_mem_sphere c hr.le 0))).1.2
      have h1 : d = ⟨S (T u - lam • (u : E)), hSD⟩ - u + ⟨P_proj (u : E), hPmem (u : E)⟩ :=
        Subtype.ext (by simp only [d, Submodule.coe_add, Submodule.coe_sub]; abel)
      rw [h1, map_add, map_sub, hTP]
      have h2 : T ⟨S (T u - lam • (u : E)), hSD⟩ =
          lam • S (T u - lam • (u : E)) + (T u - lam • (u : E)) := by
        rw [hP0_u, sub_zero] at hST; exact eq_add_of_sub_eq' hST
      rw [h2]; simp only [Submodule.coe_add, Submodule.coe_sub, smul_add, smul_sub]; abel
    have hd_fix : P_proj (d : E) = (d : E) := hPfix d lam hTd hin
    have hd_zero : P_proj (d : E) = 0 := by
      have hPS0 : P_proj (S (T u - lam • (u : E))) = 0 :=
        congrArg (fun A : E →L[ℂ] E => A (T u - lam • (u : E))) hPS
      have hPP : P_proj (P_proj (u : E)) = P_proj (u : E) :=
        congrArg (fun A : E →L[ℂ] E => A (u : E)) hid
      change P_proj (S (T u - lam • (u : E)) - ((u : E) - P_proj (u : E))) = 0
      rw [P_proj.map_sub, P_proj.map_sub, hPS0, hPP, sub_self, sub_zero]
    exact sub_eq_zero.mp (hd_fix.symm.trans hd_zero)
  -- (4) Uniqueness
  have huniq : ∀ S' : E →L[ℂ] E,
      (∀ g : E, ∃ h : S' g ∈ D, T ⟨S' g, h⟩ - lam • S' g = g - P_proj g) →
      P_proj * S' = 0 → S' = S := fun S' hS' hPS' => by
    ext g
    obtain ⟨h1, hT1⟩ := hS' g
    obtain ⟨h2, hT2⟩ := hright g
    let d : D := ⟨S' g - S g, D.sub_mem h1 h2⟩
    have hTd : T d = lam • (d : E) := by
      have hd_eq : d = ⟨S' g, h1⟩ - ⟨S g, h2⟩ := Subtype.ext rfl
      rw [hd_eq, map_sub]
      change T ⟨S' g, h1⟩ - T ⟨S g, h2⟩ = lam • (S' g - S g)
      rw [smul_sub]
      have hdiff := congrArg₂ (· - ·) hT1 hT2
      rw [sub_self] at hdiff
      calc T ⟨S' g, h1⟩ - T ⟨S g, h2⟩
          = (T ⟨S' g, h1⟩ - lam • S' g - (T ⟨S g, h2⟩ - lam • S g)) +
              (lam • S' g - lam • S g) := by abel
        _ = 0 + (lam • S' g - lam • S g) := by rw [hdiff]
        _ = lam • S' g - lam • S g := zero_add _
    have hd_fix : P_proj (d : E) = (d : E) := hPfix d lam hTd hin
    have hd_zero : P_proj (d : E) = 0 := by
      have h1 : P_proj (S' g) = 0 := congrArg (fun A : E →L[ℂ] E => A g) hPS'
      have h2 : P_proj (S g) = 0 := congrArg (fun A : E →L[ℂ] E => A g) hPS
      change P_proj (S' g - S g) = 0
      rw [map_sub, h1, h2, sub_self]
    exact sub_eq_zero.mp (hd_fix.symm.trans hd_zero)
  -- (5) Circle independence for any centered circle `sphere lam r'` enclosing only `lam`
  have hcirc : ∀ r' : ℝ, 0 < r' → sphere lam r' ⊆ nonEig T →
      (∀ z : ℂ, dist z lam ≤ r' → z ≠ lam → z ∈ nonEig T) →
      rieszP R lam r' = P_proj ∧ -cauchyRes R lam r' lam = S := fun r' hr' hS' hdisc' => by
    have hRc' : ContinuousOn R (sphere lam r') := hRd.continuousOn.mono hS'
    obtain ⟨hid', hfd', -, hPmem', hPcomm', -, hPkill'⟩ := riesz_package H hU hRd hcpt hr' hS'
    let Q : E →L[ℂ] E := rieszP R lam r'
    have hint_R : CircleIntegrable R lam r' := hRc'.circleIntegrable hr'.le
    have hinv_int : (∮ z in C(lam, r'), (z - lam)⁻¹) = 2 * Real.pi * Complex.I :=
      circleIntegral.integral_sub_center_inv lam (ne_of_gt hr')
    have hQP : Q * P_proj = P_proj := by
      ext g
      have heval : Q (P_proj g) = (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(lam, r'), R z (P_proj g) := by
        unfold Q rieszP cInt
        have h1 : (∮ z in C(lam, r'), (1 : ℂ) • R z) = ∮ z in C(lam, r'), R z := by simp only [one_smul]
        rw [h1]
        change ((2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(lam, r'), R z) (P_proj g) = _
        rw [smul_apply]
        exact congrArg ((2 * Real.pi * Complex.I : ℂ)⁻¹ • ·)
          (clm_circleIntegral (ContinuousLinearMap.apply ℂ E (P_proj g)) hint_R).symm
      have hcongr : (∮ z in C(lam, r'), R z (P_proj g)) = ∮ z in C(lam, r'), (z - lam)⁻¹ • P_proj g :=
        circleIntegral.integral_congr hr'.le fun z hz => by
          have hne : z ≠ lam := by
            intro h0; rw [mem_sphere, h0, dist_self] at hz; linarith
          exact (hPR_all z (hS' hz) hne g).2
      have hsmul_int : (∮ z in C(lam, r'), (z - lam)⁻¹ • P_proj g) =
          (∮ z in C(lam, r'), (z - lam)⁻¹) • P_proj g :=
        circleIntegral.integral_smul_const (f := fun z => (z - lam)⁻¹) (P_proj g) lam r'
      change Q (P_proj g) = P_proj g
      rw [heval, hcongr, hsmul_int, hinv_int, smul_smul, inv_mul_cancel₀ two_pi_I_ne, one_smul]
    have hPQ : P_proj * Q = P_proj := by
      ext g
      have heval : P_proj (Q g) = (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(lam, r'), P_proj (R z g) := by
        unfold Q rieszP cInt
        have h1 : (∮ z in C(lam, r'), (1 : ℂ) • R z) = ∮ z in C(lam, r'), R z := by simp only [one_smul]
        rw [h1]
        change P_proj (((2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(lam, r'), R z) g) = _
        rw [smul_apply, map_smul]
        exact congrArg ((2 * Real.pi * Complex.I : ℂ)⁻¹ • ·)
          (clm_circleIntegral (P_proj.comp (ContinuousLinearMap.apply ℂ E g)) hint_R).symm
      have hcongr : (∮ z in C(lam, r'), P_proj (R z g)) = ∮ z in C(lam, r'), (z - lam)⁻¹ • P_proj g :=
        circleIntegral.integral_congr hr'.le fun z hz => by
          have hne : z ≠ lam := by
            intro h0; rw [mem_sphere, h0, dist_self] at hz; linarith
          exact (hPR_all z (hS' hz) hne g).1
      have hsmul_int : (∮ z in C(lam, r'), (z - lam)⁻¹ • P_proj g) =
          (∮ z in C(lam, r'), (z - lam)⁻¹) • P_proj g :=
        circleIntegral.integral_smul_const (f := fun z => (z - lam)⁻¹) (P_proj g) lam r'
      change P_proj (Q g) = P_proj g
      rw [heval, hcongr, hsmul_int, hinv_int, smul_smul, inv_mul_cancel₀ two_pi_I_ne, one_smul]
    have hQ_eq : Q = P_proj := by
      by_contra hne_Q
      let Q₀ : E →L[ℂ] E := Q - P_proj
      have hQ₀_ne : Q₀ ≠ 0 := sub_ne_zero.mpr hne_Q
      have hQ₀_mem : ∀ g : E, Q₀ g ∈ D := fun g => D.sub_mem (hPmem' g) (hPmem g)
      have hQ₀_idem : Q₀ * Q₀ = Q₀ := by
        show (Q - P_proj) * (Q - P_proj) = Q - P_proj
        rw [mul_sub, sub_mul, sub_mul, hid', hQP, hPQ, hid]; abel
      have hPQ₀ : P_proj * Q₀ = 0 := by
        show P_proj * (Q - P_proj) = 0; rw [mul_sub, hPQ, hid, sub_self]
      have hQQ₀ : Q * Q₀ = Q₀ := by
        show Q * (Q - P_proj) = Q - P_proj; rw [mul_sub, hid', hQP]
      let V : Submodule ℂ E := LinearMap.range (Q₀ : E →ₗ[ℂ] E)
      have hV_sub : V ≤ LinearMap.range (Q : E →ₗ[ℂ] E) := by
        rintro _ ⟨g, rfl⟩
        exact ⟨Q₀ g, congrArg (fun A : E →L[ℂ] E => A g) hQQ₀⟩
      have : FiniteDimensional ℂ V := Submodule.finiteDimensional_of_le hV_sub
      have : Nontrivial V := by
        obtain ⟨g, hg⟩ : ∃ g, Q₀ g ≠ 0 := by
          by_contra hall; push Not at hall; exact hQ₀_ne (ContinuousLinearMap.ext hall)
        exact ⟨⟨⟨Q₀ g, ⟨g, rfl⟩⟩, 0, fun h0 => hg (congrArg Subtype.val h0)⟩⟩
      have hV_D : ∀ v : V, (v : E) ∈ D := fun ⟨_, ⟨g, hg⟩⟩ => hg ▸ hQ₀_mem g
      have hV_inv : ∀ v : V, T ⟨(v : E), hV_D v⟩ ∈ V := fun ⟨x, ⟨g, hg⟩⟩ => by
        have hQ₀x : Q₀ x = x := by rw [← hg]; exact congrArg (fun A : E →L[ℂ] E => A g) hQ₀_idem
        have h1 := (hPcomm' ⟨x, hV_D ⟨x, ⟨g, hg⟩⟩⟩).2
        have h2 := (hPcomm ⟨x, hV_D ⟨x, ⟨g, hg⟩⟩⟩).2
        refine ⟨T ⟨x, hV_D ⟨x, ⟨g, hg⟩⟩⟩, ?_⟩
        change Q (T ⟨x, hV_D ⟨x, ⟨g, hg⟩⟩⟩) - P_proj (T ⟨x, hV_D ⟨x, ⟨g, hg⟩⟩⟩) = T ⟨x, hV_D ⟨x, ⟨g, hg⟩⟩⟩
        rw [← h1, ← h2, ← map_sub]
        congr 1; apply Subtype.ext; exact hQ₀x
      let T_V : Module.End ℂ V :=
        { toFun := fun v => ⟨T ⟨(v : E), hV_D v⟩, hV_inv v⟩
          map_add' := fun u v => Subtype.ext (by
            have hadd : (⟨(u : E) + (v : E), hV_D (u + v)⟩ : D) =
                ⟨(u : E), hV_D u⟩ + ⟨(v : E), hV_D v⟩ := Subtype.ext rfl
            exact (congrArg T hadd).trans (map_add T _ _))
          map_smul' := fun c v => Subtype.ext (by
            have hsm : (⟨c • (v : E), hV_D (c • v)⟩ : D) = c • ⟨(v : E), hV_D v⟩ := Subtype.ext rfl
            exact (congrArg T hsm).trans (map_smul T c _)) }
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T_V
      obtain ⟨v, hv_mem, hv_ne⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hμ
      let u : D := ⟨(v : E), hV_D v⟩
      have hu_ne : (u : E) ≠ 0 := fun h0 => hv_ne (Subtype.ext h0)
      have hu_eig : T u = μ • (u : E) := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hv_mem)
      have hv_Q : Q (u : E) = (u : E) := by
        obtain ⟨g, hg⟩ := v.2
        change Q (v : E) = (v : E)
        rw [← hg]; exact congrArg (fun A : E →L[ℂ] E => A g) hQQ₀
      have hv_P : P_proj (u : E) = 0 := by
        obtain ⟨g, hg⟩ := v.2
        change P_proj (v : E) = 0
        rw [← hg]; exact congrArg (fun A : E →L[ℂ] E => A g) hPQ₀
      have hμ_lt : dist μ lam < r' := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with heq | hgt
        · exact hu_ne (hS' (mem_sphere.mpr heq.symm) u hu_eig)
        · exact hu_ne (hv_Q.symm.trans (hPkill' u μ hu_eig hgt))
      have hμ_eq : μ = lam := by
        by_contra hne_μ
        exact hu_ne (hdisc' μ hμ_lt.le hne_μ u hu_eig)
      rw [hμ_eq] at hu_eig
      exact hu_ne ((hPfix u lam hu_eig hin).symm.trans hv_P)
    refine ⟨hQ_eq, ?_⟩
    have hS'_right : ∀ g : E, ∃ h : (-cauchyRes R lam r' lam) g ∈ D,
        T ⟨(-cauchyRes R lam r' lam) g, h⟩ - lam • (-cauchyRes R lam r' lam) g = g - P_proj g := fun g => by
      obtain ⟨hC, hCT⟩ := cauchyRes_T H hr' hS' hRc' (by rwa [dist_self]) g
      have hD : (-cauchyRes R lam r' lam) g ∈ D := by
        change -(cauchyRes R lam r' lam g) ∈ D; exact D.neg_mem hC
      refine ⟨hD, ?_⟩
      have hsub : (⟨(-cauchyRes R lam r' lam) g, hD⟩ : D) = -⟨cauchyRes R lam r' lam g, hC⟩ := Subtype.ext rfl
      rw [hsub, map_neg]
      change -T ⟨cauchyRes R lam r' lam g, hC⟩ - lam • (-(cauchyRes R lam r' lam g)) = g - P_proj g
      rw [smul_neg, sub_neg_eq_add, add_comm, ← sub_eq_add_neg, ← hQ_eq]
      exact hCT
    have hPS' : P_proj * (-cauchyRes R lam r' lam) = 0 :=
      (hPS_of_circle lam r' hr' hS' (by rwa [dist_self]) (fun z hz hne => hdisc' z hz.le hne) hQ_eq).1
    exact huniq (-cauchyRes R lam r' lam) hS'_right hPS'
  exact ⟨hright, hPS, hSP, hleft, huniq, hcirc⟩

/-- Realness of any own-pole reduced inverse of `Canon.L` at a real simple pole `lam` whose Riesz
projection commutes with `star`: `S (star g) = star (S g)`. -/
lemma rown_star_comm {ν β lam : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a K K' ν β) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hS : sphere c r ⊆ nonEig (Canon.L K K' ν β hν1 hν2 ha))
    (hrank : Module.finrank ℂ (LinearMap.range
      (rieszP (Canon.res K K' ν β hν1 hν2 ha) c r : H2 (Canon.a K K' ν β) →ₗ[ℂ] H2 (Canon.a K K' ν β))) = 1)
    (hin : dist (lam : ℂ) c < r)
    (honly : ∀ (u : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ),
      (u : H2 (Canon.a K K' ν β)) ≠ 0 →
      Canon.L K K' ν β hν1 hν2 ha u = μ • (u : H2 (Canon.a K K' ν β)) →
      dist μ c < r → μ = (lam : ℂ))
    {φ : (ouDomain ha).prod (ouDomain ha)} (hφ0 : (φ : H2 (Canon.a K K' ν β)) ≠ 0)
    (hφ : Canon.L K K' ν β hν1 hν2 ha φ = (lam : ℂ) • (φ : H2 (Canon.a K K' ν β)))
    (hP_star : ∀ g : H2 (Canon.a K K' ν β),
      rieszP (Canon.res K K' ν β hν1 hν2 ha) c r (star g) =
        star (rieszP (Canon.res K K' ν β hν1 hν2 ha) c r g)) :
    ∀ g : H2 (Canon.a K K' ν β),
      (-cauchyRes (Canon.res K K' ν β hν1 hν2 ha) c r (lam : ℂ)) (star g) =
        star ((-cauchyRes (Canon.res K K' ν β hν1 hν2 ha) c r (lam : ℂ)) g) := by
  let a := Canon.a K K' ν β
  let L := Canon.L K K' ν β hν1 hν2 ha
  let R := Canon.res K K' ν β hν1 hν2 ha
  let P_proj := rieszP R c r
  let S := -cauchyRes R c r (lam : ℂ)
  obtain ⟨hright, hPS, -, -, huniq, -⟩ :=
    rown_spec_and_unique (res_isResolventOn hν1 hν2 ha) (nonEig_L_isOpen hν1 hν2 ha)
      (res_differentiableOn hν1 hν2 ha) (res_isCompact hν1 hν2 ha) hr hS hrank hin honly hφ0 hφ
  have hstar_norm : ∀ x : H2 a, ‖star x‖ = ‖x‖ := fun x => by
    rw [Prod.norm_def, Prod.norm_def]
    change max ‖star x.1‖ ‖star x.2‖ = max ‖x.1‖ ‖x.2‖
    rw [Lp_norm_star, Lp_norm_star]
  let S' : H2 a →L[ℂ] H2 a :=
    LinearMap.mkContinuous
      { toFun := fun g => star (S (star g))
        map_add' := fun x y => by rw [Prod_Lp_star_add, map_add, Prod_Lp_star_add]
        map_smul' := fun z x => by
          rw [RingHom.id_apply, Prod_Lp_star_smul, map_smul, Prod_Lp_star_smul, starRingEnd_self_apply] }
      ‖S‖ fun g => by
        change ‖star (S (star g))‖ ≤ ‖S‖ * ‖g‖
        rw [hstar_norm, ← hstar_norm g]
        exact S.le_opNorm (star g)
  have hS'_eq : S' = S := by
    refine huniq S' (fun g => ?_) ?_
    · obtain ⟨hD, hT⟩ := hright (star g)
      let w : dom0Submodule ha := dom0StarL ha (dom0OfDom ha ⟨S (star g), hD⟩)
      have hw_val : dom0Incl ha w = S' g := by
        change dom0Incl ha (dom0StarL ha (dom0OfDom ha ⟨S (star g), hD⟩)) = star (S (star g))
        rw [dom0Incl_dom0StarL, dom0Incl_dom0OfDom]
      have hD' : S' g ∈ (ouDomain ha).prod (ouDomain ha) := hw_val ▸ (dom0ToDom ha w).2
      refine ⟨hD', ?_⟩
      have hL_star : L ⟨S' g, hD'⟩ = star (L ⟨S (star g), hD⟩) := by
        have h1 : (⟨S' g, hD'⟩ : (ouDomain ha).prod (ouDomain ha)) = dom0ToDom ha w :=
          Subtype.ext hw_val.symm
        rw [h1, ← Ldom_self hν1 hν2 ha w]
        change Canon.Ldom K K' ν β hν1 hν2 ha β (dom0StarL ha (dom0OfDom ha ⟨S (star g), hD⟩)) = _
        unfold Canon.Ldom
        rw [physOpDom_dom0StarL]
        congr 1
        exact Ldom_self hν1 hν2 ha (dom0OfDom ha ⟨S (star g), hD⟩)
      rw [hL_star]
      have hstar_eq := congrArg star hT
      have hst_sub : star (L ⟨S (star g), hD⟩ - (lam : ℂ) • S (star g)) =
          star (L ⟨S (star g), hD⟩) - (lam : ℂ) • star (S (star g)) := by
        have hadd : L ⟨S (star g), hD⟩ - (lam : ℂ) • S (star g) =
            L ⟨S (star g), hD⟩ + (-(lam : ℂ)) • S (star g) := by
          rw [neg_smul, sub_eq_add_neg]
        rw [hadd, Prod_Lp_star_add, Prod_Lp_star_smul, map_neg, Complex.conj_ofReal,
          neg_smul, ← sub_eq_add_neg]
      have hst_rhs : star (star g - P_proj (star g)) = g - P_proj g := by
        have hadd : star g - P_proj (star g) = star g + (-1 : ℂ) • P_proj (star g) := by
          rw [neg_one_smul, sub_eq_add_neg]
        rw [hadd, Prod_Lp_star_add, Prod_Lp_star_smul, map_neg, map_one, neg_one_smul,
          star_star, hP_star g, star_star, ← sub_eq_add_neg]
      rw [hst_sub, hst_rhs] at hstar_eq
      exact hstar_eq
    · apply ContinuousLinearMap.ext; intro g
      have h1 : P_proj (S (star g)) = 0 := congrArg (fun A : H2 a →L[ℂ] H2 a => A (star g)) hPS
      change P_proj (star (S (star g))) = 0
      rw [hP_star, h1]
      have h0 := Prod_Lp_star_smul (a := a) 0 (0 : H2 a)
      simpa using h0
  intro g
  have h1 := congrArg (fun A : H2 a →L[ℂ] H2 a => star (A g)) hS'_eq
  change star (star (S (star g))) = star (S g) at h1
  rwa [star_star] at h1

end NamedOuterOperators

/-! ### Section 2: Backward Gaussian Flux Derivative Bound and Fixed-Base Outer Tail Embedding -/

section OuterTailEmbed

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 800000 in
/-- **Backward Gaussian flux derivative bound**: if a real `u ∈ ouDomain ha₀` solves
`d u'' - a_t x u' = F(x)` classically on `(0, ∞)` with `(7/8) a₀ ≤ a_t`, `1/2 ≤ d ≤ 1`, and
continuous bounded `|F(x)| ≤ C_F` on `[0, ∞)`, then `|u'(x)| ≤ C_F / (a_t * x)` for every `x > 0`. -/
lemma backward_flux_deriv_le {a₀ a_t d C_F : ℝ} (ha₀ : 0 < a₀) (hat_lo : (7 / 8 : ℝ) * a₀ ≤ a_t)
    (hd1 : 1 / 2 ≤ d) (hd2 : d ≤ 1) (hCF : 0 ≤ C_F)
    (u : ouDomain ha₀) {F : ℝ → ℝ} (hFc : ContinuousOn F (Ici 0))
    (hFb : ∀ x ≥ 0, |F x| ≤ C_F)
    (hode : ∀ x > 0, HasDerivAt (fun t => (ouRepD ha₀ u t).re)
      ((a_t * x * (ouRepD ha₀ u x).re + F x) / d) x) :
    ∀ x > 0, |(ouRepD ha₀ u x).re| ≤ C_F / (a_t * x) := by
  have hd0 : 0 < d := by linarith only [hd1]
  have hat0 : 0 < a_t := by linarith only [ha₀, hat_lo]
  let A : ℝ := a_t / d
  have hA_ge : a_t ≤ A := by
    dsimp only [A]; rw [le_div_iff₀ hd0]; nlinarith only [hat0, hd2]
  have hA0 : 0 < A := lt_of_lt_of_le hat0 hA_ge
  have h2A_pos : 0 < 2 * A - a₀ := by linarith only [ha₀, hat_lo, hA_ge]
  let u' : ℝ → ℝ := fun x => (ouRepD ha₀ u x).re
  let h : ℝ → ℝ := fun x => gw A x * u' x
  let h' : ℝ → ℝ := fun x => gw A x * (F x / d)
  have hu'_c : ContinuousOn u' (Ici 0) :=
    Complex.continuous_re.comp_continuousOn (ouRep_domain ha₀ u).1
  have hgw_c : Continuous (gw A) := by
    unfold gw; fun_prop
  have hgw_d : ∀ x : ℝ, HasDerivAt (gw A) (-(A * x) * gw A x) x := fun x => by
    unfold gw
    have h1 : HasDerivAt (fun t : ℝ => -(A * t ^ 2) / 2) (-(A * x)) x := by
      have hp := (((hasDerivAt_pow 2 x).const_mul A).neg).div_const (2 : ℝ)
      exact hp.congr_deriv (by ring)
    exact (h1.exp).congr_deriv (by ring)
  have hh_d : ∀ x > 0, HasDerivAt h (h' x) x := fun x hx => by
    have hp := (hgw_d x).fun_mul (hode x hx)
    refine hp.congr_deriv ?_
    dsimp only [h', u', A]
    field_simp [hd0.ne']
    ring
  -- `h` is integrable on `Ioi 0` by AM-GM using `(ouRepD_L2 ha₀ u).1`
  have hu'_sq_int : IntegrableOn (fun x => ‖ouRepD ha₀ u x‖ ^ 2 * gw a₀ x) (Ioi (0 : ℝ)) := by
    have hm : Integrable (fun x => ‖ouRepD ha₀ u x‖ ^ 2) (ouMeasure a₀) :=
      (ouRepD_L2 ha₀ u).1.integrable_norm_pow two_ne_zero
    have hm' : IntegrableOn (fun x => ‖ouRepD ha₀ u x‖ ^ 2 *
        (ENNReal.ofReal (ouW a₀ x)).toReal) (Ioi (0 : ℝ)) := by
      unfold ouMeasure at hm
      exact (integrable_withDensity_iff (measurable_ouDensity _)
        (ae_of_all _ fun x => ENNReal.ofReal_lt_top)).mp hm
    refine hm'.congr_fun (fun x _ => ?_) measurableSet_Ioi
    dsimp only; rw [ENNReal.toReal_ofReal (ouW_pos _ x).le, ouW_eq_gw]
  have hgw_tail_int : IntegrableOn (fun x => gw (2 * A - a₀) x) (Ioi (0 : ℝ)) := by
    have hg := (integrable_exp_neg_mul_sq (by positivity : 0 < (2 * A - a₀) / 2)).integrableOn
      (s := Ioi (0 : ℝ))
    exact hg.congr_fun (fun x _ => by simp only [gw]; congr 1; ring) measurableSet_Ioi
  have hh_int : IntegrableOn h (Ioi (0 : ℝ)) := by
    have hdom : IntegrableOn (fun x => (1 / 2 : ℝ) * (‖ouRepD ha₀ u x‖ ^ 2 * gw a₀ x +
        gw (2 * A - a₀) x)) (Ioi (0 : ℝ)) := (hu'_sq_int.add hgw_tail_int).const_mul (1 / 2 : ℝ)
    have hmeas : AEStronglyMeasurable h (volume.restrict (Ioi (0 : ℝ))) :=
      ((hgw_c.continuousOn.mul (hu'_c.mono Ioi_subset_Ici_self))).aestronglyMeasurable
        measurableSet_Ioi
    refine hdom.mono' hmeas ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x _ => ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos A x)]
    have h1 : |u' x| ≤ ‖ouRepD ha₀ u x‖ := Complex.abs_re_le_norm _
    have hgw_fac : gw A x = Real.exp (-(a₀ * x ^ 2 / 4)) * Real.exp (-((2 * A - a₀) * x ^ 2 / 4)) := by
      unfold gw; rw [← Real.exp_add]; congr 1; ring
    have ha2 : (‖ouRepD ha₀ u x‖ * Real.exp (-(a₀ * x ^ 2 / 4))) ^ 2 =
        ‖ouRepD ha₀ u x‖ ^ 2 * gw a₀ x := by
      rw [mul_pow, ← Real.exp_nat_mul]; unfold gw; congr 2; push_cast; ring
    have hb2 : (Real.exp (-((2 * A - a₀) * x ^ 2 / 4))) ^ 2 = gw (2 * A - a₀) x := by
      rw [← Real.exp_nat_mul]; unfold gw; congr 1; push_cast; ring
    have hamgm : (‖ouRepD ha₀ u x‖ * Real.exp (-(a₀ * x ^ 2 / 4))) *
        Real.exp (-((2 * A - a₀) * x ^ 2 / 4)) ≤
        (1 / 2 : ℝ) * ((‖ouRepD ha₀ u x‖ * Real.exp (-(a₀ * x ^ 2 / 4))) ^ 2 +
          (Real.exp (-((2 * A - a₀) * x ^ 2 / 4))) ^ 2) := by
      nlinarith [sq_nonneg (‖ouRepD ha₀ u x‖ * Real.exp (-(a₀ * x ^ 2 / 4)) -
        Real.exp (-((2 * A - a₀) * x ^ 2 / 4)))]
    rw [ha2, hb2] at hamgm
    calc gw A x * |u' x| ≤ gw A x * ‖ouRepD ha₀ u x‖ :=
          mul_le_mul_of_nonneg_left h1 (gw_pos A x).le
      _ = (‖ouRepD ha₀ u x‖ * Real.exp (-(a₀ * x ^ 2 / 4))) *
            Real.exp (-((2 * A - a₀) * x ^ 2 / 4)) := by rw [hgw_fac]; ring
      _ ≤ _ := hamgm
  -- `h'` is integrable on `Ioi 0`
  have hgwA_int : IntegrableOn (gw A) (Ioi (0 : ℝ)) := by
    have hg := (integrable_exp_neg_mul_sq (by positivity : 0 < A / 2)).integrableOn (s := Ioi (0 : ℝ))
    exact hg.congr_fun (fun x _ => by simp only [gw]; congr 1; ring) measurableSet_Ioi
  have hh'_int : IntegrableOn h' (Ioi (0 : ℝ)) := by
    have hmeas : AEStronglyMeasurable h' (volume.restrict (Ioi (0 : ℝ))) :=
      ((hgw_c.continuousOn.mul
        ((hFc.mono Ioi_subset_Ici_self).div_const d))).aestronglyMeasurable measurableSet_Ioi
    refine (hgwA_int.const_mul (C_F / d)).mono' hmeas
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos A x), abs_div, abs_of_pos hd0]
    calc gw A x * (|F x| / d) ≤ gw A x * (C_F / d) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hFb x (mem_Ioi.mp hx).le) hd0.le)
            (gw_pos A x).le
      _ = C_F / d * gw A x := mul_comm _ _
  -- Hence `h → 0` at `∞` and `-h x = ∫_{Ioi x} h'`
  have hh_zero : Tendsto h atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0) hh_d hh'_int hh_int
  intro x hx
  have hftc : ∫ t in Ioi x, h' t = 0 - h x :=
    integral_Ioi_of_hasDerivAt_of_tendsto
      (by
        have hcont : ContinuousOn h (Ici x) :=
          hgw_c.continuousOn.mul (hu'_c.mono fun t ht => hx.le.trans ht)
        exact hcont.continuousWithinAt self_mem_Ici)
      (fun t ht => hh_d t (hx.trans ht))
      (hh'_int.mono_set (Ioi_subset_Ioi hx.le))
      hh_zero
  have hbound : |h x| ≤ (C_F / d) * ∫ t in Ioi x, gw A t := by
    have hneg : |h x| = |∫ t in Ioi x, h' t| := by rw [hftc, zero_sub, abs_neg]
    rw [hneg]
    have hni : |∫ t in Ioi x, h' t| ≤ ∫ t in Ioi x, |h' t| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm h'
    have hh'_abs_int : IntegrableOn (fun t => |h' t|) (Ioi x) volume :=
      (hh'_int.mono_set (Ioi_subset_Ioi hx.le)).norm
    have hgw_mul_int : IntegrableOn (fun t => C_F / d * gw A t) (Ioi x) volume :=
      (hgwA_int.mono_set (Ioi_subset_Ioi hx.le)).const_mul (C_F / d)
    calc |∫ t in Ioi x, h' t|
        ≤ ∫ t in Ioi x, |h' t| := hni
      _ ≤ ∫ t in Ioi x, (C_F / d) * gw A t := by
          refine setIntegral_mono_on hh'_abs_int hgw_mul_int measurableSet_Ioi fun t ht => ?_
          rw [abs_mul, abs_of_pos (gw_pos A t), abs_div, abs_of_pos hd0, mul_comm]
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (hFb t (hx.le.trans (mem_Ioi.mp ht).le)) hd0.le)
            (gw_pos A t).le
      _ = (C_F / d) * ∫ t in Ioi x, gw A t := integral_const_mul _ _
  have hmills := mills_upper_gw hA0 hx
  have hle : gw A x * |u' x| ≤ gw A x * (C_F / (a_t * x)) := by
    calc gw A x * |u' x| = |h x| := by rw [abs_mul, abs_of_pos (gw_pos A x)]
      _ ≤ (C_F / d) * ∫ t in Ioi x, gw A t := hbound
      _ ≤ (C_F / d) * (gw A x / (A * x)) := mul_le_mul_of_nonneg_left hmills (by positivity)
      _ = gw A x * (C_F / (a_t * x)) := by dsimp only [A]; field_simp [hd0.ne', hat0.ne', hx.ne']
  exact le_of_mul_le_mul_left hle (gw_pos A x)

set_option maxHeartbeats 1200000 in
/-- **Actual-tail boundedness and reverse cross-space embedding for fixed-base outer eigenmodes**:
If `V ∈ dom0Submodule ha₀` is a nonzero real eigenvector of `Canon.Ldom ... t` with real eigenvalue
`lam ≥ (3/4) a₀`, where `a₀ ≥ 800`, `(7/8) a₀ ≤ a_t ≤ (9/8) a₀`, `|μ_t| ≤ 1`, and `E_t, F_t`
satisfy the far-field decay bounds on `[R, ∞)` with `R ≥ 4`:
1. `|u(x)|, |v(x)| ≤ max |u R| |v R|` on `[R, ∞)`, and `‖ouRep ha₀ V.i x‖ ≤ C_V * ‖V‖` on `[0, ∞)`
   with `C_V` depending ONLY on `(a₀, R)`.
2. `V` embeds as a nonzero real eigenvector `W ∈ (ouDomain ha_t)²` of `Canon.L ... t` with the SAME
   eigenvalue `lam` and identical continuous representatives `ouRep` on `[0, ∞)`! -/
lemma outer_fixedBase_tail_embed {ν β₀ t lam R : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) (ha_t : 0 < Canon.a K K' ν t)
    (ha800 : 800 ≤ Canon.a K K' ν β₀)
    (hat_lo : (7 / 8 : ℝ) * Canon.a K K' ν β₀ ≤ Canon.a K K' ν t)
    (hlam_lo : (3 / 4 : ℝ) * Canon.a K K' ν β₀ ≤ lam)
    (hmu_bd : |Canon.mu K K' ν t| ≤ 1)
    (hR4 : 4 ≤ R)
    (hprof₀ : IsCanonProf K K' ν β₀ (Canon.prof K K' ν β₀))
    (hprof_t : IsCanonProf K K' ν t (Canon.prof K K' ν t))
    (hE0_val : ∀ ξ : Ici (0 : ℝ), ProfileC1.refEBcf K K' ν β₀ ξ = ProfileC1.refE K K' ν β₀ ξ)
    (hR0_val : ∀ ξ : Ici (0 : ℝ), ProfileC1.refRBcf K K' ν β₀ ξ = ProfileC1.refR K K' ν β₀ ξ)
    (hEt_val : ∀ ξ : Ici (0 : ℝ), ProfileC1.refEBcf K K' ν t ξ = ProfileC1.refE K K' ν t ξ)
    (hRt_val : ∀ ξ : Ici (0 : ℝ), ProfileC1.refRBcf K K' ν t ξ = ProfileC1.refR K K' ν t ξ)
    (hF_nn : ∀ ξ ≥ 0, 0 ≤ ProfileC1.refF K K' ν t ξ)
    (hfar_E : ∀ x ≥ R, ProfileC1.refE K K' ν t x ≤ 1)
    (hfar_EF : ∀ x ≥ R, ProfileC1.refE K K' ν t x * ProfileC1.refF K K' ν t x ≤ 1)
    (V : dom0Submodule ha₀)
    (hV_ne : dom0Incl ha₀ V ≠ 0)
    (hV_star : dom0StarL ha₀ V = V)
    (hV_eig : Canon.Ldom K K' ν β₀ hν1 hν2 ha₀ t V = (lam : ℂ) • dom0Incl ha₀ V) :
    let a₀ := Canon.a K K' ν β₀
    let C_unif : ℝ := 2 * Real.sqrt 2 * (1 + Real.sqrt 2) * Real.exp (a₀ * (R + 1) ^ 2 / 4)
    (∀ x ≥ 0, ‖ouRep ha₀ (dom0Incl ha₀ V).1 x‖ ≤ C_unif * ‖V‖ ∧
      ‖ouRep ha₀ (dom0Incl ha₀ V).2 x‖ ≤ C_unif * ‖V‖) ∧
    (∃ W : (ouDomain ha_t).prod (ouDomain ha_t),
      (W : H2 (Canon.a K K' ν t)) ≠ 0 ∧
      star (W : H2 (Canon.a K K' ν t)) = W ∧
      Canon.L K K' ν t hν1 hν2 ha_t W = (lam : ℂ) • (W : H2 (Canon.a K K' ν t)) ∧
      (∀ x ≥ 0, ouRep ha_t (W : H2 (Canon.a K K' ν t)).1 x =
        ouRep ha₀ (dom0Incl ha₀ V).1 x) ∧
      (∀ x ≥ 0, ouRep ha_t (W : H2 (Canon.a K K' ν t)).2 x =
        ouRep ha₀ (dom0Incl ha₀ V).2 x)) := by
  intro a₀ C_unif
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  let a_t := Canon.a K K' ν t
  let μ_t := Canon.mu K K' ν t
  let V₁ : ouDomain ha₀ := ⟨(dom0Incl ha₀ V).1, (Submodule.mem_prod.mp (dom0ToDom ha₀ V).2).1⟩
  let V₂ : ouDomain ha₀ := ⟨(dom0Incl ha₀ V).2, (Submodule.mem_prod.mp (dom0ToDom ha₀ V).2).2⟩
  have hV_starH : star (dom0Incl ha₀ V) = dom0Incl ha₀ V := by
    rw [← dom0Incl_dom0StarL, hV_star]
  have hstar1 : star (V₁ : Lp ℂ 2 (ouMeasure a₀)) = V₁ := congrArg Prod.fst hV_starH
  have hstar2 : star (V₂ : Lp ℂ 2 (ouMeasure a₀)) = V₂ := congrArg Prod.snd hV_starH
  let u : ℝ → ℝ := fun x => (ouRep ha₀ (V₁ : Lp ℂ 2 (ouMeasure a₀)) x).re
  let u' : ℝ → ℝ := fun x => (ouRepD ha₀ V₁ x).re
  let v : ℝ → ℝ := fun x => (ouRep ha₀ (V₂ : Lp ℂ 2 (ouMeasure a₀)) x).re
  let v' : ℝ → ℝ := fun x => (ouRepD ha₀ V₂ x).re
  have hu_real : ∀ x ≥ 0, ouRep ha₀ (V₁ : Lp ℂ 2 (ouMeasure a₀)) x = (u x : ℂ) :=
    fun x hx => ouRep_eq_re_of_star ha₀ V₁ hstar1 hx
  have hv_real : ∀ x ≥ 0, ouRep ha₀ (V₂ : Lp ℂ 2 (ouMeasure a₀)) x = (v x : ℂ) :=
    fun x hx => ouRep_eq_re_of_star ha₀ V₂ hstar2 hx
  have hu'_real : ∀ x > 0, ouRepD ha₀ V₁ x = (u' x : ℂ) := fun x hx => by
    have h1 := (ouRep_domain ha₀ V₁).2.2.1 x hx
    have h2 : HasDerivAt (fun s => (u s : ℂ)) ((u' x : ℂ)) x :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h1).ofReal_comp
    have hev : ouRep ha₀ (V₁ : Lp ℂ 2 (ouMeasure a₀)) =ᶠ[𝓝 x] fun s => (u s : ℂ) := by
      filter_upwards [isOpen_Ioi.mem_nhds (mem_Ioi.mpr hx)] with s hs
      exact hu_real s (mem_Ioi.mp hs).le
    exact h1.unique (h2.congr_of_eventuallyEq hev)
  have hv'_real : ∀ x > 0, ouRepD ha₀ V₂ x = (v' x : ℂ) := fun x hx => by
    have h1 := (ouRep_domain ha₀ V₂).2.2.1 x hx
    have h2 : HasDerivAt (fun s => (v s : ℂ)) ((v' x : ℂ)) x :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h1).ofReal_comp
    have hev : ouRep ha₀ (V₂ : Lp ℂ 2 (ouMeasure a₀)) =ᶠ[𝓝 x] fun s => (v s : ℂ) := by
      filter_upwards [isOpen_Ioi.mem_nhds (mem_Ioi.mpr hx)] with s hs
      exact hv_real s (mem_Ioi.mp hs).le
    exact h1.unique (h2.congr_of_eventuallyEq hev)
  -- Continuous bounded real profiles `E_b, R_b` on `ℝ` via `refEBcf, refRBcf`
  let ι : ℝ → Ici (0 : ℝ) := fun x => ⟨max x 0, le_max_right x 0⟩
  have hι_c : Continuous ι := (continuous_id.max continuous_const).subtype_mk fun x => le_max_right x 0
  let E_b : ℝ → ℝ := fun x => ProfileC1.refEBcf K K' ν t (ι x)
  let R_b : ℝ → ℝ := fun x => ProfileC1.refRBcf K K' ν t (ι x)
  have hEb_c : Continuous E_b := (ProfileC1.refEBcf K K' ν t).continuous.comp hι_c
  have hRb_c : Continuous R_b := (ProfileC1.refRBcf K K' ν t).continuous.comp hι_c
  have hEb_eq : ∀ x ≥ 0, E_b x = ProfileC1.refE K K' ν t x := fun x hx => by
    simp only [E_b, ι, max_eq_left hx, hEt_val ⟨x, hx⟩]
  have hRb_eq : ∀ x ≥ 0, R_b x = ProfileC1.refR K K' ν t x := fun x hx => by
    simp only [R_b, ι, max_eq_left hx, hRt_val ⟨x, hx⟩]
  have hEb_bd : ∀ x : ℝ, |E_b x| ≤ ‖ProfileC1.refEBcf K K' ν t‖ := fun x =>
    by simpa only [Real.norm_eq_abs] using (ProfileC1.refEBcf K K' ν t).norm_coe_le_norm (ι x)
  have hRb_bd : ∀ x : ℝ, |R_b x| ≤ ‖ProfileC1.refRBcf K K' ν t‖ := fun x =>
    by simpa only [Real.norm_eq_abs] using (ProfileC1.refRBcf K K' ν t).norm_coe_le_norm (ι x)
  -- Extract a.e. equations for `ouGen ha₀ V₁` and `ouGen ha₀ V₂` from `hV_eig`
  let Pr₀ := Canon.prof K K' ν β₀
  have hV_eig_df : driftFamily ha₀ hν1 hν2 Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0)
      (ProfileC1.refA K K' ν) (physMultPert K K' ν β₀ ha₀) t (dom0ToDom ha₀ V) =
      (lam : ℂ) • dom0Incl ha₀ V := by
    rwa [← physOpDom_apply_eq_driftFamily K K' β₀ ha₀ hν1 hν2 Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0) t V]
  let dE1 : Lp ℂ 2 (ouMeasure a₀) :=
    multOfBcf ha₀ (ProfileC1.refEBcf K K' ν t - ProfileC1.refEBcf K K' ν β₀) V₁.1
  let dR2 : Lp ℂ 2 (ouMeasure a₀) :=
    multOfBcf ha₀ (ProfileC1.refRBcf K K' ν t - ProfileC1.refRBcf K K' ν β₀) V₂.1
  have hM_comp : physMultPert K K' ν β₀ ha₀ t (dom0Incl ha₀ V) =
      ((((μ_t - Canon.mu K K' ν β₀ : ℝ) : ℂ) • V₁.1 - dE1 + ((-ν : ℝ) : ℂ) • dR2),
       (((ν⁻¹ : ℝ) : ℂ) • dE1 + dR2)) := by
    unfold physMultPert; rw [block2x2L_apply]; rfl
  have h1_lp : (ν : ℂ) • ouGen ha₀ V₁ =
      (((a_t - ν * a₀ : ℝ) : ℂ) • dilOp ha₀ V₁) +
      ((lam : ℂ) • V₁.1 - Pr₀.Vm.op V₁.1 - Pr₀.Bm.op V₂.1 -
        (((μ_t - Canon.mu K K' ν β₀ : ℝ) : ℂ) • V₁.1 - dE1 + ((-ν : ℝ) : ℂ) • dR2)) := by
    have hfst := congrArg Prod.fst hV_eig_df
    simp only [driftFamily, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, Submodule.subtype_apply, ContinuousLinearMap.coe_coe,
      coupledLin, coupledOp, blockOp, couplingOp_apply, dilProd, LinearMap.coe_mk, AddHom.coe_mk,
      Prod.fst_add, Prod.fst_sub, Prod.smul_fst] at hfst
    have hV1_eq : (⟨((dom0ToDom ha₀ V : (ouDomain ha₀).prod (ouDomain ha₀)) : H2 a₀).1,
        (Submodule.mem_prod.mp (dom0ToDom ha₀ V).2).1⟩ : ouDomain ha₀) = V₁ := Subtype.ext rfl
    have hM1 : ((physMultPert K K' ν β₀ ha₀ t) (dom0ToDom ha₀ V : H2 a₀)).1 =
        (((μ_t - Canon.mu K K' ν β₀ : ℝ) : ℂ) • V₁.1 - dE1 + ((-ν : ℝ) : ℂ) • dR2) :=
      congrArg Prod.fst hM_comp
    rw [hM1, hV1_eq, commonOp_eq_dil ha₀ hν1 hν2 Pr₀.Vm.meas Pr₀.Vm.K0 Pr₀.Vm.bound V₁] at hfst
    have hVm_op : mulOp Pr₀.Vm.f Pr₀.Vm.meas Pr₀.Vm.K0 Pr₀.Vm.bound V₁.1 = Pr₀.Vm.op V₁.1 := rfl
    rw [hVm_op] at hfst
    have hdil_comb : (((1 - ν) * a₀ : ℝ) : ℂ) • dilOp ha₀ V₁ +
        (((a_t - a₀ : ℝ) : ℂ) • dilOp ha₀ V₁) =
        (((a_t - ν * a₀ : ℝ) : ℂ) • dilOp ha₀ V₁) := by
      rw [← add_smul]; congr 1; push_cast; ring
    have hsol : (ν : ℂ) • ouGen ha₀ V₁ =
        (((1 - ν) * a₀ : ℝ) : ℂ) • dilOp ha₀ V₁ + (((a_t - a₀ : ℝ) : ℂ) • dilOp ha₀ V₁) +
        ((lam : ℂ) • V₁.1 - Pr₀.Vm.op V₁.1 - Pr₀.Bm.op V₂.1 -
          (((μ_t - Canon.mu K K' ν β₀ : ℝ) : ℂ) • V₁.1 - dE1 + ((-ν : ℝ) : ℂ) • dR2)) := by
      change (ν : ℂ) • ouGen ha₀ V₁ =
        (((1 - ν) * Canon.a K K' ν β₀ : ℝ) : ℂ) • dilOp ha₀ V₁ +
          (((ProfileC1.refA K K' ν t - Canon.a K K' ν β₀ : ℝ) : ℂ) • dilOp ha₀ V₁) +
          ((lam : ℂ) • ((dom0Incl ha₀ V).1) - Pr₀.Vm.op V₁.1 - Pr₀.Bm.op ((dom0ToDom ha₀ V : H2 a₀).2) -
            (((μ_t - Canon.mu K K' ν β₀ : ℝ) : ℂ) • V₁.1 - dE1 + ((-ν : ℝ) : ℂ) • dR2))
      rw [← hfst]; abel
    rw [hdil_comb] at hsol; exact hsol
  have h2_lp : ouGen ha₀ V₂ =
      (((a_t - a₀ : ℝ) : ℂ) • dilOp ha₀ V₂) +
      ((lam : ℂ) • V₂.1 - (Pr₀.Cm hν0).op V₁.1 - (Pr₀.Rm hν0).op V₂.1 -
        (((ν⁻¹ : ℝ) : ℂ) • dE1 + dR2)) := by
    have hsnd := congrArg Prod.snd hV_eig_df
    simp only [driftFamily, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, Submodule.subtype_apply, ContinuousLinearMap.coe_coe,
      coupledLin, coupledOp, blockOp, couplingOp_apply, dilProd, LinearMap.coe_mk, AddHom.coe_mk,
      Prod.snd_add, Prod.snd_sub, Prod.smul_snd] at hsnd
    have hV2_eq : (⟨((dom0ToDom ha₀ V : (ouDomain ha₀).prod (ouDomain ha₀)) : H2 a₀).2,
        (Submodule.mem_prod.mp (dom0ToDom ha₀ V).2).2⟩ : ouDomain ha₀) = V₂ := Subtype.ext rfl
    have hM2 : ((physMultPert K K' ν β₀ ha₀ t) (dom0ToDom ha₀ V : H2 a₀)).2 =
        (((ν⁻¹ : ℝ) : ℂ) • dE1 + dR2) := congrArg Prod.snd hM_comp
    rw [hM2, hV2_eq] at hsnd
    change ouGen ha₀ V₂ =
      (((ProfileC1.refA K K' ν t - Canon.a K K' ν β₀ : ℝ) : ℂ) • dilOp ha₀ V₂) +
      ((lam : ℂ) • ((dom0Incl ha₀ V).2) - (Pr₀.Cm hν0).op ((dom0ToDom ha₀ V : H2 a₀).1) -
        (Pr₀.Rm hν0).op ((dom0ToDom ha₀ V : H2 a₀).2) - (((ν⁻¹ : ℝ) : ℂ) • dE1 + dR2))
    rw [← hsnd]; abel
  -- Pointwise classical second derivatives via `ouGen_classical ha₀`
  let g1 : ℝ → ℂ := fun x =>
    ((ν⁻¹ : ℝ) : ℂ) * ((((a_t - ν * a₀ : ℝ) : ℂ) * ((x : ℂ) * ouRepD ha₀ V₁ x)) +
      (((lam - μ_t + E_b x : ℝ) : ℂ) * ouRep ha₀ V₁.1 x + ((ν * R_b x : ℝ) : ℂ) * ouRep ha₀ V₂.1 x))
  let g2 : ℝ → ℂ := fun x =>
    (((a_t - a₀ : ℝ) : ℂ) * ((x : ℂ) * ouRepD ha₀ V₂ x)) +
      (((lam - R_b x : ℝ) : ℂ) * ouRep ha₀ V₂.1 x - ((ν⁻¹ * E_b x : ℝ) : ℂ) * ouRep ha₀ V₁.1 x)
  have hfm1 : V₁.1 ∈ formDomain ha₀ := mem_formDomain_of_ouDomain ha₀ V₁
  have hfm2 : V₂.1 ∈ formDomain ha₀ := mem_formDomain_of_ouDomain ha₀ V₂
  have hg1_c : ContinuousOn g1 (Ici 0) :=
    continuousOn_const.mul ((((continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.mul
      (ouRep_domain ha₀ V₁).1))).add
      (((Complex.continuous_ofReal.comp ((continuous_const.add hEb_c))).continuousOn.mul
        (ouRep_spec ha₀ hfm1).1).add
        ((Complex.continuous_ofReal.comp (continuous_const.mul hRb_c)).continuousOn.mul
          (ouRep_spec ha₀ hfm2).1))))
  have hg2_c : ContinuousOn g2 (Ici 0) :=
    ((continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.mul (ouRep_domain ha₀ V₂).1))).add
      (((Complex.continuous_ofReal.comp (continuous_const.sub hRb_c)).continuousOn.mul
        (ouRep_spec ha₀ hfm2).1).sub
        ((Complex.continuous_ofReal.comp (continuous_const.mul hEb_c)).continuousOn.mul
          (ouRep_spec ha₀ hfm1).1))
  have h1_ae : (ouGen ha₀ V₁ : ℝ → ℂ) =ᵐ[ouMeasure a₀] g1 := by
    have hnu_inv : ouGen ha₀ V₁ = ((ν⁻¹ : ℝ) : ℂ) • ((ν : ℂ) • ouGen ha₀ V₁) := by
      rw [smul_smul, Complex.ofReal_inv, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hν0.ne'), one_smul]
    rw [hnu_inv, h1_lp]
    have hA_ae := Lp.coeFn_smul ((ν⁻¹ : ℝ) : ℂ)
      ((((a_t - ν * a₀ : ℝ) : ℂ) • dilOp ha₀ V₁) +
        ((lam : ℂ) • V₁.1 - Pr₀.Vm.op V₁.1 - Pr₀.Bm.op V₂.1 -
          (((μ_t - Canon.mu K K' ν β₀ : ℝ) : ℂ) • V₁.1 - dE1 + ((-ν : ℝ) : ℂ) • dR2)))
    filter_upwards [hA_ae,
      Lp.coeFn_add (((a_t - ν * a₀ : ℝ) : ℂ) • dilOp ha₀ V₁)
        ((lam : ℂ) • V₁.1 - Pr₀.Vm.op V₁.1 - Pr₀.Bm.op V₂.1 -
          (((μ_t - Canon.mu K K' ν β₀ : ℝ) : ℂ) • V₁.1 - dE1 + ((-ν : ℝ) : ℂ) • dR2)),
      Lp.coeFn_smul ((a_t - ν * a₀ : ℝ) : ℂ) (dilOp ha₀ V₁),
      Lp.coeFn_sub ((lam : ℂ) • V₁.1 - Pr₀.Vm.op V₁.1 - Pr₀.Bm.op V₂.1)
        (((μ_t - Canon.mu K K' ν β₀ : ℝ) : ℂ) • V₁.1 - dE1 + ((-ν : ℝ) : ℂ) • dR2),
      Lp.coeFn_sub ((lam : ℂ) • V₁.1 - Pr₀.Vm.op V₁.1) (Pr₀.Bm.op V₂.1),
      Lp.coeFn_sub ((lam : ℂ) • V₁.1) (Pr₀.Vm.op V₁.1),
      Lp.coeFn_smul (lam : ℂ) V₁.1,
      Lp.coeFn_add (((μ_t - Canon.mu K K' ν β₀ : ℝ) : ℂ) • V₁.1 - dE1) (((-ν : ℝ) : ℂ) • dR2),
      Lp.coeFn_sub (((μ_t - Canon.mu K K' ν β₀ : ℝ) : ℂ) • V₁.1) dE1,
      Lp.coeFn_smul ((μ_t - Canon.mu K K' ν β₀ : ℝ) : ℂ) V₁.1,
      Lp.coeFn_smul ((-ν : ℝ) : ℂ) dR2,
      dilOp_ae ha₀ V₁, Pr₀.Vm.op_ae V₁.1, Pr₀.Bm.op_ae V₂.1,
      multOfBcf_ae ha₀ (ProfileC1.refEBcf K K' ν t - ProfileC1.refEBcf K K' ν β₀) V₁.1,
      multOfBcf_ae ha₀ (ProfileC1.refRBcf K K' ν t - ProfileC1.refRBcf K K' ν β₀) V₂.1,
      (ouRep_spec ha₀ hfm1).2.1, (ouRep_spec ha₀ hfm2).2.1,
      ae_ouMeasure_of_pos (b := a₀) fun x hx => hx] with x
      hsm hadd hsmD hsub1 hsub2 hsub3 hsmL haddM hsubM hsmMu hsmR hdil hVm hBm hdE hdR hu1 hu2 hpos
    rw [hsm, Pi.smul_apply, hadd, Pi.add_apply, hsmD, Pi.smul_apply, hsub1, Pi.sub_apply,
      hsub2, Pi.sub_apply, hsub3, Pi.sub_apply, hsmL, Pi.smul_apply, haddM, Pi.add_apply,
      hsubM, Pi.sub_apply, hsmMu, Pi.smul_apply, hsmR, Pi.smul_apply, hdil, hVm, hBm,
      hdE, hdR, hu1, hu2]
    simp only [smul_eq_mul, FunLike.coe_sub, Pi.sub_apply, max_eq_left hpos.le]
    have hVmf : Pr₀.Vm.f x = Canon.mu K K' ν β₀ - ProfileC1.refE K K' ν β₀ x := by
      change Pr₀.μ - Pr₀.E x = _
      rw [hprof₀.1, hprof₀.2.1]; unfold profE ProfileC1.refE ProfileC1.refW; rw [max_eq_left hpos.le]
    have hBmf : Pr₀.Bm.f x = -(ν * ProfileC1.refR K K' ν β₀ x) := by
      change -(Pr₀.F x) = _
      rw [congrFun hprof₀.2.2 x]; simp only [profE, ProfileC1.refR, ProfileC1.refW, ProfileC1.refF]
      rw [max_eq_left hpos.le]; field_simp [hν0.ne']
    have hE0' : ProfileC1.refEBcf K K' ν β₀ ⟨x, hpos.le⟩ = ProfileC1.refE K K' ν β₀ x :=
      hE0_val ⟨x, hpos.le⟩
    have hR0' : ProfileC1.refRBcf K K' ν β₀ ⟨x, hpos.le⟩ = ProfileC1.refR K K' ν β₀ x :=
      hR0_val ⟨x, hpos.le⟩
    have hEt' : ProfileC1.refEBcf K K' ν t ⟨x, hpos.le⟩ = E_b x := by
      simp only [E_b, ι, max_eq_left hpos.le]
    have hRt' : ProfileC1.refRBcf K K' ν t ⟨x, hpos.le⟩ = R_b x := by
      simp only [R_b, ι, max_eq_left hpos.le]
    rw [hVmf, hBmf, hE0', hR0', hEt', hRt']
    dsimp only [g1]; push_cast; ring
  have h2_ae : (ouGen ha₀ V₂ : ℝ → ℂ) =ᵐ[ouMeasure a₀] g2 := by
    rw [h2_lp]
    filter_upwards [
      Lp.coeFn_add (((a_t - a₀ : ℝ) : ℂ) • dilOp ha₀ V₂)
        ((lam : ℂ) • V₂.1 - (Pr₀.Cm hν0).op V₁.1 - (Pr₀.Rm hν0).op V₂.1 -
          (((ν⁻¹ : ℝ) : ℂ) • dE1 + dR2)),
      Lp.coeFn_smul ((a_t - a₀ : ℝ) : ℂ) (dilOp ha₀ V₂),
      Lp.coeFn_sub ((lam : ℂ) • V₂.1 - (Pr₀.Cm hν0).op V₁.1 - (Pr₀.Rm hν0).op V₂.1)
        (((ν⁻¹ : ℝ) : ℂ) • dE1 + dR2),
      Lp.coeFn_sub ((lam : ℂ) • V₂.1 - (Pr₀.Cm hν0).op V₁.1) ((Pr₀.Rm hν0).op V₂.1),
      Lp.coeFn_sub ((lam : ℂ) • V₂.1) ((Pr₀.Cm hν0).op V₁.1),
      Lp.coeFn_smul (lam : ℂ) V₂.1,
      Lp.coeFn_add (((ν⁻¹ : ℝ) : ℂ) • dE1) dR2,
      Lp.coeFn_smul ((ν⁻¹ : ℝ) : ℂ) dE1,
      dilOp_ae ha₀ V₂, (Pr₀.Cm hν0).op_ae V₁.1, (Pr₀.Rm hν0).op_ae V₂.1,
      multOfBcf_ae ha₀ (ProfileC1.refEBcf K K' ν t - ProfileC1.refEBcf K K' ν β₀) V₁.1,
      multOfBcf_ae ha₀ (ProfileC1.refRBcf K K' ν t - ProfileC1.refRBcf K K' ν β₀) V₂.1,
      (ouRep_spec ha₀ hfm1).2.1, (ouRep_spec ha₀ hfm2).2.1,
      ae_ouMeasure_of_pos (b := a₀) fun x hx => hx] with x
      hadd hsmD hsub1 hsub2 hsub3 hsmL haddM hsmE hdil hCm hRm hdE hdR hu1 hu2 hpos
    rw [hadd, Pi.add_apply, hsmD, Pi.smul_apply, hsub1, Pi.sub_apply, hsub2, Pi.sub_apply,
      hsub3, Pi.sub_apply, hsmL, Pi.smul_apply, haddM, Pi.add_apply, hsmE, Pi.smul_apply,
      hdil, hCm, hRm, hdE, hdR, hu1, hu2]
    simp only [smul_eq_mul, FunLike.coe_sub, Pi.sub_apply, max_eq_left hpos.le]
    have hCmf : (Pr₀.Cm hν0).f x = ν⁻¹ * ProfileC1.refE K K' ν β₀ x := by
      change ν⁻¹ * Pr₀.E x = _
      rw [hprof₀.1]; unfold profE ProfileC1.refE ProfileC1.refW; rw [max_eq_left hpos.le]
    have hRmf : (Pr₀.Rm hν0).f x = ProfileC1.refR K K' ν β₀ x := by
      change ν⁻¹ * Pr₀.F x = _
      rw [congrFun hprof₀.2.2 x]; simp only [profE, ProfileC1.refR, ProfileC1.refW, ProfileC1.refF]
      rw [max_eq_left hpos.le]; field_simp [hν0.ne']
    have hE0' : ProfileC1.refEBcf K K' ν β₀ ⟨x, hpos.le⟩ = ProfileC1.refE K K' ν β₀ x :=
      hE0_val ⟨x, hpos.le⟩
    have hR0' : ProfileC1.refRBcf K K' ν β₀ ⟨x, hpos.le⟩ = ProfileC1.refR K K' ν β₀ x :=
      hR0_val ⟨x, hpos.le⟩
    have hEt' : ProfileC1.refEBcf K K' ν t ⟨x, hpos.le⟩ = E_b x := by
      simp only [E_b, ι, max_eq_left hpos.le]
    have hRt' : ProfileC1.refRBcf K K' ν t ⟨x, hpos.le⟩ = R_b x := by
      simp only [R_b, ι, max_eq_left hpos.le]
    rw [hCmf, hRmf, hE0', hR0', hEt', hRt']
    dsimp only [g2]; push_cast; ring
  -- Real classical ODEs on `(0, ∞)`
  let u'' : ℝ → ℝ := fun x =>
    (a_t * x * u' x + ((lam - μ_t + E_b x) * u x + (ν * R_b x) * v x)) / ν
  let v'' : ℝ → ℝ := fun x =>
    a_t * x * v' x + ((lam - R_b x) * v x - (ν⁻¹ * E_b x) * u x)
  have hu_d1 : ∀ x > 0, HasDerivAt u (u' x) x := fun x hx =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x ((ouRep_domain ha₀ V₁).2.2.1 x hx)
  have hv_d1 : ∀ x > 0, HasDerivAt v (v' x) x := fun x hx =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x ((ouRep_domain ha₀ V₂).2.2.1 x hx)
  have hu_d2 : ∀ x > 0, HasDerivAt u' (u'' x) x := fun x hx => by
    have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (ouGen_classical ha₀ V₁ hg1_c h1_ae hx)
    refine hd.congr_deriv ?_
    change ((((a₀ * x : ℝ) : ℂ) * ouRepD ha₀ V₁ x + g1 x)).re = u'' x
    dsimp only [g1, u'']
    rw [hu_real x hx.le, hv_real x hx.le, hu'_real x hx]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, mul_zero, sub_zero]
    field_simp [hν0.ne']; ring
  have hv_d2 : ∀ x > 0, HasDerivAt v' (v'' x) x := fun x hx => by
    have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (ouGen_classical ha₀ V₂ hg2_c h2_ae hx)
    refine hd.congr_deriv ?_
    change ((((a₀ * x : ℝ) : ℂ) * ouRepD ha₀ V₂ x + g2 x)).re = v'' x
    dsimp only [g2, v'']
    rw [hu_real x hx.le, hv_real x hx.le, hv'_real x hx]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, mul_zero, sub_zero]
    ring
  -- Tail boundedness on `[R, ∞)` via `OuterClassical.outer_bounded` with `g = expSq (3 * a₀ / 8)`
  have hu_c0 : ContinuousOn u (Ici 0) := Complex.continuous_re.comp_continuousOn (ouRep_spec ha₀ hfm1).1
  have hv_c0 : ContinuousOn v (Ici 0) := Complex.continuous_re.comp_continuousOn (ouRep_spec ha₀ hfm2).1
  have hint_a0 : IntegrableOn (fun x : ℝ => (u x ^ 2 + v x ^ 2) * Real.exp (-(a₀ * x ^ 2 / 2)))
      (Ici 0) volume := by
    have hcomp : ∀ (w : ouDomain ha₀),
        IntegrableOn (fun x : ℝ => ‖ouRep ha₀ w.1 x‖ ^ 2 * Real.exp (-(a₀ * x ^ 2 / 2)))
          (Ici 0) volume := fun w => by
      have hm := (Lp.memLp w.1).integrable_norm_pow two_ne_zero
      have hm' : Integrable (fun x => ‖ouRep ha₀ w.1 x‖ ^ 2) (ouMeasure a₀) :=
        hm.congr (by filter_upwards [(ouRep_spec ha₀ (mem_formDomain_of_ouDomain ha₀ w)).2.1] with x hx; rw [hx])
      have hm'' : IntegrableOn (fun x => ‖ouRep ha₀ w.1 x‖ ^ 2 *
          (ENNReal.ofReal (ouW a₀ x)).toReal) (Ioi 0) volume := by
        unfold ouMeasure at hm'
        exact (integrable_withDensity_iff (measurable_ouDensity _)
          (ae_of_all _ fun x => ENNReal.ofReal_lt_top)).mp hm'
      have hIoi_eq : IntegrableOn (fun x => ‖ouRep ha₀ w.1 x‖ ^ 2 * Real.exp (-(a₀ * x ^ 2 / 2)))
          (Ioi 0) volume := by
        refine hm''.congr_fun (fun x _ => ?_) measurableSet_Ioi
        dsimp only; rw [ENNReal.toReal_ofReal (ouW_pos _ x).le]; unfold ouW; congr 1
      exact hIoi_eq.congr_set_ae Ioi_ae_eq_Ici.symm
    refine ((hcomp V₁).add (hcomp V₂)).congr_fun (fun x hx => ?_) measurableSet_Ici
    show ‖ouRep ha₀ V₁.1 x‖ ^ 2 * Real.exp (-(a₀ * x ^ 2 / 2)) +
        ‖ouRep ha₀ V₂.1 x‖ ^ 2 * Real.exp (-(a₀ * x ^ 2 / 2)) = _
    rw [hu_real x hx, hv_real x hx, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]; ring
  obtain ⟨Rn, hRn_top, hRn_lim⟩ := outer_endpoint_sequence ha₀ hu_c0 hv_c0 hint_a0
  let g : ℝ → ℝ := expSq (3 * a₀ / 8)
  have hg1 : ∀ x ∈ Ioi (0 : ℝ), DifferentiableAt ℝ g x := fun x _ => by
    unfold g expSq; exact (((differentiableAt_id.pow 2).const_mul (3 * a₀ / 8)).exp)
  have hdg : deriv g = fun x => (3 * a₀ / 4 * x) * g x := by
    ext x
    have h1 : HasDerivAt g (g x * (3 * a₀ / 8 * (2 * x))) x := by
      unfold g expSq
      exact (((hasDerivAt_pow 2 x).const_mul (3 * a₀ / 8)).exp).congr_deriv (by norm_num)
    rw [h1.deriv]; ring
  have hg2 : ∀ x ∈ Ioi R, DifferentiableAt ℝ (deriv g) x := fun x hx => by
    rw [hdg]
    have hx0 : x ∈ Ioi (0 : ℝ) := mem_Ioi.mpr (by linarith only [hR4, mem_Ioi.mp hx])
    exact ((differentiableAt_id.const_mul (3 * a₀ / 4)).mul (hg1 x hx0))
  have hddg : ∀ x, deriv (deriv g) x = ((3 * a₀ / 4) + (3 * a₀ / 4 * x) ^ 2) * g x := fun x => by
    rw [hdg]
    have h1 : HasDerivAt (fun s : ℝ => 3 * a₀ / 4 * s) (3 * a₀ / 4) x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul (3 * a₀ / 4)
    have h2 : HasDerivAt g (3 * a₀ / 4 * x * g x) x := by
      unfold g expSq
      exact (((hasDerivAt_pow 2 x).const_mul (3 * a₀ / 8)).exp).congr_deriv (by norm_num; ring)
    rw [(h1.fun_mul h2).deriv]; ring
  have hbar_le : ∀ d : ℝ, 1 / 2 ≤ d → d ≤ 1 → ∀ x ∈ Ioi R,
      d * deriv (deriv g) x - a_t * x * deriv g x ≤ 0 := fun d hd1 hd2 x hx => by
    have hxR : R < x := mem_Ioi.mp hx
    have hx4 : (16 : ℝ) ≤ x ^ 2 := by nlinarith only [hR4, hxR]
    have hgx : 0 < g x := Real.exp_pos _
    rw [hddg x, hdg]
    have hrew : d * ((3 * a₀ / 4 + (3 * a₀ / 4 * x) ^ 2) * g x) - a_t * x * (3 * a₀ / 4 * x * g x) =
        (3 * d * a₀ / 4 - (3 * a_t * a₀ / 4 - 9 * d * a₀ ^ 2 / 16) * x ^ 2) * g x := by ring
    rw [hrew]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ hgx.le
    have hcoef : (3 / 32 : ℝ) * a₀ ^ 2 ≤ 3 * a_t * a₀ / 4 - 9 * d * a₀ ^ 2 / 16 := by
      nlinarith only [hat_lo, hd2, ha800]
    have hterm : (3 / 2 : ℝ) * a₀ ^ 2 ≤ (3 * a_t * a₀ / 4 - 9 * d * a₀ ^ 2 / 16) * x ^ 2 := by
      nlinarith only [hcoef, hx4, ha800]
    nlinarith only [hterm, hd2, ha800]
  have hR_ge0 : (0 : ℝ) ≤ R := by linarith only [hR4]
  have hrow_far : ∀ x ∈ Ioi R,
      0 ≤ E_b x ∧ E_b x ≤ 1 ∧ 0 ≤ ν * R_b x ∧ ν * R_b x ≤ 1 ∧ 0 ≤ R_b x ∧ R_b x ≤ 2 := fun x hx => by
    have hxR : R ≤ x := (mem_Ioi.mp hx).le
    have hx0 : 0 ≤ x := hR_ge0.trans hxR
    rw [hEb_eq x hx0, hRb_eq x hx0]
    have hE0 : 0 ≤ ProfileC1.refE K K' ν t x := (Real.exp_pos _).le
    have hE1 : ProfileC1.refE K K' ν t x ≤ 1 := hfar_E x hxR
    have hEF1 : ProfileC1.refE K K' ν t x * ProfileC1.refF K K' ν t x ≤ 1 := hfar_EF x hxR
    have hR_eq : ν * ProfileC1.refR K K' ν t x = ProfileC1.refE K K' ν t x * ProfileC1.refF K K' ν t x := by
      unfold ProfileC1.refR ProfileC1.refE; field_simp [hν0.ne']
    have hR0 : 0 ≤ ProfileC1.refR K K' ν t x := by
      unfold ProfileC1.refR; exact mul_nonneg (mul_nonneg (by positivity) hE0) (hF_nn x hx0)
    have hR2 : ProfileC1.refR K K' ν t x ≤ 2 := by
      have : (1 / 2 : ℝ) * ProfileC1.refR K K' ν t x ≤ ν * ProfileC1.refR K K' ν t x :=
        mul_le_mul_of_nonneg_right hν1 hR0
      linarith only [this, hR_eq, hEF1]
    exact ⟨hE0, hE1, by rw [hR_eq]; exact mul_nonneg hE0 (hF_nn x hx0), by rw [hR_eq]; exact hEF1, hR0, hR2⟩
  let A_tail : ℝ := max |u R| |v R|
  have htail_bdd : ∀ x, R ≤ x → |u x| ≤ A_tail ∧ |v x| ≤ A_tail := by
    refine outer_bounded (R := R) (A := A_tail) (y₁ := u) (y₂ := v)
      (b₁ := fun x => -(a_t * x) / ν) (b₂ := fun x => -(a_t * x))
      (c₁ := fun x => (lam - μ_t + E_b x) / ν) (c₂ := fun x => lam - R_b x)
      (e₁ := fun x => -(ν * R_b x) / ν) (e₂ := fun x => ν⁻¹ * E_b x)
      (d₁ := fun x => |ν * R_b x| / ν) (d₂ := fun x => |ν⁻¹ * E_b x|)
      (g := g) (U := Ioi (0 : ℝ)) (le_trans (abs_nonneg _) (le_max_left _ _)) isOpen_Ioi
      (fun x hx => mem_Ioi.mpr (lt_of_lt_of_le (show (0 : ℝ) < R by linarith only [hR4]) hx))
      (fun x hx => (hu_d1 x (mem_Ioi.mp hx)).differentiableAt)
      (fun x hx => by
        have hx0 : 0 < x := lt_of_lt_of_le (show (0 : ℝ) < R by linarith only [hR4]) (mem_Ioi.mp hx).le
        have heq : deriv u =ᶠ[𝓝 x] u' := by
          filter_upwards [isOpen_Ioi.mem_nhds (mem_Ioi.mpr hx0)] with s hs
          exact (hu_d1 s (mem_Ioi.mp hs)).deriv
        exact (hu_d2 x hx0).differentiableAt.congr_of_eventuallyEq heq)
      (fun x hx => (hv_d1 x (mem_Ioi.mp hx)).differentiableAt)
      (fun x hx => by
        have hx0 : 0 < x := lt_of_lt_of_le (show (0 : ℝ) < R by linarith only [hR4]) (mem_Ioi.mp hx).le
        have heq : deriv v =ᶠ[𝓝 x] v' := by
          filter_upwards [isOpen_Ioi.mem_nhds (mem_Ioi.mpr hx0)] with s hs
          exact (hv_d1 s (mem_Ioi.mp hs)).deriv
        exact (hv_d2 x hx0).differentiableAt.congr_of_eventuallyEq heq)
      hg1 hg2 ?_ ?_ ?_ ?_ ?_ ?_ (fun x _ => Real.exp_pos _) ?_ ?_
      (le_max_left _ _) (le_max_right _ _) hRn_top hRn_lim
    · intro x hx
      have hx0 : 0 < x := lt_of_lt_of_le (show (0 : ℝ) < R by linarith only [hR4]) (mem_Ioi.mp hx).le
      have hd1 : deriv u x = u' x := (hu_d1 x hx0).deriv
      have heq : deriv u =ᶠ[𝓝 x] u' := by
        filter_upwards [isOpen_Ioi.mem_nhds (mem_Ioi.mpr hx0)] with s hs; exact (hu_d1 s (mem_Ioi.mp hs)).deriv
      have hd2 : deriv (deriv u) x = u'' x := ((hu_d2 x hx0).congr_of_eventuallyEq heq).deriv
      rw [hd1, hd2]; dsimp only [u'']; field_simp [hν0.ne']; ring
    · intro x hx
      have hx0 : 0 < x := lt_of_lt_of_le (show (0 : ℝ) < R by linarith only [hR4]) (mem_Ioi.mp hx).le
      have hd1 : deriv v x = v' x := (hv_d1 x hx0).deriv
      have heq : deriv v =ᶠ[𝓝 x] v' := by
        filter_upwards [isOpen_Ioi.mem_nhds (mem_Ioi.mpr hx0)] with s hs; exact (hv_d1 s (mem_Ioi.mp hs)).deriv
      have hd2 : deriv (deriv v) x = v'' x := ((hv_d2 x hx0).congr_of_eventuallyEq heq).deriv
      rw [hd1, hd2]; dsimp only [v'']; ring
    · intro x _; rw [abs_div, abs_neg, abs_of_pos hν0]
    · intro x _; exact le_rfl
    · intro x hx
      obtain ⟨hE0, _, hR0, hR1, _, _⟩ := hrow_far x hx
      rw [div_lt_div_iff_of_pos_right hν0, abs_of_nonneg hR0]
      linarith only [hlam_lo, ha800, (abs_le.mp hmu_bd).2, hE0, hR1]
    · intro x hx
      obtain ⟨hE0, hE1, _, _, _, hR2⟩ := hrow_far x hx
      rw [abs_of_nonneg (mul_nonneg (inv_pos.mpr hν0).le hE0)]
      have hnuE : ν⁻¹ * E_b x ≤ 2 := by
        have h1 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith only [hν1]
        nlinarith only [h1, hE0, hE1]
      linarith only [hlam_lo, ha800, hR2, hnuE]
    · intro x hx
      obtain ⟨hE0, _, hR0, hR1, _, _⟩ := hrow_far x hx
      have hb := hbar_le ν hν1 hν2 x hx
      have h1 : deriv (deriv g) x + -(a_t * x) / ν * deriv g x ≤ 0 := by
        have := div_nonpos_of_nonpos_of_nonneg hb hν0.le
        have e : (ν * deriv (deriv g) x - a_t * x * deriv g x) / ν =
            deriv (deriv g) x + -(a_t * x) / ν * deriv g x := by field_simp [hν0.ne']; ring
        linarith only [this, e]
      have h2 : (|ν * R_b x| / ν - (lam - μ_t + E_b x) / ν) * g x ≤ 0 := by
        refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
        rw [← sub_div, abs_of_nonneg hR0]
        exact div_nonpos_of_nonpos_of_nonneg
          (by linarith only [hlam_lo, ha800, (abs_le.mp hmu_bd).2, hE0, hR1]) hν0.le
      linarith only [h1, h2]
    · intro x hx
      obtain ⟨hE0, hE1, _, _, _, hR2⟩ := hrow_far x hx
      have hb := hbar_le 1 (by norm_num) le_rfl x hx
      have hnuE : ν⁻¹ * E_b x ≤ 2 := by
        have h1 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith only [hν1]
        nlinarith only [h1, hE0, hE1]
      have h2 : (|ν⁻¹ * E_b x| - (lam - R_b x)) * g x ≤ 0 := by
        refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
        rw [abs_of_nonneg (mul_nonneg (inv_pos.mpr hν0).le hE0)]
        linarith only [hlam_lo, ha800, hR2, hnuE]
      linarith only [hb, h2]
  -- Uniform bound on `[0, R]` via `norm_ouRep_le ha₀` and `formNormSq_le_graph_sq ha₀`
  have hcomp_bd : ∀ (w : ouDomain ha₀), ‖w.1‖ ≤ ‖V‖ → ‖ouGen ha₀ w‖ ≤ ‖V‖ →
      ∀ x ∈ Icc (0 : ℝ) R, ‖ouRep ha₀ w.1 x‖ ≤ C_unif * ‖V‖ := fun w hw1 hw2 x hx => by
    have hgr := formNormSq_le_graph_sq ha₀ w
    have hsq1 : ‖w.1‖ ^ 2 ≤ ‖V‖ ^ 2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg V)).mpr hw1
    have hsq2 : ‖ouGen ha₀ w‖ ^ 2 ≤ ‖V‖ ^ 2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg V)).mpr hw2
    have hfm : Real.sqrt (formNormSq ha₀ w.1) ≤ Real.sqrt 2 * ‖V‖ := by
      calc Real.sqrt (formNormSq ha₀ w.1)
          ≤ Real.sqrt (2 * ‖V‖ ^ 2) := Real.sqrt_le_sqrt (by linarith only [hgr, hsq1, hsq2])
        _ = Real.sqrt 2 * Real.sqrt (‖V‖ ^ 2) := Real.sqrt_mul (by norm_num) _
        _ = Real.sqrt 2 * ‖V‖ := by rw [Real.sqrt_sq (norm_nonneg V)]
    have hexp : Real.exp (a₀ * (x + 1) ^ 2 / 4) ≤ Real.exp (a₀ * (R + 1) ^ 2 / 4) :=
      Real.exp_le_exp.mpr (by
        have h1 : (x + 1) ^ 2 ≤ (R + 1) ^ 2 := pow_le_pow_left₀ (by linarith [hx.1]) (by linarith [hx.2]) 2
        nlinarith only [h1, ha₀])
    have hraw := norm_ouRep_le ha₀ (mem_formDomain_of_ouDomain ha₀ w) hx.1
    calc ‖ouRep ha₀ w.1 x‖
        ≤ 2 * Real.sqrt 2 * (‖w.1‖ + Real.sqrt (formNormSq ha₀ w.1)) * Real.exp (a₀ * (x + 1) ^ 2 / 4) := hraw
      _ ≤ 2 * Real.sqrt 2 * (‖V‖ + Real.sqrt 2 * ‖V‖) * Real.exp (a₀ * (R + 1) ^ 2 / 4) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hw1 hfm) (by positivity)) hexp
            (Real.exp_pos _).le (by positivity)
      _ = C_unif * ‖V‖ := by dsimp only [C_unif]; ring
  have hV1_n : ‖V₁.1‖ ≤ ‖V‖ := (norm_fst_le (dom0Incl ha₀ V)).trans (norm_dom0Incl_le ha₀ V)
  have hV2_n : ‖V₂.1‖ ≤ ‖V‖ := (norm_snd_le (dom0Incl ha₀ V)).trans (norm_dom0Incl_le ha₀ V)
  have hV1_g : ‖ouGen ha₀ V₁‖ ≤ ‖V‖ := by
    have hg : ouGen ha₀ V₁ = (dom0Gen ha₀ V).1 := (congrArg Prod.fst (dom0Gen_eq_ouGenProd ha₀ V)).symm
    rw [hg]; exact (norm_fst_le (dom0Gen ha₀ V)).trans (norm_dom0Gen_le ha₀ V)
  have hV2_g : ‖ouGen ha₀ V₂‖ ≤ ‖V‖ := by
    have hg : ouGen ha₀ V₂ = (dom0Gen ha₀ V).2 := (congrArg Prod.snd (dom0Gen_eq_ouGenProd ha₀ V)).symm
    rw [hg]; exact (norm_snd_le (dom0Gen ha₀ V)).trans (norm_dom0Gen_le ha₀ V)
  have hA_le : A_tail ≤ C_unif * ‖V‖ := max_le
    ((Complex.abs_re_le_norm _).trans (hcomp_bd V₁ hV1_n hV1_g R ⟨hR_ge0, le_rfl⟩))
    ((Complex.abs_re_le_norm _).trans (hcomp_bd V₂ hV2_n hV2_g R ⟨hR_ge0, le_rfl⟩))
  have hunif : ∀ x ≥ 0, ‖ouRep ha₀ (dom0Incl ha₀ V).1 x‖ ≤ C_unif * ‖V‖ ∧
      ‖ouRep ha₀ (dom0Incl ha₀ V).2 x‖ ≤ C_unif * ‖V‖ := fun x hx => by
    by_cases hxR : x ≤ R
    · exact ⟨hcomp_bd V₁ hV1_n hV1_g x ⟨hx, hxR⟩, hcomp_bd V₂ hV2_n hV2_g x ⟨hx, hxR⟩⟩
    · push Not at hxR
      obtain ⟨huA, hvA⟩ := htail_bdd x hxR.le
      refine ⟨?_, ?_⟩
      · change ‖ouRep ha₀ V₁.1 x‖ ≤ _
        rw [hu_real x hx, Complex.norm_real, Real.norm_eq_abs]; exact huA.trans hA_le
      · change ‖ouRep ha₀ V₂.1 x‖ ≤ _
        rw [hv_real x hx, Complex.norm_real, Real.norm_eq_abs]; exact hvA.trans hA_le
  -- Backward Gaussian flux derivative bounds on `[1, ∞)` + `ClassicalNeumann` embedding into `(ouDomain ha_t)²`
  let M_u : ℝ := C_unif * ‖V‖
  have hMu0 : 0 ≤ M_u := by dsimp only [M_u, C_unif]; positivity
  have huv_bd : ∀ x ≥ 0, |u x| ≤ M_u ∧ |v x| ≤ M_u := fun x hx =>
    ⟨(Complex.abs_re_le_norm _).trans (hunif x hx).1, (Complex.abs_re_le_norm _).trans (hunif x hx).2⟩
  let CF1 : ℝ := (|lam - μ_t| + ‖ProfileC1.refEBcf K K' ν t‖ + ν * ‖ProfileC1.refRBcf K K' ν t‖) * M_u
  let CF2 : ℝ := (|lam| + ‖ProfileC1.refRBcf K K' ν t‖ + ν⁻¹ * ‖ProfileC1.refEBcf K K' ν t‖) * M_u
  have hat0 : 0 < a_t := ha_t
  have hnuinv0 : 0 < ν⁻¹ := inv_pos.mpr hν0
  have hu'_flux : ∀ x > 0, |u' x| ≤ CF1 / (a_t * x) :=
    backward_flux_deriv_le ha₀ hat_lo hν1 hν2 (by dsimp only [CF1]; positivity) V₁
      (F := fun x => (lam - μ_t + E_b x) * u x + (ν * R_b x) * v x)
      ((((continuousOn_const.add hEb_c.continuousOn).mul hu_c0).add
        ((continuousOn_const.mul hRb_c.continuousOn).mul hv_c0)))
      (fun x hx => by
        obtain ⟨huM, hvM⟩ := huv_bd x hx
        have h1 : |(lam - μ_t + E_b x) * u x| ≤ (|lam - μ_t| + ‖ProfileC1.refEBcf K K' ν t‖) * M_u := by
          rw [abs_mul]
          exact mul_le_mul (by linarith only [abs_add_le (lam - μ_t) (E_b x), hEb_bd x]) huM
            (abs_nonneg _) (by positivity)
        have h2 : |(ν * R_b x) * v x| ≤ (ν * ‖ProfileC1.refRBcf K K' ν t‖) * M_u := by
          rw [abs_mul, abs_mul, abs_of_pos hν0]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hRb_bd x) hν0.le) hvM
            (abs_nonneg _) (by positivity)
        have htr := abs_add_le ((lam - μ_t + E_b x) * u x) ((ν * R_b x) * v x)
        dsimp only [CF1]; linarith only [htr, h1, h2])
      hu_d2
  have hv'_flux : ∀ x > 0, |v' x| ≤ CF2 / (a_t * x) :=
    backward_flux_deriv_le ha₀ hat_lo (by norm_num : (1 / 2 : ℝ) ≤ 1) le_rfl
      (by dsimp only [CF2]; positivity) V₂
      (F := fun x => (lam - R_b x) * v x - (ν⁻¹ * E_b x) * u x)
      ((((continuousOn_const.sub hRb_c.continuousOn).mul hv_c0).sub
        ((continuousOn_const.mul hEb_c.continuousOn).mul hu_c0)))
      (fun x hx => by
        obtain ⟨huM, hvM⟩ := huv_bd x hx
        have h1 : |(lam - R_b x) * v x| ≤ (|lam| + ‖ProfileC1.refRBcf K K' ν t‖) * M_u := by
          rw [abs_mul]
          exact mul_le_mul (by linarith only [abs_sub lam (R_b x), hRb_bd x]) hvM
            (abs_nonneg _) (by positivity)
        have h2 : |(ν⁻¹ * E_b x) * u x| ≤ (ν⁻¹ * ‖ProfileC1.refEBcf K K' ν t‖) * M_u := by
          rw [abs_mul, abs_mul, abs_of_pos hnuinv0]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hEb_bd x) hnuinv0.le) huM
            (abs_nonneg _) (by positivity)
        have htr := abs_sub ((lam - R_b x) * v x) ((ν⁻¹ * E_b x) * u x)
        dsimp only [CF2]; linarith only [htr, h1, h2])
      (fun x hx => by simpa only [div_one] using hv_d2 x hx)
  -- Uniform global bounds on `|u'|, |v'|` on `[0, ∞)` (splitting `[0, 1]` by compactness and `[1, ∞)` by flux)
  obtain ⟨Mu1_c, hMu1_c⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((Complex.continuous_re.comp_continuousOn (ouRep_domain ha₀ V₁).1).mono
      (Icc_subset_Ici_self : Icc (0 : ℝ) 1 ⊆ Ici 0))
  obtain ⟨Mv1_c, hMv1_c⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((Complex.continuous_re.comp_continuousOn (ouRep_domain ha₀ V₂).1).mono
      (Icc_subset_Ici_self : Icc (0 : ℝ) 1 ⊆ Ici 0))
  let M1 : ℝ := max (max (max Mu1_c Mv1_c) 0) (max (CF1 / a_t) (CF2 / a_t))
  have hM1_0 : 0 ≤ M1 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hu'_bd : ∀ x ≥ 0, |u' x| ≤ M1 := fun x hx => by
    by_cases hx1 : x ≤ 1
    · have h := hMu1_c x ⟨hx, hx1⟩; rw [Real.norm_eq_abs] at h
      exact h.trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
    · push Not at hx1
      have h1 := hu'_flux x (by linarith only [hx1])
      have h2 : CF1 / (a_t * x) ≤ CF1 / a_t := by
        rw [div_le_div_iff₀ (mul_pos hat0 (by linarith only [hx1])) hat0]
        have hCF1 : 0 ≤ CF1 := by dsimp only [CF1]; positivity
        have hax : a_t ≤ a_t * x := by nlinarith only [hat0, hx1]
        exact mul_le_mul_of_nonneg_left hax hCF1
      exact (h1.trans h2).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hv'_bd : ∀ x ≥ 0, |v' x| ≤ M1 := fun x hx => by
    by_cases hx1 : x ≤ 1
    · have h := hMv1_c x ⟨hx, hx1⟩; rw [Real.norm_eq_abs] at h
      exact h.trans (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
    · push Not at hx1
      have h1 := hv'_flux x (by linarith only [hx1])
      have h2 : CF2 / (a_t * x) ≤ CF2 / a_t := by
        rw [div_le_div_iff₀ (mul_pos hat0 (by linarith only [hx1])) hat0]
        have hCF2 : 0 ≤ CF2 := by dsimp only [CF2]; positivity
        have hax : a_t ≤ a_t * x := by nlinarith only [hat0, hx1]
        exact mul_le_mul_of_nonneg_left hax hCF2
      exact (h1.trans h2).trans ((le_max_right _ _).trans (le_max_right _ _))
  -- Build `ClassicalNeumann` structures for `u, v` and embed into `(ouDomain ha_t)²`
  let K_cn : ℝ := M_u + M1 + ν⁻¹ * (a_t * M1 + CF1) + (a_t * M1 + CF2)
  have hu_c1 : ContinuousOn u' (Ici 0) := Complex.continuous_re.comp_continuousOn (ouRep_domain ha₀ V₁).1
  have hv_c1 : ContinuousOn v' (Ici 0) := Complex.continuous_re.comp_continuousOn (ouRep_domain ha₀ V₂).1
  have hu_c2 : ContinuousOn u'' (Ici 0) :=
    (((continuousOn_const.mul continuousOn_id).mul hu_c1).add
      (((continuousOn_const.add hEb_c.continuousOn).mul hu_c0).add
        ((continuousOn_const.mul hRb_c.continuousOn).mul hv_c0))).div_const ν
  have hv_c2 : ContinuousOn v'' (Ici 0) :=
    ((continuousOn_const.mul continuousOn_id).mul hv_c1).add
      (((continuousOn_const.sub hRb_c.continuousOn).mul hv_c0).sub
        ((continuousOn_const.mul hEb_c.continuousOn).mul hu_c0))
  have hCF1_0 : 0 ≤ CF1 := by dsimp only [CF1]; positivity
  have hCF2_0 : 0 ≤ CF2 := by dsimp only [CF2]; positivity
  have haM1_0 : 0 ≤ a_t * M1 := mul_nonneg hat0.le hM1_0
  have hT3_0 : 0 ≤ ν⁻¹ * (a_t * M1 + CF1) := mul_nonneg hnuinv0.le (add_nonneg haM1_0 hCF1_0)
  have hT4_0 : 0 ≤ a_t * M1 + CF2 := add_nonneg haM1_0 hCF2_0
  have hK_cn0 : 0 ≤ K_cn := by dsimp only [K_cn]; linarith only [hMu0, hM1_0, hT3_0, hT4_0]
  have hK_Mu : M_u ≤ K_cn := by dsimp only [K_cn]; linarith only [hM1_0, hT3_0, hT4_0]
  have hK_M1 : M1 ≤ K_cn := by dsimp only [K_cn]; linarith only [hMu0, hT3_0, hT4_0]
  have hK_T3 : ν⁻¹ * (a_t * M1 + CF1) ≤ K_cn := by dsimp only [K_cn]; linarith only [hMu0, hM1_0, hT4_0]
  have hK_T4 : a_t * M1 + CF2 ≤ K_cn := by dsimp only [K_cn]; linarith only [hMu0, hM1_0, hT3_0]
  have hCNu : ClassicalNeumann u u' u'' :=
    { deriv1 := hu_d1, deriv2 := hu_d2, cont0 := hu_c0, cont1 := hu_c1, cont2 := hu_c2,
      neumann := by simp only [u', (ouRep_domain ha₀ V₁).2.1, Complex.zero_re],
      growth := ⟨K_cn, 1, fun x hx => by
        have h1x : 1 ≤ 1 + x := by linarith only [hx]
        have hu''_le : |u'' x| ≤ (ν⁻¹ * (a_t * M1 + CF1)) * (1 + x) := by
          dsimp only [u'']
          rw [abs_div, abs_of_pos hν0, div_eq_inv_mul]
          have h1 : |a_t * x * u' x| ≤ a_t * M1 * (1 + x) := by
            rw [abs_mul, abs_mul, abs_of_pos hat0, abs_of_pos hx]
            have hux : a_t * x * |u' x| ≤ a_t * x * M1 :=
              mul_le_mul_of_nonneg_left (hu'_bd x hx.le) (mul_pos hat0 hx).le
            have hxx : a_t * x * M1 ≤ a_t * M1 * (1 + x) := by
              have : x ≤ 1 + x := by linarith only [hx]
              calc a_t * x * M1 = (a_t * M1) * x := by ring
                _ ≤ (a_t * M1) * (1 + x) := mul_le_mul_of_nonneg_left this haM1_0
            exact hux.trans hxx
          have h2 : |(lam - μ_t + E_b x) * u x + (ν * R_b x) * v x| ≤ CF1 := by
            obtain ⟨huM, hvM⟩ := huv_bd x hx.le
            have h2a : |(lam - μ_t + E_b x) * u x| ≤ (|lam - μ_t| + ‖ProfileC1.refEBcf K K' ν t‖) * M_u := by
              rw [abs_mul]
              exact mul_le_mul (by linarith only [abs_add_le (lam - μ_t) (E_b x), hEb_bd x]) huM
                (abs_nonneg _) (by positivity)
            have h2b : |(ν * R_b x) * v x| ≤ (ν * ‖ProfileC1.refRBcf K K' ν t‖) * M_u := by
              rw [abs_mul, abs_mul, abs_of_pos hν0]
              exact mul_le_mul (mul_le_mul_of_nonneg_left (hRb_bd x) hν0.le) hvM
                (abs_nonneg _) (by positivity)
            have htr := abs_add_le ((lam - μ_t + E_b x) * u x) ((ν * R_b x) * v x)
            dsimp only [CF1]; linarith only [htr, h2a, h2b]
          have htr := abs_add_le (a_t * x * u' x) ((lam - μ_t + E_b x) * u x + (ν * R_b x) * v x)
          have hsum : a_t * M1 * (1 + x) + CF1 ≤ (a_t * M1 + CF1) * (1 + x) := by
            nlinarith only [hCF1_0, hx]
          have hmul := mul_le_mul_of_nonneg_left (htr.trans ((add_le_add h1 h2).trans hsum)) hnuinv0.le
          linarith only [hmul,
            show ν⁻¹ * ((a_t * M1 + CF1) * (1 + x)) = (ν⁻¹ * (a_t * M1 + CF1)) * (1 + x) by ring]
        simp only [pow_one]
        exact ⟨(huv_bd x hx.le).1.trans (hK_Mu.trans (le_mul_of_one_le_right hK_cn0 h1x)),
          (hu'_bd x hx.le).trans (hK_M1.trans (le_mul_of_one_le_right hK_cn0 h1x)),
          hu''_le.trans (mul_le_mul_of_nonneg_right hK_T3 (by linarith only [hx]))⟩⟩ }
  have hCNv : ClassicalNeumann v v' v'' :=
    { deriv1 := hv_d1, deriv2 := hv_d2, cont0 := hv_c0, cont1 := hv_c1, cont2 := hv_c2,
      neumann := by simp only [v', (ouRep_domain ha₀ V₂).2.1, Complex.zero_re],
      growth := ⟨K_cn, 1, fun x hx => by
        have h1x : 1 ≤ 1 + x := by linarith only [hx]
        have hv''_le : |v'' x| ≤ (a_t * M1 + CF2) * (1 + x) := by
          dsimp only [v'']
          have h1 : |a_t * x * v' x| ≤ a_t * M1 * (1 + x) := by
            rw [abs_mul, abs_mul, abs_of_pos hat0, abs_of_pos hx]
            have hvx : a_t * x * |v' x| ≤ a_t * x * M1 :=
              mul_le_mul_of_nonneg_left (hv'_bd x hx.le) (mul_pos hat0 hx).le
            have hxx : a_t * x * M1 ≤ a_t * M1 * (1 + x) := by
              have : x ≤ 1 + x := by linarith only [hx]
              calc a_t * x * M1 = (a_t * M1) * x := by ring
                _ ≤ (a_t * M1) * (1 + x) := mul_le_mul_of_nonneg_left this haM1_0
            exact hvx.trans hxx
          have h2 : |(lam - R_b x) * v x - (ν⁻¹ * E_b x) * u x| ≤ CF2 := by
            obtain ⟨huM, hvM⟩ := huv_bd x hx.le
            have h2a : |(lam - R_b x) * v x| ≤ (|lam| + ‖ProfileC1.refRBcf K K' ν t‖) * M_u := by
              rw [abs_mul]
              exact mul_le_mul (by linarith only [abs_sub lam (R_b x), hRb_bd x]) hvM
                (abs_nonneg _) (by positivity)
            have h2b : |(ν⁻¹ * E_b x) * u x| ≤ (ν⁻¹ * ‖ProfileC1.refEBcf K K' ν t‖) * M_u := by
              rw [abs_mul, abs_mul, abs_of_pos hnuinv0]
              exact mul_le_mul (mul_le_mul_of_nonneg_left (hEb_bd x) hnuinv0.le) huM
                (abs_nonneg _) (by positivity)
            have htr := abs_sub ((lam - R_b x) * v x) ((ν⁻¹ * E_b x) * u x)
            dsimp only [CF2]; linarith only [htr, h2a, h2b]
          have htr := abs_add_le (a_t * x * v' x) ((lam - R_b x) * v x - (ν⁻¹ * E_b x) * u x)
          nlinarith only [htr, h1, h2, hCF2_0, hx]
        simp only [pow_one]
        exact ⟨(huv_bd x hx.le).2.trans (hK_Mu.trans (le_mul_of_one_le_right hK_cn0 h1x)),
          (hv'_bd x hx.le).trans (hK_M1.trans (le_mul_of_one_le_right hK_cn0 h1x)),
          hv''_le.trans (mul_le_mul_of_nonneg_right hK_T4 (by linarith only [hx]))⟩⟩ }
  let W₁ : ouDomain ha_t := ⟨hCNu.toH ha_t, hCNu.mem_ouDomain ha_t⟩
  let W₂ : ouDomain ha_t := ⟨hCNv.toH ha_t, hCNv.mem_ouDomain ha_t⟩
  let W : (ouDomain ha_t).prod (ouDomain ha_t) := ⟨(W₁.1, W₂.1), Submodule.mem_prod.mpr ⟨W₁.2, W₂.2⟩⟩
  obtain ⟨hW1_rep, hW1_repD⟩ := classicalNeumann_ouRep_eq ha_t hCNu
  obtain ⟨hW2_rep, hW2_repD⟩ := classicalNeumann_ouRep_eq ha_t hCNv
  have hW_ne : (W : H2 a_t) ≠ 0 := by
    intro hW0
    have h1 : hCNu.toH ha_t = 0 := congrArg Prod.fst hW0
    have h2 : hCNv.toH ha_t = 0 := congrArg Prod.snd hW0
    apply hV_ne
    refine Prod.ext (Lp.ext ?_) (Lp.ext ?_)
    · filter_upwards [(ouRep_spec ha₀ hfm1).2.1, Lp.coeFn_zero ℂ 2 (ouMeasure a₀),
        ae_ouMeasure_of_pos (b := a₀) fun x hx => hx] with x hx1 hx0 hpos
      rw [Prod.fst_zero, hx1, hx0, Pi.zero_apply, hu_real x hpos.le, ← hW1_rep x hpos.le, h1,
        CentralSp.ouRep_zero ha_t hpos.le]
    · filter_upwards [(ouRep_spec ha₀ hfm2).2.1, Lp.coeFn_zero ℂ 2 (ouMeasure a₀),
        ae_ouMeasure_of_pos (b := a₀) fun x hx => hx] with x hx1 hx0 hpos
      rw [Prod.snd_zero, hx1, hx0, Pi.zero_apply, hv_real x hpos.le, ← hW2_rep x hpos.le, h2,
        CentralSp.ouRep_zero ha_t hpos.le]
  have hW1_coe : (W₁.1 : ℝ → ℂ) =ᵐ[ouMeasure a_t] fun x => (u x : ℂ) :=
    (memLp_complex (hCNu.memLp0 ha_t)).coeFn_toLp
  have hW2_coe : (W₂.1 : ℝ → ℂ) =ᵐ[ouMeasure a_t] fun x => (v x : ℂ) :=
    (memLp_complex (hCNv.memLp0 ha_t)).coeFn_toLp
  have hW_star : star (W : H2 a_t) = W := by
    refine Prod.ext (Lp.ext ?_) (Lp.ext ?_)
    · filter_upwards [Lp.coeFn_star W₁.1, hW1_coe] with x hst hc
      change ((star W₁.1 : Lp ℂ 2 (ouMeasure a_t)) : ℝ → ℂ) x = ((W₁.1 : Lp ℂ 2 (ouMeasure a_t)) : ℝ → ℂ) x
      rw [hst, Pi.star_apply, hc, RCLike.star_def, Complex.conj_ofReal]
    · filter_upwards [Lp.coeFn_star W₂.1, hW2_coe] with x hst hc
      change ((star W₂.1 : Lp ℂ 2 (ouMeasure a_t)) : ℝ → ℂ) x = ((W₂.1 : Lp ℂ 2 (ouMeasure a_t)) : ℝ → ℂ) x
      rw [hst, Pi.star_apply, hc, RCLike.star_def, Complex.conj_ofReal]
  let Pr_t := Canon.prof K K' ν t
  have hW_eig : Canon.L K K' ν t hν1 hν2 ha_t W = (lam : ℂ) • (W : H2 a_t) := by
    refine Prod.ext (Lp.ext ?_) (Lp.ext ?_)
    · have hfst : (Canon.L K K' ν t hν1 hν2 ha_t W).1 =
          ((ν : ℂ) • ouGen ha_t W₁ - (((1 - ν) * a_t : ℝ) : ℂ) • dilOp ha_t W₁ + Pr_t.Vm.op W₁.1) +
            Pr_t.Bm.op W₂.1 := by
        simp only [Canon.L, coupledLin, coupledOp, blockOp, couplingOp_apply, LinearMap.coe_mk, AddHom.coe_mk,
          Prod.fst_add]
        have hW1 : (⟨(W : H2 a_t).1, (Submodule.mem_prod.mp W.2).1⟩ : ouDomain ha_t) = W₁ := Subtype.ext rfl
        rw [hW1, commonOp_eq_dil ha_t hν1 hν2 Pr_t.Vm.meas Pr_t.Vm.K0 Pr_t.Vm.bound W₁]; rfl
      rw [hfst, Prod.smul_fst]
      have hW1_ou : (ouGen ha_t W₁ : ℝ → ℂ) =ᵐ[ouMeasure a_t] fun x => ((u'' x - a_t * x * u' x : ℝ) : ℂ) := by
        rw [hCNu.ouGen_eq ha_t]; exact (memLp_complex (hCNu.memLpOU ha_t)).coeFn_toLp
      filter_upwards [Lp.coeFn_add ((ν : ℂ) • ouGen ha_t W₁ - (((1 - ν) * a_t : ℝ) : ℂ) • dilOp ha_t W₁ +
          Pr_t.Vm.op W₁.1) (Pr_t.Bm.op W₂.1),
        Lp.coeFn_add ((ν : ℂ) • ouGen ha_t W₁ - (((1 - ν) * a_t : ℝ) : ℂ) • dilOp ha_t W₁) (Pr_t.Vm.op W₁.1),
        Lp.coeFn_sub ((ν : ℂ) • ouGen ha_t W₁) ((((1 - ν) * a_t : ℝ) : ℂ) • dilOp ha_t W₁),
        Lp.coeFn_smul (ν : ℂ) (ouGen ha_t W₁),
        Lp.coeFn_smul (((1 - ν) * a_t : ℝ) : ℂ) (dilOp ha_t W₁),
        Lp.coeFn_smul (lam : ℂ) W₁.1, hW1_ou, dilOp_ae ha_t W₁, Pr_t.Vm.op_ae W₁.1, Pr_t.Bm.op_ae W₂.1,
        hW1_coe, hW2_coe, ae_ouMeasure_of_pos (b := a_t) fun x hx => hx] with x
        hadd1 hadd2 hsub hsm1 hsm2 hsmL hou hdil hVm hBm hc1 hc2 hpos
      rw [hadd1, Pi.add_apply, hadd2, Pi.add_apply, hsub, Pi.sub_apply, hsm1, Pi.smul_apply,
        hsm2, Pi.smul_apply, hsmL, Pi.smul_apply, hou, hdil, hW1_repD x hpos, hVm, hBm, hc1, hc2]
      simp only [smul_eq_mul]
      have hVmf : Pr_t.Vm.f x = μ_t - E_b x := by
        change Pr_t.μ - Pr_t.E x = _
        rw [hprof_t.1, hprof_t.2.1, hEb_eq x hpos.le]; unfold profE ProfileC1.refE ProfileC1.refW
        rw [max_eq_left hpos.le]
      have hBmf : Pr_t.Bm.f x = -(ν * R_b x) := by
        change -(Pr_t.F x) = _
        rw [congrFun hprof_t.2.2 x, hRb_eq x hpos.le]; simp only [profE, ProfileC1.refR,
          ProfileC1.refW, ProfileC1.refF]
        rw [max_eq_left hpos.le]; field_simp [hν0.ne']
      rw [hVmf, hBmf]; dsimp only [u'']; push_cast; field_simp [hν0.ne']; ring
    · have hsnd : (Canon.L K K' ν t hν1 hν2 ha_t W).2 =
          ouGen ha_t W₂ + (Pr_t.Cm hν0).op W₁.1 + (Pr_t.Rm hν0).op W₂.1 := by
        simp only [Canon.L, coupledLin, coupledOp, blockOp, couplingOp_apply, LinearMap.coe_mk, AddHom.coe_mk,
          Prod.snd_add]
        have hW2 : (⟨(W : H2 a_t).2, (Submodule.mem_prod.mp W.2).2⟩ : ouDomain ha_t) = W₂ := Subtype.ext rfl
        rw [hW2]; abel
      rw [hsnd, Prod.smul_snd]
      have hW2_ou : (ouGen ha_t W₂ : ℝ → ℂ) =ᵐ[ouMeasure a_t] fun x => ((v'' x - a_t * x * v' x : ℝ) : ℂ) := by
        rw [hCNv.ouGen_eq ha_t]; exact (memLp_complex (hCNv.memLpOU ha_t)).coeFn_toLp
      filter_upwards [Lp.coeFn_add (ouGen ha_t W₂ + (Pr_t.Cm hν0).op W₁.1) ((Pr_t.Rm hν0).op W₂.1),
        Lp.coeFn_add (ouGen ha_t W₂) ((Pr_t.Cm hν0).op W₁.1),
        Lp.coeFn_smul (lam : ℂ) W₂.1, hW2_ou, (Pr_t.Cm hν0).op_ae W₁.1, (Pr_t.Rm hν0).op_ae W₂.1,
        hW1_coe, hW2_coe, ae_ouMeasure_of_pos (b := a_t) fun x hx => hx] with x
        hadd1 hadd2 hsmL hou hCm hRm hc1 hc2 hpos
      rw [hadd1, Pi.add_apply, hadd2, Pi.add_apply, hsmL, Pi.smul_apply, hou, hCm, hRm, hc1, hc2]
      simp only [smul_eq_mul]
      have hCmf : (Pr_t.Cm hν0).f x = ν⁻¹ * E_b x := by
        change ν⁻¹ * Pr_t.E x = _
        rw [hprof_t.1, hEb_eq x hpos.le]; unfold profE ProfileC1.refE ProfileC1.refW
        rw [max_eq_left hpos.le]
      have hRmf : (Pr_t.Rm hν0).f x = R_b x := by
        change ν⁻¹ * Pr_t.F x = _
        rw [congrFun hprof_t.2.2 x, hRb_eq x hpos.le]; simp only [profE, ProfileC1.refR,
          ProfileC1.refW, ProfileC1.refF]
        rw [max_eq_left hpos.le]; field_simp [hν0.ne']
      rw [hCmf, hRmf]; dsimp only [v'']; push_cast; ring
  exact ⟨hunif, ⟨W, hW_ne, hW_star, hW_eig,
    fun x hx => (hW1_rep x hx).trans (hu_real x hx).symm,
    fun x hx => (hW2_rep x hx).trans (hv_real x hx).symm⟩⟩

end OuterTailEmbed

/-! ### Section 3: `C¹` Regularity of `outerScale1/2/F` and Single-Mode Local `C¹` Outer Engine -/

section SingleOuterModeC1

variable {K K' : ℝ → ℝ → ℝ}

/-- `Pstar` is `ContDiffOn ℝ 1` on `Ioi 0`, with derivative `Pstar a * (1/2 + 1/(2a)) + 1`. -/
lemma contDiffOn_Pstar_Ioi : ContDiffOn ℝ 1 Pstar (Ioi (0 : ℝ)) := by
  have hd : ∀ a ∈ Ioi (0 : ℝ), HasDerivAt Pstar (Pstar a * (1 / 2 + 1 / (2 * a)) + 1) a :=
    fun a ha => hasDerivAt_Pstar ha
  have hcont : ContinuousOn Pstar (Ioi (0 : ℝ)) := fun a ha =>
    (hd a ha).continuousAt.continuousWithinAt
  have hcont' : ContinuousOn (fun a => Pstar a * (1 / 2 + 1 / (2 * a)) + 1) (Ioi (0 : ℝ)) :=
    (hcont.mul (continuousOn_const.add (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
      fun a ha => (mul_pos two_pos ha).ne'))).add continuousOn_const
  rw [contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn]
  exact ⟨fun a ha => (hd a ha).differentiableAt.differentiableWithinAt,
    hcont'.congr fun a ha => by rw [derivWithin_of_isOpen isOpen_Ioi ha, (hd a ha).deriv]⟩

/-- `ContDiffOn ℝ 1` and logarithmic derivative bound for `Canon.Pb` and `outerScale1/2/F` on
`ball β₀ δ` whenever `Canon.a` is `C¹` and positive on `ball β₀ δ`. -/
lemma outerScales_C1_and_deriv {ν β₀ δ : ℝ} (hδ : 0 < δ)
    (hA_cd : ContDiffOn ℝ 1 (Canon.a K K' ν) (ball β₀ δ))
    (hA_pos : ∀ t ∈ ball β₀ δ, 0 < Canon.a K K' ν t)
    (ha800 : 800 ≤ Canon.a K K' ν β₀)
    (hA_vel : 19 / 10 ≤ β₀ * deriv (Canon.a K K' ν) β₀ ∧ β₀ * deriv (Canon.a K K' ν) β₀ ≤ 21 / 10)
    (hPb_vel : |β₀ * deriv (Canon.Pb K K' ν) β₀| ≤ (21 / 10 : ℝ) * Canon.Pb K K' ν β₀) :
    ContDiffOn ℝ 1 (Canon.Pb K K' ν) (ball β₀ δ) ∧
    ContDiffOn ℝ 1 (fun t => outerScale1 (Canon.a K K' ν t) (Canon.Pb K K' ν t)) (ball β₀ δ) ∧
    ContDiffOn ℝ 1 (fun t => outerScale2 (Canon.a K K' ν t) (Canon.Pb K K' ν t)) (ball β₀ δ) ∧
    ContDiffOn ℝ 1 (fun t => outerScaleF (Canon.a K K' ν t) (Canon.Pb K K' ν t)) (ball β₀ δ) ∧
    |β₀ * deriv (fun t => outerScale1 (Canon.a K K' ν t) (Canon.Pb K K' ν t)) β₀| ≤
      3 * outerScale1 (Canon.a K K' ν β₀) (Canon.Pb K K' ν β₀) ∧
    |β₀ * deriv (fun t => outerScale2 (Canon.a K K' ν t) (Canon.Pb K K' ν t)) β₀| ≤
      3 * outerScale2 (Canon.a K K' ν β₀) (Canon.Pb K K' ν β₀) ∧
    |β₀ * deriv (fun t => outerScaleF (Canon.a K K' ν t) (Canon.Pb K K' ν t)) β₀| ≤
      3 * outerScaleF (Canon.a K K' ν β₀) (Canon.Pb K K' ν β₀) := by
  have hPb_cd : ContDiffOn ℝ 1 (Canon.Pb K K' ν) (ball β₀ δ) :=
    contDiffOn_Pstar_Ioi.comp hA_cd fun t ht => hA_pos t ht
  have hPb_pos : ∀ t ∈ ball β₀ δ, 0 < Canon.Pb K K' ν t := fun t ht => Pstar_pos (hA_pos t ht)
  have hrpow_cd : ∀ {f : ℝ → ℝ} (p : ℝ), ContDiffOn ℝ 1 f (ball β₀ δ) →
      (∀ t ∈ ball β₀ δ, 0 < f t) → ContDiffOn ℝ 1 (fun t => f t ^ p) (ball β₀ δ) := fun p hf hfpos =>
    hf.rpow_const_of_ne fun t ht => (hfpos t ht).ne'
  have h1_cd : ContDiffOn ℝ 1 (fun t => outerScale1 (Canon.a K K' ν t) (Canon.Pb K K' ν t)) (ball β₀ δ) :=
    (hrpow_cd (-(1 / 4 : ℝ)) hA_cd hA_pos).mul (hrpow_cd (-(1 / 2 : ℝ)) hPb_cd hPb_pos)
  have hF_cd : ContDiffOn ℝ 1 (fun t => outerScaleF (Canon.a K K' ν t) (Canon.Pb K K' ν t)) (ball β₀ δ) :=
    (hrpow_cd (1 / 4 : ℝ) hA_cd hA_pos).mul (hrpow_cd (-(1 : ℝ)) hPb_cd hPb_pos)
  have hnhds : ball β₀ δ ∈ 𝓝 β₀ := isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)
  have ha0 : 0 < Canon.a K K' ν β₀ := hA_pos β₀ (Metric.mem_ball_self hδ)
  have hP0 : 0 < Canon.Pb K K' ν β₀ := hPb_pos β₀ (Metric.mem_ball_self hδ)
  have hdA : HasDerivAt (Canon.a K K' ν) (deriv (Canon.a K K' ν) β₀) β₀ :=
    ((hA_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hdP : HasDerivAt (Canon.Pb K K' ν) (deriv (Canon.Pb K K' ν) β₀) β₀ :=
    ((hPb_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  -- Logarithmic derivative of `a ^ p * Pb ^ q`
  have hlogd : ∀ (p q : ℝ),
      |β₀ * deriv (fun t => Canon.a K K' ν t ^ p * Canon.Pb K K' ν t ^ q) β₀| ≤
        (|p| * (21 / 10 / 800) + |q| * (21 / 10)) *
          (Canon.a K K' ν β₀ ^ p * Canon.Pb K K' ν β₀ ^ q) := fun p q => by
    have hp := hdA.rpow_const (Or.inl ha0.ne') (p := p)
    have hq := hdP.rpow_const (Or.inl hP0.ne') (p := q)
    have hprod := hp.fun_mul hq
    rw [hprod.deriv]
    let a0 := Canon.a K K' ν β₀
    let P0 := Canon.Pb K K' ν β₀
    have hap : a0 ^ (p - 1) = a0 ^ p / a0 := by
      rw [Real.rpow_sub ha0, Real.rpow_one]
    have hPq : P0 ^ (q - 1) = P0 ^ q / P0 := by
      rw [Real.rpow_sub hP0, Real.rpow_one]
    have hrew : β₀ * (deriv (Canon.a K K' ν) β₀ * p * a0 ^ (p - 1) * P0 ^ q +
        a0 ^ p * (deriv (Canon.Pb K K' ν) β₀ * q * P0 ^ (q - 1))) =
        (p * (β₀ * deriv (Canon.a K K' ν) β₀ / a0) + q * (β₀ * deriv (Canon.Pb K K' ν) β₀ / P0)) *
          (a0 ^ p * P0 ^ q) := by
      rw [hap, hPq]; field_simp [ha0.ne', hP0.ne']
    change |β₀ * (deriv (Canon.a K K' ν) β₀ * p * a0 ^ (p - 1) * P0 ^ q +
        a0 ^ p * (deriv (Canon.Pb K K' ν) β₀ * q * P0 ^ (q - 1)))| ≤ _
    rw [hrew, abs_mul, abs_of_pos (mul_pos (Real.rpow_pos_of_pos ha0 p) (Real.rpow_pos_of_pos hP0 q))]
    refine mul_le_mul_of_nonneg_right ?_ (mul_pos (Real.rpow_pos_of_pos ha0 p) (Real.rpow_pos_of_pos hP0 q)).le
    have hA_r : |β₀ * deriv (Canon.a K K' ν) β₀ / a0| ≤ 21 / 10 / 800 := by
      rw [abs_div, abs_of_pos ha0, abs_of_pos (by linarith only [hA_vel.1])]
      exact div_le_div₀ (by norm_num) hA_vel.2 (by norm_num) ha800
    have hP_r : |β₀ * deriv (Canon.Pb K K' ν) β₀ / P0| ≤ 21 / 10 := by
      rw [abs_div, abs_of_pos hP0, div_le_iff₀ hP0]; exact hPb_vel
    calc |p * (β₀ * deriv (Canon.a K K' ν) β₀ / a0) + q * (β₀ * deriv (Canon.Pb K K' ν) β₀ / P0)|
        ≤ |p * (β₀ * deriv (Canon.a K K' ν) β₀ / a0)| + |q * (β₀ * deriv (Canon.Pb K K' ν) β₀ / P0)| :=
          abs_add_le _ _
      _ = |p| * |β₀ * deriv (Canon.a K K' ν) β₀ / a0| + |q| * |β₀ * deriv (Canon.Pb K K' ν) β₀ / P0| := by
          rw [abs_mul, abs_mul]
      _ ≤ |p| * (21 / 10 / 800) + |q| * (21 / 10) :=
          add_le_add (mul_le_mul_of_nonneg_left hA_r (abs_nonneg p))
            (mul_le_mul_of_nonneg_left hP_r (abs_nonneg q))
  have h1_d : |β₀ * deriv (fun t => outerScale1 (Canon.a K K' ν t) (Canon.Pb K K' ν t)) β₀| ≤
      3 * outerScale1 (Canon.a K K' ν β₀) (Canon.Pb K K' ν β₀) := by
    have h := hlogd (-(1 / 4 : ℝ)) (-(1 / 2 : ℝ))
    have hc : |-(1 / 4 : ℝ)| * (21 / 10 / 800) + |-(1 / 2 : ℝ)| * (21 / 10) ≤ 3 := by norm_num
    exact h.trans (mul_le_mul_of_nonneg_right hc (outerScale1_pos ha0 hP0).le)
  have hF_d : |β₀ * deriv (fun t => outerScaleF (Canon.a K K' ν t) (Canon.Pb K K' ν t)) β₀| ≤
      3 * outerScaleF (Canon.a K K' ν β₀) (Canon.Pb K K' ν β₀) := by
    have h := hlogd (1 / 4 : ℝ) (-(1 : ℝ))
    have hc : |(1 / 4 : ℝ)| * (21 / 10 / 800) + |-(1 : ℝ)| * (21 / 10) ≤ 3 := by norm_num
    exact h.trans (mul_le_mul_of_nonneg_right hc (outerScaleF_pos ha0 hP0).le)
  exact ⟨hPb_cd, h1_cd, h1_cd, hF_cd, h1_d, h1_d, hF_d⟩

/-- Opaque `Prop`-valued local `C¹` bundle for a single outer mode `(c, r, lam_fn, phi₀, n_fn)` on
`ball β₀ δ`, packaging all `C¹` regularities, moving-Gaussian norms, continuous signs, uniform
pointwise boundedness, cross-parameter identification, and differentiated identities at `β₀`. -/
structure SingleOuterModeAt (K K' : ℝ → ℝ → ℝ) {ν : ℝ} (β₀ : ℝ)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (ha₀ : 0 < Canon.a K K' ν β₀)
    (c : ℂ) (r : ℝ) (lam_fn n_fn : ℝ → ℝ)
    (phi₀ : (ouDomain ha₀).prod (ouDomain ha₀))
    (phi_nat : ∀ (t : ℝ) (hat : 0 < Canon.a K K' ν t), (ouDomain hat).prod (ouDomain hat))
    (δ : ℝ) : Prop where
  hδ : 0 < δ
  hlam_cd : ContDiffOn ℝ 1 lam_fn (ball β₀ δ)
  hPi_cd : ContDiffOn ℝ 1 (Canon.rieszDom K K' ν β₀ hν1 hν2.le ha₀ c r) (ball β₀ δ)
  hphi_cd : ContDiffOn ℝ 1 (Canon.movingUnitCol K K' ν β₀ ha₀
    (Canon.rieszDom K K' ν β₀ hν1 hν2.le ha₀ c r) (dom0OfDom ha₀ phi₀)) (ball β₀ δ)
  hPhi_cd : ContDiffOn ℝ 1 (fun t => ((n_fn t : ℝ) : ℂ) • Canon.movingUnitCol K K' ν β₀ ha₀
    (Canon.rieszDom K K' ν β₀ hν1 hν2.le ha₀ c r) (dom0OfDom ha₀ phi₀) t) (ball β₀ δ)
  hell_cd : ContDiffOn ℝ 1 (fun t =>
    rankOneDual ((dom0Incl ha₀).comp (Canon.rieszDom K K' ν β₀ hν1 hν2.le ha₀ c r t))
      (dom0Incl ha₀ (((n_fn t : ℝ) : ℂ) • Canon.movingUnitCol K K' ν β₀ ha₀
        (Canon.rieszDom K K' ν β₀ hν1 hν2.le ha₀ c r) (dom0OfDom ha₀ phi₀) t))) (ball β₀ δ)
  hPi_0 : (dom0Incl ha₀).comp (Canon.rieszDom K K' ν β₀ hν1 hν2.le ha₀ c r β₀) =
    rieszP (Canon.res K K' ν β₀ hν1 hν2.le ha₀) c r
  hphi_0 : Canon.movingUnitCol K K' ν β₀ ha₀
    (Canon.rieszDom K K' ν β₀ hν1 hν2.le ha₀ c r) (dom0OfDom ha₀ phi₀) β₀ =
    dom0OfDom ha₀ phi₀
  hPhi_0 : ((n_fn β₀ : ℝ) : ℂ) • Canon.movingUnitCol K K' ν β₀ ha₀
      (Canon.rieszDom K K' ν β₀ hν1 hν2.le ha₀ c r) (dom0OfDom ha₀ phi₀) β₀ =
    dom0OfDom ha₀ (((n_fn β₀ : ℝ) : ℂ) • phi₀)
  hell_0 :
    rankOneDual ((dom0Incl ha₀).comp (Canon.rieszDom K K' ν β₀ hν1 hν2.le ha₀ c r β₀))
      (dom0Incl ha₀ (((n_fn β₀ : ℝ) : ℂ) • Canon.movingUnitCol K K' ν β₀ ha₀
        (Canon.rieszDom K K' ν β₀ hν1 hν2.le ha₀ c r) (dom0OfDom ha₀ phi₀) β₀)) =
    rankOneDual (rieszP (Canon.res K K' ν β₀ hν1 hν2.le ha₀) c r)
      (((n_fn β₀ : ℝ) : ℂ) • (phi₀ : H2 (Canon.a K K' ν β₀)))
  hPi_star0 : ∀ g : H2 (Canon.a K K' ν β₀),
    rieszP (Canon.res K K' ν β₀ hν1 hν2.le ha₀) c r (star g) =
      star (rieszP (Canon.res K K' ν β₀ hν1 hν2.le ha₀) c r g)
  hball : ∀ t ∈ ball β₀ δ,
    let Pi := Canon.rieszDom K K' ν β₀ hν1 hν2.le ha₀ c r t
    let phi := Canon.movingUnitCol K K' ν β₀ ha₀
      (Canon.rieszDom K K' ν β₀ hν1 hν2.le ha₀ c r) (dom0OfDom ha₀ phi₀) t
    let Phi := ((n_fn t : ℝ) : ℂ) • phi
    let ell := rankOneDual ((dom0Incl ha₀).comp Pi) (dom0Incl ha₀ Phi)
    dom0StarL ha₀ phi = phi ∧
    dom0StarL ha₀ Phi = Phi ∧
    (∀ g : H2 (Canon.a K K' ν β₀), ell (star g) = conj (ell g)) ∧
    Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t phi = (lam_fn t : ℂ) • dom0Incl ha₀ phi ∧
    Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t Phi = (lam_fn t : ℂ) • dom0Incl ha₀ Phi ∧
    (∀ g : H2 (Canon.a K K' ν β₀), Pi g = ell g • Phi) ∧
    ell (dom0Incl ha₀ Phi) = 1 ∧
    (∀ w : dom0Submodule ha₀, ell (Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t w) =
      (lam_fn t : ℂ) * ell (dom0Incl ha₀ w)) ∧
    Canon.movingNormSq K K' ν β₀ ha₀ t phi = 1 ∧
    Canon.movingNormSq K K' ν β₀ ha₀ t Phi = n_fn t ^ 2 ∧
    0 < (inner ℂ (phi₀ : H2 (Canon.a K K' ν β₀)).1 (dom0Incl ha₀ phi).1 +
      inner ℂ (phi₀ : H2 (Canon.a K K' ν β₀)).2 (dom0Incl ha₀ phi).2).re ∧
    (∀ ha_t : 0 < Canon.a K K' ν t,
      ((∀ x ≥ 0, ouRep ha₀ (dom0Incl ha₀ phi).1 x =
          ouRep ha_t (phi_nat t ha_t : H2 (Canon.a K K' ν t)).1 x ∧
        ouRep ha₀ (dom0Incl ha₀ phi).2 x =
          ouRep ha_t (phi_nat t ha_t : H2 (Canon.a K K' ν t)).2 x) ∨
       (∀ x ≥ 0, ouRep ha₀ (dom0Incl ha₀ phi).1 x =
          -ouRep ha_t (phi_nat t ha_t : H2 (Canon.a K K' ν t)).1 x ∧
        ouRep ha₀ (dom0Incl ha₀ phi).2 x =
          -ouRep ha_t (phi_nat t ha_t : H2 (Canon.a K K' ν t)).2 x)))
  henv : ∃ C_env : ℝ, 0 ≤ C_env ∧ ∀ t ∈ ball β₀ δ, ∀ x ≥ 0,
    let phi := Canon.movingUnitCol K K' ν β₀ ha₀
      (Canon.rieszDom K K' ν β₀ hν1 hν2.le ha₀ c r) (dom0OfDom ha₀ phi₀) t
    ‖ouRep ha₀ (dom0Incl ha₀ phi).1 x‖ ≤ C_env ∧ ‖ouRep ha₀ (dom0Incl ha₀ phi).2 x‖ ≤ C_env
  hdiff_row :
    let P0 := rieszP (Canon.res K K' ν β₀ hν1 hν2.le ha₀) c r
    let S₀ := -cauchyRes (Canon.res K K' ν β₀ hν1 hν2.le ha₀) c r (lam_fn β₀ : ℂ)
    let ell_dom := fun t =>
      rankOneDual ((dom0Incl ha₀).comp (Canon.rieszDom K K' ν β₀ hν1 hν2.le ha₀ c r t))
        (dom0Incl ha₀ (((n_fn t : ℝ) : ℂ) • Canon.movingUnitCol K K' ν β₀ ha₀
          (Canon.rieszDom K K' ν β₀ hν1 hν2.le ha₀ c r) (dom0OfDom ha₀ phi₀) t))
    ∀ (hS_mem : ∀ g, S₀ g ∈ (ouDomain ha₀).prod (ouDomain ha₀)) (g : H2 (Canon.a K K' ν β₀)),
      (β₀ • deriv ell_dom β₀) (g - P0 g) =
        -(ell_dom β₀) (β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ (dom0Lift ha₀ S₀ hS_mem g))
  hdiff_col :
    let P0 := rieszP (Canon.res K K' ν β₀ hν1 hν2.le ha₀) c r
    let S₀ := -cauchyRes (Canon.res K K' ν β₀ hν1 hν2.le ha₀) c r (lam_fn β₀ : ℂ)
    let Phi_dom := fun t => ((n_fn t : ℝ) : ℂ) • Canon.movingUnitCol K K' ν β₀ ha₀
      (Canon.rieszDom K K' ν β₀ hν1 hν2.le ha₀ c r) (dom0OfDom ha₀ phi₀) t
    dom0Incl ha₀ (β₀ • deriv Phi_dom β₀) - P0 (dom0Incl ha₀ (β₀ • deriv Phi_dom β₀)) =
      -S₀ (β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ (((n_fn β₀ : ℝ) : ℂ) • phi₀)))
  hdiff_cancel :
    let Phi_dom := fun t => ((n_fn t : ℝ) : ℂ) • Canon.movingUnitCol K K' ν β₀ ha₀
      (Canon.rieszDom K K' ν β₀ hν1 hν2.le ha₀ c r) (dom0OfDom ha₀ phi₀) t
    let ell_dom := fun t =>
      rankOneDual ((dom0Incl ha₀).comp (Canon.rieszDom K K' ν β₀ hν1 hν2.le ha₀ c r t))
        (dom0Incl ha₀ (Phi_dom t))
    (β₀ • deriv ell_dom β₀) (((n_fn β₀ : ℝ) : ℂ) • (phi₀ : H2 (Canon.a K K' ν β₀))) +
      ell_dom β₀ (dom0Incl ha₀ (β₀ • deriv Phi_dom β₀)) = 0
  hdiff_norm :
    let Phi₀ : H2 (Canon.a K K' ν β₀) := ((n_fn β₀ : ℝ) : ℂ) • (phi₀ : H2 (Canon.a K K' ν β₀))
    let Phi_dom := fun t => ((n_fn t : ℝ) : ℂ) • Canon.movingUnitCol K K' ν β₀ ha₀
      (Canon.rieszDom K K' ν β₀ hν1 hν2.le ha₀ c r) (dom0OfDom ha₀ phi₀) t
    2 * (inner ℂ Phi₀.1 (dom0Incl ha₀ (β₀ • deriv Phi_dom β₀)).1 +
        inner ℂ Phi₀.2 (dom0Incl ha₀ (β₀ • deriv Phi_dom β₀)).2).re =
      2 * n_fn β₀ * (β₀ * deriv n_fn β₀) +
      ((β₀ * deriv (Canon.a K K' ν) β₀) / 2) *
        ∫ x in Ioi (0 : ℝ),
          x ^ 2 * (‖ouRep ha₀ Phi₀.1 x‖ ^ 2 + ‖ouRep ha₀ Phi₀.2 x‖ ^ 2) *
            gw (Canon.a K K' ν β₀) x
  hdiff_proj :
    let Phi₀ : H2 (Canon.a K K' ν β₀) := ((n_fn β₀ : ℝ) : ℂ) • (phi₀ : H2 (Canon.a K K' ν β₀))
    let Phi_dom := fun t => ((n_fn t : ℝ) : ℂ) • Canon.movingUnitCol K K' ν β₀ ha₀
      (Canon.rieszDom K K' ν β₀ hν1 hν2.le ha₀ c r) (dom0OfDom ha₀ phi₀) t
    let ell_dom := fun t =>
      rankOneDual ((dom0Incl ha₀).comp (Canon.rieszDom K K' ν β₀ hν1 hν2.le ha₀ c r t))
        (dom0Incl ha₀ (Phi_dom t))
    ∀ g : H2 (Canon.a K K' ν β₀),
      (β₀ • deriv (fun t => (dom0Incl ha₀).comp (Canon.rieszDom K K' ν β₀ hν1 hν2.le ha₀ c r t)) β₀) g =
        (β₀ • deriv ell_dom β₀) g • Phi₀ +
        ell_dom β₀ g • dom0Incl ha₀ (β₀ • deriv Phi_dom β₀)
  hdiff_real :
    let Phi_dom := fun t => ((n_fn t : ℝ) : ℂ) • Canon.movingUnitCol K K' ν β₀ ha₀
      (Canon.rieszDom K K' ν β₀ hν1 hν2.le ha₀ c r) (dom0OfDom ha₀ phi₀) t
    dom0StarL ha₀ (β₀ • deriv Phi_dom β₀) = β₀ • deriv Phi_dom β₀

/-- Shrinking a `SingleOuterModeAt` bundle to a smaller positive radius `δ' ≤ δ`. -/
lemma SingleOuterModeAt.mono {ν β₀ r δ δ' : ℝ} {c : ℂ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν < 1}
    {ha₀ : 0 < Canon.a K K' ν β₀} {lam_fn n_fn : ℝ → ℝ}
    {phi₀ : (ouDomain ha₀).prod (ouDomain ha₀)}
    {phi_nat : ∀ (t : ℝ) (hat : 0 < Canon.a K K' ν t), (ouDomain hat).prod (ouDomain hat)}
    (H : SingleOuterModeAt K K' β₀ hν1 hν2 ha₀ c r lam_fn n_fn phi₀ phi_nat δ)
    (hδ' : 0 < δ') (hle : δ' ≤ δ) :
    SingleOuterModeAt K K' β₀ hν1 hν2 ha₀ c r lam_fn n_fn phi₀ phi_nat δ' where
  hδ := hδ'
  hlam_cd := H.hlam_cd.mono (Metric.ball_subset_ball hle)
  hPi_cd := H.hPi_cd.mono (Metric.ball_subset_ball hle)
  hphi_cd := H.hphi_cd.mono (Metric.ball_subset_ball hle)
  hPhi_cd := H.hPhi_cd.mono (Metric.ball_subset_ball hle)
  hell_cd := H.hell_cd.mono (Metric.ball_subset_ball hle)
  hPi_0 := H.hPi_0
  hphi_0 := H.hphi_0
  hPhi_0 := H.hPhi_0
  hell_0 := H.hell_0
  hPi_star0 := H.hPi_star0
  hball := fun t ht => H.hball t (Metric.ball_subset_ball hle ht)
  henv := by
    obtain ⟨C, hC0, hC⟩ := H.henv
    exact ⟨C, hC0, fun t ht x hx => hC t (Metric.ball_subset_ball hle ht) x hx⟩
  hdiff_row := H.hdiff_row
  hdiff_col := H.hdiff_col
  hdiff_cancel := H.hdiff_cancel
  hdiff_norm := H.hdiff_norm
  hdiff_proj := H.hdiff_proj
  hdiff_real := H.hdiff_real

set_option maxHeartbeats 2800000 in
/-- **Generic single outer mode local `C¹` construction**: runs the Neumann fixed-base resolvent
perturbation on `sphere (c : ℂ) r`, proves tail boundedness + reverse cross-space embedding via
`outer_fixedBase_tail_embed`, identifies the eigenvalue branch with `lam_fn`, normalizes by
`moving_gauss_norm_sq_C1`, and derives all differentiated row/column/norm/projection identities
at `β₀`. -/
private lemma single_outer_mode_C1 {ν β₀ δ_in r R : ℝ} {c : ℂ}
    (hc_real : conj c = c)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (ha₀ : 0 < Canon.a K K' ν β₀) (ha800 : 800 ≤ Canon.a K K' ν β₀)
    (hδ_in : 0 < δ_in) (hr : 0 < r) (hR4 : 4 ≤ R)
    {z₀ : ℂ} (hz₀ : z₀ ∈ nonEig (Canon.L K K' ν β₀ hν1 hν2.le ha₀))
    {K_op Kd_op : ℝ → H2 (Canon.a K K' ν β₀) →L[ℂ] H2 (Canon.a K K' ν β₀)}
    (hK_eq : ∀ t g, K_op t g =
      driftFamily ha₀ hν1 hν2.le (Canon.prof K K' ν β₀).Vm (Canon.prof K K' ν β₀).Bm
        ((Canon.prof K K' ν β₀).Cm (lt_of_lt_of_le (by norm_num) hν1))
        ((Canon.prof K K' ν β₀).Rm (lt_of_lt_of_le (by norm_num) hν1))
        (ProfileC1.refA K K' ν) (physMultPert K K' ν β₀ ha₀) t
        ⟨Canon.res K K' ν β₀ hν1 hν2.le ha₀ z₀ g,
          (res_isResolventOn hν1 hν2.le ha₀).mem z₀ hz₀ g⟩ -
      Canon.L K K' ν β₀ hν1 hν2.le ha₀
        ⟨Canon.res K K' ν β₀ hν1 hν2.le ha₀ z₀ g,
          (res_isResolventOn hν1 hν2.le ha₀).mem z₀ hz₀ g⟩)
    (hK0 : K_op β₀ = 0)
    (hKd_ev : ∀ᶠ t in 𝓝 β₀, HasDerivAt K_op (Kd_op t) t)
    (hKdc_ev : ∀ᶠ t in 𝓝 β₀, ContinuousAt Kd_op t)
    (hL_hd : HasDerivAt (Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀)
      (Canon.LdomDeriv K K' ν β₀ ha₀ β₀) β₀)
    (hA_cd : ContDiffOn ℝ 1 (Canon.a K K' ν) (ball β₀ δ_in))
    (hball_env : ∀ t ∈ ball β₀ δ_in,
      0 < Canon.a K K' ν t ∧
      (7 / 8 : ℝ) * Canon.a K K' ν β₀ ≤ Canon.a K K' ν t ∧
      Canon.a K K' ν t ≤ (9 / 8 : ℝ) * Canon.a K K' ν β₀ ∧
      |Canon.mu K K' ν t| ≤ 1 ∧
      IsCanonProf K K' ν t (Canon.prof K K' ν t) ∧
      (∀ ξ : Ici (0 : ℝ), ProfileC1.refEBcf K K' ν t ξ = ProfileC1.refE K K' ν t ξ) ∧
      (∀ ξ : Ici (0 : ℝ), ProfileC1.refRBcf K K' ν t ξ = ProfileC1.refR K K' ν t ξ) ∧
      (∀ ξ ≥ 0, 0 ≤ ProfileC1.refF K K' ν t ξ) ∧
      (∀ x ≥ R, ProfileC1.refE K K' ν t x ≤ 1) ∧
      (∀ x ≥ R, ProfileC1.refE K K' ν t x * ProfileC1.refF K K' ν t x ≤ 1))
    {lam_fn n_fn : ℝ → ℝ}
    (hn_cd : ContDiffOn ℝ 1 n_fn (ball β₀ δ_in))
    (hn_pos : ∀ t ∈ ball β₀ δ_in, 0 < n_fn t)
    (hS : sphere c r ⊆ nonEig (Canon.L K K' ν β₀ hν1 hν2.le ha₀))
    (hrank0 : Module.finrank ℂ (LinearMap.range
      (rieszP (Canon.res K K' ν β₀ hν1 hν2.le ha₀) c r :
        H2 (Canon.a K K' ν β₀) →ₗ[ℂ] H2 (Canon.a K K' ν β₀))) = 1)
    (hlam0_in : dist (lam_fn β₀ : ℂ) c < r)
    (honly0 : ∀ (u : (ouDomain ha₀).prod (ouDomain ha₀)) (μ : ℂ),
      (u : H2 (Canon.a K K' ν β₀)) ≠ 0 →
      Canon.L K K' ν β₀ hν1 hν2.le ha₀ u = μ • (u : H2 (Canon.a K K' ν β₀)) →
      dist μ c < r → μ = (lam_fn β₀ : ℂ))
    {phi₀ : (ouDomain ha₀).prod (ouDomain ha₀)}
    (hphi0_eig : Canon.L K K' ν β₀ hν1 hν2.le ha₀ phi₀ =
      (lam_fn β₀ : ℂ) • (phi₀ : H2 (Canon.a K K' ν β₀)))
    (hphi0_star : star (phi₀ : H2 (Canon.a K K' ν β₀)) = phi₀)
    (hphi0_hilb : hilbNormSq (phi₀ : H2 (Canon.a K K' ν β₀)) = 1)
    (phi_nat : ∀ (t : ℝ) (hat : 0 < Canon.a K K' ν t), (ouDomain hat).prod (ouDomain hat))
    (hlam_ge : ∀ μ : ℝ, dist (μ : ℂ) c < r → (3 / 4 : ℝ) * Canon.a K K' ν β₀ ≤ μ)
    (hident_lam : ∀ t ∈ ball β₀ δ_in, ∀ ha_t : 0 < Canon.a K K' ν t, ∀ μ : ℝ,
      dist (μ : ℂ) c < r →
      (∃ w : (ouDomain ha_t).prod (ouDomain ha_t), (w : H2 (Canon.a K K' ν t)) ≠ 0 ∧
        Canon.L K K' ν t hν1 hν2.le ha_t w = (μ : ℂ) • (w : H2 (Canon.a K K' ν t))) →
      μ = lam_fn t)
    (hident_phi : ∀ t ∈ ball β₀ δ_in, ∀ ha_t : 0 < Canon.a K K' ν t,
      ∀ w : (ouDomain ha_t).prod (ouDomain ha_t),
        (w : H2 (Canon.a K K' ν t)) ≠ 0 →
        star (w : H2 (Canon.a K K' ν t)) = w →
        Canon.L K K' ν t hν1 hν2.le ha_t w = (lam_fn t : ℂ) • (w : H2 (Canon.a K K' ν t)) →
        ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
          (w : H2 (Canon.a K K' ν t)) =
            ((s * hilbNorm (w : H2 (Canon.a K K' ν t)) : ℝ) : ℂ) •
              (phi_nat t ha_t : H2 (Canon.a K K' ν t))) :
    ∃ δ : ℝ, SingleOuterModeAt K K' β₀ hν1 hν2 ha₀ c r lam_fn n_fn phi₀ phi_nat δ := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  let a₀ := Canon.a K K' ν β₀
  let H₀ := H2 a₀
  let L₀ := Canon.L K K' ν β₀ hν1 hν2.le ha₀
  let R₀ := Canon.res K K' ν β₀ hν1 hν2.le ha₀
  let Pr₀ := Canon.prof K K' ν β₀
  have HR₀ := res_isResolventOn (K := K) (K' := K') hν1 hν2.le ha₀
  have hU₀ := nonEig_L_isOpen (K := K) (K' := K') hν1 hν2.le ha₀
  have hR₀d := res_differentiableOn (K := K) (K' := K') hν1 hν2.le ha₀
  have hcpt₀ := res_isCompact (K := K) (K' := K') hν1 hν2.le ha₀
  have hRc : ContinuousOn R₀ (sphere c r) := hR₀d.continuousOn.mono hS
  have hGc : ContinuousOn (fun z => 1 + (z₀ - z) • R₀ z) (sphere c r) :=
    continuousOn_const.add ((continuousOn_const.sub continuousOn_id).smul hRc)
  let R₀_dom : H₀ →L[ℂ] dom0Submodule ha₀ := dom0Lift ha₀ (R₀ z₀) (HR₀.mem z₀ hz₀)
  let Tβ : ℝ → ((ouDomain ha₀).prod (ouDomain ha₀) →ₗ[ℂ] H₀) :=
    driftFamily ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0)
      (ProfileC1.refA K K' ν) (physMultPert K K' ν β₀ ha₀)
  have hLdom_Tβ : ∀ t w, Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t w = Tβ t (dom0ToDom ha₀ w) := fun t w =>
    physOpDom_apply_eq_driftFamily K K' β₀ ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0) t w
  -- Step 1: Neumann perturbation on `sphere c r`
  have hP_c1 := leftPertInt_C1 hr hGc hRc z₀ hK0 hKd_ev hKdc_ev
  have hfr := rieszP_pert_eventually_finrank HR₀ hU₀ hR₀d hcpt₀ hr hS hz₀ hK_eq
    hKd_ev.self_of_nhds.continuousAt hK0
  obtain ⟨δ_e, hδ_e, μ_c, hμ_cd, hμ_spec⟩ :=
    rank_one_eigen_C1 HR₀ hU₀ hR₀d hcpt₀ hr hS hrank0 hz₀ hK_eq hK0 hKd_ev hKdc_ev
  obtain ⟨δ_1, hδ_1, hball_1⟩ := Metric.eventually_nhds_iff.mp (hP_c1.and hfr)
  let δ₁ : ℝ := min (min δ_in δ_e) δ_1
  have hδ₁ : 0 < δ₁ := lt_min (lt_min hδ_in hδ_e) hδ_1
  have hsub_in : ball β₀ δ₁ ⊆ ball β₀ δ_in := Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
  have hsub_e : ball β₀ δ₁ ⊆ ball β₀ δ_e := Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))
  have hsub_1 : ball β₀ δ₁ ⊆ ball β₀ δ_1 := Metric.ball_subset_ball (min_le_right _ _)
  let Pi_dom : ℝ → H₀ →L[ℂ] dom0Submodule ha₀ := Canon.rieszDom K K' ν β₀ hν1 hν2.le ha₀ c r
  -- Identify `Rdom t z` and `Pi_dom t` with the Neumann perturbation formulas on `ball β₀ δ₁`
  have hPi_eq_pert : ∀ t ∈ ball β₀ δ₁,
      Pi_dom t = R₀_dom.comp (leftPertInt (fun z => 1 + (z₀ - z) • R₀ z) R₀ (K_op t) z₀ c r) := by
    intro t ht
    obtain ⟨_, hsm, _, _⟩ := hball_1 (Metric.mem_ball.mp (hsub_1 ht))
    refine rieszDom_eq_leftPertInt hν1 hν2.le ha₀ hr.le R₀_dom (K_op t) hRc
      (fun z hz => (hsm z hz).trans (by norm_num)) fun z hz => ?_
    have hsm1 : ‖relComp R₀ (K_op t) z₀ z‖ < 1 := (hsm z hz).trans (by norm_num)
    have hres := pert_isResolventOn HR₀ hz₀ (hK_eq t)
    have hz_mem : z ∈ {w | w ∈ nonEig L₀ ∧ IsUnit (1 - relComp R₀ (K_op t) z₀ w)} :=
      ⟨hS hz, isUnit_one_sub_of_norm_lt_one hsm1⟩
    let B : H₀ →L[ℂ] dom0Submodule ha₀ :=
      R₀_dom.comp ((1 + (z₀ - z) • R₀ z) * Ring.inverse (1 - relComp R₀ (K_op t) z₀ z))
    have hB_incl : (dom0Incl ha₀).comp B = pertRes R₀ (K_op t) z₀ z := by
      dsimp only [B, R₀_dom]
      rw [← ContinuousLinearMap.comp_assoc, dom0Incl_comp_dom0Lift]
      exact (pertRes_rebase HR₀ hz₀ (hS hz) (K_op t)).symm
    refine Rdom_eq_of_two_sided_inv hν1 hν2.le ha₀ (fun g => ?_) (fun w => ?_)
    · have hi : dom0Incl ha₀ (B g) = pertRes R₀ (K_op t) z₀ z g :=
        congrArg (fun A : H₀ →L[ℂ] H₀ => A g) hB_incl
      rw [hLdom_Tβ, hi]
      have hto : dom0ToDom ha₀ (B g) = ⟨pertRes R₀ (K_op t) z₀ z g, hres.mem z hz_mem g⟩ := Subtype.ext hi
      rw [hto]; exact hres.right z hz_mem g
    · apply dom0Incl_injective ha₀
      have hi : dom0Incl ha₀ (B (z • dom0Incl ha₀ w - Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t w)) =
          pertRes R₀ (K_op t) z₀ z (z • dom0Incl ha₀ w - Tβ t (dom0ToDom ha₀ w)) := by
        rw [hLdom_Tβ]; exact congrArg (fun A : H₀ →L[ℂ] H₀ => A _) hB_incl
      rw [hi]; exact hres.left z hz_mem (dom0ToDom ha₀ w)
  -- `ContDiffOn ℝ 1 Pi_dom (ball β₀ δ₁)`
  have hPi_cd1 : ContDiffOn ℝ 1 Pi_dom (ball β₀ δ₁) := by
    have hcd : ContDiffOn ℝ 1 (fun t =>
        R₀_dom.comp (leftPertInt (fun z => 1 + (z₀ - z) • R₀ z) R₀ (K_op t) z₀ c r)) (ball β₀ δ₁) := by
      rw [contDiffOn_one_iff_derivWithin isOpen_ball.uniqueDiffOn]
      refine ⟨fun t ht => ?_, ?_⟩
      · obtain ⟨⟨hd, _⟩, _⟩ := hball_1 (Metric.mem_ball.mp (hsub_1 ht))
        exact (hasDerivAt_comp_left_clm R₀_dom hd).differentiableAt.differentiableWithinAt
      · intro t ht
        have hcomp : ContinuousAt (fun s => R₀_dom.comp (deriv (fun τ =>
            leftPertInt (fun z => 1 + (z₀ - z) • R₀ z) R₀ (K_op τ) z₀ c r) s)) t := by
          obtain ⟨⟨_, hc⟩, _⟩ := hball_1 (Metric.mem_ball.mp (hsub_1 ht))
          have hclm : Continuous (fun A : H₀ →L[ℂ] H₀ => R₀_dom.comp A) :=
            (ContinuousLinearMap.compL ℂ H₀ H₀ (dom0Submodule ha₀) R₀_dom).continuous
          have heq : (fun s => deriv (fun τ =>
              leftPertInt (fun z => 1 + (z₀ - z) • R₀ z) R₀ (K_op τ) z₀ c r) s) =ᶠ[𝓝 t]
              fun s => (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(c, r),
                (1 + (z₀ - z) • R₀ z) * Ring.inverse (1 - relComp R₀ (K_op s) z₀ z) *
                  relComp R₀ (Kd_op s) z₀ z * Ring.inverse (1 - relComp R₀ (K_op s) z₀ z) := by
            filter_upwards [isOpen_ball.mem_nhds ht] with s hs
            exact (hball_1 (Metric.mem_ball.mp (hsub_1 hs))).1.1.deriv
          exact (hclm.continuousAt.comp (hc.congr heq.symm))
        have heq2 : derivWithin (fun s => R₀_dom.comp (leftPertInt (fun z => 1 + (z₀ - z) • R₀ z) R₀ (K_op s) z₀ c r)) (ball β₀ δ₁) =ᶠ[𝓝 t]
            fun s => R₀_dom.comp (deriv (fun τ => leftPertInt (fun z => 1 + (z₀ - z) • R₀ z) R₀ (K_op τ) z₀ c r) s) := by
          filter_upwards [isOpen_ball.mem_nhds ht] with s hs
          have hd := (hball_1 (Metric.mem_ball.mp (hsub_1 hs))).1.1
          rw [(hasDerivAt_comp_left_clm R₀_dom hd).hasDerivWithinAt.derivWithin (isOpen_ball.uniqueDiffOn s hs), hd.deriv]
        exact (hcomp.congr heq2.symm).continuousWithinAt
    exact hcd.congr hPi_eq_pert
  -- Step 2: `μ_c t` is real on `ball β₀ δ₁`, and `Pi_dom t` satisfies full rank-1 projection props
  have hμ_real : ∀ t ∈ ball β₀ δ₁, (μ_c t).im = 0 := fun t ht => by
    obtain ⟨_, _, hμ_in, ⟨u, hu_ne, hu_eig⟩, hμ_only⟩ := hμ_spec t (hsub_e ht)
    let u_star : dom0Submodule ha₀ := dom0StarL ha₀ (dom0OfDom ha₀ u)
    have hus_ne : dom0Incl ha₀ u_star ≠ 0 := by
      rw [dom0Incl_dom0StarL, dom0Incl_dom0OfDom]
      intro h0
      have hst0 : star (0 : H₀) = 0 := by simpa using Prod_Lp_star_smul (a := a₀) 0 (0 : H₀)
      have h1 := congrArg star h0
      rw [star_star, hst0] at h1
      exact hu_ne h1
    have hus_eig : Tβ t (dom0ToDom ha₀ u_star) = conj (μ_c t) • dom0Incl ha₀ u_star := by
      rw [← hLdom_Tβ]
      change Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t (dom0StarL ha₀ (dom0OfDom ha₀ u)) = _
      unfold Canon.Ldom
      rw [physOpDom_dom0StarL]
      have h1 : Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t (dom0OfDom ha₀ u) = μ_c t • (u : H₀) := by
        rw [hLdom_Tβ]; exact hu_eig
      change star (Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t (dom0OfDom ha₀ u)) = _
      rw [h1, Prod_Lp_star_smul, dom0Incl_dom0StarL, dom0Incl_dom0OfDom]
    have hconj_in : dist (conj (μ_c t)) c < r := by
      rw [dist_eq_norm, ← hc_real, ← map_sub, Complex.norm_conj, ← dist_eq_norm]
      exact hμ_in
    have hceq : conj (μ_c t) = μ_c t := hμ_only (dom0ToDom ha₀ u_star) (conj (μ_c t)) hus_ne hus_eig hconj_in
    have him := congrArg Complex.im hceq; simp only [Complex.conj_im] at him; linarith
  have hPi_props1 : ∀ t ∈ ball β₀ δ₁,
      (∀ g, Pi_dom t (dom0Incl ha₀ (Pi_dom t g)) = Pi_dom t g) ∧
      (∀ g, Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t (Pi_dom t g) = ((μ_c t).re : ℂ) • dom0Incl ha₀ (Pi_dom t g)) ∧
      (∀ w : dom0Submodule ha₀, Pi_dom t (Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t w) =
        ((μ_c t).re : ℂ) • Pi_dom t (dom0Incl ha₀ w)) ∧
      (∀ w : dom0Submodule ha₀, Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t w = ((μ_c t).re : ℂ) • dom0Incl ha₀ w →
        Pi_dom t (dom0Incl ha₀ w) = w) ∧
      Module.finrank ℂ (LinearMap.range (((dom0Incl ha₀).comp (Pi_dom t)) : H₀ →ₗ[ℂ] H₀)) = 1 := by
    intro t ht
    obtain ⟨hsub, hfr1, hμ_in, _, hμ_only⟩ := hμ_spec t (hsub_e ht)
    have hμ_eq : ((μ_c t).re : ℂ) = μ_c t := Complex.ext rfl (by simp [hμ_real t ht])
    have hP_incl : (dom0Incl ha₀).comp (Pi_dom t) = rieszP (pertRes R₀ (K_op t) z₀) c r := by
      rw [hPi_eq_pert t ht, rieszP_pert_rebase HR₀ hr hz₀ hS hRc fun z hz => (hsub hz).2]
      dsimp only [R₀_dom]; rw [← ContinuousLinearMap.comp_assoc, dom0Incl_comp_dom0Lift]; rfl
    obtain ⟨h1, h2, h3, h4⟩ := central_proj_full_props ha₀ (hLdom_Tβ t) HR₀ hU₀ hR₀d hcpt₀ hz₀ hr
      (hK_eq t) hsub hfr1 (by rwa [hμ_eq]) (fun w z hw1 hw2 hw3 => (hμ_only w z hw1 hw2 hw3).trans hμ_eq.symm) hP_incl
    exact ⟨h1, h2, h3, h4, by rw [hP_incl]; exact hfr1⟩
  -- Step 3: Real `C¹` section `V_re t = movingRealSection ha₀ Pi_dom (dom0OfDom ha₀ phi₀) t`
  let V_re : ℝ → dom0Submodule ha₀ := movingRealSection ha₀ Pi_dom (dom0OfDom ha₀ phi₀)
  have hPi_0 : (dom0Incl ha₀).comp (Pi_dom β₀) = rieszP R₀ c r :=
    rieszDom_self hν1 hν2.le ha₀ hr.le hS
  have hphi0_ne : (phi₀ : H₀) ≠ 0 := by
    intro h0; rw [h0, (hilbNormSq_eq_zero_iff 0).mpr rfl] at hphi0_hilb; norm_num at hphi0_hilb
  have hPi0_phi0 : Pi_dom β₀ (phi₀ : H₀) = dom0OfDom ha₀ phi₀ := by
    obtain ⟨-, -, -, -, -, hfix0, -⟩ := riesz_package HR₀ hU₀ hR₀d hcpt₀ hr hS
    apply dom0Incl_injective ha₀
    have h1 := congrArg (fun A : H₀ →L[ℂ] H₀ => A (phi₀ : H₀)) hPi_0
    simp only [ContinuousLinearMap.comp_apply] at h1
    rw [h1, dom0Incl_dom0OfDom]
    exact hfix0 phi₀ (lam_fn β₀ : ℂ) hphi0_eig hlam0_in
  have hVre_0 : V_re β₀ = dom0OfDom ha₀ phi₀ := by
    have hst0 : dom0StarL ha₀ (dom0OfDom ha₀ phi₀) = dom0OfDom ha₀ phi₀ :=
      dom0Incl_injective ha₀ (by rw [dom0Incl_dom0StarL, dom0Incl_dom0OfDom, hphi0_star])
    unfold V_re movingRealSection
    rw [dom0Incl_dom0OfDom, hPi0_phi0, hst0, ← two_smul ℂ (dom0OfDom ha₀ phi₀), smul_smul]; norm_num
  have hVre_cd1 : ContDiffOn ℝ 1 V_re (ball β₀ δ₁) := by
    let symL : dom0Submodule ha₀ →L[ℝ] dom0Submodule ha₀ :=
      (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (dom0Submodule ha₀) + dom0StarL ha₀)
    have hsec : ContDiffOn ℝ 1 (fun t => Pi_dom t (dom0Incl ha₀ (dom0OfDom ha₀ phi₀))) (ball β₀ δ₁) := by
      let evL : (H₀ →L[ℂ] dom0Submodule ha₀) →L[ℝ] dom0Submodule ha₀ :=
        (ContinuousLinearMap.apply ℂ (dom0Submodule ha₀)
          (dom0Incl ha₀ (dom0OfDom ha₀ phi₀)) : (H₀ →L[ℂ] dom0Submodule ha₀) →L[ℂ] dom0Submodule ha₀).restrictScalars ℝ
      exact evL.contDiff.comp_contDiffOn hPi_cd1
    have heq : V_re = fun t => symL (Pi_dom t (dom0Incl ha₀ (dom0OfDom ha₀ phi₀))) := funext fun t => by
      unfold V_re movingRealSection
      simp only [symL, smul_apply, add_apply, ContinuousLinearMap.id_apply]
      exact dom0Incl_injective ha₀ (by rw [map_smul, (dom0Incl ha₀).map_smul_of_tower, Complex.coe_smul]; rfl)
    rw [heq]; exact symL.contDiff.comp_contDiffOn hsec
  -- Inner-product functional `F g = ⟨phi₀.1, g.1⟩ + ⟨phi₀.2, g.2⟩` (`F phi₀ = 1`)
  let F : H₀ →L[ℂ] ℂ :=
    (innerSL ℂ (phi₀ : H₀).1).comp (ContinuousLinearMap.fst ℂ _ _) +
    (innerSL ℂ (phi₀ : H₀).2).comp (ContinuousLinearMap.snd ℂ _ _)
  have hF_apply : ∀ g : H₀, F g = inner ℂ (phi₀ : H₀).1 g.1 + inner ℂ (phi₀ : H₀).2 g.2 := fun _ => rfl
  have hF_phi0 : F (phi₀ : H₀) = 1 := by
    rw [hF_apply, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
    change ((‖(phi₀ : H₀).1‖ : ℂ) ^ 2) + ((‖(phi₀ : H₀).2‖ : ℂ) ^ 2) = 1; norm_cast
  -- Shrink to `ball β₀ δ₂` where `0 < (F (dom0Incl (V_re t))).re` AND `‖V_re t‖ ≤ ‖V_re β₀‖ + 1`
  have hVre_cont0 : ContinuousAt V_re β₀ :=
    (hVre_cd1.contDiffAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₁))).continuousAt
  have hF_re_ev : ∀ᶠ t in 𝓝 β₀, 0 < (F (dom0Incl ha₀ (V_re t))).re := by
    have hc : ContinuousAt (fun t => (F (dom0Incl ha₀ (V_re t))).re) β₀ :=
      Complex.continuous_re.continuousAt.comp ((F.comp (dom0Incl ha₀)).continuous.continuousAt.comp hVre_cont0)
    have hpos0 : 0 < (F (dom0Incl ha₀ (V_re β₀))).re := by
      rw [hVre_0, dom0Incl_dom0OfDom, hF_phi0, Complex.one_re]; exact zero_lt_one
    exact hc.eventually (lt_mem_nhds hpos0)
  have hVre_bd_ev : ∀ᶠ t in 𝓝 β₀, ‖V_re t‖ ≤ ‖V_re β₀‖ + 1 :=
    (continuous_norm.continuousAt.comp hVre_cont0).eventually (ge_mem_nhds (lt_add_one _))
  obtain ⟨δ_2, hδ_2, hball_2⟩ := Metric.eventually_nhds_iff.mp (hF_re_ev.and hVre_bd_ev)
  let δ₂ : ℝ := min δ₁ δ_2
  have hδ₂ : 0 < δ₂ := lt_min hδ₁ hδ_2
  have hsub2_1 : ball β₀ δ₂ ⊆ ball β₀ δ₁ := Metric.ball_subset_ball (min_le_left _ _)
  have hsub2_2 : ball β₀ δ₂ ⊆ ball β₀ δ_2 := Metric.ball_subset_ball (min_le_right _ _)
  -- Step 4: On `ball β₀ δ₂`, `V_re t` is a nonzero real eigenvector of `Ldom t` for `(μ_c t).re`,
  -- so `outer_fixedBase_tail_embed` gives uniform pointwise envelope AND identifies `(μ_c t).re = lam_fn t`!
  let C_V : ℝ := 2 * Real.sqrt 2 * (1 + Real.sqrt 2) * Real.exp (a₀ * (R + 1) ^ 2 / 4) * (‖V_re β₀‖ + 1)
  have hCV0 : 0 ≤ C_V := by dsimp only [C_V]; positivity
  have hprof₀_t := (hball_env β₀ (Metric.mem_ball_self hδ_in))
  have hVre_embed : ∀ t ∈ ball β₀ δ₂,
      dom0Incl ha₀ (V_re t) ≠ 0 ∧
      Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t (V_re t) = ((μ_c t).re : ℂ) • dom0Incl ha₀ (V_re t) ∧
      (μ_c t).re = lam_fn t ∧
      (∀ x ≥ 0, ‖ouRep ha₀ (dom0Incl ha₀ (V_re t)).1 x‖ ≤ C_V ∧
        ‖ouRep ha₀ (dom0Incl ha₀ (V_re t)).2 x‖ ≤ C_V) ∧
      (∀ ha_t : 0 < Canon.a K K' ν t,
        ∃ W : (ouDomain ha_t).prod (ouDomain ha_t),
          (W : H2 (Canon.a K K' ν t)) ≠ 0 ∧
          star (W : H2 (Canon.a K K' ν t)) = W ∧
          Canon.L K K' ν t hν1 hν2.le ha_t W = (lam_fn t : ℂ) • (W : H2 (Canon.a K K' ν t)) ∧
          (∀ x ≥ 0, ouRep ha_t (W : H2 (Canon.a K K' ν t)).1 x = ouRep ha₀ (dom0Incl ha₀ (V_re t)).1 x) ∧
          (∀ x ≥ 0, ouRep ha_t (W : H2 (Canon.a K K' ν t)).2 x = ouRep ha₀ (dom0Incl ha₀ (V_re t)).2 x)) := by
    intro t ht
    have ht1 : t ∈ ball β₀ δ₁ := hsub2_1 ht
    have ht_in : t ∈ ball β₀ δ_in := hsub_in ht1
    obtain ⟨hFpos, hVnorm⟩ := hball_2 (Metric.mem_ball.mp (hsub2_2 ht))
    have hVne : dom0Incl ha₀ (V_re t) ≠ 0 := fun h0 => by
      rw [h0, map_zero, Complex.zero_re] at hFpos; exact lt_irrefl 0 hFpos
    have hVeig : Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t (V_re t) = ((μ_c t).re : ℂ) • dom0Incl ha₀ (V_re t) := by
      have hrg := (hPi_props1 t ht1).2.1 (dom0Incl ha₀ (dom0OfDom ha₀ phi₀))
      unfold V_re movingRealSection Canon.Ldom
      rw [map_smul, map_add, physOpDom_dom0StarL]
      change (((1 / 2 : ℝ) : ℂ)) •
        (Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t (Pi_dom t (dom0Incl ha₀ (dom0OfDom ha₀ phi₀))) +
          star (Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t (Pi_dom t (dom0Incl ha₀ (dom0OfDom ha₀ phi₀))))) = _
      rw [hrg, Prod_Lp_star_smul, Complex.conj_ofReal, ← dom0Incl_dom0StarL, ← smul_add, smul_comm]
      simp only [map_smul, map_add]
    obtain ⟨hat_pos, hat_lo, _, hmu_t, hprof_t, hEt, hRt, hFt_nn, hfar_E, hfar_EF⟩ := hball_env t ht_in
    have hμ_in : dist (((μ_c t).re : ℂ)) c < r := by
      have hμ_eq : ((μ_c t).re : ℂ) = μ_c t := Complex.ext rfl (by simp [hμ_real t ht1])
      rw [hμ_eq]; exact (hμ_spec t (hsub_e ht1)).2.2.1
    obtain ⟨hunif, ⟨W, hW_ne, hW_star, hW_eig, hW1, hW2⟩⟩ :=
      outer_fixedBase_tail_embed hν1 hν2.le ha₀ hat_pos ha800 hat_lo
        (hlam_ge (μ_c t).re hμ_in) hmu_t hR4 hprof₀_t.2.2.2.2.1 hprof_t
        hprof₀_t.2.2.2.2.2.1 hprof₀_t.2.2.2.2.2.2.1 hEt hRt hFt_nn hfar_E hfar_EF
        (V_re t) hVne (dom0StarL_movingRealSection ha₀ Pi_dom (dom0OfDom ha₀ phi₀) t) hVeig
    have hμ_lam : (μ_c t).re = lam_fn t := hident_lam t ht_in hat_pos (μ_c t).re hμ_in ⟨W, hW_ne, hW_eig⟩
    refine ⟨hVne, hVeig, hμ_lam, fun x hx => ?_, fun ha_t => ?_⟩
    · have hc_nn : 0 ≤ 2 * Real.sqrt 2 * (1 + Real.sqrt 2) * Real.exp (a₀ * (R + 1) ^ 2 / 4) := by positivity
      exact ⟨(hunif x hx).1.trans (mul_le_mul_of_nonneg_left hVnorm hc_nn),
        (hunif x hx).2.trans (mul_le_mul_of_nonneg_left hVnorm hc_nn)⟩
    · exact ⟨W, hW_ne, hW_star, by rwa [← hμ_lam], hW1, hW2⟩
  -- `ContDiffOn ℝ 1 lam_fn (ball β₀ δ₂)`!
  have hlam_cd2 : ContDiffOn ℝ 1 lam_fn (ball β₀ δ₂) :=
    (Complex.reCLM.contDiff.comp_contDiffOn (hμ_cd.mono (hsub2_1.trans hsub_e))).congr
      fun t ht => (hVre_embed t ht).2.2.1.symm
  -- Step 5: Moving Gaussian norm `N₂(t) = movingNormSq ... t (V_re t)` is `C¹` via `moving_gauss_norm_sq_C1`
  have hVre_H_cd : ContDiffOn ℝ 1 (fun t => dom0Incl ha₀ (V_re t)) (ball β₀ δ₂) :=
    contDiffOn_clm_map (dom0Incl ha₀) (hVre_cd1.mono hsub2_1)
  have hV1_cd : ContDiffOn ℝ 1 (fun t => (dom0Incl ha₀ (V_re t)).1) (ball β₀ δ₂) :=
    contDiffOn_clm_map (ContinuousLinearMap.fst ℂ _ _) hVre_H_cd
  have hV2_cd : ContDiffOn ℝ 1 (fun t => (dom0Incl ha₀ (V_re t)).2) (ball β₀ δ₂) :=
    contDiffOn_clm_map (ContinuousLinearMap.snd ℂ _ _) hVre_H_cd
  have hV1_mem : ∀ t ∈ ball β₀ δ₂, (dom0Incl ha₀ (V_re t)).1 ∈ formDomain ha₀ := fun t _ =>
    mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp (dom0ToDom ha₀ (V_re t)).2).1⟩
  have hV2_mem : ∀ t ∈ ball β₀ δ₂, (dom0Incl ha₀ (V_re t)).2 ∈ formDomain ha₀ := fun t _ =>
    mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp (dom0ToDom ha₀ (V_re t)).2).2⟩
  obtain ⟨hN1_0, hN1_cd, hN1_hd⟩ := moving_gauss_norm_sq_C1 ha₀ hδ₂ hCV0
    (hA_cd.mono (hsub2_1.trans hsub_in)) rfl
    (fun t ht => by linarith only [(hball_env t (hsub_in (hsub2_1 ht))).2.1, ha₀])
    (fun t ht => by linarith only [(hball_env t (hsub_in (hsub2_1 ht))).2.2.1, ha₀])
    hV1_cd hV1_mem (fun t ht x hx => (hVre_embed t ht).2.2.2.1 x hx |>.1.trans (by nlinarith only [hCV0, hx]))
  obtain ⟨hN2_0, hN2_cd, hN2_hd⟩ := moving_gauss_norm_sq_C1 ha₀ hδ₂ hCV0
    (hA_cd.mono (hsub2_1.trans hsub_in)) rfl
    (fun t ht => by linarith only [(hball_env t (hsub_in (hsub2_1 ht))).2.1, ha₀])
    (fun t ht => by linarith only [(hball_env t (hsub_in (hsub2_1 ht))).2.2.1, ha₀])
    hV2_cd hV2_mem (fun t ht x hx => (hVre_embed t ht).2.2.2.1 x hx |>.2.trans (by nlinarith only [hCV0, hx]))
  have hNsq_eq : ∀ t ∈ ball β₀ δ₂,
      Canon.movingNormSq K K' ν β₀ ha₀ t (V_re t) =
        (∫ x in Ioi (0 : ℝ), ‖ouRep ha₀ (dom0Incl ha₀ (V_re t)).1 x‖ ^ 2 * gw (Canon.a K K' ν t) x) +
        (∫ x in Ioi (0 : ℝ), ‖ouRep ha₀ (dom0Incl ha₀ (V_re t)).2 x‖ ^ 2 * gw (Canon.a K K' ν t) x) := by
    intro t ht
    have hat_pos := (hball_env t (hsub_in (hsub2_1 ht))).1
    have hgw_int : IntegrableOn (gw (Canon.a K K' ν t)) (Ioi (0 : ℝ)) := by
      have hg := (integrable_exp_neg_mul_sq (by positivity : 0 < Canon.a K K' ν t / 2)).integrableOn (s := Ioi (0 : ℝ))
      exact hg.congr_fun (fun x _ => by simp only [gw]; congr 1; ring) measurableSet_Ioi
    have hi : ∀ (u : Lp ℂ 2 (ouMeasure a₀)), u ∈ formDomain ha₀ → (∀ x ≥ 0, ‖ouRep ha₀ u x‖ ≤ C_V) →
        IntegrableOn (fun x => ‖ouRep ha₀ u x‖ ^ 2 * gw (Canon.a K K' ν t) x) (Ioi (0 : ℝ)) := fun u hum hub => by
      have hm : AEStronglyMeasurable (fun x => ‖ouRep ha₀ u x‖ ^ 2 * gw (Canon.a K K' ν t) x)
          (volume.restrict (Ioi (0 : ℝ))) :=
        (((((ouRep_spec ha₀ hum).1.mono Ioi_subset_Ici_self).norm.pow 2).mul
          (by unfold gw; fun_prop : Continuous (gw (Canon.a K K' ν t))).continuousOn)).aestronglyMeasurable measurableSet_Ioi
      refine (hgw_int.const_mul (C_V ^ 2)).mono' hm ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => ?_))
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos _ x).le)]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hub x (mem_Ioi.mp hx).le) 2) (gw_pos _ x).le
    have h1 := hi _ (hV1_mem t ht) fun x hx => (hVre_embed t ht).2.2.2.1 x hx |>.1
    have h2 := hi _ (hV2_mem t ht) fun x hx => (hVre_embed t ht).2.2.2.1 x hx |>.2
    unfold Canon.movingNormSq
    rw [← integral_add h1 h2]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
  let N₂ : ℝ → ℝ := fun t => Canon.movingNormSq K K' ν β₀ ha₀ t (V_re t)
  have hN₂_cd : ContDiffOn ℝ 1 N₂ (ball β₀ δ₂) :=
    (hN1_cd.add hN2_cd).congr fun t ht => hNsq_eq t ht
  have hN₂_0 : N₂ β₀ = 1 := by
    dsimp only [N₂]; rw [movingNormSq_self ha₀, hVre_0, dom0Incl_dom0OfDom]; exact hphi0_hilb
  -- Shrink to `ball β₀ δ` where `0 < 1 / 2 < N₂ t`
  have hN₂_pos_ev : ∀ᶠ t in 𝓝 β₀, (1 / 2 : ℝ) < N₂ t :=
    ((hN₂_cd.contDiffAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₂))).continuousAt).eventually
      (lt_mem_nhds (by rw [hN₂_0]; norm_num))
  obtain ⟨δ_3, hδ_3, hball_3⟩ := Metric.eventually_nhds_iff.mp hN₂_pos_ev
  let δ : ℝ := min δ₂ δ_3
  have hδ : 0 < δ := lt_min hδ₂ hδ_3
  have hsub_2 : ball β₀ δ ⊆ ball β₀ δ₂ := Metric.ball_subset_ball (min_le_left _ _)
  have hsub_3 : ball β₀ δ ⊆ ball β₀ δ_3 := Metric.ball_subset_ball (min_le_right _ _)
  have hN₂_half : ∀ t ∈ ball β₀ δ, (1 / 2 : ℝ) < N₂ t := fun t ht => hball_3 (Metric.mem_ball.mp (hsub_3 ht))
  -- Step 6: `C¹` of `phi_dom`, `Phi_dom`, `ell_dom` and all pointwise properties on `ball β₀ δ`
  let phi_dom : ℝ → dom0Submodule ha₀ := Canon.movingUnitCol K K' ν β₀ ha₀ Pi_dom (dom0OfDom ha₀ phi₀)
  let Phi_dom : ℝ → dom0Submodule ha₀ := fun t => ((n_fn t : ℝ) : ℂ) • phi_dom t
  let ell_dom : ℝ → H₀ →L[ℂ] ℂ := fun t => rankOneDual ((dom0Incl ha₀).comp (Pi_dom t)) (dom0Incl ha₀ (Phi_dom t))
  have hinv_sqrt_cd : ContDiffOn ℝ 1 (fun t => (Real.sqrt (N₂ t))⁻¹) (ball β₀ δ) :=
    ((hN₂_cd.mono hsub_2).sqrt fun t ht => (by linarith only [hN₂_half t ht] : N₂ t ≠ 0)).inv
      fun t ht => (Real.sqrt_pos.mpr (by linarith only [hN₂_half t ht])).ne'
  have hphi_cd : ContDiffOn ℝ 1 phi_dom (ball β₀ δ) := by
    have heq : phi_dom = fun t => (Real.sqrt (N₂ t))⁻¹ • V_re t := funext fun t => by
      unfold phi_dom Canon.movingUnitCol; dsimp only [N₂, V_re]
      exact dom0Incl_injective ha₀ (by rw [map_smul, (dom0Incl ha₀).map_smul_of_tower, Complex.coe_smul]; rfl)
    rw [heq]; exact hinv_sqrt_cd.smul (hVre_cd1.mono (hsub_2.trans hsub2_1))
  have hPhi_cd : ContDiffOn ℝ 1 Phi_dom (ball β₀ δ) := by
    have heq : Phi_dom = fun t => n_fn t • phi_dom t := funext fun t =>
      dom0Incl_injective ha₀ (by dsimp only [Phi_dom]; rw [map_smul, (dom0Incl ha₀).map_smul_of_tower, Complex.coe_smul]; rfl)
    rw [heq]; exact (hn_cd.mono (hsub_2.trans (hsub2_1.trans hsub_in))).smul hphi_cd
  have hphi_0 : phi_dom β₀ = dom0OfDom ha₀ phi₀ := by
    refine movingUnitCol_self ha₀ (by rw [dom0Incl_dom0OfDom]; exact hPi0_phi0)
      (dom0Incl_injective ha₀ (by rw [dom0Incl_dom0StarL, dom0Incl_dom0OfDom, hphi0_star]))
      (by rw [dom0Incl_dom0OfDom]; exact hphi0_hilb)
  have hPhi_0 : Phi_dom β₀ = dom0OfDom ha₀ (((n_fn β₀ : ℝ) : ℂ) • phi₀) := by
    dsimp only [Phi_dom]; rw [hphi_0]; exact dom0Incl_injective ha₀ (by simp [dom0Incl_dom0OfDom])
  have hell_0 : ell_dom β₀ = rankOneDual (rieszP R₀ c r) (((n_fn β₀ : ℝ) : ℂ) • (phi₀ : H₀)) := by
    dsimp only [ell_dom]; rw [hPi_0, hPhi_0, dom0Incl_dom0OfDom]; rfl
  -- Explicit `C¹` formula `ell_aux t = (F (dom0Incl (Phi_dom t)))⁻¹ • (F ∘ dom0Incl ∘ Pi_dom t)`
  let ell_aux : ℝ → H₀ →L[ℂ] ℂ := fun t =>
    (F (dom0Incl ha₀ (Phi_dom t)))⁻¹ • (F.comp ((dom0Incl ha₀).comp (Pi_dom t)))
  have hF_Phi_ne : ∀ t ∈ ball β₀ δ,
      0 < (F (dom0Incl ha₀ (phi_dom t))).re ∧ F (dom0Incl ha₀ (Phi_dom t)) ≠ 0 := fun t ht => by
    have hFp : 0 < (F (dom0Incl ha₀ (V_re t))).re := (hball_2 (Metric.mem_ball.mp (hsub2_2 (hsub_2 ht)))).1
    have hsqp : 0 < (Real.sqrt (N₂ t))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by linarith only [hN₂_half t ht]))
    have hnp : 0 < n_fn t := hn_pos t (hsub_in (hsub2_1 (hsub_2 ht)))
    have h1 : (F (dom0Incl ha₀ (phi_dom t))).re = (Real.sqrt (N₂ t))⁻¹ * (F (dom0Incl ha₀ (V_re t))).re := by
      unfold phi_dom Canon.movingUnitCol; dsimp only [N₂, V_re]
      rw [map_smul, map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have h2 : (F (dom0Incl ha₀ (Phi_dom t))).re = n_fn t * (F (dom0Incl ha₀ (phi_dom t))).re := by
      dsimp only [Phi_dom]
      rw [map_smul, map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hpos1 : 0 < (F (dom0Incl ha₀ (phi_dom t))).re := by rw [h1]; exact mul_pos hsqp hFp
    have hpos2 : 0 < (F (dom0Incl ha₀ (Phi_dom t))).re := by rw [h2]; exact mul_pos hnp hpos1
    exact ⟨hpos1, fun h0 => by rw [h0, Complex.zero_re] at hpos2; exact lt_irrefl 0 hpos2⟩
  -- Pointwise facts + `ell_dom t = ell_aux t` on `ball β₀ δ`
  have hball_aux : ∀ t ∈ ball β₀ δ,
      ell_dom t = ell_aux t ∧
      dom0StarL ha₀ (phi_dom t) = phi_dom t ∧
      dom0StarL ha₀ (Phi_dom t) = Phi_dom t ∧
      (∀ g : H₀, ell_dom t (star g) = conj (ell_dom t g)) ∧
      Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t (phi_dom t) = (lam_fn t : ℂ) • dom0Incl ha₀ (phi_dom t) ∧
      Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t (Phi_dom t) = (lam_fn t : ℂ) • dom0Incl ha₀ (Phi_dom t) ∧
      (∀ g : H₀, Pi_dom t g = ell_dom t g • Phi_dom t) ∧
      ell_dom t (dom0Incl ha₀ (Phi_dom t)) = 1 ∧
      (∀ w : dom0Submodule ha₀, ell_dom t (Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t w) =
        (lam_fn t : ℂ) * ell_dom t (dom0Incl ha₀ w)) ∧
      Canon.movingNormSq K K' ν β₀ ha₀ t (phi_dom t) = 1 ∧
      Canon.movingNormSq K K' ν β₀ ha₀ t (Phi_dom t) = n_fn t ^ 2 ∧
      0 < (inner ℂ (phi₀ : H₀).1 (dom0Incl ha₀ (phi_dom t)).1 +
        inner ℂ (phi₀ : H₀).2 (dom0Incl ha₀ (phi_dom t)).2).re ∧
      (∀ ha_t : 0 < Canon.a K K' ν t,
        ((∀ x ≥ 0, ouRep ha₀ (dom0Incl ha₀ (phi_dom t)).1 x =
            ouRep ha_t (phi_nat t ha_t : H2 (Canon.a K K' ν t)).1 x ∧
          ouRep ha₀ (dom0Incl ha₀ (phi_dom t)).2 x =
            ouRep ha_t (phi_nat t ha_t : H2 (Canon.a K K' ν t)).2 x) ∨
         (∀ x ≥ 0, ouRep ha₀ (dom0Incl ha₀ (phi_dom t)).1 x =
            -ouRep ha_t (phi_nat t ha_t : H2 (Canon.a K K' ν t)).1 x ∧
          ouRep ha₀ (dom0Incl ha₀ (phi_dom t)).2 x =
            -ouRep ha_t (phi_nat t ha_t : H2 (Canon.a K K' ν t)).2 x))) := by
    intro t ht
    have ht2 : t ∈ ball β₀ δ₂ := hsub_2 ht
    have ht1 : t ∈ ball β₀ δ₁ := hsub2_1 ht2
    have ht_in : t ∈ ball β₀ δ_in := hsub_in ht1
    obtain ⟨hPi_idem, hPi_rg, hPi_comm, hPi_fix, hPi_rk1⟩ := hPi_props1 t ht1
    obtain ⟨_, hVre_eig, hμ_lam, _, hVre_W⟩ := hVre_embed t ht2
    have hNpos : 0 < N₂ t := by linarith only [hN₂_half t ht]
    have hnp : 0 < n_fn t := hn_pos t ht_in
    have hphi_star : dom0StarL ha₀ (phi_dom t) = phi_dom t :=
      dom0StarL_movingUnitCol ha₀ Pi_dom (dom0OfDom ha₀ phi₀) t
    have hPhi_star : dom0StarL ha₀ (Phi_dom t) = Phi_dom t := dom0Incl_injective ha₀ (by
      dsimp only [Phi_dom]
      rw [dom0Incl_dom0StarL, map_smul, Prod_Lp_star_smul, Complex.conj_ofReal,
        ← dom0Incl_dom0StarL, hphi_star])
    have hphi_eig : Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t (phi_dom t) =
        (lam_fn t : ℂ) • dom0Incl ha₀ (phi_dom t) := by
      unfold phi_dom Canon.movingUnitCol; dsimp only [N₂, V_re]
      rw [map_smul, hVre_eig, hμ_lam, map_smul, smul_comm]
    have hPhi_eig : Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t (Phi_dom t) =
        (lam_fn t : ℂ) • dom0Incl ha₀ (Phi_dom t) := by
      dsimp only [Phi_dom]; rw [map_smul, hphi_eig, map_smul, smul_comm]
    have hPhi_fix : Pi_dom t (dom0Incl ha₀ (Phi_dom t)) = Phi_dom t :=
      hPi_fix (Phi_dom t) (by rwa [hμ_lam])
    have hPhi_ne : dom0Incl ha₀ (Phi_dom t) ≠ 0 := fun h0 => by
      have := (hF_Phi_ne t ht).2; rw [h0, map_zero] at this; exact this rfl
    -- Rank-1 factorization via `ell_aux t`
    have hfac_aux : ∀ g : H₀, dom0Incl ha₀ (Pi_dom t g) = ell_aux t g • dom0Incl ha₀ (Phi_dom t) := fun g => by
      let P_op := (dom0Incl ha₀).comp (Pi_dom t)
      let V := LinearMap.range (P_op : H₀ →ₗ[ℂ] H₀)
      have hPhi_V : dom0Incl ha₀ (Phi_dom t) ∈ V := ⟨dom0Incl ha₀ (Phi_dom t), by
        change dom0Incl ha₀ (Pi_dom t (dom0Incl ha₀ (Phi_dom t))) = _; rw [hPhi_fix]⟩
      obtain ⟨α, hα⟩ := (finrank_eq_one_iff_of_ne_zero' _
        (show (⟨dom0Incl ha₀ (Phi_dom t), hPhi_V⟩ : V) ≠ 0 from fun h0 => hPhi_ne (congrArg Subtype.val h0))).mp
        hPi_rk1 ⟨P_op g, ⟨g, rfl⟩⟩
      have hPg : dom0Incl ha₀ (Pi_dom t g) = α • dom0Incl ha₀ (Phi_dom t) := (congrArg Subtype.val hα).symm
      have hα_eq : α = ell_aux t g := by
        dsimp only [ell_aux]
        simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
        rw [hPg, F.map_smul α (dom0Incl ha₀ (Phi_dom t)), smul_eq_mul, mul_comm α,
          inv_mul_cancel_left₀ (hF_Phi_ne t ht).2]
      rw [hPg, hα_eq]
    have hell_eq : ell_dom t = ell_aux t := rankOneDual_eq hPhi_ne hfac_aux
    have hfac_dom : ∀ g : H₀, Pi_dom t g = ell_dom t g • Phi_dom t := fun g =>
      dom0Incl_injective ha₀ (by rw [map_smul, hell_eq]; exact hfac_aux g)
    have hbiorth : ell_dom t (dom0Incl ha₀ (Phi_dom t)) = 1 :=
      rankOneDual_apply_self hPhi_ne (by change dom0Incl ha₀ (Pi_dom t (dom0Incl ha₀ (Phi_dom t))) = _; rw [hPhi_fix])
        ⟨ell_aux t, hfac_aux⟩
    have hleft_row : ∀ w : dom0Submodule ha₀, ell_dom t (Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t w) =
        (lam_fn t : ℂ) * ell_dom t (dom0Incl ha₀ w) := fun w => by
      have h1 := hPi_comm w
      rw [hμ_lam] at h1
      have h2 := congrArg (dom0Incl ha₀) h1
      rw [hfac_dom, hfac_dom] at h2
      rw [(dom0Incl ha₀).map_smul (ell_dom t _) (Phi_dom t),
        (dom0Incl ha₀).map_smul (lam_fn t : ℂ),
        (dom0Incl ha₀).map_smul (ell_dom t _) (Phi_dom t), smul_smul] at h2
      have hsub : (ell_dom t (Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t w) -
          (lam_fn t : ℂ) * ell_dom t (dom0Incl ha₀ w)) • dom0Incl ha₀ (Phi_dom t) = 0 := by
        rw [sub_smul, h2, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hPhi_ne)
    -- Realness of `Pi_dom t` and `ell_dom t`: check `Pi_dom t (star g) = dom0StarL (Pi_dom t g)`!
    have hPi_star_t : ∀ g : H₀, Pi_dom t (star g) = dom0StarL ha₀ (Pi_dom t g) := fun g => by
      -- Since `Ldom t` commutes with `dom0StarL`, `z ↦ star (Rdom t (conj z) (star g))` is the
      -- two-sided inverse of `z - Ldom t`! Instead, prove directly via `ell_dom`:
      -- Wait: `w ↦ conj (ell_dom t (star w))` is a left eigenrow of `Ldom t`? Check `Pi_dom t (star g) ∈ span {Phi_dom t}`!
      -- Even cleaner: for `g = u + v` where `u = Pi_dom t g` and `v = g - dom0Incl (Pi_dom t g)`:
      -- `Pi_dom t (star u) = dom0StarL u` since `star u` is a `lam_fn t`-eigenvector!
      -- And what about `Pi_dom t (star v)`? Need `Pi_dom t (star v) = 0`, which follows if `Rdom t z (star g) = dom0StarL (Rdom t (conj z) g)` on `sphere c r`!
      -- Let's prove `Rdom t z (star g) = dom0StarL (Rdom t (conj z) g)` on `sphere (c : ℂ) r` and integrate!
      have hR_star : ∀ z ∈ sphere c r,
          Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z (star g) =
            dom0StarL ha₀ (Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t (conj z) g) := fun z hz => by
        have hcz : conj z ∈ sphere c r := by
          rw [mem_sphere, dist_eq_norm, ← hc_real, ← map_sub, Complex.norm_conj, ← dist_eq_norm]
          exact mem_sphere.mp hz
        obtain ⟨_, hsm, _, _⟩ := hball_1 (Metric.mem_ball.mp (hsub_1 ht1))
        have hR_inv : ∀ w ∈ sphere c r,
            (∀ x : H₀, w • dom0Incl ha₀ (Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t w x) -
              Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t (Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t w x) = x) ∧
            (∀ u : dom0Submodule ha₀, Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t w
              (w • dom0Incl ha₀ u - Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t u) = u) := fun w hw => by
          have hsm1 : ‖relComp R₀ (K_op t) z₀ w‖ < 1 := (hsm w hw).trans (by norm_num)
          have hres := pert_isResolventOn HR₀ hz₀ (hK_eq t)
          have hw_mem : w ∈ {ζ | ζ ∈ nonEig L₀ ∧ IsUnit (1 - relComp R₀ (K_op t) z₀ ζ)} :=
            ⟨hS hw, isUnit_one_sub_of_norm_lt_one hsm1⟩
          let B : H₀ →L[ℂ] dom0Submodule ha₀ :=
            R₀_dom.comp ((1 + (z₀ - w) • R₀ w) * Ring.inverse (1 - relComp R₀ (K_op t) z₀ w))
          have hB_incl : (dom0Incl ha₀).comp B = pertRes R₀ (K_op t) z₀ w := by
            dsimp only [B, R₀_dom]
            rw [← ContinuousLinearMap.comp_assoc, dom0Incl_comp_dom0Lift]
            exact (pertRes_rebase HR₀ hz₀ (hS hw) (K_op t)).symm
          have hreq : Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t w = B :=
            Rdom_eq_of_two_sided_inv hν1 hν2.le ha₀
              (fun x => by
                have hi : dom0Incl ha₀ (B x) = pertRes R₀ (K_op t) z₀ w x :=
                  congrArg (fun A : H₀ →L[ℂ] H₀ => A x) hB_incl
                rw [hLdom_Tβ, hi]
                have hto : dom0ToDom ha₀ (B x) = ⟨pertRes R₀ (K_op t) z₀ w x, hres.mem w hw_mem x⟩ := Subtype.ext hi
                rw [hto]; exact hres.right w hw_mem x)
              (fun u => by
                apply dom0Incl_injective ha₀
                have hi : dom0Incl ha₀ (B (w • dom0Incl ha₀ u - Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t u)) =
                    pertRes R₀ (K_op t) z₀ w (w • dom0Incl ha₀ u - Tβ t (dom0ToDom ha₀ u)) := by
                  rw [hLdom_Tβ]; exact congrArg (fun A : H₀ →L[ℂ] H₀ => A _) hB_incl
                rw [hi]; exact hres.left w hw_mem (dom0ToDom ha₀ u))
          rw [hreq]
          refine ⟨fun x => ?_, fun u => ?_⟩
          · have hi : dom0Incl ha₀ (B x) = pertRes R₀ (K_op t) z₀ w x :=
              congrArg (fun A : H₀ →L[ℂ] H₀ => A x) hB_incl
            rw [hLdom_Tβ, hi]
            have hto : dom0ToDom ha₀ (B x) = ⟨pertRes R₀ (K_op t) z₀ w x, hres.mem w hw_mem x⟩ := Subtype.ext hi
            rw [hto]; exact hres.right w hw_mem x
          · apply dom0Incl_injective ha₀
            have hi : dom0Incl ha₀ (B (w • dom0Incl ha₀ u - Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t u)) =
                pertRes R₀ (K_op t) z₀ w (w • dom0Incl ha₀ u - Tβ t (dom0ToDom ha₀ u)) := by
              rw [hLdom_Tβ]; exact congrArg (fun A : H₀ →L[ℂ] H₀ => A _) hB_incl
            rw [hi]; exact hres.left w hw_mem (dom0ToDom ha₀ u)
        let u := dom0StarL ha₀ (Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t (conj z) g)
        have hu_eq : z • dom0Incl ha₀ u - Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t u = star g := by
          have hr_cz := (hR_inv (conj z) hcz).1 g
          have hst := congrArg star hr_cz
          have hst_lhs : star (conj z • dom0Incl ha₀ (Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t (conj z) g) -
              Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t (Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t (conj z) g)) =
              z • dom0Incl ha₀ u - Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t u := by
            have hadd : conj z • dom0Incl ha₀ (Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t (conj z) g) -
                Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t (Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t (conj z) g) =
                conj z • dom0Incl ha₀ (Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t (conj z) g) +
                (-1 : ℂ) • Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t (Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t (conj z) g) := by
              rw [neg_one_smul, sub_eq_add_neg]
            rw [hadd, Prod_Lp_star_add, Prod_Lp_star_smul, Prod_Lp_star_smul, starRingEnd_self_apply,
              map_neg, map_one, neg_one_smul, ← sub_eq_add_neg, ← dom0Incl_dom0StarL]
            congr 1
            unfold Canon.Ldom u
            rw [physOpDom_dom0StarL]
          exact hst_lhs.symm.trans hst
        calc Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z (star g)
            = Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z
                (z • dom0Incl ha₀ u - Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t u) := by rw [hu_eq]
          _ = u := (hR_inv z hz).2 u
      have hR_cont : ContinuousOn (fun z => Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z) (sphere c r) := by
        obtain ⟨_, hsm, _, _⟩ := hball_1 (Metric.mem_ball.mp (hsub_1 ht1))
        have hcont : ContinuousOn (fun z =>
            R₀_dom.comp ((1 + (z₀ - z) • R₀ z) * Ring.inverse (1 - relComp R₀ (K_op t) z₀ z)))
            (sphere c r) :=
          ((ContinuousLinearMap.compL ℂ H₀ H₀ (dom0Submodule ha₀) R₀_dom).continuous.comp_continuousOn
            (hGc.mul (inv_relComp_continuousOn hRc fun z hz =>
              isUnit_one_sub_of_norm_lt_one ((hsm z hz).trans (by norm_num)))))
        refine hcont.congr fun z hz => ?_
        have hsm1 : ‖relComp R₀ (K_op t) z₀ z‖ < 1 := (hsm z hz).trans (by norm_num)
        have hres := pert_isResolventOn HR₀ hz₀ (hK_eq t)
        have hz_mem : z ∈ {w | w ∈ nonEig L₀ ∧ IsUnit (1 - relComp R₀ (K_op t) z₀ w)} :=
          ⟨hS hz, isUnit_one_sub_of_norm_lt_one hsm1⟩
        let B : H₀ →L[ℂ] dom0Submodule ha₀ :=
          R₀_dom.comp ((1 + (z₀ - z) • R₀ z) * Ring.inverse (1 - relComp R₀ (K_op t) z₀ z))
        have hB_incl : (dom0Incl ha₀).comp B = pertRes R₀ (K_op t) z₀ z := by
          dsimp only [B, R₀_dom]
          rw [← ContinuousLinearMap.comp_assoc, dom0Incl_comp_dom0Lift]
          exact (pertRes_rebase HR₀ hz₀ (hS hz) (K_op t)).symm
        exact Rdom_eq_of_two_sided_inv hν1 hν2.le ha₀
          (fun x => by
            have hi : dom0Incl ha₀ (B x) = pertRes R₀ (K_op t) z₀ z x :=
              congrArg (fun A : H₀ →L[ℂ] H₀ => A x) hB_incl
            rw [hLdom_Tβ, hi]
            have hto : dom0ToDom ha₀ (B x) = ⟨pertRes R₀ (K_op t) z₀ z x, hres.mem z hz_mem x⟩ := Subtype.ext hi
            rw [hto]; exact hres.right z hz_mem x)
          (fun u => by
            apply dom0Incl_injective ha₀
            have hi : dom0Incl ha₀ (B (z • dom0Incl ha₀ u - Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t u)) =
                pertRes R₀ (K_op t) z₀ z (z • dom0Incl ha₀ u - Tβ t (dom0ToDom ha₀ u)) := by
              rw [hLdom_Tβ]; exact congrArg (fun A : H₀ →L[ℂ] H₀ => A _) hB_incl
            rw [hi]; exact hres.left z hz_mem (dom0ToDom ha₀ u))
      have hint_R : CircleIntegrable (fun z => Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z) c r :=
        hR_cont.circleIntegrable hr.le
      have hint_eval : CircleIntegrable (fun z => Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z g) c r :=
        ((ContinuousLinearMap.apply ℂ (dom0Submodule ha₀) g).continuous.comp_continuousOn hR_cont).circleIntegrable hr.le
      have heval : ∀ x : H₀, Pi_dom t x =
          (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(c, r), Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z x := fun x => by
        unfold Pi_dom Canon.rieszDom
        rw [smul_apply]
        exact congrArg ((2 * Real.pi * Complex.I : ℂ)⁻¹ • ·)
          (clm_circleIntegral (ContinuousLinearMap.apply ℂ (dom0Submodule ha₀) x) hint_R).symm
      have hdom0Star_smul : ∀ (z : ℂ) (u : dom0Submodule ha₀), dom0StarL ha₀ (z • u) = conj z • dom0StarL ha₀ u := fun z u =>
        dom0Incl_injective ha₀ (by rw [dom0Incl_dom0StarL, map_smul, Prod_Lp_star_smul, map_smul, dom0Incl_dom0StarL])
      have hconj_I : conj ((2 * Real.pi * Complex.I : ℂ)⁻¹) = -((2 * Real.pi * Complex.I : ℂ)⁻¹) := by
        simp [map_inv₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      rw [heval (star g), heval g, hdom0Star_smul, hconj_I]
      have hneg_pull : (-((2 * Real.pi * Complex.I : ℂ)⁻¹)) •
          dom0StarL ha₀ (∮ z in C(c, r), Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z g) =
          (2 * Real.pi * Complex.I : ℂ)⁻¹ •
          (-dom0StarL ha₀ (∮ z in C(c, r), Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t z g)) := by
        simp [neg_smul, smul_neg]
      rw [hneg_pull]
      congr 1
      simp only [circleIntegral]
      have hint_star : IntervalIntegrable
          (fun θ : ℝ => deriv (circleMap c r) θ •
            Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t (circleMap c r θ) g)
          volume 0 (2 * Real.pi) := by
        have hcd : Continuous (fun θ : ℝ => deriv (circleMap c r) θ) := by
          have : (fun θ : ℝ => deriv (circleMap c r) θ) = fun θ => circleMap 0 r θ * I :=
            funext fun θ => deriv_circleMap c r θ
          rw [this]
          exact (continuous_circleMap 0 r).mul continuous_const
        have hcR : Continuous (fun θ : ℝ => Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t (circleMap c r θ) g) :=
          ((ContinuousLinearMap.apply ℂ (dom0Submodule ha₀) g).continuous.comp_continuousOn hR_cont).comp_continuous
            (continuous_circleMap c r) (fun θ => circleMap_mem_sphere c hr.le θ)
        exact (hcd.smul hcR).intervalIntegrable 0 (2 * Real.pi)
      have hstar_int := (dom0StarL ha₀).intervalIntegral_comp_comm
        (f := fun θ : ℝ => deriv (circleMap c r) θ •
          Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t (circleMap c r θ) g)
        hint_star
      refine Eq.trans ?_ (congrArg Neg.neg hstar_int)
      have hrev := intervalIntegral.integral_comp_sub_left
        (f := fun θ : ℝ => dom0StarL ha₀ (deriv (circleMap c r) θ •
          Canon.Rdom K K' ν β₀ hν1 hν2.le ha₀ t (circleMap c r θ) g))
        (a := (0 : ℝ)) (b := 2 * Real.pi) (2 * Real.pi)
      simp only [sub_self, sub_zero] at hrev
      rw [← hrev, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have hcm_conj : ∀ c' : ℂ, conj c' = c' → circleMap c' r (2 * Real.pi - θ) = conj (circleMap c' r θ) :=
        fun c' hc' => by
          simp only [circleMap, map_add, hc', map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
          congr 2
          rw [show ((2 * Real.pi - θ : ℝ) : ℂ) * I = (2 * Real.pi * I) + (-(θ : ℂ) * I) by push_cast; ring,
            Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
          congr 1; ring
      have hd_conj : conj (deriv (circleMap c r) (2 * Real.pi - θ)) = -deriv (circleMap c r) θ := by
        rw [deriv_circleMap, deriv_circleMap, hcm_conj 0 (map_zero _)]
        simp only [map_mul, Complex.conj_I, starRingEnd_self_apply]
        ring
      have hcm_mem : circleMap c r θ ∈ sphere c r := circleMap_mem_sphere c hr.le θ
      rw [hdom0Star_smul, hd_conj, hcm_conj c hc_real, ← hR_star _ hcm_mem]
      apply dom0Incl_injective ha₀
      rw [map_neg, map_smul, map_smul, neg_smul, neg_neg]
    have hell_star : ∀ g : H₀, ell_dom t (star g) = conj (ell_dom t g) := fun g => by
      have h1 := hPi_star_t g
      rw [hfac_dom (star g), hfac_dom g] at h1
      have h2 := congrArg (dom0Incl ha₀) h1
      rw [dom0Incl_dom0StarL, (dom0Incl ha₀).map_smul (ell_dom t (star g)) (Phi_dom t),
        (dom0Incl ha₀).map_smul (ell_dom t g) (Phi_dom t), Prod_Lp_star_smul,
        ← dom0Incl_dom0StarL, hPhi_star] at h2
      have hsub : (ell_dom t (star g) - conj (ell_dom t g)) • dom0Incl ha₀ (Phi_dom t) = 0 := by
        rw [sub_smul, h2, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hPhi_ne)
    -- Moving Gaussian norms
    have hphi_norm : Canon.movingNormSq K K' ν β₀ ha₀ t (phi_dom t) = 1 := by
      unfold phi_dom Canon.movingUnitCol; dsimp only [N₂, V_re]
      rw [movingNormSq_smul ha₀, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
        Real.sq_sqrt hNpos.le]
      exact inv_mul_cancel₀ hNpos.ne'
    have hPhi_norm : Canon.movingNormSq K K' ν β₀ ha₀ t (Phi_dom t) = n_fn t ^ 2 := by
      dsimp only [Phi_dom]
      rw [movingNormSq_smul ha₀, hphi_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    -- Cross-parameter `ouRep` match with `± phi_nat t`
    have hcross : ∀ ha_t : 0 < Canon.a K K' ν t,
        ((∀ x ≥ 0, ouRep ha₀ (dom0Incl ha₀ (phi_dom t)).1 x =
            ouRep ha_t (phi_nat t ha_t : H2 (Canon.a K K' ν t)).1 x ∧
          ouRep ha₀ (dom0Incl ha₀ (phi_dom t)).2 x =
            ouRep ha_t (phi_nat t ha_t : H2 (Canon.a K K' ν t)).2 x) ∨
         (∀ x ≥ 0, ouRep ha₀ (dom0Incl ha₀ (phi_dom t)).1 x =
            -ouRep ha_t (phi_nat t ha_t : H2 (Canon.a K K' ν t)).1 x ∧
          ouRep ha₀ (dom0Incl ha₀ (phi_dom t)).2 x =
            -ouRep ha_t (phi_nat t ha_t : H2 (Canon.a K K' ν t)).2 x)) := fun ha_t => by
      obtain ⟨W, hW_ne, hW_star, hW_eig, hW1, hW2⟩ := hVre_W ha_t
      obtain ⟨s, hs, hW_eq⟩ := hident_phi t ht_in ha_t W hW_ne hW_star hW_eig
      -- Compute `hilbNorm W = √(N₂ t)` since `ouRep ha_t W = ouRep ha₀ (V_re t)`!
      have hW_hilb : hilbNormSq (W : H2 (Canon.a K K' ν t)) = N₂ t := by
        unfold hilbNormSq N₂ Canon.movingNormSq
        have hWfm1 : (W : H2 (Canon.a K K' ν t)).1 ∈ formDomain ha_t :=
          mem_formDomain_of_ouDomain ha_t ⟨_, (Submodule.mem_prod.mp W.2).1⟩
        have hWfm2 : (W : H2 (Canon.a K K' ν t)).2 ∈ formDomain ha_t :=
          mem_formDomain_of_ouDomain ha_t ⟨_, (Submodule.mem_prod.mp W.2).2⟩
        have hi : ∀ (u : Lp ℂ 2 (ouMeasure (Canon.a K K' ν t))), u ∈ formDomain ha_t →
            ‖u‖ ^ 2 = ∫ x in Ioi (0 : ℝ), ‖ouRep ha_t u x‖ ^ 2 * gw (Canon.a K K' ν t) x := fun u hu => by
          rw [norm_sq_eq_integral_ouRep ha_t hu, integral_ouMeasure_real]
          exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [ouW_eq_gw]; ring
        have hint_w : ∀ (u : Lp ℂ 2 (ouMeasure (Canon.a K K' ν t))), u ∈ formDomain ha_t →
            IntegrableOn (fun x => ‖ouRep ha_t u x‖ ^ 2 * gw (Canon.a K K' ν t) x) (Ioi (0 : ℝ)) := fun u hu => by
          have hm := (Lp.memLp u).integrable_norm_pow two_ne_zero
          have hm' : Integrable (fun x => ‖ouRep ha_t u x‖ ^ 2) (ouMeasure (Canon.a K K' ν t)) :=
            hm.congr (by filter_upwards [(ouRep_spec ha_t hu).2.1] with x hx; rw [hx])
          have hm'' : IntegrableOn (fun x => ‖ouRep ha_t u x‖ ^ 2 *
              (ENNReal.ofReal (ouW (Canon.a K K' ν t) x)).toReal) (Ioi (0 : ℝ)) := by
            unfold ouMeasure at hm'
            exact (integrable_withDensity_iff (measurable_ouDensity _)
              (ae_of_all _ fun x => ENNReal.ofReal_lt_top)).mp hm'
          exact hm''.congr_fun (fun x _ => by dsimp only; rw [ENNReal.toReal_ofReal (ouW_pos _ x).le, ouW_eq_gw])
            measurableSet_Ioi
        rw [hi _ hWfm1, hi _ hWfm2, ← integral_add (hint_w _ hWfm1) (hint_w _ hWfm2)]
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        rw [hW1 x (mem_Ioi.mp hx).le, hW2 x (mem_Ioi.mp hx).le]; ring
      have hWh_eq : hilbNorm (W : H2 (Canon.a K K' ν t)) = Real.sqrt (N₂ t) := by
        unfold hilbNorm; rw [hW_hilb]
      have hphi_rep : ∀ x ≥ 0,
          ouRep ha₀ (dom0Incl ha₀ (phi_dom t)).1 x = (s : ℂ) * ouRep ha_t (phi_nat t ha_t : H2 (Canon.a K K' ν t)).1 x ∧
          ouRep ha₀ (dom0Incl ha₀ (phi_dom t)).2 x = (s : ℂ) * ouRep ha_t (phi_nat t ha_t : H2 (Canon.a K K' ν t)).2 x := by
        intro x hx
        have hfm_p1 : (phi_nat t ha_t : H2 (Canon.a K K' ν t)).1 ∈ formDomain ha_t :=
          mem_formDomain_of_ouDomain ha_t ⟨_, (Submodule.mem_prod.mp (phi_nat t ha_t).2).1⟩
        have hfm_p2 : (phi_nat t ha_t : H2 (Canon.a K K' ν t)).2 ∈ formDomain ha_t :=
          mem_formDomain_of_ouDomain ha_t ⟨_, (Submodule.mem_prod.mp (phi_nat t ha_t).2).2⟩
        have hWfm1 : (W : H2 (Canon.a K K' ν t)).1 ∈ formDomain ha_t :=
          mem_formDomain_of_ouDomain ha_t ⟨_, (Submodule.mem_prod.mp W.2).1⟩
        have hWfm2 : (W : H2 (Canon.a K K' ν t)).2 ∈ formDomain ha_t :=
          mem_formDomain_of_ouDomain ha_t ⟨_, (Submodule.mem_prod.mp W.2).2⟩
        have hV1m : (dom0Incl ha₀ (V_re t)).1 ∈ formDomain ha₀ := hV1_mem t ht2
        have hV2m : (dom0Incl ha₀ (V_re t)).2 ∈ formDomain ha₀ := hV2_mem t ht2
        have h1 : ouRep ha₀ (dom0Incl ha₀ (V_re t)).1 x =
            ((s * Real.sqrt (N₂ t) : ℝ) : ℂ) * ouRep ha_t (phi_nat t ha_t : H2 (Canon.a K K' ν t)).1 x := by
          rw [← hW1 x hx, ← hWh_eq]
          have hfst := congrArg Prod.fst hW_eq
          rw [hfst, Prod.smul_fst]
          exact ouRep_smul_of_mem ha_t _ hfm_p1 (smul_mem_formDomain ha_t _ hfm_p1) hx
        have h2 : ouRep ha₀ (dom0Incl ha₀ (V_re t)).2 x =
            ((s * Real.sqrt (N₂ t) : ℝ) : ℂ) * ouRep ha_t (phi_nat t ha_t : H2 (Canon.a K K' ν t)).2 x := by
          rw [← hW2 x hx, ← hWh_eq]
          have hsnd := congrArg Prod.snd hW_eq
          rw [hsnd, Prod.smul_snd]
          exact ouRep_smul_of_mem ha_t _ hfm_p2 (smul_mem_formDomain ha_t _ hfm_p2) hx
        have hsq_ne : (Real.sqrt (N₂ t) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hNpos).ne'
        have hphi_eq_sc : phi_dom t = (((Real.sqrt (N₂ t))⁻¹ : ℝ) : ℂ) • V_re t := rfl
        constructor
        · rw [hphi_eq_sc, (dom0Incl ha₀).map_smul, Prod.smul_fst,
            ouRep_smul_of_mem ha₀ _ hV1m (smul_mem_formDomain ha₀ _ hV1m) hx, h1,
            Complex.ofReal_inv, Complex.ofReal_mul]
          field_simp [hsq_ne]
        · rw [hphi_eq_sc, (dom0Incl ha₀).map_smul, Prod.smul_snd,
            ouRep_smul_of_mem ha₀ _ hV2m (smul_mem_formDomain ha₀ _ hV2m) hx, h2,
            Complex.ofReal_inv, Complex.ofReal_mul]
          field_simp [hsq_ne]
      rcases hs with rfl | rfl
      · left; intro x hx; simpa using hphi_rep x hx
      · right; intro x hx; simpa using hphi_rep x hx
    exact ⟨hell_eq, hphi_star, hPhi_star, hell_star, hphi_eig, hPhi_eig, hfac_dom, hbiorth,
      hleft_row, hphi_norm, hPhi_norm, (hF_Phi_ne t ht).1, hcross⟩
  -- `ContDiffOn ℝ 1 ell_dom (ball β₀ δ)` via `ell_aux`
  have hell_cd : ContDiffOn ℝ 1 ell_dom (ball β₀ δ) := by
    have hF_Phi_cd : ContDiffOn ℝ 1 (fun t => F (dom0Incl ha₀ (Phi_dom t))) (ball β₀ δ) :=
      contDiffOn_clm_map (F.comp (dom0Incl ha₀)) hPhi_cd
    have hinv_cd : ContDiffOn ℝ 1 (fun t => (F (dom0Incl ha₀ (Phi_dom t)))⁻¹) (ball β₀ δ) :=
      hF_Phi_cd.inv fun t ht => (hF_Phi_ne t ht).2
    let compF : (H₀ →L[ℂ] dom0Submodule ha₀) →L[ℂ] (H₀ →L[ℂ] ℂ) :=
      ContinuousLinearMap.compL ℂ H₀ (dom0Submodule ha₀) ℂ (F.comp (dom0Incl ha₀))
    have hFPi_cd : ContDiffOn ℝ 1 (fun t => F.comp ((dom0Incl ha₀).comp (Pi_dom t))) (ball β₀ δ) := by
      have heq : (fun t => F.comp ((dom0Incl ha₀).comp (Pi_dom t))) = fun t => compF (Pi_dom t) :=
        funext fun t => ContinuousLinearMap.ext fun g => rfl
      rw [heq]; exact (compF.restrictScalars ℝ).contDiff.comp_contDiffOn (hPi_cd1.mono (hsub_2.trans hsub2_1))
    exact (hinv_cd.smul hFPi_cd).congr fun t ht => (hball_aux t ht).1
  -- Uniform pointwise envelope for `phi_dom` on `ball β₀ δ × [0, ∞)` (since `N₂ t > 1 / 2`)
  have henv_phi : ∃ C_env : ℝ, 0 ≤ C_env ∧ ∀ t ∈ ball β₀ δ, ∀ x ≥ 0,
      ‖ouRep ha₀ (dom0Incl ha₀ (phi_dom t)).1 x‖ ≤ C_env ∧
      ‖ouRep ha₀ (dom0Incl ha₀ (phi_dom t)).2 x‖ ≤ C_env := by
    refine ⟨Real.sqrt 2 * C_V, by positivity, fun t ht x hx => ?_⟩
    have hN_half := hN₂_half t ht
    have hNpos : 0 < N₂ t := by linarith only [hN_half]
    have hinv_le : (Real.sqrt (N₂ t))⁻¹ ≤ Real.sqrt 2 := by
      have h1 : Real.sqrt (1 / 2) ≤ Real.sqrt (N₂ t) := Real.sqrt_le_sqrt hN_half.le
      have h2 : (Real.sqrt (N₂ t))⁻¹ ≤ (Real.sqrt (1 / 2))⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.mpr (by norm_num)) h1
      have h3 : (Real.sqrt (1 / 2 : ℝ))⁻¹ = Real.sqrt 2 := by
        rw [Real.sqrt_div (by norm_num), Real.sqrt_one, one_div, inv_inv]
      rwa [h3] at h2
    have hV1m := hV1_mem t (hsub_2 ht)
    have hV2m := hV2_mem t (hsub_2 ht)
    obtain ⟨hb1, hb2⟩ := (hVre_embed t (hsub_2 ht)).2.2.2.1 x hx
    unfold phi_dom Canon.movingUnitCol; dsimp only [N₂, V_re]
    constructor
    · rw [map_smul, Prod.smul_fst, ouRep_smul_of_mem ha₀ _ hV1m (smul_mem_formDomain ha₀ _ hV1m) hx,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hNpos))]
      exact mul_le_mul hinv_le hb1 (norm_nonneg _) (by positivity)
    · rw [map_smul, Prod.smul_snd, ouRep_smul_of_mem ha₀ _ hV2m (smul_mem_formDomain ha₀ _ hV2m) hx,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hNpos))]
      exact mul_le_mul hinv_le hb2 (norm_nonneg _) (by positivity)
  -- Step 7: Differentiated identities at `β₀`
  have hnhds : ball β₀ δ ∈ 𝓝 β₀ := isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)
  have hd_lam : HasDerivAt lam_fn (deriv lam_fn β₀) β₀ :=
    ((hlam_cd2.contDiffAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₂))).differentiableAt one_ne_zero).hasDerivAt
  have hd_Pi : HasDerivAt Pi_dom (deriv Pi_dom β₀) β₀ :=
    ((hPi_cd1.contDiffAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₁))).differentiableAt one_ne_zero).hasDerivAt
  have hd_Phi : HasDerivAt Phi_dom (deriv Phi_dom β₀) β₀ :=
    ((hPhi_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hd_ell : HasDerivAt ell_dom (deriv ell_dom β₀) β₀ :=
    ((hell_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hd_n : HasDerivAt n_fn (deriv n_fn β₀) β₀ :=
    ((hn_cd.contDiffAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_in))).differentiableAt one_ne_zero).hasDerivAt
  have hd_PhiH : HasDerivAt (fun t => dom0Incl ha₀ (Phi_dom t)) (dom0Incl ha₀ (deriv Phi_dom β₀)) β₀ :=
    ((dom0Incl ha₀).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt β₀ hd_Phi
  let P0 := rieszP R₀ c r
  let S₀ := -cauchyRes R₀ c r (lam_fn β₀ : ℂ)
  obtain ⟨hS_right, hPS, hSP, hS_left, -, -⟩ :=
    rown_spec_and_unique HR₀ hU₀ hR₀d hcpt₀ hr hS hrank0 hlam0_in honly0 hphi0_ne hphi0_eig
  have hPi_star0 : ∀ g : H₀, P0 (star g) = star (P0 g) := fun g => by
    have h1 := (hball_aux β₀ (Metric.mem_ball_self hδ)).2.2.2.2.2.2.1
    have h2 := (hball_aux β₀ (Metric.mem_ball_self hδ)).2.2.2.1 g
    have h3 := (hball_aux β₀ (Metric.mem_ball_self hδ)).2.2.1
    have hP0_g : P0 g = dom0Incl ha₀ (Pi_dom β₀ g) := (congrArg (fun A : H₀ →L[ℂ] H₀ => A g) hPi_0).symm
    have hP0_sg : P0 (star g) = dom0Incl ha₀ (Pi_dom β₀ (star g)) :=
      (congrArg (fun A : H₀ →L[ℂ] H₀ => A (star g)) hPi_0).symm
    rw [hP0_sg, hP0_g, h1 (star g), h1 g, (dom0Incl ha₀).map_smul (ell_dom β₀ (star g)) (Phi_dom β₀),
      (dom0Incl ha₀).map_smul (ell_dom β₀ g) (Phi_dom β₀), h2, Prod_Lp_star_smul,
      ← dom0Incl_dom0StarL, h3]
  -- (7a) Complementary row derivative identity at `β₀`
  have hdiff_row : ∀ (hS_mem : ∀ g, S₀ g ∈ (ouDomain ha₀).prod (ouDomain ha₀)) (g : H₀),
      (β₀ • deriv ell_dom β₀) (g - P0 g) =
        -(ell_dom β₀) (β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ (dom0Lift ha₀ S₀ hS_mem g)) := fun hS_mem g => by
    let w : dom0Submodule ha₀ := dom0Lift ha₀ S₀ hS_mem g
    have hw_val : dom0Incl ha₀ w = S₀ g :=
      congrArg (fun A : H₀ →L[ℂ] H₀ => A g) (dom0Incl_comp_dom0Lift ha₀ S₀ hS_mem)
    have hw_eq : Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ β₀ w - (lam_fn β₀ : ℂ) • dom0Incl ha₀ w = g - P0 g := by
      rw [Ldom_self hν1 hν2.le ha₀ w, hw_val]
      obtain ⟨hD, hT⟩ := hS_right g
      have hto : dom0ToDom ha₀ w = ⟨S₀ g, hD⟩ := Subtype.ext hw_val
      rw [hto]; exact hT
    have hell_w : ell_dom β₀ (dom0Incl ha₀ w) = 0 := by
      have h1 : P0 (dom0Incl ha₀ w) = 0 := by
        rw [hw_val]; exact congrArg (fun A : H₀ →L[ℂ] H₀ => A g) hPS
      have h2 := (hball_aux β₀ (Metric.mem_ball_self hδ)).2.2.2.2.2.2.1 (dom0Incl ha₀ w)
      have h3 : P0 (dom0Incl ha₀ w) = dom0Incl ha₀ (Pi_dom β₀ (dom0Incl ha₀ w)) :=
        (congrArg (fun A : H₀ →L[ℂ] H₀ => A _) hPi_0).symm
      rw [h3, h2, (dom0Incl ha₀).map_smul (ell_dom β₀ _) (Phi_dom β₀)] at h1
      have hPhi_ne0 : dom0Incl ha₀ (Phi_dom β₀) ≠ 0 := fun h0 => by
        have := (hF_Phi_ne β₀ (Metric.mem_ball_self hδ)).2; rw [h0, map_zero] at this; exact this rfl
      exact (smul_eq_zero.mp h1).resolve_right hPhi_ne0
    have hLHS : HasDerivAt (fun t => ell_dom t (Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t w))
        ((deriv ell_dom β₀) (Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ β₀ w) +
          ell_dom β₀ (Canon.LdomDeriv K K' ν β₀ ha₀ β₀ w)) β₀ := by
      have hLw : HasDerivAt (fun t => Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t w)
          (Canon.LdomDeriv K K' ν β₀ ha₀ β₀ w) β₀ :=
        (hasDerivAt_clm_apply_clm hL_hd (hasDerivAt_const β₀ w)).congr_deriv (by simp)
      exact hasDerivAt_clm_apply_clm hd_ell hLw
    have hRHS : HasDerivAt (fun t => (lam_fn t : ℂ) * ell_dom t (dom0Incl ha₀ w))
        (((deriv lam_fn β₀ : ℝ) : ℂ) * ell_dom β₀ (dom0Incl ha₀ w) +
          (lam_fn β₀ : ℂ) * (deriv ell_dom β₀) (dom0Incl ha₀ w)) β₀ := by
      have hew : HasDerivAt (fun t => ell_dom t (dom0Incl ha₀ w)) ((deriv ell_dom β₀) (dom0Incl ha₀ w)) β₀ :=
        (hasDerivAt_clm_apply_clm hd_ell (hasDerivAt_const β₀ (dom0Incl ha₀ w))).congr_deriv (by simp)
      exact hd_lam.ofReal_comp.mul hew
    have hev : (fun t => ell_dom t (Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t w)) =ᶠ[𝓝 β₀]
        fun t => (lam_fn t : ℂ) * ell_dom t (dom0Incl ha₀ w) :=
      Filter.eventually_of_mem hnhds fun t ht => (hball_aux t ht).2.2.2.2.2.2.2.2.1 w
    have hraw := (hLHS.congr_of_eventuallyEq hev.symm).unique hRHS
    rw [hell_w, mul_zero, zero_add] at hraw
    have hstep : (deriv ell_dom β₀) (g - P0 g) = -(ell_dom β₀) (Canon.LdomDeriv K K' ν β₀ ha₀ β₀ w) := by
      rw [← hw_eq, map_sub, map_smul, smul_eq_mul]; linear_combination hraw
    change β₀ • (deriv ell_dom β₀) (g - P0 g) = _
    rw [hstep, smul_neg, ← (ell_dom β₀).map_smul_of_tower]
  -- (7b) Complementary column derivative identity at `β₀`
  have hdiff_col :
      dom0Incl ha₀ (β₀ • deriv Phi_dom β₀) - P0 (dom0Incl ha₀ (β₀ • deriv Phi_dom β₀)) =
        -S₀ (β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ (((n_fn β₀ : ℝ) : ℂ) • phi₀))) := by
    have hLHS : HasDerivAt (fun t => Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t (Phi_dom t))
        (Canon.LdomDeriv K K' ν β₀ ha₀ β₀ (Phi_dom β₀) +
          Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ β₀ (deriv Phi_dom β₀)) β₀ :=
      hasDerivAt_clm_apply_clm hL_hd hd_Phi
    have hRHS : HasDerivAt (fun t => (lam_fn t : ℂ) • dom0Incl ha₀ (Phi_dom t))
        (((deriv lam_fn β₀ : ℝ) : ℂ) • dom0Incl ha₀ (Phi_dom β₀) +
          (lam_fn β₀ : ℂ) • dom0Incl ha₀ (deriv Phi_dom β₀)) β₀ := by
      have hreal_smul : ∀ (r : ℝ) (v : H₀), (r : ℂ) • v = r • v := fun r v =>
        Prod.ext (Complex.coe_smul r v.1) (Complex.coe_smul r v.2)
      have h1 := hd_lam.smul hd_PhiH
      have hfn : (fun t => (lam_fn t : ℂ) • dom0Incl ha₀ (Phi_dom t)) =
          fun t => lam_fn t • dom0Incl ha₀ (Phi_dom t) := funext fun t => hreal_smul _ _
      rw [hfn, hreal_smul, hreal_smul]; exact h1.congr_deriv (add_comm _ _)
    have hev : (fun t => Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t (Phi_dom t)) =ᶠ[𝓝 β₀]
        fun t => (lam_fn t : ℂ) • dom0Incl ha₀ (Phi_dom t) :=
      Filter.eventually_of_mem hnhds fun t ht => (hball_aux t ht).2.2.2.2.2.1
    have hraw := (hLHS.congr_of_eventuallyEq hev.symm).unique hRHS
    rw [hPhi_0, Ldom_self hν1 hν2.le ha₀ (deriv Phi_dom β₀)] at hraw
    have heq_sub : L₀ (dom0ToDom ha₀ (deriv Phi_dom β₀)) - (lam_fn β₀ : ℂ) • dom0Incl ha₀ (deriv Phi_dom β₀) =
        ((deriv lam_fn β₀ : ℝ) : ℂ) • dom0Incl ha₀ (dom0OfDom ha₀ (((n_fn β₀ : ℝ) : ℂ) • phi₀)) -
          Canon.LdomDeriv K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ (((n_fn β₀ : ℝ) : ℂ) • phi₀)) := by
      rw [sub_eq_sub_iff_add_eq_add, add_comm (L₀ _)]
      exact hraw
    have hS_Phi0 : S₀ (dom0Incl ha₀ (dom0OfDom ha₀ (((n_fn β₀ : ℝ) : ℂ) • phi₀))) = 0 := by
      have hfix0 : P0 (dom0Incl ha₀ (dom0OfDom ha₀ (((n_fn β₀ : ℝ) : ℂ) • phi₀))) =
          dom0Incl ha₀ (dom0OfDom ha₀ (((n_fn β₀ : ℝ) : ℂ) • phi₀)) := by
        have h1 := (hball_aux β₀ (Metric.mem_ball_self hδ)).2.2.2.2.2.2.1
          (dom0Incl ha₀ (Phi_dom β₀))
        have h2 := (hball_aux β₀ (Metric.mem_ball_self hδ)).2.2.2.2.2.2.2.1
        rw [h2, one_smul] at h1
        have h3 := congrArg (fun A : H₀ →L[ℂ] H₀ => A (dom0Incl ha₀ (Phi_dom β₀))) hPi_0
        simp only [ContinuousLinearMap.comp_apply] at h3
        rw [← hPhi_0, ← h3, h1]
      rw [← hfix0]; exact congrArg (fun A : H₀ →L[ℂ] H₀ => A _) hSP
    have happly := congrArg S₀ heq_sub
    have hSl : S₀ (L₀ (dom0ToDom ha₀ (deriv Phi_dom β₀)) - (lam_fn β₀ : ℂ) • dom0Incl ha₀ (deriv Phi_dom β₀)) =
        dom0Incl ha₀ (deriv Phi_dom β₀) - P0 (dom0Incl ha₀ (deriv Phi_dom β₀)) :=
      hS_left (dom0ToDom ha₀ (deriv Phi_dom β₀))
    rw [hSl, map_sub, map_smul, hS_Phi0, smul_zero, zero_sub] at happly
    have hscale := congrArg (β₀ • ·) happly
    rw [smul_sub, smul_neg, ← (dom0Incl ha₀).map_smul_of_tower, ← P0.map_smul_of_tower,
      ← S₀.map_smul_of_tower] at hscale
    exact hscale
  -- (7c) Biorthogonality derivative cancellation at `β₀`
  have hdiff_cancel :
      (β₀ • deriv ell_dom β₀) (((n_fn β₀ : ℝ) : ℂ) • (phi₀ : H₀)) +
        ell_dom β₀ (dom0Incl ha₀ (β₀ • deriv Phi_dom β₀)) = 0 := by
    have hLHS : HasDerivAt (fun t => ell_dom t (dom0Incl ha₀ (Phi_dom t)))
        ((deriv ell_dom β₀) (dom0Incl ha₀ (Phi_dom β₀)) + ell_dom β₀ (dom0Incl ha₀ (deriv Phi_dom β₀))) β₀ :=
      hasDerivAt_clm_apply_clm hd_ell hd_PhiH
    have hev : (fun t => ell_dom t (dom0Incl ha₀ (Phi_dom t))) =ᶠ[𝓝 β₀] fun _ => (1 : ℂ) :=
      Filter.eventually_of_mem hnhds fun t ht => (hball_aux t ht).2.2.2.2.2.2.2.1
    have hraw := (hLHS.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const β₀ (1 : ℂ))
    rw [hPhi_0, dom0Incl_dom0OfDom] at hraw
    have hscale := congrArg (β₀ • ·) hraw
    rw [smul_add, smul_zero, ← (ell_dom β₀).map_smul_of_tower, ← (dom0Incl ha₀).map_smul_of_tower] at hscale
    exact hscale
  -- (7d) Moving-Gaussian norm derivative at `β₀`
  have hdiff_norm :
      let Phi₀ : H₀ := ((n_fn β₀ : ℝ) : ℂ) • (phi₀ : H₀)
      2 * (inner ℂ Phi₀.1 (dom0Incl ha₀ (β₀ • deriv Phi_dom β₀)).1 +
          inner ℂ Phi₀.2 (dom0Incl ha₀ (β₀ • deriv Phi_dom β₀)).2).re =
        2 * n_fn β₀ * (β₀ * deriv n_fn β₀) +
        ((β₀ * deriv (Canon.a K K' ν) β₀) / 2) *
          ∫ x in Ioi (0 : ℝ),
            x ^ 2 * (‖ouRep ha₀ Phi₀.1 x‖ ^ 2 + ‖ouRep ha₀ Phi₀.2 x‖ ^ 2) * gw a₀ x := by
    intro Phi₀
    obtain ⟨C_phi, hCphi0, hCphi⟩ := henv_phi
    -- Bound `n_fn` uniformly on a shrunk ball? No, `moving_gauss_norm_sq_C1` only needs a neighborhood!
    -- Even better: `movingNormSq ... t (Phi_dom t) = (n_fn t)^2` AND `Phi_dom t = (n_fn t / √(N₂ t)) • V_re t`!
    -- Wait: use `moving_gauss_norm_sq_C1` directly on `Phi_dom` on a ball where `n_fn t ≤ n_fn β₀ + 1`!
    have hn_ev : ∀ᶠ t in 𝓝 β₀, n_fn t ≤ n_fn β₀ + 1 :=
      (hd_n.continuousAt).eventually (ge_mem_nhds (by linarith))
    obtain ⟨δ_n, hδ_n, hball_n⟩ := Metric.eventually_nhds_iff.mp hn_ev
    let δ' := min δ δ_n
    have hδ' : 0 < δ' := lt_min hδ hδ_n
    have hsub' : ball β₀ δ' ⊆ ball β₀ δ := Metric.ball_subset_ball (min_le_left _ _)
    let C_Phi : ℝ := (n_fn β₀ + 1) * C_phi
    have hCPhi0 : 0 ≤ C_Phi := mul_nonneg (by linarith only [hn_pos β₀ (Metric.mem_ball_self hδ_in)]) hCphi0
    have hPhi1_cd : ContDiffOn ℝ 1 (fun t => (dom0Incl ha₀ (Phi_dom t)).1) (ball β₀ δ') :=
      contDiffOn_clm_map ((ContinuousLinearMap.fst ℂ _ _).comp (dom0Incl ha₀)) (hPhi_cd.mono hsub')
    have hPhi2_cd : ContDiffOn ℝ 1 (fun t => (dom0Incl ha₀ (Phi_dom t)).2) (ball β₀ δ') :=
      contDiffOn_clm_map ((ContinuousLinearMap.snd ℂ _ _).comp (dom0Incl ha₀)) (hPhi_cd.mono hsub')
    have hPhi1_mem : ∀ t ∈ ball β₀ δ', (dom0Incl ha₀ (Phi_dom t)).1 ∈ formDomain ha₀ := fun t _ =>
      mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp (dom0ToDom ha₀ (Phi_dom t)).2).1⟩
    have hPhi2_mem : ∀ t ∈ ball β₀ δ', (dom0Incl ha₀ (Phi_dom t)).2 ∈ formDomain ha₀ := fun t _ =>
      mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp (dom0ToDom ha₀ (Phi_dom t)).2).2⟩
    have hPhi_env : ∀ t ∈ ball β₀ δ', ∀ x ≥ 0,
        ‖ouRep ha₀ (dom0Incl ha₀ (Phi_dom t)).1 x‖ ≤ C_Phi * (1 + x) ∧
        ‖ouRep ha₀ (dom0Incl ha₀ (Phi_dom t)).2 x‖ ≤ C_Phi * (1 + x) := fun t ht x hx => by
      have ht_δ : t ∈ ball β₀ δ := hsub' ht
      have hn_le : n_fn t ≤ n_fn β₀ + 1 := hball_n (lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_right _ _))
      have hn_p : 0 < n_fn t := hn_pos t (hsub_in (hsub2_1 (hsub_2 ht_δ)))
      obtain ⟨hb1, hb2⟩ := hCphi t ht_δ x hx
      have hfm1 : (dom0Incl ha₀ (phi_dom t)).1 ∈ formDomain ha₀ :=
        mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp (dom0ToDom ha₀ (phi_dom t)).2).1⟩
      have hfm2 : (dom0Incl ha₀ (phi_dom t)).2 ∈ formDomain ha₀ :=
        mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp (dom0ToDom ha₀ (phi_dom t)).2).2⟩
      dsimp only [Phi_dom]
      constructor
      · rw [map_smul, Prod.smul_fst, ouRep_smul_of_mem ha₀ _ hfm1 (smul_mem_formDomain ha₀ _ hfm1) hx,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn_p]
        exact (mul_le_mul hn_le hb1 (norm_nonneg _) (by linarith only [hn_p, hn_le])).trans
          (by dsimp only [C_Phi]; nlinarith only [hCPhi0, hx])
      · rw [map_smul, Prod.smul_snd, ouRep_smul_of_mem ha₀ _ hfm2 (smul_mem_formDomain ha₀ _ hfm2) hx,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn_p]
        exact (mul_le_mul hn_le hb2 (norm_nonneg _) (by linarith only [hn_p, hn_le])).trans
          (by dsimp only [C_Phi]; nlinarith only [hCPhi0, hx])
    obtain ⟨_, _, hM1_hd⟩ := moving_gauss_norm_sq_C1 ha₀ hδ' hCPhi0
      (hA_cd.mono (hsub'.trans (hsub_2.trans (hsub2_1.trans hsub_in)))) rfl
      (fun t ht => by linarith only [(hball_env t (hsub_in (hsub2_1 (hsub_2 (hsub' ht))))).2.1, ha₀])
      (fun t ht => by linarith only [(hball_env t (hsub_in (hsub2_1 (hsub_2 (hsub' ht))))).2.2.1, ha₀])
      hPhi1_cd hPhi1_mem (fun t ht x hx => (hPhi_env t ht x hx).1)
    obtain ⟨_, _, hM2_hd⟩ := moving_gauss_norm_sq_C1 ha₀ hδ' hCPhi0
      (hA_cd.mono (hsub'.trans (hsub_2.trans (hsub2_1.trans hsub_in)))) rfl
      (fun t ht => by linarith only [(hball_env t (hsub_in (hsub2_1 (hsub_2 (hsub' ht))))).2.1, ha₀])
      (fun t ht => by linarith only [(hball_env t (hsub_in (hsub2_1 (hsub_2 (hsub' ht))))).2.2.1, ha₀])
      hPhi2_cd hPhi2_mem (fun t ht x hx => (hPhi_env t ht x hx).2)
    have hsum_hd := hM1_hd.add hM2_hd
    have hev_sq : (fun t =>
        (∫ x in Ioi (0 : ℝ), ‖ouRep ha₀ (dom0Incl ha₀ (Phi_dom t)).1 x‖ ^ 2 * gw (Canon.a K K' ν t) x) +
        (∫ x in Ioi (0 : ℝ), ‖ouRep ha₀ (dom0Incl ha₀ (Phi_dom t)).2 x‖ ^ 2 * gw (Canon.a K K' ν t) x)) =ᶠ[𝓝 β₀]
        fun t => n_fn t ^ 2 := by
      filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hδ')] with t ht
      have ht_δ := hsub' ht
      have hnorm_t := (hball_aux t ht_δ).2.2.2.2.2.2.2.2.2.2.1
      have hgw_int : IntegrableOn (gw (Canon.a K K' ν t)) (Ioi (0 : ℝ)) := by
        have hat_p := (hball_env t (hsub_in (hsub2_1 (hsub_2 ht_δ)))).1
        have hg := (integrable_exp_neg_mul_sq (by positivity : 0 < Canon.a K K' ν t / 2)).integrableOn (s := Ioi (0 : ℝ))
        exact hg.congr_fun (fun x _ => by simp only [gw]; congr 1; ring) measurableSet_Ioi
      have hi : ∀ (u : Lp ℂ 2 (ouMeasure a₀)), u ∈ formDomain ha₀ → (∀ x ≥ 0, ‖ouRep ha₀ u x‖ ≤ C_Phi) →
          IntegrableOn (fun x => ‖ouRep ha₀ u x‖ ^ 2 * gw (Canon.a K K' ν t) x) (Ioi (0 : ℝ)) := fun u hum hub => by
        have hm : AEStronglyMeasurable (fun x => ‖ouRep ha₀ u x‖ ^ 2 * gw (Canon.a K K' ν t) x)
            (volume.restrict (Ioi (0 : ℝ))) :=
          (((((ouRep_spec ha₀ hum).1.mono Ioi_subset_Ici_self).norm.pow 2).mul
            (by unfold gw; fun_prop : Continuous (gw (Canon.a K K' ν t))).continuousOn)).aestronglyMeasurable measurableSet_Ioi
        refine (hgw_int.const_mul (C_Phi ^ 2)).mono' hm ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => ?_))
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos _ x).le)]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hub x (mem_Ioi.mp hx).le) 2) (gw_pos _ x).le
      have hPhi_b0 : ∀ x ≥ 0, ‖ouRep ha₀ (dom0Incl ha₀ (Phi_dom t)).1 x‖ ≤ C_Phi ∧
          ‖ouRep ha₀ (dom0Incl ha₀ (Phi_dom t)).2 x‖ ≤ C_Phi := fun x hx => by
        have hn_le : n_fn t ≤ n_fn β₀ + 1 := hball_n (lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_right _ _))
        have hn_p : 0 < n_fn t := hn_pos t (hsub_in (hsub2_1 (hsub_2 ht_δ)))
        obtain ⟨hb1, hb2⟩ := hCphi t ht_δ x hx
        have hfm1 : (dom0Incl ha₀ (phi_dom t)).1 ∈ formDomain ha₀ :=
          mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp (dom0ToDom ha₀ (phi_dom t)).2).1⟩
        have hfm2 : (dom0Incl ha₀ (phi_dom t)).2 ∈ formDomain ha₀ :=
          mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp (dom0ToDom ha₀ (phi_dom t)).2).2⟩
        dsimp only [Phi_dom]
        constructor
        · rw [map_smul, Prod.smul_fst, ouRep_smul_of_mem ha₀ _ hfm1 (smul_mem_formDomain ha₀ _ hfm1) hx,
            norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn_p]
          exact mul_le_mul hn_le hb1 (norm_nonneg _) (by linarith only [hn_p, hn_le])
        · rw [map_smul, Prod.smul_snd, ouRep_smul_of_mem ha₀ _ hfm2 (smul_mem_formDomain ha₀ _ hfm2) hx,
            norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn_p]
          exact mul_le_mul hn_le hb2 (norm_nonneg _) (by linarith only [hn_p, hn_le])
      have h1 := hi _ (hPhi1_mem t ht) fun x hx => (hPhi_b0 x hx).1
      have h2 := hi _ (hPhi2_mem t ht) fun x hx => (hPhi_b0 x hx).2
      rw [← hnorm_t]; unfold Canon.movingNormSq; rw [← integral_add h1 h2]
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
    have hd_sq : HasDerivAt (fun t => n_fn t ^ 2) (2 * n_fn β₀ * deriv n_fn β₀) β₀ := by
      have h := (hasDerivAt_pow 2 (n_fn β₀)).comp β₀ hd_n
      exact h.congr_deriv (by norm_num)
    have hraw := (hsum_hd.congr_of_eventuallyEq hev_sq.symm).unique hd_sq
    -- Identify component derivatives and combine moment integrals
    have hd1_eq : deriv (fun t => (dom0Incl ha₀ (Phi_dom t)).1) β₀ = (dom0Incl ha₀ (deriv Phi_dom β₀)).1 := by
      let p1 : H₀ →L[ℝ] Lp ℂ 2 (ouMeasure a₀) :=
        (ContinuousLinearMap.fst ℂ (Lp ℂ 2 (ouMeasure a₀)) (Lp ℂ 2 (ouMeasure a₀))).restrictScalars ℝ
      exact (p1.hasFDerivAt.comp_hasDerivAt β₀ hd_PhiH).deriv
    have hd2_eq : deriv (fun t => (dom0Incl ha₀ (Phi_dom t)).2) β₀ = (dom0Incl ha₀ (deriv Phi_dom β₀)).2 := by
      let p2 : H₀ →L[ℝ] Lp ℂ 2 (ouMeasure a₀) :=
        (ContinuousLinearMap.snd ℂ (Lp ℂ 2 (ouMeasure a₀)) (Lp ℂ 2 (ouMeasure a₀))).restrictScalars ℝ
      exact (p2.hasFDerivAt.comp_hasDerivAt β₀ hd_PhiH).deriv
    have hPhi0_eq : dom0Incl ha₀ (Phi_dom β₀) = Phi₀ := by rw [hPhi_0, dom0Incl_dom0OfDom]; rfl
    rw [hPhi0_eq, hd1_eq, hd2_eq] at hraw
    have hmom_add :
        (∫ x in Ioi (0 : ℝ), x ^ 2 * ‖ouRep ha₀ Phi₀.1 x‖ ^ 2 * gw a₀ x) +
        (∫ x in Ioi (0 : ℝ), x ^ 2 * ‖ouRep ha₀ Phi₀.2 x‖ ^ 2 * gw a₀ x) =
        ∫ x in Ioi (0 : ℝ), x ^ 2 * (‖ouRep ha₀ Phi₀.1 x‖ ^ 2 + ‖ouRep ha₀ Phi₀.2 x‖ ^ 2) * gw a₀ x := by
      have hm1 : IntegrableOn (fun x => x ^ 2 * ‖ouRep ha₀ Phi₀.1 x‖ ^ 2 * gw a₀ x) (Ioi (0 : ℝ)) := by
        have hv := (moment_sq_le_formNormSq_w12 ha₀ ⟨Phi₀.1, (Submodule.mem_prod.mp (((n_fn β₀ : ℝ) : ℂ) • phi₀).2).1⟩).1
        exact hv
      have hm2 : IntegrableOn (fun x => x ^ 2 * ‖ouRep ha₀ Phi₀.2 x‖ ^ 2 * gw a₀ x) (Ioi (0 : ℝ)) :=
        (moment_sq_le_formNormSq_w12 ha₀ ⟨Phi₀.2, (Submodule.mem_prod.mp (((n_fn β₀ : ℝ) : ℂ) • phi₀).2).2⟩).1
      rw [← integral_add hm1 hm2]
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
    have hin_scale : (inner ℂ Phi₀.1 (dom0Incl ha₀ (β₀ • deriv Phi_dom β₀)).1 +
        inner ℂ Phi₀.2 (dom0Incl ha₀ (β₀ • deriv Phi_dom β₀)).2).re =
        β₀ * ((inner ℂ Phi₀.1 (dom0Incl ha₀ (deriv Phi_dom β₀)).1).re +
          (inner ℂ Phi₀.2 (dom0Incl ha₀ (deriv Phi_dom β₀)).2).re) := by
      have hsm1 : (dom0Incl ha₀ (β₀ • deriv Phi_dom β₀)).1 =
          (β₀ : ℂ) • (dom0Incl ha₀ (deriv Phi_dom β₀)).1 := by
        rw [(dom0Incl ha₀).map_smul_of_tower]
        exact (Complex.coe_smul β₀ (dom0Incl ha₀ (deriv Phi_dom β₀)).1).symm
      have hsm2 : (dom0Incl ha₀ (β₀ • deriv Phi_dom β₀)).2 =
          (β₀ : ℂ) • (dom0Incl ha₀ (deriv Phi_dom β₀)).2 := by
        rw [(dom0Incl ha₀).map_smul_of_tower]
        exact (Complex.coe_smul β₀ (dom0Incl ha₀ (deriv Phi_dom β₀)).2).symm
      rw [hsm1, hsm2, inner_smul_right, inner_smul_right, ← mul_add, Complex.re_ofReal_mul, Complex.add_re]
    rw [hin_scale]
    have hmul := congrArg (β₀ * ·) hraw
    have hlhs : β₀ * ((2 * (inner ℂ Phi₀.1 (dom0Incl ha₀ (deriv Phi_dom β₀)).1).re -
          deriv (Canon.a K K' ν) β₀ / 2 * ∫ x in Ioi (0 : ℝ), x ^ 2 * ‖ouRep ha₀ Phi₀.1 x‖ ^ 2 * gw a₀ x) +
        (2 * (inner ℂ Phi₀.2 (dom0Incl ha₀ (deriv Phi_dom β₀)).2).re -
          deriv (Canon.a K K' ν) β₀ / 2 * ∫ x in Ioi (0 : ℝ), x ^ 2 * ‖ouRep ha₀ Phi₀.2 x‖ ^ 2 * gw a₀ x)) =
        2 * (β₀ * ((inner ℂ Phi₀.1 (dom0Incl ha₀ (deriv Phi_dom β₀)).1).re +
            (inner ℂ Phi₀.2 (dom0Incl ha₀ (deriv Phi_dom β₀)).2).re)) -
          (β₀ * deriv (Canon.a K K' ν) β₀ / 2) *
            ((∫ x in Ioi (0 : ℝ), x ^ 2 * ‖ouRep ha₀ Phi₀.1 x‖ ^ 2 * gw a₀ x) +
             (∫ x in Ioi (0 : ℝ), x ^ 2 * ‖ouRep ha₀ Phi₀.2 x‖ ^ 2 * gw a₀ x)) := by ring
    rw [hlhs, hmom_add] at hmul
    linarith only [hmul]
  -- (7e) Projection derivative identity at `β₀`
  have hdiff_proj : ∀ g : H₀,
      (β₀ • deriv (fun t => (dom0Incl ha₀).comp (Pi_dom t)) β₀) g =
        (β₀ • deriv ell_dom β₀) g • (((n_fn β₀ : ℝ) : ℂ) • (phi₀ : H₀)) +
        ell_dom β₀ g • dom0Incl ha₀ (β₀ • deriv Phi_dom β₀) := fun g => by
    have hd_P : HasDerivAt (fun t => (dom0Incl ha₀).comp (Pi_dom t)) ((dom0Incl ha₀).comp (deriv Pi_dom β₀)) β₀ :=
      hasDerivAt_comp_left_clm (dom0Incl ha₀) hd_Pi
    have hd_Pg : HasDerivAt (fun t => dom0Incl ha₀ (Pi_dom t g))
        ((deriv (fun t => (dom0Incl ha₀).comp (Pi_dom t)) β₀) g) β₀ := by
      have h1 : HasDerivAt (fun t => dom0Incl ha₀ (Pi_dom t g))
          ((dom0Incl ha₀ ∘SL deriv Pi_dom β₀) g) β₀ :=
        (hasDerivAt_clm_apply_clm hd_P (hasDerivAt_const β₀ g)).congr_deriv (by simp)
      rw [hd_P.deriv]; exact h1
    have hd_eg : HasDerivAt (fun t => ell_dom t g) ((deriv ell_dom β₀) g) β₀ :=
      (hasDerivAt_clm_apply_clm hd_ell (hasDerivAt_const β₀ g)).congr_deriv (by simp)
    have hd_RHS : HasDerivAt (fun t => ell_dom t g • dom0Incl ha₀ (Phi_dom t))
        ((deriv ell_dom β₀) g • dom0Incl ha₀ (Phi_dom β₀) + ell_dom β₀ g • dom0Incl ha₀ (deriv Phi_dom β₀)) β₀ := by
      let smulL : ℂ →L[ℝ] (H₀ →L[ℂ] H₀) :=
        LinearMap.mkContinuous
          { toFun := fun c => c • ContinuousLinearMap.id ℂ H₀
            map_add' := fun a b => add_smul a b _
            map_smul' := fun r a => by
              apply ContinuousLinearMap.ext; intro x
              change (r • a) • x = r • (a • x)
              exact smul_assoc r a x }
          1 fun c => by
            change ‖c • ContinuousLinearMap.id ℂ H₀‖ ≤ 1 * ‖c‖
            rw [one_mul, norm_smul]
            exact mul_le_of_le_one_right (norm_nonneg c) ContinuousLinearMap.norm_id_le
      have h1 : HasDerivAt (fun t => smulL (ell_dom t g)) (smulL ((deriv ell_dom β₀) g)) β₀ :=
        smulL.hasFDerivAt.comp_hasDerivAt β₀ hd_eg
      exact hasDerivAt_clm_apply_clm h1 hd_PhiH
    have hev : (fun t => dom0Incl ha₀ (Pi_dom t g)) =ᶠ[𝓝 β₀] fun t => ell_dom t g • dom0Incl ha₀ (Phi_dom t) :=
      Filter.eventually_of_mem hnhds fun t ht => by
        dsimp only
        rw [(hball_aux t ht).2.2.2.2.2.2.1 g, (dom0Incl ha₀).map_smul (ell_dom t g) (Phi_dom t)]
    have hraw := (hd_Pg.congr_of_eventuallyEq hev.symm).unique hd_RHS
    rw [hPhi_0, dom0Incl_dom0OfDom] at hraw
    have hscale := congrArg (β₀ • ·) hraw
    rw [smul_add] at hscale
    change (β₀ • deriv (fun t => (dom0Incl ha₀).comp (Pi_dom t)) β₀) g =
        β₀ • ((deriv ell_dom β₀) g • (((n_fn β₀ : ℝ) : ℂ) • (phi₀ : H₀))) +
        β₀ • (ell_dom β₀ g • dom0Incl ha₀ (deriv Phi_dom β₀)) at hscale
    have h1 : β₀ • ((deriv ell_dom β₀) g • (((n_fn β₀ : ℝ) : ℂ) • (phi₀ : H₀))) =
        (β₀ • deriv ell_dom β₀) g • (((n_fn β₀ : ℝ) : ℂ) • (phi₀ : H₀)) := by
      rw [smul_apply, smul_assoc]
    have h2 : β₀ • (ell_dom β₀ g • dom0Incl ha₀ (deriv Phi_dom β₀)) =
        ell_dom β₀ g • dom0Incl ha₀ (β₀ • deriv Phi_dom β₀) := by
      rw [(dom0Incl ha₀).map_smul_of_tower, smul_comm]
    rw [h1, h2] at hscale
    exact hscale
  -- (7f) Realness of `β₀ • deriv Phi_dom β₀`
  have hdiff_real : dom0StarL ha₀ (β₀ • deriv Phi_dom β₀) = β₀ • deriv Phi_dom β₀ := by
    have hd_st : HasDerivAt (fun t => dom0StarL ha₀ (Phi_dom t)) (dom0StarL ha₀ (deriv Phi_dom β₀)) β₀ :=
      (dom0StarL ha₀).hasFDerivAt.comp_hasDerivAt β₀ hd_Phi
    have hev : (fun t => dom0StarL ha₀ (Phi_dom t)) =ᶠ[𝓝 β₀] Phi_dom :=
      Filter.eventually_of_mem hnhds fun t ht => (hball_aux t ht).2.2.1
    have hraw := (hd_st.congr_of_eventuallyEq hev.symm).unique hd_Phi
    rw [map_smul, hraw]
  exact ⟨δ, {
    hδ := hδ
    hlam_cd := hlam_cd2.mono hsub_2
    hPi_cd := hPi_cd1.mono (hsub_2.trans hsub2_1)
    hphi_cd := hphi_cd
    hPhi_cd := hPhi_cd
    hell_cd := hell_cd
    hPi_0 := hPi_0
    hphi_0 := hphi_0
    hPhi_0 := hPhi_0
    hell_0 := hell_0
    hPi_star0 := hPi_star0
    hball := fun t ht => (hball_aux t ht).2
    henv := henv_phi
    hdiff_row := hdiff_row
    hdiff_col := hdiff_col
    hdiff_cancel := hdiff_cancel
    hdiff_norm := hdiff_norm
    hdiff_proj := hdiff_proj
    hdiff_real := hdiff_real }⟩

end SingleOuterModeC1

/-! ### Section 4: Shared Bundle `OuterC1At` and Headline Theorem `outerrowsv4_C1_actual` -/

section OuterC1Bundle

variable {K K' : ℝ → ℝ → ℝ}

/-- Shared opaque `Prop`-valued bundle packaging the simultaneous local `C¹` outer-mode families
for all three outer modes (`j = 1, 2, f`) on a common neighborhood `ball β₀ δ`, together with the
`C¹` operator derivative formula `ampparamv4:Ldot` and natural scale derivative bounds.
Reused in `ActualK6.lean` and `ActualK7.lean`. -/
structure OuterC1At (K K' : ℝ → ℝ → ℝ) {ν ρ_f : ℝ} (β₀ : ℝ)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (ha₀ : 0 < Canon.a K K' ν β₀) (δ : ℝ) : Prop where
  hδ : 0 < δ
  ha800 : 800 ≤ Canon.a K K' ν β₀
  hprof0 : IsCanonProf K K' ν β₀ (Canon.prof K K' ν β₀)
  hPs0 : 0 < Canon.Ps K K' ν β₀
  hPb0 : 0 < Canon.Pb K K' ν β₀
  hA_cd : ContDiffOn ℝ 1 (Canon.a K K' ν) (ball β₀ δ)
  hPb_cd : ContDiffOn ℝ 1 (Canon.Pb K K' ν) (ball β₀ δ)
  hA_vel : 19 / 10 ≤ β₀ * deriv (Canon.a K K' ν) β₀ ∧ β₀ * deriv (Canon.a K K' ν) β₀ ≤ 21 / 10
  hPb_vel : |β₀ * deriv (Canon.Pb K K' ν) β₀| ≤ (21 / 10 : ℝ) * Canon.Pb K K' ν β₀
  hn1_vel : |β₀ * deriv (fun t => outerScale1 (Canon.a K K' ν t) (Canon.Pb K K' ν t)) β₀| ≤
    3 * outerScale1 (Canon.a K K' ν β₀) (Canon.Pb K K' ν β₀)
  hn2_vel : |β₀ * deriv (fun t => outerScale2 (Canon.a K K' ν t) (Canon.Pb K K' ν t)) β₀| ≤
    3 * outerScale2 (Canon.a K K' ν β₀) (Canon.Pb K K' ν β₀)
  hnF_vel : |β₀ * deriv (fun t => outerScaleF (Canon.a K K' ν t) (Canon.Pb K K' ν t)) β₀| ≤
    3 * outerScaleF (Canon.a K K' ν β₀) (Canon.Pb K K' ν β₀)
  hLdot : HasDerivAt (Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀) (Canon.LdomDeriv K K' ν β₀ ha₀ β₀) β₀ ∧
    IsReactionDerivOp K K' ν β₀ ha₀ β₀ (Canon.reactionDerivOp K K' ν β₀ ha₀ β₀) ∧
    ∀ U : dom0Submodule ha₀,
      β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ U =
        ((β₀ * deriv (Canon.a K K' ν) β₀ : ℝ) : ℂ) • (-dom0Dil ha₀ U) +
        ((β₀ * deriv (Canon.mu K K' ν) β₀ : ℝ) : ℂ) • ((dom0Incl ha₀ U).1, 0) +
        R10.burnSource ν (Canon.prof K K' ν β₀) (Canon.reactionDerivOp K K' ν β₀ ha₀ β₀ U)
  hm1 : SingleOuterModeAt K K' β₀ hν1 hν2 ha₀ (Canon.a K K' ν β₀ : ℂ) (Canon.a K K' ν β₀ / 8)
    (Canon.lam1 K K' ν) (fun t => outerScale1 (Canon.a K K' ν t) (Canon.Pb K K' ν t))
    (Canon.phi1 K K' ν β₀ hν1 hν2.le ha₀) (fun t hat => Canon.phi1 K K' ν t hν1 hν2.le hat) δ
  hm2 : SingleOuterModeAt K K' β₀ hν1 hν2 ha₀ (2 * (Canon.a K K' ν β₀ : ℂ)) (Canon.a K K' ν β₀ / 8)
    (Canon.lam2 K K' ν) (fun t => outerScale2 (Canon.a K K' ν t) (Canon.Pb K K' ν t))
    (Canon.phi2 K K' ν β₀ hν1 hν2.le ha₀) (fun t hat => Canon.phi2 K K' ν t hν1 hν2.le hat) δ
  hmF : SingleOuterModeAt K K' β₀ hν1 hν2 ha₀
    (((Canon.Ps K K' ν β₀ ^ 2 * innerOmega1 ν : ℝ) : ℂ)) (ρ_f * Canon.Ps K K' ν β₀ ^ 2)
    (Canon.lamF K K' ν) (fun t => outerScaleF (Canon.a K K' ν t) (Canon.Pb K K' ν t))
    (Canon.phiF K K' ν β₀ hν1 hν2.le ha₀) (fun t hat => Canon.phiF K K' ν t hν1 hν2.le hat) δ

set_option maxHeartbeats 1600000 in
/-- **Shared simultaneous local `C¹` outer-mode bundle** on the constructed family `hF : ColdFamily K K'`.
Exports `OuterC1At` for all `β₀ ≥ β_min` alongside the `frozenallv4_five_family'` parameters
`(ε_star, hν1, hν2, ρ_f)`. -/
theorem outer_C1_bundle (hF : ColdFamily K K') :
    ∃ ε_star : ℝ, 0 < ε_star ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
        ∃ (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1),
        ∃ ρ_f β_min : ℝ,
          0 < innerOmega1 ν ∧ 0 < ρ_f ∧ ρ_f < innerOmega1 ν / 4 ∧
          ∀ β₀ ≥ β_min,
            0 < Canon.a K K' ν β₀ ∧
            ∀ (ha₀ : 0 < Canon.a K K' ν β₀),
              ∃ δ : ℝ, OuterC1At K K' (ρ_f := ρ_f) β₀ hν1 hν2 ha₀ δ := by
  obtain ⟨ε₁, hε₁, hfive⟩ := Canon.frozenallv4_five_family' hF
  obtain ⟨ε₂, hε₂, hfast⟩ := Canon.fasttransferv4_theorem_family' hF
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨hν1, hν2, _, _, _, _, _, β_5, hΩ₁, _, _, _, _, _, _, _, _, _, _, hfive_at⟩ :=
    hfive hL1 (by linarith only [hL2, min_le_left ε₁ ε₂])
  obtain ⟨_, _, ρ_f, _, _, _, β_f6, _, hρ_f, hρ_f_lt, _, _, _, _, hfast6_at⟩ :=
    hfast hL1 (by linarith only [hL2, min_le_right ε₁ ε₂]) (c_strip := 1 / 32)
      (by norm_num) (by norm_num) (A₀ := 6) (by norm_num)
  obtain ⟨_, _, _, _, _, _, β_st, hst⟩ := Canon.canon_central_static_family hF hν1 hν2
  obtain ⟨β_Ldot, hLdot_fam⟩ := Canon.canon_Ldot_family hF hν1 hν2
  obtain ⟨β_asm, hasm_all⟩ := ProfileC1.assemblev3_theorem hF
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨hA_cd, hMu_cd, _, hE_cd, hR_cd, _, _, hasm⟩ := hasm_all ν hνI
  let β_lo : ℝ := max (max (max β_5 β_f6) (max β_st β_Ldot)) (β_asm + 1)
  refine ⟨hν1, hν2, ρ_f, β_lo + 1, hΩ₁, hρ_f, hρ_f_lt, fun β₀ hβ₀ => ?_⟩
  have hβ_sub : ∀ t ∈ ball β₀ 1, β_lo < t := fun t ht => by
    rw [Metric.mem_ball, Real.dist_eq] at ht; linarith only [(abs_lt.mp ht).1, hβ₀]
  have hβ_ge : ∀ t, β_lo < t → β_5 ≤ t ∧ β_f6 ≤ t ∧ β_st ≤ t ∧ β_Ldot ≤ t ∧ β_asm < t := fun t ht => by
    have hle : β_lo ≤ t := ht.le
    simp only [β_lo, max_le_iff] at hle
    exact ⟨hle.1.1.1, hle.1.1.2, hle.1.2.1, hle.1.2.2, by linarith only [hle.2]⟩
  obtain ⟨hβ₀_5, hβ₀_f6, hβ₀_st, hβ₀_Ldot, hβ₀_asm⟩ := hβ_ge β₀ (by linarith only [hβ₀])
  obtain ⟨ha₀_ex, _⟩ := hfive_at β₀ hβ₀_5
  refine ⟨ha₀_ex, fun ha₀ => ?_⟩
  let a₀ := Canon.a K K' ν β₀
  let H₀ := H2 a₀
  let L₀ := Canon.L K K' ν β₀ hν1 hν2.le ha₀
  let R₀ := Canon.res K K' ν β₀ hν1 hν2.le ha₀
  let Pr₀ := Canon.prof K K' ν β₀
  have HR₀ := res_isResolventOn (K := K) (K' := K') hν1 hν2.le ha₀
  obtain ⟨hc₀, hPs₀_pos, _, _, hlamS0_neg, hlamA0_pos, hA1_0, h12_0, h2F_0, hexh0,
    _, _, _, _, _, _, _, _,
    hSp1_0, hd1_0, _, hrk1_0,
    hSp2_0, hd2_0, _, hrk2_0,
    _, _, _, _, _, _⟩ := (hfive_at β₀ hβ₀_5).2 ha₀
  obtain ⟨ha800, _, _, _, _, _, _, _, _, _, _, _, _, hlamA0_le1, _, _, _, _, _, _, _, _, _,
    hS0_0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := (hst β₀ hβ₀_st).2 ha₀
  obtain ⟨_, _, _, _, _, h6a2_lamF0, _, hlamF0_lt, _, hSpF_0, _, _, _, hrkF_0, _, _, _, _, _, _, _⟩ :=
    (hfast6_at β₀ hβ₀_f6).2 ha₀
  obtain ⟨hA_cd1, hMu_cd1, _, hLdot_ball⟩ := hLdot_fam β₀ hβ₀_Ldot ha₀
  -- Pick `z₀ = (a₀ / 32 : ℂ) ∈ nonEig L₀`
  let z₀ : ℂ := (((1 / 32 : ℝ) * a₀ : ℝ) : ℂ)
  have hz₀ : z₀ ∈ nonEig L₀ := hS0_0 (by
    rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)])
  -- Build relative perturbation `K_op, Kd_op` on `ball β₀ 1` (just like `Canon3.canon_domain_pert_bundle`)
  obtain ⟨L_dil, hL_dil⟩ := dilProd_comp_bounded ha₀ (R₀ z₀) (HR₀.mem z₀ hz₀)
  obtain ⟨K_op, hK_def⟩ : ∃ F : ℝ → H₀ →L[ℂ] H₀,
      F = fun t => (-(ProfileC1.refA K K' ν t - a₀)) • L_dil + (physMultPert K K' ν β₀ ha₀ t) * R₀ z₀ := ⟨_, rfl⟩
  obtain ⟨Kd_op, hKd_def⟩ : ∃ F : ℝ → H₀ →L[ℂ] H₀,
      F = fun t => (-(deriv (ProfileC1.refA K K' ν) t)) • L_dil + (physMultPertDeriv K K' ν ha₀ t) * R₀ z₀ := ⟨_, rfl⟩
  have hK_eq : ∀ t g, K_op t g =
      driftFamily ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0)
        (ProfileC1.refA K K' ν) (physMultPert K K' ν β₀ ha₀) t ⟨R₀ z₀ g, HR₀.mem z₀ hz₀ g⟩ -
      L₀ ⟨R₀ z₀ g, HR₀.mem z₀ hz₀ g⟩ := fun t g => by
    rw [hK_def]
    simp only [driftFamily, L₀, Canon.L, Pr₀, add_apply, smul_apply,
      hL_dil, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      Submodule.subtype_apply, ContinuousLinearMap.coe_coe]
    have hsm : (-(ProfileC1.refA K K' ν t - a₀)) • dilProd ha₀ ⟨R₀ z₀ g, HR₀.mem z₀ hz₀ g⟩ =
        -(((ProfileC1.refA K K' ν t - a₀ : ℝ) : ℂ) • dilProd ha₀ ⟨R₀ z₀ g, HR₀.mem z₀ hz₀ g⟩) := by
      rw [neg_smul]; congr 1
    rw [hsm]; change _ + physMultPert K K' ν β₀ ha₀ t (R₀ z₀ g) = _; abel
  have hK0 : K_op β₀ = 0 := by
    rw [hK_def]; dsimp only
    rw [sub_self, neg_zero, zero_smul, zero_add, physMultPert_self, zero_mul]
  obtain ⟨_, hM_d⟩ := physMultPert_C1 ha₀ (β₀ := β₀) hMu_cd hE_cd hR_cd
  have hK_c1 : ∀ᶠ t in 𝓝 β₀, HasDerivAt K_op (Kd_op t) t ∧ ContinuousAt Kd_op t := by
    rw [hK_def, hKd_def]
    filter_upwards [isOpen_Ioi.mem_nhds hβ₀_asm] with t ht
    have hAO := hA_cd.mono Ioi_subset_Ici_self
    have hdA : HasDerivAt (ProfileC1.refA K K' ν) (deriv (ProfileC1.refA K K' ν) t) t :=
      ((hAO.contDiffAt (isOpen_Ioi.mem_nhds ht)).differentiableAt one_ne_zero).hasDerivAt
    have hcA' : ContinuousAt (deriv (ProfileC1.refA K K' ν)) t :=
      continuousAt_deriv_of_contDiffOn_one isOpen_Ioi hAO ht
    exact ⟨(((hdA.sub_const a₀).neg).smul_const L_dil).add ((hM_d t ht).1.mul_const (R₀ z₀)),
      (hcA'.neg.smul continuousAt_const).add ((hM_d t ht).2.mul continuousAt_const)⟩
  have hKd_ev : ∀ᶠ t in 𝓝 β₀, HasDerivAt K_op (Kd_op t) t := hK_c1.mono fun _ h => h.1
  have hKdc_ev : ∀ᶠ t in 𝓝 β₀, ContinuousAt Kd_op t := hK_c1.mono fun _ h => h.2
  -- Shrink `δ_in ≤ 1` so that on `ball β₀ δ_in`, `|a_t - a₀| < a₀ / 16` AND `Pb_t ≤ 2 * Pb₀`
  have hA_cont0 : ContinuousAt (Canon.a K K' ν) β₀ :=
    (hA_cd1.contDiffAt (isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))).continuousAt
  have hPb_pos0 : 0 < Canon.Pb K K' ν β₀ := Pstar_pos ha₀
  have hPb_cont0 : ContinuousAt (Canon.Pb K K' ν) β₀ :=
    ContinuousAt.comp (g := Pstar) (f := Canon.a K K' ν)
      (contDiffOn_Pstar_Ioi.continuousOn.continuousAt (isOpen_Ioi.mem_nhds ha₀)) hA_cont0
  have hclose_ev : ∀ᶠ t in 𝓝 β₀, |Canon.a K K' ν t - a₀| < a₀ / 16 ∧ Canon.Pb K K' ν t < 2 * Canon.Pb K K' ν β₀ :=
    (hA_cont0.sub continuousAt_const |>.abs.eventually (gt_mem_nhds (by simpa using div_pos ha₀ (by norm_num : (0 : ℝ) < 16)))).and
      (hPb_cont0.eventually (gt_mem_nhds (by linarith only [hPb_pos0])))
  obtain ⟨δ_cl, hδ_cl, hball_cl⟩ := Metric.eventually_nhds_iff.mp hclose_ev
  let δ_in : ℝ := min 1 δ_cl
  have hδ_in : 0 < δ_in := lt_min one_pos hδ_cl
  -- Choose fixed uniform tail threshold `R` large enough that `20 * (4 * Pb₀)^2 / (1 + R)^2 ≤ 1`
  let R : ℝ := max 4 (20 * Canon.Pb K K' ν β₀)
  have hR4 : 4 ≤ R := le_max_left _ _
  -- Check `hball_env` on `ball β₀ δ_in`
  have hball_env : ∀ t ∈ ball β₀ δ_in,
      0 < Canon.a K K' ν t ∧
      (7 / 8 : ℝ) * a₀ ≤ Canon.a K K' ν t ∧
      Canon.a K K' ν t ≤ (9 / 8 : ℝ) * a₀ ∧
      |Canon.mu K K' ν t| ≤ 1 ∧
      IsCanonProf K K' ν t (Canon.prof K K' ν t) ∧
      (∀ ξ : Ici (0 : ℝ), ProfileC1.refEBcf K K' ν t ξ = ProfileC1.refE K K' ν t ξ) ∧
      (∀ ξ : Ici (0 : ℝ), ProfileC1.refRBcf K K' ν t ξ = ProfileC1.refR K K' ν t ξ) ∧
      (∀ ξ ≥ 0, 0 ≤ ProfileC1.refF K K' ν t ξ) ∧
      (∀ x ≥ R, ProfileC1.refE K K' ν t x ≤ 1) ∧
      (∀ x ≥ R, ProfileC1.refE K K' ν t x * ProfileC1.refF K K' ν t x ≤ 1) := by
    intro t ht
    have ht1 : t ∈ ball β₀ 1 := Metric.ball_subset_ball (min_le_left _ _) ht
    obtain ⟨hca, hcP⟩ := hball_cl (lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_right _ _))
    obtain ⟨ht_5, _, ht_st, _, ht_asm⟩ := hβ_ge t (hβ_sub t ht1)
    obtain ⟨hat_pos, hst_t⟩ := hst t ht_st
    obtain ⟨hat800, hprof_t, _, _, hmu_pos_t, hmu_le1_t, _, _, hPs_le2Pb, _⟩ := hst_t hat_pos
    obtain ⟨_, _, _, _, hFt_pos, _, _, _, _, _, _, _, hPmax_t, hBcf_t⟩ := hasm t ht_asm.le
    obtain ⟨ξm_t, hξm0_t, hξm_max_t, _, _, hP_rat_t, _, _, _, hE_far_t, _, hEF_far_t⟩ := hPmax_t
    let P_t := Real.sqrt (2 * Real.exp (ProfileC1.refW K K' ν t ξm_t) / ν)
    have hPb_t_pos : 0 < Canon.Pb K K' ν t := Pstar_pos hat_pos
    have hPt_le : P_t ≤ 4 * Canon.Pb K K' ν β₀ := by
      have hPs_t_eq : Canon.Ps K K' ν t = P_t := Ps_eq_of_maximizer hξm0_t hξm_max_t
      rw [hPs_t_eq] at hPs_le2Pb
      linarith only [hPs_le2Pb, hcP]
    refine ⟨hat_pos, by linarith only [(abs_lt.mp hca).1, ha800], by linarith only [(abs_lt.mp hca).2, ha800],
      by rw [abs_of_pos hmu_pos_t]; exact hmu_le1_t,
      hprof_t, fun ξ => (hBcf_t ξ).1, fun ξ => (hBcf_t ξ).2, fun ξ hξ => (hFt_pos ξ hξ).le,
      fun x hx => ?_, fun x hx => ?_⟩
    · have hx2 : 2 ≤ x := by linarith only [hR4, hx]
      have hE_up : ProfileC1.refE K K' ν t x ≤ 20 * P_t ^ 2 / (1 + x) ^ 2 := (hE_far_t x hx2).2
      have hnum : 20 * P_t ^ 2 ≤ (1 + x) ^ 2 := by
        have h1 : 20 * Canon.Pb K K' ν β₀ ≤ x := (le_max_right _ _).trans hx
        have h2 : P_t ^ 2 ≤ (4 * Canon.Pb K K' ν β₀) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hPt_le 2
        nlinarith only [h1, h2, hPb_pos0]
      exact hE_up.trans ((div_le_one (by positivity)).mpr hnum)
    · have hx2 : 2 ≤ x := by linarith only [hR4, hx]
      have hEF_up := hEF_far_t x hx2
      have hexp1 : Real.exp (-(P_t / 50)) ≤ 1 := Real.exp_le_one_iff.mpr (by
        have hP0 : 0 ≤ P_t := Real.sqrt_nonneg _; linarith only [hP0])
      exact hEF_up.trans ((div_le_one (by linarith only [hx2])).mpr (by linarith only [hexp1, hx2]))
  -- Scalar velocities and `outerScales_C1_and_deriv`
  obtain ⟨_, _, _, _, _, _, _, _, hvel0, _, _, _, _, _⟩ := hasm β₀ hβ₀_asm.le
  obtain ⟨hPb_cd, hn1_cd, hn2_cd, hnF_cd, hn1_vel, hn2_vel, hnF_vel⟩ :=
    outerScales_C1_and_deriv hδ_in (hA_cd1.mono (Metric.ball_subset_ball (min_le_left _ _)))
      (fun t ht => (hball_env t ht).1) ha800 ⟨hvel0.1, hvel0.2.1⟩ hvel0.2.2.2
  -- Helper: get real Hilbert-unit base eigenvectors for `lam1, lam2, lamF` at `β₀`
  have hnonEig_eig : ∀ (t : ℝ) (ha_t : 0 < Canon.a K K' ν t) (z : ℂ),
      z ∉ nonEig (Canon.L K K' ν t hν1 hν2.le ha_t) →
      ∃ w : (ouDomain ha_t).prod (ouDomain ha_t), (w : H2 (Canon.a K K' ν t)) ≠ 0 ∧
        Canon.L K K' ν t hν1 hν2.le ha_t w = z • (w : H2 (Canon.a K K' ν t)) := fun t ha_t z hnot => by
    by_contra hno; push Not at hno
    exact hnot fun w hw => by by_contra hw0; exact hno w hw0 hw
  have hbase_unit : ∀ (lam : ℝ), (lam : ℂ) ∉ nonEig L₀ →
      let φ := canonUnitEigen K K' ν β₀ hν1 hν2.le ha₀ lam
      L₀ φ = (lam : ℂ) • (φ : H₀) ∧ star (φ : H₀) = φ ∧ hilbNormSq (φ : H₀) = 1 := fun lam hnot => by
    obtain ⟨w, hw_ne, hw_eig⟩ := hnonEig_eig β₀ ha₀ (lam : ℂ) hnot
    let wStar : (ouDomain ha₀).prod (ouDomain ha₀) := starProdDom ha₀ w
    have hwStar_eig : L₀ wStar = (lam : ℂ) • (wStar : H₀) := by
      have hst := coupledOp_star ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0) w
      change coupledOp ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0) wStar = _
      rw [hst]
      change star (L₀ w) = _
      rw [hw_eig, Prod_Lp_star_smul, Complex.conj_ofReal]; rfl
    have hex_real : ∃ v : (ouDomain ha₀).prod (ouDomain ha₀),
        L₀ v = (lam : ℂ) • (v : H₀) ∧ star (v : H₀) = v ∧ (v : H₀) ≠ 0 := by
      let v₁ := w + wStar
      let v₂ := (-Complex.I) • (w - wStar)
      by_cases h1 : (v₁ : H₀) ≠ 0
      · exact ⟨v₁, by show L₀ (w + wStar) = _; rw [map_add, hw_eig, hwStar_eig, ← smul_add]; rfl,
          by show star ((w : H₀) + star (w : H₀)) = (w : H₀) + star (w : H₀); rw [Prod_Lp_star_add, star_star, add_comm], h1⟩
      · push Not at h1
        have hws : (wStar : H₀) = -(w : H₀) := eq_neg_of_add_eq_zero_right h1
        have h2ne : (v₂ : H₀) ≠ 0 := by
          intro h0
          have hsub0 : (w : H₀) - (wStar : H₀) = 0 :=
            (smul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
          have h2w : (2 : ℂ) • (w : H₀) = 0 := by
            rw [two_smul]; rw [hws, sub_neg_eq_add] at hsub0; exact hsub0
          exact hw_ne ((smul_eq_zero.mp h2w).resolve_left two_ne_zero)
        have h2r : star (v₂ : H₀) = v₂ := by
          have hsub : (w : H₀) - (wStar : H₀) = (w : H₀) + (-1 : ℂ) • (wStar : H₀) := by rw [neg_one_smul, sub_eq_add_neg]
          show star ((-Complex.I) • ((w : H₀) - (wStar : H₀))) = (-Complex.I) • ((w : H₀) - (wStar : H₀))
          rw [Prod_Lp_star_smul, map_neg, Complex.conj_I, neg_neg, hsub, Prod_Lp_star_add,
            Prod_Lp_star_smul, map_neg, map_one, neg_one_smul, show star (wStar : H₀) = (w : H₀) from star_star _,
            ← sub_eq_add_neg, ← neg_sub, smul_neg, ← neg_smul, neg_one_smul, ← sub_eq_add_neg]
          rfl
        refine ⟨v₂, ?_, h2r, h2ne⟩
        show L₀ ((-Complex.I) • (w - wStar)) = _
        rw [map_smul, map_sub, hw_eig, hwStar_eig, ← smul_sub, smul_comm]; rfl
    obtain ⟨h1, h2, h3, _⟩ := canonUnitEigen_spec (lam := lam) hν1 hν2.le ha₀ hex_real
    exact ⟨h1, h2, h3⟩
  -- Uniqueness inside each of the 3 base circles at `β₀`
  have h1_bds0 : 7 * a₀ / 8 < Canon.lam1 K K' ν β₀ ∧ Canon.lam1 K K' ν β₀ < 9 * a₀ / 8 := by
    have h := hd1_0
    rw [dist_eq_norm, show (Canon.lam1 K K' ν β₀ : ℂ) - (a₀ : ℂ) = ((Canon.lam1 K K' ν β₀ - a₀ : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs] at h
    exact ⟨by linarith only [(abs_lt.mp h).1], by linarith only [(abs_lt.mp h).2]⟩
  have h2_bds0 : 15 * a₀ / 8 < Canon.lam2 K K' ν β₀ ∧ Canon.lam2 K K' ν β₀ < 17 * a₀ / 8 := by
    have h := hd2_0
    rw [dist_eq_norm, show (Canon.lam2 K K' ν β₀ : ℂ) - 2 * (a₀ : ℂ) = ((Canon.lam2 K K' ν β₀ - 2 * a₀ : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs] at h
    exact ⟨by linarith only [(abs_lt.mp h).1], by linarith only [(abs_lt.mp h).2]⟩
  have hF_dist0 : dist (Canon.lamF K K' ν β₀ : ℂ) (((Canon.Ps K K' ν β₀ ^ 2 * innerOmega1 ν : ℝ) : ℂ)) <
      ρ_f * Canon.Ps K K' ν β₀ ^ 2 := by
    rw [dist_eq_norm, show (Canon.lamF K K' ν β₀ : ℂ) - (((Canon.Ps K K' ν β₀ ^ 2 * innerOmega1 ν : ℝ) : ℂ)) =
      ((Canon.lamF K K' ν β₀ - Canon.Ps K K' ν β₀ ^ 2 * innerOmega1 ν : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
    have h1 := hlamF0_lt
    have hP2 : 0 < Canon.Ps K K' ν β₀ ^ 2 := sq_pos_of_pos hPs₀_pos
    rw [show Canon.lamF K K' ν β₀ / Canon.Ps K K' ν β₀ ^ 2 - innerOmega1 ν =
      (Canon.lamF K K' ν β₀ - Canon.Ps K K' ν β₀ ^ 2 * innerOmega1 ν) / Canon.Ps K K' ν β₀ ^ 2 by
      field_simp [hP2.ne'], abs_div, abs_of_pos hP2, div_lt_iff₀ hP2] at h1
    exact h1
  have hPs0_lb : 6 * a₀ ^ 2 < (5 / 4 : ℝ) * Canon.Ps K K' ν β₀ ^ 2 * innerOmega1 ν := by
    have h1 := (abs_lt.mp hlamF0_lt).2
    have hP2 : 0 < Canon.Ps K K' ν β₀ ^ 2 := sq_pos_of_pos hPs₀_pos
    have h2 : Canon.lamF K K' ν β₀ / Canon.Ps K K' ν β₀ ^ 2 < (5 / 4 : ℝ) * innerOmega1 ν := by
      linarith only [h1, hρ_f_lt]
    rw [div_lt_iff₀ hP2] at h2
    linarith only [h6a2_lamF0, h2]
  -- Base unit eigenvectors
  obtain ⟨hphi1_eig, hphi1_star, hphi1_hilb⟩ := hbase_unit (Canon.lam1 K K' ν β₀)
    ((hexh0 _ (by simp only [Complex.ofReal_re]; linarith only [h1_bds0.1, ha800])).mpr (Or.inr (Or.inr (Or.inl rfl))))
  obtain ⟨hphi2_eig, hphi2_star, hphi2_hilb⟩ := hbase_unit (Canon.lam2 K K' ν β₀)
    ((hexh0 _ (by simp only [Complex.ofReal_re]; linarith only [h2_bds0.1, ha800])).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  obtain ⟨hphiF_eig, hphiF_star, hphiF_hilb⟩ := hbase_unit (Canon.lamF K K' ν β₀)
    ((hexh0 _ (by simp only [Complex.ofReal_re]; nlinarith only [h6a2_lamF0, ha800])).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  -- Run `single_outer_mode_C1` for `j = 1`
  obtain ⟨δ₁, hm1⟩ := single_outer_mode_C1 (c := (a₀ : ℂ)) (Complex.conj_ofReal a₀)
    hν1 hν2 ha₀ ha800 hδ_in (by positivity : 0 < a₀ / 8) hR4
    hz₀ hK_eq hK0 hKd_ev hKdc_ev (hLdot_ball β₀ (Metric.mem_ball_self one_pos)).1
    (hA_cd1.mono (Metric.ball_subset_ball (min_le_left _ _))) hball_env
    hn1_cd (fun t ht => outerScale1_pos (hball_env t ht).1 (Pstar_pos (hball_env t ht).1))
    hSp1_0 hrk1_0 hd1_0
    (fun u μ hu_ne hu_eig hμd => by
      have hre : 7 * a₀ / 8 < μ.re ∧ μ.re < 9 * a₀ / 8 := by
        have h1 := Complex.abs_re_le_norm (μ - (a₀ : ℂ))
        rw [Complex.sub_re, Complex.ofReal_re] at h1; rw [dist_eq_norm] at hμd
        have h2 := abs_lt.mp (lt_of_le_of_lt h1 hμd)
        exact ⟨by linarith only [h2.1], by linarith only [h2.2]⟩
      have hnot : μ ∉ nonEig L₀ := fun hm => hu_ne (hm u hu_eig)
      rcases (hexh0 μ (by linarith only [hre.1, ha800])).mp hnot with h | h | h | h | h
      · exfalso; rw [h, Complex.ofReal_re] at hre; linarith only [hre.1, hlamS0_neg, ha800]
      · exfalso; rw [h, Complex.ofReal_re] at hre; linarith only [hre.1, (abs_le.mp hlamA0_le1).2, ha800]
      · exact h
      · exfalso; rw [h, Complex.ofReal_re] at hre; linarith only [hre.2, h2_bds0.1, ha800]
      · exfalso; rw [h, Complex.ofReal_re] at hre; nlinarith only [hre.2, h6a2_lamF0, ha800])
    hphi1_eig hphi1_star hphi1_hilb (fun t hat => Canon.phi1 K K' ν t hν1 hν2.le hat)
    (fun μ hμd => by
      rw [dist_eq_norm, show (μ : ℂ) - (a₀ : ℂ) = ((μ - a₀ : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs] at hμd
      linarith only [(abs_lt.mp hμd).1, ha800])
    (fun t ht ha_t μ hμd ⟨w, hw_ne, hw_eig⟩ => by
      have ht1 : t ∈ ball β₀ 1 := Metric.ball_subset_ball (min_le_left _ _) ht
      obtain ⟨ht_5, _, ht_st, _, _⟩ := hβ_ge t (hβ_sub t ht1)
      obtain ⟨hca, _⟩ := hball_cl (lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_right _ _))
      obtain ⟨_, _, _, _, hS_neg, _, _, _, h2F, hexh_t, _, _, _, _, _, _, _, _,
        _, _, _, _, _, hd2_t, _, _, _, _, _, _, _, _⟩ := (hfive_at t ht_5).2 ha_t
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hA_le1, _⟩ := (hst t ht_st).2 ha_t
      rw [dist_eq_norm, show (μ : ℂ) - (a₀ : ℂ) = ((μ - a₀ : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs] at hμd
      have h2_lo : 15 * Canon.a K K' ν t / 8 < Canon.lam2 K K' ν t := by
        rw [dist_eq_norm, show (Canon.lam2 K K' ν t : ℂ) - 2 * (Canon.a K K' ν t : ℂ) =
          ((Canon.lam2 K K' ν t - 2 * Canon.a K K' ν t : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs] at hd2_t
        linarith only [(abs_lt.mp hd2_t).1]
      have hnot : (μ : ℂ) ∉ nonEig (Canon.L K K' ν t hν1 hν2.le ha_t) := fun hm => hw_ne (hm w hw_eig)
      rcases (hexh_t (μ : ℂ) (by simp only [Complex.ofReal_re]; linarith only [(abs_lt.mp hμd).1, ha800, ha_t])).mp hnot
        with h | h | h | h | h
      · exfalso; have := Complex.ofReal_injective h; linarith only [this, (abs_lt.mp hμd).1, hS_neg, ha800]
      · exfalso; have := Complex.ofReal_injective h; linarith only [this, (abs_lt.mp hμd).1, (abs_le.mp hA_le1).2, ha800]
      · exact Complex.ofReal_injective h
      · exfalso; have := Complex.ofReal_injective h; linarith only [this, (abs_lt.mp hμd).2, h2_lo, (abs_lt.mp hca).1, ha800]
      · exfalso; have := Complex.ofReal_injective h; linarith only [this, (abs_lt.mp hμd).2, h2_lo, h2F, (abs_lt.mp hca).1, ha800])
    (fun t ht ha_t w hw_ne hw_star hw_eig => by
      have ht1 : t ∈ ball β₀ 1 := Metric.ball_subset_ball (min_le_left _ _) ht
      obtain ⟨ht_5, _, _, _, _⟩ := hβ_ge t (hβ_sub t ht1)
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSp1_t, hd1_t, _, hrk1_t, _⟩ :=
        (hfive_at t ht_5).2 ha_t
      exact real_eigen_eq_smul_canonUnitEigen hν1 hν2.le ha_t (by positivity) hSp1_t hrk1_t hd1_t hw_eig hw_star hw_ne)
  -- Run `single_outer_mode_C1` for `j = 2`
  obtain ⟨δ₂, hm2⟩ := single_outer_mode_C1 (c := 2 * (a₀ : ℂ))
    (by rw [map_mul, map_ofNat, Complex.conj_ofReal])
    hν1 hν2 ha₀ ha800 hδ_in (by positivity : 0 < a₀ / 8) hR4
    hz₀ hK_eq hK0 hKd_ev hKdc_ev (hLdot_ball β₀ (Metric.mem_ball_self one_pos)).1
    (hA_cd1.mono (Metric.ball_subset_ball (min_le_left _ _))) hball_env
    hn2_cd (fun t ht => outerScale2_pos (hball_env t ht).1 (Pstar_pos (hball_env t ht).1))
    hSp2_0 hrk2_0 hd2_0
    (fun u μ hu_ne hu_eig hμd => by
      have hre : 15 * a₀ / 8 < μ.re ∧ μ.re < 17 * a₀ / 8 := by
        have h1 := Complex.abs_re_le_norm (μ - 2 * (a₀ : ℂ))
        rw [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h1
        rw [dist_eq_norm] at hμd
        have h2 := abs_lt.mp (lt_of_le_of_lt h1 hμd)
        exact ⟨by linarith only [h2.1], by linarith only [h2.2]⟩
      have hnot : μ ∉ nonEig L₀ := fun hm => hu_ne (hm u hu_eig)
      rcases (hexh0 μ (by linarith only [hre.1, ha800])).mp hnot with h | h | h | h | h
      · exfalso; rw [h, Complex.ofReal_re] at hre; linarith only [hre.1, hlamS0_neg, ha800]
      · exfalso; rw [h, Complex.ofReal_re] at hre; linarith only [hre.1, (abs_le.mp hlamA0_le1).2, ha800]
      · exfalso; rw [h, Complex.ofReal_re] at hre; linarith only [hre.1, h1_bds0.2, ha800]
      · exact h
      · exfalso; rw [h, Complex.ofReal_re] at hre; nlinarith only [hre.2, h6a2_lamF0, ha800])
    hphi2_eig hphi2_star hphi2_hilb (fun t hat => Canon.phi2 K K' ν t hν1 hν2.le hat)
    (fun μ hμd => by
      rw [dist_eq_norm, show (μ : ℂ) - 2 * (a₀ : ℂ) = ((μ - 2 * a₀ : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs] at hμd
      linarith only [(abs_lt.mp hμd).1, ha800])
    (fun t ht ha_t μ hμd ⟨w, hw_ne, hw_eig⟩ => by
      have ht1 : t ∈ ball β₀ 1 := Metric.ball_subset_ball (min_le_left _ _) ht
      obtain ⟨ht_5, ht_f6, ht_st, _, _⟩ := hβ_ge t (hβ_sub t ht1)
      obtain ⟨hca, _⟩ := hball_cl (lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_right _ _))
      obtain ⟨_, _, _, _, hS_neg, _, _, _, _, hexh_t, _, _, _, _, _, _, _, _,
        _, hd1_t, _, _, _, _, _, _, _, _, _, _, _, _⟩ := (hfive_at t ht_5).2 ha_t
      obtain ⟨_, _, _, _, _, h6a2_t, _⟩ := (hfast6_at t ht_f6).2 ha_t
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hA_le1, _⟩ := (hst t ht_st).2 ha_t
      rw [dist_eq_norm, show (μ : ℂ) - 2 * (a₀ : ℂ) = ((μ - 2 * a₀ : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs] at hμd
      have h1_hi : Canon.lam1 K K' ν t < 9 * Canon.a K K' ν t / 8 := by
        rw [dist_eq_norm, show (Canon.lam1 K K' ν t : ℂ) - (Canon.a K K' ν t : ℂ) =
          ((Canon.lam1 K K' ν t - Canon.a K K' ν t : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs] at hd1_t
        linarith only [(abs_lt.mp hd1_t).2]
      have hnot : (μ : ℂ) ∉ nonEig (Canon.L K K' ν t hν1 hν2.le ha_t) := fun hm => hw_ne (hm w hw_eig)
      rcases (hexh_t (μ : ℂ) (by simp only [Complex.ofReal_re]; linarith only [(abs_lt.mp hμd).1, ha800, ha_t])).mp hnot
        with h | h | h | h | h
      · exfalso; have := Complex.ofReal_injective h; linarith only [this, (abs_lt.mp hμd).1, hS_neg, ha800]
      · exfalso; have := Complex.ofReal_injective h; linarith only [this, (abs_lt.mp hμd).1, (abs_le.mp hA_le1).2, ha800]
      · exfalso; have := Complex.ofReal_injective h; linarith only [this, (abs_lt.mp hμd).1, h1_hi, (abs_lt.mp hca).2, ha800]
      · exact Complex.ofReal_injective h
      · exfalso; have := Complex.ofReal_injective h
        have hat_lo : 7 * a₀ / 8 ≤ Canon.a K K' ν t := by linarith only [(abs_lt.mp hca).1, ha800]
        nlinarith only [this, (abs_lt.mp hμd).2, h6a2_t, hat_lo, ha800])
    (fun t ht ha_t w hw_ne hw_star hw_eig => by
      have ht1 : t ∈ ball β₀ 1 := Metric.ball_subset_ball (min_le_left _ _) ht
      obtain ⟨ht_5, _, _, _, _⟩ := hβ_ge t (hβ_sub t ht1)
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSp2_t, hd2_t, _, hrk2_t, _⟩ :=
        (hfive_at t ht_5).2 ha_t
      exact real_eigen_eq_smul_canonUnitEigen hν1 hν2.le ha_t (by positivity) hSp2_t hrk2_t hd2_t hw_eig hw_star hw_ne)
  -- Run `single_outer_mode_C1` for `j = f`
  obtain ⟨δF, hmF⟩ := single_outer_mode_C1 (c := (((Canon.Ps K K' ν β₀ ^ 2 * innerOmega1 ν : ℝ) : ℂ)))
    (Complex.conj_ofReal _)
    hν1 hν2 ha₀ ha800 hδ_in (mul_pos hρ_f (sq_pos_of_pos hPs₀_pos)) hR4
    hz₀ hK_eq hK0 hKd_ev hKdc_ev (hLdot_ball β₀ (Metric.mem_ball_self one_pos)).1
    (hA_cd1.mono (Metric.ball_subset_ball (min_le_left _ _))) hball_env
    hnF_cd (fun t ht => outerScaleF_pos (hball_env t ht).1 (Pstar_pos (hball_env t ht).1))
    hSpF_0 hrkF_0 hF_dist0
    (fun u μ hu_ne hu_eig hμd => by
      have hre_lo : (3 / 4 : ℝ) * Canon.Ps K K' ν β₀ ^ 2 * innerOmega1 ν < μ.re := by
        have h1 := Complex.abs_re_le_norm (μ - (((Canon.Ps K K' ν β₀ ^ 2 * innerOmega1 ν : ℝ) : ℂ)))
        rw [Complex.sub_re, Complex.ofReal_re] at h1; rw [dist_eq_norm] at hμd
        have h2 := (abs_lt.mp (lt_of_le_of_lt h1 hμd)).1
        have h3 : ρ_f * Canon.Ps K K' ν β₀ ^ 2 < (1 / 4 : ℝ) * Canon.Ps K K' ν β₀ ^ 2 * innerOmega1 ν := by
          nlinarith only [hρ_f_lt, sq_pos_of_pos hPs₀_pos]
        linarith only [h2, h3]
      have hre_gt : (18 / 5 : ℝ) * a₀ ^ 2 < μ.re := by nlinarith only [hre_lo, hPs0_lb]
      have hnot : μ ∉ nonEig L₀ := fun hm => hu_ne (hm u hu_eig)
      rcases (hexh0 μ (by nlinarith only [hre_gt, ha800])).mp hnot with h | h | h | h | h
      · exfalso; rw [h, Complex.ofReal_re] at hre_gt; nlinarith only [hre_gt, hlamS0_neg, ha800]
      · exfalso; rw [h, Complex.ofReal_re] at hre_gt; nlinarith only [hre_gt, (abs_le.mp hlamA0_le1).2, ha800]
      · exfalso; rw [h, Complex.ofReal_re] at hre_gt; nlinarith only [hre_gt, h1_bds0.2, ha800]
      · exfalso; rw [h, Complex.ofReal_re] at hre_gt; nlinarith only [hre_gt, h2_bds0.2, ha800]
      · exact h)
    hphiF_eig hphiF_star hphiF_hilb (fun t hat => Canon.phiF K K' ν t hν1 hν2.le hat)
    (fun μ hμd => by
      rw [dist_eq_norm, show (μ : ℂ) - (((Canon.Ps K K' ν β₀ ^ 2 * innerOmega1 ν : ℝ) : ℂ)) =
        ((μ - Canon.Ps K K' ν β₀ ^ 2 * innerOmega1 ν : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs] at hμd
      have h1 := (abs_lt.mp hμd).1
      have h2 : ρ_f * Canon.Ps K K' ν β₀ ^ 2 < (1 / 4 : ℝ) * Canon.Ps K K' ν β₀ ^ 2 * innerOmega1 ν := by
        nlinarith only [hρ_f_lt, sq_pos_of_pos hPs₀_pos]
      nlinarith only [h1, h2, hPs0_lb, ha800])
    (fun t ht ha_t μ hμd ⟨w, hw_ne, hw_eig⟩ => by
      have ht1 : t ∈ ball β₀ 1 := Metric.ball_subset_ball (min_le_left _ _) ht
      obtain ⟨ht_5, _, ht_st, _, _⟩ := hβ_ge t (hβ_sub t ht1)
      obtain ⟨hca, _⟩ := hball_cl (lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_right _ _))
      obtain ⟨_, _, _, _, hS_neg, _, _, _, _, hexh_t, _, _, _, _, _, _, _, _,
        _, hd1_t, _, _, _, hd2_t, _, _, _, _, _, _, _, _⟩ := (hfive_at t ht_5).2 ha_t
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hA_le1, _⟩ := (hst t ht_st).2 ha_t
      rw [dist_eq_norm, show (μ : ℂ) - (((Canon.Ps K K' ν β₀ ^ 2 * innerOmega1 ν : ℝ) : ℂ)) =
        ((μ - Canon.Ps K K' ν β₀ ^ 2 * innerOmega1 ν : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs] at hμd
      have h1 := (abs_lt.mp hμd).1
      have h2 : ρ_f * Canon.Ps K K' ν β₀ ^ 2 < (1 / 4 : ℝ) * Canon.Ps K K' ν β₀ ^ 2 * innerOmega1 ν := by
        nlinarith only [hρ_f_lt, sq_pos_of_pos hPs₀_pos]
      have hμ_gt : (18 / 5 : ℝ) * a₀ ^ 2 < μ := by nlinarith only [h1, h2, hPs0_lb]
      have h1_hi : Canon.lam1 K K' ν t < 9 * Canon.a K K' ν t / 8 := by
        rw [dist_eq_norm, show (Canon.lam1 K K' ν t : ℂ) - (Canon.a K K' ν t : ℂ) =
          ((Canon.lam1 K K' ν t - Canon.a K K' ν t : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs] at hd1_t
        linarith only [(abs_lt.mp hd1_t).2]
      have h2_hi : Canon.lam2 K K' ν t < 17 * Canon.a K K' ν t / 8 := by
        rw [dist_eq_norm, show (Canon.lam2 K K' ν t : ℂ) - 2 * (Canon.a K K' ν t : ℂ) =
          ((Canon.lam2 K K' ν t - 2 * Canon.a K K' ν t : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs] at hd2_t
        linarith only [(abs_lt.mp hd2_t).2]
      have hat_hi : Canon.a K K' ν t ≤ 9 * a₀ / 8 := by linarith only [(abs_lt.mp hca).2, ha800]
      have hnot : (μ : ℂ) ∉ nonEig (Canon.L K K' ν t hν1 hν2.le ha_t) := fun hm => hw_ne (hm w hw_eig)
      rcases (hexh_t (μ : ℂ) (by simp only [Complex.ofReal_re]; nlinarith only [hμ_gt, ha800, ha_t])).mp hnot
        with h | h | h | h | h
      · exfalso; have := Complex.ofReal_injective h; nlinarith only [this, hμ_gt, hS_neg, ha800]
      · exfalso; have := Complex.ofReal_injective h; nlinarith only [this, hμ_gt, (abs_le.mp hA_le1).2, ha800]
      · exfalso; have := Complex.ofReal_injective h; nlinarith only [this, hμ_gt, h1_hi, hat_hi, ha800]
      · exfalso; have := Complex.ofReal_injective h; nlinarith only [this, hμ_gt, h2_hi, hat_hi, ha800]
      · exact Complex.ofReal_injective h)
    (fun t ht ha_t w hw_ne hw_star hw_eig => by
      have ht1 : t ∈ ball β₀ 1 := Metric.ball_subset_ball (min_le_left _ _) ht
      obtain ⟨ht_5, ht_f6, _, _, _⟩ := hβ_ge t (hβ_sub t ht1)
      obtain ⟨_, _, _, _, _, _, _, hlamF_lt_t, _, hSpF_t, _, _, _, hrkF_t, _, _, _, _, _, _, _⟩ :=
        (hfast6_at t ht_f6).2 ha_t
      have hP2t : 0 < Canon.Ps K K' ν t ^ 2 := sq_pos_of_pos ((hfive_at t ht_5).2 ha_t).2.1
      have hdF_t : dist (Canon.lamF K K' ν t : ℂ) (((Canon.Ps K K' ν t ^ 2 * innerOmega1 ν : ℝ) : ℂ)) <
          ρ_f * Canon.Ps K K' ν t ^ 2 := by
        rw [dist_eq_norm, show (Canon.lamF K K' ν t : ℂ) - (((Canon.Ps K K' ν t ^ 2 * innerOmega1 ν : ℝ) : ℂ)) =
          ((Canon.lamF K K' ν t - Canon.Ps K K' ν t ^ 2 * innerOmega1 ν : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs]
        have h1 := hlamF_lt_t
        rw [show Canon.lamF K K' ν t / Canon.Ps K K' ν t ^ 2 - innerOmega1 ν =
          (Canon.lamF K K' ν t - Canon.Ps K K' ν t ^ 2 * innerOmega1 ν) / Canon.Ps K K' ν t ^ 2 by
          field_simp [hP2t.ne'], abs_div, abs_of_pos hP2t, div_lt_iff₀ hP2t] at h1
        exact h1
      exact real_eigen_eq_smul_canonUnitEigen hν1 hν2.le ha_t (mul_pos hρ_f hP2t) hSpF_t hrkF_t hdF_t
        hw_eig hw_star hw_ne)
  -- Take common radius `δ = min (min δ_in δ₁) (min δ₂ δF)`
  let δ : ℝ := min (min δ_in δ₁) (min δ₂ δF)
  have hδ : 0 < δ := lt_min (lt_min hδ_in hm1.hδ) (lt_min hm2.hδ hmF.hδ)
  have hδ_in_le : δ ≤ δ_in := (min_le_left _ _).trans (min_le_left _ _)
  have hδ1_le : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ2_le : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hδF_le : δ ≤ δF := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨δ, {
    hδ := hδ
    ha800 := ha800
    hprof0 := hc₀
    hPs0 := hPs₀_pos
    hPb0 := hPb_pos0
    hA_cd := hA_cd1.mono (Metric.ball_subset_ball (hδ_in_le.trans (min_le_left _ _)))
    hPb_cd := hPb_cd.mono (Metric.ball_subset_ball hδ_in_le)
    hA_vel := ⟨hvel0.1, hvel0.2.1⟩
    hPb_vel := hvel0.2.2.2
    hn1_vel := hn1_vel
    hn2_vel := hn2_vel
    hnF_vel := hnF_vel
    hLdot := hLdot_ball β₀ (Metric.mem_ball_self one_pos)
    hm1 := hm1.mono hδ hδ1_le
    hm2 := hm2.mono hδ hδ2_le
    hmF := hmF.mono hδ hδF_le }⟩

set_option maxHeartbeats 2400000 in
/-- **Track A Item 3a — Lemma `outerrowsv4:C1` (`paper.txt` lines 18191–18322)** instantiated on
the constructed `ColdFamily K K'` and named canonical outer mode families `Canon.lam1/2/F`,
`Canon.Pi1/2/F`, `Canon.phi1dom/2dom/Fdom`, `Canon.Phi1dom/2dom/Fdom`, `Canon.ell1dom/2dom/Fdom`.

Existential binders: ONLY the real constants `ε_star, ρ_f, β_min`, the proofs `hν1, hν2`, the
local `C¹` ball radius `δ : ℝ`, and the uniform pointwise envelope constants `C_env₁, C_env₂, C_envF : ℝ`. -/
theorem outerrowsv4_C1_actual (hF : ColdFamily K K') :
    ∃ ε_star : ℝ, 0 < ε_star ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
        ∃ (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1),
        ∃ ρ_f β_min : ℝ,
          0 < innerOmega1 ν ∧ 0 < ρ_f ∧ ρ_f < innerOmega1 ν / 4 ∧
          ∀ β₀ ≥ β_min,
            0 < Canon.a K K' ν β₀ ∧
            ∀ (ha₀ : 0 < Canon.a K K' ν β₀),
              ∃ δ C_env1 C_env2 C_envF : ℝ,
                0 < δ ∧ 0 ≤ C_env1 ∧ 0 ≤ C_env2 ∧ 0 ≤ C_envF ∧
                -- (1) `C¹` regularity on `ball β₀ δ` of all 3 outer eigenvalues, projections, columns, and rows
                ContDiffOn ℝ 1 (Canon.lam1 K K' ν) (ball β₀ δ) ∧
                ContDiffOn ℝ 1 (Canon.lam2 K K' ν) (ball β₀ δ) ∧
                ContDiffOn ℝ 1 (Canon.lamF K K' ν) (ball β₀ δ) ∧
                ContDiffOn ℝ 1 (Canon.Pi1 K K' ν β₀ hν1 hν2.le ha₀) (ball β₀ δ) ∧
                ContDiffOn ℝ 1 (Canon.Pi2 K K' ν β₀ hν1 hν2.le ha₀) (ball β₀ δ) ∧
                ContDiffOn ℝ 1 (Canon.PiF K K' ν β₀ hν1 hν2.le ha₀ ρ_f) (ball β₀ δ) ∧
                ContDiffOn ℝ 1 (Canon.Phi1dom K K' ν β₀ hν1 hν2.le ha₀) (ball β₀ δ) ∧
                ContDiffOn ℝ 1 (Canon.Phi2dom K K' ν β₀ hν1 hν2.le ha₀) (ball β₀ δ) ∧
                ContDiffOn ℝ 1 (Canon.PhiFdom K K' ν β₀ hν1 hν2.le ha₀ ρ_f) (ball β₀ δ) ∧
                ContDiffOn ℝ 1 (Canon.ell1dom K K' ν β₀ hν1 hν2.le ha₀) (ball β₀ δ) ∧
                ContDiffOn ℝ 1 (Canon.ell2dom K K' ν β₀ hν1 hν2.le ha₀) (ball β₀ δ) ∧
                ContDiffOn ℝ 1 (Canon.ellFdom K K' ν β₀ hν1 hν2.le ha₀ ρ_f) (ball β₀ δ) ∧
                -- (2) Base-point agreement at `t = β₀` with natural-space objects
                (dom0Incl ha₀).comp (Canon.Pi1 K K' ν β₀ hν1 hν2.le ha₀ β₀) = Canon.riesz1 K K' ν β₀ hν1 hν2.le ha₀ ∧
                (dom0Incl ha₀).comp (Canon.Pi2 K K' ν β₀ hν1 hν2.le ha₀ β₀) = Canon.riesz2 K K' ν β₀ hν1 hν2.le ha₀ ∧
                (dom0Incl ha₀).comp (Canon.PiF K K' ν β₀ hν1 hν2.le ha₀ ρ_f β₀) = Canon.rieszF K K' ν β₀ hν1 hν2.le ha₀ ρ_f ∧
                Canon.Phi1dom K K' ν β₀ hν1 hν2.le ha₀ β₀ = dom0OfDom ha₀ (Canon.Phi1 K K' ν β₀ hν1 hν2.le ha₀) ∧
                Canon.Phi2dom K K' ν β₀ hν1 hν2.le ha₀ β₀ = dom0OfDom ha₀ (Canon.Phi2 K K' ν β₀ hν1 hν2.le ha₀) ∧
                Canon.PhiFdom K K' ν β₀ hν1 hν2.le ha₀ ρ_f β₀ = dom0OfDom ha₀ (Canon.PhiF K K' ν β₀ hν1 hν2.le ha₀) ∧
                Canon.ell1dom K K' ν β₀ hν1 hν2.le ha₀ β₀ = Canon.ell1 K K' ν β₀ hν1 hν2.le ha₀ ∧
                Canon.ell2dom K K' ν β₀ hν1 hν2.le ha₀ β₀ = Canon.ell2 K K' ν β₀ hν1 hν2.le ha₀ ∧
                Canon.ellFdom K K' ν β₀ hν1 hν2.le ha₀ ρ_f β₀ = Canon.ellF K K' ν β₀ hν1 hν2.le ha₀ ρ_f ∧
                -- (3) Realness, moving-Gaussian natural normalizations, continuous signs, rank-1 factorizations,
                -- uniform boundedness envelopes, and cross-parameter natural eigenmode identification on `ball β₀ δ`
                ∀ t ∈ ball β₀ δ,
                  -- Mode 1
                  dom0StarL ha₀ (Canon.Phi1dom K K' ν β₀ hν1 hν2.le ha₀ t) = Canon.Phi1dom K K' ν β₀ hν1 hν2.le ha₀ t ∧
                  (∀ g, Canon.ell1dom K K' ν β₀ hν1 hν2.le ha₀ t (star g) = conj (Canon.ell1dom K K' ν β₀ hν1 hν2.le ha₀ t g)) ∧
                  Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t (Canon.Phi1dom K K' ν β₀ hν1 hν2.le ha₀ t) =
                    (Canon.lam1 K K' ν t : ℂ) • dom0Incl ha₀ (Canon.Phi1dom K K' ν β₀ hν1 hν2.le ha₀ t) ∧
                  (∀ g, Canon.Pi1 K K' ν β₀ hν1 hν2.le ha₀ t g =
                    Canon.ell1dom K K' ν β₀ hν1 hν2.le ha₀ t g • Canon.Phi1dom K K' ν β₀ hν1 hν2.le ha₀ t) ∧
                  Canon.ell1dom K K' ν β₀ hν1 hν2.le ha₀ t (dom0Incl ha₀ (Canon.Phi1dom K K' ν β₀ hν1 hν2.le ha₀ t)) = 1 ∧
                  Canon.movingNormSq K K' ν β₀ ha₀ t (Canon.Phi1dom K K' ν β₀ hν1 hν2.le ha₀ t) =
                    outerScale1 (Canon.a K K' ν t) (Canon.Pb K K' ν t) ^ 2 ∧
                  0 < (inner ℂ (Canon.phi1 K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)).1
                        (dom0Incl ha₀ (Canon.phi1dom K K' ν β₀ hν1 hν2.le ha₀ t)).1 +
                      inner ℂ (Canon.phi1 K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)).2
                        (dom0Incl ha₀ (Canon.phi1dom K K' ν β₀ hν1 hν2.le ha₀ t)).2).re ∧
                  (∀ x ≥ 0, ‖ouRep ha₀ (dom0Incl ha₀ (Canon.phi1dom K K' ν β₀ hν1 hν2.le ha₀ t)).1 x‖ ≤ C_env1 ∧
                    ‖ouRep ha₀ (dom0Incl ha₀ (Canon.phi1dom K K' ν β₀ hν1 hν2.le ha₀ t)).2 x‖ ≤ C_env1) ∧
                  (∀ ha_t : 0 < Canon.a K K' ν t,
                    ((∀ x ≥ 0, ouRep ha₀ (dom0Incl ha₀ (Canon.phi1dom K K' ν β₀ hν1 hν2.le ha₀ t)).1 x =
                        ouRep ha_t (Canon.phi1 K K' ν t hν1 hν2.le ha_t : H2 (Canon.a K K' ν t)).1 x ∧
                      ouRep ha₀ (dom0Incl ha₀ (Canon.phi1dom K K' ν β₀ hν1 hν2.le ha₀ t)).2 x =
                        ouRep ha_t (Canon.phi1 K K' ν t hν1 hν2.le ha_t : H2 (Canon.a K K' ν t)).2 x) ∨
                     (∀ x ≥ 0, ouRep ha₀ (dom0Incl ha₀ (Canon.phi1dom K K' ν β₀ hν1 hν2.le ha₀ t)).1 x =
                        -ouRep ha_t (Canon.phi1 K K' ν t hν1 hν2.le ha_t : H2 (Canon.a K K' ν t)).1 x ∧
                      ouRep ha₀ (dom0Incl ha₀ (Canon.phi1dom K K' ν β₀ hν1 hν2.le ha₀ t)).2 x =
                        -ouRep ha_t (Canon.phi1 K K' ν t hν1 hν2.le ha_t : H2 (Canon.a K K' ν t)).2 x))) ∧
                  -- Mode 2
                  dom0StarL ha₀ (Canon.Phi2dom K K' ν β₀ hν1 hν2.le ha₀ t) = Canon.Phi2dom K K' ν β₀ hν1 hν2.le ha₀ t ∧
                  (∀ g, Canon.ell2dom K K' ν β₀ hν1 hν2.le ha₀ t (star g) = conj (Canon.ell2dom K K' ν β₀ hν1 hν2.le ha₀ t g)) ∧
                  Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t (Canon.Phi2dom K K' ν β₀ hν1 hν2.le ha₀ t) =
                    (Canon.lam2 K K' ν t : ℂ) • dom0Incl ha₀ (Canon.Phi2dom K K' ν β₀ hν1 hν2.le ha₀ t) ∧
                  (∀ g, Canon.Pi2 K K' ν β₀ hν1 hν2.le ha₀ t g =
                    Canon.ell2dom K K' ν β₀ hν1 hν2.le ha₀ t g • Canon.Phi2dom K K' ν β₀ hν1 hν2.le ha₀ t) ∧
                  Canon.ell2dom K K' ν β₀ hν1 hν2.le ha₀ t (dom0Incl ha₀ (Canon.Phi2dom K K' ν β₀ hν1 hν2.le ha₀ t)) = 1 ∧
                  Canon.movingNormSq K K' ν β₀ ha₀ t (Canon.Phi2dom K K' ν β₀ hν1 hν2.le ha₀ t) =
                    outerScale2 (Canon.a K K' ν t) (Canon.Pb K K' ν t) ^ 2 ∧
                  0 < (inner ℂ (Canon.phi2 K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)).1
                        (dom0Incl ha₀ (Canon.phi2dom K K' ν β₀ hν1 hν2.le ha₀ t)).1 +
                      inner ℂ (Canon.phi2 K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)).2
                        (dom0Incl ha₀ (Canon.phi2dom K K' ν β₀ hν1 hν2.le ha₀ t)).2).re ∧
                  (∀ x ≥ 0, ‖ouRep ha₀ (dom0Incl ha₀ (Canon.phi2dom K K' ν β₀ hν1 hν2.le ha₀ t)).1 x‖ ≤ C_env2 ∧
                    ‖ouRep ha₀ (dom0Incl ha₀ (Canon.phi2dom K K' ν β₀ hν1 hν2.le ha₀ t)).2 x‖ ≤ C_env2) ∧
                  (∀ ha_t : 0 < Canon.a K K' ν t,
                    ((∀ x ≥ 0, ouRep ha₀ (dom0Incl ha₀ (Canon.phi2dom K K' ν β₀ hν1 hν2.le ha₀ t)).1 x =
                        ouRep ha_t (Canon.phi2 K K' ν t hν1 hν2.le ha_t : H2 (Canon.a K K' ν t)).1 x ∧
                      ouRep ha₀ (dom0Incl ha₀ (Canon.phi2dom K K' ν β₀ hν1 hν2.le ha₀ t)).2 x =
                        ouRep ha_t (Canon.phi2 K K' ν t hν1 hν2.le ha_t : H2 (Canon.a K K' ν t)).2 x) ∨
                     (∀ x ≥ 0, ouRep ha₀ (dom0Incl ha₀ (Canon.phi2dom K K' ν β₀ hν1 hν2.le ha₀ t)).1 x =
                        -ouRep ha_t (Canon.phi2 K K' ν t hν1 hν2.le ha_t : H2 (Canon.a K K' ν t)).1 x ∧
                      ouRep ha₀ (dom0Incl ha₀ (Canon.phi2dom K K' ν β₀ hν1 hν2.le ha₀ t)).2 x =
                        -ouRep ha_t (Canon.phi2 K K' ν t hν1 hν2.le ha_t : H2 (Canon.a K K' ν t)).2 x))) ∧
                  -- Fast mode
                  dom0StarL ha₀ (Canon.PhiFdom K K' ν β₀ hν1 hν2.le ha₀ ρ_f t) = Canon.PhiFdom K K' ν β₀ hν1 hν2.le ha₀ ρ_f t ∧
                  (∀ g, Canon.ellFdom K K' ν β₀ hν1 hν2.le ha₀ ρ_f t (star g) = conj (Canon.ellFdom K K' ν β₀ hν1 hν2.le ha₀ ρ_f t g)) ∧
                  Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t (Canon.PhiFdom K K' ν β₀ hν1 hν2.le ha₀ ρ_f t) =
                    (Canon.lamF K K' ν t : ℂ) • dom0Incl ha₀ (Canon.PhiFdom K K' ν β₀ hν1 hν2.le ha₀ ρ_f t) ∧
                  (∀ g, Canon.PiF K K' ν β₀ hν1 hν2.le ha₀ ρ_f t g =
                    Canon.ellFdom K K' ν β₀ hν1 hν2.le ha₀ ρ_f t g • Canon.PhiFdom K K' ν β₀ hν1 hν2.le ha₀ ρ_f t) ∧
                  Canon.ellFdom K K' ν β₀ hν1 hν2.le ha₀ ρ_f t (dom0Incl ha₀ (Canon.PhiFdom K K' ν β₀ hν1 hν2.le ha₀ ρ_f t)) = 1 ∧
                  Canon.movingNormSq K K' ν β₀ ha₀ t (Canon.PhiFdom K K' ν β₀ hν1 hν2.le ha₀ ρ_f t) =
                    outerScaleF (Canon.a K K' ν t) (Canon.Pb K K' ν t) ^ 2 ∧
                  0 < (inner ℂ (Canon.phiF K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)).1
                        (dom0Incl ha₀ (Canon.phiFdom K K' ν β₀ hν1 hν2.le ha₀ ρ_f t)).1 +
                      inner ℂ (Canon.phiF K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)).2
                        (dom0Incl ha₀ (Canon.phiFdom K K' ν β₀ hν1 hν2.le ha₀ ρ_f t)).2).re ∧
                  (∀ x ≥ 0, ‖ouRep ha₀ (dom0Incl ha₀ (Canon.phiFdom K K' ν β₀ hν1 hν2.le ha₀ ρ_f t)).1 x‖ ≤ C_envF ∧
                    ‖ouRep ha₀ (dom0Incl ha₀ (Canon.phiFdom K K' ν β₀ hν1 hν2.le ha₀ ρ_f t)).2 x‖ ≤ C_envF) ∧
                  (∀ ha_t : 0 < Canon.a K K' ν t,
                    ((∀ x ≥ 0, ouRep ha₀ (dom0Incl ha₀ (Canon.phiFdom K K' ν β₀ hν1 hν2.le ha₀ ρ_f t)).1 x =
                        ouRep ha_t (Canon.phiF K K' ν t hν1 hν2.le ha_t : H2 (Canon.a K K' ν t)).1 x ∧
                      ouRep ha₀ (dom0Incl ha₀ (Canon.phiFdom K K' ν β₀ hν1 hν2.le ha₀ ρ_f t)).2 x =
                        ouRep ha_t (Canon.phiF K K' ν t hν1 hν2.le ha_t : H2 (Canon.a K K' ν t)).2 x) ∨
                     (∀ x ≥ 0, ouRep ha₀ (dom0Incl ha₀ (Canon.phiFdom K K' ν β₀ hν1 hν2.le ha₀ ρ_f t)).1 x =
                        -ouRep ha_t (Canon.phiF K K' ν t hν1 hν2.le ha_t : H2 (Canon.a K K' ν t)).1 x ∧
                      ouRep ha₀ (dom0Incl ha₀ (Canon.phiFdom K K' ν β₀ hν1 hν2.le ha₀ ρ_f t)).2 x =
                        -ouRep ha_t (Canon.phiF K K' ν t hν1 hν2.le ha_t : H2 (Canon.a K K' ν t)).2 x))) := by
  obtain ⟨ε_star, hε, hbun⟩ := outer_C1_bundle hF
  refine ⟨ε_star, hε, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨hν1, hν2, ρ_f, β_min, hΩ₁, hρ_f, hρ_lt, hβ_all⟩ := hbun hL1 hL2
  refine ⟨hν1, hν2, ρ_f, β_min, hΩ₁, hρ_f, hρ_lt, fun β₀ hβ₀ => ?_⟩
  obtain ⟨ha₀_ex, hβ₀_at⟩ := hβ_all β₀ hβ₀
  refine ⟨ha₀_ex, fun ha₀ => ?_⟩
  obtain ⟨δ, H⟩ := hβ₀_at ha₀
  obtain ⟨C1, hC1_0, hC1⟩ := H.hm1.henv
  obtain ⟨C2, hC2_0, hC2⟩ := H.hm2.henv
  obtain ⟨CF, hCF_0, hCF⟩ := H.hmF.henv
  -- Explicit `rfl` rewrites so the kernel never unfolds `rankOneDual` / `rieszDom` / `movingUnitCol`
  have hPi1_eq : Canon.Pi1 K K' ν β₀ hν1 hν2.le ha₀ =
      Canon.rieszDom K K' ν β₀ hν1 hν2.le ha₀ (Canon.a K K' ν β₀ : ℂ) (Canon.a K K' ν β₀ / 8) := rfl
  have hPi2_eq : Canon.Pi2 K K' ν β₀ hν1 hν2.le ha₀ =
      Canon.rieszDom K K' ν β₀ hν1 hν2.le ha₀ (2 * (Canon.a K K' ν β₀ : ℂ)) (Canon.a K K' ν β₀ / 8) := rfl
  have hPiF_eq : Canon.PiF K K' ν β₀ hν1 hν2.le ha₀ ρ_f =
      Canon.rieszDom K K' ν β₀ hν1 hν2.le ha₀
        (((Canon.Ps K K' ν β₀ ^ 2 * innerOmega1 ν : ℝ) : ℂ)) (ρ_f * Canon.Ps K K' ν β₀ ^ 2) := rfl
  have hphi1_eq : Canon.phi1dom K K' ν β₀ hν1 hν2.le ha₀ =
      Canon.movingUnitCol K K' ν β₀ ha₀
        (Canon.rieszDom K K' ν β₀ hν1 hν2.le ha₀ (Canon.a K K' ν β₀ : ℂ) (Canon.a K K' ν β₀ / 8))
        (dom0OfDom ha₀ (Canon.phi1 K K' ν β₀ hν1 hν2.le ha₀)) := rfl
  have hphi2_eq : Canon.phi2dom K K' ν β₀ hν1 hν2.le ha₀ =
      Canon.movingUnitCol K K' ν β₀ ha₀
        (Canon.rieszDom K K' ν β₀ hν1 hν2.le ha₀ (2 * (Canon.a K K' ν β₀ : ℂ)) (Canon.a K K' ν β₀ / 8))
        (dom0OfDom ha₀ (Canon.phi2 K K' ν β₀ hν1 hν2.le ha₀)) := rfl
  have hphiF_eq : Canon.phiFdom K K' ν β₀ hν1 hν2.le ha₀ ρ_f =
      Canon.movingUnitCol K K' ν β₀ ha₀
        (Canon.rieszDom K K' ν β₀ hν1 hν2.le ha₀
          (((Canon.Ps K K' ν β₀ ^ 2 * innerOmega1 ν : ℝ) : ℂ)) (ρ_f * Canon.Ps K K' ν β₀ ^ 2))
        (dom0OfDom ha₀ (Canon.phiF K K' ν β₀ hν1 hν2.le ha₀)) := rfl
  have hPhi1_eq : Canon.Phi1dom K K' ν β₀ hν1 hν2.le ha₀ =
      fun t => ((outerScale1 (Canon.a K K' ν t) (Canon.Pb K K' ν t) : ℝ) : ℂ) •
        Canon.movingUnitCol K K' ν β₀ ha₀
          (Canon.rieszDom K K' ν β₀ hν1 hν2.le ha₀ (Canon.a K K' ν β₀ : ℂ) (Canon.a K K' ν β₀ / 8))
          (dom0OfDom ha₀ (Canon.phi1 K K' ν β₀ hν1 hν2.le ha₀)) t := rfl
  have hPhi2_eq : Canon.Phi2dom K K' ν β₀ hν1 hν2.le ha₀ =
      fun t => ((outerScale2 (Canon.a K K' ν t) (Canon.Pb K K' ν t) : ℝ) : ℂ) •
        Canon.movingUnitCol K K' ν β₀ ha₀
          (Canon.rieszDom K K' ν β₀ hν1 hν2.le ha₀ (2 * (Canon.a K K' ν β₀ : ℂ)) (Canon.a K K' ν β₀ / 8))
          (dom0OfDom ha₀ (Canon.phi2 K K' ν β₀ hν1 hν2.le ha₀)) t := rfl
  have hPhiF_eq : Canon.PhiFdom K K' ν β₀ hν1 hν2.le ha₀ ρ_f =
      fun t => ((outerScaleF (Canon.a K K' ν t) (Canon.Pb K K' ν t) : ℝ) : ℂ) •
        Canon.movingUnitCol K K' ν β₀ ha₀
          (Canon.rieszDom K K' ν β₀ hν1 hν2.le ha₀
            (((Canon.Ps K K' ν β₀ ^ 2 * innerOmega1 ν : ℝ) : ℂ)) (ρ_f * Canon.Ps K K' ν β₀ ^ 2))
          (dom0OfDom ha₀ (Canon.phiF K K' ν β₀ hν1 hν2.le ha₀)) t := rfl
  have hell1_eq : Canon.ell1dom K K' ν β₀ hν1 hν2.le ha₀ =
      fun t => rankOneDual ((dom0Incl ha₀).comp (Canon.rieszDom K K' ν β₀ hν1 hν2.le ha₀
          (Canon.a K K' ν β₀ : ℂ) (Canon.a K K' ν β₀ / 8) t))
        (dom0Incl ha₀ (((outerScale1 (Canon.a K K' ν t) (Canon.Pb K K' ν t) : ℝ) : ℂ) •
          Canon.movingUnitCol K K' ν β₀ ha₀
            (Canon.rieszDom K K' ν β₀ hν1 hν2.le ha₀ (Canon.a K K' ν β₀ : ℂ) (Canon.a K K' ν β₀ / 8))
            (dom0OfDom ha₀ (Canon.phi1 K K' ν β₀ hν1 hν2.le ha₀)) t)) := rfl
  have hell2_eq : Canon.ell2dom K K' ν β₀ hν1 hν2.le ha₀ =
      fun t => rankOneDual ((dom0Incl ha₀).comp (Canon.rieszDom K K' ν β₀ hν1 hν2.le ha₀
          (2 * (Canon.a K K' ν β₀ : ℂ)) (Canon.a K K' ν β₀ / 8) t))
        (dom0Incl ha₀ (((outerScale2 (Canon.a K K' ν t) (Canon.Pb K K' ν t) : ℝ) : ℂ) •
          Canon.movingUnitCol K K' ν β₀ ha₀
            (Canon.rieszDom K K' ν β₀ hν1 hν2.le ha₀ (2 * (Canon.a K K' ν β₀ : ℂ)) (Canon.a K K' ν β₀ / 8))
            (dom0OfDom ha₀ (Canon.phi2 K K' ν β₀ hν1 hν2.le ha₀)) t)) := rfl
  have hellF_eq : Canon.ellFdom K K' ν β₀ hν1 hν2.le ha₀ ρ_f =
      fun t => rankOneDual ((dom0Incl ha₀).comp (Canon.rieszDom K K' ν β₀ hν1 hν2.le ha₀
          (((Canon.Ps K K' ν β₀ ^ 2 * innerOmega1 ν : ℝ) : ℂ)) (ρ_f * Canon.Ps K K' ν β₀ ^ 2) t))
        (dom0Incl ha₀ (((outerScaleF (Canon.a K K' ν t) (Canon.Pb K K' ν t) : ℝ) : ℂ) •
          Canon.movingUnitCol K K' ν β₀ ha₀
            (Canon.rieszDom K K' ν β₀ hν1 hν2.le ha₀
              (((Canon.Ps K K' ν β₀ ^ 2 * innerOmega1 ν : ℝ) : ℂ)) (ρ_f * Canon.Ps K K' ν β₀ ^ 2))
            (dom0OfDom ha₀ (Canon.phiF K K' ν β₀ hν1 hν2.le ha₀)) t)) := rfl
  have hr1_eq : Canon.riesz1 K K' ν β₀ hν1 hν2.le ha₀ =
      rieszP (Canon.res K K' ν β₀ hν1 hν2.le ha₀) (Canon.a K K' ν β₀ : ℂ) (Canon.a K K' ν β₀ / 8) := rfl
  have hr2_eq : Canon.riesz2 K K' ν β₀ hν1 hν2.le ha₀ =
      rieszP (Canon.res K K' ν β₀ hν1 hν2.le ha₀) (2 * (Canon.a K K' ν β₀ : ℂ)) (Canon.a K K' ν β₀ / 8) := rfl
  have hrF_eq : Canon.rieszF K K' ν β₀ hν1 hν2.le ha₀ ρ_f =
      rieszP (Canon.res K K' ν β₀ hν1 hν2.le ha₀)
        (((Canon.Ps K K' ν β₀ ^ 2 * innerOmega1 ν : ℝ) : ℂ)) (ρ_f * Canon.Ps K K' ν β₀ ^ 2) := rfl
  have hP1_eq : Canon.Phi1 K K' ν β₀ hν1 hν2.le ha₀ =
      ((outerScale1 (Canon.a K K' ν β₀) (Canon.Pb K K' ν β₀) : ℝ) : ℂ) •
        Canon.phi1 K K' ν β₀ hν1 hν2.le ha₀ := rfl
  have hP2_eq : Canon.Phi2 K K' ν β₀ hν1 hν2.le ha₀ =
      ((outerScale2 (Canon.a K K' ν β₀) (Canon.Pb K K' ν β₀) : ℝ) : ℂ) •
        Canon.phi2 K K' ν β₀ hν1 hν2.le ha₀ := rfl
  have hPF_eq : Canon.PhiF K K' ν β₀ hν1 hν2.le ha₀ =
      ((outerScaleF (Canon.a K K' ν β₀) (Canon.Pb K K' ν β₀) : ℝ) : ℂ) •
        Canon.phiF K K' ν β₀ hν1 hν2.le ha₀ := rfl
  have he1_eq : Canon.ell1 K K' ν β₀ hν1 hν2.le ha₀ =
      rankOneDual (rieszP (Canon.res K K' ν β₀ hν1 hν2.le ha₀) (Canon.a K K' ν β₀ : ℂ) (Canon.a K K' ν β₀ / 8))
        (((outerScale1 (Canon.a K K' ν β₀) (Canon.Pb K K' ν β₀) : ℝ) : ℂ) •
          (Canon.phi1 K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀))) := rfl
  have he2_eq : Canon.ell2 K K' ν β₀ hν1 hν2.le ha₀ =
      rankOneDual (rieszP (Canon.res K K' ν β₀ hν1 hν2.le ha₀) (2 * (Canon.a K K' ν β₀ : ℂ)) (Canon.a K K' ν β₀ / 8))
        (((outerScale2 (Canon.a K K' ν β₀) (Canon.Pb K K' ν β₀) : ℝ) : ℂ) •
          (Canon.phi2 K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀))) := rfl
  have heF_eq : Canon.ellF K K' ν β₀ hν1 hν2.le ha₀ ρ_f =
      rankOneDual (rieszP (Canon.res K K' ν β₀ hν1 hν2.le ha₀)
          (((Canon.Ps K K' ν β₀ ^ 2 * innerOmega1 ν : ℝ) : ℂ)) (ρ_f * Canon.Ps K K' ν β₀ ^ 2))
        (((outerScaleF (Canon.a K K' ν β₀) (Canon.Pb K K' ν β₀) : ℝ) : ℂ) •
          (Canon.phiF K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀))) := rfl
  refine ⟨δ, C1, C2, CF, H.hδ, hC1_0, hC2_0, hCF_0,
    H.hm1.hlam_cd, H.hm2.hlam_cd, H.hmF.hlam_cd,
    hPi1_eq.symm ▸ H.hm1.hPi_cd, hPi2_eq.symm ▸ H.hm2.hPi_cd, hPiF_eq.symm ▸ H.hmF.hPi_cd,
    hPhi1_eq.symm ▸ H.hm1.hPhi_cd, hPhi2_eq.symm ▸ H.hm2.hPhi_cd, hPhiF_eq.symm ▸ H.hmF.hPhi_cd,
    hell1_eq.symm ▸ H.hm1.hell_cd, hell2_eq.symm ▸ H.hm2.hell_cd, hellF_eq.symm ▸ H.hmF.hell_cd,
    by rw [hPi1_eq, hr1_eq]; exact H.hm1.hPi_0,
    by rw [hPi2_eq, hr2_eq]; exact H.hm2.hPi_0,
    by rw [hPiF_eq, hrF_eq]; exact H.hmF.hPi_0,
    by rw [hPhi1_eq, hP1_eq]; exact H.hm1.hPhi_0,
    by rw [hPhi2_eq, hP2_eq]; exact H.hm2.hPhi_0,
    by rw [hPhiF_eq, hPF_eq]; exact H.hmF.hPhi_0,
    by rw [hell1_eq, he1_eq]; exact H.hm1.hell_0,
    by rw [hell2_eq, he2_eq]; exact H.hm2.hell_0,
    by rw [hellF_eq, heF_eq]; exact H.hmF.hell_0,
    fun t ht => ?_⟩
  rw [hPi1_eq, hPi2_eq, hPiF_eq, hphi1_eq, hphi2_eq, hphiF_eq,
    hPhi1_eq, hPhi2_eq, hPhiF_eq, hell1_eq, hell2_eq, hellF_eq]
  obtain ⟨_, h1_st, h1_est, _, h1_eig, h1_fac, h1_bi, _, _, h1_nm, h1_sg, h1_cr⟩ := H.hm1.hball t ht
  obtain ⟨_, h2_st, h2_est, _, h2_eig, h2_fac, h2_bi, _, _, h2_nm, h2_sg, h2_cr⟩ := H.hm2.hball t ht
  obtain ⟨_, hF_st, hF_est, _, hF_eig, hF_fac, hF_bi, _, _, hF_nm, hF_sg, hF_cr⟩ := H.hmF.hball t ht
  exact ⟨h1_st, h1_est, h1_eig, h1_fac, h1_bi, h1_nm, h1_sg, hC1 t ht, h1_cr,
    h2_st, h2_est, h2_eig, h2_fac, h2_bi, h2_nm, h2_sg, hC2 t ht, h2_cr,
    hF_st, hF_est, hF_eig, hF_fac, hF_bi, hF_nm, hF_sg, hCF t ht, hF_cr⟩

end OuterC1Bundle

end ThermoBlowup.Actual
