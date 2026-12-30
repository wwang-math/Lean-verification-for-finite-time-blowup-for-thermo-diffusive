/-
Copyright (c) 2026. All rights reserved.

Left eigenrows of Riesz projections: the dual row of a rank-one Riesz projection is a left
eigenrow, every left eigenrow with eigenvalue inside the circle is fixed by the projection, the
normalized left eigenrow is unique, and for the realized coupled operator (which commutes with
conjugation) the dual row of a real eigencolumn with real eigenvalue is real:
`ψ(ḡ) = conj ψ(g)`, and its Riesz densities are real. This supplies the "real row" part of
Hypotheses `directv4:hyp:E` for the amplitude row.
-/
import ThermoBlowup.RieszProj
import ThermoBlowup.LpStar

open MeasureTheory Set Filter Topology Metric ComplexConjugate Complex Real

namespace ThermoBlowup

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}

/-- **The dual row of a rank-one Riesz projection is a left eigenrow**: if `Π = φ ⊗ ψ` commutes
with `T` on `D` and `Tφ = λφ`, `φ ≠ 0`, then `ψ(Tu) = λψ(u)`. -/
theorem row_eigen_of_rank_one (H : IsResolventOn T U R) {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hS : sphere c r ⊆ U) (hRc : ContinuousOn R (sphere c r)) (φ : D) (ψ : E →L[ℂ] ℂ) {lam : ℂ}
    (hφ : T φ = lam • (φ : E)) (hφ0 : (φ : E) ≠ 0) (hPi : ∀ g, rieszP R c r g = ψ g • (φ : E))
    (u : D) : ψ (T u) = lam * ψ (u : E) := by
  obtain ⟨hmem, hT⟩ := rieszP_T_comm H hr hS hRc u
  have e : (⟨rieszP R c r u, hmem⟩ : D) = ψ (u : E) • φ := Subtype.ext (by
    show rieszP R c r u = ψ (u : E) • (φ : E)
    exact hPi _)
  rw [e, map_smul, hφ, smul_smul, hPi] at hT
  have := smul_left_injective ℂ hφ0 hT
  exact this.symm.trans (by ring)

/-- `ψ(R(z)g) = ψ(g)/(z - λ)` for a left eigenrow. -/
lemma row_resolvent (H : IsResolventOn T U R) (ψ : E →L[ℂ] ℂ) {lam : ℂ}
    (hψ : ∀ u : D, ψ (T u) = lam * ψ (u : E)) {z : ℂ} (hz : z ∈ U) (hzl : z ≠ lam) (g : E) :
    ψ (R z g) = (z - lam)⁻¹ * ψ g := by
  have h := congrArg ψ (H.right z hz g)
  rw [map_sub, map_smul, hψ, smul_eq_mul] at h
  have hne : z - lam ≠ 0 := sub_ne_zero.mpr hzl
  field_simp
  linear_combination h

/-- **Left eigenrows with eigenvalue inside the circle are fixed by the Riesz projection.** -/
theorem row_rieszP_of_eigen (H : IsResolventOn T U R) {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hS : sphere c r ⊆ U) (hRc : ContinuousOn R (sphere c r)) (ψ : E →L[ℂ] ℂ) {lam : ℂ}
    (hψ : ∀ u : D, ψ (T u) = lam * ψ (u : E)) (hlam : dist lam c < r) (g : E) :
    ψ (rieszP R c r g) = ψ g := by
  have hi := cInt_integrable hr hRc (φ := fun _ => (1 : ℂ)) continuousOn_const
  have hgi : CircleIntegrable (fun z => (fun _ => (1 : ℂ)) z • R z g) c r :=
    (continuousOn_const.smul (hRc.clm_apply continuousOn_const)).circleIntegrable hr
  unfold rieszP
  rw [ContinuousLinearMap.smul_apply, map_smul, cInt_apply hi,
    ← clm_circleIntegral ψ hgi]
  have hpt : EqOn (fun z => ψ ((fun _ => (1 : ℂ)) z • R z g)) (fun z => (z - lam)⁻¹ * ψ g)
      (sphere c r) := by
    intro z hz
    have hzl : z ≠ lam := by
      rintro rfl; rw [mem_sphere] at hz; linarith
    simp only [one_smul]
    exact row_resolvent H ψ hψ (hS hz) hzl g
  rw [circleIntegral.integral_congr hr hpt]
  have e : (fun z => (z - lam)⁻¹ * ψ g) = fun z => ψ g • (z - lam)⁻¹ := by
    funext z; rw [smul_eq_mul, mul_comm]
  rw [e, circleIntegral.integral_smul, circleIntegral_sub_inv_in hlam, smul_eq_mul, smul_eq_mul]
  field_simp [two_pi_I_ne]

/-- **Uniqueness of the normalized left eigenrow**: a left eigenrow `ψ'` with eigenvalue inside
the circle and `ψ'(φ) = 1` is the dual row of `Π = φ ⊗ ψ`. -/
theorem row_unique (H : IsResolventOn T U R) {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hS : sphere c r ⊆ U) (hRc : ContinuousOn R (sphere c r)) (φ : E) (ψ ψ' : E →L[ℂ] ℂ)
    {lam : ℂ} (hψ' : ∀ u : D, ψ' (T u) = lam * ψ' (u : E)) (hlam : dist lam c < r)
    (hPi : ∀ g, rieszP R c r g = ψ g • φ) (h1 : ψ' φ = 1) : ψ' = ψ := by
  ext g
  rw [← row_rieszP_of_eigen H hr hS hRc ψ' hψ' hlam g, hPi, map_smul, h1, smul_eq_mul, mul_one]

end Abstract

section Coupled

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- The conjugate row `g ↦ conj ψ(ḡ)`. -/
noncomputable def conjRow (ψ : (𝓗 × 𝓗) →L[ℂ] ℂ) : (𝓗 × 𝓗) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun g => conj (ψ (star g))
      map_add' := fun g h => by rw [Prod_Lp_star_add, map_add, map_add]
      map_smul' := fun c g => by
        rw [Prod_Lp_star_smul, map_smul, smul_eq_mul, map_mul, Complex.conj_conj]; rfl }
    ‖ψ‖ fun g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Complex.norm_conj]
      refine (ψ.le_opNorm _).trans (le_of_eq ?_)
      congr 1
      rw [Prod.norm_def, Prod.norm_def, Prod.fst_star, Prod.snd_star, Lp_norm_star, Lp_norm_star]

lemma conjRow_apply (ψ : (𝓗 × 𝓗) →L[ℂ] ℂ) (g : 𝓗 × 𝓗) : conjRow ψ g = conj (ψ (star g)) := rfl

/-- **The amplitude-type dual row is real**: for the realized coupled operator, if
`Π = φ ⊗ ψ` is a rank-one Riesz projection about a circle, with a real
column `φ̄ = φ`, `ψ(φ) = 1` and real eigenvalue `λ` inside the circle, then `ψ(ḡ) = conj ψ(g)`. -/
theorem coupled_row_real (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm β γ ρ : Mult)
    {R : ℂ → ((𝓗 × 𝓗) →L[ℂ] (𝓗 × 𝓗))}
    (H : IsResolventOn (coupledLin ha hν1 hν2 Vm β γ ρ) (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)) R)
    {c : ℂ} {r : ℝ} (hr : 0 ≤ r) (hS : sphere c r ⊆ nonEig (coupledLin ha hν1 hν2 Vm β γ ρ))
    (hRc : ContinuousOn R (sphere c r)) (φ : (ouDomain ha).prod (ouDomain ha))
    (ψ : (𝓗 × 𝓗) →L[ℂ] ℂ) {lam : ℝ}
    (hφ : coupledOp ha hν1 hν2 Vm β γ ρ φ = (lam : ℂ) • (φ : 𝓗 × 𝓗))
    (hφ0 : (φ : 𝓗 × 𝓗) ≠ 0) (hφr : star (φ : 𝓗 × 𝓗) = φ)
    (hlam : dist (lam : ℂ) c < r)
    (hPi : ∀ g, rieszP R c r g = ψ g • (φ : 𝓗 × 𝓗)) (h1 : ψ (φ : 𝓗 × 𝓗) = 1) (g : 𝓗 × 𝓗) :
    ψ (star g) = conj (ψ g) := by
  have hψ : ∀ u : (ouDomain ha).prod (ouDomain ha),
      ψ (coupledOp ha hν1 hν2 Vm β γ ρ u) = (lam : ℂ) * ψ (u : 𝓗 × 𝓗) :=
    row_eigen_of_rank_one (T := coupledLin ha hν1 hν2 Vm β γ ρ) H hr hS hRc φ ψ hφ hφ0 hPi
  have hψ' : ∀ u : (ouDomain ha).prod (ouDomain ha),
      conjRow ψ (coupledOp ha hν1 hν2 Vm β γ ρ u) = (lam : ℂ) * conjRow ψ (u : 𝓗 × 𝓗) := by
    intro u
    rw [conjRow_apply, conjRow_apply, ← coupledOp_star, hψ, coe_starProdDom, map_mul,
      Complex.conj_ofReal]
  have h1' : conjRow ψ (φ : 𝓗 × 𝓗) = 1 := by rw [conjRow_apply, hφr, h1, map_one]
  have hu := row_unique (T := coupledLin ha hν1 hν2 Vm β γ ρ) H hr hS hRc _ ψ (conjRow ψ) hψ'
    hlam hPi h1'
  have := congrArg (fun L : (𝓗 × 𝓗) →L[ℂ] ℂ => L g) hu
  simp only [conjRow_apply] at this
  rw [← this, Complex.conj_conj]

/-- **Real rows have real Riesz densities**: if `ψ(g) = ⟨w_u, g_u⟩ + ⟨w_v, g_v⟩` and
`ψ(ḡ) = conj ψ(g)`, then `w̄_u = w_u` and `w̄_v = w_v`. -/
theorem row_density_real (ψ : (𝓗 × 𝓗) →L[ℂ] ℂ) {wu wv : 𝓗}
    (hrep : ∀ g : 𝓗 × 𝓗, ψ g = inner ℂ wu g.1 + inner ℂ wv g.2)
    (hreal : ∀ g, ψ (star g) = conj (ψ g)) : star wu = wu ∧ star wv = wv := by
  -- `⟨x, ȳ⟩ = conj ⟨x̄, y⟩`
  have hstar : ∀ x y : 𝓗, inner ℂ x (star y) = conj (inner ℂ (star x) y) := by
    intro x y
    rw [L2.inner_def, L2.inner_def, ← integral_conj]
    refine integral_congr_ae ?_
    filter_upwards [Lp_star_ae y, Lp_star_ae x] with t h1 h2
    rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_conj]
  have key : ∀ g : 𝓗 × 𝓗, inner ℂ (star wu - wu) g.1 + inner ℂ (star wv - wv) g.2 = 0 := by
    intro g
    have h := hreal g
    rw [hrep, hrep, Prod.fst_star, Prod.snd_star, hstar, hstar, map_add] at h
    have h' := congrArg conj h
    simp only [map_add, Complex.conj_conj] at h'
    rw [inner_sub_left, inner_sub_left]
    linear_combination h'
  constructor
  · have := key (star wu - wu, 0)
    simp only [inner_zero_right, add_zero, inner_self_eq_zero, sub_eq_zero] at this
    exact this
  · have := key (0, star wv - wv)
    simp only [inner_zero_right, zero_add, inner_self_eq_zero, sub_eq_zero] at this
    exact this

end Coupled

end ThermoBlowup
