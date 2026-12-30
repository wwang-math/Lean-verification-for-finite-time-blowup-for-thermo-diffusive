/-
# First-order perturbation of a simple Riesz projection (`uc8:exactODE`, `ampparamv4:domain`)

* `contour_laurent_mul`: if `F₁ = (· - λ)⁻¹P₁ + H₁` and `F₂ = (· - λ)⁻¹P₂ + H₂` on the circle
  with `H₁, H₂` holomorphic in the disc, then `(2πi)⁻¹∮F₁F₂ = P₁H₂(λ) + H₁(λ)P₂`.
* `contour_RBR`: for bounded `B`, `(2πi)⁻¹∮RBR = ΠBS + SBΠ` at a simple pole, where
  `S = (λ - T)⁻¹(1 - Π)` is the reduced resolvent.
* `contour_RLdR`: the same for a `T`-bounded perturbation `𝓛̇ : D → E` (given through the bounded
  operator `A₀ = 𝓛̇R(z₀)`): `(2πi)⁻¹∮R𝓛̇R = Π𝓛̇S + S𝓛̇Π`.
* `pert_isResolventOn`: if `(T' - T)R(z₀) = K` is bounded, then
  `R'(z) = R(z)(1 - K(1 + (z₀ - z)R(z)))⁻¹` is the resolvent of `T'` wherever the factor is
  invertible (the Neumann factorization of Lemma `ampparamv4:domain`).
* `rieszP_pert_hasDerivAt`: if `β ↦ K_β = (T_β - T)R(z₀)` is differentiable at `β₀` with
  `K_{β₀} = 0` and derivative `A₀ = 𝓛̇R(z₀)`, the Riesz projections `Π_β = (2πi)⁻¹∮R_β` are
  differentiable at `β₀` with derivative `(2πi)⁻¹∮R𝓛̇R`; at a simple pole this is
  `Π̇ = Π𝓛̇S + S𝓛̇Π`, the identity used in Lemma `uc8:exactODE`.
-/
import ThermoBlowup.RieszLaurent

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real

namespace ThermoBlowup

section Residue

/-- **The residue of a product of two simple-pole Laurent families.** -/
theorem contour_laurent_mul {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {lam : ℂ} {r : ℝ} (hr : 0 < r) {P₁ P₂ : A} {H₁ H₂ F₁ F₂ : ℂ → A}
    (h₁ : DiffContOnCl ℂ H₁ (ball lam r)) (h₂ : DiffContOnCl ℂ H₂ (ball lam r))
    (hF₁ : ∀ z ∈ sphere lam r, F₁ z = (z - lam)⁻¹ • P₁ + H₁ z)
    (hF₂ : ∀ z ∈ sphere lam r, F₂ z = (z - lam)⁻¹ • P₂ + H₂ z) :
    (2 * π * I : ℂ)⁻¹ • (∮ z in C(lam, r), F₁ z * F₂ z) = P₁ * H₂ lam + H₁ lam * P₂ := by
  have hne : ∀ z ∈ sphere lam r, z - lam ≠ 0 := by
    intro z hz h; rw [sub_eq_zero] at h; subst h; rw [mem_sphere, dist_self] at hz; linarith
  have hpt : ∀ z ∈ sphere lam r, F₁ z * F₂ z =
      ((z - lam)⁻¹ * (z - lam)⁻¹) • (P₁ * P₂) +
        (z - lam)⁻¹ • (P₁ * H₂ z) + (z - lam)⁻¹ • (H₁ z * P₂) + H₁ z * H₂ z := by
    intro z hz
    rw [hF₁ z hz, hF₂ z hz]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    module
  have hcl : closure (ball lam r) = closedBall lam r := closure_ball lam hr.ne'
  have hc₁ : ContinuousOn H₁ (sphere lam r) :=
    h₁.continuousOn.mono (by rw [hcl]; exact sphere_subset_closedBall)
  have hc₂ : ContinuousOn H₂ (sphere lam r) :=
    h₂.continuousOn.mono (by rw [hcl]; exact sphere_subset_closedBall)
  have hinv : ContinuousOn (fun z => (z - lam)⁻¹) (sphere lam r) :=
    (continuousOn_id.sub continuousOn_const).inv₀ hne
  have i1 : CircleIntegrable (fun z => ((z - lam)⁻¹ * (z - lam)⁻¹) • (P₁ * P₂)) lam r :=
    ((hinv.mul hinv).smul continuousOn_const).circleIntegrable hr.le
  have i2 : CircleIntegrable (fun z => (z - lam)⁻¹ • (P₁ * H₂ z)) lam r :=
    (hinv.smul (continuousOn_const.mul hc₂)).circleIntegrable hr.le
  have i3 : CircleIntegrable (fun z => (z - lam)⁻¹ • (H₁ z * P₂)) lam r :=
    (hinv.smul (hc₁.mul continuousOn_const)).circleIntegrable hr.le
  have i4 : CircleIntegrable (fun z => H₁ z * H₂ z) lam r :=
    (hc₁.mul hc₂).circleIntegrable hr.le
  have i12 : CircleIntegrable (fun z => ((z - lam)⁻¹ * (z - lam)⁻¹) • (P₁ * P₂) +
      (z - lam)⁻¹ • (P₁ * H₂ z)) lam r := i1.add i2
  have i123 : CircleIntegrable (fun z => ((z - lam)⁻¹ * (z - lam)⁻¹) • (P₁ * P₂) +
      (z - lam)⁻¹ • (P₁ * H₂ z) + (z - lam)⁻¹ • (H₁ z * P₂)) lam r := i12.add i3
  rw [circleIntegral.integral_congr hr.le hpt, circleIntegral.integral_add i123 i4,
    circleIntegral.integral_add i12 i3, circleIntegral.integral_add i1 i2]
  have e1 : (∮ z in C(lam, r), ((z - lam)⁻¹ * (z - lam)⁻¹) • (P₁ * P₂)) = 0 := by
    rw [circleIntegral.integral_smul_const]
    have : (∮ z in C(lam, r), (z - lam)⁻¹ * (z - lam)⁻¹) = 0 := by
      have h := circleIntegral.integral_sub_zpow_of_ne (by norm_num : (-2 : ℤ) ≠ -1) lam lam r
      rw [← h]
      refine circleIntegral.integral_congr hr.le fun z _ => ?_
      simp only [zpow_neg, zpow_two, mul_inv]
    rw [this, zero_smul]
  have d2 : DiffContOnCl ℂ (fun z => P₁ * H₂ z) (ball lam r) :=
    ⟨h₂.differentiableOn.const_mul P₁, continuousOn_const.mul h₂.continuousOn⟩
  have d3 : DiffContOnCl ℂ (fun z => H₁ z * P₂) (ball lam r) :=
    ⟨h₁.differentiableOn.mul_const P₂, h₁.continuousOn.mul continuousOn_const⟩
  have d4 : DiffContOnCl ℂ (fun z => H₁ z * H₂ z) (ball lam r) :=
    ⟨h₁.differentiableOn.fun_mul h₂.differentiableOn, h₁.continuousOn.mul h₂.continuousOn⟩
  rw [e1, d2.circleIntegral_sub_inv_smul (mem_ball_self hr),
    d3.circleIntegral_sub_inv_smul (mem_ball_self hr), d4.circleIntegral_eq_zero hr.le,
    zero_add, add_zero, ← smul_add, smul_smul, inv_mul_cancel₀ two_pi_I_ne, one_smul]

end Residue

section Perturb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}

/-- On the closed disc only `λ` can be an eigenvalue when the punctured disc is resolvent. -/
lemma only_eigen_of_disc (H : IsResolventOn T U R) {lam : ℂ} {r : ℝ}
    (hdisc : ∀ z, dist z lam ≤ r → z ≠ lam → z ∈ U) :
    ∀ (u : D) (μ : ℂ), (u : E) ≠ 0 → T u = μ • (u : E) → dist μ lam < r → μ = lam := by
  intro u μ hu0 hu hμ
  by_contra hne
  have hμU := hdisc μ hμ.le hne
  have := H.apply_eigen hμU u hu
  rw [sub_self, zero_smul] at this
  exact hu0 this.symm

/-- The Laurent decomposition on the circle, in the form used by `contour_laurent_mul`. -/
lemma resolvent_eq_on_sphere (H : IsResolventOn T U R) (hU : IsOpen U)
    (hRd : DifferentiableOn ℂ R U) (hcpt : ∀ z, IsCompactOperator (R z)) {lam : ℂ} {r : ℝ}
    (hr : 0 < r) (hS : sphere lam r ⊆ U)
    (hrank : Module.finrank ℂ (LinearMap.range (rieszP R lam r : E →ₗ[ℂ] E)) = 1)
    (hdisc : ∀ z, dist z lam ≤ r → z ≠ lam → z ∈ U) :
    ∀ z ∈ sphere lam r, R z = (z - lam)⁻¹ • rieszP R lam r + regPart R lam r z := by
  obtain ⟨-, hsplit, -⟩ := regPart_spec H hU hRd hcpt hr hS hrank hdisc
  intro z hz
  have hzr : dist z lam = r := mem_sphere.mp hz
  have hzl : z ≠ lam := by rintro rfl; rw [dist_self] at hzr; linarith
  rw [hsplit z hzr.le hzl]; abel

/-- **The residue formula at a simple pole**: `(2πi)⁻¹∮ RBR = ΠBS + SBΠ`. -/
theorem contour_RBR (H : IsResolventOn T U R) (hU : IsOpen U) (hRd : DifferentiableOn ℂ R U)
    (hcpt : ∀ z, IsCompactOperator (R z)) {lam : ℂ} {r : ℝ} (hr : 0 < r) (hS : sphere lam r ⊆ U)
    (hrank : Module.finrank ℂ (LinearMap.range (rieszP R lam r : E →ₗ[ℂ] E)) = 1)
    (hdisc : ∀ z, dist z lam ≤ r → z ≠ lam → z ∈ U) (B : E →L[ℂ] E) :
    (2 * π * I : ℂ)⁻¹ • (∮ z in C(lam, r), R z * B * R z) =
      rieszP R lam r * B * cauchyRes R lam r lam + cauchyRes R lam r lam * B * rieszP R lam r := by
  obtain ⟨hDC, -, hS0⟩ := regPart_spec H hU hRd hcpt hr hS hrank hdisc
  have hdec := resolvent_eq_on_sphere H hU hRd hcpt hr hS hrank hdisc
  have h2 : DiffContOnCl ℂ (fun z => B * regPart R lam r z) (ball lam r) :=
    ⟨hDC.differentiableOn.const_mul B, continuousOn_const.mul hDC.continuousOn⟩
  have key := contour_laurent_mul (F₁ := R) (F₂ := fun z => B * R z) (P₁ := rieszP R lam r)
    (P₂ := B * rieszP R lam r) (H₁ := regPart R lam r) (H₂ := fun z => B * regPart R lam r z)
    hr hDC h2 hdec (fun z hz => by rw [hdec z hz, mul_add, mul_smul_comm])
  have e : (∮ z in C(lam, r), R z * B * R z) = ∮ z in C(lam, r), R z * (B * R z) :=
    circleIntegral.integral_congr hr.le fun z _ => mul_assoc _ _ _
  rw [e, key, hS0]
  simp only [mul_assoc]

/-- `𝓛̇R(z)` for a `T`-bounded `𝓛̇`, written through `A₀ = 𝓛̇R(z₀)`:
`relComp R A₀ z₀ z = A₀(1 + (z₀ - z)R(z))`. The same expression with `K = (T' - T)R(z₀)` is the
perturbation factor `(T' - T)R(z)`. -/
noncomputable def relComp (R : ℂ → E →L[ℂ] E) (K : E →L[ℂ] E) (z₀ z : ℂ) : E →L[ℂ] E :=
  K * (1 + (z₀ - z) • R z)

omit [CompleteSpace E] in
/-- Rebasing the resolvent at `z₀`: `R(z) = R(z₀)(1 + (z₀ - z)R(z))`. -/
lemma resolvent_rebase (H : IsResolventOn T U R) {z₀ z : ℂ} (hz₀ : z₀ ∈ U) (hz : z ∈ U)
    (g : E) : R z g = R z₀ ((1 + (z₀ - z) • R z) g) := by
  have h1 := H.left z₀ hz₀ ⟨R z g, H.mem z hz g⟩
  have h2 := H.right z hz g
  have e : z₀ • R z g - T ⟨R z g, H.mem z hz g⟩ = (1 + (z₀ - z) • R z) g := by
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply,
      ContinuousLinearMap.smul_apply]
    linear_combination (norm := module) h2
  rw [← e]; exact h1.symm

omit [CompleteSpace E] in
/-- A `T`-bounded linear map through `A₀ = 𝓛̇R(z₀)`: `𝓛̇u = A₀(z₀u - Tu)`. -/
lemma ld_eq (H : IsResolventOn T U R) {z₀ : ℂ} (hz₀ : z₀ ∈ U) {Ld : D →ₗ[ℂ] E}
    {A₀ : E →L[ℂ] E} (hA₀ : ∀ g, A₀ g = Ld ⟨R z₀ g, H.mem z₀ hz₀ g⟩) (u : D) :
    Ld u = A₀ (z₀ • (u : E) - T u) := by
  rw [hA₀]
  congr 1
  exact Subtype.ext (H.left z₀ hz₀ u).symm

omit [CompleteSpace E] in
/-- `relComp R A₀ z₀ z = 𝓛̇R(z)`. -/
lemma relComp_apply (H : IsResolventOn T U R) {z₀ : ℂ} (hz₀ : z₀ ∈ U) {Ld : D →ₗ[ℂ] E}
    {A₀ : E →L[ℂ] E} (hA₀ : ∀ g, A₀ g = Ld ⟨R z₀ g, H.mem z₀ hz₀ g⟩) {z : ℂ} (hz : z ∈ U)
    (g : E) : relComp R A₀ z₀ z g = Ld ⟨R z g, H.mem z hz g⟩ := by
  have e : (⟨R z g, H.mem z hz g⟩ : D) = ⟨R z₀ ((1 + (z₀ - z) • R z) g), H.mem z₀ hz₀ _⟩ :=
    Subtype.ext (resolvent_rebase H hz₀ hz g)
  rw [e, ← hA₀]
  rfl

/-- **The residue formula for a `T`-bounded perturbation**: with `A₀ = 𝓛̇R(z₀)`,
`(2πi)⁻¹∮R(z)𝓛̇R(z)dz = Π𝓛̇S + S𝓛̇Π` at a simple pole `λ`, `S` the reduced resolvent. -/
theorem contour_RLdR (H : IsResolventOn T U R) (hU : IsOpen U) (hRd : DifferentiableOn ℂ R U)
    (hcpt : ∀ z, IsCompactOperator (R z)) {lam : ℂ} {r : ℝ} (hr : 0 < r) (hS : sphere lam r ⊆ U)
    (hrank : Module.finrank ℂ (LinearMap.range (rieszP R lam r : E →ₗ[ℂ] E)) = 1)
    (hdisc : ∀ z, dist z lam ≤ r → z ≠ lam → z ∈ U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) {Ld : D →ₗ[ℂ] E} {A₀ : E →L[ℂ] E}
    (hA₀ : ∀ g, A₀ g = Ld ⟨R z₀ g, H.mem z₀ hz₀ g⟩) (g : E)
    (h₁ : cauchyRes R lam r lam g ∈ D) (h₂ : rieszP R lam r g ∈ D) :
    ((2 * π * I : ℂ)⁻¹ • (∮ z in C(lam, r), R z * relComp R A₀ z₀ z)) g =
      rieszP R lam r (Ld ⟨cauchyRes R lam r lam g, h₁⟩) +
        cauchyRes R lam r lam (Ld ⟨rieszP R lam r g, h₂⟩) := by
  obtain ⟨hDC, -, hS0⟩ := regPart_spec H hU hRd hcpt hr hS hrank hdisc
  have hdec := resolvent_eq_on_sphere H hU hRd hcpt hr hS hrank hdisc
  set P := rieszP R lam r with hP
  set S := cauchyRes R lam r lam with hSdef
  have hd := hDC.differentiableOn
  have hc := hDC.continuousOn
  have h2 : DiffContOnCl ℂ (fun z => A₀ * (1 - P + (z₀ - z) • regPart R lam r z)) (ball lam r) := by
    constructor
    · fun_prop
    · fun_prop
  have key := contour_laurent_mul (F₁ := R) (F₂ := relComp R A₀ z₀) (P₁ := P)
    (P₂ := (z₀ - lam) • (A₀ * P)) (H₁ := regPart R lam r)
    (H₂ := fun z => A₀ * (1 - P + (z₀ - z) • regPart R lam r z)) hr hDC h2 hdec (fun z hz => by
      have hzl : z - lam ≠ 0 := by
        intro h; rw [sub_eq_zero] at h; subst h; rw [mem_sphere, dist_self] at hz; linarith
      have hk : (z₀ - z) * (z - lam)⁻¹ = (z - lam)⁻¹ * (z₀ - lam) - 1 := by
        field_simp; ring
      simp only [relComp]
      rw [hdec z hz]
      simp only [mul_add, mul_sub, mul_one, mul_smul_comm, smul_add, smul_smul]
      rw [hk]
      module)
  rw [key, hS0, ld_eq H hz₀ hA₀ ⟨S g, h₁⟩, ld_eq H hz₀ hA₀ ⟨P g, h₂⟩]
  obtain ⟨h1', hT1'⟩ := cauchyRes_T H hr hS (hRd.continuousOn.mono hS)
    (show dist lam lam < r by rw [dist_self]; exact hr) g
  have hT1 : lam • S g - T ⟨S g, h₁⟩ = g - P g := hT1'
  obtain ⟨⟨h2', hT2'⟩, -⟩ := rieszP_eigen_range H hU hRd hcpt hr hS hrank
    (only_eigen_of_disc H hdisc) g (hS (show lam + r ∈ sphere lam r by
      rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr]))
  have hT2 : T ⟨P g, h₂⟩ = lam • P g := hT2'
  have e1 : z₀ • S g - T ⟨S g, h₁⟩ = (1 - P + (z₀ - lam) • S) g := by
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply, ContinuousLinearMap.smul_apply]
    linear_combination (norm := module) hT1
  have e2 : z₀ • P g - T ⟨P g, h₂⟩ = (z₀ - lam) • P g := by rw [hT2, sub_smul]
  rw [e1, e2]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.smul_apply, map_smul]
  rfl

/-- The perturbed resolvent `R'(z) = R(z)(1 - K(1 + (z₀ - z)R(z)))⁻¹`. -/
noncomputable def pertRes (R : ℂ → E →L[ℂ] E) (K : E →L[ℂ] E) (z₀ z : ℂ) : E →L[ℂ] E :=
  R z * Ring.inverse (1 - relComp R K z₀ z)

omit [CompleteSpace E] in
/-- `(T' - T)R(z) = K(1 + (z₀ - z)R(z))` when `(T' - T)R(z₀) = K`. -/
lemma pert_diff (H : IsResolventOn T U R) {z₀ : ℂ} (hz₀ : z₀ ∈ U) {T' : D →ₗ[ℂ] E}
    {K : E →L[ℂ] E}
    (hK : ∀ g, K g = T' ⟨R z₀ g, H.mem z₀ hz₀ g⟩ - T ⟨R z₀ g, H.mem z₀ hz₀ g⟩)
    {z : ℂ} (hz : z ∈ U) (w : E) :
    T' ⟨R z w, H.mem z hz w⟩ - T ⟨R z w, H.mem z hz w⟩ = relComp R K z₀ z w := by
  have e : (⟨R z w, H.mem z hz w⟩ : D) = ⟨R z₀ ((1 + (z₀ - z) • R z) w), H.mem z₀ hz₀ _⟩ :=
    Subtype.ext (resolvent_rebase H hz₀ hz w)
  rw [e, ← hK]
  rfl

omit [CompleteSpace E] in
/-- **The Neumann factorization of Lemma `ampparamv4:domain`**: if `(T' - T)R(z₀) = K` is
bounded, then `R'(z) = R(z)(1 - K(1 + (z₀ - z)R(z)))⁻¹` is the resolvent of `T'` on the set where
the factor `1 - (T' - T)R(z)` is invertible. -/
theorem pert_isResolventOn (H : IsResolventOn T U R) {z₀ : ℂ} (hz₀ : z₀ ∈ U) {T' : D →ₗ[ℂ] E}
    {K : E →L[ℂ] E}
    (hK : ∀ g, K g = T' ⟨R z₀ g, H.mem z₀ hz₀ g⟩ - T ⟨R z₀ g, H.mem z₀ hz₀ g⟩) :
    IsResolventOn T' {z | z ∈ U ∧ IsUnit (1 - relComp R K z₀ z)} (pertRes R K z₀) where
  mem z hz g := H.mem z hz.1 _
  right z hz g := by
    obtain ⟨hzU, hu⟩ := hz
    have hw := H.right z hzU (Ring.inverse (1 - relComp R K z₀ z) g)
    have hd := pert_diff H hz₀ hK hzU (Ring.inverse (1 - relComp R K z₀ z) g)
    have hinv : ((1 - relComp R K z₀ z) * Ring.inverse (1 - relComp R K z₀ z)) g = g := by
      rw [Ring.mul_inverse_cancel _ hu, ContinuousLinearMap.one_apply]
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply] at hinv
    show z • R z (Ring.inverse (1 - relComp R K z₀ z) g) -
      T' ⟨R z (Ring.inverse (1 - relComp R K z₀ z) g), H.mem z hzU _⟩ = g
    linear_combination (norm := module) hw - hd + hinv
  left z hz u := by
    obtain ⟨hzU, hu⟩ := hz
    have hl := H.left z hzU u
    have hu' : u = ⟨R z (z • (u : E) - T u), H.mem z hzU _⟩ := Subtype.ext hl.symm
    have hd := pert_diff H hz₀ hK hzU (z • (u : E) - T u)
    rw [← hu'] at hd
    have e : z • (u : E) - T' u = (1 - relComp R K z₀ z) (z • (u : E) - T u) := by
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]
      linear_combination (norm := module) (-1 : ℂ) • hd
    have e2 : Ring.inverse (1 - relComp R K z₀ z) ((1 - relComp R K z₀ z) (z • (u : E) - T u)) =
        z • (u : E) - T u := by
      rw [← ContinuousLinearMap.mul_apply, Ring.inverse_mul_cancel _ hu,
        ContinuousLinearMap.one_apply]
    show R z (Ring.inverse (1 - relComp R K z₀ z) (z • (u : E) - T' u)) = u
    rw [e, e2, hl]

/-- The perturbed resolvent set is open, `R'` is holomorphic and compact there. -/
theorem pert_open_diff (hU : IsOpen U) (hRd : DifferentiableOn ℂ R U)
    (hcpt : ∀ z, IsCompactOperator (R z)) (z₀ : ℂ) (K : E →L[ℂ] E) :
    IsOpen {z | z ∈ U ∧ IsUnit (1 - relComp R K z₀ z)} ∧
      DifferentiableOn ℂ (pertRes R K z₀) {z | z ∈ U ∧ IsUnit (1 - relComp R K z₀ z)} ∧
      ∀ z, IsCompactOperator (pertRes R K z₀ z) := by
  have hQd : DifferentiableOn ℂ (fun z => 1 - relComp R K z₀ z) U := by
    unfold relComp; fun_prop
  have hVU : {z | z ∈ U ∧ IsUnit (1 - relComp R K z₀ z)} ⊆ U := fun w hw => hw.1
  refine ⟨hQd.continuousOn.isOpen_inter_preimage hU Units.isOpen, ?_, ?_⟩
  · intro z hz
    have h1 : DifferentiableWithinAt ℂ R {z | z ∈ U ∧ IsUnit (1 - relComp R K z₀ z)} z :=
      (hRd z hz.1).mono hVU
    have h2 : DifferentiableWithinAt ℂ (fun w => Ring.inverse (1 - relComp R K z₀ w))
        {z | z ∈ U ∧ IsUnit (1 - relComp R K z₀ z)} z :=
      (differentiableAt_inverse hz.2).comp_differentiableWithinAt (g := Ring.inverse) z
        ((hQd z hz.1).mono hVU)
    exact h1.fun_mul h2
  · intro z
    exact (hcpt z).comp_clm _

lemma pertRes_continuousOn {c : ℂ} {r : ℝ} (hRc : ContinuousOn R (sphere c r)) {z₀ : ℂ}
    {K : E →L[ℂ] E} (hQ : ∀ z ∈ sphere c r, IsUnit (1 - relComp R K z₀ z)) :
    ContinuousOn (pertRes R K z₀) (sphere c r) := by
  intro z hz
  have hQc : ContinuousOn (fun z => 1 - relComp R K z₀ z) (sphere c r) := by
    unfold relComp
    exact continuousOn_const.sub (continuousOn_const.mul
      (continuousOn_const.add ((continuousOn_const.sub continuousOn_id).smul hRc)))
  have hinv : ContinuousAt Ring.inverse (1 - relComp R K z₀ z) := by
    obtain ⟨u, hu⟩ := hQ z hz
    rw [← hu]; exact NormedRing.inverse_continuousAt u
  exact (hRc z hz).mul (ContinuousAt.comp_continuousWithinAt
    (f := fun w => 1 - relComp R K z₀ w) hinv (hQc z hz))

/-- **The Neumann remainder**: for `Q = KG` with `‖Q‖ < 1/2`,
`R(1 - Q)⁻¹ - R - tRAG = RQQ(1 - Q)⁻¹ + R(K - tA)G`, so its norm is at most
`‖R‖‖Q‖²(‖1‖ + 1) + ‖R‖‖K - tA‖‖G‖`. -/
lemma pert_remainder {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [HasSummableGeomSeries 𝔸]
    (Rz Kb A Gz : 𝔸) (t : ℂ) (hQ : ‖Kb * Gz‖ < 1 / 2) :
    ‖Rz * Ring.inverse (1 - Kb * Gz) - Rz - t • (Rz * (A * Gz))‖ ≤
      ‖Rz‖ * ‖Kb * Gz‖ ^ 2 * (‖(1 : 𝔸)‖ + 1) + ‖Rz‖ * ‖Kb - t • A‖ * ‖Gz‖ := by
  obtain ⟨hu, hY⟩ := neumann_bound hQ
  set Q := Kb * Gz with hQdef
  set Y := Ring.inverse (1 - Q) with hYdef
  have h1 : (1 - Q) * Y = 1 := Ring.mul_inverse_cancel _ hu
  have hYe : Y = 1 + Q * Y := by
    have : Y = (1 - Q) * Y + Q * Y := by noncomm_ring
    rw [h1] at this; exact this
  have hQY : Q * Y = Q + Q * (Q * Y) := by
    conv_lhs => rw [hYe]
    rw [mul_add, mul_one]
  have e : Rz * Y - Rz - t • (Rz * (A * Gz)) =
      Rz * (Q * (Q * Y)) + Rz * ((Kb - t • A) * Gz) := by
    calc Rz * Y - Rz - t • (Rz * (A * Gz)) = Rz * (Q * Y) - t • (Rz * (A * Gz)) := by
          conv_lhs => rw [hYe]
          rw [mul_add, mul_one, add_sub_cancel_left]
      _ = Rz * (Q * (Q * Y)) + Rz * ((Kb - t • A) * Gz) := by
          conv_lhs => rw [hQY]
          rw [hQdef]
          simp only [mul_add, sub_mul, smul_mul_assoc, mul_sub, mul_smul_comm]
          abel
  rw [e]
  have hRQ : ‖Rz * (Q * (Q * Y))‖ ≤ ‖Rz‖ * ‖Q‖ ^ 2 * (‖(1 : 𝔸)‖ + 1) := by
    calc ‖Rz * (Q * (Q * Y))‖ ≤ ‖Rz‖ * (‖Q‖ * (‖Q‖ * ‖Y‖)) := by
          refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          exact norm_mul_le _ _
      _ ≤ ‖Rz‖ * ‖Q‖ ^ 2 * (‖(1 : 𝔸)‖ + 1) := by
          have h0 : 0 ≤ ‖Rz‖ * ‖Q‖ ^ 2 := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hY h0]
  have hRK : ‖Rz * ((Kb - t • A) * Gz)‖ ≤ ‖Rz‖ * ‖Kb - t • A‖ * ‖Gz‖ := by
    calc ‖Rz * ((Kb - t • A) * Gz)‖ ≤ ‖Rz‖ * (‖Kb - t • A‖ * ‖Gz‖) := by
          refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          exact norm_mul_le _ _
      _ = _ := by ring
  exact (norm_add_le _ _).trans (add_le_add hRQ hRK)

/-- **Lemma `ampparamv4:domain`, contour integration of the resolvent derivative.** Let
`K_β = (T_β - T)R(z₀)` be differentiable at `β₀` with `K_{β₀} = 0` and derivative `A₀ = 𝓛̇R(z₀)`.
Then the Riesz projections `Π_β = (2πi)⁻¹∮R_β` of the perturbed resolvents
`R_β = R(1 - K_β(1 + (z₀ - ·)R))⁻¹` are differentiable at `β₀`, with derivative
`(2πi)⁻¹∮R(z)𝓛̇R(z)dz`. -/
theorem rieszP_pert_hasDerivAt {c : ℂ} {r : ℝ} (hr : 0 < r) (hRc : ContinuousOn R (sphere c r))
    (z₀ : ℂ) {K : ℝ → E →L[ℂ] E} {A₀ : E →L[ℂ] E} {β₀ : ℝ}
    (hK : HasDerivAt K A₀ β₀) (hK0 : K β₀ = 0) :
    HasDerivAt (fun β => rieszP (pertRes R (K β) z₀) c r)
      ((2 * π * I : ℂ)⁻¹ • ∮ z in C(c, r), R z * relComp R A₀ z₀ z) β₀ := by
  have hGc : ContinuousOn (fun z => 1 + (z₀ - z) • R z) (sphere c r) :=
    continuousOn_const.add ((continuousOn_const.sub continuousOn_id).smul hRc)
  obtain ⟨M, hM⟩ := (isCompact_sphere c r).exists_bound_of_continuousOn hRc
  obtain ⟨N, hN⟩ := (isCompact_sphere c r).exists_bound_of_continuousOn hGc
  obtain ⟨M₁, hM1, hMb⟩ : ∃ M₁ : ℝ, 1 ≤ M₁ ∧ ∀ z ∈ sphere c r, ‖R z‖ ≤ M₁ :=
    ⟨max M 1, le_max_right _ _, fun z hz => (hM z hz).trans (le_max_left _ _)⟩
  obtain ⟨N₁, hN1, hNb⟩ : ∃ N₁ : ℝ, 1 ≤ N₁ ∧ ∀ z ∈ sphere c r, ‖1 + (z₀ - z) • R z‖ ≤ N₁ :=
    ⟨max N 1, le_max_right _ _, fun z hz => (hN z hz).trans (le_max_left _ _)⟩
  have hM0 : 0 < M₁ := by linarith
  have hN0 : 0 < N₁ := by linarith
  have hone : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hbase : pertRes R (K β₀) z₀ = R := by
    funext z; simp [pertRes, relComp, hK0]
  have hKo := hasDerivAt_iff_isLittleO.mp hK
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨C₁, hC₁, hC0⟩ : ∃ C₁ : ℝ, C₁ = ‖A₀‖ + 1 ∧ 0 < C₁ := ⟨_, rfl, by positivity⟩
  have hε₁pos : 0 < ε / (2 * r * M₁ * N₁) := by positivity
  have hA := Asymptotics.isLittleO_iff.mp hKo hε₁pos
  have hB := Asymptotics.isLittleO_iff.mp hKo one_pos
  obtain ⟨δ, hδpos, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * (4 * C₁ * N₁) ≤ 1 ∧
      δ * (8 * r * M₁ * C₁ ^ 2 * N₁ ^ 2) ≤ ε := by
    refine ⟨min (1 / (4 * C₁ * N₁)) (ε / (8 * r * M₁ * C₁ ^ 2 * N₁ ^ 2)), by positivity, ?_, ?_⟩
    · calc min (1 / (4 * C₁ * N₁)) (ε / (8 * r * M₁ * C₁ ^ 2 * N₁ ^ 2)) * (4 * C₁ * N₁)
          ≤ 1 / (4 * C₁ * N₁) * (4 * C₁ * N₁) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ = 1 := div_mul_cancel₀ _ (by positivity)
    · calc min (1 / (4 * C₁ * N₁)) (ε / (8 * r * M₁ * C₁ ^ 2 * N₁ ^ 2)) *
            (8 * r * M₁ * C₁ ^ 2 * N₁ ^ 2)
          ≤ ε / (8 * r * M₁ * C₁ ^ 2 * N₁ ^ 2) * (8 * r * M₁ * C₁ ^ 2 * N₁ ^ 2) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = ε := div_mul_cancel₀ _ (by positivity)
  filter_upwards [hA, hB, Metric.ball_mem_nhds β₀ hδpos] with β hβA hβB hβδ
  rw [hK0, sub_zero] at hβA hβB
  rw [Metric.mem_ball, Real.dist_eq] at hβδ
  simp only [Real.norm_eq_abs] at hβA hβB ⊢
  have hsm : ∀ X : E →L[ℂ] E, (β - β₀) • X = ((β - β₀ : ℝ) : ℂ) • X :=
    fun X => (Complex.coe_smul _ X).symm
  rw [hsm] at hβA hβB
  set tc : ℂ := ((β - β₀ : ℝ) : ℂ) with htc
  have hnt : ‖tc‖ = |β - β₀| := by rw [htc, Complex.norm_real, Real.norm_eq_abs]
  have hKn : ‖K β‖ ≤ C₁ * |β - β₀| := by
    calc ‖K β‖ = ‖(K β - tc • A₀) + tc • A₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖K β - tc • A₀‖ + ‖tc • A₀‖ := norm_add_le _ _
      _ ≤ 1 * |β - β₀| + |β - β₀| * ‖A₀‖ := by rw [norm_smul, hnt]; linarith
      _ = C₁ * |β - β₀| := by rw [hC₁]; ring
  have ht1 : |β - β₀| * (4 * C₁ * N₁) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hβδ.le (by positivity)).trans hδ1
  have ht2 : |β - β₀| * (8 * r * M₁ * C₁ ^ 2 * N₁ ^ 2) ≤ ε :=
    (mul_le_mul_of_nonneg_right hβδ.le (by positivity)).trans hδ2
  have hQs : ∀ z ∈ sphere c r, ‖K β * (1 + (z₀ - z) • R z)‖ ≤ C₁ * |β - β₀| * N₁ :=
    fun z hz => (norm_mul_le _ _).trans (mul_le_mul hKn (hNb z hz) (norm_nonneg _) (by positivity))
  have hQh : ∀ z ∈ sphere c r, ‖K β * (1 + (z₀ - z) • R z)‖ < 1 / 2 := fun z hz => by
    have := hQs z hz
    nlinarith [abs_nonneg (β - β₀)]
  have hpt : ∀ z ∈ sphere c r,
      ‖pertRes R (K β) z₀ z - R z - tc • (R z * relComp R A₀ z₀ z)‖ ≤
        M₁ * (C₁ * |β - β₀| * N₁) ^ 2 * 2 + M₁ * (ε / (2 * r * M₁ * N₁) * |β - β₀|) * N₁ := by
    intro z hz
    have h := pert_remainder (R z) (K β) A₀ (1 + (z₀ - z) • R z) tc (hQh z hz)
    refine h.trans ?_
    have hRz := hMb z hz
    have hQz := hQs z hz
    have hGz := hNb z hz
    have h12 : ‖(1 : E →L[ℂ] E)‖ + 1 ≤ 2 := by linarith
    gcongr
  have hRβc : ContinuousOn (pertRes R (K β) z₀) (sphere c r) :=
    pertRes_continuousOn hRc fun z hz =>
      isUnit_one_sub_of_norm_lt_one ((hQh z hz).trans (by norm_num))
  have hRAc : ContinuousOn (fun z => R z * relComp R A₀ z₀ z) (sphere c r) :=
    hRc.mul (continuousOn_const.mul hGc)
  have iβ : CircleIntegrable (pertRes R (K β) z₀) c r := hRβc.circleIntegrable hr.le
  have i0 : CircleIntegrable R c r := hRc.circleIntegrable hr.le
  have i1 : CircleIntegrable (fun z => pertRes R (K β) z₀ z - R z) c r := iβ.sub i0
  have i2 : CircleIntegrable (fun z => tc • (R z * relComp R A₀ z₀ z)) c r :=
    (hRAc.const_smul tc).circleIntegrable hr.le
  have hident : rieszP (pertRes R (K β) z₀) c r - rieszP (pertRes R (K β₀) z₀) c r -
      (β - β₀) • ((2 * π * I : ℂ)⁻¹ • ∮ z in C(c, r), R z * relComp R A₀ z₀ z) =
      (2 * π * I : ℂ)⁻¹ • ∮ z in C(c, r),
        (pertRes R (K β) z₀ z - R z - tc • (R z * relComp R A₀ z₀ z)) := by
    rw [hbase, hsm, circleIntegral.integral_sub i1 i2, circleIntegral.integral_sub iβ i0,
      circleIntegral.integral_smul]
    simp only [rieszP, cInt, one_smul, smul_sub]
    rw [smul_comm tc ((2 * π * I : ℂ)⁻¹)]
  rw [hident]
  refine (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le hpt).trans ?_
  have e2 : r * (M₁ * (ε / (2 * r * M₁ * N₁) * |β - β₀|) * N₁) = ε / 2 * |β - β₀| := by
    field_simp
  have e1 : r * (M₁ * (C₁ * |β - β₀| * N₁) ^ 2 * 2) ≤ ε / 4 * |β - β₀| := by
    have := mul_le_mul_of_nonneg_left ht2 (abs_nonneg (β - β₀))
    nlinarith [abs_nonneg (β - β₀)]
  nlinarith [abs_nonneg (β - β₀)]

omit [CompleteSpace E] in
/-- **Local constancy of the rank of nearby idempotents** (`ampparamv4:domain`): if `P, Q` are
idempotent with `‖P - Q‖ < 1`, then `U = QP + (1 - Q)(1 - P)` and `V = PQ + (1 - P)(1 - Q)` satisfy
`UP = QU`, `VQ = PV`, `VU = UV = 1 - (P - Q)²`, so the ranges have the same rank. -/
theorem finrank_range_eq_of_idem {P Q : E →L[ℂ] E} (hP : P * P = P) (hQ : Q * Q = Q)
    (h : ‖P - Q‖ < 1) [HasSummableGeomSeries (E →L[ℂ] E)] :
    Module.finrank ℂ (LinearMap.range (P : E →ₗ[ℂ] E)) =
      Module.finrank ℂ (LinearMap.range (Q : E →ₗ[ℂ] E)) := by
  have hP2 : ∀ X, P * (P * X) = P * X := fun X => by rw [← mul_assoc, hP]
  have hQ2 : ∀ X, Q * (Q * X) = Q * X := fun X => by rw [← mul_assoc, hQ]
  have hUP : (Q * P + (1 - Q) * (1 - P)) * P = Q * (Q * P + (1 - Q) * (1 - P)) := by
    simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, hP, hQ, hP2, hQ2]
    abel
  have hVQ : (P * Q + (1 - P) * (1 - Q)) * Q = P * (P * Q + (1 - P) * (1 - Q)) := by
    simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, hP, hQ, hP2, hQ2]
    abel
  have hVU : (P * Q + (1 - P) * (1 - Q)) * (Q * P + (1 - Q) * (1 - P)) =
      1 - (P - Q) * (P - Q) := by
    simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, hP, hQ, hP2, hQ2]
    abel
  have hUV : (Q * P + (1 - Q) * (1 - P)) * (P * Q + (1 - P) * (1 - Q)) =
      1 - (P - Q) * (P - Q) := by
    simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, hP, hQ, hP2, hQ2]
    abel
  have hsq : ‖(P - Q) * (P - Q)‖ < 1 := by
    calc ‖(P - Q) * (P - Q)‖ ≤ ‖P - Q‖ * ‖P - Q‖ := norm_mul_le _ _
      _ < 1 := by nlinarith [norm_nonneg (P - Q)]
  obtain ⟨w, hw⟩ := isUnit_one_sub_of_norm_lt_one hsq
  have inj : ∀ {X Y : E →L[ℂ] E}, X * Y = 1 - (P - Q) * (P - Q) → Function.Injective Y := by
    intro X Y hXY x y hxy
    have h1 : ((↑w⁻¹ : E →L[ℂ] E) * (X * Y)) x = ((↑w⁻¹ : E →L[ℂ] E) * (X * Y)) y := by
      simp only [ContinuousLinearMap.mul_apply, hxy]
    rwa [hXY, ← hw, Units.inv_mul, ContinuousLinearMap.one_apply,
      ContinuousLinearMap.one_apply] at h1
  have hUinj := inj hVU
  have hVinj := inj hUV
  set Uo := Q * P + (1 - Q) * (1 - P) with hUo
  set Vo := P * Q + (1 - P) * (1 - Q) with hVo
  have hmU : ∀ x ∈ LinearMap.range (P : E →ₗ[ℂ] E), Uo x ∈ LinearMap.range (Q : E →ₗ[ℂ] E) := by
    rintro _ ⟨y, rfl⟩
    exact ⟨Uo y, by
      show Q (Uo y) = Uo (P y)
      rw [← ContinuousLinearMap.mul_apply, ← hUP, ContinuousLinearMap.mul_apply]⟩
  have hmV : ∀ x ∈ LinearMap.range (Q : E →ₗ[ℂ] E), Vo x ∈ LinearMap.range (P : E →ₗ[ℂ] E) := by
    rintro _ ⟨y, rfl⟩
    exact ⟨Vo y, by
      show P (Vo y) = Vo (Q y)
      rw [← ContinuousLinearMap.mul_apply, ← hVQ, ContinuousLinearMap.mul_apply]⟩
  let fU : LinearMap.range (P : E →ₗ[ℂ] E) →ₗ[ℂ] LinearMap.range (Q : E →ₗ[ℂ] E) :=
    ((Uo : E →ₗ[ℂ] E).comp (LinearMap.range (P : E →ₗ[ℂ] E)).subtype).codRestrict _
      (fun x => hmU x x.2)
  let fV : LinearMap.range (Q : E →ₗ[ℂ] E) →ₗ[ℂ] LinearMap.range (P : E →ₗ[ℂ] E) :=
    ((Vo : E →ₗ[ℂ] E).comp (LinearMap.range (Q : E →ₗ[ℂ] E)).subtype).codRestrict _
      (fun x => hmV x x.2)
  have hfU : Function.Injective fU := fun a b hab =>
    Subtype.ext (hUinj (congrArg Subtype.val hab))
  have hfV : Function.Injective fV := fun a b hab =>
    Subtype.ext (hVinj (congrArg Subtype.val hab))
  by_cases hfin : Module.Finite ℂ (LinearMap.range (Q : E →ₗ[ℂ] E))
  · haveI : Module.Finite ℂ (LinearMap.range (P : E →ₗ[ℂ] E)) := Module.Finite.of_injective fU hfU
    exact le_antisymm (LinearMap.finrank_le_finrank_of_injective hfU)
      (LinearMap.finrank_le_finrank_of_injective hfV)
  · have hfinP : ¬ Module.Finite ℂ (LinearMap.range (P : E →ₗ[ℂ] E)) := fun hP' => by
      haveI := hP'
      exact hfin (Module.Finite.of_injective fV hfV)
    rw [Module.finrank_of_not_finite hfin, Module.finrank_of_not_finite hfinP]

/-- **The simple Riesz branch under a `T`-relatively differentiable family** (Lemma
`ampparamv4:domain` and the projection derivative of Lemma `uc8:exactODE`). Let `λ` be a simple
isolated eigenvalue of `T` (rank-one Riesz projection `Π` on the circle `C(λ, r)`, the punctured
closed disc resolvent), let `𝓛̇ : D → E` be `T`-bounded (`A₀ = 𝓛̇R(z₀)` bounded), and let
`T_β` be a family on the common domain with `T_{β₀} = T` whose relative difference
`K_β = (T_β - T)R(z₀)` is bounded and differentiable at `β₀` with derivative `A₀`. Then
1. `R_β = R(1 - K_β(1 + (z₀ - ·)R))⁻¹` is the resolvent of `T_β` wherever the factor is invertible;
2. for `β` near `β₀` the circle stays in the resolvent set of `T_β` and `Π_β` has rank one;
3. `β ↦ Π_β` is differentiable at `β₀` with `Π̇ = Π𝓛̇S + S𝓛̇Π`, `S = (λ - T)⁻¹(1 - Π)`. -/
theorem riesz_simple_branch (H : IsResolventOn T U R) (hU : IsOpen U)
    (hRd : DifferentiableOn ℂ R U) (hcpt : ∀ z, IsCompactOperator (R z)) {lam : ℂ} {r : ℝ}
    (hr : 0 < r) (hS : sphere lam r ⊆ U)
    (hrank : Module.finrank ℂ (LinearMap.range (rieszP R lam r : E →ₗ[ℂ] E)) = 1)
    (hdisc : ∀ z, dist z lam ≤ r → z ≠ lam → z ∈ U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) {Ld : D →ₗ[ℂ] E} {A₀ : E →L[ℂ] E}
    (hA₀ : ∀ g, A₀ g = Ld ⟨R z₀ g, H.mem z₀ hz₀ g⟩)
    {Tβ : ℝ → D →ₗ[ℂ] E} {K : ℝ → E →L[ℂ] E} {β₀ : ℝ}
    (hK : ∀ β g, K β g = Tβ β ⟨R z₀ g, H.mem z₀ hz₀ g⟩ - T ⟨R z₀ g, H.mem z₀ hz₀ g⟩)
    (hKd : HasDerivAt K A₀ β₀) (hT0 : Tβ β₀ = T) :
    (∀ β, IsResolventOn (Tβ β) {z | z ∈ U ∧ IsUnit (1 - relComp R (K β) z₀ z)}
        (pertRes R (K β) z₀)) ∧
      (∀ᶠ β in 𝓝 β₀, sphere lam r ⊆ {z | z ∈ U ∧ IsUnit (1 - relComp R (K β) z₀ z)} ∧
        Module.finrank ℂ (LinearMap.range (rieszP (pertRes R (K β) z₀) lam r : E →ₗ[ℂ] E)) = 1) ∧
      ∃ Pd : E →L[ℂ] E, HasDerivAt (fun β => rieszP (pertRes R (K β) z₀) lam r) Pd β₀ ∧
        ∀ g (h₁ : cauchyRes R lam r lam g ∈ D) (h₂ : rieszP R lam r g ∈ D),
          Pd g = rieszP R lam r (Ld ⟨cauchyRes R lam r lam g, h₁⟩) +
            cauchyRes R lam r lam (Ld ⟨rieszP R lam r g, h₂⟩) := by
  have hK0 : K β₀ = 0 := by
    ext g; simp [hK, hT0]
  have hRc := hRd.continuousOn.mono hS
  have hderiv := rieszP_pert_hasDerivAt hr hRc z₀ hKd hK0
  refine ⟨fun β => pert_isResolventOn H hz₀ (hK β), ?_, _, hderiv, fun g h₁ h₂ =>
    contour_RLdR H hU hRd hcpt hr hS hrank hdisc hz₀ hA₀ g h₁ h₂⟩
  have hGc : ContinuousOn (fun z => 1 + (z₀ - z) • R z) (sphere lam r) :=
    continuousOn_const.add ((continuousOn_const.sub continuousOn_id).smul hRc)
  obtain ⟨N, hN⟩ := (isCompact_sphere lam r).exists_bound_of_continuousOn hGc
  have hN1 : 0 < max N 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hKc : Tendsto K (𝓝 β₀) (𝓝 0) := by
    have := hKd.continuousAt.tendsto
    rwa [hK0] at this
  have hev1 : ∀ᶠ β in 𝓝 β₀, ‖K β‖ < 1 / max N 1 := by
    have h := hKc.norm
    rw [norm_zero] at h
    exact h.eventually (gt_mem_nhds (by positivity))
  have hbase : pertRes R (K β₀) z₀ = R := by
    funext z; simp [pertRes, relComp, hK0]
  have hcont : Tendsto (fun β => rieszP (pertRes R (K β) z₀) lam r) (𝓝 β₀)
      (𝓝 (rieszP R lam r)) := by
    have := hderiv.continuousAt.tendsto
    rwa [hbase] at this
  have hev2 : ∀ᶠ β in 𝓝 β₀, ‖rieszP (pertRes R (K β) z₀) lam r - rieszP R lam r‖ < 1 :=
    (tendsto_iff_norm_sub_tendsto_zero.mp hcont).eventually (gt_mem_nhds one_pos)
  filter_upwards [hev1, hev2] with β hβ1 hβ2
  have hsub : sphere lam r ⊆ {z | z ∈ U ∧ IsUnit (1 - relComp R (K β) z₀ z)} := by
    intro z hz
    refine ⟨hS hz, isUnit_one_sub_of_norm_lt_one ?_⟩
    calc ‖relComp R (K β) z₀ z‖ ≤ ‖K β‖ * ‖1 + (z₀ - z) • R z‖ := norm_mul_le _ _
      _ ≤ ‖K β‖ * max N 1 :=
          mul_le_mul_of_nonneg_left ((hN z hz).trans (le_max_left _ _)) (norm_nonneg _)
      _ < 1 / max N 1 * max N 1 := mul_lt_mul_of_pos_right hβ1 hN1
      _ = 1 := div_mul_cancel₀ _ hN1.ne'
  refine ⟨hsub, ?_⟩
  obtain ⟨hVo, hVd, hVc⟩ := pert_open_diff hU hRd hcpt z₀ (K β)
  have hidem := (riesz_package (pert_isResolventOn H hz₀ (hK β)) hVo hVd hVc hr hsub).1
  have hidem0 := (riesz_package H hU hRd hcpt hr hS).1
  rw [finrank_range_eq_of_idem hidem hidem0 hβ2, hrank]

/-- **`S(z)(T - z) = Π - I`** on the domain, for `z` inside the circle. -/
theorem cauchyRes_T_left (H : IsResolventOn T U R) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hS : sphere c r ⊆ U) (hRc : ContinuousOn R (sphere c r)) {z : ℂ} (hz : dist z c < r)
    (u : D) : cauchyRes R c r z (T u) = z • cauchyRes R c r z u - u + rieszP R c r u := by
  have hne : ∀ ζ ∈ sphere c r, ζ - z ≠ 0 := by
    intro ζ hζ h; rw [sub_eq_zero] at h; subst h; rw [mem_sphere] at hζ; linarith
  have hφ : ContinuousOn (fun ζ => (ζ - z)⁻¹) (sphere c r) :=
    (continuousOn_id.sub continuousOn_const).inv₀ hne
  have e1 : cInt R (fun ζ => (ζ - z)⁻¹ * ζ) c r =
      cInt R (fun _ => 1) c r + z • cInt R (fun ζ => (ζ - z)⁻¹) c r := by
    rw [← cInt_smul]
    unfold cInt
    rw [← circleIntegral.integral_add (cInt_integrable hr.le hRc continuousOn_const)
      (cInt_integrable (φ := fun ζ => z * (ζ - z)⁻¹) hr.le hRc (continuousOn_const.mul hφ))]
    refine circleIntegral.integral_congr hr.le fun ζ hζ => ?_
    beta_reduce
    rw [← add_smul]
    congr 1
    field_simp [hne ζ hζ]
    ring
  have h := cInt_T_apply H hr.le hS hRc hφ u
  rw [e1, circleIntegral_sub_inv_in hz] at h
  have hk : (2 * π * I : ℂ)⁻¹ * (2 * π * I) = 1 := inv_mul_cancel₀ two_pi_I_ne
  rw [cauchyRes_eq, ContinuousLinearMap.smul_apply, h]
  simp only [cauchyRes_eq, rieszP, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    smul_sub, smul_add, smul_smul, hk, one_smul, mul_comm z (2 * π * I : ℂ)⁻¹]
  abel

/-- **The differentiated commutation relation** (`centralgraphv4:projections`): if
`Π̇ = Π𝓛̇S + S𝓛̇Π` at a simple pole `λ`, then `Π̇` maps `D` into `D` and
`𝓛̇Π + TΠ̇ = Π̇T + Π𝓛̇` on `D`. -/
theorem pdot_commutation (H : IsResolventOn T U R) (hU : IsOpen U)
    (hRd : DifferentiableOn ℂ R U) (hcpt : ∀ z, IsCompactOperator (R z)) {lam : ℂ} {r : ℝ}
    (hr : 0 < r) (hS : sphere lam r ⊆ U)
    (hrank : Module.finrank ℂ (LinearMap.range (rieszP R lam r : E →ₗ[ℂ] E)) = 1)
    (hdisc : ∀ z, dist z lam ≤ r → z ≠ lam → z ∈ U) (Ld : D →ₗ[ℂ] E) {Pd : E →L[ℂ] E}
    (hPd : ∀ g (h₁ : cauchyRes R lam r lam g ∈ D) (h₂ : rieszP R lam r g ∈ D),
      Pd g = rieszP R lam r (Ld ⟨cauchyRes R lam r lam g, h₁⟩) +
        cauchyRes R lam r lam (Ld ⟨rieszP R lam r g, h₂⟩))
    (u : D) :
    ∃ (h : Pd u ∈ D) (hp : rieszP R lam r u ∈ D),
      Ld ⟨rieszP R lam r u, hp⟩ + T ⟨Pd u, h⟩ = Pd (T u) + rieszP R lam r (Ld u) := by
  have hRc := hRd.continuousOn.mono hS
  have hlam : dist lam lam < r := by rw [dist_self]; exact hr
  have hzU : lam + r ∈ U := hS (by
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr])
  have hPmem : ∀ g, ∃ h : rieszP R lam r g ∈ D, T ⟨rieszP R lam r g, h⟩ = lam • rieszP R lam r g :=
    fun g => (rieszP_eigen_range H hU hRd hcpt hr hS hrank (only_eigen_of_disc H hdisc) g hzU).1
  have hSmem : ∀ g, ∃ h : cauchyRes R lam r lam g ∈ D,
      lam • cauchyRes R lam r lam g - T ⟨cauchyRes R lam r lam g, h⟩ = g - rieszP R lam r g :=
    fun g => cauchyRes_T H hr hS hRc hlam g
  have hPT : ∀ v : D, rieszP R lam r (T v) = lam • rieszP R lam r v := by
    intro v
    obtain ⟨h, hT⟩ := (riesz_package H hU hRd hcpt hr hS).2.2.2.2.1 v
    obtain ⟨h', hT'⟩ := hPmem v
    rw [← hT]
    exact hT'
  obtain ⟨h₂, -⟩ := hPmem u
  obtain ⟨h₁, -⟩ := hSmem u
  obtain ⟨hPa, hTPa⟩ := hPmem (Ld ⟨cauchyRes R lam r lam u, h₁⟩)
  obtain ⟨hSb, hTSb⟩ := hSmem (Ld ⟨rieszP R lam r u, h₂⟩)
  have hdu := hPd u h₁ h₂
  have hmem : Pd u ∈ D := by rw [hdu]; exact D.add_mem hPa hSb
  refine ⟨hmem, h₂, ?_⟩
  have e1 : (⟨Pd u, hmem⟩ : D) = ⟨rieszP R lam r (Ld ⟨cauchyRes R lam r lam u, h₁⟩), hPa⟩ +
      ⟨cauchyRes R lam r lam (Ld ⟨rieszP R lam r u, h₂⟩), hSb⟩ := Subtype.ext hdu
  obtain ⟨h₁', -⟩ := hSmem (T u)
  obtain ⟨h₂', -⟩ := hPmem (T u)
  have hdTu := hPd (T u) h₁' h₂'
  have e2 : (⟨cauchyRes R lam r lam (T u), h₁'⟩ : D) =
      lam • ⟨cauchyRes R lam r lam u, h₁⟩ - u + ⟨rieszP R lam r u, h₂⟩ :=
    Subtype.ext (cauchyRes_T_left H hr hS hRc hlam u)
  have e3 : (⟨rieszP R lam r (T u), h₂'⟩ : D) = lam • ⟨rieszP R lam r u, h₂⟩ :=
    Subtype.ext (hPT u)
  have hTS : T ⟨cauchyRes R lam r lam (Ld ⟨rieszP R lam r u, h₂⟩), hSb⟩ =
      lam • cauchyRes R lam r lam (Ld ⟨rieszP R lam r u, h₂⟩) - Ld ⟨rieszP R lam r u, h₂⟩ +
        rieszP R lam r (Ld ⟨rieszP R lam r u, h₂⟩) := by
    linear_combination (norm := module) (-1 : ℂ) • hTSb
  rw [e1, map_add, hdTu, e2, e3, hTPa, hTS]
  simp only [map_add, map_sub, map_smul]
  abel

/-- **The reduced resolvent annihilates the eigenprojection**: `SΠ = ΠS = 0` at a simple pole
(`S = (λ - T)⁻¹(1 - Π)` has range in `ker Π` and kills `ran Π`). -/
theorem cauchyRes_rieszP_zero (H : IsResolventOn T U R) (hU : IsOpen U)
    (hRd : DifferentiableOn ℂ R U) (hcpt : ∀ z, IsCompactOperator (R z)) {lam : ℂ} {r : ℝ}
    (hr : 0 < r) (hS : sphere lam r ⊆ U) (hdisc : ∀ z, dist z lam ≤ r → z ≠ lam → z ∈ U) :
    cauchyRes R lam r lam * rieszP R lam r = 0 ∧ rieszP R lam r * cauchyRes R lam r lam = 0 := by
  obtain ⟨hidem, -, hcomm, -⟩ := riesz_package H hU hRd hcpt hr hS
  have hRc := hRd.continuousOn.mono hS
  have hns : lam ∉ sphere lam r := by rw [mem_sphere, dist_self]; exact hr.ne
  have hcont : ContinuousAt (cauchyRes R lam r) lam :=
    (differentiableAt_cauchyRes hr.le hRc hns).continuousAt
  have hev : ∀ᶠ z in 𝓝[≠] lam, cauchyRes R lam r z * rieszP R lam r = 0 ∧
      rieszP R lam r * cauchyRes R lam r z = 0 := by
    have hball : ∀ᶠ z in 𝓝[≠] lam, dist z lam < r :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds lam hr)
    filter_upwards [hball, self_mem_nhdsWithin] with z hz hzne
    have hzU : z ∈ U := hdisc z hz.le hzne
    rw [← resolvent_sub_rieszP H hr hS hRc hz hzU]
    constructor
    · rw [sub_mul, mul_assoc, hidem, sub_self]
    · rw [mul_sub, ← mul_assoc, hcomm z hzU, mul_assoc, hidem, sub_self]
  constructor
  · have h1 : Tendsto (fun z => cauchyRes R lam r z * rieszP R lam r) (𝓝[≠] lam)
        (𝓝 (cauchyRes R lam r lam * rieszP R lam r)) :=
      ((hcont.mul continuousAt_const).tendsto).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun z => cauchyRes R lam r z * rieszP R lam r) (𝓝[≠] lam) (𝓝 0) :=
      tendsto_const_nhds.congr' (hev.mono fun z hz => hz.1.symm)
    exact tendsto_nhds_unique h1 h2
  · have h1 : Tendsto (fun z => rieszP R lam r * cauchyRes R lam r z) (𝓝[≠] lam)
        (𝓝 (rieszP R lam r * cauchyRes R lam r lam)) :=
      ((continuousAt_const.mul hcont).tendsto).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun z => rieszP R lam r * cauchyRes R lam r z) (𝓝[≠] lam) (𝓝 0) :=
      tendsto_const_nhds.congr' (hev.mono fun z hz => hz.2.symm)
    exact tendsto_nhds_unique h1 h2

/-- **Row and column derivatives** (`uc8:exactODE`, `ampparamv4:domain`): with
`Π̇ = Π𝓛̇S + S𝓛̇Π`, every row `ψ` with `ψΠ = ψ` satisfies `ψΠ̇ = ψ𝓛̇S`, and every column
`φ = Πφ` satisfies `Π̇φ = S𝓛̇φ`. -/
theorem pdot_row_col (H : IsResolventOn T U R) (hU : IsOpen U)
    (hRd : DifferentiableOn ℂ R U) (hcpt : ∀ z, IsCompactOperator (R z)) {lam : ℂ} {r : ℝ}
    (hr : 0 < r) (hS : sphere lam r ⊆ U) (hdisc : ∀ z, dist z lam ≤ r → z ≠ lam → z ∈ U)
    (Ld : D →ₗ[ℂ] E) {Pd : E →L[ℂ] E}
    (hPd : ∀ g (h₁ : cauchyRes R lam r lam g ∈ D) (h₂ : rieszP R lam r g ∈ D),
      Pd g = rieszP R lam r (Ld ⟨cauchyRes R lam r lam g, h₁⟩) +
        cauchyRes R lam r lam (Ld ⟨rieszP R lam r g, h₂⟩)) :
    (∀ (ψ : E →L[ℂ] ℂ), ψ.comp (rieszP R lam r) = ψ → ∀ g (h₁ : cauchyRes R lam r lam g ∈ D)
        (h₂ : rieszP R lam r g ∈ D), ψ (Pd g) = ψ (Ld ⟨cauchyRes R lam r lam g, h₁⟩)) ∧
      (∀ φ (h : φ ∈ D) (h₁ : cauchyRes R lam r lam φ ∈ D) (h₂ : rieszP R lam r φ ∈ D),
        rieszP R lam r φ = φ → Pd φ = cauchyRes R lam r lam (Ld ⟨φ, h⟩)) := by
  obtain ⟨hSP, hPS⟩ := cauchyRes_rieszP_zero H hU hRd hcpt hr hS hdisc
  constructor
  · intro ψ hψ g h₁ h₂
    rw [hPd g h₁ h₂, map_add]
    have e1 : ψ (rieszP R lam r (Ld ⟨cauchyRes R lam r lam g, h₁⟩)) =
        ψ (Ld ⟨cauchyRes R lam r lam g, h₁⟩) := by
      conv_rhs => rw [← hψ]
      rfl
    have e2 : ψ (cauchyRes R lam r lam (Ld ⟨rieszP R lam r g, h₂⟩)) = 0 := by
      rw [← hψ, ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_apply, hPS,
        ContinuousLinearMap.zero_apply, map_zero]
    rw [e1, e2, add_zero]
  · intro φ h h₁ h₂ hφ
    rw [hPd φ h₁ h₂]
    have e0 : cauchyRes R lam r lam φ = 0 := by
      rw [← hφ, ← ContinuousLinearMap.mul_apply, hSP, ContinuousLinearMap.zero_apply]
    have e1 : (⟨cauchyRes R lam r lam φ, h₁⟩ : D) = 0 := Subtype.ext e0
    have e2 : (⟨rieszP R lam r φ, h₂⟩ : D) = ⟨φ, h⟩ := Subtype.ext hφ
    rw [e1, e2, map_zero, map_zero, zero_add]

end Perturb

end ThermoBlowup
