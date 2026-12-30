/-
# The Laurent decomposition of the resolvent at a simple pole (Lemma `fimiv7:reduced`)

For a circle `C = C(c, r)` in the resolvent set, the Cauchy transform
`S(z) = (2πi)⁻¹∮_C (ζ - z)⁻¹R(ζ)dζ` is holomorphic inside `C` and satisfies
`(z - T)S(z) = I - Π`; hence `R(z)(I - Π) = S(z)` for every non-eigenvalue `z` inside `C`. If `Π`
has rank one about the only eigenvalue `λ` inside `C`, then `TΠ = λΠ` and
`R(z) = (z - λ)⁻¹Π + S(z)`: the pole at `λ` is simple, and the regular part `H` (`= S` inside,
`= R - (· - λ)⁻¹Π` on the circle) is holomorphic in the disc and continuous on its closure, so
the maximum modulus bound of `reduced_max` applies:
`‖H(z)‖ ≤ M + ‖Π‖/r` whenever `‖R‖ ≤ M` on the circle.
-/
import ThermoBlowup.RieszRow

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real

namespace ThermoBlowup

section Laurent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}

/-- The Cauchy transform `S(z) = (2πi)⁻¹∮ (ζ - z)⁻¹R(ζ)dζ`. -/
noncomputable def cauchyRes (R : ℂ → E →L[ℂ] E) (c : ℂ) (r : ℝ) (z : ℂ) : E →L[ℂ] E :=
  (2 * π * I : ℂ)⁻¹ • ∮ ζ in C(c, r), (ζ - z)⁻¹ • R ζ

lemma cauchyRes_eq (c : ℂ) (r : ℝ) (z : ℂ) :
    cauchyRes R c r z = (2 * π * I : ℂ)⁻¹ • cInt R (fun ζ => (ζ - z)⁻¹) c r := rfl

/-- **The Cauchy transform is holomorphic off the circle.** -/
lemma differentiableAt_cauchyRes {c : ℂ} {r : ℝ} (hr : 0 ≤ r) (hRc : ContinuousOn R (sphere c r))
    {z : ℂ} (hz : z ∉ sphere c r) : DifferentiableAt ℂ (cauchyRes R c r) z := by
  have hi : CircleIntegrable R c r := hRc.circleIntegrable hr
  have h := hasDerivAt_circleIntegral_sub_inv_smul hi (by rwa [abs_of_nonneg hr])
  exact (h.differentiableAt.const_smul ((2 * π * I : ℂ)⁻¹))

/-- **`(z - T)S(z) = I - Π`** for `z` inside the circle. -/
theorem cauchyRes_T (H : IsResolventOn T U R) {c : ℂ} {r : ℝ} (hr : 0 < r) (hS : sphere c r ⊆ U)
    (hRc : ContinuousOn R (sphere c r)) {z : ℂ} (hz : dist z c < r) (g : E) :
    ∃ h : cauchyRes R c r z g ∈ D,
      z • cauchyRes R c r z g - T ⟨cauchyRes R c r z g, h⟩ = g - rieszP R c r g := by
  have hne : ∀ ζ ∈ sphere c r, ζ - z ≠ 0 := by
    intro ζ hζ h; rw [sub_eq_zero] at h; subst h; rw [mem_sphere] at hζ; linarith
  have hφ : ContinuousOn (fun ζ => (ζ - z)⁻¹) (sphere c r) :=
    (continuousOn_id.sub continuousOn_const).inv₀ hne
  obtain ⟨hD, hT⟩ := cInt_mem_T H hr.le (hS (circleMap_mem_sphere c hr.le 0)) hS hRc hφ g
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
  rw [e1, circleIntegral_sub_inv_in hz] at hT
  have hD' : cauchyRes R c r z g ∈ D := by
    rw [cauchyRes_eq, ContinuousLinearMap.smul_apply]; exact D.smul_mem _ hD
  refine ⟨hD', ?_⟩
  have e : (⟨cauchyRes R c r z g, hD'⟩ : D) =
      (2 * π * I : ℂ)⁻¹ • (⟨cInt R (fun ζ => (ζ - z)⁻¹) c r g, hD⟩ : D) := by
    ext; simp [cauchyRes_eq]
  rw [e, map_smul, hT]
  have hk : (2 * π * I : ℂ)⁻¹ * (2 * π * I) = 1 := inv_mul_cancel₀ two_pi_I_ne
  simp only [cauchyRes_eq, rieszP, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    smul_sub, smul_add, smul_smul, hk, one_smul, mul_comm z (2 * π * I : ℂ)⁻¹]
  abel

/-- **`R(z)(I - Π) = S(z)`** for every non-eigenvalue `z` inside the circle. -/
theorem resolvent_sub_rieszP (H : IsResolventOn T U R) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hS : sphere c r ⊆ U) (hRc : ContinuousOn R (sphere c r)) {z : ℂ} (hz : dist z c < r)
    (hzU : z ∈ U) : R z - R z * rieszP R c r = cauchyRes R c r z := by
  ext g
  obtain ⟨hD, h⟩ := cauchyRes_T H hr hS hRc hz g
  have hl := H.left z hzU ⟨cauchyRes R c r z g, hD⟩
  rw [h, map_sub] at hl
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply]
  exact hl

/-- **A rank-one Riesz projection about the only eigenvalue `λ` inside maps onto the eigenline:
`TΠ = λΠ`**, and so `R(z)Π = (z - λ)⁻¹Π`. -/
theorem rieszP_eigen_range (H : IsResolventOn T U R) (hU : IsOpen U)
    (hRd : DifferentiableOn ℂ R U) (hcpt : ∀ z, IsCompactOperator (R z)) {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hS : sphere c r ⊆ U)
    (hrank : Module.finrank ℂ (LinearMap.range (rieszP R c r : E →ₗ[ℂ] E)) = 1) {lam : ℂ}
    (honly : ∀ (u : D) (μ : ℂ), (u : E) ≠ 0 → T u = μ • (u : E) → dist μ c < r → μ = lam)
    (g : E) {z : ℂ} (hzU : z ∈ U) :
    (∃ h : rieszP R c r g ∈ D, T ⟨rieszP R c r g, h⟩ = lam • rieszP R c r g) ∧
      (z - lam) • R z (rieszP R c r g) = rieszP R c r g := by
  obtain ⟨hid, -, -, hm, hcomm, -, -⟩ := riesz_package H hU hRd hcpt hr hS
  set P := rieszP R c r
  have hPP : P (P g) = P g := by rw [← ContinuousLinearMap.mul_apply, hid]
  obtain ⟨hD, hT⟩ := hcomm ⟨P g, hm g⟩
  have h1 := rieszP_T_rank_one H hU hRd hcpt hr hS hrank honly ⟨P g, hm g⟩
  have hTP : T ⟨P g, hm g⟩ = lam • P g := by
    have e : (⟨P (P g), hD⟩ : D) = ⟨P g, hm g⟩ := Subtype.ext hPP
    rw [← e, hT, h1, hPP]
  refine ⟨⟨hm g, hTP⟩, ?_⟩
  have := H.apply_eigen hzU ⟨P g, hm g⟩ hTP
  exact this

/-- **The Laurent decomposition at a simple pole**: with `Π` of rank one about the only
eigenvalue `λ` inside the circle, `R(z) = (z - λ)⁻¹Π + S(z)` for every non-eigenvalue `z` inside. -/
theorem resolvent_laurent (H : IsResolventOn T U R) (hU : IsOpen U)
    (hRd : DifferentiableOn ℂ R U) (hcpt : ∀ z, IsCompactOperator (R z)) {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hS : sphere c r ⊆ U)
    (hrank : Module.finrank ℂ (LinearMap.range (rieszP R c r : E →ₗ[ℂ] E)) = 1) {lam : ℂ}
    (honly : ∀ (u : D) (μ : ℂ), (u : E) ≠ 0 → T u = μ • (u : E) → dist μ c < r → μ = lam)
    {z : ℂ} (hz : dist z c < r) (hzU : z ∈ U) (hzl : z ≠ lam) :
    R z = (z - lam)⁻¹ • rieszP R c r + cauchyRes R c r z := by
  have hRc := hRd.continuousOn.mono hS
  rw [← resolvent_sub_rieszP H hr hS hRc hz hzU]
  have hzl' : z - lam ≠ 0 := sub_ne_zero.mpr hzl
  ext g
  have h2 := (rieszP_eigen_range H hU hRd hcpt hr hS hrank honly g hzU).2
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply]
  have h3 : R z (rieszP R c r g) = (z - lam)⁻¹ • rieszP R c r g := by
    rw [eq_inv_smul_iff₀ hzl']; exact h2
  rw [h3]
  abel

/-- The regular part at the pole: the Cauchy transform inside the circle, `R - (· - λ)⁻¹Π`
elsewhere. -/
noncomputable def regPart (R : ℂ → E →L[ℂ] E) (lam : ℂ) (r : ℝ) (z : ℂ) : E →L[ℂ] E :=
  if dist z lam < r then cauchyRes R lam r z else R z - (z - lam)⁻¹ • rieszP R lam r

/-- **The regular part at a simple pole is holomorphic in the disc and continuous on its closure**,
and equals `R - (· - λ)⁻¹Π` on the circle (and at every non-pole point of the closed disc). -/
theorem regPart_spec (H : IsResolventOn T U R) (hU : IsOpen U) (hRd : DifferentiableOn ℂ R U)
    (hcpt : ∀ z, IsCompactOperator (R z)) {lam : ℂ} {r : ℝ} (hr : 0 < r) (hS : sphere lam r ⊆ U)
    (hrank : Module.finrank ℂ (LinearMap.range (rieszP R lam r : E →ₗ[ℂ] E)) = 1)
    (hdisc : ∀ z, dist z lam ≤ r → z ≠ lam → z ∈ U) :
    DiffContOnCl ℂ (regPart R lam r) (ball lam r) ∧
      (∀ w, dist w lam ≤ r → w ≠ lam → regPart R lam r w = R w - (w - lam)⁻¹ • rieszP R lam r) ∧
      regPart R lam r lam = cauchyRes R lam r lam := by
  have hRc := hRd.continuousOn.mono hS
  have honly : ∀ (u : D) (μ : ℂ), (u : E) ≠ 0 → T u = μ • (u : E) → dist μ lam < r → μ = lam := by
    intro u μ hu0 hu hμ
    by_contra hne
    have hμU := hdisc μ hμ.le hne
    have := H.apply_eigen hμU u hu
    rw [sub_self, zero_smul] at this
    exact hu0 this.symm
  have hsplit : ∀ w, dist w lam ≤ r → w ≠ lam →
      regPart R lam r w = R w - (w - lam)⁻¹ • rieszP R lam r := by
    intro w hw hwl
    unfold regPart
    split_ifs with h
    · rw [resolvent_laurent H hU hRd hcpt hr hS hrank honly h (hdisc w hw hwl) hwl]; abel
    · rfl
  have hdiff : DifferentiableOn ℂ (regPart R lam r) (ball lam r) := by
    intro w hw
    have hev : regPart R lam r =ᶠ[𝓝 w] cauchyRes R lam r := by
      filter_upwards [isOpen_ball.mem_nhds hw] with t ht
      simp only [regPart, if_pos (mem_ball.mp ht)]
    have hws : w ∉ sphere lam r := fun h => by rw [mem_sphere] at h; rw [mem_ball] at hw; linarith
    exact ((differentiableAt_cauchyRes hr.le hRc hws).congr_of_eventuallyEq hev).differentiableWithinAt
  have hcont : ContinuousOn (regPart R lam r) (closedBall lam r) := by
    intro w hw
    rw [mem_closedBall] at hw
    rcases lt_or_eq_of_le hw with hlt | heq
    · exact (hdiff.differentiableAt (isOpen_ball.mem_nhds (mem_ball.mpr hlt))).continuousAt.continuousWithinAt
    · have hwU : w ∈ U := hS (mem_sphere.mpr heq)
      have hwl : w ≠ lam := by rintro rfl; rw [dist_self] at heq; linarith
      have hcR : ContinuousAt (fun t => R t - (t - lam)⁻¹ • rieszP R lam r) w :=
        (hRd.continuousOn.continuousAt (hU.mem_nhds hwU)).sub
          (((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hwl)).smul
            continuousAt_const)
      refine (hcR.continuousWithinAt).congr_of_eventuallyEq ?_ (hsplit w hw hwl)
      have hnl : ∀ᶠ t in 𝓝 w, t ≠ lam := eventually_ne_nhds hwl
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnl] with t ht htl
      exact hsplit t ht htl
  refine ⟨⟨hdiff, by rw [closure_ball lam hr.ne']; exact hcont⟩, hsplit, ?_⟩
  simp only [regPart, dist_self, if_pos hr]

/-- **Lemma `fimiv7:reduced` for the realized resolvent**: if the circle `C(λ, r)` lies in the
resolvent set, `λ` is the only eigenvalue in the closed disc, and `Π` has rank one, then the
regular part `H = R - (· - λ)⁻¹Π` is holomorphic in the disc and continuous on its closure, and
`‖H(z)‖ ≤ M + ‖Π‖/r ≤ 2M` there whenever `‖R‖ ≤ M` on the circle. -/
theorem regPart_bound (H : IsResolventOn T U R) (hU : IsOpen U) (hRd : DifferentiableOn ℂ R U)
    (hcpt : ∀ z, IsCompactOperator (R z)) {lam : ℂ} {r : ℝ} (hr : 0 < r) (hS : sphere lam r ⊆ U)
    (hrank : Module.finrank ℂ (LinearMap.range (rieszP R lam r : E →ₗ[ℂ] E)) = 1)
    (hdisc : ∀ z, dist z lam ≤ r → z ≠ lam → z ∈ U) {M : ℝ}
    (hM : ∀ ζ ∈ sphere lam r, ‖R ζ‖ ≤ M) {z : ℂ} (hz : z ∈ closedBall lam r) :
    ‖regPart R lam r z‖ ≤ M + ‖rieszP R lam r‖ / r ∧ ‖rieszP R lam r‖ ≤ r * M := by
  obtain ⟨hDC, hsplit, -⟩ := regPart_spec H hU hRd hcpt hr hS hrank hdisc
  have hdec : ∀ ζ ∈ sphere lam r, regPart R lam r ζ = R ζ - (ζ - lam)⁻¹ • rieszP R lam r := by
    intro ζ hζ
    have hζr : dist ζ lam = r := mem_sphere.mp hζ
    have hζl : ζ ≠ lam := by rintro rfl; rw [dist_self] at hζr; linarith
    exact hsplit ζ hζr.le hζl
  exact ⟨reduced_max hr hDC hdec hM hz, reduced_residue hr.le rfl (fun ζ hζ => by
    simp only [one_smul]; exact hM ζ hζ)⟩

end Laurent

end ThermoBlowup
