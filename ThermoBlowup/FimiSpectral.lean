/-
Copyright (c) 2026. All rights reserved.

# Spectral data of the frozen augmented operator: operator part (Lemma `fimiv7:spectral`)

`T` is an operator with domain `D` in a complex Banach space `E` and with a compact resolvent `R` on
the set `nonEig T` of the points that are not eigenvalues; `Π` is its Riesz projection for a circle
`C(0, r₀)`, `𝒜 = T(I − Π) − aΠ` (`artificialLin`) and
`B(W, k) = (𝒜(W + kF) − (PℓW)F, PℓW)` (`frozenBComplex`, `fimiv7:Bs`), `ℓF = 1`.

* `row_rieszP_in`, `row_rieszP_out`: Riesz projections on left eigenrows;
* `rieszP_eq_sum_of_simple`, `finrank_rieszP_of_simple`, `rieszP_eq_of_simple`: the Riesz projection
  of a disc with finitely many simple eigenvalues is `Σ_iΨ_i(·)Φ_i`, of rank the number of them;
* `only_of_rank_one`, `exists_row_of_rank_one`: the eigenrow of a rank-one Riesz projection;
* `not_mem_nonEig_art`: `σ(𝒜) = (σ(T) ∖ disc) ∪ {−a}`; `not_mem_nonEig_aug`:
  `σ(B) = σ(𝒜) ∪ {−P}` (for operators with compact resolvent the spectrum is the set of
  eigenvalues, the complement of `nonEig`);
* `aug_eigen`, `aug_neg_P`, `aug_row`, `aug_geo`: eigenvectors and eigenrows of `B`;
* `FrozenSpectralData`: the list of assertions of Lemma `fimiv7:spectral`, and
  `frozenSpectralData_of`: they hold for `T` with the five-eigenvalue spectrum of
  Theorem `frozenallv4:five`.

The constructed family is treated in `FimiSpectralFamily.lean`.
-/
import ThermoBlowup.SemigroupAug
import ThermoBlowup.RieszLaurent
import ThermoBlowup.DynStmt2

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real

namespace ThermoBlowup.FimiSpec

open ThermoBlowup.Sectorial ThermoBlowup.SemigroupReal ThermoBlowup.Dyn

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}

/-! ### Left eigenrows and contour integrals -/

omit [CompleteSpace E] in
/-- A left eigenrow of `T` is an eigenrow of the resolvent: `(z − λ)ψ(R(z)g) = ψ(g)`. -/
lemma row_resolvent (H : IsResolventOn T U R) {ψ : E →L[ℂ] ℂ} {lam : ℂ}
    (hψ : ∀ u : D, ψ (T u) = lam * ψ u) {z : ℂ} (hz : z ∈ U) (g : E) :
    (z - lam) * ψ (R z g) = ψ g := by
  have h1 := H.right z hz g
  have h2 := congrArg ψ h1
  rw [map_sub, map_smul, smul_eq_mul, hψ] at h2
  linear_combination h2

/-- **The Riesz projection on a left eigenrow**: `ψΠ = ψ` if the eigenvalue lies inside the
circle. -/
theorem row_rieszP_in (H : IsResolventOn T U R) {ψ : E →L[ℂ] ℂ} {lam c : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hS : sphere c r ⊆ U) (hRc : ContinuousOn R (sphere c r))
    (hψ : ∀ u : D, ψ (T u) = lam * ψ u) (hlam : dist lam c < r) (g : E) :
    ψ (rieszP R c r g) = ψ g := by
  have hi := cInt_integrable (R := R) (φ := fun _ => (1 : ℂ)) hr hRc continuousOn_const
  have hpt : ∀ z ∈ sphere c r, ψ ((1 : ℂ) • R z g) = (z - lam)⁻¹ * ψ g := by
    intro z hz
    have hne : z - lam ≠ 0 := by
      rw [sub_ne_zero]; rintro rfl; rw [mem_sphere] at hz; linarith
    rw [one_smul, ← row_resolvent H hψ (hS hz) g, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  have hi2 : CircleIntegrable (fun z => (1 : ℂ) • R z g) c r := by
    have hc : ContinuousOn (fun z => (1 : ℂ) • R z g) (sphere c r) :=
      continuousOn_const.smul (hRc.clm_apply continuousOn_const)
    exact hc.circleIntegrable hr
  unfold rieszP
  rw [smul_apply, map_smul, cInt_apply hi, ← clm_circleIntegral ψ hi2,
    circleIntegral.integral_congr hr hpt]
  have h3 : (∮ z in C(c, r), (z - lam)⁻¹ * ψ g) = (∮ z in C(c, r), (z - lam)⁻¹) * ψ g := by
    have := circleIntegral.integral_smul_const (fun z => (z - lam)⁻¹) (ψ g) c r
    simpa only [smul_eq_mul] using this
  rw [h3, circleIntegral_sub_inv_in hlam, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ two_pi_I_ne, one_mul]

/-- **The Riesz projection on a left eigenrow**: `ψΠ = 0` if the eigenvalue lies outside the
closed disc. -/
theorem row_rieszP_out (H : IsResolventOn T U R) {ψ : E →L[ℂ] ℂ} {lam c : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hS : sphere c r ⊆ U) (hRc : ContinuousOn R (sphere c r))
    (hψ : ∀ u : D, ψ (T u) = lam * ψ u) (hlam : r < dist lam c) (g : E) :
    ψ (rieszP R c r g) = 0 := by
  have hi := cInt_integrable (R := R) (φ := fun _ => (1 : ℂ)) hr hRc continuousOn_const
  have hpt : ∀ z ∈ sphere c r, ψ ((1 : ℂ) • R z g) = (z - lam)⁻¹ * ψ g := by
    intro z hz
    have hne : z - lam ≠ 0 := by
      rw [sub_ne_zero]; rintro rfl; rw [mem_sphere] at hz; linarith
    rw [one_smul, ← row_resolvent H hψ (hS hz) g, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  have hi2 : CircleIntegrable (fun z => (1 : ℂ) • R z g) c r := by
    have hc : ContinuousOn (fun z => (1 : ℂ) • R z g) (sphere c r) :=
      continuousOn_const.smul (hRc.clm_apply continuousOn_const)
    exact hc.circleIntegrable hr
  unfold rieszP
  rw [smul_apply, map_smul, cInt_apply hi, ← clm_circleIntegral ψ hi2,
    circleIntegral.integral_congr hr hpt]
  have h3 : (∮ z in C(c, r), (z - lam)⁻¹ * ψ g) = (∮ z in C(c, r), (z - lam)⁻¹) * ψ g := by
    have := circleIntegral.integral_smul_const (fun z => (z - lam)⁻¹) (ψ g) c r
    simpa only [smul_eq_mul] using this
  rw [h3, circleIntegral_sub_inv_out hr hlam, zero_mul, smul_zero]

/-! ### Simple eigenvalues: Riesz projections, columns and rows -/

omit [CompleteSpace E] in
/-- Rows and columns for different eigenvalues are biorthogonal. -/
lemma row_column_eq_zero {Ψ : E →L[ℂ] ℂ} {lam μ : ℂ} (hΨ : ∀ u : D, Ψ (T u) = lam * Ψ u)
    {Φ : D} (hΦ : T Φ = μ • (Φ : E)) (hne : lam ≠ μ) : Ψ Φ = 0 := by
  have h1 := hΨ Φ
  rw [hΦ, map_smul, smul_eq_mul] at h1
  have h2 : (lam - μ) * Ψ Φ = 0 := by linear_combination -h1
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd (sub_eq_zero.mp h) hne
  · exact h

/-- **The Riesz projection of a disc with finitely many simple eigenvalues**: if the eigenvalues in
the disc are `λ_i`, `i ∈ s`, the eigenvectors for `λ_i` are the multiples of `Φ_i`, and `Ψ_i` is a
left eigenrow for `λ_i` with `Ψ_i(Φ_i) = 1`, then `Π = Σ_iΨ_i(·)Φ_i`. -/
theorem rieszP_eq_sum_of_simple (H : IsResolventOn T U R) (hU : IsOpen U)
    (hRd : DifferentiableOn ℂ R U) (hcpt : ∀ z, IsCompactOperator (R z)) {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hS : sphere c r ⊆ U) {ι : Type*} (s : Finset ι) {lam : ι → ℂ}
    (hinj : ∀ i ∈ s, ∀ j ∈ s, lam i = lam j → i = j) (hlam : ∀ i ∈ s, dist (lam i) c < r)
    (honly : ∀ (u : D) (μ : ℂ), (u : E) ≠ 0 → T u = μ • (u : E) → dist μ c < r →
      ∃ i ∈ s, μ = lam i)
    {Φ : ι → D} (hΦ : ∀ i ∈ s, T (Φ i) = lam i • (Φ i : E))
    (hgeo : ∀ i ∈ s, ∀ u : D, T u = lam i • (u : E) → ∃ t : ℂ, (u : E) = t • (Φ i : E))
    {Ψ : ι → E →L[ℂ] ℂ} (hΨ : ∀ i ∈ s, ∀ u : D, Ψ i (T u) = lam i * Ψ i u)
    (hbi : ∀ i ∈ s, Ψ i (Φ i) = 1) (g : E) :
    rieszP R c r g = ∑ i ∈ s, Ψ i g • (Φ i : E) := by
  classical
  have hRc := hRd.continuousOn.mono hS
  obtain ⟨hid, hfinP, -, hm, hcomm, hin, -⟩ := riesz_package H hU hRd hcpt hr hS
  have hΦfix : ∀ i ∈ s, rieszP R c r (Φ i) = Φ i := fun i hi =>
    hin (Φ i) (lam i) (hΦ i hi) (hlam i hi)
  have hΨfix : ∀ i ∈ s, ∀ g, Ψ i (rieszP R c r g) = Ψ i g := fun i hi =>
    row_rieszP_in H hr.le hS hRc (hΨ i hi) (hlam i hi)
  -- the finite sum
  obtain ⟨S, hS'⟩ : ∃ S : E →L[ℂ] E, S = ∑ i ∈ s, (Ψ i).smulRight (Φ i : E) := ⟨_, rfl⟩
  have hSa : ∀ g, S g = ∑ i ∈ s, Ψ i g • (Φ i : E) := fun g => by
    rw [hS', sum_apply]; rfl
  have hΨS : ∀ i ∈ s, ∀ g, Ψ i (S g) = Ψ i g := by
    intro i hi g
    rw [hSa, map_sum, Finset.sum_eq_single i]
    · rw [map_smul, hbi i hi, smul_eq_mul, mul_one]
    · intro j hj hji
      rw [map_smul, row_column_eq_zero (hΨ i hi) (hΦ j hj)
        (fun h => hji (hinj i hi j hj h).symm), smul_zero]
    · exact fun h => absurd hi h
  have hPS : ∀ g, rieszP R c r (S g) = S g := by
    intro g
    rw [hSa, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_smul, hΦfix i hi]
  -- the difference is an idempotent commuting with `T`
  obtain ⟨Q, hQ⟩ : ∃ Q : E →L[ℂ] E, Q = rieszP R c r - S := ⟨_, rfl⟩
  have hQa : ∀ g, Q g = rieszP R c r g - S g := fun g => by rw [hQ]; rfl
  have hΨQ : ∀ i ∈ s, ∀ g, Ψ i (Q g) = 0 := fun i hi g => by
    rw [hQa, map_sub, hΨfix i hi, hΨS i hi, sub_self]
  have hPQ : ∀ g, rieszP R c r (Q g) = Q g := fun g => by
    rw [hQa, map_sub, hPS, ← mul_apply_eq_comp, hid]
  have hSQ : ∀ g, S (Q g) = 0 := fun g => by
    rw [hSa]
    exact Finset.sum_eq_zero fun i hi => by rw [hΨQ i hi, zero_smul]
  have hQQ : Q * Q = Q := by
    ext1 g
    rw [mul_apply_eq_comp, hQa (Q g), hSQ, sub_zero, hPQ]
  have hSm : ∀ g, S g ∈ D := fun g => by
    rw [hSa]; exact D.sum_mem fun i _ => D.smul_mem _ (Φ i).2
  have hQm : ∀ g, Q g ∈ D := fun g => by
    rw [hQa]; exact D.sub_mem (hm g) (hSm g)
  have hQfin : FiniteDimensional ℂ (LinearMap.range (Q : E →ₗ[ℂ] E)) := by
    have hle : LinearMap.range (Q : E →ₗ[ℂ] E) ≤ LinearMap.range (rieszP R c r : E →ₗ[ℂ] E) := by
      rintro x ⟨g, rfl⟩
      exact ⟨Q g, hPQ g⟩
    have := hfinP
    exact Submodule.finiteDimensional_of_le hle
  have hST : ∀ u : D, T ⟨S u, hSm u⟩ = S (T u) := by
    intro u
    have e : (⟨S u, hSm u⟩ : D) = ∑ i ∈ s, Ψ i u • Φ i := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      exact hSa u
    rw [e, map_sum, hSa]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_smul, hΦ i hi, hΨ i hi, smul_smul, mul_comm (lam i)]
  have hQcomm : ∀ u : D, T ⟨Q u, hQm u⟩ = Q (T u) := by
    intro u
    obtain ⟨h1, h2⟩ := hcomm u
    have e : (⟨Q u, hQm u⟩ : D) = ⟨rieszP R c r u, h1⟩ - ⟨S u, hSm u⟩ := Subtype.ext (hQa u)
    rw [e, map_sub, h2, hST, hQa]
  have hQ0 : Q = 0 := by
    by_contra hne
    obtain ⟨u, μ, hu0, hQu, hTu⟩ := exists_eigen_of_idem hQQ hQfin hQm hQcomm hne
    have hPu : rieszP R c r u = u := by rw [← hQu]; exact hPQ u
    have hμ : dist μ c < r := (rieszP_eigen_iff H hr.le hS hRc u hu0 hTu).1.mpr hPu
    obtain ⟨i, hi, hμl⟩ := honly u μ hu0 hTu hμ
    rw [hμl] at hTu
    obtain ⟨t, ht⟩ := hgeo i hi u hTu
    have h1 : Ψ i u = 0 := by rw [← hQu]; exact hΨQ i hi u
    rw [ht, map_smul, hbi i hi, smul_eq_mul, mul_one] at h1
    rw [h1, zero_smul] at ht
    exact hu0 ht
  have h1 := hQa g
  rw [hQ0, zero_apply] at h1
  rw [← hSa]
  exact sub_eq_zero.mp h1.symm

/-- **The rank of such a projection is the number of eigenvalues in the disc.** -/
theorem finrank_rieszP_of_simple (H : IsResolventOn T U R) (hU : IsOpen U)
    (hRd : DifferentiableOn ℂ R U) (hcpt : ∀ z, IsCompactOperator (R z)) {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hS : sphere c r ⊆ U) {ι : Type*} (s : Finset ι) {lam : ι → ℂ}
    (hinj : ∀ i ∈ s, ∀ j ∈ s, lam i = lam j → i = j) (hlam : ∀ i ∈ s, dist (lam i) c < r)
    (honly : ∀ (u : D) (μ : ℂ), (u : E) ≠ 0 → T u = μ • (u : E) → dist μ c < r →
      ∃ i ∈ s, μ = lam i)
    {Φ : ι → D} (hΦ : ∀ i ∈ s, T (Φ i) = lam i • (Φ i : E))
    (hgeo : ∀ i ∈ s, ∀ u : D, T u = lam i • (u : E) → ∃ t : ℂ, (u : E) = t • (Φ i : E))
    {Ψ : ι → E →L[ℂ] ℂ} (hΨ : ∀ i ∈ s, ∀ u : D, Ψ i (T u) = lam i * Ψ i u)
    (hbi : ∀ i ∈ s, Ψ i (Φ i) = 1) :
    Module.finrank ℂ (LinearMap.range (rieszP R c r : E →ₗ[ℂ] E)) = s.card := by
  classical
  have hsum := rieszP_eq_sum_of_simple H hU hRd hcpt hr hS s hinj hlam honly hΦ hgeo hΨ hbi
  have hRc := hRd.continuousOn.mono hS
  obtain ⟨hid, -, -, -, -, hin, -⟩ := riesz_package H hU hRd hcpt hr hS
  let L : LinearMap.range (rieszP R c r : E →ₗ[ℂ] E) →ₗ[ℂ] (s → ℂ) :=
    LinearMap.pi fun i => ((Ψ i : E →L[ℂ] ℂ) : E →ₗ[ℂ] ℂ).comp
      (LinearMap.range (rieszP R c r : E →ₗ[ℂ] E)).subtype
  have hLa : ∀ x i, L x i = Ψ (i : ι) (x : E) := fun x i => rfl
  have hinjL : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, g, rfl⟩ hx
    apply Subtype.ext
    have h1 : rieszP R c r (rieszP R c r g) = rieszP R c r g := by
      rw [← mul_apply_eq_comp, hid]
    show rieszP R c r g = 0
    rw [← h1, hsum]
    refine Finset.sum_eq_zero fun i hi => ?_
    have h2 : Ψ i (rieszP R c r g) = 0 := by
      have := congrFun hx ⟨i, hi⟩
      rw [hLa] at this
      exact this
    rw [h2, zero_smul]
  have hsurjL : Function.Surjective L := by
    intro v
    refine ⟨∑ i : s, v i • ⟨(Φ i : E), ⟨(Φ i : E), hin (Φ i) (lam i) (hΦ i i.2)
      (hlam i i.2)⟩⟩, ?_⟩
    funext j
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single j]
    · rw [map_smul, Pi.smul_apply, hLa]
      show v j • Ψ j (Φ j) = v j
      rw [hbi j j.2, smul_eq_mul, mul_one]
    · intro i _ hij
      rw [map_smul, Pi.smul_apply, hLa]
      show v i • Ψ j (Φ i) = 0
      rw [row_column_eq_zero (hΨ j j.2) (hΦ i i.2)
        (fun h => hij (Subtype.ext (hinj j j.2 i i.2 h).symm)), smul_zero]
    · exact fun h => absurd (Finset.mem_univ j) h
  rw [(LinearEquiv.ofBijective L ⟨hinjL, hsurjL⟩).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe]

/-- **The Riesz projection at one simple eigenvalue**: `Π = Ψ(·)Φ`. -/
theorem rieszP_eq_of_simple (H : IsResolventOn T U R) (hU : IsOpen U)
    (hRd : DifferentiableOn ℂ R U) (hcpt : ∀ z, IsCompactOperator (R z)) {lam c : ℂ} {r : ℝ}
    (hr : 0 < r) (hS : sphere c r ⊆ U) (hlam : dist lam c < r)
    (honly : ∀ (u : D) (μ : ℂ), (u : E) ≠ 0 → T u = μ • (u : E) → dist μ c < r → μ = lam)
    {Φ : D} (hΦ : T Φ = lam • (Φ : E))
    (hgeo : ∀ u : D, T u = lam • (u : E) → ∃ t : ℂ, (u : E) = t • (Φ : E))
    {Ψ : E →L[ℂ] ℂ} (hΨ : ∀ u : D, Ψ (T u) = lam * Ψ u) (hbi : Ψ Φ = 1) (g : E) :
    rieszP R c r g = Ψ g • (Φ : E) := by
  have h := rieszP_eq_sum_of_simple H hU hRd hcpt hr hS ({()} : Finset Unit)
    (lam := fun _ => lam) (fun _ _ _ _ _ => rfl) (fun _ _ => hlam)
    (fun u μ h1 h2 h3 => ⟨(), Finset.mem_singleton_self _, honly u μ h1 h2 h3⟩)
    (Φ := fun _ => Φ) (fun _ _ => hΦ) (fun _ _ => hgeo) (Ψ := fun _ => Ψ) (fun _ _ => hΨ)
    (fun _ _ => hbi) g
  rw [h, Finset.sum_singleton]

/-- **A rank-one Riesz projection sees one eigenvalue**: if `Π` has rank one and `λ` is an eigenvalue
in the disc, it is the only one there. -/
theorem only_of_rank_one (H : IsResolventOn T U R) (hU : IsOpen U) (hRd : DifferentiableOn ℂ R U)
    (hcpt : ∀ z, IsCompactOperator (R z)) {lam c : ℂ} {r : ℝ} (hr : 0 < r) (hS : sphere c r ⊆ U)
    (hlam : dist lam c < r)
    (hrank : Module.finrank ℂ (LinearMap.range (rieszP R c r : E →ₗ[ℂ] E)) = 1)
    {φ : D} (hφ0 : (φ : E) ≠ 0) (hφ : T φ = lam • (φ : E)) (u : D) (μ : ℂ) (hu0 : (u : E) ≠ 0)
    (hu : T u = μ • (u : E)) (hμ : dist μ c < r) : μ = lam := by
  obtain ⟨-, -, -, -, -, hin, -⟩ := riesz_package H hU hRd hcpt hr hS
  set V := LinearMap.range (rieszP R c r : E →ₗ[ℂ] E)
  have hφV : (φ : E) ∈ V := ⟨φ, hin φ lam hφ hlam⟩
  have huV : (u : E) ∈ V := ⟨u, hin u μ hu hμ⟩
  have hφne : (⟨(φ : E), hφV⟩ : V) ≠ 0 := fun h => hφ0 (congrArg Subtype.val h)
  obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_ne_zero' _ hφne).mp hrank ⟨(u : E), huV⟩
  have hut : (u : E) = t • (φ : E) := (congrArg Subtype.val ht).symm
  have hut' : u = t • φ := Subtype.ext hut
  have h1 : T u = lam • (u : E) := by
    rw [hut', map_smul, hφ, Submodule.coe_smul, smul_comm]
  have h2 : (μ - lam) • (u : E) = 0 := by rw [sub_smul, ← hu, ← h1, sub_self]
  rcases smul_eq_zero.mp h2 with h | h
  · exact sub_eq_zero.mp h
  · exact absurd h hu0

/-- **Column and row of a rank-one Riesz projection**: if `Π` has rank one and `λ` is an eigenvalue
in the disc, then for every eigenvector `φ ≠ 0` there is a unique bounded row `ψ` with
`ψ(φ) = 1`, `ψT = λψ`; it satisfies `Π = ψ(·)φ`, and every eigenvector for `λ` is a multiple
of `φ`. -/
theorem exists_row_of_rank_one (H : IsResolventOn T U R) (hU : IsOpen U)
    (hRd : DifferentiableOn ℂ R U) (hcpt : ∀ z, IsCompactOperator (R z)) {lam c : ℂ} {r : ℝ}
    (hr : 0 < r) (hS : sphere c r ⊆ U) (hlam : dist lam c < r)
    (hrank : Module.finrank ℂ (LinearMap.range (rieszP R c r : E →ₗ[ℂ] E)) = 1)
    {φ : D} (hφ0 : (φ : E) ≠ 0) (hφ : T φ = lam • (φ : E)) :
    ∃ ψ : E →L[ℂ] ℂ, ψ φ = 1 ∧ (∀ u : D, ψ (T u) = lam * ψ u) ∧
      (∀ g, rieszP R c r g = ψ g • (φ : E)) ∧
      (∀ u : D, T u = lam • (u : E) → (u : E) = ψ u • (φ : E)) ∧
      (∀ ψ' : E →L[ℂ] ℂ, ψ' φ = 1 → (∀ u : D, ψ' (T u) = lam * ψ' u) → ψ' = ψ) := by
  have hRc := hRd.continuousOn.mono hS
  have honly := only_of_rank_one H hU hRd hcpt hr hS hlam hrank hφ0 hφ
  obtain ⟨-, -, -, -, -, hin, -⟩ := riesz_package H hU hRd hcpt hr hS
  have hφfix : rieszP R c r φ = φ := hin φ lam hφ hlam
  obtain ⟨f, hf⟩ : ∃ f : E →L[ℂ] ℂ, f φ = 1 := SeparatingDual.exists_eq_one hφ0
  obtain ⟨ψ, hψ⟩ : ∃ ψ : E →L[ℂ] ℂ, ψ = f.comp (rieszP R c r) := ⟨_, rfl⟩
  have hψa : ∀ g, ψ g = f (rieszP R c r g) := fun g => by rw [hψ]; rfl
  have hrange : ∀ g, ∃ t : ℂ, rieszP R c r g = t • (φ : E) := by
    intro g
    set V := LinearMap.range (rieszP R c r : E →ₗ[ℂ] E)
    have hφV : (φ : E) ∈ V := ⟨φ, hφfix⟩
    have hφne : (⟨(φ : E), hφV⟩ : V) ≠ 0 := fun h => hφ0 (congrArg Subtype.val h)
    obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_ne_zero' _ hφne).mp hrank ⟨rieszP R c r g, ⟨g, rfl⟩⟩
    exact ⟨t, (congrArg Subtype.val ht).symm⟩
  have hPi : ∀ g, rieszP R c r g = ψ g • (φ : E) := by
    intro g
    obtain ⟨t, ht⟩ := hrange g
    have h1 : ψ g = t := by rw [hψa, ht, map_smul, hf, smul_eq_mul, mul_one]
    rw [h1, ht]
  have hψφ : ψ φ = 1 := by rw [hψa, hφfix, hf]
  have hψT : ∀ u : D, ψ (T u) = lam * ψ u := by
    intro u
    rw [hψa, rieszP_T_rank_one H hU hRd hcpt hr hS hrank honly u, map_smul, smul_eq_mul, ← hψa]
  refine ⟨ψ, hψφ, hψT, hPi, ?_, ?_⟩
  · intro u hu
    rw [← hPi u]
    exact (hin u lam hu hlam).symm
  · intro ψ' h1 h2
    ext1 g
    rw [← row_rieszP_in H hr.le hS hRc h2 hlam g, hPi g, map_smul, h1, smul_eq_mul, mul_one]

omit [CompleteSpace E] in
/-- Riesz projections only see the resolvent on the circle. -/
lemma rieszP_congr {R R' : ℂ → E →L[ℂ] E} {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ z ∈ sphere c r, R z = R' z) : rieszP R c r = rieszP R' c r := by
  unfold rieszP cInt
  congr 1
  exact circleIntegral.integral_congr hr fun z hz => by rw [h z hz]

/-! ### The artificial operator `𝒜 = 𝓛Q − aΠ` -/

/-- `𝒜u = Tu − TΠu − aΠu`. -/
lemma art_apply (H : IsResolventOn T U R) {c₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    (hS₀ : sphere c₀ r₀ ⊆ U) (hRc₀ : ContinuousOn R (sphere c₀ r₀)) (a : ℂ) (u : D) :
    ∃ h : rieszP R c₀ r₀ u ∈ D, artificialLin T R c₀ r₀ a u =
      T u - T ⟨rieszP R c₀ r₀ u, h⟩ - a • rieszP R c₀ r₀ u := by
  obtain ⟨h1, h2⟩ := rieszP_mem_T H hr₀ hS₀ hRc₀ (u : E)
  refine ⟨h1, ?_⟩
  rw [h2]
  show T u + (artificialPerturb R c₀ r₀ a) u = _
  unfold artificialPerturb
  rw [neg_apply, add_apply, smul_apply, smul_apply]
  abel

/-- Eigenvectors of `𝓛` outside the central disc are eigenvectors of `𝒜`. -/
lemma art_eigen_out (H : IsResolventOn T U R) {c₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    (hS₀ : sphere c₀ r₀ ⊆ U) (hRc₀ : ContinuousOn R (sphere c₀ r₀)) (a : ℂ) {u : D} {lam : ℂ}
    (hu : T u = lam • (u : E)) (hlam : r₀ < dist lam c₀) :
    artificialLin T R c₀ r₀ a u = lam • (u : E) := by
  obtain ⟨h1, h2⟩ := art_apply H hr₀ hS₀ hRc₀ a u
  have h3 : rieszP R c₀ r₀ u = 0 := rieszP_eigen_out H hr₀ hS₀ hRc₀ u hu hlam
  have h4 : (⟨rieszP R c₀ r₀ u, h1⟩ : D) = 0 := Subtype.ext h3
  rw [h2, h4, map_zero, h3, smul_zero, sub_zero, sub_zero, hu]

/-- **The artificial eigenvalue**: `𝒜u = −au` on the central range. -/
lemma art_range (H : IsResolventOn T U R) {c₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    (hS₀ : sphere c₀ r₀ ⊆ U) (hRc₀ : ContinuousOn R (sphere c₀ r₀)) (a : ℂ) {u : D}
    (hu : rieszP R c₀ r₀ u = u) : artificialLin T R c₀ r₀ a u = (-a) • (u : E) := by
  obtain ⟨h1, h2⟩ := art_apply H hr₀ hS₀ hRc₀ a u
  have h4 : (⟨rieszP R c₀ r₀ u, h1⟩ : D) = u := Subtype.ext hu
  rw [h2, h4, hu, sub_self, zero_sub, neg_smul]

/-- `Π𝒜u = −aΠu`. -/
lemma art_riesz (H : IsResolventOn T U R) (hU : IsOpen U) (hRd : DifferentiableOn ℂ R U)
    {c₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hS₀ : sphere c₀ r₀ ⊆ U) (a : ℂ) (u : D) :
    rieszP R c₀ r₀ (artificialLin T R c₀ r₀ a u) = (-a) • rieszP R c₀ r₀ u := by
  have hRc₀ := hRd.continuousOn.mono hS₀
  have hid := rieszP_idem H hU hRd hr₀ hS₀
  have hid' : ∀ g, rieszP R c₀ r₀ (rieszP R c₀ r₀ g) = rieszP R c₀ r₀ g := fun g => by
    rw [← mul_apply_eq_comp, hid]
  obtain ⟨h1, h2⟩ := art_apply H hr₀.le hS₀ hRc₀ a u
  obtain ⟨h3, h4⟩ := rieszP_T_comm H hr₀.le hS₀ hRc₀ u
  rw [h2, h4, map_sub, map_sub, hid', sub_self, zero_sub, map_smul, hid', neg_smul]

/-- An eigenvector of `𝒜` whose eigenvalue is not `−a` is an eigenvector of `𝓛` in `ran Q`, with
eigenvalue outside the central disc. -/
lemma art_eigen_cases (H : IsResolventOn T U R) (hU : IsOpen U) (hRd : DifferentiableOn ℂ R U)
    {c₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hS₀ : sphere c₀ r₀ ⊆ U) {a z : ℂ} {u : D}
    (hu : artificialLin T R c₀ r₀ a u = z • (u : E)) (hza : z ≠ -a) :
    rieszP R c₀ r₀ u = 0 ∧ T u = z • (u : E) ∧ ((u : E) ≠ 0 → r₀ < dist z c₀) := by
  have hRc₀ := hRd.continuousOn.mono hS₀
  have h1 := art_riesz H hU hRd hr₀ hS₀ a u
  rw [hu, map_smul] at h1
  have h2 : (z + a) • rieszP R c₀ r₀ u = 0 := by
    rw [add_smul, h1, neg_smul, neg_add_cancel]
  have h3 : rieszP R c₀ r₀ u = 0 := by
    rcases smul_eq_zero.mp h2 with h | h
    · exact absurd (eq_neg_of_add_eq_zero_left h) hza
    · exact h
  obtain ⟨h4, h5⟩ := art_apply H hr₀.le hS₀ hRc₀ a u
  have h6 : (⟨rieszP R c₀ r₀ u, h4⟩ : D) = 0 := Subtype.ext h3
  rw [h6, map_zero, h3, smul_zero, sub_zero, sub_zero] at h5
  have h7 : T u = z • (u : E) := by rw [← h5, hu]
  exact ⟨h3, h7, fun hu0 => (rieszP_eigen_iff H hr₀.le hS₀ hRc₀ u hu0 h7).2.mpr h3⟩

/-- **`σ(𝒜) = (σ(𝓛) ∖ {|z − c₀| < r₀}) ∪ {−a}`** (the last if `Π ≠ 0`). -/
theorem not_mem_nonEig_art (H : IsResolventOn T U R) (hU : IsOpen U)
    (hRd : DifferentiableOn ℂ R U) {c₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hS₀ : sphere c₀ r₀ ⊆ U)
    (hP0 : rieszP R c₀ r₀ ≠ 0) (a z : ℂ) :
    z ∉ nonEig (artificialLin T R c₀ r₀ a) ↔ (z ∉ nonEig T ∧ r₀ < dist z c₀) ∨ z = -a := by
  have hRc₀ := hRd.continuousOn.mono hS₀
  constructor
  · intro hz
    simp only [nonEig, mem_ofPred_eq, not_forall] at hz
    obtain ⟨u, hu, hu0⟩ := hz
    by_cases hza : z = -a
    · exact Or.inr hza
    · obtain ⟨-, h2, h3⟩ := art_eigen_cases H hU hRd hr₀ hS₀ hu hza
      exact Or.inl ⟨fun h => hu0 (h u h2), h3 hu0⟩
  · rintro (⟨h1, h2⟩ | h1)
    · simp only [nonEig, mem_ofPred_eq, not_forall] at h1
      obtain ⟨u, hu, hu0⟩ := h1
      exact fun h => hu0 (h u (art_eigen_out H hr₀.le hS₀ hRc₀ a hu h2))
    · obtain ⟨g, hg⟩ : ∃ g, rieszP R c₀ r₀ g ≠ 0 := by
        by_contra h
        rw [not_exists] at h
        exact hP0 (ContinuousLinearMap.ext fun g => not_not.mp (h g))
      have hid : rieszP R c₀ r₀ (rieszP R c₀ r₀ g) = rieszP R c₀ r₀ g := by
        rw [← mul_apply_eq_comp, rieszP_idem H hU hRd hr₀ hS₀]
      intro h
      apply hg
      refine h ⟨rieszP R c₀ r₀ g, (rieszP_mem_T H hr₀.le hS₀ hRc₀ g).1⟩ ?_
      rw [h1]
      exact art_range H hr₀.le hS₀ hRc₀ a hid

/-! ### The frozen augmented operator `B(W, k) = (𝒜(W + kF) − (PℓW)F, PℓW)` -/

/-- The augmented column `(φ − kF, k)`. -/
noncomputable def augCol (φ F : D) (k : ℂ) : D.prod (⊤ : Submodule ℂ ℂ) :=
  ⟨((φ : E) - k • (F : E), k), ⟨D.sub_mem φ.2 (D.smul_mem k F.2), Submodule.mem_top⟩⟩

omit [CompleteSpace E] in
lemma augCol_coe (φ F : D) (k : ℂ) :
    ((augCol φ F k : D.prod (⊤ : Submodule ℂ ℂ)) : E × ℂ) = ((φ : E) - k • (F : E), k) := rfl

/-- The augmented row `Ψ(W, k) = ψ(W + kF)`. -/
noncomputable def augRow (ψ : E →L[ℂ] ℂ) (F : E) : E × ℂ →L[ℂ] ℂ :=
  ψ.comp (ContinuousLinearMap.fst ℂ E ℂ) + ψ F • ContinuousLinearMap.snd ℂ E ℂ

omit [CompleteSpace E] in
lemma augRow_apply (ψ : E →L[ℂ] ℂ) (F : E) (x : E × ℂ) :
    augRow ψ F x = ψ x.1 + x.2 * ψ F := by
  show ψ x.1 + ψ F • x.2 = _
  rw [smul_eq_mul, mul_comm]

omit [CompleteSpace E] in
lemma augRow_eq (ψ : E →L[ℂ] ℂ) (F : E) (x : E × ℂ) :
    augRow ψ F x = ψ (x.1 + x.2 • F) := by
  rw [augRow_apply, map_add, map_smul, smul_eq_mul]

/-- The `(R, k)` form of the eigenvector equation of `B`: with `R = W + kF`, `B(W, k) = z(W, k)`
iff `𝒜R = zR` and `Pℓ(W) = zk`. -/
lemma aug_eigen_iff (A : D →ₗ[ℂ] E) (ℓ : E →L[ℂ] ℂ) (F : D) (P z : ℂ)
    (x : D.prod (⊤ : Submodule ℂ ℂ)) :
    frozenBComplex A ℓ F P x = z • (x : E × ℂ) ↔
      A (⟨(x : E × ℂ).1, (Submodule.mem_prod.mp x.2).1⟩ + (x : E × ℂ).2 • F) =
          z • ((x : E × ℂ).1 + (x : E × ℂ).2 • (F : E)) ∧
        P * ℓ (x : E × ℂ).1 = z * (x : E × ℂ).2 := by
  rw [frozenBComplex_apply, Prod.ext_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have h2' : P * ℓ (x : E × ℂ).1 = z * (x : E × ℂ).2 := h2
    refine ⟨?_, h2'⟩
    have h1' : A (⟨(x : E × ℂ).1, (Submodule.mem_prod.mp x.2).1⟩ + (x : E × ℂ).2 • F) -
        (P * ℓ (x : E × ℂ).1) • (F : E) = z • (x : E × ℂ).1 := h1
    rw [h2'] at h1'
    rw [smul_add, smul_smul, ← h1', sub_add_cancel]
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    show A (⟨(x : E × ℂ).1, (Submodule.mem_prod.mp x.2).1⟩ + (x : E × ℂ).2 • F) -
        (P * ℓ (x : E × ℂ).1) • (F : E) = z • (x : E × ℂ).1
    rw [h1, h2, smul_add, smul_smul, add_sub_cancel_right]

/-- **The augmented eigenvector** `Φ = (φ − kF, k)`, `k = Pℓφ/(λ + P)`, and its `k'` component
`Pℓ(φ − kF) = λk`. -/
theorem aug_eigen {A : D →ₗ[ℂ] E} {ℓ : E →L[ℂ] ℂ} {F : D} {P lam : ℂ} (hF : ℓ F = 1) {φ : D}
    (hφ : A φ = lam • (φ : E)) (hP : lam + P ≠ 0) :
    frozenBComplex A ℓ F P (augCol φ F (P * ℓ φ / (lam + P))) =
        lam • ((augCol φ F (P * ℓ φ / (lam + P)) : D.prod (⊤ : Submodule ℂ ℂ)) : E × ℂ) ∧
      P * ℓ ((φ : E) - (P * ℓ φ / (lam + P)) • (F : E)) = lam * (P * ℓ φ / (lam + P)) := by
  have hk : P * ℓ ((φ : E) - (P * ℓ φ / (lam + P)) • (F : E)) = lam * (P * ℓ φ / (lam + P)) := by
    rw [map_sub, map_smul, hF, smul_eq_mul, mul_one]
    field_simp
    ring
  refine ⟨(aug_eigen_iff A ℓ F P lam _).mpr ⟨?_, hk⟩, hk⟩
  have e : (⟨(φ : E) - (P * ℓ φ / (lam + P)) • (F : E),
      (Submodule.mem_prod.mp (augCol φ F (P * ℓ φ / (lam + P))).2).1⟩ : D) +
      (P * ℓ φ / (lam + P)) • F = φ := by
    apply Subtype.ext
    show (φ : E) - (P * ℓ φ / (lam + P)) • (F : E) + (P * ℓ φ / (lam + P)) • (F : E) = φ
    rw [sub_add_cancel]
  show A ((⟨(φ : E) - (P * ℓ φ / (lam + P)) • (F : E),
      (Submodule.mem_prod.mp (augCol φ F (P * ℓ φ / (lam + P))).2).1⟩ : D) +
      (P * ℓ φ / (lam + P)) • F) = lam • ((φ : E) - (P * ℓ φ / (lam + P)) • (F : E) +
        (P * ℓ φ / (lam + P)) • (F : E))
  rw [e, hφ, sub_add_cancel]

/-- **The filter eigenvalue**: `B(−F, 1) = −P(−F, 1)`. -/
theorem aug_neg_P {A : D →ₗ[ℂ] E} {ℓ : E →L[ℂ] ℂ} {F : D} {P : ℂ} (hF : ℓ F = 1) :
    frozenBComplex A ℓ F P (augCol 0 F 1) =
      (-P) • ((augCol 0 F 1 : D.prod (⊤ : Submodule ℂ ℂ)) : E × ℂ) := by
  refine (aug_eigen_iff A ℓ F P (-P) _).mpr ⟨?_, ?_⟩
  · have e : (⟨((0 : D) : E) - (1 : ℂ) • (F : E),
        (Submodule.mem_prod.mp (augCol 0 F 1).2).1⟩ : D) + (1 : ℂ) • F = 0 := by
      apply Subtype.ext
      show ((0 : D) : E) - (1 : ℂ) • (F : E) + (1 : ℂ) • (F : E) = 0
      rw [sub_add_cancel]; rfl
    show A ((⟨((0 : D) : E) - (1 : ℂ) • (F : E),
        (Submodule.mem_prod.mp (augCol 0 F 1).2).1⟩ : D) + (1 : ℂ) • F) =
      (-P) • (((0 : D) : E) - (1 : ℂ) • (F : E) + (1 : ℂ) • (F : E))
    rw [e, map_zero, sub_add_cancel]
    simp
  · show P * ℓ (((0 : D) : E) - (1 : ℂ) • (F : E)) = -P * 1
    rw [map_sub, map_smul, hF]
    simp

/-- **`σ(B) = σ(𝒜) ∪ {−P}`.** -/
theorem not_mem_nonEig_aug {A : D →ₗ[ℂ] E} {ℓ : E →L[ℂ] ℂ} {F : D} {P : ℂ} (hF : ℓ F = 1)
    (z : ℂ) : z ∉ nonEig (frozenBComplex A ℓ F P) ↔ z ∉ nonEig A ∨ z = -P := by
  constructor
  · intro hz
    simp only [nonEig, mem_ofPred_eq, not_forall] at hz
    obtain ⟨x, hx, hx0⟩ := hz
    obtain ⟨h1, h2⟩ := (aug_eigen_iff A ℓ F P z x).mp hx
    by_cases hR : (x : E × ℂ).1 + (x : E × ℂ).2 • (F : E) = 0
    · right
      have h3 : (x : E × ℂ).1 = -((x : E × ℂ).2 • (F : E)) := eq_neg_of_add_eq_zero_left hR
      have h4 : (z + P) * (x : E × ℂ).2 = 0 := by
        rw [h3, map_neg, map_smul, hF, smul_eq_mul, mul_one] at h2
        linear_combination -h2
      rcases mul_eq_zero.mp h4 with h | h
      · exact eq_neg_of_add_eq_zero_left h
      · exfalso
        apply hx0
        refine Prod.ext ?_ h
        rw [h3, h, zero_smul, neg_zero]; rfl
    · left
      intro h
      exact hR (h _ h1)
  · rintro (h | h)
    · by_cases hzP : z = -P
      · intro h'
        have := h' _ (by rw [hzP]; exact aug_neg_P (A := A) hF)
        exact one_ne_zero (congrArg Prod.snd this)
      · simp only [nonEig, mem_ofPred_eq, not_forall] at h
        obtain ⟨u, hu, hu0⟩ := h
        have hP : z + P ≠ 0 := fun h' => hzP (eq_neg_of_add_eq_zero_left h')
        intro h'
        have h1 := h' _ (aug_eigen hF hu hP).1
        rw [augCol_coe] at h1
        have h2 : P * ℓ u / (z + P) = 0 := congrArg Prod.snd h1
        have h3 : (u : E) - (P * ℓ u / (z + P)) • (F : E) = 0 := congrArg Prod.fst h1
        rw [h2, zero_smul, sub_zero] at h3
        exact hu0 h3
    · intro h'
      have := h' _ (by rw [h]; exact aug_neg_P (A := A) hF)
      exact one_ne_zero (congrArg Prod.snd this)

/-- **The augmented left eigenrow**: if `ψ𝒜 = λψ`, then `Ψ(Bx) = λΨ(x)`,
`Ψ(W, k) = ψ(W + kF)`. -/
theorem aug_row {A : D →ₗ[ℂ] E} (ℓ : E →L[ℂ] ℂ) (F : D) (P : ℂ) {ψ : E →L[ℂ] ℂ} {lam : ℂ}
    (hψ : ∀ u : D, ψ (A u) = lam * ψ u) (x : D.prod (⊤ : Submodule ℂ ℂ)) :
    augRow ψ (F : E) (frozenBComplex A ℓ F P x) = lam * augRow ψ (F : E) x := by
  rw [frozenBComplex_apply, augRow_eq, augRow_eq]
  show ψ (A (⟨(x : E × ℂ).1, (Submodule.mem_prod.mp x.2).1⟩ + (x : E × ℂ).2 • F) -
      (P * ℓ (x : E × ℂ).1) • (F : E) + (P * ℓ (x : E × ℂ).1) • (F : E)) = _
  rw [sub_add_cancel, hψ]
  rfl

omit [CompleteSpace E] in
/-- `Ψ_i(Φ_j) = ψ_i(φ_j)`. -/
lemma augRow_augCol (ψ : E →L[ℂ] ℂ) (φ F : D) (k : ℂ) :
    augRow ψ (F : E) ((augCol φ F k : D.prod (⊤ : Submodule ℂ ℂ)) : E × ℂ) = ψ φ := by
  rw [augRow_eq, augCol_coe]
  show ψ ((φ : E) - k • (F : E) + k • (F : E)) = ψ φ
  rw [sub_add_cancel]

/-- A left eigenrow of `𝓛` whose eigenvalue lies outside the central disc is a left eigenrow of
`𝒜`. -/
lemma art_row (H : IsResolventOn T U R) {c₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    (hS₀ : sphere c₀ r₀ ⊆ U) (hRc₀ : ContinuousOn R (sphere c₀ r₀)) (a : ℂ) {ψ : E →L[ℂ] ℂ}
    {lam : ℂ} (hψ : ∀ u : D, ψ (T u) = lam * ψ u) (hlam : r₀ < dist lam c₀) (u : D) :
    ψ (artificialLin T R c₀ r₀ a u) = lam * ψ u := by
  obtain ⟨h1, h2⟩ := art_apply H hr₀ hS₀ hRc₀ a u
  have h3 : ∀ g, ψ (rieszP R c₀ r₀ g) = 0 := row_rieszP_out H hr₀ hS₀ hRc₀ hψ hlam
  rw [h2, map_sub, map_sub, map_smul, hψ, hψ, h3, mul_zero, sub_zero, smul_zero, sub_zero]

/-- **Geometric simplicity for `B`**: if the eigenvectors of `𝓛` for `λ ≠ −a` are the multiples of
`φ`, those of `B` are the multiples of `(φ − kF, k)`, `k = Pℓφ/(λ + P)`. -/
theorem aug_geo (H : IsResolventOn T U R) (hU : IsOpen U) (hRd : DifferentiableOn ℂ R U)
    {c₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hS₀ : sphere c₀ r₀ ⊆ U) {ℓ : E →L[ℂ] ℂ} {F : D}
    (hF : ℓ F = 1) {lam P a : ℂ} (hla : lam ≠ -a) (hP : lam + P ≠ 0) {φ : D}
    (hgeo : ∀ u : D, T u = lam • (u : E) → ∃ t : ℂ, (u : E) = t • (φ : E))
    (x : D.prod (⊤ : Submodule ℂ ℂ))
    (hx : frozenBComplex (artificialLin T R c₀ r₀ a) ℓ F P x = lam • (x : E × ℂ)) :
    ∃ t : ℂ, (x : E × ℂ) =
      t • ((augCol φ F (P * ℓ φ / (lam + P)) : D.prod (⊤ : Submodule ℂ ℂ)) : E × ℂ) := by
  obtain ⟨h1, h2⟩ := (aug_eigen_iff _ ℓ F P lam x).mp hx
  obtain ⟨-, h3, -⟩ := art_eigen_cases H hU hRd hr₀ hS₀ (a := a) (z := lam) h1 hla
  obtain ⟨t, ht⟩ := hgeo _ h3
  have ht' : (x : E × ℂ).1 + (x : E × ℂ).2 • (F : E) = t • (φ : E) := ht
  have hW : (x : E × ℂ).1 = t • (φ : E) - (x : E × ℂ).2 • (F : E) := eq_sub_of_add_eq ht'
  have hk : (x : E × ℂ).2 = t * (P * ℓ φ / (lam + P)) := by
    rw [hW, map_sub, map_smul, map_smul, hF, smul_eq_mul, smul_eq_mul, mul_one] at h2
    field_simp
    linear_combination -h2
  refine ⟨t, Prod.ext ?_ hk⟩
  show (x : E × ℂ).1 = t • ((φ : E) - (P * ℓ φ / (lam + P)) • (F : E))
  rw [hW, hk, smul_sub, smul_smul]

/-! ### The spectral data of `B` -/

/-- Normalized eigenpairs `(φ_i, ψ_i)` for the five eigenvalues `λ_s, λ_amp, λ_1, λ_2, λ_f`:
`Tφ_i = λ_iφ_i`, `ψ_iT = λ_iψ_i`, `ψ_i(φ_i) = 1`. -/
structure IsModeSystem (T : D →ₗ[ℂ] E) (lam : ModeIdx → ℝ) (φ : ModeIdx → D)
    (ψ : ModeIdx → E →L[ℂ] ℂ) : Prop where
  eig : ∀ i, T (φ i) = (lam i : ℂ) • (φ i : E)
  row : ∀ i (u : D), ψ i (T u) = (lam i : ℂ) * ψ i u
  norm : ∀ i, ψ i (φ i) = 1

/-- `k_j = Pℓφ_j/(λ_j + P)`. -/
noncomputable def modeK (ℓ : E →L[ℂ] ℂ) (P : ℝ) (lam : ModeIdx → ℝ) (φ : ModeIdx → D)
    (j : ModeIdx) : ℂ := (P : ℂ) * ℓ (φ j) / ((lam j : ℂ) + (P : ℂ))

/-- **The assertions of Lemma `fimiv7:spectral`** for the frozen augmented operator
`B(W, k) = (𝒜(W + kF) − (PℓW)F, PℓW)`, `𝒜 = 𝓛(I − Π) − aΠ`, with `Π` the Riesz projection of `𝓛` for
the circle `C(0, r₀)`, `RB` the resolvent of `B`, `λ_i` the five eigenvalues of `𝓛`, and `(φ_i, ψ_i)`
normalized eigenpairs. -/
structure FrozenSpectralData (T : D →ₗ[ℂ] E) (R : ℂ → E →L[ℂ] E) (r₀ a P : ℝ) (ℓ : E →L[ℂ] ℂ)
    (F : D) (RB : ℂ → E × ℂ →L[ℂ] E × ℂ) (lam : ModeIdx → ℝ) (φ : ModeIdx → D)
    (ψ : ModeIdx → E →L[ℂ] ℂ) : Prop where
  /-- `σ(𝒜) = (σ(𝓛) ∖ {λ_s, λ_amp}) ∪ {−a}`. -/
  spec_art : ∀ z : ℂ, z ∉ nonEig (artificialLin T R 0 r₀ (a : ℂ)) ↔
    (z ∉ nonEig T ∧ z ≠ (lam .weak : ℂ) ∧ z ≠ (lam .amp : ℂ)) ∨ z = -(a : ℂ)
  /-- `σ(B) = σ(𝒜) ∪ {−P}`. -/
  spec_aug : ∀ z : ℂ, z ∉ nonEig (frozenBComplex (artificialLin T R 0 r₀ (a : ℂ)) ℓ F (P : ℂ)) ↔
    z ∉ nonEig (artificialLin T R 0 r₀ (a : ℂ)) ∨ z = -(P : ℂ)
  /-- In `Re z ≥ −a/32` the spectrum of `B` is `{λ_1, λ_2, λ_f}`; so the rest of the spectrum,
  including `−a` and `−P`, lies in `Re z < −a/32`. -/
  spec_right : ∀ z : ℂ, -(a / 32) ≤ z.re →
    (z ∉ nonEig (frozenBComplex (artificialLin T R 0 r₀ (a : ℂ)) ℓ F (P : ℂ)) ↔
      ∃ j ∈ unstableModes, z = (lam j : ℂ))
  /-- The central range: `Π = φ_sψ_s + φ_ampψ_amp`, of dimension two. -/
  central : ∀ g, rieszP R 0 r₀ g = ∑ i ∈ centralModes, ψ i g • (φ i : E)
  central_rank : Module.finrank ℂ (LinearMap.range (rieszP R 0 r₀ : E →ₗ[ℂ] E)) = 2
  /-- The artificial eigenvalue `−a` acts on the whole central range. -/
  central_art : ∀ u : D, rieszP R 0 r₀ u = u →
    artificialLin T R 0 r₀ (a : ℂ) u = (-(a : ℂ)) • (u : E)
  /-- `BΦ_j = λ_jΦ_j`, `Φ_j = (φ_j − k_jF, k_j)`, `k_j = Pℓφ_j/(λ_j + P)`. -/
  eigvec : ∀ j ∈ unstableModes,
    frozenBComplex (artificialLin T R 0 r₀ (a : ℂ)) ℓ F (P : ℂ)
        (augCol (φ j) F (modeK ℓ P lam φ j)) =
      (lam j : ℂ) • ((φ j : E) - modeK ℓ P lam φ j • (F : E), modeK ℓ P lam φ j)
  /-- `Ψ_jB = λ_jΨ_j`, `Ψ_j(W, k) = ψ_j(W + kF)`. -/
  eigrow : ∀ j ∈ unstableModes, ∀ x : D.prod (⊤ : Submodule ℂ ℂ),
    augRow (ψ j) (F : E) (frozenBComplex (artificialLin T R 0 r₀ (a : ℂ)) ℓ F (P : ℂ) x) =
      (lam j : ℂ) * augRow (ψ j) (F : E) (x : E × ℂ)
  /-- `Ψ_iΦ_j = δ_ij`; in particular `Ψ_jΦ_j = 1`. -/
  biorth : ∀ i ∈ unstableModes, ∀ j ∈ unstableModes,
    augRow (ψ i) (F : E) ((φ j : E) - modeK ℓ P lam φ j • (F : E), modeK ℓ P lam φ j) =
      if i = j then 1 else 0
  /-- The three eigenvalues are algebraically simple for `B`: the Riesz projection of every small
  circle about `λ_j` is `Φ_jΨ_j`. -/
  simple : ∀ j ∈ unstableModes, ∃ r > 0, ∀ r', 0 < r' → r' ≤ r →
    sphere (lam j : ℂ) r' ⊆ nonEig (frozenBComplex (artificialLin T R 0 r₀ (a : ℂ)) ℓ F (P : ℂ)) ∧
    ∀ x, rieszP RB (lam j : ℂ) r' x = augRow (ψ j) (F : E) x •
      ((φ j : E) - modeK ℓ P lam φ j • (F : E), modeK ℓ P lam φ j)
  /-- **The unstable projection** `P⁺ = Σ_jΦ_jΨ_j`: the disc `|z − λ_f| < λ_f` lies in `Re z > 0`,
  contains `λ_1, λ_2, λ_f`, and its Riesz projection is `Σ_jΦ_jΨ_j`. -/
  unstable : sphere (lam .fast : ℂ) (lam .fast) ⊆
      nonEig (frozenBComplex (artificialLin T R 0 r₀ (a : ℂ)) ℓ F (P : ℂ)) ∧
    (∀ j ∈ unstableModes, dist (lam j : ℂ) (lam .fast : ℂ) < lam .fast) ∧
    ∀ x, rieszP RB (lam .fast : ℂ) (lam .fast) x =
      ∑ j ∈ unstableModes, augRow (ψ j) (F : E) x •
        ((φ j : E) - modeK ℓ P lam φ j • (F : E), modeK ℓ P lam φ j)
  /-- The eigenvalue `−P` with eigenvector `(−F, 1)`. -/
  filter_eig : ∃ h : (-(F : E), (1 : ℂ)) ∈ D.prod (⊤ : Submodule ℂ ℂ),
    frozenBComplex (artificialLin T R 0 r₀ (a : ℂ)) ℓ F (P : ℂ) ⟨(-(F : E), (1 : ℂ)), h⟩ =
      (-(P : ℂ)) • (-(F : E), (1 : ℂ))
  /-- The eigenvalue `−a` with the eigenvectors `(φ_i − k_iF, k_i)`, `k_i = Pℓφ_i/(P − a)`,
  `i ∈ {s, amp}`. -/
  art_eig : ∀ i ∈ centralModes,
    ((φ i : E) - ((P : ℂ) * ℓ (φ i) / ((P : ℂ) - (a : ℂ))) • (F : E),
        (P : ℂ) * ℓ (φ i) / ((P : ℂ) - (a : ℂ))) ≠ (0 : E × ℂ) ∧
      frozenBComplex (artificialLin T R 0 r₀ (a : ℂ)) ℓ F (P : ℂ)
          (augCol (φ i) F ((P : ℂ) * ℓ (φ i) / ((P : ℂ) - (a : ℂ)))) =
        (-(a : ℂ)) • ((φ i : E) - ((P : ℂ) * ℓ (φ i) / ((P : ℂ) - (a : ℂ))) • (F : E),
          (P : ℂ) * ℓ (φ i) / ((P : ℂ) - (a : ℂ)))
  /-- The coordinates `Ψ_j(W, k) = ψ_j(W) + kψ_j(F)`. -/
  coord_row : ∀ j ∈ unstableModes, ∀ (W : E) (k : ℂ),
    augRow (ψ j) (F : E) (W, k) = ψ j W + k * ψ j F
  /-- The coordinates `Φ_j = (χ_j + (λ_j/(λ_j + P))(ℓφ_j)F, k_j)`, `χ_j = φ_j − (ℓφ_j)F`. -/
  coord_col : ∀ j ∈ unstableModes, (φ j : E) - modeK ℓ P lam φ j • (F : E) =
    ((φ j : E) - ℓ (φ j) • (F : E)) +
      ((lam j : ℂ) / ((lam j : ℂ) + (P : ℂ)) * ℓ (φ j)) • (F : E)
  /-- The `k'` component of `Φ_j` is `λ_jk_j`. -/
  coord_k' : ∀ j ∈ unstableModes,
    (P : ℂ) * ℓ ((φ j : E) - modeK ℓ P lam φ j • (F : E)) = (lam j : ℂ) * modeK ℓ P lam φ j

lemma mode_cases (i : ModeIdx) : i ∈ centralModes ∨ i ∈ unstableModes := by
  cases i <;> simp [centralModes, unstableModes]

/-- **Lemma `fimiv7:spectral`, abstract form**: the spectral data of `B` for an operator `𝓛` with
compact resolvent whose spectrum in `Re z ≥ −a/32` is `λ_s < 0 < λ_amp < λ_1 < λ_2 < λ_f`, all
geometrically simple with biorthogonal rows, for `ℓF = 1` and `P > a`. -/
theorem frozenSpectralData_of {R : ℂ → E →L[ℂ] E} (H : IsResolventOn T (nonEig T) R)
    (hU : IsOpen (nonEig T)) (hRd : DifferentiableOn ℂ R (nonEig T))
    (hcpt : ∀ z, IsCompactOperator (R z)) {r₀ a P : ℝ} (ha : 0 < a) (haP : a < P)
    (hr₀ : 0 < r₀) (hS₀ : sphere (0 : ℂ) r₀ ⊆ nonEig T) {lam : ModeIdx → ℝ}
    (hl1 : lam .weak < 0) (hl2 : 0 < lam .amp)
    (hl4 : lam .frame1 < lam .frame2) (hl5 : lam .frame2 < lam .fast)
    (hin1 : |lam .weak| < r₀) (hin2 : lam .amp < r₀) (hout : r₀ < lam .frame1)
    (hspec : ∀ z : ℂ, -(a / 32) ≤ z.re → (z ∉ nonEig T ↔ ∃ i : ModeIdx, z = (lam i : ℂ)))
    (honly₀ : ∀ (u : D) (μ : ℂ), (u : E) ≠ 0 → T u = μ • (u : E) → dist μ 0 < r₀ →
      ∃ i ∈ centralModes, μ = (lam i : ℂ))
    {φ : ModeIdx → D} {ψ : ModeIdx → E →L[ℂ] ℂ} (hM : IsModeSystem T lam φ ψ)
    (hgeo : ∀ i (u : D), T u = (lam i : ℂ) • (u : E) → ∃ t : ℂ, (u : E) = t • (φ i : E))
    {ℓ : E →L[ℂ] ℂ} {F : D} (hF : ℓ F = 1) {RB : ℂ → E × ℂ →L[ℂ] E × ℂ}
    (HB : IsResolventOn (frozenBComplex (artificialLin T R 0 r₀ (a : ℂ)) ℓ F (P : ℂ))
      (nonEig (frozenBComplex (artificialLin T R 0 r₀ (a : ℂ)) ℓ F (P : ℂ))) RB)
    (hUB : IsOpen (nonEig (frozenBComplex (artificialLin T R 0 r₀ (a : ℂ)) ℓ F (P : ℂ))))
    (hRdB : DifferentiableOn ℂ RB
      (nonEig (frozenBComplex (artificialLin T R 0 r₀ (a : ℂ)) ℓ F (P : ℂ))))
    (hcptB : ∀ z, IsCompactOperator (RB z)) :
    FrozenSpectralData T R r₀ a P ℓ F RB lam φ ψ := by
  have hRc₀ := hRd.continuousOn.mono hS₀
  have hP : 0 < P := ha.trans haP
  -- order and injectivity
  have hinjR : ∀ i j : ModeIdx, lam i = lam j → i = j := by
    intro i j h
    cases i <;> cases j <;> first | rfl | (exfalso; linarith)
  have hinj : ∀ i j : ModeIdx, (lam i : ℂ) = (lam j : ℂ) → i = j := fun i j h =>
    hinjR i j (Complex.ofReal_injective h)
  have hunst : ∀ j ∈ unstableModes, lam .frame1 ≤ lam j ∧ lam j ≤ lam .fast := by
    intro j hj
    cases j <;> simp [unstableModes] at hj ⊢ <;> first | linarith | (constructor <;> linarith)
  have hpos : ∀ j ∈ unstableModes, 0 < lam j := fun j hj => by
    linarith [(hunst j hj).1]
  have hdist0 : ∀ x : ℝ, dist (x : ℂ) 0 = |x| := fun x => by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
  have hcent : ∀ i ∈ centralModes, dist (lam i : ℂ) 0 < r₀ := by
    intro i hi
    rw [hdist0]
    cases i <;> simp [centralModes] at hi ⊢
    · exact hin1
    · rw [abs_of_pos hl2]; exact hin2
  have hout' : ∀ j ∈ unstableModes, r₀ < dist (lam j : ℂ) 0 := by
    intro j hj
    rw [hdist0, abs_of_pos (hpos j hj)]
    linarith [(hunst j hj).1]
  have hdisj : ∀ i ∈ centralModes, i ∉ unstableModes := by decide
  have hlP : ∀ j ∈ unstableModes, (lam j : ℂ) + (P : ℂ) ≠ 0 := by
    intro j hj h
    have h1 : lam j + P = 0 := by exact_mod_cast h
    linarith [hpos j hj]
  have hlna : ∀ j ∈ unstableModes, (lam j : ℂ) ≠ -(a : ℂ) := by
    intro j hj h
    have h1 : lam j = -a := by exact_mod_cast h
    linarith [hpos j hj]
  have hPa : (P : ℂ) - (a : ℂ) ≠ 0 := by
    intro h
    have h1 : P - a = 0 := by exact_mod_cast h
    linarith
  -- the central projection
  have hcentral : ∀ g, rieszP R 0 r₀ g = ∑ i ∈ centralModes, ψ i g • (φ i : E) :=
    rieszP_eq_sum_of_simple H hU hRd hcpt hr₀ hS₀ centralModes (lam := fun i => (lam i : ℂ))
      (fun i _ j _ h => hinj i j h) hcent honly₀ (fun i _ => hM.eig i) (fun i _ => hgeo i)
      (fun i _ => hM.row i) (fun i _ => hM.norm i)
  have hrank : Module.finrank ℂ (LinearMap.range (rieszP R 0 r₀ : E →ₗ[ℂ] E)) = 2 :=
    finrank_rieszP_of_simple H hU hRd hcpt hr₀ hS₀ centralModes (lam := fun i => (lam i : ℂ))
      (fun i _ j _ h => hinj i j h) hcent honly₀ (fun i _ => hM.eig i) (fun i _ => hgeo i)
      (fun i _ => hM.row i) (fun i _ => hM.norm i)
  have hP0 : rieszP R 0 r₀ ≠ 0 := by
    intro h
    rw [h, ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero, finrank_bot] at hrank
    norm_num at hrank
  -- the spectrum of `𝒜`
  have hspecA : ∀ z : ℂ, z ∉ nonEig (artificialLin T R 0 r₀ (a : ℂ)) ↔
      (z ∉ nonEig T ∧ z ≠ (lam .weak : ℂ) ∧ z ≠ (lam .amp : ℂ)) ∨ z = -(a : ℂ) := by
    intro z
    rw [not_mem_nonEig_art H hU hRd hr₀ hS₀ hP0]
    have key : (z ∉ nonEig T ∧ r₀ < dist z 0) ↔
        (z ∉ nonEig T ∧ z ≠ (lam .weak : ℂ) ∧ z ≠ (lam .amp : ℂ)) := by
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun h => ?_, fun h => ?_⟩
        · have := hcent .weak (by simp [centralModes]); rw [← h] at this; linarith
        · have := hcent .amp (by simp [centralModes]); rw [← h] at this; linarith
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, ?_⟩
        by_contra hle
        rw [not_lt] at hle
        have hne : dist z 0 ≠ r₀ := fun h => h1 (hS₀ (mem_sphere.mpr h))
        have hlt : dist z 0 < r₀ := lt_of_le_of_ne hle hne
        have h1' := h1
        simp only [nonEig, mem_ofPred_eq, not_forall] at h1'
        obtain ⟨u, hu, hu0⟩ := h1'
        obtain ⟨i, hi, hzi⟩ := honly₀ u z hu0 hu hlt
        cases i <;> simp [centralModes] at hi
        · exact h2 hzi
        · exact h3 hzi
    rw [key]
  have hspecB : ∀ z : ℂ,
      z ∉ nonEig (frozenBComplex (artificialLin T R 0 r₀ (a : ℂ)) ℓ F (P : ℂ)) ↔
        z ∉ nonEig (artificialLin T R 0 r₀ (a : ℂ)) ∨ z = -(P : ℂ) := not_mem_nonEig_aug hF
  have hright : ∀ z : ℂ, -(a / 32) ≤ z.re →
      (z ∉ nonEig (frozenBComplex (artificialLin T R 0 r₀ (a : ℂ)) ℓ F (P : ℂ)) ↔
        ∃ j ∈ unstableModes, z = (lam j : ℂ)) := by
    intro z hz
    rw [hspecB, hspecA]
    have hz1 : z ≠ -(a : ℂ) := by
      rintro rfl
      rw [neg_re, ofReal_re] at hz; linarith
    have hz2 : z ≠ -(P : ℂ) := by
      rintro rfl
      rw [neg_re, ofReal_re] at hz; linarith
    constructor
    · rintro ((⟨h1, h2, h3⟩ | h) | h)
      · obtain ⟨i, hi⟩ := (hspec z hz).mp h1
        rcases mode_cases i with h4 | h4
        · exfalso
          cases i <;> simp [centralModes] at h4
          · exact h2 hi
          · exact h3 hi
        · exact ⟨i, h4, hi⟩
      · exact absurd h hz1
      · exact absurd h hz2
    · rintro ⟨j, hj, hzj⟩
      refine Or.inl (Or.inl ⟨(hspec z hz).mpr ⟨j, hzj⟩, fun h => ?_, fun h => ?_⟩)
      · exact hdisj .weak (by simp [centralModes]) (hinj j .weak (hzj.symm.trans h) ▸ hj)
      · exact hdisj .amp (by simp [centralModes]) (hinj j .amp (hzj.symm.trans h) ▸ hj)
  -- eigenvectors, rows
  have hAφ : ∀ j ∈ unstableModes,
      artificialLin T R 0 r₀ (a : ℂ) (φ j) = (lam j : ℂ) • (φ j : E) := fun j hj =>
    art_eigen_out H hr₀.le hS₀ hRc₀ a (hM.eig j) (hout' j hj)
  have hAψ : ∀ j ∈ unstableModes, ∀ u : D,
      ψ j (artificialLin T R 0 r₀ (a : ℂ) u) = (lam j : ℂ) * ψ j u := fun j hj =>
    art_row H hr₀.le hS₀ hRc₀ a (hM.row j) (hout' j hj)
  have hΦ : ∀ j ∈ unstableModes,
      frozenBComplex (artificialLin T R 0 r₀ (a : ℂ)) ℓ F (P : ℂ)
          (augCol (φ j) F (modeK ℓ P lam φ j)) =
        (lam j : ℂ) • ((augCol (φ j) F (modeK ℓ P lam φ j) : D.prod (⊤ : Submodule ℂ ℂ)) :
          E × ℂ) := fun j hj => (aug_eigen hF (hAφ j hj) (hlP j hj)).1
  have hΨ : ∀ j ∈ unstableModes, ∀ x : D.prod (⊤ : Submodule ℂ ℂ),
      augRow (ψ j) (F : E) (frozenBComplex (artificialLin T R 0 r₀ (a : ℂ)) ℓ F (P : ℂ) x) =
        (lam j : ℂ) * augRow (ψ j) (F : E) (x : E × ℂ) := fun j hj =>
    aug_row ℓ F (P : ℂ) (hAψ j hj)
  have hbi : ∀ i j : ModeIdx,
      augRow (ψ i) (F : E) ((augCol (φ j) F (modeK ℓ P lam φ j) : D.prod (⊤ : Submodule ℂ ℂ)) :
        E × ℂ) = if i = j then 1 else 0 := by
    intro i j
    rw [augRow_augCol]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; exact hM.norm i
    · simp only [hij, ↓reduceIte]
      exact row_column_eq_zero (hM.row i) (hM.eig j) (fun h => hij (hinj i j h))
  have hgeoB : ∀ j ∈ unstableModes, ∀ x : D.prod (⊤ : Submodule ℂ ℂ),
      frozenBComplex (artificialLin T R 0 r₀ (a : ℂ)) ℓ F (P : ℂ) x = (lam j : ℂ) • (x : E × ℂ) →
        ∃ t : ℂ, (x : E × ℂ) =
          t • ((augCol (φ j) F (modeK ℓ P lam φ j) : D.prod (⊤ : Submodule ℂ ℂ)) : E × ℂ) :=
    fun j hj x hx => aug_geo H hU hRd hr₀ hS₀ hF (hlna j hj) (hlP j hj) (hgeo j) x hx
  have heigB : ∀ (x : D.prod (⊤ : Submodule ℂ ℂ)) (μ : ℂ), (x : E × ℂ) ≠ 0 →
      frozenBComplex (artificialLin T R 0 r₀ (a : ℂ)) ℓ F (P : ℂ) x = μ • (x : E × ℂ) →
        μ ∉ nonEig (frozenBComplex (artificialLin T R 0 r₀ (a : ℂ)) ℓ F (P : ℂ)) :=
    fun x μ hx0 hx h => hx0 (h x hx)
  refine
    { spec_art := hspecA
      spec_aug := hspecB
      spec_right := hright
      central := hcentral
      central_rank := hrank
      central_art := fun u hu => art_range H hr₀.le hS₀ hRc₀ a hu
      eigvec := hΦ
      eigrow := hΨ
      biorth := fun i _ j _ => hbi i j
      simple := ?_
      unstable := ?_
      filter_eig := ?_
      art_eig := ?_
      coord_row := fun j _ W k => augRow_apply (ψ j) (F : E) (W, k)
      coord_col := ?_
      coord_k' := fun j hj => (aug_eigen hF (hAφ j hj) (hlP j hj)).2 }
  · -- algebraic simplicity
    intro j hj
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min (lam .frame1)
        (min (lam .frame2 - lam .frame1) (lam .fast - lam .frame2)) := ⟨_, rfl⟩
    have hδ0 : 0 < δ := by
      rw [hδ]; exact lt_min (by linarith) (lt_min (by linarith) (by linarith))
    have hδ1 : δ ≤ lam .frame1 := by rw [hδ]; exact min_le_left _ _
    have hδ2 : δ ≤ lam .frame2 - lam .frame1 := by
      rw [hδ]; exact (min_le_right _ _).trans (min_le_left _ _)
    have hδ3 : δ ≤ lam .fast - lam .frame2 := by
      rw [hδ]; exact (min_le_right _ _).trans (min_le_right _ _)
    -- in the closed disc `|z − λ_j| ≤ δ/2` the only point of the spectrum is `λ_j`
    have hdisc : ∀ z : ℂ, dist z (lam j : ℂ) ≤ δ / 2 →
        z ∉ nonEig (frozenBComplex (artificialLin T R 0 r₀ (a : ℂ)) ℓ F (P : ℂ)) →
          z = (lam j : ℂ) := by
      intro z hz hzB
      have hre : -(a / 32) ≤ z.re := by
        have h1 : |z.re - lam j| ≤ δ / 2 := by
          have := Complex.abs_re_le_norm (z - (lam j : ℂ))
          rw [sub_re, ofReal_re] at this
          rw [dist_eq_norm] at hz
          linarith
        have h2 := (abs_le.mp h1).1
        have h3 := (hunst j hj).1
        linarith
      obtain ⟨k, hk, hzk⟩ := (hright z hre).mp hzB
      have h1 : |lam k - lam j| ≤ δ / 2 := by
        rw [hzk, Complex.dist_eq, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hz
        exact hz
      have h2 := abs_le.mp h1
      have h3 : k = j := by
        cases k <;> simp [unstableModes] at hk <;> cases j <;>
          simp [unstableModes] at hj <;> first | rfl | (exfalso; linarith [h2.1, h2.2])
      rw [hzk, h3]
    refine ⟨δ / 2, by linarith, fun r' hr' hr'δ => ?_⟩
    have hsph : sphere (lam j : ℂ) r' ⊆
        nonEig (frozenBComplex (artificialLin T R 0 r₀ (a : ℂ)) ℓ F (P : ℂ)) := by
      intro z hz
      rw [mem_sphere] at hz
      by_contra hzB
      have := hdisc z (by linarith) hzB
      rw [this, dist_self] at hz
      linarith
    refine ⟨hsph, fun x => ?_⟩
    exact rieszP_eq_of_simple HB hUB hRdB hcptB hr' hsph (by rw [dist_self]; exact hr')
      (fun u μ hu0 hu hμ => hdisc μ (by linarith) (heigB u μ hu0 hu)) (hΦ j hj) (hgeoB j hj)
      (hΨ j hj) (by rw [hbi j j]; simp only [↓reduceIte]) x
  · -- the unstable projection
    have hf0 : 0 < lam .fast := by linarith
    have hre : ∀ z : ℂ, dist z (lam .fast : ℂ) ≤ lam .fast → -(a / 32) ≤ z.re := by
      intro z hz
      have := Complex.abs_re_le_norm (z - (lam .fast : ℂ))
      rw [sub_re, ofReal_re] at this
      rw [dist_eq_norm] at hz
      have h1 := (abs_le.mp (this.trans hz)).1
      linarith
    have hinD : ∀ j ∈ unstableModes, dist (lam j : ℂ) (lam .fast : ℂ) < lam .fast := by
      intro j hj
      rw [Complex.dist_eq, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      have h1 := hunst j hj
      constructor <;> linarith [h1.1, h1.2]
    have hsph : sphere (lam .fast : ℂ) (lam .fast) ⊆
        nonEig (frozenBComplex (artificialLin T R 0 r₀ (a : ℂ)) ℓ F (P : ℂ)) := by
      intro z hz
      rw [mem_sphere] at hz
      by_contra hzB
      obtain ⟨j, hj, hzj⟩ := (hright z (hre z hz.le)).mp hzB
      have := hinD j hj
      rw [← hzj, hz] at this
      exact lt_irrefl _ this
    refine ⟨hsph, hinD, fun x => ?_⟩
    exact rieszP_eq_sum_of_simple HB hUB hRdB hcptB hf0 hsph unstableModes
      (lam := fun i => (lam i : ℂ)) (fun i _ j _ h => hinj i j h) hinD
      (fun u μ hu0 hu hμ => (hright μ (hre μ hμ.le)).mp (heigB u μ hu0 hu))
      (Φ := fun j => augCol (φ j) F (modeK ℓ P lam φ j)) hΦ hgeoB
      (Ψ := fun j => augRow (ψ j) (F : E)) hΨ
      (fun j _ => by rw [hbi j j]; simp only [↓reduceIte]) x
  · -- the filter eigenvalue
    have h1 := aug_neg_P (A := artificialLin T R 0 r₀ (a : ℂ)) (P := (P : ℂ)) hF
    have e : ((augCol 0 F 1 : D.prod (⊤ : Submodule ℂ ℂ)) : E × ℂ) = (-(F : E), (1 : ℂ)) := by
      rw [augCol_coe]
      refine Prod.ext ?_ rfl
      show ((0 : D) : E) - (1 : ℂ) • (F : E) = -(F : E)
      rw [one_smul, Submodule.coe_zero, zero_sub]
    have hm : (-(F : E), (1 : ℂ)) ∈ D.prod (⊤ : Submodule ℂ ℂ) := by
      rw [← e]; exact (augCol 0 F 1).2
    refine ⟨hm, ?_⟩
    have e2 : (⟨(-(F : E), (1 : ℂ)), hm⟩ : D.prod (⊤ : Submodule ℂ ℂ)) = augCol 0 F 1 :=
      Subtype.ext e.symm
    rw [e2, h1, e]
  · -- the artificial eigenvalue
    intro i hi
    have hφi : rieszP R 0 r₀ (φ i) = φ i := rieszP_eigen_in H hr₀.le hS₀ hRc₀ (φ i) (hM.eig i)
      (hcent i hi)
    have hA := art_range H hr₀.le hS₀ hRc₀ (a : ℂ) hφi
    have hk : (P : ℂ) * ℓ (φ i) / ((P : ℂ) - (a : ℂ)) =
        (P : ℂ) * ℓ (φ i) / (-(a : ℂ) + (P : ℂ)) := by rw [neg_add_eq_sub]
    have hne : -(a : ℂ) + (P : ℂ) ≠ 0 := by rw [neg_add_eq_sub]; exact hPa
    refine ⟨fun h => ?_, ?_⟩
    · have h1 : (P : ℂ) * ℓ (φ i) / ((P : ℂ) - (a : ℂ)) = 0 := congrArg Prod.snd h
      have h2 : (φ i : E) - ((P : ℂ) * ℓ (φ i) / ((P : ℂ) - (a : ℂ))) • (F : E) = 0 :=
        congrArg Prod.fst h
      rw [h1, zero_smul, sub_zero] at h2
      have h3 := hM.norm i
      rw [h2, map_zero] at h3
      exact zero_ne_one h3
    · rw [hk]
      exact (aug_eigen hF hA hne).1
  · -- the coordinates of the column
    intro j hj
    have hne := hlP j hj
    have e : modeK ℓ P lam φ j =
        ℓ (φ j) - (lam j : ℂ) / ((lam j : ℂ) + (P : ℂ)) * ℓ (φ j) := by
      unfold modeK
      field_simp
      ring
    rw [e, sub_smul]
    abel

/-- The spectral data do not depend on the choice of the resolvent of `B` off the resolvent set. -/
lemma FrozenSpectralData.congr {R : ℂ → E →L[ℂ] E} {r₀ a P : ℝ} {ℓ : E →L[ℂ] ℂ} {F : D}
    {RB RB' : ℂ → E × ℂ →L[ℂ] E × ℂ} {lam : ModeIdx → ℝ} {φ : ModeIdx → D}
    {ψ : ModeIdx → E →L[ℂ] ℂ} (h : FrozenSpectralData T R r₀ a P ℓ F RB lam φ ψ)
    (hf : 0 ≤ lam .fast)
    (H1 : IsResolventOn (frozenBComplex (artificialLin T R 0 r₀ (a : ℂ)) ℓ F (P : ℂ))
      (nonEig (frozenBComplex (artificialLin T R 0 r₀ (a : ℂ)) ℓ F (P : ℂ))) RB)
    (H2 : IsResolventOn (frozenBComplex (artificialLin T R 0 r₀ (a : ℂ)) ℓ F (P : ℂ))
      (nonEig (frozenBComplex (artificialLin T R 0 r₀ (a : ℂ)) ℓ F (P : ℂ))) RB') :
    FrozenSpectralData T R r₀ a P ℓ F RB' lam φ ψ := by
  have key : ∀ z ∈ nonEig (frozenBComplex (artificialLin T R 0 r₀ (a : ℂ)) ℓ F (P : ℂ)),
      RB' z = RB z := fun z hz => resolvent_eq_of_isResolventOn H2 H1 hz hz
  refine { h with simple := ?_, unstable := ?_ }
  · intro j hj
    obtain ⟨r, hr, h1⟩ := h.simple j hj
    refine ⟨r, hr, fun r' hr' hr'r => ?_⟩
    obtain ⟨h2, h3⟩ := h1 r' hr' hr'r
    refine ⟨h2, fun x => ?_⟩
    rw [rieszP_congr hr'.le fun z hz => key z (h2 hz)]
    exact h3 x
  · obtain ⟨h1, h2, h3⟩ := h.unstable
    refine ⟨h1, h2, fun x => ?_⟩
    rw [rieszP_congr hf fun z hz => key z (h1 hz)]
    exact h3 x

end Abstract

end ThermoBlowup.FimiSpec
