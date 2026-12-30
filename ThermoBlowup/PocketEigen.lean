/-
Copyright (c) 2026. All rights reserved.

# Eigenvalues from Riesz ranks (`pocketv4:two`, the conclusions of the counts)

For a closed operator `T` with compact resolvent and a circle `C(c, r)` in its resolvent set:

* if the Riesz projection has rank one, the open disc contains exactly one eigenvalue `λ`
  (`rank_one_eigen`); it is algebraically simple, since the rank is the algebraic multiplicity;
* eigenvectors of pairwise distinct eigenvalues inside the disc are linearly independent in the
  range of the Riesz projection, so their number is at most its rank
  (`eigen_count_le_finrank`).

For the coupled operator `𝓛`, complex conjugation `J` of both components preserves the domain and
commutes with `𝓛` (all coefficients are real), so `λ̄` is an eigenvalue with `λ` (`coupled_eigen_conj`);
hence the unique eigenvalue of a rank-one disc with real center is real (`coupled_rank_one_real`).
The coupled operator depends on the profile only through `E`, `Ef` and `μ`
(`coupledOp_profile_congr`).
-/
import ThermoBlowup.RealPencil

open MeasureTheory Set Filter Topology Complex Metric
open scoped ComplexConjugate InnerProductSpace

namespace ThermoBlowup

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}

/-- `T` restricted to an invariant finite-dimensional subspace `V ⊆ D`. -/
noncomputable def restrictEnd (V : Submodule ℂ E) (hVD : ∀ v ∈ V, v ∈ D)
    (hTV : ∀ v (hv : v ∈ V), T ⟨v, hVD v hv⟩ ∈ V) : Module.End ℂ V where
  toFun := fun v => ⟨T ⟨v, hVD v v.2⟩, hTV v v.2⟩
  map_add' := fun v w => by
    apply Subtype.ext
    show T ⟨(v : E) + w, _⟩ = T ⟨v, _⟩ + T ⟨w, _⟩
    rw [← map_add]; rfl
  map_smul' := fun k v => by
    apply Subtype.ext
    show T ⟨k • (v : E), _⟩ = k • T ⟨v, _⟩
    rw [← map_smul]; rfl

lemma range_rieszP_facts (H : IsResolventOn T U R) (hU : IsOpen U) (hRd : DifferentiableOn ℂ R U)
    (hcpt : ∀ z, IsCompactOperator (R z)) {c : ℂ} {r : ℝ} (hr : 0 < r) (hS : sphere c r ⊆ U) :
    (∀ v ∈ LinearMap.range (rieszP R c r : E →ₗ[ℂ] E), v ∈ D) ∧
    (∀ v (hv : v ∈ LinearMap.range (rieszP R c r : E →ₗ[ℂ] E)) (hvD : v ∈ D),
      T ⟨v, hvD⟩ ∈ LinearMap.range (rieszP R c r : E →ₗ[ℂ] E)) := by
  obtain ⟨hid, -, -, hm, hcomm, -, -⟩ := riesz_package H hU hRd hcpt hr hS
  set P := rieszP R c r
  have hfix : ∀ v ∈ LinearMap.range (P : E →ₗ[ℂ] E), P v = v := by
    rintro v ⟨y, rfl⟩
    show P (P y) = P y
    rw [← ContinuousLinearMap.mul_apply, hid]
  refine ⟨fun v ⟨g, hg⟩ => hg ▸ hm g, fun v hv hvD => ?_⟩
  refine ⟨T ⟨v, hvD⟩, ?_⟩
  show P (T ⟨v, hvD⟩) = T ⟨v, hvD⟩
  obtain ⟨h, e⟩ := hcomm ⟨v, hvD⟩
  rw [← e]
  congr 1
  exact Subtype.ext (hfix v hv)

/-- **A rank-one Riesz projection catches exactly one eigenvalue**: if `Π_C` has rank one, there
is an eigenvalue `λ` inside `C`, and every eigenvalue inside `C` equals `λ`. -/
theorem rank_one_eigen (H : IsResolventOn T U R) (hU : IsOpen U) (hRd : DifferentiableOn ℂ R U)
    (hcpt : ∀ z, IsCompactOperator (R z)) {c : ℂ} {r : ℝ} (hr : 0 < r) (hS : sphere c r ⊆ U)
    (hrank : Module.finrank ℂ (LinearMap.range (rieszP R c r : E →ₗ[ℂ] E)) = 1) :
    ∃ lam : ℂ, dist lam c < r ∧ (∃ u : D, (u : E) ≠ 0 ∧ T u = lam • (u : E)) ∧
      ∀ (u : D) (μ : ℂ), (u : E) ≠ 0 → T u = μ • (u : E) → dist μ c < r → μ = lam := by
  obtain ⟨hid, hfin, -, hm, hcomm, hin, hout⟩ := riesz_package H hU hRd hcpt hr hS
  set P := rieszP R c r with hPdef
  have hP0 : P ≠ 0 := by
    intro h
    rw [h, ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero, finrank_bot] at hrank
    exact zero_ne_one hrank
  obtain ⟨w, lam, hw0, hPw, hTw⟩ := exists_eigen_of_idem hid hfin hm
    (fun v => by obtain ⟨h, e⟩ := hcomm v; exact e) hP0
  have hlam : dist lam c < r := by
    refine lt_of_le_of_ne (not_lt.mp fun h => hw0 ?_) fun h => ?_
    · rw [← hPw]; exact hout w lam hTw h
    · have := H.apply_eigen (hS (mem_sphere.mpr h)) w hTw
      rw [sub_self, zero_smul] at this
      exact hw0 this.symm
  refine ⟨lam, hlam, ⟨w, hw0, hTw⟩, fun u μ hu0 hTu hμ => ?_⟩
  have hPu : P u = u := hin u μ hTu hμ
  set V := LinearMap.range (P : E →ₗ[ℂ] E)
  have hwV : (w : E) ∈ V := ⟨w, hPw⟩
  have huV : (u : E) ∈ V := ⟨u, hPu⟩
  have hwne : (⟨(w : E), hwV⟩ : V) ≠ 0 := fun h => hw0 (congrArg Subtype.val h)
  obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_ne_zero' _ hwne).mp hrank ⟨u, huV⟩
  have hut : (u : E) = t • (w : E) := (congrArg Subtype.val ht).symm
  have hu' : u = t • w := Subtype.ext hut
  have hTu' : T u = lam • (u : E) := by
    rw [hu', map_smul, hTw, Submodule.coe_smul, smul_comm]
  have h0 : (μ - lam) • (u : E) = 0 := by rw [sub_smul, ← hTu, ← hTu', sub_self]
  rcases smul_eq_zero.mp h0 with h | h
  · exact sub_eq_zero.mp h
  · exact absurd h hu0

/-- **Distinct eigenvalues inside a circle are at most the rank**: eigenvectors of `n` pairwise
distinct eigenvalues inside `C` are linearly independent in the range of `Π_C`. -/
theorem eigen_count_le_finrank (H : IsResolventOn T U R) (hU : IsOpen U)
    (hRd : DifferentiableOn ℂ R U) (hcpt : ∀ z, IsCompactOperator (R z)) {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hS : sphere c r ⊆ U) {n : ℕ} (μ : Fin n → ℂ) (hμ : Function.Injective μ)
    (u : Fin n → D) (hu0 : ∀ i, (u i : E) ≠ 0) (hu : ∀ i, T (u i) = μ i • (u i : E))
    (hin : ∀ i, dist (μ i) c < r) :
    n ≤ Module.finrank ℂ (LinearMap.range (rieszP R c r : E →ₗ[ℂ] E)) := by
  obtain ⟨-, hfin, -, -, -, hinP, -⟩ := riesz_package H hU hRd hcpt hr hS
  obtain ⟨hVD, hTV⟩ := range_rieszP_facts H hU hRd hcpt hr hS
  set V := LinearMap.range (rieszP R c r : E →ₗ[ℂ] E) with hV
  let S : Module.End ℂ V := restrictEnd V hVD (fun v hv => hTV v hv (hVD v hv))
  have hmem : ∀ i, (u i : E) ∈ V := fun i => ⟨u i, hinP (u i) (μ i) (hu i) (hin i)⟩
  let v : Fin n → V := fun i => ⟨u i, hmem i⟩
  have hev : ∀ i, S.HasEigenvector (μ i) (v i) := by
    intro i
    refine Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
    · apply Subtype.ext
      show T ⟨(u i : E), _⟩ = μ i • (u i : E)
      exact hu i
    · intro h; exact hu0 i (congrArg Subtype.val h)
  have hli := Module.End.eigenvectors_linearIndependent' S μ hμ v hev
  have := hli.fintype_card_le_finrank
  simpa using this

end Abstract

/-! ### Conjugation and the coupled operator -/

section Coupled

variable {a ν : ℝ} (ha : 0 < a)

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

lemma lpConj_pair_mem (w : (ouDomain ha).prod (ouDomain ha)) :
    (lpConj (w : 𝓗 × 𝓗).1, lpConj (w : 𝓗 × 𝓗).2) ∈ (ouDomain ha).prod (ouDomain ha) :=
  Submodule.mem_prod.mpr ⟨lpConj_mem_ouDomain ha ⟨_, (Submodule.mem_prod.mp w.2).1⟩,
    lpConj_mem_ouDomain ha ⟨_, (Submodule.mem_prod.mp w.2).2⟩⟩

/-- **`J` commutes with the coupled operator** `𝓛 = [[T, B], [C, A + r]]` (all coefficients
real). -/
theorem coupledOp_lpConj (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm β γ ρ : Mult)
    (w : (ouDomain ha).prod (ouDomain ha)) :
    coupledOp ha hν1 hν2 Vm β γ ρ ⟨_, lpConj_pair_mem ha w⟩ =
      (lpConj (coupledOp ha hν1 hν2 Vm β γ ρ w).1, lpConj (coupledOp ha hν1 hν2 Vm β γ ρ w).2) := by
  have h1 : commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound
      ⟨lpConj (w : 𝓗 × 𝓗).1, lpConj_mem_ouDomain ha ⟨_, (Submodule.mem_prod.mp w.2).1⟩⟩ =
      lpConj (commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound
        ⟨(w : 𝓗 × 𝓗).1, (Submodule.mem_prod.mp w.2).1⟩) :=
    commonOp_lpConj ha hν1 hν2 Vm ⟨_, (Submodule.mem_prod.mp w.2).1⟩
  have h2 : ouGen ha ⟨lpConj (w : 𝓗 × 𝓗).2, lpConj_mem_ouDomain ha ⟨_, (Submodule.mem_prod.mp w.2).2⟩⟩ =
      lpConj (ouGen ha ⟨(w : 𝓗 × 𝓗).2, (Submodule.mem_prod.mp w.2).2⟩) :=
    ouGen_lpConj ha ⟨_, (Submodule.mem_prod.mp w.2).2⟩
  refine Prod.ext ?_ ?_
  · show commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound
        ⟨lpConj (w : 𝓗 × 𝓗).1, lpConj_mem_ouDomain ha ⟨_, (Submodule.mem_prod.mp w.2).1⟩⟩ +
        β.op (lpConj (w : 𝓗 × 𝓗).2) =
      lpConj (commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound
        ⟨(w : 𝓗 × 𝓗).1, (Submodule.mem_prod.mp w.2).1⟩ + β.op (w : 𝓗 × 𝓗).2)
    rw [lpConj_add, ← Mult.op_lpConj, h1]
  · show ouGen ha ⟨lpConj (w : 𝓗 × 𝓗).2, lpConj_mem_ouDomain ha ⟨_, (Submodule.mem_prod.mp w.2).2⟩⟩ +
        (γ.op (lpConj (w : 𝓗 × 𝓗).1) + ρ.op (lpConj (w : 𝓗 × 𝓗).2)) =
      lpConj (ouGen ha ⟨(w : 𝓗 × 𝓗).2, (Submodule.mem_prod.mp w.2).2⟩ +
        (γ.op (w : 𝓗 × 𝓗).1 + ρ.op (w : 𝓗 × 𝓗).2))
    rw [lpConj_add, lpConj_add, ← Mult.op_lpConj, ← Mult.op_lpConj, h2]

/-- **The conjugate of an eigenvalue of `𝓛` is an eigenvalue.** -/
theorem coupled_eigen_conj (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm β γ ρ : Mult)
    {w : (ouDomain ha).prod (ouDomain ha)} {lam : ℂ} (hw0 : (w : 𝓗 × 𝓗) ≠ 0)
    (hw : coupledOp ha hν1 hν2 Vm β γ ρ w = lam • (w : 𝓗 × 𝓗)) :
    ∃ w' : (ouDomain ha).prod (ouDomain ha), (w' : 𝓗 × 𝓗) ≠ 0 ∧
      coupledOp ha hν1 hν2 Vm β γ ρ w' = conj lam • (w' : 𝓗 × 𝓗) := by
  refine ⟨⟨_, lpConj_pair_mem ha w⟩, ?_, ?_⟩
  · intro h
    apply hw0
    have h1 : lpConj (w : 𝓗 × 𝓗).1 = 0 := congrArg Prod.fst h
    have h2 : lpConj (w : 𝓗 × 𝓗).2 = 0 := congrArg Prod.snd h
    refine Prod.ext ?_ ?_
    · rw [← lpConj_lpConj (w : 𝓗 × 𝓗).1, h1, lpConj_zero]; rfl
    · rw [← lpConj_lpConj (w : 𝓗 × 𝓗).2, h2, lpConj_zero]; rfl
  · rw [coupledOp_lpConj, hw]
    refine Prod.ext ?_ ?_
    · show lpConj (lam • (w : 𝓗 × 𝓗).1) = conj lam • lpConj (w : 𝓗 × 𝓗).1
      exact lpConj_smul _ _
    · show lpConj (lam • (w : 𝓗 × 𝓗).2) = conj lam • lpConj (w : 𝓗 × 𝓗).2
      exact lpConj_smul _ _

/-- **A rank-one disc with real center catches exactly one eigenvalue of `𝓛`, and it is real.** -/
theorem coupled_rank_one_real (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm β γ ρ : Mult)
    {R : ℂ → (𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗)}
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Vm β γ ρ) (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)) R)
    (hRd : DifferentiableOn ℂ R (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ)))
    (hRo : IsOpen (nonEig (coupledLin ha hν1 hν2 Vm β γ ρ))) (hRc : ∀ z, IsCompactOperator (R z))
    {c : ℂ} (hc : c.im = 0) {r : ℝ} (hr : 0 < r)
    (hS : sphere c r ⊆ nonEig (coupledLin ha hν1 hν2 Vm β γ ρ))
    (hrank : Module.finrank ℂ (LinearMap.range (rieszP R c r : 𝓗 × 𝓗 →ₗ[ℂ] 𝓗 × 𝓗)) = 1) :
    ∃ lam : ℂ, lam.im = 0 ∧ dist lam c < r ∧
      (∃ w : (ouDomain ha).prod (ouDomain ha), (w : 𝓗 × 𝓗) ≠ 0 ∧
        coupledOp ha hν1 hν2 Vm β γ ρ w = lam • (w : 𝓗 × 𝓗)) ∧
      ∀ (w : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ), (w : 𝓗 × 𝓗) ≠ 0 →
        coupledOp ha hν1 hν2 Vm β γ ρ w = μ • (w : 𝓗 × 𝓗) → dist μ c < r → μ = lam := by
  obtain ⟨lam, hlam, ⟨w, hw0, hw⟩, huniq⟩ := rank_one_eigen HR hRo hRd hRc hr hS hrank
  refine ⟨lam, ?_, hlam, ⟨w, hw0, hw⟩, huniq⟩
  obtain ⟨w', hw'0, hw'⟩ := coupled_eigen_conj ha hν1 hν2 Vm β γ ρ hw0 hw
  have hcc : conj c = c := Complex.conj_eq_iff_im.mpr hc
  have hd : dist (conj lam) c = dist lam c := by
    rw [← hcc, Complex.dist_conj_conj, hcc]
  have := huniq w' (conj lam) hw'0 hw' (by rw [hd]; exact hlam)
  exact Complex.conj_eq_iff_im.mp this

/-- **The coupled operator depends on the profile only through `E`, `Ef` and `μ`.** -/
theorem coupledOp_profile_congr (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hν : 0 < ν)
    {P₁ P₂ : CoupledProfile} (hE : P₁.E = P₂.E) (hF : P₁.F = P₂.F) (hμ : P₁.μ = P₂.μ)
    (w : (ouDomain ha).prod (ouDomain ha)) :
    coupledOp ha hν1 hν2 P₁.Vm P₁.Bm (P₁.Cm hν) (P₁.Rm hν) w =
      coupledOp ha hν1 hν2 P₂.Vm P₂.Bm (P₂.Cm hν) (P₂.Rm hν) w := by
  obtain ⟨E₁, F₁, μ₁, hE₁, hF₁, KE₁, KF₁, h1, h2, h3, h4⟩ := P₁
  obtain ⟨E₂, F₂, μ₂, hE₂, hF₂, KE₂, KF₂, h1', h2', h3', h4'⟩ := P₂
  simp only at hE hF hμ
  subst hE hF hμ
  rfl

end Coupled

end ThermoBlowup
