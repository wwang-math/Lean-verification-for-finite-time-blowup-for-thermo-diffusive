import ThermoBlowup.PoleCycle
import ThermoBlowup.Left4
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.Dimension.Constructions
import ThermoBlowup.RedFamilyInverse

/-!
# The pole count formula for a region with an arbitrary piecewise family of boundary curves

Label `centralv4:pole-count`, in the generality of the paper: `𝒰` is a bounded open set whose boundary is a finite
family of closed `C¹` curves, positively oriented (total winding number one inside and zero outside).

* `Cycle.windOf`: the winding number `(2πi)⁻¹∮f'/f` along the family;
* `algCount T 𝒰`: the dimension of the span of all generalized eigenvectors of `T` with eigenvalue in `𝒰`;
* `algCount_eq_sum`: this is the sum over the eigenvalues `λ ∈ 𝒰` of the algebraic multiplicities
  `dim ⋃_k ker (T − λ)^k`;
* `det2_wind_cycle`: the winding number of `det₂(I − S(z))` is the contour integral of `−tr[(I − S)⁻¹S']`;
* **`centralv4_pole_count_final`**: `n_𝓛(𝒰) = n_T(𝒰) + n_A(𝒰) + wind_{∂𝒰}det₂(I − S(z))`;
* `centralv4_pole_count_multiplicities`: the same formula with the sums of the algebraic multiplicities written out;
* `isBoundary_circle`, `IsBoundary.diff`: a circle is the positively oriented boundary of its disc, and regions with
  several boundary components are obtained by removing closed regions.
-/

open Set Filter Topology MeasureTheory Metric Complex
open scoped Real InnerProductSpace

namespace ThermoBlowup.PoleCycle

open ThermoBlowup ThermoBlowup.BasisTrace ThermoBlowup.Left

/-- The winding number `(2πi)⁻¹∮f'/f dz` of `f` along a finite family of closed curves. -/
noncomputable def Cycle.windOf {m : ℕ} (C : Cycle m) (f : ℂ → ℂ) : ℂ :=
  (2 * π * I : ℂ)⁻¹ * C.int (fun z => _root_.deriv f z / f z)

section Winding

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **The winding number of `det₂(I − S(z))` along a cycle** is the contour integral of `−tr[(I − S)⁻¹S']`. -/
theorem det2_wind_cycle (b : HilbertBasis ℕ ℂ H) {S S' : ℂ → H →L[ℂ] H} {V : Set ℂ} {m : ℕ} (C : Cycle m)
    (hV : IsOpen V) (hSV : C.image ⊆ V) (hSd : ∀ z ∈ V, HasDerivAt S (S' z) z) (hShs : HSContinuousOn b S V)
    (hunit : ∀ z ∈ C.image, IsUnit (1 - S z)) (hS'tc : TCContinuousOn b S' C.image) :
    DifferentiableOn ℂ (fun z => det2 b (S z)) V ∧ (∀ z ∈ C.image, det2 b (S z) ≠ 0) ∧
      C.windOf (fun z => det2 b (S z)) =
        (2 * π * I : ℂ)⁻¹ * C.int (fun z => -btr b (Ring.inverse (1 - S z) * S' z)) := by
  have hdiff := (det2_differentiableOn b hV hSd hShs).1
  have hne : ∀ z ∈ C.image, det2 b (S z) ≠ 0 := fun z hz =>
    det2_ne_zero_of_isUnit b (hShs.1 z (hSV hz)) (hunit z hz)
  refine ⟨hdiff, hne, ?_⟩
  have hpt : ∀ z ∈ C.image, _root_.deriv (fun w => det2 b (S w)) z / det2 b (S z) =
      -btr b (Ring.inverse (1 - S z) * S' z) + btr b (S' z) := by
    intro z hz
    have hS'z_tc : IsTC b (S' z) := hS'tc.isTC b hz
    have hlog := (det2_logDeriv b hV hSd hShs (hSV hz) (hunit z hz) (isHS_of_isTC b hS'z_tc)).2
    rw [hlog]
    have hJ : Ring.inverse (1 - S z) * (1 - S z) = 1 := Ring.inverse_mul_cancel _ (hunit z hz)
    have hsub : Ring.inverse (1 - S z) * S z = Ring.inverse (1 - S z) - 1 := by
      calc Ring.inverse (1 - S z) * S z
          = Ring.inverse (1 - S z) - (Ring.inverse (1 - S z) - Ring.inverse (1 - S z) * S z) := by abel
        _ = Ring.inverse (1 - S z) - Ring.inverse (1 - S z) * (1 - S z) := by rw [mul_sub, mul_one]
        _ = Ring.inverse (1 - S z) - 1 := by rw [hJ]
    rw [hsub, sub_mul, one_mul, btr_sub b (IsTC.mul_left b (Ring.inverse (1 - S z)) hS'z_tc) hS'z_tc]
    ring
  have hS'c : ContinuousOn S' C.image := by
    obtain ⟨n, A, B, hA, hB, hEq⟩ := hS'tc
    have hc : ContinuousOn (fun z => ∑ k : Fin n, A k z * B k z) C.image :=
      continuousOn_finsetSum Finset.univ fun k _ =>
        (HSContinuousOn.continuousOn b (hA k)).mul (HSContinuousOn.continuousOn b (hB k))
    exact hc.congr fun z hz => hEq z hz
  have hS'_zero : C.int (fun z => btr b (S' z)) = 0 := by
    have h0 : C.int S' = 0 := C.int_deriv (fun z hz => hSd z (hSV hz)) hS'c
    rw [← (btr_cycle b C hS'tc).2, h0]; simp [btr]
  have hSc : ContinuousOn S C.image := (hShs.continuousOn b).mono hSV
  have hJc : ContinuousOn (fun z => Ring.inverse (1 - S z)) C.image := by
    intro z hz
    have hu := hunit z hz
    have h1 : ContinuousWithinAt (fun w => 1 - S w) C.image z := continuousWithinAt_const.sub (hSc z hz)
    have h2 := NormedRing.inverse_continuousAt hu.unit
    rw [hu.unit_spec] at h2
    exact ContinuousAt.comp_continuousWithinAt (f := fun w => 1 - S w) (x := z) h2 h1
  have hi1 : ContinuousOn (fun z => -btr b (Ring.inverse (1 - S z) * S' z)) C.image :=
    ((hS'tc.mul_left b hJc).continuousOn_btr b).neg
  have hi2 : ContinuousOn (fun z => btr b (S' z)) C.image := hS'tc.continuousOn_btr b
  unfold Cycle.windOf
  rw [C.int_congr hpt, C.int_add hi1 hi2, hS'_zero, add_zero]

end Winding

/-- The span of all generalized eigenvectors with eigenvalue in `𝒰`. -/
def specSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Submodule ℂ E} (T : D →ₗ[ℂ] E) (U : Set ℂ) :
    Submodule ℂ E := Submodule.span ℂ {u | ∃ lam ∈ U, ∃ k, Gen T lam k u}

/-- **The number of eigenvalues in `𝒰`, counted with algebraic multiplicity**: the dimension of the span of all
generalized eigenvectors with eigenvalue in `𝒰`. -/
noncomputable def algCount {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Submodule ℂ E} (T : D →ₗ[ℂ] E)
    (U : Set ℂ) : ℕ := Module.finrank ℂ (specSpace T U)

section Mult

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Submodule ℂ E} {T : D →ₗ[ℂ] E}

lemma Gen.zero (lam : ℂ) : ∀ k : ℕ, Gen T lam k 0
  | 0 => rfl
  | k + 1 => ⟨D.zero_mem, by
      have h : T ⟨0, D.zero_mem⟩ - lam • (0 : E) = 0 := by
        have h0 : (⟨0, D.zero_mem⟩ : D) = 0 := rfl
        rw [h0, map_zero, smul_zero, sub_zero]
      rw [h]; exact Gen.zero lam k⟩

lemma Gen.succ {lam : ℂ} : ∀ {k : ℕ} {u : E}, Gen T lam k u → Gen T lam (k + 1) u
  | 0, u, h => by have h' : u = 0 := h; rw [h']; exact Gen.zero lam 1
  | _ + 1, _, ⟨h1, h2⟩ => ⟨h1, Gen.succ h2⟩

lemma Gen.mono {lam : ℂ} {k l : ℕ} (hkl : k ≤ l) {u : E} (h : Gen T lam k u) : Gen T lam l u := by
  induction hkl with
  | refl => exact h
  | step _ ih => exact ih.succ

lemma Gen.add {lam : ℂ} : ∀ {k : ℕ} {u v : E}, Gen T lam k u → Gen T lam k v → Gen T lam k (u + v)
  | 0, u, v, h1, h2 => by
      have h1' : u = 0 := h1
      have h2' : v = 0 := h2
      rw [h1', h2', add_zero]; rfl
  | k + 1, u, v, ⟨h1, h2⟩, ⟨h3, h4⟩ => ⟨D.add_mem h1 h3, by
      have h : T ⟨u + v, D.add_mem h1 h3⟩ - lam • (u + v) = (T ⟨u, h1⟩ - lam • u) + (T ⟨v, h3⟩ - lam • v) := by
        have h0 : (⟨u + v, D.add_mem h1 h3⟩ : D) = ⟨u, h1⟩ + ⟨v, h3⟩ := rfl
        rw [h0, map_add]; module
      rw [h]; exact Gen.add h2 h4⟩

lemma Gen.smul {lam : ℂ} (c : ℂ) : ∀ {k : ℕ} {u : E}, Gen T lam k u → Gen T lam k (c • u)
  | 0, u, h1 => by
      have h1' : u = 0 := h1
      rw [h1', smul_zero]; rfl
  | k + 1, u, ⟨h1, h2⟩ => ⟨D.smul_mem c h1, by
      have h : T ⟨c • u, D.smul_mem c h1⟩ - lam • (c • u) = c • (T ⟨u, h1⟩ - lam • u) := by
        have h0 : (⟨c • u, D.smul_mem c h1⟩ : D) = c • ⟨u, h1⟩ := rfl
        rw [h0, map_smul]; module
      rw [h]; exact Gen.smul c h2⟩

/-- **The generalized eigenspace** `⋃_k ker (T − λ)^k`; its dimension is the algebraic multiplicity of `λ`. -/
def genSpace (T : D →ₗ[ℂ] E) (lam : ℂ) : Submodule ℂ E where
  carrier := {u | ∃ k, Gen T lam k u}
  zero_mem' := ⟨0, rfl⟩
  add_mem' := by
    rintro u v ⟨k, hk⟩ ⟨l, hl⟩
    exact ⟨max k l, (hk.mono (le_max_left _ _)).add (hl.mono (le_max_right _ _))⟩
  smul_mem' := by
    rintro c u ⟨k, hk⟩
    exact ⟨k, hk.smul c⟩

lemma genSpace_eq_bot_iff [CompleteSpace E] (lam : ℂ) : genSpace T lam = ⊥ ↔ lam ∈ nonEig T := by
  constructor
  · intro h u hu
    have h1 : (u : E) ∈ genSpace T lam := ⟨1, u.2, by
      have h2 : T ⟨u, u.2⟩ - lam • (u : E) = 0 := by rw [Subtype.coe_eta, hu, sub_self]
      rw [h2]; rfl⟩
    rw [h] at h1
    exact (Submodule.mem_bot ℂ).mp h1
  · intro h
    rw [Submodule.eq_bot_iff]
    rintro u ⟨k, hk⟩
    exact Gen.eq_zero h k u hk

/-- **`algCount` is the sum of the algebraic multiplicities**: when the spectral subspace is finite-dimensional there are
finitely many eigenvalues in `𝒰`, and `algCount T 𝒰 = Σ_λ dim ⋃_k ker (T − λ)^k`, the sum over these eigenvalues. -/
theorem algCount_eq_sum [CompleteSpace E] (U : Set ℂ) [FiniteDimensional ℂ (specSpace T U)] :
    ∃ F : Finset ℂ, (∀ lam, lam ∈ F ↔ lam ∈ U ∧ lam ∉ nonEig T) ∧
      algCount T U = ∑ lam ∈ F, Module.finrank ℂ (genSpace T lam) := by
  classical
  obtain ⟨W, hW⟩ : ∃ W, W = specSpace T U := ⟨_, rfl⟩
  have : FiniteDimensional ℂ W := by rw [hW]; infer_instance
  have hgW : ∀ lam ∈ U, genSpace T lam ≤ W := by
    rintro lam hl u ⟨k, hk⟩
    rw [hW]; exact Submodule.subset_span ⟨lam, hl, k, hk⟩
  have hWD : ∀ v ∈ W, v ∈ D := by
    have h : W ≤ D := by
      rw [hW]
      refine Submodule.span_le.mpr ?_
      rintro u ⟨lam, -, k, hk⟩
      cases k with
      | zero => have h0 : u = 0 := hk; rw [h0]; exact D.zero_mem
      | succ k => exact hk.1
    exact fun v hv => h hv
  have hTW' : ∀ v ∈ W, ∀ h : v ∈ D, T ⟨v, h⟩ ∈ W := by
    intro v hv
    have hv' := hv
    rw [hW] at hv'
    refine Submodule.span_induction (p := fun v _ => ∀ h : v ∈ D, T ⟨v, h⟩ ∈ W) ?_ ?_ ?_ ?_ hv'
    · rintro u ⟨lam, hl, k, hk⟩ h
      cases k with
      | zero =>
          have h0 : u = 0 := hk
          subst h0
          have h1 : (⟨0, h⟩ : D) = 0 := rfl
          rw [h1, map_zero]; exact W.zero_mem
      | succ k =>
          have h1 : T ⟨u, h⟩ = (T ⟨u, h⟩ - lam • u) + lam • u := by abel
          rw [h1]
          exact W.add_mem (hgW lam hl ⟨k, hk.2⟩) (W.smul_mem _ (hgW lam hl ⟨k + 1, hk⟩))
    · intro h
      have h1 : (⟨0, h⟩ : D) = 0 := rfl
      rw [h1, map_zero]; exact W.zero_mem
    · intro u v hu hv h1 h2 h
      have huD := hWD u (by rw [hW]; exact hu)
      have hvD := hWD v (by rw [hW]; exact hv)
      have h3 : (⟨u + v, h⟩ : D) = ⟨u, huD⟩ + ⟨v, hvD⟩ := rfl
      rw [h3, map_add]; exact W.add_mem (h1 huD) (h2 hvD)
    · intro c u hu h1 h
      have huD := hWD u (by rw [hW]; exact hu)
      have h3 : (⟨c • u, h⟩ : D) = c • ⟨u, huD⟩ := rfl
      rw [h3, map_smul]; exact W.smul_mem _ (h1 huD)
  have hTW : ∀ v (hv : v ∈ W), T ⟨v, hWD v hv⟩ ∈ W := fun v hv => hTW' v hv _
  let N : Module.End ℂ W :=
    { toFun := fun v => ⟨T ⟨v, hWD v v.2⟩, hTW v v.2⟩
      map_add' := fun v w => Subtype.ext (by
        show T ⟨(v + w : W), _⟩ = T ⟨v, _⟩ + T ⟨w, _⟩
        rw [← map_add]; rfl)
      map_smul' := fun c v => Subtype.ext (by
        show T ⟨(c • v : W), _⟩ = c • T ⟨v, _⟩
        rw [← map_smul]; rfl) }
  have hgen : ∀ (μ : ℂ) (k : ℕ) (v : W), ((N - algebraMap ℂ (Module.End ℂ W) μ) ^ k) v = 0 ↔ Gen T μ k (v : E) := by
    intro μ k
    induction k with
    | zero =>
        intro v
        rw [pow_zero]
        exact ⟨fun hv => congrArg Subtype.val hv, fun hv => Subtype.ext hv⟩
    | succ k ih =>
        intro v
        rw [pow_succ]
        have h1 := ih ((N - algebraMap ℂ (Module.End ℂ W) μ) v)
        exact ⟨fun hv => ⟨hWD v v.2, h1.mp hv⟩, fun hv => h1.mpr hv.2⟩
  have hmem : ∀ (μ : ℂ) (v : W), v ∈ N.maxGenEigenspace μ ↔ (v : E) ∈ genSpace T μ := fun μ v => by
    rw [Module.End.mem_maxGenEigenspace]
    exact exists_congr fun k => hgen μ k v
  have hmap : ∀ μ ∈ U, (N.maxGenEigenspace μ).map W.subtype = genSpace T μ := fun μ hμ => by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩; exact (hmem μ v).mp hv
    · intro hu; exact ⟨⟨u, hgW μ hμ hu⟩, (hmem μ _).mpr hu, rfl⟩
  have hrk : ∀ μ ∈ U, Module.finrank ℂ (N.maxGenEigenspace μ) = Module.finrank ℂ (genSpace T μ) := fun μ hμ => by
    rw [← hmap μ hμ]
    exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective W.subtype W.injective_subtype _)
  have hbot : ∀ μ ∈ U, (N.maxGenEigenspace μ = ⊥ ↔ μ ∈ nonEig T) := fun μ hμ => by
    rw [← genSpace_eq_bot_iff (T := T) μ, ← hmap μ hμ]
    exact ((Submodule.map_injective_of_injective W.injective_subtype).eq_iff' (Submodule.map_bot _)).symm
  have hind := N.independent_maxGenEigenspace
  have hfin := WellFoundedGT.finite_ne_bot_of_iSupIndep hind
  have hFfin : {lam : ℂ | lam ∈ U ∧ lam ∉ nonEig T}.Finite :=
    hfin.subset fun lam hl => fun h => hl.2 ((hbot lam hl.1).mp h)
  refine ⟨hFfin.toFinset, fun lam => hFfin.mem_toFinset, ?_⟩
  let A : hFfin.toFinset → Submodule ℂ W := fun lam => N.maxGenEigenspace lam
  have hA1 : iSupIndep A := hind.comp Subtype.val_injective
  have hA2 : iSup A = ⊤ := by
    have h1 : (iSup A).map W.subtype = (⊤ : Submodule ℂ W).map W.subtype := by
      rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_iSup]
      refine le_antisymm (iSup_le fun i => ?_) ?_
      · rintro _ ⟨v, -, rfl⟩; exact v.2
      · conv_lhs => rw [hW]
        refine Submodule.span_le.mpr ?_
        rintro u ⟨lam, hl, k, hk⟩
        by_cases hlam : lam ∈ nonEig T
        · have h0 : u = 0 := Gen.eq_zero hlam k u hk
          rw [h0]; exact Submodule.zero_mem _
        · have h2 : lam ∈ hFfin.toFinset := hFfin.mem_toFinset.mpr ⟨hl, hlam⟩
          have h3 : u ∈ (A ⟨lam, h2⟩).map W.subtype := by
            show u ∈ (N.maxGenEigenspace lam).map W.subtype
            rw [hmap lam hl]; exact ⟨k, hk⟩
          exact (le_iSup (fun i => (A i).map W.subtype) ⟨lam, h2⟩) h3
    exact Submodule.map_injective_of_injective W.injective_subtype h1
  have hA3 : DirectSum.IsInternal A := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top A).mpr ⟨hA1, hA2⟩
  have h4 := (LinearEquiv.ofBijective (DirectSum.coeLinearMap A) hA3).finrank_eq
  rw [Module.finrank_directSum] at h4
  unfold algCount
  rw [← hW, ← h4, ← Finset.sum_coe_sort hFfin.toFinset fun lam => Module.finrank ℂ (genSpace T lam)]
  exact Finset.sum_congr rfl fun i _ => hrk i ((hFfin.mem_toFinset.mp i.2).1)

end Mult

section Count

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- The Riesz projection of a block-diagonal family. -/
lemma proj_prodMap {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂] {m : ℕ} (C : Cycle m) {F₁ : ℂ → E₁ →L[ℂ] E₁}
    {F₂ : ℂ → E₂ →L[ℂ] E₂} (h₁ : ContinuousOn F₁ C.image) (h₂ : ContinuousOn F₂ C.image) :
    proj C (fun z => (F₁ z).prodMap (F₂ z)) = (proj C F₁).prodMap (proj C F₂) := by
  have h := C.int_clm (ContinuousLinearMap.prodMapL ℂ E₁ E₁ E₂ E₂) (h₁.prodMk h₂)
  have hp : C.int (fun z => (F₁ z, F₂ z)) = (C.int F₁, C.int F₂) :=
    Prod.ext (C.int_clm (ContinuousLinearMap.fst ℂ (E₁ →L[ℂ] E₁) (E₂ →L[ℂ] E₂)) (h₁.prodMk h₂))
      (C.int_clm (ContinuousLinearMap.snd ℂ (E₁ →L[ℂ] E₁) (E₂ →L[ℂ] E₂)) (h₁.prodMk h₂))
  rw [hp] at h
  have h' : C.int (fun z => (F₁ z).prodMap (F₂ z)) = (C.int F₁).prodMap (C.int F₂) := h.symm
  rw [proj, h']
  rfl

/-- `I − K` is invertible when `I − S` is (`K = A₁A₂`, `S = A₂A₁`). -/
lemma isUnit_one_sub_kOp (sr ME : Mult) {Γ Φ : 𝓗 →L[ℂ] 𝓗} (h : IsUnit (1 - schurOp sr ME Γ Φ)) :
    IsUnit (1 - kOp sr ME Γ Φ) := by
  obtain ⟨J, h1, h2⟩ := isUnit_iff_exists.mp h
  exact isUnit_iff_exists.mpr ⟨_, kOp_inverse_of_schur sr ME Γ Φ h1 h2⟩

@[simp] lemma specSpace_empty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Submodule ℂ E}
    (T : D →ₗ[ℂ] E) : specSpace T ∅ = ⊥ := by
  unfold specSpace
  rw [Submodule.span_eq_bot]
  rintro u ⟨lam, h, -⟩
  exact absurd h (notMem_empty _)

set_option maxHeartbeats 1600000 in
/-- **Lemma `centralv4:pole-count`** for a bounded region whose boundary is a finite family of closed `C¹` curves. If
`z − T`, `z − A` and `I − S(z)` are invertible on the boundary, then `z − 𝓛` is invertible there, and
`n_𝓛(𝒰) = n_T(𝒰) + n_A(𝒰) + wind_{∂𝒰}det₂(I − S(z))`, where each `n` counts algebraic multiplicity. The three spectral
subspaces are finite-dimensional, the determinant is holomorphic near the boundary (on the common resolvent set of `T`
and `A`), equal to `det₂(I − K(z))` there, and has no zero on the boundary. Nothing is assumed about its behavior at a
scalar pole in the interior. -/
theorem centralv4_pole_count_final (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hν : 0 < ν) (P : CoupledProfile)
    {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗} (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 P.Vm) (nonEig (commonLin ha hν1 hν2 P.Vm)) Φ)
    {m : ℕ} {C : Cycle m} {U : Set ℂ} (hB : IsBoundary C U)
    (hA : frontier U ⊆ nonEig (ouGenLin ha)) (hT : frontier U ⊆ nonEig (commonLin ha hν1 hν2 P.Vm))
    (hunit : ∀ z ∈ frontier U, IsUnit (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z))) :
    frontier U ⊆ nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν)) ∧
      (∀ z ∈ frontier U, IsUnit (1 - kOp (P.Sr hν) P.ME (Γ z) (Φ z))) ∧
      IsOpen (nonEig (ouGenLin ha) ∩ nonEig (commonLin ha hν1 hν2 P.Vm)) ∧
      DifferentiableOn ℂ (fun z => det2 (hermiteBasis ha) (schurOp (P.Sr hν) P.ME (Γ z) (Φ z)))
        (nonEig (ouGenLin ha) ∩ nonEig (commonLin ha hν1 hν2 P.Vm)) ∧
      (∀ z ∈ nonEig (ouGenLin ha) ∩ nonEig (commonLin ha hν1 hν2 P.Vm),
        det2 (hermiteBasis ha) (kOp (P.Sr hν) P.ME (Γ z) (Φ z)) =
          det2 (hermiteBasis ha) (schurOp (P.Sr hν) P.ME (Γ z) (Φ z))) ∧
      (∀ z ∈ frontier U, det2 (hermiteBasis ha) (schurOp (P.Sr hν) P.ME (Γ z) (Φ z)) ≠ 0) ∧
      FiniteDimensional ℂ (specSpace (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν)) U) ∧
      FiniteDimensional ℂ (specSpace (commonLin ha hν1 hν2 P.Vm) U) ∧
      FiniteDimensional ℂ (specSpace (ouGenLin ha) U) ∧
      (algCount (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν)) U : ℂ) =
        algCount (commonLin ha hν1 hν2 P.Vm) U + algCount (ouGenLin ha) U +
          C.windOf (fun z => det2 (hermiteBasis ha) (schurOp (P.Sr hν) P.ME (Γ z) (Φ z))) := by
  obtain ⟨b, hb⟩ : ∃ b, b = hermiteBasis ha := ⟨_, rfl⟩
  -- the scalar resolvents are holomorphic and compact
  obtain ⟨Γ₀, HΓ₀, hΓ₀d, hΓo, hΓ₀c⟩ := thermal_resolvent_family ha
  obtain ⟨Φ₀, HΦ₀, hΦ₀d, hΦo, hΦ₀c⟩ := fuel_resolvent_family ha hν1 hν2 P.Vm
  obtain ⟨R, HR, hRd, hRo, hRc⟩ := coupled_resolvent ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν)
  have hΓe : EqOn Γ Γ₀ (nonEig (ouGenLin ha)) := fun z hz => HΓ.eq_of_isResolventOn HΓ₀ hz
  have hΦe : EqOn Φ Φ₀ (nonEig (commonLin ha hν1 hν2 P.Vm)) := fun z hz => HΦ.eq_of_isResolventOn HΦ₀ hz
  have hΓd : DifferentiableOn ℂ Γ (nonEig (ouGenLin ha)) := hΓ₀d.congr hΓe
  have hΦd : DifferentiableOn ℂ Φ (nonEig (commonLin ha hν1 hν2 P.Vm)) := hΦ₀d.congr hΦe
  -- everything along the cycle
  have hΓS : C.image ⊆ nonEig (ouGenLin ha) := by rw [hB.image_eq]; exact hA
  have hΦS : C.image ⊆ nonEig (commonLin ha hν1 hν2 P.Vm) := by rw [hB.image_eq]; exact hT
  have hunitC : ∀ z ∈ C.image, IsUnit (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z)) := by rw [hB.image_eq]; exact hunit
  obtain ⟨V, hV⟩ : ∃ V, V = nonEig (ouGenLin ha) ∩ nonEig (commonLin ha hν1 hν2 P.Vm) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℂ → 𝓗 →L[ℂ] 𝓗, S = fun z => schurOp (P.Sr hν) P.ME (Γ z) (Φ z) := ⟨_, rfl⟩
  have hSz : ∀ z, S z = schurOp (P.Sr hν) P.ME (Γ z) (Φ z) := fun z => by rw [hS]
  have hVo : IsOpen V := by rw [hV]; exact hΓo.inter hΦo
  have hSV : C.image ⊆ V := fun z hz => by rw [hV]; exact ⟨hΓS hz, hΦS hz⟩
  have hV1 : ∀ z ∈ V, z ∈ nonEig (ouGenLin ha) := fun z hz => by rw [hV] at hz; exact hz.1
  have hV2 : ∀ z ∈ V, z ∈ nonEig (commonLin ha hν1 hν2 P.Vm) := fun z hz => by rw [hV] at hz; exact hz.2
  have hRS : C.image ⊆ nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν)) := fun z hz =>
    mem_nonEig_coupled_of_schur P ha hν1 hν2 hν HΓ HΦ (hΓS hz) (hΦS hz) (hunitC z hz)
  -- Hilbert–Schmidt continuity
  have h1re : -(a / 8) ≤ (1 : ℂ).re := by simp; linarith
  have h1Γ : (1 : ℂ) ∈ nonEig (ouGenLin ha) := mem_nonEig_ouGenLin ha h1re one_ne_zero
  have hΓhs0 : IsHS b (Γ 1) := by rw [hb]; exact isHS_thermal_resolvent ha HΓ h1Γ h1re one_ne_zero
  have hΓhsV : HSContinuousOn b Γ V :=
    hsContinuousOn_resolvent b HΓ h1Γ hΓhs0 hV1 (hΓd.continuousOn.mono hV1)
  have hΦcV : ContinuousOn Φ V := hΦd.continuousOn.mono hV2
  have hShsV : HSContinuousOn b S V := by
    have h1 : HSContinuousOn b (fun z => ((P.Sr hν).op : 𝓗 →L[ℂ] 𝓗) *
          (Γ z * ((1 - (P.ME.op : 𝓗 →L[ℂ] 𝓗) * Φ z) * ((P.Sr hν).op : 𝓗 →L[ℂ] 𝓗)))) V :=
      (hΓhsV.mul_right _ ((continuousOn_const.sub
        (continuousOn_const.mul hΦcV)).mul continuousOn_const)).mul_left _ continuousOn_const
    exact h1.congr_ct _ fun z _ => by rw [hSz]; exact schurOp_eq_assoc (P.Sr hν) P.ME (Γ z) (Φ z)
  have hSd : ∀ z ∈ V, HasDerivAt S (schurDeriv (P.Sr hν) P.ME (Γ z) (Φ z)) z := fun z hz => by
    rw [hS]
    exact schurOp_hasDerivAt (P.Sr hν) P.ME (HΓ.hasDerivAt_of_differentiableOn hΓo hΓd (hV1 z hz))
      (HΦ.hasDerivAt_of_differentiableOn hΦo hΦd (hV2 z hz))
  have hdet0 := (det2_differentiableOn b hVo hSd hShsV).1
  have hKS : ∀ z ∈ V, det2 b (kOp (P.Sr hν) P.ME (Γ z) (Φ z)) = det2 b (S z) := fun z hz => by
    rw [hSz, hb]
    exact det2_kOp_eq_schurOp ha (P.Sr hν) P.ME (by have h2 := hΓhsV.1 z hz; rwa [hb] at h2)
  rw [← hb, ← hV, ← hB.image_eq]
  simp only [← hSz]
  -- a region without boundary is empty
  rcases C.image.eq_empty_or_nonempty with hemp | ⟨z₀, hz₀⟩
  · have hU : U = ∅ := by
      have h1 : IsClopen U := isClopen_iff_frontier_eq_empty.mpr (hB.image_eq ▸ hemp)
      rcases isClopen_iff.mp h1 with h2 | h2
      · exact h2
      · exact absurd (h2 ▸ hB.bounded) (NormedSpace.unbounded_univ ℝ ℂ)
    have hw : C.windOf (fun z => det2 b (S z)) = 0 := by
      rw [Cycle.windOf, C.int_congr (F₂ := fun _ => 0) (by rw [hemp]; exact eqOn_empty _ _)]
      simp [Cycle.int]
    unfold algCount
    rw [hw, hU, hemp, specSpace_empty, specSpace_empty, specSpace_empty]
    refine ⟨empty_subset _, fun z hz => absurd hz (notMem_empty _), hVo, hdet0, hKS, fun z hz => absurd hz (notMem_empty _),
      inferInstance, inferInstance, inferInstance, ?_⟩
    simp
  have hΦhs0 : IsHS b (Φ z₀) := by rw [hb]; exact isHS_fuel_resolvent ha hν1 hν2 P.Vm HΦ (hΦS hz₀)
  have hΦhsV : HSContinuousOn b Φ V :=
    hsContinuousOn_resolvent b HΦ (hΦS hz₀) hΦhs0 hV2 (hΦd.continuousOn.mono hV2)
  have hΓhsS : HSContinuousOn b Γ C.image := hΓhsV.mono _ hSV
  have hΦhsS : HSContinuousOn b Φ C.image := hΦhsV.mono _ hSV
  have hSc : ContinuousOn S C.image := (hShsV.continuousOn _).mono hSV
  have hunitS : ∀ z ∈ C.image, IsUnit (1 - S z) := fun z hz => by rw [hSz]; exact hunitC z hz
  have hJc : ContinuousOn (fun z => Ring.inverse (1 - S z)) C.image := by
    intro z hz
    have hu := hunitS z hz
    have h1 : ContinuousWithinAt (fun w => 1 - S w) C.image z := continuousWithinAt_const.sub (hSc z hz)
    have h2 := NormedRing.inverse_continuousAt hu.unit
    rw [hu.unit_spec] at h2
    exact ContinuousAt.comp_continuousWithinAt (f := fun w => 1 - S w) (x := z) h2 h1
  simp only [hSz] at hJc
  obtain ⟨h11', h22', hS'tc⟩ := tc_blocks_abstract b hΓhsS hΦhsS hJc ((P.Sr hν).op) (P.ME.op) (P.Bm.op) ((P.Cm hν).op)
  have h11 : TCContinuousOn b (fun z => blk₁₁ (R z - (Φ z).prodMap (Γ z))) C.image :=
    h11'.congr_ct _ fun z hz => by
      rw [(coupled_resolvent_blocks P ha hν1 hν2 hν HΓ HΦ HR (hΓS hz) (hΦS hz) (hRS hz) (hunitC z hz)).1, aOneF_eq]
  have h22 : TCContinuousOn b (fun z => blk₂₂ (R z - (Φ z).prodMap (Γ z))) C.image :=
    h22'.congr_ct _ fun z hz => by
      rw [(coupled_resolvent_blocks P ha hν1 hν2 hν HΓ HΦ HR (hΓS hz) (hΦS hz) (hRS hz) (hunitC z hz)).2, aOneF_eq]
  obtain ⟨-, hdet_ne, hwind_eq⟩ := det2_wind_cycle b C hVo hSV hSd hShsV hunitS (hS'tc.congr_ct _ fun _ _ => rfl)
  -- the three Riesz projections
  have hΓcS : ContinuousOn Γ C.image := hΓd.continuousOn.mono hΓS
  have hΦcS : ContinuousOn Φ C.image := hΦd.continuousOn.mono hΦS
  have hRcS : ContinuousOn R C.image := hRd.continuousOn.mono hRS
  have hRDc : ContinuousOn (fun z => (Φ z).prodMap (Γ z)) C.image := by
    have hL := (ContinuousLinearMap.prodMapL ℂ 𝓗 𝓗 𝓗 𝓗).continuous.comp_continuousOn (hΦcS.prodMk hΓcS)
    exact hL.congr fun _ _ => rfl
  have hΦk : IsCompactOperator (Φ z₀) := by rw [hΦe (hΦS hz₀)]; exact hΦ₀c z₀
  have hΓk : IsCompactOperator (Γ z₀) := by rw [hΓe (hΓS hz₀)]; exact hΓ₀c z₀
  obtain ⟨hPP, hfinR, hrgR⟩ := cycle_proj_package HR hRo hRd (hRS hz₀) (hRc z₀) hB hRS
  obtain ⟨hPΦ, hfinΦ, hrgΦ⟩ := cycle_proj_package HΦ hΦo hΦd (hΦS hz₀) hΦk hB hΦS
  obtain ⟨hPΓ, hfinΓ, hrgΓ⟩ := cycle_proj_package HΓ hΓo hΓd (hΓS hz₀) hΓk hB hΓS
  have hP₀ : proj C (fun z => (Φ z).prodMap (Γ z)) = (proj C Φ).prodMap (proj C Γ) := proj_prodMap C hΦcS hΓcS
  have hP₀P₀ : proj C (fun z => (Φ z).prodMap (Γ z)) * proj C (fun z => (Φ z).prodMap (Γ z)) =
      proj C (fun z => (Φ z).prodMap (Γ z)) := by
    rw [hP₀]
    refine ContinuousLinearMap.ext fun p => ?_
    obtain ⟨p1, p2⟩ := p
    exact Prod.ext (congrArg (fun T : 𝓗 →L[ℂ] 𝓗 => T p1) hPΦ) (congrArg (fun T : 𝓗 →L[ℂ] 𝓗 => T p2) hPΓ)
  have hrank₀ : Module.finrank ℂ (LinearMap.range (proj C (fun z => (Φ z).prodMap (Γ z)) : 𝓗 × 𝓗 →ₗ[ℂ] 𝓗 × 𝓗)) =
        Module.finrank ℂ (LinearMap.range (proj C Φ : 𝓗 →ₗ[ℂ] 𝓗)) +
          Module.finrank ℂ (LinearMap.range (proj C Γ : 𝓗 →ₗ[ℂ] 𝓗)) := by
    rw [hP₀, finrank_range_prodMap]
  have hfin₀ : FiniteDimensional ℂ (LinearMap.range
      (proj C (fun z => (Φ z).prodMap (Γ z)) : 𝓗 × 𝓗 →ₗ[ℂ] 𝓗 × 𝓗)) := by
    rw [hP₀]; exact finiteDimensional_range_prodMap hfinΦ hfinΓ
  have hformula := rank_sub_rank_cycle b C hRcS hRDc (P := proj C R) (P₀ := proj C (fun z => (Φ z).prodMap (Γ z)))
    rfl rfl hPP hP₀P₀ hfinR hfin₀ h11 h22
  have hbtr : EqOn (fun z => btr₂ b (R z - (Φ z).prodMap (Γ z)))
      (fun z => -btr b (Ring.inverse (1 - S z) * schurDeriv (P.Sr hν) P.ME (Γ z) (Φ z))) C.image := fun z hz => by
    have h1 := btr₂_coupled_eq P ha hν1 hν2 hν HΓ HΦ HR (hΓS hz) (hΦS hz) (hRS hz) (hunitC z hz) (by
      have h2 := hΓhsS.1 z hz
      rwa [hb] at h2)
    dsimp only
    rw [hSz, hb]
    exact h1
  rw [hrank₀, C.int_congr hbtr] at hformula
  push_cast at hformula
  rw [← hwind_eq] at hformula
  have e1 : specSpace (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν)) U =
      LinearMap.range (proj C R : 𝓗 × 𝓗 →ₗ[ℂ] 𝓗 × 𝓗) := hrgR.symm
  have e2 : specSpace (commonLin ha hν1 hν2 P.Vm) U = LinearMap.range (proj C Φ : 𝓗 →ₗ[ℂ] 𝓗) := hrgΦ.symm
  have e3 : specSpace (ouGenLin ha) U = LinearMap.range (proj C Γ : 𝓗 →ₗ[ℂ] 𝓗) := hrgΓ.symm
  unfold algCount
  rw [e1, e2, e3]
  refine ⟨hRS, fun z hz => isUnit_one_sub_kOp _ _ (hunitC z hz), hVo, hdet0, hKS, hdet_ne, hfinR, hfinΦ, hfinΓ, ?_⟩
  linear_combination hformula

/-- **The count formula with the algebraic multiplicities written out**: there are finitely many eigenvalues of `𝓛`, `T`
and `A` in `𝒰`, and the sums of their algebraic multiplicities satisfy the formula of `centralv4_pole_count_final`. -/
theorem centralv4_pole_count_multiplicities (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hν : 0 < ν) (P : CoupledProfile)
    {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗} (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 P.Vm) (nonEig (commonLin ha hν1 hν2 P.Vm)) Φ)
    {m : ℕ} {C : Cycle m} {U : Set ℂ} (hB : IsBoundary C U)
    (hA : frontier U ⊆ nonEig (ouGenLin ha)) (hT : frontier U ⊆ nonEig (commonLin ha hν1 hν2 P.Vm))
    (hunit : ∀ z ∈ frontier U, IsUnit (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z))) :
    ∃ FL FT FA : Finset ℂ,
      (∀ lam, lam ∈ FL ↔ lam ∈ U ∧ lam ∉ nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))) ∧
      (∀ lam, lam ∈ FT ↔ lam ∈ U ∧ lam ∉ nonEig (commonLin ha hν1 hν2 P.Vm)) ∧
      (∀ lam, lam ∈ FA ↔ lam ∈ U ∧ lam ∉ nonEig (ouGenLin ha)) ∧
      ((∑ lam ∈ FL, Module.finrank ℂ (genSpace (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν)) lam) : ℕ) : ℂ) =
        ((∑ lam ∈ FT, Module.finrank ℂ (genSpace (commonLin ha hν1 hν2 P.Vm) lam) : ℕ) : ℂ) +
          ((∑ lam ∈ FA, Module.finrank ℂ (genSpace (ouGenLin ha) lam) : ℕ) : ℂ) +
          C.windOf (fun z => det2 (hermiteBasis ha) (schurOp (P.Sr hν) P.ME (Γ z) (Φ z))) := by
  obtain ⟨-, -, -, -, -, -, f1, f2, f3, h⟩ := centralv4_pole_count_final ha hν1 hν2 hν P HΓ HΦ hB hA hT hunit
  obtain ⟨FL, hL1, hL2⟩ := algCount_eq_sum (T := coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν)) U
  obtain ⟨FT, hT1, hT2⟩ := algCount_eq_sum (T := commonLin ha hν1 hν2 P.Vm) U
  obtain ⟨FA, hA1, hA2⟩ := algCount_eq_sum (T := ouGenLin ha) U
  refine ⟨FL, FT, FA, hL1, hT1, hA1, ?_⟩
  rw [← hL2, ← hT2, ← hA2]
  exact h

end Count

section Circle

/-- The circle of radius `r` about `c`, run through once. -/
noncomputable def circleCycle (c : ℂ) (r : ℝ) : Cycle 1 where
  γ := fun _ t => circleMap c r (2 * π * t)
  γ' := fun _ t => (2 * π : ℝ) • (circleMap 0 r (2 * π * t) * I)
  deriv := fun _ t _ => by
    have h1 : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by simpa using (hasDerivAt_id t).const_mul (2 * π)
    exact (hasDerivAt_circleMap c r (2 * π * t)).scomp t h1
  cont := fun _ => by
    refine Continuous.continuousOn ?_
    exact (((continuous_circleMap 0 r).comp (continuous_const.mul continuous_id)).mul continuous_const).const_smul (2 * π)
  closed := fun _ => by simp [circleMap]

lemma circleCycle_int {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] (c : ℂ) (r : ℝ) (F : ℂ → G) :
    (circleCycle c r).int F = ∮ z in C(c, r), F z := by
  have h1 := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun θ => _root_.deriv (circleMap c r) θ • F (circleMap c r θ)) (2 * π)
  rw [mul_zero, mul_one] at h1
  rw [circleIntegral, ← h1, Cycle.int, Fin.sum_univ_one, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  show ((2 * π : ℝ) • (circleMap 0 r (2 * π * t) * I)) • F (circleMap c r (2 * π * t)) = _
  rw [deriv_circleMap, smul_assoc]

lemma circleCycle_image (c : ℂ) {r : ℝ} (hr : 0 ≤ r) : (circleCycle c r).image = sphere c r := by
  apply Subset.antisymm
  · rintro _ hz
    obtain ⟨j, t, -, rfl⟩ := mem_iUnion.mp hz
    exact circleMap_mem_sphere c hr _
  · intro z hz
    have h1 : z ∈ circleMap c r '' Ioc 0 (2 * π) := by rw [image_circleMap_Ioc, abs_of_nonneg hr]; exact hz
    obtain ⟨θ, hθ, rfl⟩ := h1
    refine mem_iUnion.mpr ⟨0, θ / (2 * π), ⟨by have := hθ.1; positivity, ?_⟩, ?_⟩
    · rw [div_le_one Real.two_pi_pos]; exact hθ.2
    · show circleMap c r (2 * π * (θ / (2 * π))) = circleMap c r θ
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']

/-- **A circle is the positively oriented boundary of its disc.** -/
theorem isBoundary_circle (c : ℂ) {r : ℝ} (hr : 0 < r) : IsBoundary (circleCycle c r) (ball c r) where
  isOpen := isOpen_ball
  bounded := isBounded_ball
  image_eq := by rw [circleCycle_image c hr.le, frontier_ball c hr.ne']
  wind_in := fun z hz => by
    rw [Cycle.wind, circleCycle_int, circleIntegral.integral_sub_inv_of_mem_ball hz, inv_mul_cancel₀ two_pi_I_ne]
  wind_out := fun z hz => by
    rw [closure_ball c hr.ne', mem_closedBall, not_le] at hz
    have h1 : (circleCycle c r).int (fun w => (w - z)⁻¹) = 0 := by
      refine (circleCycle c r).int_ball (c := c) (r := dist z c) (fun w hw => ?_) ?_
      · have hne : w - z ≠ 0 := sub_ne_zero.mpr fun h => by rw [h, mem_ball] at hw; exact lt_irrefl _ hw
        exact ((differentiableAt_id.sub_const z).inv hne).differentiableWithinAt
      · rw [circleCycle_image c hr.le]
        exact sphere_subset_closedBall.trans (closedBall_subset_ball hz)
    rw [Cycle.wind, h1, mul_zero]

/-- The family `C₁` together with the curves of `C₂` run through backwards. -/
noncomputable def Cycle.minus {m n : ℕ} (C₁ : Cycle m) (C₂ : Cycle n) : Cycle (m + n) where
  γ := Fin.addCases C₁.γ fun j t => C₂.γ j (1 - t)
  γ' := Fin.addCases C₁.γ' fun j t => -C₂.γ' j (1 - t)
  deriv := by
    refine fun j => Fin.addCases (fun j t ht => ?_) (fun j t ht => ?_) j
    · simp only [Fin.addCases_left]; exact C₁.deriv j t ht
    · simp only [Fin.addCases_right]
      have h1 := C₂.deriv j (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have h2 : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by simpa using (hasDerivAt_id t).const_sub 1
      exact (h1.scomp t h2).congr_deriv (by simp)
  cont := by
    refine fun j => Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.addCases_left]; exact C₁.cont j
    · simp only [Fin.addCases_right]
      have hm : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht =>
        ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
      exact ((C₂.cont j).comp (continuous_const.sub continuous_id).continuousOn hm).neg
  closed := by
    refine fun j => Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.addCases_left]; exact C₁.closed j
    · simp only [Fin.addCases_right, sub_self, sub_zero]; exact (C₂.closed j).symm

lemma Cycle.minus_image {m n : ℕ} (C₁ : Cycle m) (C₂ : Cycle n) : (C₁.minus C₂).image = C₁.image ∪ C₂.image := by
  ext z
  constructor
  · intro hz
    obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.mp hz
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · left
      have h : (C₁.minus C₂).γ (Fin.castAdd n j) t = C₁.γ j t := by simp [Cycle.minus]
      rw [h]; exact C₁.mem_image j ht
    · right
      have h : (C₁.minus C₂).γ (Fin.natAdd m j) t = C₂.γ j (1 - t) := by simp [Cycle.minus]
      rw [h]; exact C₂.mem_image j ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · rintro (hz | hz)
    · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.mp hz
      have h : (C₁.minus C₂).γ (Fin.castAdd n j) t = C₁.γ j t := by simp [Cycle.minus]
      rw [← h]; exact (C₁.minus C₂).mem_image _ ht
    · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.mp hz
      have h : (C₁.minus C₂).γ (Fin.natAdd m j) (1 - t) = C₂.γ j t := by simp [Cycle.minus]
      rw [← h]; exact (C₁.minus C₂).mem_image _ ⟨by linarith [ht.2], by linarith [ht.1]⟩

lemma Cycle.minus_int {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] {m n : ℕ} (C₁ : Cycle m) (C₂ : Cycle n)
    (F : ℂ → G) : (C₁.minus C₂).int F = C₁.int F - C₂.int F := by
  unfold Cycle.int
  rw [Fin.sum_univ_add, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Cycle.minus, Fin.addCases_left]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Cycle.minus, Fin.addCases_right]
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) (fun t => C₂.γ' j t • F (C₂.γ j t)) 1
    rw [sub_self, sub_zero] at h
    rw [← h, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ => neg_smul _ _

/-- **Regions with several boundary components**: if `closure 𝒱 ⊆ 𝒰` and `𝒱` is the interior of its closure, then the
boundary of `𝒰 ∖ closure 𝒱`, positively oriented, is `∂𝒰 − ∂𝒱`. -/
theorem IsBoundary.diff {m n : ℕ} {C₁ : Cycle m} {C₂ : Cycle n} {U V : Set ℂ} (h₁ : IsBoundary C₁ U)
    (h₂ : IsBoundary C₂ V) (hVU : closure V ⊆ U) (hreg : interior (closure V) = V) :
    IsBoundary (C₁.minus C₂) (U \ closure V) := by
  have hw : ∀ z, (C₁.minus C₂).wind z = C₁.wind z - C₂.wind z := fun z => by
    rw [Cycle.wind, Cycle.minus_int, mul_sub]; rfl
  have hop : IsOpen (U \ closure V) := h₁.isOpen.sdiff isClosed_closure
  have hfr : frontier (U \ closure V) = frontier U ∪ frontier V := by
    rw [hop.frontier_eq, h₁.isOpen.frontier_eq, h₂.isOpen.frontier_eq]
    ext z
    constructor
    · rintro ⟨h3, h4⟩
      by_cases hzU : z ∈ U
      · have h5 : z ∈ closure V := by by_contra h; exact h4 ⟨hzU, h⟩
        refine Or.inr ⟨h5, fun h6 => ?_⟩
        obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.mp h3 V h₂.isOpen h6
        exact hw2.2 (subset_closure hw1)
      · exact Or.inl ⟨closure_mono sdiff_subset h3, hzU⟩
    · rintro (⟨h3, h4⟩ | ⟨h3, h4⟩)
      · refine ⟨?_, fun h => h4 h.1⟩
        have h5 : z ∈ (closure V)ᶜ := fun h => h4 (hVU h)
        have h6 := isClosed_closure.isOpen_compl.inter_closure ⟨h5, h3⟩
        rwa [inter_comm, ← sdiff_eq] at h6
      · refine ⟨?_, fun h => h.2 h3⟩
        have h5 : z ∈ closure ((closure V)ᶜ) := by rw [closure_compl, hreg]; exact h4
        have h6 := h₁.isOpen.inter_closure ⟨hVU h3, h5⟩
        rwa [← sdiff_eq] at h6
  refine ⟨h₁.isOpen.sdiff isClosed_closure, h₁.bounded.subset sdiff_subset, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · rw [Cycle.minus_image, h₁.image_eq, h₂.image_eq, hfr]
  · rw [hw, h₁.wind_in z hz.1, h₂.wind_out z hz.2, sub_zero]
  · have hz1 : z ∉ frontier U := fun h => hz (frontier_subset_closure (hfr ▸ Or.inl h))
    have hz2 : z ∉ frontier V := fun h => hz (frontier_subset_closure (hfr ▸ Or.inr h))
    rw [hw]
    by_cases h3 : z ∈ closure U
    · have hzU : z ∈ U := by by_contra h; exact hz1 (by rw [h₁.isOpen.frontier_eq]; exact ⟨h3, h⟩)
      have hzV' : z ∈ closure V := by by_contra h; exact hz (subset_closure ⟨hzU, h⟩)
      have hzV : z ∈ V := by by_contra h; exact hz2 (by rw [h₂.isOpen.frontier_eq]; exact ⟨hzV', h⟩)
      rw [h₁.wind_in z hzU, h₂.wind_in z hzV, sub_self]
    · rw [h₁.wind_out z h3, h₂.wind_out z fun h => h3 (subset_closure (hVU h)), sub_self]

end Circle

end ThermoBlowup.PoleCycle
