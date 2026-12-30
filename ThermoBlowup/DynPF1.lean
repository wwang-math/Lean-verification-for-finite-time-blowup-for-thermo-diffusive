/-
Copyright (c) 2026. All rights reserved.

# Track E0, Part (a): Canonical ProfileFamily Construction (`DynPF1.lean`)

Constructs the canonical profile family `canonPF'` directly from Track R's `Canon.*` objects
(`Canon1.lean`) and the snapshot Parts I–IV spectral and semigroup theorems (`SpecChain10`,
`CentralSp5`, `AmpFamilyStated`, `SemigroupAug`), together with:

1. **Abstract tools**:
   - `rieszP_eq_of_ball_subset_no_eig`: generalized ball-containment invariance of Riesz
     projections (for non-concentric discs `closedBall c₁ r₁ ⊆ ball c₂ r₂`);
   - `eigenvalue_unique_of_rank_one_riesz`: uniqueness of eigenvalues inside any rank-one Riesz
     disc;
   - `exists_real_eigen_of_coupledOp` & `ouRep_im_eq_zero_of_star_eq`: real eigenvectors of
     `coupledOp` for real eigenvalues and pointwise reality of `ouRep`;
   - Exact `Canon.*` ↔ `Dyn.*` identifications: `refColAt = Canon.Fa`,
     `R10.pinCLM ... (profW' ν β) = Canon.pin`, and `refColAt ∈ (ouDomain ha).prod (ouDomain ha)`.
2. **Canonical five-mode package `FiveModeData'` & `ProfileFamily'`** (documented under
   CHANGED STATEMENTS in `NOTES_E0.md`):
   - Uses the Hilbert-unit + `HasCanonSign` + `star` normalizations of `Canon1.lean` for
     `{.weak, .frame1, .frame2, .fast}` and `ouRep ha (φ_amp).1 0 = 1` for `.amp`, avoiding
     both the `Prod` sup-norm mismatch and the circular Part VIIB requirement `c_1 = c_2 = 1`
     (`uc8:pinned`) in `DynStmt2.FiveModeDataOn`.
   - Exposes all `DynStmt2.FiveModeData` derived operators (`ellCLM`, `artOp`, `augLinOp`,
     `augSemigroup`, `phiU/V`, `pinCoeff`, `chiU/V/X2`, `projCentral`, `projComp`, `sigmaRow`,
     `psiFn`, `sigmaFn`, `deltaG`, `kMode`, `PhiAug`, `PsiAug`, `projUnstable`, `projStable`,
     `splitKernel`, `causalKernel`, `modeRedInv`), plus natural outer columns/rows
     `PhiNat`, `ellNat` matching `Canon.Phi1/2/F` and `Canon.ell1/2/F`.
3. **Exact lossless bridge `FiveModeData'.toFiveModeData` & `ProfileFamily'.toProfileFamily`**:
   - Given frame-pin nonvanishing `pinCoeff .frame1 ≠ 0 ∧ pinCoeff .frame2 ≠ 0` (output of
     `uc8:pinned`), rescales `.weak`/`.fast` by `‖φ‖⁻¹` and `.frame1`/`.frame2` by `c_j⁻¹` to
     produce a genuine `DynStmt2.ProfileFamily`, preserving every scaling-invariant object
     (`eig`, `rad`, `centralRad`, `projCentral`, `projComp`, `artOp`, `augLinOp`, `resB`,
     `augSemigroup`, `sigmaRow`, `deltaG`, `projUnstable`, `projStable`, `splitKernel`,
     `causalKernel`, `modeRedInv`).
4. **Unconditional `canonPF'`**:
   - Built for every `ν` with `1 < ν⁻¹ < 1 + canonEpsStar` and every `IsPinWeight wPin`, over
     `[canonBetaMin ν, ∞)`, with every field directly equal to `Canon.*` and exact
     identification lemmas `canonPF'_eig_eq_canon`, `canonPF'_riesz_eq_canon`,
     `canonPF'_phi_eq_canon`, `canonPF'_psi_eq_canon`, `canonPF'_PhiNat_eq_canon`,
     `canonPF'_ellNat_eq_canon`, `canonPF'_ellCLM_eq_canonPin`.
-/
import ThermoBlowup.Canon1
import ThermoBlowup.DynStmt2
import ThermoBlowup.CentralSp5
import ThermoBlowup.AmpFamilyStated
import ThermoBlowup.SemigroupAug

open Real Set Filter Topology MeasureTheory Metric Complex
open ThermoBlowup.Wave2
open scoped ComplexConjugate InnerProductSpace

namespace ThermoBlowup.Dyn.PF

/-! ### Section 1: Generalized Riesz-ball invariance, real eigenvectors, and `Canon` ↔ `Dyn` bridge -/

section AbstractTools

/-- **Generalized ball-containment invariance of Riesz projections**: if `0 < r₁`, `0 < r₂`, both
circles `sphere c₁ r₁` and `sphere c₂ r₂` lie in `U`, `closedBall c₁ r₁ ⊆ ball c₂ r₂`, and every
eigenvalue of `T` inside `ball c₂ r₂` actually lies inside `ball c₁ r₁`, then
`rieszP R c₂ r₂ = rieszP R c₁ r₁`. -/
theorem rieszP_eq_of_ball_subset_no_eig
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}
    (H : IsResolventOn T U R) (hU : IsOpen U) (hRd : DifferentiableOn ℂ R U)
    (hcpt : ∀ z, IsCompactOperator (R z)) {c₁ c₂ : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hS₁ : sphere c₁ r₁ ⊆ U) (hS₂ : sphere c₂ r₂ ⊆ U)
    (hcb : closedBall c₁ r₁ ⊆ ball c₂ r₂)
    (hloc : ∀ (u : D) (lam : ℂ), (u : E) ≠ 0 → T u = lam • (u : E) →
      dist lam c₂ < r₂ → dist lam c₁ < r₁) :
    rieszP R c₂ r₂ = rieszP R c₁ r₁ := by
  have hRc₁ := hRd.continuousOn.mono hS₁
  have hRc₂ := hRd.continuousOn.mono hS₂
  obtain ⟨hid₁, -, -, hm₁, hcomm₁, hin₁, hout₁⟩ := riesz_package H hU hRd hcpt hr₁ hS₁
  obtain ⟨hid₂, -, -, hm₂, hcomm₂, hin₂, hout₂⟩ := riesz_package H hU hRd hcpt hr₂ hS₂
  let P₁ := rieszP R c₁ r₁
  let P₂ := rieszP R c₂ r₂
  have a1 : P₂ * P₁ = P₁ := rieszP_mul_of_outside H hr₂.le hr₁.le hS₂ hS₁ hRc₂ hRc₁ hcb
  have b1 : P₁ * P₂ = P₁ := rieszP_mul_of_inside H hr₁.le hr₂.le hS₁ hS₂ hRc₁ hRc₂ hcb
  let Q := P₂ - P₁
  have hQQ : Q * Q = Q := by
    have : Q * Q = P₂ * P₂ - P₂ * P₁ - (P₁ * P₂ - P₁ * P₁) := by dsimp only [Q]; noncomm_ring
    rw [this, hid₂, hid₁, a1, b1]; dsimp only [Q]; abel
  have hcQ : IsCompactOperator Q := by
    have h1 := rieszP_compact H hr₁.le hS₁ hRc₁ (hS₁ (circleMap_mem_sphere c₁ hr₁.le 0)) (hcpt _)
    have h2 := rieszP_compact H hr₂.le hS₂ hRc₂ (hS₂ (circleMap_mem_sphere c₂ hr₂.le 0)) (hcpt _)
    have : ⇑Q = ⇑P₂ - ⇑P₁ := rfl
    rw [this]; exact h2.sub h1
  have hmQ : ∀ g, Q g ∈ D := fun g => by
    dsimp only [Q]; rw [sub_apply]; exact D.sub_mem (hm₂ g) (hm₁ g)
  have hcommQ : ∀ u : D, T ⟨Q u, hmQ u⟩ = Q (T u) := fun u => by
    obtain ⟨h1, e1⟩ := hcomm₁ u
    obtain ⟨h2, e2⟩ := hcomm₂ u
    have e : (⟨Q u, hmQ u⟩ : D) = ⟨P₂ u, h2⟩ - ⟨P₁ u, h1⟩ := Subtype.ext (by simp [Q])
    rw [e, map_sub, e2, e1]; rfl
  have hnotU : ∀ (u : D) (lam : ℂ), (u : E) ≠ 0 → T u = lam • (u : E) → lam ∉ U :=
    fun u lam hu0 hu hlam => by
      have := H.apply_eigen hlam u hu
      rw [sub_self, zero_smul] at this; exact hu0 this.symm
  by_contra hne
  have hQ0 : Q ≠ 0 := fun h => hne (sub_eq_zero.mp h)
  obtain ⟨u, lam, hu0, hQu, hTu⟩ := exists_eigen_of_idem hQQ
    (finiteDimensional_range_of_compact_idem hcQ hQQ) hmQ hcommQ hQ0
  have hl := hnotU u lam hu0 hTu
  have hne₂ : dist lam c₂ ≠ r₂ := fun h => hl (hS₂ (mem_sphere.mpr h))
  apply hu0
  rw [← hQu]
  change P₂ u - P₁ u = 0
  rcases lt_or_gt_of_ne hne₂ with hlt | hgt
  · have h1 : dist lam c₁ < r₁ := hloc u lam hu0 hTu hlt
    rw [hin₂ u lam hTu hlt, hin₁ u lam hTu h1, sub_self]
  · have h1 : r₁ < dist lam c₁ := by
      by_contra hle; push Not at hle
      have hmem : lam ∈ ball c₂ r₂ := hcb (mem_closedBall.mpr hle)
      rw [mem_ball] at hmem; linarith
    rw [hout₂ u lam hTu hgt, hout₁ u lam hTu h1, sub_self]

/-- **Uniqueness of eigenvalues inside a rank-one Riesz disc**: if `rieszP R c r` has rank `1`,
any two nonzero eigenvectors fixed by `rieszP R c r` share the same eigenvalue. -/
lemma eigenvalue_eq_of_rank_one_range
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {P : E →L[ℂ] E}
    (hrank : Module.finrank ℂ (LinearMap.range (P : E →ₗ[ℂ] E)) = 1)
    {u₁ u₂ : D} {μ₁ μ₂ : ℂ}
    (hu₁ : (u₁ : E) ≠ 0) (hu₂ : (u₂ : E) ≠ 0)
    (hT₁ : T u₁ = μ₁ • (u₁ : E)) (hT₂ : T u₂ = μ₂ • (u₂ : E))
    (hP₁ : P (u₁ : E) = (u₁ : E)) (hP₂ : P (u₂ : E) = (u₂ : E)) :
    μ₁ = μ₂ := by
  let V := LinearMap.range (P : E →ₗ[ℂ] E)
  have h1V : (⟨(u₁ : E), ⟨(u₁ : E), hP₁⟩⟩ : V) ≠ 0 := fun h => hu₁ (congrArg Subtype.val h)
  obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_ne_zero' _ h1V).mp hrank ⟨(u₂ : E), ⟨(u₂ : E), hP₂⟩⟩
  have heq : (u₂ : E) = t • (u₁ : E) := (congrArg Subtype.val ht).symm
  have hu2_eq : u₂ = t • u₁ := Subtype.ext heq
  have hL : T u₂ = μ₁ • (u₂ : E) := by
    rw [hu2_eq, map_smul, hT₁, smul_comm]; rfl
  have hsub : (μ₁ - μ₂) • (u₂ : E) = 0 := by rw [sub_smul, ← hL, ← hT₂, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hu₂)

/-- Every eigenvalue inside a rank-one Riesz disc coincides with any fixed eigenvalue inside it. -/
lemma eigenvalue_unique_of_rank_one_riesz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}
    (H : IsResolventOn T U R) (hRd : DifferentiableOn ℂ R U)
    {c : ℂ} {r : ℝ} (hr : 0 < r) (hS : sphere c r ⊆ U)
    (hrank : Module.finrank ℂ (LinearMap.range (rieszP R c r : E →ₗ[ℂ] E)) = 1)
    {u₀ : D} {lam₀ : ℂ} (hu₀ : (u₀ : E) ≠ 0) (hTu₀ : T u₀ = lam₀ • (u₀ : E))
    (hin₀ : dist lam₀ c < r)
    {u : D} {μ : ℂ} (hu : (u : E) ≠ 0) (hTu : T u = μ • (u : E)) (hin : dist μ c < r) :
    μ = lam₀ := by
  have hRc := hRd.continuousOn.mono hS
  have hP₀ : rieszP R c r (u₀ : E) = (u₀ : E) := rieszP_eigen_in H hr.le hS hRc u₀ hTu₀ hin₀
  have hP : rieszP R c r (u : E) = (u : E) := rieszP_eigen_in H hr.le hS hRc u hTu hin
  exact eigenvalue_eq_of_rank_one_range hrank hu hu₀ hTu hTu₀ hP hP₀

/-- Every real eigenvalue of `coupledOp` with a nonzero complex eigenvector admits a nonzero real
(`star`-fixed) eigenvector. -/
lemma exists_real_eigen_of_coupledOp {a ν lam : ℝ} (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Vm Bm Cm Rm : Mult) {w : (ouDomain ha).prod (ouDomain ha)}
    (hw0 : (w : H2Space a) ≠ 0)
    (hwe : coupledOp ha hν1 hν2 Vm Bm Cm Rm w = (lam : ℂ) • (w : H2Space a)) :
    ∃ u : (ouDomain ha).prod (ouDomain ha),
      coupledOp ha hν1 hν2 Vm Bm Cm Rm u = (lam : ℂ) • (u : H2Space a) ∧
      star (u : H2Space a) = (u : H2Space a) ∧
      (u : H2Space a) ≠ 0 := by
  let ws : (ouDomain ha).prod (ouDomain ha) := starProdDom ha w
  have hws_eig : coupledOp ha hν1 hν2 Vm Bm Cm Rm ws = (lam : ℂ) • (ws : H2Space a) := by
    rw [coupledOp_star ha hν1 hν2 Vm Bm Cm Rm w, hwe, Prod_Lp_star_smul, Complex.conj_ofReal]
    rfl
  let wRe : (ouDomain ha).prod (ouDomain ha) := ((1 / 2 : ℝ) : ℂ) • (w + ws)
  let wIm : (ouDomain ha).prod (ouDomain ha) := (-(I / 2)) • (w - ws)
  have hRe_eig : coupledOp ha hν1 hν2 Vm Bm Cm Rm wRe = (lam : ℂ) • (wRe : H2Space a) := by
    change coupledLin ha hν1 hν2 Vm Bm Cm Rm (((1 / 2 : ℝ) : ℂ) • (w + ws)) = _
    rw [map_smul, map_add]
    change ((1 / 2 : ℝ) : ℂ) • (coupledOp ha hν1 hν2 Vm Bm Cm Rm w +
      coupledOp ha hν1 hν2 Vm Bm Cm Rm ws) = _
    rw [hwe, hws_eig, ← smul_add, smul_comm]
    rfl
  have hIm_eig : coupledOp ha hν1 hν2 Vm Bm Cm Rm wIm = (lam : ℂ) • (wIm : H2Space a) := by
    change coupledLin ha hν1 hν2 Vm Bm Cm Rm ((-(I / 2)) • (w - ws)) = _
    rw [map_smul, map_sub]
    change (-(I / 2)) • (coupledOp ha hν1 hν2 Vm Bm Cm Rm w -
      coupledOp ha hν1 hν2 Vm Bm Cm Rm ws) = _
    rw [hwe, hws_eig, ← smul_sub, smul_comm]
    rfl
  have hRe_star : star (wRe : H2Space a) = (wRe : H2Space a) := by
    change star (((1 / 2 : ℝ) : ℂ) • ((w : H2Space a) + star (w : H2Space a))) = _
    rw [Prod_Lp_star_smul, Complex.conj_ofReal, Prod_Lp_star_add, star_star, add_comm]
    rfl
  have hIm_star : star (wIm : H2Space a) = (wIm : H2Space a) := by
    change star ((-(I / 2)) • ((w : H2Space a) - star (w : H2Space a))) = _
    have hsub : star ((w : H2Space a) - star (w : H2Space a)) =
        -((w : H2Space a) - star (w : H2Space a)) := by
      rw [sub_eq_add_neg, Prod_Lp_star_add, Canon.Prod_Lp_star_neg, star_star]
      abel
    have hconj : conj (-(I / 2)) = I / 2 := by
      rw [map_neg, map_div₀, Complex.conj_I, map_ofNat]; ring
    rw [Prod_Lp_star_smul, hconj, hsub, smul_neg, ← neg_smul]
    rfl
  by_cases h1 : (wRe : H2Space a) ≠ 0
  · exact ⟨wRe, hRe_eig, hRe_star, h1⟩
  · push Not at h1
    refine ⟨wIm, hIm_eig, hIm_star, fun h2 => hw0 ?_⟩
    have hsum : (w : H2Space a) = (wRe : H2Space a) + I • (wIm : H2Space a) := by
      change (w : H2Space a) = ((1 / 2 : ℝ) : ℂ) • ((w : H2Space a) + (ws : H2Space a)) +
        I • ((-(I / 2)) • ((w : H2Space a) - (ws : H2Space a)))
      rw [smul_smul]
      have hI : I * -(I / 2) = ((1 / 2 : ℝ) : ℂ) := by
        have hI2 : I * I = -1 := Complex.I_mul_I
        calc I * -(I / 2) = -(I * I) / 2 := by ring
          _ = -(-1) / 2 := by rw [hI2]
          _ = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hI, ← smul_add]
      have hadd : ((w : H2Space a) + (ws : H2Space a)) + ((w : H2Space a) - (ws : H2Space a)) =
          (2 : ℂ) • (w : H2Space a) := by
        rw [two_smul]; abel
      rw [hadd, smul_smul]
      have h21 : ((1 / 2 : ℝ) : ℂ) * (2 : ℂ) = 1 := by push_cast; ring
      rw [h21, one_smul]
    rw [hsum, h1, h2, smul_zero, add_zero]

/-- If `u ∈ (ouDomain ha)²` is `star`-fixed, its continuous representatives `ouRep` are real on
`[0, ∞)`. -/
lemma ouRep_im_eq_zero_of_star_eq {a : ℝ} (ha : 0 < a) {u : (ouDomain ha).prod (ouDomain ha)}
    (hu : star (u : H2Space a) = (u : H2Space a)) :
    ∀ x, 0 ≤ x →
      (ouRep ha (u : H2Space a).1 x).im = 0 ∧ (ouRep ha (u : H2Space a).2 x).im = 0 := by
  intro x hx
  have h1s : star (u : H2Space a).1 = (u : H2Space a).1 := congrArg Prod.fst hu
  have h2s : star (u : H2Space a).2 = (u : H2Space a).2 := congrArg Prod.snd hu
  have hu1 : (u : H2Space a).1 ∈ formDomain ha :=
    mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp u.2).1⟩
  have hu2 : (u : H2Space a).2 ∈ formDomain ha :=
    mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp u.2).2⟩
  constructor
  · have h := ouRep_star ha hu1 hx
    rw [h1s] at h
    have him := congrArg Complex.im h
    simp only [Complex.conj_im] at him
    linarith
  · have h := ouRep_star ha hu2 hx
    rw [h2s] at h
    have him := congrArg Complex.im h
    simp only [Complex.conj_im] at him
    linarith

/-- Almost every point under `ouMeasure a` lies in `Ioi 0`. -/
lemma ae_pos_ouMeasure (a : ℝ) : ∀ᵐ x ∂(ouMeasure a), 0 < x := by
  unfold ouMeasure
  exact (ae_withDensity_iff (measurable_ouDensity a)).mpr
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx _ => hx)

/-- `R10.toLpOU a` respects a.e. equality under `ouMeasure a`. -/
lemma toLpOU_congr_ae {a : ℝ} {f g : ℝ → ℂ} (hfg : f =ᵐ[ouMeasure a] g) :
    R10.toLpOU a f = R10.toLpOU a g := by
  classical
  unfold R10.toLpOU
  by_cases hf : MemLp f 2 (ouMeasure a)
  · have hg : MemLp g 2 (ouMeasure a) := hf.ae_eq hfg
    simp only [hf, hg, ↓reduceDIte]
    exact MemLp.toLp_congr hf hg hfg
  · have hg : ¬ MemLp g 2 (ouMeasure a) := fun h => hf (h.ae_eq hfg.symm)
    simp only [hf, hg, ↓reduceDIte]

/-- `refColAt ν β (refA ν β)` is equal to Track R's `Canon.Fa canonK canonK' ν β`. -/
lemma refColAt_eq_canonFa (ν β : ℝ) :
    refColAt ν β (refA ν β) = Canon.Fa canonK canonK' ν β := by
  unfold refColAt Canon.Fa R10.refCol
  refine Prod.ext (toLpOU_congr_ae ?_) (toLpOU_congr_ae ?_)
  · filter_upwards [ae_pos_ouMeasure (refA ν β)] with x hx
    simp only [profF', hx.le, ↓reduceIte]
  · filter_upwards [ae_pos_ouMeasure (refA ν β)] with x hx
    simp only [profW', hx.le, ↓reduceIte]

/-- `R10.pinNormDenom` evaluated on `profW' ν β` equals `R10.pinNormDenom` on `asmW'`. -/
lemma pinNormDenom_profW'_eq_asmW' (wPin : ℝ → ℝ) (ν β : ℝ) :
    R10.pinNormDenom wPin (refP ν β) (profW' ν β) =
      R10.pinNormDenom wPin (Canon.Pb canonK canonK' ν β)
        (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) := by
  unfold R10.pinNormDenom pinRaw
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  simp only [profW', (mem_Ioi.mp hx).le, ↓reduceIte]
  rfl

/-- `R10.pinCLM` evaluated with `profW' ν β` equals Track R's `Canon.pin`. -/
lemma pinCLM_profW'_eq_canonPin {wPin : ℝ → ℝ} {ν β : ℝ}
    (hP : 0 < refP ν β) (hwPin : IsPinWeight wPin) :
    R10.pinCLM (refA ν β) wPin (refP ν β) (profW' ν β) hP hwPin.1.continuous hwPin.2.1 =
      Canon.pin canonK canonK' wPin ν β := by
  rw [Canon.pin_eq_pinCLM (K := canonK) (K' := canonK') hP hwPin.1.continuous hwPin.2.1]
  unfold R10.pinCLM
  rw [pinNormDenom_profW'_eq_asmW']
  rfl

/-- `R10.pinX` evaluated with `profW' ν β` equals `R10.pinX` with `asmW'`. -/
lemma pinX_profW'_eq_asmW' {wPin : ℝ → ℝ} {ν β : ℝ} (ha : 0 < refA ν β)
    (U : H2Space (refA ν β)) :
    R10.pinX ha wPin (refP ν β) (profW' ν β) U =
      R10.pinX ha wPin (Canon.Pb canonK canonK' ν β)
        (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) U := by
  unfold R10.pinX
  rw [pinNormDenom_profW'_eq_asmW']
  rfl

/-- Given a `SteadyProfile` witnessing the classical Neumann regularity of `asmF, asmW`,
`refColAt ν β (refA ν β)` equals `(hS.cnFaU.toH ha, hS.cnFaV.toH ha)` and hence lies in
`(ouDomain ha).prod (ouDomain ha)`. -/
lemma refColAt_eq_cnFa_of_steady {ν β : ℝ} (ha : 0 < refA ν β)
    (hS : SteadyProfile (refA ν β) (refMu ν β) ν
      (asmF canonK canonK' β ν (mZero canonK canonK' β ν))
      (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
      (asmW canonK canonK' β ν (mZero canonK canonK' β ν))
      (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))) :
    refColAt ν β (refA ν β) = (hS.cnFaU.toH ha, hS.cnFaV.toH ha) ∧
    refColAt ν β (refA ν β) ∈ (ouDomain ha).prod (ouDomain ha) := by
  have heq : refColAt ν β (refA ν β) = (hS.cnFaU.toH ha, hS.cnFaV.toH ha) := by
    rw [refColAt_eq_canonFa]
    unfold Canon.Fa R10.refCol ClassicalNeumann.toH
    refine Prod.ext ?_ ?_
    · exact R10.toLpOU_eq_of_memLp (memLp_complex (hS.cnFaU.memLp0 ha))
    · exact R10.toLpOU_eq_of_memLp (memLp_complex (hS.cnFaV.memLp0 ha))
  refine ⟨heq, ?_⟩
  rw [heq]
  exact Submodule.mem_prod.mpr ⟨hS.cnFaU.mem_ouDomain ha, hS.cnFaV.mem_ouDomain ha⟩

end AbstractTools

/-! ### Section 2: Canonical Five-Mode Data `FiveModeData'` and `ProfileFamily'` -/

section CanonicalFiveMode

/-- Canonical five-mode spectral and augmented-semigroup package over a complex Banach space `E`,
using the Hilbert-unit + `HasCanonSign` + `star`-fixed normalizations of `Canon1.lean` for
`{.weak, .frame1, .frame2, .fast}` and `evalU0 (phi .amp) = 1` for `.amp`.

This avoids both the `Prod` sup-norm mismatch and the Part VIIB (`uc8:pinned`) requirement
`c_1 = c_2 = 1` of `DynStmt2.FiveModeDataOn`; see `FiveModeData'.toFiveModeData` below for the
exact lossless conversion to `DynStmt2.FiveModeData` once `c_1 ≠ 0, c_2 ≠ 0` are available. -/
structure FiveModeDataOn' (a : ℝ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (Dom : Submodule ℂ E) (T : Dom →ₗ[ℂ] E) (res : ℂ → E →L[ℂ] E)
    (DomB : Submodule ℂ (E × ℂ)) (TB : ℝ → DomB →ₗ[ℂ] (E × ℂ))
    (hilbNormSqFn : E → ℝ) (canonSignFn : E → Prop)
    (evalU0 : E → ℝ) (isStarFn : E → Prop) (isRealFn : E → Prop) : Type where
  /-- The five simple real eigenvalues `λ_s, λ_amp, λ_1, λ_2, λ_f`. -/
  eig : ModeIdx → ℝ
  /-- Radii of isolating eigenvalue-free Riesz circles centered at `eig i`. -/
  rad : ModeIdx → ℝ
  hrad_pos : ∀ i, 0 < rad i
  hcirc : ∀ i, Metric.sphere (eig i : ℂ) (rad i) ⊆ nonEig T
  hdisj : ∀ i j, i ≠ j → rad i + rad j < |eig i - eig j|
  /-- Central Riesz circle `C(0, r₀)` enclosing `λ_s` and `λ_amp` and no other spectrum of `T`. -/
  centralRad : ℝ
  hcentralRad_pos : 0 < centralRad
  hcentralCirc : Metric.sphere (0 : ℂ) centralRad ⊆ nonEig T
  hcentral_in : ∀ i ∈ centralModes, |eig i| < centralRad
  hcentral_out : ∀ i ∈ unstableModes, centralRad < |eig i|
  hcentral_split : rieszP res 0 centralRad =
    rieszP res (eig .weak : ℂ) (rad .weak) + rieszP res (eig .amp : ℂ) (rad .amp)
  /-- No other spectrum of `T` lies in `Re z ≥ -a / 32`. -/
  hspec_only : ∀ (u : Dom) (z : ℂ), (u : E) ≠ 0 → T u = z • (u : E) →
    -(a / 32) ≤ z.re → ∃ i : ModeIdx, z = (eig i : ℂ)
  /-- Canonically normalized eigenvectors `φ_i ∈ Dom`. -/
  phi : ModeIdx → Dom
  hphi_eig : ∀ i, T (phi i) = (eig i : ℂ) • (phi i : E)
  /-- Biorthogonal left eigenrows `ψ_i : E →L[ℂ] ℂ`. -/
  psi : ModeIdx → (E →L[ℂ] ℂ)
  hpsi_riesz : ∀ i U, rieszP res (eig i : ℂ) (rad i) U = psi i U • (phi i : E)
  hbiorth : ∀ i j, psi i (phi j : E) = if i = j then 1 else 0
  /-- Canonical Hilbert-unit & `HasCanonSign` normalizations for `.weak, .frame1, .frame2, .fast`. -/
  hnorm_unit : ∀ i, i ≠ .amp → hilbNormSqFn (phi i : E) = 1
  hsign_canon : ∀ i, i ≠ .amp → canonSignFn (phi i : E)
  /-- Core normalization `φ_{amp,u}(0) = 1` for `.amp`. -/
  hnorm_amp : evalU0 (phi .amp : E) = 1
  /-- Exact `star`-reality and pointwise `ouRep` reality of all five eigenfunctions. -/
  hphi_star : ∀ i, isStarFn (phi i : E)
  hphi_real : ∀ i, isRealFn (phi i : E)
  /-- Sign and strict ordering of the eigenvalues: `λ_s < 0 < λ_amp < λ_1 < λ_2 < λ_f`. -/
  heig_weak_neg : eig .weak < 0
  heig_amp_pos : 0 < eig .amp
  heig_pos : ∀ i ∈ unstableModes, 0 < eig i
  heig_strict : eig .weak < 0 ∧ 0 < eig .amp ∧ eig .amp < eig .frame1 ∧
    eig .frame1 < eig .frame2 ∧ eig .frame2 < eig .fast
  /-- Sectorial resolvent data `(RB, ωB, θB, MB)` for `B_s = TB centralRad`. -/
  resB : ℂ → ((E × ℂ) →L[ℂ] (E × ℂ))
  ωB : ℝ
  θB : ℝ
  MB : ℝ
  hresB : Sectorial.IsSectorial (TB centralRad) (nonEig (TB centralRad)) resB ωB θB MB

/-- Canonical five-mode spectral and augmented-semigroup package at `(ν, β)` with `a = refA ν β`,
normalized identically to Track R's `Canon.*` objects. -/
noncomputable def FiveModeData' (ν β a : ℝ) (wPin : ℝ → ℝ) (D : ProfileCoupledData ν β a) : Type :=
  Σ' (hP_pos : 0 < refP ν β) (hwPin : IsPinWeight wPin)
     (hFa_dom : refColAt ν β a ∈ (ouDomain D.ha).prod (ouDomain D.ha)),
    FiveModeDataOn' a (H2Space a) ((ouDomain D.ha).prod (ouDomain D.ha)) D.linOp D.res
      (SemigroupReal.augDom D.ha)
      (fun r₀ => SemigroupReal.augOp D.ha D.hν1 D.hν2 D.prof.Vm D.prof.Bm
        (D.prof.Cm (ν := ν) (by linarith [D.hν1])) (D.prof.Rm (ν := ν) (by linarith [D.hν1]))
        D.res 0 r₀ (a : ℂ)
        (R10.pinCLM a wPin (refP ν β) (profW' ν β) hP_pos hwPin.1.continuous hwPin.2.1)
        ⟨refColAt ν β a, hFa_dom⟩ (refP ν β : ℂ))
      Canon.hilbNormSq (Canon.HasCanonSign D.ha)
      (fun u => (ouRep D.ha u.1 0).re)
      (fun u => star u = u)
      (fun u => ∀ x, 0 ≤ x → (ouRep D.ha u.1 x).im = 0 ∧ (ouRep D.ha u.2 x).im = 0)

namespace FiveModeData'

variable {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}

lemma hP_pos (S : FiveModeData' ν β a wPin D) : 0 < refP ν β := S.1
lemma hwPin (S : FiveModeData' ν β a wPin D) : IsPinWeight wPin := S.2.1
lemma hFa_dom (S : FiveModeData' ν β a wPin D) :
    refColAt ν β a ∈ (ouDomain D.ha).prod (ouDomain D.ha) := S.2.2.1
def eig (S : FiveModeData' ν β a wPin D) : ModeIdx → ℝ := S.2.2.2.eig
def rad (S : FiveModeData' ν β a wPin D) : ModeIdx → ℝ := S.2.2.2.rad
lemma hrad_pos (S : FiveModeData' ν β a wPin D) : ∀ i, 0 < S.rad i := S.2.2.2.hrad_pos
lemma hcirc (S : FiveModeData' ν β a wPin D) :
    ∀ i, Metric.sphere (S.eig i : ℂ) (S.rad i) ⊆ nonEig D.linOp := S.2.2.2.hcirc
lemma hdisj (S : FiveModeData' ν β a wPin D) :
    ∀ i j, i ≠ j → S.rad i + S.rad j < |S.eig i - S.eig j| := S.2.2.2.hdisj
def centralRad (S : FiveModeData' ν β a wPin D) : ℝ := S.2.2.2.centralRad
lemma hcentralRad_pos (S : FiveModeData' ν β a wPin D) : 0 < S.centralRad := S.2.2.2.hcentralRad_pos
lemma hcentralCirc (S : FiveModeData' ν β a wPin D) :
    Metric.sphere (0 : ℂ) S.centralRad ⊆ nonEig D.linOp := S.2.2.2.hcentralCirc
lemma hcentral_in (S : FiveModeData' ν β a wPin D) :
    ∀ i ∈ centralModes, |S.eig i| < S.centralRad := S.2.2.2.hcentral_in
lemma hcentral_out (S : FiveModeData' ν β a wPin D) :
    ∀ i ∈ unstableModes, S.centralRad < |S.eig i| := S.2.2.2.hcentral_out
lemma hcentral_split (S : FiveModeData' ν β a wPin D) : rieszP D.res 0 S.centralRad =
    rieszP D.res (S.eig .weak : ℂ) (S.rad .weak) + rieszP D.res (S.eig .amp : ℂ) (S.rad .amp) :=
  S.2.2.2.hcentral_split
lemma hspec_only (S : FiveModeData' ν β a wPin D) :
    ∀ (u : (ouDomain D.ha).prod (ouDomain D.ha)) (z : ℂ),
    (u : H2Space a) ≠ 0 → D.linOp u = z • (u : H2Space a) →
    -(a / 32) ≤ z.re → ∃ i : ModeIdx, z = (S.eig i : ℂ) := S.2.2.2.hspec_only
noncomputable def phi (S : FiveModeData' ν β a wPin D) :
    ModeIdx → (ouDomain D.ha).prod (ouDomain D.ha) := S.2.2.2.phi
lemma hphi_eig (S : FiveModeData' ν β a wPin D) :
    ∀ i, D.linOp (S.phi i) = (S.eig i : ℂ) • (S.phi i : H2Space a) := S.2.2.2.hphi_eig
noncomputable def psi (S : FiveModeData' ν β a wPin D) : ModeIdx → (H2Space a →L[ℂ] ℂ) := S.2.2.2.psi
lemma hpsi_riesz (S : FiveModeData' ν β a wPin D) : ∀ i U, rieszP D.res (S.eig i : ℂ) (S.rad i) U =
    S.psi i U • (S.phi i : H2Space a) := S.2.2.2.hpsi_riesz
lemma hbiorth (S : FiveModeData' ν β a wPin D) :
    ∀ i j, S.psi i (S.phi j : H2Space a) = if i = j then 1 else 0 := S.2.2.2.hbiorth
lemma hnorm_unit (S : FiveModeData' ν β a wPin D) :
    ∀ i, i ≠ .amp → Canon.hilbNormSq (S.phi i : H2Space a) = 1 := S.2.2.2.hnorm_unit
lemma hsign_canon (S : FiveModeData' ν β a wPin D) :
    ∀ i, i ≠ .amp → Canon.HasCanonSign D.ha (S.phi i : H2Space a) := S.2.2.2.hsign_canon
lemma hnorm_amp (S : FiveModeData' ν β a wPin D) :
    (ouRep D.ha (S.phi .amp : H2Space a).1 0).re = 1 := S.2.2.2.hnorm_amp
lemma hphi_star (S : FiveModeData' ν β a wPin D) :
    ∀ i, star (S.phi i : H2Space a) = (S.phi i : H2Space a) := S.2.2.2.hphi_star
lemma hphi_real (S : FiveModeData' ν β a wPin D) : ∀ i x, 0 ≤ x →
    (ouRep D.ha (S.phi i : H2Space a).1 x).im = 0 ∧ (ouRep D.ha (S.phi i : H2Space a).2 x).im = 0 :=
  S.2.2.2.hphi_real
lemma heig_weak_neg (S : FiveModeData' ν β a wPin D) : S.eig .weak < 0 := S.2.2.2.heig_weak_neg
lemma heig_amp_pos (S : FiveModeData' ν β a wPin D) : 0 < S.eig .amp := S.2.2.2.heig_amp_pos
lemma heig_pos (S : FiveModeData' ν β a wPin D) : ∀ i ∈ unstableModes, 0 < S.eig i := S.2.2.2.heig_pos
lemma heig_strict (S : FiveModeData' ν β a wPin D) :
    S.eig .weak < 0 ∧ 0 < S.eig .amp ∧ S.eig .amp < S.eig .frame1 ∧
    S.eig .frame1 < S.eig .frame2 ∧ S.eig .frame2 < S.eig .fast := S.2.2.2.heig_strict
noncomputable def resB (S : FiveModeData' ν β a wPin D) :
    ℂ → (AugSpace a →L[ℂ] AugSpace a) := S.2.2.2.resB
def ωB (S : FiveModeData' ν β a wPin D) : ℝ := S.2.2.2.ωB
def θB (S : FiveModeData' ν β a wPin D) : ℝ := S.2.2.2.θB
def MB (S : FiveModeData' ν β a wPin D) : ℝ := S.2.2.2.MB

variable (S : FiveModeData' ν β a wPin D)

lemma phi_ne_zero (i : ModeIdx) : (S.phi i : H2Space a) ≠ 0 := by
  intro h0
  have h1 := S.hbiorth i i
  rw [h0, map_zero] at h1
  simp at h1

lemma norm_phi_pos (i : ModeIdx) : 0 < ‖(S.phi i : H2Space a)‖ :=
  norm_pos_iff.mpr (S.phi_ne_zero i)

/-- The continuous linear pin functional `ℓ : X² →L[ℂ] ℂ` from `R10.pinCLM`. -/
noncomputable def ellCLM : H2Space a →L[ℂ] ℂ :=
  R10.pinCLM a wPin (refP ν β) (profW' ν β) S.hP_pos S.hwPin.1.continuous S.hwPin.2.1

/-- The artificial operator `𝒜 = 𝓛 Q - a Π` (`artificialLin`, paper line 25345). -/
noncomputable def artOp : (ouDomain D.ha).prod (ouDomain D.ha) →ₗ[ℂ] H2Space a :=
  SemigroupReal.artificialLin D.linOp D.res 0 S.centralRad (a : ℂ)

/-- The realized frozen augmented operator `B_s = SemigroupReal.augOp` (`fimiv7:Bs`,
paper line 26013). -/
noncomputable def augLinOp : SemigroupReal.augDom D.ha →ₗ[ℂ] AugSpace a :=
  SemigroupReal.augOp D.ha D.hν1 D.hν2 D.prof.Vm D.prof.Bm
    (D.prof.Cm (ν := ν) (by linarith [D.hν1])) (D.prof.Rm (ν := ν) (by linarith [D.hν1]))
    D.res 0 S.centralRad (a : ℂ) S.ellCLM ⟨refColAt ν β a, S.hFa_dom⟩ (refP ν β : ℂ)

lemma hresB : Sectorial.IsSectorial S.augLinOp (nonEig S.augLinOp) S.resB S.ωB S.θB S.MB :=
  S.2.2.2.hresB

/-- The analytic semigroup `e^{t B_s}` on `X² × ℂ` (paper line 26140, `Sectorial.semigroup`). -/
noncomputable def augSemigroup (t : ℝ) : AugSpace a →L[ℂ] AugSpace a :=
  Sectorial.semigroup S.resB S.ωB S.θB t

/-- Even real-valued fuel component of `φ_i(x)`. -/
noncomputable def phiU (i : ModeIdx) (x : ℝ) : ℝ :=
  (ouRep D.ha (S.phi i : H2Space a).1 |x|).re

/-- Even real-valued temperature component of `φ_i(x)`. -/
noncomputable def phiV (i : ModeIdx) (x : ℝ) : ℝ :=
  (ouRep D.ha (S.phi i : H2Space a).2 |x|).re

/-- Pin value `c_i = ℓ φ_i` via `R10.pinX` (paper line 25344). -/
noncomputable def pinCoeff (i : ModeIdx) : ℝ :=
  (R10.pinX D.ha wPin (refP ν β) (profW' ν β) (S.phi i : H2Space a)).re

/-- Fuel component of the pinned column `χ_i = φ_i - c_i F_a` (paper line 25344). -/
noncomputable def chiU (i : ModeIdx) (x : ℝ) : ℝ :=
  S.phiU i x - S.pinCoeff i * refFaU ν β x

/-- Temperature component of the pinned column `χ_i = φ_i - c_i F_a` (paper line 25344). -/
noncomputable def chiV (i : ModeIdx) (x : ℝ) : ℝ :=
  S.phiV i x - S.pinCoeff i * refFaV ν β x

/-- Pinned column `χ_i = Q_p φ_i = φ_i - (ℓ φ_i) F_a` in `X²` via `R10.pinProj`. -/
noncomputable def chiX2 (i : ModeIdx) : H2Space a :=
  R10.pinProj D.ha wPin (refP ν β) (profW' ν β) (refColAt ν β a) (S.phi i : H2Space a)

/-- The central Riesz projection `Π = Π_s + Π_amp` on `X²` (paper line 25344). -/
noncomputable def projCentral : H2Space a →L[ℂ] H2Space a :=
  rieszP D.res 0 S.centralRad

/-- The complementary projection `Q = I - Π` on `X²` (paper line 25345). -/
noncomputable def projComp : H2Space a →L[ℂ] H2Space a :=
  ContinuousLinearMap.id ℂ (H2Space a) - S.projCentral

/-- The pin-central row `σ = c_s ψ_s + c_amp ψ_amp` on `X²` (paper line 25851). -/
noncomputable def sigmaRow : H2Space a →L[ℂ] ℂ :=
  ((S.pinCoeff .weak : ℝ) : ℂ) • S.psi .weak +
    ((S.pinCoeff .amp : ℝ) : ℂ) • S.psi .amp

/-- The real pairing `ψ_i(u, v)` evaluated on real functions via `R10.toLpOU`. -/
noncomputable def psiFn (i : ModeIdx) (u v : ℝ → ℝ) : ℝ :=
  (S.psi i (R10.toLpOU a (fun x => (u x : ℂ)), R10.toLpOU a (fun x => (v x : ℂ)))).re

/-- The real pairing `σ(u, v) = c_s ψ_s(u, v) + c_amp ψ_amp(u, v)` (paper line 25851). -/
noncomputable def sigmaFn (u v : ℝ → ℝ) : ℝ :=
  S.pinCoeff .weak * S.psiFn .weak u v + S.pinCoeff .amp * S.psiFn .amp u v

/-- The gauge denominator `δ_G = 1 - σ(F_a)` (paper line 25853). -/
noncomputable def deltaG : ℝ := 1 - S.sigmaFn (refFaU ν β) (refFaV ν β)

/-- The augmented filter weight `k_j = P c_j / (λ_j + P)` (paper line 26040). -/
noncomputable def kMode (j : ModeIdx) : ℝ :=
  refP ν β * S.pinCoeff j / (S.eig j + refP ν β)

/-- The augmented right eigenvector `Φ_j = (φ_j - k_j F_a, k_j) ∈ X² × ℂ` (paper line 26040). -/
noncomputable def PhiAug (j : ModeIdx) : AugSpace a :=
  ((S.phi j : H2Space a) - (S.kMode j : ℂ) • refColAt ν β a, (S.kMode j : ℂ))

/-- The augmented left eigenrow `Ψ_j(W, k) = ψ_j(W + k F_a)` on `X² × ℂ` (paper line 26041). -/
noncomputable def PsiAug (j : ModeIdx) : AugSpace a →L[ℂ] ℂ :=
  (S.psi j).comp (ContinuousLinearMap.fst ℂ (H2Space a) ℂ +
    (ContinuousLinearMap.snd ℂ (H2Space a) ℂ).smulRight (refColAt ν β a))

/-- The unstable projection `P_s^+ = ∑_{j ∈ {1,2,f}} Φ_j Ψ_j` on `X² × ℂ` (paper line 26047). -/
noncomputable def projUnstable : AugSpace a →L[ℂ] AugSpace a :=
  ∑ j ∈ unstableModes, (S.PsiAug j).smulRight (S.PhiAug j)

/-- The stable projection `P_s^- = I - P_s^+` on `X² × ℂ` (paper line 26048). -/
noncomputable def projStable : AugSpace a →L[ℂ] AugSpace a :=
  ContinuousLinearMap.id ℂ (AugSpace a) - S.projUnstable

/-- The split kernel `𝖪_s(t) = e^{B_s t} P_s^- 1_{t > 0} - ∑_j e^{λ_j t} Φ_j Ψ_j 1_{t < 0}`
(`fimiv7:kernel`, paper line 26145). -/
noncomputable def splitKernel (t : ℝ) (x : AugSpace a) : AugSpace a :=
  if 0 < t then
    S.augSemigroup t (S.projStable x)
  else if t < 0 then
    -(∑ j ∈ unstableModes, (Real.exp (S.eig j * t) : ℂ) • (S.PsiAug j x • S.PhiAug j))
  else 0

/-- The causal stable kernel `e^{B_s t} P_s^- 1_{t > 0}` (paper lines 28245, 28687). -/
noncomputable def causalKernel (t : ℝ) (x : AugSpace a) : AugSpace a :=
  if 0 < t then S.augSemigroup t (S.projStable x) else 0

/-- The reduced inverse `S_j = (λ_j - 𝓛_β)⁻¹ (I - Π_j)` for a mode `j` on `X²`
(`uc8:Sj`, paper line 27496). -/
noncomputable def modeRedInv (j : ModeIdx) : H2Space a →L[ℂ] H2Space a :=
  -((2 * Real.pi * Complex.I)⁻¹ •
    cInt D.res (fun z => (z - (S.eig j : ℂ))⁻¹) (S.eig j : ℂ) (S.rad j))

/-- Natural outer column scale factor `n_j^*` (paper lines 18181–18186, `1` for central modes). -/
noncomputable def outerScale (_S : FiveModeData' ν β a wPin D) (j : ModeIdx) : ℝ :=
  match j with
  | .weak => 1
  | .amp => 1
  | .frame1 => Canon.outerScale1 a (refP ν β)
  | .frame2 => Canon.outerScale2 a (refP ν β)
  | .fast => Canon.outerScaleF a (refP ν β)

lemma outerScale_pos (S : FiveModeData' ν β a wPin D) (j : ModeIdx) : 0 < S.outerScale j := by
  cases j with
  | weak => norm_num [outerScale]
  | amp => norm_num [outerScale]
  | frame1 => exact Canon.outerScale1_pos D.ha S.hP_pos
  | frame2 => exact Canon.outerScale2_pos D.ha S.hP_pos
  | fast => exact Canon.outerScaleF_pos D.ha S.hP_pos

/-- Naturally normalized outer column `Φ_j = n_j^* φ_j` (paper lines 18181–18186). -/
noncomputable def PhiNat (S : FiveModeData' ν β a wPin D) (j : ModeIdx) :
    (ouDomain D.ha).prod (ouDomain D.ha) :=
  ((S.outerScale j : ℝ) : ℂ) • S.phi j

/-- Natural-normalization dual row `ℓ_j = (n_j^*)⁻¹ ψ_j` (`Π_j = Φ_j ⊗ ℓ_j`, paper line 18187). -/
noncomputable def ellNat (S : FiveModeData' ν β a wPin D) (j : ModeIdx) : H2Space a →L[ℂ] ℂ :=
  (((S.outerScale j)⁻¹ : ℝ) : ℂ) • S.psi j

lemma ellNat_riesz (S : FiveModeData' ν β a wPin D) (j : ModeIdx) (U : H2Space a) :
    rieszP D.res (S.eig j : ℂ) (S.rad j) U = S.ellNat j U • (S.PhiNat j : H2Space a) := by
  rw [S.hpsi_riesz j U]
  simp only [ellNat, PhiNat, smul_apply, Submodule.coe_smul, smul_eq_mul, smul_smul]
  congr 1
  have h1 : (((S.outerScale j)⁻¹ : ℝ) : ℂ) * (S.outerScale j : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (S.outerScale_pos j).ne', Complex.ofReal_one]
  calc S.psi j U = 1 * S.psi j U := (one_mul _).symm
    _ = ((((S.outerScale j)⁻¹ : ℝ) : ℂ) * (S.outerScale j : ℂ)) * S.psi j U := by rw [h1]
    _ = (((S.outerScale j)⁻¹ : ℝ) : ℂ) * S.psi j U * (S.outerScale j : ℂ) := by ring

lemma ellNat_biorth (S : FiveModeData' ν β a wPin D) (i j : ModeIdx) :
    S.ellNat i (S.PhiNat j : H2Space a) = if i = j then 1 else 0 := by
  simp only [ellNat, PhiNat, smul_apply, Submodule.coe_smul, map_smul, smul_eq_mul, S.hbiorth i j]
  split_ifs with h
  · subst h
    rw [mul_one, ← Complex.ofReal_mul, mul_inv_cancel₀ (S.outerScale_pos i).ne', Complex.ofReal_one]
  · simp

end FiveModeData'

/-- A coherent family of coupled operators, canonical five-mode spectral packages (`FiveModeData'`),
and augmented semigroups over `[βmin, ∞)`. -/
noncomputable def ProfileFamily' (ν : ℝ) (wPin : ℝ → ℝ) (βmin : ℝ) : Type :=
  Σ' (_hβmin : 1 < βmin) (_hν1 : 1 / 2 ≤ ν) (_hν2 : ν < 1) (_hwPin : IsPinWeight wPin),
    ∀ β, βmin ≤ β →
      Σ D : ProfileCoupledData ν β (refA ν β), FiveModeData' ν β (refA ν β) wPin D

namespace ProfileFamily'

variable {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}

lemma hβmin (PF : ProfileFamily' ν wPin βmin) : 1 < βmin := PF.1
lemma hν1 (PF : ProfileFamily' ν wPin βmin) : 1 / 2 ≤ ν := PF.2.1
lemma hν2 (PF : ProfileFamily' ν wPin βmin) : ν < 1 := PF.2.2.1
lemma hwPin (PF : ProfileFamily' ν wPin βmin) : IsPinWeight wPin := PF.2.2.2.1

noncomputable def coupled (PF : ProfileFamily' ν wPin βmin) (β : ℝ) (hβ : βmin ≤ β) :
    ProfileCoupledData ν β (refA ν β) :=
  (PF.2.2.2.2 β hβ).1

noncomputable def five (PF : ProfileFamily' ν wPin βmin) (β : ℝ) (hβ : βmin ≤ β) :
    FiveModeData' ν β (refA ν β) wPin (PF.coupled β hβ) :=
  (PF.2.2.2.2 β hβ).2

end ProfileFamily'

end CanonicalFiveMode

/-! ### Section 3: Exact lossless bridge `FiveModeData'` → `DynStmt2.FiveModeData` -/

section BridgeToDynStmt2

private lemma pinX_real_smul {a : ℝ} (ha : 0 < a) (ω : ℝ → ℝ) (P : ℝ) (w' : ℝ → ℝ)
    {U : H2Space a} (hU2 : U.2 ∈ formDomain ha) (t : ℝ) :
    R10.pinX ha ω P w' ((t : ℂ) • U) = (t : ℂ) * R10.pinX ha ω P w' U := by
  unfold R10.pinX R10.pinRawX R10.pinRawC
  have hint : (∫ x in Ioi (0 : ℝ), (ω (innerC0 + P * (x - 1)) : ℂ) * ouRep ha ((t : ℂ) • U).2 x) =
      (t : ℂ) * ∫ x in Ioi (0 : ℝ), (ω (innerC0 + P * (x - 1)) : ℂ) * ouRep ha U.2 x := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [Prod.smul_snd, ouRep_smul_of_mem ha (t : ℂ) hU2 (smul_mem_formDomain ha (t : ℂ) hU2)
      (mem_Ioi.mp hx).le]
    ring
  rw [hint]
  ring

namespace FiveModeData'

variable {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}

/-- Rescaling factor converting a canonical `FiveModeData'` into `DynStmt2.FiveModeData`. -/
noncomputable def toDynScale (S : FiveModeData' ν β a wPin D) : ModeIdx → ℝ
  | .weak => ‖(S.phi .weak : H2Space a)‖⁻¹
  | .amp => 1
  | .frame1 => (S.pinCoeff .frame1)⁻¹
  | .frame2 => (S.pinCoeff .frame2)⁻¹
  | .fast => ‖(S.phi .fast : H2Space a)‖⁻¹

lemma toDynScale_ne_zero (S : FiveModeData' ν β a wPin D)
    (hc1 : S.pinCoeff .frame1 ≠ 0) (hc2 : S.pinCoeff .frame2 ≠ 0) (i : ModeIdx) :
    S.toDynScale i ≠ 0 := by
  cases i with
  | weak => exact inv_ne_zero (S.norm_phi_pos .weak).ne'
  | amp => exact one_ne_zero
  | frame1 => exact inv_ne_zero hc1
  | frame2 => exact inv_ne_zero hc2
  | fast => exact inv_ne_zero (S.norm_phi_pos .fast).ne'

/-- Exact conversion from a canonical `FiveModeData'` to `DynStmt2.FiveModeData` given
nonvanishing frame pins `c_1 ≠ 0, c_2 ≠ 0` (the output of Theorem `uc8:pinned`). -/
noncomputable def toFiveModeData (S : FiveModeData' ν β a wPin D)
    (hc1 : S.pinCoeff .frame1 ≠ 0) (hc2 : S.pinCoeff .frame2 ≠ 0) :
    FiveModeData ν β a wPin D := by
  refine ⟨S.hP_pos, S.hwPin, S.hFa_dom, {
    eig := S.eig
    rad := S.rad
    hrad_pos := S.hrad_pos
    hcirc := S.hcirc
    hdisj := S.hdisj
    centralRad := S.centralRad
    hcentralRad_pos := S.hcentralRad_pos
    hcentralCirc := S.hcentralCirc
    hcentral_in := S.hcentral_in
    hcentral_out := S.hcentral_out
    hcentral_split := S.hcentral_split
    hspec_only := S.hspec_only
    phi := fun i => ((S.toDynScale i : ℝ) : ℂ) • S.phi i
    hphi_eig := fun i => by
      rw [map_smul, S.hphi_eig i, Submodule.coe_smul, smul_comm]
    psi := fun i => (((S.toDynScale i)⁻¹ : ℝ) : ℂ) • S.psi i
    hpsi_riesz := fun i U => by
      rw [S.hpsi_riesz i U, smul_apply, Submodule.coe_smul, smul_eq_mul, smul_smul]
      congr 1
      have hne : S.toDynScale i ≠ 0 := S.toDynScale_ne_zero hc1 hc2 i
      have h1 : (((S.toDynScale i)⁻¹ : ℝ) : ℂ) * (S.toDynScale i : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, inv_mul_cancel₀ hne, Complex.ofReal_one]
      calc S.psi i U = 1 * S.psi i U := (one_mul _).symm
        _ = ((((S.toDynScale i)⁻¹ : ℝ) : ℂ) * (S.toDynScale i : ℂ)) * S.psi i U := by rw [h1]
        _ = (((S.toDynScale i)⁻¹ : ℝ) : ℂ) * S.psi i U * (S.toDynScale i : ℂ) := by ring
    hbiorth := fun i j => by
      simp only [smul_apply, Submodule.coe_smul, map_smul, smul_eq_mul, S.hbiorth i j]
      split_ifs with h
      · subst h
        have hne : S.toDynScale i ≠ 0 := S.toDynScale_ne_zero hc1 hc2 i
        rw [mul_one, ← Complex.ofReal_mul, mul_inv_cancel₀ hne, Complex.ofReal_one]
      · simp
    hnorm_weak := by
      simp only [toDynScale, Submodule.coe_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (S.norm_phi_pos .weak))]
      exact inv_mul_cancel₀ (S.norm_phi_pos .weak).ne'
    hnorm_amp := by
      simp only [toDynScale, Complex.ofReal_one, one_smul]
      exact S.hnorm_amp
    hnorm_frame1 := by
      have hfm : (S.phi .frame1 : H2Space a).2 ∈ formDomain D.ha :=
        mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp (S.phi .frame1).2).2⟩
      simp only [toDynScale, Submodule.coe_smul]
      rw [pinX_real_smul D.ha wPin (refP ν β) (profW' ν β) hfm, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact inv_mul_cancel₀ hc1
    hnorm_frame2 := by
      have hfm : (S.phi .frame2 : H2Space a).2 ∈ formDomain D.ha :=
        mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp (S.phi .frame2).2).2⟩
      simp only [toDynScale, Submodule.coe_smul]
      rw [pinX_real_smul D.ha wPin (refP ν β) (profW' ν β) hfm, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact inv_mul_cancel₀ hc2
    hnorm_fast := by
      simp only [toDynScale, Submodule.coe_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (S.norm_phi_pos .fast))]
      exact inv_mul_cancel₀ (S.norm_phi_pos .fast).ne'
    hphi_real := fun i x hx => by
      have h1 : (S.phi i : H2Space a).1 ∈ formDomain D.ha :=
        mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp (S.phi i).2).1⟩
      have h2 : (S.phi i : H2Space a).2 ∈ formDomain D.ha :=
        mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp (S.phi i).2).2⟩
      simp only [Submodule.coe_smul, Prod.smul_fst, Prod.smul_snd]
      rw [ouRep_smul_of_mem D.ha _ h1 (smul_mem_formDomain D.ha _ h1) hx,
        ouRep_smul_of_mem D.ha _ h2 (smul_mem_formDomain D.ha _ h2) hx]
      simp [(S.hphi_real i x hx).1, (S.hphi_real i x hx).2]
    heig_weak_neg := S.heig_weak_neg
    heig_pos := S.heig_pos
    resB := S.resB
    ωB := S.ωB
    θB := S.θB
    MB := S.MB
    hresB := S.hresB
  }⟩

lemma toFiveModeData_pinCoeff (S : FiveModeData' ν β a wPin D)
    (hc1 : S.pinCoeff .frame1 ≠ 0) (hc2 : S.pinCoeff .frame2 ≠ 0) (i : ModeIdx) :
    (S.toFiveModeData hc1 hc2).pinCoeff i = S.toDynScale i * S.pinCoeff i := by
  have hfm : (S.phi i : H2Space a).2 ∈ formDomain D.ha :=
    mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp (S.phi i).2).2⟩
  change (R10.pinX D.ha wPin (refP ν β) (profW' ν β)
    (((S.toDynScale i : ℝ) : ℂ) • (S.phi i : H2Space a))).re = _
  rw [pinX_real_smul D.ha wPin (refP ν β) (profW' ν β) hfm, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rfl

lemma toFiveModeData_sigmaRow (S : FiveModeData' ν β a wPin D)
    (hc1 : S.pinCoeff .frame1 ≠ 0) (hc2 : S.pinCoeff .frame2 ≠ 0) :
    (S.toFiveModeData hc1 hc2).sigmaRow = S.sigmaRow := by
  apply ContinuousLinearMap.ext; intro U
  simp only [FiveModeData.sigmaRow, FiveModeData'.sigmaRow, add_apply, smul_apply, smul_eq_mul,
    S.toFiveModeData_pinCoeff hc1 hc2]
  change ((S.toDynScale .weak * S.pinCoeff .weak : ℝ) : ℂ) *
      ((((S.toDynScale .weak)⁻¹ : ℝ) : ℂ) * S.psi .weak U) +
    ((S.toDynScale .amp * S.pinCoeff .amp : ℝ) : ℂ) *
      ((((S.toDynScale .amp)⁻¹ : ℝ) : ℂ) * S.psi .amp U) =
    (S.pinCoeff .weak : ℂ) * S.psi .weak U + (S.pinCoeff .amp : ℂ) * S.psi .amp U
  have hw : S.toDynScale .weak ≠ 0 := S.toDynScale_ne_zero hc1 hc2 .weak
  have ha : S.toDynScale .amp ≠ 0 := S.toDynScale_ne_zero hc1 hc2 .amp
  have h1 : (S.toDynScale .weak : ℂ) * (((S.toDynScale .weak)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hw, Complex.ofReal_one]
  have h2 : (S.toDynScale .amp : ℂ) * (((S.toDynScale .amp)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ ha, Complex.ofReal_one]
  calc ((S.toDynScale .weak * S.pinCoeff .weak : ℝ) : ℂ) *
        ((((S.toDynScale .weak)⁻¹ : ℝ) : ℂ) * S.psi .weak U) +
      ((S.toDynScale .amp * S.pinCoeff .amp : ℝ) : ℂ) *
        ((((S.toDynScale .amp)⁻¹ : ℝ) : ℂ) * S.psi .amp U)
      = ((S.toDynScale .weak : ℂ) * (((S.toDynScale .weak)⁻¹ : ℝ) : ℂ)) *
          ((S.pinCoeff .weak : ℂ) * S.psi .weak U) +
        ((S.toDynScale .amp : ℂ) * (((S.toDynScale .amp)⁻¹ : ℝ) : ℂ)) *
          ((S.pinCoeff .amp : ℂ) * S.psi .amp U) := by push_cast; ring
    _ = (S.pinCoeff .weak : ℂ) * S.psi .weak U + (S.pinCoeff .amp : ℂ) * S.psi .amp U := by
        rw [h1, h2, one_mul, one_mul]

lemma toFiveModeData_sigmaFn (S : FiveModeData' ν β a wPin D)
    (hc1 : S.pinCoeff .frame1 ≠ 0) (hc2 : S.pinCoeff .frame2 ≠ 0) (u v : ℝ → ℝ) :
    (S.toFiveModeData hc1 hc2).sigmaFn u v = S.sigmaFn u v := by
  unfold FiveModeData.sigmaFn FiveModeData'.sigmaFn FiveModeData.psiFn FiveModeData'.psiFn
  rw [S.toFiveModeData_pinCoeff hc1 hc2 .weak, S.toFiveModeData_pinCoeff hc1 hc2 .amp]
  have hw : S.toDynScale .weak ≠ 0 := S.toDynScale_ne_zero hc1 hc2 .weak
  have ha : S.toDynScale .amp ≠ 0 := S.toDynScale_ne_zero hc1 hc2 .amp
  set U : H2Space a := (R10.toLpOU a (fun x => (u x : ℂ)), R10.toLpOU a (fun x => (v x : ℂ)))
  change S.toDynScale .weak * S.pinCoeff .weak *
      ((((S.toDynScale .weak)⁻¹ : ℝ) : ℂ) * S.psi .weak U).re +
    S.toDynScale .amp * S.pinCoeff .amp *
      ((((S.toDynScale .amp)⁻¹ : ℝ) : ℂ) * S.psi .amp U).re =
    S.pinCoeff .weak * (S.psi .weak U).re + S.pinCoeff .amp * (S.psi .amp U).re
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  field_simp [hw, ha]

lemma toFiveModeData_deltaG (S : FiveModeData' ν β a wPin D)
    (hc1 : S.pinCoeff .frame1 ≠ 0) (hc2 : S.pinCoeff .frame2 ≠ 0) :
    (S.toFiveModeData hc1 hc2).deltaG = S.deltaG := by
  unfold FiveModeData.deltaG FiveModeData'.deltaG
  rw [S.toFiveModeData_sigmaFn hc1 hc2]

private lemma toFiveModeData_PsiAug (S : FiveModeData' ν β a wPin D)
    (hc1 : S.pinCoeff .frame1 ≠ 0) (hc2 : S.pinCoeff .frame2 ≠ 0) (j : ModeIdx) (x : AugSpace a) :
    (S.toFiveModeData hc1 hc2).PsiAug j x =
      (((S.toDynScale j)⁻¹ : ℝ) : ℂ) * S.PsiAug j x := rfl

private lemma toFiveModeData_PhiAug (S : FiveModeData' ν β a wPin D)
    (hc1 : S.pinCoeff .frame1 ≠ 0) (hc2 : S.pinCoeff .frame2 ≠ 0) (j : ModeIdx) :
    (S.toFiveModeData hc1 hc2).PhiAug j = ((S.toDynScale j : ℝ) : ℂ) • S.PhiAug j := by
  unfold FiveModeData.PhiAug FiveModeData'.PhiAug FiveModeData.kMode FiveModeData'.kMode
  rw [S.toFiveModeData_pinCoeff hc1 hc2 j]
  have hk : refP ν β * (S.toDynScale j * S.pinCoeff j) / (S.eig j + refP ν β) =
      S.toDynScale j * (refP ν β * S.pinCoeff j / (S.eig j + refP ν β)) := by ring
  change (((S.toDynScale j : ℝ) : ℂ) • (S.phi j : H2Space a) -
    ((refP ν β * (S.toDynScale j * S.pinCoeff j) / (S.eig j + refP ν β) : ℝ) : ℂ) •
      refColAt ν β a,
    ((refP ν β * (S.toDynScale j * S.pinCoeff j) / (S.eig j + refP ν β) : ℝ) : ℂ)) = _
  rw [hk]
  exact Prod.ext (by simp only [Prod.smul_fst, smul_sub, smul_smul, Complex.ofReal_mul])
    (by simp only [Prod.smul_snd, smul_eq_mul, Complex.ofReal_mul])

private lemma toFiveModeData_modeRankOne (S : FiveModeData' ν β a wPin D)
    (hc1 : S.pinCoeff .frame1 ≠ 0) (hc2 : S.pinCoeff .frame2 ≠ 0) (j : ModeIdx) (x : AugSpace a) :
    (S.toFiveModeData hc1 hc2).PsiAug j x • (S.toFiveModeData hc1 hc2).PhiAug j =
      S.PsiAug j x • S.PhiAug j := by
  have hj : S.toDynScale j ≠ 0 := S.toDynScale_ne_zero hc1 hc2 j
  rw [S.toFiveModeData_PsiAug hc1 hc2 j x, S.toFiveModeData_PhiAug hc1 hc2 j, smul_smul]
  congr 1
  have h1 : (((S.toDynScale j)⁻¹ : ℝ) : ℂ) * (S.toDynScale j : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hj, Complex.ofReal_one]
  calc (((S.toDynScale j)⁻¹ : ℝ) : ℂ) * S.PsiAug j x * (S.toDynScale j : ℂ)
      = ((((S.toDynScale j)⁻¹ : ℝ) : ℂ) * (S.toDynScale j : ℂ)) * S.PsiAug j x := by ring
    _ = S.PsiAug j x := by rw [h1, one_mul]

lemma toFiveModeData_projUnstable (S : FiveModeData' ν β a wPin D)
    (hc1 : S.pinCoeff .frame1 ≠ 0) (hc2 : S.pinCoeff .frame2 ≠ 0) :
    (S.toFiveModeData hc1 hc2).projUnstable = S.projUnstable := by
  apply ContinuousLinearMap.ext; intro x
  simp only [FiveModeData.projUnstable, FiveModeData'.projUnstable, sum_apply,
    ContinuousLinearMap.smulRight_apply]
  exact Finset.sum_congr rfl fun j _ => S.toFiveModeData_modeRankOne hc1 hc2 j x

lemma toFiveModeData_projStable (S : FiveModeData' ν β a wPin D)
    (hc1 : S.pinCoeff .frame1 ≠ 0) (hc2 : S.pinCoeff .frame2 ≠ 0) :
    (S.toFiveModeData hc1 hc2).projStable = S.projStable := by
  unfold FiveModeData.projStable FiveModeData'.projStable
  rw [S.toFiveModeData_projUnstable hc1 hc2]

lemma toFiveModeData_splitKernel (S : FiveModeData' ν β a wPin D)
    (hc1 : S.pinCoeff .frame1 ≠ 0) (hc2 : S.pinCoeff .frame2 ≠ 0) (t : ℝ) (x : AugSpace a) :
    (S.toFiveModeData hc1 hc2).splitKernel t x = S.splitKernel t x := by
  unfold FiveModeData.splitKernel FiveModeData'.splitKernel
  by_cases h1 : 0 < t
  · simp only [h1, ↓reduceIte]
    change S.augSemigroup t ((S.toFiveModeData hc1 hc2).projStable x) =
      S.augSemigroup t (S.projStable x)
    rw [S.toFiveModeData_projStable hc1 hc2]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : t < 0
    · simp only [h2, ↓reduceIte]
      refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ => ?_)
      have heig : (S.toFiveModeData hc1 hc2).eig j = S.eig j := rfl
      rw [heig, S.toFiveModeData_modeRankOne hc1 hc2 j x]
    · simp only [h2, ↓reduceIte]

lemma toFiveModeData_causalKernel (S : FiveModeData' ν β a wPin D)
    (hc1 : S.pinCoeff .frame1 ≠ 0) (hc2 : S.pinCoeff .frame2 ≠ 0) (t : ℝ) (x : AugSpace a) :
    (S.toFiveModeData hc1 hc2).causalKernel t x = S.causalKernel t x := by
  unfold FiveModeData.causalKernel FiveModeData'.causalKernel
  split_ifs
  · change S.augSemigroup t ((S.toFiveModeData hc1 hc2).projStable x) =
      S.augSemigroup t (S.projStable x)
    rw [S.toFiveModeData_projStable hc1 hc2]
  · rfl

lemma toFiveModeData_projCentral (S : FiveModeData' ν β a wPin D)
    (hc1 : S.pinCoeff .frame1 ≠ 0) (hc2 : S.pinCoeff .frame2 ≠ 0) :
    (S.toFiveModeData hc1 hc2).projCentral = S.projCentral := rfl

lemma toFiveModeData_projComp (S : FiveModeData' ν β a wPin D)
    (hc1 : S.pinCoeff .frame1 ≠ 0) (hc2 : S.pinCoeff .frame2 ≠ 0) :
    (S.toFiveModeData hc1 hc2).projComp = S.projComp := rfl

lemma toFiveModeData_artOp (S : FiveModeData' ν β a wPin D)
    (hc1 : S.pinCoeff .frame1 ≠ 0) (hc2 : S.pinCoeff .frame2 ≠ 0) :
    (S.toFiveModeData hc1 hc2).artOp = S.artOp := rfl

lemma toFiveModeData_augLinOp (S : FiveModeData' ν β a wPin D)
    (hc1 : S.pinCoeff .frame1 ≠ 0) (hc2 : S.pinCoeff .frame2 ≠ 0) :
    (S.toFiveModeData hc1 hc2).augLinOp = S.augLinOp := rfl

lemma toFiveModeData_augSemigroup (S : FiveModeData' ν β a wPin D)
    (hc1 : S.pinCoeff .frame1 ≠ 0) (hc2 : S.pinCoeff .frame2 ≠ 0) (t : ℝ) :
    (S.toFiveModeData hc1 hc2).augSemigroup t = S.augSemigroup t := rfl

lemma toFiveModeData_modeRedInv (S : FiveModeData' ν β a wPin D)
    (hc1 : S.pinCoeff .frame1 ≠ 0) (hc2 : S.pinCoeff .frame2 ≠ 0) (j : ModeIdx) :
    (S.toFiveModeData hc1 hc2).modeRedInv j = S.modeRedInv j := rfl

end FiveModeData'

/-- Exact conversion from `ProfileFamily'` to `DynStmt2.ProfileFamily` on `[β₁, ∞)` given
frame-pin nonvanishing `c_1 ≠ 0, c_2 ≠ 0` on `[β₁, ∞)`. -/
noncomputable def ProfileFamily'.toProfileFamily {ν : ℝ} {wPin : ℝ → ℝ} {βmin β₁ : ℝ}
    (PF' : ProfileFamily' ν wPin βmin) (hβ₁ : βmin ≤ β₁)
    (hpin : ∀ β (hβ : β₁ ≤ β),
      (PF'.five β (hβ₁.trans hβ)).pinCoeff .frame1 ≠ 0 ∧
      (PF'.five β (hβ₁.trans hβ)).pinCoeff .frame2 ≠ 0) :
    ProfileFamily ν wPin β₁ :=
  ⟨lt_of_lt_of_le PF'.hβmin hβ₁, PF'.hν1, PF'.hν2, PF'.hwPin,
    fun β hβ => ⟨PF'.coupled β (hβ₁.trans hβ),
      (PF'.five β (hβ₁.trans hβ)).toFiveModeData (hpin β hβ).1 (hpin β hβ).2⟩⟩

end BridgeToDynStmt2

/-! ### Section 4: Unconditional construction of `canonPF'` from `Canon1.lean` + Parts I–IV -/

section CanonPFConstruction

/-- Canonical diffusivity margin `ε_* > 0` (clamped to `≤ 1 / 2` so `1 < ν⁻¹ < 1 + ε_*` implies
`2 / 3 < ν < 1`, hence `1 / 2 ≤ ν < 1`). -/
noncomputable def canonEpsStar : ℝ :=
  min (SpecChain.frozenallv4_five_family canonColdFamily).choose (1 / 2)

lemma canonEpsStar_pos : 0 < canonEpsStar :=
  lt_min (SpecChain.frozenallv4_five_family canonColdFamily).choose_spec.1 (by norm_num)

lemma canonEpsStar_le_half : canonEpsStar ≤ 1 / 2 := min_le_right _ _

lemma nu_bounds_of_canonEpsStar {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar) :
    1 / 2 ≤ ν ∧ ν < 1 ∧
      ν⁻¹ < 1 + (SpecChain.frozenallv4_five_family canonColdFamily).choose := by
  have hν_pos : 0 < ν := inv_pos.mp (by linarith)
  have hν_lt1 : ν < 1 := by
    have h1 : ν < (1 : ℝ)⁻¹ := (lt_inv_comm₀ zero_lt_one hν_pos).mp hL1
    simpa using h1
  have hL_le : ν⁻¹ < 1 + 1 / 2 := lt_of_lt_of_le hL2 (by linarith [canonEpsStar_le_half])
  have hν_ge : 1 / 2 ≤ ν := by
    have : ν⁻¹ ≤ 2 := by linarith
    have h2 : (2 : ℝ)⁻¹ ≤ ν := by
      rw [← inv_inv ν]
      exact inv_anti₀ (by linarith) this
    linarith
  have hmin : canonEpsStar ≤ (SpecChain.frozenallv4_five_family canonColdFamily).choose :=
    min_le_left _ _
  exact ⟨hν_ge, hν_lt1, by linarith⟩

/-- Bundled pointwise spectral & regularity properties of `Canon.*` at `(ν, β)`. Using a `Prop`
structure gives O(1) field projections instead of deep `And.right` chains. -/
private structure CanonPointSpec (ν β ρ_f : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (ha : 0 < Canon.a canonK canonK' ν β) : Prop where
  hcanProf : Canon.IsCanonProf canonK canonK' ν β (Canon.prof canonK canonK' ν β)
  hP_pos : 0 < refP ν β
  hFa_dom : refColAt ν β (Canon.a canonK canonK' ν β) ∈ (ouDomain ha).prod (ouDomain ha)
  ha800 : 800 ≤ Canon.a canonK canonK' ν β
  hPs0 : 0 < Canon.Ps canonK canonK' ν β
  hS_neg : Canon.lamS canonK canonK' ν β < 0
  hA_pos : 0 < Canon.lamA canonK canonK' ν β
  hA1 : Canon.lamA canonK canonK' ν β < Canon.lam1 canonK canonK' ν β
  h12 : Canon.lam1 canonK canonK' ν β < Canon.lam2 canonK canonK' ν β
  h2F : Canon.lam2 canonK canonK' ν β < Canon.lamF canonK canonK' ν β
  hS_le1 : |Canon.lamS canonK canonK' ν β| ≤ 1
  hA_le1 : |Canon.lamA canonK canonK' ν β| ≤ 1
  hexh : ∀ z : ℂ, -(Canon.a canonK canonK' ν β / 32) ≤ z.re →
    (z ∉ nonEig (Canon.L canonK canonK' ν β hν1 hν2.le ha) ↔
      z = (Canon.lamS canonK canonK' ν β : ℂ) ∨ z = (Canon.lamA canonK canonK' ν β : ℂ) ∨
      z = (Canon.lam1 canonK canonK' ν β : ℂ) ∨ z = (Canon.lam2 canonK canonK' ν β : ℂ) ∨
      z = (Canon.lamF canonK canonK' ν β : ℂ))
  hSpS : sphere (pocketZ0 (Canon.a canonK canonK' ν β) ν)
      (1 / 4 * ‖pocketZ0 (Canon.a canonK canonK' ν β) ν‖) ⊆
      nonEig (Canon.L canonK canonK' ν β hν1 hν2.le ha)
  hdS : dist (Canon.lamS canonK canonK' ν β : ℂ) (pocketZ0 (Canon.a canonK canonK' ν β) ν) <
      1 / 4 * ‖pocketZ0 (Canon.a canonK canonK' ν β) ν‖
  hrankS : Module.finrank ℂ (LinearMap.range
      (Canon.rieszS canonK canonK' ν β hν1 hν2.le ha :
        Canon.H2 (Canon.a canonK canonK' ν β) →ₗ[ℂ] Canon.H2 (Canon.a canonK canonK' ν β))) = 1
  hSpA : sphere (0 : ℂ)
      (2 * Canon.a canonK canonK' ν β * pocketN0 / kumG (Canon.a canonK canonK' ν β / 2)) ⊆
      nonEig (Canon.L canonK canonK' ν β hν1 hν2.le ha)
  hdA : |Canon.lamA canonK canonK' ν β| <
      2 * Canon.a canonK canonK' ν β * pocketN0 / kumG (Canon.a canonK canonK' ν β / 2)
  hrankA : Module.finrank ℂ (LinearMap.range
      (Canon.rieszA canonK canonK' ν β hν1 hν2.le ha :
        Canon.H2 (Canon.a canonK canonK' ν β) →ₗ[ℂ] Canon.H2 (Canon.a canonK canonK' ν β))) = 1
  hSp1 : sphere (Canon.a canonK canonK' ν β : ℂ) (Canon.a canonK canonK' ν β / 8) ⊆
      nonEig (Canon.L canonK canonK' ν β hν1 hν2.le ha)
  hd1 : dist (Canon.lam1 canonK canonK' ν β : ℂ) (Canon.a canonK canonK' ν β : ℂ) <
      Canon.a canonK canonK' ν β / 8
  hrank1 : Module.finrank ℂ (LinearMap.range
      (Canon.riesz1 canonK canonK' ν β hν1 hν2.le ha :
        Canon.H2 (Canon.a canonK canonK' ν β) →ₗ[ℂ] Canon.H2 (Canon.a canonK canonK' ν β))) = 1
  hSp2 : sphere (2 * (Canon.a canonK canonK' ν β : ℂ)) (Canon.a canonK canonK' ν β / 8) ⊆
      nonEig (Canon.L canonK canonK' ν β hν1 hν2.le ha)
  hd2 : dist (Canon.lam2 canonK canonK' ν β : ℂ) (2 * (Canon.a canonK canonK' ν β : ℂ)) <
      Canon.a canonK canonK' ν β / 8
  hrank2 : Module.finrank ℂ (LinearMap.range
      (Canon.riesz2 canonK canonK' ν β hν1 hν2.le ha :
        Canon.H2 (Canon.a canonK canonK' ν β) →ₗ[ℂ] Canon.H2 (Canon.a canonK canonK' ν β))) = 1
  hSpF : sphere (((Canon.Ps canonK canonK' ν β ^ 2 * Canon.innerOmega1 ν : ℝ) : ℂ))
      (ρ_f * Canon.Ps canonK canonK' ν β ^ 2) ⊆
      nonEig (Canon.L canonK canonK' ν β hν1 hν2.le ha)
  hdF : dist (Canon.lamF canonK canonK' ν β : ℂ)
      (((Canon.Ps canonK canonK' ν β ^ 2 * Canon.innerOmega1 ν : ℝ) : ℂ)) <
      ρ_f * Canon.Ps canonK canonK' ν β ^ 2
  hrankF : Module.finrank ℂ (LinearMap.range
      (Canon.rieszF canonK canonK' ν β hν1 hν2.le ha ρ_f :
        Canon.H2 (Canon.a canonK canonK' ν β) →ₗ[ℂ] Canon.H2 (Canon.a canonK canonK' ν β))) = 1
  hphiA_eig : Canon.L canonK canonK' ν β hν1 hν2.le ha
      (Canon.phiA canonK canonK' ν β hν1 hν2.le ha) =
      (Canon.lamA canonK canonK' ν β : ℂ) •
        (Canon.phiA canonK canonK' ν β hν1 hν2.le ha : Canon.H2 (Canon.a canonK canonK' ν β))
  hphiA_0 : ouRep ha (Canon.phiA canonK canonK' ν β hν1 hν2.le ha :
      Canon.H2 (Canon.a canonK canonK' ν β)).1 0 = 1
  hphiA_star : star (Canon.phiA canonK canonK' ν β hν1 hν2.le ha :
      Canon.H2 (Canon.a canonK canonK' ν β)) =
      (Canon.phiA canonK canonK' ν β hν1 hν2.le ha : Canon.H2 (Canon.a canonK canonK' ν β))

set_option maxHeartbeats 2400000 in
/-- Internal `ν`-level witness bundle extracting the fast circle radius `ρ_f`, threshold `βmin`,
and the per-`β` spectral + regularity facts directly for `Canon.*` objects. -/
private theorem canon_pointwise_spec {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar) :
    ∃ (ρ_f βmin : ℝ), 0 < ρ_f ∧ ρ_f < Canon.innerOmega1 ν / 4 ∧ 1 < βmin ∧
      ∀ β ≥ βmin,
        ∃ (ha : 0 < Canon.a canonK canonK' ν β),
          CanonPointSpec ν β ρ_f (nu_bounds_of_canonEpsStar hL1 hL2).1
            (nu_bounds_of_canonEpsStar hL1 hL2).2.1 ha := by
  obtain ⟨_, _, hL2'⟩ := nu_bounds_of_canonEpsStar hL1 hL2
  have hfive_all := (SpecChain.frozenallv4_five_family canonColdFamily).choose_spec.2 hL1 hL2'
  obtain ⟨hν1, hν2, Ω₁, ρ_f, C_f, CN_f, KN, DN, β_five,
    hΩ₁, hρ_f, hρ_f_lt, hCf, hCNf, hKN, huniq_Ω,
    Ps_fn, lamS_fn, lamA_fn, lam1_fn, lam2_fn, lamF_fn,
    -, -, -, -, hfive⟩ := hfive_all
  have hΩ_eq : Canon.innerOmega1 ν = Ω₁ := Canon.innerOmega1_eq hΩ₁ huniq_Ω
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, β_loc, hloc⟩ :=
    CentralSp.centralspacev4_local_family canonColdFamily hν1 hν2
      (le_refl pocketN0) (r := 1 / 4) (by norm_num) (by norm_num) (K_strip := 100) (by norm_num)
  obtain ⟨_, _, β_amp, hamp, _⟩ := ampv4_family_stated canonColdFamily hν1 hν2
  obtain ⟨β_se, hse⟩ := scale_error_eventually (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨A₁, hA₁⟩ := eventually_pow_le_exp_half 44 (c := 4 * CN_f / ρ_f) (by positivity)
  obtain ⟨A₂, hA₂⟩ := eventually_pow_le_exp_half 2 (c := 4 / Ω₁) (by positivity)
  obtain ⟨KN_sc, _, hsc_all⟩ := family_scale_data canonColdFamily 1 one_pos
  obtain ⟨_, _, β_m, hmZero⟩ := hsc_all KN_sc le_rfl
  set A_big : ℝ := max (max A₁ A₂) 800
  set βmin : ℝ := max (max (max β_five β_loc) (max β_amp β_se))
    (max β_m (max (Real.exp A_big) 2))
  have hβmin1 : 1 < βmin := by
    have h2 : (2 : ℝ) ≤ βmin :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    linarith
  refine ⟨ρ_f, βmin, hρ_f, by rw [hΩ_eq]; exact hρ_f_lt, hβmin1, fun β hβ => ?_⟩
  have hβ_five : β_five ≤ β :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hβ
  have hβ_loc : β_loc ≤ β :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hβ
  have hβ_amp : β_amp ≤ β :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hβ
  have hβ_se : β_se ≤ β :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hβ
  have hβ_m : β_m ≤ β :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have hβ_exp : Real.exp A_big ≤ β :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hβ
  have hβ_pos : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβ_exp
  -- Unpack `frozenallv4_five_family`
  obtain ⟨ha, Pr, R, hPE, hPμ, hPF, HR, hPs0, ⟨ξm, hξm, hmax, hPs_eq⟩,
    hS_neg, hA_pos, hA1, h12, h2F, hexh,
    hSpS, hdS, _, hrankS,
    hSpA, hdA, _, hrankA,
    hSp1, hd1, _, hrank1,
    hSp2, hd2, _, hrank2,
    hSpF, hrF, _, hrankF, _, _⟩ := hfive β hβ_five
  -- Unpack `centralspacev4_local_family`
  obtain ⟨_, Pr_loc, R_loc, Ps_loc, lamS_loc, lamA_loc, φS_loc, φA_loc, ψA_loc,
    hPE_loc, hPμ_loc, hPF_loc, _, _, ha800, hPs_loc0, hrat_loc,
    ⟨ξm_loc, hξm_loc, hmax_loc, hPs_loc_eq⟩, HR_loc,
    _, hlamS_loc_le1, _, hφS_loc_eig, hφS_loc_norm, _, hPis_φS_loc,
    _, hlamA_loc_lt, _, hlamA_loc_le1, hφA_loc_eig, hφA_loc_0, _, _, hφA_loc_star,
    hψA_loc_1, hψA_loc_P, _, _, _, _, _, _, _, _, _, _, _⟩ := hloc β hβ_loc
  -- Unpack `ampv4_family_stated`
  obtain ⟨_, hS_st, _, _, _, _⟩ := hamp β hβ_amp
  -- Unpack `family_scale_data` for `log β ≤ a`
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, ha_ge_log, _, _, _, _, _, _⟩ := hmZero β hβ_m ν hνI
  -- Identify `Canon.prof`, `Canon.L`, `Canon.res`, `Canon.Ps`
  have hcanProf : Canon.IsCanonProf canonK canonK' ν β (Canon.prof canonK canonK' ν β) :=
    Canon.isCanonProf_of_exists hPE hPμ hPF
  have hL_eq : coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
      (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)) = Canon.L canonK canonK' ν β hν1 hν2.le ha :=
    Canon.coupledLin_eq_canonL hν1 hν2.le ha hPE hPμ hPF
  have hL_loc_eq : coupledLin ha hν1 hν2.le Pr_loc.Vm Pr_loc.Bm
      (Pr_loc.Cm (lt_of_lt_of_le (by norm_num) hν1))
      (Pr_loc.Rm (lt_of_lt_of_le (by norm_num) hν1)) = Canon.L canonK canonK' ν β hν1 hν2.le ha :=
    Canon.coupledLin_eq_canonL hν1 hν2.le ha hPE_loc hPμ_loc hPF_loc
  rw [hL_eq] at HR hexh hSpS hSpA hSp1 hSp2 hSpF
  rw [hL_loc_eq] at HR_loc
  have hPs_can : Canon.Ps canonK canonK' ν β = Ps_fn β := by
    rw [Canon.Ps_eq_of_maximizer hξm hmax, ← hPs_eq]
  have hPs_loc_eq_can : Ps_loc = Canon.Ps canonK canonK' ν β := by
    rw [hPs_loc_eq, ← Canon.Ps_eq_of_maximizer hξm_loc hmax_loc]
  -- Riesz projections equal `Canon.riesz*`
  have hrS_pos : 0 < 1 / 4 * ‖pocketZ0 (mZero canonK canonK' β ν).2.2.2.1 ν‖ := by
    have : 0 ≤ dist (lamS_fn β : ℂ) (pocketZ0 (mZero canonK canonK' β ν).2.2.2.1 ν) := dist_nonneg
    linarith only [this, hdS]
  have hrA_pos : 0 < 2 * (mZero canonK canonK' β ν).2.2.2.1 * pocketN0 /
      kumG ((mZero canonK canonK' β ν).2.2.2.1 / 2) := by
    have : 0 ≤ |lamA_fn β| := abs_nonneg _
    linarith only [this, hdA]
  have hR_eq_S : rieszP R (pocketZ0 (mZero canonK canonK' β ν).2.2.2.1 ν)
        (1 / 4 * ‖pocketZ0 (mZero canonK canonK' β ν).2.2.2.1 ν‖) =
      Canon.rieszS canonK canonK' ν β hν1 hν2.le ha :=
    Canon.rieszP_res_eq hν1 hν2.le ha HR hrS_pos.le hSpS
  have hR_loc_S : rieszP R_loc (pocketZ0 (mZero canonK canonK' β ν).2.2.2.1 ν)
        (1 / 4 * ‖pocketZ0 (mZero canonK canonK' β ν).2.2.2.1 ν‖) =
      Canon.rieszS canonK canonK' ν β hν1 hν2.le ha :=
    Canon.rieszP_res_eq hν1 hν2.le ha HR_loc hrS_pos.le hSpS
  have hR_eq_A : rieszP R 0 (2 * (mZero canonK canonK' β ν).2.2.2.1 * pocketN0 /
        kumG ((mZero canonK canonK' β ν).2.2.2.1 / 2)) =
      Canon.rieszA canonK canonK' ν β hν1 hν2.le ha :=
    Canon.rieszP_res_eq hν1 hν2.le ha HR hrA_pos.le hSpA
  have hR_loc_A : rieszP R_loc 0 (2 * (mZero canonK canonK' β ν).2.2.2.1 * pocketN0 /
        kumG ((mZero canonK canonK' β ν).2.2.2.1 / 2)) =
      Canon.rieszA canonK canonK' ν β hν1 hν2.le ha :=
    Canon.rieszP_res_eq hν1 hν2.le ha HR_loc hrA_pos.le hSpA
  have hR_eq_1 : rieszP R ((mZero canonK canonK' β ν).2.2.2.1 : ℂ)
        ((mZero canonK canonK' β ν).2.2.2.1 / 8) =
      Canon.riesz1 canonK canonK' ν β hν1 hν2.le ha :=
    Canon.rieszP_res_eq hν1 hν2.le ha HR (by positivity) hSp1
  have hR_eq_2 : rieszP R (2 * ((mZero canonK canonK' β ν).2.2.2.1 : ℂ))
        ((mZero canonK canonK' β ν).2.2.2.1 / 8) =
      Canon.riesz2 canonK canonK' ν β hν1 hν2.le ha :=
    Canon.rieszP_res_eq hν1 hν2.le ha HR (by positivity) hSp2
  have hR_eq_F : rieszP R (((Ps_fn β ^ 2 * Ω₁ : ℝ) : ℂ)) (ρ_f * Ps_fn β ^ 2) =
      Canon.rieszF canonK canonK' ν β hν1 hν2.le ha ρ_f := by
    unfold Canon.rieszF
    rw [hPs_can, hΩ_eq]
    exact Canon.rieszP_res_eq hν1 hν2.le ha HR (by positivity) hSpF
  rw [hR_eq_S] at hrankS
  rw [hR_eq_A] at hrankA
  rw [hR_eq_1] at hrank1
  rw [hR_eq_2] at hrank2
  rw [hR_eq_F] at hrankF
  -- `Pstar a` positivity and lower bound `exp(a / 2) ≤ Pstar a`, `Ps ≥ Pstar a / 2`
  have ha1 : 1 ≤ (mZero canonK canonK' β ν).2.2.2.1 := by linarith only [ha800]
  have hPstar_lb : Real.sqrt (mZero canonK canonK' β ν).2.2.2.1 *
      Real.exp ((mZero canonK canonK' β ν).2.2.2.1 / 2) ≤ Pstar (mZero canonK canonK' β ν).2.2.2.1 :=
    (Pstar_bounds ha1).1
  have hP_pos : 0 < Pstar (mZero canonK canonK' β ν).2.2.2.1 :=
    lt_of_lt_of_le (mul_pos (Real.sqrt_pos.mpr ha) (Real.exp_pos _)) hPstar_lb
  have hexp_le_Pstar : Real.exp ((mZero canonK canonK' β ν).2.2.2.1 / 2) ≤
      Pstar (mZero canonK canonK' β ν).2.2.2.1 := by
    have hs1 : 1 ≤ Real.sqrt (mZero canonK canonK' β ν).2.2.2.1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt ha1
    calc Real.exp ((mZero canonK canonK' β ν).2.2.2.1 / 2)
        = 1 * Real.exp ((mZero canonK canonK' β ν).2.2.2.1 / 2) := (one_mul _).symm
      _ ≤ Real.sqrt (mZero canonK canonK' β ν).2.2.2.1 *
          Real.exp ((mZero canonK canonK' β ν).2.2.2.1 / 2) :=
          mul_le_mul_of_nonneg_right hs1 (Real.exp_pos _).le
      _ ≤ Pstar (mZero canonK canonK' β ν).2.2.2.1 := hPstar_lb
  have hPs_ge_half : Pstar (mZero canonK canonK' β ν).2.2.2.1 / 2 ≤ Ps_fn β := by
    have hse_β := hse β hβ_se
    have hrat' : |Ps_fn β / Pstar (mZero canonK canonK' β ν).2.2.2.1 - 1| ≤ 1 / 2 := by
      rw [← hPs_can, ← hPs_loc_eq_can]
      exact hrat_loc.trans hse_β
    have h1 := (abs_le.mp hrat').1
    have h2 : 1 / 2 ≤ Ps_fn β / Pstar (mZero canonK canonK' β ν).2.2.2.1 := by linarith only [h1]
    rw [le_div_iff₀ hP_pos] at h2
    linarith only [h2]
  -- `A_big ≤ a`
  have ha_ge_Abig : A_big ≤ (mZero canonK canonK' β ν).2.2.2.1 := by
    have hlog : A_big ≤ Real.log β := (Real.le_log_iff_exp_le hβ_pos).mpr hβ_exp
    exact hlog.trans ha_ge_log
  have ha_ge_A1 : A₁ ≤ (mZero canonK canonK' β ν).2.2.2.1 :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ha_ge_Abig
  have ha_ge_A2 : A₂ ≤ (mZero canonK canonK' β ν).2.2.2.1 :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ha_ge_Abig
  -- `CN_f * a^44 / Ps < ρ_f` and `2 * a^2 ≤ lamF`
  have hCN_lt_ρ : CN_f * (mZero canonK canonK' β ν).2.2.2.1 ^ 44 / Ps_fn β < ρ_f := by
    have h1 : (4 * CN_f / ρ_f) * (mZero canonK canonK' β ν).2.2.2.1 ^ 44 ≤
        Real.exp ((mZero canonK canonK' β ν).2.2.2.1 / 2) := hA₁ _ ha_ge_A1
    have h1' : 2 * (2 * CN_f * (mZero canonK canonK' β ν).2.2.2.1 ^ 44 / ρ_f) =
        (4 * CN_f / ρ_f) * (mZero canonK canonK' β ν).2.2.2.1 ^ 44 := by ring
    have h2 : 2 * CN_f * (mZero canonK canonK' β ν).2.2.2.1 ^ 44 / ρ_f ≤ Ps_fn β := by
      linarith only [h1, h1', hexp_le_Pstar, hPs_ge_half]
    rw [div_lt_iff₀ hPs0]
    have h3 : 2 * CN_f * (mZero canonK canonK' β ν).2.2.2.1 ^ 44 ≤ ρ_f * Ps_fn β := by
      have := (div_le_iff₀ hρ_f).mp h2; linarith only [this]
    have h4 : 0 < CN_f * (mZero canonK canonK' β ν).2.2.2.1 ^ 44 := by positivity
    linarith only [h3, h4]
  have hdF_lt : |lamF_fn β / Ps_fn β ^ 2 - Ω₁| < ρ_f := lt_of_le_of_lt hrF hCN_lt_ρ
  have hdF_dist : dist (lamF_fn β : ℂ) (((Ps_fn β ^ 2 * Ω₁ : ℝ) : ℂ)) < ρ_f * Ps_fn β ^ 2 := by
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hPs2 : 0 < Ps_fn β ^ 2 := sq_pos_of_pos hPs0
    have h1 := mul_lt_mul_of_pos_right hdF_lt hPs2
    have h2 : |lamF_fn β / Ps_fn β ^ 2 - Ω₁| * Ps_fn β ^ 2 = |lamF_fn β - Ps_fn β ^ 2 * Ω₁| := by
      calc |lamF_fn β / Ps_fn β ^ 2 - Ω₁| * Ps_fn β ^ 2
          = |lamF_fn β / Ps_fn β ^ 2 - Ω₁| * |Ps_fn β ^ 2| := by rw [abs_of_pos hPs2]
        _ = |(lamF_fn β / Ps_fn β ^ 2 - Ω₁) * Ps_fn β ^ 2| := (abs_mul _ _).symm
        _ = |lamF_fn β - Ps_fn β ^ 2 * Ω₁| := by congr 1; field_simp [hPs2.ne']
    rwa [h2] at h1
  have hlamF_ge_2a2 : 2 * (mZero canonK canonK' β ν).2.2.2.1 ^ 2 ≤ lamF_fn β := by
    have h1 : (4 / Ω₁) * (mZero canonK canonK' β ν).2.2.2.1 ^ 2 ≤
        Real.exp ((mZero canonK canonK' β ν).2.2.2.1 / 2) := hA₂ _ ha_ge_A2
    have h1' : 2 * (2 * (mZero canonK canonK' β ν).2.2.2.1 ^ 2 / Ω₁) =
        (4 / Ω₁) * (mZero canonK canonK' β ν).2.2.2.1 ^ 2 := by ring
    have h2 : 2 * (mZero canonK canonK' β ν).2.2.2.1 ^ 2 / Ω₁ ≤ Ps_fn β := by
      linarith only [h1, h1', hexp_le_Pstar, hPs_ge_half]
    have hlamF_lo : (Ω₁ / 2) * Ps_fn β ^ 2 ≤ lamF_fn β := by
      have habs := (abs_lt.mp hdF_lt).1
      have h3 : Ω₁ / 2 ≤ lamF_fn β / Ps_fn β ^ 2 := by linarith only [habs, hρ_f_lt, hΩ₁]
      exact (le_div_iff₀ (sq_pos_of_pos hPs0)).mp h3
    have h4 : 2 * (mZero canonK canonK' β ν).2.2.2.1 ^ 2 ≤ Ω₁ * Ps_fn β := by
      have := (div_le_iff₀ hΩ₁).mp h2; linarith only [this]
    have hPs2_ge : 2 * Ps_fn β ≤ Ps_fn β ^ 2 := by
      have he4 : 4 ≤ Real.exp ((mZero canonK canonK' β ν).2.2.2.1 / 2) := by
        have hlin : (4 : ℝ) ≤ (mZero canonK canonK' β ν).2.2.2.1 / 2 + 1 := by linarith only [ha800]
        exact hlin.trans (Real.add_one_le_exp ((mZero canonK canonK' β ν).2.2.2.1 / 2))
      have hPs_ge2 : 2 ≤ Ps_fn β := by linarith only [he4, hexp_le_Pstar, hPs_ge_half]
      rw [sq]
      exact mul_le_mul_of_nonneg_right hPs_ge2 hPs0.le
    calc 2 * (mZero canonK canonK' β ν).2.2.2.1 ^ 2
        ≤ Ω₁ * Ps_fn β := h4
      _ = (Ω₁ / 2) * (2 * Ps_fn β) := by ring
      _ ≤ (Ω₁ / 2) * Ps_fn β ^ 2 := mul_le_mul_of_nonneg_left hPs2_ge (by positivity)
      _ ≤ lamF_fn β := hlamF_lo
  -- Helper: every `z ∉ nonEig L` gives a nonzero eigenvector
  have hex_of_not_nonEig : ∀ z : ℂ, z ∉ nonEig (Canon.L canonK canonK' ν β hν1 hν2.le ha) →
      ∃ w : (ouDomain ha).prod (ouDomain ha), w.1 ≠ 0 ∧
        Canon.L canonK canonK' ν β hν1 hν2.le ha w = z • w.1 := by
    intro z hz
    by_contra hno; push Not at hno
    exact hz fun w hw => by by_contra hw0; exact hno w hw0 hw
  -- Identify `lamS_loc = lamS_fn β` and `lamA_loc = lamA_fn β` using rank-1 Riesz projections!
  have hφS_loc_eig' : Canon.L canonK canonK' ν β hν1 hν2.le ha φS_loc =
      (lamS_loc : ℂ) • φS_loc.1 :=
    (congrArg (fun T => T φS_loc) hL_loc_eq).symm.trans hφS_loc_eig
  have hφS_loc_ne : φS_loc.1 ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hφS_loc_norm; norm_num at hφS_loc_norm
  have hPis_φS_can : Canon.rieszS canonK canonK' ν β hν1 hν2.le ha φS_loc.1 = φS_loc.1 := by
    rw [← hR_loc_S]; exact hPis_φS_loc
  have hφA_loc_eig' : Canon.L canonK canonK' ν β hν1 hν2.le ha φA_loc =
      (lamA_loc : ℂ) • φA_loc.1 :=
    (congrArg (fun T => T φA_loc) hL_loc_eq).symm.trans hφA_loc_eig
  have hφA_loc_ne : φA_loc.1 ≠ 0 := by
    intro h0
    have := hφA_loc_0
    rw [h0, Prod.fst_zero, CentralSp.ouRep_zero ha le_rfl] at this
    exact zero_ne_one this
  have hre_A : -((mZero canonK canonK' β ν).2.2.2.1 / 32) ≤ (lamA_fn β : ℂ).re := by
    simp only [Complex.ofReal_re]; linarith only [hA_pos, ha800]
  have hre_1 : -((mZero canonK canonK' β ν).2.2.2.1 / 32) ≤ (lam1_fn β : ℂ).re := by
    simp only [Complex.ofReal_re]; linarith only [hA_pos, hA1, ha800]
  have hre_2 : -((mZero canonK canonK' β ν).2.2.2.1 / 32) ≤ (lam2_fn β : ℂ).re := by
    simp only [Complex.ofReal_re]; linarith only [hA_pos, hA1, h12, ha800]
  have hre_F : -((mZero canonK canonK' β ν).2.2.2.1 / 32) ≤ (lamF_fn β : ℂ).re := by
    simp only [Complex.ofReal_re]; linarith only [hA_pos, hA1, h12, h2F, ha800]
  have hlamS_loc_in : dist (lamS_loc : ℂ) (pocketZ0 (mZero canonK canonK' β ν).2.2.2.1 ν) <
      1 / 4 * ‖pocketZ0 (mZero canonK canonK' β ν).2.2.2.1 ν‖ := by
    by_contra hnot
    push Not at hnot
    rcases eq_or_lt_of_le hnot with heq | hgt
    · have hmem : (lamS_loc : ℂ) ∈ sphere (pocketZ0 (mZero canonK canonK' β ν).2.2.2.1 ν)
          (1 / 4 * ‖pocketZ0 (mZero canonK canonK' β ν).2.2.2.1 ν‖) :=
        mem_sphere.mpr heq.symm
      exact hφS_loc_ne (hSpS hmem φS_loc hφS_loc_eig')
    · have h0 := rieszP_eigen_out (Canon.res_isResolventOn hν1 hν2.le ha) hrS_pos.le hSpS
        ((Canon.res_differentiableOn hν1 hν2.le ha).continuousOn.mono hSpS) φS_loc hφS_loc_eig' hgt
      change Canon.rieszS canonK canonK' ν β hν1 hν2.le ha φS_loc.1 = 0 at h0
      rw [hPis_φS_can] at h0
      exact hφS_loc_ne h0
  have hz0_lt : ‖pocketZ0 (mZero canonK canonK' β ν).2.2.2.1 ν‖ < 4 / 3 := by
    have htri : ‖pocketZ0 (mZero canonK canonK' β ν).2.2.2.1 ν‖ - ‖(lamS_loc : ℂ)‖ ≤
        dist (lamS_loc : ℂ) (pocketZ0 (mZero canonK canonK' β ν).2.2.2.1 ν) := by
      rw [dist_comm, dist_eq_norm]; exact norm_sub_norm_le _ _
    have hnl : ‖(lamS_loc : ℂ)‖ ≤ 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
    linarith only [htri, hnl, hlamS_loc_in]
  have hlamS_fn_abs : |lamS_fn β| < 2 := by
    have htri : ‖(lamS_fn β : ℂ)‖ - ‖pocketZ0 (mZero canonK canonK' β ν).2.2.2.1 ν‖ ≤
        dist (lamS_fn β : ℂ) (pocketZ0 (mZero canonK canonK' β ν).2.2.2.1 ν) := by
      rw [dist_eq_norm]; exact norm_sub_norm_le _ _
    rw [Complex.norm_real, Real.norm_eq_abs] at htri
    linarith only [htri, hz0_lt, hdS]
  have hre_S_fn : -((mZero canonK canonK' β ν).2.2.2.1 / 32) ≤ (lamS_fn β : ℂ).re := by
    simp only [Complex.ofReal_re]; linarith only [(abs_lt.mp hlamS_fn_abs).1, ha800]
  -- Now extract nonzero eigenvectors for all 5 eigenvalues `lam*_fn β`
  obtain ⟨wS, hwS0, hwSe⟩ := hex_of_not_nonEig _ ((hexh _ hre_S_fn).mpr (Or.inl rfl))
  obtain ⟨wA, hwA0, hwAe⟩ := hex_of_not_nonEig _ ((hexh _ hre_A).mpr (Or.inr (Or.inl rfl)))
  obtain ⟨w1, hw10, hw1e⟩ := hex_of_not_nonEig _ ((hexh _ hre_1).mpr (Or.inr (Or.inr (Or.inl rfl))))
  obtain ⟨w2, hw20, hw2e⟩ := hex_of_not_nonEig _ ((hexh _ hre_2).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  obtain ⟨wF, hwF0, hwFe⟩ := hex_of_not_nonEig _ ((hexh _ hre_F).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  -- Identify `lamS_loc = lamS_fn β` and `lamA_loc = lamA_fn β`!
  have hlamS_eq_loc : lamS_loc = lamS_fn β := Complex.ofReal_injective <|
    eigenvalue_unique_of_rank_one_riesz (Canon.res_isResolventOn hν1 hν2.le ha)
      (Canon.res_differentiableOn hν1 hν2.le ha) hrS_pos hSpS hrankS
      hwS0 hwSe hdS hφS_loc_ne hφS_loc_eig' hlamS_loc_in
  have hlamA_eq_loc : lamA_loc = lamA_fn β := Complex.ofReal_injective <|
    eigenvalue_unique_of_rank_one_riesz (Canon.res_isResolventOn hν1 hν2.le ha)
      (Canon.res_differentiableOn hν1 hν2.le ha) hrA_pos hSpA hrankA
      hwA0 hwAe (by rwa [dist_zero_right, Complex.norm_real, Real.norm_eq_abs])
      hφA_loc_ne hφA_loc_eig' (by rwa [dist_zero_right, Complex.norm_real, Real.norm_eq_abs])
  have hlamS_le1 : |lamS_fn β| ≤ 1 := by rwa [← hlamS_eq_loc]
  have hlamA_le1 : |lamA_fn β| ≤ 1 := by rwa [← hlamA_eq_loc]
  -- Identify all 5 `Canon.lam*` with `lam*_fn β`!
  have hcan_lamS : Canon.lamS canonK canonK' ν β = lamS_fn β :=
    Canon.lamS_eq hν1 hν2.le hcanProf ⟨wS, hwS0, hwSe⟩ hdS fun w μ hw0 hwe hd =>
      eigenvalue_unique_of_rank_one_riesz (Canon.res_isResolventOn hν1 hν2.le ha)
        (Canon.res_differentiableOn hν1 hν2.le ha) hrS_pos hSpS hrankS
        hwS0 hwSe hdS hw0 hwe hd
  have hcan_lamA : Canon.lamA canonK canonK' ν β = lamA_fn β :=
    Canon.lamA_eq hν1 hν2.le hcanProf ⟨wA, hwA0, hwAe⟩ hdA fun w μ hw0 hwe hn =>
      eigenvalue_unique_of_rank_one_riesz (Canon.res_isResolventOn hν1 hν2.le ha)
        (Canon.res_differentiableOn hν1 hν2.le ha) hrA_pos hSpA hrankA
        hwA0 hwAe (by rwa [dist_zero_right, Complex.norm_real, Real.norm_eq_abs])
        hw0 hwe (by rwa [dist_zero_right])
  have hcan_lam1 : Canon.lam1 canonK canonK' ν β = lam1_fn β :=
    Canon.lam1_eq hν1 hν2.le ⟨w1, hw10, hw1e⟩ hd1 fun w μ hw0 hwe hd =>
      eigenvalue_unique_of_rank_one_riesz (Canon.res_isResolventOn hν1 hν2.le ha)
        (Canon.res_differentiableOn hν1 hν2.le ha) (by positivity) hSp1 hrank1
        hw10 hw1e hd1 hw0 hwe hd
  have hcan_lam2 : Canon.lam2 canonK canonK' ν β = lam2_fn β :=
    Canon.lam2_eq hν1 hν2.le ⟨w2, hw20, hw2e⟩ hd2 fun w μ hw0 hwe hd =>
      eigenvalue_unique_of_rank_one_riesz (Canon.res_isResolventOn hν1 hν2.le ha)
        (Canon.res_differentiableOn hν1 hν2.le ha) (by positivity) hSp2 hrank2
        hw20 hw2e hd2 hw0 hwe hd
  have hcan_lamF : Canon.lamF canonK canonK' ν β = lamF_fn β := by
    refine Canon.lamF_eq hν1 hν2.le ⟨wF, hwF0, hwFe⟩ (by linarith only [hA_pos, hA1, h12, h2F])
      hlamF_ge_2a2 fun w μ hw0 hwe hμ_re hμ_norm => ?_
    have h5 := (hexh μ (by linarith only [hμ_re, ha800])).mp fun hne => hw0 (hne w hwe)
    have h1_lt : |lam1_fn β| < 2 * (mZero canonK canonK' β ν).2.2.2.1 ^ 2 := by
      have hd := hd1
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hd
      have hhi := (abs_lt.mp hd).2
      have hlo := (abs_lt.mp hd).1
      rw [abs_lt]; constructor <;> nlinarith only [hhi, hlo, ha800]
    have h2_lt : |lam2_fn β| < 2 * (mZero canonK canonK' β ν).2.2.2.1 ^ 2 := by
      have hd := hd2
      rw [show 2 * ((mZero canonK canonK' β ν).2.2.2.1 : ℂ) =
          ((2 * (mZero canonK canonK' β ν).2.2.2.1 : ℝ) : ℂ) by push_cast; ring,
        Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hd
      have hhi := (abs_lt.mp hd).2
      have hlo := (abs_lt.mp hd).1
      rw [abs_lt]; constructor <;> nlinarith only [hhi, hlo, ha800]
    change 2 * (mZero canonK canonK' β ν).2.2.2.1 ^ 2 ≤ ‖μ‖ at hμ_norm
    rcases h5 with rfl | rfl | rfl | rfl | rfl
    · rw [Complex.norm_real, Real.norm_eq_abs] at hμ_norm; nlinarith only [hμ_norm, hlamS_le1, ha800]
    · rw [Complex.norm_real, Real.norm_eq_abs] at hμ_norm; nlinarith only [hμ_norm, hlamA_le1, ha800]
    · rw [Complex.norm_real, Real.norm_eq_abs] at hμ_norm; linarith only [hμ_norm, h1_lt]
    · rw [Complex.norm_real, Real.norm_eq_abs] at hμ_norm; linarith only [hμ_norm, h2_lt]
    · rfl
  -- Identify `Canon.phiA = φA_loc`!
  have hcan_phiA : Canon.phiA canonK canonK' ν β hν1 hν2.le ha = φA_loc := by
    refine Canon.phiA_eq hν1 hν2 ha hSpA hrankA (by rw [hcan_lamA]; exact hdA) ?_ hφA_loc_0
    rw [hcan_lamA, ← hlamA_eq_loc]; exact hφA_loc_eig'
  -- Package everything cleanly (matching `hν1, hν2` syntactically before proof-irrelevant cast)
  have hphiA_eig' : Canon.L canonK canonK' ν β hν1 hν2.le ha
      (Canon.phiA canonK canonK' ν β hν1 hν2.le ha) =
      (Canon.lamA canonK canonK' ν β : ℂ) •
        (Canon.phiA canonK canonK' ν β hν1 hν2.le ha : Canon.H2 (Canon.a canonK canonK' ν β)) := by
    rw [hcan_phiA, hcan_lamA, ← hlamA_eq_loc]; exact hφA_loc_eig'
  have hspec : CanonPointSpec ν β ρ_f hν1 hν2 ha := {
    hcanProf := hcanProf
    hP_pos := hP_pos
    hFa_dom := (refColAt_eq_cnFa_of_steady ha hS_st).2
    ha800 := ha800
    hPs0 := by rw [hPs_can]; exact hPs0
    hS_neg := by rw [hcan_lamS]; exact hS_neg
    hA_pos := by rw [hcan_lamA]; exact hA_pos
    hA1 := by rw [hcan_lamA, hcan_lam1]; exact hA1
    h12 := by rw [hcan_lam1, hcan_lam2]; exact h12
    h2F := by rw [hcan_lam2, hcan_lamF]; exact h2F
    hS_le1 := by rw [hcan_lamS]; exact hlamS_le1
    hA_le1 := by rw [hcan_lamA]; exact hlamA_le1
    hexh := by rw [hcan_lamS, hcan_lamA, hcan_lam1, hcan_lam2, hcan_lamF]; exact hexh
    hSpS := hSpS
    hdS := by rw [hcan_lamS]; exact hdS
    hrankS := hrankS
    hSpA := hSpA
    hdA := by rw [hcan_lamA]; exact hdA
    hrankA := hrankA
    hSp1 := hSp1
    hd1 := by rw [hcan_lam1]; exact hd1
    hrank1 := hrank1
    hSp2 := hSp2
    hd2 := by rw [hcan_lam2]; exact hd2
    hrank2 := hrank2
    hSpF := by rw [hPs_can, hΩ_eq]; exact hSpF
    hdF := by rw [hcan_lamF, hPs_can, hΩ_eq]; exact hdF_dist
    hrankF := hrankF
    hphiA_eig := hphiA_eig'
    hphiA_0 := by rw [hcan_phiA]; exact hφA_loc_0
    hphiA_star := by rw [hcan_phiA]; exact hφA_loc_star
  }
  exact ⟨ha, hspec⟩

/-- Canonical fast Riesz circle radius factor `ρ_f(ν) ∈ (0, Ω₁(ν) / 4)`. -/
noncomputable def canonRhoF (ν : ℝ) : ℝ := by
  classical
  exact if h : 1 < ν⁻¹ ∧ ν⁻¹ < 1 + canonEpsStar then
    (canon_pointwise_spec h.1 h.2).choose
  else 0

/-- Canonical threshold `βmin(ν) > 1` above which `canonPF'` is defined. -/
noncomputable def canonBetaMin (ν : ℝ) : ℝ := by
  classical
  exact if h : 1 < ν⁻¹ ∧ ν⁻¹ < 1 + canonEpsStar then
    (canon_pointwise_spec h.1 h.2).choose_spec.choose
  else 2

private lemma canonRhoF_eq {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar) :
    canonRhoF ν = (canon_pointwise_spec hL1 hL2).choose := by
  classical
  unfold canonRhoF
  split_ifs with h
  · rfl
  · exact absurd ⟨hL1, hL2⟩ h

private lemma canonBetaMin_eq {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar) :
    canonBetaMin ν = (canon_pointwise_spec hL1 hL2).choose_spec.choose := by
  classical
  unfold canonBetaMin
  split_ifs with h
  · rfl
  · exact absurd ⟨hL1, hL2⟩ h

lemma canonRhoF_pos {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar) :
    0 < canonRhoF ν := by
  rw [canonRhoF_eq hL1 hL2]
  exact (canon_pointwise_spec hL1 hL2).choose_spec.choose_spec.1

lemma canonRhoF_lt {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar) :
    canonRhoF ν < Canon.innerOmega1 ν / 4 := by
  rw [canonRhoF_eq hL1 hL2]
  exact (canon_pointwise_spec hL1 hL2).choose_spec.choose_spec.2.1

lemma canonBetaMin_gt_one (ν : ℝ) : 1 < canonBetaMin ν := by
  classical
  unfold canonBetaMin
  split_ifs with h
  · exact (canon_pointwise_spec h.1 h.2).choose_spec.choose_spec.2.2.1
  · norm_num

private lemma canon_ha {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    (β : ℝ) (hβ : canonBetaMin ν ≤ β) : 0 < Canon.a canonK canonK' ν β :=
  ((canon_pointwise_spec hL1 hL2).choose_spec.choose_spec.2.2.2 β
    ((canonBetaMin_eq hL1 hL2) ▸ hβ)).choose

private lemma canon_point_spec {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    (β : ℝ) (hβ : canonBetaMin ν ≤ β) :
    CanonPointSpec ν β (canonRhoF ν) (nu_bounds_of_canonEpsStar hL1 hL2).1
      (nu_bounds_of_canonEpsStar hL1 hL2).2.1 (canon_ha hL1 hL2 β hβ) := by
  rw [canonRhoF_eq hL1 hL2]
  exact ((canon_pointwise_spec hL1 hL2).choose_spec.choose_spec.2.2.2 β
    ((canonBetaMin_eq hL1 hL2) ▸ hβ)).choose_spec

private lemma canon_isCanonProf {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    (β : ℝ) (hβ : canonBetaMin ν ≤ β) :
    Canon.IsCanonProf canonK canonK' ν β (Canon.prof canonK canonK' ν β) :=
  (canon_point_spec hL1 hL2 β hβ).hcanProf

/-- Canonical `ProfileBase` at `(ν, β)` built directly from `Canon.prof`. -/
noncomputable def canonBase {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    (β : ℝ) (hβ : canonBetaMin ν ≤ β) : ProfileBase ν β (refA ν β) where
  ha_eq := rfl
  ha := canon_ha hL1 hL2 β hβ
  hν1 := (nu_bounds_of_canonEpsStar hL1 hL2).1
  hν2 := (nu_bounds_of_canonEpsStar hL1 hL2).2.1.le
  prof := Canon.prof canonK canonK' ν β
  hE_eq := (canon_isCanonProf hL1 hL2 β hβ).1
  hF_eq := (canon_isCanonProf hL1 hL2 β hβ).2.2
  hμ_eq := (canon_isCanonProf hL1 hL2 β hβ).2.1

/-- Canonical `ProfileCoupledData` at `(ν, β)` built directly from `Canon.prof` and `Canon.res`. -/
noncomputable def canonCoupled {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    (β : ℝ) (hβ : canonBetaMin ν ≤ β) : ProfileCoupledData ν β (refA ν β) :=
  ⟨canonBase hL1 hL2 β hβ, {
    res := Canon.res canonK canonK' ν β
      (nu_bounds_of_canonEpsStar hL1 hL2).1
      (nu_bounds_of_canonEpsStar hL1 hL2).2.1.le
      (canon_ha hL1 hL2 β hβ)
    hres := Canon.res_isResolventOn
      (nu_bounds_of_canonEpsStar hL1 hL2).1
      (nu_bounds_of_canonEpsStar hL1 hL2).2.1.le
      (canon_ha hL1 hL2 β hβ)
    hres_diff := Canon.res_differentiableOn
      (nu_bounds_of_canonEpsStar hL1 hL2).1
      (nu_bounds_of_canonEpsStar hL1 hL2).2.1.le
      (canon_ha hL1 hL2 β hβ)
    hres_open := Canon.nonEig_L_isOpen
      (nu_bounds_of_canonEpsStar hL1 hL2).1
      (nu_bounds_of_canonEpsStar hL1 hL2).2.1.le
      (canon_ha hL1 hL2 β hβ)
    hres_cpt := Canon.res_isCompact
      (nu_bounds_of_canonEpsStar hL1 hL2).1
      (nu_bounds_of_canonEpsStar hL1 hL2).2.1.le
      (canon_ha hL1 hL2 β hβ)
  }⟩

/-- Canonical mode eigenvalues `(λ_s, λ_amp, λ_1, λ_2, λ_f)` directly from `Canon.lam*`. -/
noncomputable def canonEig (ν β : ℝ) : ModeIdx → ℝ
  | .weak => Canon.lamS canonK canonK' ν β
  | .amp => Canon.lamA canonK canonK' ν β
  | .frame1 => Canon.lam1 canonK canonK' ν β
  | .frame2 => Canon.lam2 canonK canonK' ν β
  | .fast => Canon.lamF canonK canonK' ν β

/-- Explicit isolating circle radii centered at `canonEig ν β i`, chosen strictly inside each
canonical Riesz disc and mutually disjoint. -/
noncomputable def canonRad (ν β : ℝ) : ModeIdx → ℝ
  | .weak =>
    let a := Canon.a canonK canonK' ν β
    let lS := Canon.lamS canonK canonK' ν β
    let lA := Canon.lamA canonK canonK' ν β
    min ((1 / 4 * ‖pocketZ0 a ν‖ - dist (lS : ℂ) (pocketZ0 a ν)) / 2)
      (min ((a / 32 - |lS|) / 2) ((lA - lS) / 3))
  | .amp =>
    let a := Canon.a canonK canonK' ν β
    let lS := Canon.lamS canonK canonK' ν β
    let lA := Canon.lamA canonK canonK' ν β
    let l1 := Canon.lam1 canonK canonK' ν β
    min ((2 * a * pocketN0 / kumG (a / 2) - |lA|) / 2)
      (min ((a / 32 - |lA|) / 2) (min ((lA - lS) / 3) ((l1 - lA) / 3)))
  | .frame1 =>
    let a := Canon.a canonK canonK' ν β
    let lA := Canon.lamA canonK canonK' ν β
    let l1 := Canon.lam1 canonK canonK' ν β
    let l2 := Canon.lam2 canonK canonK' ν β
    min ((a / 8 - dist (l1 : ℂ) (a : ℂ)) / 2) (min ((l1 - lA) / 3) ((l2 - l1) / 3))
  | .frame2 =>
    let a := Canon.a canonK canonK' ν β
    let l1 := Canon.lam1 canonK canonK' ν β
    let l2 := Canon.lam2 canonK canonK' ν β
    let lF := Canon.lamF canonK canonK' ν β
    min ((a / 8 - dist (l2 : ℂ) (2 * (a : ℂ))) / 2) (min ((l2 - l1) / 3) ((lF - l2) / 3))
  | .fast =>
    let Ps := Canon.Ps canonK canonK' ν β
    let l2 := Canon.lam2 canonK canonK' ν β
    let lF := Canon.lamF canonK canonK' ν β
    min ((canonRhoF ν * Ps ^ 2 - dist (lF : ℂ) (((Ps ^ 2 * Canon.innerOmega1 ν : ℝ) : ℂ))) / 2)
      ((lF - l2) / 3)

/-- Canonical mode eigenvectors `(φ_s, φ_amp, φ_1, φ_2, φ_f)` directly from `Canon.phi*`. -/
noncomputable def canonPhi {ν β : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a canonK canonK' ν β) : ModeIdx → (ouDomain ha).prod (ouDomain ha)
  | .weak => Canon.phiS canonK canonK' ν β hν1 hν2 ha
  | .amp => Canon.phiA canonK canonK' ν β hν1 hν2 ha
  | .frame1 => Canon.phi1 canonK canonK' ν β hν1 hν2 ha
  | .frame2 => Canon.phi2 canonK canonK' ν β hν1 hν2 ha
  | .fast => Canon.phiF canonK canonK' ν β hν1 hν2 ha

/-- Canonical biorthogonal dual rows `(ψ_s, ψ_amp, ψ_1, ψ_2, ψ_f)` directly from `Canon.psi*`. -/
noncomputable def canonPsi {ν β : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a canonK canonK' ν β) : ModeIdx → (Canon.H2 (Canon.a canonK canonK' ν β) →L[ℂ] ℂ)
  | .weak => Canon.psiS canonK canonK' ν β hν1 hν2 ha
  | .amp => Canon.psiA canonK canonK' ν β hν1 hν2 ha
  | .frame1 => Canon.psi1 canonK canonK' ν β hν1 hν2 ha
  | .frame2 => Canon.psi2 canonK canonK' ν β hν1 hν2 ha
  | .fast => Canon.psiF canonK canonK' ν β hν1 hν2 ha (canonRhoF ν)

/-- Canonical Riesz projections `(Π_s, Π_amp, Π_1, Π_2, Π_f)` directly from `Canon.riesz*`. -/
noncomputable def canonRiesz {ν β : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a canonK canonK' ν β) :
    ModeIdx → (Canon.H2 (Canon.a canonK canonK' ν β) →L[ℂ] Canon.H2 (Canon.a canonK canonK' ν β))
  | .weak => Canon.rieszS canonK canonK' ν β hν1 hν2 ha
  | .amp => Canon.rieszA canonK canonK' ν β hν1 hν2 ha
  | .frame1 => Canon.riesz1 canonK canonK' ν β hν1 hν2 ha
  | .frame2 => Canon.riesz2 canonK canonK' ν β hν1 hν2 ha
  | .fast => Canon.rieszF canonK canonK' ν β hν1 hν2 ha (canonRhoF ν)

/-- Abstract pairwise disjointness of five discs around five strictly ordered real eigenvalues
whose radii are at most one-third of each adjacent spectral gap. -/
private lemma five_mode_disj {e r : ModeIdx → ℝ}
    (h01 : e .weak < e .amp) (h12 : e .amp < e .frame1)
    (h23 : e .frame1 < e .frame2) (h34 : e .frame2 < e .fast)
    (hr0 : r .weak ≤ (e .amp - e .weak) / 3)
    (hr1l : r .amp ≤ (e .amp - e .weak) / 3) (hr1r : r .amp ≤ (e .frame1 - e .amp) / 3)
    (hr2l : r .frame1 ≤ (e .frame1 - e .amp) / 3) (hr2r : r .frame1 ≤ (e .frame2 - e .frame1) / 3)
    (hr3l : r .frame2 ≤ (e .frame2 - e .frame1) / 3) (hr3r : r .frame2 ≤ (e .fast - e .frame2) / 3)
    (hr4 : r .fast ≤ (e .fast - e .frame2) / 3) :
    ∀ i j, i ≠ j → r i + r j < |e i - e j| := by
  intro i j hij
  cases i <;> cases j <;> try exact absurd rfl hij
  all_goals
    first
    | (rw [abs_of_neg (by linarith only [h01, h12, h23, h34])];
       linarith only [h01, h12, h23, h34, hr0, hr1l, hr1r, hr2l, hr2r, hr3l, hr3r, hr4])
    | (rw [abs_of_pos (by linarith only [h01, h12, h23, h34])];
       linarith only [h01, h12, h23, h34, hr0, hr1l, hr1r, hr2l, hr2r, hr3l, hr3r, hr4])

/-- Bundled isolating-circle, central-splitting, and Riesz-identification properties at `(ν, β)`. -/
private structure CanonCircleProps (ν β : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a canonK canonK' ν β) : Prop where
  hP_pos : 0 < refP ν β
  hFa_dom : refColAt ν β (Canon.a canonK canonK' ν β) ∈ (ouDomain ha).prod (ouDomain ha)
  hrad_pos : ∀ i, 0 < canonRad ν β i
  hcirc : ∀ i, Metric.sphere (canonEig ν β i : ℂ) (canonRad ν β i) ⊆
      nonEig (Canon.L canonK canonK' ν β hν1 hν2 ha)
  hdisj : ∀ i j, i ≠ j → canonRad ν β i + canonRad ν β j < |canonEig ν β i - canonEig ν β j|
  hcen_pos : 0 < (1 / 32 : ℝ) * Canon.a canonK canonK' ν β
  hcen_circ : Metric.sphere (0 : ℂ) ((1 / 32 : ℝ) * Canon.a canonK canonK' ν β) ⊆
      nonEig (Canon.L canonK canonK' ν β hν1 hν2 ha)
  hcen_in : ∀ i ∈ centralModes, |canonEig ν β i| < (1 / 32 : ℝ) * Canon.a canonK canonK' ν β
  hcen_out : ∀ i ∈ unstableModes, (1 / 32 : ℝ) * Canon.a canonK canonK' ν β < |canonEig ν β i|
  hcen_split : rieszP (Canon.res canonK canonK' ν β hν1 hν2 ha) 0
      ((1 / 32 : ℝ) * Canon.a canonK canonK' ν β) =
    rieszP (Canon.res canonK canonK' ν β hν1 hν2 ha) (canonEig ν β .weak : ℂ) (canonRad ν β .weak) +
    rieszP (Canon.res canonK canonK' ν β hν1 hν2 ha) (canonEig ν β .amp : ℂ) (canonRad ν β .amp)
  hspec_only : ∀ (u : (ouDomain ha).prod (ouDomain ha)) (z : ℂ),
    (u : Canon.H2 (Canon.a canonK canonK' ν β)) ≠ 0 →
    Canon.L canonK canonK' ν β hν1 hν2 ha u = z • (u : Canon.H2 (Canon.a canonK canonK' ν β)) →
    -(Canon.a canonK canonK' ν β / 32) ≤ z.re → ∃ i : ModeIdx, z = (canonEig ν β i : ℂ)
  hriesz_eq : ∀ i, rieszP (Canon.res canonK canonK' ν β hν1 hν2 ha)
      (canonEig ν β i : ℂ) (canonRad ν β i) = canonRiesz hν1 hν2 ha i
  heig_strict : canonEig ν β .weak < 0 ∧ 0 < canonEig ν β .amp ∧
    canonEig ν β .amp < canonEig ν β .frame1 ∧
    canonEig ν β .frame1 < canonEig ν β .frame2 ∧
    canonEig ν β .frame2 < canonEig ν β .fast

set_option maxHeartbeats 800000 in
/-- Part 1 of canonical five-mode spectral verification: isolating circles, central splitting,
half-plane exhaustion, and ball-containment identification `rieszP = canonRiesz`. -/
private lemma canon_circle_props {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    (β : ℝ) (hβ : canonBetaMin ν ≤ β) :
    CanonCircleProps ν β (nu_bounds_of_canonEpsStar hL1 hL2).1
      (nu_bounds_of_canonEpsStar hL1 hL2).2.1.le (canon_ha hL1 hL2 β hβ) := by
  have hν1 := (nu_bounds_of_canonEpsStar hL1 hL2).1
  have hν2 := (nu_bounds_of_canonEpsStar hL1 hL2).2.1.le
  have ha : 0 < Canon.a canonK canonK' ν β := canon_ha hL1 hL2 β hβ
  have S := canon_point_spec hL1 hL2 β hβ
  have hρ_pos : 0 < canonRhoF ν := canonRhoF_pos hL1 hL2
  have hρ_lt : canonRhoF ν < Canon.innerOmega1 ν / 4 := canonRhoF_lt hL1 hL2
  have HR := Canon.res_isResolventOn (K := canonK) (K' := canonK') (ν := ν) (β := β) hν1 hν2 ha
  have HRd := Canon.res_differentiableOn (K := canonK) (K' := canonK') (ν := ν) (β := β) hν1 hν2 ha
  have HRo := Canon.nonEig_L_isOpen (K := canonK) (K' := canonK') (ν := ν) (β := β) hν1 hν2 ha
  have HRc := Canon.res_isCompact (K := canonK) (K' := canonK') (ν := ν) (β := β) hν1 hν2 ha
  have hΩ_pos : 0 < Canon.innerOmega1 ν := by linarith only [hρ_pos, hρ_lt]
  have hrad_pos : ∀ i, 0 < canonRad ν β i := by
    intro i; cases i with
    | weak =>
      simp only [canonRad]
      refine lt_min (by linarith only [S.hdS])
        (lt_min (by linarith only [S.hS_le1, S.ha800]) (by linarith only [S.hS_neg, S.hA_pos]))
    | amp =>
      simp only [canonRad]
      refine lt_min (by linarith only [S.hdA])
        (lt_min (by linarith only [S.hA_le1, S.ha800])
          (lt_min (by linarith only [S.hS_neg, S.hA_pos]) (by linarith only [S.hA1])))
    | frame1 =>
      simp only [canonRad]
      refine lt_min (by linarith only [S.hd1])
        (lt_min (by linarith only [S.hA1]) (by linarith only [S.h12]))
    | frame2 =>
      simp only [canonRad]
      refine lt_min (by linarith only [S.hd2])
        (lt_min (by linarith only [S.h12]) (by linarith only [S.h2F]))
    | fast =>
      simp only [canonRad]
      refine lt_min (by linarith only [S.hdF]) (by linarith only [S.h2F])
  have hdisj : ∀ i j, i ≠ j → canonRad ν β i + canonRad ν β j < |canonEig ν β i - canonEig ν β j| :=
    five_mode_disj (by change Canon.lamS canonK canonK' ν β < Canon.lamA canonK canonK' ν β; linarith only [S.hS_neg, S.hA_pos])
      S.hA1 S.h12 S.h2F
      (le_trans (min_le_right _ _) (min_le_right _ _))
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
      (le_trans (min_le_right _ _) (min_le_left _ _))
      (le_trans (min_le_right _ _) (min_le_right _ _))
      (le_trans (min_le_right _ _) (min_le_left _ _))
      (le_trans (min_le_right _ _) (min_le_right _ _))
      (min_le_right _ _)
  have hcbS : closedBall (Canon.lamS canonK canonK' ν β : ℂ) (canonRad ν β .weak) ⊆
      ball (pocketZ0 (Canon.a canonK canonK' ν β) ν)
        (1 / 4 * ‖pocketZ0 (Canon.a canonK canonK' ν β) ν‖) := fun z hz => by
    rw [mem_closedBall] at hz; rw [mem_ball]
    have hr : canonRad ν β .weak ≤
        (1 / 4 * ‖pocketZ0 (Canon.a canonK canonK' ν β) ν‖ -
          dist (Canon.lamS canonK canonK' ν β : ℂ) (pocketZ0 (Canon.a canonK canonK' ν β) ν)) / 2 :=
      min_le_left _ _
    linarith only [hz, hr, S.hdS,
      dist_triangle z (Canon.lamS canonK canonK' ν β : ℂ) (pocketZ0 (Canon.a canonK canonK' ν β) ν)]
  have hcbA : closedBall (Canon.lamA canonK canonK' ν β : ℂ) (canonRad ν β .amp) ⊆
      ball (0 : ℂ) (2 * Canon.a canonK canonK' ν β * pocketN0 /
        kumG (Canon.a canonK canonK' ν β / 2)) := fun z hz => by
    rw [mem_closedBall] at hz; rw [mem_ball]
    have hr : canonRad ν β .amp ≤
        (2 * Canon.a canonK canonK' ν β * pocketN0 / kumG (Canon.a canonK canonK' ν β / 2) -
          |Canon.lamA canonK canonK' ν β|) / 2 := min_le_left _ _
    have hdl : dist (Canon.lamA canonK canonK' ν β : ℂ) 0 = |Canon.lamA canonK canonK' ν β| := by
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    linarith only [hz, hr, S.hdA, hdl, dist_triangle z (Canon.lamA canonK canonK' ν β : ℂ) 0]
  have hcb1 : closedBall (Canon.lam1 canonK canonK' ν β : ℂ) (canonRad ν β .frame1) ⊆
      ball (Canon.a canonK canonK' ν β : ℂ) (Canon.a canonK canonK' ν β / 8) := fun z hz => by
    rw [mem_closedBall] at hz; rw [mem_ball]
    have hr : canonRad ν β .frame1 ≤
        (Canon.a canonK canonK' ν β / 8 -
          dist (Canon.lam1 canonK canonK' ν β : ℂ) (Canon.a canonK canonK' ν β : ℂ)) / 2 :=
      min_le_left _ _
    linarith only [hz, hr, S.hd1,
      dist_triangle z (Canon.lam1 canonK canonK' ν β : ℂ) (Canon.a canonK canonK' ν β : ℂ)]
  have hcb2 : closedBall (Canon.lam2 canonK canonK' ν β : ℂ) (canonRad ν β .frame2) ⊆
      ball (2 * (Canon.a canonK canonK' ν β : ℂ)) (Canon.a canonK canonK' ν β / 8) := fun z hz => by
    rw [mem_closedBall] at hz; rw [mem_ball]
    have hr : canonRad ν β .frame2 ≤
        (Canon.a canonK canonK' ν β / 8 -
          dist (Canon.lam2 canonK canonK' ν β : ℂ) (2 * (Canon.a canonK canonK' ν β : ℂ))) / 2 :=
      min_le_left _ _
    linarith only [hz, hr, S.hd2,
      dist_triangle z (Canon.lam2 canonK canonK' ν β : ℂ) (2 * (Canon.a canonK canonK' ν β : ℂ))]
  have hcbF : closedBall (Canon.lamF canonK canonK' ν β : ℂ) (canonRad ν β .fast) ⊆
      ball (((Canon.Ps canonK canonK' ν β ^ 2 * Canon.innerOmega1 ν : ℝ) : ℂ))
        (canonRhoF ν * Canon.Ps canonK canonK' ν β ^ 2) := fun z hz => by
    rw [mem_closedBall] at hz; rw [mem_ball]
    have hr : canonRad ν β .fast ≤
        (canonRhoF ν * Canon.Ps canonK canonK' ν β ^ 2 -
          dist (Canon.lamF canonK canonK' ν β : ℂ)
            (((Canon.Ps canonK canonK' ν β ^ 2 * Canon.innerOmega1 ν : ℝ) : ℂ))) / 2 :=
      min_le_left _ _
    linarith only [hz, hr, S.hdF, dist_triangle z (Canon.lamF canonK canonK' ν β : ℂ)
      (((Canon.Ps canonK canonK' ν β ^ 2 * Canon.innerOmega1 ν : ℝ) : ℂ))]
  have hcbS_cen : closedBall (Canon.lamS canonK canonK' ν β : ℂ) (canonRad ν β .weak) ⊆
      ball (0 : ℂ) ((1 / 32 : ℝ) * Canon.a canonK canonK' ν β) := fun z hz => by
    rw [mem_closedBall] at hz; rw [mem_ball]
    have hr : canonRad ν β .weak ≤
        (Canon.a canonK canonK' ν β / 32 - |Canon.lamS canonK canonK' ν β|) / 2 :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    have hdl : dist (Canon.lamS canonK canonK' ν β : ℂ) 0 = |Canon.lamS canonK canonK' ν β| := by
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    linarith only [hz, hr, S.hS_le1, S.ha800, hdl,
      dist_triangle z (Canon.lamS canonK canonK' ν β : ℂ) 0]
  have hcbA_cen : closedBall (Canon.lamA canonK canonK' ν β : ℂ) (canonRad ν β .amp) ⊆
      ball (0 : ℂ) ((1 / 32 : ℝ) * Canon.a canonK canonK' ν β) := fun z hz => by
    rw [mem_closedBall] at hz; rw [mem_ball]
    have hr : canonRad ν β .amp ≤
        (Canon.a canonK canonK' ν β / 32 - |Canon.lamA canonK canonK' ν β|) / 2 :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    have hdl : dist (Canon.lamA canonK canonK' ν β : ℂ) 0 = |Canon.lamA canonK canonK' ν β| := by
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    linarith only [hz, hr, S.hA_le1, S.ha800, hdl,
      dist_triangle z (Canon.lamA canonK canonK' ν β : ℂ) 0]
  have hcirc : ∀ i, Metric.sphere (canonEig ν β i : ℂ) (canonRad ν β i) ⊆
      nonEig (Canon.L canonK canonK' ν β hν1 hν2 ha) := by
    intro i z hz
    have hzd : dist z (canonEig ν β i : ℂ) = canonRad ν β i := mem_sphere.mp hz
    have hre : -(Canon.a canonK canonK' ν β / 32) ≤ z.re := by
      cases i with
      | weak =>
        have hm := hcbS_cen (sphere_subset_closedBall hz)
        rw [mem_ball, dist_zero_right] at hm
        have h1 : -‖z‖ ≤ z.re := neg_le_of_neg_le ((neg_re z) ▸ (Complex.re_le_norm (-z)).trans (by rw [norm_neg]))
        linarith only [hm, h1]
      | amp =>
        have hm := hcbA_cen (sphere_subset_closedBall hz)
        rw [mem_ball, dist_zero_right] at hm
        have h1 : -‖z‖ ≤ z.re := neg_le_of_neg_le ((neg_re z) ▸ (Complex.re_le_norm (-z)).trans (by rw [norm_neg]))
        linarith only [hm, h1]
      | frame1 =>
        have hm := hcb1 (sphere_subset_closedBall hz)
        rw [mem_ball, Complex.dist_eq] at hm
        have h1 : ((Canon.a canonK canonK' ν β : ℂ) - z).re ≤ ‖(Canon.a canonK canonK' ν β : ℂ) - z‖ :=
          Complex.re_le_norm _
        rw [norm_sub_rev] at h1
        simp only [Complex.sub_re, Complex.ofReal_re] at h1
        linarith only [hm, h1, S.ha800]
      | frame2 =>
        have hm := hcb2 (sphere_subset_closedBall hz)
        rw [mem_ball, Complex.dist_eq] at hm
        have h1 : (2 * (Canon.a canonK canonK' ν β : ℂ) - z).re ≤
            ‖2 * (Canon.a canonK canonK' ν β : ℂ) - z‖ := Complex.re_le_norm _
        rw [norm_sub_rev] at h1
        simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h1
        linarith only [hm, h1, S.ha800]
      | fast =>
        have hm := hcbF (sphere_subset_closedBall hz)
        rw [mem_ball, Complex.dist_eq] at hm
        have h1 : (((Canon.Ps canonK canonK' ν β ^ 2 * Canon.innerOmega1 ν : ℝ) : ℂ) - z).re ≤
            ‖((Canon.Ps canonK canonK' ν β ^ 2 * Canon.innerOmega1 ν : ℝ) : ℂ) - z‖ :=
          Complex.re_le_norm _
        rw [norm_sub_rev] at h1
        simp only [Complex.sub_re, Complex.ofReal_re] at h1
        have hPs2 : 0 < Canon.Ps canonK canonK' ν β ^ 2 := sq_pos_of_pos S.hPs0
        have hmul : canonRhoF ν * Canon.Ps canonK canonK' ν β ^ 2 <
            (Canon.innerOmega1 ν / 4) * Canon.Ps canonK canonK' ν β ^ 2 :=
          mul_lt_mul_of_pos_right hρ_lt hPs2
        have hpos := mul_pos hPs2 hΩ_pos
        linarith only [hm, h1, hmul, hpos, S.ha800]
    by_contra hnot
    have h5 := (S.hexh z hre).mp hnot
    have hne_all : ∀ j : ModeIdx, z ≠ (canonEig ν β j : ℂ) := fun j hzj => by
      subst hzj
      by_cases hij : i = j
      · subst hij; rw [dist_self] at hzd; linarith only [hzd, hrad_pos i]
      · have hd := hdisj i j hij
        rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_sub_comm] at hzd
        linarith only [hd, hzd, hrad_pos j]
    rcases h5 with h | h | h | h | h
    · exact hne_all .weak h
    · exact hne_all .amp h
    · exact hne_all .frame1 h
    · exact hne_all .frame2 h
    · exact hne_all .fast h
  have h1_gt : (1 / 32 : ℝ) * Canon.a canonK canonK' ν β < |Canon.lam1 canonK canonK' ν β| := by
    have hd := S.hd1
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hd
    have hlo := (abs_lt.mp hd).1
    rw [abs_of_pos (by linarith only [hlo, S.ha800])]; linarith only [hlo, S.ha800]
  have h2_gt : (1 / 32 : ℝ) * Canon.a canonK canonK' ν β < |Canon.lam2 canonK canonK' ν β| := by
    have hd := S.hd2
    rw [show 2 * (Canon.a canonK canonK' ν β : ℂ) = ((2 * Canon.a canonK canonK' ν β : ℝ) : ℂ) by
        push_cast; ring,
      Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hd
    have hlo := (abs_lt.mp hd).1
    rw [abs_of_pos (by linarith only [hlo, S.ha800])]; linarith only [hlo, S.ha800]
  have hF_gt : (1 / 32 : ℝ) * Canon.a canonK canonK' ν β < |Canon.lamF canonK canonK' ν β| := by
    have h2p : 0 < Canon.lam2 canonK canonK' ν β := by linarith only [S.hA_pos, S.hA1, S.h12]
    have hFp : 0 < Canon.lamF canonK canonK' ν β := by linarith only [h2p, S.h2F]
    rw [abs_of_pos hFp]
    rw [abs_of_pos h2p] at h2_gt
    linarith only [h2_gt, S.h2F]
  have hcen_in : ∀ i ∈ centralModes, |canonEig ν β i| < (1 / 32 : ℝ) * Canon.a canonK canonK' ν β := by
    intro i hi
    simp only [centralModes, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp only [canonEig]
    · linarith only [S.hS_le1, S.ha800]
    · linarith only [S.hA_le1, S.ha800]
  have hcen_out : ∀ i ∈ unstableModes, (1 / 32 : ℝ) * Canon.a canonK canonK' ν β < |canonEig ν β i| := by
    intro i hi
    simp only [unstableModes, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> simp only [canonEig]
    · exact h1_gt
    · exact h2_gt
    · exact hF_gt
  have hcen_circ : Metric.sphere (0 : ℂ) ((1 / 32 : ℝ) * Canon.a canonK canonK' ν β) ⊆
      nonEig (Canon.L canonK canonK' ν β hν1 hν2 ha) := by
    intro z hz
    have hzn : ‖z‖ = (1 / 32 : ℝ) * Canon.a canonK canonK' ν β := by
      simpa [mem_sphere, dist_zero_right] using hz
    have hre : -(Canon.a canonK canonK' ν β / 32) ≤ z.re := by
      have h1 : -‖z‖ ≤ z.re := neg_le_of_neg_le ((neg_re z) ▸ (Complex.re_le_norm (-z)).trans (by rw [norm_neg]))
      linarith only [hzn, h1]
    by_contra hnot
    rcases (S.hexh z hre).mp hnot with rfl | rfl | rfl | rfl | rfl
    all_goals rw [Complex.norm_real, Real.norm_eq_abs] at hzn
    · linarith only [hzn, S.hS_le1, S.ha800]
    · linarith only [hzn, S.hA_le1, S.ha800]
    · linarith only [hzn, h1_gt]
    · linarith only [hzn, h2_gt]
    · linarith only [hzn, hF_gt]
  have hcen_split : rieszP (Canon.res canonK canonK' ν β hν1 hν2 ha) 0
        ((1 / 32 : ℝ) * Canon.a canonK canonK' ν β) =
      rieszP (Canon.res canonK canonK' ν β hν1 hν2 ha)
        (canonEig ν β .weak : ℂ) (canonRad ν β .weak) +
      rieszP (Canon.res canonK canonK' ν β hν1 hν2 ha)
        (canonEig ν β .amp : ℂ) (canonRad ν β .amp) := by
    refine rieszP_split HR HRo HRd HRc
      (by linarith only [S.ha800] : 0 < (1 / 32 : ℝ) * Canon.a canonK canonK' ν β)
      (hrad_pos .weak) (hrad_pos .amp) hcen_circ (hcirc .weak) (hcirc .amp) hcbS_cen hcbA_cen ?_ ?_
    · have h := hdisj .weak .amp (by decide)
      simp only [canonEig] at h
      rwa [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    · intro u μ hu0 hTu hdist
      rw [dist_zero_right] at hdist
      have hre : -(Canon.a canonK canonK' ν β / 32) ≤ μ.re := by
        have h1 : -‖μ‖ ≤ μ.re := neg_le_of_neg_le ((neg_re μ) ▸ (Complex.re_le_norm (-μ)).trans (by rw [norm_neg]))
        linarith only [hdist, h1]
      rcases (S.hexh μ hre).mp (fun hne => hu0 (hne u hTu)) with rfl | rfl | rfl | rfl | rfl
      · left; simp only [canonEig, dist_self]; exact hrad_pos .weak
      · right; simp only [canonEig, dist_self]; exact hrad_pos .amp
      · rw [Complex.norm_real, Real.norm_eq_abs] at hdist; linarith only [hdist, h1_gt]
      · rw [Complex.norm_real, Real.norm_eq_abs] at hdist; linarith only [hdist, h2_gt]
      · rw [Complex.norm_real, Real.norm_eq_abs] at hdist; linarith only [hdist, hF_gt]
  have hspec_only : ∀ (u : (ouDomain ha).prod (ouDomain ha)) (z : ℂ),
      (u : Canon.H2 (Canon.a canonK canonK' ν β)) ≠ 0 →
      Canon.L canonK canonK' ν β hν1 hν2 ha u = z • (u : Canon.H2 (Canon.a canonK canonK' ν β)) →
      -(Canon.a canonK canonK' ν β / 32) ≤ z.re → ∃ i : ModeIdx, z = (canonEig ν β i : ℂ) := by
    intro u z hu0 hTu hre
    rcases (S.hexh z hre).mp (fun hne => hu0 (hne u hTu)) with rfl | rfl | rfl | rfl | rfl
    · exact ⟨.weak, rfl⟩
    · exact ⟨.amp, rfl⟩
    · exact ⟨.frame1, rfl⟩
    · exact ⟨.frame2, rfl⟩
    · exact ⟨.fast, rfl⟩
  have hex_cplx : ∀ i : ModeIdx, ∃ w : (ouDomain ha).prod (ouDomain ha),
      (w : Canon.H2 (Canon.a canonK canonK' ν β)) ≠ 0 ∧
      Canon.L canonK canonK' ν β hν1 hν2 ha w =
        (canonEig ν β i : ℂ) • (w : Canon.H2 (Canon.a canonK canonK' ν β)) := by
    intro i
    have hre : -(Canon.a canonK canonK' ν β / 32) ≤ (canonEig ν β i : ℂ).re := by
      cases i <;> simp only [canonEig, Complex.ofReal_re]
      · linarith only [(abs_le.mp S.hS_le1).1, S.ha800]
      · linarith only [S.hA_pos, S.ha800]
      · linarith only [S.hA_pos, S.hA1, S.ha800]
      · linarith only [S.hA_pos, S.hA1, S.h12, S.ha800]
      · linarith only [S.hA_pos, S.hA1, S.h12, S.h2F, S.ha800]
    have hnot : (canonEig ν β i : ℂ) ∉ nonEig (Canon.L canonK canonK' ν β hν1 hν2 ha) := by
      rw [S.hexh _ hre]
      cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    by_contra hno; push Not at hno
    exact hnot fun w hw => by by_contra hw0; exact hno w hw0 hw
  have hriesz_eq : ∀ i, rieszP (Canon.res canonK canonK' ν β hν1 hν2 ha)
        (canonEig ν β i : ℂ) (canonRad ν β i) = canonRiesz hν1 hν2 ha i := by
    intro i
    obtain ⟨wi, hwi0, hwie⟩ := hex_cplx i
    cases i with
    | weak =>
      have hrS : 0 < 1 / 4 * ‖pocketZ0 (Canon.a canonK canonK' ν β) ν‖ := by
        have h0 : 0 ≤ dist (Canon.lamS canonK canonK' ν β : ℂ)
            (pocketZ0 (Canon.a canonK canonK' ν β) ν) := dist_nonneg
        linarith only [h0, S.hdS]
      exact (rieszP_eq_of_ball_subset_no_eig HR HRo HRd HRc
        (hrad_pos .weak) hrS (hcirc .weak) S.hSpS hcbS fun u μ hu0 hTu hd => by
          have hμ : μ = (Canon.lamS canonK canonK' ν β : ℂ) :=
            eigenvalue_unique_of_rank_one_riesz HR HRd hrS S.hSpS S.hrankS hwi0 hwie S.hdS hu0 hTu hd
          simp only [canonEig, hμ, dist_self]; exact hrad_pos .weak).symm
    | amp =>
      have hrA : 0 < 2 * Canon.a canonK canonK' ν β * pocketN0 /
          kumG (Canon.a canonK canonK' ν β / 2) := by
        have h0 : 0 ≤ |Canon.lamA canonK canonK' ν β| := abs_nonneg _
        linarith only [h0, S.hdA]
      have hdA' : dist (Canon.lamA canonK canonK' ν β : ℂ) 0 <
          2 * Canon.a canonK canonK' ν β * pocketN0 / kumG (Canon.a canonK canonK' ν β / 2) := by
        rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact S.hdA
      exact (rieszP_eq_of_ball_subset_no_eig HR HRo HRd HRc
        (hrad_pos .amp) hrA (hcirc .amp) S.hSpA hcbA fun u μ hu0 hTu hd => by
          have hμ : μ = (Canon.lamA canonK canonK' ν β : ℂ) :=
            eigenvalue_unique_of_rank_one_riesz HR HRd hrA S.hSpA S.hrankA hwi0 hwie hdA' hu0 hTu hd
          simp only [canonEig, hμ, dist_self]; exact hrad_pos .amp).symm
    | frame1 =>
      exact (rieszP_eq_of_ball_subset_no_eig HR HRo HRd HRc
        (hrad_pos .frame1) (by linarith only [S.ha800] : 0 < Canon.a canonK canonK' ν β / 8)
        (hcirc .frame1) S.hSp1 hcb1 fun u μ hu0 hTu hd => by
          have hμ : μ = (Canon.lam1 canonK canonK' ν β : ℂ) :=
            eigenvalue_unique_of_rank_one_riesz HR HRd (by linarith only [S.ha800])
              S.hSp1 S.hrank1 hwi0 hwie S.hd1 hu0 hTu hd
          simp only [canonEig, hμ, dist_self]; exact hrad_pos .frame1).symm
    | frame2 =>
      exact (rieszP_eq_of_ball_subset_no_eig HR HRo HRd HRc
        (hrad_pos .frame2) (by linarith only [S.ha800] : 0 < Canon.a canonK canonK' ν β / 8)
        (hcirc .frame2) S.hSp2 hcb2 fun u μ hu0 hTu hd => by
          have hμ : μ = (Canon.lam2 canonK canonK' ν β : ℂ) :=
            eigenvalue_unique_of_rank_one_riesz HR HRd (by linarith only [S.ha800])
              S.hSp2 S.hrank2 hwi0 hwie S.hd2 hu0 hTu hd
          simp only [canonEig, hμ, dist_self]; exact hrad_pos .frame2).symm
    | fast =>
      exact (rieszP_eq_of_ball_subset_no_eig HR HRo HRd HRc
        (hrad_pos .fast) (mul_pos hρ_pos (sq_pos_of_pos S.hPs0)) (hcirc .fast) S.hSpF hcbF
        fun u μ hu0 hTu hd => by
          have hμ : μ = (Canon.lamF canonK canonK' ν β : ℂ) :=
            eigenvalue_unique_of_rank_one_riesz HR HRd
              (mul_pos hρ_pos (sq_pos_of_pos S.hPs0)) S.hSpF S.hrankF hwi0 hwie S.hdF hu0 hTu hd
          simp only [canonEig, hμ, dist_self]; exact hrad_pos .fast).symm
  exact {
    hP_pos := S.hP_pos
    hFa_dom := S.hFa_dom
    hrad_pos := hrad_pos
    hcirc := hcirc
    hdisj := hdisj
    hcen_pos := by linarith only [S.ha800]
    hcen_circ := hcen_circ
    hcen_in := hcen_in
    hcen_out := hcen_out
    hcen_split := hcen_split
    hspec_only := hspec_only
    hriesz_eq := hriesz_eq
    heig_strict := ⟨S.hS_neg, S.hA_pos, S.hA1, S.h12, S.h2F⟩
  }

/-- Bundled eigenvector, dual-row, biorthogonality, and normalization properties at `(ν, β)`. -/
private structure CanonModeProps (ν β : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 0 < Canon.a canonK canonK' ν β) : Prop where
  hphi_eig : ∀ i, Canon.L canonK canonK' ν β hν1 hν2 ha (canonPhi hν1 hν2 ha i) =
    (canonEig ν β i : ℂ) • (canonPhi hν1 hν2 ha i : Canon.H2 (Canon.a canonK canonK' ν β))
  hpsi_riesz : ∀ i U, rieszP (Canon.res canonK canonK' ν β hν1 hν2 ha)
      (canonEig ν β i : ℂ) (canonRad ν β i) U =
    canonPsi hν1 hν2 ha i U • (canonPhi hν1 hν2 ha i : Canon.H2 (Canon.a canonK canonK' ν β))
  hbiorth : ∀ i j, canonPsi hν1 hν2 ha i
      (canonPhi hν1 hν2 ha j : Canon.H2 (Canon.a canonK canonK' ν β)) = if i = j then 1 else 0
  hnorm_unit : ∀ i, i ≠ .amp →
    Canon.hilbNormSq (canonPhi hν1 hν2 ha i : Canon.H2 (Canon.a canonK canonK' ν β)) = 1
  hsign_canon : ∀ i, i ≠ .amp →
    Canon.HasCanonSign ha (canonPhi hν1 hν2 ha i : Canon.H2 (Canon.a canonK canonK' ν β))
  hnorm_amp : (ouRep ha (canonPhi hν1 hν2 ha .amp :
    Canon.H2 (Canon.a canonK canonK' ν β)).1 0).re = 1
  hphi_star : ∀ i, star (canonPhi hν1 hν2 ha i : Canon.H2 (Canon.a canonK canonK' ν β)) =
    (canonPhi hν1 hν2 ha i : Canon.H2 (Canon.a canonK canonK' ν β))

set_option maxHeartbeats 800000 in
/-- Part 2 of canonical five-mode spectral verification: eigenvectors `canonPhi`, dual rows
`canonPsi`, biorthogonality, Hilbert-unit + `HasCanonSign` + `star` normalizations. -/
private lemma canon_mode_props {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    (β : ℝ) (hβ : canonBetaMin ν ≤ β) :
    CanonModeProps ν β (nu_bounds_of_canonEpsStar hL1 hL2).1
      (nu_bounds_of_canonEpsStar hL1 hL2).2.1.le (canon_ha hL1 hL2 β hβ) := by
  have hν1 := (nu_bounds_of_canonEpsStar hL1 hL2).1
  have hν2 := (nu_bounds_of_canonEpsStar hL1 hL2).2.1.le
  have ha : 0 < Canon.a canonK canonK' ν β := canon_ha hL1 hL2 β hβ
  have S := canon_point_spec hL1 hL2 β hβ
  have C := canon_circle_props hL1 hL2 β hβ
  have HR := Canon.res_isResolventOn (K := canonK) (K' := canonK') (ν := ν) (β := β) hν1 hν2 ha
  have HRd := Canon.res_differentiableOn (K := canonK) (K' := canonK') (ν := ν) (β := β) hν1 hν2 ha
  have HRo := Canon.nonEig_L_isOpen (K := canonK) (K' := canonK') (ν := ν) (β := β) hν1 hν2 ha
  have HRc := Canon.res_isCompact (K := canonK) (K' := canonK') (ν := ν) (β := β) hν1 hν2 ha
  have hex_cplx : ∀ i : ModeIdx, ∃ w : (ouDomain ha).prod (ouDomain ha),
      (w : Canon.H2 (Canon.a canonK canonK' ν β)) ≠ 0 ∧
      Canon.L canonK canonK' ν β hν1 hν2 ha w =
        (canonEig ν β i : ℂ) • (w : Canon.H2 (Canon.a canonK canonK' ν β)) := by
    intro i
    have hre : -(Canon.a canonK canonK' ν β / 32) ≤ (canonEig ν β i : ℂ).re := by
      cases i <;> simp only [canonEig, Complex.ofReal_re]
      · linarith only [(abs_le.mp S.hS_le1).1, S.ha800]
      · linarith only [S.hA_pos, S.ha800]
      · linarith only [S.hA_pos, S.hA1, S.ha800]
      · linarith only [S.hA_pos, S.hA1, S.h12, S.ha800]
      · linarith only [S.hA_pos, S.hA1, S.h12, S.h2F, S.ha800]
    have hnot : (canonEig ν β i : ℂ) ∉ nonEig (Canon.L canonK canonK' ν β hν1 hν2 ha) := by
      rw [S.hexh _ hre]
      cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    by_contra hno; push Not at hno
    exact hnot fun w hw => by by_contra hw0; exact hno w hw0 hw
  have hunit_spec : ∀ i, i ≠ .amp →
      Canon.L canonK canonK' ν β hν1 hν2 ha (canonPhi hν1 hν2 ha i) =
        (canonEig ν β i : ℂ) • (canonPhi hν1 hν2 ha i : Canon.H2 (Canon.a canonK canonK' ν β)) ∧
      star (canonPhi hν1 hν2 ha i : Canon.H2 (Canon.a canonK canonK' ν β)) =
        (canonPhi hν1 hν2 ha i : Canon.H2 (Canon.a canonK canonK' ν β)) ∧
      Canon.hilbNormSq (canonPhi hν1 hν2 ha i : Canon.H2 (Canon.a canonK canonK' ν β)) = 1 ∧
      Canon.HasCanonSign ha (canonPhi hν1 hν2 ha i : Canon.H2 (Canon.a canonK canonK' ν β)) := by
    intro i hi
    obtain ⟨wi, hwi0, hwie⟩ := hex_cplx i
    obtain ⟨ur, hur_eig, hur_star, hur0⟩ :=
      exists_real_eigen_of_coupledOp ha hν1 hν2 (Canon.prof canonK canonK' ν β).Vm
        (Canon.prof canonK canonK' ν β).Bm
        ((Canon.prof canonK canonK' ν β).Cm (lt_of_lt_of_le (by norm_num) hν1))
        ((Canon.prof canonK canonK' ν β).Rm (lt_of_lt_of_le (by norm_num) hν1)) hwi0 hwie
    have hsp := Canon.canonUnitEigen_spec (K := canonK) (K' := canonK') (ν := ν) (β := β)
      (lam := canonEig ν β i) hν1 hν2 ha ⟨ur, hur_eig, hur_star, hur0⟩
    cases i with
    | weak => exact hsp
    | amp => exact absurd rfl hi
    | frame1 => exact hsp
    | frame2 => exact hsp
    | fast => exact hsp
  have hphi_eig : ∀ i, Canon.L canonK canonK' ν β hν1 hν2 ha (canonPhi hν1 hν2 ha i) =
      (canonEig ν β i : ℂ) • (canonPhi hν1 hν2 ha i : Canon.H2 (Canon.a canonK canonK' ν β)) := fun i => by
    by_cases hi : i = .amp
    · subst hi; exact S.hphiA_eig
    · exact (hunit_spec i hi).1
  have hphi_star : ∀ i, star (canonPhi hν1 hν2 ha i : Canon.H2 (Canon.a canonK canonK' ν β)) =
      (canonPhi hν1 hν2 ha i : Canon.H2 (Canon.a canonK canonK' ν β)) := fun i => by
    by_cases hi : i = .amp
    · subst hi; exact S.hphiA_star
    · exact (hunit_spec i hi).2.1
  have hphi_ne : ∀ i, (canonPhi hν1 hν2 ha i : Canon.H2 (Canon.a canonK canonK' ν β)) ≠ 0 := fun i => by
    by_cases hi : i = .amp
    · subst hi
      intro h0
      have := S.hphiA_0
      change (Canon.phiA canonK canonK' ν β hν1 hν2 ha : Canon.H2 (Canon.a canonK canonK' ν β)) = 0 at h0
      rw [h0, Prod.fst_zero, CentralSp.ouRep_zero ha le_rfl] at this
      exact zero_ne_one this
    · intro h0
      have hn := (hunit_spec i hi).2.2.1
      rw [h0, (Canon.hilbNormSq_eq_zero_iff 0).mpr rfl] at hn
      norm_num at hn
  have hrank_at : ∀ i, Module.finrank ℂ (LinearMap.range
      (rieszP (Canon.res canonK canonK' ν β hν1 hν2 ha) (canonEig ν β i : ℂ) (canonRad ν β i) :
        Canon.H2 (Canon.a canonK canonK' ν β) →ₗ[ℂ] Canon.H2 (Canon.a canonK canonK' ν β))) = 1 := by
    intro i; rw [C.hriesz_eq i]
    cases i
    · exact S.hrankS
    · exact S.hrankA
    · exact S.hrank1
    · exact S.hrank2
    · exact S.hrankF
  have hpsi_ex : ∀ i, ∃ ψ : Canon.H2 (Canon.a canonK canonK' ν β) →L[ℂ] ℂ,
      ∀ U, canonRiesz hν1 hν2 ha i U =
        ψ U • (canonPhi hν1 hν2 ha i : Canon.H2 (Canon.a canonK canonK' ν β)) := by
    intro i
    obtain ⟨ψ, hψ_eq, -, -, -⟩ := rank_one_eigenrow HR HRo HRd HRc
      (C.hrad_pos i) (C.hcirc i) (hrank_at i)
      (fun u μ hu0 hTu hd => eigenvalue_unique_of_rank_one_riesz HR HRd
        (C.hrad_pos i) (C.hcirc i) (hrank_at i) (hphi_ne i) (hphi_eig i)
        (by rw [dist_self]; exact C.hrad_pos i) hu0 hTu hd)
      (by rw [dist_self]; exact C.hrad_pos i) (canonPhi hν1 hν2 ha i) (hphi_ne i) (hphi_eig i)
    refine ⟨ψ, fun U => ?_⟩
    rw [← C.hriesz_eq i]; exact hψ_eq U
  have hpsi_riesz : ∀ i U, rieszP (Canon.res canonK canonK' ν β hν1 hν2 ha)
        (canonEig ν β i : ℂ) (canonRad ν β i) U =
      canonPsi hν1 hν2 ha i U • (canonPhi hν1 hν2 ha i : Canon.H2 (Canon.a canonK canonK' ν β)) := by
    intro i U
    rw [C.hriesz_eq i]
    have hsp := Canon.rankOneDual_spec (hpsi_ex i) U
    cases i <;> exact hsp
  have hbiorth : ∀ i j, canonPsi hν1 hν2 ha i
        (canonPhi hν1 hν2 ha j : Canon.H2 (Canon.a canonK canonK' ν β)) =
      if i = j then 1 else 0 := by
    intro i j
    split_ifs with hij
    · subst hij
      have hfix : rieszP (Canon.res canonK canonK' ν β hν1 hν2 ha)
            (canonEig ν β i : ℂ) (canonRad ν β i)
            (canonPhi hν1 hν2 ha i : Canon.H2 (Canon.a canonK canonK' ν β)) =
          (canonPhi hν1 hν2 ha i : Canon.H2 (Canon.a canonK canonK' ν β)) :=
        rieszP_eigen_in HR (C.hrad_pos i).le (C.hcirc i)
          (HRd.continuousOn.mono (C.hcirc i)) (canonPhi hν1 hν2 ha i) (hphi_eig i)
          (by rw [dist_self]; exact C.hrad_pos i)
      rw [hpsi_riesz i] at hfix
      have hsub : (canonPsi hν1 hν2 ha i
            (canonPhi hν1 hν2 ha i : Canon.H2 (Canon.a canonK canonK' ν β)) - 1) •
          (canonPhi hν1 hν2 ha i : Canon.H2 (Canon.a canonK canonK' ν β)) = 0 := by
        rw [sub_smul, one_smul, hfix, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (hphi_ne i))
    · have hout : canonRad ν β i < dist (canonEig ν β j : ℂ) (canonEig ν β i : ℂ) := by
        rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
        linarith only [C.hdisj i j hij, C.hrad_pos j]
      have hzero : rieszP (Canon.res canonK canonK' ν β hν1 hν2 ha)
            (canonEig ν β i : ℂ) (canonRad ν β i)
            (canonPhi hν1 hν2 ha j : Canon.H2 (Canon.a canonK canonK' ν β)) = 0 :=
        rieszP_eigen_out HR (C.hrad_pos i).le (C.hcirc i)
          (HRd.continuousOn.mono (C.hcirc i)) (canonPhi hν1 hν2 ha j) (hphi_eig j) hout
      rw [hpsi_riesz i] at hzero
      exact (smul_eq_zero.mp hzero).resolve_right (hphi_ne i)
  exact {
    hphi_eig := hphi_eig
    hpsi_riesz := hpsi_riesz
    hbiorth := hbiorth
    hnorm_unit := fun i hi => (hunit_spec i hi).2.2.1
    hsign_canon := fun i hi => (hunit_spec i hi).2.2.2
    hnorm_amp := by
      change (ouRep ha (Canon.phiA canonK canonK' ν β hν1 hν2 ha :
        Canon.H2 (Canon.a canonK canonK' ν β)).1 0).re = 1
      rw [S.hphiA_0]; rfl
    hphi_star := hphi_star
  }

/-- Canonical `FiveModeData'` at `(ν, β)` built directly from `Canon.*` and
`SemigroupReal.augmented_isSectorial_nonEig`. -/
noncomputable def canonFive' {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin) (β : ℝ) (hβ : canonBetaMin ν ≤ β) :
    FiveModeData' ν β (refA ν β) wPin (canonCoupled hL1 hL2 β hβ) := by
  set D := canonCoupled hL1 hL2 β hβ
  have hc := canon_circle_props hL1 hL2 β hβ
  have hm := canon_mode_props hL1 hL2 β hβ
  have hP_pos : 0 < refP ν β := hc.hP_pos
  have hFa_dom : refColAt ν β (refA ν β) ∈ (ouDomain D.ha).prod (ouDomain D.ha) := hc.hFa_dom
  have haug := SemigroupReal.augmented_isSectorial_nonEig D.ha D.hν1 D.hν2 D.prof.Vm D.prof.Bm
    (D.prof.Cm (ν := ν) (by linarith [D.hν1])) (D.prof.Rm (ν := ν) (by linarith [D.hν1]))
    D.hres_open D.hres D.hres_cpt 0 ((1 / 32 : ℝ) * refA ν β) (refA ν β : ℂ)
    (R10.pinCLM (refA ν β) wPin (refP ν β) (profW' ν β) hP_pos hwPin.1.continuous hwPin.2.1)
    ⟨refColAt ν β (refA ν β), hFa_dom⟩ (refP ν β : ℂ)
  refine ⟨hP_pos, hwPin, hFa_dom, {
    eig := canonEig ν β
    rad := canonRad ν β
    hrad_pos := hc.hrad_pos
    hcirc := hc.hcirc
    hdisj := hc.hdisj
    centralRad := (1 / 32 : ℝ) * refA ν β
    hcentralRad_pos := hc.hcen_pos
    hcentralCirc := hc.hcen_circ
    hcentral_in := hc.hcen_in
    hcentral_out := hc.hcen_out
    hcentral_split := hc.hcen_split
    hspec_only := hc.hspec_only
    phi := canonPhi D.hν1 D.hν2 D.ha
    hphi_eig := hm.hphi_eig
    psi := canonPsi D.hν1 D.hν2 D.ha
    hpsi_riesz := hm.hpsi_riesz
    hbiorth := hm.hbiorth
    hnorm_unit := hm.hnorm_unit
    hsign_canon := hm.hsign_canon
    hnorm_amp := hm.hnorm_amp
    hphi_star := hm.hphi_star
    hphi_real := fun i => ouRep_im_eq_zero_of_star_eq D.ha (hm.hphi_star i)
    heig_weak_neg := hc.heig_strict.1
    heig_amp_pos := hc.heig_strict.2.1
    heig_pos := fun i hi => by
      have hst := hc.heig_strict
      simp only [unstableModes, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> linarith only [hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2]
    heig_strict := hc.heig_strict
    resB := haug.choose
    ωB := haug.choose_spec.choose
    θB := haug.choose_spec.choose_spec.choose
    MB := haug.choose_spec.choose_spec.choose_spec.choose
    hresB := haug.choose_spec.choose_spec.choose_spec.choose_spec.1
  }⟩

/-- **The canonical profile family `canonPF'`** over `[canonBetaMin ν, ∞)` for every admissible
diffusivity `1 < ν⁻¹ < 1 + canonEpsStar` and every admissible pin weight `wPin`. -/
noncomputable def canonPF' {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin) :
    ProfileFamily' ν wPin (canonBetaMin ν) :=
  ⟨canonBetaMin_gt_one ν,
   (nu_bounds_of_canonEpsStar hL1 hL2).1,
   (nu_bounds_of_canonEpsStar hL1 hL2).2.1,
   hwPin,
   fun β hβ => ⟨canonCoupled hL1 hL2 β hβ, canonFive' hL1 hL2 hwPin β hβ⟩⟩

end CanonPFConstruction

/-! ### Section 5: Exact `canonPF'` ↔ `Canon.*` Identification Theorems & Conditional `ProfileFamily` -/

section Identification

variable {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
  {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin) (β : ℝ) (hβ : canonBetaMin ν ≤ β)

lemma canonPF'_coupled_prof_eq :
    ((canonPF' hL1 hL2 hwPin).coupled β hβ).prof = Canon.prof canonK canonK' ν β := rfl

lemma canonPF'_coupled_linOp_eq :
    ((canonPF' hL1 hL2 hwPin).coupled β hβ).linOp =
      Canon.L canonK canonK' ν β ((canonPF' hL1 hL2 hwPin).coupled β hβ).hν1
        ((canonPF' hL1 hL2 hwPin).coupled β hβ).hν2 ((canonPF' hL1 hL2 hwPin).coupled β hβ).ha :=
  rfl

lemma canonPF'_coupled_res_eq :
    ((canonPF' hL1 hL2 hwPin).coupled β hβ).res =
      Canon.res canonK canonK' ν β ((canonPF' hL1 hL2 hwPin).coupled β hβ).hν1
        ((canonPF' hL1 hL2 hwPin).coupled β hβ).hν2 ((canonPF' hL1 hL2 hwPin).coupled β hβ).ha :=
  rfl

lemma canonPF'_eig_eq_canon :
    ((canonPF' hL1 hL2 hwPin).five β hβ).eig .weak = Canon.lamS canonK canonK' ν β ∧
    ((canonPF' hL1 hL2 hwPin).five β hβ).eig .amp = Canon.lamA canonK canonK' ν β ∧
    ((canonPF' hL1 hL2 hwPin).five β hβ).eig .frame1 = Canon.lam1 canonK canonK' ν β ∧
    ((canonPF' hL1 hL2 hwPin).five β hβ).eig .frame2 = Canon.lam2 canonK canonK' ν β ∧
    ((canonPF' hL1 hL2 hwPin).five β hβ).eig .fast = Canon.lamF canonK canonK' ν β :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

lemma canonPF'_phi_eq_canon :
    let D := (canonPF' hL1 hL2 hwPin).coupled β hβ
    let S := (canonPF' hL1 hL2 hwPin).five β hβ
    S.phi .weak = Canon.phiS canonK canonK' ν β D.hν1 D.hν2 D.ha ∧
    S.phi .amp = Canon.phiA canonK canonK' ν β D.hν1 D.hν2 D.ha ∧
    S.phi .frame1 = Canon.phi1 canonK canonK' ν β D.hν1 D.hν2 D.ha ∧
    S.phi .frame2 = Canon.phi2 canonK canonK' ν β D.hν1 D.hν2 D.ha ∧
    S.phi .fast = Canon.phiF canonK canonK' ν β D.hν1 D.hν2 D.ha :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

lemma canonPF'_psi_eq_canon :
    let D := (canonPF' hL1 hL2 hwPin).coupled β hβ
    let S := (canonPF' hL1 hL2 hwPin).five β hβ
    S.psi .weak = Canon.psiS canonK canonK' ν β D.hν1 D.hν2 D.ha ∧
    S.psi .amp = Canon.psiA canonK canonK' ν β D.hν1 D.hν2 D.ha ∧
    S.psi .frame1 = Canon.psi1 canonK canonK' ν β D.hν1 D.hν2 D.ha ∧
    S.psi .frame2 = Canon.psi2 canonK canonK' ν β D.hν1 D.hν2 D.ha ∧
    S.psi .fast = Canon.psiF canonK canonK' ν β D.hν1 D.hν2 D.ha (canonRhoF ν) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

lemma canonPF'_PhiNat_eq_canon :
    let D := (canonPF' hL1 hL2 hwPin).coupled β hβ
    let S := (canonPF' hL1 hL2 hwPin).five β hβ
    S.PhiNat .frame1 = Canon.Phi1 canonK canonK' ν β D.hν1 D.hν2 D.ha ∧
    S.PhiNat .frame2 = Canon.Phi2 canonK canonK' ν β D.hν1 D.hν2 D.ha ∧
    S.PhiNat .fast = Canon.PhiF canonK canonK' ν β D.hν1 D.hν2 D.ha :=
  ⟨rfl, rfl, rfl⟩

lemma canonPF'_riesz_eq_canon :
    let D := (canonPF' hL1 hL2 hwPin).coupled β hβ
    let S := (canonPF' hL1 hL2 hwPin).five β hβ
    rieszP D.res (S.eig .weak : ℂ) (S.rad .weak) =
      Canon.rieszS canonK canonK' ν β D.hν1 D.hν2 D.ha ∧
    rieszP D.res (S.eig .amp : ℂ) (S.rad .amp) =
      Canon.rieszA canonK canonK' ν β D.hν1 D.hν2 D.ha ∧
    rieszP D.res (S.eig .frame1 : ℂ) (S.rad .frame1) =
      Canon.riesz1 canonK canonK' ν β D.hν1 D.hν2 D.ha ∧
    rieszP D.res (S.eig .frame2 : ℂ) (S.rad .frame2) =
      Canon.riesz2 canonK canonK' ν β D.hν1 D.hν2 D.ha ∧
    rieszP D.res (S.eig .fast : ℂ) (S.rad .fast) =
      Canon.rieszF canonK canonK' ν β D.hν1 D.hν2 D.ha (canonRhoF ν) ∧
    S.projCentral = Canon.rieszC canonK canonK' ν β D.hν1 D.hν2 D.ha := by
  have h := (canon_circle_props hL1 hL2 β hβ).hriesz_eq
  exact ⟨h .weak, h .amp, h .frame1, h .frame2, h .fast, rfl⟩

lemma canonPF'_ellNat_eq_canon :
    let D := (canonPF' hL1 hL2 hwPin).coupled β hβ
    let S := (canonPF' hL1 hL2 hwPin).five β hβ
    S.ellNat .frame1 = Canon.ell1 canonK canonK' ν β D.hν1 D.hν2 D.ha ∧
    S.ellNat .frame2 = Canon.ell2 canonK canonK' ν β D.hν1 D.hν2 D.ha ∧
    S.ellNat .fast = Canon.ellF canonK canonK' ν β D.hν1 D.hν2 D.ha (canonRhoF ν) := by
  set D := (canonPF' hL1 hL2 hwPin).coupled β hβ
  set S := (canonPF' hL1 hL2 hwPin).five β hβ
  have hr := canonPF'_riesz_eq_canon hL1 hL2 hwPin β hβ
  refine ⟨?_, ?_, ?_⟩
  · refine (Canon.rankOneDual_eq ?_ ?_).symm
    · exact smul_ne_zero (Complex.ofReal_ne_zero.mpr (S.outerScale_pos .frame1).ne')
        (S.phi_ne_zero .frame1)
    · intro g; rw [← hr.2.2.1]; exact S.ellNat_riesz .frame1 g
  · refine (Canon.rankOneDual_eq ?_ ?_).symm
    · exact smul_ne_zero (Complex.ofReal_ne_zero.mpr (S.outerScale_pos .frame2).ne')
        (S.phi_ne_zero .frame2)
    · intro g; rw [← hr.2.2.2.1]; exact S.ellNat_riesz .frame2 g
  · refine (Canon.rankOneDual_eq ?_ ?_).symm
    · exact smul_ne_zero (Complex.ofReal_ne_zero.mpr (S.outerScale_pos .fast).ne')
        (S.phi_ne_zero .fast)
    · intro g; rw [← hr.2.2.2.2.1]; exact S.ellNat_riesz .fast g

lemma canonPF'_ellCLM_eq_canonPin :
    ((canonPF' hL1 hL2 hwPin).five β hβ).ellCLM = Canon.pin canonK canonK' wPin ν β :=
  pinCLM_profW'_eq_canonPin ((canonPF' hL1 hL2 hwPin).five β hβ).hP_pos hwPin

/-- Existence of a `ProfileFamily'` for every `1 < ν⁻¹ < 1 + canonEpsStar` and `IsPinWeight wPin`,
witnessed directly by `canonPF'`. -/
theorem profileFamily'_exists {ν : ℝ} (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin) :
    Nonempty (ProfileFamily' ν wPin (canonBetaMin ν)) :=
  ⟨canonPF' hL1 hL2 hwPin⟩

/-- Given nonvanishing frame pins `c_1 ≠ 0, c_2 ≠ 0` on `[β₁, ∞)` (`β₁ ≥ canonBetaMin ν`,
provided by Theorem `uc8:pinned`), `canonPF'` yields a genuine `DynStmt2.ProfileFamily ν wPin β₁`. -/
noncomputable def canonPF_of_framePin_ne_zero {ν β₁ : ℝ}
    (hL1 : 1 < ν⁻¹) (hL2 : ν⁻¹ < 1 + canonEpsStar)
    {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin) (hβ₁ : canonBetaMin ν ≤ β₁)
    (hpin : ∀ β (hβ : β₁ ≤ β),
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame1 ≠ 0 ∧
      ((canonPF' hL1 hL2 hwPin).five β (hβ₁.trans hβ)).pinCoeff .frame2 ≠ 0) :
    ProfileFamily ν wPin β₁ :=
  (canonPF' hL1 hL2 hwPin).toProfileFamily hβ₁ hpin

end Identification

end ThermoBlowup.Dyn.PF
