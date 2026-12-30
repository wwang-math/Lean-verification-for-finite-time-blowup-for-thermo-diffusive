/-
Copyright (c) 2026. All rights reserved.

# Theorem `fuelv4:theorem`: the eigenvalues numbered from zero

`fuelv4_theorem_family` (`FuelTheoremStated.lean`) proves every assertion of Theorem `fuelv4:theorem` with the eigenvalue
bound in the form "`n + 1` eigenvalues `λ₀ > ⋯ > λ_n` have `λ_n ≤ −2an + μ`". The paper numbers the eigenvalues:
`0 = λ₀ > λ₁ > λ₂ > ⋯`. This file proves that the numbering exists: the set of eigenvalues is infinite (otherwise the
spectral theorem for the compact symmetric resolvent `(1 − T_ν)⁻¹` and the simplicity of the eigenvalues would make
`L²(m_ν)` finite dimensional), only finitely many eigenvalues lie above any level (the Sturm comparison), so the eigenvalues
form one strictly decreasing sequence, `λ₀ = 0`, `λ_n ≤ −2an + μ`; its values are exactly the eigenvalues, and exactly the
points of the spectrum, of both realizations.
-/
import ThermoBlowup.FuelTheoremStated

open Real Set MeasureTheory Filter Topology Module

namespace ThermoBlowup

/-- A nonempty subset of a set of reals with finitely many elements above every level has a largest element. -/
lemma exists_isGreatest_of_finite_Ici {S A : Set ℝ} (hfin : ∀ M, (S ∩ Ici M).Finite) (hA : A ⊆ S) (hne : A.Nonempty) :
    ∃ m, IsGreatest A m := by
  obtain ⟨s, hs⟩ := hne
  obtain ⟨m, hm, hmax⟩ := Set.exists_max_image (A ∩ Ici s) id
    ((hfin s).subset (inter_subset_inter_left _ hA)) ⟨s, hs, mem_Ici.mpr le_rfl⟩
  refine ⟨m, hm.1, fun t ht => ?_⟩
  rcases le_total s t with h | h
  · exact hmax t ⟨ht, h⟩
  · exact h.trans hm.2

/-- **Numbering from the top**: an infinite set of reals with finitely many elements above every level is the range of one
strictly decreasing sequence. -/
theorem exists_strictAnti_range {S : Set ℝ} (hinf : S.Infinite) (hfin : ∀ M, (S ∩ Ici M).Finite) :
    ∃ l : ℕ → ℝ, StrictAnti l ∧ range l = S := by
  classical
  have hnext : ∀ x : ℝ, ∃ m, IsGreatest (S ∩ Iio x) m := fun x => by
    refine exists_isGreatest_of_finite_Ici hfin inter_subset_left ?_
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    refine hinf ((hfin x).subset fun s hs => ⟨hs, ?_⟩)
    by_contra hlt
    have : s ∈ S ∩ Iio x := ⟨hs, mem_Iio.mpr (not_le.mp fun h => hlt (mem_Ici.mpr h))⟩
    rw [hemp] at this
    exact this
  choose g hg using hnext
  obtain ⟨m₀, hm₀⟩ := exists_isGreatest_of_finite_Ici hfin subset_rfl hinf.nonempty
  have hsucc : ∀ n, g^[n + 1] m₀ = g (g^[n] m₀) := fun n => Function.iterate_succ_apply' g n m₀
  have hmem : ∀ n, g^[n] m₀ ∈ S := fun n => by
    induction n with
    | zero => exact hm₀.1
    | succ n _ => rw [hsucc]; exact (hg _).1.1
  have hanti : StrictAnti fun n => g^[n] m₀ := strictAnti_nat_of_succ_lt fun n => by
    show g^[n + 1] m₀ < g^[n] m₀
    rw [hsucc]; exact (hg _).1.2
  refine ⟨fun n => g^[n] m₀, hanti, Subset.antisymm (range_subset_iff.mpr hmem) fun s hs => ?_⟩
  by_contra hnot
  have hne : ∀ n, g^[n] m₀ ≠ s := fun n h => hnot ⟨n, h⟩
  have hlt : ∀ n, s < g^[n] m₀ := fun n => by
    induction n with
    | zero => exact lt_of_le_of_ne (hm₀.2 hs) (hne 0).symm
    | succ n ih =>
      refine lt_of_le_of_ne ?_ (hne (n + 1)).symm
      rw [hsucc]; exact (hg _).2 ⟨hs, ih⟩
  exact (infinite_range_of_injective hanti.injective) ((hfin s).subset
    (range_subset_iff.mpr fun n => ⟨hmem n, (hlt n).le⟩))

section Natural

variable {b : ℝ} {hb : 0 < b} {ν : ℝ} {V : ℝ → ℝ} {hV : Measurable V} {K : ℝ} {hK0 : 0 ≤ K}
  {hK : ∀ x, |V x| ≤ K} {μ : ℝ} {F : ouDomain hb}

/-- The real eigenvalues of `T_ν`. -/
def fuelEigs (hb : 0 < b) (ν : ℝ) (V : ℝ → ℝ) (hV : Measurable V) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x, |V x| ≤ K) : Set ℝ :=
  {l | ∃ u : ouDomain hb, (u : Lp ℂ 2 (ouMeasure b)) ≠ 0 ∧
    fuelOp hb ν V hV hK0 hK u = (l : ℂ) • (u : Lp ℂ 2 (ouMeasure b))}

/-- **Finitely many eigenvalues above every level** (from the Sturm comparison). -/
theorem FuelHyp.eigs_finite_Ici (H : FuelHyp hb ν V hV hK0 hK μ F) (M : ℝ) :
    (fuelEigs hb ν V hV hK0 hK ∩ Ici M).Finite := by
  by_contra hinf
  have hc : 0 < 2 * ν * b := by have := H.hν; positivity
  obtain ⟨n, hn⟩ := exists_nat_gt ((μ - M) / (2 * ν * b))
  obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (n + 1)
  have hin : ∀ j, t.orderEmbOfFin hcard j ∈ fuelEigs hb ν V hV hK0 hK ∩ Ici M := fun j =>
    ht (t.orderEmbOfFin_mem hcard j)
  choose u hu0 hu using fun j => (hin j).1
  have h := fuelOp_sturm_ordered (hb := hb) H.hν.le H.hVμ n (fun j => u (Fin.rev j)) (fun j => hu0 _)
    (fun j => t.orderEmbOfFin hcard (Fin.rev j)) (fun i j hij => (t.orderEmbOfFin hcard).strictMono (Fin.rev_lt_rev.mpr hij))
    (fun j => hu _)
  have h1 : M ≤ t.orderEmbOfFin hcard (Fin.rev (Fin.last n)) := (hin _).2
  rw [div_lt_iff₀ hc] at hn
  linarith

/-- **`T_ν` has infinitely many eigenvalues.** -/
theorem FuelHyp.eigs_infinite (H : FuelHyp hb ν V hV hK0 hK μ F) : (fuelEigs hb ν V hV hK0 hK).Infinite := by
  intro hfin
  have hκ : 0 < (1 : ℂ).re + 2 * ν * b - μ := by
    simp only [Complex.one_re]; linarith [H.hgap, H.hμ0]
  obtain ⟨R, hR⟩ : ∃ R, R = H.resolvent 1 one_ne_zero hκ := ⟨_, rfl⟩
  have hmem : ∀ g, R g ∈ ouDomain hb := fun g => by rw [hR]; exact H.resolvent_mem 1 one_ne_zero hκ g
  have hinv : ∀ g, R g - fuelOp hb ν V hV hK0 hK ⟨R g, hmem g⟩ = g := fun g => by
    subst hR
    have := H.shift_resolvent 1 one_ne_zero hκ g
    rwa [fuelShift_apply, one_smul] at this
  have hcomp : IsCompactOperator R := by rw [hR]; exact H.isCompactOperator_resolvent 1 one_ne_zero hκ
  have hsymm : (R : Lp ℂ 2 (ouMeasure b) →ₗ[ℂ] Lp ℂ 2 (ouMeasure b)).IsSymmetric := fun x y => by
    show inner ℂ (R x) y = inner ℂ x (R y)
    have h1 := inner_fuelOp hb ν V hV hK0 hK ⟨R x, hmem x⟩ ⟨R y, hmem y⟩
    simp only at h1
    conv_lhs => rw [← hinv y, inner_sub_right, h1, ← inner_sub_left, hinv x]
  have hspec := ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hcomp hsymm
  -- one eigenvector for every eigenvalue
  have : Finite (fuelEigs hb ν V hV hK0 hK) := hfin
  choose u hu0 hu using fun l : fuelEigs hb ν V hV hK0 hK => l.2
  obtain ⟨W, hW⟩ : ∃ W, W = Submodule.span ℂ (range fun l => (u l : Lp ℂ 2 (ouMeasure b))) := ⟨_, rfl⟩
  have : FiniteDimensional ℂ W := by
    rw [hW]; exact FiniteDimensional.span_of_finite ℂ (finite_range _)
  have hle : (⨆ m, End.eigenspace (R : End ℂ (Lp ℂ 2 (ouMeasure b))) m) ≤ W := by
    refine iSup_le fun m x hx => ?_
    rw [End.mem_eigenspace_iff] at hx
    have hx' : R x = m • x := hx
    by_cases hx0 : x = 0
    · rw [hx0]; exact W.zero_mem
    have hm0 : m ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hx'
      have h1 := hinv x
      have h2 : (⟨R x, hmem x⟩ : ouDomain hb) = (0 : ℂ) • ⟨R x, hmem x⟩ := by
        refine Subtype.ext ?_
        rw [Submodule.coe_smul, zero_smul]; exact hx'
      rw [h2, fuelOp_smul, zero_smul, sub_zero, hx'] at h1
      exact hx0 h1.symm
    -- `x` is an eigenvector of `T_ν` with the eigenvalue `1 − m⁻¹`
    obtain ⟨v, hv⟩ : ∃ v : ouDomain hb, v = m⁻¹ • ⟨R x, hmem x⟩ := ⟨_, rfl⟩
    have hvx : (v : Lp ℂ 2 (ouMeasure b)) = x := by
      rw [hv, Submodule.coe_smul]
      show m⁻¹ • R x = x
      rw [hx', smul_smul, inv_mul_cancel₀ hm0, one_smul]
    have hTv : fuelOp hb ν V hV hK0 hK v = (1 - m⁻¹) • (v : Lp ℂ 2 (ouMeasure b)) := by
      have h1 := hinv x
      have h2 : fuelOp hb ν V hV hK0 hK ⟨R x, hmem x⟩ = R x - x := by
        rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq']; exact h1.symm
      rw [hv, fuelOp_smul, h2, ← hv, hvx, hx', smul_sub, smul_smul, inv_mul_cancel₀ hm0, one_smul, sub_smul, one_smul]
    have hv0 : (v : Lp ℂ 2 (ouMeasure b)) ≠ 0 := by rw [hvx]; exact hx0
    obtain ⟨him, hsimp, -⟩ := H.eigen_real_simple _ v hv0 hTv
    have hre : (1 - m⁻¹ : ℂ) = (((1 - m⁻¹ : ℂ).re : ℝ) : ℂ) := Complex.ext (by simp) (by rw [him]; simp)
    have hS : (1 - m⁻¹ : ℂ).re ∈ fuelEigs hb ν V hV hK0 hK := ⟨v, hv0, by rw [hTv, ← hre]⟩
    obtain ⟨-, hsimp', -⟩ := H.eigen_real_simple _ (u ⟨_, hS⟩) (hu0 ⟨_, hS⟩) (hu ⟨_, hS⟩)
    obtain ⟨c, hc⟩ := hsimp' v (by rw [hTv, ← hre])
    rw [← hvx, hc, hW]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, hS⟩, rfl⟩)
  have hWbot : Wᗮ = ⊥ := by
    rw [eq_bot_iff, ← hspec]
    exact Submodule.orthogonal_le hle
  have hWtop : W = ⊤ := Submodule.orthogonal_eq_bot_iff.mp hWbot
  -- the Hermite basis is infinite
  have hfg : W.FG := (Submodule.fg_iff_finiteDimensional W).mpr inferInstance
  rw [hWtop] at hfg
  have : FiniteDimensional ℂ (Lp ℂ 2 (ouMeasure b)) := Module.finite_def.mpr hfg
  exact not_finite_iff_infinite.mpr (inferInstance : Infinite ℕ)
    ((hermiteBasis hb).orthonormal.linearIndependent.finite)

/-- **The eigenvalues of `T_ν` numbered from zero**: they form one strictly decreasing sequence `0 = λ₀ > λ₁ > λ₂ > ⋯` with
`λ_n ≤ −2νbn + μ`, and `z − T_ν` is a bijection of the domain onto the space exactly when `z` is none of the `λ_n`. -/
theorem FuelHyp.exists_eigen_list (H : FuelHyp hb ν V hV hK0 hK μ F) :
    ∃ l : ℕ → ℝ, StrictAnti l ∧ l 0 = 0 ∧ (∀ n : ℕ, l n ≤ -(2 * ν * b * n) + μ) ∧
      (∀ z : ℂ, (∃ u : ouDomain hb, (u : Lp ℂ 2 (ouMeasure b)) ≠ 0 ∧
        fuelOp hb ν V hV hK0 hK u = z • (u : Lp ℂ 2 (ouMeasure b))) ↔ ∃ n, z = (l n : ℂ)) ∧
      ∀ z : ℂ, Function.Bijective (fun u : ouDomain hb =>
        z • (u : Lp ℂ 2 (ouMeasure b)) - fuelOp hb ν V hV hK0 hK u) ↔ ∀ n, z ≠ (l n : ℂ) := by
  obtain ⟨l, hanti, hrange⟩ := exists_strictAnti_range H.eigs_infinite H.eigs_finite_Ici
  have hl : ∀ n, l n ∈ fuelEigs hb ν V hV hK0 hK := fun n => by rw [← hrange]; exact mem_range_self n
  choose u hu0 hu using hl
  have hiff : ∀ z : ℂ, (∃ u : ouDomain hb, (u : Lp ℂ 2 (ouMeasure b)) ≠ 0 ∧
      fuelOp hb ν V hV hK0 hK u = z • (u : Lp ℂ 2 (ouMeasure b))) ↔ ∃ n, z = (l n : ℂ) := fun z => by
    constructor
    · rintro ⟨v, hv0, hv⟩
      obtain ⟨him, -, -⟩ := H.eigen_real_simple z v hv0 hv
      have hre : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by rw [him]; simp)
      have hS : z.re ∈ fuelEigs hb ν V hV hK0 hK := ⟨v, hv0, by rw [← hre]; exact hv⟩
      rw [← hrange] at hS
      obtain ⟨n, hn⟩ := hS
      exact ⟨n, by rw [hn]; exact hre⟩
    · rintro ⟨n, rfl⟩
      exact ⟨u n, hu0 n, hu n⟩
  refine ⟨l, hanti, ?_, fun n => ?_, hiff, fun z => ?_⟩
  · -- the largest eigenvalue is `0`
    obtain ⟨k, hk⟩ := (hiff 0).mp ⟨F, H.F_ne, by rw [H.hF, zero_smul]⟩
    have hk0 : l k = 0 := by exact_mod_cast hk.symm
    have h1 : 0 ≤ l 0 := by rw [← hk0]; exact hanti.antitone (Nat.zero_le k)
    by_contra hne
    have h2 := (fuelOp_eigen (hb := hb) (hV := hV) (hK0 := hK0) (hK := hK) H.hν.le H.hVμ H.hgap F
      H.hF H.hF0 (u 0) (hu0 0) _ (hu 0)).2.2 (by exact_mod_cast hne)
    rw [Complex.ofReal_re] at h2
    linarith [H.hgap]
  · have h := fuelOp_sturm_ordered (hb := hb) H.hν.le H.hVμ n (fun j => u j) (fun j => hu0 _) (fun j => l j)
      (fun i j hij => hanti hij) (fun j => hu _)
    have h2 : l n ≤ -(2 * ν * b * n - μ) := h
    linarith
  · rw [H.bijective_iff]
    constructor
    · intro h n hn
      obtain ⟨v, hv0, hv⟩ := (hiff z).mpr ⟨n, hn⟩
      exact hv0 (h v hv)
    · intro h v hv
      by_contra hv0
      obtain ⟨n, hn⟩ := (hiff z).mp ⟨v, hv0, hv⟩
      exact h n hn

end Natural

/-- **The numbering of the eigenvalues in Theorem `fuelv4:theorem`** for the profile `(a, ν, μ, E)`: there is one sequence
`0 = λ₀ > λ₁ > λ₂ > ⋯` with `λ_n ≤ −2an + μ` for `n ≥ 1` such that the eigenvalues of the natural realization `T_ν` on `X_ν`,
the eigenvalues of the common-weight realization `T_m` on `X`, the spectrum of `T_ν` and the spectrum of `T_m` (the complement
of the set of `z` for which `z − T` maps the domain bijectively onto the space) are all equal to `{λ₀, λ₁, …}`. -/
def FuelEigenList (a ν μ KE : ℝ) (E : ℝ → ℝ) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hEc : Continuous E)
    (hE0 : ∀ x, 0 ≤ E x) (hEK : ∀ x, E x ≤ KE) : Prop :=
  let hb : 0 < a / ν := div_pos ha (by linarith)
  let V : ℝ → ℝ := fun x => μ - E x
  let hV : Measurable V := measurable_const.sub hEc.measurable
  let T := fuelOp hb ν V hV (fuel_K_nonneg hE0 hEK) (fuel_V_bound hE0 hEK)
  let Tm := commonOp ha hν1 hν2 V hV (fuel_K_nonneg hE0 hEK) (fuel_V_bound hE0 hEK)
  ∃ l : ℕ → ℝ, StrictAnti l ∧ l 0 = 0 ∧ (∀ n : ℕ, 1 ≤ n → l n ≤ -(2 * a * n) + μ) ∧
    (∀ z : ℂ, (∃ u : ouDomain hb, (u : Lp ℂ 2 (ouMeasure (a / ν))) ≠ 0 ∧
      T u = z • (u : Lp ℂ 2 (ouMeasure (a / ν)))) ↔ ∃ n, z = (l n : ℂ)) ∧
    (∀ z : ℂ, (∃ w : ouDomain ha, (w : Lp ℂ 2 (ouMeasure a)) ≠ 0 ∧
      Tm w = z • (w : Lp ℂ 2 (ouMeasure a))) ↔ ∃ n, z = (l n : ℂ)) ∧
    (∀ z : ℂ, Function.Bijective (fun u : ouDomain hb => z • (u : Lp ℂ 2 (ouMeasure (a / ν))) - T u) ↔
      ∀ n, z ≠ (l n : ℂ)) ∧
    ∀ z : ℂ, Function.Bijective (fun u : ouDomain ha => z • (u : Lp ℂ 2 (ouMeasure a)) - Tm u) ↔ ∀ n, z ≠ (l n : ℂ)

/-- The numbering follows from the conclusions collected in `FuelV4Conclusions`. -/
theorem FuelV4Conclusions.eigenList {a ν μ KE C₁ : ℝ} {E f f₁ f₂ : ℝ → ℝ} {ha : 0 < a} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1}
    {hEc : Continuous E} {hE0 : ∀ x, 0 ≤ E x} {hEK : ∀ x, E x ≤ KE} {hcn : ClassicalNeumann f f₁ f₂}
    (h : FuelV4Conclusions a ν μ KE E f f₁ f₂ ha hν1 hν2 hEc hE0 hEK hcn C₁) :
    FuelEigenList a ν μ KE E ha hν1 hν2 hEc hE0 hEK := by
  obtain ⟨-, -, -, -, -, hS, ⟨Hn, -⟩, -⟩ := h
  obtain ⟨s1, s2, -⟩ := hS
  obtain ⟨l, l1, l2, l3, l4, l5⟩ := Hn.exists_eigen_list
  have hν0 : 0 < ν := by linarith
  have e : ∀ n : ℕ, 2 * ν * (a / ν) * n = 2 * a * n := fun n => by field_simp
  exact ⟨l, l1, l2, fun n _ => by rw [← e]; exact l3 n, l4, fun z => (s1 z).symm.trans (l4 z), l5,
    fun z => (s2 z).trans (l5 z)⟩

variable {K K' : ℝ → ℝ → ℝ}

/-- **Theorem `fuelv4:theorem` (scalar pole, gap, and common-weight residue), as stated, with the numbering of the
eigenvalues, for the constructed family**: for every sufficiently large `β`, uniformly in `ν ∈ [1/2, 1]`, the fuel profile at
the matching zero satisfies all conclusions of the theorem (`FuelV4Conclusions`: closed realizations with compact resolvent and
the same spectrum and multiplicities, real simple eigenvalues, the residue formula and its norm, the uniform bound
`‖P_f‖ ≤ √(12N)`, the natural and the common pole decompositions), and the common spectrum is
`{λ₀, λ₁, …}` with `0 = λ₀ > λ₁ > λ₂ > ⋯`, `λ_n ≤ −2an + μ` for `n ≥ 1` (`FuelEigenList`). -/
theorem fuelv4_theorem_stated (hF : ColdFamily K K') :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν (hν : ν ∈ Icc (1 / 2 : ℝ) 1),
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1)
        (hEc : Continuous (profE K K' β ν (mZero K K' β ν)))
        (KE : ℝ) (hEK : ∀ x, profE K K' β ν (mZero K K' β ν) x ≤ KE)
        (hcn : ClassicalNeumann (asmF K K' β ν (mZero K K' β ν))
          (asmF' K K' β ν (mZero K K' β ν)) (profF2 K K' β ν (mZero K K' β ν))),
        FuelV4Conclusions (mZero K K' β ν).2.2.2.1 ν
          (mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1) KE
          (profE K K' β ν (mZero K K' β ν)) (asmF K K' β ν (mZero K K' β ν))
          (asmF' K K' β ν (mZero K K' β ν)) (profF2 K K' β ν (mZero K K' β ν)) ha hν.1 hν.2 hEc
          (profE_nonneg K K' β ν _) hEK hcn (√(12 * resN)) ∧
        FuelEigenList (mZero K K' β ν).2.2.2.1 ν (mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1) KE
          (profE K K' β ν (mZero K K' β ν)) ha hν.1 hν.2 hEc (profE_nonneg K K' β ν _) hEK := by
  obtain ⟨β₀, h⟩ := fuelv4_theorem_family hF
  refine ⟨β₀, fun β hβ ν hν => ?_⟩
  obtain ⟨ha, hEc, KE, hEK, hcn, -, -, -, h1⟩ := h β hβ ν hν
  exact ⟨ha, hEc, KE, hEK, hcn, h1, h1.eigenList⟩

end ThermoBlowup
