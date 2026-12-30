/-
Copyright (c) 2026. All rights reserved.

# Lemma `uc8:laplace`: analytic semigroup, causal kernel, Laplace transform

* `art_resolvent_split`: `(z − 𝒜)⁻¹ = R_Q(z) + Π/(z + a)` for `𝒜 = 𝓛Q − aΠ`;
* `laplace_package`: the semigroup kernel of a sectorial operator with finitely many positive eigenvalues,
  its Fourier transform, uniqueness, and the Laplace formula with poles;
* `art_isSectorial`, `IsNamed.art_facts`: the artificial operator of a named profile family: sectoriality,
  the spectrum in `Re z ≥ −a/32`, the Riesz projection of the unstable modes;
* **`IsNamed.uc8_laplace`**: Lemma `uc8:laplace` (paper lines 27425–27475).
-/
import ThermoBlowup.ModesColumns
import ThermoBlowup.KernelIdent2
import ThermoBlowup.SpecChain10

open Set Filter Topology MeasureTheory Metric Complex
open scoped Real

namespace ThermoBlowup.Modes

open ThermoBlowup.FastCol ThermoBlowup.Dyn ThermoBlowup.FimiSpec ThermoBlowup.BurnRows
open ThermoBlowup.SemigroupReal ThermoBlowup.FrameCol ThermoBlowup.CentralCol ThermoBlowup.Sectorial
open ThermoBlowup.KernelIdent

/-! ### The artificial operator: analytic semigroup, spectrum, Riesz projection -/

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {Dm : Submodule ℂ E} {T : Dm →ₗ[ℂ] E}

/-- **`(z − 𝒜)^{-1} = R_Q(z) + Π/(z + a)`**, `R_Q(z) = (z − 𝓛)^{-1}Q`, at every `z` in both resolvent
sets. -/
theorem art_resolvent_split {R RA : ℂ → E →L[ℂ] E} (H : IsResolventOn T (nonEig T) R)
    (hU : IsOpen (nonEig T)) (hRd : DifferentiableOn ℂ R (nonEig T)) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hS₀ : sphere (0 : ℂ) r₀ ⊆ nonEig T) {a z : ℂ}
    (HA : IsResolventOn (artificialLin T R 0 r₀ a) (nonEig (artificialLin T R 0 r₀ a)) RA)
    (hz : z ∈ nonEig T) (hzA : z ∈ nonEig (artificialLin T R 0 r₀ a)) (hza : z + a ≠ 0) :
    RA z = R z * (1 - rieszP R 0 r₀) + (z + a)⁻¹ • rieszP R 0 r₀ := by
  have hRc₀ := hRd.continuousOn.mono hS₀
  refine ContinuousLinearMap.ext fun g => ?_
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (1 - rieszP R 0 r₀) g := ⟨_, rfl⟩
  have hidem := rieszP_idem H hU hRd hr₀ hS₀
  have hid : ∀ y, rieszP R 0 r₀ (rieszP R 0 r₀ y) = rieszP R 0 r₀ y := fun y => by
    rw [← mul_apply_eq_comp, hidem]
  have hPQ : rieszP R 0 r₀ Q = 0 := by
    rw [hQ, sub_apply, one_apply_eq_self, map_sub, hid, sub_self]
  -- the two pieces in the domain
  have m1 := H.mem z hz Q
  obtain ⟨m2, -⟩ := rieszP_mem_T H hr₀.le hS₀ hRc₀ g
  have hP1 : rieszP R 0 r₀ (R z Q) = 0 := by
    have h1 := congrArg (fun L : E →L[ℂ] E => L Q) (rieszP_comm H hr₀.le hS₀ hRc₀ hz)
    have h2 : rieszP R 0 r₀ (R z Q) = R z (rieszP R 0 r₀ Q) := h1
    rw [h2, hPQ, map_zero]
  have e1 : artificialLin T R 0 r₀ a ⟨R z Q, m1⟩ = z • R z Q - Q := by
    obtain ⟨k1, k2⟩ := art_apply H hr₀.le hS₀ hRc₀ a ⟨R z Q, m1⟩
    have k3 : (⟨rieszP R 0 r₀ (R z Q), k1⟩ : Dm) = 0 := Subtype.ext hP1
    have k4 := H.right z hz Q
    rw [k2, k3, map_zero, hP1, smul_zero, sub_zero, sub_zero]
    rw [sub_eq_iff_eq_add] at k4
    rw [k4]
    abel
  have e2 : artificialLin T R 0 r₀ a ⟨rieszP R 0 r₀ g, m2⟩ = (-a) • rieszP R 0 r₀ g :=
    art_range H hr₀.le hS₀ hRc₀ a (hid g)
  have hx : z • ((⟨R z Q, m1⟩ + (z + a)⁻¹ • ⟨rieszP R 0 r₀ g, m2⟩ : Dm) : E) -
      artificialLin T R 0 r₀ a (⟨R z Q, m1⟩ + (z + a)⁻¹ • ⟨rieszP R 0 r₀ g, m2⟩) = g := by
    rw [map_add, map_smul, e1, e2]
    show z • (R z Q + (z + a)⁻¹ • rieszP R 0 r₀ g) - (z • R z Q - Q + (z + a)⁻¹ • (-a) • rieszP R 0 r₀ g)
      = g
    have e3 : Q + rieszP R 0 r₀ g = g := by
      rw [hQ, sub_apply, one_apply_eq_self, sub_add_cancel]
    have e4 : z • (z + a)⁻¹ • rieszP R 0 r₀ g - (z + a)⁻¹ • (-a) • rieszP R 0 r₀ g =
        rieszP R 0 r₀ g := by
      rw [smul_smul, smul_smul, ← sub_smul]
      have : z * (z + a)⁻¹ - (z + a)⁻¹ * -a = 1 := by field_simp; ring
      rw [this, one_smul]
    rw [smul_add]
    calc z • R z Q + z • (z + a)⁻¹ • rieszP R 0 r₀ g -
          (z • R z Q - Q + (z + a)⁻¹ • (-a) • rieszP R 0 r₀ g) =
          Q + (z • (z + a)⁻¹ • rieszP R 0 r₀ g - (z + a)⁻¹ • (-a) • rieszP R 0 r₀ g) := by abel
      _ = g := by rw [e4, e3]
  have h1 := HA.left z hzA (⟨R z Q, m1⟩ + (z + a)⁻¹ • ⟨rieszP R 0 r₀ g, m2⟩)
  rw [hx] at h1
  rw [h1]
  show R z Q + (z + a)⁻¹ • rieszP R 0 r₀ g = _
  rw [hQ]
  rfl

/-- **Semigroup kernel, Fourier transform and Laplace transform** of a sectorial operator with finitely
many positive eigenvalues `λ_j` whose Riesz projections `P_j` add up to the projection of a circle that
encloses the whole spectrum in `Re z > −c`. The function `K(t) = e^{tT}(1 − ΣP_j)` for `t > 0`,
`−Σe^{λ_jt}P_j` for `t < 0` is Bochner integrable with Fourier transform `(iτ − T)^{-1}`, it is the only
integrable function with this property, and `(z − T)^{-1} = ∫_0^∞e^{−zt}K(t)dt + Σ_jP_j/(z − λ_j)`. -/
theorem laplace_package {U : Set ℂ} {R : ℂ → E →L[ℂ] E} {ωs θ M : ℝ}
    (hS : IsSectorial T U R ωs θ M) {c₀ : ℂ} {r₀ c : ℝ} (hr₀ : 0 < r₀) (hcirc : sphere c₀ r₀ ⊆ U)
    (hspec : ∀ z : ℂ, -c < z.re → r₀ < dist z c₀ → z ∈ U) (hc : 0 < c) {ι : Type*} (s : Finset ι)
    {lam : ι → ℝ} {P : ι → E →L[ℂ] E} (hlam : ∀ j ∈ s, 0 < lam j)
    (hsum : rieszP R c₀ r₀ = ∑ j ∈ s, P j)
    (heig : ∀ j ∈ s, ∀ x : E, ∃ h : P j x ∈ Dm, T ⟨P j x, h⟩ = (lam j : ℂ) • P j x)
    (himag : ∀ τ : ℝ, (τ : ℂ) * I ∈ U) :
    (∀ K : ℝ → E →L[ℂ] E, Integrable K →
      (∀ τ : ℝ, ∫ t : ℝ, Complex.exp (-((τ : ℂ) * (t : ℂ) * I)) • K t = R ((τ : ℂ) * I)) →
      (∀ᵐ t : ℝ, (0 < t → K t = semigroup R ωs θ t * (1 - ∑ j ∈ s, P j)) ∧
        (t < 0 → K t = -∑ j ∈ s, Real.exp (lam j * t) • P j)) ∧
      ∀ t : ℝ, ContinuousAt K t → (0 < t → K t = semigroup R ωs θ t * (1 - ∑ j ∈ s, P j)) ∧
        (t < 0 → K t = -∑ j ∈ s, Real.exp (lam j * t) • P j)) ∧
    (∃ K : ℝ → E →L[ℂ] E, Integrable K ∧
      ∀ τ : ℝ, ∫ t : ℝ, Complex.exp (-((τ : ℂ) * (t : ℂ) * I)) • K t = R ((τ : ℂ) * I)) ∧
    (∀ z : ℂ, 0 ≤ z.re → z ∈ U → (∀ j ∈ s, z ≠ (lam j : ℂ)) →
      IntegrableOn (fun t : ℝ => Complex.exp (-(z * (t : ℂ))) •
        (semigroup R ωs θ t * (1 - ∑ j ∈ s, P j))) (Ioi 0) ∧
      R z = (∫ t in Ioi (0 : ℝ), Complex.exp (-(z * (t : ℂ))) •
        (semigroup R ωs θ t * (1 - ∑ j ∈ s, P j))) + ∑ j ∈ s, (z - (lam j : ℂ))⁻¹ • P j) ∧
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      ‖semigroup R ωs θ t * (1 - ∑ j ∈ s, P j)‖ ≤ C * Real.exp (-(c - δ) * t) := by
  have hsum' : rieszP R c₀ r₀ = ∑ j : {j // j ∈ s}, P j := by
    rw [hsum]; exact (Finset.sum_coe_sort s P).symm
  have hlam' : ∀ j : {j // j ∈ s}, 0 < lam j := fun j => hlam j j.2
  have heig' : ∀ (j : {j // j ∈ s}) (x : E), ∃ h : P j x ∈ Dm,
      T ⟨P j x, h⟩ = (lam j : ℂ) • P j x := fun j x => heig j j.2 x
  have hconv : ∀ t : ℝ, ∑ j : {j // j ∈ s}, Real.exp (lam j * t) • P j =
      ∑ j ∈ s, Real.exp (lam j * t) • P j := fun t =>
    Finset.sum_coe_sort s (fun j => Real.exp (lam j * t) • P j)
  refine ⟨fun K hK hF => ?_, ?_, fun z hz hzU hzj => ⟨?_, ?_⟩, fun δ hδ => ?_⟩
  · obtain ⟨k1, k2, k3⟩ := kernel_ident_op_of_eigen hS hr₀ hcirc hspec hc himag hlam' hsum' heig' hK hF
    refine ⟨?_, fun t ht => ⟨fun h0 => ?_, fun h0 => ?_⟩⟩
    · filter_upwards [k1] with t ht
      refine ⟨fun h0 => ?_, fun h0 => ?_⟩
      · rw [ht, semigroupKernelOp_pos _ _ _ _ _ _ _ h0, hsum]
      · rw [ht, semigroupKernelOp_neg _ _ _ _ _ _ _ h0, hconv]
    · rw [k2 t h0 ht, hsum]
    · rw [k3 t h0 ht, hconv]
  · refine ⟨semigroupKernelOp R ωs θ c₀ r₀ (fun j : {j // j ∈ s} => lam j) (fun j => P j),
      integrable_semigroupKernelOp hS hr₀ hcirc hspec hc hlam' _, fun τ => ?_⟩
    refine fourier_semigroupKernelOp hS hr₀ hcirc hspec hc hlam' hsum' (himag τ) fun j => ?_
    refine resolvent_comp_of_eigen hS.resolvent (heig' j) (himag τ) fun h0 => ?_
    have hre := congrArg Complex.re h0
    simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self] at hre
    linarith [hlam' j]
  · have h0 := (integrable_exp_mul_causalKernelOp hS hr₀ hcirc hspec (c' := -z.re)
      (by linarith)).integrableOn (s := Ioi 0)
    refine Integrable.mono h0 ?_ ?_
    · have hcont : ContinuousOn (fun t : ℝ => Complex.exp (-(z * (t : ℂ))) •
          (semigroup R ωs θ t * (1 - ∑ j ∈ s, P j))) (Ioi 0) := by
        intro t ht
        have h1 := continuousAt_causalKernelOp hS c₀ r₀ (ne_of_gt ht : (t : ℝ) ≠ 0)
        have h2 : ContinuousAt (fun t : ℝ => semigroup R ωs θ t * (1 - ∑ j ∈ s, P j)) t := by
          refine h1.congr ((eventually_gt_nhds (mem_Ioi.mp ht)).mono fun t' ht' => ?_)
          rw [causalKernelOp_pos _ _ _ _ _ ht', hsum]
        have h3 : ContinuousAt (fun t : ℝ => Complex.exp (-(z * (t : ℂ)))) t := by fun_prop
        exact (h3.smul h2).continuousWithinAt
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [causalKernelOp_pos _ _ _ _ _ ht, hsum, norm_smul, norm_smul, Complex.norm_exp,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_right (le_of_eq ?_) (norm_nonneg _)
      congr 1
      simp
  · have h1 := laplace_formula_op_of_riesz hS hr₀ hcirc hspec hsum' heig'
      (by linarith : -c < z.re) hzU fun j => hzj j j.2
    rw [h1, hsum]
    congr 1
    exact Finset.sum_coe_sort s (fun j => (z - (lam j : ℂ))⁻¹ • P j)
  · obtain ⟨C, hC, h1⟩ := norm_semigroup_comp_one_sub_rieszP_le hS hr₀ hcirc hspec hδ
    refine ⟨C, hC, fun t ht => ?_⟩
    rw [← hsum]
    exact h1 t ht

/-- The causal exponential `1_{t>0}e^{−at}v` is integrable with Fourier transform `(iτ + a)^{-1}v`. -/
lemma causal_exponential {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {a : ℝ} (ha : 0 < a) (v : V) :
    Integrable (fun t : ℝ => if 0 < t then Real.exp (-(a * t)) • v else 0) ∧
      ∀ τ : ℝ, ∫ t : ℝ, Complex.exp (-((τ : ℂ) * (t : ℂ) * I)) •
        (if 0 < t then Real.exp (-(a * t)) • v else 0) = ((τ : ℂ) * I + (a : ℂ))⁻¹ • v := by
  have hG' : (fun t : ℝ => if 0 < t then Real.exp (-(a * t)) • v else 0) = (Ioi (0 : ℝ)).indicator
      (fun t => Real.exp (-(a * t)) • v) := by
    funext t
    by_cases ht : 0 < t
    · simp only [ht, ↓reduceIte, indicator_of_mem (mem_Ioi.mpr ht)]
    · simp only [ht, ↓reduceIte, indicator_of_notMem (fun h' => ht (mem_Ioi.mp h'))]
  have hexp : IntegrableOn (fun t : ℝ => Real.exp (-(a * t))) (Ioi 0) := by
    have := integrableOn_exp_mul_Ioi (by linarith : -a < 0) 0
    refine this.congr_fun (fun t _ => by beta_reduce; rw [neg_mul]) measurableSet_Ioi
  refine ⟨?_, fun τ => ?_⟩
  · rw [hG', integrable_indicator_iff measurableSet_Ioi]
    exact hexp.smul_const _
  · have e1 : (fun t : ℝ => Complex.exp (-((τ : ℂ) * (t : ℂ) * I)) •
        (if 0 < t then Real.exp (-(a * t)) • v else 0)) = (Ioi (0 : ℝ)).indicator (fun t : ℝ =>
          Complex.exp (-((τ : ℂ) * I + (a : ℂ)) * (t : ℂ)) • v) := by
      funext t
      by_cases ht : 0 < t
      · rw [indicator_of_mem (mem_Ioi.mpr ht)]
        simp only [ht, ↓reduceIte]
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
        congr 1
        show Complex.exp _ * ((Real.exp (-(a * t)) : ℝ) : ℂ) = _
        rw [Complex.ofReal_exp, ← Complex.exp_add]
        congr 1
        push_cast; ring
      · rw [indicator_of_notMem (fun h' => ht (mem_Ioi.mp h'))]
        simp only [ht, ↓reduceIte, smul_zero]
    rw [e1, integral_indicator measurableSet_Ioi, integral_smul_const]
    congr 1
    have h6 := integral_exp_mul_complex_Ioi (a := -((τ : ℂ) * I + (a : ℂ))) (by simp [ha]) 0
    rw [h6, Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, one_div]

/-- Multiplication by `e^{−iτt}` preserves integrability. -/
lemma integrable_fourier {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {K : ℝ → V} (hK : Integrable K) (τ : ℝ) :
    Integrable (fun t : ℝ => Complex.exp (-((τ : ℂ) * (t : ℂ) * I)) • K t) := by
  refine hK.norm.mono' (((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).smul
    hK.aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
  rw [norm_smul, Complex.norm_exp]
  simp

end Abstract

section Package

variable {ν β a : ℝ} {ω : ℝ → ℝ} {D : ProfileCoupledData ν β a}

/-- **The artificial operator generates an analytic semigroup**: `𝒜 = 𝓛Q − aΠ` is sectorial on its whole
resolvent set, with compact resolvent (Lemma `uc8:laplace`). -/
theorem art_isSectorial (S : FiveModeData ν β a ω D) :
    ∃ (RA : ℂ → H2Space a →L[ℂ] H2Space a) (ωA θA MA : ℝ),
      IsSectorial S.artOp (nonEig S.artOp) RA ωA θA MA ∧ (∀ z, IsCompactOperator (RA z)) ∧
      DifferentiableOn ℂ RA (nonEig S.artOp) ∧ IsOpen (nonEig S.artOp) := by
  have hL := coupledLin_isSectorial_of_resolvent D.ha D.hν1 D.hν2 D.prof.Vm D.prof.Bm
    (D.prof.Cm (ν := ν) (by linarith [D.hν1])) (D.prof.Rm (ν := ν) (by linarith [D.hν1]))
    D.hres_open D.hres
  have hA := artificialLin_isSectorial hL 0 S.centralRad (a : ℂ)
  have hcA : ∀ z, IsCompactOperator (D.res z * Ring.inverse
      (1 - artificialPerturb D.res 0 S.centralRad (a : ℂ) * D.res z)) := fun z =>
    isCompactOperator_mul_of_left (D.hres_cpt z)
  obtain ⟨RA, h1, h2, h3, h4⟩ :=
    isSectorial_nonEig_of_compact hA (hA.sector_sub (add_one_mem_sector hA)) (hcA _)
  exact ⟨RA, _, _, _, h1, h2, h3, h4⟩

/-- The Riesz projection `Π_i = φ_iψ_i` of the mode `i`. -/
noncomputable def projMode (S : FiveModeData ν β a ω D) (i : ModeIdx) : H2Space a →L[ℂ] H2Space a :=
  (S.psi i).smulRight (S.phi i : H2Space a)

/-- The rank-one operator `Φ_jΨ_j` of the augmented operator. -/
noncomputable def projAug (S : FiveModeData ν β a ω D) (j : ModeIdx) : AugSpace a →L[ℂ] AugSpace a :=
  (S.PsiAug j).smulRight (S.PhiAug j)

lemma projMode_eq_rieszP (S : FiveModeData ν β a ω D) (i : ModeIdx) :
    projMode S i = rieszP D.res (S.eig i : ℂ) (S.rad i) :=
  ContinuousLinearMap.ext fun g => (S.hpsi_riesz i g).symm

end Package

section Family

variable {ν : ℝ} {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}

set_option maxHeartbeats 1000000 in
/-- **The artificial operator of a named profile family**: in `Re z ≥ −a/32` its eigenvalues are
`λ_1, λ_2, λ_f`; the circle `|z − λ_f| = λ_f` contains no eigenvalue, encloses these three and no other
one, and its Riesz projection is `Π_1 + Π_2 + Π_f`; `𝒜Π_jx = λ_jΠ_jx`. -/
theorem IsNamed.art_facts (h : IsNamed PF lam) :
    ∃ β₀ : ℝ, ∀ β (hβ : βmin ≤ β), β₀ ≤ β →
      (∀ z, z ∈ nonEig (PF.five β hβ).augLinOp → z ∈ nonEig (PF.five β hβ).artOp) ∧
      (∀ z : ℂ, -(refA ν β / 32) ≤ z.re → (∀ j ∈ unstableModes, z ≠ ((PF.five β hβ).eig j : ℂ)) →
        z ∈ nonEig (PF.five β hβ).augLinOp) ∧
      (∀ j ∈ unstableModes, ∀ x, ∃ hm : projMode (PF.five β hβ) j x ∈
          (ouDomain (PF.coupled β hβ).ha).prod (ouDomain (PF.coupled β hβ).ha),
        (PF.five β hβ).artOp ⟨projMode (PF.five β hβ) j x, hm⟩ =
          ((PF.five β hβ).eig j : ℂ) • projMode (PF.five β hβ) j x) ∧
      (∀ j ∈ unstableModes, ∀ x, ∃ hm : projAug (PF.five β hβ) j x ∈ augDom (PF.coupled β hβ).ha,
        (PF.five β hβ).augLinOp ⟨projAug (PF.five β hβ) j x, hm⟩ =
          ((PF.five β hβ).eig j : ℂ) • projAug (PF.five β hβ) j x) ∧
      ∀ (RA : ℂ → H2Space (refA ν β) →L[ℂ] H2Space (refA ν β)),
        IsResolventOn (PF.five β hβ).artOp (nonEig (PF.five β hβ).artOp) RA →
        DifferentiableOn ℂ RA (nonEig (PF.five β hβ).artOp) → IsOpen (nonEig (PF.five β hβ).artOp) →
        (∀ z, IsCompactOperator (RA z)) →
        rieszP RA (lam .fast β : ℂ) (lam .fast β) =
          ∑ j ∈ unstableModes, projMode (PF.five β hβ) j := by
  obtain ⟨β₁, h1⟩ := h.frozen
  obtain ⟨β₂, h2⟩ := h.unstable_riesz
  refine ⟨max β₁ β₂, fun β hβ hb => ?_⟩
  obtain ⟨hS, haP, hℓ, F⟩ := h1 β hβ ((le_max_left _ _).trans hb)
  obtain ⟨hf0, hcirc, hP, hU⟩ := h2 β hβ ((le_max_right _ _).trans hb)
  have ha0 : 0 < refA ν β := (PF.coupled β hβ).ha
  have he : ∀ i, (PF.five β hβ).eig i = lam i β := h.eig_eq β hβ
  have hA : (PF.five β hβ).artOp = artificialLin (PF.coupled β hβ).linOp (PF.coupled β hβ).res 0
      (refA ν β / 32) (refA ν β : ℂ) := by rw [← h.rad_eq β hβ]; rfl
  have hB : (PF.five β hβ).augLinOp = frozenBComplex (artificialLin (PF.coupled β hβ).linOp
      (PF.coupled β hβ).res 0 (refA ν β / 32) (refA ν β : ℂ)) (PF.five β hβ).ellCLM
      ⟨refColAt ν β (refA ν β), (PF.five β hβ).hFa_dom⟩ (Dyn.refP ν β : ℂ) := by
    rw [← h.rad_eq β hβ]; rfl
  have hsub : ∀ z, z ∈ nonEig (PF.five β hβ).augLinOp → z ∈ nonEig (PF.five β hβ).artOp := by
    intro z hz
    by_contra hne
    rw [hA] at hne
    rw [hB] at hz
    exact (F.spec_aug z).mpr (Or.inl hne) hz
  have hright : ∀ z : ℂ, -(refA ν β / 32) ≤ z.re →
      (∀ j ∈ unstableModes, z ≠ ((PF.five β hβ).eig j : ℂ)) → z ∈ nonEig (PF.five β hβ).augLinOp := by
    intro z hz hj
    by_contra hne
    rw [hB] at hne
    obtain ⟨j, hj1, hj2⟩ := (F.spec_right z hz).mp hne
    exact hj j hj1 (by rw [he]; exact hj2)
  have hpos : ∀ j ∈ unstableModes, 0 < (PF.five β hβ).eig j := (PF.five β hβ).heig_pos
  have hdist : ∀ j ∈ unstableModes, dist ((PF.five β hβ).eig j : ℂ) (lam .fast β : ℂ) < lam .fast β :=
    fun j hj => by rw [he]; exact F.unstable.2.1 j hj
  refine ⟨hsub, hright, fun j hj x => ?_, fun j hj x => ?_, fun RA HA hdA hUA hcA => ?_⟩
  · refine ⟨Submodule.smul_mem _ _ ((PF.five β hβ).phi j).2, ?_⟩
    have e : (⟨projMode (PF.five β hβ) j x, Submodule.smul_mem _ _ ((PF.five β hβ).phi j).2⟩ :
        (ouDomain (PF.coupled β hβ).ha).prod (ouDomain (PF.coupled β hβ).ha)) =
        (PF.five β hβ).psi j x • (PF.five β hβ).phi j := rfl
    rw [e, map_smul, artOp_phi (PF.five β hβ) hj, smul_comm]
    rfl
  · obtain ⟨⟨hΦ, eΦ⟩, -⟩ := (five_spectral (PF.five β hβ) haP hℓ).2.2.2 j hj
    refine ⟨Submodule.smul_mem _ _ hΦ, ?_⟩
    have e : (⟨projAug (PF.five β hβ) j x, Submodule.smul_mem _ _ hΦ⟩ :
        augDom (PF.coupled β hβ).ha) =
        (PF.five β hβ).PsiAug j x • ⟨(PF.five β hβ).PhiAug j, hΦ⟩ := rfl
    rw [e, map_smul, eΦ, smul_comm]
    rfl
  · have hcircA : sphere (lam .fast β : ℂ) (lam .fast β) ⊆ nonEig (PF.five β hβ).artOp :=
      fun z hz => hsub z (hcirc hz)
    refine ContinuousLinearMap.ext fun g => ?_
    rw [sum_apply]
    have hinj : ∀ i ∈ unstableModes, ∀ j ∈ unstableModes, ((PF.five β hβ).eig i : ℂ) =
        ((PF.five β hβ).eig j : ℂ) → i = j := by
      intro i hi j hj hij
      by_contra hne
      have h3 := (PF.five β hβ).hdisj i j hne
      have h4 : (PF.five β hβ).eig i = (PF.five β hβ).eig j := Complex.ofReal_injective hij
      rw [h4, sub_self, abs_zero] at h3
      linarith [(PF.five β hβ).hrad_pos i, (PF.five β hβ).hrad_pos j]
    refine (rieszP_eq_sum_of_simple HA hUA hdA hcA hf0 hcircA unstableModes
      (lam := fun j => ((PF.five β hβ).eig j : ℂ)) hinj hdist ?_
      (fun j hj => artOp_phi (PF.five β hβ) hj) ?_ (Ψ := (PF.five β hβ).psi) ?_
      (fun j _ => by rw [(PF.five β hβ).hbiorth]; exact ite_eq_left rfl) g)
    · intro u μ hu0 hu hμ
      have hre : -(refA ν β / 32) ≤ μ.re := by
        have h3 := (Complex.abs_re_le_norm (μ - (lam .fast β : ℂ)))
        rw [← dist_eq_norm, Complex.sub_re, Complex.ofReal_re] at h3
        have h4 := (abs_lt.mp (lt_of_le_of_lt h3 hμ)).1
        linarith
      by_contra hne
      push Not at hne
      have h5 := hsub μ (hright μ hre fun j hj => hne j hj)
      exact hu0 (h5 u hu)
    · intro j hj u hu
      have hza : ((PF.five β hβ).eig j : ℂ) ≠ -(refA ν β : ℂ) := by
        intro h3
        have h4 : (PF.five β hβ).eig j = -(refA ν β) := by exact_mod_cast h3
        linarith [hpos j hj]
      obtain ⟨-, h3, -⟩ := art_eigen_cases (PF.coupled β hβ).hres (PF.coupled β hβ).hres_open
        (PF.coupled β hβ).hres_diff (PF.five β hβ).hcentralRad_pos (PF.five β hβ).hcentralCirc hu hza
      have h4 := rieszP_eigen_in (PF.coupled β hβ).hres ((PF.five β hβ).hrad_pos j).le
        ((PF.five β hβ).hcirc j) ((PF.coupled β hβ).hres_diff.continuousOn.mono ((PF.five β hβ).hcirc j))
        u h3 (by rw [dist_self]; exact (PF.five β hβ).hrad_pos j)
      exact ⟨(PF.five β hβ).psi j u, by rw [← (PF.five β hβ).hpsi_riesz j u, h4]⟩
    · intro j hj u
      exact art_row (PF.coupled β hβ).hres (PF.five β hβ).hcentralRad_pos.le
        (PF.five β hβ).hcentralCirc
        ((PF.coupled β hβ).hres_diff.continuousOn.mono (PF.five β hβ).hcentralCirc) _
        (psi_linOp (PF.five β hβ) j) (by
          rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
          exact (PF.five β hβ).hcentral_out j hj) u

set_option maxHeartbeats 4000000 in
/-- **Lemma `uc8:laplace` (Analytic semigroup, causal kernel, Laplace transform)** for a named profile
family. For all large `β`, with `𝒜 = 𝓛Q − aΠ`, the augmented operator `B` and `Π_i = φ_iψ_i`,
`i ∈ {1, 2, f}`:

* `𝒜` and `B` generate analytic semigroups `e^{𝒜t}`, `e^{Bt}`: they are sectorial on their resolvent sets
  (`R_𝒜(z) = (z − 𝒜)^{-1}`, `R_B(z) = (z − B)^{-1}`);
* let `K_Q` be the reduced kernel of Corollary `frozenallv4:kernel`, the Bochner integrable inverse Fourier
  transform of `R_Q(iτ)` (it exists), and `K_𝒜(t) = K_Q(t) + 1_{t>0}e^{−at}Π`. For almost all `t` and at
  every point of continuity, `K_𝒜(t) = e^{𝒜t}(I − Π_1 − Π_2 − Π_f)` if `t > 0` and `−Σ_ie^{λ_it}Π_i` if
  `t < 0`;
* the augmented state kernel `𝖪`, the integrable inverse Fourier transform of `(iτ − B)^{-1}` (it exists), is
  `e^{Bt}P^−` for `t > 0` and `−Σ_ie^{λ_it}Φ_iΨ_i` for `t < 0`;
* for `Re z ≥ 0`, `z ∉ {λ_1, λ_2, λ_f}`, the point `z` lies in both resolvent sets, the integrals converge
  absolutely in operator norm, and `(uc8:laplaceformula)` holds:
  `(z − 𝒜)^{-1} = ∫_0^∞e^{−zt}K_𝒜(t)dt + Σ_iΠ_i/(z − λ_i)`,
  `(z − B)^{-1} = ∫_0^∞e^{−zt}𝖪(t)dt + Σ_iΦ_iΨ_i/(z − λ_i)`; in every other norm in which the kernel has an
  integrable bound `κ(t)`, `∫_0^∞|e^{−zt}|κ(t)dt < ∞`;
* both causal kernels decay like `e^{−(a/32 − δ)t}` for every `δ > 0`. -/
theorem IsNamed.uc8_laplace (h : IsNamed PF lam) :
    ∃ β₀ : ℝ, ∀ β (hβ : βmin ≤ β), β₀ ≤ β →
      ∃ (RA : ℂ → H2Space (refA ν β) →L[ℂ] H2Space (refA ν β)) (ωA θA MA : ℝ),
        IsSectorial (PF.five β hβ).artOp (nonEig (PF.five β hβ).artOp) RA ωA θA MA ∧
        IsSectorial (PF.five β hβ).augLinOp (nonEig (PF.five β hβ).augLinOp) (PF.five β hβ).resB
          (PF.five β hβ).ωB (PF.five β hβ).θB (PF.five β hβ).MB ∧
        -- the field kernel
        (∀ KQ KA : ℝ → H2Space (refA ν β) →L[ℂ] H2Space (refA ν β), Integrable KQ →
          (∀ τ : ℝ, ∫ t : ℝ, Complex.exp (-((τ : ℂ) * (t : ℂ) * I)) • KQ t =
            SpecChain.reducedRes (PF.coupled β hβ).res (refA ν β / 32) ((τ : ℂ) * I)) →
          KA = (fun t => KQ t + if 0 < t then
            Real.exp (-(refA ν β * t)) • (PF.five β hβ).projCentral else 0) →
          (∀ᵐ t : ℝ, (0 < t → KA t = semigroup RA ωA θA t *
              (1 - ∑ j ∈ unstableModes, projMode (PF.five β hβ) j)) ∧
            (t < 0 → KA t = -∑ j ∈ unstableModes,
              Real.exp ((PF.five β hβ).eig j * t) • projMode (PF.five β hβ) j)) ∧
          ∀ t : ℝ, ContinuousAt KQ t → (0 < t → KA t = semigroup RA ωA θA t *
              (1 - ∑ j ∈ unstableModes, projMode (PF.five β hβ) j)) ∧
            (t < 0 → KA t = -∑ j ∈ unstableModes,
              Real.exp ((PF.five β hβ).eig j * t) • projMode (PF.five β hβ) j)) ∧
        (∃ KQ : ℝ → H2Space (refA ν β) →L[ℂ] H2Space (refA ν β), Integrable KQ ∧
          ∀ τ : ℝ, ∫ t : ℝ, Complex.exp (-((τ : ℂ) * (t : ℂ) * I)) • KQ t =
            SpecChain.reducedRes (PF.coupled β hβ).res (refA ν β / 32) ((τ : ℂ) * I)) ∧
        -- the augmented state kernel
        (∀ KB : ℝ → AugSpace (refA ν β) →L[ℂ] AugSpace (refA ν β), Integrable KB →
          (∀ τ : ℝ, ∫ t : ℝ, Complex.exp (-((τ : ℂ) * (t : ℂ) * I)) • KB t =
            (PF.five β hβ).resB ((τ : ℂ) * I)) →
          (∀ᵐ t : ℝ, (0 < t → KB t = (PF.five β hβ).augSemigroup t * (PF.five β hβ).projStable) ∧
            (t < 0 → KB t = -∑ j ∈ unstableModes,
              Real.exp ((PF.five β hβ).eig j * t) • projAug (PF.five β hβ) j)) ∧
          ∀ t : ℝ, ContinuousAt KB t →
            (0 < t → KB t = (PF.five β hβ).augSemigroup t * (PF.five β hβ).projStable) ∧
            (t < 0 → KB t = -∑ j ∈ unstableModes,
              Real.exp ((PF.five β hβ).eig j * t) • projAug (PF.five β hβ) j)) ∧
        (∃ KB : ℝ → AugSpace (refA ν β) →L[ℂ] AugSpace (refA ν β), Integrable KB ∧
          ∀ τ : ℝ, ∫ t : ℝ, Complex.exp (-((τ : ℂ) * (t : ℂ) * I)) • KB t =
            (PF.five β hβ).resB ((τ : ℂ) * I)) ∧
        -- `(uc8:laplaceformula)`
        (∀ z : ℂ, 0 ≤ z.re → (∀ j ∈ unstableModes, z ≠ ((PF.five β hβ).eig j : ℂ)) →
          (z ∈ nonEig (PF.five β hβ).artOp ∧
            IntegrableOn (fun t : ℝ => Complex.exp (-(z * (t : ℂ))) • (semigroup RA ωA θA t *
              (1 - ∑ j ∈ unstableModes, projMode (PF.five β hβ) j))) (Ioi 0) ∧
            RA z = (∫ t in Ioi (0 : ℝ), Complex.exp (-(z * (t : ℂ))) • (semigroup RA ωA θA t *
                (1 - ∑ j ∈ unstableModes, projMode (PF.five β hβ) j))) +
              ∑ j ∈ unstableModes, (z - ((PF.five β hβ).eig j : ℂ))⁻¹ • projMode (PF.five β hβ) j) ∧
          (z ∈ nonEig (PF.five β hβ).augLinOp ∧
            IntegrableOn (fun t : ℝ => Complex.exp (-(z * (t : ℂ))) •
              ((PF.five β hβ).augSemigroup t * (PF.five β hβ).projStable)) (Ioi 0) ∧
            (PF.five β hβ).resB z = (∫ t in Ioi (0 : ℝ), Complex.exp (-(z * (t : ℂ))) •
                ((PF.five β hβ).augSemigroup t * (PF.five β hβ).projStable)) +
              ∑ j ∈ unstableModes, (z - ((PF.five β hβ).eig j : ℂ))⁻¹ • projAug (PF.five β hβ) j) ∧
          ∀ κ : ℝ → ℝ, IntegrableOn κ (Ioi 0) →
            IntegrableOn (fun t : ℝ => ‖Complex.exp (-(z * (t : ℂ)))‖ * κ t) (Ioi 0)) ∧
        -- exponential decay
        ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
          ‖semigroup RA ωA θA t * (1 - ∑ j ∈ unstableModes, projMode (PF.five β hβ) j)‖ ≤
              C * Real.exp (-(refA ν β / 32 - δ) * t) ∧
            ‖(PF.five β hβ).augSemigroup t * (PF.five β hβ).projStable‖ ≤
              C * Real.exp (-(refA ν β / 32 - δ) * t) := by
  obtain ⟨β₁, h1⟩ := h.art_facts
  obtain ⟨β₂, h2⟩ := h.unstable_riesz
  obtain ⟨β₃, h3⟩ := h.named.five
  refine ⟨max β₁ (max β₂ β₃), fun β hβ hb => ?_⟩
  simp only [max_le_iff] at hb
  obtain ⟨b1, b2, b3⟩ := hb
  obtain ⟨hsub, hright, heA, heB, hRA⟩ := h1 β hβ b1
  obtain ⟨hf0, hcirc, hP, hU⟩ := h2 β hβ b2
  have hS := (h3 β b3).2 (PF.coupled β hβ)
  have ha0 : 0 < refA ν β := (PF.coupled β hβ).ha
  have hc : 0 < refA ν β / 32 := by linarith
  have hpos : ∀ j ∈ unstableModes, 0 < (PF.five β hβ).eig j := (PF.five β hβ).heig_pos
  obtain ⟨RA, ωA, θA, MA, hSA, hcA, hdA, hUA⟩ := art_isSectorial (PF.five β hβ)
  have hre0 : ∀ τ : ℝ, ((τ : ℂ) * I).re = 0 := fun τ => by simp
  have himB : ∀ τ : ℝ, (τ : ℂ) * I ∈ nonEig (PF.five β hβ).augLinOp := fun τ =>
    hright _ (by rw [hre0]; linarith) fun j hj h0 => by
      have := congrArg Complex.re h0
      rw [hre0, Complex.ofReal_re] at this
      linarith [hpos j hj]
  have himA : ∀ τ : ℝ, (τ : ℂ) * I ∈ nonEig (PF.five β hβ).artOp := fun τ => hsub _ (himB τ)
  have himL : ∀ τ : ℝ, (τ : ℂ) * I ∈ nonEig (PF.coupled β hβ).linOp := fun τ => by
    by_contra hne
    obtain ⟨i, hi⟩ := (hS.spec _ (by rw [hre0]; linarith)).mp hne
    have := congrArg Complex.re hi
    rw [hre0, Complex.ofReal_re] at this
    have f1 := hS.weak_neg
    have f2 := hS.amp_pos
    have f3 := hS.frame1_gt
    have f4 := hS.frame12
    have f5 := hS.frame2_fast
    cases i <;> linarith
  have PA := laplace_package hSA hf0 (fun z hz => hsub z (hcirc hz)) (c := refA ν β / 32)
    (fun z hz hd => hsub z (hU z hz hd)) hc unstableModes hpos (hRA RA hSA.resolvent hdA hUA hcA) heA himA
  have hPB : rieszP (PF.five β hβ).resB (lam .fast β : ℂ) (lam .fast β) =
      ∑ j ∈ unstableModes, projAug (PF.five β hβ) j := hP
  have PB := laplace_package (PF.five β hβ).hresB hf0 hcirc (c := refA ν β / 32) hU hc unstableModes
    hpos hPB heB himB
  obtain ⟨a1, ⟨K₀, hK₀, hF₀⟩, a3, a4⟩ := PA
  obtain ⟨c1, c2, c3, c4⟩ := PB
  -- the resolvent split on the imaginary axis
  have hsplit : ∀ τ : ℝ, RA ((τ : ℂ) * I) =
      SpecChain.reducedRes (PF.coupled β hβ).res (refA ν β / 32) ((τ : ℂ) * I) +
        ((τ : ℂ) * I + (refA ν β : ℂ))⁻¹ • (PF.five β hβ).projCentral := by
    intro τ
    have hS₀ := (PF.five β hβ).hcentralCirc
    have hr₀ := (PF.five β hβ).hcentralRad_pos
    have h5 := art_resolvent_split (PF.coupled β hβ).hres (PF.coupled β hβ).hres_open
      (PF.coupled β hβ).hres_diff hr₀ hS₀ (a := (refA ν β : ℂ)) hSA.resolvent (himL τ) (himA τ) (by
        intro h0
        have := congrArg Complex.re h0
        rw [Complex.add_re, hre0, Complex.ofReal_re, Complex.zero_re] at this
        linarith)
    rw [SpecChain.reducedRes_eq_mul_Q (PF.coupled β hβ).hres hc (by rw [← h.rad_eq β hβ]; exact hS₀)
      ((PF.coupled β hβ).hres_diff.continuousOn.mono (by rw [← h.rad_eq β hβ]; exact hS₀)) (himL τ),
      h5, h.rad_eq β hβ]
    show _ = _ + _ • rieszP (PF.coupled β hβ).res 0 (PF.five β hβ).centralRad
    rw [h.rad_eq β hβ]
  -- the central exponential
  obtain ⟨G, hG⟩ : ∃ G : ℝ → H2Space (refA ν β) →L[ℂ] H2Space (refA ν β), G = fun t => if 0 < t then
      Real.exp (-(refA ν β * t)) • (PF.five β hβ).projCentral else 0 := ⟨_, rfl⟩
  obtain ⟨hGi, hGF⟩ : Integrable G ∧ ∀ τ : ℝ, ∫ t : ℝ, Complex.exp (-((τ : ℂ) * (t : ℂ) * I)) • G t =
      ((τ : ℂ) * I + (refA ν β : ℂ))⁻¹ • (PF.five β hβ).projCentral := by
    rw [hG]; exact causal_exponential ha0 _
  refine ⟨RA, ωA, θA, MA, hSA, (PF.five β hβ).hresB, fun KQ KA hKQ hFQ hKA => ?_, ?_, c1, c2,
    fun z hz hzj => ⟨?_, ?_, fun κ hκ => ?_⟩, fun δ hδ => ?_⟩
  · -- `K_𝒜 = K_Q + 1_{t>0}e^{−at}Π`
    have hKA' : KA = fun t => KQ t + G t := by rw [hKA, hG]
    have hKi : Integrable KA := by rw [hKA']; exact hKQ.add hGi
    have hKF : ∀ τ : ℝ, ∫ t : ℝ, Complex.exp (-((τ : ℂ) * (t : ℂ) * I)) • KA t =
        RA ((τ : ℂ) * I) := by
      intro τ
      rw [hsplit τ, ← hFQ τ, ← hGF τ, hKA']
      refine Eq.trans ?_ (integral_add (integrable_fourier hKQ τ) (integrable_fourier hGi τ))
      exact integral_congr_ae (Eventually.of_forall fun t => smul_add _ _ _)
    obtain ⟨d1, d2⟩ := a1 KA hKi hKF
    refine ⟨d1, fun t ht => ?_⟩
    by_cases h0 : t = 0
    · subst h0
      exact ⟨fun h' => absurd h' (lt_irrefl _), fun h' => absurd h' (lt_irrefl _)⟩
    · refine d2 t ?_
      rw [hKA']
      refine ht.add ?_
      rcases lt_or_gt_of_ne h0 with h0 | h0
      · refine (continuousAt_const (y := (0 : H2Space (refA ν β) →L[ℂ] H2Space (refA ν β)))).congr
          ((eventually_lt_nhds h0).mono fun t' ht' => ?_)
        rw [hG]; simp only [not_lt.mpr ht'.le, ↓reduceIte]
      · have h7 : ContinuousAt (fun t : ℝ => Real.exp (-(refA ν β * t)) •
            (PF.five β hβ).projCentral) t := by fun_prop
        refine h7.congr ((eventually_gt_nhds h0).mono fun t' ht' => ?_)
        rw [hG]; simp only [ht', ↓reduceIte]
  · -- existence of the reduced kernel
    refine ⟨fun t => K₀ t - G t, hK₀.sub hGi, fun τ => ?_⟩
    have e : ∫ t : ℝ, Complex.exp (-((τ : ℂ) * (t : ℂ) * I)) • (K₀ t - G t) =
        (∫ t : ℝ, Complex.exp (-((τ : ℂ) * (t : ℂ) * I)) • K₀ t) -
          ∫ t : ℝ, Complex.exp (-((τ : ℂ) * (t : ℂ) * I)) • G t := by
      refine Eq.trans ?_ (integral_sub (integrable_fourier hK₀ τ) (integrable_fourier hGi τ))
      exact integral_congr_ae (Eventually.of_forall fun t => smul_sub _ _ _)
    exact e.trans ((congrArg₂ (fun x y => x - y) (hF₀ τ) (hGF τ)).trans (by
      rw [hsplit, add_sub_cancel_right]))
  · have hzB := hright z (by linarith) hzj
    exact ⟨hsub z hzB, a3 z hz (hsub z hzB) hzj⟩
  · have hzB := hright z (by linarith) hzj
    exact ⟨hzB, c3 z hz hzB hzj⟩
  · refine Integrable.mono' hκ.norm ?_ ?_
    · exact ((by fun_prop : Continuous fun t : ℝ =>
        ‖Complex.exp (-(z * (t : ℂ)))‖).aestronglyMeasurable).mul hκ.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : (0 : ℝ) < t := ht
      rw [norm_mul, norm_norm, Complex.norm_exp]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [Real.exp_le_one_iff]
      have : (-(z * (t : ℂ))).re = -(z.re * t) := by simp
      rw [this]
      have := mul_nonneg hz ht0.le
      linarith
  · obtain ⟨C₁, hC₁, e1⟩ := a4 δ hδ
    obtain ⟨C₂, hC₂, e2⟩ := c4 δ hδ
    refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, fun t ht => ⟨?_, ?_⟩⟩
    · exact (e1 t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    · exact (e2 t ht).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

end Family

end ThermoBlowup.Modes
