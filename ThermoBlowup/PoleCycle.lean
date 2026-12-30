import ThermoBlowup.RieszProj
import ThermoBlowup.BasisTrace
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Riesz projections along the boundary of a region

* `finite_eigen`: a compact operator has finitely many eigenvalues outside a disc about zero;
* `exists_radius`: for an operator with compact resolvent there are large circles in the resolvent set;
* `Cycle`, `IsBoundary`: finite families of closed `C¹` curves, and the positively oriented boundary of a bounded region
  (total winding number one inside and zero outside);
* `Gen`: generalized eigenvectors of an operator with domain;
* **`cycle_proj_package`**: `P = (2πi)⁻¹∮_{∂𝒰}(z − T)⁻¹dz` is a projection of finite rank, and its range is spanned by
  the generalized eigenvectors of `T` with eigenvalue in `𝒰`.
-/

open Set Filter Topology MeasureTheory Metric Complex
open scoped Real

namespace ThermoBlowup.PoleCycle

section Compact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **A compact operator has finitely many eigenvalues `κ` with `|κ| ≥ δ`.** -/
theorem finite_eigen {K : E →L[ℂ] E} (hK : IsCompactOperator K) {δ : ℝ} (hδ : 0 < δ) :
    {κ : ℂ | δ ≤ ‖κ‖ ∧ ∃ u : E, u ≠ 0 ∧ K u = κ • u}.Finite := by
  by_contra hinf
  have hinf' : {κ : ℂ | δ ≤ ‖κ‖ ∧ ∃ u : E, u ≠ 0 ∧ K u = κ • u}.Infinite := hinf
  let κ : ℕ → ℂ := fun n => (hinf'.natEmbedding _ n : ℂ)
  have hκinj : Function.Injective κ := fun m n h => (hinf'.natEmbedding _).injective (Subtype.ext h)
  have hκ : ∀ n, δ ≤ ‖κ n‖ ∧ ∃ u : E, u ≠ 0 ∧ K u = κ n • u := fun n => (hinf'.natEmbedding _ n).2
  choose hκ1 u hu0 hu using hκ
  have hli : LinearIndependent ℂ u :=
    Module.End.eigenvectors_linearIndependent' (K : E →ₗ[ℂ] E) κ hκinj u fun n =>
      ⟨Module.End.mem_eigenspace_iff.mpr (hu n), hu0 n⟩
  let F : ℕ → Submodule ℂ E := fun n => Submodule.span ℂ (u '' {i | i < n})
  have hFfin : ∀ n, FiniteDimensional ℂ (F n) := fun n =>
    FiniteDimensional.span_of_finite ℂ ((Set.finite_lt_nat n).image u)
  have hFmono : Monotone F := fun m n hmn =>
    Submodule.span_mono (image_mono fun i (hi : i < m) => lt_of_lt_of_le hi hmn)
  have huF : ∀ n, u n ∈ F (n + 1) := fun n => Submodule.subset_span ⟨n, Nat.lt_succ_self n, rfl⟩
  have hunF : ∀ n, u n ∉ F n := fun n => by
    have h1 := hli.notMem_span_image (s := {i | i < n}) (x := n) (by simp)
    exact h1
  have hKF : ∀ n, ∀ w ∈ F n, K w ∈ F n := fun n w hw => by
    refine Submodule.span_induction (p := fun x _ => K x ∈ F n) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨i, hi, rfl⟩
      rw [hu]; exact (F n).smul_mem _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · rw [map_zero]; exact (F n).zero_mem
    · intro x y _ _ hx hy; rw [map_add]; exact (F n).add_mem hx hy
    · intro c x _ hx; rw [map_smul]; exact (F n).smul_mem _ hx
  -- the almost orthogonal sequence
  have hy : ∀ n, ∃ y : E, ‖y‖ = 1 ∧ y ∈ F (n + 1) ∧ K y - κ n • y ∈ F n ∧ ∀ g ∈ F n, 1 / 2 ≤ ‖y - g‖ := fun n => by
    have hcl : IsClosed (F n : Set E) := (F n).closed_of_finiteDimensional
    have hne : (F n : Set E).Nonempty := ⟨0, (F n).zero_mem⟩
    have hd : 0 < infDist (u n) (F n) := (hcl.notMem_iff_infDist_pos hne).mp (hunF n)
    obtain ⟨f, hf, hdf⟩ := (infDist_lt_iff hne).mp (by linarith : infDist (u n) (F n) < 2 * infDist (u n) (F n))
    rw [dist_eq_norm] at hdf
    have hpos : 0 < ‖u n - f‖ := by
      rw [norm_pos_iff, sub_ne_zero]; rintro h; exact hunF n (h ▸ hf)
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ‖u n - f‖ := ⟨_, rfl⟩
    rw [← hr] at hpos hdf
    refine ⟨((r⁻¹ : ℝ) : ℂ) • (u n - f), ?_, ?_, ?_, fun g hg => ?_⟩
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← hr, inv_mul_cancel₀ hpos.ne']
    · exact (F (n + 1)).smul_mem _ ((F (n + 1)).sub_mem (huF n) (hFmono (Nat.le_succ n) hf))
    · have h1 : K (((r⁻¹ : ℝ) : ℂ) • (u n - f)) - κ n • (((r⁻¹ : ℝ) : ℂ) • (u n - f)) =
          ((r⁻¹ : ℝ) : ℂ) • (κ n • f - K f) := by
        rw [map_smul, map_sub, hu]; module
      rw [h1]
      exact (F n).smul_mem _ ((F n).sub_mem ((F n).smul_mem _ hf) (hKF n f hf))
    · have hrc : ((r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      have h1 : ((r⁻¹ : ℝ) : ℂ) • (u n - f) - g = ((r⁻¹ : ℝ) : ℂ) • (u n - (f + (r : ℂ) • g)) := by
        rw [smul_sub, smul_sub, smul_add, smul_smul]
        push_cast; rw [inv_mul_cancel₀ hrc, one_smul]; abel
      rw [h1, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h2 : infDist (u n) (F n) ≤ ‖u n - (f + (r : ℂ) • g)‖ := by
        rw [← dist_eq_norm]
        exact infDist_le_dist_of_mem ((F n).add_mem hf ((F n).smul_mem _ hg))
      rw [inv_mul_eq_div, le_div_iff₀ hpos]
      linarith
  choose y hy1 hy2 hy3 hy4 using hy
  have hsep : ∀ m n, m < n → δ / 2 ≤ ‖K (y n) - K (y m)‖ := fun m n hmn => by
    have hκ0 : κ n ≠ 0 := norm_pos_iff.mp (hδ.trans_le (hκ1 n))
    have h1 : K (y m) ∈ F n := by
      have h2 : K (y m) = (K (y m) - κ m • y m) + κ m • y m := by abel
      have h3 : y m ∈ F n := hFmono (Nat.succ_le_of_lt hmn) (hy2 m)
      rw [h2]; exact (F n).add_mem (hFmono hmn.le (hy3 m)) ((F n).smul_mem _ h3)
    have h4 : K (y n) - K (y m) = κ n • (y n - (κ n)⁻¹ • (K (y m) - (K (y n) - κ n • y n))) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hκ0, one_smul]; abel
    rw [h4, norm_smul]
    have h5 := hy4 n _ ((F n).smul_mem (κ n)⁻¹ ((F n).sub_mem h1 (hy3 n)))
    calc δ / 2 = δ * (1 / 2) := by ring
      _ ≤ ‖κ n‖ * ‖y n - (κ n)⁻¹ • (K (y m) - (K (y n) - κ n • y n))‖ :=
          mul_le_mul (hκ1 n) h5 (by norm_num) (norm_nonneg _)
  obtain ⟨S, hS, hSs⟩ := hK.image_closedBall_subset_compact (𝕜₁ := ℂ) (f := (K : E →ₗ[ℂ] E)) 1
  obtain ⟨w, -, φ, hφ, hlim⟩ := hS.tendsto_subseq (x := fun n => K (y n)) fun n =>
    hSs ⟨y n, by rw [mem_closedBall_zero_iff, hy1], rfl⟩
  have hc := hlim.cauchySeq
  rw [Metric.cauchySeq_iff'] at hc
  obtain ⟨N, hN⟩ := hc (δ / 2) (by positivity)
  have h1 := hN (N + 1) (Nat.le_succ N)
  rw [dist_eq_norm] at h1
  exact absurd (hsep (φ N) (φ (N + 1)) (hφ (Nat.lt_succ_self N))) (not_le.mpr h1)

variable [CompleteSpace E] {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {R : ℂ → E →L[ℂ] E}

/-- **Large circles in the resolvent set** of an operator with compact resolvent. -/
theorem exists_radius (H : IsResolventOn T (nonEig T) R) {s : ℂ} (hs : s ∈ nonEig T)
    (hc : IsCompactOperator (R s)) (R₀ : ℝ) : ∃ ρ : ℝ, R₀ < ρ ∧ 0 < ρ ∧ sphere (0 : ℂ) ρ ⊆ nonEig T := by
  obtain ⟨r₁, hr₁⟩ : ∃ r₁, r₁ = max R₀ 0 := ⟨_, rfl⟩
  have hr0 : 0 ≤ r₁ := by rw [hr₁]; exact le_max_right _ _
  have hfin := finite_eigen hc (δ := (‖s‖ + (r₁ + 1))⁻¹) (by positivity)
  have hfin2 : {lam : ℂ | ‖lam‖ ≤ r₁ + 1 ∧ lam ∉ nonEig T}.Finite := by
    refine Set.Finite.of_finite_image (f := fun lam => (s - lam)⁻¹) (hfin.subset ?_) ?_
    · rintro _ ⟨lam, ⟨h1, h2⟩, rfl⟩
      have h3 : ∃ v : D, T v = lam • (v : E) ∧ (v : E) ≠ 0 := by
        by_contra h4; push Not at h4; exact h2 h4
      obtain ⟨v, hv1, hv2⟩ := h3
      have hne : s ≠ lam := by rintro rfl; exact h2 hs
      refine ⟨?_, v, hv2, ?_⟩
      swap
      · have h5 := H.apply_eigen hs v hv1
        rw [← h5, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul, h5]
      rw [norm_inv]
      refine inv_anti₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) ?_
      exact (norm_sub_le _ _).trans (by linarith)
    · intro x _ y _ hxy
      exact (sub_right_injective (inv_injective hxy))
  have hfin3 := hfin2.image (fun lam : ℂ => ‖lam‖)
  obtain ⟨ρ, hρ1, hρ2⟩ := (Set.Ioo_infinite (show r₁ < r₁ + 1 by linarith)).exists_notMem_finite hfin3
  refine ⟨ρ, lt_of_le_of_lt (by rw [hr₁]; exact le_max_left _ _) hρ1.1, lt_of_le_of_lt hr0 hρ1.1, fun z hz => ?_⟩
  by_contra h
  rw [mem_sphere_zero_iff_norm] at hz
  exact hρ2 ⟨z, ⟨by rw [hz]; exact hρ1.2.le, h⟩, hz⟩

end Compact

/-! ### Finite families of closed curves -/

/-- A finite family of closed `C¹` curves `γ_j : [0, 1] → ℂ`. -/
structure Cycle (m : ℕ) where
  /-- the curves -/
  γ : Fin m → ℝ → ℂ
  /-- the derivatives -/
  γ' : Fin m → ℝ → ℂ
  deriv : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (γ j) (γ' j t) t
  cont : ∀ j, ContinuousOn (γ' j) (Icc 0 1)
  closed : ∀ j, γ j 1 = γ j 0

namespace Cycle

variable {m : ℕ} (C : Cycle m) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- The union of the curves. -/
def image : Set ℂ := ⋃ j, C.γ j '' Icc 0 1

/-- The contour integral `∮F dz` over the family. -/
noncomputable def int (F : ℂ → G) : G := ∑ j, ∫ t in (0 : ℝ)..1, C.γ' j t • F (C.γ j t)

/-- The total winding number `(2πi)⁻¹∮(w − z)⁻¹dw`. -/
noncomputable def wind (z : ℂ) : ℂ := (2 * π * I : ℂ)⁻¹ * C.int (fun w => (w - z)⁻¹)

lemma mem_image (j : Fin m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : C.γ j t ∈ C.image :=
  mem_iUnion.mpr ⟨j, t, ht, rfl⟩

lemma contOn (j : Fin m) : ContinuousOn (C.γ j) (Icc 0 1) := fun t ht => (C.deriv j t ht).continuousAt.continuousWithinAt

lemma isCompact_image : IsCompact C.image :=
  isCompact_iUnion fun j => isCompact_Icc.image_of_continuousOn (C.contOn j)

lemma comp_contOn {F : ℂ → G} (hF : ContinuousOn F C.image) (j : Fin m) :
    ContinuousOn (fun t => F (C.γ j t)) (Icc 0 1) := hF.comp (C.contOn j) fun _ ht => C.mem_image j ht

lemma ii {F : ℂ → G} (hF : ContinuousOn F C.image) (j : Fin m) :
    IntervalIntegrable (fun t => C.γ' j t • F (C.γ j t)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  exact (C.cont j).smul (C.comp_contOn hF j)

lemma int_congr {F₁ F₂ : ℂ → G} (h : EqOn F₁ F₂ C.image) : C.int F₁ = C.int F₂ := by
  refine Finset.sum_congr rfl fun j _ => intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  rw [h (C.mem_image j ht)]

lemma int_add {F₁ F₂ : ℂ → G} (h₁ : ContinuousOn F₁ C.image) (h₂ : ContinuousOn F₂ C.image) :
    C.int (fun z => F₁ z + F₂ z) = C.int F₁ + C.int F₂ := by
  unfold int
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← intervalIntegral.integral_add (C.ii h₁ j) (C.ii h₂ j)]
  exact intervalIntegral.integral_congr fun t _ => smul_add _ _ _

lemma int_sub {F₁ F₂ : ℂ → G} (h₁ : ContinuousOn F₁ C.image) (h₂ : ContinuousOn F₂ C.image) :
    C.int (fun z => F₁ z - F₂ z) = C.int F₁ - C.int F₂ := by
  unfold int
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← intervalIntegral.integral_sub (C.ii h₁ j) (C.ii h₂ j)]
  exact intervalIntegral.integral_congr fun t _ => smul_sub _ _ _

lemma int_sum {ι : Type*} (s : Finset ι) {F : ι → ℂ → G} (h : ∀ i ∈ s, ContinuousOn (F i) C.image) :
    C.int (fun z => ∑ i ∈ s, F i z) = ∑ i ∈ s, C.int (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [int]
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [C.int_add (h a (Finset.mem_insert_self a s))
        (continuousOn_finsetSum s fun i hi => h i (Finset.mem_insert_of_mem hi)),
        ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

lemma int_const_smul (c : ℂ) (F : ℂ → G) : C.int (fun z => c • F z) = c • C.int F := by
  unfold int
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← intervalIntegral.integral_smul]
  exact intervalIntegral.integral_congr fun t _ => smul_comm _ _ _

lemma int_smul_const [CompleteSpace G] {φ : ℂ → ℂ} (v : G) : C.int (fun z => φ z • v) = C.int φ • v := by
  unfold int
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← intervalIntegral.integral_smul_const]
  exact intervalIntegral.integral_congr fun t _ => by simp only [smul_smul, smul_eq_mul]

lemma int_clm [CompleteSpace G] {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℂ G'] [CompleteSpace G']
    (L : G →L[ℂ] G') {F : ℂ → G} (hF : ContinuousOn F C.image) : L (C.int F) = C.int (fun z => L (F z)) := by
  unfold int
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← L.intervalIntegral_comp_comm (C.ii hF j)]
  exact intervalIntegral.integral_congr fun t _ => map_smul L _ _

/-- The integral of a derivative vanishes. -/
lemma int_deriv [CompleteSpace G] {Φ F : ℂ → G} (hΦ : ∀ z ∈ C.image, HasDerivAt Φ (F z) z) (hF : ContinuousOn F C.image) :
    C.int F = 0 := by
  unfold int
  refine Finset.sum_eq_zero fun j _ => ?_
  have h1 : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => Φ (C.γ j t)) (C.γ' j t • F (C.γ j t)) t := fun t ht => by
    rw [uIcc_of_le zero_le_one] at ht
    exact (hΦ _ (C.mem_image j ht)).scomp t (C.deriv j t ht)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1 (C.ii hF j), C.closed j, sub_self]

/-- Cauchy's theorem in a disc. -/
lemma int_ball [CompleteSpace G] {F : ℂ → G} {c : ℂ} {r : ℝ} (hF : DifferentiableOn ℂ F (ball c r))
    (hC : C.image ⊆ ball c r) : C.int F = 0 := by
  obtain ⟨Φ, hΦ⟩ := hF.isExactOn_ball
  exact C.int_deriv (fun z hz => hΦ z (hC hz)) (hF.continuousOn.mono hC)

/-- The higher poles do not contribute. -/
lemma int_pow {lam : ℂ} (hl : lam ∉ C.image) (k : ℕ) : C.int (fun z => ((z - lam) ^ (k + 2))⁻¹) = 0 := by
  have hne : ∀ z ∈ C.image, z - lam ≠ 0 := fun z hz h => hl (by rw [sub_eq_zero] at h; rwa [← h])
  refine C.int_deriv (Φ := fun z => -((k + 1 : ℂ))⁻¹ * ((z - lam) ^ (k + 1))⁻¹) (fun z hz => ?_)
    (fun z hz => ?_)
  · have h1 : HasDerivAt (fun z : ℂ => (z - lam) ^ (k + 1)) ((k + 1 : ℂ) * (z - lam) ^ k) z := by
      have h2 := ((hasDerivAt_id z).sub_const lam).pow (k + 1)
      refine h2.congr_deriv ?_
      simp
    have h3 := (h1.inv (pow_ne_zero _ (hne z hz))).const_mul (-((k + 1 : ℂ))⁻¹)
    refine h3.congr_deriv ?_
    have h4 : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have h5 := hne z hz
    field_simp
    ring
  · exact (((continuousAt_id.sub continuousAt_const).pow _).inv₀ (pow_ne_zero _ (hne z hz))).continuousWithinAt

lemma two_pi_wind (z : ℂ) : C.int (fun w => (w - z)⁻¹) = (2 * π * I : ℂ) * C.wind z := by
  rw [wind, ← mul_assoc, mul_inv_cancel₀ two_pi_I_ne, one_mul]

end Cycle

/-- **The positively oriented boundary of a bounded region**: the curves run through the boundary of the open set `𝒰`,
the total winding number is one about every point of `𝒰` and zero about every exterior point. -/
structure IsBoundary {m : ℕ} (C : Cycle m) (V : Set ℂ) : Prop where
  isOpen : IsOpen V
  bounded : Bornology.IsBounded V
  image_eq : C.image = frontier V
  wind_in : ∀ z ∈ V, C.wind z = 1
  wind_out : ∀ z, z ∉ closure V → C.wind z = 0

/-! ### Generalized eigenvectors -/

section Proj

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {R : ℂ → E →L[ℂ] E}

/-- `(T − λ)^k u = 0`, where every power is applied within the domain. -/
def Gen (T : D →ₗ[ℂ] E) (lam : ℂ) : ℕ → E → Prop
  | 0, u => u = 0
  | k + 1, u => ∃ h : u ∈ D, Gen T lam k (T ⟨u, h⟩ - lam • u)

/-- At a regular point there are no generalized eigenvectors. -/
lemma Gen.eq_zero {lam : ℂ} (hl : lam ∈ nonEig T) : ∀ (k : ℕ) (u : E), Gen T lam k u → u = 0
  | 0, _, h => h
  | k + 1, u, ⟨h1, h2⟩ => by
      have h3 := Gen.eq_zero hl k _ h2
      exact hl ⟨u, h1⟩ (sub_eq_zero.mp h3)

/-- The resolvent on a generalized eigenvector. -/
lemma Gen.res (H : IsResolventOn T (nonEig T) R) {lam : ℂ} : ∀ (k : ℕ) (u : E), Gen T lam k u →
    ∃ w : ℕ → E, w 0 = u ∧ ∀ z ∈ nonEig T, z ≠ lam →
      R z u = ∑ j ∈ Finset.range k, ((z - lam) ^ (j + 1))⁻¹ • w j
  | 0, u, h => ⟨fun _ => u, rfl, fun z _ _ => by
      have h1 : u = 0 := h
      rw [h1]; simp⟩
  | k + 1, u, ⟨h1, h2⟩ => by
      obtain ⟨w, -, hw⟩ := Gen.res H k _ h2
      refine ⟨fun j => Nat.casesOn j u w, rfl, fun z hz hne => ?_⟩
      have hne' : z - lam ≠ 0 := sub_ne_zero.mpr hne
      have h3 := H.left z hz ⟨u, h1⟩
      have h4 : (z - lam) • R z u = u + R z (T ⟨u, h1⟩ - lam • u) := by
        have h5 : z • u - T ⟨u, h1⟩ = (z - lam) • u - (T ⟨u, h1⟩ - lam • u) := by module
        rw [show ((⟨u, h1⟩ : D) : E) = u from rfl, h5, map_sub, map_smul] at h3
        rw [← sub_eq_iff_eq_add]; exact h3
      have h6 : R z u = (z - lam)⁻¹ • (u + R z (T ⟨u, h1⟩ - lam • u)) := by
        rw [← h4, smul_smul, inv_mul_cancel₀ hne', one_smul]
      rw [h6, hw z hz hne, Finset.sum_range_succ', smul_add, add_comm, Finset.smul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        show (z - lam)⁻¹ • ((z - lam) ^ (j + 1))⁻¹ • w j = ((z - lam) ^ (j + 1 + 1))⁻¹ • w j
        rw [smul_smul, ← mul_inv, ← pow_succ']
      · show (z - lam)⁻¹ • u = ((z - lam) ^ (0 + 1))⁻¹ • u
        rw [zero_add, pow_one]

/-- The Riesz projection along a family of closed curves. -/
noncomputable def proj {m : ℕ} (C : Cycle m) (R : ℂ → E →L[ℂ] E) : E →L[ℂ] E := (2 * π * I : ℂ)⁻¹ • C.int R

variable {m : ℕ} {C : Cycle m} {V : Set ℂ}

lemma proj_apply (hRc : ContinuousOn R C.image) (u : E) :
    proj C R u = (2 * π * I : ℂ)⁻¹ • C.int (fun z => R z u) := by
  rw [proj, ContinuousLinearMap.smul_apply]
  congr 1
  exact C.int_clm (ContinuousLinearMap.apply ℂ E u) hRc

/-- **`Pu = w(λ)u`** for a generalized eigenvector with eigenvalue `λ`. -/
lemma proj_gen (H : IsResolventOn T (nonEig T) R) (hRc : ContinuousOn R C.image) (hC : C.image ⊆ nonEig T) {lam : ℂ}
    (hl : lam ∉ C.image) (k : ℕ) (u : E) (hu : Gen T lam k u) : proj C R u = C.wind lam • u := by
  obtain ⟨w, hw0, hw⟩ := Gen.res H k u hu
  have hne : ∀ z ∈ C.image, z - lam ≠ 0 := fun z hz h => hl (by rw [sub_eq_zero] at h; rwa [← h])
  have hcp : ∀ n : ℕ, ContinuousOn (fun z : ℂ => ((z - lam) ^ n)⁻¹) C.image := fun n z hz =>
    (((continuousAt_id.sub continuousAt_const).pow _).inv₀ (pow_ne_zero _ (hne z hz))).continuousWithinAt
  rw [proj_apply hRc, C.int_congr (F₂ := fun z => ∑ j ∈ Finset.range k, ((z - lam) ^ (j + 1))⁻¹ • w j)
    (fun z hz => hw z (hC hz) (fun h => hne z hz (sub_eq_zero.mpr h))),
    C.int_sum _ (F := fun j z => ((z - lam) ^ (j + 1))⁻¹ • w j) fun j _ =>
      ContinuousOn.smul (hcp (j + 1)) continuousOn_const]
  cases k with
  | zero =>
      have h1 : u = 0 := hu
      rw [h1]; simp
  | succ k =>
      rw [Finset.sum_range_succ', Finset.sum_eq_zero, zero_add, C.int_smul_const, hw0]
      · have h1 : C.int (fun z => ((z - lam) ^ (0 + 1))⁻¹) = (2 * π * I : ℂ) * C.wind lam := by
          rw [← C.two_pi_wind]; simp
        rw [h1, smul_smul, ← mul_assoc, inv_mul_cancel₀ two_pi_I_ne, one_mul]
      · intro j _
        rw [C.int_smul_const, C.int_pow hl, zero_smul]

/-- The complementary part of the resolvent extends to the disc: `R(z)(1 − Π) = (2πi)⁻¹∮(w − z)⁻¹R(w)dw`. -/
lemma compl_part (H : IsResolventOn T (nonEig T) R) (hRd : DifferentiableOn ℂ R (nonEig T)) {ρ : ℝ} (hρ : 0 < ρ)
    (hS : sphere (0 : ℂ) ρ ⊆ nonEig T) (hC1 : C.image ⊆ ball 0 ρ) (hC2 : C.image ⊆ nonEig T) :
    C.int (fun z => R z - R z * rieszP R 0 ρ) = 0 := by
  have hRc : ContinuousOn R (sphere (0 : ℂ) ρ) := hRd.continuousOn.mono hS
  obtain ⟨F, hF⟩ : ∃ F : ℂ → E →L[ℂ] E, F = fun z => (2 * π * I : ℂ)⁻¹ • ∮ w in C(0, ρ), (w - z)⁻¹ • R w := ⟨_, rfl⟩
  have hFd : DifferentiableOn ℂ F (ball 0 ρ) := by
    obtain ⟨r, hr⟩ : ∃ r : NNReal, (r : ℝ) = ρ := ⟨ρ.toNNReal, Real.coe_toNNReal ρ hρ.le⟩
    have h1 := hasFPowerSeriesOn_cauchy_integral (f := R) (c := 0) (R := r)
      (by rw [hr]; exact ContinuousOn.circleIntegrable (E := E →L[ℂ] E) hρ.le hRc)
      (by rw [← NNReal.coe_pos, hr]; exact hρ)
    have h2 := h1.differentiableOn
    rw [hr] at h2
    rw [hF]
    refine h2.mono fun z hz => ?_
    rw [mem_ball, ← hr, dist_nndist, NNReal.coe_lt_coe] at hz
    rw [Metric.mem_eball, edist_nndist]
    exact ENNReal.coe_lt_coe.mpr hz
  have hEq : EqOn (fun z => R z - R z * rieszP R 0 ρ) F C.image := fun z hz => by
    have hzU := hC2 hz
    have hzb : dist z 0 < ρ := hC1 hz
    have hne : ∀ w ∈ sphere (0 : ℂ) ρ, w - z ≠ 0 := fun w hw h => by
      rw [sub_eq_zero] at h; rw [mem_sphere, h] at hw; linarith
    have h1 : ∀ w ∈ sphere (0 : ℂ) ρ, (w - z)⁻¹ • R w = (w - z)⁻¹ • R z - R z * R w := fun w hw => by
      have h2 := H.identity hzU (hS hw)
      have h3 : R z * R w = (w - z)⁻¹ • (R z - R w) := by
        rw [h2, smul_smul, inv_mul_cancel₀ (hne w hw), one_smul]
      rw [h3]; module
    have hi1 : CircleIntegrable (fun w => (w - z)⁻¹ • R z) 0 ρ :=
      ContinuousOn.circleIntegrable hρ.le (ContinuousOn.smul (fun w hw =>
        ((continuousAt_id.sub continuousAt_const).inv₀ (hne w hw)).continuousWithinAt) continuousOn_const)
    have hi2 : CircleIntegrable (fun w => R z * R w) 0 ρ :=
      ContinuousOn.circleIntegrable hρ.le (continuousOn_const.mul hRc)
    rw [hF]
    dsimp only
    rw [circleIntegral.integral_congr hρ.le h1, circleIntegral.integral_sub hi1 hi2,
      circleIntegral.integral_smul_const, circleIntegral.integral_sub_inv_of_mem_ball hzb, smul_sub, smul_smul,
      inv_mul_cancel₀ two_pi_I_ne, one_smul]
    congr 1
    have h4 : (∮ w in C(0, ρ), R z * R w) = R z * ∮ w in C(0, ρ), R w :=
      clm_circleIntegral (ContinuousLinearMap.mul ℂ (E →L[ℂ] E) (R z))
        (ContinuousOn.circleIntegrable (E := E →L[ℂ] E) hρ.le hRc)
    rw [h4, rieszP, mul_smul_comm]
    simp only [cInt, one_smul]
  rw [C.int_congr hEq]
  exact C.int_ball hFd hC1

/-- **The Riesz projection along the boundary of a region.** For an operator with compact resolvent, and a region whose
positively oriented boundary lies in the resolvent set, `P = (2πi)⁻¹∮_{∂𝒰}(z − T)⁻¹dz` is a projection of finite rank;
its range is spanned by the generalized eigenvectors with eigenvalue in `𝒰`. In particular `rank P` counts the
eigenvalues of `T` in `𝒰` with their algebraic multiplicities. -/
theorem cycle_proj_package (H : IsResolventOn T (nonEig T) R) (hRo : IsOpen (nonEig T))
    (hRd : DifferentiableOn ℂ R (nonEig T)) {s : ℂ} (hs : s ∈ nonEig T) (hc : IsCompactOperator (R s))
    (hB : IsBoundary C V) (hC : C.image ⊆ nonEig T) :
    proj C R * proj C R = proj C R ∧ FiniteDimensional ℂ (LinearMap.range (proj C R : E →ₗ[ℂ] E)) ∧
      LinearMap.range (proj C R : E →ₗ[ℂ] E) = Submodule.span ℂ {u | ∃ lam ∈ V, ∃ k, Gen T lam k u} := by
  have hRc : ContinuousOn R C.image := hRd.continuousOn.mono hC
  obtain ⟨P, hP⟩ : ∃ P, P = proj C R := ⟨_, rfl⟩
  obtain ⟨S, hSdef⟩ : ∃ S : Set E, S = {u | ∃ lam ∈ V, ∃ k, Gen T lam k u} := ⟨_, rfl⟩
  -- a large circle
  obtain ⟨R₀, hR₀⟩ := C.isCompact_image.isBounded.subset_ball (0 : ℂ)
  obtain ⟨ρ, hρ1, hρ, hSρ⟩ := exists_radius H hs hc R₀
  have hC1 : C.image ⊆ ball 0 ρ := hR₀.trans (ball_subset_ball hρ1.le)
  have hRcS : ContinuousOn R (sphere (0 : ℂ) ρ) := hRd.continuousOn.mono hSρ
  have hidem := rieszP_idem H hRo hRd hρ hSρ
  have hfinW := finiteDimensional_range_of_compact_idem (rieszP_compact H hρ.le hSρ hRcS hs hc) hidem
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = rieszP R 0 ρ := ⟨_, rfl⟩
  have hPQ : ∀ x, P x = P (Q x) := fun x => by
    have h1 := compl_part H hRd hρ hSρ hC1 hC
    rw [C.int_sub (F₂ := fun z => R z * rieszP R 0 ρ) hRc (ContinuousOn.mul hRc continuousOn_const), sub_eq_zero] at h1
    have h2 : C.int (fun z => R z * rieszP R 0 ρ) = C.int R * rieszP R 0 ρ :=
      (C.int_clm ((ContinuousLinearMap.mul ℂ (E →L[ℂ] E)).flip (rieszP R 0 ρ)) hRc).symm
    have h3 : P = P * Q := by
      rw [hP, hQ, proj, smul_mul_assoc, ← h2, ← h1]
    conv_lhs => rw [h3]
    rfl
  rw [← hQ] at hfinW hidem
  obtain ⟨W, hW⟩ : ∃ W : Submodule ℂ E, W = LinearMap.range (Q : E →ₗ[ℂ] E) := ⟨_, rfl⟩
  rw [← hW] at hfinW
  have hQW : ∀ x, Q x ∈ W := fun x => by rw [hW]; exact ⟨x, rfl⟩
  have hfix : ∀ v ∈ W, Q v = v := fun v hv => by
    rw [hW] at hv
    obtain ⟨x, rfl⟩ := hv
    show Q (Q x) = Q x
    rw [← ContinuousLinearMap.mul_apply, hidem]
  have hWD : ∀ v ∈ W, v ∈ D := fun v hv => by
    rw [← hfix v hv, hQ]; exact (rieszP_mem_T H hρ.le hSρ hRcS v).1
  have hTW : ∀ v (hv : v ∈ W), T ⟨v, hWD v hv⟩ ∈ W := fun v hv => by
    obtain ⟨h1, h2⟩ := rieszP_T_comm H hρ.le hSρ hRcS ⟨v, hWD v hv⟩
    have h3 : (⟨rieszP R 0 ρ v, h1⟩ : D) = ⟨v, hWD v hv⟩ := Subtype.ext (by
      show rieszP R 0 ρ v = v
      rw [← hQ]; exact hfix v hv)
    rw [h3] at h2
    rw [h2, ← hQ]; exact hQW _
  let N : Module.End ℂ W :=
    { toFun := fun v => ⟨T ⟨v, hWD v v.2⟩, hTW v v.2⟩
      map_add' := fun v w => Subtype.ext (by
        show T ⟨(v + w : W), _⟩ = T ⟨v, _⟩ + T ⟨w, _⟩
        rw [← map_add]; rfl)
      map_smul' := fun c v => Subtype.ext (by
        show T ⟨(c • v : W), _⟩ = c • T ⟨v, _⟩
        rw [← map_smul]; rfl) }
  have hgen : ∀ (μ : ℂ) (k : ℕ) (v : W), ((N - algebraMap ℂ (Module.End ℂ W) μ) ^ k) v = 0 → Gen T μ k (v : E) := by
    intro μ k
    induction k with
    | zero => intro v hv; rw [pow_zero] at hv; exact congrArg Subtype.val hv
    | succ k ih =>
        intro v hv
        rw [pow_succ] at hv
        refine ⟨hWD v v.2, ?_⟩
        have h1 := ih ((N - algebraMap ℂ (Module.End ℂ W) μ) v) hv
        exact h1
  have hVi : ∀ lam ∈ V, lam ∉ C.image := fun lam hl h => by
    rw [hB.image_eq, hB.isOpen.frontier_eq] at h
    exact h.2 hl
  have hmain : ∀ v : W, P v ∈ Submodule.span ℂ S ∧ P v ∈ W ∧ P (P v) = P v := by
    intro v
    have hv : v ∈ ⨆ μ : ℂ, N.maxGenEigenspace μ := by
      rw [Module.End.iSup_maxGenEigenspace_eq_top]; exact Submodule.mem_top
    refine Submodule.iSup_induction (fun μ : ℂ => N.maxGenEigenspace μ)
      (motive := fun v : W => P v ∈ Submodule.span ℂ S ∧ P v ∈ W ∧ P (P v) = P v) hv ?_ ?_ ?_
    · intro μ v hv
      obtain ⟨k, hk⟩ := (N.mem_maxGenEigenspace μ v).mp hv
      have hG : Gen T μ k (v : E) := hgen μ k v hk
      by_cases hv0 : (v : E) = 0
      · rw [hv0, map_zero, map_zero]; exact ⟨Submodule.zero_mem _, W.zero_mem, rfl⟩
      · have hμ1 : μ ∉ nonEig T := fun h => hv0 (Gen.eq_zero h k _ hG)
        have hμ2 : μ ∉ C.image := fun h => hμ1 (hC h)
        have h1 : P (v : E) = C.wind μ • (v : E) := by rw [hP]; exact proj_gen H hRc hC hμ2 k _ hG
        by_cases hμ3 : μ ∈ V
        · rw [hB.wind_in μ hμ3, one_smul] at h1
          rw [h1, h1]
          exact ⟨Submodule.subset_span (by rw [hSdef]; exact ⟨μ, hμ3, k, hG⟩), v.2, rfl⟩
        · have hμ4 : μ ∉ closure V := fun h => by
            rw [closure_eq_self_union_frontier, ← hB.image_eq] at h
            exact h.elim hμ3 hμ2
          rw [hB.wind_out μ hμ4, zero_smul] at h1
          rw [h1, map_zero]; exact ⟨Submodule.zero_mem _, W.zero_mem, rfl⟩
    · rw [Submodule.coe_zero, map_zero, map_zero]; exact ⟨Submodule.zero_mem _, W.zero_mem, rfl⟩
    · rintro v w ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩
      rw [Submodule.coe_add, map_add]
      refine ⟨Submodule.add_mem _ h1 h4, W.add_mem h2 h5, ?_⟩
      rw [map_add, h3, h6]
  rw [← hP, ← hSdef]
  have hall : ∀ x, P x ∈ Submodule.span ℂ S ∧ P x ∈ W ∧ P (P x) = P x := fun x => by
    rw [hPQ x]; exact hmain ⟨Q x, hQW x⟩
  refine ⟨ContinuousLinearMap.ext fun x => (hall x).2.2, ?_, le_antisymm ?_ ?_⟩
  · exact Submodule.finiteDimensional_of_le (S₂ := W) (by rintro _ ⟨x, rfl⟩; exact (hall x).2.1)
  · rintro _ ⟨x, rfl⟩; exact (hall x).1
  · refine Submodule.span_le.mpr fun u hu => ?_
    rw [hSdef] at hu
    obtain ⟨lam, hl, k, hk⟩ := hu
    refine ⟨u, ?_⟩
    show P u = u
    rw [hP, proj_gen H hRc hC (hVi lam hl) k u hk, hB.wind_in lam hl, one_smul]

end Proj

/-! ### Traces of contour integrals -/

section Trace

open ThermoBlowup.BasisTrace
open scoped InnerProductSpace

open private btr_intervalIntegral_mul btr_finset_sum continuousOn_btr_mul HSContinuousOn.continuousOn_hsNorm blk₁₁L
  blk₂₂L blk₁₁L_apply blk₂₂L_apply from ThermoBlowup.BasisTrace

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ι ℂ H)
  {m : ℕ} (C : Cycle m)

/-- **The trace commutes with contour integrals** of trace-class-continuous families. -/
theorem btr_cycle {T : ℂ → H →L[ℂ] H} (hT : TCContinuousOn b T C.image) :
    Summable (fun i => ⟪b i, (C.int T) (b i)⟫_ℂ) ∧ btr b (C.int T) = C.int (fun z => btr b (T z)) := by
  obtain ⟨n, A, B, hA, hB, hTe⟩ := hT
  have hAc : ∀ k, ContinuousOn (A k) C.image := fun k => HSContinuousOn.continuousOn b (hA k)
  have hBc : ∀ k, ContinuousOn (B k) C.image := fun k => HSContinuousOn.continuousOn b (hB k)
  have hbc : ∀ k, ContinuousOn (fun z => btr b (A k z * B k z)) C.image := fun k => continuousOn_btr_mul b (hA k) (hB k)
  have hp : ∀ (j : Fin m) (k : Fin n),
      Summable (fun i => ⟪b i, (∫ t in (0 : ℝ)..1, C.γ' j t • (A k (C.γ j t) * B k (C.γ j t))) (b i)⟫_ℂ) ∧
      btr b (∫ t in (0 : ℝ)..1, C.γ' j t • (A k (C.γ j t) * B k (C.γ j t))) =
        ∫ t in (0 : ℝ)..1, C.γ' j t * btr b (A k (C.γ j t) * B k (C.γ j t)) := fun j k =>
    btr_intervalIntegral_mul b zero_le_one (C.cont j) (fun t ht => (hA k).1 _ (C.mem_image j ht))
      (fun t ht => (hB k).1 _ (C.mem_image j ht)) (C.comp_contOn (hAc k) j) (C.comp_contOn (hBc k) j)
      ((HSContinuousOn.continuousOn_hsNorm b (hA k)).comp (C.contOn j) fun _ ht => C.mem_image j ht)
      ((HSContinuousOn.continuousOn_hsNorm b (hB k)).comp (C.contOn j) fun _ ht => C.mem_image j ht)
  have hI : C.int T = ∑ p : Fin m × Fin n,
      ∫ t in (0 : ℝ)..1, C.γ' p.1 t • (A p.2 (C.γ p.1 t) * B p.2 (C.γ p.1 t)) := by
    rw [C.int_congr (F₂ := fun z => ∑ k, A k z * B k z) (fun z hz => hTe z hz),
      C.int_sum _ (F := fun k z => A k z * B k z) (fun k _ => (hAc k).mul (hBc k)), Fintype.sum_prod_type_right]
    rfl
  have hsum : ∀ i, ⟪b i, (∑ p : Fin m × Fin n,
      ∫ t in (0 : ℝ)..1, C.γ' p.1 t • (A p.2 (C.γ p.1 t) * B p.2 (C.γ p.1 t))) (b i)⟫_ℂ =
      ∑ p : Fin m × Fin n, ⟪b i, (∫ t in (0 : ℝ)..1, C.γ' p.1 t • (A p.2 (C.γ p.1 t) * B p.2 (C.γ p.1 t))) (b i)⟫_ℂ :=
    fun i => by rw [_root_.sum_apply, inner_sum]
  rw [hI]
  constructor
  · simp only [hsum]
    exact summable_sum fun p _ => (hp p.1 p.2).1
  · have h1 : btr b (∑ p : Fin m × Fin n,
        ∫ t in (0 : ℝ)..1, C.γ' p.1 t • (A p.2 (C.γ p.1 t) * B p.2 (C.γ p.1 t))) =
        ∑ p : Fin m × Fin n, btr b (∫ t in (0 : ℝ)..1, C.γ' p.1 t • (A p.2 (C.γ p.1 t) * B p.2 (C.γ p.1 t))) := by
      unfold btr
      simp only [hsum]
      exact Summable.tsum_finsetSum fun p _ => (hp p.1 p.2).1
    rw [h1, C.int_congr (F₂ := fun z => ∑ k, btr b (A k z * B k z)) (fun z hz => by
        rw [hTe z hz]
        exact btr_finset_sum b Finset.univ _ fun k _ => isTC_mul b ((hA k).1 z hz) ((hB k).1 z hz)),
      C.int_sum _ (F := fun k z => btr b (A k z * B k z)) (fun k _ => hbc k), Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    rw [(hp j k).2]
    rfl

/-- The diagonal blocks of a contour integral. -/
lemma blk_cycle {T : ℂ → H × H →L[ℂ] H × H} (hT : ContinuousOn T C.image) :
    blk₁₁ (C.int T) = C.int (fun z => blk₁₁ (T z)) ∧ blk₂₂ (C.int T) = C.int (fun z => blk₂₂ (T z)) := by
  have h1 := C.int_clm (G := H × H →L[ℂ] H × H) (G' := H →L[ℂ] H) (blk₁₁L (H := H)) hT
  have h2 := C.int_clm (G := H × H →L[ℂ] H × H) (G' := H →L[ℂ] H) (blk₂₂L (H := H)) hT
  simp only [blk₁₁L_apply] at h1
  simp only [blk₂₂L_apply] at h2
  exact ⟨h1, h2⟩

omit [CompleteSpace H] in
lemma blk_smul_sub (k : ℂ) (S : H × H →L[ℂ] H × H) {P P₀ : H × H →L[ℂ] H × H} (h : P - P₀ = k • S) :
    blk₁₁ P - blk₁₁ P₀ = k • blk₁₁ S ∧ blk₂₂ P - blk₂₂ P₀ = k • blk₂₂ S := by
  have h' : ∀ x, P x - P₀ x = k • S x := fun x => by
    rw [← sub_apply, h, smul_apply]
  constructor
  · ext x
    exact congrArg Prod.fst (h' (x, 0))
  · ext x
    exact congrArg Prod.snd (h' (0, x))

/-- **Rank difference of two Riesz projections as a contour integral of traces.** -/
theorem rank_sub_rank_cycle {T T₀ : ℂ → H × H →L[ℂ] H × H} (hTc : ContinuousOn T C.image)
    (hT₀c : ContinuousOn T₀ C.image) {P P₀ : H × H →L[ℂ] H × H}
    (hP : P = (2 * π * I : ℂ)⁻¹ • C.int T) (hP₀ : P₀ = (2 * π * I : ℂ)⁻¹ • C.int T₀)
    (hPP : P * P = P) (hP₀P₀ : P₀ * P₀ = P₀)
    (hfin : FiniteDimensional ℂ (LinearMap.range (P : (H × H) →ₗ[ℂ] (H × H))))
    (hfin₀ : FiniteDimensional ℂ (LinearMap.range (P₀ : (H × H) →ₗ[ℂ] (H × H))))
    (h11 : TCContinuousOn b (fun z => blk₁₁ (T z - T₀ z)) C.image)
    (h22 : TCContinuousOn b (fun z => blk₂₂ (T z - T₀ z)) C.image) :
    (Module.finrank ℂ (LinearMap.range (P : (H × H) →ₗ[ℂ] (H × H))) : ℂ) -
        Module.finrank ℂ (LinearMap.range (P₀ : (H × H) →ₗ[ℂ] (H × H))) =
      (2 * π * I : ℂ)⁻¹ * C.int (fun z => btr₂ b (T z - T₀ z)) := by
  obtain ⟨hP11, hP22, hPrk⟩ := btr₂_idem b hPP hfin
  obtain ⟨hP₀11, hP₀22, hP₀rk⟩ := btr₂_idem b hP₀P₀ hfin₀
  rw [← hPrk, ← hP₀rk]
  have hsub : P - P₀ = (2 * π * I : ℂ)⁻¹ • C.int (fun z => T z - T₀ z) := by
    rw [hP, hP₀, C.int_sub hTc hT₀c]; module
  have hsubc : ContinuousOn (fun z => T z - T₀ z) C.image := hTc.sub hT₀c
  obtain ⟨h11_eq, h22_eq⟩ := blk_smul_sub _ _ hsub
  rw [(blk_cycle C hsubc).1] at h11_eq
  rw [(blk_cycle C hsubc).2] at h22_eq
  have hI1 := (btr_cycle b C h11).2
  have hI2 := (btr_cycle b C h22).2
  unfold btr₂
  calc (btr b (blk₁₁ P) + btr b (blk₂₂ P)) - (btr b (blk₁₁ P₀) + btr b (blk₂₂ P₀)) =
      (btr b (blk₁₁ P) - btr b (blk₁₁ P₀)) + (btr b (blk₂₂ P) - btr b (blk₂₂ P₀)) := by ring
    _ = btr b (blk₁₁ P - blk₁₁ P₀) + btr b (blk₂₂ P - blk₂₂ P₀) := by
        rw [btr_sub b hP11 hP₀11, btr_sub b hP22 hP₀22]
    _ = (2 * π * I : ℂ)⁻¹ * C.int (fun z => btr b (blk₁₁ (T z - T₀ z))) +
        (2 * π * I : ℂ)⁻¹ * C.int (fun z => btr b (blk₂₂ (T z - T₀ z))) := by
        rw [h11_eq, h22_eq, btr_smul, btr_smul, hI1, hI2]
    _ = (2 * π * I : ℂ)⁻¹ * (C.int (fun z => btr b (blk₁₁ (T z - T₀ z))) +
        C.int (fun z => btr b (blk₂₂ (T z - T₀ z)))) := by ring
    _ = _ := by
        rw [C.int_add (TCContinuousOn.continuousOn_btr b h11) (TCContinuousOn.continuousOn_btr b h22)]

end Trace

end ThermoBlowup.PoleCycle
