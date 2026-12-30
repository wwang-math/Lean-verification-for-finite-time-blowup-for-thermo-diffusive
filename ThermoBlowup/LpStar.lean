/-
Copyright (c) 2026. All rights reserved.

Complex conjugation on the Gaussian space `𝓗 = L²((0, ∞), e^{-ax²/2}dx)` and the realness of the
realized coupled operator: the Hermite basis is real, so conjugation acts on Hermite coefficients
by conjugation; it preserves the Hermite domain and the form domain, commutes with `𝒜₁`, with the
common-weight fuel operator `T = Λ𝒜₁ + M_V`, with real multipliers and hence with the coupled
operator `𝓛`; and it conjugates the continuous representative.
-/
import ThermoBlowup.CoupledOp
import ThermoBlowup.OUFunctions

open MeasureTheory Filter Topology ComplexConjugate

namespace ThermoBlowup

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

section Star

lemma Lp_star_ae (u : 𝓗) : ((star u : 𝓗) : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => conj (u x) := by
  filter_upwards [Lp.coeFn_star u] with x hx
  rw [hx, Pi.star_apply, Complex.star_def]

lemma Lp_star_add (u v : 𝓗) : star (u + v) = star u + star v := by
  apply Lp.ext
  filter_upwards [Lp_star_ae (u + v), Lp.coeFn_add (star u) (star v), Lp_star_ae u, Lp_star_ae v,
    Lp.coeFn_add u v] with x h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, map_add]

lemma Lp_star_smul (c : ℂ) (u : 𝓗) : star (c • u) = conj c • star u := by
  apply Lp.ext
  filter_upwards [Lp_star_ae (c • u), Lp.coeFn_smul (conj c) (star u), Lp_star_ae u,
    Lp.coeFn_smul c u] with x h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul]

lemma Lp_star_zero : star (0 : 𝓗) = 0 := by
  have h := Lp_star_smul (a := a) 0 0
  rwa [zero_smul, map_zero, zero_smul] at h

lemma Lp_norm_star (u : 𝓗) : ‖star u‖ = ‖u‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_star u), eLpNorm_star]

/-- **Conjugation acts on Hermite coefficients by conjugation** (the basis is real). -/
lemma repr_star (ha : 0 < a) (u : 𝓗) (n : ℕ) :
    ((hermiteBasis ha).repr (star u) : ℕ → ℂ) n = conj (((hermiteBasis ha).repr u : ℕ → ℂ) n) := by
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, L2.inner_def, L2.inner_def,
    ← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [hermiteBasis_apply ha n, Lp_star_ae u] with x h1 h2
  rw [h1, h2]
  simp [RCLike.inner_apply, Complex.conj_ofReal, mul_comm]

lemma star_mem_ouDomain (ha : 0 < a) {u : 𝓗} (hu : u ∈ ouDomain ha) : star u ∈ ouDomain ha := by
  show Memℓp _ 2
  have h : Memℓp (fun n : ℕ => (2 * a * n : ℂ) * ((hermiteBasis ha).repr u : ℕ → ℂ) n) 2 := hu
  rw [← memℓp_norm_iff] at h ⊢
  convert h using 2 with n
  simp only [repr_star, norm_mul, Complex.norm_conj]

lemma star_mem_formDomain (ha : 0 < a) {u : 𝓗} (hu : u ∈ formDomain ha) :
    star u ∈ formDomain ha := by
  show Summable _
  have h : Summable fun n : ℕ => 2 * a * n * ‖((hermiteBasis ha).repr u : ℕ → ℂ) n‖ ^ 2 := hu
  simpa only [repr_star, Complex.norm_conj] using h

/-- Conjugation on the Hermite domain. -/
noncomputable def starDom (ha : 0 < a) (u : ouDomain ha) : ouDomain ha :=
  ⟨star (u : 𝓗), star_mem_ouDomain ha u.2⟩

lemma coe_starDom (ha : 0 < a) (u : ouDomain ha) :
    ((starDom ha u : ouDomain ha) : 𝓗) = star (u : 𝓗) :=
  rfl

/-- **`𝒜₁` commutes with conjugation.** -/
lemma ouGen_star (ha : 0 < a) (u : ouDomain ha) :
    ouGen ha (starDom ha u) = star (ouGen ha u) := by
  refine (hermiteBasis ha).repr.injective (lp.ext (funext fun n => ?_))
  rw [repr_ouGen, repr_star, repr_ouGen, coe_starDom, repr_star]
  simp [map_neg, map_mul, Complex.conj_ofReal, map_ofNat]

/-- **Real multipliers commute with conjugation.** -/
lemma mulOp_star (V : ℝ → ℝ) (hV : Measurable V) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x, |V x| ≤ K)
    (u : 𝓗) : mulOp V hV hK0 hK (star u) = star (mulOp V hV hK0 hK u) := by
  apply Lp.ext
  filter_upwards [mulOp_ae V hV hK0 hK (star u), Lp_star_ae (mulOp V hV hK0 hK u), Lp_star_ae u,
    mulOp_ae V hV hK0 hK u] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, map_mul, Complex.conj_ofReal]

lemma Mult.op_star (M : Mult) (u : 𝓗) : M.op (star u) = star (M.op u) :=
  mulOp_star M.f M.meas M.K0 M.bound u

lemma conj_thetaC (n : ℕ) : conj (thetaC n) = thetaC n := Complex.conj_ofReal _

/-- **The drift factor `Λ` has real Hermite matrix**, so it commutes with conjugation. -/
lemma hermOp_lamUnit_star (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (u : 𝓗) :
    hermOp ha ((lamUnit hν1 hν2 : (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)ˣ) :
      lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) (star u) =
      star (hermOp ha ((lamUnit hν1 hν2 : (lp (fun _ : ℕ => ℂ) 2 →L[ℂ]
        lp (fun _ : ℕ => ℂ) 2)ˣ) : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) u) := by
  refine (hermiteBasis ha).repr.injective (lp.ext (funext fun n => ?_))
  rw [repr_hermOp, repr_star, repr_hermOp, lamUnit_apply, lamUnit_apply, repr_star, repr_star]
  simp only [map_add, map_mul, Complex.conj_ofReal, conj_thetaC]

/-- **The common-weight fuel operator commutes with conjugation.** -/
lemma commonOp_star (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (V : ℝ → ℝ)
    (hV : Measurable V) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x, |V x| ≤ K) (u : ouDomain ha) :
    commonOp ha hν1 hν2 V hV hK0 hK (starDom ha u) = star (commonOp ha hν1 hν2 V hV hK0 hK u) := by
  unfold commonOp
  rw [ouGen_star, hermOp_lamUnit_star, Lp_star_add, coe_starDom, mulOp_star]

lemma couplingOp_star (β γ ρ : Mult) (w : 𝓗 × 𝓗) :
    couplingOp (a := a) β γ ρ (star w) = star (couplingOp β γ ρ w) := by
  rw [couplingOp_apply, couplingOp_apply]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_star, Prod.snd_star, Mult.op_star]
  · simp only [Prod.fst_star, Prod.snd_star, Mult.op_star, Lp_star_add]

lemma Prod_Lp_star_add (p q : 𝓗 × 𝓗) : star (p + q) = star p + star q :=
  Prod.ext (by simp only [Prod.fst_star, Prod.fst_add, Lp_star_add])
    (by simp only [Prod.snd_star, Prod.snd_add, Lp_star_add])

lemma Prod_Lp_star_smul (c : ℂ) (p : 𝓗 × 𝓗) : star (c • p) = conj c • star p :=
  Prod.ext (by simp only [Prod.fst_star, Prod.smul_fst, Lp_star_smul])
    (by simp only [Prod.snd_star, Prod.smul_snd, Lp_star_smul])

/-- Conjugation on `D(𝓛) = D(𝒜₁)²`. -/
noncomputable def starProdDom (ha : 0 < a) (w : (ouDomain ha).prod (ouDomain ha)) :
    (ouDomain ha).prod (ouDomain ha) :=
  ⟨star (w : 𝓗 × 𝓗), Submodule.mem_prod.mpr ⟨star_mem_ouDomain ha (Submodule.mem_prod.mp w.2).1,
    star_mem_ouDomain ha (Submodule.mem_prod.mp w.2).2⟩⟩

lemma coe_starProdDom (ha : 0 < a) (w : (ouDomain ha).prod (ouDomain ha)) :
    ((starProdDom ha w : (ouDomain ha).prod (ouDomain ha)) : 𝓗 × 𝓗) = star (w : 𝓗 × 𝓗) := rfl

/-- **The coupled operator `𝓛` is real**: `𝓛ū = conj(𝓛u)`. -/
theorem coupledOp_star (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm β γ ρ : Mult)
    (w : (ouDomain ha).prod (ouDomain ha)) :
    coupledOp ha hν1 hν2 Vm β γ ρ (starProdDom ha w) =
      star (coupledOp ha hν1 hν2 Vm β γ ρ w) := by
  unfold coupledOp blockOp
  rw [Prod_Lp_star_add]
  refine congrArg₂ (· + ·) (Prod.ext ?_ ?_) (couplingOp_star β γ ρ _)
  · rw [Prod.fst_star]
    exact commonOp_star ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound
      ⟨(w : 𝓗 × 𝓗).1, (Submodule.mem_prod.mp w.2).1⟩
  · rw [Prod.snd_star]
    exact ouGen_star ha ⟨(w : 𝓗 × 𝓗).2, (Submodule.mem_prod.mp w.2).2⟩

/-- **Conjugation conjugates the continuous representative.** -/
theorem ouRep_star (ha : 0 < a) {u : 𝓗} (hu : u ∈ formDomain ha) {x : ℝ} (hx : 0 ≤ x) :
    ouRep ha (star u) x = conj (ouRep ha u x) := by
  have h1 := tendsto_partial_sum ha (star_mem_formDomain ha hu) hx
  have h2 := (Complex.continuous_conj.tendsto _).comp (tendsto_partial_sum ha hu hx)
  refine tendsto_nhds_unique h1 ?_
  convert h2 using 1
  funext N
  simp only [Function.comp, map_sum, map_mul, Complex.conj_ofReal, repr_star]

end Star

end ThermoBlowup
