/-
# Task E, part 4: Corollary `agmonv4:coupled`, the matrix kernel (milestone M2, kernels)

For the coupled resolvent `R(z) = R₀(1 - MR₀)⁻¹` of `AgmonCor3.lean` (`z ∈ CoupledData.Good`,
`R = |z|`, `c = √R/65`):

* **weighted operator bounds** (`E2_inv`, `E2_adj`): with the truncated weights
  `E_n = M_{e^{cψ_n(· - x₀)}}` (bounded, so every quantity is finite) and `E²_n = diag(E_n, E_n)`:
  `‖E²_nR(z)g‖ ≤ (64/R)‖E²_ng‖`, the same for `R†(z)`; the scalar bounds come from the weighted
  energy bounds of round 1 (`WeightedBounds`), and multiplication by `e^{cψ_n}` commutes with the
  reaction matrix (`E2_M`), exactly as in the paper's proof. Fatou's lemma (`weighted_of_trunc`)
  turns truncated bounds into bounds for the weight `e^{2c|t - x₀|}`;
* **rows and columns** (`crow`, `ccol`): `K_{x,i} = ι_ik_x + R†Mᵀι_ik_x` and
  `J_{y,k} = ι_kj_y + RMι_kj_y` (`k_x`, `j_y` the scalar rows and columns) represent
  `g ↦ √m(x)(R(z)g)_i^(x)` and `g ↦ √m(y)(R†(z)g)_k^(y)` (`crow_spec`, `ccol_spec`);
* **the common-conjugated matrix kernel** `R̂_{ik}(z; x, y) = √m(x)(J_{y,k})_i^(x)` (`ckernel`),
  and the kernels `ckernel1 = √m(x)(R(z)J_{y,k})_i^(x)` of `R²` and
  `ckernel2 = √m(x)(R(z)²J_{y,k})_i^(x)` of `R³` (so `∂_zR̂ = -ckernel1`, `∂_z²R̂ = 2ckernel2` as
  kernels of `∂_zR = -R²`, `∂_z²R = 2R³`);
* `ckernel_bound` (`j = 0, 1, 2`): `|R̂| ≤ 384R^{-1/2}e^{-c√R|x-y|}`,
  `|kernel of R²| ≤ 2¹⁵R^{-3/2}e^{-c√R|x-y|}`, `|kernel of R³| ≤ 2²¹R^{-5/2}e^{-c√R|x-y|}`;
* `crow_weighted`, `ccol_weighted`: the weighted rows and columns of the three kernels have
  weighted norms `≤ 2⁷R^{-3/4}`, `2¹⁴R^{-7/4}`, `2²⁰R^{-11/4}`;
* `ckernel_identity`: `√m(y)(R†(z)g)_k^(y) = Σ_i∫_0^∞ conj R̂_{ik}(x, y)√m(x)g_i(x)dx`.
-/
import ThermoBlowup.AgmonCor3

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real ComplexConjugate

namespace ThermoBlowup.AgmonScalar

/-! ### Truncated weights -/

section Trunc

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- The truncated Agmon weight `E_n = M_{e^{cψ_n(· - x₀)}}` (bounded by `e^{c(n+1)}`). -/
noncomputable def Etr (n : ℕ) (x₀ : ℝ) {c : ℝ} (hc : 0 ≤ c) : 𝓗 →L[ℂ] 𝓗 :=
  mulOp (fun t => Real.exp (c * psi n (t - x₀))) (meas_exp_psi n x₀ c) (Real.exp_pos _).le
    (exp_psi_bound n x₀ hc)

/-- The weighted energy `∫e^{2c|t - x₀|}|h|²m`. -/
noncomputable def wI (x₀ c : ℝ) (h : 𝓗) : ℝ :=
  ∫ t, Real.exp (2 * c * |t - x₀|) * ‖h t‖ ^ 2 ∂(ouMeasure a)

/-- The weighted energy is finite. -/
def WInt (x₀ c : ℝ) (h : 𝓗) : Prop :=
  Integrable (fun t => Real.exp (2 * c * |t - x₀|) * ‖h t‖ ^ 2) (ouMeasure a)

lemma wI_nonneg (x₀ c : ℝ) (h : 𝓗) : 0 ≤ wI x₀ c h :=
  integral_nonneg fun t => by positivity

/-- The admissible weights `cψ_n(· - x₀)`. -/
lemma psi_agmon (n : ℕ) (x₀ : ℝ) {c : ℝ} (hc0 : 0 ≤ c) :
    AgmonWeight (fun t => c * psi n (t - x₀)) (fun t => c * psiD n (t - x₀)) c
      (c * ((n : ℝ) + 1)) where
  deriv t := by
    have h1 := (hasDerivAt_psi n (t - x₀)).comp t ((hasDerivAt_id t).sub_const x₀)
    exact (h1.const_mul c).congr_deriv (by simp)
  contD := ((continuous_psiD n).comp (continuous_id.sub continuous_const)).const_mul c
  bound t := by
    rw [abs_mul, abs_of_nonneg hc0]
    exact mul_le_of_le_one_right hc0 (abs_psiD_le n _)
  upper t := mul_le_mul_of_nonneg_left (psi_le n _) hc0

lemma norm_Etr_sq (n : ℕ) (x₀ : ℝ) {c : ℝ} (hc : 0 ≤ c) (h : 𝓗) :
    ‖Etr n x₀ hc h‖ ^ 2 = ∫ t, Real.exp (2 * (c * psi n (t - x₀))) * ‖h t‖ ^ 2 ∂(ouMeasure a) := by
  rw [Etr, norm_mulOp_sq]
  congr 1; funext t; rw [exp_sq]

/-- `E_n` commutes with bounded multipliers. -/
lemma Etr_mult (n : ℕ) (x₀ : ℝ) {c : ℝ} (hc : 0 ≤ c) (N : Mult) (h : 𝓗) :
    Etr n x₀ hc ((N.op : 𝓗 →L[ℂ] 𝓗) h) = (N.op : 𝓗 →L[ℂ] 𝓗) (Etr n x₀ hc h) := by
  apply Lp.ext
  unfold Etr
  filter_upwards [mulOp_ae (fun t => Real.exp (c * psi n (t - x₀))) (meas_exp_psi n x₀ c)
      (Real.exp_pos _).le (exp_psi_bound n x₀ hc) ((N.op : 𝓗 →L[ℂ] 𝓗) h),
    N.op_ae (μ := ouMeasure a) h,
    N.op_ae (μ := ouMeasure a) (mulOp (fun t => Real.exp (c * psi n (t - x₀)))
      (meas_exp_psi n x₀ c) (Real.exp_pos _).le (exp_psi_bound n x₀ hc) h),
    mulOp_ae (fun t => Real.exp (c * psi n (t - x₀))) (meas_exp_psi n x₀ c)
      (Real.exp_pos _).le (exp_psi_bound n x₀ hc) h] with t h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  ring

/-- `‖E_n h‖ ≤ √(∫e^{2c|t-x₀|}|h|²m)`. -/
lemma Etr_le_wI (n : ℕ) (x₀ : ℝ) {c : ℝ} (hc : 0 ≤ c) {h : 𝓗} (hh : WInt x₀ c h) :
    ‖Etr n x₀ hc h‖ ≤ √(wI x₀ c h) := by
  have h2 := norm_Etr_sq n x₀ hc h
  have hu2 := integrable_sq_of_memLp (Lp.memLp h)
  have hint : Integrable (fun t => Real.exp (2 * (c * psi n (t - x₀))) * ‖h t‖ ^ 2)
      (ouMeasure a) := by
    refine (hu2.const_mul (Real.exp (2 * (c * ((n : ℝ) + 1))))).mono'
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul
        ((continuous_psi n).comp (continuous_id.sub continuous_const))))).aestronglyMeasurable.mul
        hu2.aestronglyMeasurable) (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by
      have := psi_le n (t - x₀); nlinarith)) (sq_nonneg _)
  have hle : ∫ t, Real.exp (2 * (c * psi n (t - x₀))) * ‖h t‖ ^ 2 ∂(ouMeasure a) ≤ wI x₀ c h := by
    refine integral_mono hint hh fun t => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left (psi_le_abs n (t - x₀)) hc
    linarith
  rw [← h2] at hle
  calc ‖Etr n x₀ hc h‖ = √(‖Etr n x₀ hc h‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √(wI x₀ c h) := Real.sqrt_le_sqrt hle

/-- **Fatou**: `‖E_nv‖ ≤ A` for all `n` gives `∫e^{2c|t-x₀|}|v|²m ≤ A²`. -/
lemma weighted_of_trunc (x₀ : ℝ) {c A : ℝ} (hc : 0 ≤ c) (v : 𝓗)
    (h : ∀ n, ‖Etr n x₀ hc v‖ ≤ A) : WInt x₀ c v ∧ wI x₀ c v ≤ A ^ 2 := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (h 0)
  have hu2 := integrable_sq_of_memLp (Lp.memLp v)
  have hFi : ∀ n : ℕ, Integrable (fun t => Real.exp (2 * (c * psi n (t - x₀))) * ‖v t‖ ^ 2)
      (ouMeasure a) := fun n => by
    refine (hu2.const_mul (Real.exp (2 * (c * ((n : ℝ) + 1))))).mono'
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul
        ((continuous_psi n).comp (continuous_id.sub continuous_const))))).aestronglyMeasurable.mul
        hu2.aestronglyMeasurable) (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by
      have := psi_le n (t - x₀); nlinarith)) (sq_nonneg _)
  have hFA : ∀ n : ℕ, ∫ t, Real.exp (2 * (c * psi n (t - x₀))) * ‖v t‖ ^ 2 ∂(ouMeasure a) ≤
      A ^ 2 := fun n => by
    rw [← norm_Etr_sq n x₀ hc v]
    exact pow_le_pow_left₀ (norm_nonneg _) (h n) 2
  have hlim : ∀ t, Tendsto (fun n => Real.exp (2 * (c * psi n (t - x₀))) * ‖v t‖ ^ 2) atTop
      (𝓝 (Real.exp (2 * c * |t - x₀|) * ‖v t‖ ^ 2)) := fun t => by
    have := ((Real.continuous_exp.tendsto _).comp
      (((tendsto_psi (t - x₀)).const_mul c).const_mul 2)).mul_const (‖v t‖ ^ 2)
    simpa only [Function.comp_def, mul_assoc] using this
  have hGm : AEStronglyMeasurable (fun t => Real.exp (2 * c * |t - x₀|) * ‖v t‖ ^ 2)
      (ouMeasure a) :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_abs.comp
      (continuous_id.sub continuous_const)))).aestronglyMeasurable).mul hu2.aestronglyMeasurable
  exact fatou_bound (fun n t => by positivity) hFi hFA hlim hGm

/-- **The weighted Cauchy–Schwarz inequality** with explicit bounds:
`|⟨k, j⟩| ≤ ABe^{-c|x-y|}` if `∫e^{2c|t-x|}|k|² ≤ A²`, `∫e^{2c|t-y|}|j|² ≤ B²`. -/
lemma inner_le_weighted {x y c A B : ℝ} (hc : 0 ≤ c) {k j : 𝓗} (hk : WInt x c k)
    (hj : WInt y c j) (hkA : wI x c k ≤ A ^ 2) (hjB : wI y c j ≤ B ^ 2) (hA : 0 ≤ A)
    (hB : 0 ≤ B) : ‖inner ℂ k j‖ ≤ A * B * Real.exp (-(c * |x - y|)) := by
  have h := weighted_cs hc k j hk hj
  have h1 : (∫ t, Real.exp (2 * c * |t - x|) * ‖k t‖ ^ 2 ∂(ouMeasure a)) *
      ∫ t, Real.exp (2 * c * |t - y|) * ‖j t‖ ^ 2 ∂(ouMeasure a) ≤ A ^ 2 * B ^ 2 :=
    mul_le_mul hkA hjB (wI_nonneg _ _ _) (sq_nonneg _)
  have h2 : ‖inner ℂ k j‖ ^ 2 ≤ (A * B * Real.exp (-(c * |x - y|))) ^ 2 := by
    calc _ ≤ _ := h
      _ ≤ Real.exp (-(2 * c * |x - y|)) * (A ^ 2 * B ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = (A * B * Real.exp (-(c * |x - y|))) ^ 2 := by
          rw [mul_pow, mul_pow, exp_sq]; ring_nf
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h2

/-- **The scalar weighted operator bound in truncated form**: `‖E_nSh‖ ≤ (32/R)‖E_nh‖` for an
operator with the weighted energy bounds (`c = √R/65`). -/
lemma Etr_wb {ha : 0 < a} {S : 𝓗 →L[ℂ] 𝓗} {hS : ∀ g, S g ∈ ouDomain ha} {R : ℝ} (hR : 0 < R)
    (hW : WeightedBounds ha S hS R) (n : ℕ) (x₀ : ℝ) (h : 𝓗) :
    ‖Etr n x₀ (by positivity : (0 : ℝ) ≤ √R / 65) (S h)‖ ≤
      32 / R * ‖Etr n x₀ (by positivity : (0 : ℝ) ≤ √R / 65) h‖ := by
  have hc0 : (0 : ℝ) ≤ √R / 65 := by positivity
  have hcR : 4225 * (√R / 65) ^ 2 ≤ R := by
    rw [div_pow, Real.sq_sqrt hR.le]; linarith
  obtain ⟨hS1, -⟩ := hW _ _ _ _ (psi_agmon n x₀ hc0) hcR h
  have hSu : ∀ᵐ t ∂(ouMeasure a), (S h : 𝓗) t = ouRep ha (S h) t :=
    (ouRep_spec ha (mem_formDomain_of_ouDomain ha ⟨_, hS h⟩)).2.1
  have e1 : ∫ t, ‖wfun (fun t => √R / 65 * psi n (t - x₀)) (ouRep ha (S h)) t‖ ^ 2
      ∂(ouMeasure a) = ‖Etr n x₀ hc0 (S h)‖ ^ 2 := by
    rw [norm_Etr_sq]
    refine integral_congr_ae ?_
    filter_upwards [hSu] with t ht
    simp only [wfun]
    rw [ht, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow,
      exp_sq]
  have e2 : ∫ t, Real.exp (2 * (fun t => √R / 65 * psi n (t - x₀)) t) * ‖h t‖ ^ 2
      ∂(ouMeasure a) = ‖Etr n x₀ hc0 h‖ ^ 2 := (norm_Etr_sq n x₀ hc0 h).symm
  rw [e1, e2] at hS1
  have e3 : (32 / R * ‖Etr n x₀ hc0 h‖) ^ 2 = 1024 / R ^ 2 * ‖Etr n x₀ hc0 h‖ ^ 2 := by ring
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by rw [e3]; exact hS1)

/-- The square-root form of the round-1 row and column bounds: `I² ≤ 2²⁴/R³` gives
`I ≤ (2⁶R^{-3/4})²` (`R^{3/4} = √(R√R)`). -/
lemma sqrt_bound {I R : ℝ} (hR : 0 < R) (hI : I ^ 2 ≤ 2 ^ 24 / R ^ 3) :
    I ≤ (2 ^ 6 / √(R * √R)) ^ 2 := by
  have e : ((2 : ℝ) ^ 6 / √(R * √R)) ^ 2 = 2 ^ 12 / (R * √R) := by
    rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num
  rw [e]
  refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) (hI.trans ?_)
  rw [div_pow, mul_pow, Real.sq_sqrt hR.le]
  norm_num
  ring_nf
  exact le_refl _

end Trunc

/-! ### Components of pairs -/

section Comp

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- The component projections `π₀ = fst`, `π₁ = snd`. -/
noncomputable def cpr (i : Fin 2) : 𝓗 × 𝓗 →L[ℂ] 𝓗 :=
  if i = 0 then ContinuousLinearMap.fst ℂ 𝓗 𝓗 else ContinuousLinearMap.snd ℂ 𝓗 𝓗

/-- The component injections `ι₀ = inl`, `ι₁ = inr`. -/
noncomputable def cin (i : Fin 2) : 𝓗 →L[ℂ] 𝓗 × 𝓗 :=
  if i = 0 then ContinuousLinearMap.inl ℂ 𝓗 𝓗 else ContinuousLinearMap.inr ℂ 𝓗 𝓗

lemma pinner_cin_left (i : Fin 2) (u : 𝓗) (w : 𝓗 × 𝓗) :
    pinner (cin i u) w = inner ℂ u (cpr i w) := by
  fin_cases i <;> simp [pinner, cin, cpr]

lemma pinner_cin_right (i : Fin 2) (w : 𝓗 × 𝓗) (u : 𝓗) :
    pinner w (cin i u) = inner ℂ (cpr i w) u := by
  fin_cases i <;> simp [pinner, cin, cpr]

lemma pinner_eq_sum (p q : 𝓗 × 𝓗) :
    pinner p q = ∑ i : Fin 2, inner ℂ (cpr i p) (cpr i q) := by
  simp [pinner, Fin.sum_univ_two, cpr]

lemma norm_cpr_le (i : Fin 2) (w : 𝓗 × 𝓗) : ‖cpr i w‖ ≤ ‖w‖ := by
  fin_cases i
  · simpa [cpr] using norm_fst_le w
  · simpa [cpr] using norm_snd_le w

lemma norm_cin (i : Fin 2) (u : 𝓗) : ‖cin i u‖ = ‖u‖ := by
  fin_cases i <;> simp [cin, Prod.norm_def]

lemma cpr_cin_self (i : Fin 2) (u : 𝓗) : cpr i (cin i u) = u := by
  fin_cases i <;> simp [cpr, cin]

lemma cpr_cin_ne {i k : Fin 2} (h : i ≠ k) (u : 𝓗) : cpr i (cin k u) = 0 := by
  fin_cases i <;> fin_cases k <;> simp_all [cpr, cin]

lemma norm_le_of_cpr {w : 𝓗 × 𝓗} {A : ℝ} (h : ∀ i, ‖cpr i w‖ ≤ A) : ‖w‖ ≤ A := by
  rw [Prod.norm_def]
  exact max_le (by simpa [cpr] using h 0) (by simpa [cpr] using h 1)

/-- The truncated weight on pairs, `E²_n = diag(E_n, E_n)`. -/
noncomputable def E2 (n : ℕ) (x₀ : ℝ) {c : ℝ} (hc : 0 ≤ c) : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗 :=
  (Etr n x₀ hc).prodMap (Etr n x₀ hc)

lemma cpr_E2 (i : Fin 2) (n : ℕ) (x₀ : ℝ) {c : ℝ} (hc : 0 ≤ c) (w : 𝓗 × 𝓗) :
    cpr i (E2 n x₀ hc w) = Etr n x₀ hc (cpr i w) := by
  fin_cases i <;> simp [cpr, E2]

lemma E2_cin (i : Fin 2) (n : ℕ) (x₀ : ℝ) {c : ℝ} (hc : 0 ≤ c) (u : 𝓗) :
    E2 n x₀ hc (cin i u) = cin i (Etr n x₀ hc u) := by
  fin_cases i <;> simp [cin, E2]

/-- **Multiplication by the weight commutes with the reaction matrix.** -/
lemma E2_react (V β γ ρ : Mult) (n : ℕ) (x₀ : ℝ) {c : ℝ} (hc : 0 ≤ c) (w : 𝓗 × 𝓗) :
    E2 n x₀ hc (reactOp V β γ ρ w) = reactOp V β γ ρ (E2 n x₀ hc w) := by
  simp only [E2, ContinuousLinearMap.coe_prodMap', Prod.map_apply, reactOp_apply, map_add,
    Etr_mult, Prod.map_fst, Prod.map_snd]

/-- Weighted bounds of a pair from truncated bounds of the pair (Fatou in each component). -/
lemma weighted_of_trunc2 (x₀ : ℝ) {c A : ℝ} (hc : 0 ≤ c) (w : 𝓗 × 𝓗)
    (h : ∀ n, ‖E2 n x₀ hc w‖ ≤ A) (i : Fin 2) :
    WInt x₀ c (cpr i w) ∧ wI x₀ c (cpr i w) ≤ A ^ 2 :=
  weighted_of_trunc x₀ hc (cpr i w) fun n => by
    rw [← cpr_E2]; exact (norm_cpr_le i _).trans (h n)

end Comp

/-! ### The coupled weighted bounds -/

lemma cz_nonneg (z : ℂ) : (0 : ℝ) ≤ √‖z‖ / 65 := by positivity

/-- `R^{-3/4}` in the form `2⁶/√(R√R)` (the square root of the round-1 bound `2¹²R^{-3/2}`). -/
noncomputable def rq (R : ℝ) : ℝ := 2 ^ 6 / √(R * √R)

lemma rq_nonneg (R : ℝ) : 0 ≤ rq R := by unfold rq; positivity

lemma rq_sq {R : ℝ} (hR : 0 < R) : rq R ^ 2 = 2 ^ 12 / (R * √R) := by
  unfold rq; rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num

namespace CoupledData

variable {a : ℝ} {C : CoupledData a}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

variable (C) in
/-- The scalar data of the component `i`. -/
noncomputable def Dc (i : Fin 2) : ScalarData a := if i = 0 then C.D0 else C.D1

lemma Good.dc {z : ℂ} (h : C.Good z) (i : Fin 2) : (C.Dc i).Good z := by
  unfold Dc; split_ifs
  exacts [h.d0, h.d1]

lemma cpr_R0 (i : Fin 2) (z : ℂ) (w : 𝓗 × 𝓗) :
    cpr i (C.R0 z w) = (C.Dc i).inv z (cpr i w) := by
  fin_cases i <;> simp [cpr, Dc, R0_apply]

lemma cpr_R0adj (i : Fin 2) (z : ℂ) (w : 𝓗 × 𝓗) :
    cpr i (C.R0adj z w) = ContinuousLinearMap.adjoint ((C.Dc i).inv z) (cpr i w) := by
  fin_cases i <;> simp [cpr, Dc, R0adj_apply]

lemma pinner_MT (p q : 𝓗 × 𝓗) : pinner p (C.MT q) = pinner (C.M p) q :=
  pinner_reactOp _ _ _ _ p q

lemma pinner_inv' {z : ℂ} (h : C.Good z) (p q : 𝓗 × 𝓗) :
    pinner (C.inv z q) p = pinner q (C.adj z p) := by
  rw [← pinner_conj, pinner_inv h, pinner_conj]

lemma E2_R0 {z : ℂ} (h : C.Good z) (n : ℕ) (x₀ : ℝ) (w : 𝓗 × 𝓗) :
    ‖E2 n x₀ (cz_nonneg z) (C.R0 z w)‖ ≤ 32 / ‖z‖ * ‖E2 n x₀ (cz_nonneg z) w‖ := by
  apply norm_le_of_cpr
  intro i
  rw [cpr_E2, cpr_R0]
  calc _ ≤ 32 / ‖z‖ * ‖Etr n x₀ (cz_nonneg z) (cpr i w)‖ :=
        Etr_wb h.pos (ScalarData.wb_inv (h.dc i)) n x₀ (cpr i w)
    _ ≤ 32 / ‖z‖ * ‖E2 n x₀ (cz_nonneg z) w‖ := by
        have := h.pos
        gcongr
        rw [← cpr_E2]; exact norm_cpr_le _ _

lemma E2_R0adj {z : ℂ} (h : C.Good z) (n : ℕ) (x₀ : ℝ) (w : 𝓗 × 𝓗) :
    ‖E2 n x₀ (cz_nonneg z) (C.R0adj z w)‖ ≤ 32 / ‖z‖ * ‖E2 n x₀ (cz_nonneg z) w‖ := by
  apply norm_le_of_cpr
  intro i
  rw [cpr_E2, cpr_R0adj]
  obtain ⟨hS, hW⟩ := ScalarData.wb_adj (h.dc i)
  calc _ ≤ 32 / ‖z‖ * ‖Etr n x₀ (cz_nonneg z) (cpr i w)‖ := Etr_wb h.pos hW n x₀ (cpr i w)
    _ ≤ 32 / ‖z‖ * ‖E2 n x₀ (cz_nonneg z) w‖ := by
        have := h.pos
        gcongr
        rw [← cpr_E2]; exact norm_cpr_le _ _

lemma E2_M (n : ℕ) (x₀ : ℝ) {c : ℝ} (hc : 0 ≤ c) (w : 𝓗 × 𝓗) :
    ‖E2 n x₀ hc (C.M w)‖ ≤ C.K * ‖E2 n x₀ hc w‖ := by
  rw [show C.M w = reactOp C.Vm C.β C.γ C.ρ w from rfl, E2_react]
  exact ((C.M).le_opNorm _).trans (mul_le_mul_of_nonneg_right C.norm_M_le (norm_nonneg _))

lemma E2_MT (n : ℕ) (x₀ : ℝ) {c : ℝ} (hc : 0 ≤ c) (w : 𝓗 × 𝓗) :
    ‖E2 n x₀ hc (C.MT w)‖ ≤ C.K * ‖E2 n x₀ hc w‖ := by
  rw [show C.MT w = reactOp C.Vm C.γ C.β C.ρ w from rfl, E2_react]
  exact ((C.MT).le_opNorm _).trans (mul_le_mul_of_nonneg_right C.norm_MT_le (norm_nonneg _))

/-- The a priori bound behind the weighted bounds: `X ≤ A + B`, `B ≤ (32/R)KX`, `64K ≤ R` give
`X ≤ 2A`. -/
lemma absorb {X A B R K : ℝ} (hR : 0 < R) (hK : 64 * K ≤ R) (hX0 : 0 ≤ X) (h1 : X ≤ A + B)
    (h2 : B ≤ 32 / R * (K * X)) : X ≤ 2 * A := by
  have h3 : 32 / R * (K * X) ≤ 1 / 2 * X := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hX0
    rw [div_mul_eq_mul_div, div_le_iff₀ hR]; linarith
  linarith

/-- **The weighted operator bound for `R(z)`** (truncated form): `‖E²_nR(z)g‖ ≤ (64/R)‖E²_ng‖`. -/
theorem E2_inv {z : ℂ} (h : C.Good z) (n : ℕ) (x₀ : ℝ) (g : 𝓗 × 𝓗) :
    ‖E2 n x₀ (cz_nonneg z) (C.inv z g)‖ ≤ 64 / ‖z‖ * ‖E2 n x₀ (cz_nonneg z) g‖ := by
  have e : C.inv z g = C.R0 z g + C.R0 z (C.M (C.inv z g)) := by
    have := congrArg (fun A : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗 => A g) (C.inv_expand h).1
    simpa only [add_apply, mul_apply_eq_comp] using this
  have h1 : ‖E2 n x₀ (cz_nonneg z) (C.inv z g)‖ ≤ ‖E2 n x₀ (cz_nonneg z) (C.R0 z g)‖ +
      ‖E2 n x₀ (cz_nonneg z) (C.R0 z (C.M (C.inv z g)))‖ := by
    conv_lhs => rw [e]
    rw [map_add]; exact norm_add_le _ _
  have h2 : ‖E2 n x₀ (cz_nonneg z) (C.R0 z (C.M (C.inv z g)))‖ ≤
      32 / ‖z‖ * (C.K * ‖E2 n x₀ (cz_nonneg z) (C.inv z g)‖) :=
    (E2_R0 h n x₀ _).trans (by have := h.pos; gcongr; exact E2_M n x₀ _ _)
  have h3 := absorb h.pos h.2.2 (norm_nonneg _) h1 h2
  have h4 := E2_R0 h n x₀ g
  calc _ ≤ 2 * ‖E2 n x₀ (cz_nonneg z) (C.R0 z g)‖ := h3
    _ ≤ 2 * (32 / ‖z‖ * ‖E2 n x₀ (cz_nonneg z) g‖) := by gcongr
    _ = 64 / ‖z‖ * ‖E2 n x₀ (cz_nonneg z) g‖ := by ring

/-- **The weighted operator bound for `R†(z)`** (truncated form). -/
theorem E2_adj {z : ℂ} (h : C.Good z) (n : ℕ) (x₀ : ℝ) (g : 𝓗 × 𝓗) :
    ‖E2 n x₀ (cz_nonneg z) (C.adj z g)‖ ≤ 64 / ‖z‖ * ‖E2 n x₀ (cz_nonneg z) g‖ := by
  have e : C.adj z g = C.R0adj z g + C.R0adj z (C.MT (C.adj z g)) := by
    have := congrArg (fun A : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗 => A g) (C.adj_expand h).1
    simpa only [add_apply, mul_apply_eq_comp] using this
  have h1 : ‖E2 n x₀ (cz_nonneg z) (C.adj z g)‖ ≤ ‖E2 n x₀ (cz_nonneg z) (C.R0adj z g)‖ +
      ‖E2 n x₀ (cz_nonneg z) (C.R0adj z (C.MT (C.adj z g)))‖ := by
    conv_lhs => rw [e]
    rw [map_add]; exact norm_add_le _ _
  have h2 : ‖E2 n x₀ (cz_nonneg z) (C.R0adj z (C.MT (C.adj z g)))‖ ≤
      32 / ‖z‖ * (C.K * ‖E2 n x₀ (cz_nonneg z) (C.adj z g)‖) :=
    (E2_R0adj h n x₀ _).trans (by have := h.pos; gcongr; exact E2_MT n x₀ _ _)
  have h3 := absorb h.pos h.2.2 (norm_nonneg _) h1 h2
  have h4 := E2_R0adj h n x₀ g
  calc _ ≤ 2 * ‖E2 n x₀ (cz_nonneg z) (C.R0adj z g)‖ := h3
    _ ≤ 2 * (32 / ‖z‖ * ‖E2 n x₀ (cz_nonneg z) g‖) := by gcongr
    _ = 64 / ‖z‖ * ‖E2 n x₀ (cz_nonneg z) g‖ := by ring

/-! ### Rows, columns and the matrix kernel -/

lemma conjRep_zero' (ha : 0 < a) (x : ℝ) (hx : 0 ≤ x) : conjRep ha (0 : 𝓗) x = 0 := by
  have h0 : (0 : 𝓗) ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨0, zero_mem _⟩
  have := conjRep_smul_of_mem ha 0 h0 (by rw [zero_smul]; exact h0) hx
  rwa [zero_smul, zero_mul] at this

lemma inv_mem_form {z : ℂ} (h : C.Good z) (g : 𝓗 × 𝓗) (i : Fin 2) :
    cpr i (C.inv z g) ∈ formDomain C.ha := by
  have hm := Submodule.mem_prod.mp (isResolventOn_good (C := C).mem z h g)
  fin_cases i
  · simpa [cpr] using mem_formDomain_of_ouDomain C.ha ⟨_, hm.1⟩
  · simpa [cpr] using mem_formDomain_of_ouDomain C.ha ⟨_, hm.2⟩

lemma cpr_cin_form (ha : 0 < a) (i k : Fin 2) {u : 𝓗} (hu : u ∈ formDomain ha) :
    cpr i (cin k u) ∈ formDomain ha := by
  by_cases hik : i = k
  · subst hik; rwa [cpr_cin_self]
  · rw [cpr_cin_ne hik]; exact mem_formDomain_of_ouDomain ha ⟨0, zero_mem _⟩

variable (C) in
/-- **The rows** `K_{x,i} = ι_ik_x + R†Mᵀι_ik_x` of the coupled resolvent. -/
noncomputable def crow (z : ℂ) (i : Fin 2) (x : ℝ) : 𝓗 × 𝓗 :=
  cin i ((C.Dc i).row z x) + C.adj z (C.MT (cin i ((C.Dc i).row z x)))

variable (C) in
/-- **The columns** `J_{y,k} = ι_kj_y + RMι_kj_y` of the coupled resolvent. -/
noncomputable def ccol (z : ℂ) (k : Fin 2) (y : ℝ) : 𝓗 × 𝓗 :=
  cin k ((C.Dc k).col z y) + C.inv z (C.M (cin k ((C.Dc k).col z y)))

variable (C) in
/-- **The common-conjugated matrix kernel** `R̂_{ik}(z; x, y) = √m(x)(J_{y,k})_i^(x)`. -/
noncomputable def ckernel (z : ℂ) (i k : Fin 2) (x y : ℝ) : ℂ :=
  conjRep C.ha (cpr i (C.ccol z k y)) x

variable (C) in
/-- The kernel of `R(z)²` (so `∂_zR̂ = -ckernel1`, the kernel of `∂_zR = -R²`). -/
noncomputable def ckernel1 (z : ℂ) (i k : Fin 2) (x y : ℝ) : ℂ :=
  conjRep C.ha (cpr i (C.inv z (C.ccol z k y))) x

variable (C) in
/-- The kernel of `R(z)³` (so `∂_z²R̂ = 2ckernel2`, the kernel of `∂_z²R = 2R³`). -/
noncomputable def ckernel2 (z : ℂ) (i k : Fin 2) (x y : ℝ) : ℂ :=
  conjRep C.ha (cpr i (C.inv z (C.inv z (C.ccol z k y)))) x

/-- **The rows represent `R(z)`**: `√m(x)(R(z)g)_i^(x) = ⟨⟨K_{x,i}, g⟩⟩`. -/
theorem crow_spec {z : ℂ} (h : C.Good z) (i : Fin 2) {x : ℝ} (hx : 0 ≤ x) (g : 𝓗 × 𝓗) :
    conjRep C.ha (cpr i (C.inv z g)) x = pinner (C.crow z i x) g := by
  have e : C.inv z g = C.R0 z g + C.R0 z (C.M (C.inv z g)) := by
    have := congrArg (fun A : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗 => A g) (C.inv_expand h).1
    simpa only [add_apply, mul_apply_eq_comp] using this
  have hi := h.dc i
  rw [e, map_add, cpr_R0, cpr_R0]
  have hf1 : (C.Dc i).inv z (cpr i g) ∈ formDomain C.ha :=
    mem_formDomain_of_ouDomain C.ha ⟨_, ScalarData.inv_mem hi _⟩
  have hf2 : (C.Dc i).inv z (cpr i (C.M (C.inv z g))) ∈ formDomain C.ha :=
    mem_formDomain_of_ouDomain C.ha ⟨_, ScalarData.inv_mem hi _⟩
  have hf3 : (C.Dc i).inv z (cpr i g) + (C.Dc i).inv z (cpr i (C.M (C.inv z g))) ∈
      formDomain C.ha := by
    rw [← map_add]; exact mem_formDomain_of_ouDomain C.ha ⟨_, ScalarData.inv_mem hi _⟩
  rw [conjRep_add_of_mem C.ha hf1 hf2 hf3 hx, (ScalarData.row_spec hi hx).2.1,
    (ScalarData.row_spec hi hx).2.1, crow, pinner_add_left, ← pinner_inv h, ← C.pinner_M,
    pinner_cin_left, pinner_cin_left]

/-- **The columns represent `R†(z)`**: `√m(y)(R†(z)g)_k^(y) = ⟨⟨J_{y,k}, g⟩⟩`. -/
theorem ccol_spec {z : ℂ} (h : C.Good z) (k : Fin 2) {y : ℝ} (hy : 0 ≤ y) (g : 𝓗 × 𝓗) :
    conjRep C.ha (cpr k (C.adj z g)) y = pinner (C.ccol z k y) g := by
  have e : C.adj z g = C.R0adj z g + C.R0adj z (C.MT (C.adj z g)) := by
    have := congrArg (fun A : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗 => A g) (C.adj_expand h).1
    simpa only [add_apply, mul_apply_eq_comp] using this
  have hk := h.dc k
  rw [e, map_add, cpr_R0adj, cpr_R0adj]
  have hf1 := ScalarData.adj_mem_form hk (cpr k g)
  have hf2 := ScalarData.adj_mem_form hk (cpr k (C.MT (C.adj z g)))
  have hf3 : ContinuousLinearMap.adjoint ((C.Dc k).inv z) (cpr k g) +
      ContinuousLinearMap.adjoint ((C.Dc k).inv z) (cpr k (C.MT (C.adj z g))) ∈
      formDomain C.ha := by
    rw [← map_add]; exact ScalarData.adj_mem_form hk _
  rw [conjRep_add_of_mem C.ha hf1 hf2 hf3 hy, (ScalarData.col_spec hk hy).2.1,
    (ScalarData.col_spec hk hy).2.1, ccol, pinner_add_left, pinner_inv' h, ← C.pinner_MT,
    pinner_cin_left, pinner_cin_left]

/-- The columns lie in the form domain. -/
lemma ccol_mem_form {z : ℂ} (h : C.Good z) (i k : Fin 2) {y : ℝ} (hy : 0 ≤ y) :
    cpr i (C.ccol z k y) ∈ formDomain C.ha := by
  unfold ccol
  rw [map_add]
  exact add_mem_formDomain C.ha
    (cpr_cin_form C.ha i k (ScalarData.col_spec (h.dc k) hy).2.2.2.2.1) (inv_mem_form h _ i)

/-- **The structure of the matrix kernel**: `R̂_{ik}(x, y) = δ_{ik}Φ̂^{(k)}(x, y) +
⟨⟨K_{x,i}, Mι_kj_y⟩⟩`. -/
theorem ckernel_eq {z : ℂ} (h : C.Good z) (i k : Fin 2) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    C.ckernel z i k x y = (if i = k then (C.Dc k).kernel z x y else 0) +
      pinner (C.crow z i x) (C.M (cin k ((C.Dc k).col z y))) := by
  have hj := (ScalarData.col_spec (h.dc k) hy).2.2.2.2.1
  have hf1 : cpr i (cin k ((C.Dc k).col z y)) ∈ formDomain C.ha := cpr_cin_form C.ha i k hj
  have hf2 := inv_mem_form h (C.M (cin k ((C.Dc k).col z y))) i
  unfold ckernel ccol
  rw [map_add, conjRep_add_of_mem C.ha hf1 hf2 (add_mem_formDomain C.ha hf1 hf2) hx,
    crow_spec h i hx]
  congr 1
  by_cases hik : i = k
  · subst hik
    rw [cpr_cin_self]
    simp only [ite_true]
    rfl
  · rw [cpr_cin_ne hik, conjRep_zero' C.ha x hx]
    simp [hik]

lemma ckernel1_eq {z : ℂ} (h : C.Good z) (i k : Fin 2) {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    C.ckernel1 z i k x y = pinner (C.crow z i x) (C.ccol z k y) :=
  crow_spec h i hx _

lemma ckernel2_eq {z : ℂ} (h : C.Good z) (i k : Fin 2) {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    C.ckernel2 z i k x y = pinner (C.crow z i x) (C.inv z (C.ccol z k y)) :=
  crow_spec h i hx _

/-! ### The truncated weighted bounds of the rows and columns -/

lemma K_absorb {z : ℂ} (h : C.Good z) {A : ℝ} (hA : 0 ≤ A) : 64 / ‖z‖ * (C.K * A) ≤ A := by
  have hz := h.pos
  rw [← mul_assoc, div_mul_eq_mul_div]
  calc 64 * C.K / ‖z‖ * A ≤ 1 * A := by
        apply mul_le_mul_of_nonneg_right _ hA
        rw [div_le_one hz]; exact h.2.2
    _ = A := one_mul A

lemma trunc_row {z : ℂ} (h : C.Good z) (i : Fin 2) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    ‖Etr n x (cz_nonneg z) ((C.Dc i).row z x)‖ ≤ rq ‖z‖ := by
  obtain ⟨-, -, hi, hb⟩ := ScalarData.row_spec (h.dc i) hx
  have hI := sqrt_bound h.pos hb
  calc _ ≤ √(wI x (√‖z‖ / 65) ((C.Dc i).row z x)) := Etr_le_wI n x _ hi
    _ ≤ √((rq ‖z‖) ^ 2) := Real.sqrt_le_sqrt hI
    _ = rq ‖z‖ := Real.sqrt_sq (rq_nonneg _)

lemma trunc_col {z : ℂ} (h : C.Good z) (k : Fin 2) {y : ℝ} (hy : 0 ≤ y) (n : ℕ) :
    ‖Etr n y (cz_nonneg z) ((C.Dc k).col z y)‖ ≤ rq ‖z‖ := by
  obtain ⟨-, -, hi, hb, -, -⟩ := ScalarData.col_spec (h.dc k) hy
  have hI := sqrt_bound h.pos hb
  calc _ ≤ √(wI y (√‖z‖ / 65) ((C.Dc k).col z y)) := Etr_le_wI n y _ hi
    _ ≤ √((rq ‖z‖) ^ 2) := Real.sqrt_le_sqrt hI
    _ = rq ‖z‖ := Real.sqrt_sq (rq_nonneg _)

lemma trunc_crow {z : ℂ} (h : C.Good z) (i : Fin 2) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    ‖E2 n x (cz_nonneg z) (C.crow z i x)‖ ≤ 2 * rq ‖z‖ := by
  have h1 : ‖E2 n x (cz_nonneg z) (cin i ((C.Dc i).row z x))‖ ≤ rq ‖z‖ := by
    rw [E2_cin, norm_cin]; exact trunc_row h i hx n
  have h2 : ‖E2 n x (cz_nonneg z) (C.adj z (C.MT (cin i ((C.Dc i).row z x))))‖ ≤ rq ‖z‖ := by
    refine (E2_adj h n x _).trans ((?_ : _ ≤ 64 / ‖z‖ * (C.K * rq ‖z‖)).trans
      (K_absorb h (rq_nonneg _)))
    have := h.pos
    gcongr
    exact (E2_MT n x _ _).trans (by gcongr; exact C.K_nonneg)
  unfold crow
  rw [map_add]
  linarith [norm_add_le (E2 n x (cz_nonneg z) (cin i ((C.Dc i).row z x)))
    (E2 n x (cz_nonneg z) (C.adj z (C.MT (cin i ((C.Dc i).row z x)))))]

lemma trunc_Mcol {z : ℂ} (h : C.Good z) (k : Fin 2) {y : ℝ} (hy : 0 ≤ y) (n : ℕ) :
    ‖E2 n y (cz_nonneg z) (C.M (cin k ((C.Dc k).col z y)))‖ ≤ C.K * rq ‖z‖ := by
  refine (E2_M n y _ _).trans ?_
  rw [E2_cin, norm_cin]
  exact mul_le_mul_of_nonneg_left (trunc_col h k hy n) C.K_nonneg

lemma trunc_ccol {z : ℂ} (h : C.Good z) (k : Fin 2) {y : ℝ} (hy : 0 ≤ y) (n : ℕ) :
    ‖E2 n y (cz_nonneg z) (C.ccol z k y)‖ ≤ 2 * rq ‖z‖ := by
  have h1 : ‖E2 n y (cz_nonneg z) (cin k ((C.Dc k).col z y))‖ ≤ rq ‖z‖ := by
    rw [E2_cin, norm_cin]; exact trunc_col h k hy n
  have h2 : ‖E2 n y (cz_nonneg z) (C.inv z (C.M (cin k ((C.Dc k).col z y))))‖ ≤ rq ‖z‖ := by
    refine (E2_inv h n y _).trans ((?_ : _ ≤ 64 / ‖z‖ * (C.K * rq ‖z‖)).trans
      (K_absorb h (rq_nonneg _)))
    have := h.pos
    gcongr
    exact trunc_Mcol h k hy n
  unfold ccol
  rw [map_add]
  linarith [norm_add_le (E2 n y (cz_nonneg z) (cin k ((C.Dc k).col z y)))
    (E2 n y (cz_nonneg z) (C.inv z (C.M (cin k ((C.Dc k).col z y)))))]

/-! ### The point bounds -/

/-- The weighted Cauchy–Schwarz inequality for the pairing. -/
lemma pinner_le_weighted {z : ℂ} {x y : ℝ} {p q : 𝓗 × 𝓗} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp : ∀ n, ‖E2 n x (cz_nonneg z) p‖ ≤ A) (hq : ∀ n, ‖E2 n y (cz_nonneg z) q‖ ≤ B) :
    ‖pinner p q‖ ≤ 2 * (A * B) * Real.exp (-(√‖z‖ / 65 * |x - y|)) := by
  rw [pinner_eq_sum, Fin.sum_univ_two]
  have b : ∀ i, ‖inner ℂ (cpr i p) (cpr i q)‖ ≤
      A * B * Real.exp (-(√‖z‖ / 65 * |x - y|)) := fun i => by
    obtain ⟨hp1, hp2⟩ := weighted_of_trunc2 x (cz_nonneg z) p hp i
    obtain ⟨hq1, hq2⟩ := weighted_of_trunc2 y (cz_nonneg z) q hq i
    exact inner_le_weighted (cz_nonneg z) hp1 hq1 hp2 hq2 hA hB
  have := norm_add_le (inner ℂ (cpr 0 p) (cpr 0 q)) (inner ℂ (cpr 1 p) (cpr 1 q))
  linarith [b 0, b 1]

lemma arith0 {R K : ℝ} (hR : 0 < R) (hK : 64 * K ≤ R) :
    2 * (2 * rq R * (K * rq R)) ≤ 256 / √R := by
  have hs : 0 < √R := Real.sqrt_pos.mpr hR
  have e : 2 * (2 * rq R * (K * rq R)) = 4 * K * (2 ^ 12 / (R * √R)) := by
    rw [← rq_sq hR]; ring
  rw [e]
  have h1 : 4 * K * (2 ^ 12 / (R * √R)) ≤ 4 * (R / 64) * (2 ^ 12 / (R * √R)) := by
    gcongr; linarith
  calc _ ≤ _ := h1
    _ = 256 / √R := by field_simp; ring

/-- **Corollary `agmonv4:coupled`, the point bound of the matrix kernel** (`j = 0`):
`|R̂_{ik}(z; x, y)| ≤ 384R^{-1/2}e^{-c√R|x - y|}`, `c = 1/65`. -/
theorem ckernel_bound {z : ℂ} (h : C.Good z) (i k : Fin 2) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ‖C.ckernel z i k x y‖ ≤ 384 / √‖z‖ * Real.exp (-(√‖z‖ / 65 * |x - y|)) := by
  have hz := h.pos
  rw [ckernel_eq h i k hx hy]
  have h1 : ‖(if i = k then (C.Dc k).kernel z x y else 0)‖ ≤
      128 / √‖z‖ * Real.exp (-(√‖z‖ / 65 * |x - y|)) := by
    split_ifs
    · exact ScalarData.kernel_bound' (h.dc k) hx hy
    · rw [norm_zero]; positivity
  have h2 := pinner_le_weighted (z := z) (x := x) (y := y) (mul_nonneg zero_le_two (rq_nonneg _))
    (mul_nonneg C.K_nonneg (rq_nonneg _)) (trunc_crow h i hx) (trunc_Mcol h k hy)
  have h3 := arith0 hz h.2.2
  have h4 : 2 * (2 * rq ‖z‖ * (C.K * rq ‖z‖)) * Real.exp (-(√‖z‖ / 65 * |x - y|)) ≤
      256 / √‖z‖ * Real.exp (-(√‖z‖ / 65 * |x - y|)) :=
    mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ 128 / √‖z‖ * Real.exp (-(√‖z‖ / 65 * |x - y|)) +
          256 / √‖z‖ * Real.exp (-(√‖z‖ / 65 * |x - y|)) := add_le_add h1 (h2.trans h4)
    _ = 384 / √‖z‖ * Real.exp (-(√‖z‖ / 65 * |x - y|)) := by ring

/-- **The point bound of the kernel of `R²`** (`j = 1`):
`|∂_zR̂_{ik}(z; x, y)| ≤ 2¹⁵R^{-3/2}e^{-c√R|x - y|}`. -/
theorem ckernel1_bound {z : ℂ} (h : C.Good z) (i k : Fin 2) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ‖C.ckernel1 z i k x y‖ ≤ 2 ^ 15 / (‖z‖ * √‖z‖) * Real.exp (-(√‖z‖ / 65 * |x - y|)) := by
  have hz := h.pos
  rw [ckernel1_eq h i k hx y]
  have h2 := pinner_le_weighted (z := z) (x := x) (y := y) (mul_nonneg zero_le_two (rq_nonneg _))
    (mul_nonneg zero_le_two (rq_nonneg _)) (trunc_crow h i hx) (trunc_ccol h k hy)
  refine h2.trans (le_of_eq ?_)
  congr 1
  rw [show 2 * (2 * rq ‖z‖ * (2 * rq ‖z‖)) = 8 * rq ‖z‖ ^ 2 by ring, rq_sq hz]
  ring

/-- **The point bound of the kernel of `R³`** (`j = 2`):
`|∂_z²R̂_{ik}(z; x, y)| ≤ 2²²R^{-5/2}e^{-c√R|x - y|}` (`∂_z²R̂ = 2ckernel2`). -/
theorem ckernel2_bound {z : ℂ} (h : C.Good z) (i k : Fin 2) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ‖C.ckernel2 z i k x y‖ ≤ 2 ^ 21 / (‖z‖ ^ 2 * √‖z‖) * Real.exp (-(√‖z‖ / 65 * |x - y|)) := by
  have hz := h.pos
  rw [ckernel2_eq h i k hx y]
  have hq : ∀ n, ‖E2 n y (cz_nonneg z) (C.inv z (C.ccol z k y))‖ ≤ 64 / ‖z‖ * (2 * rq ‖z‖) :=
    fun n => (E2_inv h n y _).trans (by gcongr; exact trunc_ccol h k hy n)
  have h2 := pinner_le_weighted (z := z) (x := x) (y := y) (mul_nonneg zero_le_two (rq_nonneg _))
    (mul_nonneg (by positivity) (mul_nonneg zero_le_two (rq_nonneg _))) (trunc_crow h i hx) hq
  refine h2.trans (le_of_eq ?_)
  congr 1
  rw [show 2 * (2 * rq ‖z‖ * (64 / ‖z‖ * (2 * rq ‖z‖))) = 512 / ‖z‖ * rq ‖z‖ ^ 2 by ring,
    rq_sq hz]
  field_simp
  ring

/-! ### The rows and columns of the derivative kernels, and the weighted bounds -/

/-- The rows of the kernel of `R²`: `√m(x)(R²g)_i^(x) = ⟨⟨R†K_{x,i}, g⟩⟩`. -/
theorem crow1_spec {z : ℂ} (h : C.Good z) (i : Fin 2) {x : ℝ} (hx : 0 ≤ x) (g : 𝓗 × 𝓗) :
    conjRep C.ha (cpr i (C.inv z (C.inv z g))) x = pinner (C.adj z (C.crow z i x)) g := by
  rw [crow_spec h i hx, pinner_inv h]

/-- The rows of the kernel of `R³`: `√m(x)(R³g)_i^(x) = ⟨⟨R†²K_{x,i}, g⟩⟩`. -/
theorem crow2_spec {z : ℂ} (h : C.Good z) (i : Fin 2) {x : ℝ} (hx : 0 ≤ x) (g : 𝓗 × 𝓗) :
    conjRep C.ha (cpr i (C.inv z (C.inv z (C.inv z g)))) x =
      pinner (C.adj z (C.adj z (C.crow z i x))) g := by
  rw [crow_spec h i hx, pinner_inv h, pinner_inv h]

/-- The columns of the kernel of `R²`: `√m(y)(R†²g)_k^(y) = ⟨⟨RJ_{y,k}, g⟩⟩`. -/
theorem ccol1_spec {z : ℂ} (h : C.Good z) (k : Fin 2) {y : ℝ} (hy : 0 ≤ y) (g : 𝓗 × 𝓗) :
    conjRep C.ha (cpr k (C.adj z (C.adj z g))) y = pinner (C.inv z (C.ccol z k y)) g := by
  rw [ccol_spec h k hy, pinner_inv' h]

/-- The columns of the kernel of `R³`: `√m(y)(R†³g)_k^(y) = ⟨⟨R²J_{y,k}, g⟩⟩`. -/
theorem ccol2_spec {z : ℂ} (h : C.Good z) (k : Fin 2) {y : ℝ} (hy : 0 ≤ y) (g : 𝓗 × 𝓗) :
    conjRep C.ha (cpr k (C.adj z (C.adj z (C.adj z g)))) y =
      pinner (C.inv z (C.inv z (C.ccol z k y))) g := by
  rw [ccol_spec h k hy, pinner_inv' h, pinner_inv' h]

/-- **Corollary `agmonv4:coupled`, the weighted columns** (`j = 0, 1, 2`): in each component `i`,
the columns `J_{y,k}`, `RJ_{y,k}`, `R²J_{y,k}` of the kernels of `R`, `R²`, `R³` satisfy
`∫e^{2c√R|t - y|}|·|²m ≤ (2⁷R^{-3/4})²`, `(2¹³R^{-7/4})²`, `(2¹⁹R^{-11/4})²`
(`2rq = 2⁷R^{-3/4}`, `c = 1/65`). -/
theorem ccol_weighted {z : ℂ} (h : C.Good z) (i k : Fin 2) {y : ℝ} (hy : 0 ≤ y) :
    (WInt y (√‖z‖ / 65) (cpr i (C.ccol z k y)) ∧
      wI y (√‖z‖ / 65) (cpr i (C.ccol z k y)) ≤ (2 * rq ‖z‖) ^ 2) ∧
    (WInt y (√‖z‖ / 65) (cpr i (C.inv z (C.ccol z k y))) ∧
      wI y (√‖z‖ / 65) (cpr i (C.inv z (C.ccol z k y))) ≤ (64 / ‖z‖ * (2 * rq ‖z‖)) ^ 2) ∧
    (WInt y (√‖z‖ / 65) (cpr i (C.inv z (C.inv z (C.ccol z k y)))) ∧
      wI y (√‖z‖ / 65) (cpr i (C.inv z (C.inv z (C.ccol z k y)))) ≤
        (64 / ‖z‖ * (64 / ‖z‖ * (2 * rq ‖z‖))) ^ 2) := by
  have hz := h.pos
  have h0 := trunc_ccol h k hy
  have h1 : ∀ n, ‖E2 n y (cz_nonneg z) (C.inv z (C.ccol z k y))‖ ≤ 64 / ‖z‖ * (2 * rq ‖z‖) :=
    fun n => (E2_inv h n y _).trans (by gcongr; exact h0 n)
  have h2 : ∀ n, ‖E2 n y (cz_nonneg z) (C.inv z (C.inv z (C.ccol z k y)))‖ ≤
      64 / ‖z‖ * (64 / ‖z‖ * (2 * rq ‖z‖)) :=
    fun n => (E2_inv h n y _).trans (by gcongr; exact h1 n)
  exact ⟨weighted_of_trunc2 y (cz_nonneg z) _ h0 i, weighted_of_trunc2 y (cz_nonneg z) _ h1 i,
    weighted_of_trunc2 y (cz_nonneg z) _ h2 i⟩

/-- **Corollary `agmonv4:coupled`, the weighted rows** (`j = 0, 1, 2`): in each component `k`,
the rows `K_{x,i}`, `R†K_{x,i}`, `R†²K_{x,i}` of the kernels of `R`, `R²`, `R³` satisfy
`∫e^{2c√R|t - x|}|·|²m ≤ (2⁷R^{-3/4})²`, `(2¹³R^{-7/4})²`, `(2¹⁹R^{-11/4})²`. -/
theorem crow_weighted {z : ℂ} (h : C.Good z) (i k : Fin 2) {x : ℝ} (hx : 0 ≤ x) :
    (WInt x (√‖z‖ / 65) (cpr k (C.crow z i x)) ∧
      wI x (√‖z‖ / 65) (cpr k (C.crow z i x)) ≤ (2 * rq ‖z‖) ^ 2) ∧
    (WInt x (√‖z‖ / 65) (cpr k (C.adj z (C.crow z i x))) ∧
      wI x (√‖z‖ / 65) (cpr k (C.adj z (C.crow z i x))) ≤ (64 / ‖z‖ * (2 * rq ‖z‖)) ^ 2) ∧
    (WInt x (√‖z‖ / 65) (cpr k (C.adj z (C.adj z (C.crow z i x)))) ∧
      wI x (√‖z‖ / 65) (cpr k (C.adj z (C.adj z (C.crow z i x)))) ≤
        (64 / ‖z‖ * (64 / ‖z‖ * (2 * rq ‖z‖))) ^ 2) := by
  have hz := h.pos
  have h0 := trunc_crow h i hx
  have h1 : ∀ n, ‖E2 n x (cz_nonneg z) (C.adj z (C.crow z i x))‖ ≤ 64 / ‖z‖ * (2 * rq ‖z‖) :=
    fun n => (E2_adj h n x _).trans (by gcongr; exact h0 n)
  have h2 : ∀ n, ‖E2 n x (cz_nonneg z) (C.adj z (C.adj z (C.crow z i x)))‖ ≤
      64 / ‖z‖ * (64 / ‖z‖ * (2 * rq ‖z‖)) :=
    fun n => (E2_adj h n x _).trans (by gcongr; exact h1 n)
  exact ⟨weighted_of_trunc2 x (cz_nonneg z) _ h0 k, weighted_of_trunc2 x (cz_nonneg z) _ h1 k,
    weighted_of_trunc2 x (cz_nonneg z) _ h2 k⟩

/-! ### The kernel identities -/

/-- `⟨⟨P, g⟩⟩ = Σ_i ∫_0^∞ conj(√m(x)(P_i)^(x))√m(x)g_i(x)dx` for `P` in the form domain. -/
lemma pinner_eq_integral (ha : 0 < a) {P : 𝓗 × 𝓗} (hP : ∀ i, cpr i P ∈ formDomain ha)
    (g : 𝓗 × 𝓗) :
    pinner P g = ∑ i : Fin 2, ∫ x in Ioi 0, conj (conjRep ha (cpr i P) x) *
      ((Real.exp (-(a * x ^ 2) / 4) : ℂ) * (cpr i g : 𝓗) x) := by
  rw [pinner_eq_sum]
  exact Finset.sum_congr rfl fun i _ => inner_eq_integral_conjRep ha (hP i) _

/-- **The kernel identity of the matrix kernel** (`R̂` is the kernel of `R(z)`, whose pairing
adjoint is `R†(z)`): `√m(y)(R†(z)g)_k^(y) = Σ_i∫_0^∞ conj R̂_{ik}(z; x, y)√m(x)g_i(x)dx`. -/
theorem ckernel_identity {z : ℂ} (h : C.Good z) (k : Fin 2) {y : ℝ} (hy : 0 ≤ y)
    (g : 𝓗 × 𝓗) :
    conjRep C.ha (cpr k (C.adj z g)) y = ∑ i : Fin 2, ∫ x in Ioi 0, conj (C.ckernel z i k x y) *
      ((Real.exp (-(a * x ^ 2) / 4) : ℂ) * (cpr i g : 𝓗) x) := by
  rw [ccol_spec h k hy]
  exact pinner_eq_integral C.ha (fun i => ccol_mem_form h i k hy) g

/-- The kernel identity of the kernel of `R²`. -/
theorem ckernel1_identity {z : ℂ} (h : C.Good z) (k : Fin 2) {y : ℝ} (hy : 0 ≤ y)
    (g : 𝓗 × 𝓗) :
    conjRep C.ha (cpr k (C.adj z (C.adj z g))) y = ∑ i : Fin 2, ∫ x in Ioi 0,
      conj (C.ckernel1 z i k x y) * ((Real.exp (-(a * x ^ 2) / 4) : ℂ) * (cpr i g : 𝓗) x) := by
  rw [ccol1_spec h k hy]
  exact pinner_eq_integral C.ha (fun i => inv_mem_form h _ i) g

/-- The kernel identity of the kernel of `R³`. -/
theorem ckernel2_identity {z : ℂ} (h : C.Good z) (k : Fin 2) {y : ℝ} (hy : 0 ≤ y)
    (g : 𝓗 × 𝓗) :
    conjRep C.ha (cpr k (C.adj z (C.adj z (C.adj z g)))) y = ∑ i : Fin 2, ∫ x in Ioi 0,
      conj (C.ckernel2 z i k x y) * ((Real.exp (-(a * x ^ 2) / 4) : ℂ) * (cpr i g : 𝓗) x) := by
  rw [ccol2_spec h k hy]
  exact pinner_eq_integral C.ha (fun i => inv_mem_form h _ i) g

end CoupledData

end ThermoBlowup.AgmonScalar
