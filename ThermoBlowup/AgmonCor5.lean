/-
# Task E, part 5: Corollary `agmonv4:coupled`, the kernel representation and the spectral
derivatives of the matrix kernel (milestone M2, end)

* `tendsto_avg_kernel`: the averaging argument of M0 for an abstract family of columns with a point
  bound;
* `CoupledData.ckernel_repr`, `ckernel1_repr`, `ckernel2_repr`: **the matrix kernels represent
  `R(z)`, `R(z)²`, `R(z)³`**: `√m(x)(R(z)g)_i^(x) = Σ_k∫_0^∞ R̂_{ik}(z; x, y)√m(y)g_k(y)dy`, and
  the same for `R²` (kernel `ckernel1`) and `R³` (kernel `ckernel2`);
* `CoupledData.hasDerivAt_ckernel`, `hasDerivAt_ckernel1`: on the open region `U`,
  `∂_zR̂_{ik}(z; x, y) = -ckernel1`, `∂_z(-ckernel1) = 2ckernel2`, so with `ckernel1_bound`,
  `ckernel2_bound` the point bounds `C_jR^{-j-1/2}e^{-c√R|x-y|}` hold for `∂_z^jR̂`, `j = 0, 1, 2`
  (`agmonv4_coupled_kernel`).
-/
import ThermoBlowup.AgmonCor4

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real ComplexConjugate

namespace ThermoBlowup.AgmonScalar

/-! ### The abstract averaging argument -/

section AbsKernel

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- The averages of a function with a point bound on `[x, x + 1]`. -/
lemma norm_inner_avg_le (ha : 0 < a) {x ε B c y : ℝ} (hx : 0 ≤ x) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hc : 0 ≤ c) (hB : 0 ≤ B) {u : 𝓗} (hu : u ∈ formDomain ha)
    (hpt : ∀ t, x ≤ t → t ≤ x + 1 → ‖conjRep ha u t‖ ≤ B * Real.exp (-(c * |t - y|))) :
    ‖inner ℂ (avgLp ha hx hε) u‖ ≤ B * Real.exp c * Real.exp (-(c * |x - y|)) := by
  set D := B * Real.exp c * Real.exp (-(c * |x - y|)) with hD
  rw [inner_avgLp ha hx hε hu, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hε]
  have hb : ‖∫ t in x..x + ε, conjRep ha u t‖ ≤ D * |x + ε - x| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [Set.uIoc_of_le (by linarith)] at ht
    refine (hpt t ht.1.le (by linarith [ht.2])).trans ?_
    have habs : |x - y| ≤ |t - y| + 1 := by
      have h1 : |x - y| ≤ |x - t| + |t - y| := abs_sub_le x t y
      have h2 : |x - t| ≤ 1 := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
      linarith
    have := mul_le_mul_of_nonneg_left habs hc
    rw [hD, mul_assoc, ← Real.exp_add]
    gcongr
    linarith
  rw [show x + ε - x = ε by ring, abs_of_pos hε] at hb
  calc ε⁻¹ * ‖∫ t in x..x + ε, conjRep ha u t‖ ≤ ε⁻¹ * (D * ε) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = D := by field_simp

/-- The dominating function of the averaging argument. -/
lemma integrand_bound {B c x y : ℝ} (hB : 0 ≤ B) {K : ℂ}
    (hK : ‖K‖ ≤ B * Real.exp c * Real.exp (-(c * |x - y|))) (w : ℂ) :
    ‖K * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * w)‖ ≤
      B * Real.exp c * (Real.exp (-(2 * c * |x - y|)) + ouW a y * ‖w‖ ^ 2) := by
  have hq : ‖(Real.exp (-(a * y ^ 2) / 4) : ℂ) * w‖ ^ 2 = ouW a y * ‖w‖ ^ 2 :=
    norm_sqrtm_mul_sq a y w
  have hp : Real.exp (-(c * |x - y|)) ^ 2 = Real.exp (-(2 * c * |x - y|)) := by
    rw [exp_sq]; ring_nf
  have hmm := mul_le_sq_add_sq (Real.exp (-(c * |x - y|))) ‖(Real.exp (-(a * y ^ 2) / 4) : ℂ) * w‖
  rw [hp, hq] at hmm
  calc ‖K * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * w)‖ =
        ‖K‖ * ‖(Real.exp (-(a * y ^ 2) / 4) : ℂ) * w‖ := norm_mul _ _
    _ ≤ (B * Real.exp c * Real.exp (-(c * |x - y|))) * ‖(Real.exp (-(a * y ^ 2) / 4) : ℂ) * w‖ :=
        mul_le_mul_of_nonneg_right hK (norm_nonneg _)
    _ = B * Real.exp c * (Real.exp (-(c * |x - y|)) * ‖(Real.exp (-(a * y ^ 2) / 4) : ℂ) * w‖) := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmm (by positivity)

/-- **The averaging argument for an abstract column family**: if `A_n` lies in the form domain,
`√m(y)(A_n)^(y) = ⟨J_y, w_{x,ε_n}⟩` for `y > 0`, the columns `J_y` lie in the form domain and
`|√m(t)(J_y)^(t)| ≤ Be^{-c|t - y|}` for `t ∈ [x, x + 1]`, then
`⟨A_n, g⟩ → ∫_0^∞ √m(x)(J_y)^(x)√m(y)g(y)dy`. -/
theorem tendsto_avg_kernel (ha : 0 < a) {x : ℝ} (hx : 0 ≤ x) (J : ℝ → 𝓗) (A : ℕ → 𝓗)
    {B c : ℝ} (hB : 0 ≤ B) (hc : 0 < c) (hJ : ∀ y, 0 ≤ y → J y ∈ formDomain ha)
    (hA : ∀ n, A n ∈ formDomain ha)
    (hAJ : ∀ n y, 0 < y → conjRep ha (A n) y = inner ℂ (J y) (avgLp ha hx (epsN_pos n)))
    (hpt : ∀ t y, x ≤ t → t ≤ x + 1 → 0 ≤ y →
      ‖conjRep ha (J y) t‖ ≤ B * Real.exp (-(c * |t - y|)))
    (g : 𝓗) :
    Tendsto (fun n => inner ℂ (A n) g) atTop
      (𝓝 (∫ y in Ioi 0, conjRep ha (J y) x * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y))) := by
  have hgm : AEStronglyMeasurable (g : ℝ → ℂ) (volume.restrict (Ioi 0)) :=
    (Lp.aestronglyMeasurable g).mono_ac (ouMeasure_ac a)
  have hsgm : AEStronglyMeasurable (fun y => (Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y)
      (volume.restrict (Ioi 0)) :=
    (by fun_prop : Continuous fun y : ℝ =>
      ((Real.exp (-(a * y ^ 2) / 4) : ℝ) : ℂ)).aestronglyMeasurable.mul hgm
  have e : ∀ n, inner ℂ (A n) g = ∫ y in Ioi 0, inner ℂ (avgLp ha hx (epsN_pos n)) (J y) *
      ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y) := by
    intro n
    rw [inner_eq_integral_conjRep ha (hA n) g]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    show conj (conjRep ha (A n) y) * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y) =
      inner ℂ (avgLp ha hx (epsN_pos n)) (J y) * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y)
    rw [hAJ n y hy, inner_conj_symm]
  have hm : ∀ n, AEStronglyMeasurable (fun y => inner ℂ (avgLp ha hx (epsN_pos n)) (J y))
      (volume.restrict (Ioi 0)) := by
    intro n
    have hcont : ContinuousOn (conjRep ha (A n)) (Ioi 0) :=
      (conjRep_continuousOn ha (hA n)).mono Ioi_subset_Ici_self
    refine (Complex.continuous_conj.comp_aestronglyMeasurable
      (hcont.aestronglyMeasurable measurableSet_Ioi)).congr
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun y hy => ?_))
    show conj (conjRep ha (A n) y) = inner ℂ (avgLp ha hx (epsN_pos n)) (J y)
    rw [hAJ n y hy, inner_conj_symm]
  have hbint : IntegrableOn (fun y => B * Real.exp c *
      (Real.exp (-(2 * c * |x - y|)) + ouW a y * ‖g y‖ ^ 2)) (Ioi 0) :=
    ((integrableOn_exp_abs (x := x) (by positivity : (0 : ℝ) < 2 * c)).add
      (integrableOn_sq_of_memLp ha (Lp.memLp g))).const_mul _
  rw [show (fun n => inner ℂ (A n) g) = fun n => ∫ y in Ioi 0,
    inner ℂ (avgLp ha hx (epsN_pos n)) (J y) * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y)
    from funext e]
  refine tendsto_integral_of_dominated_convergence _ (fun n => (hm n).mul hsgm) hbint
    (fun n => ?_) ?_
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun y hy => ?_)
    exact integrand_bound hB (norm_inner_avg_le ha hx (epsN_pos n) (epsN_le_one n) hc.le hB
      (hJ y hy.le) fun t ht1 ht2 => hpt t y ht1 ht2 hy.le) (g y)
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun y hy => ?_)
    exact (tendsto_inner_avg ha hx (hJ y hy.le)).mul_const _

end AbsKernel

/-! ### The kernel representations of `R`, `R²`, `R³` -/

namespace CoupledData

variable {a : ℝ} {C : CoupledData a}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

lemma adj_mem_form' {z : ℂ} (h : C.Good z) (w : 𝓗 × 𝓗) (k : Fin 2) :
    cpr k (C.adj z w) ∈ formDomain C.ha := by
  have e : C.adj z w = C.R0adj z (Ring.inverse (1 - C.MT * C.R0adj z) w) := rfl
  rw [e, cpr_R0adj]
  exact ScalarData.adj_mem_form (h.dc k) _

variable (C) in
/-- The averaging argument for an operator `S` with pairing adjoint `S†` whose columns `Q_{y,k}`
(`√m(y)(S†g)_k^(y) = ⟨⟨Q_{y,k}, g⟩⟩`) have a point bound: the kernel `√m(x)(Q_{y,k})_i^(x)`
represents `S`. -/
lemma repr_of_cols (i : Fin 2) {x : ℝ} (hx : 0 ≤ x)
    (S Sd : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗) (hSd : ∀ p q, pinner p (S q) = pinner (Sd p) q)
    (hSmem : ∀ g, cpr i (S g) ∈ formDomain C.ha) (hSdmem : ∀ w k, cpr k (Sd w) ∈ formDomain C.ha)
    (Q : Fin 2 → ℝ → 𝓗 × 𝓗) (hQ : ∀ k y, 0 ≤ y → cpr i (Q k y) ∈ formDomain C.ha)
    (hQspec : ∀ k y, 0 < y → ∀ g, conjRep C.ha (cpr k (Sd g)) y = pinner (Q k y) g)
    {B c : ℝ} (hB : 0 ≤ B) (hc : 0 < c)
    (hpt : ∀ k t y, 0 ≤ t → 0 ≤ y →
      ‖conjRep C.ha (cpr i (Q k y)) t‖ ≤ B * Real.exp (-(c * |t - y|))) (g : 𝓗 × 𝓗) :
    conjRep C.ha (cpr i (S g)) x = ∑ k : Fin 2, ∫ y in Ioi 0,
      conjRep C.ha (cpr i (Q k y)) x * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * (cpr k g : 𝓗) y) := by
  have h1 := tendsto_inner_avg C.ha hx (hSmem g)
  have e : ∀ n, inner ℂ (avgLp C.ha hx (epsN_pos n)) (cpr i (S g)) =
      ∑ k : Fin 2, inner ℂ (cpr k (Sd (cin i (avgLp C.ha hx (epsN_pos n))))) (cpr k g) := by
    intro n
    rw [← pinner_cin_left, hSd, pinner_eq_sum]
  have h2 : Tendsto (fun n => ∑ k : Fin 2,
      inner ℂ (cpr k (Sd (cin i (avgLp C.ha hx (epsN_pos n))))) (cpr k g)) atTop
      (𝓝 (∑ k : Fin 2, ∫ y in Ioi 0, conjRep C.ha (cpr i (Q k y)) x *
        ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * (cpr k g : 𝓗) y))) := by
    refine tendsto_finsetSum _ fun k _ => ?_
    refine tendsto_avg_kernel C.ha hx (fun y => cpr i (Q k y))
      (fun n => cpr k (Sd (cin i (avgLp C.ha hx (epsN_pos n))))) hB hc (fun y hy => hQ k y hy)
      (fun n => hSdmem _ k) (fun n y hy => ?_) (fun t y ht1 _ hy => hpt k t y (hx.trans ht1) hy)
      (cpr k g)
    rw [hQspec k y hy, pinner_cin_right]
  exact tendsto_nhds_unique (h1.congr e) h2

/-- **The matrix kernel represents `R(z)`**:
`√m(x)(R(z)g)_i^(x) = Σ_k∫_0^∞ R̂_{ik}(z; x, y)√m(y)g_k(y)dy`. -/
theorem ckernel_repr {z : ℂ} (h : C.Good z) (i : Fin 2) {x : ℝ} (hx : 0 ≤ x) (g : 𝓗 × 𝓗) :
    conjRep C.ha (cpr i (C.inv z g)) x = ∑ k : Fin 2, ∫ y in Ioi 0,
      C.ckernel z i k x y * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * (cpr k g : 𝓗) y) :=
  repr_of_cols C i hx (C.inv z) (C.adj z) (pinner_inv h) (fun g => inv_mem_form h g i)
    (fun w k => adj_mem_form' h w k) (fun k y => C.ccol z k y)
    (fun k y hy => ccol_mem_form h i k hy) (fun k y hy g => ccol_spec h k hy.le g)
    (by positivity) (by have := Real.sqrt_pos.mpr h.pos; positivity)
    (fun k t y ht hy => ckernel_bound h i k ht hy) g

/-- **The kernel `ckernel1` represents `R(z)²`**. -/
theorem ckernel1_repr {z : ℂ} (h : C.Good z) (i : Fin 2) {x : ℝ} (hx : 0 ≤ x) (g : 𝓗 × 𝓗) :
    conjRep C.ha (cpr i (C.inv z (C.inv z g))) x = ∑ k : Fin 2, ∫ y in Ioi 0,
      C.ckernel1 z i k x y * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * (cpr k g : 𝓗) y) :=
  repr_of_cols C i hx (C.inv z * C.inv z) (C.adj z * C.adj z)
    (fun p q => by simp only [mul_apply_eq_comp]; rw [pinner_inv h, pinner_inv h])
    (fun g => inv_mem_form h _ i) (fun w k => adj_mem_form' h _ k)
    (fun k y => C.inv z (C.ccol z k y)) (fun k y _ => inv_mem_form h _ i)
    (fun k y hy g => by simp only [mul_apply_eq_comp]; exact ccol1_spec h k hy.le g)
    (by have := h.pos; positivity) (by have := Real.sqrt_pos.mpr h.pos; positivity)
    (fun k t y ht hy => ckernel1_bound h i k ht hy) g

/-- **The kernel `ckernel2` represents `R(z)³`**. -/
theorem ckernel2_repr {z : ℂ} (h : C.Good z) (i : Fin 2) {x : ℝ} (hx : 0 ≤ x) (g : 𝓗 × 𝓗) :
    conjRep C.ha (cpr i (C.inv z (C.inv z (C.inv z g)))) x = ∑ k : Fin 2, ∫ y in Ioi 0,
      C.ckernel2 z i k x y * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * (cpr k g : 𝓗) y) :=
  repr_of_cols C i hx (C.inv z * C.inv z * C.inv z) (C.adj z * C.adj z * C.adj z)
    (fun p q => by simp only [mul_apply_eq_comp]; rw [pinner_inv h, pinner_inv h, pinner_inv h])
    (fun g => inv_mem_form h _ i) (fun w k => adj_mem_form' h _ k)
    (fun k y => C.inv z (C.inv z (C.ccol z k y))) (fun k y _ => inv_mem_form h _ i)
    (fun k y hy g => by simp only [mul_apply_eq_comp]; exact ccol2_spec h k hy.le g)
    (by have := h.pos; positivity) (by have := Real.sqrt_pos.mpr h.pos; positivity)
    (fun k t y ht hy => ckernel2_bound h i k ht hy) g

/-! ### The spectral derivatives of the matrix kernel -/

/-- `‖R†(z)‖ ≤ 32/|z|`. -/
theorem adj_norm {z : ℂ} (h : C.Good z) : ‖C.adj z‖ ≤ 32 / ‖z‖ := by
  have hz := h.pos
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
  have e : C.adj z g = C.R0adj z g + (C.R0adj z * C.MT) (C.adj z g) := by
    have := congrArg (fun A : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗 => A g) (C.adj_expand h).1
    simpa only [add_apply, mul_apply_eq_comp] using this
  have hT : ‖C.R0adj z * C.MT‖ ≤ 1 / 2 := by
    calc ‖C.R0adj z * C.MT‖ ≤ ‖C.R0adj z‖ * ‖C.MT‖ := norm_mul_le _ _
      _ ≤ (16 / ‖z‖) * (‖z‖ / 64) := mul_le_mul (norm_R0adj_le h) (C.norm_MT_le.trans h.K_le)
          (norm_nonneg _) (by positivity)
      _ ≤ 1 / 2 := by rw [div_mul_div_comm, div_le_iff₀ (by positivity)]; nlinarith
  have hy : ‖C.R0adj z g‖ ≤ 16 / ‖z‖ * ‖g‖ := ((C.R0adj z).le_opNorm g).trans
    (mul_le_mul_of_nonneg_right (norm_R0adj_le h) (norm_nonneg _))
  have := norm_le_of_fixed hT hy e
  calc _ ≤ 2 * (16 / ‖z‖ * ‖g‖) := this
    _ = 32 / ‖z‖ * ‖g‖ := by ring

/-- `R(w) = R(z) + (z - w)R(z)R(w)`. -/
lemma inv_identity {z w : ℂ} (hz : C.Good z) (hw : C.Good w) (g : 𝓗 × 𝓗) :
    C.inv w g = C.inv z g + (z - w) • C.inv z (C.inv w g) := by
  have h := congrArg (fun A : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗 => A g)
    ((isResolventOn_good (C := C)).identity hz hw)
  simp only [sub_apply, smul_apply, mul_apply_eq_comp] at h
  rw [show (z - w) • C.inv z (C.inv w g) = -((w - z) • C.inv z (C.inv w g)) by
    rw [← neg_smul, neg_sub], ← h]
  abel

/-- Resolvents commute. -/
lemma inv_comm {z w : ℂ} (hz : C.Good z) (hw : C.Good w) (g : 𝓗 × 𝓗) :
    C.inv z (C.inv w g) = C.inv w (C.inv z g) := by
  have h := congrArg (fun A : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗 => A g)
    ((isResolventOn_good (C := C)).comm hz hw)
  simpa only [mul_apply_eq_comp] using h

/-- **The adjoint resolvent identity** `R†(w) = R†(z) + conj(z - w)R†(z)R†(w)`. -/
lemma adj_identity {z w : ℂ} (hz : C.Good z) (hw : C.Good w) (p : 𝓗 × 𝓗) :
    C.adj w p = C.adj z p + conj (z - w) • C.adj z (C.adj w p) := by
  refine pinner_ext fun q => ?_
  have key : pinner (C.adj z (C.adj w p)) q = pinner p (C.inv z (C.inv w q)) := by
    rw [← pinner_inv hz, ← pinner_inv hw, inv_comm hz hw]
  rw [← pinner_inv hw, inv_identity hz hw, pinner_add_right, pinner_smul_right, pinner_inv hz,
    pinner_add_left, pinner_smul_left, Complex.conj_conj, key]

/-- **The transfer of the columns** `J^w = J^z + (z - w)R(w)J^z`. -/
theorem ccol_transfer {z w : ℂ} (hz : C.Good z) (hw : C.Good w) (k : Fin 2) {y : ℝ}
    (hy : 0 ≤ y) : C.ccol w k y = C.ccol z k y + (z - w) • C.inv w (C.ccol z k y) := by
  refine pinner_ext fun g => ?_
  have hf1 := adj_mem_form' hz g k
  have hf2 := adj_mem_form' hz (C.adj w g) k
  have hf3 : conj (z - w) • cpr k (C.adj z (C.adj w g)) ∈ formDomain C.ha := by
    rw [← map_smul, ← map_smul]; exact adj_mem_form' hz _ k
  have hf4 : cpr k (C.adj z g) + conj (z - w) • cpr k (C.adj z (C.adj w g)) ∈ formDomain C.ha := by
    rw [← map_smul, ← map_smul, ← map_add, ← map_add]; exact adj_mem_form' hz _ k
  rw [← ccol_spec hw k hy, adj_identity hz hw, map_add, map_smul,
    conjRep_add_of_mem C.ha hf1 hf3 hf4 hy, conjRep_smul_of_mem C.ha _ hf2 hf3 hy,
    ccol_spec hz k hy, ccol_spec hz k hy, pinner_add_left, pinner_smul_left, ← pinner_inv' hw]

/-- **The transfer of the rows** `K^w = K^z + conj(z - w)R†(w)K^z`. -/
theorem crow_transfer {z w : ℂ} (hz : C.Good z) (hw : C.Good w) (i : Fin 2) {x : ℝ}
    (hx : 0 ≤ x) : C.crow w i x = C.crow z i x + conj (z - w) • C.adj w (C.crow z i x) := by
  refine pinner_ext fun g => ?_
  have hf1 := inv_mem_form hz g i
  have hf2 := inv_mem_form hz (C.inv w g) i
  have hf3 : (z - w) • cpr i (C.inv z (C.inv w g)) ∈ formDomain C.ha := by
    rw [← map_smul, ← map_smul]; exact inv_mem_form hz _ i
  have hf4 : cpr i (C.inv z g) + (z - w) • cpr i (C.inv z (C.inv w g)) ∈ formDomain C.ha := by
    rw [← map_smul, ← map_smul, ← map_add, ← map_add]; exact inv_mem_form hz _ i
  rw [← crow_spec hw i hx, inv_identity hz hw, map_add, map_smul,
    conjRep_add_of_mem C.ha hf1 hf3 hf4 hx, conjRep_smul_of_mem C.ha _ hf2 hf3 hx,
    crow_spec hz i hx, crow_spec hz i hx, pinner_add_left, pinner_smul_left, Complex.conj_conj,
    pinner_inv hw]

/-- **The kernel difference** `R̂^w - R̂^z = (z - w)⟨⟨K^w_{x,i}, J^z_{y,k}⟩⟩`. -/
theorem ckernel_sub {z w : ℂ} (hz : C.Good z) (hw : C.Good w) (i k : Fin 2) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    C.ckernel w i k x y - C.ckernel z i k x y = (z - w) * pinner (C.crow w i x) (C.ccol z k y) := by
  have hf1 := ccol_mem_form hz i k hy
  have hf2 := inv_mem_form hw (C.ccol z k y) i
  have hf3 : (z - w) • cpr i (C.inv w (C.ccol z k y)) ∈ formDomain C.ha := by
    rw [← map_smul, ← map_smul]; exact inv_mem_form hw _ i
  have hf4 : cpr i (C.ccol z k y) + (z - w) • cpr i (C.inv w (C.ccol z k y)) ∈
      formDomain C.ha := by
    rw [← map_smul, ← map_add, ← ccol_transfer hz hw k hy]; exact ccol_mem_form hw i k hy
  have e : C.ckernel w i k x y = conjRep C.ha (cpr i (C.ccol z k y) +
      (z - w) • cpr i (C.inv w (C.ccol z k y))) x := by
    unfold ckernel; rw [ccol_transfer hz hw k hy, map_add, map_smul]
  rw [e, conjRep_add_of_mem C.ha hf1 hf3 hf4 hx, conjRep_smul_of_mem C.ha _ hf2 hf3 hx,
    crow_spec hw i hx]
  unfold ckernel
  ring

lemma continuous_pinner_left (q : 𝓗 × 𝓗) : Continuous fun p : 𝓗 × 𝓗 => pinner p q := by
  show Continuous fun p : 𝓗 × 𝓗 => inner ℂ p.1 q.1 + inner ℂ p.2 q.2
  exact (continuous_fst.inner continuous_const).add (continuous_snd.inner continuous_const)

lemma continuous_pinner_right (p : 𝓗 × 𝓗) : Continuous fun q : 𝓗 × 𝓗 => pinner p q := by
  show Continuous fun q : 𝓗 × 𝓗 => inner ℂ p.1 q.1 + inner ℂ p.2 q.2
  exact (continuous_const.inner continuous_fst).add (continuous_const.inner continuous_snd)

/-- The rows are continuous in `z` on `U`. -/
lemma continuousAt_crow {z : ℂ} (hz : z ∈ C.U) (i : Fin 2) {x : ℝ} (hx : 0 ≤ x) :
    ContinuousAt (fun w => C.crow w i x) z := by
  have hzg := good_of_mem_U hz
  have hzp := hzg.pos
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hb : ∀ᶠ w in 𝓝 z, ‖C.crow w i x - C.crow z i x‖ ≤
      ‖w - z‖ * (64 / ‖z‖ * ‖C.crow z i x‖) := by
    filter_upwards [eventually_U_half hz] with w ⟨hwU, hwn⟩
    have hwg := good_of_mem_U hwU
    rw [crow_transfer hzg hwg i hx, add_sub_cancel_left, norm_smul, Complex.norm_conj,
      norm_sub_rev]
    gcongr
    calc ‖C.adj w (C.crow z i x)‖ ≤ ‖C.adj w‖ * ‖C.crow z i x‖ := (C.adj w).le_opNorm _
      _ ≤ 64 / ‖z‖ * ‖C.crow z i x‖ := by
          gcongr
          calc ‖C.adj w‖ ≤ 32 / ‖w‖ := adj_norm hwg
            _ ≤ 32 / (‖z‖ / 2) := by gcongr
            _ = 64 / ‖z‖ := by field_simp; norm_num
  have hlim : Tendsto (fun w => ‖w - z‖ * (64 / ‖z‖ * ‖C.crow z i x‖)) (𝓝 z) (𝓝 0) := by
    simpa using (tendsto_norm_sub_self z).mul_const (64 / ‖z‖ * ‖C.crow z i x‖)
  exact squeeze_zero' (Eventually.of_forall fun w => norm_nonneg _) hb hlim

/-- The columns are continuous in `z` on `U`. -/
lemma continuousAt_ccol {z : ℂ} (hz : z ∈ C.U) (k : Fin 2) {y : ℝ} (hy : 0 ≤ y) :
    ContinuousAt (fun w => C.ccol w k y) z := by
  have hzg := good_of_mem_U hz
  have hzp := hzg.pos
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hb : ∀ᶠ w in 𝓝 z, ‖C.ccol w k y - C.ccol z k y‖ ≤
      ‖w - z‖ * (64 / ‖z‖ * ‖C.ccol z k y‖) := by
    filter_upwards [eventually_U_half hz] with w ⟨hwU, hwn⟩
    have hwg := good_of_mem_U hwU
    rw [ccol_transfer hzg hwg k hy, add_sub_cancel_left, norm_smul, norm_sub_rev]
    gcongr
    calc ‖C.inv w (C.ccol z k y)‖ ≤ ‖C.inv w‖ * ‖C.ccol z k y‖ := (C.inv w).le_opNorm _
      _ ≤ 64 / ‖z‖ * ‖C.ccol z k y‖ := by
          gcongr
          calc ‖C.inv w‖ ≤ 32 / ‖w‖ := inv_norm hwg
            _ ≤ 32 / (‖z‖ / 2) := by gcongr
            _ = 64 / ‖z‖ := by field_simp; norm_num
  have hlim : Tendsto (fun w => ‖w - z‖ * (64 / ‖z‖ * ‖C.ccol z k y‖)) (𝓝 z) (𝓝 0) := by
    simpa using (tendsto_norm_sub_self z).mul_const (64 / ‖z‖ * ‖C.ccol z k y‖)
  exact squeeze_zero' (Eventually.of_forall fun w => norm_nonneg _) hb hlim

/-- **The first spectral derivative of the matrix kernel**: on `U`,
`∂_zR̂_{ik}(z; x, y) = -ckernel1` (the kernel of `-R²`). -/
theorem hasDerivAt_ckernel {z : ℂ} (hz : z ∈ C.U) (i k : Fin 2) {x y : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) : HasDerivAt (fun w => C.ckernel w i k x y) (-C.ckernel1 z i k x y) z := by
  have hzg := good_of_mem_U hz
  rw [ckernel1_eq hzg i k hx y]
  have hcont : ContinuousAt (fun w => -pinner (C.crow w i x) (C.ccol z k y)) z :=
    ((continuous_pinner_left _).continuousAt.comp (continuousAt_crow hz i hx)).neg
  refine hasDerivAt_of_factor_smul (f := fun w => C.ckernel w i k x y)
    (g := fun w => -pinner (C.crow w i x) (C.ccol z k y)) ?_ hcont
  filter_upwards [C.isOpen_U.mem_nhds hz] with w hw
  have := ckernel_sub hzg (good_of_mem_U hw) i k hx hy
  rw [smul_eq_mul]
  linear_combination this

/-- **The second spectral derivative of the matrix kernel**: on `U`,
`∂_z(-ckernel1) = 2ckernel2` (the kernel of `2R³`). -/
theorem hasDerivAt_ckernel1 {z : ℂ} (hz : z ∈ C.U) (i k : Fin 2) {x y : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) :
    HasDerivAt (fun w => -C.ckernel1 w i k x y) (2 * C.ckernel2 z i k x y) z := by
  have hzg := good_of_mem_U hz
  rw [ckernel2_eq hzg i k hx y]
  have h1 : ContinuousAt (fun w => C.inv w (C.ccol w k y)) z :=
    (continuousAt_inv hz).clm_apply (continuousAt_ccol hz k hy)
  have h2 : ContinuousAt (fun w => C.inv w (C.ccol z k y)) z :=
    (continuousAt_inv hz).clm_apply continuousAt_const
  have hcont : ContinuousAt (fun w => pinner (C.crow z i x) (C.inv w (C.ccol w k y)) +
      pinner (C.crow z i x) (C.inv w (C.ccol z k y))) z :=
    ((continuous_pinner_right _).continuousAt.comp h1).add
      ((continuous_pinner_right _).continuousAt.comp h2)
  have h := hasDerivAt_of_factor_smul (f := fun w => -C.ckernel1 w i k x y)
    (g := fun w => pinner (C.crow z i x) (C.inv w (C.ccol w k y)) +
      pinner (C.crow z i x) (C.inv w (C.ccol z k y))) ?_ hcont
  · convert h using 1
    ring
  filter_upwards [C.isOpen_U.mem_nhds hz] with w hw
  have hwg := good_of_mem_U hw
  have e1 : pinner (C.crow w i x) (C.ccol w k y) = pinner (C.crow z i x) (C.ccol w k y) +
      (z - w) * pinner (C.crow z i x) (C.inv w (C.ccol w k y)) := by
    rw [crow_transfer hzg hwg i hx, pinner_add_left, pinner_smul_left, Complex.conj_conj,
      ← pinner_inv hwg]
  have e2 : pinner (C.crow z i x) (C.ccol w k y) = pinner (C.crow z i x) (C.ccol z k y) +
      (z - w) * pinner (C.crow z i x) (C.inv w (C.ccol z k y)) := by
    conv_lhs => rw [ccol_transfer hzg hwg k hy]
    rw [pinner_add_right, pinner_smul_right]
  rw [ckernel1_eq hwg i k hx y, ckernel1_eq hzg i k hx y, smul_eq_mul]
  linear_combination -e1 - e2

/-- The spectral derivatives with Lean's `deriv`. -/
theorem deriv_ckernel {z : ℂ} (hz : z ∈ C.U) (i k : Fin 2) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    deriv (fun w => C.ckernel w i k x y) z = -C.ckernel1 z i k x y ∧
      HasDerivAt (deriv (fun w => C.ckernel w i k x y)) (2 * C.ckernel2 z i k x y) z := by
  refine ⟨(hasDerivAt_ckernel hz i k hx hy).deriv,
    (hasDerivAt_ckernel1 hz i k hx hy).congr_of_eventuallyEq ?_⟩
  filter_upwards [C.isOpen_U.mem_nhds hz] with w hw
  exact (hasDerivAt_ckernel hw i k hx hy).deriv

/-- **Corollary `agmonv4:coupled`, the matrix kernel** (M2; `C_* = 64`, `c = 1/65`): on the open
region `U = {Re z > -(11/20)|z|, |z| > 10a, |z| > 64K}`, for `x, y ≥ 0` and components `i, k`, the
common-conjugated matrix kernel `R̂_{ik}(z; x, y)` of the coupled resolvent (`ckernel_repr`) is
twice complex differentiable in `z` and
`|R̂| ≤ 384R^{-1/2}e^{-c√R|x-y|}`, `|∂_zR̂| ≤ 2¹⁵R^{-3/2}e^{-c√R|x-y|}`,
`|∂_z²R̂| ≤ 2²²R^{-5/2}e^{-c√R|x-y|}` (the weighted rows and columns are in `crow_weighted`,
`ccol_weighted`). -/
theorem agmonv4_coupled_kernel {z : ℂ} (hz : z ∈ C.U) (i k : Fin 2) {x y : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) :
    ‖C.ckernel z i k x y‖ ≤ 384 / √‖z‖ * Real.exp (-(√‖z‖ / 65 * |x - y|)) ∧
    DifferentiableAt ℂ (fun w => C.ckernel w i k x y) z ∧
    ‖deriv (fun w => C.ckernel w i k x y) z‖ ≤
      2 ^ 15 / (‖z‖ * √‖z‖) * Real.exp (-(√‖z‖ / 65 * |x - y|)) ∧
    DifferentiableAt ℂ (deriv (fun w => C.ckernel w i k x y)) z ∧
    ‖deriv (deriv (fun w => C.ckernel w i k x y)) z‖ ≤
      2 ^ 22 / (‖z‖ ^ 2 * √‖z‖) * Real.exp (-(√‖z‖ / 65 * |x - y|)) := by
  have hzg := good_of_mem_U hz
  obtain ⟨h1, h2⟩ := deriv_ckernel hz i k hx hy
  refine ⟨ckernel_bound hzg i k hx hy, (hasDerivAt_ckernel hz i k hx hy).differentiableAt, ?_,
    h2.differentiableAt, ?_⟩
  · rw [h1, norm_neg]; exact ckernel1_bound hzg i k hx hy
  · rw [h2.deriv, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have := ckernel2_bound hzg i k hx hy
    calc 2 * ‖C.ckernel2 z i k x y‖ ≤
          2 * (2 ^ 21 / (‖z‖ ^ 2 * √‖z‖) * Real.exp (-(√‖z‖ / 65 * |x - y|))) := by gcongr
      _ = _ := by ring

end CoupledData

end ThermoBlowup.AgmonScalar
