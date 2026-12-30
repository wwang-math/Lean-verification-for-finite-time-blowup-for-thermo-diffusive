/-
# Task E, part 3: Corollary `agmonv4:coupled`, the coupled resolvent (milestone M2, operators)

The coupled operator `𝓛(u, v) = (Tu + M_βv, 𝒜₁v + M_γu + M_ρv)` of `CoupledOp.lean`
(`coupledOp`, `coupledLin`; `T = Λ𝒜₁ + M_V`) is, on the product of the Hermite domains,
`𝓛 = diag(T₀, 𝒜₁) + M` with the pure diffusions `T₀ = ν∂² - ax∂` (`diffData`, `V = 0`) and
`𝒜₁ = ∂² - ax∂` (`thermalData`), and the **whole reaction matrix**
`M(u, v) = (Vu + βv, γu + ρv)` (`reactOp`, `‖M‖ ≤ K = |V| + |β| + |γ| + |ρ|`).
As in the paper, the reaction matrix is absorbed by the size of `R = |z|`: with the scalar
inverses of `AgmonScalar7.lean`, `R₀(z) = diag(Φ⁰_z, Γ_z)` (`‖R₀‖ ≤ 16/R` on the sector) and
`R(z) = R₀(z)(1 - MR₀(z))⁻¹` (`CoupledData.inv`).

* `CoupledData.isResolventOn`: on `Good`: `Re z ≥ -(11/20)|z|`, `|z| ≥ 10a`, `|z| ≥ 64K` (which
  contains the paper's sector `|arg z| ≤ π/2 + δ₀`), `R(z)` is the two-sided inverse of `z - 𝓛`
  (`IsResolventOn (coupledLin …)`); also on the open set `U` (strict inequalities);
* `CoupledData.inv_norm`: `‖R(z)‖ ≤ 32/|z|`;
* `CoupledData.hasDerivAt_inv`, `hasDerivAt_deriv_inv`: on `U`, `∂_zR = -R²`, `∂_z²R = 2R³`, so
  `‖∂_zR‖ ≤ 2¹⁰/|z|²`, `‖∂_z²R‖ ≤ 2¹⁶/|z|³` (`agmonv4_coupled_operator`).

The adjoint family `R†(z) = R₀†(z)(1 - MᵀR₀†(z))⁻¹` (`CoupledData.adj`, `Mᵀ` the transposed
reaction matrix, `R₀† = diag(Φ⁰_z*, Γ_z*)`) is the adjoint of `R(z)` for the pairing
`⟨⟨p, q⟩⟩ = ⟨p₁, q₁⟩ + ⟨p₂, q₂⟩` (`pinner_inv`); it is used for the kernels in
`AgmonCor4.lean`. Norms on `𝓗 × 𝓗` are the project's (sup) product norms.
-/
import ThermoBlowup.AgmonCor2
import ThermoBlowup.RieszProj

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real ComplexConjugate

namespace ThermoBlowup.AgmonScalar

/-! ### The scalar left inverse and the diffusion data -/

namespace ScalarData

variable {a : ℝ} {D : ScalarData a}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)
local notation "𝐓" => commonOp D.ha D.hν1 D.hν2 D.V D.hV D.hK0 D.hK

/-- **The scalar inverse is a left inverse**: `Φ_z(z - T)u = u` on the domain. -/
lemma inv_left {z : ℂ} (h : D.Good z) (u : ouDomain D.ha) :
    D.inv z (z • (u : 𝓗) - 𝐓 u) = u := by
  have h1 := inv_eq h (z • (u : 𝓗) - 𝐓 u)
  have h2 := inj h (⟨D.inv z (z • (u : 𝓗) - 𝐓 u), inv_mem h _⟩ - u) (by
    rw [commonOp_sub, Submodule.coe_sub, smul_sub]
    calc _ = (z • D.inv z (z • (u : 𝓗) - 𝐓 u) - 𝐓 ⟨D.inv z (z • (u : 𝓗) - 𝐓 u), inv_mem h _⟩) -
          (z • (u : 𝓗) - 𝐓 u) := by abel
      _ = 0 := by rw [h1, sub_self])
  rw [Submodule.coe_sub, sub_eq_zero] at h2
  exact h2

end ScalarData

/-- **The diffusion data** `ν∂² - ax∂` (`V = 0`, `μ = 0`): the first diagonal entry of the coupled
operator without its reaction term. -/
noncomputable def diffData {a ν : ℝ} (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) :
    ScalarData a where
  ha := ha
  ν := ν
  hν1 := hν1
  hν2 := hν2
  V := fun _ => 0
  hV := measurable_const
  K := 0
  hK0 := le_rfl
  hK := fun _ => by simp
  μ := 0
  hVμ := fun _ => le_rfl
  hμa := ha.le

/-- Multiplication by the zero function. -/
lemma mulOp_fun_zero {μ : Measure ℝ} (hV : Measurable fun _ : ℝ => (0 : ℝ)) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x, |(fun _ : ℝ => (0 : ℝ)) x| ≤ K) (u : Lp ℂ 2 μ) :
    mulOp (fun _ => 0) hV hK0 hK u = 0 := by
  apply Lp.ext
  filter_upwards [mulOp_ae _ hV hK0 hK u, Lp.coeFn_zero ℂ 2 μ] with x h1 h2
  rw [h1, h2]
  simp

/-! ### The reaction matrix and the pairing -/

section React

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- **The reaction matrix** `M(u, v) = (Vu + βv, γu + ρv)` (all zeroth-order terms of `𝓛`); its
transpose is `reactOp V γ β ρ`. -/
noncomputable def reactOp (V β γ ρ : Mult) : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗 :=
  ((V.op : 𝓗 →L[ℂ] 𝓗).comp (ContinuousLinearMap.fst ℂ 𝓗 𝓗) +
    (β.op : 𝓗 →L[ℂ] 𝓗).comp (ContinuousLinearMap.snd ℂ 𝓗 𝓗)).prod
    ((γ.op : 𝓗 →L[ℂ] 𝓗).comp (ContinuousLinearMap.fst ℂ 𝓗 𝓗) +
      (ρ.op : 𝓗 →L[ℂ] 𝓗).comp (ContinuousLinearMap.snd ℂ 𝓗 𝓗))

lemma reactOp_apply (V β γ ρ : Mult) (w : 𝓗 × 𝓗) :
    reactOp V β γ ρ w = (V.op w.1 + β.op w.2, γ.op w.1 + ρ.op w.2) := rfl

lemma norm_reactOp_le (V β γ ρ : Mult) :
    ‖reactOp (a := a) V β γ ρ‖ ≤ V.K + β.K + γ.K + ρ.K := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith [V.K0, β.K0, γ.K0, ρ.K0])
    fun w => ?_
  rw [reactOp_apply, Prod.norm_def, Prod.norm_def]
  have m1 : ‖w.1‖ ≤ max ‖w.1‖ ‖w.2‖ := le_max_left _ _
  have m2 : ‖w.2‖ ≤ max ‖w.1‖ ‖w.2‖ := le_max_right _ _
  have hM : 0 ≤ max ‖w.1‖ ‖w.2‖ := le_max_of_le_left (norm_nonneg _)
  have b : ∀ (N : Mult) (u : 𝓗), ‖(N.op : 𝓗 →L[ℂ] 𝓗) u‖ ≤ N.K * ‖u‖ := fun N u =>
    ((N.op : 𝓗 →L[ℂ] 𝓗).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (N.norm_op_le (μ := ouMeasure a)) (norm_nonneg _))
  have hV := b V w.1
  have hβ := b β w.2
  have hγ := b γ w.1
  have hρ := b ρ w.2
  have e1 := mul_le_mul_of_nonneg_left m1 V.K0
  have e2 := mul_le_mul_of_nonneg_left m2 β.K0
  have e3 := mul_le_mul_of_nonneg_left m1 γ.K0
  have e4 := mul_le_mul_of_nonneg_left m2 ρ.K0
  have f1 := mul_nonneg V.K0 hM
  have f2 := mul_nonneg β.K0 hM
  have f3 := mul_nonneg γ.K0 hM
  have f4 := mul_nonneg ρ.K0 hM
  refine max_le ?_ ?_
  · calc ‖V.op w.1 + β.op w.2‖ ≤ ‖V.op w.1‖ + ‖β.op w.2‖ := norm_add_le _ _
      _ ≤ (V.K + β.K + γ.K + ρ.K) * max ‖w.1‖ ‖w.2‖ := by nlinarith
  · calc ‖γ.op w.1 + ρ.op w.2‖ ≤ ‖γ.op w.1‖ + ‖ρ.op w.2‖ := norm_add_le _ _
      _ ≤ (V.K + β.K + γ.K + ρ.K) * max ‖w.1‖ ‖w.2‖ := by nlinarith

/-- The pairing `⟨⟨p, q⟩⟩ = ⟨p₁, q₁⟩ + ⟨p₂, q₂⟩` on `𝓗 × 𝓗`. -/
noncomputable def pinner (p q : 𝓗 × 𝓗) : ℂ := inner ℂ p.1 q.1 + inner ℂ p.2 q.2

lemma pinner_add_left (p p' q : 𝓗 × 𝓗) : pinner (p + p') q = pinner p q + pinner p' q := by
  simp only [pinner, Prod.fst_add, Prod.snd_add, inner_add_left]; ring

lemma pinner_add_right (p q q' : 𝓗 × 𝓗) : pinner p (q + q') = pinner p q + pinner p q' := by
  simp only [pinner, Prod.fst_add, Prod.snd_add, inner_add_right]; ring

lemma pinner_sub_left (p p' q : 𝓗 × 𝓗) : pinner (p - p') q = pinner p q - pinner p' q := by
  simp only [pinner, Prod.fst_sub, Prod.snd_sub, inner_sub_left]; ring

lemma pinner_sub_right (p q q' : 𝓗 × 𝓗) : pinner p (q - q') = pinner p q - pinner p q' := by
  simp only [pinner, Prod.fst_sub, Prod.snd_sub, inner_sub_right]; ring

lemma pinner_smul_left (c : ℂ) (p q : 𝓗 × 𝓗) : pinner (c • p) q = conj c * pinner p q := by
  simp only [pinner, Prod.smul_fst, Prod.smul_snd, inner_smul_left]; ring

lemma pinner_smul_right (c : ℂ) (p q : 𝓗 × 𝓗) : pinner p (c • q) = c * pinner p q := by
  simp only [pinner, Prod.smul_fst, Prod.smul_snd, inner_smul_right]; ring

lemma pinner_conj (p q : 𝓗 × 𝓗) : conj (pinner q p) = pinner p q := by
  simp only [pinner, map_add, inner_conj_symm]

/-- The pairing is nondegenerate. -/
lemma pinner_ext {p p' : 𝓗 × 𝓗} (h : ∀ q, pinner p q = pinner p' q) : p = p' := by
  have h1 : p.1 = p'.1 := ext_inner_right ℂ fun u => by
    have := h (u, 0); simpa [pinner] using this
  have h2 : p.2 = p'.2 := ext_inner_right ℂ fun u => by
    have := h (0, u); simpa [pinner] using this
  exact Prod.ext h1 h2

/-- **The reaction matrix is real symmetric up to transposition**:
`⟨⟨p, Mq⟩⟩ = ⟨⟨Mᵀp, q⟩⟩`. -/
lemma pinner_reactOp (V β γ ρ : Mult) (p q : 𝓗 × 𝓗) :
    pinner p (reactOp V β γ ρ q) = pinner (reactOp V γ β ρ p) q := by
  simp only [pinner, reactOp_apply, inner_add_left, inner_add_right, Mult.op]
  rw [inner_mulOp, inner_mulOp, inner_mulOp, inner_mulOp]
  ring

/-- `‖⟨⟨p, q⟩⟩‖ ≤ ‖p₁‖‖q₁‖ + ‖p₂‖‖q₂‖`. -/
lemma norm_pinner_le (p q : 𝓗 × 𝓗) : ‖pinner p q‖ ≤ ‖p.1‖ * ‖q.1‖ + ‖p.2‖ * ‖q.2‖ :=
  (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))

end React

/-! ### The coupled data -/

/-- **The data of the coupled operator** `𝓛 = blockOp(T, 𝒜₁, couplingOp β γ ρ)` with
`T = Λ𝒜₁ + M_{Vm}` (`coupledOp ha hν1 hν2 Vm β γ ρ`). -/
structure CoupledData (a : ℝ) where
  ha : 0 < a
  ν : ℝ
  hν1 : 1 / 2 ≤ ν
  hν2 : ν ≤ 1
  Vm : Mult
  β : Mult
  γ : Mult
  ρ : Mult

namespace CoupledData

variable {a : ℝ} (C : CoupledData a)

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- The bound `K = |V| + |β| + |γ| + |ρ|` of the reaction matrix. -/
def K : ℝ := C.Vm.K + C.β.K + C.γ.K + C.ρ.K

lemma K_nonneg : 0 ≤ C.K := by
  unfold K; linarith [C.Vm.K0, C.β.K0, C.γ.K0, C.ρ.K0]

/-- The coupled operator as a linear map. -/
noncomputable def lin : (ouDomain C.ha).prod (ouDomain C.ha) →ₗ[ℂ] 𝓗 × 𝓗 :=
  coupledLin C.ha C.hν1 C.hν2 C.Vm C.β C.γ C.ρ

/-- The diffusion data of the first component. -/
noncomputable def D0 : ScalarData a := diffData C.ha C.hν1 C.hν2

/-- The thermal data of the second component. -/
noncomputable def D1 : ScalarData a := thermalData C.ha

/-- The reaction matrix. -/
noncomputable def M : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗 := reactOp C.Vm C.β C.γ C.ρ

/-- The transposed reaction matrix. -/
noncomputable def MT : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗 := reactOp C.Vm C.γ C.β C.ρ

lemma norm_M_le : ‖C.M‖ ≤ C.K := norm_reactOp_le _ _ _ _

lemma norm_MT_le : ‖C.MT‖ ≤ C.K := by
  have := norm_reactOp_le (a := a) C.Vm C.γ C.β C.ρ
  unfold K; unfold MT; linarith

lemma pinner_M (p q : 𝓗 × 𝓗) : pinner p (C.M q) = pinner (C.MT p) q :=
  pinner_reactOp _ _ _ _ p q

/-- The diagonal inverse `R₀(z) = diag(Φ⁰_z, Γ_z)`. -/
noncomputable def R0 (z : ℂ) : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗 := (C.D0.inv z).prodMap (C.D1.inv z)

/-- The adjoint diagonal inverse `R₀†(z) = diag(Φ⁰_z*, Γ_z*)`. -/
noncomputable def R0adj (z : ℂ) : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗 :=
  (ContinuousLinearMap.adjoint (C.D0.inv z)).prodMap (ContinuousLinearMap.adjoint (C.D1.inv z))

/-- **The coupled inverse** `R(z) = R₀(z)(1 - MR₀(z))⁻¹`. -/
noncomputable def inv (z : ℂ) : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗 :=
  C.R0 z * Ring.inverse (1 - C.M * C.R0 z)

/-- **The adjoint coupled inverse** `R†(z) = R₀†(z)(1 - MᵀR₀†(z))⁻¹`. -/
noncomputable def adj (z : ℂ) : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗 :=
  C.R0adj z * Ring.inverse (1 - C.MT * C.R0adj z)

/-- The region of the estimates: `Re z ≥ -(11/20)|z|`, `|z| ≥ 10a`, `|z| ≥ 64K`. -/
def Good (z : ℂ) : Prop := -(11 / 20 * ‖z‖) ≤ z.re ∧ 10 * a ≤ ‖z‖ ∧ 64 * C.K ≤ ‖z‖

/-- The open region (strict inequalities). -/
def U : Set ℂ := {z | -(11 / 20 * ‖z‖) < z.re ∧ 10 * a < ‖z‖ ∧ 64 * C.K < ‖z‖}

lemma isOpen_U : IsOpen C.U := by
  have h1 : IsOpen {z : ℂ | -(11 / 20 * ‖z‖) < z.re} :=
    isOpen_lt (f := fun z : ℂ => -(11 / 20 * ‖z‖)) (g := fun z : ℂ => z.re) (by fun_prop)
      Complex.continuous_re
  have h2 : IsOpen {z : ℂ | 10 * a < ‖z‖} :=
    isOpen_lt (f := fun _ : ℂ => 10 * a) (g := fun z : ℂ => ‖z‖) continuous_const continuous_norm
  have h3 : IsOpen {z : ℂ | 64 * C.K < ‖z‖} :=
    isOpen_lt (f := fun _ : ℂ => 64 * C.K) (g := fun z : ℂ => ‖z‖) continuous_const continuous_norm
  exact h1.inter (h2.inter h3)

variable {C}

lemma good_of_mem_U {z : ℂ} (hz : z ∈ C.U) : C.Good z := ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩

lemma Good.pos {z : ℂ} (h : C.Good z) : 0 < ‖z‖ := by have := C.ha; linarith [h.2.1]

lemma Good.d0 {z : ℂ} (h : C.Good z) : C.D0.Good z := ⟨h.1, h.2.1⟩

lemma Good.d1 {z : ℂ} (h : C.Good z) : C.D1.Good z := ⟨h.1, h.2.1⟩

lemma Good.K_le {z : ℂ} (h : C.Good z) : C.K ≤ ‖z‖ / 64 := by linarith [h.2.2]

/-! ### The diagonal part -/

lemma R0_apply (z : ℂ) (w : 𝓗 × 𝓗) : C.R0 z w = (C.D0.inv z w.1, C.D1.inv z w.2) := rfl

lemma R0adj_apply (z : ℂ) (w : 𝓗 × 𝓗) :
    C.R0adj z w = (ContinuousLinearMap.adjoint (C.D0.inv z) w.1,
      ContinuousLinearMap.adjoint (C.D1.inv z) w.2) := rfl

lemma norm_prodMap_le {A B : 𝓗 →L[ℂ] 𝓗} {c : ℝ} (hc : 0 ≤ c) (hA : ‖A‖ ≤ c) (hB : ‖B‖ ≤ c) :
    ‖A.prodMap B‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun w => ?_
  rw [ContinuousLinearMap.coe_prodMap', Prod.map_apply, Prod.norm_def, Prod.norm_def]
  refine max_le ?_ ?_
  · exact (A.le_opNorm _).trans (mul_le_mul hA (le_max_left _ _) (norm_nonneg _) hc)
  · exact (B.le_opNorm _).trans (mul_le_mul hB (le_max_right _ _) (norm_nonneg _) hc)

lemma norm_R0_le {z : ℂ} (h : C.Good z) : ‖C.R0 z‖ ≤ 16 / ‖z‖ :=
  norm_prodMap_le (by have := h.pos; positivity) (ScalarData.inv_norm h.d0)
    (ScalarData.inv_norm h.d1)

lemma norm_R0adj_le {z : ℂ} (h : C.Good z) : ‖C.R0adj z‖ ≤ 16 / ‖z‖ :=
  norm_prodMap_le (by have := h.pos; positivity)
    ((LinearIsometryEquiv.norm_map _ _).le.trans (ScalarData.inv_norm h.d0))
    ((LinearIsometryEquiv.norm_map _ _).le.trans (ScalarData.inv_norm h.d1))

/-- `⟨⟨p, R₀q⟩⟩ = ⟨⟨R₀†p, q⟩⟩`. -/
lemma pinner_R0 (z : ℂ) (p q : 𝓗 × 𝓗) : pinner p (C.R0 z q) = pinner (C.R0adj z p) q := by
  simp only [pinner, R0_apply, R0adj_apply, ContinuousLinearMap.adjoint_inner_left]

lemma norm_small {z : ℂ} {A B : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗} (h : C.Good z) (hA : ‖A‖ ≤ C.K)
    (hB : ‖B‖ ≤ 16 / ‖z‖) : ‖A * B‖ ≤ 1 / 4 := by
  have hz := h.pos
  calc ‖A * B‖ ≤ ‖A‖ * ‖B‖ := norm_mul_le _ _
    _ ≤ (‖z‖ / 64) * (16 / ‖z‖) := mul_le_mul (hA.trans h.K_le) hB (norm_nonneg _) (by positivity)
    _ = 1 / 4 := by field_simp; norm_num

lemma isUnit_one_sub {t : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗} (ht : ‖t‖ ≤ 1 / 4) : IsUnit (1 - t) :=
  Units.val_oneSub t (by linarith) ▸ (Units.oneSub t (by linarith)).isUnit

lemma isUnit_S {z : ℂ} (h : C.Good z) : IsUnit (1 - C.M * C.R0 z) :=
  isUnit_one_sub (norm_small h C.norm_M_le (norm_R0_le h))

lemma isUnit_Sadj {z : ℂ} (h : C.Good z) : IsUnit (1 - C.MT * C.R0adj z) :=
  isUnit_one_sub (norm_small h C.norm_MT_le (norm_R0adj_le h))

/-! ### The algebra of `R = R₀(1 - MR₀)⁻¹` -/

/-- From `x = (1 - t)⁻¹`: `x = 1 + tx` and `x = 1 + xt`. -/
lemma inverse_expand {t : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗} (ht : IsUnit (1 - t)) :
    Ring.inverse (1 - t) = 1 + t * Ring.inverse (1 - t) ∧
      Ring.inverse (1 - t) = 1 + Ring.inverse (1 - t) * t := by
  have h1 := Ring.mul_inverse_cancel _ ht
  have h2 := Ring.inverse_mul_cancel _ ht
  generalize Ring.inverse (1 - t) = X at h1 h2 ⊢
  constructor
  · calc X = (1 - t) * X + t * X := by rw [sub_mul, one_mul, sub_add_cancel]
      _ = 1 + t * X := by rw [h1]
  · calc X = X * (1 - t) + X * t := by rw [mul_sub, mul_one, sub_add_cancel]
      _ = 1 + X * t := by rw [h2]

/-- `R = R₀ + R₀MR` and `R = R₀ + RMR₀`. -/
lemma inv_expand {z : ℂ} (h : C.Good z) :
    C.inv z = C.R0 z + C.R0 z * C.M * C.inv z ∧ C.inv z = C.R0 z + C.inv z * C.M * C.R0 z := by
  obtain ⟨e1, e2⟩ := inverse_expand (C.isUnit_S h)
  constructor
  · calc C.inv z = C.R0 z * Ring.inverse (1 - C.M * C.R0 z) := rfl
      _ = C.R0 z * (1 + C.M * C.R0 z * Ring.inverse (1 - C.M * C.R0 z)) := by rw [← e1]
      _ = _ := by simp only [inv]; noncomm_ring
  · calc C.inv z = C.R0 z * Ring.inverse (1 - C.M * C.R0 z) := rfl
      _ = C.R0 z * (1 + Ring.inverse (1 - C.M * C.R0 z) * (C.M * C.R0 z)) := by rw [← e2]
      _ = _ := by simp only [inv]; noncomm_ring

/-- `R† = R₀† + R₀†MᵀR†` and `R† = R₀† + R†MᵀR₀†`. -/
lemma adj_expand {z : ℂ} (h : C.Good z) :
    C.adj z = C.R0adj z + C.R0adj z * C.MT * C.adj z ∧
      C.adj z = C.R0adj z + C.adj z * C.MT * C.R0adj z := by
  obtain ⟨e1, e2⟩ := inverse_expand (C.isUnit_Sadj h)
  constructor
  · calc C.adj z = C.R0adj z * Ring.inverse (1 - C.MT * C.R0adj z) := rfl
      _ = C.R0adj z * (1 + C.MT * C.R0adj z * Ring.inverse (1 - C.MT * C.R0adj z)) := by rw [← e1]
      _ = _ := by simp only [adj]; noncomm_ring
  · calc C.adj z = C.R0adj z * Ring.inverse (1 - C.MT * C.R0adj z) := rfl
      _ = C.R0adj z * (1 + Ring.inverse (1 - C.MT * C.R0adj z) * (C.MT * C.R0adj z)) := by
          rw [← e2]
      _ = _ := by simp only [adj]; noncomm_ring

/-- The a priori bound: `‖x‖ ≤ ‖y‖ + ‖Tx‖` with `‖T‖ ≤ 1/2` gives `‖x‖ ≤ 2‖y‖`. -/
lemma norm_le_of_fixed {x y : 𝓗 × 𝓗} {T : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗} {c : ℝ}
    (hT : ‖T‖ ≤ 1 / 2) (hy : ‖y‖ ≤ c) (hx : x = y + T x) : ‖x‖ ≤ 2 * c := by
  have h1 : ‖x‖ ≤ ‖y‖ + ‖T x‖ := by rw [hx]; exact (norm_add_le _ _).trans (by rw [← hx])
  have h2 : ‖T x‖ ≤ 1 / 2 * ‖x‖ := (T.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
  linarith

/-- **`‖R(z)‖ ≤ 32/|z|`**. -/
theorem inv_norm {z : ℂ} (h : C.Good z) : ‖C.inv z‖ ≤ 32 / ‖z‖ := by
  have hz := h.pos
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
  have e : C.inv z g = C.R0 z g + (C.R0 z * C.M) (C.inv z g) := by
    have := congrArg (fun A : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗 => A g) (C.inv_expand h).1
    simpa only [add_apply, mul_apply_eq_comp] using this
  have hT : ‖C.R0 z * C.M‖ ≤ 1 / 2 := by
    calc ‖C.R0 z * C.M‖ ≤ ‖C.R0 z‖ * ‖C.M‖ := norm_mul_le _ _
      _ ≤ (16 / ‖z‖) * (‖z‖ / 64) := mul_le_mul (norm_R0_le h) (C.norm_M_le.trans h.K_le)
          (norm_nonneg _) (by positivity)
      _ ≤ 1 / 2 := by rw [div_mul_div_comm, div_le_iff₀ (by positivity)]; nlinarith
  have hy : ‖C.R0 z g‖ ≤ 16 / ‖z‖ * ‖g‖ := ((C.R0 z).le_opNorm g).trans
    (mul_le_mul_of_nonneg_right (norm_R0_le h) (norm_nonneg _))
  have := norm_le_of_fixed hT hy e
  calc _ ≤ 2 * (16 / ‖z‖ * ‖g‖) := this
    _ = 32 / ‖z‖ * ‖g‖ := by ring

/-- **The adjoint relation** `⟨⟨p, R(z)q⟩⟩ = ⟨⟨R†(z)p, q⟩⟩`. -/
theorem pinner_inv {z : ℂ} (h : C.Good z) (p q : 𝓗 × 𝓗) :
    pinner p (C.inv z q) = pinner (C.adj z p) q := by
  set s := Ring.inverse (1 - C.M * C.R0 z) q with hs
  set t := Ring.inverse (1 - C.MT * C.R0adj z) p with ht
  have hq : q = s - C.M (C.R0 z s) := by
    have := congrArg (fun A : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗 => A q)
      (Ring.mul_inverse_cancel _ (C.isUnit_S h))
    simp only [mul_apply_eq_comp, sub_apply,
      one_apply_eq_self] at this
    rw [hs]; exact this.symm
  have hp : p = t - C.MT (C.R0adj z t) := by
    have := congrArg (fun A : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗 => A p)
      (Ring.mul_inverse_cancel _ (C.isUnit_Sadj h))
    simp only [mul_apply_eq_comp, sub_apply,
      one_apply_eq_self] at this
    rw [ht]; exact this.symm
  have e1 : C.inv z q = C.R0 z s := rfl
  have e2 : C.adj z p = C.R0adj z t := rfl
  rw [e1, e2]
  calc pinner p (C.R0 z s) = pinner t (C.R0 z s) - pinner (C.MT (C.R0adj z t)) (C.R0 z s) := by
        conv_lhs => rw [hp]
        rw [pinner_sub_left]
    _ = pinner (C.R0adj z t) s - pinner (C.R0adj z t) (C.M (C.R0 z s)) := by
        rw [pinner_R0, ← C.pinner_M]
    _ = pinner (C.R0adj z t) q := by rw [← pinner_sub_right, ← hq]

/-! ### The coupled operator -/

/-- `T_V = T₀ + M_V` (the potential of the first component). -/
lemma commonOp_split (u : ouDomain C.ha) :
    commonOp C.ha C.hν1 C.hν2 C.Vm.f C.Vm.meas C.Vm.K0 C.Vm.bound u =
      commonOp C.D0.ha C.D0.hν1 C.D0.hν2 C.D0.V C.D0.hV C.D0.hK0 C.D0.hK u +
        (C.Vm.op : 𝓗 →L[ℂ] 𝓗) (u : 𝓗) := by
  simp only [commonOp]
  rw [show mulOp C.D0.V C.D0.hV C.D0.hK0 C.D0.hK (u : 𝓗) = 0 from
    mulOp_fun_zero (μ := ouMeasure a) C.D0.hV C.D0.hK0 C.D0.hK (u : 𝓗), add_zero]
  rfl

/-- **`𝓛 = diag(T₀, 𝒜₁) + M`** on the domain. -/
lemma lin_apply (w : (ouDomain C.ha).prod (ouDomain C.ha)) :
    C.lin w = (commonOp C.D0.ha C.D0.hν1 C.D0.hν2 C.D0.V C.D0.hV C.D0.hK0 C.D0.hK
        ⟨(w : 𝓗 × 𝓗).1, (Submodule.mem_prod.mp w.2).1⟩,
      commonOp C.D1.ha C.D1.hν1 C.D1.hν2 C.D1.V C.D1.hV C.D1.hK0 C.D1.hK
        ⟨(w : 𝓗 × 𝓗).2, (Submodule.mem_prod.mp w.2).2⟩) + C.M (w : 𝓗 × 𝓗) := by
  show blockOp (commonOp C.ha C.hν1 C.hν2 C.Vm.f C.Vm.meas C.Vm.K0 C.Vm.bound) (ouGen C.ha)
    (couplingOp C.β C.γ C.ρ) w = _
  simp only [blockOp]
  rw [commonOp_split]
  have e : commonOp C.D1.ha C.D1.hν1 C.D1.hν2 C.D1.V C.D1.hV C.D1.hK0 C.D1.hK
      ⟨(w : 𝓗 × 𝓗).2, (Submodule.mem_prod.mp w.2).2⟩ =
      ouGen C.ha ⟨(w : 𝓗 × 𝓗).2, (Submodule.mem_prod.mp w.2).2⟩ := thermal_op C.ha _
  rw [e]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, couplingOp_apply, M, reactOp_apply]; abel
  · simp only [Prod.snd_add, couplingOp_apply, M, reactOp_apply]

lemma mem_dom {z : ℂ} (h : C.Good z) (g : 𝓗 × 𝓗) :
    C.R0 z g ∈ (ouDomain C.ha).prod (ouDomain C.ha) :=
  Submodule.mem_prod.mpr ⟨ScalarData.inv_mem h.d0 _, ScalarData.inv_mem h.d1 _⟩

/-- `(z - 𝓛)R₀g = g - MR₀g`. -/
lemma lin_R0 {z : ℂ} (h : C.Good z) (g : 𝓗 × 𝓗) :
    z • C.R0 z g - C.lin ⟨C.R0 z g, mem_dom h g⟩ = g - C.M (C.R0 z g) := by
  rw [lin_apply]
  have h0 := ScalarData.inv_eq h.d0 g.1
  have h1 := ScalarData.inv_eq h.d1 g.2
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, R0_apply]
    linear_combination (norm := module) h0
  · simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, R0_apply]
    linear_combination (norm := module) h1

/-- **`R(z)` is the resolvent of `𝓛` on `Good`** (Corollary `agmonv4:coupled`: the full coupled
inverse exists). -/
theorem isResolventOn_good : IsResolventOn C.lin {z | C.Good z} C.inv where
  mem z hz g := mem_dom hz _
  right z hz g := by
    have e := lin_R0 hz (Ring.inverse (1 - C.M * C.R0 z) g)
    have h1 := congrArg (fun A : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗 => A g)
      (Ring.mul_inverse_cancel _ (C.isUnit_S hz))
    simp only [mul_apply_eq_comp, sub_apply,
      one_apply_eq_self] at h1
    exact e.trans h1
  left z hz u := by
    set w : 𝓗 × 𝓗 := (z • (u : 𝓗 × 𝓗).1 - commonOp C.D0.ha C.D0.hν1 C.D0.hν2 C.D0.V C.D0.hV
        C.D0.hK0 C.D0.hK ⟨(u : 𝓗 × 𝓗).1, (Submodule.mem_prod.mp u.2).1⟩,
      z • (u : 𝓗 × 𝓗).2 - commonOp C.D1.ha C.D1.hν1 C.D1.hν2 C.D1.V C.D1.hV C.D1.hK0 C.D1.hK
        ⟨(u : 𝓗 × 𝓗).2, (Submodule.mem_prod.mp u.2).2⟩) with hw
    have hR0w : C.R0 z w = (u : 𝓗 × 𝓗) := by
      rw [R0_apply]
      refine Prod.ext ?_ ?_
      · exact ScalarData.inv_left hz.d0 ⟨(u : 𝓗 × 𝓗).1, (Submodule.mem_prod.mp u.2).1⟩
      · exact ScalarData.inv_left hz.d1 ⟨(u : 𝓗 × 𝓗).2, (Submodule.mem_prod.mp u.2).2⟩
    have e : z • (u : 𝓗 × 𝓗) - C.lin u = (1 - C.M * C.R0 z) w := by
      rw [lin_apply, sub_apply, one_apply_eq_self,
        mul_apply_eq_comp, hR0w, hw]
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst]; abel
      · simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd]; abel
    rw [e]
    show C.R0 z (Ring.inverse (1 - C.M * C.R0 z) ((1 - C.M * C.R0 z) w)) = _
    have h2 := congrArg (fun A : 𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗 => A w)
      (Ring.inverse_mul_cancel _ (C.isUnit_S hz))
    simp only [mul_apply_eq_comp, one_apply_eq_self] at h2
    rw [h2, hR0w]

/-- **`R(z)` is the resolvent of `𝓛` on the open set `U`**. -/
theorem isResolventOn_U : IsResolventOn C.lin C.U C.inv where
  mem z hz g := isResolventOn_good.mem z (good_of_mem_U hz) g
  right z hz g := isResolventOn_good.right z (good_of_mem_U hz) g
  left z hz u := isResolventOn_good.left z (good_of_mem_U hz) u

/-! ### The derivatives -/

/-- A local `HasDerivAt` criterion for vector-valued functions: if `f w = f z + (w - z)•g(w)` near
`z` and `g` is continuous at `z`, then `f'(z) = g(z)`. -/
lemma hasDerivAt_of_factor_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : ℂ → E} {z : ℂ} (hfg : ∀ᶠ w in 𝓝 z, f w = f z + (w - z) • g w)
    (hg : ContinuousAt g z) : HasDerivAt f (g z) z := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [nhdsWithin_le_nhds hfg, self_mem_nhdsWithin] with w hw hne
  rw [slope_def_module, hw, add_sub_cancel_left, smul_smul,
    inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul]

/-- Near a point of `U` the norm is at least half. -/
lemma eventually_U_half {z : ℂ} (hz : z ∈ C.U) :
    ∀ᶠ w in 𝓝 z, w ∈ C.U ∧ ‖z‖ / 2 ≤ ‖w‖ := by
  have h1 : ∀ᶠ w in 𝓝 z, w ∈ C.U := C.isOpen_U.mem_nhds hz
  have h2 : ∀ᶠ w in 𝓝 z, ‖z‖ / 2 < ‖w‖ :=
    (continuous_norm.tendsto z).eventually
      (lt_mem_nhds (by have := (good_of_mem_U hz).pos; linarith))
  filter_upwards [h1, h2] with w hw1 hw2 using ⟨hw1, hw2.le⟩

/-- `R` is continuous on `U`. -/
lemma continuousAt_inv {z : ℂ} (hz : z ∈ C.U) : ContinuousAt C.inv z := by
  have hzg := good_of_mem_U hz
  have hzp := hzg.pos
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hb : ∀ᶠ w in 𝓝 z, ‖C.inv w - C.inv z‖ ≤ ‖w - z‖ * (32 / ‖z‖ * (64 / ‖z‖)) := by
    filter_upwards [eventually_U_half hz] with w ⟨hwU, hwn⟩
    have hwg := good_of_mem_U hwU
    have hid := (isResolventOn_U (C := C)).identity hz hwU
    have e : C.inv w - C.inv z = -((w - z) • (C.inv z * C.inv w)) := by
      rw [← hid]; abel
    rw [e, norm_neg, norm_smul]
    gcongr
    calc ‖C.inv z * C.inv w‖ ≤ ‖C.inv z‖ * ‖C.inv w‖ := norm_mul_le _ _
      _ ≤ 32 / ‖z‖ * (64 / ‖z‖) := by
          gcongr
          · exact inv_norm hzg
          · calc ‖C.inv w‖ ≤ 32 / ‖w‖ := inv_norm hwg
              _ ≤ 32 / (‖z‖ / 2) := by gcongr
              _ = 64 / ‖z‖ := by field_simp; norm_num
  have hlim : Tendsto (fun w => ‖w - z‖ * (32 / ‖z‖ * (64 / ‖z‖))) (𝓝 z) (𝓝 0) := by
    simpa using (tendsto_norm_sub_self z).mul_const (32 / ‖z‖ * (64 / ‖z‖))
  exact squeeze_zero' (Eventually.of_forall fun w => norm_nonneg _) hb hlim

/-- **`∂_zR = -R²`** on `U`. -/
theorem hasDerivAt_inv {z : ℂ} (hz : z ∈ C.U) : HasDerivAt C.inv (-(C.inv z * C.inv z)) z := by
  have h := hasDerivAt_of_factor_smul (f := C.inv) (g := fun w => -(C.inv z * C.inv w)) (z := z)
    ?_ ((continuousAt_const.mul (continuousAt_inv hz)).neg)
  · exact h
  filter_upwards [C.isOpen_U.mem_nhds hz] with w hw
  have hid := (isResolventOn_U (C := C)).identity hz hw
  rw [smul_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq, ← hid]
  abel

/-- **`∂_z²R = 2R³`** on `U`: `-R²` has derivative `2R³`. -/
theorem hasDerivAt_neg_sq {z : ℂ} (hz : z ∈ C.U) :
    HasDerivAt (fun w => -(C.inv w * C.inv w)) ((2 : ℂ) • (C.inv z * C.inv z * C.inv z)) z := by
  have h := ((hasDerivAt_inv hz).mul (hasDerivAt_inv hz)).neg
  convert h using 1
  refine ContinuousLinearMap.ext fun g => ?_
  simp only [neg_apply, add_apply, mul_apply_eq_comp, map_neg, two_smul]
  abel

/-- The derivative of `R` is `-R²` on `U`, and its derivative is `2R³`. -/
theorem hasDerivAt_deriv_inv {z : ℂ} (hz : z ∈ C.U) :
    deriv C.inv z = -(C.inv z * C.inv z) ∧
      HasDerivAt (deriv C.inv) ((2 : ℂ) • (C.inv z * C.inv z * C.inv z)) z := by
  refine ⟨(hasDerivAt_inv hz).deriv, (hasDerivAt_neg_sq hz).congr_of_eventuallyEq ?_⟩
  filter_upwards [C.isOpen_U.mem_nhds hz] with w hw
  exact (hasDerivAt_inv hw).deriv

/-- **Corollary `agmonv4:coupled`, the operator bounds** (M2, `C_* = 64`): on the open region
`U = {Re z > -(11/20)|z|, |z| > 10a, |z| > 64K}` (`K = |V| + |β| + |γ| + |ρ|`, which contains
`|arg z| ≤ π/2 + δ₀`, `δ₀ < π/8`, `|z| > max(10a, 64K)`), the family `R(z)` is the resolvent of the
coupled operator `coupledLin`, it is complex differentiable with `∂_zR = -R²`, `∂_z²R = 2R³`, and
`‖R‖ ≤ 2⁵/|z|`, `‖∂_zR‖ ≤ 2¹⁰/|z|²`, `‖∂_z²R‖ ≤ 2¹⁶/|z|³`. -/
theorem agmonv4_coupled_operator :
    IsOpen C.U ∧ IsResolventOn (coupledLin C.ha C.hν1 C.hν2 C.Vm C.β C.γ C.ρ) C.U C.inv ∧
      ∀ z ∈ C.U, ‖C.inv z‖ ≤ 32 / ‖z‖ ∧ HasDerivAt C.inv (-(C.inv z * C.inv z)) z ∧
        ‖deriv C.inv z‖ ≤ 2 ^ 10 / ‖z‖ ^ 2 ∧
        HasDerivAt (deriv C.inv) ((2 : ℂ) • (C.inv z * C.inv z * C.inv z)) z ∧
        ‖(2 : ℂ) • (C.inv z * C.inv z * C.inv z)‖ ≤ 2 ^ 16 / ‖z‖ ^ 3 := by
  refine ⟨C.isOpen_U, isResolventOn_U, fun z hz => ?_⟩
  have hzg := good_of_mem_U hz
  have hzp := hzg.pos
  have hn := inv_norm hzg
  obtain ⟨hd1, hd2⟩ := hasDerivAt_deriv_inv hz
  refine ⟨hn, hasDerivAt_inv hz, ?_, hd2, ?_⟩
  · rw [hd1, norm_neg]
    calc ‖C.inv z * C.inv z‖ ≤ ‖C.inv z‖ * ‖C.inv z‖ := norm_mul_le _ _
      _ ≤ (32 / ‖z‖) * (32 / ‖z‖) := mul_le_mul hn hn (norm_nonneg _) (by positivity)
      _ = 2 ^ 10 / ‖z‖ ^ 2 := by field_simp; norm_num
  · rw [norm_smul]
    have h3 : ‖C.inv z * C.inv z * C.inv z‖ ≤ (32 / ‖z‖) * (32 / ‖z‖) * (32 / ‖z‖) :=
      (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul hn hn (norm_nonneg _) (by positivity))) hn (norm_nonneg _) (by positivity))
    calc ‖(2 : ℂ)‖ * ‖C.inv z * C.inv z * C.inv z‖ ≤ 2 * ((32 / ‖z‖) * (32 / ‖z‖) * (32 / ‖z‖)) := by
          rw [show ‖(2 : ℂ)‖ = 2 by norm_num]; gcongr
      _ = 2 ^ 16 / ‖z‖ ^ 3 := by field_simp; norm_num

end CoupledData

end ThermoBlowup.AgmonScalar
