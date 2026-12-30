/-
Copyright (c) 2026. All rights reserved.

# Corollary `agmonv4:coupled`: coupled high-scale kernels and prepared point rows for the family

Instantiates the abstract coupled resolvent and kernel theory of `AgmonCor3`–`6.lean` for the
actual coupled linearized operator of the constructed family (`hF : ColdFamily K K'`), discharging
all profile, reaction-matrix, strip, pin, and `Y₀` hypotheses via `high_coefficients_family` and
`highv4_coefficients_family` (`HighCoeffStated.lean`, `HighInverseFamily.lean`):

* `Mult.tight` and `coupledDataTight`: canonical named `AgmonScalar.CoupledData a` carrying the
  minimal supremum bounds of a `CoupledProfile`, so `coupledDataTight.lin` equals `coupledLin`
  and `coupledDataTight.K ≤ 511 P_*(a)²` regardless of the slack `KE, KF` fields of `Pr`.
* `PreparedHigh`: the first two conditions of `(prelowv4:inputs)` (`‖g‖_{X²} ≤ N/√P` and
  `|g| ≤ N` a.e. on `(0, 3]`, without the hot-tail condition), strictly implied by `R10.PreparedLow`.
* `agmonv4_coupled_objects_exist`: non-vacuity lemma proving the existence of `Pr` and `R` matching
  all project identifications uniformly in `ν ∈ [1/2, 1]`.
* `agmonv4_coupled_family`: full headline theorem for Corollary `agmonv4:coupled` (paper lines
  12184–12216), with only real constants (`C_star, C_pin, β₀`) existentially quantified, covering
  every `0 < δ₀ < π/8`, `M ≥ 0`, admissible pin weight `ω`, and uniformly `ν ∈ [1/2, 1]`, with
  all displays: resolvent existence, operator derivative bounds `j = 0, 1, 2`, kernel
  representation and Agmon point bounds `j = 0, 1, 2`, weighted matrix rows and columns
  `j = 0, 1, 2`, and `(agmonv4:prepared-point)`, `(agmonv4:prepared-pin)`,
  `(agmonv4:prepared-mixed)` for the actual `R10.obsStrip`, `R10.pinX`, and `R10.y0Norm`.
-/
import ThermoBlowup.AgmonCor6
import ThermoBlowup.R10Defs
import ThermoBlowup.HighInverseFamily

open Complex Metric Set MeasureTheory Filter Topology Real
open scoped ComplexConjugate InnerProductSpace

namespace ThermoBlowup.Left

/-! ### Tight multiplier bounds and canonical `CoupledData` for a `CoupledProfile` -/

section TightData

/-- Replace the slack upper bound `m.K` of a bounded measurable multiplier `m : Mult` by its
exact supremum `sup_x |m.f x|`. -/
noncomputable def tightMult (m : Mult) : Mult where
  f := m.f
  meas := m.meas
  K := sSup (range fun x => |m.f x|)
  K0 := Real.sSup_nonneg fun _ ⟨_, h⟩ => h ▸ abs_nonneg _
  bound x := le_csSup ⟨m.K, fun _ ⟨y, h⟩ => h ▸ m.bound y⟩ ⟨x, rfl⟩

lemma tightMult_K_le (m : Mult) {B : ℝ} (hm : ∀ x, |m.f x| ≤ B) :
    (tightMult m).K ≤ B :=
  csSup_le (range_nonempty _) fun _ ⟨x, h⟩ => h ▸ hm x

lemma tightMult_op_eq {a : ℝ} (m : Mult) :
    ((tightMult m).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) = m.op := by
  ext1 u
  apply Lp.ext
  filter_upwards [(tightMult m).op_ae (μ := ouMeasure a) u, m.op_ae (μ := ouMeasure a) u] with x h1 h2
  rw [h1, h2]
  rfl

lemma mulOp_eq_of_eq_f {a : ℝ} (m₁ m₂ : Mult) (hf : m₁.f = m₂.f) :
    (m₁.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) = m₂.op := by
  ext1 u
  apply Lp.ext
  filter_upwards [m₁.op_ae (μ := ouMeasure a) u, m₂.op_ae (μ := ouMeasure a) u] with x h1 h2
  rw [h1, h2, hf]

/-- Canonical `AgmonScalar.CoupledData` of a `CoupledProfile`, using exact supremum bounds
(`tightMult`) so the reaction-matrix bound `K` depends only on `Pr.E, Pr.F, Pr.μ`. -/
noncomputable def coupledDataTight {a ν : ℝ} (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Pr : CoupledProfile) : AgmonScalar.CoupledData a where
  ha := ha
  ν := ν
  hν1 := hν1
  hν2 := hν2
  Vm := tightMult Pr.Vm
  β := tightMult Pr.Bm
  γ := tightMult (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
  ρ := tightMult (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1))

/-- The linear operator of `coupledDataTight` is literally `coupledLin` of `Pr`. -/
lemma coupledDataTight_lin_eq {a ν : ℝ} (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Pr : CoupledProfile) :
    (coupledDataTight ha hν1 hν2 Pr).lin =
      coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
        (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)) := by
  ext1 u
  show blockOp (commonOp ha hν1 hν2 (tightMult Pr.Vm).f (tightMult Pr.Vm).meas
        (tightMult Pr.Vm).K0 (tightMult Pr.Vm).bound) (ouGen ha)
      (couplingOp (tightMult Pr.Bm) (tightMult (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1)))
        (tightMult (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)))) u =
    blockOp (commonOp ha hν1 hν2 Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound) (ouGen ha)
      (couplingOp Pr.Bm (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
        (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1))) u
  have hV : mulOp (tightMult Pr.Vm).f (tightMult Pr.Vm).meas (tightMult Pr.Vm).K0
      (tightMult Pr.Vm).bound = (Pr.Vm.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) :=
    tightMult_op_eq Pr.Vm
  have hB : ((tightMult Pr.Bm).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) = Pr.Bm.op :=
    tightMult_op_eq Pr.Bm
  have hC : ((tightMult (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))).op :
      Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) =
      (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1)).op :=
    tightMult_op_eq _
  have hR : ((tightMult (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1))).op :
      Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) =
      (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)).op :=
    tightMult_op_eq _
  simp only [blockOp, commonOp, couplingOp_apply, hV, hB, hC, hR]
  rfl

/-- Reaction-matrix bound: if `0 ≤ E, F, μ ≤ 73 P²` and `ν ∈ [1/2, 1]`, then
`(coupledDataTight ha hν1 hν2 Pr).K ≤ 511 P²`. -/
lemma coupledDataTight_K_le {a ν P : ℝ} (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Pr : CoupledProfile) (hμ0 : 0 ≤ Pr.μ) (hμb : Pr.μ ≤ 73 * P ^ 2)
    (hEb : ∀ x, Pr.E x ≤ 73 * P ^ 2) (hFb : ∀ x, Pr.F x ≤ 73 * P ^ 2) :
    (coupledDataTight ha hν1 hν2 Pr).K ≤ 511 * P ^ 2 := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hνi : ν⁻¹ ≤ 2 := (inv_le_comm₀ hν0 (by norm_num)).mpr (by linarith)
  have hV : (tightMult Pr.Vm).K ≤ 73 * P ^ 2 := by
    refine tightMult_K_le Pr.Vm fun x => ?_
    show |Pr.μ - Pr.E x| ≤ 73 * P ^ 2
    rw [abs_le]
    constructor <;> linarith [Pr.hE0 x, hEb x]
  have hB : (tightMult Pr.Bm).K ≤ 73 * P ^ 2 := by
    refine tightMult_K_le Pr.Bm fun x => ?_
    show |-Pr.F x| ≤ 73 * P ^ 2
    rw [abs_neg, abs_of_nonneg (Pr.hF0 x)]
    exact hFb x
  have hC : (tightMult (Pr.Cm hν0)).K ≤ 146 * P ^ 2 := by
    refine tightMult_K_le (Pr.Cm hν0) fun x => ?_
    show |ν⁻¹ * Pr.E x| ≤ 146 * P ^ 2
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hE0 x))]
    calc ν⁻¹ * Pr.E x ≤ 2 * (73 * P ^ 2) :=
          mul_le_mul hνi (hEb x) (Pr.hE0 x) (by norm_num)
      _ = 146 * P ^ 2 := by ring
  have hR : (tightMult (Pr.Rm hν0)).K ≤ 146 * P ^ 2 := by
    refine tightMult_K_le (Pr.Rm hν0) fun x => ?_
    show |ν⁻¹ * Pr.F x| ≤ 146 * P ^ 2
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 x))]
    calc ν⁻¹ * Pr.F x ≤ 2 * (73 * P ^ 2) :=
          mul_le_mul hνi (hFb x) (Pr.hF0 x) (by norm_num)
      _ = 146 * P ^ 2 := by ring
  show (tightMult Pr.Vm).K + (tightMult Pr.Bm).K + (tightMult (Pr.Cm hν0)).K +
      (tightMult (Pr.Rm hν0)).K ≤ 511 * P ^ 2
  linarith [sq_nonneg P]

end TightData

/-! ### Prepared sources without hot-tail condition (`prelowv4:inputs`, first two conditions) -/

section PreparedHighClass

/-- **The first two conditions of `(prelowv4:inputs)`** (no hot-tail condition on `g_u`):
`‖g‖_{X²} ≤ N / √P` and `|g| ≤ N` a.e. on `(0, 3]`. Every `R10.PreparedLow` source satisfies
`PreparedHigh` (`PreparedHigh.ofPreparedLow`). -/
def PreparedHigh {a : ℝ} (P N : ℝ)
    (g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) : Prop :=
  (∀ k : Fin 2, ‖AgmonScalar.cpr k g‖ ≤ N / Real.sqrt P) ∧
  (∀ k : Fin 2, ∀ᵐ y ∂(ouMeasure a), y ≤ 3 → ‖(AgmonScalar.cpr k g : Lp ℂ 2 (ouMeasure a)) y‖ ≤ N)

lemma PreparedHigh.ofPreparedLow {a P H J Kg N : ℝ}
    {g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)} (hg : R10.PreparedLow P H J Kg N g) :
    PreparedHigh P N g := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · fin_cases k
    · exact hg.fst_norm_le
    · exact hg.snd_norm_le
  · fin_cases k
    · exact hg.fst_ae_bound_three
    · exact hg.snd_ae_bound_three

end PreparedHighClass

/-! ### Identification of arbitrary resolvents on `C.U` and prepared derivative bounds -/

section ResolventTransfer

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- On the open region `C.U`, every `z ∈ C.U` belongs to `nonEig C.lin`, and any resolvent `R` of
`C.lin` on `nonEig C.lin` coincides with `C.inv` on `C.U` along with its first two derivatives. -/
lemma resolvent_eq_on_U {C : AgmonScalar.CoupledData a}
    {R : ℂ → (𝓗 × 𝓗) →L[ℂ] (𝓗 × 𝓗)}
    (HR : IsResolventOn C.lin (nonEig C.lin) R) {z : ℂ} (hz : z ∈ C.U) :
    z ∈ nonEig C.lin ∧ R z = C.inv z ∧ deriv R z = deriv C.inv z ∧
      deriv (deriv R) z = deriv (deriv C.inv) z := by
  have hsub : C.U ⊆ nonEig C.lin := by
    intro w hw u hu
    have hzero : w • (u : 𝓗 × 𝓗) - C.lin u = 0 := by rw [hu, sub_self]
    have hleft := C.isResolventOn_U.left w hw u
    rw [hzero, map_zero] at hleft
    exact hleft.symm
  have heq : ∀ w ∈ C.U, R w = C.inv w := by
    intro w hw
    refine ContinuousLinearMap.ext fun g => ?_
    have hr := C.isResolventOn_U.right w hw g
    have hl := HR.left w (hsub hw) ⟨C.inv w g, C.isResolventOn_U.mem w hw g⟩
    rw [hr] at hl
    exact hl
  have hfeq : R =ᶠ[𝓝 z] C.inv := Filter.eventuallyEq_iff_exists_mem.mpr ⟨C.U, C.isOpen_U.mem_nhds hz, heq⟩
  have hdeq : deriv R =ᶠ[𝓝 z] deriv C.inv := hfeq.deriv
  exact ⟨hsub hz, heq z hz, hfeq.deriv_eq, hdeq.deriv_eq⟩

/-- Prepared-source bounds for `U₀ = C.inv z g`, `U₁ = (deriv C.inv z) g`,
`U₂ = (deriv (deriv C.inv) z) g` in the actual `R10.obsStrip`, `R10.pinX`, and `R10.y0Norm`. -/
lemma coupled_prepared_deriv_bounds {ν P M Cpin : ℝ} {ω w' : ℝ → ℝ}
    (ha : 0 < a) (ha1 : 1 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Pr : CoupledProfile) (hP1 : 1 ≤ P)
    (hSE : ∀ x, Real.sqrt (Pr.E x) ≤ 9 * P)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hpin_pos : ∀ x, |innerC0 + P * (x - 1)| ≤ 1 → 0 < x)
    (hpin_in : ∀ x, |innerC0 + P * (x - 1)| ≤ 1 → x ∈ R10.obsStrip P (max M 1))
    (hstrip2 : ∀ x ∈ R10.obsStrip P (max M 1), x ≤ 2)
    (hCpin : |R10.pinNormDenom ω P w'|⁻¹ * |∫ η, ω η * deriv innerTheta η|⁻¹ *
        (∫ η, |ω η|) ≤ Cpin)
    {z : ℂ} (hz : z ∈ (coupledDataTight ha hν1 hν2 Pr).U)
    (hR38 : 38025 * a ^ 2 ≤ ‖z‖)
    {N : ℝ} (hN : 0 ≤ N) {g : 𝓗 × 𝓗} (hg : PreparedHigh P N g) :
    let C := coupledDataTight ha hν1 hν2 Pr
    let U₀ := C.inv z g
    let U₁ := (deriv C.inv z) g
    let U₂ := (deriv (deriv C.inv) z) g
    R10.pairFormDomain ha U₀ ∧ R10.pairFormDomain ha U₁ ∧ R10.pairFormDomain ha U₂ ∧
    R10.stripSup ha P M U₀ ≤ 2 ^ 18 * N / ‖z‖ ∧
    R10.stripSup ha P M U₁ ≤ 2 ^ 25 * N / ‖z‖ ^ 2 ∧
    R10.stripSup ha P M U₂ ≤ 2 ^ 32 * N / ‖z‖ ^ 3 ∧
    ‖R10.pinX ha ω P w' U₀‖ ≤ Cpin * 2 ^ 18 * N / (P * ‖z‖) ∧
    ‖R10.pinX ha ω P w' U₁‖ ≤ Cpin * 2 ^ 25 * N / (P * ‖z‖ ^ 2) ∧
    ‖R10.pinX ha ω P w' U₂‖ ≤ Cpin * 2 ^ 32 * N / (P * ‖z‖ ^ 3) ∧
    R10.y0Norm ha Pr P M U₀ ≤ (2 ^ 18 + 9 * 32) * N * Real.sqrt P / ‖z‖ ∧
    R10.y0Norm ha Pr P M U₁ ≤ (2 ^ 25 + 9 * 32 ^ 2) * N * Real.sqrt P / ‖z‖ ^ 2 ∧
    R10.y0Norm ha Pr P M U₂ ≤ (2 ^ 32 + 18 * 32 ^ 3) * N * Real.sqrt P / ‖z‖ ^ 3 := by
  set C := coupledDataTight ha hν1 hν2 Pr with hCdef
  have hzg := C.good_of_mem_U hz
  have hP0 : 0 < P := lt_of_lt_of_le one_pos hP1
  have hz0 : 0 < ‖z‖ := hzg.pos
  obtain ⟨hd1, hd2⟩ := C.hasDerivAt_deriv_inv hz
  have hU1_eq : (deriv C.inv z) g = -(C.inv z (C.inv z g)) := by
    rw [hd1]; rfl
  have hU2_eq : (deriv (deriv C.inv) z) g = (2 : ℂ) • C.inv z (C.inv z (C.inv z g)) := by
    rw [hd2.deriv]; rfl
  -- form-domain memberships
  have hdom0 : R10.pairFormDomain ha (C.inv z g) :=
    ⟨C.inv_mem_form hzg g 0, C.inv_mem_form hzg g 1⟩
  have hdom1' : R10.pairFormDomain ha (C.inv z (C.inv z g)) :=
    ⟨C.inv_mem_form hzg _ 0, C.inv_mem_form hzg _ 1⟩
  have hdom2' : R10.pairFormDomain ha (C.inv z (C.inv z (C.inv z g))) :=
    ⟨C.inv_mem_form hzg _ 0, C.inv_mem_form hzg _ 1⟩
  have hdom1 : R10.pairFormDomain ha ((deriv C.inv z) g) := by
    rw [hU1_eq]; exact hdom1'.neg
  have hdom2 : R10.pairFormDomain ha ((deriv (deriv C.inv) z) g) := by
    rw [hU2_eq]; exact hdom2'.smul 2
  -- stripSup bounds on `max M 1` (hence also on `M`)
  set M' := max M 1 with hM'def
  have hstrip_M' : ∀ (U : 𝓗 × 𝓗), R10.pairFormDomain ha U →
      R10.stripSup ha P M U ≤ R10.stripSup ha P M' U := by
    intro U hU
    refine R10.stripSup_le (R10.stripSup_nonneg ha P M' U) fun x hx => ?_
    have hx' : x ∈ R10.obsStrip P M' := R10.obsStrip_mono hP1 (le_max_left M 1) hx
    exact ⟨R10.norm_ouRep_fst_le_stripSup hP0 hU hx', R10.norm_ouRep_snd_le_stripSup hP0 hU hx'⟩
  have hpt0 : R10.stripSup ha P M' (C.inv z g) ≤ 2 ^ 18 * N / ‖z‖ :=
    R10.stripSup_le (by positivity) fun x hx =>
      ⟨(C.prepared_point hzg hR38 0 hx.1 (hstrip2 x hx) hN hP1 g hg.2 hg.1).1,
       (C.prepared_point hzg hR38 1 hx.1 (hstrip2 x hx) hN hP1 g hg.2 hg.1).1⟩
  have hpt1' : R10.stripSup ha P M' (C.inv z (C.inv z g)) ≤ 2 ^ 25 * N / ‖z‖ ^ 2 :=
    R10.stripSup_le (by positivity) fun x hx =>
      ⟨(C.prepared_point hzg hR38 0 hx.1 (hstrip2 x hx) hN hP1 g hg.2 hg.1).2.1,
       (C.prepared_point hzg hR38 1 hx.1 (hstrip2 x hx) hN hP1 g hg.2 hg.1).2.1⟩
  have hpt2' : R10.stripSup ha P M' (C.inv z (C.inv z (C.inv z g))) ≤ 2 ^ 31 * N / ‖z‖ ^ 3 :=
    R10.stripSup_le (by positivity) fun x hx =>
      ⟨(C.prepared_point hzg hR38 0 hx.1 (hstrip2 x hx) hN hP1 g hg.2 hg.1).2.2,
       (C.prepared_point hzg hR38 1 hx.1 (hstrip2 x hx) hN hP1 g hg.2 hg.1).2.2⟩
  have hpt1 : R10.stripSup ha P M' ((deriv C.inv z) g) ≤ 2 ^ 25 * N / ‖z‖ ^ 2 := by
    rw [hU1_eq]
    exact (R10.stripSup_neg_le hP0 hdom1').trans hpt1'
  have hpt2 : R10.stripSup ha P M' ((deriv (deriv C.inv) z) g) ≤ 2 ^ 32 * N / ‖z‖ ^ 3 := by
    rw [hU2_eq]
    calc R10.stripSup ha P M' ((2 : ℂ) • C.inv z (C.inv z (C.inv z g)))
        ≤ ‖(2 : ℂ)‖ * R10.stripSup ha P M' (C.inv z (C.inv z (C.inv z g))) :=
          R10.stripSup_smul_le hP0 2 hdom2'
      _ ≤ 2 * (2 ^ 31 * N / ‖z‖ ^ 3) := by
          rw [show ‖(2 : ℂ)‖ = 2 by norm_num]; gcongr
      _ = 2 ^ 32 * N / ‖z‖ ^ 3 := by ring
  -- pin bounds via `pinX_bound_of_stripSup` on `M'`
  have hpin_of : ∀ (U : 𝓗 × 𝓗) (B : ℝ), R10.pairFormDomain ha U →
      R10.stripSup ha P M' U ≤ B → 0 ≤ B → ‖R10.pinX ha ω P w' U‖ ≤ Cpin / P * B := by
    intro U B hU hUB hB
    refine (R10.pinX_bound_of_stripSup hP0 hω hωs hpin_pos hpin_in hU).trans ?_
    have hK0 : 0 ≤ |R10.pinNormDenom ω P w'|⁻¹ * |∫ η, ω η * deriv innerTheta η|⁻¹ *
        ∫ η, |ω η| :=
      mul_nonneg (mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (inv_nonneg.mpr (abs_nonneg _)))
        (integral_nonneg fun _ => abs_nonneg _)
    calc _ ≤ Cpin / P * R10.stripSup ha P M' U :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hCpin hP0.le)
            (R10.stripSup_nonneg ha P M' U)
      _ ≤ Cpin / P * B := mul_le_mul_of_nonneg_left hUB (div_nonneg (hK0.trans hCpin) hP0.le)
  have hpin0 : ‖R10.pinX ha ω P w' (C.inv z g)‖ ≤ Cpin * 2 ^ 18 * N / (P * ‖z‖) := by
    refine (hpin_of _ _ hdom0 hpt0 (by positivity)).trans (le_of_eq ?_); ring
  have hpin1 : ‖R10.pinX ha ω P w' ((deriv C.inv z) g)‖ ≤ Cpin * 2 ^ 25 * N / (P * ‖z‖ ^ 2) := by
    refine (hpin_of _ _ hdom1 hpt1 (by positivity)).trans (le_of_eq ?_); ring
  have hpin2 : ‖R10.pinX ha ω P w' ((deriv (deriv C.inv) z) g)‖ ≤
      Cpin * 2 ^ 32 * N / (P * ‖z‖ ^ 3) := by
    refine (hpin_of _ _ hdom2 hpt2 (by positivity)).trans (le_of_eq ?_); ring
  -- fuel `√E` bounds via `tightMult Pr.SE`
  have hSE_op : ((tightMult Pr.SE).op : 𝓗 →L[ℂ] 𝓗) = Pr.SE.op := tightMult_op_eq Pr.SE
  have hSE_K : (tightMult Pr.SE).K ≤ 9 * P := by
    refine tightMult_K_le Pr.SE fun x => ?_
    show |Real.sqrt (Pr.E x)| ≤ 9 * P
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hSE x
  obtain ⟨hf0, hf1, hf2⟩ := C.prepared_fuel hzg (tightMult Pr.SE) g hg.1
  rw [hSE_op] at hf0 hf1 hf2
  have ha4_le : a ^ (-(1 / 4 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos ha1 (by norm_num)
  have ha4_0 : 0 ≤ a ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg ha.le _
  have hsP1 : 1 ≤ Real.sqrt P := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hP1
  have hsP0 : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP0
  have hPP : P / Real.sqrt P = Real.sqrt P := by
    rw [div_eq_iff hsP0.ne', Real.mul_self_sqrt hP0.le]
  have hy0_step : ∀ (m : ℕ) (Cj : ℝ) (U : 𝓗 × 𝓗), 0 ≤ Cj →
      R10.stripSup ha P M U ≤ Cj * N / ‖z‖ ^ m →
      ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) U.1‖ ≤ (tightMult Pr.SE).K * (32 / ‖z‖) ^ m * (N / Real.sqrt P) →
      R10.y0Norm ha Pr P M U ≤ (Cj + 9 * 32 ^ m) * N * Real.sqrt P / ‖z‖ ^ m := by
    intro m Cj U hCj hS hF
    unfold R10.y0Norm
    have hF' : a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) U.1‖ ≤
        9 * 32 ^ m * N * Real.sqrt P / ‖z‖ ^ m := by
      have h1 : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) U.1‖ ≤ 9 * 32 ^ m * N * Real.sqrt P / ‖z‖ ^ m := by
        calc ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) U.1‖
            ≤ (tightMult Pr.SE).K * (32 / ‖z‖) ^ m * (N / Real.sqrt P) := hF
          _ ≤ (9 * P) * (32 / ‖z‖) ^ m * (N / Real.sqrt P) := by gcongr
          _ = 9 * 32 ^ m * N * (P / Real.sqrt P) / ‖z‖ ^ m := by rw [div_pow]; ring
          _ = 9 * 32 ^ m * N * Real.sqrt P / ‖z‖ ^ m := by rw [hPP]
      calc a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) U.1‖
          ≤ 1 * (9 * 32 ^ m * N * Real.sqrt P / ‖z‖ ^ m) :=
            mul_le_mul ha4_le h1 (norm_nonneg _) (by norm_num)
        _ = 9 * 32 ^ m * N * Real.sqrt P / ‖z‖ ^ m := one_mul _
    have hS' : Cj * N / ‖z‖ ^ m ≤ Cj * N * Real.sqrt P / ‖z‖ ^ m := by
      have : Cj * N * 1 ≤ Cj * N * Real.sqrt P := mul_le_mul_of_nonneg_left hsP1 (by positivity)
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    calc R10.stripSup ha P M U + a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) U.1‖
        ≤ Cj * N * Real.sqrt P / ‖z‖ ^ m + 9 * 32 ^ m * N * Real.sqrt P / ‖z‖ ^ m :=
          add_le_add (hS.trans hS') hF'
      _ = (Cj + 9 * 32 ^ m) * N * Real.sqrt P / ‖z‖ ^ m := by ring
  have hy0_0 : R10.y0Norm ha Pr P M (C.inv z g) ≤ (2 ^ 18 + 9 * 32) * N * Real.sqrt P / ‖z‖ := by
    have := hy0_step 1 (2 ^ 18) (C.inv z g) (by norm_num)
      (by rw [pow_one]; exact (hstrip_M' _ hdom0).trans hpt0)
      (by rw [pow_one]; exact hf0)
    simpa only [pow_one] using this
  have hy0_1 : R10.y0Norm ha Pr P M ((deriv C.inv z) g) ≤
      (2 ^ 25 + 9 * 32 ^ 2) * N * Real.sqrt P / ‖z‖ ^ 2 := by
    refine hy0_step 2 (2 ^ 25) ((deriv C.inv z) g) (by norm_num)
      ((hstrip_M' _ hdom1).trans hpt1) ?_
    rw [hU1_eq, Prod.fst_neg, map_neg, norm_neg]
    exact hf1
  have hy0_2 : R10.y0Norm ha Pr P M ((deriv (deriv C.inv) z) g) ≤
      (2 ^ 32 + 18 * 32 ^ 3) * N * Real.sqrt P / ‖z‖ ^ 3 := by
    have hF2 : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) ((deriv (deriv C.inv) z) g).1‖ ≤
        2 * ((tightMult Pr.SE).K * (32 / ‖z‖) ^ 3 * (N / Real.sqrt P)) := by
      rw [hU2_eq, Prod.smul_fst, map_smul, norm_smul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      exact mul_le_mul_of_nonneg_left hf2 (by norm_num)
    unfold R10.y0Norm
    have hF' : a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) ((deriv (deriv C.inv) z) g).1‖ ≤
        18 * 32 ^ 3 * N * Real.sqrt P / ‖z‖ ^ 3 := by
      have h1 : ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) ((deriv (deriv C.inv) z) g).1‖ ≤
          18 * 32 ^ 3 * N * Real.sqrt P / ‖z‖ ^ 3 := by
        calc ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) ((deriv (deriv C.inv) z) g).1‖
            ≤ 2 * ((tightMult Pr.SE).K * (32 / ‖z‖) ^ 3 * (N / Real.sqrt P)) := hF2
          _ ≤ 2 * ((9 * P) * (32 / ‖z‖) ^ 3 * (N / Real.sqrt P)) := by gcongr
          _ = 18 * 32 ^ 3 * N * (P / Real.sqrt P) / ‖z‖ ^ 3 := by rw [div_pow]; ring
          _ = 18 * 32 ^ 3 * N * Real.sqrt P / ‖z‖ ^ 3 := by rw [hPP]
      calc a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) ((deriv (deriv C.inv) z) g).1‖
          ≤ 1 * (18 * 32 ^ 3 * N * Real.sqrt P / ‖z‖ ^ 3) :=
            mul_le_mul ha4_le h1 (norm_nonneg _) (by norm_num)
        _ = 18 * 32 ^ 3 * N * Real.sqrt P / ‖z‖ ^ 3 := one_mul _
    have hS : R10.stripSup ha P M ((deriv (deriv C.inv) z) g) ≤ 2 ^ 32 * N / ‖z‖ ^ 3 :=
      (hstrip_M' _ hdom2).trans hpt2
    have hS' : 2 ^ 32 * N / ‖z‖ ^ 3 ≤ 2 ^ 32 * N * Real.sqrt P / ‖z‖ ^ 3 := by
      have : 2 ^ 32 * N * 1 ≤ 2 ^ 32 * N * Real.sqrt P :=
        mul_le_mul_of_nonneg_left hsP1 (by positivity)
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    calc R10.stripSup ha P M ((deriv (deriv C.inv) z) g) +
          a ^ (-(1 / 4 : ℝ)) * ‖(Pr.SE.op : 𝓗 →L[ℂ] 𝓗) ((deriv (deriv C.inv) z) g).1‖
        ≤ 2 ^ 32 * N * Real.sqrt P / ‖z‖ ^ 3 + 18 * 32 ^ 3 * N * Real.sqrt P / ‖z‖ ^ 3 :=
          add_le_add (hS.trans hS') hF'
      _ = (2 ^ 32 + 18 * 32 ^ 3) * N * Real.sqrt P / ‖z‖ ^ 3 := by ring
  exact ⟨hdom0, hdom1, hdom2, (hstrip_M' _ hdom0).trans hpt0, (hstrip_M' _ hdom1).trans hpt1,
    (hstrip_M' _ hdom2).trans hpt2, hpin0, hpin1, hpin2, hy0_0, hy0_1, hy0_2⟩

end ResolventTransfer

/-! ### Non-vacuity and headline theorem for Corollary `agmonv4:coupled` -/

section AgmonCoupledHeadline

/-- **Non-vacuity / existence of the constructed family's coupled profile and resolvent**,
uniformly in `ν ∈ [1/2, 1]`. -/
theorem agmonv4_coupled_objects_exist {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν (hν : ν ∈ Icc (1 / 2 : ℝ) 1),
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile)
        (R : ℂ → (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
          (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))),
        Pr.E = profE K K' β ν (mZero K K' β ν) ∧
        Pr.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        (∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        IsResolventOn (coupledLin ha hν.1 hν.2 Pr.Vm Pr.Bm
            (Pr.Cm (lt_of_lt_of_le (by norm_num) hν.1))
            (Pr.Rm (lt_of_lt_of_le (by norm_num) hν.1)))
          (nonEig (coupledLin ha hν.1 hν.2 Pr.Vm Pr.Bm
            (Pr.Cm (lt_of_lt_of_le (by norm_num) hν.1))
            (Pr.Rm (lt_of_lt_of_le (by norm_num) hν.1)))) R := by
  obtain ⟨β₀, hinv⟩ := highv4_inverse_family hF (M := 1) one_pos
  refine ⟨β₀, fun β hβ ν hν => ?_⟩
  obtain ⟨ha, Pr, -, hPE, hPF, hPμ, -, R, HR, -⟩ := hinv β hβ ν hν
  exact ⟨ha, Pr, R, hPE, hPμ, hPF, HR⟩

set_option maxHeartbeats 4000000 in
/-- **Corollary `agmonv4:coupled` (full headline theorem for the constructed family)**:
For fixed `0 < δ₀ < π/8`, `M ≥ 0`, and admissible pin weight `ω` (continuous, vanishing on
`|η| ≥ 1`, `∫ ω ϑ' ≠ 0`), there exist constants `C_star > 0` (`C_star = 38026`), `C_pin > 0`, and
`β₀` such that for all `β ≥ β₀`, uniformly in `ν ∈ [1/2, 1]`, and for EVERY coupled profile `Pr`
and resolvent `R` matching the constructed family's identifications (with `a = (mZero K K' β ν).2.2.2.1`,
`P = Pstar a`, `w' = asmW' K K' β ν (mZero K K' β ν)`, and `C = coupledDataTight ha hν.1 hν.2 Pr`):

1. `R10.pinNormDenom ω P w' ≠ 0` (the normalized pin `R10.pinX` is well-defined).
2. For every `z : ℂ` with `|arg z| ≤ π/2 + δ₀` and `C_star * P² ≤ |z|`:
   * **Resolvent existence & identity**: `z ∈ nonEig 𝓛`, `R z = C.inv z`, `deriv R z = deriv C.inv z`,
     `deriv (deriv R) z = deriv (deriv C.inv) z`, `HasDerivAt R (-(R z * R z)) z`,
     `HasDerivAt (deriv R) ((2 : ℂ) • (R z * R z * R z)) z`.
   * **Operator bounds**: `‖R z‖ ≤ 32 / |z|`, `‖deriv R z‖ ≤ 2¹⁰ / |z|²`,
     `‖deriv (deriv R) z‖ ≤ 2¹⁶ / |z|³`.
   * **Common-conjugated matrix kernel `C.ckernel`**: represents `R z` on `X²`, is twice complex
     differentiable in `z`, and satisfies the Agmon point bounds for `j = 0, 1, 2` with
     `c = 1/65`:
     `|R̂| ≤ 384 |z|^{-1/2} e^{-(√|z|/65)|x-y|}`,
     `|∂_z R̂| ≤ 2¹⁵ |z|^{-3/2} e^{-(√|z|/65)|x-y|}`,
     `|∂_z² R̂| ≤ 2²² |z|^{-5/2} e^{-(√|z|/65)|x-y|}`.
   * **Weighted matrix rows and columns** (`j = 0, 1, 2`): `C.crow` and `C.ccol` and their `j = 1, 2`
     iterates satisfy `WInt` and `wI ≤ (C_j |z|^{-j-3/4})²` (`2 rq |z| = 2⁷ |z|^{-3/4}`).
   * **Prepared source bounds** `(agmonv4:prepared-point)`, `(agmonv4:prepared-pin)`,
     `(agmonv4:prepared-mixed)`: for every `N ≥ 0` and every `g` satisfying the first two
     conditions of `(prelowv4:inputs)` (`PreparedHigh P N g`, in particular every
     `R10.PreparedLow P H J Kg N g`), `U_j = ∂_z^j R(z) g` (`j = 0, 1, 2`) lies in
     `R10.pairFormDomain ha` and satisfies:
     - `R10.stripSup ha P M U_j ≤ C_pt_j · N / |z|^{j+1}`,
     - `‖R10.pinX ha ω P w' U_j‖ ≤ C_pin · C_pt_j · N / (P |z|^{j+1})`,
     - `R10.y0Norm ha Pr P M U_j ≤ C_y0_j · N √P / |z|^{j+1}`.

Only the three real constants `C_star`, `C_pin`, `β₀` are existentially quantified (non-vacuity is
supplied by `agmonv4_coupled_objects_exist`). -/
theorem agmonv4_coupled_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {δ₀ M : ℝ} {ω : ℝ → ℝ}
    (hδ0 : 0 < δ₀) (hδ1 : δ₀ < π / 8) (hM0 : 0 ≤ M)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ C_star C_pin β₀ : ℝ, 0 < C_star ∧ 0 < C_pin ∧
      ∀ β ≥ β₀, ∀ ν (hν : ν ∈ Icc (1 / 2 : ℝ) 1),
        let y := mZero K K' β ν
        let a := y.2.2.2.1
        let P := Pstar a
        let w' := asmW' K K' β ν y
        ∀ (ha : 0 < a) (Pr : CoupledProfile)
          (R : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
            (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))),
          let hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν.1
          let 𝓛 := coupledLin ha hν.1 hν.2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
          let C := coupledDataTight ha hν.1 hν.2 Pr
          Pr.E = profE K K' β ν y →
          Pr.μ = mMu K ν a y.2.2.1 →
          (∀ x, Pr.F x = profE K K' β ν y x * asmF K K' β ν y (max x 0)) →
          IsResolventOn 𝓛 (nonEig 𝓛) R →
          R10.pinNormDenom ω P w' ≠ 0 ∧
          ∀ z : ℂ, |Complex.arg z| ≤ π / 2 + δ₀ → C_star * P ^ 2 ≤ ‖z‖ →
            -- (1) Resolvent existence, identity, and operator derivatives
            z ∈ nonEig 𝓛 ∧
            R z = C.inv z ∧
            deriv R z = deriv C.inv z ∧
            deriv (deriv R) z = deriv (deriv C.inv) z ∧
            HasDerivAt R (-(R z * R z)) z ∧
            HasDerivAt (deriv R) ((2 : ℂ) • (R z * R z * R z)) z ∧
            ‖R z‖ ≤ 32 / ‖z‖ ∧
            ‖deriv R z‖ ≤ 2 ^ 10 / ‖z‖ ^ 2 ∧
            ‖deriv (deriv R) z‖ ≤ 2 ^ 16 / ‖z‖ ^ 3 ∧
            -- (2) Matrix kernel representation & j = 0, 1, 2 Agmon bounds
            (∀ (i : Fin 2) (x : ℝ), 0 ≤ x →
              ∀ g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a),
                conjRep ha (AgmonScalar.cpr i (R z g)) x =
                  ∑ k : Fin 2, ∫ s in Ioi 0, C.ckernel z i k x s *
                    ((Real.exp (-(a * s ^ 2) / 4) : ℂ) *
                      (AgmonScalar.cpr k g : Lp ℂ 2 (ouMeasure a)) s)) ∧
            (∀ (i k : Fin 2) (x s : ℝ), 0 ≤ x → 0 ≤ s →
              ‖C.ckernel z i k x s‖ ≤ 384 / √‖z‖ * Real.exp (-(√‖z‖ / 65 * |x - s|)) ∧
              DifferentiableAt ℂ (fun w => C.ckernel w i k x s) z ∧
              ‖deriv (fun w => C.ckernel w i k x s) z‖ ≤
                2 ^ 15 / (‖z‖ * √‖z‖) * Real.exp (-(√‖z‖ / 65 * |x - s|)) ∧
              DifferentiableAt ℂ (deriv (fun w => C.ckernel w i k x s)) z ∧
              ‖deriv (deriv (fun w => C.ckernel w i k x s)) z‖ ≤
                2 ^ 22 / (‖z‖ ^ 2 * √‖z‖) * Real.exp (-(√‖z‖ / 65 * |x - s|))) ∧
            -- (3) Weighted matrix rows and columns (j = 0, 1, 2)
            (∀ (i k : Fin 2) (x : ℝ), 0 ≤ x →
              (AgmonScalar.WInt x (√‖z‖ / 65) (AgmonScalar.cpr k (C.crow z i x)) ∧
                AgmonScalar.wI x (√‖z‖ / 65) (AgmonScalar.cpr k (C.crow z i x)) ≤
                  (2 * AgmonScalar.rq ‖z‖) ^ 2) ∧
              (AgmonScalar.WInt x (√‖z‖ / 65) (AgmonScalar.cpr k (C.adj z (C.crow z i x))) ∧
                AgmonScalar.wI x (√‖z‖ / 65) (AgmonScalar.cpr k (C.adj z (C.crow z i x))) ≤
                  (64 / ‖z‖ * (2 * AgmonScalar.rq ‖z‖)) ^ 2) ∧
              (AgmonScalar.WInt x (√‖z‖ / 65) (AgmonScalar.cpr k (C.adj z (C.adj z (C.crow z i x)))) ∧
                AgmonScalar.wI x (√‖z‖ / 65) (AgmonScalar.cpr k (C.adj z (C.adj z (C.crow z i x)))) ≤
                  (64 / ‖z‖ * (64 / ‖z‖ * (2 * AgmonScalar.rq ‖z‖))) ^ 2) ∧
              (AgmonScalar.WInt x (√‖z‖ / 65) (AgmonScalar.cpr i (C.ccol z k x)) ∧
                AgmonScalar.wI x (√‖z‖ / 65) (AgmonScalar.cpr i (C.ccol z k x)) ≤
                  (2 * AgmonScalar.rq ‖z‖) ^ 2) ∧
              (AgmonScalar.WInt x (√‖z‖ / 65) (AgmonScalar.cpr i (C.inv z (C.ccol z k x))) ∧
                AgmonScalar.wI x (√‖z‖ / 65) (AgmonScalar.cpr i (C.inv z (C.ccol z k x))) ≤
                  (64 / ‖z‖ * (2 * AgmonScalar.rq ‖z‖)) ^ 2) ∧
              (AgmonScalar.WInt x (√‖z‖ / 65) (AgmonScalar.cpr i (C.inv z (C.inv z (C.ccol z k x)))) ∧
                AgmonScalar.wI x (√‖z‖ / 65) (AgmonScalar.cpr i (C.inv z (C.inv z (C.ccol z k x)))) ≤
                  (64 / ‖z‖ * (64 / ‖z‖ * (2 * AgmonScalar.rq ‖z‖))) ^ 2)) ∧
            -- (4) Prepared source bounds (`agmonv4:prepared-point`, `prepared-pin`, `prepared-mixed`)
            (∀ (N : ℝ), 0 ≤ N → ∀ g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a),
              PreparedHigh P N g →
              let U₀ := R z g
              let U₁ := (deriv R z) g
              let U₂ := (deriv (deriv R) z) g
              R10.pairFormDomain ha U₀ ∧ R10.pairFormDomain ha U₁ ∧ R10.pairFormDomain ha U₂ ∧
              R10.stripSup ha P M U₀ ≤ 2 ^ 18 * N / ‖z‖ ∧
              R10.stripSup ha P M U₁ ≤ 2 ^ 25 * N / ‖z‖ ^ 2 ∧
              R10.stripSup ha P M U₂ ≤ 2 ^ 32 * N / ‖z‖ ^ 3 ∧
              ‖R10.pinX ha ω P w' U₀‖ ≤ C_pin * 2 ^ 18 * N / (P * ‖z‖) ∧
              ‖R10.pinX ha ω P w' U₁‖ ≤ C_pin * 2 ^ 25 * N / (P * ‖z‖ ^ 2) ∧
              ‖R10.pinX ha ω P w' U₂‖ ≤ C_pin * 2 ^ 32 * N / (P * ‖z‖ ^ 3) ∧
              R10.y0Norm ha Pr P M U₀ ≤ (2 ^ 18 + 9 * 32) * N * Real.sqrt P / ‖z‖ ∧
              R10.y0Norm ha Pr P M U₁ ≤ (2 ^ 25 + 9 * 32 ^ 2) * N * Real.sqrt P / ‖z‖ ^ 2 ∧
              R10.y0Norm ha Pr P M U₂ ≤ (2 ^ 32 + 18 * 32 ^ 3) * N * Real.sqrt P / ‖z‖ ^ 3) := by
  set M' := max M 1 with hM'def
  have hM'0 : 0 < M' := lt_of_lt_of_le one_pos (le_max_right M 1)
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βR, hR⟩ := rel_facts hF
  obtain ⟨βH, hH⟩ := high_coefficients_family hF
  obtain ⟨Ch, -, hcoeff⟩ := highv4_coefficients_family hF hω hωs hd₀ hM'0
  obtain ⟨βC, hC⟩ := hcoeff (1 / 2) (by norm_num)
  set K₁ : ℝ := |∫ η, ω η * deriv innerTheta η|⁻¹ * ∫ η, |ω η| with hK₁
  have hK₁0 : 0 ≤ K₁ :=
    mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (integral_nonneg fun _ => abs_nonneg _)
  set C_pin : ℝ := max (2 * K₁) 1 with hCpin_def
  have hCpin_pos : 0 < C_pin := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨38026, C_pin, max (max βZ βR) (max (max βH βC) (16 * M' ^ 2 + 2 * |innerC0|)),
    by norm_num, hCpin_pos, ?_⟩
  intro β hβ ν hν y a P w' ha Pr R hν0 𝓛 C hPE hPμ hPF HR
  have _ := hM0
  have hβZ : βZ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβR : βR ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβH : βH ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_right _ _))) hβ
  have hβC : βC ≤ β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_right _ _))) hβ
  have hβ16 : 16 * M' ^ 2 + 2 * |innerC0| ≤ β :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν hν
  obtain ⟨F, -⟩ := hR β hβR ν hν _ hy hy0
  obtain ⟨hco, -, -⟩ := hH β hβH ν hν
  obtain ⟨-, -, hpin_in0, hpin_ne, hpin_close, -⟩ := hC β hβC ν hν
  have ha50 : 50000 ≤ a := F.ha
  have ha1 : 1 ≤ a := by linarith
  have hP0 : 0 < P := F.Pb_pos
  have hP1 : 1 ≤ P := by linarith [F.hPb]
  have hβ0 : 0 < β := F.hβ
  have hPβ : β ≤ P := by
    have h1 := (abs_le.mp F.hPβ).1
    have h2 : β * 50000 ≤ β * a := mul_le_mul_of_nonneg_left ha50 hβ0.le
    linarith
  have hPM2 : 16 * M' ^ 2 + 2 * |innerC0| ≤ P := hβ16.trans hPβ
  have haP : a ≤ P := by
    have := F.a_le_half_Z; have := F.Pb_ge_Z; have := F.Z_ge; linarith
  -- profile bounds `≤ 73 P²`
  have hμ0 : 0 ≤ Pr.μ := by rw [hPμ]; exact F.hμ.1.le
  have hμb : Pr.μ ≤ 73 * P ^ 2 := by
    rw [hPμ]
    have h0 := hco 0 le_rfl
    have := exp_pos (asmW K K' β ν y 0)
    have := mul_pos (exp_pos (asmW K K' β ν y 0)) (F.fpos 0 le_rfl)
    linarith
  have hEb : ∀ x, Pr.E x ≤ 73 * P ^ 2 := by
    intro x; rw [hPE]
    have h0 := hco (max x 0) (le_max_right x 0)
    have := mul_pos (exp_pos (asmW K K' β ν y (max x 0))) (F.fpos (max x 0) (le_max_right x 0))
    show Real.exp (asmW K K' β ν y (max x 0)) ≤ 73 * P ^ 2
    linarith
  have hFb : ∀ x, Pr.F x ≤ 73 * P ^ 2 := by
    intro x; rw [hPF x]
    have h0 := hco (max x 0) (le_max_right x 0)
    have := exp_pos (asmW K K' β ν y (max x 0))
    show Real.exp (asmW K K' β ν y (max x 0)) * asmF K K' β ν y (max x 0) ≤ 73 * P ^ 2
    linarith
  have hSE : ∀ x, Real.sqrt (Pr.E x) ≤ 9 * P := by
    intro x
    calc Real.sqrt (Pr.E x) ≤ Real.sqrt (73 * P ^ 2) := Real.sqrt_le_sqrt (hEb x)
      _ = Real.sqrt 73 * P := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hP0.le]
      _ ≤ 9 * P := by
          apply mul_le_mul_of_nonneg_right _ hP0.le
          rw [show (9 : ℝ) = Real.sqrt (9 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
          exact Real.sqrt_le_sqrt (by norm_num)
  -- `coupledDataTight` bound `K ≤ 511 P²`
  have hCK : C.K ≤ 511 * P ^ 2 := coupledDataTight_K_le ha hν.1 hν.2 Pr hμ0 hμb hEb hFb
  have hlin : C.lin = 𝓛 := coupledDataTight_lin_eq ha hν.1 hν.2 Pr
  have HR' : IsResolventOn C.lin (nonEig C.lin) R := by rw [hlin]; exact HR
  -- pin denominator and strip geometry
  have hpin_denom_ne : R10.pinNormDenom ω P w' ≠ 0 := hpin_ne
  have hpin_denom_ge : 1 / 2 ≤ |R10.pinNormDenom ω P w'| := by
    have h1 := (abs_le.mp hpin_close).1
    have heq : R10.pinNormDenom ω P w' = pinRaw ω P (fun x => -(x * w' x) - 2) := rfl
    rw [heq]
    have hpos : 0 < pinRaw ω P (fun x => -(x * w' x) - 2) := by linarith
    rw [abs_of_pos hpos]; linarith
  have hCpin_le : |R10.pinNormDenom ω P w'|⁻¹ * |∫ η, ω η * deriv innerTheta η|⁻¹ *
      (∫ η, |ω η|) ≤ C_pin := by
    have hinv : |R10.pinNormDenom ω P w'|⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have h1 : |R10.pinNormDenom ω P w'|⁻¹ * |∫ η, ω η * deriv innerTheta η|⁻¹ *
        ∫ η, |ω η| = |R10.pinNormDenom ω P w'|⁻¹ * K₁ := by rw [hK₁]; ring
    rw [h1]
    exact (mul_le_mul_of_nonneg_right hinv hK₁0).trans (le_max_left (2 * K₁) 1)
  have hpin_pos : ∀ x, |innerC0 + P * (x - 1)| ≤ 1 → 0 < x := fun x hx => (hpin_in0 x hx).1
  have hpin_in : ∀ x, |innerC0 + P * (x - 1)| ≤ 1 → x ∈ R10.obsStrip P M' := fun x hx =>
    ⟨(hpin_in0 x hx).1.le, (hpin_in0 x hx).2⟩
  have hstrip2 : ∀ x ∈ R10.obsStrip P M', x ≤ 2 := by
    intro x hx
    obtain ⟨h1, h2⟩ := IM_sub_one_le hM'0 hPM2 hx.2
    linarith
  refine ⟨hpin_denom_ne, fun z harg hzR => ?_⟩
  -- `z ∈ C.U` and `38025 a² ≤ ‖z‖`
  have ha2P2 : a ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ ha.le haP 2
  have hR38 : 38025 * a ^ 2 ≤ ‖z‖ := by nlinarith
  have h10a : 10 * a < ‖z‖ := by nlinarith
  have h64K : 64 * C.K < ‖z‖ := by nlinarith
  have hzU : z ∈ C.U := C.mem_U_of_arg hδ0.le hδ1 harg h10a h64K
  have hzg : C.Good z := C.good_of_mem_U hzU
  -- resolvent identification and derivatives
  obtain ⟨hzne', hRz, hd1R, hd2R⟩ := resolvent_eq_on_U HR' hzU
  have hzne : z ∈ nonEig (coupledLin ha hν.1 hν.2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) := by
    change z ∈ nonEig 𝓛
    rw [← hlin]
    exact hzne'
  obtain ⟨-, -, hop⟩ := C.agmonv4_coupled_operator
  obtain ⟨hn0, hder1, hn1, hder2, hn2⟩ := hop z hzU
  have hfeq : R =ᶠ[𝓝 z] C.inv := Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨C.U, C.isOpen_U.mem_nhds hzU, fun w hw => (resolvent_eq_on_U HR' hw).2.1⟩
  have hder1R : HasDerivAt R (-(R z * R z)) z := by
    rw [hRz]; exact hder1.congr_of_eventuallyEq hfeq
  have hder2R : HasDerivAt (deriv R) ((2 : ℂ) • (R z * R z * R z)) z := by
    rw [hRz]; exact hder2.congr_of_eventuallyEq hfeq.deriv
  refine ⟨hzne, hRz, hd1R, hd2R, hder1R, hder2R,
    by rwa [hRz], by rwa [hd1R], by rw [hd2R, hder2.deriv]; exact hn2, ?_, ?_, ?_, ?_⟩
  · intro i x hx g
    rw [hRz]; exact C.ckernel_repr hzg i hx g
  · intro i k x s hx hs
    exact C.agmonv4_coupled_kernel hzU i k hx hs
  · intro i k x hx
    obtain ⟨r0, r1, r2⟩ := C.crow_weighted hzg i k hx
    obtain ⟨c0, c1, c2⟩ := C.ccol_weighted hzg i k hx
    exact ⟨r0, r1, r2, c0, c1, c2⟩
  · intro N hN g hg
    have hprep := coupled_prepared_deriv_bounds ha ha1 hν.1 hν.2 Pr hP1 hSE hω hωs
      hpin_pos hpin_in hstrip2 hCpin_le hzU hR38 hN hg
    simpa only [hRz, hd1R, hd2R] using hprep

end AgmonCoupledHeadline

end ThermoBlowup.Left
