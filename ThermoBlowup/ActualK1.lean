/-
Copyright (c) 2026. All rights reserved.

# Round 11 Track A, File 1: Strip Ambient Burning Coverage and Actual Dilation Kernel
(`driftkernelv4:multiplier`, `driftkernelv4:theorem`, `driftkernelv4:commutator`)

Proves the shared strip-wide ambient burning & ordinary resolvent package
(`family_strip_ambient_burning`) and lifts all three results of Section `driftkernelv4`
(paper lines 18890–19051) to unconditional constructed-family headline theorems (`hF : ColdFamily K K'`)
on the canonical named objects `Actual.lin`, `Actual.RQ`, `Actual.FD`, `Actual.HD`, `Actual.KD`:

1. **`driftkernelv4_multiplier_actual`** (Lemma `driftkernelv4:multiplier`):
   `Actual.FD` extends `Actual.RQ z ∘ dilPair` from `(ouDomain ha).prod (ouDomain ha)` to a bounded
   holomorphic operator on `{z | |z.re| < a / 64}`, obeys `‖FD z‖ ≤ N(a) P` (`R ≤ C_* P²`),
   `‖FD z‖ ≤ N(a)` (`R ≥ C_* P²`), `∂_z^j FD z = (-1)^j j! (RQ z)^j FD z`, and the corresponding
   `j`-th derivative bounds on `{|Re z| ≤ b a}` (`b = 1 / 1024`, `C_* = 7200`) for every `j : ℕ`.
2. **`driftkernelv4_theorem_actual`** (Theorem `driftkernelv4:theorem`):
   the canonical kernel `Actual.HD = invFourierCont (fun ω => -(deriv FD (ω * I)))` is Bochner
   integrable, continuous off `0`, satisfies `∫ e^{-iωt} HD(t) dt = -FD'(iω)`, and for every
   `0 < c < 1 / 1024` and every integer `q ≥ 1` obeys
   `∫ |t|^{q-1} e^{c a |t|} ‖HD t‖ dt ≤ N_q(a) P / a^q` and
   `∫ |t|^q e^{c a |t|} ‖KD t‖ dt ≤ N_q(a) P / a^q` for `Actual.KD(t) = HD(t) / t` off zero.
3. **`driftkernelv4_commutator_actual`** (Corollary `driftkernelv4:commutator`):
   for every `ε`-Lipschitz `b₀ : ℝ → ℝ` and strongly measurable `h : ℝ → X2Space a`, both the
   unweighted `L^∞` commutator bound and the exponentially weighted commutator bound hold for
   `Actual.KD` with bound `N(a) ε P / a`.
-/
import ThermoBlowup.ActualK0
import ThermoBlowup.FreeGraph
import ThermoBlowup.CentralAdj
import ThermoBlowup.Wave2_K1
import ThermoBlowup.SpecChain10
import ThermoBlowup.BurnRows4
import ThermoBlowup.BurnRows5
import ThermoBlowup.BurnRows5b
import ThermoBlowup.BurnRows6b
import ThermoBlowup.HighInverseFamily

open MeasureTheory Set Filter Topology Complex Metric Real
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup.Actual

open ThermoBlowup ThermoBlowup.SpecChain ThermoBlowup.BurnRows ThermoBlowup.R10
open ThermoBlowup.Wave2

/-! ### Section 1: Internal Admissible Pin Weight, Multiplier Bounds & Block Adjoints -/

section Helpers

/-- Internal concrete admissible pin weight `ω₀(η) = max 0 (1 - |η|)`. -/
def internalPinOmega (η : ℝ) : ℝ := max 0 (1 - |η|)

lemma internalPinOmega_continuous : Continuous internalPinOmega :=
  continuous_const.max (continuous_const.sub continuous_abs)

lemma internalPinOmega_support : ∀ η : ℝ, 1 ≤ |η| → internalPinOmega η = 0 := fun η hη =>
  max_eq_left (by linarith only [hη])

lemma internalPinOmega_integral_ne_zero :
    ∫ η : ℝ, internalPinOmega η * deriv innerTheta η ≠ 0 := by
  have hderiv : ∀ η : ℝ, deriv innerTheta η = fundY1 η := fun η => (hasDerivAt_innerTheta η).deriv
  have hY_nonpos : ∀ η : ℝ, fundY1 η ≤ 0 := fun η => neg_nonpos.mpr (Real.sqrt_nonneg _)
  have hY_half : ∀ η : ℝ, η ≤ 0 → fundY1 η ≤ -(1 / 2 : ℝ) := fun η hη => by
    have hθ1 : 1 ≤ innerTheta η := by
      have := innerTheta_strictAnti.antitone hη
      rwa [innerTheta_zero] at this
    have hF1 : innerF 1 ≤ innerF (innerTheta η) :=
      innerF_monotoneOn (by norm_num : (0 : ℝ) ≤ 1) (innerTheta_pos η).le hθ1
    have hF_lo : (1 / 4 : ℝ) ≤ innerF 1 := by
      unfold innerF
      have he1 : (8 / 3 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith only [this]
      have hinv : Real.exp (-1) ≤ 3 / 8 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith only [he1]
      linarith only [hinv]
    have hsq : (1 / 2 : ℝ) ≤ Real.sqrt (innerF (innerTheta η)) := by
      calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (innerF (innerTheta η)) := Real.sqrt_le_sqrt (by linarith only [hF1, hF_lo])
    unfold fundY1; linarith only [hsq]
  have hθ_cont : Continuous innerTheta :=
    continuous_iff_continuousAt.mpr fun η => (hasDerivAt_innerTheta η).continuousAt
  have hY_cont : Continuous fundY1 :=
    (Real.continuous_sqrt.comp (continuous_innerF.comp hθ_cont)).neg
  have hf_cont : Continuous (fun η => internalPinOmega η * deriv innerTheta η) := by
    have heq : (fun η => internalPinOmega η * deriv innerTheta η) =
        fun η => internalPinOmega η * fundY1 η := funext fun η => by rw [hderiv η]
    rw [heq]; exact internalPinOmega_continuous.mul hY_cont
  have hsupp : Function.support (fun η => internalPinOmega η * deriv innerTheta η) ⊆ Icc (-1 : ℝ) 1 := by
    intro η hη
    by_contra hnot
    have habs : 1 ≤ |η| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with h1 | h2
      · rw [abs_of_neg (by linarith only [h1])]; linarith only [h1]
      · rw [abs_of_pos (by linarith only [h2])]; linarith only [h2]
    exact hη (by dsimp only; rw [internalPinOmega_support η habs, zero_mul])
  have hint : Integrable (fun η => internalPinOmega η * deriv innerTheta η) volume :=
    hf_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp)
  have hneg_nn : ∀ η : ℝ, 0 ≤ -(internalPinOmega η * deriv innerTheta η) := fun η => by
    rw [hderiv η, neg_nonneg]
    exact mul_nonpos_of_nonneg_of_nonpos (le_max_left _ _) (hY_nonpos η)
  have hset_le : ∫ η in Icc (-(1 / 2 : ℝ)) 0, -(internalPinOmega η * deriv innerTheta η) ≤
      ∫ η : ℝ, -(internalPinOmega η * deriv innerTheta η) :=
    setIntegral_le_integral hint.neg (Eventually.of_forall hneg_nn)
  have hconst_le : ∫ η in Icc (-(1 / 2 : ℝ)) 0, (1 / 4 : ℝ) ≤
      ∫ η in Icc (-(1 / 2 : ℝ)) 0, -(internalPinOmega η * deriv innerTheta η) := by
    refine setIntegral_mono_on (integrableOn_const (by simp))
      hint.neg.integrableOn measurableSet_Icc fun η hη => ?_
    rw [hderiv η]
    have hω : 1 / 2 ≤ internalPinOmega η := by
      have habs : |η| ≤ 1 / 2 := abs_le.mpr ⟨hη.1, by linarith only [hη.2]⟩
      exact le_trans (by linarith only [habs]) (le_max_right 0 (1 - |η|))
    have hY : 1 / 2 ≤ -fundY1 η := by linarith only [hY_half η hη.2]
    have hmul : (1 / 4 : ℝ) ≤ internalPinOmega η * (-fundY1 η) := by nlinarith only [hω, hY]
    linarith only [hmul]
  have hval : ∫ _ in Icc (-(1 / 2 : ℝ)) 0, (1 / 4 : ℝ) = 1 / 8 := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  intro h0
  have hneg_zero : ∫ η : ℝ, -(internalPinOmega η * deriv innerTheta η) = 0 := by
    rw [integral_neg, h0, neg_zero]
  linarith only [hval, hconst_le, hset_le, hneg_zero]

/-- Any real-valued `Mult` acts symmetrically on `Lp ℂ 2 μ`. -/
lemma mult_inner_symm {μ : Measure ℝ} (M : Mult) (u v : Lp ℂ 2 μ) :
    inner ℂ ((M.op : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) u) v =
      inner ℂ u ((M.op : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) v) := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [M.op_ae (μ := μ) u, M.op_ae (μ := μ) v] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

/-- Equality of `R10.burnSource` for two `CoupledProfile`s with the same `E`. -/
lemma burnSource_congr_E {a ν : ℝ} {P₁ P₂ : CoupledProfile} (hE : P₁.E = P₂.E) :
    (R10.burnSource (a := a) ν P₁ : XSpace a →L[ℂ] X2Space a) =
      R10.burnSource (a := a) ν P₂ := by
  refine ContinuousLinearMap.ext fun h => ?_
  unfold R10.burnSource
  have hSE := prof_SE_eq (a := a) hE
  simp only [ContinuousLinearMap.prod_apply, neg_apply, smul_apply, hSE]

/-- Tight operator-norm bound for a `Mult` from a sharper pointwise bound `|M.f x| ≤ c`. -/
lemma norm_mult_op_le_of_bound {μ : Measure ℝ} (M : Mult) {c : ℝ} (hc : 0 ≤ c)
    (hbd : ∀ x, |M.f x| ≤ c) :
    ‖(M.op : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)‖ ≤ c := by
  let M' : Mult := ⟨M.f, M.meas, c, hc, hbd⟩
  have heq : (M.op : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) = M'.op := by
    refine ContinuousLinearMap.ext fun u => Lp.ext ?_
    filter_upwards [M.op_ae (μ := μ) u, M'.op_ae (μ := μ) u] with x h1 h2
    rw [h1, h2]
  rw [heq]
  exact M'.norm_op_le

/-- From `DirectHyp` at `mZero`, obtain tight operator-norm bounds on `SE`, `burnOp`, `SF`, and `μ`. -/
lemma directHyp_mult_bounds {K K' : ℝ → ℝ → ℝ} {ν β Pd Cq : ℝ}
    {Pr : CoupledProfile}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hCq : 0 ≤ Cq)
    (hH : DirectHyp (famA K K' ν β) ν (Actual.famMu K K' ν β) Pd innerC0 Cq
      (profE K K' β ν (mZero K K' β ν))
      (fun x => profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0))
      (asmF K K' β ν (mZero K K' β ν)) (asmF' K K' β ν (mZero K K' β ν)))
    (hPE : Pr.E = profE K K' β ν (mZero K K' β ν))
    (hPF : ∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
      asmF K K' β ν (mZero K K' β ν) (max x 0))
    (hPμ : Pr.μ = Actual.famMu K K' ν β) :
    let a := famA K K' ν β
    let P := famP K K' ν β
    let hν0 : 0 < ν := by linarith
    0 < Pd ∧
    Pd ≤ 120 * a ^ 2 * P ∧
    0 ≤ Pr.μ ∧ Pr.μ ≤ 10 ^ 5 * a ^ 6 ∧
    ‖(Pr.SE.op : XSpace a →L[ℂ] XSpace a)‖ ≤ Pd ∧
    ‖(R10.burnSource (a := a) ν Pr : XSpace a →L[ℂ] X2Space a)‖ ≤ 2 * Pd ∧
    ∃ SF : Mult,
      SF.K = 100 * (1 + Cq) * (a + 1) ^ 7 * Pd ∧
      (∀ u : XSpace a, (Pr.Bm.op : XSpace a →L[ℂ] XSpace a) u = -(SF.op (Pr.SE.op u))) ∧
      (∀ u : XSpace a, ((Pr.Rm hν0).op : XSpace a →L[ℂ] XSpace a) u =
        ((ν⁻¹ : ℝ) : ℂ) • SF.op (Pr.SE.op u)) := by
  intro a P hν0
  have hPd_big := P_large hH.ha hH.hPa.1
  have hPd0 : 0 < Pd := by linarith
  obtain ⟨hPd_le, hμ0, -, hμ_le⟩ := hH.scale_facts
  have hE_pos : ∀ x : ℝ, 0 < Pr.E x := fun x => by
    rw [hPE]; unfold profE; exact Real.exp_pos _
  have hE_le : ∀ x : ℝ, Pr.E x ≤ Pd ^ 2 := fun x => by
    rw [hPE]
    have hx0 : 0 ≤ max x 0 := le_max_right x 0
    have h1 := (hH.hE (max x 0) hx0).2
    have hEq : profE K K' β ν (mZero K K' β ν) x = profE K K' β ν (mZero K K' β ν) (max x 0) := by
      unfold profE; rw [max_eq_left hx0]
    rw [hEq]
    have hν2_le : ν * Pd ^ 2 / 2 ≤ Pd ^ 2 := by
      have := mul_le_mul_of_nonneg_right hν2.le (sq_nonneg Pd)
      nlinarith [sq_nonneg Pd]
    linarith
  have hSE_bd : ‖(Pr.SE.op : XSpace a →L[ℂ] XSpace a)‖ ≤ Pd := by
    refine norm_mult_op_le_of_bound Pr.SE hPd0.le fun x => ?_
    change |Real.sqrt (Pr.E x)| ≤ Pd
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_left hPd0.le]
    exact hE_le x
  have hburn_bd : ‖(R10.burnSource (a := a) ν Pr : XSpace a →L[ℂ] X2Space a)‖ ≤ 2 * Pd := by
    have hνinv : |ν⁻¹| ≤ 2 := by
      rw [abs_of_pos (inv_pos.mpr hν0), inv_le_comm₀ hν0 (by norm_num)]
      linarith
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
    rw [Prod.norm_def]
    have h1 : ‖(Pr.SE.op : XSpace a →L[ℂ] XSpace a) h‖ ≤ Pd * ‖h‖ :=
      ((Pr.SE.op : XSpace a →L[ℂ] XSpace a).le_opNorm h).trans
        (mul_le_mul_of_nonneg_right hSE_bd (norm_nonneg h))
    refine max_le ?_ ?_
    · show ‖-(Pr.SE.op h)‖ ≤ 2 * Pd * ‖h‖
      rw [norm_neg]; linarith [mul_nonneg hPd0.le (norm_nonneg h)]
    · show ‖(ν : ℂ)⁻¹ • (Pr.SE.op h)‖ ≤ 2 * Pd * ‖h‖
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, ← abs_inv]
      calc |ν⁻¹| * ‖(Pr.SE.op : XSpace a →L[ℂ] XSpace a) h‖
          ≤ 2 * (Pd * ‖h‖) := mul_le_mul hνinv h1 (norm_nonneg _) (by norm_num)
        _ = 2 * Pd * ‖h‖ := by ring
  let cF : ℝ := 100 * (1 + Cq) * (a + 1) ^ 7 * Pd
  have ha0 : 0 < a := by linarith [hH.ha]
  have hcF0 : 0 ≤ cF := by dsimp only [cF]; positivity
  have hSF_bd : ∀ x : ℝ, |Pr.F x / Real.sqrt (Pr.E x)| ≤ cF := fun x => by
    have hx0 : 0 ≤ max x 0 := le_max_right x 0
    have hEq : profE K K' β ν (mZero K K' β ν) x = profE K K' β ν (mZero K K' β ν) (max x 0) := by
      unfold profE; rw [max_eq_left hx0]
    have hEf2 := hH.Ef2_le hCq hx0
    have hsq_pos : 0 < Real.sqrt (Pr.E x) := Real.sqrt_pos.mpr (hE_pos x)
    have hsq_eq : (Pr.F x / Real.sqrt (Pr.E x)) ^ 2 =
        profE K K' β ν (mZero K K' β ν) (max x 0) *
          (asmF K K' β ν (mZero K K' β ν) (max x 0)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (hE_pos x).le, hPF x, hPE, hEq]
      have hp : profE K K' β ν (mZero K K' β ν) (max x 0) ≠ 0 := by
        rw [← hEq, ← hPE]; exact (hE_pos x).ne'
      field_simp [hp]
    have hsq_le : (Pr.F x / Real.sqrt (Pr.E x)) ^ 2 ≤ cF ^ 2 := by
      rw [hsq_eq]
      calc _ ≤ 10 ^ 4 * (1 + Cq) ^ 2 * (a + 1) ^ 14 * Pd ^ 2 := hEf2
        _ = cF ^ 2 := by dsimp only [cF]; ring
    rw [← sq_abs] at hsq_le
    exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) hcF0 hsq_le
  let SF : Mult := ⟨fun x => Pr.F x / Real.sqrt (Pr.E x),
    Pr.hF.div (Real.continuous_sqrt.measurable.comp Pr.hE), cF, hcF0, hSF_bd⟩
  have hSF_prod : ∀ x : ℝ, SF.f x * Pr.SE.f x = Pr.F x := fun x => by
    change Pr.F x / Real.sqrt (Pr.E x) * Real.sqrt (Pr.E x) = Pr.F x
    exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hE_pos x)).ne'
  refine ⟨hPd0, hPd_le, hPμ ▸ hμ0, hPμ ▸ hμ_le, hSE_bd, hburn_bd, SF, rfl, ?_, ?_⟩
  · intro u
    apply Lp.ext
    filter_upwards [Pr.Bm.op_ae (μ := ouMeasure a) u,
      SF.op_ae (μ := ouMeasure a) (Pr.SE.op u), Pr.SE.op_ae (μ := ouMeasure a) u,
      Lp.coeFn_neg (SF.op (Pr.SE.op u))] with x h1 h2 h3 h4
    rw [h1, h4, Pi.neg_apply, h2, h3]
    change (-(Pr.F x) : ℂ) * u x = -((SF.f x : ℂ) * ((Pr.SE.f x : ℂ) * u x))
    rw [← mul_assoc, ← Complex.ofReal_mul, hSF_prod x]
    ring
  · intro u
    apply Lp.ext
    filter_upwards [(Pr.Rm hν0).op_ae (μ := ouMeasure a) u,
      SF.op_ae (μ := ouMeasure a) (Pr.SE.op u), Pr.SE.op_ae (μ := ouMeasure a) u,
      Lp.coeFn_smul (((ν⁻¹ : ℝ) : ℂ)) (SF.op (Pr.SE.op u))] with x h1 h2 h3 h4
    rw [h1, h4, Pi.smul_apply, h2, h3, smul_eq_mul]
    change ((ν⁻¹ * Pr.F x : ℝ) : ℂ) * u x = ((ν⁻¹ : ℝ) : ℂ) * ((SF.f x : ℂ) * ((Pr.SE.f x : ℂ) * u x))
    rw [← mul_assoc (SF.f x : ℂ), ← Complex.ofReal_mul, hSF_prod x, Complex.ofReal_mul]
    ring

/-- Extract the 4 scalar blocks of an operator on `X2Space a = XSpace a × XSpace a` and build its
componentwise Hilbert adjoint `T†` satisfying `⟨T u, h⟩ = ⟨u, T† h⟩` and `‖T†‖ ≤ 2 ‖T‖`. -/
noncomputable def prodAdjoint {a : ℝ} (T : X2Space a →L[ℂ] X2Space a) :
    X2Space a →L[ℂ] X2Space a :=
  let fst := ContinuousLinearMap.fst ℂ (XSpace a) (XSpace a)
  let snd := ContinuousLinearMap.snd ℂ (XSpace a) (XSpace a)
  let inl := ContinuousLinearMap.inl ℂ (XSpace a) (XSpace a)
  let inr := ContinuousLinearMap.inr ℂ (XSpace a) (XSpace a)
  let T11 : XSpace a →L[ℂ] XSpace a := (fst.comp T).comp inl
  let T12 : XSpace a →L[ℂ] XSpace a := (fst.comp T).comp inr
  let T21 : XSpace a →L[ℂ] XSpace a := (snd.comp T).comp inl
  let T22 : XSpace a →L[ℂ] XSpace a := (snd.comp T).comp inr
  ((ContinuousLinearMap.adjoint T11).comp fst + (ContinuousLinearMap.adjoint T21).comp snd).prod
    ((ContinuousLinearMap.adjoint T12).comp fst + (ContinuousLinearMap.adjoint T22).comp snd)

lemma prodAdjoint_inner {a : ℝ} (T : X2Space a →L[ℂ] X2Space a) (u h : X2Space a) :
    inner ℂ u.1 (prodAdjoint T h).1 + inner ℂ u.2 (prodAdjoint T h).2 =
      inner ℂ (T u).1 h.1 + inner ℂ (T u).2 h.2 := by
  unfold prodAdjoint
  simp only [ContinuousLinearMap.prod_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', inner_add_right,
    ContinuousLinearMap.adjoint_inner_right]
  have hu : u = (u.1, 0) + (0, u.2) := by ext <;> simp
  have hT : T u = T (u.1, 0) + T (0, u.2) := by conv_lhs => rw [hu]; exact map_add T _ _
  rw [hT, Prod.fst_add, Prod.snd_add, inner_add_left, inner_add_left]
  change inner ℂ (T (u.1, 0)).1 h.1 + inner ℂ (T (u.1, 0)).2 h.2 +
      (inner ℂ (T (0, u.2)).1 h.1 + inner ℂ (T (0, u.2)).2 h.2) = _
  ring

lemma norm_prodAdjoint_le {a : ℝ} (T : X2Space a →L[ℂ] X2Space a) :
    ‖prodAdjoint T‖ ≤ 2 * ‖T‖ := by
  let fst := ContinuousLinearMap.fst ℂ (XSpace a) (XSpace a)
  let snd := ContinuousLinearMap.snd ℂ (XSpace a) (XSpace a)
  let inl := ContinuousLinearMap.inl ℂ (XSpace a) (XSpace a)
  let inr := ContinuousLinearMap.inr ℂ (XSpace a) (XSpace a)
  let T11 : XSpace a →L[ℂ] XSpace a := (fst.comp T).comp inl
  let T12 : XSpace a →L[ℂ] XSpace a := (fst.comp T).comp inr
  let T21 : XSpace a →L[ℂ] XSpace a := (snd.comp T).comp inl
  let T22 : XSpace a →L[ℂ] XSpace a := (snd.comp T).comp inr
  have hblk : ∀ (p : X2Space a →L[ℂ] XSpace a) (i : XSpace a →L[ℂ] X2Space a),
      ‖p‖ ≤ 1 → ‖i‖ ≤ 1 →
      ‖ContinuousLinearMap.adjoint ((p.comp T).comp i)‖ ≤ ‖T‖ := fun p i hp hi => by
    rw [ContinuousLinearMap.adjoint.norm_map]
    calc ‖(p.comp T).comp i‖ ≤ ‖p.comp T‖ * ‖i‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖p‖ * ‖T‖) * ‖i‖ := mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _)
          (norm_nonneg _)
      _ ≤ (1 * ‖T‖) * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hp (norm_nonneg _)) hi
          (norm_nonneg _) (by positivity)
      _ = ‖T‖ := by ring
  have hfst : ‖fst‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    simpa [fst] using norm_fst_le x
  have hsnd : ‖snd‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    simpa [snd] using norm_snd_le x
  have hinl : ‖inl‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    simp [inl, Prod.norm_def]
  have hinr : ‖inr‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    simp [inr, Prod.norm_def]
  have h11 : ‖ContinuousLinearMap.adjoint T11‖ ≤ ‖T‖ := hblk fst inl hfst hinl
  have h12 : ‖ContinuousLinearMap.adjoint T12‖ ≤ ‖T‖ := hblk fst inr hfst hinr
  have h21 : ‖ContinuousLinearMap.adjoint T21‖ ≤ ‖T‖ := hblk snd inl hsnd hinl
  have h22 : ‖ContinuousLinearMap.adjoint T22‖ ≤ ‖T‖ := hblk snd inr hsnd hinr
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  have hdef : prodAdjoint T h =
      (ContinuousLinearMap.adjoint T11 h.1 + ContinuousLinearMap.adjoint T21 h.2,
       ContinuousLinearMap.adjoint T12 h.1 + ContinuousLinearMap.adjoint T22 h.2) := rfl
  rw [hdef, Prod.norm_def]
  refine max_le ?_ ?_
  · have ha1 := ((ContinuousLinearMap.adjoint T11).le_opNorm h.1).trans
      (mul_le_mul h11 (norm_fst_le h) (norm_nonneg _) (norm_nonneg _))
    have ha2 := ((ContinuousLinearMap.adjoint T21).le_opNorm h.2).trans
      (mul_le_mul h21 (norm_snd_le h) (norm_nonneg _) (norm_nonneg _))
    exact (norm_add_le _ _).trans (by linarith)
  · have ha1 := ((ContinuousLinearMap.adjoint T12).le_opNorm h.1).trans
      (mul_le_mul h12 (norm_fst_le h) (norm_nonneg _) (norm_nonneg _))
    have ha2 := ((ContinuousLinearMap.adjoint T22).le_opNorm h.2).trans
      (mul_le_mul h22 (norm_snd_le h) (norm_nonneg _) (norm_nonneg _))
    exact (norm_add_le _ _).trans (by linarith)

end Helpers

/-! ### Section 2: Adjoint Graph Estimate and Exact Construction of `Actual.FD` -/

section AdjointGraphAndFD

/-- On `U_strip = {z | |z.re| < a / 64}`, the reduced resolvent `Actual.RQ` satisfies:
1. `RQ z (z • u - 𝓛 u) = QCen u` for all `u ∈ (ouDomain ha).prod (ouDomain ha)`,
2. `RQ z - RQ w = -(z - w) • (RQ z * RQ w)` for all `z, w ∈ U_strip`,
3. `HasDerivAt RQ (-(RQ z * RQ z)) z` for all `z ∈ U_strip`. -/
theorem RQ_strip_identities {K K' : ℝ → ℝ → ℝ} {ν β : ℝ}
    (ha : 0 < famA K K' ν β) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hSph : sphere (0 : ℂ) (famA K K' ν β / 32) ⊆ nonEig (lin K K' ν β ha hν1 hν2))
    (hU_out : ∀ z : ℂ, |z.re| < famA K K' ν β / 64 → famA K K' ν β / 32 ≤ ‖z‖ →
      z ∈ nonEig (lin K K' ν β ha hν1 hν2)) :
    let a := famA K K' ν β
    let 𝓛 := lin K K' ν β ha hν1 hν2
    let U_strip : Set ℂ := {z : ℂ | |z.re| < a / 64}
    DifferentiableOn ℂ (RQ K K' ν β) U_strip ∧
    (∀ z ∈ U_strip, HasDerivAt (RQ K K' ν β) (-(RQ K K' ν β z * RQ K K' ν β z)) z) ∧
    (∀ z ∈ U_strip, ∀ w ∈ U_strip,
      RQ K K' ν β z - RQ K K' ν β w = -(z - w) • (RQ K K' ν β z * RQ K K' ν β w)) ∧
    (∀ z ∈ U_strip, ∀ u : (ouDomain ha).prod (ouDomain ha),
      RQ K K' ν β z (z • (u : X2Space a) - 𝓛 u) = QCen K K' ν β (u : X2Space a)) := by
  intro a 𝓛 U_strip
  obtain ⟨HR, hRd, hOpen, hCpt, -⟩ := res_spec K K' ν β ha hν1 hν2
  have hr0 : 0 < a / 32 := by positivity
  have hRc : ContinuousOn (res K K' ν β) (sphere (0 : ℂ) (a / 32)) := hRd.continuousOn.mono hSph
  obtain ⟨hP_idem0, -, hP_comm0, hP_mem0, hP_L0, -, -⟩ := riesz_package HR hOpen hRd hCpt hr0 hSph
  have hP_idem : PiCen K K' ν β * PiCen K K' ν β = PiCen K K' ν β := hP_idem0
  have hP_comm : ∀ z ∈ nonEig 𝓛, PiCen K K' ν β * res K K' ν β z = res K K' ν β z * PiCen K K' ν β :=
    hP_comm0
  have hP_mem : ∀ g : X2Space a, PiCen K K' ν β g ∈ (ouDomain ha).prod (ouDomain ha) := hP_mem0
  have hP_L : ∀ u : (ouDomain ha).prod (ouDomain ha),
      ∃ h : PiCen K K' ν β (u : X2Space a) ∈ (ouDomain ha).prod (ouDomain ha),
        𝓛 ⟨PiCen K K' ν β (u : X2Space a), h⟩ = PiCen K K' ν β (𝓛 u) := hP_L0
  have hQ_idem : QCen K K' ν β * QCen K K' ν β = QCen K K' ν β := by
    change (1 - PiCen K K' ν β) * (1 - PiCen K K' ν β) = 1 - PiCen K K' ν β
    rw [mul_sub, mul_one, sub_mul, one_mul, hP_idem]; abel
  have hQ_comm : ∀ z ∈ nonEig 𝓛, res K K' ν β z * QCen K K' ν β = QCen K K' ν β * res K K' ν β z :=
    fun z hz => by
      change res K K' ν β z * (1 - PiCen K K' ν β) = (1 - PiCen K K' ν β) * res K K' ν β z
      rw [mul_sub, sub_mul, mul_one, one_mul, hP_comm z hz]
  have hU_strip_open : IsOpen U_strip := SpecChain.isOpen_vstrip (a / 64)
  have hU_strip_prec : IsPreconnected U_strip := SpecChain.isPreconnected_vstrip (a / 64)
  have hRQ_eq_nonEig : ∀ z ∈ nonEig 𝓛, RQ K K' ν β z = res K K' ν β z * QCen K K' ν β :=
    fun z hz => SpecChain.reducedRes_eq_mul_Q HR hr0 hSph hRc hz
  let U_big : Set ℂ := {z : ℂ | |z.re| < a / 64 ∧ a / 32 < ‖z‖}
  have hU_big_open : IsOpen U_big :=
    hU_strip_open.inter (isOpen_lt continuous_const continuous_norm)
  have hU_big_nonEig : ∀ z ∈ U_big, z ∈ nonEig 𝓛 := fun z hz => hU_out z hz.1 hz.2.le
  have hRQ_diff : DifferentiableOn ℂ (RQ K K' ν β) U_strip := by
    intro z hz
    by_cases hlt : ‖z‖ < a / 32
    · have hev : RQ K K' ν β =ᶠ[𝓝 z] cauchyRes (res K K' ν β) 0 (a / 32) := by
        filter_upwards [(isOpen_ball (x := (0 : ℂ)) (ε := a / 32)).mem_nhds
          (by simpa [mem_ball, dist_eq_norm] using hlt)] with w hw
        have hwn : ‖w‖ < famA K K' ν β / 32 := by simpa [mem_ball, dist_eq_norm] using hw
        show SpecChain.reducedRes (res K K' ν β) (famA K K' ν β / 32) w = _
        rw [SpecChain.reducedRes, ite_eq_left hwn]
      have hns : z ∉ sphere (0 : ℂ) (a / 32) := by
        simp only [mem_sphere, dist_zero_right]; linarith
      exact ((differentiableAt_cauchyRes hr0.le hRc hns).congr_of_eventuallyEq hev).differentiableWithinAt
    · push Not at hlt
      have hz_non : z ∈ nonEig 𝓛 := hU_out z hz hlt
      have hev : RQ K K' ν β =ᶠ[𝓝 z] fun w => res K K' ν β w * QCen K K' ν β := by
        filter_upwards [hOpen.mem_nhds hz_non] with w hw
        exact hRQ_eq_nonEig w hw
      have hd : DifferentiableAt ℂ (fun w => res K K' ν β w * QCen K K' ν β) z :=
        (hRd.differentiableAt (hOpen.mem_nhds hz_non)).mul_const (QCen K K' ν β)
      exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt
  -- Base point `z_pt = (a / 16) * I ∈ U_big ⊆ U_strip ∩ nonEig 𝓛`
  let z_pt : ℂ := ((a / 16 : ℝ) : ℂ) * I
  have hz_pt_big : z_pt ∈ U_big := by
    refine ⟨?_, ?_⟩
    · simp [z_pt]; positivity
    · simp only [z_pt, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < a / 16), Complex.norm_I, mul_one]
      linarith
  have hz_pt_strip : z_pt ∈ U_strip := hz_pt_big.1
  -- (3) Reduced resolvent identity on `U_strip` by analytic continuation (first fix `w ∈ U_big`, then all `w`)
  have hres_big : ∀ z ∈ U_big, ∀ w ∈ U_big,
      RQ K K' ν β z - RQ K K' ν β w = -(z - w) • (RQ K K' ν β z * RQ K K' ν β w) := by
    intro z hz w hw
    have hzL := hU_big_nonEig z hz
    have hwL := hU_big_nonEig w hw
    rw [hRQ_eq_nonEig z hzL, hRQ_eq_nonEig w hwL, ← sub_mul, HR.identity hzL hwL, smul_mul_assoc]
    have hmul : (res K K' ν β z * res K K' ν β w) * QCen K K' ν β =
        (res K K' ν β z * QCen K K' ν β) * (res K K' ν β w * QCen K K' ν β) := by
      calc (res K K' ν β z * res K K' ν β w) * QCen K K' ν β
          = res K K' ν β z * res K K' ν β w * (QCen K K' ν β * QCen K K' ν β) := by rw [hQ_idem]
        _ = res K K' ν β z * (res K K' ν β w * QCen K K' ν β) * QCen K K' ν β := by
            simp only [mul_assoc]
        _ = res K K' ν β z * (QCen K K' ν β * res K K' ν β w) * QCen K K' ν β := by
            rw [hQ_comm w hwL]
        _ = (res K K' ν β z * QCen K K' ν β) * (res K K' ν β w * QCen K K' ν β) := by
            simp only [mul_assoc]
    rw [hmul, neg_sub]
  have hres_z_all_w_big : ∀ w ∈ U_big, ∀ z ∈ U_strip,
      RQ K K' ν β z - RQ K K' ν β w = -(z - w) • (RQ K K' ν β z * RQ K K' ν β w) := by
    intro w hw
    have han1 : AnalyticOnNhd ℂ (fun z => RQ K K' ν β z - RQ K K' ν β w) U_strip :=
      (hRQ_diff.sub (differentiableOn_const _)).analyticOnNhd hU_strip_open
    have han2 : AnalyticOnNhd ℂ (fun z => -(z - w) • (RQ K K' ν β z * RQ K K' ν β w)) U_strip :=
      (((differentiableOn_id.sub (differentiableOn_const w)).neg).smul
        (hRQ_diff.mul (differentiableOn_const _))).analyticOnNhd hU_strip_open
    have hev : (fun z => RQ K K' ν β z - RQ K K' ν β w) =ᶠ[𝓝 z_pt]
        fun z => -(z - w) • (RQ K K' ν β z * RQ K K' ν β w) := by
      filter_upwards [hU_big_open.mem_nhds hz_pt_big] with z hz
      exact hres_big z hz w hw
    exact han1.eqOn_of_preconnected_of_eventuallyEq han2 hU_strip_prec hz_pt_strip hev
  have hres_all : ∀ z ∈ U_strip, ∀ w ∈ U_strip,
      RQ K K' ν β z - RQ K K' ν β w = -(z - w) • (RQ K K' ν β z * RQ K K' ν β w) := by
    intro z hz
    have han1 : AnalyticOnNhd ℂ (fun w => RQ K K' ν β z - RQ K K' ν β w) U_strip :=
      ((differentiableOn_const _).sub hRQ_diff).analyticOnNhd hU_strip_open
    have han2 : AnalyticOnNhd ℂ (fun w => -(z - w) • (RQ K K' ν β z * RQ K K' ν β w)) U_strip :=
      ((((differentiableOn_const z).sub differentiableOn_id).neg).smul
        ((differentiableOn_const _).mul hRQ_diff)).analyticOnNhd hU_strip_open
    have hev : (fun w => RQ K K' ν β z - RQ K K' ν β w) =ᶠ[𝓝 z_pt]
        fun w => -(z - w) • (RQ K K' ν β z * RQ K K' ν β w) := by
      filter_upwards [hU_big_open.mem_nhds hz_pt_big] with w hw
      exact hres_z_all_w_big w hw z hz
    exact han1.eqOn_of_preconnected_of_eventuallyEq han2 hU_strip_prec hz_pt_strip hev
  -- (2) Derivative identity `HasDerivAt RQ (-(RQ z * RQ z)) z`
  have hRQ_hasDeriv : ∀ z ∈ U_strip,
      HasDerivAt (RQ K K' ν β) (-(RQ K K' ν β z * RQ K K' ν β z)) z := fun z hz =>
    Wave2.hasDerivAt_of_resolvent_id hU_strip_open hRQ_diff.continuousOn hres_all hz
  -- (4) Left inverse identity `RQ z (z • u - 𝓛 u) = QCen u` on `U_strip`
  have hleft_all : ∀ z ∈ U_strip, ∀ u : (ouDomain ha).prod (ouDomain ha),
      RQ K K' ν β z (z • (u : X2Space a) - 𝓛 u) = QCen K K' ν β (u : X2Space a) := by
    intro z hz u
    have hQu_mem : QCen K K' ν β (u : X2Space a) ∈ (ouDomain ha).prod (ouDomain ha) :=
      ((ouDomain ha).prod (ouDomain ha)).sub_mem u.2 (hP_mem u)
    have hQ_comm_L : QCen K K' ν β (𝓛 u) = 𝓛 ⟨QCen K K' ν β (u : X2Space a), hQu_mem⟩ := by
      obtain ⟨hPu, hPL⟩ := hP_L u
      have hsub : (⟨QCen K K' ν β (u : X2Space a), hQu_mem⟩ : (ouDomain ha).prod (ouDomain ha)) =
          u - ⟨PiCen K K' ν β (u : X2Space a), hPu⟩ := by
        apply Subtype.ext; rfl
      rw [hsub, map_sub, hPL]; rfl
    have hbig : ∀ w ∈ U_big,
        RQ K K' ν β w (w • (u : X2Space a) - 𝓛 u) = QCen K K' ν β (u : X2Space a) := by
      intro w hw
      have hwL := hU_big_nonEig w hw
      rw [hRQ_eq_nonEig w hwL]
      change res K K' ν β w (QCen K K' ν β (w • (u : X2Space a) - 𝓛 u)) = _
      rw [map_sub, map_smul, hQ_comm_L]
      exact HR.left w hwL ⟨QCen K K' ν β (u : X2Space a), hQu_mem⟩
    have han1 : AnalyticOnNhd ℂ (fun w => RQ K K' ν β w (w • (u : X2Space a) - 𝓛 u)) U_strip := by
      have hd1 : DifferentiableOn ℂ (fun w : ℂ => w • (u : X2Space a) - 𝓛 u) U_strip :=
        (differentiableOn_id.smul_const (u : X2Space a)).sub (differentiableOn_const _)
      have hd : DifferentiableOn ℂ (fun w => RQ K K' ν β w (w • (u : X2Space a) - 𝓛 u)) U_strip :=
        fun w hw => (hRQ_diff.differentiableAt (hU_strip_open.mem_nhds hw)).clm_apply
          (hd1.differentiableAt (hU_strip_open.mem_nhds hw)) |>.differentiableWithinAt
      exact hd.analyticOnNhd hU_strip_open
    have han2 : AnalyticOnNhd ℂ (fun _ => QCen K K' ν β (u : X2Space a)) U_strip :=
      analyticOnNhd_const
    have hev : (fun w => RQ K K' ν β w (w • (u : X2Space a) - 𝓛 u)) =ᶠ[𝓝 z_pt]
        fun _ => QCen K K' ν β (u : X2Space a) := by
      filter_upwards [hU_big_open.mem_nhds hz_pt_big] with w hw
      exact hbig w hw
    exact han1.eqOn_of_preconnected_of_eventuallyEq han2 hU_strip_prec hz_pt_strip hev hz
  exact ⟨hRQ_diff, hRQ_hasDeriv, hres_all, hleft_all⟩

set_option maxHeartbeats 800000 in
/-- **Adjoint graph bound and construction of `Actual.FD`** (`driftkernelv4:graph`):
at every `z ∈ U_strip = {|z.re| < a / 64}`, `Actual.FD K K' ν β z` extends `RQ z ∘ dilPair ha`
from `(ouDomain ha).prod (ouDomain ha)` to `X2Space a`, satisfies the derivative identity
`HasDerivAt FD (-(RQ z * FD z)) z`, and obeys
`‖FD z‖ ≤ (C_gr / a) * (‖QCen‖ + (a + ‖z‖) * ‖RQ z‖ + P * ‖(RQ z).comp burnOp‖)`
with `C_gr = 5 * 10^6 * (1 + Cq) * (a + 1) ^ 9`. -/
theorem FD_spec_and_graph_strip {K K' : ℝ → ℝ → ℝ} {ν β Pd Cq : ℝ}
    (ha : 0 < famA K K' ν β) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hCq : 0 ≤ Cq)
    (hH : DirectHyp (famA K K' ν β) ν (Actual.famMu K K' ν β) Pd innerC0 Cq
      (profE K K' β ν (mZero K K' β ν))
      (fun x => profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0))
      (asmF K K' β ν (mZero K K' β ν)) (asmF' K K' β ν (mZero K K' β ν)))
    (hPr_ex : ∃ Pr : CoupledProfile,
      Pr.E = profE K K' β ν (mZero K K' β ν) ∧
      Pr.μ = Actual.famMu K K' ν β ∧
      ∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
        asmF K K' β ν (mZero K K' β ν) (max x 0))
    (hSph : sphere (0 : ℂ) (famA K K' ν β / 32) ⊆ nonEig (lin K K' ν β ha hν1 hν2.le))
    (hU_out : ∀ z : ℂ, |z.re| < famA K K' ν β / 64 → famA K K' ν β / 32 ≤ ‖z‖ →
      z ∈ nonEig (lin K K' ν β ha hν1 hν2.le)) :
    let a := famA K K' ν β
    let P := famP K K' ν β
    let U_strip : Set ℂ := {z : ℂ | |z.re| < a / 64}
    (∀ z ∈ U_strip, ∀ u : (ouDomain ha).prod (ouDomain ha),
      FD K K' ν β z (u : X2Space a) = RQ K K' ν β z (dilPair ha u)) ∧
    (∀ z ∈ U_strip,
      HasDerivAt (FD K K' ν β) (-(RQ K K' ν β z * FD K K' ν β z)) z) ∧
    (∀ z ∈ U_strip,
      ‖FD K K' ν β z‖ ≤
        ((5 * 10 ^ 6 * (1 + Cq) * (a + 1) ^ 9) / a) *
          (‖QCen K K' ν β‖ + (a + ‖z‖) * ‖RQ K K' ν β z‖ +
            P * ‖(RQ K K' ν β z).comp (burnOp K K' ν β)‖)) := by
  intro a P U_strip
  have hν0 : 0 < ν := by linarith
  have ha1 : 1 ≤ a := by linarith [hH.ha]
  obtain ⟨hPE, hPμ, hPF⟩ := prof_spec hPr_ex
  set Pr := prof K K' ν β
  obtain ⟨hPd0, hPd_le, hμ0, hμ_le, hSE_bd, -, SF, hSF_K, hBm_eq, hRm_eq⟩ :=
    directHyp_mult_bounds hν1 hν2 hCq hH hPE hPF hPμ
  obtain ⟨hRQ_diff, hRQ_deriv, hRQ_res, hRQ_left⟩ :=
    RQ_strip_identities ha hν1 hν2.le hSph hU_out
  -- Step 1: pointwise existence + graph norm bound at any `z ∈ U_strip`
  have hpt : ∀ z ∈ U_strip,
      (∀ u : (ouDomain ha).prod (ouDomain ha),
        FD K K' ν β z (u : X2Space a) = RQ K K' ν β z (dilPair ha u)) ∧
      ‖FD K K' ν β z‖ ≤
        ((5 * 10 ^ 6 * (1 + Cq) * (a + 1) ^ 9) / a) *
          (‖QCen K K' ν β‖ + (a + ‖z‖) * ‖RQ K K' ν β z‖ +
            P * ‖(RQ K K' ν β z).comp (burnOp K K' ν β)‖) := by
    intro z hz
    set T : X2Space a →L[ℂ] X2Space a := RQ K K' ν β z
    set Q : X2Space a →L[ℂ] X2Space a := QCen K K' ν β
    set B : XSpace a →L[ℂ] X2Space a := T.comp (burnOp K K' ν β)
    let Tadj := prodAdjoint T
    let Qadj := prodAdjoint Q
    let fst := ContinuousLinearMap.fst ℂ (XSpace a) (XSpace a)
    let snd := ContinuousLinearMap.snd ℂ (XSpace a) (XSpace a)
    let B1 : XSpace a →L[ℂ] XSpace a := fst.comp B
    let B2 : XSpace a →L[ℂ] XSpace a := snd.comp B
    let gBurn : X2Space a →L[ℂ] XSpace a :=
      (ContinuousLinearMap.adjoint B1).comp fst + (ContinuousLinearMap.adjoint B2).comp snd
    -- Show `Pr.SE.op (-p₁ + ν⁻¹ p₂) = gBurn h` for `p = Tadj h`
    have hgBurn_eq : ∀ h : X2Space a,
        (Pr.SE.op : XSpace a →L[ℂ] XSpace a)
          (-(Tadj h).1 + ((ν⁻¹ : ℝ) : ℂ) • (Tadj h).2) = gBurn h := fun h => by
      apply ext_inner_left ℂ
      intro w
      rw [← mult_inner_symm Pr.SE w, inner_add_right, inner_neg_right, inner_smul_right]
      have h1 : inner ℂ (Pr.SE.op w) (Tadj h).1 = -inner ℂ (-(Pr.SE.op w)) (Tadj h).1 := by
        rw [inner_neg_left, neg_neg]
      have h2 : ((ν⁻¹ : ℝ) : ℂ) * inner ℂ (Pr.SE.op w) (Tadj h).2 =
          inner ℂ ((ν : ℂ)⁻¹ • Pr.SE.op w) (Tadj h).2 := by
        rw [inner_smul_left, ← Complex.ofReal_inv, Complex.conj_ofReal]
      have hLHS : -(inner ℂ (Pr.SE.op w) (Tadj h).1) +
          ((ν⁻¹ : ℝ) : ℂ) * inner ℂ (Pr.SE.op w) (Tadj h).2 =
          inner ℂ (burnOp K K' ν β w).1 (Tadj h).1 +
          inner ℂ (burnOp K K' ν β w).2 (Tadj h).2 := by
        rw [h1, neg_neg, h2]; rfl
      rw [hLHS, prodAdjoint_inner T (burnOp K K' ν β w) h]
      simp only [gBurn, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', inner_add_right,
        ContinuousLinearMap.adjoint_inner_right, B1, B2, B, fst, snd]
    have hgBurn_bd : ∀ h : X2Space a, ‖gBurn h‖ ≤ 2 * ‖B‖ * ‖h‖ := fun h => by
      have hB1 : ‖ContinuousLinearMap.adjoint B1‖ ≤ ‖B‖ := by
        rw [ContinuousLinearMap.adjoint.norm_map]
        exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun w =>
          (norm_fst_le (B w)).trans (B.le_opNorm w)
      have hB2 : ‖ContinuousLinearMap.adjoint B2‖ ≤ ‖B‖ := by
        rw [ContinuousLinearMap.adjoint.norm_map]
        exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun w =>
          (norm_snd_le (B w)).trans (B.le_opNorm w)
      have hdef : gBurn h = ContinuousLinearMap.adjoint B1 h.1 + ContinuousLinearMap.adjoint B2 h.2 := rfl
      rw [hdef]
      have ha1' := ((ContinuousLinearMap.adjoint B1).le_opNorm h.1).trans
        (mul_le_mul hB1 (norm_fst_le h) (norm_nonneg _) (norm_nonneg _))
      have ha2' := ((ContinuousLinearMap.adjoint B2).le_opNorm h.2).trans
        (mul_le_mul hB2 (norm_snd_le h) (norm_nonneg _) (norm_nonneg _))
      exact (norm_add_le _ _).trans (by linarith)
    -- Adjoint equations for `p₁ = (Tadj h).1` and `p₂ = (Tadj h).2`
    let f1 : X2Space a → XSpace a := fun h =>
      (conj z - (Pr.μ : ℂ)) • (Tadj h).1 - Pr.SE.op (gBurn h) - (Qadj h).1
    let f2 : X2Space a → XSpace a := fun h =>
      conj z • (Tadj h).2 - SF.op (gBurn h) - (Qadj h).2
    have hadj1 : ∀ (h : X2Space a) (u₁ : ouDomain ha),
        inner ℂ (freeOp ha hν1 hν2.le u₁) (Tadj h).1 = inner ℂ (u₁ : XSpace a) (f1 h) := by
      intro h u₁
      let u : (ouDomain ha).prod (ouDomain ha) :=
        ⟨((u₁ : XSpace a), 0), Submodule.mem_prod.mpr ⟨u₁.2, (ouDomain ha).zero_mem⟩⟩
      have hleft := hRQ_left z hz u
      have hpair : inner ℂ (z • (u : X2Space a) - lin K K' ν β ha hν1 hν2.le u).1 (Tadj h).1 +
          inner ℂ (z • (u : X2Space a) - lin K K' ν β ha hν1 hν2.le u).2 (Tadj h).2 =
          inner ℂ (u : X2Space a).1 (Qadj h).1 + inner ℂ (u : X2Space a).2 (Qadj h).2 := by
        rw [prodAdjoint_inner T, prodAdjoint_inner Q, hleft]
      have hL1 : (lin K K' ν β ha hν1 hν2.le u).1 =
          freeOp ha hν1 hν2.le u₁ + Pr.Vm.op (u₁ : XSpace a) := by
        show commonOp ha hν1 hν2.le Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u₁ + Pr.Bm.op 0 = _
        rw [map_zero, add_zero, commonOp, freeOp]
        rfl
      have hL2 : (lin K K' ν β ha hν1 hν2.le u).2 = (Pr.Cm hν0).op (u₁ : XSpace a) := by
        show ouGen ha ⟨0, (ouDomain ha).zero_mem⟩ +
            ((Pr.Cm hν0).op (u₁ : XSpace a) + (Pr.Rm hν0).op 0) = _
        have h0 : ouGen ha ⟨0, (ouDomain ha).zero_mem⟩ = 0 := by
          have hz0 : (0 : ℂ) • (⟨0, (ouDomain ha).zero_mem⟩ : ouDomain ha) =
              ⟨0, (ouDomain ha).zero_mem⟩ := Subtype.ext (zero_smul _ _)
          have := ouGen_smul ha (0 : ℂ) ⟨0, (ouDomain ha).zero_mem⟩
          rw [hz0, zero_smul] at this
          exact this
        rw [h0, map_zero, zero_add, add_zero]
      have hu1 : (u : X2Space a).1 = (u₁ : XSpace a) := rfl
      have hu2 : (u : X2Space a).2 = 0 := rfl
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, hu1, hu2, smul_zero,
        zero_sub, hL1, hL2, inner_zero_left, add_zero] at hpair
      rw [inner_sub_left, inner_add_left, inner_neg_left, inner_smul_left,
        mult_inner_symm Pr.Vm, mult_inner_symm (Pr.Cm hν0)] at hpair
      -- Express `Pr.Vm.op p₁ + (Pr.Cm hν0).op p₂` in terms of `μ p₁ + Pr.SE.op (gBurn h)`
      have hcomb : (Pr.Vm.op : XSpace a →L[ℂ] XSpace a) (Tadj h).1 +
          ((Pr.Cm hν0).op : XSpace a →L[ℂ] XSpace a) (Tadj h).2 =
          (Pr.μ : ℂ) • (Tadj h).1 + Pr.SE.op (gBurn h) := by
        rw [← hgBurn_eq h]
        apply Lp.ext
        filter_upwards [Lp.coeFn_add (Pr.Vm.op (Tadj h).1) ((Pr.Cm hν0).op (Tadj h).2),
          Pr.Vm.op_ae (μ := ouMeasure a) (Tadj h).1,
          (Pr.Cm hν0).op_ae (μ := ouMeasure a) (Tadj h).2,
          Lp.coeFn_add ((Pr.μ : ℂ) • (Tadj h).1)
            (Pr.SE.op (Pr.SE.op (-(Tadj h).1 + ((ν⁻¹ : ℝ) : ℂ) • (Tadj h).2))),
          Lp.coeFn_smul (Pr.μ : ℂ) (Tadj h).1,
          Pr.SE.op_ae (μ := ouMeasure a) (Pr.SE.op (-(Tadj h).1 + ((ν⁻¹ : ℝ) : ℂ) • (Tadj h).2)),
          Pr.SE.op_ae (μ := ouMeasure a) (-(Tadj h).1 + ((ν⁻¹ : ℝ) : ℂ) • (Tadj h).2),
          Lp.coeFn_add (-(Tadj h).1) (((ν⁻¹ : ℝ) : ℂ) • (Tadj h).2),
          Lp.coeFn_neg (Tadj h).1,
          Lp.coeFn_smul ((ν⁻¹ : ℝ) : ℂ) (Tadj h).2] with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
        rw [h1, Pi.add_apply, h2, h3, h4, Pi.add_apply, h5, Pi.smul_apply, h6, h7, h8,
          Pi.add_apply, h9, Pi.neg_apply, h10, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        change ((Pr.μ - Pr.E x : ℝ) : ℂ) * ((Tadj h).1 : ℝ → ℂ) x +
            ((ν⁻¹ * Pr.E x : ℝ) : ℂ) * ((Tadj h).2 : ℝ → ℂ) x =
            (Pr.μ : ℂ) * ((Tadj h).1 : ℝ → ℂ) x +
            (Real.sqrt (Pr.E x) : ℂ) * ((Real.sqrt (Pr.E x) : ℂ) *
              (-((Tadj h).1 : ℝ → ℂ) x + ((ν⁻¹ : ℝ) : ℂ) * ((Tadj h).2 : ℝ → ℂ) x))
        have hsqE : (Real.sqrt (Pr.E x) : ℂ) * (Real.sqrt (Pr.E x) : ℂ) = (Pr.E x : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Pr.hE0 x)]
        rw [← mul_assoc (Real.sqrt (Pr.E x) : ℂ), hsqE]
        push_cast; ring
      have hinner_comb : inner ℂ (u₁ : XSpace a) (Pr.Vm.op (Tadj h).1) +
          inner ℂ (u₁ : XSpace a) ((Pr.Cm hν0).op (Tadj h).2) =
          (Pr.μ : ℂ) * inner ℂ (u₁ : XSpace a) (Tadj h).1 +
          inner ℂ (u₁ : XSpace a) (Pr.SE.op (gBurn h)) := by
        rw [← inner_add_right, hcomb, inner_add_right, inner_smul_right]
      simp only [f1, inner_sub_right, inner_smul_right]
      linear_combination -hpair - hinner_comb
    have hadj2 : ∀ (h : X2Space a) (u₂ : ouDomain ha),
        inner ℂ (freeOp ha (by norm_num : (1 : ℝ) / 2 ≤ 1) le_rfl u₂) (Tadj h).2 =
          inner ℂ (u₂ : XSpace a) (f2 h) := by
      intro h u₂
      rw [freeOp_one]
      let u : (ouDomain ha).prod (ouDomain ha) :=
        ⟨(0, (u₂ : XSpace a)), Submodule.mem_prod.mpr ⟨(ouDomain ha).zero_mem, u₂.2⟩⟩
      have hleft := hRQ_left z hz u
      have hpair : inner ℂ (z • (u : X2Space a) - lin K K' ν β ha hν1 hν2.le u).1 (Tadj h).1 +
          inner ℂ (z • (u : X2Space a) - lin K K' ν β ha hν1 hν2.le u).2 (Tadj h).2 =
          inner ℂ (u : X2Space a).1 (Qadj h).1 + inner ℂ (u : X2Space a).2 (Qadj h).2 := by
        rw [prodAdjoint_inner T, prodAdjoint_inner Q, hleft]
      have hL1 : (lin K K' ν β ha hν1 hν2.le u).1 = Pr.Bm.op (u₂ : XSpace a) := by
        show commonOp ha hν1 hν2.le Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound ⟨0, (ouDomain ha).zero_mem⟩ +
            Pr.Bm.op (u₂ : XSpace a) = _
        have h0 : commonOp ha hν1 hν2.le Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound
            ⟨0, (ouDomain ha).zero_mem⟩ = 0 := by
          have hz0 : (0 : ℂ) • (⟨0, (ouDomain ha).zero_mem⟩ : ouDomain ha) =
              ⟨0, (ouDomain ha).zero_mem⟩ := Subtype.ext (zero_smul _ _)
          have := commonOp_smul ha hν1 hν2.le Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound (0 : ℂ)
            ⟨0, (ouDomain ha).zero_mem⟩
          rw [hz0, zero_smul] at this
          exact this
        rw [h0, zero_add]
      have hL2 : (lin K K' ν β ha hν1 hν2.le u).2 =
          ouGen ha u₂ + (Pr.Rm hν0).op (u₂ : XSpace a) := by
        show ouGen ha u₂ + ((Pr.Cm hν0).op 0 + (Pr.Rm hν0).op (u₂ : XSpace a)) = _
        rw [map_zero, zero_add]
      have hu1 : (u : X2Space a).1 = 0 := rfl
      have hu2 : (u : X2Space a).2 = (u₂ : XSpace a) := rfl
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, hu1, hu2, smul_zero,
        zero_sub, hL1, hL2, inner_zero_left, zero_add] at hpair
      rw [inner_neg_left, inner_sub_left, inner_add_left, inner_smul_left,
        mult_inner_symm Pr.Bm, mult_inner_symm (Pr.Rm hν0)] at hpair
      have hcomb : (Pr.Bm.op : XSpace a →L[ℂ] XSpace a) (Tadj h).1 +
          ((Pr.Rm hν0).op : XSpace a →L[ℂ] XSpace a) (Tadj h).2 = SF.op (gBurn h) := by
        rw [← hgBurn_eq h, map_add (Pr.SE.op : XSpace a →L[ℂ] XSpace a),
          map_neg (Pr.SE.op : XSpace a →L[ℂ] XSpace a),
          map_smul (Pr.SE.op : XSpace a →L[ℂ] XSpace a),
          map_add (SF.op : XSpace a →L[ℂ] XSpace a),
          map_neg (SF.op : XSpace a →L[ℂ] XSpace a),
          map_smul (SF.op : XSpace a →L[ℂ] XSpace a),
          hBm_eq, hRm_eq]
      have hinner_comb : inner ℂ (u₂ : XSpace a) (Pr.Bm.op (Tadj h).1) +
          inner ℂ (u₂ : XSpace a) ((Pr.Rm hν0).op (Tadj h).2) =
          inner ℂ (u₂ : XSpace a) (SF.op (gBurn h)) := by
        rw [← inner_add_right, hcomb]
      simp only [f2, inner_sub_right, inner_smul_right]
      linear_combination -hpair - hinner_comb
    -- Apply `FreeGraph.free_adjoint_graph` to both components
    have hgr1 : ∀ h : X2Space a,
        ∃ hp1 : (Tadj h).1 ∈ ouDomain ha,
          ‖DstarOp ha ⟨(Tadj h).1, hp1⟩‖ ≤ 8 * ‖(Tadj h).1‖ + 7 / a * ‖f1 h‖ := fun h => by
      obtain ⟨hp1, -, hD1, -⟩ := free_adjoint_graph ha hν1 hν2.le (Tadj h).1 (f1 h) (hadj1 h)
      exact ⟨hp1, hD1⟩
    have hgr2 : ∀ h : X2Space a,
        ∃ hp2 : (Tadj h).2 ∈ ouDomain ha,
          ‖DstarOp ha ⟨(Tadj h).2, hp2⟩‖ ≤ 8 * ‖(Tadj h).2‖ + 7 / a * ‖f2 h‖ := fun h => by
      obtain ⟨hp2, -, hD2, -⟩ :=
        free_adjoint_graph ha (by norm_num : (1 : ℝ) / 2 ≤ 1) le_rfl (Tadj h).2 (f2 h) (hadj2 h)
      exact ⟨hp2, hD2⟩
    -- Build the bounded operator `G h = (D* (Tadj h).1, D* (Tadj h).2)`
    let Gfun : X2Space a → X2Space a := fun h =>
      (DstarOp ha ⟨(Tadj h).1, (hgr1 h).choose⟩, DstarOp ha ⟨(Tadj h).2, (hgr2 h).choose⟩)
    have hG_inner : ∀ (u : (ouDomain ha).prod (ouDomain ha)) (h : X2Space a),
        inner ℂ (u : X2Space a).1 (Gfun h).1 + inner ℂ (u : X2Space a).2 (Gfun h).2 =
          inner ℂ (T (dilPair ha u)).1 h.1 + inner ℂ (T (dilPair ha u)).2 h.2 := fun u h => by
      simp only [Gfun]
      rw [← DstarOp_adjoint ha ⟨u.1.1, u.2.1⟩ ⟨(Tadj h).1, (hgr1 h).choose⟩,
        ← DstarOp_adjoint ha ⟨u.1.2, u.2.2⟩ ⟨(Tadj h).2, (hgr2 h).choose⟩]
      exact prodAdjoint_inner T (dilPair ha u) h
    have hG_inner1 : ∀ (u₁ : ouDomain ha) (h : X2Space a),
        inner ℂ (u₁ : XSpace a) (Gfun h).1 = inner ℂ (-dilOp ha u₁) (Tadj h).1 := fun u₁ h =>
      (DstarOp_adjoint ha u₁ ⟨(Tadj h).1, (hgr1 h).choose⟩).symm
    have hG_inner2 : ∀ (u₂ : ouDomain ha) (h : X2Space a),
        inner ℂ (u₂ : XSpace a) (Gfun h).2 = inner ℂ (-dilOp ha u₂) (Tadj h).2 := fun u₂ h =>
      (DstarOp_adjoint ha u₂ ⟨(Tadj h).2, (hgr2 h).choose⟩).symm
    have hG_ext : ∀ x y : XSpace a, (∀ u : ouDomain ha, inner ℂ (u : XSpace a) x = inner ℂ (u : XSpace a) y) →
        x = y := fun x y hxy => by
      apply ext_inner_left ℂ
      intro w
      have hcl : IsClosed {v : XSpace a | inner ℂ v x = inner ℂ v y} :=
        isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
      have hmem : w ∈ closure (ouDomain ha : Set (XSpace a)) := by
        rw [(dense_ouDomain ha).closure_eq]; exact mem_univ w
      exact hcl.closure_subset_iff.mpr (fun v hv => hxy ⟨v, hv⟩) hmem
    let Glin : X2Space a →ₗ[ℂ] X2Space a :=
      { toFun := Gfun
        map_add' := fun h h' => Prod.ext
          (hG_ext _ _ fun u₁ => by
            rw [hG_inner1, map_add, Prod.fst_add, Prod.fst_add, inner_add_right, inner_add_right,
              ← hG_inner1, ← hG_inner1])
          (hG_ext _ _ fun u₂ => by
            rw [hG_inner2, map_add, Prod.snd_add, Prod.snd_add, inner_add_right, inner_add_right,
              ← hG_inner2, ← hG_inner2])
        map_smul' := fun c h => Prod.ext
          (hG_ext _ _ fun u₁ => by
            rw [RingHom.id_apply, Prod.smul_fst, hG_inner1, map_smul, Prod.smul_fst,
              inner_smul_right, inner_smul_right, ← hG_inner1])
          (hG_ext _ _ fun u₂ => by
            rw [RingHom.id_apply, Prod.smul_snd, hG_inner2, map_smul, Prod.smul_snd,
              inner_smul_right, inner_smul_right, ← hG_inner2]) }
    -- Norm bound on `Gfun h`
    set M_rhs : ℝ := ‖Q‖ + (a + ‖z‖) * ‖T‖ + P * ‖B‖
    have hM_rhs0 : 0 ≤ M_rhs := by
      have hP0 : 0 < P := lt_of_lt_of_le (by positivity) ((Pstar_bounds ha1).1)
      positivity
    have hCgr_val : ∀ h : X2Space a,
        ‖Gfun h‖ ≤ ((25 * 10 ^ 5 * (1 + Cq) * (a + 1) ^ 9) / a) * M_rhs * ‖h‖ := by
      intro h
      have hTh : ‖Tadj h‖ ≤ 2 * ‖T‖ * ‖h‖ :=
        (Tadj.le_opNorm h).trans (mul_le_mul_of_nonneg_right (norm_prodAdjoint_le T) (norm_nonneg h))
      have hQh : ‖Qadj h‖ ≤ 2 * ‖Q‖ * ‖h‖ :=
        (Qadj.le_opNorm h).trans (mul_le_mul_of_nonneg_right (norm_prodAdjoint_le Q) (norm_nonneg h))
      have hp1_bd : ‖(Tadj h).1‖ ≤ 2 * ‖T‖ * ‖h‖ := (norm_fst_le _).trans hTh
      have hp2_bd : ‖(Tadj h).2‖ ≤ 2 * ‖T‖ * ‖h‖ := (norm_snd_le _).trans hTh
      have hq1_bd : ‖(Qadj h).1‖ ≤ 2 * ‖Q‖ * ‖h‖ := (norm_fst_le _).trans hQh
      have hq2_bd : ‖(Qadj h).2‖ ≤ 2 * ‖Q‖ * ‖h‖ := (norm_snd_le _).trans hQh
      have hgb := hgBurn_bd h
      have ha_pow : a ^ 6 ≤ (a + 1) ^ 9 := by
        calc a ^ 6 ≤ (a + 1) ^ 6 := pow_le_pow_left₀ ha.le (by linarith) 6
          _ ≤ (a + 1) ^ 9 := pow_le_pow_right₀ (by linarith) (by omega)
      have hA9 : (1 : ℝ) ≤ (a + 1) ^ 9 := one_le_pow₀ (by linarith)
      have hA9_pos : (1 : ℝ) ≤ (1 + Cq) * (a + 1) ^ 9 :=
        calc (1 : ℝ) = 1 * 1 := by norm_num
          _ ≤ (1 + Cq) * (a + 1) ^ 9 := mul_le_mul (by linarith) hA9 (by norm_num) (by linarith)
      have hP0 : 0 < P := lt_of_lt_of_le (by positivity) ((Pstar_bounds ha1).1)
      have hPd_a9 : Pd ≤ 120 * (1 + Cq) * (a + 1) ^ 9 * P := by
        have ha2_9 : a ^ 2 ≤ (a + 1) ^ 9 := by
          calc a ^ 2 ≤ (a + 1) ^ 2 := pow_le_pow_left₀ ha.le (by linarith) 2
            _ ≤ (a + 1) ^ 9 := pow_le_pow_right₀ (by linarith) (by omega)
        have h1 : a ^ 2 ≤ (1 + Cq) * (a + 1) ^ 9 :=
          ha2_9.trans (le_mul_of_one_le_left (pow_nonneg (by linarith) 9) (by linarith))
        calc Pd ≤ 120 * a ^ 2 * P := hPd_le
          _ ≤ 120 * ((1 + Cq) * (a + 1) ^ 9) * P :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) hP0.le
          _ = 120 * (1 + Cq) * (a + 1) ^ 9 * P := by ring
      have hcF_a9 : SF.K ≤ 12000 * (1 + Cq) * (a + 1) ^ 9 * P := by
        rw [hSF_K]
        have ha2 : a ^ 2 ≤ (a + 1) ^ 2 := pow_le_pow_left₀ ha.le (by linarith) 2
        calc 100 * (1 + Cq) * (a + 1) ^ 7 * Pd
            ≤ 100 * (1 + Cq) * (a + 1) ^ 7 * (120 * a ^ 2 * P) :=
              mul_le_mul_of_nonneg_left hPd_le (by positivity)
          _ ≤ 100 * (1 + Cq) * (a + 1) ^ 7 * (120 * (a + 1) ^ 2 * P) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha2 (by norm_num)) hP0.le)
                (by positivity)
          _ = 12000 * (1 + Cq) * (a + 1) ^ 9 * P := by ring
      have hSEg : ‖(Pr.SE.op : XSpace a →L[ℂ] XSpace a) (gBurn h)‖ ≤
          240 * (1 + Cq) * (a + 1) ^ 9 * (P * ‖B‖) * ‖h‖ := by
        calc ‖(Pr.SE.op : XSpace a →L[ℂ] XSpace a) (gBurn h)‖
            ≤ Pd * ‖gBurn h‖ := ((Pr.SE.op : XSpace a →L[ℂ] XSpace a).le_opNorm _).trans
                (mul_le_mul_of_nonneg_right hSE_bd (norm_nonneg _))
          _ ≤ (120 * (1 + Cq) * (a + 1) ^ 9 * P) * (2 * ‖B‖ * ‖h‖) :=
              mul_le_mul hPd_a9 hgb (norm_nonneg _) (by positivity)
          _ = 240 * (1 + Cq) * (a + 1) ^ 9 * (P * ‖B‖) * ‖h‖ := by ring
      have hSFg : ‖(SF.op : XSpace a →L[ℂ] XSpace a) (gBurn h)‖ ≤
          24000 * (1 + Cq) * (a + 1) ^ 9 * (P * ‖B‖) * ‖h‖ := by
        calc ‖(SF.op : XSpace a →L[ℂ] XSpace a) (gBurn h)‖
            ≤ SF.K * ‖gBurn h‖ := ((SF.op : XSpace a →L[ℂ] XSpace a).le_opNorm _).trans
                (mul_le_mul_of_nonneg_right SF.norm_op_le (norm_nonneg _))
          _ ≤ (12000 * (1 + Cq) * (a + 1) ^ 9 * P) * (2 * ‖B‖ * ‖h‖) :=
              mul_le_mul hcF_a9 hgb (norm_nonneg _) (by positivity)
          _ = 24000 * (1 + Cq) * (a + 1) ^ 9 * (P * ‖B‖) * ‖h‖ := by ring
      have h2_le_big : (2 : ℝ) ≤ 2 * 10 ^ 5 * (1 + Cq) * (a + 1) ^ 9 := by
        have : (2 : ℝ) = 2 * 1 := by norm_num
        calc (2 : ℝ) ≤ 2 * 10 ^ 5 * 1 := by norm_num
          _ ≤ 2 * 10 ^ 5 * ((1 + Cq) * (a + 1) ^ 9) :=
              mul_le_mul_of_nonneg_left hA9_pos (by norm_num)
          _ = 2 * 10 ^ 5 * (1 + Cq) * (a + 1) ^ 9 := by ring
      have hf1_bd : ‖f1 h‖ ≤ (2 * 10 ^ 5 * (1 + Cq) * (a + 1) ^ 9) * M_rhs * ‖h‖ := by
        dsimp only [f1]
        have htri : ‖((conj z - (Pr.μ : ℂ)) • (Tadj h).1 - Pr.SE.op (gBurn h)) - (Qadj h).1‖ ≤
            ‖(conj z - (Pr.μ : ℂ)) • (Tadj h).1‖ + ‖Pr.SE.op (gBurn h)‖ + ‖(Qadj h).1‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
        rw [norm_smul] at htri
        have hczμ : ‖conj z - (Pr.μ : ℂ)‖ ≤ ‖z‖ + 10 ^ 5 * a ^ 6 := by
          calc ‖conj z - (Pr.μ : ℂ)‖ ≤ ‖conj z‖ + ‖(Pr.μ : ℂ)‖ := norm_sub_le _ _
            _ = ‖z‖ + Pr.μ := by
                rw [Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ0]
            _ ≤ ‖z‖ + 10 ^ 5 * a ^ 6 := by linarith
        have hterm1 : ‖conj z - (Pr.μ : ℂ)‖ * ‖(Tadj h).1‖ ≤
            (2 * 10 ^ 5 * (1 + Cq) * (a + 1) ^ 9) * ((a + ‖z‖) * ‖T‖) * ‖h‖ := by
          have hzμ_le : ‖z‖ + 10 ^ 5 * a ^ 6 ≤ 10 ^ 5 * (1 + Cq) * (a + 1) ^ 9 * (a + ‖z‖) := by
            have h1a : a ^ 6 ≤ (1 + Cq) * (a + 1) ^ 9 * a :=
              calc a ^ 6 ≤ (a + 1) ^ 9 := ha_pow
                _ ≤ (1 + Cq) * (a + 1) ^ 9 :=
                    le_mul_of_one_le_left (pow_nonneg (by linarith) 9) (by linarith)
                _ ≤ (1 + Cq) * (a + 1) ^ 9 * a :=
                    le_mul_of_one_le_right (by positivity) ha1
            have h1 : 10 ^ 5 * a ^ 6 ≤ 10 ^ 5 * ((1 + Cq) * (a + 1) ^ 9 * a) :=
              mul_le_mul_of_nonneg_left h1a (by norm_num)
            have h2a : (1 : ℝ) ≤ 10 ^ 5 * (1 + Cq) * (a + 1) ^ 9 := by
              calc (1 : ℝ) ≤ 10 ^ 5 * 1 := by norm_num
                _ ≤ 10 ^ 5 * ((1 + Cq) * (a + 1) ^ 9) :=
                    mul_le_mul_of_nonneg_left hA9_pos (by norm_num)
                _ = 10 ^ 5 * (1 + Cq) * (a + 1) ^ 9 := by ring
            have h2 : ‖z‖ ≤ 10 ^ 5 * (1 + Cq) * (a + 1) ^ 9 * ‖z‖ :=
              le_mul_of_one_le_left (norm_nonneg z) h2a
            linarith
          calc ‖conj z - (Pr.μ : ℂ)‖ * ‖(Tadj h).1‖
              ≤ (10 ^ 5 * (1 + Cq) * (a + 1) ^ 9 * (a + ‖z‖)) * (2 * ‖T‖ * ‖h‖) :=
                mul_le_mul (hczμ.trans hzμ_le) hp1_bd (norm_nonneg _) (by positivity)
            _ = (2 * 10 ^ 5 * (1 + Cq) * (a + 1) ^ 9) * ((a + ‖z‖) * ‖T‖) * ‖h‖ := by ring
        have hQ_le : 2 * ‖Q‖ * ‖h‖ ≤ (2 * 10 ^ 5 * (1 + Cq) * (a + 1) ^ 9) * ‖Q‖ * ‖h‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h2_le_big (norm_nonneg Q)) (norm_nonneg h)
        have hPB_le : 240 * (1 + Cq) * (a + 1) ^ 9 * (P * ‖B‖) * ‖h‖ ≤
            (2 * 10 ^ 5 * (1 + Cq) * (a + 1) ^ 9) * (P * ‖B‖) * ‖h‖ := by
          have hnn : 0 ≤ (1 + Cq) * (a + 1) ^ 9 * (P * ‖B‖) * ‖h‖ := by positivity
          have hl : 240 * (1 + Cq) * (a + 1) ^ 9 * (P * ‖B‖) * ‖h‖ =
              240 * ((1 + Cq) * (a + 1) ^ 9 * (P * ‖B‖) * ‖h‖) := by ring
          have hr : (2 * 10 ^ 5 * (1 + Cq) * (a + 1) ^ 9) * (P * ‖B‖) * ‖h‖ =
              (2 * 10 ^ 5) * ((1 + Cq) * (a + 1) ^ 9 * (P * ‖B‖) * ‖h‖) := by ring
          rw [hl, hr]; exact mul_le_mul_of_nonneg_right (by norm_num) hnn
        have hsum : ‖f1 h‖ ≤ (2 * 10 ^ 5 * (1 + Cq) * (a + 1) ^ 9) * ‖Q‖ * ‖h‖ +
            (2 * 10 ^ 5 * (1 + Cq) * (a + 1) ^ 9) * ((a + ‖z‖) * ‖T‖) * ‖h‖ +
            (2 * 10 ^ 5 * (1 + Cq) * (a + 1) ^ 9) * (P * ‖B‖) * ‖h‖ := by
          dsimp only [f1]
          linarith only [htri, hterm1, hSEg, hPB_le, hq1_bd, hQ_le]
        exact hsum.trans_eq (by dsimp only [M_rhs]; ring)
      have hf2_bd : ‖f2 h‖ ≤ (2 * 10 ^ 5 * (1 + Cq) * (a + 1) ^ 9) * M_rhs * ‖h‖ := by
        dsimp only [f2]
        have htri : ‖(conj z • (Tadj h).2 - SF.op (gBurn h)) - (Qadj h).2‖ ≤
            ‖conj z • (Tadj h).2‖ + ‖SF.op (gBurn h)‖ + ‖(Qadj h).2‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
        rw [norm_smul, Complex.norm_conj] at htri
        have hterm1 : ‖z‖ * ‖(Tadj h).2‖ ≤
            (2 * 10 ^ 5 * (1 + Cq) * (a + 1) ^ 9) * ((a + ‖z‖) * ‖T‖) * ‖h‖ := by
          have hz_le : ‖z‖ ≤ (a + ‖z‖) := by linarith
          calc ‖z‖ * ‖(Tadj h).2‖ ≤ (a + ‖z‖) * (2 * ‖T‖ * ‖h‖) :=
                mul_le_mul hz_le hp2_bd (norm_nonneg _) (by positivity)
            _ = 2 * (((a + ‖z‖) * ‖T‖) * ‖h‖) := by ring
            _ ≤ (2 * 10 ^ 5 * (1 + Cq) * (a + 1) ^ 9) * (((a + ‖z‖) * ‖T‖) * ‖h‖) :=
                mul_le_mul_of_nonneg_right h2_le_big (by positivity)
            _ = (2 * 10 ^ 5 * (1 + Cq) * (a + 1) ^ 9) * ((a + ‖z‖) * ‖T‖) * ‖h‖ := by ring
        have hQ_le : 2 * ‖Q‖ * ‖h‖ ≤ (2 * 10 ^ 5 * (1 + Cq) * (a + 1) ^ 9) * ‖Q‖ * ‖h‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h2_le_big (norm_nonneg Q)) (norm_nonneg h)
        have hPB_le : 24000 * (1 + Cq) * (a + 1) ^ 9 * (P * ‖B‖) * ‖h‖ ≤
            (2 * 10 ^ 5 * (1 + Cq) * (a + 1) ^ 9) * (P * ‖B‖) * ‖h‖ := by
          have hnn : 0 ≤ (1 + Cq) * (a + 1) ^ 9 * (P * ‖B‖) * ‖h‖ := by positivity
          have hl : 24000 * (1 + Cq) * (a + 1) ^ 9 * (P * ‖B‖) * ‖h‖ =
              24000 * ((1 + Cq) * (a + 1) ^ 9 * (P * ‖B‖) * ‖h‖) := by ring
          have hr : (2 * 10 ^ 5 * (1 + Cq) * (a + 1) ^ 9) * (P * ‖B‖) * ‖h‖ =
              (2 * 10 ^ 5) * ((1 + Cq) * (a + 1) ^ 9 * (P * ‖B‖) * ‖h‖) := by ring
          rw [hl, hr]; exact mul_le_mul_of_nonneg_right (by norm_num) hnn
        have hsum : ‖f2 h‖ ≤ (2 * 10 ^ 5 * (1 + Cq) * (a + 1) ^ 9) * ‖Q‖ * ‖h‖ +
            (2 * 10 ^ 5 * (1 + Cq) * (a + 1) ^ 9) * ((a + ‖z‖) * ‖T‖) * ‖h‖ +
            (2 * 10 ^ 5 * (1 + Cq) * (a + 1) ^ 9) * (P * ‖B‖) * ‖h‖ := by
          dsimp only [f2]
          linarith only [htri, hterm1, hSFg, hPB_le, hq2_bd, hQ_le]
        exact hsum.trans_eq (by dsimp only [M_rhs]; ring)
      have h8T : 8 * (2 * ‖T‖ * ‖h‖) ≤ (16 * (1 + Cq) * (a + 1) ^ 9 / a) * M_rhs * ‖h‖ := by
        have h1 : a * ‖T‖ ≤ M_rhs := by
          have hnn : 0 ≤ ‖Q‖ + ‖z‖ * ‖T‖ + P * ‖B‖ := by positivity
          have heq : M_rhs = a * ‖T‖ + (‖Q‖ + ‖z‖ * ‖T‖ + P * ‖B‖) := by dsimp only [M_rhs]; ring
          linarith
        have h2 : ‖T‖ ≤ M_rhs / a := by rw [le_div_iff₀ ha]; linarith
        have h3 : 16 * ‖T‖ ≤ 16 * (1 + Cq) * (a + 1) ^ 9 * (M_rhs / a) :=
          calc 16 * ‖T‖ ≤ 16 * (M_rhs / a) := mul_le_mul_of_nonneg_left h2 (by norm_num)
            _ = 16 * (1 * (M_rhs / a)) := by ring
            _ ≤ 16 * (((1 + Cq) * (a + 1) ^ 9) * (M_rhs / a)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hA9_pos (by positivity)) (by norm_num)
            _ = 16 * (1 + Cq) * (a + 1) ^ 9 * (M_rhs / a) := by ring
        have h4 : 16 * ‖T‖ * ‖h‖ ≤ 16 * (1 + Cq) * (a + 1) ^ 9 * (M_rhs / a) * ‖h‖ :=
          mul_le_mul_of_nonneg_right h3 (norm_nonneg h)
        calc 8 * (2 * ‖T‖ * ‖h‖) = 16 * ‖T‖ * ‖h‖ := by ring
          _ ≤ 16 * (1 + Cq) * (a + 1) ^ 9 * (M_rhs / a) * ‖h‖ := h4
          _ = (16 * (1 + Cq) * (a + 1) ^ 9 / a) * M_rhs * ‖h‖ := by ring
      have hfin : (16 * (1 + Cq) * (a + 1) ^ 9 / a) * M_rhs * ‖h‖ +
          7 / a * ((2 * 10 ^ 5 * (1 + Cq) * (a + 1) ^ 9) * M_rhs * ‖h‖) ≤
          ((25 * 10 ^ 5 * (1 + Cq) * (a + 1) ^ 9) / a) * M_rhs * ‖h‖ := by
        have hnn : 0 ≤ ((1 + Cq) * (a + 1) ^ 9 / a) * M_rhs * ‖h‖ := by positivity
        have hl : (16 * (1 + Cq) * (a + 1) ^ 9 / a) * M_rhs * ‖h‖ +
            7 / a * ((2 * 10 ^ 5 * (1 + Cq) * (a + 1) ^ 9) * M_rhs * ‖h‖) =
            (16 + 14 * 10 ^ 5) * (((1 + Cq) * (a + 1) ^ 9 / a) * M_rhs * ‖h‖) := by ring
        have hr : ((25 * 10 ^ 5 * (1 + Cq) * (a + 1) ^ 9) / a) * M_rhs * ‖h‖ =
            (25 * 10 ^ 5) * (((1 + Cq) * (a + 1) ^ 9 / a) * M_rhs * ‖h‖) := by ring
        rw [hl, hr]; exact mul_le_mul_of_nonneg_right (by norm_num) hnn
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · dsimp only [Gfun]
        have hD1 := (hgr1 h).choose_spec
        have h7 : 7 / a * ‖f1 h‖ ≤ 7 / a * ((2 * 10 ^ 5 * (1 + Cq) * (a + 1) ^ 9) * M_rhs * ‖h‖) :=
          mul_le_mul_of_nonneg_left hf1_bd (by positivity)
        have h8 : 8 * ‖(Tadj h).1‖ ≤ 8 * (2 * ‖T‖ * ‖h‖) := by linarith
        exact hD1.trans ((add_le_add (h8.trans h8T) h7).trans hfin)
      · dsimp only [Gfun]
        have hD2 := (hgr2 h).choose_spec
        have h7 : 7 / a * ‖f2 h‖ ≤ 7 / a * ((2 * 10 ^ 5 * (1 + Cq) * (a + 1) ^ 9) * M_rhs * ‖h‖) :=
          mul_le_mul_of_nonneg_left hf2_bd (by positivity)
        have h8 : 8 * ‖(Tadj h).2‖ ≤ 8 * (2 * ‖T‖ * ‖h‖) := by linarith
        exact hD2.trans ((add_le_add (h8.trans h8T) h7).trans hfin)
    let G : X2Space a →L[ℂ] X2Space a :=
      Glin.mkContinuous (((25 * 10 ^ 5 * (1 + Cq) * (a + 1) ^ 9) / a) * M_rhs) hCgr_val
    have hG_norm : ‖G‖ ≤ ((25 * 10 ^ 5 * (1 + Cq) * (a + 1) ^ 9) / a) * M_rhs :=
      LinearMap.mkContinuous_norm_le _ (by positivity) hCgr_val
    -- Take componentwise adjoint `F = prodAdjoint G`
    let F : X2Space a →L[ℂ] X2Space a := prodAdjoint G
    have hF_ext : ∀ u : (ouDomain ha).prod (ouDomain ha),
        F (u : X2Space a) = T (dilPair ha u) := by
      intro u
      have hpair : ∀ h : X2Space a,
          inner ℂ (F (u : X2Space a)).1 h.1 + inner ℂ (F (u : X2Space a)).2 h.2 =
            inner ℂ (T (dilPair ha u)).1 h.1 + inner ℂ (T (dilPair ha u)).2 h.2 := fun h => by
        -- `prodAdjoint_inner` gives `⟨h, F u⟩ = ⟨G h, u⟩`, take `starRingEnd`!
        have h1 := prodAdjoint_inner G h (u : X2Space a)
        have h2 := congrArg (starRingEnd ℂ) h1
        simp only [map_add, inner_conj_symm] at h2
        exact h2.trans (hG_inner u h)
      refine Prod.ext (ext_inner_right ℂ fun h₁ => ?_) (ext_inner_right ℂ fun h₂ => ?_)
      · simpa using hpair (h₁, 0)
      · simpa using hpair (0, h₂)
    have hFD_eq : FD K K' ν β z = F := FD_eq_of_spec ha F hF_ext
    refine ⟨fun u => by rw [hFD_eq]; exact hF_ext u, ?_⟩
    rw [hFD_eq]
    calc ‖F‖ ≤ 2 * ‖G‖ := norm_prodAdjoint_le G
      _ ≤ 2 * (((25 * 10 ^ 5 * (1 + Cq) * (a + 1) ^ 9) / a) * M_rhs) :=
          mul_le_mul_of_nonneg_left hG_norm (by norm_num)
      _ = ((5 * 10 ^ 6 * (1 + Cq) * (a + 1) ^ 9) / a) * M_rhs := by ring
  -- Step 2: derivative identity `HasDerivAt FD (-(RQ z * FD z)) z` via `FD z = FD z₀ - (z - z₀) • (RQ z * FD z₀)`
  have hFD_deriv : ∀ z ∈ U_strip,
      HasDerivAt (FD K K' ν β) (-(RQ K K' ν β z * FD K K' ν β z)) z := by
    let z₀ : ℂ := 0
    have hz₀ : z₀ ∈ U_strip := by simp [z₀, U_strip]; positivity
    have hFD_formula : ∀ w ∈ U_strip,
        FD K K' ν β w = FD K K' ν β z₀ - (w - z₀) • (RQ K K' ν β w * FD K K' ν β z₀) := by
      intro w hw
      refine clm_ext_ouDomain_prod ha fun u => ?_
      rw [(hpt w hw).1 u]
      change RQ K K' ν β w (dilPair ha u) =
        FD K K' ν β z₀ u - (w - z₀) • (RQ K K' ν β w (FD K K' ν β z₀ u))
      rw [(hpt z₀ hz₀).1 u]
      have hres := congrArg (fun S : X2Space a →L[ℂ] X2Space a => S (dilPair ha u))
        (hRQ_res w hw z₀ hz₀)
      change RQ K K' ν β w (dilPair ha u) - RQ K K' ν β z₀ (dilPair ha u) =
        -(w - z₀) • RQ K K' ν β w (RQ K K' ν β z₀ (dilPair ha u)) at hres
      rw [neg_smul] at hres
      exact eq_sub_of_add_eq (by linear_combination (norm := module) hres)
    intro z hz
    have hU_open : IsOpen U_strip := SpecChain.isOpen_vstrip (a / 64)
    have hev : FD K K' ν β =ᶠ[𝓝 z]
        fun w => FD K K' ν β z₀ - (w - z₀) • (RQ K K' ν β w * FD K K' ν β z₀) := by
      filter_upwards [hU_open.mem_nhds hz] with w hw
      exact hFD_formula w hw
    have hd1 : HasDerivAt (fun w : ℂ => w - z₀) 1 z := (hasDerivAt_id z).sub_const z₀
    have hd2 : HasDerivAt (fun w : ℂ => RQ K K' ν β w * FD K K' ν β z₀)
        (-(RQ K K' ν β z * RQ K K' ν β z) * FD K K' ν β z₀) z :=
      (hRQ_deriv z hz).mul_const (FD K K' ν β z₀)
    have hd3 := hd1.smul hd2
    have hd4 := hd3.const_sub (FD K K' ν β z₀)
    refine (hd4.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [hFD_formula z hz]
    refine ContinuousLinearMap.ext fun u => ?_
    change -((z - z₀) • -((RQ K K' ν β z) ((RQ K K' ν β z) ((FD K K' ν β z₀) u))) +
        (1 : ℂ) • (RQ K K' ν β z) ((FD K K' ν β z₀) u)) =
      -((RQ K K' ν β z) ((FD K K' ν β z₀) u -
        (z - z₀) • (RQ K K' ν β z) ((FD K K' ν β z₀) u)))
    rw [map_sub, map_smul, one_smul, smul_neg, neg_add, neg_neg, neg_sub]
    abel
  exact ⟨fun z hz => (hpt z hz).1, hFD_deriv, fun z hz => (hpt z hz).2⟩

end AdjointGraphAndFD

/-! ### Section 3: Shared Strip Ambient Burning & Ordinary Package (`family_strip_ambient_burning`) -/

section StripAmbientBurning

/-- Helper: `a ^ D ≤ (a + 1) ^ ⌈D⌉₊` for `1 ≤ a`, `0 ≤ D`. -/
lemma rpow_le_add_one_natPow {a D : ℝ} (ha : 1 ≤ a) (_hD : 0 ≤ D) :
    a ^ D ≤ (a + 1) ^ (Nat.ceil D) := by
  have ha0 : 0 < a := by linarith
  have h1 : a ^ D ≤ a ^ (Nat.ceil D : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le ha (Nat.le_ceil D)
  rw [Real.rpow_natCast] at h1
  exact h1.trans (pow_le_pow_left₀ ha0.le (by linarith) _)

/-- Helper: for any `d : ℕ` and `C > 0`, eventually for large `a`, `C * a ^ d ≤ exp (a / 4)`. -/
lemma eventually_mul_pow_le_exp_quarter (d : ℕ) (C : ℝ) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ a : ℝ, A₀ ≤ a → C * a ^ d ≤ Real.exp (a / 4) := by
  have ht : Tendsto (fun x : ℝ => x ^ d / Real.exp x) atTop (𝓝 0) := by
    have := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d
    simpa [Real.exp_neg, div_eq_mul_inv] using this
  let ε : ℝ := (4 ^ d * (max C 1))⁻¹
  have hε : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨X, hX⟩ := eventually_atTop.mp ((tendsto_order.1 ht).2 ε hε)
  refine ⟨max 1 (4 * max X 1), le_max_left _ _, fun a ha => ?_⟩
  have ha1 : 1 ≤ a := (le_max_left _ _).trans ha
  have ha4 : 4 * max X 1 ≤ a := (le_max_right _ _).trans ha
  have hx : X ≤ a / 4 := by linarith [le_max_left X 1]
  have h1 : (a / 4) ^ d / Real.exp (a / 4) < ε := hX (a / 4) hx
  have hexp : 0 < Real.exp (a / 4) := Real.exp_pos _
  have h2 : (a / 4) ^ d < ε * Real.exp (a / 4) := (div_lt_iff₀ hexp).mp h1
  have hC_le : C ≤ max C 1 := le_max_left C 1
  have hmC : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right C 1)
  have h3 : max C 1 * a ^ d ≤ Real.exp (a / 4) := by
    have ha_eq : a ^ d = 4 ^ d * (a / 4) ^ d := by
      rw [div_pow, mul_div_cancel₀ _ (by positivity : (4 : ℝ) ^ d ≠ 0)]
    rw [ha_eq]
    have h4 : max C 1 * (4 ^ d * (a / 4) ^ d) ≤ max C 1 * (4 ^ d * (ε * Real.exp (a / 4))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2.le (by positivity)) hmC.le
    refine h4.trans_eq ?_
    dsimp only [ε]; field_simp [hmC.ne']
  exact (mul_le_mul_of_nonneg_right hC_le (pow_nonneg (by linarith) d)).trans h3

set_option maxHeartbeats 2000000 in
private lemma family_strip_core {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') :
    ∃ ε_star : ℝ, 0 < ε_star ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
        ∃ (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1),
        ∃ KN K_Q : ℝ, ∃ DN D_Q : ℕ, ∃ β₀ : ℝ, 1 ≤ KN ∧ 1 ≤ K_Q ∧
          ∀ β ≥ β₀,
            ∃ (ha : 0 < famA K K' ν β),
              let a := famA K K' ν β
              let P := famP K K' ν β
              let 𝓛 := lin K K' ν β ha hν1 hν2.le
              let U_strip : Set ℂ := {z : ℂ | |z.re| < a / 64}
              let N := KN * (a + 1) ^ DN
              1 ≤ a ∧ 1 ≤ P ∧ a ≤ P ∧ 2 * a ≤ P ∧
              (prof K K' ν β).E = profE K K' β ν (mZero K K' β ν) ∧
              sphere (0 : ℂ) (a / 32) ⊆ nonEig 𝓛 ∧
              (∀ z : ℂ, |z.re| < a / 64 → a / 32 ≤ ‖z‖ → z ∈ nonEig 𝓛) ∧
              (∀ z ∈ nonEig 𝓛, RQ K K' ν β z = res K K' ν β z * QCen K K' ν β) ∧
              DifferentiableOn ℂ (RQ K K' ν β) U_strip ∧
              (∀ z ∈ U_strip, HasDerivAt (RQ K K' ν β) (-(RQ K K' ν β z * RQ K K' ν β z)) z) ∧
              ‖PiCen K K' ν β‖ ≤ N ∧
              ‖QCen K K' ν β‖ ≤ K_Q * (a + 1) ^ D_Q ∧
              ‖QCen K K' ν β‖ ≤ N ∧
              ‖burnOp K K' ν β‖ ≤ 240 * (a + 1) ^ 2 * P ∧
              ‖burnOp K K' ν β‖ ≤ N * P ∧
              (∀ z : ℂ, |z.re| ≤ (1 / 128 : ℝ) * a →
                ‖RQ K K' ν β z‖ ≤ N * (a + |z.im|) ^ (-(3 / 4 : ℝ))) ∧
              (∀ z : ℂ, |z.re| ≤ (1 / 128 : ℝ) * a → 7200 * P ^ 2 ≤ a + |z.im| →
                ‖RQ K K' ν β z‖ ≤ N / (a + |z.im|)) ∧
              (∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a → 7200 * P ^ 2 ≤ a + |z.im| →
                ‖(RQ K K' ν β z).comp (burnOp K K' ν β)‖ ≤ N * P / (a + |z.im|)) ∧
              (∀ z ∈ U_strip, ∀ u : (ouDomain ha).prod (ouDomain ha),
                FD K K' ν β z (u : X2Space a) = RQ K K' ν β z (dilPair ha u)) ∧
              (∀ z ∈ U_strip, HasDerivAt (FD K K' ν β) (-(RQ K K' ν β z * FD K K' ν β z)) z) ∧
              (∀ z ∈ U_strip,
                ‖FD K K' ν β z‖ ≤ (N / a) *
                  (‖QCen K K' ν β‖ + (a + ‖z‖) * ‖RQ K K' ν β z‖ +
                    P * ‖(RQ K K' ν β z).comp (burnOp K K' ν β)‖)) := by
  obtain ⟨ε₁, hε₁, hfive_all⟩ := SpecChain.frozenallv4_five_family hF
  obtain ⟨ε₂, hε₂, hstrip_all⟩ := SpecChain.frozenallv4_strip_family hF
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun {ν} hL1 hL2 => ?_⟩
  have hL2_1 : ν⁻¹ < 1 + ε₁ := lt_of_lt_of_le hL2 (by linarith [min_le_left ε₁ ε₂])
  have hL2_2 : ν⁻¹ < 1 + ε₂ := lt_of_lt_of_le hL2 (by linarith [min_le_right ε₁ ε₂])
  obtain ⟨hν1, hν2, _, _, _, _, K_proj, D_proj, β_five, _, _, _, _, _, hK_proj, _,
    _, lamS_fn, lamA_fn, lam1_fn, lam2_fn, lamF_fn, _, _, _, _, hfive⟩ :=
    hfive_all hL1 hL2_1
  obtain ⟨_, _, K_strip, D_strip, β_strip, hK_strip, hstrip⟩ := hstrip_all hL1 hL2_2
  obtain ⟨β_hi, hhi⟩ := highv4_inverse_family hF (M := 1) one_pos
  obtain ⟨Cq, hCq, β_dir, hdir⟩ := directHyp_family hF
  obtain ⟨A_geo, -, hgeo⟩ := pocket_cluster_geometry (N₀ := pocketN0) hν1 hν2
    (by linarith [four_le_pocketN0]) (ρ := 1 / 64) (by norm_num)
  obtain ⟨A_exp, -, hAexp⟩ := eventually_mul_pow_le_exp_quarter 13 (100 : ℝ)
  obtain ⟨β_large, hlarge⟩ := family_a_mu_large hF (max (max A_exp A_geo) 1000) (μ₀ := 1) one_pos
  obtain ⟨K_Q, hKQ_eq⟩ : ∃ x : ℝ, x = 1 + K_proj := ⟨_, rfl⟩
  have hKQ1 : 1 ≤ K_Q := by rw [hKQ_eq]; linarith
  obtain ⟨KN, DN, hKN_eq, hDN_eq⟩ : ∃ (kn : ℝ) (dn : ℕ),
      kn = max (max K_Q K_strip) (max (16 * K_Q * 240) (5 * 10 ^ 6 * (1 + Cq))) ∧
      dn = max (max D_proj D_strip) (max (D_proj + 2) 9) := ⟨_, _, rfl, rfl⟩
  have hKN1 : 1 ≤ KN := by rw [hKN_eq]; exact hKQ1.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hK_Q_le : K_Q ≤ KN := by rw [hKN_eq]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hK_proj_le : K_proj ≤ KN := (by rw [hKQ_eq]; linarith : K_proj ≤ K_Q).trans hK_Q_le
  have hK_strip_le : K_strip ≤ KN := by rw [hKN_eq]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hK_hi_burn_le : 16 * K_Q * 240 ≤ KN := by rw [hKN_eq]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hK_hi_ord_le : 16 * K_Q ≤ KN := (by linarith : 16 * K_Q ≤ 16 * K_Q * 240).trans hK_hi_burn_le
  have hK_240_le : 240 ≤ KN := (by linarith : (240 : ℝ) ≤ 16 * K_Q * 240).trans hK_hi_burn_le
  have hK_fd_le : 5 * 10 ^ 6 * (1 + Cq) ≤ KN := by rw [hKN_eq]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hD_proj_le : D_proj ≤ DN := by rw [hDN_eq]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hD_strip_le : D_strip ≤ DN := by rw [hDN_eq]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hD_proj2_le : D_proj + 2 ≤ DN := by rw [hDN_eq]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hD_9_le : 9 ≤ DN := by rw [hDN_eq]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hD_2_le : 2 ≤ DN := by omega
  let β₀ : ℝ := max (max β_five β_strip) (max (max β_hi β_dir) β_large)
  refine ⟨hν1, hν2, KN, K_Q, DN, D_proj, β₀, hKN1, hKQ1, fun β hβ => ?_⟩
  have hβ_five : β_five ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans hβ
  have hβ_strip : β_strip ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ
  have hβ_hi : β_hi ≤ β := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ
  have hβ_dir : β_dir ≤ β := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ
  have hβ_large : β_large ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨ha_lg, -, -⟩ := hlarge β hβ_large ν hνI
  let a : ℝ := famA K K' ν β
  let P : ℝ := famP K K' ν β
  have ha_exp : A_exp ≤ a := ((le_max_left A_exp A_geo).trans (le_max_left _ _)).trans ha_lg
  have ha_geo : A_geo ≤ a := ((le_max_right A_exp A_geo).trans (le_max_left _ _)).trans ha_lg
  have ha1000 : 1000 ≤ a := (le_max_right _ 1000).trans ha_lg
  have ha1 : 1 ≤ a := by linarith
  have ha : 0 < a := by linarith
  have ha1_pos : 1 ≤ a + 1 := by linarith
  have hP_exp : Real.exp (a / 2) ≤ P := by
    have h1 : Real.sqrt a * Real.exp (a / 2) ≤ P := (Pstar_bounds ha1).1
    have h2 : (1 : ℝ) ≤ Real.sqrt a := Real.one_le_sqrt.mpr ha1
    calc Real.exp (a / 2) = 1 * Real.exp (a / 2) := (one_mul _).symm
      _ ≤ Real.sqrt a * Real.exp (a / 2) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ ≤ P := h1
  have hP1 : 1 ≤ P := (Real.one_le_exp (by positivity)).trans hP_exp
  have hP0 : 0 < P := by linarith
  have ha_le_P_half : 2 * a ≤ P := by
    have h1 : 100 * a ^ 13 ≤ Real.exp (a / 4) := hAexp a ha_exp
    have h2 : a ≤ a ^ 13 := le_self_pow₀ ha1 (by norm_num)
    have h3 : Real.exp (a / 4) ≤ Real.exp (a / 2) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have ha_le_P : a ≤ P := by linarith
  let 𝓛 := lin K K' ν β ha hν1 hν2.le
  let N := KN * (a + 1) ^ DN
  have hriesz_congr : ∀ {R' : ℂ → X2Space a →L[ℂ] X2Space a} {c : ℂ} {r : ℝ},
      0 ≤ r → sphere c r ⊆ nonEig 𝓛 → (∀ w ∈ nonEig 𝓛, R' w = res K K' ν β w) →
      rieszP R' c r = rieszP (res K K' ν β) c r := fun {R' c r} hr hS hEq => by
    unfold rieszP cInt; congr 1
    exact circleIntegral.integral_congr hr fun w hw => by rw [hEq w (hS hw)]
  -- Block 1: spectral exclusion, `hSph`, `hU_out`, `hPr_ex`, `hPi_bd`, `hQ_bd`, `hRQ_ord_low`
  have hcore :
      (∃ Pr : CoupledProfile, Pr.E = profE K K' β ν (mZero K K' β ν) ∧
        Pr.μ = Actual.famMu K K' ν β ∧
        ∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
      sphere (0 : ℂ) (a / 32) ⊆ nonEig 𝓛 ∧
      (∀ z : ℂ, |z.re| < a / 64 → a / 32 ≤ ‖z‖ → z ∈ nonEig 𝓛) ∧
      ‖PiCen K K' ν β‖ ≤ K_proj * (a + 1) ^ D_proj ∧
      ‖QCen K K' ν β‖ ≤ K_Q * (a + 1) ^ D_proj ∧
      (∀ z : ℂ, |z.re| ≤ (1 / 128 : ℝ) * a → ‖RQ K K' ν β z‖ ≤ N * (a + |z.im|) ^ (-(3 / 4 : ℝ))) := by
    obtain ⟨_, Pr_five, R_five, hPE_five, hPμ_five, hPF_five, HR_five, _, _,
      _, _, _, h12, h2F, hexh, hSpS, hdS, _, _, hSpA, hdA, _, _, _, hd1, _, _, _, _, _, _,
      _, _, _, _, hsum_proj, _⟩ := hfive β hβ_five
    obtain ⟨_, Pr_strip, R_strip, _, hPE_strip, hPμ_strip, hPF_strip, HR_strip, hPcen_split,
      _, _, _, hRQ_strip_bd, _⟩ := hstrip β hβ_strip
    obtain ⟨_, hNE_five, hR_five⟩ := res_eq_of_isResolventOn ha hν1 hν2.le hPE_five hPμ_five hPF_five HR_five
    obtain ⟨_, _, hR_strip⟩ := res_eq_of_isResolventOn ha hν1 hν2.le hPE_strip hPμ_strip hPF_strip HR_strip
    obtain ⟨hgeo1, hgeo2, -⟩ := hgeo a ha_geo
    have hlamS_lt : |lamS_fn β| < a / 32 := by
      change dist (lamS_fn β : ℂ) (pocketZ0 a ν) < 1 / 4 * ‖pocketZ0 a ν‖ at hdS
      have h1 : ‖(lamS_fn β : ℂ)‖ ≤ ‖(lamS_fn β : ℂ) - pocketZ0 a ν‖ + ‖pocketZ0 a ν‖ := by
        simpa only [sub_add_cancel] using norm_add_le ((lamS_fn β : ℂ) - pocketZ0 a ν) (pocketZ0 a ν)
      rw [Complex.norm_real, Real.norm_eq_abs] at h1
      rw [dist_eq_norm] at hdS
      linarith only [h1, hdS, hgeo1, ha]
    have hlamA_lt : |lamA_fn β| < a / 32 := by
      change |lamA_fn β| < 2 * a * pocketN0 / kumG (a / 2) at hdA
      linarith only [hdA, hgeo2, ha]
    have hlam1_gt : a / 2 < lam1_fn β := by
      change dist (lam1_fn β : ℂ) (a : ℂ) < a / 8 at hd1
      rw [dist_eq_norm] at hd1
      have h1 : (lam1_fn β : ℂ) - (a : ℂ) = ((lam1_fn β - a : ℝ) : ℂ) := by push_cast; ring
      rw [h1, Complex.norm_real, Real.norm_eq_abs] at hd1
      linarith [(abs_lt.mp hd1).1]
    have hSph : sphere (0 : ℂ) (a / 32) ⊆ nonEig 𝓛 := by
      intro z hz; rw [← hNE_five]; by_contra hnot
      have hzn : ‖z‖ = a / 32 := by simpa [mem_sphere, dist_zero_right] using hz
      have hre' : -(a / 32) ≤ z.re := by
        have := (abs_le.mp (Complex.abs_re_le_norm z)).1; linarith
      rcases (hexh z hre').mp hnot with rfl | rfl | rfl | rfl | rfl
      · rw [Complex.norm_real, Real.norm_eq_abs] at hzn; linarith
      · rw [Complex.norm_real, Real.norm_eq_abs] at hzn; linarith
      · rw [Complex.norm_real, Real.norm_eq_abs] at hzn; linarith [le_abs_self (lam1_fn β)]
      · rw [Complex.norm_real, Real.norm_eq_abs] at hzn; linarith [le_abs_self (lam2_fn β), h12]
      · rw [Complex.norm_real, Real.norm_eq_abs] at hzn; linarith [le_abs_self (lamF_fn β), h12, h2F]
    have hU_out : ∀ z : ℂ, |z.re| < a / 64 → a / 32 ≤ ‖z‖ → z ∈ nonEig 𝓛 := by
      intro z hre hzn; rw [← hNE_five]; by_contra hnot
      have hre' : -(a / 32) ≤ z.re := by linarith [(abs_lt.mp hre).1]
      rcases (hexh z hre').mp hnot with rfl | rfl | rfl | rfl | rfl
      · rw [Complex.norm_real, Real.norm_eq_abs] at hzn; linarith
      · rw [Complex.norm_real, Real.norm_eq_abs] at hzn; linarith
      · simp only [Complex.ofReal_re] at hre; linarith [(abs_lt.mp hre).2]
      · simp only [Complex.ofReal_re] at hre; linarith [(abs_lt.mp hre).2, h12]
      · simp only [Complex.ofReal_re] at hre; linarith [(abs_lt.mp hre).2, h12, h2F]
    have hPi_split : PiCen K K' ν β =
        rieszP R_five (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖) +
        rieszP R_five 0 (2 * a * pocketN0 / kumG (a / 2)) := by
      have h1 : PiCen K K' ν β = rieszP R_strip 0 (a / 32) :=
        (hriesz_congr (by positivity) hSph hR_strip).symm
      change rieszP R_strip 0 (a / 32) =
        rieszP R_strip (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖) +
        rieszP R_strip 0 (2 * a * pocketN0 / kumG (a / 2)) at hPcen_split
      rw [h1, hPcen_split]
      have hSpS' : sphere (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖) ⊆ nonEig 𝓛 := by
        rw [← hNE_five]; exact hSpS
      have hSpA' : sphere (0 : ℂ) (2 * a * pocketN0 / kumG (a / 2)) ⊆ nonEig 𝓛 := by
        rw [← hNE_five]; exact hSpA
      have hrS : 0 ≤ 1 / 4 * ‖pocketZ0 a ν‖ := by positivity
      have hrA : 0 ≤ 2 * a * pocketN0 / kumG (a / 2) := by
        have : 0 ≤ pocketN0 := by linarith [four_le_pocketN0]
        have : 0 < kumG (a / 2) := kumG_pos (by positivity)
        positivity
      exact congrArg₂ (· + ·)
        ((hriesz_congr hrS hSpS' hR_strip).trans (hriesz_congr hrS hSpS' hR_five).symm)
        ((hriesz_congr hrA hSpA' hR_strip).trans (hriesz_congr hrA hSpA' hR_five).symm)
    have hPi_bd : ‖PiCen K K' ν β‖ ≤ K_proj * (a + 1) ^ D_proj := by
      rw [hPi_split]
      refine (norm_add_le _ _).trans ?_
      change ‖rieszP R_five (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖)‖ +
          ‖rieszP R_five 0 (2 * a * pocketN0 / kumG (a / 2))‖ ≤ K_proj * (a + 1) ^ D_proj
      have hsum' : ‖rieszP R_five (pocketZ0 a ν) (1 / 4 * ‖pocketZ0 a ν‖)‖ +
          ‖rieszP R_five 0 (2 * a * pocketN0 / kumG (a / 2))‖ +
          ‖rieszP R_five (a : ℂ) (a / 8)‖ + ‖rieszP R_five (2 * (a : ℂ)) (a / 8)‖ ≤
          K_proj * (a + 1) ^ D_proj := hsum_proj
      have h1 : 0 ≤ ‖rieszP R_five (a : ℂ) (a / 8)‖ := norm_nonneg _
      have h2 : 0 ≤ ‖rieszP R_five (2 * (a : ℂ)) (a / 8)‖ := norm_nonneg _
      linarith only [hsum', h1, h2]
    have hQ_bd_raw : ‖QCen K K' ν β‖ ≤ K_Q * (a + 1) ^ D_proj := by
      rw [hKQ_eq]
      change ‖(1 : X2Space a →L[ℂ] X2Space a) - PiCen K K' ν β‖ ≤ _
      have h1 : ‖(1 : X2Space a →L[ℂ] X2Space a)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      have hA : (1 : ℝ) ≤ (a + 1) ^ D_proj := one_le_pow₀ ha1_pos
      calc ‖(1 : X2Space a →L[ℂ] X2Space a) - PiCen K K' ν β‖
          ≤ ‖(1 : X2Space a →L[ℂ] X2Space a)‖ + ‖PiCen K K' ν β‖ := norm_sub_le _ _
        _ ≤ 1 + K_proj * (a + 1) ^ D_proj := add_le_add h1 hPi_bd
        _ ≤ 1 * (a + 1) ^ D_proj + K_proj * (a + 1) ^ D_proj := add_le_add (by linarith) le_rfl
        _ = (1 + K_proj) * (a + 1) ^ D_proj := by ring
    refine ⟨⟨Pr_five, hPE_five, hPμ_five, hPF_five⟩, hSph, hU_out, hPi_bd, hQ_bd_raw, fun z hz => ?_⟩
    have hz_lt : |z.re| < a / 64 := by linarith
    have hσ : z.re ∈ Icc (-(a / 128)) (a / 128) := by
      have := abs_le.mp hz; exact ⟨by linarith, by linarith⟩
    have hbd : ‖SpecChain.reducedRes R_strip (a / 32) ((z.re : ℂ) + (z.im : ℂ) * I)‖ ≤
        K_strip * (a + 1) ^ D_strip * (a + |z.im|) ^ (-(3 / 4 : ℝ)) := (hRQ_strip_bd z.re hσ z.im).1
    have hzeq : (z.re : ℂ) + (z.im : ℂ) * I = z := Complex.re_add_im z
    have hRQ_st : SpecChain.reducedRes R_strip (a / 32) z = RQ K K' ν β z := by
      change SpecChain.reducedRes R_strip (a / 32) z = SpecChain.reducedRes (res K K' ν β) (a / 32) z
      unfold SpecChain.reducedRes
      by_cases hlt : ‖z‖ < a / 32
      · simp only [hlt, ↓reduceIte, cauchyRes]; congr 1
        exact circleIntegral.integral_congr (by positivity) fun w hw =>
          congrArg (fun T : X2Space a →L[ℂ] X2Space a => (w - z)⁻¹ • T) (hR_strip w (hSph hw))
      · simp only [hlt, ↓reduceIte]; push Not at hlt
        let P_st : X2Space a →L[ℂ] X2Space a := rieszP R_strip 0 (a / 32)
        exact (congrArg (fun T : X2Space a →L[ℂ] X2Space a => T * (1 - P_st))
          (hR_strip z (hU_out z hz_lt hlt))).trans
          (congrArg (fun T : X2Space a →L[ℂ] X2Space a => res K K' ν β z * (1 - T))
            (hriesz_congr (by positivity) hSph hR_strip))
    rw [hzeq, hRQ_st] at hbd
    have hpoly : K_strip * (a + 1) ^ D_strip ≤ N :=
      mul_le_mul hK_strip_le (pow_le_pow_right₀ ha1_pos hD_strip_le) (by positivity) (by linarith)
    exact hbd.trans (mul_le_mul_of_nonneg_right hpoly (Real.rpow_nonneg (by linarith [abs_nonneg z.im]) _))
  obtain ⟨hPr_ex, hSph, hU_out, hPi_bd, hQ_bd_raw, hRQ_ord_low⟩ := hcore
  obtain ⟨hPE0, hPμ0, hPF0⟩ := prof_spec hPr_ex
  have hPi_N : ‖PiCen K K' ν β‖ ≤ N :=
    hPi_bd.trans (mul_le_mul hK_proj_le (pow_le_pow_right₀ ha1_pos hD_proj_le) (by positivity) (by linarith))
  have hQ_N : ‖QCen K K' ν β‖ ≤ N :=
    hQ_bd_raw.trans (mul_le_mul hK_Q_le (pow_le_pow_right₀ ha1_pos hD_proj_le) (by positivity) (by linarith))
  obtain ⟨hRQ_diff, hRQ_deriv, -, -⟩ := RQ_strip_identities ha hν1 hν2.le hSph hU_out
  obtain ⟨HR0, hRd0, -, -, -⟩ := res_spec K K' ν β ha hν1 hν2.le
  have hRQ_eq_nonEig : ∀ z ∈ nonEig 𝓛, RQ K K' ν β z = res K K' ν β z * QCen K K' ν β :=
    fun z hz => SpecChain.reducedRes_eq_mul_Q HR0 (by positivity) hSph (hRd0.continuousOn.mono hSph) hz
  -- Block 2: `burnOp` and `FD` from `hdir`
  have hdir_block :
      ‖burnOp K K' ν β‖ ≤ 240 * (a + 1) ^ 2 * P ∧
      (∀ z : ℂ, |z.re| < a / 64 → ∀ u : (ouDomain ha).prod (ouDomain ha),
        FD K K' ν β z (u : X2Space a) = RQ K K' ν β z (dilPair ha u)) ∧
      (∀ z : ℂ, |z.re| < a / 64 → HasDerivAt (FD K K' ν β) (-(RQ K K' ν β z * FD K K' ν β z)) z) ∧
      (∀ z : ℂ, |z.re| < a / 64 →
        ‖FD K K' ν β z‖ ≤ (N / a) *
          (‖QCen K K' ν β‖ + (a + ‖z‖) * ‖RQ K K' ν β z‖ +
            P * ‖(RQ K K' ν β z).comp (burnOp K K' ν β)‖)) := by
    obtain ⟨Pd, hH⟩ := hdir β hβ_dir ν hν1 hν2
    obtain ⟨_, hPd_le, -, -, -, hburn_Pd, -⟩ :=
      directHyp_mult_bounds hν1 hν2 hCq.le hH hPE0 hPF0 hPμ0
    have hburn_raw : ‖burnOp K K' ν β‖ ≤ 240 * (a + 1) ^ 2 * P := by
      have ha2 : a ^ 2 ≤ (a + 1) ^ 2 := pow_le_pow_left₀ ha.le (by linarith) 2
      calc ‖burnOp K K' ν β‖ ≤ 2 * Pd := hburn_Pd
        _ ≤ 2 * (120 * a ^ 2 * P) := mul_le_mul_of_nonneg_left hPd_le (by norm_num)
        _ = 240 * a ^ 2 * P := by ring
        _ ≤ 240 * (a + 1) ^ 2 * P :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha2 (by norm_num)) hP0.le
    obtain ⟨hFD_ext, hFD_deriv, hFD_gr⟩ :=
      FD_spec_and_graph_strip ha hν1 hν2 hCq.le hH hPr_ex hSph hU_out
    refine ⟨hburn_raw, hFD_ext, hFD_deriv, fun z hz => (hFD_gr z hz).trans ?_⟩
    have hpoly : 5 * 10 ^ 6 * (1 + Cq) * (a + 1) ^ 9 ≤ N :=
      mul_le_mul hK_fd_le (pow_le_pow_right₀ ha1_pos hD_9_le) (by positivity) (by linarith)
    have hrhs_nn : 0 ≤ ‖QCen K K' ν β‖ + (a + ‖z‖) * ‖RQ K K' ν β z‖ +
        P * ‖(RQ K K' ν β z).comp (burnOp K K' ν β)‖ :=
      add_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg (add_nonneg ha.le (norm_nonneg _)) (norm_nonneg _)))
        (mul_nonneg hP0.le (norm_nonneg _))
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpoly ha.le) hrhs_nn
  obtain ⟨hburn_raw, hFD_ext, hFD_deriv, hFD_gr_N⟩ := hdir_block
  have hburn_N : ‖burnOp K K' ν β‖ ≤ N * P :=
    hburn_raw.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hK_240_le (pow_le_pow_right₀ ha1_pos hD_2_le) (by positivity) (by linarith)) hP0.le)
  -- Block 3: high-frequency ordinary and burning bounds from `hhi`
  have hhi_block :
      (∀ z : ℂ, |z.re| ≤ (1 / 128 : ℝ) * a → 7200 * P ^ 2 ≤ a + |z.im| →
        ‖RQ K K' ν β z‖ ≤ N / (a + |z.im|)) ∧
      (∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a → 7200 * P ^ 2 ≤ a + |z.im| →
        ‖(RQ K K' ν β z).comp (burnOp K K' ν β)‖ ≤ N * P / (a + |z.im|)) := by
    obtain ⟨_, Pr_hi, _, hPE_hi, hPF_hi, hPμ_hi, _, R_hi, HR_hi, hhi_z⟩ := hhi β hβ_hi ν hνI
    obtain ⟨_, hNE_hi, hR_hi⟩ := res_eq_of_isResolventOn ha hν1 hν2.le hPE_hi hPμ_hi hPF_hi HR_hi
    have hres_hi : ∀ z : ℂ, |z.re| ≤ (1 / 128 : ℝ) * a → 7200 * P ^ 2 ≤ a + |z.im| →
        z ∈ nonEig 𝓛 ∧ ‖res K K' ν β z‖ ≤ 16 / (a + |z.im|) := fun z hre hhi_R => by
      have ha_le_P2 : a ≤ P ^ 2 := ha_le_P.trans (le_self_pow₀ hP1 (by norm_num))
      have him_ge : 3600 * P ^ 2 ≤ |z.im| := by linarith [sq_nonneg P]
      have hre_im : |z.re| ≤ |z.im| / 4 := by linarith
      obtain ⟨hz_hi, hRhi_bd, -⟩ := hhi_z z him_ge hre_im
      have hzL : z ∈ nonEig 𝓛 := by rwa [← hNE_hi]
      have hR_bd : ‖res K K' ν β z‖ ≤ 8 / |z.im| := by rwa [← hR_hi z hzL]
      have hR0 : 0 < a + |z.im| := by linarith [abs_nonneg z.im]
      have him0 : 0 < |z.im| := by linarith [sq_nonneg P, hP0]
      exact ⟨hzL, hR_bd.trans (by rw [div_le_div_iff₀ him0 hR0]; linarith)⟩
    refine ⟨fun z hre hhi_R => ?_, fun z hre hhi_R => ?_⟩
    · obtain ⟨hzL, hR16⟩ := hres_hi z hre hhi_R
      have hR0 : 0 < a + |z.im| := by linarith [abs_nonneg z.im]
      rw [hRQ_eq_nonEig z hzL]
      calc ‖res K K' ν β z * QCen K K' ν β‖ ≤ ‖res K K' ν β z‖ * ‖QCen K K' ν β‖ := norm_mul_le _ _
        _ ≤ (16 / (a + |z.im|)) * (K_Q * (a + 1) ^ D_proj) :=
            mul_le_mul hR16 hQ_bd_raw (norm_nonneg _) (by positivity)
        _ = (16 * K_Q * (a + 1) ^ D_proj) / (a + |z.im|) := by ring
        _ ≤ N / (a + |z.im|) := div_le_div_of_nonneg_right
            (mul_le_mul hK_hi_ord_le (pow_le_pow_right₀ ha1_pos hD_proj_le) (by positivity) (by linarith)) hR0.le
    · obtain ⟨hzL, hR16⟩ := hres_hi z (by linarith) hhi_R
      have hR0 : 0 < a + |z.im| := by linarith [abs_nonneg z.im]
      calc ‖(RQ K K' ν β z).comp (burnOp K K' ν β)‖
          ≤ ‖RQ K K' ν β z‖ * ‖burnOp K K' ν β‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (16 * K_Q * (a + 1) ^ D_proj / (a + |z.im|)) * (240 * (a + 1) ^ 2 * P) := by
            refine mul_le_mul ?_ hburn_raw (norm_nonneg _) (by positivity)
            rw [hRQ_eq_nonEig z hzL]
            calc ‖res K K' ν β z * QCen K K' ν β‖ ≤ ‖res K K' ν β z‖ * ‖QCen K K' ν β‖ := norm_mul_le _ _
              _ ≤ (16 / (a + |z.im|)) * (K_Q * (a + 1) ^ D_proj) :=
                  mul_le_mul hR16 hQ_bd_raw (norm_nonneg _) (by positivity)
              _ = 16 * K_Q * (a + 1) ^ D_proj / (a + |z.im|) := by ring
        _ = (16 * K_Q * 240 * (a + 1) ^ (D_proj + 2)) * P / (a + |z.im|) := by rw [pow_add]; ring
        _ ≤ N * P / (a + |z.im|) := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul hK_hi_burn_le (pow_le_pow_right₀ ha1_pos hD_proj2_le) (by positivity) (by linarith))
              hP0.le) hR0.le
  exact ⟨ha, ha1, hP1, ha_le_P, ha_le_P_half, hPE0, hSph, hU_out, hRQ_eq_nonEig,
    hRQ_diff, hRQ_deriv, hPi_N, hQ_bd_raw, hQ_N, hburn_raw, hburn_N,
    hRQ_ord_low, hhi_block.1, hhi_block.2, hFD_ext, hFD_deriv, hFD_gr_N⟩

set_option maxHeartbeats 2000000 in
private lemma family_burn_low_bands {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') :
    ∃ ε₃ : ℝ, 0 < ε₃ ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε₃ →
        ∀ (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (K_Q : ℝ) (D_Q : ℕ), 1 ≤ K_Q →
        ∃ KN : ℝ, ∃ DN : ℕ, ∃ β₀ : ℝ, 1 ≤ KN ∧
          ∀ β ≥ β₀,
            ∀ (ha : 0 < famA K K' ν β),
              let a := famA K K' ν β
              let P := famP K K' ν β
              let 𝓛 := lin K K' ν β ha hν1 hν2.le
              let N := KN * (a + 1) ^ DN
              (prof K K' ν β).E = profE K K' β ν (mZero K K' β ν) →
              sphere (0 : ℂ) (a / 32) ⊆ nonEig 𝓛 →
              (∀ z : ℂ, |z.re| < a / 64 → a / 32 ≤ ‖z‖ → z ∈ nonEig 𝓛) →
              (∀ z ∈ nonEig 𝓛, RQ K K' ν β z = res K K' ν β z * QCen K K' ν β) →
              ‖QCen K K' ν β‖ ≤ K_Q * (a + 1) ^ D_Q →
              ‖burnOp K K' ν β‖ ≤ 240 * (a + 1) ^ 2 * P →
              ∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a → a + |z.im| ≤ 7200 * P ^ 2 →
                ‖(RQ K K' ν β z).comp (burnOp K K' ν β)‖ ≤ N * (a + |z.im|) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨ε₃, hε₃, hub_all⟩ := BurnRows.upperbridgev4_inverse_family hF
  refine ⟨ε₃, hε₃, fun {ν} hL1 hL2 hν1 hν2 K_Q D_Q hKQ1 => ?_⟩
  obtain ⟨_, _, ε_cone, _, C_ub, β_ub, hε_cone, hε_cone16, _, hCub, hub⟩ :=
    hub_all hL1 hL2 (Cstar := 14400) (by norm_num)
  obtain ⟨A₀, C_int, D_int, _, β_int, hA₀, hCint, hDint, _, hint⟩ :=
    BurnRows.burninterv4_theorem_family hF hν1 hν2 (ρ := 1 / 32) (M := 1)
      (by norm_num) le_rfl (by norm_num)
      internalPinOmega_continuous internalPinOmega_support internalPinOmega_integral_ne_zero
  obtain ⟨B_tr, C_tr, D_tr, β_tr, hBtr, hCtr, hDtr, htr⟩ :=
    BurnRows.burntransitionv4_rows_family hF hν1 hν2 (c_strip := 1 / 32) (Astar := A₀)
      (ρ := 1 / 32) (M := 1) (by norm_num) le_rfl (by linarith) (by norm_num) le_rfl (by norm_num)
      internalPinOmega_continuous internalPinOmega_support internalPinOmega_integral_ne_zero
  let B_cmp : ℝ := max B_tr 2
  have hBcmp1 : 1 < B_cmp := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  obtain ⟨C_cmp, D_cmp, β_cmp, hCcmp, hDcmp, hcmp⟩ :=
    BurnRows.burncompactv4_rows_family hF hν1 hν2 hBcmp1 (ρ := 1 / 32) (γ := 1 / 1024) (M := 1)
      (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
      internalPinOmega_continuous internalPinOmega_support internalPinOmega_integral_ne_zero
  let C_geom : ℝ := max 100 (10 ^ 5 / ε_cone)
  obtain ⟨A_exp, -, hAexp⟩ := eventually_mul_pow_le_exp_quarter 13 C_geom
  obtain ⟨β_large, hlarge⟩ := family_a_mu_large hF (max A_exp 1000) (μ₀ := 1) one_pos
  obtain ⟨KN, DN, hKN_eq, hDN_eq⟩ : ∃ (kn : ℝ) (dn : ℕ),
      kn = max (max 1 (Real.sqrt (B_cmp + 1) * C_cmp))
        (max (2 * max C_tr C_int) (10 ^ 5 * C_ub * K_Q * 240)) ∧
      dn = max (max (Nat.ceil D_cmp) (Nat.ceil D_tr))
        (max (Nat.ceil D_int) (D_Q + 26)) := ⟨_, _, rfl, rfl⟩
  have hKN1 : 1 ≤ KN := by rw [hKN_eq]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hK_cmp_le : Real.sqrt (B_cmp + 1) * C_cmp ≤ KN := by
    rw [hKN_eq]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hK_tr_le : 2 * C_tr ≤ KN := by
    rw [hKN_eq]
    have h1 : 2 * C_tr ≤ 2 * max C_tr C_int := by linarith [le_max_left C_tr C_int]
    exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hK_int_le : 2 * C_int ≤ KN := by
    rw [hKN_eq]
    have h1 : 2 * C_int ≤ 2 * max C_tr C_int := by linarith [le_max_right C_tr C_int]
    exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hK_ub_le : 400 * C_ub * K_Q * 240 ≤ KN := by
    rw [hKN_eq]
    have h1 : 400 * C_ub * K_Q * 240 ≤ 10 ^ 5 * C_ub * K_Q * 240 := by
      have hnn : 0 ≤ C_ub * K_Q * 240 := by positivity
      calc 400 * C_ub * K_Q * 240 = 400 * (C_ub * K_Q * 240) := by ring
        _ ≤ 10 ^ 5 * (C_ub * K_Q * 240) := mul_le_mul_of_nonneg_right (by norm_num) hnn
        _ = 10 ^ 5 * C_ub * K_Q * 240 := by ring
    exact h1.trans ((le_max_right _ _).trans (le_max_right _ _))
  have hD_cmp_le : Nat.ceil D_cmp ≤ DN := by rw [hDN_eq]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hD_tr_le : Nat.ceil D_tr ≤ DN := by rw [hDN_eq]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hD_int_le : Nat.ceil D_int ≤ DN := by rw [hDN_eq]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hD_ub_le : D_Q + 26 ≤ DN := by rw [hDN_eq]; exact (le_max_right _ _).trans (le_max_right _ _)
  let β₀ : ℝ := max (max β_ub β_int) (max (max β_tr β_cmp) β_large)
  refine ⟨KN, DN, β₀, hKN1, fun β hβ ha hPE0 hSph hU_out hRQ_eq_nonEig hQ_bd_raw hburn_raw => ?_⟩
  have hβ_ub : β_ub ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans hβ
  have hβ_int : β_int ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ
  have hβ_tr : β_tr ≤ β := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ
  have hβ_cmp : β_cmp ≤ β := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβ
  have hβ_large : β_large ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ
  obtain ⟨ha_lg, -, -⟩ := hlarge β hβ_large ν ⟨hν1, hν2.le⟩
  let a : ℝ := famA K K' ν β
  let P : ℝ := famP K K' ν β
  let 𝓛 := lin K K' ν β ha hν1 hν2.le
  let N := KN * (a + 1) ^ DN
  have ha_exp : A_exp ≤ a := (le_max_left A_exp 1000).trans ha_lg
  have ha1000 : 1000 ≤ a := (le_max_right A_exp 1000).trans ha_lg
  have ha1 : 1 ≤ a := by linarith
  have ha1_pos : 1 ≤ a + 1 := by linarith
  have hP_exp : Real.exp (a / 2) ≤ P := by
    have h1 : Real.sqrt a * Real.exp (a / 2) ≤ P := (Pstar_bounds ha1).1
    have h2 : (1 : ℝ) ≤ Real.sqrt a := Real.one_le_sqrt.mpr ha1
    calc Real.exp (a / 2) = 1 * Real.exp (a / 2) := (one_mul _).symm
      _ ≤ Real.sqrt a * Real.exp (a / 2) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ ≤ P := h1
  have hP1 : 1 ≤ P := (Real.one_le_exp (by positivity)).trans hP_exp
  have hP0 : 0 < P := by linarith
  have hCgeom_a13 : C_geom * a ^ 13 ≤ Real.exp (a / 4) := hAexp a ha_exp
  have hriesz_congr : ∀ {R' : ℂ → X2Space a →L[ℂ] X2Space a} {c : ℂ} {r : ℝ},
      0 ≤ r → sphere c r ⊆ nonEig 𝓛 → (∀ w ∈ nonEig 𝓛, R' w = res K K' ν β w) →
      rieszP R' c r = rieszP (res K K' ν β) c r := fun {R' c r} hr hS hEq => by
    unfold rieszP cInt; congr 1
    exact circleIntegral.integral_congr hr fun w hw => by rw [hEq w (hS hw)]
  -- Band 1: compact strip
  have hburn_band1 : ∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a → |z.im| ≤ B_cmp * a →
      ∀ h : XSpace a, ‖RQ K K' ν β z (burnOp K K' ν β h)‖ ≤ N * (a + |z.im|) ^ (-(1 / 2 : ℝ)) * ‖h‖ := by
    obtain ⟨_, Pr_cmp, R_cmp, _, _, hPE_cmp, hPμ_cmp, hPF_cmp, HR_cmp, _, _, _, _, _, _, _, _, _, hcmp_z⟩ :=
      hcmp β hβ_cmp
    obtain ⟨_, _, hR_cmp⟩ := res_eq_of_isResolventOn ha hν1 hν2.le hPE_cmp hPμ_cmp hPF_cmp HR_cmp
    intro z hre hC1 h
    set R : ℝ := a + |z.im|
    have hR0 : 0 < R := by linarith [abs_nonneg z.im]
    have hz_lt : |z.re| < a / 64 := by linarith
    have h0 := (hcmp_z z hre hC1 0 (by omega) h).1
    rw [iteratedDeriv_zero] at h0
    have hRQ_cmp : SpecChain.reducedRes R_cmp (1 / 32 * a) z = RQ K K' ν β z := by
      rw [show (1 / 32 : ℝ) * a = a / 32 by ring]
      change SpecChain.reducedRes R_cmp (a / 32) z = SpecChain.reducedRes (res K K' ν β) (a / 32) z
      unfold SpecChain.reducedRes
      by_cases hlt : ‖z‖ < a / 32
      · simp only [hlt, ↓reduceIte, cauchyRes]; congr 1
        exact circleIntegral.integral_congr (by positivity) fun w hw =>
          congrArg (fun T : X2Space a →L[ℂ] X2Space a => (w - z)⁻¹ • T) (hR_cmp w (hSph hw))
      · simp only [hlt, ↓reduceIte]; push Not at hlt
        let P_cmp : X2Space a →L[ℂ] X2Space a := rieszP R_cmp 0 (a / 32)
        exact (congrArg (fun T : X2Space a →L[ℂ] X2Space a => T * (1 - P_cmp))
          (hR_cmp z (hU_out z hz_lt hlt))).trans
          (congrArg (fun T : X2Space a →L[ℂ] X2Space a => res K K' ν β z * (1 - T))
            (hriesz_congr (by positivity) hSph hR_cmp))
    have heq_f : SpecChain.reducedRes R_cmp (1 / 32 * a) z (R10.burnSource (a := a) ν Pr_cmp h) =
        RQ K K' ν β z (burnOp K K' ν β h) := by
      rw [hRQ_cmp]
      exact congrArg (fun S => RQ K K' ν β z (S h))
        (burnSource_congr_E (a := a) (ν := ν) (hPE_cmp.trans hPE0.symm))
    have hR_le : R ≤ (B_cmp + 1) * a := by linarith
    have ha_rpow : a ^ (-(0 : ℝ) - 1 / 2) ≤ Real.sqrt (B_cmp + 1) * R ^ (-(1 / 2 : ℝ)) := by
      have h1 : ((B_cmp + 1) * a) ^ (-(1 / 2 : ℝ)) ≤ R ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hR0 hR_le (by norm_num)
      have h2 : ((B_cmp + 1) * a) ^ (-(1 / 2 : ℝ)) =
          (Real.sqrt (B_cmp + 1))⁻¹ * a ^ (-(1 / 2 : ℝ)) := by
        rw [Real.mul_rpow (by linarith) ha.le, Real.rpow_neg (by linarith), Real.sqrt_eq_rpow]
      rw [h2] at h1
      have hsq_pos : 0 < Real.sqrt (B_cmp + 1) := Real.sqrt_pos.mpr (by linarith)
      have h3 := mul_le_mul_of_nonneg_left h1 hsq_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hsq_pos.ne', one_mul] at h3
      simpa using h3
    have haD : a ^ D_cmp ≤ (a + 1) ^ DN :=
      (rpow_le_add_one_natPow ha1 hDcmp).trans (pow_le_pow_right₀ ha1_pos hD_cmp_le)
    have h0' : ‖RQ K K' ν β z (burnOp K K' ν β h)‖ ≤ C_cmp * a ^ D_cmp * a ^ (-(0 : ℝ) - 1 / 2) * ‖h‖ :=
      (congrArg norm heq_f.symm).trans_le h0
    calc ‖RQ K K' ν β z (burnOp K K' ν β h)‖
        ≤ C_cmp * a ^ D_cmp * a ^ (-(0 : ℝ) - 1 / 2) * ‖h‖ := h0'
      _ ≤ C_cmp * (a + 1) ^ DN * (Real.sqrt (B_cmp + 1) * R ^ (-(1 / 2 : ℝ))) * ‖h‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left haD hCcmp) ha_rpow
              (Real.rpow_nonneg ha.le _) (by positivity)) (norm_nonneg h)
      _ = (Real.sqrt (B_cmp + 1) * C_cmp) * (a + 1) ^ DN * R ^ (-(1 / 2 : ℝ)) * ‖h‖ := by ring
      _ ≤ N * R ^ (-(1 / 2 : ℝ)) * ‖h‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hK_cmp_le (by positivity)) (Real.rpow_nonneg hR0.le _))
            (norm_nonneg h)
  -- Band 2: transition
  have hburn_band2 : ∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a → B_cmp * a < |z.im| → ‖z‖ ≤ A₀ * a ^ 2 →
      ∀ h : XSpace a, ‖RQ K K' ν β z (burnOp K K' ν β h)‖ ≤ N * (a + |z.im|) ^ (-(1 / 2 : ℝ)) * ‖h‖ := by
    obtain ⟨_, Pr_tr, R_tr, _, _, _, _, hPE_tr, hPμ_tr, hPF_tr, HR_tr, _, _, _, _, _,
      _, _, _, _, _, _, _, htr_z⟩ := htr β hβ_tr
    obtain ⟨_, hNE_tr, hR_tr⟩ := res_eq_of_isResolventOn ha hν1 hν2.le hPE_tr hPμ_tr hPF_tr HR_tr
    intro z hre hC1 hC2 h
    set R : ℝ := a + |z.im|
    have hR0 : 0 < R := by linarith [abs_nonneg z.im]
    have hzn_ge_B : B_cmp * a ≤ ‖z‖ := le_trans hC1.le (Complex.abs_im_le_norm z)
    have hzn_ge_halfR : R / 2 ≤ ‖z‖ := by
      have h2a : 2 * a ≤ B_cmp * a := mul_le_mul_of_nonneg_right (le_max_right B_tr 2) ha.le
      have h1 : a ≤ |z.im| := by linarith
      have h2 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
      linarith
    have hzn_pos : 0 < ‖z‖ := by linarith
    have hzn_rpow : ‖z‖ ^ (-(1 / 2 : ℝ)) ≤ 2 * R ^ (-(1 / 2 : ℝ)) := by
      have h1 : ‖z‖ ^ (-(1 / 2 : ℝ)) ≤ (R / 2) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hzn_ge_halfR (by norm_num)
      have h2 : (R / 2) ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ (1 / 2 : ℝ) * R ^ (-(1 / 2 : ℝ)) := by
        rw [Real.div_rpow hR0.le (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv, mul_comm]
      have h2le : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans (le_of_eq (Real.rpow_one 2))
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg hR0.le _))
    have hre_tr : -((1 / 32 : ℝ) / 2 * a) ≤ z.re := by linarith [(abs_le.mp hre).1]
    have hlo_tr : B_tr * a ≤ ‖z‖ :=
      (mul_le_mul_of_nonneg_right (le_max_left B_tr 2) ha.le).trans hzn_ge_B
    obtain ⟨hz_tr, _, htr_j⟩ := htr_z z hre_tr hlo_tr hC2
    have h0 := (htr_j 0 (by omega) h).2.1.1
    rw [iteratedDeriv_zero, pow_zero, div_one] at h0
    have hzL : z ∈ nonEig 𝓛 := by rwa [← hNE_tr]
    let R_tr' : ℂ → X2Space a →L[ℂ] X2Space a := R_tr
    have hP_tr : rieszP R_tr' 0 (1 / 32 * a) = PiCen K K' ν β := by
      rw [show (1 / 32 : ℝ) * a = a / 32 by ring]
      exact hriesz_congr (by positivity) hSph hR_tr
    have heq_f : R_tr' z (((1 : X2Space a →L[ℂ] X2Space a) - rieszP R_tr' 0 (1 / 32 * a))
          (R10.burnSource (a := a) ν Pr_tr h)) =
        RQ K K' ν β z (burnOp K K' ν β h) := by
      have h1 : R_tr' z = res K K' ν β z := hR_tr z hzL
      have h2 : (1 : X2Space a →L[ℂ] X2Space a) - rieszP R_tr' 0 (1 / 32 * a) = QCen K K' ν β := by
        change (1 : X2Space a →L[ℂ] X2Space a) - rieszP R_tr' 0 (1 / 32 * a) =
          (1 : X2Space a →L[ℂ] X2Space a) - PiCen K K' ν β
        rw [hP_tr]
      have h3 : R10.burnSource (a := a) ν Pr_tr = burnOp K K' ν β :=
        burnSource_congr_E (a := a) (ν := ν) (hPE_tr.trans hPE0.symm)
      rw [hRQ_eq_nonEig z hzL]
      change R_tr' z (((1 : X2Space a →L[ℂ] X2Space a) - rieszP R_tr' 0 (1 / 32 * a))
        (R10.burnSource (a := a) ν Pr_tr h)) = res K K' ν β z (QCen K K' ν β (burnOp K K' ν β h))
      rw [h1, h2, h3]
    have h0' : ‖RQ K K' ν β z (burnOp K K' ν β h)‖ ≤ C_tr * a ^ D_tr * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖ :=
      (congrArg norm heq_f.symm).trans_le h0
    have haD : a ^ D_tr ≤ (a + 1) ^ DN :=
      (rpow_le_add_one_natPow ha1 hDtr).trans (pow_le_pow_right₀ ha1_pos hD_tr_le)
    calc ‖RQ K K' ν β z (burnOp K K' ν β h)‖
        ≤ C_tr * a ^ D_tr * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖ := h0'
      _ ≤ C_tr * (a + 1) ^ DN * (2 * R ^ (-(1 / 2 : ℝ))) * ‖h‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left haD hCtr.le) hzn_rpow
              (Real.rpow_nonneg hzn_pos.le _) (by positivity)) (norm_nonneg h)
      _ = (2 * C_tr) * (a + 1) ^ DN * R ^ (-(1 / 2 : ℝ)) * ‖h‖ := by ring
      _ ≤ N * R ^ (-(1 / 2 : ℝ)) * ‖h‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hK_tr_le (by positivity)) (Real.rpow_nonneg hR0.le _))
            (norm_nonneg h)
  -- Bands 3 & 4: intermediate sector + upper bridge
  have hburn_band34 : ∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a → B_cmp * a < |z.im| →
      A₀ * a ^ 2 < ‖z‖ → a + |z.im| ≤ 7200 * P ^ 2 →
      ∀ h : XSpace a, ‖RQ K K' ν β z (burnOp K K' ν β h)‖ ≤ N * (a + |z.im|) ^ (-(1 / 2 : ℝ)) * ‖h‖ := by
    obtain ⟨_, Pr_int, R_int, Ps_int, hPs_int0, _, _, hPE_int, hPμ_int, hPF_int, HR_int, _, _,
      hmax_int, _, hP_2Ps_int, _, _, _, _, _, _, _, hint_z, _⟩ := hint β hβ_int
    obtain ⟨_, Pr_ub, _, _, R_ub, Ps_ub, _, hPE_ub, hPμ_ub, _, hPF_ub, _, _, HR_ub, _, _,
      hmax_ub, hub_z⟩ := hub β hβ_ub
    obtain ⟨_, hNE_int, hR_int⟩ := res_eq_of_isResolventOn ha hν1 hν2.le hPE_int hPμ_int hPF_int HR_int
    obtain ⟨_, hNE_ub, hR_ub⟩ := res_eq_of_isResolventOn ha hν1 hν2.le hPE_ub hPμ_ub hPF_ub HR_ub
    have hPs_eq_ub_int : Ps_ub = Ps_int := by
      obtain ⟨ξ1, hξ1, hm1, heq1⟩ := hmax_ub
      obtain ⟨ξ2, hξ2, hm2, heq2⟩ := hmax_int
      rw [heq1, heq2]; unfold asmP; rw [le_antisymm (hm2 ξ1 hξ1) (hm1 ξ2 hξ2)]
    intro z hre hC1 hC2 hR_hi h
    set R : ℝ := a + |z.im|
    have hR0 : 0 < R := by linarith [abs_nonneg z.im]
    have hzn_ge_halfR : R / 2 ≤ ‖z‖ := by
      have h2a : 2 * a ≤ B_cmp * a := mul_le_mul_of_nonneg_right (le_max_right B_tr 2) ha.le
      have h1 : a ≤ |z.im| := by linarith
      have h2 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
      linarith
    have hzn_pos : 0 < ‖z‖ := by linarith
    by_cases hC3 : ‖z‖ ≤ Ps_int ^ 2 / a ^ 12
    · have hzn_rpow : ‖z‖ ^ (-(1 / 2 : ℝ)) ≤ 2 * R ^ (-(1 / 2 : ℝ)) := by
        have h1 : ‖z‖ ^ (-(1 / 2 : ℝ)) ≤ (R / 2) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hzn_ge_halfR (by norm_num)
        have h2 : (R / 2) ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ (1 / 2 : ℝ) * R ^ (-(1 / 2 : ℝ)) := by
          rw [Real.div_rpow hR0.le (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv,
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv, mul_comm]
        have h2le : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 :=
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans (le_of_eq (Real.rpow_one 2))
        rw [h2] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg hR0.le _))
      have hre_int : -(1 / 192 * ‖z‖) ≤ z.re := by
        have h1 : a ≤ ‖z‖ := by
          have h1a : a ≤ a ^ 2 := le_self_pow₀ ha1 (by norm_num)
          have h1b : a ^ 2 ≤ A₀ * a ^ 2 := le_mul_of_one_le_left (sq_nonneg a) (by linarith)
          exact (h1a.trans h1b).trans hC2.le
        linarith [(abs_le.mp hre).1]
      obtain ⟨hz_int, _, hint_h⟩ := hint_z z hre_int hC2.le hC3
      have h0 := (hint_h h).2.1.1
      have hzL : z ∈ nonEig 𝓛 := by rwa [← hNE_int]
      let R_int' : ℂ → X2Space a →L[ℂ] X2Space a := R_int
      have hP_int : rieszP R_int' 0 (1 / 32 * a) = PiCen K K' ν β := by
        rw [show (1 / 32 : ℝ) * a = a / 32 by ring]
        exact hriesz_congr (by positivity) hSph hR_int
      have heq_f : R_int' z (((1 : X2Space a →L[ℂ] X2Space a) - rieszP R_int' 0 (1 / 32 * a))
            (R10.burnSource (a := a) ν Pr_int h)) =
          RQ K K' ν β z (burnOp K K' ν β h) := by
        have h1 : R_int' z = res K K' ν β z := hR_int z hzL
        have h2 : (1 : X2Space a →L[ℂ] X2Space a) - rieszP R_int' 0 (1 / 32 * a) = QCen K K' ν β := by
          change (1 : X2Space a →L[ℂ] X2Space a) - rieszP R_int' 0 (1 / 32 * a) =
            (1 : X2Space a →L[ℂ] X2Space a) - PiCen K K' ν β
          rw [hP_int]
        have h3 : R10.burnSource (a := a) ν Pr_int = burnOp K K' ν β :=
          burnSource_congr_E (a := a) (ν := ν) (hPE_int.trans hPE0.symm)
        rw [hRQ_eq_nonEig z hzL]
        change R_int' z (((1 : X2Space a →L[ℂ] X2Space a) - rieszP R_int' 0 (1 / 32 * a))
          (R10.burnSource (a := a) ν Pr_int h)) = res K K' ν β z (QCen K K' ν β (burnOp K K' ν β h))
        rw [h1, h2, h3]
      have h0' : ‖RQ K K' ν β z (burnOp K K' ν β h)‖ ≤ C_int * a ^ D_int * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖ :=
        (congrArg norm heq_f.symm).trans_le h0
      have haD : a ^ D_int ≤ (a + 1) ^ DN :=
        (rpow_le_add_one_natPow ha1 hDint).trans (pow_le_pow_right₀ ha1_pos hD_int_le)
      calc ‖RQ K K' ν β z (burnOp K K' ν β h)‖
          ≤ C_int * a ^ D_int * ‖z‖ ^ (-(1 / 2 : ℝ)) * ‖h‖ := h0'
        _ ≤ C_int * (a + 1) ^ DN * (2 * R ^ (-(1 / 2 : ℝ))) * ‖h‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left haD hCint.le) hzn_rpow
                (Real.rpow_nonneg hzn_pos.le _) (by positivity)) (norm_nonneg h)
        _ = (2 * C_int) * (a + 1) ^ DN * R ^ (-(1 / 2 : ℝ)) * ‖h‖ := by ring
        _ ≤ N * R ^ (-(1 / 2 : ℝ)) * ‖h‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hK_int_le (by positivity)) (Real.rpow_nonneg hR0.le _))
              (norm_nonneg h)
    · push Not at hC3
      have hlo_ub : Ps_ub ^ 2 / (8 * a ^ 12) ≤ ‖z‖ := by
        rw [hPs_eq_ub_int]
        have h1 : Ps_int ^ 2 / (8 * a ^ 12) ≤ Ps_int ^ 2 / a ^ 12 :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [pow_pos ha 12])
        linarith
      have hhi_ub : ‖z‖ ≤ 2 * 14400 * Ps_ub ^ 2 := by
        rw [hPs_eq_ub_int]
        have hzn_le_R : ‖z‖ ≤ R := (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith)
        have hP2_le : P ^ 2 ≤ 4 * Ps_int ^ 2 :=
          (pow_le_pow_left₀ hP0.le hP_2Ps_int 2).trans_eq (by ring)
        linarith
      have hP_2Ps : P ≤ 2 * Ps_int := hP_2Ps_int
      have hcone_ub : |z.re| ≤ ε_cone * |z.im| := by
        have hPs_lb : Real.exp (a / 2) / 2 ≤ Ps_int := by linarith
        have h1 : (10 ^ 5 / ε_cone) * a ^ 13 ≤ Real.exp (a / 4) :=
          (mul_le_mul_of_nonneg_right (le_max_right 100 _) (pow_nonneg ha.le 13)).trans hCgeom_a13
        have h2 : (10 ^ 5 / ε_cone) * a ^ 13 ≤ Real.exp (a / 2) :=
          h1.trans (Real.exp_le_exp.mpr (by linarith))
        have h3 : (10 ^ 5 / ε_cone) * a ^ 13 ≤ Ps_int ^ 2 := by
          have h5 : (Real.exp (a / 2) / 2) ^ 2 ≤ Ps_int ^ 2 := pow_le_pow_left₀ (by positivity) hPs_lb 2
          have h6 : 4 * Real.exp (a / 2) ≤ Real.exp (a / 2) ^ 2 := by
            have he4 : 4 ≤ Real.exp (a / 2) := by have := Real.add_one_le_exp (a / 2); linarith
            exact (mul_le_mul_of_nonneg_right he4 (Real.exp_pos _).le).trans_eq (sq _).symm
          have h7 : Real.exp (a / 2) ≤ (Real.exp (a / 2) / 2) ^ 2 := by linarith
          linarith
        have h4 : (10 ^ 5 / ε_cone) * a ≤ Ps_int ^ 2 / a ^ 12 := by
          rw [le_div_iff₀ (pow_pos ha 12)]
          calc (10 ^ 5 / ε_cone) * a * a ^ 12 = (10 ^ 5 / ε_cone) * a ^ 13 := by ring
            _ ≤ Ps_int ^ 2 := h3
        have h5 : (10 ^ 5 / ε_cone) * a ≤ ‖z‖ := h4.trans hC3.le
        have h6 : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
        have h7 : a ≤ (ε_cone / 10 ^ 5) * ‖z‖ := by
          have h8 := mul_le_mul_of_nonneg_left h5 hε_cone.le
          have h9 : ε_cone * ((10 ^ 5 / ε_cone) * a) = 10 ^ 5 * a := by field_simp [hε_cone.ne']
          rw [h9] at h8; linarith
        have h8 : |z.re| ≤ (ε_cone / 10 ^ 5) * (|z.re| + |z.im|) := by
          have h9 : |z.re| ≤ a := by linarith
          have h10 : (ε_cone / 10 ^ 5) * ‖z‖ ≤ (ε_cone / 10 ^ 5) * (|z.re| + |z.im|) :=
            mul_le_mul_of_nonneg_left h6 (by positivity)
          linarith
        have h9 : ε_cone / 10 ^ 5 ≤ 1 / 2 := by linarith
        have h10 : (1 - ε_cone / 10 ^ 5) * |z.re| ≤ (ε_cone / 10 ^ 5) * |z.im| := by linarith
        have h11 : (1 / 2) * |z.re| ≤ (1 - ε_cone / 10 ^ 5) * |z.re| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        have h12 : (ε_cone / 10 ^ 5) * |z.im| ≤ (ε_cone / 2) * |z.im| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        linarith
      obtain ⟨_, _, hz_ub, _, _, hRub_bd⟩ := hub_z z hcone_ub hlo_ub hhi_ub
      have hzL : z ∈ nonEig 𝓛 := by rwa [← hNE_ub]
      have hR_bd : ‖res K K' ν β z‖ ≤ C_ub * a ^ 24 / Ps_int ^ 2 := by
        rw [← hR_ub z hzL, ← hPs_eq_ub_int]; exact hRub_bd
      have hPs2_ge : P ^ 2 / 4 ≤ Ps_int ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) (by linarith [hP_2Ps] : P / 2 ≤ Ps_int) 2; linarith
      have hR_le_P2 : ‖res K K' ν β z‖ ≤ 4 * C_ub * a ^ 24 / P ^ 2 :=
        hR_bd.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity) hPs2_ge).trans_eq (by ring))
      have hRQ_ub : ‖RQ K K' ν β z (burnOp K K' ν β h)‖ ≤
          (4 * C_ub * K_Q * 240 * (a + 1) ^ (D_Q + 26)) / P * ‖h‖ := by
        rw [hRQ_eq_nonEig z hzL]
        have h1 : ‖(res K K' ν β z * QCen K K' ν β) (burnOp K K' ν β h)‖ ≤
            ‖res K K' ν β z‖ * ‖QCen K K' ν β‖ * ‖burnOp K K' ν β‖ * ‖h‖ := by
          calc ‖(res K K' ν β z * QCen K K' ν β) (burnOp K K' ν β h)‖
              ≤ ‖res K K' ν β z * QCen K K' ν β‖ * ‖burnOp K K' ν β h‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ (‖res K K' ν β z‖ * ‖QCen K K' ν β‖) * (‖burnOp K K' ν β‖ * ‖h‖) :=
                mul_le_mul (norm_mul_le _ _) ((burnOp K K' ν β).le_opNorm h)
                  (norm_nonneg _) (by positivity)
            _ = ‖res K K' ν β z‖ * ‖QCen K K' ν β‖ * ‖burnOp K K' ν β‖ * ‖h‖ := by ring
        have ha24 : a ^ 24 ≤ (a + 1) ^ 24 := pow_le_pow_left₀ ha.le (by linarith) 24
        have h2 : (4 * C_ub * a ^ 24 / P ^ 2) * (K_Q * (a + 1) ^ D_Q) *
            (240 * (a + 1) ^ 2 * P) ≤
            (4 * C_ub * K_Q * 240 * (a + 1) ^ (D_Q + 26)) / P := by
          have h3 : (4 * C_ub * a ^ 24 / P ^ 2) * (K_Q * (a + 1) ^ D_Q) *
              (240 * (a + 1) ^ 2 * P) =
              (4 * C_ub * K_Q * 240 * ((a + 1) ^ D_Q * a ^ 24 * (a + 1) ^ 2)) / P := by
            field_simp [hP0.ne']
          rw [h3]
          refine div_le_div_of_nonneg_right ?_ hP0.le
          have h4 : (a + 1) ^ D_Q * a ^ 24 * (a + 1) ^ 2 ≤ (a + 1) ^ (D_Q + 26) := by
            have h5 : (a + 1) ^ D_Q * (a + 1) ^ 24 * (a + 1) ^ 2 = (a + 1) ^ (D_Q + 26) := by
              rw [← pow_add, ← pow_add]
            rw [← h5]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha24 (by positivity))
              (by positivity)
          exact mul_le_mul_of_nonneg_left h4 (by positivity)
        calc ‖(res K K' ν β z * QCen K K' ν β) (burnOp K K' ν β h)‖
            ≤ ‖res K K' ν β z‖ * ‖QCen K K' ν β‖ * ‖burnOp K K' ν β‖ * ‖h‖ := h1
          _ ≤ (4 * C_ub * a ^ 24 / P ^ 2) * (K_Q * (a + 1) ^ D_Q) *
              (240 * (a + 1) ^ 2 * P) * ‖h‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul hR_le_P2 hQ_bd_raw (norm_nonneg _) (by positivity))
                  hburn_raw (norm_nonneg _) (by positivity)) (norm_nonneg h)
          _ ≤ (4 * C_ub * K_Q * 240 * (a + 1) ^ (D_Q + 26)) / P * ‖h‖ :=
              mul_le_mul_of_nonneg_right h2 (norm_nonneg h)
      have hP_to_R : 1 / P ≤ 100 * R ^ (-(1 / 2 : ℝ)) := by
        have hR100 : R ≤ (100 * P) ^ 2 := by
          have : (100 * P) ^ 2 = 10000 * P ^ 2 := by ring
          linarith [sq_nonneg P]
        have hsq : Real.sqrt R ≤ 100 * P := by
          rw [Real.sqrt_le_left (by positivity)]; exact hR100
        rw [Real.rpow_neg hR0.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
          div_le_div_iff₀ hP0 (Real.sqrt_pos.mpr hR0)]
        linarith
      calc ‖RQ K K' ν β z (burnOp K K' ν β h)‖
          ≤ (4 * C_ub * K_Q * 240 * (a + 1) ^ (D_Q + 26)) * (1 / P) * ‖h‖ := by
            simpa [div_eq_mul_inv, mul_assoc] using hRQ_ub
        _ ≤ (4 * C_ub * K_Q * 240 * (a + 1) ^ (D_Q + 26)) * (100 * R ^ (-(1 / 2 : ℝ))) * ‖h‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hP_to_R (by positivity)) (norm_nonneg h)
        _ = (400 * C_ub * K_Q * 240) * (a + 1) ^ (D_Q + 26) * R ^ (-(1 / 2 : ℝ)) * ‖h‖ := by
            ring
        _ ≤ N * R ^ (-(1 / 2 : ℝ)) * ‖h‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul hK_ub_le (pow_le_pow_right₀ ha1_pos hD_ub_le) (by positivity) (by linarith))
                (Real.rpow_nonneg hR0.le _)) (norm_nonneg h)
  intro z hre hR_hi
  refine ContinuousLinearMap.opNorm_le_bound _ (by
    have : 0 ≤ (a + |z.im|) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith [abs_nonneg z.im]) _
    positivity) fun h => ?_
  change ‖RQ K K' ν β z (burnOp K K' ν β h)‖ ≤ N * (a + |z.im|) ^ (-(1 / 2 : ℝ)) * ‖h‖
  by_cases hC1 : |z.im| ≤ B_cmp * a
  · exact hburn_band1 z hre hC1 h
  · push Not at hC1
    by_cases hC2 : ‖z‖ ≤ A₀ * a ^ 2
    · exact hburn_band2 z hre hC1 hC2 h
    · push Not at hC2
      exact hburn_band34 z hre hC1 hC2 hR_hi h

/-- **Shared strip-wide ambient burning, ordinary resolvent, and dilation graph package**
for the constructed family (`hF : ColdFamily K K'`).
Reused across `ActualK1` (`driftkernelv4:*`), `ActualK2` (`artificialv4:fullkernel`), and
`ActualK3` (`ordinarykernelv4:*`, `ambientkernelv4:theorem`). -/
theorem family_strip_ambient_burning {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') :
    ∃ ε_star : ℝ, 0 < ε_star ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
        ∃ (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1),
        ∃ KN : ℝ, ∃ DN : ℕ, ∃ β₀ : ℝ, 1 ≤ KN ∧
          ∀ β ≥ β₀,
            ∃ (ha : 0 < famA K K' ν β),
              let a := famA K K' ν β
              let P := famP K K' ν β
              let 𝓛 := lin K K' ν β ha hν1 hν2.le
              let U_strip : Set ℂ := {z : ℂ | |z.re| < a / 64}
              let N := KN * (a + 1) ^ DN
              1 ≤ a ∧ 1 ≤ P ∧ a ≤ P ∧ 2 * a ≤ P ∧
              sphere (0 : ℂ) (a / 32) ⊆ nonEig 𝓛 ∧
              (∀ z : ℂ, |z.re| < a / 64 → a / 32 ≤ ‖z‖ → z ∈ nonEig 𝓛) ∧
              (∀ z ∈ nonEig 𝓛, RQ K K' ν β z = res K K' ν β z * QCen K K' ν β) ∧
              DifferentiableOn ℂ (RQ K K' ν β) U_strip ∧
              (∀ z ∈ U_strip, HasDerivAt (RQ K K' ν β) (-(RQ K K' ν β z * RQ K K' ν β z)) z) ∧
              ‖PiCen K K' ν β‖ ≤ N ∧
              ‖QCen K K' ν β‖ ≤ N ∧
              ‖burnOp K K' ν β‖ ≤ N * P ∧
              (∀ z : ℂ, |z.re| ≤ (1 / 128 : ℝ) * a →
                ‖RQ K K' ν β z‖ ≤ N * (a + |z.im|) ^ (-(3 / 4 : ℝ))) ∧
              (∀ z : ℂ, |z.re| ≤ (1 / 128 : ℝ) * a → 7200 * P ^ 2 ≤ a + |z.im| →
                ‖RQ K K' ν β z‖ ≤ N / (a + |z.im|)) ∧
              (∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a → a + |z.im| ≤ 7200 * P ^ 2 →
                ‖(RQ K K' ν β z).comp (burnOp K K' ν β)‖ ≤ N * (a + |z.im|) ^ (-(1 / 2 : ℝ))) ∧
              (∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a → 7200 * P ^ 2 ≤ a + |z.im| →
                ‖(RQ K K' ν β z).comp (burnOp K K' ν β)‖ ≤ N * P / (a + |z.im|)) ∧
              (∀ z ∈ U_strip, ∀ u : (ouDomain ha).prod (ouDomain ha),
                FD K K' ν β z (u : X2Space a) = RQ K K' ν β z (dilPair ha u)) ∧
              (∀ z ∈ U_strip,
                HasDerivAt (FD K K' ν β) (-(RQ K K' ν β z * FD K K' ν β z)) z) ∧
              (∀ z ∈ U_strip,
                ‖FD K K' ν β z‖ ≤ (N / a) *
                  (‖QCen K K' ν β‖ + (a + ‖z‖) * ‖RQ K K' ν β z‖ +
                    P * ‖(RQ K K' ν β z).comp (burnOp K K' ν β)‖)) := by
  obtain ⟨ε₁, hε₁, hcore_all⟩ := family_strip_core hF
  obtain ⟨ε₂, hε₂, hburn_all⟩ := family_burn_low_bands hF
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨hν1, hν2, K₁, K_Q, D₁, D_Q, β₁, hK₁, hKQ1, hcore⟩ :=
    hcore_all hL1 (lt_of_lt_of_le hL2 (by linarith [min_le_left ε₁ ε₂]))
  obtain ⟨K₂, D₂, β₂, hK₂, hburn⟩ :=
    hburn_all hL1 (lt_of_lt_of_le hL2 (by linarith [min_le_right ε₁ ε₂])) hν1 hν2 K_Q D_Q hKQ1
  refine ⟨hν1, hν2, max K₁ K₂, max D₁ D₂, max β₁ β₂, hK₁.trans (le_max_left _ _), fun β hβ => ?_⟩
  obtain ⟨ha, ha1, hP1, haP, h2aP, hPE0, hSph, hU_out, hRQ_eq, hRQ_diff, hRQ_deriv,
    hPi_1, hQ_raw, hQ_1, hburn_raw, hburn_1, hord_low, hord_hi, hburn_hi,
    hFD_ext, hFD_deriv, hFD_gr⟩ := hcore β ((le_max_left _ _).trans hβ)
  have hburn_lo := hburn β ((le_max_right _ _).trans hβ) ha hPE0 hSph hU_out hRQ_eq hQ_raw hburn_raw
  let a := famA K K' ν β
  let P := famP K K' ν β
  have hP0 : 0 < P := by linarith
  have ha1_pos : 1 ≤ a + 1 := by linarith
  have hN1_le : K₁ * (a + 1) ^ D₁ ≤ max K₁ K₂ * (a + 1) ^ max D₁ D₂ :=
    mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ ha1_pos (le_max_left _ _)) (by positivity) (by positivity)
  have hN2_le : K₂ * (a + 1) ^ D₂ ≤ max K₁ K₂ * (a + 1) ^ max D₁ D₂ :=
    mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ ha1_pos (le_max_right _ _)) (by positivity) (by positivity)
  refine ⟨ha, ha1, hP1, haP, h2aP, hSph, hU_out, hRQ_eq, hRQ_diff, hRQ_deriv,
    hPi_1.trans hN1_le, hQ_1.trans hN1_le,
    hburn_1.trans (mul_le_mul_of_nonneg_right hN1_le hP0.le),
    fun z hz => (hord_low z hz).trans (mul_le_mul_of_nonneg_right hN1_le (Real.rpow_nonneg (by linarith [abs_nonneg z.im]) _)),
    fun z hz hR => (hord_hi z hz hR).trans (div_le_div_of_nonneg_right hN1_le (by linarith [abs_nonneg z.im])),
    fun z hz hR => (hburn_lo z hz hR).trans (mul_le_mul_of_nonneg_right hN2_le (Real.rpow_nonneg (by linarith [abs_nonneg z.im]) _)),
    fun z hz hR => (hburn_hi z hz hR).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hN1_le hP0.le) (by linarith [abs_nonneg z.im])),
    hFD_ext, hFD_deriv,
    fun z hz => (hFD_gr z hz).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hN1_le ha.le)
      (add_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg (add_nonneg ha.le (norm_nonneg _)) (norm_nonneg _)))
        (mul_nonneg hP0.le (norm_nonneg _))))⟩

end StripAmbientBurning

/-! ### Section 4: Headline Constructed-Family Theorems (`driftkernelv4:*`) -/

section DriftKernelHeadlines

/-- Helper: `deriv (fun ω : ℝ => -(deriv F ((ω : ℂ) * I)))` has second derivative equal to
`-(I ^ 2 • iteratedDeriv 3 F ((ω : ℂ) * I))` when `F` is holomorphic on an open set containing `i ℝ`. -/
private lemma second_deriv_neg_deriv_imag {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E]
    {F : ℂ → E} {U : Set ℂ} (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    (hI : ∀ ω : ℝ, (ω : ℂ) * I ∈ U) :
    ∀ ω : ℝ,
      deriv (deriv (fun t : ℝ => -(deriv F ((t : ℂ) * I)))) ω =
        iteratedDeriv 3 F ((ω : ℂ) * I) := by
  have hd_line : ∀ (G : ℂ → E), DifferentiableOn ℂ G U → ∀ ω : ℝ,
      HasDerivAt (fun t : ℝ => G ((t : ℂ) * I)) (I • deriv G ((ω : ℂ) * I)) ω := by
    intro G hG ω
    have hg : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I ω := by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 ω := Complex.ofRealCLM.hasDerivAt
      simpa using h1.mul_const I
    have hG_at : HasDerivAt G (deriv G ((ω : ℂ) * I)) ((ω : ℂ) * I) :=
      (hG.differentiableAt (hU.mem_nhds (hI ω))).hasDerivAt
    have h1 : HasFDerivAt G (ContinuousLinearMap.toSpanSingleton ℂ (deriv G ((ω : ℂ) * I)))
        ((ω : ℂ) * I) := hasDerivAt_iff_hasFDerivAt.mp hG_at
    have h2 : HasFDerivAt (fun t : ℝ => (t : ℂ) * I)
        (ContinuousLinearMap.toSpanSingleton ℝ I) ω := hasDerivAt_iff_hasFDerivAt.mp hg
    have hcomp := (h1.restrictScalars ℝ).comp ω h2
    rw [hasDerivAt_iff_hasFDerivAt]
    have hclm : ContinuousLinearMap.toSpanSingleton ℝ (I • deriv G ((ω : ℂ) * I)) =
        (ContinuousLinearMap.toSpanSingleton ℂ (deriv G ((ω : ℂ) * I))).restrictScalars ℝ ∘L
          ContinuousLinearMap.toSpanSingleton ℝ I := by
      ext; simp
    rw [hclm]
    exact hcomp
  have hF1 : DifferentiableOn ℂ (deriv F) U := hF.deriv hU
  have hF2 : DifferentiableOn ℂ (deriv (deriv F)) U := hF1.deriv hU
  have hd1 : deriv (fun t : ℝ => -(deriv F ((t : ℂ) * I))) =
      fun t : ℝ => -(I • deriv (deriv F) ((t : ℂ) * I)) := by
    funext t
    exact (hd_line (deriv F) hF1 t).neg.deriv
  intro ω
  rw [hd1]
  have hd2 : HasDerivAt (fun t : ℝ => -(I • deriv (deriv F) ((t : ℂ) * I)))
      (-(I • (I • deriv (deriv (deriv F)) ((ω : ℂ) * I)))) ω :=
    ((hd_line (deriv (deriv F)) hF2 ω).const_smul I).neg
  rw [hd2.deriv]
  rw [smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]

/-- **Lemma `driftkernelv4:multiplier` (unconditional constructed-family theorem, paper lines
18890–18983)**: on the actual family `hF : ColdFamily K K'`, with fixed `b = 1 / 1024`,
`C_* = 7200`, the named canonical operator `Actual.FD K K' ν β` extends `Actual.RQ z ∘ dilPair`
from `(ouDomain ha).prod (ouDomain ha)` to a bounded holomorphic operator on `{|Re z| < a / 64}`,
satisfies the exact derivative identity `∂_z^j F_D(z) = (-1)^j j! R_Q(z)^j F_D(z)` for every
`j : ℕ`, and obeys both the low-frequency (`R ≤ C_* P²`) and high-frequency (`R ≥ C_* P²`)
multiplier and `j`-th derivative bounds on `{|Re z| ≤ b a}`.

Existential binders: constants (`ε_star`, `KN`, `DN`, `β₀`) and proofs (`hν1`, `hν2`, `ha`) ONLY. -/
theorem driftkernelv4_multiplier_actual {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') :
    ∃ ε_star : ℝ, 0 < ε_star ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
        ∃ (_ : 1 / 2 ≤ ν) (_ : ν < 1),
        ∃ KN : ℝ, ∃ DN : ℕ, ∃ β₀ : ℝ, 1 ≤ KN ∧
          ∀ β ≥ β₀,
            ∃ (ha : 0 < famA K K' ν β),
              let a := famA K K' ν β
              let P := famP K K' ν β
              let U_strip : Set ℂ := {z : ℂ | |z.re| < a / 64}
              let N := KN * (a + 1) ^ DN
              DifferentiableOn ℂ (FD K K' ν β) U_strip ∧
              (∀ z ∈ U_strip, ∀ u : (ouDomain ha).prod (ouDomain ha),
                FD K K' ν β z (u : X2Space a) = RQ K K' ν β z (dilPair ha u)) ∧
              (∀ j : ℕ, ∀ z ∈ U_strip,
                iteratedDeriv j (FD K K' ν β) z =
                  (((-1 : ℂ) ^ j * (j.factorial : ℂ)) • (RQ K K' ν β z ^ j * FD K K' ν β z))) ∧
              (∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a → a + |z.im| ≤ 7200 * P ^ 2 →
                ‖FD K K' ν β z‖ ≤ N * P) ∧
              (∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a → 7200 * P ^ 2 ≤ a + |z.im| →
                ‖FD K K' ν β z‖ ≤ N) ∧
              (∀ j : ℕ, ∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a → a + |z.im| ≤ 7200 * P ^ 2 →
                ‖iteratedDeriv j (FD K K' ν β) z‖ ≤
                  (j.factorial : ℝ) * N ^ (j + 1) * P * (a + |z.im|) ^ (-(3 * (j : ℝ) / 4))) ∧
              (∀ j : ℕ, ∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a → 7200 * P ^ 2 ≤ a + |z.im| →
                ‖iteratedDeriv j (FD K K' ν β) z‖ ≤
                  (j.factorial : ℝ) * N ^ (j + 1) * (a + |z.im|) ^ (-(j : ℝ))) := by
  obtain ⟨ε_star, hε_star, hfam⟩ := family_strip_ambient_burning hF
  refine ⟨ε_star, hε_star, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨hν1, hν2, KN0, DN0, β₀, hKN0, hβ_all⟩ := hfam hL1 hL2
  let C_mult : ℝ := 2 + 2 * (7200 : ℝ) ^ (1 / 4 : ℝ)
  let KN : ℝ := max (C_mult * KN0 ^ 2) (5 * KN0 ^ 2)
  have hKN1 : 1 ≤ KN := by
    have h1 : 5 ≤ 5 * KN0 ^ 2 := by nlinarith
    exact le_trans (by norm_num) (h1.trans (le_max_right _ _))
  refine ⟨hν1, hν2, KN, 2 * DN0, β₀, hKN1, fun β hβ => ?_⟩
  obtain ⟨ha, ha1, hP1, -, -, -, -, -, -, hRQ_deriv, -, hQ_N, -, hRQ_low, hRQ_high,
    hburn_low, hburn_high, hFD_ext, hFD_deriv, hFD_gr⟩ := hβ_all β hβ
  let a := famA K K' ν β
  let P := famP K K' ν β
  let U_strip : Set ℂ := {z : ℂ | |z.re| < a / 64}
  let N₀ := KN0 * (a + 1) ^ DN0
  let N := KN * (a + 1) ^ (2 * DN0)
  have ha1_pos : 1 ≤ a + 1 := by linarith
  have hN₀1 : 1 ≤ N₀ := by
    have : 1 ≤ (a + 1) ^ DN0 := one_le_pow₀ ha1_pos
    nlinarith
  have hsub : ∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a → z ∈ U_strip := fun z hz => by
    show |z.re| < a / 64; linarith
  have hm := Wave2.driftkernelv4_multiplier
    (RQ := RQ K K' ν β) (FD := FD K K' ν β) (U := U_strip)
    (a := a) (b := 1 / 1024) (P := P) (Cstar := 7200) (N₀ := N₀) (Qnorm := ‖QCen K K' ν β‖)
    ha1 (by norm_num) (by norm_num) hP1 (by norm_num) hN₀1 hQ_N
    (SpecChain.isOpen_vstrip (a / 64)) hsub hRQ_deriv hFD_deriv
    (fun z hz _ => hRQ_low z (by linarith))
    (fun z hz hR => hRQ_high z (by linarith) hR)
    (fun z hz => ⟨‖(RQ K K' ν β z).comp (burnOp K K' ν β)‖, norm_nonneg _,
      fun hR => hburn_low z hz hR, fun hR => hburn_high z hz hR, hFD_gr z (hsub z hz)⟩)
  obtain ⟨hFD_diff, hlo0, hhi0, hiter, hlo_j, hhi_j⟩ := hm
  have hKlow_le : (2 + 2 * (7200 : ℝ) ^ (1 / 4 : ℝ)) * N₀ ^ 2 ≤ N := by
    have h1 : (2 + 2 * (7200 : ℝ) ^ (1 / 4 : ℝ)) * N₀ ^ 2 =
        (C_mult * KN0 ^ 2) * (a + 1) ^ (2 * DN0) := by
      dsimp only [C_mult, N₀]; rw [mul_pow, ← pow_mul, mul_comm DN0 2]; ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hKhigh_le : 5 * N₀ ^ 2 ≤ N := by
    have h1 : 5 * N₀ ^ 2 = (5 * KN0 ^ 2) * (a + 1) ^ (2 * DN0) := by
      dsimp only [N₀]; rw [mul_pow, ← pow_mul, mul_comm DN0 2]; ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hN₀_le_N : N₀ ≤ N := by
    have h1 : N₀ ≤ 5 * N₀ ^ 2 := by nlinarith
    exact h1.trans hKhigh_le
  refine ⟨ha, hFD_diff, hFD_ext, hiter, ?_, ?_, ?_, ?_⟩
  · intro z hz hR
    exact (hlo0 z hz hR).trans (mul_le_mul_of_nonneg_right hKlow_le (by linarith))
  · intro z hz hR
    exact (hhi0 z hz hR).trans hKhigh_le
  · intro j z hz hR
    refine (hlo_j j z hz hR).trans ?_
    have hN₀0 : 0 ≤ N₀ := by linarith
    have hN0 : 0 ≤ N := by linarith
    have h1 : N₀ ^ j * ((2 + 2 * (7200 : ℝ) ^ (1 / 4 : ℝ)) * N₀ ^ 2) ≤ N ^ (j + 1) := by
      rw [pow_succ]
      exact mul_le_mul (pow_le_pow_left₀ hN₀0 hN₀_le_N j) hKlow_le (by positivity) (pow_nonneg hN0 j)
    have hR0 : 0 ≤ (a + |z.im|) ^ (-(3 * (j : ℝ) / 4)) :=
      Real.rpow_nonneg (by linarith [abs_nonneg z.im]) _
    have hfac : 0 ≤ (j.factorial : ℝ) := Nat.cast_nonneg _
    have h2 : (j.factorial : ℝ) * N₀ ^ j * ((2 + 2 * (7200 : ℝ) ^ (1 / 4 : ℝ)) * N₀ ^ 2) ≤
        (j.factorial : ℝ) * N ^ (j + 1) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 hfac
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by linarith)) hR0
  · intro j z hz hR
    refine (hhi_j j z hz hR).trans ?_
    have hN₀0 : 0 ≤ N₀ := by linarith
    have hN0 : 0 ≤ N := by linarith
    have h1 : N₀ ^ j * (5 * N₀ ^ 2) ≤ N ^ (j + 1) := by
      rw [pow_succ]
      exact mul_le_mul (pow_le_pow_left₀ hN₀0 hN₀_le_N j) hKhigh_le (by positivity) (pow_nonneg hN0 j)
    have hR0 : 0 ≤ (a + |z.im|) ^ (-(j : ℝ)) :=
      Real.rpow_nonneg (by linarith [abs_nonneg z.im]) _
    have hfac : 0 ≤ (j.factorial : ℝ) := Nat.cast_nonneg _
    have h2 : (j.factorial : ℝ) * N₀ ^ j * (5 * N₀ ^ 2) ≤ (j.factorial : ℝ) * N ^ (j + 1) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 hfac
    exact mul_le_mul_of_nonneg_right h2 hR0

set_option maxHeartbeats 800000 in
/-- **Theorem `driftkernelv4:theorem` (unconditional constructed-family theorem, paper lines
18985–19023)**: on the actual family `hF : ColdFamily K K'`, for every fixed `0 < c < 1 / 1024`,
the canonical dilation kernel representative `Actual.HD K K' ν β` is Bochner integrable, continuous
off `0`, satisfies `∫ e^{-iωt} HD(t) dt = -(deriv FD (ω * I))` for all `ω : ℝ`, and for every
integer `q ≥ 1` obeys
`∫ |t|^{q-1} e^{c a |t|} ‖Actual.HD t‖ dt ≤ N_q(a) P / a^q` and
`∫ |t|^q e^{c a |t|} ‖Actual.KD t‖ dt ≤ N_q(a) P / a^q` for `Actual.KD(t) = Actual.HD(t) / t`.

Existential binders: constants (`ε_star`, `Kq`, `DN`, `β₀`) and proofs (`hν1`, `hν2`, `ha`) ONLY. -/
theorem driftkernelv4_theorem_actual {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') :
    ∃ ε_star : ℝ, 0 < ε_star ∧
      ∀ {ν c : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star → 0 < c → c < 1 / 1024 →
        ∃ (_ : 1 / 2 ≤ ν) (_ : ν < 1),
        ∃ Kq : ℕ → ℝ, ∃ DN : ℕ, ∃ β₀ : ℝ, (∀ q, 0 < Kq q) ∧
          ∀ β ≥ β₀,
            ∃ (_ : 0 < famA K K' ν β),
              let a := famA K K' ν β
              let P := famP K K' ν β
              Integrable (HD K K' ν β) volume ∧
              ContinuousOn (HD K K' ν β) ({0}ᶜ : Set ℝ) ∧
              (∀ ω : ℝ, ∫ t : ℝ, Complex.exp (-((ω : ℂ) * (t : ℂ) * I)) • HD K K' ν β t =
                -(deriv (FD K K' ν β) ((ω : ℂ) * I))) ∧
              (∀ q : ℕ, 1 ≤ q →
                Integrable (fun t : ℝ => |t| ^ (q - 1) * Real.exp (c * a * |t|) * ‖HD K K' ν β t‖) ∧
                ∫ t : ℝ, |t| ^ (q - 1) * Real.exp (c * a * |t|) * ‖HD K K' ν β t‖ ≤
                  (Kq q * (a + 1) ^ DN) * P / a ^ q) ∧
              (∀ q : ℕ, 1 ≤ q →
                Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖KD K K' ν β t‖) ∧
                ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖KD K K' ν β t‖ ≤
                  (Kq q * (a + 1) ^ DN) * P / a ^ q) := by
  obtain ⟨C_D, hCD, hdrift⟩ := Wave2.driftkernelv4_theorem
  obtain ⟨ε_star, hε_star, hmult_all⟩ := driftkernelv4_multiplier_actual hF
  obtain ⟨β_lg, hlg⟩ := family_a_mu_large hF 1 (μ₀ := 1) one_pos
  refine ⟨ε_star, hε_star, fun {ν c} hL1 hL2 hc0 hcb => ?_⟩
  obtain ⟨hν1, hν2, KN, DN, β_m, hKN, hmult⟩ := hmult_all hL1 hL2
  let Kq : ℕ → ℝ := fun q =>
    C_D * (((q - 1).factorial : ℝ) / ((1 / 1024 : ℝ) - c) ^ (q - 1)) * (6 * KN ^ 4)
  refine ⟨hν1, hν2, Kq, 4 * DN + 1, max β_m β_lg,
    fun q => by dsimp only [Kq]; have : 0 < (1 / 1024 : ℝ) - c := by linarith
                positivity,
    fun β hβ => ?_⟩
  obtain ⟨ha, hFD_diff, -, -, -, -, hlo_j, hhi_j⟩ := hmult β ((le_max_left _ _).trans hβ)
  obtain ⟨ha1_raw, -, -⟩ := hlg β ((le_max_right _ _).trans hβ) ν ⟨hν1, hν2.le⟩
  let a := famA K K' ν β
  let P := famP K K' ν β
  have ha1 : 1 ≤ a := ha1_raw
  let U_strip : Set ℂ := {z : ℂ | |z.re| < a / 64}
  let N := KN * (a + 1) ^ DN
  have ha1_pos : 1 ≤ a + 1 := by linarith
  have hN1 : 1 ≤ N := by
    have : 1 ≤ (a + 1) ^ DN := one_le_pow₀ ha1_pos
    nlinarith
  have hP1 : 1 ≤ P := by
    have h1 : Real.sqrt a * Real.exp (a / 2) ≤ P := (Pstar_bounds ha1).1
    have h2 : (1 : ℝ) ≤ Real.sqrt a := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt ha1
    have h3 : (1 : ℝ) ≤ Real.exp (a / 2) := Real.one_le_exp (by positivity)
    nlinarith
  have hsub : ∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a → z ∈ U_strip := fun z hz => by
    show |z.re| < a / 64; linarith
  have hlo123 : ∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a → a + |z.im| ≤ 7200 * P ^ 2 →
      ‖deriv (FD K K' ν β) z‖ ≤ (6 * N ^ 4) * P * (a + |z.im|) ^ (-(3 / 4 : ℝ)) ∧
      ‖deriv (deriv (FD K K' ν β)) z‖ ≤ (6 * N ^ 4) * P * (a + |z.im|) ^ (-(3 / 2 : ℝ)) ∧
      ‖deriv (deriv (deriv (FD K K' ν β))) z‖ ≤ (6 * N ^ 4) * P * (a + |z.im|) ^ (-(9 / 4 : ℝ)) := by
    intro z hz hR
    have h1 := hlo_j 1 z hz hR
    have h2 := hlo_j 2 z hz hR
    have h3 := hlo_j 3 z hz hR
    simp only [iteratedDeriv_succ, iteratedDeriv_zero, Nat.factorial_one, Nat.factorial_two,
      show (3 : ℕ).factorial = 6 by decide, Nat.cast_one, Nat.cast_ofNat] at h1 h2 h3
    have hR0 : 0 < a + |z.im| := by linarith [abs_nonneg z.im]
    refine ⟨?_, ?_, ?_⟩
    · have hN24 : N ^ 2 ≤ N ^ 4 := pow_le_pow_right₀ hN1 (by omega)
      have hNle : N ^ 2 ≤ 6 * N ^ 4 := by linarith [pow_nonneg (by linarith : 0 ≤ N) 4]
      have he : -(3 * (1 : ℝ) / 4) = -(3 / 4 : ℝ) := by norm_num
      rw [he] at h1
      rw [one_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNle (by linarith))
        (Real.rpow_nonneg hR0.le _))
    · have hN34 : N ^ 3 ≤ N ^ 4 := pow_le_pow_right₀ hN1 (by omega)
      have hNle : 2 * N ^ 3 ≤ 6 * N ^ 4 := by linarith [pow_nonneg (by linarith : 0 ≤ N) 4]
      have he : -(3 * (2 : ℝ) / 4) = -(3 / 2 : ℝ) := by norm_num
      rw [he] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNle (by linarith))
        (Real.rpow_nonneg hR0.le _))
    · have he : -(3 * (3 : ℝ) / 4) = -(9 / 4 : ℝ) := by norm_num
      rw [he] at h3; exact h3
  have hhi123 : ∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a → 7200 * P ^ 2 ≤ a + |z.im| →
      ‖deriv (FD K K' ν β) z‖ ≤ (6 * N ^ 4) * (a + |z.im|) ^ (-(1 : ℝ)) ∧
      ‖deriv (deriv (FD K K' ν β)) z‖ ≤ (6 * N ^ 4) * (a + |z.im|) ^ (-(2 : ℝ)) ∧
      ‖deriv (deriv (deriv (FD K K' ν β))) z‖ ≤ (6 * N ^ 4) * (a + |z.im|) ^ (-(3 : ℝ)) := by
    intro z hz hR
    have h1 := hhi_j 1 z hz hR
    have h2 := hhi_j 2 z hz hR
    have h3 := hhi_j 3 z hz hR
    simp only [iteratedDeriv_succ, iteratedDeriv_zero, Nat.factorial_one, Nat.factorial_two,
      show (3 : ℕ).factorial = 6 by decide, Nat.cast_one, Nat.cast_ofNat] at h1 h2 h3
    have hR0 : 0 < a + |z.im| := by linarith [abs_nonneg z.im]
    refine ⟨?_, ?_, ?_⟩
    · have hN24 : N ^ 2 ≤ N ^ 4 := pow_le_pow_right₀ hN1 (by omega)
      have hNle : N ^ 2 ≤ 6 * N ^ 4 := by linarith [pow_nonneg (by linarith : 0 ≤ N) 4]
      rw [one_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hNle (Real.rpow_nonneg hR0.le _))
    · have hN34 : N ^ 3 ≤ N ^ 4 := pow_le_pow_right₀ hN1 (by omega)
      have hNle : 2 * N ^ 3 ≤ 6 * N ^ 4 := by linarith [pow_nonneg (by linarith : 0 ≤ N) 4]
      exact h2.trans (mul_le_mul_of_nonneg_right hNle (Real.rpow_nonneg hR0.le _))
    · exact h3
  obtain ⟨H_raw, hH_int, hH_ft, hH_mom, -⟩ :=
    hdrift ha1 hc0 hcb hP1 (by norm_num) (by positivity) (by positivity) (by positivity)
      (SpecChain.isOpen_vstrip (a / 64)) hsub hFD_diff hlo123 hhi123
  -- Lift `H_raw` to the canonical `Actual.HD` via `exists_continuousOffZero_of_second_deriv_integrable`
  have hH_t2 : Integrable (fun t : ℝ => |t| ^ 2 * ‖H_raw t‖) volume := by
    obtain ⟨h3, -⟩ := hH_mom 3 (by omega)
    refine h3.mono' ?_ (Eventually.of_forall fun t => ?_)
    · exact ((continuous_abs.pow 2).aestronglyMeasurable).mul hH_int.norm.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      have hexp1 : 1 ≤ Real.exp (c * a * |t|) := Real.one_le_exp (by positivity)
      have h1 : |t| ^ 2 * 1 * ‖H_raw t‖ ≤ |t| ^ 2 * Real.exp (c * a * |t|) * ‖H_raw t‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp1 (sq_nonneg _)) (norm_nonneg _)
      simpa using h1
  have hf2_int : Integrable (deriv (deriv (fun ω : ℝ => -(deriv (FD K K' ν β) ((ω : ℂ) * I))))) volume := by
    have hI : ∀ ω : ℝ, (ω : ℂ) * I ∈ U_strip := fun ω => by show |((ω : ℂ) * I).re| < a / 64; simp; positivity
    have heq := second_deriv_neg_deriv_imag (SpecChain.isOpen_vstrip (a / 64)) hFD_diff hI
    have hfun : deriv (deriv (fun ω : ℝ => -(deriv (FD K K' ν β) ((ω : ℂ) * I)))) =
        fun ω : ℝ => iteratedDeriv 3 (FD K K' ν β) ((ω : ℂ) * I) := funext heq
    rw [hfun]
    have hU_open := SpecChain.isOpen_vstrip (a / 64)
    have hcont : Continuous (fun ω : ℝ => iteratedDeriv 3 (FD K K' ν β) ((ω : ℂ) * I)) := by
      have hd3 : DifferentiableOn ℂ (iteratedDeriv 3 (FD K K' ν β)) U_strip := by
        simp only [iteratedDeriv_succ, iteratedDeriv_zero]
        exact ((hFD_diff.deriv hU_open).deriv hU_open).deriv hU_open
      exact hd3.continuousOn.comp_continuous (Complex.continuous_ofReal.mul continuous_const) hI
    -- Dominate by `12 * N ^ 4 * P * (1 + ω ^ 2)⁻¹`
    have hdom : Integrable (fun ω : ℝ => (12 * N ^ 4 * P) * (1 + ω ^ 2)⁻¹) volume :=
      integrable_inv_one_add_sq.const_mul _
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    have hre0 : |((ω : ℂ) * I).re| ≤ (1 / 1024 : ℝ) * a := by simp; positivity
    have him0 : |((ω : ℂ) * I).im| = |ω| := by simp
    have hR1 : 1 ≤ a + |ω| := by linarith [abs_nonneg ω]
    have hR0 : 0 < a + |ω| := by linarith
    have hbd_rpow : ‖iteratedDeriv 3 (FD K K' ν β) ((ω : ℂ) * I)‖ ≤
        6 * N ^ 4 * P * (a + |ω|) ^ (-(2 : ℝ)) := by
      rcases le_total (a + |ω|) (7200 * P ^ 2) with hle | hge
      · have h3 := (hlo123 ((ω : ℂ) * I) hre0 (by simpa [him0] using hle)).2.2
        rw [him0] at h3
        simp only [iteratedDeriv_succ, iteratedDeriv_zero]
        exact h3.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)) (by positivity))
      · have h3 := (hhi123 ((ω : ℂ) * I) hre0 (by simpa [him0] using hge)).2.2
        rw [him0] at h3
        simp only [iteratedDeriv_succ, iteratedDeriv_zero]
        have hP_le : 6 * N ^ 4 ≤ 6 * N ^ 4 * P := le_mul_of_one_le_right (by positivity) hP1
        exact h3.trans (mul_le_mul hP_le (Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num))
          (Real.rpow_nonneg hR0.le _) (by positivity))
    have hinv_le : (a + |ω|) ^ (-(2 : ℝ)) ≤ 2 * (1 + ω ^ 2)⁻¹ := by
      have hr2 : (a + |ω|) ^ (-(2 : ℝ)) = ((a + |ω|) ^ 2)⁻¹ := by
        rw [Real.rpow_neg hR0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hr2, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (pow_pos hR0 2) (by positivity)]
      have hsq : 1 + ω ^ 2 ≤ 2 * (a + |ω|) ^ 2 := by
        have : 1 + |ω| ^ 2 ≤ (a + |ω|) ^ 2 := by nlinarith [ha1, abs_nonneg ω]
        rw [sq_abs] at this; nlinarith
      linarith
    calc ‖iteratedDeriv 3 (FD K K' ν β) ((ω : ℂ) * I)‖
        ≤ 6 * N ^ 4 * P * (a + |ω|) ^ (-(2 : ℝ)) := hbd_rpow
      _ ≤ 6 * N ^ 4 * P * (2 * (1 + ω ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = (12 * N ^ 4 * P) * (1 + ω ^ 2)⁻¹ := by ring
  have hEx : ∃ K0, IsInvFourierCont (fun ω : ℝ => -(deriv (FD K K' ν β) ((ω : ℂ) * I))) K0 :=
    exists_continuousOffZero_of_second_deriv_integrable hH_int hH_t2 hH_ft hf2_int
  have hHD_spec : IsInvFourierCont (fun ω : ℝ => -(deriv (FD K K' ν β) ((ω : ℂ) * I))) (HD K K' ν β) :=
    invFourierCont_spec hEx
  have hHD_ae : HD K K' ν β =ᵐ[volume] H_raw := invFourierCont_ae_eq hEx hH_int hH_ft
  have hNmax_eq : max (6 * N ^ 4) (max (6 * N ^ 4) (6 * N ^ 4)) = 6 * N ^ 4 := by simp
  have hN4a : 6 * N ^ 4 * a ≤ 6 * KN ^ 4 * (a + 1) ^ (4 * DN + 1) := by
    have h1 : N ^ 4 = KN ^ 4 * (a + 1) ^ (4 * DN) := by
      dsimp only [N]; rw [mul_pow, ← pow_mul, mul_comm DN 4]
    rw [h1, pow_succ]
    have ha_le : a ≤ a + 1 := by linarith
    calc 6 * (KN ^ 4 * (a + 1) ^ (4 * DN)) * a
        ≤ 6 * (KN ^ 4 * (a + 1) ^ (4 * DN)) * (a + 1) :=
          mul_le_mul_of_nonneg_left ha_le (by positivity)
      _ = 6 * KN ^ 4 * ((a + 1) ^ (4 * DN) * (a + 1)) := by ring
  have hHD_mom : ∀ q : ℕ, 1 ≤ q →
      Integrable (fun t : ℝ => |t| ^ (q - 1) * Real.exp (c * a * |t|) * ‖HD K K' ν β t‖) ∧
      ∫ t : ℝ, |t| ^ (q - 1) * Real.exp (c * a * |t|) * ‖HD K K' ν β t‖ ≤
        (Kq q * (a + 1) ^ (4 * DN + 1)) * P / a ^ q := by
    intro q hq
    obtain ⟨hmi, hmb⟩ := hH_mom q hq
    rw [hNmax_eq] at hmb
    have hae_m : (fun t : ℝ => |t| ^ (q - 1) * Real.exp (c * a * |t|) * ‖HD K K' ν β t‖) =ᵐ[volume]
        fun t : ℝ => |t| ^ (q - 1) * Real.exp (c * a * |t|) * ‖H_raw t‖ :=
      hHD_ae.mono fun t ht => by dsimp only; rw [ht]
    refine ⟨hmi.congr hae_m.symm, ?_⟩
    rw [integral_congr_ae hae_m]
    refine hmb.trans ?_
    have hbc : 0 < (1 / 1024 : ℝ) - c := by linarith
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg ha.le q)
    calc C_D * ((q - 1).factorial / ((1 / 1024 : ℝ) - c) ^ (q - 1)) * (6 * N ^ 4) * a * P
        = C_D * ((q - 1).factorial / ((1 / 1024 : ℝ) - c) ^ (q - 1)) * (6 * N ^ 4 * a) * P := by ring
      _ ≤ C_D * ((q - 1).factorial / ((1 / 1024 : ℝ) - c) ^ (q - 1)) *
            (6 * KN ^ 4 * (a + 1) ^ (4 * DN + 1)) * P :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hN4a (by positivity)) (by linarith)
      _ = (Kq q * (a + 1) ^ (4 * DN + 1)) * P := by dsimp only [Kq]; ring
  refine ⟨ha, hHD_spec.1, hHD_spec.2.1, hHD_spec.2.2.2, hHD_mom, ?_⟩
  intro q hq
  obtain ⟨hmi, hmb⟩ := hHD_mom q hq
  have hae_K : (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖KD K K' ν β t‖) =ᵐ[volume]
      fun t : ℝ => |t| ^ (q - 1) * Real.exp (c * a * |t|) * ‖HD K K' ν β t‖ := by
    have hne0 : ∀ᵐ t : ℝ, t ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne0] with t ht
    simp only [KD, ht, ↓reduceIte, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
    have habs : |t| ≠ 0 := abs_ne_zero.mpr ht
    have hpow : |t| ^ q = |t| ^ (q - 1) * |t| := by
      conv_lhs => rw [← Nat.sub_add_cancel hq, pow_succ]
    rw [hpow]; field_simp [habs]
  exact ⟨hmi.congr hae_K.symm, by rw [integral_congr_ae hae_K]; exact hmb⟩

/-- **Corollary `driftkernelv4:commutator` (unconditional constructed-family theorem, paper lines
19026–19051)**: on the actual family `hF : ColdFamily K K'`, for every fixed `0 < c < 1 / 1024`,
for every `ε`-Lipschitz `b₀ : ℝ → ℝ` and strongly measurable `h : ℝ → X2Space a`, the off-diagonal
commutator integral `(𝒞_{b₀} h)(t) = ∫_{s ≠ t} (b₀(t) - b₀(s)) Actual.KD(t - s) h(s) ds` obeys
both the unweighted `L^∞` bound and the exponentially weighted bound (for weights with logarithmic
variation `≤ c a |t - s|`) with factor `N(a) ε P / a`.

Existential binders: constants (`ε_star`, `KN`, `DN`, `β₀`) and proofs (`hν1`, `hν2`, `ha`) ONLY. -/
theorem driftkernelv4_commutator_actual {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') :
    ∃ ε_star : ℝ, 0 < ε_star ∧
      ∀ {ν c : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star → 0 < c → c < 1 / 1024 →
        ∃ (_ : 1 / 2 ≤ ν) (_ : ν < 1),
        ∃ KN : ℝ, ∃ DN : ℕ, ∃ β₀ : ℝ, 0 < KN ∧
          ∀ β ≥ β₀,
            ∃ (_ : 0 < famA K K' ν β),
              let a := famA K K' ν β
              let P := famP K K' ν β
              let N := KN * (a + 1) ^ DN
              -- (1) Unweighted `L^∞` commutator bound
              (∀ {b₀ : ℝ → ℝ} {h : ℝ → X2Space a} {ε H : ℝ}, 0 ≤ ε → 0 ≤ H →
                (∀ t s, |b₀ t - b₀ s| ≤ ε * |t - s|) →
                AEStronglyMeasurable h volume → (∀ᵐ s, ‖h s‖ ≤ H) →
                let C_op : ℝ → X2Space a := fun t =>
                  ∫ s in ({t}ᶜ : Set ℝ),
                    ((b₀ t - b₀ s : ℝ) : ℂ) • KD K K' ν β (t - s) (h s)
                (∀ t : ℝ,
                  IntegrableOn (fun s => ((b₀ t - b₀ s : ℝ) : ℂ) • KD K K' ν β (t - s) (h s))
                    ({t}ᶜ : Set ℝ) ∧
                  ‖C_op t‖ ≤ N * ε * P / a * H) ∧
                eLpNorm C_op ⊤ volume ≤ ENNReal.ofReal (N * ε * P / a * H)) ∧
              -- (2) Exponentially weighted commutator bound (logarithmic variation `≤ c a |t - s|`)
              (∀ {b₀ w : ℝ → ℝ} {h : ℝ → X2Space a} {ε H : ℝ}, 0 ≤ ε → 0 ≤ H →
                (∀ t s, |b₀ t - b₀ s| ≤ ε * |t - s|) →
                (∀ s, 0 < w s) → (∀ t s, w t ≤ Real.exp (c * a * |t - s|) * w s) →
                AEStronglyMeasurable h volume → (∀ᵐ s, w s * ‖h s‖ ≤ H) →
                let C_op : ℝ → X2Space a := fun t =>
                  ∫ s in ({t}ᶜ : Set ℝ),
                    ((b₀ t - b₀ s : ℝ) : ℂ) • KD K K' ν β (t - s) (h s)
                ∀ t : ℝ,
                  IntegrableOn (fun s => ((b₀ t - b₀ s : ℝ) : ℂ) • KD K K' ν β (t - s) (h s))
                    ({t}ᶜ : Set ℝ) ∧
                  w t * ‖C_op t‖ ≤ N * ε * P / a * H) := by
  obtain ⟨ε_star, hε_star, hthm_all⟩ := driftkernelv4_theorem_actual hF
  refine ⟨ε_star, hε_star, fun {ν c} hL1 hL2 hc0 hcb => ?_⟩
  obtain ⟨hν1, hν2, Kq, DN, β₀, hKq, hthm⟩ := hthm_all hL1 hL2 hc0 hcb
  refine ⟨hν1, hν2, Kq 1, DN, β₀, hKq 1, fun β hβ => ?_⟩
  obtain ⟨ha, hHD_int, -, -, hHD_mom, -⟩ := hthm β hβ
  obtain ⟨hHD_w_int, hHD_w_bd⟩ := hHD_mom 1 le_rfl
  simp only [Nat.sub_self, pow_zero, one_mul, pow_one] at hHD_w_int hHD_w_bd
  let a := famA K K' ν β
  let P := famP K K' ν β
  let N := Kq 1 * (a + 1) ^ DN
  have hHD_unw_bd : ∫ τ : ℝ, ‖HD K K' ν β τ‖ ≤ N * P / a := by
    have hle : ∫ τ : ℝ, ‖HD K K' ν β τ‖ ≤ ∫ τ : ℝ, Real.exp (c * a * |τ|) * ‖HD K K' ν β τ‖ := by
      refine integral_mono hHD_int.norm hHD_w_int fun τ => ?_
      exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))
    exact hle.trans hHD_w_bd
  refine ⟨ha, ?_, ?_⟩
  · intro b₀ h ε H hε hH hb hh_meas hh_bd
    have hcomm := Wave2.driftkernelv4_commutator hε hH hHD_int hHD_unw_bd hb hh_meas hh_bd
    have hEq : ε * H * (N * P / a) = N * ε * P / a * H := by ring
    rw [hEq] at hcomm
    exact ⟨fun t => ⟨(hcomm.1 t).1, (hcomm.1 t).2.2.2⟩, hcomm.2⟩
  · intro b₀ w h ε H hε hH hb hw_pos hw_var hh_meas hh_bd C_op t
    have hcomm := Wave2.driftkernelv4_commutator_weighted hε hH hHD_int.aestronglyMeasurable
      hHD_w_int hHD_w_bd hb hw_pos hw_var hh_meas hh_bd t
    have hEq : ε * H * (N * P / a) = N * ε * P / a * H := by ring
    rw [hEq] at hcomm
    exact ⟨hcomm.1, hcomm.2.2.2⟩

end DriftKernelHeadlines

end ThermoBlowup.Actual

