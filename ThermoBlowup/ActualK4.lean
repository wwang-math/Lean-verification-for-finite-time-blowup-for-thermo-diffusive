/-
Copyright (c) 2026. All rights reserved.

# Round 11 Track A (Item 6b): Unconditional Ordinary, Field, and Ambient Frozen Kernels

Establishes unconditionally on the constructed family `hF : ColdFamily K K'` the remaining
three frozen-kernel theorems of Item 6 (`TRACK_A_actual_kernels.md`):
1. `ordinarykernelv4_theorem_actual` (`ordinarykernelv4:theorem`, paper lines 19181–19207):
   `IsInvFourierCont`, pointwise (`ordinarykernelv4:point`), and weighted-moment
   (`ordinarykernelv4:moments`) bounds for `Actual.Kord`, `Actual.KordPin`, `Actual.KordFull`,
   `Actual.KordPinFull`.
2. `ordinarykernelv4_field_actual` (`ordinarykernelv4:field`, paper lines 19239–19262):
   simultaneous `𝒳 × 𝒴` realization `Actual.KordProd`, `Actual.KordProdFull` with
   `snd ∘ KordProd = Kord` and `snd ∘ KordProdFull = KordFull`, and all three field moment
   bounds (`ordinarykernelv4:fieldmoment`, `:fieldprep`, `:fieldburn`) on `Actual.KW`,
   `Actual.KWFull`.
3. `ambientkernelv4_theorem_actual` (`ambientkernelv4:theorem`, paper lines 19322–19355):
   `IsInvFourierCont`, exact physical-field subtraction identities, and all four no-loss moment
   bounds (`ambientkernelv4:rawprep`, `:rawburn`, `:k`, `:filtered`) on `Actual.Uprep`,
   `Actual.UprepFull`, `Actual.Uburn`, `Actual.UburnFull`, `Actual.kPrepRate`, `Actual.kBurnRate`,
   `Actual.Wprep`, `Actual.WprepFull`, `Actual.Wburn`, `Actual.WburnFull`.

Every existential binder is a constant or proof only (Rule 5 of `COMMON.md`), and all uniform
constants sit strictly outside `∀ β ≥ β₀` and `∀ ϖ`.
-/
import ThermoBlowup.ActualK3
import ThermoBlowup.Wave2_K5

open MeasureTheory Set Filter Topology Complex
open ThermoBlowup.Wave2
open scoped Real

namespace ThermoBlowup.Actual

/-! ### Section 1: Uniform Dyadic → Canonical `invFourierCont` and Causal Exponential Helpers -/

section DyadicCanon

/-- Holomorphic `M : ℂ → E` on an open strip `V ⊇ {|Re z| ≤ b a}` (`a ≥ 1`, `0 ≤ b`) whose
second complex derivative obeys `‖M''(z)‖ ≤ D (a + |Im z|)^{-p}` with `p ≥ 2` has Bochner
integrable second real derivative along the imaginary axis `η ↦ M(iη)`. -/
lemma holo_imag_d2_integrable_of_inv_sq {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {a b D p : ℝ} {V : Set ℂ} {M : ℂ → E}
    (ha : 1 ≤ a) (hb : 0 ≤ b) (hD : 0 ≤ D) (hp : 2 ≤ p)
    (hV : IsOpen V) (hV_sub : ∀ z : ℂ, |z.re| ≤ b * a → z ∈ V)
    (hM : DifferentiableOn ℂ M V)
    (hd2_bd : ∀ z : ℂ, |z.re| ≤ b * a →
      ‖deriv (deriv M) z‖ ≤ D * (a + |z.im|) ^ (-p)) :
    Integrable (deriv (deriv (fun η : ℝ => M ((η : ℂ) * I)))) volume := by
  have hI : ∀ η : ℝ, (η : ℂ) * I ∈ V := fun η => hV_sub ((η : ℂ) * I) (by simp; positivity)
  have hd1 : ∀ (F : ℂ → E), DifferentiableOn ℂ F V →
      ∀ t : ℝ, HasDerivAt (fun s : ℝ => F ((s : ℂ) * I)) (I • deriv F ((t : ℂ) * I)) t := by
    intro F hF t
    have hg : HasDerivAt (fun s : ℝ => (s : ℂ) * I) I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I
    have hF_at := (hF.differentiableAt (hV.mem_nhds (hI t))).hasDerivAt
    have hcomp := (hasDerivAt_iff_hasFDerivAt.mp hF_at).restrictScalars ℝ |>.comp t
      (hasDerivAt_iff_hasFDerivAt.mp hg)
    have hclm : ContinuousLinearMap.toSpanSingleton ℝ (I • deriv F ((t : ℂ) * I)) =
        (ContinuousLinearMap.toSpanSingleton ℂ (deriv F ((t : ℂ) * I))).restrictScalars ℝ ∘L
          ContinuousLinearMap.toSpanSingleton ℝ I := by ext; simp
    rw [← hclm, ← hasDerivAt_iff_hasFDerivAt] at hcomp
    exact hcomp
  have hfun1 : deriv (fun η : ℝ => M ((η : ℂ) * I)) = fun η : ℝ => I • deriv M ((η : ℂ) * I) :=
    funext fun η => (hd1 M hM η).deriv
  have hfun2 : deriv (deriv (fun η : ℝ => M ((η : ℂ) * I))) =
      fun η : ℝ => -deriv (deriv M) ((η : ℂ) * I) := by
    rw [hfun1]
    funext η
    have h2 := (hd1 (deriv M) (hM.deriv hV) η).const_smul I
    have hI2 : I • (I • deriv (deriv M) ((η : ℂ) * I)) = -deriv (deriv M) ((η : ℂ) * I) := by
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    rw [hI2] at h2
    exact h2.deriv
  rw [hfun2]
  have hcont : Continuous (fun η : ℝ => -deriv (deriv M) ((η : ℂ) * I)) := by
    have hM2_cont : ContinuousOn (deriv (deriv M)) V := ((hM.deriv hV).deriv hV).continuousOn
    exact (hM2_cont.comp_continuous (Complex.continuous_ofReal.mul continuous_const) hI).neg
  refine integrable_of_cont_and_inv_sq_tail hcont le_rfl hD fun η hη => ?_
  rw [norm_neg]
  have h1 := hd2_bd ((η : ℂ) * I) (by simp; positivity)
  have him : ((η : ℂ) * I).im = η := by simp
  rw [him] at h1
  have hη0 : 0 < |η| := by linarith
  have haη : |η| ≤ a + |η| := by linarith
  have hpow : (a + |η|) ^ (-p) ≤ |η| ^ (-(2 : ℝ)) := by
    calc (a + |η|) ^ (-p)
        ≤ (a + |η|) ^ (-(2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ ≤ |η| ^ (-(2 : ℝ)) := by
          rw [Real.rpow_neg (by linarith), Real.rpow_neg hη0.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hη0 2)
            (Real.rpow_le_rpow hη0.le haη (by norm_num))
  have hsq : |η| ^ (-(2 : ℝ)) = (|η| ^ 2)⁻¹ := by
    rw [Real.rpow_neg hη0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc ‖deriv (deriv M) ((η : ℂ) * I)‖
      ≤ D * (a + |η|) ^ (-p) := h1
    _ ≤ D * |η| ^ (-(2 : ℝ)) := mul_le_mul_of_nonneg_left hpow hD
    _ = D / |η| ^ 2 := by rw [hsq, div_eq_mul_inv]

/-- Uniform-constant canonical dyadic inversion for `R^{-3(k+1)/4}` multipliers: directly returns
`IsInvFourierCont`, pointwise `t ≠ 0`, and `q : ℕ` moment bounds on `invFourierCont`. -/
lemma dyadic_three_quarter_canon :
    ∃ C : ℝ, 0 < C ∧ ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      {a b c D : ℝ} {M : ℂ → E} {U : Set ℂ},
      1 ≤ a → 0 < c → c < b → 0 ≤ D →
      IsOpen U → (∀ z : ℂ, |z.re| ≤ b * a → z ∈ U) → DifferentiableOn ℂ M U →
      (∀ z : ℂ, |z.re| ≤ b * a →
        ‖M z‖ ≤ D * (a + |z.im|) ^ (-(3 : ℝ) / 4) ∧
        ‖deriv M z‖ ≤ D * (a + |z.im|) ^ (-(3 : ℝ) / 2) ∧
        ‖deriv (deriv M) z‖ ≤ D * (a + |z.im|) ^ (-(9 : ℝ) / 4)) →
      IsInvFourierCont (fun η : ℝ => M ((η : ℂ) * I))
        (invFourierCont (fun η : ℝ => M ((η : ℂ) * I))) ∧
      (∀ t : ℝ, t ≠ 0 →
        |t| * Real.exp (b * a * |t|) * ‖invFourierCont (fun η : ℝ => M ((η : ℂ) * I)) t‖ ≤ C * D) ∧
      (∀ q : ℕ,
        Integrable (fun t : ℝ =>
          |t| ^ q * Real.exp (c * a * |t|) * ‖invFourierCont (fun η : ℝ => M ((η : ℂ) * I)) t‖) volume ∧
        ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) *
            ‖invFourierCont (fun η : ℝ => M ((η : ℂ) * I)) t‖ ≤
          C * (q.factorial : ℝ) / ((b - c) * a) ^ q * D) := by
  obtain ⟨C, hC0, hdyad⟩ := Wave2.dyadic_three_quarter_inversion
  refine ⟨C, hC0, fun {E} _ _ _ {a b c D} {M} {U} ha hc hcb hD hU hsub hM hbd => ?_⟩
  obtain ⟨K_raw, hK_int, hK_ft, hK_pt, hK_mom⟩ := hdyad ha hc hcb hD hU hsub hM hbd
  have hd2_int : Integrable (deriv (deriv (fun η : ℝ => M ((η : ℂ) * I)))) volume :=
    holo_imag_d2_integrable_of_inv_sq ha (by linarith) hD (p := 9 / 4) (by norm_num) hU hsub hM
      fun z hz => by simpa [show -((9 : ℝ) / 4) = -(9 : ℝ) / 4 by ring] using (hbd z hz).2.2
  exact filtered_raw_to_canon (by linarith) hc hK_int hK_ft hd2_int hK_pt hK_mom

/-- Uniform-constant canonical dyadic inversion for `R^{-1/2 - 3k/4}` multipliers (ambient burning):
directly returns `IsInvFourierCont`, pointwise `t ≠ 0`, and `q : ℕ` moment bounds on
`invFourierCont`. -/
lemma dyadic_half_canon :
    ∃ C : ℝ, 0 < C ∧ ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      {a b c D : ℝ} {M : ℂ → E} {U : Set ℂ},
      1 ≤ a → 0 < c → c < b → 0 ≤ D →
      IsOpen U → (∀ z : ℂ, |z.re| ≤ b * a → z ∈ U) → DifferentiableOn ℂ M U →
      (∀ z : ℂ, |z.re| ≤ b * a →
        ‖M z‖ ≤ D * (a + |z.im|) ^ (-(1 : ℝ) / 2) ∧
        ‖deriv M z‖ ≤ D * (a + |z.im|) ^ (-(5 : ℝ) / 4) ∧
        ‖deriv (deriv M) z‖ ≤ D * (a + |z.im|) ^ (-(2 : ℝ))) →
      IsInvFourierCont (fun η : ℝ => M ((η : ℂ) * I))
        (invFourierCont (fun η : ℝ => M ((η : ℂ) * I))) ∧
      (∀ t : ℝ, t ≠ 0 →
        |t| * Real.exp (b * a * |t|) * ‖invFourierCont (fun η : ℝ => M ((η : ℂ) * I)) t‖ ≤ C * D) ∧
      (∀ q : ℕ,
        Integrable (fun t : ℝ =>
          |t| ^ q * Real.exp (c * a * |t|) * ‖invFourierCont (fun η : ℝ => M ((η : ℂ) * I)) t‖) volume ∧
        ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) *
            ‖invFourierCont (fun η : ℝ => M ((η : ℂ) * I)) t‖ ≤
          C * (q.factorial : ℝ) / ((b - c) * a) ^ q * D) := by
  obtain ⟨C, hC0, hdyad⟩ := Wave2.dyadic_half_inversion
  refine ⟨C, hC0, fun {E} _ _ _ {a b c D} {M} {U} ha hc hcb hD hU hsub hM hbd => ?_⟩
  obtain ⟨K_raw, hK_int, hK_ft, hK_pt, hK_mom⟩ := hdyad ha hc hcb hD hU hsub hM hbd
  have hd2_int : Integrable (deriv (deriv (fun η : ℝ => M ((η : ℂ) * I)))) volume :=
    holo_imag_d2_integrable_of_inv_sq ha (by linarith) hD (p := 2) le_rfl hU hsub hM
      fun z hz => (hbd z hz).2.2
  exact filtered_raw_to_canon (by linarith) hc hK_int hK_ft hd2_int hK_pt hK_mom

/-- Explicit causal exponential kernel `t ↦ 1_{t > 0} e^{-rt} v`. -/
noncomputable def causalExpKernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (r : ℝ) (v : E) (t : ℝ) : E :=
  if 0 < t then ((Real.exp (-(r * t)) : ℝ) : ℂ) • v else 0

lemma isInvFourierCont_causalExpKernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {r : ℝ} (hr : 0 < r) (v : E) :
    IsInvFourierCont (fun ω : ℝ => ((ω : ℂ) * I + (r : ℂ))⁻¹ • v) (causalExpKernel r v) :=
  isInvFourierCont_causalExp hr v

/-- Operator norm bound for rank-one CLM `f.smulRight v`. -/
lemma opNorm_smulRight_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E →L[ℂ] ℂ) (v : F) :
    ‖f.smulRight v‖ ≤ ‖f‖ * ‖v‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => by
    simp only [ContinuousLinearMap.smulRight_apply, norm_smul]
    calc ‖f x‖ * ‖v‖ ≤ (‖f‖ * ‖x‖) * ‖v‖ := mul_le_mul_of_nonneg_right (f.le_opNorm x) (norm_nonneg v)
      _ = ‖f‖ * ‖v‖ * ‖x‖ := by ring

/-- Pointwise exponential decay bound on `causalExpKernel r v` for `r ≥ a ≥ 1`, `b ≤ 1/2`. -/
lemma causalExpKernel_point_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a b r : ℝ} (ha : 1 ≤ a) (hb : b ≤ 1 / 2) (har : a ≤ r) (v : E) (t : ℝ) :
    |t| * Real.exp (b * a * |t|) * ‖causalExpKernel r v t‖ ≤ (2 / a) * ‖v‖ := by
  have ha0 : 0 < a := by linarith
  by_cases ht : 0 < t
  · simp only [causalExpKernel, ht, ↓reduceIte, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), abs_of_pos ht]
    have hcomb : Real.exp (b * a * t) * Real.exp (-(r * t)) ≤ Real.exp (-((a / 2) * t)) := by
      rw [← Real.exp_add]
      have hba : b * a ≤ a / 2 := by nlinarith
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hxexp : (a / 2) * t * Real.exp (-((a / 2) * t)) ≤ 1 := by
      have h1 : 1 + (a / 2) * t ≤ Real.exp ((a / 2) * t) := by
        linarith [Real.add_one_le_exp ((a / 2) * t)]
      have h2 := mul_le_mul_of_nonneg_right (show (a / 2) * t ≤ Real.exp ((a / 2) * t) by linarith)
        (Real.exp_pos (-((a / 2) * t))).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
    have hte : t * Real.exp (-((a / 2) * t)) ≤ 2 / a := by
      rw [le_div_iff₀ ha0]
      linarith
    calc t * Real.exp (b * a * t) * (Real.exp (-(r * t)) * ‖v‖)
        = (t * (Real.exp (b * a * t) * Real.exp (-(r * t)))) * ‖v‖ := by ring
      _ ≤ (t * Real.exp (-((a / 2) * t))) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcomb ht.le) (norm_nonneg v)
      _ ≤ (2 / a) * ‖v‖ := mul_le_mul_of_nonneg_right hte (norm_nonneg v)
  · simp only [causalExpKernel, ht, ↓reduceIte, norm_zero, mul_zero]
    positivity

/-- Weighted `t^q e^{c a |t|}` moment bound on `causalExpKernel r v` for `r ≥ a ≥ 1`, `0 ≤ c ≤ 1/2`. -/
lemma causalExpKernel_moment_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a c r : ℝ} (ha : 1 ≤ a) (_hc0 : 0 ≤ c) (hc : c ≤ 1 / 2) (har : a ≤ r) (v : E) (q : ℕ) :
    Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖causalExpKernel r v t‖) volume ∧
    ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖causalExpKernel r v t‖ ≤
      ((2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (r * a ^ q)) * ‖v‖ := by
  have ha0 : 0 < a := by linarith
  have hr0 : 0 < r := by linarith
  have hκ : 0 < r - c * a := by nlinarith
  have hκ_r : r / 2 ≤ r - c * a := by nlinarith
  have hκ_a : a / 2 ≤ r - c * a := by nlinarith
  have heq : (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖causalExpKernel r v t‖) =
      (Ioi (0 : ℝ)).indicator (fun t : ℝ => ‖v‖ * (t ^ q * Real.exp (-((r - c * a) * t)))) := by
    funext t
    by_cases ht : 0 < t
    · simp only [causalExpKernel, ht, ↓reduceIte, Set.indicator_of_mem (mem_Ioi.mpr ht),
        norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos ht]
      calc t ^ q * Real.exp (c * a * t) * (Real.exp (-(r * t)) * ‖v‖)
          = ‖v‖ * (t ^ q * (Real.exp (c * a * t) * Real.exp (-(r * t)))) := by ring
        _ = ‖v‖ * (t ^ q * Real.exp (-((r - c * a) * t))) := by
            rw [← Real.exp_add]; congr 3; ring
    · simp [causalExpKernel, ht]
  have hint_core : IntegrableOn (fun t : ℝ => t ^ q * Real.exp (-((r - c * a) * t))) (Ioi (0 : ℝ)) volume := by
    have hκ2 : 0 < (r - c * a) / 2 := half_pos hκ
    have hdom : IntegrableOn (fun t : ℝ => ((q.factorial : ℝ) / ((r - c * a) / 2) ^ q) *
        Real.exp (-(((r - c * a) / 2) * t))) (Ioi (0 : ℝ)) volume := by
      have h0 : IntegrableOn (fun t : ℝ => Real.exp (-((r - c * a) / 2) * t)) (Ioi (0 : ℝ)) volume :=
        integrableOn_exp_mul_Ioi (by linarith) 0
      exact IntegrableOn.congr_fun (h0.const_mul ((q.factorial : ℝ) / ((r - c * a) / 2) ^ q))
        (fun t _ => by congr 2; ring) measurableSet_Ioi
    refine hdom.mono'
      ((by fun_prop : Continuous fun t : ℝ => t ^ q * Real.exp (-((r - c * a) * t))).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => ?_))
    have ht0 : 0 ≤ t := le_of_lt ht
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : (((r - c * a) / 2) * t) ^ q / (q.factorial : ℝ) ≤ Real.exp (((r - c * a) / 2) * t) :=
      Real.pow_div_factorial_le_exp _ (by positivity) q
    have h2 : t ^ q * Real.exp (-(((r - c * a) / 2) * t)) ≤ (q.factorial : ℝ) / ((r - c * a) / 2) ^ q := by
      rw [mul_pow, div_le_iff₀ (by positivity)] at h1
      have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(((r - c * a) / 2) * t))).le
      rw [mul_assoc, mul_right_comm (Real.exp _), ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h3
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hsp : Real.exp (-((r - c * a) * t)) =
        Real.exp (-(((r - c * a) / 2) * t)) * Real.exp (-(((r - c * a) / 2) * t)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsp, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  rw [heq]
  refine ⟨IntegrableOn.integrable_indicator (hint_core.const_mul ‖v‖) measurableSet_Ioi, ?_⟩
  rw [integral_indicator measurableSet_Ioi, integral_const_mul, gamma_moment hκ q, mul_comm ‖v‖]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
  have hden : r * a ^ q / (2 : ℝ) ^ (q + 1) ≤ (r - c * a) ^ (q + 1) := by
    have h1 : (r / 2) * (a / 2) ^ q ≤ (r - c * a) * (r - c * a) ^ q :=
      mul_le_mul hκ_r (pow_le_pow_left₀ (by positivity) hκ_a q) (by positivity) hκ.le
    have h2 : (r / 2) * (a / 2) ^ q = r * a ^ q / (2 : ℝ) ^ (q + 1) := by
      rw [div_pow, pow_succ]; ring
    have h3 : (r - c * a) ^ (q + 1) = (r - c * a) * (r - c * a) ^ q := pow_succ' _ q
    linarith only [h1, h2, h3]
  calc (q.factorial : ℝ) / (r - c * a) ^ (q + 1)
      ≤ (q.factorial : ℝ) / (r * a ^ q / (2 : ℝ) ^ (q + 1)) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hden
    _ = (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (r * a ^ q) := by
        rw [div_div_eq_mul_div, mul_comm]

/-- Helper: `Integrable` and moment bound for a sum `K₁ + K₂`. -/
lemma moment_add_le {E : Type*} [NormedAddCommGroup E] {K₁ K₂ : ℝ → E} {c a B₁ B₂ : ℝ} {q : ℕ}
    (h1 : Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖K₁ t‖) volume)
    (h2 : Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖K₂ t‖) volume)
    (hm1 : ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K₁ t‖ ≤ B₁)
    (hm2 : ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K₂ t‖ ≤ B₂)
    (hmeas : AEStronglyMeasurable (fun t => K₁ t + K₂ t) volume) :
    Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖K₁ t + K₂ t‖) volume ∧
    ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K₁ t + K₂ t‖ ≤ B₁ + B₂ := by
  have hint : Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖K₁ t + K₂ t‖) volume := by
    refine (h1.add h2).mono'
      ((((continuous_abs.pow q).mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_abs))).aestronglyMeasurable).mul hmeas.norm)
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have htri := norm_add_le (K₁ t) (K₂ t)
    calc |t| ^ q * Real.exp (c * a * |t|) * ‖K₁ t + K₂ t‖
        ≤ |t| ^ q * Real.exp (c * a * |t|) * (‖K₁ t‖ + ‖K₂ t‖) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
      _ = |t| ^ q * Real.exp (c * a * |t|) * ‖K₁ t‖ +
            |t| ^ q * Real.exp (c * a * |t|) * ‖K₂ t‖ := by ring
  refine ⟨hint, ?_⟩
  calc ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K₁ t + K₂ t‖
      ≤ ∫ t : ℝ, (|t| ^ q * Real.exp (c * a * |t|) * ‖K₁ t‖ +
          |t| ^ q * Real.exp (c * a * |t|) * ‖K₂ t‖) := by
        refine integral_mono hint (h1.add h2) fun t => ?_
        have := mul_le_mul_of_nonneg_left (norm_add_le (K₁ t) (K₂ t))
          (by positivity : 0 ≤ |t| ^ q * Real.exp (c * a * |t|))
        linarith
    _ = (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K₁ t‖) +
          (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K₂ t‖) := integral_add h1 h2
    _ ≤ B₁ + B₂ := add_le_add hm1 hm2

/-- Helper: `Integrable` and moment bound for a difference `K₁ - K₂`. -/
lemma moment_sub_le {E : Type*} [NormedAddCommGroup E] {K₁ K₂ : ℝ → E} {c a B₁ B₂ : ℝ} {q : ℕ}
    (h1 : Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖K₁ t‖) volume)
    (h2 : Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖K₂ t‖) volume)
    (hm1 : ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K₁ t‖ ≤ B₁)
    (hm2 : ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K₂ t‖ ≤ B₂)
    (hmeas : AEStronglyMeasurable (fun t => K₁ t - K₂ t) volume) :
    Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖K₁ t - K₂ t‖) volume ∧
    ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K₁ t - K₂ t‖ ≤ B₁ + B₂ := by
  have h2' : Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖-K₂ t‖) volume := by
    simpa [norm_neg] using h2
  have hm2' : ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖-K₂ t‖ ≤ B₂ := by
    simpa [norm_neg] using hm2
  have hsub : ∀ t, K₁ t - K₂ t = K₁ t + (-K₂ t) := fun t => sub_eq_add_neg _ _
  simp_rw [hsub] at hmeas ⊢
  exact moment_add_le h1 h2' hm1 hm2' hmeas

/-- Helper: `Integrable` and moment bound for `L ∘ K` with `L` a CLM of norm `≤ B_L`. -/
lemma moment_comp_clm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E →L[ℂ] F) {K : ℝ → E}
    {c a B_L B_K : ℝ} {q : ℕ} (hBL : ‖L‖ ≤ B_L)
    (hK : Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖K t‖) volume)
    (hmK : ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K t‖ ≤ B_K)
    (hmeas : AEStronglyMeasurable K volume) :
    Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖L (K t)‖) volume ∧
    ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖L (K t)‖ ≤ B_L * B_K := by
  have hBL0 : 0 ≤ B_L := (norm_nonneg L).trans hBL
  have hint : Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖L (K t)‖) volume := by
    refine (hK.const_mul B_L).mono'
      ((((continuous_abs.pow q).mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_abs))).aestronglyMeasurable).mul
        (L.continuous.comp_aestronglyMeasurable hmeas).norm)
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    calc |t| ^ q * Real.exp (c * a * |t|) * ‖L (K t)‖
        ≤ |t| ^ q * Real.exp (c * a * |t|) * (B_L * ‖K t‖) :=
          mul_le_mul_of_nonneg_left
            ((L.le_opNorm (K t)).trans (mul_le_mul_of_nonneg_right hBL (norm_nonneg _)))
            (by positivity)
      _ = B_L * (|t| ^ q * Real.exp (c * a * |t|) * ‖K t‖) := by ring
  refine ⟨hint, ?_⟩
  calc ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖L (K t)‖
      ≤ ∫ t : ℝ, B_L * (|t| ^ q * Real.exp (c * a * |t|) * ‖K t‖) := by
        refine integral_mono hint (hK.const_mul B_L) fun t => ?_
        calc |t| ^ q * Real.exp (c * a * |t|) * ‖L (K t)‖
            ≤ |t| ^ q * Real.exp (c * a * |t|) * (B_L * ‖K t‖) :=
              mul_le_mul_of_nonneg_left
                ((L.le_opNorm (K t)).trans (mul_le_mul_of_nonneg_right hBL (norm_nonneg _)))
                (by positivity)
          _ = B_L * (|t| ^ q * Real.exp (c * a * |t|) * ‖K t‖) := by ring
    _ = B_L * ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K t‖ := integral_const_mul _ _
    _ ≤ B_L * B_K := mul_le_mul_of_nonneg_left hmK hBL0

/-- Helper: partial fractions for the filtered central multipliers `(ϖ/(z+ϖ))/(z+a)` and
`(zϖ/(z+ϖ))/(z+a)`. -/
lemma partial_frac_filter {z a ϖ : ℂ} (hza : z + a ≠ 0) (hzϖ : z + ϖ ≠ 0) (hϖa : ϖ - a ≠ 0) :
    (ϖ / (z + ϖ)) * (z + a)⁻¹ =
      (ϖ / (ϖ - a)) * (z + a)⁻¹ + (-(ϖ / (ϖ - a))) * (z + ϖ)⁻¹ ∧
    (z * ϖ / (z + ϖ)) * (z + a)⁻¹ =
      (-(a * ϖ / (ϖ - a))) * (z + a)⁻¹ + (ϖ ^ 2 / (ϖ - a)) * (z + ϖ)⁻¹ := by
  constructor <;> { field_simp [hza, hzϖ, hϖa]; ring }

/-- Abstract ℂ-module partial-fraction split for the full artificial filtered field in `X²`
(polymorphic in `E` so `abel` runs in <1ms without touching `X2Space`). -/
private lemma central_filter_split_X {E : Type*} [AddCommGroup E] [Module ℂ E]
    {z a ϖ : ℂ} (hza : z + a ≠ 0) (hzϖ : z + ϖ ≠ 0) (hϖa : ϖ - a ≠ 0)
    (R0 F0 x0 x1 : E) (p0 c0 c1 s0 s1 : ℂ) :
    R0 + (z + a)⁻¹ • (s0 • x0 + s1 • x1) -
        ((ϖ / (z + ϖ)) * (p0 + (z + a)⁻¹ * (s0 * c0 + s1 * c1))) • F0 =
    (R0 - ((ϖ / (z + ϖ)) * p0) • F0) +
      ((z + a)⁻¹ • ((s0 • x0 - ((ϖ / (ϖ - a)) * c0 * s0) • F0) +
                    (s1 • x1 - ((ϖ / (ϖ - a)) * c1 * s1) • F0)) +
       (z + ϖ)⁻¹ • (((ϖ / (ϖ - a)) * c0 * s0) • F0 +
                    ((ϖ / (ϖ - a)) * c1 * s1) • F0)) := by
  obtain ⟨hpf, -⟩ := partial_frac_filter hza hzϖ hϖa
  have hsc : ∀ c s : ℂ,
      -((ϖ / (z + ϖ)) * ((z + a)⁻¹ * (s * c))) =
        -((z + a)⁻¹ * ((ϖ / (ϖ - a)) * c * s)) + (z + ϖ)⁻¹ * ((ϖ / (ϖ - a)) * c * s) := fun c s => by
    linear_combination -(s * c) * hpf
  have hF : ((ϖ / (z + ϖ)) * (p0 + (z + a)⁻¹ * (s0 * c0 + s1 * c1))) • F0 =
      ((ϖ / (z + ϖ)) * p0) • F0 +
      ((ϖ / (z + ϖ)) * ((z + a)⁻¹ * (s0 * c0))) • F0 +
      ((ϖ / (z + ϖ)) * ((z + a)⁻¹ * (s1 * c1))) • F0 := by
    rw [← add_smul, ← add_smul]; congr 1; ring
  rw [hF]
  have hstep : ∀ c s : ℂ,
      -(((ϖ / (z + ϖ)) * ((z + a)⁻¹ * (s * c))) • F0) =
        -(((z + a)⁻¹ * ((ϖ / (ϖ - a)) * c * s)) • F0) +
        ((z + ϖ)⁻¹ * ((ϖ / (ϖ - a)) * c * s)) • F0 := fun c s => by
    rw [← neg_smul, hsc c s, add_smul, neg_smul]
  simp only [smul_add, smul_neg, smul_smul, sub_eq_add_neg, neg_add]
  rw [hstep c0 s0, hstep c1 s1]
  abel_nf

/-- Variant of `central_filter_split_X` matching `(VG_raw - VG_fil)` and `VG_fil`. -/
private lemma central_filter_split_X2 {E : Type*} [AddCommGroup E] [Module ℂ E]
    {z a ϖ : ℂ} (hza : z + a ≠ 0) (hzϖ : z + ϖ ≠ 0) (hϖa : ϖ - a ≠ 0)
    (R0 F0 x0 x1 : E) (p0 c0 c1 s0 s1 : ℂ) :
    R0 + (z + a)⁻¹ • (s0 • x0 + s1 • x1) -
        ((ϖ / (z + ϖ)) * (p0 + (z + a)⁻¹ * (s0 * c0 + s1 * c1))) • F0 =
    (R0 - ((ϖ / (z + ϖ)) * p0) • F0) +
      ((z + a)⁻¹ • ((s0 • x0 + s1 • x1) -
                    (((ϖ / (ϖ - a)) * c0 * s0) • F0 + ((ϖ / (ϖ - a)) * c1 * s1) • F0)) +
       (z + ϖ)⁻¹ • (((ϖ / (ϖ - a)) * c0 * s0) • F0 +
                    ((ϖ / (ϖ - a)) * c1 * s1) • F0)) := by
  refine (central_filter_split_X hza hzϖ hϖa R0 F0 x0 x1 p0 c0 c1 s0 s1).trans ?_
  simp only [smul_add, smul_neg, sub_eq_add_neg, neg_add]
  abel_nf

/-- Abstract ℂ-module partial-fraction split for the full artificial filtered field in `Y₀`
(with `φ_i = χ_i + c_i F_a`). -/
private lemma central_filter_split_Y {E : Type*} [AddCommGroup E] [Module ℂ E]
    {z a ϖ : ℂ} (hza : z + a ≠ 0) (hzϖ : z + ϖ ≠ 0) (hϖa : ϖ - a ≠ 0)
    (U0 F0 φ0 φ1 χ0 χ1 : E) (p0 c0 c1 s0 s1 : ℂ)
    (hφ0 : φ0 = χ0 + c0 • F0) (hφ1 : φ1 = χ1 + c1 • F0) :
    U0 + (z + a)⁻¹ • (s0 • φ0 + s1 • φ1) -
        ((ϖ / (z + ϖ)) * (p0 + (z + a)⁻¹ * (s0 * c0 + s1 * c1))) • F0 =
    (U0 - ((ϖ / (z + ϖ)) * p0) • F0) +
      (z + a)⁻¹ • ((s0 • χ0 - (a * c0 / (ϖ - a) * s0) • F0) +
                   (s1 • χ1 - (a * c1 / (ϖ - a) * s1) • F0)) +
      (z + ϖ)⁻¹ • (((ϖ / (ϖ - a)) * c0 * s0) • F0 +
                   ((ϖ / (ϖ - a)) * c1 * s1) • F0) := by
  subst hφ0; subst hφ1
  have hsc : ∀ c s : ℂ,
      (z + a)⁻¹ * (s * c) - (ϖ / (z + ϖ)) * ((z + a)⁻¹ * (s * c)) =
        -((z + a)⁻¹ * (a * c / (ϖ - a) * s)) + (z + ϖ)⁻¹ * ((ϖ / (ϖ - a)) * c * s) := fun c s => by
    field_simp [hza, hzϖ, hϖa]; ring
  have hF : ((ϖ / (z + ϖ)) * (p0 + (z + a)⁻¹ * (s0 * c0 + s1 * c1))) • F0 =
      ((ϖ / (z + ϖ)) * p0) • F0 +
      ((ϖ / (z + ϖ)) * ((z + a)⁻¹ * (s0 * c0))) • F0 +
      ((ϖ / (z + ϖ)) * ((z + a)⁻¹ * (s1 * c1))) • F0 := by
    rw [← add_smul, ← add_smul]; congr 1; ring
  have hstep : ∀ c s : ℂ,
      ((z + a)⁻¹ * (s * c)) • F0 + -(((ϖ / (z + ϖ)) * ((z + a)⁻¹ * (s * c))) • F0) =
        -(((z + a)⁻¹ * (a * c / (ϖ - a) * s)) • F0) +
        ((z + ϖ)⁻¹ * ((ϖ / (ϖ - a)) * c * s)) • F0 := fun c s => by
    rw [← sub_eq_add_neg, ← sub_smul, hsc c s, add_smul, neg_smul]
  rw [hF]
  simp only [smul_add, smul_neg, smul_smul, sub_eq_add_neg, neg_add]
  have h0 := hstep c0 s0
  have h1 := hstep c1 s1
  have hLHS : U0 + (((z + a)⁻¹ * s0) • χ0 + ((z + a)⁻¹ * (s0 * c0)) • F0 +
      (((z + a)⁻¹ * s1) • χ1 + ((z + a)⁻¹ * (s1 * c1)) • F0)) +
      (-(((ϖ / (z + ϖ)) * p0) • F0) + -(((ϖ / (z + ϖ)) * ((z + a)⁻¹ * (s0 * c0))) • F0) +
        -(((ϖ / (z + ϖ)) * ((z + a)⁻¹ * (s1 * c1))) • F0)) =
      (U0 + -(((ϖ / (z + ϖ)) * p0) • F0)) + ((z + a)⁻¹ * s0) • χ0 + ((z + a)⁻¹ * s1) • χ1 +
      (((z + a)⁻¹ * (s0 * c0)) • F0 + -(((ϖ / (z + ϖ)) * ((z + a)⁻¹ * (s0 * c0))) • F0)) +
      (((z + a)⁻¹ * (s1 * c1)) • F0 + -(((ϖ / (z + ϖ)) * ((z + a)⁻¹ * (s1 * c1))) • F0)) := by abel_nf
  rw [hLHS, h0, h1]
  abel_nf

/-- Helper: rate-change algebraic identity `ϖ/(z+ϖ) = (ϖ/P)(P/(z+P)) + (1 - ϖ/P)(ϖ/(z+ϖ))(P/(z+P))`. -/
lemma rate_change_identity {z P ϖ : ℂ} (hP : P ≠ 0) (hzP : z + P ≠ 0) (hzϖ : z + ϖ ≠ 0) :
    ϖ / (z + ϖ) = (ϖ / P) * (P / (z + P)) + (1 - ϖ / P) * ((ϖ / (z + ϖ)) * (P / (z + P))) := by
  field_simp [hP, hzP, hzϖ]; ring

/-- Helper: `PiCenY0` expands as `∑ i : Fin 2, ψ_i • φY_i` whenever `PiCen = ∑ i, ψ_i • φX_i`. -/
lemma PiCenY0_eq_sum_modes {K K' : ℝ → ℝ → ℝ} {ν β M : ℝ}
    (ha : 0 < famA K K' ν β) (hP0 : 0 < famP K K' ν β)
    (φX : Fin 2 → X2Space (famA K K' ν β)) (ψ : Fin 2 → X2Space (famA K K' ν β) →L[ℂ] ℂ)
    (hφ_dom : ∀ i : Fin 2, R10.pairFormDomain ha (φX i))
    (hPi_sum : ∀ g : X2Space (famA K K' ν β), PiCen K K' ν β g = ∑ i : Fin 2, ψ i g • φX i) :
    PiCenY0 K K' ν β M =
      ∑ i : Fin 2, (ψ i).smulRight (toY0 (M := M) ha (prof K K' ν β) hP0 (φX i) (hφ_dom i)) := by
  refine PiCenY0_eq_of_spec ha hP0 _ fun g => ?_
  have h0 := (hφ_dom 0).smul (ψ 0 g)
  have h1 := (hφ_dom 1).smul (ψ 1 g)
  have hsum_dom : R10.pairFormDomain ha (PiCen K K' ν β g) := by
    rw [hPi_sum g, Fin.sum_univ_two]; exact h0.add h1
  refine ⟨hsum_dom, ?_⟩
  have heq : PiCen K K' ν β g = ψ 0 g • φX 0 + ψ 1 g • φX 1 := by
    rw [hPi_sum g, Fin.sum_univ_two]
  have htoY : toY0 (M := M) ha (prof K K' ν β) hP0 (PiCen K K' ν β g) hsum_dom =
      toY0 (M := M) ha (prof K K' ν β) hP0 (ψ 0 g • φX 0 + ψ 1 g • φX 1) (h0.add h1) :=
    toY0_congr_vec heq hsum_dom (h0.add h1)
  rw [htoY, toY0_add h0 h1, toY0_smul _ (hφ_dom 0), toY0_smul _ (hφ_dom 1)]
  simp [Fin.sum_univ_two]

/-- Helper: `‖T ^ m‖ ≤ B ^ m` for a bounded endomorphism `T : 𝒳 →L[ℂ] 𝒳` with `‖T‖ ≤ B`. -/
lemma clm_opNorm_pow_le {𝒳 : Type*} [NormedAddCommGroup 𝒳] [NormedSpace ℂ 𝒳]
    (T : 𝒳 →L[ℂ] 𝒳) {B : ℝ} (hT : ‖T‖ ≤ B) (m : ℕ) :
    ‖T ^ m‖ ≤ B ^ m := by
  have hB0 : 0 ≤ B := (norm_nonneg T).trans hT
  induction m with
  | zero => rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
  | succ k ih =>
      rw [pow_succ, pow_succ]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul ih hT (norm_nonneg T) (pow_nonneg hB0 k))

end DyadicCanon

/-! ### Section 2: Shared Reduced + Full Ordinary Kernel Engine and `ordinarykernelv4:theorem` -/

section OrdinaryTheorem

/-- Explicit uniform pointwise and moment constants for `ordinarykernelv4_theorem_actual`
(depending ONLY on `Cdyad, b, c, c₁, c₂, Cstar`). -/
noncomputable def ordThmPtConst (Cdyad c₁ c₂ Cstar : ℝ) : ℝ :=
  let Bmax := max (ordinaryBandConst c₂ Cstar 0)
    (max (ordinaryBandConst c₂ Cstar 1) (ordinaryBandConst c₂ Cstar 2))
  3 * Cdyad * Bmax + 24 * (1 + c₂ + 1 / c₁)

noncomputable def ordThmMomConst (Cdyad b c c₁ c₂ Cstar : ℝ) (q : ℕ) : ℝ :=
  let Bmax := max (ordinaryBandConst c₂ Cstar 0)
    (max (ordinaryBandConst c₂ Cstar 1) (ordinaryBandConst c₂ Cstar 2))
  (3 * Cdyad * Bmax / (b - c) ^ q + 16 * (2 : ℝ) ^ (q + 1) * (1 + c₂ + 1 / c₁)) * (q.factorial : ℝ)

lemma ordThmPtConst_pos {Cdyad c₁ c₂ Cstar : ℝ} (hCd : 0 < Cdyad) (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (hCs : 0 < Cstar) : 0 < ordThmPtConst Cdyad c₁ c₂ Cstar := by
  unfold ordThmPtConst
  have hB0 := ordinaryBandConst_pos hc₂ hCs 0
  have hB : 0 < max (ordinaryBandConst c₂ Cstar 0)
      (max (ordinaryBandConst c₂ Cstar 1) (ordinaryBandConst c₂ Cstar 2)) :=
    lt_of_lt_of_le hB0 (le_max_left _ _)
  positivity

lemma ordThmMomConst_pos {Cdyad b c c₁ c₂ Cstar : ℝ} (hCd : 0 < Cdyad) (hcb : c < b)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hCs : 0 < Cstar) (q : ℕ) :
    0 < ordThmMomConst Cdyad b c c₁ c₂ Cstar q := by
  unfold ordThmMomConst
  have hB0 := ordinaryBandConst_pos hc₂ hCs 0
  have hB : 0 < max (ordinaryBandConst c₂ Cstar 0)
      (max (ordinaryBandConst c₂ Cstar 1) (ordinaryBandConst c₂ Cstar 2)) :=
    lt_of_lt_of_le hB0 (le_max_left _ _)
  have hbc : 0 < b - c := by linarith
  have hfac : (0 : ℝ) < (q.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos q
  positivity

set_option maxHeartbeats 2400000 in
/-- Per-parameter-point worker for `ordinarykernelv4:theorem`: given the `ordinary_obs_package`
and `central_modes_package` data at one `(ν, β, ϖ)`, establishes `IsInvFourierCont`, pointwise,
and moment bounds for `Kord`, `KordPin`, `KordFull`, `KordPinFull` with uniform constants
`ordThmPtConst` and `ordThmMomConst`. -/
private lemma ordinarykernelv4_pointwise_step
    {K K' : ℝ → ℝ → ℝ} {ν β M c₁ c₂ b c Cstar N Cdyad ϖ : ℝ} {ω : ℝ → ℝ}
    (ha : 0 < famA K K' ν β) (hP0 : 0 < famP K K' ν β)
    (ha1 : 1 ≤ famA K K' ν β) (hP1 : 1 ≤ famP K K' ν β)
    (hc : 0 < c) (hcb : c < b) (hb : b ≤ 1 / 4)
    (hc₁ : 0 < c₁) (hϖa : 2 * famA K K' ν β ≤ ϖ)
    (hϖ1 : c₁ * famP K K' ν β ≤ ϖ) (hϖ2 : ϖ ≤ c₂ * famP K K' ν β)
    (hCs : 0 < Cstar) (hN : 1 ≤ N) (hCd : 0 < Cdyad)
    (hdyad : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      {a' b' c' D : ℝ} {M' : ℂ → E} {U : Set ℂ},
      1 ≤ a' → 0 < c' → c' < b' → 0 ≤ D →
      IsOpen U → (∀ z : ℂ, |z.re| ≤ b' * a' → z ∈ U) → DifferentiableOn ℂ M' U →
      (∀ z : ℂ, |z.re| ≤ b' * a' →
        ‖M' z‖ ≤ D * (a' + |z.im|) ^ (-(3 : ℝ) / 4) ∧
        ‖deriv M' z‖ ≤ D * (a' + |z.im|) ^ (-(3 : ℝ) / 2) ∧
        ‖deriv (deriv M') z‖ ≤ D * (a' + |z.im|) ^ (-(9 : ℝ) / 4)) →
      IsInvFourierCont (fun η : ℝ => M' ((η : ℂ) * I))
        (invFourierCont (fun η : ℝ => M' ((η : ℂ) * I))) ∧
      (∀ t : ℝ, t ≠ 0 →
        |t| * Real.exp (b' * a' * |t|) * ‖invFourierCont (fun η : ℝ => M' ((η : ℂ) * I)) t‖ ≤ Cdyad * D) ∧
      (∀ q : ℕ,
        Integrable (fun t : ℝ =>
          |t| ^ q * Real.exp (c' * a' * |t|) * ‖invFourierCont (fun η : ℝ => M' ((η : ℂ) * I)) t‖) volume ∧
        ∫ t : ℝ, |t| ^ q * Real.exp (c' * a' * |t|) *
            ‖invFourierCont (fun η : ℝ => M' ((η : ℂ) * I)) t‖ ≤
          Cdyad * (q.factorial : ℝ) / ((b' - c') * a') ^ q * D))
    {U : Set ℂ} (hU : IsOpen U) (hU_sub : ∀ z : ℂ, |z.re| ≤ b * famA K K' ν β → z ∈ U)
    (hRQ_d : ∀ z ∈ U, HasDerivAt (RQ K K' ν β) (-(RQ K K' ν β z * RQ K K' ν β z)) z)
    (hU_d : ∀ z ∈ U, HasDerivAt (Uobs K K' ν β M)
      (-((Uobs K K' ν β M z).comp (RQ K K' ν β z))) z)
    (hℓ : ‖pinY0 K K' ν β M ω‖ ≤ N / famP K K' ν β)
    (hFa : ‖FaY0 K K' ν β M‖ ≤ N * famP K K' ν β)
    (hRQ_lo : ∀ z : ℂ, |z.re| ≤ b * famA K K' ν β → famA K K' ν β + |z.im| ≤ Cstar * famP K K' ν β ^ 2 →
      ‖RQ K K' ν β z‖ ≤ N * (famA K K' ν β + |z.im|) ^ (-(3 : ℝ) / 4))
    (hRQ_hi : ∀ z : ℂ, |z.re| ≤ b * famA K K' ν β → Cstar * famP K K' ν β ^ 2 ≤ famA K K' ν β + |z.im| →
      ‖RQ K K' ν β z‖ ≤ N * (famA K K' ν β + |z.im|) ^ (-(1 : ℝ)))
    (hobs_lo : ∀ z : ℂ, |z.re| ≤ b * famA K K' ν β → famA K K' ν β + |z.im| ≤ Cstar * famP K K' ν β ^ 2 →
      ‖Uobs K K' ν β M z‖ ≤ N * (famP K K' ν β * ‖RQ K K' ν β z‖ +
        √(famP K K' ν β) * ‖RQ K K' ν β z‖ ^ ((3 : ℝ) / 4)))
    (hobs_hi : ∀ z : ℂ, |z.re| ≤ b * famA K K' ν β → Cstar * famP K K' ν β ^ 2 ≤ famA K K' ν β + |z.im| →
      ‖Uobs K K' ν β M z‖ ≤ N * √(famP K K' ν β) * (famA K K' ν β + |z.im|) ^ (-(3 : ℝ) / 4))
    (φX : Fin 2 → X2Space (famA K K' ν β)) (ψ : Fin 2 → X2Space (famA K K' ν β) →L[ℂ] ℂ)
    (hφ_dom : ∀ i : Fin 2, R10.pairFormDomain ha (φX i))
    (hPi_sum : ∀ g : X2Space (famA K K' ν β), PiCen K K' ν β g = ∑ i : Fin 2, ψ i g • φX i)
    (hψ_bd : ∀ i : Fin 2, ‖ψ i‖ ≤ N)
    (hpin_split : ∀ i : Fin 2,
      let φY := toY0 (M := M) ha (prof K K' ν β) hP0 (φX i) (hφ_dom i)
      let c_i := pinY0 K K' ν β M ω φY
      let χ_i := φY - c_i • FaY0 K K' ν β M
      ‖c_i‖ ≤ N / famP K K' ν β ∧ ‖χ_i‖ ≤ N / famP K K' ν β) :
    let a := famA K K' ν β
    let P := famP K K' ν β
    let C_pt := ordThmPtConst Cdyad c₁ c₂ Cstar
    let C_mom := ordThmMomConst Cdyad b c c₁ c₂ Cstar
    IsInvFourierCont (fun η => Mord K K' ν β M ω ϖ ((η : ℂ) * I)) (Kord K K' ν β M ω ϖ) ∧
    IsInvFourierCont (fun η => pinM K K' ν β M ω ((η : ℂ) * I)) (KordPin K K' ν β M ω) ∧
    IsInvFourierCont (fun η => MordArt K K' ν β M ω ϖ ((η : ℂ) * I)) (KordFull K K' ν β M ω ϖ) ∧
    IsInvFourierCont (fun η => pinMArt K K' ν β M ω ((η : ℂ) * I)) (KordPinFull K K' ν β M ω) ∧
    (∀ t : ℝ, t ≠ 0 →
      |t| * Real.exp (b * a * |t|) * ‖Kord K K' ν β M ω ϖ t‖ ≤ C_pt * N ^ 6 * P ∧
      |t| * Real.exp (b * a * |t|) * ‖KordPin K K' ν β M ω t‖ ≤ C_pt * N ^ 6 ∧
      |t| * Real.exp (b * a * |t|) * ‖KordFull K K' ν β M ω ϖ t‖ ≤ C_pt * (a + 1) * N ^ 6 * P ∧
      |t| * Real.exp (b * a * |t|) * ‖KordPinFull K K' ν β M ω t‖ ≤ C_pt * N ^ 6) ∧
    (∀ q : ℕ,
      Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖Kord K K' ν β M ω ϖ t‖) volume ∧
      Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖KordPin K K' ν β M ω t‖) volume ∧
      Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖KordFull K K' ν β M ω ϖ t‖) volume ∧
      Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖KordPinFull K K' ν β M ω t‖) volume ∧
      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖Kord K K' ν β M ω ϖ t‖ ≤ C_mom q * N ^ 6 * P / a ^ q ∧
      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖KordPin K K' ν β M ω t‖ ≤ C_mom q * N ^ 6 / a ^ q ∧
      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖KordFull K K' ν β M ω ϖ t‖ ≤
        C_mom q * (a + 1) * N ^ 6 * P / a ^ q ∧
      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖KordPinFull K K' ν β M ω t‖ ≤
        C_mom q * N ^ 6 / a ^ q) := by
  let a := famA K K' ν β
  let P := famP K K' ν β
  have ha0 : 0 < a := ha
  have ha1_let : 1 ≤ a := ha1
  have hP0_let : 0 < P := hP0
  have hϖa_let : 2 * a ≤ ϖ := hϖa
  have hϖ0 : 0 < ϖ := by linarith
  have hc₂ : 0 < c₂ := by
    have : c₁ * P ≤ c₂ * P := hϖ1.trans hϖ2
    have h1 : c₁ ≤ c₂ := le_of_mul_le_mul_right this hP0
    linarith
  have hbc : 0 < b - c := by linarith
  have hϖ_sub : ϖ / 2 ≤ ϖ - a := by linarith
  have hϖ_sub0 : 0 < ϖ - a := by linarith
  have hϖ_over : ϖ / (ϖ - a) ≤ 2 := by rw [div_le_iff₀ hϖ_sub0]; linarith
  have hN_pow : ∀ m ≤ 6, N ^ m ≤ N ^ 6 := fun m hm => pow_le_pow_right₀ hN hm
  -- 1. Uniform band derivatives for `WM, kM, vM, pinM`
  obtain ⟨hV_open, hV_sub, hW_diff, hk_diff, hv_diff, hpin_diff, hband⟩ :=
    ordinarykernelv4_bands_uniform ha1 hP1 hb hϖa hϖ2 hCs hN hU hU_sub
      (RQ K K' ν β) (Uobs K K' ν β M) hRQ_d hU_d (pinY0 K K' ν β M ω) (FaY0 K K' ν β M)
      hℓ hFa hRQ_lo hRQ_hi hobs_lo hobs_hi
  set Bmax : ℝ := max (ordinaryBandConst c₂ Cstar 0)
    (max (ordinaryBandConst c₂ Cstar 1) (ordinaryBandConst c₂ Cstar 2))
  have hBmax0 : 0 < Bmax := lt_of_lt_of_le (ordinaryBandConst_pos hc₂ hCs 0) (le_max_left _ _)
  have hunif : ∀ j ≤ 2, ∀ z : ℂ, |z.re| ≤ b * a →
      (‖iteratedDeriv j (WM K K' ν β M ω ϖ) z‖ + ‖iteratedDeriv j (kM K K' ν β M ω ϖ) z‖ +
        ‖iteratedDeriv j (vM K K' ν β M ω ϖ) z‖ ≤
          Bmax * N ^ 6 * P * (a + |z.im|) ^ (-(3 * ((j : ℝ) + 1) / 4))) ∧
      ‖iteratedDeriv j (pinM K K' ν β M ω) z‖ ≤
        Bmax * N ^ 6 * (a + |z.im|) ^ (-(3 * ((j : ℝ) + 1) / 4)) := by
    intro j hj z hz
    set R := a + |z.im|
    have hR1 : 1 ≤ R := by unfold R; linarith [abs_nonneg z.im]
    have hCj : ordinaryBandConst c₂ Cstar j ≤ Bmax := by
      unfold Bmax; interval_cases j
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    have hNj : N ^ (j + 4) ≤ N ^ 6 := hN_pow (j + 4) (by omega)
    have hsqrtP : √P ≤ P := by rw [Real.sqrt_le_left hP0.le]; exact le_self_pow₀ hP1 (by norm_num)
    have hPinv : P ^ (-(1 : ℝ) / 2) ≤ 1 := by
      calc P ^ (-(1 : ℝ) / 2) ≤ P ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
        _ = 1 := Real.rpow_zero P
    have hRpow : R ^ (-(3 : ℝ) / 4 - (j : ℝ)) ≤ R ^ (-(3 * ((j : ℝ) + 1) / 4)) :=
      Real.rpow_le_rpow_of_exponent_le hR1 (by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith)
    obtain ⟨hlo, hhi⟩ := hband j z hz
    rcases le_or_gt R (Cstar * P ^ 2) with hR | hR
    · obtain ⟨h1, h2⟩ := hlo hR
      refine ⟨h1.trans ?_, h2.trans ?_⟩
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul hCj hNj (by positivity) hBmax0.le) hP0.le)
          (by positivity)
      · exact mul_le_mul_of_nonneg_right (mul_le_mul hCj hNj (by positivity) hBmax0.le) (by positivity)
    · obtain ⟨h1, h2⟩ := hhi hR.le
      refine ⟨h1.trans ?_, h2.trans ?_⟩
      · exact mul_le_mul
          (mul_le_mul (mul_le_mul hCj hNj (by positivity) hBmax0.le) hsqrtP (Real.sqrt_nonneg _) (by positivity))
          hRpow (by positivity) (by positivity)
      · calc ordinaryBandConst c₂ Cstar j * N ^ (j + 4) * P ^ (-(1 : ℝ) / 2) * R ^ (-(3 : ℝ) / 4 - (j : ℝ))
            ≤ (Bmax * N ^ 6) * 1 * R ^ (-(3 * ((j : ℝ) + 1) / 4)) :=
              mul_le_mul (mul_le_mul (mul_le_mul hCj hNj (by positivity) hBmax0.le) hPinv (by positivity) (by positivity))
                hRpow (by positivity) (by positivity)
          _ = Bmax * N ^ 6 * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by ring
  -- 2. Invert `WM`, `kM`, `vM`, `pinM` via `hdyad` into canonical `invFourierCont`
  have hcomp_inv : ∀ (F : ℂ → X2Space a →L[ℂ] Y0Space a P M),
      DifferentiableOn ℂ F (U ∩ {z : ℂ | -(ϖ / 2) < z.re}) →
      (∀ j ≤ 2, ∀ z : ℂ, |z.re| ≤ b * a →
        ‖iteratedDeriv j F z‖ ≤ Bmax * N ^ 6 * P * (a + |z.im|) ^ (-(3 * ((j : ℝ) + 1) / 4))) →
      IsInvFourierCont (fun η => F ((η : ℂ) * I)) (invFourierCont (fun η => F ((η : ℂ) * I))) ∧
      (∀ t ≠ 0, |t| * Real.exp (b * a * |t|) * ‖invFourierCont (fun η => F ((η : ℂ) * I)) t‖ ≤
        Cdyad * (Bmax * N ^ 6 * P)) ∧
      (∀ q : ℕ,
        Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖invFourierCont (fun η => F ((η : ℂ) * I)) t‖) volume ∧
        ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖invFourierCont (fun η => F ((η : ℂ) * I)) t‖ ≤
          Cdyad * (q.factorial : ℝ) / ((b - c) * a) ^ q * (Bmax * N ^ 6 * P)) := fun F hFd hFb =>
    hdyad ha1 hc hcb (by positivity) hV_open hV_sub hFd fun z hz => by
      refine ⟨?_, ?_, ?_⟩
      · have h0 := hFb 0 (by norm_num) z hz; rw [iteratedDeriv_zero] at h0; convert h0 using 2; norm_num
      · have h1 := hFb 1 (by norm_num) z hz; rw [iteratedDeriv_one] at h1; convert h1 using 2; norm_num
      · have h2 := hFb 2 (by norm_num) z hz; rw [iteratedDeriv_succ, iteratedDeriv_one] at h2; convert h2 using 2; norm_num
  have hscal_inv : ∀ (F : ℂ → X2Space a →L[ℂ] ℂ) (D : ℝ), 0 ≤ D →
      DifferentiableOn ℂ F (U ∩ {z : ℂ | -(ϖ / 2) < z.re}) →
      (∀ j ≤ 2, ∀ z : ℂ, |z.re| ≤ b * a →
        ‖iteratedDeriv j F z‖ ≤ D * (a + |z.im|) ^ (-(3 * ((j : ℝ) + 1) / 4))) →
      IsInvFourierCont (fun η => F ((η : ℂ) * I)) (invFourierCont (fun η => F ((η : ℂ) * I))) ∧
      (∀ t ≠ 0, |t| * Real.exp (b * a * |t|) * ‖invFourierCont (fun η => F ((η : ℂ) * I)) t‖ ≤ Cdyad * D) ∧
      (∀ q : ℕ,
        Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖invFourierCont (fun η => F ((η : ℂ) * I)) t‖) volume ∧
        ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖invFourierCont (fun η => F ((η : ℂ) * I)) t‖ ≤
          Cdyad * (q.factorial : ℝ) / ((b - c) * a) ^ q * D) := fun F D hD hFd hFb =>
    hdyad ha1 hc hcb hD hV_open hV_sub hFd fun z hz => by
      refine ⟨?_, ?_, ?_⟩
      · have h0 := hFb 0 (by norm_num) z hz; rw [iteratedDeriv_zero] at h0; convert h0 using 2; norm_num
      · have h1 := hFb 1 (by norm_num) z hz; rw [iteratedDeriv_one] at h1; convert h1 using 2; norm_num
      · have h2 := hFb 2 (by norm_num) z hz; rw [iteratedDeriv_succ, iteratedDeriv_one] at h2; convert h2 using 2; norm_num
  obtain ⟨hKW_ifc, hKW_pt, hKW_mom⟩ := hcomp_inv (WM K K' ν β M ω ϖ) hW_diff fun j hj z hz =>
    le_trans (by
      linarith [norm_nonneg (iteratedDeriv j (kM K K' ν β M ω ϖ) z),
        norm_nonneg (iteratedDeriv j (vM K K' ν β M ω ϖ) z)]) (hunif j hj z hz).1
  obtain ⟨hKk_ifc, hKk_pt, hKk_mom⟩ := hscal_inv (kM K K' ν β M ω ϖ) (Bmax * N ^ 6 * P) (by positivity) hk_diff
    fun j hj z hz => le_trans (by
      linarith [norm_nonneg (iteratedDeriv j (WM K K' ν β M ω ϖ) z),
        norm_nonneg (iteratedDeriv j (vM K K' ν β M ω ϖ) z)]) (hunif j hj z hz).1
  obtain ⟨hKv_ifc, hKv_pt, hKv_mom⟩ := hscal_inv (vM K K' ν β M ω ϖ) (Bmax * N ^ 6 * P) (by positivity) hv_diff
    fun j hj z hz => le_trans (by
      linarith [norm_nonneg (iteratedDeriv j (WM K K' ν β M ω ϖ) z),
        norm_nonneg (iteratedDeriv j (kM K K' ν β M ω ϖ) z)]) (hunif j hj z hz).1
  obtain ⟨hKpin_ifc, hKpin_pt, hKpin_mom⟩ := hscal_inv (pinM K K' ν β M ω) (Bmax * N ^ 6) (by positivity) hpin_diff
    fun j hj z hz => (hunif j hj z hz).2
  -- Assemble canonical `Kord` as `(KW).prod ((Kk).prod (Kv))`
  let KW_c := invFourierCont (fun η => WM K K' ν β M ω ϖ ((η : ℂ) * I))
  let Kk_c := invFourierCont (fun η => kM K K' ν β M ω ϖ ((η : ℂ) * I))
  let Kv_c := invFourierCont (fun η => vM K K' ν β M ω ϖ ((η : ℂ) * I))
  have hKord_cand : IsInvFourierCont (fun η => Mord K K' ν β M ω ϖ ((η : ℂ) * I))
      (fun t => (KW_c t).prod ((Kk_c t).prod (Kv_c t))) :=
    isInvFourierCont_prod hKW_ifc (isInvFourierCont_prod hKk_ifc hKv_ifc)
  have hKord_eq : Kord K K' ν β M ω ϖ = fun t => (KW_c t).prod ((Kk_c t).prod (Kv_c t)) :=
    invFourierCont_eq_of_spec hKord_cand
  have hKord_ifc : IsInvFourierCont (fun η => Mord K K' ν β M ω ϖ ((η : ℂ) * I))
      (Kord K K' ν β M ω ϖ) := by rw [hKord_eq]; exact hKord_cand
  have hKord_norm : ∀ t : ℝ, ‖Kord K K' ν β M ω ϖ t‖ ≤ ‖KW_c t‖ + ‖Kk_c t‖ + ‖Kv_c t‖ := fun t => by
    rw [hKord_eq]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
    simp only [ContinuousLinearMap.prod_apply]
    have h1 := (KW_c t).le_opNorm g
    have h2 := (Kk_c t).le_opNorm g
    have h3 := (Kv_c t).le_opNorm g
    rw [Prod.norm_def]
    refine max_le (by nlinarith [norm_nonneg (Kk_c t), norm_nonneg (Kv_c t), norm_nonneg g]) ?_
    rw [Prod.norm_def]
    exact max_le (by nlinarith [norm_nonneg (KW_c t), norm_nonneg (Kv_c t), norm_nonneg g])
      (by nlinarith [norm_nonneg (KW_c t), norm_nonneg (Kk_c t), norm_nonneg g])
  have hKord_pt : ∀ t ≠ 0, |t| * Real.exp (b * a * |t|) * ‖Kord K K' ν β M ω ϖ t‖ ≤
      3 * Cdyad * Bmax * N ^ 6 * P := fun t ht => by
    calc |t| * Real.exp (b * a * |t|) * ‖Kord K K' ν β M ω ϖ t‖
        ≤ |t| * Real.exp (b * a * |t|) * (‖KW_c t‖ + ‖Kk_c t‖ + ‖Kv_c t‖) :=
          mul_le_mul_of_nonneg_left (hKord_norm t) (by positivity)
      _ = |t| * Real.exp (b * a * |t|) * ‖KW_c t‖ + |t| * Real.exp (b * a * |t|) * ‖Kk_c t‖ +
            |t| * Real.exp (b * a * |t|) * ‖Kv_c t‖ := by ring
      _ ≤ Cdyad * (Bmax * N ^ 6 * P) + Cdyad * (Bmax * N ^ 6 * P) + Cdyad * (Bmax * N ^ 6 * P) :=
          add_le_add (add_le_add (hKW_pt t ht) (hKk_pt t ht)) (hKv_pt t ht)
      _ = 3 * Cdyad * Bmax * N ^ 6 * P := by ring
  have hKord_mom : ∀ q : ℕ,
      Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖Kord K K' ν β M ω ϖ t‖) volume ∧
      ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖Kord K K' ν β M ω ϖ t‖ ≤
        (3 * Cdyad * Bmax / (b - c) ^ q) * (q.factorial : ℝ) * N ^ 6 * P / a ^ q := fun q => by
    have hint : Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖Kord K K' ν β M ω ϖ t‖) volume := by
      refine (((hKW_mom q).1.add (hKk_mom q).1).add (hKv_mom q).1).mono'
        ((((continuous_abs.pow q).mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_abs))).aestronglyMeasurable).mul
          hKord_ifc.1.aestronglyMeasurable.norm)
        (Eventually.of_forall fun t => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      simp only [Pi.add_apply]
      exact (mul_le_mul_of_nonneg_left (hKord_norm t) (by positivity)).trans_eq (by ring)
    refine ⟨hint, ?_⟩
    have hsum : ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖Kord K K' ν β M ω ϖ t‖ ≤
        (∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖KW_c t‖) +
        (∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖Kk_c t‖) +
        (∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖Kv_c t‖) := by
      have h12 : Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖KW_c t‖ +
          |t| ^ q * Real.exp (c * a * |t|) * ‖Kk_c t‖) volume := (hKW_mom q).1.add (hKk_mom q).1
      rw [← integral_add (hKW_mom q).1 (hKk_mom q).1, ← integral_add h12 (hKv_mom q).1]
      refine integral_mono hint (h12.add (hKv_mom q).1) fun t => ?_
      exact (mul_le_mul_of_nonneg_left (hKord_norm t) (by positivity)).trans_eq (by ring)
    refine hsum.trans ?_
    have h3 := add_le_add (add_le_add (hKW_mom q).2 (hKk_mom q).2) (hKv_mom q).2
    refine h3.trans_eq ?_
    rw [mul_pow]; field_simp [hbc.ne', ha0.ne']; ring
  -- 3. Explicit central mode kernels `K_pin_cen` and `K_ord_cen` via `causalExpKernel`
  let φY : Fin 2 → Y0Space a P M := fun i => toY0 (M := M) ha (prof K K' ν β) hP0 (φX i) (hφ_dom i)
  let cc : Fin 2 → ℂ := fun i => pinY0 K K' ν β M ω (φY i)
  let χY : Fin 2 → Y0Space a P M := fun i => φY i - cc i • FaY0 K K' ν β M
  have hPiY0 := PiCenY0_eq_sum_modes (M := M) ha hP0 φX ψ hφ_dom hPi_sum
  -- Central pin operator `V_pin_cen = ∑ i, cc_i • ψ_i`
  let V_pin_cen : X2Space a →L[ℂ] ℂ := ∑ i : Fin 2, cc i • ψ i
  have hpinArt_eq : (fun η : ℝ => pinMArt K K' ν β M ω ((η : ℂ) * I)) =
      fun η : ℝ => pinM K K' ν β M ω ((η : ℂ) * I) + (((η : ℂ) * I + (a : ℂ))⁻¹ • V_pin_cen) := by
    funext η
    refine ContinuousLinearMap.ext fun g => ?_
    simp only [pinMArt, pinM, UobsArt, ContinuousLinearMap.comp_apply, add_apply,
      smul_apply, map_add, map_smul, hPiY0, sum_apply,
      ContinuousLinearMap.smulRight_apply, map_sum, V_pin_cen, smul_eq_mul, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_; ring
  have hKpinFull_cand : IsInvFourierCont (fun η => pinMArt K K' ν β M ω ((η : ℂ) * I))
      (fun t => KordPin K K' ν β M ω t + causalExpKernel a V_pin_cen t) := by
    rw [hpinArt_eq]
    exact isInvFourierCont_add hKpin_ifc (isInvFourierCont_causalExpKernel ha0 V_pin_cen)
  have hKpinFull_eq : (KordPinFull K K' ν β M ω : ℝ → X2Space a →L[ℂ] ℂ) =
      fun t => KordPin K K' ν β M ω t + causalExpKernel a V_pin_cen t :=
    invFourierCont_eq_of_spec hKpinFull_cand
  have hKpinFull_ifc : IsInvFourierCont (fun η => pinMArt K K' ν β M ω ((η : ℂ) * I))
      (KordPinFull K K' ν β M ω) := by
    rw [hKpinFull_eq]; exact hKpinFull_cand
  have hVpin_norm : ‖V_pin_cen‖ ≤ 2 * N ^ 2 / P := by
    refine (norm_sum_le _ _).trans ?_
    rw [Fin.sum_univ_two]
    have hbi : ∀ i : Fin 2, ‖cc i • ψ i‖ ≤ N ^ 2 / P := fun i => by
      rw [norm_smul]
      calc ‖cc i‖ * ‖ψ i‖ ≤ (N / P) * N := mul_le_mul (hpin_split i).1 (hψ_bd i) (norm_nonneg _) (by positivity)
        _ = N ^ 2 / P := by ring
    exact (add_le_add (hbi 0) (hbi 1)).trans_eq (by ring)
  -- Central ordinary operators `V_ord_a` (decay rate `a`) and `V_ord_ϖ` (decay rate `ϖ`)
  let r_wa : ℂ := ((ϖ : ℂ) / ((ϖ : ℂ) - (a : ℂ)))
  let V_W_a : X2Space a →L[ℂ] Y0Space a P M :=
    ∑ i : Fin 2, ((ψ i).smulRight (χY i) - ((a : ℂ) * cc i / ((ϖ : ℂ) - (a : ℂ))) • (ψ i).smulRight (FaY0 K K' ν β M))
  let V_W_ϖ : X2Space a →L[ℂ] Y0Space a P M :=
    ∑ i : Fin 2, (r_wa * cc i) • (ψ i).smulRight (FaY0 K K' ν β M)
  let V_k_a : X2Space a →L[ℂ] ℂ := ∑ i : Fin 2, (r_wa * cc i) • ψ i
  let V_k_ϖ : X2Space a →L[ℂ] ℂ := ∑ i : Fin 2, (-(r_wa * cc i)) • ψ i
  let V_v_a : X2Space a →L[ℂ] ℂ := ∑ i : Fin 2, (-((a : ℂ) * r_wa * cc i)) • ψ i
  let V_v_ϖ : X2Space a →L[ℂ] ℂ := ∑ i : Fin 2, ((ϖ : ℂ) * r_wa * cc i) • ψ i
  let V_ord_a : X2Space a →L[ℂ] YSpace a P M := V_W_a.prod (V_k_a.prod V_v_a)
  let V_ord_ϖ : X2Space a →L[ℂ] YSpace a P M := V_W_ϖ.prod (V_k_ϖ.prod V_v_ϖ)
  have hMordArt_eq : (fun η : ℝ => MordArt K K' ν β M ω ϖ ((η : ℂ) * I)) =
      fun η : ℝ => Mord K K' ν β M ω ϖ ((η : ℂ) * I) +
        ((((η : ℂ) * I + (a : ℂ))⁻¹ • V_ord_a) + (((η : ℂ) * I + (ϖ : ℂ))⁻¹ • V_ord_ϖ)) := by
    funext η
    set z : ℂ := (η : ℂ) * I
    have hza : z + (a : ℂ) ≠ 0 := fun h0 => by
      have := congrArg Complex.re h0; simp [z] at this; linarith
    have hzϖ : z + (ϖ : ℂ) ≠ 0 := fun h0 => by
      have := congrArg Complex.re h0; simp [z] at this; linarith
    have hϖaC : (ϖ : ℂ) - (a : ℂ) ≠ 0 := by
      have : ((ϖ - a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hϖ_sub0.ne'
      simpa using this
    obtain ⟨hpf_k, hpf_v⟩ := partial_frac_filter hza hzϖ hϖaC
    refine ContinuousLinearMap.ext fun g => Prod.ext ?_ (Prod.ext ?_ ?_)
    · -- `W` component
      have hW_eq : WMArt K K' ν β M ω ϖ z g = WM K K' ν β M ω ϖ z g +
          (z + (a : ℂ))⁻¹ • V_W_a g + (z + (ϖ : ℂ))⁻¹ • V_W_ϖ g := by
        simp only [WMArt, WM, kMArt, kM, pinMArt, pinM, UobsArt, sub_apply,
          add_apply, ContinuousLinearMap.comp_apply, smul_apply,
          ContinuousLinearMap.smulRight_apply, hPiY0, map_add,
          map_smul, smul_eq_mul, smul_smul, V_W_a, V_W_ϖ, r_wa, Fin.sum_univ_two]
        exact central_filter_split_Y hza hzϖ hϖaC (Uobs K K' ν β M z g) (FaY0 K K' ν β M)
          (φY 0) (φY 1) (χY 0) (χY 1)
          (pinY0 K K' ν β M ω (Uobs K K' ν β M z g)) (cc 0) (cc 1) (ψ 0 g) (ψ 1 g)
          (sub_add_cancel _ _).symm (sub_add_cancel _ _).symm
      simpa [MordArt, Mord, V_ord_a, V_ord_ϖ, add_assoc] using hW_eq
    · -- `k` component
      have hk_eq : kMArt K K' ν β M ω ϖ z g = kM K K' ν β M ω ϖ z g +
          (z + (a : ℂ))⁻¹ * V_k_a g + (z + (ϖ : ℂ))⁻¹ * V_k_ϖ g := by
        simp only [kMArt, kM, pinMArt, pinM, UobsArt, ContinuousLinearMap.comp_apply,
          add_apply, smul_apply, hPiY0,
          ContinuousLinearMap.smulRight_apply, map_add, map_smul,
          smul_eq_mul, V_k_a, V_k_ϖ, r_wa, Fin.sum_univ_two]
        linear_combination (cc 0 * ψ 0 g + cc 1 * ψ 1 g) * hpf_k
      simpa [MordArt, Mord, V_ord_a, V_ord_ϖ, smul_eq_mul, add_assoc] using hk_eq
    · -- `v` component
      have hv_eq : vMArt K K' ν β M ω ϖ z g = vM K K' ν β M ω ϖ z g +
          (z + (a : ℂ))⁻¹ * V_v_a g + (z + (ϖ : ℂ))⁻¹ * V_v_ϖ g := by
        simp only [vMArt, vM, pinMArt, pinM, UobsArt, ContinuousLinearMap.comp_apply,
          add_apply, smul_apply, hPiY0,
          ContinuousLinearMap.smulRight_apply, map_add, map_smul,
          smul_eq_mul, V_v_a, V_v_ϖ, r_wa, Fin.sum_univ_two]
        linear_combination (cc 0 * ψ 0 g + cc 1 * ψ 1 g) * hpf_v
      simpa [MordArt, Mord, V_ord_a, V_ord_ϖ, smul_eq_mul, add_assoc] using hv_eq
  have hKordFull_cand : IsInvFourierCont (fun η => MordArt K K' ν β M ω ϖ ((η : ℂ) * I))
      (fun t => Kord K K' ν β M ω ϖ t + (causalExpKernel a V_ord_a t + causalExpKernel ϖ V_ord_ϖ t)) := by
    rw [hMordArt_eq]
    exact isInvFourierCont_add hKord_ifc
      (isInvFourierCont_add (isInvFourierCont_causalExpKernel ha0 V_ord_a)
        (isInvFourierCont_causalExpKernel hϖ0 V_ord_ϖ))
  have hKordFull_eq : KordFull K K' ν β M ω ϖ =
      fun t => Kord K K' ν β M ω ϖ t + (causalExpKernel a V_ord_a t + causalExpKernel ϖ V_ord_ϖ t) :=
    invFourierCont_eq_of_spec hKordFull_cand
  have hKordFull_ifc : IsInvFourierCont (fun η => MordArt K K' ν β M ω ϖ ((η : ℂ) * I))
      (KordFull K K' ν β M ω ϖ) := by rw [hKordFull_eq]; exact hKordFull_cand
  -- Norm bounds on `V_ord_a` and `V_ord_ϖ`
  have hrwa_norm : ‖r_wa‖ ≤ 2 := by
    have h1 : ‖r_wa‖ = ϖ / (ϖ - a) := by
      unfold r_wa
      rw [show (ϖ : ℂ) - (a : ℂ) = ((ϖ - a : ℝ) : ℂ) by push_cast; rfl, norm_div,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hϖ0.le,
        Real.norm_of_nonneg hϖ_sub0.le]
    rw [h1]; exact hϖ_over
  have hN2_le : N ^ 2 ≤ N ^ 6 := hN_pow 2 (by norm_num)
  have hN3_le : N ^ 3 ≤ N ^ 6 := hN_pow 3 (by norm_num)
  have hVWa_norm : ‖V_W_a‖ ≤ 2 * (1 + 2 / c₁) * (a + 1) * N ^ 3 / P := by
    refine (norm_sum_le _ _).trans ?_
    rw [Fin.sum_univ_two]
    have hbi : ∀ i : Fin 2, ‖(ψ i).smulRight (χY i) -
        ((a : ℂ) * cc i / ((ϖ : ℂ) - (a : ℂ))) • (ψ i).smulRight (FaY0 K K' ν β M)‖ ≤
        (1 + 2 / c₁) * (a + 1) * N ^ 3 / P := fun i => by
      refine (norm_sub_le _ _).trans ?_
      have h1 : ‖(ψ i).smulRight (χY i)‖ ≤ N ^ 2 / P := by
        refine (opNorm_smulRight_le _ _).trans ?_
        calc ‖ψ i‖ * ‖χY i‖ ≤ N * (N / P) := mul_le_mul (hψ_bd i) (hpin_split i).2 (norm_nonneg _) (by positivity)
          _ = N ^ 2 / P := by ring
      have h1' : N ^ 2 / P ≤ 1 * (a + 1) * N ^ 3 / P := by
        refine div_le_div_of_nonneg_right ?_ hP0.le
        have hN23 : N ^ 2 ≤ N ^ 3 := pow_le_pow_right₀ hN (by norm_num)
        nlinarith [pow_pos (show 0 < N by linarith) 3]
      have ha_sub : a / (ϖ - a) ≤ 2 * a / (c₁ * P) := by
        calc a / (ϖ - a) ≤ a / (ϖ / 2) := div_le_div_of_nonneg_left ha0.le (by positivity) hϖ_sub
          _ = 2 * a / ϖ := by ring
          _ ≤ 2 * a / (c₁ * P) := div_le_div_of_nonneg_left (by positivity) (by positivity) hϖ1
      have h2 : ‖((a : ℂ) * cc i / ((ϖ : ℂ) - (a : ℂ))) • (ψ i).smulRight (FaY0 K K' ν β M)‖ ≤
          (2 / c₁) * (a + 1) * N ^ 3 / P := by
        rw [norm_smul, norm_div, norm_mul, show (ϖ : ℂ) - (a : ℂ) = ((ϖ - a : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha0.le, Real.norm_of_nonneg hϖ_sub0.le]
        have hsr : ‖(ψ i).smulRight (FaY0 K K' ν β M)‖ ≤ N ^ 2 * P :=
          (opNorm_smulRight_le _ _).trans
            ((mul_le_mul (hψ_bd i) hFa (norm_nonneg _) (by positivity)).trans_eq (by ring))
        calc (a * ‖cc i‖ / (ϖ - a)) * ‖(ψ i).smulRight (FaY0 K K' ν β M)‖
            = (a / (ϖ - a)) * ‖cc i‖ * ‖(ψ i).smulRight (FaY0 K K' ν β M)‖ := by ring
          _ ≤ (2 * a / (c₁ * P)) * (N / P) * (N ^ 2 * P) :=
              mul_le_mul (mul_le_mul ha_sub (hpin_split i).1 (norm_nonneg _) (by positivity))
                hsr (norm_nonneg _) (by positivity)
          _ = (2 / c₁) * a * N ^ 3 / P := by field_simp [hP0.ne', hc₁.ne']
          _ ≤ (2 / c₁) * (a + 1) * N ^ 3 / P :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)) hP0.le
      exact (add_le_add (h1.trans h1') h2).trans_eq (by ring)
    exact (add_le_add (hbi 0) (hbi 1)).trans_eq (by ring)
  have hVWϖ_norm : ‖V_W_ϖ‖ ≤ 4 * N ^ 3 := by
    refine (norm_sum_le _ _).trans ?_
    rw [Fin.sum_univ_two]
    have hbi : ∀ i : Fin 2, ‖(r_wa * cc i) • (ψ i).smulRight (FaY0 K K' ν β M)‖ ≤ 2 * N ^ 3 := fun i => by
      rw [norm_smul, norm_mul]
      have hsr : ‖(ψ i).smulRight (FaY0 K K' ν β M)‖ ≤ N ^ 2 * P :=
        (opNorm_smulRight_le _ _).trans
          ((mul_le_mul (hψ_bd i) hFa (norm_nonneg _) (by positivity)).trans_eq (by ring))
      calc ‖r_wa‖ * ‖cc i‖ * ‖(ψ i).smulRight (FaY0 K K' ν β M)‖
          ≤ (2 * (N / P)) * (N ^ 2 * P) :=
            mul_le_mul (mul_le_mul hrwa_norm (hpin_split i).1 (norm_nonneg _) (by norm_num))
              hsr (norm_nonneg _) (by positivity)
        _ = 2 * N ^ 3 := by field_simp [hP0_let.ne']
    exact (add_le_add (hbi 0) (hbi 1)).trans_eq (by ring)
  have hVka_norm : ‖V_k_a‖ ≤ 4 * N ^ 2 / P := by
    refine (norm_sum_le _ _).trans ?_
    rw [Fin.sum_univ_two]
    have hbi : ∀ i : Fin 2, ‖(r_wa * cc i) • ψ i‖ ≤ 2 * N ^ 2 / P := fun i => by
      rw [norm_smul, norm_mul]
      calc ‖r_wa‖ * ‖cc i‖ * ‖ψ i‖ ≤ (2 * (N / P)) * N :=
            mul_le_mul (mul_le_mul hrwa_norm (hpin_split i).1 (norm_nonneg _) (by norm_num))
              (hψ_bd i) (norm_nonneg _) (by positivity)
        _ = 2 * N ^ 2 / P := by ring
    exact (add_le_add (hbi 0) (hbi 1)).trans_eq (by ring)
  have hVkϖ_norm : ‖V_k_ϖ‖ ≤ 4 * N ^ 2 / P := by
    refine (norm_sum_le _ _).trans ?_
    rw [Fin.sum_univ_two]
    have hbi : ∀ i : Fin 2, ‖(-(r_wa * cc i)) • ψ i‖ ≤ 2 * N ^ 2 / P := fun i => by
      rw [norm_smul, norm_neg, norm_mul]
      calc ‖r_wa‖ * ‖cc i‖ * ‖ψ i‖ ≤ (2 * (N / P)) * N :=
            mul_le_mul (mul_le_mul hrwa_norm (hpin_split i).1 (norm_nonneg _) (by norm_num))
              (hψ_bd i) (norm_nonneg _) (by positivity)
        _ = 2 * N ^ 2 / P := by ring
    exact (add_le_add (hbi 0) (hbi 1)).trans_eq (by ring)
  have hVva_norm : ‖V_v_a‖ ≤ 4 * a * N ^ 2 / P := by
    refine (norm_sum_le _ _).trans ?_
    rw [Fin.sum_univ_two]
    have hbi : ∀ i : Fin 2, ‖(-((a : ℂ) * r_wa * cc i)) • ψ i‖ ≤ 2 * a * N ^ 2 / P := fun i => by
      rw [norm_smul, norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0.le]
      calc a * ‖r_wa‖ * ‖cc i‖ * ‖ψ i‖ ≤ (a * 2 * (N / P)) * N :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hrwa_norm ha0.le) (hpin_split i).1
              (norm_nonneg _) (by positivity)) (hψ_bd i) (norm_nonneg _) (by positivity)
        _ = 2 * a * N ^ 2 / P := by ring
    exact (add_le_add (hbi 0) (hbi 1)).trans_eq (by ring)
  have hVvϖ_norm : ‖V_v_ϖ‖ ≤ 4 * c₂ * N ^ 2 := by
    refine (norm_sum_le _ _).trans ?_
    rw [Fin.sum_univ_two]
    have hbi : ∀ i : Fin 2, ‖((ϖ : ℂ) * r_wa * cc i) • ψ i‖ ≤ 2 * c₂ * N ^ 2 := fun i => by
      rw [norm_smul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hϖ0.le]
      calc ϖ * ‖r_wa‖ * ‖cc i‖ * ‖ψ i‖ ≤ (c₂ * P * 2 * (N / P)) * N :=
            mul_le_mul (mul_le_mul (mul_le_mul hϖ2 hrwa_norm (norm_nonneg _) (by positivity))
              (hpin_split i).1 (norm_nonneg _) (by positivity)) (hψ_bd i) (norm_nonneg _) (by positivity)
        _ = 2 * c₂ * N ^ 2 := by field_simp [hP0_let.ne']
    exact (add_le_add (hbi 0) (hbi 1)).trans_eq (by ring)
  have hprod_le : ∀ {E₁ E₂ E₃ : Type} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
      [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
      (T₁ : X2Space a →L[ℂ] E₁) (T₂ : X2Space a →L[ℂ] E₂) (T₃ : X2Space a →L[ℂ] E₃),
      ‖T₁.prod (T₂.prod T₃)‖ ≤ ‖T₁‖ + ‖T₂‖ + ‖T₃‖ := fun T₁ T₂ T₃ => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
    simp only [ContinuousLinearMap.prod_apply]
    have h1 := T₁.le_opNorm g; have h2 := T₂.le_opNorm g; have h3 := T₃.le_opNorm g
    rw [Prod.norm_def]
    refine max_le (by nlinarith [norm_nonneg T₂, norm_nonneg T₃, norm_nonneg g]) ?_
    rw [Prod.norm_def]
    exact max_le (by nlinarith [norm_nonneg T₁, norm_nonneg T₃, norm_nonneg g])
      (by nlinarith [norm_nonneg T₁, norm_nonneg T₂, norm_nonneg g])
  have hVorda_norm : ‖V_ord_a‖ ≤ 6 * (1 + c₂ + 1 / c₁) * (a + 1) * N ^ 6 * P := by
    have h1 := hprod_le V_W_a V_k_a V_v_a
    have hP_ge : (1 : ℝ) / P ≤ P := by
      calc 1 / P ≤ 1 := div_le_one_of_le₀ hP1 hP0.le
        _ ≤ P := hP1
    have hsub1 : 2 * (1 + 2 / c₁) * (a + 1) * N ^ 3 / P + 4 * N ^ 2 / P + 4 * a * N ^ 2 / P ≤
        6 * (1 + c₂ + 1 / c₁) * (a + 1) * N ^ 6 * P := by
      have hdivP : ∀ X : ℝ, 0 ≤ X → X / P ≤ X * P := fun X hX => by
        rw [div_eq_mul_inv]
        have : P⁻¹ ≤ P := by simpa [one_div] using hP_ge
        exact mul_le_mul_of_nonneg_left this hX
      have hsum : 2 * (1 + 2 / c₁) * (a + 1) * N ^ 3 + 4 * N ^ 2 + 4 * a * N ^ 2 ≤
          6 * (1 + c₂ + 1 / c₁) * (a + 1) * N ^ 6 := by
        have ht1 : 2 * (1 + 2 / c₁) * (a + 1) * N ^ 3 ≤ (2 + 4 / c₁) * (a + 1) * N ^ 6 :=
          (mul_le_mul_of_nonneg_left hN3_le (by positivity)).trans_eq (by ring)
        have ht2 : 4 * N ^ 2 + 4 * a * N ^ 2 ≤ 4 * (a + 1) * N ^ 6 :=
          (show 4 * N ^ 2 + 4 * a * N ^ 2 = 4 * (a + 1) * N ^ 2 by ring) ▸
            mul_le_mul_of_nonneg_left hN2_le (by positivity)
        have hrem : 0 ≤ (6 * c₂ + 2 / c₁) * (a + 1) * N ^ 6 := by positivity
        have heq : 6 * (1 + c₂ + 1 / c₁) * (a + 1) * N ^ 6 =
            ((2 + 4 / c₁) * (a + 1) * N ^ 6 + 4 * (a + 1) * N ^ 6) + (6 * c₂ + 2 / c₁) * (a + 1) * N ^ 6 := by ring
        linarith only [ht1, ht2, hrem, heq]
      calc 2 * (1 + 2 / c₁) * (a + 1) * N ^ 3 / P + 4 * N ^ 2 / P + 4 * a * N ^ 2 / P
          = (2 * (1 + 2 / c₁) * (a + 1) * N ^ 3 + 4 * N ^ 2 + 4 * a * N ^ 2) / P := by ring
        _ ≤ (6 * (1 + c₂ + 1 / c₁) * (a + 1) * N ^ 6) / P :=
            div_le_div_of_nonneg_right hsum hP0.le
        _ ≤ 6 * (1 + c₂ + 1 / c₁) * (a + 1) * N ^ 6 * P := hdivP _ (by positivity)
    linarith only [h1, hVWa_norm, hVka_norm, hVva_norm, hsub1]
  have hVordϖ_norm : ‖V_ord_ϖ‖ ≤ 6 * (1 + c₂ + 1 / c₁) * (a + 1) * N ^ 6 * P := by
    have h1 := hprod_le V_W_ϖ V_k_ϖ V_v_ϖ
    have h4k : 4 * N ^ 2 / P ≤ 4 * N ^ 6 :=
      (div_le_self (by positivity) hP1).trans (mul_le_mul_of_nonneg_left hN2_le (by norm_num))
    have hsum : 4 * N ^ 3 + 4 * N ^ 2 / P + 4 * c₂ * N ^ 2 ≤
        6 * (1 + c₂ + 1 / c₁) * (a + 1) * N ^ 6 * P := by
      have h8 : 4 * N ^ 3 + 4 * N ^ 2 / P + 4 * c₂ * N ^ 2 ≤ 4 * (2 + c₂) * N ^ 6 := by
        have hc2N : 4 * c₂ * N ^ 2 ≤ 4 * c₂ * N ^ 6 :=
          mul_le_mul_of_nonneg_left hN2_le (by positivity)
        have h4N3 : 4 * N ^ 3 ≤ 4 * N ^ 6 := mul_le_mul_of_nonneg_left hN3_le (by norm_num)
        have heq : 4 * (2 + c₂) * N ^ 6 = 4 * N ^ 6 + 4 * N ^ 6 + 4 * c₂ * N ^ 6 := by ring
        linarith only [h4k, h4N3, hc2N, heq]
      have h2a : 4 * (2 + c₂) ≤ 6 * (1 + c₂ + 1 / c₁) * (a + 1) := by
        have ha2 : (2 : ℝ) ≤ a + 1 := by linarith only [ha1]
        have h1 : 6 * (1 + c₂) * 2 ≤ 6 * (1 + c₂ + 1 / c₁) * (a + 1) :=
          mul_le_mul (by linarith only [show (0 : ℝ) < 1 / c₁ by positivity]) ha2 (by norm_num) (by positivity)
        linarith only [h1, hc₂]
      calc 4 * N ^ 3 + 4 * N ^ 2 / P + 4 * c₂ * N ^ 2
          ≤ 4 * (2 + c₂) * N ^ 6 := h8
        _ ≤ 6 * (1 + c₂ + 1 / c₁) * (a + 1) * N ^ 6 :=
            mul_le_mul_of_nonneg_right h2a (by positivity)
        _ = 6 * (1 + c₂ + 1 / c₁) * (a + 1) * N ^ 6 * 1 := by ring
        _ ≤ 6 * (1 + c₂ + 1 / c₁) * (a + 1) * N ^ 6 * P :=
            mul_le_mul_of_nonneg_left hP1 (by positivity)
    linarith only [h1, hVWϖ_norm, hVkϖ_norm, hVvϖ_norm, hsum]
  -- 4. Assemble all 4 pointwise & moment bounds
  refine ⟨hKord_ifc, hKpin_ifc, hKordFull_ifc, hKpinFull_ifc, ?_, ?_⟩
  · -- Pointwise bounds (`t ≠ 0`)
    intro t ht
    have h2a_le : (2 : ℝ) / a ≤ 2 := div_le_self (by norm_num) ha1
    have hpin_c : |t| * Real.exp (b * a * |t|) * ‖causalExpKernel a V_pin_cen t‖ ≤ 4 * N ^ 6 := by
      calc |t| * Real.exp (b * a * |t|) * ‖causalExpKernel a V_pin_cen t‖
          ≤ (2 / a) * ‖V_pin_cen‖ := causalExpKernel_point_le ha1 (by linarith only [hb]) le_rfl V_pin_cen t
        _ ≤ 2 * (2 * N ^ 2 / P) := mul_le_mul h2a_le hVpin_norm (norm_nonneg _) (by norm_num)
        _ = 4 * N ^ 2 / P := by ring
        _ ≤ 4 * N ^ 2 := div_le_self (by positivity) hP1
        _ ≤ 4 * N ^ 6 := mul_le_mul_of_nonneg_left hN2_le (by norm_num)
    have horda_c : |t| * Real.exp (b * a * |t|) * ‖causalExpKernel a V_ord_a t‖ ≤
        12 * (1 + c₂ + 1 / c₁) * (a + 1) * N ^ 6 * P :=
      (causalExpKernel_point_le ha1 (by linarith only [hb]) le_rfl V_ord_a t).trans
        ((mul_le_mul h2a_le hVorda_norm (norm_nonneg _) (by norm_num)).trans_eq (by ring))
    have hordϖ_c : |t| * Real.exp (b * a * |t|) * ‖causalExpKernel ϖ V_ord_ϖ t‖ ≤
        12 * (1 + c₂ + 1 / c₁) * (a + 1) * N ^ 6 * P :=
      (causalExpKernel_point_le (r := ϖ) ha1_let (by linarith only [hb]) (by linarith only [hϖa_let, ha0]) V_ord_ϖ t).trans
        ((mul_le_mul h2a_le hVordϖ_norm (norm_nonneg _) (by norm_num)).trans_eq (by ring))
    have hCpt_unfold : ordThmPtConst Cdyad c₁ c₂ Cstar =
        3 * Cdyad * Bmax + 24 * (1 + c₂ + 1 / c₁) := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine (hKord_pt t ht).trans ?_
      rw [hCpt_unfold]
      have hnn : 0 ≤ 24 * (1 + c₂ + 1 / c₁) * N ^ 6 * P := by positivity
      have heq : (3 * Cdyad * Bmax + 24 * (1 + c₂ + 1 / c₁)) * N ^ 6 * P =
          3 * Cdyad * Bmax * N ^ 6 * P + 24 * (1 + c₂ + 1 / c₁) * N ^ 6 * P := by ring
      linarith only [hnn, heq]
    · refine (hKpin_pt t ht).trans ?_
      rw [hCpt_unfold]
      have hnn : 0 ≤ (2 * Cdyad * Bmax + 24 * (1 + c₂ + 1 / c₁)) * N ^ 6 := by positivity
      have heq : (3 * Cdyad * Bmax + 24 * (1 + c₂ + 1 / c₁)) * N ^ 6 =
          Cdyad * (Bmax * N ^ 6) + (2 * Cdyad * Bmax + 24 * (1 + c₂ + 1 / c₁)) * N ^ 6 := by ring
      linarith only [hnn, heq]
    · rw [hKordFull_eq]
      have htri : ‖Kord K K' ν β M ω ϖ t + (causalExpKernel a V_ord_a t + causalExpKernel ϖ V_ord_ϖ t)‖ ≤
          ‖Kord K K' ν β M ω ϖ t‖ + ‖causalExpKernel a V_ord_a t‖ + ‖causalExpKernel ϖ V_ord_ϖ t‖ :=
        (norm_add_le _ _).trans (by linarith only [norm_add_le (causalExpKernel a V_ord_a t) (causalExpKernel ϖ V_ord_ϖ t)])
      have h1 : |t| * Real.exp (b * a * |t|) *
          ‖Kord K K' ν β M ω ϖ t + (causalExpKernel a V_ord_a t + causalExpKernel ϖ V_ord_ϖ t)‖ ≤
          3 * Cdyad * Bmax * N ^ 6 * P + 24 * (1 + c₂ + 1 / c₁) * (a + 1) * N ^ 6 * P := by
        have hmul := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ |t| * Real.exp (b * a * |t|))
        rw [mul_add, mul_add] at hmul
        exact hmul.trans ((add_le_add (add_le_add (hKord_pt t ht) horda_c) hordϖ_c).trans_eq (by ring))
      refine h1.trans ?_
      rw [hCpt_unfold]
      have hred_a : 3 * Cdyad * Bmax * N ^ 6 * P ≤ 3 * Cdyad * Bmax * (a + 1) * N ^ 6 * P := by
        have h1a : (1 : ℝ) ≤ a + 1 := by linarith only [ha0]
        calc 3 * Cdyad * Bmax * N ^ 6 * P = (3 * Cdyad * Bmax * N ^ 6 * P) * 1 := by ring
          _ ≤ (3 * Cdyad * Bmax * N ^ 6 * P) * (a + 1) := mul_le_mul_of_nonneg_left h1a (by positivity)
          _ = 3 * Cdyad * Bmax * (a + 1) * N ^ 6 * P := by ring
      have heq : (3 * Cdyad * Bmax + 24 * (1 + c₂ + 1 / c₁)) * (a + 1) * N ^ 6 * P =
          3 * Cdyad * Bmax * (a + 1) * N ^ 6 * P + 24 * (1 + c₂ + 1 / c₁) * (a + 1) * N ^ 6 * P := by ring
      linarith only [hred_a, heq]
    · change |t| * Real.exp (b * a * |t|) *
          ‖(KordPinFull K K' ν β M ω : ℝ → X2Space a →L[ℂ] ℂ) t‖ ≤ _
      rw [hKpinFull_eq]
      have hmul := mul_le_mul_of_nonneg_left
        (norm_add_le (KordPin K K' ν β M ω t) (causalExpKernel a V_pin_cen t))
        (by positivity : 0 ≤ |t| * Real.exp (b * a * |t|))
      rw [mul_add] at hmul
      have hKpin_pt' : |t| * Real.exp (b * a * |t|) * ‖KordPin K K' ν β M ω t‖ ≤ Cdyad * (Bmax * N ^ 6) :=
        hKpin_pt t ht
      have h1 : |t| * Real.exp (b * a * |t|) *
          ‖KordPin K K' ν β M ω t + causalExpKernel a V_pin_cen t‖ ≤
          Cdyad * (Bmax * N ^ 6) + 4 * N ^ 6 := hmul.trans (add_le_add hKpin_pt' hpin_c)
      refine h1.trans ?_
      rw [hCpt_unfold]
      have hdiff : (3 * Cdyad * Bmax + 24 * (1 + c₂ + 1 / c₁)) * N ^ 6 -
          (Cdyad * (Bmax * N ^ 6) + 4 * N ^ 6) =
          (2 * Cdyad * Bmax + 20 + 24 * c₂ + 24 / c₁) * N ^ 6 := by ring
      have hnn : 0 ≤ (2 * Cdyad * Bmax + 20 + 24 * c₂ + 24 / c₁) * N ^ 6 := by positivity
      linarith only [hdiff, hnn]
  · -- Weighted moments (`q : ℕ`)
    intro q
    have hpin_c := causalExpKernel_moment_le ha1_let hc.le (by linarith only [hcb, hb]) le_rfl V_pin_cen q
    have horda_c := causalExpKernel_moment_le ha1_let hc.le (by linarith only [hcb, hb]) le_rfl V_ord_a q
    have hordϖ_c := causalExpKernel_moment_le (r := ϖ) ha1_let hc.le (by linarith only [hcb, hb]) (by linarith only [hϖa_let, ha0]) V_ord_ϖ q
    have hpin_c_bd : ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖causalExpKernel a V_pin_cen t‖ ≤
        4 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * N ^ 6 / a ^ q := by
      refine hpin_c.2.trans ?_
      have h1 : (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (a * a ^ q) * ‖V_pin_cen‖ ≤
          (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (1 * a ^ q) * (2 * N ^ 2 / P) :=
        mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_right ha1_let (by positivity))) hVpin_norm (norm_nonneg _) (by positivity)
      refine h1.trans ?_
      rw [one_mul]
      have h2 : 2 * N ^ 2 / P ≤ 4 * N ^ 6 :=
        (div_le_self (by positivity) hP1).trans
          ((mul_le_mul_of_nonneg_left hN2_le (by norm_num)).trans (by linarith only [show (0 : ℝ) ≤ N ^ 6 by positivity]))
      calc (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / a ^ q * (2 * N ^ 2 / P)
          ≤ (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / a ^ q * (4 * N ^ 6) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 4 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * N ^ 6 / a ^ q := by ring
    have horda_c_bd : ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖causalExpKernel a V_ord_a t‖ ≤
        6 * (2 : ℝ) ^ (q + 1) * (1 + c₂ + 1 / c₁) * (q.factorial : ℝ) * (a + 1) * N ^ 6 * P / a ^ q := by
      refine horda_c.2.trans ?_
      have h1 : (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (a * a ^ q) * ‖V_ord_a‖ ≤
          (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (1 * a ^ q) *
            (6 * (1 + c₂ + 1 / c₁) * (a + 1) * N ^ 6 * P) :=
        mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_right ha1_let (by positivity))) hVorda_norm (norm_nonneg _) (by positivity)
      refine h1.trans_eq ?_; rw [one_mul]; ring
    have hordϖ_c_bd : ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖causalExpKernel ϖ V_ord_ϖ t‖ ≤
        6 * (2 : ℝ) ^ (q + 1) * (1 + c₂ + 1 / c₁) * (q.factorial : ℝ) * (a + 1) * N ^ 6 * P / a ^ q := by
      refine hordϖ_c.2.trans ?_
      have h1 : (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (ϖ * a ^ q) * ‖V_ord_ϖ‖ ≤
          (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (1 * a ^ q) *
            (6 * (1 + c₂ + 1 / c₁) * (a + 1) * N ^ 6 * P) :=
        mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_right (by linarith only [hϖa_let, ha1_let]) (by positivity))) hVordϖ_norm (norm_nonneg _) (by positivity)
      refine h1.trans_eq ?_; rw [one_mul]; ring
    have hcen_sum := moment_add_le horda_c.1 hordϖ_c.1 horda_c_bd hordϖ_c_bd
      ((isInvFourierCont_causalExpKernel ha0 V_ord_a).1.aestronglyMeasurable.add
        (isInvFourierCont_causalExpKernel hϖ0 V_ord_ϖ).1.aestronglyMeasurable)
    have hfull_ord := moment_add_le (hKord_mom q).1 hcen_sum.1 (hKord_mom q).2 hcen_sum.2
      (hKord_ifc.1.aestronglyMeasurable.add
        ((isInvFourierCont_causalExpKernel ha0 V_ord_a).1.aestronglyMeasurable.add
          (isInvFourierCont_causalExpKernel hϖ0 V_ord_ϖ).1.aestronglyMeasurable))
    have hfull_pin := moment_add_le (hKpin_mom q).1 hpin_c.1 (hKpin_mom q).2 hpin_c_bd
      (hKpin_ifc.1.aestronglyMeasurable.add
        (isInvFourierCont_causalExpKernel ha0 V_pin_cen).1.aestronglyMeasurable)
    have hCmom_unfold : ordThmMomConst Cdyad b c c₁ c₂ Cstar q =
        (3 * Cdyad * Bmax / (b - c) ^ q + 16 * (2 : ℝ) ^ (q + 1) * (1 + c₂ + 1 / c₁)) *
          (q.factorial : ℝ) := rfl
    refine ⟨(hKord_mom q).1, (hKpin_mom q).1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hKordFull_eq]; exact hfull_ord.1
    · change Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
        ‖(KordPinFull K K' ν β M ω : ℝ → X2Space a →L[ℂ] ℂ) t‖) volume
      rw [hKpinFull_eq]; exact hfull_pin.1
    · refine (hKord_mom q).2.trans ?_
      rw [hCmom_unfold]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hnn : 0 ≤ 16 * (2 : ℝ) ^ (q + 1) * (1 + c₂ + 1 / c₁) * (q.factorial : ℝ) * N ^ 6 * P := by positivity
      have heq : (3 * Cdyad * Bmax / (b - c) ^ q + 16 * (2 : ℝ) ^ (q + 1) * (1 + c₂ + 1 / c₁)) *
            (q.factorial : ℝ) * N ^ 6 * P =
          (3 * Cdyad * Bmax / (b - c) ^ q) * (q.factorial : ℝ) * N ^ 6 * P +
            16 * (2 : ℝ) ^ (q + 1) * (1 + c₂ + 1 / c₁) * (q.factorial : ℝ) * N ^ 6 * P := by ring
      linarith only [hnn, heq]
    · refine (hKpin_mom q).2.trans ?_
      rw [hCmom_unfold, mul_pow]
      have h1 : Cdyad * (q.factorial : ℝ) / ((b - c) ^ q * a ^ q) * (Bmax * N ^ 6) =
          (Cdyad * Bmax / (b - c) ^ q) * (q.factorial : ℝ) * N ^ 6 / a ^ q := by
        field_simp [hbc.ne', ha0.ne']
      rw [h1]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hnn : 0 ≤ (2 * Cdyad * Bmax / (b - c) ^ q + 16 * (2 : ℝ) ^ (q + 1) * (1 + c₂ + 1 / c₁)) *
          (q.factorial : ℝ) * N ^ 6 := by positivity
      have heq : (3 * Cdyad * Bmax / (b - c) ^ q + 16 * (2 : ℝ) ^ (q + 1) * (1 + c₂ + 1 / c₁)) *
            (q.factorial : ℝ) * N ^ 6 =
          (Cdyad * Bmax / (b - c) ^ q) * (q.factorial : ℝ) * N ^ 6 +
            (2 * Cdyad * Bmax / (b - c) ^ q + 16 * (2 : ℝ) ^ (q + 1) * (1 + c₂ + 1 / c₁)) *
              (q.factorial : ℝ) * N ^ 6 := by ring
      linarith only [hnn, heq]
    · rw [hKordFull_eq]
      refine hfull_ord.2.trans ?_
      rw [hCmom_unfold]
      have hred_a : (3 * Cdyad * Bmax / (b - c) ^ q) * (q.factorial : ℝ) * N ^ 6 * P / a ^ q ≤
          (3 * Cdyad * Bmax / (b - c) ^ q) * (q.factorial : ℝ) * (a + 1) * N ^ 6 * P / a ^ q := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have h1 : (1 : ℝ) ≤ a + 1 := by linarith only [ha0]
        calc (3 * Cdyad * Bmax / (b - c) ^ q) * (q.factorial : ℝ) * N ^ 6 * P
            = ((3 * Cdyad * Bmax / (b - c) ^ q) * (q.factorial : ℝ) * N ^ 6 * P) * 1 := by ring
          _ ≤ ((3 * Cdyad * Bmax / (b - c) ^ q) * (q.factorial : ℝ) * N ^ 6 * P) * (a + 1) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (3 * Cdyad * Bmax / (b - c) ^ q) * (q.factorial : ℝ) * (a + 1) * N ^ 6 * P := by ring
      have h416 : 0 ≤ 4 * (2 : ℝ) ^ (q + 1) * (1 + c₂ + 1 / c₁) * (q.factorial : ℝ) *
          (a + 1) * N ^ 6 * P / a ^ q := by positivity
      have heq : (3 * Cdyad * Bmax / (b - c) ^ q + 16 * (2 : ℝ) ^ (q + 1) * (1 + c₂ + 1 / c₁)) *
            (q.factorial : ℝ) * (a + 1) * N ^ 6 * P / a ^ q =
          (3 * Cdyad * Bmax / (b - c) ^ q) * (q.factorial : ℝ) * (a + 1) * N ^ 6 * P / a ^ q +
          (6 * (2 : ℝ) ^ (q + 1) * (1 + c₂ + 1 / c₁) * (q.factorial : ℝ) * (a + 1) * N ^ 6 * P / a ^ q +
           6 * (2 : ℝ) ^ (q + 1) * (1 + c₂ + 1 / c₁) * (q.factorial : ℝ) * (a + 1) * N ^ 6 * P / a ^ q) +
          4 * (2 : ℝ) ^ (q + 1) * (1 + c₂ + 1 / c₁) * (q.factorial : ℝ) * (a + 1) * N ^ 6 * P / a ^ q := by ring
      linarith only [hred_a, h416, heq]
    · change ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
          ‖(KordPinFull K K' ν β M ω : ℝ → X2Space a →L[ℂ] ℂ) t‖ ≤ _
      rw [hKpinFull_eq]
      refine hfull_pin.2.trans ?_
      rw [hCmom_unfold, mul_pow]
      have h1 : Cdyad * (q.factorial : ℝ) / ((b - c) ^ q * a ^ q) * (Bmax * N ^ 6) =
          (Cdyad * Bmax / (b - c) ^ q) * (q.factorial : ℝ) * N ^ 6 / a ^ q := by
        field_simp [hbc.ne', ha0.ne']
      rw [h1]
      have hsub : (Cdyad * Bmax / (b - c) ^ q) * (q.factorial : ℝ) * N ^ 6 +
          4 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * N ^ 6 ≤
          (3 * Cdyad * Bmax / (b - c) ^ q + 16 * (2 : ℝ) ^ (q + 1) * (1 + c₂ + 1 / c₁)) *
            (q.factorial : ℝ) * N ^ 6 := by
        have hpos : 0 ≤ (2 * Cdyad * Bmax / (b - c) ^ q +
            (2 : ℝ) ^ (q + 1) * (12 + 16 * c₂ + 16 / c₁)) * (q.factorial : ℝ) * N ^ 6 := by positivity
        have heq : (3 * Cdyad * Bmax / (b - c) ^ q + 16 * (2 : ℝ) ^ (q + 1) * (1 + c₂ + 1 / c₁)) *
              (q.factorial : ℝ) * N ^ 6 =
            ((Cdyad * Bmax / (b - c) ^ q) * (q.factorial : ℝ) * N ^ 6 +
              4 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * N ^ 6) +
            (2 * Cdyad * Bmax / (b - c) ^ q +
              (2 : ℝ) ^ (q + 1) * (12 + 16 * c₂ + 16 / c₁)) * (q.factorial : ℝ) * N ^ 6 := by ring
        linarith only [hpos, heq]
      calc (Cdyad * Bmax / (b - c) ^ q) * (q.factorial : ℝ) * N ^ 6 / a ^ q +
              4 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * N ^ 6 / a ^ q
          = ((Cdyad * Bmax / (b - c) ^ q) * (q.factorial : ℝ) * N ^ 6 +
              4 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * N ^ 6) / a ^ q := by ring
        _ ≤ _ := div_le_div_of_nonneg_right hsub (by positivity)

/-- **Headline Theorem (`ordinarykernelv4:theorem`, paper line 19182)** (*Ordinary-input frozen
kernels with an explicit loss*):
Unconditional on the constructed family `hF : ColdFamily K K'`, with genuinely uniform constants
(`b = 1 / 1024`, and for any `0 < c < b`, uniform `KN, DN, C_pt, C_mom, β₀` strictly outside
`∀ β ≥ β₀, ∀ ϖ`), instantiated on the four canonical named kernels `Actual.Kord`,
`Actual.KordPin`, `Actual.KordFull`, `Actual.KordPinFull`.
Every existential binder is a constant or proof only (Rule 5). -/
theorem ordinarykernelv4_theorem_actual {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {M c₁ c₂ : ℝ} {ω : ℝ → ℝ}
    (hM0 : 0 < M) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ ε_star : ℝ, 0 < ε_star ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
        ∃ b : ℝ, 0 < b ∧ b ≤ 1 / 4 ∧
          ∀ {c : ℝ}, 0 < c → c < b →
            ∃ (KN : ℝ) (DN : ℕ) (C_pt : ℝ) (C_mom : ℕ → ℝ) (β₀ : ℝ),
              1 ≤ KN ∧ 0 < C_pt ∧ (∀ q, 0 < C_mom q) ∧
              ∀ β ≥ β₀,
                ∃ (_ : 0 < famA K K' ν β) (_ : 0 < famP K K' ν β),
                  let a := famA K K' ν β
                  let P := famP K K' ν β
                  let N := KN * (a + 1) ^ DN
                  1 ≤ a ∧ 1 ≤ P ∧ 2 * a ≤ P ∧
                  ∀ ϖ : ℝ, 2 * a ≤ ϖ → c₁ * P ≤ ϖ → ϖ ≤ c₂ * P →
                    IsInvFourierCont (fun η => Mord K K' ν β M ω ϖ ((η : ℂ) * I)) (Kord K K' ν β M ω ϖ) ∧
                    IsInvFourierCont (fun η => pinM K K' ν β M ω ((η : ℂ) * I)) (KordPin K K' ν β M ω) ∧
                    IsInvFourierCont (fun η => MordArt K K' ν β M ω ϖ ((η : ℂ) * I)) (KordFull K K' ν β M ω ϖ) ∧
                    IsInvFourierCont (fun η => pinMArt K K' ν β M ω ((η : ℂ) * I)) (KordPinFull K K' ν β M ω) ∧
                    (∀ t : ℝ, t ≠ 0 →
                      |t| * Real.exp (b * a * |t|) * ‖Kord K K' ν β M ω ϖ t‖ ≤ C_pt * N * P ∧
                      |t| * Real.exp (b * a * |t|) * ‖KordPin K K' ν β M ω t‖ ≤ C_pt * N ∧
                      |t| * Real.exp (b * a * |t|) * ‖KordFull K K' ν β M ω ϖ t‖ ≤ C_pt * N * P ∧
                      |t| * Real.exp (b * a * |t|) * ‖KordPinFull K K' ν β M ω t‖ ≤ C_pt * N) ∧
                    (∀ q : ℕ,
                      Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖Kord K K' ν β M ω ϖ t‖) volume ∧
                      Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖KordPin K K' ν β M ω t‖) volume ∧
                      Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖KordFull K K' ν β M ω ϖ t‖) volume ∧
                      Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖KordPinFull K K' ν β M ω t‖) volume ∧
                      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖Kord K K' ν β M ω ϖ t‖ ≤ C_mom q * N * P / a ^ q ∧
                      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖KordPin K K' ν β M ω t‖ ≤ C_mom q * N / a ^ q ∧
                      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖KordFull K K' ν β M ω ϖ t‖ ≤ C_mom q * N * P / a ^ q ∧
                      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖KordPinFull K K' ν β M ω t‖ ≤ C_mom q * N / a ^ q) := by
  obtain ⟨Cdyad, hCd0, hdyad⟩ := dyadic_three_quarter_canon
  obtain ⟨ε_obs, hε_obs, hobs_all⟩ := family_ordinary_obs_package hF hM0 hω hωs hd₀
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  refine ⟨ε_obs, hε_obs, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨hν1, hν2, KN_o, DN_o, β_o, hKNo1, hobs_fam⟩ := hobs_all hL1 hL2
  obtain ⟨KN_c, DN_c, β_c, hKNc1, hcm_fam⟩ :=
    family_central_modes_package hF hν1 hν2 hM0 hω hωs hd₀
  let KN0 : ℝ := max KN_o KN_c
  let DN0 : ℕ := max DN_o DN_c
  have hKN01 : 1 ≤ KN0 := hKNo1.trans (le_max_left _ _)
  let KN : ℝ := KN0 ^ 6
  let DN : ℕ := 6 * DN0 + 1
  have hKN1 : 1 ≤ KN := one_le_pow₀ hKN01
  refine ⟨1 / 1024, by norm_num, by norm_num, fun {c} hc hcb => ?_⟩
  refine ⟨KN, DN, ordThmPtConst Cdyad c₁ c₂ 7200, ordThmMomConst Cdyad (1 / 1024) c c₁ c₂ 7200,
    max β_o β_c, hKN1, ordThmPtConst_pos hCd0 hc₁ hc₂ (by norm_num),
    fun q => ordThmMomConst_pos hCd0 hcb hc₁ hc₂ (by norm_num) q, fun β hβ => ?_⟩
  obtain ⟨ha, hP0, ha1, hP1, h2aP, hU_open, hU_sub, hRQ_d, hU_d, _, _,
    hpin_bd, _, hFaY_bd, _, hRQ_lo, hRQ_hi, _, _, hobs_lo, hobs_hi⟩ :=
    hobs_fam β ((le_max_left _ _).trans hβ)
  obtain ⟨_, _, _, _, _, _, _, _, hφ_dom, hPi_sum, _, _, _, _, _, hψ_bd, _, _, hpin_split⟩ :=
    hcm_fam β ((le_max_right _ _).trans hβ)
  let a := famA K K' ν β
  let P := famP K K' ν β
  let N0 := KN0 * (a + 1) ^ DN0
  let N := KN * (a + 1) ^ DN
  have ha1_pos : 1 ≤ a + 1 := by linarith
  have hN01 : 1 ≤ N0 := one_le_mul_of_one_le_of_one_le hKN01 (one_le_pow₀ ha1_pos)
  have hNo_le : KN_o * (a + 1) ^ DN_o ≤ N0 :=
    mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ ha1_pos (le_max_left _ _)) (by positivity) (by positivity)
  have hNc_le : KN_c * (a + 1) ^ DN_c ≤ N0 :=
    mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ ha1_pos (le_max_right _ _)) (by positivity) (by positivity)
  have hN06_eq : (a + 1) * N0 ^ 6 = N := by
    unfold N N0 KN DN
    rw [mul_pow, ← pow_mul, pow_succ]; ring
  have hN06_le : N0 ^ 6 ≤ N := by
    rw [← hN06_eq]; exact le_mul_of_one_le_left (by positivity) ha1_pos
  refine ⟨ha, hP0, ha1, hP1, h2aP, fun ϖ hϖa hϖ1 hϖ2 => ?_⟩
  have hstep := ordinarykernelv4_pointwise_step (Cstar := 7200) (N := N0)
    ha hP0 ha1 hP1 hc hcb (by norm_num) hc₁ hϖa hϖ1 hϖ2 (by norm_num) hN01 hCd0 @hdyad
    hU_open hU_sub hRQ_d hU_d
    (hpin_bd.trans (div_le_div_of_nonneg_right hNo_le hP0.le))
    (hFaY_bd.trans (mul_le_mul_of_nonneg_right hNo_le hP0.le))
    (fun z hz hR => (hRQ_lo z hz hR).trans (mul_le_mul_of_nonneg_right hNo_le (by positivity)))
    (fun z hz hR => (hRQ_hi z hz hR).trans (mul_le_mul_of_nonneg_right hNo_le (by positivity)))
    (fun z hz hR => (hobs_lo z hz hR).trans (mul_le_mul_of_nonneg_right hNo_le (by positivity)))
    (fun z hz hR => (hobs_hi z hz hR).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hNo_le (Real.sqrt_nonneg P)) (by positivity)))
    ![(Canon.phiS K K' ν β hν1 hν2.le ha).1, (Canon.phiA K K' ν β hν1 hν2.le ha).1]
    ![Canon.psiS K K' ν β hν1 hν2.le ha, Canon.psiA K K' ν β hν1 hν2.le ha]
    hφ_dom hPi_sum
    (fun i => (hψ_bd i).trans hNc_le)
    (fun i => ⟨(hpin_split i (hφ_dom i)).1.trans (div_le_div_of_nonneg_right hNc_le hP0.le),
      (hpin_split i (hφ_dom i)).2.trans (div_le_div_of_nonneg_right hNc_le hP0.le)⟩)
  obtain ⟨h1, h2, h3, h4, hpt, hmom⟩ := hstep
  have hCpt0 := (ordThmPtConst_pos hCd0 hc₁ hc₂ (by norm_num : (0 : ℝ) < 7200)).le
  refine ⟨h1, h2, h3, h4, fun t ht => ?_, fun q => ?_⟩
  · obtain ⟨p1, p2, p3, p4⟩ := hpt t ht
    refine ⟨p1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN06_le hCpt0) hP0.le),
      p2.trans (mul_le_mul_of_nonneg_left hN06_le hCpt0),
      p3.trans_eq (by change _ = ordThmPtConst Cdyad c₁ c₂ 7200 * N * P; rw [← hN06_eq]; ring),
      p4.trans (mul_le_mul_of_nonneg_left hN06_le hCpt0)⟩
  · obtain ⟨i1, i2, i3, i4, m1, m2, m3, m4⟩ := hmom q
    have hCm0 := (ordThmMomConst_pos hCd0 hcb hc₁ hc₂ (by norm_num : (0 : ℝ) < 7200) q).le
    refine ⟨i1, i2, i3, i4,
      m1.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN06_le hCm0) hP0.le) (by positivity)),
      m2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN06_le hCm0) (by positivity)),
      m3.trans_eq (by change _ = ordThmMomConst Cdyad (1 / 1024) c c₁ c₂ 7200 q * N * P / a ^ q; rw [← hN06_eq]; ring),
      m4.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN06_le hCm0) (by positivity))⟩

end OrdinaryTheorem

/-! ### Section 3: Simultaneous Field Realization (`ordinarykernelv4:field`) -/

section OrdinaryField

noncomputable def ordFieldMomConst (Cdyad b c c₂ Cstar : ℝ) (q : ℕ) : ℝ :=
  let Bmax := max (ordinaryBandConst c₂ Cstar 0)
    (max (ordinaryBandConst c₂ Cstar 1) (ordinaryBandConst c₂ Cstar 2))
  (Cdyad * (2 + 1536 * Bmax) / (b - c) ^ q + 12 * (2 : ℝ) ^ (q + 1)) * (q.factorial : ℝ)

lemma ordFieldMomConst_pos {Cdyad b c c₂ Cstar : ℝ} (hCd : 0 < Cdyad) (hcb : c < b)
    (hc₂ : 0 < c₂) (hCs : 0 < Cstar) (q : ℕ) :
    0 < ordFieldMomConst Cdyad b c c₂ Cstar q := by
  unfold ordFieldMomConst
  have hB : 0 < max (ordinaryBandConst c₂ Cstar 0)
      (max (ordinaryBandConst c₂ Cstar 1) (ordinaryBandConst c₂ Cstar 2)) :=
    lt_of_lt_of_le (ordinaryBandConst_pos hc₂ hCs 0) (le_max_left _ _)
  have hbc : 0 < b - c := by linarith
  have hfac : (0 : ℝ) < (q.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos q
  positivity

set_option maxHeartbeats 1600000 in
/-- **Headline Theorem (`ordinarykernelv4:field`, paper line 19240)** (*The actual ordinary field
component*):
Unconditional on the constructed family `hF : ColdFamily K K'`, proving simultaneous realization
of the filtered field kernel `Actual.KW` / `Actual.KWFull` together with the `Y₀` observation
`Actual.Kord` / `Actual.KordFull` via `Actual.KordProd` / `Actual.KordProdFull` (`snd ∘ KordProd = Kord`
and `snd ∘ KordProdFull = KordFull` pointwise for every `t : ℝ`), plus all three displayed moment
bounds (`ordinarykernelv4:fieldmoment`, `:fieldprep`, `:fieldburn`) for both reduced and full
artificial inverses and every admissible frozen rate `ϖ`.
Every existential binder is a constant or proof only (Rule 5). -/
theorem ordinarykernelv4_field_actual {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {M H J Kg c₁ c₂ : ℝ} {ω : ℝ → ℝ}
    (hM0 : 0 < M) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ ε_star : ℝ, 0 < ε_star ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
        ∃ b : ℝ, 0 < b ∧ b ≤ 1 / 4 ∧
          ∀ {c : ℝ}, 0 < c → c < b →
            ∃ (KN : ℝ) (DN : ℕ) (C_mom : ℕ → ℝ) (β₀ : ℝ),
              1 ≤ KN ∧ (∀ q, 0 < C_mom q) ∧
              ∀ β ≥ β₀,
                ∃ (_ : 0 < famA K K' ν β) (_ : 0 < famP K K' ν β),
                  let a := famA K K' ν β
                  let P := famP K K' ν β
                  let N := KN * (a + 1) ^ DN
                  1 ≤ a ∧ 1 ≤ P ∧ 2 * a ≤ P ∧
                  ∀ ϖ : ℝ, 2 * a ≤ ϖ → c₁ * P ≤ ϖ → ϖ ≤ c₂ * P →
                    -- Simultaneous `𝒳 × 𝒴` canonical kernels and exact component identification
                    IsInvFourierCont (fun η => MordProd K K' ν β M ω ϖ ((η : ℂ) * I))
                      (KordProd K K' ν β M ω ϖ) ∧
                    IsInvFourierCont (fun η => MordProdArt K K' ν β M ω ϖ ((η : ℂ) * I))
                      (KordProdFull K K' ν β M ω ϖ) ∧
                    IsInvFourierCont (fun η => WMX K K' ν β M ω ϖ ((η : ℂ) * I))
                      (KW K K' ν β M ω ϖ) ∧
                    IsInvFourierCont (fun η => WMXArt K K' ν β M ω ϖ ((η : ℂ) * I))
                      (KWFull K K' ν β M ω ϖ) ∧
                    (∀ t : ℝ,
                      (ContinuousLinearMap.snd ℂ (X2Space a) (YSpace a P M)).comp
                        (KordProd K K' ν β M ω ϖ t) = Kord K K' ν β M ω ϖ t ∧
                      (ContinuousLinearMap.snd ℂ (X2Space a) (YSpace a P M)).comp
                        (KordProdFull K K' ν β M ω ϖ t) = KordFull K K' ν β M ω ϖ t) ∧
                    -- All three displayed moment bounds (`fieldmoment`, `fieldprep`, `fieldburn`)
                    ∀ q : ℕ,
                      Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖KW K K' ν β M ω ϖ t‖) volume ∧
                      Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖KWFull K K' ν β M ω ϖ t‖) volume ∧
                      Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
                        ‖(KW K K' ν β M ω ϖ t).comp (embG K K' ν β H J Kg)‖) volume ∧
                      Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
                        ‖(KWFull K K' ν β M ω ϖ t).comp (embG K K' ν β H J Kg)‖) volume ∧
                      Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
                        ‖(KW K K' ν β M ω ϖ t).comp (burnOp K K' ν β)‖) volume ∧
                      Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) *
                        ‖(KWFull K K' ν β M ω ϖ t).comp (burnOp K K' ν β)‖) volume ∧
                      -- (`ordinarykernelv4:fieldmoment`)
                      ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖KW K K' ν β M ω ϖ t‖ ≤
                        C_mom q * N * P / a ^ q ∧
                      ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖KWFull K K' ν β M ω ϖ t‖ ≤
                        C_mom q * N * P / a ^ q ∧
                      -- (`ordinarykernelv4:fieldprep`)
                      ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
                          ‖(KW K K' ν β M ω ϖ t).comp (embG K K' ν β H J Kg)‖ ≤
                        C_mom q * N * √P / a ^ q ∧
                      ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
                          ‖(KWFull K K' ν β M ω ϖ t).comp (embG K K' ν β H J Kg)‖ ≤
                        C_mom q * N * √P / a ^ q ∧
                      -- (`ordinarykernelv4:fieldburn`)
                      ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
                          ‖(KW K K' ν β M ω ϖ t).comp (burnOp K K' ν β)‖ ≤
                        C_mom q * N * P ^ 2 / a ^ q ∧
                      ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
                          ‖(KWFull K K' ν β M ω ϖ t).comp (burnOp K K' ν β)‖ ≤
                        C_mom q * N * P ^ 2 / a ^ q := by
  obtain ⟨Cdyad, hCd0, hdyad⟩ := dyadic_three_quarter_canon
  obtain ⟨ε_obs, hε_obs, hobs_all⟩ := family_ordinary_obs_package hF hM0 hω hωs hd₀
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  refine ⟨ε_obs, hε_obs, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨hν1, hν2, KN_o, DN_o, β_o, hKNo1, hobs_fam⟩ := hobs_all hL1 hL2
  obtain ⟨KN_c, DN_c, β_c, hKNc1, hcm_fam⟩ :=
    family_central_modes_package hF hν1 hν2 hM0 hω hωs hd₀
  let KN0 : ℝ := max KN_o KN_c
  let DN0 : ℕ := max DN_o DN_c
  have hKN01 : 1 ≤ KN0 := hKNo1.trans (le_max_left _ _)
  let KN : ℝ := KN0 ^ 8
  let DN : ℕ := 8 * DN0
  have hKN1 : 1 ≤ KN := one_le_pow₀ hKN01
  refine ⟨1 / 1024, by norm_num, by norm_num, fun {c} hc hcb => ?_⟩
  refine ⟨KN, DN, ordFieldMomConst Cdyad (1 / 1024) c c₂ 7200, max β_o β_c, hKN1,
    fun q => ordFieldMomConst_pos hCd0 hcb hc₂ (by norm_num) q, fun β hβ => ?_⟩
  obtain ⟨ha, hP0, ha1, hP1, h2aP, hU_open, hU_sub, hRQ_d, hU_d, _, _,
    hpin_bd, hFaX_bd, hFaY_bd, hburn_bd, hRQ_lo, hRQ_hi, _, _, hobs_lo, hobs_hi⟩ :=
    hobs_fam β ((le_max_left _ _).trans hβ)
  obtain ⟨_, _, _, _, _, _, _, _, hφ_dom, hPi_sum, _, _, _, _, hφX_bd, hψ_bd, _, _, hpin_split⟩ :=
    hcm_fam β ((le_max_right _ _).trans hβ)
  let a := famA K K' ν β
  let P := famP K K' ν β
  let N0 := KN0 * (a + 1) ^ DN0
  let N := KN * (a + 1) ^ DN
  have ha0 : 0 < a := ha
  have hP0_let : 0 < P := hP0
  have ha1_pos : 1 ≤ a + 1 := by linarith
  have hN01 : 1 ≤ N0 := one_le_mul_of_one_le_of_one_le hKN01 (one_le_pow₀ ha1_pos)
  have hNo_le : KN_o * (a + 1) ^ DN_o ≤ N0 :=
    mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ ha1_pos (le_max_left _ _)) (by positivity) (by positivity)
  have hNc_le : KN_c * (a + 1) ^ DN_c ≤ N0 :=
    mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ ha1_pos (le_max_right _ _)) (by positivity) (by positivity)
  have hN07_le : N0 ^ 7 ≤ N := by
    have h8 : N0 ^ 8 = N := by unfold N N0 KN DN; rw [mul_pow, ← pow_mul]; ring
    rw [← h8]; exact pow_le_pow_right₀ hN01 (by norm_num)
  have hN08_eq : N0 ^ 7 * N0 = N := by
    unfold N N0 KN DN; rw [← pow_succ, mul_pow, ← pow_mul]; ring
  have hbc : 0 < (1 / 1024 : ℝ) - c := by linarith
  refine ⟨ha, hP0, ha1, hP1, h2aP, fun ϖ hϖa hϖ1 hϖ2 => ?_⟩
  have hϖ0 : 0 < ϖ := by linarith
  have hϖ_sub0 : 0 < ϖ - a := by linarith
  have hϖ_over : ϖ / (ϖ - a) ≤ 2 := by rw [div_le_iff₀ hϖ_sub0]; linarith
  -- First obtain `IsInvFourierCont` for `Kord` and `KordFull` from `ordinarykernelv4_pointwise_step`
  let φX : Fin 2 → X2Space a :=
    ![(Canon.phiS K K' ν β hν1 hν2.le ha).1, (Canon.phiA K K' ν β hν1 hν2.le ha).1]
  let ψ : Fin 2 → X2Space a →L[ℂ] ℂ :=
    ![Canon.psiS K K' ν β hν1 hν2.le ha, Canon.psiA K K' ν β hν1 hν2.le ha]
  obtain ⟨hKord_ifc, _, hKordFull_ifc, _, -, -⟩ :=
    ordinarykernelv4_pointwise_step (Cstar := 7200) (N := N0)
      ha hP0 ha1 hP1 hc hcb (by norm_num) hc₁ hϖa hϖ1 hϖ2 (by norm_num) hN01 hCd0 @hdyad
      hU_open hU_sub hRQ_d hU_d
      (hpin_bd.trans (div_le_div_of_nonneg_right hNo_le hP0.le))
      (hFaY_bd.trans (mul_le_mul_of_nonneg_right hNo_le hP0.le))
      (fun z hz hR => (hRQ_lo z hz hR).trans (mul_le_mul_of_nonneg_right hNo_le (by positivity)))
      (fun z hz hR => (hRQ_hi z hz hR).trans (mul_le_mul_of_nonneg_right hNo_le (by positivity)))
      (fun z hz hR => (hobs_lo z hz hR).trans (mul_le_mul_of_nonneg_right hNo_le (by positivity)))
      (fun z hz hR => (hobs_hi z hz hR).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hNo_le (Real.sqrt_nonneg P)) (by positivity)))
      φX ψ hφ_dom hPi_sum
      (fun i => (hψ_bd i).trans hNc_le)
      (fun i => ⟨(hpin_split i (hφ_dom i)).1.trans (div_le_div_of_nonneg_right hNc_le hP0.le),
        (hpin_split i (hφ_dom i)).2.trans (div_le_div_of_nonneg_right hNc_le hP0.le)⟩)
  -- Invert `WMX z = RQ z - (kM z).smulRight Fa` via `hdyad`
  obtain ⟨hV_open, hV_sub, -, hk_diff, -, hpin_diff, hband⟩ :=
    ordinarykernelv4_bands_uniform (b := 1 / 1024) (Cstar := 7200) (N := N0)
      ha1 hP1 (by norm_num) hϖa hϖ2 (by norm_num) hN01 hU_open hU_sub
      (RQ K K' ν β) (Uobs K K' ν β M) hRQ_d hU_d (pinY0 K K' ν β M ω) (FaY0 K K' ν β M)
      (hpin_bd.trans (div_le_div_of_nonneg_right hNo_le hP0.le))
      (hFaY_bd.trans (mul_le_mul_of_nonneg_right hNo_le hP0.le))
      (fun z hz hR => (hRQ_lo z hz hR).trans (mul_le_mul_of_nonneg_right hNo_le (by positivity)))
      (fun z hz hR => (hRQ_hi z hz hR).trans (mul_le_mul_of_nonneg_right hNo_le (by positivity)))
      (fun z hz hR => (hobs_lo z hz hR).trans (mul_le_mul_of_nonneg_right hNo_le (by positivity)))
      (fun z hz hR => (hobs_hi z hz hR).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hNo_le (Real.sqrt_nonneg P)) (by positivity)))
  set V : Set ℂ := {z : ℂ | |z.re| < a / 64} ∩ {z : ℂ | -(ϖ / 2) < z.re}
  set Bmax : ℝ := max (ordinaryBandConst c₂ 7200 0)
    (max (ordinaryBandConst c₂ 7200 1) (ordinaryBandConst c₂ 7200 2))
  have hBmax0 : 0 < Bmax := lt_of_lt_of_le (ordinaryBandConst_pos hc₂ (by norm_num) 0) (le_max_left _ _)
  have hRQ_diff : DifferentiableOn ℂ (RQ K K' ν β) V := fun z hz =>
    (hRQ_d z hz.1).differentiableAt.differentiableWithinAt
  set Lx : (X2Space a →L[ℂ] ℂ) →L[ℂ] (X2Space a →L[ℂ] X2Space a) :=
    (ContinuousLinearMap.smulRightL ℂ (X2Space a) (X2Space a)).flip (Fa K K' ν β)
  have hWMX_diff : DifferentiableOn ℂ (WMX K K' ν β M ω ϖ) V :=
    hRQ_diff.sub (Lx.differentiable.comp_differentiableOn hk_diff)
  have hRQ_unif : ∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a →
      ‖RQ K K' ν β z‖ ≤ N0 * (a + |z.im|) ^ (-(3 : ℝ) / 4) := fun z hz => by
    have hR1 : 1 ≤ a + |z.im| := by linarith [abs_nonneg z.im]
    rcases le_or_gt (a + |z.im|) (7200 * P ^ 2) with hR | hR
    · exact (hRQ_lo z hz hR).trans (mul_le_mul_of_nonneg_right hNo_le (by positivity))
    · exact ((hRQ_hi z hz hR.le).trans (mul_le_mul_of_nonneg_right hNo_le (by positivity))).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)) (by positivity))
  have hpin_unif : ∀ m ≤ 2, ∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a →
      ‖iteratedDeriv m (pinM K K' ν β M ω) z‖ ≤
        Bmax * N0 ^ 6 * (a + |z.im|) ^ (-(3 * ((m : ℝ) + 1) / 4)) := by
    intro m hm z hz
    set R := a + |z.im|
    have hR1 : 1 ≤ R := by unfold R; linarith [abs_nonneg z.im]
    have hCm : ordinaryBandConst c₂ 7200 m ≤ Bmax := by
      unfold Bmax; interval_cases m
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    have hNm : N0 ^ (m + 4) ≤ N0 ^ 6 := pow_le_pow_right₀ hN01 (by omega)
    have hPinv : P ^ (-(1 : ℝ) / 2) ≤ 1 := by
      calc P ^ (-(1 : ℝ) / 2) ≤ P ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
        _ = 1 := Real.rpow_zero P
    have hRpow : R ^ (-(3 : ℝ) / 4 - (m : ℝ)) ≤ R ^ (-(3 * ((m : ℝ) + 1) / 4)) :=
      Real.rpow_le_rpow_of_exponent_le hR1 (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith)
    obtain ⟨hlo, hhi⟩ := hband m z hz
    rcases le_or_gt R (7200 * P ^ 2) with hR | hR
    · exact (hlo hR).2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul hCm hNm (by positivity) hBmax0.le) (by positivity))
    · calc ‖iteratedDeriv m (pinM K K' ν β M ω) z‖
          ≤ ordinaryBandConst c₂ 7200 m * N0 ^ (m + 4) * P ^ (-(1 : ℝ) / 2) * R ^ (-(3 : ℝ) / 4 - (m : ℝ)) :=
            (hhi hR.le).2
        _ ≤ (Bmax * N0 ^ 6) * 1 * R ^ (-(3 * ((m : ℝ) + 1) / 4)) :=
            mul_le_mul (mul_le_mul (mul_le_mul hCm hNm (by positivity) hBmax0.le) hPinv (by positivity) (by positivity))
              hRpow (by positivity) (by positivity)
        _ = Bmax * N0 ^ 6 * R ^ (-(3 * ((m : ℝ) + 1) / 4)) := by ring
  obtain ⟨_, _, hφ1_diff, -, hfilt_bd⟩ := Wave2.scalar_filter_deriv_bounds ha0 (by norm_num : (1 / 1024 : ℝ) ≤ 1 / 4) hϖa
  have hk_unif : ∀ j ≤ 2, ∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a →
      ‖iteratedDeriv j (kM K K' ν β M ω ϖ) z‖ ≤
        1536 * Bmax * N0 ^ 6 * (a + |z.im|) ^ (-(3 * ((j : ℝ) + 1) / 4)) := by
    intro j hj z hz
    set R := a + |z.im|
    have hR1 : 1 ≤ R := by unfold R; linarith [abs_nonneg z.im]
    have hR0 : 0 < R := by linarith
    have hpin_diff' : DifferentiableOn ℂ (pinM K K' ν β M ω) V := hpin_diff
    change ‖iteratedDeriv j (fun w : ℂ => ((ϖ : ℂ) / (w + (ϖ : ℂ))) • pinM K K' ν β M ω w) z‖ ≤ _
    rw [Wave2.iteratedDeriv_smul_holo hV_open (hφ1_diff.mono inter_subset_right) hpin_diff' j z (hV_sub z hz)]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ k ∈ Finset.range (j + 1),
        ‖(j.choose k : ℂ) • (iteratedDeriv k (fun w : ℂ => (ϖ : ℂ) / (w + (ϖ : ℂ))) z •
            iteratedDeriv (j - k) (pinM K K' ν β M ω) z)‖ ≤
          512 * Bmax * N0 ^ 6 * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by
      intro k hk
      have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [norm_smul, norm_smul, Complex.norm_natCast]
      have h1 := (hfilt_bd k z hz).1
      have h2 := hpin_unif (j - k) (by omega) z hz
      have hc_le : (j.choose k : ℝ) ≤ 4 := by
        exact_mod_cast (Nat.choose_le_two_pow j k).trans (by interval_cases j <;> norm_num)
      have hf4 : (k.factorial : ℝ) * (4 : ℝ) ^ (k + 1) ≤ 128 := by
        have : k ≤ 2 := by omega
        interval_cases k <;> norm_num
      have hRexp : R ^ (-(k : ℝ)) * R ^ (-(3 * (((j - k : ℕ) : ℝ) + 1) / 4)) ≤
          R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by
        rw [← Real.rpow_add hR0]
        refine Real.rpow_le_rpow_of_exponent_le hR1 ?_
        rw [Nat.cast_sub hkj]; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
      calc (j.choose k : ℝ) * (‖iteratedDeriv k (fun w : ℂ => (ϖ : ℂ) / (w + (ϖ : ℂ))) z‖ *
              ‖iteratedDeriv (j - k) (pinM K K' ν β M ω) z‖)
          ≤ 4 * (((k.factorial : ℝ) * (4 : ℝ) ^ (k + 1) * R ^ (-(k : ℝ))) *
              (Bmax * N0 ^ 6 * R ^ (-(3 * (((j - k : ℕ) : ℝ) + 1) / 4)))) :=
            mul_le_mul hc_le (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) (by positivity) (by norm_num)
        _ = (4 * ((k.factorial : ℝ) * (4 : ℝ) ^ (k + 1))) * (Bmax * N0 ^ 6) *
              (R ^ (-(k : ℝ)) * R ^ (-(3 * (((j - k : ℕ) : ℝ) + 1) / 4))) := by ring
        _ ≤ (4 * 128) * (Bmax * N0 ^ 6) * R ^ (-(3 * ((j : ℝ) + 1) / 4)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf4 (by norm_num)) (by positivity))
              hRexp (by positivity) (by positivity)
        _ = 512 * Bmax * N0 ^ 6 * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hj3 : ((j + 1 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast Nat.succ_le_succ hj
    calc ((j + 1 : ℕ) : ℝ) * (512 * Bmax * N0 ^ 6 * R ^ (-(3 * ((j : ℝ) + 1) / 4)))
        ≤ 3 * (512 * Bmax * N0 ^ 6 * R ^ (-(3 * ((j : ℝ) + 1) / 4))) :=
          mul_le_mul_of_nonneg_right hj3 (by positivity)
      _ = 1536 * Bmax * N0 ^ 6 * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by ring
  have hiter_RQ := Wave2.iteratedDeriv_multiplier_eq hU_open hRQ_d hRQ_d
  have hWMX_unif : ∀ j ≤ 2, ∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a →
      ‖iteratedDeriv j (WMX K K' ν β M ω ϖ) z‖ ≤
        (2 + 1536 * Bmax) * N0 ^ 7 * P * (a + |z.im|) ^ (-(3 * ((j : ℝ) + 1) / 4)) := by
    intro j hj z hz
    set R := a + |z.im|
    have hR0 : 0 < R := by unfold R; linarith [abs_nonneg z.im]
    have hiter_sub : ∀ n : ℕ, ∀ w ∈ V,
        iteratedDeriv n (WMX K K' ν β M ω ϖ) w =
          iteratedDeriv n (RQ K K' ν β) w - Lx (iteratedDeriv n (kM K K' ν β M ω ϖ) w) := by
      intro n
      induction n with
      | zero => intro w _; simp [iteratedDeriv_zero, WMX, Lx]
      | succ n ih =>
        intro w hw
        rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ]
        have hev : iteratedDeriv n (WMX K K' ν β M ω ϖ) =ᶠ[𝓝 w]
            fun u => iteratedDeriv n (RQ K K' ν β) u - Lx (iteratedDeriv n (kM K K' ν β M ω ϖ) u) := by
          filter_upwards [hV_open.mem_nhds hw] with u hu; exact ih u hu
        rw [hev.deriv_eq]
        have hRQ_n : DifferentiableOn ℂ (iteratedDeriv n (RQ K K' ν β)) V := by
          clear ih hev; induction n with
          | zero => simpa [iteratedDeriv_zero] using hRQ_diff
          | succ m ihm => simpa [iteratedDeriv_succ] using ihm.deriv hV_open
        have hk_n : DifferentiableOn ℂ (iteratedDeriv n (kM K K' ν β M ω ϖ)) V := by
          clear ih hev hRQ_n; induction n with
          | zero =>
              have hk_diff' : DifferentiableOn ℂ (kM K K' ν β M ω ϖ) V := hk_diff
              simpa [iteratedDeriv_zero] using hk_diff'
          | succ m ihm => simpa [iteratedDeriv_succ] using ihm.deriv hV_open
        exact ((hRQ_n.differentiableAt (hV_open.mem_nhds hw)).hasDerivAt.sub
          (Lx.hasFDerivAt.comp_hasDerivAt w (hk_n.differentiableAt (hV_open.mem_nhds hw)).hasDerivAt)).deriv
    rw [hiter_sub j z (hV_sub z hz)]
    have hRQ_j : ‖iteratedDeriv j (RQ K K' ν β) z‖ ≤
        2 * N0 ^ 7 * P * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by
      rw [hiter_RQ j z (hU_sub z hz), norm_smul, norm_mul, norm_pow, norm_neg, norm_one,
        one_pow, one_mul, Complex.norm_natCast]
      have hpow : ‖RQ K K' ν β z ^ j * RQ K K' ν β z‖ ≤ (N0 * R ^ (-(3 : ℝ) / 4)) ^ (j + 1) := by
        rw [← pow_succ]
        exact clm_opNorm_pow_le (RQ K K' ν β z) (hRQ_unif z hz) (j + 1)
      have hpow' : (N0 * R ^ (-(3 : ℝ) / 4)) ^ (j + 1) =
          N0 ^ (j + 1) * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by
        rw [mul_pow, ← Real.rpow_natCast (R ^ (-(3 : ℝ) / 4)) (j + 1), ← Real.rpow_mul hR0.le]
        congr 2; push_cast; ring
      have hfac2 : (j.factorial : ℝ) ≤ 2 := by interval_cases j <;> norm_num
      have hN1 : N0 ^ (j + 1) ≤ N0 ^ 7 := pow_le_pow_right₀ hN01 (by omega)
      calc (j.factorial : ℝ) * ‖RQ K K' ν β z ^ j * RQ K K' ν β z‖
          ≤ 2 * (N0 ^ (j + 1) * R ^ (-(3 * ((j : ℝ) + 1) / 4))) :=
            mul_le_mul hfac2 (hpow.trans_eq hpow') (norm_nonneg _) (by norm_num)
        _ ≤ 2 * (N0 ^ 7 * P * R ^ (-(3 * ((j : ℝ) + 1) / 4))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (hN1.trans (le_mul_of_one_le_right (by positivity) hP1)) (by positivity)) (by norm_num)
        _ = 2 * N0 ^ 7 * P * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by ring
    have hLx_j : ‖Lx (iteratedDeriv j (kM K K' ν β M ω ϖ) z)‖ ≤
        1536 * Bmax * N0 ^ 7 * P * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by
      have hFaX0 : ‖Fa K K' ν β‖ ≤ N0 * P := hFaX_bd.trans (mul_le_mul_of_nonneg_right hNo_le hP0.le)
      calc ‖(iteratedDeriv j (kM K K' ν β M ω ϖ) z).smulRight (Fa K K' ν β)‖
          ≤ ‖iteratedDeriv j (kM K K' ν β M ω ϖ) z‖ * ‖Fa K K' ν β‖ :=
            opNorm_smulRight_le _ _
        _ ≤ (1536 * Bmax * N0 ^ 6 * R ^ (-(3 * ((j : ℝ) + 1) / 4))) * (N0 * P) :=
            mul_le_mul (hk_unif j hj z hz) hFaX0 (norm_nonneg _) (by positivity)
        _ = 1536 * Bmax * (N0 ^ 6 * N0) * P * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by ring
        _ = 1536 * Bmax * N0 ^ 7 * P * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by rw [← pow_succ]
    exact (norm_sub_le _ _).trans (by linarith)
  obtain ⟨hKWX_ifc, -, hKWX_mom⟩ := hdyad ha1 hc hcb
    (D := (2 + 1536 * Bmax) * N0 ^ 7 * P) (by positivity) hV_open hV_sub hWMX_diff fun z hz => by
    refine ⟨?_, ?_, ?_⟩
    · have h0 := hWMX_unif 0 (by norm_num) z hz
      rw [iteratedDeriv_zero] at h0
      exact h0.trans_eq (by congr 2; norm_num)
    · have h1 := hWMX_unif 1 (by norm_num) z hz
      rw [iteratedDeriv_one] at h1
      exact h1.trans_eq (by congr 2; norm_num)
    · have h2 := hWMX_unif 2 (by norm_num) z hz
      rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
      exact h2.trans_eq (by congr 2; norm_num)
  -- Identify `KordProd` and `KW`
  let KWX_c := invFourierCont (fun η => WMX K K' ν β M ω ϖ ((η : ℂ) * I))
  have hKordProd_cand : IsInvFourierCont (fun η => MordProd K K' ν β M ω ϖ ((η : ℂ) * I))
      (fun t => (KWX_c t).prod (Kord K K' ν β M ω ϖ t)) :=
    isInvFourierCont_prod hKWX_ifc hKord_ifc
  have hKordProd_eq : KordProd K K' ν β M ω ϖ = fun t => (KWX_c t).prod (Kord K K' ν β M ω ϖ t) :=
    invFourierCont_eq_of_spec hKordProd_cand
  have hKordProd_ifc : IsInvFourierCont (fun η => MordProd K K' ν β M ω ϖ ((η : ℂ) * I))
      (KordProd K K' ν β M ω ϖ) := by rw [hKordProd_eq]; exact hKordProd_cand
  have hKW_eq : KW K K' ν β M ω ϖ = KWX_c := by
    funext t; unfold KW; rw [hKordProd_eq]
    exact ContinuousLinearMap.ext fun g => rfl
  have hKW_ifc : IsInvFourierCont (fun η => WMX K K' ν β M ω ϖ ((η : ℂ) * I)) (KW K K' ν β M ω ϖ) := by
    rw [hKW_eq]; exact hKWX_ifc
  -- Full artificial field kernel `KWFull = KW + causalExpKernel a VX_a + causalExpKernel ϖ VX_ϖ`
  let φY : Fin 2 → Y0Space a P M := fun i => toY0 (M := M) ha (prof K K' ν β) hP0 (φX i) (hφ_dom i)
  let cc : Fin 2 → ℂ := fun i => pinY0 K K' ν β M ω (φY i)
  let r_wa : ℂ := ((ϖ : ℂ) / ((ϖ : ℂ) - (a : ℂ)))
  let VX_a : X2Space a →L[ℂ] X2Space a :=
    ∑ i : Fin 2, ((ψ i).smulRight (φX i) - (r_wa * cc i) • (ψ i).smulRight (Fa K K' ν β))
  let VX_ϖ : X2Space a →L[ℂ] X2Space a :=
    ∑ i : Fin 2, (r_wa * cc i) • (ψ i).smulRight (Fa K K' ν β)
  have hPiY0 := PiCenY0_eq_sum_modes (M := M) ha hP0 φX ψ hφ_dom hPi_sum
  have hWMXArt_eq : (fun η : ℝ => WMXArt K K' ν β M ω ϖ ((η : ℂ) * I)) =
      fun η : ℝ => WMX K K' ν β M ω ϖ ((η : ℂ) * I) +
        ((((η : ℂ) * I + (a : ℂ))⁻¹ • VX_a) + (((η : ℂ) * I + (ϖ : ℂ))⁻¹ • VX_ϖ)) := by
    funext η
    set z : ℂ := (η : ℂ) * I
    have hza : z + (a : ℂ) ≠ 0 := fun h0 => by
      have := congrArg Complex.re h0; simp [z] at this; linarith
    have hzϖ : z + (ϖ : ℂ) ≠ 0 := fun h0 => by
      have := congrArg Complex.re h0; simp [z] at this; linarith
    have hϖaC : (ϖ : ℂ) - (a : ℂ) ≠ 0 := by
      have : ((ϖ - a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hϖ_sub0.ne'
      simpa using this
    obtain ⟨hpf_k, -⟩ := partial_frac_filter hza hzϖ hϖaC
    refine ContinuousLinearMap.ext fun g => ?_
    simp only [WMXArt, WMX, Rart, kMArt, kM, pinMArt, pinM, UobsArt, sub_apply,
      add_apply, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, hPi_sum g, hPiY0,
      map_add, map_smul, smul_eq_mul, smul_smul, VX_a, VX_ϖ, r_wa, Fin.sum_univ_two]
    exact central_filter_split_X hza hzϖ hϖaC (RQ K K' ν β z g) (Fa K K' ν β)
      (φX 0) (φX 1) (pinY0 K K' ν β M ω (Uobs K K' ν β M z g)) (cc 0) (cc 1) (ψ 0 g) (ψ 1 g)
  let KWXFull_cand : ℝ → X2Space a →L[ℂ] X2Space a :=
    fun t => KW K K' ν β M ω ϖ t + (causalExpKernel a VX_a t + causalExpKernel ϖ VX_ϖ t)
  have hKWXFull_ifc : IsInvFourierCont (fun η => WMXArt K K' ν β M ω ϖ ((η : ℂ) * I)) KWXFull_cand := by
    rw [hWMXArt_eq]
    exact isInvFourierCont_add hKW_ifc
      (isInvFourierCont_add (isInvFourierCont_causalExpKernel ha0 VX_a)
        (isInvFourierCont_causalExpKernel hϖ0 VX_ϖ))
  have hKordProdFull_cand : IsInvFourierCont (fun η => MordProdArt K K' ν β M ω ϖ ((η : ℂ) * I))
      (fun t => (KWXFull_cand t).prod (KordFull K K' ν β M ω ϖ t)) :=
    isInvFourierCont_prod hKWXFull_ifc hKordFull_ifc
  have hKordProdFull_eq : KordProdFull K K' ν β M ω ϖ =
      fun t => (KWXFull_cand t).prod (KordFull K K' ν β M ω ϖ t) :=
    invFourierCont_eq_of_spec hKordProdFull_cand
  have hKordProdFull_ifc : IsInvFourierCont (fun η => MordProdArt K K' ν β M ω ϖ ((η : ℂ) * I))
      (KordProdFull K K' ν β M ω ϖ) := by rw [hKordProdFull_eq]; exact hKordProdFull_cand
  have hKWFull_eq : KWFull K K' ν β M ω ϖ = KWXFull_cand := by
    funext t; unfold KWFull; rw [hKordProdFull_eq]
    exact ContinuousLinearMap.ext fun g => rfl
  have hKWFull_ifc : IsInvFourierCont (fun η => WMXArt K K' ν β M ω ϖ ((η : ℂ) * I))
      (KWFull K K' ν β M ω ϖ) := by rw [hKWFull_eq]; exact hKWXFull_ifc
  -- Norm bounds on `VX_a` and `VX_ϖ`
  have hrwa_norm : ‖r_wa‖ ≤ 2 := by
    have h1 : ‖r_wa‖ = ϖ / (ϖ - a) := by
      unfold r_wa
      rw [show (ϖ : ℂ) - (a : ℂ) = ((ϖ - a : ℝ) : ℂ) by push_cast; rfl, norm_div,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hϖ0.le, Real.norm_of_nonneg hϖ_sub0.le]
    rw [h1]; exact hϖ_over
  have hP0_let : 0 < P := hP0
  have hFaX0 : ‖Fa K K' ν β‖ ≤ N0 * P := hFaX_bd.trans (mul_le_mul_of_nonneg_right hNo_le hP0.le)
  have hV_term : ∀ i : Fin 2, ‖(r_wa * cc i) • (ψ i).smulRight (Fa K K' ν β)‖ ≤ 2 * N0 ^ 3 := fun i => by
    rw [norm_smul, norm_mul]
    have hsr : ‖(ψ i).smulRight (Fa K K' ν β)‖ ≤ N0 ^ 2 * P :=
      (opNorm_smulRight_le _ _).trans
        ((mul_le_mul ((hψ_bd i).trans hNc_le) hFaX0 (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have hci : ‖cc i‖ ≤ N0 / P := (hpin_split i (hφ_dom i)).1.trans (div_le_div_of_nonneg_right hNc_le hP0.le)
    calc ‖r_wa‖ * ‖cc i‖ * ‖(ψ i).smulRight (Fa K K' ν β)‖
        ≤ (2 * (N0 / P)) * (N0 ^ 2 * P) :=
          mul_le_mul (mul_le_mul hrwa_norm hci (norm_nonneg _) (by norm_num)) hsr (norm_nonneg _) (by positivity)
      _ = 2 * N0 ^ 3 := by field_simp [hP0_let.ne']
  have hVXa_norm : ‖VX_a‖ ≤ 6 * N0 ^ 7 * P := by
    refine (norm_sum_le _ _).trans ?_
    rw [Fin.sum_univ_two]
    have hbi : ∀ i : Fin 2, ‖(ψ i).smulRight (φX i) - (r_wa * cc i) • (ψ i).smulRight (Fa K K' ν β)‖ ≤
        3 * N0 ^ 7 * P := fun i => by
      refine (norm_sub_le _ _).trans ?_
      have h1 : ‖(ψ i).smulRight (φX i)‖ ≤ N0 ^ 2 :=
        (opNorm_smulRight_le _ _).trans
          ((mul_le_mul ((hψ_bd i).trans hNc_le) ((hφX_bd i).trans hNc_le) (norm_nonneg _) (by positivity)).trans_eq (by ring))
      have h2 := hV_term i
      have hN27 : N0 ^ 2 ≤ N0 ^ 7 := pow_le_pow_right₀ hN01 (by norm_num)
      have hN37 : N0 ^ 3 ≤ N0 ^ 7 := pow_le_pow_right₀ hN01 (by norm_num)
      have hN7P : N0 ^ 7 ≤ N0 ^ 7 * P := le_mul_of_one_le_right (by positivity) hP1
      linarith
    exact (add_le_add (hbi 0) (hbi 1)).trans_eq (by ring)
  have hVXϖ_norm : ‖VX_ϖ‖ ≤ 6 * N0 ^ 7 * P := by
    refine (norm_sum_le _ _).trans ?_
    rw [Fin.sum_univ_two]
    have hN37 : N0 ^ 3 ≤ N0 ^ 7 := pow_le_pow_right₀ hN01 (by norm_num)
    have hN7P : N0 ^ 7 ≤ N0 ^ 7 * P := le_mul_of_one_le_right (by positivity) hP1
    have hN7P0 : 0 ≤ N0 ^ 7 * P := by positivity
    linarith [hV_term 0, hV_term 1]
  -- Embeddings `embG` (`≤ P^{-1/2}`) and `burnOp` (`≤ N0 * P`)
  have hemb_norm : ‖embG K K' ν β H J Kg‖ ≤ P ^ (-(1 / 2 : ℝ)) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    calc ‖embG K K' ν β H J Kg v‖ ≤ ‖v‖ / √P := BurnRows.norm_embX_le (a := a) hP0 v
      _ = P ^ (-(1 / 2 : ℝ)) * ‖v‖ := by
          rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hP0.le, mul_comm]
  have hburn_norm : ‖burnOp K K' ν β‖ ≤ N0 * P :=
    hburn_bd.trans (mul_le_mul_of_nonneg_right hNo_le hP0.le)
  have hcompG_norm : ‖(ContinuousLinearMap.compL ℂ (GSpace a P H J Kg) (X2Space a) (X2Space a)).flip
      (embG K K' ν β H J Kg)‖ ≤ P ^ (-(1 / 2 : ℝ)) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun T => ?_
    exact (ContinuousLinearMap.opNorm_comp_le T (embG K K' ν β H J Kg)).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hemb_norm (norm_nonneg T))
  have hcompB_norm : ‖(ContinuousLinearMap.compL ℂ (XSpace a) (X2Space a) (X2Space a)).flip
      (burnOp K K' ν β)‖ ≤ N0 * P := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun T => ?_
    exact (ContinuousLinearMap.opNorm_comp_le T (burnOp K K' ν β)).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hburn_norm (norm_nonneg T))
  refine ⟨hKordProd_ifc, hKordProdFull_ifc, hKW_ifc, hKWFull_ifc, fun t => ?_, fun q => ?_⟩
  · constructor
    · rw [hKordProd_eq]; exact ContinuousLinearMap.ext fun g => rfl
    · rw [hKordProdFull_eq]; exact ContinuousLinearMap.ext fun g => rfl
  · have hKW_m : Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖KW K K' ν β M ω ϖ t‖) volume ∧
        ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖KW K K' ν β M ω ϖ t‖ ≤
          ordFieldMomConst Cdyad (1 / 1024) c c₂ 7200 q * N0 ^ 7 * P / a ^ q := by
      rw [hKW_eq]
      refine ⟨(hKWX_mom q).1, (hKWX_mom q).2.trans ?_⟩
      unfold ordFieldMomConst
      rw [mul_pow]
      have h1 : Cdyad * (q.factorial : ℝ) / (((1 / 1024 : ℝ) - c) ^ q * a ^ q) *
          ((2 + 1536 * Bmax) * N0 ^ 7 * P) =
          (Cdyad * (2 + 1536 * Bmax) / ((1 / 1024 : ℝ) - c) ^ q) * (q.factorial : ℝ) * N0 ^ 7 * P / a ^ q := by
        field_simp [hbc.ne', ha0.ne']
      rw [h1]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have : 0 ≤ 12 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * N0 ^ 7 * P := by positivity
      linarith
    have hxa := causalExpKernel_moment_le ha1 hc.le (by linarith) le_rfl VX_a q
    have ha_le_ϖ : a ≤ ϖ := by linarith only [hϖa, ha0]
    have hxϖ := causalExpKernel_moment_le ha1 hc.le (by linarith) ha_le_ϖ VX_ϖ q
    have hxa_bd : ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖causalExpKernel a VX_a t‖ ≤
        6 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * N0 ^ 7 * P / a ^ q := by
      refine hxa.2.trans ?_
      calc (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (a * a ^ q) * ‖VX_a‖
          ≤ (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (1 * a ^ q) * (6 * N0 ^ 7 * P) :=
            mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_right ha1 (by positivity))) hVXa_norm (norm_nonneg _) (by positivity)
        _ = 6 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * N0 ^ 7 * P / a ^ q := by rw [one_mul]; ring
    have hxϖ_bd : ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖causalExpKernel ϖ VX_ϖ t‖ ≤
        6 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * N0 ^ 7 * P / a ^ q := by
      refine hxϖ.2.trans ?_
      calc (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (ϖ * a ^ q) * ‖VX_ϖ‖
          ≤ (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (1 * a ^ q) * (6 * N0 ^ 7 * P) :=
            mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_right (by linarith) (by positivity))) hVXϖ_norm (norm_nonneg _) (by positivity)
        _ = 6 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * N0 ^ 7 * P / a ^ q := by rw [one_mul]; ring
    have hcen_m := moment_add_le hxa.1 hxϖ.1 hxa_bd hxϖ_bd
      ((isInvFourierCont_causalExpKernel ha0 VX_a).1.aestronglyMeasurable.add
        (isInvFourierCont_causalExpKernel hϖ0 VX_ϖ).1.aestronglyMeasurable)
    have hKWFull_m : Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖KWFull K K' ν β M ω ϖ t‖) volume ∧
        ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖KWFull K K' ν β M ω ϖ t‖ ≤
          ordFieldMomConst Cdyad (1 / 1024) c c₂ 7200 q * N0 ^ 7 * P / a ^ q := by
      have hKW_int1 : Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖KW K K' ν β M ω ϖ t‖) volume := by
        rw [hKW_eq]; exact (hKWX_mom q).1
      have hKW_bd1 : ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖KW K K' ν β M ω ϖ t‖ ≤
          Cdyad * (q.factorial : ℝ) / (((1 / 1024 : ℝ) - c) * a) ^ q * ((2 + 1536 * Bmax) * N0 ^ 7 * P) := by
        rw [hKW_eq]; exact (hKWX_mom q).2
      have hsum := moment_add_le hKW_int1 hcen_m.1 hKW_bd1 hcen_m.2
        (hKW_ifc.1.aestronglyMeasurable.add
          ((isInvFourierCont_causalExpKernel ha0 VX_a).1.aestronglyMeasurable.add
            (isInvFourierCont_causalExpKernel hϖ0 VX_ϖ).1.aestronglyMeasurable))
      rw [hKWFull_eq]
      refine ⟨hsum.1, hsum.2.trans ?_⟩
      unfold ordFieldMomConst
      rw [mul_pow]
      have h1 : Cdyad * (q.factorial : ℝ) / (((1 / 1024 : ℝ) - c) ^ q * a ^ q) *
          ((2 + 1536 * Bmax) * N0 ^ 7 * P) =
          (Cdyad * (2 + 1536 * Bmax) / ((1 / 1024 : ℝ) - c) ^ q) * (q.factorial : ℝ) * N0 ^ 7 * P / a ^ q := by
        field_simp [hbc.ne', ha0.ne']
      rw [h1]
      exact le_of_eq (by ring)
    have hG_red := moment_comp_clm_le
      ((ContinuousLinearMap.compL ℂ (GSpace a P H J Kg) (X2Space a) (X2Space a)).flip (embG K K' ν β H J Kg))
      hcompG_norm hKW_m.1 hKW_m.2 hKW_ifc.1.aestronglyMeasurable
    have hG_full := moment_comp_clm_le
      ((ContinuousLinearMap.compL ℂ (GSpace a P H J Kg) (X2Space a) (X2Space a)).flip (embG K K' ν β H J Kg))
      hcompG_norm hKWFull_m.1 hKWFull_m.2 hKWFull_ifc.1.aestronglyMeasurable
    have hB_red := moment_comp_clm_le
      ((ContinuousLinearMap.compL ℂ (XSpace a) (X2Space a) (X2Space a)).flip (burnOp K K' ν β))
      hcompB_norm hKW_m.1 hKW_m.2 hKW_ifc.1.aestronglyMeasurable
    have hB_full := moment_comp_clm_le
      ((ContinuousLinearMap.compL ℂ (XSpace a) (X2Space a) (X2Space a)).flip (burnOp K K' ν β))
      hcompB_norm hKWFull_m.1 hKWFull_m.2 hKWFull_ifc.1.aestronglyMeasurable
    have hPsqrt : P ^ (-(1 / 2 : ℝ)) * P = √P := by
      calc P ^ (-(1 / 2 : ℝ)) * P = P ^ (-(1 / 2 : ℝ)) * P ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = P ^ (-(1 / 2 : ℝ) + 1) := (Real.rpow_add hP0 _ _).symm
        _ = √P := by rw [Real.sqrt_eq_rpow]; norm_num
    have hCm0 := (ordFieldMomConst_pos hCd0 hcb hc₂ (by norm_num : (0 : ℝ) < 7200) q).le
    refine ⟨hKW_m.1, hKWFull_m.1, hG_red.1, hG_full.1, hB_red.1, hB_full.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hKW_m.2.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN07_le hCm0) hP0.le) (by positivity))
    · exact hKWFull_m.2.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN07_le hCm0) hP0.le) (by positivity))
    · refine hG_red.2.trans ?_
      calc P ^ (-(1 / 2 : ℝ)) * (ordFieldMomConst Cdyad (1 / 1024) c c₂ 7200 q * N0 ^ 7 * P / a ^ q)
          = ordFieldMomConst Cdyad (1 / 1024) c c₂ 7200 q * N0 ^ 7 * (P ^ (-(1 / 2 : ℝ)) * P) / a ^ q := by ring
        _ = ordFieldMomConst Cdyad (1 / 1024) c c₂ 7200 q * N0 ^ 7 * √P / a ^ q := by rw [hPsqrt]
        _ ≤ ordFieldMomConst Cdyad (1 / 1024) c c₂ 7200 q * N * √P / a ^ q :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hN07_le hCm0) (Real.sqrt_nonneg P)) (by positivity)
    · refine hG_full.2.trans ?_
      calc P ^ (-(1 / 2 : ℝ)) * (ordFieldMomConst Cdyad (1 / 1024) c c₂ 7200 q * N0 ^ 7 * P / a ^ q)
          = ordFieldMomConst Cdyad (1 / 1024) c c₂ 7200 q * N0 ^ 7 * (P ^ (-(1 / 2 : ℝ)) * P) / a ^ q := by ring
        _ = ordFieldMomConst Cdyad (1 / 1024) c c₂ 7200 q * N0 ^ 7 * √P / a ^ q := by rw [hPsqrt]
        _ ≤ ordFieldMomConst Cdyad (1 / 1024) c c₂ 7200 q * N * √P / a ^ q :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hN07_le hCm0) (Real.sqrt_nonneg P)) (by positivity)
    · refine hB_red.2.trans_eq ?_
      change N0 * P * (ordFieldMomConst Cdyad (1 / 1024) c c₂ 7200 q * N0 ^ 7 * P / a ^ q) =
        ordFieldMomConst Cdyad (1 / 1024) c c₂ 7200 q * N * P ^ 2 / a ^ q
      rw [← hN08_eq]; ring
    · refine hB_full.2.trans_eq ?_
      change N0 * P * (ordFieldMomConst Cdyad (1 / 1024) c c₂ 7200 q * N0 ^ 7 * P / a ^ q) =
        ordFieldMomConst Cdyad (1 / 1024) c c₂ 7200 q * N * P ^ 2 / a ^ q
      rw [← hN08_eq]; ring

end OrdinaryField

/-! ### Section 4: Sharper Ambient Field Kernels (`ambientkernelv4:theorem`) -/

section AmbientTheorem

/-- Canonical reduced prepared scalar filter kernel `k_{prep,ϖ} = 𝓕⁻¹[k_ϖ(i·)|_{𝒢_β}]`. -/
noncomputable def kPrepRate (K K' : ℝ → ℝ → ℝ) (ν β M H J Kg : ℝ) (ω : ℝ → ℝ) (ϖ : ℝ) :
    ℝ → GSpace (famA K K' ν β) (famP K K' ν β) H J Kg →L[ℂ] ℂ :=
  invFourierCont (fun η => (kM K K' ν β M ω ϖ ((η : ℂ) * I)).comp (embG K K' ν β H J Kg))

/-- Canonical reduced burning scalar filter kernel `k_{burn,ϖ} = 𝓕⁻¹[k_ϖ(i·) C_r]`. -/
noncomputable def kBurnRate (K K' : ℝ → ℝ → ℝ) (ν β M : ℝ) (ω : ℝ → ℝ) (ϖ : ℝ) :
    ℝ → XSpace (famA K K' ν β) →L[ℂ] ℂ :=
  invFourierCont (fun η => (kM K K' ν β M ω ϖ ((η : ℂ) * I)).comp (burnOp K K' ν β))

noncomputable def ambMomConst (C34 C12 b c c₂ : ℝ) (q : ℕ) : ℝ :=
  (4 * (C34 + C12) / (1 / 1024 - c) ^ q +
    16 * (1 + c₂) * (2 : ℝ) ^ (q + 2) / (b - c) ^ q +
    32 * (2 : ℝ) ^ (q + 1)) * (q.factorial : ℝ)

lemma ambMomConst_pos {C34 C12 b c c₂ : ℝ} (h34 : 0 < C34) (h12 : 0 < C12)
    (hcb : c < b) (hc1024 : c < 1 / 1024) (hc₂ : 0 < c₂) (q : ℕ) :
    0 < ambMomConst C34 C12 b c c₂ q := by
  unfold ambMomConst
  have h1 : 0 < (1 / 1024 : ℝ) - c := by linarith
  have h2 : 0 < b - c := by linarith
  have hfac : (0 : ℝ) < (q.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos q
  positivity

set_option maxHeartbeats 1600000 in
/-- **Headline Theorem (`ambientkernelv4:theorem`, paper line 19323)** (*Raw and filtered field
moments without a positive power loss*):
Unconditional on the constructed family `hF : ColdFamily K K'`, instantiated on all ten named
canonical kernels `Actual.Uprep`, `Actual.UprepFull`, `Actual.Uburn`, `Actual.UburnFull`,
`Actual.kPrepRate`, `Actual.kBurnRate`, `Actual.Wprep`, `Actual.WprepFull`, `Actual.Wburn`,
`Actual.WburnFull`, establishing `IsInvFourierCont`, exact physical-field subtraction identities
`Wprep = Uprep - kPrepRate • Fa` and `Wburn = Uburn - kBurnRate • Fa`, and all four displayed
no-loss moment bounds (`ambientkernelv4:rawprep`, `:rawburn`, `:k`, `:filtered`) for both reduced
and full artificial inverses and every admissible filter rate `ϖ`.
Every existential binder is a constant or proof only (Rule 5). -/
theorem ambientkernelv4_theorem_actual {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {M H J Kg c₁ c₂ : ℝ} {ω : ℝ → ℝ}
    (hM0 : 0 < M) (hH6 : 6 ≤ H) (hJ0 : 0 ≤ J) (hKg0 : 0 ≤ Kg)
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ ε_star : ℝ, 0 < ε_star ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
        ∃ (c KN : ℝ) (DN : ℕ) (C_mom : ℕ → ℝ) (β₀ : ℝ),
          0 < c ∧ 1 ≤ KN ∧ (∀ q, 0 < C_mom q) ∧
          ∀ β ≥ β₀,
            ∃ (_ : 0 < famA K K' ν β) (_ : 0 < famP K K' ν β),
              let a := famA K K' ν β
              let P := famP K K' ν β
              let N := KN * (a + 1) ^ DN
              1 ≤ a ∧ 1 ≤ P ∧ 2 * a ≤ P ∧
              ∀ ϖ : ℝ, 2 * a ≤ ϖ → c₁ * P ≤ ϖ → ϖ ≤ c₂ * P →
                -- Canonical `IsInvFourierCont` for ALL 10 kernels
                IsInvFourierCont (fun η => MrawPrep K K' ν β H J Kg ((η : ℂ) * I)) (Uprep K K' ν β H J Kg) ∧
                IsInvFourierCont (fun η => MrawPrepArt K K' ν β H J Kg ((η : ℂ) * I)) (UprepFull K K' ν β H J Kg) ∧
                IsInvFourierCont (fun η => MrawBurn K K' ν β ((η : ℂ) * I)) (Uburn K K' ν β) ∧
                IsInvFourierCont (fun η => MrawBurnArt K K' ν β ((η : ℂ) * I)) (UburnFull K K' ν β) ∧
                IsInvFourierCont (fun η => (kM K K' ν β M ω ϖ ((η : ℂ) * I)).comp (embG K K' ν β H J Kg))
                  (kPrepRate K K' ν β M H J Kg ω ϖ) ∧
                IsInvFourierCont (fun η => (kM K K' ν β M ω ϖ ((η : ℂ) * I)).comp (burnOp K K' ν β))
                  (kBurnRate K K' ν β M ω ϖ) ∧
                IsInvFourierCont (fun η => MfiltPrepX K K' ν β M H J Kg ω ϖ ((η : ℂ) * I))
                  (Wprep K K' ν β M H J Kg ω ϖ) ∧
                IsInvFourierCont (fun η => MfiltPrepXArt K K' ν β M H J Kg ω ϖ ((η : ℂ) * I))
                  (WprepFull K K' ν β M H J Kg ω ϖ) ∧
                IsInvFourierCont (fun η => MfiltBurnX K K' ν β M ω ϖ ((η : ℂ) * I))
                  (Wburn K K' ν β M ω ϖ) ∧
                IsInvFourierCont (fun η => MfiltBurnXArt K K' ν β M ω ϖ ((η : ℂ) * I))
                  (WburnFull K K' ν β M ω ϖ) ∧
                -- Exact physical-field subtraction identities
                (∀ t : ℝ,
                  Wprep K K' ν β M H J Kg ω ϖ t =
                    Uprep K K' ν β H J Kg t - (kPrepRate K K' ν β M H J Kg ω ϖ t).smulRight (Fa K K' ν β) ∧
                  Wburn K K' ν β M ω ϖ t =
                    Uburn K K' ν β t - (kBurnRate K K' ν β M ω ϖ t).smulRight (Fa K K' ν β)) ∧
                -- All four no-loss moment bounds (`rawprep`, `rawburn`, `k`, `filtered`)
                ∀ q : ℕ,
                  Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖Uprep K K' ν β H J Kg t‖) volume ∧
                  Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖UprepFull K K' ν β H J Kg t‖) volume ∧
                  Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖Uburn K K' ν β t‖) volume ∧
                  Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖UburnFull K K' ν β t‖) volume ∧
                  Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖kPrepRate K K' ν β M H J Kg ω ϖ t‖) volume ∧
                  Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖kBurnRate K K' ν β M ω ϖ t‖) volume ∧
                  Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖Wprep K K' ν β M H J Kg ω ϖ t‖) volume ∧
                  Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖Wburn K K' ν β M ω ϖ t‖) volume ∧
                  Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖WprepFull K K' ν β M H J Kg ω ϖ t‖) volume ∧
                  Integrable (fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖WburnFull K K' ν β M ω ϖ t‖) volume ∧
                  -- (`ambientkernelv4:rawprep`)
                  ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖Uprep K K' ν β H J Kg t‖ ≤
                    C_mom q * N / (√P * a ^ q) ∧
                  ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖UprepFull K K' ν β H J Kg t‖ ≤
                    C_mom q * N / (√P * a ^ q) ∧
                  -- (`ambientkernelv4:rawburn`)
                  ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖Uburn K K' ν β t‖ ≤
                    C_mom q * N / a ^ q ∧
                  ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖UburnFull K K' ν β t‖ ≤
                    C_mom q * N / a ^ q ∧
                  -- (`ambientkernelv4:k`)
                  ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
                      (‖kPrepRate K K' ν β M H J Kg ω ϖ t‖ + ‖kBurnRate K K' ν β M ω ϖ t‖) ≤
                    C_mom q * N / (P * a ^ q) ∧
                  -- (`ambientkernelv4:filtered`)
                  ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
                      (‖Wprep K K' ν β M H J Kg ω ϖ t‖ + ‖Wburn K K' ν β M ω ϖ t‖) ≤
                    C_mom q * N / a ^ q ∧
                  ∫ t, |t| ^ q * Real.exp (c * a * |t|) *
                      (‖WprepFull K K' ν β M H J Kg ω ϖ t‖ + ‖WburnFull K K' ν β M ω ϖ t‖) ≤
                    C_mom q * N / a ^ q := by
  obtain ⟨C34, hC34, hdyad34⟩ := dyadic_three_quarter_canon
  obtain ⟨C12, hC12, hdyad12⟩ := dyadic_half_canon
  obtain ⟨ε_obs, hε_obs, hobs_all⟩ := family_ordinary_obs_package hF hM0 hω hωs hd₀
  obtain ⟨ε_fk, hε_fk, hfk_all⟩ := family_filtered_and_central_bounds hF hM0 hH6 hJ0 hKg0 hω hωs hd₀
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  refine ⟨min ε_obs ε_fk, lt_min hε_obs hε_fk, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨hν1, hν2, KN_o, DN_o, β_o, hKNo1, hobs_fam⟩ :=
    hobs_all hL1 (hL2.trans_le (add_le_add le_rfl (min_le_left _ _)))
  obtain ⟨_, _, b_fk, c_fk, KN_fk, DN_fk, β_fk, hcfk0, hcfk_lt, hbfk1024, hKNfk1, hfk_fam⟩ :=
    hfk_all hL1 (hL2.trans_le (add_le_add le_rfl (min_le_right _ _)))
  obtain ⟨KN_c, DN_c, β_c, hKNc1, hcm_fam⟩ :=
    family_central_modes_package hF hν1 hν2 hM0 hω hωs hd₀
  let KN0 : ℝ := max (max KN_o KN_fk) KN_c
  let DN0 : ℕ := max (max DN_o DN_fk) DN_c
  have hKN01 : 1 ≤ KN0 := hKNo1.trans ((le_max_left _ _).trans (le_max_left _ _))
  let KN : ℝ := KN0 ^ 3
  let DN : ℕ := 3 * DN0
  have hKN1 : 1 ≤ KN := one_le_pow₀ hKN01
  have hcfk1024 : c_fk < 1 / 1024 := hcfk_lt.trans hbfk1024
  refine ⟨c_fk, KN, DN, ambMomConst C34 C12 b_fk c_fk c₂, max (max β_o β_fk) β_c,
    hcfk0, hKN1, fun q => ambMomConst_pos hC34 hC12 hcfk_lt hcfk1024 hc₂ q, fun β hβ => ?_⟩
  obtain ⟨ha, hP0, ha1, hP1, h2aP, hU_open, hU_sub, hRQ_d, -, -, -,
    -, hFaX_bd, -, -, hRQ_lo, hRQ_hi, hburn_lo, hburn_hi, -, -⟩ :=
    hobs_fam β ((le_max_left _ _).trans ((le_max_left _ _).trans hβ))
  obtain ⟨_, _, _, _, _, -, -, -, -, -, -, hKprep_ifc, -, hKpin_ifc, -, hfk_mom⟩ :=
    hfk_fam β ((le_max_right _ _).trans ((le_max_left _ _).trans hβ))
  obtain ⟨_, _, _, _, _, _, _, _, hφ_dom, hPi_sum, _, _, _, _, hφX_bd, _, hψ_burn, hψ_emb, hpin_split⟩ :=
    hcm_fam β ((le_max_right _ _).trans hβ)
  let a := famA K K' ν β
  let P := famP K K' ν β
  let N0 := KN0 * (a + 1) ^ DN0
  let N := KN * (a + 1) ^ DN
  have ha0 : 0 < a := ha
  have hP0_let : 0 < P := hP0
  have ha1_pos : 1 ≤ a + 1 := by linarith
  have hN01 : 1 ≤ N0 := one_le_mul_of_one_le_of_one_le hKN01 (one_le_pow₀ ha1_pos)
  have hNo_le : KN_o * (a + 1) ^ DN_o ≤ N0 :=
    mul_le_mul ((le_max_left _ _).trans (le_max_left _ _))
      (pow_le_pow_right₀ ha1_pos ((le_max_left _ _).trans (le_max_left _ _))) (by positivity) (by positivity)
  have hNfk_le : KN_fk * (a + 1) ^ DN_fk ≤ N0 :=
    mul_le_mul ((le_max_right _ _).trans (le_max_left _ _))
      (pow_le_pow_right₀ ha1_pos ((le_max_right _ _).trans (le_max_left _ _))) (by positivity) (by positivity)
  have hNc_le : KN_c * (a + 1) ^ DN_c ≤ N0 :=
    mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ ha1_pos (le_max_right _ _)) (by positivity) (by positivity)
  have hN03_eq : N0 ^ 3 = N := by unfold N N0 KN DN; rw [mul_pow, ← pow_mul]; ring
  have hN0_le : N0 ≤ N := by rw [← hN03_eq]; exact le_self_pow₀ hN01 (by norm_num)
  have hN02_le : N0 ^ 2 ≤ N := by rw [← hN03_eq]; exact pow_le_pow_right₀ hN01 (by norm_num)
  have hFaX0 : ‖Fa K K' ν β‖ ≤ N0 * P := hFaX_bd.trans (mul_le_mul_of_nonneg_right hNo_le hP0.le)
  have hbc1024 : 0 < (1 / 1024 : ℝ) - c_fk := by linarith
  have hbc_fk : 0 < b_fk - c_fk := by linarith
  have hP_sqrt_inv : P ^ (-(1 / 2 : ℝ)) = 1 / √P := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hP0_let.le]; ring
  have hemb_norm : ‖embG K K' ν β H J Kg‖ ≤ 1 / √P := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    calc ‖embG K K' ν β H J Kg v‖ ≤ ‖v‖ / √P := BurnRows.norm_embX_le (a := a) hP0 v
      _ = (1 / √P) * ‖v‖ := by ring
  -- 1. Invert `MrawPrep` via `hdyad34` (`Uprep`)
  have hRQ_unif : ∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a →
      ‖RQ K K' ν β z‖ ≤ N0 * (a + |z.im|) ^ (-(3 : ℝ) / 4) := fun z hz => by
    have hR1 : 1 ≤ a + |z.im| := by linarith [abs_nonneg z.im]
    rcases le_or_gt (a + |z.im|) (7200 * P ^ 2) with hR | hR
    · exact (hRQ_lo z hz hR).trans (mul_le_mul_of_nonneg_right hNo_le (by positivity))
    · exact ((hRQ_hi z hz hR.le).trans (mul_le_mul_of_nonneg_right hNo_le (by positivity))).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)) (by positivity))
  have hMp_d : ∀ z ∈ {z : ℂ | |z.re| < a / 64},
      HasDerivAt (MrawPrep K K' ν β H J Kg) (-((RQ K K' ν β z).comp (MrawPrep K K' ν β H J Kg z))) z :=
    fun z hz => by
      have hcomp := ((ContinuousLinearMap.compL ℂ (GSpace a P H J Kg) (X2Space a) (X2Space a)).flip
        (embG K K' ν β H J Kg)).hasFDerivAt.comp_hasDerivAt z (hRQ_d z hz)
      refine hcomp.congr_deriv ?_; refine ContinuousLinearMap.ext fun x => ?_
      simp [MrawPrep, ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.mul_def]
  have hMp_diff : DifferentiableOn ℂ (MrawPrep K K' ν β H J Kg) {z : ℂ | |z.re| < a / 64} :=
    fun z hz => (hMp_d z hz).differentiableAt.differentiableWithinAt
  have hiter_Mp := Wave2.iteratedDeriv_comp_resolvent_left hU_open hRQ_d hMp_d
  have hMp_unif : ∀ j ≤ 2, ∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a →
      ‖iteratedDeriv j (MrawPrep K K' ν β H J Kg) z‖ ≤
        (2 * N0 ^ 3 / √P) * (a + |z.im|) ^ (-(3 * ((j : ℝ) + 1) / 4)) := by
    intro j hj z hz
    set R := a + |z.im|
    have hR0 : 0 < R := by unfold R; linarith [abs_nonneg z.im]
    rw [hiter_Mp j z (hU_sub z hz), norm_smul, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul, Complex.norm_natCast]
    have hpow : ‖RQ K K' ν β z ^ j‖ ≤ N0 ^ j * R ^ (-(3 : ℝ) / 4 * (j : ℝ)) := by
      have h1 := clm_opNorm_pow_le (RQ K K' ν β z) (hRQ_unif z hz) j
      rwa [mul_pow, ← Real.rpow_natCast (R ^ (-(3 : ℝ) / 4)) j, ← Real.rpow_mul hR0.le] at h1
    have hMp0 : ‖MrawPrep K K' ν β H J Kg z‖ ≤ (N0 / √P) * R ^ (-(3 : ℝ) / 4) := by
      calc ‖(RQ K K' ν β z).comp (embG K K' ν β H J Kg)‖
          ≤ ‖RQ K K' ν β z‖ * ‖embG K K' ν β H J Kg‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (N0 * R ^ (-(3 : ℝ) / 4)) * (1 / √P) := mul_le_mul (hRQ_unif z hz) hemb_norm (norm_nonneg _) (by positivity)
        _ = (N0 / √P) * R ^ (-(3 : ℝ) / 4) := by ring
    have hfac2 : (j.factorial : ℝ) ≤ 2 := by interval_cases j <;> norm_num
    have hN1 : N0 ^ j * N0 ≤ N0 ^ 3 := by rw [← pow_succ]; exact pow_le_pow_right₀ hN01 (by omega)
    have hRcomb : R ^ (-(3 : ℝ) / 4 * (j : ℝ)) * R ^ (-(3 : ℝ) / 4) = R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by
      rw [← Real.rpow_add hR0]; congr 1; ring
    calc (j.factorial : ℝ) * ‖(RQ K K' ν β z ^ j).comp (MrawPrep K K' ν β H J Kg z)‖
        ≤ (j.factorial : ℝ) * (‖RQ K K' ν β z ^ j‖ * ‖MrawPrep K K' ν β H J Kg z‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (by positivity)
      _ ≤ 2 * ((N0 ^ j * R ^ (-(3 : ℝ) / 4 * (j : ℝ))) * ((N0 / √P) * R ^ (-(3 : ℝ) / 4))) :=
          mul_le_mul hfac2 (mul_le_mul hpow hMp0 (norm_nonneg _) (by positivity)) (by positivity) (by norm_num)
      _ = (2 * (N0 ^ j * N0) / √P) * (R ^ (-(3 : ℝ) / 4 * (j : ℝ)) * R ^ (-(3 : ℝ) / 4)) := by ring
      _ ≤ (2 * N0 ^ 3 / √P) * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by
          rw [hRcomb]
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN1 (by norm_num)) (Real.sqrt_nonneg P))
            (by positivity)
  obtain ⟨hUp_ifc, -, hUp_mom⟩ := hdyad34 ha1 hcfk0 hcfk1024 (D := 2 * N0 ^ 3 / √P) (by positivity)
    hU_open hU_sub hMp_diff fun z hz => by
    refine ⟨?_, ?_, ?_⟩
    · have h0 := hMp_unif 0 (by norm_num) z hz
      rw [iteratedDeriv_zero] at h0
      exact h0.trans_eq (by congr 2; norm_num)
    · have h1 := hMp_unif 1 (by norm_num) z hz
      rw [iteratedDeriv_one] at h1
      exact h1.trans_eq (by congr 2; norm_num)
    · have h2 := hMp_unif 2 (by norm_num) z hz
      rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
      exact h2.trans_eq (by congr 2; norm_num)
  -- 2. Invert `MrawBurn` via `hdyad12` (`Uburn`)
  have hMb_d : ∀ z ∈ {z : ℂ | |z.re| < a / 64},
      HasDerivAt (MrawBurn K K' ν β) (-((RQ K K' ν β z).comp (MrawBurn K K' ν β z))) z :=
    fun z hz => by
      have hcomp := ((ContinuousLinearMap.compL ℂ (XSpace a) (X2Space a) (X2Space a)).flip
        (burnOp K K' ν β)).hasFDerivAt.comp_hasDerivAt z (hRQ_d z hz)
      refine hcomp.congr_deriv ?_; refine ContinuousLinearMap.ext fun x => ?_
      simp [MrawBurn, ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.mul_def]
  have hMb_diff : DifferentiableOn ℂ (MrawBurn K K' ν β) {z : ℂ | |z.re| < a / 64} :=
    fun z hz => (hMb_d z hz).differentiableAt.differentiableWithinAt
  have hiter_Mb := Wave2.iteratedDeriv_comp_resolvent_left hU_open hRQ_d hMb_d
  have hMb_0 : ∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a →
      ‖MrawBurn K K' ν β z‖ ≤ N0 * (a + |z.im|) ^ (-(1 : ℝ) / 2) := by
    intro z hz
    set R := a + |z.im|
    have hR0 : 0 < R := by unfold R; linarith [abs_nonneg z.im]
    rcases le_or_gt R (7200 * P ^ 2) with hR | hR
    · exact (hburn_lo z hz hR).trans (mul_le_mul_of_nonneg_right hNo_le (by positivity))
    · have hP_le : P ≤ R ^ ((1 : ℝ) / 2) := by
        have h1 : P ^ 2 ≤ R := by linarith
        have h2 := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_sq hP0.le, Real.sqrt_eq_rpow] at h2
      have hRexp : R ^ ((1 : ℝ) / 2) * R ^ (-(1 : ℝ)) = R ^ (-(1 : ℝ) / 2) := by
        rw [← Real.rpow_add hR0]; congr 1; norm_num
      calc ‖MrawBurn K K' ν β z‖ ≤ N0 * P * R ^ (-(1 : ℝ)) :=
            (hburn_hi z hz hR.le).trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hNo_le hP0.le) (by positivity))
        _ ≤ N0 * R ^ ((1 : ℝ) / 2) * R ^ (-(1 : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP_le (by positivity)) (by positivity)
        _ = N0 * (R ^ ((1 : ℝ) / 2) * R ^ (-(1 : ℝ))) := by ring
        _ = N0 * R ^ (-(1 : ℝ) / 2) := by rw [hRexp]
  have hMb_unif : ∀ j ≤ 2, ∀ z : ℂ, |z.re| ≤ (1 / 1024 : ℝ) * a →
      ‖iteratedDeriv j (MrawBurn K K' ν β) z‖ ≤
        (2 * N0 ^ 3) * (a + |z.im|) ^ (-(1 : ℝ) / 2 - (3 : ℝ) / 4 * (j : ℝ)) := by
    intro j hj z hz
    set R := a + |z.im|
    have hR0 : 0 < R := by unfold R; linarith [abs_nonneg z.im]
    rw [hiter_Mb j z (hU_sub z hz), norm_smul, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul, Complex.norm_natCast]
    have hpow : ‖RQ K K' ν β z ^ j‖ ≤ N0 ^ j * R ^ (-(3 : ℝ) / 4 * (j : ℝ)) := by
      have h1 := clm_opNorm_pow_le (RQ K K' ν β z) (hRQ_unif z hz) j
      rwa [mul_pow, ← Real.rpow_natCast (R ^ (-(3 : ℝ) / 4)) j, ← Real.rpow_mul hR0.le] at h1
    have hfac2 : (j.factorial : ℝ) ≤ 2 := by interval_cases j <;> norm_num
    have hN1 : N0 ^ j * N0 ≤ N0 ^ 3 := by rw [← pow_succ]; exact pow_le_pow_right₀ hN01 (by omega)
    have hRcomb : R ^ (-(3 : ℝ) / 4 * (j : ℝ)) * R ^ (-(1 : ℝ) / 2) =
        R ^ (-(1 : ℝ) / 2 - (3 : ℝ) / 4 * (j : ℝ)) := by
      rw [← Real.rpow_add hR0]; congr 1; ring
    calc (j.factorial : ℝ) * ‖(RQ K K' ν β z ^ j).comp (MrawBurn K K' ν β z)‖
        ≤ (j.factorial : ℝ) * (‖RQ K K' ν β z ^ j‖ * ‖MrawBurn K K' ν β z‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (by positivity)
      _ ≤ 2 * ((N0 ^ j * R ^ (-(3 : ℝ) / 4 * (j : ℝ))) * (N0 * R ^ (-(1 : ℝ) / 2))) :=
          mul_le_mul hfac2 (mul_le_mul hpow (hMb_0 z hz) (norm_nonneg _) (by positivity)) (by positivity) (by norm_num)
      _ = (2 * (N0 ^ j * N0)) * (R ^ (-(3 : ℝ) / 4 * (j : ℝ)) * R ^ (-(1 : ℝ) / 2)) := by ring
      _ ≤ (2 * N0 ^ 3) * R ^ (-(1 : ℝ) / 2 - (3 : ℝ) / 4 * (j : ℝ)) := by
          rw [hRcomb]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN1 (by norm_num)) (by positivity)
  obtain ⟨hUb_ifc, -, hUb_mom⟩ := hdyad12 ha1 hcfk0 hcfk1024 (D := 2 * N0 ^ 3) (by positivity)
    hU_open hU_sub hMb_diff fun z hz => by
    refine ⟨?_, ?_, ?_⟩
    · have h0 := hMb_unif 0 (by norm_num) z hz
      rw [iteratedDeriv_zero] at h0
      exact h0.trans_eq (by congr 2; norm_num)
    · have h1 := hMb_unif 1 (by norm_num) z hz
      rw [iteratedDeriv_one] at h1
      exact h1.trans_eq (by congr 2; norm_num)
    · have h2 := hMb_unif 2 (by norm_num) z hz
      rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
      exact h2.trans_eq (by congr 2; norm_num)
  -- 3. Extract rate-`P` prepared scalar kernel `kPrepP = (fst ∘ snd) ∘ Kprep`
  let L_k : (GSpace a P H J Kg →L[ℂ] YSpace a P M) →L[ℂ] (GSpace a P H J Kg →L[ℂ] ℂ) :=
    ContinuousLinearMap.compL ℂ (GSpace a P H J Kg) (YSpace a P M) ℂ
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ (Y0Space a P M) (ℂ × ℂ)))
  have hLk_norm : ‖L_k‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => ?_
    rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v => ?_
    exact ((norm_fst_le _).trans (norm_snd_le (T v))).trans (T.le_opNorm v)
  let kPrepP : ℝ → GSpace a P H J Kg →L[ℂ] ℂ := fun t => L_k (Kprep K K' ν β M H J Kg ω t)
  have hkPrepP_ifc : IsInvFourierCont
      (fun η => (kM K K' ν β M ω P ((η : ℂ) * I)).comp (embG K K' ν β H J Kg)) kPrepP := by
    have h1 := isInvFourierCont_comp_clm L_k hKprep_ifc
    have hMeq : (fun η : ℝ => L_k (Mprep K K' ν β M H J Kg ω P ((η : ℂ) * I))) =
        fun η : ℝ => (kM K K' ν β M ω P ((η : ℂ) * I)).comp (embG K K' ν β H J Kg) := by
      funext η; exact ContinuousLinearMap.ext fun v => rfl
    rwa [hMeq] at h1
  have hkPrepP_mom : ∀ q : ℕ,
      Integrable (fun t => |t| ^ q * Real.exp (c_fk * a * |t|) * ‖kPrepP t‖) volume ∧
      ∫ t, |t| ^ q * Real.exp (c_fk * a * |t|) * ‖kPrepP t‖ ≤
        N0 * (q.factorial : ℝ) / (b_fk - c_fk) ^ q / (P * a ^ q) := fun q => by
    have h1 := moment_comp_clm_le L_k hLk_norm (hfk_mom q).1 (hfk_mom q).2.1 hKprep_ifc.1.aestronglyMeasurable
    refine ⟨h1.1, h1.2.trans ?_⟩
    rw [one_mul]
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hNfk_le (Nat.cast_nonneg _)) (by positivity))
      (by positivity)
  have hKpin_mom' : ∀ q : ℕ,
      Integrable (fun t => |t| ^ q * Real.exp (c_fk * a * |t|) * ‖Kpin K K' ν β M ω t‖) volume ∧
      ∫ t, |t| ^ q * Real.exp (c_fk * a * |t|) * ‖Kpin K K' ν β M ω t‖ ≤
        N0 * (q.factorial : ℝ) / (b_fk - c_fk) ^ q / (P * a ^ q) := fun q =>
    ⟨(hfk_mom q).2.2.2.2.1, (hfk_mom q).2.2.2.2.2.trans
      (div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hNfk_le (Nat.cast_nonneg _)) (by positivity))
        (by positivity))⟩
  -- Central mode data for `UprepFull, UburnFull, WprepFull, WburnFull`
  let φX : Fin 2 → X2Space a :=
    ![(Canon.phiS K K' ν β hν1 hν2.le ha).1, (Canon.phiA K K' ν β hν1 hν2.le ha).1]
  let ψ : Fin 2 → X2Space a →L[ℂ] ℂ :=
    ![Canon.psiS K K' ν β hν1 hν2.le ha, Canon.psiA K K' ν β hν1 hν2.le ha]
  let φY : Fin 2 → Y0Space a P M := fun i => toY0 (M := M) ha (prof K K' ν β) hP0 (φX i) (hφ_dom i)
  let cc : Fin 2 → ℂ := fun i => pinY0 K K' ν β M ω (φY i)
  have hPiY0 := PiCenY0_eq_sum_modes (M := M) ha hP0 φX ψ hφ_dom hPi_sum
  refine ⟨ha, hP0, ha1, hP1, h2aP, fun ϖ hϖa hϖ1 hϖ2 => ?_⟩
  have hϖ0 : 0 < ϖ := by linarith
  have hϖ_sub0 : 0 < ϖ - a := by linarith
  have hϖ_over : ϖ / (ϖ - a) ≤ 2 := by rw [div_le_iff₀ hϖ_sub0]; linarith
  have hca0 : 0 ≤ c_fk * a := by positivity
  have hca_ϖ : c_fk * a ≤ ϖ / 2 := by nlinarith
  -- 4. Identify `kPrepRate` via rate-change identity from `kPrepP`, and `kBurnRate` via `causalExpConv ϖ Kpin`
  let kPrep_cand : ℝ → GSpace a P H J Kg →L[ℂ] ℂ := fun t =>
    ((ϖ / P : ℝ) : ℂ) • kPrepP t +
      ((1 - ϖ / P : ℝ) : ℂ) • (if t = 0 then 0 else Wave2.causalExpConv ϖ kPrepP t)
  have hkPrep_cand_ifc : IsInvFourierCont
      (fun η => (kM K K' ν β M ω ϖ ((η : ℂ) * I)).comp (embG K K' ν β H J Kg)) kPrep_cand := by
    have hconv := isInvFourierCont_causalExpConv hϖ0 hkPrepP_ifc
    have hsum := isInvFourierCont_add
      (isInvFourierCont_smul ((ϖ / P : ℝ) : ℂ) hkPrepP_ifc)
      (isInvFourierCont_smul ((1 - ϖ / P : ℝ) : ℂ) hconv)
    have hMeq : (fun η : ℝ =>
        ((ϖ / P : ℝ) : ℂ) • ((kM K K' ν β M ω P ((η : ℂ) * I)).comp (embG K K' ν β H J Kg)) +
        ((1 - ϖ / P : ℝ) : ℂ) • (((ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ))) •
          ((kM K K' ν β M ω P ((η : ℂ) * I)).comp (embG K K' ν β H J Kg)))) =
        fun η : ℝ => (kM K K' ν β M ω ϖ ((η : ℂ) * I)).comp (embG K K' ν β H J Kg) := by
      funext η
      set z : ℂ := (η : ℂ) * I
      have hzP : z + (P : ℂ) ≠ 0 := fun h0 => by
        have := congrArg Complex.re h0; simp [z] at this; linarith
      have hzϖ : z + (ϖ : ℂ) ≠ 0 := fun h0 => by
        have := congrArg Complex.re h0; simp [z] at this; linarith
      have hrc := rate_change_identity (Complex.ofReal_ne_zero.mpr hP0.ne') hzP hzϖ
      refine ContinuousLinearMap.ext fun v => ?_
      simp only [kM, add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
      push_cast
      linear_combination (pinM K K' ν β M ω z (embG K K' ν β H J Kg v)) * hrc.symm
    rwa [hMeq] at hsum
  have hkPrep_eq : kPrepRate K K' ν β M H J Kg ω ϖ = kPrep_cand :=
    invFourierCont_eq_of_spec hkPrep_cand_ifc
  have hkPrep_ifc : IsInvFourierCont
      (fun η => (kM K K' ν β M ω ϖ ((η : ℂ) * I)).comp (embG K K' ν β H J Kg))
      (kPrepRate K K' ν β M H J Kg ω ϖ) := by rw [hkPrep_eq]; exact hkPrep_cand_ifc
  let kBurn_cand : ℝ → XSpace a →L[ℂ] ℂ := fun t =>
    if t = 0 then 0 else Wave2.causalExpConv ϖ (Kpin K K' ν β M ω) t
  have hkBurn_cand_ifc : IsInvFourierCont
      (fun η => (kM K K' ν β M ω ϖ ((η : ℂ) * I)).comp (burnOp K K' ν β)) kBurn_cand := by
    have h1 := isInvFourierCont_causalExpConv hϖ0 hKpin_ifc
    have hMeq : (fun η : ℝ => ((ϖ : ℂ) / ((η : ℂ) * I + (ϖ : ℂ))) • Mpin K K' ν β M ω ((η : ℂ) * I)) =
        fun η : ℝ => (kM K K' ν β M ω ϖ ((η : ℂ) * I)).comp (burnOp K K' ν β) := by
      funext η; exact ContinuousLinearMap.ext fun u => by simp [kM, Mpin]
    rwa [hMeq] at h1
  have hkBurn_eq : kBurnRate K K' ν β M ω ϖ = kBurn_cand :=
    invFourierCont_eq_of_spec hkBurn_cand_ifc
  have hkBurn_ifc : IsInvFourierCont
      (fun η => (kM K K' ν β M ω ϖ ((η : ℂ) * I)).comp (burnOp K K' ν β))
      (kBurnRate K K' ν β M ω ϖ) := by rw [hkBurn_eq]; exact hkBurn_cand_ifc
  -- 5. Identify `Wprep = Uprep - kPrepRate • Fa` and `Wburn = Uburn - kBurnRate • Fa`
  have hWprep_cand : IsInvFourierCont (fun η => MfiltPrepX K K' ν β M H J Kg ω ϖ ((η : ℂ) * I))
      (fun t => Uprep K K' ν β H J Kg t - (kPrepRate K K' ν β M H J Kg ω ϖ t).smulRight (Fa K K' ν β)) := by
    have h1 := isInvFourierCont_sub hUp_ifc (isInvFourierCont_smulRight (Fa K K' ν β) hkPrep_ifc)
    have hMeq : (fun η : ℝ => MrawPrep K K' ν β H J Kg ((η : ℂ) * I) -
        ((kM K K' ν β M ω ϖ ((η : ℂ) * I)).comp (embG K K' ν β H J Kg)).smulRight (Fa K K' ν β)) =
        fun η : ℝ => MfiltPrepX K K' ν β M H J Kg ω ϖ ((η : ℂ) * I) := by
      funext η; exact ContinuousLinearMap.ext fun v => by simp [MfiltPrepX, WMX, MrawPrep]
    rwa [hMeq] at h1
  have hWprep_eq : Wprep K K' ν β M H J Kg ω ϖ =
      fun t => Uprep K K' ν β H J Kg t - (kPrepRate K K' ν β M H J Kg ω ϖ t).smulRight (Fa K K' ν β) :=
    invFourierCont_eq_of_spec hWprep_cand
  have hWprep_ifc : IsInvFourierCont (fun η => MfiltPrepX K K' ν β M H J Kg ω ϖ ((η : ℂ) * I))
      (Wprep K K' ν β M H J Kg ω ϖ) := by rw [hWprep_eq]; exact hWprep_cand
  have hWburn_cand : IsInvFourierCont (fun η => MfiltBurnX K K' ν β M ω ϖ ((η : ℂ) * I))
      (fun t => Uburn K K' ν β t - (kBurnRate K K' ν β M ω ϖ t).smulRight (Fa K K' ν β)) := by
    have h1 := isInvFourierCont_sub hUb_ifc (isInvFourierCont_smulRight (Fa K K' ν β) hkBurn_ifc)
    have hMeq : (fun η : ℝ => MrawBurn K K' ν β ((η : ℂ) * I) -
        ((kM K K' ν β M ω ϖ ((η : ℂ) * I)).comp (burnOp K K' ν β)).smulRight (Fa K K' ν β)) =
        fun η : ℝ => MfiltBurnX K K' ν β M ω ϖ ((η : ℂ) * I) := by
      funext η; exact ContinuousLinearMap.ext fun u => by simp [MfiltBurnX, WMX, MrawBurn]
    rwa [hMeq] at h1
  have hWburn_eq : Wburn K K' ν β M ω ϖ =
      fun t => Uburn K K' ν β t - (kBurnRate K K' ν β M ω ϖ t).smulRight (Fa K K' ν β) :=
    invFourierCont_eq_of_spec hWburn_cand
  have hWburn_ifc : IsInvFourierCont (fun η => MfiltBurnX K K' ν β M ω ϖ ((η : ℂ) * I))
      (Wburn K K' ν β M ω ϖ) := by rw [hWburn_eq]; exact hWburn_cand
  -- 6. Identify the four full artificial kernels `UprepFull, UburnFull, WprepFull, WburnFull`
  let r_wa : ℂ := (ϖ : ℂ) / ((ϖ : ℂ) - (a : ℂ))
  let VG_raw : GSpace a P H J Kg →L[ℂ] X2Space a :=
    ∑ i : Fin 2, ((ψ i).comp (embG K K' ν β H J Kg)).smulRight (φX i)
  let VB_raw : XSpace a →L[ℂ] X2Space a :=
    ∑ i : Fin 2, ((ψ i).comp (burnOp K K' ν β)).smulRight (φX i)
  let VG_fil : GSpace a P H J Kg →L[ℂ] X2Space a :=
    ∑ i : Fin 2, (r_wa * cc i) • ((ψ i).comp (embG K K' ν β H J Kg)).smulRight (Fa K K' ν β)
  let VB_fil : XSpace a →L[ℂ] X2Space a :=
    ∑ i : Fin 2, (r_wa * cc i) • ((ψ i).comp (burnOp K K' ν β)).smulRight (Fa K K' ν β)
  have hUprepFull_eq_M : (fun η : ℝ => MrawPrepArt K K' ν β H J Kg ((η : ℂ) * I)) =
      fun η : ℝ => MrawPrep K K' ν β H J Kg ((η : ℂ) * I) + (((η : ℂ) * I + (a : ℂ))⁻¹ • VG_raw) := by
    funext η; refine ContinuousLinearMap.ext fun v => ?_
    simp only [MrawPrepArt, MrawPrep, Rart, VG_raw, ContinuousLinearMap.comp_apply, add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply, hPi_sum, Fin.sum_univ_two, smul_add]
    rfl
  have hUburnFull_eq_M : (fun η : ℝ => MrawBurnArt K K' ν β ((η : ℂ) * I)) =
      fun η : ℝ => MrawBurn K K' ν β ((η : ℂ) * I) + (((η : ℂ) * I + (a : ℂ))⁻¹ • VB_raw) := by
    funext η; refine ContinuousLinearMap.ext fun u => ?_
    simp only [MrawBurnArt, MrawBurn, Rart, VB_raw, ContinuousLinearMap.comp_apply, add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply, hPi_sum, Fin.sum_univ_two, smul_add]
    rfl
  have hWprepFull_eq_M : (fun η : ℝ => MfiltPrepXArt K K' ν β M H J Kg ω ϖ ((η : ℂ) * I)) =
      fun η : ℝ => MfiltPrepX K K' ν β M H J Kg ω ϖ ((η : ℂ) * I) +
        ((((η : ℂ) * I + (a : ℂ))⁻¹ • (VG_raw - VG_fil)) + (((η : ℂ) * I + (ϖ : ℂ))⁻¹ • VG_fil)) := by
    funext η
    set z : ℂ := (η : ℂ) * I
    have hza : z + (a : ℂ) ≠ 0 := fun h0 => by
      have := congrArg Complex.re h0; simp [z] at this; linarith
    have hzϖ : z + (ϖ : ℂ) ≠ 0 := fun h0 => by
      have := congrArg Complex.re h0; simp [z] at this; linarith
    have hϖaC : (ϖ : ℂ) - (a : ℂ) ≠ 0 := by
      have : ((ϖ - a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hϖ_sub0.ne'
      simpa using this
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [MfiltPrepXArt, MfiltPrepX, WMXArt, WMX, Rart, kMArt, kM, pinMArt, pinM, UobsArt,
      ContinuousLinearMap.comp_apply, sub_apply, add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply, hPi_sum, hPiY0,
      map_add, map_smul, smul_eq_mul, smul_smul, VG_raw, VG_fil,
      r_wa, Fin.sum_univ_two]
    exact central_filter_split_X2 hza hzϖ hϖaC (RQ K K' ν β z (embG K K' ν β H J Kg v))
      (Fa K K' ν β) (φX 0) (φX 1) (pinY0 K K' ν β M ω (Uobs K K' ν β M z (embG K K' ν β H J Kg v)))
      (cc 0) (cc 1) (ψ 0 (embG K K' ν β H J Kg v)) (ψ 1 (embG K K' ν β H J Kg v))
  have hWburnFull_eq_M : (fun η : ℝ => MfiltBurnXArt K K' ν β M ω ϖ ((η : ℂ) * I)) =
      fun η : ℝ => MfiltBurnX K K' ν β M ω ϖ ((η : ℂ) * I) +
        ((((η : ℂ) * I + (a : ℂ))⁻¹ • (VB_raw - VB_fil)) + (((η : ℂ) * I + (ϖ : ℂ))⁻¹ • VB_fil)) := by
    funext η
    set z : ℂ := (η : ℂ) * I
    have hza : z + (a : ℂ) ≠ 0 := fun h0 => by
      have := congrArg Complex.re h0; simp [z] at this; linarith
    have hzϖ : z + (ϖ : ℂ) ≠ 0 := fun h0 => by
      have := congrArg Complex.re h0; simp [z] at this; linarith
    have hϖaC : (ϖ : ℂ) - (a : ℂ) ≠ 0 := by
      have : ((ϖ - a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hϖ_sub0.ne'
      simpa using this
    refine ContinuousLinearMap.ext fun u => ?_
    simp only [MfiltBurnXArt, MfiltBurnX, WMXArt, WMX, Rart, kMArt, kM, pinMArt, pinM, UobsArt,
      ContinuousLinearMap.comp_apply, sub_apply, add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply, hPi_sum, hPiY0,
      map_add, map_smul, smul_eq_mul, smul_smul, VB_raw, VB_fil,
      r_wa, Fin.sum_univ_two]
    exact central_filter_split_X2 hza hzϖ hϖaC (RQ K K' ν β z (burnOp K K' ν β u))
      (Fa K K' ν β) (φX 0) (φX 1) (pinY0 K K' ν β M ω (Uobs K K' ν β M z (burnOp K K' ν β u)))
      (cc 0) (cc 1) (ψ 0 (burnOp K K' ν β u)) (ψ 1 (burnOp K K' ν β u))
  have hUpFull_cand : IsInvFourierCont (fun η => MrawPrepArt K K' ν β H J Kg ((η : ℂ) * I))
      (fun t => Uprep K K' ν β H J Kg t + causalExpKernel a VG_raw t) := by
    rw [hUprepFull_eq_M]
    exact isInvFourierCont_add hUp_ifc (isInvFourierCont_causalExpKernel ha0 VG_raw)
  have hUpFull_eq : UprepFull K K' ν β H J Kg =
      fun t => Uprep K K' ν β H J Kg t + causalExpKernel a VG_raw t :=
    invFourierCont_eq_of_spec hUpFull_cand
  have hUpFull_ifc : IsInvFourierCont (fun η => MrawPrepArt K K' ν β H J Kg ((η : ℂ) * I))
      (UprepFull K K' ν β H J Kg) := by rw [hUpFull_eq]; exact hUpFull_cand
  have hUbFull_cand : IsInvFourierCont (fun η => MrawBurnArt K K' ν β ((η : ℂ) * I))
      (fun t => Uburn K K' ν β t + causalExpKernel a VB_raw t) := by
    rw [hUburnFull_eq_M]
    exact isInvFourierCont_add hUb_ifc (isInvFourierCont_causalExpKernel ha0 VB_raw)
  have hUbFull_eq : UburnFull K K' ν β =
      fun t => Uburn K K' ν β t + causalExpKernel a VB_raw t :=
    invFourierCont_eq_of_spec hUbFull_cand
  have hUbFull_ifc : IsInvFourierCont (fun η => MrawBurnArt K K' ν β ((η : ℂ) * I))
      (UburnFull K K' ν β) := by rw [hUbFull_eq]; exact hUbFull_cand
  have hWpFull_cand : IsInvFourierCont (fun η => MfiltPrepXArt K K' ν β M H J Kg ω ϖ ((η : ℂ) * I))
      (fun t => Wprep K K' ν β M H J Kg ω ϖ t +
        (causalExpKernel a (VG_raw - VG_fil) t + causalExpKernel ϖ VG_fil t)) := by
    rw [hWprepFull_eq_M]
    exact isInvFourierCont_add hWprep_ifc
      (isInvFourierCont_add (isInvFourierCont_causalExpKernel ha0 (VG_raw - VG_fil))
        (isInvFourierCont_causalExpKernel hϖ0 VG_fil))
  have hWpFull_eq : WprepFull K K' ν β M H J Kg ω ϖ =
      fun t => Wprep K K' ν β M H J Kg ω ϖ t +
        (causalExpKernel a (VG_raw - VG_fil) t + causalExpKernel ϖ VG_fil t) :=
    invFourierCont_eq_of_spec hWpFull_cand
  have hWpFull_ifc : IsInvFourierCont (fun η => MfiltPrepXArt K K' ν β M H J Kg ω ϖ ((η : ℂ) * I))
      (WprepFull K K' ν β M H J Kg ω ϖ) := by rw [hWpFull_eq]; exact hWpFull_cand
  have hWbFull_cand : IsInvFourierCont (fun η => MfiltBurnXArt K K' ν β M ω ϖ ((η : ℂ) * I))
      (fun t => Wburn K K' ν β M ω ϖ t +
        (causalExpKernel a (VB_raw - VB_fil) t + causalExpKernel ϖ VB_fil t)) := by
    rw [hWburnFull_eq_M]
    exact isInvFourierCont_add hWburn_ifc
      (isInvFourierCont_add (isInvFourierCont_causalExpKernel ha0 (VB_raw - VB_fil))
        (isInvFourierCont_causalExpKernel hϖ0 VB_fil))
  have hWbFull_eq : WburnFull K K' ν β M ω ϖ =
      fun t => Wburn K K' ν β M ω ϖ t +
        (causalExpKernel a (VB_raw - VB_fil) t + causalExpKernel ϖ VB_fil t) :=
    invFourierCont_eq_of_spec hWbFull_cand
  have hWbFull_ifc : IsInvFourierCont (fun η => MfiltBurnXArt K K' ν β M ω ϖ ((η : ℂ) * I))
      (WburnFull K K' ν β M ω ϖ) := by rw [hWbFull_eq]; exact hWbFull_cand
  -- Norm bounds on `VG_raw, VB_raw, VG_fil, VB_fil`
  have hrwa_norm : ‖r_wa‖ ≤ 2 := by
    have h1 : ‖r_wa‖ = ϖ / (ϖ - a) := by
      unfold r_wa
      rw [show (ϖ : ℂ) - (a : ℂ) = ((ϖ - a : ℝ) : ℂ) by push_cast; rfl, norm_div,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hϖ0.le, Real.norm_of_nonneg hϖ_sub0.le]
    rw [h1]; exact hϖ_over
  have hVG_raw_norm : ‖VG_raw‖ ≤ 2 * N0 ^ 2 / √P := by
    refine (norm_sum_le _ _).trans ?_
    rw [Fin.sum_univ_two]
    have hbi : ∀ i : Fin 2, ‖((ψ i).comp (embG K K' ν β H J Kg)).smulRight (φX i)‖ ≤ N0 ^ 2 / √P := fun i => by
      refine (opNorm_smulRight_le _ _).trans ?_
      have h1 : ‖(ψ i).comp (embG K K' ν β H J Kg)‖ ≤ N0 / √P := by
        have := (hψ_emb H J Kg i).trans (mul_le_mul_of_nonneg_right hNc_le (by positivity))
        rwa [hP_sqrt_inv, mul_one_div] at this
      calc ‖(ψ i).comp (embG K K' ν β H J Kg)‖ * ‖φX i‖
          ≤ (N0 / √P) * N0 := mul_le_mul h1 ((hφX_bd i).trans hNc_le) (norm_nonneg _) (by positivity)
        _ = N0 ^ 2 / √P := by ring
    exact (add_le_add (hbi 0) (hbi 1)).trans_eq (by ring)
  have hVB_raw_norm : ‖VB_raw‖ ≤ 2 * N0 ^ 2 / P := by
    refine (norm_sum_le _ _).trans ?_
    rw [Fin.sum_univ_two]
    have hbi : ∀ i : Fin 2, ‖((ψ i).comp (burnOp K K' ν β)).smulRight (φX i)‖ ≤ N0 ^ 2 / P := fun i => by
      refine (opNorm_smulRight_le _ _).trans ?_
      have h1 : ‖(ψ i).comp (burnOp K K' ν β)‖ ≤ N0 / P :=
        (hψ_burn i).trans (div_le_div_of_nonneg_right hNc_le hP0.le)
      calc ‖(ψ i).comp (burnOp K K' ν β)‖ * ‖φX i‖
          ≤ (N0 / P) * N0 := mul_le_mul h1 ((hφX_bd i).trans hNc_le) (norm_nonneg _) (by positivity)
        _ = N0 ^ 2 / P := by ring
    exact (add_le_add (hbi 0) (hbi 1)).trans_eq (by ring)
  have hVG_fil_norm : ‖VG_fil‖ ≤ 4 * N0 ^ 3 / √P := by
    refine (norm_sum_le _ _).trans ?_
    rw [Fin.sum_univ_two]
    have hbi : ∀ i : Fin 2, ‖(r_wa * cc i) • ((ψ i).comp (embG K K' ν β H J Kg)).smulRight (Fa K K' ν β)‖ ≤
        2 * N0 ^ 3 / √P := fun i => by
      rw [norm_smul, norm_mul]
      have h1 : ‖(ψ i).comp (embG K K' ν β H J Kg)‖ ≤ N0 / √P := by
        have := (hψ_emb H J Kg i).trans (mul_le_mul_of_nonneg_right hNc_le (by positivity))
        rwa [hP_sqrt_inv, mul_one_div] at this
      have hsr : ‖((ψ i).comp (embG K K' ν β H J Kg)).smulRight (Fa K K' ν β)‖ ≤ N0 ^ 2 * P / √P :=
        (opNorm_smulRight_le _ _).trans
          ((mul_le_mul h1 hFaX0 (norm_nonneg _) (by positivity)).trans_eq (by ring))
      have hci : ‖cc i‖ ≤ N0 / P := (hpin_split i (hφ_dom i)).1.trans (div_le_div_of_nonneg_right hNc_le hP0.le)
      calc ‖r_wa‖ * ‖cc i‖ * ‖((ψ i).comp (embG K K' ν β H J Kg)).smulRight (Fa K K' ν β)‖
          ≤ (2 * (N0 / P)) * (N0 ^ 2 * P / √P) :=
            mul_le_mul (mul_le_mul hrwa_norm hci (norm_nonneg _) (by norm_num)) hsr (norm_nonneg _) (by positivity)
        _ = 2 * N0 ^ 3 / √P := by field_simp [hP0_let.ne', (Real.sqrt_pos.mpr hP0_let).ne']
    exact (add_le_add (hbi 0) (hbi 1)).trans_eq (by ring)
  have hVB_fil_norm : ‖VB_fil‖ ≤ 4 * N0 ^ 3 / P := by
    refine (norm_sum_le _ _).trans ?_
    rw [Fin.sum_univ_two]
    have hbi : ∀ i : Fin 2, ‖(r_wa * cc i) • ((ψ i).comp (burnOp K K' ν β)).smulRight (Fa K K' ν β)‖ ≤
        2 * N0 ^ 3 / P := fun i => by
      rw [norm_smul, norm_mul]
      have h1 : ‖(ψ i).comp (burnOp K K' ν β)‖ ≤ N0 / P :=
        (hψ_burn i).trans (div_le_div_of_nonneg_right hNc_le hP0.le)
      have hsr : ‖((ψ i).comp (burnOp K K' ν β)).smulRight (Fa K K' ν β)‖ ≤ N0 ^ 2 :=
        (opNorm_smulRight_le _ _).trans
          ((mul_le_mul h1 hFaX0 (norm_nonneg _) (by positivity)).trans_eq (by field_simp [hP0_let.ne']))
      have hci : ‖cc i‖ ≤ N0 / P := (hpin_split i (hφ_dom i)).1.trans (div_le_div_of_nonneg_right hNc_le hP0.le)
      calc ‖r_wa‖ * ‖cc i‖ * ‖((ψ i).comp (burnOp K K' ν β)).smulRight (Fa K K' ν β)‖
          ≤ (2 * (N0 / P)) * N0 ^ 2 :=
            mul_le_mul (mul_le_mul hrwa_norm hci (norm_nonneg _) (by norm_num)) hsr (norm_nonneg _) (by positivity)
        _ = 2 * N0 ^ 3 / P := by ring
    exact (add_le_add (hbi 0) (hbi 1)).trans_eq (by ring)
  -- 7. Assemble all 10 `IsInvFourierCont`, subtraction identities, and all 4 moment bounds
  refine ⟨hUp_ifc, hUpFull_ifc, hUb_ifc, hUbFull_ifc, hkPrep_ifc, hkBurn_ifc,
    hWprep_ifc, hWpFull_ifc, hWburn_ifc, hWbFull_ifc,
    fun t => ⟨congrFun hWprep_eq t, congrFun hWburn_eq t⟩, fun q => ?_⟩
  -- Scalar filter moments (`kPrepRate` and `kBurnRate`)
  have h1_le_bfk : (1 : ℝ) ≤ (b_fk - c_fk)⁻¹ := by
    have hlt : b_fk - c_fk ≤ 1 := by linarith
    exact one_le_inv₀ hbc_fk |>.mpr hlt
  have h2ϖ_le : (2 / ϖ) ^ q ≤ 1 / a ^ q := by
    have h1 : 2 / ϖ ≤ 1 / a := by
      rw [div_le_div_iff₀ hϖ0 ha0]; linarith
    calc (2 / ϖ) ^ q ≤ (1 / a) ^ q := pow_le_pow_left₀ (by positivity) h1 q
      _ = 1 / a ^ q := by rw [one_div, inv_pow, one_div]
  have hconv_P := Wave2.causal_exp_conv_moments (a := a) (c := c_fk) (q := q)
    (M₀ := N0 / P) (Mq := N0 * (q.factorial : ℝ) / (b_fk - c_fk) ^ q / (P * a ^ q))
    hϖ0 hca0 hca_ϖ hkPrepP_ifc.1.aestronglyMeasurable
    (by simpa using (hkPrepP_mom 0).1) (hkPrepP_mom q).1
    (by simpa using (hkPrepP_mom 0).2) (hkPrepP_mom q).2
  have hconv_B := Wave2.causal_exp_conv_moments (a := a) (c := c_fk) (q := q)
    (M₀ := N0 / P) (Mq := N0 * (q.factorial : ℝ) / (b_fk - c_fk) ^ q / (P * a ^ q))
    hϖ0 hca0 hca_ϖ hKpin_ifc.1.aestronglyMeasurable
    (by simpa using (hKpin_mom' 0).1) (hKpin_mom' q).1
    (by simpa using (hKpin_mom' 0).2) (hKpin_mom' q).2
  have hconv_bd : (2 : ℝ) ^ (q + 1) * (N0 * (q.factorial : ℝ) / (b_fk - c_fk) ^ q / (P * a ^ q) +
      (2 / ϖ) ^ q * (q.factorial : ℝ) * (N0 / P)) ≤
      (2 : ℝ) ^ (q + 2) * (q.factorial : ℝ) / (b_fk - c_fk) ^ q * N0 / (P * a ^ q) := by
    have hterm2 : (2 / ϖ) ^ q * (q.factorial : ℝ) * (N0 / P) ≤
        N0 * (q.factorial : ℝ) / (b_fk - c_fk) ^ q / (P * a ^ q) := by
      have h1 : (1 : ℝ) ≤ 1 / (b_fk - c_fk) ^ q := by
        rw [one_div, ← inv_pow]; exact one_le_pow₀ h1_le_bfk
      calc (2 / ϖ) ^ q * (q.factorial : ℝ) * (N0 / P)
          ≤ (1 / a ^ q) * (q.factorial : ℝ) * (N0 / P) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2ϖ_le (Nat.cast_nonneg _)) (by positivity)
        _ = (N0 * (q.factorial : ℝ) / (P * a ^ q)) * 1 := by ring
        _ ≤ (N0 * (q.factorial : ℝ) / (P * a ^ q)) * (1 / (b_fk - c_fk) ^ q) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = N0 * (q.factorial : ℝ) / (b_fk - c_fk) ^ q / (P * a ^ q) := by ring
    calc (2 : ℝ) ^ (q + 1) * (N0 * (q.factorial : ℝ) / (b_fk - c_fk) ^ q / (P * a ^ q) +
            (2 / ϖ) ^ q * (q.factorial : ℝ) * (N0 / P))
        ≤ (2 : ℝ) ^ (q + 1) * (2 * (N0 * (q.factorial : ℝ) / (b_fk - c_fk) ^ q / (P * a ^ q))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (2 : ℝ) ^ (q + 2) * (q.factorial : ℝ) / (b_fk - c_fk) ^ q * N0 / (P * a ^ q) := by
          rw [pow_succ]; ring
  have hkBurn_m : Integrable (fun t => |t| ^ q * Real.exp (c_fk * a * |t|) * ‖kBurnRate K K' ν β M ω ϖ t‖) volume ∧
      ∫ t, |t| ^ q * Real.exp (c_fk * a * |t|) * ‖kBurnRate K K' ν β M ω ϖ t‖ ≤
        (2 : ℝ) ^ (q + 2) * (q.factorial : ℝ) / (b_fk - c_fk) ^ q * N0 / (P * a ^ q) := by
    have hae : (fun t : ℝ => |t| ^ q * Real.exp (c_fk * a * |t|) * ‖kBurnRate K K' ν β M ω ϖ t‖) =ᵐ[volume]
        fun t : ℝ => |t| ^ q * Real.exp (c_fk * a * |t|) * ‖Wave2.causalExpConv ϖ (Kpin K K' ν β M ω) t‖ := by
      have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hne] with t ht
      rw [hkBurn_eq]; simp [kBurn_cand, ht]
    refine ⟨hconv_B.2.1.congr hae.symm, ?_⟩
    rw [integral_congr_ae hae]
    exact hconv_B.2.2.trans hconv_bd
  have hkPrep_m : Integrable (fun t => |t| ^ q * Real.exp (c_fk * a * |t|) * ‖kPrepRate K K' ν β M H J Kg ω ϖ t‖) volume ∧
      ∫ t, |t| ^ q * Real.exp (c_fk * a * |t|) * ‖kPrepRate K K' ν β M H J Kg ω ϖ t‖ ≤
        (1 + 2 * c₂) * (2 : ℝ) ^ (q + 2) * (q.factorial : ℝ) / (b_fk - c_fk) ^ q * N0 / (P * a ^ q) := by
    have hϖP_le : ϖ / P ≤ c₂ := (div_le_iff₀ hP0).mpr hϖ2
    have h1ϖP_le : |1 - ϖ / P| ≤ 1 + c₂ := by
      have h0 : 0 ≤ ϖ / P := by positivity
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hae_conv : (fun t : ℝ => |t| ^ q * Real.exp (c_fk * a * |t|) *
        ‖if t = 0 then (0 : GSpace a P H J Kg →L[ℂ] ℂ) else Wave2.causalExpConv ϖ kPrepP t‖) =ᵐ[volume]
        fun t : ℝ => |t| ^ q * Real.exp (c_fk * a * |t|) * ‖Wave2.causalExpConv ϖ kPrepP t‖ := by
      have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hne] with t ht; simp [ht]
    have hconv_P0 : Integrable (fun t => |t| ^ q * Real.exp (c_fk * a * |t|) *
        ‖if t = 0 then (0 : GSpace a P H J Kg →L[ℂ] ℂ) else Wave2.causalExpConv ϖ kPrepP t‖) volume ∧
        ∫ t, |t| ^ q * Real.exp (c_fk * a * |t|) *
          ‖if t = 0 then (0 : GSpace a P H J Kg →L[ℂ] ℂ) else Wave2.causalExpConv ϖ kPrepP t‖ ≤
          (2 : ℝ) ^ (q + 2) * (q.factorial : ℝ) / (b_fk - c_fk) ^ q * N0 / (P * a ^ q) := by
      refine ⟨hconv_P.2.1.congr hae_conv.symm, ?_⟩
      rw [integral_congr_ae hae_conv]; exact hconv_P.2.2.trans hconv_bd
    have hsm1 := moment_comp_clm_le (((ϖ / P : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (GSpace a P H J Kg →L[ℂ] ℂ))
      (B_L := c₂)
      (by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by positivity)).trans (by linarith))
      (hkPrepP_mom q).1 (hkPrepP_mom q).2 hkPrepP_ifc.1.aestronglyMeasurable
    have hsm2 := moment_comp_clm_le (((1 - ϖ / P : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (GSpace a P H J Kg →L[ℂ] ℂ))
      (B_L := 1 + c₂)
      (by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg _)).trans (by linarith))
      hconv_P0.1 hconv_P0.2 (isInvFourierCont_causalExpConv hϖ0 hkPrepP_ifc).1.aestronglyMeasurable
    have hsum := moment_add_le hsm1.1 hsm2.1 hsm1.2 hsm2.2 (by
      have hmeas_eq : (fun t => (((ϖ / P : ℝ) : ℂ) • ContinuousLinearMap.id ℂ _ ) (kPrepP t) +
          (((1 - ϖ / P : ℝ) : ℂ) • ContinuousLinearMap.id ℂ _)
            (if t = 0 then 0 else Wave2.causalExpConv ϖ kPrepP t)) = kPrep_cand := by
        funext t; simp [kPrep_cand]
      rw [hmeas_eq]; exact hkPrep_cand_ifc.1.aestronglyMeasurable)
    have heq_f : ∀ t, (((ϖ / P : ℝ) : ℂ) • ContinuousLinearMap.id ℂ _) (kPrepP t) +
        (((1 - ϖ / P : ℝ) : ℂ) • ContinuousLinearMap.id ℂ _)
          (if t = 0 then 0 else Wave2.causalExpConv ϖ kPrepP t) = kPrepRate K K' ν β M H J Kg ω ϖ t := fun t => by
      rw [hkPrep_eq]; simp [kPrep_cand]
    simp_rw [heq_f] at hsum
    refine ⟨hsum.1, hsum.2.trans ?_⟩
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (q + 2) := one_le_pow₀ (by norm_num)
    have h1 : c₂ * (N0 * (q.factorial : ℝ) / (b_fk - c_fk) ^ q / (P * a ^ q)) ≤
        c₂ * ((2 : ℝ) ^ (q + 2) * (q.factorial : ℝ) / (b_fk - c_fk) ^ q * N0 / (P * a ^ q)) := by
      have hpos : 0 ≤ N0 * (q.factorial : ℝ) / (b_fk - c_fk) ^ q / (P * a ^ q) := by positivity
      calc c₂ * (N0 * (q.factorial : ℝ) / (b_fk - c_fk) ^ q / (P * a ^ q))
          ≤ c₂ * ((2 : ℝ) ^ (q + 2) * (N0 * (q.factorial : ℝ) / (b_fk - c_fk) ^ q / (P * a ^ q))) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hpos h2ge1) hc₂.le
        _ = c₂ * ((2 : ℝ) ^ (q + 2) * (q.factorial : ℝ) / (b_fk - c_fk) ^ q * N0 / (P * a ^ q)) := by ring
    exact (add_le_add h1 le_rfl).trans_eq (by ring)
  -- Reduced `Wprep` and `Wburn` moments
  have hL_FaG : ‖(ContinuousLinearMap.smulRightL ℂ (GSpace a P H J Kg) (X2Space a)).flip (Fa K K' ν β)‖ ≤
      N0 * P := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun T => ?_
    exact (opNorm_smulRight_le T (Fa K K' ν β)).trans
      ((mul_le_mul_of_nonneg_left hFaX0 (norm_nonneg T)).trans_eq (by ring))
  have hL_FaB : ‖(ContinuousLinearMap.smulRightL ℂ (XSpace a) (X2Space a)).flip (Fa K K' ν β)‖ ≤
      N0 * P := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun T => ?_
    exact (opNorm_smulRight_le T (Fa K K' ν β)).trans
      ((mul_le_mul_of_nonneg_left hFaX0 (norm_nonneg T)).trans_eq (by ring))
  have hkPFa := moment_comp_clm_le
    ((ContinuousLinearMap.smulRightL ℂ (GSpace a P H J Kg) (X2Space a)).flip (Fa K K' ν β))
    hL_FaG hkPrep_m.1 hkPrep_m.2 hkPrep_ifc.1.aestronglyMeasurable
  have hkBFa := moment_comp_clm_le
    ((ContinuousLinearMap.smulRightL ℂ (XSpace a) (X2Space a)).flip (Fa K K' ν β))
    hL_FaB hkBurn_m.1 hkBurn_m.2 hkBurn_ifc.1.aestronglyMeasurable
  have hWprep_m := moment_sub_le (hUp_mom q).1 hkPFa.1 (hUp_mom q).2 hkPFa.2
    (by have h1 : (fun t => Uprep K K' ν β H J Kg t -
          ((ContinuousLinearMap.smulRightL ℂ (GSpace a P H J Kg) (X2Space a)).flip (Fa K K' ν β))
            (kPrepRate K K' ν β M H J Kg ω ϖ t)) = Wprep K K' ν β M H J Kg ω ϖ := by
          rw [hWprep_eq]; rfl
        exact h1 ▸ hWprep_ifc.1.aestronglyMeasurable)
  have hWburn_m := moment_sub_le (hUb_mom q).1 hkBFa.1 (hUb_mom q).2 hkBFa.2
    (by have h1 : (fun t => Uburn K K' ν β t -
          ((ContinuousLinearMap.smulRightL ℂ (XSpace a) (X2Space a)).flip (Fa K K' ν β))
            (kBurnRate K K' ν β M ω ϖ t)) = Wburn K K' ν β M ω ϖ := by
          rw [hWburn_eq]; rfl
        exact h1 ▸ hWburn_ifc.1.aestronglyMeasurable)
  -- Central exponential moments for `UprepFull, UburnFull, WprepFull, WburnFull`
  have ha_le_ϖ : a ≤ ϖ := by linarith only [hϖa, ha0]
  have hc_Upg := causalExpKernel_moment_le ha1 hcfk0.le (by linarith) le_rfl VG_raw q
  have hc_Ubg := causalExpKernel_moment_le ha1 hcfk0.le (by linarith) le_rfl VB_raw q
  have hc_Wpa := causalExpKernel_moment_le ha1 hcfk0.le (by linarith) le_rfl (VG_raw - VG_fil) q
  have hc_Wpϖ := causalExpKernel_moment_le ha1 hcfk0.le (by linarith) ha_le_ϖ VG_fil q
  have hc_Wba := causalExpKernel_moment_le ha1 hcfk0.le (by linarith) le_rfl (VB_raw - VB_fil) q
  have hc_Wbϖ := causalExpKernel_moment_le ha1 hcfk0.le (by linarith) ha_le_ϖ VB_fil q
  have hUpFull_m := moment_add_le (hUp_mom q).1 hc_Upg.1 (hUp_mom q).2 hc_Upg.2
    (hUp_ifc.1.aestronglyMeasurable.add (isInvFourierCont_causalExpKernel ha0 VG_raw).1.aestronglyMeasurable)
  have hUbFull_m := moment_add_le (hUb_mom q).1 hc_Ubg.1 (hUb_mom q).2 hc_Ubg.2
    (hUb_ifc.1.aestronglyMeasurable.add (isInvFourierCont_causalExpKernel ha0 VB_raw).1.aestronglyMeasurable)
  have hWp_cen := moment_add_le hc_Wpa.1 hc_Wpϖ.1 hc_Wpa.2 hc_Wpϖ.2
    ((isInvFourierCont_causalExpKernel ha0 (VG_raw - VG_fil)).1.aestronglyMeasurable.add
      (isInvFourierCont_causalExpKernel hϖ0 VG_fil).1.aestronglyMeasurable)
  have hWb_cen := moment_add_le hc_Wba.1 hc_Wbϖ.1 hc_Wba.2 hc_Wbϖ.2
    ((isInvFourierCont_causalExpKernel ha0 (VB_raw - VB_fil)).1.aestronglyMeasurable.add
      (isInvFourierCont_causalExpKernel hϖ0 VB_fil).1.aestronglyMeasurable)
  have hWpFull_m := moment_add_le hWprep_m.1 hWp_cen.1 hWprep_m.2 hWp_cen.2
    ((hUp_ifc.1.aestronglyMeasurable.sub
        (((ContinuousLinearMap.smulRightL ℂ (GSpace a P H J Kg) (X2Space a)).flip (Fa K K' ν β)).continuous.comp_aestronglyMeasurable
          hkPrep_ifc.1.aestronglyMeasurable)).add
      ((isInvFourierCont_causalExpKernel ha0 (VG_raw - VG_fil)).1.aestronglyMeasurable.add
        (isInvFourierCont_causalExpKernel hϖ0 VG_fil).1.aestronglyMeasurable))
  have hWbFull_m := moment_add_le hWburn_m.1 hWb_cen.1 hWburn_m.2 hWb_cen.2
    ((hUb_ifc.1.aestronglyMeasurable.sub
        (((ContinuousLinearMap.smulRightL ℂ (XSpace a) (X2Space a)).flip (Fa K K' ν β)).continuous.comp_aestronglyMeasurable
          hkBurn_ifc.1.aestronglyMeasurable)).add
      ((isInvFourierCont_causalExpKernel ha0 (VB_raw - VB_fil)).1.aestronglyMeasurable.add
        (isInvFourierCont_causalExpKernel hϖ0 VB_fil).1.aestronglyMeasurable))
  -- Helper clean numerical bounds
  have hUp_red_bd : C34 * (q.factorial : ℝ) / (((1 / 1024 : ℝ) - c_fk) * a) ^ q * (2 * N0 ^ 3 / √P) =
      (2 * C34 / ((1 / 1024 : ℝ) - c_fk) ^ q) * (q.factorial : ℝ) * N / (√P * a ^ q) := by
    rw [mul_pow, hN03_eq]; field_simp [hbc1024.ne', ha0.ne', (Real.sqrt_pos.mpr hP0).ne']
  have hUb_red_bd : C12 * (q.factorial : ℝ) / (((1 / 1024 : ℝ) - c_fk) * a) ^ q * (2 * N0 ^ 3) =
      (2 * C12 / ((1 / 1024 : ℝ) - c_fk) ^ q) * (q.factorial : ℝ) * N / a ^ q := by
    rw [mul_pow, hN03_eq]; field_simp [hbc1024.ne', ha0.ne']
  have hsqrtP_ge1 : 1 ≤ √P := Real.one_le_sqrt.mpr hP1
  have hVG_c_bd : (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (a * a ^ q) * ‖VG_raw‖ ≤
      2 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * N / (√P * a ^ q) := by
    calc (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (a * a ^ q) * ‖VG_raw‖
        ≤ (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (1 * a ^ q) * (2 * N0 ^ 2 / √P) :=
          mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_right ha1 (by positivity))) hVG_raw_norm (norm_nonneg _) (by positivity)
      _ = 2 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * N0 ^ 2 / (√P * a ^ q) := by rw [one_mul]; ring
      _ ≤ 2 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * N / (√P * a ^ q) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN02_le (by positivity)) (by positivity)
  have hVB_c_bd : (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (a * a ^ q) * ‖VB_raw‖ ≤
      2 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * N / a ^ q := by
    calc (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (a * a ^ q) * ‖VB_raw‖
        ≤ (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (1 * a ^ q) * (2 * N0 ^ 2 / P) :=
          mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_right ha1 (by positivity))) hVB_raw_norm (norm_nonneg _) (by positivity)
      _ = 2 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * (N0 ^ 2 / P) / a ^ q := by rw [one_mul]; ring
      _ ≤ 2 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * N / a ^ q :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            ((div_le_self (by positivity) hP1).trans hN02_le) (by positivity)) (by positivity)
  have hWp_cen_bd : (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (a * a ^ q) * ‖VG_raw - VG_fil‖ +
      (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (ϖ * a ^ q) * ‖VG_fil‖ ≤
      10 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * N / a ^ q := by
    have hdiff : ‖VG_raw - VG_fil‖ ≤ 6 * N := by
      have h1 := norm_sub_le VG_raw VG_fil
      have h2 : 2 * N0 ^ 2 / √P ≤ 2 * N :=
        (div_le_self (by positivity) hsqrtP_ge1).trans (mul_le_mul_of_nonneg_left hN02_le (by norm_num))
      have h3 : 4 * N0 ^ 3 / √P ≤ 4 * N :=
        (div_le_self (by positivity) hsqrtP_ge1).trans (by rw [hN03_eq])
      linarith only [h1, hVG_raw_norm, hVG_fil_norm, h2, h3]
    have hfil : ‖VG_fil‖ ≤ 4 * N :=
      hVG_fil_norm.trans ((div_le_self (by positivity) hsqrtP_ge1).trans (by rw [hN03_eq]))
    have ht1 : (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (a * a ^ q) * ‖VG_raw - VG_fil‖ ≤
        6 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * N / a ^ q :=
      (mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right ha1 (by positivity))) hdiff (norm_nonneg _) (by positivity)).trans_eq
          (by rw [one_mul]; ring)
    have ht2 : (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (ϖ * a ^ q) * ‖VG_fil‖ ≤
        4 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * N / a ^ q :=
      (mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right (ha1.trans ha_le_ϖ) (by positivity))) hfil (norm_nonneg _) (by positivity)).trans_eq
          (by rw [one_mul]; ring)
    exact (add_le_add ht1 ht2).trans_eq (by ring)
  have hWb_cen_bd : (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (a * a ^ q) * ‖VB_raw - VB_fil‖ +
      (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (ϖ * a ^ q) * ‖VB_fil‖ ≤
      10 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * N / a ^ q := by
    have hdiff : ‖VB_raw - VB_fil‖ ≤ 6 * N := by
      have h1 := norm_sub_le VB_raw VB_fil
      have h2 : 2 * N0 ^ 2 / P ≤ 2 * N :=
        (div_le_self (by positivity) hP1).trans (mul_le_mul_of_nonneg_left hN02_le (by norm_num))
      have h3 : 4 * N0 ^ 3 / P ≤ 4 * N := (div_le_self (by positivity) hP1).trans (by rw [hN03_eq])
      linarith only [h1, hVB_raw_norm, hVB_fil_norm, h2, h3]
    have hfil : ‖VB_fil‖ ≤ 4 * N :=
      hVB_fil_norm.trans ((div_le_self (by positivity) hP1).trans (by rw [hN03_eq]))
    have ht1 : (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (a * a ^ q) * ‖VB_raw - VB_fil‖ ≤
        6 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * N / a ^ q :=
      (mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right ha1 (by positivity))) hdiff (norm_nonneg _) (by positivity)).trans_eq
          (by rw [one_mul]; ring)
    have ht2 : (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) / (ϖ * a ^ q) * ‖VB_fil‖ ≤
        4 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * N / a ^ q :=
      (mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right (ha1.trans ha_le_ϖ) (by positivity))) hfil (norm_nonneg _) (by positivity)).trans_eq
          (by rw [one_mul]; ring)
    exact (add_le_add ht1 ht2).trans_eq (by ring)
  have hWprep_int : Integrable (fun t => |t| ^ q * Real.exp (c_fk * a * |t|) *
      ‖Wprep K K' ν β M H J Kg ω ϖ t‖) volume := by rw [hWprep_eq]; exact hWprep_m.1
  have hWburn_int : Integrable (fun t => |t| ^ q * Real.exp (c_fk * a * |t|) *
      ‖Wburn K K' ν β M ω ϖ t‖) volume := by rw [hWburn_eq]; exact hWburn_m.1
  have hWpFull_fun_eq : (fun t => (invFourierCont (fun η => MrawPrep K K' ν β H J Kg ((η : ℂ) * I)) t -
        ((ContinuousLinearMap.smulRightL ℂ (GSpace a P H J Kg) (X2Space a)).flip (Fa K K' ν β))
          (kPrepRate K K' ν β M H J Kg ω ϖ t)) +
        (causalExpKernel a (VG_raw - VG_fil) t + causalExpKernel ϖ VG_fil t)) =
        WprepFull K K' ν β M H J Kg ω ϖ := by rw [hWpFull_eq, hWprep_eq]; rfl
  have hWbFull_fun_eq : (fun t => (invFourierCont (fun η => MrawBurn K K' ν β ((η : ℂ) * I)) t -
        ((ContinuousLinearMap.smulRightL ℂ (XSpace a) (X2Space a)).flip (Fa K K' ν β))
          (kBurnRate K K' ν β M ω ϖ t)) +
        (causalExpKernel a (VB_raw - VB_fil) t + causalExpKernel ϖ VB_fil t)) =
        WburnFull K K' ν β M ω ϖ := by rw [hWbFull_eq, hWburn_eq]; rfl
  have hWpFull_int : Integrable (fun t => |t| ^ q * Real.exp (c_fk * a * |t|) *
      ‖WprepFull K K' ν β M H J Kg ω ϖ t‖) volume := by
    rw [← hWpFull_fun_eq]; exact hWpFull_m.1
  have hWbFull_int : Integrable (fun t => |t| ^ q * Real.exp (c_fk * a * |t|) *
      ‖WburnFull K K' ν β M ω ϖ t‖) volume := by
    rw [← hWbFull_fun_eq]; exact hWbFull_m.1
  refine ⟨(hUp_mom q).1, by rw [hUpFull_eq]; exact hUpFull_m.1,
    (hUb_mom q).1, by rw [hUbFull_eq]; exact hUbFull_m.1,
    hkPrep_m.1, hkBurn_m.1, hWprep_int, hWburn_int, hWpFull_int, hWbFull_int,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (`ambientkernelv4:rawprep`) reduced
    refine (hUp_mom q).2.trans ?_
    rw [hUp_red_bd]; unfold ambMomConst
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hnn : 0 ≤ ((2 * C34 + 4 * C12) / ((1 / 1024 : ℝ) - c_fk) ^ q +
        16 * (1 + c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q +
        32 * (2 : ℝ) ^ (q + 1)) * (q.factorial : ℝ) * N := by positivity
    have heq : (4 * (C34 + C12) / ((1 / 1024 : ℝ) - c_fk) ^ q +
          16 * (1 + c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q + 32 * (2 : ℝ) ^ (q + 1)) *
          (q.factorial : ℝ) * N =
        (2 * C34 / ((1 / 1024 : ℝ) - c_fk) ^ q) * (q.factorial : ℝ) * N +
        ((2 * C34 + 4 * C12) / ((1 / 1024 : ℝ) - c_fk) ^ q +
          16 * (1 + c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q +
          32 * (2 : ℝ) ^ (q + 1)) * (q.factorial : ℝ) * N := by ring
    linarith only [hnn, heq]
  · -- (`ambientkernelv4:rawprep`) full
    rw [hUpFull_eq]
    refine hUpFull_m.2.trans ?_
    rw [hUp_red_bd]; unfold ambMomConst
    refine (add_le_add le_rfl hVG_c_bd).trans ?_
    have hsum_div : (2 * C34 / ((1 / 1024 : ℝ) - c_fk) ^ q) * (q.factorial : ℝ) * N / (√P * a ^ q) +
        2 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * N / (√P * a ^ q) =
        ((2 * C34 / ((1 / 1024 : ℝ) - c_fk) ^ q + 2 * (2 : ℝ) ^ (q + 1)) * (q.factorial : ℝ) * N) /
          (√P * a ^ q) := by ring
    rw [hsum_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hnn : 0 ≤ ((2 * C34 + 4 * C12) / ((1 / 1024 : ℝ) - c_fk) ^ q +
        16 * (1 + c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q +
        30 * (2 : ℝ) ^ (q + 1)) * (q.factorial : ℝ) * N := by positivity
    have heq : (4 * (C34 + C12) / ((1 / 1024 : ℝ) - c_fk) ^ q +
          16 * (1 + c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q + 32 * (2 : ℝ) ^ (q + 1)) *
          (q.factorial : ℝ) * N =
        (2 * C34 / ((1 / 1024 : ℝ) - c_fk) ^ q + 2 * (2 : ℝ) ^ (q + 1)) * (q.factorial : ℝ) * N +
        ((2 * C34 + 4 * C12) / ((1 / 1024 : ℝ) - c_fk) ^ q +
          16 * (1 + c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q +
          30 * (2 : ℝ) ^ (q + 1)) * (q.factorial : ℝ) * N := by ring
    linarith only [hnn, heq]
  · -- (`ambientkernelv4:rawburn`) reduced
    refine (hUb_mom q).2.trans ?_
    rw [hUb_red_bd]; unfold ambMomConst
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hnn : 0 ≤ ((4 * C34 + 2 * C12) / ((1 / 1024 : ℝ) - c_fk) ^ q +
        16 * (1 + c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q +
        32 * (2 : ℝ) ^ (q + 1)) * (q.factorial : ℝ) * N := by positivity
    have heq : (4 * (C34 + C12) / ((1 / 1024 : ℝ) - c_fk) ^ q +
          16 * (1 + c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q + 32 * (2 : ℝ) ^ (q + 1)) *
          (q.factorial : ℝ) * N =
        (2 * C12 / ((1 / 1024 : ℝ) - c_fk) ^ q) * (q.factorial : ℝ) * N +
        ((4 * C34 + 2 * C12) / ((1 / 1024 : ℝ) - c_fk) ^ q +
          16 * (1 + c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q +
          32 * (2 : ℝ) ^ (q + 1)) * (q.factorial : ℝ) * N := by ring
    linarith only [hnn, heq]
  · -- (`ambientkernelv4:rawburn`) full
    rw [hUbFull_eq]
    refine hUbFull_m.2.trans ?_
    rw [hUb_red_bd]; unfold ambMomConst
    refine (add_le_add le_rfl hVB_c_bd).trans ?_
    have hsum_div : (2 * C12 / ((1 / 1024 : ℝ) - c_fk) ^ q) * (q.factorial : ℝ) * N / a ^ q +
        2 * (2 : ℝ) ^ (q + 1) * (q.factorial : ℝ) * N / a ^ q =
        ((2 * C12 / ((1 / 1024 : ℝ) - c_fk) ^ q + 2 * (2 : ℝ) ^ (q + 1)) * (q.factorial : ℝ) * N) /
          a ^ q := by ring
    rw [hsum_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hnn : 0 ≤ ((4 * C34 + 2 * C12) / ((1 / 1024 : ℝ) - c_fk) ^ q +
        16 * (1 + c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q +
        30 * (2 : ℝ) ^ (q + 1)) * (q.factorial : ℝ) * N := by positivity
    have heq : (4 * (C34 + C12) / ((1 / 1024 : ℝ) - c_fk) ^ q +
          16 * (1 + c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q + 32 * (2 : ℝ) ^ (q + 1)) *
          (q.factorial : ℝ) * N =
        (2 * C12 / ((1 / 1024 : ℝ) - c_fk) ^ q + 2 * (2 : ℝ) ^ (q + 1)) * (q.factorial : ℝ) * N +
        ((4 * C34 + 2 * C12) / ((1 / 1024 : ℝ) - c_fk) ^ q +
          16 * (1 + c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q +
          30 * (2 : ℝ) ^ (q + 1)) * (q.factorial : ℝ) * N := by ring
    linarith only [hnn, heq]
  · -- (`ambientkernelv4:k`)
    have hsplit : (fun t : ℝ => |t| ^ q * Real.exp (c_fk * a * |t|) *
        (‖kPrepRate K K' ν β M H J Kg ω ϖ t‖ + ‖kBurnRate K K' ν β M ω ϖ t‖)) =
        fun t : ℝ => |t| ^ q * Real.exp (c_fk * a * |t|) * ‖kPrepRate K K' ν β M H J Kg ω ϖ t‖ +
          |t| ^ q * Real.exp (c_fk * a * |t|) * ‖kBurnRate K K' ν β M ω ϖ t‖ := by funext t; ring
    rw [hsplit, integral_add hkPrep_m.1 hkBurn_m.1]
    have hsum := add_le_add hkPrep_m.2 hkBurn_m.2
    refine hsum.trans ?_
    unfold ambMomConst
    have h2 : (1 + 2 * c₂) * (2 : ℝ) ^ (q + 2) * (q.factorial : ℝ) / (b_fk - c_fk) ^ q * N0 / (P * a ^ q) +
        (2 : ℝ) ^ (q + 2) * (q.factorial : ℝ) / (b_fk - c_fk) ^ q * N0 / (P * a ^ q) =
        ((2 + 2 * c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q * (q.factorial : ℝ) * N0) / (P * a ^ q) := by ring
    rw [h2]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hNle : ((2 + 2 * c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q * (q.factorial : ℝ)) * N0 ≤
        ((2 + 2 * c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q * (q.factorial : ℝ)) * N :=
      mul_le_mul_of_nonneg_left hN0_le (by positivity)
    have hpos : 0 ≤ (4 * (C34 + C12) / ((1 / 1024 : ℝ) - c_fk) ^ q +
        14 * (1 + c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q +
        32 * (2 : ℝ) ^ (q + 1)) * (q.factorial : ℝ) * N := by positivity
    have heq : (4 * (C34 + C12) / ((1 / 1024 : ℝ) - c_fk) ^ q +
          16 * (1 + c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q + 32 * (2 : ℝ) ^ (q + 1)) *
          (q.factorial : ℝ) * N =
        ((2 + 2 * c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q * (q.factorial : ℝ)) * N +
        (4 * (C34 + C12) / ((1 / 1024 : ℝ) - c_fk) ^ q +
          14 * (1 + c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q +
          32 * (2 : ℝ) ^ (q + 1)) * (q.factorial : ℝ) * N := by ring
    linarith only [hNle, hpos, heq]
  · -- (`ambientkernelv4:filtered`) reduced
    have hsplit : (fun t : ℝ => |t| ^ q * Real.exp (c_fk * a * |t|) *
        (‖Wprep K K' ν β M H J Kg ω ϖ t‖ + ‖Wburn K K' ν β M ω ϖ t‖)) =
        fun t : ℝ => |t| ^ q * Real.exp (c_fk * a * |t|) * ‖Wprep K K' ν β M H J Kg ω ϖ t‖ +
          |t| ^ q * Real.exp (c_fk * a * |t|) * ‖Wburn K K' ν β M ω ϖ t‖ := by funext t; ring
    rw [hsplit, integral_add hWprep_int hWburn_int]
    have hp1 : ∫ t, |t| ^ q * Real.exp (c_fk * a * |t|) * ‖Wprep K K' ν β M H J Kg ω ϖ t‖ ≤
        (2 * C34 / ((1 / 1024 : ℝ) - c_fk) ^ q) * (q.factorial : ℝ) * N / a ^ q +
        (1 + 2 * c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q * (q.factorial : ℝ) * N / a ^ q := by
      rw [hWprep_eq]
      refine hWprep_m.2.trans ?_
      rw [hUp_red_bd]
      have ha_t1 : (2 * C34 / ((1 / 1024 : ℝ) - c_fk) ^ q) * (q.factorial : ℝ) * N / (√P * a ^ q) ≤
          (2 * C34 / ((1 / 1024 : ℝ) - c_fk) ^ q) * (q.factorial : ℝ) * N / a ^ q := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        exact le_mul_of_one_le_left (by positivity) hsqrtP_ge1
      have ha_t2 : N0 * P * ((1 + 2 * c₂) * (2 : ℝ) ^ (q + 2) * (q.factorial : ℝ) / (b_fk - c_fk) ^ q * N0 / (P * a ^ q)) ≤
          (1 + 2 * c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q * (q.factorial : ℝ) * N / a ^ q := by
        have heq : N0 * P * ((1 + 2 * c₂) * (2 : ℝ) ^ (q + 2) * (q.factorial : ℝ) / (b_fk - c_fk) ^ q * N0 / (P * a ^ q)) =
            (1 + 2 * c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q * (q.factorial : ℝ) * N0 ^ 2 / a ^ q := by
          field_simp [hP0_let.ne', hbc_fk.ne', ha0.ne']
        rw [heq]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN02_le (by positivity)) (by positivity)
      exact add_le_add ha_t1 ha_t2
    have hb1 : ∫ t, |t| ^ q * Real.exp (c_fk * a * |t|) * ‖Wburn K K' ν β M ω ϖ t‖ ≤
        (2 * C12 / ((1 / 1024 : ℝ) - c_fk) ^ q) * (q.factorial : ℝ) * N / a ^ q +
        (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q * (q.factorial : ℝ) * N / a ^ q := by
      rw [hWburn_eq]
      refine hWburn_m.2.trans ?_
      rw [hUb_red_bd]
      have ha_t2 : N0 * P * ((2 : ℝ) ^ (q + 2) * (q.factorial : ℝ) / (b_fk - c_fk) ^ q * N0 / (P * a ^ q)) ≤
          (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q * (q.factorial : ℝ) * N / a ^ q := by
        have heq : N0 * P * ((2 : ℝ) ^ (q + 2) * (q.factorial : ℝ) / (b_fk - c_fk) ^ q * N0 / (P * a ^ q)) =
            (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q * (q.factorial : ℝ) * N0 ^ 2 / a ^ q := by
          field_simp [hP0_let.ne', hbc_fk.ne', ha0.ne']
        rw [heq]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN02_le (by positivity)) (by positivity)
      exact add_le_add le_rfl ha_t2
    have htot := add_le_add hp1 hb1
    refine htot.trans ?_
    unfold ambMomConst
    have hpos : 0 ≤ (2 * (C34 + C12) / ((1 / 1024 : ℝ) - c_fk) ^ q +
        14 * (1 + c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q +
        32 * (2 : ℝ) ^ (q + 1)) * (q.factorial : ℝ) * N / a ^ q := by positivity
    have hlin : (2 * C34 / ((1 / 1024 : ℝ) - c_fk) ^ q) * (q.factorial : ℝ) * N / a ^ q +
        (1 + 2 * c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q * (q.factorial : ℝ) * N / a ^ q +
        ((2 * C12 / ((1 / 1024 : ℝ) - c_fk) ^ q) * (q.factorial : ℝ) * N / a ^ q +
          (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q * (q.factorial : ℝ) * N / a ^ q) =
        (2 * (C34 + C12) / ((1 / 1024 : ℝ) - c_fk) ^ q +
          2 * (1 + c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q) * (q.factorial : ℝ) * N / a ^ q := by ring
    rw [hlin]
    have hsplit_rhs : (4 * (C34 + C12) / ((1 / 1024 : ℝ) - c_fk) ^ q +
        16 * (1 + c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q + 32 * (2 : ℝ) ^ (q + 1)) *
        (q.factorial : ℝ) * N / a ^ q =
        (2 * (C34 + C12) / ((1 / 1024 : ℝ) - c_fk) ^ q +
          2 * (1 + c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q) * (q.factorial : ℝ) * N / a ^ q +
        (2 * (C34 + C12) / ((1 / 1024 : ℝ) - c_fk) ^ q +
          14 * (1 + c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q +
          32 * (2 : ℝ) ^ (q + 1)) * (q.factorial : ℝ) * N / a ^ q := by ring
    linarith only [hpos, hsplit_rhs]
  · -- (`ambientkernelv4:filtered`) full
    have hsplit : (fun t : ℝ => |t| ^ q * Real.exp (c_fk * a * |t|) *
        (‖WprepFull K K' ν β M H J Kg ω ϖ t‖ + ‖WburnFull K K' ν β M ω ϖ t‖)) =
        fun t : ℝ => |t| ^ q * Real.exp (c_fk * a * |t|) * ‖WprepFull K K' ν β M H J Kg ω ϖ t‖ +
          |t| ^ q * Real.exp (c_fk * a * |t|) * ‖WburnFull K K' ν β M ω ϖ t‖ := by funext t; ring
    rw [hsplit, integral_add hWpFull_int hWbFull_int]
    have hWpF_bd : ∫ t, |t| ^ q * Real.exp (c_fk * a * |t|) * ‖WprepFull K K' ν β M H J Kg ω ϖ t‖ ≤
        (2 * C34 / ((1 / 1024 : ℝ) - c_fk) ^ q +
          (1 + 2 * c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q +
          10 * (2 : ℝ) ^ (q + 1)) * (q.factorial : ℝ) * N / a ^ q := by
      rw [← hWpFull_fun_eq]
      refine hWpFull_m.2.trans ?_
      rw [hUp_red_bd]
      have ha_t1 : (2 * C34 / ((1 / 1024 : ℝ) - c_fk) ^ q) * (q.factorial : ℝ) * N / (√P * a ^ q) ≤
          (2 * C34 / ((1 / 1024 : ℝ) - c_fk) ^ q) * (q.factorial : ℝ) * N / a ^ q :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (le_mul_of_one_le_left (by positivity) hsqrtP_ge1)
      have ha_t2 : N0 * P * ((1 + 2 * c₂) * (2 : ℝ) ^ (q + 2) * (q.factorial : ℝ) / (b_fk - c_fk) ^ q * N0 / (P * a ^ q)) ≤
          (1 + 2 * c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q * (q.factorial : ℝ) * N / a ^ q := by
        have heq : N0 * P * ((1 + 2 * c₂) * (2 : ℝ) ^ (q + 2) * (q.factorial : ℝ) / (b_fk - c_fk) ^ q * N0 / (P * a ^ q)) =
            (1 + 2 * c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q * (q.factorial : ℝ) * N0 ^ 2 / a ^ q := by
          field_simp [hP0_let.ne', hbc_fk.ne', ha0.ne']
        rw [heq]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN02_le (by positivity)) (by positivity)
      exact (add_le_add (add_le_add ha_t1 ha_t2) hWp_cen_bd).trans_eq (by ring)
    have hWbF_bd : ∫ t, |t| ^ q * Real.exp (c_fk * a * |t|) * ‖WburnFull K K' ν β M ω ϖ t‖ ≤
        (2 * C12 / ((1 / 1024 : ℝ) - c_fk) ^ q +
          (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q +
          10 * (2 : ℝ) ^ (q + 1)) * (q.factorial : ℝ) * N / a ^ q := by
      rw [← hWbFull_fun_eq]
      refine hWbFull_m.2.trans ?_
      rw [hUb_red_bd]
      have ha_t2 : N0 * P * ((2 : ℝ) ^ (q + 2) * (q.factorial : ℝ) / (b_fk - c_fk) ^ q * N0 / (P * a ^ q)) ≤
          (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q * (q.factorial : ℝ) * N / a ^ q := by
        have heq : N0 * P * ((2 : ℝ) ^ (q + 2) * (q.factorial : ℝ) / (b_fk - c_fk) ^ q * N0 / (P * a ^ q)) =
            (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q * (q.factorial : ℝ) * N0 ^ 2 / a ^ q := by
          field_simp [hP0_let.ne', hbc_fk.ne', ha0.ne']
        rw [heq]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN02_le (by positivity)) (by positivity)
      exact (add_le_add (add_le_add le_rfl ha_t2) hWb_cen_bd).trans_eq (by ring)
    refine (add_le_add hWpF_bd hWbF_bd).trans ?_
    unfold ambMomConst
    have hpos : 0 ≤ (2 * (C34 + C12) / ((1 / 1024 : ℝ) - c_fk) ^ q +
        14 * (1 + c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q +
        12 * (2 : ℝ) ^ (q + 1)) * (q.factorial : ℝ) * N / a ^ q := by positivity
    have hcomb : (2 * C34 / ((1 / 1024 : ℝ) - c_fk) ^ q +
          (1 + 2 * c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q + 10 * (2 : ℝ) ^ (q + 1)) *
          (q.factorial : ℝ) * N / a ^ q +
        (2 * C12 / ((1 / 1024 : ℝ) - c_fk) ^ q +
          (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q + 10 * (2 : ℝ) ^ (q + 1)) *
          (q.factorial : ℝ) * N / a ^ q +
        (2 * (C34 + C12) / ((1 / 1024 : ℝ) - c_fk) ^ q +
          14 * (1 + c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q +
          12 * (2 : ℝ) ^ (q + 1)) * (q.factorial : ℝ) * N / a ^ q =
        (4 * (C34 + C12) / ((1 / 1024 : ℝ) - c_fk) ^ q +
          16 * (1 + c₂) * (2 : ℝ) ^ (q + 2) / (b_fk - c_fk) ^ q +
          32 * (2 : ℝ) ^ (q + 1)) * (q.factorial : ℝ) * N / a ^ q := by ring
    linarith only [hpos, hcomb]

end AmbientTheorem

end ThermoBlowup.Actual
