/-
# Task B, part 4: the weighted rows of the conjugated kernel (milestone M4, rows)

For `z` in the sector and the inverse `Φ_z` (`AgmonScalar.lean`), let `k_x ∈ 𝓗` be the Riesz
representer of the row functional `g ↦ √m(x)(Φ_zg)^(x)` (the conjugated kernel row:
`Φ̂_z(x, y) = √m(y)\overline{k_x(y)}`, so `∫_0^∞|Φ̂_z(x, y)|²w(y)dy = ∫|k_x|²w dm`). Then
(`weighted_row`), with `c = 1/65`,
`(∫e^{2c√R|y - x|}|k_x(y)|² m(y)dy)² ≤ 2²⁴/R³`, i.e.
`‖e^{c√R|· - x|}Φ̂_z(x, ·)‖₂ ≤ 2⁶R^{-3/4}` (equation `agmonv4:row-column`, rows).

Proof: the smooth bounded weights `φ_n(y) = -c√Rψ_n(y - x)` (`ψ_n ↑ |·|`, `|ψ_n'| ≤ 1`,
`ψ_n(0) = 0`) are admissible in M2; for `g = e^{-φ_n}h` the weighted energy of `u = Φ_zg` is
bounded by `‖h‖²/R`, the half-line Sobolev inequality at `x` (`Nice.sobolev`) bounds
`|e^{-φ_n}k_x|`-pairings, and Fatou's lemma removes the truncation.
-/
import ThermoBlowup.AgmonScalar3

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real ComplexConjugate ENNReal

namespace ThermoBlowup.AgmonScalar

/-! ### Smooth bounded approximations of `|t|` -/

/-- `s_n(t) = √(t² + ε²) - ε`, `ε = 1/(n + 1)`. -/
noncomputable def psiS (n : ℕ) (t : ℝ) : ℝ := √(t ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2) - 1 / ((n : ℝ) + 1)

/-- `ψ_n(t) = N s_n(t)/(N + s_n(t))`, `N = n + 1`: smooth, `0 ≤ ψ_n ≤ N`, `|ψ_n'| ≤ 1`,
`ψ_n(0) = 0`, `ψ_n → |·|`. -/
noncomputable def psi (n : ℕ) (t : ℝ) : ℝ := ((n : ℝ) + 1) * psiS n t / (((n : ℝ) + 1) + psiS n t)

/-- The derivative of `ψ_n`. -/
noncomputable def psiD (n : ℕ) (t : ℝ) : ℝ :=
  ((n : ℝ) + 1) ^ 2 / (((n : ℝ) + 1) + psiS n t) ^ 2 * (t / √(t ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2))

section Psi

variable (n : ℕ)

lemma eps_pos : 0 < 1 / ((n : ℝ) + 1) := by positivity

lemma sq_add_eps_pos (t : ℝ) : 0 < t ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2 := by
  have := eps_pos n; positivity

lemma psiS_nonneg (t : ℝ) : 0 ≤ psiS n t := by
  unfold psiS
  have h : 1 / ((n : ℝ) + 1) ≤ √(t ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2) := by
    rw [Real.le_sqrt (eps_pos n).le (sq_add_eps_pos n t).le]
    nlinarith [sq_nonneg t]
  linarith

lemma psiS_le_abs (t : ℝ) : psiS n t ≤ |t| := by
  unfold psiS
  have h : √(t ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2) ≤ |t| + 1 / ((n : ℝ) + 1) := by
    rw [Real.sqrt_le_left (by have := eps_pos n; positivity)]
    have := eps_pos n
    nlinarith [sq_abs t, abs_nonneg t]
  linarith

lemma psiS_zero : psiS n 0 = 0 := by
  unfold psiS
  rw [show (0 : ℝ) ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2 = (1 / ((n : ℝ) + 1)) ^ 2 by ring,
    Real.sqrt_sq (eps_pos n).le, sub_self]

lemma psi_nonneg (t : ℝ) : 0 ≤ psi n t := by
  unfold psi
  have := psiS_nonneg n t
  positivity

lemma psi_le (t : ℝ) : psi n t ≤ (n : ℝ) + 1 := by
  unfold psi
  have := psiS_nonneg n t
  rw [div_le_iff₀ (by positivity)]
  nlinarith

lemma psi_le_abs (t : ℝ) : psi n t ≤ |t| := by
  unfold psi
  have h0 := psiS_nonneg n t
  have h1 := psiS_le_abs n t
  rw [div_le_iff₀ (by positivity)]
  nlinarith

lemma psi_zero : psi n 0 = 0 := by
  unfold psi; rw [psiS_zero]; simp

lemma hasDerivAt_psiS (t : ℝ) :
    HasDerivAt (psiS n) (t / √(t ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2)) t := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2) (2 * t) t := by
    have := (hasDerivAt_pow 2 t).add_const ((1 / ((n : ℝ) + 1)) ^ 2)
    convert this using 1; norm_num
  have h2 := (h1.sqrt (sq_add_eps_pos n t).ne').sub_const (1 / ((n : ℝ) + 1))
  have hs : 0 < √(t ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2) := Real.sqrt_pos.mpr (sq_add_eps_pos n t)
  show HasDerivAt (fun x => √(x ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2) - 1 / ((n : ℝ) + 1)) _ t
  refine h2.congr_deriv ?_
  have := hs.ne'
  field_simp

lemma hasDerivAt_psi (t : ℝ) : HasDerivAt (psi n) (psiD n t) t := by
  have hs := hasDerivAt_psiS n t
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hpos : 0 < ((n : ℝ) + 1) + psiS n t := by have := psiS_nonneg n t; linarith
  have h := (hs.const_mul ((n : ℝ) + 1)).div (hs.const_add ((n : ℝ) + 1)) hpos.ne'
  unfold psi psiD
  convert h using 1
  field_simp
  ring

lemma abs_psiD_le (t : ℝ) : |psiD n t| ≤ 1 := by
  unfold psiD
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h0 := psiS_nonneg n t
  have hpos : 0 < ((n : ℝ) + 1) + psiS n t := by linarith
  have hsq : 0 < √(t ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2) := Real.sqrt_pos.mpr (sq_add_eps_pos n t)
  have h1 : ((n : ℝ) + 1) ^ 2 / (((n : ℝ) + 1) + psiS n t) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have h1' : 0 ≤ ((n : ℝ) + 1) ^ 2 / (((n : ℝ) + 1) + psiS n t) ^ 2 := by positivity
  have h2 : |t / √(t ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_pos hsq, div_le_one hsq]
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by have := eps_pos n; nlinarith)
  rw [abs_mul, abs_of_nonneg h1']
  calc ((n : ℝ) + 1) ^ 2 / (((n : ℝ) + 1) + psiS n t) ^ 2 *
      |t / √(t ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2)| ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma continuous_psiS : Continuous (psiS n) := by
  unfold psiS; fun_prop

lemma continuous_psiD : Continuous (psiD n) := by
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hden : ∀ t, (((n : ℝ) + 1) + psiS n t) ^ 2 ≠ 0 := fun t =>
    (pow_pos (add_pos_of_pos_of_nonneg hN (psiS_nonneg n t)) 2).ne'
  have hsq : ∀ t, √(t ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2) ≠ 0 := fun t =>
    (Real.sqrt_pos.mpr (sq_add_eps_pos n t)).ne'
  have hc1 : Continuous fun t => ((n : ℝ) + 1) ^ 2 / (((n : ℝ) + 1) + psiS n t) ^ 2 :=
    Continuous.div continuous_const ((continuous_const.add (continuous_psiS n)).pow 2) hden
  have hc2 : Continuous fun t : ℝ => t / √(t ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2) :=
    Continuous.div continuous_id (by fun_prop) hsq
  exact hc1.mul hc2

lemma continuous_psi : Continuous (psi n) := by
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  unfold psi
  exact Continuous.div (continuous_const.mul (continuous_psiS n))
    (continuous_const.add (continuous_psiS n)) fun t =>
      (add_pos_of_pos_of_nonneg hN (psiS_nonneg n t)).ne'

/-- `ψ_n(t) → |t|`. -/
lemma tendsto_psi (t : ℝ) : Tendsto (fun n => psi n t) atTop (𝓝 |t|) := by
  have hε : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hS : Tendsto (fun n => psiS n t) atTop (𝓝 |t|) := by
    have h1 : Tendsto (fun n : ℕ => √(t ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2)) atTop (𝓝 (√(t ^ 2 + 0 ^ 2))) :=
      ((Real.continuous_sqrt.tendsto _).comp ((tendsto_const_nhds.add (hε.pow 2))))
    have h2 := h1.sub hε
    rw [show √(t ^ 2 + 0 ^ 2) - 0 = |t| by rw [zero_pow two_ne_zero, add_zero, sub_zero,
      Real.sqrt_sq_eq_abs]] at h2
    exact h2
  -- `ψ_n = s_n/(1 + s_n/N)`, `s_n/N → 0`
  have hN : Tendsto (fun n : ℕ => psiS n t / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have := hS.mul hε
    simp only [mul_zero] at this
    refine this.congr fun n => ?_
    ring
  have h := hS.div (tendsto_const_nhds.add hN) (by norm_num : (1 : ℝ) + 0 ≠ 0)
  rw [add_zero, div_one] at h
  refine h.congr fun n => ?_
  simp only [Pi.div_apply]
  unfold psi
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h0 := psiS_nonneg n t
  have hpos : 0 < (n : ℝ) + 1 + psiS n t := by linarith
  field_simp

end Psi


/-- **Fatou's lemma for the truncated weights**: nonnegative integrable `F_n → G` pointwise with
`∫F_n ≤ A` give `G` integrable with `∫G ≤ A`. -/
theorem fatou_bound {ν' : Measure ℝ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {A : ℝ}
    (hF0 : ∀ n x, 0 ≤ F n x) (hFi : ∀ n, Integrable (F n) ν') (hFA : ∀ n, ∫ x, F n x ∂ν' ≤ A)
    (hlim : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (G x))) (hGm : AEStronglyMeasurable G ν') :
    Integrable G ν' ∧ ∫ x, G x ∂ν' ≤ A := by
  have hG0 : ∀ x, 0 ≤ G x := fun x => ge_of_tendsto' (hlim x) (fun n => hF0 n x)
  have hA0 : 0 ≤ A := (integral_nonneg (hF0 0)).trans (hFA 0)
  have hlin : ∫⁻ x, ENNReal.ofReal (G x) ∂ν' ≤ ENNReal.ofReal A := by
    calc ∫⁻ x, ENNReal.ofReal (G x) ∂ν' =
        ∫⁻ x, liminf (fun n => ENNReal.ofReal (F n x)) atTop ∂ν' := by
          congr 1; funext x
          exact (((ENNReal.continuous_ofReal.tendsto _).comp (hlim x)).liminf_eq).symm
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (F n x) ∂ν') atTop :=
          lintegral_liminf_le' (fun n => (hFi n).aemeasurable.ennreal_ofReal)
      _ = liminf (fun n => ENNReal.ofReal (∫ x, F n x ∂ν')) atTop := by
          congr 1; funext n
          rw [ofReal_integral_eq_lintegral_ofReal (hFi n) (ae_of_all _ (hF0 n))]
      _ ≤ ENNReal.ofReal A :=
          liminf_le_of_frequently_le' (Frequently.of_forall fun n => ENNReal.ofReal_le_ofReal (hFA n))
  have hfin : ∫⁻ x, ENNReal.ofReal (G x) ∂ν' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlin
  have hint : Integrable (fun x => (ENNReal.ofReal (G x)).toReal) ν' :=
    integrable_toReal_of_lintegral_ne_top hGm.aemeasurable.ennreal_ofReal hfin
  have hGint : Integrable G ν' := hint.congr (ae_of_all _ fun x => ENNReal.toReal_ofReal (hG0 x))
  refine ⟨hGint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hG0) hGm]
  calc (∫⁻ x, ENNReal.ofReal (G x) ∂ν').toReal ≤ (ENNReal.ofReal A).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
    _ = A := ENNReal.toReal_ofReal hA0

/-- The admissible weights `φ_n(y) = -cψ_n(y - x₀)`. -/
lemma psi_weight (n : ℕ) (x₀ : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    AgmonWeight (fun y => -(c * psi n (y - x₀))) (fun y => -(c * psiD n (y - x₀))) c 0 where
  deriv x := by
    have h := (hasDerivAt_psi n (x - x₀)).comp x ((hasDerivAt_id x).sub_const x₀)
    have h2 := (h.const_mul c).neg
    refine h2.congr_deriv ?_
    simp
  contD := (((continuous_psiD n).comp (continuous_id.sub continuous_const)).const_mul c).neg
  bound x := by
    rw [abs_neg, abs_mul, abs_of_nonneg hc]
    exact mul_le_of_le_one_right hc (abs_psiD_le n _)
  upper x := by
    have := psi_nonneg n (x - x₀)
    nlinarith

/-- The trivial weight. -/
lemma zero_weight : AgmonWeight (fun _ => (0 : ℝ)) (fun _ => 0) 0 0 where
  deriv x := hasDerivAt_const x 0
  contD := continuous_const
  bound x := by simp
  upper x := le_rfl

section Abstract

variable {a : ℝ} {ha : 0 < a}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- **Weighted energy bounds for an operator into the domain** (the output of M2): for every
admissible weight `φ` (`|φ'| ≤ L`, `4225L² ≤ R`, `φ` bounded above) and every `g`, the function
`v = e^φ(Sg)^` obeys `∫m|v|² ≤ 1024F²/R²` and `∫m|v'|² ≤ 2048F²/R`, `F² = ∫e^{2φ}|g|²m`. -/
def WeightedBounds (ha : 0 < a) (S : 𝓗 →L[ℂ] 𝓗) (hS : ∀ g, S g ∈ ouDomain ha) (R : ℝ) : Prop :=
  ∀ (φ φ' : ℝ → ℝ) (L B : ℝ), AgmonWeight φ φ' L B → 4225 * L ^ 2 ≤ R → ∀ g : 𝓗,
    ∫ x, ‖wfun φ (ouRep ha (S g)) x‖ ^ 2 ∂(ouMeasure a) ≤
        1024 / R ^ 2 * ∫ x, Real.exp (2 * φ x) * ‖g x‖ ^ 2 ∂(ouMeasure a) ∧
      ∫ x, ‖wfunD φ φ' (ouRep ha (S g)) (ouRepD ha ((⟨S g, hS g⟩ : ouDomain ha) : 𝓗)) x‖ ^ 2
        ∂(ouMeasure a) ≤ 2048 / R * ∫ x, Real.exp (2 * φ x) * ‖g x‖ ^ 2 ∂(ouMeasure a)

/-- The input multiplier `e^{-φ}` for a weight bounded below by `-B'`. -/
lemma exp_neg_bound {φ : ℝ → ℝ} {B' : ℝ} (hlow : ∀ x, -B' ≤ φ x) (x : ℝ) :
    |Real.exp (-φ x)| ≤ Real.exp B' := by
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (by linarith [hlow x])

/-- `∫e^{2φ}|e^{-φ}h|² = ‖h‖²`. -/
lemma integral_exp_mulOp {φ : ℝ → ℝ} (hφm : Measurable φ) {B' : ℝ} (hlow : ∀ x, -B' ≤ φ x)
    (h : 𝓗) :
    ∫ x, Real.exp (2 * φ x) * ‖(mulOp (fun x => Real.exp (-φ x))
      (Real.continuous_exp.measurable.comp hφm.neg) (Real.exp_pos B').le (exp_neg_bound hlow) h :
        𝓗) x‖ ^ 2 ∂(ouMeasure a) = ‖h‖ ^ 2 := by
  rw [norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [mulOp_ae (fun x => Real.exp (-φ x)) (Real.continuous_exp.measurable.comp hφm.neg)
    (Real.exp_pos B').le (exp_neg_bound hlow) h] with x hx
  rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow,
    ← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add]
  push_cast
  rw [show 2 * φ x + 2 * -φ x = 0 by ring, Real.exp_zero, one_mul]

/-- **The weighted point bound**: if `S` has the weighted energy bounds, `R ≥ 10a`, `φ` is
admissible with `φ(x₀) = 0` and `φ ≥ -B'`, then
`|√m(x₀)(S(e^{-φ}h))^(x₀)|⁴ ≤ 2²⁴‖h‖⁴/R³`. -/
theorem weighted_point_bound {S : 𝓗 →L[ℂ] 𝓗} {hS : ∀ g, S g ∈ ouDomain ha} {R : ℝ} (hR : 0 < R)
    (haR : 10 * a ≤ R) (hW : WeightedBounds ha S hS R) {x₀ : ℝ} (hx₀ : 0 ≤ x₀)
    {φ φ' : ℝ → ℝ} {L B B' : ℝ} (hφ : AgmonWeight φ φ' L B) (hLR : 4225 * L ^ 2 ≤ R)
    (hφ0 : φ x₀ = 0) (hlow : ∀ x, -B' ≤ φ x) (h : 𝓗) :
    ‖conjRep ha (S (mulOp (fun x => Real.exp (-φ x)) (Real.continuous_exp.measurable.comp
      hφ.cont.measurable.neg) (Real.exp_pos B').le (exp_neg_bound hlow) h)) x₀‖ ^ 4 ≤
        2 ^ 24 / R ^ 3 * ‖h‖ ^ 4 := by
  set g : 𝓗 := mulOp (fun x => Real.exp (-φ x)) (Real.continuous_exp.measurable.comp
      hφ.cont.measurable.neg) (Real.exp_pos B').le (exp_neg_bound hlow) h with hg
  obtain ⟨hS1, hD1⟩ := hW φ φ' L B hφ hLR g
  have hF := integral_exp_mulOp (a := a) hφ.cont.measurable hlow h
  rw [← hg] at hF
  rw [hF] at hS1 hD1
  have hy := nice_ouRep ha ⟨S g, hS g⟩
  have hv := hφ.nice hy
  have hsob := hv.sobolev ha hx₀
  have hcw : Nice.cw a (wfun φ (ouRep ha (S g))) x₀ = conjRep ha (S g) x₀ := by
    simp only [Nice.cw, wfun, conjRep, hφ0, Real.exp_zero, Complex.ofReal_one, one_mul]
  rw [hcw] at hsob
  set Sv := ∫ t, ‖wfun φ (ouRep ha (S g)) t‖ ^ 2 ∂(ouMeasure a)
  set Dv := ∫ t, ‖wfunD φ φ' (ouRep ha (S g)) (ouRepD ha (S g)) t‖ ^ 2 ∂(ouMeasure a)
  have hS0 : 0 ≤ Sv := integral_nonneg fun t => sq_nonneg _
  have hD0 : 0 ≤ Dv := integral_nonneg fun t => sq_nonneg _
  have hh := sq_nonneg ‖h‖
  set H := ‖h‖ ^ 2 with hH
  have ha' : a / 2 ≤ R / 20 := by linarith
  have h1 : Dv + a / 2 * Sv ≤ 2100 / R * H := by
    have : a / 2 * Sv ≤ R / 20 * (1024 / R ^ 2 * H) :=
      mul_le_mul ha' hS1 hS0 (by positivity)
    have e : R / 20 * (1024 / R ^ 2 * H) = 256 / 5 / R * H := by field_simp; ring
    rw [e] at this
    have e2 : 2100 / R * H = 2048 / R * H + 52 / R * H := by ring
    have : 256 / 5 / R * H ≤ 52 / R * H := by
      gcongr; norm_num
    linarith
  have h2 : 4 * Sv * (Dv + a / 2 * Sv) ≤ 4 * (1024 / R ^ 2 * H) * (2100 / R * H) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hS1 (by norm_num)) h1 (by positivity) (by positivity)
  have e3 : 4 * (1024 / R ^ 2 * H) * (2100 / R * H) = 8601600 / R ^ 3 * H ^ 2 := by
    field_simp; ring
  have e4 : ‖h‖ ^ 4 = H ^ 2 := by rw [hH]; ring
  rw [e4]
  calc _ ≤ 4 * Sv * (Dv + a / 2 * Sv) := hsob
    _ ≤ 8601600 / R ^ 3 * H ^ 2 := h2.trans (le_of_eq e3)
    _ ≤ 2 ^ 24 / R ^ 3 * H ^ 2 := by gcongr; norm_num

/-- **The weighted row bound** (equation `agmonv4:row-column`, rows, for an abstract operator with
the weighted energy bounds): the Riesz representer `k` of `g ↦ √m(x₀)(Sg)^(x₀)` satisfies
`(∫e^{2c|y - x₀|}|k|²m)² ≤ 2²⁴/R³` with `c = √R/65`. -/
theorem row_of_weighted {S : 𝓗 →L[ℂ] 𝓗} {hS : ∀ g, S g ∈ ouDomain ha} {R : ℝ} (hR : 0 < R)
    (haR : 10 * a ≤ R) (hW : WeightedBounds ha S hS R) {x₀ : ℝ} (hx₀ : 0 ≤ x₀) :
    ∃ k : 𝓗, ‖k‖ ^ 4 ≤ 2 ^ 24 / R ^ 3 ∧ (∀ g, conjRep ha (S g) x₀ = inner ℂ k g) ∧
      Integrable (fun y => Real.exp (2 * (√R / 65) * |y - x₀|) * ‖k y‖ ^ 2) (ouMeasure a) ∧
      (∫ y, Real.exp (2 * (√R / 65) * |y - x₀|) * ‖k y‖ ^ 2 ∂(ouMeasure a)) ^ 2 ≤
        2 ^ 24 / R ^ 3 := by
  -- the unweighted row
  have hmul1 : ∀ h : 𝓗, mulOp (fun x => Real.exp (-(fun _ : ℝ => (0 : ℝ)) x))
      (Real.continuous_exp.measurable.comp zero_weight.cont.measurable.neg) (Real.exp_pos 0).le
      (exp_neg_bound (φ := fun _ => (0 : ℝ)) (B' := 0) (fun x => by simp)) h = h := by
    intro h
    apply Lp.ext
    filter_upwards [mulOp_ae (fun x => Real.exp (-(fun _ : ℝ => (0 : ℝ)) x))
      (Real.continuous_exp.measurable.comp zero_weight.cont.measurable.neg) (Real.exp_pos 0).le
      (exp_neg_bound (φ := fun _ => (0 : ℝ)) (B' := 0) (fun x => by simp)) h] with x hx
    rw [hx]; simp
  have hb0 : ∀ h : 𝓗, ‖conjRep ha (S h) x₀‖ ^ 4 ≤ 2 ^ 24 / R ^ 3 * ‖h‖ ^ 4 := by
    intro h
    have := weighted_point_bound hR haR hW hx₀ zero_weight (by simpa using hR.le) rfl
      (B' := 0) (fun x => by simp) h
    rwa [hmul1] at this
  obtain ⟨k, hk4, hk⟩ := point_kernel_row ha S (fun g => mem_formDomain_of_ouDomain ha ⟨S g, hS g⟩)
    hx₀ (by positivity) hb0
  refine ⟨k, hk4, hk, ?_⟩
  -- the truncated weights
  set c : ℝ := √R / 65 with hc
  have hc0 : 0 ≤ c := by positivity
  have hcR : 4225 * c ^ 2 ≤ R := by
    rw [hc, div_pow, Real.sq_sqrt hR.le]; linarith
  set A : ℝ := √(2 ^ 24 / R ^ 3) with hA
  have hbound : ∀ n : ℕ, ∫ y, Real.exp (2 * c * psi n (y - x₀)) * ‖k y‖ ^ 2 ∂(ouMeasure a) ≤ A ∧
      Integrable (fun y => Real.exp (2 * c * psi n (y - x₀)) * ‖k y‖ ^ 2) (ouMeasure a) := by
    intro n
    have hφ := psi_weight n x₀ hc0
    have hlow : ∀ x, -(c * ((n : ℝ) + 1)) ≤ -(c * psi n (x - x₀)) := fun x => by
      have := psi_le n (x - x₀)
      nlinarith
    have hφ0 : -(c * psi n (x₀ - x₀)) = 0 := by rw [sub_self, psi_zero]; ring
    set M : 𝓗 →L[ℂ] 𝓗 := mulOp (fun x => Real.exp (-(fun y => -(c * psi n (y - x₀))) x))
      (Real.continuous_exp.measurable.comp hφ.cont.measurable.neg) (Real.exp_pos _).le
      (exp_neg_bound hlow) with hM
    have hpt : ∀ h, ‖inner ℂ (M k) h‖ ^ 4 ≤ 2 ^ 24 / R ^ 3 * ‖h‖ ^ 4 := by
      intro h
      have := weighted_point_bound hR haR hW hx₀ hφ hcR hφ0 hlow h
      rwa [hk, ← inner_mulOp_left] at this
    have hMk := hpt (M k)
    rw [inner_self_ofReal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hMk
    have hMk4 : ‖M k‖ ^ 4 ≤ 2 ^ 24 / R ^ 3 := by
      rcases (norm_nonneg (M k)).eq_or_lt with h0 | hpos
      · rw [← h0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        positivity
      · have hp : 0 < ‖M k‖ ^ 4 := by positivity
        have e : (‖M k‖ ^ 2) ^ 4 = ‖M k‖ ^ 4 * ‖M k‖ ^ 4 := by ring
        rw [e] at hMk
        exact le_of_mul_le_mul_right (by linarith) hp
    have hnorm : ‖M k‖ ^ 2 = ∫ y, Real.exp (2 * c * psi n (y - x₀)) * ‖k y‖ ^ 2 ∂(ouMeasure a) := by
      rw [hM, norm_mulOp_sq]
      congr 1; funext y
      rw [← Real.exp_nat_mul]
      push_cast; ring_nf
    have hint : Integrable (fun y => Real.exp (2 * c * psi n (y - x₀)) * ‖k y‖ ^ 2) (ouMeasure a) := by
      have hk2 := integrable_sq_of_memLp (Lp.memLp k)
      refine (hk2.const_mul (Real.exp (2 * c * ((n : ℝ) + 1)))).mono' ?_ (ae_of_all _ fun y => ?_)
      · exact (Real.continuous_exp.comp (continuous_const.mul ((continuous_psi n).comp
          (continuous_id.sub continuous_const)))).aestronglyMeasurable.mul
          hk2.aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by
          have := psi_le n (y - x₀); nlinarith)) (sq_nonneg _)
    refine ⟨?_, hint⟩
    rw [← hnorm, hA]
    rw [Real.le_sqrt (sq_nonneg _) (by positivity)]
    calc (‖M k‖ ^ 2) ^ 2 = ‖M k‖ ^ 4 := by ring
      _ ≤ _ := hMk4
  have hlim : ∀ y, Tendsto (fun n => Real.exp (2 * c * psi n (y - x₀)) * ‖k y‖ ^ 2) atTop
      (𝓝 (Real.exp (2 * (√R / 65) * |y - x₀|) * ‖k y‖ ^ 2)) := by
    intro y
    have := ((Real.continuous_exp.tendsto _).comp ((tendsto_psi (y - x₀)).const_mul (2 * c))).mul_const
      (‖k y‖ ^ 2)
    simpa [hc, Function.comp] using this
  have hGm : AEStronglyMeasurable (fun y => Real.exp (2 * (√R / 65) * |y - x₀|) * ‖k y‖ ^ 2)
      (ouMeasure a) :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_abs.comp
      (continuous_id.sub continuous_const)))).aestronglyMeasurable).mul
        (integrable_sq_of_memLp (Lp.memLp k)).aestronglyMeasurable
  obtain ⟨hGi, hGA⟩ := fatou_bound (A := A)
    (fun n y => by positivity) (fun n => (hbound n).2) (fun n => (hbound n).1) hlim hGm
  refine ⟨hGi, ?_⟩
  have hG0 : 0 ≤ ∫ y, Real.exp (2 * (√R / 65) * |y - x₀|) * ‖k y‖ ^ 2 ∂(ouMeasure a) :=
    integral_nonneg fun y => by positivity
  calc _ ≤ A ^ 2 := pow_le_pow_left₀ hG0 hGA 2
    _ = 2 ^ 24 / R ^ 3 := by rw [hA, Real.sq_sqrt (by positivity)]

end Abstract

/-! ### The weighted point bound and the rows -/

section Rows

variable {a : ℝ} {ha : 0 < a} {ν : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {V : ℝ → ℝ}
  {hV : Measurable V} {K : ℝ} {hK0 : 0 ≤ K} {hK : ∀ x, |V x| ≤ K} {μ : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)
local notation "𝐓" => commonOp ha hν1 hν2 V hV hK0 hK

/-- **The weighted energy bounds in `L²` form**: in the setting of M2,
`∫m|v|² ≤ 1024F²/|z|²` and `∫m|v'|² ≤ 2048F²/|z|`, `F² = ∫e^{2φ}|(z - T)u|²`. -/
theorem agmon_weighted_bounds (hVμ : ∀ x, V x ≤ μ) (hμa : μ ≤ a) {z : ℂ}
    (hz : -(11 / 20 * ‖z‖) ≤ z.re) (hzR : 10 * a ≤ ‖z‖) {φ φ' : ℝ → ℝ} {L B : ℝ}
    (hφ : AgmonWeight φ φ' L B) (hLz : 4225 * L ^ 2 ≤ ‖z‖) (u : ouDomain ha) :
    ∫ x, ‖wfun φ (ouRep ha (u : 𝓗)) x‖ ^ 2 ∂(ouMeasure a) ≤ 1024 / ‖z‖ ^ 2 *
        ∫ x, Real.exp (2 * φ x) * ‖(z • (u : 𝓗) - 𝐓 u : 𝓗) x‖ ^ 2 ∂(ouMeasure a) ∧
      ∫ x, ‖wfunD φ φ' (ouRep ha (u : 𝓗)) (ouRepD ha u) x‖ ^ 2 ∂(ouMeasure a) ≤ 2048 / ‖z‖ *
        ∫ x, Real.exp (2 * φ x) * ‖(z • (u : 𝓗) - 𝐓 u : 𝓗) x‖ ^ 2 ∂(ouMeasure a) := by
  have hzpos : 0 < ‖z‖ := by nlinarith
  have h := agmon_weighted_energy (hν1 := hν1) (hν2 := hν2) (hV := hV) (hK0 := hK0) (hK := hK) hVμ hμa hz
    hzR hφ hLz u
  set D := ∫ x, ‖wfunD φ φ' (ouRep ha (u : 𝓗)) (ouRepD ha u) x‖ ^ 2 ∂(ouMeasure a)
  set M := ∫ x, ‖(x : ℂ) * wfun φ (ouRep ha (u : 𝓗)) x‖ ^ 2 ∂(ouMeasure a)
  set P := ∫ x, (μ - V x) * ‖wfun φ (ouRep ha (u : 𝓗)) x‖ ^ 2 ∂(ouMeasure a)
  set S := ∫ x, ‖wfun φ (ouRep ha (u : 𝓗)) x‖ ^ 2 ∂(ouMeasure a)
  set F2 := ∫ x, Real.exp (2 * φ x) * ‖(z • (u : 𝓗) - 𝐓 u : 𝓗) x‖ ^ 2 ∂(ouMeasure a)
  have hD0 : 0 ≤ D := integral_nonneg fun x => sq_nonneg _
  have hM0 : 0 ≤ M := integral_nonneg fun x => sq_nonneg _
  have hP0 : 0 ≤ P := integral_nonneg fun x =>
    mul_nonneg (by linarith [hVμ x]) (sq_nonneg _)
  have hS0 : 0 ≤ S := integral_nonneg fun x => sq_nonneg _
  have h1ν : 0 ≤ (1 - ν) * (a ^ 2 / 2) * M := by
    have : 0 ≤ 1 - ν := by linarith
    positivity
  constructor
  · have h2 : ‖z‖ * S ≤ 1024 / ‖z‖ * F2 := by nlinarith
    calc S = (‖z‖ * S) / ‖z‖ := by field_simp
      _ ≤ (1024 / ‖z‖ * F2) / ‖z‖ := div_le_div_of_nonneg_right h2 hzpos.le
      _ = 1024 / ‖z‖ ^ 2 * F2 := by field_simp
  · have h2 : ν * D ≤ 1024 / ‖z‖ * F2 := by nlinarith
    have h3 : 1 / 2 * D ≤ ν * D := mul_le_mul_of_nonneg_right hν1 hD0
    have e : 2048 / ‖z‖ * F2 = 2 * (1024 / ‖z‖ * F2) := by ring
    rw [e]; linarith

/-- **The inverse has the weighted energy bounds** (M2 in the form used for kernels). -/
theorem weightedBounds_inv (hVμ : ∀ x, V x ≤ μ) (hμa : μ ≤ a) {z : ℂ}
    (hz : -(11 / 20 * ‖z‖) ≤ z.re) (hzR : 10 * a ≤ ‖z‖) (Φ : 𝓗 →L[ℂ] 𝓗)
    (hm : ∀ g, Φ g ∈ ouDomain ha) (hΦ : ∀ g, z • Φ g - 𝐓 ⟨Φ g, hm g⟩ = g) :
    WeightedBounds ha Φ hm ‖z‖ := by
  intro φ φ' L B hφ hLz g
  have h := agmon_weighted_bounds (hν1 := hν1) (hν2 := hν2) (hV := hV) (hK0 := hK0) (hK := hK) hVμ hμa hz
    hzR hφ hLz ⟨Φ g, hm g⟩
  have e : (z • ((⟨Φ g, hm g⟩ : ouDomain ha) : 𝓗) - 𝐓 ⟨Φ g, hm g⟩ : 𝓗) = g := hΦ g
  rw [e] at h
  exact h

/-- **M4, the weighted rows** (equation `agmonv4:row-column`, rows): for `V ≤ μ ≤ a`, `z` in the
sector with `|z| ≥ 10a`, and the inverse `Φ_z`, at every `x₀ ≥ 0` the kernel row `k_{x₀}`
(`√m(x₀)(Φ_zg)^(x₀) = ⟨k_{x₀}, g⟩`) satisfies `‖k_{x₀}‖⁴ ≤ 2²⁴/R³` and
`(∫e^{2c√R|y - x₀|}|k_{x₀}(y)|²m(y)dy)² ≤ 2²⁴/R³`, `c = 1/65`, `R = |z|`; i.e.
`‖e^{c√R|· - x₀|}Φ̂_z(x₀, ·)‖₂ ≤ 2⁶R^{-3/4}`. -/
theorem weighted_row (hVμ : ∀ x, V x ≤ μ) (hμa : μ ≤ a) {z : ℂ}
    (hz : -(11 / 20 * ‖z‖) ≤ z.re) (hzR : 10 * a ≤ ‖z‖) (Φ : 𝓗 →L[ℂ] 𝓗)
    (hm : ∀ g, Φ g ∈ ouDomain ha) (hΦ : ∀ g, z • Φ g - 𝐓 ⟨Φ g, hm g⟩ = g) {x₀ : ℝ}
    (hx₀ : 0 ≤ x₀) :
    ∃ k : 𝓗, ‖k‖ ^ 4 ≤ 2 ^ 24 / ‖z‖ ^ 3 ∧ (∀ g, conjRep ha (Φ g) x₀ = inner ℂ k g) ∧
      Integrable (fun y => Real.exp (2 * (√‖z‖ / 65) * |y - x₀|) * ‖k y‖ ^ 2) (ouMeasure a) ∧
      (∫ y, Real.exp (2 * (√‖z‖ / 65) * |y - x₀|) * ‖k y‖ ^ 2 ∂(ouMeasure a)) ^ 2 ≤
        2 ^ 24 / ‖z‖ ^ 3 := by
  have hzpos : 0 < ‖z‖ := by nlinarith
  exact row_of_weighted hzpos hzR (weightedBounds_inv (hν1 := hν1) (hν2 := hν2) (hK0 := hK0)
    (hK := hK) hVμ hμa hz hzR Φ hm hΦ) hx₀

end Rows

end ThermoBlowup.AgmonScalar
