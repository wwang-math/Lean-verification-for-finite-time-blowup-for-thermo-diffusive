/-
Copyright (c) 2026. All rights reserved.

**Lemma `highv4:inverse` (the common-weight high-frequency inverse) for the constructed family.**

At the matching zero, for all large `β`, uniformly in `ν ∈ [1/2, 1]`, the coupled linearization
`𝓛 = diag(𝒜_ν, 𝒜₁) + [[μ - E, -Ef], [ν⁻¹E, ν⁻¹Ef]]` on `X = H²` (built as a `CoupledProfile` with
`‖E‖_∞, ‖Ef‖_∞ ≤ 73P²`, `μ ≤ 73P²` from Lemma `highv4:coefficients`) satisfies, for `z = σ + iτ`
with `R = |τ| ≥ 3600P²`, `|σ| ≤ R/4`: `z - 𝓛` is invertible, `‖R(z)‖ ≤ 8/R`, the derivative
energies are `O(‖g‖²/R)` (`coupled_high_bounds`), and `‖R(z)g‖_Y ≤ CP^{1/2}R^{-3/4}‖g‖`: on
`I_M` the weight obeys `m^{-1/2} = e^{ax²/4} ≤ 3√P` (from `e^{a/2} ≤ P`, `x - 1 ≤ (M log P +
|c₀|)/P` and `a(M log P + |c₀|) ≤ P`), so the pointwise bound `|√m ŷ|⁴ ≤ 73728‖g‖⁴/R³`
(`coupled_high_mixed`) gives `|ŷ| ≤ 51√P R^{-3/4}‖g‖`; and `a^{-1/4}‖√E u‖ ≤ 9P·8‖g‖/R ≤
72√P R^{-3/4}‖g‖` since `R ≥ P²`.
-/
import ThermoBlowup.HighCoeffStated
import ThermoBlowup.HighInverse
import ThermoBlowup.ColdRegionEdge
import ThermoBlowup.RieszProj

open MeasureTheory Set Filter Topology Real

namespace ThermoBlowup

/-- `(R^{1/4})⁴ = R`. -/
lemma rpow_quarter_pow_four {R : ℝ} (hR : 0 ≤ R) : (R ^ (1 / 4 : ℝ)) ^ 4 = R := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hR]; norm_num

/-- `R^{-3/4} = (R^{1/4})^{-3}`. -/
lemma rpow_neg_three_quarters {R : ℝ} (hR : 0 ≤ R) :
    R ^ (-(3 / 4 : ℝ)) = ((R ^ (1 / 4 : ℝ)) ^ 3)⁻¹ := by
  rw [Real.rpow_neg hR, ← Real.rpow_natCast, ← Real.rpow_mul hR]; norm_num

/-- From `c⁴ ≤ 73728G⁴/R³`: `c ≤ 17GR^{-3/4}`. -/
lemma fourth_root_bound {c G R : ℝ} (hc : 0 ≤ c) (hG : 0 ≤ G) (hR : 0 < R)
    (h : c ^ 4 ≤ 73728 * G ^ 4 / R ^ 3) : c ≤ 17 * G * R ^ (-(3 / 4 : ℝ)) := by
  set s := R ^ (1 / 4 : ℝ) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hR _
  have hs4 : s ^ 4 = R := rpow_quarter_pow_four hR.le
  rw [rpow_neg_three_quarters hR.le, ← hs]
  have hR3 : R ^ 3 = (s ^ 3) ^ 4 := by rw [← hs4]; ring
  rw [hR3] at h
  have h1 : (c * s ^ 3) ^ 4 ≤ (17 * G) ^ 4 := by
    have hs3 : 0 < (s ^ 3) ^ 4 := by positivity
    rw [le_div_iff₀ hs3] at h
    have e : (c * s ^ 3) ^ 4 = c ^ 4 * (s ^ 3) ^ 4 := by ring
    rw [e]
    have : 73728 * G ^ 4 ≤ (17 * G) ^ 4 := by
      have : (17 * G) ^ 4 = 83521 * G ^ 4 := by ring
      rw [this]; nlinarith [pow_nonneg hG 4]
    linarith
  have h2 : c * s ^ 3 ≤ 17 * G :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (4 : ℕ) ≠ 0)).mp h1
  rw [mul_comm (17 * G), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact h2

/-- `P/R ≤ √P R^{-3/4}` once `R ≥ P²`. -/
lemma div_le_sqrt_rpow {P R : ℝ} (hP : 0 < P) (hR : P ^ 2 ≤ R) :
    P / R ≤ √P * R ^ (-(3 / 4 : ℝ)) := by
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  set s := R ^ (1 / 4 : ℝ) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hR0 _
  have hs4 : s ^ 4 = R := rpow_quarter_pow_four hR0.le
  rw [rpow_neg_three_quarters hR0.le, ← hs]
  -- `√P ≤ s` since `P² ≤ s⁴`
  have hPs : √P ≤ s := by
    have h1 : (√P) ^ 4 ≤ s ^ 4 := by
      have : (√P) ^ 4 = P ^ 2 := by
        have := Real.sq_sqrt hP.le
        calc (√P) ^ 4 = ((√P) ^ 2) ^ 2 := by ring
          _ = P ^ 2 := by rw [this]
      rw [this, hs4]; exact hR
    exact (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) hs0.le (by norm_num : (4 : ℕ) ≠ 0)).mp h1
  rw [← hs4, div_le_iff₀ (by positivity)]
  have hsP := Real.mul_self_sqrt hP.le
  have hsq : 0 ≤ √P := Real.sqrt_nonneg _
  -- `P ≤ √P · s` and multiply by `s³`
  have h1 : P ≤ √P * s := by nlinarith
  have e : √P * (s ^ 3)⁻¹ * s ^ 4 = √P * s := by field_simp
  rw [e]; exact h1

/-- On `I_M` (with `P ≥ 16M² + 2|c₀|`): `x - 1 ≤ (M log P + |c₀|)/P ≤ 1`. -/
lemma IM_sub_one_le {M P x : ℝ} (hM : 0 < M) (hP : 16 * M ^ 2 + 2 * |innerC0| ≤ P)
    (hx : |innerC0 + P * (x - 1)| ≤ M * log P) :
    x - 1 ≤ (M * log P + |innerC0|) / P ∧ (M * log P + |innerC0|) / P ≤ 1 := by
  have hP0 : 0 < P := by nlinarith [abs_nonneg innerC0]
  have hMl := log_mul_le_half hM (by linarith [abs_nonneg innerC0] : 16 * M ^ 2 ≤ P)
  have hc0 : |innerC0| ≤ P / 2 := by nlinarith [sq_nonneg M]
  constructor
  · rw [le_div_iff₀ hP0]
    have h1 := (abs_le.mp hx).2
    have h2 := neg_abs_le innerC0
    nlinarith
  · rw [div_le_one hP0]; linarith

/-- `m(x)^{-1/2} = e^{ax²/4} ≤ e·e^{a/4}` for `0 ≤ x ≤ 1 + t`, `0 ≤ t ≤ 1`, `at ≤ 1`. -/
lemma exp_quarter_IM_le {a x t : ℝ} (ha : 0 ≤ a) (hx0 : 0 ≤ x) (hx : x ≤ 1 + t) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (hat : a * t ≤ 1) : exp (a * x ^ 2 / 4) ≤ exp 1 * exp (a / 4) := by
  rw [← exp_add]; apply exp_le_exp.mpr
  have hx2 : x ^ 2 ≤ (1 + t) ^ 2 := pow_le_pow_left₀ hx0 hx 2
  have h3 : (1 + t) ^ 2 ≤ 1 + 3 * t := by nlinarith
  have : a * x ^ 2 ≤ a * (1 + 3 * t) := mul_le_mul_of_nonneg_left (hx2.trans h3) ha
  nlinarith


variable {K K' : ℝ → ℝ → ℝ}

namespace AsmFacts

variable {β ν : ℝ} {y : V5}

/-- `log P_* ≤ a` (from `P_* ≤ 4√a e^{a/2}`). -/
lemma log_P_le_a (F : AsmFacts K K' β ν y) : log (Pstar y.2.2.2.1) ≤ y.2.2.2.1 := by
  set a := y.2.2.2.1 with hadef
  have ha := F.ha
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < Pstar a := F.Pb_pos
  have hP4 := (Pstar_bounds (by linarith : (1 : ℝ) ≤ a)).2
  have hlog : log (Pstar a) ≤ log (4 * √a) + a / 2 := by
    calc log (Pstar a) ≤ log (4 * √a * exp (a / 2)) := Real.log_le_log hP0 hP4
      _ = log (4 * √a) + a / 2 := by
          rw [Real.log_mul (by positivity) (exp_pos _).ne', Real.log_exp]
  have h4 : log (4 * √a) ≤ 4 * √a - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h8 : 8 ≤ √a := (Real.le_sqrt (by norm_num) ha0.le).mpr (by nlinarith)
  have hsa : √a * √a = a := Real.mul_self_sqrt ha0.le
  have : 4 * √a ≤ a / 2 := by nlinarith
  linarith

/-- `e^{a/2} ≤ P_*`. -/
lemma exp_half_le_P (F : AsmFacts K K' β ν y) : exp (y.2.2.2.1 / 2) ≤ Pstar y.2.2.2.1 := by
  have ha := F.ha
  have h := (Pstar_bounds (by linarith : (1 : ℝ) ≤ y.2.2.2.1)).1
  have hs : 1 ≤ √y.2.2.2.1 := by rw [Real.one_le_sqrt]; linarith
  have := mul_le_mul_of_nonneg_right hs (exp_pos (y.2.2.2.1 / 2)).le
  linarith

/-- `a(M log P + |c₀|)/P ≤ 1` once `a² ≥ 384(M + |c₀|)`. -/
lemma a_t_le (F : AsmFacts K K' β ν y) {M : ℝ} (hM : 0 < M)
    (hMa : 384 * (M + |innerC0|) ≤ y.2.2.2.1 ^ 2) :
    y.2.2.2.1 * ((M * log (Pstar y.2.2.2.1) + |innerC0|) / Pstar y.2.2.2.1) ≤ 1 := by
  set a := y.2.2.2.1 with hadef
  have ha := F.ha
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < Pstar a := F.Pb_pos
  have hlog := F.log_P_le_a
  have h4 := Pstar_ge_pow4 (by linarith : (1 : ℝ) ≤ a)
  have hc := abs_nonneg innerC0
  rw [mul_div_assoc', div_le_one hP0]
  have h1 : a * (M * log (Pstar a) + |innerC0|) ≤ (M + |innerC0|) * a ^ 2 := by
    have : M * log (Pstar a) ≤ M * a := mul_le_mul_of_nonneg_left hlog hM.le
    have h2 : |innerC0| ≤ |innerC0| * a := le_mul_of_one_le_right hc (by linarith)
    nlinarith
  have h2 : (M + |innerC0|) * a ^ 2 ≤ a ^ 4 / 384 := by
    have := mul_le_mul_of_nonneg_right hMa (sq_nonneg a)
    have e : a ^ 4 / 384 = a ^ 2 * a ^ 2 / 384 := by ring
    rw [e]; linarith
  linarith

/-- **`m(x)^{-1/2} ≤ 3√P_*` on `I_M`**. -/
lemma mInv_IM_le (F : AsmFacts K K' β ν y) {M : ℝ} (hM : 0 < M)
    (hPM2 : 16 * M ^ 2 + 2 * |innerC0| ≤ Pstar y.2.2.2.1)
    (hMa : 384 * (M + |innerC0|) ≤ y.2.2.2.1 ^ 2) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : |innerC0 + Pstar y.2.2.2.1 * (x - 1)| ≤ M * log (Pstar y.2.2.2.1)) :
    exp (y.2.2.2.1 * x ^ 2 / 4) ≤ 3 * √(Pstar y.2.2.2.1) := by
  set a := y.2.2.2.1 with hadef
  set P := Pstar a with hPdef
  have ha := F.ha
  have hP0 : 0 < P := F.Pb_pos
  obtain ⟨h1, h2⟩ := IM_sub_one_le hM hPM2 hx
  have hlogP : 0 ≤ log P := Real.log_nonneg (by linarith [F.hPb])
  have ht0 : 0 ≤ (M * log P + |innerC0|) / P := by
    have := abs_nonneg innerC0; positivity
  have hat := F.a_t_le hM hMa
  have hq := exp_quarter_IM_le (by linarith : (0 : ℝ) ≤ a) hx0 (by linarith) ht0 h2 hat
  have hea : exp (a / 4) ≤ √P := by
    have e : exp (a / 4) = √(exp (a / 2)) := by
      rw [show a / 2 = a / 4 + a / 4 by ring, Real.exp_add, Real.sqrt_mul_self (exp_pos _).le]
    rw [e]; exact Real.sqrt_le_sqrt F.exp_half_le_P
  have he3 : exp (1 : ℝ) ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  calc exp (a * x ^ 2 / 4) ≤ exp 1 * exp (a / 4) := hq
    _ ≤ 3 * √P := mul_le_mul he3 hea (exp_pos _).le (by norm_num)


set_option maxHeartbeats 4000000 in
/-- **Lemma `highv4:inverse` at an assembled profile**: the coupled linearization `𝓛` with
`E = e^w`, `Ef`, `μ` (continued by their value at `0` to `x < 0`, irrelevant on `(0, ∞)`) has, for
`z = σ + iτ`, `R = |τ| ≥ 3600P_*²`, `|σ| ≤ R/4`: `z - 𝓛` invertible, `‖R(z)‖ ≤ 8/R`, the
derivative energies `≤ 256‖g‖²/R`, `≤ 32‖g‖²/R`, and the `Y`-norm components
`sup_{I_M}|R(z)g| ≤ 51√P_* R^{-3/4}‖g‖`, `a^{-1/4}‖√E (R(z)g)_u‖ ≤ 72√P_* R^{-3/4}‖g‖`. -/
lemma hi_main (F : AsmFacts K K' β ν y) (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (ha : 0 < y.2.2.2.1)
    (hco : ∀ ξ, 0 ≤ ξ → exp (asmW K K' β ν y ξ) + exp (asmW K K' β ν y ξ) * asmF K K' β ν y ξ +
      mMu K ν y.2.2.2.1 y.2.2.1 ≤ 73 * Pstar y.2.2.2.1 ^ 2) {M : ℝ} (hM : 0 < M)
    (hPM2 : 16 * M ^ 2 + 2 * |innerC0| ≤ Pstar y.2.2.2.1)
    (hMa : 384 * (M + |innerC0|) ≤ y.2.2.2.1 ^ 2) :
    ∃ (Pr : CoupledProfile) (SE : Mult),
      Pr.E = profE K K' β ν y ∧
      (∀ x, Pr.F x = profE K K' β ν y x * asmF K K' β ν y (max x 0)) ∧
      Pr.μ = mMu K ν y.2.2.2.1 y.2.2.1 ∧
      (∀ x, SE.f x = √(profE K K' β ν y x)) ∧
      ∃ R : ℂ → (Lp ℂ 2 (ouMeasure y.2.2.2.1) × Lp ℂ 2 (ouMeasure y.2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure y.2.2.2.1) × Lp ℂ 2 (ouMeasure y.2.2.2.1)),
        IsResolventOn (coupledLin ha hν.1 hν.2 Pr.Vm Pr.Bm
            (Pr.Cm (lt_of_lt_of_le (by norm_num) hν.1))
            (Pr.Rm (lt_of_lt_of_le (by norm_num) hν.1)))
          (nonEig (coupledLin ha hν.1 hν.2 Pr.Vm Pr.Bm
            (Pr.Cm (lt_of_lt_of_le (by norm_num) hν.1))
            (Pr.Rm (lt_of_lt_of_le (by norm_num) hν.1)))) R ∧
        ∀ z : ℂ, 3600 * Pstar y.2.2.2.1 ^ 2 ≤ |z.im| → |z.re| ≤ |z.im| / 4 →
          z ∈ nonEig (coupledLin ha hν.1 hν.2 Pr.Vm Pr.Bm
            (Pr.Cm (lt_of_lt_of_le (by norm_num) hν.1))
            (Pr.Rm (lt_of_lt_of_le (by norm_num) hν.1))) ∧
          ‖R z‖ ≤ 8 / |z.im| ∧
          ∀ g : Lp ℂ 2 (ouMeasure y.2.2.2.1) × Lp ℂ 2 (ouMeasure y.2.2.2.1),
            formNormSq ha (R z g).1 ≤ 256 * ‖g‖ ^ 2 / |z.im| ∧
            formNormSq ha (R z g).2 ≤ 32 * ‖g‖ ^ 2 / |z.im| ∧
            (∀ x, 0 ≤ x → |innerC0 + Pstar y.2.2.2.1 * (x - 1)| ≤ M * log (Pstar y.2.2.2.1) →
              ‖ouRep ha (R z g).1 x‖ ≤ 51 * √(Pstar y.2.2.2.1) * |z.im| ^ (-(3 / 4 : ℝ)) * ‖g‖ ∧
              ‖ouRep ha (R z g).2 x‖ ≤ 51 * √(Pstar y.2.2.2.1) * |z.im| ^ (-(3 / 4 : ℝ)) * ‖g‖) ∧
            y.2.2.2.1 ^ (-(1 / 4 : ℝ)) * ‖SE.op (R z g).1‖ ≤
              72 * √(Pstar y.2.2.2.1) * |z.im| ^ (-(3 / 4 : ℝ)) * ‖g‖ := by
  set P := Pstar y.2.2.2.1 with hPdef
  have hP0 : 0 < P := F.Pb_pos
  have hP1 : 1 ≤ P := by linarith [F.hPb]
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν.1
  have hμ0 := F.hμ.1
  have hcW : ContinuousOn (asmW K K' β ν y) (Ici 0) := fun x hx =>
    (F.ode x hx).2.2.1.continuousAt.continuousWithinAt
  have hcf : ContinuousOn (asmF K K' β ν y) (Ici 0) := fun x hx =>
    (F.ode x hx).1.continuousAt.continuousWithinAt
  have hmax : Continuous (fun x : ℝ => max x 0) := continuous_id.max continuous_const
  have hmaxI : ∀ x : ℝ, max x 0 ∈ Ici (0 : ℝ) := fun x => le_max_right x 0
  have hEc : Continuous (profE K K' β ν y) := by
    have : Continuous (fun x => exp (asmW K K' β ν y (max x 0))) :=
      Real.continuous_exp.comp (hcW.comp_continuous hmax hmaxI)
    exact this
  have hFc : Continuous (fun x => profE K K' β ν y x * asmF K K' β ν y (max x 0)) :=
    hEc.mul (hcf.comp_continuous hmax hmaxI)
  have hEb : ∀ x, profE K K' β ν y x ≤ 73 * P ^ 2 := by
    intro x
    have h := hco (max x 0) (le_max_right x 0)
    have := mul_pos (exp_pos (asmW K K' β ν y (max x 0))) (F.fpos (max x 0) (le_max_right x 0))
    show exp (asmW K K' β ν y (max x 0)) ≤ 73 * P ^ 2
    linarith
  have hFb : ∀ x, profE K K' β ν y x * asmF K K' β ν y (max x 0) ≤ 73 * P ^ 2 := by
    intro x
    have h := hco (max x 0) (le_max_right x 0)
    have := exp_pos (asmW K K' β ν y (max x 0))
    show exp (asmW K K' β ν y (max x 0)) * asmF K K' β ν y (max x 0) ≤ 73 * P ^ 2
    linarith
  have hF0 : ∀ x, 0 ≤ profE K K' β ν y x * asmF K K' β ν y (max x 0) := fun x =>
    mul_nonneg (profE_nonneg K K' β ν y x) (F.fpos (max x 0) (le_max_right x 0)).le
  let Pr : CoupledProfile := ⟨profE K K' β ν y,
    fun x => profE K K' β ν y x * asmF K K' β ν y (max x 0), mMu K ν y.2.2.2.1 y.2.2.1,
    hEc.measurable, hFc.measurable, 73 * P ^ 2, 73 * P ^ 2, profE_nonneg K K' β ν y, hEb, hF0, hFb⟩
  let SE : Mult := ⟨fun x => √(profE K K' β ν y x), hEc.measurable.sqrt, √(73 * P ^ 2),
    Real.sqrt_nonneg _, fun x => by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (hEb x)⟩
  obtain ⟨R, H, -, -, -⟩ := coupled_resolvent ha hν.1 hν.2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
  refine ⟨Pr, SE, rfl, fun x => rfl, rfl, fun x => rfl, R, H, fun z hz hσ => ?_⟩
  -- the threshold
  have hμ73 : mMu K ν y.2.2.2.1 y.2.2.1 ≤ 73 * P ^ 2 := by
    have h := hco 0 le_rfl
    have := mul_pos (exp_pos (asmW K K' β ν y 0)) (F.fpos 0 le_rfl)
    have := exp_pos (asmW K K' β ν y 0)
    linarith
  have haP : y.2.2.2.1 ≤ P := by
    have := F.a_le_half_Z; have := F.Pb_ge_Z; have := F.Z_ge; linarith
  have hνi : ν⁻¹ ≤ 2 := (inv_le_comm₀ hν0 (by norm_num)).mpr (by linarith [hν.1])
  have hK : 4 * (Pr.Vm.K + y.2.2.2.1 / 4 + 2 * (Pr.Bm.K + (Pr.Cm hν0).K + (Pr.Rm hν0).K)) ≤
      3600 * P ^ 2 := by
    have e1 : Pr.Vm.K = |mMu K ν y.2.2.2.1 y.2.2.1| + 73 * P ^ 2 := rfl
    have e2 : Pr.Bm.K = 73 * P ^ 2 := rfl
    have e3 : (Pr.Cm hν0).K = ν⁻¹ * (73 * P ^ 2) := rfl
    have e4 : (Pr.Rm hν0).K = ν⁻¹ * (73 * P ^ 2) := rfl
    rw [e1, e2, e3, e4, abs_of_pos hμ0]
    have h1 : ν⁻¹ * (73 * P ^ 2) ≤ 2 * (73 * P ^ 2) :=
      mul_le_mul_of_nonneg_right hνi (by positivity)
    have h2 : P ≤ P ^ 2 := by nlinarith
    linarith
  have hth := hK.trans hz
  have hR0 : 0 < |z.im| := lt_of_lt_of_le (by positivity) hz
  have hRP : P ^ 2 ≤ |z.im| := le_trans (by nlinarith) hz
  obtain ⟨hne, hn, hD⟩ := coupled_high_bounds ha hν.1 hν.2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
    H hth hσ
  refine ⟨hne, hn, fun g => ⟨(hD g).1, (hD g).2, fun x hx hxI => ?_, ?_⟩⟩
  · -- `sup_{I_M}|R(z)g| ≤ 51√P R^{-3/4}‖g‖`
    have hmx := coupled_high_mixed ha hν.1 hν.2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) H hth hσ g hx
    have hm := F.mInv_IM_le hM hPM2 hMa hx hxI
    have key : ∀ u : Lp ℂ 2 (ouMeasure y.2.2.2.1),
        ‖conjRep ha u x‖ ^ 4 ≤ 73728 * ‖g‖ ^ 4 / |z.im| ^ 3 →
        ‖ouRep ha u x‖ ≤ 51 * √P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖g‖ := by
      intro u hu
      have h1 := fourth_root_bound (norm_nonneg _) (norm_nonneg g) hR0 hu
      have e : ‖conjRep ha u x‖ = exp (-(y.2.2.2.1 * x ^ 2) / 4) * ‖ouRep ha u x‖ := by
        unfold conjRep
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      have hinv : exp (y.2.2.2.1 * x ^ 2 / 4) * exp (-(y.2.2.2.1 * x ^ 2) / 4) = 1 := by
        rw [← Real.exp_add, show y.2.2.2.1 * x ^ 2 / 4 + -(y.2.2.2.1 * x ^ 2) / 4 = 0 by ring,
          Real.exp_zero]
      have e2 : ‖ouRep ha u x‖ = exp (y.2.2.2.1 * x ^ 2 / 4) * ‖conjRep ha u x‖ := by
        rw [e, ← mul_assoc, hinv, one_mul]
      rw [e2]
      have hr0 : 0 ≤ |z.im| ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg (abs_nonneg _) _
      calc exp (y.2.2.2.1 * x ^ 2 / 4) * ‖conjRep ha u x‖
          ≤ (3 * √P) * (17 * ‖g‖ * |z.im| ^ (-(3 / 4 : ℝ))) :=
            mul_le_mul hm h1 (norm_nonneg _) (by positivity)
        _ = 51 * √P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖g‖ := by ring
    exact ⟨key _ hmx.1, key _ hmx.2⟩
  · -- `a^{-1/4}‖√E (R(z)g)_u‖ ≤ 72√P R^{-3/4}‖g‖`
    have ha1 : y.2.2.2.1 ^ (-(1 / 4 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [F.ha]) (by norm_num)
    have ha0' : 0 ≤ y.2.2.2.1 ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg ha.le _
    have hSE : ‖SE.op (R z g).1‖ ≤ √(73 * P ^ 2) * ‖(R z g).1‖ :=
      ((SE.op : Lp ℂ 2 (ouMeasure y.2.2.2.1) →L[ℂ] Lp ℂ 2 (ouMeasure y.2.2.2.1)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right SE.norm_op_le (norm_nonneg _))
    have h73 : √(73 * P ^ 2) ≤ 9 * P := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hP0.le]
      have : √(73 : ℝ) ≤ 9 := by
        rw [show (9 : ℝ) = √81 by rw [show (81 : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by norm_num)
      exact mul_le_mul_of_nonneg_right this hP0.le
    have hRg : ‖(R z g).1‖ ≤ 8 / |z.im| * ‖g‖ :=
      (norm_fst_le _).trans (((R z).le_opNorm g).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _)))
    have hdiv := div_le_sqrt_rpow hP0 hRP
    have hg0 := norm_nonneg g
    calc y.2.2.2.1 ^ (-(1 / 4 : ℝ)) * ‖SE.op (R z g).1‖
        ≤ 1 * ((9 * P) * (8 / |z.im| * ‖g‖)) :=
          mul_le_mul ha1 (hSE.trans (mul_le_mul h73 hRg (norm_nonneg _) (by positivity)))
            (norm_nonneg _) (by norm_num)
      _ = 72 * (P / |z.im|) * ‖g‖ := by ring
      _ ≤ 72 * (√P * |z.im| ^ (-(3 / 4 : ℝ))) * ‖g‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv (by norm_num)) hg0
      _ = 72 * √P * |z.im| ^ (-(3 / 4 : ℝ)) * ‖g‖ := by ring

end AsmFacts


set_option maxHeartbeats 4000000 in
/-- **Lemma `highv4:inverse` for the constructed family**: for any `M > 0`, for all sufficiently
large `β`, uniformly in `ν ∈ [1/2, 1]`, at the matching zero (`P = P_*(a)`), the coupled
linearization `𝓛 = diag(𝒜_ν, 𝒜₁) + B`, `B = [[μ - E, -Ef], [ν⁻¹E, ν⁻¹Ef]]` (`E = e^w`), realized
on `X = H²`, `H = L²((0, ∞), e^{-ax²/2})` (`coupledLin`), satisfies: for `z = σ + iτ` with
`R = |τ| ≥ C_*P²` (`C_* = 3600`) and `|σ| ≤ R/4` (equation `highv4:sector`), `z - 𝓛` is invertible
(`z` is not an eigenvalue and `R(z)` is the two-sided inverse), `‖R(z)‖ ≤ 8/R`, the derivative
energies of the components of `R(z)g` are `≤ 256‖g‖²/R`, `≤ 32‖g‖²/R` (equation `highv4:energy`),
and `‖R(z)g‖_Y ≤ CP^{1/2}R^{-3/4}‖g‖` (equation `highv4:mixed`): `|R(z)g| ≤ 51√P R^{-3/4}‖g‖` at
every point of `I_M = {|c₀ + P(x - 1)| ≤ M log P}` and `a^{-1/4}‖√E (R(z)g)_u‖ ≤
72√P R^{-3/4}‖g‖`. -/
theorem highv4_inverse_family (hF : ColdFamily K K') {M : ℝ} (hM : 0 < M) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν (hν : ν ∈ Icc (1 / 2 : ℝ) 1),
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile) (SE : Mult),
        Pr.E = profE K K' β ν (mZero K K' β ν) ∧
        (∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        Pr.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        (∀ x, SE.f x = √(profE K K' β ν (mZero K K' β ν) x)) ∧
        ∃ R : ℂ → (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)),
          IsResolventOn (coupledLin ha hν.1 hν.2 Pr.Vm Pr.Bm
              (Pr.Cm (lt_of_lt_of_le (by norm_num) hν.1))
              (Pr.Rm (lt_of_lt_of_le (by norm_num) hν.1)))
            (nonEig (coupledLin ha hν.1 hν.2 Pr.Vm Pr.Bm
              (Pr.Cm (lt_of_lt_of_le (by norm_num) hν.1))
              (Pr.Rm (lt_of_lt_of_le (by norm_num) hν.1)))) R ∧
          ∀ z : ℂ, 3600 * Pstar (mZero K K' β ν).2.2.2.1 ^ 2 ≤ |z.im| → |z.re| ≤ |z.im| / 4 →
            z ∈ nonEig (coupledLin ha hν.1 hν.2 Pr.Vm Pr.Bm
              (Pr.Cm (lt_of_lt_of_le (by norm_num) hν.1))
              (Pr.Rm (lt_of_lt_of_le (by norm_num) hν.1))) ∧
            ‖R z‖ ≤ 8 / |z.im| ∧
            ∀ g : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1),
              formNormSq ha (R z g).1 ≤ 256 * ‖g‖ ^ 2 / |z.im| ∧
              formNormSq ha (R z g).2 ≤ 32 * ‖g‖ ^ 2 / |z.im| ∧
              (∀ x, 0 ≤ x → |innerC0 + Pstar (mZero K K' β ν).2.2.2.1 * (x - 1)| ≤
                  M * log (Pstar (mZero K K' β ν).2.2.2.1) →
                ‖ouRep ha (R z g).1 x‖ ≤
                  51 * √(Pstar (mZero K K' β ν).2.2.2.1) * |z.im| ^ (-(3 / 4 : ℝ)) * ‖g‖ ∧
                ‖ouRep ha (R z g).2 x‖ ≤
                  51 * √(Pstar (mZero K K' β ν).2.2.2.1) * |z.im| ^ (-(3 / 4 : ℝ)) * ‖g‖) ∧
              (mZero K K' β ν).2.2.2.1 ^ (-(1 / 4 : ℝ)) * ‖SE.op (R z g).1‖ ≤
                72 * √(Pstar (mZero K K' β ν).2.2.2.1) * |z.im| ^ (-(3 / 4 : ℝ)) * ‖g‖ := by
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βR, hR⟩ := rel_facts hF
  obtain ⟨βH, hH⟩ := high_coefficients_family hF
  refine ⟨max (max βZ βR) (max βH (max (16 * M ^ 2 + 2 * |innerC0|)
    (exp (384 * (M + |innerC0|) + 6)))), fun β hβ ν hν => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβZ, hβR⟩, hβH, hβ16, hβe⟩ := hβ
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν hν
  obtain ⟨F, -⟩ := hR β hβR ν hν _ hy hy0
  obtain ⟨hco, -, -⟩ := hH β hβH ν hν
  have ha : 0 < (mZero K K' β ν).2.2.2.1 := by linarith [F.ha]
  have hβ0 : 0 < β := F.hβ
  have hPβ : β ≤ Pstar (mZero K K' β ν).2.2.2.1 := by
    have h1 := (abs_le.mp F.hPβ).1
    have h2 : β * 50000 ≤ β * (mZero K K' β ν).2.2.2.1 :=
      mul_le_mul_of_nonneg_left F.ha hβ0.le
    linarith
  have hMa : 384 * (M + |innerC0|) ≤ (mZero K K' β ν).2.2.2.1 ^ 2 := by
    have h1 : 384 * (M + |innerC0|) + 6 ≤ log β := by
      rw [← Real.exp_le_exp, Real.exp_log hβ0]; exact hβe
    have haβ := (abs_le.mp F.haβ).1
    have hll : log (log β) ≤ log β - 1 :=
      Real.log_le_sub_one_of_pos (by linarith [F.hlog])
    have ha1 : 1 ≤ (mZero K K' β ν).2.2.2.1 := by linarith [F.ha]
    have : 384 * (M + |innerC0|) ≤ (mZero K K' β ν).2.2.2.1 := by linarith
    nlinarith
  exact ⟨ha, F.hi_main hν ha hco hM (hβ16.trans hPβ) hMa⟩

end ThermoBlowup
