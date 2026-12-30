/-
Copyright (c) 2026. All rights reserved.

# Lemma `burnlowv4:scalar`, the `√E` local rows, for the constructed family

For fixed `ν ∈ [1/2, 1)`, `0 < ρ ≤ 1/32`, `M ≥ 0` and all large `β`, uniformly on the circle
`Γ_ρ = {|z| = ρa}` and the logarithmic strip `I_M = {|η| ≤ M log P}`:
`sup_{I_M}|Φ_z√E h| ≤ Ca‖h‖_X` (`burnlowv4_local_SE_family`, the `√E` half of equation
`burnlowv4:local`). The window is `Z = K_W log P`, `K_W = K_N + M + 30`, with the profile facts of
`family_scale_data` (`q_β ≥ 1/9` on `[0, P]`, `E ≤ P^{-30}` below the cut), the free cold
log-derivative of `local_outer`, the global fuel rows of `CommonHyp.fuel_kernel_row`, and the
Gaussian factor `e^{ax²/4} ≤ e√(2P)a^{-1/4}` on the window (`gauss_window_le`, from
`P_*(a) ≥ √ae^{a/2}` and `P_* ≤ 2P`).
-/
import ThermoBlowup.BurnLowLocal
import ThermoBlowup.PocketKernels

open MeasureTheory Set Filter Topology Complex Metric
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup

section BurnLowLocalArith

/-- `|û(x)| = e^{ax²/4}|e^{-ax²/4}û(x)|`. -/
lemma norm_ouRep_eq_conj {a : ℝ} (ha : 0 < a) (u : Lp ℂ 2 (ouMeasure a)) (x : ℝ) :
    ‖ouRep ha u x‖ = Real.exp (a * x ^ 2 / 4) * ‖conjRep ha u x‖ := by
  unfold conjRep
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← mul_assoc,
    ← Real.exp_add]
  have : a * x ^ 2 / 4 + -(a * x ^ 2) / 4 = 0 := by ring
  rw [this, Real.exp_zero, one_mul]

/-- **The Gaussian factor on the window**: `e^{ax²/4} ≤ e√(2P)/a^{1/4}` for `x = x(η)`,
`|η| ≤ Z`, when `P_*(a) ≤ 2P` and `3a(Z + 2) ≤ P`. -/
lemma gauss_window_le {a Ps Z c₀ η : ℝ} (ha : 400 ≤ a) (hPs : 0 < Ps)
    (hPstar : Pstar a ≤ 2 * Ps) (hc₀ : |c₀| ≤ 2) (hη : |η| ≤ Z) (hwin : 3 * a * (Z + 2) ≤ Ps) :
    Real.exp (a * xof Ps c₀ η ^ 2 / 4) ≤ Real.exp 1 * √(2 * Ps) / √(√a) := by
  have ha0 : 0 < a := by linarith
  obtain ⟨hP1, -⟩ := Pstar_bounds (by linarith : (1 : ℝ) ≤ a)
  set d := (η - c₀) / Ps with hd
  have hx : xof Ps c₀ η = 1 + d := rfl
  have hdab : |d| ≤ (Z + 2) / Ps := by
    rw [hd, abs_div, abs_of_pos hPs]
    refine div_le_div_of_nonneg_right ?_ hPs.le
    have := abs_sub (η) c₀
    linarith
  have hZ2 : 0 ≤ Z + 2 := by have := abs_nonneg η; linarith
  have hd1 : a * |d| ≤ 1 / 3 := by
    have : a * ((Z + 2) / Ps) ≤ 1 / 3 := by
      rw [mul_div_assoc', div_le_iff₀ hPs]; linarith
    exact (mul_le_mul_of_nonneg_left hdab ha0.le).trans this
  have hdl : |d| ≤ 1 := by
    have : a * |d| ≤ a * 1 := by nlinarith
    exact le_of_mul_le_mul_left this ha0
  -- `ax²/4 ≤ a/4 + 1`
  have hq : a * xof Ps c₀ η ^ 2 / 4 ≤ a / 4 + 1 := by
    rw [hx]
    have h1 : (1 + d) ^ 2 ≤ 1 + 3 * |d| := by
      have := abs_nonneg d; have := le_abs_self d; have := neg_abs_le d
      nlinarith [sq_abs d]
    nlinarith
  -- `e^{a/4} ≤ √(2P)/a^{1/4}`
  have hsa : 0 < √a := Real.sqrt_pos.mpr ha0
  have hssa : 0 < √(√a) := Real.sqrt_pos.mpr hsa
  have he2 : Real.exp (a / 2) ≤ 2 * Ps / √a := by
    rw [le_div_iff₀ hsa]; nlinarith [Real.exp_pos (a / 2)]
  have he4 : Real.exp (a / 4) ≤ √(2 * Ps) / √(√a) := by
    have e : Real.exp (a / 4) = √(Real.exp (a / 2)) := by
      rw [← Real.exp_half]; congr 1; ring
    rw [e, ← Real.sqrt_div' _ hsa.le]
    exact Real.sqrt_le_sqrt he2
  calc Real.exp (a * xof Ps c₀ η ^ 2 / 4) ≤ Real.exp (a / 4 + 1) := Real.exp_le_exp.mpr hq
    _ = Real.exp 1 * Real.exp (a / 4) := by rw [Real.exp_add, mul_comm]
    _ ≤ Real.exp 1 * (√(2 * Ps) / √(√a)) :=
        mul_le_mul_of_nonneg_left he4 (Real.exp_pos _).le
    _ = Real.exp 1 * √(2 * Ps) / √(√a) := by ring

/-- `log P ≤ a` from `P ≤ 2P_*(a)`. -/
lemma log_le_a_of_Pstar {a Ps : ℝ} (ha : 400 ≤ a) (hPs : 0 < Ps) (hP : Ps ≤ 2 * Pstar a) :
    Real.log Ps ≤ a := by
  have ha0 : 0 < a := by linarith
  obtain ⟨-, h2⟩ := Pstar_bounds (by linarith : (1 : ℝ) ≤ a)
  have hsa : √a ≤ a := by
    calc √a ≤ √(a * a) := Real.sqrt_le_sqrt (by nlinarith)
      _ = a := Real.sqrt_mul_self ha0.le
  have h3 : a ^ 2 / 8 ≤ Real.exp (a / 2) := by
    have := Real.pow_div_factorial_le_exp (a / 2) (by positivity) 2
    norm_num [Nat.factorial] at this
    nlinarith
  have h4 : 8 * √a ≤ Real.exp (a / 2) := by nlinarith
  have h5 : Ps ≤ Real.exp a := by
    calc Ps ≤ 2 * (4 * √a * Real.exp (a / 2)) := by linarith
      _ = (8 * √a) * Real.exp (a / 2) := by ring
      _ ≤ Real.exp (a / 2) * Real.exp (a / 2) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
      _ = Real.exp a := by rw [← Real.exp_add]; congr 1; ring
  exact (Real.log_le_iff_le_exp hPs).mpr h5

/-- **The cold smallness**: `P^{-30}e^{8 + 6a}(1 + M₀ + 2a) ≤ 1/4` when `a ≤ 3 log P` and
`6 log P ≥ 4(1 + M₀) + 8`. -/
lemma burnlow_eps_arith {a Ps M₀ : ℝ} (ha0 : 0 ≤ a) (hPs : 0 < Ps)
    (ha3 : a ≤ 3 * Real.log Ps) (hM₀ : 0 ≤ M₀) (hL : 4 * (1 + M₀) + 8 ≤ 6 * Real.log Ps) :
    Ps ^ (-(30 : ℝ)) * Real.exp (8 + 6 * a) * (1 + M₀ + 2 * a) ≤ 1 / 4 := by
  set L := Real.log Ps with hLd
  have hL0 : 0 ≤ L := by linarith
  have hP : Ps ^ (-(30 : ℝ)) = Real.exp (-(30 * L)) := by
    rw [Real.rpow_def_of_pos hPs]; congr 1; ring
  have h1 : Real.exp (8 + 6 * a) ≤ Real.exp (8 + 18 * L) := Real.exp_le_exp.mpr (by linarith)
  have h2 : 1 + M₀ + 2 * a ≤ (1 + M₀) * Real.exp (6 * L) := by
    have := Real.add_one_le_exp (6 * L)
    nlinarith
  have h3 : 4 * (1 + M₀) ≤ Real.exp (6 * L - 8) := by
    have := Real.add_one_le_exp (6 * L - 8)
    linarith
  rw [hP]
  calc Real.exp (-(30 * L)) * Real.exp (8 + 6 * a) * (1 + M₀ + 2 * a)
      ≤ Real.exp (-(30 * L)) * Real.exp (8 + 18 * L) * ((1 + M₀) * Real.exp (6 * L)) := by
        gcongr
    _ = (1 + M₀) * Real.exp (-(6 * L - 8)) := by
        rw [mul_comm (1 + M₀), ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
        ring_nf
    _ ≤ 1 / 4 := by
        rw [Real.exp_neg]
        have hp := Real.exp_pos (6 * L - 8)
        rw [mul_inv_le_iff₀ hp]; linarith

/-- **The window largeness**: `3000(K_W L + 1)(2M₀ + 21L + 2) ≤ e^L` for
`L ≥ 18000(K_W + 1)(2M₀ + 23)`. -/
lemma burnlow_poly_arith {L KW M₀ : ℝ} (hKW : 0 ≤ KW) (hM₀ : 0 ≤ M₀) (hL1 : 1 ≤ L)
    (hL : 6 * 3000 * (KW + 1) * (2 * M₀ + 23) ≤ L) :
    3000 * (KW * L + 1) * (2 * M₀ + 21 * L + 2) ≤ Real.exp L := by
  have h3 := Real.pow_div_factorial_le_exp L (by linarith) 3
  norm_num [Nat.factorial] at h3
  have e1 : KW * L + 1 ≤ (KW + 1) * L := by nlinarith
  have e2 : 2 * M₀ + 21 * L + 2 ≤ (2 * M₀ + 23) * L := by nlinarith
  have hA : 0 ≤ (KW + 1) * L := by positivity
  calc 3000 * (KW * L + 1) * (2 * M₀ + 21 * L + 2)
      ≤ 3000 * ((KW + 1) * L) * ((2 * M₀ + 23) * L) := by
        gcongr
    _ = 3000 * (KW + 1) * (2 * M₀ + 23) * L * L := by ring
    _ ≤ L / 6 * L * L := by
        gcongr
        linarith
    _ = L ^ 3 / 6 := by ring
    _ ≤ Real.exp L := h3

/-- The final arithmetic of the `√E` local rows: the Gaussian factor times the conjugated bound. -/
lemma burnlow_local_final {A Ps ν Z KW Crow Cr ε nh X Y : ℝ} (hA1 : 1 ≤ A) (hPs1 : 1 ≤ Ps)
    (hν1 : 1 / 2 ≤ ν) (hZ0 : 0 ≤ Z) (hZ : Z + 1 ≤ (KW + 1) * A) (hCrow0 : 0 ≤ Crow)
    (hCrow : Crow ≤ Cr) (hε0 : 0 ≤ ε) (hε : ε ≤ Ps⁻¹) (hh : 0 ≤ nh) (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y)
    (hY : Y ≤ Real.exp 1 * √(2 * Ps) / √(√A))
    (hX : X ≤ 2 * (Real.exp 1 * √(3024 * (Z + 1)) * √(nh ^ 2 / (ν * Ps))) + Crow * (√ε * nh)) :
    Y * X ≤ (4 * Real.exp 1 ^ 2 * √(3024 * (KW + 1)) + Real.exp 1 * √2 * Cr) * A * nh := by
  have hν0 : 0 < ν := by linarith
  have hPs0 : 0 < Ps := by linarith
  have hA0 : 0 < A := by linarith
  have hsA : 0 < √A := Real.sqrt_pos.mpr hA0
  have hssA : 0 < √(√A) := Real.sqrt_pos.mpr hsA
  have hsA1 : 1 ≤ √A := by rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hA1
  have hssA1 : 1 ≤ √(√A) := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hsA1
  have hsAA : √A ≤ A := by
    calc √A ≤ √(A * A) := Real.sqrt_le_sqrt (by nlinarith)
      _ = A := Real.sqrt_mul_self hA0.le
  have hssAA : √(√A) ≤ A := (Real.sqrt_le_sqrt hsAA).trans hsAA
  have hsq : √A = √(√A) * √(√A) := (Real.mul_self_sqrt hsA.le).symm
  have hKW1 : 0 ≤ KW + 1 := by
    by_contra hneg; push_neg at hneg; nlinarith
  have hCr0 : 0 ≤ Cr := hCrow0.trans hCrow
  -- the Gaussian factor
  set G := Real.exp 1 * √(2 * Ps) / √(√A) with hG
  have hG0 : 0 ≤ G := by positivity
  have hYX : Y * X ≤ G * X := mul_le_mul_of_nonneg_right hY hX0
  -- the first term
  have e1 : √(nh ^ 2 / (ν * Ps)) = nh / √(ν * Ps) := by
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq hh]
  have e2 : √(2 * Ps) = √(2 / ν) * √(ν * Ps) := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp
  have e3 : √(2 / ν) ≤ 2 := by
    have h4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    rw [← h4]; exact Real.sqrt_le_sqrt (by rw [div_le_iff₀ hν0]; linarith)
  have e4 : √(3024 * (Z + 1)) ≤ √(3024 * (KW + 1)) * √A := by
    rw [← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hνP : 0 < √(ν * Ps) := Real.sqrt_pos.mpr (by positivity)
  have hT1 : G * (2 * (Real.exp 1 * √(3024 * (Z + 1)) * √(nh ^ 2 / (ν * Ps)))) ≤
      4 * Real.exp 1 ^ 2 * √(3024 * (KW + 1)) * A * nh := by
    rw [hG, e1, e2]
    have eq : Real.exp 1 * (√(2 / ν) * √(ν * Ps)) / √(√A) *
        (2 * (Real.exp 1 * √(3024 * (Z + 1)) * (nh / √(ν * Ps)))) =
        2 * Real.exp 1 ^ 2 * (√(3024 * (Z + 1)) * √(2 / ν)) * nh / √(√A) := by
      field_simp
    rw [eq, div_le_iff₀ hssA]
    have h1 : √(3024 * (Z + 1)) * √(2 / ν) ≤ √(3024 * (KW + 1)) * √A * 2 :=
      mul_le_mul e4 e3 (Real.sqrt_nonneg _) (by positivity)
    have h2 : √A ≤ A * √(√A) := by
      exact hsq.le.trans (mul_le_mul_of_nonneg_right hssAA hssA.le)
    have h3 : 0 ≤ √(3024 * (KW + 1)) := Real.sqrt_nonneg _
    calc 2 * Real.exp 1 ^ 2 * (√(3024 * (Z + 1)) * √(2 / ν)) * nh
        ≤ 2 * Real.exp 1 ^ 2 * (√(3024 * (KW + 1)) * √A * 2) * nh := by gcongr
      _ = 4 * Real.exp 1 ^ 2 * √(3024 * (KW + 1)) * √A * nh := by ring
      _ ≤ 4 * Real.exp 1 ^ 2 * √(3024 * (KW + 1)) * (A * √(√A)) * nh := by gcongr
      _ = 4 * Real.exp 1 ^ 2 * √(3024 * (KW + 1)) * A * nh * √(√A) := by ring
  -- the second term
  have hT2 : G * (Crow * (√ε * nh)) ≤ Real.exp 1 * √2 * Cr * A * nh := by
    have hse : √ε * √Ps ≤ 1 := by
      rw [← Real.sqrt_mul hε0]
      have : ε * Ps ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hε hPs0.le
        rwa [inv_mul_cancel₀ hPs0.ne'] at this
      calc √(ε * Ps) ≤ √1 := Real.sqrt_le_sqrt this
        _ = 1 := Real.sqrt_one
    have e5 : √(2 * Ps) = √2 * √Ps := Real.sqrt_mul (by norm_num) _
    rw [hG, e5]
    have h1 : Real.exp 1 * (√2 * √Ps) / √(√A) ≤ Real.exp 1 * (√2 * √Ps) := by
      rw [div_le_iff₀ hssA]
      have : 0 ≤ Real.exp 1 * (√2 * √Ps) := by positivity
      nlinarith
    calc Real.exp 1 * (√2 * √Ps) / √(√A) * (Crow * (√ε * nh))
        ≤ Real.exp 1 * (√2 * √Ps) * (Crow * (√ε * nh)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = Real.exp 1 * √2 * Crow * nh * (√ε * √Ps) := by ring
      _ ≤ Real.exp 1 * √2 * Crow * nh * 1 := by gcongr
      _ ≤ Real.exp 1 * √2 * Cr * A * nh := by
          have : Real.exp 1 * √2 * Crow * nh ≤ Real.exp 1 * √2 * Cr * nh := by gcongr
          have h2 : Real.exp 1 * √2 * Cr * nh ≤ Real.exp 1 * √2 * Cr * A * nh := by
            have : 0 ≤ Real.exp 1 * √2 * Cr * nh := by positivity
            nlinarith
          linarith
  calc Y * X ≤ G * X := hYX
    _ ≤ G * (2 * (Real.exp 1 * √(3024 * (Z + 1)) * √(nh ^ 2 / (ν * Ps))) +
          Crow * (√ε * nh)) := mul_le_mul_of_nonneg_left hX hG0
    _ = G * (2 * (Real.exp 1 * √(3024 * (Z + 1)) * √(nh ^ 2 / (ν * Ps)))) +
          G * (Crow * (√ε * nh)) := by ring
    _ ≤ 4 * Real.exp 1 ^ 2 * √(3024 * (KW + 1)) * A * nh + Real.exp 1 * √2 * Cr * A * nh :=
        add_le_add hT1 hT2
    _ = _ := by ring

end BurnLowLocalArith

section BurnLowLocalFamily

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 32000000 in
/-- **Lemma `burnlowv4:scalar`, equation `burnlowv4:local`, the `√E` rows, for the constructed
family**: for fixed `ν ∈ [1/2, 1)`, `0 < ρ ≤ 1/32` and `M ≥ 0` there is `C` such that for all
large `β`, with the coupled profile, the fuel resolvent `Φ` and the maximum-defined scale `P`,
uniformly on `Γ_ρ = {|z| = ρa}`, every `h ∈ X` and every `|η| ≤ M log P`:
`|(Φ_z√Eh)(x(η))| ≤ Ca‖h‖_X` (the physical value at `x(η) = 1 + (η - c₀)/P`). -/
theorem burnlowv4_local_SE_family (hF : ColdFamily K K') {ν ρ M : ℝ} (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν < 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 32) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
        (Φ : ℂ → Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) (Ps : ℝ) (hPs : 0 < Ps),
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        IsResolventOn (commonLin ha hν1 hν2.le P.Vm) (nonEig (commonLin ha hν1 hν2.le P.Vm)) Φ ∧
        (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
            asmW K K' β ν (mZero K K' β ν) ξm) ∧ Ps = asmP K K' β ν (mZero K K' β ν) ξm) ∧
        ∀ z : ℂ, ‖z‖ = ρ * (mZero K K' β ν).2.2.2.1 →
          ∀ h : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1), ∀ η : ℝ, |η| ≤ M * Real.log Ps →
            ‖ouRep ha (Φ z ((P.SE.op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) h)) (xof Ps innerC0 η)‖ ≤
              C * (mZero K K' β ν).2.2.2.1 * ‖h‖ := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨μ₀, hμ₀d⟩ : ∃ μ₀ : ℝ, μ₀ = (1 - ν) / 400 := ⟨_, rfl⟩
  have hμ₀ : 0 < μ₀ := by rw [hμ₀d]; linarith
  have hμ₀s : μ₀ ≤ (1 - ν) / 400 := hμ₀d.le
  have hμ₀1 : μ₀ ≤ 1 := by rw [hμ₀d]; linarith
  obtain ⟨hΩo, hΩK, hΩ0, hΩs, hΩ1, hΩ2⟩ :=
    lowAnnulus_facts (ρ := 1) (B := 3 / 2) (by norm_num) le_rfl le_rfl
  obtain ⟨β₁, Kc₀, -, hmain⟩ :=
    lowv4_threshold_family hF hν1 hν2 hμ₀ hμ₀s hΩo hΩK hΩ0 hΩs hΩ1 hΩ2
  obtain ⟨A₀, M₀, hA₀, hM₀1, hout⟩ := local_outer (ν := ν) (μ₀ := μ₀) hν0 hμ₀.le
    (Kb := lowAnnulusCl ρ (3 / 2)) (isCompact_lowAnnulusCl ρ (3 / 2))
    (fun b hb => lowAnnulusCl_ne hρ0 hb) (fun b hb => by have := hb.1; linarith)
  obtain ⟨KN, hKN0, hdata⟩ := family_scale_data hF 30 (by norm_num)
  obtain ⟨C₀, hC₀, β₂, hdat⟩ := hdata KN le_rfl
  obtain ⟨β₃, hfuel⟩ := fuelcommonv4_family_uniform hF
  obtain ⟨β₄, hscale⟩ := asm_scale hF
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = Real.sqrt (12 * resN) := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; exact Real.sqrt_nonneg _
  have hM₀0 : 0 ≤ M₀ := by linarith
  -- the window constant and the thresholds
  obtain ⟨KW, hKW⟩ : ∃ KW : ℝ, KW = KN + M + 30 := ⟨_, rfl⟩
  have hKW0 : 0 ≤ KW := by rw [hKW]; linarith
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : ℝ, L₀ = max (max 1 (6 * 3000 * (KW + 1) * (2 * M₀ + 23)))
      ((4 * (1 + M₀) + 8) / 6) := ⟨_, rfl⟩
  obtain ⟨Cr, hCr⟩ : ∃ Cr : ℝ, Cr = (2 * C₁ + 19 * (1 + C₁)) * (1 + 1 / ρ) := ⟨_, rfl⟩
  have hCr0 : 0 ≤ Cr := by rw [hCr]; positivity
  obtain ⟨C, hCd⟩ : ∃ C : ℝ, C = 4 * Real.exp 1 ^ 2 * √(3024 * (KW + 1)) +
      Real.exp 1 * √2 * Cr := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hCd]; positivity
  refine ⟨C, hC0, max (max (max β₁ β₂) (max β₃ β₄)) (Real.exp (max L₀ A₀)), fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβ₁, hβ₂⟩, hβ₃, hβ₄⟩, hβe⟩ := hβ
  have hβ0 : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβe
  have hlogβ : max L₀ A₀ ≤ Real.log β := by
    rw [Real.le_log_iff_exp_le hβ0]; exact hβe
  simp only [max_le_iff] at hlogβ
  obtain ⟨hlL, hlA⟩ := hlogβ
  obtain ⟨ha, Pr, Γ, Φ, -, hPE, hPμ, hPμ0, hPF, hPEc, -, -, -, HΦ, -, -⟩ := hmain β hβ₁
  obtain ⟨ξm, hξm, hmax, hbox, hGt, Fa, hPs0, hβP, h5e4, hla, ha3, hPstar, -, hhot, -, -,
    hcold⟩ := hdat β hβ₂ ν hνI
  obtain ⟨ha', hEm, KEf, hEK, hcn, H, -, hPf, -⟩ := hfuel β hβ₃ ν hνI
  obtain ⟨-, ξm', hξm', hmax', -, hratio⟩ := hscale β hβ₄ ν hνI _ hbox hGt
  -- the scale `P ≤ 2P_*`
  have hPs' : asmP K K' β ν (mZero K K' β ν) ξm' = asmP K K' β ν (mZero K K' β ν) ξm := by
    have h1 := hmax ξm' hξm'
    have h2 := hmax' ξm hξm
    simp only [asmP]
    rw [le_antisymm h1 h2]
  have hcz : 1 ≤ cutZ β := by
    unfold cutZ; have := Fa.hlog; linarith
  have hsmall := Fa.hsmall
  have hε0 := Fa.hε0
  have hcz5 : 1 ≤ cutZ β ^ 5 := one_le_pow₀ hcz
  have hεs : 10 ^ 28 * asmEps K K' β ν ≤ 1 := by
    have : 10 ^ 25 * asmEps K K' β ν ≤ 1 / 1000 := by
      have h1 : 10 ^ 25 * asmEps K K' β ν * 1 ≤ 10 ^ 25 * asmEps K K' β ν * cutZ β ^ 5 :=
        mul_le_mul_of_nonneg_left hcz5 (by positivity)
      linarith
    linarith
  have hPup : asmP K K' β ν (mZero K K' β ν) ξm ≤ 2 * Pstar (mZero K K' β ν).2.2.2.1 := by
    rw [hPs'] at hratio
    have hPb := Fa.Pb_pos
    have := (abs_le.mp (hratio.trans hεs)).2
    rw [div_sub_one hPb.ne', div_le_iff₀ hPb] at this
    linarith
  set Ps := asmP K K' β ν (mZero K K' β ν) ξm with hPsd
  have ha400 : 400 ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  have ha1 : 1 ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  have hlogPs : Real.log β ≤ Real.log Ps := Real.log_le_log hβ0 hβP
  set L := Real.log Ps with hLd
  have hL1 : 1 ≤ L := by
    have : 1 ≤ L₀ := by rw [hL₀]; exact (le_max_left _ _).trans (le_max_left _ _)
    linarith
  have hLp : 6 * 3000 * (KW + 1) * (2 * M₀ + 23) ≤ L := by
    have : 6 * 3000 * (KW + 1) * (2 * M₀ + 23) ≤ L₀ := by
      rw [hL₀]; exact (le_max_right _ _).trans (le_max_left _ _)
    linarith
  have hLe : 4 * (1 + M₀) + 8 ≤ 6 * L := by
    have : (4 * (1 + M₀) + 8) / 6 ≤ L₀ := by rw [hL₀]; exact le_max_right _ _
    linarith
  have hPsL : Ps = Real.exp L := (Real.exp_log hPs0).symm
  have hLa : L ≤ (mZero K K' β ν).2.2.2.1 := log_le_a_of_Pstar ha400 hPs0 hPup
  have haA : A₀ ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  -- the window `Z = K_W log P`
  set Z := KW * L with hZd
  have hpoly := burnlow_poly_arith hKW0 hM₀0 hL1 hLp
  rw [← hPsL] at hpoly
  have hZ1 : 0 ≤ Z := by positivity
  have hbig : 3000 * (Z + 1) * (2 * M₀ + 7 * (mZero K K' β ν).2.2.2.1 + 2) ≤ Ps := by
    refine le_trans ?_ hpoly
    have : 7 * (mZero K K' β ν).2.2.2.1 ≤ 21 * L := by linarith
    gcongr
  have hZ23 : 23 ≤ Z := by
    have : 30 ≤ KW := by rw [hKW]; linarith
    nlinarith
  have hPs1 : 1 ≤ Ps := le_trans (by nlinarith) hbig
  have hc₀ := innerC0_bounds
  have hc₀2 : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith [hc₀.1], by linarith [hc₀.2]⟩
  have hZP : Z + 3 + |innerC0| ≤ Ps / 2 := by nlinarith
  have haZ : 2 * (mZero K K' β ν).2.2.2.1 * (Z + 1) ≤ Ps := by nlinarith
  have hwin : 3 * (mZero K K' β ν).2.2.2.1 * (Z + 1 + 2) ≤ Ps := by nlinarith
  -- the window facts in the form of `burnlow_local_SE_at`
  have hhot' : ∀ η ∈ Icc 0 Ps, 1 / 9 ≤ Pr.E (xof Ps innerC0 η) / (ν * Ps ^ 2) := by
    intro η hη
    have hx : 0 ≤ xof Ps innerC0 η := by
      unfold xof
      have : -(1 : ℝ) ≤ (η - innerC0) / Ps := by
        rw [le_div_iff₀ hPs0]; linarith [hη.1, hc₀.2]
      linarith
    rw [hPE, profE_xof hx]; exact hhot η hη
  have hcold' : ∀ x ∈ Icc 0 (xof Ps innerC0 (-Z)), Pr.E x ≤ Ps ^ (-(30 : ℝ)) := by
    intro x hx
    rw [hPE]
    unfold profE
    rw [max_eq_left hx.1]
    refine hcold x ⟨hx.1, hx.2.trans ?_⟩
    unfold xof
    have : KN * L ≤ Z := by rw [hZd]; nlinarith
    have := div_le_div_of_nonneg_right (show -Z - innerC0 ≤ -(KN * L) - innerC0 by linarith)
      hPs0.le
    linarith
  have hεA := burnlow_eps_arith (by linarith) hPs0 ha3 hM₀0 hLe
  refine ⟨ha, Pr, Φ, Ps, hPs0, hPE, hPμ, hPF, HΦ, ⟨ξm, hξm, hmax, rfl⟩,
    fun z hz h η hη => ?_⟩
  -- the point `z`
  have hzpos : 0 < ‖z‖ := by rw [hz]; positivity
  have hz0 : z ≠ 0 := norm_pos_iff.mp hzpos
  have hzs : ‖z‖ ≤ (mZero K K' β ν).2.2.2.1 / 32 := by rw [hz]; nlinarith
  have hzre := (abs_le.mp (Complex.abs_re_le_norm z)).1
  have hz16 : -((mZero K K' β ν).2.2.2.1 / 16) ≤ z.re := by linarith
  have hVm : Pr.Vm.f = fun x => mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 -
      profE K K' β ν (mZero K K' β ν) x := by
    funext x
    show Pr.μ - Pr.E x = _
    rw [hPE, hPμ]
  have hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) :=
    mem_nonEig_commonLin ha hν1 hν2.le H Pr.Vm hVm hz16 hz0
  have hΦeq := fuel_resolvent_eq H Pr.Vm hVm HΦ hzΦ hz0 hz16
  have hμ0 : 0 ≤ Pr.μ := hPμ0.1
  have hμ1 : Pr.μ ≤ 1 := hPμ0.2.trans hμ₀1
  -- the free cold data at `b = z/(2a)`
  set b := z / (2 * ((mZero K K' β ν).2.2.2.1 : ℂ)) with hbd
  have ha0c : ((mZero K K' β ν).2.2.2.1 : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (mZero K K' β ν).2.2.2.1 ≠ 0)
  have hbz : 2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b = z := by rw [hbd]; field_simp
  have hbn : ‖b‖ = ρ / 2 := by
    rw [hbd, norm_div, hz, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
      Complex.norm_ofNat]
    field_simp
  have hb : b ∈ lowAnnulusCl ρ (3 / 2) := by
    refine ⟨?_, by rw [hbn]; linarith, by rw [hbn]; linarith⟩
    have := (abs_le.mp (Complex.abs_re_le_norm b)).1
    rw [hbn] at this; linarith
  obtain ⟨hV, -⟩ := hout (mZero K K' β ν).2.2.2.1 haA b hb Pr.μ ⟨hμ0, hPμ0.2⟩
  have hxc : 1 / 2 ≤ xof Ps innerC0 (-(Z + 1)) := by
    unfold xof
    have : -(1 / 2 : ℝ) ≤ (-(Z + 1) - innerC0) / Ps := by
      rw [le_div_iff₀ hPs0]; linarith [le_abs_self innerC0]
    linarith
  obtain ⟨hser0, -, hev0, -⟩ := hV _ hxc
  have hzb : (2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b - (mZero K K' β ν).2.2.2.1 - Pr.μ) = z - Pr.μ - (mZero K K' β ν).2.2.2.1 := by rw [hbz]; ring
  rw [hzb] at hser0 hev0
  -- the global fuel rows
  set Crow := (2 * C₁ + 19 * (1 + C₁)) * (1 / Real.sqrt (Real.sqrt ((mZero K K' β ν).2.2.2.1 ^ 3)) +
    Real.sqrt (Real.sqrt (mZero K K' β ν).2.2.2.1) / ‖z‖) with hCrowd
  have hCrow0 : 0 ≤ Crow := by rw [hCrowd]; positivity
  have hPf' : ‖commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ ≤ C₁ := by
    rw [hC₁]; exact hPf
  have hr : ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) -
      commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ ≤ 1 + C₁ :=
    (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le hPf')
  have hrow : ∀ g : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1), ∀ η ∈ Icc (-(Z + 1)) (Z + 1),
      ‖conjRep ha (Φ z g) (xof Ps innerC0 η)‖ ≤ Crow * ‖g‖ := by
    intro g η hη
    have hx0 : 0 ≤ xof Ps innerC0 η := by
      have := hxc.trans (show xof Ps innerC0 (-(Z + 1)) ≤ xof Ps innerC0 η by
        unfold xof
        have := div_le_div_of_nonneg_right (show -(Z + 1) - innerC0 ≤ η - innerC0 by
          linarith [hη.1]) hPs0.le
        linarith)
      linarith
    obtain ⟨k₁, k₂, hk₁, hk₂, hkg⟩ := H.fuel_kernel_row hz0 hz16 hx0
    have hf := fuel_row_arith ha hzpos hC₁0 (by linarith : (0 : ℝ) ≤ 1 + C₁) (norm_nonneg k₁)
      (norm_nonneg k₂) (hk₁.trans (by gcongr)) (hk₂.trans (by gcongr))
    have e : conjRep ha (Φ z g) (xof Ps innerC0 η) = inner ℂ (k₁ + k₂) g := by
      rw [hΦeq, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
      exact hkg g
    rw [e]
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (norm_add_le k₁ k₂).trans hf
  -- the conjugated local row on the window
  have hηw : η ∈ Icc (-(Z + 1)) (Z + 1) := by
    have h1 : M * L ≤ Z := by rw [hZd]; nlinarith
    exact ⟨by linarith [neg_abs_le η], by linarith [le_abs_self η]⟩
  have hloc := GreenIdent.burnlow_local_SE_at Pr ha ha400 hν1 hν2.le hμ0 hμ1 hPEc HΦ hzΦ hzs
    hPs0 hZ23 hZP haZ hhot' (by positivity) hcold' hM₀0 hser0 hev0 hεA hbig hCrow0 hrow h hηw
  -- the physical value
  have hηZ : |η| ≤ Z + 1 := abs_le.mpr ⟨by linarith [hηw.1], hηw.2⟩
  have hg := gauss_window_le ha400 hPs0 hPstar hc₀2 hηZ hwin
  rw [norm_ouRep_eq_conj ha]
  have hA1 : 1 ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  have hsA : √(mZero K K' β ν).2.2.2.1 ≤ (mZero K K' β ν).2.2.2.1 := by
    calc √(mZero K K' β ν).2.2.2.1 ≤ √((mZero K K' β ν).2.2.2.1 * (mZero K K' β ν).2.2.2.1) := Real.sqrt_le_sqrt (by nlinarith)
      _ = (mZero K K' β ν).2.2.2.1 := Real.sqrt_mul_self (by linarith)
  have hssA : √(√(mZero K K' β ν).2.2.2.1) ≤ (mZero K K' β ν).2.2.2.1 := (Real.sqrt_le_sqrt hsA).trans hsA
  have hCrow : Crow ≤ Cr := by
    rw [hCrowd, hCr]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · have h1 : 1 ≤ (mZero K K' β ν).2.2.2.1 ^ 3 := one_le_pow₀ hA1
      have h2 : 1 ≤ √((mZero K K' β ν).2.2.2.1 ^ 3) := by
        rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt h1
      have h3 : 1 ≤ √(√((mZero K K' β ν).2.2.2.1 ^ 3)) := by
        rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt h2
      rw [div_le_one (by linarith)]; exact h3
    · rw [hz, div_le_div_iff₀ (by positivity) hρ0]
      nlinarith
  have hε0 : (0 : ℝ) ≤ Ps ^ (-(30 : ℝ)) := Real.rpow_nonneg hPs0.le _
  have hε : Ps ^ (-(30 : ℝ)) ≤ Ps⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hPs1 (by norm_num)
  have hZK : Z + 1 ≤ (KW + 1) * (mZero K K' β ν).2.2.2.1 := by rw [hZd]; nlinarith
  have hfin := burnlow_local_final hA1 hPs1 hν1 hZ1 hZK hCrow0 hCrow hε0 hε (norm_nonneg h)
    (norm_nonneg _) (Real.exp_pos _).le hg hloc
  rw [hCd]
  exact hfin

end BurnLowLocalFamily

end ThermoBlowup
