/-
# Track K — Wave 2 File K5: Ordinary and Ambient Frozen Kernels

Formalizes four Track K results from `paper.txt` (lines 19075–19480):
1. **Lemma `ordinarykernelv4:bands`** (`ordinarykernelv4_trace`, `scalar_filter_deriv_bounds`,
   `ordinarykernelv4_bands`)
2. **Theorem `ordinarykernelv4:theorem`** (`ordinarykernelv4_theorem`)
3. **Corollary `ordinarykernelv4:field`** (`ordinarykernelv4_field`)
4. **Theorem `ambientkernelv4:theorem`** (`ambientkernelv4_theorem`)
-/
import ThermoBlowup.Wave2_K4

open Real Complex MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ThermoBlowup.Wave2

section OrdinaryKernelBands

/-- **Unconditional Sobolev trace bound (`ordinarykernelv4:trace`, paper line 19127)** on the
actual Hermite operator domain `(ouDomain ha).prod (ouDomain ha)` and actual coupled operator
`coupledLin ha hν1 hν2 Vm β γ ρ`:
If `(u, v) ∈ D(𝓛)` solves `(z - 𝓛)(u, v) = (g₁, g₂)` with `|Re z| ≤ b a`, `Vm.K + β.K + γ.K + ρ.K ≤ C_B P²`,
and `‖g₁‖ + ‖g₂‖ ≤ C_Q`, then on any point `x ≥ 0` where `m(x)^{-1/2} = exp (a x² / 4) ≤ N_m √P`,
`‖ouRep ha u x‖ ≤ N(a) * (P ‖U‖ + √P ‖U‖^{3/4})` and
`‖ouRep ha v x‖ ≤ N(a) * (P ‖U‖ + √P ‖U‖^{3/4})`. -/
theorem ordinarykernelv4_trace {a ν b P C_B C_Q N_m : ℝ}
    (ha : 1 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hb : 0 ≤ b) (hP : 1 ≤ P)
    (hCB : 0 ≤ C_B) (hCQ : 0 ≤ C_Q) (hNm : 0 ≤ N_m)
    (Vm β γ ρ : Mult)
    (hK_bd : Vm.K + β.K + γ.K + ρ.K ≤ C_B * P ^ 2)
    (z : ℂ) (hσ : |z.re| ≤ b * a)
    (u v : ouDomain (show 0 < a by linarith))
    (hg1 : ‖z • (u : Lp ℂ 2 (ouMeasure a)) -
        commonOp (show 0 < a by linarith) hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound u -
        β.op (v : Lp ℂ 2 (ouMeasure a))‖ ≤ C_Q)
    (hg2 : ‖z • (v : Lp ℂ 2 (ouMeasure a)) -
        ouGen (show 0 < a by linarith) v -
        γ.op (u : Lp ℂ 2 (ouMeasure a)) -
        ρ.op (v : Lp ℂ 2 (ouMeasure a))‖ ≤ C_Q)
    {x : ℝ} (hx : 0 ≤ x)
    (hm_inv : Real.exp (a * x ^ 2 / 4) ≤ N_m * √P) :
    let ha0 : 0 < a := by linarith
    let U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) := (u, v)
    let M_E : ℝ := 4 * (b * a + a + C_B) + a / 2
    ‖ouRep ha0 u x‖ ≤
        N_m * ((4 * M_E) ^ ((1 : ℝ) / 4) * P * ‖U‖ +
          (16 * C_Q) ^ ((1 : ℝ) / 4) * √P * ‖U‖ ^ ((3 : ℝ) / 4)) ∧
      ‖ouRep ha0 v x‖ ≤
        N_m * ((4 * M_E) ^ ((1 : ℝ) / 4) * P * ‖U‖ +
          (16 * C_Q) ^ ((1 : ℝ) / 4) * √P * ‖U‖ ^ ((3 : ℝ) / 4)) := by
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < P := by linarith
  set 𝓗 := Lp ℂ 2 (ouMeasure a)
  set U : 𝓗 × 𝓗 := (u, v)
  set T := commonOp ha0 hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound u
  set g₁ := z • (u : 𝓗) - T - β.op (v : 𝓗)
  set g₂ := z • (v : 𝓗) - ouGen ha0 v - γ.op (u : 𝓗) - ρ.op (v : 𝓗)
  set S : ℝ := ‖(u : 𝓗)‖ ^ 2 + ‖(v : 𝓗)‖ ^ 2
  set Au := inner ℂ (u : 𝓗) (-T)
  set Dv := formNormSq ha0 (v : 𝓗)
  set Cp := inner ℂ (u : 𝓗) (β.op (v : 𝓗)) + inner ℂ (v : 𝓗) (γ.op (u : 𝓗)) +
    inner ℂ (v : 𝓗) (ρ.op (v : 𝓗))
  set Q := ν * formD2 u + (1 - ν) * (a / 2) * ‖seqB u‖ ^ 2
  set Z := inner ℂ (u : 𝓗) g₁ + inner ℂ (v : 𝓗) g₂
  have hS0 : 0 ≤ S := by positivity
  -- Real-part identity `Z.re = z.re * S + Au.re + Dv - Cp.re` (from `HighInverse.lean`)
  have hthermal := inner_neg_ouGen_self ha0 v
  have hZe : Z = z * (S : ℂ) + Au + (Dv : ℂ) - Cp := by
    have e1 : inner ℂ (u : 𝓗) g₁ = z * ((‖(u : 𝓗)‖ ^ 2 : ℝ) : ℂ) + Au -
        inner ℂ (u : 𝓗) (β.op (v : 𝓗)) := by
      have hAu : Au = -inner ℂ (u : 𝓗) T := inner_neg_right _ _
      rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_self_ofReal, hAu]
      ring
    have e2 : inner ℂ (v : 𝓗) g₂ = z * ((‖(v : 𝓗)‖ ^ 2 : ℝ) : ℂ) + (Dv : ℂ) -
        inner ℂ (v : 𝓗) (γ.op (u : 𝓗)) - inner ℂ (v : 𝓗) (ρ.op (v : 𝓗)) := by
      rw [inner_sub_right, inner_sub_right, inner_sub_right, inner_smul_right,
        inner_self_ofReal, ← hthermal, inner_neg_right]
      ring
    simp only [Z, e1, e2, Cp, S]; push_cast; ring
  have hZr : Z.re = z.re * S + Au.re + Dv - Cp.re := by
    rw [hZe]; simp [Complex.mul_re]
  have hAr : Q - (Vm.K + a / 4) * S ≤ Au.re := by
    have hf := commonOp_realform (hν1 := hν1) (hν2 := hν2) (hV := Vm.meas) (hK0 := Vm.K0)
      (hK := Vm.bound) ha0 (μ := 0) u
    have hM := re_inner_mulOp_le Vm.f Vm.meas Vm.K0 Vm.bound (c := Vm.K)
      (fun t => (le_abs_self _).trans (Vm.bound t)) (u : 𝓗)
    rw [show Au = inner ℂ (u : 𝓗) (-T) from rfl, show T = commonOp ha0 hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound u from rfl, hf]
    have e : (1 - ν) * a ^ 2 / 2 * (‖seqB u‖ ^ 2 / a) = (1 - ν) * (a / 2) * ‖seqB u‖ ^ 2 := by
      field_simp
    rw [e]
    have hu2 : ‖(u : 𝓗)‖ ^ 2 ≤ S := by unfold S; linarith [sq_nonneg ‖(v : 𝓗)‖]
    have hK : 0 ≤ Vm.K + a / 4 := by linarith [Vm.K0]
    have h1 : (1 - ν) * a / 2 ≤ a / 4 := by nlinarith
    have h2 : (Vm.K + a / 4) * ‖(u : 𝓗)‖ ^ 2 ≤ (Vm.K + a / 4) * S :=
      mul_le_mul_of_nonneg_left hu2 hK
    have h3 : (1 - ν) * a / 2 * ‖(u : 𝓗)‖ ^ 2 ≤ a / 4 * ‖(u : 𝓗)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    unfold Q; linarith
  have hCp_re : Cp.re ≤ (β.K + γ.K + ρ.K) * S := by
    have c1 := norm_inner_mult_le β (u : 𝓗) (v : 𝓗)
    have c2 := norm_inner_mult_le γ (v : 𝓗) (u : 𝓗)
    have c3 := norm_inner_mult_le ρ (v : 𝓗) (v : 𝓗)
    have c3' : ρ.K * (‖(v : 𝓗)‖ ^ 2 + ‖(v : 𝓗)‖ ^ 2) / 2 ≤ ρ.K * S := by
      have h := mul_nonneg ρ.K0 (sq_nonneg ‖(u : 𝓗)‖)
      unfold S; linarith
    have hCp_norm : ‖Cp‖ ≤ (β.K + γ.K + ρ.K) * S := by
      calc ‖Cp‖ ≤ ‖inner ℂ (u : 𝓗) (β.op (v : 𝓗))‖ + ‖inner ℂ (v : 𝓗) (γ.op (u : 𝓗))‖ +
            ‖inner ℂ (v : 𝓗) (ρ.op (v : 𝓗))‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ β.K * S / 2 + γ.K * S / 2 + ρ.K * S := by
            have h1 : β.K * (‖(u : 𝓗)‖ ^ 2 + ‖(v : 𝓗)‖ ^ 2) / 2 = β.K * S / 2 := rfl
            have h2 : γ.K * (‖(v : 𝓗)‖ ^ 2 + ‖(u : 𝓗)‖ ^ 2) / 2 = γ.K * S / 2 := by unfold S; ring
            linarith
        _ ≤ (β.K + γ.K + ρ.K) * S := by
            have h1 : 0 ≤ β.K * S / 2 := by have := β.K0; positivity
            have h2 : 0 ≤ γ.K * S / 2 := by have := γ.K0; positivity
            linarith
    exact (Complex.re_le_norm Cp).trans hCp_norm
  have hZ_re : Z.re ≤ 2 * C_Q * ‖U‖ := by
    have h1 : ‖Z‖ ≤ ‖(u : 𝓗)‖ * ‖g₁‖ + ‖(v : 𝓗)‖ * ‖g₂‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
    have huU : ‖(u : 𝓗)‖ ≤ ‖U‖ := norm_fst_le U
    have hvU : ‖(v : 𝓗)‖ ≤ ‖U‖ := norm_snd_le U
    calc Z.re ≤ ‖Z‖ := Complex.re_le_norm Z
      _ ≤ ‖(u : 𝓗)‖ * ‖g₁‖ + ‖(v : 𝓗)‖ * ‖g₂‖ := h1
      _ ≤ ‖U‖ * C_Q + ‖U‖ * C_Q :=
          add_le_add (mul_le_mul huU hg1 (norm_nonneg _) (norm_nonneg _))
            (mul_le_mul hvU hg2 (norm_nonneg _) (norm_nonneg _))
      _ = 2 * C_Q * ‖U‖ := by ring
  have hS_le : S ≤ 2 * ‖U‖ ^ 2 := by
    have huU : ‖(u : 𝓗)‖ ^ 2 ≤ ‖U‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le U) 2
    have hvU : ‖(v : 𝓗)‖ ^ 2 ≤ ‖U‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le U) 2
    unfold S; linarith
  have hσS : -(b * a) * S ≤ z.re * S :=
    mul_le_mul_of_nonneg_right (abs_le.mp hσ).1 hS0
  have hQDv : Q + Dv ≤ (b * a + a / 4 + C_B * P ^ 2) * S + 2 * C_Q * ‖U‖ := by
    have hK_S : (Vm.K + β.K + γ.K + ρ.K) * S ≤ (C_B * P ^ 2) * S :=
      mul_le_mul_of_nonneg_right hK_bd hS0
    linarith
  have hP2_1 : 1 ≤ P ^ 2 := one_le_pow₀ hP
  have hQ_ge : (1 / 2 : ℝ) * formNormSq ha0 (u : 𝓗) ≤ Q := by
    have hD2 : formD2 u = formNormSq ha0 (u : 𝓗) := rfl
    have h1 : 0 ≤ (1 - ν) * (a / 2) * ‖seqB u‖ ^ 2 := by
      have : 0 ≤ 1 - ν := by linarith
      positivity
    have h2 : (1 / 2 : ℝ) * formD2 u ≤ ν * formD2 u :=
      mul_le_mul_of_nonneg_right hν1 (formD2_nonneg u)
    unfold Q; rw [← hD2]; linarith
  have hDu_nn : 0 ≤ formNormSq ha0 (u : 𝓗) := formNormSq_nonneg' ha0 (u : 𝓗)
  have hDv_nn : 0 ≤ Dv := formNormSq_nonneg' ha0 (v : 𝓗)
  set M_E : ℝ := 4 * (b * a + a + C_B) + a / 2
  have hME0 : 0 ≤ M_E := by unfold M_E; positivity
  have hcoef_le : 2 * (b * a + a / 4 + C_B * P ^ 2) * 2 + a / 2 ≤ M_E * P ^ 2 := by
    unfold M_E
    have h1 : b * a + a / 4 ≤ (b * a + a) * P ^ 2 := by
      have : b * a + a / 4 ≤ b * a + a := by linarith
      exact this.trans (le_mul_of_one_le_right (by positivity) hP2_1)
    have h2 : a / 2 ≤ (a / 2) * P ^ 2 := le_mul_of_one_le_right (by positivity) hP2_1
    linarith
  have h_energy : ∀ y : ouDomain ha0, ‖(y : 𝓗)‖ ≤ ‖U‖ →
      formNormSq ha0 (y : 𝓗) ≤ 2 * (Q + Dv) →
      ‖ouRep ha0 y x‖ ≤
        N_m * ((4 * M_E) ^ ((1 : ℝ) / 4) * P * ‖U‖ +
          (16 * C_Q) ^ ((1 : ℝ) / 4) * √P * ‖U‖ ^ ((3 : ℝ) / 4)) := by
    intro y hyU hyF
    have hE : formNormSq ha0 (y : 𝓗) + a / 2 * ‖(y : 𝓗)‖ ^ 2 ≤
        M_E * P ^ 2 * ‖U‖ ^ 2 + 4 * C_Q * ‖U‖ := by
      have hy2 : ‖(y : 𝓗)‖ ^ 2 ≤ ‖U‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hyU 2
      have h1 : (b * a + a / 4 + C_B * P ^ 2) * S ≤
          (b * a + a / 4 + C_B * P ^ 2) * (2 * ‖U‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hS_le (by positivity)
      have h2 : (2 * (b * a + a / 4 + C_B * P ^ 2) * 2 + a / 2) * ‖U‖ ^ 2 ≤
          M_E * P ^ 2 * ‖U‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hcoef_le (sq_nonneg _)
      have h3 : a / 2 * ‖(y : 𝓗)‖ ^ 2 ≤ a / 2 * ‖U‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hy2 (by positivity)
      linarith
    have hsob := conjRep_pow_four_le ha0 y hx
    have hy2 : ‖(y : 𝓗)‖ ^ 2 ≤ ‖U‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hyU 2
    have hE0 : 0 ≤ formNormSq ha0 (y : 𝓗) + a / 2 * ‖(y : 𝓗)‖ ^ 2 := by
      have := formNormSq_nonneg' ha0 (y : 𝓗); positivity
    set A1 : ℝ := (4 * M_E) ^ ((1 : ℝ) / 4) * √P * ‖U‖
    set A2 : ℝ := (16 * C_Q) ^ ((1 : ℝ) / 4) * ‖U‖ ^ ((3 : ℝ) / 4)
    have hA1_4 : A1 ^ 4 = 4 * M_E * P ^ 2 * ‖U‖ ^ 4 := by
      unfold A1
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((4 * M_E) ^ ((1 : ℝ) / 4)) 4,
        ← Real.rpow_mul (by positivity), show (1 : ℝ) / 4 * (4 : ℕ) = 1 by norm_num, Real.rpow_one,
        show √P ^ 4 = (√P ^ 2) ^ 2 by ring, Real.sq_sqrt hP0.le]
    have hA2_4 : A2 ^ 4 = 16 * C_Q * ‖U‖ ^ 3 := by
      unfold A2
      rw [mul_pow, ← Real.rpow_natCast ((16 * C_Q) ^ ((1 : ℝ) / 4)) 4,
        ← Real.rpow_mul (by positivity), show (1 : ℝ) / 4 * (4 : ℕ) = 1 by norm_num, Real.rpow_one,
        ← Real.rpow_natCast (‖U‖ ^ ((3 : ℝ) / 4)) 4, ← Real.rpow_mul (norm_nonneg _),
        show (3 : ℝ) / 4 * (4 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    have hsum4 : A1 ^ 4 + A2 ^ 4 ≤ (A1 + A2) ^ 4 := by
      have hA10 : 0 ≤ A1 := by unfold A1; positivity
      have hA20 : 0 ≤ A2 := by unfold A2; positivity
      have : (A1 + A2) ^ 4 = A1 ^ 4 + 4 * A1 ^ 3 * A2 + 6 * A1 ^ 2 * A2 ^ 2 +
          4 * A1 * A2 ^ 3 + A2 ^ 4 := by ring
      have hpos : 0 ≤ 4 * A1 ^ 3 * A2 + 6 * A1 ^ 2 * A2 ^ 2 + 4 * A1 * A2 ^ 3 := by positivity
      linarith
    have hconj4 : ‖conjRep ha0 y x‖ ^ 4 ≤ (A1 + A2) ^ 4 := by
      calc ‖conjRep ha0 y x‖ ^ 4
          ≤ 4 * ‖(y : 𝓗)‖ ^ 2 * (formNormSq ha0 (y : 𝓗) + a / 2 * ‖(y : 𝓗)‖ ^ 2) := hsob
        _ ≤ 4 * ‖U‖ ^ 2 * (M_E * P ^ 2 * ‖U‖ ^ 2 + 4 * C_Q * ‖U‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hy2 (by norm_num)) hE hE0 (by positivity)
        _ = 4 * M_E * P ^ 2 * ‖U‖ ^ 4 + 16 * C_Q * ‖U‖ ^ 3 := by ring
        _ = A1 ^ 4 + A2 ^ 4 := by rw [hA1_4, hA2_4]
        _ ≤ (A1 + A2) ^ 4 := hsum4
    have hconj : ‖conjRep ha0 y x‖ ≤ A1 + A2 :=
      le_of_pow_le_pow_left₀ (by norm_num) (by unfold A1 A2; positivity) hconj4
    have hrep_eq : ‖ouRep ha0 y x‖ = Real.exp (a * x ^ 2 / 4) * ‖conjRep ha0 y x‖ := by
      simp only [conjRep, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      rw [← mul_assoc, ← Real.exp_add, show a * x ^ 2 / 4 + -(a * x ^ 2) / 4 = 0 by ring,
        Real.exp_zero, one_mul]
    rw [hrep_eq]
    calc Real.exp (a * x ^ 2 / 4) * ‖conjRep ha0 y x‖
        ≤ (N_m * √P) * (A1 + A2) := mul_le_mul hm_inv hconj (norm_nonneg _) (by positivity)
      _ = N_m * ((4 * M_E) ^ ((1 : ℝ) / 4) * (√P * √P) * ‖U‖ +
          (16 * C_Q) ^ ((1 : ℝ) / 4) * √P * ‖U‖ ^ ((3 : ℝ) / 4)) := by unfold A1 A2; ring
      _ = N_m * ((4 * M_E) ^ ((1 : ℝ) / 4) * P * ‖U‖ +
          (16 * C_Q) ^ ((1 : ℝ) / 4) * √P * ‖U‖ ^ ((3 : ℝ) / 4)) := by
          rw [Real.mul_self_sqrt hP0.le]
  exact ⟨h_energy u (norm_fst_le U) (by linarith),
    h_energy v (norm_snd_le U) (by linarith [hDu_nn])⟩

set_option maxHeartbeats 400000 in
/-- **Scalar filter derivative bounds** (`ordinarykernelv4:bands`, paper lines 19151–19163):
For `a > 0`, `ϖ ≥ 2a`, `0 < b ≤ 1/4`, and every `z : ℂ` with `|Re z| ≤ b a`, with
`R = a + |Im z|`:
1. `‖∂_z^j (ϖ / (z + ϖ))‖ ≤ j! * 4^{j+1} * R^{-j}` for all `j : ℕ`.
2. `‖∂_z^j (z ϖ / (z + ϖ))‖ ≤ j! * 4^{j+1} * ϖ * R^{-j}` for all `j : ℕ`. -/
theorem scalar_filter_deriv_bounds {a b ϖ : ℝ} (ha : 0 < a) (hb : b ≤ 1 / 4) (hϖa : 2 * a ≤ ϖ) :
    let Uf : Set ℂ := {z : ℂ | -(ϖ / 2) < z.re}
    IsOpen Uf ∧
    (∀ z : ℂ, |z.re| ≤ b * a → z ∈ Uf) ∧
    DifferentiableOn ℂ (fun z : ℂ => (ϖ : ℂ) / (z + (ϖ : ℂ))) Uf ∧
    DifferentiableOn ℂ (fun z : ℂ => z * (ϖ : ℂ) / (z + (ϖ : ℂ))) Uf ∧
    (∀ (j : ℕ) (z : ℂ), |z.re| ≤ b * a →
      let R := a + |z.im|
      ‖iteratedDeriv j (fun w : ℂ => (ϖ : ℂ) / (w + (ϖ : ℂ))) z‖ ≤
          (j.factorial : ℝ) * (4 : ℝ) ^ (j + 1) * R ^ (-(j : ℝ)) ∧
        ‖iteratedDeriv j (fun w : ℂ => w * (ϖ : ℂ) / (w + (ϖ : ℂ))) z‖ ≤
          (j.factorial : ℝ) * (4 : ℝ) ^ (j + 1) * ϖ * R ^ (-(j : ℝ))) := by
  have hϖ0 : 0 < ϖ := by linarith
  set Uf : Set ℂ := {z : ℂ | -(ϖ / 2) < z.re}
  have hUf_open : IsOpen Uf := isOpen_lt continuous_const Complex.continuous_re
  have hUf_sub : ∀ z : ℂ, |z.re| ≤ b * a → z ∈ Uf := fun z hz => by
    have := (abs_le.mp hz).1
    show -(ϖ / 2) < z.re; nlinarith
  have hne_Uf : ∀ z ∈ Uf, z + (ϖ : ℂ) ≠ 0 := fun z hz h0 => by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
    have : -(ϖ / 2) < z.re := hz
    linarith
  have hdiff1 : DifferentiableOn ℂ (fun z : ℂ => (ϖ : ℂ) / (z + (ϖ : ℂ))) Uf := fun z hz =>
    ((hasDerivAt_const z (ϖ : ℂ)).div ((hasDerivAt_id z).add_const (ϖ : ℂ)) (hne_Uf z hz)).differentiableAt.differentiableWithinAt
  have hdiff2 : DifferentiableOn ℂ (fun z : ℂ => z * (ϖ : ℂ) / (z + (ϖ : ℂ))) Uf := fun z hz =>
    (((hasDerivAt_id z).mul_const (ϖ : ℂ)).div ((hasDerivAt_id z).add_const (ϖ : ℂ)) (hne_Uf z hz)).differentiableAt.differentiableWithinAt
  -- Exact formula for `iteratedDeriv j (fun w => ϖ / (w + ϖ))` on `Uf`
  have hiter1 : ∀ (j : ℕ) (z : ℂ), z ∈ Uf →
      iteratedDeriv j (fun w : ℂ => (ϖ : ℂ) / (w + (ϖ : ℂ))) z =
        (-1 : ℂ) ^ j * (j.factorial : ℂ) * (ϖ : ℂ) / (z + (ϖ : ℂ)) ^ (j + 1) := by
    intro j
    induction j with
    | zero => intro z _; simp [iteratedDeriv_zero]
    | succ j ih =>
      intro z hz
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv j (fun w : ℂ => (ϖ : ℂ) / (w + (ϖ : ℂ))) =ᶠ[𝓝 z]
          fun w => (-1 : ℂ) ^ j * (j.factorial : ℂ) * (ϖ : ℂ) / (w + (ϖ : ℂ)) ^ (j + 1) := by
        filter_upwards [hUf_open.mem_nhds hz] with w hw
        exact ih w hw
      rw [hev.deriv_eq]
      have hne_z : z + (ϖ : ℂ) ≠ 0 := hne_Uf z hz
      have hpow_d : HasDerivAt (fun w : ℂ => (w + (ϖ : ℂ)) ^ (j + 1))
          (((j + 1 : ℕ) : ℂ) * (z + (ϖ : ℂ)) ^ j) z := by
        have h1 := ((hasDerivAt_id z).add_const (ϖ : ℂ)).fun_pow (j + 1)
        simpa [mul_one] using h1
      have hdiv_d := (hasDerivAt_const z ((-1 : ℂ) ^ j * (j.factorial : ℂ) * (ϖ : ℂ))).fun_div
        hpow_d (pow_ne_zero (j + 1) hne_z)
      rw [hdiv_d.deriv]
      simp only [zero_mul, zero_sub, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one]
      field_simp [hne_z]
  refine ⟨hUf_open, hUf_sub, hdiff1, hdiff2, fun j z hz => ?_⟩
  set R := a + |z.im|
  have hR0 : 0 < R := by unfold R; linarith [abs_nonneg z.im]
  have hz_mem : z ∈ Uf := hUf_sub z hz
  -- Lower bound `(ϖ + |z.im|) / 4 ≤ ‖z + ϖ‖`
  have hre_lb : ϖ / 2 ≤ (z + (ϖ : ℂ)).re := by
    simp only [Complex.add_re, Complex.ofReal_re]
    have := (abs_le.mp hz).1
    nlinarith
  have hnorm_lb : (ϖ + |z.im|) / 4 ≤ ‖z + (ϖ : ℂ)‖ := by
    have h1 : ϖ / 2 ≤ ‖z + (ϖ : ℂ)‖ := hre_lb.trans (Complex.re_le_norm _)
    have h2 : |z.im| ≤ ‖z + (ϖ : ℂ)‖ := by
      have : (z + (ϖ : ℂ)).im = z.im := by simp
      rw [← this]; exact Complex.abs_im_le_norm _
    linarith
  have hR_le_sum : R ≤ ϖ + |z.im| := by unfold R; linarith
  have hbound1 : ‖iteratedDeriv j (fun w : ℂ => (ϖ : ℂ) / (w + (ϖ : ℂ))) z‖ ≤
      (j.factorial : ℝ) * (4 : ℝ) ^ (j + 1) * R ^ (-(j : ℝ)) := by
    rw [hiter1 j z hz_mem, norm_div, norm_mul, norm_mul, norm_pow, norm_pow,
      norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast,
      Complex.norm_real, Real.norm_of_nonneg hϖ0.le]
    have hden_lb : ((ϖ + |z.im|) / 4) ^ (j + 1) ≤ ‖z + (ϖ : ℂ)‖ ^ (j + 1) :=
      pow_le_pow_left₀ (by positivity) hnorm_lb (j + 1)
    have hpow_ge : ϖ * R ^ j ≤ (ϖ + |z.im|) ^ (j + 1) := by
      rw [pow_succ']
      exact mul_le_mul (by linarith [abs_nonneg z.im])
        (pow_le_pow_left₀ hR0.le hR_le_sum j) (by positivity) (by positivity)
    have hRneg : R ^ (-(j : ℝ)) = 1 / R ^ j := by
      rw [Real.rpow_neg hR0.le, Real.rpow_natCast, one_div]
    rw [hRneg]
    calc (j.factorial : ℝ) * ϖ / ‖z + (ϖ : ℂ)‖ ^ (j + 1)
        ≤ (j.factorial : ℝ) * ϖ / ((ϖ + |z.im|) / 4) ^ (j + 1) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_lb
      _ = (j.factorial : ℝ) * (4 : ℝ) ^ (j + 1) * (ϖ / (ϖ + |z.im|) ^ (j + 1)) := by
          rw [div_pow]; field_simp
      _ ≤ (j.factorial : ℝ) * (4 : ℝ) ^ (j + 1) * (ϖ / (ϖ * R ^ j)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left hϖ0.le (by positivity) hpow_ge) (by positivity)
      _ = (j.factorial : ℝ) * (4 : ℝ) ^ (j + 1) * (1 / R ^ j) := by field_simp
  refine ⟨hbound1, ?_⟩
  -- For `w * ϖ / (w + ϖ) = ϖ - ϖ * (ϖ / (w + ϖ))`
  cases j with
  | zero =>
    simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one,
      Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one, one_mul]
    have hrewrite : z * (ϖ : ℂ) / (z + (ϖ : ℂ)) = (ϖ : ℂ) - (ϖ : ℂ) * ((ϖ : ℂ) / (z + (ϖ : ℂ))) := by
      have hne := hne_Uf z hz_mem; field_simp [hne]; ring
    rw [hrewrite]
    have h0 := hbound1
    simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one,
      Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one, one_mul] at h0
    have h1 : ‖(ϖ : ℂ) / (z + (ϖ : ℂ))‖ ≤ 2 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hϖ0.le]
      have hden : ϖ / 2 ≤ ‖z + (ϖ : ℂ)‖ := hre_lb.trans (Complex.re_le_norm _)
      rw [div_le_iff₀ (by linarith)]; linarith
    calc ‖(ϖ : ℂ) - (ϖ : ℂ) * ((ϖ : ℂ) / (z + (ϖ : ℂ)))‖
        ≤ ‖(ϖ : ℂ)‖ + ‖(ϖ : ℂ) * ((ϖ : ℂ) / (z + (ϖ : ℂ)))‖ := norm_sub_le _ _
      _ = ϖ + ϖ * ‖(ϖ : ℂ) / (z + (ϖ : ℂ))‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hϖ0.le]
      _ ≤ ϖ + ϖ * 2 := add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 hϖ0.le)
      _ ≤ 4 * ϖ := by linarith
  | succ j =>
    have hev : (fun w : ℂ => w * (ϖ : ℂ) / (w + (ϖ : ℂ))) =ᶠ[𝓝 z]
        fun w : ℂ => (ϖ : ℂ) - (ϖ : ℂ) * ((ϖ : ℂ) / (w + (ϖ : ℂ))) := by
      filter_upwards [hUf_open.mem_nhds hz_mem] with w hw
      have hne := hne_Uf w hw
      field_simp [hne]; ring
    have heq_d : iteratedDeriv (j + 1) (fun w : ℂ => w * (ϖ : ℂ) / (w + (ϖ : ℂ))) z =
        -(ϖ : ℂ) * iteratedDeriv (j + 1) (fun w : ℂ => (ϖ : ℂ) / (w + (ϖ : ℂ))) z := by
      rw [hev.iteratedDeriv_eq (j + 1)]
      -- Differentiate `ϖ - ϖ * f` once, then take `j`-th derivative
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      have hderiv_eq : deriv (fun w : ℂ => (ϖ : ℂ) - (ϖ : ℂ) * ((ϖ : ℂ) / (w + (ϖ : ℂ)))) =ᶠ[𝓝 z]
          fun w => (-(ϖ : ℂ)) • deriv (fun u : ℂ => (ϖ : ℂ) / (u + (ϖ : ℂ))) w := by
        filter_upwards [hUf_open.mem_nhds hz_mem] with w hw
        have hd : DifferentiableAt ℂ (fun u : ℂ => (ϖ : ℂ) / (u + (ϖ : ℂ))) w :=
          hdiff1.differentiableAt (hUf_open.mem_nhds hw)
        have h1 : HasDerivAt (fun u : ℂ => (ϖ : ℂ) - (ϖ : ℂ) * ((ϖ : ℂ) / (u + (ϖ : ℂ))))
            (0 - (ϖ : ℂ) * deriv (fun u : ℂ => (ϖ : ℂ) / (u + (ϖ : ℂ))) w) w :=
          (hasDerivAt_const w (ϖ : ℂ)).sub (hd.hasDerivAt.const_mul (ϖ : ℂ))
        rw [h1.deriv, zero_sub, ← neg_mul, smul_eq_mul]
      rw [hderiv_eq.iteratedDeriv_eq j,
        show (fun w => (-(ϖ : ℂ)) • deriv (fun u : ℂ => (ϖ : ℂ) / (u + (ϖ : ℂ))) w) =
          (-(ϖ : ℂ)) • deriv (fun u : ℂ => (ϖ : ℂ) / (u + (ϖ : ℂ))) from rfl,
        iteratedDeriv_const_smul_field, smul_eq_mul]
    rw [heq_d, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hϖ0.le]
    calc ϖ * ‖iteratedDeriv (j + 1) (fun w : ℂ => (ϖ : ℂ) / (w + (ϖ : ℂ))) z‖
        ≤ ϖ * (((j + 1).factorial : ℝ) * (4 : ℝ) ^ (j + 1 + 1) * R ^ (-((j + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hbound1 hϖ0.le
      _ = ((j + 1).factorial : ℝ) * (4 : ℝ) ^ (j + 1 + 1) * ϖ * R ^ (-((j + 1 : ℕ) : ℝ)) := by
          ring

private lemma opNorm_pow_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) {B : ℝ} (hT : ‖T‖ ≤ B) (m : ℕ) : ‖T ^ m‖ ≤ B ^ m := by
  have hB : 0 ≤ B := (norm_nonneg T).trans hT
  induction m with
  | zero => rw [pow_zero, pow_zero, ContinuousLinearMap.one_def]; exact ContinuousLinearMap.norm_id_le
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul ih hT (norm_nonneg _) (by positivity))

set_option maxHeartbeats 400000 in
/-- **Lemma `ordinarykernelv4:bands`** (*Coarse ordinary observation bounds on every band*, paper
lines 19075–19179):
Given `a ≥ 1`, `P ≥ 1`, `0 < b ≤ 1/4`, `C_* > 0`, `ϖ ≥ 2a`, `ϖ ≤ c₂ P`, an open neighborhood `U`
of `{|Re z| ≤ b a}`, a reduced resolvent `RQ : ℂ → 𝒳 →L[ℂ] 𝒳` and observed inverse
`U_obs : ℂ → 𝒳 →L[ℂ] Y₀` (with `∂_z RQ = -RQ²`, `∂_z U_obs = -U_obs ∘ RQ` on `U`), pin functional
`ℓ : Y₀ →L[ℂ] ℂ` (`‖ℓ‖ ≤ N / P`), geometric column `F_a : Y₀` (`‖F_a‖ ≤ N P`), ordinary resolvent
bounds `‖RQ(z)‖ ≤ N R^{-3/4}` (`R ≤ C_* P²`) and `‖RQ(z)‖ ≤ N R^{-1}` (`R ≥ C_* P²`), the coarse
low-range observation bound (from `ordinarykernelv4_trace` + `band_ratio`) and high-range
observation bound (`highv4:mixed`), the filtered ordinary multiplier
`M_ord(z) = (U_obs(z) - k(z) • F_a, k(z), v(z))` and raw pin multiplier `ℓ ∘ U_obs(z)` are
holomorphic on `U ∩ {|Re z| > -ϖ/2}` and satisfy (`ordinarykernelv4:low`), (`ordinarykernelv4:high`),
and the raw-pin bounds with an extra `P^{-1}` factor for EVERY integer `j ≥ 0`. -/
theorem ordinarykernelv4_bands
    {𝒳 Y₀ : Type*} [NormedAddCommGroup 𝒳] [NormedSpace ℂ 𝒳]
    [NormedAddCommGroup Y₀] [NormedSpace ℂ Y₀] [CompleteSpace Y₀]
    {a b P ϖ c₂ Cstar N : ℝ}
    (ha : 1 ≤ a) (hP : 1 ≤ P) (hb : b ≤ 1 / 4) (hϖa : 2 * a ≤ ϖ) (hϖ2 : ϖ ≤ c₂ * P)
    (hCs : 0 < Cstar) (hN : 1 ≤ N)
    {U : Set ℂ} (hU : IsOpen U) (hU_sub : ∀ z : ℂ, |z.re| ≤ b * a → z ∈ U)
    (RQ : ℂ → 𝒳 →L[ℂ] 𝒳) (U_obs : ℂ → 𝒳 →L[ℂ] Y₀)
    (hRQ_d : ∀ z ∈ U, HasDerivAt RQ (-(RQ z * RQ z)) z)
    (hU_d : ∀ z ∈ U, HasDerivAt U_obs (-((U_obs z).comp (RQ z))) z)
    (ℓ : Y₀ →L[ℂ] ℂ) (Fa : Y₀)
    (hℓ : ‖ℓ‖ ≤ N / P) (hFa : ‖Fa‖ ≤ N * P)
    -- Ordinary inverse and observed inverse bounds on `{|Re z| ≤ b a}`
    (hRQ_low : ∀ z : ℂ, |z.re| ≤ b * a → a + |z.im| ≤ Cstar * P ^ 2 →
      ‖RQ z‖ ≤ N * (a + |z.im|) ^ (-(3 : ℝ) / 4))
    (hRQ_high : ∀ z : ℂ, |z.re| ≤ b * a → Cstar * P ^ 2 ≤ a + |z.im| →
      ‖RQ z‖ ≤ N * (a + |z.im|) ^ (-(1 : ℝ)))
    -- Coarse observation bound from `ordinarykernelv4_trace`:
    -- `‖U_obs z‖ ≤ N * (P * ‖RQ z‖ + √P * ‖RQ z‖^{3/4})` below `C_* P²`
    (hobs_low : ∀ z : ℂ, |z.re| ≤ b * a → a + |z.im| ≤ Cstar * P ^ 2 →
      ‖U_obs z‖ ≤ N * (P * ‖RQ z‖ + √P * ‖RQ z‖ ^ ((3 : ℝ) / 4)))
    -- High-frequency observed bound (`highv4:mixed`) above `C_* P²`
    (hobs_high : ∀ z : ℂ, |z.re| ≤ b * a → Cstar * P ^ 2 ≤ a + |z.im| →
      ‖U_obs z‖ ≤ N * √P * (a + |z.im|) ^ (-(3 : ℝ) / 4)) :
    let V : Set ℂ := U ∩ {z : ℂ | -(ϖ / 2) < z.re}
    let pinM : ℂ → 𝒳 →L[ℂ] ℂ := fun z => ℓ.comp (U_obs z)
    let kM : ℂ → 𝒳 →L[ℂ] ℂ := fun z => ((ϖ : ℂ) / (z + (ϖ : ℂ))) • pinM z
    let vM : ℂ → 𝒳 →L[ℂ] ℂ := fun z => (z * (ϖ : ℂ) / (z + (ϖ : ℂ))) • pinM z
    let WM : ℂ → 𝒳 →L[ℂ] Y₀ := fun z => U_obs z - (kM z).smulRight Fa
    IsOpen V ∧
    (∀ z : ℂ, |z.re| ≤ b * a → z ∈ V) ∧
    DifferentiableOn ℂ WM V ∧ DifferentiableOn ℂ kM V ∧ DifferentiableOn ℂ vM V ∧
    DifferentiableOn ℂ pinM V ∧
    ∃ C_band : ℕ → ℝ, ∀ j : ℕ, 0 < C_band j ∧
      ∀ z : ℂ, |z.re| ≤ b * a →
        let R := a + |z.im|
        (R ≤ Cstar * P ^ 2 →
          ‖iteratedDeriv j WM z‖ + ‖iteratedDeriv j kM z‖ + ‖iteratedDeriv j vM z‖ ≤
            C_band j * N ^ (j + 4) * P * R ^ (-(3 * ((j : ℝ) + 1) / 4)) ∧
          ‖iteratedDeriv j pinM z‖ ≤
            C_band j * N ^ (j + 4) * R ^ (-(3 * ((j : ℝ) + 1) / 4))) ∧
        (Cstar * P ^ 2 ≤ R →
          ‖iteratedDeriv j WM z‖ + ‖iteratedDeriv j kM z‖ + ‖iteratedDeriv j vM z‖ ≤
            C_band j * N ^ (j + 4) * √P * R ^ (-(3 : ℝ) / 4 - (j : ℝ)) ∧
          ‖iteratedDeriv j pinM z‖ ≤
            C_band j * N ^ (j + 4) * P ^ (-(1 : ℝ) / 2) * R ^ (-(3 : ℝ) / 4 - (j : ℝ))) := by
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < P := by linarith
  have hϖ0 : 0 < ϖ := by linarith
  have hc₂ : 0 < c₂ := by
    have : 0 < c₂ * P := by linarith
    exact pos_of_mul_pos_left this hP0.le
  obtain ⟨hUf_open, hUf_sub, hφ1_diff, hφ2_diff, hfilt_bd⟩ := scalar_filter_deriv_bounds ha0 hb hϖa
  set V : Set ℂ := U ∩ {z : ℂ | -(ϖ / 2) < z.re}
  have hV_open : IsOpen V := hU.inter hUf_open
  have hV_sub : ∀ z : ℂ, |z.re| ≤ b * a → z ∈ V := fun z hz => ⟨hU_sub z hz, hUf_sub z hz⟩
  have hV_U : V ⊆ U := inter_subset_left
  have hV_Uf : V ⊆ {z : ℂ | -(ϖ / 2) < z.re} := inter_subset_right
  set pinM : ℂ → 𝒳 →L[ℂ] ℂ := fun z => ℓ.comp (U_obs z)
  set kM : ℂ → 𝒳 →L[ℂ] ℂ := fun z => ((ϖ : ℂ) / (z + (ϖ : ℂ))) • pinM z
  set vM : ℂ → 𝒳 →L[ℂ] ℂ := fun z => (z * (ϖ : ℂ) / (z + (ϖ : ℂ))) • pinM z
  set WM : ℂ → 𝒳 →L[ℂ] Y₀ := fun z => U_obs z - (kM z).smulRight Fa
  have hU_diff : DifferentiableOn ℂ U_obs V := fun z hz =>
    (hU_d z (hV_U hz)).differentiableAt.differentiableWithinAt
  have hpin_d : ∀ z ∈ U, HasDerivAt pinM (-((pinM z).comp (RQ z))) z := by
    intro z hz
    have hcomp : HasDerivAt (fun w => (ContinuousLinearMap.compL ℂ 𝒳 Y₀ ℂ ℓ) (U_obs w))
        ((ContinuousLinearMap.compL ℂ 𝒳 Y₀ ℂ ℓ) (-((U_obs z).comp (RQ z)))) z :=
      (ContinuousLinearMap.compL ℂ 𝒳 Y₀ ℂ ℓ).hasFDerivAt.comp_hasDerivAt z (hU_d z hz)
    refine hcomp.congr_deriv ?_
    ext x; simp [pinM, ContinuousLinearMap.compL_apply]
  have hpin_diff : DifferentiableOn ℂ pinM V := fun z hz =>
    (hpin_d z (hV_U hz)).differentiableAt.differentiableWithinAt
  have hk_diff : DifferentiableOn ℂ kM V := (hφ1_diff.mono hV_Uf).smul hpin_diff
  have hv_diff : DifferentiableOn ℂ vM V := (hφ2_diff.mono hV_Uf).smul hpin_diff
  have hW_diff : DifferentiableOn ℂ WM V := by
    set L : (𝒳 →L[ℂ] ℂ) →L[ℂ] (𝒳 →L[ℂ] Y₀) := (ContinuousLinearMap.smulRightL ℂ 𝒳 Y₀).flip Fa
    have h1 : WM = fun z => U_obs z - L (kM z) := rfl
    rw [h1]
    exact hU_diff.sub (L.differentiable.comp_differentiableOn hk_diff)
  refine ⟨hV_open, hV_sub, hW_diff, hk_diff, hv_diff, hpin_diff, ?_⟩
  -- Derivative formulas for `U_obs` and `pinM`
  have hiter_U := iteratedDeriv_comp_resolvent_right hU hRQ_d hU_d
  have hiter_pin := iteratedDeriv_comp_resolvent_right hU hRQ_d hpin_d
  -- Zeroth-order bound for `U_obs` in the low range using `band_ratio`
  set K_low0 : ℝ := 1 + Cstar ^ ((3 : ℝ) / 16)
  have hKlow0_pos : 0 < K_low0 := by unfold K_low0; positivity
  have hU_low0 : ∀ z : ℂ, |z.re| ≤ b * a → a + |z.im| ≤ Cstar * P ^ 2 →
      ‖U_obs z‖ ≤ K_low0 * N ^ 2 * P * (a + |z.im|) ^ (-(3 : ℝ) / 4) := by
    intro z hz hR_le
    set R := a + |z.im|
    have hR0 : 0 < R := by unfold R; linarith [abs_nonneg z.im]
    have h1 := hobs_low z hz hR_le
    have hRQ := hRQ_low z hz hR_le
    have hRQ34 : ‖RQ z‖ ^ ((3 : ℝ) / 4) ≤ N * R ^ (-(9 : ℝ) / 16) := by
      have hN34 : N ^ ((3 : ℝ) / 4) ≤ N := by
        calc N ^ ((3 : ℝ) / 4) ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
          _ = N := Real.rpow_one N
      calc ‖RQ z‖ ^ ((3 : ℝ) / 4) ≤ (N * R ^ (-(3 : ℝ) / 4)) ^ ((3 : ℝ) / 4) :=
            Real.rpow_le_rpow (norm_nonneg _) hRQ (by norm_num)
        _ = N ^ ((3 : ℝ) / 4) * (R ^ (-(3 : ℝ) / 4)) ^ ((3 : ℝ) / 4) :=
            Real.mul_rpow (by linarith) (by positivity)
        _ = N ^ ((3 : ℝ) / 4) * R ^ (-(9 : ℝ) / 16) := by
            rw [← Real.rpow_mul hR0.le]; congr 2; ring
        _ ≤ N * R ^ (-(9 : ℝ) / 16) := mul_le_mul_of_nonneg_right hN34 (by positivity)
    have hbr := band_ratio hP0 hR0 hCs hR_le
    have hP78 : P ^ ((7 : ℝ) / 8) ≤ P := by
      calc P ^ ((7 : ℝ) / 8) ≤ P ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP (by norm_num)
        _ = P := Real.rpow_one P
    have hterm2 : √P * ‖RQ z‖ ^ ((3 : ℝ) / 4) ≤
        Cstar ^ ((3 : ℝ) / 16) * N * P * R ^ (-(3 : ℝ) / 4) := by
      calc √P * ‖RQ z‖ ^ ((3 : ℝ) / 4)
          ≤ P ^ ((1 : ℝ) / 2) * (N * R ^ (-(9 : ℝ) / 16)) := by
            rw [Real.sqrt_eq_rpow]
            exact mul_le_mul_of_nonneg_left hRQ34 (by positivity)
        _ = N * (P ^ ((1 : ℝ) / 2) * R ^ (-(9 : ℝ) / 16)) := by ring
        _ ≤ N * (Cstar ^ ((3 : ℝ) / 16) * P ^ ((7 : ℝ) / 8) * R ^ (-(3 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left hbr (by linarith)
        _ ≤ N * (Cstar ^ ((3 : ℝ) / 16) * P * R ^ (-(3 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hP78 (by positivity)) (by positivity)) (by linarith)
        _ = Cstar ^ ((3 : ℝ) / 16) * N * P * R ^ (-(3 : ℝ) / 4) := by ring
    have hterm1 : P * ‖RQ z‖ ≤ N * P * R ^ (-(3 : ℝ) / 4) := by
      calc P * ‖RQ z‖ ≤ P * (N * R ^ (-(3 : ℝ) / 4)) := mul_le_mul_of_nonneg_left hRQ hP0.le
        _ = N * P * R ^ (-(3 : ℝ) / 4) := by ring
    calc ‖U_obs z‖ ≤ N * (P * ‖RQ z‖ + √P * ‖RQ z‖ ^ ((3 : ℝ) / 4)) := h1
      _ ≤ N * (N * P * R ^ (-(3 : ℝ) / 4) + Cstar ^ ((3 : ℝ) / 16) * N * P * R ^ (-(3 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by linarith)
      _ = K_low0 * N ^ 2 * P * R ^ (-(3 : ℝ) / 4) := by unfold K_low0; ring
  -- Explicit derivative constants `C_band j`
  set C_band : ℕ → ℝ := fun j =>
    (3 + c₂) * ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ j * (j.factorial : ℝ) * (4 : ℝ) ^ (j + 1) * K_low0
  refine ⟨C_band, fun j => ⟨by unfold C_band; positivity, fun z hz => ?_⟩⟩
  set R := a + |z.im|
  have hR1 : 1 ≤ R := by unfold R; linarith [abs_nonneg z.im]
  have hR0 : 0 < R := by linarith
  have hN_pow : ∀ m : ℕ, m ≤ j + 4 → N ^ m ≤ N ^ (j + 4) := fun m hm =>
    pow_le_pow_right₀ hN hm
  -- Helper: bound `iteratedDeriv j (fun w => φ w • pinM w) z` from Leibniz rule
  have hleib : ∀ {φ : ℂ → ℂ} {Aφ Bpin α : ℝ},
      DifferentiableOn ℂ φ V → 0 ≤ Aφ → 0 ≤ Bpin →
      (∀ k ≤ j, ‖iteratedDeriv k φ z‖ ≤ (k.factorial : ℝ) * (4 : ℝ) ^ (k + 1) * Aφ * R ^ (-(k : ℝ))) →
      (∀ m ≤ j, ‖iteratedDeriv m pinM z‖ ≤
          (m.factorial : ℝ) * Bpin * R ^ (-(3 : ℝ) / 4 - α * (m : ℝ))) →
      α ≤ 1 →
      ‖iteratedDeriv j (fun w => φ w • pinM w) z‖ ≤
        ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ j * (j.factorial : ℝ) * (4 : ℝ) ^ (j + 1) *
          Aφ * Bpin * R ^ (-(3 : ℝ) / 4 - α * (j : ℝ)) := by
    intro φ Aφ Bpin α hφ_d hAφ hBpin hφ_bd hpin_bd hα1
    rw [iteratedDeriv_smul_holo hV_open hφ_d hpin_diff j z (hV_sub z hz)]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ k ∈ Finset.range (j + 1),
        ‖(j.choose k : ℂ) • (iteratedDeriv k φ z • iteratedDeriv (j - k) pinM z)‖ ≤
          (2 : ℝ) ^ j * (j.factorial : ℝ) * (4 : ℝ) ^ (j + 1) *
            Aφ * Bpin * R ^ (-(3 : ℝ) / 4 - α * (j : ℝ)) := by
      intro k hk
      have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [norm_smul, norm_smul, Complex.norm_natCast]
      have h1 := hφ_bd k hkj
      have h2 := hpin_bd (j - k) (Nat.sub_le j k)
      have hchoose : (j.choose k : ℝ) ≤ (2 : ℝ) ^ j := by
        exact_mod_cast Nat.choose_le_two_pow j k
      have hfac : (k.factorial : ℝ) * ((j - k).factorial : ℝ) ≤ (j.factorial : ℝ) := by
        have hmul : k.factorial * (j - k).factorial ≤ j.factorial := by
          have := Nat.choose_mul_factorial_mul_factorial hkj
          have hpos : 1 ≤ j.choose k := Nat.choose_pos hkj
          nlinarith
        exact_mod_cast hmul
      have h4pow : (4 : ℝ) ^ (k + 1) ≤ (4 : ℝ) ^ (j + 1) :=
        pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hkj)
      have hRexp : R ^ (-(k : ℝ)) * R ^ (-(3 : ℝ) / 4 - α * ((j - k : ℕ) : ℝ)) ≤
          R ^ (-(3 : ℝ) / 4 - α * (j : ℝ)) := by
        rw [← Real.rpow_add hR0]
        refine Real.rpow_le_rpow_of_exponent_le hR1 ?_
        rw [Nat.cast_sub hkj]
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith
      calc (j.choose k : ℝ) * (‖iteratedDeriv k φ z‖ * ‖iteratedDeriv (j - k) pinM z‖)
          ≤ (2 : ℝ) ^ j *
              (((k.factorial : ℝ) * (4 : ℝ) ^ (k + 1) * Aφ * R ^ (-(k : ℝ))) *
               (((j - k).factorial : ℝ) * Bpin * R ^ (-(3 : ℝ) / 4 - α * ((j - k : ℕ) : ℝ)))) :=
            mul_le_mul hchoose
              (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
        _ = (2 : ℝ) ^ j * ((k.factorial : ℝ) * ((j - k).factorial : ℝ)) * (4 : ℝ) ^ (k + 1) *
              Aφ * Bpin * (R ^ (-(k : ℝ)) * R ^ (-(3 : ℝ) / 4 - α * ((j - k : ℕ) : ℝ))) := by ring
        _ ≤ (2 : ℝ) ^ j * (j.factorial : ℝ) * (4 : ℝ) ^ (j + 1) *
              Aφ * Bpin * R ^ (-(3 : ℝ) / 4 - α * (j : ℝ)) := by
            have hA : (2 : ℝ) ^ j * ((k.factorial : ℝ) * ((j - k).factorial : ℝ)) * (4 : ℝ) ^ (k + 1) ≤
                (2 : ℝ) ^ j * (j.factorial : ℝ) * (4 : ℝ) ^ (j + 1) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hfac (by positivity)) h4pow (by positivity) (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hAφ) hBpin)
              hRexp (by positivity) (by positivity)
    exact (Finset.sum_le_sum hterm).trans (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring_nf; rfl)
  -- Helper: `iteratedDeriv j WM z = iteratedDeriv j U_obs z - (iteratedDeriv j kM z).smulRight Fa`
  have hW_iter : ‖iteratedDeriv j WM z‖ ≤ ‖iteratedDeriv j U_obs z‖ + ‖iteratedDeriv j kM z‖ * ‖Fa‖ := by
    set L : (𝒳 →L[ℂ] ℂ) →L[ℂ] (𝒳 →L[ℂ] Y₀) := (ContinuousLinearMap.smulRightL ℂ 𝒳 Y₀).flip Fa
    have hiter_sub : ∀ n : ℕ, ∀ w ∈ V,
        iteratedDeriv n WM w = iteratedDeriv n U_obs w - L (iteratedDeriv n kM w) := by
      intro n
      induction n with
      | zero => intro w _; simp [iteratedDeriv_zero, WM, L]
      | succ n ih =>
        intro w hw
        rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ]
        have hev : iteratedDeriv n WM =ᶠ[𝓝 w] fun u => iteratedDeriv n U_obs u - L (iteratedDeriv n kM u) := by
          filter_upwards [hV_open.mem_nhds hw] with u hu; exact ih u hu
        rw [hev.deriv_eq]
        have hU_n : DifferentiableOn ℂ (iteratedDeriv n U_obs) V := by
          clear ih hev; induction n with
          | zero => simpa [iteratedDeriv_zero] using hU_diff
          | succ m ihm => simpa [iteratedDeriv_succ] using ihm.deriv hV_open
        have hk_n : DifferentiableOn ℂ (iteratedDeriv n kM) V := by
          clear ih hev hU_n; induction n with
          | zero => simpa [iteratedDeriv_zero] using hk_diff
          | succ m ihm => simpa [iteratedDeriv_succ] using ihm.deriv hV_open
        have hd1 := (hU_n.differentiableAt (hV_open.mem_nhds hw)).hasDerivAt
        have hd2 := L.hasFDerivAt.comp_hasDerivAt w (hk_n.differentiableAt (hV_open.mem_nhds hw)).hasDerivAt
        exact (hd1.sub hd2).deriv
    rw [hiter_sub j z (hV_sub z hz)]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    exact norm_smulRight_le' (iteratedDeriv j kM z) Fa
  set Mj := ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ j * (j.factorial : ℝ) * (4 : ℝ) ^ (j + 1) * K_low0
  have hKlow0_ge1 : 1 ≤ K_low0 := by unfold K_low0; linarith [Real.rpow_nonneg hCs.le ((3 : ℝ) / 16)]
  have hMj_ge_fac : (j.factorial : ℝ) * K_low0 ≤ Mj := by
    unfold Mj
    have h1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ j * (4 : ℝ) ^ (j + 1) := by
      have ha1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
      have hb1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hc1 : (1 : ℝ) ≤ (4 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ)) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ j)]
    calc (j.factorial : ℝ) * K_low0 = 1 * ((j.factorial : ℝ) * K_low0) := (one_mul _).symm
      _ ≤ (((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ j * (4 : ℝ) ^ (j + 1)) * ((j.factorial : ℝ) * K_low0) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  have hC_eq : C_band j = (3 + c₂) * Mj := by unfold C_band Mj; ring
  constructor
  · -- Low range: `R ≤ C_* P²`
    intro hR_low
    have hRQ_z := hRQ_low z hz hR_low
    have hU_z := hU_low0 z hz hR_low
    have hRQ_pow : ∀ m : ℕ, ‖RQ z ^ m‖ ≤ N ^ m * R ^ (-(3 : ℝ) / 4 * (m : ℝ)) := by
      intro m
      have h1 : ‖RQ z ^ m‖ ≤ (N * R ^ (-(3 : ℝ) / 4)) ^ m := opNorm_pow_le (RQ z) hRQ_z m
      rw [mul_pow, ← Real.rpow_natCast (R ^ (-(3 : ℝ) / 4)) m, ← Real.rpow_mul hR0.le] at h1
      exact h1
    have hU_m : ∀ m : ℕ, ‖iteratedDeriv m U_obs z‖ ≤
        (m.factorial : ℝ) * (K_low0 * N ^ (m + 2) * P) * R ^ (-(3 : ℝ) / 4 - (3 : ℝ) / 4 * (m : ℝ)) := by
      intro m
      rw [hiter_U m z (hU_sub z hz), norm_smul, norm_mul, norm_pow, norm_neg, norm_one,
        one_pow, one_mul, Complex.norm_natCast]
      have hRcomb : R ^ (-(3 : ℝ) / 4) * R ^ (-(3 : ℝ) / 4 * (m : ℝ)) =
          R ^ (-(3 : ℝ) / 4 - (3 : ℝ) / 4 * (m : ℝ)) := by
        rw [← Real.rpow_add hR0]; congr 1; ring
      calc (m.factorial : ℝ) * ‖(U_obs z).comp (RQ z ^ m)‖
          ≤ (m.factorial : ℝ) * (‖U_obs z‖ * ‖RQ z ^ m‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (by positivity)
        _ ≤ (m.factorial : ℝ) * ((K_low0 * N ^ 2 * P * R ^ (-(3 : ℝ) / 4)) *
              (N ^ m * R ^ (-(3 : ℝ) / 4 * (m : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hU_z (hRQ_pow m) (norm_nonneg _) (by positivity)) (by positivity)
        _ = (m.factorial : ℝ) * (K_low0 * (N ^ 2 * N ^ m) * P) *
              (R ^ (-(3 : ℝ) / 4) * R ^ (-(3 : ℝ) / 4 * (m : ℝ))) := by ring
        _ = (m.factorial : ℝ) * (K_low0 * N ^ (m + 2) * P) *
              R ^ (-(3 : ℝ) / 4 - (3 : ℝ) / 4 * (m : ℝ)) := by
            rw [hRcomb, ← pow_add, add_comm 2 m]
    have hpin_m : ∀ m ≤ j, ‖iteratedDeriv m pinM z‖ ≤
        (m.factorial : ℝ) * (K_low0 * N ^ (j + 3)) * R ^ (-(3 : ℝ) / 4 - (3 : ℝ) / 4 * (m : ℝ)) := by
      intro m hm
      rw [hiter_pin m z (hU_sub z hz), norm_smul, norm_mul, norm_pow, norm_neg, norm_one,
        one_pow, one_mul, Complex.norm_natCast]
      have hpin0 : ‖pinM z‖ ≤ K_low0 * N ^ 3 * R ^ (-(3 : ℝ) / 4) := by
        calc ‖pinM z‖ ≤ ‖ℓ‖ * ‖U_obs z‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (N / P) * (K_low0 * N ^ 2 * P * R ^ (-(3 : ℝ) / 4)) :=
              mul_le_mul hℓ hU_z (norm_nonneg _) (by positivity)
          _ = K_low0 * N ^ 3 * R ^ (-(3 : ℝ) / 4) := by field_simp
      have hN3m : N ^ 3 * N ^ m ≤ N ^ (j + 3) := by
        rw [← pow_add]; exact pow_le_pow_right₀ hN (by omega)
      have hRcomb : R ^ (-(3 : ℝ) / 4) * R ^ (-(3 : ℝ) / 4 * (m : ℝ)) =
          R ^ (-(3 : ℝ) / 4 - (3 : ℝ) / 4 * (m : ℝ)) := by
        rw [← Real.rpow_add hR0]; congr 1; ring
      calc (m.factorial : ℝ) * ‖(pinM z).comp (RQ z ^ m)‖
          ≤ (m.factorial : ℝ) * (‖pinM z‖ * ‖RQ z ^ m‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (by positivity)
        _ ≤ (m.factorial : ℝ) * ((K_low0 * N ^ 3 * R ^ (-(3 : ℝ) / 4)) *
              (N ^ m * R ^ (-(3 : ℝ) / 4 * (m : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hpin0 (hRQ_pow m) (norm_nonneg _) (by positivity)) (by positivity)
        _ = (m.factorial : ℝ) * (K_low0 * (N ^ 3 * N ^ m)) *
              (R ^ (-(3 : ℝ) / 4) * R ^ (-(3 : ℝ) / 4 * (m : ℝ))) := by ring
        _ ≤ (m.factorial : ℝ) * (K_low0 * N ^ (j + 3)) *
              R ^ (-(3 : ℝ) / 4 - (3 : ℝ) / 4 * (m : ℝ)) := by
            rw [hRcomb]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN3m hKlow0_pos.le) (by positivity))
              (by positivity)
    have hexp_eq : -(3 : ℝ) / 4 - (3 : ℝ) / 4 * (j : ℝ) = -(3 * ((j : ℝ) + 1) / 4) := by ring
    have hk_bd : ‖iteratedDeriv j kM z‖ ≤
        Mj * N ^ (j + 3) * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by
      have h := hleib (hφ1_diff.mono hV_Uf) zero_le_one (by positivity)
        (fun k _ => by simpa [mul_one] using (hfilt_bd k z hz).1) hpin_m (by norm_num)
      refine h.trans (le_of_eq ?_); unfold Mj; rw [hexp_eq]; ring
    have hv_bd : ‖iteratedDeriv j vM z‖ ≤
        c₂ * Mj * N ^ (j + 3) * P * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by
      have h := hleib (hφ2_diff.mono hV_Uf) (by positivity : 0 ≤ c₂ * P) (by positivity)
        (fun k _ => (hfilt_bd k z hz).2.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hϖ2 (by positivity)) (by positivity))) hpin_m (by norm_num)
      refine h.trans (le_of_eq ?_); unfold Mj; rw [hexp_eq]; ring
    constructor
    · have hU_j : ‖iteratedDeriv j U_obs z‖ ≤ Mj * N ^ (j + 4) * P * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by
        have h1 := hU_m j; rw [hexp_eq] at h1
        have hN1 : N ^ (j + 2) ≤ N ^ (j + 4) := hN_pow (j + 2) (by omega)
        calc ‖iteratedDeriv j U_obs z‖
            ≤ ((j.factorial : ℝ) * K_low0) * N ^ (j + 2) * P * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by linarith
          _ ≤ Mj * N ^ (j + 4) * P * R ^ (-(3 * ((j : ℝ) + 1) / 4)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul hMj_ge_fac hN1 (by positivity) (by positivity)) hP0.le)
                (by positivity)
      have hkFa : ‖iteratedDeriv j kM z‖ * ‖Fa‖ ≤ Mj * N ^ (j + 4) * P * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by
        calc ‖iteratedDeriv j kM z‖ * ‖Fa‖
            ≤ (Mj * N ^ (j + 3) * R ^ (-(3 * ((j : ℝ) + 1) / 4))) * (N * P) :=
              mul_le_mul hk_bd hFa (norm_nonneg _) (by positivity)
          _ = Mj * (N ^ (j + 3) * N) * P * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by ring
          _ = Mj * N ^ (j + 4) * P * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by rw [← pow_succ]
      have hk_j : ‖iteratedDeriv j kM z‖ ≤ Mj * N ^ (j + 4) * P * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by
        have hN1 : N ^ (j + 3) ≤ N ^ (j + 4) := hN_pow (j + 3) (by omega)
        calc ‖iteratedDeriv j kM z‖
            ≤ Mj * N ^ (j + 3) * 1 * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by simpa [mul_one] using hk_bd
          _ ≤ Mj * N ^ (j + 4) * P * R ^ (-(3 * ((j : ℝ) + 1) / 4)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul_of_nonneg_left hN1 (by positivity)) hP zero_le_one (by positivity))
                (by positivity)
      have hv_j : ‖iteratedDeriv j vM z‖ ≤ c₂ * Mj * N ^ (j + 4) * P * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by
        have hN1 : N ^ (j + 3) ≤ N ^ (j + 4) := hN_pow (j + 3) (by omega)
        exact hv_bd.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN1 (by positivity)) hP0.le)
          (by positivity))
      rw [hC_eq]; linarith
    · have h1 := hpin_m j le_rfl; rw [hexp_eq] at h1
      have hN1 : N ^ (j + 3) ≤ N ^ (j + 4) := hN_pow (j + 3) (by omega)
      have hC_ge : (j.factorial : ℝ) * K_low0 ≤ C_band j := by
        rw [hC_eq]
        exact hMj_ge_fac.trans (le_mul_of_one_le_left (by positivity) (by linarith))
      calc ‖iteratedDeriv j pinM z‖
          ≤ ((j.factorial : ℝ) * K_low0) * N ^ (j + 3) * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by linarith
        _ ≤ C_band j * N ^ (j + 4) * R ^ (-(3 * ((j : ℝ) + 1) / 4)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hC_ge hN1 (by positivity) (by positivity)) (by positivity)
  · -- High range: `C_* P² ≤ R`
    intro hR_high
    have hRQ_z := hRQ_high z hz hR_high
    have hU_z := hobs_high z hz hR_high
    have hRQ_pow : ∀ m : ℕ, ‖RQ z ^ m‖ ≤ N ^ m * R ^ (-(m : ℝ)) := by
      intro m
      have h1 : ‖RQ z ^ m‖ ≤ (N * R ^ (-(1 : ℝ))) ^ m := opNorm_pow_le (RQ z) hRQ_z m
      rw [mul_pow, ← Real.rpow_natCast (R ^ (-(1 : ℝ))) m, ← Real.rpow_mul hR0.le] at h1
      simpa [neg_one_mul] using h1
    have hU_j : ‖iteratedDeriv j U_obs z‖ ≤
        Mj * N ^ (j + 4) * √P * R ^ (-(3 : ℝ) / 4 - (j : ℝ)) := by
      rw [hiter_U j z (hU_sub z hz), norm_smul, norm_mul, norm_pow, norm_neg, norm_one,
        one_pow, one_mul, Complex.norm_natCast]
      have hRcomb : R ^ (-(3 : ℝ) / 4) * R ^ (-(j : ℝ)) = R ^ (-(3 : ℝ) / 4 - (j : ℝ)) := by
        rw [← Real.rpow_add hR0, sub_eq_add_neg]
      have hN1 : N * N ^ j ≤ N ^ (j + 4) := by
        rw [← pow_succ']; exact hN_pow (j + 1) (by omega)
      have hfac_Mj : (j.factorial : ℝ) ≤ Mj :=
        (le_mul_of_one_le_right (by positivity) hKlow0_ge1).trans hMj_ge_fac
      calc (j.factorial : ℝ) * ‖(U_obs z).comp (RQ z ^ j)‖
          ≤ (j.factorial : ℝ) * (‖U_obs z‖ * ‖RQ z ^ j‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (by positivity)
        _ ≤ (j.factorial : ℝ) * ((N * √P * R ^ (-(3 : ℝ) / 4)) * (N ^ j * R ^ (-(j : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hU_z (hRQ_pow j) (norm_nonneg _) (by positivity)) (by positivity)
        _ = (j.factorial : ℝ) * (N * N ^ j) * √P * (R ^ (-(3 : ℝ) / 4) * R ^ (-(j : ℝ))) := by ring
        _ ≤ Mj * N ^ (j + 4) * √P * R ^ (-(3 : ℝ) / 4 - (j : ℝ)) := by
            rw [hRcomb]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul hfac_Mj hN1 (by positivity) (by positivity))
                (Real.sqrt_nonneg _)) (by positivity)
    have hpin0 : ‖pinM z‖ ≤ N ^ 2 * P ^ (-(1 : ℝ) / 2) * R ^ (-(3 : ℝ) / 4) := by
      have hPrat : √P / P = P ^ (-(1 : ℝ) / 2) := by
        calc √P / P = P ^ ((1 : ℝ) / 2) / P ^ (1 : ℝ) := by rw [Real.sqrt_eq_rpow, Real.rpow_one]
          _ = P ^ (-(1 : ℝ) / 2) := by rw [← Real.rpow_sub hP0]; congr 1; norm_num
      calc ‖pinM z‖ ≤ ‖ℓ‖ * ‖U_obs z‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (N / P) * (N * √P * R ^ (-(3 : ℝ) / 4)) :=
            mul_le_mul hℓ hU_z (norm_nonneg _) (by positivity)
        _ = N ^ 2 * (√P / P) * R ^ (-(3 : ℝ) / 4) := by ring
        _ = N ^ 2 * P ^ (-(1 : ℝ) / 2) * R ^ (-(3 : ℝ) / 4) := by rw [hPrat]
    have hpin_m : ∀ m ≤ j, ‖iteratedDeriv m pinM z‖ ≤
        (m.factorial : ℝ) * (K_low0 * N ^ (j + 2) * P ^ (-(1 : ℝ) / 2)) *
          R ^ (-(3 : ℝ) / 4 - 1 * (m : ℝ)) := by
      intro m hm
      rw [hiter_pin m z (hU_sub z hz), norm_smul, norm_mul, norm_pow, norm_neg, norm_one,
        one_pow, one_mul, Complex.norm_natCast]
      have hRcomb : R ^ (-(3 : ℝ) / 4) * R ^ (-(m : ℝ)) = R ^ (-(3 : ℝ) / 4 - 1 * (m : ℝ)) := by
        rw [← Real.rpow_add hR0]; congr 1; ring
      have hN2m : N ^ 2 * N ^ m ≤ K_low0 * N ^ (j + 2) := by
        rw [← pow_add]
        exact (pow_le_pow_right₀ hN (by omega)).trans (le_mul_of_one_le_left (by positivity) hKlow0_ge1)
      calc (m.factorial : ℝ) * ‖(pinM z).comp (RQ z ^ m)‖
          ≤ (m.factorial : ℝ) * (‖pinM z‖ * ‖RQ z ^ m‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (by positivity)
        _ ≤ (m.factorial : ℝ) * ((N ^ 2 * P ^ (-(1 : ℝ) / 2) * R ^ (-(3 : ℝ) / 4)) *
              (N ^ m * R ^ (-(m : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hpin0 (hRQ_pow m) (norm_nonneg _) (by positivity)) (by positivity)
        _ = (m.factorial : ℝ) * ((N ^ 2 * N ^ m) * P ^ (-(1 : ℝ) / 2)) *
              (R ^ (-(3 : ℝ) / 4) * R ^ (-(m : ℝ))) := by ring
        _ ≤ (m.factorial : ℝ) * (K_low0 * N ^ (j + 2) * P ^ (-(1 : ℝ) / 2)) *
              R ^ (-(3 : ℝ) / 4 - 1 * (m : ℝ)) := by
            rw [hRcomb]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hN2m (by positivity)) (by positivity))
              (by positivity)
    have hP_half : P ^ (-(1 : ℝ) / 2) * P = √P := by
      calc P ^ (-(1 : ℝ) / 2) * P = P ^ (-(1 : ℝ) / 2) * P ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = √P := by rw [← Real.rpow_add hP0, Real.sqrt_eq_rpow]; congr 1; norm_num
    have hP_le_sqrt : P ^ (-(1 : ℝ) / 2) ≤ √P := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hP (by norm_num)
    have hk_bd : ‖iteratedDeriv j kM z‖ ≤
        Mj * N ^ (j + 2) * P ^ (-(1 : ℝ) / 2) * R ^ (-(3 : ℝ) / 4 - (j : ℝ)) := by
      have h := hleib (hφ1_diff.mono hV_Uf) zero_le_one (by positivity)
        (fun k _ => by simpa [mul_one] using (hfilt_bd k z hz).1) hpin_m le_rfl
      refine h.trans (le_of_eq ?_); unfold Mj; simp only [one_mul]; ring
    have hv_bd : ‖iteratedDeriv j vM z‖ ≤
        c₂ * Mj * N ^ (j + 2) * √P * R ^ (-(3 : ℝ) / 4 - (j : ℝ)) := by
      have h := hleib (hφ2_diff.mono hV_Uf) (by positivity : 0 ≤ c₂ * P) (by positivity)
        (fun k _ => (hfilt_bd k z hz).2.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hϖ2 (by positivity)) (by positivity))) hpin_m le_rfl
      refine h.trans (le_of_eq ?_)
      unfold Mj; simp only [one_mul]
      calc ((j + 1 : ℕ) : ℝ) * 2 ^ j * (j.factorial : ℝ) * 4 ^ (j + 1) * (c₂ * P) *
              (K_low0 * N ^ (j + 2) * P ^ (-(1 : ℝ) / 2)) * R ^ (-(3 : ℝ) / 4 - (j : ℝ))
          = c₂ * (((j + 1 : ℕ) : ℝ) * 2 ^ j * (j.factorial : ℝ) * 4 ^ (j + 1) * K_low0) *
              N ^ (j + 2) * (P ^ (-(1 : ℝ) / 2) * P) * R ^ (-(3 : ℝ) / 4 - (j : ℝ)) := by ring
        _ = _ := by rw [hP_half]
    constructor
    · have hkFa : ‖iteratedDeriv j kM z‖ * ‖Fa‖ ≤
          Mj * N ^ (j + 4) * √P * R ^ (-(3 : ℝ) / 4 - (j : ℝ)) := by
        have hN3 : N ^ (j + 2) * N ≤ N ^ (j + 4) := by
          rw [← pow_succ]; exact hN_pow (j + 3) (by omega)
        calc ‖iteratedDeriv j kM z‖ * ‖Fa‖
            ≤ (Mj * N ^ (j + 2) * P ^ (-(1 : ℝ) / 2) * R ^ (-(3 : ℝ) / 4 - (j : ℝ))) * (N * P) :=
              mul_le_mul hk_bd hFa (norm_nonneg _) (by positivity)
          _ = Mj * (N ^ (j + 2) * N) * (P ^ (-(1 : ℝ) / 2) * P) * R ^ (-(3 : ℝ) / 4 - (j : ℝ)) := by ring
          _ = Mj * (N ^ (j + 2) * N) * √P * R ^ (-(3 : ℝ) / 4 - (j : ℝ)) := by rw [hP_half]
          _ ≤ Mj * N ^ (j + 4) * √P * R ^ (-(3 : ℝ) / 4 - (j : ℝ)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN3 (by positivity)) (Real.sqrt_nonneg _))
                (by positivity)
      have hk_j : ‖iteratedDeriv j kM z‖ ≤
          Mj * N ^ (j + 4) * √P * R ^ (-(3 : ℝ) / 4 - (j : ℝ)) := by
        have hN2 : N ^ (j + 2) ≤ N ^ (j + 4) := hN_pow (j + 2) (by omega)
        exact hk_bd.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left hN2 (by positivity)) hP_le_sqrt (by positivity) (by positivity))
          (by positivity))
      have hv_j : ‖iteratedDeriv j vM z‖ ≤
          c₂ * Mj * N ^ (j + 4) * √P * R ^ (-(3 : ℝ) / 4 - (j : ℝ)) := by
        have hN2 : N ^ (j + 2) ≤ N ^ (j + 4) := hN_pow (j + 2) (by omega)
        exact hv_bd.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN2 (by positivity)) (Real.sqrt_nonneg _))
          (by positivity))
      rw [hC_eq]; linarith
    · have h1 := hpin_m j le_rfl; simp only [one_mul] at h1
      have hN2 : N ^ (j + 2) ≤ N ^ (j + 4) := hN_pow (j + 2) (by omega)
      have hC_ge : (j.factorial : ℝ) * K_low0 ≤ C_band j := by
        rw [hC_eq]; exact hMj_ge_fac.trans (le_mul_of_one_le_left (by positivity) (by linarith))
      calc ‖iteratedDeriv j pinM z‖
          ≤ ((j.factorial : ℝ) * K_low0) * N ^ (j + 2) * P ^ (-(1 : ℝ) / 2) *
              R ^ (-(3 : ℝ) / 4 - (j : ℝ)) := by linarith
        _ ≤ C_band j * N ^ (j + 4) * P ^ (-(1 : ℝ) / 2) * R ^ (-(3 : ℝ) / 4 - (j : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul hC_ge hN2 (by positivity) (by positivity)) (by positivity))
              (by positivity)

end OrdinaryKernelBands

/-! ### Part 4: Dyadic band inversion helpers + Theorem `ordinarykernelv4:theorem` -/

section DyadicThreeQuarterAndHalf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Reusable dyadic inversion for multipliers obeying `‖∂_z^k M(z)‖ ≤ D R^{-3(k+1)/4}`
for `k = 0, 1, 2` on `|Re z| ≤ b a` (`a ≥ 1`). -/
theorem dyadic_three_quarter_inversion :
    ∃ C : ℝ, 0 < C ∧ ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      {a b c D : ℝ} {M : ℂ → E} {U : Set ℂ},
      1 ≤ a → 0 < c → c < b → 0 ≤ D →
      IsOpen U → (∀ z : ℂ, |z.re| ≤ b * a → z ∈ U) → DifferentiableOn ℂ M U →
      (∀ z : ℂ, |z.re| ≤ b * a →
        ‖M z‖ ≤ D * (a + |z.im|) ^ (-(3 : ℝ) / 4) ∧
        ‖deriv M z‖ ≤ D * (a + |z.im|) ^ (-(3 : ℝ) / 2) ∧
        ‖deriv (deriv M) z‖ ≤ D * (a + |z.im|) ^ (-(9 : ℝ) / 4)) →
      ∃ K : ℝ → E, Integrable K volume ∧
        (∀ ω : ℝ, ∫ t : ℝ, Complex.exp (-(ω * t * I)) • K t = M (ω * I)) ∧
        (∀ t : ℝ, t ≠ 0 → |t| * Real.exp (b * a * |t|) * ‖K t‖ ≤ C * D) ∧
        (∀ q : ℕ, Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖K t‖) volume ∧
          ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K t‖ ≤
            C * (q.factorial : ℝ) / ((b - c) * a) ^ q * D) := by
  obtain ⟨C0, hC0, hinv⟩ := Dyadic.band_inversion
  refine ⟨32 * C0, by positivity, ?_⟩
  intro E _ _ _ a b c D M U ha hc hcb hD hU hsub hM hbd
  have ha0 : 0 < a := by linarith
  set B : ℕ → ℝ := fun j => 8 * D * (Dyadic.rad a j) ^ (-(3 : ℝ) / 4)
  set L : ℕ → ℝ := fun j => (Dyadic.rad a j) ^ ((3 : ℝ) / 4)
  have hrad1 : ∀ j : ℕ, 1 ≤ Dyadic.rad a j := fun j => by
    unfold Dyadic.rad
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) ha
  have hB0 : ∀ j, 0 ≤ B j := fun j => by unfold B; have := (Dyadic.rad_pos ha0 j).le; positivity
  have hL0 : ∀ j, 0 < L j := fun j => Real.rpow_pos_of_pos (Dyadic.rad_pos ha0 j) _
  have hLR : ∀ j, L j ≤ Dyadic.rad a j := fun j => by
    unfold L
    calc (Dyadic.rad a j) ^ ((3 : ℝ) / 4) ≤ (Dyadic.rad a j) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (hrad1 j) (by norm_num)
      _ = Dyadic.rad a j := Real.rpow_one _
  have hbw_eq : Dyadic.bandWeight a B L = fun j => (8 * D) * (Dyadic.rad a j) ^ (-(1 / 2 : ℝ)) := by
    funext j
    unfold Dyadic.bandWeight B L
    have hr0 := Dyadic.rad_pos ha0 j
    calc 8 * D * (Dyadic.rad a j) ^ (-(3 : ℝ) / 4) * (Dyadic.rad a j / (Dyadic.rad a j) ^ ((3 : ℝ) / 4))
        = (8 * D) * ((Dyadic.rad a j) ^ (-(3 : ℝ) / 4) * (Dyadic.rad a j) ^ (1 : ℝ) /
            (Dyadic.rad a j) ^ ((3 : ℝ) / 4)) := by rw [Real.rpow_one]; ring
      _ = (8 * D) * (Dyadic.rad a j) ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_add hr0, ← Real.rpow_sub hr0]; congr 2; norm_num
  obtain ⟨hs_rad, htsum_rad⟩ := summable_rad_neg_half ha0
  have hW_sum : Summable (Dyadic.bandWeight a B L) := by
    rw [hbw_eq]; exact hs_rad.mul_left (8 * D)
  have hW_le : ∑' j, Dyadic.bandWeight a B L j ≤ 32 * D := by
    rw [hbw_eq, tsum_mul_left]
    have ha_neg : a ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      calc a ^ (-(1 / 2 : ℝ)) ≤ a ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le ha (by norm_num)
        _ = 1 := Real.rpow_zero a
    calc 8 * D * ∑' j, (Dyadic.rad a j) ^ (-(1 / 2 : ℝ))
        ≤ 8 * D * (4 * a ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left htsum_rad (by positivity)
      _ ≤ 8 * D * (4 * 1) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha_neg (by norm_num)) (by positivity)
      _ = 32 * D := by ring
  have hBd : ∀ z : ℂ, |z.re| ≤ b * a → ‖M z‖ ≤ D := fun z hz => by
    have h1 := (hbd z hz).1
    have hR1 : 1 ≤ a + |z.im| := by linarith [abs_nonneg z.im]
    have hpow : (a + |z.im|) ^ (-(3 : ℝ) / 4) ≤ 1 := by
      calc (a + |z.im|) ^ (-(3 : ℝ) / 4) ≤ (a + |z.im|) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
        _ = 1 := Real.rpow_zero _
    exact h1.trans (mul_le_of_le_one_right hD hpow)
  have hband : ∀ σ ∈ ({-(b * a), b * a} : Set ℝ), ∀ j : ℕ, ∀ ω ∈ Dyadic.band a j,
      ‖M (σ + ω * I)‖ ≤ B j ∧ ‖deriv M (σ + ω * I)‖ ≤ B j / L j ∧
      ‖deriv (deriv M) (σ + ω * I)‖ ≤ B j / L j ^ 2 := by
    intro σ hσ j ω hω
    have hre : |(σ + (ω : ℂ) * I).re| ≤ b * a := by
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      have hb0 : 0 < b := hc.trans hcb
      rcases hσ with rfl | rfl <;> simp [abs_of_pos (by positivity : 0 < b * a)]
    have him : |(σ + (ω : ℂ) * I).im| = |ω| := by simp
    have hR_lb : Dyadic.rad a j / 2 ≤ a + |(σ + (ω : ℂ) * I).im| := by
      rw [him]; exact half_rad_le_a_add_abs ha0 hω
    have hr0 := Dyadic.rad_pos ha0 j
    have hr2_0 : 0 < Dyadic.rad a j / 2 := by positivity
    have hR_neg : ∀ p : ℝ, 0 < p → (a + |(σ + (ω : ℂ) * I).im|) ^ (-p) ≤
        (2 : ℝ) ^ p * (Dyadic.rad a j) ^ (-p) := fun p hp => by
      have h1 : (a + |(σ + (ω : ℂ) * I).im|) ^ (-p) ≤ (Dyadic.rad a j / 2) ^ (-p) :=
        Real.rpow_le_rpow_of_nonpos hr2_0 hR_lb (by linarith)
      rw [Real.div_rpow hr0.le (by norm_num : (0 : ℝ) ≤ 2),
        show (2 : ℝ) ^ (-p) = ((2 : ℝ) ^ p)⁻¹ from Real.rpow_neg (by norm_num) p,
        div_inv_eq_mul, mul_comm (Dyadic.rad a j ^ (-p))] at h1
      exact h1
    obtain ⟨h0, h1, h2⟩ := hbd (σ + (ω : ℂ) * I) hre
    refine ⟨?_, ?_, ?_⟩
    · have h2p : (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ 8 := by
        calc (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ (2 : ℝ) ^ (3 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 8 := by norm_num
      have hpow := hR_neg (3 / 4) (by norm_num)
      rw [show -((3 : ℝ) / 4) = -(3 : ℝ) / 4 by ring] at hpow
      calc ‖M (σ + ω * I)‖ ≤ D * ((2 : ℝ) ^ ((3 : ℝ) / 4) * (Dyadic.rad a j) ^ (-(3 : ℝ) / 4)) :=
            h0.trans (mul_le_mul_of_nonneg_left hpow hD)
        _ ≤ D * (8 * (Dyadic.rad a j) ^ (-(3 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2p (by positivity)) hD
        _ = B j := by unfold B; ring
    · have h2p : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 8 := by
        calc (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ (2 : ℝ) ^ (3 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 8 := by norm_num
      have hpow := hR_neg (3 / 2) (by norm_num)
      rw [show -((3 : ℝ) / 2) = -(3 : ℝ) / 2 by ring] at hpow
      have hBL : B j / L j = 8 * D * (Dyadic.rad a j) ^ (-(3 : ℝ) / 2) := by
        unfold B L; rw [mul_div_assoc, ← Real.rpow_sub hr0]; congr 2; norm_num
      rw [hBL]
      calc ‖deriv M (σ + ω * I)‖ ≤ D * ((2 : ℝ) ^ ((3 : ℝ) / 2) * (Dyadic.rad a j) ^ (-(3 : ℝ) / 2)) :=
            h1.trans (mul_le_mul_of_nonneg_left hpow hD)
        _ ≤ D * (8 * (Dyadic.rad a j) ^ (-(3 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2p (by positivity)) hD
        _ = 8 * D * (Dyadic.rad a j) ^ (-(3 : ℝ) / 2) := by ring
    · have h2p : (2 : ℝ) ^ ((9 : ℝ) / 4) ≤ 8 := by
        calc (2 : ℝ) ^ ((9 : ℝ) / 4) ≤ (2 : ℝ) ^ (3 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 8 := by norm_num
      have hpow := hR_neg (9 / 4) (by norm_num)
      rw [show -((9 : ℝ) / 4) = -(9 : ℝ) / 4 by ring] at hpow
      have hBL2 : B j / L j ^ 2 = 8 * D * (Dyadic.rad a j) ^ (-(9 : ℝ) / 4) := by
        unfold B L
        rw [← Real.rpow_natCast ((Dyadic.rad a j) ^ ((3 : ℝ) / 4)) 2, ← Real.rpow_mul hr0.le,
          mul_div_assoc, ← Real.rpow_sub hr0]
        congr 2; norm_num
      rw [hBL2]
      calc ‖deriv (deriv M) (σ + ω * I)‖
          ≤ D * ((2 : ℝ) ^ ((9 : ℝ) / 4) * (Dyadic.rad a j) ^ (-(9 : ℝ) / 4)) :=
            h2.trans (mul_le_mul_of_nonneg_left hpow hD)
        _ ≤ D * (8 * (Dyadic.rad a j) ^ (-(9 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2p (by positivity)) hD
        _ = 8 * D * (Dyadic.rad a j) ^ (-(9 : ℝ) / 4) := by ring
  obtain ⟨K, hK1, hK2, hK3, -, -, hK5⟩ := hinv ha0 hc hcb hB0 hL0 hLR hW_sum hU hsub hM hBd hband
  refine ⟨K, hK1, hK2, fun t ht => ?_, fun q => ⟨(hK5 q).1, ?_⟩⟩
  · calc |t| * Real.exp (b * a * |t|) * ‖K t‖
        ≤ C0 * ∑' j, Dyadic.bandWeight a B L j := hK3 t ht
      _ ≤ C0 * (32 * D) := mul_le_mul_of_nonneg_left hW_le hC0.le
      _ = 32 * C0 * D := by ring
  · calc ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖K t‖
        ≤ C0 * ((q.factorial : ℝ) / ((b - c) * a) ^ q) * ∑' j, Dyadic.bandWeight a B L j := (hK5 q).2
      _ ≤ C0 * ((q.factorial : ℝ) / ((b - c) * a) ^ q) * (32 * D) :=
          mul_le_mul_of_nonneg_left hW_le (by have : 0 < (b - c) * a := mul_pos (by linarith) ha0; positivity)
      _ = 32 * C0 * (q.factorial : ℝ) / ((b - c) * a) ^ q * D := by ring

/-- Reusable dyadic inversion for multipliers obeying `‖∂_z^k M(z)‖ ≤ D R^{-1/2 - 3k/4}`
for `k = 0, 1, 2` on `|Re z| ≤ b a` (`a ≥ 1`, used for ambient burning kernels `U_burn`). -/
theorem dyadic_half_inversion :
    ∃ C : ℝ, 0 < C ∧ ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      {a b c D : ℝ} {M : ℂ → E} {U : Set ℂ},
      1 ≤ a → 0 < c → c < b → 0 ≤ D →
      IsOpen U → (∀ z : ℂ, |z.re| ≤ b * a → z ∈ U) → DifferentiableOn ℂ M U →
      (∀ z : ℂ, |z.re| ≤ b * a →
        ‖M z‖ ≤ D * (a + |z.im|) ^ (-(1 : ℝ) / 2) ∧
        ‖deriv M z‖ ≤ D * (a + |z.im|) ^ (-(5 : ℝ) / 4) ∧
        ‖deriv (deriv M) z‖ ≤ D * (a + |z.im|) ^ (-(2 : ℝ))) →
      ∃ K : ℝ → E, Integrable K volume ∧
        (∀ ω : ℝ, ∫ t : ℝ, Complex.exp (-(ω * t * I)) • K t = M (ω * I)) ∧
        (∀ t : ℝ, t ≠ 0 → |t| * Real.exp (b * a * |t|) * ‖K t‖ ≤ C * D) ∧
        (∀ q : ℕ, Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖K t‖) volume ∧
          ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K t‖ ≤
            C * (q.factorial : ℝ) / ((b - c) * a) ^ q * D) := by
  obtain ⟨C0, hC0, hinv⟩ := Dyadic.band_inversion
  refine ⟨56 * C0, by positivity, ?_⟩
  intro E _ _ _ a b c D M U ha hc hcb hD hU hsub hM hbd
  have ha0 : 0 < a := by linarith
  set B : ℕ → ℝ := fun j => 8 * D * (Dyadic.rad a j) ^ (-(1 : ℝ) / 2)
  set L : ℕ → ℝ := fun j => (Dyadic.rad a j) ^ ((3 : ℝ) / 4)
  have hrad1 : ∀ j : ℕ, 1 ≤ Dyadic.rad a j := fun j => by
    unfold Dyadic.rad
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) ha
  have hB0 : ∀ j, 0 ≤ B j := fun j => by unfold B; have := (Dyadic.rad_pos ha0 j).le; positivity
  have hL0 : ∀ j, 0 < L j := fun j => Real.rpow_pos_of_pos (Dyadic.rad_pos ha0 j) _
  have hLR : ∀ j, L j ≤ Dyadic.rad a j := fun j => by
    unfold L
    calc (Dyadic.rad a j) ^ ((3 : ℝ) / 4) ≤ (Dyadic.rad a j) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (hrad1 j) (by norm_num)
      _ = Dyadic.rad a j := Real.rpow_one _
  have hbw_eq : Dyadic.bandWeight a B L = fun j => (8 * D) * (Dyadic.rad a j) ^ (-(1 / 4 : ℝ)) := by
    funext j
    unfold Dyadic.bandWeight B L
    have hr0 := Dyadic.rad_pos ha0 j
    calc 8 * D * (Dyadic.rad a j) ^ (-(1 : ℝ) / 2) * (Dyadic.rad a j / (Dyadic.rad a j) ^ ((3 : ℝ) / 4))
        = (8 * D) * ((Dyadic.rad a j) ^ (-(1 : ℝ) / 2) * (Dyadic.rad a j) ^ (1 : ℝ) /
            (Dyadic.rad a j) ^ ((3 : ℝ) / 4)) := by rw [Real.rpow_one]; ring
      _ = (8 * D) * (Dyadic.rad a j) ^ (-(1 / 4 : ℝ)) := by
          rw [← Real.rpow_add hr0, ← Real.rpow_sub hr0]; congr 2; norm_num
  obtain ⟨hs_rad, htsum_rad⟩ := summable_rad_neg_quarter ha0
  have hW_sum : Summable (Dyadic.bandWeight a B L) := by
    rw [hbw_eq]; exact hs_rad.mul_left (8 * D)
  have hW_le : ∑' j, Dyadic.bandWeight a B L j ≤ 56 * D := by
    rw [hbw_eq, tsum_mul_left]
    have ha_neg : a ^ (-(1 / 4 : ℝ)) ≤ 1 := by
      calc a ^ (-(1 / 4 : ℝ)) ≤ a ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le ha (by norm_num)
        _ = 1 := Real.rpow_zero a
    calc 8 * D * ∑' j, (Dyadic.rad a j) ^ (-(1 / 4 : ℝ))
        ≤ 8 * D * (7 * a ^ (-(1 / 4 : ℝ))) := mul_le_mul_of_nonneg_left htsum_rad (by positivity)
      _ ≤ 8 * D * (7 * 1) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha_neg (by norm_num)) (by positivity)
      _ = 56 * D := by ring
  have hBd : ∀ z : ℂ, |z.re| ≤ b * a → ‖M z‖ ≤ D := fun z hz => by
    have h1 := (hbd z hz).1
    have hR1 : 1 ≤ a + |z.im| := by linarith [abs_nonneg z.im]
    have hpow : (a + |z.im|) ^ (-(1 : ℝ) / 2) ≤ 1 := by
      calc (a + |z.im|) ^ (-(1 : ℝ) / 2) ≤ (a + |z.im|) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
        _ = 1 := Real.rpow_zero _
    exact h1.trans (mul_le_of_le_one_right hD hpow)
  have hband : ∀ σ ∈ ({-(b * a), b * a} : Set ℝ), ∀ j : ℕ, ∀ ω ∈ Dyadic.band a j,
      ‖M (σ + ω * I)‖ ≤ B j ∧ ‖deriv M (σ + ω * I)‖ ≤ B j / L j ∧
      ‖deriv (deriv M) (σ + ω * I)‖ ≤ B j / L j ^ 2 := by
    intro σ hσ j ω hω
    have hre : |(σ + (ω : ℂ) * I).re| ≤ b * a := by
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      have hb0 : 0 < b := hc.trans hcb
      rcases hσ with rfl | rfl <;> simp [abs_of_pos (by positivity : 0 < b * a)]
    have him : |(σ + (ω : ℂ) * I).im| = |ω| := by simp
    have hR_lb : Dyadic.rad a j / 2 ≤ a + |(σ + (ω : ℂ) * I).im| := by
      rw [him]; exact half_rad_le_a_add_abs ha0 hω
    have hr0 := Dyadic.rad_pos ha0 j
    have hr2_0 : 0 < Dyadic.rad a j / 2 := by positivity
    have hR_neg : ∀ p : ℝ, 0 < p → (a + |(σ + (ω : ℂ) * I).im|) ^ (-p) ≤
        (2 : ℝ) ^ p * (Dyadic.rad a j) ^ (-p) := fun p hp => by
      have h1 : (a + |(σ + (ω : ℂ) * I).im|) ^ (-p) ≤ (Dyadic.rad a j / 2) ^ (-p) :=
        Real.rpow_le_rpow_of_nonpos hr2_0 hR_lb (by linarith)
      rw [Real.div_rpow hr0.le (by norm_num : (0 : ℝ) ≤ 2),
        show (2 : ℝ) ^ (-p) = ((2 : ℝ) ^ p)⁻¹ from Real.rpow_neg (by norm_num) p,
        div_inv_eq_mul, mul_comm (Dyadic.rad a j ^ (-p))] at h1
      exact h1
    obtain ⟨h0, h1, h2⟩ := hbd (σ + (ω : ℂ) * I) hre
    refine ⟨?_, ?_, ?_⟩
    · have h2p : (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ 8 := by
        calc (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ (2 : ℝ) ^ (3 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 8 := by norm_num
      have hpow := hR_neg (1 / 2) (by norm_num)
      rw [show -((1 : ℝ) / 2) = -(1 : ℝ) / 2 by ring] at hpow
      calc ‖M (σ + ω * I)‖ ≤ D * ((2 : ℝ) ^ ((1 : ℝ) / 2) * (Dyadic.rad a j) ^ (-(1 : ℝ) / 2)) :=
            h0.trans (mul_le_mul_of_nonneg_left hpow hD)
        _ ≤ D * (8 * (Dyadic.rad a j) ^ (-(1 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2p (by positivity)) hD
        _ = B j := by unfold B; ring
    · have h2p : (2 : ℝ) ^ ((5 : ℝ) / 4) ≤ 8 := by
        calc (2 : ℝ) ^ ((5 : ℝ) / 4) ≤ (2 : ℝ) ^ (3 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 8 := by norm_num
      have hpow := hR_neg (5 / 4) (by norm_num)
      rw [show -((5 : ℝ) / 4) = -(5 : ℝ) / 4 by ring] at hpow
      have hBL : B j / L j = 8 * D * (Dyadic.rad a j) ^ (-(5 : ℝ) / 4) := by
        unfold B L; rw [mul_div_assoc, ← Real.rpow_sub hr0]; congr 2; norm_num
      rw [hBL]
      calc ‖deriv M (σ + ω * I)‖ ≤ D * ((2 : ℝ) ^ ((5 : ℝ) / 4) * (Dyadic.rad a j) ^ (-(5 : ℝ) / 4)) :=
            h1.trans (mul_le_mul_of_nonneg_left hpow hD)
        _ ≤ D * (8 * (Dyadic.rad a j) ^ (-(5 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2p (by positivity)) hD
        _ = 8 * D * (Dyadic.rad a j) ^ (-(5 : ℝ) / 4) := by ring
    · have h2p : (2 : ℝ) ^ (2 : ℝ) ≤ 8 := by norm_num
      have hpow := hR_neg 2 (by norm_num)
      have hBL2 : B j / L j ^ 2 = 8 * D * (Dyadic.rad a j) ^ (-(2 : ℝ)) := by
        unfold B L
        rw [← Real.rpow_natCast ((Dyadic.rad a j) ^ ((3 : ℝ) / 4)) 2, ← Real.rpow_mul hr0.le,
          mul_div_assoc, ← Real.rpow_sub hr0]
        congr 2; norm_num
      rw [hBL2]
      calc ‖deriv (deriv M) (σ + ω * I)‖
          ≤ D * ((2 : ℝ) ^ (2 : ℝ) * (Dyadic.rad a j) ^ (-(2 : ℝ))) :=
            h2.trans (mul_le_mul_of_nonneg_left hpow hD)
        _ ≤ D * (8 * (Dyadic.rad a j) ^ (-(2 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2p (by positivity)) hD
        _ = 8 * D * (Dyadic.rad a j) ^ (-(2 : ℝ)) := by ring
  obtain ⟨K, hK1, hK2, hK3, -, -, hK5⟩ := hinv ha0 hc hcb hB0 hL0 hLR hW_sum hU hsub hM hBd hband
  refine ⟨K, hK1, hK2, fun t ht => ?_, fun q => ⟨(hK5 q).1, ?_⟩⟩
  · calc |t| * Real.exp (b * a * |t|) * ‖K t‖
        ≤ C0 * ∑' j, Dyadic.bandWeight a B L j := hK3 t ht
      _ ≤ C0 * (56 * D) := mul_le_mul_of_nonneg_left hW_le hC0.le
      _ = 56 * C0 * D := by ring
  · calc ∫ t, |t| ^ q * Real.exp (c * a * |t|) * ‖K t‖
        ≤ C0 * ((q.factorial : ℝ) / ((b - c) * a) ^ q) * ∑' j, Dyadic.bandWeight a B L j := (hK5 q).2
      _ ≤ C0 * ((q.factorial : ℝ) / ((b - c) * a) ^ q) * (56 * D) :=
          mul_le_mul_of_nonneg_left hW_le (by have : 0 < (b - c) * a := mul_pos (by linarith) ha0; positivity)
      _ = 56 * C0 * (q.factorial : ℝ) / ((b - c) * a) ^ q * D := by ring

end DyadicThreeQuarterAndHalf

section OrdinaryKernelTheorem

set_option maxHeartbeats 1200000 in
/-- **Theorem `ordinarykernelv4:theorem`** (*Ordinary-input frozen kernels with an explicit loss*,
paper lines 19182–19237):
Under the hypotheses of Lemma `ordinarykernelv4:bands`, for any fixed `0 < c < b ≤ 1/4` and
allowed filter rate `ϖ` (`c₁ P ≤ ϖ ≤ c₂ P`, `ϖ ≥ 2a`):
1. The inverse Fourier transform `K_ord(t) = (K_W(t), K_k(t), K_v(t)) : 𝒳 →L[ℂ] (Y₀ × ℂ × ℂ)` of
   `M_ord(i·)` and the raw pin kernel `K_pin(t) : 𝒳 →L[ℂ] ℂ` of `ℓ R_Q(i·)` are Bochner integrable
   and satisfy (`ordinarykernelv4:moments`) (`≤ C_q(a) P / a^q`) for every `q : ℕ`,
   (`ordinarykernelv4:point`) (`|t| e^{ba|t|} ‖K_ord(t)‖ ≤ C(a) P`), and the raw-pin counterparts
   with `P` replaced by `1`.
2. Adding the two artificial central modes (`R_𝒜 = R_Q + Π/(z + a)`) yields full artificial
   ordinary kernels `K_ord_full` and `K_pin_full` satisfying the exact same Fourier identities,
   moment bounds (`ordinarykernelv4:moments`), and pointwise bounds (`ordinarykernelv4:point`). -/
theorem ordinarykernelv4_theorem
    {𝒳 Y₀ : Type*} [NormedAddCommGroup 𝒳] [NormedSpace ℂ 𝒳] [CompleteSpace 𝒳]
    [NormedAddCommGroup Y₀] [NormedSpace ℂ Y₀] [CompleteSpace Y₀]
    {a b c P ϖ c₁ c₂ Cstar N : ℝ}
    (ha : 1 ≤ a) (hP : 1 ≤ P) (hc : 0 < c) (hcb : c < b) (hb : b ≤ 1 / 4)
    (hc₁ : 0 < c₁) (hϖa : 2 * a ≤ ϖ) (hϖ1 : c₁ * P ≤ ϖ) (hϖ2 : ϖ ≤ c₂ * P)
    (hCs : 0 < Cstar) (hN : 1 ≤ N)
    {U : Set ℂ} (hU : IsOpen U) (hU_sub : ∀ z : ℂ, |z.re| ≤ b * a → z ∈ U)
    (RQ : ℂ → 𝒳 →L[ℂ] 𝒳) (U_obs : ℂ → 𝒳 →L[ℂ] Y₀)
    (hRQ_d : ∀ z ∈ U, HasDerivAt RQ (-(RQ z * RQ z)) z)
    (hU_d : ∀ z ∈ U, HasDerivAt U_obs (-((U_obs z).comp (RQ z))) z)
    (ℓ : Y₀ →L[ℂ] ℂ) (Fa : Y₀)
    (hℓ : ‖ℓ‖ ≤ N / P) (hFa : ‖Fa‖ ≤ N * P)
    (hRQ_low : ∀ z : ℂ, |z.re| ≤ b * a → a + |z.im| ≤ Cstar * P ^ 2 →
      ‖RQ z‖ ≤ N * (a + |z.im|) ^ (-(3 : ℝ) / 4))
    (hRQ_high : ∀ z : ℂ, |z.re| ≤ b * a → Cstar * P ^ 2 ≤ a + |z.im| →
      ‖RQ z‖ ≤ N * (a + |z.im|) ^ (-(1 : ℝ)))
    (hobs_low : ∀ z : ℂ, |z.re| ≤ b * a → a + |z.im| ≤ Cstar * P ^ 2 →
      ‖U_obs z‖ ≤ N * (P * ‖RQ z‖ + √P * ‖RQ z‖ ^ ((3 : ℝ) / 4)))
    (hobs_high : ∀ z : ℂ, |z.re| ≤ b * a → Cstar * P ^ 2 ≤ a + |z.im| →
      ‖U_obs z‖ ≤ N * √P * (a + |z.im|) ^ (-(3 : ℝ) / 4))
    -- Artificial central modes `φ_i = χ_i + c_i F_a` and bounded physical rows `ψ_i : 𝒳 →L[ℂ] ℂ`
    (φ χ : Fin 2 → Y₀) (cc : Fin 2 → ℂ) (ψ : Fin 2 → 𝒳 →L[ℂ] ℂ)
    (hsplit : ∀ i, φ i = χ i + cc i • Fa)
    (hcc : ∀ i, ‖cc i‖ ≤ N / P) (hχ : ∀ i, ‖χ i‖ ≤ N / P)
    (hψ : ∀ i, ‖ψ i‖ ≤ N) :
    let pinM : ℂ → 𝒳 →L[ℂ] ℂ := fun z => ℓ.comp (U_obs z)
    let kM : ℂ → 𝒳 →L[ℂ] ℂ := fun z => ((ϖ : ℂ) / (z + (ϖ : ℂ))) • pinM z
    let vM : ℂ → 𝒳 →L[ℂ] ℂ := fun z => (z * (ϖ : ℂ) / (z + (ϖ : ℂ))) • pinM z
    let WM : ℂ → 𝒳 →L[ℂ] Y₀ := fun z => U_obs z - (kM z).smulRight Fa
    let Mord : ℂ → 𝒳 →L[ℂ] (Y₀ × (ℂ × ℂ)) := fun z => (WM z).prod ((kM z).prod (vM z))
    ∃ (K_ord K_ord_full : ℝ → 𝒳 →L[ℂ] (Y₀ × (ℂ × ℂ)))
      (K_pin K_pin_full : ℝ → 𝒳 →L[ℂ] ℂ)
      (C_pt : ℝ) (C_mom : ℕ → ℝ),
      0 < C_pt ∧ (∀ q, 0 < C_mom q) ∧
      -- (1) Reduced `R_Q` kernel: Fourier inversion, pointwise (`ordinarykernelv4:point`), moments (`ordinarykernelv4:moments`)
      Integrable K_ord volume ∧ Integrable K_pin volume ∧
      (∀ ω : ℝ,
        (∫ t : ℝ, Complex.exp (-(ω * t * I)) • K_ord t) = Mord (ω * I) ∧
        (∫ t : ℝ, Complex.exp (-(ω * t * I)) • K_pin t) = pinM (ω * I)) ∧
      (∀ t : ℝ, t ≠ 0 →
        |t| * Real.exp (b * a * |t|) * ‖K_ord t‖ ≤ C_pt * N ^ 6 * P ∧
        |t| * Real.exp (b * a * |t|) * ‖K_pin t‖ ≤ C_pt * N ^ 6) ∧
      (∀ q : ℕ,
        Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖K_ord t‖) volume ∧
        Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖K_pin t‖) volume ∧
        ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K_ord t‖ ≤ C_mom q * N ^ 6 * P / a ^ q ∧
        ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K_pin t‖ ≤ C_mom q * N ^ 6 / a ^ q) ∧
      -- (2) Full artificial `R_𝒜` kernel: Fourier inversion, pointwise, moments
      Integrable K_ord_full volume ∧ Integrable K_pin_full volume ∧
      (∀ ω : ℝ,
        let fϖ : ℂ := (ϖ : ℂ) / ((ω : ℂ) * I + (ϖ : ℂ))
        (∫ t : ℝ, Complex.exp (-(ω * t * I)) • K_ord_full t) = Mord (ω * I) +
          ∑ i : Fin 2,
            ((((1 / ((ω : ℂ) * I + (a : ℂ))) • (ψ i).smulRight (φ i)) -
              ((fϖ * cc i / ((ω : ℂ) * I + (a : ℂ))) • (ψ i).smulRight Fa)).prod
             ((((fϖ * cc i / ((ω : ℂ) * I + (a : ℂ))) • ψ i)).prod
              ((((ω : ℂ) * I * fϖ * cc i / ((ω : ℂ) * I + (a : ℂ))) • ψ i)))) ∧
        (∫ t : ℝ, Complex.exp (-(ω * t * I)) • K_pin_full t) = pinM (ω * I) +
          ∑ i : Fin 2, ((cc i / ((ω : ℂ) * I + (a : ℂ))) • ψ i)) ∧
      (∀ t : ℝ, t ≠ 0 →
        |t| * Real.exp (b * a * |t|) * ‖K_ord_full t‖ ≤ C_pt * (1 + a) * N ^ 6 * P ∧
        |t| * Real.exp (b * a * |t|) * ‖K_pin_full t‖ ≤ C_pt * N ^ 6) ∧
      (∀ q : ℕ,
        Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖K_ord_full t‖) volume ∧
        Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖K_pin_full t‖) volume ∧
        ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K_ord_full t‖ ≤
          C_mom q * (1 + a) * N ^ 6 * P / a ^ q ∧
        ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K_pin_full t‖ ≤
          C_mom q * N ^ 6 / a ^ q) := by
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < P := by linarith
  have hϖ0 : 0 < ϖ := by linarith
  have hc_lt_half : c < 1 / 2 := by linarith
  have hne : ϖ - a ≠ 0 := by linarith
  have hN_pow : ∀ m : ℕ, m ≤ 6 → N ^ m ≤ N ^ 6 := fun m hm => pow_le_pow_right₀ hN hm
  obtain ⟨hV_open, hV_sub, hW_diff, hk_diff, hv_diff, hpin_diff, C_band, hband⟩ :=
    ordinarykernelv4_bands ha hP hb hϖa hϖ2 hCs hN hU hU_sub RQ U_obs hRQ_d hU_d ℓ Fa hℓ hFa
      hRQ_low hRQ_high hobs_low hobs_high
  set V : Set ℂ := U ∩ {z : ℂ | -(ϖ / 2) < z.re}
  set pinM : ℂ → 𝒳 →L[ℂ] ℂ := fun z => ℓ.comp (U_obs z)
  set kM : ℂ → 𝒳 →L[ℂ] ℂ := fun z => ((ϖ : ℂ) / (z + (ϖ : ℂ))) • pinM z
  set vM : ℂ → 𝒳 →L[ℂ] ℂ := fun z => (z * (ϖ : ℂ) / (z + (ϖ : ℂ))) • pinM z
  set WM : ℂ → 𝒳 →L[ℂ] Y₀ := fun z => U_obs z - (kM z).smulRight Fa
  set Mord : ℂ → 𝒳 →L[ℂ] (Y₀ × (ℂ × ℂ)) := fun z => (WM z).prod ((kM z).prod (vM z))
  -- Global constant `Bmax = max (C_band 0) (max (C_band 1) (C_band 2))`
  set Bmax : ℝ := max (C_band 0) (max (C_band 1) (C_band 2))
  have hBmax0 : 0 < Bmax := lt_of_lt_of_le (hband 0).1 (le_max_left _ _)
  -- Unified low+high bound for `j ∈ {0, 1, 2}`: high bound is ≤ low bound since `P ≥ 1, R ≥ 1`!
  have hunif : ∀ j : ℕ, j ≤ 2 → ∀ z : ℂ, |z.re| ≤ b * a →
      let R := a + |z.im|
      (‖iteratedDeriv j WM z‖ + ‖iteratedDeriv j kM z‖ + ‖iteratedDeriv j vM z‖ ≤
        Bmax * N ^ 6 * P * R ^ (-(3 * ((j : ℝ) + 1) / 4))) ∧
      (‖iteratedDeriv j pinM z‖ ≤
        Bmax * N ^ 6 * R ^ (-(3 * ((j : ℝ) + 1) / 4))) := by
    intro j hj z hz
    set R := a + |z.im|
    have hR1 : 1 ≤ R := by unfold R; linarith [abs_nonneg z.im]
    have hCj : C_band j ≤ Bmax := by
      unfold Bmax
      interval_cases j
      · exact le_max_left _ _
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_right _ _) (le_max_right _ _)
    have hNj : N ^ (j + 4) ≤ N ^ 6 := hN_pow (j + 4) (by omega)
    have hsqrtP : √P ≤ P := by
      rw [Real.sqrt_le_left hP0.le]; exact le_self_pow₀ hP (by norm_num)
    have hPinv : P ^ (-(1 : ℝ) / 2) ≤ 1 := by
      calc P ^ (-(1 : ℝ) / 2) ≤ P ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP (by norm_num)
        _ = 1 := Real.rpow_zero P
    have hRpow : R ^ (-(3 : ℝ) / 4 - (j : ℝ)) ≤ R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by
      refine Real.rpow_le_rpow_of_exponent_le hR1 ?_
      have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith
    obtain ⟨hlow, hhigh⟩ := (hband j).2 z hz
    rcases le_or_gt R (Cstar * P ^ 2) with hR | hR
    · obtain ⟨h1, h2⟩ := hlow hR
      refine ⟨h1.trans ?_, h2.trans ?_⟩
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul hCj hNj (by positivity) hBmax0.le) hP0.le)
          (by positivity)
      · exact mul_le_mul_of_nonneg_right (mul_le_mul hCj hNj (by positivity) hBmax0.le) (by positivity)
    · obtain ⟨h1, h2⟩ := hhigh hR.le
      refine ⟨h1.trans ?_, h2.trans ?_⟩
      · exact mul_le_mul
          (mul_le_mul (mul_le_mul hCj hNj (by positivity) hBmax0.le) hsqrtP (Real.sqrt_nonneg _) (by positivity))
          hRpow (by positivity) (by positivity)
      · calc C_band j * N ^ (j + 4) * P ^ (-(1 : ℝ) / 2) * R ^ (-(3 : ℝ) / 4 - (j : ℝ))
            ≤ (Bmax * N ^ 6) * 1 * R ^ (-(3 * ((j : ℝ) + 1) / 4)) :=
              mul_le_mul (mul_le_mul (mul_le_mul hCj hNj (by positivity) hBmax0.le) hPinv (by positivity) (by positivity))
                hRpow (by positivity) (by positivity)
          _ = Bmax * N ^ 6 * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by ring
  -- Apply `dyadic_three_quarter_inversion` separately to `WM` (target `𝒳 →L[ℂ] Y₀`) and `kM, vM, pinM` (target `𝒳 →L[ℂ] ℂ`)
  obtain ⟨Cdyad1, hCdyad1, hdyad1⟩ := dyadic_three_quarter_inversion
  obtain ⟨Cdyad2, hCdyad2, hdyad2⟩ := dyadic_three_quarter_inversion
  set Cdyad : ℝ := max Cdyad1 Cdyad2
  have hCdyad : 0 < Cdyad := lt_of_lt_of_le hCdyad1 (le_max_left _ _)
  have hC1_le : Cdyad1 ≤ Cdyad := le_max_left _ _
  have hC2_le : Cdyad2 ≤ Cdyad := le_max_right _ _
  obtain ⟨KW, hKW_int, hKW_F, hKW_pt0, hKW_mom0⟩ := hdyad1 ha hc hcb
    (D := Bmax * N ^ 6 * P) (by positivity) hV_open hV_sub hW_diff fun z hz => by
    have h0 := (hunif 0 (by norm_num) z hz).1
    have h1 := (hunif 1 (by norm_num) z hz).1
    have h2 := (hunif 2 (by norm_num) z hz).1
    refine ⟨?_, ?_, ?_⟩
    · rw [iteratedDeriv_zero] at h0
      have h0' : ‖WM z‖ ≤ Bmax * N ^ 6 * P * (a + |z.im|) ^ (-(3 * (((0 : ℕ) : ℝ) + 1) / 4)) := by
        linarith [norm_nonneg (iteratedDeriv 0 kM z), norm_nonneg (iteratedDeriv 0 vM z)]
      convert h0' using 2; norm_num
    · rw [iteratedDeriv_one] at h1
      have h1' : ‖deriv WM z‖ ≤ Bmax * N ^ 6 * P * (a + |z.im|) ^ (-(3 * (((1 : ℕ) : ℝ) + 1) / 4)) := by
        linarith [norm_nonneg (iteratedDeriv 1 kM z), norm_nonneg (iteratedDeriv 1 vM z)]
      convert h1' using 2; norm_num
    · rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
      have h2' : ‖deriv (deriv WM) z‖ ≤ Bmax * N ^ 6 * P * (a + |z.im|) ^ (-(3 * (((2 : ℕ) : ℝ) + 1) / 4)) := by
        linarith [norm_nonneg (iteratedDeriv 2 kM z), norm_nonneg (iteratedDeriv 2 vM z)]
      convert h2' using 2; norm_num
  obtain ⟨Kk, hKk_int, hKk_F, hKk_pt0, hKk_mom0⟩ := hdyad2 ha hc hcb
    (D := Bmax * N ^ 6 * P) (by positivity) hV_open hV_sub hk_diff fun z hz => by
    have h0 := (hunif 0 (by norm_num) z hz).1
    have h1 := (hunif 1 (by norm_num) z hz).1
    have h2 := (hunif 2 (by norm_num) z hz).1
    refine ⟨?_, ?_, ?_⟩
    · rw [iteratedDeriv_zero, iteratedDeriv_zero, iteratedDeriv_zero] at h0
      have h0' : ‖kM z‖ ≤ Bmax * N ^ 6 * P * (a + |z.im|) ^ (-(3 * (((0 : ℕ) : ℝ) + 1) / 4)) := by
        linarith [norm_nonneg (WM z), norm_nonneg (vM z)]
      convert h0' using 2; norm_num
    · rw [iteratedDeriv_one, iteratedDeriv_one, iteratedDeriv_one] at h1
      have h1' : ‖deriv kM z‖ ≤ Bmax * N ^ 6 * P * (a + |z.im|) ^ (-(3 * (((1 : ℕ) : ℝ) + 1) / 4)) := by
        linarith [norm_nonneg (deriv WM z), norm_nonneg (deriv vM z)]
      convert h1' using 2; norm_num
    · rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
        iteratedDeriv_succ, iteratedDeriv_one] at h2
      have h2' : ‖deriv (deriv kM) z‖ ≤ Bmax * N ^ 6 * P * (a + |z.im|) ^ (-(3 * (((2 : ℕ) : ℝ) + 1) / 4)) := by
        linarith [norm_nonneg (deriv (deriv WM) z), norm_nonneg (deriv (deriv vM) z)]
      convert h2' using 2; norm_num
  obtain ⟨Kv, hKv_int, hKv_F, hKv_pt0, hKv_mom0⟩ := hdyad2 ha hc hcb
    (D := Bmax * N ^ 6 * P) (by positivity) hV_open hV_sub hv_diff fun z hz => by
    have h0 := (hunif 0 (by norm_num) z hz).1
    have h1 := (hunif 1 (by norm_num) z hz).1
    have h2 := (hunif 2 (by norm_num) z hz).1
    refine ⟨?_, ?_, ?_⟩
    · rw [iteratedDeriv_zero, iteratedDeriv_zero, iteratedDeriv_zero] at h0
      have h0' : ‖vM z‖ ≤ Bmax * N ^ 6 * P * (a + |z.im|) ^ (-(3 * (((0 : ℕ) : ℝ) + 1) / 4)) := by
        linarith [norm_nonneg (WM z), norm_nonneg (kM z)]
      convert h0' using 2; norm_num
    · rw [iteratedDeriv_one, iteratedDeriv_one, iteratedDeriv_one] at h1
      have h1' : ‖deriv vM z‖ ≤ Bmax * N ^ 6 * P * (a + |z.im|) ^ (-(3 * (((1 : ℕ) : ℝ) + 1) / 4)) := by
        linarith [norm_nonneg (deriv WM z), norm_nonneg (deriv kM z)]
      convert h1' using 2; norm_num
    · rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
        iteratedDeriv_succ, iteratedDeriv_one] at h2
      have h2' : ‖deriv (deriv vM) z‖ ≤ Bmax * N ^ 6 * P * (a + |z.im|) ^ (-(3 * (((2 : ℕ) : ℝ) + 1) / 4)) := by
        linarith [norm_nonneg (deriv (deriv WM) z), norm_nonneg (deriv (deriv kM) z)]
      convert h2' using 2; norm_num
  obtain ⟨Kpin, hKpin_int, hKpin_F, hKpin_pt0, hKpin_mom0⟩ := hdyad2 ha hc hcb
    (D := Bmax * N ^ 6) (by positivity) hV_open hV_sub hpin_diff fun z hz => by
    refine ⟨?_, ?_, ?_⟩
    · have h0 := (hunif 0 (by norm_num) z hz).2; rw [iteratedDeriv_zero] at h0
      convert h0 using 2; norm_num
    · have h1 := (hunif 1 (by norm_num) z hz).2; rw [iteratedDeriv_one] at h1
      convert h1 using 2; norm_num
    · have h2 := (hunif 2 (by norm_num) z hz).2; rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
      convert h2 using 2; norm_num
  have hKW_pt : ∀ t ≠ 0, |t| * Real.exp (b * a * |t|) * ‖KW t‖ ≤ Cdyad * (Bmax * N ^ 6 * P) := fun t ht =>
    (hKW_pt0 t ht).trans (mul_le_mul_of_nonneg_right hC1_le (by positivity))
  have hKk_pt : ∀ t ≠ 0, |t| * Real.exp (b * a * |t|) * ‖Kk t‖ ≤ Cdyad * (Bmax * N ^ 6 * P) := fun t ht =>
    (hKk_pt0 t ht).trans (mul_le_mul_of_nonneg_right hC2_le (by positivity))
  have hKv_pt : ∀ t ≠ 0, |t| * Real.exp (b * a * |t|) * ‖Kv t‖ ≤ Cdyad * (Bmax * N ^ 6 * P) := fun t ht =>
    (hKv_pt0 t ht).trans (mul_le_mul_of_nonneg_right hC2_le (by positivity))
  have hKpin_pt : ∀ t ≠ 0, |t| * Real.exp (b * a * |t|) * ‖Kpin t‖ ≤ Cdyad * (Bmax * N ^ 6) := fun t ht =>
    (hKpin_pt0 t ht).trans (mul_le_mul_of_nonneg_right hC2_le (by positivity))
  have hbc0 : 0 < b - c := by linarith
  have hKW_mom : ∀ q : ℕ, Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖KW t‖) volume ∧
      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖KW t‖ ≤
        Cdyad * (q.factorial : ℝ) / ((b - c) * a) ^ q * (Bmax * N ^ 6 * P) := fun q =>
    ⟨(hKW_mom0 q).1, (hKW_mom0 q).2.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC1_le (by positivity)) (by positivity)) (by positivity))⟩
  have hKk_mom : ∀ q : ℕ, Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖Kk t‖) volume ∧
      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖Kk t‖ ≤
        Cdyad * (q.factorial : ℝ) / ((b - c) * a) ^ q * (Bmax * N ^ 6 * P) := fun q =>
    ⟨(hKk_mom0 q).1, (hKk_mom0 q).2.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC2_le (by positivity)) (by positivity)) (by positivity))⟩
  have hKv_mom : ∀ q : ℕ, Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖Kv t‖) volume ∧
      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖Kv t‖ ≤
        Cdyad * (q.factorial : ℝ) / ((b - c) * a) ^ q * (Bmax * N ^ 6 * P) := fun q =>
    ⟨(hKv_mom0 q).1, (hKv_mom0 q).2.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC2_le (by positivity)) (by positivity)) (by positivity))⟩
  have hKpin_mom : ∀ q : ℕ, Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖Kpin t‖) volume ∧
      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖Kpin t‖ ≤
        Cdyad * (q.factorial : ℝ) / ((b - c) * a) ^ q * (Bmax * N ^ 6) := fun q =>
    ⟨(hKpin_mom0 q).1, (hKpin_mom0 q).2.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC2_le (by positivity)) (by positivity)) (by positivity))⟩
  -- Assemble product kernel `K_ord t = (KW t).prod ((Kk t).prod (Kv t))`
  set K_ord : ℝ → 𝒳 →L[ℂ] (Y₀ × (ℂ × ℂ)) := fun t => (KW t).prod ((Kk t).prod (Kv t))
  have hKord_norm : ∀ t : ℝ, ‖K_ord t‖ ≤ ‖KW t‖ + ‖Kk t‖ + ‖Kv t‖ := fun t => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    simp only [K_ord, ContinuousLinearMap.prod_apply, Prod.norm_def]
    have h1 : ‖KW t x‖ ≤ ‖KW t‖ * ‖x‖ := (KW t).le_opNorm x
    have h2 : ‖Kk t x‖ ≤ ‖Kk t‖ * ‖x‖ := (Kk t).le_opNorm x
    have h3 : ‖Kv t x‖ ≤ ‖Kv t‖ * ‖x‖ := (Kv t).le_opNorm x
    have h23 : max ‖Kk t x‖ ‖Kv t x‖ ≤ (‖Kk t‖ + ‖Kv t‖) * ‖x‖ :=
      max_le (h2.trans (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg (Kv t)]) (norm_nonneg _)))
        (h3.trans (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg (Kk t)]) (norm_nonneg _)))
    exact max_le (h1.trans (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg (Kk t), norm_nonneg (Kv t)]) (norm_nonneg _)))
      (h23.trans (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg (KW t)]) (norm_nonneg _)))
  -- Continuous linear injections into `𝒳 →L[ℂ] (Y₀ × (ℂ × ℂ))` for Bochner integrability & Fourier
  set iW : (𝒳 →L[ℂ] Y₀) →L[ℂ] (𝒳 →L[ℂ] (Y₀ × (ℂ × ℂ))) :=
    ContinuousLinearMap.compL ℂ 𝒳 Y₀ (Y₀ × (ℂ × ℂ)) (ContinuousLinearMap.inl ℂ Y₀ (ℂ × ℂ))
  set ik : (𝒳 →L[ℂ] ℂ) →L[ℂ] (𝒳 →L[ℂ] (Y₀ × (ℂ × ℂ))) :=
    ContinuousLinearMap.compL ℂ 𝒳 ℂ (Y₀ × (ℂ × ℂ))
      ((ContinuousLinearMap.inr ℂ Y₀ (ℂ × ℂ)).comp (ContinuousLinearMap.inl ℂ ℂ ℂ))
  set iv : (𝒳 →L[ℂ] ℂ) →L[ℂ] (𝒳 →L[ℂ] (Y₀ × (ℂ × ℂ))) :=
    ContinuousLinearMap.compL ℂ 𝒳 ℂ (Y₀ × (ℂ × ℂ))
      ((ContinuousLinearMap.inr ℂ Y₀ (ℂ × ℂ)).comp (ContinuousLinearMap.inr ℂ ℂ ℂ))
  have hKord_decomp : ∀ t : ℝ, K_ord t = iW (KW t) + ik (Kk t) + iv (Kv t) := fun t => by
    ext x <;> simp [K_ord, iW, ik, iv]
  have hKord_int : Integrable K_ord volume := by
    have heq : K_ord = fun t => iW (KW t) + ik (Kk t) + iv (Kv t) := funext hKord_decomp
    rw [heq]
    exact ((iW.integrable_comp hKW_int).add (ik.integrable_comp hKk_int)).add (iv.integrable_comp hKv_int)
  -- Central impulses for `R_𝒜`
  set W_cen : ℝ → 𝒳 →L[ℂ] Y₀ := fun t =>
    if 0 ≤ t then ∑ i : Fin 2, (ψ i).smulRight (impulseW ϖ a (cc i) (χ i) Fa t) else 0
  set k_cen : ℝ → 𝒳 →L[ℂ] ℂ := fun t =>
    if 0 ≤ t then ∑ i : Fin 2, (impulseK ϖ a (cc i) t) • ψ i else 0
  set v_cen : ℝ → 𝒳 →L[ℂ] ℂ := fun t =>
    if 0 ≤ t then ∑ i : Fin 2, (impulseK' ϖ a (cc i) t) • ψ i else 0
  set ord_cen : ℝ → 𝒳 →L[ℂ] (Y₀ × (ℂ × ℂ)) := fun t => (W_cen t).prod ((k_cen t).prod (v_cen t))
  set pin_cen : ℝ → 𝒳 →L[ℂ] ℂ := fun t =>
    if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) • ∑ i : Fin 2, cc i • ψ i else 0
  set K_ord_full : ℝ → 𝒳 →L[ℂ] (Y₀ × (ℂ × ℂ)) := fun t => K_ord t + ord_cen t
  set K_pin_full : ℝ → 𝒳 →L[ℂ] ℂ := fun t => Kpin t + pin_cen t
  -- Central integrability and bounds (reusing `artificialv4_impulse`)
  have hc₂ : 0 < c₂ := pos_of_mul_pos_left (by linarith : 0 < c₂ * P) hP0.le
  set C₁ : ℝ := 5 + 4 / c₁
  set C₂ : ℝ := 4 + 2 * c₂ + 2 / c₁
  have hcen_pt : ∀ t : ℝ, 0 ≤ t →
      ‖W_cen t‖ + ‖k_cen t‖ + ‖v_cen t‖ ≤
        2 * N * ((C₁ * (1 + a) * N ^ 2 / P) * Real.exp (-(a * t)) + (C₂ * N ^ 2) * Real.exp (-(ϖ * t))) := by
    intro t ht
    simp only [W_cen, k_cen, v_cen, ht, ↓reduceIte]
    have h1 : ‖∑ i : Fin 2, (ψ i).smulRight (impulseW ϖ a (cc i) (χ i) Fa t)‖ ≤
        ∑ i : Fin 2, N * ‖impulseW ϖ a (cc i) (χ i) Fa t‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
        (norm_smulRight_le' _ _).trans (mul_le_mul_of_nonneg_right (hψ i) (norm_nonneg _)))
    have h2 : ‖∑ i : Fin 2, impulseK ϖ a (cc i) t • ψ i‖ ≤
        ∑ i : Fin 2, N * ‖impulseK ϖ a (cc i) t‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
        rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hψ i) (norm_nonneg _))
    have h3 : ‖∑ i : Fin 2, impulseK' ϖ a (cc i) t • ψ i‖ ≤
        ∑ i : Fin 2, N * ‖impulseK' ϖ a (cc i) t‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
        rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hψ i) (norm_nonneg _))
    calc ‖∑ i : Fin 2, (ψ i).smulRight (impulseW ϖ a (cc i) (χ i) Fa t)‖ +
          ‖∑ i : Fin 2, impulseK ϖ a (cc i) t • ψ i‖ +
          ‖∑ i : Fin 2, impulseK' ϖ a (cc i) t • ψ i‖
        ≤ (∑ i : Fin 2, N * ‖impulseW ϖ a (cc i) (χ i) Fa t‖) +
          (∑ i : Fin 2, N * ‖impulseK ϖ a (cc i) t‖) +
          (∑ i : Fin 2, N * ‖impulseK' ϖ a (cc i) t‖) := add_le_add (add_le_add h1 h2) h3
      _ = ∑ i : Fin 2, N *
            (‖impulseW ϖ a (cc i) (χ i) Fa t‖ + ‖impulseK ϖ a (cc i) t‖ + ‖impulseK' ϖ a (cc i) t‖) := by
          simp only [← Finset.sum_add_distrib, ← mul_add]
      _ ≤ ∑ _i : Fin 2, N *
            ((C₁ * (1 + a) * N ^ 2 / P) * Real.exp (-(a * t)) + (C₂ * N ^ 2) * Real.exp (-(ϖ * t))) :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left
              ((artificialv4_impulse ha hP hϖa hc₁ hϖ1 hϖ2 hN (hsplit i) (hcc i) (hχ i) hFa).2.2.1 t ht)
              (by linarith)
      _ = 2 * N * ((C₁ * (1 + a) * N ^ 2 / P) * Real.exp (-(a * t)) + (C₂ * N ^ 2) * Real.exp (-(ϖ * t))) := by
          simp; ring
  have hord_cen_norm : ∀ t : ℝ, ‖ord_cen t‖ ≤ ‖W_cen t‖ + ‖k_cen t‖ + ‖v_cen t‖ := fun t => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    simp only [ord_cen, ContinuousLinearMap.prod_apply, Prod.norm_def]
    have h1 := (W_cen t).le_opNorm x
    have h2 := (k_cen t).le_opNorm x
    have h3 := (v_cen t).le_opNorm x
    exact max_le (h1.trans (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg (k_cen t), norm_nonneg (v_cen t)]) (norm_nonneg _)))
      (max_le (h2.trans (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg (W_cen t), norm_nonneg (v_cen t)]) (norm_nonneg _)))
        (h3.trans (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg (W_cen t), norm_nonneg (k_cen t)]) (norm_nonneg _))))
  have hpincen_pt : ∀ t : ℝ, 0 ≤ t → ‖pin_cen t‖ ≤ (2 * N ^ 2 / P) * Real.exp (-(a * t)) := fun t ht => by
    simp only [pin_cen, ht, ↓reduceIte, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hsum : ‖∑ i : Fin 2, cc i • ψ i‖ ≤ 2 * N ^ 2 / P := by
      calc ‖∑ i : Fin 2, cc i • ψ i‖ ≤ ∑ i : Fin 2, ‖cc i • ψ i‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin 2, (N / P) * N := Finset.sum_le_sum fun i _ => by
            rw [norm_smul]; exact mul_le_mul (hcc i) (hψ i) (norm_nonneg _) (by positivity)
        _ = 2 * N ^ 2 / P := by simp; ring
    calc Real.exp (-(a * t)) * ‖∑ i : Fin 2, cc i • ψ i‖
        ≤ Real.exp (-(a * t)) * (2 * N ^ 2 / P) := mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
      _ = (2 * N ^ 2 / P) * Real.exp (-(a * t)) := by ring
  -- Integrability of central kernels (exact exponential decompositions)
  have hWcen_int : Integrable W_cen volume := by
    have heq : W_cen = fun t => ∑ i : Fin 2,
        ((if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) • (ψ i).smulRight (φ i) else 0) +
         (if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) •
            (-(((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ)) • (ψ i).smulRight Fa)) else 0) +
         (if 0 ≤ t then ((Real.exp (-(ϖ * t)) : ℝ) : ℂ) •
            (((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ)) • (ψ i).smulRight Fa) else 0)) := by
      funext t
      by_cases ht : 0 ≤ t
      · simp only [W_cen, ht, ↓reduceIte]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hW := (artificialv4_impulse ha hP hϖa hc₁ hϖ1 hϖ2 hN (hsplit i) (hcc i) (hχ i) hFa).2.1 t
        rw [← hW]
        ext u
        simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.smulRight_apply, impulseK,
          smul_sub, smul_neg, smul_smul]
        rw [sub_eq_add_neg, add_assoc, ← neg_smul, ← neg_smul, ← add_smul]
        congr 1 <;> (congr 1; push_cast; ring)
      · simp [W_cen, ht]
    rw [heq]; simp only [Fin.sum_univ_two]
    exact (((integrable_indicator_exp_neg_smul ha0 _).add (integrable_indicator_exp_neg_smul ha0 _)).add
        (integrable_indicator_exp_neg_smul hϖ0 _)).add
      (((integrable_indicator_exp_neg_smul ha0 _).add (integrable_indicator_exp_neg_smul ha0 _)).add
        (integrable_indicator_exp_neg_smul hϖ0 _))
  have hkcen_int : Integrable k_cen volume := by
    have heq : k_cen = fun t => ∑ i : Fin 2,
        ((if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) •
            (((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ)) • ψ i) else 0) +
         (if 0 ≤ t then ((Real.exp (-(ϖ * t)) : ℝ) : ℂ) •
            (-(((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ)) • ψ i)) else 0)) := by
      funext t
      by_cases ht : 0 ≤ t
      · simp only [k_cen, ht, ↓reduceIte, impulseK]
        refine Finset.sum_congr rfl fun i _ => ?_
        ext u; simp only [add_apply, neg_apply, smul_apply, smul_eq_mul]; push_cast; ring
      · simp [k_cen, ht]
    rw [heq]; simp only [Fin.sum_univ_two]
    exact ((integrable_indicator_exp_neg_smul ha0 _).add (integrable_indicator_exp_neg_smul hϖ0 _)).add
      ((integrable_indicator_exp_neg_smul ha0 _).add (integrable_indicator_exp_neg_smul hϖ0 _))
  have hvcen_int : Integrable v_cen volume := by
    have heq : v_cen = fun t => ∑ i : Fin 2,
        ((if 0 ≤ t then ((Real.exp (-(ϖ * t)) : ℝ) : ℂ) •
            (((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ) * (ϖ : ℂ)) • ψ i) else 0) +
         (if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) •
            (-(((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ) * (a : ℂ)) • ψ i)) else 0)) := by
      funext t
      by_cases ht : 0 ≤ t
      · simp only [v_cen, ht, ↓reduceIte, impulseK']
        refine Finset.sum_congr rfl fun i _ => ?_
        ext u; simp only [add_apply, neg_apply, smul_apply, smul_eq_mul]; push_cast; ring
      · simp [v_cen, ht]
    rw [heq]; simp only [Fin.sum_univ_two]
    exact ((integrable_indicator_exp_neg_smul hϖ0 _).add (integrable_indicator_exp_neg_smul ha0 _)).add
      ((integrable_indicator_exp_neg_smul hϖ0 _).add (integrable_indicator_exp_neg_smul ha0 _))
  have hord_cen_int : Integrable ord_cen volume := by
    have heq : ord_cen = fun t => iW (W_cen t) + ik (k_cen t) + iv (v_cen t) := funext fun t => by
      ext x <;> simp [ord_cen, iW, ik, iv]
    rw [heq]
    exact ((iW.integrable_comp hWcen_int).add (ik.integrable_comp hkcen_int)).add (iv.integrable_comp hvcen_int)
  have hpincen_int : Integrable pin_cen volume := integrable_indicator_exp_neg_smul ha0 _
  -- Explicit final constants
  set C_pt : ℝ := 3 * Cdyad * Bmax + 2 * (C₁ * (4 / 3) + C₂ * (2 / c₁)) + 4
  set C_mom : ℕ → ℝ := fun q =>
    3 * Cdyad * Bmax * (q.factorial : ℝ) / (b - c) ^ q +
    2 * (C₁ / (1 - c) ^ (q + 1) + C₂ * 2 / c₁) * (q.factorial : ℝ) +
    2 / (1 - c) ^ (q + 1) * (q.factorial : ℝ)
  have hCpt0 : 0 < C_pt := by unfold C_pt; positivity
  have hCmom0 : ∀ q, 0 < C_mom q := fun q => by
    unfold C_mom
    have h1 : 0 < 3 * Cdyad * Bmax * (q.factorial : ℝ) / (b - c) ^ q := by
      have : 0 < b - c := by linarith
      have : (0 : ℝ) < q.factorial := by exact_mod_cast Nat.factorial_pos q
      positivity
    have h2 : 0 ≤ 2 * (C₁ / (1 - c) ^ (q + 1) + C₂ * 2 / c₁) * (q.factorial : ℝ) +
      2 / (1 - c) ^ (q + 1) * (q.factorial : ℝ) := by
      have : 0 < 1 - c := by linarith
      positivity
    linarith
  -- Helper: Fourier of `K_ord`
  have hKord_F : ∀ ω : ℝ, ∫ t : ℝ, Complex.exp (-(ω * t * I)) • K_ord t = Mord (ω * I) := fun ω => by
    have h1 : (fun t : ℝ => Complex.exp (-(ω * t * I)) • K_ord t) =
        fun t : ℝ => (iW (Complex.exp (-(ω * t * I)) • KW t) + ik (Complex.exp (-(ω * t * I)) • Kk t)) +
          iv (Complex.exp (-(ω * t * I)) • Kv t) := by
      funext t; rw [hKord_decomp t, smul_add, smul_add, map_smul, map_smul, map_smul]
    have h12 : Integrable (fun t : ℝ => iW (Complex.exp (-(ω * t * I)) • KW t) +
        ik (Complex.exp (-(ω * t * I)) • Kk t)) volume :=
      (iW.integrable_comp (integrable_fourier_mod ω hKW_int)).add
        (ik.integrable_comp (integrable_fourier_mod ω hKk_int))
    rw [h1, integral_add h12 (iv.integrable_comp (integrable_fourier_mod ω hKv_int)),
      integral_add (iW.integrable_comp (integrable_fourier_mod ω hKW_int))
        (ik.integrable_comp (integrable_fourier_mod ω hKk_int)),
      iW.integral_comp_comm (integrable_fourier_mod ω hKW_int),
      ik.integral_comp_comm (integrable_fourier_mod ω hKk_int),
      iv.integral_comp_comm (integrable_fourier_mod ω hKv_int), hKW_F ω, hKk_F ω, hKv_F ω]
    ext x <;> simp [Mord, iW, ik, iv]
  refine ⟨K_ord, K_ord_full, Kpin, K_pin_full, C_pt, C_mom, hCpt0, hCmom0,
    hKord_int, hKpin_int, fun ω => ⟨hKord_F ω, hKpin_F ω⟩, ?_, ?_,
    hKord_int.add hord_cen_int, hKpin_int.add hpincen_int, ?_, ?_, ?_⟩
  · -- (1a) Pointwise bounds for `K_ord`, `Kpin`
    intro t ht
    refine ⟨?_, ?_⟩
    · have hwt0 : 0 ≤ |t| * Real.exp (b * a * |t|) := by positivity
      calc |t| * Real.exp (b * a * |t|) * ‖K_ord t‖
          ≤ |t| * Real.exp (b * a * |t|) * (‖KW t‖ + ‖Kk t‖ + ‖Kv t‖) :=
            mul_le_mul_of_nonneg_left (hKord_norm t) hwt0
        _ = |t| * Real.exp (b * a * |t|) * ‖KW t‖ +
            |t| * Real.exp (b * a * |t|) * ‖Kk t‖ +
            |t| * Real.exp (b * a * |t|) * ‖Kv t‖ := by ring
        _ ≤ Cdyad * (Bmax * N ^ 6 * P) + Cdyad * (Bmax * N ^ 6 * P) + Cdyad * (Bmax * N ^ 6 * P) :=
            add_le_add (add_le_add (hKW_pt t ht) (hKk_pt t ht)) (hKv_pt t ht)
        _ = (3 * Cdyad * Bmax) * (N ^ 6 * P) := by ring
        _ ≤ C_pt * (N ^ 6 * P) := mul_le_mul_of_nonneg_right
            (by unfold C_pt; linarith [show 0 ≤ 2 * (C₁ * (4 / 3) + C₂ * (2 / c₁)) + 4 by positivity])
            (by positivity)
        _ = C_pt * N ^ 6 * P := by ring
    · calc |t| * Real.exp (b * a * |t|) * ‖Kpin t‖
          ≤ Cdyad * (Bmax * N ^ 6) := hKpin_pt t ht
        _ = (Cdyad * Bmax) * N ^ 6 := by ring
        _ ≤ C_pt * N ^ 6 := mul_le_mul_of_nonneg_right
            (by unfold C_pt; linarith [show 0 ≤ 2 * Cdyad * Bmax + 2 * (C₁ * (4 / 3) + C₂ * (2 / c₁)) + 4 by positivity])
            (by positivity)
  · -- (1b) Moment bounds for `K_ord`, `Kpin`
    intro q
    have hKord_q : Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖K_ord t‖) volume := by
      refine (((hKW_mom q).1.add (hKk_mom q).1).add (hKv_mom q).1).mono' ?_ ?_
      · exact ((by fun_prop : Continuous fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|)).aestronglyMeasurable).mul
          hKord_int.aestronglyMeasurable.norm
      · filter_upwards with t
        rw [Real.norm_of_nonneg (by positivity)]
        simp only [Pi.add_apply]
        have := mul_le_mul_of_nonneg_left (hKord_norm t) (by positivity : 0 ≤ |t| ^ q * Real.exp (c * a * |t|))
        linarith
    refine ⟨hKord_q, (hKpin_mom q).1, ?_, ?_⟩
    · have hdom_le : ∀ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K_ord t‖ ≤
          (|t| ^ q * Real.exp (c * a * |t|) * ‖KW t‖ + |t| ^ q * Real.exp (c * a * |t|) * ‖Kk t‖) +
          |t| ^ q * Real.exp (c * a * |t|) * ‖Kv t‖ := fun t => by
        have := mul_le_mul_of_nonneg_left (hKord_norm t) (by positivity : 0 ≤ |t| ^ q * Real.exp (c * a * |t|))
        linarith
      have h12 : Integrable (fun t : ℝ =>
          |t| ^ q * Real.exp (c * a * |t|) * ‖KW t‖ + |t| ^ q * Real.exp (c * a * |t|) * ‖Kk t‖) volume :=
        (hKW_mom q).1.add (hKk_mom q).1
      calc ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K_ord t‖
          ≤ ∫ t : ℝ, ((|t| ^ q * Real.exp (c * a * |t|) * ‖KW t‖ +
              |t| ^ q * Real.exp (c * a * |t|) * ‖Kk t‖) +
              |t| ^ q * Real.exp (c * a * |t|) * ‖Kv t‖) :=
            integral_mono hKord_q (h12.add (hKv_mom q).1) hdom_le
        _ = (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖KW t‖) +
            (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖Kk t‖) +
            (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖Kv t‖) := by
            rw [integral_add h12 (hKv_mom q).1, integral_add (hKW_mom q).1 (hKk_mom q).1]
        _ ≤ Cdyad * (q.factorial : ℝ) / ((b - c) * a) ^ q * (Bmax * N ^ 6 * P) +
            Cdyad * (q.factorial : ℝ) / ((b - c) * a) ^ q * (Bmax * N ^ 6 * P) +
            Cdyad * (q.factorial : ℝ) / ((b - c) * a) ^ q * (Bmax * N ^ 6 * P) :=
            add_le_add (add_le_add (hKW_mom q).2 (hKk_mom q).2) (hKv_mom q).2
        _ = (3 * Cdyad * Bmax * (q.factorial : ℝ) / (b - c) ^ q) * (N ^ 6 * P / a ^ q) := by
            rw [mul_pow]; ring
        _ ≤ C_mom q * (N ^ 6 * P / a ^ q) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            unfold C_mom
            have : 0 ≤ 2 * (C₁ / (1 - c) ^ (q + 1) + C₂ * 2 / c₁) * (q.factorial : ℝ) +
              2 / (1 - c) ^ (q + 1) * (q.factorial : ℝ) := by
              have : 0 < 1 - c := by linarith
              positivity
            linarith
        _ = C_mom q * N ^ 6 * P / a ^ q := by ring
    · calc ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖Kpin t‖
          ≤ Cdyad * (q.factorial : ℝ) / ((b - c) * a) ^ q * (Bmax * N ^ 6) := (hKpin_mom q).2
        _ = (Cdyad * Bmax * (q.factorial : ℝ) / (b - c) ^ q) * (N ^ 6 / a ^ q) := by
            rw [mul_pow]; ring
        _ ≤ C_mom q * (N ^ 6 / a ^ q) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            unfold C_mom
            have h1 : 0 ≤ 2 * Cdyad * Bmax * (q.factorial : ℝ) / (b - c) ^ q := by
              have : 0 < b - c := by linarith
              positivity
            have h2 : 0 ≤ 2 * (C₁ / (1 - c) ^ (q + 1) + C₂ * 2 / c₁) * (q.factorial : ℝ) +
              2 / (1 - c) ^ (q + 1) * (q.factorial : ℝ) := by
              have : 0 < 1 - c := by linarith
              positivity
            linarith [show 3 * Cdyad * Bmax * (q.factorial : ℝ) / (b - c) ^ q =
              Cdyad * Bmax * (q.factorial : ℝ) / (b - c) ^ q +
              2 * Cdyad * Bmax * (q.factorial : ℝ) / (b - c) ^ q by ring]
        _ = C_mom q * N ^ 6 / a ^ q := by ring
  · -- (2a) Fourier of full artificial kernels `K_ord_full` and `K_pin_full`
    intro ω
    have hne_a : (ω : ℂ) * I + (a : ℂ) ≠ 0 := fun h0 => by
      have := congrArg Complex.re h0; simp at this; linarith
    have hne_ϖ : (ω : ℂ) * I + (ϖ : ℂ) ≠ 0 := fun h0 => by
      have := congrArg Complex.re h0; simp at this; linarith
    have hne_sub : (ϖ : ℂ) - (a : ℂ) ≠ 0 := by exact_mod_cast hne
    have hFWc : ∫ t : ℝ, Complex.exp (-(ω * t * I)) • W_cen t =
        ∑ i : Fin 2, (((1 / ((ω : ℂ) * I + (a : ℂ))) • (ψ i).smulRight (φ i)) -
          ((((ϖ : ℂ) / ((ω : ℂ) * I + (ϖ : ℂ))) * cc i / ((ω : ℂ) * I + (a : ℂ))) • (ψ i).smulRight Fa)) := by
      have hWc_eq : (fun t : ℝ => Complex.exp (-(ω * t * I)) • W_cen t) =
          fun t : ℝ => ∑ i : Fin 2,
            ((Complex.exp (-(ω * t * I)) •
              (if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) • (ψ i).smulRight (φ i) else 0) +
             Complex.exp (-(ω * t * I)) •
              (if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) •
                (-(((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ)) • (ψ i).smulRight Fa)) else 0)) +
             Complex.exp (-(ω * t * I)) •
              (if 0 ≤ t then ((Real.exp (-(ϖ * t)) : ℝ) : ℂ) •
                (((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ)) • (ψ i).smulRight Fa) else 0)) := by
        funext t
        by_cases ht : 0 ≤ t
        · simp only [W_cen, ht, ↓reduceIte, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hW := (artificialv4_impulse ha hP hϖa hc₁ hϖ1 hϖ2 hN (hsplit i) (hcc i) (hχ i) hFa).2.1 t
          rw [← hW]
          ext u
          simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.smulRight_apply, impulseK,
            smul_sub, smul_neg, smul_smul]
          rw [sub_eq_add_neg, add_assoc, ← neg_smul, ← neg_smul, ← add_smul]
          congr 1 <;> (congr 1; push_cast; ring)
        · ext u; simp [W_cen, ht]
      rw [hWc_eq]; simp only [Fin.sum_univ_two]
      have hWi : ∀ i : Fin 2, Integrable (fun t : ℝ =>
          (Complex.exp (-(ω * t * I)) •
            (if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) • (ψ i).smulRight (φ i) else 0) +
           Complex.exp (-(ω * t * I)) •
            (if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) •
              (-(((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ)) • (ψ i).smulRight Fa)) else 0)) +
           Complex.exp (-(ω * t * I)) •
            (if 0 ≤ t then ((Real.exp (-(ϖ * t)) : ℝ) : ℂ) •
              (((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ)) • (ψ i).smulRight Fa) else 0)) volume := fun i =>
        ((integrable_fourier_mod ω (integrable_indicator_exp_neg_smul ha0 _)).add
          (integrable_fourier_mod ω (integrable_indicator_exp_neg_smul ha0 _))).add
          (integrable_fourier_mod ω (integrable_indicator_exp_neg_smul hϖ0 _))
      have hWterm : ∀ i : Fin 2,
          ∫ t : ℝ, ((Complex.exp (-(ω * t * I)) •
              (if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) • (ψ i).smulRight (φ i) else 0) +
             Complex.exp (-(ω * t * I)) •
              (if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) •
                (-(((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ)) • (ψ i).smulRight Fa)) else 0)) +
             Complex.exp (-(ω * t * I)) •
              (if 0 ≤ t then ((Real.exp (-(ϖ * t)) : ℝ) : ℂ) •
                (((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ)) • (ψ i).smulRight Fa) else 0)) =
          (1 / ((ω : ℂ) * I + (a : ℂ))) • (ψ i).smulRight (φ i) -
            (((ϖ : ℂ) / ((ω : ℂ) * I + (ϖ : ℂ))) * cc i / ((ω : ℂ) * I + (a : ℂ))) •
              (ψ i).smulRight Fa := fun i => by
        have hWa : Integrable (fun t : ℝ =>
            Complex.exp (-(ω * t * I)) •
              (if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) • (ψ i).smulRight (φ i) else 0) +
            Complex.exp (-(ω * t * I)) •
              (if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) •
                (-(((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ)) • (ψ i).smulRight Fa)) else 0)) volume :=
          (integrable_fourier_mod ω (integrable_indicator_exp_neg_smul ha0 _)).add
            (integrable_fourier_mod ω (integrable_indicator_exp_neg_smul ha0 _))
        rw [integral_add hWa (integrable_fourier_mod ω (integrable_indicator_exp_neg_smul hϖ0 _)),
          integral_add (integrable_fourier_mod ω (integrable_indicator_exp_neg_smul ha0 _))
            (integrable_fourier_mod ω (integrable_indicator_exp_neg_smul ha0 _)),
          fourier_indicator_exp_neg_smul ha0 ω _, fourier_indicator_exp_neg_smul ha0 ω _,
          fourier_indicator_exp_neg_smul hϖ0 ω _, add_assoc, smul_neg, smul_smul, smul_smul,
          ← neg_smul, ← add_smul]
        rw [show (-(1 / ((ω : ℂ) * I + (a : ℂ)) * ((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ))) +
              1 / ((ω : ℂ) * I + (ϖ : ℂ)) * ((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ))) =
            -(((ϖ : ℂ) / ((ω : ℂ) * I + (ϖ : ℂ))) * cc i / ((ω : ℂ) * I + (a : ℂ))) by
          push_cast; field_simp [hne_a, hne_ϖ, hne_sub]; ring]
        rw [neg_smul, ← sub_eq_add_neg]
      rw [integral_add (hWi 0) (hWi 1), hWterm 0, hWterm 1]
    have hFkc : ∫ t : ℝ, Complex.exp (-(ω * t * I)) • k_cen t =
        ∑ i : Fin 2, ((((ϖ : ℂ) / ((ω : ℂ) * I + (ϖ : ℂ))) * cc i / ((ω : ℂ) * I + (a : ℂ))) • ψ i) := by
      have hkc_eq : (fun t : ℝ => Complex.exp (-(ω * t * I)) • k_cen t) =
          fun t : ℝ => ∑ i : Fin 2,
            (Complex.exp (-(ω * t * I)) •
              (if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) •
                (((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ)) • ψ i) else 0) +
             Complex.exp (-(ω * t * I)) •
              (if 0 ≤ t then ((Real.exp (-(ϖ * t)) : ℝ) : ℂ) •
                (-(((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ)) • ψ i)) else 0)) := by
        funext t
        by_cases ht : 0 ≤ t
        · simp only [k_cen, ht, ↓reduceIte, impulseK, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ext u; simp only [add_apply, neg_apply, smul_apply, smul_eq_mul]; push_cast; ring
        · ext u; simp [k_cen, ht]
      rw [hkc_eq]; simp only [Fin.sum_univ_two]
      have hKi : ∀ i : Fin 2, Integrable (fun t : ℝ =>
          Complex.exp (-(ω * t * I)) •
            (if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) •
              (((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ)) • ψ i) else 0) +
          Complex.exp (-(ω * t * I)) •
            (if 0 ≤ t then ((Real.exp (-(ϖ * t)) : ℝ) : ℂ) •
              (-(((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ)) • ψ i)) else 0)) volume := fun i =>
        (integrable_fourier_mod ω (integrable_indicator_exp_neg_smul ha0 _)).add
          (integrable_fourier_mod ω (integrable_indicator_exp_neg_smul hϖ0 _))
      rw [integral_add (hKi 0) (hKi 1)]
      congr 1 <;> (
        rw [integral_add (integrable_fourier_mod ω (integrable_indicator_exp_neg_smul ha0 _))
            (integrable_fourier_mod ω (integrable_indicator_exp_neg_smul hϖ0 _)),
          fourier_indicator_exp_neg_smul ha0 ω _, fourier_indicator_exp_neg_smul hϖ0 ω _]
        ext u; simp only [add_apply, neg_apply, smul_apply, smul_eq_mul]
        push_cast; field_simp [hne_a, hne_ϖ, hne_sub]; ring)
    have hFvc : ∫ t : ℝ, Complex.exp (-(ω * t * I)) • v_cen t =
        ∑ i : Fin 2, ((((ω : ℂ) * I * ((ϖ : ℂ) / ((ω : ℂ) * I + (ϖ : ℂ))) * cc i) /
          ((ω : ℂ) * I + (a : ℂ))) • ψ i) := by
      have hvc_eq : (fun t : ℝ => Complex.exp (-(ω * t * I)) • v_cen t) =
          fun t : ℝ => ∑ i : Fin 2,
            (Complex.exp (-(ω * t * I)) •
              (if 0 ≤ t then ((Real.exp (-(ϖ * t)) : ℝ) : ℂ) •
                (((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ) * (ϖ : ℂ)) • ψ i) else 0) +
             Complex.exp (-(ω * t * I)) •
              (if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) •
                (-(((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ) * (a : ℂ)) • ψ i)) else 0)) := by
        funext t
        by_cases ht : 0 ≤ t
        · simp only [v_cen, ht, ↓reduceIte, impulseK', Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ext u; simp only [add_apply, neg_apply, smul_apply, smul_eq_mul]; push_cast; ring
        · ext u; simp [v_cen, ht]
      rw [hvc_eq]; simp only [Fin.sum_univ_two]
      have hVi : ∀ i : Fin 2, Integrable (fun t : ℝ =>
          Complex.exp (-(ω * t * I)) •
            (if 0 ≤ t then ((Real.exp (-(ϖ * t)) : ℝ) : ℂ) •
              (((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ) * (ϖ : ℂ)) • ψ i) else 0) +
          Complex.exp (-(ω * t * I)) •
            (if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) •
              (-(((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ) * (a : ℂ)) • ψ i)) else 0)) volume := fun i =>
        (integrable_fourier_mod ω (integrable_indicator_exp_neg_smul hϖ0 _)).add
          (integrable_fourier_mod ω (integrable_indicator_exp_neg_smul ha0 _))
      rw [integral_add (hVi 0) (hVi 1)]
      congr 1 <;> (
        rw [integral_add (integrable_fourier_mod ω (integrable_indicator_exp_neg_smul hϖ0 _))
            (integrable_fourier_mod ω (integrable_indicator_exp_neg_smul ha0 _)),
          fourier_indicator_exp_neg_smul hϖ0 ω _, fourier_indicator_exp_neg_smul ha0 ω _]
        ext u; simp only [add_apply, neg_apply, smul_apply, smul_eq_mul]
        push_cast; field_simp [hne_a, hne_ϖ, hne_sub]; ring)
    constructor
    · have h1 : (fun t : ℝ => Complex.exp (-(ω * t * I)) • K_ord_full t) =
          fun t : ℝ => Complex.exp (-(ω * t * I)) • K_ord t + Complex.exp (-(ω * t * I)) • ord_cen t := by
        funext t; simp only [K_ord_full, smul_add]
      rw [h1, integral_add (integrable_fourier_mod ω hKord_int) (integrable_fourier_mod ω hord_cen_int), hKord_F ω]
      congr 1
      have h2 : (fun t : ℝ => Complex.exp (-(ω * t * I)) • ord_cen t) =
          fun t : ℝ => (iW (Complex.exp (-(ω * t * I)) • W_cen t) +
            ik (Complex.exp (-(ω * t * I)) • k_cen t)) +
            iv (Complex.exp (-(ω * t * I)) • v_cen t) := by
        funext t
        have hdec : ord_cen t = iW (W_cen t) + ik (k_cen t) + iv (v_cen t) := by
          ext x <;> simp [ord_cen, iW, ik, iv]
        rw [hdec, smul_add, smul_add, map_smul, map_smul, map_smul]
      have h12 : Integrable (fun t : ℝ => iW (Complex.exp (-(ω * t * I)) • W_cen t) +
          ik (Complex.exp (-(ω * t * I)) • k_cen t)) volume :=
        (iW.integrable_comp (integrable_fourier_mod ω hWcen_int)).add
          (ik.integrable_comp (integrable_fourier_mod ω hkcen_int))
      rw [h2, integral_add h12 (iv.integrable_comp (integrable_fourier_mod ω hvcen_int)),
        integral_add (iW.integrable_comp (integrable_fourier_mod ω hWcen_int)) (ik.integrable_comp (integrable_fourier_mod ω hkcen_int)),
        iW.integral_comp_comm (integrable_fourier_mod ω hWcen_int), ik.integral_comp_comm (integrable_fourier_mod ω hkcen_int),
        iv.integral_comp_comm (integrable_fourier_mod ω hvcen_int), hFWc, hFkc, hFvc]
      ext x
      · simp [iW, ik, iv, Fin.sum_univ_two]; abel
      · simp [iW, ik, iv, Fin.sum_univ_two]
      · simp [iW, ik, iv, Fin.sum_univ_two]
    · have h1 : (fun t : ℝ => Complex.exp (-(ω * t * I)) • K_pin_full t) =
          fun t : ℝ => Complex.exp (-(ω * t * I)) • Kpin t + Complex.exp (-(ω * t * I)) • pin_cen t := by
        funext t; simp only [K_pin_full, smul_add]
      rw [h1, integral_add (integrable_fourier_mod ω hKpin_int) (integrable_fourier_mod ω hpincen_int), hKpin_F ω,
        fourier_indicator_exp_neg_smul ha0 ω _, Finset.smul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_; rw [smul_smul, one_div_mul_eq_div]
  · -- (2b) Pointwise bounds for `K_ord_full` and `K_pin_full`
    intro t ht
    have hwt0 : 0 ≤ |t| * Real.exp (b * a * |t|) := by positivity
    have h1a : (1 : ℝ) ≤ 1 + a := by linarith
    have hN3_6 : N ^ 3 ≤ N ^ 6 := hN_pow 3 (by norm_num)
    have hN2_6 : N ^ 2 ≤ N ^ 6 := hN_pow 2 (by norm_num)
    have hPinv : 1 / P ≤ P := by
      have : 1 / P ≤ 1 := div_le_one_of_le₀ hP hP0.le
      linarith
    constructor
    · have hcen_wt : |t| * Real.exp (b * a * |t|) * ‖ord_cen t‖ ≤
          2 * (C₁ * (4 / 3) + C₂ * (2 / c₁)) * (1 + a) * N ^ 6 * P := by
        by_cases ht0 : 0 ≤ t
        · rw [abs_of_nonneg ht0]
          have he1 : t * Real.exp (b * a * t) * Real.exp (-(a * t)) ≤ 4 / 3 := by
            have h1' := pow_exp_le_factorial ht0 (mul_pos (by linarith) ha0 : 0 < (1 - b) * a) 1
            simp only [pow_one, Nat.factorial_one, Nat.cast_one] at h1'
            have hexp : Real.exp (b * a * t) * Real.exp (-(a * t)) = Real.exp (-((1 - b) * a * t)) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [mul_assoc, hexp]
            calc t * Real.exp (-((1 - b) * a * t)) ≤ 1 / ((1 - b) * a) := h1'
              _ ≤ 1 / (3 / 4 : ℝ) := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith)
              _ = 4 / 3 := by norm_num
          have he2 : t * Real.exp (b * a * t) * Real.exp (-(ϖ * t)) ≤ 2 / (c₁ * P) := by
            have hba : b * a ≤ a / 4 := by nlinarith
            have h1' := pow_exp_le_factorial ht0 (by linarith : 0 < ϖ - b * a) 1
            simp only [pow_one, Nat.factorial_one, Nat.cast_one] at h1'
            have hexp : Real.exp (b * a * t) * Real.exp (-(ϖ * t)) = Real.exp (-((ϖ - b * a) * t)) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [mul_assoc, hexp]
            calc t * Real.exp (-((ϖ - b * a) * t)) ≤ 1 / (ϖ - b * a) := h1'
              _ ≤ 1 / (c₁ * P / 2) := div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
              _ = 2 / (c₁ * P) := by field_simp
          calc t * Real.exp (b * a * t) * ‖ord_cen t‖
              ≤ t * Real.exp (b * a * t) * (2 * N *
                  ((C₁ * (1 + a) * N ^ 2 / P) * Real.exp (-(a * t)) + (C₂ * N ^ 2) * Real.exp (-(ϖ * t)))) :=
                mul_le_mul_of_nonneg_left ((hord_cen_norm t).trans (hcen_pt t ht0)) (by positivity)
            _ = 2 * C₁ * (1 + a) * N ^ 3 / P * (t * Real.exp (b * a * t) * Real.exp (-(a * t))) +
                2 * C₂ * N ^ 3 * (t * Real.exp (b * a * t) * Real.exp (-(ϖ * t))) := by ring
            _ ≤ 2 * C₁ * (1 + a) * N ^ 3 / P * (4 / 3) + 2 * C₂ * N ^ 3 * (2 / (c₁ * P)) :=
                add_le_add (mul_le_mul_of_nonneg_left he1 (by positivity))
                  (mul_le_mul_of_nonneg_left he2 (by positivity))
            _ ≤ (2 * (C₁ * (4 / 3) + C₂ * (2 / c₁)) * (1 + a) * N ^ 6) * (1 / P) := by
                have hA : N ^ 3 ≤ (1 + a) * N ^ 6 := hN3_6.trans (le_mul_of_one_le_left (by positivity) h1a)
                have h1' : 2 * C₁ * (1 + a) * N ^ 3 / P * (4 / 3) ≤
                    2 * C₁ * (4 / 3) * (1 + a) * N ^ 6 * (1 / P) := by
                  have := mul_le_mul_of_nonneg_left hN3_6 (by positivity : 0 ≤ 2 * C₁ * (4 / 3) * (1 + a) * (1 / P))
                  linarith [show 2 * C₁ * (1 + a) * N ^ 3 / P * (4 / 3) =
                    2 * C₁ * (4 / 3) * (1 + a) * (1 / P) * N ^ 3 by ring,
                    show 2 * C₁ * (4 / 3) * (1 + a) * N ^ 6 * (1 / P) =
                    2 * C₁ * (4 / 3) * (1 + a) * (1 / P) * N ^ 6 by ring]
                have h2' : 2 * C₂ * N ^ 3 * (2 / (c₁ * P)) ≤
                    2 * C₂ * (2 / c₁) * (1 + a) * N ^ 6 * (1 / P) := by
                  have := mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ 2 * C₂ * (2 / c₁) * (1 / P))
                  linarith [show 2 * C₂ * N ^ 3 * (2 / (c₁ * P)) =
                    2 * C₂ * (2 / c₁) * (1 / P) * N ^ 3 by field_simp,
                    show 2 * C₂ * (2 / c₁) * (1 + a) * N ^ 6 * (1 / P) =
                    2 * C₂ * (2 / c₁) * (1 / P) * ((1 + a) * N ^ 6) by ring]
                linarith
            _ ≤ 2 * (C₁ * (4 / 3) + C₂ * (2 / c₁)) * (1 + a) * N ^ 6 * P :=
                mul_le_mul_of_nonneg_left hPinv (by positivity)
        · have h0 : ord_cen t = 0 := by ext x <;> simp [ord_cen, W_cen, k_cen, v_cen, ht0]
          rw [h0, norm_zero, mul_zero]; positivity
      have hKord_t : |t| * Real.exp (b * a * |t|) * ‖K_ord t‖ ≤ 3 * Cdyad * Bmax * (1 + a) * N ^ 6 * P := by
        have h1 : |t| * Real.exp (b * a * |t|) * ‖K_ord t‖ ≤ 3 * Cdyad * Bmax * N ^ 6 * P := by
          have := mul_le_mul_of_nonneg_left (hKord_norm t) hwt0
          linarith [hKW_pt t ht, hKk_pt t ht, hKv_pt t ht]
        exact h1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) h1a) (by positivity)) hP0.le)
      calc |t| * Real.exp (b * a * |t|) * ‖K_ord_full t‖
          ≤ |t| * Real.exp (b * a * |t|) * (‖K_ord t‖ + ‖ord_cen t‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) hwt0
        _ = |t| * Real.exp (b * a * |t|) * ‖K_ord t‖ + |t| * Real.exp (b * a * |t|) * ‖ord_cen t‖ := by ring
        _ ≤ (3 * Cdyad * Bmax + 2 * (C₁ * (4 / 3) + C₂ * (2 / c₁))) * ((1 + a) * N ^ 6 * P) := by linarith
        _ ≤ C_pt * ((1 + a) * N ^ 6 * P) := mul_le_mul_of_nonneg_right
            (by unfold C_pt; linarith) (by positivity)
        _ = C_pt * (1 + a) * N ^ 6 * P := by ring
    · have hp_wt : |t| * Real.exp (b * a * |t|) * ‖pin_cen t‖ ≤ 3 * N ^ 6 := by
        by_cases ht0 : 0 ≤ t
        · rw [abs_of_nonneg ht0]
          have he1 : t * Real.exp (b * a * t) * Real.exp (-(a * t)) ≤ 4 / 3 := by
            have h1' := pow_exp_le_factorial ht0 (mul_pos (by linarith) ha0 : 0 < (1 - b) * a) 1
            simp only [pow_one, Nat.factorial_one, Nat.cast_one] at h1'
            have hexp : Real.exp (b * a * t) * Real.exp (-(a * t)) = Real.exp (-((1 - b) * a * t)) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [mul_assoc, hexp]
            calc t * Real.exp (-((1 - b) * a * t)) ≤ 1 / ((1 - b) * a) := h1'
              _ ≤ 1 / (3 / 4 : ℝ) := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith)
              _ = 4 / 3 := by norm_num
          calc t * Real.exp (b * a * t) * ‖pin_cen t‖
              ≤ t * Real.exp (b * a * t) * ((2 * N ^ 2 / P) * Real.exp (-(a * t))) :=
                mul_le_mul_of_nonneg_left (hpincen_pt t ht0) (by positivity)
            _ = (2 * N ^ 2 / P) * (t * Real.exp (b * a * t) * Real.exp (-(a * t))) := by ring
            _ ≤ (2 * N ^ 2 / 1) * (4 / 3) :=
                mul_le_mul (div_le_div_of_nonneg_left (by positivity) one_pos hP) he1 (by positivity) (by positivity)
            _ ≤ 3 * N ^ 6 := by
                have h83 : (2 * N ^ 2 / 1) * (4 / 3) = (8 / 3) * N ^ 2 := by ring
                linarith [hN2_6, sq_nonneg N]
        · simp only [pin_cen, ht0, ↓reduceIte, norm_zero, mul_zero]; positivity
      calc |t| * Real.exp (b * a * |t|) * ‖K_pin_full t‖
          ≤ |t| * Real.exp (b * a * |t|) * (‖Kpin t‖ + ‖pin_cen t‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) hwt0
        _ = |t| * Real.exp (b * a * |t|) * ‖Kpin t‖ + |t| * Real.exp (b * a * |t|) * ‖pin_cen t‖ := by ring
        _ ≤ (Cdyad * Bmax + 3) * N ^ 6 := by linarith [hKpin_pt t ht]
        _ ≤ C_pt * N ^ 6 := mul_le_mul_of_nonneg_right
            (by unfold C_pt; linarith [show 0 ≤ 2 * Cdyad * Bmax + 2 * (C₁ * (4 / 3) + C₂ * (2 / c₁)) + 1 by positivity])
            (by positivity)
  · -- (2c) Moment bounds for `K_ord_full` and `K_pin_full`
    intro q
    have h1c : 0 < 1 - c := by linarith
    have hbc : 0 < b - c := by linarith
    have hca_le : c * a ≤ a / 4 := by nlinarith
    have hκs : 0 < (1 - c) * a := mul_pos h1c ha0
    have hκf : 0 < ϖ - c * a := by linarith
    have h1a : (1 : ℝ) ≤ 1 + a := by linarith
    have hN3_6 : N ^ 3 ≤ N ^ 6 := hN_pow 3 (by norm_num)
    have hN2_6 : N ^ 2 ≤ N ^ 6 := hN_pow 2 (by norm_num)
    have hPinv : 1 / P ≤ P := (div_le_one_of_le₀ hP hP0.le).trans hP
    -- Central weighted dominators
    set DomC : ℝ → ℝ := (Ici (0 : ℝ)).indicator (fun t : ℝ =>
      (2 * N * (C₁ * (1 + a) * N ^ 2 / P)) * (t ^ q * Real.exp (-((1 - c) * a * t))) +
      (2 * N * (C₂ * N ^ 2)) * (t ^ q * Real.exp (-((ϖ - c * a) * t))))
    have hDomC_int : Integrable DomC volume := by
      rw [integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
      exact ((integrableOn_pow_mul_exp_neg_Ioi hκs q).const_mul _).add
        ((integrableOn_pow_mul_exp_neg_Ioi hκf q).const_mul _)
    have hord_cen_q : Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖ord_cen t‖) volume := by
      refine hDomC_int.mono' (((by fun_prop : Continuous fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|)).aestronglyMeasurable).mul
          hord_cen_int.aestronglyMeasurable.norm) ?_
      filter_upwards with t
      rw [Real.norm_of_nonneg (by positivity)]
      by_cases ht0 : 0 ≤ t
      · simp only [DomC, Set.indicator_of_mem (mem_Ici.mpr ht0), abs_of_nonneg ht0]
        have he1 : Real.exp (c * a * t) * Real.exp (-(a * t)) = Real.exp (-((1 - c) * a * t)) := by
          rw [← Real.exp_add]; congr 1; ring
        have he2 : Real.exp (c * a * t) * Real.exp (-(ϖ * t)) = Real.exp (-((ϖ - c * a) * t)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc t ^ q * Real.exp (c * a * t) * ‖ord_cen t‖
            ≤ t ^ q * Real.exp (c * a * t) * (2 * N *
                ((C₁ * (1 + a) * N ^ 2 / P) * Real.exp (-(a * t)) + (C₂ * N ^ 2) * Real.exp (-(ϖ * t)))) :=
              mul_le_mul_of_nonneg_left ((hord_cen_norm t).trans (hcen_pt t ht0)) (by positivity)
          _ = (2 * N * (C₁ * (1 + a) * N ^ 2 / P)) * (t ^ q * (Real.exp (c * a * t) * Real.exp (-(a * t)))) +
              (2 * N * (C₂ * N ^ 2)) * (t ^ q * (Real.exp (c * a * t) * Real.exp (-(ϖ * t)))) := by ring
          _ = _ := by rw [he1, he2]
      · have h0 : ord_cen t = 0 := by ext x <;> simp [ord_cen, W_cen, k_cen, v_cen, ht0]
        simp [DomC, Set.indicator_of_notMem (fun h : t ∈ Ici (0 : ℝ) => ht0 h), h0]
    have hKord_q : Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖K_ord t‖) volume := by
      refine (((hKW_mom q).1.add (hKk_mom q).1).add (hKv_mom q).1).mono' ?_ ?_
      · exact ((by fun_prop : Continuous fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|)).aestronglyMeasurable).mul
          hKord_int.aestronglyMeasurable.norm
      · filter_upwards with t
        rw [Real.norm_of_nonneg (by positivity)]
        simp only [Pi.add_apply]
        have := mul_le_mul_of_nonneg_left (hKord_norm t) (by positivity : 0 ≤ |t| ^ q * Real.exp (c * a * |t|))
        linarith
    have hKord_full_q : Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖K_ord_full t‖) volume := by
      refine (hKord_q.add hord_cen_q).mono' ?_ ?_
      · exact ((by fun_prop : Continuous fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|)).aestronglyMeasurable).mul
          (hKord_int.add hord_cen_int).aestronglyMeasurable.norm
      · filter_upwards with t
        rw [Real.norm_of_nonneg (by positivity)]
        simp only [Pi.add_apply]
        have := mul_le_mul_of_nonneg_left (norm_add_le (K_ord t) (ord_cen t))
          (by positivity : 0 ≤ |t| ^ q * Real.exp (c * a * |t|))
        linarith
    set DomP : ℝ → ℝ := (Ici (0 : ℝ)).indicator (fun t : ℝ =>
      (2 * N ^ 2 / P) * (t ^ q * Real.exp (-((1 - c) * a * t))))
    have hDomP_int : Integrable DomP volume := by
      rw [integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
      exact (integrableOn_pow_mul_exp_neg_Ioi hκs q).const_mul _
    have hpincen_q : Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖pin_cen t‖) volume := by
      refine hDomP_int.mono' (((by fun_prop : Continuous fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|)).aestronglyMeasurable).mul
          hpincen_int.aestronglyMeasurable.norm) ?_
      filter_upwards with t
      rw [Real.norm_of_nonneg (by positivity)]
      by_cases ht0 : 0 ≤ t
      · simp only [DomP, Set.indicator_of_mem (mem_Ici.mpr ht0), abs_of_nonneg ht0]
        have he1 : Real.exp (c * a * t) * Real.exp (-(a * t)) = Real.exp (-((1 - c) * a * t)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc t ^ q * Real.exp (c * a * t) * ‖pin_cen t‖
            ≤ t ^ q * Real.exp (c * a * t) * ((2 * N ^ 2 / P) * Real.exp (-(a * t))) :=
              mul_le_mul_of_nonneg_left (hpincen_pt t ht0) (by positivity)
          _ = (2 * N ^ 2 / P) * (t ^ q * (Real.exp (c * a * t) * Real.exp (-(a * t)))) := by ring
          _ = _ := by rw [he1]
      · simp [DomP, pin_cen, ht0]
    have hKpin_full_q : Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖K_pin_full t‖) volume := by
      refine ((hKpin_mom q).1.add hpincen_q).mono' ?_ ?_
      · exact ((by fun_prop : Continuous fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|)).aestronglyMeasurable).mul
          (hKpin_int.add hpincen_int).aestronglyMeasurable.norm
      · filter_upwards with t
        rw [Real.norm_of_nonneg (by positivity)]
        simp only [Pi.add_apply]
        have := mul_le_mul_of_nonneg_left (norm_add_le (Kpin t) (pin_cen t))
          (by positivity : 0 ≤ |t| ^ q * Real.exp (c * a * |t|))
        linarith
    refine ⟨hKord_full_q, hKpin_full_q, ?_, ?_⟩
    · have ha_pow : a ^ q ≤ a ^ (q + 1) := by rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) ha
      have hden1 : (1 - c) ^ (q + 1) * a ^ q ≤ ((1 - c) * a) ^ (q + 1) := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left ha_pow (by positivity)
      have hden2 : (c₁ * P / 2) * a ^ q ≤ (ϖ - c * a) ^ (q + 1) := by
        rw [pow_succ']
        exact mul_le_mul (by linarith) (pow_le_pow_left₀ ha0.le (by linarith) q) (by positivity) (by positivity)
      have hDomC_le : ∫ t : ℝ, DomC t ≤
          2 * (C₁ / (1 - c) ^ (q + 1) + C₂ * 2 / c₁) * (q.factorial : ℝ) * (1 + a) * N ^ 6 * P / a ^ q := by
        unfold DomC
        rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
          integral_add ((integrableOn_pow_mul_exp_neg_Ioi hκs q).const_mul _)
            ((integrableOn_pow_mul_exp_neg_Ioi hκf q).const_mul _),
          integral_const_mul, integral_const_mul, gamma_moment hκs q, gamma_moment hκf q]
        have ht1 : 2 * N * (C₁ * (1 + a) * N ^ 2 / P) * ((q.factorial : ℝ) / ((1 - c) * a) ^ (q + 1)) ≤
            2 * (C₁ / (1 - c) ^ (q + 1)) * (q.factorial : ℝ) * (1 + a) * N ^ 6 * P / a ^ q := by
          calc _ ≤ 2 * N * (C₁ * (1 + a) * N ^ 2 / P) * ((q.factorial : ℝ) / ((1 - c) ^ (q + 1) * a ^ q)) :=
                mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_left (by positivity) (by positivity) hden1) (by positivity)
            _ = 2 * (C₁ / (1 - c) ^ (q + 1)) * (q.factorial : ℝ) * (1 + a) * N ^ 3 * (1 / P) / a ^ q := by
                field_simp
            _ ≤ 2 * (C₁ / (1 - c) ^ (q + 1)) * (q.factorial : ℝ) * (1 + a) * N ^ 6 * P / a ^ q :=
                div_le_div_of_nonneg_right
                  (mul_le_mul (mul_le_mul_of_nonneg_left hN3_6 (by positivity)) hPinv (by positivity) (by positivity))
                  (by positivity)
        have ht2 : 2 * N * (C₂ * N ^ 2) * ((q.factorial : ℝ) / (ϖ - c * a) ^ (q + 1)) ≤
            2 * (C₂ * 2 / c₁) * (q.factorial : ℝ) * (1 + a) * N ^ 6 * P / a ^ q := by
          have hA : N ^ 3 ≤ (1 + a) * N ^ 6 := hN3_6.trans (le_mul_of_one_le_left (by positivity) h1a)
          calc _ ≤ 2 * N * (C₂ * N ^ 2) * ((q.factorial : ℝ) / ((c₁ * P / 2) * a ^ q)) :=
                mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_left (by positivity) (by positivity) hden2) (by positivity)
            _ = 2 * (C₂ * 2 / c₁) * (q.factorial : ℝ) * N ^ 3 * (1 / P) / a ^ q := by field_simp
            _ ≤ 2 * (C₂ * 2 / c₁) * (q.factorial : ℝ) * ((1 + a) * N ^ 6) * P / a ^ q :=
                div_le_div_of_nonneg_right
                  (mul_le_mul (mul_le_mul_of_nonneg_left hA (by positivity)) hPinv (by positivity) (by positivity))
                  (by positivity)
            _ = 2 * (C₂ * 2 / c₁) * (q.factorial : ℝ) * (1 + a) * N ^ 6 * P / a ^ q := by ring
        exact (add_le_add ht1 ht2).trans (le_of_eq (by ring))
      have hord_cen_int_le : ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖ord_cen t‖ ≤ ∫ t : ℝ, DomC t :=
        integral_mono hord_cen_q hDomC_int fun t => by
          by_cases ht0 : 0 ≤ t
          · simp only [DomC, Set.indicator_of_mem (mem_Ici.mpr ht0), abs_of_nonneg ht0]
            have he1 : Real.exp (c * a * t) * Real.exp (-(a * t)) = Real.exp (-((1 - c) * a * t)) := by
              rw [← Real.exp_add]; congr 1; ring
            have he2 : Real.exp (c * a * t) * Real.exp (-(ϖ * t)) = Real.exp (-((ϖ - c * a) * t)) := by
              rw [← Real.exp_add]; congr 1; ring
            calc t ^ q * Real.exp (c * a * t) * ‖ord_cen t‖
                ≤ t ^ q * Real.exp (c * a * t) * (2 * N *
                    ((C₁ * (1 + a) * N ^ 2 / P) * Real.exp (-(a * t)) + (C₂ * N ^ 2) * Real.exp (-(ϖ * t)))) :=
                  mul_le_mul_of_nonneg_left ((hord_cen_norm t).trans (hcen_pt t ht0)) (by positivity)
              _ = (2 * N * (C₁ * (1 + a) * N ^ 2 / P)) * (t ^ q * Real.exp (-((1 - c) * a * t))) +
                  (2 * N * (C₂ * N ^ 2)) * (t ^ q * Real.exp (-((ϖ - c * a) * t))) := by rw [← he1, ← he2]; ring
          · have h0 : ord_cen t = 0 := by ext x <;> simp [ord_cen, W_cen, k_cen, v_cen, ht0]
            simp [DomC, Set.indicator_of_notMem (fun h : t ∈ Ici (0 : ℝ) => ht0 h), h0]
      have hKord_q_le : ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K_ord t‖ ≤
          (3 * Cdyad * Bmax * (q.factorial : ℝ) / (b - c) ^ q) * ((1 + a) * N ^ 6 * P / a ^ q) := by
        have hdom_le : ∀ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K_ord t‖ ≤
            (|t| ^ q * Real.exp (c * a * |t|) * ‖KW t‖ + |t| ^ q * Real.exp (c * a * |t|) * ‖Kk t‖) +
            |t| ^ q * Real.exp (c * a * |t|) * ‖Kv t‖ := fun t => by
          have := mul_le_mul_of_nonneg_left (hKord_norm t) (by positivity : 0 ≤ |t| ^ q * Real.exp (c * a * |t|))
          linarith
        have h12 : Integrable (fun t : ℝ =>
            |t| ^ q * Real.exp (c * a * |t|) * ‖KW t‖ + |t| ^ q * Real.exp (c * a * |t|) * ‖Kk t‖) volume :=
          (hKW_mom q).1.add (hKk_mom q).1
        have h1 : ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K_ord t‖ ≤
            (3 * Cdyad * Bmax * (q.factorial : ℝ) / (b - c) ^ q) * (N ^ 6 * P / a ^ q) := by
          calc ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K_ord t‖
              ≤ ∫ t : ℝ, ((|t| ^ q * Real.exp (c * a * |t|) * ‖KW t‖ +
                  |t| ^ q * Real.exp (c * a * |t|) * ‖Kk t‖) +
                  |t| ^ q * Real.exp (c * a * |t|) * ‖Kv t‖) :=
                integral_mono hKord_q (h12.add (hKv_mom q).1) hdom_le
            _ = (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖KW t‖) +
                (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖Kk t‖) +
                (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖Kv t‖) := by
                rw [integral_add h12 (hKv_mom q).1, integral_add (hKW_mom q).1 (hKk_mom q).1]
            _ ≤ Cdyad * (q.factorial : ℝ) / ((b - c) * a) ^ q * (Bmax * N ^ 6 * P) +
                Cdyad * (q.factorial : ℝ) / ((b - c) * a) ^ q * (Bmax * N ^ 6 * P) +
                Cdyad * (q.factorial : ℝ) / ((b - c) * a) ^ q * (Bmax * N ^ 6 * P) :=
                add_le_add (add_le_add (hKW_mom q).2 (hKk_mom q).2) (hKv_mom q).2
            _ = (3 * Cdyad * Bmax * (q.factorial : ℝ) / (b - c) ^ q) * (N ^ 6 * P / a ^ q) := by
                rw [mul_pow]; ring
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) h1a) hP0.le) (by positivity)
      calc ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K_ord_full t‖
          ≤ ∫ t : ℝ, (|t| ^ q * Real.exp (c * a * |t|) * ‖K_ord t‖ +
              |t| ^ q * Real.exp (c * a * |t|) * ‖ord_cen t‖) :=
            integral_mono hKord_full_q (hKord_q.add hord_cen_q) fun t => by
              have := mul_le_mul_of_nonneg_left (norm_add_le (K_ord t) (ord_cen t))
                (by positivity : 0 ≤ |t| ^ q * Real.exp (c * a * |t|))
              linarith
        _ = (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K_ord t‖) +
            (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖ord_cen t‖) :=
            integral_add hKord_q hord_cen_q
        _ ≤ (3 * Cdyad * Bmax * (q.factorial : ℝ) / (b - c) ^ q +
              2 * (C₁ / (1 - c) ^ (q + 1) + C₂ * 2 / c₁) * (q.factorial : ℝ)) *
              ((1 + a) * N ^ 6 * P / a ^ q) :=
            (add_le_add hKord_q_le (hord_cen_int_le.trans hDomC_le)).trans (le_of_eq (by ring))
        _ ≤ C_mom q * ((1 + a) * N ^ 6 * P / a ^ q) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            unfold C_mom
            linarith [show 0 ≤ 2 / (1 - c) ^ (q + 1) * (q.factorial : ℝ) by positivity]
        _ = C_mom q * (1 + a) * N ^ 6 * P / a ^ q := by ring
    · have ha_pow : a ^ q ≤ a ^ (q + 1) := by rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) ha
      have hden1 : (1 - c) ^ (q + 1) * a ^ q ≤ ((1 - c) * a) ^ (q + 1) := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left ha_pow (by positivity)
      have hDomP_le : ∫ t : ℝ, DomP t ≤ (2 / (1 - c) ^ (q + 1) * (q.factorial : ℝ)) * (N ^ 6 / a ^ q) := by
        unfold DomP
        rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
          integral_const_mul, gamma_moment hκs q]
        calc (2 * N ^ 2 / P) * ((q.factorial : ℝ) / ((1 - c) * a) ^ (q + 1))
            ≤ (2 * N ^ 2 / 1) * ((q.factorial : ℝ) / ((1 - c) ^ (q + 1) * a ^ q)) :=
              mul_le_mul (div_le_div_of_nonneg_left (by positivity) one_pos hP)
                (div_le_div_of_nonneg_left (by positivity) (by positivity) hden1) (by positivity) (by positivity)
          _ = (2 / (1 - c) ^ (q + 1) * (q.factorial : ℝ)) * (N ^ 2 / a ^ q) := by field_simp
          _ ≤ (2 / (1 - c) ^ (q + 1) * (q.factorial : ℝ)) * (N ^ 6 / a ^ q) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hN2_6 (by positivity)) (by positivity)
      have hpincen_le : ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖pin_cen t‖ ≤ ∫ t : ℝ, DomP t :=
        integral_mono hpincen_q hDomP_int fun t => by
          by_cases ht0 : 0 ≤ t
          · simp only [DomP, Set.indicator_of_mem (mem_Ici.mpr ht0), abs_of_nonneg ht0]
            have he1 : Real.exp (c * a * t) * Real.exp (-(a * t)) = Real.exp (-((1 - c) * a * t)) := by
              rw [← Real.exp_add]; congr 1; ring
            calc t ^ q * Real.exp (c * a * t) * ‖pin_cen t‖
                ≤ t ^ q * Real.exp (c * a * t) * ((2 * N ^ 2 / P) * Real.exp (-(a * t))) :=
                  mul_le_mul_of_nonneg_left (hpincen_pt t ht0) (by positivity)
              _ = _ := by rw [← he1]; ring
          · simp [DomP, pin_cen, ht0]
      calc ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K_pin_full t‖
          ≤ ∫ t : ℝ, (|t| ^ q * Real.exp (c * a * |t|) * ‖Kpin t‖ +
              |t| ^ q * Real.exp (c * a * |t|) * ‖pin_cen t‖) :=
            integral_mono hKpin_full_q ((hKpin_mom q).1.add hpincen_q) fun t => by
              have := mul_le_mul_of_nonneg_left (norm_add_le (Kpin t) (pin_cen t))
                (by positivity : 0 ≤ |t| ^ q * Real.exp (c * a * |t|))
              linarith
        _ = (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖Kpin t‖) +
            (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖pin_cen t‖) :=
            integral_add (hKpin_mom q).1 hpincen_q
        _ ≤ (Cdyad * Bmax * (q.factorial : ℝ) / (b - c) ^ q +
              2 / (1 - c) ^ (q + 1) * (q.factorial : ℝ)) * (N ^ 6 / a ^ q) := by
            have h1 : ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖Kpin t‖ ≤
                (Cdyad * Bmax * (q.factorial : ℝ) / (b - c) ^ q) * (N ^ 6 / a ^ q) := by
              calc _ ≤ Cdyad * (q.factorial : ℝ) / ((b - c) * a) ^ q * (Bmax * N ^ 6) := (hKpin_mom q).2
                _ = _ := by rw [mul_pow]; ring
            linarith [hpincen_le.trans hDomP_le]
        _ ≤ C_mom q * (N ^ 6 / a ^ q) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            unfold C_mom
            have h1 : 0 ≤ 2 * Cdyad * Bmax * (q.factorial : ℝ) / (b - c) ^ q := by positivity
            have h2 : 0 ≤ 2 * (C₁ / (1 - c) ^ (q + 1) + C₂ * 2 / c₁) * (q.factorial : ℝ) := by positivity
            linarith [show 3 * Cdyad * Bmax * (q.factorial : ℝ) / (b - c) ^ q =
              Cdyad * Bmax * (q.factorial : ℝ) / (b - c) ^ q +
              2 * Cdyad * Bmax * (q.factorial : ℝ) / (b - c) ^ q by ring]
        _ = C_mom q * N ^ 6 / a ^ q := by ring

end OrdinaryKernelTheorem

/-! ### Part 5: Corollary `ordinarykernelv4:field` -/

section OrdinaryKernelField

private lemma comp_moment_bound
    {𝒳 Z : Type*} [NormedAddCommGroup 𝒳] [NormedSpace ℂ 𝒳]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {a c M B : ℝ} {q : ℕ} {K : ℝ → 𝒳 →L[ℂ] 𝒳} (T : Z →L[ℂ] 𝒳)
    (hKm : AEStronglyMeasurable K volume)
    (hKi : Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖K t‖) volume)
    (hMle : ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K t‖ ≤ M)
    (hTB : ‖T‖ ≤ B) :
    Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖(K t).comp T‖) volume ∧
    ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖(K t).comp T‖ ≤ M * B := by
  set Rcomp : (𝒳 →L[ℂ] 𝒳) →L[ℂ] (Z →L[ℂ] 𝒳) := (ContinuousLinearMap.compL ℂ Z 𝒳 𝒳).flip T
  have hmeas : AEStronglyMeasurable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖(K t).comp T‖) volume :=
    ((by fun_prop : Continuous fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|)).aestronglyMeasurable).mul
      (Rcomp.continuous.comp_aestronglyMeasurable hKm).norm
  have hint : Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖(K t).comp T‖) volume := by
    refine (hKi.const_mul B).mono' hmeas (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : ‖(K t).comp T‖ ≤ ‖K t‖ * B :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left hTB (norm_nonneg _))
    calc |t| ^ q * Real.exp (c * a * |t|) * ‖(K t).comp T‖
        ≤ |t| ^ q * Real.exp (c * a * |t|) * (‖K t‖ * B) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = B * (|t| ^ q * Real.exp (c * a * |t|) * ‖K t‖) := by ring
  refine ⟨hint, ?_⟩
  calc ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖(K t).comp T‖
      ≤ ∫ t : ℝ, B * (|t| ^ q * Real.exp (c * a * |t|) * ‖K t‖) :=
        integral_mono hint (hKi.const_mul B) fun t => by
          have h1 : ‖(K t).comp T‖ ≤ ‖K t‖ * B :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left hTB (norm_nonneg _))
          calc |t| ^ q * Real.exp (c * a * |t|) * ‖(K t).comp T‖
              ≤ |t| ^ q * Real.exp (c * a * |t|) * (‖K t‖ * B) := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = B * (|t| ^ q * Real.exp (c * a * |t|) * ‖K t‖) := by ring
    _ = B * ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K t‖ := integral_const_mul _ _
    _ ≤ B * M := mul_le_mul_of_nonneg_left hMle ((norm_nonneg T).trans hTB)
    _ = M * B := by ring

set_option maxHeartbeats 400000 in
/-- **Corollary `ordinarykernelv4:field`** (*The actual ordinary field component*, paper lines
19240–19304):
Simultaneously realizes the ordinary filtered field component `K_W` in `𝒳` together with its `Y₀`
observation `K_ord` in the product space `𝒳 × (Y₀ × ℂ × ℂ)` (for both the reduced resolvent `R_Q`
and the full artificial resolvent `R_𝒜`, at any allowed filter rate `ϖ`). For every `q : ℕ`,
proves:
1. (`ordinarykernelv4:fieldmoment`): `∫ |t|^q e^{ca|t|} ‖K_W(t)‖_{𝒳 → 𝒳} dt ≤ C_q(a) P / a^q`.
2. (`ordinarykernelv4:fieldprep`): `∫ |t|^q e^{ca|t|} ‖K_W(t) ∘ ι_𝒢‖_{𝒢 → 𝒳} dt ≤ C_q(a) √P / a^q`
   for any prepared embedding `ι_𝒢 : 𝒢 →L[ℂ] 𝒳` with `‖ι_𝒢‖ ≤ P^{-1/2}`.
3. (`ordinarykernelv4:fieldburn`): `∫ |t|^q e^{ca|t|} ‖K_W(t) ∘ C_r‖_{X → 𝒳} dt ≤ C_q(a) P² / a^q`
   for any burning map `C_r : X →L[ℂ] 𝒳` with `‖C_r‖ ≤ C_rB * P`. -/
theorem ordinarykernelv4_field
    {𝒳 Y₀ 𝒢 X : Type*}
    [NormedAddCommGroup 𝒳] [NormedSpace ℂ 𝒳] [CompleteSpace 𝒳]
    [NormedAddCommGroup Y₀] [NormedSpace ℂ Y₀] [CompleteSpace Y₀]
    [NormedAddCommGroup 𝒢] [NormedSpace ℂ 𝒢]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    {a b c P ϖ c₁ c₂ Cstar N C_rB : ℝ}
    (ha : 1 ≤ a) (hP : 1 ≤ P) (hc : 0 < c) (hcb : c < b) (hb : b ≤ 1 / 4)
    (hc₁ : 0 < c₁) (hϖa : 2 * a ≤ ϖ) (hϖ1 : c₁ * P ≤ ϖ) (hϖ2 : ϖ ≤ c₂ * P)
    (hCs : 0 < Cstar) (hN : 1 ≤ N)
    {U : Set ℂ} (hU : IsOpen U) (hU_sub : ∀ z : ℂ, |z.re| ≤ b * a → z ∈ U)
    (RQ : ℂ → 𝒳 →L[ℂ] 𝒳) (U_obs : ℂ → 𝒳 →L[ℂ] Y₀)
    (hRQ_d : ∀ z ∈ U, HasDerivAt RQ (-(RQ z * RQ z)) z)
    (hU_d : ∀ z ∈ U, HasDerivAt U_obs (-((U_obs z).comp (RQ z))) z)
    (ℓ : Y₀ →L[ℂ] ℂ) (Fa_X : 𝒳) (Fa_Y : Y₀)
    (hℓ : ‖ℓ‖ ≤ N / P) (hFa_X : ‖Fa_X‖ ≤ N * P) (hFa_Y : ‖Fa_Y‖ ≤ N * P)
    (hRQ_low : ∀ z : ℂ, |z.re| ≤ b * a → a + |z.im| ≤ Cstar * P ^ 2 →
      ‖RQ z‖ ≤ N * (a + |z.im|) ^ (-(3 : ℝ) / 4))
    (hRQ_high : ∀ z : ℂ, |z.re| ≤ b * a → Cstar * P ^ 2 ≤ a + |z.im| →
      ‖RQ z‖ ≤ N * (a + |z.im|) ^ (-(1 : ℝ)))
    (hobs_low : ∀ z : ℂ, |z.re| ≤ b * a → a + |z.im| ≤ Cstar * P ^ 2 →
      ‖U_obs z‖ ≤ N * (P * ‖RQ z‖ + √P * ‖RQ z‖ ^ ((3 : ℝ) / 4)))
    (hobs_high : ∀ z : ℂ, |z.re| ≤ b * a → Cstar * P ^ 2 ≤ a + |z.im| →
      ‖U_obs z‖ ≤ N * √P * (a + |z.im|) ^ (-(3 : ℝ) / 4))
    -- Central modes realized simultaneously in `𝒳` and `Y₀`
    (φ_X : Fin 2 → 𝒳) (φ_Y χ_Y : Fin 2 → Y₀) (cc : Fin 2 → ℂ) (ψ : Fin 2 → 𝒳 →L[ℂ] ℂ)
    (hsplit_Y : ∀ i, φ_Y i = χ_Y i + cc i • Fa_Y)
    (hcc : ∀ i, ‖cc i‖ ≤ N / P) (hφ_X : ∀ i, ‖φ_X i‖ ≤ N) (hχ_Y : ∀ i, ‖χ_Y i‖ ≤ N / P)
    (hψ : ∀ i, ‖ψ i‖ ≤ N)
    -- Prepared embedding `ι_𝒢 : 𝒢 →L[ℂ] 𝒳` and burning injection `C_r : X →L[ℂ] 𝒳`
    (ιG : 𝒢 →L[ℂ] 𝒳) (hιG : ‖ιG‖ ≤ P ^ (-(1 : ℝ) / 2))
    (Cr : X →L[ℂ] 𝒳) (hCr : ‖Cr‖ ≤ C_rB * P) :
    let pinM : ℂ → 𝒳 →L[ℂ] ℂ := fun z => ℓ.comp (U_obs z)
    let kM : ℂ → 𝒳 →L[ℂ] ℂ := fun z => ((ϖ : ℂ) / (z + (ϖ : ℂ))) • pinM z
    let vM : ℂ → 𝒳 →L[ℂ] ℂ := fun z => (z * (ϖ : ℂ) / (z + (ϖ : ℂ))) • pinM z
    let WM_X : ℂ → 𝒳 →L[ℂ] 𝒳 := fun z => RQ z - (kM z).smulRight Fa_X
    let WM_Y : ℂ → 𝒳 →L[ℂ] Y₀ := fun z => U_obs z - (kM z).smulRight Fa_Y
    let Mprod : ℂ → 𝒳 →L[ℂ] (𝒳 × (Y₀ × (ℂ × ℂ))) :=
      fun z => (WM_X z).prod ((WM_Y z).prod ((kM z).prod (vM z)))
    ∃ (K_prod K_prod_full : ℝ → 𝒳 →L[ℂ] (𝒳 × (Y₀ × (ℂ × ℂ)))) (C_mom : ℕ → ℝ),
      (∀ q, 0 < C_mom q) ∧
      -- Simultaneous realization in `𝒳 × (Y₀ × ℂ × ℂ)`
      Integrable K_prod volume ∧ Integrable K_prod_full volume ∧
      (∀ ω : ℝ, (∫ t : ℝ, Complex.exp (-(ω * t * I)) • K_prod t) = Mprod (ω * I)) ∧
      (∀ ω : ℝ,
        let fϖ : ℂ := (ϖ : ℂ) / ((ω : ℂ) * I + (ϖ : ℂ))
        (∫ t : ℝ, Complex.exp (-(ω * t * I)) • K_prod_full t) = Mprod (ω * I) +
          ∑ i : Fin 2,
            ((((1 / ((ω : ℂ) * I + (a : ℂ))) • (ψ i).smulRight (φ_X i)) -
              ((fϖ * cc i / ((ω : ℂ) * I + (a : ℂ))) • (ψ i).smulRight Fa_X)).prod
             (((((1 / ((ω : ℂ) * I + (a : ℂ))) • (ψ i).smulRight (φ_Y i)) -
                ((fϖ * cc i / ((ω : ℂ) * I + (a : ℂ))) • (ψ i).smulRight Fa_Y)).prod
               ((((fϖ * cc i / ((ω : ℂ) * I + (a : ℂ))) • ψ i)).prod
                ((((ω : ℂ) * I * fϖ * cc i / ((ω : ℂ) * I + (a : ℂ))) • ψ i))))))) ∧
      -- Bounds on the actual field component `K_W(t) = fst ∘ K_prod(t)` (both reduced & full)
      (∀ q : ℕ,
        let KW : ℝ → 𝒳 →L[ℂ] 𝒳 := fun t => (ContinuousLinearMap.fst ℂ 𝒳 (Y₀ × (ℂ × ℂ))).comp (K_prod t)
        let KW_full : ℝ → 𝒳 →L[ℂ] 𝒳 := fun t => (ContinuousLinearMap.fst ℂ 𝒳 (Y₀ × (ℂ × ℂ))).comp (K_prod_full t)
        Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖KW t‖) volume ∧
        Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖KW_full t‖) volume ∧
        Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖(KW t).comp ιG‖) volume ∧
        Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖(KW_full t).comp ιG‖) volume ∧
        Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖(KW t).comp Cr‖) volume ∧
        Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖(KW_full t).comp Cr‖) volume ∧
        -- (`ordinarykernelv4:fieldmoment`)
        ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖KW t‖ ≤ C_mom q * N ^ 7 * P / a ^ q ∧
        ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖KW_full t‖ ≤ C_mom q * N ^ 7 * P / a ^ q ∧
        -- (`ordinarykernelv4:fieldprep`)
        ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖(KW t).comp ιG‖ ≤ C_mom q * N ^ 7 * √P / a ^ q ∧
        ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖(KW_full t).comp ιG‖ ≤ C_mom q * N ^ 7 * √P / a ^ q ∧
        -- (`ordinarykernelv4:fieldburn`)
        ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖(KW t).comp Cr‖ ≤ C_mom q * C_rB * N ^ 7 * P ^ 2 / a ^ q ∧
        ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖(KW_full t).comp Cr‖ ≤
          C_mom q * C_rB * N ^ 7 * P ^ 2 / a ^ q) := by
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < P := by linarith
  have hϖ0 : 0 < ϖ := by linarith
  have hne : ϖ - a ≠ 0 := by linarith
  have hN_pow : ∀ m : ℕ, m ≤ 7 → N ^ m ≤ N ^ 7 := fun m hm => pow_le_pow_right₀ hN hm
  obtain ⟨K_ord, K_ord_full, _, _, _, _, _, _,
    hKord_int, _, hKord_F, _, _, hKord_full_int, _, hKord_full_F, _, _⟩ :=
    ordinarykernelv4_theorem ha hP hc hcb hb hc₁ hϖa hϖ1 hϖ2 hCs hN hU hU_sub RQ U_obs hRQ_d hU_d
      ℓ Fa_Y hℓ hFa_Y hRQ_low hRQ_high hobs_low hobs_high φ_Y χ_Y cc ψ hsplit_Y hcc hχ_Y hψ
  obtain ⟨hV_open, hV_sub, -, hk_diff, -, hpin_diff, C_band, hband⟩ :=
    ordinarykernelv4_bands ha hP hb hϖa hϖ2 hCs hN hU hU_sub RQ U_obs hRQ_d hU_d ℓ Fa_Y hℓ hFa_Y
      hRQ_low hRQ_high hobs_low hobs_high
  set V : Set ℂ := U ∩ {z : ℂ | -(ϖ / 2) < z.re}
  set pinM : ℂ → 𝒳 →L[ℂ] ℂ := fun z => ℓ.comp (U_obs z)
  set kM : ℂ → 𝒳 →L[ℂ] ℂ := fun z => ((ϖ : ℂ) / (z + (ϖ : ℂ))) • pinM z
  set vM : ℂ → 𝒳 →L[ℂ] ℂ := fun z => (z * (ϖ : ℂ) / (z + (ϖ : ℂ))) • pinM z
  set WM_X : ℂ → 𝒳 →L[ℂ] 𝒳 := fun z => RQ z - (kM z).smulRight Fa_X
  set WM_Y : ℂ → 𝒳 →L[ℂ] Y₀ := fun z => U_obs z - (kM z).smulRight Fa_Y
  set Mprod : ℂ → 𝒳 →L[ℂ] (𝒳 × (Y₀ × (ℂ × ℂ))) :=
    fun z => (WM_X z).prod ((WM_Y z).prod ((kM z).prod (vM z)))
  have hRQ_diff : DifferentiableOn ℂ RQ V := fun z hz =>
    (hRQ_d z hz.1).differentiableAt.differentiableWithinAt
  set Lx : (𝒳 →L[ℂ] ℂ) →L[ℂ] (𝒳 →L[ℂ] 𝒳) := (ContinuousLinearMap.smulRightL ℂ 𝒳 𝒳).flip Fa_X
  have hWMX_diff : DifferentiableOn ℂ WM_X V :=
    hRQ_diff.sub (Lx.differentiable.comp_differentiableOn hk_diff)
  have hiter_RQ := iteratedDeriv_multiplier_eq hU hRQ_d hRQ_d
  have hRQ_unif : ∀ z : ℂ, |z.re| ≤ b * a → ‖RQ z‖ ≤ N * (a + |z.im|) ^ (-(3 : ℝ) / 4) := by
    intro z hz
    have hR1 : 1 ≤ a + |z.im| := by linarith [abs_nonneg z.im]
    rcases le_or_gt (a + |z.im|) (Cstar * P ^ 2) with hR | hR
    · exact hRQ_low z hz hR
    · exact (hRQ_high z hz hR.le).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)) (by linarith))
  set Bmax : ℝ := max (C_band 0) (max (C_band 1) (C_band 2))
  have hBmax0 : 0 < Bmax := lt_of_lt_of_le (hband 0).1 (le_max_left _ _)
  obtain ⟨hUf_open, hUf_sub, hφ1_diff, -, hfilt_bd⟩ := scalar_filter_deriv_bounds ha0 hb hϖa
  have hpin_unif : ∀ m : ℕ, m ≤ 2 → ∀ z : ℂ, |z.re| ≤ b * a →
      ‖iteratedDeriv m pinM z‖ ≤ Bmax * N ^ 6 * (a + |z.im|) ^ (-(3 * ((m : ℝ) + 1) / 4)) := by
    intro m hm z hz
    set R := a + |z.im|
    have hR1 : 1 ≤ R := by unfold R; linarith [abs_nonneg z.im]
    have hCm : C_band m ≤ Bmax := by
      unfold Bmax
      interval_cases m
      · exact le_max_left _ _
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_right _ _) (le_max_right _ _)
    have hNm : N ^ (m + 4) ≤ N ^ 6 := pow_le_pow_right₀ hN (by omega)
    have hPinv : P ^ (-(1 : ℝ) / 2) ≤ 1 := by
      calc P ^ (-(1 : ℝ) / 2) ≤ P ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP (by norm_num)
        _ = 1 := Real.rpow_zero P
    have hRpow : R ^ (-(3 : ℝ) / 4 - (m : ℝ)) ≤ R ^ (-(3 * ((m : ℝ) + 1) / 4)) :=
      Real.rpow_le_rpow_of_exponent_le hR1 (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith)
    obtain ⟨hlow, hhigh⟩ := (hband m).2 z hz
    rcases le_or_gt R (Cstar * P ^ 2) with hR | hR
    · exact (hlow hR).2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul hCm hNm (by positivity) hBmax0.le) (by positivity))
    · calc ‖iteratedDeriv m pinM z‖
          ≤ C_band m * N ^ (m + 4) * P ^ (-(1 : ℝ) / 2) * R ^ (-(3 : ℝ) / 4 - (m : ℝ)) := (hhigh hR.le).2
        _ ≤ (Bmax * N ^ 6) * 1 * R ^ (-(3 * ((m : ℝ) + 1) / 4)) :=
            mul_le_mul (mul_le_mul (mul_le_mul hCm hNm (by positivity) hBmax0.le) hPinv (by positivity) (by positivity))
              hRpow (by positivity) (by positivity)
        _ = Bmax * N ^ 6 * R ^ (-(3 * ((m : ℝ) + 1) / 4)) := by ring
  -- Bound `‖iteratedDeriv j kM z‖ ≤ 1536 * Bmax * N ^ 6 * R^{-3(j+1)/4}` for `j ≤ 2`
  have hk_unif : ∀ j : ℕ, j ≤ 2 → ∀ z : ℂ, |z.re| ≤ b * a →
      ‖iteratedDeriv j kM z‖ ≤ 1536 * Bmax * N ^ 6 * (a + |z.im|) ^ (-(3 * ((j : ℝ) + 1) / 4)) := by
    intro j hj z hz
    set R := a + |z.im|
    have hR1 : 1 ≤ R := by unfold R; linarith [abs_nonneg z.im]
    have hR0 : 0 < R := by linarith
    rw [iteratedDeriv_smul_holo hV_open (hφ1_diff.mono inter_subset_right) hpin_diff j z (hV_sub z hz)]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ k ∈ Finset.range (j + 1),
        ‖(j.choose k : ℂ) • (iteratedDeriv k (fun w : ℂ => (ϖ : ℂ) / (w + (ϖ : ℂ))) z •
            iteratedDeriv (j - k) pinM z)‖ ≤
          512 * Bmax * N ^ 6 * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by
      intro k hk
      have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [norm_smul, norm_smul, Complex.norm_natCast]
      have h1 := (hfilt_bd k z hz).1
      have h2 := hpin_unif (j - k) (by omega) z hz
      have hc : (j.choose k : ℝ) ≤ 4 := by
        have : j.choose k ≤ 2 ^ j := Nat.choose_le_two_pow j k
        have : 2 ^ j ≤ 4 := by interval_cases j <;> norm_num
        exact_mod_cast (Nat.choose_le_two_pow j k).trans (by interval_cases j <;> norm_num)
      have hf4 : (k.factorial : ℝ) * (4 : ℝ) ^ (k + 1) ≤ 128 := by
        have hk2 : k ≤ 2 := by omega
        interval_cases k <;> norm_num
      have hRexp : R ^ (-(k : ℝ)) * R ^ (-(3 * (((j - k : ℕ) : ℝ) + 1) / 4)) ≤
          R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by
        rw [← Real.rpow_add hR0]
        refine Real.rpow_le_rpow_of_exponent_le hR1 ?_
        rw [Nat.cast_sub hkj]; have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith
      calc (j.choose k : ℝ) * (‖iteratedDeriv k (fun w : ℂ => (ϖ : ℂ) / (w + (ϖ : ℂ))) z‖ *
              ‖iteratedDeriv (j - k) pinM z‖)
          ≤ 4 * (((k.factorial : ℝ) * (4 : ℝ) ^ (k + 1) * R ^ (-(k : ℝ))) *
              (Bmax * N ^ 6 * R ^ (-(3 * (((j - k : ℕ) : ℝ) + 1) / 4)))) :=
            mul_le_mul hc (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) (by positivity) (by norm_num)
        _ = (4 * ((k.factorial : ℝ) * (4 : ℝ) ^ (k + 1))) * (Bmax * N ^ 6) *
              (R ^ (-(k : ℝ)) * R ^ (-(3 * (((j - k : ℕ) : ℝ) + 1) / 4))) := by ring
        _ ≤ (4 * 128) * (Bmax * N ^ 6) * R ^ (-(3 * ((j : ℝ) + 1) / 4)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf4 (by norm_num)) (by positivity))
              hRexp (by positivity) (by positivity)
        _ = 512 * Bmax * N ^ 6 * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hj3 : ((j + 1 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast Nat.succ_le_succ hj
    calc ((j + 1 : ℕ) : ℝ) * (512 * Bmax * N ^ 6 * R ^ (-(3 * ((j : ℝ) + 1) / 4)))
        ≤ 3 * (512 * Bmax * N ^ 6 * R ^ (-(3 * ((j : ℝ) + 1) / 4))) :=
          mul_le_mul_of_nonneg_right hj3 (by positivity)
      _ = 1536 * Bmax * N ^ 6 * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by ring
  -- Bound `‖iteratedDeriv j WM_X z‖ ≤ (2 + 1536 * Bmax) * N ^ 7 * P * R^{-3(j+1)/4}` for `j ≤ 2`
  have hWMX_unif : ∀ j : ℕ, j ≤ 2 → ∀ z : ℂ, |z.re| ≤ b * a →
      ‖iteratedDeriv j WM_X z‖ ≤ (2 + 1536 * Bmax) * N ^ 7 * P * (a + |z.im|) ^ (-(3 * ((j : ℝ) + 1) / 4)) := by
    intro j hj z hz
    set R := a + |z.im|
    have hR0 : 0 < R := by unfold R; linarith [abs_nonneg z.im]
    have hiter_sub : ∀ n : ℕ, ∀ w ∈ V,
        iteratedDeriv n WM_X w = iteratedDeriv n RQ w - Lx (iteratedDeriv n kM w) := by
      intro n
      induction n with
      | zero => intro w _; simp [iteratedDeriv_zero, WM_X, Lx]
      | succ n ih =>
        intro w hw
        rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ]
        have hev : iteratedDeriv n WM_X =ᶠ[𝓝 w] fun u => iteratedDeriv n RQ u - Lx (iteratedDeriv n kM u) := by
          filter_upwards [hV_open.mem_nhds hw] with u hu; exact ih u hu
        rw [hev.deriv_eq]
        have hRQ_n : DifferentiableOn ℂ (iteratedDeriv n RQ) V := by
          clear ih hev; induction n with
          | zero => simpa [iteratedDeriv_zero] using hRQ_diff
          | succ m ihm => simpa [iteratedDeriv_succ] using ihm.deriv hV_open
        have hk_n : DifferentiableOn ℂ (iteratedDeriv n kM) V := by
          clear ih hev hRQ_n; induction n with
          | zero => simpa [iteratedDeriv_zero] using hk_diff
          | succ m ihm => simpa [iteratedDeriv_succ] using ihm.deriv hV_open
        exact ((hRQ_n.differentiableAt (hV_open.mem_nhds hw)).hasDerivAt.sub
          (Lx.hasFDerivAt.comp_hasDerivAt w (hk_n.differentiableAt (hV_open.mem_nhds hw)).hasDerivAt)).deriv
    rw [hiter_sub j z (hV_sub z hz)]
    have hRQ_j : ‖iteratedDeriv j RQ z‖ ≤ 2 * N ^ 7 * P * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by
      rw [hiter_RQ j z (hU_sub z hz), norm_smul, norm_mul, norm_pow, norm_neg, norm_one,
        one_pow, one_mul, Complex.norm_natCast]
      have hpow : ‖RQ z ^ j * RQ z‖ ≤ (N * R ^ (-(3 : ℝ) / 4)) ^ (j + 1) := by
        rw [← pow_succ]
        exact opNorm_pow_le (RQ z) (hRQ_unif z hz) (j + 1)
      have hpow' : (N * R ^ (-(3 : ℝ) / 4)) ^ (j + 1) =
          N ^ (j + 1) * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by
        rw [mul_pow, ← Real.rpow_natCast (R ^ (-(3 : ℝ) / 4)) (j + 1), ← Real.rpow_mul hR0.le]
        congr 2; push_cast; ring
      have hfac2 : (j.factorial : ℝ) ≤ 2 := by interval_cases j <;> norm_num
      have hN1 : N ^ (j + 1) ≤ N ^ 7 := hN_pow (j + 1) (by omega)
      calc (j.factorial : ℝ) * ‖RQ z ^ j * RQ z‖
          ≤ 2 * (N ^ (j + 1) * R ^ (-(3 * ((j : ℝ) + 1) / 4))) :=
            mul_le_mul hfac2 (hpow.trans_eq hpow') (norm_nonneg _) (by norm_num)
        _ ≤ 2 * (N ^ 7 * P * R ^ (-(3 * ((j : ℝ) + 1) / 4))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hN1.trans (le_mul_of_one_le_right (by positivity) hP)) (by positivity))
              (by norm_num)
        _ = 2 * N ^ 7 * P * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by ring
    have hk_j : ‖Lx (iteratedDeriv j kM z)‖ ≤ 1536 * Bmax * N ^ 7 * P * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by
      refine (norm_smulRight_le' (iteratedDeriv j kM z) Fa_X).trans ?_
      calc ‖iteratedDeriv j kM z‖ * ‖Fa_X‖
          ≤ (1536 * Bmax * N ^ 6 * R ^ (-(3 * ((j : ℝ) + 1) / 4))) * (N * P) :=
            mul_le_mul (hk_unif j hj z hz) hFa_X (norm_nonneg _) (by positivity)
        _ = 1536 * Bmax * (N ^ 6 * N) * P * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by ring
        _ = 1536 * Bmax * N ^ 7 * P * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by rw [← pow_succ]
    exact (norm_sub_le _ _).trans (by linarith)
  -- Invert `WM_X` via `dyadic_three_quarter_inversion`
  obtain ⟨Cdyad, hCdyad, hdyad⟩ := dyadic_three_quarter_inversion
  obtain ⟨KW_X, hKWX_int, hKWX_F, -, hKWX_mom⟩ := hdyad ha hc hcb
    (D := (2 + 1536 * Bmax) * N ^ 7 * P) (by positivity) hV_open hV_sub hWMX_diff fun z hz => by
    refine ⟨?_, ?_, ?_⟩
    · have h0 := hWMX_unif 0 (by norm_num) z hz; rw [iteratedDeriv_zero] at h0
      convert h0 using 2; norm_num
    · have h1 := hWMX_unif 1 (by norm_num) z hz; rw [iteratedDeriv_one] at h1
      convert h1 using 2; norm_num
    · have h2 := hWMX_unif 2 (by norm_num) z hz; rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
      convert h2 using 2; norm_num
  -- Central field impulse `WX_cen(t) = 1_{t ≥ 0} ∑_i (e^{-at} φ_X i - k_i(t) Fa_X) ⊗ ψ_i`
  set WX_cen : ℝ → 𝒳 →L[ℂ] 𝒳 := fun t =>
    if 0 ≤ t then ∑ i : Fin 2,
      (ψ i).smulRight (((Real.exp (-(a * t)) : ℝ) : ℂ) • φ_X i - impulseK ϖ a (cc i) t • Fa_X)
    else 0
  have hWXcen_int : Integrable WX_cen volume := by
    have heq : WX_cen = fun t => ∑ i : Fin 2,
        ((if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) • (ψ i).smulRight (φ_X i) else 0) +
         (if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) •
            (-(((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ)) • (ψ i).smulRight Fa_X)) else 0) +
         (if 0 ≤ t then ((Real.exp (-(ϖ * t)) : ℝ) : ℂ) •
            (((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ)) • (ψ i).smulRight Fa_X) else 0)) := by
      funext t
      by_cases ht : 0 ≤ t
      · simp only [WX_cen, ht, ↓reduceIte]
        refine Finset.sum_congr rfl fun i _ => ?_
        ext u
        simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.smulRight_apply, impulseK,
          smul_sub, smul_neg, smul_smul]
        rw [sub_eq_add_neg, add_assoc, ← neg_smul, ← neg_smul, ← add_smul]
        congr 1 <;> (congr 1; push_cast; ring)
      · simp [WX_cen, ht]
    rw [heq]; simp only [Fin.sum_univ_two]
    exact (((integrable_indicator_exp_neg_smul ha0 _).add (integrable_indicator_exp_neg_smul ha0 _)).add
        (integrable_indicator_exp_neg_smul hϖ0 _)).add
      (((integrable_indicator_exp_neg_smul ha0 _).add (integrable_indicator_exp_neg_smul ha0 _)).add
        (integrable_indicator_exp_neg_smul hϖ0 _))
  have hWXcen_pt : ∀ t : ℝ, 0 ≤ t →
      ‖WX_cen t‖ ≤ (6 * N ^ 3) * (Real.exp (-(a * t)) + Real.exp (-(ϖ * t))) := by
    intro t ht
    simp only [WX_cen, ht, ↓reduceIte]
    have hϖ_sub : ϖ / (ϖ - a) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ i : Fin 2,
        ‖(ψ i).smulRight (((Real.exp (-(a * t)) : ℝ) : ℂ) • φ_X i - impulseK ϖ a (cc i) t • Fa_X)‖ ≤
          3 * N ^ 3 * (Real.exp (-(a * t)) + Real.exp (-(ϖ * t))) := by
      intro i
      refine (norm_smulRight_le' _ _).trans ?_
      have h1 : ‖((Real.exp (-(a * t)) : ℝ) : ℂ) • φ_X i - impulseK ϖ a (cc i) t • Fa_X‖ ≤
          N * Real.exp (-(a * t)) + 2 * N ^ 2 * (Real.exp (-(a * t)) + Real.exp (-(ϖ * t))) := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
          exact mul_le_mul_of_nonneg_right (hφ_X i) (Real.exp_pos _).le
        · rw [norm_smul]
          have hk : ‖impulseK ϖ a (cc i) t‖ ≤ (2 * N / P) * (Real.exp (-(a * t)) + Real.exp (-(ϖ * t))) := by
            unfold impulseK
            rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg hϖ0.le, Real.norm_of_nonneg (by linarith : 0 ≤ ϖ - a), Real.norm_eq_abs]
            have habs : |Real.exp (-(a * t)) - Real.exp (-(ϖ * t))| ≤ Real.exp (-(a * t)) + Real.exp (-(ϖ * t)) :=
              (abs_sub _ _).trans (by rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)])
            have hfac : ϖ * ‖cc i‖ / (ϖ - a) ≤ 2 * N / P := by
              calc ϖ * ‖cc i‖ / (ϖ - a) = (ϖ / (ϖ - a)) * ‖cc i‖ := by ring
                _ ≤ 2 * (N / P) := mul_le_mul hϖ_sub (hcc i) (norm_nonneg _) (by norm_num)
                _ = 2 * N / P := by ring
            exact mul_le_mul hfac habs (abs_nonneg _) (by positivity)
          calc ‖impulseK ϖ a (cc i) t‖ * ‖Fa_X‖
              ≤ ((2 * N / P) * (Real.exp (-(a * t)) + Real.exp (-(ϖ * t)))) * (N * P) :=
                mul_le_mul hk hFa_X (norm_nonneg _) (by positivity)
            _ = 2 * N ^ 2 * (Real.exp (-(a * t)) + Real.exp (-(ϖ * t))) := by field_simp
      have hN12 : N ≤ N ^ 2 := le_self_pow₀ hN (by norm_num)
      have h2 : N * Real.exp (-(a * t)) + 2 * N ^ 2 * (Real.exp (-(a * t)) + Real.exp (-(ϖ * t))) ≤
          3 * N ^ 2 * (Real.exp (-(a * t)) + Real.exp (-(ϖ * t))) := by
        have := mul_le_mul_of_nonneg_right hN12 (Real.exp_pos (-(a * t))).le
        have := mul_nonneg (by positivity : 0 ≤ N ^ 2) (Real.exp_pos (-(ϖ * t))).le
        linarith
      calc ‖ψ i‖ * ‖((Real.exp (-(a * t)) : ℝ) : ℂ) • φ_X i - impulseK ϖ a (cc i) t • Fa_X‖
          ≤ N * (3 * N ^ 2 * (Real.exp (-(a * t)) + Real.exp (-(ϖ * t)))) :=
            mul_le_mul (hψ i) (h1.trans h2) (norm_nonneg _) (by linarith)
        _ = 3 * N ^ 3 * (Real.exp (-(a * t)) + Real.exp (-(ϖ * t))) := by ring
    exact (Finset.sum_le_sum fun i _ => hterm i).trans (le_of_eq (by simp; ring))
  -- Assemble product kernels `K_prod` and `K_prod_full`
  set K_prod : ℝ → 𝒳 →L[ℂ] (𝒳 × (Y₀ × (ℂ × ℂ))) := fun t => (KW_X t).prod (K_ord t)
  set K_prod_full : ℝ → 𝒳 →L[ℂ] (𝒳 × (Y₀ × (ℂ × ℂ))) := fun t => (KW_X t + WX_cen t).prod (K_ord_full t)
  set iL : (𝒳 →L[ℂ] 𝒳) →L[ℂ] (𝒳 →L[ℂ] (𝒳 × (Y₀ × (ℂ × ℂ)))) :=
    ContinuousLinearMap.compL ℂ 𝒳 𝒳 (𝒳 × (Y₀ × (ℂ × ℂ))) (ContinuousLinearMap.inl ℂ 𝒳 (Y₀ × (ℂ × ℂ)))
  set iR : (𝒳 →L[ℂ] (Y₀ × (ℂ × ℂ))) →L[ℂ] (𝒳 →L[ℂ] (𝒳 × (Y₀ × (ℂ × ℂ)))) :=
    ContinuousLinearMap.compL ℂ 𝒳 (Y₀ × (ℂ × ℂ)) (𝒳 × (Y₀ × (ℂ × ℂ)))
      (ContinuousLinearMap.inr ℂ 𝒳 (Y₀ × (ℂ × ℂ)))
  have hKp_dec : ∀ t, K_prod t = iL (KW_X t) + iR (K_ord t) := fun t => by
    ext x <;> simp [K_prod, iL, iR]
  have hKpf_dec : ∀ t, K_prod_full t = iL (KW_X t + WX_cen t) + iR (K_ord_full t) := fun t => by
    ext x <;> simp [K_prod_full, iL, iR]
  have hKp_int : Integrable K_prod volume := by
    rw [show K_prod = fun t => iL (KW_X t) + iR (K_ord t) from funext hKp_dec]
    exact (iL.integrable_comp hKWX_int).add (iR.integrable_comp hKord_int)
  have hKpf_int : Integrable K_prod_full volume := by
    rw [show K_prod_full = fun t => iL (KW_X t + WX_cen t) + iR (K_ord_full t) from funext hKpf_dec]
    exact (iL.integrable_comp (hKWX_int.add hWXcen_int)).add (iR.integrable_comp hKord_full_int)
  set C_mom : ℕ → ℝ := fun q =>
    Cdyad * (2 + 1536 * Bmax) * (q.factorial : ℝ) / (b - c) ^ q +
    12 * (q.factorial : ℝ) / (1 - c) ^ (q + 1)
  have hCmom_pos : ∀ q, 0 < C_mom q := fun q => by
    unfold C_mom
    have h1 : 0 < Cdyad * (2 + 1536 * Bmax) * (q.factorial : ℝ) / (b - c) ^ q := by
      have : 0 < b - c := by linarith
      have : (0 : ℝ) < q.factorial := by exact_mod_cast Nat.factorial_pos q
      positivity
    have h2 : 0 ≤ 12 * (q.factorial : ℝ) / (1 - c) ^ (q + 1) := by
      have : 0 < 1 - c := by linarith
      positivity
    linarith
  refine ⟨K_prod, K_prod_full, C_mom, hCmom_pos, hKp_int, hKpf_int, ?_, ?_, ?_⟩
  · -- Fourier of `K_prod`
    intro ω
    have h1 : (fun t : ℝ => Complex.exp (-(ω * t * I)) • K_prod t) =
        fun t : ℝ => iL (Complex.exp (-(ω * t * I)) • KW_X t) + iR (Complex.exp (-(ω * t * I)) • K_ord t) := by
      funext t; rw [hKp_dec t, smul_add, map_smul, map_smul]
    rw [h1, integral_add (iL.integrable_comp (integrable_fourier_mod ω hKWX_int))
        (iR.integrable_comp (integrable_fourier_mod ω hKord_int)),
      iL.integral_comp_comm (integrable_fourier_mod ω hKWX_int),
      iR.integral_comp_comm (integrable_fourier_mod ω hKord_int),
      hKWX_F ω, (hKord_F ω).1]
    ext x
    · simp [iL, iR, WM_X, kM, pinM]
    · simp [iL, iR, WM_Y, kM, pinM]
    · simp [iL, iR, kM, pinM]
    · simp [iL, iR, vM, pinM]
  · -- Fourier of `K_prod_full`
    intro ω
    have hne_a : (ω : ℂ) * I + (a : ℂ) ≠ 0 := fun h0 => by
      have := congrArg Complex.re h0; simp at this; linarith
    have hne_ϖ : (ω : ℂ) * I + (ϖ : ℂ) ≠ 0 := fun h0 => by
      have := congrArg Complex.re h0; simp at this; linarith
    have hne_sub : (ϖ : ℂ) - (a : ℂ) ≠ 0 := by exact_mod_cast hne
    have hFWXc : ∫ t : ℝ, Complex.exp (-(ω * t * I)) • WX_cen t =
        ∑ i : Fin 2, (((1 / ((ω : ℂ) * I + (a : ℂ))) • (ψ i).smulRight (φ_X i)) -
          ((((ϖ : ℂ) / ((ω : ℂ) * I + (ϖ : ℂ))) * cc i / ((ω : ℂ) * I + (a : ℂ))) • (ψ i).smulRight Fa_X)) := by
      have hWc_eq : (fun t : ℝ => Complex.exp (-(ω * t * I)) • WX_cen t) =
          fun t : ℝ => ∑ i : Fin 2,
            ((Complex.exp (-(ω * t * I)) •
              (if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) • (ψ i).smulRight (φ_X i) else 0) +
             Complex.exp (-(ω * t * I)) •
              (if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) •
                (-(((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ)) • (ψ i).smulRight Fa_X)) else 0)) +
             Complex.exp (-(ω * t * I)) •
              (if 0 ≤ t then ((Real.exp (-(ϖ * t)) : ℝ) : ℂ) •
                (((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ)) • (ψ i).smulRight Fa_X) else 0)) := by
        funext t
        by_cases ht : 0 ≤ t
        · simp only [WX_cen, ht, ↓reduceIte, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ext u
          simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.smulRight_apply, impulseK,
            smul_sub, smul_neg, smul_smul]
          rw [sub_eq_add_neg, add_assoc, ← neg_smul, ← neg_smul, ← add_smul]
          congr 1 <;> (congr 1; push_cast; ring)
        · ext u; simp [WX_cen, ht]
      rw [hWc_eq]; simp only [Fin.sum_univ_two]
      have hWi : ∀ i : Fin 2, Integrable (fun t : ℝ =>
          (Complex.exp (-(ω * t * I)) •
            (if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) • (ψ i).smulRight (φ_X i) else 0) +
           Complex.exp (-(ω * t * I)) •
            (if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) •
              (-(((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ)) • (ψ i).smulRight Fa_X)) else 0)) +
           Complex.exp (-(ω * t * I)) •
            (if 0 ≤ t then ((Real.exp (-(ϖ * t)) : ℝ) : ℂ) •
              (((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ)) • (ψ i).smulRight Fa_X) else 0)) volume := fun i =>
        ((integrable_fourier_mod ω (integrable_indicator_exp_neg_smul ha0 _)).add
          (integrable_fourier_mod ω (integrable_indicator_exp_neg_smul ha0 _))).add
          (integrable_fourier_mod ω (integrable_indicator_exp_neg_smul hϖ0 _))
      have hWterm : ∀ i : Fin 2,
          ∫ t : ℝ, ((Complex.exp (-(ω * t * I)) •
              (if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) • (ψ i).smulRight (φ_X i) else 0) +
             Complex.exp (-(ω * t * I)) •
              (if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) •
                (-(((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ)) • (ψ i).smulRight Fa_X)) else 0)) +
             Complex.exp (-(ω * t * I)) •
              (if 0 ≤ t then ((Real.exp (-(ϖ * t)) : ℝ) : ℂ) •
                (((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ)) • (ψ i).smulRight Fa_X) else 0)) =
          (1 / ((ω : ℂ) * I + (a : ℂ))) • (ψ i).smulRight (φ_X i) -
            (((ϖ : ℂ) / ((ω : ℂ) * I + (ϖ : ℂ))) * cc i / ((ω : ℂ) * I + (a : ℂ))) •
              (ψ i).smulRight Fa_X := fun i => by
        have hWa : Integrable (fun t : ℝ =>
            Complex.exp (-(ω * t * I)) •
              (if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) • (ψ i).smulRight (φ_X i) else 0) +
            Complex.exp (-(ω * t * I)) •
              (if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) •
                (-(((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ)) • (ψ i).smulRight Fa_X)) else 0)) volume :=
          (integrable_fourier_mod ω (integrable_indicator_exp_neg_smul ha0 _)).add
            (integrable_fourier_mod ω (integrable_indicator_exp_neg_smul ha0 _))
        rw [integral_add hWa (integrable_fourier_mod ω (integrable_indicator_exp_neg_smul hϖ0 _)),
          integral_add (integrable_fourier_mod ω (integrable_indicator_exp_neg_smul ha0 _))
            (integrable_fourier_mod ω (integrable_indicator_exp_neg_smul ha0 _)),
          fourier_indicator_exp_neg_smul ha0 ω _, fourier_indicator_exp_neg_smul ha0 ω _,
          fourier_indicator_exp_neg_smul hϖ0 ω _, add_assoc, smul_neg, smul_smul, smul_smul,
          ← neg_smul, ← add_smul]
        rw [show (-(1 / ((ω : ℂ) * I + (a : ℂ)) * ((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ))) +
              1 / ((ω : ℂ) * I + (ϖ : ℂ)) * ((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ))) =
            -(((ϖ : ℂ) / ((ω : ℂ) * I + (ϖ : ℂ))) * cc i / ((ω : ℂ) * I + (a : ℂ))) by
          push_cast; field_simp [hne_a, hne_ϖ, hne_sub]; ring]
        rw [neg_smul, ← sub_eq_add_neg]
      rw [integral_add (hWi 0) (hWi 1), hWterm 0, hWterm 1]
    have h1 : (fun t : ℝ => Complex.exp (-(ω * t * I)) • K_prod_full t) =
        fun t : ℝ => iL (Complex.exp (-(ω * t * I)) • KW_X t + Complex.exp (-(ω * t * I)) • WX_cen t) +
          iR (Complex.exp (-(ω * t * I)) • K_ord_full t) := by
      funext t; rw [hKpf_dec t, smul_add, ← map_smul, ← map_smul, smul_add]
    have hWX_sum_int : Integrable (fun t : ℝ => Complex.exp (-(ω * t * I)) • KW_X t +
        Complex.exp (-(ω * t * I)) • WX_cen t) volume :=
      (integrable_fourier_mod ω hKWX_int).add (integrable_fourier_mod ω hWXcen_int)
    rw [h1, integral_add (iL.integrable_comp hWX_sum_int)
        (iR.integrable_comp (integrable_fourier_mod ω hKord_full_int)),
      iL.integral_comp_comm hWX_sum_int,
      integral_add (integrable_fourier_mod ω hKWX_int) (integrable_fourier_mod ω hWXcen_int),
      iR.integral_comp_comm (integrable_fourier_mod ω hKord_full_int),
      hKWX_F ω, hFWXc, (hKord_full_F ω).1]
    ext x
    · simp [iL, iR, Fin.sum_univ_two, WM_X, kM, pinM]; abel
    · simp [iL, iR, Fin.sum_univ_two, WM_Y, kM, pinM]
    · simp [iL, iR, Fin.sum_univ_two, kM, pinM]
    · simp [iL, iR, Fin.sum_univ_two, vM, pinM]
  · -- Moment bounds for `KW`, `KW_full`, and their `ιG`, `Cr` compositions
    intro q
    have h1c : 0 < 1 - c := by linarith
    have hKW_eq : ∀ t : ℝ, (ContinuousLinearMap.fst ℂ 𝒳 (Y₀ × (ℂ × ℂ))).comp (K_prod t) = KW_X t :=
      fun t => by ext x; rfl
    have hKWf_eq : ∀ t : ℝ, (ContinuousLinearMap.fst ℂ 𝒳 (Y₀ × (ℂ × ℂ))).comp (K_prod_full t) =
        KW_X t + WX_cen t := fun t => by ext x; rfl
    simp only [hKW_eq, hKWf_eq]
    have hκs : 0 < (1 - c) * a := mul_pos (by linarith) ha0
    have hκf : 0 < ϖ - c * a := by linarith
    set DomCX : ℝ → ℝ := (Ici (0 : ℝ)).indicator (fun t : ℝ =>
      (6 * N ^ 3) * (t ^ q * Real.exp (-((1 - c) * a * t))) +
      (6 * N ^ 3) * (t ^ q * Real.exp (-((ϖ - c * a) * t))))
    have hDomCX_int : Integrable DomCX volume := by
      rw [integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
      exact ((integrableOn_pow_mul_exp_neg_Ioi hκs q).const_mul _).add
        ((integrableOn_pow_mul_exp_neg_Ioi hκf q).const_mul _)
    have hWXcen_q : Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖WX_cen t‖) volume := by
      refine hDomCX_int.mono' (((by fun_prop : Continuous fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|)).aestronglyMeasurable).mul
          hWXcen_int.aestronglyMeasurable.norm) ?_
      filter_upwards with t
      rw [Real.norm_of_nonneg (by positivity)]
      by_cases ht0 : 0 ≤ t
      · simp only [DomCX, Set.indicator_of_mem (mem_Ici.mpr ht0), abs_of_nonneg ht0]
        have he1 : Real.exp (c * a * t) * Real.exp (-(a * t)) = Real.exp (-((1 - c) * a * t)) := by
          rw [← Real.exp_add]; congr 1; ring
        have he2 : Real.exp (c * a * t) * Real.exp (-(ϖ * t)) = Real.exp (-((ϖ - c * a) * t)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc t ^ q * Real.exp (c * a * t) * ‖WX_cen t‖
            ≤ t ^ q * Real.exp (c * a * t) * ((6 * N ^ 3) * (Real.exp (-(a * t)) + Real.exp (-(ϖ * t)))) :=
              mul_le_mul_of_nonneg_left (hWXcen_pt t ht0) (by positivity)
          _ = (6 * N ^ 3) * (t ^ q * (Real.exp (c * a * t) * Real.exp (-(a * t)))) +
              (6 * N ^ 3) * (t ^ q * (Real.exp (c * a * t) * Real.exp (-(ϖ * t)))) := by ring
          _ = _ := by rw [he1, he2]
      · simp [DomCX, WX_cen, ht0]
    have hKWXf_q : Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖KW_X t + WX_cen t‖) volume := by
      refine ((hKWX_mom q).1.add hWXcen_q).mono' ?_ ?_
      · exact ((by fun_prop : Continuous fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|)).aestronglyMeasurable).mul
          (hKWX_int.add hWXcen_int).aestronglyMeasurable.norm
      · filter_upwards with t
        rw [Real.norm_of_nonneg (by positivity)]
        simp only [Pi.add_apply]
        have := mul_le_mul_of_nonneg_left (norm_add_le (KW_X t) (WX_cen t))
          (by positivity : 0 ≤ |t| ^ q * Real.exp (c * a * |t|))
        linarith
    have hDomCX_le : ∫ t : ℝ, DomCX t ≤ (12 * (q.factorial : ℝ) / (1 - c) ^ (q + 1)) * (N ^ 7 * P / a ^ q) := by
      unfold DomCX
      rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
        integral_add ((integrableOn_pow_mul_exp_neg_Ioi hκs q).const_mul _)
          ((integrableOn_pow_mul_exp_neg_Ioi hκf q).const_mul _),
        integral_const_mul, integral_const_mul, gamma_moment hκs q, gamma_moment hκf q]
      have ha_pow : a ^ q ≤ a ^ (q + 1) := by rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) ha
      have hden1 : (1 - c) ^ (q + 1) * a ^ q ≤ ((1 - c) * a) ^ (q + 1) := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left ha_pow (by positivity)
      have hden2 : ((1 - c) * a) ^ (q + 1) ≤ (ϖ - c * a) ^ (q + 1) :=
        pow_le_pow_left₀ hκs.le (by linarith) (q + 1)
      have hN3_P : N ^ 3 ≤ N ^ 7 * P :=
        (hN_pow 3 (by norm_num)).trans (le_mul_of_one_le_right (by positivity) hP)
      calc 6 * N ^ 3 * ((q.factorial : ℝ) / ((1 - c) * a) ^ (q + 1)) +
            6 * N ^ 3 * ((q.factorial : ℝ) / (ϖ - c * a) ^ (q + 1))
          ≤ 6 * N ^ 3 * ((q.factorial : ℝ) / ((1 - c) ^ (q + 1) * a ^ q)) +
            6 * N ^ 3 * ((q.factorial : ℝ) / ((1 - c) ^ (q + 1) * a ^ q)) :=
            add_le_add (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) hden1) (by positivity))
              (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) (hden1.trans hden2)) (by positivity))
        _ = (12 * (q.factorial : ℝ) / (1 - c) ^ (q + 1)) * (N ^ 3 / a ^ q) := by field_simp; ring
        _ ≤ (12 * (q.factorial : ℝ) / (1 - c) ^ (q + 1)) * (N ^ 7 * P / a ^ q) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hN3_P (by positivity)) (by positivity)
    have hKWX_bd : ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖KW_X t‖ ≤
        C_mom q * N ^ 7 * P / a ^ q := by
      calc ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖KW_X t‖
          ≤ Cdyad * (q.factorial : ℝ) / ((b - c) * a) ^ q * ((2 + 1536 * Bmax) * N ^ 7 * P) := (hKWX_mom q).2
        _ = (Cdyad * (2 + 1536 * Bmax) * (q.factorial : ℝ) / (b - c) ^ q) * (N ^ 7 * P / a ^ q) := by
            rw [mul_pow]; ring
        _ ≤ C_mom q * (N ^ 7 * P / a ^ q) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            unfold C_mom; have : 0 < 1 - c := by linarith
            linarith [show 0 ≤ 12 * (q.factorial : ℝ) / (1 - c) ^ (q + 1) by positivity]
        _ = C_mom q * N ^ 7 * P / a ^ q := by ring
    have hKWXf_bd : ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖KW_X t + WX_cen t‖ ≤
        C_mom q * N ^ 7 * P / a ^ q := by
      have hcen_le : ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖WX_cen t‖ ≤ ∫ t : ℝ, DomCX t :=
        integral_mono hWXcen_q hDomCX_int fun t => by
          by_cases ht0 : 0 ≤ t
          · simp only [DomCX, Set.indicator_of_mem (mem_Ici.mpr ht0), abs_of_nonneg ht0]
            have he1 : Real.exp (c * a * t) * Real.exp (-(a * t)) = Real.exp (-((1 - c) * a * t)) := by
              rw [← Real.exp_add]; congr 1; ring
            have he2 : Real.exp (c * a * t) * Real.exp (-(ϖ * t)) = Real.exp (-((ϖ - c * a) * t)) := by
              rw [← Real.exp_add]; congr 1; ring
            calc t ^ q * Real.exp (c * a * t) * ‖WX_cen t‖
                ≤ t ^ q * Real.exp (c * a * t) * ((6 * N ^ 3) * (Real.exp (-(a * t)) + Real.exp (-(ϖ * t)))) :=
                  mul_le_mul_of_nonneg_left (hWXcen_pt t ht0) (by positivity)
              _ = (6 * N ^ 3) * (t ^ q * Real.exp (-((1 - c) * a * t))) +
                  (6 * N ^ 3) * (t ^ q * Real.exp (-((ϖ - c * a) * t))) := by rw [← he1, ← he2]; ring
          · simp [DomCX, WX_cen, ht0]
      calc ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖KW_X t + WX_cen t‖
          ≤ ∫ t : ℝ, (|t| ^ q * Real.exp (c * a * |t|) * ‖KW_X t‖ +
              |t| ^ q * Real.exp (c * a * |t|) * ‖WX_cen t‖) :=
            integral_mono hKWXf_q ((hKWX_mom q).1.add hWXcen_q) fun t => by
              have := mul_le_mul_of_nonneg_left (norm_add_le (KW_X t) (WX_cen t))
                (by positivity : 0 ≤ |t| ^ q * Real.exp (c * a * |t|))
              linarith
        _ = (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖KW_X t‖) +
            (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖WX_cen t‖) :=
            integral_add (hKWX_mom q).1 hWXcen_q
        _ ≤ (Cdyad * (2 + 1536 * Bmax) * (q.factorial : ℝ) / (b - c) ^ q) * (N ^ 7 * P / a ^ q) +
            (12 * (q.factorial : ℝ) / (1 - c) ^ (q + 1)) * (N ^ 7 * P / a ^ q) := by
            have h1 : ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖KW_X t‖ ≤
                (Cdyad * (2 + 1536 * Bmax) * (q.factorial : ℝ) / (b - c) ^ q) * (N ^ 7 * P / a ^ q) := by
              calc ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖KW_X t‖
                  ≤ Cdyad * (q.factorial : ℝ) / ((b - c) * a) ^ q * ((2 + 1536 * Bmax) * N ^ 7 * P) := (hKWX_mom q).2
                _ = (Cdyad * (2 + 1536 * Bmax) * (q.factorial : ℝ) / (b - c) ^ q) * (N ^ 7 * P / a ^ q) := by
                    rw [mul_pow]; ring
            exact add_le_add h1 (hcen_le.trans hDomCX_le)
        _ = C_mom q * N ^ 7 * P / a ^ q := by unfold C_mom; ring
    have hP_sqrt : P * P ^ (-(1 : ℝ) / 2) = √P := by
      calc P * P ^ (-(1 : ℝ) / 2) = P ^ (1 : ℝ) * P ^ (-(1 : ℝ) / 2) := by rw [Real.rpow_one]
        _ = √P := by rw [← Real.rpow_add hP0, Real.sqrt_eq_rpow]; congr 1; norm_num
    obtain ⟨hiG1, hG1⟩ := comp_moment_bound ιG hKWX_int.aestronglyMeasurable (hKWX_mom q).1 hKWX_bd hιG
    obtain ⟨hiG2, hG2⟩ := comp_moment_bound ιG (hKWX_int.add hWXcen_int).aestronglyMeasurable hKWXf_q hKWXf_bd hιG
    obtain ⟨hiC1, hC1⟩ := comp_moment_bound Cr hKWX_int.aestronglyMeasurable (hKWX_mom q).1 hKWX_bd hCr
    obtain ⟨hiC2, hC2⟩ := comp_moment_bound Cr (hKWX_int.add hWXcen_int).aestronglyMeasurable hKWXf_q hKWXf_bd hCr
    refine ⟨(hKWX_mom q).1, hKWXf_q, hiG1, hiG2, hiC1, hiC2, hKWX_bd, hKWXf_bd, ?_, ?_, ?_, ?_⟩
    · exact hG1.trans (le_of_eq (by rw [← hP_sqrt]; ring))
    · exact hG2.trans (le_of_eq (by rw [← hP_sqrt]; ring))
    · exact hC1.trans (le_of_eq (by ring))
    · exact hC2.trans (le_of_eq (by ring))

end OrdinaryKernelField

/-! ### Part 6: Theorem `ambientkernelv4:theorem` -/

section AmbientKernelTheorem

/-- Top-level universe-polymorphic helpers for the central impulse kernels in
`ambientkernelv4_theorem` (applied to both `𝒢` and `X`). -/
private lemma ambWcen_int
    {𝒳 Z : Type*} [NormedAddCommGroup 𝒳] [NormedSpace ℂ 𝒳]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {a ϖ : ℝ} (ha0 : 0 < a) (hϖ0 : 0 < ϖ)
    (Fa : 𝒳) (φ : Fin 2 → 𝒳) (cc : Fin 2 → ℂ) (ρ : Fin 2 → Z →L[ℂ] ℂ) :
    Integrable (fun t : ℝ =>
      if 0 ≤ t then ∑ i : Fin 2,
        (ρ i).smulRight (((Real.exp (-(a * t)) : ℝ) : ℂ) • φ i - impulseK ϖ a (cc i) t • Fa)
      else 0) volume := by
  have heq : (fun t : ℝ =>
      if 0 ≤ t then ∑ i : Fin 2,
        (ρ i).smulRight (((Real.exp (-(a * t)) : ℝ) : ℂ) • φ i - impulseK ϖ a (cc i) t • Fa)
      else 0) =
      fun t => ∑ i : Fin 2,
        ((if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) • (ρ i).smulRight (φ i) else 0) +
         (if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) •
            (-(((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ)) • (ρ i).smulRight Fa)) else 0) +
         (if 0 ≤ t then ((Real.exp (-(ϖ * t)) : ℝ) : ℂ) •
            (((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ)) • (ρ i).smulRight Fa) else 0)) := by
    funext t
    by_cases ht : 0 ≤ t
    · simp only [ht, ↓reduceIte]
      refine Finset.sum_congr rfl fun i _ => ?_
      ext u
      simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.smulRight_apply, impulseK,
        smul_sub, smul_neg, smul_smul]
      rw [sub_eq_add_neg, add_assoc, ← neg_smul, ← neg_smul, ← add_smul]
      congr 1 <;> (congr 1; push_cast; ring)
    · simp [ht]
  rw [heq]; simp only [Fin.sum_univ_two]
  exact (((integrable_indicator_exp_neg_smul ha0 _).add (integrable_indicator_exp_neg_smul ha0 _)).add
      (integrable_indicator_exp_neg_smul hϖ0 _)).add
    (((integrable_indicator_exp_neg_smul ha0 _).add (integrable_indicator_exp_neg_smul ha0 _)).add
      (integrable_indicator_exp_neg_smul hϖ0 _))

private lemma ambWcen_fourier
    {𝒳 Z : Type*} [NormedAddCommGroup 𝒳] [NormedSpace ℂ 𝒳] [CompleteSpace 𝒳]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {a ϖ : ℝ} (ha0 : 0 < a) (hϖ0 : 0 < ϖ) (hne : ϖ - a ≠ 0)
    (Fa : 𝒳) (φ : Fin 2 → 𝒳) (cc : Fin 2 → ℂ) (ρ : Fin 2 → Z →L[ℂ] ℂ) (ω : ℝ) :
    ∫ t : ℝ, Complex.exp (-(ω * t * I)) •
      (if 0 ≤ t then ∑ i : Fin 2,
        (ρ i).smulRight (((Real.exp (-(a * t)) : ℝ) : ℂ) • φ i - impulseK ϖ a (cc i) t • Fa)
      else 0) =
    ∑ i : Fin 2, (((1 / ((ω : ℂ) * I + (a : ℂ))) • (ρ i).smulRight (φ i)) -
      ((((ϖ : ℂ) / ((ω : ℂ) * I + (ϖ : ℂ))) * cc i / ((ω : ℂ) * I + (a : ℂ))) • (ρ i).smulRight Fa)) := by
  have hne_a : (ω : ℂ) * I + (a : ℂ) ≠ 0 := fun h0 => by
    have := congrArg Complex.re h0; simp at this; linarith
  have hne_ϖ : (ω : ℂ) * I + (ϖ : ℂ) ≠ 0 := fun h0 => by
    have := congrArg Complex.re h0; simp at this; linarith
  have hne_sub : (ϖ : ℂ) - (a : ℂ) ≠ 0 := by exact_mod_cast hne
  have hWc_eq : (fun t : ℝ => Complex.exp (-(ω * t * I)) •
      (if 0 ≤ t then ∑ i : Fin 2,
        (ρ i).smulRight (((Real.exp (-(a * t)) : ℝ) : ℂ) • φ i - impulseK ϖ a (cc i) t • Fa)
      else 0)) =
      fun t : ℝ => ∑ i : Fin 2,
        ((Complex.exp (-(ω * t * I)) •
          (if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) • (ρ i).smulRight (φ i) else 0) +
         Complex.exp (-(ω * t * I)) •
          (if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) •
            (-(((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ)) • (ρ i).smulRight Fa)) else 0)) +
         Complex.exp (-(ω * t * I)) •
          (if 0 ≤ t then ((Real.exp (-(ϖ * t)) : ℝ) : ℂ) •
            (((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ)) • (ρ i).smulRight Fa) else 0)) := by
    funext t
    by_cases ht : 0 ≤ t
    · simp only [ht, ↓reduceIte, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ext u
      simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.smulRight_apply, impulseK,
        smul_sub, smul_neg, smul_smul]
      rw [sub_eq_add_neg, add_assoc, ← neg_smul, ← neg_smul, ← add_smul]
      congr 1 <;> (congr 1; push_cast; ring)
    · ext u; simp [ht]
  rw [hWc_eq]; simp only [Fin.sum_univ_two]
  have hWi : ∀ i : Fin 2, Integrable (fun t : ℝ =>
      (Complex.exp (-(ω * t * I)) •
        (if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) • (ρ i).smulRight (φ i) else 0) +
       Complex.exp (-(ω * t * I)) •
        (if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) •
          (-(((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ)) • (ρ i).smulRight Fa)) else 0)) +
       Complex.exp (-(ω * t * I)) •
        (if 0 ≤ t then ((Real.exp (-(ϖ * t)) : ℝ) : ℂ) •
          (((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ)) • (ρ i).smulRight Fa) else 0)) volume := fun i =>
    ((integrable_fourier_mod ω (integrable_indicator_exp_neg_smul ha0 _)).add
      (integrable_fourier_mod ω (integrable_indicator_exp_neg_smul ha0 _))).add
      (integrable_fourier_mod ω (integrable_indicator_exp_neg_smul hϖ0 _))
  have hWterm : ∀ i : Fin 2,
      ∫ t : ℝ, ((Complex.exp (-(ω * t * I)) •
          (if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) • (ρ i).smulRight (φ i) else 0) +
         Complex.exp (-(ω * t * I)) •
          (if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) •
            (-(((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ)) • (ρ i).smulRight Fa)) else 0)) +
         Complex.exp (-(ω * t * I)) •
          (if 0 ≤ t then ((Real.exp (-(ϖ * t)) : ℝ) : ℂ) •
            (((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ)) • (ρ i).smulRight Fa) else 0)) =
      (1 / ((ω : ℂ) * I + (a : ℂ))) • (ρ i).smulRight (φ i) -
        (((ϖ : ℂ) / ((ω : ℂ) * I + (ϖ : ℂ))) * cc i / ((ω : ℂ) * I + (a : ℂ))) •
          (ρ i).smulRight Fa := fun i => by
    have hWa : Integrable (fun t : ℝ =>
        Complex.exp (-(ω * t * I)) •
          (if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) • (ρ i).smulRight (φ i) else 0) +
        Complex.exp (-(ω * t * I)) •
          (if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) •
            (-(((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ)) • (ρ i).smulRight Fa)) else 0)) volume :=
      (integrable_fourier_mod ω (integrable_indicator_exp_neg_smul ha0 _)).add
        (integrable_fourier_mod ω (integrable_indicator_exp_neg_smul ha0 _))
    rw [integral_add hWa (integrable_fourier_mod ω (integrable_indicator_exp_neg_smul hϖ0 _)),
      integral_add (integrable_fourier_mod ω (integrable_indicator_exp_neg_smul ha0 _))
        (integrable_fourier_mod ω (integrable_indicator_exp_neg_smul ha0 _)),
      fourier_indicator_exp_neg_smul ha0 ω _, fourier_indicator_exp_neg_smul ha0 ω _,
      fourier_indicator_exp_neg_smul hϖ0 ω _, add_assoc, smul_neg, smul_smul, smul_smul,
      ← neg_smul, ← add_smul]
    rw [show (-(1 / ((ω : ℂ) * I + (a : ℂ)) * ((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ))) +
          1 / ((ω : ℂ) * I + (ϖ : ℂ)) * ((ϖ : ℂ) * cc i / ((ϖ - a : ℝ) : ℂ))) =
        -(((ϖ : ℂ) / ((ω : ℂ) * I + (ϖ : ℂ))) * cc i / ((ω : ℂ) * I + (a : ℂ))) by
      push_cast; field_simp [hne_a, hne_ϖ, hne_sub]; ring]
    rw [neg_smul, ← sub_eq_add_neg]
  rw [integral_add (hWi 0) (hWi 1), hWterm 0, hWterm 1]

private lemma ambCen_raw_mom
    {𝒳 Z : Type*} [NormedAddCommGroup 𝒳] [NormedSpace ℂ 𝒳]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {a c N M_row : ℝ} (ha : 1 ≤ a) (hc : 0 < c) (hc1 : c < 1)
    (hN : 1 ≤ N) (hMr : 0 ≤ M_row)
    (φ : Fin 2 → 𝒳) (hφ : ∀ i, ‖φ i‖ ≤ N)
    (ρ : Fin 2 → Z →L[ℂ] ℂ) (hρ : ∀ i, ‖ρ i‖ ≤ M_row) (q : ℕ) :
    let f : ℝ → Z →L[ℂ] 𝒳 := fun t =>
      if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) • ∑ i : Fin 2, (ρ i).smulRight (φ i) else 0
    Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖f t‖) volume ∧
    ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖f t‖ ≤
      (2 * M_row * N) * (q.factorial : ℝ) / ((1 - c) ^ (q + 1) * a ^ q) := by
  have ha0 : 0 < a := by linarith
  have hκs : 0 < (1 - c) * a := mul_pos (by linarith) ha0
  have ha_pow : a ^ q ≤ a ^ (q + 1) := by rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) ha
  have hden1 : (1 - c) ^ (q + 1) * a ^ q ≤ ((1 - c) * a) ^ (q + 1) := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left ha_pow (by positivity)
  have hdi : Integrable ((Ici (0 : ℝ)).indicator (fun t =>
      (2 * M_row * N) * (t ^ q * Real.exp (-((1 - c) * a * t))))) volume := by
    rw [integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_pow_mul_exp_neg_Ioi hκs q).const_mul _
  have hdl : ∫ t : ℝ, (Ici (0 : ℝ)).indicator (fun t =>
      (2 * M_row * N) * (t ^ q * Real.exp (-((1 - c) * a * t)))) t ≤
      (2 * M_row * N) * (q.factorial : ℝ) / ((1 - c) ^ (q + 1) * a ^ q) := by
    rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
      integral_const_mul, gamma_moment hκs q]
    have h1 := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity : 0 ≤ (q.factorial : ℝ)) (by positivity) hden1)
      (by positivity : 0 ≤ 2 * M_row * N)
    simpa [mul_div_assoc] using h1
  have hsum_bd : ‖∑ i : Fin 2, (ρ i).smulRight (φ i)‖ ≤ 2 * M_row * N := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i : Fin 2, ‖(ρ i).smulRight (φ i)‖
        ≤ ∑ _i : Fin 2, M_row * N := Finset.sum_le_sum fun i _ =>
          (norm_smulRight_le' _ _).trans (mul_le_mul (hρ i) (hφ i) (norm_nonneg _) hMr)
      _ = 2 * M_row * N := by simp; ring
  have hpt : ∀ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) *
        ‖if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) • ∑ i : Fin 2, (ρ i).smulRight (φ i) else 0‖ ≤
      (Ici (0 : ℝ)).indicator (fun t =>
        (2 * M_row * N) * (t ^ q * Real.exp (-((1 - c) * a * t)))) t := by
    intro t
    by_cases ht : 0 ≤ t
    · simp only [ht, ↓reduceIte, Set.indicator_of_mem (mem_Ici.mpr ht), abs_of_nonneg ht,
        norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have he1 : Real.exp (c * a * t) * Real.exp (-(a * t)) = Real.exp (-((1 - c) * a * t)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc t ^ q * Real.exp (c * a * t) * (Real.exp (-(a * t)) * ‖∑ i : Fin 2, (ρ i).smulRight (φ i)‖)
          = ‖∑ i : Fin 2, (ρ i).smulRight (φ i)‖ * (t ^ q * (Real.exp (c * a * t) * Real.exp (-(a * t)))) := by ring
        _ ≤ (2 * M_row * N) * (t ^ q * Real.exp (-((1 - c) * a * t))) := by
            rw [he1]; exact mul_le_mul_of_nonneg_right hsum_bd (by positivity)
    · simp [ht]
  have hint : Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) *
      ‖if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) • ∑ i : Fin 2, (ρ i).smulRight (φ i) else 0‖) volume := by
    refine hdi.mono' (((by fun_prop : Continuous fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|)).aestronglyMeasurable).mul
        (integrable_indicator_exp_neg_smul ha0 _).aestronglyMeasurable.norm) ?_
    filter_upwards with t; rw [Real.norm_of_nonneg (by positivity)]; exact hpt t
  exact ⟨hint, (integral_mono hint hdi hpt).trans hdl⟩

private lemma ambCen_filt_mom
    {𝒳 Z : Type*} [NormedAddCommGroup 𝒳] [NormedSpace ℂ 𝒳]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {a c P ϖ N M_row : ℝ} (ha : 1 ≤ a) (hP : 1 ≤ P) (hc : 0 < c) (hc1 : c < 1) (hϖa : 2 * a ≤ ϖ)
    (hN : 1 ≤ N) (hMr : 0 ≤ M_row)
    (Fa : 𝒳) (hFa : ‖Fa‖ ≤ N * P)
    (φ : Fin 2 → 𝒳) (hφ : ∀ i, ‖φ i‖ ≤ N)
    (cc : Fin 2 → ℂ) (hcc : ∀ i, ‖cc i‖ ≤ N / P)
    (ρ : Fin 2 → Z →L[ℂ] ℂ) (hρ : ∀ i, ‖ρ i‖ ≤ M_row) (q : ℕ) :
    let f : ℝ → Z →L[ℂ] 𝒳 := fun t =>
      if 0 ≤ t then ∑ i : Fin 2,
        (ρ i).smulRight (((Real.exp (-(a * t)) : ℝ) : ℂ) • φ i - impulseK ϖ a (cc i) t • Fa)
      else 0
    Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖f t‖) volume ∧
    ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖f t‖ ≤
      (12 * M_row * N ^ 2) * (q.factorial : ℝ) / ((1 - c) ^ (q + 1) * a ^ q) := by
  have ha0 : 0 < a := by linarith
  have hϖ0 : 0 < ϖ := by linarith
  have hκs : 0 < (1 - c) * a := mul_pos (by linarith) ha0
  have hκf : 0 < ϖ - c * a := by linarith
  have ha_pow : a ^ q ≤ a ^ (q + 1) := by rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) ha
  have hden1 : (1 - c) ^ (q + 1) * a ^ q ≤ ((1 - c) * a) ^ (q + 1) := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left ha_pow (by positivity)
  have hden2 : ((1 - c) * a) ^ (q + 1) ≤ (ϖ - c * a) ^ (q + 1) :=
    pow_le_pow_left₀ hκs.le (by linarith) (q + 1)
  have hϖ_sub : ϖ / (ϖ - a) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hdi : Integrable ((Ici (0 : ℝ)).indicator (fun t =>
      (6 * M_row * N ^ 2) * (t ^ q * Real.exp (-((1 - c) * a * t))) +
      (6 * M_row * N ^ 2) * (t ^ q * Real.exp (-((ϖ - c * a) * t))))) volume := by
    rw [integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
    exact ((integrableOn_pow_mul_exp_neg_Ioi hκs q).const_mul _).add
      ((integrableOn_pow_mul_exp_neg_Ioi hκf q).const_mul _)
  have hdl : ∫ t : ℝ, (Ici (0 : ℝ)).indicator (fun t =>
      (6 * M_row * N ^ 2) * (t ^ q * Real.exp (-((1 - c) * a * t))) +
      (6 * M_row * N ^ 2) * (t ^ q * Real.exp (-((ϖ - c * a) * t)))) t ≤
      (12 * M_row * N ^ 2) * (q.factorial : ℝ) / ((1 - c) ^ (q + 1) * a ^ q) := by
    rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
      integral_add ((integrableOn_pow_mul_exp_neg_Ioi hκs q).const_mul _)
        ((integrableOn_pow_mul_exp_neg_Ioi hκf q).const_mul _),
      integral_const_mul, integral_const_mul, gamma_moment hκs q, gamma_moment hκf q]
    have h1 := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity : 0 ≤ (q.factorial : ℝ)) (by positivity) hden1)
      (by positivity : 0 ≤ 6 * M_row * N ^ 2)
    have h2 := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity : 0 ≤ (q.factorial : ℝ)) (by positivity) (hden1.trans hden2))
      (by positivity : 0 ≤ 6 * M_row * N ^ 2)
    linarith [show (6 * M_row * N ^ 2) * ((q.factorial : ℝ) / ((1 - c) ^ (q + 1) * a ^ q)) +
      (6 * M_row * N ^ 2) * ((q.factorial : ℝ) / ((1 - c) ^ (q + 1) * a ^ q)) =
      (12 * M_row * N ^ 2) * (q.factorial : ℝ) / ((1 - c) ^ (q + 1) * a ^ q) by ring]
  have hpt : ∀ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) *
        ‖if 0 ≤ t then ∑ i : Fin 2,
          (ρ i).smulRight (((Real.exp (-(a * t)) : ℝ) : ℂ) • φ i - impulseK ϖ a (cc i) t • Fa)
        else 0‖ ≤
      (Ici (0 : ℝ)).indicator (fun t =>
        (6 * M_row * N ^ 2) * (t ^ q * Real.exp (-((1 - c) * a * t))) +
        (6 * M_row * N ^ 2) * (t ^ q * Real.exp (-((ϖ - c * a) * t)))) t := by
    intro t
    by_cases ht : 0 ≤ t
    · simp only [ht, ↓reduceIte, Set.indicator_of_mem (mem_Ici.mpr ht), abs_of_nonneg ht]
      have hnorm : ‖∑ i : Fin 2, (ρ i).smulRight (((Real.exp (-(a * t)) : ℝ) : ℂ) • φ i -
            impulseK ϖ a (cc i) t • Fa)‖ ≤
          6 * M_row * N ^ 2 * (Real.exp (-(a * t)) + Real.exp (-(ϖ * t))) := by
        refine (norm_sum_le _ _).trans ?_
        have hterm : ∀ i : Fin 2,
            ‖(ρ i).smulRight (((Real.exp (-(a * t)) : ℝ) : ℂ) • φ i - impulseK ϖ a (cc i) t • Fa)‖ ≤
              3 * M_row * N ^ 2 * (Real.exp (-(a * t)) + Real.exp (-(ϖ * t))) := fun i => by
          refine (norm_smulRight_le' _ _).trans ?_
          have h1 : ‖((Real.exp (-(a * t)) : ℝ) : ℂ) • φ i - impulseK ϖ a (cc i) t • Fa‖ ≤
              3 * N ^ 2 * (Real.exp (-(a * t)) + Real.exp (-(ϖ * t))) := by
            refine (norm_sub_le _ _).trans ?_
            have hA : ‖((Real.exp (-(a * t)) : ℝ) : ℂ) • φ i‖ ≤ N ^ 2 * Real.exp (-(a * t)) := by
              rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
              exact mul_le_mul_of_nonneg_right ((hφ i).trans (le_self_pow₀ hN (by norm_num))) (Real.exp_pos _).le
            have hB : ‖impulseK ϖ a (cc i) t • Fa‖ ≤
                2 * N ^ 2 * (Real.exp (-(a * t)) + Real.exp (-(ϖ * t))) := by
              rw [norm_smul]
              have hk : ‖impulseK ϖ a (cc i) t‖ ≤ (2 * N / P) * (Real.exp (-(a * t)) + Real.exp (-(ϖ * t))) := by
                unfold impulseK
                rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
                  Real.norm_of_nonneg hϖ0.le, Real.norm_of_nonneg (by linarith : 0 ≤ ϖ - a), Real.norm_eq_abs]
                have habs : |Real.exp (-(a * t)) - Real.exp (-(ϖ * t))| ≤ Real.exp (-(a * t)) + Real.exp (-(ϖ * t)) :=
                  (abs_sub _ _).trans (by rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)])
                have hfac : ϖ * ‖cc i‖ / (ϖ - a) ≤ 2 * N / P := by
                  calc ϖ * ‖cc i‖ / (ϖ - a) = (ϖ / (ϖ - a)) * ‖cc i‖ := by ring
                    _ ≤ 2 * (N / P) := mul_le_mul hϖ_sub (hcc i) (norm_nonneg _) (by norm_num)
                    _ = 2 * N / P := by ring
                exact mul_le_mul hfac habs (abs_nonneg _) (by positivity)
              calc ‖impulseK ϖ a (cc i) t‖ * ‖Fa‖
                  ≤ ((2 * N / P) * (Real.exp (-(a * t)) + Real.exp (-(ϖ * t)))) * (N * P) :=
                    mul_le_mul hk hFa (norm_nonneg _) (by positivity)
                _ = 2 * N ^ 2 * (Real.exp (-(a * t)) + Real.exp (-(ϖ * t))) := by field_simp
            have : 0 ≤ N ^ 2 * Real.exp (-(ϖ * t)) := by positivity
            linarith
          calc ‖ρ i‖ * ‖((Real.exp (-(a * t)) : ℝ) : ℂ) • φ i - impulseK ϖ a (cc i) t • Fa‖
              ≤ M_row * (3 * N ^ 2 * (Real.exp (-(a * t)) + Real.exp (-(ϖ * t)))) :=
                mul_le_mul (hρ i) h1 (norm_nonneg _) hMr
            _ = 3 * M_row * N ^ 2 * (Real.exp (-(a * t)) + Real.exp (-(ϖ * t))) := by ring
        exact (Finset.sum_le_sum fun i _ => hterm i).trans (le_of_eq (by simp; ring))
      have he1 : Real.exp (c * a * t) * Real.exp (-(a * t)) = Real.exp (-((1 - c) * a * t)) := by
        rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (c * a * t) * Real.exp (-(ϖ * t)) = Real.exp (-((ϖ - c * a) * t)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc t ^ q * Real.exp (c * a * t) * _
          ≤ t ^ q * Real.exp (c * a * t) * (6 * M_row * N ^ 2 * (Real.exp (-(a * t)) + Real.exp (-(ϖ * t)))) :=
            mul_le_mul_of_nonneg_left hnorm (by positivity)
        _ = (6 * M_row * N ^ 2) * (t ^ q * (Real.exp (c * a * t) * Real.exp (-(a * t)))) +
            (6 * M_row * N ^ 2) * (t ^ q * (Real.exp (c * a * t) * Real.exp (-(ϖ * t)))) := by ring
        _ = _ := by rw [he1, he2]
    · simp [ht]
  have hint : Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) *
      ‖if 0 ≤ t then ∑ i : Fin 2,
        (ρ i).smulRight (((Real.exp (-(a * t)) : ℝ) : ℂ) • φ i - impulseK ϖ a (cc i) t • Fa)
      else 0‖) volume := by
    refine hdi.mono' (((by fun_prop : Continuous fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|)).aestronglyMeasurable).mul
        (ambWcen_int ha0 hϖ0 Fa φ cc ρ).aestronglyMeasurable.norm) ?_
    filter_upwards with t; rw [Real.norm_of_nonneg (by positivity)]; exact hpt t
  exact ⟨hint, (integral_mono hint hdi hpt).trans hdl⟩

set_option maxHeartbeats 600000 in
/-- **Theorem `ambientkernelv4:theorem`** (*Raw and filtered field moments without a positive power
loss*, paper lines 19323–19480):
For fixed `a ≥ 1`, `P ≥ 1`, `0 < c < b ≤ 1/4`, `C_* > 0`, `ϖ` with `c₁ P ≤ ϖ ≤ c₂ P` and `ϖ ≥ 2a`,
given the reduced resolvent `RQ : ℂ → 𝒳 →L[ℂ] 𝒳` (`‖RQ‖ ≤ N R^{-3/4}` below `C_* P²` and `≤ N R^{-1}`
above it), the burning resolvent `U_burnM(z) = RQ(z) ∘ C_r : X →L[ℂ] 𝒳` (`‖RQ C_r‖ ≤ N R^{-1/2}`
below `C_* P²` and `≤ N P R^{-1}` above it), prepared embedding `ι_𝒢 : 𝒢 →L[ℂ] 𝒳`
(`‖ι_𝒢‖ ≤ P^{-1/2}`), geometric column `F_a ∈ 𝒳` (`‖F_a‖ ≤ N P`), scalar filter kernel `k_prep`
and raw burning pin kernel `K_pin_burn` (having `N_q / (P a^q)` moments), plus the two artificial
central modes `(φ_i, c_i, ψ_i)` with `‖φ_i‖ ≤ N`, `|c_i| ≤ N/P`, `‖ψ_i ∘ ι_𝒢‖ ≤ N/√P`,
`‖ψ_i ∘ C_r‖ ≤ N/P`:
1. Raw ambient kernels `U_prep = 𝓕⁻¹[R_Q(i·) ∘ ι_𝒢]` and `U_burn = 𝓕⁻¹[R_Q(i·) ∘ C_r]` are
   Bochner integrable and satisfy (`ambientkernelv4:rawprep`) (`≤ C_q(a) / (√P a^q)`) and
   (`ambientkernelv4:rawburn`) (`≤ C_q(a) / a^q`) for every `q : ℕ`.
2. Causal scalar filter convolution gives `k_burn = H_ϖ * K_pin_burn` satisfying
   (`ambientkernelv4:k`) (`≤ C_q(a) / (P a^q)`), and subtracting `F_a k` gives actual filtered field
   kernels `W_prep = U_prep - F_a k_prep` and `W_burn = U_burn - F_a k_burn` satisfying
   (`ambientkernelv4:filtered`) (`≤ C_q(a) / a^q`).
3. All three assertions ALSO hold with `R_Q` replaced by the full artificial resolvent
   `R_𝒜 = R_Q + Π/(z + a)` and its corresponding full filtered kernels `W_prep_full`, `W_burn_full`. -/
theorem ambientkernelv4_theorem
    {𝒳 𝒢 X : Type*}
    [NormedAddCommGroup 𝒳] [NormedSpace ℂ 𝒳] [CompleteSpace 𝒳]
    [NormedAddCommGroup 𝒢] [NormedSpace ℂ 𝒢] [CompleteSpace 𝒢]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {a b c P ϖ c₁ c₂ Cstar N : ℝ}
    (ha : 1 ≤ a) (hP : 1 ≤ P) (hc : 0 < c) (hcb : c < b) (hb : b ≤ 1 / 4)
    (_hc₁ : 0 < c₁) (hϖa : 2 * a ≤ ϖ) (_hϖ1 : c₁ * P ≤ ϖ) (_hϖ2 : ϖ ≤ c₂ * P)
    (hCs : 0 < Cstar) (hN : 1 ≤ N)
    {U : Set ℂ} (hU : IsOpen U) (hU_sub : ∀ z : ℂ, |z.re| ≤ b * a → z ∈ U)
    (RQ : ℂ → 𝒳 →L[ℂ] 𝒳) (hRQ_d : ∀ z ∈ U, HasDerivAt RQ (-(RQ z * RQ z)) z)
    (ιG : 𝒢 →L[ℂ] 𝒳) (hιG : ‖ιG‖ ≤ P ^ (-(1 : ℝ) / 2))
    (Cr : X →L[ℂ] 𝒳)
    -- Ordinary inverse and complete ambient burning coverage (`driftkernelv4:ambientburn`)
    (hRQ_low : ∀ z : ℂ, |z.re| ≤ b * a → a + |z.im| ≤ Cstar * P ^ 2 →
      ‖RQ z‖ ≤ N * (a + |z.im|) ^ (-(3 : ℝ) / 4))
    (hRQ_high : ∀ z : ℂ, |z.re| ≤ b * a → Cstar * P ^ 2 ≤ a + |z.im| →
      ‖RQ z‖ ≤ N * (a + |z.im|) ^ (-(1 : ℝ)))
    (hburn_low : ∀ z : ℂ, |z.re| ≤ b * a → a + |z.im| ≤ Cstar * P ^ 2 →
      ‖(RQ z).comp Cr‖ ≤ N * (a + |z.im|) ^ (-(1 : ℝ) / 2))
    (hburn_high : ∀ z : ℂ, |z.re| ≤ b * a → Cstar * P ^ 2 ≤ a + |z.im| →
      ‖(RQ z).comp Cr‖ ≤ N * P * (a + |z.im|) ^ (-(1 : ℝ)))
    -- Verified geometric column `F_a`, prepared filter kernel `k_prep`, and raw burning pin kernel `K_pin_burn`
    (Fa : 𝒳) (hFa : ‖Fa‖ ≤ N * P)
    (k_prep : ℝ → 𝒢 →L[ℂ] ℂ) (hkprep_int : Integrable k_prep volume)
    (hkprep_mom : ∀ q : ℕ,
      Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖k_prep t‖) volume ∧
      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖k_prep t‖ ≤ N * (q.factorial : ℝ) / (P * a ^ q))
    (K_pin_burn : ℝ → X →L[ℂ] ℂ) (hpinb_int : Integrable K_pin_burn volume)
    (hpinb_mom : ∀ q : ℕ,
      Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖K_pin_burn t‖) volume ∧
      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖K_pin_burn t‖ ≤ N * (q.factorial : ℝ) / (P * a ^ q))
    -- Two artificial central modes `φ_i`, pins `c_i = ℓ φ_i`, and dual rows `ψ_i`
    (φ : Fin 2 → 𝒳) (cc : Fin 2 → ℂ) (ψ : Fin 2 → 𝒳 →L[ℂ] ℂ)
    (hφ : ∀ i, ‖φ i‖ ≤ N) (hcc : ∀ i, ‖cc i‖ ≤ N / P)
    (hψG : ∀ i, ‖(ψ i).comp ιG‖ ≤ N * P ^ (-(1 : ℝ) / 2))
    (hψC : ∀ i, ‖(ψ i).comp Cr‖ ≤ N / P) :
    ∃ (U_prep U_prep_full W_prep W_prep_full : ℝ → 𝒢 →L[ℂ] 𝒳)
      (U_burn U_burn_full W_burn W_burn_full : ℝ → X →L[ℂ] 𝒳)
      (k_burn : ℝ → X →L[ℂ] ℂ)
      (C_mom : ℕ → ℝ),
      (∀ q, 0 < C_mom q) ∧
      -- (a) Exact definitions & Fourier identities for reduced and full artificial kernels
      Integrable U_prep volume ∧ Integrable U_burn volume ∧
      Integrable U_prep_full volume ∧ Integrable U_burn_full volume ∧
      Integrable W_prep volume ∧ Integrable W_burn volume ∧
      Integrable W_prep_full volume ∧ Integrable W_burn_full volume ∧
      (∀ t : ℝ, W_prep t = U_prep t - (k_prep t).smulRight Fa ∧
        W_burn t = U_burn t - (k_burn t).smulRight Fa ∧
        k_burn t = causalExpConv ϖ K_pin_burn t) ∧
      (∀ ω : ℝ,
        let fϖ : ℂ := (ϖ : ℂ) / ((ω : ℂ) * I + (ϖ : ℂ))
        (∫ t : ℝ, Complex.exp (-(ω * t * I)) • U_prep t) = (RQ (ω * I)).comp ιG ∧
        (∫ t : ℝ, Complex.exp (-(ω * t * I)) • U_burn t) = (RQ (ω * I)).comp Cr ∧
        (∫ t : ℝ, Complex.exp (-(ω * t * I)) • k_burn t) =
          fϖ • ∫ s : ℝ, Complex.exp (-(ω * s * I)) • K_pin_burn s ∧
        (∫ t : ℝ, Complex.exp (-(ω * t * I)) • U_prep_full t) = (RQ (ω * I)).comp ιG +
          ∑ i : Fin 2, ((1 / ((ω : ℂ) * I + (a : ℂ))) • ((ψ i).comp ιG).smulRight (φ i)) ∧
        (∫ t : ℝ, Complex.exp (-(ω * t * I)) • U_burn_full t) = (RQ (ω * I)).comp Cr +
          ∑ i : Fin 2, ((1 / ((ω : ℂ) * I + (a : ℂ))) • ((ψ i).comp Cr).smulRight (φ i)) ∧
        (∫ t : ℝ, Complex.exp (-(ω * t * I)) • W_prep_full t) =
          (∫ t : ℝ, Complex.exp (-(ω * t * I)) • W_prep t) +
            ∑ i : Fin 2, (((1 / ((ω : ℂ) * I + (a : ℂ))) • ((ψ i).comp ιG).smulRight (φ i)) -
              ((fϖ * cc i / ((ω : ℂ) * I + (a : ℂ))) • ((ψ i).comp ιG).smulRight Fa)) ∧
        (∫ t : ℝ, Complex.exp (-(ω * t * I)) • W_burn_full t) =
          (∫ t : ℝ, Complex.exp (-(ω * t * I)) • W_burn t) +
            ∑ i : Fin 2, (((1 / ((ω : ℂ) * I + (a : ℂ))) • ((ψ i).comp Cr).smulRight (φ i)) -
              ((fϖ * cc i / ((ω : ℂ) * I + (a : ℂ))) • ((ψ i).comp Cr).smulRight Fa))) ∧
      -- (b) Moment bounds (`ambientkernelv4:rawprep`, `ambientkernelv4:rawburn`, `ambientkernelv4:k`, `ambientkernelv4:filtered`)
      (∀ q : ℕ,
        Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖U_prep t‖) volume ∧
        Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖U_burn t‖) volume ∧
        Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖U_prep_full t‖) volume ∧
        Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖U_burn_full t‖) volume ∧
        Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖k_burn t‖) volume ∧
        Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖W_prep t‖) volume ∧
        Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖W_burn t‖) volume ∧
        Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖W_prep_full t‖) volume ∧
        Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖W_burn_full t‖) volume ∧
        -- (`ambientkernelv4:rawprep`) reduced & full
        ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖U_prep t‖ ≤ C_mom q * N ^ 3 / (√P * a ^ q) ∧
        ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖U_prep_full t‖ ≤ C_mom q * N ^ 3 / (√P * a ^ q) ∧
        -- (`ambientkernelv4:rawburn`) reduced & full
        ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖U_burn t‖ ≤ C_mom q * N ^ 3 / a ^ q ∧
        ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖U_burn_full t‖ ≤ C_mom q * N ^ 3 / a ^ q ∧
        -- (`ambientkernelv4:k`)
        ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * (‖k_prep t‖ + ‖k_burn t‖) ≤ C_mom q * N / (P * a ^ q) ∧
        -- (`ambientkernelv4:filtered`) reduced & full
        ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * (‖W_prep t‖ + ‖W_burn t‖) ≤ C_mom q * N ^ 3 / a ^ q ∧
        ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * (‖W_prep_full t‖ + ‖W_burn_full t‖) ≤
          C_mom q * N ^ 3 / a ^ q) := by
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < P := by linarith
  have hϖ0 : 0 < ϖ := by linarith
  have hne : ϖ - a ≠ 0 := by linarith
  have hca0 : 0 ≤ c * a := by positivity
  have hca_ϖ : c * a ≤ ϖ / 2 := by nlinarith
  have hN_pow : ∀ m : ℕ, m ≤ 3 → N ^ m ≤ N ^ 3 := fun m hm => pow_le_pow_right₀ hN hm
  have hP_sqrt_inv : P ^ (-(1 : ℝ) / 2) = 1 / √P := by
    rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hP0.le]; congr 1; ring
  have hP_inv_le_1 : 1 / P ≤ 1 := div_le_one_of_le₀ hP hP0.le
  have hsqrtP_ge1 : 1 ≤ √P := Real.one_le_sqrt.mpr hP
  -- 1. Invert `M_prep(z) = RQ(z).comp ιG` via `dyadic_three_quarter_inversion`
  set M_prep : ℂ → 𝒢 →L[ℂ] 𝒳 := fun z => (RQ z).comp ιG
  have hMp_d : ∀ z ∈ U, HasDerivAt M_prep (-((RQ z).comp (M_prep z))) z := fun z hz => by
    have hcomp := ((ContinuousLinearMap.compL ℂ 𝒢 𝒳 𝒳).flip ιG).hasFDerivAt.comp_hasDerivAt z (hRQ_d z hz)
    refine hcomp.congr_deriv ?_
    ext x; simp [M_prep]
  have hMp_diff : DifferentiableOn ℂ M_prep U := fun z hz =>
    (hMp_d z hz).differentiableAt.differentiableWithinAt
  have hiter_Mp := iteratedDeriv_comp_resolvent_left hU hRQ_d hMp_d
  have hRQ_unif : ∀ z : ℂ, |z.re| ≤ b * a → ‖RQ z‖ ≤ N * (a + |z.im|) ^ (-(3 : ℝ) / 4) := by
    intro z hz
    have hR1 : 1 ≤ a + |z.im| := by linarith [abs_nonneg z.im]
    rcases le_or_gt (a + |z.im|) (Cstar * P ^ 2) with hR | hR
    · exact hRQ_low z hz hR
    · exact (hRQ_high z hz hR.le).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)) (by linarith))
  have hMp_unif : ∀ j ≤ 2, ∀ z : ℂ, |z.re| ≤ b * a →
      ‖iteratedDeriv j M_prep z‖ ≤ (2 * N ^ 3 / √P) * (a + |z.im|) ^ (-(3 * ((j : ℝ) + 1) / 4)) := by
    intro j hj z hz
    set R := a + |z.im|
    have hR0 : 0 < R := by unfold R; linarith [abs_nonneg z.im]
    rw [hiter_Mp j z (hU_sub z hz), norm_smul, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul, Complex.norm_natCast]
    have hpow : ‖RQ z ^ j‖ ≤ N ^ j * R ^ (-(3 : ℝ) / 4 * (j : ℝ)) := by
      have h1 : ‖RQ z ^ j‖ ≤ (N * R ^ (-(3 : ℝ) / 4)) ^ j := opNorm_pow_le (RQ z) (hRQ_unif z hz) j
      rw [mul_pow, ← Real.rpow_natCast (R ^ (-(3 : ℝ) / 4)) j, ← Real.rpow_mul hR0.le] at h1
      exact h1
    have hMp0 : ‖M_prep z‖ ≤ (N / √P) * R ^ (-(3 : ℝ) / 4) := by
      calc ‖M_prep z‖ ≤ ‖RQ z‖ * ‖ιG‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (N * R ^ (-(3 : ℝ) / 4)) * P ^ (-(1 : ℝ) / 2) := mul_le_mul (hRQ_unif z hz) hιG (norm_nonneg _) (by positivity)
        _ = (N / √P) * R ^ (-(3 : ℝ) / 4) := by rw [hP_sqrt_inv]; ring
    have hfac2 : (j.factorial : ℝ) ≤ 2 := by interval_cases j <;> norm_num
    have hN1 : N ^ j * N ≤ N ^ 3 := by rw [← pow_succ]; exact hN_pow (j + 1) (by omega)
    have hRcomb : R ^ (-(3 : ℝ) / 4 * (j : ℝ)) * R ^ (-(3 : ℝ) / 4) =
        R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by
      rw [← Real.rpow_add hR0]; congr 1; ring
    calc (j.factorial : ℝ) * ‖(RQ z ^ j).comp (M_prep z)‖
        ≤ (j.factorial : ℝ) * (‖RQ z ^ j‖ * ‖M_prep z‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (by positivity)
      _ ≤ 2 * ((N ^ j * R ^ (-(3 : ℝ) / 4 * (j : ℝ))) * ((N / √P) * R ^ (-(3 : ℝ) / 4))) :=
          mul_le_mul hfac2 (mul_le_mul hpow hMp0 (norm_nonneg _) (by positivity)) (by positivity) (by norm_num)
      _ = (2 * (N ^ j * N) / √P) * (R ^ (-(3 : ℝ) / 4 * (j : ℝ)) * R ^ (-(3 : ℝ) / 4)) := by ring
      _ ≤ (2 * N ^ 3 / √P) * R ^ (-(3 * ((j : ℝ) + 1) / 4)) := by
          rw [hRcomb]
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN1 (by norm_num)) (Real.sqrt_nonneg _))
            (by positivity)
  obtain ⟨C34, hC34, hdyad34⟩ := dyadic_three_quarter_inversion
  obtain ⟨U_prep, hUp_int, hUp_F, -, hUp_mom⟩ := hdyad34 ha hc hcb
    (D := 2 * N ^ 3 / √P) (by positivity) hU hU_sub hMp_diff fun z hz => by
    refine ⟨?_, ?_, ?_⟩
    · have h0 := hMp_unif 0 (by norm_num) z hz; rw [iteratedDeriv_zero] at h0
      convert h0 using 2; norm_num
    · have h1 := hMp_unif 1 (by norm_num) z hz; rw [iteratedDeriv_one] at h1
      convert h1 using 2; norm_num
    · have h2 := hMp_unif 2 (by norm_num) z hz; rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
      convert h2 using 2; norm_num
  -- 2. Invert `M_burn(z) = RQ(z).comp Cr` via `dyadic_half_inversion`
  set M_burn : ℂ → X →L[ℂ] 𝒳 := fun z => (RQ z).comp Cr
  have hMb_d : ∀ z ∈ U, HasDerivAt M_burn (-((RQ z).comp (M_burn z))) z := fun z hz => by
    have hcomp := ((ContinuousLinearMap.compL ℂ X 𝒳 𝒳).flip Cr).hasFDerivAt.comp_hasDerivAt z (hRQ_d z hz)
    refine hcomp.congr_deriv ?_
    ext x; simp [M_burn]
  have hMb_diff : DifferentiableOn ℂ M_burn U := fun z hz =>
    (hMb_d z hz).differentiableAt.differentiableWithinAt
  have hiter_Mb := iteratedDeriv_comp_resolvent_left hU hRQ_d hMb_d
  set Kcs : ℝ := max 1 (Cstar ^ (-(1 : ℝ) / 2))
  have hKcs0 : 0 < Kcs := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMb_0 : ∀ z : ℂ, |z.re| ≤ b * a → ‖M_burn z‖ ≤ Kcs * N * (a + |z.im|) ^ (-(1 : ℝ) / 2) := by
    intro z hz
    set R := a + |z.im|
    have hR0 : 0 < R := by unfold R; linarith [abs_nonneg z.im]
    rcases le_or_gt R (Cstar * P ^ 2) with hR | hR
    · exact (hburn_low z hz hR).trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (by linarith) (le_max_left _ _)) (by positivity))
    · have hP_le : P ≤ Cstar ^ (-(1 : ℝ) / 2) * R ^ ((1 : ℝ) / 2) := by
        have h1 : P ^ 2 ≤ R / Cstar := (le_div_iff₀ hCs).mpr (by linarith)
        have h2 : √(P ^ 2) ≤ √(R / Cstar) := Real.sqrt_le_sqrt h1
        rw [Real.sqrt_sq hP0.le, Real.sqrt_div hR0.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
          div_eq_mul_inv, ← Real.rpow_neg hCs.le, mul_comm] at h2
        rw [show -((1 : ℝ) / 2) = -(1 : ℝ) / 2 by ring] at h2
        exact h2
      have hRexp : R ^ ((1 : ℝ) / 2) * R ^ (-(1 : ℝ)) = R ^ (-(1 : ℝ) / 2) := by
        rw [← Real.rpow_add hR0]; congr 1; norm_num
      calc ‖M_burn z‖ ≤ N * P * R ^ (-(1 : ℝ)) := hburn_high z hz hR.le
        _ ≤ N * (Cstar ^ (-(1 : ℝ) / 2) * R ^ ((1 : ℝ) / 2)) * R ^ (-(1 : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP_le (by linarith)) (by positivity)
        _ = Cstar ^ (-(1 : ℝ) / 2) * N * (R ^ ((1 : ℝ) / 2) * R ^ (-(1 : ℝ))) := by ring
        _ ≤ Kcs * N * R ^ (-(1 : ℝ) / 2) := by
            rw [hRexp]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)) (by positivity)
  have hMb_unif : ∀ j ≤ 2, ∀ z : ℂ, |z.re| ≤ b * a →
      ‖iteratedDeriv j M_burn z‖ ≤
        (2 * Kcs * N ^ 3) * (a + |z.im|) ^ (-(1 : ℝ) / 2 - (3 : ℝ) / 4 * (j : ℝ)) := by
    intro j hj z hz
    set R := a + |z.im|
    have hR0 : 0 < R := by unfold R; linarith [abs_nonneg z.im]
    rw [hiter_Mb j z (hU_sub z hz), norm_smul, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul, Complex.norm_natCast]
    have hpow : ‖RQ z ^ j‖ ≤ N ^ j * R ^ (-(3 : ℝ) / 4 * (j : ℝ)) := by
      have h1 : ‖RQ z ^ j‖ ≤ (N * R ^ (-(3 : ℝ) / 4)) ^ j := opNorm_pow_le (RQ z) (hRQ_unif z hz) j
      rw [mul_pow, ← Real.rpow_natCast (R ^ (-(3 : ℝ) / 4)) j, ← Real.rpow_mul hR0.le] at h1
      exact h1
    have hfac2 : (j.factorial : ℝ) ≤ 2 := by interval_cases j <;> norm_num
    have hN1 : N ^ j * N ≤ N ^ 3 := by rw [← pow_succ]; exact hN_pow (j + 1) (by omega)
    have hRcomb : R ^ (-(3 : ℝ) / 4 * (j : ℝ)) * R ^ (-(1 : ℝ) / 2) =
        R ^ (-(1 : ℝ) / 2 - (3 : ℝ) / 4 * (j : ℝ)) := by
      rw [← Real.rpow_add hR0]; congr 1; ring
    calc (j.factorial : ℝ) * ‖(RQ z ^ j).comp (M_burn z)‖
        ≤ (j.factorial : ℝ) * (‖RQ z ^ j‖ * ‖M_burn z‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (by positivity)
      _ ≤ 2 * ((N ^ j * R ^ (-(3 : ℝ) / 4 * (j : ℝ))) * (Kcs * N * R ^ (-(1 : ℝ) / 2))) :=
          mul_le_mul hfac2 (mul_le_mul hpow (hMb_0 z hz) (norm_nonneg _) (by positivity)) (by positivity) (by norm_num)
      _ = (2 * Kcs * (N ^ j * N)) * (R ^ (-(3 : ℝ) / 4 * (j : ℝ)) * R ^ (-(1 : ℝ) / 2)) := by ring
      _ ≤ (2 * Kcs * N ^ 3) * R ^ (-(1 : ℝ) / 2 - (3 : ℝ) / 4 * (j : ℝ)) := by
          rw [hRcomb]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN1 (by positivity)) (by positivity)
  obtain ⟨C12, hC12, hdyad12⟩ := dyadic_half_inversion
  obtain ⟨U_burn, hUb_int, hUb_F, -, hUb_mom⟩ := hdyad12 ha hc hcb
    (D := 2 * Kcs * N ^ 3) (by positivity) hU hU_sub hMb_diff fun z hz => by
    refine ⟨?_, ?_, ?_⟩
    · have h0 := hMb_unif 0 (by norm_num) z hz; rw [iteratedDeriv_zero] at h0
      convert h0 using 2; norm_num
    · have h1 := hMb_unif 1 (by norm_num) z hz; rw [iteratedDeriv_one] at h1
      convert h1 using 2; norm_num
    · have h2 := hMb_unif 2 (by norm_num) z hz; rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
      convert h2 using 2; norm_num
  -- 3. Scalar filter kernel `k_burn = H_ϖ * K_pin_burn` and reduced filtered kernels `W_prep, W_burn`
  set k_burn : ℝ → X →L[ℂ] ℂ := causalExpConv ϖ K_pin_burn
  have hkburn_mom : ∀ q : ℕ,
      AEStronglyMeasurable k_burn volume ∧
      Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖k_burn t‖) volume ∧
      ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖k_burn t‖ ≤
        (2 : ℝ) ^ (q + 2) * N * (q.factorial : ℝ) / (P * a ^ q) := by
    intro q
    have h0 := hpinb_mom 0
    have hq := hpinb_mom q
    have h0_int : Integrable (fun s : ℝ => Real.exp (c * a * |s|) * ‖K_pin_burn s‖) volume := by
      simpa [pow_zero, one_mul] using h0.1
    have h0_le : ∫ s : ℝ, Real.exp (c * a * |s|) * ‖K_pin_burn s‖ ≤ N / P := by
      simpa [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, mul_one] using h0.2
    obtain ⟨hm, hi, hle⟩ := causal_exp_conv_moments hϖ0 hca0 hca_ϖ hpinb_int.aestronglyMeasurable
      h0_int hq.1 h0_le hq.2
    refine ⟨hm, hi, hle.trans ?_⟩
    have hpow : (2 / ϖ) ^ q ≤ 1 / a ^ q := by
      have h1 : 2 / ϖ ≤ 1 / a := by rw [div_le_div_iff₀ hϖ0 ha0]; linarith
      calc (2 / ϖ) ^ q ≤ (1 / a) ^ q := pow_le_pow_left₀ (by positivity) h1 q
        _ = 1 / a ^ q := by rw [div_pow, one_pow]
    calc (2 : ℝ) ^ (q + 1) * (N * (q.factorial : ℝ) / (P * a ^ q) +
            (2 / ϖ) ^ q * (q.factorial : ℝ) * (N / P))
        ≤ (2 : ℝ) ^ (q + 1) * (N * (q.factorial : ℝ) / (P * a ^ q) +
            (1 / a ^ q) * (q.factorial : ℝ) * (N / P)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add le_rfl (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ (q.factorial : ℝ)))
              (by positivity : 0 ≤ N / P))) (by positivity)
      _ = (2 : ℝ) ^ (q + 2) * N * (q.factorial : ℝ) / (P * a ^ q) := by
          rw [pow_succ (2 : ℝ) (q + 1)]; ring
  have hkburn_int : Integrable k_burn volume := by
    obtain ⟨hm, hi0, -⟩ := hkburn_mom 0
    refine hi0.mono' hm (Eventually.of_forall fun t => ?_)
    simp only [pow_zero, one_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))
  set W_prep : ℝ → 𝒢 →L[ℂ] 𝒳 := fun t => U_prep t - (k_prep t).smulRight Fa
  set W_burn : ℝ → X →L[ℂ] 𝒳 := fun t => U_burn t - (k_burn t).smulRight Fa
  -- 4. Full artificial kernels: add raw & filtered central impulses
  set Up_cen : ℝ → 𝒢 →L[ℂ] 𝒳 := fun t =>
    if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) • ∑ i : Fin 2, ((ψ i).comp ιG).smulRight (φ i) else 0
  set Ub_cen : ℝ → X →L[ℂ] 𝒳 := fun t =>
    if 0 ≤ t then ((Real.exp (-(a * t)) : ℝ) : ℂ) • ∑ i : Fin 2, ((ψ i).comp Cr).smulRight (φ i) else 0
  set Wp_cen : ℝ → 𝒢 →L[ℂ] 𝒳 := fun t =>
    if 0 ≤ t then ∑ i : Fin 2,
      ((ψ i).comp ιG).smulRight (((Real.exp (-(a * t)) : ℝ) : ℂ) • φ i - impulseK ϖ a (cc i) t • Fa)
    else 0
  set Wb_cen : ℝ → X →L[ℂ] 𝒳 := fun t =>
    if 0 ≤ t then ∑ i : Fin 2,
      ((ψ i).comp Cr).smulRight (((Real.exp (-(a * t)) : ℝ) : ℂ) • φ i - impulseK ϖ a (cc i) t • Fa)
    else 0
  set U_prep_full : ℝ → 𝒢 →L[ℂ] 𝒳 := fun t => U_prep t + Up_cen t
  set U_burn_full : ℝ → X →L[ℂ] 𝒳 := fun t => U_burn t + Ub_cen t
  set W_prep_full : ℝ → 𝒢 →L[ℂ] 𝒳 := fun t => W_prep t + Wp_cen t
  set W_burn_full : ℝ → X →L[ℂ] 𝒳 := fun t => W_burn t + Wb_cen t
  -- Integrability of `W_prep`, `W_burn`, and central pieces
  have hWp_int : Integrable W_prep volume :=
    hUp_int.sub (((ContinuousLinearMap.smulRightL ℂ 𝒢 𝒳).flip Fa).integrable_comp hkprep_int)
  have hWb_int : Integrable W_burn volume :=
    hUb_int.sub (((ContinuousLinearMap.smulRightL ℂ X 𝒳).flip Fa).integrable_comp hkburn_int)
  have hUpc_int : Integrable Up_cen volume := integrable_indicator_exp_neg_smul ha0 _
  have hUbc_int : Integrable Ub_cen volume := integrable_indicator_exp_neg_smul ha0 _
  have hWpc_int : Integrable Wp_cen volume := ambWcen_int ha0 hϖ0 Fa φ cc (fun i => (ψ i).comp ιG)
  have hWbc_int : Integrable Wb_cen volume := ambWcen_int ha0 hϖ0 Fa φ cc (fun i => (ψ i).comp Cr)
  -- Explicit global moment constant `C_mom q`
  set C_mom : ℕ → ℝ := fun q =>
    (2 * C34 + 2 * C12 * Kcs) * (q.factorial : ℝ) / (b - c) ^ q +
    (1 + (2 : ℝ) ^ (q + 2)) * (q.factorial : ℝ) +
    28 * (q.factorial : ℝ) / (1 - c) ^ (q + 1)
  have hCmom_pos : ∀ q, 0 < C_mom q := fun q => by
    unfold C_mom
    have h1 : 0 < (1 + (2 : ℝ) ^ (q + 2)) * (q.factorial : ℝ) := by
      have : (0 : ℝ) < q.factorial := by exact_mod_cast Nat.factorial_pos q
      positivity
    have h2 : 0 ≤ (2 * C34 + 2 * C12 * Kcs) * (q.factorial : ℝ) / (b - c) ^ q := by
      have : 0 < b - c := by linarith
      positivity
    have h3 : 0 ≤ 28 * (q.factorial : ℝ) / (1 - c) ^ (q + 1) := by
      have : 0 < 1 - c := by linarith
      positivity
    linarith
  refine ⟨U_prep, U_prep_full, W_prep, W_prep_full, U_burn, U_burn_full, W_burn, W_burn_full,
    k_burn, C_mom, hCmom_pos, hUp_int, hUb_int, hUp_int.add hUpc_int, hUb_int.add hUbc_int,
    hWp_int, hWb_int, hWp_int.add hWpc_int, hWb_int.add hWbc_int,
    fun t => ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
  · -- (a) Fourier identities
    intro ω
    refine ⟨hUp_F ω, hUb_F ω, fourier_causalExpConv hϖ0 hpinb_int ω, ?_, ?_, ?_, ?_⟩
    · have h1 : (fun t : ℝ => Complex.exp (-(ω * t * I)) • U_prep_full t) =
          fun t : ℝ => Complex.exp (-(ω * t * I)) • U_prep t + Complex.exp (-(ω * t * I)) • Up_cen t := by
        funext t; simp only [U_prep_full, smul_add]
      rw [h1, integral_add (integrable_fourier_mod ω hUp_int) (integrable_fourier_mod ω hUpc_int), hUp_F ω,
        fourier_indicator_exp_neg_smul ha0 ω _, Finset.smul_sum]
    · have h1 : (fun t : ℝ => Complex.exp (-(ω * t * I)) • U_burn_full t) =
          fun t : ℝ => Complex.exp (-(ω * t * I)) • U_burn t + Complex.exp (-(ω * t * I)) • Ub_cen t := by
        funext t; simp only [U_burn_full, smul_add]
      rw [h1, integral_add (integrable_fourier_mod ω hUb_int) (integrable_fourier_mod ω hUbc_int), hUb_F ω,
        fourier_indicator_exp_neg_smul ha0 ω _, Finset.smul_sum]
    · have h1 : (fun t : ℝ => Complex.exp (-(ω * t * I)) • W_prep_full t) =
          fun t : ℝ => Complex.exp (-(ω * t * I)) • W_prep t + Complex.exp (-(ω * t * I)) • Wp_cen t := by
        funext t; simp only [W_prep_full, smul_add]
      rw [h1, integral_add (integrable_fourier_mod ω hWp_int) (integrable_fourier_mod ω hWpc_int),
        ambWcen_fourier ha0 hϖ0 hne Fa φ cc (fun i => (ψ i).comp ιG) ω]
    · have h1 : (fun t : ℝ => Complex.exp (-(ω * t * I)) • W_burn_full t) =
          fun t : ℝ => Complex.exp (-(ω * t * I)) • W_burn t + Complex.exp (-(ω * t * I)) • Wb_cen t := by
        funext t; simp only [W_burn_full, smul_add]
      rw [h1, integral_add (integrable_fourier_mod ω hWb_int) (integrable_fourier_mod ω hWbc_int),
        ambWcen_fourier ha0 hϖ0 hne Fa φ cc (fun i => (ψ i).comp Cr) ω]
  · -- (b) All moment bounds for `q : ℕ`
    intro q
    have hc1 : c < 1 := by linarith
    have h1c : 0 < 1 - c := by linarith
    have hbc : 0 < b - c := by linarith
    -- Gather all individual integrability and moment estimates
    obtain ⟨hUpc_q, hUpc_le⟩ := ambCen_raw_mom ha hc hc1 hN (by positivity : 0 ≤ N / √P)
      φ hφ (fun i => (ψ i).comp ιG) (fun i => by rw [div_eq_mul_inv, ← one_div, ← hP_sqrt_inv]; exact hψG i) q
    obtain ⟨hUbc_q, hUbc_le⟩ := ambCen_raw_mom ha hc hc1 hN (by positivity : 0 ≤ N / P)
      φ hφ (fun i => (ψ i).comp Cr) hψC q
    obtain ⟨hWpc_q, hWpc_le⟩ := ambCen_filt_mom ha hP hc hc1 hϖa hN (by positivity : 0 ≤ N / √P)
      Fa hFa φ hφ cc hcc (fun i => (ψ i).comp ιG) (fun i => by rw [div_eq_mul_inv, ← one_div, ← hP_sqrt_inv]; exact hψG i) q
    obtain ⟨hWbc_q, hWbc_le⟩ := ambCen_filt_mom ha hP hc hc1 hϖa hN (by positivity : 0 ≤ N / P)
      Fa hFa φ hφ cc hcc (fun i => (ψ i).comp Cr) hψC q
    obtain ⟨-, hkb_q, hkb_le⟩ := hkburn_mom q
    have hUpf_q : Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖U_prep_full t‖) volume := by
      refine ((hUp_mom q).1.add hUpc_q).mono'
        (((by fun_prop : Continuous fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|)).aestronglyMeasurable).mul
          (hUp_int.add hUpc_int).aestronglyMeasurable.norm) ?_
      filter_upwards with t
      rw [Real.norm_of_nonneg (by positivity)]; simp only [Pi.add_apply]
      have := mul_le_mul_of_nonneg_left (norm_add_le (U_prep t) (Up_cen t))
        (by positivity : 0 ≤ |t| ^ q * Real.exp (c * a * |t|)); linarith
    have hUbf_q : Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖U_burn_full t‖) volume := by
      refine ((hUb_mom q).1.add hUbc_q).mono'
        (((by fun_prop : Continuous fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|)).aestronglyMeasurable).mul
          (hUb_int.add hUbc_int).aestronglyMeasurable.norm) ?_
      filter_upwards with t
      rw [Real.norm_of_nonneg (by positivity)]; simp only [Pi.add_apply]
      have := mul_le_mul_of_nonneg_left (norm_add_le (U_burn t) (Ub_cen t))
        (by positivity : 0 ≤ |t| ^ q * Real.exp (c * a * |t|)); linarith
    have hWp_q : Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖W_prep t‖) volume := by
      refine ((hUp_mom q).1.add ((hkprep_mom q).1.const_mul (N * P))).mono'
        (((by fun_prop : Continuous fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|)).aestronglyMeasurable).mul
          hWp_int.aestronglyMeasurable.norm) ?_
      filter_upwards with t
      rw [Real.norm_of_nonneg (by positivity)]; simp only [Pi.add_apply]
      have h1 : ‖W_prep t‖ ≤ ‖U_prep t‖ + (N * P) * ‖k_prep t‖ :=
        (norm_sub_le _ _).trans (add_le_add le_rfl
          ((norm_smulRight_le' _ _).trans (by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right hFa (norm_nonneg _))))
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ |t| ^ q * Real.exp (c * a * |t|)); linarith
    have hWb_q : Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖W_burn t‖) volume := by
      refine ((hUb_mom q).1.add (hkb_q.const_mul (N * P))).mono'
        (((by fun_prop : Continuous fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|)).aestronglyMeasurable).mul
          hWb_int.aestronglyMeasurable.norm) ?_
      filter_upwards with t
      rw [Real.norm_of_nonneg (by positivity)]; simp only [Pi.add_apply]
      have h1 : ‖W_burn t‖ ≤ ‖U_burn t‖ + (N * P) * ‖k_burn t‖ :=
        (norm_sub_le _ _).trans (add_le_add le_rfl
          ((norm_smulRight_le' _ _).trans (by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right hFa (norm_nonneg _))))
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ |t| ^ q * Real.exp (c * a * |t|)); linarith
    have hWpf_q : Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖W_prep_full t‖) volume := by
      refine (hWp_q.add hWpc_q).mono'
        (((by fun_prop : Continuous fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|)).aestronglyMeasurable).mul
          (hWp_int.add hWpc_int).aestronglyMeasurable.norm) ?_
      filter_upwards with t
      rw [Real.norm_of_nonneg (by positivity)]; simp only [Pi.add_apply]
      have := mul_le_mul_of_nonneg_left (norm_add_le (W_prep t) (Wp_cen t))
        (by positivity : 0 ≤ |t| ^ q * Real.exp (c * a * |t|)); linarith
    have hWbf_q : Integrable (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * ‖W_burn_full t‖) volume := by
      refine (hWb_q.add hWbc_q).mono'
        (((by fun_prop : Continuous fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|)).aestronglyMeasurable).mul
          (hWb_int.add hWbc_int).aestronglyMeasurable.norm) ?_
      filter_upwards with t
      rw [Real.norm_of_nonneg (by positivity)]; simp only [Pi.add_apply]
      have := mul_le_mul_of_nonneg_left (norm_add_le (W_burn t) (Wb_cen t))
        (by positivity : 0 ≤ |t| ^ q * Real.exp (c * a * |t|)); linarith
    refine ⟨(hUp_mom q).1, (hUb_mom q).1, hUpf_q, hUbf_q, hkb_q, hWp_q, hWb_q, hWpf_q, hWbf_q,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- `U_prep`
      calc ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖U_prep t‖
          ≤ C34 * (q.factorial : ℝ) / ((b - c) * a) ^ q * (2 * N ^ 3 / √P) := (hUp_mom q).2
        _ = (2 * C34 * (q.factorial : ℝ) / (b - c) ^ q) * (N ^ 3 / (√P * a ^ q)) := by
            rw [mul_pow]; ring
        _ ≤ C_mom q * (N ^ 3 / (√P * a ^ q)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            unfold C_mom
            have h1 : 0 ≤ 2 * C12 * Kcs * (q.factorial : ℝ) / (b - c) ^ q := by positivity
            have h2 : 0 ≤ (1 + (2 : ℝ) ^ (q + 2)) * (q.factorial : ℝ) +
              28 * (q.factorial : ℝ) / (1 - c) ^ (q + 1) := by positivity
            linarith [show (2 * C34 + 2 * C12 * Kcs) * (q.factorial : ℝ) / (b - c) ^ q =
              2 * C34 * (q.factorial : ℝ) / (b - c) ^ q + 2 * C12 * Kcs * (q.factorial : ℝ) / (b - c) ^ q by ring]
        _ = C_mom q * N ^ 3 / (√P * a ^ q) := by ring
    · -- `U_prep_full`
      have hUp1 : ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖U_prep t‖ ≤
          (2 * C34 * (q.factorial : ℝ) / (b - c) ^ q) * (N ^ 3 / (√P * a ^ q)) :=
        (hUp_mom q).2.trans (le_of_eq (by rw [mul_pow]; ring))
      have hUpc1 : ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖Up_cen t‖ ≤
          (2 * (q.factorial : ℝ) / (1 - c) ^ (q + 1)) * (N ^ 3 / (√P * a ^ q)) := by
        have hN23 : N ^ 2 ≤ N ^ 3 := hN_pow 2 (by norm_num)
        calc _ ≤ (2 * (N / √P) * N) * (q.factorial : ℝ) / ((1 - c) ^ (q + 1) * a ^ q) := hUpc_le
          _ = (2 * (q.factorial : ℝ) / (1 - c) ^ (q + 1)) * (N ^ 2 / (√P * a ^ q)) := by field_simp
          _ ≤ (2 * (q.factorial : ℝ) / (1 - c) ^ (q + 1)) * (N ^ 3 / (√P * a ^ q)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hN23 (by positivity)) (by positivity)
      calc ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖U_prep_full t‖
          ≤ ∫ t : ℝ, (|t| ^ q * Real.exp (c * a * |t|) * ‖U_prep t‖ +
              |t| ^ q * Real.exp (c * a * |t|) * ‖Up_cen t‖) :=
            integral_mono hUpf_q ((hUp_mom q).1.add hUpc_q) fun t => by
              have := mul_le_mul_of_nonneg_left (norm_add_le (U_prep t) (Up_cen t))
                (by positivity : 0 ≤ |t| ^ q * Real.exp (c * a * |t|)); linarith
        _ = (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖U_prep t‖) +
            (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖Up_cen t‖) := integral_add (hUp_mom q).1 hUpc_q
        _ ≤ (2 * C34 * (q.factorial : ℝ) / (b - c) ^ q + 2 * (q.factorial : ℝ) / (1 - c) ^ (q + 1)) *
              (N ^ 3 / (√P * a ^ q)) := by linarith
        _ ≤ C_mom q * (N ^ 3 / (√P * a ^ q)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            unfold C_mom
            have h1 : 0 ≤ 2 * C12 * Kcs * (q.factorial : ℝ) / (b - c) ^ q := by positivity
            have h2 : 0 ≤ (1 + (2 : ℝ) ^ (q + 2)) * (q.factorial : ℝ) := by positivity
            have h3 : 0 ≤ 26 * (q.factorial : ℝ) / (1 - c) ^ (q + 1) := by positivity
            linarith [show (2 * C34 + 2 * C12 * Kcs) * (q.factorial : ℝ) / (b - c) ^ q =
              2 * C34 * (q.factorial : ℝ) / (b - c) ^ q + 2 * C12 * Kcs * (q.factorial : ℝ) / (b - c) ^ q by ring,
              show 28 * (q.factorial : ℝ) / (1 - c) ^ (q + 1) =
              2 * (q.factorial : ℝ) / (1 - c) ^ (q + 1) + 26 * (q.factorial : ℝ) / (1 - c) ^ (q + 1) by ring]
        _ = C_mom q * N ^ 3 / (√P * a ^ q) := by ring
    · -- `U_burn`
      calc ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖U_burn t‖
          ≤ C12 * (q.factorial : ℝ) / ((b - c) * a) ^ q * (2 * Kcs * N ^ 3) := (hUb_mom q).2
        _ = (2 * C12 * Kcs * (q.factorial : ℝ) / (b - c) ^ q) * (N ^ 3 / a ^ q) := by rw [mul_pow]; ring
        _ ≤ C_mom q * (N ^ 3 / a ^ q) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            unfold C_mom
            have h1 : 0 ≤ 2 * C34 * (q.factorial : ℝ) / (b - c) ^ q := by positivity
            have h2 : 0 ≤ (1 + (2 : ℝ) ^ (q + 2)) * (q.factorial : ℝ) +
              28 * (q.factorial : ℝ) / (1 - c) ^ (q + 1) := by positivity
            linarith [show (2 * C34 + 2 * C12 * Kcs) * (q.factorial : ℝ) / (b - c) ^ q =
              2 * C34 * (q.factorial : ℝ) / (b - c) ^ q + 2 * C12 * Kcs * (q.factorial : ℝ) / (b - c) ^ q by ring]
        _ = C_mom q * N ^ 3 / a ^ q := by ring
    · -- `U_burn_full`
      have hUb1 : ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖U_burn t‖ ≤
          (2 * C12 * Kcs * (q.factorial : ℝ) / (b - c) ^ q) * (N ^ 3 / a ^ q) :=
        (hUb_mom q).2.trans (le_of_eq (by rw [mul_pow]; ring))
      have hUbc1 : ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖Ub_cen t‖ ≤
          (2 * (q.factorial : ℝ) / (1 - c) ^ (q + 1)) * (N ^ 3 / a ^ q) := by
        have hN23 : N ^ 2 / P ≤ N ^ 3 := (div_le_self (by positivity) hP).trans (hN_pow 2 (by norm_num))
        calc _ ≤ (2 * (N / P) * N) * (q.factorial : ℝ) / ((1 - c) ^ (q + 1) * a ^ q) := hUbc_le
          _ = (2 * (q.factorial : ℝ) / (1 - c) ^ (q + 1)) * ((N ^ 2 / P) / a ^ q) := by field_simp
          _ ≤ (2 * (q.factorial : ℝ) / (1 - c) ^ (q + 1)) * (N ^ 3 / a ^ q) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hN23 (by positivity)) (by positivity)
      calc ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖U_burn_full t‖
          ≤ ∫ t : ℝ, (|t| ^ q * Real.exp (c * a * |t|) * ‖U_burn t‖ +
              |t| ^ q * Real.exp (c * a * |t|) * ‖Ub_cen t‖) :=
            integral_mono hUbf_q ((hUb_mom q).1.add hUbc_q) fun t => by
              have := mul_le_mul_of_nonneg_left (norm_add_le (U_burn t) (Ub_cen t))
                (by positivity : 0 ≤ |t| ^ q * Real.exp (c * a * |t|)); linarith
        _ = (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖U_burn t‖) +
            (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖Ub_cen t‖) := integral_add (hUb_mom q).1 hUbc_q
        _ ≤ (2 * C12 * Kcs * (q.factorial : ℝ) / (b - c) ^ q + 2 * (q.factorial : ℝ) / (1 - c) ^ (q + 1)) *
              (N ^ 3 / a ^ q) := by linarith
        _ ≤ C_mom q * (N ^ 3 / a ^ q) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            unfold C_mom
            have h1 : 0 ≤ 2 * C34 * (q.factorial : ℝ) / (b - c) ^ q := by positivity
            have h2 : 0 ≤ (1 + (2 : ℝ) ^ (q + 2)) * (q.factorial : ℝ) := by positivity
            have h3 : 0 ≤ 26 * (q.factorial : ℝ) / (1 - c) ^ (q + 1) := by positivity
            linarith [show (2 * C34 + 2 * C12 * Kcs) * (q.factorial : ℝ) / (b - c) ^ q =
              2 * C34 * (q.factorial : ℝ) / (b - c) ^ q + 2 * C12 * Kcs * (q.factorial : ℝ) / (b - c) ^ q by ring,
              show 28 * (q.factorial : ℝ) / (1 - c) ^ (q + 1) =
              2 * (q.factorial : ℝ) / (1 - c) ^ (q + 1) + 26 * (q.factorial : ℝ) / (1 - c) ^ (q + 1) by ring]
        _ = C_mom q * N ^ 3 / a ^ q := by ring
    · -- (`ambientkernelv4:k`): `k_prep + k_burn`
      have hheq : (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * (‖k_prep t‖ + ‖k_burn t‖)) =
          fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖k_prep t‖ +
            |t| ^ q * Real.exp (c * a * |t|) * ‖k_burn t‖ := by funext t; ring
      rw [hheq, integral_add (hkprep_mom q).1 hkb_q]
      calc (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖k_prep t‖) +
            (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖k_burn t‖)
          ≤ N * (q.factorial : ℝ) / (P * a ^ q) + (2 : ℝ) ^ (q + 2) * N * (q.factorial : ℝ) / (P * a ^ q) :=
            add_le_add (hkprep_mom q).2 hkb_le
        _ = ((1 + (2 : ℝ) ^ (q + 2)) * (q.factorial : ℝ)) * (N / (P * a ^ q)) := by ring
        _ ≤ C_mom q * (N / (P * a ^ q)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            unfold C_mom
            linarith [show 0 ≤ (2 * C34 + 2 * C12 * Kcs) * (q.factorial : ℝ) / (b - c) ^ q +
              28 * (q.factorial : ℝ) / (1 - c) ^ (q + 1) by positivity]
        _ = C_mom q * N / (P * a ^ q) := by ring
    · -- (`ambientkernelv4:filtered`) reduced: `W_prep + W_burn`
      have hheq : (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * (‖W_prep t‖ + ‖W_burn t‖)) =
          fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖W_prep t‖ +
            |t| ^ q * Real.exp (c * a * |t|) * ‖W_burn t‖ := by funext t; ring
      rw [hheq, integral_add hWp_q hWb_q]
      have hWp_le : ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖W_prep t‖ ≤
          (2 * C34 * (q.factorial : ℝ) / (b - c) ^ q + (q.factorial : ℝ)) * (N ^ 3 / a ^ q) := by
        have h1 : ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖W_prep t‖ ≤
            (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖U_prep t‖) +
            (N * P) * (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖k_prep t‖) := by
          calc _ ≤ ∫ t : ℝ, (|t| ^ q * Real.exp (c * a * |t|) * ‖U_prep t‖ +
                (N * P) * (|t| ^ q * Real.exp (c * a * |t|) * ‖k_prep t‖)) :=
                integral_mono hWp_q ((hUp_mom q).1.add ((hkprep_mom q).1.const_mul _)) fun t => by
                  have h' : ‖W_prep t‖ ≤ ‖U_prep t‖ + (N * P) * ‖k_prep t‖ :=
                    (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_smulRight_le' _ _).trans
                      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hFa (norm_nonneg _))))
                  have := mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ |t| ^ q * Real.exp (c * a * |t|))
                  linarith
            _ = _ := by rw [integral_add (hUp_mom q).1 ((hkprep_mom q).1.const_mul _), integral_const_mul]
        have hU1 : ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖U_prep t‖ ≤
            (2 * C34 * (q.factorial : ℝ) / (b - c) ^ q) * (N ^ 3 / a ^ q) := by
          have hdiv : N ^ 3 / √P ≤ N ^ 3 := div_le_self (by positivity) hsqrtP_ge1
          calc _ ≤ (2 * C34 * (q.factorial : ℝ) / (b - c) ^ q) * ((N ^ 3 / √P) / a ^ q) :=
                (hUp_mom q).2.trans (le_of_eq (by rw [mul_pow]; ring))
            _ ≤ (2 * C34 * (q.factorial : ℝ) / (b - c) ^ q) * (N ^ 3 / a ^ q) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdiv (by positivity)) (by positivity)
        have hk1 : (N * P) * (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖k_prep t‖) ≤
            (q.factorial : ℝ) * (N ^ 3 / a ^ q) := by
          calc (N * P) * _ ≤ (N * P) * (N * (q.factorial : ℝ) / (P * a ^ q)) :=
                mul_le_mul_of_nonneg_left (hkprep_mom q).2 (by positivity)
            _ = (q.factorial : ℝ) * (N ^ 2 / a ^ q) := by field_simp
            _ ≤ (q.factorial : ℝ) * (N ^ 3 / a ^ q) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hN_pow 2 (by norm_num)) (by positivity)) (by positivity)
        linarith
      have hWb_le : ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖W_burn t‖ ≤
          (2 * C12 * Kcs * (q.factorial : ℝ) / (b - c) ^ q + (2 : ℝ) ^ (q + 2) * (q.factorial : ℝ)) *
            (N ^ 3 / a ^ q) := by
        have h1 : ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖W_burn t‖ ≤
            (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖U_burn t‖) +
            (N * P) * (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖k_burn t‖) := by
          calc _ ≤ ∫ t : ℝ, (|t| ^ q * Real.exp (c * a * |t|) * ‖U_burn t‖ +
                (N * P) * (|t| ^ q * Real.exp (c * a * |t|) * ‖k_burn t‖)) :=
                integral_mono hWb_q ((hUb_mom q).1.add (hkb_q.const_mul _)) fun t => by
                  have h' : ‖W_burn t‖ ≤ ‖U_burn t‖ + (N * P) * ‖k_burn t‖ :=
                    (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_smulRight_le' _ _).trans
                      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hFa (norm_nonneg _))))
                  have := mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ |t| ^ q * Real.exp (c * a * |t|))
                  linarith
            _ = _ := by rw [integral_add (hUb_mom q).1 (hkb_q.const_mul _), integral_const_mul]
        have hU1 : ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖U_burn t‖ ≤
            (2 * C12 * Kcs * (q.factorial : ℝ) / (b - c) ^ q) * (N ^ 3 / a ^ q) :=
          (hUb_mom q).2.trans (le_of_eq (by rw [mul_pow]; ring))
        have hk1 : (N * P) * (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖k_burn t‖) ≤
            (2 : ℝ) ^ (q + 2) * (q.factorial : ℝ) * (N ^ 3 / a ^ q) := by
          calc (N * P) * _ ≤ (N * P) * ((2 : ℝ) ^ (q + 2) * N * (q.factorial : ℝ) / (P * a ^ q)) :=
                mul_le_mul_of_nonneg_left hkb_le (by positivity)
            _ = (2 : ℝ) ^ (q + 2) * (q.factorial : ℝ) * (N ^ 2 / a ^ q) := by field_simp
            _ ≤ (2 : ℝ) ^ (q + 2) * (q.factorial : ℝ) * (N ^ 3 / a ^ q) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hN_pow 2 (by norm_num)) (by positivity)) (by positivity)
        linarith
      calc _ ≤ ((2 * C34 + 2 * C12 * Kcs) * (q.factorial : ℝ) / (b - c) ^ q +
              (1 + (2 : ℝ) ^ (q + 2)) * (q.factorial : ℝ)) * (N ^ 3 / a ^ q) :=
            (add_le_add hWp_le hWb_le).trans (le_of_eq (by ring))
        _ ≤ C_mom q * (N ^ 3 / a ^ q) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            unfold C_mom
            linarith [show 0 ≤ 28 * (q.factorial : ℝ) / (1 - c) ^ (q + 1) by positivity]
        _ = C_mom q * N ^ 3 / a ^ q := by ring
    · -- (`ambientkernelv4:filtered`) full artificial: `W_prep_full + W_burn_full`
      have hheq : (fun t : ℝ => |t| ^ q * Real.exp (c * a * |t|) * (‖W_prep_full t‖ + ‖W_burn_full t‖)) =
          fun t => |t| ^ q * Real.exp (c * a * |t|) * ‖W_prep_full t‖ +
            |t| ^ q * Real.exp (c * a * |t|) * ‖W_burn_full t‖ := by funext t; ring
      rw [hheq, integral_add hWpf_q hWbf_q]
      have hWpf_split : ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖W_prep_full t‖ ≤
          (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖W_prep t‖) +
          (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖Wp_cen t‖) := by
        calc _ ≤ ∫ t : ℝ, (|t| ^ q * Real.exp (c * a * |t|) * ‖W_prep t‖ +
              |t| ^ q * Real.exp (c * a * |t|) * ‖Wp_cen t‖) :=
              integral_mono hWpf_q (hWp_q.add hWpc_q) fun t => by
                have := mul_le_mul_of_nonneg_left (norm_add_le (W_prep t) (Wp_cen t))
                  (by positivity : 0 ≤ |t| ^ q * Real.exp (c * a * |t|)); linarith
          _ = _ := integral_add hWp_q hWpc_q
      have hWbf_split : ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖W_burn_full t‖ ≤
          (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖W_burn t‖) +
          (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖Wb_cen t‖) := by
        calc _ ≤ ∫ t : ℝ, (|t| ^ q * Real.exp (c * a * |t|) * ‖W_burn t‖ +
              |t| ^ q * Real.exp (c * a * |t|) * ‖Wb_cen t‖) :=
              integral_mono hWbf_q (hWb_q.add hWbc_q) fun t => by
                have := mul_le_mul_of_nonneg_left (norm_add_le (W_burn t) (Wb_cen t))
                  (by positivity : 0 ≤ |t| ^ q * Real.exp (c * a * |t|)); linarith
          _ = _ := integral_add hWb_q hWbc_q
      have hWpc1 : ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖Wp_cen t‖ ≤
          (12 * (q.factorial : ℝ) / (1 - c) ^ (q + 1)) * (N ^ 3 / a ^ q) := by
        have hdiv : N ^ 3 / √P ≤ N ^ 3 := div_le_self (by positivity) hsqrtP_ge1
        calc _ ≤ (12 * (N / √P) * N ^ 2) * (q.factorial : ℝ) / ((1 - c) ^ (q + 1) * a ^ q) := hWpc_le
          _ = (12 * (q.factorial : ℝ) / (1 - c) ^ (q + 1)) * ((N ^ 3 / √P) / a ^ q) := by field_simp
          _ ≤ (12 * (q.factorial : ℝ) / (1 - c) ^ (q + 1)) * (N ^ 3 / a ^ q) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdiv (by positivity)) (by positivity)
      have hWbc1 : ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖Wb_cen t‖ ≤
          (12 * (q.factorial : ℝ) / (1 - c) ^ (q + 1)) * (N ^ 3 / a ^ q) := by
        have hdiv : N ^ 3 / P ≤ N ^ 3 := div_le_self (by positivity) hP
        calc _ ≤ (12 * (N / P) * N ^ 2) * (q.factorial : ℝ) / ((1 - c) ^ (q + 1) * a ^ q) := hWbc_le
          _ = (12 * (q.factorial : ℝ) / (1 - c) ^ (q + 1)) * ((N ^ 3 / P) / a ^ q) := by field_simp
          _ ≤ (12 * (q.factorial : ℝ) / (1 - c) ^ (q + 1)) * (N ^ 3 / a ^ q) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdiv (by positivity)) (by positivity)
      -- Reuse reduced `W_prep` and `W_burn` moment bounds
      have hWp_red : ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖W_prep t‖ ≤
          (2 * C34 * (q.factorial : ℝ) / (b - c) ^ q + (q.factorial : ℝ)) * (N ^ 3 / a ^ q) := by
        have h1 : ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖W_prep t‖ ≤
            (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖U_prep t‖) +
            (N * P) * (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖k_prep t‖) := by
          calc _ ≤ ∫ t : ℝ, (|t| ^ q * Real.exp (c * a * |t|) * ‖U_prep t‖ +
                (N * P) * (|t| ^ q * Real.exp (c * a * |t|) * ‖k_prep t‖)) :=
                integral_mono hWp_q ((hUp_mom q).1.add ((hkprep_mom q).1.const_mul _)) fun t => by
                  have h' : ‖W_prep t‖ ≤ ‖U_prep t‖ + (N * P) * ‖k_prep t‖ :=
                    (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_smulRight_le' _ _).trans
                      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hFa (norm_nonneg _))))
                  have := mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ |t| ^ q * Real.exp (c * a * |t|))
                  linarith
            _ = _ := by rw [integral_add (hUp_mom q).1 ((hkprep_mom q).1.const_mul _), integral_const_mul]
        have hU1 : ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖U_prep t‖ ≤
            (2 * C34 * (q.factorial : ℝ) / (b - c) ^ q) * (N ^ 3 / a ^ q) := by
          calc _ ≤ (2 * C34 * (q.factorial : ℝ) / (b - c) ^ q) * ((N ^ 3 / √P) / a ^ q) :=
                (hUp_mom q).2.trans (le_of_eq (by rw [mul_pow]; ring))
            _ ≤ (2 * C34 * (q.factorial : ℝ) / (b - c) ^ q) * (N ^ 3 / a ^ q) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (div_le_self (by positivity) hsqrtP_ge1) (by positivity))
                  (by positivity)
        have hk1 : (N * P) * (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖k_prep t‖) ≤
            (q.factorial : ℝ) * (N ^ 3 / a ^ q) := by
          calc (N * P) * _ ≤ (N * P) * (N * (q.factorial : ℝ) / (P * a ^ q)) :=
                mul_le_mul_of_nonneg_left (hkprep_mom q).2 (by positivity)
            _ = (q.factorial : ℝ) * (N ^ 2 / a ^ q) := by field_simp
            _ ≤ (q.factorial : ℝ) * (N ^ 3 / a ^ q) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hN_pow 2 (by norm_num)) (by positivity)) (by positivity)
        linarith
      have hWb_red : ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖W_burn t‖ ≤
          (2 * C12 * Kcs * (q.factorial : ℝ) / (b - c) ^ q + (2 : ℝ) ^ (q + 2) * (q.factorial : ℝ)) *
            (N ^ 3 / a ^ q) := by
        have h1 : ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖W_burn t‖ ≤
            (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖U_burn t‖) +
            (N * P) * (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖k_burn t‖) := by
          calc _ ≤ ∫ t : ℝ, (|t| ^ q * Real.exp (c * a * |t|) * ‖U_burn t‖ +
                (N * P) * (|t| ^ q * Real.exp (c * a * |t|) * ‖k_burn t‖)) :=
                integral_mono hWb_q ((hUb_mom q).1.add (hkb_q.const_mul _)) fun t => by
                  have h' : ‖W_burn t‖ ≤ ‖U_burn t‖ + (N * P) * ‖k_burn t‖ :=
                    (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_smulRight_le' _ _).trans
                      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hFa (norm_nonneg _))))
                  have := mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ |t| ^ q * Real.exp (c * a * |t|))
                  linarith
            _ = _ := by rw [integral_add (hUb_mom q).1 (hkb_q.const_mul _), integral_const_mul]
        have hU1 : ∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖U_burn t‖ ≤
            (2 * C12 * Kcs * (q.factorial : ℝ) / (b - c) ^ q) * (N ^ 3 / a ^ q) :=
          (hUb_mom q).2.trans (le_of_eq (by rw [mul_pow]; ring))
        have hk1 : (N * P) * (∫ t : ℝ, |t| ^ q * Real.exp (c * a * |t|) * ‖k_burn t‖) ≤
            (2 : ℝ) ^ (q + 2) * (q.factorial : ℝ) * (N ^ 3 / a ^ q) := by
          calc (N * P) * _ ≤ (N * P) * ((2 : ℝ) ^ (q + 2) * N * (q.factorial : ℝ) / (P * a ^ q)) :=
                mul_le_mul_of_nonneg_left hkb_le (by positivity)
            _ = (2 : ℝ) ^ (q + 2) * (q.factorial : ℝ) * (N ^ 2 / a ^ q) := by field_simp
            _ ≤ (2 : ℝ) ^ (q + 2) * (q.factorial : ℝ) * (N ^ 3 / a ^ q) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hN_pow 2 (by norm_num)) (by positivity)) (by positivity)
        linarith
      calc _ ≤ ((2 * C34 + 2 * C12 * Kcs) * (q.factorial : ℝ) / (b - c) ^ q +
              (1 + (2 : ℝ) ^ (q + 2)) * (q.factorial : ℝ) +
              24 * (q.factorial : ℝ) / (1 - c) ^ (q + 1)) * (N ^ 3 / a ^ q) :=
            (add_le_add hWpf_split hWbf_split).trans
              ((add_le_add (add_le_add hWp_red hWpc1) (add_le_add hWb_red hWbc1)).trans (le_of_eq (by ring)))
        _ ≤ C_mom q * (N ^ 3 / a ^ q) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            unfold C_mom
            linarith [show 0 ≤ 4 * (q.factorial : ℝ) / (1 - c) ^ (q + 1) by positivity,
              show 28 * (q.factorial : ℝ) / (1 - c) ^ (q + 1) =
                24 * (q.factorial : ℝ) / (1 - c) ^ (q + 1) + 4 * (q.factorial : ℝ) / (1 - c) ^ (q + 1) by ring]
        _ = C_mom q * N ^ 3 / a ^ q := by ring

end AmbientKernelTheorem

end ThermoBlowup.Wave2

