/-
Copyright (c) 2026. All rights reserved.

**Lemma `centralgraphv4:adjoint` for the constructed family.**

For a row `ψ = (p, v)` of the realized coupled operator (`ψ(𝓛U) = λψ(U)` on the Hermite domain,
`ψ(g) = ⟨p, g₁⟩ + ⟨v, g₂⟩`, real densities), testing with `U = (u, 0)` and `U = (0, u)` gives the
adjoint equations (`row_adjoint_fuel`, `row_adjoint_thermal`)
`𝒜_ν*p = λp - (μ - E)p - ν⁻¹Ev = (λ - μ)p - Eς`, `𝒜₁*v = λv - ν⁻¹Fv + Fp = λv - Fς`,
`ς = -p + ν⁻¹v`. With `b² = ∫ mEς²` (the burning integral), `‖Eς‖ ≤ (sup √E)b` and
`‖Fς‖ ≤ (sup √E f)b`, where `E f² ≤ 10⁴(1 + C_q)²(a + 1)¹⁴P²` on the whole half-line
(`DirectHyp.Ef2_le`, equation `centralgraphv4:Ef2`: the cold interval, the logarithmic strip,
the hot side of the strip and the hot region). Lemma `centralgraphv4:free` (`free_adjoint_graph`)
then bounds `D*p`, `D*v`, `ax²p`, `ax²v` (`row_adjoint_graph`), and for the weak and the amplitude
rows of the constructed family (burning bounds `b_s ≤ N/P_*`, `b_amp ≤ Nμ`) all four are
`≤ N(a)` (`weak_adjoint_family`, `amp_adjoint_family`); `ψ(DU) = ⟨D*p, U₁⟩ + ⟨D*v, U₂⟩` on the
Hermite domain (`row_dil_pairing`), so `ψD` extends to a bounded functional with polynomial norm.
-/
import ThermoBlowup.FreeGraph
import ThermoBlowup.ActualW12
import ThermoBlowup.ActualB29
import ThermoBlowup.AmpF0

open MeasureTheory Set Filter Topology Real
open scoped ComplexConjugate

namespace ThermoBlowup

/-! ### `√E f ≤ N(a)P` on the whole half-line (equation `centralgraphv4:Ef2`) -/

lemma Ef2_strip_arith {a Cq P E f : ℝ} (ha : 0 ≤ a) (hCq : 0 ≤ Cq) (hE0 : 0 ≤ E)
    (hE : E ≤ P ^ 2 / 2) (hf0 : 0 ≤ f) (hf : f ≤ (1 + 100 * a) * (1 + Cq * a ^ 6)) :
    E * f ^ 2 ≤ 10 ^ 4 * (1 + Cq) ^ 2 * (a + 1) ^ 14 * P ^ 2 := by
  have hA6 : a ^ 6 ≤ (a + 1) ^ 6 := pow_le_pow_left₀ ha (by linarith) 6
  have hA61 : (1 : ℝ) ≤ (a + 1) ^ 6 := one_le_pow₀ (by linarith)
  have h1 : 1 + 100 * a ≤ 100 * (a + 1) := by linarith
  have h2 : 1 + Cq * a ^ 6 ≤ (1 + Cq) * (a + 1) ^ 6 := by
    have := mul_le_mul_of_nonneg_left hA6 hCq
    nlinarith
  have h3 : f ≤ 100 * (1 + Cq) * (a + 1) ^ 7 := by
    have := mul_le_mul h1 h2 (by positivity) (by positivity)
    calc f ≤ (1 + 100 * a) * (1 + Cq * a ^ 6) := hf
      _ ≤ 100 * (a + 1) * ((1 + Cq) * (a + 1) ^ 6) := this
      _ = 100 * (1 + Cq) * (a + 1) ^ 7 := by ring
  have h4 : f ^ 2 ≤ (100 * (1 + Cq) * (a + 1) ^ 7) ^ 2 := pow_le_pow_left₀ hf0 h3 2
  have h5 : E * f ^ 2 ≤ P ^ 2 / 2 * (100 * (1 + Cq) * (a + 1) ^ 7) ^ 2 :=
    mul_le_mul hE h4 (sq_nonneg _) (by positivity)
  have h6 : 0 ≤ P ^ 2 * (100 * (1 + Cq) * (a + 1) ^ 7) ^ 2 := by positivity
  calc E * f ^ 2 ≤ P ^ 2 / 2 * (100 * (1 + Cq) * (a + 1) ^ 7) ^ 2 := h5
    _ ≤ P ^ 2 * (100 * (1 + Cq) * (a + 1) ^ 7) ^ 2 := by linarith
    _ = 10 ^ 4 * (1 + Cq) ^ 2 * (a + 1) ^ 14 * P ^ 2 := by ring

lemma Ef2_big {a Cq P : ℝ} (ha : 0 ≤ a) (hCq : 0 ≤ Cq) (hP1 : 1 ≤ P) :
    10 ^ 4 * P ^ 2 ≤ 10 ^ 4 * (1 + Cq) ^ 2 * (a + 1) ^ 14 * P ^ 2 ∧
      Cq ≤ 10 ^ 4 * (1 + Cq) ^ 2 * (a + 1) ^ 14 * P ^ 2 := by
  have hA : (1 : ℝ) ≤ (a + 1) ^ 14 := one_le_pow₀ (by linarith)
  have hQ : (1 : ℝ) ≤ (1 + Cq) ^ 2 := by nlinarith
  have hP2 : (1 : ℝ) ≤ P ^ 2 := one_le_pow₀ hP1
  have h1 : (1 : ℝ) ≤ (1 + Cq) ^ 2 * (a + 1) ^ 14 := one_le_mul_of_one_le_of_one_le hQ hA
  constructor
  · have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 10 ^ 4 * P ^ 2)
    nlinarith
  · have h2 : (1 : ℝ) ≤ (1 + Cq) ^ 2 * (a + 1) ^ 14 * P ^ 2 :=
      one_le_mul_of_one_le_of_one_le h1 hP2
    have h3 : Cq ≤ (1 + Cq) ^ 2 := by nlinarith
    have h4 : (1 + Cq) ^ 2 ≤ (1 + Cq) ^ 2 * ((1 + Cq) ^ 2 * (a + 1) ^ 14 * P ^ 2) := by
      have := mul_le_mul_of_nonneg_left h2 (sq_nonneg (1 + Cq)); linarith
    have h5 : (1 + Cq) ^ 2 * ((1 + Cq) ^ 2 * (a + 1) ^ 14 * P ^ 2) ≤
        10 ^ 4 * (1 + Cq) ^ 2 * (a + 1) ^ 14 * P ^ 2 * (1 + Cq) ^ 2 := by nlinarith [sq_nonneg (1 + Cq)]
    nlinarith [sq_nonneg (1 + Cq), h2]

/-- **Equation `centralgraphv4:Ef2`**: under the profile hypotheses `DirectHyp`,
`E f² ≤ 10⁴(1 + C_q)²(a + 1)¹⁴P²` on the whole half-line (so `√E f ≤ 100(1 + C_q)(a + 1)⁷P`):
on the cold interval `E ≤ C_qP²P⁻¹⁰⁰` and `f ≤ P`; on the strip `f ≤ ϑ(η) + C_qa⁶(1 + |η|)/P`
with `ϑ(η) ≤ 1 + |η|`, `|η| ≤ 100 log P ≤ 100a`; on its hot side `f ≤ 23`; beyond `x = 2`,
`Ef ≤ 1/(1 + x)` and `f ≤ P(1 + x)`. -/
lemma DirectHyp.Ef2_le {a ν μ P c₀ Cq : ℝ} {E F f f' : ℝ → ℝ}
    (h : DirectHyp a ν μ P c₀ Cq E F f f') (hCq : 0 ≤ Cq) {x : ℝ} (hx : 0 ≤ x) :
    E x * f x ^ 2 ≤ 10 ^ 4 * (1 + Cq) ^ 2 * (a + 1) ^ 14 * P ^ 2 := by
  have hP := P_large h.ha h.hPa.1
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have ha0 : 0 ≤ a := by linarith [h.ha]
  have hlogP0 : 0 ≤ log P := Real.log_nonneg hP1
  have hlogPa : log P ≤ a := by
    have := Real.log_le_log hP0 h.hPa.2
    rwa [Real.log_exp] at this
  have hlog1 : 1 ≤ log P := by
    rw [Real.le_log_iff_exp_le hP0]
    have : exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  obtain ⟨hE0, hEle⟩ := h.hE x hx
  obtain ⟨hf0, hfle⟩ := h.henv x hx
  have hν2 := h.hν2
  have hEP : E x ≤ P ^ 2 / 2 := by
    have : ν * P ^ 2 / 2 ≤ P ^ 2 / 2 := by
      have := mul_le_mul_of_nonneg_right hν2.le (sq_nonneg P); linarith
    linarith
  obtain ⟨hBig1, hBig2⟩ := Ef2_big ha0 hCq hP1
  by_cases h2 : 2 ≤ x
  · -- the hot region
    have hEf := h.hH3iv x h2
    have hexp : exp (-(P / 50)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hx1 : 0 < 1 + x := by linarith
    have hEf1 : E x * f x ≤ 1 / (1 + x) := hEf.trans (div_le_div_of_nonneg_right hexp hx1.le)
    have hr : (1 + x) ^ (1 / 4 : ℝ) ≤ 1 + x := by
      have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 1 + x)
        (by norm_num : (1 / 4 : ℝ) ≤ 1)
      simpa using this
    have hf00 : 0 < f 0 := (h.henv 0 le_rfl).1
    have hfP : f x ≤ P * (1 + x) :=
      hfle.trans (mul_le_mul h.hf0 hr (by positivity) hP0.le)
    have hEf0 : 0 ≤ E x * f x := mul_nonneg hE0 hf0.le
    have hm : E x * f x ^ 2 ≤ P := by
      calc E x * f x ^ 2 = (E x * f x) * f x := by ring
        _ ≤ (1 / (1 + x)) * (P * (1 + x)) := mul_le_mul hEf1 hfP hf0.le (by positivity)
        _ = P := by field_simp
    have hPP : P ≤ P ^ 2 := by nlinarith
    linarith
  push_neg at h2
  by_cases hc : x ≤ 1 + (-(100 * log P) - c₀) / P
  · -- the cold interval
    have hmem : x ∈ Icc 0 (1 + (-(100 * log P) - c₀) / P) := ⟨hx, hc⟩
    have hEc := h.hH4 x hmem
    have hfP : f x ≤ P := (h.hfcold x hmem).trans h.hf0
    have hexp : exp (-(100 * log P)) * P ^ 4 ≤ 1 := by
      have e : P ^ 4 = exp (4 * log P) := by
        rw [show (4 : ℝ) * log P = log P + log P + log P + log P by ring, exp_add, exp_add,
          exp_add, exp_log hP0]
        ring
      rw [e, ← exp_add, Real.exp_le_one_iff]
      linarith
    have hf2 : f x ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ hf0.le hfP 2
    have hm : E x * f x ^ 2 ≤ Cq := by
      calc E x * f x ^ 2 ≤ (Cq * P ^ 2 * exp (-(100 * log P))) * P ^ 2 :=
            mul_le_mul hEc hf2 (sq_nonneg _) (by positivity)
        _ = Cq * (exp (-(100 * log P)) * P ^ 4) := by ring
        _ ≤ Cq * 1 := mul_le_mul_of_nonneg_left hexp hCq
        _ = Cq := mul_one _
    linarith
  push_neg at hc
  have hηlo : -(100 * log P) < c₀ + P * (x - 1) := by
    have h1 : (-(100 * log P) - c₀) / P < x - 1 := by linarith
    have h2 := (div_lt_iff₀ hP0).mp h1
    linarith
  by_cases h20 : 20 ≤ c₀ + P * (x - 1)
  · -- the hot side of the strip
    have hf23 := h.hH3iii x h20 h2.le
    have hexp : exp (-((c₀ + P * (x - 1) - 20) / 50)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have : 0 ≤ (c₀ + P * (x - 1) - 20) / 50 := div_nonneg (by linarith) (by norm_num)
        linarith)
    have hfx : f x ≤ 23 := by nlinarith
    have hm : E x * f x ^ 2 ≤ P ^ 2 / 2 * 23 ^ 2 :=
      mul_le_mul hEP (pow_le_pow_left₀ hf0.le hfx 2) (sq_nonneg _) (by positivity)
    nlinarith [sq_nonneg P]
  · -- the logarithmic strip
    push_neg at h20
    have habs : |c₀ + P * (x - 1)| ≤ 100 * log P := abs_le.mpr ⟨by linarith, by linarith⟩
    have hxη : 1 + (c₀ + P * (x - 1) - c₀) / P = x := by field_simp; ring
    have h2' := h.hH2 _ habs
    rw [hxη] at h2'
    have hft : |f x - innerTheta (c₀ + P * (x - 1))| ≤
        Cq * a ^ 6 / P * (1 + |c₀ + P * (x - 1)|) := by
      have := abs_nonneg (E x / (ν * P ^ 2) - innerQ (c₀ + P * (x - 1)))
      linarith
    have hth := innerTheta_le_one_add_abs (c₀ + P * (x - 1))
    have hη1 : 1 + |c₀ + P * (x - 1)| ≤ 1 + 100 * a := by linarith
    have hCa : Cq * a ^ 6 / P * (1 + |c₀ + P * (x - 1)|) ≤
        Cq * a ^ 6 * (1 + |c₀ + P * (x - 1)|) :=
      mul_le_mul_of_nonneg_right (div_le_self (by positivity) hP1) (by positivity)
    have hfx : f x ≤ (1 + 100 * a) * (1 + Cq * a ^ 6) := by
      have h1 : f x ≤ innerTheta (c₀ + P * (x - 1)) + Cq * a ^ 6 / P * (1 + |c₀ + P * (x - 1)|) := by
        linarith [le_abs_self (f x - innerTheta (c₀ + P * (x - 1)))]
      have h3 : (1 + |c₀ + P * (x - 1)|) * (1 + Cq * a ^ 6) ≤ (1 + 100 * a) * (1 + Cq * a ^ 6) :=
        mul_le_mul_of_nonneg_right hη1 (by positivity)
      nlinarith
    exact Ef2_strip_arith ha0 hCq hE0 hEP hf0.le hfx

/-! ### The adjoint equations of a row -/

section RowAdj

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

lemma freeOp_one (ha : 0 < a) (u : ouDomain ha) :
    freeOp ha (by norm_num : (1 : ℝ) / 2 ≤ 1) le_rfl u = ouGen ha u := by
  rw [freeOp_eq]
  simp

/-- **The fuel adjoint equation of a row**: `⟨𝒜_νu, p⟩ = ⟨u, λp - Vp - γv⟩` (from
`row_adjoint_eqs`, `𝒜_ν = T - M_V`). -/
lemma row_adjoint_fuel (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm β γ ρ : Mult)
    (ψ : 𝓗 × 𝓗 →L[ℂ] ℂ) (wu wv : 𝓗) (lam : ℝ)
    (hψe : ∀ U : (ouDomain ha).prod (ouDomain ha),
      ψ (coupledOp ha hν1 hν2 Vm β γ ρ U) = (lam : ℂ) * ψ (U : 𝓗 × 𝓗))
    (hrep : ∀ g : 𝓗 × 𝓗, ψ g = inner ℂ wu g.1 + inner ℂ wv g.2) (u : ouDomain ha) :
    inner ℂ (freeOp ha hν1 hν2 u) wu =
      inner ℂ (u : 𝓗) ((lam : ℂ) • wu - Vm.op wu - γ.op wv) := by
  have h := (row_adjoint_eqs ha hν1 hν2 Vm β γ ρ ψ (lam : ℂ) hψe hrep).1 u
  have e : commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound u =
      freeOp ha hν1 hν2 u + Vm.op (u : 𝓗) := rfl
  rw [e, inner_add_left, Complex.conj_ofReal] at h
  have h1 : inner ℂ (Vm.op (u : 𝓗)) wu = inner ℂ (u : 𝓗) (Vm.op wu) :=
    (inner_mulOp Vm.f Vm.meas Vm.K0 Vm.bound (u : 𝓗) wu).symm
  rw [h1] at h
  rw [sub_right_comm, inner_sub_right, ← h]
  ring

/-- **The thermal adjoint equation of a row**: `⟨𝒜₁u, v⟩ = ⟨u, λv - ρv - βp⟩`. -/
lemma row_adjoint_thermal (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm β γ ρ : Mult)
    (ψ : 𝓗 × 𝓗 →L[ℂ] ℂ) (wu wv : 𝓗) (lam : ℝ)
    (hψe : ∀ U : (ouDomain ha).prod (ouDomain ha),
      ψ (coupledOp ha hν1 hν2 Vm β γ ρ U) = (lam : ℂ) * ψ (U : 𝓗 × 𝓗))
    (hrep : ∀ g : 𝓗 × 𝓗, ψ g = inner ℂ wu g.1 + inner ℂ wv g.2) (u : ouDomain ha) :
    inner ℂ (ouGen ha u) wv =
      inner ℂ (u : 𝓗) ((lam : ℂ) • wv - ρ.op wv - β.op wu) := by
  have h := (row_adjoint_eqs ha hν1 hν2 Vm β γ ρ ψ (lam : ℂ) hψe hrep).2 u
  rwa [Complex.conj_ofReal] at h

/-- **`ψD` through `D*`**: `ψ(-x∂U₁, -x∂U₂) = ⟨D*p, U₁⟩ + ⟨D*v, U₂⟩` on the Hermite domain. -/
lemma row_dil_pairing (ha : 0 < a) (ψ : 𝓗 × 𝓗 →L[ℂ] ℂ) (wu wv : ouDomain ha)
    (hrep : ∀ g : 𝓗 × 𝓗, ψ g = inner ℂ (wu : 𝓗) g.1 + inner ℂ (wv : 𝓗) g.2)
    (U₁ U₂ : ouDomain ha) :
    ψ (-dilOp ha U₁, -dilOp ha U₂) =
      inner ℂ (DstarOp ha wu) (U₁ : 𝓗) + inner ℂ (DstarOp ha wv) (U₂ : 𝓗) := by
  have h1 : inner ℂ (wu : 𝓗) (-dilOp ha U₁) = inner ℂ (DstarOp ha wu) (U₁ : 𝓗) := by
    rw [← inner_conj_symm, DstarOp_adjoint, inner_conj_symm]
  have h2 : inner ℂ (wv : 𝓗) (-dilOp ha U₂) = inner ℂ (DstarOp ha wv) (U₂ : 𝓗) := by
    rw [← inner_conj_symm, DstarOp_adjoint, inner_conj_symm]
  rw [hrep]
  exact congrArg₂ (· + ·) h1 h2

/-- `Eς` and `Fς` as `L²` elements: the fuel right side minus `(λ - μ)p` is `-Eς`. -/
lemma fuel_rhs_ae (ha : 0 < a) (hν0 : 0 < ν) (P : CoupledProfile) (wu wv : ouDomain ha)
    (hwu : star (wu : 𝓗) = wu) (hwv : star (wv : 𝓗) = wv) (lam : ℝ) :
    ((((lam : ℂ) • (wu : 𝓗) - P.Vm.op (wu : 𝓗) - (P.Cm hν0).op (wv : 𝓗)) -
        ((lam - P.μ : ℝ) : ℂ) • (wu : 𝓗) : 𝓗) : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => ((-(P.E x) * (-(ouRep ha (wu : 𝓗) x).re + ν⁻¹ * (ouRep ha (wv : 𝓗) x).re) :
        ℝ) : ℂ) := by
  filter_upwards [Lp.coeFn_sub ((lam : ℂ) • (wu : 𝓗) - P.Vm.op (wu : 𝓗) -
      (P.Cm hν0).op (wv : 𝓗)) (((lam - P.μ : ℝ) : ℂ) • (wu : 𝓗)),
    Lp.coeFn_sub ((lam : ℂ) • (wu : 𝓗) - P.Vm.op (wu : 𝓗)) ((P.Cm hν0).op (wv : 𝓗)),
    Lp.coeFn_sub ((lam : ℂ) • (wu : 𝓗)) (P.Vm.op (wu : 𝓗)),
    Lp.coeFn_smul (lam : ℂ) (wu : 𝓗), Lp.coeFn_smul ((lam - P.μ : ℝ) : ℂ) (wu : 𝓗),
    P.Vm.op_ae (μ := ouMeasure a) (wu : 𝓗), (P.Cm hν0).op_ae (μ := ouMeasure a) (wv : 𝓗),
    real_rep ha wu hwu, real_rep ha wv hwv] with x h1 h2 h3 h4 h5 h6 h7 h8 h9
  rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.sub_apply, h4, h5, Pi.smul_apply,
    Pi.smul_apply, h6, h7, h8, h9]
  simp only [CoupledProfile.Vm, CoupledProfile.Cm, smul_eq_mul]
  push_cast
  ring

/-- The thermal right side minus `λv` is `-Fς`. -/
lemma thermal_rhs_ae (ha : 0 < a) (hν0 : 0 < ν) (P : CoupledProfile) (wu wv : ouDomain ha)
    (hwu : star (wu : 𝓗) = wu) (hwv : star (wv : 𝓗) = wv) (lam : ℝ) :
    ((((lam : ℂ) • (wv : 𝓗) - (P.Rm hν0).op (wv : 𝓗) - P.Bm.op (wu : 𝓗)) -
        (lam : ℂ) • (wv : 𝓗) : 𝓗) : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => ((-(P.F x) * (-(ouRep ha (wu : 𝓗) x).re + ν⁻¹ * (ouRep ha (wv : 𝓗) x).re) :
        ℝ) : ℂ) := by
  filter_upwards [Lp.coeFn_sub ((lam : ℂ) • (wv : 𝓗) - (P.Rm hν0).op (wv : 𝓗) -
      P.Bm.op (wu : 𝓗)) ((lam : ℂ) • (wv : 𝓗)),
    Lp.coeFn_sub ((lam : ℂ) • (wv : 𝓗) - (P.Rm hν0).op (wv : 𝓗)) (P.Bm.op (wu : 𝓗)),
    Lp.coeFn_sub ((lam : ℂ) • (wv : 𝓗)) ((P.Rm hν0).op (wv : 𝓗)),
    Lp.coeFn_smul (lam : ℂ) (wv : 𝓗),
    (P.Rm hν0).op_ae (μ := ouMeasure a) (wv : 𝓗), P.Bm.op_ae (μ := ouMeasure a) (wu : 𝓗),
    real_rep ha wu hwu, real_rep ha wv hwv] with x h1 h2 h3 h4 h6 h7 h8 h9
  rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.sub_apply, h4, Pi.smul_apply, h6, h7, h8, h9]
  simp only [CoupledProfile.Rm, CoupledProfile.Bm, smul_eq_mul]
  push_cast
  ring

/-- `‖Mς‖ ≤ c b` when `M² ≤ c²E` and `b² ≥ ∫ mEς²`. -/
lemma norm_burn_le (g : 𝓗) (M E s : ℝ → ℝ) {c B : ℝ} (hc : 0 ≤ c) (hB0 : 0 ≤ B)
    (hg : (g : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => ((-(M x) * s x : ℝ) : ℂ))
    (hM : ∀ x, 0 < x → M x ^ 2 ≤ c ^ 2 * E x)
    (hI : IntegrableOn (fun x => gw a x * E x * s x ^ 2) (Ioi 0))
    (hB : ∫ x in Ioi 0, gw a x * E x * s x ^ 2 ≤ B ^ 2) : ‖g‖ ≤ c * B := by
  have h1 := norm_sq_of_real_rep g hg
  have h2 : ∫ x in Ioi 0, gw a x * (-(M x) * s x) ^ 2 ≤
      ∫ x in Ioi 0, c ^ 2 * (gw a x * E x * s x ^ 2) := by
    refine integral_mono_of_nonneg
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ => ?_)
      (Integrable.const_mul hI (c ^ 2))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_)
    · have := gw_pos a x
      positivity
    · have hg0 := gw_pos a x
      have hMx := hM x hx
      calc gw a x * (-(M x) * s x) ^ 2 = gw a x * s x ^ 2 * M x ^ 2 := by ring
        _ ≤ gw a x * s x ^ 2 * (c ^ 2 * E x) :=
            mul_le_mul_of_nonneg_left hMx (by positivity)
        _ = c ^ 2 * (gw a x * E x * s x ^ 2) := by ring
  rw [integral_const_mul] at h2
  have h3 : ‖g‖ ^ 2 ≤ (c * B) ^ 2 := by
    rw [h1]
    calc ∫ x in Ioi 0, gw a x * (-(M x) * s x) ^ 2 ≤
          c ^ 2 * ∫ x in Ioi 0, gw a x * E x * s x ^ 2 := h2
      _ ≤ c ^ 2 * B ^ 2 := mul_le_mul_of_nonneg_left hB (sq_nonneg c)
      _ = (c * B) ^ 2 := by ring
  have h4 := norm_nonneg g
  have h5 : 0 ≤ c * B := mul_nonneg hc hB0
  nlinarith

/-- **Lemma `centralgraphv4:adjoint`, the row estimate.** For a real row `(p, v)` of the realized
coupled operator with `E ≤ c_E²`, `F² ≤ c_F²E` and `∫ mEς² ≤ b²`:
`‖D*p‖ ≤ 8N + (7/a)((|λ| + |μ|)N + c_Eb)`, `a‖x²p‖ ≤ 30N + (24/a)((|λ| + |μ|)N + c_Eb)`,
`‖D*v‖ ≤ 8N + (7/a)(|λ|N + c_Fb)`, `a‖x²v‖ ≤ 30N + (24/a)(|λ|N + c_Fb)` (`‖p‖, ‖v‖ ≤ N`). -/
theorem row_adjoint_graph (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (P : CoupledProfile)
    (ψ : 𝓗 × 𝓗 →L[ℂ] ℂ) (wu wv : ouDomain ha) (lam : ℝ)
    (hψe : ∀ U : (ouDomain ha).prod (ouDomain ha),
      ψ (coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
        (P.Rm (ν := ν) (by linarith)) U) = (lam : ℂ) * ψ (U : 𝓗 × 𝓗))
    (hrep : ∀ g : 𝓗 × 𝓗, ψ g = inner ℂ (wu : 𝓗) g.1 + inner ℂ (wv : 𝓗) g.2)
    (hwu : star (wu : 𝓗) = wu) (hwv : star (wv : 𝓗) = wv)
    {cE cF B Nψ : ℝ} (hcE : 0 ≤ cE) (hcF : 0 ≤ cF) (hB0 : 0 ≤ B)
    (hE : ∀ x, 0 < x → P.E x ≤ cE ^ 2) (hF : ∀ x, 0 < x → P.F x ^ 2 ≤ cF ^ 2 * P.E x)
    (hI : IntegrableOn (fun x => gw a x * P.E x *
      (-(ouRep ha (wu : 𝓗) x).re + ν⁻¹ * (ouRep ha (wv : 𝓗) x).re) ^ 2) (Ioi 0))
    (hB : ∫ x in Ioi 0, gw a x * P.E x *
      (-(ouRep ha (wu : 𝓗) x).re + ν⁻¹ * (ouRep ha (wv : 𝓗) x).re) ^ 2 ≤ B ^ 2)
    (hu : ‖(wu : 𝓗)‖ ≤ Nψ) (hv : ‖(wv : 𝓗)‖ ≤ Nψ) :
    ‖DstarOp ha wu‖ ≤ 8 * Nψ + 7 / a * ((|lam| + |P.μ|) * Nψ + cE * B) ∧
    ‖ax2Op ha wu‖ ≤ 30 * Nψ + 24 / a * ((|lam| + |P.μ|) * Nψ + cE * B) ∧
    ‖DstarOp ha wv‖ ≤ 8 * Nψ + 7 / a * (|lam| * Nψ + cF * B) ∧
    ‖ax2Op ha wv‖ ≤ 30 * Nψ + 24 / a * (|lam| * Nψ + cF * B) := by
  have hν0 : 0 < ν := by linarith
  have hadjU : ∀ u : ouDomain ha, inner ℂ (freeOp ha hν1 hν2.le u) (wu : 𝓗) =
      inner ℂ (u : 𝓗) ((lam : ℂ) • (wu : 𝓗) - P.Vm.op (wu : 𝓗) - (P.Cm hν0).op (wv : 𝓗)) :=
    row_adjoint_fuel ha hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0) ψ wu wv lam hψe hrep
  have hgU := norm_burn_le (a := a)
    ((((lam : ℂ) • (wu : 𝓗) - P.Vm.op (wu : 𝓗) - (P.Cm hν0).op (wv : 𝓗)) -
      ((lam - P.μ : ℝ) : ℂ) • (wu : 𝓗)))
    P.E P.E (fun x => -(ouRep ha (wu : 𝓗) x).re + ν⁻¹ * (ouRep ha (wv : 𝓗) x).re) hcE hB0
    (fuel_rhs_ae ha hν0 P wu wv hwu hwv lam)
    (fun x hx => by have h0 := P.hE0 x; have h1 := hE x hx; nlinarith) hI hB
  have hfU : ‖(lam : ℂ) • (wu : 𝓗) - P.Vm.op (wu : 𝓗) - (P.Cm hν0).op (wv : 𝓗)‖ ≤
      (|lam| + |P.μ|) * Nψ + cE * B := by
    set fU := (lam : ℂ) • (wu : 𝓗) - P.Vm.op (wu : 𝓗) - (P.Cm hν0).op (wv : 𝓗)
    have e : fU = ((lam - P.μ : ℝ) : ℂ) • (wu : 𝓗) + (fU - ((lam - P.μ : ℝ) : ℂ) • (wu : 𝓗)) := by
      abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |lam - P.μ| ≤ |lam| + |P.μ| := abs_sub _ _
    have h2 : |lam - P.μ| * ‖(wu : 𝓗)‖ ≤ (|lam| + |P.μ|) * Nψ :=
      mul_le_mul h1 hu (norm_nonneg _) (by positivity)
    linarith
  have hadjV : ∀ u : ouDomain ha, inner ℂ (freeOp ha (by norm_num : (1 : ℝ) / 2 ≤ 1) le_rfl u)
      (wv : 𝓗) = inner ℂ (u : 𝓗) ((lam : ℂ) • (wv : 𝓗) - (P.Rm hν0).op (wv : 𝓗) -
        P.Bm.op (wu : 𝓗)) := by
    intro u
    rw [freeOp_one]
    exact row_adjoint_thermal ha hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0) ψ wu wv lam hψe
      hrep u
  have hgV := norm_burn_le (a := a)
    ((((lam : ℂ) • (wv : 𝓗) - (P.Rm hν0).op (wv : 𝓗) - P.Bm.op (wu : 𝓗)) -
      (lam : ℂ) • (wv : 𝓗)))
    P.F P.E (fun x => -(ouRep ha (wu : 𝓗) x).re + ν⁻¹ * (ouRep ha (wv : 𝓗) x).re) hcF hB0
    (thermal_rhs_ae ha hν0 P wu wv hwu hwv lam) hF hI hB
  have hfV : ‖(lam : ℂ) • (wv : 𝓗) - (P.Rm hν0).op (wv : 𝓗) - P.Bm.op (wu : 𝓗)‖ ≤
      |lam| * Nψ + cF * B := by
    set fV := (lam : ℂ) • (wv : 𝓗) - (P.Rm hν0).op (wv : 𝓗) - P.Bm.op (wu : 𝓗)
    have e : fV = (lam : ℂ) • (wv : 𝓗) + (fV - (lam : ℂ) • (wv : 𝓗)) := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have h2 : |lam| * ‖(wv : 𝓗)‖ ≤ |lam| * Nψ := mul_le_mul_of_nonneg_left hv (abs_nonneg _)
    linarith
  obtain ⟨hwU, -, hDU, hXU⟩ := free_adjoint_graph ha hν1 hν2.le (wu : 𝓗) _ hadjU
  obtain ⟨hwV, -, hDV, hXV⟩ :=
    free_adjoint_graph ha (by norm_num : (1 : ℝ) / 2 ≤ 1) le_rfl (wv : 𝓗) _ hadjV
  have h7 : 0 ≤ 7 / a := by positivity
  have h24 : 0 ≤ 24 / a := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc ‖DstarOp ha wu‖ = ‖DstarOp ha ⟨(wu : 𝓗), hwU⟩‖ := rfl
      _ ≤ _ := hDU
      _ ≤ _ := by gcongr
  · calc ‖ax2Op ha wu‖ = ‖ax2Op ha ⟨(wu : 𝓗), hwU⟩‖ := rfl
      _ ≤ _ := hXU
      _ ≤ _ := by gcongr
  · calc ‖DstarOp ha wv‖ = ‖DstarOp ha ⟨(wv : 𝓗), hwV⟩‖ := rfl
      _ ≤ _ := hDV
      _ ≤ _ := by gcongr
  · calc ‖ax2Op ha wv‖ = ‖ax2Op ha ⟨(wv : 𝓗), hwV⟩‖ := rfl
      _ ≤ _ := hXV
      _ ≤ _ := by gcongr

end RowAdj

/-! ### The polynomial bounds for the weak and the amplitude rows -/

/-- The polynomial assembly of the four row estimates. -/
lemma adj_poly {a Nψ lam μ cEB cFB X1 X2 X3 X4 Kw C : ℝ} {n k : ℕ} (ha : 400 ≤ a)
    (hnk : n + 6 ≤ k) (hN0 : 0 ≤ Nψ) (hN : Nψ ≤ Kw * (a + 1) ^ n)
    (hlam : |lam| ≤ a) (hμ : |μ| ≤ 10 ^ 5 * (a + 1) ^ 6)
    (hE0 : 0 ≤ cEB) (hF0 : 0 ≤ cFB) (hE : cEB ≤ C * (a + 1) ^ k) (hF : cFB ≤ C * (a + 1) ^ k)
    (h1 : X1 ≤ 8 * Nψ + 7 / a * ((|lam| + |μ|) * Nψ + cEB))
    (h2 : X2 ≤ 30 * Nψ + 24 / a * ((|lam| + |μ|) * Nψ + cEB))
    (h3 : X3 ≤ 8 * Nψ + 7 / a * (|lam| * Nψ + cFB))
    (h4 : X4 ≤ 30 * Nψ + 24 / a * (|lam| * Nψ + cFB)) :
    X1 + X3 + X2 + X4 ≤ (10 ^ 6 * Kw + 4 * C) * (a + 1) ^ k := by
  have ha0 : 0 < a := by linarith
  have hA : (1 : ℝ) ≤ a + 1 := by linarith
  have hT0 : 0 ≤ (|lam| + |μ|) * Nψ := by positivity
  have hS0 : 0 ≤ |lam| * Nψ := by positivity
  have hd : ∀ c y : ℝ, c ≤ 24 → 0 ≤ c → 0 ≤ y → c / a * y ≤ y := fun c y hc hc0 hy => by
    have : c / a ≤ 1 := by rw [div_le_one ha0]; linarith
    have := mul_le_mul_of_nonneg_right this hy
    linarith
  have g1 := hd 7 _ (by norm_num) (by norm_num) (add_nonneg hT0 hE0)
  have g2 := hd 24 _ le_rfl (by norm_num) (add_nonneg hT0 hE0)
  have g3 := hd 7 _ (by norm_num) (by norm_num) (add_nonneg hS0 hF0)
  have g4 := hd 24 _ le_rfl (by norm_num) (add_nonneg hS0 hF0)
  have hSl : |lam| * Nψ ≤ (|lam| + |μ|) * Nψ :=
    mul_le_mul_of_nonneg_right (by linarith [abs_nonneg μ]) hN0
  have hsum : X1 + X3 + X2 + X4 ≤ 76 * Nψ + 4 * ((|lam| + |μ|) * Nψ) + 2 * cEB + 2 * cFB := by
    linarith
  have hKw : 0 ≤ Kw := by
    by_contra h
    push_neg at h
    have : Kw * (a + 1) ^ n < 0 := mul_neg_of_neg_of_pos h (by positivity)
    linarith
  have hpn : (a + 1) ^ n ≤ (a + 1) ^ k := pow_le_pow_right₀ hA (by omega)
  have hpn6 : (a + 1) ^ (n + 6) ≤ (a + 1) ^ k := pow_le_pow_right₀ hA hnk
  have ha6 : a ≤ (a + 1) ^ 6 := by
    have : a + 1 ≤ (a + 1) ^ 6 := le_self_pow₀ hA (by norm_num)
    linarith
  have hlm : |lam| + |μ| ≤ (1 + 10 ^ 5) * (a + 1) ^ 6 := by linarith
  have hT : (|lam| + |μ|) * Nψ ≤ (1 + 10 ^ 5) * Kw * (a + 1) ^ k := by
    calc (|lam| + |μ|) * Nψ ≤ ((1 + 10 ^ 5) * (a + 1) ^ 6) * (Kw * (a + 1) ^ n) :=
          mul_le_mul hlm hN hN0 (by positivity)
      _ = (1 + 10 ^ 5) * Kw * (a + 1) ^ (n + 6) := by ring
      _ ≤ (1 + 10 ^ 5) * Kw * (a + 1) ^ k := mul_le_mul_of_nonneg_left hpn6 (by positivity)
  have hN' : Nψ ≤ Kw * (a + 1) ^ k := hN.trans (mul_le_mul_of_nonneg_left hpn hKw)
  have hKA : 0 ≤ Kw * (a + 1) ^ k := by positivity
  have e : (10 ^ 6 * Kw + 4 * C) * (a + 1) ^ k =
      10 ^ 6 * (Kw * (a + 1) ^ k) + 4 * (C * (a + 1) ^ k) := by ring
  have e2 : (1 + 10 ^ 5) * Kw * (a + 1) ^ k = (1 + 10 ^ 5) * (Kw * (a + 1) ^ k) := by ring
  rw [e]
  rw [e2] at hT
  linarith

/-- `P_d ≤ 120a²P_*` and `P_dμ ≤ 10⁵a⁶` under `DirectHyp`. -/
lemma DirectHyp.scale_facts {a ν μ P c₀ Cq : ℝ} {E F f f' : ℝ → ℝ}
    (h : DirectHyp a ν μ P c₀ Cq E F f f') :
    P ≤ 120 * a ^ 2 * Pstar a ∧ 0 ≤ μ ∧ P * μ ≤ 10 ^ 5 * a ^ 6 ∧ μ ≤ 10 ^ 5 * a ^ 6 := by
  have hP := P_large h.ha h.hPa.1
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have ha1 : 1 ≤ a := by linarith [h.ha]
  have hν0 : 0 < ν := by linarith [h.hν1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := h.hm1.2
    have h2 := (Pstar_bounds ha1).1
    have hs : 1 ≤ √a := by rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt ha1
    have h3 : exp (a / 2) ≤ Pstar a := by nlinarith [exp_pos (a / 2)]
    have e : P = P * exp (-(a / 2)) * exp (a / 2) := by
      rw [mul_assoc, ← exp_add]; simp
    rw [e]
    calc P * exp (-(a / 2)) * exp (a / 2) ≤ 120 * a ^ 2 * exp (a / 2) :=
          mul_le_mul_of_nonneg_right h1 (exp_pos _).le
      _ ≤ 120 * a ^ 2 * Pstar a := mul_le_mul_of_nonneg_left h3 (by positivity)
  · have := h.hμ.1
    have : 0 ≤ P ^ (-(1 / ν)) / 10 ^ 5 := by positivity
    linarith
  · have h1 := h.hμ.2
    have h2 : P * P ^ (-(1 / ν)) ≤ 1 := by
      have e : P * P ^ (-(1 / ν)) = P ^ (1 + -(1 / ν)) := by
        rw [Real.rpow_add hP0, Real.rpow_one]
      rw [e]
      refine Real.rpow_le_one_of_one_le_of_nonpos hP1 ?_
      have : 1 ≤ 1 / ν := by rw [le_div_iff₀ hν0]; linarith [h.hν2]
      linarith
    calc P * μ ≤ P * (10 ^ 5 * a ^ 6 * P ^ (-(1 / ν))) := mul_le_mul_of_nonneg_left h1 hP0.le
      _ = 10 ^ 5 * a ^ 6 * (P * P ^ (-(1 / ν))) := by ring
      _ ≤ 10 ^ 5 * a ^ 6 * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 10 ^ 5 * a ^ 6 := mul_one _
  · have h1 := h.hμ.2
    have h2 : P ^ (-(1 / ν)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hP1 (by
        have : 0 ≤ 1 / ν := by positivity
        linarith)
    calc μ ≤ 10 ^ 5 * a ^ 6 * P ^ (-(1 / ν)) := h1
      _ ≤ 10 ^ 5 * a ^ 6 * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 10 ^ 5 * a ^ 6 := mul_one _

lemma le_one_add_abs_sq (x : ℝ) : x ≤ (1 + |x|) ^ 2 := by
  nlinarith [le_abs_self x, abs_nonneg x]

lemma burn_sq_le {Kb A : ℝ} (hA : 1 ≤ A) : Kb * A ≤ ((1 + |Kb|) * A) ^ 2 := by
  have h1 := le_one_add_abs_sq Kb
  have h2 : A ≤ A ^ 2 := by nlinarith
  have hA0 : 0 ≤ A := by linarith
  calc Kb * A ≤ (1 + |Kb|) ^ 2 * A := mul_le_mul_of_nonneg_right h1 hA0
    _ ≤ (1 + |Kb|) ^ 2 * A ^ 2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = ((1 + |Kb|) * A) ^ 2 := by ring

lemma const_le_mul {c d Cq Kb : ℝ} (hCq : 0 ≤ Cq) (hd : 0 ≤ d) (hcd : c ≤ d) :
    c * (1 + |Kb|) ≤ d * (1 + Cq) * (1 + |Kb|) := by
  have hd0 : c ≤ d * (1 + Cq) := by nlinarith [mul_nonneg hd hCq]
  exact mul_le_mul_of_nonneg_right hd0 (by positivity)

section Core

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- The multiplier bounds `E ≤ P_d²`, `F² ≤ (100(1 + C_q)(a + 1)⁷P_d)²E` of the profile. -/
lemma profile_mult_facts (P : CoupledProfile) {μ' Pd c₀ Cq : ℝ} {E F' f f' : ℝ → ℝ}
    (hH : DirectHyp a ν μ' Pd c₀ Cq E F' f f') (hCq : 0 ≤ Cq) (hPE : P.E = E)
    (hPF : ∀ x, 0 < x → P.F x = E x * f x) :
    (∀ x, 0 < x → P.E x ≤ Pd ^ 2) ∧
      ∀ x, 0 < x → P.F x ^ 2 ≤ (100 * (1 + Cq) * (a + 1) ^ 7 * Pd) ^ 2 * P.E x := by
  constructor
  · intro x hx
    rw [hPE]
    have h1 := (hH.hE x hx.le).2
    have hν2 := hH.hν2
    have : ν * Pd ^ 2 / 2 ≤ Pd ^ 2 := by
      have := mul_le_mul_of_nonneg_right hν2.le (sq_nonneg Pd); nlinarith [sq_nonneg Pd]
    linarith
  · intro x hx
    rw [hPF x hx, hPE]
    have h1 := hH.Ef2_le hCq hx.le
    have hE0 := (hH.hE x hx.le).1
    calc (E x * f x) ^ 2 = E x * (E x * f x ^ 2) := by ring
      _ ≤ E x * (10 ^ 4 * (1 + Cq) ^ 2 * (a + 1) ^ 14 * Pd ^ 2) := mul_le_mul_of_nonneg_left h1 hE0
      _ = (100 * (1 + Cq) * (a + 1) ^ 7 * Pd) ^ 2 * E x := by ring

/-- **The weak-row estimate** with the burning bound `b² ≤ K_b(a + 1)^{k_b}/P_*²`. -/
theorem weak_adjoint_core (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (P : CoupledProfile)
    (ψ : 𝓗 × 𝓗 →L[ℂ] ℂ) (wu wv : ouDomain ha) (lam : ℝ)
    (hψe : ∀ U : (ouDomain ha).prod (ouDomain ha),
      ψ (coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
        (P.Rm (ν := ν) (by linarith)) U) = (lam : ℂ) * ψ (U : 𝓗 × 𝓗))
    (hrep : ∀ g : 𝓗 × 𝓗, ψ g = inner ℂ (wu : 𝓗) g.1 + inner ℂ (wv : 𝓗) g.2)
    (hwu : star (wu : 𝓗) = wu) (hwv : star (wv : 𝓗) = wv)
    {μ' Pd c₀ Cq Kw Kb : ℝ} {kb : ℕ} {E F' f f' : ℝ → ℝ}
    (hH : DirectHyp a ν μ' Pd c₀ Cq E F' f f') (hCq : 0 ≤ Cq) (hPE : P.E = E)
    (hPF : ∀ x, 0 < x → P.F x = E x * f x) (hPμ : P.μ = μ') (hlam : |lam| ≤ a / 16)
    (hψn : ‖ψ‖ ≤ Kw * (a + 1) ^ 18)
    (hI : IntegrableOn (fun x => gw a x * P.E x *
      (-(ouRep ha (wu : 𝓗) x).re + ν⁻¹ * (ouRep ha (wv : 𝓗) x).re) ^ 2) (Ioi 0))
    (hB : ∫ x in Ioi 0, gw a x * P.E x *
      (-(ouRep ha (wu : 𝓗) x).re + ν⁻¹ * (ouRep ha (wv : 𝓗) x).re) ^ 2 ≤
        Kb * (a + 1) ^ kb / Pstar a ^ 2) :
    ‖DstarOp ha wu‖ + ‖DstarOp ha wv‖ + ‖ax2Op ha wu‖ + ‖ax2Op ha wv‖ ≤
      (10 ^ 6 * Kw + 4 * (12000 * (1 + Cq) * (1 + |Kb|))) * (a + 1) ^ (kb + 24) := by
  have ha4 : 400 ≤ a := hH.ha
  have hA : (1 : ℝ) ≤ a + 1 := by linarith
  have hPd := P_large hH.ha hH.hPa.1
  have hPd0 : 0 < Pd := by linarith
  have hPs : 0 < Pstar a := Pstar_pos ha
  obtain ⟨hr, hμ0, -, hμle⟩ := hH.scale_facts
  obtain ⟨hEm, hFm⟩ := profile_mult_facts P hH hCq hPE hPF
  obtain ⟨hu, hv⟩ := density_norm_le ψ (wu : 𝓗) (wv : 𝓗) hrep
  set B := (1 + |Kb|) * (a + 1) ^ kb / Pstar a with hBdef
  have hB0 : 0 ≤ B := by positivity
  have hB2 : ∫ x in Ioi 0, gw a x * P.E x *
      (-(ouRep ha (wu : 𝓗) x).re + ν⁻¹ * (ouRep ha (wv : 𝓗) x).re) ^ 2 ≤ B ^ 2 := by
    refine hB.trans ?_
    rw [hBdef, div_pow]
    exact div_le_div_of_nonneg_right (burn_sq_le (one_le_pow₀ hA)) (by positivity)
  have hcF : 0 ≤ 100 * (1 + Cq) * (a + 1) ^ 7 * Pd := by positivity
  obtain ⟨h1, h2, h3, h4⟩ := row_adjoint_graph ha hν1 hν2 P ψ wu wv lam hψe hrep hwu hwv
    hPd0.le hcF hB0 hEm hFm hI hB2 hu hv
  clear hI hB hB2 hψe hrep hEm hFm hu hv
  -- `c_E b ≤ 120(1 + |K_b|)(a + 1)^{k_b + 2}`
  have hEB : Pd * B ≤ 120 * (1 + |Kb|) * (a + 1) ^ (kb + 2) := by
    rw [hBdef]
    have e : Pd * ((1 + |Kb|) * (a + 1) ^ kb / Pstar a) =
        Pd / Pstar a * ((1 + |Kb|) * (a + 1) ^ kb) := by ring
    rw [e]
    have hq : Pd / Pstar a ≤ 120 * (a + 1) ^ 2 := by
      rw [div_le_iff₀ hPs]
      have : 120 * a ^ 2 * Pstar a ≤ 120 * (a + 1) ^ 2 * Pstar a := by
        have h2 : a ^ 2 ≤ (a + 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        exact mul_le_mul_of_nonneg_right (by linarith) hPs.le
      linarith
    calc Pd / Pstar a * ((1 + |Kb|) * (a + 1) ^ kb) ≤
          120 * (a + 1) ^ 2 * ((1 + |Kb|) * (a + 1) ^ kb) :=
          mul_le_mul_of_nonneg_right hq (by positivity)
      _ = 120 * (1 + |Kb|) * (a + 1) ^ (kb + 2) := by ring
  have hFB : 100 * (1 + Cq) * (a + 1) ^ 7 * Pd * B ≤
      12000 * (1 + Cq) * (1 + |Kb|) * (a + 1) ^ (kb + 9) := by
    have e : 100 * (1 + Cq) * (a + 1) ^ 7 * Pd * B = 100 * (1 + Cq) * (a + 1) ^ 7 * (Pd * B) := by
      ring
    rw [e]
    calc 100 * (1 + Cq) * (a + 1) ^ 7 * (Pd * B) ≤
          100 * (1 + Cq) * (a + 1) ^ 7 * (120 * (1 + |Kb|) * (a + 1) ^ (kb + 2)) :=
          mul_le_mul_of_nonneg_left hEB (by positivity)
      _ = 12000 * (1 + Cq) * (1 + |Kb|) * (a + 1) ^ (kb + 9) := by ring
  have hC : 0 ≤ 12000 * (1 + Cq) * (1 + |Kb|) := by positivity
  have hEB' : Pd * B ≤ 12000 * (1 + Cq) * (1 + |Kb|) * (a + 1) ^ (kb + 24) := by
    have hp : (a + 1) ^ (kb + 2) ≤ (a + 1) ^ (kb + 24) := pow_le_pow_right₀ hA (by omega)
    have h1' : 120 * (1 + |Kb|) ≤ 12000 * (1 + Cq) * (1 + |Kb|) := const_le_mul hCq (by norm_num) (by norm_num)
    calc Pd * B ≤ 120 * (1 + |Kb|) * (a + 1) ^ (kb + 2) := hEB
      _ ≤ 12000 * (1 + Cq) * (1 + |Kb|) * (a + 1) ^ (kb + 24) :=
          mul_le_mul h1' hp (by positivity) hC
  have hFB' : 100 * (1 + Cq) * (a + 1) ^ 7 * Pd * B ≤
      12000 * (1 + Cq) * (1 + |Kb|) * (a + 1) ^ (kb + 24) := by
    have hp : (a + 1) ^ (kb + 9) ≤ (a + 1) ^ (kb + 24) := pow_le_pow_right₀ hA (by omega)
    exact hFB.trans (mul_le_mul_of_nonneg_left hp hC)
  have hlam' : |lam| ≤ a := by linarith
  have hμ' : |P.μ| ≤ 10 ^ 5 * (a + 1) ^ 6 := by
    rw [hPμ, abs_of_nonneg hμ0]
    have : a ^ 6 ≤ (a + 1) ^ 6 := pow_le_pow_left₀ (by linarith) (by linarith) 6
    linarith
  exact adj_poly (n := 18) ha4 (by omega) (norm_nonneg ψ) hψn hlam' hμ'
    (by positivity) (by positivity) hEB' hFB' h1 h2 h3 h4

/-- **The amplitude-row estimate** with the burning bound `b² ≤ K_b(a + 1)^kμ²`. -/
theorem amp_adjoint_core (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (P : CoupledProfile)
    (ψ : 𝓗 × 𝓗 →L[ℂ] ℂ) (wu wv : ouDomain ha) (lam : ℝ)
    (hψe : ∀ U : (ouDomain ha).prod (ouDomain ha),
      ψ (coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
        (P.Rm (ν := ν) (by linarith)) U) = (lam : ℂ) * ψ (U : 𝓗 × 𝓗))
    (hrep : ∀ g : 𝓗 × 𝓗, ψ g = inner ℂ (wu : 𝓗) g.1 + inner ℂ (wv : 𝓗) g.2)
    (hwu : star (wu : 𝓗) = wu) (hwv : star (wv : 𝓗) = wv)
    {μ' Pd c₀ Cq KN Kb : ℝ} {k : ℕ} {E F' f f' : ℝ → ℝ}
    (hH : DirectHyp a ν μ' Pd c₀ Cq E F' f f') (hCq : 0 ≤ Cq) (hPE : P.E = E)
    (hPF : ∀ x, 0 < x → P.F x = E x * f x) (hPμ : P.μ = μ') (hlam : |lam| ≤ a / 16)
    (hψn : ‖ψ‖ ≤ KN * (a + 1) ^ 19)
    (hI : IntegrableOn (fun x => gw a x * P.E x *
      (-(ouRep ha (wu : 𝓗) x).re + ν⁻¹ * (ouRep ha (wv : 𝓗) x).re) ^ 2) (Ioi 0))
    (hB : ∫ x in Ioi 0, gw a x * P.E x *
      (-(ouRep ha (wu : 𝓗) x).re + ν⁻¹ * (ouRep ha (wv : 𝓗) x).re) ^ 2 ≤
        Kb * (a + 1) ^ k * μ' ^ 2) :
    ‖DstarOp ha wu‖ + ‖DstarOp ha wv‖ + ‖ax2Op ha wu‖ + ‖ax2Op ha wv‖ ≤
      (10 ^ 6 * KN + 4 * (10 ^ 7 * (1 + Cq) * (1 + |Kb|))) * (a + 1) ^ (k + 25) := by
  have ha4 : 400 ≤ a := hH.ha
  have hA : (1 : ℝ) ≤ a + 1 := by linarith
  have hPd := P_large hH.ha hH.hPa.1
  have hPd0 : 0 < Pd := by linarith
  obtain ⟨-, hμ0, hPμle, hμle⟩ := hH.scale_facts
  obtain ⟨hEm, hFm⟩ := profile_mult_facts P hH hCq hPE hPF
  obtain ⟨hu, hv⟩ := density_norm_le ψ (wu : 𝓗) (wv : 𝓗) hrep
  set B := (1 + |Kb|) * (a + 1) ^ k * μ' with hBdef
  have hB0 : 0 ≤ B := by positivity
  have hB2 : ∫ x in Ioi 0, gw a x * P.E x *
      (-(ouRep ha (wu : 𝓗) x).re + ν⁻¹ * (ouRep ha (wv : 𝓗) x).re) ^ 2 ≤ B ^ 2 := by
    refine hB.trans ?_
    rw [hBdef]
    have h4 : Kb * (a + 1) ^ k ≤ ((1 + |Kb|) * (a + 1) ^ k) ^ 2 := burn_sq_le (one_le_pow₀ hA)
    calc Kb * (a + 1) ^ k * μ' ^ 2 ≤ ((1 + |Kb|) * (a + 1) ^ k) ^ 2 * μ' ^ 2 :=
          mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
      _ = ((1 + |Kb|) * (a + 1) ^ k * μ') ^ 2 := by ring
  have hcF : 0 ≤ 100 * (1 + Cq) * (a + 1) ^ 7 * Pd := by positivity
  obtain ⟨h1, h2, h3, h4⟩ := row_adjoint_graph ha hν1 hν2 P ψ wu wv lam hψe hrep hwu hwv
    hPd0.le hcF hB0 hEm hFm hI hB2 hu hv
  clear hI hB hB2 hψe hrep hEm hFm hu hv
  have h6 : a ^ 6 ≤ (a + 1) ^ 6 := pow_le_pow_left₀ (by linarith) (by linarith) 6
  -- `c_E b = P_dμ(1 + |K_b|)(a + 1)^k ≤ 10⁵(1 + |K_b|)(a + 1)^{k + 6}`
  have hEB : Pd * B ≤ 10 ^ 5 * (1 + |Kb|) * (a + 1) ^ (k + 6) := by
    rw [hBdef]
    have e : Pd * ((1 + |Kb|) * (a + 1) ^ k * μ') = Pd * μ' * ((1 + |Kb|) * (a + 1) ^ k) := by
      ring
    rw [e]
    have hq : Pd * μ' ≤ 10 ^ 5 * (a + 1) ^ 6 := by linarith
    calc Pd * μ' * ((1 + |Kb|) * (a + 1) ^ k) ≤ 10 ^ 5 * (a + 1) ^ 6 * ((1 + |Kb|) * (a + 1) ^ k) :=
          mul_le_mul_of_nonneg_right hq (by positivity)
      _ = 10 ^ 5 * (1 + |Kb|) * (a + 1) ^ (k + 6) := by ring
  have hC : 0 ≤ 10 ^ 7 * (1 + Cq) * (1 + |Kb|) := by positivity
  have hFB : 100 * (1 + Cq) * (a + 1) ^ 7 * Pd * B ≤
      10 ^ 7 * (1 + Cq) * (1 + |Kb|) * (a + 1) ^ (k + 25) := by
    have e : 100 * (1 + Cq) * (a + 1) ^ 7 * Pd * B = 100 * (1 + Cq) * (a + 1) ^ 7 * (Pd * B) := by
      ring
    rw [e]
    have hp : (a + 1) ^ (k + 13) ≤ (a + 1) ^ (k + 25) := pow_le_pow_right₀ hA (by omega)
    calc 100 * (1 + Cq) * (a + 1) ^ 7 * (Pd * B) ≤
          100 * (1 + Cq) * (a + 1) ^ 7 * (10 ^ 5 * (1 + |Kb|) * (a + 1) ^ (k + 6)) :=
          mul_le_mul_of_nonneg_left hEB (by positivity)
      _ = 10 ^ 7 * (1 + Cq) * (1 + |Kb|) * (a + 1) ^ (k + 13) := by ring
      _ ≤ 10 ^ 7 * (1 + Cq) * (1 + |Kb|) * (a + 1) ^ (k + 25) := mul_le_mul_of_nonneg_left hp hC
  have hEB' : Pd * B ≤ 10 ^ 7 * (1 + Cq) * (1 + |Kb|) * (a + 1) ^ (k + 25) := by
    have hp : (a + 1) ^ (k + 6) ≤ (a + 1) ^ (k + 25) := pow_le_pow_right₀ hA (by omega)
    have h1' : 10 ^ 5 * (1 + |Kb|) ≤ 10 ^ 7 * (1 + Cq) * (1 + |Kb|) :=
      const_le_mul hCq (by norm_num) (by norm_num)
    calc Pd * B ≤ 10 ^ 5 * (1 + |Kb|) * (a + 1) ^ (k + 6) := hEB
      _ ≤ 10 ^ 7 * (1 + Cq) * (1 + |Kb|) * (a + 1) ^ (k + 25) :=
          mul_le_mul h1' hp (by positivity) hC
  have hlam' : |lam| ≤ a := by linarith
  have hμ' : |P.μ| ≤ 10 ^ 5 * (a + 1) ^ 6 := by
    rw [hPμ, abs_of_nonneg hμ0]
    linarith
  exact adj_poly (n := 19) ha4 (by omega) (norm_nonneg ψ) hψn hlam' hμ'
    (by positivity) (by positivity) hEB' hFB h1 h2 h3 h4

end Core

/-! ### The constructed family -/

variable {K K' : ℝ → ℝ → ℝ}

/-- **Lemma `centralgraphv4:adjoint` for the weak row of the constructed family**: for all large
`β`, the weak row `(p, v)` has `‖D*p‖ + ‖D*v‖ + a‖x²p‖ + a‖x²v‖ ≤ K_g(a + 1)^{k_g}`, and
`ψ(DU) = ⟨D*p, U₁⟩ + ⟨D*v, U₂⟩` on the Hermite domain. -/
theorem weak_adjoint_family (hF : ColdFamily K K') {ν N₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hN₀ : pocketN0 ≤ N₀) :
    ∃ Kg : ℝ, 0 ≤ Kg ∧ ∃ kg : ℕ, ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile) (lamS : ℝ)
        (φ : (ouDomain ha).prod (ouDomain ha))
        (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ) (wu wv : ouDomain ha),
        WeakRowData K K' ν N₀ β hν1 hν2 ha P lamS φ ψ wu wv ∧
        ‖DstarOp ha wu‖ + ‖DstarOp ha wv‖ + ‖ax2Op ha wu‖ + ‖ax2Op ha wv‖ ≤
          Kg * ((mZero K K' β ν).2.2.2.1 + 1) ^ kg ∧
        ∀ U₁ U₂ : ouDomain ha, ψ (-dilOp ha U₁, -dilOp ha U₂) =
          inner ℂ (DstarOp ha wu) (U₁ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) +
            inner ℂ (DstarOp ha wv) (U₂ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) := by
  obtain ⟨Cq, hCq, Kw, hKw, Kb, Kn, kb, kn, β₀, hW⟩ := weak_row_family hF hν1 hν2 hN₀
  refine ⟨10 ^ 6 * Kw + 4 * (12000 * (1 + Cq) * (1 + |Kb|)), by positivity, kb + 24, β₀,
    fun β hβ => ?_⟩
  obtain ⟨ha, P, lamS, φ, ψ, wu, wv, Pd, D, hψn, -, hH, hI, hB, -⟩ := hW β hβ
  refine ⟨ha, P, lamS, φ, ψ, wu, wv, D, ?_, fun U₁ U₂ => row_dil_pairing ha ψ wu wv D.hrep U₁ U₂⟩
  exact weak_adjoint_core ha hν1 hν2 P ψ wu wv lamS D.hψe D.hrep D.hwu D.hwv hH hCq.le D.hPE
    (fun x hx => by rw [D.hPF x, max_eq_left hx.le]) D.hPμ D.hlam hψn hI hB

/-- **Lemma `centralgraphv4:adjoint` for the amplitude row of the constructed family**: for all
large `β`, the amplitude row `(p, v)` (`λ_amp > 0`) has
`‖D*p‖ + ‖D*v‖ + a‖x²p‖ + a‖x²v‖ ≤ K_g(a + 1)^{k_g}`, and `ψ(DU) = ⟨D*p, U₁⟩ + ⟨D*v, U₂⟩`. -/
theorem amp_adjoint_family (hF : ColdFamily K K') {ν N₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hN₀ : pocketN0 ≤ N₀) :
    ∃ Kg : ℝ, 0 ≤ Kg ∧ ∃ kg : ℕ, ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile) (lamA : ℝ)
        (φ : (ouDomain ha).prod (ouDomain ha))
        (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ) (wu wv : ouDomain ha),
        AmpRowData K K' ν N₀ β hν1 hν2 ha P lamA φ ψ wu wv ∧ 0 < lamA ∧
        ‖DstarOp ha wu‖ + ‖DstarOp ha wv‖ + ‖ax2Op ha wu‖ + ‖ax2Op ha wv‖ ≤
          Kg * ((mZero K K' β ν).2.2.2.1 + 1) ^ kg ∧
        ∀ U₁ U₂ : ouDomain ha, ψ (-dilOp ha U₁, -dilOp ha U₂) =
          inner ℂ (DstarOp ha wu) (U₁ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) +
            inner ℂ (DstarOp ha wv) (U₂ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) := by
  have hν0 : 0 < ν := by linarith
  obtain ⟨KN, hKN, β₁, h1⟩ := amp_F0_family hF hν1 hν2 hN₀ (ε := 1) one_pos
  obtain ⟨Kb, k, β₂, h2⟩ := amp_burning_family (N₀ := N₀) hF hν1 hν2 3 KN
  obtain ⟨Cq, hCq, βH, hH⟩ := directHyp_family hF
  refine ⟨10 ^ 6 * KN + 4 * (10 ^ 7 * (1 + Cq) * (1 + |Kb|)), by positivity, k + 25,
    max β₁ (max β₂ βH), fun β hβ => ?_⟩
  have hβ1 : β₁ ≤ β := le_trans (le_max_left _ _) hβ
  have hβ2 : β₂ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have hβH : βH ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
  obtain ⟨ha, P, lamA, φ, ψ, wu, wv, D, hψn, hratio, hpos, -⟩ := h1 β hβ1
  obtain ⟨Pd, hHd⟩ := hH β hβH ν hν1 hν2
  have hPd := P_large hHd.ha hHd.hPa.1
  have hμ0 : 0 < famMu K K' ν β := by
    have h := hHd.hμ.1
    have : 0 < Pd ^ (-(1 / ν)) / 10 ^ 5 := by
      have := Real.rpow_pos_of_pos (show (0 : ℝ) < Pd by linarith) (-(1 / ν))
      positivity
    linarith
  have hlam3 : |lamA| ≤ 3 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 21 * famMu K K' ν β := by
    have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith
    have hr : lamA / famMu K K' ν β ≤ 3 := by
      have := (abs_le.mp hratio).2
      linarith
    have hl : lamA ≤ 3 * famMu K K' ν β := by rwa [div_le_iff₀ hμ0] at hr
    have hA21 : (1 : ℝ) ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ 21 := one_le_pow₀ (by linarith)
    rw [abs_of_pos hpos]
    calc lamA ≤ 3 * famMu K K' ν β := hl
      _ = 3 * 1 * famMu K K' ν β := by ring
      _ ≤ 3 * ((mZero K K' β ν).2.2.2.1 + 1) ^ 21 * famMu K K' ν β :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA21 (by norm_num)) hμ0.le
  obtain ⟨hI, hB⟩ := h2 β hβ2 ha P lamA φ ψ wu wv D hψn hlam3
  refine ⟨ha, P, lamA, φ, ψ, wu, wv, D, hpos, ?_,
    fun U₁ U₂ => row_dil_pairing ha ψ wu wv D.hrep U₁ U₂⟩
  exact amp_adjoint_core ha hν1 hν2 P ψ wu wv lamA D.hψe D.hrep D.hwu D.hwv hHd hCq.le D.hPE
    (fun x hx => by rw [D.hPF x, max_eq_left hx.le]) D.hPμ D.hlam hψn hI hB

end ThermoBlowup
