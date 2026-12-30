/-
Copyright (c) 2026. All rights reserved.

# Track EVIIC (File 4): Proofs of `rc9:fastloc` (#63), `rc9:fast` (#64), and `rc9:relfour` (#66)

* `rc9_fastloc_of` (`#63`): proves `rc9_fastloc_statement'` chaining `rc9_Qfree_of` (`DynVIIC3`),
  `uc8_fastcol_statement'`, `FastLocalization.fastloc_cold_exp`, `FastLocDeriv.fastloc_cold_deriv`,
  `FastLocHot.fastloc_hot_values`, `FastLocHot.flux_deriv_bound`, and `Need.FastLocInputs`.
* `rc9_fast_of` (`#64`): proves `rc9_fast_statement'` chaining `rc9_layer_proved'` (`DynVIIC2`),
  `rc9_Qfree_of` (`DynVIIC3`), `rc9_fastloc_of`, `uc8_fastcol_statement'`,
  `TubeChains.fast_remainder`, and `Need.FastFaInputs`.
* `rc9_relfour_of` (`#66`): proves `rc9_relfour_statement'` chaining `rc9_frames_of` (`DynVIIC3`),
  `rc9_fast_of`, `rc9_amp_of` (`DynVIIC3`), `BootstrapBounds.relfour_bound`,
  `BootstrapBounds.relfour_cold`, `ODEComparison` (via local `relative_fuel_bound'`),
  `InnerProfile`, and `Need.RelFourInputs`.
-/
import ThermoBlowup.DynVIIC3
import ThermoBlowup.FastLocHot
import ThermoBlowup.TubeChains
import ThermoBlowup.BootstrapBounds
import ThermoBlowup.ODEComparison

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup.Dyn.VIIC

/-! ### Shared helpers -/

private lemma mul_rpow_eq {P y : ℝ} (hP : 0 < P) : P * P ^ y = P ^ (1 + y) := by
  rw [Real.rpow_add hP, Real.rpow_one]

private lemma rpow_mul_eq {P y : ℝ} (hP : 0 < P) : P ^ y * P = P ^ (y + 1) := by
  rw [Real.rpow_add hP, Real.rpow_one]

/-- Build a valid `CutsData` with fixed `H = 6` and arbitrary `(K, Kin, M)` satisfying the
`CutsData` hierarchy. Since `ProfileHypH1_H9` depends only on `C.K`, this allows invoking both
`rc9_Qfree_statement'` and `uc8_fastcol_statement'` at any `C` whose `C.K` is large enough,
without constraining `C.M` or `C.Kin`. -/
noncomputable def cutsDataWithKKinM (K Kin M : ℝ)
    (hKin : 146 ≤ Kin) (hM : max 149 (Kin + 3) ≤ M)
    (hK : max (8 * (Kin + |innerC0| + 1) + 2) (4 * (M + 1) + 3 * |innerC0| + 1) ≤ K) : CutsData where
  H := 6
  Jsp := 4
  H0 := 8
  Xc := 7
  Jf := 6
  Kf := 1
  kL := 5
  kR := 6
  K0 := 5
  K1 := 6
  Kh := 5
  Kg := 6
  Kc := 1
  Kin := Kin
  M := M
  Kout := 8 * (Kin + |innerC0| + 1)
  K := K
  R := 1
  Kminus := 1
  Kplus := 1
  hH := le_rfl
  hJsp := le_rfl
  hH0 := le_rfl
  hXc_pos := by norm_num
  hXc_sq := by norm_num
  hJf := le_rfl
  hKf := by norm_num
  hkL := by norm_num
  hkLR := by norm_num
  hK0 := by norm_num
  hK01 := by norm_num
  hKh := by norm_num
  hKhg := by norm_num
  hKc := by norm_num
  hKin_gt_K1 := by linarith
  hKin_gt_Kg := by linarith
  hKin_gt_kR := by linarith
  hKin_gt_prof := by linarith
  hM_pos := by linarith [le_max_left (149 : ℝ) (Kin + 3)]
  hM_gt_Kin := by linarith [le_max_right (149 : ℝ) (Kin + 3)]
  hM_gt_Kc := by linarith [le_max_left (149 : ℝ) (Kin + 3)]
  hKout_eq := rfl
  hK_ge_out := (le_max_left _ _).trans hK
  hK_ge_M := (le_max_right _ _).trans hK
  hK_ge_Kf := by
    have h1 : 8 * (Kin + |innerC0| + 1) + 2 ≤ K := (le_max_left _ _).trans hK
    have h2 : 0 ≤ |innerC0| := abs_nonneg _
    linarith
  hR_pos := by norm_num
  hKminus_pos := by norm_num
  hKmp := le_rfl

lemma cutsDataWithKKinM_K (K Kin M : ℝ) (hKin : 146 ≤ Kin)
    (hM : max 149 (Kin + 3) ≤ M)
    (hK : max (8 * (Kin + |innerC0| + 1) + 2) (4 * (M + 1) + 3 * |innerC0| + 1) ≤ K) :
    (cutsDataWithKKinM K Kin M hKin hM hK).K = K := rfl

lemma cutsDataWithKKinM_H (K Kin M : ℝ) (hKin : 146 ≤ Kin)
    (hM : max 149 (Kin + 3) ≤ M)
    (hK : max (8 * (Kin + |innerC0| + 1) + 2) (4 * (M + 1) + 3 * |innerC0| + 1) ≤ K) :
    (cutsDataWithKKinM K Kin M hKin hM hK).H = 6 := rfl

lemma cutsDataWithKKinM_Kin (K Kin M : ℝ) (hKin : 146 ≤ Kin)
    (hM : max 149 (Kin + 3) ≤ M)
    (hK : max (8 * (Kin + |innerC0| + 1) + 2) (4 * (M + 1) + 3 * |innerC0| + 1) ≤ K) :
    (cutsDataWithKKinM K Kin M hKin hM hK).Kin = Kin := rfl

lemma cutsDataWithKKinM_M (K Kin M : ℝ) (hKin : 146 ≤ Kin)
    (hM : max 149 (Kin + 3) ≤ M)
    (hK : max (8 * (Kin + |innerC0| + 1) + 2) (4 * (M + 1) + 3 * |innerC0| + 1) ≤ K) :
    (cutsDataWithKKinM K Kin M hKin hM hK).M = M := rfl

private lemma a_div_nu_le_two_a {a ν : ℝ} (ha0 : 0 ≤ a) (hν1 : 2 / 3 ≤ ν) : a / ν ≤ 2 * a := by
  have hν0 : 0 < ν := by linarith
  rw [div_le_iff₀ hν0]
  nlinarith

private lemma a_le_a3_div_48 {a : ℝ} (ha50 : 50000 ≤ a) : 16 * a ≤ a ^ 3 / 48 := by
  have ha0 : 0 < a := by linarith
  have hsq : 768 ≤ a ^ 2 := by nlinarith
  nlinarith

private lemma kp_small_of_a3 {Kcut c0 a P logP : ℝ}
    (ha50 : 50000 ≤ a) (hK : 0 ≤ Kcut) (hA : 192 * (Kcut + |c0| + 1) ≤ a)
    (hlog : logP ≤ 2 * a) (hP3 : a ^ 3 / 48 ≤ P) :
    4 * (Kcut * logP + |c0|) ≤ P := by
  have h1 : 4 * (Kcut * logP + |c0|) ≤ 8 * (Kcut + |c0| + 1) * a := by
    have := mul_le_mul_of_nonneg_left hlog hK
    nlinarith [abs_nonneg c0]
  have h2 : 8 * (Kcut + |c0| + 1) * a ≤ a ^ 3 / 48 := by
    have hsq : 384 * (Kcut + |c0| + 1) ≤ a ^ 2 := by nlinarith
    nlinarith
  linarith

private lemma mul_a_le_c_a3_div_48 {a c : ℝ}
    (ha50 : 50000 ≤ a) (hc : 0 < c) (hA : 64 * c⁻¹ ≤ a) :
    64 * a ≤ c * (a ^ 3 / 48) := by
  have hsq : 3072 * c⁻¹ ≤ a ^ 2 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ c * a / 48)
  have e1 : c * a / 48 * (3072 * c⁻¹) = 64 * a := by field_simp [hc.ne']; ring
  have e2 : c * a / 48 * a ^ 2 = c * (a ^ 3 / 48) := by ring
  linarith

private lemma xc_small_of_a3 {a ν Kcut c0 P logP xc : ℝ}
    (ha50 : 50000 ≤ a) (hν1 : 2 / 3 ≤ ν) (hK : 0 ≤ Kcut) (hP0 : 0 < P)
    (hA : 192 * (Kcut + |c0| + 1) ≤ a) (hlog : logP ≤ 2 * a) (hP3 : a ^ 3 / 48 ≤ P)
    (hxc1 : xc < 1) (h1 : 1 - xc = (Kcut * logP + c0) / P) :
    a / ν * (1 - xc) ≤ 1 := by
  have ha0 : 0 < a := by linarith
  have hν0 : 0 < ν := by linarith
  have hnum_pos : 0 < Kcut * logP + c0 := by
    have hpos : 0 < 1 - xc := by linarith
    have := mul_pos hpos hP0
    rwa [h1, div_mul_cancel₀ _ hP0.ne'] at this
  have h2 : Kcut * logP + c0 ≤ 2 * (Kcut + |c0| + 1) * a := by
    have hmul := mul_le_mul_of_nonneg_left hlog hK
    have hc : c0 ≤ |c0| := le_abs_self c0
    have ha1 : 1 ≤ a := by linarith
    nlinarith [abs_nonneg c0]
  have h5 : a / ν ≤ 2 * a := a_div_nu_le_two_a ha0.le hν1
  have h6 : 2 * a * (2 * (Kcut + |c0| + 1) * a) ≤ a ^ 3 / 48 := by
    have hsq : 192 * (Kcut + |c0| + 1) * a ^ 2 ≤ a ^ 3 := by nlinarith
    linarith
  have h7 : a / ν * (Kcut * logP + c0) ≤ 2 * a * (2 * (Kcut + |c0| + 1) * a) :=
    mul_le_mul h5 h2 hnum_pos.le (by positivity)
  rw [h1]
  have heq : a / ν * ((Kcut * logP + c0) / P) = (a / ν * (Kcut * logP + c0)) / P := by ring
  rw [heq, div_le_one hP0]; linarith

/-- Any positive polynomial `C * p.eval a` is beaten by `exp (a / 2)` for all sufficiently large `a`. -/
lemma exists_poly_le_exp_half (p : PosPoly) (C : ℝ) :
    ∃ A0 : ℝ, 1 ≤ A0 ∧ ∀ a ≥ A0, C * p.eval a ≤ Real.exp (a / 2) := by
  have hlim : Tendsto (fun a : ℝ => C * p.eval a / Real.exp (a / 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun a : ℝ => |C| * p.eval 1 * (a ^ p.deg / Real.exp (a / 2))) atTop (𝓝 0) := by
      have hpow : Tendsto (fun a : ℝ => a ^ p.deg / Real.exp (a / 2)) atTop (𝓝 0) := by
        have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero p.deg
        have h2 : Tendsto (fun a : ℝ => (2 : ℝ) ^ p.deg * ((a / 2) ^ p.deg * Real.exp (-(a / 2))))
            atTop (𝓝 ((2 : ℝ) ^ p.deg * 0)) :=
          (h.comp (tendsto_id.atTop_div_const two_pos)).const_mul _
        rw [mul_zero] at h2
        refine h2.congr' (Filter.Eventually.of_forall fun a => ?_)
        rw [div_pow, Real.exp_neg]
        field_simp
      simpa using hpow.const_mul (|C| * p.eval 1)
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ h1
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with a ha
    simp only [Function.comp_apply]
    rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (p.eval_pos (by linarith))]
    have hpe := posPoly_eval_le_pow p ha
    have hmul := mul_le_mul_of_nonneg_left hpe (abs_nonneg C)
    calc |C| * p.eval a / Real.exp (a / 2)
        ≤ |C| * (p.eval 1 * a ^ p.deg) / Real.exp (a / 2) :=
          div_le_div_of_nonneg_right hmul (Real.exp_pos _).le
      _ = |C| * p.eval 1 * (a ^ p.deg / Real.exp (a / 2)) := by ring
  obtain ⟨A, hA⟩ := eventually_atTop.mp (hlim.eventually (Iic_mem_nhds one_pos))
  refine ⟨max A 1, le_max_right _ _, fun a ha => ?_⟩
  have h1 : C * p.eval a / Real.exp (a / 2) ≤ 1 := hA a ((le_max_left _ _).trans ha)
  exact (div_le_one (Real.exp_pos _)).mp h1

/-- `log P ≤ 2 a` from `ColdFacts`. -/
lemma coldFacts_logP_le {ν K β : ℝ} (CF : ColdFacts canonK canonK' ν K β) :
    Real.log (refP ν β) ≤ 2 * refA ν β := by
  have ha50 : 50000 ≤ refA ν β := CF.ha
  have ha0 : 0 < refA ν β := by linarith
  have hβ0 : 0 < β := by linarith [CF.hβ]
  have hPb : 10 ^ 8 ≤ refP ν β := CF.hPb
  have hP0 : 0 < refP ν β := by linarith
  have hPβa : refP ν β ≤ 2 * β * refA ν β := CF.hPβa
  have hloga : Real.log β ≤ refA ν β := CF.hloga
  have hβ_exp : β ≤ Real.exp (refA ν β) := by
    have := Real.exp_le_exp.mpr hloga
    rwa [Real.exp_log hβ0] at this
  have h2a_exp : 2 * refA ν β ≤ Real.exp (refA ν β) := by
    have h2 := Real.add_one_le_exp (refA ν β / 2)
    have h3 : Real.exp (refA ν β / 2) * Real.exp (refA ν β / 2) = Real.exp (refA ν β) := by
      rw [← Real.exp_add]; congr 1; ring
    have hsq : (refA ν β / 2 + 1) ^ 2 ≤ Real.exp (refA ν β / 2) * Real.exp (refA ν β / 2) := by
      rw [sq]; exact mul_le_mul h2 h2 (by linarith) (Real.exp_pos _).le
    nlinarith [sq_nonneg (refA ν β / 2 - 1)]
  have h4 : Real.exp (refA ν β) * Real.exp (refA ν β) = Real.exp (2 * refA ν β) := by
    rw [← Real.exp_add]; congr 1; ring
  have h5 : (2 * refA ν β) * β ≤ Real.exp (refA ν β) * Real.exp (refA ν β) :=
    mul_le_mul h2a_exp hβ_exp hβ0.le (Real.exp_pos _).le
  have hP_exp : refP ν β ≤ Real.exp (2 * refA ν β) := by linarith
  have := Real.log_le_log hP0 hP_exp
  rwa [Real.log_exp] at this

/-- `a^3 / 48 ≤ P` from `ColdFacts`. -/
lemma coldFacts_a3_le_P {ν K β : ℝ} (CF : ColdFacts canonK canonK' ν K β) :
    refA ν β ^ 3 / 48 ≤ refP ν β := by
  have ha50 : 50000 ≤ refA ν β := CF.ha
  have ha0 : 0 < refA ν β := by linarith
  have h1 := Real.pow_div_factorial_le_exp (refA ν β / 2) (by linarith) 3
  have h2 : (refA ν β / 2) ^ 3 / (Nat.factorial 3 : ℝ) = refA ν β ^ 3 / 48 := by
    norm_num [Nat.factorial]; ring
  have hexpP : Real.exp (refA ν β / 2) ≤ refP ν β := CF.hexpP
  linarith

private lemma rpow_neg_le_inv_of_one_le {P L : ℝ} (hP : 1 ≤ P) (hL : 1 ≤ L) :
    P ^ (-L) ≤ P⁻¹ := by
  rw [← Real.rpow_neg_one P]
  exact Real.rpow_le_rpow_of_exponent_le hP (by linarith)

/-! ### 1. Lemma `rc9:fastloc` (#63, paper line 29403) -/

namespace Need

/-- Uncounted eigenvalue, cold/hot ODE, and `rc9:hotmaxeps` tail-continuation inputs for
Lemma `rc9:fastloc` (paper lines 29410–29437). -/
def FastLocInputs {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) : Prop :=
  2 / 3 ≤ ν → ν < 1 →
  ∃ (Ω₁ C_lam C_E C_g : ℝ), 0 < Ω₁ ∧ Ω₁ ≤ 1 ∧ 0 < C_lam ∧ 0 < C_E ∧ 0 < C_g ∧
    let c_raw := min (√(Ω₁ / 16)) (1 / 2)
    ∀ (Np : PosPoly) (ch Cf cf ηh Htarget : ℝ),
      0 < ch → 0 < Cf → 0 < cf → 0 ≤ Htarget →
      ∃ Kstar : ℝ, 0 < Kstar ∧
        ∀ (C : CutsData) (Kcut : ℝ), C.H ≤ Htarget → Kstar ≤ Kcut → Kcut + 1 ≤ C.K →
          ∃ βstar : ℝ, βmin ≤ βstar ∧
            ∀ β (hβ : βmin ≤ β), βstar ≤ β →
              ProfileHypH1_H9 ν β C Np ch Cf cf ηh →
              let a := refA ν β
              let P := refP ν β
              let μ := refMu ν β
              let L := ν⁻¹
              let E := profEvalE ν β
              let f := profF ν β
              let S := PF.five β hβ
              let u := S.phiU .fast
              let v := S.phiV .fast
              let lam := S.eig .fast
              let xc := cutPoint (-Kcut) P
              let xZ := cutPoint Kcut P
              let X₁ := Ω₁ * P / (16 * a * c_raw)
              -- Eigenvalue scale (`frozenallv4:five`)
              Ω₁ / 2 * P ^ 2 ≤ lam ∧ lam ≤ C_lam * P ^ 2 ∧
              -- Cold side ODE `(λ - μ + E - A_ν) u = -E f v`, `(λ - L E f - A_1) v = L E u`
              (∃ Uc : Set ℝ, IsOpen Uc ∧ Icc 0 xc ⊆ Uc ∧
                (∀ x ∈ Uc, DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ v x) ∧
                (∀ x ∈ Icc 0 xc, DifferentiableAt ℝ (deriv u) x ∧ DifferentiableAt ℝ (deriv v) x) ∧
                deriv u 0 = 0 ∧ deriv v 0 = 0 ∧
                (∀ x ∈ Icc 0 xc, 0 ≤ E x ∧ 0 ≤ f x ∧ E x * (1 + f x) ≤ P ^ (-(Htarget + 6))) ∧
                (∀ x ∈ Icc 0 xc,
                  odeOp ν (fun t => a * t) (fun t => lam - μ + E t) u x = -(E x * f x * v x) ∧
                  odeOp 1 (fun t => a * t) (fun _ => lam - L * E x * f x) v x = L * E x * u x)) ∧
              -- Hot side ODE on `[xZ, X₁]` + `rc9:hotmaxeps` beyond `X₁ / 2`
              (∃ Uh : Set ℝ, IsOpen Uh ∧ Icc xZ X₁ ⊆ Uh ∧
                (∀ x ∈ Uh, DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ v x) ∧
                (∀ x ∈ Ioo xZ X₁, DifferentiableAt ℝ (deriv u) x ∧ DifferentiableAt ℝ (deriv v) x) ∧
                (∀ x ∈ Ioo xZ X₁, 0 ≤ E x ∧ E x ≤ C_E * P ^ 2 ∧
                  L * (E x * f x) ≤ lam / 2 ∧
                  |E x * f x * v x| ≤ P ^ (-(Htarget + 4)) * P ^ 2 * (1 + x)) ∧
                (∀ x ∈ Ioo xZ X₁,
                  odeOp ν (fun t => a * t) (fun t => lam - μ + E t) u x = -(E x * f x * v x) ∧
                  odeOp 1 (fun t => a * t) (fun _ => lam - L * (E x * f x)) v x = L * E x * u x)) ∧
              (∀ x ≥ X₁ / 2, |u x| + |v x| ≤ P ^ (-(Htarget + 3)) * (1 + x)) ∧
              -- Hot flux formulas `d m_d y' = -∫_x^∞ m_d g_y` on `[xZ, ∞)`
              (∃ gu gv : ℝ → ℝ, ContinuousOn gu (Ici xZ) ∧ ContinuousOn gv (Ici xZ) ∧
                (∀ t ≥ xZ, |gu t| ≤ C_g * P ^ 2 * (|u t| + |v t|) ∧
                  |gv t| ≤ C_g * P ^ 2 * (|u t| + |v t|)) ∧
                (∀ x ≥ xZ,
                  ν * gmL a (1 / ν) x * deriv u x = -∫ t in Ioi x, gmL a (1 / ν) t * gu t ∧
                  1 * gmL a (1 / 1) x * deriv v x = -∫ t in Ioi x, gmL a (1 / 1) t * gv t))

end Need

private lemma fastloc_cold_algebra {ν P lam ε M κ c_raw c₂ xc x Htarget C_lam Cd u v u' v' : ℝ}
    (hν1 : 2 / 3 ≤ ν) (hP1 : 1 < P) (hlam0 : 0 < lam) (hlam_hi : lam ≤ C_lam * P ^ 2) (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1)
    (hM0 : 0 ≤ M) (hκ_eq : κ = c_raw * P) (hc_raw0 : 0 < c_raw) (hc_raw : c_raw ≤ 1 / 2)
    (hc₂_eq : c₂ = c_raw / 2) (hxxc : x ≤ xc) (hClam : 0 < C_lam)
    (hCd_def : Cd = 1 + 4 * Real.exp (1 / 2) * (4 + (C_lam + 2) / ν + C_lam + 4))
    (hval : |u| + |v| ≤ 2 * M * Real.exp (-(κ * (xc - x))) + 4 * (1 + ν⁻¹) * ε * M / lam)
    (hdu : |u'| ≤ 2 * Real.exp (κ / P) * (2 * P + (lam + 2 * ε) / ν / P) *
      (2 * M * Real.exp (-(κ * (xc - x))) + 4 * (1 + ν⁻¹) * ε * M / lam))
    (hdv : |v'| ≤ 2 * Real.exp (κ / P) * (2 * P + (lam + 2 * ν⁻¹ * ε) / P) *
      (2 * M * Real.exp (-(κ * (xc - x))) + 4 * (1 + ν⁻¹) * ε * M / lam))
    (hδ_small : Cd * (4 * (1 + ν⁻¹) * ε * M / lam) ≤ P ^ (-Htarget)) :
    |u| + |v| + P⁻¹ * (|u'| + |v'|) ≤
      (2 * Cd * M) * Real.exp (-(c₂ * P * (xc - x))) + P ^ (-Htarget) := by
  have hν0 : 0 < ν := by linarith
  have hP0 : 0 < P := by linarith
  have hL_le2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith
  set W := 2 * M * Real.exp (-(κ * (xc - x))) + 4 * (1 + ν⁻¹) * ε * M / lam
  have hW_nn : 0 ≤ W := (add_nonneg (abs_nonneg u) (abs_nonneg v)).trans hval
  have hexp_le : Real.exp (κ / P) ≤ Real.exp (1 / 2) := by
    apply Real.exp_le_exp.mpr
    rw [hκ_eq, mul_div_cancel_right₀ _ hP0.ne']; exact hc_raw
  have hP2_ge1 : 1 ≤ P ^ 2 := one_le_pow₀ hP1.le
  have hlamP2 : lam / P ^ 2 ≤ C_lam := (div_le_iff₀ (sq_pos_of_pos hP0)).mpr hlam_hi
  have hεP2 : ε / P ^ 2 ≤ 1 := (div_le_iff₀ (sq_pos_of_pos hP0)).mpr (by nlinarith)
  have hu_coef : P⁻¹ * (2 * Real.exp (κ / P) * (2 * P + (lam + 2 * ε) / ν / P)) ≤
      2 * Real.exp (1 / 2) * (2 + (C_lam + 2) / ν) := by
    have h1 : P⁻¹ * (2 * P + (lam + 2 * ε) / ν / P) = 2 + (lam / P ^ 2 + 2 * (ε / P ^ 2)) / ν := by
      field_simp [hP0.ne', hν0.ne']
    have h2 : 2 + (lam / P ^ 2 + 2 * (ε / P ^ 2)) / ν ≤ 2 + (C_lam + 2) / ν := by
      have := div_le_div_of_nonneg_right (by linarith : lam / P ^ 2 + 2 * (ε / P ^ 2) ≤ C_lam + 2) hν0.le
      linarith
    have h3 : 2 * Real.exp (κ / P) * (P⁻¹ * (2 * P + (lam + 2 * ε) / ν / P)) ≤
        2 * Real.exp (1 / 2) * (2 + (C_lam + 2) / ν) := by
      rw [h1]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (by norm_num)) h2
        (by positivity) (by positivity)
    linarith
  have hv_coef : P⁻¹ * (2 * Real.exp (κ / P) * (2 * P + (lam + 2 * ν⁻¹ * ε) / P)) ≤
      2 * Real.exp (1 / 2) * (2 + C_lam + 4) := by
    have h1 : P⁻¹ * (2 * P + (lam + 2 * ν⁻¹ * ε) / P) = 2 + lam / P ^ 2 + 2 * ν⁻¹ * (ε / P ^ 2) := by
      field_simp [hP0.ne', hν0.ne']; ring
    have h2 : 2 + lam / P ^ 2 + 2 * ν⁻¹ * (ε / P ^ 2) ≤ 2 + C_lam + 4 := by
      have : 2 * ν⁻¹ * (ε / P ^ 2) ≤ 2 * 2 * 1 :=
        mul_le_mul (by linarith) hεP2 (by positivity) (by norm_num)
      linarith
    have h3 : 2 * Real.exp (κ / P) * (P⁻¹ * (2 * P + (lam + 2 * ν⁻¹ * ε) / P)) ≤
        2 * Real.exp (1 / 2) * (2 + C_lam + 4) := by
      rw [h1]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (by norm_num)) h2
        (by positivity) (by positivity)
    linarith
  have hsum_le : |u| + |v| + P⁻¹ * (|u'| + |v'|) ≤ Cd * W := by
    have hdu' : P⁻¹ * |u'| ≤ (2 * Real.exp (1 / 2) * (2 + (C_lam + 2) / ν)) * W := by
      calc P⁻¹ * |u'| ≤ P⁻¹ * (2 * Real.exp (κ / P) * (2 * P + (lam + 2 * ε) / ν / P) * W) :=
            mul_le_mul_of_nonneg_left hdu (inv_nonneg.mpr hP0.le)
        _ = (P⁻¹ * (2 * Real.exp (κ / P) * (2 * P + (lam + 2 * ε) / ν / P))) * W := by ring
        _ ≤ (2 * Real.exp (1 / 2) * (2 + (C_lam + 2) / ν)) * W :=
            mul_le_mul_of_nonneg_right hu_coef hW_nn
    have hdv' : P⁻¹ * |v'| ≤ (2 * Real.exp (1 / 2) * (2 + C_lam + 4)) * W := by
      calc P⁻¹ * |v'| ≤ P⁻¹ * (2 * Real.exp (κ / P) * (2 * P + (lam + 2 * ν⁻¹ * ε) / P) * W) :=
            mul_le_mul_of_nonneg_left hdv (inv_nonneg.mpr hP0.le)
        _ = (P⁻¹ * (2 * Real.exp (κ / P) * (2 * P + (lam + 2 * ν⁻¹ * ε) / P))) * W := by ring
        _ ≤ (2 * Real.exp (1 / 2) * (2 + C_lam + 4)) * W :=
            mul_le_mul_of_nonneg_right hv_coef hW_nn
    have hcoeff : 1 + 2 * Real.exp (1 / 2) * (2 + (C_lam + 2) / ν) +
        2 * Real.exp (1 / 2) * (2 + C_lam + 4) ≤ Cd := by
      rw [hCd_def]
      have : 0 ≤ 2 * Real.exp (1 / 2) * (4 + (C_lam + 2) / ν + C_lam + 4) := by positivity
      linarith
    have hstep := mul_le_mul_of_nonneg_right hcoeff hW_nn
    linarith
  have hexp_mono : Real.exp (-(κ * (xc - x))) ≤ Real.exp (-(c₂ * P * (xc - x))) := by
    apply Real.exp_le_exp.mpr
    rw [hκ_eq, hc₂_eq]
    have : 0 ≤ c_raw * P * (xc - x) := mul_nonneg (mul_nonneg hc_raw0.le hP0.le) (sub_nonneg.mpr hxxc)
    linarith
  have hCd_nn : 0 ≤ Cd := by rw [hCd_def]; positivity
  calc |u| + |v| + P⁻¹ * (|u'| + |v'|)
      ≤ Cd * W := hsum_le
    _ = (2 * Cd * M) * Real.exp (-(κ * (xc - x))) + Cd * (4 * (1 + ν⁻¹) * ε * M / lam) := by
        unfold W; ring
    _ ≤ (2 * Cd * M) * Real.exp (-(c₂ * P * (xc - x))) + P ^ (-Htarget) :=
        add_le_add (mul_le_mul_of_nonneg_left hexp_mono (by positivity)) hδ_small

private lemma fastloc_hot_flux_algebra {ν a P c₂ xZ x K1 K2 C_g Htarget u v u' v' : ℝ}
    (hν1 : 2 / 3 ≤ ν) (hν2 : ν < 1) (ha0 : 0 < a) (hP1 : 1 < P) (hc₂ : 0 < c₂)
    (hxZ : 1 / 2 ≤ xZ) (hx : xZ ≤ x) (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (hCg : 0 < C_g)
    (hval : |u| + |v| ≤ K1 * Real.exp (-(c₂ * P * (x - xZ))) + K2 * (1 + x))
    (hdu : |u'| ≤ (C_g * P ^ 2 * K1 * Real.exp (-(c₂ * P) * (x - xZ)) / (c₂ * P) +
      C_g * P ^ 2 * K2 * (2 * (1 + x) * ν / (a * x))) / ν)
    (hdv : |v'| ≤ (C_g * P ^ 2 * K1 * Real.exp (-(c₂ * P) * (x - xZ)) / (c₂ * P) +
      C_g * P ^ 2 * K2 * (2 * (1 + x) * 1 / (a * x))) / 1)
    (hK2_small : (1 + 16 * C_g * P / a) * K2 ≤ P ^ (-Htarget)) :
    |u| + |v| + P⁻¹ * (|u'| + |v'|) ≤
      (1 + 4 * C_g / (ν * c₂)) * K1 * Real.exp (-(c₂ * P * (x - xZ))) + P ^ (-Htarget) * (1 + x) := by
  have hν0 : 0 < ν := by linarith
  have hP0 : 0 < P := by linarith
  have hx0 : 0 < x := by linarith
  have h1x : 0 ≤ 1 + x := by linarith
  have hExpEq : Real.exp (-(c₂ * P) * (x - xZ)) = Real.exp (-(c₂ * P * (x - xZ))) := by
    congr 1; ring
  rw [hExpEq] at hdu hdv
  have h1u : P⁻¹ * ((C_g * P ^ 2 * K1 * Real.exp (-(c₂ * P * (x - xZ))) / (c₂ * P)) / ν) =
      (C_g / (ν * c₂)) * K1 * Real.exp (-(c₂ * P * (x - xZ))) := by
    field_simp [hP0.ne', hν0.ne', hc₂.ne']
  have h1v : P⁻¹ * ((C_g * P ^ 2 * K1 * Real.exp (-(c₂ * P * (x - xZ))) / (c₂ * P)) / 1) ≤
      (C_g / (ν * c₂)) * K1 * Real.exp (-(c₂ * P * (x - xZ))) := by
    have h1 : P⁻¹ * ((C_g * P ^ 2 * K1 * Real.exp (-(c₂ * P * (x - xZ))) / (c₂ * P)) / 1) =
        (C_g / c₂) * K1 * Real.exp (-(c₂ * P * (x - xZ))) := by
      field_simp [hP0.ne', hc₂.ne']
    rw [h1]
    have hle : C_g / c₂ ≤ C_g / (ν * c₂) :=
      div_le_div_of_nonneg_left hCg.le (mul_pos hν0 hc₂) (mul_le_of_le_one_left hc₂.le hν2.le)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hK1) (Real.exp_pos _).le
  have h2u : P⁻¹ * ((C_g * P ^ 2 * K2 * (2 * (1 + x) * ν / (a * x))) / ν) ≤
      (4 * C_g * P / a) * K2 * (1 + x) := by
    have heq : P⁻¹ * ((C_g * P ^ 2 * K2 * (2 * (1 + x) * ν / (a * x))) / ν) =
        (2 * C_g * P / (a * x)) * K2 * (1 + x) := by
      field_simp [hP0.ne', hν0.ne', ha0.ne', hx0.ne']
    rw [heq]
    have hax : a / 2 ≤ a * x := by
      have : 1 / 2 ≤ x := by linarith
      nlinarith
    have hdiv : 2 * C_g * P / (a * x) ≤ 4 * C_g * P / a := by
      rw [div_le_div_iff₀ (mul_pos ha0 hx0) ha0]; nlinarith [mul_pos hCg hP0]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv hK2) h1x
  have h2v : P⁻¹ * ((C_g * P ^ 2 * K2 * (2 * (1 + x) * 1 / (a * x))) / 1) ≤
      (4 * C_g * P / a) * K2 * (1 + x) := by
    have heq : P⁻¹ * ((C_g * P ^ 2 * K2 * (2 * (1 + x) * 1 / (a * x))) / 1) =
        (2 * C_g * P / (a * x)) * K2 * (1 + x) := by
      field_simp [hP0.ne', ha0.ne', hx0.ne']
    rw [heq]
    have hax : a / 2 ≤ a * x := by
      have : 1 / 2 ≤ x := by linarith
      nlinarith
    have hdiv : 2 * C_g * P / (a * x) ≤ 4 * C_g * P / a := by
      rw [div_le_div_iff₀ (mul_pos ha0 hx0) ha0]; nlinarith [mul_pos hCg hP0]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv hK2) h1x
  have hdu' : P⁻¹ * |u'| ≤ (C_g / (ν * c₂)) * K1 * Real.exp (-(c₂ * P * (x - xZ))) +
      (4 * C_g * P / a) * K2 * (1 + x) := by
    calc P⁻¹ * |u'| ≤ P⁻¹ * ((C_g * P ^ 2 * K1 * Real.exp (-(c₂ * P * (x - xZ))) / (c₂ * P) +
          C_g * P ^ 2 * K2 * (2 * (1 + x) * ν / (a * x))) / ν) :=
          mul_le_mul_of_nonneg_left hdu (inv_nonneg.mpr hP0.le)
      _ = P⁻¹ * ((C_g * P ^ 2 * K1 * Real.exp (-(c₂ * P * (x - xZ))) / (c₂ * P)) / ν) +
          P⁻¹ * ((C_g * P ^ 2 * K2 * (2 * (1 + x) * ν / (a * x))) / ν) := by ring
      _ ≤ _ := add_le_add (le_of_eq h1u) h2u
  have hdv' : P⁻¹ * |v'| ≤ (C_g / (ν * c₂)) * K1 * Real.exp (-(c₂ * P * (x - xZ))) +
      (4 * C_g * P / a) * K2 * (1 + x) := by
    calc P⁻¹ * |v'| ≤ P⁻¹ * ((C_g * P ^ 2 * K1 * Real.exp (-(c₂ * P * (x - xZ))) / (c₂ * P) +
          C_g * P ^ 2 * K2 * (2 * (1 + x) * 1 / (a * x))) / 1) :=
          mul_le_mul_of_nonneg_left hdv (inv_nonneg.mpr hP0.le)
      _ = P⁻¹ * ((C_g * P ^ 2 * K1 * Real.exp (-(c₂ * P * (x - xZ))) / (c₂ * P)) / 1) +
          P⁻¹ * ((C_g * P ^ 2 * K2 * (2 * (1 + x) * 1 / (a * x))) / 1) := by ring
      _ ≤ _ := add_le_add h1v h2v
  have h1_le : (1 + 2 * C_g / (ν * c₂)) * K1 * Real.exp (-(c₂ * P * (x - xZ))) ≤
      (1 + 4 * C_g / (ν * c₂)) * K1 * Real.exp (-(c₂ * P * (x - xZ))) := by
    have hnn : 0 ≤ (2 * C_g / (ν * c₂)) * K1 * Real.exp (-(c₂ * P * (x - xZ))) := by positivity
    have heq : (1 + 2 * C_g / (ν * c₂)) * K1 * Real.exp (-(c₂ * P * (x - xZ))) +
        (2 * C_g / (ν * c₂)) * K1 * Real.exp (-(c₂ * P * (x - xZ))) =
        (1 + 4 * C_g / (ν * c₂)) * K1 * Real.exp (-(c₂ * P * (x - xZ))) := by ring
    linarith
  have h2_le : (1 + 8 * C_g * P / a) * K2 * (1 + x) ≤ P ^ (-Htarget) * (1 + x) := by
    have hle : (1 + 8 * C_g * P / a) * K2 ≤ P ^ (-Htarget) := by
      have hnn : 0 ≤ (8 * C_g * P / a) * K2 := by positivity
      have heq : (1 + 8 * C_g * P / a) * K2 + (8 * C_g * P / a) * K2 =
          (1 + 16 * C_g * P / a) * K2 := by ring
      linarith
    exact mul_le_mul_of_nonneg_right hle h1x
  have hdist : P⁻¹ * (|u'| + |v'|) = P⁻¹ * |u'| + P⁻¹ * |v'| := by ring
  have ht1 : K1 * Real.exp (-(c₂ * P * (x - xZ))) +
      C_g / (ν * c₂) * K1 * Real.exp (-(c₂ * P * (x - xZ))) +
      C_g / (ν * c₂) * K1 * Real.exp (-(c₂ * P * (x - xZ))) =
      (1 + 2 * C_g / (ν * c₂)) * K1 * Real.exp (-(c₂ * P * (x - xZ))) := by ring
  have ht2 : K2 * (1 + x) + 4 * C_g * P / a * K2 * (1 + x) + 4 * C_g * P / a * K2 * (1 + x) =
      (1 + 8 * C_g * P / a) * K2 * (1 + x) := by ring
  linarith

set_option maxHeartbeats 1600000 in
/-- Helper: **Lemma `rc9:fastloc` (#63)** given `rc9_Qfree_statement' PF`, `uc8_fastcol_statement' PF`,
and `Need.FastLocInputs PF`. -/
theorem rc9_fastloc_of_Qfree {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (hQfree : rc9_Qfree_statement' PF)
    (hFastCol : uc8_fastcol_statement' PF)
    (hIn : Need.FastLocInputs PF) :
    rc9_fastloc_statement' PF := by
  intro hν1 hν2
  have hν0 : 0 < ν := by linarith
  have hν_mem : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith, hν2.le⟩
  have hL_pos : 0 < ν⁻¹ := inv_pos.mpr hν0
  have hL_ge1 : 1 ≤ ν⁻¹ := (one_le_inv₀ hν0).mpr hν2.le
  have hL_le2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith
  obtain ⟨Ω₁, C_lam, C_E, C_g, hΩ₁0, hΩ₁1, hClam, hCE, hCg, hIn'⟩ := hIn hν1 hν2
  set c_raw : ℝ := min (√(Ω₁ / 16)) (1 / 2)
  have hc_raw_pos : 0 < c_raw := lt_min (Real.sqrt_pos.mpr (by positivity)) (by norm_num)
  have hc_raw_le12 : c_raw ≤ 1 / 2 := min_le_right _ _
  have hc_raw_sq : c_raw ^ 2 ≤ Ω₁ / 16 := by
    have h1 : c_raw ≤ √(Ω₁ / 16) := min_le_left _ _
    have h2 : c_raw ^ 2 ≤ √(Ω₁ / 16) ^ 2 := pow_le_pow_left₀ hc_raw_pos.le h1 2
    rwa [Real.sq_sqrt (by positivity)] at h2
  set c₂ : ℝ := c_raw / 2
  have hc₂_pos : 0 < c₂ := by positivity
  refine ⟨c₂, hc₂_pos, fun Np ch Cf cf ηh Htarget hch hCf hcf hH => ?_⟩
  obtain ⟨Mstar, _hMstar, hQfM⟩ := hQfree hν1 hν2 Np ch Cf cf ηh hch hCf hcf
  obtain ⟨Kf_fc, Kstar_fc, _hKf_fc, _hKstar_fc, hFcC⟩ :=
    hFastCol hν1 hν2 Np ch Cf cf ηh (max Htarget 6) hch hCf hcf (by positivity)
  obtain ⟨Kstar_in, _hKstar_in, hInK⟩ := hIn' Np ch Cf cf ηh Htarget hch hCf hcf hH
  obtain ⟨βCF, hCF⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  set Kin_fc : ℝ := max 146 Kf_fc
  set M_fc : ℝ := max (max 149 Mstar) (Kin_fc + 3)
  have hKin146 : 146 ≤ Kin_fc := le_max_left _ _
  have hM_ge : max 149 (Kin_fc + 3) ≤ M_fc :=
    max_le ((le_max_left _ _).trans (le_max_left _ _)) (le_max_right _ _)
  set Kneed : ℝ := max (max (max 1200 Kstar_in) Kstar_fc)
    (max (8 * (Kin_fc + |innerC0| + 1) + 2) (4 * (M_fc + 1) + 3 * |innerC0| + 1))
  have hKneed_pos : 0 < Kneed :=
    lt_of_lt_of_le (by norm_num) (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  refine ⟨Kneed, hKneed_pos, fun C Kcut hCH hKcut hKcut1 => ?_⟩
  have hK1200 : 1200 ≤ Kcut :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hKcut
  have hK_in : Kstar_in ≤ Kcut :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hKcut
  have hK_fc : Kstar_fc ≤ C.K := by
    have := ((le_max_right _ _).trans (le_max_left _ _)).trans hKcut; linarith
  have hK_hm : max (8 * (Kin_fc + |innerC0| + 1) + 2) (4 * (M_fc + 1) + 3 * |innerC0| + 1) ≤ C.K := by
    have := (le_max_right _ _).trans hKcut; linarith
  let Cfc : CutsData := cutsDataWithKKinM C.K Kin_fc M_fc hKin146 hM_ge hK_hm
  obtain ⟨_Nqf, βqf, hβqf_min, hQf⟩ :=
    hQfM Cfc (by rw [cutsDataWithKKinM_M]; exact (le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨Nfc, βfc, hβfc_min, hFc⟩ :=
    hFcC Cfc (by rw [cutsDataWithKKinM_H]; exact le_max_right _ _)
      (by rw [cutsDataWithKKinM_Kin]; exact le_max_right _ _)
      (by rw [cutsDataWithKKinM_K]; exact hK_fc)
  obtain ⟨βin, hβin_min, hIn'β⟩ := hInK C Kcut hCH hK_in hKcut1
  -- Explicit scalar constants
  set Cd : ℝ := 1 + 4 * Real.exp (1 / 2) * (4 + (C_lam + 2) / ν + C_lam + 4)
  set ChotV : ℝ := 1 + 16 * C_E / Ω₁
  set Cfl : ℝ := 1 + 4 * C_g / (ν * c₂)
  set Ctot : ℝ := 16 * (Cd + ChotV + 1) * Cfl
  have hCd_pos : 0 < Cd := by positivity
  have hChotV_pos : 0 < ChotV := by positivity
  have hCfl_pos : 0 < Cfl := by positivity
  have hCtot_pos : 0 < Ctot := by positivity
  let N1fc : PosPoly := (PosPoly.const 1 one_pos).add Nfc
  let Nout : PosPoly := (PosPoly.const Ctot hCtot_pos).mul N1fc
  -- Thresholds in `a`
  set Casy : ℝ :=
    256 * (Cd + ChotV + Cfl + C_g + 1) * (1 + C_E) * (1 + Ω₁⁻¹) * (1 + c_raw⁻¹)
  obtain ⟨A_poly1, _hAp1, hA_poly1⟩ := exists_poly_le_exp_half N1fc Casy
  obtain ⟨A_poly2, _hAp2, hA_poly2⟩ := exists_poly_le_exp_half Np 2
  set A_cut : ℝ :=
    max (max (max A_poly1 A_poly2) (192 * (Kcut + |innerC0| + 1)))
      (max (64 * (Htarget + 10) * (1 + Ω₁⁻¹) * 48)
        (64 * (1 + Ω₁⁻¹ + C_g + C_E + c_raw⁻¹ + Cd)))
  set βstar : ℝ := max (max (max βqf βfc) (max βin βCF)) (Real.exp A_cut)
  have hβstar_min : βmin ≤ βstar :=
    hβin_min.trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
  refine ⟨Nout, βstar, hβstar_min, fun β hβ hβs hH => ?_⟩
  have hβ_qf : βqf ≤ β := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβs
  have hβ_fc : βfc ≤ β := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβs
  have hβ_in : βin ≤ β := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβs
  have hβ_CF : βCF ≤ β := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβs
  have hβ_Ac : Real.exp A_cut ≤ β := (le_max_right _ _).trans hβs
  have CF := hCF β hβ_CF ν hν_mem
  have hH_Cfc : ProfileHypH1_H9 ν β Cfc Np ch Cf cf ηh :=
    profileHypH1_H9_of_K_eq (cutsDataWithKKinM_K C.K Kin_fc M_fc hKin146 hM_ge hK_hm).symm hH
  have hQfast : QualHypQ (PF.five β hβ) .fast :=
    (hQf β hβ hβ_qf hH_Cfc).1 .fast (by simp [unstableModes])
  have hFastCol_β := hFc β hβ hβ_fc hH_Cfc hQfast
  obtain ⟨hlam_lo, hlam_hi,
    ⟨Uc, hUc_open, hUc_sub, hUc_d1, hUc_d2, hneu_u, hneu_v, hColdEf, hColdODE⟩,
    ⟨Uh, hUh_open, hUh_sub, hUh_d1, hUh_d2, hHotBds, hHotODE⟩,
    hBeyond, ⟨gu, gv, hgu_c, hgv_c, hg_bd, hFlux⟩⟩ := hIn'β β hβ hβ_in hH
  set a := refA ν β
  set P := refP ν β
  set μ := refMu ν β
  set L := ν⁻¹
  set E := profEvalE ν β
  set f := profF ν β
  set S := PF.five β hβ
  set u := S.phiU .fast
  set v := S.phiV .fast
  set lam := S.eig .fast
  set xc := cutPoint (-Kcut) P
  set xZ := cutPoint Kcut P
  set X₁ := Ω₁ * P / (16 * a * c_raw)
  have ha50 : 50000 ≤ a := CF.ha
  have ha0 : 0 < a := by linarith
  have hPb : 10 ^ 8 ≤ P := CF.hPb
  have hP1 : 1 < P := by linarith
  have hP0 : 0 < P := by linarith
  have hμ0 : 0 < μ := CF.hmu
  have hlogP_pos : 0 < Real.log P := Real.log_pos hP1
  have hAcut_le : A_cut ≤ a := by
    have h1 : A_cut ≤ Real.log β := by
      have := Real.log_le_log (Real.exp_pos A_cut) hβ_Ac; rwa [Real.log_exp] at this
    exact h1.trans CF.hloga
  have hP_pow3 : a ^ 3 / 48 ≤ P := coldFacts_a3_le_P CF
  have hlogP_le : Real.log P ≤ 2 * a := coldFacts_logP_le CF
  have hexpP : Real.exp (a / 2) ≤ P := CF.hexpP
  have hP_ge_Casy : Casy * (1 + Nfc.eval a) ≤ P := by
    have h1 := hA_poly1 a ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hAcut_le)
    simp only [N1fc, PosPoly.eval_add, PosPoly.eval_const] at h1
    linarith
  have hP_ge_Np : 2 * Np.eval a ≤ P := by
    have h1 := hA_poly2 a ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hAcut_le)
    linarith
  have hμ_le1 : μ ≤ 1 := by
    have h1 : μ ≤ Np.eval a * P ^ (-L) := hH.1.2.2.2.1
    have h2 : P ^ (-L) ≤ P⁻¹ := rpow_neg_le_inv_of_one_le hP1.le hL_ge1
    have h3 : Np.eval a * P ^ (-L) ≤ Np.eval a * P⁻¹ :=
      mul_le_mul_of_nonneg_left h2 (Np.eval_nonneg ha0.le)
    have h4 : Np.eval a * P⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hP0]; linarith [Np.eval_nonneg ha0.le]
    linarith
  have hKP_small : 4 * (Kcut * Real.log P + |innerC0|) ≤ P :=
    kp_small_of_a3 ha50 (by linarith) (((le_max_right _ _).trans (le_max_left _ _)).trans hAcut_le)
      hlogP_le hP_pow3
  have hxc_ge12 : 1 / 2 ≤ xc :=
    (mem_Icc_half_three_of_eta hP1 (by linarith) hKP_small
      (by rw [etaCoord_cutPoint hP0, neg_mul, abs_neg, abs_of_nonneg (mul_nonneg (by linarith) hlogP_pos.le)])).1
  have hxc_lt1 : xc < 1 := by
    show cutPoint (-Kcut) P < 1; unfold cutPoint
    have hc0 : -innerC0 ≤ 5 / 4 := by linarith [innerC0_bounds.1]
    have hlogP1 : 1 ≤ Real.log P := by
      have h1 : Real.exp 1 ≤ P := by linarith [Real.exp_one_lt_d9]
      have := Real.log_le_log (Real.exp_pos 1) h1; rwa [Real.log_exp] at this
    have hKlog : 1200 ≤ Kcut * Real.log P := by
      have := mul_le_mul hK1200 hlogP1 zero_le_one (by linarith); linarith
    have hnum : -Kcut * Real.log P - innerC0 < 0 := by linarith
    linarith [div_neg_of_neg_of_pos hnum hP0]
  have hxc0 : 0 < xc := by linarith
  have hxZ_mem : 1 / 2 ≤ xZ ∧ xZ ≤ 3 :=
    mem_Icc_half_three_of_eta hP1 (by linarith) hKP_small
      (by rw [etaCoord_cutPoint hP0, abs_of_nonneg (mul_nonneg (by linarith) hlogP_pos.le)])
  have hlam0 : 0 < lam := lt_of_lt_of_le (by positivity) hlam_lo
  have hA_big : 64 * (1 + Ω₁⁻¹ + C_g + C_E + c_raw⁻¹ + Cd) ≤ a :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hAcut_le
  have hA_H : 64 * (Htarget + 10) * (1 + Ω₁⁻¹) * 48 ≤ a :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hAcut_le
  have hNfc_nn : 0 ≤ Nfc.eval a := Nfc.eval_nonneg ha0.le
  have hNout_eq : Nout.eval a = Ctot * (1 + Nfc.eval a) := by
    simp only [Nout, N1fc, PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]
  set κ : ℝ := c_raw * P
  have hκ0 : 0 < κ := mul_pos hc_raw_pos hP0
  dsimp only
  refine ⟨?_, ?_⟩
  · -- Part 1: Cold side `x ∈ Icc 0 xc` via `fastloc_cold_exp` + `fastloc_cold_deriv`
    set εc : ℝ := P ^ (-(Htarget + 6))
    have hεc_pos : 0 < εc := Real.rpow_pos_of_pos hP0 _
    have hεc_le1 : εc ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1.le (by linarith)
    set Mc : ℝ := 2 * (1 + Nfc.eval a) * P
    have hMc_pos : 0 < Mc := by positivity
    have hMc_bd : ∀ x ∈ Icc 0 xc, |u x| + |v x| ≤ Mc := by
      intro x hx
      have h1 := (hFastCol_β.1 x hx.1).1
      have h1x : 1 + x ≤ 2 := by linarith [hx.2, hxc_lt1]
      have h2 : Nfc.eval a * P * (1 + x) ≤ 2 * (1 + Nfc.eval a) * P := by
        have h3 := mul_le_mul_of_nonneg_left h1x (mul_nonneg hNfc_nn hP0.le)
        linarith
      exact h1.trans h2
    have hmargin : 2 * μ + κ ^ 2 + L * εc ≤ lam / 2 := by
      have hκ2 : κ ^ 2 ≤ Ω₁ / 16 * P ^ 2 := by
        have heq : κ ^ 2 = c_raw ^ 2 * P ^ 2 := by unfold κ; ring
        rw [heq]; exact mul_le_mul_of_nonneg_right hc_raw_sq (sq_nonneg P)
      have hΩP2 : 64 ≤ Ω₁ * P ^ 2 := by
        have hP_ge_inv : 64 * Ω₁⁻¹ ≤ P := by
          have h1 : 64 * Ω₁⁻¹ ≤ a := by linarith [hA_big, inv_pos.mpr hΩ₁0, hCg, hCE, inv_pos.mpr hc_raw_pos, hCd_pos]
          have h2 : 16 * a ≤ a ^ 3 / 48 := a_le_a3_div_48 ha50
          linarith
        have h1 : 64 ≤ Ω₁ * P := by
          have := mul_le_mul_of_nonneg_left hP_ge_inv hΩ₁0.le
          rwa [mul_comm Ω₁, mul_assoc, inv_mul_cancel₀ hΩ₁0.ne', mul_one] at this
        have h2 := mul_le_mul_of_nonneg_left hP1.le (mul_nonneg hΩ₁0.le hP0.le)
        have e : Ω₁ * P * P = Ω₁ * P ^ 2 := by ring
        linarith
      have hLε : L * εc ≤ 2 := by
        have := mul_le_mul hL_le2 hεc_le1 hεc_pos.le (by norm_num)
        linarith
      linarith [hlam_lo]
    have hcold_val := fastloc_cold_exp hxc0 hν0.le hν2.le ha0.le hμ0.le hL_pos.le hκ0.le hlam0
      hmargin hUc_open hUc_sub (fun x hx => (hUc_d1 x hx).1)
      (fun x hx => (hUc_d2 x (Ico_subset_Icc_self hx)).1)
      (fun x hx => (hUc_d1 x hx).2)
      (fun x hx => (hUc_d2 x (Ico_subset_Icc_self hx)).2)
      hneu_u hneu_v
      (fun x hx => (hColdEf x hx).1) (fun x hx => (hColdEf x hx).2.1)
      (fun x hx => (hColdEf x hx).2.2) hMc_bd
      (fun x hx => (hColdODE x (Ico_subset_Icc_self hx)).1)
      (fun x hx => (hColdODE x (Ico_subset_Icc_self hx)).2)
    have hPxc : 1 / P ≤ xc := by
      have : 1 / P ≤ 1 / 2 := by rw [div_le_div_iff₀ hP0 two_pos]; linarith
      linarith
    have hsmall_d : Real.exp (κ / P) * (a / ν) * (1 / P) ≤ 1 / 2 := by
      have hexp1 : Real.exp (κ / P) ≤ 2 := by
        have h1 : κ / P ≤ 1 / 2 := by unfold κ; rw [mul_div_cancel_right₀ _ hP0.ne']; exact hc_raw_le12
        have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have hs : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
          have hsq4 : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by linarith [Real.exp_one_lt_d9]
          have hle := Real.sqrt_le_sqrt hsq4
          rwa [Real.sqrt_sq (Real.exp_pos _).le, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at hle
        exact (Real.exp_le_exp.mpr h1).trans h2
      have haν : a / ν ≤ 2 * a := a_div_nu_le_two_a ha0.le hν1
      have h4aP : 4 * a ≤ P / 2 := by have := a_le_a3_div_48 ha50; linarith
      calc Real.exp (κ / P) * (a / ν) * (1 / P)
          ≤ 2 * (2 * a) * (1 / P) := by gcongr
        _ = 4 * a / P := by ring
        _ ≤ 1 / 2 := by rw [div_le_iff₀ hP0]; linarith
    have hcold_der := fastloc_cold_deriv (lam := lam) hν0 hν2.le ha0.le hμ0.le
      (by linarith [hmargin, mul_pos hL_pos hεc_pos, sq_nonneg κ, hμ0]) hL_pos.le
      hεc_pos.le hMc_pos.le hκ0.le (by positivity : 0 < 4 * (1 + L) * εc * Mc / lam) hP0 hxc_lt1.le
      hPxc hsmall_d
      (fun t ht => (hUc_d1 t (hUc_sub ht)).1.hasDerivAt)
      (fun t ht => (hUc_d2 t ht).1.hasDerivAt)
      (fun t ht => (hUc_d1 t (hUc_sub ht)).2.hasDerivAt)
      (fun t ht => (hUc_d2 t ht).2.hasDerivAt)
      (fun t ht => ⟨(hColdEf t ht).1, by
        have := (hColdEf t ht).2.2
        have hnn := mul_nonneg (hColdEf t ht).1 (hColdEf t ht).2.1
        linarith⟩)
      (fun t ht => ⟨mul_nonneg (hColdEf t ht).1 (hColdEf t ht).2.1, by
        have := (hColdEf t ht).2.2
        linarith [(hColdEf t ht).1]⟩)
      (fun t ht => by
        have h1 := (hColdODE t ht).1; unfold odeOp at h1; dsimp only at h1; linarith)
      (fun t ht => by
        have h1 := (hColdODE t ht).2; unfold odeOp at h1; dsimp only at h1; linarith)
      hcold_val
    have hδ_small : Cd * (4 * (1 + L) * εc * Mc / lam) ≤ P ^ (-Htarget) := by
      have h1 : Cd * (4 * (1 + L) * εc * Mc / lam) ≤
          (48 * Cd * Ω₁⁻¹ * (1 + Nfc.eval a)) * (εc / P) := by
        have hnum : Cd * (4 * (1 + L) * εc * Mc) ≤ Cd * (12 * εc * (2 * (1 + Nfc.eval a) * P)) := by
          have : 4 * (1 + L) ≤ 12 := by linarith
          have hnn : 0 ≤ εc * Mc := by positivity
          have : 4 * (1 + L) * εc * Mc ≤ 12 * εc * Mc := by
            calc 4 * (1 + L) * εc * Mc = (4 * (1 + L)) * (εc * Mc) := by ring
              _ ≤ 12 * (εc * Mc) := mul_le_mul_of_nonneg_right this hnn
              _ = 12 * εc * Mc := by ring
          exact mul_le_mul_of_nonneg_left this hCd_pos.le
        have hden : Ω₁ / 2 * P ^ 2 ≤ lam := hlam_lo
        calc Cd * (4 * (1 + L) * εc * Mc / lam)
            = (Cd * (4 * (1 + L) * εc * Mc)) / lam := by ring
          _ ≤ (Cd * (12 * εc * (2 * (1 + Nfc.eval a) * P))) / (Ω₁ / 2 * P ^ 2) :=
              div_le_div₀ (by positivity) hnum (by positivity) hden
          _ = (48 * Cd * Ω₁⁻¹ * (1 + Nfc.eval a)) * (εc / P) := by
              field_simp [hΩ₁0.ne', hP0.ne']; ring
      have hcoef_le : 48 * Cd * Ω₁⁻¹ * (1 + Nfc.eval a) ≤ P := by
        have h48 : 48 * Cd * Ω₁⁻¹ ≤ Casy := by
          unfold Casy
          have h1 : Cd ≤ Cd + ChotV + Cfl + C_g + 1 := by linarith
          have h2 : Ω₁⁻¹ ≤ 1 + Ω₁⁻¹ := by linarith
          have h3 : (1 : ℝ) ≤ (1 + C_E) * (1 + c_raw⁻¹) :=
            one_le_mul_of_one_le_of_one_le (by linarith) (by linarith [inv_pos.mpr hc_raw_pos])
          have h4 : Cd * Ω₁⁻¹ ≤ (Cd + ChotV + Cfl + C_g + 1) * (1 + Ω₁⁻¹) :=
            mul_le_mul h1 h2 (inv_nonneg.mpr hΩ₁0.le) (by positivity)
          have h5 : 48 * (Cd * Ω₁⁻¹) ≤ 256 * ((Cd + ChotV + Cfl + C_g + 1) * (1 + Ω₁⁻¹)) := by
            have : 0 ≤ (Cd + ChotV + Cfl + C_g + 1) * (1 + Ω₁⁻¹) := by positivity
            linarith
          have h6 : 256 * ((Cd + ChotV + Cfl + C_g + 1) * (1 + Ω₁⁻¹)) ≤
              256 * ((Cd + ChotV + Cfl + C_g + 1) * (1 + Ω₁⁻¹)) * ((1 + C_E) * (1 + c_raw⁻¹)) :=
            le_mul_of_one_le_right (by positivity) h3
          linarith
        exact (mul_le_mul_of_nonneg_right h48 (by linarith)).trans hP_ge_Casy
      have hε_eq : P * (εc / P) = P ^ (-(Htarget + 6)) := by unfold εc; field_simp [hP0.ne']
      calc Cd * (4 * (1 + L) * εc * Mc / lam)
          ≤ (48 * Cd * Ω₁⁻¹ * (1 + Nfc.eval a)) * (εc / P) := h1
        _ ≤ P * (εc / P) := mul_le_mul_of_nonneg_right hcoef_le (by positivity)
        _ = P ^ (-(Htarget + 6)) := hε_eq
        _ ≤ P ^ (-Htarget) := Real.rpow_le_rpow_of_exponent_le hP1.le (by linarith)
    intro x hx
    have hcomb := fastloc_cold_algebra hν1 hP1 hlam0 hlam_hi hεc_pos.le hεc_le1 hMc_pos.le rfl
      hc_raw_pos hc_raw_le12 rfl hx.2 hClam rfl (hcold_val x hx) (hcold_der x hx).1
      (hcold_der x hx).2 hδ_small
    have hcoeff : 2 * Cd * Mc ≤ Nout.eval a * P := by
      rw [hNout_eq]
      have h1 : 4 * Cd ≤ Ctot := by
        unfold Ctot
        have h2 : 1 ≤ Cfl := by unfold Cfl; linarith [show 0 ≤ 4 * C_g / (ν * c₂) by positivity]
        have h3 : 4 * Cd ≤ 16 * (Cd + ChotV + 1) := by linarith
        have h4 : 16 * (Cd + ChotV + 1) ≤ 16 * (Cd + ChotV + 1) * Cfl :=
          le_mul_of_one_le_right (by positivity) h2
        linarith
      have heq : 2 * Cd * Mc = (4 * Cd) * (1 + Nfc.eval a) * P := by unfold Mc; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by linarith)) hP0.le
    exact hcomb.trans (add_le_add (mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le) le_rfl)
  · -- Part 2: Hot side `x ≥ xZ` via `fastloc_hot_values` + `hBeyond` + `flux_deriv_bound`
    -- Show `xZ ≤ X₁ / 2` and `X₁ / 2 ≤ X₁`
    have hX1_ge8 : 8 ≤ X₁ := by
      unfold X₁
      rw [le_div_iff₀ (by positivity)]
      have h1 : 128 * c_raw ≤ 64 := by linarith
      have h2 : 8 * (16 * a * c_raw) = (128 * c_raw) * a := by ring
      have h3 : (128 * c_raw) * a ≤ 64 * a := mul_le_mul_of_nonneg_right h1 ha0.le
      have h5 : 64 * a ≤ Ω₁ * (a ^ 3 / 48) :=
        mul_a_le_c_a3_div_48 ha50 hΩ₁0
          (by linarith [hA_big, inv_pos.mpr hΩ₁0, hCg, hCE, inv_pos.mpr hc_raw_pos, hCd_pos])
      have h6 : Ω₁ * (a ^ 3 / 48) ≤ Ω₁ * P := mul_le_mul_of_nonneg_left hP_pow3 hΩ₁0.le
      linarith
    have hxZ_le_X1 : xZ ≤ X₁ := by linarith [hxZ_mem.2]
    have hνκ : 8 * (ν * κ ^ 2) ≤ lam := by
      have h1 : 8 * (ν * κ ^ 2) ≤ 8 * κ ^ 2 := by
        have := mul_le_of_le_one_left (sq_nonneg κ) hν2.le; linarith
      have h2 : 8 * κ ^ 2 = 8 * c_raw ^ 2 * P ^ 2 := by unfold κ; ring
      have h3 : 8 * c_raw ^ 2 * P ^ 2 ≤ 8 * (Ω₁ / 16) * P ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_raw_sq (by norm_num)) (sq_nonneg P)
      linarith [hlam_lo]
    have hκ2 : 2 * κ ^ 2 ≤ lam := by
      have h1 : 2 * κ ^ 2 = 2 * c_raw ^ 2 * P ^ 2 := by unfold κ; ring
      have h2 : 2 * c_raw ^ 2 * P ^ 2 ≤ 2 * (Ω₁ / 16) * P ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_raw_sq (by norm_num)) (sq_nonneg P)
      linarith [hlam_lo]
    have h8ΩP : 8 ≤ Ω₁ / 2 * P := by
      have h4 : 16 * Ω₁⁻¹ ≤ a := by linarith [hA_big, inv_pos.mpr hΩ₁0, hCg, hCE, inv_pos.mpr hc_raw_pos, hCd_pos]
      have h5 : 16 * Ω₁⁻¹ ≤ P := by have := a_le_a3_div_48 ha50; linarith
      have := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ Ω₁ / 2)
      have e : Ω₁ / 2 * (16 * Ω₁⁻¹) = 8 := by field_simp [hΩ₁0.ne']; ring
      linarith
    have h16κ : 16 * κ ≤ lam := by
      have h1 : 16 * κ = (16 * c_raw) * P := by unfold κ; ring
      have h2 : 16 * c_raw ≤ 8 := by linarith
      have h4 : 16 * c_raw * P ≤ (Ω₁ / 2 * P) * P :=
        mul_le_mul_of_nonneg_right (by linarith) hP0.le
      linarith [hlam_lo]
    have hνκ' : 16 * (ν * κ) ≤ lam := by
      have := mul_le_of_le_one_left hκ0.le hν2.le; linarith
    have hκ2' : 8 * κ ≤ lam := by linarith [hκ0]
    have haκ : 8 * (a * X₁ * κ) ≤ lam := by
      have heq : 8 * (a * X₁ * κ) = Ω₁ / 2 * P ^ 2 := by
        unfold X₁ κ; field_simp [ha0.ne', hc_raw_pos.ne']; ring
      linarith [hlam_lo]
    set A0 : ℝ := 4 * (1 + Nfc.eval a) * P
    set B0 : ℝ := (1 + Nfc.eval a) * P
    set ηh_src : ℝ := P ^ (-(Htarget + 4)) * P ^ 2
    have hA0_pos : 0 < A0 := by positivity
    have hB0_pos : 0 < B0 := by positivity
    have hηsrc_nn : 0 ≤ ηh_src := by positivity
    have hu_xZ : |u xZ| ≤ A0 := by
      have h1 := (hFastCol_β.1 xZ (by linarith [hxZ_mem.1])).1
      have h2 : |u xZ| ≤ Nfc.eval a * P * (1 + xZ) := le_trans (le_add_of_nonneg_right (abs_nonneg _)) h1
      have h3 : 1 + xZ ≤ 4 := by linarith [hxZ_mem.2]
      have h4 : Nfc.eval a * P * (1 + xZ) ≤ 4 * (1 + Nfc.eval a) * P := by
        have := mul_le_mul_of_nonneg_left h3 (mul_nonneg hNfc_nn hP0.le); linarith
      exact h2.trans h4
    have hv_xZ : |v xZ| ≤ A0 := by
      have h1 := (hFastCol_β.1 xZ (by linarith [hxZ_mem.1])).1
      have h2 : |v xZ| ≤ Nfc.eval a * P * (1 + xZ) := le_trans (le_add_of_nonneg_left (abs_nonneg _)) h1
      have h3 : 1 + xZ ≤ 4 := by linarith [hxZ_mem.2]
      have h4 : Nfc.eval a * P * (1 + xZ) ≤ 4 * (1 + Nfc.eval a) * P := by
        have := mul_le_mul_of_nonneg_left h3 (mul_nonneg hNfc_nn hP0.le); linarith
      exact h2.trans h4
    have hu_X1 : |u X₁| ≤ B0 * (1 + X₁) := by
      have h1 := (hFastCol_β.1 X₁ (by linarith)).1
      have h2 : |u X₁| ≤ Nfc.eval a * P * (1 + X₁) := le_trans (le_add_of_nonneg_right (abs_nonneg _)) h1
      exact h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hP0.le) (by linarith))
    have hv_X1 : |v X₁| ≤ B0 * (1 + X₁) := by
      have h1 := (hFastCol_β.1 X₁ (by linarith)).1
      have h2 : |v X₁| ≤ Nfc.eval a * P * (1 + X₁) := le_trans (le_add_of_nonneg_left (abs_nonneg _)) h1
      exact h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hP0.le) (by linarith))
    have hμ_half : μ ≤ lam / 2 := by
      have h8P : 8 * P ≤ Ω₁ / 2 * P ^ 2 := by
        have := mul_le_mul_of_nonneg_right h8ΩP hP0.le
        have e : Ω₁ / 2 * P * P = Ω₁ / 2 * P ^ 2 := by ring
        linarith
      linarith [hlam_lo, hμ_le1]
    have hhot_val := fastloc_hot_values hν0 ha0.le hκ0.le hlam0 hμ_half hL_pos.le
      (by linarith [hxZ_mem.1]) hxZ_le_X1 hνκ hνκ' haκ hκ2 hκ2'
      hUh_open hUh_sub (fun x hx => (hUh_d1 x hx).1) (fun x hx => (hUh_d2 x hx).1)
      (fun x hx => (hUh_d1 x hx).2) (fun x hx => (hUh_d2 x hx).2)
      (by positivity : 0 ≤ C_E * P ^ 2)
      (fun x hx => ⟨(hHotBds x hx).1, (hHotBds x hx).2.1⟩)
      (fun x hx => (hHotBds x hx).2.2.1)
      (fun x hx => (hHotODE x hx).1) (fun x hx => (hHotODE x hx).2)
      (fun x hx => (hHotBds x hx).2.2.2) hηsrc_nn
      hA0_pos.le hB0_pos.le hu_xZ hu_X1 hA0_pos.le hB0_pos.le hv_xZ hv_X1
    -- Combine hot values on ALL of `[xZ, ∞)`: `|u x| + |v x| ≤ K1 * exp (-c₂ P (x - xZ)) + K2 * (1 + x)`
    set K1 : ℝ := (2 + 16 * C_E / Ω₁) * A0
    set K2 : ℝ := P ^ (-(Htarget + 2))
    have hK1_pos : 0 < K1 := by positivity
    have hK2_pos : 0 < K2 := Real.rpow_pos_of_pos hP0 _
    -- Exponential absorption at `X₁ / 2`: `exp (-κ/2 * (X₁/2)) ≤ P ^ (-(Htarget + 6))`
    have hexp_X1_small : (2 + 16 * C_E / Ω₁) * B0 * Real.exp (-(κ / 2 * (X₁ / 2))) ≤ K2 / 2 := by
      have harg : (Htarget + 8) * Real.log P ≤ κ / 2 * (X₁ / 2) := by
        have heq : κ / 2 * (X₁ / 2) = Ω₁ / 64 * (P ^ 2 / a) := by
          unfold κ X₁; field_simp [ha0.ne', hc_raw_pos.ne']; ring
        rw [heq]
        have h1 : (Htarget + 8) * Real.log P ≤ (Htarget + 10) * (2 * a) :=
          mul_le_mul (by linarith) hlogP_le hlogP_pos.le (by linarith)
        have h2 : P ^ 2 / a ≥ P * (a ^ 2 / 48) := by
          rw [ge_iff_le, le_div_iff₀ ha0]
          have : P * (a ^ 2 / 48) * a = P * (a ^ 3 / 48) := by ring
          rw [this, sq]; exact mul_le_mul_of_nonneg_left hP_pow3 hP0.le
        have h4 : (Htarget + 10) * (2 * a) ≤ Ω₁ / 64 * (P * (a ^ 2 / 48)) := by
          have h5 : (Htarget + 10) * a ≤ Ω₁ / 64 * (a ^ 2 / 48) := by
            have h6 := mul_le_mul_of_nonneg_left hA_H (by positivity : 0 ≤ Ω₁ / (64 * 48) * a)
            have e1 : Ω₁ / (64 * 48) * a * (64 * (Htarget + 10) * (1 + Ω₁⁻¹) * 48) =
                (Htarget + 10) * (Ω₁ + 1) * a := by field_simp [hΩ₁0.ne']
            have e2 : Ω₁ / (64 * 48) * a * a = Ω₁ / 64 * (a ^ 2 / 48) := by ring
            have hnn : 0 ≤ (Htarget + 10) * Ω₁ * a := by positivity
            linarith
          have h6 : 2 ≤ P := by linarith
          have h7 : 2 * ((Htarget + 10) * a) ≤ P * (Ω₁ / 64 * (a ^ 2 / 48)) :=
            mul_le_mul h6 h5 (by positivity) hP0.le
          linarith
        have h5 : Ω₁ / 64 * (P * (a ^ 2 / 48)) ≤ Ω₁ / 64 * (P ^ 2 / a) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        linarith
      have hexp_le : Real.exp (-(κ / 2 * (X₁ / 2))) ≤ P ^ (-(Htarget + 8)) := by
        rw [Real.rpow_def_of_pos hP0]
        apply Real.exp_le_exp.mpr; linarith
      have hcoef : (2 + 16 * C_E / Ω₁) * B0 ≤ P ^ 2 / 2 := by
        have h1 : 2 + 16 * C_E / Ω₁ ≤ Casy / 2 := by
          unfold Casy
          have h2 : 1 + C_E / Ω₁ ≤ (1 + C_E) * (1 + Ω₁⁻¹) := by
            have heq : (1 + C_E) * (1 + Ω₁⁻¹) = 1 + C_E / Ω₁ + C_E + Ω₁⁻¹ := by
              rw [div_eq_mul_inv]; ring
            linarith [hCE, inv_pos.mpr hΩ₁0]
          have h3 : (1 : ℝ) ≤ (Cd + ChotV + Cfl + C_g + 1) * (1 + c_raw⁻¹) :=
            one_le_mul_of_one_le_of_one_le (by linarith) (by linarith [inv_pos.mpr hc_raw_pos])
          have h4 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 16)
          have h5 : 16 * ((1 + C_E) * (1 + Ω₁⁻¹)) ≤
              128 * ((Cd + ChotV + Cfl + C_g + 1) * (1 + c_raw⁻¹)) * ((1 + C_E) * (1 + Ω₁⁻¹)) := by
            have hnn : 0 ≤ (1 + C_E) * (1 + Ω₁⁻¹) := by positivity
            have : 16 ≤ 128 * ((Cd + ChotV + Cfl + C_g + 1) * (1 + c_raw⁻¹)) := by linarith
            exact mul_le_mul_of_nonneg_right this hnn
          have hce : Casy / 2 =
              128 * ((Cd + ChotV + Cfl + C_g + 1) * (1 + c_raw⁻¹)) * ((1 + C_E) * (1 + Ω₁⁻¹)) := by
            unfold Casy; ring
          unfold Casy at hce
          have hd : 16 * (1 + C_E / Ω₁) = 16 + 16 * C_E / Ω₁ := by ring
          linarith
        have h2 : (2 + 16 * C_E / Ω₁) * (1 + Nfc.eval a) ≤ P / 2 := by
          have := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ 1 + Nfc.eval a)
          linarith [hP_ge_Casy]
        have h3 := mul_le_mul_of_nonneg_right h2 hP0.le
        have hB : (2 + 16 * C_E / Ω₁) * B0 = (2 + 16 * C_E / Ω₁) * (1 + Nfc.eval a) * P := by
          unfold B0; ring
        have hP2 : P / 2 * P = P ^ 2 / 2 := by ring
        linarith
      calc (2 + 16 * C_E / Ω₁) * B0 * Real.exp (-(κ / 2 * (X₁ / 2)))
          ≤ (P ^ 2 / 2) * P ^ (-(Htarget + 8)) :=
            mul_le_mul hcoef hexp_le (Real.exp_pos _).le (by positivity)
        _ = (P ^ (2 : ℝ) * P ^ (-(Htarget + 8))) / 2 := by rw [Real.rpow_two]; ring
        _ = P ^ (2 + -(Htarget + 8)) / 2 := by rw [← Real.rpow_add hP0]
        _ ≤ P ^ (-(Htarget + 2)) / 2 :=
            div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hP1.le (by linarith)) (by norm_num)
        _ = K2 / 2 := rfl
    have hhot_val_all : ∀ x ≥ xZ, |u x| + |v x| ≤ K1 * Real.exp (-(c₂ * P * (x - xZ))) + K2 * (1 + x) := by
      intro x hx
      rcases le_total x (X₁ / 2) with hx_lo | hx_hi
      · have hxI : x ∈ Icc xZ X₁ := ⟨hx, by linarith⟩
        obtain ⟨hu_b, hv_b⟩ := hhot_val x hxI
        unfold hotBarrier at hu_b hv_b
        -- Bound `e^{-κ(x - xZ)} ≤ e^{-c₂ P (x - xZ)}` and `e^{κ(x - X₁)} ≤ e^{κ/2 (x - X₁)} ≤ e^{-κ/2 (X₁/2)}`
        have he1_u : Real.exp (-κ * (x - xZ)) ≤ Real.exp (-(c₂ * P * (x - xZ))) := by
          apply Real.exp_le_exp.mpr
          have hnn : 0 ≤ c_raw * P * (x - xZ) := mul_nonneg (mul_nonneg hc_raw_pos.le hP0.le) (sub_nonneg.mpr hx)
          have e1 : -κ * (x - xZ) = -(c_raw * P * (x - xZ)) := by unfold κ; ring
          have e2 : -(c₂ * P * (x - xZ)) = -(c_raw * P * (x - xZ)) / 2 := by unfold c₂; ring
          linarith
        have he1_v : Real.exp (-(κ / 2) * (x - xZ)) = Real.exp (-(c₂ * P * (x - xZ))) := by
          unfold κ c₂; congr 1; ring
        have he2_u : Real.exp (κ * (x - X₁)) ≤ Real.exp (-(κ / 2 * (X₁ / 2))) := by
          apply Real.exp_le_exp.mpr
          have h1 := mul_le_mul_of_nonneg_left (show x - X₁ ≤ -(X₁ / 2) by linarith) hκ0.le
          have h2 : 0 ≤ κ * (X₁ / 2) := mul_nonneg hκ0.le (by linarith)
          linarith
        have he2_v : Real.exp (κ / 2 * (x - X₁)) ≤ Real.exp (-(κ / 2 * (X₁ / 2))) := by
          apply Real.exp_le_exp.mpr
          have h1 := mul_le_mul_of_nonneg_left (show x - X₁ ≤ -(X₁ / 2) by linarith) (by positivity : 0 ≤ κ / 2)
          linarith
        have h4LE_le : 4 * L * (C_E * P ^ 2) / lam ≤ 16 * C_E / Ω₁ := by
          rw [div_le_iff₀ hlam0]
          have h1 : 4 * L * (C_E * P ^ 2) ≤ 8 * C_E * P ^ 2 := by
            have := mul_le_mul_of_nonneg_right hL_le2 (by positivity : 0 ≤ C_E * P ^ 2)
            linarith
          have h2 : 8 * C_E * P ^ 2 = (16 * C_E / Ω₁) * (Ω₁ / 2 * P ^ 2) := by
            field_simp [hΩ₁0.ne']; ring
          have h3 := mul_le_mul_of_nonneg_left hlam_lo (by positivity : 0 ≤ 16 * C_E / Ω₁)
          linarith
        have hAv_le : A0 + 4 * L * (C_E * P ^ 2) * A0 / lam ≤ (1 + 16 * C_E / Ω₁) * A0 := by
          have heq : 4 * L * (C_E * P ^ 2) * A0 / lam = (4 * L * (C_E * P ^ 2) / lam) * A0 := by ring
          have hm := mul_le_mul_of_nonneg_right h4LE_le hA0_pos.le
          have hr : (1 + 16 * C_E / Ω₁) * A0 = A0 + 16 * C_E / Ω₁ * A0 := by ring
          linarith
        have hBv_le : B0 + 4 * L * (C_E * P ^ 2) * B0 / lam ≤ (1 + 16 * C_E / Ω₁) * B0 := by
          have heq : 4 * L * (C_E * P ^ 2) * B0 / lam = (4 * L * (C_E * P ^ 2) / lam) * B0 := by ring
          have hm := mul_le_mul_of_nonneg_right h4LE_le hB0_pos.le
          have hr : (1 + 16 * C_E / Ω₁) * B0 = B0 + 16 * C_E / Ω₁ * B0 := by ring
          linarith
        have hδ_le : 2 * ηh_src / lam + 4 * L * (C_E * P ^ 2) * ηh_src / lam ^ 2 ≤ K2 / 2 := by
          have h1 : 2 * ηh_src / lam ≤ (4 / Ω₁) * P ^ (-(Htarget + 4)) := by
            rw [div_le_iff₀ hlam0]
            have h2 := mul_le_mul_of_nonneg_left hlam_lo (by positivity : 0 ≤ 4 / Ω₁ * P ^ (-(Htarget + 4)))
            have e : 4 / Ω₁ * P ^ (-(Htarget + 4)) * (Ω₁ / 2 * P ^ 2) = 2 * ηh_src := by
              unfold ηh_src; field_simp [hΩ₁0.ne']; ring
            linarith
          have h2 : 4 * L * (C_E * P ^ 2) * ηh_src / lam ^ 2 ≤ (32 * C_E / Ω₁ ^ 2) * P ^ (-(Htarget + 4)) := by
            have heq : 4 * L * (C_E * P ^ 2) * ηh_src / lam ^ 2 =
                (4 * L * (C_E * P ^ 2) / lam) * (ηh_src / lam) := by ring
            rw [heq]
            have hηlam : ηh_src / lam ≤ (2 / Ω₁) * P ^ (-(Htarget + 4)) := by
              have e1 : 2 * ηh_src / lam = 2 * (ηh_src / lam) := by ring
              have e2 : 4 / Ω₁ * P ^ (-(Htarget + 4)) = 2 * (2 / Ω₁ * P ^ (-(Htarget + 4))) := by ring
              linarith
            have hprod := mul_le_mul h4LE_le hηlam (by positivity) (by positivity)
            have e : 16 * C_E / Ω₁ * (2 / Ω₁ * P ^ (-(Htarget + 4))) =
                32 * C_E / Ω₁ ^ 2 * P ^ (-(Htarget + 4)) := by ring
            linarith
          have hcoef : 4 / Ω₁ + 32 * C_E / Ω₁ ^ 2 ≤ P ^ 2 / 2 := by
            have h1' : 4 / Ω₁ + 32 * C_E / Ω₁ ^ 2 ≤ (4 + 32 * C_E) * (1 + Ω₁⁻¹) ^ 2 := by
              have hinv : Ω₁⁻¹ ≤ 1 + Ω₁⁻¹ := by linarith
              have hinv1 : 1 ≤ 1 + Ω₁⁻¹ := by linarith [inv_pos.mpr hΩ₁0]
              have hsq : Ω₁⁻¹ ^ 2 ≤ (1 + Ω₁⁻¹) ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr hΩ₁0.le) hinv 2
              have hlin : Ω₁⁻¹ ≤ (1 + Ω₁⁻¹) ^ 2 := by
                have h2 := mul_le_mul_of_nonneg_left hinv1 (by linarith : 0 ≤ 1 + Ω₁⁻¹)
                have e : (1 + Ω₁⁻¹) * (1 + Ω₁⁻¹) = (1 + Ω₁⁻¹) ^ 2 := (sq _).symm
                linarith
              have e1 : 4 / Ω₁ = 4 * Ω₁⁻¹ := div_eq_mul_inv 4 Ω₁
              have e2 : 32 * C_E / Ω₁ ^ 2 = 32 * C_E * Ω₁⁻¹ ^ 2 := by
                rw [div_eq_mul_inv, inv_pow]
              have hm1 := mul_le_mul_of_nonneg_left hlin (by norm_num : (0 : ℝ) ≤ 4)
              have hm2 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 32 * C_E)
              have hr : (4 + 32 * C_E) * (1 + Ω₁⁻¹) ^ 2 = 4 * (1 + Ω₁⁻¹) ^ 2 + 32 * C_E * (1 + Ω₁⁻¹) ^ 2 := by ring
              linarith
            have h2' : 4 + 32 * C_E ≤ a := by linarith [hA_big, inv_pos.mpr hΩ₁0, hCg, hCE, inv_pos.mpr hc_raw_pos, hCd_pos]
            have h3' : 1 + Ω₁⁻¹ ≤ a / 64 := by linarith [hA_big, inv_pos.mpr hΩ₁0, hCg, hCE, inv_pos.mpr hc_raw_pos, hCd_pos]
            have h4' : (4 + 32 * C_E) * (1 + Ω₁⁻¹) ^ 2 ≤ a * (a / 64) ^ 2 :=
              mul_le_mul h2' (pow_le_pow_left₀ (by positivity) h3' 2) (by positivity) ha0.le
            have h5' : a * (a / 64) ^ 2 ≤ a ^ 3 / 48 := by
              have he : a * (a / 64) ^ 2 = a ^ 3 / 4096 := by ring
              have hnn : 0 ≤ a ^ 3 := pow_nonneg ha0.le 3
              linarith
            have h6' : P ≤ P ^ 2 / 2 := by
              have h2P : 2 ≤ P := by linarith
              have hm := mul_le_mul_of_nonneg_right h2P hP0.le
              have e : P * P = P ^ 2 := (sq P).symm
              linarith
            linarith [hP_pow3]
          calc 2 * ηh_src / lam + 4 * L * (C_E * P ^ 2) * ηh_src / lam ^ 2
              ≤ (4 / Ω₁ + 32 * C_E / Ω₁ ^ 2) * P ^ (-(Htarget + 4)) := by linarith
            _ ≤ (P ^ 2 / 2) * P ^ (-(Htarget + 4)) :=
                mul_le_mul_of_nonneg_right hcoef (Real.rpow_pos_of_pos hP0 _).le
            _ = (P ^ (2 : ℝ) * P ^ (-(Htarget + 4))) / 2 := by rw [Real.rpow_two]; ring
            _ = P ^ (2 + -(Htarget + 4)) / 2 := by rw [← Real.rpow_add hP0]
            _ = K2 / 2 := by unfold K2; congr 2; ring
        have h1x : 0 ≤ 1 + x := by linarith [hxZ_mem.1]
        have hu1 : |u x| ≤ A0 * Real.exp (-(c₂ * P * (x - xZ))) +
            B0 * Real.exp (-(κ / 2 * (X₁ / 2))) * (1 + x) + (2 * ηh_src / lam) * (1 + x) := by
          have ht1 := mul_le_mul_of_nonneg_left he1_u hA0_pos.le
          have ht2 : B0 * ((1 + x) * Real.exp (κ * (x - X₁))) ≤
              B0 * Real.exp (-(κ / 2 * (X₁ / 2))) * (1 + x) := by
            have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he2_u h1x) hB0_pos.le
            linarith
          linarith
        have hv1 : |v x| ≤ (1 + 16 * C_E / Ω₁) * A0 * Real.exp (-(c₂ * P * (x - xZ))) +
            (1 + 16 * C_E / Ω₁) * B0 * Real.exp (-(κ / 2 * (X₁ / 2))) * (1 + x) +
            (4 * L * (C_E * P ^ 2) * ηh_src / lam ^ 2) * (1 + x) := by
          rw [he1_v] at hv_b
          have ht1 := mul_le_mul_of_nonneg_right hAv_le (Real.exp_pos (-(c₂ * P * (x - xZ)))).le
          have ht2 : (B0 + 4 * L * (C_E * P ^ 2) * B0 / lam) * ((1 + x) * Real.exp (κ / 2 * (x - X₁))) ≤
              (1 + 16 * C_E / Ω₁) * B0 * Real.exp (-(κ / 2 * (X₁ / 2))) * (1 + x) := by
            have := mul_le_mul hBv_le (mul_le_mul_of_nonneg_left he2_v h1x)
              (by positivity) (by positivity)
            linarith
          linarith
        have hsumB := mul_le_mul_of_nonneg_right hexp_X1_small h1x
        have hsumδ := mul_le_mul_of_nonneg_right hδ_le h1x
        unfold K1; linarith
      · have h1 := hBeyond x hx_hi
        have h2 : P ^ (-(Htarget + 3)) ≤ K2 :=
          Real.rpow_le_rpow_of_exponent_le hP1.le (by linarith)
        have h3 : 0 ≤ K1 * Real.exp (-(c₂ * P * (x - xZ))) := by positivity
        have h4 := mul_le_mul_of_nonneg_right h2 (by linarith [hxZ_mem.1] : 0 ≤ 1 + x)
        linarith
    -- Now apply `FastLocHot.flux_deriv_bound` for `u'` and `v'` on `[xZ, ∞)`
    have hK2_small : (1 + 16 * C_g * P / a) * K2 ≤ P ^ (-Htarget) := by
      have h1 : 1 + 16 * C_g * P / a ≤ P ^ 2 := by
        have h2 : 16 * C_g ≤ a := by linarith [hA_big, inv_pos.mpr hΩ₁0, hCg, hCE, inv_pos.mpr hc_raw_pos, hCd_pos]
        have h3 : 16 * C_g * P / a ≤ P := by
          rw [div_le_iff₀ ha0]
          have := mul_le_mul_of_nonneg_right h2 hP0.le; linarith
        have hP2 : 2 * P ≤ P ^ 2 := by
          have hm := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ P by linarith) hP0.le
          have e : P * P = P ^ 2 := (sq P).symm
          linarith
        linarith
      calc (1 + 16 * C_g * P / a) * K2
          ≤ P ^ 2 * P ^ (-(Htarget + 2)) := mul_le_mul_of_nonneg_right h1 hK2_pos.le
        _ = P ^ (2 : ℝ) * P ^ (-(Htarget + 2)) := by rw [Real.rpow_two]
        _ = P ^ (2 + -(Htarget + 2)) := (Real.rpow_add hP0 _ _).symm
        _ = P ^ (-Htarget) := by congr 1; ring
    have hK1_le : (1 + 4 * C_g / (ν * c₂)) * K1 ≤ Nout.eval a * P := by
      rw [hNout_eq]
      have h1 : 4 * (2 + 16 * C_E / Ω₁) ≤ 16 * (Cd + ChotV + 1) := by
        unfold ChotV; linarith
      have heq : (1 + 4 * C_g / (ν * c₂)) * K1 =
          Cfl * (4 * (2 + 16 * C_E / Ω₁)) * (1 + Nfc.eval a) * P := by
        unfold Cfl K1 A0; ring
      rw [heq]
      have h2 : Cfl * (4 * (2 + 16 * C_E / Ω₁)) ≤ Ctot := by
        unfold Ctot
        have := mul_le_mul_of_nonneg_left h1 hCfl_pos.le
        linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by linarith)) hP0.le
    intro x hx
    have hx0 : 0 < x := by linarith [hxZ_mem.1]
    have hax2 : 2 * 1 ≤ a * x := by
      have hm := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ x by linarith [hxZ_mem.1]) ha0.le
      linarith
    have hax2ν : 2 * ν ≤ a * x := by linarith
    have hdu := flux_deriv_bound hν0 ha0 (mul_pos hc₂_pos hP0) hx0 hax2ν
      (hgu_c.mono (Ici_subset_Ici.mpr hx)) (by positivity : 0 ≤ C_g * P ^ 2 * K1)
      (by positivity : 0 ≤ C_g * P ^ 2 * K2)
      (fun t ht => by
        have htZ : xZ ≤ t := hx.trans ht
        have h1 := (hg_bd t htZ).1
        have h2 := hhot_val_all t htZ
        have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ C_g * P ^ 2)
        have heq : -(c₂ * P) * (t - xZ) = -(c₂ * P * (t - xZ)) := by ring
        rw [heq]; linarith)
      (hFlux x hx).1
    have hdv := flux_deriv_bound one_pos ha0 (mul_pos hc₂_pos hP0) hx0 hax2
      (hgv_c.mono (Ici_subset_Ici.mpr hx)) (by positivity : 0 ≤ C_g * P ^ 2 * K1)
      (by positivity : 0 ≤ C_g * P ^ 2 * K2)
      (fun t ht => by
        have htZ : xZ ≤ t := hx.trans ht
        have h1 := (hg_bd t htZ).2
        have h2 := hhot_val_all t htZ
        have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ C_g * P ^ 2)
        have heq : -(c₂ * P) * (t - xZ) = -(c₂ * P * (t - xZ)) := by ring
        rw [heq]; linarith)
      (hFlux x hx).2
    have hcomb := fastloc_hot_flux_algebra hν1 hν2 ha0 hP1 hc₂_pos hxZ_mem.1 hx hK1_pos.le hK2_pos.le
      hCg (hhot_val_all x hx) hdu hdv hK2_small
    exact hcomb.trans (add_le_add (mul_le_mul_of_nonneg_right hK1_le (Real.exp_pos _).le) le_rfl)

/-- **Lemma `rc9:fastloc` (#63, paper line 29403)**, chaining within-track `rc9_Qfree_of` (`DynVIIC3`)
so only `uc8_fastcol_statement'`, `Need.QfreeInputs`, and `Need.FastLocInputs` remain. -/
theorem rc9_fastloc_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (hFastCol : uc8_fastcol_statement' PF)
    (hQIn : Need.QfreeInputs PF)
    (hIn : Need.FastLocInputs PF) :
    rc9_fastloc_statement' PF :=
  rc9_fastloc_of_Qfree PF (rc9_Qfree_of PF hQIn) hFastCol hIn

/-! ### 2. Corollary `rc9:fast` (#64, paper line 29440) -/

namespace Need

/-- Uncounted `F_a` column and remainder-identity inputs cited in the proof of Corollary `rc9:fast`
(paper lines 29450–29458: `χ_f = φ_f - c_f F_a`, cold/strip/hot bounds for `F_a` from `(H5)`,
`(H9)`, `uc8:stripderivative`, `hotfuelv5:derivatives`, `geomprepv4:hotDFfuel`). -/
def FastFaInputs {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) : Prop :=
  2 / 3 ≤ ν → ν < 1 →
  ∀ (Np : PosPoly) (ch Cf cf ηh Htarget : ℝ),
    0 < ch → 0 < Cf → 0 < cf → 0 ≤ Htarget →
    ∃ Kstar : ℝ, 0 < Kstar ∧
      ∀ (C : CutsData) (Kcut : ℝ), C.H ≤ Htarget → Kstar ≤ Kcut → Kcut + 1 ≤ C.K →
        ∃ (NFa : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
          ∀ β (hβ : βmin ≤ β), βstar ≤ β →
            ProfileHypH1_H9 ν β C Np ch Cf cf ηh →
            let a := refA ν β
            let P := refP ν β
            let μ := refMu ν β
            let S := PF.five β hβ
            let Z := Kcut * Real.log P
            let xc := cutPoint (-Kcut) P
            let xZ := cutPoint Kcut P
            let cf_val := S.pinCoeff .fast
            -- Remainder decomposition `χ_f = φ_f - c_f F_a` and its derivative
            (∀ x ≥ 0,
              S.chiU .fast x = S.phiU .fast x - cf_val * refFaU ν β x ∧
              S.chiV .fast x = S.phiV .fast x - cf_val * refFaV ν β x ∧
              deriv (S.chiU .fast) x = deriv (S.phiU .fast) x - cf_val * deriv (refFaU ν β) x ∧
              deriv (S.chiV .fast) x = deriv (S.phiV .fast) x - cf_val * deriv (refFaV ν β) x) ∧
            -- Cold gradients of `F_a` on `[0, xc]`
            (∀ x ∈ Icc 0 xc,
              gwNu a ν x * |deriv (refFaU ν β) x| ≤ NFa.eval a * μ * P ^ 2 ∧
              gw a x * |deriv (refFaV ν β) x| ≤ NFa.eval a * P) ∧
            -- Strip derivative of `F_a` on `|η| ≤ Z` (`(H5)` + `uc8:stripderivative`)
            (∀ x ≥ 0, |etaCoord P x| ≤ Z →
              P⁻¹ * (|deriv (refFaU ν β) x| + |deriv (refFaV ν β) x|) ≤ NFa.eval a * P) ∧
            -- Hot bounds on `F_a` (`x ≥ xZ`, from `geomprepv4:hotDFfuel` & `hotfuelv5:derivatives`)
            (∀ x ≥ xZ,
              |deriv (refFaV ν β) x| ≤ NFa.eval a * (1 + x) ∧
              |refFaU ν β x| + |deriv (refFaU ν β) x| ≤ P ^ (-(Htarget + 2)) * (1 + x) ^ 3)

end Need

private lemma gwNu_mul_exp_cold_le {a ν c₂ P x xc : ℝ}
    (ha0 : 0 < a) (hν0 : 0 < ν) (_hx0 : 0 ≤ x) (hxxc : x ≤ xc) (hxc1 : xc ≤ 1)
    (hslope : a / ν ≤ c₂ * P) :
    gwNu a ν x * Real.exp (-(c₂ * P * (xc - x))) ≤ gwNu a ν xc := by
  unfold gwNu
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : xc ^ 2 - x ^ 2 = (xc - x) * (xc + x) := by ring
  have h2 : xc + x ≤ 2 := by linarith
  have h3 : (xc - x) * (xc + x) ≤ 2 * (xc - x) := by
    have := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hxxc); linarith
  have h4 : a / ν * (xc ^ 2 - x ^ 2) / 2 ≤ (a / ν) * (xc - x) := by
    rw [h1]
    have := mul_le_mul_of_nonneg_left h3 (div_nonneg ha0.le hν0.le)
    linarith
  have h5 : (a / ν) * (xc - x) ≤ c₂ * P * (xc - x) :=
    mul_le_mul_of_nonneg_right hslope (sub_nonneg.mpr hxxc)
  linarith

private lemma gw_mul_exp_cold_le {a c₂ P x xc : ℝ}
    (ha0 : 0 < a) (hx0 : 0 ≤ x) (hxxc : x ≤ xc) (hxc1 : xc ≤ 1)
    (hslope : a ≤ c₂ * P) :
    gw a x * Real.exp (-(c₂ * P * (xc - x))) ≤ gw a xc := by
  have h1 := gwNu_mul_exp_cold_le (ν := 1) ha0 one_pos hx0 hxxc hxc1 (by simpa using hslope)
  simpa [gwNu, gw] using h1

private lemma gwNu_xc_le_e_one {a ν xc : ℝ}
    (ha0 : 0 < a) (hν0 : 0 < ν) (_hxc0 : 0 ≤ xc) (hxc1 : xc ≤ 1)
    (hsmall : a / ν * (1 - xc) ≤ 1) :
    gwNu a ν xc ≤ Real.exp 1 * gwNu a ν 1 := by
  unfold gwNu
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : 1 ^ 2 - xc ^ 2 = (1 - xc) * (1 + xc) := by ring
  have h2 : (1 - xc) * (1 + xc) ≤ 2 * (1 - xc) := by
    have := mul_le_mul_of_nonneg_left (show 1 + xc ≤ 2 by linarith) (sub_nonneg.mpr hxc1)
    linarith
  have h3 : a / ν * (1 ^ 2 - xc ^ 2) / 2 ≤ a / ν * (1 - xc) := by
    rw [h1]
    have := mul_le_mul_of_nonneg_left h2 (div_nonneg ha0.le hν0.le)
    linarith
  linarith

private lemma gwNu_one_le_mu {a ν P μ Np_a : ℝ}
    (hν1 : 2 / 3 ≤ ν) (hν2 : ν < 1) (hP1 : 1 < P) (hNp0 : 0 < Np_a)
    (hH1_gw : P * gw a 1 ≤ Np_a) (hH1_mu : Np_a⁻¹ * P ^ (-ν⁻¹) ≤ μ) :
    gwNu a ν 1 ≤ (1 + Np_a) ^ 3 * μ := by
  have hν0 : 0 < ν := by linarith
  have hP0 : 0 < P := by linarith
  have hL1 : 1 ≤ ν⁻¹ := (one_le_inv₀ hν0).mpr hν2.le
  have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith
  have hpow : gwNu a ν 1 = (gw a 1) ^ ν⁻¹ := by
    unfold gwNu gw
    rw [← Real.exp_mul]
    congr 1; field_simp [hν0.ne']
  rw [hpow]
  have hgw_le : gw a 1 ≤ Np_a / P := (le_div_iff₀ hP0).mpr (by linarith)
  have h1 : (gw a 1) ^ ν⁻¹ ≤ (Np_a / P) ^ ν⁻¹ :=
    Real.rpow_le_rpow (gw_pos a 1).le hgw_le (inv_nonneg.mpr hν0.le)
  have h2 : (Np_a / P) ^ ν⁻¹ = Np_a ^ ν⁻¹ * P ^ (-ν⁻¹) := by
    rw [Real.div_rpow hNp0.le hP0.le, Real.rpow_neg hP0.le, div_eq_mul_inv]
  have h3 : Np_a ^ ν⁻¹ ≤ (1 + Np_a) ^ 2 := by
    have h4 : Np_a ^ ν⁻¹ ≤ (1 + Np_a) ^ ν⁻¹ :=
      Real.rpow_le_rpow hNp0.le (by linarith) (inv_nonneg.mpr hν0.le)
    have h5 : (1 + Np_a) ^ ν⁻¹ ≤ (1 + Np_a) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hL2
    rw [Real.rpow_two] at h5
    exact h4.trans h5
  have h4 : P ^ (-ν⁻¹) ≤ Np_a * μ := by
    have := mul_le_mul_of_nonneg_left hH1_mu hNp0.le
    rwa [← mul_assoc, mul_inv_cancel₀ hNp0.ne', one_mul] at this
  have hμ0 : 0 ≤ μ := le_trans (mul_nonneg (inv_nonneg.mpr hNp0.le) (Real.rpow_pos_of_pos hP0 _).le) hH1_mu
  calc (gw a 1) ^ ν⁻¹ ≤ Np_a ^ ν⁻¹ * P ^ (-ν⁻¹) := by rwa [← h2]
    _ ≤ (1 + Np_a) ^ 2 * (Np_a * μ) :=
        mul_le_mul h3 h4 (Real.rpow_pos_of_pos hP0 _).le (by positivity)
    _ ≤ (1 + Np_a) ^ 3 * μ := by
        have h5 : (1 + Np_a) ^ 2 * Np_a ≤ (1 + Np_a) ^ 3 := by
          have : Np_a ≤ 1 + Np_a := by linarith
          have := mul_le_mul_of_nonneg_left this (sq_nonneg (1 + Np_a))
          linarith
        have := mul_le_mul_of_nonneg_right h5 hμ0
        linarith

set_option maxHeartbeats 1600000 in
/-- Helper: **Corollary `rc9:fast` (#64)** given `rc9_Qfree_statement'`, `rc9_fastloc_statement'`,
`uc8_fastcol_statement'`, and `Need.FastFaInputs`. -/
theorem rc9_fast_of_fastloc {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (hQfree : rc9_Qfree_statement' PF)
    (hFastLoc : rc9_fastloc_statement' PF)
    (hFastCol : uc8_fastcol_statement' PF)
    (hFaIn : Need.FastFaInputs PF) :
    rc9_fast_statement' PF := by
  intro hν1 hν2
  have hν0 : 0 < ν := by linarith
  have hν_mem : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith, hν2.le⟩
  have hL_ge1 : 1 ≤ ν⁻¹ := (one_le_inv₀ hν0).mpr hν2.le
  have hL_le2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith
  obtain ⟨c₂, hc₂_pos, hFL_c⟩ := hFastLoc hν1 hν2
  refine ⟨c₂, hc₂_pos, fun Np ch Cf cf ηh Htarget hch hCf hcf hH => ?_⟩
  set Huse : ℝ := max (Htarget + 1) 6
  have hHuse_geH : Htarget ≤ Huse := by linarith [le_max_left (Htarget + 1) 6]
  have hHuse_geH1 : Htarget + 1 ≤ Huse := le_max_left _ _
  have hHuse_ge6 : 6 ≤ Huse := le_max_right _ _
  have hHuse0 : 0 ≤ Huse := by linarith
  obtain ⟨Mstar, _hMstar, hQfM⟩ := hQfree hν1 hν2 Np ch Cf cf ηh hch hCf hcf
  obtain ⟨Kstar_fl, _hKfl, hFLK⟩ := hFL_c Np ch Cf cf ηh Huse hch hCf hcf hHuse0
  obtain ⟨Kf_fc, Kstar_fc, _hKf_fc, _hKstar_fc, hFcC⟩ :=
    hFastCol hν1 hν2 Np ch Cf cf ηh Huse hch hCf hcf hHuse0
  obtain ⟨Kstar_fa, _hKfa, hFaK⟩ := hFaIn hν1 hν2 Np ch Cf cf ηh Htarget hch hCf hcf hH
  obtain ⟨βCF, hCF⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  set Kin_fc : ℝ := max 146 Kf_fc
  set M_fc : ℝ := max (max 149 Mstar) (Kin_fc + 3)
  have hKin146 : 146 ≤ Kin_fc := le_max_left _ _
  have hM_ge : max 149 (Kin_fc + 3) ≤ M_fc :=
    max_le ((le_max_left _ _).trans (le_max_left _ _)) (le_max_right _ _)
  set Kneed : ℝ := max (max (max 1200 (max Kstar_fl Kstar_fa)) Kstar_fc)
    (max (8 * (Kin_fc + |innerC0| + 1) + 2) (4 * (M_fc + 1) + 3 * |innerC0| + 1))
  have hKneed_pos : 0 < Kneed :=
    lt_of_lt_of_le (by norm_num) (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  refine ⟨Kneed, hKneed_pos, fun C Kcut hCH hKcut hKcut1 => ?_⟩
  have hK1200 : 1200 ≤ Kcut :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hKcut
  have hK_fl : Kstar_fl ≤ Kcut :=
    (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans (le_max_left _ _)).trans hKcut
  have hK_fa : Kstar_fa ≤ Kcut :=
    (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans (le_max_left _ _)).trans hKcut
  have hK_fc : Kstar_fc ≤ C.K := by
    have := ((le_max_right _ _).trans (le_max_left _ _)).trans hKcut; linarith
  have hK_hm : max (8 * (Kin_fc + |innerC0| + 1) + 2) (4 * (M_fc + 1) + 3 * |innerC0| + 1) ≤ C.K := by
    have := (le_max_right _ _).trans hKcut; linarith
  let Cfc : CutsData := cutsDataWithKKinM C.K Kin_fc M_fc hKin146 hM_ge hK_hm
  obtain ⟨_Nqf, βqf, hβqf_min, hQf⟩ :=
    hQfM Cfc (by rw [cutsDataWithKKinM_M]; exact (le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨Nfl, βfl, hβfl_min, hFL⟩ := hFLK C Kcut (hCH.trans hHuse_geH) hK_fl hKcut1
  obtain ⟨Nfc, βfc, hβfc_min, hFc⟩ :=
    hFcC Cfc (by rw [cutsDataWithKKinM_H]; exact hHuse_ge6)
      (by rw [cutsDataWithKKinM_Kin]; exact le_max_right _ _)
      (by rw [cutsDataWithKKinM_K]; exact hK_fc)
  obtain ⟨NFa, βfa, hβfa_min, hFa⟩ := hFaK C Kcut hCH hK_fa hKcut1
  obtain ⟨N₂, _Ne, Nlay, _Cconst, βlay, hN₂c, _hNec, _hCconst, _hβlay1, hLay⟩ :=
    rc9_layer_proved' ν (cutsDataWithK Kcut hK1200) (by linarith) hν2
  -- Enveloping polynomial `Nout`
  let Np1 : PosPoly := (PosPoly.const 1 one_pos).add Np
  let Np3 : PosPoly := Np1.mul (Np1.mul Np1)
  let Nsum : PosPoly := ((Nfl.add Nfc).add NFa).add Np1
  let Nout : PosPoly := (PosPoly.const 16 (by norm_num)).mul (Np3.mul (Nsum.mul Nsum))
  -- Asymptotic thresholds
  obtain ⟨A_Nlay, _hAl1, hA_Nlay⟩ := exists_poly_le_exp_half Nlay 2
  obtain ⟨A_Nfc, _hAf1, hA_Nfc⟩ := exists_poly_le_exp_half ((PosPoly.const 1 one_pos).add Nfc) 4
  obtain ⟨A_Np, _hAnp1, hA_Np⟩ := exists_poly_le_exp_half Np 4
  obtain ⟨A_N2, _hA2, hA_N2⟩ := exists_four_log_posPoly_le N₂
  set A_cut : ℝ :=
    max (max (max A_Nlay A_Nfc) (max A_Np A_N2))
      (max (192 * (Kcut + |innerC0| + 1)) (192 * (1 + c₂⁻¹)))
  set βstar : ℝ := max (max (max βqf βfl) (max βfc βfa)) (max (max βlay βCF) (Real.exp A_cut))
  have hβstar_min : βmin ≤ βstar :=
    hβfl_min.trans (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  refine ⟨Nout, βstar, hβstar_min, fun β hβ hβs hH => ?_⟩
  have hβ_qf : βqf ≤ β := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβs
  have hβ_fl : βfl ≤ β := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβs
  have hβ_fc : βfc ≤ β := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβs
  have hβ_fa : βfa ≤ β := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβs
  have hβ_lay : βlay ≤ β := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβs
  have hβ_CF : βCF ≤ β := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβs
  have hβ_Ac : Real.exp A_cut ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβs
  have CF := hCF β hβ_CF ν hν_mem
  have hH_Cfc : ProfileHypH1_H9 ν β Cfc Np ch Cf cf ηh :=
    profileHypH1_H9_of_K_eq (cutsDataWithKKinM_K C.K Kin_fc M_fc hKin146 hM_ge hK_hm).symm hH
  have hQfast : QualHypQ (PF.five β hβ) .fast :=
    (hQf β hβ hβ_qf hH_Cfc).1 .fast (by simp [unstableModes])
  obtain ⟨hFL_cold, hFL_hot⟩ := hFL β hβ hβ_fl hH
  have hFC_β := hFc β hβ hβ_fc hH_Cfc hQfast
  obtain ⟨hDecomp, hFa_coldGrad, hFa_stripDeriv, hFa_hot⟩ := hFa β hβ hβ_fa hH
  have hLay_β := hLay β hβ_lay
  rw [cutsDataWithK_K] at hLay_β
  obtain ⟨-, -, -, hUslope_f, hfxc1, hf_cold, -, -, -⟩ := hLay_β
  set a := refA ν β
  set P := refP ν β
  set μ := refMu ν β
  set S := PF.five β hβ
  set Z := Kcut * Real.log P
  set xc := cutPoint (-Kcut) P
  set xZ := cutPoint Kcut P
  set f := profF ν β
  set θf := Nout.eval a * P
  have ha50 : 50000 ≤ a := CF.ha
  have ha0 : 0 < a := by linarith
  have hPb : 10 ^ 8 ≤ P := CF.hPb
  have hP1 : 1 < P := by linarith
  have hP0 : 0 < P := by linarith
  have hμ0 : 0 < μ := CF.hmu
  have hAcut_le : A_cut ≤ a := by
    have h1 : A_cut ≤ Real.log β := by
      have := Real.log_le_log (Real.exp_pos A_cut) hβ_Ac; rwa [Real.log_exp] at this
    exact h1.trans CF.hloga
  have hP_pow3 : a ^ 3 / 48 ≤ P := coldFacts_a3_le_P CF
  have hlogP_le : Real.log P ≤ 2 * a := coldFacts_logP_le CF
  have hexpP : Real.exp (a / 2) ≤ P := CF.hexpP
  have hNlay_leP : Nlay.eval a ≤ P := by
    have h1 := hA_Nlay a ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hAcut_le)
    linarith [Nlay.eval_nonneg ha0.le]
  have hNfc_leP : 4 * (1 + Nfc.eval a) ≤ P := by
    have h1 := hA_Nfc a ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hAcut_le)
    simp only [PosPoly.eval_add, PosPoly.eval_const] at h1; linarith
  have hNp_leP : 4 * Np.eval a ≤ P := by
    have h1 := hA_Np a ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hAcut_le)
    linarith
  have hKP_small : 4 * (Kcut * Real.log P + |innerC0|) ≤ P :=
    kp_small_of_a3 ha50 (by linarith) (((le_max_left _ _).trans (le_max_right _ _)).trans hAcut_le)
      hlogP_le hP_pow3
  have hxc_lt1 : xc < 1 := by
    show cutPoint (-Kcut) P < 1; unfold cutPoint
    have hc0 : -innerC0 ≤ 5 / 4 := by linarith [innerC0_bounds.1]
    have hlogP1 : 1 ≤ Real.log P := by
      have h1 : Real.exp 1 ≤ P := by linarith [Real.exp_one_lt_d9]
      have := Real.log_le_log (Real.exp_pos 1) h1; rwa [Real.log_exp] at this
    have hKlog : 1200 ≤ Kcut * Real.log P := by
      have := mul_le_mul hK1200 hlogP1 zero_le_one (by linarith); linarith
    have hnum : -Kcut * Real.log P - innerC0 < 0 := by linarith
    linarith [div_neg_of_neg_of_pos hnum hP0]
  have hxc_ge12 : 1 / 2 ≤ xc :=
    (mem_Icc_half_three_of_eta hP1 (by linarith) hKP_small
      (by rw [etaCoord_cutPoint hP0, neg_mul, abs_neg,
        abs_of_nonneg (mul_nonneg (by linarith) (Real.log_nonneg hP1.le))])).1
  have hxc_small : a / ν * (1 - xc) ≤ 1 :=
    xc_small_of_a3 ha50 hν1 (by linarith) hP0
      (((le_max_left _ _).trans (le_max_right _ _)).trans hAcut_le)
      hlogP_le hP_pow3 hxc_lt1 (by unfold xc cutPoint; ring)
  have hslope_c2 : a / ν ≤ c₂ * P := by
    have h1 : 64 * c₂⁻¹ ≤ a := by
      have hA : 192 * (1 + c₂⁻¹) ≤ a := ((le_max_right _ _).trans (le_max_right _ _)).trans hAcut_le
      linarith [inv_pos.mpr hc₂_pos]
    have h2 : a / ν ≤ 2 * a := a_div_nu_le_two_a ha0.le hν1
    have h3 : 64 * a ≤ c₂ * (a ^ 3 / 48) := mul_a_le_c_a3_div_48 ha50 hc₂_pos h1
    have h4 : c₂ * (a ^ 3 / 48) ≤ c₂ * P := mul_le_mul_of_nonneg_left hP_pow3 hc₂_pos.le
    linarith
  -- Polynomial domination helpers
  have hNp1_ge1 : 1 ≤ Np1.eval a := by
    simp only [Np1, PosPoly.eval_add, PosPoly.eval_const]; linarith [Np.eval_nonneg ha0.le]
  have hNp3_eq : Np3.eval a = (1 + Np.eval a) ^ 3 := by
    simp only [Np3, Np1, PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]; ring
  have hNp3_ge1 : 1 ≤ Np3.eval a := by rw [hNp3_eq]; exact one_le_pow₀ (by linarith [Np.eval_nonneg ha0.le])
  have hNsum_ge : 1 ≤ Nsum.eval a ∧ Nfl.eval a ≤ Nsum.eval a ∧ Nfc.eval a ≤ Nsum.eval a ∧
      NFa.eval a ≤ Nsum.eval a ∧ Np.eval a ≤ Nsum.eval a := by
    simp only [Nsum, Np1, PosPoly.eval_add, PosPoly.eval_const]
    have h1 := Nfl.eval_nonneg ha0.le
    have h2 := Nfc.eval_nonneg ha0.le
    have h3 := NFa.eval_nonneg ha0.le
    have h4 := Np.eval_nonneg ha0.le
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hNout_eq : Nout.eval a = 16 * Np3.eval a * (Nsum.eval a * Nsum.eval a) := by
    simp only [Nout, PosPoly.eval_mul, PosPoly.eval_const]; ring
  have hcf_bd : |S.pinCoeff .fast| ≤ Nfc.eval a := hFC_β.2.2.2.2.2.1
  have hP_Huse_le1 : P ^ (-Huse) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1.le (by linarith)
  have hP_m5_le_mu : P ^ (1 - Huse) ≤ μ * P := by
    have h1 : P ^ (1 - Huse) ≤ P ^ (-5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1.le (by linarith)
    have h2 : P ^ (-5 : ℝ) = P ^ (-1 : ℝ) * P ^ (-4 : ℝ) := by rw [← Real.rpow_add hP0]; norm_num
    have h3 : P ^ (-1 : ℝ) ≤ (Np.eval a)⁻¹ := by
      rw [Real.rpow_neg_one]; exact inv_anti₀ (Np.eval_pos ha0.le) (by linarith)
    have h4 : P ^ (-4 : ℝ) ≤ P ^ (-ν⁻¹) * P := by
      rw [rpow_mul_eq hP0]; exact Real.rpow_le_rpow_of_exponent_le hP1.le (by linarith)
    have h5 := hH.1.2.2.1
    have h6 : (Np.eval a)⁻¹ * (P ^ (-ν⁻¹) * P) ≤ μ * P := by
      have := mul_le_mul_of_nonneg_right h5 hP0.le; linarith
    calc P ^ (1 - Huse) ≤ P ^ (-1 : ℝ) * P ^ (-4 : ℝ) := by linarith
      _ ≤ (Np.eval a)⁻¹ * (P ^ (-ν⁻¹) * P) :=
          mul_le_mul h3 h4 (Real.rpow_pos_of_pos hP0 _).le (inv_nonneg.mpr (Np.eval_nonneg ha0.le))
      _ ≤ μ * P := h6
  have h1_le_f_cold : ∀ x ∈ Icc 0 xc, 1 ≤ f x := by
    set le_val := 4 * (a * ν⁻¹)⁻¹ * Real.log (N₂.eval a)
    set xe := xc - le_val
    intro x hx
    rcases le_total x xe with hx_le | hx_ge
    · have h1 : P / Nlay.eval a ≤ f x := hf_cold x ⟨hx.1, hx_le⟩
      have h2 : 1 ≤ P / Nlay.eval a := (one_le_div (Nlay.eval_pos ha0.le)).mpr hNlay_leP
      linarith
    · have h1 : f xc + (xc - x) * P / Nlay.eval a ≤ f x := (hUslope_f x ⟨hx_ge, hx.2⟩).2
      have h2 : 0 ≤ (xc - x) * P / Nlay.eval a :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr hx.2) hP0.le) (Nlay.eval_pos ha0.le).le
      linarith
  have he1_le3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Cold side `x ∈ Icc 0 xc`
    intro x hx
    have hFLx := hFL_cold x hx
    have hphi_u : |S.phiU .fast x| ≤ Nfl.eval a * P + 1 := by
      have h1 : |S.phiU .fast x| ≤ Nfl.eval a * P * Real.exp (-(c₂ * P * (xc - x))) + P ^ (-Huse) :=
        le_trans (le_add_of_nonneg_right (by positivity))
          (le_trans (le_add_of_nonneg_right (by positivity)) hFLx)
      have he : Real.exp (-(c₂ * P * (xc - x))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg hc₂_pos.le hP0.le) (sub_nonneg.mpr hx.2)))
      have h2 := mul_le_mul_of_nonneg_left he (mul_nonneg (Nfl.eval_nonneg ha0.le) hP0.le)
      linarith
    have hphi_v : |S.phiV .fast x| ≤ Nfl.eval a * P + 1 := by
      have h1 : |S.phiV .fast x| ≤ Nfl.eval a * P * Real.exp (-(c₂ * P * (xc - x))) + P ^ (-Huse) :=
        le_trans (le_add_of_nonneg_left (abs_nonneg _))
          (le_trans (le_add_of_nonneg_right (by positivity)) hFLx)
      have he : Real.exp (-(c₂ * P * (xc - x))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg hc₂_pos.le hP0.le) (sub_nonneg.mpr hx.2)))
      have h2 := mul_le_mul_of_nonneg_left he (mul_nonneg (Nfl.eval_nonneg ha0.le) hP0.le)
      linarith
    have hFa_bd : |refFaU ν β x| + |refFaV ν β x| ≤ 2 * Np.eval a * P := by
      have h1 := hH.2.2.2.2.2.2.2.2.2 x hx.1
      have h2 : 1 + x ≤ 2 := by linarith [hx.2, hxc_lt1]
      have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (Np.eval_nonneg ha0.le) hP0.le)
      linarith
    have hNsum_sq_ge : Nsum.eval a ≤ Nsum.eval a * Nsum.eval a :=
      le_mul_of_one_le_right (by linarith [hNsum_ge.1]) hNsum_ge.1
    have hchiU_le : |S.chiU .fast x| ≤ θf := by
      rw [(hDecomp x hx.1).1]
      have h1 := fast_remainder hphi_u hcf_bd
        (le_trans (le_add_of_nonneg_right (abs_nonneg _)) hFa_bd) (Nfc.eval_nonneg ha0.le)
      have h2 : Nfl.eval a * P + 1 + Nfc.eval a * (2 * Np.eval a * P) ≤ θf := by
        unfold θf; rw [hNout_eq]
        have h3 : Nfl.eval a + 1 + 2 * Nfc.eval a * Np.eval a ≤ 16 * Np3.eval a * (Nsum.eval a * Nsum.eval a) := by
          have hs1 : Nfl.eval a + 1 ≤ 2 * (Nsum.eval a * Nsum.eval a) := by linarith [hNsum_ge.1, hNsum_ge.2.1, hNsum_sq_ge]
          have hs2 : Nfc.eval a * Np.eval a ≤ Nsum.eval a * Nsum.eval a :=
            mul_le_mul hNsum_ge.2.2.1 hNsum_ge.2.2.2.2 (Np.eval_nonneg ha0.le) (by linarith [hNsum_ge.1])
          have hnn : 0 ≤ Nsum.eval a * Nsum.eval a :=
            mul_nonneg (by linarith [hNsum_ge.1]) (by linarith [hNsum_ge.1])
          have : 4 * (Nsum.eval a * Nsum.eval a) ≤ 16 * Np3.eval a * (Nsum.eval a * Nsum.eval a) := by
            have := mul_le_mul_of_nonneg_right (show 4 ≤ 16 * Np3.eval a by linarith) hnn; linarith
          linarith
        have h4 := mul_le_mul_of_nonneg_right h3 hP0.le
        linarith
      exact h1.trans h2
    have hchiV_le : |S.chiV .fast x| ≤ θf := by
      rw [(hDecomp x hx.1).2.1]
      have h1 := fast_remainder hphi_v hcf_bd
        (le_trans (le_add_of_nonneg_left (abs_nonneg _)) hFa_bd) (Nfc.eval_nonneg ha0.le)
      have h2 : Nfl.eval a * P + 1 + Nfc.eval a * (2 * Np.eval a * P) ≤ θf := by
        unfold θf; rw [hNout_eq]
        have h3 : Nfl.eval a + 1 + 2 * Nfc.eval a * Np.eval a ≤ 16 * Np3.eval a * (Nsum.eval a * Nsum.eval a) := by
          have hs1 : Nfl.eval a + 1 ≤ 2 * (Nsum.eval a * Nsum.eval a) := by linarith [hNsum_ge.1, hNsum_ge.2.1, hNsum_sq_ge]
          have hs2 : Nfc.eval a * Np.eval a ≤ Nsum.eval a * Nsum.eval a :=
            mul_le_mul hNsum_ge.2.2.1 hNsum_ge.2.2.2.2 (Np.eval_nonneg ha0.le) (by linarith [hNsum_ge.1])
          have hnn : 0 ≤ Nsum.eval a * Nsum.eval a :=
            mul_nonneg (by linarith [hNsum_ge.1]) (by linarith [hNsum_ge.1])
          have : 4 * (Nsum.eval a * Nsum.eval a) ≤ 16 * Np3.eval a * (Nsum.eval a * Nsum.eval a) := by
            have := mul_le_mul_of_nonneg_right (show 4 ≤ 16 * Np3.eval a by linarith) hnn; linarith
          linarith
        have h4 := mul_le_mul_of_nonneg_right h3 hP0.le
        linarith
      exact h1.trans h2
    have hphi'u : |deriv (S.phiU .fast) x| ≤
        Nfl.eval a * P ^ 2 * Real.exp (-(c₂ * P * (xc - x))) + P ^ (1 - Huse) := by
      have h1 : P⁻¹ * |deriv (S.phiU .fast) x| ≤
          Nfl.eval a * P * Real.exp (-(c₂ * P * (xc - x))) + P ^ (-Huse) := by
        have : 0 ≤ |S.phiU .fast x| + |S.phiV .fast x| := by positivity
        have : 0 ≤ P⁻¹ * |deriv (S.phiV .fast) x| := by positivity
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hP0.le
      rw [← mul_assoc, mul_inv_cancel₀ hP0.ne', one_mul] at h2
      have h3 : P * P ^ (-Huse) = P ^ (1 - Huse) := by
        rw [mul_rpow_eq hP0, ← sub_eq_add_neg]
      linarith
    have hphi'v : |deriv (S.phiV .fast) x| ≤
        Nfl.eval a * P ^ 2 * Real.exp (-(c₂ * P * (xc - x))) + P ^ (1 - Huse) := by
      have h1 : P⁻¹ * |deriv (S.phiV .fast) x| ≤
          Nfl.eval a * P * Real.exp (-(c₂ * P * (xc - x))) + P ^ (-Huse) := by
        have : 0 ≤ |S.phiU .fast x| + |S.phiV .fast x| := by positivity
        have : 0 ≤ P⁻¹ * |deriv (S.phiU .fast) x| := by positivity
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hP0.le
      rw [← mul_assoc, mul_inv_cancel₀ hP0.ne', one_mul] at h2
      have h3 : P * P ^ (-Huse) = P ^ (1 - Huse) := by
        rw [mul_rpow_eq hP0, ← sub_eq_add_neg]
      linarith
    refine ⟨hchiU_le, hchiU_le.trans (le_mul_of_one_le_right (mul_nonneg (Nout.eval_nonneg ha0.le) hP0.le)
      (h1_le_f_cold x hx)), hchiV_le, ?_, ?_⟩
    · -- `gwNu a ν x * |deriv (S.chiU .fast) x| ≤ θf * μ * P`
      rw [(hDecomp x hx.1).2.2.1]
      have htri := fast_remainder hphi'u hcf_bd
        (le_rfl : |deriv (refFaU ν β) x| ≤ |deriv (refFaU ν β) x|) (Nfc.eval_nonneg ha0.le)
      have hmul := mul_le_mul_of_nonneg_left htri (gwNu_pos' a ν x).le
      have hgw_exp : gwNu a ν x * Real.exp (-(c₂ * P * (xc - x))) ≤ 3 * Np3.eval a * μ := by
        have h1 := gwNu_mul_exp_cold_le ha0 hν0 hx.1 hx.2 hxc_lt1.le hslope_c2
        have h2 := gwNu_xc_le_e_one ha0 hν0 (by linarith [hx.1, hx.2]) hxc_lt1.le hxc_small
        have h3 := gwNu_one_le_mu hν1 hν2 hP1 (Np.eval_pos ha0.le) hH.1.2.1 hH.1.2.2.1
        rw [← hNp3_eq] at h3
        calc gwNu a ν x * Real.exp (-(c₂ * P * (xc - x))) ≤ gwNu a ν xc := h1
          _ ≤ Real.exp 1 * gwNu a ν 1 := h2
          _ ≤ 3 * (Np3.eval a * μ) := mul_le_mul he1_le3 h3 (gwNu_pos' a ν 1).le (by norm_num)
          _ = 3 * Np3.eval a * μ := by ring
      have hterm1 : gwNu a ν x * (Nfl.eval a * P ^ 2 * Real.exp (-(c₂ * P * (xc - x)))) ≤
          3 * Np3.eval a * Nfl.eval a * μ * P ^ 2 := by
        have heq : gwNu a ν x * (Nfl.eval a * P ^ 2 * Real.exp (-(c₂ * P * (xc - x)))) =
            (Nfl.eval a * P ^ 2) * (gwNu a ν x * Real.exp (-(c₂ * P * (xc - x)))) := by ring
        rw [heq]
        have := mul_le_mul_of_nonneg_left hgw_exp (mul_nonneg (Nfl.eval_nonneg ha0.le) (sq_nonneg P))
        linarith
      have hterm2 : gwNu a ν x * P ^ (1 - Huse) ≤ μ * P ^ 2 := by
        have h1 := mul_le_mul (gwNu_le_one_of_nonneg ha0.le hν0 x) hP_m5_le_mu
          (Real.rpow_pos_of_pos hP0 _).le zero_le_one
        have h2 : μ * P ≤ μ * P ^ 2 := by
          have := mul_le_mul_of_nonneg_left hP1.le (mul_nonneg hμ0.le hP0.le)
          have e : μ * P * P = μ * P ^ 2 := by ring
          linarith
        linarith
      have hterm3 : gwNu a ν x * (Nfc.eval a * |deriv (refFaU ν β) x|) ≤
          Nfc.eval a * NFa.eval a * μ * P ^ 2 := by
        have heq : gwNu a ν x * (Nfc.eval a * |deriv (refFaU ν β) x|) =
            Nfc.eval a * (gwNu a ν x * |deriv (refFaU ν β) x|) := by ring
        rw [heq]
        have := mul_le_mul_of_nonneg_left (hFa_coldGrad x hx).1 (Nfc.eval_nonneg ha0.le)
        linarith
      have hcoef : 3 * Np3.eval a * Nfl.eval a + 1 + Nfc.eval a * NFa.eval a ≤ Nout.eval a := by
        rw [hNout_eq]
        have h1 : Nfl.eval a ≤ Nsum.eval a * Nsum.eval a := hNsum_ge.2.1.trans hNsum_sq_ge
        have h2 : Nfc.eval a * NFa.eval a ≤ Nsum.eval a * Nsum.eval a :=
          mul_le_mul hNsum_ge.2.2.1 hNsum_ge.2.2.2.1 (NFa.eval_nonneg ha0.le) (by linarith [hNsum_ge.1])
        have h3 : 1 ≤ Np3.eval a * (Nsum.eval a * Nsum.eval a) :=
          one_le_mul_of_one_le_of_one_le hNp3_ge1 (hNsum_ge.1.trans hNsum_sq_ge)
        have h4 : Nfc.eval a * NFa.eval a ≤ Np3.eval a * (Nsum.eval a * Nsum.eval a) :=
          h2.trans (le_mul_of_one_le_left (mul_nonneg (by linarith [hNsum_ge.1]) (by linarith [hNsum_ge.1])) hNp3_ge1)
        have h5 : 3 * Np3.eval a * Nfl.eval a ≤ 3 * Np3.eval a * (Nsum.eval a * Nsum.eval a) :=
          mul_le_mul_of_nonneg_left h1 (by linarith [hNp3_ge1])
        have hnn : 0 ≤ Np3.eval a * (Nsum.eval a * Nsum.eval a) :=
          mul_nonneg (by linarith [hNp3_ge1]) (mul_nonneg (by linarith [hNsum_ge.1]) (by linarith [hNsum_ge.1]))
        linarith
      have htot := mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ μ * P ^ 2)
      have heq1 : gwNu a ν x * (Nfl.eval a * P ^ 2 * Real.exp (-(c₂ * P * (xc - x))) + P ^ (1 - Huse) +
          Nfc.eval a * |deriv (refFaU ν β) x|) =
          gwNu a ν x * (Nfl.eval a * P ^ 2 * Real.exp (-(c₂ * P * (xc - x)))) +
          gwNu a ν x * P ^ (1 - Huse) + gwNu a ν x * (Nfc.eval a * |deriv (refFaU ν β) x|) := by ring
      have heq2 : 3 * Np3.eval a * Nfl.eval a * μ * P ^ 2 + μ * P ^ 2 + Nfc.eval a * NFa.eval a * μ * P ^ 2 =
          (3 * Np3.eval a * Nfl.eval a + 1 + Nfc.eval a * NFa.eval a) * (μ * P ^ 2) := by ring
      have heq3 : Nout.eval a * (μ * P ^ 2) = Nout.eval a * P * μ * P := by ring
      change gwNu a ν x * |deriv (S.phiU .fast) x - S.pinCoeff .fast * deriv (refFaU ν β) x| ≤
        Nout.eval a * P * μ * P
      linarith
    · -- `gw a x * |deriv (S.chiV .fast) x| ≤ θf`
      rw [(hDecomp x hx.1).2.2.2]
      have htri := fast_remainder hphi'v hcf_bd
        (le_rfl : |deriv (refFaV ν β) x| ≤ |deriv (refFaV ν β) x|) (Nfc.eval_nonneg ha0.le)
      have hmul := mul_le_mul_of_nonneg_left htri (gw_pos a x).le
      have hgw_exp : gw a x * Real.exp (-(c₂ * P * (xc - x))) ≤ 3 * Np.eval a / P := by
        have ha_le_anu : a ≤ a / ν := (le_div_iff₀ hν0).mpr (mul_le_of_le_one_right ha0.le hν2.le)
        have h1 := gw_mul_exp_cold_le ha0 hx.1 hx.2 hxc_lt1.le (ha_le_anu.trans hslope_c2)
        have h2 : gw a xc ≤ Real.exp 1 * gw a 1 := by
          have h3 := gwNu_xc_le_e_one (ν := 1) ha0 one_pos (by linarith [hx.1, hx.2]) hxc_lt1.le (by
            have : a * (1 - xc) ≤ a / ν * (1 - xc) := mul_le_mul_of_nonneg_right ha_le_anu (sub_nonneg.mpr hxc_lt1.le)
            linarith)
          simpa [gwNu, gw] using h3
        have h3 : gw a 1 ≤ Np.eval a / P := (le_div_iff₀ hP0).mpr (by linarith [hH.1.2.1])
        calc gw a x * Real.exp (-(c₂ * P * (xc - x))) ≤ gw a xc := h1
          _ ≤ Real.exp 1 * gw a 1 := h2
          _ ≤ 3 * (Np.eval a / P) := mul_le_mul he1_le3 h3 (gw_pos a 1).le (by norm_num)
          _ = 3 * Np.eval a / P := by ring
      have hterm1 : gw a x * (Nfl.eval a * P ^ 2 * Real.exp (-(c₂ * P * (xc - x)))) ≤
          3 * Nfl.eval a * Np.eval a * P := by
        have heq : gw a x * (Nfl.eval a * P ^ 2 * Real.exp (-(c₂ * P * (xc - x)))) =
            (Nfl.eval a * P ^ 2) * (gw a x * Real.exp (-(c₂ * P * (xc - x)))) := by ring
        rw [heq]
        have := mul_le_mul_of_nonneg_left hgw_exp (mul_nonneg (Nfl.eval_nonneg ha0.le) (sq_nonneg P))
        have e : Nfl.eval a * P ^ 2 * (3 * Np.eval a / P) = 3 * Nfl.eval a * Np.eval a * P := by
          field_simp [hP0.ne']
        linarith
      have hterm2 : gw a x * P ^ (1 - Huse) ≤ P := by
        have h1 : P ^ (1 - Huse) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1.le (by linarith)
        have h2 := mul_le_mul (gw_le_one_of_nonneg ha0.le x) h1 (Real.rpow_pos_of_pos hP0 _).le zero_le_one
        linarith
      have hterm3 : gw a x * (Nfc.eval a * |deriv (refFaV ν β) x|) ≤
          Nfc.eval a * NFa.eval a * P := by
        have heq : gw a x * (Nfc.eval a * |deriv (refFaV ν β) x|) =
            Nfc.eval a * (gw a x * |deriv (refFaV ν β) x|) := by ring
        rw [heq]
        have := mul_le_mul_of_nonneg_left (hFa_coldGrad x hx).2 (Nfc.eval_nonneg ha0.le)
        linarith
      have hcoef : 3 * Nfl.eval a * Np.eval a + 1 + Nfc.eval a * NFa.eval a ≤ Nout.eval a := by
        rw [hNout_eq]
        have h1 : Nfl.eval a * Np.eval a ≤ Nsum.eval a * Nsum.eval a :=
          mul_le_mul hNsum_ge.2.1 hNsum_ge.2.2.2.2 (Np.eval_nonneg ha0.le) (by linarith [hNsum_ge.1])
        have h2 : Nfc.eval a * NFa.eval a ≤ Nsum.eval a * Nsum.eval a :=
          mul_le_mul hNsum_ge.2.2.1 hNsum_ge.2.2.2.1 (NFa.eval_nonneg ha0.le) (by linarith [hNsum_ge.1])
        have h3 : 1 ≤ Nsum.eval a * Nsum.eval a := hNsum_ge.1.trans hNsum_sq_ge
        have h4 : 5 * (Nsum.eval a * Nsum.eval a) ≤ 16 * Np3.eval a * (Nsum.eval a * Nsum.eval a) := by
          have := mul_le_mul_of_nonneg_right (show 5 ≤ 16 * Np3.eval a by linarith)
            (mul_nonneg (Nsum.eval_nonneg ha0.le) (Nsum.eval_nonneg ha0.le))
          linarith
        linarith
      have htot := mul_le_mul_of_nonneg_right hcoef hP0.le
      have heq1 : gw a x * (Nfl.eval a * P ^ 2 * Real.exp (-(c₂ * P * (xc - x))) + P ^ (1 - Huse) +
          Nfc.eval a * |deriv (refFaV ν β) x|) =
          gw a x * (Nfl.eval a * P ^ 2 * Real.exp (-(c₂ * P * (xc - x)))) +
          gw a x * P ^ (1 - Huse) + gw a x * (Nfc.eval a * |deriv (refFaV ν β) x|) := by ring
      have heq2 : 3 * Nfl.eval a * Np.eval a * P + P + Nfc.eval a * NFa.eval a * P =
          (3 * Nfl.eval a * Np.eval a + 1 + Nfc.eval a * NFa.eval a) * P := by ring
      change gw a x * |deriv (S.phiV .fast) x - S.pinCoeff .fast * deriv (refFaV ν β) x| ≤
        Nout.eval a * P
      linarith
  · -- (2) Strip `x ≥ 0`, `|etaCoord P x| ≤ Z`
    intro x hx hη
    obtain ⟨hx12, hx3⟩ := mem_Icc_half_three_of_eta hP1 (by linarith) hKP_small hη
    have hFC_val := (hFC_β.1 x hx).1
    have hFC_der := hFC_β.2.1 x ⟨hx, hx3⟩
    have hFa_val := hH.2.2.2.2.2.2.2.2.2 x hx
    have hFa_der := hFa_stripDeriv x hx hη
    have h1x4 : 1 + x ≤ 4 := by linarith
    have hu_le : |S.chiU .fast x| ≤ |S.phiU .fast x| + Nfc.eval a * |refFaU ν β x| := by
      rw [(hDecomp x hx).1]; exact fast_remainder le_rfl hcf_bd le_rfl (Nfc.eval_nonneg ha0.le)
    have hv_le : |S.chiV .fast x| ≤ |S.phiV .fast x| + Nfc.eval a * |refFaV ν β x| := by
      rw [(hDecomp x hx).2.1]; exact fast_remainder le_rfl hcf_bd le_rfl (Nfc.eval_nonneg ha0.le)
    have hu'_le : |deriv (S.chiU .fast) x| ≤ |deriv (S.phiU .fast) x| + Nfc.eval a * |deriv (refFaU ν β) x| := by
      rw [(hDecomp x hx).2.2.1]; exact fast_remainder le_rfl hcf_bd le_rfl (Nfc.eval_nonneg ha0.le)
    have hv'_le : |deriv (S.chiV .fast) x| ≤ |deriv (S.phiV .fast) x| + Nfc.eval a * |deriv (refFaV ν β) x| := by
      rw [(hDecomp x hx).2.2.2]; exact fast_remainder le_rfl hcf_bd le_rfl (Nfc.eval_nonneg ha0.le)
    have hphi_v_bd : |S.phiU .fast x| + |S.phiV .fast x| ≤ 4 * Nfc.eval a * P := by
      have := mul_le_mul_of_nonneg_left h1x4 (mul_nonneg (Nfc.eval_nonneg ha0.le) hP0.le); linarith
    have hFa_v_bd : |refFaU ν β x| + |refFaV ν β x| ≤ 4 * Np.eval a * P := by
      have := mul_le_mul_of_nonneg_left h1x4 (mul_nonneg (Np.eval_nonneg ha0.le) hP0.le); linarith
    have hphi_d_bd : P⁻¹ * (|deriv (S.phiU .fast) x| + |deriv (S.phiV .fast) x|) ≤ Nfc.eval a * P := by
      have := mul_le_mul_of_nonneg_left hFC_der (inv_nonneg.mpr hP0.le)
      have e : P⁻¹ * (Nfc.eval a * P ^ 2) = Nfc.eval a * P := by field_simp [hP0.ne']
      linarith
    have hsum_val : |S.chiU .fast x| + |S.chiV .fast x| +
        P⁻¹ * (|deriv (S.chiU .fast) x| + |deriv (S.chiV .fast) x|) ≤
        (5 * Nfc.eval a + 4 * Nfc.eval a * Np.eval a + Nfc.eval a * NFa.eval a) * P := by
      have h1 : Nfc.eval a * (|refFaU ν β x| + |refFaV ν β x|) ≤ 4 * Nfc.eval a * Np.eval a * P := by
        have := mul_le_mul_of_nonneg_left hFa_v_bd (Nfc.eval_nonneg ha0.le); linarith
      have h2 : P⁻¹ * (Nfc.eval a * (|deriv (refFaU ν β) x| + |deriv (refFaV ν β) x|)) ≤
          Nfc.eval a * NFa.eval a * P := by
        have heq : P⁻¹ * (Nfc.eval a * (|deriv (refFaU ν β) x| + |deriv (refFaV ν β) x|)) =
            Nfc.eval a * (P⁻¹ * (|deriv (refFaU ν β) x| + |deriv (refFaV ν β) x|)) := by ring
        rw [heq]
        have := mul_le_mul_of_nonneg_left hFa_der (Nfc.eval_nonneg ha0.le); linarith
      have h3 := mul_le_mul_of_nonneg_left (add_le_add hu'_le hv'_le) (inv_nonneg.mpr hP0.le)
      linarith
    have hcoef : 5 * Nfc.eval a + 4 * Nfc.eval a * Np.eval a + Nfc.eval a * NFa.eval a ≤ Nout.eval a := by
      rw [hNout_eq]
      have hsq : Nsum.eval a ≤ Nsum.eval a * Nsum.eval a :=
        le_mul_of_one_le_right (by linarith [hNsum_ge.1]) hNsum_ge.1
      have h1 : Nfc.eval a ≤ Nsum.eval a * Nsum.eval a := hNsum_ge.2.2.1.trans hsq
      have h2 : Nfc.eval a * Np.eval a ≤ Nsum.eval a * Nsum.eval a :=
        mul_le_mul hNsum_ge.2.2.1 hNsum_ge.2.2.2.2 (Np.eval_nonneg ha0.le) (by linarith [hNsum_ge.1])
      have h3 : Nfc.eval a * NFa.eval a ≤ Nsum.eval a * Nsum.eval a :=
        mul_le_mul hNsum_ge.2.2.1 hNsum_ge.2.2.2.1 (NFa.eval_nonneg ha0.le) (by linarith [hNsum_ge.1])
      have h4 : 10 * (Nsum.eval a * Nsum.eval a) ≤ 16 * Np3.eval a * (Nsum.eval a * Nsum.eval a) := by
        have := mul_le_mul_of_nonneg_right (show 10 ≤ 16 * Np3.eval a by linarith)
          (mul_nonneg (Nsum.eval_nonneg ha0.le) (Nsum.eval_nonneg ha0.le))
        linarith
      linarith
    exact hsum_val.trans (mul_le_mul_of_nonneg_right hcoef hP0.le)
  · -- (3) Hot side `x ≥ xZ`
    intro x hx
    have hxZ0 : 0 ≤ xZ := by
      have := (mem_Icc_half_three_of_eta hP1 (by linarith) hKP_small
        (by rw [etaCoord_cutPoint hP0, abs_of_nonneg (mul_nonneg (show (0 : ℝ) ≤ Kcut by linarith) (Real.log_nonneg hP1.le))])).1
      linarith
    have hx0 : 0 ≤ x := hxZ0.trans hx
    have h1x : 1 ≤ 1 + x := by linarith
    have hFLx := hFL_hot x hx
    have hFC_val := (hFC_β.1 x hx0).1
    have hFa_val := hH.2.2.2.2.2.2.2.2.2 x hx0
    obtain ⟨hFa'_v, hFa_u⟩ := hFa_hot x hx
    have hNsum_sq_ge : Nsum.eval a ≤ Nsum.eval a * Nsum.eval a :=
      le_mul_of_one_le_right (by linarith [hNsum_ge.1]) hNsum_ge.1
    refine ⟨?_, ?_, ?_⟩
    · -- `|S.chiV .fast x| ≤ θf * (1 + x)`
      rw [(hDecomp x hx0).2.1]
      have h1 := fast_remainder
        (le_trans (le_add_of_nonneg_left (abs_nonneg _)) hFC_val)
        hcf_bd
        (le_trans (le_add_of_nonneg_left (abs_nonneg _)) hFa_val)
        (Nfc.eval_nonneg ha0.le)
      have hcoef : Nfc.eval a + Nfc.eval a * Np.eval a ≤ Nout.eval a := by
        rw [hNout_eq]
        have h2 : Nfc.eval a ≤ Nsum.eval a * Nsum.eval a := hNsum_ge.2.2.1.trans hNsum_sq_ge
        have h3 : Nfc.eval a * Np.eval a ≤ Nsum.eval a * Nsum.eval a :=
          mul_le_mul hNsum_ge.2.2.1 hNsum_ge.2.2.2.2 (Np.eval_nonneg ha0.le) (by linarith [hNsum_ge.1])
        have h4 : 2 * (Nsum.eval a * Nsum.eval a) ≤ 16 * Np3.eval a * (Nsum.eval a * Nsum.eval a) := by
          have := mul_le_mul_of_nonneg_right (show 2 ≤ 16 * Np3.eval a by linarith)
            (mul_nonneg (Nsum.eval_nonneg ha0.le) (Nsum.eval_nonneg ha0.le))
          linarith
        linarith
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hP0.le) (by linarith : 0 ≤ 1 + x)
      have heq : Nfc.eval a * P * (1 + x) + Nfc.eval a * (Np.eval a * P * (1 + x)) =
          (Nfc.eval a + Nfc.eval a * Np.eval a) * P * (1 + x) := by ring
      exact h1.trans (heq ▸ h2)
    · -- `|deriv (S.chiV .fast) x| ≤ θf * P * exp (-c₂ P (x - xZ)) + Nout(a) * (1 + x)`
      rw [(hDecomp x hx0).2.2.2]
      have hphi'v : |deriv (S.phiV .fast) x| ≤
          Nfl.eval a * P ^ 2 * Real.exp (-(c₂ * P * (x - xZ))) + P ^ (1 - Huse) * (1 + x) := by
        have h1 : P⁻¹ * |deriv (S.phiV .fast) x| ≤
            Nfl.eval a * P * Real.exp (-(c₂ * P * (x - xZ))) + P ^ (-Huse) * (1 + x) := by
          have : 0 ≤ |S.phiU .fast x| + |S.phiV .fast x| := by positivity
          have : 0 ≤ P⁻¹ * |deriv (S.phiU .fast) x| := by positivity
          linarith
        have h2 := mul_le_mul_of_nonneg_left h1 hP0.le
        rw [← mul_assoc, mul_inv_cancel₀ hP0.ne', one_mul] at h2
        have h3 : P * (P ^ (-Huse) * (1 + x)) = P ^ (1 - Huse) * (1 + x) := by
          rw [← mul_assoc, mul_rpow_eq hP0, ← sub_eq_add_neg]
        linarith
      have h1 := fast_remainder hphi'v hcf_bd hFa'_v (Nfc.eval_nonneg ha0.le)
      have hP1H : P ^ (1 - Huse) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1.le (by linarith)
      have hcoef1 : Nfl.eval a ≤ Nout.eval a := by
        rw [hNout_eq]
        have h2 : Nfl.eval a ≤ Nsum.eval a * Nsum.eval a := hNsum_ge.2.1.trans hNsum_sq_ge
        have h3 := mul_le_mul_of_nonneg_right (show 1 ≤ 16 * Np3.eval a by linarith)
          (mul_nonneg (Nsum.eval_nonneg ha0.le) (Nsum.eval_nonneg ha0.le))
        linarith
      have hcoef2 : 1 + Nfc.eval a * NFa.eval a ≤ Nout.eval a := by
        rw [hNout_eq]
        have h2 : Nfc.eval a * NFa.eval a ≤ Nsum.eval a * Nsum.eval a :=
          mul_le_mul hNsum_ge.2.2.1 hNsum_ge.2.2.2.1 (NFa.eval_nonneg ha0.le) (by linarith [hNsum_ge.1])
        have h3 : 1 ≤ Nsum.eval a * Nsum.eval a := hNsum_ge.1.trans hNsum_sq_ge
        have h4 := mul_le_mul_of_nonneg_right (show 2 ≤ 16 * Np3.eval a by linarith)
          (mul_nonneg (Nsum.eval_nonneg ha0.le) (Nsum.eval_nonneg ha0.le))
        linarith
      have ht1 : Nfl.eval a * P ^ 2 * Real.exp (-(c₂ * P * (x - xZ))) ≤
          θf * P * Real.exp (-(c₂ * P * (x - xZ))) := by
        unfold θf
        have h1' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef1 (sq_nonneg P))
          (Real.exp_pos (-(c₂ * P * (x - xZ)))).le
        have heq : Nout.eval a * P ^ 2 * Real.exp (-(c₂ * P * (x - xZ))) =
            Nout.eval a * P * P * Real.exp (-(c₂ * P * (x - xZ))) := by ring
        linarith
      have ht2 : P ^ (1 - Huse) * (1 + x) + Nfc.eval a * (NFa.eval a * (1 + x)) ≤ Nout.eval a * (1 + x) := by
        have h3 : P ^ (1 - Huse) * (1 + x) ≤ 1 * (1 + x) := mul_le_mul_of_nonneg_right hP1H (by linarith)
        have h4 := mul_le_mul_of_nonneg_right hcoef2 (by linarith : 0 ≤ 1 + x)
        have heq : 1 * (1 + x) + Nfc.eval a * (NFa.eval a * (1 + x)) =
            (1 + Nfc.eval a * NFa.eval a) * (1 + x) := by ring
        linarith
      linarith
    · -- `|S.chiU .fast x| + |deriv (S.chiU .fast) x| ≤ P ^ (-Htarget) * (1 + x) ^ 3`
      have hx_fc : cutPoint Kf_fc P ≤ x := by
        have hKf_le : Kf_fc ≤ Kcut := by
          have h2 : 8 * (Kin_fc + |innerC0| + 1) + 2 ≤ Kcut := (le_max_left _ _).trans ((le_max_right _ _).trans hKcut)
          have h3 : Kf_fc ≤ Kin_fc := le_max_right _ _
          have h4 : 0 ≤ |innerC0| := abs_nonneg _
          linarith
        exact (cutPoint_mono hP1.le hKf_le).trans hx
      have hphi_u_hot := hFC_β.2.2.1 x hx_fc
      rw [(hDecomp x hx0).1, (hDecomp x hx0).2.2.1]
      have hu1 := fast_remainder le_rfl hcf_bd le_rfl (Nfc.eval_nonneg ha0.le)
        (φ := S.phiU .fast x) (c := S.pinCoeff .fast) (F := refFaU ν β x)
      have hu2 := fast_remainder le_rfl hcf_bd le_rfl (Nfc.eval_nonneg ha0.le)
        (φ := deriv (S.phiU .fast) x) (c := S.pinCoeff .fast) (F := deriv (refFaU ν β) x)
      have h1x_le3 : 1 + x ≤ (1 + x) ^ 3 := by
        have : (1 + x) ^ 1 ≤ (1 + x) ^ 3 := pow_le_pow_right₀ h1x (by norm_num)
        simpa using this
      have ht1 : P ^ (-Huse) * (1 + x) ≤ (1 / 2) * P ^ (-Htarget) * (1 + x) ^ 3 := by
        have h1 : P ^ (-Huse) ≤ P ^ (-(Htarget + 1)) :=
          Real.rpow_le_rpow_of_exponent_le hP1.le (by linarith)
        have h2 : P ^ (-(Htarget + 1)) = P⁻¹ * P ^ (-Htarget) := by
          rw [← Real.rpow_neg_one P, ← Real.rpow_add hP0]; congr 1; ring
        have h3 : P⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hP0 (by norm_num)]; linarith
        have h4 : P ^ (-Huse) ≤ (1 / 2) * P ^ (-Htarget) := by
          calc P ^ (-Huse) ≤ P⁻¹ * P ^ (-Htarget) := by rwa [← h2]
            _ ≤ (1 / 2) * P ^ (-Htarget) := mul_le_mul_of_nonneg_right h3 (Real.rpow_pos_of_pos hP0 _).le
        exact mul_le_mul h4 h1x_le3 (by linarith) (by positivity)
      have ht2 : Nfc.eval a * (P ^ (-(Htarget + 2)) * (1 + x) ^ 3) ≤
          (1 / 2) * P ^ (-Htarget) * (1 + x) ^ 3 := by
        have h1 : P ^ (-(Htarget + 2)) = P ^ (-2 : ℝ) * P ^ (-Htarget) := by
          rw [← Real.rpow_add hP0]; congr 1; ring
        have h2 : Nfc.eval a * P ^ (-2 : ℝ) ≤ 1 / 2 := by
          have hP2 : P ^ (-2 : ℝ) = (P ^ 2)⁻¹ := by
            rw [Real.rpow_neg hP0.le, Real.rpow_two]
          rw [hP2, ← div_eq_mul_inv, div_le_iff₀ (sq_pos_of_pos hP0)]
          have hPsq : P ≤ P ^ 2 := by
            have := mul_le_mul_of_nonneg_right hP1.le hP0.le
            have e : P * P = P ^ 2 := (sq P).symm
            linarith
          linarith [hNfc_leP]
        have h3 : Nfc.eval a * P ^ (-(Htarget + 2)) ≤ (1 / 2) * P ^ (-Htarget) := by
          rw [h1, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos hP0 _).le
        have h4 := mul_le_mul_of_nonneg_right h3 (pow_nonneg (by linarith : 0 ≤ 1 + x) 3)
        linarith
      have hFa_mul := mul_le_mul_of_nonneg_left hFa_u (Nfc.eval_nonneg ha0.le)
      linarith

/-- **Corollary `rc9:fast` (#64, paper line 29440)**, chaining within-track `rc9_layer_proved'`
(`DynVIIC2`), `rc9_Qfree_of` (`DynVIIC3`), and `rc9_fastloc_of` so only `uc8_fastcol_statement'`
and literal `Need.*` inputs remain. -/
theorem rc9_fast_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (hFastCol : uc8_fastcol_statement' PF)
    (hQIn : Need.QfreeInputs PF)
    (hFLIn : Need.FastLocInputs PF)
    (hFaIn : Need.FastFaInputs PF) :
    rc9_fast_statement' PF :=
  rc9_fast_of_fastloc PF (rc9_Qfree_of PF hQIn) (rc9_fastloc_of PF hFastCol hQIn hFLIn) hFastCol hFaIn

/-! ### 3. Corollary `rc9:relfour` (#66, paper line 29605) -/

/-- Local copy of `RelativeFuel.ode_min_principle_strict` (only depends on pre-built `ODEComparison`). -/
private lemma ode_min_principle_strict' {α β d : ℝ} {b κ Y : ℝ → ℝ} (hd : 0 ≤ d)
    (hY : ContinuousOn Y (Icc α β)) (hκ : ∀ x ∈ Ioo α β, 0 ≤ κ x)
    (hL : ∀ x ∈ Ioo α β, 0 < odeOp d b κ Y x)
    (hα : 0 ≤ Y α) (hβ : 0 ≤ Y β) : ∀ x ∈ Icc α β, 0 ≤ Y x := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x₁, hx₁, hneg⟩ := hcon
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨x₁, hx₁⟩ hY
  have hmin' := hmin
  rw [isMinOn_iff] at hmin'
  have hY0 : Y x₀ < 0 := lt_of_le_of_lt (hmin' x₁ hx₁) hneg
  have h1 : α < x₀ := lt_of_le_of_ne hx₀.1 (fun h => by rw [← h] at hY0; linarith)
  have h2 : x₀ < β := lt_of_le_of_ne hx₀.2 (fun h => by rw [h] at hY0; linarith)
  have hnhds : Icc α β ∈ 𝓝 x₀ := Icc_mem_nhds h1 h2
  have hloc : IsLocalMin Y x₀ := hmin.isLocalMin hnhds
  have hd1 : deriv Y x₀ = 0 := hloc.deriv_eq_zero
  have hd2 : 0 ≤ deriv (deriv Y) x₀ :=
    deriv_deriv_nonneg_of_isLocalMin hloc (hY.continuousAt hnhds)
  have hLx := hL x₀ ⟨h1, h2⟩
  unfold odeOp at hLx
  rw [hd1] at hLx
  have hκ0 := hκ x₀ ⟨h1, h2⟩
  nlinarith [mul_nonneg hd hd2, mul_nonpos_of_nonneg_of_nonpos hκ0 hY0.le]

private lemma interval_comparison_strict' {α β d : ℝ} {b κ y Ω : ℝ → ℝ} {U : Set ℝ} (hd : 0 ≤ d)
    (hU : IsOpen U) (hIU : Icc α β ⊆ U)
    (hy1 : ∀ x ∈ U, DifferentiableAt ℝ y x) (hy2 : ∀ x ∈ Ioo α β, DifferentiableAt ℝ (deriv y) x)
    (hΩ1 : ∀ x ∈ U, DifferentiableAt ℝ Ω x) (hΩ2 : ∀ x ∈ Ioo α β, DifferentiableAt ℝ (deriv Ω) x)
    (hκ : ∀ x ∈ Ioo α β, 0 ≤ κ x)
    (hsuper : ∀ x ∈ Ioo α β, |odeOp d b κ y x| < odeOp d b κ Ω x)
    (hα : |y α| ≤ Ω α) (hβ : |y β| ≤ Ω β) : ∀ x ∈ Icc α β, |y x| ≤ Ω x := by
  have key : ∀ s : ℝ, (s = 1 ∨ s = -1) → ∀ x ∈ Icc α β, s * y x ≤ Ω x := by
    intro s hs
    have hsabs : ∀ t : ℝ, s * t ≤ |t| := fun t => by
      rcases hs with rfl | rfl
      · simpa using le_abs_self t
      · simpa using neg_le_abs t
    have hcont : ContinuousOn (fun z => Ω z - s * y z) (Icc α β) := fun z hz =>
      ((hΩ1 z (hIU hz)).sub ((hy1 z (hIU hz)).const_mul s)).continuousAt.continuousWithinAt
    have hmin := ode_min_principle_strict' (α := α) (β := β) (d := d) (b := b) (κ := κ)
      (Y := fun z => Ω z - s * y z) hd hcont hκ ?_ ?_ ?_
    · intro x hx; have := hmin x hx; beta_reduce at this; linarith
    · intro x hx
      rw [odeOp_sub_smul hU (hIU (Ioo_subset_Icc_self hx)) hΩ1 hy1 (hΩ2 x hx) (hy2 x hx)]
      linarith [hsuper x hx, hsabs (odeOp d b κ y x)]
    · linarith [hsabs (y α)]
    · linarith [hsabs (y β)]
  intro x hx
  rw [abs_le]
  exact ⟨by linarith [key (-1) (Or.inr rfl) x hx], by linarith [key 1 (Or.inl rfl) x hx]⟩

private lemma relBarrier_hasDerivAt' (Λ Λ₂ η₀ η₁ η : ℝ) :
    HasDerivAt (fun η => Λ * (1 + η - η₀) + Λ₂ * Real.exp (11 / 10 * (η - η₁)))
      (Λ + Λ₂ * (11 / 10 * Real.exp (11 / 10 * (η - η₁)))) η := by
  have h1 : HasDerivAt (fun η : ℝ => Λ * (1 + η - η₀)) Λ η := by
    simpa using (((hasDerivAt_id' η).const_add 1).sub_const η₀).const_mul Λ
  have h2 : HasDerivAt (fun η : ℝ => Real.exp (11 / 10 * (η - η₁)))
      (Real.exp (11 / 10 * (η - η₁)) * (11 / 10)) η := by
    simpa using (((hasDerivAt_id' η).sub_const η₁).const_mul (11 / 10 : ℝ)).exp
  convert h1.add (h2.const_mul Λ₂) using 1; ring

private lemma relBarrier_deriv' (Λ Λ₂ η₀ η₁ : ℝ) :
    deriv (fun η => Λ * (1 + η - η₀) + Λ₂ * Real.exp (11 / 10 * (η - η₁))) =
      fun η => Λ + Λ₂ * (11 / 10 * Real.exp (11 / 10 * (η - η₁))) :=
  funext fun η => (relBarrier_hasDerivAt' Λ Λ₂ η₀ η₁ η).deriv

private lemma relBarrier_hasDerivAt2' (Λ Λ₂ η₁ η : ℝ) :
    HasDerivAt (fun η => Λ + Λ₂ * (11 / 10 * Real.exp (11 / 10 * (η - η₁))))
      (Λ₂ * (11 / 10 * (11 / 10 * Real.exp (11 / 10 * (η - η₁))))) η := by
  have h2 : HasDerivAt (fun η : ℝ => Real.exp (11 / 10 * (η - η₁)))
      (Real.exp (11 / 10 * (η - η₁)) * (11 / 10)) η := by
    simpa using (((hasDerivAt_id' η).sub_const η₁).const_mul (11 / 10 : ℝ)).exp
  convert ((h2.const_mul (11 / 10 : ℝ)).const_mul Λ₂).const_add Λ using 1; ring

/-- Local copy of `RelativeFuel.relative_fuel_bound` (Proposition `rc9:rel`). -/
private lemma relative_fuel_bound' {η₀ ηe ν P a lam μ c Mu Mv : ℝ} {f g b₀ q xη χu χv w : ℝ → ℝ}
    {U : Set ℝ} (hηe : η₀ + 1 ≤ ηe) (hν : 0 < ν) (hP : 0 < P) (hlam : 0 ≤ lam) (hμ : 0 ≤ μ)
    (hU : IsOpen U) (hIU : Icc η₀ (η₀ + 4 * (ηe - η₀)) ⊆ U)
    (hf : ∀ η ∈ Icc η₀ (η₀ + 4 * (ηe - η₀)), 0 < f η)
    (hfd : ∀ η ∈ Icc η₀ (η₀ + 4 * (ηe - η₀)), HasDerivAt f (-(g η) * f η) η)
    (hg : ∀ η ∈ Icc η₀ (η₀ + 4 * (ηe - η₀)), 3 / 5 ≤ g η ∧ g η ≤ 177 / 250)
    (hb₀ : ∀ η ∈ Icc η₀ (η₀ + 4 * (ηe - η₀)), 0 ≤ b₀ η)
    (hq : ∀ η ∈ Icc η₀ (η₀ + 4 * (ηe - η₀)), 0 ≤ q η ∧ q η ≤ 51 / 100)
    (hx : ∀ η ∈ Icc η₀ (η₀ + 4 * (ηe - η₀)), 0 ≤ xη η ∧ xη η ≤ 2)
    (hu : ∀ η ∈ Icc η₀ (η₀ + 4 * (ηe - η₀)), |χu η| ≤ Mu)
    (hv : ∀ η ∈ Icc η₀ (η₀ + 4 * (ηe - η₀)), |χv η| ≤ Mv)
    (hwdef : ∀ η ∈ Icc η₀ (η₀ + 4 * (ηe - η₀)), χu η = f η * w η)
    (hw1 : ∀ η ∈ U, DifferentiableAt ℝ w η)
    (hw2 : ∀ η ∈ Ioo η₀ (η₀ + 4 * (ηe - η₀)), DifferentiableAt ℝ (deriv w) η)
    (hweq : ∀ η ∈ Ioo η₀ (η₀ + 4 * (ηe - η₀)),
      odeOp 1 (fun η => b₀ η + 2 * g η) (fun _ => lam / (ν * P ^ 2)) w η =
        -(q η * χv η) + c * ((2 * a - lam) * xη η * g η / (ν * P) + 2 * μ / (ν * P ^ 2))) :
    ∀ η ∈ Icc η₀ ηe, |χu η| ≤
      2 * max (Mu / f η₀) (Mv + 2 * |c| * |2 * a - lam| / (ν * P) + 2 * |c| * μ / (ν * P ^ 2)) *
        (1 + η - η₀) * f η := by
  set η₁ := η₀ + 4 * (ηe - η₀) with hη₁
  have hη01 : η₀ < η₁ := by rw [hη₁]; linarith
  have h0mem : η₀ ∈ Icc η₀ η₁ := ⟨le_rfl, hη01.le⟩
  have h1mem : η₁ ∈ Icc η₀ η₁ := ⟨hη01.le, le_rfl⟩
  set S := Mv + 2 * |c| * |2 * a - lam| / (ν * P) + 2 * |c| * μ / (ν * P ^ 2) with hS
  set Λ := max (Mu / f η₀) S with hΛ
  have hf0 := hf η₀ h0mem
  have hMu : 0 ≤ Mu := (abs_nonneg _).trans (hu η₀ h0mem)
  have hMv : 0 ≤ Mv := (abs_nonneg _).trans (hv η₀ h0mem)
  have hΛ1 : Mu / f η₀ ≤ Λ := le_max_left _ _
  have hΛS : S ≤ Λ := le_max_right _ _
  have hΛ0 : 0 ≤ Λ := (div_nonneg hMu hf0.le).trans hΛ1
  have hνP : 0 < ν * P := mul_pos hν hP
  have hνP2 : 0 < ν * P ^ 2 := by positivity
  have hρ : ∀ η ∈ Icc η₀ η₁, |-(q η * χv η) + c * ((2 * a - lam) * xη η * g η / (ν * P) +
      2 * μ / (ν * P ^ 2))| ≤ S := by
    intro η hη
    obtain ⟨hq0, hq1⟩ := hq η hη
    obtain ⟨hg0, hg1⟩ := hg η hη
    obtain ⟨hx0, hx1⟩ := hx η hη
    have hxg : xη η * g η ≤ 3 / 2 := by nlinarith
    have hxg0 : 0 ≤ xη η * g η := mul_nonneg hx0 (by linarith)
    have t1 : |q η * χv η| ≤ Mv := by
      rw [abs_mul, abs_of_nonneg hq0]
      calc q η * |χv η| ≤ 1 * Mv := mul_le_mul (by linarith) (hv η hη) (abs_nonneg _) zero_le_one
        _ = Mv := one_mul _
    have t2 : |(2 * a - lam) * xη η * g η / (ν * P)| ≤ 2 * |2 * a - lam| / (ν * P) := by
      rw [abs_div, abs_of_pos hνP, mul_assoc, abs_mul, abs_of_nonneg hxg0]
      apply div_le_div_of_nonneg_right _ hνP.le
      nlinarith [abs_nonneg (2 * a - lam)]
    have t3 : |2 * μ / (ν * P ^ 2)| = 2 * μ / (ν * P ^ 2) := abs_of_nonneg (by positivity)
    calc |-(q η * χv η) + c * ((2 * a - lam) * xη η * g η / (ν * P) + 2 * μ / (ν * P ^ 2))|
        ≤ |q η * χv η| + |c| * (|(2 * a - lam) * xη η * g η / (ν * P)| +
            |2 * μ / (ν * P ^ 2)|) := by
          have e1 := abs_add_le (-(q η * χv η))
            (c * ((2 * a - lam) * xη η * g η / (ν * P) + 2 * μ / (ν * P ^ 2)))
          have e2 := abs_add_le ((2 * a - lam) * xη η * g η / (ν * P)) (2 * μ / (ν * P ^ 2))
          rw [abs_neg, abs_mul c] at e1
          have e3 := mul_le_mul_of_nonneg_left e2 (abs_nonneg c)
          linarith
      _ ≤ Mv + |c| * (2 * |2 * a - lam| / (ν * P) + 2 * μ / (ν * P ^ 2)) := by rw [t3]; gcongr
      _ = S := by rw [hS]; ring
  have hfη₁ : f η₀ * Real.exp (-(71 / 100) * (η₁ - η₀)) ≤ f η₁ := by
    set F := fun η => f η * Real.exp (71 / 100 * η) with hF
    have hFd : ∀ η ∈ Icc η₀ η₁, HasDerivAt F (f η * Real.exp (71 / 100 * η) * (71 / 100 - g η)) η := by
      intro η hη
      have he : HasDerivAt (fun η : ℝ => Real.exp (71 / 100 * η))
          (Real.exp (71 / 100 * η) * (71 / 100)) η := by
        simpa using ((hasDerivAt_id' η).const_mul (71 / 100 : ℝ)).exp
      convert (hfd η hη).mul he using 1; ring
    have hmono : MonotoneOn F (Icc η₀ η₁) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc η₀ η₁)
      · exact fun η hη => (hFd η hη).continuousAt.continuousWithinAt
      · intro η hη; rw [interior_Icc] at hη
        exact (hFd η (Ioo_subset_Icc_self hη)).differentiableAt.differentiableWithinAt
      · intro η hη; rw [interior_Icc] at hη
        rw [(hFd η (Ioo_subset_Icc_self hη)).deriv]
        have := (hg η (Ioo_subset_Icc_self hη)).2
        have := hf η (Ioo_subset_Icc_self hη)
        exact mul_nonneg (mul_nonneg this.le (Real.exp_pos _).le) (by linarith)
    have h := hmono h0mem h1mem hη01.le
    simp only [hF] at h
    have e : f η₀ * Real.exp (-(71 / 100) * (η₁ - η₀)) * Real.exp (71 / 100 * η₁) =
        f η₀ * Real.exp (71 / 100 * η₀) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    nlinarith [Real.exp_pos (71 / 100 * η₁)]
  set Λ₂ := Mu / f η₀ * Real.exp (71 / 100 * (η₁ - η₀)) with hΛ₂
  have hΛ₂0 : 0 ≤ Λ₂ := by positivity
  have hwη : ∀ η ∈ Icc η₀ η₁, |w η| ≤ |χu η| / f η := by
    intro η hη
    rw [hwdef η hη, abs_mul, abs_of_pos (hf η hη), mul_div_cancel_left₀ _ (hf η hη).ne']
  have hwb : ∀ η ∈ Icc η₀ η₁, |w η| ≤ Λ * (1 + η - η₀) + Λ₂ * Real.exp (11 / 10 * (η - η₁)) := by
    rcases eq_or_lt_of_le hΛ0 with hΛz | hΛpos
    · intro η hη
      have hMu0 : Mu = 0 := by
        have h1 : Mu / f η₀ ≤ 0 := hΛz ▸ hΛ1
        have h2 : Mu / f η₀ = 0 := le_antisymm h1 (div_nonneg hMu hf0.le)
        rcases div_eq_zero_iff.mp h2 with h | h
        · exact h
        · exact absurd h hf0.ne'
      have hχ : |χu η| = 0 := le_antisymm (hMu0 ▸ hu η hη) (abs_nonneg _)
      have := hwη η hη; rw [hχ, zero_div] at this
      have : 0 ≤ Λ * (1 + η - η₀) + Λ₂ * Real.exp (11 / 10 * (η - η₁)) := by
        rw [← hΛz, zero_mul, zero_add]; exact mul_nonneg hΛ₂0 (Real.exp_pos _).le
      linarith
    · refine interval_comparison_strict' (d := 1) (b := fun η => b₀ η + 2 * g η)
        (κ := fun _ => lam / (ν * P ^ 2)) (U := U) zero_le_one hU hIU hw1 hw2
        (fun η _ => (relBarrier_hasDerivAt' Λ Λ₂ η₀ η₁ η).differentiableAt)
        (fun η _ => by rw [relBarrier_deriv']; exact (relBarrier_hasDerivAt2' Λ Λ₂ η₁ η).differentiableAt)
        (fun _ _ => by positivity) ?_ ?_ ?_
      · intro η hη
        have hηI := Ioo_subset_Icc_self hη
        rw [hweq η hη]
        refine lt_of_le_of_lt ((hρ η hηI).trans hΛS) ?_
        unfold odeOp
        rw [relBarrier_deriv', (relBarrier_hasDerivAt2' Λ Λ₂ η₁ η).deriv]
        obtain ⟨hg0, -⟩ := hg η hηI
        have hb := hb₀ η hηI
        have t1 : 6 / 5 * Λ ≤ (b₀ η + 2 * g η) * Λ :=
          mul_le_mul_of_nonneg_right (by linarith) hΛ0
        have t2 : 6 / 5 * (11 / 10 * (Λ₂ * Real.exp (11 / 10 * (η - η₁)))) ≤
            (b₀ η + 2 * g η) * (11 / 10 * (Λ₂ * Real.exp (11 / 10 * (η - η₁)))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have t3 : 0 ≤ lam / (ν * P ^ 2) *
            (Λ * (1 + η - η₀) + Λ₂ * Real.exp (11 / 10 * (η - η₁))) := by
          have : 0 ≤ 1 + η - η₀ := by linarith [hη.1]
          positivity
        have t4 : 0 ≤ Λ₂ * Real.exp (11 / 10 * (η - η₁)) := by positivity
        nlinarith
      · have h1 := hwη η₀ h0mem
        have h2 : |χu η₀| / f η₀ ≤ Mu / f η₀ := div_le_div_of_nonneg_right (hu η₀ h0mem) hf0.le
        have h3 : 0 ≤ Λ₂ * Real.exp (11 / 10 * (η₀ - η₁)) := by positivity
        have : Λ * (1 + η₀ - η₀) = Λ := by ring
        linarith
      · have h1 := hwη η₁ h1mem
        have hf1 := hf η₁ h1mem
        have h2 : |χu η₁| / f η₁ ≤ Mu / f η₁ := div_le_div_of_nonneg_right (hu η₁ h1mem) hf1.le
        have h3 : Mu / f η₁ ≤ Λ₂ := by
          rw [hΛ₂, div_le_iff₀ hf1]
          have hinv : Real.exp (71 / 100 * (η₁ - η₀)) * Real.exp (-(71 / 100) * (η₁ - η₀)) = 1 := by
            rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
          calc Mu = (Mu / f η₀ * f η₀) *
                (Real.exp (71 / 100 * (η₁ - η₀)) * Real.exp (-(71 / 100) * (η₁ - η₀))) := by
                rw [div_mul_cancel₀ _ hf0.ne', hinv, mul_one]
            _ = Mu / f η₀ * Real.exp (71 / 100 * (η₁ - η₀)) *
                (f η₀ * Real.exp (-(71 / 100) * (η₁ - η₀))) := by ring
            _ ≤ Mu / f η₀ * Real.exp (71 / 100 * (η₁ - η₀)) * f η₁ :=
                mul_le_mul_of_nonneg_left hfη₁ (by positivity)
        have h4 : 0 ≤ Λ * (1 + η₁ - η₀) := mul_nonneg hΛ0 (by linarith)
        show |w η₁| ≤ Λ * (1 + η₁ - η₀) + Λ₂ * Real.exp (11 / 10 * (η₁ - η₁))
        rw [sub_self, mul_zero, Real.exp_zero, mul_one]; linarith
  intro η hη
  have hηI : η ∈ Icc η₀ η₁ := ⟨hη.1, hη.2.trans (by rw [hη₁]; linarith)⟩
  have hw := hwb η hηI
  have hdecay : Λ₂ * Real.exp (11 / 10 * (η - η₁)) ≤ Λ := by
    have e : Λ₂ * Real.exp (11 / 10 * (η - η₁)) =
        Mu / f η₀ * Real.exp (71 / 100 * (η₁ - η₀) + 11 / 10 * (η - η₁)) := by
      rw [hΛ₂, mul_assoc, ← Real.exp_add]
    rw [e]
    have hexp : Real.exp (71 / 100 * (η₁ - η₀) + 11 / 10 * (η - η₁)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by rw [hη₁]; nlinarith [hη.2])
    calc Mu / f η₀ * Real.exp (71 / 100 * (η₁ - η₀) + 11 / 10 * (η - η₁))
        ≤ Mu / f η₀ * 1 := mul_le_mul_of_nonneg_left hexp (div_nonneg hMu hf0.le)
      _ ≤ Λ := by rw [mul_one]; exact hΛ1
  have hfη := hf η hηI
  have hone : 1 ≤ 1 + η - η₀ := by linarith [hη.1]
  have hwfinal : |w η| ≤ 2 * Λ * (1 + η - η₀) := by nlinarith
  rw [hwdef η hηI, abs_mul, abs_of_pos hfη]
  calc f η * |w η| ≤ f η * (2 * Λ * (1 + η - η₀)) := mul_le_mul_of_nonneg_left hwfinal hfη.le
    _ = 2 * Λ * (1 + η - η₀) * f η := by ring

/-- When `a + μ ≤ λ₂` (from `frozenallv4:five`), `frameVarpi ν β λ₂ Np ≤ 21 * (1 + Np.eval a)`. -/
private lemma frameVarpi_le_of_eig_ge {ν β lam : ℝ} {Np : PosPoly}
    (hν1 : 2 / 3 ≤ ν) (hν2 : ν < 1) (ha0 : 0 < refA ν β)
    (hP1 : 1 < refP ν β) (hlogP : 3 ≤ Real.log (refP ν β))
    (hlam : refA ν β + refMu ν β ≤ lam) :
    frameVarpi ν β lam Np ≤ 21 * (1 + Np.eval (refA ν β)) := by
  have hν0 : 0 < ν := by linarith
  have hP0 : 0 < refP ν β := by linarith
  have hNp0 : 0 < Np.eval (refA ν β) := Np.eval_pos ha0.le
  have hdel : frameDelta ν β lam = 2 / Real.log (refP ν β) := by
    unfold frameDelta
    have h1 : 1 - (lam - refMu ν β) / refA ν β ≤ 0 := by
      have : 1 ≤ (lam - refMu ν β) / refA ν β := (one_le_div ha0).mpr (by linarith)
      linarith
    rw [max_eq_left h1, zero_add]
  set e : ℝ := ν⁻¹ * (2 / Real.log (refP ν β))
  have he_pos : 0 < e := by unfold e; positivity
  have he_le1 : e ≤ 1 := by
    unfold e
    have h1 : ν⁻¹ ≤ 3 / 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith
    have h2 : 2 / Real.log (refP ν β) ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlogP
    calc ν⁻¹ * (2 / Real.log (refP ν β)) ≤ (3 / 2) * (2 / 3) :=
          mul_le_mul h1 h2 (by positivity) (by norm_num)
      _ = 1 := by ring
  have hPe : refP ν β ^ e ≤ 21 := by
    rw [Real.rpow_def_of_pos hP0]
    have h1 : Real.log (refP ν β) * e = 2 / ν := by
      unfold e; field_simp [(by linarith : Real.log (refP ν β) ≠ 0), hν0.ne']
    rw [h1]
    have h2 : 2 / ν ≤ 3 := by rw [div_le_iff₀ hν0]; linarith
    have h3 : Real.exp (2 / ν) ≤ Real.exp 3 := Real.exp_le_exp.mpr h2
    have h4 : Real.exp 3 ≤ 21 := by
      have he1 : Real.exp 1 < 2.75 := by linarith [Real.exp_one_lt_d9]
      have hcube : Real.exp 3 = Real.exp 1 ^ 3 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hcube]
      have : Real.exp 1 ^ 3 < (2.75 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
      norm_num at this; linarith
    exact h3.trans h4
  have hNpe : Np.eval (refA ν β) ^ e ≤ 1 + Np.eval (refA ν β) := by
    rcases le_total (Np.eval (refA ν β)) 1 with hle | hge
    · have := Real.rpow_le_one hNp0.le hle he_pos.le; linarith
    · have := Real.rpow_le_rpow_of_exponent_le hge he_le1
      rw [Real.rpow_one] at this; linarith
  unfold frameVarpi
  rw [hdel, Real.mul_rpow hNp0.le hP0.le]
  calc Np.eval (refA ν β) ^ e * refP ν β ^ e
      ≤ (1 + Np.eval (refA ν β)) * 21 := mul_le_mul hNpe hPe (Real.rpow_pos_of_pos hP0 _).le (by linarith)
    _ = 21 * (1 + Np.eval (refA ν β)) := by ring

namespace Need

/-- Uncounted Riccati bounds (`rc9:riccati`), positive eigenvalue/scale bounds (`frozenallv4:five`,
`centralpinv4:bound`), and the transformed relative-fuel ODE `(rc9:weq)` (`rc9:fuelid`) cited in
the proof of Corollary `rc9:relfour` (paper lines 29550–29622). -/
def RelFourInputs {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) : Prop :=
  2 / 3 ≤ ν → ν < 1 →
  ∀ (Np : PosPoly) (ch Cf cf ηh Ke : ℝ),
    0 < ch → 0 < Cf → 0 < cf → 0 < Ke →
    ∃ Kstar : ℝ, 0 < Kstar ∧
      ∀ (C : CutsData), max (4 * Ke) Kstar ≤ C.K →
        ∃ (η₀ : ℝ) (Nrel : PosPoly) (βstar : ℝ), 0 ≤ η₀ ∧ βmin ≤ βstar ∧
          ∀ β (hβ : βmin ≤ β), βstar ≤ β →
            ProfileHypH1_H9 ν β C Np ch Cf cf ηh →
            let a := refA ν β
            let P := refP ν β
            let μ := refMu ν β
            let S := PF.five β hβ
            let ηe := Ke * Real.log P
            let η₁ := η₀ + 4 * (ηe - η₀)
            let xOfη : ℝ → ℝ := fun η => 1 + (η - innerC0) / P
            let fη : ℝ → ℝ := fun η => profF ν β (xOfη η)
            let qη : ℝ → ℝ := fun η => profEvalE ν β (xOfη η) / (ν * P ^ 2)
            -- Eigenvalues (`frozenallv4:five`) & amplitude pin bound (`centralpinv4:bound`)
            (∀ i ∈ selectedModes, 0 ≤ S.eig i) ∧
            a + μ ≤ S.eig .frame2 ∧
            |2 * a - S.eig .frame1| ≤ Nrel.eval a * a ∧
            |2 * a - S.eig .frame2| ≤ Nrel.eval a * a ∧
            |2 * a - S.eig .fast| ≤ Nrel.eval a * P ^ 2 ∧
            |2 * a - S.eig .amp| ≤ Nrel.eval a * a ∧
            |S.pinCoeff .amp| ≤ Nrel.eval a / P ∧
            -- Riccati & relative-fuel ODE `(rc9:weq)` on `[η₀, η₁]` (`rc9:riccati`, `rc9:fuelid`)
            ∃ g b₀ : ℝ → ℝ,
              (∀ η ∈ Icc η₀ η₁, 0 < fη η ∧ HasDerivAt fη (-(g η) * fη η) η ∧
                3 / 5 ≤ g η ∧ g η ≤ 177 / 250 ∧ 0 ≤ b₀ η ∧
                0 ≤ qη η ∧ qη η ≤ 51 / 100) ∧
              ∀ i ∈ selectedModes,
                let w := fun η => S.chiU i (xOfη η) / fη η
                ∃ U : Set ℝ, IsOpen U ∧ Icc η₀ η₁ ⊆ U ∧
                  (∀ η ∈ U, DifferentiableAt ℝ w η) ∧
                  (∀ η ∈ Ioo η₀ η₁, DifferentiableAt ℝ (deriv w) η) ∧
                  ∀ η ∈ Ioo η₀ η₁,
                    odeOp 1 (fun t => b₀ t + 2 * g t) (fun _ => S.eig i / (ν * P ^ 2)) w η =
                      -(qη η * S.chiV i (xOfη η)) +
                        S.pinCoeff i * ((2 * a - S.eig i) * xOfη η * g η / (ν * P) +
                          2 * μ / (ν * P ^ 2))

end Need

private lemma xOfη_etaCoord {P x : ℝ} (hP : 0 < P) :
    1 + (etaCoord P x - innerC0) / P = x := by
  unfold etaCoord; field_simp [hP.ne']; ring

private lemma etaCoord_xOfη {P η : ℝ} (hP : 0 < P) :
    etaCoord P (1 + (η - innerC0) / P) = η := by
  unfold etaCoord; field_simp [hP.ne']; ring

private lemma colScale_eq_mul_of_eval {ν β : ℝ} {Np N1 N2 : PosPoly} {lam1 c1 c2 C : ℝ} {i : ModeIdx}
    (h : N1.eval (refA ν β) = C * N2.eval (refA ν β)) :
    colScale ν β Np N1 lam1 c1 c2 i = C * colScale ν β Np N2 lam1 c1 c2 i := by
  cases i <;> (unfold colScale; dsimp only; rw [h]; ring)

private lemma colScale_nonneg {ν β : ℝ} {Np N : PosPoly} {lam1 c1 c2 : ℝ} {i : ModeIdx}
    (ha : 0 ≤ refA ν β) (hP : 0 < refP ν β) (hϖ : 0 ≤ frameVarpi ν β lam1 Np) :
    0 ≤ colScale ν β Np N lam1 c1 c2 i := by
  have hN := N.eval_nonneg ha
  cases i <;> unfold colScale <;> dsimp only
  · exact div_nonneg hN hP.le
  · exact div_nonneg hN hP.le
  · exact mul_nonneg (mul_nonneg hN hϖ) (abs_nonneg _)
  · exact mul_nonneg hN (abs_nonneg _)
  · exact mul_nonneg hN hP.le

set_option maxHeartbeats 1600000 in
/-- Helper: **Corollary `rc9:relfour` (#66)** given `rc9_Qfree_statement'`, `rc9_frames_statement'`,
`rc9_fast_statement'`, `rc9_amp_statement'`, `uc8_fastcol_statement'`, and `Need.RelFourInputs`. -/
theorem rc9_relfour_of_cols {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (hQfree : rc9_Qfree_statement' PF)
    (hFrames : rc9_frames_statement' PF)
    (hFast : rc9_fast_statement' PF)
    (hAmp : ∀ C : CutsData, rc9_amp_statement' PF C)
    (hFastCol : uc8_fastcol_statement' PF)
    (hRelIn : Need.RelFourInputs PF) :
    rc9_relfour_statement' PF := by
  intro hν1 hν2 Np ch Cf cf ηh Ke hch hCf hcf hKe
  have hν0 : 0 < ν := by linarith
  have hν_mem : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith, hν2.le⟩
  have hL_ge1 : 1 ≤ ν⁻¹ := (one_le_inv₀ hν0).mpr hν2.le
  obtain ⟨Mstar, _hMstar, hQfM⟩ := hQfree hν1 hν2 Np ch Cf cf ηh hch hCf hcf
  obtain ⟨Kstar_fr, _hKfr, hFrK⟩ := hFrames hν1 hν2 Np ch Cf cf ηh 6 hch hCf hcf (by norm_num)
  obtain ⟨_c₂, _hc₂, hFast_c⟩ := hFast hν1 hν2
  obtain ⟨Kstar_fa, _hKfa, hFaK⟩ := hFast_c Np ch Cf cf ηh 6 hch hCf hcf (by norm_num)
  obtain ⟨Kf_fc, Kstar_fc, _hKf_fc, _hKstar_fc, hFcC⟩ :=
    hFastCol hν1 hν2 Np ch Cf cf ηh 6 hch hCf hcf (by norm_num)
  obtain ⟨Kstar_rel, _hKrel, hRelK⟩ := hRelIn hν1 hν2 Np ch Cf cf ηh Ke hch hCf hcf hKe
  obtain ⟨βCF, hCF⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  set Kin_fc : ℝ := max 146 Kf_fc
  set M_fc : ℝ := max (max 149 Mstar) (Kin_fc + 3)
  have hKin146 : 146 ≤ Kin_fc := le_max_left _ _
  have hM_ge : max 149 (Kin_fc + 3) ≤ M_fc :=
    max_le ((le_max_left _ _).trans (le_max_left _ _)) (le_max_right _ _)
  set Kneed : ℝ :=
    max (max (max (max Kstar_fr Kstar_fa) (max Kstar_rel Kstar_fc)) 1200)
      (max (8 * (Kin_fc + |innerC0| + 1) + 2) (4 * (M_fc + 1) + 3 * |innerC0| + 1)) + 2
  have hKneed_pos : 0 < Kneed := by
    have : (1200 : ℝ) ≤ max (max (max (max Kstar_fr Kstar_fa) (max Kstar_rel Kstar_fc)) 1200)
      (max (8 * (Kin_fc + |innerC0| + 1) + 2) (4 * (M_fc + 1) + 3 * |innerC0| + 1)) :=
      (le_max_right _ _).trans (le_max_left _ _)
    linarith
  refine ⟨Kneed, hKneed_pos, fun C hCK => ?_⟩
  have h4Ke_le : 4 * Ke ≤ C.K := (le_max_left _ _).trans hCK
  have hKneed_le : Kneed ≤ C.K := (le_max_right _ _).trans hCK
  set Kcut : ℝ := C.K - 1
  have hKcut1 : Kcut + 1 ≤ C.K := by unfold Kcut; linarith
  have hKfr_le : Kstar_fr ≤ Kcut := by
    have h1 : Kstar_fr ≤ Kneed - 2 :=
      ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (by unfold Kneed; linarith)
    unfold Kcut; linarith
  have hKfa_le : Kstar_fa ≤ Kcut := by
    have h1 : Kstar_fa ≤ Kneed - 2 :=
      ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (by unfold Kneed; linarith)
    unfold Kcut; linarith
  have hKrel_le : max (4 * Ke) Kstar_rel ≤ C.K := by
    refine max_le h4Ke_le ?_
    have h1 : Kstar_rel ≤ Kneed - 2 :=
      ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (by unfold Kneed; linarith)
    linarith
  have hKfc_le : Kstar_fc ≤ C.K := by
    have h1 : Kstar_fc ≤ Kneed - 2 :=
      ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (by unfold Kneed; linarith)
    linarith
  have hK_hm : max (8 * (Kin_fc + |innerC0| + 1) + 2) (4 * (M_fc + 1) + 3 * |innerC0| + 1) ≤ C.K := by
    have h1 : max (8 * (Kin_fc + |innerC0| + 1) + 2) (4 * (M_fc + 1) + 3 * |innerC0| + 1) ≤ Kneed - 2 := by
      have := le_max_right (max (max (max Kstar_fr Kstar_fa) (max Kstar_rel Kstar_fc)) 1200)
        (max (8 * (Kin_fc + |innerC0| + 1) + 2) (4 * (M_fc + 1) + 3 * |innerC0| + 1))
      unfold Kneed; linarith
    linarith
  -- Construct `Cfc` with `Cfc.H = 6`, `Cfc.K = C.K`, `Cfc.M ≥ Mstar`, `Cfc.Kin ≥ Kf_fc`
  let Cfc : CutsData := cutsDataWithKKinM C.K Kin_fc M_fc hKin146 hM_ge hK_hm
  obtain ⟨_Nqf, βqf, hβqf_min, hQf⟩ :=
    hQfM Cfc (by rw [cutsDataWithKKinM_M]; exact (le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨Nfr, βfr, hβfr_min, hFr⟩ :=
    hFrK Cfc Kcut (by rw [cutsDataWithKKinM_H]) hKfr_le (by rw [cutsDataWithKKinM_K]; exact hKcut1)
  obtain ⟨Nfa, βfa, hβfa_min, hFa⟩ :=
    hFaK Cfc Kcut (by rw [cutsDataWithKKinM_H]) hKfa_le (by rw [cutsDataWithKKinM_K]; exact hKcut1)
  obtain ⟨Namp, βamp, hβamp_min, hAmp'⟩ := hAmp C (by linarith) hν2
  obtain ⟨Nfc, βfc, hβfc_min, hFc⟩ :=
    hFcC Cfc (by rw [cutsDataWithKKinM_H]) (by rw [cutsDataWithKKinM_Kin]; exact le_max_right _ _)
      (by rw [cutsDataWithKKinM_K]; exact hKfc_le)
  obtain ⟨η₀, Nrel, βrel, hη₀_nn, hβrel_min, hRel'⟩ := hRelK C hKrel_le
  -- `ϑ₀ = innerTheta η₀ > 0`
  set ϑ₀ : ℝ := innerTheta η₀
  have hϑ₀_pos : 0 < ϑ₀ := innerTheta_pos η₀
  -- Enveloping polynomials (kept opaque via `obtain` to prevent `whnf` blowup on `PosPoly.eval`)
  set Cϑ : ℝ := max (108 / ϑ₀) 128
  have hCϑ_pos : 0 < Cϑ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  obtain ⟨Np1, hNp1_all⟩ : ∃ Np1 : PosPoly, ∀ x, Np1.eval x = 1 + Np.eval x :=
    ⟨(PosPoly.const 1 one_pos).add Np, fun x => by simp only [PosPoly.eval_add, PosPoly.eval_const]⟩
  obtain ⟨Nbase, hNbase_all⟩ : ∃ Nbase : PosPoly, ∀ x,
      Nbase.eval x = Nfr.eval x + Nfa.eval x + Namp.eval x + (Nfc.eval x + Nrel.eval x) + Np1.eval x :=
    ⟨(((Nfr.add Nfa).add Namp).add (Nfc.add Nrel)).add Np1, fun x => by simp only [PosPoly.eval_add]⟩
  obtain ⟨Npre, hNpre_all⟩ : ∃ Npre : PosPoly, ∀ x,
      Npre.eval x = 21 * (Np1.eval x * (Nbase.eval x * Nbase.eval x)) :=
    ⟨(PosPoly.const 21 (by norm_num)).mul (Np1.mul (Nbase.mul Nbase)), fun x => by
      simp only [PosPoly.eval_mul, PosPoly.eval_const]⟩
  obtain ⟨Nout, hNout_all⟩ : ∃ Nout : PosPoly, ∀ x, Nout.eval x = Cϑ * Npre.eval x :=
    ⟨(PosPoly.const Cϑ hCϑ_pos).mul Npre, fun x => by
      simp only [PosPoly.eval_mul, PosPoly.eval_const]⟩
  -- Threshold on `β` so:
  -- (1) `η₀ + 1 ≤ Ke * log P` and `η₀ ≤ Kcut * log P`,
  -- (2) `Np(a) * P⁻¹ * (1 + C.K * log P) ^ Np.deg ≤ ϑ₀ / 2` (for `(H2)` lower bound on `f`),
  -- (3) `4 * (C.K * log P + |innerC0|) ≤ P` (so `x ∈ [1/2, 2]` on `|η| ≤ C.K * log P`),
  -- (4) `a + Nrel(a) ≤ P` and `Np(a) ≤ P`.
  let Ndeg : PosPoly := PosPoly.oneAddPow 1 one_pos Np.deg
  let N_h2 : PosPoly := Np.mul Ndeg
  set C_h2 : ℝ := (2 / ϑ₀) * (1 + 2 * C.K) ^ Np.deg + 1
  obtain ⟨A_h2, _hAh2, hA_h2⟩ := exists_poly_le_exp_half N_h2 C_h2
  obtain ⟨A_rel, _hArel, hA_rel⟩ :=
    exists_poly_le_exp_half ((PosPoly.linear 1 1 one_pos zero_le_one).add (Nrel.add Np)) 4
  set A_cut : ℝ :=
    max (max A_h2 A_rel)
      (max (192 * (C.K + |innerC0| + 1)) (max (2 * (η₀ + 1) / Ke + 6) (2 * η₀ + 6)))
  set βstar : ℝ :=
    max (max (max βqf βfr) (max βfa βamp))
      (max (max βfc βrel) (max βCF (Real.exp A_cut)))
  have hβstar_min : βmin ≤ βstar :=
    hβrel_min.trans (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
  refine ⟨η₀, Nout, βstar, hη₀_nn, hβstar_min, fun β hβ hβs hH => ?_⟩
  have hβ_qf : βqf ≤ β := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβs
  have hβ_fr : βfr ≤ β := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hβs
  have hβ_fa : βfa ≤ β := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβs
  have hβ_amp : βamp ≤ β := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hβs
  have hβ_fc : βfc ≤ β := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβs
  have hβ_rel : βrel ≤ β := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hβs
  have hβ_CF : βCF ≤ β := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hβs
  have hβ_Ac : Real.exp A_cut ≤ β :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hβs
  have CF := hCF β hβ_CF ν hν_mem
  have hH_Cfc : ProfileHypH1_H9 ν β Cfc Np ch Cf cf ηh :=
    profileHypH1_H9_of_K_eq (cutsDataWithKKinM_K C.K Kin_fc M_fc hKin146 hM_ge hK_hm).symm hH
  have hQfast : QualHypQ (PF.five β hβ) .fast :=
    (hQf β hβ hβ_qf hH_Cfc).1 .fast (by simp [unstableModes])
  have hFr_β := hFr β hβ hβ_fr hH_Cfc
  have hFa_β := hFa β hβ hβ_fa hH_Cfc
  have hAmp_β := hAmp' β hβ hβ_amp
  have hFC_β := hFc β hβ hβ_fc hH_Cfc hQfast
  obtain ⟨heig_nn, hlam2_ge, h2a_f1, h2a_f2, h2a_fa, h2a_amp, hcamp_bd, g, b₀, hRic, hWeq⟩ :=
    hRel' β hβ hβ_rel hH
  set a := refA ν β
  set P := refP ν β
  set μ := refMu ν β
  set S := PF.five β hβ
  set ηe := Ke * Real.log P
  set η₁ := η₀ + 4 * (ηe - η₀)
  set f := profF ν β
  set xOfη : ℝ → ℝ := fun η => 1 + (η - innerC0) / P
  have ha50 : 50000 ≤ a := CF.ha
  have ha0 : 0 < a := by linarith
  have hPb : 10 ^ 8 ≤ P := CF.hPb
  have hP1 : 1 < P := by linarith
  have hP0 : 0 < P := by linarith
  have hμ0 : 0 < μ := CF.hmu
  have hAcut_le : A_cut ≤ a := by
    have h1 : A_cut ≤ Real.log β := by
      have := Real.log_le_log (Real.exp_pos A_cut) hβ_Ac; rwa [Real.log_exp] at this
    exact h1.trans CF.hloga
  have hP_pow3 : a ^ 3 / 48 ≤ P := coldFacts_a3_le_P CF
  have hlogP_le : Real.log P ≤ 2 * a := coldFacts_logP_le CF
  have hexpP : Real.exp (a / 2) ≤ P := CF.hexpP
  have hlogP_ge_half_a : a / 2 ≤ Real.log P := by
    have := Real.log_le_log (Real.exp_pos (a / 2)) hexpP; rwa [Real.log_exp] at this
  have hlogP_ge3 : 3 ≤ Real.log P := by linarith
  have hηe_ge : η₀ + 1 ≤ ηe := by
    have h1 : 2 * (η₀ + 1) / Ke + 6 ≤ a :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hAcut_le
    have h2 : (η₀ + 1) / Ke ≤ Real.log P := by
      have he : 2 * (η₀ + 1) / Ke = 2 * ((η₀ + 1) / Ke) := by ring
      linarith
    unfold ηe; exact (div_le_iff₀ hKe).mp h2 |>.trans (by linarith)
  have hη₁_le : η₁ ≤ C.K * Real.log P := by
    have h1 : 4 * Ke * Real.log P ≤ C.K * Real.log P :=
      mul_le_mul_of_nonneg_right h4Ke_le (by linarith)
    unfold η₁ ηe; linarith
  have hη₀_le_Kcut : η₀ ≤ Kcut * Real.log P := by
    have h1 : 2 * η₀ + 6 ≤ a :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hAcut_le
    have h2 : 1200 ≤ Kcut := by
      have : (1200 : ℝ) ≤ Kneed - 2 :=
        ((le_max_right _ _).trans (le_max_left _ _)).trans (by unfold Kneed; linarith)
      unfold Kcut; linarith
    have h3 : η₀ ≤ Real.log P := by linarith
    have h4 : Real.log P ≤ Kcut * Real.log P := le_mul_of_one_le_left (by linarith) (by linarith)
    linarith
  have hKP_small : 4 * (C.K * Real.log P + |innerC0|) ≤ P :=
    kp_small_of_a3 ha50 (by linarith [hKneed_pos])
      (((le_max_left _ _).trans (le_max_right _ _)).trans hAcut_le) hlogP_le hP_pow3
  -- `xOfη η ∈ [1/2, 2]` whenever `|η| ≤ C.K * log P`
  have hxOfη_mem : ∀ η, |η| ≤ C.K * Real.log P → 1 / 2 ≤ xOfη η ∧ xOfη η ≤ 2 := by
    intro η hη
    have h1 : |η - innerC0| ≤ P / 4 := by
      have := abs_sub η innerC0; linarith
    have h2 := abs_le.mp h1
    have h3 : -(1 / 4 : ℝ) ≤ (η - innerC0) / P := (le_div_iff₀ hP0).mpr (by linarith)
    have h4 : (η - innerC0) / P ≤ 1 / 4 := (div_le_iff₀ hP0).mpr (by linarith)
    unfold xOfη; constructor <;> linarith
  -- `(H2)` error small: `Np(a) * P⁻¹ * (1 + C.K * log P) ^ Np.deg ≤ ϑ₀ / 2`
  have hH2_small : Np.eval a * P⁻¹ * (1 + C.K * Real.log P) ^ Np.deg ≤ ϑ₀ / 2 := by
    have hK_nn : 0 ≤ C.K := by linarith [hKneed_pos]
    have h1 : 1 + C.K * Real.log P ≤ (1 + 2 * C.K) * (1 + a) := by
      have hm := mul_le_mul_of_nonneg_left hlogP_le hK_nn
      have hr : (1 + 2 * C.K) * (1 + a) = 1 + a + 2 * C.K + 2 * C.K * a := by ring
      linarith
    have h2 : (1 + C.K * Real.log P) ^ Np.deg ≤ (1 + 2 * C.K) ^ Np.deg * (1 + a) ^ Np.deg := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith [mul_nonneg hK_nn (show 0 ≤ Real.log P by linarith)]) h1 Np.deg
    have h3 : C_h2 * N_h2.eval a ≤ P := by
      have := hA_h2 a (((le_max_left _ _).trans (le_max_left _ _)).trans hAcut_le)
      linarith
    have hN_eq : N_h2.eval a = Np.eval a * (1 + a) ^ Np.deg := by
      simp only [N_h2, Ndeg, PosPoly.eval_mul, PosPoly.eval_oneAddPow, one_mul]
    rw [hN_eq] at h3
    have h4 : (2 / ϑ₀) * ((1 + 2 * C.K) ^ Np.deg * (Np.eval a * (1 + a) ^ Np.deg)) ≤ P := by
      have h5 : (2 / ϑ₀) * (1 + 2 * C.K) ^ Np.deg ≤ C_h2 := by unfold C_h2; linarith
      have h6 := mul_le_mul_of_nonneg_right h5
        (mul_nonneg (Np.eval_nonneg ha0.le) (pow_nonneg (by linarith : 0 ≤ 1 + a) Np.deg))
      linarith
    have h5 : (2 / ϑ₀) * (Np.eval a * (1 + C.K * Real.log P) ^ Np.deg) ≤ P := by
      have := mul_le_mul_of_nonneg_left h2 (Np.eval_nonneg ha0.le)
      have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 / ϑ₀)
      linarith
    have h6 : Np.eval a * (1 + C.K * Real.log P) ^ Np.deg ≤ (ϑ₀ / 2) * P := by
      have := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ ϑ₀ / 2)
      have e : ϑ₀ / 2 * (2 / ϑ₀ * (Np.eval a * (1 + C.K * Real.log P) ^ Np.deg)) =
          Np.eval a * (1 + C.K * Real.log P) ^ Np.deg := by field_simp [hϑ₀_pos.ne']
      linarith
    calc Np.eval a * P⁻¹ * (1 + C.K * Real.log P) ^ Np.deg
        = (Np.eval a * (1 + C.K * Real.log P) ^ Np.deg) / P := by ring
      _ ≤ (ϑ₀ / 2 * P) / P := div_le_div_of_nonneg_right h6 hP0.le
      _ = ϑ₀ / 2 := by field_simp [hP0.ne']
  -- Lower bound `ϑ₀ / 2 ≤ f x` whenever `x ≥ 0`, `-C.K * log P ≤ etaCoord P x ≤ η₀`
  have hf_ge_half : ∀ x ≥ 0, -(C.K * Real.log P) ≤ etaCoord P x → etaCoord P x ≤ η₀ →
      ϑ₀ / 2 ≤ f x := by
    intro x hx hlo hhi
    have hη_abs : |etaCoord P x| ≤ C.K * Real.log P :=
      abs_le.mpr ⟨hlo, hhi.trans (hη₀_le_Kcut.trans (by
        have : Kcut ≤ C.K := by unfold Kcut; linarith
        exact mul_le_mul_of_nonneg_right this (by linarith)))⟩
    have hH2 := hH.2.1 x hx hη_abs
    have hth : ϑ₀ ≤ innerTheta (etaCoord P x) := by
      rcases hhi.lt_or_eq with hlt | heq
      · exact (innerTheta_strictAnti hlt).le
      · rw [heq]
    have hf_diff : |f x - innerTheta (etaCoord P x)| ≤ Np.eval a * P⁻¹ * (1 + |etaCoord P x|) ^ Np.deg :=
      le_trans (le_add_of_nonneg_left (abs_nonneg _)) hH2
    have hpow_le : (1 + |etaCoord P x|) ^ Np.deg ≤ (1 + C.K * Real.log P) ^ Np.deg :=
      pow_le_pow_left₀ (by positivity) (by linarith) Np.deg
    have herr : |f x - innerTheta (etaCoord P x)| ≤ ϑ₀ / 2 :=
      hf_diff.trans ((mul_le_mul_of_nonneg_left hpow_le
        (mul_nonneg (Np.eval_nonneg ha0.le) (inv_nonneg.mpr hP0.le))).trans hH2_small)
    linarith [(abs_le.mp herr).1]
  -- Useful auxiliary bounds: `4 * (1 + a + Nrel(a) + Np(a)) ≤ P`, `μ ≤ 1`, `1 ≤ ϖ₁`, `ϖ₂ ≤ 21 * (1 + Np(a))`
  have hP_ge_rel : 4 * (1 + a + Nrel.eval a + Np.eval a) ≤ P := by
    have h1 := hA_rel a (((le_max_right _ _).trans (le_max_left _ _)).trans hAcut_le)
    simp only [PosPoly.eval_add, PosPoly.eval_linear] at h1
    linarith
  have hμ_le1 : μ ≤ 1 := by
    have h1 : μ ≤ Np.eval a * P ^ (-ν⁻¹) := hH.1.2.2.2.1
    have h2 : P ^ (-ν⁻¹) ≤ P⁻¹ := rpow_neg_le_inv_of_one_le hP1.le hL_ge1
    have h3 : Np.eval a * P⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hP0]; linarith [Np.eval_nonneg ha0.le, Nrel.eval_nonneg ha0.le]
    have h4 := mul_le_mul_of_nonneg_left h2 (Np.eval_nonneg ha0.le)
    linarith
  have hNpP_ge1 : 1 ≤ Np.eval a * P := by
    have h1 : (Np.eval a)⁻¹ ≤ P := hH.1.1.trans (mul_le_of_le_one_right hP0.le (gw_le_one_of_nonneg ha0.le 1))
    have hNp0 := Np.eval_pos ha0.le
    calc (1 : ℝ) = Np.eval a * (Np.eval a)⁻¹ := (mul_inv_cancel₀ hNp0.ne').symm
      _ ≤ Np.eval a * P := mul_le_mul_of_nonneg_left h1 hNp0.le
  have hϖ1_ge1 : 1 ≤ frameVarpi ν β (S.eig .frame1) Np := by
    unfold frameVarpi
    apply Real.one_le_rpow hNpP_ge1
    apply mul_nonneg (inv_nonneg.mpr hν0.le)
    unfold frameDelta
    exact add_nonneg (le_max_left _ _) (div_nonneg (by norm_num) (by linarith))
  have hϖ2_le : frameVarpi ν β (S.eig .frame2) Np ≤ 21 * Np1.eval a := by
    have h1 := frameVarpi_le_of_eig_ge (Np := Np) hν1 hν2 ha0 hP1 hlogP_ge3 hlam2_ge
    rw [hNp1_all a]; exact h1
  -- Polynomial domination helpers for `Nout`
  have hNp1_ge1 : 1 ≤ Np1.eval a := by
    rw [hNp1_all a]; linarith [Np.eval_nonneg ha0.le]
  have hNb_ge : 1 ≤ Nbase.eval a ∧ Nfr.eval a ≤ Nbase.eval a ∧ Nfa.eval a ≤ Nbase.eval a ∧
      Namp.eval a ≤ Nbase.eval a ∧ Nfc.eval a ≤ Nbase.eval a ∧ Nrel.eval a ≤ Nbase.eval a := by
    rw [hNbase_all a]
    have h1 := Nfr.eval_nonneg ha0.le; have h2 := Nfa.eval_nonneg ha0.le
    have h3 := Namp.eval_nonneg ha0.le; have h4 := Nfc.eval_nonneg ha0.le
    have h5 := Nrel.eval_nonneg ha0.le
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hNpre_eq : Npre.eval a = 21 * (Np1.eval a * (Nbase.eval a * Nbase.eval a)) := hNpre_all a
  have hNout_eq_Cϑ : Nout.eval a = Cϑ * Npre.eval a := hNout_all a
  dsimp only
  intro i hi
  set θ0 : ℝ := colScale ν β Np Npre (S.eig .frame1) (S.pinCoeff .frame1) (S.pinCoeff .frame2) i
  set θout : ℝ := colScale ν β Np Nout (S.eig .frame1) (S.pinCoeff .frame1) (S.pinCoeff .frame2) i
  have hθout_eq : θout = Cϑ * θ0 := colScale_eq_mul_of_eval hNout_eq_Cϑ
  have hθ0_nn : 0 ≤ θ0 := colScale_nonneg ha0.le hP0 (by linarith)
  have hθ0_le_out : θ0 ≤ θout := by
    rw [hθout_eq]; exact le_mul_of_one_le_left hθ0_nn (le_trans (by norm_num) (le_max_right _ _))
  have hη_mono : ∀ {x₁ x₂ : ℝ}, x₁ ≤ x₂ → etaCoord P x₁ ≤ etaCoord P x₂ := by
    intro x₁ x₂ hle; unfold etaCoord
    linarith [mul_le_mul_of_nonneg_left (show x₁ - 1 ≤ x₂ - 1 by linarith) hP0.le]
  have hf_pos_cold : ∀ x ∈ Icc 0 (cutPoint (-Kcut) P), 0 < f x := by
    intro x hx
    rcases le_total x (cutPoint (-C.K) P) with hle | hge
    · exact (hH.1.2.2.2.2 x ⟨hx.1, hle⟩).1
    · have h1 : -(C.K * Real.log P) ≤ etaCoord P x := by
        have := hη_mono hge; rwa [etaCoord_cutPoint hP0, neg_mul] at this
      have h2 : etaCoord P x ≤ -(Kcut * Real.log P) := by
        have := hη_mono hx.2; rwa [etaCoord_cutPoint hP0, neg_mul] at this
      have h3 : etaCoord P x ≤ η₀ := by
        have : 0 ≤ Kcut * Real.log P := mul_nonneg (show (0 : ℝ) ≤ Kcut by unfold Kcut; linarith) (Real.log_nonneg hP1.le)
        linarith
      have h4 := hf_ge_half x hx.1 h1 h3
      linarith
  -- Establish the three inputs for mode `i`:
  -- (A) Cold bound on `[0, cutPoint (-Kcut) P]`: `|χ_{i,u}(x)| ≤ θout * f x`
  -- (B) Strip + outer strip bound on `|η| ≤ C.K * log P`:
  --     on `|η| ≤ Kcut * log P`, `|χ_{i,u}| + |χ_{i,v}| ≤ θ0`;
  --     on `[η₀, η₁]`, `|χ_{i,u}(xOfη η)| ≤ 27 * θ0` and `|χ_{i,v}(xOfη η)| ≤ 27 * θ0`;
  -- (C) Second term of `Λ`: `2 * |c_i| * |2 a - λ_i| / (ν P) + 2 * |c_i| * μ / (ν P^2) ≤ 6 * θ0`.
  have hModeData :
      (∀ x ∈ Icc 0 (cutPoint (-Kcut) P), |S.chiU i x| ≤ θout * f x) ∧
      (∀ x ≥ 0, |etaCoord P x| ≤ Kcut * Real.log P → |S.chiU i x| + |S.chiV i x| ≤ θ0) ∧
      (∀ η ∈ Icc η₀ η₁, |S.chiU i (xOfη η)| ≤ 27 * θ0 ∧ |S.chiV i (xOfη η)| ≤ 27 * θ0) ∧
      (2 * |S.pinCoeff i| * |2 * a - S.eig i| / (ν * P) +
        2 * |S.pinCoeff i| * μ / (ν * P ^ 2) ≤ 6 * θ0) := by
    have hP6_le1 : P ^ (-(6 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1.le (by norm_num)
    have hNb_le_pre : Nbase.eval a ≤ Npre.eval a := by
      rw [hNpre_eq]
      have hnn : 0 ≤ Nbase.eval a * Nbase.eval a :=
        mul_nonneg (by linarith [hNb_ge.1]) (by linarith [hNb_ge.1])
      have : Nbase.eval a ≤ Nbase.eval a * Nbase.eval a := le_mul_of_one_le_right (by linarith [hNb_ge.1]) hNb_ge.1
      have : Nbase.eval a * Nbase.eval a ≤ Np1.eval a * (Nbase.eval a * Nbase.eval a) :=
        le_mul_of_one_le_left hnn hNp1_ge1
      linarith
    have hNb2_le_pre : Nbase.eval a * Nbase.eval a ≤ Npre.eval a := by
      rw [hNpre_eq]
      have hnn : 0 ≤ Nbase.eval a * Nbase.eval a :=
        mul_nonneg (by linarith [hNb_ge.1]) (by linarith [hNb_ge.1])
      have : Nbase.eval a * Nbase.eval a ≤ Np1.eval a * (Nbase.eval a * Nbase.eval a) :=
        le_mul_of_one_le_left hnn hNp1_ge1
      linarith
    have h21_le_pre : 21 * Np1.eval a * Nbase.eval a ≤ Npre.eval a := by
      rw [hNpre_eq]
      have : Nbase.eval a ≤ Nbase.eval a * Nbase.eval a := le_mul_of_one_le_right (by linarith [hNb_ge.1]) hNb_ge.1
      have := mul_le_mul_of_nonneg_left this (by linarith [hNp1_ge1] : 0 ≤ 21 * Np1.eval a)
      linarith
    simp only [selectedModes, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · -- Case `.frame1`
      obtain ⟨hhot, hstrip, hcold⟩ := hFr_β .frame1 (by simp [frameModes])
      have hθfr_le : Nfr.eval a * frameVarpi ν β (S.eig .frame1) Np * |S.pinCoeff .frame1| ≤ θ0 := by
        unfold θ0 colScale
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hNb_ge.2.1.trans hNb_le_pre) (by linarith)) (abs_nonneg _)
      refine ⟨fun x hx => (hcold x hx).1.trans (mul_le_mul_of_nonneg_right (hθfr_le.trans hθ0_le_out) (hf_pos_cold x hx).le),
        fun x hx hη => le_trans (le_add_of_nonneg_right (by positivity)) ((hstrip x hx hη).trans hθfr_le),
        fun η hη => ?_, ?_⟩
      · have hη_abs : |η| ≤ C.K * Real.log P := abs_le.mpr ⟨by linarith [hη.1, hη₀_nn, hKneed_pos], hη.2.trans hη₁_le⟩
        obtain ⟨hx12, hx2⟩ := hxOfη_mem η hη_abs
        rcases le_total η (Kcut * Real.log P) with hle | hge
        · have hη' : |etaCoord P (xOfη η)| ≤ Kcut * Real.log P := by
            rw [etaCoord_xOfη hP0, abs_of_nonneg (hη₀_nn.trans hη.1)]; exact hle
          have hs := (hstrip (xOfη η) (by linarith) hη').trans hθfr_le
          exact ⟨by linarith [abs_nonneg (S.chiV .frame1 (xOfη η)),
              show 0 ≤ P⁻¹ * (|deriv (S.chiU .frame1) (xOfη η)| + |deriv (S.chiV .frame1) (xOfη η)|) by positivity],
            by linarith [abs_nonneg (S.chiU .frame1 (xOfη η)),
              show 0 ≤ P⁻¹ * (|deriv (S.chiU .frame1) (xOfη η)| + |deriv (S.chiV .frame1) (xOfη η)|) by positivity]⟩
        · have hx_ge : cutPoint Kcut P ≤ xOfη η := by
            unfold cutPoint xOfη; linarith [div_le_div_of_nonneg_right (show Kcut * Real.log P - innerC0 ≤ η - innerC0 by linarith) hP0.le]
          obtain ⟨hv, hu⟩ := hhot (xOfη η) hx_ge
          have h1x3 : 1 + xOfη η ≤ 3 := by linarith
          have h1x27 : (1 + xOfη η) ^ 3 ≤ 27 := by
            calc (1 + xOfη η) ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (by linarith) h1x3 3
              _ = 27 := by norm_num
          have hcj_le_θ0 : |S.pinCoeff .frame1| ≤ θ0 := by
            unfold θ0 colScale
            have h1 : 1 ≤ Npre.eval a * frameVarpi ν β (S.eig .frame1) Np :=
              one_le_mul_of_one_le_of_one_le (hNb_ge.1.trans hNb_le_pre) hϖ1_ge1
            exact le_mul_of_one_le_left (abs_nonneg _) h1
          refine ⟨?_, ?_⟩
          · have h1 : |S.chiU .frame1 (xOfη η)| ≤ P ^ (-(6 : ℝ)) * |S.pinCoeff .frame1| * (1 + xOfη η) ^ 3 :=
              le_trans (le_add_of_nonneg_right (abs_nonneg _)) hu
            calc |S.chiU .frame1 (xOfη η)| ≤ 1 * θ0 * 27 :=
                  h1.trans (mul_le_mul (mul_le_mul hP6_le1 hcj_le_θ0 (abs_nonneg _) zero_le_one) h1x27
                    (pow_nonneg (by linarith) 3) (mul_nonneg zero_le_one hθ0_nn))
              _ = 27 * θ0 := by ring
          · have h1 : |S.chiV .frame1 (xOfη η)| ≤ θ0 * (1 + xOfη η) :=
              (le_trans (le_add_of_nonneg_right (abs_nonneg _)) hv).trans
                (mul_le_mul_of_nonneg_right hθfr_le (by linarith))
            have h2 := mul_le_mul_of_nonneg_left h1x3 hθ0_nn
            linarith
      · -- Second term of `Λ` for `.frame1`
        have h1 : 2 * |S.pinCoeff .frame1| * |2 * a - S.eig .frame1| / (ν * P) ≤ 3 * Nrel.eval a * |S.pinCoeff .frame1| := by
          have haP : a / P ≤ 1 := (div_le_one hP0).mpr (by linarith [Nrel.eval_nonneg ha0.le, Np.eval_nonneg ha0.le])
          have h2ν : 2 / ν ≤ 3 := by rw [div_le_iff₀ hν0]; linarith
          calc 2 * |S.pinCoeff .frame1| * |2 * a - S.eig .frame1| / (ν * P)
              ≤ 2 * |S.pinCoeff .frame1| * (Nrel.eval a * a) / (ν * P) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2a_f1 (by positivity)) (by positivity)
            _ = (2 / ν) * (a / P) * (Nrel.eval a * |S.pinCoeff .frame1|) := by ring
            _ ≤ 3 * 1 * (Nrel.eval a * |S.pinCoeff .frame1|) :=
                mul_le_mul_of_nonneg_right (mul_le_mul h2ν haP (by positivity) (by norm_num))
                  (mul_nonneg (Nrel.eval_nonneg ha0.le) (abs_nonneg _))
            _ = 3 * Nrel.eval a * |S.pinCoeff .frame1| := by ring
        have h2 : 2 * |S.pinCoeff .frame1| * μ / (ν * P ^ 2) ≤ 3 * |S.pinCoeff .frame1| := by
          have h2ν : 2 / ν ≤ 3 := by rw [div_le_iff₀ hν0]; linarith
          have hμP2 : μ / P ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hP0)).mpr (hμ_le1.trans (one_le_pow₀ hP1.le))
          calc 2 * |S.pinCoeff .frame1| * μ / (ν * P ^ 2)
              = (2 / ν) * (μ / P ^ 2) * |S.pinCoeff .frame1| := by ring
            _ ≤ 3 * 1 * |S.pinCoeff .frame1| :=
                mul_le_mul_of_nonneg_right (mul_le_mul h2ν hμP2 (by positivity) (by norm_num)) (abs_nonneg _)
            _ = 3 * |S.pinCoeff .frame1| := by ring
        have h3 : (Nrel.eval a + 1) * |S.pinCoeff .frame1| ≤ 2 * θ0 := by
          unfold θ0 colScale; dsimp only
          have h4 : Nrel.eval a + 1 ≤ 2 * (Npre.eval a * frameVarpi ν β (S.eig .frame1) Np) := by
            have h4a : Nrel.eval a ≤ Npre.eval a := hNb_ge.2.2.2.2.2.trans hNb_le_pre
            have h4b : 1 ≤ Npre.eval a := hNb_ge.1.trans hNb_le_pre
            have h4c : Npre.eval a ≤ Npre.eval a * frameVarpi ν β (S.eig .frame1) Np :=
              le_mul_of_one_le_right (by linarith) hϖ1_ge1
            linarith
          have := mul_le_mul_of_nonneg_right h4 (abs_nonneg (S.pinCoeff .frame1))
          linarith
        linarith
    · -- Case `.frame2` (using `ϖ₂ ≤ 21 * Np1.eval a`)
      obtain ⟨hhot, hstrip, hcold⟩ := hFr_β .frame2 (by simp [frameModes])
      have hθfr_le : Nfr.eval a * frameVarpi ν β (S.eig .frame2) Np * |S.pinCoeff .frame2| ≤ θ0 := by
        unfold θ0 colScale
        have h1 : Nfr.eval a * frameVarpi ν β (S.eig .frame2) Np ≤ Npre.eval a := by
          have h2 : Nfr.eval a * frameVarpi ν β (S.eig .frame2) Np ≤ Nbase.eval a * (21 * Np1.eval a) :=
            mul_le_mul hNb_ge.2.1 hϖ2_le (by
              unfold frameVarpi; exact Real.rpow_nonneg (mul_nonneg (Np.eval_nonneg ha0.le) hP0.le) _)
              (by linarith [hNb_ge.1])
          linarith
        exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      refine ⟨fun x hx => (hcold x hx).1.trans (mul_le_mul_of_nonneg_right (hθfr_le.trans hθ0_le_out) (hf_pos_cold x hx).le),
        fun x hx hη => le_trans (le_add_of_nonneg_right (by positivity)) ((hstrip x hx hη).trans hθfr_le),
        fun η hη => ?_, ?_⟩
      · have hη_abs : |η| ≤ C.K * Real.log P := abs_le.mpr ⟨by linarith [hη.1, hη₀_nn, hKneed_pos], hη.2.trans hη₁_le⟩
        obtain ⟨hx12, hx2⟩ := hxOfη_mem η hη_abs
        rcases le_total η (Kcut * Real.log P) with hle | hge
        · have hη' : |etaCoord P (xOfη η)| ≤ Kcut * Real.log P := by
            rw [etaCoord_xOfη hP0, abs_of_nonneg (hη₀_nn.trans hη.1)]; exact hle
          have hs := (hstrip (xOfη η) (by linarith) hη').trans hθfr_le
          exact ⟨by linarith [abs_nonneg (S.chiV .frame2 (xOfη η)),
              show 0 ≤ P⁻¹ * (|deriv (S.chiU .frame2) (xOfη η)| + |deriv (S.chiV .frame2) (xOfη η)|) by positivity],
            by linarith [abs_nonneg (S.chiU .frame2 (xOfη η)),
              show 0 ≤ P⁻¹ * (|deriv (S.chiU .frame2) (xOfη η)| + |deriv (S.chiV .frame2) (xOfη η)|) by positivity]⟩
        · have hx_ge : cutPoint Kcut P ≤ xOfη η := by
            unfold cutPoint xOfη; linarith [div_le_div_of_nonneg_right (show Kcut * Real.log P - innerC0 ≤ η - innerC0 by linarith) hP0.le]
          obtain ⟨hv, hu⟩ := hhot (xOfη η) hx_ge
          have h1x3 : 1 + xOfη η ≤ 3 := by linarith
          have h1x27 : (1 + xOfη η) ^ 3 ≤ 27 := by
            calc (1 + xOfη η) ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (by linarith) h1x3 3
              _ = 27 := by norm_num
          have hcj_le_θ0 : |S.pinCoeff .frame2| ≤ θ0 := by
            unfold θ0 colScale
            exact le_mul_of_one_le_left (abs_nonneg _) (hNb_ge.1.trans hNb_le_pre)
          refine ⟨?_, ?_⟩
          · have h1 : |S.chiU .frame2 (xOfη η)| ≤ P ^ (-(6 : ℝ)) * |S.pinCoeff .frame2| * (1 + xOfη η) ^ 3 :=
              le_trans (le_add_of_nonneg_right (abs_nonneg _)) hu
            calc |S.chiU .frame2 (xOfη η)| ≤ 1 * θ0 * 27 :=
                  h1.trans (mul_le_mul (mul_le_mul hP6_le1 hcj_le_θ0 (abs_nonneg _) zero_le_one) h1x27
                    (pow_nonneg (by linarith) 3) (mul_nonneg zero_le_one hθ0_nn))
              _ = 27 * θ0 := by ring
          · have h1 : |S.chiV .frame2 (xOfη η)| ≤ θ0 * (1 + xOfη η) :=
              (le_trans (le_add_of_nonneg_right (abs_nonneg _)) hv).trans
                (mul_le_mul_of_nonneg_right hθfr_le (by linarith))
            have h2 := mul_le_mul_of_nonneg_left h1x3 hθ0_nn
            linarith
      · have h1 : 2 * |S.pinCoeff .frame2| * |2 * a - S.eig .frame2| / (ν * P) ≤ 3 * Nrel.eval a * |S.pinCoeff .frame2| := by
          have haP : a / P ≤ 1 := (div_le_one hP0).mpr (by linarith [Nrel.eval_nonneg ha0.le, Np.eval_nonneg ha0.le])
          have h2ν : 2 / ν ≤ 3 := by rw [div_le_iff₀ hν0]; linarith
          calc 2 * |S.pinCoeff .frame2| * |2 * a - S.eig .frame2| / (ν * P)
              ≤ 2 * |S.pinCoeff .frame2| * (Nrel.eval a * a) / (ν * P) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2a_f2 (by positivity)) (by positivity)
            _ = (2 / ν) * (a / P) * (Nrel.eval a * |S.pinCoeff .frame2|) := by ring
            _ ≤ 3 * 1 * (Nrel.eval a * |S.pinCoeff .frame2|) :=
                mul_le_mul_of_nonneg_right (mul_le_mul h2ν haP (by positivity) (by norm_num))
                  (mul_nonneg (Nrel.eval_nonneg ha0.le) (abs_nonneg _))
            _ = 3 * Nrel.eval a * |S.pinCoeff .frame2| := by ring
        have h2 : 2 * |S.pinCoeff .frame2| * μ / (ν * P ^ 2) ≤ 3 * |S.pinCoeff .frame2| := by
          have h2ν : 2 / ν ≤ 3 := by rw [div_le_iff₀ hν0]; linarith
          have hμP2 : μ / P ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hP0)).mpr (hμ_le1.trans (one_le_pow₀ hP1.le))
          calc 2 * |S.pinCoeff .frame2| * μ / (ν * P ^ 2)
              = (2 / ν) * (μ / P ^ 2) * |S.pinCoeff .frame2| := by ring
            _ ≤ 3 * 1 * |S.pinCoeff .frame2| :=
                mul_le_mul_of_nonneg_right (mul_le_mul h2ν hμP2 (by positivity) (by norm_num)) (abs_nonneg _)
            _ = 3 * |S.pinCoeff .frame2| := by ring
        have h3 : (Nrel.eval a + 1) * |S.pinCoeff .frame2| ≤ 2 * θ0 := by
          unfold θ0 colScale; dsimp only
          have h4 : Nrel.eval a + 1 ≤ 2 * Npre.eval a := by
            have : Nrel.eval a ≤ Npre.eval a := hNb_ge.2.2.2.2.2.trans hNb_le_pre
            have : 1 ≤ Npre.eval a := hNb_ge.1.trans hNb_le_pre
            linarith
          have := mul_le_mul_of_nonneg_right h4 (abs_nonneg (S.pinCoeff .frame2))
          linarith
        linarith
    · -- Case `.fast`
      obtain ⟨hcold, hstrip, hhot⟩ := hFa_β
      have hθfa_le : Nfa.eval a * P ≤ θ0 := by
        unfold θ0 colScale
        exact mul_le_mul_of_nonneg_right (hNb_ge.2.2.1.trans hNb_le_pre) hP0.le
      refine ⟨fun x hx => (hcold x hx).2.1.trans (mul_le_mul_of_nonneg_right (hθfa_le.trans hθ0_le_out) (hf_pos_cold x hx).le),
        fun x hx hη => le_trans (le_add_of_nonneg_right (by positivity)) ((hstrip x hx hη).trans hθfa_le),
        fun η hη => ?_, ?_⟩
      · have hη_abs : |η| ≤ C.K * Real.log P := abs_le.mpr ⟨by linarith [hη.1, hη₀_nn, hKneed_pos], hη.2.trans hη₁_le⟩
        obtain ⟨hx12, hx2⟩ := hxOfη_mem η hη_abs
        rcases le_total η (Kcut * Real.log P) with hle | hge
        · have hη' : |etaCoord P (xOfη η)| ≤ Kcut * Real.log P := by
            rw [etaCoord_xOfη hP0, abs_of_nonneg (hη₀_nn.trans hη.1)]; exact hle
          have hs := (hstrip (xOfη η) (by linarith) hη').trans hθfa_le
          exact ⟨by linarith [abs_nonneg (S.chiV .fast (xOfη η)),
              show 0 ≤ P⁻¹ * (|deriv (S.chiU .fast) (xOfη η)| + |deriv (S.chiV .fast) (xOfη η)|) by positivity],
            by linarith [abs_nonneg (S.chiU .fast (xOfη η)),
              show 0 ≤ P⁻¹ * (|deriv (S.chiU .fast) (xOfη η)| + |deriv (S.chiV .fast) (xOfη η)|) by positivity]⟩
        · have hx_ge : cutPoint Kcut P ≤ xOfη η := by
            unfold cutPoint xOfη; linarith [div_le_div_of_nonneg_right (show Kcut * Real.log P - innerC0 ≤ η - innerC0 by linarith) hP0.le]
          obtain ⟨hv, -, hu⟩ := hhot (xOfη η) hx_ge
          have h1x3 : 1 + xOfη η ≤ 3 := by linarith
          have h1x27 : (1 + xOfη η) ^ 3 ≤ 27 := by
            calc (1 + xOfη η) ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (by linarith) h1x3 3
              _ = 27 := by norm_num
          have h1_le_θ0 : 1 ≤ θ0 := by
            unfold θ0 colScale
            exact one_le_mul_of_one_le_of_one_le (hNb_ge.1.trans hNb_le_pre) hP1.le
          refine ⟨?_, ?_⟩
          · have h1 : |S.chiU .fast (xOfη η)| ≤ P ^ (-(6 : ℝ)) * (1 + xOfη η) ^ 3 :=
              le_trans (le_add_of_nonneg_right (abs_nonneg _)) hu
            calc |S.chiU .fast (xOfη η)| ≤ 1 * 27 :=
                  h1.trans (mul_le_mul hP6_le1 h1x27 (pow_nonneg (by linarith) 3) zero_le_one)
              _ ≤ θ0 * 27 := mul_le_mul_of_nonneg_right h1_le_θ0 (by norm_num)
              _ = 27 * θ0 := by ring
          · have h1 : |S.chiV .fast (xOfη η)| ≤ θ0 * (1 + xOfη η) :=
              hv.trans (mul_le_mul_of_nonneg_right hθfa_le (by linarith))
            have h2 := mul_le_mul_of_nonneg_left h1x3 hθ0_nn
            linarith
      · have hcf_le : |S.pinCoeff .fast| ≤ Nfc.eval a := hFC_β.2.2.2.2.2.1
        have h2ν : 2 / ν ≤ 3 := by rw [div_le_iff₀ hν0]; linarith
        have h1 : 2 * |S.pinCoeff .fast| * |2 * a - S.eig .fast| / (ν * P) ≤
            3 * (Nfc.eval a * Nrel.eval a) * P := by
          calc 2 * |S.pinCoeff .fast| * |2 * a - S.eig .fast| / (ν * P)
              ≤ 2 * Nfc.eval a * (Nrel.eval a * P ^ 2) / (ν * P) :=
                div_le_div_of_nonneg_right
                  (mul_le_mul (mul_le_mul_of_nonneg_left hcf_le (by norm_num)) h2a_fa (abs_nonneg _)
                    (mul_nonneg (by norm_num) (Nfc.eval_nonneg ha0.le))) (by positivity)
            _ = (2 / ν) * (Nfc.eval a * Nrel.eval a * P) := by field_simp [hP0.ne', hν0.ne']
            _ ≤ 3 * (Nfc.eval a * Nrel.eval a) * P := by
                have := mul_le_mul_of_nonneg_right h2ν
                  (mul_nonneg (mul_nonneg (Nfc.eval_nonneg ha0.le) (Nrel.eval_nonneg ha0.le)) hP0.le)
                linarith
        have h2 : 2 * |S.pinCoeff .fast| * μ / (ν * P ^ 2) ≤ 3 * Nfc.eval a * P := by
          have hμP3 : μ / P ^ 2 ≤ P := by
            have : μ / P ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hP0)).mpr (hμ_le1.trans (one_le_pow₀ hP1.le))
            linarith
          calc 2 * |S.pinCoeff .fast| * μ / (ν * P ^ 2)
              = (2 / ν) * |S.pinCoeff .fast| * (μ / P ^ 2) := by ring
            _ ≤ 3 * Nfc.eval a * P :=
                mul_le_mul (mul_le_mul h2ν hcf_le (abs_nonneg _) (by norm_num)) hμP3 (by positivity)
                  (mul_nonneg (by norm_num) (Nfc.eval_nonneg ha0.le))
        have h3 : Nfc.eval a * Nrel.eval a + Nfc.eval a ≤ 2 * Npre.eval a := by
          have ha1 : Nfc.eval a * Nrel.eval a ≤ Nbase.eval a * Nbase.eval a :=
            mul_le_mul hNb_ge.2.2.2.2.1 hNb_ge.2.2.2.2.2 (Nrel.eval_nonneg ha0.le) (by linarith [hNb_ge.1])
          have ha2 : Nfc.eval a ≤ Npre.eval a := hNb_ge.2.2.2.2.1.trans hNb_le_pre
          linarith [ha1.trans hNb2_le_pre]
        have h4 := mul_le_mul_of_nonneg_right h3 hP0.le
        unfold θ0 colScale; linarith
    · -- Case `.amp`
      obtain ⟨hcold, hstrip, -⟩ := hAmp_β
      have hθamp_le : Namp.eval a / P ≤ θ0 := by
        unfold θ0 colScale
        exact div_le_div_of_nonneg_right (hNb_ge.2.2.2.1.trans hNb_le_pre) hP0.le
      refine ⟨fun x hx => ?_,
        fun x hx hη => by
          have hη' : |etaCoord P x| ≤ C.K * Real.log P :=
            hη.trans (mul_le_mul_of_nonneg_right (by unfold Kcut; linarith) (by linarith))
          exact le_trans (le_add_of_nonneg_right (by positivity)) ((hstrip x hx hη').trans hθamp_le),
        fun η hη => ?_, ?_⟩
      · rcases le_total x (cutPoint (-C.K) P) with hle | hge
        · exact (hcold x ⟨hx.1, hle⟩).1.trans
            (mul_le_mul_of_nonneg_right (hθamp_le.trans hθ0_le_out) (hf_pos_cold x hx).le)
        · have h1 : -(C.K * Real.log P) ≤ etaCoord P x := by
            have := hη_mono hge; rwa [etaCoord_cutPoint hP0, neg_mul] at this
          have h2 : etaCoord P x ≤ -(Kcut * Real.log P) := by
            have := hη_mono hx.2; rwa [etaCoord_cutPoint hP0, neg_mul] at this
          have hK0 : 0 ≤ Kcut * Real.log P :=
            mul_nonneg (show (0 : ℝ) ≤ Kcut by unfold Kcut; linarith) (Real.log_nonneg hP1.le)
          have hη_abs : |etaCoord P x| ≤ C.K * Real.log P := abs_le.mpr ⟨h1, by linarith⟩
          have hχ_bd : |S.chiU .amp x| ≤ θ0 :=
            le_trans (le_add_of_nonneg_right (abs_nonneg _))
              (le_trans (le_add_of_nonneg_right (by positivity)) ((hstrip x hx.1 hη_abs).trans hθamp_le))
          have hf_ge : ϑ₀ / 2 ≤ f x := hf_ge_half x hx.1 h1 (by linarith)
          have hrc := relfour_cold hϑ₀_pos hθ0_nn hχ_bd hf_ge
          have hcoef : 2 * θ0 / ϑ₀ ≤ θout := by
            rw [hθout_eq]
            have h1' : 2 / ϑ₀ ≤ Cϑ := le_trans (div_le_div_of_nonneg_right (by norm_num) hϑ₀_pos.le) (le_max_left _ _)
            have h2' := mul_le_mul_of_nonneg_right h1' hθ0_nn
            have heq : 2 * θ0 / ϑ₀ = 2 / ϑ₀ * θ0 := by ring
            linarith
          exact hrc.trans (mul_le_mul_of_nonneg_right hcoef (hf_pos_cold x hx).le)
      · have hη_abs : |η| ≤ C.K * Real.log P := abs_le.mpr ⟨by linarith [hη.1, hη₀_nn, hKneed_pos], hη.2.trans hη₁_le⟩
        obtain ⟨hx12, -⟩ := hxOfη_mem η hη_abs
        have hs := (hstrip (xOfη η) (by linarith) (by rw [etaCoord_xOfη hP0]; exact hη_abs)).trans hθamp_le
        exact ⟨by linarith [abs_nonneg (S.chiV .amp (xOfη η)),
            show 0 ≤ P⁻¹ * (|deriv (S.chiU .amp) (xOfη η)| + |deriv (S.chiV .amp) (xOfη η)|) by positivity],
          by linarith [abs_nonneg (S.chiU .amp (xOfη η)),
            show 0 ≤ P⁻¹ * (|deriv (S.chiU .amp) (xOfη η)| + |deriv (S.chiV .amp) (xOfη η)|) by positivity]⟩
      · have h2ν : 2 / ν ≤ 3 := by rw [div_le_iff₀ hν0]; linarith
        have haP : a / P ≤ 1 := (div_le_one hP0).mpr (by linarith [Nrel.eval_nonneg ha0.le, Np.eval_nonneg ha0.le])
        have h1 : 2 * |S.pinCoeff .amp| * |2 * a - S.eig .amp| / (ν * P) ≤
            3 * (Nrel.eval a * Nrel.eval a) / P := by
          calc 2 * |S.pinCoeff .amp| * |2 * a - S.eig .amp| / (ν * P)
              ≤ 2 * (Nrel.eval a / P) * (Nrel.eval a * a) / (ν * P) :=
                div_le_div_of_nonneg_right
                  (mul_le_mul (mul_le_mul_of_nonneg_left hcamp_bd (by norm_num)) h2a_amp (abs_nonneg _)
                    (mul_nonneg (by norm_num) (div_nonneg (Nrel.eval_nonneg ha0.le) hP0.le))) (by positivity)
            _ = (2 / ν) * (a / P) * ((Nrel.eval a * Nrel.eval a) / P) := by field_simp [hP0.ne', hν0.ne']
            _ ≤ 3 * 1 * ((Nrel.eval a * Nrel.eval a) / P) :=
                mul_le_mul_of_nonneg_right (mul_le_mul h2ν haP (by positivity) (by norm_num))
                  (div_nonneg (mul_nonneg (Nrel.eval_nonneg ha0.le) (Nrel.eval_nonneg ha0.le)) hP0.le)
            _ = 3 * (Nrel.eval a * Nrel.eval a) / P := by ring
        have h2 : 2 * |S.pinCoeff .amp| * μ / (ν * P ^ 2) ≤ 3 * Nrel.eval a / P := by
          have hμP2 : μ / P ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hP0)).mpr (hμ_le1.trans (one_le_pow₀ hP1.le))
          calc 2 * |S.pinCoeff .amp| * μ / (ν * P ^ 2)
              ≤ 2 * (Nrel.eval a / P) * μ / (ν * P ^ 2) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcamp_bd (by norm_num)) hμ0.le) (by positivity)
            _ = (2 / ν) * (μ / P ^ 2) * (Nrel.eval a / P) := by ring
            _ ≤ 3 * 1 * (Nrel.eval a / P) :=
                mul_le_mul_of_nonneg_right (mul_le_mul h2ν hμP2 (by positivity) (by norm_num))
                  (div_nonneg (Nrel.eval_nonneg ha0.le) hP0.le)
            _ = 3 * Nrel.eval a / P := by ring
        have h3 : Nrel.eval a * Nrel.eval a + Nrel.eval a ≤ 2 * Npre.eval a := by
          have ha1 : Nrel.eval a * Nrel.eval a ≤ Nbase.eval a * Nbase.eval a :=
            mul_le_mul hNb_ge.2.2.2.2.2 hNb_ge.2.2.2.2.2 (Nrel.eval_nonneg ha0.le) (by linarith [hNb_ge.1])
          have ha2 : Nrel.eval a ≤ Npre.eval a := hNb_ge.2.2.2.2.2.trans hNb_le_pre
          linarith [ha1.trans hNb2_le_pre]
        have h4 := div_le_div_of_nonneg_right h3 hP0.le
        have hdiv : 3 * (Nrel.eval a * Nrel.eval a) / P + 3 * Nrel.eval a / P =
            3 * ((Nrel.eval a * Nrel.eval a + Nrel.eval a) / P) := by ring
        have hdiv2 : 3 * (2 * Npre.eval a / P) = 6 * (Npre.eval a / P) := by ring
        unfold θ0 colScale; dsimp only; linarith
  obtain ⟨hCold_i, hStrip_i, hHotStrip_i, hLam2_i⟩ := hModeData
  obtain ⟨U, hU_open, hIU, hw1, hw2, hweq⟩ := hWeq i hi
  -- Apply `relative_fuel_bound'` on `[η₀, ηe]`
  have hrel := relative_fuel_bound' hηe_ge hν0 hP0 (heig_nn i hi) hμ0.le hU_open hIU
    (fun η hη => (hRic η hη).1) (fun η hη => (hRic η hη).2.1)
    (fun η hη => ⟨(hRic η hη).2.2.1, (hRic η hη).2.2.2.1⟩)
    (fun η hη => (hRic η hη).2.2.2.2.1)
    (fun η hη => ⟨(hRic η hη).2.2.2.2.2.1, (hRic η hη).2.2.2.2.2.2⟩)
    (fun η hη => by
      have hη_abs : |η| ≤ C.K * Real.log P := abs_le.mpr ⟨by linarith [hη.1, hη₀_nn, hKneed_pos], hη.2.trans hη₁_le⟩
      have h1 := hxOfη_mem η hη_abs; exact ⟨by linarith [h1.1], h1.2⟩)
    (fun η hη => (hHotStrip_i η hη).1) (fun η hη => (hHotStrip_i η hη).2)
    (fun η hη => (mul_div_cancel₀ _ (hRic η hη).1.ne').symm)
    hw1 hw2 hweq
  refine ⟨?_, ?_⟩
  · -- Part 1: `η₀ ≤ etaCoord P x ≤ ηe`
    intro x hx hη_lo hη_hi
    set η := etaCoord P x
    have hx_eq : xOfη η = x := xOfη_etaCoord hP0
    have hη_mem : η ∈ Icc η₀ ηe := ⟨hη_lo, hη_hi⟩
    have hfη_nn : 0 ≤ f x := by
      have h1 := (hRic η ⟨hη_lo, hη_hi.trans (by unfold η₁; linarith)⟩).1
      dsimp only at h1; rw [hx_eq] at h1; exact h1.le
    have hf0_ge : ϑ₀ / 2 ≤ profF ν β (xOfη η₀) := by
      have hη₀_abs : |η₀| ≤ C.K * Real.log P :=
        abs_le.mpr ⟨by linarith [hη₀_nn, hKneed_pos],
          hη₀_le_Kcut.trans (mul_le_mul_of_nonneg_right (by unfold Kcut; linarith) (by linarith))⟩
      have hx0 := (hxOfη_mem η₀ hη₀_abs).1
      exact hf_ge_half (xOfη η₀) (by linarith)
        (by rw [etaCoord_xOfη hP0]; linarith [hη₀_nn, hKneed_pos])
        (by rw [etaCoord_xOfη hP0])
    have hbd := relfour_bound hη₀_nn hη_lo hfη_nn hϑ₀_pos hf0_ge
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 27) hθ0_nn) le_rfl le_rfl hLam2_i
      (by
        have h1 := hrel η hη_mem
        rw [hx_eq] at h1
        have heq : 27 * θ0 + 2 * |S.pinCoeff i| * |2 * a - S.eig i| / (ν * P) +
            2 * |S.pinCoeff i| * μ / (ν * P ^ 2) =
            27 * θ0 + (2 * |S.pinCoeff i| * |2 * a - S.eig i| / (ν * P) +
              2 * |S.pinCoeff i| * μ / (ν * P ^ 2)) := by ring
        rwa [heq] at h1)
    have hcoef : 2 * max (2 * (27 * θ0) / ϑ₀) (27 * θ0 + 6 * θ0) ≤ θout := by
      rw [hθout_eq]
      have h1 : 2 * (2 * (27 * θ0) / ϑ₀) = (108 / ϑ₀) * θ0 := by ring
      have h2 : 2 * (27 * θ0 + 6 * θ0) = 66 * θ0 := by ring
      have h3 : 2 * max (2 * (27 * θ0) / ϑ₀) (27 * θ0 + 6 * θ0) =
          max (2 * (2 * (27 * θ0) / ϑ₀)) (2 * (27 * θ0 + 6 * θ0)) :=
        mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)
      rw [h3, h1, h2]
      exact max_le (mul_le_mul_of_nonneg_right (le_max_left _ _) hθ0_nn)
        (mul_le_mul_of_nonneg_right (le_trans (by norm_num) (le_max_right _ _)) hθ0_nn)
    exact hbd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (by linarith)) hfη_nn)
  · -- Part 2: `x ≥ 0`, `etaCoord P x ≤ η₀`
    intro x hx hη_le
    rcases le_total x (cutPoint (-Kcut) P) with hx_cold | hx_strip
    · exact hCold_i x ⟨hx, hx_cold⟩
    · have hη_lo : -(Kcut * Real.log P) ≤ etaCoord P x := by
        have h1 := hη_mono hx_strip
        rwa [etaCoord_cutPoint hP0, neg_mul] at h1
      have hη_abs : |etaCoord P x| ≤ Kcut * Real.log P :=
        abs_le.mpr ⟨hη_lo, hη_le.trans hη₀_le_Kcut⟩
      have hχ_bd : |S.chiU i x| ≤ θ0 :=
        le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hStrip_i x hx hη_abs)
      have hf_ge : ϑ₀ / 2 ≤ f x :=
        hf_ge_half x hx (by
          have h1 : Kcut * Real.log P ≤ C.K * Real.log P :=
            mul_le_mul_of_nonneg_right (by unfold Kcut; linarith) (by linarith)
          linarith) hη_le
      have hrc := relfour_cold hϑ₀_pos hθ0_nn hχ_bd hf_ge
      have hcoef : 2 * θ0 / ϑ₀ ≤ θout := by
        rw [hθout_eq]
        have h1 : 2 / ϑ₀ ≤ Cϑ := le_trans (div_le_div_of_nonneg_right (by norm_num) hϑ₀_pos.le) (le_max_left _ _)
        have h2 := mul_le_mul_of_nonneg_right h1 hθ0_nn
        have heq : 2 * θ0 / ϑ₀ = 2 / ϑ₀ * θ0 := by ring
        linarith
      exact hrc.trans (mul_le_mul_of_nonneg_right hcoef (by linarith))

/-- **Corollary `rc9:relfour` (#66, paper line 29605)**, chaining within-track `rc9_Qfree_of`,
`rc9_frames_of`, `rc9_fast_of`, and `rc9_amp_of` so only cross-track statements
(`filteredprepv6_pinned_statement'`, `filteredprepv6_columns_statement'`, `uc8_fastcol_statement'`)
and literal `Need.*` inputs remain. -/
theorem rc9_relfour_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (hPin : ∀ C : CutsData, filteredprepv6_pinned_statement' PF C)
    (hCols : ∀ C : CutsData, filteredprepv6_columns_statement' PF C)
    (hFastCol : uc8_fastcol_statement' PF)
    (hQIn : Need.QfreeInputs PF)
    (hFrAux : Need.FrameAuxInputs PF)
    (hFLIn : Need.FastLocInputs PF)
    (hFaIn : Need.FastFaInputs PF)
    (hAmpIn : ∀ C : CutsData, Need.AmpColumnInputs PF C)
    (hRelIn : Need.RelFourInputs PF) :
    rc9_relfour_statement' PF :=
  rc9_relfour_of_cols PF
    (rc9_Qfree_of PF hQIn)
    (rc9_frames_of PF hQIn hFrAux)
    (rc9_fast_of PF hFastCol hQIn hFLIn hFaIn)
    (fun C => rc9_amp_of PF C (hPin C) (hCols C) (hAmpIn C))
    hFastCol hRelIn

end ThermoBlowup.Dyn.VIIC
