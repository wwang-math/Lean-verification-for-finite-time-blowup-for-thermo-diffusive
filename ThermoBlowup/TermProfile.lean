import ThermoBlowup.DynPF6
import ThermoBlowup.DynHotFlat

/-!
# Corollary `evo:terminal`: the reference profile beyond the reaction layer

* `profW_sharp`: `w₀(x) = 2 log P_b + log(ν/2) - 2 log x + o(1)` uniformly in `x ≥ 2` and
  `ν ∈ [1/2, 1]`, as `β → ∞` (in the paper: `P/P_b → 1`, the strip comparison
  `e^{w₀(b_h)}/(νP_b²) → 1/2` and the bound on `w₀' + 2/x`, integrated from `b_h → 1`);
* `scales_sharp`: `|a - 2 log β| ≤ log log β + 7`, `|P_b - βa| ≤ 4β` and the coarse consequences.
-/

open Real Set Filter Topology
open ThermoBlowup.Dyn

namespace ThermoBlowup.Terminal

/-- `|log(2q)| ≤ 2|2q - 1|` when `|2q - 1| ≤ 1/2`. -/
lemma abs_log_le_two {t : ℝ} (ht : |t - 1| ≤ 1 / 2) : |Real.log t| ≤ 2 * |t - 1| := by
  have h := abs_le.mp ht
  have ht0 : 0 < t := by linarith [h.1]
  rw [abs_le]
  constructor
  · have h1 := Real.one_sub_inv_le_log_of_pos ht0
    have h2 : 1 - t⁻¹ = (t - 1) / t := by field_simp
    rw [h2] at h1
    refine le_trans ?_ h1
    rw [le_div_iff₀ ht0]
    have h3 := neg_abs_le (t - 1)
    have h4 : 0 ≤ |t - 1| := abs_nonneg _
    nlinarith [h.1]
  · have h1 := Real.log_le_sub_one_of_pos ht0
    have h2 := le_abs_self (t - 1)
    have h3 := abs_nonneg (t - 1)
    linarith

set_option maxHeartbeats 1000000 in
/-- **The scales `assemblev3:scales` in the notation of the statement layer.** -/
theorem scales_sharp : ∃ β₁ : ℝ, 1 < β₁ ∧ ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
    |Dyn.refA ν β - 2 * Real.log β| ≤ Real.log (Real.log β) + 7 ∧
    |Dyn.refP ν β - β * Dyn.refA ν β| ≤ 4 * β ∧
    10 ^ 6 ≤ Real.log β ∧ Real.log β ≤ Dyn.refA ν β ∧ Dyn.refA ν β ≤ 3 * Real.log β ∧
    β ≤ Dyn.refP ν β ∧ Real.log (Dyn.refP ν β) ≤ Dyn.refA ν β := by
  obtain ⟨β_cf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β_sc, hsc⟩ := assembled_scales canonColdFamily
  obtain ⟨β_Z, hZ⟩ := mZero_spec canonColdFamily
  refine ⟨max (max β_cf β_sc) (max β_Z 2), lt_of_lt_of_le (by norm_num)
    ((le_max_right _ _).trans (le_max_right _ _)), fun β hβ ν hν => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨b1, b2⟩, b3, _⟩ := hβ
  have C := hcf β b1 ν hν
  obtain ⟨hy, hy0⟩ := hZ β b3 ν hν
  obtain ⟨_, h2, _⟩ := hsc β b2 ν hν _ hy hy0
  exact ⟨C.haβ, h2, C.hlogβ, C.hloga, C.halog, C.hPβ, C.hlogP⟩

set_option maxHeartbeats 2000000 in
/-- **The logarithmic law of the reference temperature beyond the reaction layer.** For every
`ε > 0`, for all large `β`, uniformly in `ν ∈ [1/2, 1]` and `x ≥ 2`:
`|w₀(x) - (2 log P_b + log(ν/2) - 2 log x)| ≤ ε`. -/
theorem profW_sharp {ε : ℝ} (hε : 0 < ε) :
    ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ x ≥ (2 : ℝ),
      |Dyn.profW ν β x - (2 * Real.log (Dyn.refP ν β) + Real.log (ν / 2) - 2 * Real.log x)| ≤
        ε := by
  obtain ⟨β_cf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β_Z, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨β_A, hA⟩ := asm_facts canonColdFamily
  obtain ⟨β_h, hh⟩ := hot_fuel_profile_family canonColdFamily (Astar := 1) le_rfl
  obtain ⟨N, β_2, hH2⟩ := PF.canon_profile_H2 PF.canonCutsData
  -- smallness of the strip error and of the logarithmic shift
  obtain ⟨β_s, hβs1, hs⟩ := DynCold.posPoly_prod_small N (PosPoly.oneAddPow 1 one_pos 0) N.deg
    (87 ^ N.deg) (by positivity) (κ := 1) (η := min (ε / 16) (1 / 16)) one_pos
    (lt_min (by positivity) (by norm_num))
  obtain ⟨β_t, hβt1, ht⟩ := DynCold.poly_rpow_small 176 1 (κ := 1) (η := min (ε / 16) (1 / 16))
    one_pos (lt_min (by positivity) (by norm_num))
  refine ⟨max (max (max β_cf β_Z) (max β_A β_h)) (max (max β_2 β_s) (max β_t (Real.exp (12 / ε)))),
    fun β hβ ν hν x hx => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨b1, b2⟩, b3, b4⟩, ⟨b5, b6⟩, b7, b8⟩ := hβ
  have C := hcf β b1 ν hν
  obtain ⟨hy, hy0⟩ := hZ β b2 ν hν
  have Fa := hA β b3 ν hν _ hy hy0
  obtain ⟨hα0, hα1, hhot⟩ := hh β b4 ν hν
  have hstrip := hH2 β b5 ν hν
  -- names
  obtain ⟨a, ha⟩ : ∃ a, a = Dyn.refA ν β := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = Dyn.refP ν β := ⟨_, rfl⟩
  have hPst : Pstar (famA canonK canonK' ν β) = P := by rw [hP]; rfl
  have hPst' : Pstar (mZero canonK canonK' β ν).2.2.2.1 = P := by rw [hP]; rfl
  have hfa : famA canonK canonK' ν β = a := by rw [ha]; rfl
  have hν0 : 0 < ν := by linarith [hν.1]
  have hβ1 : 1 < β := C.hβ
  have hβ0 : 0 < β := by linarith
  have hlb : 10 ^ 6 ≤ Real.log β := C.hlogβ
  have ha3 : a ≤ 3 * Real.log β := by rw [← hfa]; exact C.halog
  have hla : Real.log β ≤ a := by rw [← hfa]; exact C.hloga
  have hPβ : β ≤ P := by rw [← hPst]; exact C.hPβ
  have hlP : Real.log P ≤ a := by rw [← hPst, ← hfa]; exact C.hlogP
  have hP0 : 0 < P := by linarith
  have hlbP : Real.log β ≤ Real.log P := Real.log_le_log hβ0 hPβ
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hlP0 : 0 ≤ Real.log P := by linarith
  have hc := innerC0_bounds
  rw [hPst] at hhot
  rw [hfa] at hhot hα1 hα0
  dsimp only at hstrip
  rw [← hP, ← ha] at hstrip
  -- the anchor `x₁ = R + 80 log P/P`
  obtain ⟨x₁, hx₁⟩ : ∃ x₁ : ℝ, x₁ = aR β (mZero canonK canonK' β ν) +
      20 * (1 + 3) * Real.log P / P := ⟨_, rfl⟩
  have hη₁ : Dyn.etaCoord P x₁ = 6 * Real.log β + 80 * Real.log P := by
    have h1 := Fa.hηR
    rw [hPst'] at h1
    unfold cutZ at h1
    unfold Dyn.etaCoord
    rw [hx₁]
    field_simp
    linarith
  obtain ⟨η₁, hη⟩ : ∃ η₁ : ℝ, η₁ = Dyn.etaCoord P x₁ := ⟨_, rfl⟩
  rw [← hη] at hη₁
  have hη0 : 0 ≤ η₁ := by linarith
  have hη86 : η₁ ≤ 86 * Real.log P := by linarith
  have hx₁e : x₁ = 1 + (η₁ - innerC0) / P := by
    rw [hη]; unfold Dyn.etaCoord; field_simp; ring
  have hx₁1 : 1 ≤ x₁ := by
    rw [hx₁e]
    have : 0 ≤ (η₁ - innerC0) / P := div_nonneg (by linarith [hc.2]) hP0.le
    linarith
  -- `log P/P` is small
  have hPinv : β ^ (-(1 : ℝ)) = β⁻¹ := Real.rpow_neg_one β
  have ht1 : 176 * a * β⁻¹ ≤ min (ε / 16) (1 / 16) := by
    have := ht β b7 a ha0.le ha3
    rwa [pow_one, hPinv] at this
  have hinv : P⁻¹ ≤ β⁻¹ := inv_anti₀ hβ0 hPβ
  have hshift : (η₁ - innerC0) / P ≤ min (ε / 32) (1 / 32) := by
    have h1 : η₁ - innerC0 ≤ 88 * a := by linarith [hc.1]
    have h2 : (η₁ - innerC0) / P ≤ 88 * a * β⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul h1 hinv (by positivity) (by positivity)
    have h3 : 88 * a * β⁻¹ ≤ min (ε / 16) (1 / 16) / 2 := by linarith
    refine h2.trans (h3.trans ?_)
    rw [le_min_iff]
    constructor
    · have := min_le_left (ε / 16) (1 / 16 : ℝ); linarith
    · have := min_le_right (ε / 16) (1 / 16 : ℝ); linarith
  have hx₁2 : x₁ ≤ 2 := by
    rw [hx₁e]; have := hshift.trans (min_le_right _ _); linarith
  have hlogx₁ : 0 ≤ Real.log x₁ ∧ Real.log x₁ ≤ ε / 32 := by
    refine ⟨Real.log_nonneg hx₁1, ?_⟩
    have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < x₁)
    have h2 := hshift.trans (min_le_left _ _)
    rw [hx₁e] at h1 ⊢
    linarith
  -- the strip comparison at `x₁`
  have hq := hstrip x₁ (by linarith) (by
    rw [← hη, abs_of_nonneg hη0]
    refine hη86.trans (mul_le_mul_of_nonneg_right ?_ hlP0)
    linarith [PF.cutsData_K_ge_thousand PF.canonCutsData])
  rw [← hη, abs_of_nonneg hη0] at hq
  have hq1 : |Dyn.profEvalE ν β x₁ / (ν * P ^ 2) - Real.exp (-(innerTheta η₁)) / 2| ≤
      min (ε / 16) (1 / 16) := by
    have h1 := (le_add_of_nonneg_right (abs_nonneg _)).trans hq
    refine h1.trans ?_
    have h2 := hs β b6 a ha1 ha3
    rw [PosPoly.eval_oneAddPow, pow_zero, mul_one, mul_one, hPinv] at h2
    refine le_trans ?_ h2
    have hNe : 0 ≤ N.eval a := (N.eval_pos ha0.le).le
    have h3 : (1 + η₁) ^ N.deg ≤ 87 ^ N.deg * a ^ N.deg := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith) (by linarith) _
    calc N.eval a * P⁻¹ * (1 + η₁) ^ N.deg ≤ N.eval a * β⁻¹ * (87 ^ N.deg * a ^ N.deg) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hinv hNe) h3 (by positivity) (by positivity)
      _ = N.eval a * (87 ^ N.deg * a ^ N.deg) * β⁻¹ := by ring
  have hθ : innerTheta η₁ ≤ min (ε / 16) (1 / 16) := by
    have h1 := innerTheta_le_two_exp hη0
    have h2 : Real.log P ≤ η₁ / √2 := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr two_pos)]
      have h3 : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      nlinarith
    have h3 : Real.exp (-(η₁ / √2)) ≤ P⁻¹ := by
      rw [← Real.exp_log hP0, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    have h4 : 2 * P⁻¹ ≤ 176 * a * β⁻¹ := by
      have h5 : 0 < β⁻¹ := inv_pos.mpr hβ0
      nlinarith
    linarith
  have hθ0 := (innerTheta_pos η₁).le
  -- the value at `x₁`
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = Dyn.profEvalE ν β x₁ / (ν * P ^ 2) := ⟨_, rfl⟩
  rw [← hqdef] at hq1
  have hνP : 0 < ν * P ^ 2 := by positivity
  have hq0 : 0 < q := by rw [hqdef]; exact div_pos (Real.exp_pos _) hνP
  have h2q : |2 * q - 1| ≤ 3 * min (ε / 16) (1 / 16) := by
    have h1 : 1 - innerTheta η₁ ≤ Real.exp (-(innerTheta η₁)) := by
      have := Real.add_one_le_exp (-(innerTheta η₁)); linarith
    have h2 : Real.exp (-(innerTheta η₁)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h3 := abs_le.mp hq1
    rw [abs_le]
    constructor <;> linarith [h3.1, h3.2]
  have hlog2q : |Real.log (2 * q)| ≤ 6 * min (ε / 16) (1 / 16) := by
    have h1 := abs_log_le_two (t := 2 * q)
      (h2q.trans (by have := min_le_right (ε / 16) (1 / 16 : ℝ); linarith))
    linarith
  have hw₁ : Dyn.profW ν β x₁ = 2 * Real.log P + Real.log (ν / 2) + Real.log (2 * q) := by
    have h1 : Dyn.profW ν β x₁ = Real.log (ν * P ^ 2 * q) := by
      rw [hqdef, mul_div_cancel₀ _ hνP.ne']
      exact (Real.log_exp _).symm
    rw [h1, show ν * P ^ 2 * q = P ^ 2 * (ν / 2) * (2 * q) by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    push_cast; ring
  -- the primitive `g = w₀ + 2 log x`
  have hder : ∀ t ≥ x₁, HasDerivAt (fun t => Dyn.profW ν β t + 2 * Real.log t)
      (asmW' canonK canonK' β ν (mZero canonK canonK' β ν) t + 2 / t) t := by
    intro t ht'
    have ht0 : 0 < t := by linarith
    have h1 : HasDerivAt (asmW canonK canonK' β ν (mZero canonK canonK' β ν))
        (asmW' canonK canonK' β ν (mZero canonK canonK' β ν) t) t := (Fa.ode t ht0.le).2.2.1
    have hev : Dyn.profW ν β =ᶠ[𝓝 t] asmW canonK canonK' β ν (mZero canonK canonK' β ν) := by
      filter_upwards [lt_mem_nhds ht0] with z hz
      show asmW canonK canonK' β ν (mZero canonK canonK' β ν) |z| = _
      rw [abs_of_pos hz]
    exact ((h1.congr_of_eventuallyEq hev).add ((Real.hasDerivAt_log ht0.ne').const_mul 2)).congr_deriv
      (by ring)
  have hbd : ∀ t ≥ x₁, |asmW' canonK canonK' β ν (mZero canonK canonK' β ν) t + 2 / t| ≤
      3 / a * (t ^ 2)⁻¹ := by
    intro t ht'
    have ht0 : 0 < t := by linarith
    have ht1 : 1 ≤ t := hx₁1.trans ht'
    obtain ⟨-, -, -, -, -, -, -, h1, -⟩ := hhot t (by rw [← hx₁]; exact ht')
    refine h1.trans ?_
    have h2 : 2 / (a * t ^ 3) ≤ 2 / a * (t ^ 2)⁻¹ := by
      have h3 : (t ^ 3)⁻¹ ≤ (t ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ ht1 (by norm_num))
      calc 2 / (a * t ^ 3) = 2 / a * (t ^ 3)⁻¹ := by field_simp
        _ ≤ 2 / a * (t ^ 2)⁻¹ := mul_le_mul_of_nonneg_left h3 (by positivity)
    have h4 : P ^ (-(1 : ℝ)) * t ^ (-3 + famMu canonK canonK' ν β / a) / a ≤
        1 / a * (t ^ 2)⁻¹ := by
      have h5 : P ^ (-(1 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
      have h6 : t ^ (-3 + famMu canonK canonK' ν β / a) ≤ (t ^ 2)⁻¹ := by
        rw [← Real.rpow_natCast t 2, ← Real.rpow_neg ht0.le]
        exact Real.rpow_le_rpow_of_exponent_le ht1 (by push_cast; linarith)
      have h7 : P ^ (-(1 : ℝ)) * t ^ (-3 + famMu canonK canonK' ν β / a) ≤ 1 * (t ^ 2)⁻¹ :=
        mul_le_mul h5 h6 (by positivity) (by norm_num)
      calc _ ≤ 1 * (t ^ 2)⁻¹ / a := div_le_div_of_nonneg_right h7 ha0.le
        _ = _ := by ring
    calc _ ≤ 2 / a * (t ^ 2)⁻¹ + 1 / a * (t ^ 2)⁻¹ := add_le_add h2 h4
      _ = _ := by ring
  have hinvd : ∀ t ≥ x₁, HasDerivAt (fun t : ℝ => 3 / a * t⁻¹) (3 / a * -(t ^ 2)⁻¹) t := by
    intro t ht'
    have ht0 : 0 < t := by linarith
    exact (hasDerivAt_inv ht0.ne').const_mul _
  have hup : AntitoneOn (fun t => (Dyn.profW ν β t + 2 * Real.log t) + 3 / a * t⁻¹) (Ici x₁) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) (fun t ht' =>
      ((hder t ht').add (hinvd t ht')).continuousAt.continuousWithinAt) (fun t ht' => ?_)
      (fun t ht' => ?_)
    · rw [interior_Ici] at ht'
      exact ((hder t (le_of_lt ht')).add (hinvd t (le_of_lt ht'))).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at ht'
      rw [((hder t (le_of_lt ht')).fun_add (hinvd t (le_of_lt ht'))).deriv]
      have := (abs_le.mp (hbd t (le_of_lt ht'))).2
      linarith
  have hdown : MonotoneOn (fun t => (Dyn.profW ν β t + 2 * Real.log t) - 3 / a * t⁻¹) (Ici x₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) (fun t ht' =>
      ((hder t ht').sub (hinvd t ht')).continuousAt.continuousWithinAt) (fun t ht' => ?_)
      (fun t ht' => ?_)
    · rw [interior_Ici] at ht'
      exact ((hder t (le_of_lt ht')).sub (hinvd t (le_of_lt ht'))).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at ht'
      rw [((hder t (le_of_lt ht')).fun_sub (hinvd t (le_of_lt ht'))).deriv]
      have := (abs_le.mp (hbd t (le_of_lt ht'))).1
      linarith
  have hxx : x₁ ≤ x := hx₁2.trans hx
  have hx0 : 0 < x := by linarith
  have u1 := hup (mem_Ici.mpr le_rfl) (mem_Ici.mpr hxx) hxx
  have u2 := hdown (mem_Ici.mpr le_rfl) (mem_Ici.mpr hxx) hxx
  simp only at u1 u2
  -- `3/a ≤ ε/4`
  have h3a : 3 / a ≤ ε / 4 := by
    have h1 : 12 / ε ≤ a := by
      have h2 := Real.log_le_log (Real.exp_pos _) b8
      rw [Real.log_exp] at h2
      linarith
    rw [div_le_iff₀ ha0]
    rw [div_le_iff₀ hε] at h1
    linarith
  have h3a0 : 0 ≤ 3 / a := by positivity
  have hi1 : 3 / a * x₁⁻¹ ≤ 3 / a := by
    have : x₁⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx₁1
    exact mul_le_of_le_one_right h3a0 this
  have hi1' : 0 ≤ 3 / a * x₁⁻¹ := by positivity
  have hi2 : 0 ≤ 3 / a * x⁻¹ := by positivity
  have hmin := min_le_left (ε / 16) (1 / 16 : ℝ)
  have hl := abs_le.mp hlog2q
  rw [hw₁] at u1 u2
  rw [← hP, abs_le]
  constructor <;> linarith [hlogx₁.1, hlogx₁.2, hl.1, hl.2]

end ThermoBlowup.Terminal
