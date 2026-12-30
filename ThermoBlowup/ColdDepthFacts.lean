/-
# The reference estimates of Theorem `coldtrajv5:depth` for the constructed family

On the moving cold interval `0 ≤ x ≤ ζ`, `ζ = 1 − (K_c log P_b + c₀)/P_b` (`coldZeta`), the proof
of Theorem `coldtrajv5:depth` uses estimates of the *reference* profile only ("These are
reference estimates; no bound on the evolving `v` has been used to obtain them"). This file
proves them for the constructed family, for every fixed cut `K_c ≥ 7` and all large `β`,
uniformly in `ν ∈ [1/2, 1]` (`ColdFacts`, `cold_facts`):

* scales: `β ≤ P_b ≤ 2βa`, `e^{a/2} ≤ P_b`, `log P_b ≤ a`, `log β ≤ a ≤ 3 log β`;
* the endpoint: `1/2 ≤ ζ < 1`, and the edge depth `K_c log P_b + c₀ − 1 ≤ d_a(ζ) ≤ K_c log P_b + c₀`;
* the depth `d = w_f − w₀` (`w_f = max w₀`, `refWmax`): `d ≥ 0`, `d_a − 13 ≤ d ≤ d_a + 10` on
  `[0, 1]` (`|d − d_a| ≤ C`, from `mixedreactv4:coldshape` and `P/P_b → 1`), `d_a(0) ≤ P_b`;
* `e^{w_f} ≤ 2P_b²`, `P_b/2 ≤ P ≤ 2P_b` for the maximum scale `P = (2e^{w_f}/ν)^{1/2}` (`refP`),
  `|w_f − 𝒲| ≤ 5`;
* the fuel `0 < f ≤ 2β` and the thermal flux `|xw₀'| ≤ 2ax²e^{ax²/2}` on the cold interval
  (`r = LEf ≤ 2a` there, so `0 ≤ w₀' ≤ 2axe^{ax²/2}`);
* the parameter derivative `|βẇ₀| ≤ 300P_b` on `[0, 1]`; `0 < μ ≤ 2a√(2a/(πν))e^{−a/(2ν)}`;
  `9/5 ≤ βa' ≤ 11/5`, `|βP_b'| ≤ 3P_b`.
-/
import ThermoBlowup.ColdRawFamily
import ThermoBlowup.ThermalShape
import ThermoBlowup.ParamGlobal
import ThermoBlowup.CriticalChartFamily
import ThermoBlowup.Moments
import ThermoBlowup.ChartStated
import ThermoBlowup.ColdRegionEdge
import ThermoBlowup.ColdRow

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- The cold endpoint `ζ = 1 − (K_c log P_b + c₀)/P_b`, `P_b = P_*(a)`. -/
noncomputable def coldZeta (Kc a : ℝ) : ℝ := 1 - (Kc * log (Pstar a) + innerC0) / Pstar a

/-- `w_f(β) = max_x w₀(β, x)`, the maximum of the reference thermal profile. -/
noncomputable def refWmax (K K' : ℝ → ℝ → ℝ) (ν β : ℝ) : ℝ := sSup (Set.range (refW K K' ν β))

/-- The maximum scale `P(β) = (2e^{w_f}/ν)^{1/2}` of the reference profile. -/
noncomputable def refP (K K' : ℝ → ℝ → ℝ) (ν β : ℝ) : ℝ := √(2 * exp (refWmax K K' ν β) / ν)

lemma refW_eq_abs (ν β x : ℝ) : refW K K' ν β x = asmW K K' β ν (mZero K K' β ν) |x| := rfl

lemma refF_eq_abs (ν β x : ℝ) : refF K K' ν β x = asmF K K' β ν (mZero K K' β ν) |x| := rfl

lemma refWmax_eq {ν β ξm : ℝ} (hξm : 0 ≤ ξm)
    (hmax : ∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤ asmW K K' β ν (mZero K K' β ν) ξm) :
    refWmax K K' ν β = asmW K K' β ν (mZero K K' β ν) ξm := by
  unfold refWmax
  apply IsGreatest.csSup_eq
  refine ⟨⟨ξm, ?_⟩, ?_⟩
  · rw [refW_eq_abs, abs_of_nonneg hξm]
  · rintro _ ⟨x, rfl⟩
    rw [refW_eq_abs]
    exact hmax _ (abs_nonneg x)

/-! ### Elementary lemmas -/

lemma exp_nat_ge (n : ℕ) : (2.7 : ℝ) ^ n ≤ exp n := by
  have h := Real.exp_one_gt_d9
  rw [show (n : ℝ) = n * 1 by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith) n

/-- `log x + 7 ≤ x` for `x ≥ 10⁶` (indeed `log x ≤ x/16 + 2`). -/
lemma log_le_sixteenth {x : ℝ} (hx : 16 ≤ x) : log x ≤ x / 16 + 2 := by
  have hx0 : 0 < x := by linarith
  have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < x / 16)
  have h2 : log (x / 16) = log x - log 16 := Real.log_div hx0.ne' (by norm_num)
  have h3 : log (16 : ℝ) = 4 * log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have h4 := Real.log_two_lt_d9
  linarith

/-- **The thermal flux on a cold interval**: if `w'' = axw' − r + 2a` on `[0, X]` with `w'(0) = 0`
and `0 ≤ r ≤ 2a`, then `0 ≤ w' ≤ 2axe^{ax²/2}` there. -/
lemma thermal_flux_bounds {a X : ℝ} (ha : 0 ≤ a) {w' r : ℝ → ℝ} (h0 : w' 0 = 0)
    (hd : ∀ ξ ∈ Icc 0 X, HasDerivAt w' (a * ξ * w' ξ - r ξ + 2 * a) ξ)
    (hr : ∀ ξ ∈ Icc 0 X, 0 ≤ r ξ ∧ r ξ ≤ 2 * a) :
    ∀ x ∈ Icc 0 X, 0 ≤ w' x ∧ w' x ≤ 2 * a * x * exp (a * x ^ 2 / 2) := by
  intro x hx
  have hg : ∀ ξ ∈ Icc 0 x, HasDerivAt (fun t => gw a t * w' t) (gw a ξ * (2 * a - r ξ)) ξ := by
    intro ξ hξ
    have hξX : ξ ∈ Icc 0 X := ⟨hξ.1, hξ.2.trans hx.2⟩
    have h := (hasDerivAt_gw_x a ξ).mul (hd ξ hξX)
    refine h.congr_deriv ?_
    ring
  have h1 := sub_le_sub_of_hasDerivAt_le (φ := fun _ => (0 : ℝ)) (φ' := fun _ => 0)
    (ψ := fun t => gw a t * w' t) (ψ' := fun ξ => gw a ξ * (2 * a - r ξ)) hx.1
    (fun t _ => hasDerivAt_const t 0) hg
    (fun t ht => mul_nonneg (gw_pos a t).le (by linarith [(hr t ⟨ht.1, ht.2.trans hx.2⟩).2]))
  have h2 := sub_le_sub_of_hasDerivAt_le (φ := fun t => gw a t * w' t)
    (φ' := fun ξ => gw a ξ * (2 * a - r ξ)) (ψ := fun t => 2 * a * t) (ψ' := fun _ => 2 * a) hx.1 hg
    (fun t _ => by simpa using (hasDerivAt_id t).const_mul (2 * a))
    (fun t ht => by
      have hr' := hr t ⟨ht.1, ht.2.trans hx.2⟩
      have hg1 := gw_le_one' ha t
      have hg0 := gw_pos a t
      nlinarith)
  simp only [h0, mul_zero, sub_zero] at h1 h2
  have hgx := gw_pos a x
  have he : exp (a * x ^ 2 / 2) * gw a x = 1 := by
    unfold gw
    rw [← exp_add, show a * x ^ 2 / 2 + -(a * x ^ 2) / 2 = 0 by ring, exp_zero]
  constructor
  · by_contra hneg
    have hneg' : w' x < 0 := lt_of_not_ge hneg
    nlinarith
  · have e : w' x = exp (a * x ^ 2 / 2) * (gw a x * w' x) := by rw [← mul_assoc, he, one_mul]
    rw [e]
    calc exp (a * x ^ 2 / 2) * (gw a x * w' x) ≤ exp (a * x ^ 2 / 2) * (2 * a * x) :=
          mul_le_mul_of_nonneg_left h2 (exp_pos _).le
      _ = 2 * a * x * exp (a * x ^ 2 / 2) := by ring

/-- The depth `d = w_f − w` against the cold shape: `d_a − 13 ≤ d ≤ d_a + 10`. -/
lemma cold_depth_shape {ν P Pb wf w da : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (hPb : 0 < Pb)
    (hP1 : Pb / 2 ≤ P) (hP2 : P ≤ 3 / 2 * Pb) (hwf : exp wf = ν * P ^ 2 / 2)
    (hlo : Pb ^ 2 * exp (-da) / 10 ^ 4 ≤ exp w) (hhi : exp w ≤ 10 ^ 4 * Pb ^ 2 * exp (-da)) :
    da - 13 ≤ wf - w ∧ wf - w ≤ da + 10 := by
  obtain ⟨hν1, hν2⟩ := hν
  have hP0 : 0 < P := by linarith
  have hda : exp da * exp (-da) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have hPP1 : Pb ^ 2 / 4 ≤ P ^ 2 := by nlinarith
  have hPP2 : P ^ 2 ≤ 9 / 4 * Pb ^ 2 := by nlinarith
  have h13 : (160000 : ℝ) ≤ exp 13 := by
    have := exp_nat_ge 13
    norm_num at this
    linarith
  have h10 : (11250 : ℝ) ≤ exp 10 := by
    have := exp_nat_ge 10
    norm_num at this
    linarith
  have hPb2 : 0 < Pb ^ 2 := by positivity
  constructor
  · -- `exp w ≤ exp (wf − da + 13)`
    have key : exp w ≤ exp (wf - da + 13) := by
      rw [show wf - da + 13 = wf + -da + 13 by ring, exp_add, exp_add, hwf]
      have h1 : Pb ^ 2 / 16 ≤ ν * P ^ 2 / 2 := by nlinarith
      have he := exp_pos (-da)
      have h2 : Pb ^ 2 / 16 * exp (-da) * 160000 ≤ ν * P ^ 2 / 2 * exp (-da) * exp 13 := by
        have a1 : Pb ^ 2 / 16 * exp (-da) ≤ ν * P ^ 2 / 2 * exp (-da) :=
          mul_le_mul_of_nonneg_right h1 he.le
        have a2 : 0 ≤ Pb ^ 2 / 16 * exp (-da) := by positivity
        calc Pb ^ 2 / 16 * exp (-da) * 160000 ≤ Pb ^ 2 / 16 * exp (-da) * exp 13 :=
              mul_le_mul_of_nonneg_left h13 a2
          _ ≤ ν * P ^ 2 / 2 * exp (-da) * exp 13 := mul_le_mul_of_nonneg_right a1 (exp_pos _).le
      nlinarith
    have := exp_le_exp.mp key
    linarith
  · have key : exp wf ≤ exp (da + 10 + w) := by
      rw [exp_add, exp_add, hwf]
      have h1 : ν * P ^ 2 / 2 ≤ 9 / 8 * Pb ^ 2 := by nlinarith
      have h2 : Pb ^ 2 / 10 ^ 4 ≤ exp da * exp w := by
        have := mul_le_mul_of_nonneg_left hlo (exp_pos da).le
        have e : exp da * (Pb ^ 2 * exp (-da) / 10 ^ 4) = Pb ^ 2 / 10 ^ 4 * (exp da * exp (-da)) := by
          ring
        rw [e, hda, mul_one] at this
        exact this
      have h3 : Pb ^ 2 / 10 ^ 4 * 11250 ≤ exp da * exp w * exp 10 := by
        have a2 : 0 ≤ Pb ^ 2 / 10 ^ 4 := by positivity
        calc Pb ^ 2 / 10 ^ 4 * 11250 ≤ Pb ^ 2 / 10 ^ 4 * exp 10 :=
              mul_le_mul_of_nonneg_left h10 a2
          _ ≤ exp da * exp w * exp 10 := mul_le_mul_of_nonneg_right h2 (exp_pos _).le
      nlinarith
    have := exp_le_exp.mp key
    linarith

/-- `|w_f − 𝒲| ≤ 5` from the scales. -/
lemma wmax_calW {ν β a P Pb wf : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (hlog : 10 ^ 6 ≤ log β)
    (hβ1 : 1 < β) (hP1 : Pb / 2 ≤ P) (hP2 : P ≤ 3 / 2 * Pb) (hPβ : |Pb - β * a| ≤ 4 * β)
    (ha1 : log β ≤ a) (ha2 : a ≤ 3 * log β) (hwf : exp wf = ν * P ^ 2 / 2) :
    |wf - calW β| ≤ 5 := by
  obtain ⟨hν1, hν2⟩ := hν
  obtain ⟨hPβ1, hPβ2⟩ := abs_le.mp hPβ
  have hβ0 : 0 < β := by linarith
  have hL0 : 0 < log β := by linarith
  have hcal := exp_calW hβ1
  have hPb1 : β * (log β / 2) ≤ Pb := by nlinarith
  have hPb2 : Pb ≤ β * (4 * log β) := by nlinarith
  have hPb0 : 0 < Pb := lt_of_lt_of_le (by positivity) hPb1
  have hP0 : 0 < P := by linarith
  have h5 : (64 : ℝ) ≤ exp 5 := by
    have := exp_nat_ge 5
    norm_num at this
    linarith
  have hB : 0 < β ^ 2 * log β ^ 2 := by positivity
  rw [abs_le]
  constructor
  · -- `exp (calW) ≤ exp (wf + 5)`
    have key : exp (calW β) ≤ exp (wf + 5) := by
      rw [hcal, exp_add, hwf]
      have h1 : β * (log β / 4) ≤ P := by nlinarith
      have h2 : (β * (log β / 4)) ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      have h3 : β ^ 2 * log β ^ 2 / 64 ≤ ν * P ^ 2 / 2 := by nlinarith
      nlinarith
    have := exp_le_exp.mp key
    linarith
  · have key : exp wf ≤ exp (calW β + 5) := by
      rw [exp_add, hcal, hwf]
      have h1 : P ≤ β * (6 * log β) := by nlinarith
      have h2 : P ^ 2 ≤ (β * (6 * log β)) ^ 2 := pow_le_pow_left₀ hP0.le h1 2
      have h3 : ν * P ^ 2 / 2 ≤ 18 * (β ^ 2 * log β ^ 2) := by nlinarith
      nlinarith
    have := exp_le_exp.mp key
    linarith

/-! ### Facts at one assembled profile -/

namespace AsmFacts

variable {β ν : ℝ} {y : V5}

/-- The scales: `1 < β ≤ P_b ≤ 2βa`, `e^{a/2} ≤ P_b`, `log P_b ≤ a`, `log β ≤ a ≤ 3 log β`. -/
lemma cold_scales (F : AsmFacts K K' β ν y) :
    1 < β ∧ β ≤ Pstar y.2.2.2.1 ∧ Pstar y.2.2.2.1 ≤ 2 * β * y.2.2.2.1 ∧
      exp (y.2.2.2.1 / 2) ≤ Pstar y.2.2.2.1 ∧ log (Pstar y.2.2.2.1) ≤ y.2.2.2.1 ∧
      y.2.2.2.1 ≤ 3 * log β ∧ log β ≤ y.2.2.2.1 := by
  have ha := F.ha
  have hβ0 := F.hβ
  have hlog := F.hlog
  obtain ⟨hP1, hP2⟩ := abs_le.mp F.hPβ
  obtain ⟨ha1, ha2⟩ := abs_le.mp F.haβ
  have ha1' : (1 : ℝ) ≤ y.2.2.2.1 := by linarith
  have hβ1 : 1 < β := by
    by_contra h
    have := Real.log_nonpos hβ0.le (not_lt.mp h)
    linarith
  have hll := log_le_sixteenth (x := log β) (by linarith)
  refine ⟨hβ1, by nlinarith, by nlinarith, ?_, ?_, ?_, by linarith⟩
  · obtain ⟨h1, -⟩ := Pstar_bounds ha1'
    have hs : 1 ≤ √y.2.2.2.1 := by
      rw [show (1 : ℝ) = √1 from sqrt_one.symm]; exact sqrt_le_sqrt ha1'
    have := exp_pos (y.2.2.2.1 / 2)
    nlinarith
  · obtain ⟨-, h2⟩ := log_Pstar ha1'
    have h3 := log_le_sixteenth (x := y.2.2.2.1) (by linarith)
    have h4 : log (4 : ℝ) = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have h5 := Real.log_two_lt_d9
    linarith
  · have := F.a_le_half_Z
    unfold cutZ at this
    linarith

/-- The endpoint `ζ` and its edge depth. -/
lemma cold_zeta_facts (F : AsmFacts K K' β ν y) {Kc : ℝ} (hKc : 7 ≤ Kc)
    (hbig : 384 * (Kc + 1) ^ 2 ≤ y.2.2.2.1) :
    1 / 2 ≤ coldZeta Kc y.2.2.2.1 ∧ coldZeta Kc y.2.2.2.1 < 1 ∧
      coldZeta Kc y.2.2.2.1 ≤ aEll β y ∧
      Kc * log (Pstar y.2.2.2.1) + innerC0 - 1 ≤ depth y.2.2.2.1 1 (coldZeta Kc y.2.2.2.1) ∧
      depth y.2.2.2.1 1 (coldZeta Kc y.2.2.2.1) ≤ Kc * log (Pstar y.2.2.2.1) + innerC0 := by
  obtain ⟨hβ1, hPβ, -, -, hlogP, -, -⟩ := F.cold_scales
  have ha := F.ha
  have ha0 : 0 < y.2.2.2.1 := by linarith
  have ha1 : (1 : ℝ) ≤ y.2.2.2.1 := by linarith
  have hPb := F.Pb_pos
  have hP8 := F.hPb
  have hc := innerC0_bounds
  have hβ0 := F.hβ
  have hlogβ := F.hlog
  have hlogPβ : log β ≤ log (Pstar y.2.2.2.1) := Real.log_le_log hβ0 hPβ
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = Kc * log (Pstar y.2.2.2.1) + innerC0 := ⟨_, rfl⟩
  have hY1 : 1 ≤ Y := by rw [hY]; nlinarith
  have hYa : Y ≤ (Kc + 1) * y.2.2.2.1 := by rw [hY]; nlinarith
  have hYsq : Y ^ 2 ≤ ((Kc + 1) * y.2.2.2.1) ^ 2 := pow_le_pow_left₀ (by linarith) hYa 2
  have hp4 := Pstar_ge_pow4 ha1
  have haY : y.2.2.2.1 * Y ^ 2 ≤ Pstar y.2.2.2.1 := by
    have h1 : 384 * (Kc + 1) ^ 2 * y.2.2.2.1 ^ 3 ≤ y.2.2.2.1 * y.2.2.2.1 ^ 3 :=
      mul_le_mul_of_nonneg_right hbig (by positivity)
    have h2 : y.2.2.2.1 * Y ^ 2 ≤ y.2.2.2.1 * ((Kc + 1) * y.2.2.2.1) ^ 2 :=
      mul_le_mul_of_nonneg_left hYsq ha0.le
    nlinarith
  have hζ : coldZeta Kc y.2.2.2.1 = 1 - Y / Pstar y.2.2.2.1 := by rw [hY]; rfl
  have hYP : Pstar y.2.2.2.1 * (1 - coldZeta Kc y.2.2.2.1) = Y := by
    rw [hζ]; field_simp; ring
  have h2Y : 2 * Y ≤ Pstar y.2.2.2.1 := by nlinarith
  have hζ1 : coldZeta Kc y.2.2.2.1 < 1 := by
    rw [hζ]
    have : 0 < Y / Pstar y.2.2.2.1 := div_pos (by linarith) hPb
    linarith
  have hζ0 : 1 / 2 ≤ coldZeta Kc y.2.2.2.1 := by
    rw [hζ]
    have : Y / Pstar y.2.2.2.1 ≤ 1 / 2 := by
      rw [div_le_iff₀ hPb]; linarith
    linarith
  have hW1 : Wd y.2.2.2.1 1 = Pstar y.2.2.2.1 := Wd_one ha0
  refine ⟨hζ0, hζ1, ?_, ?_, ?_⟩
  · -- `ζ ≤ ℓ`
    have hℓ := F.hηℓ
    have hcut : cutZ β = 6 * log β := rfl
    have h1 : Pstar y.2.2.2.1 * (coldZeta Kc y.2.2.2.1 - 1) ≤
        Pstar y.2.2.2.1 * (aEll β y - 1) := by
      have e1 : Pstar y.2.2.2.1 * (coldZeta Kc y.2.2.2.1 - 1) = -Y := by linarith
      rw [e1, hY]
      have : 6 * log β ≤ Kc * log (Pstar y.2.2.2.1) := by nlinarith
      linarith
    have := le_of_mul_le_mul_left h1 hPb
    linarith
  · have h := depth_one_ge ha0.le (by linarith : (0 : ℝ) ≤ coldZeta Kc y.2.2.2.1) hζ1.le
    rw [hW1, hYP] at h
    have hX : (Pstar y.2.2.2.1 + 2) * y.2.2.2.1 * (1 - coldZeta Kc y.2.2.2.1) ^ 2 ≤ 2 := by
      have e : Pstar y.2.2.2.1 ^ 2 * ((Pstar y.2.2.2.1 + 2) * y.2.2.2.1 *
          (1 - coldZeta Kc y.2.2.2.1) ^ 2) =
          (Pstar y.2.2.2.1 + 2) * (y.2.2.2.1 * (Pstar y.2.2.2.1 *
            (1 - coldZeta Kc y.2.2.2.1)) ^ 2) := by ring
      rw [hYP] at e
      have h5 : (Pstar y.2.2.2.1 + 2) * (y.2.2.2.1 * Y ^ 2) ≤
          (2 * Pstar y.2.2.2.1) * Pstar y.2.2.2.1 :=
        mul_le_mul (by linarith) haY (by positivity) (by positivity)
      by_contra hcon
      have hcon' := lt_of_not_ge hcon
      have h6 := mul_lt_mul_of_pos_left hcon' (by positivity : (0 : ℝ) < Pstar y.2.2.2.1 ^ 2)
      nlinarith
    rw [← hY]
    linarith
  · have h := depth_le_of_le_one ha0.le (by linarith : (0 : ℝ) ≤ coldZeta Kc y.2.2.2.1) hζ1.le
      le_rfl
    rw [hW1, hYP] at h
    rw [← hY]
    exact h

end AsmFacts

/-- Monotonicity of the cold depth: `d_a(ζ) ≤ d_a(x)` for `0 ≤ x ≤ ζ`. -/
lemma depth_one_anti {a x ζ : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hxζ : x ≤ ζ) :
    depth a 1 ζ ≤ depth a 1 x := by
  have h := depth_nonneg ha (ℓ := ζ) (ξ := x) ⟨hx, hxζ⟩
  unfold depth at h ⊢
  linarith

/-! ### The collected facts -/

/-- The reference estimates on the cold interval at parameter `β` (cut `K_c`). -/
structure ColdFacts (K K' : ℝ → ℝ → ℝ) (ν Kc β : ℝ) : Prop where
  hβ : 1 < β
  hlogβ : 10 ^ 6 ≤ log β
  ha : 50000 ≤ famA K K' ν β
  haβ : |famA K K' ν β - 2 * log β| ≤ log (log β) + 7
  hPb : 10 ^ 8 ≤ Pstar (famA K K' ν β)
  hPβ : β ≤ Pstar (famA K K' ν β)
  hPβa : Pstar (famA K K' ν β) ≤ 2 * β * famA K K' ν β
  hexpP : exp (famA K K' ν β / 2) ≤ Pstar (famA K K' ν β)
  hlogP : log (Pstar (famA K K' ν β)) ≤ famA K K' ν β
  halog : famA K K' ν β ≤ 3 * log β
  hloga : log β ≤ famA K K' ν β
  hζ0 : 1 / 2 ≤ coldZeta Kc (famA K K' ν β)
  hζ1 : coldZeta Kc (famA K K' ν β) < 1
  hedge : Kc * log (Pstar (famA K K' ν β)) + innerC0 - 1 ≤
      depth (famA K K' ν β) 1 (coldZeta Kc (famA K K' ν β)) ∧
    depth (famA K K' ν β) 1 (coldZeta Kc (famA K K' ν β)) ≤
      Kc * log (Pstar (famA K K' ν β)) + innerC0
  hdepth0 : ∀ x ∈ Icc (0 : ℝ) 1, depth (famA K K' ν β) 1 x ≤ Pstar (famA K K' ν β)
  hshape : ∀ x, |x| ≤ 1 →
    depth (famA K K' ν β) 1 |x| - 13 ≤ refWmax K K' ν β - refW K K' ν β x ∧
      refWmax K K' ν β - refW K K' ν β x ≤ depth (famA K K' ν β) 1 |x| + 10
  hd0 : ∀ x, 0 ≤ refWmax K K' ν β - refW K K' ν β x
  hEmax : exp (refWmax K K' ν β) ≤ 2 * Pstar (famA K K' ν β) ^ 2
  hP : Pstar (famA K K' ν β) / 2 ≤ refP K K' ν β ∧ refP K K' ν β ≤ 2 * Pstar (famA K K' ν β)
  hW : |refWmax K K' ν β - calW β| ≤ 5
  hf : ∀ x, |x| ≤ coldZeta Kc (famA K K' ν β) →
    0 < refF K K' ν β x ∧ refF K K' ν β x ≤ 2 * β
  hw' : ∀ x, |x| ≤ coldZeta Kc (famA K K' ν β) →
    |x * refW' K K' ν β x| ≤ 2 * famA K K' ν β * x ^ 2 * exp (famA K K' ν β * x ^ 2 / 2)
  hwd : ∀ x, |x| ≤ 1 → ∃ wd : ℝ, HasDerivAt (fun β' => refW K K' ν β' x) wd β ∧
    |β * wd| ≤ 300 * Pstar (famA K K' ν β)
  hmu : 0 < famMu K K' ν β
  hmuP : famMu K K' ν β * Pstar (famA K K' ν β) ≤
    16 * exp 7 * famA K K' ν β ^ 3 * β ^ (1 - 1 / ν)
  hda : ∃ a' : ℝ, HasDerivAt (famA K K' ν) a' β ∧ 9 / 5 ≤ β * a' ∧ β * a' ≤ 11 / 5
  hdP : ∃ P' : ℝ, HasDerivAt (fun b => Pstar (famA K K' ν b)) P' β ∧
    |β * P'| ≤ 3 * Pstar (famA K K' ν β)

/-- `μP_b ≤ 16e⁷a³β^{1−L}` from `μ ≤ 2a√(2a/(πν))e^{−a/(2ν)}`, `P_b ≤ 4√a e^{a/2}` and
`a ≥ 2 log β − log log β − 7`. -/
lemma mu_scale_bound {ν β a μ Pb : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (hβ : 1 < β)
    (hlog : 10 ^ 6 ≤ log β) (ha : 50000 ≤ a) (haβ : |a - 2 * log β| ≤ log (log β) + 7)
    (hloga : log β ≤ a)
    (hμ : |μ - a * √(2 * a / (π * ν)) * exp (-(a / (2 * ν)))| ≤
      5 / a * (a * √(2 * a / (π * ν)) * exp (-(a / (2 * ν)))))
    (hPb0 : 0 ≤ Pb) (hPb : Pb ≤ 4 * √a * exp (a / 2)) :
    μ * Pb ≤ 16 * exp 7 * a ^ 3 * β ^ (1 - 1 / ν) := by
  obtain ⟨hν1, hν2⟩ := hν
  have hν0 : 0 < ν := by linarith
  have ha0 : 0 < a := by linarith
  have hβ0 : 0 < β := by linarith
  have hL0 : 0 < log β := by linarith
  set M := a * √(2 * a / (π * ν)) * exp (-(a / (2 * ν))) with hM
  have hM0 : 0 ≤ M := by positivity
  have h5 : 5 / a ≤ 1 := by rw [div_le_one ha0]; linarith
  have hμ2 : μ ≤ 2 * M := by
    have := (abs_le.mp hμ).2
    nlinarith
  have hsq : √(2 * a / (π * ν)) ≤ 2 * √a := by
    have hπ := Real.pi_gt_three
    have h1 : 2 * a / (π * ν) ≤ 4 * a := by
      rw [div_le_iff₀ (by positivity)]
      have hπν : 3 / 2 ≤ π * ν := by nlinarith
      have h2 : a * (3 / 2) ≤ a * (π * ν) := mul_le_mul_of_nonneg_left hπν ha0.le
      nlinarith
    calc √(2 * a / (π * ν)) ≤ √(4 * a) := Real.sqrt_le_sqrt h1
      _ = 2 * √a := by
        rw [show (4 : ℝ) * a = 2 ^ 2 * a by ring, Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by norm_num)]
  have hsa : √a * √a = a := Real.mul_self_sqrt ha0.le
  have hsa0 : 0 ≤ √a := Real.sqrt_nonneg a
  -- the exponential factor
  have hinv1 : 1 ≤ 1 / ν := by rw [le_div_iff₀ hν0]; linarith
  have hinv2 : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith
  have ht0 : 0 ≤ log (log β) := Real.log_nonneg (by linarith)
  have ha1 := (abs_le.mp haβ).1
  have hexp : exp (-(a / (2 * ν))) * exp (a / 2) ≤ β ^ (1 - 1 / ν) * (log β * exp 7) := by
    rw [← exp_add, Real.rpow_def_of_pos hβ0]
    have e2 : log β * exp 7 = exp (log (log β) + 7) := by rw [exp_add, Real.exp_log hL0]
    rw [e2, ← exp_add]
    apply exp_le_exp.mpr
    have e3 : -(a / (2 * ν)) + a / 2 = -((1 / ν - 1) * (a / 2)) := by
      field_simp
      ring
    rw [e3]
    have h1 : (1 / ν - 1) * (log β - (log (log β) + 7) / 2) ≤ (1 / ν - 1) * (a / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : (1 / ν - 1) * ((log (log β) + 7) / 2) ≤ 1 * (log (log β) + 7) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
    nlinarith
  have hrp : 0 ≤ β ^ (1 - 1 / ν) := Real.rpow_nonneg hβ0.le _
  have hea : 0 < exp (a / 2) := exp_pos _
  have hen : 0 < exp (-(a / (2 * ν))) := exp_pos _
  calc μ * Pb ≤ 2 * M * (4 * √a * exp (a / 2)) :=
        mul_le_mul hμ2 hPb hPb0 (by positivity)
    _ = 8 * a * √(2 * a / (π * ν)) * √a * (exp (-(a / (2 * ν))) * exp (a / 2)) := by
        rw [hM]; ring
    _ ≤ 8 * a * (2 * √a) * √a * (β ^ (1 - 1 / ν) * (log β * exp 7)) := by
        have h1 : 8 * a * √(2 * a / (π * ν)) * √a ≤ 8 * a * (2 * √a) * √a :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) hsa0
        exact mul_le_mul h1 hexp (by positivity) (by positivity)
    _ = 16 * exp 7 * (a ^ 2 * log β) * β ^ (1 - 1 / ν) := by
        have : 8 * a * (2 * √a) * √a = 16 * a * (√a * √a) := by ring
        rw [this, hsa]; ring
    _ ≤ 16 * exp 7 * a ^ 3 * β ^ (1 - 1 / ν) := by
        have h1 : a ^ 2 * log β ≤ a ^ 3 := by nlinarith [sq_nonneg a]
        have h2 : 16 * exp 7 * (a ^ 2 * log β) ≤ 16 * exp 7 * a ^ 3 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        exact mul_le_mul_of_nonneg_right h2 hrp

set_option maxHeartbeats 4000000 in
/-- **The reference estimates of Theorem `coldtrajv5:depth` for the constructed family**: for
every cut `K_c ≥ 7` and all sufficiently large `β`, uniformly in `ν ∈ [1/2, 1]`. -/
theorem cold_facts (hF : ColdFamily K K') {Kc : ℝ} (hKc : 7 ≤ Kc) :
    ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ColdFacts K K' ν Kc β := by
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βS, hS⟩ := asm_scale hF
  obtain ⟨βT, hT⟩ := thermal_shapes hF
  obtain ⟨βC, hC⟩ := fixedCut_C1 hF
  obtain ⟨βP, hPf⟩ := param_functions hF
  obtain ⟨βM, hM⟩ := assembled_mu hF
  obtain ⟨βSt, hSt⟩ := steady_profile_family hF
  refine ⟨max (max (max βZ βS) (max βT βC))
    (max (max βP βM) (max βSt (exp (384 * (Kc + 1) ^ 2)))), fun β hβ ν hν => ?_⟩
  have hm1 := le_max_left (max (max βZ βS) (max βT βC))
    (max (max βP βM) (max βSt (exp (384 * (Kc + 1) ^ 2))))
  have hm2 := le_max_right (max (max βZ βS) (max βT βC))
    (max (max βP βM) (max βSt (exp (384 * (Kc + 1) ^ 2))))
  have hβZ : βZ ≤ β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm1) hβ
  have hβS : βS ≤ β := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm1) hβ
  have hβT : βT ≤ β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm1) hβ
  have hβC : βC ≤ β :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm1) hβ
  have hβP : βP ≤ β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm2) hβ
  have hβM : βM ≤ β := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm2) hβ
  have hβSt : βSt ≤ β :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm2) hβ
  have hβK : exp (384 * (Kc + 1) ^ 2) ≤ β :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm2) hβ
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν hν
  obtain ⟨F, ξm, hξm, hmax, hP0, hPr⟩ := hS β hβS ν hν _ hy hy0
  obtain ⟨-, hcold, -⟩ := hT β hβT ν hν
  obtain ⟨a', z', μ', P', hda, ha1, ha2, -, -, -, -, -, hdP, hP'b, -⟩ := hC β hβC ν hν
  have hmu := hM β hβM ν hν _ hy
  have hSP := hSt β hβSt ν hν
  obtain ⟨hβ1, hPβ, hPβa, hexpP, hlogP, halog, hloga⟩ := F.cold_scales
  have hν0 : 0 < ν := by linarith [hν.1]
  have ha := F.ha
  have ha0 : 0 < (mZero K K' β ν).2.2.2.1 := by linarith
  have hPb := F.Pb_pos
  have hP8 := F.hPb
  have hβ0 := F.hβ
  have hc := innerC0_bounds
  have hbig : 384 * (Kc + 1) ^ 2 ≤ (mZero K K' β ν).2.2.2.1 := by
    have h1 : 384 * (Kc + 1) ^ 2 ≤ log β := by
      have := Real.log_le_log (exp_pos _) hβK
      rwa [Real.log_exp] at this
    linarith
  obtain ⟨hζ0, hζ1, hζℓ, hedge1, hedge2⟩ := F.cold_zeta_facts hKc hbig
  have hlogPβ : log β ≤ log (Pstar (mZero K K' β ν).2.2.2.1) := Real.log_le_log hβ0 hPβ
  -- the maximum and the maximum scale
  have hwmax : refWmax K K' ν β = asmW K K' β ν (mZero K K' β ν) ξm := refWmax_eq hξm hmax
  have hrefP : refP K K' ν β = asmP K K' β ν (mZero K K' β ν) ξm := by
    unfold refP asmP; rw [hwmax]
  have hε : 10 ^ 28 * asmEps K K' β ν ≤ 1 / 2 := by
    have h1 := F.hsmall
    have h2 := F.Z_ge
    have h3 := F.hε0
    have h4 : (2 : ℝ) ≤ cutZ β ^ 5 := by
      have h5 : (1 : ℝ) ≤ cutZ β := by linarith
      have h6 : cutZ β ^ 1 ≤ cutZ β ^ 5 := pow_le_pow_right₀ h5 (by norm_num)
      rw [pow_one] at h6
      linarith
    have h7 : 10 ^ 25 * asmEps K K' β ν * 2 ≤ 10 ^ 25 * asmEps K K' β ν * cutZ β ^ 5 :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    linarith
  obtain ⟨hPr1, hPr2⟩ := abs_le.mp (hPr.trans hε)
  have hP1 : Pstar (mZero K K' β ν).2.2.2.1 / 2 ≤ asmP K K' β ν (mZero K K' β ν) ξm := by
    have h : 1 / 2 ≤ asmP K K' β ν (mZero K K' β ν) ξm / Pstar (mZero K K' β ν).2.2.2.1 := by
      linarith
    rw [le_div_iff₀ hPb] at h
    linarith
  have hP2 : asmP K K' β ν (mZero K K' β ν) ξm ≤ 3 / 2 * Pstar (mZero K K' β ν).2.2.2.1 := by
    have h : asmP K K' β ν (mZero K K' β ν) ξm / Pstar (mZero K K' β ν).2.2.2.1 ≤ 3 / 2 := by
      linarith
    rwa [div_le_iff₀ hPb] at h
  have hwf : exp (asmW K K' β ν (mZero K K' β ν) ξm) =
      ν * asmP K K' β ν (mZero K K' β ν) ξm ^ 2 / 2 := by
    unfold asmP
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  -- the fuel on the cold interval
  have hfuel : ∀ ξ ∈ Icc 0 (coldZeta Kc (mZero K K' β ν).2.2.2.1),
      0 < asmF K K' β ν (mZero K K' β ν) ξ ∧ asmF K K' β ν (mZero K K' β ν) ξ ≤ 2 * β := by
    intro ξ hξ
    obtain ⟨hfeq, -, hU0, hU2, -⟩ := F.cold ξ ⟨hξ.1, hξ.2.trans hζℓ⟩
    refine ⟨F.fpos ξ hξ.1, ?_⟩
    rw [hfeq]
    have h1 : β * ν ≤ β := by nlinarith [hν.2]
    have h2 : β * ν * (cPiece K K' β ν (mZero K K' β ν)).1 ξ ≤ β * 2 :=
      mul_le_mul h1 hU2 hU0.le hβ0.le
    linarith
  -- the reaction is at most `2a` on the cold interval
  have hreact : ∀ ξ ∈ Icc 0 (coldZeta Kc (mZero K K' β ν).2.2.2.1),
      0 ≤ 1 / ν * exp (asmW K K' β ν (mZero K K' β ν) ξ) * asmF K K' β ν (mZero K K' β ν) ξ ∧
        1 / ν * exp (asmW K K' β ν (mZero K K' β ν) ξ) * asmF K K' β ν (mZero K K' β ν) ξ ≤
          2 * (mZero K K' β ν).2.2.2.1 := by
    intro ξ hξ
    obtain ⟨hf0, hf2⟩ := hfuel ξ hξ
    have hE := (hcold ξ ⟨hξ.1, hξ.2.trans hζ1.le⟩).2
    have hdep : Kc * log (Pstar (mZero K K' β ν).2.2.2.1) + innerC0 - 1 ≤
        depth (mZero K K' β ν).2.2.2.1 1 ξ := hedge1.trans (depth_one_anti ha0.le hξ.1 hξ.2)
    have hlP0 : 0 ≤ log (Pstar (mZero K K' β ν).2.2.2.1) := by linarith [F.hlog]
    have hexp : exp (-depth (mZero K K' β ν).2.2.2.1 1 ξ) * Pstar (mZero K K' β ν).2.2.2.1 ^ 7 ≤
        21 := by
      have e7 : Pstar (mZero K K' β ν).2.2.2.1 ^ 7 =
          exp (7 * log (Pstar (mZero K K' β ν).2.2.2.1)) := by
        rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hPb]
      rw [e7, ← exp_add]
      have h3 : exp (3 : ℝ) ≤ 21 := by
        have h := Real.exp_one_lt_d9
        have e : exp (3 : ℝ) = exp 1 ^ 3 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [e]
        have : exp 1 ^ 3 ≤ (2.7182818286 : ℝ) ^ 3 := pow_le_pow_left₀ (exp_pos _).le h.le 3
        norm_num at this ⊢
        linarith
      refine (exp_le_exp.mpr ?_).trans h3
      nlinarith
    have hinv : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith [hν.1]
    refine ⟨by positivity, ?_⟩
    have hPb7 : 0 < Pstar (mZero K K' β ν).2.2.2.1 ^ 7 := by positivity
    have h1 : 1 / ν * exp (asmW K K' β ν (mZero K K' β ν) ξ) *
        asmF K K' β ν (mZero K K' β ν) ξ ≤
        2 * (10 ^ 4 * Pstar (mZero K K' β ν).2.2.2.1 ^ 2 *
          exp (-depth (mZero K K' β ν).2.2.2.1 1 ξ)) * (2 * β) :=
      mul_le_mul (mul_le_mul hinv hE (exp_pos _).le (by norm_num)) hf2 hf0.le (by positivity)
    have h2 : 2 * (10 ^ 4 * Pstar (mZero K K' β ν).2.2.2.1 ^ 2 *
        exp (-depth (mZero K K' β ν).2.2.2.1 1 ξ)) * (2 * β) *
          Pstar (mZero K K' β ν).2.2.2.1 ^ 7 ≤
        4 * 10 ^ 4 * Pstar (mZero K K' β ν).2.2.2.1 ^ 3 * 21 := by
      have e : 2 * (10 ^ 4 * Pstar (mZero K K' β ν).2.2.2.1 ^ 2 *
          exp (-depth (mZero K K' β ν).2.2.2.1 1 ξ)) * (2 * β) *
            Pstar (mZero K K' β ν).2.2.2.1 ^ 7 =
          4 * 10 ^ 4 * (Pstar (mZero K K' β ν).2.2.2.1 ^ 2 * β) *
            (exp (-depth (mZero K K' β ν).2.2.2.1 1 ξ) *
              Pstar (mZero K K' β ν).2.2.2.1 ^ 7) := by ring
      rw [e]
      have h3 : Pstar (mZero K K' β ν).2.2.2.1 ^ 2 * β ≤ Pstar (mZero K K' β ν).2.2.2.1 ^ 3 := by
        have : Pstar (mZero K K' β ν).2.2.2.1 ^ 2 * β ≤
            Pstar (mZero K K' β ν).2.2.2.1 ^ 2 * Pstar (mZero K K' β ν).2.2.2.1 :=
          mul_le_mul_of_nonneg_left hPβ (by positivity)
        linarith [pow_succ (Pstar (mZero K K' β ν).2.2.2.1) 2]
      exact mul_le_mul (mul_le_mul_of_nonneg_left h3 (by norm_num)) hexp (by positivity)
        (by positivity)
    have h4 : (4 : ℝ) * 10 ^ 4 * 21 ≤ Pstar (mZero K K' β ν).2.2.2.1 ^ 4 := by
      have : (10 ^ 8 : ℝ) ^ 4 ≤ Pstar (mZero K K' β ν).2.2.2.1 ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hP8 4
      norm_num at this ⊢
      linarith
    have h5 : 1 / ν * exp (asmW K K' β ν (mZero K K' β ν) ξ) *
        asmF K K' β ν (mZero K K' β ν) ξ * Pstar (mZero K K' β ν).2.2.2.1 ^ 7 ≤
        1 * Pstar (mZero K K' β ν).2.2.2.1 ^ 7 := by
      have h6 := mul_le_mul_of_nonneg_right h1 hPb7.le
      have h7 : 4 * 10 ^ 4 * Pstar (mZero K K' β ν).2.2.2.1 ^ 3 * 21 ≤
          Pstar (mZero K K' β ν).2.2.2.1 ^ 4 * Pstar (mZero K K' β ν).2.2.2.1 ^ 3 := by
        have := mul_le_mul_of_nonneg_right h4
          (by positivity : (0 : ℝ) ≤ Pstar (mZero K K' β ν).2.2.2.1 ^ 3)
        linarith
      have e : Pstar (mZero K K' β ν).2.2.2.1 ^ 4 * Pstar (mZero K K' β ν).2.2.2.1 ^ 3 =
          Pstar (mZero K K' β ν).2.2.2.1 ^ 7 := by ring
      linarith
    have h8 := le_of_mul_le_mul_right h5 hPb7
    linarith
  -- the thermal flux
  have hflux := thermal_flux_bounds (a := (mZero K K' β ν).2.2.2.1)
    (X := coldZeta Kc (mZero K K' β ν).2.2.2.1) ha0.le
    (w' := asmW' K K' β ν (mZero K K' β ν))
    (r := fun ξ => 1 / ν * exp (asmW K K' β ν (mZero K K' β ν) ξ) *
      asmF K K' β ν (mZero K K' β ν) ξ)
    hSP.nw (fun ξ hξ => (F.ode ξ hξ.1).2.2.2) hreact
  exact
    { hβ := hβ1
      hlogβ := F.hlog
      ha := ha
      haβ := F.haβ
      hPb := hP8
      hPβ := hPβ
      hPβa := hPβa
      hexpP := hexpP
      hlogP := hlogP
      halog := halog
      hloga := hloga
      hζ0 := hζ0
      hζ1 := hζ1
      hedge := ⟨hedge1, hedge2⟩
      hdepth0 := fun x hx => by
        have h := depth_le_of_le_one ha0.le hx.1 hx.2 le_rfl
        rw [Wd_one ha0] at h
        show depth (mZero K K' β ν).2.2.2.1 1 x ≤ Pstar (mZero K K' β ν).2.2.2.1
        nlinarith [hx.1]
      hshape := fun x hx => by
        obtain ⟨hlo, hhi⟩ := hcold |x| ⟨abs_nonneg x, hx⟩
        have := cold_depth_shape hν hPb hP1 hP2 hwf hlo hhi
        rw [hwmax, refW_eq_abs]
        exact this
      hd0 := fun x => by
        rw [hwmax, refW_eq_abs]
        linarith [hmax |x| (abs_nonneg x)]
      hEmax := by
        rw [hwmax, hwf]
        have h1 : asmP K K' β ν (mZero K K' β ν) ξm ^ 2 ≤
            (3 / 2 * Pstar (mZero K K' β ν).2.2.2.1) ^ 2 := pow_le_pow_left₀ hP0.le hP2 2
        show ν * asmP K K' β ν (mZero K K' β ν) ξm ^ 2 / 2 ≤
          2 * Pstar (mZero K K' β ν).2.2.2.1 ^ 2
        nlinarith [hν.2, sq_nonneg (asmP K K' β ν (mZero K K' β ν) ξm)]
      hP := by
        rw [hrefP]
        exact ⟨hP1, by show _ ≤ 2 * Pstar (mZero K K' β ν).2.2.2.1; linarith⟩
      hW := by
        rw [hwmax]
        exact wmax_calW hν F.hlog hβ1 hP1 hP2 F.hPβ hloga halog hwf
      hf := fun x hx => by
        rw [refF_eq_abs]
        exact hfuel |x| ⟨abs_nonneg x, hx⟩
      hw' := fun x hx => by
        obtain ⟨hw0, hw1⟩ := hflux |x| ⟨abs_nonneg x, hx⟩
        show |x * oddExt (asmW' K K' β ν (mZero K K' β ν)) x| ≤
          2 * (mZero K K' β ν).2.2.2.1 * x ^ 2 * exp ((mZero K K' β ν).2.2.2.1 * x ^ 2 / 2)
        rw [mul_oddExt, abs_of_nonneg (mul_nonneg (abs_nonneg x) hw0)]
        have h1 := mul_le_mul_of_nonneg_left hw1 (abs_nonneg x)
        rw [sq_abs] at h1
        have e : |x| * (2 * (mZero K K' β ν).2.2.2.1 * |x| *
            exp ((mZero K K' β ν).2.2.2.1 * x ^ 2 / 2)) =
            2 * (mZero K K' β ν).2.2.2.1 * (|x| * |x|) *
              exp ((mZero K K' β ν).2.2.2.1 * x ^ 2 / 2) := by ring
        rw [e, abs_mul_abs_self, ← sq] at h1
        exact h1
      hwd := fun x hx => by
        obtain ⟨wd, fd, rd, hwdd, -, -, hwb, -, -⟩ := hPf β hβP ν hν |x| (abs_nonneg x)
        refine ⟨wd, hwdd, ?_⟩
        have hmx : max 0 (-(innerC0 + Pstar (mZero K K' β ν).2.2.2.1 * (|x| - 1))) ≤
            5 / 4 + Pstar (mZero K K' β ν).2.2.2.1 := by
          refine max_le (by linarith) ?_
          nlinarith [abs_nonneg x]
        show |β * wd| ≤ 300 * Pstar (mZero K K' β ν).2.2.2.1
        nlinarith
      hmu := F.hμ.1
      hmuP := mu_scale_bound hν hβ1 F.hlog ha F.haβ hloga hmu hPb.le
        (Pstar_bounds (by linarith : (1 : ℝ) ≤ (mZero K K' β ν).2.2.2.1)).2
      hda := ⟨a', hda, ha1, ha2⟩
      hdP := ⟨P', hdP, hP'b⟩ }

end ThermoBlowup
