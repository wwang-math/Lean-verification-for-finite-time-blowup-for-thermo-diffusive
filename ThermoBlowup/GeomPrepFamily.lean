/-
# Theorem `geomprepv4:theorem` for the constructed family

The prepared norms of the geometric columns `DF_a`, `DG` and `Ḟ_a` (`D = -x∂_x`,
`F_a = (-xf', -xw' - 2)`, `G = Ṡ + (ȧ/2a)F_a`, `Ḟ_a = DG - (ȧ/2a)DF_a`), divided by `P²`, are
bounded by a fixed polynomial `N(a)`, with the concrete prepared norm `prepNorm` of
`PreparedFamily.lean`, for `H ≥ 0`, `J ≥ 3` and a hot cut `K ≥ 20(H + 3) + 6`.

* the reaction is `≤ 100P²` everywhere (`AsmFacts.react_sup`: cold, middle and hot regions);
* `sup_{[0,3]}|DF_a| ≤ 6000aP²` from the profile equations, `|xf'|, |xw' + 2| ≤ 30P(1 + x)`
  (`Fa_family`) and the reaction bound; past the hot cut `|(DF_a)_u| ≤ 28aP^{2-B}(1 + x)³`;
* the hot suppression of `xβ∂_βf'` (`|·| ≤ 2·10⁶P^{3-B}(1 + x)³`) from the backward flux
  formula (`flux_param_deriv_tail`), the hot suppression of `f`, `ḟ`, the parameter bounds of `r`
  and the cubic weighted Mills estimate `∫_x^∞m(1 + t)³ ≤ 2m(x)(1 + x)³/(Ax)` (`mills_cubic`);
* the Gaussian norms (`DFa_family`, `H7_family`) and `sup_{[0,3]}|Ḟ_a| ≤ Ca⁷P` (`H7_family`).
-/
import ThermoBlowup.HotFuelFamily
import ThermoBlowup.PreparedFamily
import ThermoBlowup.FaDot

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- A Gaussian beats a polynomial: `e^{-At²/2}(1 + t)ⁿ → 0`. -/
lemma gw_poly_tendsto_zero {A : ℝ} (hA : 0 < A) (n : ℕ) :
    Tendsto (fun t => gw A t * (1 + t) ^ n) atTop (𝓝 0) := by
  have hc : 0 < A / 2 := by positivity
  have h1 : Tendsto (fun t => (A / 2 * t) ^ n * exp (-(A / 2 * t))) atTop (𝓝 0) :=
    (tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp (tendsto_id.const_mul_atTop hc)
  have h2 : Tendsto (fun t => 2 ^ n * (2 / A) ^ n * ((A / 2 * t) ^ n * exp (-(A / 2 * t))))
      atTop (𝓝 0) := by
    simpa using h1.const_mul (2 ^ n * (2 / A) ^ n)
  refine squeeze_zero' ?_ ?_ h2
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact mul_nonneg (gw_pos A t).le (pow_nonneg (by linarith) n)
  · filter_upwards [eventually_ge_atTop 1] with t ht
    have ht0 : 0 < t := by linarith
    have hg : gw A t ≤ exp (-(A / 2 * t)) := by
      unfold gw; apply exp_le_exp.mpr
      have : t ≤ t ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left this hA.le
      linarith
    have hp : (1 + t) ^ n ≤ 2 ^ n * t ^ n := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) n
    have e : 2 ^ n * (2 / A) ^ n * ((A / 2 * t) ^ n * exp (-(A / 2 * t))) =
        2 ^ n * t ^ n * exp (-(A / 2 * t)) := by
      rw [mul_pow]
      have : (2 / A) ^ n * (A / 2) ^ n = 1 := by
        rw [← mul_pow]; field_simp; simp
      calc 2 ^ n * (2 / A) ^ n * ((A / 2) ^ n * t ^ n * exp (-(A / 2 * t)))
          = 2 ^ n * ((2 / A) ^ n * (A / 2) ^ n) * t ^ n * exp (-(A / 2 * t)) := by ring
        _ = 2 ^ n * t ^ n * exp (-(A / 2 * t)) := by rw [this]; ring
    rw [e]
    calc gw A t * (1 + t) ^ n ≤ exp (-(A / 2 * t)) * (2 ^ n * t ^ n) :=
          mul_le_mul hg hp (pow_nonneg (by linarith) n) (exp_pos _).le
      _ = 2 ^ n * t ^ n * exp (-(A / 2 * t)) := by ring

/-- **The cubic weighted Mills estimate**: for `Ax ≥ 6`,
`∫_x^∞ e^{-At²/2}(1 + t)³ ≤ 2e^{-Ax²/2}(1 + x)³/(Ax)`. -/
lemma mills_cubic {A x : ℝ} (hA : 0 < A) (hx : 0 < x) (hAx : 6 ≤ A * x) :
    IntegrableOn (fun t => gw A t * (1 + t) ^ 3) (Ioi x) ∧
    ∫ t in Ioi x, gw A t * (1 + t) ^ 3 ≤ 2 * (gw A x * (1 + x) ^ 3) / (A * x) := by
  have hpI : IntegrableOn (fun t => gw A t * (1 + t) ^ 3) (Ioi x) := by
    have h := integrableOn_poly_gw' (r := 3) (b := A) (by norm_num) hA
    have h' : IntegrableOn (fun t : ℝ => (1 + t) ^ (3 : ℝ) * gw A t) (Ioi x) :=
      h.mono_set (Ioi_subset_Ioi hx.le)
    refine h'.congr_fun (fun t _ => ?_) measurableSet_Ioi
    have e : (1 + t) ^ (3 : ℝ) = (1 + t) ^ (3 : ℕ) := by rw [← Real.rpow_natCast]; norm_num
    simp only [e]; ring
  obtain ⟨Fd, hFd⟩ : ∃ Fd : ℝ → ℝ, ∀ t, Fd t = gw A t * (2 * (1 + t) ^ 3 -
      6 * (1 + t) ^ 2 / (A * t) + 2 * (1 + t) ^ 3 / (A * t ^ 2)) := ⟨_, fun t => rfl⟩
  have hd : ∀ t, 0 < t → HasDerivAt (fun t => -(2 * (gw A t * (1 + t) ^ 3) / (A * t))) (Fd t) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => (1 + t) ^ 3) (3 * (1 + t) ^ 2) t := by
      have := (hasDerivAt_pow 3 (1 + t)).comp t ((hasDerivAt_id' t).const_add 1)
      convert this using 1
      · ext s; simp [Function.comp]
      · norm_num
    have h2 := ((((hasDerivAt_gw A t).fun_mul h1).const_mul 2).div
      ((hasDerivAt_id' t).const_mul A) (mul_pos hA ht).ne').neg
    convert h2 using 1
    rw [hFd]
    have hA' : A ≠ 0 := hA.ne'
    have ht' : t ≠ 0 := ht.ne'
    field_simp
    ring
  have hlow : ∀ t ∈ Ioi x, gw A t * (1 + t) ^ 3 ≤ Fd t := by
    intro t ht
    have ht0 : 0 < t := lt_trans hx ht
    have hAt : 6 ≤ A * t := le_trans hAx (mul_le_mul_of_nonneg_left (le_of_lt ht) hA.le)
    rw [hFd]
    have hg := gw_pos A t
    have h1 : 6 * (1 + t) ^ 2 / (A * t) ≤ (1 + t) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (1 + t)]
    have h2 : 0 ≤ 2 * (1 + t) ^ 3 / (A * t ^ 2) := by positivity
    have h3 : (1 + t) ^ 2 ≤ (1 + t) ^ 3 := by nlinarith [sq_nonneg (1 + t)]
    apply mul_le_mul_of_nonneg_left _ hg.le
    linarith
  have hFdI : IntegrableOn Fd (Ioi x) := by
    refine Integrable.mono' (hpI.const_mul (2 + 6 / (A * x) + 2 / (A * x ^ 2))) ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
      have ht0 : 0 < t := lt_trans hx ht
      have hFdf : Fd = fun t => gw A t * (2 * (1 + t) ^ 3 - 6 * (1 + t) ^ 2 / (A * t) +
          2 * (1 + t) ^ 3 / (A * t ^ 2)) := funext hFd
      rw [hFdf]
      have h1 : A * t ≠ 0 := (mul_pos hA ht0).ne'
      have h2 : A * t ^ 2 ≠ 0 := (mul_pos hA (pow_pos ht0 2)).ne'
      have hgc : ContinuousAt (gw A) t := (continuous_gw A).continuousAt
      exact (hgc.mul (by fun_prop (disch := assumption))).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := lt_trans hx ht
      rw [hFd, Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos A t)]
      have hg := gw_pos A t
      have h3 : (1 + t) ^ 2 ≤ (1 + t) ^ 3 := by nlinarith [sq_nonneg (1 + t)]
      have h4 : 6 * (1 + t) ^ 2 / (A * t) ≤ 6 / (A * x) * (1 + t) ^ 3 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : A * x ≤ A * t := mul_le_mul_of_nonneg_left (le_of_lt ht) hA.le
        have h5 : 0 ≤ (1 + t) ^ 2 := sq_nonneg _
        nlinarith [mul_le_mul h3 this (by positivity) (by positivity)]
      have h5 : 2 * (1 + t) ^ 3 / (A * t ^ 2) ≤ 2 / (A * x ^ 2) * (1 + t) ^ 3 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : A * x ^ 2 ≤ A * t ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le (le_of_lt ht) 2) hA.le
        have h6 : 0 ≤ (1 + t) ^ 3 := by positivity
        nlinarith
      have h6 : 0 ≤ 6 * (1 + t) ^ 2 / (A * t) := by positivity
      have h7 : 0 ≤ 2 * (1 + t) ^ 3 / (A * t ^ 2) := by positivity
      have habs : |2 * (1 + t) ^ 3 - 6 * (1 + t) ^ 2 / (A * t) + 2 * (1 + t) ^ 3 / (A * t ^ 2)| ≤
          (2 + 6 / (A * x) + 2 / (A * x ^ 2)) * (1 + t) ^ 3 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (1 + t)]
      calc gw A t * |2 * (1 + t) ^ 3 - 6 * (1 + t) ^ 2 / (A * t) + 2 * (1 + t) ^ 3 / (A * t ^ 2)|
          ≤ gw A t * ((2 + 6 / (A * x) + 2 / (A * x ^ 2)) * (1 + t) ^ 3) :=
            mul_le_mul_of_nonneg_left habs hg.le
        _ = (2 + 6 / (A * x) + 2 / (A * x ^ 2)) * (gw A t * (1 + t) ^ 3) := by ring
  have hlim : Tendsto (fun t => -(2 * (gw A t * (1 + t) ^ 3) / (A * t))) atTop (𝓝 0) := by
    have hb : Tendsto (fun t => 2 / (A * x) * (gw A t * (1 + t) ^ 3)) atTop (𝓝 0) := by
      simpa using (gw_poly_tendsto_zero hA 3).const_mul (2 / (A * x))
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_ge_atTop x] with t ht
    have ht0 : 0 < t := lt_of_lt_of_le hx ht
    have hg := gw_pos A t
    rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    have e : 2 / (A * x) * (gw A t * (1 + t) ^ 3) * (A * t) =
        2 * (gw A t * (1 + t) ^ 3) * (t / x) := by field_simp
    rw [e]
    have h1 : 1 ≤ t / x := by rw [le_div_iff₀ hx]; linarith
    have h2 : 0 ≤ 2 * (gw A t * (1 + t) ^ 3) := by positivity
    nlinarith
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto (hd x hx).continuousAt.continuousWithinAt
    (fun t ht => hd t (lt_trans hx ht)) hFdI hlim
  refine ⟨hpI, ?_⟩
  have hmono := setIntegral_mono_on hpI hFdI measurableSet_Ioi hlow
  rw [hFTC] at hmono
  linarith

namespace AsmFacts

variable {β ν : ℝ} {y : V5}

set_option maxHeartbeats 4000000 in
/-- **The reaction is at most `100νP²`** (`e^wf ≤ 100νP_b²` on `[0, ∞)`): on the cold region
`e^w ≤ 3e^θ`, `e^θ = νP²q`, `q ≤ 10⁴β⁻⁶`; on the middle region `e^wf ≈ νP²λ²th₂ ≤ 2νP²`; on the
hot region `E ≤ 6P²/x²`, `f ≤ 4(1 + x)^{1/4}`. -/
lemma react_sup (F : AsmFacts K K' β ν y) {x : ℝ} (hx : 0 ≤ x) :
    exp (asmW K K' β ν y x) * asmF K K' β ν y x ≤ 100 * ν * Pstar y.2.2.2.1 ^ 2 := by
  have hPb := F.Pb_pos
  have hν0 : 0 < ν := by linarith [F.hν.1]
  have hν1 : 1 / 2 ≤ ν := F.hν.1
  have hν2 : ν ≤ 1 := F.hν.2
  have hβ := F.hβ
  rcases le_or_gt x (aEll β y) with hℓ | hℓ
  · -- the cold region
    obtain ⟨hfe, hwe, hU0, hU2, hwle⟩ := F.cold x ⟨hx, hℓ⟩
    rw [hfe, hwe]
    have hq := F.hq
    have hbig := F.hbig
    have hZ := F.Z_ge
    set θ := cutZ β * y.2.2.2.2 with hθ
    set q := coldQ ν y.2.2.2.1 θ with hqdef
    have hq0 : 0 ≤ q := by rw [hqdef]; unfold coldQ; positivity
    have hθe : exp θ = q * (ν * Pstar y.2.2.2.1 ^ 2) := by
      rw [hqdef]; unfold coldQ; field_simp
    have hβ1 : 2 * 10 ^ 28 ≤ β := by
      have h7 : (1 : ℝ) ≤ cutZ β ^ 7 := one_le_pow₀ (by linarith)
      nlinarith
    have hbq1 : β * q ≤ 10 ^ 4 / β ^ 5 := by
      calc β * q ≤ β * (10 ^ 4 / β ^ 6) := mul_le_mul_of_nonneg_left hq hβ.le
        _ = 10 ^ 4 / β ^ 5 := by field_simp
    have hbq2 : 10 ^ 4 / β ^ 5 ≤ 10 ^ 4 / β :=
      div_le_div_of_nonneg_left (by norm_num) hβ (le_self_pow₀ (by linarith) (by norm_num))
    have hbq3 : 10 ^ 4 / β ≤ 1 / 10 ^ 20 := by
      rw [div_le_div_iff₀ hβ (by norm_num)]; nlinarith
    have hbq : β * q ≤ 1 / 10 ^ 20 := hbq1.trans (hbq2.trans hbq3)
    have he1 : exp (800 * β * q) ≤ 3 := by
      have h1 : 800 * β * q ≤ 1 := by nlinarith
      have h2 := exp_le_exp.mpr h1
      have h3 := Real.exp_one_lt_d9
      linarith
    have hE : exp ((cPiece K K' β ν y).2.2.1 x) ≤ 3 * exp θ := by
      calc exp ((cPiece K K' β ν y).2.2.1 x) ≤ exp (θ + 800 * β * q) := exp_le_exp.mpr hwle
        _ = exp θ * exp (800 * β * q) := exp_add _ _
        _ ≤ exp θ * 3 := mul_le_mul_of_nonneg_left he1 (exp_pos _).le
        _ = 3 * exp θ := by ring
    have hf2 : β * ν * (cPiece K K' β ν y).1 x ≤ β * ν * 2 :=
      mul_le_mul_of_nonneg_left hU2 (by positivity)
    calc exp ((cPiece K K' β ν y).2.2.1 x) * (β * ν * (cPiece K K' β ν y).1 x) ≤
          (3 * exp θ) * (β * ν * 2) := mul_le_mul hE hf2 (by positivity) (by positivity)
      _ = 6 * (β * q) * ν * (ν * Pstar y.2.2.2.1 ^ 2) := by rw [hθe]; ring
      _ ≤ 6 * (1 / 10 ^ 20) * 1 * (ν * Pstar y.2.2.2.1 ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul (mul_le_mul_of_nonneg_left hbq (by norm_num)) hν2 hν0.le (by norm_num)
      _ ≤ 100 * ν * Pstar y.2.2.2.1 ^ 2 := by nlinarith [sq_nonneg (Pstar y.2.2.2.1)]
  rcases le_or_gt x (aR β y) with hR | hR
  · -- the middle region
    have hm := F.mid_pointwise hℓ hR
    have hme := F.midErr_small
    have hl1 := F.hlam1
    have hl0 : 0 < y.1 := by linarith [hl1.1]
    set u := innerC0 + Pstar y.2.2.2.1 * (x - 1) - y.2.1
    have hth : th2 (y.1 * u) ≤ 1 := (th2_le_thw _).trans (thw_le_one _)
    have hth0 : 0 ≤ th2 (y.1 * u) := by
      unfold th2; have := innerTheta_pos (y.1 * u); positivity
    have hid : idealR y x ≤ 121 / 100 := by
      unfold idealR
      have : y.1 ^ 2 ≤ (11 / 10) ^ 2 := pow_le_pow_left₀ hl0.le hl1.2 2
      calc y.1 ^ 2 * th2 (y.1 * (innerC0 + Pstar y.2.2.2.1 * (x - 1) - y.2.1)) ≤ (11 / 10) ^ 2 * 1 :=
            mul_le_mul this hth hth0 (by norm_num)
        _ = 121 / 100 := by norm_num
    have hid0 : 0 ≤ idealR y x := by unfold idealR; positivity
    have hR' : asmR K K' β ν y x = exp (asmW K K' β ν y x) * asmF K K' β ν y x := rfl
    rw [← hR']
    have h1 := (abs_le.mp hm).2
    have hX : 0 ≤ ν * Pstar y.2.2.2.1 ^ 2 * idealR y x := by positivity
    have h2 : midErr β y * (ν * Pstar y.2.2.2.1 ^ 2 * idealR y x) ≤
        1 / 10 ^ 10 * (ν * Pstar y.2.2.2.1 ^ 2 * idealR y x) := mul_le_mul_of_nonneg_right hme hX
    have h3 : ν * Pstar y.2.2.2.1 ^ 2 * idealR y x ≤ ν * Pstar y.2.2.2.1 ^ 2 * (121 / 100) :=
      mul_le_mul_of_nonneg_left hid (by positivity)
    nlinarith [sq_nonneg (Pstar y.2.2.2.1)]
  · -- the hot region
    have hx1 : 1 ≤ x := by linarith [F.hR1]
    have hE := (F.hotE x hR.le).2
    have hf := (F.f_envelope hx).2 hx1
    have h5 : (1 + x) ^ ((1 : ℝ) / 4) ≤ (1 + x) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_one] at h5
    have hf0 := F.fpos x hx
    have hx0 : 0 < x := by linarith
    have hf8 : asmF K K' β ν y x ≤ 8 * x := by linarith
    calc exp (asmW K K' β ν y x) * asmF K K' β ν y x ≤ (6 * Pstar y.2.2.2.1 ^ 2 / x ^ 2) * (8 * x) :=
          mul_le_mul hE hf8 hf0.le (by positivity)
      _ = 48 * Pstar y.2.2.2.1 ^ 2 / x := by field_simp; norm_num
      _ ≤ 48 * Pstar y.2.2.2.1 ^ 2 / 1 := div_le_div_of_nonneg_left (by positivity) one_pos hx1
      _ ≤ 100 * ν * Pstar y.2.2.2.1 ^ 2 := by nlinarith [sq_nonneg (Pstar y.2.2.2.1)]

end AsmFacts

/-- **The reaction bound for the family**: `e^wf ≤ 100νP²` on `[0, ∞)`. -/
theorem react_sup_family (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ x, 0 ≤ x →
      exp (asmW K K' β ν (mZero K K' β ν) x) * asmF K K' β ν (mZero K K' β ν) x ≤
        100 * ν * Pstar (mZero K K' β ν).2.2.2.1 ^ 2 := by
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  refine ⟨max βZ βA, fun β hβ ν hν x hx => ?_⟩
  obtain ⟨hy, hy0⟩ := hZ β (le_trans (le_max_left _ _) hβ) ν hν
  exact (hA β (le_trans (le_max_right _ _) hβ) ν hν _ hy hy0).react_sup hx

set_option maxHeartbeats 2000000 in
/-- **The strip bound for `DF_a`** at one point of `[0, 3]`: with `DF_a = x(F_a)'` written through
the profile equations, `|(DF_a)_u| + |(DF_a)_v| ≤ 6000aP²`. -/
lemma DF_strip_bound {a P ν μ x f f' w' E : ℝ} (ha : 1 ≤ a) (hP : 1 ≤ P) (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν ≤ 1) (hμ0 : 0 ≤ μ) (hμ : μ ≤ a / 4) (hx0 : 0 ≤ x) (hx3 : x ≤ 3) (hf0 : 0 ≤ f)
    (hfP : f ≤ P) (hE0 : 0 ≤ E) (hEf : E * f ≤ 100 * ν * P ^ 2) (hf' : |x * f'| ≤ 120 * P)
    (hw' : |x * w' + 2| ≤ 120 * P) :
    |x * (f' + x * ((a * x * f' - (μ - E) * f) / ν))| +
      |x * (w' + x * (a * x * w' - 1 / ν * E * f + 2 * a))| ≤ 6000 * a * P ^ 2 := by
  have hν0 : 0 < ν := by linarith
  have hx2 : x ^ 2 ≤ 9 := by nlinarith
  have hEf' : 1 / ν * (E * f) ≤ 100 * P ^ 2 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hν0]; linarith
  have hEf0 : 0 ≤ 1 / ν * (E * f) := by positivity
  have e1 : x * (f' + x * ((a * x * f' - (μ - E) * f) / ν)) =
      x * f' + a * x ^ 2 / ν * (x * f') - x ^ 2 / ν * μ * f + x ^ 2 * (1 / ν * (E * f)) := by
    field_simp; ring
  have e2 : x * (w' + x * (a * x * w' - 1 / ν * E * f + 2 * a)) =
      x * w' + a * x ^ 2 * (x * w') - x ^ 2 * (1 / ν * (E * f)) + 2 * a * x ^ 2 := by ring
  rw [e1, e2]
  have hY : |x * w'| ≤ 122 * P := by
    have h := abs_sub (x * w' + 2) 2
    rw [show x * w' + 2 - 2 = x * w' by ring, abs_two] at h
    linarith
  have c2 : 0 ≤ a * x ^ 2 / ν := by positivity
  have c2' : a * x ^ 2 / ν ≤ 18 * a := by
    rw [div_le_iff₀ hν0]; nlinarith
  have t2 : |a * x ^ 2 / ν * (x * f')| ≤ 18 * a * (120 * P) := by
    rw [abs_mul, abs_of_nonneg c2]; exact mul_le_mul c2' hf' (abs_nonneg _) (by positivity)
  have c3 : x ^ 2 / ν ≤ 18 := by rw [div_le_iff₀ hν0]; nlinarith
  have t3 : |x ^ 2 / ν * μ * f| ≤ 18 * (a / 4) * P := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul (mul_le_mul c3 hμ hμ0 (by norm_num)) hfP hf0 (by positivity)
  have t4 : |x ^ 2 * (1 / ν * (E * f))| ≤ 9 * (100 * P ^ 2) := by
    rw [abs_of_nonneg (by positivity)]; exact mul_le_mul hx2 hEf' hEf0 (by norm_num)
  have c5 : 0 ≤ a * x ^ 2 := by positivity
  have t5 : |a * x ^ 2 * (x * w')| ≤ 9 * a * (122 * P) := by
    rw [abs_mul, abs_of_nonneg c5]
    exact mul_le_mul (by nlinarith) hY (abs_nonneg _) (by positivity)
  have t6 : |2 * a * x ^ 2| ≤ 18 * a := by rw [abs_of_nonneg (by positivity)]; nlinarith
  have hA := abs_le.mp hf'
  have hB := abs_le.mp t2
  have hC := abs_le.mp t3
  have hD := abs_le.mp t4
  have hE := abs_le.mp hY
  have hF := abs_le.mp t5
  have hG := abs_le.mp t6
  have s1 : |x * f' + a * x ^ 2 / ν * (x * f') - x ^ 2 / ν * μ * f + x ^ 2 * (1 / ν * (E * f))| ≤
      120 * P + 18 * a * (120 * P) + 18 * (a / 4) * P + 9 * (100 * P ^ 2) := by
    rw [abs_le]; constructor <;> linarith
  have s2 : |x * w' + a * x ^ 2 * (x * w') - x ^ 2 * (1 / ν * (E * f)) + 2 * a * x ^ 2| ≤
      122 * P + 9 * a * (122 * P) + 9 * (100 * P ^ 2) + 18 * a := by
    rw [abs_le]; constructor <;> linarith
  have hPP : P ≤ P ^ 2 := le_self_pow₀ hP (by norm_num)
  have hP2 : 1 ≤ P ^ 2 := one_le_pow₀ hP
  have haP : a ≤ a * P ^ 2 := le_mul_of_one_le_right (by linarith) hP2
  have haPP : a * P ≤ a * P ^ 2 := mul_le_mul_of_nonneg_left hPP (by linarith)
  have hPa : P ^ 2 ≤ a * P ^ 2 := le_mul_of_one_le_left (by positivity) ha
  have hPa' : P ≤ a * P ^ 2 := hPP.trans hPa
  linarith

set_option maxHeartbeats 2000000 in
/-- **The hot bound for `(DF_a)_u`**: with `|xf'| ≤ 5Pf` and `E ≤ 6P²/x²`,
`|(DF_a)_u| ≤ 28aP²(1 + x)²f`. -/
lemma DF_hot_bound {a P ν μ x f f' E : ℝ} (ha : 1 ≤ a) (hP : 1 ≤ P) (hν1 : 1 / 2 ≤ ν)
    (hμ0 : 0 ≤ μ) (hμ : μ ≤ a / 4) (hx : 1 ≤ x) (hf0 : 0 ≤ f) (hE0 : 0 ≤ E)
    (hE : E ≤ 6 * P ^ 2 / x ^ 2) (hf' : |x * f'| ≤ 5 * P * f) :
    |x * (f' + x * ((a * x * f' - (μ - E) * f) / ν))| ≤ 28 * a * P ^ 2 * (1 + x) ^ 2 * f := by
  have hν0 : 0 < ν := by linarith
  have hx0 : 0 < x := by linarith
  have hνi : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith
  have hxE : x ^ 2 * E ≤ 6 * P ^ 2 := by
    have := mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ x ^ 2)
    rwa [mul_div_cancel₀ _ (by positivity)] at this
  have e1 : x * (f' + x * ((a * x * f' - (μ - E) * f) / ν)) =
      x * f' + a * x ^ 2 * (1 / ν) * (x * f') - x ^ 2 * (1 / ν) * μ * f +
        (1 / ν) * (x ^ 2 * E) * f := by field_simp; ring
  rw [e1]
  have c0 : 0 ≤ 1 / ν := by positivity
  have t2 : |a * x ^ 2 * (1 / ν) * (x * f')| ≤ a * x ^ 2 * 2 * (5 * P * f) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hνi (by positivity)) hf' (abs_nonneg _)
      (by positivity)
  have t3 : |x ^ 2 * (1 / ν) * μ * f| ≤ x ^ 2 * 2 * (a / 4) * f := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hνi (by positivity))
      hμ hμ0 (by positivity)) hf0
  have t4 : |(1 / ν) * (x ^ 2 * E) * f| ≤ 2 * (6 * P ^ 2) * f := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hνi hxE (by positivity) (by norm_num)) hf0
  have hA := abs_le.mp hf'
  have hB := abs_le.mp t2
  have hC := abs_le.mp t3
  have hD := abs_le.mp t4
  have s1 : |x * f' + a * x ^ 2 * (1 / ν) * (x * f') - x ^ 2 * (1 / ν) * μ * f +
      (1 / ν) * (x ^ 2 * E) * f| ≤
      5 * P * f + a * x ^ 2 * 2 * (5 * P * f) + x ^ 2 * 2 * (a / 4) * f + 2 * (6 * P ^ 2) * f := by
    rw [abs_le]; constructor <;> linarith
  refine s1.trans ?_
  have hx1 : x ^ 2 ≤ (1 + x) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h1 : 1 ≤ (1 + x) ^ 2 := one_le_pow₀ (by linarith)
  have hPP : P ≤ P ^ 2 := le_self_pow₀ hP (by norm_num)
  have hP2 : 1 ≤ P ^ 2 := one_le_pow₀ hP
  have hU : P ≤ a * P ^ 2 * (1 + x) ^ 2 := by
    calc P ≤ P ^ 2 := hPP
      _ ≤ a * P ^ 2 := le_mul_of_one_le_left (by positivity) ha
      _ ≤ a * P ^ 2 * (1 + x) ^ 2 := le_mul_of_one_le_right (by positivity) h1
  have k1 : 5 * P * f ≤ 5 * a * P ^ 2 * (1 + x) ^ 2 * f := by
    have := mul_le_mul_of_nonneg_right hU (by positivity : (0 : ℝ) ≤ 5 * f)
    linarith
  have hxP : x ^ 2 * P ≤ (1 + x) ^ 2 * P ^ 2 :=
    mul_le_mul hx1 hPP (by linarith) (by positivity)
  have k2 : a * x ^ 2 * 2 * (5 * P * f) ≤ 10 * a * P ^ 2 * (1 + x) ^ 2 * f := by
    have := mul_le_mul_of_nonneg_right hxP (by positivity : (0 : ℝ) ≤ 10 * a * f)
    linarith
  have hx2 : x ^ 2 ≤ P ^ 2 * (1 + x) ^ 2 := hx1.trans (le_mul_of_one_le_left (by positivity) hP2)
  have k3 : x ^ 2 * 2 * (a / 4) * f ≤ a * P ^ 2 * (1 + x) ^ 2 * f := by
    have h3 := mul_le_mul_of_nonneg_right hx2 (by positivity : (0 : ℝ) ≤ a * f)
    have h4 : 0 ≤ x ^ 2 * (a * f) := by positivity
    linarith
  have hax : 1 ≤ a * (1 + x) ^ 2 := one_le_mul_of_one_le_of_one_le ha h1
  have k4 : 2 * (6 * P ^ 2) * f ≤ 12 * a * P ^ 2 * (1 + x) ^ 2 * f := by
    have := mul_le_mul_of_nonneg_right hax (by positivity : (0 : ℝ) ≤ 12 * P ^ 2 * f)
    linarith
  linarith

/-- **The tail term of a backward flux**: if `|Ψ(t)| ≤ M(1 + t)³` past `x` and `Ax ≥ 6`, then
`|x e^{Ax²/2}∫_x^∞ m_AΨ| ≤ 2M(1 + x)³/A`. -/
lemma tail_term_bound {A x M : ℝ} {Ψ : ℝ → ℝ} (hA : 0 < A) (hx : 0 < x) (hAx : 6 ≤ A * x)
    (hI : IntegrableOn (fun t => gw A t * Ψ t) (Ioi x)) (hM : 0 ≤ M)
    (hb : ∀ t, x < t → |Ψ t| ≤ M * (1 + t) ^ 3) :
    |x * (exp (A * x ^ 2 / 2) * ∫ t in Ioi x, gw A t * Ψ t)| ≤ 2 * M * (1 + x) ^ 3 / A := by
  obtain ⟨hpI, hmills⟩ := mills_cubic hA hx hAx
  have h1 : ‖∫ t in Ioi x, gw A t * Ψ t‖ ≤ ∫ t in Ioi x, M * (gw A t * (1 + t) ^ 3) := by
    refine norm_integral_le_of_norm_le (hpI.const_mul M)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos A t)]
    calc gw A t * |Ψ t| ≤ gw A t * (M * (1 + t) ^ 3) :=
          mul_le_mul_of_nonneg_left (hb t ht) (gw_pos A t).le
      _ = M * (gw A t * (1 + t) ^ 3) := by ring
  rw [integral_const_mul, Real.norm_eq_abs] at h1
  have h2 : |∫ t in Ioi x, gw A t * Ψ t| ≤ M * (2 * (gw A x * (1 + x) ^ 3) / (A * x)) :=
    h1.trans (mul_le_mul_of_nonneg_left hmills hM)
  have he := gw_mul_exp A x
  rw [abs_mul, abs_mul, abs_of_pos hx, abs_of_pos (exp_pos _)]
  calc x * (exp (A * x ^ 2 / 2) * |∫ t in Ioi x, gw A t * Ψ t|) ≤
        x * (exp (A * x ^ 2 / 2) * (M * (2 * (gw A x * (1 + x) ^ 3) / (A * x)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (exp_pos _).le) hx.le
    _ = 2 * M * (1 + x) ^ 3 / A * (gw A x * exp (A * x ^ 2 / 2)) := by
        field_simp
    _ = 2 * M * (1 + x) ^ 3 / A := by rw [he, mul_one]

set_option maxHeartbeats 2000000 in
/-- **The hot integrand of `β∂_β f'`**: with `t²r ≤ 12P²f`, `|β∂_βr| ≤ 30600P(1 + t)r`,
`|β∂_βμ| ≤ 5μ`, `|β∂_βf| ≤ 10⁵QP(1 + t)²`, `f ≤ Q(1 + t)` and `μ ≤ a/4`, the integrand
`βΨ = -(βa'/ν)(t²/2)(r - μf/ν) + (βr_β - (βμ'f + μβf_β)/ν)` is `≤ 5·10⁵aP³Q(1 + t)³`. -/
lemma psi_hot_bound {a P Q ν μ t r f A' R' M' F' : ℝ} (ha : 1 ≤ a) (hP : 1 ≤ P) (hQ : 0 ≤ Q)
    (hν1 : 1 / 2 ≤ ν) (hμ0 : 0 ≤ μ) (hμ : μ ≤ a / 4) (ht : 1 ≤ t) (hr0 : 0 ≤ r) (hf0 : 0 ≤ f)
    (hA0 : 0 ≤ A') (hA1 : A' ≤ 11 / 5) (htr : t ^ 2 * r ≤ 12 * P ^ 2 * f)
    (hR : |R'| ≤ 30600 * P * (1 + t) * r) (hM : |M'| ≤ 5 * μ)
    (hF : |F'| ≤ 100000 * Q * P * (1 + t) ^ 2) (hfQ : f ≤ Q * (1 + t)) :
    |-(A' / ν * t ^ 2 / 2) * (r - μ * f / ν) + (R' - (M' * f + μ * F') / ν)| ≤
      500000 * a * P ^ 3 * Q * (1 + t) ^ 3 := by
  have hν0 : 0 < ν := by linarith
  have hνi : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith
  have hνi0 : 0 ≤ 1 / ν := by positivity
  have hr : r ≤ 12 * P ^ 2 * f := by
    have : r ≤ t ^ 2 * r := le_mul_of_one_le_left hr0 (by nlinarith)
    linarith
  have e : -(A' / ν * t ^ 2 / 2) * (r - μ * f / ν) + (R' - (M' * f + μ * F') / ν) =
      -(A' * (1 / ν) / 2) * (t ^ 2 * r) + A' * (1 / ν) ^ 2 / 2 * μ * (t ^ 2 * f) + R' -
        (1 / ν) * M' * f - (1 / ν) * μ * F' := by field_simp; ring
  rw [e]
  have hAν : A' * (1 / ν) ≤ 22 / 5 := by nlinarith
  have hAν0 : 0 ≤ A' * (1 / ν) := by positivity
  have hAν2 : A' * (1 / ν) ^ 2 ≤ 44 / 5 := by nlinarith
  have hAν20 : 0 ≤ A' * (1 / ν) ^ 2 := by positivity
  have htr0 : 0 ≤ t ^ 2 * r := by positivity
  have k1 : |-(A' * (1 / ν) / 2) * (t ^ 2 * r)| ≤ 11 / 5 * (12 * P ^ 2 * f) := by
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg htr0]
    exact mul_le_mul (by linarith) htr htr0 (by norm_num)
  have k2 : |A' * (1 / ν) ^ 2 / 2 * μ * (t ^ 2 * f)| ≤ 22 / 5 * (a / 4) * (t ^ 2 * f) := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hμ hμ0 (by norm_num))
      (by positivity)
  have k3 : |R'| ≤ 30600 * P * (1 + t) * (12 * P ^ 2 * f) :=
    hR.trans (mul_le_mul_of_nonneg_left hr (by positivity))
  have k4 : |(1 / ν) * M' * f| ≤ 2 * (5 * μ) * f := by
    rw [abs_mul, abs_mul, abs_of_nonneg hνi0, abs_of_nonneg hf0]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hνi hM (abs_nonneg _) (by norm_num)) hf0
  have k5 : |(1 / ν) * μ * F'| ≤ 2 * (a / 4) * (100000 * Q * P * (1 + t) ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hνi0, abs_of_nonneg hμ0]
    exact mul_le_mul (mul_le_mul hνi hμ hμ0 (by norm_num)) hF (abs_nonneg _) (by positivity)
  have hA := abs_le.mp k1
  have hB := abs_le.mp k2
  have hC := abs_le.mp k3
  have hD := abs_le.mp k4
  have hE := abs_le.mp k5
  have s1 : |-(A' * (1 / ν) / 2) * (t ^ 2 * r) + A' * (1 / ν) ^ 2 / 2 * μ * (t ^ 2 * f) + R' -
      (1 / ν) * M' * f - (1 / ν) * μ * F'| ≤
      11 / 5 * (12 * P ^ 2 * f) + 22 / 5 * (a / 4) * (t ^ 2 * f) +
        30600 * P * (1 + t) * (12 * P ^ 2 * f) + 2 * (5 * μ) * f +
          2 * (a / 4) * (100000 * Q * P * (1 + t) ^ 2) := by
    rw [abs_le]; constructor <;> linarith
  refine s1.trans ?_
  -- every term is at most a multiple of `aP³Q(1 + t)³`
  have h1t : 1 ≤ 1 + t := by linarith
  have hT1 : (1 + t) ≤ (1 + t) ^ 3 := le_self_pow₀ h1t (by norm_num)
  have hT2 : (1 + t) ^ 2 ≤ (1 + t) ^ 3 := pow_le_pow_right₀ h1t (by norm_num)
  have ht2 : t ^ 2 * (1 + t) ≤ (1 + t) ^ 3 := by
    have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith : t ≤ 1 + t) 2)
      (by linarith : (0 : ℝ) ≤ 1 + t)
    calc t ^ 2 * (1 + t) ≤ (1 + t) ^ 2 * (1 + t) := this
      _ = (1 + t) ^ 3 := by ring
  have hP3 : P ^ 2 ≤ P ^ 3 := pow_le_pow_right₀ hP (by norm_num)
  have hP3' : P ≤ P ^ 3 := le_self_pow₀ hP (by norm_num)
  have hP3'' : 1 ≤ P ^ 3 := one_le_pow₀ hP
  have hX : 0 ≤ Q * (1 + t) ^ 3 := by positivity
  have hQt : Q * (1 + t) ≤ Q * (1 + t) ^ 3 := mul_le_mul_of_nonneg_left hT1 hQ
  have hY : 0 ≤ P ^ 3 * (Q * (1 + t) ^ 3) := by positivity
  have haY : P ^ 3 * (Q * (1 + t) ^ 3) ≤ a * (P ^ 3 * (Q * (1 + t) ^ 3)) :=
    le_mul_of_one_le_left hY ha
  have m1 : 11 / 5 * (12 * P ^ 2 * f) ≤ 27 * (a * (P ^ 3 * (Q * (1 + t) ^ 3))) := by
    have h1 : P ^ 2 * f ≤ P ^ 3 * (Q * (1 + t) ^ 3) :=
      mul_le_mul hP3 (hfQ.trans hQt) hf0 (by positivity)
    linarith
  have m2 : 22 / 5 * (a / 4) * (t ^ 2 * f) ≤ 2 * (a * (P ^ 3 * (Q * (1 + t) ^ 3))) := by
    have h1 : t ^ 2 * f ≤ Q * (1 + t) ^ 3 := by
      calc t ^ 2 * f ≤ t ^ 2 * (Q * (1 + t)) := mul_le_mul_of_nonneg_left hfQ (by positivity)
        _ = Q * (t ^ 2 * (1 + t)) := by ring
        _ ≤ Q * (1 + t) ^ 3 := mul_le_mul_of_nonneg_left ht2 hQ
    have h2 : Q * (1 + t) ^ 3 ≤ P ^ 3 * (Q * (1 + t) ^ 3) := le_mul_of_one_le_left hX hP3''
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (by linarith : (0 : ℝ) ≤ a)
    nlinarith [h3]
  have m3 : 30600 * P * (1 + t) * (12 * P ^ 2 * f) ≤ 367200 * (a * (P ^ 3 * (Q * (1 + t) ^ 3))) := by
    have h1 : (1 + t) * f ≤ Q * (1 + t) ^ 3 := by
      calc (1 + t) * f ≤ (1 + t) * (Q * (1 + t)) := mul_le_mul_of_nonneg_left hfQ (by positivity)
        _ = Q * (1 + t) ^ 2 := by ring
        _ ≤ Q * (1 + t) ^ 3 := mul_le_mul_of_nonneg_left hT2 hQ
    have h3 : P ^ 3 * ((1 + t) * f) ≤ P ^ 3 * (Q * (1 + t) ^ 3) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have e : 30600 * P * (1 + t) * (12 * P ^ 2 * f) = 367200 * (P ^ 3 * ((1 + t) * f)) := by ring
    linarith
  have m4 : 2 * (5 * μ) * f ≤ 3 * (a * (P ^ 3 * (Q * (1 + t) ^ 3))) := by
    have h1 : f ≤ P ^ 3 * (Q * (1 + t) ^ 3) :=
      (hfQ.trans hQt).trans (le_mul_of_one_le_left hX hP3'')
    have h2 : μ * f ≤ a / 4 * (P ^ 3 * (Q * (1 + t) ^ 3)) := mul_le_mul hμ h1 hf0 (by linarith)
    linarith
  have m5 : 2 * (a / 4) * (100000 * Q * P * (1 + t) ^ 2) ≤
      50000 * (a * (P ^ 3 * (Q * (1 + t) ^ 3))) := by
    have h1 : P * (Q * (1 + t) ^ 2) ≤ P ^ 3 * (Q * (1 + t) ^ 3) :=
      mul_le_mul hP3' (mul_le_mul_of_nonneg_left hT2 hQ) (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ a)
    have e : 2 * (a / 4) * (100000 * Q * P * (1 + t) ^ 2) = 50000 * (a * (P * (Q * (1 + t) ^ 2))) := by
      ring
    linarith
  have e : 500000 * a * P ^ 3 * Q * (1 + t) ^ 3 = 500000 * (a * (P ^ 3 * (Q * (1 + t) ^ 3))) := by
    ring
  rw [e]
  linarith

set_option maxHeartbeats 2000000 in
/-- **The hot bound for `xβ∂_βf'`** from its backward flux formula
`β∂_βf'(x) = (βa'/ν)(x²/2)f'(x) - e^{Ax²/2}∫_x^∞ m_A βΨ` (`A = a/ν`), given the integrand bound
`|βΨ(t)| ≤ 5·10⁵aP³Q(1 + t)³`: `|xβ∂_βf'(x)| ≤ 2·10⁶P³Q(1 + x)³`. -/
lemma fadot_hot_core {a ν P Q x A' fpx fx D : ℝ} {Ψ : ℝ → ℝ} (ha : 50000 ≤ a) (hP : 1 ≤ P)
    (hQ : 0 ≤ Q) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hx : 1 ≤ x) (hA0 : 0 ≤ A') (hA1 : A' ≤ 11 / 5)
    (hfx0 : 0 ≤ fx) (hfx : fx ≤ Q * (1 + x)) (hfp : |x * fpx| ≤ 5 * P * fx)
    (hD : D = A' / ν * x ^ 2 / 2 * fpx -
      exp (a / ν * x ^ 2 / 2) * ∫ t in Ioi x, gw (a / ν) t * Ψ t)
    (hI : IntegrableOn (fun t => gw (a / ν) t * Ψ t) (Ioi x))
    (hb : ∀ t, x < t → |Ψ t| ≤ 500000 * a * P ^ 3 * Q * (1 + t) ^ 3) :
    |x * D| ≤ 2000000 * P ^ 3 * Q * (1 + x) ^ 3 := by
  have hν0 : 0 < ν := by linarith
  have hx0 : 0 < x := by linarith
  have ha0 : 0 < a := by linarith
  have hA : 0 < a / ν := by positivity
  have haA : a ≤ a / ν := by rw [le_div_iff₀ hν0]; nlinarith
  have hAx : 6 ≤ a / ν * x := by nlinarith
  have hM : 0 ≤ 500000 * a * P ^ 3 * Q := by positivity
  have hT := tail_term_bound hA hx0 hAx hI hM (fun t ht => by
    have := hb t ht; linarith)
  have e : x * D = A' / ν * x ^ 2 / 2 * (x * fpx) -
      x * (exp (a / ν * x ^ 2 / 2) * ∫ t in Ioi x, gw (a / ν) t * Ψ t) := by rw [hD]; ring
  rw [e]
  have h1 : |A' / ν * x ^ 2 / 2 * (x * fpx)| ≤ 11 / 5 * 2 * x ^ 2 / 2 * (5 * P * fx) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hAν : A' / ν ≤ 11 / 5 * 2 := by
      rw [div_le_iff₀ hν0]; nlinarith
    exact mul_le_mul (by
      have := mul_le_mul_of_nonneg_right hAν (by positivity : (0 : ℝ) ≤ x ^ 2 / 2)
      linarith) hfp (abs_nonneg _) (by positivity)
  have h2 : 2 * (500000 * a * P ^ 3 * Q) * (1 + x) ^ 3 / (a / ν) ≤
      1000000 * P ^ 3 * Q * (1 + x) ^ 3 := by
    rw [div_le_iff₀ hA]
    have : 0 ≤ P ^ 3 * Q * (1 + x) ^ 3 := by positivity
    have e2 : 2 * (500000 * a * P ^ 3 * Q) * (1 + x) ^ 3 = 1000000 * (P ^ 3 * Q * (1 + x) ^ 3) * a :=
      by ring
    rw [e2]
    have h3 : 1000000 * (P ^ 3 * Q * (1 + x) ^ 3) * a ≤
        1000000 * (P ^ 3 * Q * (1 + x) ^ 3) * (a / ν) :=
      mul_le_mul_of_nonneg_left haA (by positivity)
    linarith
  have h3 : 11 / 5 * 2 * x ^ 2 / 2 * (5 * P * fx) ≤ 11 * P ^ 3 * Q * (1 + x) ^ 3 := by
    have hx2 : x ^ 2 * (1 + x) ≤ (1 + x) ^ 3 := by
      have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0.le (by linarith : x ≤ 1 + x) 2)
        (by linarith : (0 : ℝ) ≤ 1 + x)
      calc x ^ 2 * (1 + x) ≤ (1 + x) ^ 2 * (1 + x) := this
        _ = (1 + x) ^ 3 := by ring
    have hP3 : P ≤ P ^ 3 := le_self_pow₀ hP (by norm_num)
    have h4 : x ^ 2 * fx ≤ Q * (1 + x) ^ 3 := by
      calc x ^ 2 * fx ≤ x ^ 2 * (Q * (1 + x)) := mul_le_mul_of_nonneg_left hfx (by positivity)
        _ = Q * (x ^ 2 * (1 + x)) := by ring
        _ ≤ Q * (1 + x) ^ 3 := mul_le_mul_of_nonneg_left hx2 hQ
    have h5 : P * (x ^ 2 * fx) ≤ P ^ 3 * (Q * (1 + x) ^ 3) :=
      mul_le_mul hP3 h4 (by positivity) (by positivity)
    have e3 : 11 / 5 * 2 * x ^ 2 / 2 * (5 * P * fx) = 11 * (P * (x ^ 2 * fx)) := by ring
    rw [e3]
    nlinarith [h5]
  have h4 := abs_sub (A' / ν * x ^ 2 / 2 * (x * fpx))
    (x * (exp (a / ν * x ^ 2 / 2) * ∫ t in Ioi x, gw (a / ν) t * Ψ t))
  have h5 : 0 ≤ P ^ 3 * Q * (1 + x) ^ 3 := by positivity
  linarith

set_option maxHeartbeats 8000000 in
/-- **The pointwise bounds for `DF_a`** for the family: `|(DF_a)_u| + |(DF_a)_v| ≤ 6000aP²` on
`[0, 3]`, and `|(DF_a)_u| ≤ 28aP²(1 + x)²f` past the hot cut `x_h = R + 20B log P/P`. -/
theorem DFa_pointwise_family (hF : ColdFamily K K') {B : ℝ} (hB : 0 < B) :
    ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      (∀ x ∈ Icc (0 : ℝ) 3,
        |x * deriv (fun t => t * asmF' K K' β ν (mZero K K' β ν) t) x| +
          |x * deriv (fun t => t * asmW' K K' β ν (mZero K K' β ν) t + 2) x| ≤
        6000 * (mZero K K' β ν).2.2.2.1 * Pstar (mZero K K' β ν).2.2.2.1 ^ 2) ∧
      ∀ x ≥ aR β (mZero K K' β ν) + 20 * B * log (Pstar (mZero K K' β ν).2.2.2.1) /
          Pstar (mZero K K' β ν).2.2.2.1,
        |x * deriv (fun t => t * asmF' K K' β ν (mZero K K' β ν) t) x| ≤
          28 * (mZero K K' β ν).2.2.2.1 * Pstar (mZero K K' β ν).2.2.2.1 ^ 2 * (1 + x) ^ 2 *
            asmF K K' β ν (mZero K K' β ν) x := by
  obtain ⟨βh, hhot⟩ := hot_profile_family hF hB
  obtain ⟨C₁, -, βF, hFa⟩ := Fa_family hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  refine ⟨max (max βh βF) (max βZ βA), fun β hβ ν hν => ?_⟩
  have bh := le_of_max_le_left (le_of_max_le_left hβ)
  have bF := le_of_max_le_right (le_of_max_le_left hβ)
  have bZ := le_of_max_le_left (le_of_max_le_right hβ)
  have bA := le_of_max_le_right (le_of_max_le_right hβ)
  obtain ⟨hy, hy0⟩ := hZ β bZ ν hν
  have F := hA β bA ν hν _ hy hy0
  obtain ⟨-, hpt⟩ := hhot β bh ν hν
  obtain ⟨hFpt, -, -⟩ := hFa β bF ν hν
  set y := mZero K K' β ν with hydef
  set a := y.2.2.2.1 with hadef
  set P := Pstar a with hPdef
  set μ := mMu K ν a y.2.2.1 with hμdef
  have hP0 : 0 < P := F.Pb_pos
  have hP8 : 10 ^ 8 ≤ P := F.hPb
  have ha : 50000 ≤ a := F.ha
  obtain ⟨hμ0, hμ4⟩ := F.hμ
  have hμa : μ ≤ a / 4 := by linarith
  have hν1 : 1 / 2 ≤ ν := hν.1
  have hν2 : ν ≤ 1 := hν.2
  have hdf : ∀ x, 0 ≤ x → deriv (fun t => t * asmF' K K' β ν y t) x =
      asmF' K K' β ν y x + x * ((a * x * asmF' K K' β ν y x -
        (μ - exp (asmW K K' β ν y x)) * asmF K K' β ν y x) / ν) := by
    intro x hx
    rw [((hasDerivAt_id' x).fun_mul (F.ode x hx).2.1).deriv]; ring
  have hdw : ∀ x, 0 ≤ x → deriv (fun t => t * asmW' K K' β ν y t + 2) x =
      asmW' K K' β ν y x + x * (a * x * asmW' K K' β ν y x -
        1 / ν * exp (asmW K K' β ν y x) * asmF K K' β ν y x + 2 * a) := by
    intro x hx
    rw [(((hasDerivAt_id' x).fun_mul (F.ode x hx).2.2.2).add_const 2).deriv]; ring
  constructor
  · intro x hx
    rw [hdf x hx.1, hdw x hx.1]
    obtain ⟨h1, h2⟩ := hFpt x hx.1
    have hf03 : asmF K K' β ν y x ≤ P := by
      have hfe := F.f_envelope hx.1
      rcases le_total x 1 with h | h
      · exact hfe.1 h
      · have h4 := hfe.2 h
        have h5 : (1 + x) ^ ((1 : ℝ) / 4) ≤ (1 + x) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        rw [Real.rpow_one] at h5
        linarith [hx.2]
    have h4 : 30 * P * (1 + x) ≤ 120 * P := by
      have := mul_le_mul_of_nonneg_left (show 1 + x ≤ 4 by linarith [hx.2])
        (by positivity : (0 : ℝ) ≤ 30 * P)
      linarith
    exact DF_strip_bound (by linarith) (by linarith) hν1 hν2 hμ0.le hμa hx.1 hx.2
      (F.fpos x hx.1).le hf03 (exp_pos _).le (F.react_sup hx.1) (h1.trans h4) (h2.trans h4)
  · intro x hx
    have hcut : 0 ≤ 20 * B * log P / P := by
      have : 0 ≤ log P := Real.log_nonneg (by linarith)
      positivity
    have hx1 : 1 ≤ x := by have := F.hR1; linarith
    obtain ⟨-, hfp, -, hE⟩ := hpt x hx
    rw [hdf x (by linarith)]
    exact DF_hot_bound (by linarith) (by linarith) hν1 hμ0.le hμa hx1
      (F.fpos x (by linarith)).le (exp_pos _).le hE hfp

set_option maxHeartbeats 4000000 in
/-- The backward flux formula for `∂_βf'` with its integrand named. -/
lemma flux_f_tail_named (hF : ColdFamily K K') :
    ∃ β₁ > 0, ∀ β₀ ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∃ Ψ : ℝ → ℝ,
      (∀ t, Ψ t = -(deriv (famA K K' ν) β₀ / ν * t ^ 2 / 2) *
          (profR K K' ν β₀ t - mMu K ν (mZero K K' β₀ ν).2.2.2.1 (mZero K K' β₀ ν).2.2.1 *
            profF K K' ν β₀ t / ν) +
        (deriv (fun β => profR K K' ν β t) β₀ -
          (deriv (famMu K K' ν) β₀ * profF K K' ν β₀ t +
            mMu K ν (mZero K K' β₀ ν).2.2.2.1 (mZero K K' β₀ ν).2.2.1 *
              deriv (fun β => profF K K' ν β t) β₀) / ν)) ∧
      IntegrableOn (fun t => gw ((mZero K K' β₀ ν).2.2.2.1 / ν) t * Ψ t) (Ioi 0) ∧
      ∀ x, 0 ≤ x → HasDerivAt (fun β => asmF' K K' β ν (mZero K K' β ν) x)
        (deriv (famA K K' ν) β₀ / ν * x ^ 2 / 2 * asmF' K K' β₀ ν (mZero K K' β₀ ν) x -
          exp ((mZero K K' β₀ ν).2.2.2.1 / ν * x ^ 2 / 2) *
            ∫ t in Ioi x, gw ((mZero K K' β₀ ν).2.2.2.1 / ν) t * Ψ t) β₀ := by
  obtain ⟨βt, hβt, hT⟩ := flux_param_deriv_tail hF
  refine ⟨βt, hβt, fun β₀ hβ₀ ν hν => ?_⟩
  obtain ⟨-, hIf, hder⟩ := hT β₀ hβ₀ ν hν
  exact ⟨_, fun t => rfl, hIf, fun x hx => (hder x hx).2⟩

set_option maxHeartbeats 16000000 in
/-- **The hot suppression of `xβ∂_βf'`** for the family: past the hot cut `x_h = R + 20B log P/P`,
`|xβ∂_βf'(x)| ≤ 2·10⁶P³P^{-B}(1 + x)³`. -/
theorem fadot_hot_family (hF : ColdFamily K K') {B : ℝ} (hB : 0 < B) :
    ∃ β₁ : ℝ, ∀ β₀ ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ∀ x ≥ aR β₀ (mZero K K' β₀ ν) + 20 * B * log (Pstar (mZero K K' β₀ ν).2.2.2.1) /
          Pstar (mZero K K' β₀ ν).2.2.2.1,
        |x * (β₀ * deriv (fun β => asmF' K K' β ν (mZero K K' β ν) x) β₀)| ≤
          2000000 * Pstar (mZero K K' β₀ ν).2.2.2.1 ^ 3 *
            Pstar (mZero K K' β₀ ν).2.2.2.1 ^ (-B) * (1 + x) ^ 3 := by
  obtain ⟨βh, hhot⟩ := hot_profile_family hF hB
  obtain ⟨βd, hdot⟩ := hot_fdot_family hF hB
  obtain ⟨β6, h6⟩ := profile_H6 hF
  obtain ⟨βp, -, hPt⟩ := fam_point hF
  obtain ⟨βt, -, hT⟩ := flux_f_tail_named hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  refine ⟨max (max (max βh βd) (max β6 βp)) (max βt (max βZ βA)), fun β₀ hβ₀ ν hν x hx => ?_⟩
  have h1 := le_of_max_le_left hβ₀
  have h2 := le_of_max_le_right hβ₀
  have bh := le_of_max_le_left (le_of_max_le_left h1)
  have bd := le_of_max_le_right (le_of_max_le_left h1)
  have b6 := le_of_max_le_left (le_of_max_le_right h1)
  have bp := le_of_max_le_right (le_of_max_le_right h1)
  have bt := le_of_max_le_left h2
  have bZ := le_of_max_le_left (le_of_max_le_right h2)
  have bA := le_of_max_le_right (le_of_max_le_right h2)
  obtain ⟨hy, hy0⟩ := hZ β₀ bZ ν hν
  have F := hA β₀ bA ν hν _ hy hy0
  obtain ⟨hμa, hpt⟩ := hhot β₀ bh ν hν
  have hdotpt := hdot β₀ bd ν hν
  obtain ⟨-, -, -, hA1, hA2, -, hμ5, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hPt β₀ bp ν hν
  have hμ5' : |β₀ * deriv (famMu K K' ν) β₀| ≤
      5 * mMu K ν (mZero K K' β₀ ν).2.2.2.1 (mZero K K' β₀ ν).2.2.1 := hμ5
  obtain ⟨Ψ, hΨ, hIΨ, hder⟩ := hT β₀ bt ν hν
  set y := mZero K K' β₀ ν with hydef
  set a := y.2.2.2.1 with hadef
  set P := Pstar a with hPdef
  set μ := mMu K ν a y.2.2.1 with hμdef
  set xh := aR β₀ y + 20 * B * log P / P with hxhdef
  have hP0 : 0 < P := F.Pb_pos
  have hP8 : 10 ^ 8 ≤ P := F.hPb
  have hP1 : 1 ≤ P := by linarith
  have ha : 50000 ≤ a := F.ha
  obtain ⟨hμ0, hμ4⟩ := F.hμ
  have hμa4 : μ ≤ a / 4 := by linarith
  have hν1 : 1 / 2 ≤ ν := hν.1
  have hν2 : ν ≤ 1 := hν.2
  have hcut : 0 ≤ 20 * B * log P / P := by
    have : 0 ≤ log P := Real.log_nonneg hP1
    positivity
  have hxh1 : 1 ≤ xh := by have := F.hR1; rw [hxhdef]; linarith
  have hx1 : 1 ≤ x := le_trans hxh1 hx
  set Q := P ^ (-B) with hQdef
  have hQ0 : 0 ≤ Q := (rpow_pos_of_pos hP0 _).le
  have hα1 : μ / a ≤ 1 := by linarith
  have hfQ : ∀ t ≥ xh, asmF K K' β₀ ν y t ≤ Q * (1 + t) := by
    intro t ht
    obtain ⟨hf, -, -, -⟩ := hpt t ht
    have ht1 : 1 ≤ 1 + t := by linarith
    have h3 : (1 + t) ^ (μ / a) ≤ (1 + t) ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le ht1 hα1
    rw [rpow_one] at h3
    exact hf.trans (mul_le_mul_of_nonneg_left h3 hQ0)
  have hfd := hder x (by linarith)
  rw [hfd.deriv]
  have hint : β₀ * ∫ t in Ioi x, gw (a / ν) t * Ψ t =
      ∫ t in Ioi x, gw (a / ν) t * (β₀ * Ψ t) := by
    rw [← integral_const_mul]; congr 1; ext t; ring
  obtain ⟨-, hfpx, -, -⟩ := hpt x hx
  refine fadot_hot_core (a := a) (ν := ν) (P := P) (Q := Q) (x := x)
    (A' := β₀ * deriv (famA K K' ν) β₀) (fpx := asmF' K K' β₀ ν y x) (fx := asmF K K' β₀ ν y x)
    (Ψ := fun t => β₀ * Ψ t) ha hP1 hQ0 hν1 hν2 hx1 (by linarith) hA2
    (F.fpos x (by linarith)).le (hfQ x hx) hfpx ?_ ?_ ?_
  · rw [← hint]; ring
  · have h0 : IntegrableOn (fun t => β₀ * (gw (a / ν) t * Ψ t)) (Ioi x) :=
      (hIΨ.mono_set (Ioi_subset_Ioi (by linarith : (0 : ℝ) ≤ x))).const_mul β₀
    exact h0.congr_fun (fun t _ => by ring) measurableSet_Ioi
  · intro t ht
    have htx : xh ≤ t := le_trans hx (le_of_lt ht)
    have ht1 : 1 ≤ t := le_trans hx1 (le_of_lt ht)
    have ht0 : 0 ≤ t := by linarith
    obtain ⟨hft, -, -, hEt⟩ := hpt t htx
    obtain ⟨fd, hfd', hfdb, -⟩ := hdotpt t htx
    obtain ⟨wd, fd2, rd, -, -, hrd, -, h1t, -, -⟩ := h6 β₀ b6 ν hν t ht0
    have hrd' : HasDerivAt (fun β => profR K K' ν β t) rd β₀ := hrd
    have hfd'' : HasDerivAt (fun β => profF K K' ν β t) fd β₀ := hfd'
    have hrb := (h1t ht1).2
    have hr_eq : profR K K' ν β₀ t = 1 / ν * exp (asmW K K' β₀ ν y t) * asmF K K' β₀ ν y t := rfl
    have hf_eq : profF K K' ν β₀ t = asmF K K' β₀ ν y t := rfl
    have hf0 := F.fpos t ht0
    have hν0 : 0 < ν := by linarith
    have hr0 : 0 ≤ profR K K' ν β₀ t := by rw [hr_eq]; positivity
    have htr : t ^ 2 * profR K K' ν β₀ t ≤ 12 * P ^ 2 * profF K K' ν β₀ t := by
      rw [hr_eq, hf_eq]
      have hE2 : t ^ 2 * exp (asmW K K' β₀ ν y t) ≤ 6 * P ^ 2 := by
        have := mul_le_mul_of_nonneg_left hEt (by positivity : (0 : ℝ) ≤ t ^ 2)
        rwa [mul_div_cancel₀ _ (by positivity)] at this
      have hνi : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith
      calc t ^ 2 * (1 / ν * exp (asmW K K' β₀ ν y t) * asmF K K' β₀ ν y t) =
            1 / ν * (t ^ 2 * exp (asmW K K' β₀ ν y t)) * asmF K K' β₀ ν y t := by ring
        _ ≤ 2 * (6 * P ^ 2) * asmF K K' β₀ ν y t :=
            mul_le_mul_of_nonneg_right (mul_le_mul hνi hE2 (by positivity) (by norm_num)) hf0.le
        _ = 12 * P ^ 2 * asmF K K' β₀ ν y t := by ring
    have hR : |β₀ * deriv (fun β => profR K K' ν β t) β₀| ≤
        30600 * P * (1 + t) * profR K K' ν β₀ t := by
      rw [hrd'.deriv]; exact hrb
    have hFb : |β₀ * deriv (fun β => profF K K' ν β t) β₀| ≤ 100000 * Q * P * (1 + t) ^ 2 := by
      rw [hfd''.deriv]
      refine hfdb.trans ?_
      have e1 : P ^ (1 - B) = P * Q := by
        rw [hQdef, sub_eq_add_neg, rpow_add hP0, rpow_one]
      have h3 : (1 + t) ^ (1 + μ / a) ≤ (1 + t) ^ (2 : ℝ) :=
        rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      rw [rpow_two] at h3
      rw [e1]
      have : 0 ≤ P * Q := by positivity
      calc 100000 * (P * Q) * (1 + t) ^ (1 + μ / a) ≤ 100000 * (P * Q) * (1 + t) ^ 2 :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 100000 * Q * P * (1 + t) ^ 2 := by ring
    have hfQt : profF K K' ν β₀ t ≤ Q * (1 + t) := hfQ t htx
    have e : β₀ * Ψ t = -(β₀ * deriv (famA K K' ν) β₀ / ν * t ^ 2 / 2) *
        (profR K K' ν β₀ t - μ * profF K K' ν β₀ t / ν) +
        (β₀ * deriv (fun β => profR K K' ν β t) β₀ -
          ((β₀ * deriv (famMu K K' ν) β₀) * profF K K' ν β₀ t +
            μ * (β₀ * deriv (fun β => profF K K' ν β t) β₀)) / ν) := by
      rw [hΨ t]; ring
    show |β₀ * Ψ t| ≤ _
    rw [e]
    exact psi_hot_bound (by linarith) hP1 hQ0 hν1 hμ0.le hμa4 ht1 hr0 (by rw [hf_eq]; exact hf0.le)
      (by linarith) hA2 htr hR hμ5' hFb hfQt

/-- **The prepared norm of a column divided by `P²`** from its Gaussian norm `≤ A₀P`, its
supremum on `[0, 3]` `≤ S₀P²` and its weighted hot tail `≤ T₀P²P^{-H}`. -/
lemma prepNorm_col_le {a P H J Kc A0 S0 T0 : ℝ} {u v : ℝ → ℝ} (hP : 1 ≤ P) (hA0 : 0 ≤ A0)
    (hX : √(∫ x in Ioi 0, (u x ^ 2 + v x ^ 2) * gw a x) ≤ A0 * P)
    (hS : ∀ x ∈ Icc (0 : ℝ) 3, |u x| + |v x| ≤ S0 * P ^ 2)
    (hT : ∀ x ≥ 1 + (Kc * log P - innerC0) / P, (1 + x) ^ (-J) * |u x| ≤ T0 * P ^ 2 * P ^ (-H)) :
    prepNorm a P H J Kc (fun x => u x / P ^ 2) (fun x => v x / P ^ 2) ≤ A0 + S0 + T0 := by
  have hP0 : 0 < P := by linarith
  have hP2 : 0 < P ^ 2 := by positivity
  refine (prepNorm_le (A := A0 * P / P ^ 2) (S := S0) (T := T0 * P ^ (-H)) hP0.le ?_ ?_ ?_).trans ?_
  · rw [sqrt_integral_div_sq hP2]
    exact div_le_div_of_nonneg_right hX hP2.le
  · intro x hx
    rw [abs_div, abs_div, abs_of_pos hP2, ← add_div, div_le_iff₀ hP2]
    exact hS x hx
  · intro x hx
    rw [abs_div, abs_of_pos hP2, mul_div_assoc', div_le_iff₀ hP2]
    have := hT x hx
    linarith
  · have hsP : √P ≤ P := by
      rw [Real.sqrt_le_left hP0.le]; nlinarith
    have h1 : √P * (A0 * P / P ^ 2) ≤ A0 := by
      have e : √P * (A0 * P / P ^ 2) = A0 * (√P / P) := by field_simp
      rw [e]
      exact mul_le_of_le_one_right hA0 (by rw [div_le_one hP0]; exact hsP)
    have h2 : P ^ H * (T0 * P ^ (-H)) = T0 := by
      rw [Real.rpow_neg hP0.le]
      have : P ^ H ≠ 0 := (Real.rpow_pos_of_pos hP0 H).ne'
      field_simp
    linarith

set_option maxHeartbeats 80000000 in
/-- **Theorem `geomprepv4:theorem`, `(geomprepv4:prepared)`, for the constructed family**: for
`H ≥ 0`, `J ≥ 3` and a hot cut `K ≥ 20(H + 3) + 6`, with the concrete prepared norm
`prepNorm` (`P = P_*(a)`), `‖DF_a/P²‖_𝒢`, `‖DG/P²‖_𝒢` and `‖Ḟ_a/P²‖_𝒢` are `≤ Ca⁸`, where
`DF_a = x(F_a)'`, `DG = -x∂_x(Ṡ + (ȧ/2a)F_a)` and `Ḟ_a = β∂_β(-xf', -xw' - 2)`. -/
theorem geomprep_family (hF : ColdFamily K K') {H J Kc : ℝ} (hH : 0 ≤ H) (hJ : 3 ≤ J)
    (hK : 20 * (H + 3) + 6 ≤ Kc) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ β₁ : ℝ, ∀ β₀ ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      prepNorm (mZero K K' β₀ ν).2.2.2.1 (Pstar (mZero K K' β₀ ν).2.2.2.1) H J Kc
          (fun x => x * deriv (fun t => t * asmF' K K' β₀ ν (mZero K K' β₀ ν) t) x /
            Pstar (mZero K K' β₀ ν).2.2.2.1 ^ 2)
          (fun x => x * deriv (fun t => t * asmW' K K' β₀ ν (mZero K K' β₀ ν) t + 2) x /
            Pstar (mZero K K' β₀ ν).2.2.2.1 ^ 2) ≤ C * (mZero K K' β₀ ν).2.2.2.1 ^ 8 ∧
      prepNorm (mZero K K' β₀ ν).2.2.2.1 (Pstar (mZero K K' β₀ ν).2.2.2.1) H J Kc
          (fun x => -x * deriv (fun x => β₀ * deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀ +
            β₀ * deriv (famA K K' ν) β₀ / (2 * famA K K' ν β₀) *
              -(x * asmF' K K' β₀ ν (mZero K K' β₀ ν) x)) x / Pstar (mZero K K' β₀ ν).2.2.2.1 ^ 2)
          (fun x => -x * deriv (fun x => β₀ * deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) β₀ +
            β₀ * deriv (famA K K' ν) β₀ / (2 * famA K K' ν β₀) *
              (-(x * asmW' K K' β₀ ν (mZero K K' β₀ ν) x) - 2)) x /
                Pstar (mZero K K' β₀ ν).2.2.2.1 ^ 2) ≤ C * (mZero K K' β₀ ν).2.2.2.1 ^ 8 ∧
      prepNorm (mZero K K' β₀ ν).2.2.2.1 (Pstar (mZero K K' β₀ ν).2.2.2.1) H J Kc
          (fun x => -(x * (β₀ * deriv (fun β => asmF' K K' β ν (mZero K K' β ν) x) β₀)) /
            Pstar (mZero K K' β₀ ν).2.2.2.1 ^ 2)
          (fun x => -(x * (β₀ * deriv (fun β => asmW' K K' β ν (mZero K K' β ν) x) β₀)) /
            Pstar (mZero K K' β₀ ν).2.2.2.1 ^ 2) ≤ C * (mZero K K' β₀ ν).2.2.2.1 ^ 8 := by
  have hB : (0 : ℝ) < H + 3 := by linarith
  obtain ⟨CD, hCD, βD, hDF⟩ := DFa_family hF
  obtain ⟨C₇, hC₇, β7, -, hH7⟩ := H7_family hF
  obtain ⟨βq, hDq⟩ := DFa_pointwise_family hF hB
  obtain ⟨βf, hFd⟩ := fadot_hot_family hF hB
  obtain ⟨βh, hhot⟩ := hot_profile_family hF hB
  obtain ⟨βx, -, hfx⟩ := fuel_dot_xderiv hF
  obtain ⟨βt, -, htx⟩ := thermal_dot_xderiv hF
  obtain ⟨βp, -, hPt⟩ := fam_point hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  refine ⟨CD + 3 * C₇ + 5000000 + 12100, by positivity,
    max (max (max βD β7) (max βq βf)) (max (max βh βx) (max βt (max βp (max βZ βA)))),
    fun β₀ hβ₀ ν hν => ?_⟩
  have h1 := le_of_max_le_left hβ₀
  have h2 := le_of_max_le_right hβ₀
  have bD := le_of_max_le_left (le_of_max_le_left h1)
  have b7 := le_of_max_le_right (le_of_max_le_left h1)
  have bq := le_of_max_le_left (le_of_max_le_right h1)
  have bf := le_of_max_le_right (le_of_max_le_right h1)
  have bh := le_of_max_le_left (le_of_max_le_left h2)
  have bx := le_of_max_le_right (le_of_max_le_left h2)
  have h3 := le_of_max_le_right h2
  have bt := le_of_max_le_left h3
  have h4 := le_of_max_le_right h3
  have bp := le_of_max_le_left h4
  have h5 := le_of_max_le_right h4
  have bZ := le_of_max_le_left h5
  have bA := le_of_max_le_right h5
  obtain ⟨hy, hy0⟩ := hZ β₀ bZ ν hν
  have F := hA β₀ bA ν hν _ hy hy0
  obtain ⟨-, hDFX⟩ := hDF β₀ bD ν hν
  obtain ⟨h7s, -, h7F, -, h7G⟩ := hH7 β₀ b7 ν hν
  obtain ⟨hDs, hDh⟩ := hDq β₀ bq ν hν
  have hFdh := hFd β₀ bf ν hν
  obtain ⟨-, hpt⟩ := hhot β₀ bh ν hν
  obtain ⟨-, -, -, hA1, hA2, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hPt β₀ bp ν hν
  have hfx' := hfx β₀ bx ν hν
  have htx' := htx β₀ bt ν hν
  -- unify the two names of `a`
  have h7s' : ∀ x ∈ Icc (0 : ℝ) 3,
      |x * (β₀ * deriv (fun β => asmF' K K' β ν (mZero K K' β ν) x) β₀)| +
        |x * (β₀ * deriv (fun β => asmW' K K' β ν (mZero K K' β ν) x) β₀)| ≤
      C₇ * (mZero K K' β₀ ν).2.2.2.1 ^ 7 * Pstar (mZero K K' β₀ ν).2.2.2.1 := h7s
  have h7F' : √(∫ x in Ioi 0,
      ((x * (β₀ * deriv (fun β => asmF' K K' β ν (mZero K K' β ν) x) β₀)) ^ 2 +
        (x * (β₀ * deriv (fun β => asmW' K K' β ν (mZero K K' β ν) x) β₀)) ^ 2) *
        gw (mZero K K' β₀ ν).2.2.2.1 x) ≤
      C₇ * (mZero K K' β₀ ν).2.2.2.1 ^ 7 * Pstar (mZero K K' β₀ ν).2.2.2.1 := h7F
  have h7G' : √(∫ x in Ioi 0,
      ((-x * deriv (fun x => β₀ * deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀ +
          β₀ * deriv (famA K K' ν) β₀ / (2 * famA K K' ν β₀) *
            -(x * asmF' K K' β₀ ν (mZero K K' β₀ ν) x)) x) ^ 2 +
        (-x * deriv (fun x => β₀ * deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) β₀ +
          β₀ * deriv (famA K K' ν) β₀ / (2 * famA K K' ν β₀) *
            (-(x * asmW' K K' β₀ ν (mZero K K' β₀ ν) x) - 2)) x) ^ 2) *
        gw (mZero K K' β₀ ν).2.2.2.1 x) ≤
      C₇ * (mZero K K' β₀ ν).2.2.2.1 ^ 7 * Pstar (mZero K K' β₀ ν).2.2.2.1 := h7G
  have hc_def : β₀ * deriv (famA K K' ν) β₀ / (2 * famA K K' ν β₀) =
      β₀ * deriv (famA K K' ν) β₀ / (2 * (mZero K K' β₀ ν).2.2.2.1) := rfl
  rw [hc_def] at h7G' ⊢
  set y := mZero K K' β₀ ν with hydef
  set a := y.2.2.2.1 with hadef
  set P := Pstar a with hPdef
  set c := β₀ * deriv (famA K K' ν) β₀ / (2 * a) with hcdef
  have hP0 : 0 < P := F.Pb_pos
  have hP8 : 10 ^ 8 ≤ P := F.hPb
  have hP1 : 1 ≤ P := by linarith
  have ha : 50000 ≤ a := F.ha
  have ha1 : 1 ≤ a := by linarith
  have hβ0 : 0 < β₀ := F.hβ
  have hc0 : 0 ≤ c := div_nonneg (by linarith) (by positivity)
  have hc1 : c ≤ 1 := by rw [hcdef, div_le_one (by positivity)]; linarith
  -- powers of `a`
  have ha7 : a ^ 7 ≤ a ^ 8 := pow_le_pow_right₀ ha1 (by norm_num)
  have ha8 : a ≤ a ^ 8 := le_self_pow₀ ha1 (by norm_num)
  have ha81 : 1 ≤ a ^ 8 := one_le_pow₀ ha1
  -- the hot cut
  have hlogP : 0 ≤ log P := Real.log_nonneg hP1
  have hPβ : β₀ ≤ P := by
    have h := (abs_le.mp F.hPβ).1
    nlinarith
  have hlogβP : log β₀ ≤ log P := Real.log_le_log hβ0 hPβ
  have hcut : ∀ x ≥ 1 + (Kc * log P - innerC0) / P,
      x ≥ aR β₀ y + 20 * (H + 3) * log P / P := by
    intro x hx
    have hR := F.hηR
    have hRe : aR β₀ y = 1 + (cutZ β₀ - innerC0) / P := by
      field_simp; linarith
    have hZ6 : cutZ β₀ = 6 * log β₀ := rfl
    have h1 : aR β₀ y + 20 * (H + 3) * log P / P ≤ 1 + (Kc * log P - innerC0) / P := by
      rw [hRe, hZ6]
      have h2 : (6 * log β₀ - innerC0) / P + 20 * (H + 3) * log P / P =
          (6 * log β₀ - innerC0 + 20 * (H + 3) * log P) / P := by ring
      have h3 : 6 * log β₀ - innerC0 + 20 * (H + 3) * log P ≤ Kc * log P - innerC0 := by
        have := mul_le_mul_of_nonneg_right hK hlogP
        nlinarith
      have h4 := div_le_div_of_nonneg_right h3 hP0.le
      linarith
    linarith
  have hxcut1 : ∀ x ≥ 1 + (Kc * log P - innerC0) / P, 1 ≤ x := by
    intro x hx
    have := hcut x hx
    have : 1 ≤ aR β₀ y := F.hR1
    have : 0 ≤ 20 * (H + 3) * log P / P := by positivity
    linarith
  -- the cutoff weights
  have hJw : ∀ x : ℝ, 0 ≤ x → (1 + x) ^ (-J) * (1 + x) ^ 3 ≤ 1 := by
    intro x hx
    have e : (1 + x) ^ (3 : ℕ) = (1 + x) ^ (3 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
    rw [e, ← Real.rpow_add (by linarith)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hJ0 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (1 + x) ^ (-J) := fun x hx => Real.rpow_nonneg (by linarith) _
  have hQ : P ^ (-(H + 3)) = P ^ (-H) / P ^ 3 := by
    have h3 : P ^ (3 : ℝ) = P ^ 3 := by exact_mod_cast Real.rpow_natCast P 3
    rw [show -(H + 3) = -H + -3 by ring, Real.rpow_add hP0, Real.rpow_neg hP0.le (3 : ℝ), h3,
      div_eq_mul_inv]
  have hPH0 : 0 < P ^ (-H) := Real.rpow_pos_of_pos hP0 _
  -- the hot bound for `f`
  have hfQ : ∀ x ≥ 1 + (Kc * log P - innerC0) / P,
      asmF K K' β₀ ν y x ≤ P ^ (-H) / P ^ 3 * (1 + x) := by
    intro x hx
    obtain ⟨hf, -, -, -⟩ := hpt x (hcut x hx)
    have hx1 := hxcut1 x hx
    have hα1 : mMu K ν a y.2.2.1 / a ≤ 1 := by
      have := F.hμ; rw [div_le_one (by linarith)]; linarith [this.2]
    have h3 : (1 + x) ^ (mMu K ν a y.2.2.1 / a) ≤ (1 + x) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hα1
    rw [Real.rpow_one] at h3
    rw [← hQ]
    exact hf.trans (mul_le_mul_of_nonneg_left h3 (Real.rpow_pos_of_pos hP0 _).le)
  -- the column `DG` through `Ḟ_a` and `DF_a`
  have hDG : ∀ x, 0 ≤ x →
      |-x * deriv (fun x => β₀ * deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀ +
          c * -(x * asmF' K K' β₀ ν y x)) x| ≤
        |x * (β₀ * deriv (fun β => asmF' K K' β ν (mZero K K' β ν) x) β₀)| +
          |x * deriv (fun t => t * asmF' K K' β₀ ν y t) x| ∧
      |-x * deriv (fun x => β₀ * deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) β₀ +
          c * (-(x * asmW' K K' β₀ ν y x) - 2)) x| ≤
        |x * (β₀ * deriv (fun β => asmW' K K' β ν (mZero K K' β ν) x) β₀)| +
          |x * deriv (fun t => t * asmW' K K' β₀ ν y t + 2) x| := by
    intro x hx
    rcases hx.lt_or_eq with hx0 | hx0
    · have hode := F.ode x hx
      have hxf : HasDerivAt (fun t => t * asmF' K K' β₀ ν y t)
          (deriv (fun t => t * asmF' K K' β₀ ν y t) x) x :=
        ((hasDerivAt_id' x).mul hode.2.1).differentiableAt.hasDerivAt
      have hxw : HasDerivAt (fun t => t * asmW' K K' β₀ ν y t)
          (deriv (fun t => t * asmW' K K' β₀ ν y t + 2) x) x := by
        rw [deriv_add_const]
        exact ((hasDerivAt_id' x).mul hode.2.2.2).differentiableAt.hasDerivAt
      have e1 : deriv (fun x => β₀ * deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀ +
          c * -(x * asmF' K K' β₀ ν y x)) x =
          β₀ * deriv (fun β => asmF' K K' β ν (mZero K K' β ν) x) β₀ +
            c * -deriv (fun t => t * asmF' K K' β₀ ν y t) x :=
        ((((hfx' x hx0).const_mul β₀).add (hxf.neg.const_mul c))).deriv
      have e2 : deriv (fun x => β₀ * deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) β₀ +
          c * (-(x * asmW' K K' β₀ ν y x) - 2)) x =
          β₀ * deriv (fun β => asmW' K K' β ν (mZero K K' β ν) x) β₀ +
            c * -deriv (fun t => t * asmW' K K' β₀ ν y t + 2) x :=
        ((((htx' x hx0).const_mul β₀).add ((hxw.neg.sub_const 2).const_mul c))).deriv
      constructor
      · rw [e1]
        have e : -x * (β₀ * deriv (fun β => asmF' K K' β ν (mZero K K' β ν) x) β₀ +
            c * -deriv (fun t => t * asmF' K K' β₀ ν y t) x) =
            -(x * (β₀ * deriv (fun β => asmF' K K' β ν (mZero K K' β ν) x) β₀)) +
              c * (x * deriv (fun t => t * asmF' K K' β₀ ν y t) x) := by ring
        rw [e]
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg]
        have hcx : |c * (x * deriv (fun t => t * asmF' K K' β₀ ν y t) x)| ≤
            |x * deriv (fun t => t * asmF' K K' β₀ ν y t) x| := by
          rw [abs_mul, abs_of_nonneg hc0]; exact mul_le_of_le_one_left (abs_nonneg _) hc1
        linarith
      · rw [e2]
        have e : -x * (β₀ * deriv (fun β => asmW' K K' β ν (mZero K K' β ν) x) β₀ +
            c * -deriv (fun t => t * asmW' K K' β₀ ν y t + 2) x) =
            -(x * (β₀ * deriv (fun β => asmW' K K' β ν (mZero K K' β ν) x) β₀)) +
              c * (x * deriv (fun t => t * asmW' K K' β₀ ν y t + 2) x) := by ring
        rw [e]
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg]
        have hcx : |c * (x * deriv (fun t => t * asmW' K K' β₀ ν y t + 2) x)| ≤
            |x * deriv (fun t => t * asmW' K K' β₀ ν y t + 2) x| := by
          rw [abs_mul, abs_of_nonneg hc0]; exact mul_le_of_le_one_left (abs_nonneg _) hc1
        linarith
    · subst hx0
      simp
  -- the tails
  have hTDF : ∀ x ≥ 1 + (Kc * log P - innerC0) / P,
      |x * deriv (fun t => t * asmF' K K' β₀ ν y t) x| ≤ 28 * a * P ^ 2 * P ^ (-H) / P ^ 3 *
        (1 + x) ^ 3 := by
    intro x hx
    have hx1 := hxcut1 x hx
    refine (hDh x (hcut x hx)).trans ?_
    have h3 := hfQ x hx
    calc 28 * a * P ^ 2 * (1 + x) ^ 2 * asmF K K' β₀ ν y x ≤
          28 * a * P ^ 2 * (1 + x) ^ 2 * (P ^ (-H) / P ^ 3 * (1 + x)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 28 * a * P ^ 2 * P ^ (-H) / P ^ 3 * (1 + x) ^ 3 := by ring
  have hTFd : ∀ x ≥ 1 + (Kc * log P - innerC0) / P,
      |x * (β₀ * deriv (fun β => asmF' K K' β ν (mZero K K' β ν) x) β₀)| ≤
        2000000 * P ^ (-H) * (1 + x) ^ 3 := by
    intro x hx
    refine (hFdh x (hcut x hx)).trans (le_of_eq ?_)
    rw [hQ]; field_simp
  have hw3 : ∀ x ≥ 1 + (Kc * log P - innerC0) / P, ∀ M : ℝ, 0 ≤ M →
      (1 + x) ^ (-J) * (M * (1 + x) ^ 3) ≤ M := by
    intro x hx M hM
    have hx0 : 0 ≤ x := by linarith [hxcut1 x hx]
    have := hJw x hx0
    calc (1 + x) ^ (-J) * (M * (1 + x) ^ 3) = M * ((1 + x) ^ (-J) * (1 + x) ^ 3) := by ring
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left this hM
      _ = M := mul_one M
  have hPinv : P ^ (-H) / P ^ 3 ≤ P ^ (-H) := div_le_self hPH0.le (one_le_pow₀ hP1)
  have hPinv2 : P ^ (-H) ≤ P ^ 2 * P ^ (-H) := le_mul_of_one_le_left hPH0.le (one_le_pow₀ hP1)
  refine ⟨?_, ?_, ?_⟩
  · -- `DF_a`
    refine (prepNorm_col_le (A0 := CD * a ^ 7) (S0 := 6000 * a) (T0 := 28 * a) hP1 (by positivity)
      ?_ ?_ ?_).trans ?_
    · have := hDFX; linarith
    · intro x hx; have := hDs x hx; linarith
    · intro x hx
      have h1 := hTDF x hx
      have h2 := hw3 x hx (28 * a * P ^ 2 * P ^ (-H) / P ^ 3) (by positivity)
      have h3 : 28 * a * P ^ 2 * P ^ (-H) / P ^ 3 ≤ 28 * a * P ^ 2 * P ^ (-H) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (div_le_self hPH0.le (one_le_pow₀ hP1)) (by positivity)
      have hx0 : 0 ≤ x := by linarith [hxcut1 x hx]
      calc (1 + x) ^ (-J) * |x * deriv (fun t => t * asmF' K K' β₀ ν y t) x| ≤
            (1 + x) ^ (-J) * (28 * a * P ^ 2 * P ^ (-H) / P ^ 3 * (1 + x) ^ 3) :=
            mul_le_mul_of_nonneg_left h1 (hJ0 x hx0)
        _ ≤ 28 * a * P ^ 2 * P ^ (-H) / P ^ 3 := h2
        _ ≤ 28 * a * P ^ 2 * P ^ (-H) := h3
    · have : CD * a ^ 7 ≤ CD * a ^ 8 := mul_le_mul_of_nonneg_left ha7 hCD
      nlinarith
  · -- `DG`
    refine (prepNorm_col_le (A0 := C₇ * a ^ 7) (S0 := C₇ * a ^ 7 + 6000 * a)
      (T0 := 2000000 + 28 * a) hP1 (by positivity) ?_ ?_ ?_).trans ?_
    · have := h7G'; linarith
    · intro x hx
      obtain ⟨g1, g2⟩ := hDG x hx.1
      have s1 := h7s' x hx
      have s2 := hDs x hx
      have hC7P : C₇ * a ^ 7 * P ≤ C₇ * a ^ 7 * P ^ 2 :=
        mul_le_mul_of_nonneg_left (le_self_pow₀ hP1 (by norm_num)) (by positivity)
      nlinarith
    · intro x hx
      have hx0 : 0 ≤ x := by linarith [hxcut1 x hx]
      have g1 := (hDG x hx0).1
      have k1 := hTFd x hx
      have k2 := hTDF x hx
      have hsum : |-x * deriv (fun x => β₀ * deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀ +
          c * -(x * asmF' K K' β₀ ν y x)) x| ≤
          (2000000 * P ^ (-H) + 28 * a * P ^ 2 * P ^ (-H) / P ^ 3) * (1 + x) ^ 3 := by
        nlinarith
      have h2 := hw3 x hx (2000000 * P ^ (-H) + 28 * a * P ^ 2 * P ^ (-H) / P ^ 3) (by positivity)
      have h3 : 2000000 * P ^ (-H) + 28 * a * P ^ 2 * P ^ (-H) / P ^ 3 ≤
          (2000000 + 28 * a) * P ^ 2 * P ^ (-H) := by
        have e1 : 28 * a * P ^ 2 * P ^ (-H) / P ^ 3 = 28 * a * P ^ 2 * (P ^ (-H) / P ^ 3) := by ring
        rw [e1]
        have h4 : 28 * a * P ^ 2 * (P ^ (-H) / P ^ 3) ≤ 28 * a * P ^ 2 * P ^ (-H) :=
          mul_le_mul_of_nonneg_left hPinv (by positivity)
        have h5 : 2000000 * P ^ (-H) ≤ 2000000 * (P ^ 2 * P ^ (-H)) :=
          mul_le_mul_of_nonneg_left hPinv2 (by norm_num)
        nlinarith
      calc (1 + x) ^ (-J) * |-x * deriv (fun x => β₀ * deriv (fun β => asmF K K' β ν
            (mZero K K' β ν) x) β₀ + c * -(x * asmF' K K' β₀ ν y x)) x| ≤
            (1 + x) ^ (-J) * ((2000000 * P ^ (-H) + 28 * a * P ^ 2 * P ^ (-H) / P ^ 3) *
              (1 + x) ^ 3) := mul_le_mul_of_nonneg_left hsum (hJ0 x hx0)
        _ ≤ 2000000 * P ^ (-H) + 28 * a * P ^ 2 * P ^ (-H) / P ^ 3 := h2
        _ ≤ (2000000 + 28 * a) * P ^ 2 * P ^ (-H) := h3
    · have : C₇ * a ^ 7 ≤ C₇ * a ^ 8 := mul_le_mul_of_nonneg_left ha7 hC₇
      nlinarith
  · -- `Ḟ_a`
    refine (prepNorm_col_le (A0 := C₇ * a ^ 7) (S0 := C₇ * a ^ 7) (T0 := 2000000) hP1
      (by positivity) ?_ ?_ ?_).trans ?_
    · simp only [neg_sq]; exact h7F'
    · intro x hx
      rw [abs_neg, abs_neg]
      have s1 := h7s' x hx
      have hC7P : C₇ * a ^ 7 * P ≤ C₇ * a ^ 7 * P ^ 2 :=
        mul_le_mul_of_nonneg_left (le_self_pow₀ hP1 (by norm_num)) (by positivity)
      linarith
    · intro x hx
      have hx0 : 0 ≤ x := by linarith [hxcut1 x hx]
      rw [abs_neg]
      have k1 := hTFd x hx
      have h2 := hw3 x hx (2000000 * P ^ (-H)) (by positivity)
      calc (1 + x) ^ (-J) * |x * (β₀ * deriv (fun β => asmF' K K' β ν (mZero K K' β ν) x) β₀)| ≤
            (1 + x) ^ (-J) * (2000000 * P ^ (-H) * (1 + x) ^ 3) :=
            mul_le_mul_of_nonneg_left k1 (hJ0 x hx0)
        _ ≤ 2000000 * P ^ (-H) := h2
        _ ≤ 2000000 * P ^ 2 * P ^ (-H) := by nlinarith
    · have : C₇ * a ^ 7 ≤ C₇ * a ^ 8 := mul_le_mul_of_nonneg_left ha7 hC₇
      nlinarith

end ThermoBlowup
