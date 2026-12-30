/-
# Theorem `assemblev3:theorem`, Step 6: the parameter bounds on the hot half-line

At a fixed physical point `ξ > R̂` (the hot region of the cut `Ẑ = 6 log(β₀e^{1/24})`), the profile
of the matching zero is the hot solution of the cut `Ẑ` at the recut parameters (`recut_zero`).
In the fixed coordinate `y = ξ - R`, `w(R + y) = W(y) + ∫₀^y τ` and `f(R + y) = A e^{-∫₀^y ρ}`
(`hot_y_system`); the parameter derivatives are uniform in `y` (`hot_region_C1_sharp`,
`ud_freeW`), and passing to fixed `ξ` adds `-Ṙ∂_y` (`UDeriv.hasDerivAt_curve`). With
`|W_j| ≤ 5H`, `x²|τ_j| ≤ CZb_*H`, `x|ρ_j| ≤ 1000PH`, `|Ȧ/A| ≤ (Z + 2)H`, `|w'| ≤ 3`,
`|ρ| ≤ 5P/x`, `|Ṙ| ≤ (Z + |c₀|)|ȧ|/P`, along the rescaled curve `r ↦ β₀ + β₀r/4`:
`|βẇ| ≤ C` and `|βḟ| ≤ C[Z + P(ξ - R)]f = C ζ f`, `ζ = c₀ + P_b(ξ - 1) ≥ Ẑ`
(`assemblev3:parameter-functions`, Step 6).
-/
import ThermoBlowup.ParamCold
import ThermoBlowup.HotC1Sharp

open Real Set Filter Topology Metric MeasureTheory

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- `∫₀^y (R + u)⁻² du ≤ 1/R`. -/
lemma integral_inv_sq_le {R y : ℝ} (hR : 0 < R) (hy : 0 ≤ y) :
    ∫ u in (0 : ℝ)..y, 1 / (R + u) ^ 2 ≤ 1 / R := by
  have hd : ∀ u ∈ uIcc (0 : ℝ) y, HasDerivAt (fun u => -(R + u)⁻¹) (1 / (R + u) ^ 2) u := by
    intro u hu
    rw [uIcc_of_le hy] at hu
    have h0 : R + u ≠ 0 := by have := hu.1; positivity
    have h := (((hasDerivAt_id u).const_add R).inv h0).neg
    refine h.congr_deriv ?_
    simp only [id]
    field_simp
  have hc : ContinuousOn (fun u => 1 / (R + u) ^ 2) (uIcc 0 y) := by
    rw [uIcc_of_le hy]
    intro u hu
    have h0 : (R + u) ^ 2 ≠ 0 := by have := hu.1; positivity
    exact (continuousAt_const.div ((continuousAt_const.add continuousAt_id).pow 2)
      h0).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable)]
  have h1 : 0 < R + y := by linarith
  have h2 : 0 ≤ (R + y)⁻¹ := (inv_pos.mpr h1).le
  simp only [add_zero]
  rw [one_div]
  linarith

set_option maxHeartbeats 64000000 in
/-- **Theorem `assemblev3:theorem`, Step 6** (`assemblev3:parameter-functions` on the hot
half-line) for the constructed family: for every sufficiently large `β₀`, uniformly in
`ν ∈ [1/2, 1]`, at every `ξ > R̂` (the hot interface of the cut `Ẑ = 6 log(β₀e^κ)`, `κ ∈ [1/48, 1/24]`), the
temperature and the fuel of the profile at the matching zero are differentiable in `β` at `β₀`
at fixed `ξ`, with `|βẇ| ≤ 200(1 + |ζ|₋)` and `|βḟ| ≤ 10000(1 + |ζ|)f`,
`ζ = c₀ + P_b(ξ - 1)`. -/
theorem hot_paramK (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ β₀ ≥ β₁, ∀ κc ∈ Icc (1 / 48 : ℝ) (1 / 24), ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ ξ : ℝ,
      aR (β₀ * exp κc) (fcYK K K' β₀ κc ν) < ξ →
      ∃ wd fd : ℝ, HasDerivAt (fun β => asmW K K' β ν (mZero K K' β ν) ξ) wd β₀ ∧
        HasDerivAt (fun β => asmF K K' β ν (mZero K K' β ν) ξ) fd β₀ ∧
        |β₀ * wd| ≤ 200 * (1 + max 0 (-(innerC0 + Pstar (mZero K K' β₀ ν).2.2.2.1 * (ξ - 1)))) ∧
        |β₀ * fd| ≤ 10000 * (1 + |innerC0 + Pstar (mZero K K' β₀ ν).2.2.2.1 * (ξ - 1)|) *
          asmF K K' β₀ ν (mZero K K' β₀ ν) ξ := by
  obtain ⟨βV, hV⟩ := fixedCut_velocityK hF
  obtain ⟨βR, hR⟩ := recut_zero hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βI, hI⟩ := input_factsF hF
  obtain ⟨βH, hH⟩ := input_all_premisesF hF
  obtain ⟨Aμ, hAμ, hμc⟩ := hF.mu_curve
  set B := max (max (max βV βR) (max βZ βI)) (max βH (exp Aμ)) with hBdef
  refine ⟨B + 3, fun β₀ hβ₀ κc hκc ν hν ξ hξR => ?_⟩
  have hκ1 : 1 / 48 ≤ κc := hκc.1
  have hκ2 : κc ≤ 1 / 24 := hκc.2
  have hm1 := le_max_left (max (max βV βR) (max βZ βI)) (max βH (exp Aμ))
  have hm2 := le_max_right (max (max βV βR) (max βZ βI)) (max βH (exp Aμ))
  have hBV : βV ≤ B := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm1
  have hBR : βR ≤ B := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm1
  have hBZ : βZ ≤ B := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm1
  have hBI : βI ≤ B := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm1
  have hBH : βH ≤ B := le_trans (le_max_left _ _) hm2
  have hBE : exp Aμ ≤ B := le_trans (le_max_right _ _) hm2
  have hb0 : 0 < β₀ := by linarith [exp_pos Aμ]
  have hβ3 : 3 ≤ β₀ := by linarith [exp_pos Aμ]
  set βh := β₀ * exp κc with hβh
  have hβh0 : 0 < βh := mul_pos hb0 (exp_pos _)
  have hlogh : log βh = log β₀ + κc := log_shiftK hb0
  have hlt : β₀ < βh := by
    have : (1 : ℝ) < exp κc := by
      have := Real.add_one_le_exp κc; linarith
    rw [hβh]; exact lt_mul_of_one_lt_right hb0 this
  -- the branch and its velocity
  obtain ⟨v, hv, hvb, hEr, hAb, hWb, hZ100⟩ := hV β₀ (by linarith) κc hκc ν hν
  -- the neighbourhood conditions
  have hβl : β₀ * exp (-(1 / 24)) < β₀ := by
    have : exp (-(1 / 24)) < (1 : ℝ) := by
      have := Real.exp_lt_exp.mpr (show (-(1 / 24) : ℝ) < 0 by norm_num)
      rwa [Real.exp_zero] at this
    exact mul_lt_of_lt_one_right hb0 this
  have hcond : ∀ β, β₀ - 1 < β → β < βh → β₀ * exp (-(1 / 24)) < β →
      B ≤ β ∧ 0 < β ∧ log βh ≤ log β + 1 / 12 ∧ |log βh - log β| ≤ 1 / 12 := by
    intro β h1 h2 h3
    have hb : 0 < β := by linarith
    have hl0 : 0 < β₀ * exp (-(1 / 24)) := mul_pos hb0 (exp_pos _)
    have hl1 : log (β₀ * exp (-(1 / 24))) < log β := Real.log_lt_log hl0 h3
    rw [Real.log_mul hb0.ne' (exp_pos _).ne', Real.log_exp] at hl1
    have hl2 : log β < log βh := Real.log_lt_log hb h2
    exact ⟨by linarith, hb, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  -- the rescaled curve `r ↦ β₀ + β₀r/4`
  set Bc : ℝ → ℝ := fun r => β₀ + β₀ / 4 * r with hBcdef
  have hBc : HasDerivAt Bc (β₀ / 4) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_mul (β₀ / 4)).const_add β₀
    simpa [hBcdef] using this
  have hBc0 : Bc 0 = β₀ := by simp [hBcdef]
  have hBct : Tendsto Bc (𝓝 0) (𝓝 β₀) := by
    have := hBc.continuousAt.tendsto; rwa [hBc0] at this
  set Y : ℝ → V5 := fun r => rcY K K' (Bc r) βh ν (mZero K K' (Bc r) ν) with hYdef
  have hY : HasDerivAt Y ((β₀ / 4) • v) 0 := by
    have hv' : HasDerivAt (fun β => rcY K K' β βh ν (mZero K K' β ν)) v (Bc 0) := by
      rw [hBc0]; exact hv
    exact hv'.scomp 0 hBc
  obtain ⟨dl, ds, dz, da, -⟩ := hasDerivAt_comp5 hY
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at dl ds dz da
  set lc : ℝ → ℝ := fun r => (Y r).1 with hlc
  set sc : ℝ → ℝ := fun r => (Y r).2.1 with hsc
  set zc : ℝ → ℝ := fun r => (Y r).2.2.1 with hzc
  set ac : ℝ → ℝ := fun r => (Y r).2.2.2.1 with hac
  set μc : ℝ → ℝ := fun r => mMu K ν (ac r) (zc r) with hμcdef
  -- the velocity bounds
  have hY0 : Y 0 = fcYK K K' β₀ κc ν := by
    show rcY K K' (Bc 0) βh ν (mZero K K' (Bc 0) ν) = rcY K K' β₀ (β₀ * exp κc) ν
      (mZero K K' β₀ ν)
    rw [hBc0]
  obtain ⟨c1, c2, c3, c4, -⟩ := le_dist5 v (fcVaK K K' β₀ κc ν)
  rw [dist_eq_norm] at c1 c2 c3 c4
  have hva1 : (fcVaK K K' β₀ κc ν).1 = 0 := rfl
  have hva2 : (fcVaK K K' β₀ κc ν).2.1 = 0 := rfl
  have hva3 : (fcVaK K K' β₀ κc ν).2.2.1 = 0 := rfl
  have hva4 : (fcVaK K K' β₀ κc ν).2.2.2.1 = -1 / (β₀ * fcAK K K' β₀ κc ν) := rfl
  rw [hva1, sub_zero] at c1
  rw [hva2, sub_zero] at c2
  rw [hva3, sub_zero] at c3
  have hl' : |β₀ / 4 * v.1| ≤ 1 / 32 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have := mul_le_mul_of_nonneg_left (c1.trans hvb) (by positivity : (0 : ℝ) ≤ β₀ / 4)
    linarith
  have hs' : |β₀ / 4 * v.2.1| ≤ 1 / 32 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have := mul_le_mul_of_nonneg_left (c2.trans hvb) (by positivity : (0 : ℝ) ≤ β₀ / 4)
    linarith
  have hz' : |β₀ / 4 * v.2.2.1| ≤ 1 / 32 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have := mul_le_mul_of_nonneg_left (c3.trans hvb) (by positivity : (0 : ℝ) ≤ β₀ / 4)
    linarith
  set A := fcAK K K' β₀ κc ν with hAdef
  have hA0 : A < 0 := by linarith [(abs_le.mp hAb).2]
  have hA49 : 49 / 100 ≤ -A := by linarith [(abs_le.mp hAb).2]
  have hA51 : -A ≤ 51 / 100 := by linarith [(abs_le.mp hAb).1]
  have hAne : A ≠ 0 := hA0.ne
  have ha' : 2 / 5 ≤ β₀ / 4 * v.2.2.2.1 ∧ β₀ / 4 * v.2.2.2.1 ≤ 3 / 5 := by
    have e4 : β₀ * (-1 / (β₀ * A)) = 1 / -A := by field_simp <;> ring
    have hinv1 : 100 / 51 ≤ 1 / -A := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    have hinv2 : 1 / -A ≤ 100 / 49 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hd4 : |β₀ * v.2.2.2.1 - 1 / -A| ≤ 1 / 8 := by
      rw [← e4, ← hva4, ← mul_sub, abs_mul, abs_of_pos hb0]
      exact (mul_le_mul_of_nonneg_left (c4.trans hvb) hb0.le).trans hEr
    have := abs_le.mp hd4
    constructor <;> linarith
  -- the points of the rescaled curve near `r = 0`
  have hgood : ∀ᶠ r in 𝓝 (0 : ℝ), β₀ - 1 < Bc r ∧ Bc r < βh ∧ β₀ * exp (-(1 / 24)) < Bc r :=
    hBct.eventually ((eventually_gt_nhds (by linarith : β₀ - 1 < β₀)).and
      ((eventually_lt_nhds hlt).and (eventually_gt_nhds hβl)))
  have hpt : ∀ r, (β₀ - 1 < Bc r ∧ Bc r < βh ∧ β₀ * exp (-(1 / 24)) < Bc r) →
      HotReg 1000 innerC0 βh ν (ac r) (μc r) (lc r) (sc r) ∧
      (∀ x ≥ 0, asmW K K' (Bc r) ν (mZero K K' (Bc r) ν) x = asmWF K K' (Bc r) βh ν (Y r) x ∧
        asmF K K' (Bc r) ν (mZero K K' (Bc r) ν) x = asmFF K K' (Bc r) βh ν (Y r) x) ∧
      ac r ∈ Icc (mAc K K' (Bc r) ν - 1) (mAc K K' (Bc r) ν + 1) ∧
      zc r ∈ Icc (innerC0 - 1) (innerC0 + 1) ∧ lc r ∈ Icc (9 / 10 : ℝ) (11 / 10) ∧
      sc r ∈ Icc (-1 : ℝ) 1 ∧ 0 < μc r ∧
      μc r ≤ 410 * (mAc K K' (Bc r) ν + 1) / Bc r ∧ InputFactsF K K' (Bc r) βh ν := by
    rintro r ⟨h1, h2, h3⟩
    obtain ⟨hBβ, hbβ, hlog, habs⟩ := hcond (Bc r) h1 h2 h3
    obtain ⟨hy, hy0⟩ := hZ (Bc r) (hBZ.trans hBβ) ν hν
    obtain ⟨r1, -, r3⟩ := hR (Bc r) (hBR.trans hBβ) βh h2 hlog ν hν _ hy hy0
    have I := hI (Bc r) (hBI.trans hBβ) βh hβh0 habs ν hν
    obtain ⟨b1, b2, b3, b4, -, -⟩ := I.box_mem r1
    have hmu := I.hμ _ b4 _ b3
    refine ⟨I.hotBox.reg b4 hmu.1 hmu.2 b1 b2, fun x hx => ?_, b4, b3, b1, b2, hmu.1, hmu.2, I⟩
    obtain ⟨e1, -, e3, -⟩ := r3 x hx
    exact ⟨e3.symm, e1.symm⟩
  have hregEv : ∀ᶠ r in 𝓝 (0 : ℝ), HotReg 1000 innerC0 βh ν (ac r) (μc r) (lc r) (sc r) :=
    hgood.mono fun r hr => (hpt r hr).1
  obtain ⟨hreg0, hid0, hb4, hb3, hb1, hb2, hμpos, hμle, I₀⟩ := hpt 0 hgood.self_of_nhds
  rw [hBc0] at hb4 hμle
  have S₀ := I₀.S
  rw [hBc0] at S₀
  have hac0 : ac 0 = (mZero K K' β₀ ν).2.2.2.1 := by simp [hac, hYdef, hBcdef, rcY]
  -- `μ` along the curve
  have hlogμ : Aμ ≤ log β₀ := by
    rw [← Real.log_exp Aμ]; exact Real.log_le_log (exp_pos _) (by linarith)
  have haμ : Aμ ≤ ac 0 := by linarith [hb4.1, S₀.hac₁, S₀.hlog]
  have hzc0 : |zc 0 - innerC0| ≤ 1 := abs_le.mpr ⟨by linarith [hb3.1], by linarith [hb3.2]⟩
  obtain ⟨μ', hμd, hμb⟩ := hμc ν hν innerC0 da dz haμ hzc0
  have hμsmall : μc 0 ≤ 1 / 4 := by
    have h1 := S₀.hac₂
    have h2 := S₀.hbig
    have h3 := S₀.hlogh
    have hZ6 : (10 : ℝ) ^ 6 ≤ cutZ βh := by unfold cutZ; linarith
    have h4 : cutZ βh ≤ cutZ βh ^ 7 := by
      have : 1 ≤ cutZ βh := by linarith
      calc cutZ βh = cutZ βh ^ 1 := (pow_one _).symm
        _ ≤ cutZ βh ^ 7 := pow_le_pow_right₀ this (by norm_num)
    have h5 : 410 * (mAc K K' β₀ ν + 1) ≤ β₀ / 4 := by
      have : mAc K K' β₀ ν + 1 ≤ cutZ βh := by unfold cutZ at *; linarith
      linarith
    calc μc 0 ≤ 410 * (mAc K K' β₀ ν + 1) / β₀ := hμle
      _ ≤ β₀ / 4 / β₀ := div_le_div_of_nonneg_right h5 hb0.le
      _ = 1 / 4 := by field_simp
  have hμeq : muK K ν innerC0 (ac 0) (zc 0) = μc 0 := rfl
  rw [hμeq] at hμb
  have hμ' : |μ'| ≤ 1 := by
    have h1 : |β₀ / 4 * v.2.2.2.1| ≤ 3 / 5 := abs_le.mpr ⟨by linarith [ha'.1], ha'.2⟩
    have h2 : 0 ≤ μc 0 := hμpos.le
    have : 2 * μc 0 * (|β₀ / 4 * v.2.2.2.1| + |β₀ / 4 * v.2.2.1|) ≤ 2 * (1 / 4) * (3 / 5 + 1 / 32) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
    linarith
  have hla' : |β₀ / 4 * v.2.2.2.1| ≤ 1 := abs_le.mpr ⟨by linarith [ha'.1], by linarith [ha'.2]⟩
  -- the uniform derivatives and the bounds of Lemma `zonev3:C1`
  -- the hot solutions along the curve
  have ha00 : 0 < ac 0 := by linarith [hb4.1, S₀.hac₁, S₀.hlog]
  have hν0 : 0 < ν := by linarith [hν.1]
  set FF : ℝ → ℝ → ℝ := fun r => (hotSol 1000 innerC0 βh ν (ac r) (μc r) (lc r) (sc r)).1
    with hFFdef
  set FF' : ℝ → ℝ → ℝ := fun r => (hotSol 1000 innerC0 βh ν (ac r) (μc r) (lc r) (sc r)).2.1
    with hFF'def
  set VV : ℝ → ℝ → ℝ := fun r => (hotSol 1000 innerC0 βh ν (ac r) (μc r) (lc r) (sc r)).2.2.1
    with hVVdef
  set VV' : ℝ → ℝ → ℝ := fun r => (hotSol 1000 innerC0 βh ν (ac r) (μc r) (lc r) (sc r)).2.2.2
    with hVV'def
  have hsolEv : ∀ᶠ r in 𝓝 (0 : ℝ),
      HotRegionSol ν (ac r) (μc r) innerC0 βh (lc r) (sc r) (FF r) (FF' r) (VV r) (VV' r) :=
    hregEv.mono fun r hr => hotSol_spec hr
  obtain ⟨ρD, τD, hUτ, hUρ, hτDb, hρDb, hC, hWDb⟩ :=
    hot_region_C1_sharp da hμd dl ds hregEv hsolEv
  have hS0 := hsolEv.self_of_nhds
  obtain ⟨hν1, hν2, ha5, hP2, hR1, hR2, hA0, hA1, hμ0, hμa, hμ8, hsm⟩ := hreg0.facts
  have hZb := hreg0.small_Zb
  have hreg0' := hreg0
  obtain ⟨hβ, -, haβ, -, -, -, -, hlam, hsab⟩ := hreg0'
  have hlam0 : 0 < lc 0 := by have := (abs_le.mp hlam).1; linarith
  have hRd := hasDerivAt_hotR_curve (c₀ := innerC0) (β := βh) da ha00
  have hAd := hasDerivAt_hotA_curve (β := βh) dl ds
  have ha1 : ∀ᶠ t in 𝓝 (0 : ℝ), 1 ≤ ac t := hregEv.mono fun t ht => by
    obtain ⟨-, -, h, -⟩ := ht.facts; linarith
  have hR1e : ∀ᶠ t in 𝓝 (0 : ℝ), 1 ≤ hotR innerC0 βh (ac t) := hregEv.mono fun t ht => by
    obtain ⟨-, -, -, -, h, -⟩ := ht.facts; exact h
  have hW := ud_freeW (c₀ := innerC0) (β := βh) hν0 da ha1 dl ds hlam0 hR1e
  -- the system near `r = 0`
  have hsysE : ∀ᶠ t in 𝓝 (0 : ℝ), (∀ u ≥ (0 : ℝ), VV t (hotR innerC0 βh (ac t) + u) =
      hotWY (ac t) (hotR innerC0 βh (ac t)) (hotwp ν (ac t) βh (lc t) (sc t)) u +
        ∫ v in (0 : ℝ)..u, hotTauY (ac t) (VV' t) (hotR innerC0 βh (ac t)) v) ∧
      (∀ u ≥ (0 : ℝ), FF t (hotR innerC0 βh (ac t) + u) = exp (log (hotA βh (lc t) (sc t)) -
        ∫ v in (0 : ℝ)..u, hotRhoY (FF t) (FF' t) (hotR innerC0 βh (ac t)) v)) ∧
      ContinuousOn (hotTauY (ac t) (VV' t) (hotR innerC0 βh (ac t))) (Ici 0) ∧
      ContinuousOn (hotRhoY (FF t) (FF' t) (hotR innerC0 βh (ac t))) (Ici 0) := by
    filter_upwards [hregEv, hsolEv] with t hrt hst
    obtain ⟨-, -, h5, -⟩ := hrt.facts
    obtain ⟨hsys, hfR, hwR, -, -, -, -, hfpos, -⟩ := hst
    obtain ⟨e1, e2, d1, d2⟩ := hot_y_system hν0 (by linarith) hsys hfR hwR hfpos
    exact ⟨e1, e2, continuousOn_of_hasDerivAt_Ici d2, continuousOn_of_hasDerivAt_Ici d1⟩
  -- the point `ξ`
  have hR0e : aR βh (fcYK K K' β₀ κc ν) = hotR innerC0 βh (ac 0) := by rw [← hY0]; rfl
  rw [hR0e] at hξR
  have hξ0 : 0 ≤ ξ := by linarith
  have hy₀ : 0 < ξ - hotR innerC0 βh (ac 0) := by linarith
  -- the exponents
  obtain ⟨Φw, hΦwdef⟩ : ∃ Φw : ℝ → ℝ → ℝ, Φw = fun y t =>
      hotWY (ac t) (hotR innerC0 βh (ac t)) (hotwp ν (ac t) βh (lc t) (sc t)) y +
        ∫ u in (0 : ℝ)..y, hotTauY (ac t) (VV' t) (hotR innerC0 βh (ac t)) u := ⟨_, rfl⟩
  obtain ⟨Φf, hΦfdef⟩ : ∃ Φf : ℝ → ℝ → ℝ, Φf = fun y t =>
      log (hotA βh (lc t) (sc t)) -
        ∫ u in (0 : ℝ)..y, hotRhoY (FF t) (FF' t) (hotR innerC0 βh (ac t)) u := ⟨_, rfl⟩
  set WD : ℝ → ℝ := fun y => hotwpD βh (ac 0) (lc 0) (sc 0) (β₀ / 4 * v.2.2.2.1)
      (β₀ / 4 * v.1) (β₀ / 4 * v.2.1) +
    (hotGD (ac 0) (hotR innerC0 βh (ac 0)) (β₀ / 4 * v.2.2.2.1) (hotRD innerC0 βh (ac 0) (β₀ / 4 * v.2.2.2.1)) y -
      hotGD (ac 0) (hotR innerC0 βh (ac 0)) (β₀ / 4 * v.2.2.2.1) (hotRD innerC0 βh (ac 0) (β₀ / 4 * v.2.2.2.1)) 0)
    with hWDdef
  obtain ⟨ΦwD, hΦwDdef⟩ : ∃ ΦwD : ℝ → ℝ, ΦwD = fun y => WD y + ∫ u in (0 : ℝ)..y, τD u :=
    ⟨_, rfl⟩
  obtain ⟨ΦfD, hΦfDdef⟩ : ∃ ΦfD : ℝ → ℝ, ΦfD = fun y =>
      hotAD βh (lc 0) (sc 0) (β₀ / 4 * v.1) (β₀ / 4 * v.2.1) / hotA βh (lc 0) (sc 0) -
        ∫ u in (0 : ℝ)..y, ρD u := ⟨_, rfl⟩
  -- uniform differentiability on `[0, ξ]`
  have hcτD : ContinuousOn τD (Ici 0) := continuousOn_of_hasDerivAt_Ici hC.hτD
  have hcρD : ContinuousOn ρD (Ici 0) := continuousOn_of_hasDerivAt_Ici hC.hρD
  have hτw := UDeriv.of_weight (w := fun y => (hotR innerC0 βh (ac 0) + y) ^ 2)
    (f := fun y t => hotTauY (ac t) (VV' t) (hotR innerC0 βh (ac t)) y) hUτ
    (fun y hy => by have : (0 : ℝ) ≤ y := hy; exact one_le_pow₀ (by linarith))
  have hρw := UDeriv.of_weight (w := fun y => hotR innerC0 βh (ac 0) + y)
    (f := fun y t => hotRhoY (FF t) (FF' t) (hotR innerC0 βh (ac t)) y) hUρ
    (fun y hy => by have : (0 : ℝ) ≤ y := hy; linarith)
  have hτI := UDeriv.integral hξ0 (hτw.mono Icc_subset_Ici_self)
    (hsysE.mono fun t ht => ht.2.2.1.mono Icc_subset_Ici_self) (hcτD.mono Icc_subset_Ici_self)
  have hρI := UDeriv.integral hξ0 (hρw.mono Icc_subset_Ici_self)
    (hsysE.mono fun t ht => ht.2.2.2.mono Icc_subset_Ici_self) (hcρD.mono Icc_subset_Ici_self)
  have hlA := UDeriv.of_hasDerivAt (s := Icc (0 : ℝ) ξ) (hAd.log hA0.ne')
  have hΦwU : UDeriv (Icc (0 : ℝ) ξ) Φw ΦwD 0 := by
    have h := (hW.mono Icc_subset_Ici_self).add hτI
    rw [hΦwdef, hΦwDdef]
    exact h
  have hΦfU : UDeriv (Icc (0 : ℝ) ξ) Φf ΦfD 0 := by
    have h := hlA.sub hρI
    rw [hΦfdef, hΦfDdef]
    exact h
  -- continuity in `y`
  have hu : uIcc (0 : ℝ) ξ = Icc 0 ξ := uIcc_of_le hξ0
  have hΦwc : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousOn (fun y => Φw y t) (Icc 0 ξ) := by
    filter_upwards [hsysE, hregEv] with t ht hrt
    obtain ⟨-, -, h5, -⟩ := hrt.facts
    have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := ξ)
      (f := hotTauY (ac t) (VV' t) (hotR innerC0 βh (ac t)))
      (by rw [hu]; exact (ht.2.2.1.mono Icc_subset_Ici_self).integrableOn_Icc)
    rw [hu] at h1
    rw [hΦwdef]
    exact (continuous_hotWY (by linarith) _ _).continuousOn.add h1
  have hΦfc : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousOn (fun y => Φf y t) (Icc 0 ξ) := by
    filter_upwards [hsysE] with t ht
    have h2 := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := ξ)
      (f := hotRhoY (FF t) (FF' t) (hotR innerC0 βh (ac t)))
      (by rw [hu]; exact (ht.2.2.2.mono Icc_subset_Ici_self).integrableOn_Icc)
    rw [hu] at h2
    rw [hΦfdef]
    exact continuousOn_const.sub h2
  have hy₀mem : ξ - hotR innerC0 βh (ac 0) ∈ Icc (0 : ℝ) ξ := ⟨hy₀.le, by linarith⟩
  have hΦwDc : ContinuousWithinAt ΦwD (Icc 0 ξ) (ξ - hotR innerC0 βh (ac 0)) := (hΦwU.continuousOn hΦwc) _ hy₀mem
  have hΦfDc : ContinuousWithinAt ΦfD (Icc 0 ξ) (ξ - hotR innerC0 βh (ac 0)) := (hΦfU.continuousOn hΦfc) _ hy₀mem
  -- the `y`-derivatives at `r = 0`
  obtain ⟨hsys0, -, -, -, -, -, -, hfpos0, -⟩ := hS0
  obtain ⟨e10, e20, -, -⟩ := hsysE.self_of_nhds
  have hξR₀ : hotR innerC0 βh (ac 0) + (ξ - hotR innerC0 βh (ac 0)) = ξ := by ring
  have hevy : ∀ᶠ y in 𝓝 (ξ - hotR innerC0 βh (ac 0)), 0 ≤ y := eventually_ge_nhds hy₀
  have hgw : HasDerivAt (fun y => Φw y 0) (VV' 0 ξ) (ξ - hotR innerC0 βh (ac 0)) := by
    have h1 := (hsys0 ξ hξR.le).2.2.1
    have h2 : HasDerivAt (fun y => VV 0 (hotR innerC0 βh (ac 0) + y)) (VV' 0 ξ) (ξ - hotR innerC0 βh (ac 0)) := by
      have h3 : HasDerivAt (VV 0) (VV' 0 ξ) (hotR innerC0 βh (ac 0) + (ξ - hotR innerC0 βh (ac 0))) := by rw [hξR₀]; exact h1
      have h4 : HasDerivAt (fun y => VV 0 (hotR innerC0 βh (ac 0) + y)) (VV' 0 ξ * 1) (ξ - hotR innerC0 βh (ac 0)) :=
        h3.comp (ξ - hotR innerC0 βh (ac 0)) ((hasDerivAt_id (ξ - hotR innerC0 βh (ac 0))).const_add (hotR innerC0 βh (ac 0)))
      rwa [mul_one] at h4
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [hevy] with y hy
    rw [e10 y hy, hΦwdef]
  have hgf : HasDerivAt (fun y => Φf y 0) (FF' 0 ξ / FF 0 ξ) (ξ - hotR innerC0 βh (ac 0)) := by
    have h1 := (hsys0 ξ hξR.le).1
    have h2 : HasDerivAt (fun y => log (FF 0 (hotR innerC0 βh (ac 0) + y))) (FF' 0 ξ / FF 0 ξ) (ξ - hotR innerC0 βh (ac 0)) := by
      have h3 : HasDerivAt (FF 0) (FF' 0 ξ) (hotR innerC0 βh (ac 0) + (ξ - hotR innerC0 βh (ac 0))) := by rw [hξR₀]; exact h1
      have h4 : HasDerivAt (fun y => FF 0 (hotR innerC0 βh (ac 0) + y)) (FF' 0 ξ * 1) (ξ - hotR innerC0 βh (ac 0)) :=
        h3.comp (ξ - hotR innerC0 βh (ac 0)) ((hasDerivAt_id (ξ - hotR innerC0 βh (ac 0))).const_add (hotR innerC0 βh (ac 0)))
      have h5 : HasDerivAt (fun y => FF 0 (hotR innerC0 βh (ac 0) + y)) (FF' 0 ξ) (ξ - hotR innerC0 βh (ac 0)) := by rwa [mul_one] at h4
      have hne : FF 0 (hotR innerC0 βh (ac 0) + (ξ - hotR innerC0 βh (ac 0))) ≠ 0 := by
        rw [hξR₀]; exact (hfpos0 ξ hξR.le).ne'
      have h6 := h5.log hne
      rw [hξR₀] at h6
      exact h6
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [hevy] with y hy
    rw [e20 y hy, log_exp, hΦfdef]
  -- the moving index `y = ξ - R`
  have hyc : HasDerivAt (fun t => ξ - hotR innerC0 βh (ac t))
      (-hotRD innerC0 βh (ac 0) (β₀ / 4 * v.2.2.2.1)) 0 := hRd.const_sub ξ
  have hRev : ∀ᶠ t in 𝓝 (0 : ℝ), hotR innerC0 βh (ac t) < ξ :=
    hRd.continuousAt.eventually (eventually_lt_nhds hξR)
  have hycs : ∀ᶠ t in 𝓝 (0 : ℝ), ξ - hotR innerC0 βh (ac t) ∈ Icc (0 : ℝ) ξ := by
    filter_upwards [hRev, hR1e] with t h1 h2
    exact ⟨by linarith, by linarith⟩
  have hwc := hΦwU.hasDerivAt_curve hyc hycs hΦwDc hgw
  have hfc := hΦfU.hasDerivAt_curve hyc hycs hΦfDc hgf
  -- the profile is the hot solution near `r = 0`
  have hidW : ∀ᶠ r in 𝓝 (0 : ℝ), asmW K K' (Bc r) ν (mZero K K' (Bc r) ν) ξ =
      Φw (ξ - hotR innerC0 βh (ac r)) r := by
    filter_upwards [hgood, hRev, hsysE, hR1e] with r hr hξr hsr hR1r
    rw [((hpt r hr).2.1 ξ hξ0).1]
    have hP : 0 < Pstar (ac r) := Pstar_pos (by
      have := (hpt r hr).2.2.2.2.2.2.2.2.S.hac₁
      have := (hpt r hr).2.2.2.2.2.2.2.2.S.hlog
      linarith [((hpt r hr).2.2.1).1])
    have k2 : ¬ ξ ≤ aR βh (Y r) := by
      show ¬ ξ ≤ hotR innerC0 βh (ac r)
      exact not_le.mpr hξr
    have k1 : ¬ ξ ≤ aEll βh (Y r) := by
      show ¬ ξ ≤ 1 - (cutZ βh + innerC0) / Pstar (ac r)
      have : 0 ≤ (cutZ βh + innerC0) / Pstar (ac r) := by
        apply div_nonneg _ hP.le
        have := innerC0_bounds; have := S₀.Z_ge; linarith
      exact not_le.mpr (by linarith)
    simp only [asmWF, glue3, if_neg k1, if_neg k2, hPiece]
    have h := hsr.1 (ξ - hotR innerC0 βh (ac r)) (by linarith)
    rw [show hotR innerC0 βh (ac r) + (ξ - hotR innerC0 βh (ac r)) = ξ by ring] at h
    rw [hΦwdef]
    exact h
  have hidF : ∀ᶠ r in 𝓝 (0 : ℝ), asmF K K' (Bc r) ν (mZero K K' (Bc r) ν) ξ =
      exp (Φf (ξ - hotR innerC0 βh (ac r)) r) := by
    filter_upwards [hgood, hRev, hsysE, hR1e] with r hr hξr hsr hR1r
    rw [((hpt r hr).2.1 ξ hξ0).2]
    have hP : 0 < Pstar (ac r) := Pstar_pos (by
      have := (hpt r hr).2.2.2.2.2.2.2.2.S.hac₁
      have := (hpt r hr).2.2.2.2.2.2.2.2.S.hlog
      linarith [((hpt r hr).2.2.1).1])
    have k2 : ¬ ξ ≤ aR βh (Y r) := by
      show ¬ ξ ≤ hotR innerC0 βh (ac r)
      exact not_le.mpr hξr
    have k1 : ¬ ξ ≤ aEll βh (Y r) := by
      show ¬ ξ ≤ 1 - (cutZ βh + innerC0) / Pstar (ac r)
      have : 0 ≤ (cutZ βh + innerC0) / Pstar (ac r) := by
        apply div_nonneg _ hP.le
        have := innerC0_bounds; have := S₀.Z_ge; linarith
      exact not_le.mpr (by linarith)
    simp only [asmFF, glue3, if_neg k1, if_neg k2, hPiece]
    have h := hsr.2.1 (ξ - hotR innerC0 βh (ac r)) (by linarith)
    rw [show hotR innerC0 βh (ac r) + (ξ - hotR innerC0 βh (ac r)) = ξ by ring] at h
    rw [hΦfdef]
    exact h
  set RD := hotRD innerC0 βh (ac 0) (β₀ / 4 * v.2.2.2.1) with hRDdef
  set Gw := ΦwD (ξ - hotR innerC0 βh (ac 0)) + VV' 0 ξ * -RD with hGw
  set Gl := ΦfD (ξ - hotR innerC0 βh (ac 0)) + FF' 0 ξ / FF 0 ξ * -RD with hGl
  have hGwd : HasDerivAt (fun r => asmW K K' (Bc r) ν (mZero K K' (Bc r) ν) ξ) Gw 0 :=
    hwc.congr_of_eventuallyEq hidW
  have hΦf0 : Φf (ξ - hotR innerC0 βh (ac 0)) 0 = log (FF 0 ξ) := by
    have h := e20 (ξ - hotR innerC0 βh (ac 0)) hy₀.le
    rw [hξR₀] at h
    rw [h, log_exp, hΦfdef]
  have hfc' : HasDerivAt (fun t => Φf (ξ - hotR innerC0 βh (ac t)) t) Gl 0 := hfc
  have hGfd : HasDerivAt (fun r => asmF K K' (Bc r) ν (mZero K K' (Bc r) ν) ξ)
      (FF 0 ξ * Gl) 0 := by
    have h := hfc'.exp
    rw [hΦf0, exp_log (hfpos0 ξ hξR.le)] at h
    exact h.congr_of_eventuallyEq hidF
  -- back to `β`
  set ρ : ℝ → ℝ := fun β => 4 / β₀ * (β - β₀) with hρdef
  have hρ : HasDerivAt ρ (4 / β₀) β₀ := by
    have := ((hasDerivAt_id β₀).sub_const β₀).const_mul (4 / β₀)
    simpa [hρdef] using this
  have hρ0 : ρ β₀ = 0 := by simp [hρdef]
  have hBρ : ∀ β, Bc (ρ β) = β := fun β => by
    simp only [hBcdef, hρdef]; field_simp; ring
  have hwfin : HasDerivAt (fun β => asmW K K' β ν (mZero K K' β ν) ξ) (Gw * (4 / β₀)) β₀ := by
    have h1 : HasDerivAt (fun r => asmW K K' (Bc r) ν (mZero K K' (Bc r) ν) ξ) Gw (ρ β₀) := by
      rw [hρ0]; exact hGwd
    have h2 := h1.comp β₀ hρ
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun β => ?_)
    simp only [Function.comp_apply, hBρ]
  have hffin : HasDerivAt (fun β => asmF K K' β ν (mZero K K' β ν) ξ)
      (FF 0 ξ * Gl * (4 / β₀)) β₀ := by
    have h1 : HasDerivAt (fun r => asmF K K' (Bc r) ν (mZero K K' (Bc r) ν) ξ) (FF 0 ξ * Gl)
        (ρ β₀) := by
      rw [hρ0]; exact hGfd
    have h2 := h1.comp β₀ hρ
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun β => ?_)
    simp only [Function.comp_apply, hBρ]
  have hf0 : asmF K K' β₀ ν (mZero K K' β₀ ν) ξ = FF 0 ξ := by
    have h := hidF.self_of_nhds
    rw [hBc0] at h
    rw [h, hΦf0, exp_log (hfpos0 ξ hξR.le)]
  -- the sizes
  set H := |β₀ / 4 * v.2.2.2.1| + |μ'| + |β₀ / 4 * v.1| + |β₀ / 4 * v.2.1| with hHdef
  have hla : |β₀ / 4 * v.2.2.2.1| ≤ 3 / 5 := abs_le.mpr ⟨by linarith [ha'.1], ha'.2⟩
  have hH : H ≤ 2 := by rw [hHdef]; linarith
  have hH0 : 0 ≤ H := by rw [hHdef]; positivity
  have hZh := S₀.Z_ge
  have hc := innerC0_bounds
  have hP0' : 0 < Pstar (ac 0) := Pstar_pos ha00
  have hP4 : 4 ≤ Pstar (ac 0) := by
    have h1 : (50000 : ℝ) ^ 2 ≤ ac 0 ^ 2 := pow_le_pow_left₀ (by norm_num) ha5 2
    linarith
  have hRDb : |RD| ≤ (cutZ βh + 2) * (3 / 5) / Pstar (ac 0) := by
    have h := abs_hotRD_le (c₀ := innerC0) (β := βh) (a' := β₀ / 4 * v.2.2.2.1) (by linarith)
      hP4
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ cutZ βh)] at h
    refine h.trans ?_
    apply div_le_div_of_nonneg_right _ hP0'.le
    have h1 : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact mul_le_mul (by linarith) hla (abs_nonneg _) (by linarith)
  have hZP : (cutZ βh + 2) * (3 / 5) ≤ Pstar (ac 0) := by
    have h1 : cutZ βh ≤ 6 * ac 0 := by
      have : cutZ βh = 6 * log βh := rfl
      linarith
    have h2 : ac 0 * 12 ≤ ac 0 * (1000 * ac 0) := mul_le_mul_of_nonneg_left (by linarith) ha00.le
    linarith
  have hRD1 : |RD| ≤ 1 := by
    refine hRDb.trans ?_
    rw [div_le_one hP0']; exact hZP
  -- `|w'(ξ)| ≤ 3`
  obtain ⟨-, -, -, hcls0, -⟩ := hsolEv.self_of_nhds
  have hξ1 : 1 ≤ ξ := by linarith
  have hδ := hotδ_le (β := βh) (by linarith [hβ, abs_nonneg innerC0, abs_nonneg (1000 : ℝ)])
  have hw'b : |VV' 0 ξ| ≤ 3 := by
    have h1 := hcls0 ξ hξR.le
    have h2 := vA_nonpos ha00 ξ
    have h3 := vA_ge ha00 (by linarith : (0 : ℝ) < ξ)
    have h4 : 2 / ξ ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have h5 : hotδ βh / ξ ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : 1 ≤ ξ ^ 2 := one_le_pow₀ hξ1
      linarith
    rw [abs_le] at h1 ⊢
    constructor <;> linarith
  -- `|W_j|`, `∫τ_j`
  have hWy : |WD (ξ - hotR innerC0 βh (ac 0))| ≤ 5 * H := hWDb (ξ - hotR innerC0 βh (ac 0)) hy₀.le
  have hτI0 : |∫ u in (0 : ℝ)..(ξ - hotR innerC0 βh (ac 0)), τD u| ≤ 1 := by
    have hε : 10 ^ 10 * cutZ βh * (Pstar (ac 0) ^ 2 * hotA βh (lc 0) (sc 0) / ac 0) * H ≤ 1 := by
      have h1 : 10 ^ 10 * (cutZ βh * (Pstar (ac 0) ^ 2 * hotA βh (lc 0) (sc 0) / ac 0)) ≤
          10 ^ 10 * (1 / 10 ^ 20) := mul_le_mul_of_nonneg_left hZb (by norm_num)
      have e : 10 ^ 10 * cutZ βh * (Pstar (ac 0) ^ 2 * hotA βh (lc 0) (sc 0) / ac 0) * H =
          10 ^ 10 * (cutZ βh * (Pstar (ac 0) ^ 2 * hotA βh (lc 0) (sc 0) / ac 0)) * H := by ring
      rw [e]
      have h2 : 10 ^ 10 * (cutZ βh * (Pstar (ac 0) ^ 2 * hotA βh (lc 0) (sc 0) / ac 0)) * H ≤
          10 ^ 10 * (1 / 10 ^ 20) * 2 :=
        mul_le_mul h1 hH hH0 (by norm_num)
      linarith
    set ε := 10 ^ 10 * cutZ βh * (Pstar (ac 0) ^ 2 * hotA βh (lc 0) (sc 0) / ac 0) * H with hεdef
    have hε0 : 0 ≤ ε := by rw [hεdef]; positivity
    have hb : ∀ u ∈ Ioc (0 : ℝ) (ξ - hotR innerC0 βh (ac 0)), ‖τD u‖ ≤ ε * (1 / (hotR innerC0 βh (ac 0) + u) ^ 2) := by
      intro u hu
      have h1 := hτDb u hu.1.le
      have hx : 0 < hotR innerC0 βh (ac 0) + u := by linarith [hu.1]
      rw [Real.norm_eq_abs, mul_one_div, le_div_iff₀ (by positivity)]
      linarith
    have hint : IntervalIntegrable (fun u => ε * (1 / (hotR innerC0 βh (ac 0) + u) ^ 2)) volume 0 (ξ - hotR innerC0 βh (ac 0)) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hy₀.le]
      intro u hu
      have h0 : (hotR innerC0 βh (ac 0) + u) ^ 2 ≠ 0 := by
        have := hu.1; have := hR1; positivity
      exact (continuousAt_const.mul (continuousAt_const.div
        ((continuousAt_const.add continuousAt_id).pow 2) h0)).continuousWithinAt
    have h1 := intervalIntegral.norm_integral_le_of_norm_le hy₀.le
      (Filter.Eventually.of_forall fun u hu => hb u hu) hint
    rw [intervalIntegral.integral_const_mul, Real.norm_eq_abs] at h1
    have h2 := integral_inv_sq_le (R := hotR innerC0 βh (ac 0)) (by linarith) hy₀.le
    have h3 : ε * ∫ u in (0 : ℝ)..(ξ - hotR innerC0 βh (ac 0)), 1 / (hotR innerC0 βh (ac 0) + u) ^ 2 ≤ ε * (1 / hotR innerC0 βh (ac 0)) :=
      mul_le_mul_of_nonneg_left h2 hε0
    have h4 : ε * (1 / hotR innerC0 βh (ac 0)) ≤ ε := by
      rw [mul_one_div]; exact div_le_self hε0 hR1
    linarith
  -- `∫ρ_j`, `Ȧ/A`, `ρ(ξ)`
  have hρI0 : |∫ u in (0 : ℝ)..(ξ - hotR innerC0 βh (ac 0)), ρD u| ≤ 1000 * Pstar (ac 0) * H * (ξ - hotR innerC0 βh (ac 0)) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := ξ - hotR innerC0 βh (ac 0))
      (C := 1000 * Pstar (ac 0) * H) (f := ρD) (fun u hu => by
        rw [uIoc_of_le hy₀.le] at hu
        rw [Real.norm_eq_abs]
        have h1 := hρDb u hu.1.le
        have hx : 1 ≤ hotR innerC0 βh (ac 0) + u := by linarith [hu.1]
        have h2 : |ρD u| ≤ (hotR innerC0 βh (ac 0) + u) * |ρD u| := le_mul_of_one_le_left (abs_nonneg _) hx
        linarith)
    rwa [Real.norm_eq_abs, sub_zero, abs_of_nonneg hy₀.le] at this
  have hAD : |hotAD βh (lc 0) (sc 0) (β₀ / 4 * v.1) (β₀ / 4 * v.2.1) / hotA βh (lc 0) (sc 0)| ≤
      (cutZ βh + 2) / 16 := by
    rw [abs_div, abs_of_pos hA0, div_le_iff₀ hA0]
    have h1 := abs_hotAD_le (β := βh) (lam' := β₀ / 4 * v.1) (s' := β₀ / 4 * v.2.1) hlam hsab
      (by linarith)
    have h2 : hotA βh (lc 0) (sc 0) * (cutZ βh + 2) * (|β₀ / 4 * v.1| + |β₀ / 4 * v.2.1|) ≤
        hotA βh (lc 0) (sc 0) * (cutZ βh + 2) * (1 / 16) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  obtain ⟨hyρ, -⟩ := hot_y_bounds hreg0 (hsolEv.self_of_nhds)
  have hρξ : |FF' 0 ξ / FF 0 ξ| ≤ 5 * Pstar (ac 0) := by
    have h1 := hyρ (ξ - hotR innerC0 βh (ac 0)) hy₀.le
    unfold hotRhoY at h1
    rw [hξR₀, neg_div, abs_neg] at h1
    refine h1.trans ?_
    rw [div_le_iff₀ (by linarith)]
    have : 5 * Pstar (ac 0) * 1 ≤ 5 * Pstar (ac 0) * ξ :=
      mul_le_mul_of_nonneg_left hξ1 (by positivity)
    linarith
  -- assembly
  have hζ : innerC0 + Pstar (ac 0) * (ξ - 1) = cutZ βh + Pstar (ac 0) * (ξ - hotR innerC0 βh (ac 0)) := by
    unfold hotR; field_simp; ring
  have hPy : 0 ≤ Pstar (ac 0) * (ξ - hotR innerC0 βh (ac 0)) := mul_nonneg hP0'.le hy₀.le
  have hΦwDe : ΦwD (ξ - hotR innerC0 βh (ac 0)) = WD (ξ - hotR innerC0 βh (ac 0)) +
      ∫ u in (0 : ℝ)..(ξ - hotR innerC0 βh (ac 0)), τD u := by rw [hΦwDdef]
  have hΦfDe : ΦfD (ξ - hotR innerC0 βh (ac 0)) =
      hotAD βh (lc 0) (sc 0) (β₀ / 4 * v.1) (β₀ / 4 * v.2.1) / hotA βh (lc 0) (sc 0) -
        ∫ u in (0 : ℝ)..(ξ - hotR innerC0 βh (ac 0)), ρD u := by rw [hΦfDdef]
  have hGwb : |Gw| ≤ 14 := by
    rw [hGw, hΦwDe]
    have h1 := abs_add_le (WD (ξ - hotR innerC0 βh (ac 0)) + ∫ u in (0 : ℝ)..(ξ - hotR innerC0 βh (ac 0)), τD u) (VV' 0 ξ * -RD)
    have h2 := abs_add_le (WD (ξ - hotR innerC0 βh (ac 0))) (∫ u in (0 : ℝ)..(ξ - hotR innerC0 βh (ac 0)), τD u)
    have h3 : |VV' 0 ξ * -RD| ≤ 3 * 1 := by
      rw [abs_mul, abs_neg]; exact mul_le_mul hw'b hRD1 (abs_nonneg _) (by norm_num)
    linarith
  have hGlb : |Gl| ≤ 2000 * (Pstar (ac 0) * (ξ - hotR innerC0 βh (ac 0))) + 4 * cutZ βh + 8 := by
    rw [hGl, hΦfDe]
    have h1 := abs_add_le (hotAD βh (lc 0) (sc 0) (β₀ / 4 * v.1) (β₀ / 4 * v.2.1) /
      hotA βh (lc 0) (sc 0) - ∫ u in (0 : ℝ)..(ξ - hotR innerC0 βh (ac 0)), ρD u) (FF' 0 ξ / FF 0 ξ * -RD)
    have h2 := abs_sub (hotAD βh (lc 0) (sc 0) (β₀ / 4 * v.1) (β₀ / 4 * v.2.1) /
      hotA βh (lc 0) (sc 0)) (∫ u in (0 : ℝ)..(ξ - hotR innerC0 βh (ac 0)), ρD u)
    have h3 : |FF' 0 ξ / FF 0 ξ * -RD| ≤ 5 * Pstar (ac 0) * ((cutZ βh + 2) * (3 / 5) /
        Pstar (ac 0)) := by
      rw [abs_mul, abs_neg]; exact mul_le_mul hρξ hRDb (abs_nonneg _) (by positivity)
    have e3 : 5 * Pstar (ac 0) * ((cutZ βh + 2) * (3 / 5) / Pstar (ac 0)) =
        3 * (cutZ βh + 2) := by field_simp
    have h4 : 1000 * Pstar (ac 0) * H * (ξ - hotR innerC0 βh (ac 0)) ≤ 1000 * Pstar (ac 0) * 2 * (ξ - hotR innerC0 βh (ac 0)) := by
      have := mul_le_mul_of_nonneg_left hH (by positivity : (0 : ℝ) ≤ 1000 * Pstar (ac 0))
      exact mul_le_mul_of_nonneg_right this hy₀.le
    linarith
  have hFF0 : 0 < FF 0 ξ := hfpos0 ξ hξR.le
  refine ⟨Gw * (4 / β₀), FF 0 ξ * Gl * (4 / β₀), hwfin, hffin, ?_, ?_⟩
  · have e : β₀ * (Gw * (4 / β₀)) = 4 * Gw := by field_simp
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hm := le_max_left 0 (-(innerC0 + Pstar (mZero K K' β₀ ν).2.2.2.1 * (ξ - 1)))
    linarith
  · have e : β₀ * (FF 0 ξ * Gl * (4 / β₀)) = 4 * Gl * FF 0 ξ := by
      rw [show β₀ * (FF 0 ξ * Gl * (4 / β₀)) = 4 * Gl * FF 0 ξ * (β₀ / β₀) by ring,
        div_self hb0.ne', mul_one]
    rw [e, hf0, ← hac0, abs_mul, abs_mul, abs_of_pos hFF0, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h1 : 4 * |Gl| ≤ 10000 * (1 + |innerC0 + Pstar (ac 0) * (ξ - 1)|) := by
      have hζ0 : 0 ≤ cutZ βh + Pstar (ac 0) * (ξ - hotR innerC0 βh (ac 0)) := by linarith
      rw [hζ, abs_of_nonneg hζ0]
      linarith
    exact mul_le_mul_of_nonneg_right h1 hFF0.le

/-- The case of the cut `β₀e^{1/24}`. -/
theorem hot_param (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ β₀ ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ ξ : ℝ,
      aR (β₀ * exp (1 / 24)) (fcY K K' β₀ ν) < ξ →
      ∃ wd fd : ℝ, HasDerivAt (fun β => asmW K K' β ν (mZero K K' β ν) ξ) wd β₀ ∧
        HasDerivAt (fun β => asmF K K' β ν (mZero K K' β ν) ξ) fd β₀ ∧
        |β₀ * wd| ≤ 200 * (1 + max 0 (-(innerC0 + Pstar (mZero K K' β₀ ν).2.2.2.1 * (ξ - 1)))) ∧
        |β₀ * fd| ≤ 10000 * (1 + |innerC0 + Pstar (mZero K K' β₀ ν).2.2.2.1 * (ξ - 1)|) *
          asmF K K' β₀ ν (mZero K K' β₀ ν) ξ := by
  obtain ⟨β₁, h⟩ := hot_paramK hF
  exact ⟨β₁, fun β₀ hβ₀ ν hν => h β₀ hβ₀ (1 / 24) ⟨by norm_num, le_rfl⟩ ν hν⟩

end ThermoBlowup
