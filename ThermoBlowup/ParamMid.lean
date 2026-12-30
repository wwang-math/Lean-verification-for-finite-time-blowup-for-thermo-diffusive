/-
# Theorem `assemblev3:theorem`, Step 5: the parameter bounds on the reaction interval

At a fixed physical point `ξ` of the middle region of the cut `Ẑ = 6 log(β₀e^{1/24})`, the
profile of the matching zero is the middle solution of the cut `Ẑ` at the recut parameters
(`recut_zero`), evaluated at `η(β) = c₀ + P_b(β)(ξ - 1)`:
`w = w_*(a) - F(η) + D(η)`, `f = F(η)`. Along the rescaled parameter curve `r ↦ β₀ + β₀r/4`
(so that all velocities are `≤ 1`):

* the middle solution is uniformly differentiable in the parameters (`zoneAt_uderiv`), so the
  moving evaluation point is handled by `UDeriv.hasDerivAt_curve`;
* the parameter derivatives satisfy Lemma `zonev3:C1` along the general curve
  (`zoneAt_C1_gen`): `Φ = -ϑ'(λ(η - s))(λ̇(η - s) - λṡ) + O(εZ⁴ϑ')`, `Θ = 2λ̇/λ + O(εZ)`;
* the coordinate transport `η̇ = (Ṗ_b/P_b)(η - c₀)`, `|F'| ≤ 3ϑ'`, `|D'| ≤ Cε/Z`.

Hence `|βwd| ≤ C(1 + |ζ|₋)` and `|βfd| ≤ C(1 + |ζ|)f`, `ζ = c₀ + P_b(ξ - 1)`
(`assemblev3:parameter-functions` on the reaction interval).
-/
import ThermoBlowup.ZoneC1Gen
import ThermoBlowup.FixedCutVelocity

open Real Set Filter Topology Metric MeasureTheory

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- `ϑ'(λ(η - s))(|η| + 3) ≤ 14(1 + |η|₋)` for `λ ∈ [9/10, 11/10]`, `|s| ≤ 1`. -/
lemma thw_mul_le {lam s η : ℝ} (hl1 : 9 / 10 ≤ lam) (hl2 : lam ≤ 11 / 10) (hs : |s| ≤ 1) :
    thw (lam * (η - s)) * (|η| + 3) ≤ 14 * (1 + max 0 (-η)) := by
  have hs' := abs_le.mp hs
  have hm0 : 0 ≤ max 0 (-η) := le_max_left _ _
  have hm1 : -η ≤ max 0 (-η) := le_max_right _ _
  rcases le_total 0 (lam * (η - s)) with hx | hx
  · set x := lam * (η - s) with hxdef
    have h1 : thw x ≤ 2 * exp (-(x / √2)) := (thw_le_theta x).trans (innerTheta_le_two_exp hx)
    have hη1 : η - s ≤ x / (9 / 10) := by
      rw [le_div_iff₀ (by norm_num)]; nlinarith
    have habs : |η| + 3 ≤ 6 / 5 * x + 5 := by
      rcases le_total 0 η with h | h
      · rw [abs_of_nonneg h]; linarith
      · rw [abs_of_nonpos h]
        have : 0 ≤ η - s := by
          by_contra hneg; push Not at hneg
          have : lam * (η - s) < 0 := mul_neg_of_pos_of_neg (by linarith) hneg
          linarith
        linarith
    have h2 : x * exp (-(x / √2)) ≤ √2 := by
      have hs2 : 0 < √2 := by positivity
      have := mul_exp_neg_le_one (v := x / √2) (by positivity)
      have e : x * exp (-(x / √2)) = √2 * (x / √2 * exp (-(x / √2))) := by
        field_simp
      rw [e]
      calc √2 * (x / √2 * exp (-(x / √2))) ≤ √2 * 1 := mul_le_mul_of_nonneg_left this hs2.le
        _ = √2 := by ring
    have h3 : exp (-(x / √2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have : 0 ≤ x / √2 := by positivity
      linarith
    have hs2 : √2 ≤ 3 / 2 := sqrt_two_le_three_halves
    have hthw0 : 0 ≤ thw x := (thw_pos x).le
    calc thw x * (|η| + 3) ≤ (2 * exp (-(x / √2))) * (6 / 5 * x + 5) :=
          mul_le_mul h1 habs (by positivity) (by positivity)
      _ = 12 / 5 * (x * exp (-(x / √2))) + 10 * exp (-(x / √2)) := by ring
      _ ≤ 12 / 5 * (3 / 2) + 10 * 1 := by nlinarith [exp_pos (-(x / √2))]
      _ ≤ 14 * (1 + max 0 (-η)) := by nlinarith
  · have h1 : thw (lam * (η - s)) ≤ 1 := thw_le_one _
    have hthw0 : 0 ≤ thw (lam * (η - s)) := (thw_pos _).le
    have hηs : η ≤ s := by
      by_contra hneg; push Not at hneg
      have : 0 < lam * (η - s) := mul_pos (by linarith) (by linarith)
      linarith
    have habs : |η| + 3 ≤ 4 + max 0 (-η) := by
      rcases le_total 0 η with h | h
      · rw [abs_of_nonneg h]; linarith
      · rw [abs_of_nonpos h]; linarith
    calc thw (lam * (η - s)) * (|η| + 3) ≤ 1 * (4 + max 0 (-η)) :=
          mul_le_mul h1 habs (by positivity) (by norm_num)
      _ ≤ 14 * (1 + max 0 (-η)) := by linarith

set_option maxHeartbeats 64000000 in
/-- **Theorem `assemblev3:theorem`, Step 5** (the reaction interval of the cut
`Ẑ = 6 log(β₀e^κ)`, `κ ∈ [1/48, 1/24]`): at a fixed physical `ξ` with `ℓ̂ < ξ < R̂`, the temperature and fuel of
the matching zero are differentiable in `β` at `β₀`, with `|β₀wd| ≤ 200(1 + |ζ|₋)` and
`|β₀fd| ≤ 400(1 + |ζ|)f`, `ζ = c₀ + P_b(ξ - 1)`. -/
theorem mid_paramK (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ β₀ ≥ β₁, ∀ κc ∈ Icc (1 / 48 : ℝ) (1 / 24), ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ ξ : ℝ,
      aEll (β₀ * exp κc) (fcYK K K' β₀ κc ν) < ξ →
      ξ < aR (β₀ * exp κc) (fcYK K K' β₀ κc ν) →
      ∃ wd fd : ℝ, HasDerivAt (fun β => asmW K K' β ν (mZero K K' β ν) ξ) wd β₀ ∧
        HasDerivAt (fun β => asmF K K' β ν (mZero K K' β ν) ξ) fd β₀ ∧
        |β₀ * wd| ≤ 200 * (1 + max 0 (-(innerC0 + Pstar (mZero K K' β₀ ν).2.2.2.1 * (ξ - 1)))) ∧
        |β₀ * fd| ≤ 400 * (1 + |innerC0 + Pstar (mZero K K' β₀ ν).2.2.2.1 * (ξ - 1)|) *
          asmF K K' β₀ ν (mZero K K' β₀ ν) ξ := by
  obtain ⟨βV, hV⟩ := fixedCut_velocityK hF
  obtain ⟨βR, hR⟩ := recut_zero hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βI, hI⟩ := input_factsF hF
  obtain ⟨βH, hH⟩ := input_all_premisesF hF
  obtain ⟨Aμ, hAμ, hμc⟩ := hF.mu_curve
  set B := max (max (max βV βR) (max βZ βI)) (max βH (exp Aμ)) with hBdef
  refine ⟨B + 3, fun β₀ hβ₀ κc hκc ν hν ξ hξ1 hξ2 => ?_⟩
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
  obtain ⟨Φ, Φ₁, Θ, Θ₁, u1, -, u3, -, hvar⟩ := zoneAt_uderiv da hμd dl ds hregEv
  -- the evaluation point
  set ηc : ℝ → ℝ := fun r => innerC0 + Pstar (ac r) * (ξ - 1) with hηc
  have ha00 : 0 < ac 0 := by linarith [hb4.1, S₀.hac₁, S₀.hlog]
  have hηd : HasDerivAt ηc (PstarD (ac 0) * (β₀ / 4 * v.2.2.2.1) * (ξ - 1)) 0 :=
    ((hasDerivAt_Pstar_curve da ha00).mul_const (ξ - 1)).const_add innerC0
  have hZh0 : 0 < cutZ βh := S₀.Z_pos
  have hP0 : 0 < Pstar (ac 0) := Pstar_pos ha00
  have hη0 : -cutZ βh < ηc 0 ∧ ηc 0 < cutZ βh := by
    have e1 : aEll βh (fcYK K K' β₀ κc ν) = 1 - (cutZ βh + innerC0) / Pstar (ac 0) := by
      rw [← hY0]; rfl
    have e2 : aR βh (fcYK K K' β₀ κc ν) = 1 + (cutZ βh - innerC0) / Pstar (ac 0) := by
      rw [← hY0]; rfl
    rw [e1] at hξ1
    rw [e2] at hξ2
    have k1 : -(cutZ βh + innerC0) < Pstar (ac 0) * (ξ - 1) := by
      have := (div_lt_iff₀ hP0).mp (show -(cutZ βh + innerC0) / Pstar (ac 0) < ξ - 1 by
        rw [neg_div]; linarith)
      linarith
    have k2 : Pstar (ac 0) * (ξ - 1) < cutZ βh - innerC0 := by
      have := (lt_div_iff₀ hP0).mp (show ξ - 1 < (cutZ βh - innerC0) / Pstar (ac 0) by linarith)
      linarith
    constructor <;> simp only [hηc] <;> linarith
  have hηmem : ηc 0 ∈ Icc (-cutZ βh) (cutZ βh) := ⟨hη0.1.le, hη0.2.le⟩
  have hηev : ∀ᶠ r in 𝓝 (0 : ℝ), ηc r ∈ Ioo (-cutZ βh) (cutZ βh) :=
    hηd.continuousAt.eventually (isOpen_Ioo.mem_nhds hη0)
  -- the profile is the middle solution near `r = 0`
  have hξ0 : 0 ≤ ξ := by
    have h1 : 0 < aEll βh (fcYK K K' β₀ κc ν) := by
      rw [← hY0]
      show 0 < 1 - (cutZ βh + innerC0) / Pstar (ac 0)
      have := S₀.hPc₁
      have hc := innerC0_bounds
      have h2 : (cutZ βh + innerC0) / Pstar (ac 0) < 1 := by
        rw [div_lt_one hP0]
        have h3 := (S₀.hPwin _ hb4).1
        have h4 := S₀.hac₁
        have h5 := S₀.hlog
        have h6 := S₀.hβ
        have h7 := S₀.hbig
        have h8 : cutZ βh ≤ cutZ βh ^ 7 := by
          have : 1 ≤ cutZ βh := by linarith [S₀.Z_ge]
          calc cutZ βh = cutZ βh ^ 1 := (pow_one _).symm
            _ ≤ cutZ βh ^ 7 := pow_le_pow_right₀ this (by norm_num)
        have h9 : β₀ * 1 ≤ β₀ * mAc K K' β₀ ν :=
          mul_le_mul_of_nonneg_left (by linarith) hb0.le
        have h10 := S₀.hPc₁
        have hc1 : innerC0 ≤ 2 := by linarith [hc.2]
        linarith
      linarith
    linarith
  set F2 : ℝ → ℝ → ℝ := fun η r => (zoneAt 1000 innerC0 βh ν (ac r) (μc r) (lc r) (sc r)).1 η
    with hF2
  set D2 : ℝ → ℝ → ℝ := fun η r => (zoneAt 1000 innerC0 βh ν (ac r) (μc r) (lc r) (sc r)).2.2.1 η
    with hD2
  have hidW : ∀ᶠ r in 𝓝 (0 : ℝ), asmW K K' (Bc r) ν (mZero K K' (Bc r) ν) ξ =
      log (ν * Pstar (ac r) ^ 2 / 2) - F2 (ηc r) r + D2 (ηc r) r := by
    filter_upwards [hgood, hηev] with r hr hη
    rw [((hpt r hr).2.1 ξ hξ0).1]
    have k1 : ¬ ξ ≤ aEll βh (Y r) := by
      show ¬ ξ ≤ 1 - (cutZ βh + innerC0) / Pstar (ac r)
      have hP : 0 < Pstar (ac r) := Pstar_pos (by
        have := (hpt r hr).2.2.1; have := (hpt r hr).2.2.2.2.2.2.2.2.S.hac₁
        have := (hpt r hr).2.2.2.2.2.2.2.2.S.hlog
        linarith [((hpt r hr).2.2.1).1])
      have := hη.1
      simp only [hηc] at this
      intro hle
      have : 1 - ξ ≥ (cutZ βh + innerC0) / Pstar (ac r) := by linarith
      rw [ge_iff_le, div_le_iff₀ hP] at this
      linarith
    have k2 : ξ ≤ aR βh (Y r) := by
      show ξ ≤ 1 + (cutZ βh - innerC0) / Pstar (ac r)
      have hP : 0 < Pstar (ac r) := Pstar_pos (by
        have := (hpt r hr).2.2.2.2.2.2.2.2.S.hac₁
        have := (hpt r hr).2.2.2.2.2.2.2.2.S.hlog
        linarith [((hpt r hr).2.2.1).1])
      have := hη.2
      simp only [hηc] at this
      rw [← sub_le_iff_le_add', le_div_iff₀ hP]
      linarith
    simp only [asmWF, glue3, if_neg k1, if_pos k2, mPiece]
    rfl
  have hidF : ∀ᶠ r in 𝓝 (0 : ℝ), asmF K K' (Bc r) ν (mZero K K' (Bc r) ν) ξ = F2 (ηc r) r := by
    filter_upwards [hgood, hηev] with r hr hη
    rw [((hpt r hr).2.1 ξ hξ0).2]
    have hP : 0 < Pstar (ac r) := Pstar_pos (by
      have := (hpt r hr).2.2.2.2.2.2.2.2.S.hac₁
      have := (hpt r hr).2.2.2.2.2.2.2.2.S.hlog
      linarith [((hpt r hr).2.2.1).1])
    have k1 : ¬ ξ ≤ aEll βh (Y r) := by
      show ¬ ξ ≤ 1 - (cutZ βh + innerC0) / Pstar (ac r)
      have := hη.1
      simp only [hηc] at this
      intro hle
      have : 1 - ξ ≥ (cutZ βh + innerC0) / Pstar (ac r) := by linarith
      rw [ge_iff_le, div_le_iff₀ hP] at this
      linarith
    have k2 : ξ ≤ aR βh (Y r) := by
      show ξ ≤ 1 + (cutZ βh - innerC0) / Pstar (ac r)
      have := hη.2
      simp only [hηc] at this
      rw [← sub_le_iff_le_add', le_div_iff₀ hP]
      linarith
    simp only [asmFF, glue3, if_neg k1, if_pos k2, mPiece]
    rfl
  -- the matching hypotheses at `β₀`
  have habs0 : |log βh - log β₀| ≤ 1 / 12 := abs_le.mpr ⟨by linarith, by linarith⟩
  have H₀ : MatchHyp (matchDataF K K' β₀ βh ν) := hH β₀ (by linarith) βh hβh0 habs0 ν hν
  have hacmem : ac 0 ∈ Icc ((matchDataF K K' β₀ βh ν).ac - 1) ((matchDataF K K' β₀ βh ν).ac + 1) :=
    hb4
  have hws0 := (H₀.hw _ hacmem).comp 0 da
  have hws : HasDerivAt (fun r => log (ν * Pstar (ac r) ^ 2 / 2))
      ((matchDataF K K' β₀ βh ν).ws' (ac 0) * (β₀ / 4 * v.2.2.2.1)) 0 := hws0
  have hwsb : |(matchDataF K K' β₀ βh ν).ws' (ac 0)| ≤ 2 := H₀.hw_b _ hacmem
  -- the middle solution at `r = 0`
  obtain ⟨hzsol, -, -, -, -, hzpt, -, -⟩ := zoneAt_spec hreg0
  have hF2η : HasDerivAt (fun y => F2 y 0)
      ((zoneAt 1000 innerC0 βh ν (ac 0) (μc 0) (lc 0) (sc 0)).2.1 (ηc 0)) (ηc 0) :=
    (hzsol (ηc 0) hηmem).1
  have hD2η : HasDerivAt (fun y => D2 y 0)
      ((zoneAt 1000 innerC0 βh ν (ac 0) (μc 0) (lc 0) (sc 0)).2.2.2 (ηc 0)) (ηc 0) :=
    (hzsol (ηc 0) hηmem).2.2.1
  have hΦc : ContinuousWithinAt Φ (Icc (-cutZ βh) (cutZ βh)) (ηc 0) :=
    (hvar (ηc 0) hηmem).1.continuousAt.continuousWithinAt
  have hΘc : ContinuousWithinAt Θ (Icc (-cutZ βh) (cutZ βh)) (ηc 0) :=
    (hvar (ηc 0) hηmem).2.continuousAt.continuousWithinAt
  have hηev' : ∀ᶠ r in 𝓝 (0 : ℝ), ηc r ∈ Icc (-cutZ βh) (cutZ βh) :=
    hηev.mono fun r h => ⟨h.1.le, h.2.le⟩
  have hFc := u1.hasDerivAt_curve hηd hηev' hΦc hF2η
  have hDc := u3.hasDerivAt_curve hηd hηev' hΘc hD2η
  set F₁₀ := (zoneAt 1000 innerC0 βh ν (ac 0) (μc 0) (lc 0) (sc 0)).2.1 (ηc 0) with hF₁₀
  set D₁₀ := (zoneAt 1000 innerC0 βh ν (ac 0) (μc 0) (lc 0) (sc 0)).2.2.2 (ηc 0) with hD₁₀
  set η' := PstarD (ac 0) * (β₀ / 4 * v.2.2.2.1) * (ξ - 1) with hη'
  set ws' := (matchDataF K K' β₀ βh ν).ws' (ac 0) with hws'
  set Gw := ws' * (β₀ / 4 * v.2.2.2.1) - (Φ (ηc 0) + F₁₀ * η') + (Θ (ηc 0) + D₁₀ * η') with hGw
  set Gf := Φ (ηc 0) + F₁₀ * η' with hGf
  have hGwd : HasDerivAt (fun r => asmW K K' (Bc r) ν (mZero K K' (Bc r) ν) ξ) Gw 0 := by
    have h := (hws.fun_sub hFc).fun_add hDc
    exact h.congr_of_eventuallyEq hidW
  have hGfd : HasDerivAt (fun r => asmF K K' (Bc r) ν (mZero K K' (Bc r) ν) ξ) Gf 0 :=
    hFc.congr_of_eventuallyEq hidF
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
  have hffin : HasDerivAt (fun β => asmF K K' β ν (mZero K K' β ν) ξ) (Gf * (4 / β₀)) β₀ := by
    have h1 : HasDerivAt (fun r => asmF K K' (Bc r) ν (mZero K K' (Bc r) ν) ξ) Gf (ρ β₀) := by
      rw [hρ0]; exact hGfd
    have h2 := h1.comp β₀ hρ
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun β => ?_)
    simp only [Function.comp_apply, hBρ]
  -- the bounds of Lemma `zonev3:C1` at `η₀`
  obtain ⟨Φ₀, Φ₁₀', Θ₀, -, hΦ₀, -, hΘ₀, -, -, -, bΦ, bΘ, -⟩ :=
    zoneAt_C1_gen da hμd dl ds hla' hμ' (hl'.trans (by norm_num)) (hs'.trans (by norm_num))
      (hμsmall.trans (by norm_num)) hregEv (ηc 0) hηmem
  have eΦ : Φ (ηc 0) = Φ₀ := (u1.hasDerivAt hηmem).unique hΦ₀
  have eΘ : Θ (ηc 0) = Θ₀ := (u3.hasDerivAt hηmem).unique hΘ₀
  -- smallness of `ε`
  set ε₀ := zEps (ac 0) (Pstar (ac 0)) (cutZ βh) with hε₀
  have hε₀0 : 0 ≤ ε₀ := by simp only [hε₀, zEps]; positivity
  have hε₀c : ε₀ ≤ 32 * (mAc K K' β₀ ν * cutZ βh ^ 2 / Pstar (mAc K K' β₀ ν)) := S₀.zEps_le hb4
  have hsm := H₀.hsmall
  have hZge : 6 * 10 ^ 6 ≤ cutZ βh := S₀.Z_ge
  have hεc0 : 0 ≤ mAc K K' β₀ ν * cutZ βh ^ 2 / Pstar (mAc K K' β₀ ν) := H₀.hε
  have hεZ4 : ε₀ * cutZ βh ^ 4 ≤ 1 / 10 ^ 26 := by
    have h1 : (10 : ℝ) ^ 25 * (mAc K K' β₀ ν * cutZ βh ^ 2 / Pstar (mAc K K' β₀ ν)) *
        cutZ βh ^ 5 ≤ 1 / 1000 := hsm
    have h2 : ε₀ * cutZ βh ^ 4 ≤ 32 * (mAc K K' β₀ ν * cutZ βh ^ 2 / Pstar (mAc K K' β₀ ν)) *
        cutZ βh ^ 4 := mul_le_mul_of_nonneg_right hε₀c (by positivity)
    have h3 : (mAc K K' β₀ ν * cutZ βh ^ 2 / Pstar (mAc K K' β₀ ν)) * cutZ βh ^ 4 * cutZ βh ≤
        1 / 10 ^ 28 := by
      have : (mAc K K' β₀ ν * cutZ βh ^ 2 / Pstar (mAc K K' β₀ ν)) * cutZ βh ^ 4 * cutZ βh =
          (mAc K K' β₀ ν * cutZ βh ^ 2 / Pstar (mAc K K' β₀ ν)) * cutZ βh ^ 5 := by ring
      rw [this]; linarith
    have h4 : (mAc K K' β₀ ν * cutZ βh ^ 2 / Pstar (mAc K K' β₀ ν)) * cutZ βh ^ 4 ≤
        1 / 10 ^ 28 := by
      have h5 : 0 ≤ (mAc K K' β₀ ν * cutZ βh ^ 2 / Pstar (mAc K K' β₀ ν)) * cutZ βh ^ 4 := by
        positivity
      have hZ1' : 1 ≤ cutZ βh := by linarith
      have h6 : (mAc K K' β₀ ν * cutZ βh ^ 2 / Pstar (mAc K K' β₀ ν)) * cutZ βh ^ 4 ≤
          (mAc K K' β₀ ν * cutZ βh ^ 2 / Pstar (mAc K K' β₀ ν)) * cutZ βh ^ 4 * cutZ βh :=
        le_mul_of_one_le_right h5 hZ1'
      linarith
    linarith
  have hZ1 : 1 ≤ cutZ βh := by linarith
  have hεZ : ε₀ * cutZ βh ≤ ε₀ * cutZ βh ^ 4 := by
    apply mul_le_mul_of_nonneg_left _ hε₀0
    calc cutZ βh = cutZ βh ^ 1 := (pow_one _).symm
      _ ≤ cutZ βh ^ 4 := pow_le_pow_right₀ hZ1 (by norm_num)
  have hε : ε₀ ≤ ε₀ * cutZ βh := le_mul_of_one_le_right hε₀0 hZ1
  -- the pointwise middle facts at `η₀`
  obtain ⟨hFpos, -, hDb, hD1b, Δ, hFeq, hΔb⟩ := hzpt (ηc 0) hηmem
  have hen := zoneAt_energy hreg0 (ηc 0) hηmem
  set lam0 := lc 0 with hlam0
  set s₀ := sc 0 with hs₀
  set η₀ := ηc 0 with hη₀
  set x₀ := lam0 * (η₀ - s₀) with hx₀
  set x₁ := lam0 * (η₀ + Δ - s₀) with hx₁
  set W₀ := thw x₀ with hW₀
  have hlam1 := hb1.1
  have hlam2 := hb1.2
  have hs1 := hb2.1
  have hs2 := hb2.2
  have hΔ : |Δ| ≤ 1 / 1000 := by linarith [hΔb, hεZ, hεZ4]
  have hxx : |x₁ - x₀| ≤ 1 / 2 := by
    have e : x₁ - x₀ = lam0 * Δ := by simp only [hx₁, hx₀]; ring
    rw [e, abs_mul, abs_of_pos (by linarith)]
    calc lam0 * |Δ| ≤ 11 / 10 * (1 / 1000) := mul_le_mul hlam2 hΔ (abs_nonneg _) (by norm_num)
      _ ≤ 1 / 2 := by norm_num
  have he12 : exp (1 / 2 : ℝ) ≤ 2 := by
    calc exp (1 / 2 : ℝ) ≤ exp (log 2) := Real.exp_le_exp.mpr (by linarith [Real.log_two_gt_d9])
      _ = 2 := Real.exp_log (by norm_num)

  have hW₁ : thw x₁ ≤ 2 * W₀ := (thw_shift_le hxx).trans
    (mul_le_mul_of_nonneg_right he12 (thw_pos _).le)
  have hW₀₁ : W₀ ≤ 2 * thw x₁ := (thw_shift_le (by rw [abs_sub_comm]; exact hxx)).trans
    (mul_le_mul_of_nonneg_right he12 (thw_pos _).le)
  -- `|F'| ≤ 2ϑ'(x₁) ≤ 4W₀`
  have hFeq' : (zoneAt 1000 innerC0 βh ν (ac 0) (μc 0) (lc 0) (sc 0)).1 η₀ = innerTheta x₁ := hFeq
  have hF1b : |F₁₀| ≤ 4 * W₀ := by
    have hif : 0 < innerF (innerTheta x₁) := innerF_pos (innerTheta_pos _)
    have hD2 : (zoneAt 1000 innerC0 βh ν (ac 0) (μc 0) (lc 0) (sc 0)).2.2.1 η₀ ≤
        2 * log lam0 + 1 := by
      have := (abs_le.mp hDb).2; linarith [hε, hεZ, hεZ4]
    have hexpD : exp ((zoneAt 1000 innerC0 βh ν (ac 0) (μc 0) (lc 0) (sc 0)).2.2.1 η₀) ≤ 7 / 2 := by
      have h1 := Real.exp_le_exp.mpr hD2
      have h2 : exp (2 * log lam0 + 1) = lam0 ^ 2 * exp 1 := by
        rw [Real.exp_add, show 2 * log lam0 = log lam0 * 2 by ring, Real.exp_mul,
          Real.exp_log (by linarith)]
        norm_cast
      have h3 := Real.exp_one_lt_d9
      have h4 : lam0 ^ 2 ≤ 121 / 100 := by
        rw [sq]; have := mul_le_mul hlam2 hlam2 (by linarith) (by norm_num); linarith
      have h5 : lam0 ^ 2 * exp 1 ≤ 121 / 100 * 2.7182818286 :=
        mul_le_mul h4 h3.le (exp_pos 1).le (by norm_num)
      linarith
    rw [hFeq'] at hen
    have hsq : F₁₀ ^ 2 ≤ 4 * innerF (innerTheta x₁) := by
      have h1 := (abs_le.mp hen).2
      have h2 : 25 * (3 * 10 ^ 9 + 4) * ε₀ ≤ 1 / 100 := by linarith [hε, hεZ, hεZ4]
      have h3 : 0 ≤ exp ((zoneAt 1000 innerC0 βh ν (ac 0) (μc 0) (lc 0) (sc 0)).2.2.1 η₀) *
          innerF (innerTheta x₁) := by positivity
      have h4 : exp ((zoneAt 1000 innerC0 βh ν (ac 0) (μc 0) (lc 0) (sc 0)).2.2.1 η₀) *
          innerF (innerTheta x₁) ≤ 7 / 2 * innerF (innerTheta x₁) :=
        mul_le_mul_of_nonneg_right hexpD hif.le
      have h5 : 25 * (3 * 10 ^ 9 + 4) * ε₀ *
          (exp ((zoneAt 1000 innerC0 βh ν (ac 0) (μc 0) (lc 0) (sc 0)).2.2.1 η₀) *
            innerF (innerTheta x₁)) ≤ 1 / 100 *
          (exp ((zoneAt 1000 innerC0 βh ν (ac 0) (μc 0) (lc 0) (sc 0)).2.2.1 η₀) *
            innerF (innerTheta x₁)) := mul_le_mul_of_nonneg_right h2 h3
      linarith
    have h1 : |F₁₀| ≤ 2 * thw x₁ := by
      have h2 : √(F₁₀ ^ 2) ≤ √(4 * innerF (innerTheta x₁)) := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h2
      exact h2
    linarith
  -- `η'`
  have ha00' : 2 ≤ ac 0 := by linarith [hb4.1, S₀.hac₁, S₀.hlog]
  have hP4 : 4 ≤ Pstar (ac 0) := by
    have h1 := (S₀.hPwin _ hb4).1
    have h2 := S₀.hPc₁
    have h3 := S₀.hac₁
    have h4 := S₀.hlog
    have h9 : 1 * mAc K K' β₀ ν ≤ β₀ * mAc K K' β₀ ν :=
      mul_le_mul_of_nonneg_right S₀.hβ (by linarith)
    linarith
  have hPD := PstarD_le ha00' hP4
  have hPD0 := PstarD_pos ha00
  have hη'b : |η'| ≤ 3 / 5 * (|η₀| + 3) := by
    have e : |η'| = PstarD (ac 0) * (β₀ / 4 * v.2.2.2.1) * |ξ - 1| := by
      rw [hη', abs_mul, abs_mul, abs_of_pos hPD0, abs_of_pos (by linarith [ha'.1])]
    rw [e]
    have h1 : PstarD (ac 0) * |ξ - 1| ≤ Pstar (ac 0) * |ξ - 1| :=
      mul_le_mul_of_nonneg_right hPD (abs_nonneg _)
    have h2 : Pstar (ac 0) * |ξ - 1| = |η₀ - innerC0| := by
      have e2 : η₀ - innerC0 = Pstar (ac 0) * (ξ - 1) := by simp only [hη₀, hηc]; ring
      rw [e2, abs_mul, abs_of_pos hP0]
    have h3 : |η₀ - innerC0| ≤ |η₀| + 3 := by
      have hc := innerC0_bounds
      have := abs_sub η₀ innerC0
      have : |innerC0| ≤ 3 := abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
      linarith
    have h4 : PstarD (ac 0) * (β₀ / 4 * v.2.2.2.1) * |ξ - 1| =
        (PstarD (ac 0) * |ξ - 1|) * (β₀ / 4 * v.2.2.2.1) := by ring
    rw [h4]
    have h5 : PstarD (ac 0) * |ξ - 1| ≤ |η₀| + 3 := by rw [h2] at h1; linarith
    calc (PstarD (ac 0) * |ξ - 1|) * (β₀ / 4 * v.2.2.2.1) ≤ (|η₀| + 3) * (3 / 5) :=
          mul_le_mul h5 ha'.2 (by linarith [ha'.1]) (by positivity)
      _ = 3 / 5 * (|η₀| + 3) := by ring
  -- assembly
  have hthw := thw_mul_le (lam := lam0) (s := s₀) (η := η₀) hlam1 hlam2 (abs_le.mpr ⟨hs1, hs2⟩)
  have hW0 : 0 ≤ W₀ := (thw_pos _).le
  have hη3 : 0 ≤ |η₀| + 3 := by positivity
  have hzP : |zPhi0 lam0 s₀ (β₀ / 4 * v.1) (β₀ / 4 * v.2.1) η₀| ≤ W₀ * (|η₀| + 3) / 32 := by
    unfold zPhi0
    rw [abs_mul, abs_neg, abs_of_nonneg hW0]
    have h1 : |β₀ / 4 * v.1 * (η₀ - s₀)| ≤ 1 / 32 * (|η₀| + 1) := by
      rw [abs_mul]
      have : |η₀ - s₀| ≤ |η₀| + 1 := by
        have := abs_sub η₀ s₀; have : |s₀| ≤ 1 := abs_le.mpr ⟨hs1, hs2⟩; linarith
      exact mul_le_mul hl' this (abs_nonneg _) (by norm_num)
    have h2 : |lam0 * (β₀ / 4 * v.2.1)| ≤ 11 / 10 * (1 / 32) := by
      rw [abs_mul, abs_of_pos (by linarith)]
      exact mul_le_mul hlam2 hs' (abs_nonneg _) (by norm_num)
    have h3 := abs_sub (β₀ / 4 * v.1 * (η₀ - s₀)) (lam0 * (β₀ / 4 * v.2.1))
    have h4 : |β₀ / 4 * v.1 * (η₀ - s₀) - lam0 * (β₀ / 4 * v.2.1)| ≤ (|η₀| + 3) / 32 := by linarith
    calc W₀ * |β₀ / 4 * v.1 * (η₀ - s₀) - lam0 * (β₀ / 4 * v.2.1)| ≤ W₀ * ((|η₀| + 3) / 32) :=
          mul_le_mul_of_nonneg_left h4 hW0
      _ = W₀ * (|η₀| + 3) / 32 := by ring
  have hE1 : 10000 * (3 * 10 ^ 9 + 13) * ε₀ * cutZ βh ^ 4 * W₀ ≤ W₀ * (|η₀| + 3) / 1000 := by
    have h1 : 10000 * (3 * 10 ^ 9 + 13) * ε₀ * cutZ βh ^ 4 ≤ 1 / 1000 := by linarith [hεZ4]
    have h2 : W₀ ≤ W₀ * (|η₀| + 3) := le_mul_of_one_le_right hW0 (by linarith [abs_nonneg η₀])
    have h3 : 0 ≤ 10000 * (3 * 10 ^ 9 + 13) * ε₀ * cutZ βh ^ 4 := by positivity
    calc 10000 * (3 * 10 ^ 9 + 13) * ε₀ * cutZ βh ^ 4 * W₀ ≤ 1 / 1000 * W₀ :=
          mul_le_mul_of_nonneg_right h1 hW0
      _ ≤ 1 / 1000 * (W₀ * (|η₀| + 3)) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = W₀ * (|η₀| + 3) / 1000 := by ring
  have hΦb : |Φ₀| ≤ W₀ * (|η₀| + 3) * (1 / 32 + 1 / 1000) := by
    have h1 := abs_sub_abs_le_abs_sub Φ₀ (zPhi0 lam0 s₀ (β₀ / 4 * v.1) (β₀ / 4 * v.2.1) η₀)
    have h2 := abs_nonneg (Φ₁₀' - zPhi01 lam0 s₀ (β₀ / 4 * v.1) (β₀ / 4 * v.2.1) η₀)
    linarith
  have hΘb : |Θ₀| ≤ 1 / 10 := by
    have h1 : |2 * (β₀ / 4 * v.1 / lam0)| ≤ 2 * (1 / 32) / (9 / 10) := by
      rw [abs_mul, abs_div, abs_of_pos (by linarith : (0 : ℝ) < lam0), abs_two]
      have : |β₀ / 4 * v.1| / lam0 ≤ 1 / 32 / (9 / 10) :=
        div_le_div₀ (by norm_num) hl' (by norm_num) hlam1
      linarith
    have h2 : 20 * (3 * 10 ^ 9 + 13) * ε₀ * cutZ βh ≤ 1 / 1000 := by linarith [hεZ, hεZ4]
    have h3 := abs_sub_abs_le_abs_sub Θ₀ (2 * (β₀ / 4 * v.1 / lam0))
    linarith
  have hD1η : |D₁₀ * η'| ≤ 1 / 100 := by
    rw [abs_mul]
    have h1 : |η₀| ≤ cutZ βh := abs_le.mpr ⟨hηmem.1, hηmem.2⟩
    have h2 : |η'| ≤ 3 * cutZ βh := by linarith
    have h3 : |D₁₀| * |η'| ≤ (3 * 10 ^ 9 + 13) * ε₀ / cutZ βh * (3 * cutZ βh) :=
      mul_le_mul hD1b h2 (abs_nonneg _) (by positivity)
    have h4 : (3 * 10 ^ 9 + 13) * ε₀ / cutZ βh * (3 * cutZ βh) = 3 * (3 * 10 ^ 9 + 13) * ε₀ := by
      field_simp
    linarith [hε, hεZ, hεZ4]
  have hF1η : |F₁₀ * η'| ≤ 12 / 5 * (W₀ * (|η₀| + 3)) := by
    rw [abs_mul]
    calc |F₁₀| * |η'| ≤ (4 * W₀) * (3 / 5 * (|η₀| + 3)) :=
          mul_le_mul hF1b hη'b (abs_nonneg _) (by positivity)
      _ = 12 / 5 * (W₀ * (|η₀| + 3)) := by ring
  have hwsa : |ws' * (β₀ / 4 * v.2.2.2.1)| ≤ 6 / 5 := by
    rw [abs_mul]
    have : |β₀ / 4 * v.2.2.2.1| ≤ 3 / 5 := abs_le.mpr ⟨by linarith [ha'.1], ha'.2⟩
    calc |ws'| * |β₀ / 4 * v.2.2.2.1| ≤ 2 * (3 / 5) :=
          mul_le_mul hwsb this (abs_nonneg _) (by norm_num)
      _ = 6 / 5 := by norm_num
  have hζ : innerC0 + Pstar (mZero K K' β₀ ν).2.2.2.1 * (ξ - 1) = η₀ := by
    rw [← hac0]
  have hf0 : asmF K K' β₀ ν (mZero K K' β₀ ν) ξ = innerTheta x₁ := by
    have h := hidF.self_of_nhds
    rw [hBc0] at h
    rw [h]
    exact hFeq'
  refine ⟨Gw * (4 / β₀), Gf * (4 / β₀), hwfin, hffin, ?_⟩
  rw [hζ, hf0]
  have hm := le_max_left 0 (-η₀)
  constructor
  · have e : β₀ * (Gw * (4 / β₀)) = 4 * Gw := by field_simp
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h1 : |Gw| ≤ 6 / 5 + |Φ₀| + 12 / 5 * (W₀ * (|η₀| + 3)) + |Θ₀| + 1 / 100 := by
      rw [hGw, hGf, eΦ, eΘ]
      have := abs_add_le (ws' * (β₀ / 4 * v.2.2.2.1) - (Φ₀ + F₁₀ * η')) (Θ₀ + D₁₀ * η')
      have := abs_sub (ws' * (β₀ / 4 * v.2.2.2.1)) (Φ₀ + F₁₀ * η')
      have := abs_add_le Φ₀ (F₁₀ * η')
      have := abs_add_le Θ₀ (D₁₀ * η')
      linarith
    have hthw' : W₀ * (|η₀| + 3) ≤ 14 * (1 + max 0 (-η₀)) := hthw
    linarith
  · have e : β₀ * (Gf * (4 / β₀)) = 4 * Gf := by field_simp
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h1 : |Gf| ≤ |Φ₀| + 12 / 5 * (W₀ * (|η₀| + 3)) := by
      rw [hGf, eΦ]
      have := abs_add_le Φ₀ (F₁₀ * η')
      linarith
    have hWf : W₀ ≤ 2 * innerTheta x₁ := hW₀₁.trans (by linarith [thw_le_theta x₁])
    have h2 : W₀ * (|η₀| + 3) ≤ 2 * innerTheta x₁ * (3 * (1 + |η₀|)) :=
      mul_le_mul hWf (by linarith [abs_nonneg η₀]) hη3 (by linarith [innerTheta_pos x₁])
    have hth0 : 0 < innerTheta x₁ := innerTheta_pos _
    have hpos2 : 0 ≤ innerTheta x₁ * |η₀| := mul_nonneg hth0.le (abs_nonneg _)
    linarith



/-- The case of the cut `β₀e^{1/24}`. -/
theorem mid_param (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ β₀ ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ ξ : ℝ,
      aEll (β₀ * exp (1 / 24)) (fcY K K' β₀ ν) < ξ →
      ξ < aR (β₀ * exp (1 / 24)) (fcY K K' β₀ ν) →
      ∃ wd fd : ℝ, HasDerivAt (fun β => asmW K K' β ν (mZero K K' β ν) ξ) wd β₀ ∧
        HasDerivAt (fun β => asmF K K' β ν (mZero K K' β ν) ξ) fd β₀ ∧
        |β₀ * wd| ≤ 200 * (1 + max 0 (-(innerC0 + Pstar (mZero K K' β₀ ν).2.2.2.1 * (ξ - 1)))) ∧
        |β₀ * fd| ≤ 400 * (1 + |innerC0 + Pstar (mZero K K' β₀ ν).2.2.2.1 * (ξ - 1)|) *
          asmF K K' β₀ ν (mZero K K' β₀ ν) ξ := by
  obtain ⟨β₁, h⟩ := mid_paramK hF
  exact ⟨β₁, fun β₀ hβ₀ ν hν => h β₀ hβ₀ (1 / 24) ⟨by norm_num, le_rfl⟩ ν hν⟩

end ThermoBlowup
