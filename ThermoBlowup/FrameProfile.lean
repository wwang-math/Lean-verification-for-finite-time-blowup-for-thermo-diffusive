/-
Copyright (c) 2026. All rights reserved.

# Theorem `uc8:pinned`: the profile facts of the constructed family

The hypotheses (H1)–(H5) in the form used for the frame columns, at the scales `P = P_b = P_*(a)` and
`P_s = P_max`, `|P_s/P − 1| ≤ 1/100` (`maxScale_near`):

* `FrameData`, **`frameData_family`**: for every `H ≥ 0` and every cut `K ≥ 190H + 2500` there are
  `K_Z`, `C_r` such that for all large `β`, uniformly in `½ ≤ ν < 1`: the strip
  `[x_c, x_h] = {|c₀ + P_s(x − 1)| ≤ K_Z log P_s}` contains `[x(−K), x(K)]`; `E, Ef ≤ P^{−H−12}` on
  `[0, x_c]`; `Ef ≤ P^{−H−12}` beyond `s = x(K_s)` and `E ≥ P²/2000` on `[s, 3]`; the relative
  comparison with the inner profile on the strip; and for `F_a = (−xf', −xw' − 2)`:
  `|F_a| ≤ 5P/2` on the strip, `|F_{a,v}| ≤ 2C_ra⁶` between `x(K)` and `x_h`,
  `|F_{a,v}(x_c)| ≥ h(0)P/2`.
-/
import ThermoBlowup.FrameColComplex
import ThermoBlowup.BurnRows3
import ThermoBlowup.FimiSpectralFamily
import ThermoBlowup.RelFinal
import ThermoBlowup.CentralPinLimit

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.FrameCol

open ThermoBlowup.FastCol ThermoBlowup.Dyn ThermoBlowup.FimiSpec ThermoBlowup.BurnRows

/-- `|P_max/P_b − 1| ≤ ε` for all large `β`, uniformly in `ν`. -/
lemma maxScale_near {ε : ℝ} (hε : 0 < ε) : ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
    |ThermoBlowup.refP canonK canonK' ν β / Dyn.refP ν β - 1| ≤ ε := by
  obtain ⟨βS, hS⟩ := asm_scale canonColdFamily
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βE, hE⟩ := scale_error_eventually hε
  refine ⟨max βS (max βZ βE), fun β hβ ν hν => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨h1, h2, h3⟩ := hβ
  obtain ⟨hy, hy0⟩ := hZ β h2 ν hν
  obtain ⟨Fa, ξm, hξm, hmax, -, hrat⟩ := hS β h1 ν hν _ hy hy0
  have hPm : ThermoBlowup.refP canonK canonK' ν β =
      asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm := by
    unfold ThermoBlowup.refP asmP
    rw [refWmax_eq hξm hmax]
  rw [hPm]
  exact hrat.trans ((mul_le_mul_of_nonneg_left Fa.hεβ (by positivity)).trans (hE β h3))

/-- `h(0) = −ϑ'(0) > 0`. -/
lemma edge_pos : 0 < -fundY1 0 := by linarith [(fundY1_bounds 0).2]

/-- `ϑ'·(−1) = √F(ϑ)`. -/
lemma thw_eq (η : ℝ) : thw η = -fundY1 η := by unfold thw fundY1; ring

/-- **The profile facts for the frame columns** at the scales `P = P_b` and `P_s = P_max`, with the
strip `[x_c, x_h] = {|c₀ + P_s(x − 1)| ≤ Z}`, `Z = K_Z log P_s`, which contains `[x(−K), x(K)]`, and
the start `s = x(K_s) < x(K)` of the hot region. -/
structure FrameData (H K KZ Cr : ℝ) (ω : ℝ → ℝ) (ν β a P Ps μ xc s xh Z : ℝ) : Prop where
  ha : 50000 ≤ a
  hexpP : Real.exp (a / 2) ≤ P
  hPa : P ≤ 4 * (1 + a) ^ 2 * Real.exp (a / 2)
  halog : a ≤ 3 * Real.log P
  hlogP : Real.log P ≤ a
  hP12 : (10 : ℝ) ^ 12 ≤ P
  hPs12 : (10 : ℝ) ^ 12 ≤ Ps
  hPs1 : 99 / 100 * P ≤ Ps
  hPs2 : Ps ≤ 101 / 100 * P
  haP : 2000 * a ≤ P
  hμ0 : 0 < μ
  hμ1 : μ ≤ 1
  hZ10 : 10 ≤ Z
  hZa : Z ≤ 4 * KZ * a
  hxc : xc = xof Ps innerC0 (-Z)
  hxh : xh = xof Ps innerC0 Z
  hxc1 : 9 / 10 ≤ xc
  hxcK : xc ≤ cutPoint (-K) P
  hK1 : cutPoint (-K) P ≤ 1
  hxhK : cutPoint K P ≤ xh
  hxh2 : xh ≤ 11 / 10
  hlen : 8 * a * (xh - xc) ≤ 1
  hlenP : P * (xh - xc) ≤ 9 * KZ * a
  hs1 : 1 ≤ s
  hsK : s ≤ cutPoint K P
  hgap : 90 * (H + 10) * Real.log P ≤ P * (cutPoint K P - s)
  hE : ∀ x, 0 ≤ x → 0 ≤ profE canonK canonK' β ν (mZero canonK canonK' β ν) x ∧
    profE canonK canonK' β ν (mZero canonK canonK' β ν) x ≤ 2 * P ^ 2
  hF : ∀ x, 0 ≤ x → 0 ≤ profE canonK canonK' β ν (mZero canonK canonK' β ν) x *
      asmF canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0) ∧
    profE canonK canonK' β ν (mZero canonK canonK' β ν) x *
      asmF canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0) ≤ 100 * P ^ 2
  hcold : ∀ x ∈ Icc 0 xc, profE canonK canonK' β ν (mZero canonK canonK' β ν) x ≤
      P ^ (-(H + 12)) ∧
    profE canonK canonK' β ν (mZero canonK canonK' β ν) x *
      asmF canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0) ≤ P ^ (-(H + 12))
  hhot : ∀ x, s ≤ x → profE canonK canonK' β ν (mZero canonK canonK' β ν) x *
    asmF canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0) ≤ P ^ (-(H + 12))
  hEhot : ∀ x ∈ Icc s 3, P ^ 2 / 2000 ≤ profE canonK canonK' β ν (mZero canonK canonK' β ν) x
  hfar : ∃ R₀ : ℝ, 0 < R₀ ∧ 4 ≤ a * R₀ ^ 2 ∧ ∀ x, R₀ < x →
    profE canonK canonK' β ν (mZero canonK canonK' β ν) x ≤ 1 ∧
      profE canonK canonK' β ν (mZero canonK canonK' β ν) x *
        asmF canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0) ≤ 1
  hrel : ∀ η ∈ Icc (-(Z + 1)) (Z + 1),
    |momQ canonK canonK' β ν (mZero canonK canonK' β ν) Ps η / innerQ η - 1| +
      |momF canonK canonK' β ν (mZero canonK canonK' β ν) Ps η / innerTheta η - 1| +
      |asmF' canonK canonK' β ν (mZero canonK canonK' β ν) (1 + (η - innerC0) / Ps) / Ps /
        (-thw η) - 1| ≤ Cr * a ^ 6 / Ps ∧
    |asmW' canonK canonK' β ν (mZero canonK canonK' β ν) (1 + (η - innerC0) / Ps) / Ps -
      thw η| ≤ Cr * a ^ 6 / Ps
  hsmall : Cr * a ^ 6 / Ps ≤ (-fundY1 0) / 100
  hW_den : (1 / 4 : ℝ) ≤ |∫ η in (-Z)..Z, fundY1 η * innerQ η * innerTheta η|
  hcold_Y1' : fundY1' (-Z) ≤ 1 / Ps
  hpin_sub : ∀ x, |innerC0 + P * (x - 1)| ≤ 1 → x ∈ Icc xc xh
  hpin_den : (1 / 2 : ℝ) ≤ |R10.pinNormDenom ω P
    (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))|
  hstrip : ∀ x ∈ Icc xc xh,
    |x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x| +
      |x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2| ≤ 5 / 2 * P
  hstripZ : ∀ x ∈ Icc (cutPoint K P) xh,
    |x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2| ≤ 2 * Cr * a ^ 6
  hedge : (-fundY1 0) / 2 * P ≤
    |xc * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) xc + 2|

set_option maxHeartbeats 2000000 in
/-- **The profile facts for the frame columns of the constructed family.** -/
theorem frameData_family {ω : ℝ → ℝ} (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) {H K : ℝ} (hH : 0 ≤ H)
    (hK : 190 * H + 2500 ≤ K) :
    ∃ KZ Cr : ℝ, 1 ≤ KZ ∧ 1 ≤ Cr ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν, 1 / 2 ≤ ν → ν < 1 →
      ∃ xc s xh Z : ℝ, FrameData H K KZ Cr ω ν β (refA ν β) (Dyn.refP ν β)
        (ThermoBlowup.refP canonK canonK' ν β) (refMu ν β) xc s xh Z := by
  obtain ⟨Ks, hKs⟩ : ∃ Ks, Ks = 100 * (H + 12) + 300 := ⟨_, rfl⟩
  obtain ⟨KZ, hKZ⟩ : ∃ KZ, KZ = max (4 * K) (4 / (-fundY1 0)) := ⟨_, rfl⟩
  have hKZ1 : 4 * K ≤ KZ := by rw [hKZ]; exact le_max_left _ _
  have hKZ2 : 4 / (-fundY1 0) ≤ KZ := by rw [hKZ]; exact le_max_right _ _
  have hK0 : 2500 ≤ K := by linarith
  have hh0 := edge_pos
  have hh1 : -fundY1 0 ≤ 1 := by linarith [(fundY1_bounds 0).1]
  obtain ⟨Cr', hCr'0, βr, hr⟩ := ext_relative canonColdFamily (Kc := KZ + 1) (by linarith)
  obtain ⟨Cr, hCr⟩ : ∃ Cr, Cr = Cr' + 3 := ⟨_, rfl⟩
  obtain ⟨βF, hF⟩ := fastProfile_family (H₁ := H + 12) (Kc := Ks) (by linarith) (by linarith)
  obtain ⟨βC, hC⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βA, hA⟩ := asm_facts canonColdFamily
  obtain ⟨βP, hP⟩ := maxScale_near (ε := 1 / 100) (by norm_num)
  obtain ⟨Ch, -, hHC⟩ := highv4_coefficients_family canonColdFamily hω hωs hd₀ (M := 1) one_pos
  obtain ⟨βh, hh⟩ := hHC (1 / 2) (by norm_num)
  obtain ⟨Zd, hZd⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp centralpin_limit.2) (1 / 4) (by norm_num))
  obtain ⟨P₁, -, hP₁⟩ := exists_log_pow_le (200 * KZ) 2
  obtain ⟨P₂, -, hP₂⟩ := exists_log_pow_le (200 * Cr * 3 ^ 6 / (-fundY1 0)) 6
  refine ⟨KZ, Cr, by linarith, by linarith, max (max (max βr βF) (max βC βZ))
    (max (max βA βP) (max (max βh (Real.exp (max 200 Zd))) (max (max P₁ P₂) (2 * 10 ^ 12)))),
    fun β hβ ν hν1 hν2 => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβr, hβF⟩, hβC, hβZ⟩, ⟨hβA, hβP⟩, ⟨hβh, hβe⟩, ⟨hβ1, hβ2⟩, hβ12⟩ := hβ
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  have F0 := hC β hβC ν hνI
  have FP := hF β hβF ν hν1 hν2
  have hrat := hP β hβP ν hνI
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν hνI
  have Fa := hA β hβA ν hνI _ hy hy0
  obtain ⟨ξm, hξm, hmax, hrel⟩ := hr β hβr ν hνI _ hy hy0
  obtain ⟨-, -, -, -, hpin, -⟩ := hh β hβh ν hνI
  obtain ⟨a, haeq⟩ : ∃ a, a = refA ν β := ⟨_, rfl⟩
  obtain ⟨P, hPeq⟩ : ∃ P, P = Dyn.refP ν β := ⟨_, rfl⟩
  obtain ⟨Ps, hPseq⟩ : ∃ Ps, Ps = ThermoBlowup.refP canonK canonK' ν β := ⟨_, rfl⟩
  have hPm : asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm = Ps := by
    rw [hPseq]
    unfold ThermoBlowup.refP asmP
    rw [refWmax_eq hξm hmax]
  have haa : (mZero canonK canonK' β ν).2.2.2.1 = a := by rw [haeq]; rfl
  have hPst : Pstar (mZero canonK canonK' β ν).2.2.2.1 = P := by rw [hPeq]; rfl
  rw [hPm, haa] at hrel
  rw [← haeq, ← hPeq] at FP
  rw [← hPeq, ← hPseq] at hrat
  have hE1 := Fa.hotE
  rw [hPst] at hE1
  have hηR := Fa.hηR
  rw [hPst] at hηR
  rw [← haeq, ← hPeq, ← hPseq]
  -- scales
  have ha : 50000 ≤ a := FP.ha
  have ha0 : 0 < a := by linarith
  have hPβ : β ≤ P := by rw [hPeq]; exact F0.hPβ
  have hP12 : (2 : ℝ) * 10 ^ 12 ≤ P := hβ12.trans hPβ
  have hP0 : 0 < P := by linarith
  have hβ0 : 0 < β := by linarith
  have halog : a ≤ 3 * Real.log P := by
    have h1 : a ≤ 3 * Real.log β := by rw [haeq]; exact F0.halog
    have h2 := Real.log_le_log hβ0 hPβ
    linarith
  have hlogPa : Real.log P ≤ a := by rw [hPeq, haeq]; exact F0.hlogP
  obtain ⟨hr1, hr2⟩ := abs_le.mp hrat
  have hPs1 : 99 / 100 * P ≤ Ps := by
    rw [div_sub_one hP0.ne', le_div_iff₀ hP0] at hr1; linarith
  have hPs2 : Ps ≤ 101 / 100 * P := by
    rw [div_sub_one hP0.ne', div_le_iff₀ hP0] at hr2; linarith
  have hPs0 : 0 < Ps := by linarith
  have hPs12 : (10 : ℝ) ^ 12 ≤ Ps := by linarith
  have hlogβ : max 200 Zd ≤ Real.log β := by
    rw [← Real.log_exp (max 200 Zd)]; exact Real.log_le_log (Real.exp_pos _) hβe
  have hlogP : max 200 Zd ≤ Real.log P := hlogβ.trans (Real.log_le_log hβ0 hPβ)
  have hl200 : 200 ≤ Real.log P := (le_max_left _ _).trans hlogP
  have hlZd : Zd ≤ Real.log P := (le_max_right _ _).trans hlogP
  have hlogs1 : Real.log P - 1 ≤ Real.log Ps := by
    have h1 := Real.log_le_log hP0 (by linarith : P ≤ 2 * Ps)
    rw [Real.log_mul two_ne_zero hPs0.ne'] at h1
    linarith [Real.log_two_lt_d9]
  have hlogs2 : Real.log Ps ≤ Real.log P + 1 := by
    have h1 := Real.log_le_log hPs0 (by linarith : Ps ≤ 2 * P)
    rw [Real.log_mul two_ne_zero hP0.ne'] at h1
    linarith [Real.log_two_lt_d9]
  obtain ⟨c1, c2⟩ := innerC0_bounds
  -- the thresholds
  have hT1 : 200 * KZ * Real.log P ^ 2 ≤ P := hP₁ P (hβ1.trans hPβ)
  have hKZ0 : 10000 ≤ KZ := by linarith
  have hlogsq : Real.log P * 1 ≤ Real.log P * Real.log P :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hsq : Real.log P ^ 2 = Real.log P * Real.log P := by ring
  have haP : 2000 * a ≤ P := by
    have h1 : 200 * 10000 * Real.log P ^ 2 ≤ 200 * KZ * Real.log P ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    linarith
  have hsmall : Cr * a ^ 6 / Ps ≤ (-fundY1 0) / 100 := by
    rw [div_le_iff₀ hPs0]
    have h1 := hP₂ P (hβ2.trans hPβ)
    rw [div_mul_eq_mul_div, div_le_iff₀ hh0] at h1
    have h2 : a ^ 6 ≤ (3 * Real.log P) ^ 6 := pow_le_pow_left₀ ha0.le halog 6
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 200 * Cr)
    have h4 : 200 * Cr * (3 * Real.log P) ^ 6 = 200 * Cr * 3 ^ 6 * Real.log P ^ 6 := by ring
    have h5 := mul_le_mul_of_nonneg_left hPs1 (by linarith : 0 ≤ (-fundY1 0) / 100)
    have h6 : 0 ≤ -fundY1 0 * P := by positivity
    have h7 : -fundY1 0 / 100 * (99 / 100 * P) = 99 / 10000 * (-fundY1 0 * P) := by ring
    linarith
  -- the strip
  obtain ⟨Z, hZeq⟩ : ∃ Z, Z = KZ * Real.log Ps := ⟨_, rfl⟩
  have hZlo : KZ * (Real.log P - 1) ≤ Z := by
    rw [hZeq]; exact mul_le_mul_of_nonneg_left hlogs1 (by linarith)
  have hZhi : Z ≤ KZ * (Real.log P + 1) := by
    rw [hZeq]; exact mul_le_mul_of_nonneg_left hlogs2 (by linarith)
  have hZK : 3 * (K * Real.log P) + 100 ≤ Z := by
    have h1 : 4 * K * (Real.log P - 1) ≤ KZ * (Real.log P - 1) :=
      mul_le_mul_of_nonneg_right hKZ1 (by linarith)
    have h2 := mul_le_mul_of_nonneg_left hl200 (by linarith : 0 ≤ K)
    linarith
  have hKl1 : 500000 ≤ K * Real.log P := by
    have := mul_le_mul hK0 hl200 (by norm_num) (by linarith)
    linarith
  have hKl2 : Real.log P ≤ K * Real.log P :=
    le_mul_of_one_le_left (by linarith) (by linarith)
  have hZ10 : 10 ≤ Z := by linarith
  have hZa : Z ≤ 4 * KZ * a := by
    have h1 : KZ * (Real.log P + 1) ≤ KZ * (2 * a) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : 0 ≤ KZ * a := mul_nonneg (by linarith) ha0.le
    linarith
  have hZP : 60 * (a * (Z + 2)) ≤ Ps := by
    have h1 : Z + 2 ≤ KZ * (Real.log P + 1) + 2 := by linarith
    have h2 : KZ * (Real.log P + 1) + 2 ≤ KZ * (101 / 100 * Real.log P) := by
      have h3 : KZ * 2 ≤ KZ * (1 / 100 * Real.log P) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    have h3 : a * (Z + 2) ≤ 3 * Real.log P * (KZ * (101 / 100 * Real.log P)) :=
      mul_le_mul halog (h1.trans h2) (by linarith) (by linarith)
    have h4 : 3 * Real.log P * (KZ * (101 / 100 * Real.log P)) =
        303 / 100 * (KZ * Real.log P ^ 2) := by ring
    linarith
  obtain ⟨xc, hxc⟩ : ∃ xc, xc = xof Ps innerC0 (-Z) := ⟨_, rfl⟩
  obtain ⟨xh, hxh⟩ : ∃ xh, xh = xof Ps innerC0 Z := ⟨_, rfl⟩
  have hxc' : xc = 1 - (Z + innerC0) / Ps := by rw [hxc]; unfold xof; ring
  have hxh' : xh = 1 + (Z - innerC0) / Ps := by rw [hxh]; unfold xof; ring
  have hZ2a : a * ((Z + 2) / Ps) ≤ 1 / 60 := by
    rw [mul_div_assoc', div_le_iff₀ hPs0]; linarith
  have hq0 : 0 ≤ (Z + 2) / Ps := div_nonneg (by linarith) hPs0.le
  have hq1 : (Z + 2) / Ps ≤ 1 / 100000 := by
    have h1 := mul_le_mul_of_nonneg_right ha hq0
    linarith
  have hd1 : (Z + innerC0) / Ps ≤ (Z + 2) / Ps := div_le_div_of_nonneg_right (by linarith) hPs0.le
  have hd2 : (Z - innerC0) / Ps ≤ (Z + 2) / Ps := div_le_div_of_nonneg_right (by linarith) hPs0.le
  have hd3 : 0 ≤ (Z + innerC0) / Ps := div_nonneg (by linarith) hPs0.le
  have hd4 : 0 ≤ (Z - innerC0) / Ps := div_nonneg (by linarith) hPs0.le
  -- comparison of the two scales
  have hcmp : ∀ {t T : ℝ}, 0 ≤ t → 2 * t ≤ T → t / P ≤ T / Ps := by
    intro t T ht htT
    rw [div_le_div_iff₀ hP0 hPs0]
    have h1 : t * Ps ≤ t * (2 * P) := mul_le_mul_of_nonneg_left (by linarith) ht
    have h2 := mul_le_mul_of_nonneg_right htT hP0.le
    linarith
  have hxcK : xc ≤ cutPoint (-K) P := by
    rw [hxc']; unfold cutPoint
    have h1 := hcmp (t := K * Real.log P + innerC0) (T := Z + innerC0) (by linarith) (by linarith)
    have h2 : (-K * Real.log P - innerC0) / P = -((K * Real.log P + innerC0) / P) := by ring
    linarith
  have hxhK : cutPoint K P ≤ xh := by
    rw [hxh']; unfold cutPoint
    have h1 := hcmp (t := K * Real.log P - innerC0) (T := Z - innerC0) (by linarith) (by linarith)
    linarith
  have hKsK : Ks + 90 * (H + 10) ≤ K := by rw [hKs]; linarith
  have hKsl : 0 ≤ (K - Ks) * Real.log P :=
    mul_nonneg (by linarith) (by linarith)
  have hcutc : cutPoint (-K) P ≤ 1 + (-(Ks * Real.log P) - innerC0) / P := by
    unfold cutPoint
    have : (-K * Real.log P - innerC0) / P ≤ (-(Ks * Real.log P) - innerC0) / P :=
      div_le_div_of_nonneg_right (by linarith) hP0.le
    linarith
  -- the start of the hot region
  obtain ⟨s, hs⟩ : ∃ s, s = 1 + (Ks * Real.log P - innerC0) / P := ⟨_, rfl⟩
  have hs1 : 1 ≤ s := by rw [hs]; exact FP.hxZ.1
  have hsK' : P * (cutPoint K P - s) = (K - Ks) * Real.log P := by
    rw [hs]; unfold cutPoint; field_simp; ring
  have hsaR : aR β (mZero canonK canonK' β ν) ≤ s := by
    have h1 : aR β (mZero canonK canonK' β ν) = 1 + (6 * Real.log β - innerC0) / P := by
      unfold cutZ at hηR
      field_simp; linarith
    rw [h1, hs]
    have h2 : Real.log β ≤ Real.log P := Real.log_le_log hβ0 hPβ
    have h3 : 6 * Real.log P ≤ Ks * Real.log P :=
      mul_le_mul_of_nonneg_right (by rw [hKs]; linarith) (by linarith)
    have : (6 * Real.log β - innerC0) / P ≤ (Ks * Real.log P - innerC0) / P :=
      div_le_div_of_nonneg_right (by linarith) hP0.le
    linarith
  -- the reference column on the strip
  have hη : ∀ x ∈ Icc xc xh, ∃ η ∈ Icc (-Z) Z, x = 1 + (η - innerC0) / Ps := by
    intro x hx
    refine ⟨innerC0 + Ps * (x - 1), ⟨?_, ?_⟩, by field_simp; ring⟩
    · have h1 : -((Z + innerC0) / Ps) ≤ x - 1 := by linarith [hx.1]
      have h2 := mul_le_mul_of_nonneg_left h1 hPs0.le
      have h3 : Ps * -((Z + innerC0) / Ps) = -(Z + innerC0) := by field_simp
      linarith
    · have h1 : x - 1 ≤ (Z - innerC0) / Ps := by linarith [hx.2]
      have h2 := mul_le_mul_of_nonneg_left h1 hPs0.le
      have h3 : Ps * ((Z - innerC0) / Ps) = Z - innerC0 := by field_simp
      linarith
  have hCr0 : 0 < Cr := by linarith
  have hεle : Cr' * a ^ 6 / Ps ≤ Cr * a ^ 6 / Ps :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hPs0.le
  have hε0 : 0 ≤ Cr * a ^ 6 / Ps := by positivity
  have hrel' : ∀ η ∈ Icc (-(Z + 1)) (Z + 1),
      |momQ canonK canonK' β ν (mZero canonK canonK' β ν) Ps η / innerQ η - 1| +
        |momF canonK canonK' β ν (mZero canonK canonK' β ν) Ps η / innerTheta η - 1| +
        |asmF' canonK canonK' β ν (mZero canonK canonK' β ν) (1 + (η - innerC0) / Ps) / Ps /
          (-thw η) - 1| ≤ Cr' * a ^ 6 / Ps ∧
      |asmW' canonK canonK' β ν (mZero canonK canonK' β ν) (1 + (η - innerC0) / Ps) / Ps -
        thw η| ≤ Cr' * a ^ 6 / Ps := by
    intro η hη
    have h1 : |η| ≤ (KZ + 1) * Real.log Ps := by
      have h2 : |η| ≤ Z + 1 := abs_le.mpr hη
      rw [hZeq] at h2
      linarith
    obtain ⟨h2, h3⟩ := hrel η h1
    exact ⟨h2, le_trans (le_add_of_nonneg_right (abs_nonneg _)) h3⟩
  have hcol : ∀ η ∈ Icc (-Z) Z,
      |asmF' canonK canonK' β ν (mZero canonK canonK' β ν) (1 + (η - innerC0) / Ps)| ≤
        101 / 100 * (Ps * thw η) ∧
      |asmW' canonK canonK' β ν (mZero canonK canonK' β ν) (1 + (η - innerC0) / Ps) -
        Ps * thw η| ≤ Cr' * a ^ 6 := by
    intro η hη
    obtain ⟨h1, h2⟩ := hrel' η ⟨by linarith [hη.1], by linarith [hη.2]⟩
    have ht := thw_pos η
    constructor
    · obtain ⟨X, hX⟩ : ∃ X, X = asmF' canonK canonK' β ν (mZero canonK canonK' β ν)
          (1 + (η - innerC0) / Ps) := ⟨_, rfl⟩
      rw [← hX] at h1 ⊢
      have h3 : |X / Ps / (-thw η) - 1| ≤ 1 / 100 := by
        have q1 := abs_nonneg (momQ canonK canonK' β ν (mZero canonK canonK' β ν) Ps η /
          innerQ η - 1)
        have q2 := abs_nonneg (momF canonK canonK' β ν (mZero canonK canonK' β ν) Ps η /
          innerTheta η - 1)
        linarith
      have h4 : |X / Ps / (-thw η)| ≤ 101 / 100 := by
        have := abs_sub_abs_le_abs_sub (X / Ps / (-thw η)) 1
        rw [abs_one] at this
        linarith
      rw [abs_div, abs_div, abs_neg, abs_of_pos ht, abs_of_pos hPs0, div_div,
        div_le_iff₀ (by positivity)] at h4
      exact h4
    · obtain ⟨X, hX⟩ : ∃ X, X = asmW' canonK canonK' β ν (mZero canonK canonK' β ν)
          (1 + (η - innerC0) / Ps) := ⟨_, rfl⟩
      rw [← hX] at h2 ⊢
      have h3 : X - Ps * thw η = Ps * (X / Ps - thw η) := by field_simp
      rw [h3, abs_mul, abs_of_pos hPs0]
      have := mul_le_mul_of_nonneg_left h2 hPs0.le
      have h4 : Ps * (Cr' * a ^ 6 / Ps) = Cr' * a ^ 6 := by field_simp
      linarith
  have hsmall' : Cr * a ^ 6 ≤ (-fundY1 0) / 100 * Ps := by
    rwa [div_le_iff₀ hPs0] at hsmall
  have ha6 : 1 ≤ a ^ 6 := one_le_pow₀ (by linarith)
  have hCra : Cr' * a ^ 6 + 3 * a ^ 6 = Cr * a ^ 6 := by rw [hCr]; ring
  have hxcpos : 9 / 10 ≤ xc := by rw [hxc']; linarith
  have hxh1 : xh ≤ 1 + 1 / 100000 := by rw [hxh']; linarith
  have hxch : xc ≤ xh := by rw [hxc', hxh']; linarith
  refine ⟨xc, s, xh, Z,
    { ha := ha
      hexpP := FP.hexpP
      hPa := ?_
      halog := halog
      hlogP := hlogPa
      hP12 := by linarith
      hPs12 := hPs12
      hPs1 := hPs1
      hPs2 := hPs2
      haP := haP
      hμ0 := Fa.hμ.1
      hμ1 := FP.hμ1
      hZ10 := hZ10
      hZa := hZa
      hxc := hxc
      hxh := hxh
      hxc1 := hxcpos
      hxcK := hxcK
      hK1 := ?_
      hxhK := hxhK
      hxh2 := by linarith
      hlen := ?_
      hlenP := ?_
      hs1 := hs1
      hsK := ?_
      hgap := ?_
      hE := FP.hE
      hF := FP.hF
      hcold := fun x hx => FP.hcold x ⟨hx.1, hx.2.trans (hxcK.trans hcutc)⟩
      hhot := fun x hx => FP.hhot x (by rw [← hs]; exact hx)
      hEhot := fun x hx => ?_
      hfar := FP.hfar
      hrel := fun η hη => ?_
      hsmall := hsmall
      hW_den := ?_
      hcold_Y1' := ?_
      hpin_sub := fun x hx => ?_
      hpin_den := ?_
      hstrip := fun x hx => ?_
      hstripZ := fun x hx => ?_
      hedge := ?_ }⟩
  · have h1 := (Pstar_le_poly (a := a) (by linarith)).2
    rw [Real.rpow_two] at h1
    rw [hPeq, haeq]
    rw [haeq] at h1
    exact h1
  · refine hcutc.trans ?_
    exact FP.hxc.2
  · have h1 : xh - xc ≤ 2 * ((Z + 2) / Ps) := by rw [hxc', hxh']; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 8 * a)
    linarith
  · have h1 : xh - xc = 2 * Z / Ps := by rw [hxc', hxh']; ring
    rw [h1, mul_div_assoc', div_le_iff₀ hPs0]
    have h2 : P * (2 * Z) ≤ P * (2 * (4 * KZ * a)) :=
      mul_le_mul_of_nonneg_left (by linarith) hP0.le
    have h3 : 9 * KZ * a * (99 / 100 * P) ≤ 9 * KZ * a * Ps :=
      mul_le_mul_of_nonneg_left hPs1 (by positivity)
    have h4 : 0 ≤ KZ * a * P := by positivity
    have h5 : P * (2 * (4 * KZ * a)) = 8 * (KZ * a * P) := by ring
    have h6 : 9 * KZ * a * (99 / 100 * P) = 891 / 100 * (KZ * a * P) := by ring
    linarith
  · have h1 : 0 ≤ P * (cutPoint K P - s) := by rw [hsK']; exact hKsl
    have := nonneg_of_mul_nonneg_right h1 hP0
    linarith
  · rw [hsK']
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  · have hx0 : 0 ≤ x := by linarith [hx.1]
    have h1 := (hE1 x (hsaR.trans hx.1)).1
    have h2 : profE canonK canonK' β ν (mZero canonK canonK' β ν) x =
        Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) := by
      unfold profE; rw [max_eq_left hx0]
    rw [h2]
    refine le_trans ?_ h1
    have hx1 : 1 ≤ x := hs1.trans hx.1
    refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
    have h3 : x ^ 2 ≤ 3 ^ 2 := pow_le_pow_left₀ hx0 hx.2 2
    linarith
  · obtain ⟨h1, h2⟩ := hrel' η hη
    exact ⟨h1.trans hεle, h2.trans hεle⟩
  · have h1 := hZd Z (by linarith)
    rw [Real.dist_eq] at h1
    have h2 := (abs_lt.mp h1).2
    have h4 := neg_le_abs (∫ η in (-Z)..Z, fundY1 η * innerQ η * innerTheta η)
    linarith
  · have h1 := fundY1'_cold_decay (by linarith : 0 ≤ Z)
    refine h1.trans ?_
    rw [one_div, ← Real.exp_log hPs0, ← Real.exp_neg]
    refine Real.exp_le_exp.mpr ?_
    have h2 : 4 ≤ KZ * (-fundY1 0) := (div_le_iff₀ hh0).mp hKZ2
    have h3 : 0 ≤ Real.log Ps := by linarith
    have h4 := mul_le_mul_of_nonneg_right h2 h3
    rw [hZeq]
    linarith
  · obtain ⟨h1, h2⟩ := abs_le.mp hx
    constructor
    · rw [hxc']
      have h3 : -(3 / P) ≤ x - 1 := by
        have h4 : -(3 : ℝ) ≤ (x - 1) * P := by linarith
        have h5 := (div_le_iff₀ hP0).mpr h4
        have h6 : -(3 : ℝ) / P = -(3 / P) := by ring
        linarith
      have h4 := hcmp (t := 3) (T := Z + innerC0) (by norm_num) (by linarith)
      linarith
    · rw [hxh']
      have h3 : x - 1 ≤ 3 / P := by
        rw [le_div_iff₀ hP0]; linarith
      have h4 := hcmp (t := 3) (T := Z - innerC0) (by norm_num) (by linarith)
      linarith
  · have e : R10.pinNormDenom ω P (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) =
        pinRaw ω (Pstar (mZero canonK canonK' β ν).2.2.2.1)
          (fun x => -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) - 2) := by
      rw [hPst]; rfl
    rw [e]
    have h1 := (abs_le.mp hpin).1
    have h2 := le_abs_self (pinRaw ω (Pstar (mZero canonK canonK' β ν).2.2.2.1)
      (fun x => -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) - 2))
    linarith
  · obtain ⟨η, hηI, hηx⟩ := hη x hx
    obtain ⟨h1, h2⟩ := hcol η hηI
    rw [← hηx] at h1 h2
    have ht1 := thw_le_one η
    have ht0 := thw_pos η
    have hx0 : 0 ≤ x := by linarith [hx.1]
    have hx1 : x ≤ 1 + 1 / 100000 := hx.2.trans hxh1
    have h3 : Ps * thw η ≤ Ps := mul_le_of_le_one_right hPs0.le ht1
    have h4 : |asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x| ≤ Ps + Cr' * a ^ 6 := by
      have := abs_sub_abs_le_abs_sub (asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x)
        (Ps * thw η)
      rw [abs_of_nonneg (by positivity : 0 ≤ Ps * thw η)] at this
      linarith
    have h5 := abs_add_le (x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) 2
    rw [abs_mul, abs_of_nonneg hx0, abs_two] at h5
    rw [abs_mul, abs_of_nonneg hx0]
    have h6 : x * |asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x| ≤
        (1 + 1 / 100000) * (101 / 100 * Ps) :=
      mul_le_mul hx1 (h1.trans (by linarith)) (abs_nonneg _) (by norm_num)
    have h7 : x * |asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x| ≤
        (1 + 1 / 100000) * (Ps + Cr' * a ^ 6) :=
      mul_le_mul hx1 h4 (abs_nonneg _) (by norm_num)
    have h8 : Cr' * a ^ 6 ≤ 1 / 100 * Ps := by
      have : -fundY1 0 / 100 * Ps ≤ 1 / 100 * Ps :=
        mul_le_mul_of_nonneg_right (by linarith) hPs0.le
      linarith
    linarith
  · obtain ⟨η, hηI, hηx⟩ := hη x ⟨(hxcK.trans (by
      unfold cutPoint
      have : (-K * Real.log P - innerC0) / P ≤ (K * Real.log P - innerC0) / P :=
        div_le_div_of_nonneg_right (by linarith) hP0.le
      linarith)).trans hx.1, hx.2⟩
    obtain ⟨-, h2⟩ := hcol η hηI
    rw [← hηx] at h2
    have ht0 := thw_pos η
    have hx0 : 0 ≤ x := by
      have : 1 ≤ cutPoint K P := by
        unfold cutPoint
        have : 0 ≤ (K * Real.log P - innerC0) / P := div_nonneg (by linarith) hP0.le
        linarith
      linarith [hx.1]
    have hx1 : x ≤ 1 + 1 / 100000 := hx.2.trans hxh1
    -- `P_s h(η) ≤ 1`
    have hηlo : 4 * Real.log P ≤ η := by
      have h3 : (K * Real.log P - innerC0) / P ≤ (η - innerC0) / Ps := by
        have h4 := hx.1
        rw [hηx] at h4
        unfold cutPoint at h4
        linarith
      rw [div_le_div_iff₀ hP0 hPs0] at h3
      have h4 : (K * Real.log P - innerC0) * (99 / 100 * P) ≤
          (K * Real.log P - innerC0) * Ps := mul_le_mul_of_nonneg_left hPs1 (by linarith)
      have h5 : (K * Real.log P - innerC0) * (99 / 100) * P ≤ (η - innerC0) * P := by linarith
      have h6 := le_of_mul_le_mul_right h5 hP0
      have h7 : 2500 * Real.log P ≤ K * Real.log P :=
        mul_le_mul_of_nonneg_right hK0 (by linarith)
      linarith
    have hη0 : 0 ≤ η := by linarith
    have h3 : thw η ≤ 2 * Real.exp (-(2 * Real.log P)) := by
      refine (thw_le_theta η).trans ((innerTheta_le_two_exp hη0).trans ?_)
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      have hs2 : √2 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have h4 : η / 2 ≤ η / √2 :=
        div_le_div_of_nonneg_left hη0 (Real.sqrt_pos.mpr (by norm_num)) hs2
      linarith
    have h4 : Ps * thw η ≤ 1 := by
      have h5 : Real.exp (-(2 * Real.log P)) = 1 / P ^ 2 := by
        rw [Real.exp_neg, show 2 * Real.log P = ((2 : ℕ) : ℝ) * Real.log P by norm_num,
          Real.exp_nat_mul, Real.exp_log hP0, one_div]
      rw [h5] at h3
      have h6 := mul_le_mul hPs2 h3 ht0.le (by positivity)
      refine h6.trans ?_
      have h7 : 101 / 100 * P * (2 * (1 / P ^ 2)) = 202 / 100 / P := by field_simp; norm_num
      rw [h7, div_le_one hP0]
      linarith
    have h5 : |asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x| ≤ 1 + Cr' * a ^ 6 := by
      have := abs_sub_abs_le_abs_sub (asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x)
        (Ps * thw η)
      rw [abs_of_nonneg (by positivity : 0 ≤ Ps * thw η)] at this
      linarith
    have h6 := abs_add_le (x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) 2
    rw [abs_mul, abs_of_nonneg hx0, abs_two] at h6
    have h7 : x * |asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x| ≤
        2 * (1 + Cr' * a ^ 6) :=
      mul_le_mul (by linarith) h5 (abs_nonneg _) (by norm_num)
    linarith
  · obtain ⟨-, h2⟩ := hcol (-Z) ⟨le_rfl, by linarith⟩
    have e : 1 + (-Z - innerC0) / Ps = xc := by rw [hxc]; rfl
    rw [e] at h2
    have h3 : -fundY1 0 ≤ thw (-Z) := by
      rw [← thw_eq]; exact thw_anti (by linarith)
    have h4 := (abs_le.mp h2).1
    have h5 := mul_le_mul_of_nonneg_left h3 hPs0.le
    have h6 : 97 / 100 * (-fundY1 0 * Ps) ≤
        asmW' canonK canonK' β ν (mZero canonK canonK' β ν) xc := by
      have h7 : 0 ≤ -fundY1 0 * Ps := by positivity
      linarith
    have h7 : 0 ≤ -fundY1 0 * Ps := by positivity
    have h8 : 9 / 10 * (97 / 100 * (-fundY1 0 * Ps)) ≤
        xc * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) xc :=
      mul_le_mul hxcpos h6 (by positivity) (by linarith)
    refine le_trans ?_ (le_abs_self _)
    have h9 := mul_le_mul_of_nonneg_left hPs1 hh0.le
    have h10 : 0 ≤ -fundY1 0 * P := by positivity
    linarith

end ThermoBlowup.FrameCol
