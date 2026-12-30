/-
Copyright (c) 2026. All rights reserved.

# Theorem `uc8:pinned`, Steps 3 and 4: the pinned remainder on the strip

* `strip_poly`: the polynomial bookkeeping of `BurnRows.prelow_step3_and_4_point`;
* **`frame_strip`**: an eigen-column `φ`, `𝓛φ = λφ`, `|λ| ≤ 3a`, with `|φ| ≤ 5B` around the strip
  and a small fuel component beyond it satisfies `|φ − (ℓφ)F_a| ≤ N a⁹B/P` on `[x_c, x_h]`
  (integration of `u + v`, elimination of the constant by the translation mode, reduction of the
  order, and the pin).
-/
import ThermoBlowup.FrameProfile
import ThermoBlowup.FimiReduced

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.FrameCol

open ThermoBlowup.FastCol ThermoBlowup.Dyn ThermoBlowup.FimiSpec ThermoBlowup.BurnRows

/-! ### The polynomial bookkeeping of the strip step -/

set_option maxHeartbeats 1000000 in
/-- The amplitude `N_wp` of `BurnRows.prelow_step3_and_4_point` for a homogeneous column with
amplitude `5B`, `|z| ≤ 3a`, hot trace `B`, end step `1/(4a)`, relative error `C_ra⁶` and
`Z ≤ 4K_Za` is at most `C a⁹B`. -/
lemma strip_poly {a B KZ Cr Cred h₀ Z : ℝ} (ha : 1 ≤ a) (hB : 0 ≤ B) (hKZ : 1 ≤ KZ)
    (hCr : 0 ≤ Cr) (hCred : 0 ≤ Cred) (hh : 0 < h₀) (hZ0 : 0 ≤ Z) (hZ : Z ≤ 4 * KZ * a)
    {N_ep N_der N_cs N_F N_d0 N_ftot N_tr N_wp cF cd : ℝ}
    (hep : N_ep = 6 * (5 * B) / (1 / (4 * a)) +
      16 * (1 / (4 * a)) * (15 * a * B + 2 * (5 * B) + 0 + 4 * B))
    (hder : N_der = 4 * (5 * B) + 2 * (6 * (5 * B) + 4 * (15 * a * B) + 2 * 0))
    (hcs : N_cs = 2 * N_ep + 4 * (12 * a * N_der + 4 * (15 * a * B) + 2 * (5 * B) + 3 * 0))
    (hNF : N_F = 6 * (Cr * a ^ 6) * (5 * B) + 2 * Z ^ 2 * N_cs + 4 * a * N_der +
      2 * (15 * a * B) + 2 * (5 * B) + 2 * 0)
    (hd0 : N_d0 = 4 * (3 * B + N_ep + 5 * B + 2 * Z * N_F))
    (hftot : N_ftot = N_F + N_d0 / 2)
    (htr : N_tr = Cred * ((1 + Z) ^ 2 * N_ftot + Z * (N_ep + 5 * B) + 3 * B))
    (hwp : N_wp = N_tr + 2 * Z ^ 2 * N_cs + N_d0 +
      5 * B / h₀ * (Z + 4 + 3 * (Cr * a ^ 6)))
    (hcF : cF = 30 * Cr + 332800 * KZ ^ 2 + 840) (hcd : cd = 992 + 32 * KZ * cF) :
    0 ≤ N_wp ∧ N_wp ≤ (Cred * (25 * KZ ^ 2 * (cF + cd) + 980 * KZ + 3) + 332800 * KZ ^ 2 + cd +
      5 / h₀ * (4 * KZ + 4 + 3 * Cr)) * (a ^ 9 * B) := by
  have ha0 : 0 < a := by linarith
  have hKZ0 : 0 < KZ := by linarith
  have hmono : ∀ {j k : ℕ}, j ≤ k → a ^ j * B ≤ a ^ k * B := fun h =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha h) hB
  have m01 : B ≤ a * B := le_mul_of_one_le_left hB ha
  have hBa : B / a ≤ B := div_le_self hB ha
  have hBa0 : 0 ≤ B / a := by positivity
  have hZ2 : Z ^ 2 ≤ 16 * KZ ^ 2 * a ^ 2 := by
    have := pow_le_pow_left₀ hZ0 hZ 2
    have e : (4 * KZ * a) ^ 2 = 16 * KZ ^ 2 * a ^ 2 := by ring
    linarith
  have hZ1 : (1 + Z) ^ 2 ≤ 25 * KZ ^ 2 * a ^ 2 := by
    have h1 : 1 ≤ KZ * a := one_le_mul_of_one_le_of_one_le hKZ ha
    have h2 : 1 + Z ≤ 5 * KZ * a := by linarith
    have := pow_le_pow_left₀ (by linarith) h2 2
    have e : (5 * KZ * a) ^ 2 = 25 * KZ ^ 2 * a ^ 2 := by ring
    linarith
  -- `N_ep`
  have b1 : 0 ≤ N_ep ∧ N_ep ≤ 240 * (a * B) := by
    have e1 : 6 * (5 * B) / (1 / (4 * a)) = 120 * (a * B) := by field_simp; ring
    have e2 : 16 * (1 / (4 * a)) * (15 * a * B + 2 * (5 * B) + 0 + 4 * B) =
        60 * B + 56 * (B / a) := by field_simp; ring
    rw [hep, e1, e2]
    constructor
    · positivity
    · linarith
  have b2 : 0 ≤ N_der ∧ N_der ≤ 200 * (a * B) := by
    rw [hder]
    constructor
    · positivity
    · linarith
  have b3 : 0 ≤ N_cs ∧ N_cs ≤ 10400 * (a ^ 2 * B) := by
    have h1 : a * N_der ≤ a * (200 * (a * B)) := mul_le_mul_of_nonneg_left b2.2 ha0.le
    have h2 : 0 ≤ a * N_der := mul_nonneg ha0.le b2.1
    have h3 : a * B ≤ a ^ 2 * B := by have := hmono (j := 1) (k := 2) (by norm_num); rwa [pow_one] at this
    have h4 : a * (200 * (a * B)) = 200 * (a ^ 2 * B) := by ring
    have h5 : 0 ≤ a * B := by positivity
    rw [hcs]
    constructor
    · linarith [b1.1]
    · linarith [b1.2]
  have hcF0 : 0 ≤ cF := by rw [hcF]; positivity
  have b5 : 0 ≤ Z ^ 2 * N_cs ∧ Z ^ 2 * N_cs ≤ 166400 * KZ ^ 2 * (a ^ 4 * B) := by
    refine ⟨mul_nonneg (sq_nonneg _) b3.1, ?_⟩
    have := mul_le_mul hZ2 b3.2 b3.1 (by positivity)
    have e : 16 * KZ ^ 2 * a ^ 2 * (10400 * (a ^ 2 * B)) = 166400 * KZ ^ 2 * (a ^ 4 * B) := by ring
    linarith
  have b6 : 0 ≤ N_F ∧ N_F ≤ cF * (a ^ 6 * B) := by
    have h1 : a * N_der ≤ a * (200 * (a * B)) := mul_le_mul_of_nonneg_left b2.2 ha0.le
    have h2 : 0 ≤ a * N_der := mul_nonneg ha0.le b2.1
    have h3 := hmono (j := 1) (k := 6) (by norm_num)
    rw [pow_one] at h3
    have h4 := hmono (j := 2) (k := 6) (by norm_num)
    have h5 := mul_le_mul_of_nonneg_left (hmono (j := 4) (k := 6) (by norm_num))
      (by positivity : 0 ≤ 332800 * KZ ^ 2)
    have h6 : a * (200 * (a * B)) = 200 * (a ^ 2 * B) := by ring
    have h7 : 6 * (Cr * a ^ 6) * (5 * B) = 30 * Cr * (a ^ 6 * B) := by ring
    have h8 : 0 ≤ 30 * Cr * (a ^ 6 * B) := by positivity
    have h9 : 0 ≤ a * B := by positivity
    rw [hNF, h7]
    constructor
    · linarith [b5.1]
    · rw [hcF]; linarith [b5.2]
  have b7 : 0 ≤ Z * N_F ∧ Z * N_F ≤ 4 * KZ * cF * (a ^ 7 * B) := by
    refine ⟨mul_nonneg hZ0 b6.1, ?_⟩
    have := mul_le_mul hZ b6.2 b6.1 (by positivity)
    have e : 4 * KZ * a * (cF * (a ^ 6 * B)) = 4 * KZ * cF * (a ^ 7 * B) := by ring
    linarith
  have b8 : 0 ≤ N_d0 ∧ N_d0 ≤ cd * (a ^ 7 * B) := by
    have h3 := hmono (j := 1) (k := 7) (by norm_num)
    rw [pow_one] at h3
    rw [hd0]
    constructor
    · linarith [b7.1, b1.1]
    · rw [hcd]; linarith [b7.2, b1.2]
  have hcd0 : 0 ≤ cd := by rw [hcd]; positivity
  have b9 : 0 ≤ N_ftot ∧ N_ftot ≤ (cF + cd) * (a ^ 7 * B) := by
    have h3 := mul_le_mul_of_nonneg_left (hmono (j := 6) (k := 7) (by norm_num)) hcF0
    have h4 : 0 ≤ cd * (a ^ 7 * B) := by positivity
    rw [hftot]
    constructor
    · linarith [b6.1, b8.1]
    · linarith [b6.2, b8.2]
  have b10 : 0 ≤ (1 + Z) ^ 2 * N_ftot ∧
      (1 + Z) ^ 2 * N_ftot ≤ 25 * KZ ^ 2 * (cF + cd) * (a ^ 9 * B) := by
    refine ⟨mul_nonneg (sq_nonneg _) b9.1, ?_⟩
    have := mul_le_mul hZ1 b9.2 b9.1 (by positivity)
    have e : 25 * KZ ^ 2 * a ^ 2 * ((cF + cd) * (a ^ 7 * B)) =
        25 * KZ ^ 2 * (cF + cd) * (a ^ 9 * B) := by ring
    linarith
  have b11 : 0 ≤ Z * (N_ep + 5 * B) ∧ Z * (N_ep + 5 * B) ≤ 980 * KZ * (a ^ 9 * B) := by
    have h1 : 0 ≤ N_ep + 5 * B := by linarith [b1.1]
    refine ⟨mul_nonneg hZ0 h1, ?_⟩
    have h2 : N_ep + 5 * B ≤ 245 * (a * B) := by linarith [b1.2]
    have h3 := mul_le_mul hZ h2 h1 (by positivity)
    have h4 := mul_le_mul_of_nonneg_left (hmono (j := 2) (k := 9) (by norm_num))
      (by positivity : 0 ≤ 980 * KZ)
    have e : 4 * KZ * a * (245 * (a * B)) = 980 * KZ * (a ^ 2 * B) := by ring
    linarith
  have m9 : B ≤ a ^ 9 * B := by
    have := hmono (j := 0) (k := 9) (by norm_num); rwa [pow_zero, one_mul] at this
  have b12 : 0 ≤ N_tr ∧
      N_tr ≤ Cred * (25 * KZ ^ 2 * (cF + cd) + 980 * KZ + 3) * (a ^ 9 * B) := by
    rw [htr]
    refine ⟨mul_nonneg hCred (by linarith [b10.1, b11.1]), ?_⟩
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hCred
    linarith [b10.2, b11.2]
  have b13 : 0 ≤ 5 * B / h₀ * (Z + 4 + 3 * (Cr * a ^ 6)) ∧
      5 * B / h₀ * (Z + 4 + 3 * (Cr * a ^ 6)) ≤ 5 / h₀ * (4 * KZ + 4 + 3 * Cr) * (a ^ 9 * B) := by
    have h1 : 0 ≤ Z + 4 + 3 * (Cr * a ^ 6) := by positivity
    refine ⟨mul_nonneg (by positivity) h1, ?_⟩
    have h2 : (Z + 4 + 3 * (Cr * a ^ 6)) * B ≤ (4 * KZ + 4 + 3 * Cr) * (a ^ 9 * B) := by
      have h3 := mul_le_mul_of_nonneg_right hZ hB
      have h4 := hmono (j := 1) (k := 9) (by norm_num)
      rw [pow_one] at h4
      have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 4 * KZ)
      have h6 := mul_le_mul_of_nonneg_left (hmono (j := 6) (k := 9) (by norm_num))
        (by positivity : 0 ≤ 3 * Cr)
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 5 / h₀)
    have e1 : 5 * B / h₀ * (Z + 4 + 3 * (Cr * a ^ 6)) =
        5 / h₀ * ((Z + 4 + 3 * (Cr * a ^ 6)) * B) := by ring
    have e2 : 5 / h₀ * ((4 * KZ + 4 + 3 * Cr) * (a ^ 9 * B)) =
        5 / h₀ * (4 * KZ + 4 + 3 * Cr) * (a ^ 9 * B) := by ring
    linarith
  have h5 := mul_le_mul_of_nonneg_left (hmono (j := 4) (k := 9) (by norm_num))
    (by positivity : 0 ≤ 332800 * KZ ^ 2)
  have h7 := mul_le_mul_of_nonneg_left (hmono (j := 7) (k := 9) (by norm_num)) hcd0
  rw [hwp]
  constructor
  · linarith [b12.1, b5.1, b8.1, b13.1]
  · linarith [b12.2, b5.2, b8.2, b13.2]

/-! ### Steps 3 and 4: the pinned remainder on the strip -/

set_option maxHeartbeats 1000000 in
/-- **The pinned remainder on the strip** (paper lines 27331–27377, Steps 3 and 4): if the
eigen-column `φ = (u, v)`, `𝓛φ = λφ`, `|λ| ≤ 3a`, satisfies `|φ| ≤ 5B` on
`[x_c − 1/(4a), x_h + 1/(4a)]` and `|u| ≤ BP_s^{−4}` beyond `x_h`, then
`|φ − (ℓφ)F_a| ≤ N a⁹B/P` on `[x_c, x_h]`. -/
theorem frame_strip {ω : ℝ → ℝ} (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    {H K KZ Cr : ℝ} (hH : 0 ≤ H) (hKZ : 1 ≤ KZ) (hCr : 1 ≤ Cr) :
    ∃ N : ℝ, 1 ≤ N ∧ ∀ {ν β P Ps μ xc s xh Z : ℝ}, 1 / 2 ≤ ν → ν < 1 →
      FrameData H K KZ Cr ω ν β (refA ν β) P Ps μ xc s xh Z →
      ∀ D : ProfileCoupledData ν β (refA ν β), Continuous D.prof.E → Continuous D.prof.F →
      D.prof.μ ≤ 1 → 0 ≤ D.prof.μ →
      refColAt ν β (refA ν β) ∈ (ouDomain D.ha).prod (ouDomain D.ha) →
      (∀ x, 0 ≤ x → ouRep D.ha (refColAt ν β (refA ν β)).1 x = (refFaU ν β x : ℂ) ∧
        ouRep D.ha (refColAt ν β (refA ν β)).2 x = (refFaV ν β x : ℂ)) →
      ∀ (φ : (ouDomain D.ha).prod (ouDomain D.ha)) (lam : ℝ),
        D.linOp φ = (lam : ℂ) • (φ : H2Space (refA ν β)) → |lam| ≤ 3 * refA ν β →
        ∀ (B : ℝ) (u u' v : ℝ → ℂ) (c : ℂ), 0 ≤ B →
          u = ouRep D.ha (φ : H2Space (refA ν β)).1 → u' = ouRepD D.ha (φ : H2Space (refA ν β)).1 →
          v = ouRep D.ha (φ : H2Space (refA ν β)).2 →
          c = R10.pinX D.ha ω P (profW' ν β) (φ : H2Space (refA ν β)) →
          (∀ x ∈ Icc (xc - 1 / (4 * refA ν β)) (xh + 1 / (4 * refA ν β)),
            ‖u x‖ ≤ 5 * B ∧ ‖v x‖ ≤ 5 * B) →
          (∀ x ∈ Icc xh (xh + 1 / (4 * refA ν β)), ‖u x‖ ≤ B * Ps ^ (-(4 : ℝ))) →
          (‖u xh‖ ≤ B / Ps ^ 2 ∧ Ps⁻¹ * ‖u' xh‖ ≤ B / Ps ^ 2) →
          ∀ x ∈ Icc xc xh, ‖u x - c * (refFaU ν β x : ℂ)‖ ≤ N * refA ν β ^ 9 * B / P ∧
            ‖v x - c * (refFaV ν β x : ℂ)‖ ≤ N * refA ν β ^ 9 * B / P := by
  obtain ⟨h₀, hh₀⟩ : ∃ h₀, h₀ = -fundY1 0 := ⟨_, rfl⟩
  have hh : 0 < h₀ := by rw [hh₀]; exact edge_pos
  obtain ⟨Cred, hCred⟩ : ∃ Cred, Cred = max (1 / (-fundY1 0) ^ 2)
    (4 * Cplus ^ 2 * (2 * Real.exp 1) * Real.sqrt 2) := ⟨_, rfl⟩
  have hCred0 : 0 ≤ Cred := by
    rw [hCred]; exact le_trans (by positivity) (le_max_left _ _)
  obtain ⟨Cp, hCp⟩ : ∃ Cp, Cp = 2 * (|∫ η, ω η * deriv innerTheta η|⁻¹ * ∫ η, |ω η|) := ⟨_, rfl⟩
  have hCp0 : 0 ≤ Cp := by
    rw [hCp]
    exact mul_nonneg (by norm_num) (mul_nonneg (inv_nonneg.mpr (abs_nonneg _))
      (integral_nonneg fun _ => abs_nonneg _))
  obtain ⟨cF, hcF⟩ : ∃ cF, cF = 30 * Cr + 332800 * KZ ^ 2 + 840 := ⟨_, rfl⟩
  obtain ⟨cd, hcd⟩ : ∃ cd, cd = 992 + 32 * KZ * cF := ⟨_, rfl⟩
  obtain ⟨Cw, hCw⟩ : ∃ Cw, Cw = Cred * (25 * KZ ^ 2 * (cF + cd) + 980 * KZ + 3) +
    332800 * KZ ^ 2 + cd + 5 / h₀ * (4 * KZ + 4 + 3 * Cr) := ⟨_, rfl⟩
  have hcF0 : 0 ≤ cF := by rw [hcF]; positivity
  have hcd0 : 0 ≤ cd := by rw [hcd]; positivity
  have hCw1 : 1 ≤ Cw := by
    have h1 : 1 ≤ KZ ^ 2 := one_le_pow₀ hKZ
    have h2 : 0 ≤ Cred * (25 * KZ ^ 2 * (cF + cd) + 980 * KZ + 3) := by positivity
    have h3 : 0 ≤ 5 / h₀ * (4 * KZ + 4 + 3 * Cr) := by positivity
    rw [hCw]; linarith
  refine ⟨2 * (1 + 90 * Cp) * Cw, ?_, ?_⟩
  · have h1 : 0 ≤ Cp * Cw := by positivity
    linarith
  intro ν β P Ps μ xc s xh Z hν1 hν2 F D hEc hFc hμ1 hμ0 hdom hrep φ lam hφ hl3
    B u u' v c hB hu hu' hv hc hamp hhot htr
  obtain ⟨a, haeq⟩ : ∃ a, a = refA ν β := ⟨_, rfl⟩
  have hν0 : 0 < ν := by linarith
  have ha : 50000 ≤ refA ν β := F.ha
  have ha0 : 0 < refA ν β := by linarith
  have ha1 : 1 ≤ refA ν β := by linarith
  have hP0 : 0 < P := by linarith [F.hP12]
  have hPs0 : 0 < Ps := by linarith [F.hPs12]
  have hPsP : P ≤ 2 * Ps := by linarith [F.hPs1]
  have hPsP' : Ps ≤ 2 * P := by linarith [F.hPs2]
  have hlen0 : xc ≤ xh := F.hxcK.trans (F.hK1.trans (by
    have h1 := F.hs1.trans (F.hsK.trans F.hxhK)
    exact h1))
  have h4a : 1 / (4 * refA ν β) ≤ 1 / 100 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h4a0 : 0 < 1 / (4 * refA ν β) := by positivity
  have hU : coupledOp D.ha hν1 hν2.le D.prof.Vm D.prof.Bm (D.prof.Cm hν0) (D.prof.Rm hν0) φ =
      (lam : ℂ) • (φ : H2Space (refA ν β)) := hφ
  have hU0 : (lam : ℂ) • (φ : H2Space (refA ν β)) -
      coupledOp D.ha hν1 hν2.le D.prof.Vm D.prof.Bm (D.prof.Cm hν0) (D.prof.Rm hν0) φ = 0 := by
    rw [hU, sub_self]
  have hzn : ‖(lam : ℂ)‖ = |lam| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hform : R10.pairFormDomain D.ha (φ : H2Space (refA ν β)) :=
    R10.pairFormDomain.of_ouDomain φ.2
  have hFform : R10.pairFormDomain D.ha (refColAt ν β (refA ν β)) :=
    R10.pairFormDomain.of_ouDomain hdom
  have hEx : ∀ x, D.prof.E x = profE canonK canonK' β ν (mZero canonK canonK' β ν) x :=
    fun x => congrFun D.hE_eq x
  have hFx : ∀ x, D.prof.F x = profE canonK canonK' β ν (mZero canonK canonK' β ν) x *
      asmF canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0) := fun x => congrFun D.hF_eq x
  have hP1 : 1 ≤ P := by linarith [F.hP12]
  have hq1 : P ^ (-(H + 12)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith)
  have hxc := F.hxc
  have hxh := F.hxh
  have hZ0 : 0 ≤ Z := by linarith [F.hZ10]
  have hZPs : 16 * (refA ν β * Z) ≤ Ps := by
    have h1 := F.hlen
    have h2 : xh - xc = 2 * Z / Ps := by rw [hxc, hxh]; unfold xof; ring
    rw [h2, mul_div_assoc', div_le_one hPs0] at h1
    linarith
  have hZa : 50000 * Z ≤ refA ν β * Z := mul_le_mul_of_nonneg_right ha hZ0
  have hw' : ∀ x, 0 < x → profW' ν β x =
      asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x := by
    intro x hx; unfold profW'; simp only [hx.le, ↓reduceIte]
  have hpinc : R10.pinX D.ha ω P (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))
      (φ : H2Space (refA ν β)) = c := by
    rw [hc]; exact (FimiRed.pinX_congr D.ha ω P hw' _).symm
  have key := prelow_step3_and_4_point (K := canonK) (K' := canonK') (β := β)
    (y := mZero canonK canonK' β ν) D.prof D.ha ha1 hν1 hν2 hν0 hμ0 hμ1 hEc hFc D.hE_eq hFx
    (P := P) (Ps := Ps) (Z := Z) (h_end := 1 / (4 * refA ν β)) (N_amp := 5 * B) (N_g := 0)
    (N_z := 15 * refA ν β * B) (M_hd := B) (ε_rel := Cr * refA ν β ^ 6) (C_pin_c := Cp)
    (z := (lam : ℂ)) hP0 F.hPs12 hPsP hPsP' (by linarith [F.haP]) F.hZ10 (by linarith) h4a0 le_rfl
    (by positivity) le_rfl (by positivity) hB (by positivity)
    (F.hsmall.trans (by linarith [(fundY1_bounds 0).1]))
    (by
      rw [hzn]
      have := mul_le_mul_of_nonneg_right hl3 (by positivity : 0 ≤ 5 * B)
      linarith)
    (by rw [hzn]; linarith [F.haP]) (by rw [← hxc]; linarith [F.hxc1])
    (by rw [← hxh]; linarith [F.hxh2]) (by rw [← hxc]; linarith [F.hxc1])
    (by rw [← hxh]; linarith [F.hxh2]) F.hrel F.hW_den F.hcold_Y1'
    (fun x hx => by
      rw [← hxc] at hx
      have hx0 : 0 ≤ x := by linarith [hx.1, F.hxc1]
      obtain ⟨h1, h2⟩ := F.hcold x ⟨hx0, hx.2⟩
      rw [hEx, hFx]
      exact ⟨h1.trans hq1, h2.trans hq1⟩)
    (fun x hx => by
      rw [← hxh] at hx
      have hsx : s ≤ x := F.hsK.trans (F.hxhK.trans hx.1)
      have hx0 : 0 ≤ x := by linarith [F.hs1]
      rw [hEx, hFx]
      refine ⟨(F.hE x hx0).2.trans ?_, (F.hhot x hsx).trans hq1⟩
      have h1 := pow_le_pow_left₀ hP0.le (by linarith [F.hPs1] : P ≤ 101 / 99 * Ps) 2
      have h2 : (101 / 99 * Ps) ^ 2 = 10201 / 9801 * Ps ^ 2 := by ring
      linarith [sq_nonneg Ps])
    φ hU0 (gu := fun _ => 0) (gv := fun _ => 0) continuousOn_const continuousOn_const
    (Lp.coeFn_zero _ _ _) (Lp.coeFn_zero _ _ _) (fun x _ => by simp)
    (by rw [← hxc, ← hxh, ← hu, ← hv]; exact hamp)
    (by rw [← hxh, ← hu]; exact hhot)
    (by rw [← hxh, ← hu, ← hu']; exact htr) hω hωs
    (by rw [← hxc, ← hxh]; exact F.hpin_sub)
    (Fa := refColAt ν β (refA ν β)) hFform
    (fun x hx => by rw [(hrep x hx).1, refFaU_eq hx])
    (fun x hx => by rw [(hrep x hx).2, refFaV_eq hx])
    (by
      rw [← hxc, ← hxh]
      intro x hx
      have h1 := F.hstrip x hx
      have h2 := abs_nonneg (x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x)
      have h3 := abs_nonneg (x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2)
      have e : -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) - 2 =
          -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2) := by ring
      rw [abs_neg, e, abs_neg]
      constructor <;> linarith)
    F.hpin_den (by rw [hCp]) hCp0
  have hQ := key.2
  rw [← hxc, ← hxh] at hQ
  rw [hCred, hh₀] at hCw
  obtain ⟨hw0, hw1⟩ := strip_poly (a := refA ν β) (B := B) (KZ := KZ) (Cr := Cr)
    (Cred := max (1 / (-fundY1 0) ^ 2) (4 * Cplus ^ 2 * (2 * Real.exp 1) * Real.sqrt 2))
    (h₀ := -fundY1 0) (Z := Z) ha1 hB hKZ (by linarith) (by rw [← hCred]; exact hCred0)
    (by rw [← hh₀]; exact hh) hZ0 F.hZa rfl rfl rfl rfl rfl rfl rfl rfl hcF hcd
  rw [← hCw] at hw1
  -- the final comparison
  have hfin : ∀ {T Nw : ℝ}, 0 ≤ Nw → Nw ≤ Cw * (refA ν β ^ 9 * B) →
      T ≤ (1 + 90 * Cp) * Nw / Ps → T ≤ 2 * (1 + 90 * Cp) * Cw * refA ν β ^ 9 * B / P := by
    intro T Nw h0 h1 h2
    refine h2.trans ?_
    rw [div_le_div_iff₀ hPs0 hP0]
    have h3 : (1 + 90 * Cp) * Nw ≤ (1 + 90 * Cp) * (Cw * (refA ν β ^ 9 * B)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 : 0 ≤ (1 + 90 * Cp) * (Cw * (refA ν β ^ 9 * B)) := h3.trans' (by positivity)
    have h5 := mul_le_mul_of_nonneg_right h3 hP0.le
    have h6 := mul_le_mul_of_nonneg_left hPsP h4
    calc (1 + 90 * Cp) * Nw * P ≤ (1 + 90 * Cp) * (Cw * (refA ν β ^ 9 * B)) * P := h5
      _ ≤ (1 + 90 * Cp) * (Cw * (refA ν β ^ 9 * B)) * (2 * Ps) := h6
      _ = 2 * (1 + 90 * Cp) * Cw * refA ν β ^ 9 * B * Ps := by ring
  intro x hx
  have hx0 : 0 ≤ x := by linarith [hx.1, F.hxc1]
  obtain ⟨q1, q2⟩ := hQ x hx
  have hsm1 : c • (refColAt ν β (refA ν β)).1 ∈ formDomain D.ha :=
    (hFform.smul c).1
  have hsm2 : c • (refColAt ν β (refA ν β)).2 ∈ formDomain D.ha :=
    (hFform.smul c).2
  have r1 : ouRep D.ha (R10.pinProj D.ha ω P (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))
      (refColAt ν β (refA ν β)) (φ : H2Space (refA ν β))).1 x =
      u x - c * (refFaU ν β x : ℂ) := by
    unfold R10.pinProj
    rw [hpinc, Prod.fst_sub, Prod.smul_fst, ouRep_sub_of_mem' D.ha hform.1 hsm1
      (sub_mem_formDomain' D.ha hform.1 hsm1) hx0, ouRep_smul_of_mem D.ha c hFform.1 hsm1 hx0,
      (hrep x hx0).1, hu]
  have r2 : ouRep D.ha (R10.pinProj D.ha ω P (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))
      (refColAt ν β (refA ν β)) (φ : H2Space (refA ν β))).2 x =
      v x - c * (refFaV ν β x : ℂ) := by
    unfold R10.pinProj
    rw [hpinc, Prod.snd_sub, Prod.smul_snd, ouRep_sub_of_mem' D.ha hform.2 hsm2
      (sub_mem_formDomain' D.ha hform.2 hsm2) hx0, ouRep_smul_of_mem D.ha c hFform.2 hsm2 hx0,
      (hrep x hx0).2, hv]
  rw [r1] at q1
  rw [r2] at q2
  exact ⟨hfin hw0 hw1 q1, hfin hw0 hw1 q2⟩

end ThermoBlowup.FrameCol
