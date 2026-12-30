/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# The actual cold raw forcing and gradients (Corollary `coldgradv5:physical`)

For the constructed profile family and a chart with the gauge `(coldtrajv5:gauge)`, the raw
perturbations `(u, v)` of the cold interval `0 ≤ x ≤ ζ(s)` satisfy

  `u_s = νu_xx − a_eff x u_x + εu + G_u`,  `G_u = e(f − ḟ) + 2μbf + cF_{a,u} − 𝔑`,
  `v_s = v_xx − a_eff x v_x + εv + G_v`,  `G_v = cF_{a,v} + εy_h − eẇ₀ + L𝔑`.

This file proves Corollary `coldgradv5:physical` for the family
(`coldgradv5_physical_family`, `coldgradv5_physical_family_full`): under the hypotheses of the
cold-depth theorem, a bound `|u_x| + |v_x| ≤ N(a)P_bΔ` for the derivative trace at the cut and
the initial weighted gradient bounds, on the whole moving cold interval and uniformly in its
time length,

  `m_ν|u_x| ≤ N(a)μP_bΔ`,  `m₁|v_x| ≤ N(a)Δ`,

and hence the pointwise and integral bounds of `(coldgradv5:physicalpoint)` and
`(coldgradv5:physicalmass)`.

The steps, as in the paper:
* the undifferentiated forcing: `sup m_ν|G_u| ≤ N(a)μP_bΔ` from the fuel cancellation (H8)
  (`profile_H8_fdot`, `profile_H8_flux`), and `sup m₁|G_v| ≤ N(a)Δ` from the thermal flux and
  the depth of the reference profile (`cold_forcing_u`, `cold_forcing_v`); the reaction
  remainder `𝔑` is below both scales by the cold-depth theorem with `J = 4`;
* the envelopes are fixed powers of `a`, `e^{a/2}`, `e^{−a/(2ν)}` and `β`, slowly varying along
  the chart (`cold_env_deriv`, `cold_grad_chart_data`);
* the gradient estimate from undifferentiated forcing (`coldgrad_sup_core`,
  `ColdGradCoupling.lean`) with `d = k = ν` and with `d = k = 1`; the initial term is absorbed
  into the current envelope by its slow logarithmic variation (`env_absorb`,
  `coldgrad_sup_absorbed`);
* the weights at the cut: `m_k(ζ) ≤ e·e^{−a/(2k)}` (`cold_zeta_weight`), `e^{−a/(2ν)} ≤ μ`,
  `e^{a/2} ≤ P_b`;
* the integrals of `(coldgradv5:physicalmass)` by integration of the pointwise bounds
  (`cold_physical_conclusions`, `cold_physical_scales`).
-/
import ThermoBlowup.ColdGradCoupling
import ThermoBlowup.ColdDepthFamily
import ThermoBlowup.FuelValueDeriv
import ThermoBlowup.ProfileH8

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup


variable {K K' : ℝ → ℝ → ℝ}

/-! ### The reference facts for the cold gradient estimate -/

/-- The reference estimates on the cold interval used by the gradient estimate, in addition to
`ColdFacts`: two-sided bounds for `μ` and `P_b`, and the fuel cancellation (H8). -/
structure ColdGradFacts (K K' : ℝ → ℝ → ℝ) (ν Kc CH β : ℝ) : Prop where
  cf : ColdFacts K K' ν Kc β
  hbigK : 768 * (Kc + 1) ≤ famA K K' ν β
  hmu_lo : exp (-(famA K K' ν β / (2 * ν))) ≤ famMu K K' ν β
  hmu_hi : famMu K K' ν β ≤ 2 * famA K K' ν β ^ 2 * exp (-(famA K K' ν β / (2 * ν)))
  hPb_hi : Pstar (famA K K' ν β) ≤ 4 * famA K K' ν β * exp (famA K K' ν β / 2)
  hfdot : ∀ x, |x| ≤ coldZeta Kc (famA K K' ν β) →
    ∃ fd : ℝ, HasDerivAt (fun β' => refF K K' ν β' x) fd β ∧
      exp (-(famA K K' ν β * x ^ 2 / (2 * ν))) * |refF K K' ν β x - β * fd| ≤
        CH * famA K K' ν β * famMu K K' ν β * Pstar (famA K K' ν β)
  hDf : ∀ x, |x| ≤ coldZeta Kc (famA K K' ν β) →
    exp (-(famA K K' ν β * x ^ 2 / (2 * ν))) * |x * refF' K K' ν β x| ≤
      4 * famMu K K' ν β * Pstar (famA K K' ν β)

/-- Two-sided bounds for `μ` from its asymptotics. -/
lemma mu_two_sided {ν a μ : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (ha : 50000 ≤ a)
    (hμ : |μ - a * √(2 * a / (π * ν)) * exp (-(a / (2 * ν)))| ≤
      5 / a * (a * √(2 * a / (π * ν)) * exp (-(a / (2 * ν))))) :
    exp (-(a / (2 * ν))) ≤ μ ∧ μ ≤ 2 * a ^ 2 * exp (-(a / (2 * ν))) := by
  obtain ⟨hν1, hν2⟩ := hν
  have hν0 : 0 < ν := by linarith
  have ha0 : 0 < a := by linarith
  have hE : 0 < exp (-(a / (2 * ν))) := exp_pos _
  have hπ3 := Real.pi_gt_three
  have hπ4 := Real.pi_le_four
  have hπν0 : 0 < π * ν := by positivity
  have hs1 : 1 ≤ √(2 * a / (π * ν)) := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
    apply Real.sqrt_le_sqrt
    rw [le_div_iff₀ hπν0]
    nlinarith
  have hs2 : √(2 * a / (π * ν)) ≤ a := by
    rw [Real.sqrt_le_left ha0.le, div_le_iff₀ hπν0]
    have h1 : 3 / 2 ≤ π * ν := by nlinarith
    nlinarith [sq_nonneg a]
  obtain ⟨M, hM⟩ : ∃ M, M = a * √(2 * a / (π * ν)) * exp (-(a / (2 * ν))) := ⟨_, rfl⟩
  rw [← hM] at hμ
  have hMlo : a * exp (-(a / (2 * ν))) ≤ M := by
    rw [hM]
    have := mul_le_mul_of_nonneg_left hs1 ha0.le
    nlinarith
  have hMhi : M ≤ a ^ 2 * exp (-(a / (2 * ν))) := by
    rw [hM]
    have := mul_le_mul_of_nonneg_left hs2 ha0.le
    nlinarith
  have hM0 : 0 ≤ M := le_trans (by positivity) hMlo
  have h5 : 5 / a ≤ 1 / 2 := by
    rw [div_le_iff₀ ha0]; linarith
  have h6 : 5 / a * M ≤ 1 / 2 * M := mul_le_mul_of_nonneg_right h5 hM0
  obtain ⟨hl, hu⟩ := abs_le.mp hμ
  constructor
  · nlinarith
  · nlinarith

/-- The cut inclusion: the cold interval of cut `K_c ≥ 21` lies inside the interval of (H8)
with `M = 10`. -/
lemma cold_cut_inclusion {Kc Pb P : ℝ} (hKc : 21 ≤ Kc) (hlogPb : 10 ^ 6 ≤ log Pb) (hPb : 0 < Pb)
    (hP1 : Pb / 2 ≤ P) (hP2 : P ≤ 2 * Pb) :
    1 - (Kc * log Pb + innerC0) / Pb ≤ 1 + (-(10 * log P) - innerC0) / P := by
  have hc := innerC0_bounds
  have hP0 : 0 < P := by linarith
  have hlogP : log P ≤ log 2 + log Pb := by
    rw [← Real.log_mul (by norm_num) hPb.ne']
    exact Real.log_le_log hP0 hP2
  have hlog2 : log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have h1 : (10 * log P + innerC0) / P ≤ (Kc * log Pb + innerC0) / Pb := by
    rw [div_le_div_iff₀ hP0 hPb]
    have hnum : 10 * log P + innerC0 ≤ 10 * log Pb + 11 := by linarith
    have hKL : 21 * log Pb ≤ Kc * log Pb := mul_le_mul_of_nonneg_right hKc (by linarith)
    have hL0 : 0 ≤ Kc * log Pb + innerC0 := by linarith
    have s1 : (10 * log P + innerC0) * Pb ≤ (10 * log Pb + 11) * Pb :=
      mul_le_mul_of_nonneg_right hnum hPb.le
    have s2 : (Kc * log Pb + innerC0) * (Pb / 2) ≤ (Kc * log Pb + innerC0) * P :=
      mul_le_mul_of_nonneg_left hP1 hL0
    have s3 : (10 * log Pb + 11) * Pb ≤ (Kc * log Pb + innerC0) * (Pb / 2) := by
      have : 2 * (10 * log Pb + 11) ≤ Kc * log Pb + innerC0 := by linarith
      nlinarith
    linarith
  have e : (-(10 * log P) - innerC0) / P = -((10 * log P + innerC0) / P) := by ring
  rw [e]
  linarith

theorem cold_grad_facts (hF : ColdFamily K K') :
    ∃ CH : ℝ, 0 ≤ CH ∧ ∀ Kc : ℝ, 21 ≤ Kc → ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ColdGradFacts K K' ν Kc CH β := by
  obtain ⟨C, hC, βD, hD⟩ := profile_H8_fdot hF (M := 10) le_rfl
  obtain ⟨βX, hX⟩ := profile_H8_flux hF (M := 10) le_rfl
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βM, hM⟩ := assembled_mu hF
  refine ⟨4 * C, by positivity, fun Kc hKc => ?_⟩
  obtain ⟨βC, hCf⟩ := cold_facts hF (Kc := Kc) (by linarith)
  refine ⟨max (max βD βX) (max (max βZ βM) (max βC (exp (768 * (Kc + 1))))),
    fun β hβ ν hν => ?_⟩
  have hm1 := le_max_left (max βD βX) (max (max βZ βM) (max βC (exp (768 * (Kc + 1)))))
  have hm2 := le_max_right (max βD βX) (max (max βZ βM) (max βC (exp (768 * (Kc + 1)))))
  have hβD : βD ≤ β := le_trans (le_trans (le_max_left _ _) hm1) hβ
  have hβX : βX ≤ β := le_trans (le_trans (le_max_right _ _) hm1) hβ
  have hβZ : βZ ≤ β :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm2) hβ
  have hβM : βM ≤ β :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm2) hβ
  have hβC : βC ≤ β :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm2) hβ
  have hβK : exp (768 * (Kc + 1)) ≤ β :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm2) hβ
  have Fs := hCf β hβC ν hν
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν hν
  have hmu : |famMu K K' ν β - famA K K' ν β * √(2 * famA K K' ν β / (π * ν))
        * exp (-(famA K K' ν β / (2 * ν)))|
      ≤ 5 / famA K K' ν β * (famA K K' ν β * √(2 * famA K K' ν β / (π * ν))
        * exp (-(famA K K' ν β / (2 * ν)))) := hM β hβM ν hν _ hy
  have hν0 : 0 < ν := by linarith [hν.1]
  have ha := Fs.ha
  have ha0 : 0 < famA K K' ν β := by linarith
  have hPb8 := Fs.hPb
  have hPb : 0 < Pstar (famA K K' ν β) := by linarith
  have hβ0 : 0 < β := by linarith [Fs.hβ]
  have hlogPb : 10 ^ 6 ≤ log (Pstar (famA K K' ν β)) :=
    Fs.hlogβ.trans (Real.log_le_log hβ0 Fs.hPβ)
  obtain ⟨hmulo, hmuhi⟩ := mu_two_sided hν ha hmu
  have hmu0 : 0 < famMu K K' ν β := Fs.hmu
  refine
    { cf := Fs
      hbigK := ?_
      hmu_lo := hmulo
      hmu_hi := hmuhi
      hPb_hi := ?_
      hfdot := ?_
      hDf := ?_ }
  · have h1 : 768 * (Kc + 1) ≤ log β := by
      have := Real.log_le_log (exp_pos _) hβK
      rwa [Real.log_exp] at this
    linarith [Fs.hloga]
  · have h1 := (Pstar_bounds (by linarith : (1 : ℝ) ≤ famA K K' ν β)).2
    have h2 : √(famA K K' ν β) ≤ famA K K' ν β := by
      rw [Real.sqrt_le_left ha0.le]
      nlinarith
    have h3 : 4 * √(famA K K' ν β) * exp (famA K K' ν β / 2)
        ≤ 4 * famA K K' ν β * exp (famA K K' ν β / 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
    linarith
  · intro x hx
    obtain ⟨ξm, hξm, hmax, hall⟩ := hD β hβD ν hν
    have hwmax : refWmax K K' ν β = asmW K K' β ν (mZero K K' β ν) ξm := refWmax_eq hξm hmax
    have hrefP : refP K K' ν β = asmP K K' β ν (mZero K K' β ν) ξm := by
      unfold refP asmP; rw [hwmax]
    obtain ⟨hP1, hP2⟩ := Fs.hP
    rw [hrefP] at hP1 hP2
    have hcut := cold_cut_inclusion hKc hlogPb hPb hP1 hP2
    obtain ⟨fd, hfd, hb⟩ := hall |x| ⟨abs_nonneg x, hx.trans hcut⟩
    refine ⟨fd, hfd, ?_⟩
    rw [sq_abs, neg_div] at hb
    have h4 : 2 * C * famA K K' ν β * famMu K K' ν β * asmP K K' β ν (mZero K K' β ν) ξm
        ≤ 2 * C * famA K K' ν β * famMu K K' ν β * (2 * Pstar (famA K K' ν β)) :=
      mul_le_mul_of_nonneg_left hP2 (by positivity)
    calc exp (-(famA K K' ν β * x ^ 2 / (2 * ν))) * |refF K K' ν β x - β * fd|
        ≤ 2 * C * famA K K' ν β * famMu K K' ν β * asmP K K' β ν (mZero K K' β ν) ξm := hb
      _ ≤ 2 * C * famA K K' ν β * famMu K K' ν β * (2 * Pstar (famA K K' ν β)) := h4
      _ = 4 * C * famA K K' ν β * famMu K K' ν β * Pstar (famA K K' ν β) := by ring
  · intro x hx
    obtain ⟨ξm, hξm, hmax, hall⟩ := hX β hβX ν hν _ hy hy0
    have hwmax : refWmax K K' ν β = asmW K K' β ν (mZero K K' β ν) ξm := refWmax_eq hξm hmax
    have hrefP : refP K K' ν β = asmP K K' β ν (mZero K K' β ν) ξm := by
      unfold refP asmP; rw [hwmax]
    obtain ⟨hP1, hP2⟩ := Fs.hP
    rw [hrefP] at hP1 hP2
    have hcut := cold_cut_inclusion hKc hlogPb hPb hP1 hP2
    obtain ⟨-, -, hb⟩ := hall |x| ⟨abs_nonneg x, hx.trans hcut⟩
    have hb' : exp (-(famA K K' ν β * x ^ 2 / (2 * ν)))
        * abs (|x| * asmF' K K' β ν (mZero K K' β ν) |x|)
        ≤ 2 * famMu K K' ν β * asmP K K' β ν (mZero K K' β ν) ξm := by
      have := hb
      rw [sq_abs, neg_div] at this
      exact this
    have e : x * refF' K K' ν β x = |x| * asmF' K K' β ν (mZero K K' β ν) |x| := by
      show x * oddExt (asmF' K K' β ν (mZero K K' β ν)) x = _
      rw [mul_oddExt]
    rw [e]
    have h4 : 2 * famMu K K' ν β * asmP K K' β ν (mZero K K' β ν) ξm
        ≤ 2 * famMu K K' ν β * (2 * Pstar (famA K K' ν β)) :=
      mul_le_mul_of_nonneg_left hP2 (by positivity)
    linarith



/-! ### The forcing of the raw equations on the cold interval: arithmetic -/

/-- `μP_b ≤ 8a³e^{a/2}e^{−a/(2ν)}`. -/
lemma cold_muPb_le {ν a μ Pb : ℝ} (ha : 1 ≤ a) (hPb0 : 0 ≤ Pb)
    (hmu_hi : μ ≤ 2 * a ^ 2 * exp (-(a / (2 * ν))))
    (hPb_hi : Pb ≤ 4 * a * exp (a / 2)) :
    μ * Pb ≤ 8 * a ^ 3 * (exp (a / 2) * exp (-(a / (2 * ν)))) := by
  have h := mul_le_mul hmu_hi hPb_hi hPb0 (by positivity)
  calc μ * Pb ≤ 2 * a ^ 2 * exp (-(a / (2 * ν))) * (4 * a * exp (a / 2)) := h
    _ = 8 * a ^ 3 * (exp (a / 2) * exp (-(a / (2 * ν)))) := by ring

/-- The reaction remainder `≤ 16P_b^{−4}` is below both forcing scales. -/
lemma cold_reaction_small {ν a Pb β p : ℝ} (hν1 : 1 / 2 ≤ ν) (ha : 0 ≤ a) (hβ : 1 ≤ β)
    (hp2 : p ≤ 2) (hexpP : exp (a / 2) ≤ Pb) (hPβ : β ≤ Pb) (hPb32 : 32 ≤ Pb) :
    32 / Pb ^ 4 ≤ exp (a / 2) * exp (-(a / (2 * ν))) * β ^ (1 - p) ∧
      32 / Pb ^ 4 ≤ β ^ (1 - p) := by
  have hPb0 : 0 < Pb := by linarith
  have hβ0 : 0 < β := by linarith
  have hβp : 1 / Pb ≤ β ^ (1 - p) := by
    have h1 : β ^ (-1 : ℝ) ≤ β ^ (1 - p) := Real.rpow_le_rpow_of_exponent_le hβ (by linarith)
    have h2 : β ^ (-1 : ℝ) = 1 / β := by rw [Real.rpow_neg_one, one_div]
    have h3 : 1 / Pb ≤ 1 / β := one_div_le_one_div_of_le hβ0 hPβ
    linarith
  have hE : 1 / Pb ^ 2 ≤ exp (-(a / (2 * ν))) := by
    have h1 : -a ≤ -(a / (2 * ν)) := by
      rw [neg_le_neg_iff, div_le_iff₀ (by linarith)]
      nlinarith
    have h2 : exp (-a) ≤ exp (-(a / (2 * ν))) := exp_le_exp.mpr h1
    have h3 : exp (a / 2) ^ 2 = exp a := by
      rw [sq, ← exp_add, add_halves]
    have h4 : exp a ≤ Pb ^ 2 := by
      rw [← h3]
      exact pow_le_pow_left₀ (exp_pos _).le hexpP 2
    have h5 : 1 / Pb ^ 2 ≤ 1 / exp a := one_div_le_one_div_of_le (exp_pos _) h4
    rw [exp_neg, ← one_div] at h2
    linarith
  have h1e : 1 ≤ exp (a / 2) := Real.one_le_exp (by linarith)
  have hR0 : 0 < β ^ (1 - p) := Real.rpow_pos_of_pos hβ0 _
  have h32 : 32 / Pb ^ 4 ≤ 1 / Pb ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 32 * Pb ^ 3 ≤ Pb * Pb ^ 3 := mul_le_mul_of_nonneg_right hPb32 (by positivity)
    nlinarith
  have h3a : 1 / Pb ^ 3 = 1 / Pb ^ 2 * (1 / Pb) := by
    field_simp
  have h3b : 1 / Pb ^ 2 * (1 / Pb) ≤ exp (-(a / (2 * ν))) * β ^ (1 - p) :=
    mul_le_mul hE hβp (by positivity) (exp_pos _).le
  have h3c : exp (-(a / (2 * ν))) * β ^ (1 - p)
      ≤ exp (a / 2) * exp (-(a / (2 * ν))) * β ^ (1 - p) := by
    have h0 : 0 ≤ exp (-(a / (2 * ν))) * β ^ (1 - p) := by positivity
    nlinarith
  have hE1 : exp (-(a / (2 * ν))) ≤ 1 := by
    rw [exp_le_one_iff]
    have : 0 ≤ a / (2 * ν) := by positivity
    linarith
  have h3d : exp (-(a / (2 * ν))) * β ^ (1 - p) ≤ β ^ (1 - p) := by
    nlinarith
  constructor
  · linarith
  · linarith

/-- **The weighted forcing of the raw fuel equation** `(coldtrajv5:u)` on the cold interval:
`m_ν|e(f − ḟ) + 2μbf + cF_{a,u} − 𝔑| ≤ N(a)e^{a/2}e^{−a/(2ν)}β^{1−p}`. -/
lemma cold_forcing_u {ν a μ Pb β p Cg CM CH e b c M0 f fd xf' Nn m : ℝ} {Dg DM : ℕ}
    (hν1 : 1 / 2 ≤ ν) (ha : 1 ≤ a) (hβ : 1 ≤ β) (hp2 : p ≤ 2)
    (hCg : 0 ≤ Cg) (hCM : 0 ≤ CM) (hCH : 0 ≤ CH)
    (hμ0 : 0 < μ) (hmu_hi : μ ≤ 2 * a ^ 2 * exp (-(a / (2 * ν))))
    (hPb_hi : Pb ≤ 4 * a * exp (a / 2)) (hexpP : exp (a / 2) ≤ Pb) (hPβ : β ≤ Pb)
    (hPb32 : 32 ≤ Pb) (he0 : 0 ≤ e) (he : e ≤ Cg * a ^ Dg * β ^ (-p))
    (hM0 : 0 ≤ M0) (hM0le : M0 ≤ CM * a ^ DM)
    (hb : |b| ≤ Cg * a ^ Dg * (M0 * β ^ (1 - p)))
    (hc : |c| ≤ Cg * a ^ Dg * (M0 * β ^ (1 - p)))
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hf0 : 0 ≤ f) (hf2 : f ≤ 2 * β)
    (hfd : m * |f - β * fd| ≤ CH * a * μ * Pb) (hDf : m * |xf'| ≤ 4 * μ * Pb)
    (hN : |Nn| ≤ 16 / Pb ^ 4) :
    m * |e * (f - β * fd) + 2 * μ * b * f + c * (-xf') - Nn|
      ≤ (8 * Cg * CH + 64 * Cg * CM + 1) * a ^ (Dg + DM + 4)
        * (exp (a / 2) * exp (-(a / (2 * ν)))) * β ^ (1 - p) := by
  have hβ0 : 0 < β := by linarith
  have ha0 : 0 < a := by linarith
  have hPb0 : 0 < Pb := by linarith
  obtain ⟨X, hX⟩ : ∃ X, X = exp (a / 2) * exp (-(a / (2 * ν))) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = β ^ (1 - p) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = β ^ (-p) := ⟨_, rfl⟩
  rw [← hX, ← hR]
  rw [← hQ] at he
  rw [← hR] at hb hc
  have hX0 : 0 < X := by rw [hX]; positivity
  have hR0 : 0 < R := by rw [hR]; exact Real.rpow_pos_of_pos hβ0 _
  have hQ0 : 0 < Q := by rw [hQ]; exact Real.rpow_pos_of_pos hβ0 _
  have hQR : Q ≤ R := by
    rw [hQ, hR]
    exact Real.rpow_le_rpow_of_exponent_le hβ (by linarith)
  have hμP : μ * Pb ≤ 8 * a ^ 3 * X := by
    rw [hX]; exact cold_muPb_le ha hPb0.le hmu_hi hPb_hi
  have hμP0 : 0 ≤ μ * Pb := by positivity
  have hNs : 16 / Pb ^ 4 ≤ X * R := by
    have h := (cold_reaction_small hν1 ha0.le hβ hp2 hexpP hPβ hPb32).1
    rw [← hX, ← hR] at h
    have h2 : 16 / Pb ^ 4 ≤ 32 / Pb ^ 4 :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith
  have hpowA : ∀ i j : ℕ, i ≤ j → a ^ i ≤ a ^ j := fun i j hij => pow_le_pow_right₀ ha hij
  have hD0 : 0 < a ^ (Dg + DM + 4) := by positivity
  -- the gauge size
  have hΓ : Cg * a ^ Dg * (M0 * R) ≤ Cg * CM * a ^ (Dg + DM) * R := by
    have h1 : M0 * R ≤ CM * a ^ DM * R := mul_le_mul_of_nonneg_right hM0le hR0.le
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Cg * a ^ Dg)
    calc Cg * a ^ Dg * (M0 * R) ≤ Cg * a ^ Dg * (CM * a ^ DM * R) := h2
      _ = Cg * CM * a ^ (Dg + DM) * R := by ring
  have hΓ0 : 0 ≤ Cg * a ^ Dg * (M0 * R) := by positivity
  -- T1
  have T1 : m * |e * (f - β * fd)| ≤ 8 * Cg * CH * a ^ (Dg + DM + 4) * X * R := by
    rw [abs_mul, abs_of_nonneg he0]
    have h1 : e * (m * |f - β * fd|) ≤ Cg * a ^ Dg * Q * (CH * a * μ * Pb) :=
      mul_le_mul he hfd (by positivity) (by positivity)
    have h2 : Q * (μ * Pb) ≤ R * (8 * a ^ 3 * X) := mul_le_mul hQR hμP hμP0 hR0.le
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ Cg * CH * a ^ Dg * a)
    have h4 : a ^ (Dg + 4) ≤ a ^ (Dg + DM + 4) := hpowA _ _ (by omega)
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 8 * Cg * CH * X * R)
    calc m * (e * |f - β * fd|) = e * (m * |f - β * fd|) := by ring
      _ ≤ Cg * a ^ Dg * Q * (CH * a * μ * Pb) := h1
      _ = Cg * CH * a ^ Dg * a * (Q * (μ * Pb)) := by ring
      _ ≤ Cg * CH * a ^ Dg * a * (R * (8 * a ^ 3 * X)) := h3
      _ = 8 * Cg * CH * X * R * a ^ (Dg + 4) := by ring
      _ ≤ 8 * Cg * CH * X * R * a ^ (Dg + DM + 4) := h5
      _ = 8 * Cg * CH * a ^ (Dg + DM + 4) * X * R := by ring
  -- T2
  have T2 : m * |2 * μ * b * f| ≤ 32 * Cg * CM * a ^ (Dg + DM + 4) * X * R := by
    have e1 : |2 * μ * b * f| = 2 * μ * |b| * f := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hμ0,
        abs_of_nonneg hf0]
    rw [e1]
    have h1 : m * (2 * μ * |b| * f) ≤ 1 * (2 * μ * |b| * f) :=
      mul_le_mul_of_nonneg_right hm1 (by positivity)
    have h2 : |b| * f ≤ Cg * a ^ Dg * (M0 * R) * (2 * β) :=
      mul_le_mul hb hf2 hf0 hΓ0
    have h3 : |b| * f ≤ Cg * CM * a ^ (Dg + DM) * R * (2 * Pb) :=
      h2.trans (mul_le_mul hΓ (by linarith) (by positivity) (by positivity))
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * μ)
    have h5 := mul_le_mul_of_nonneg_left hμP
      (by positivity : 0 ≤ 4 * Cg * CM * a ^ (Dg + DM) * R)
    have h6 : a ^ (Dg + DM + 3) ≤ a ^ (Dg + DM + 4) := hpowA _ _ (by omega)
    have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 32 * Cg * CM * X * R)
    calc m * (2 * μ * |b| * f) ≤ 1 * (2 * μ * |b| * f) := h1
      _ = 2 * μ * (|b| * f) := by ring
      _ ≤ 2 * μ * (Cg * CM * a ^ (Dg + DM) * R * (2 * Pb)) := h4
      _ = 4 * Cg * CM * a ^ (Dg + DM) * R * (μ * Pb) := by ring
      _ ≤ 4 * Cg * CM * a ^ (Dg + DM) * R * (8 * a ^ 3 * X) := h5
      _ = 32 * Cg * CM * X * R * a ^ (Dg + DM + 3) := by ring
      _ ≤ 32 * Cg * CM * X * R * a ^ (Dg + DM + 4) := h7
      _ = 32 * Cg * CM * a ^ (Dg + DM + 4) * X * R := by ring
  -- T3
  have T3 : m * |c * (-xf')| ≤ 32 * Cg * CM * a ^ (Dg + DM + 4) * X * R := by
    rw [abs_mul, abs_neg]
    have h1 : |c| * (m * |xf'|) ≤ Cg * CM * a ^ (Dg + DM) * R * (4 * μ * Pb) :=
      mul_le_mul (hc.trans hΓ) hDf (by positivity) (by positivity)
    have h5 := mul_le_mul_of_nonneg_left hμP
      (by positivity : 0 ≤ 4 * Cg * CM * a ^ (Dg + DM) * R)
    have h6 : a ^ (Dg + DM + 3) ≤ a ^ (Dg + DM + 4) := hpowA _ _ (by omega)
    have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 32 * Cg * CM * X * R)
    calc m * (|c| * |xf'|) = |c| * (m * |xf'|) := by ring
      _ ≤ Cg * CM * a ^ (Dg + DM) * R * (4 * μ * Pb) := h1
      _ = 4 * Cg * CM * a ^ (Dg + DM) * R * (μ * Pb) := by ring
      _ ≤ 4 * Cg * CM * a ^ (Dg + DM) * R * (8 * a ^ 3 * X) := h5
      _ = 32 * Cg * CM * X * R * a ^ (Dg + DM + 3) := by ring
      _ ≤ 32 * Cg * CM * X * R * a ^ (Dg + DM + 4) := h7
      _ = 32 * Cg * CM * a ^ (Dg + DM + 4) * X * R := by ring
  -- T4
  have T4 : m * |Nn| ≤ 1 * a ^ (Dg + DM + 4) * X * R := by
    have h1 : m * |Nn| ≤ 1 * |Nn| := mul_le_mul_of_nonneg_right hm1 (abs_nonneg _)
    have h2 : (1 : ℝ) ≤ a ^ (Dg + DM + 4) := one_le_pow₀ ha
    have h3 : X * R ≤ a ^ (Dg + DM + 4) * (X * R) := by
      have : 0 ≤ X * R := by positivity
      nlinarith
    linarith
  -- sum
  have hsum : |e * (f - β * fd) + 2 * μ * b * f + c * (-xf') - Nn|
      ≤ |e * (f - β * fd)| + |2 * μ * b * f| + |c * (-xf')| + |Nn| := by
    have s1 := abs_sub (e * (f - β * fd) + 2 * μ * b * f + c * (-xf')) Nn
    have s2 := abs_add_le (e * (f - β * fd) + 2 * μ * b * f) (c * (-xf'))
    have s3 := abs_add_le (e * (f - β * fd)) (2 * μ * b * f)
    linarith
  have hs := mul_le_mul_of_nonneg_left hsum hm0
  have eq1 : (8 * Cg * CH + 64 * Cg * CM + 1) * a ^ (Dg + DM + 4) * X * R
      = 8 * Cg * CH * a ^ (Dg + DM + 4) * X * R + 32 * Cg * CM * a ^ (Dg + DM + 4) * X * R
        + 32 * Cg * CM * a ^ (Dg + DM + 4) * X * R + 1 * a ^ (Dg + DM + 4) * X * R := by ring
  rw [eq1]
  have e2 : m * (|e * (f - β * fd)| + |2 * μ * b * f| + |c * (-xf')| + |Nn|)
      = m * |e * (f - β * fd)| + m * |2 * μ * b * f| + m * |c * (-xf')| + m * |Nn| := by ring
  linarith

set_option maxHeartbeats 800000 in
/-- **The weighted forcing of the raw temperature equation** `(coldtrajv5:v)` on the cold
interval: `m₁|cF_{a,v} + εy_h − eẇ₀ + L𝔑| ≤ N(a)β^{1−p}`. -/
lemma cold_forcing_v {L a μ Pb β p Cg CM e b c h M0 w wmax calw xw' bwd Nn m x : ℝ}
    {Dg DM : ℕ} (ha : 1 ≤ a) (hβ : 1 ≤ β) (hpL : p ≤ L) (hL0 : 0 ≤ L) (hL2 : L ≤ 2)
    (hCg : 0 ≤ Cg) (hCM : 0 ≤ CM) (hμ0 : 0 < μ)
    (hmuP : μ * Pb ≤ 16 * exp 7 * a ^ 3 * β ^ (1 - L)) (hPβa : Pb ≤ 2 * β * a)
    (hPb32 : 32 ≤ Pb) (hsmall : 32 / Pb ^ 4 ≤ β ^ (1 - p))
    (he0 : 0 ≤ e) (he : e ≤ Cg * a ^ Dg * β ^ (-p))
    (hM0le : M0 ≤ CM * a ^ DM)
    (hc : |c| ≤ Cg * a ^ Dg * (M0 * β ^ (1 - p))) (hb1 : |b| ≤ 1) (hh1 : |h| ≤ 1)
    (hm : m = exp (-(a * x ^ 2 / 2))) (hx : |x| ≤ 1)
    (hw' : |xw'| ≤ 2 * a * x ^ 2 * exp (a * x ^ 2 / 2))
    (hwd : |w - wmax| ≤ Pb + 10) (hW : |wmax - calw| ≤ 5) (hbwd : |bwd| ≤ 300 * Pb)
    (hN : |Nn| ≤ 16 / Pb ^ 4) :
    m * |c * (-xw' - 2) + (e + (1 + 2 * b) * μ) * (w - calw - 2 * h) - e * bwd + L * Nn|
      ≤ (4 * Cg * CM + 604 * Cg + 96 * exp 7 + 1) * a ^ (Dg + DM + 3) * β ^ (1 - p) := by
  have hβ0 : 0 < β := by linarith
  have ha0 : 0 < a := by linarith
  have hPb0 : 0 < Pb := by linarith
  obtain ⟨R, hR⟩ : ∃ R, R = β ^ (1 - p) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = β ^ (-p) := ⟨_, rfl⟩
  have hQβ : Q * β = R := by
    rw [hQ, hR, show (1 - p) = -p + 1 by ring, Real.rpow_add hβ0, Real.rpow_one]
  have hRL : β ^ (1 - L) ≤ R := by
    rw [hR]; exact Real.rpow_le_rpow_of_exponent_le hβ (by linarith)
  rw [← hR] at hsmall hc ⊢
  rw [← hQ] at he
  have hR0 : 0 < R := by rw [hR]; exact Real.rpow_pos_of_pos hβ0 _
  have hQ0 : 0 < Q := by rw [hQ]; exact Real.rpow_pos_of_pos hβ0 _
  have hm0 : 0 < m := by rw [hm]; exact exp_pos _
  have hm1 : m ≤ 1 := by
    rw [hm, exp_le_one_iff]
    have : 0 ≤ a * x ^ 2 / 2 := by positivity
    linarith
  have hmE : m * exp (a * x ^ 2 / 2) = 1 := by
    rw [hm, ← exp_add, neg_add_cancel, exp_zero]
  have hx2 : x ^ 2 ≤ 1 := by
    have := abs_le.mp hx
    nlinarith
  have hpowA : ∀ i j : ℕ, i ≤ j → a ^ i ≤ a ^ j := fun i j hij => pow_le_pow_right₀ ha hij
  have hΓ : Cg * a ^ Dg * (M0 * R) ≤ Cg * CM * a ^ (Dg + DM) * R := by
    have h1 : M0 * R ≤ CM * a ^ DM * R := mul_le_mul_of_nonneg_right hM0le hR0.le
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Cg * a ^ Dg)
    calc Cg * a ^ Dg * (M0 * R) ≤ Cg * a ^ Dg * (CM * a ^ DM * R) := h2
      _ = Cg * CM * a ^ (Dg + DM) * R := by ring
  -- T1
  have T1 : m * |c * (-xw' - 2)| ≤ 4 * Cg * CM * a ^ (Dg + DM + 3) * R := by
    have h1 : m * |-xw' - 2| ≤ 4 * a := by
      have h2 : |-xw' - 2| ≤ |xw'| + 2 := by
        have := abs_sub (-xw') 2
        rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
        exact this
      have h3 : m * |xw'| ≤ 2 * a * x ^ 2 := by
        have := mul_le_mul_of_nonneg_left hw' hm0.le
        calc m * |xw'| ≤ m * (2 * a * x ^ 2 * exp (a * x ^ 2 / 2)) := this
          _ = 2 * a * x ^ 2 * (m * exp (a * x ^ 2 / 2)) := by ring
          _ = 2 * a * x ^ 2 := by rw [hmE, mul_one]
      have h4 : m * |-xw' - 2| ≤ m * |xw'| + m * 2 := by
        have := mul_le_mul_of_nonneg_left h2 hm0.le
        linarith
      nlinarith
    rw [abs_mul]
    have h5 : |c| * (m * |-xw' - 2|) ≤ Cg * CM * a ^ (Dg + DM) * R * (4 * a) :=
      mul_le_mul (hc.trans hΓ) h1 (by positivity) (by positivity)
    have h6 : a ^ (Dg + DM + 1) ≤ a ^ (Dg + DM + 3) := hpowA _ _ (by omega)
    have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 4 * Cg * CM * R)
    calc m * (|c| * |-xw' - 2|) = |c| * (m * |-xw' - 2|) := by ring
      _ ≤ Cg * CM * a ^ (Dg + DM) * R * (4 * a) := h5
      _ = 4 * Cg * CM * R * a ^ (Dg + DM + 1) := by ring
      _ ≤ 4 * Cg * CM * R * a ^ (Dg + DM + 3) := h7
      _ = 4 * Cg * CM * a ^ (Dg + DM + 3) * R := by ring
  -- the speed against the scale
  have hePb : e * Pb ≤ 2 * Cg * a ^ (Dg + 1) * R := by
    have h1 : e * Pb ≤ Cg * a ^ Dg * Q * (2 * β * a) :=
      mul_le_mul he hPβa hPb0.le (by positivity)
    calc e * Pb ≤ Cg * a ^ Dg * Q * (2 * β * a) := h1
      _ = 2 * Cg * a ^ (Dg + 1) * (Q * β) := by ring
      _ = 2 * Cg * a ^ (Dg + 1) * R := by rw [hQβ]
  -- T2
  have T2 : m * |(e + (1 + 2 * b) * μ) * (w - calw - 2 * h)|
      ≤ (4 * Cg + 96 * exp 7) * a ^ (Dg + DM + 3) * R := by
    have hb' := abs_le.mp hb1
    have hh' := abs_le.mp hh1
    have h1 : |e + (1 + 2 * b) * μ| ≤ e + 3 * μ := by
      have u1 : (1 + 2 * b) * μ ≤ 3 * μ :=
        mul_le_mul_of_nonneg_right (by linarith) hμ0.le
      have u2 : -1 * μ ≤ (1 + 2 * b) * μ :=
        mul_le_mul_of_nonneg_right (by linarith) hμ0.le
      rw [abs_le]
      constructor
      · linarith
      · linarith
    have h2 : |w - calw - 2 * h| ≤ 2 * Pb := by
      have e1 : w - calw - 2 * h = (w - wmax) + (wmax - calw) + (-(2 * h)) := by ring
      rw [e1]
      have s1 := abs_add_le ((w - wmax) + (wmax - calw)) (-(2 * h))
      have s2 := abs_add_le (w - wmax) (wmax - calw)
      have s3 : |-(2 * h)| ≤ 2 := by
        rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      linarith
    rw [abs_mul]
    have h3 : |e + (1 + 2 * b) * μ| * |w - calw - 2 * h| ≤ (e + 3 * μ) * (2 * Pb) :=
      mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    have h4 : m * (|e + (1 + 2 * b) * μ| * |w - calw - 2 * h|)
        ≤ 1 * (|e + (1 + 2 * b) * μ| * |w - calw - 2 * h|) :=
      mul_le_mul_of_nonneg_right hm1 (by positivity)
    have h5 : (e + 3 * μ) * (2 * Pb) = 2 * (e * Pb) + 6 * (μ * Pb) := by ring
    have h6 : 6 * (μ * Pb) ≤ 96 * exp 7 * a ^ 3 * R := by
      have : 16 * exp 7 * a ^ 3 * β ^ (1 - L) ≤ 16 * exp 7 * a ^ 3 * R :=
        mul_le_mul_of_nonneg_left hRL (by positivity)
      linarith
    have h7 : a ^ (Dg + 1) ≤ a ^ (Dg + DM + 3) := hpowA _ _ (by omega)
    have h8 : a ^ 3 ≤ a ^ (Dg + DM + 3) := hpowA _ _ (by omega)
    have h9 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 4 * Cg * R)
    have h10 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ 96 * exp 7 * R)
    have h11 : 2 * (e * Pb) ≤ 4 * Cg * R * a ^ (Dg + 1) := by
      have e11 : 4 * Cg * R * a ^ (Dg + 1) = 2 * (2 * Cg * a ^ (Dg + 1) * R) := by ring
      rw [e11]
      linarith
    have h12 : 96 * exp 7 * a ^ 3 * R = 96 * exp 7 * R * a ^ 3 := by ring
    have h13 : (4 * Cg + 96 * exp 7) * a ^ (Dg + DM + 3) * R
        = 4 * Cg * R * a ^ (Dg + DM + 3) + 96 * exp 7 * R * a ^ (Dg + DM + 3) := by ring
    rw [h13]
    linarith
  -- T3
  have T3 : m * |e * bwd| ≤ 600 * Cg * a ^ (Dg + DM + 3) * R := by
    rw [abs_mul, abs_of_nonneg he0]
    have h1 : e * |bwd| ≤ e * (300 * Pb) := mul_le_mul_of_nonneg_left hbwd he0
    have h2 : m * (e * |bwd|) ≤ 1 * (e * |bwd|) :=
      mul_le_mul_of_nonneg_right hm1 (by positivity)
    have h7 : a ^ (Dg + 1) ≤ a ^ (Dg + DM + 3) := hpowA _ _ (by omega)
    have h9 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 600 * Cg * R)
    have h10 : e * (300 * Pb) ≤ 600 * Cg * R * a ^ (Dg + 1) := by
      have e10 : 600 * Cg * R * a ^ (Dg + 1) = 300 * (2 * Cg * a ^ (Dg + 1) * R) := by ring
      have e10' : e * (300 * Pb) = 300 * (e * Pb) := by ring
      rw [e10, e10']
      linarith
    calc m * (e * |bwd|) ≤ 1 * (e * |bwd|) := h2
      _ ≤ 600 * Cg * R * a ^ (Dg + 1) := by linarith
      _ ≤ 600 * Cg * R * a ^ (Dg + DM + 3) := h9
      _ = 600 * Cg * a ^ (Dg + DM + 3) * R := by ring
  -- T4
  have T4 : m * |L * Nn| ≤ 1 * a ^ (Dg + DM + 3) * R := by
    rw [abs_mul, abs_of_nonneg hL0]
    have h1 : L * |Nn| ≤ 2 * (16 / Pb ^ 4) :=
      mul_le_mul hL2 hN (abs_nonneg _) (by norm_num)
    have h2 : m * (L * |Nn|) ≤ 1 * (L * |Nn|) :=
      mul_le_mul_of_nonneg_right hm1 (by positivity)
    have h3 : 2 * (16 / Pb ^ 4) = 32 / Pb ^ 4 := by ring
    have h4 : (1 : ℝ) ≤ a ^ (Dg + DM + 3) := one_le_pow₀ ha
    have h5 : R ≤ a ^ (Dg + DM + 3) * R := by nlinarith
    linarith
  have hsum : |c * (-xw' - 2) + (e + (1 + 2 * b) * μ) * (w - calw - 2 * h) - e * bwd + L * Nn|
      ≤ |c * (-xw' - 2)| + |(e + (1 + 2 * b) * μ) * (w - calw - 2 * h)| + |e * bwd|
        + |L * Nn| := by
    have s1 := abs_add_le
      (c * (-xw' - 2) + (e + (1 + 2 * b) * μ) * (w - calw - 2 * h) - e * bwd) (L * Nn)
    have s2 := abs_sub (c * (-xw' - 2) + (e + (1 + 2 * b) * μ) * (w - calw - 2 * h)) (e * bwd)
    have s3 := abs_add_le (c * (-xw' - 2)) ((e + (1 + 2 * b) * μ) * (w - calw - 2 * h))
    linarith
  have hs := mul_le_mul_of_nonneg_left hsum hm0.le
  have eq1 : (4 * Cg * CM + 604 * Cg + 96 * exp 7 + 1) * a ^ (Dg + DM + 3) * R
      = 4 * Cg * CM * a ^ (Dg + DM + 3) * R + (4 * Cg + 96 * exp 7) * a ^ (Dg + DM + 3) * R
        + 600 * Cg * a ^ (Dg + DM + 3) * R + 1 * a ^ (Dg + DM + 3) * R := by ring
  rw [eq1]
  have e2 : m * (|c * (-xw' - 2)| + |(e + (1 + 2 * b) * μ) * (w - calw - 2 * h)| + |e * bwd|
        + |L * Nn|)
      = m * |c * (-xw' - 2)| + m * |(e + (1 + 2 * b) * μ) * (w - calw - 2 * h)|
        + m * |e * bwd| + m * |L * Nn| := by ring
  linarith



namespace Coupling

/-- Absorption of the initial term into a slowly varying envelope: if `|E'| ≤ δE` and
`δ ≤ a/4`, then `E(s₀)e^{−(1/4)∫_{s₀}^s a} ≤ E(s)`. -/
lemma env_absorb {s₀ s₁ : ℝ} {a E E' δ : ℝ → ℝ} (h01 : s₀ ≤ s₁)
    (hac : ContinuousOn a (Icc s₀ s₁)) (hEc : ContinuousOn E (Icc s₀ s₁))
    (hE : ∀ s ∈ Ioo s₀ s₁, HasDerivAt E (E' s) s) (hE0 : ∀ s ∈ Icc s₀ s₁, 0 ≤ E s)
    (hslow : ∀ s ∈ Ioo s₀ s₁, |E' s| ≤ δ s * E s) (hδ : ∀ s ∈ Ioo s₀ s₁, δ s ≤ a s / 4) :
    ∀ s ∈ Icc s₀ s₁, E s₀ * Real.exp (-(1 / 4 * ∫ σ in s₀..s, a σ)) ≤ E s := by
  intro s hs
  have hΘc := rateInt_continuousOn h01 hac
  have hgc : ContinuousOn (fun t => E t * Real.exp (1 / 4 * rateInt a s₀ t)) (Icc s₀ s₁) :=
    hEc.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hΘc))
  have hgd : ∀ t ∈ Ioo s₀ s₁, HasDerivAt (fun t => E t * Real.exp (1 / 4 * rateInt a s₀ t))
      (E' t * Real.exp (1 / 4 * rateInt a s₀ t)
        + E t * (Real.exp (1 / 4 * rateInt a s₀ t) * (1 / 4 * a t))) t := by
    intro t ht
    exact (hE t ht).mul (((rateInt_hasDerivAt hac ht).const_mul (1 / 4)).exp)
  have hmono : MonotoneOn (fun t => E t * Real.exp (1 / 4 * rateInt a s₀ t)) (Icc s₀ s₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc s₀ s₁) hgc (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Icc] at ht
      exact (hgd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      rw [(hgd t ht).deriv]
      have h1 := (abs_le.mp (hslow t ht)).1
      have h2 := hδ t ht
      have hE0t := hE0 t (Ioo_subset_Icc_self ht)
      have hexp := Real.exp_pos (1 / 4 * rateInt a s₀ t)
      have h4 : δ t * E t ≤ a t / 4 * E t := mul_le_mul_of_nonneg_right h2 hE0t
      have h3 : 0 ≤ E' t + E t * (1 / 4 * a t) := by linarith
      have e : E' t * Real.exp (1 / 4 * rateInt a s₀ t)
          + E t * (Real.exp (1 / 4 * rateInt a s₀ t) * (1 / 4 * a t))
          = (E' t + E t * (1 / 4 * a t)) * Real.exp (1 / 4 * rateInt a s₀ t) := by ring
      rw [e]
      exact mul_nonneg h3 hexp.le
  have h : E s₀ * Real.exp (1 / 4 * rateInt a s₀ s₀) ≤ E s * Real.exp (1 / 4 * rateInt a s₀ s) :=
    hmono (left_mem_Icc.mpr h01) hs hs.1
  rw [rateInt_self, mul_zero, Real.exp_zero, mul_one] at h
  have hexp := Real.exp_pos (1 / 4 * rateInt a s₀ s)
  have e2 : Real.exp (-(1 / 4 * ∫ σ in s₀..s, a σ)) = (Real.exp (1 / 4 * rateInt a s₀ s))⁻¹ := by
    rw [← Real.exp_neg]
    rfl
  rw [e2, ← div_eq_mul_inv, div_le_iff₀ hexp]
  exact h

set_option maxHeartbeats 1600000 in
/-- **The weighted supremum gradient estimate with the initial term absorbed** into a slowly
varying envelope `E₀` (diffusion `d = k`). -/
theorem coldgrad_sup_absorbed {k s₀ s₁ S₀ : ℝ} (hk : 0 < k) (h01 : s₀ ≤ s₁)
    {a a' ζ ζ' A ε F F' H H' E₀ E₀' δ : ℝ → ℝ} {z zs zx zxx G : ℝ → ℝ → ℝ}
    (hac : ContinuousOn a (Icc s₀ s₁)) (hζc : ContinuousOn ζ (Icc s₀ s₁))
    (hFc : ContinuousOn F (Icc s₀ s₁)) (hHc : ContinuousOn H (Icc s₀ s₁))
    (ha : ∀ s ∈ Ioo s₀ s₁, HasDerivAt a (a' s) s) (hζ : ∀ s ∈ Ioo s₀ s₁, HasDerivAt ζ (ζ' s) s)
    (hF : ∀ s ∈ Ioo s₀ s₁, HasDerivAt F (F' s) s) (hH : ∀ s ∈ Ioo s₀ s₁, HasDerivAt H (H' s) s)
    (ha4 : ∀ s ∈ Icc s₀ s₁, 4 * k ≤ a s) (ha2 : ∀ s ∈ Icc s₀ s₁, 2 ≤ a s)
    (hζ1 : ∀ s ∈ Icc s₀ s₁, 1 / 2 ≤ ζ s) (hζ2 : ∀ s ∈ Icc s₀ s₁, ζ s ≤ 2)
    (hFpos : ∀ s ∈ Icc s₀ s₁, 0 ≤ F s) (hHpos : ∀ s ∈ Icc s₀ s₁, 0 < H s)
    (hδ : ∀ s ∈ Ioo s₀ s₁, δ s ≤ k / 2)
    (hslow : ∀ s ∈ Ioo s₀ s₁, |A s - a s| + |ε s| + |a' s| + |ζ' s| ≤ δ s)
    (hF' : ∀ s ∈ Ioo s₀ s₁, |F' s| ≤ δ s * F s) (hH' : ∀ s ∈ Ioo s₀ s₁, |H' s| ≤ δ s * H s)
    (hsm : ∀ s ∈ Ioo s₀ s₁,
      (δ s * (1 + 4 * (a s / k)) + 2 * δ s / k + δ s * (1 + 2 / k + 2 * a s / k) + δ s)
        * (8 * (a s / k) + 4) + 8 * δ s / k ≤ k / 4)
    (hzc : ContinuousOn (fun p : ℝ × ℝ => z p.1 p.2)
      {p | p.1 ∈ Icc s₀ s₁ ∧ p.2 ∈ Icc 0 (ζ p.1)})
    (hzs : ∀ s ∈ Ioo s₀ s₁, ∀ x ∈ Icc 0 (ζ s), HasDerivAt (fun t => z t x) (zs s x) s)
    (hzx : ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (ζ s), HasDerivAt (z s) (zx s x) x)
    (hzxx : ∀ s ∈ Ioo s₀ s₁, ∀ x ∈ Ioo 0 (ζ s), HasDerivAt (zx s) (zxx s x) x)
    (heq : ∀ s ∈ Ioo s₀ s₁, ∀ x ∈ Ioo 0 (ζ s),
      zs s x = k * zxx s x - A s * (x * zx s x) + ε s * z s x + G s x)
    (hz0 : ∀ s ∈ Ioo s₀ s₁, zx s 0 = 0) (hzζ : ∀ s ∈ Ioo s₀ s₁, |zx s (ζ s)| ≤ H s)
    (hG : ∀ s ∈ Ioo s₀ s₁, ∀ x ∈ Ioo 0 (ζ s),
      Real.exp (-(a s * x ^ 2 / (2 * k))) * |G s x| ≤ F s)
    (hinit : ∀ x ∈ Icc 0 (ζ s₀), Real.exp (-(a s₀ * x ^ 2 / (2 * k))) * |zx s₀ x| ≤ S₀)
    (hE₀c : ContinuousOn E₀ (Icc s₀ s₁)) (hE₀ : ∀ s ∈ Ioo s₀ s₁, HasDerivAt E₀ (E₀' s) s)
    (hE₀0 : ∀ s ∈ Icc s₀ s₁, 0 ≤ E₀ s) (hE₀' : ∀ s ∈ Ioo s₀ s₁, |E₀' s| ≤ δ s * E₀ s)
    (hδa : ∀ s ∈ Ioo s₀ s₁, δ s ≤ a s / 4) (hS₀ : a s₀ * S₀ ≤ E₀ s₀) :
    ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (ζ s),
      Real.exp (-(a s * x ^ 2 / (2 * k))) * |zx s x|
        ≤ (8 * a s / k + 4) * (2 / k * F s + H s * Real.exp (-(a s * ζ s ^ 2 / (2 * k))))
          + Real.exp 4 / (2 * k) * E₀ s := by
  intro s hs x hx
  have hcore := coldgrad_sup_core (d := k) hk hk le_rfl h01 hac hζc hFc hHc ha hζ hF hH ha4 ha2
    hζ1 hζ2 hFpos hHpos hδ hslow hF' hH' hsm hzc hzs hzx hzxx heq hz0 hzζ hG hinit s hs x hx
  have habs := env_absorb h01 hac hE₀c hE₀ hE₀0 hE₀' hδa s hs
  have e1 : k / (4 * k) = 1 / 4 := by field_simp
  rw [e1] at hcore
  have hexp := Real.exp_pos (-(1 / 4 * ∫ σ in s₀..s, a σ))
  have h1 : a s₀ * S₀ * Real.exp (-(1 / 4 * ∫ σ in s₀..s, a σ))
      ≤ E₀ s₀ * Real.exp (-(1 / 4 * ∫ σ in s₀..s, a σ)) :=
    mul_le_mul_of_nonneg_right hS₀ hexp.le
  have h2 : Real.exp 4 * (a s₀ / (2 * k)) * Real.exp (-(1 / 4 * ∫ σ in s₀..s, a σ)) * S₀
      = Real.exp 4 / (2 * k) * (a s₀ * S₀ * Real.exp (-(1 / 4 * ∫ σ in s₀..s, a σ))) := by
    field_simp
  have h3 : Real.exp 4 / (2 * k) * (a s₀ * S₀ * Real.exp (-(1 / 4 * ∫ σ in s₀..s, a σ)))
      ≤ Real.exp 4 / (2 * k) * E₀ s :=
    mul_le_mul_of_nonneg_left (h1.trans habs) (by positivity)
  linarith

end Coupling

/-! ### Elementary facts at the cold cut -/

/-- The Gaussian weight at the cold cut: `e^{−aζ²/(2k)} ≤ e·e^{−a/(2k)}` for `k ≥ 1/2`. -/
lemma cold_zeta_weight {Kc a Pb k ζ : ℝ} (hk : 1 / 2 ≤ k) (hKc : 0 ≤ Kc) (ha : 1 ≤ a)
    (hbig : 768 * (Kc + 1) ≤ a) (hexpP : exp (a / 2) ≤ Pb) (hlogP : log Pb ≤ a)
    (hζ : ζ = 1 - (Kc * log Pb + innerC0) / Pb) :
    exp (-(a * ζ ^ 2 / (2 * k))) ≤ exp 1 * exp (-(a / (2 * k))) := by
  have hc := innerC0_bounds
  have ha0 : 0 < a := by linarith
  have hPb0 : 0 < Pb := lt_of_lt_of_le (exp_pos _) hexpP
  have ht : a * (1 - ζ) ≤ 1 / 2 := by
    rw [hζ]
    have e1 : a * (1 - (1 - (Kc * log Pb + innerC0) / Pb))
        = a * (Kc * log Pb + innerC0) / Pb := by ring
    rw [e1, div_le_iff₀ hPb0]
    have h0 : Kc * log Pb ≤ Kc * a := mul_le_mul_of_nonneg_left hlogP hKc
    have h1 : Kc * log Pb + innerC0 ≤ (Kc + 1) * a := by nlinarith
    have h2 : a * (Kc * log Pb + innerC0) ≤ (Kc + 1) * a ^ 2 := by
      have := mul_le_mul_of_nonneg_left h1 ha0.le
      nlinarith
    have h3 : a / 6 + 1 ≤ exp (a / 6) := Real.add_one_le_exp _
    have h4 : (a / 6 + 1) ^ 3 ≤ exp (a / 6) ^ 3 := pow_le_pow_left₀ (by positivity) h3 3
    have h5 : exp (a / 6) ^ 3 = exp (a / 2) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have h6 : a ^ 3 / 216 ≤ (a / 6 + 1) ^ 3 := by
      have h61 : (a / 6) ^ 3 ≤ (a / 6 + 1) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 3
      have e : (a / 6) ^ 3 = a ^ 3 / 216 := by ring
      linarith
    have h7 : (Kc + 1) * a ^ 2 ≤ a ^ 3 / 768 := by
      have h71 : 768 * (Kc + 1) * a ^ 2 ≤ a * a ^ 2 :=
        mul_le_mul_of_nonneg_right hbig (by positivity)
      nlinarith
    have h8 : 0 ≤ a ^ 3 := by positivity
    linarith
  have hexpo : -(a * ζ ^ 2 / (2 * k)) ≤ 1 + -(a / (2 * k)) := by
    have e0 : a * ζ ^ 2 = a * (ζ - 1) ^ 2 + a - 2 * (a * (1 - ζ)) := by ring
    have h0 : 0 ≤ a * (ζ - 1) ^ 2 := by positivity
    have h1 : a - 1 ≤ a * ζ ^ 2 := by linarith
    have h2 : (a - 1) / (2 * k) ≤ a * ζ ^ 2 / (2 * k) :=
      div_le_div_of_nonneg_right h1 (by positivity)
    have h3 : 1 / (2 * k) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have e : (a - 1) / (2 * k) = a / (2 * k) - 1 / (2 * k) := by ring
    linarith
  calc exp (-(a * ζ ^ 2 / (2 * k))) ≤ exp (1 + -(a / (2 * k))) := exp_le_exp.mpr hexpo
    _ = exp 1 * exp (-(a / (2 * k))) := exp_add _ _

/-- The derivative of an even function vanishes at the origin. -/
lemma deriv_even_zero {g : ℝ → ℝ} (hg : ∀ z, g (-z) = g z) : deriv g 0 = 0 := by
  have h := deriv_comp_neg g 0
  have e2 : (fun x => g (-x)) = g := funext hg
  rw [e2, neg_zero] at h
  linarith

variable {K K' : ℝ → ℝ → ℝ}

/-- **The chart derivative of `a(β(s))` and of an envelope** `Ca^ne^{κa}β^{1−p}` along
`β_s = eβ`: `|a_s| ≤ 3e` and `|m_s| ≤ (3n + 3|κ| + p)e·m`. -/
lemma cold_env_deriv {ν Kc : ℝ} {β : ℝ → ℝ} {s e C κ p : ℝ} (n : ℕ)
    (Fs : ColdFacts K K' ν Kc (β s)) (hβd : HasDerivAt β (e * β s) s) (he : 0 ≤ e)
    (hKc : 7 ≤ Kc) (hC : 0 ≤ C) (hp : 1 ≤ p) :
    ∃ a' m' : ℝ, HasDerivAt (fun σ => famA K K' ν (β σ)) a' s ∧ |a'| ≤ 3 * e ∧
      HasDerivAt (fun σ => C * famA K K' ν (β σ) ^ n * exp (κ * famA K K' ν (β σ))
        * β σ ^ (1 - p)) m' s ∧
      |m'| ≤ (3 * n + 3 * |κ| + p) * e *
        (C * famA K K' ν (β s) ^ n * exp (κ * famA K K' ν (β s)) * β s ^ (1 - p)) := by
  obtain ⟨a₁, hda, ha1, ha2⟩ := Fs.hda
  obtain ⟨α', ζ', m₀', -, -, hm₀, -, -, hm₀b⟩ :=
    cold_chart_derivs (K := K) (K' := K') (p := p) (CMm := C) n Fs hβd he hKc hC hp
  have hβ0 : 0 < β s := by linarith [Fs.hβ]
  have ha0 : 0 < famA K K' ν (β s) := by linarith [Fs.ha]
  have hA : HasDerivAt (fun σ => famA K K' ν (β σ)) (a₁ * (e * β s)) s := hda.comp s hβd
  have hAb : |a₁ * (e * β s)| ≤ 3 * e := by
    have e1 : a₁ * (e * β s) = (β s * a₁) * e := by ring
    rw [e1, abs_mul, abs_of_nonneg he, abs_of_nonneg (by linarith)]
    nlinarith
  have hE : HasDerivAt (fun σ => exp (κ * famA K K' ν (β σ)))
      (exp (κ * famA K K' ν (β s)) * (κ * (a₁ * (e * β s)))) s := (hA.const_mul κ).exp
  have hprod : HasDerivAt
      (fun σ => C * famA K K' ν (β σ) ^ n * β σ ^ (1 - p) * exp (κ * famA K K' ν (β σ)))
      (m₀' * exp (κ * famA K K' ν (β s)) + C * famA K K' ν (β s) ^ n * β s ^ (1 - p)
        * (exp (κ * famA K K' ν (β s)) * (κ * (a₁ * (e * β s))))) s := hm₀.mul hE
  have hfun : (fun σ => C * famA K K' ν (β σ) ^ n * exp (κ * famA K K' ν (β σ))
        * β σ ^ (1 - p))
      = fun σ => C * famA K K' ν (β σ) ^ n * β σ ^ (1 - p) * exp (κ * famA K K' ν (β σ)) := by
    funext σ; ring
  refine ⟨a₁ * (e * β s), m₀' * exp (κ * famA K K' ν (β s))
    + C * famA K K' ν (β s) ^ n * β s ^ (1 - p)
      * (exp (κ * famA K K' ν (β s)) * (κ * (a₁ * (e * β s)))), hA, hAb, ?_, ?_⟩
  · rw [hfun]; exact hprod
  · obtain ⟨m₀, hm₀e⟩ : ∃ m₀, m₀ = C * famA K K' ν (β s) ^ n * β s ^ (1 - p) := ⟨_, rfl⟩
    obtain ⟨Ex, hEx⟩ : ∃ Ex, Ex = exp (κ * famA K K' ν (β s)) := ⟨_, rfl⟩
    have hm₀0 : 0 ≤ m₀ := by
      rw [hm₀e]
      have := Real.rpow_pos_of_pos hβ0 (1 - p)
      positivity
    have hEx0 : 0 < Ex := by rw [hEx]; exact exp_pos _
    rw [← hm₀e] at hm₀b ⊢
    rw [← hEx]
    have e3 : C * famA K K' ν (β s) ^ n * Ex * β s ^ (1 - p) = m₀ * Ex := by
      rw [hm₀e]; ring
    rw [e3]
    have t1 : |m₀' * Ex| ≤ (3 * n + p) * e * m₀ * Ex := by
      rw [abs_mul, abs_of_pos hEx0]
      exact mul_le_mul_of_nonneg_right hm₀b hEx0.le
    have t2 : |m₀ * (Ex * (κ * (a₁ * (e * β s))))| ≤ m₀ * Ex * (|κ| * (3 * e)) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hm₀0, abs_of_pos hEx0, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAb (abs_nonneg κ)) hEx0.le) hm₀0
    have t3 := abs_add_le (m₀' * Ex) (m₀ * (Ex * (κ * (a₁ * (e * β s)))))
    have e4 : (3 * ↑n + 3 * |κ| + p) * e * (m₀ * Ex)
        = (3 * n + p) * e * m₀ * Ex + m₀ * Ex * (|κ| * (3 * e)) := by ring
    rw [e4]
    linarith



/-! ### Slow rates and the final arithmetic -/

/-- The smallness constant of the gradient estimate for `1/2 ≤ k ≤ 1`. -/
lemma cold_small_const {k : ℝ} (hk1 : 1 / 2 ≤ k) :
    (1 : ℝ) / 3808 ≤ k / (4 * ((3 + 10 / k) * (8 / k + 4) + 8 / k)) := by
  have hk0 : 0 < k := by linarith
  have h10 : 10 / k ≤ 20 := by rw [div_le_iff₀ hk0]; linarith
  have h8 : 8 / k ≤ 16 := by rw [div_le_iff₀ hk0]; linarith
  have h10p : 0 < 10 / k := by positivity
  have h8p : 0 < 8 / k := by positivity
  have hprod : (3 + 10 / k) * (8 / k + 4) ≤ 23 * 20 :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- **The slow rate of the coefficients** on the cold interval:
`|c| + |ε| + |a_s| + |ζ_s| ≤ N(a)β^{1−p}`. -/
lemma cold_slow_arith {L a μ Pb β p Cg CM Kc e b c M0 a' ζ' : ℝ} {Dg DM : ℕ}
    (ha : 1 ≤ a) (hβ : 1 ≤ β) (hpL : p ≤ L) (hCg : 0 ≤ Cg) (hCM : 0 ≤ CM) (hKc : 0 ≤ Kc)
    (hμ0 : 0 < μ) (hmuP : μ * Pb ≤ 16 * exp 7 * a ^ 3 * β ^ (1 - L)) (hPb1 : 1 ≤ Pb)
    (he0 : 0 ≤ e) (he : e ≤ Cg * a ^ Dg * β ^ (-p)) (hM0le : M0 ≤ CM * a ^ DM)
    (hc : |c| ≤ Cg * a ^ Dg * (M0 * β ^ (1 - p))) (hb1 : |b| ≤ 1)
    (ha' : |a'| ≤ 3 * e) (hζ' : |ζ'| ≤ 3 * e * (2 * Kc * a) / Pb) :
    |c| + |e + (1 + 2 * b) * μ| + |a'| + |ζ'|
      ≤ (Cg * CM + 4 * Cg + 48 * exp 7 + 6 * Kc * Cg) * a ^ (Dg + DM + 3) * β ^ (1 - p) := by
  have hβ0 : 0 < β := by linarith
  have ha0 : 0 < a := by linarith
  have hPb0 : 0 < Pb := by linarith
  obtain ⟨R, hR⟩ : ∃ R, R = β ^ (1 - p) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = β ^ (-p) := ⟨_, rfl⟩
  have hRL : β ^ (1 - L) ≤ R := by
    rw [hR]; exact Real.rpow_le_rpow_of_exponent_le hβ (by linarith)
  have hQR : Q ≤ R := by
    rw [hQ, hR]; exact Real.rpow_le_rpow_of_exponent_le hβ (by linarith)
  rw [← hR] at hc ⊢
  rw [← hQ] at he
  have hR0 : 0 < R := by rw [hR]; exact Real.rpow_pos_of_pos hβ0 _
  have hQ0 : 0 < Q := by rw [hQ]; exact Real.rpow_pos_of_pos hβ0 _
  have hpowA : ∀ i j : ℕ, i ≤ j → a ^ i ≤ a ^ j := fun i j hij => pow_le_pow_right₀ ha hij
  -- e ≤ Cg a^{Dg} R
  have heR : e ≤ Cg * a ^ Dg * R :=
    he.trans (mul_le_mul_of_nonneg_left hQR (by positivity))
  have T0 : ∀ i : ℕ, i ≤ Dg + DM + 3 → ∀ C0 : ℝ, 0 ≤ C0 →
      C0 * a ^ i * R ≤ C0 * a ^ (Dg + DM + 3) * R := fun i hi C0 hC0 =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpowA _ _ hi) hC0) hR0.le
  -- |c|
  have T1 : |c| ≤ Cg * CM * a ^ (Dg + DM + 3) * R := by
    have h1 : M0 * R ≤ CM * a ^ DM * R := mul_le_mul_of_nonneg_right hM0le hR0.le
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Cg * a ^ Dg)
    have h3 : Cg * a ^ Dg * (CM * a ^ DM * R) = Cg * CM * a ^ (Dg + DM) * R := by ring
    have h4 := T0 (Dg + DM) (by omega) (Cg * CM) (by positivity)
    linarith
  -- |ε|
  have T2 : |e + (1 + 2 * b) * μ| ≤ (Cg + 48 * exp 7) * a ^ (Dg + DM + 3) * R := by
    have hb' := abs_le.mp hb1
    have u1 : (1 + 2 * b) * μ ≤ 3 * μ := mul_le_mul_of_nonneg_right (by linarith) hμ0.le
    have u2 : -1 * μ ≤ (1 + 2 * b) * μ := mul_le_mul_of_nonneg_right (by linarith) hμ0.le
    have h1 : |e + (1 + 2 * b) * μ| ≤ e + 3 * μ := by
      rw [abs_le]
      constructor
      · linarith
      · linarith
    have h2 : μ ≤ μ * Pb := by nlinarith
    have h3 : 16 * exp 7 * a ^ 3 * β ^ (1 - L) ≤ 16 * exp 7 * a ^ 3 * R :=
      mul_le_mul_of_nonneg_left hRL (by positivity)
    have h4 := T0 3 (by omega) (16 * exp 7) (by positivity)
    have h5 := T0 Dg (by omega) Cg hCg
    have e6 : (Cg + 48 * exp 7) * a ^ (Dg + DM + 3) * R
        = Cg * a ^ (Dg + DM + 3) * R + 3 * (16 * exp 7 * a ^ (Dg + DM + 3) * R) := by ring
    rw [e6]
    linarith
  -- |a'|
  have T3 : |a'| ≤ 3 * Cg * a ^ (Dg + DM + 3) * R := by
    have h5 := T0 Dg (by omega) Cg hCg
    have e7 : 3 * Cg * a ^ (Dg + DM + 3) * R = 3 * (Cg * a ^ (Dg + DM + 3) * R) := by ring
    rw [e7]
    linarith
  -- |ζ'|
  have T4 : |ζ'| ≤ 6 * Kc * Cg * a ^ (Dg + DM + 3) * R := by
    have h1 : 3 * e * (2 * Kc * a) / Pb ≤ 3 * e * (2 * Kc * a) := by
      rw [div_le_iff₀ hPb0]
      have h0 : 0 ≤ 3 * e * (2 * Kc * a) := by positivity
      nlinarith
    have h2 : 3 * e * (2 * Kc * a) ≤ 3 * (Cg * a ^ Dg * R) * (2 * Kc * a) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h3 : 3 * (Cg * a ^ Dg * R) * (2 * Kc * a) = 6 * Kc * Cg * a ^ (Dg + 1) * R := by ring
    have h4 := T0 (Dg + 1) (by omega) (6 * Kc * Cg) (by positivity)
    linarith
  have e8 : (Cg * CM + 4 * Cg + 48 * exp 7 + 6 * Kc * Cg) * a ^ (Dg + DM + 3) * R
      = Cg * CM * a ^ (Dg + DM + 3) * R + (Cg + 48 * exp 7) * a ^ (Dg + DM + 3) * R
        + 3 * Cg * a ^ (Dg + DM + 3) * R + 6 * Kc * Cg * a ^ (Dg + DM + 3) * R := by ring
  rw [e8]
  linarith

/-- The logarithmic derivatives of the envelopes are slow. -/
lemma cold_env_slow {a β p Cg e κ : ℝ} {Dg DM n nmax : ℕ} (ha : 1 ≤ a) (hβ : 1 ≤ β)
    (hp2 : p ≤ 2) (hCg : 0 ≤ Cg) (he0 : 0 ≤ e) (he : e ≤ Cg * a ^ Dg * β ^ (-p))
    (hn : n ≤ nmax) (hκ : |κ| ≤ 1 / 2) :
    (3 * n + 3 * |κ| + p) * e
      ≤ (3 * nmax + 4) * Cg * a ^ (Dg + DM + 3) * β ^ (1 - p) := by
  have hβ0 : 0 < β := by linarith
  have hQR : β ^ (-p) ≤ β ^ (1 - p) := Real.rpow_le_rpow_of_exponent_le hβ (by linarith)
  have hR0 : 0 < β ^ (1 - p) := Real.rpow_pos_of_pos hβ0 _
  have h1 : e ≤ Cg * a ^ (Dg + DM + 3) * β ^ (1 - p) := by
    have h2 : Cg * a ^ Dg * β ^ (-p) ≤ Cg * a ^ Dg * β ^ (1 - p) :=
      mul_le_mul_of_nonneg_left hQR (by positivity)
    have h3 : a ^ Dg ≤ a ^ (Dg + DM + 3) := pow_le_pow_right₀ ha (by omega)
    have h4 : Cg * a ^ Dg * β ^ (1 - p) ≤ Cg * a ^ (Dg + DM + 3) * β ^ (1 - p) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hCg) hR0.le
    linarith
  have hn' : (n : ℝ) ≤ nmax := by exact_mod_cast hn
  have h5 : 3 * (n : ℝ) + 3 * |κ| + p ≤ 3 * nmax + 4 := by linarith
  calc (3 * n + 3 * |κ| + p) * e ≤ (3 * nmax + 4) * e := mul_le_mul_of_nonneg_right h5 he0
    _ ≤ (3 * nmax + 4) * (Cg * a ^ (Dg + DM + 3) * β ^ (1 - p)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (3 * nmax + 4) * Cg * a ^ (Dg + DM + 3) * β ^ (1 - p) := by ring

/-- `e^{(1/2 − 1/(2ν))a} = e^{a/2}e^{−a/(2ν)}`. -/
lemma exp_kappa_u (ν a : ℝ) :
    exp ((1 / 2 - 1 / (2 * ν)) * a) = exp (a / 2) * exp (-(a / (2 * ν))) := by
  rw [← exp_add]
  congr 1
  ring

/-- **The final arithmetic for the fuel gradient.** -/
lemma cold_final_u {ν a μ Pb R M0 cM Cu Ct C0u mζ W : ℝ} {nu nt n0u nmax : ℕ}
    (hν1 : 1 / 2 ≤ ν) (ha : 1 ≤ a) (hR0 : 0 < R) (hCu : 0 ≤ Cu) (hCt : 0 ≤ Ct)
    (hC0u : 0 ≤ C0u) (hnu : nu ≤ nmax) (hnt : nt ≤ nmax) (hn0u : n0u ≤ nmax + 1)
    (hcM : 0 < cM) (hM0 : cM ≤ M0) (hmu_lo : exp (-(a / (2 * ν))) ≤ μ)
    (hexpP : exp (a / 2) ≤ Pb) (hmζ0 : 0 ≤ mζ) (hmζ : mζ ≤ exp 1 * exp (-(a / (2 * ν))))
    (hW : W ≤ (8 * a / ν + 4) * (2 / ν * (Cu * a ^ nu * exp ((1 / 2 - 1 / (2 * ν)) * a) * R)
        + Ct * a ^ nt * exp (1 / 2 * a) * R * mζ)
      + exp 4 / (2 * ν) * (C0u * a ^ n0u * exp ((1 / 2 - 1 / (2 * ν)) * a) * R)) :
    W ≤ (80 * Cu + 60 * Ct + exp 4 * C0u) / cM * a ^ (nmax + 1) * (μ * Pb) * (M0 * R) := by
  have hν0 : 0 < ν := by linarith
  have ha0 : 0 < a := by linarith
  have hPb0 : 0 < Pb := lt_of_lt_of_le (exp_pos _) hexpP
  have hμ0 : 0 < μ := lt_of_lt_of_le (exp_pos _) hmu_lo
  rw [exp_kappa_u] at hW
  obtain ⟨X, hX⟩ : ∃ X, X = exp (a / 2) * exp (-(a / (2 * ν))) := ⟨_, rfl⟩
  rw [← hX] at hW
  have hX0 : 0 < X := by rw [hX]; positivity
  have hpowA : ∀ i j : ℕ, i ≤ j → a ^ i ≤ a ^ j := fun i j hij => pow_le_pow_right₀ ha hij
  have he3 : exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9; linarith
  have h8 : 8 * a / ν + 4 ≤ 20 * a := by
    have h1 : 8 * a / ν ≤ 16 * a := by
      rw [div_le_iff₀ hν0]; nlinarith
    linarith
  have h2 : 2 / ν ≤ 4 := by rw [div_le_iff₀ hν0]; linarith
  have h4 : exp 4 / (2 * ν) ≤ exp 4 := by
    rw [div_le_iff₀ (by positivity)]
    have := exp_pos 4
    nlinarith
  have hhalf : exp (1 / 2 * a) = exp (a / 2) := by congr 1; ring
  rw [hhalf] at hW
  have htr : Ct * a ^ nt * exp (a / 2) * R * mζ ≤ 3 * Ct * a ^ nmax * X * R := by
    have h0 : 0 ≤ Ct * a ^ nt * exp (a / 2) * R := by positivity
    have h1 := mul_le_mul_of_nonneg_left hmζ h0
    have h3 : Ct * a ^ nt * exp (a / 2) * R * (exp 1 * exp (-(a / (2 * ν))))
        = exp 1 * (Ct * a ^ nt * X * R) := by rw [hX]; ring
    have h5 : exp 1 * (Ct * a ^ nt * X * R) ≤ 3 * (Ct * a ^ nt * X * R) :=
      mul_le_mul_of_nonneg_right he3 (by positivity)
    have h6 : Ct * a ^ nt * X * R ≤ Ct * a ^ nmax * X * R :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hpowA _ _ hnt) hCt) hX0.le) hR0.le
    linarith
  have hfo : 2 / ν * (Cu * a ^ nu * X * R) ≤ 4 * Cu * a ^ nmax * X * R := by
    have h0 : 0 ≤ Cu * a ^ nu * X * R := by positivity
    have h1 := mul_le_mul_of_nonneg_right h2 h0
    have h6 : Cu * a ^ nu * X * R ≤ Cu * a ^ nmax * X * R :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hpowA _ _ hnu) hCu) hX0.le) hR0.le
    linarith
  have hin0 : 0 ≤ 2 / ν * (Cu * a ^ nu * X * R) + Ct * a ^ nt * exp (a / 2) * R * mζ := by
    positivity
  have hout : (8 * a / ν + 4) * (2 / ν * (Cu * a ^ nu * X * R)
        + Ct * a ^ nt * exp (a / 2) * R * mζ)
      ≤ 20 * a * ((4 * Cu + 3 * Ct) * a ^ nmax * X * R) := by
    refine mul_le_mul h8 ?_ hin0 (by positivity)
    have e : (4 * Cu + 3 * Ct) * a ^ nmax * X * R
        = 4 * Cu * a ^ nmax * X * R + 3 * Ct * a ^ nmax * X * R := by ring
    rw [e]
    linarith
  have hlast : exp 4 / (2 * ν) * (C0u * a ^ n0u * X * R)
      ≤ exp 4 * (C0u * a ^ (nmax + 1) * X * R) := by
    refine mul_le_mul h4 ?_ (by positivity) (exp_pos _).le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hpowA _ _ hn0u) hC0u) hX0.le) hR0.le
  have hsum : W ≤ (80 * Cu + 60 * Ct + exp 4 * C0u) * a ^ (nmax + 1) * (X * R) := by
    have e : (80 * Cu + 60 * Ct + exp 4 * C0u) * a ^ (nmax + 1) * (X * R)
        = 20 * a * ((4 * Cu + 3 * Ct) * a ^ nmax * X * R)
          + exp 4 * (C0u * a ^ (nmax + 1) * X * R) := by ring
    rw [e]
    linarith
  have hXR : X * R ≤ μ * Pb * (M0 * R) / cM := by
    rw [le_div_iff₀ hcM]
    have h1 : X ≤ Pb * μ := by
      rw [hX]; exact mul_le_mul hexpP hmu_lo (exp_pos _).le hPb0.le
    have h2' : cM * R ≤ M0 * R := mul_le_mul_of_nonneg_right hM0 hR0.le
    have h3 : X * (cM * R) ≤ Pb * μ * (M0 * R) :=
      mul_le_mul h1 h2' (by positivity) (by positivity)
    have e1 : X * R * cM = X * (cM * R) := by ring
    have e2 : μ * Pb * (M0 * R) = Pb * μ * (M0 * R) := by ring
    rw [e1, e2]
    exact h3
  have hfin := mul_le_mul_of_nonneg_left hXR
    (by positivity : 0 ≤ (80 * Cu + 60 * Ct + exp 4 * C0u) * a ^ (nmax + 1))
  have e9 : (80 * Cu + 60 * Ct + exp 4 * C0u) * a ^ (nmax + 1) * (μ * Pb * (M0 * R) / cM)
      = (80 * Cu + 60 * Ct + exp 4 * C0u) / cM * a ^ (nmax + 1) * (μ * Pb) * (M0 * R) := by
    field_simp
  rw [e9] at hfin
  linarith

/-- **The final arithmetic for the temperature gradient.** -/
lemma cold_final_v {a R M0 cM Cv Ct C0v mζ W : ℝ} {nv nt n0v nmax : ℕ}
    (ha : 1 ≤ a) (hR0 : 0 < R) (hCv : 0 ≤ Cv) (hCt : 0 ≤ Ct) (hC0v : 0 ≤ C0v)
    (hnv : nv ≤ nmax) (hnt : nt ≤ nmax) (hn0v : n0v ≤ nmax + 1) (hcM : 0 < cM)
    (hM0 : cM ≤ M0) (hmζ0 : 0 ≤ mζ) (hmζ : mζ ≤ exp 1 * exp (-(a / (2 * 1))))
    (hW : W ≤ (8 * a / 1 + 4) * (2 / 1 * (Cv * a ^ nv * exp (0 * a) * R)
        + Ct * a ^ nt * exp (1 / 2 * a) * R * mζ)
      + exp 4 / (2 * 1) * (C0v * a ^ n0v * exp (0 * a) * R)) :
    W ≤ (24 * Cv + 36 * Ct + exp 4 * C0v) / cM * a ^ (nmax + 1) * (M0 * R) := by
  have ha0 : 0 < a := by linarith
  rw [zero_mul, exp_zero, mul_one, mul_one, div_one, div_one, mul_one] at hW
  have hhalf : exp (1 / 2 * a) = exp (a / 2) := by congr 1; ring
  rw [hhalf] at hW
  rw [mul_one] at hmζ
  have hpowA : ∀ i j : ℕ, i ≤ j → a ^ i ≤ a ^ j := fun i j hij => pow_le_pow_right₀ ha hij
  have he3 : exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9; linarith
  have hEE : exp (a / 2) * exp (-(a / 2)) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  have htr : Ct * a ^ nt * exp (a / 2) * R * mζ ≤ 3 * Ct * a ^ nmax * R := by
    have h0 : 0 ≤ Ct * a ^ nt * exp (a / 2) * R := by positivity
    have h1 := mul_le_mul_of_nonneg_left hmζ h0
    have h3 : Ct * a ^ nt * exp (a / 2) * R * (exp 1 * exp (-(a / 2)))
        = exp 1 * (Ct * a ^ nt * R) * (exp (a / 2) * exp (-(a / 2))) := by ring
    rw [h3, hEE, mul_one] at h1
    have h5 : exp 1 * (Ct * a ^ nt * R) ≤ 3 * (Ct * a ^ nt * R) :=
      mul_le_mul_of_nonneg_right he3 (by positivity)
    have h6 : Ct * a ^ nt * R ≤ Ct * a ^ nmax * R :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpowA _ _ hnt) hCt) hR0.le
    linarith
  have hfo : 2 * (Cv * a ^ nv * R) ≤ 2 * Cv * a ^ nmax * R := by
    have h6 : Cv * a ^ nv * R ≤ Cv * a ^ nmax * R :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpowA _ _ hnv) hCv) hR0.le
    linarith
  have hin0 : 0 ≤ 2 * (Cv * a ^ nv * R) + Ct * a ^ nt * exp (a / 2) * R * mζ := by positivity
  have h8 : 8 * a + 4 ≤ 12 * a := by linarith
  have hout : (8 * a + 4) * (2 * (Cv * a ^ nv * R) + Ct * a ^ nt * exp (a / 2) * R * mζ)
      ≤ 12 * a * ((2 * Cv + 3 * Ct) * a ^ nmax * R) := by
    refine mul_le_mul h8 ?_ hin0 (by positivity)
    have e : (2 * Cv + 3 * Ct) * a ^ nmax * R
        = 2 * Cv * a ^ nmax * R + 3 * Ct * a ^ nmax * R := by ring
    rw [e]
    linarith
  have hlast : exp 4 / 2 * (C0v * a ^ n0v * R) ≤ exp 4 * (C0v * a ^ (nmax + 1) * R) := by
    refine mul_le_mul (by have := exp_pos 4; linarith) ?_ (by positivity) (exp_pos _).le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpowA _ _ hn0v) hC0v) hR0.le
  have hsum : W ≤ (24 * Cv + 36 * Ct + exp 4 * C0v) * a ^ (nmax + 1) * R := by
    have e : (24 * Cv + 36 * Ct + exp 4 * C0v) * a ^ (nmax + 1) * R
        = 12 * a * ((2 * Cv + 3 * Ct) * a ^ nmax * R)
          + exp 4 * (C0v * a ^ (nmax + 1) * R) := by ring
    rw [e]
    linarith
  have hRM : R ≤ M0 * R / cM := by
    rw [le_div_iff₀ hcM]
    have h2' : cM * R ≤ M0 * R := mul_le_mul_of_nonneg_right hM0 hR0.le
    linarith
  have hfin := mul_le_mul_of_nonneg_left hRM
    (by positivity : 0 ≤ (24 * Cv + 36 * Ct + exp 4 * C0v) * a ^ (nmax + 1))
  have e9 : (24 * Cv + 36 * Ct + exp 4 * C0v) * a ^ (nmax + 1) * (M0 * R / cM)
      = (24 * Cv + 36 * Ct + exp 4 * C0v) / cM * a ^ (nmax + 1) * (M0 * R) := by
    field_simp
  rw [e9] at hfin
  linarith


/-! ### The chart data of the gradient estimate -/

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 4000000 in
/-- **The coefficient data of the cold gradient estimate along a chart**: continuity and
derivatives of `a(β(s))`, of the cut `ζ(s)` and of the envelopes `Ca^ne^{κa}β^{1−p}`, the
slow rate `δ = C_δ a^{n_δ}β^{1−p}` and its smallness. -/
lemma cold_grad_chart_data {ρ : ℕ} (hρ : 2 ≤ ρ) {ν L : ℝ} (hL : L = 1 / ν)
    (hpL : pExp ρ < L) {Kc CH Cg CM Cδ : ℝ} (hKc : 21 ≤ Kc) (hCg : 0 ≤ Cg) (hCM : 0 ≤ CM)
    {Dg DM nmax : ℕ}
    (hCδ : Cδ = (Cg * CM + 4 * Cg + 48 * exp 7 + 6 * Kc * Cg) + (3 * nmax + 4) * Cg)
    {M₀ : ℝ → ℝ} {s₀ s₁ : ℝ} {β h b c e : ℝ → ℝ} (hβc : ContinuousOn β (Icc s₀ s₁))
    (hβd : ∀ s ∈ Ioo s₀ s₁, HasDerivAt β (e s * β s) s)
    (hFS : ∀ s ∈ Icc s₀ s₁, ColdGradFacts K K' ν Kc CH (β s))
    (hsmall : ∀ s ∈ Icc s₀ s₁,
      3808 * Cδ * famA K K' ν (β s) ^ (Dg + DM + 3 + 2) * β s ^ (1 - pExp ρ) ≤ 1)
    (hM₀ : ∀ s ∈ Icc s₀ s₁, M₀ (famA K K' ν (β s)) ≤ CM * famA K K' ν (β s) ^ DM)
    (he : ∀ s ∈ Icc s₀ s₁, 0 ≤ e s ∧ e s ≤ Cg * famA K K' ν (β s) ^ Dg * β s ^ (-pExp ρ))
    (hg : ∀ s ∈ Icc s₀ s₁, |b s| + |h s| + |c s| ≤
      Cg * famA K K' ν (β s) ^ Dg * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))) :
    ContinuousOn (fun σ => famA K K' ν (β σ)) (Icc s₀ s₁) ∧
    ContinuousOn (fun σ => coldZeta Kc (famA K K' ν (β σ))) (Icc s₀ s₁) ∧
    (∀ s ∈ Ioo s₀ s₁, HasDerivAt (fun σ => famA K K' ν (β σ)) (deriv (fun σ => famA K K' ν (β σ)) s) s) ∧
    (∀ s ∈ Ioo s₀ s₁, HasDerivAt (fun σ => coldZeta Kc (famA K K' ν (β σ))) (deriv (fun σ => coldZeta Kc (famA K K' ν (β σ))) s) s) ∧
    (∀ s ∈ Icc s₀ s₁, |b s| ≤ 1 ∧ |h s| ≤ 1 ∧ 0 ≤ Cδ * famA K K' ν (β s) ^ (Dg + DM + 3) * β s ^ (1 - pExp ρ) ∧
      Cδ * famA K K' ν (β s) ^ (Dg + DM + 3) * β s ^ (1 - pExp ρ) ≤ 1 / 3808 ∧ Cδ * famA K K' ν (β s) ^ (Dg + DM + 3) * β s ^ (1 - pExp ρ) * famA K K' ν (β s) ^ 2 ≤ 1 / 3808) ∧
    (∀ s ∈ Ioo s₀ s₁, |c s| + |e s + (1 + 2 * b s) * famMu K K' ν (β s)| + |deriv (fun σ => famA K K' ν (β σ)) s|
        + |deriv (fun σ => coldZeta Kc (famA K K' ν (β σ))) s| ≤ Cδ * famA K K' ν (β s) ^ (Dg + DM + 3) * β s ^ (1 - pExp ρ)) ∧
    (∀ (C : ℝ) (n : ℕ) (κ : ℝ), 0 ≤ C → n ≤ nmax → |κ| ≤ 1 / 2 →
      ContinuousOn (fun σ => C * famA K K' ν (β σ) ^ n * exp (κ * famA K K' ν (β σ)) * β σ ^ (1 - pExp ρ)) (Icc s₀ s₁) ∧
      ∀ s ∈ Ioo s₀ s₁,
        HasDerivAt (fun σ => C * famA K K' ν (β σ) ^ n * exp (κ * famA K K' ν (β σ)) * β σ ^ (1 - pExp ρ))
          (deriv (fun σ => C * famA K K' ν (β σ) ^ n * exp (κ * famA K K' ν (β σ)) * β σ ^ (1 - pExp ρ)) s) s ∧
        |deriv (fun σ => C * famA K K' ν (β σ) ^ n * exp (κ * famA K K' ν (β σ)) * β σ ^ (1 - pExp ρ)) s|
          ≤ Cδ * famA K K' ν (β s) ^ (Dg + DM + 3) * β s ^ (1 - pExp ρ) * (C * famA K K' ν (β s) ^ n * exp (κ * famA K K' ν (β s)) * β s ^ (1 - pExp ρ))) := by
  obtain ⟨hp1, hp2⟩ := pExp_nat_bounds hρ
  have hIoo : ∀ s, s ∈ Ioo s₀ s₁ → s ∈ Icc s₀ s₁ := fun s hs => ⟨hs.1.le, hs.2.le⟩
  have hKc7 : 7 ≤ Kc := by linarith
  have hKc0 : 0 ≤ Kc := by linarith
  have hCδ0 : 0 ≤ Cδ := by rw [hCδ]; positivity
  have hCδ1 : Cg * CM + 4 * Cg + 48 * exp 7 + 6 * Kc * Cg ≤ Cδ := by
    rw [hCδ]
    have : 0 ≤ (3 * (nmax : ℝ) + 4) * Cg := by positivity
    linarith
  have hCδ2 : (3 * (nmax : ℝ) + 4) * Cg ≤ Cδ := by
    rw [hCδ]
    have : 0 ≤ Cg * CM + 4 * Cg + 48 * exp 7 + 6 * Kc * Cg := by positivity
    linarith
  have ha1 : ∀ s ∈ Icc s₀ s₁, 1 ≤ famA K K' ν (β s) := fun s hs => by linarith [(hFS s hs).cf.ha]
  have hβ1 : ∀ s ∈ Icc s₀ s₁, 1 ≤ β s := fun s hs => (hFS s hs).cf.hβ.le
  have hPb1 : ∀ s ∈ Icc s₀ s₁, 1 ≤ Pstar (famA K K' ν (β s)) := fun s hs => by
    linarith [(hFS s hs).cf.hPb]
  have hR0 : ∀ s ∈ Icc s₀ s₁, 0 < β s ^ (1 - pExp ρ) := fun s hs =>
    Real.rpow_pos_of_pos (by linarith [hβ1 s hs]) _
  -- continuity
  have haSc : ContinuousOn (fun σ => famA K K' ν (β σ)) (Icc s₀ s₁) := by
    intro s hs
    obtain ⟨a', hda, -, -⟩ := (hFS s hs).cf.hda
    exact hda.continuousAt.comp_continuousWithinAt (hβc s hs)
  have hPSc : ContinuousOn (fun s => Pstar (famA K K' ν (β s))) (Icc s₀ s₁) := by
    intro s hs
    obtain ⟨P', hdP, -⟩ := (hFS s hs).cf.hdP
    exact ContinuousAt.comp_continuousWithinAt (g := fun b => Pstar (famA K K' ν b))
      hdP.continuousAt (hβc s hs)
  have hζc : ContinuousOn (fun σ => coldZeta Kc (famA K K' ν (β σ))) (Icc s₀ s₁) := by
    have h1 : ContinuousOn (fun s => log (Pstar (famA K K' ν (β s)))) (Icc s₀ s₁) :=
      hPSc.log fun s hs => (by linarith [hPb1 s hs] : (0 : ℝ) < Pstar (famA K K' ν (β s))).ne'
    exact continuousOn_const (c := (1 : ℝ)) (s := Icc s₀ s₁) |>.sub
      ((((continuousOn_const (c := Kc)).mul h1).add (continuousOn_const (c := innerC0))).div hPSc
        fun s hs => (by linarith [hPb1 s hs] : (0 : ℝ) < Pstar (famA K K' ν (β s))).ne')
  -- the size of δ
  have hδs : ∀ s ∈ Icc s₀ s₁, 0 ≤ Cδ * famA K K' ν (β s) ^ (Dg + DM + 3) * β s ^ (1 - pExp ρ) ∧
      Cδ * famA K K' ν (β s) ^ (Dg + DM + 3) * β s ^ (1 - pExp ρ) ≤ 1 / 3808 ∧ Cδ * famA K K' ν (β s) ^ (Dg + DM + 3) * β s ^ (1 - pExp ρ) * famA K K' ν (β s) ^ 2 ≤ 1 / 3808 := by
    intro s hs
    have h1 := hsmall s hs
    have hR := hR0 s hs
    have ha := ha1 s hs
    have e1 : Cδ * famA K K' ν (β s) ^ (Dg + DM + 3) * β s ^ (1 - pExp ρ) * famA K K' ν (β s) ^ 2
        = Cδ * famA K K' ν (β s) ^ (Dg + DM + 3 + 2) * β s ^ (1 - pExp ρ) := by ring
    have h2 : Cδ * famA K K' ν (β s) ^ (Dg + DM + 3 + 2) * β s ^ (1 - pExp ρ) ≤ 1 / 3808 := by
      rw [le_div_iff₀ (by norm_num)]
      linarith
    have h3 : famA K K' ν (β s) ^ (Dg + DM + 3) ≤ famA K K' ν (β s) ^ (Dg + DM + 3 + 2) :=
      pow_le_pow_right₀ ha (by omega)
    have h4 : Cδ * famA K K' ν (β s) ^ (Dg + DM + 3) * β s ^ (1 - pExp ρ) ≤ Cδ * famA K K' ν (β s) ^ (Dg + DM + 3 + 2) * β s ^ (1 - pExp ρ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hCδ0) hR.le
    refine ⟨by positivity, by linarith, by rw [e1]; exact h2⟩
  -- the gauge
  have hΓ : ∀ s ∈ Icc s₀ s₁, Cg * famA K K' ν (β s) ^ Dg * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))
      ≤ Cδ * famA K K' ν (β s) ^ (Dg + DM + 3) * β s ^ (1 - pExp ρ) := by
    intro s hs
    have hR := hR0 s hs
    have ha := ha1 s hs
    have h1 : M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ) ≤ CM * famA K K' ν (β s) ^ DM * β s ^ (1 - pExp ρ) :=
      mul_le_mul_of_nonneg_right (hM₀ s hs) hR.le
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Cg * famA K K' ν (β s) ^ Dg)
    have h3 : Cg * famA K K' ν (β s) ^ Dg * (CM * famA K K' ν (β s) ^ DM * β s ^ (1 - pExp ρ))
        = Cg * CM * famA K K' ν (β s) ^ (Dg + DM) * β s ^ (1 - pExp ρ) := by ring
    have h4 : famA K K' ν (β s) ^ (Dg + DM) ≤ famA K K' ν (β s) ^ (Dg + DM + 3) :=
      pow_le_pow_right₀ ha (by omega)
    have h5 : Cg * CM * famA K K' ν (β s) ^ (Dg + DM) * β s ^ (1 - pExp ρ)
        ≤ Cδ * famA K K' ν (β s) ^ (Dg + DM + 3) * β s ^ (1 - pExp ρ) := by
      have h6 : Cg * CM ≤ Cδ := by
        have : 0 ≤ 4 * Cg + 48 * exp 7 + 6 * Kc * Cg := by positivity
        linarith
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul h6 h4 (by positivity) hCδ0) hR.le
    linarith
  have hgb : ∀ s ∈ Icc s₀ s₁, |b s| ≤ 1 ∧ |h s| ≤ 1 := by
    intro s hs
    have h1 := hg s hs
    have h2 := hΓ s hs
    have h3 := (hδs s hs).2.1
    have := abs_nonneg (b s); have := abs_nonneg (h s); have := abs_nonneg (c s)
    constructor <;> linarith
  refine ⟨haSc, hζc, ?_, ?_, fun s hs => ⟨(hgb s hs).1, (hgb s hs).2, hδs s hs⟩, ?_, ?_⟩
  · intro s hs
    obtain ⟨a', m', had, -, -, -⟩ := cold_env_deriv (K := K) (K' := K') (κ := 0) (C := 0)
      (p := pExp ρ) 0 (hFS s (hIoo s hs)).cf (hβd s hs) (he s (hIoo s hs)).1 hKc7 le_rfl hp1.le
    exact had.differentiableAt.hasDerivAt
  · intro s hs
    obtain ⟨α', ζ', m', -, hζd, -, -, -, -⟩ := cold_chart_derivs (K := K) (K' := K')
      (p := pExp ρ) (CMm := 0) 0 (hFS s (hIoo s hs)).cf (hβd s hs) (he s (hIoo s hs)).1 hKc7
      le_rfl hp1.le
    exact hζd.differentiableAt.hasDerivAt
  · intro s hs
    have hs' := hIoo s hs
    have Fs := (hFS s hs').cf
    obtain ⟨a', m', had, hab, -, -⟩ := cold_env_deriv (K := K) (K' := K') (κ := 0) (C := 0)
      (p := pExp ρ) 0 Fs (hβd s hs) (he s hs').1 hKc7 le_rfl hp1.le
    obtain ⟨α', ζ', m₂, -, hζd, -, -, hζb, -⟩ := cold_chart_derivs (K := K) (K' := K')
      (p := pExp ρ) (CMm := 0) 0 Fs (hβd s hs) (he s hs').1 hKc7 le_rfl hp1.le
    rw [had.deriv, hζd.deriv]
    have hmuP : famMu K K' ν (β s) * Pstar (famA K K' ν (β s)) ≤ 16 * exp 7 * famA K K' ν (β s) ^ 3 * β s ^ (1 - L) := by
      rw [hL]; exact Fs.hmuP
    have hcs : |c s| ≤ Cg * famA K K' ν (β s) ^ Dg * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) := by
      have h1 := hg s hs'
      have := abs_nonneg (b s); have := abs_nonneg (h s)
      linarith
    have h := cold_slow_arith (L := L) (Dg := Dg) (DM := DM) (ha1 s hs') (hβ1 s hs') hpL.le hCg
      hCM hKc0 Fs.hmu hmuP (hPb1 s hs') (he s hs').1 (he s hs').2 (hM₀ s hs') hcs
      (hgb s hs').1 hab hζb
    have h2 : (Cg * CM + 4 * Cg + 48 * exp 7 + 6 * Kc * Cg) * famA K K' ν (β s) ^ (Dg + DM + 3)
          * β s ^ (1 - pExp ρ)
        ≤ Cδ * famA K K' ν (β s) ^ (Dg + DM + 3) * β s ^ (1 - pExp ρ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCδ1
        (pow_nonneg (by linarith [ha1 s hs']) _)) (hR0 s hs').le
    linarith
  · intro C n κ hC hn hκ
    refine ⟨?_, fun s hs => ?_⟩
    · exact ((continuousOn_const.mul (haSc.pow n)).mul
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul haSc))).mul
        (hβc.rpow_const fun s hs => Or.inl (by linarith [hβ1 s hs] : (0 : ℝ) < β s).ne')
    · have hs' := hIoo s hs
      have Fs := (hFS s hs').cf
      obtain ⟨a', m', -, -, hmd, hmb⟩ := cold_env_deriv (K := K) (K' := K') (κ := κ) (C := C)
        (p := pExp ρ) n Fs (hβd s hs) (he s hs').1 hKc7 hC hp1.le
      refine ⟨hmd.differentiableAt.hasDerivAt, ?_⟩
      rw [hmd.deriv]
      have h1 := cold_env_slow (Dg := Dg) (DM := DM) (ha1 s hs') (hβ1 s hs') hp2 hCg
        (he s hs').1 (he s hs').2 hn hκ
      have h2 : (3 * (nmax : ℝ) + 4) * Cg * famA K K' ν (β s) ^ (Dg + DM + 3) * β s ^ (1 - pExp ρ)
          ≤ Cδ * famA K K' ν (β s) ^ (Dg + DM + 3) * β s ^ (1 - pExp ρ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCδ2
          (pow_nonneg (by linarith [ha1 s hs']) _)) (hR0 s hs').le
      have hE0 : 0 ≤ C * famA K K' ν (β s) ^ n * exp (κ * famA K K' ν (β s)) * β s ^ (1 - pExp ρ) := by
        have := hR0 s hs'
        have := ha1 s hs'
        positivity
      calc |m'| ≤ (3 * n + 3 * |κ| + pExp ρ) * e s * (C * famA K K' ν (β s) ^ n * exp (κ * famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) := hmb
        _ ≤ Cδ * famA K K' ν (β s) ^ (Dg + DM + 3) * β s ^ (1 - pExp ρ) * (C * famA K K' ν (β s) ^ n * exp (κ * famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) :=
            mul_le_mul_of_nonneg_right (h1.trans h2) hE0

set_option maxHeartbeats 16000000 in
/-- **Corollary `coldgradv5:physical` for the constructed family: the weighted pointwise
gradient bounds.**  For the raw perturbations `(u, v)` of a chart with the gauge
`(coldtrajv5:gauge)`, under the hypotheses of the cold-depth theorem, the trace bound
`|u_x| + |v_x| ≤ N(a)P_bΔ` at the cut `x = ζ(s)` and the initial weighted gradient bounds:
`m_ν|u_x| ≤ N(a)μP_bΔ` and `m₁|v_x| ≤ N(a)Δ` on the whole moving cold interval, uniformly in
its time length (`m_k = e^{−ax²/(2k)}`, `Δ = M₀(a)β^{1−p}`). -/
theorem coldgradv5_physical_family (hF : ColdFamily K K') {ρ : ℕ} (hρ : 2 ≤ ρ) {ν L : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hνL : ν * L = 1) (hpL : pExp ρ < L)
    {Km Kp : ℝ} (hKm : 0 < Km) (hKmp : Km ≤ Kp) {Cg : ℝ} (hCg : 0 ≤ Cg) (Dg : ℕ)
    {M₀ : ℝ → ℝ} {aM cM CM : ℝ} (hcM : 0 < cM) (DM : ℕ)
    (hM₀ : ∀ a : ℝ, aM ≤ a → cM ≤ M₀ a ∧ M₀ a ≤ CM * a ^ DM)
    {Cf : ℝ} (hCf : 0 ≤ Cf) {Cbd : ℝ} (hCbd : 0 ≤ Cbd) (Dbd : ℕ) {Cin : ℝ} (hCin : 0 ≤ Cin)
    (Din : ℕ) {Ctr : ℝ} (hCtr : 0 ≤ Ctr) (Dtr : ℕ) {Cgi : ℝ} (hCgi : 0 ≤ Cgi) (Dgi : ℕ) :
    ∃ Kc₀ : ℝ, ∀ Kc ≥ Kc₀, ∃ C : ℝ, 0 ≤ C ∧ ∃ D : ℕ, ∃ β₀ : ℝ,
      ∀ (s₀ s₁ : ℝ) (β Kf h b c e : ℝ → ℝ) (u v : ℝ → ℝ → ℝ), s₀ ≤ s₁ →
      ContinuousOn β (Icc s₀ s₁) → (∀ s ∈ Icc s₀ s₁, β₀ ≤ β s) →
      (∀ s ∈ Ioo s₀ s₁, HasDerivAt β (e s * β s) s) →
      (∀ s ∈ Icc s₀ s₁, Km ≤ Kf s ∧ Kf s ≤ Kp) →
      (∀ s ∈ Icc s₀ s₁, 0 ≤ e s ∧ e s ≤ Cg * famA K K' ν (β s) ^ Dg * β s ^ (-pExp ρ)) →
      (∀ s ∈ Icc s₀ s₁, |b s| + |h s| + |c s| ≤
        Cg * famA K K' ν (β s) ^ Dg * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))) →
      (∀ s x, v s (-x) = v s x) → (∀ s x, u s (-x) = u s x) →
      ContinuousOn (Function.uncurry u)
        {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁ ∧ 0 ≤ q.2 ∧ q.2 ≤ coldZeta Kc (famA K K' ν (β q.1))} →
      ContinuousOn (Function.uncurry v)
        {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁ ∧ 0 ≤ q.2 ∧ q.2 ≤ coldZeta Kc (famA K K' ν (β q.1))} →
      (∀ s ∈ Icc s₀ s₁, ∀ x, 0 ≤ x → x ≤ coldZeta Kc (famA K K' ν (β s)) →
        DifferentiableAt ℝ (u s) x ∧ DifferentiableAt ℝ (v s) x) →
      (∀ s ∈ Ioo s₀ s₁, ∀ x, 0 ≤ x → x ≤ coldZeta Kc (famA K K' ν (β s)) →
        DifferentiableAt ℝ (fun σ => u σ x) s ∧ DifferentiableAt ℝ (fun σ => v σ x) s) →
      (∀ s ∈ Ioo s₀ s₁, ∀ x, 0 < x → x < coldZeta Kc (famA K K' ν (β s)) →
        DifferentiableAt ℝ (deriv (u s)) x ∧
        deriv (fun σ => u σ x) s =
          ν * deriv (deriv (u s)) x - (famA K K' ν (β s) + c s) * x * deriv (u s) x +
            (e s + (1 + 2 * b s) * famMu K K' ν (β s)) * u s x +
            e s * (refF K K' ν (β s) x - β s * deriv (fun β' => refF K K' ν β' x) (β s)) +
            2 * famMu K K' ν (β s) * b s * refF K K' ν (β s) x +
            c s * (-(x * refF' K K' ν (β s) x)) -
            exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
              rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s)
                (v s x) - refF K K' ν (β s) x)) →
      (∀ s ∈ Ioo s₀ s₁, ∀ x, 0 ≤ x → x < coldZeta Kc (famA K K' ν (β s)) →
        DifferentiableAt ℝ (fun σ => v σ x) s ∧ DifferentiableAt ℝ (v s) x ∧
        DifferentiableAt ℝ (deriv (v s)) x ∧
        deriv (fun σ => v σ x) s =
          deriv (deriv (v s)) x - (famA K K' ν (β s) + c s) * x * deriv (v s) x +
            (e s + (1 + 2 * b s) * famMu K K' ν (β s)) * v s x +
            c s * (-(x * refW' K K' ν (β s) x) - 2) +
            (e s + (1 + 2 * b s) * famMu K K' ν (β s)) *
              (refW K K' ν (β s) x - calW (β s) - 2 * h s) -
            e s * (β s * deriv (fun β' => refW K K' ν β' x) (β s)) +
            L * (exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
              rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s)
                (v s x) - refF K K' ν (β s) x))) →
      (∀ s ∈ Icc s₀ s₁, ∀ x, 0 ≤ x → x ≤ coldZeta Kc (famA K K' ν (β s)) →
        0 ≤ refF K K' ν (β s) x + u s x ∧ refF K K' ν (β s) x + u s x ≤ Cf * β s) →
      (∀ s ∈ Icc s₀ s₁,
        |v s (coldZeta Kc (famA K K' ν (β s)))| ≤ Cbd * famA K K' ν (β s) ^ Dbd *
          (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))) →
      (∀ x, 0 ≤ x → x ≤ coldZeta Kc (famA K K' ν (β s₀)) →
        |v s₀ x| ≤ Cin * famA K K' ν (β s₀) ^ Din *
          (M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ)) *
          (1 + (refWmax K K' ν (β s₀) - refW K K' ν (β s₀) x))) →
      (∀ s ∈ Ioo s₀ s₁, |deriv (u s) (coldZeta Kc (famA K K' ν (β s)))| + |deriv (v s) (coldZeta Kc (famA K K' ν (β s)))|
        ≤ Ctr * famA K K' ν (β s) ^ Dtr * Pstar (famA K K' ν (β s)) * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))) →
      (∀ x, 0 ≤ x → x ≤ coldZeta Kc (famA K K' ν (β s₀)) →
        exp (-(famA K K' ν (β s₀) * x ^ 2 / (2 * ν))) * |deriv (u s₀) x| ≤ (Cgi * famA K K' ν (β s₀) ^ Dgi * (famMu K K' ν (β s₀) * Pstar (famA K K' ν (β s₀))) * (M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ))) ∧
        exp (-(famA K K' ν (β s₀) * x ^ 2 / 2)) * |deriv (v s₀) x| ≤ (Cgi * famA K K' ν (β s₀) ^ Dgi * (M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ)))) →
      ∀ s ∈ Icc s₀ s₁, ∀ x, 0 ≤ x → x ≤ coldZeta Kc (famA K K' ν (β s)) →
        exp (-(famA K K' ν (β s) * x ^ 2 / (2 * ν))) * |deriv (u s) x|
          ≤ C * famA K K' ν (β s) ^ D * (famMu K K' ν (β s) * Pstar (famA K K' ν (β s))) * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) ∧
        exp (-(famA K K' ν (β s) * x ^ 2 / 2)) * |deriv (v s) x|
          ≤ C * famA K K' ν (β s) ^ D * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) := by
  obtain ⟨hp1, hp2⟩ := pExp_nat_bounds hρ
  have hν0 : 0 < ν := by linarith
  have hL : L = 1 / ν := by field_simp; linarith
  have hL2 : L ≤ 2 := by rw [hL, div_le_iff₀ hν0]; linarith
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have hCM : 0 < CM := by
    obtain ⟨h1, h2⟩ := hM₀ (max aM 1) (le_max_left _ _)
    have h4 : (0 : ℝ) < max aM 1 ^ DM := by positivity
    by_contra hcon
    push Not at hcon
    nlinarith
  obtain ⟨Kd, hdepth⟩ := coldtrajv5_depth_family_even hF hρ hν1 hν2 hνL hpL hKm hKmp hCg Dg hcM
    DM hM₀ hCf hCbd Dbd hCin Din (J := 4) (by norm_num)
  obtain ⟨CH, hCH, hfacts⟩ := cold_grad_facts hF
  refine ⟨max Kd 21, fun Kc hKc => ?_⟩
  have hKc21 : 21 ≤ Kc := le_trans (le_max_right _ _) hKc
  have hKcd : Kd ≤ Kc := le_trans (le_max_left _ _) hKc
  have hKc0 : 0 ≤ Kc := by linarith
  obtain ⟨Cdep, hCdep, Ddep, hδdep⟩ := hdepth Kc hKcd
  obtain ⟨βdep, hdep⟩ := hδdep 1 one_pos
  obtain ⟨βF, hFs⟩ := hfacts Kc hKc21
  obtain ⟨nmax, hnmax⟩ : ∃ n : ℕ, n = Dg + DM + Dtr + Dgi + 4 := ⟨_, rfl⟩
  obtain ⟨Cδ, hCδ⟩ : ∃ C : ℝ, C = (Cg * CM + 4 * Cg + 48 * exp 7 + 6 * Kc * Cg)
      + (3 * (nmax : ℝ) + 4) * Cg := ⟨_, rfl⟩
  obtain ⟨Cu, hCu⟩ : ∃ C : ℝ, C = 8 * Cg * CH + 64 * Cg * CM + 1 := ⟨_, rfl⟩
  obtain ⟨Cv, hCv⟩ : ∃ C : ℝ, C = 4 * Cg * CM + 604 * Cg + 96 * exp 7 + 1 := ⟨_, rfl⟩
  obtain ⟨Ct, hCt⟩ : ∃ C : ℝ, C = 4 * Ctr * CM + 1 := ⟨_, rfl⟩
  obtain ⟨C0u, hC0u⟩ : ∃ C : ℝ, C = 8 * Cgi * CM := ⟨_, rfl⟩
  obtain ⟨C0v, hC0v⟩ : ∃ C : ℝ, C = Cgi * CM := ⟨_, rfl⟩
  have hCu0 : 0 < Cu := by rw [hCu]; positivity
  have hCv0 : 0 < Cv := by rw [hCv]; positivity
  have hCt0 : 0 < Ct := by rw [hCt]; positivity
  have hC0u0 : 0 ≤ C0u := by rw [hC0u]; positivity
  have hC0v0 : 0 ≤ C0v := by rw [hC0v]; positivity
  have E1 := eventually_poly_le_rpow (3808 * Cδ) (Dg + DM + 3 + 2) (sub_pos.mpr hp1)
  obtain ⟨βE, hβE⟩ := Filter.eventually_atTop.mp E1
  have hCfu0 : 0 ≤ (80 * Cu + 60 * Ct + exp 4 * C0u) / cM := by positivity
  have hCfv0 : 0 ≤ (24 * Cv + 36 * Ct + exp 4 * C0v) / cM := by positivity
  refine ⟨(80 * Cu + 60 * Ct + exp 4 * C0u) / cM + (24 * Cv + 36 * Ct + exp 4 * C0v) / cM,
    by positivity, nmax + 1, max (max βdep βF) (max βE (exp aM)), ?_⟩
  intro s₀ s₁ β Kf h b c e u v h01 hβc hββ hβd hK he hg hve hue huc hvc hD1 hD2 hueq hveq hfu hbd
    hinit htr hgi
  have hIoo : ∀ s, s ∈ Ioo s₀ s₁ → s ∈ Icc s₀ s₁ := fun s hs => ⟨hs.1.le, hs.2.le⟩
  have hs₀ : s₀ ∈ Icc s₀ s₁ := left_mem_Icc.mpr h01
  have hβ_dep : ∀ s ∈ Icc s₀ s₁, βdep ≤ β s := fun s hs =>
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (hββ s hs)
  have hβ_F : ∀ s ∈ Icc s₀ s₁, βF ≤ β s := fun s hs =>
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (hββ s hs)
  have hβ_E : ∀ s ∈ Icc s₀ s₁, βE ≤ β s := fun s hs =>
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (hββ s hs)
  have hβ_M : ∀ s ∈ Icc s₀ s₁, exp aM ≤ β s := fun s hs =>
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (hββ s hs)
  have hFS : ∀ s ∈ Icc s₀ s₁, ColdGradFacts K K' ν Kc CH (β s) := fun s hs =>
    hFs (β s) (hβ_F s hs) ν ⟨hν1, hν2.le⟩
  have ha1 : ∀ s ∈ Icc s₀ s₁, 1 ≤ famA K K' ν (β s) := fun s hs => by linarith [(hFS s hs).cf.ha]
  have hβ1 : ∀ s ∈ Icc s₀ s₁, 1 ≤ β s := fun s hs => (hFS s hs).cf.hβ.le
  have hR0 : ∀ s ∈ Icc s₀ s₁, 0 < β s ^ (1 - pExp ρ) := fun s hs =>
    Real.rpow_pos_of_pos (by linarith [hβ1 s hs]) _
  have hPb0 : ∀ s ∈ Icc s₀ s₁, 0 < Pstar (famA K K' ν (β s)) := fun s hs => by linarith [(hFS s hs).cf.hPb]
  have haM : ∀ s ∈ Icc s₀ s₁, aM ≤ famA K K' ν (β s) := by
    intro s hs
    have h1 : aM ≤ log (β s) := by
      have := Real.log_le_log (exp_pos _) (hβ_M s hs)
      rwa [Real.log_exp] at this
    linarith [(hFS s hs).cf.hloga]
  have hM₀' : ∀ s ∈ Icc s₀ s₁, cM ≤ M₀ (famA K K' ν (β s)) ∧ M₀ (famA K K' ν (β s)) ≤ CM * famA K K' ν (β s) ^ DM :=
    fun s hs => hM₀ _ (haM s hs)
  have hsmall : ∀ s ∈ Icc s₀ s₁,
      3808 * Cδ * famA K K' ν (β s) ^ (Dg + DM + 3 + 2) * β s ^ (1 - pExp ρ) ≤ 1 := by
    intro s hs
    have Fs := (hFS s hs).cf
    have h1 := hβE (β s) (hβ_E s hs) (famA K K' ν (β s)) (by linarith [ha1 s hs]) Fs.halog
    have hβ0 : 0 < β s := by linarith [hβ1 s hs]
    have h2 := mul_le_mul_of_nonneg_right h1 (hR0 s hs).le
    have h3 : β s ^ (pExp ρ - 1) * β s ^ (1 - pExp ρ) = 1 := by
      rw [← Real.rpow_add hβ0, show pExp ρ - 1 + (1 - pExp ρ) = 0 by ring, Real.rpow_zero]
    linarith
  obtain ⟨haSc, hζc, had, hζd, hgb, hslow, henv⟩ := cold_grad_chart_data (K := K) (K' := K')
    (Dg := Dg) (DM := DM) (M₀ := M₀) hρ hL hpL hKc21 hCg hCM.le hCδ hβc hβd hFS hsmall
    (fun s hs => (hM₀' s hs).2) he hg
  have hκu : |(1 / 2 - 1 / (2 * ν))| ≤ 1 / 2 := by
    have h1 : 1 / (2 * ν) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h2 : 0 < 1 / (2 * ν) := by positivity
    have h3 : 1 / 2 ≤ 1 / (2 * ν) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    rw [abs_le]
    constructor <;> linarith
  -- the reaction remainder from the cold-depth theorem
  have hNN : ∀ s ∈ Icc s₀ s₁, ∀ x, 0 ≤ x → x ≤ coldZeta Kc (famA K K' ν (β s)) →
      |exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
              rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s)
                (v s x) - refF K K' ν (β s) x)| ≤ 16 / Pstar (famA K K' ν (β s)) ^ 4 := by
    intro s hs x hx0 hx
    have h1 := (hdep s₀ s₁ β Kf h b c e u v hβc hβ_dep hβd hK he hg hve hue hvc hveq hfu hbd
      hinit s hs x hx0 hx).2.1
    have Fs := (hFS s hs).cf
    obtain ⟨hP1, hP2⟩ := Fs.hP
    have hPb := hPb0 s hs
    have hrP0 : 0 < refP K K' ν (β s) := by linarith
    have h2 : refP K K' ν (β s) ^ (-(4 : ℝ)) ≤ 16 / Pstar (famA K K' ν (β s)) ^ 4 := by
      rw [Real.rpow_neg hrP0.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : (Pstar (famA K K' ν (β s)) / 2) ^ 4 ≤ refP K K' ν (β s) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hP1 4
      have e4 : (Pstar (famA K K' ν (β s)) / 2) ^ 4 = Pstar (famA K K' ν (β s)) ^ 4 / 16 := by ring
      rw [e4] at h3
      linarith
    exact h1.trans h2
  -- the trace envelope
  have htrace : ∀ s ∈ Icc s₀ s₁,
      Ctr * famA K K' ν (β s) ^ Dtr * Pstar (famA K K' ν (β s)) * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))
        ≤ Ct * famA K K' ν (β s) ^ (Dtr + DM + 1) * exp ((1 / 2) * famA K K' ν (β s)) * β s ^ (1 - pExp ρ) := by
    intro s hs
    have Fs := hFS s hs
    have ha := ha1 s hs
    have hR := hR0 s hs
    have hPb := hPb0 s hs
    have hhalf : exp (1 / 2 * famA K K' ν (β s)) = exp (famA K K' ν (β s) / 2) := by congr 1; ring
    rw [hhalf]
    have h1 : Pstar (famA K K' ν (β s)) * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))
        ≤ 4 * famA K K' ν (β s) * exp (famA K K' ν (β s) / 2) * (CM * famA K K' ν (β s) ^ DM * β s ^ (1 - pExp ρ)) :=
      mul_le_mul Fs.hPb_hi (mul_le_mul_of_nonneg_right (hM₀' s hs).2 hR.le)
        (mul_nonneg (le_trans hcM.le (hM₀' s hs).1) hR.le) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Ctr * famA K K' ν (β s) ^ Dtr)
    have e3 : Ctr * famA K K' ν (β s) ^ Dtr * (4 * famA K K' ν (β s) * exp (famA K K' ν (β s) / 2)
          * (CM * famA K K' ν (β s) ^ DM * β s ^ (1 - pExp ρ)))
        = 4 * Ctr * CM * famA K K' ν (β s) ^ (Dtr + DM + 1) * exp (famA K K' ν (β s) / 2) * β s ^ (1 - pExp ρ) := by ring
    have h4 : 4 * Ctr * CM * famA K K' ν (β s) ^ (Dtr + DM + 1) * exp (famA K K' ν (β s) / 2) * β s ^ (1 - pExp ρ)
        ≤ Ct * famA K K' ν (β s) ^ (Dtr + DM + 1) * exp (famA K K' ν (β s) / 2) * β s ^ (1 - pExp ρ) := by
      rw [hCt]
      have h5 : 0 ≤ famA K K' ν (β s) ^ (Dtr + DM + 1) * exp (famA K K' ν (β s) / 2) * β s ^ (1 - pExp ρ) := by positivity
      nlinarith
    have e5 : Ctr * famA K K' ν (β s) ^ Dtr * Pstar (famA K K' ν (β s)) * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))
        = Ctr * famA K K' ν (β s) ^ Dtr * (Pstar (famA K K' ν (β s)) * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))) := by ring
    rw [e5]
    linarith
    -- facts common to both applications
  have hζ1 : ∀ s ∈ Icc s₀ s₁, 1 / 2 ≤ coldZeta Kc (famA K K' ν (β s)) := fun s hs => (hFS s hs).cf.hζ0
  have hζ2 : ∀ s ∈ Icc s₀ s₁, coldZeta Kc (famA K K' ν (β s)) ≤ 2 := fun s hs => by
    linarith [(hFS s hs).cf.hζ1]
  have ha2 : ∀ s ∈ Icc s₀ s₁, 2 ≤ famA K K' ν (β s) := fun s hs => by linarith [(hFS s hs).cf.ha]
  have hδa : ∀ s ∈ Ioo s₀ s₁, Cδ * famA K K' ν (β s) ^ (Dg + DM + 3) * β s ^ (1 - pExp ρ) ≤ famA K K' ν (β s) / 4 := fun s hs => by
    have h1 := (hgb s (hIoo s hs)).2.2.2.1
    have h2 := ha1 s (hIoo s hs)
    linarith
  have hslowA : ∀ s ∈ Ioo s₀ s₁,
      |famA K K' ν (β s) + c s - famA K K' ν (β s)| + |(e s + (1 + 2 * b s) * famMu K K' ν (β s))|
        + |deriv (fun σ => famA K K' ν (β σ)) s| + |deriv (fun σ => coldZeta Kc (famA K K' ν (β σ))) s| ≤ Cδ * famA K K' ν (β s) ^ (Dg + DM + 3) * β s ^ (1 - pExp ρ) := fun s hs => by
    rw [add_sub_cancel_left]
    exact hslow s hs
  have hEnvPos : ∀ (C : ℝ) (n : ℕ) (κ : ℝ), 0 ≤ C → ∀ s ∈ Icc s₀ s₁,
      0 ≤ C * famA K K' ν (β s) ^ n * exp (κ * famA K K' ν (β s)) * β s ^ (1 - pExp ρ) := fun C n κ hC s hs => by
    have h1 := hR0 s hs
    have h2 := ha1 s hs
    positivity
  have hEnvPos' : ∀ (C : ℝ) (n : ℕ) (κ : ℝ), 0 < C → ∀ s ∈ Icc s₀ s₁,
      0 < C * famA K K' ν (β s) ^ n * exp (κ * famA K K' ν (β s)) * β s ^ (1 - pExp ρ) := fun C n κ hC s hs => by
    have h1 := hR0 s hs
    have h2 := ha1 s hs
    positivity
  obtain ⟨hHc, hHd⟩ := henv Ct (Dtr + DM + 1) (1 / 2) hCt0.le (by omega)
    (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)])
  have hEu := henv Cu (Dg + DM + 4) (1 / 2 - 1 / (2 * ν)) hCu0.le (by omega) hκu
  have hE0u := henv C0u (Dgi + DM + 4) (1 / 2 - 1 / (2 * ν)) hC0u0 (by omega) hκu
  have hEv := henv Cv (Dg + DM + 3) 0 hCv0.le (by omega) (by norm_num)
  have hE0v := henv C0v (Dgi + DM + 1) 0 hC0v0 (by omega) (by norm_num)
  have hzζ : ∀ s ∈ Ioo s₀ s₁, |deriv (u s) (coldZeta Kc (famA K K' ν (β s)))| ≤ Ct * famA K K' ν (β s) ^ (Dtr + DM + 1) * exp ((1 / 2) * famA K K' ν (β s)) * β s ^ (1 - pExp ρ) ∧
      |deriv (v s) (coldZeta Kc (famA K K' ν (β s)))| ≤ Ct * famA K K' ν (β s) ^ (Dtr + DM + 1) * exp ((1 / 2) * famA K K' ν (β s)) * β s ^ (1 - pExp ρ) := by
    intro s hs
    have h1 := htr s hs
    have h2 := htrace s (hIoo s hs)
    have h3 := abs_nonneg (deriv (u s) (coldZeta Kc (famA K K' ν (β s))))
    have h4 := abs_nonneg (deriv (v s) (coldZeta Kc (famA K K' ν (β s))))
    constructor <;> linarith
  -- the forcing of the fuel equation
  have hGu : ∀ s ∈ Ioo s₀ s₁, ∀ x ∈ Ioo 0 (coldZeta Kc (famA K K' ν (β s))),
      exp (-(famA K K' ν (β s) * x ^ 2 / (2 * ν))) * |e s * (refF K K' ν (β s) x - β s * deriv (fun β' => refF K K' ν β' x) (β s)) +
            2 * famMu K K' ν (β s) * b s * refF K K' ν (β s) x +
            c s * (-(x * refF' K K' ν (β s) x)) -
            exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
              rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s)
                (v s x) - refF K K' ν (β s) x)| ≤ Cu * famA K K' ν (β s) ^ (Dg + DM + 4) * exp ((1 / 2 - 1 / (2 * ν)) * famA K K' ν (β s)) * β s ^ (1 - pExp ρ) := by
    intro s hs x hx
    have hs' := hIoo s hs
    have Fs := hFS s hs'
    have hxa : |x| ≤ coldZeta Kc (famA K K' ν (β s)) := by rw [abs_of_pos hx.1]; exact hx.2.le
    obtain ⟨fd, hfd, hfb⟩ := Fs.hfdot x hxa
    rw [hfd.deriv]
    obtain ⟨hf0, hf2⟩ := Fs.cf.hf x hxa
    have hgs := hg s hs'
    have hb0 := abs_nonneg (b s)
    have hh0 := abs_nonneg (h s)
    have hc0 := abs_nonneg (c s)
    have hm1 : exp (-(famA K K' ν (β s) * x ^ 2 / (2 * ν))) ≤ 1 := by
      rw [exp_le_one_iff]
      have h1 := ha1 s hs'
      have : 0 ≤ famA K K' ν (β s) * x ^ 2 / (2 * ν) := by positivity
      linarith
    have hbs : |b s| ≤ Cg * famA K K' ν (β s) ^ Dg * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) := by linarith
    have hcs : |c s| ≤ Cg * famA K K' ν (β s) ^ Dg * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) := by linarith
    have hh := cold_forcing_u (ν := ν) (Dg := Dg) (DM := DM) (CH := CH) (e := e s) (b := b s)
      (c := c s) (fd := fd) (xf' := x * refF' K K' ν (β s) x) hν1 (ha1 s hs')
      (hβ1 s hs') hp2 hCg hCM.le hCH Fs.cf.hmu Fs.hmu_hi Fs.hPb_hi Fs.cf.hexpP Fs.cf.hPβ
      (by linarith [Fs.cf.hPb]) (he s hs').1 (he s hs').2 (le_trans hcM.le (hM₀' s hs').1)
      (hM₀' s hs').2 hbs hcs (exp_pos _).le hm1 hf0.le hf2 hfb
      (Fs.hDf x hxa) (hNN s hs' x hx.1.le hx.2.le)
    rw [exp_kappa_u, hCu]
    exact hh
  -- the forcing of the temperature equation
  have hGv : ∀ s ∈ Ioo s₀ s₁, ∀ x ∈ Ioo 0 (coldZeta Kc (famA K K' ν (β s))),
      exp (-(famA K K' ν (β s) * x ^ 2 / (2 * 1))) * |c s * (-(x * refW' K K' ν (β s) x) - 2) +
            (e s + (1 + 2 * b s) * famMu K K' ν (β s)) *
              (refW K K' ν (β s) x - calW (β s) - 2 * h s) -
            e s * (β s * deriv (fun β' => refW K K' ν β' x) (β s)) +
            L * (exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
              rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s)
                (v s x) - refF K K' ν (β s) x))| ≤ Cv * famA K K' ν (β s) ^ (Dg + DM + 3) * exp (0 * famA K K' ν (β s)) * β s ^ (1 - pExp ρ) := by
    intro s hs x hx
    have hs' := hIoo s hs
    have Fs := hFS s hs'
    have hxa : |x| ≤ coldZeta Kc (famA K K' ν (β s)) := by rw [abs_of_pos hx.1]; exact hx.2.le
    have hx1 : |x| ≤ 1 := hxa.trans Fs.cf.hζ1.le
    obtain ⟨wd, hwd, hwb⟩ := Fs.cf.hwd x hx1
    rw [hwd.deriv]
    have hgs := hg s hs'
    have hb0 := abs_nonneg (b s)
    have hh0 := abs_nonneg (h s)
    obtain ⟨hsh1, hsh2⟩ := Fs.cf.hshape x hx1
    have hd0 := Fs.cf.hd0 x
    have hdp := Fs.cf.hdepth0 |x| ⟨abs_nonneg x, hx1⟩
    have hwdiff : |refW K K' ν (β s) x - refWmax K K' ν (β s)| ≤ Pstar (famA K K' ν (β s)) + 10 := by
      rw [abs_le]
      constructor <;> linarith
    have hsm := (cold_reaction_small (p := pExp ρ) hν1 (by linarith [ha1 s hs']) (hβ1 s hs') hp2
      Fs.cf.hexpP Fs.cf.hPβ (by linarith [Fs.cf.hPb])).2
    have hmuP : famMu K K' ν (β s) * Pstar (famA K K' ν (β s)) ≤ 16 * exp 7 * famA K K' ν (β s) ^ 3 * β s ^ (1 - L) := by
      rw [hL]; exact Fs.cf.hmuP
    have hc0 := abs_nonneg (c s)
    have hcs : |c s| ≤ Cg * famA K K' ν (β s) ^ Dg * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) := by linarith
    have hh := cold_forcing_v (L := L) (Dg := Dg) (DM := DM) (x := x) (e := e s) (b := b s)
      (c := c s) (h := h s) (bwd := β s * wd) (xw' := x * refW' K K' ν (β s) x)
      (m := exp (-(famA K K' ν (β s) * x ^ 2 / 2))) (ha1 s hs') (hβ1 s hs') hpL.le hL0 hL2 hCg hCM.le
      Fs.cf.hmu hmuP Fs.cf.hPβa (by linarith [Fs.cf.hPb]) hsm (he s hs').1 (he s hs').2
      (hM₀' s hs').2 hcs (hgb s hs').1 (hgb s hs').2.1 rfl hx1 (Fs.cf.hw' x hxa)
      hwdiff Fs.cf.hW hwb (hNN s hs' x hx.1.le hx.2.le)
    rw [mul_one, zero_mul, exp_zero, mul_one, hCv]
    exact hh
  -- the initial envelopes
  have hS0u : famA K K' ν (β s₀) * (Cgi * famA K K' ν (β s₀) ^ Dgi * (famMu K K' ν (β s₀) * Pstar (famA K K' ν (β s₀))) * (M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ))) ≤ C0u * famA K K' ν (β s₀) ^ (Dgi + DM + 4) * exp ((1 / 2 - 1 / (2 * ν)) * famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ) := by
    have Fs := hFS s₀ hs₀
    have ha := ha1 s₀ hs₀
    have hR := hR0 s₀ hs₀
    have hPb := hPb0 s₀ hs₀
    rw [exp_kappa_u, hC0u]
    have h1 := cold_muPb_le (ν := ν) ha hPb.le Fs.hmu_hi Fs.hPb_hi
    have h2 : M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ) ≤ CM * famA K K' ν (β s₀) ^ DM * β s₀ ^ (1 - pExp ρ) :=
      mul_le_mul_of_nonneg_right (hM₀' s₀ hs₀).2 hR.le
    have h3 : famMu K K' ν (β s₀) * Pstar (famA K K' ν (β s₀)) * (M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ))
        ≤ 8 * famA K K' ν (β s₀) ^ 3 * (exp (famA K K' ν (β s₀) / 2) * exp (-(famA K K' ν (β s₀) / (2 * ν))))
          * (CM * famA K K' ν (β s₀) ^ DM * β s₀ ^ (1 - pExp ρ)) :=
      mul_le_mul h1 h2 (mul_nonneg (le_trans hcM.le (hM₀' s₀ hs₀).1) hR.le) (by positivity)
    have h4 := mul_le_mul_of_nonneg_left h3
      (by positivity : 0 ≤ famA K K' ν (β s₀) * (Cgi * famA K K' ν (β s₀) ^ Dgi))
    calc famA K K' ν (β s₀) * (Cgi * famA K K' ν (β s₀) ^ Dgi * (famMu K K' ν (β s₀) * Pstar (famA K K' ν (β s₀))) * (M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ)))
        = famA K K' ν (β s₀) * (Cgi * famA K K' ν (β s₀) ^ Dgi)
          * (famMu K K' ν (β s₀) * Pstar (famA K K' ν (β s₀)) * (M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ))) := by ring
      _ ≤ famA K K' ν (β s₀) * (Cgi * famA K K' ν (β s₀) ^ Dgi)
          * (8 * famA K K' ν (β s₀) ^ 3 * (exp (famA K K' ν (β s₀) / 2) * exp (-(famA K K' ν (β s₀) / (2 * ν))))
            * (CM * famA K K' ν (β s₀) ^ DM * β s₀ ^ (1 - pExp ρ))) := h4
      _ = 8 * Cgi * CM * famA K K' ν (β s₀) ^ (Dgi + DM + 4)
          * (exp (famA K K' ν (β s₀) / 2) * exp (-(famA K K' ν (β s₀) / (2 * ν)))) * β s₀ ^ (1 - pExp ρ) := by ring
  have hS0v : famA K K' ν (β s₀) * (Cgi * famA K K' ν (β s₀) ^ Dgi * (M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ))) ≤ C0v * famA K K' ν (β s₀) ^ (Dgi + DM + 1) * exp (0 * famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ) := by
    have ha := ha1 s₀ hs₀
    have hR := hR0 s₀ hs₀
    rw [zero_mul, exp_zero, mul_one, hC0v]
    have h2 : M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ) ≤ CM * famA K K' ν (β s₀) ^ DM * β s₀ ^ (1 - pExp ρ) :=
      mul_le_mul_of_nonneg_right (hM₀' s₀ hs₀).2 hR.le
    have h4 := mul_le_mul_of_nonneg_left h2
      (by positivity : 0 ≤ famA K K' ν (β s₀) * (Cgi * famA K K' ν (β s₀) ^ Dgi))
    calc famA K K' ν (β s₀) * (Cgi * famA K K' ν (β s₀) ^ Dgi * (M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ)))
        = famA K K' ν (β s₀) * (Cgi * famA K K' ν (β s₀) ^ Dgi) * (M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ)) := by ring
      _ ≤ famA K K' ν (β s₀) * (Cgi * famA K K' ν (β s₀) ^ Dgi) * (CM * famA K K' ν (β s₀) ^ DM * β s₀ ^ (1 - pExp ρ)) := h4
      _ = Cgi * CM * famA K K' ν (β s₀) ^ (Dgi + DM + 1) * β s₀ ^ (1 - pExp ρ) := by ring
  -- the fuel gradient
  have hU : ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (coldZeta Kc (famA K K' ν (β s))),
      exp (-(famA K K' ν (β s) * x ^ 2 / (2 * ν))) * |deriv (u s) x|
        ≤ (8 * famA K K' ν (β s) / ν + 4) * (2 / ν * (Cu * famA K K' ν (β s) ^ (Dg + DM + 4) * exp ((1 / 2 - 1 / (2 * ν)) * famA K K' ν (β s)) * β s ^ (1 - pExp ρ))
            + Ct * famA K K' ν (β s) ^ (Dtr + DM + 1) * exp ((1 / 2) * famA K K' ν (β s)) * β s ^ (1 - pExp ρ) * exp (-(famA K K' ν (β s) * (coldZeta Kc (famA K K' ν (β s))) ^ 2 / (2 * ν))))
          + exp 4 / (2 * ν) * (C0u * famA K K' ν (β s) ^ (Dgi + DM + 4) * exp ((1 / 2 - 1 / (2 * ν)) * famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) := by
    exact Coupling.coldgrad_sup_absorbed (k := ν) (S₀ := (Cgi * famA K K' ν (β s₀) ^ Dgi * (famMu K K' ν (β s₀) * Pstar (famA K K' ν (β s₀))) * (M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ)))) hν0 h01
      (a := (fun σ => famA K K' ν (β σ))) (a' := (fun s => deriv (fun σ => famA K K' ν (β σ)) s))
      (ζ := (fun σ => coldZeta Kc (famA K K' ν (β σ)))) (ζ' := (fun s => deriv (fun σ => coldZeta Kc (famA K K' ν (β σ))) s))
      (A := fun s => famA K K' ν (β s) + c s) (ε := fun s => (e s + (1 + 2 * b s) * famMu K K' ν (β s)))
      (F := (fun σ => Cu * famA K K' ν (β σ) ^ (Dg + DM + 4) * exp ((1 / 2 - 1 / (2 * ν)) * famA K K' ν (β σ)) * β σ ^ (1 - pExp ρ))) (F' := (fun s => deriv (fun σ => Cu * famA K K' ν (β σ) ^ (Dg + DM + 4) * exp ((1 / 2 - 1 / (2 * ν)) * famA K K' ν (β σ)) * β σ ^ (1 - pExp ρ)) s))
      (H := (fun σ => Ct * famA K K' ν (β σ) ^ (Dtr + DM + 1) * exp ((1 / 2) * famA K K' ν (β σ)) * β σ ^ (1 - pExp ρ))) (H' := (fun s => deriv (fun σ => Ct * famA K K' ν (β σ) ^ (Dtr + DM + 1) * exp ((1 / 2) * famA K K' ν (β σ)) * β σ ^ (1 - pExp ρ)) s))
      (E₀ := (fun σ => C0u * famA K K' ν (β σ) ^ (Dgi + DM + 4) * exp ((1 / 2 - 1 / (2 * ν)) * famA K K' ν (β σ)) * β σ ^ (1 - pExp ρ))) (E₀' := (fun s => deriv (fun σ => C0u * famA K K' ν (β σ) ^ (Dgi + DM + 4) * exp ((1 / 2 - 1 / (2 * ν)) * famA K K' ν (β σ)) * β σ ^ (1 - pExp ρ)) s))
      (δ := (fun σ => Cδ * famA K K' ν (β σ) ^ (Dg + DM + 3) * β σ ^ (1 - pExp ρ)))
      (z := u) (zs := fun s x => deriv (fun σ => u σ x) s) (zx := fun s x => deriv (u s) x)
      (zxx := fun s x => deriv (deriv (u s)) x)
      (G := fun s x => e s * (refF K K' ν (β s) x - β s * deriv (fun β' => refF K K' ν β' x) (β s)) +
            2 * famMu K K' ν (β s) * b s * refF K K' ν (β s) x +
            c s * (-(x * refF' K K' ν (β s) x)) -
            exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
              rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s)
                (v s x) - refF K K' ν (β s) x))
      haSc hζc hEu.1 hHc had hζd (fun s hs => (hEu.2 s hs).1) (fun s hs => (hHd s hs).1)
      (fun s hs => by linarith [(hFS s hs).cf.ha]) ha2 hζ1 hζ2
      (fun s hs => hEnvPos _ _ _ (by positivity) s hs) (fun s hs => hEnvPos' _ _ _ hCt0 s hs)
      (fun s hs => by
        have h1 := (hgb s (hIoo s hs)).2.2.2.1
        linarith)
      hslowA (fun s hs => (hEu.2 s hs).2) (fun s hs => (hHd s hs).2)
      (fun s hs => Coupling.small_of_decay hν0 (ha1 s (hIoo s hs)) (hgb s (hIoo s hs)).2.2.1
        ((hgb s (hIoo s hs)).2.2.2.2.trans (cold_small_const hν1)))
      huc
      (fun s hs x hx => ((hD2 s hs x hx.1 hx.2).1).hasDerivAt)
      (fun s hs x hx => ((hD1 s hs x hx.1 hx.2).1).hasDerivAt)
      (fun s hs x hx => ((hueq s hs x hx.1 hx.2).1).hasDerivAt)
      (fun s hs x hx => by
        show deriv (fun σ => u σ x) s = ν * deriv (deriv (u s)) x - (famA K K' ν (β s) + c s) * (x * deriv (u s) x) + (e s + (1 + 2 * b s) * famMu K K' ν (β s)) * u s x + (e s * (refF K K' ν (β s) x - β s * deriv (fun β' => refF K K' ν β' x) (β s)) +
            2 * famMu K K' ν (β s) * b s * refF K K' ν (β s) x +
            c s * (-(x * refF' K K' ν (β s) x)) -
            exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
              rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s)
                (v s x) - refF K K' ν (β s) x))
        rw [(hueq s hs x hx.1 hx.2).2]
        ring)
      (fun s _ => deriv_even_zero (hue s))
      (fun s hs => (hzζ s hs).1) hGu
      (fun x hx => by
        exact (hgi x hx.1 hx.2).1)
      hE0u.1 (fun s hs => (hE0u.2 s hs).1)
      (fun s hs => hEnvPos _ _ _ (by positivity) s hs) (fun s hs => (hE0u.2 s hs).2) hδa hS0u
  -- the temperature gradient
  have hV : ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (coldZeta Kc (famA K K' ν (β s))),
      exp (-(famA K K' ν (β s) * x ^ 2 / (2 * 1))) * |deriv (v s) x|
        ≤ (8 * famA K K' ν (β s) / 1 + 4) * (2 / 1 * (Cv * famA K K' ν (β s) ^ (Dg + DM + 3) * exp (0 * famA K K' ν (β s)) * β s ^ (1 - pExp ρ))
            + Ct * famA K K' ν (β s) ^ (Dtr + DM + 1) * exp ((1 / 2) * famA K K' ν (β s)) * β s ^ (1 - pExp ρ) * exp (-(famA K K' ν (β s) * (coldZeta Kc (famA K K' ν (β s))) ^ 2 / (2 * 1))))
          + exp 4 / (2 * 1) * (C0v * famA K K' ν (β s) ^ (Dgi + DM + 1) * exp (0 * famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) := by
    exact Coupling.coldgrad_sup_absorbed (k := 1) (S₀ := (Cgi * famA K K' ν (β s₀) ^ Dgi * (M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ)))) one_pos h01
      (a := (fun σ => famA K K' ν (β σ))) (a' := (fun s => deriv (fun σ => famA K K' ν (β σ)) s))
      (ζ := (fun σ => coldZeta Kc (famA K K' ν (β σ)))) (ζ' := (fun s => deriv (fun σ => coldZeta Kc (famA K K' ν (β σ))) s))
      (A := fun s => famA K K' ν (β s) + c s) (ε := fun s => (e s + (1 + 2 * b s) * famMu K K' ν (β s)))
      (F := (fun σ => Cv * famA K K' ν (β σ) ^ (Dg + DM + 3) * exp (0 * famA K K' ν (β σ)) * β σ ^ (1 - pExp ρ))) (F' := (fun s => deriv (fun σ => Cv * famA K K' ν (β σ) ^ (Dg + DM + 3) * exp (0 * famA K K' ν (β σ)) * β σ ^ (1 - pExp ρ)) s))
      (H := (fun σ => Ct * famA K K' ν (β σ) ^ (Dtr + DM + 1) * exp ((1 / 2) * famA K K' ν (β σ)) * β σ ^ (1 - pExp ρ))) (H' := (fun s => deriv (fun σ => Ct * famA K K' ν (β σ) ^ (Dtr + DM + 1) * exp ((1 / 2) * famA K K' ν (β σ)) * β σ ^ (1 - pExp ρ)) s))
      (E₀ := (fun σ => C0v * famA K K' ν (β σ) ^ (Dgi + DM + 1) * exp (0 * famA K K' ν (β σ)) * β σ ^ (1 - pExp ρ))) (E₀' := (fun s => deriv (fun σ => C0v * famA K K' ν (β σ) ^ (Dgi + DM + 1) * exp (0 * famA K K' ν (β σ)) * β σ ^ (1 - pExp ρ)) s))
      (δ := (fun σ => Cδ * famA K K' ν (β σ) ^ (Dg + DM + 3) * β σ ^ (1 - pExp ρ)))
      (z := v) (zs := fun s x => deriv (fun σ => v σ x) s) (zx := fun s x => deriv (v s) x)
      (zxx := fun s x => deriv (deriv (v s)) x)
      (G := fun s x => c s * (-(x * refW' K K' ν (β s) x) - 2) +
            (e s + (1 + 2 * b s) * famMu K K' ν (β s)) *
              (refW K K' ν (β s) x - calW (β s) - 2 * h s) -
            e s * (β s * deriv (fun β' => refW K K' ν β' x) (β s)) +
            L * (exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
              rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s)
                (v s x) - refF K K' ν (β s) x)))
      haSc hζc hEv.1 hHc had hζd (fun s hs => (hEv.2 s hs).1) (fun s hs => (hHd s hs).1)
      (fun s hs => by linarith [(hFS s hs).cf.ha]) ha2 hζ1 hζ2
      (fun s hs => hEnvPos _ _ _ (by positivity) s hs) (fun s hs => hEnvPos' _ _ _ hCt0 s hs)
      (fun s hs => by
        have h1 := (hgb s (hIoo s hs)).2.2.2.1
        linarith)
      hslowA (fun s hs => (hEv.2 s hs).2) (fun s hs => (hHd s hs).2)
      (fun s hs => Coupling.small_of_decay one_pos (ha1 s (hIoo s hs)) (hgb s (hIoo s hs)).2.2.1
        ((hgb s (hIoo s hs)).2.2.2.2.trans (cold_small_const (by norm_num))))
      hvc
      (fun s hs x hx => ((hD2 s hs x hx.1 hx.2).2).hasDerivAt)
      (fun s hs x hx => ((hD1 s hs x hx.1 hx.2).2).hasDerivAt)
      (fun s hs x hx => ((hveq s hs x hx.1.le hx.2).2.2.1).hasDerivAt)
      (fun s hs x hx => by
        show deriv (fun σ => v σ x) s = 1 * deriv (deriv (v s)) x - (famA K K' ν (β s) + c s) * (x * deriv (v s) x) + (e s + (1 + 2 * b s) * famMu K K' ν (β s)) * v s x + (c s * (-(x * refW' K K' ν (β s) x) - 2) +
            (e s + (1 + 2 * b s) * famMu K K' ν (β s)) *
              (refW K K' ν (β s) x - calW (β s) - 2 * h s) -
            e s * (β s * deriv (fun β' => refW K K' ν β' x) (β s)) +
            L * (exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
              rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s)
                (v s x) - refF K K' ν (β s) x)))
        rw [(hveq s hs x hx.1.le hx.2).2.2.2]
        ring)
      (fun s _ => deriv_even_zero (hve s))
      (fun s hs => (hzζ s hs).2) hGv
      (fun x hx => by
        rw [mul_one]
        exact (hgi x hx.1 hx.2).2)
      hE0v.1 (fun s hs => (hE0v.2 s hs).1)
      (fun s hs => hEnvPos _ _ _ (by positivity) s hs) (fun s hs => (hE0v.2 s hs).2) hδa hS0v
  intro s hs x hx0 hx
  have Fs := hFS s hs
  have hmζu := cold_zeta_weight (k := ν) (ζ := coldZeta Kc (famA K K' ν (β s))) hν1 hKc0 (ha1 s hs) Fs.hbigK
    Fs.cf.hexpP Fs.cf.hlogP rfl
  have hmζv := cold_zeta_weight (k := 1) (ζ := coldZeta Kc (famA K K' ν (β s))) (by norm_num) hKc0 (ha1 s hs) Fs.hbigK
    Fs.cf.hexpP Fs.cf.hlogP rfl
  have hWu := hU s hs x ⟨hx0, hx⟩
  have hWv := hV s hs x ⟨hx0, hx⟩
  have hfinu := cold_final_u (nmax := nmax) hν1 (ha1 s hs) (hR0 s hs) hCu0.le hCt0.le hC0u0
    (by omega) (by omega) (by omega) hcM (hM₀' s hs).1 Fs.hmu_lo Fs.cf.hexpP (exp_pos _).le
    hmζu hWu
  have hfinv := cold_final_v (nmax := nmax) (ha1 s hs) (hR0 s hs) hCv0.le hCt0.le hC0v0
    (by omega) (by omega) (by omega) hcM (hM₀' s hs).1 (exp_pos _).le hmζv hWv
  have hM0pos : 0 < M₀ (famA K K' ν (β s)) := lt_of_lt_of_le hcM (hM₀' s hs).1
  have hA0 : 0 < famA K K' ν (β s) := by linarith [ha1 s hs]
  have hRp := hR0 s hs
  have hPbp := hPb0 s hs
  have hμp := Fs.cf.hmu
  constructor
  · have hnn : 0 ≤ famA K K' ν (β s) ^ (nmax + 1) * (famMu K K' ν (β s) * Pstar (famA K K' ν (β s)))
        * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) := by positivity
    have e1 : ((80 * Cu + 60 * Ct + exp 4 * C0u) / cM + (24 * Cv + 36 * Ct + exp 4 * C0v) / cM)
          * famA K K' ν (β s) ^ (nmax + 1) * (famMu K K' ν (β s) * Pstar (famA K K' ν (β s))) * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))
        = (80 * Cu + 60 * Ct + exp 4 * C0u) / cM * famA K K' ν (β s) ^ (nmax + 1)
            * (famMu K K' ν (β s) * Pstar (famA K K' ν (β s))) * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))
          + (24 * Cv + 36 * Ct + exp 4 * C0v) / cM * (famA K K' ν (β s) ^ (nmax + 1)
            * (famMu K K' ν (β s) * Pstar (famA K K' ν (β s))) * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))) := by ring
    rw [e1]
    have h2 := mul_nonneg hCfv0 hnn
    linarith
  · rw [mul_one] at hfinv
    have hnn : 0 ≤ famA K K' ν (β s) ^ (nmax + 1) * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) := by positivity
    have e1 : ((80 * Cu + 60 * Ct + exp 4 * C0u) / cM + (24 * Cv + 36 * Ct + exp 4 * C0v) / cM)
          * famA K K' ν (β s) ^ (nmax + 1) * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))
        = (24 * Cv + 36 * Ct + exp 4 * C0v) / cM * famA K K' ν (β s) ^ (nmax + 1)
            * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))
          + (80 * Cu + 60 * Ct + exp 4 * C0u) / cM * (famA K K' ν (β s) ^ (nmax + 1)
            * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))) := by ring
    rw [e1]
    have h2 := mul_nonneg hCfu0 hnn
    linarith


/-! ### From the weighted pointwise bounds to the displayed conclusions -/

/-- A nonnegative function bounded by `B` on `(0, ζ]` has `∫₀^ζ f ≤ Bζ` (no integrability is
needed). -/
lemma intervalIntegral_le_of_bound {f : ℝ → ℝ} {ζ B : ℝ} (hζ : 0 ≤ ζ)
    (hf0 : ∀ x, 0 < x → x ≤ ζ → 0 ≤ f x) (hfB : ∀ x, 0 < x → x ≤ ζ → f x ≤ B) :
    ∫ x in (0 : ℝ)..ζ, f x ≤ B * ζ := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := ζ) (C := B)
    (f := f) (fun x hx => by
      rw [Set.uIoc_of_le hζ] at hx
      rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x hx.1 hx.2)]
      exact hfB x hx.1 hx.2)
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hζ] at h
  exact (le_abs_self _).trans h

set_option maxHeartbeats 1600000 in
/-- **The displayed conclusions of Corollary `coldgradv5:physical` from the weighted pointwise
gradient bounds**, at one time: the pointwise bounds for `Du = x u_x`, `Dv = x v_x` and the
three weighted integrals. -/
lemma cold_physical_conclusions {ν a ζ Bu Bv : ℝ} {ux vx : ℝ → ℝ} (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν ≤ 1) (ha : 1 ≤ a) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hBu : 0 ≤ Bu) (hBv : 0 ≤ Bv)
    (hu : ∀ x, 0 ≤ x → x ≤ ζ → exp (-(a * x ^ 2 / (2 * ν))) * |ux x| ≤ Bu)
    (hv : ∀ x, 0 ≤ x → x ≤ ζ → exp (-(a * x ^ 2 / 2)) * |vx x| ≤ Bv) :
    (∀ x, 0 ≤ x → x ≤ ζ → |x * ux x| ≤ Bu / exp (-(a * x ^ 2 / (2 * ν))) ∧
      |x * vx x| ≤ 2 * a * Bv * (1 + x ^ 2 / exp (-(a * x ^ 2 / 2)))) ∧
    (∫ x in (0 : ℝ)..ζ, exp (-(a * x ^ 2 / (2 * ν))) * |x * ux x|) ≤ Bu ∧
    (∫ x in (0 : ℝ)..ζ, (x * ux x) ^ 2 * exp (-(a * x ^ 2 / (2 * ν))))
      ≤ Bu ^ 2 * exp (a / (2 * ν)) ∧
    (∫ x in (0 : ℝ)..ζ, ((x * ux x) ^ 2 + (x * vx x) ^ 2) * exp (-(a * x ^ 2 / 2)))
      ≤ Bu ^ 2 * (exp (a / ν) * exp (-(a / 2))) + Bv ^ 2 * exp (a / 2) := by
  have hν0 : 0 < ν := by linarith
  have ha0 : 0 < a := by linarith
  -- pointwise consequences
  have hpt : ∀ x, 0 ≤ x → x ≤ ζ →
      x ^ 2 ≤ 1 ∧ |x * ux x| ≤ |ux x| ∧ |x * vx x| ≤ |vx x| := by
    intro x hx0 hx
    have hx1 : x ≤ 1 := hx.trans hζ1
    refine ⟨by nlinarith, ?_, ?_⟩
    · rw [abs_mul, abs_of_nonneg hx0]
      nlinarith [abs_nonneg (ux x)]
    · rw [abs_mul, abs_of_nonneg hx0]
      nlinarith [abs_nonneg (vx x)]
  have hmν : ∀ x : ℝ, exp (-(a * x ^ 2 / (2 * ν))) * exp (a * x ^ 2 / (2 * ν)) = 1 := fun x => by
    rw [← exp_add, neg_add_cancel, exp_zero]
  have hm1 : ∀ x : ℝ, exp (-(a * x ^ 2 / 2)) * exp (a * x ^ 2 / 2) = 1 := fun x => by
    rw [← exp_add, neg_add_cancel, exp_zero]
  have hEν : ∀ x, x ^ 2 ≤ 1 → exp (a * x ^ 2 / (2 * ν)) ≤ exp (a / (2 * ν)) := fun x hx2 => by
    apply exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  have hE1 : ∀ x, x ^ 2 ≤ 1 → exp (a * x ^ 2 / 2) ≤ exp (a / 2) := fun x hx2 => by
    apply exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by norm_num)
    nlinarith
  -- |ux| ≤ Bu·e^{ax²/(2ν)}, |vx| ≤ Bv·e^{ax²/2}
  have hux : ∀ x, 0 ≤ x → x ≤ ζ → |ux x| ≤ Bu * exp (a * x ^ 2 / (2 * ν)) := by
    intro x hx0 hx
    have h1 := mul_le_mul_of_nonneg_right (hu x hx0 hx) (exp_pos (a * x ^ 2 / (2 * ν))).le
    have e : exp (-(a * x ^ 2 / (2 * ν))) * |ux x| * exp (a * x ^ 2 / (2 * ν)) = |ux x| := by
      rw [mul_right_comm, hmν, one_mul]
    linarith
  have hvx : ∀ x, 0 ≤ x → x ≤ ζ → |vx x| ≤ Bv * exp (a * x ^ 2 / 2) := by
    intro x hx0 hx
    have h1 := mul_le_mul_of_nonneg_right (hv x hx0 hx) (exp_pos (a * x ^ 2 / 2)).le
    have e : exp (-(a * x ^ 2 / 2)) * |vx x| * exp (a * x ^ 2 / 2) = |vx x| := by
      rw [mul_right_comm, hm1, one_mul]
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the pointwise bounds
    intro x hx0 hx
    obtain ⟨hx2, hDu, hDv⟩ := hpt x hx0 hx
    have hx1 : x ≤ 1 := hx.trans hζ1
    constructor
    · rw [le_div_iff₀ (exp_pos _)]
      have h1 := hu x hx0 hx
      have h2 := mul_le_mul_of_nonneg_right hDu (exp_pos (-(a * x ^ 2 / (2 * ν)))).le
      linarith
    · have hinv : (1 : ℝ) / exp (-(a * x ^ 2 / 2)) = exp (a * x ^ 2 / 2) := by
        rw [exp_neg, one_div, inv_inv]
      have e1 : x ^ 2 / exp (-(a * x ^ 2 / 2)) = x ^ 2 * exp (a * x ^ 2 / 2) := by
        rw [← hinv]; ring
      rw [e1]
      have hE0 := exp_pos (a * x ^ 2 / 2)
      have hvb := hvx x hx0 hx
      -- x·e^{ax²/2} ≤ 2a(1 + x²e^{ax²/2})
      have hkey : x * exp (a * x ^ 2 / 2) ≤ 2 * a * (1 + x ^ 2 * exp (a * x ^ 2 / 2)) := by
        rcases le_or_gt 1 (a * x ^ 2) with h1 | h1
        · have h2 : x ≤ a * x ^ 2 := by nlinarith
          have h3 : x * exp (a * x ^ 2 / 2) ≤ a * x ^ 2 * exp (a * x ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right h2 hE0.le
          have h4 : 0 ≤ a * (x ^ 2 * exp (a * x ^ 2 / 2)) := by positivity
          nlinarith
        · have h2 : exp (a * x ^ 2 / 2) ≤ exp 1 := exp_le_exp.mpr (by linarith)
          have h3 : exp 1 ≤ 3 := by
            have := Real.exp_one_lt_d9; linarith
          have h4 : x * exp (a * x ^ 2 / 2) ≤ 1 * 3 :=
            mul_le_mul hx1 (h2.trans h3) hE0.le (by norm_num)
          have h5 : 0 ≤ a * (x ^ 2 * exp (a * x ^ 2 / 2)) := by positivity
          nlinarith
      have h6 : |x * vx x| ≤ x * (Bv * exp (a * x ^ 2 / 2)) := by
        rw [abs_mul, abs_of_nonneg hx0]
        exact mul_le_mul_of_nonneg_left hvb hx0
      have h7 := mul_le_mul_of_nonneg_left hkey hBv
      calc |x * vx x| ≤ x * (Bv * exp (a * x ^ 2 / 2)) := h6
        _ = Bv * (x * exp (a * x ^ 2 / 2)) := by ring
        _ ≤ Bv * (2 * a * (1 + x ^ 2 * exp (a * x ^ 2 / 2))) := h7
        _ = 2 * a * Bv * (1 + x ^ 2 * exp (a * x ^ 2 / 2)) := by ring
  · -- the weighted fuel mass
    have h := intervalIntegral_le_of_bound (f := fun x => exp (-(a * x ^ 2 / (2 * ν))) * |x * ux x|)
      (B := Bu) hζ0 (fun x _ _ => by positivity) (fun x hx0 hx => by
        obtain ⟨-, hDu, -⟩ := hpt x hx0.le hx
        have h1 := hu x hx0.le hx
        have h2 := mul_le_mul_of_nonneg_left hDu (exp_pos (-(a * x ^ 2 / (2 * ν)))).le
        linarith)
    have h2 : Bu * ζ ≤ Bu := by nlinarith
    exact h.trans h2
  · -- the natural fuel `L²` norm
    have h := intervalIntegral_le_of_bound
      (f := fun x => (x * ux x) ^ 2 * exp (-(a * x ^ 2 / (2 * ν))))
      (B := Bu ^ 2 * exp (a / (2 * ν))) hζ0 (fun x _ _ => by positivity) (fun x hx0 hx => by
        obtain ⟨hx2, hDu, -⟩ := hpt x hx0.le hx
        have hb := hux x hx0.le hx
        have hE := hEν x hx2
        have hEp := exp_pos (a * x ^ 2 / (2 * ν))
        have h1 : (x * ux x) ^ 2 ≤ (Bu * exp (a * x ^ 2 / (2 * ν))) ^ 2 := by
          rw [← sq_abs (x * ux x)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hDu.trans hb) 2
        have h2 := mul_le_mul_of_nonneg_right h1 (exp_pos (-(a * x ^ 2 / (2 * ν)))).le
        have e : (Bu * exp (a * x ^ 2 / (2 * ν))) ^ 2 * exp (-(a * x ^ 2 / (2 * ν)))
            = Bu ^ 2 * exp (a * x ^ 2 / (2 * ν))
              * (exp (-(a * x ^ 2 / (2 * ν))) * exp (a * x ^ 2 / (2 * ν))) := by ring
        rw [e, hmν, mul_one] at h2
        have h3 : Bu ^ 2 * exp (a * x ^ 2 / (2 * ν)) ≤ Bu ^ 2 * exp (a / (2 * ν)) :=
          mul_le_mul_of_nonneg_left hE (by positivity)
        linarith)
    have h2 : Bu ^ 2 * exp (a / (2 * ν)) * ζ ≤ Bu ^ 2 * exp (a / (2 * ν)) := by
      have : 0 ≤ Bu ^ 2 * exp (a / (2 * ν)) := by positivity
      nlinarith
    exact h.trans h2
  · -- the `L²(m₁)` norm of the pair
    have hκ : 0 ≤ 1 / ν - 1 / 2 := by
      have : 1 ≤ 1 / ν := by rw [le_div_iff₀ hν0]; linarith
      linarith
    have h := intervalIntegral_le_of_bound
      (f := fun x => ((x * ux x) ^ 2 + (x * vx x) ^ 2) * exp (-(a * x ^ 2 / 2)))
      (B := Bu ^ 2 * (exp (a / ν) * exp (-(a / 2))) + Bv ^ 2 * exp (a / 2)) hζ0
      (fun x _ _ => by positivity) (fun x hx0 hx => by
        obtain ⟨hx2, hDu, hDv⟩ := hpt x hx0.le hx
        have hbu := hux x hx0.le hx
        have hbv := hvx x hx0.le hx
        have h1 : (x * ux x) ^ 2 ≤ (Bu * exp (a * x ^ 2 / (2 * ν))) ^ 2 := by
          rw [← sq_abs (x * ux x)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hDu.trans hbu) 2
        have h2 : (x * vx x) ^ 2 ≤ (Bv * exp (a * x ^ 2 / 2)) ^ 2 := by
          rw [← sq_abs (x * vx x)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hDv.trans hbv) 2
        have hm := exp_pos (-(a * x ^ 2 / 2))
        -- the fuel part
        have e1 : (Bu * exp (a * x ^ 2 / (2 * ν))) ^ 2 * exp (-(a * x ^ 2 / 2))
            = Bu ^ 2 * exp ((1 / ν - 1 / 2) * (a * x ^ 2)) := by
          have : exp (a * x ^ 2 / (2 * ν)) ^ 2 * exp (-(a * x ^ 2 / 2))
              = exp ((1 / ν - 1 / 2) * (a * x ^ 2)) := by
            rw [sq, ← exp_add, ← exp_add]
            congr 1
            field_simp
            ring
          rw [mul_pow, mul_assoc, this]
        have h3 : exp ((1 / ν - 1 / 2) * (a * x ^ 2)) ≤ exp (a / ν) * exp (-(a / 2)) := by
          rw [← exp_add]
          apply exp_le_exp.mpr
          have h4 : (1 / ν - 1 / 2) * (a * x ^ 2) ≤ (1 / ν - 1 / 2) * (a * 1) :=
            mul_le_mul_of_nonneg_left (by nlinarith) hκ
          have e5 : (1 / ν - 1 / 2) * (a * 1) = a / ν + -(a / 2) := by ring
          linarith
        have h5 : (x * ux x) ^ 2 * exp (-(a * x ^ 2 / 2))
            ≤ Bu ^ 2 * (exp (a / ν) * exp (-(a / 2))) := by
          have := mul_le_mul_of_nonneg_right h1 hm.le
          rw [e1] at this
          have := mul_le_mul_of_nonneg_left h3 (sq_nonneg Bu)
          linarith
        -- the temperature part
        have e2 : (Bv * exp (a * x ^ 2 / 2)) ^ 2 * exp (-(a * x ^ 2 / 2))
            = Bv ^ 2 * exp (a * x ^ 2 / 2)
              * (exp (-(a * x ^ 2 / 2)) * exp (a * x ^ 2 / 2)) := by ring
        have h6 : (x * vx x) ^ 2 * exp (-(a * x ^ 2 / 2)) ≤ Bv ^ 2 * exp (a / 2) := by
          have := mul_le_mul_of_nonneg_right h2 hm.le
          rw [e2, hm1, mul_one] at this
          have := mul_le_mul_of_nonneg_left (hE1 x hx2) (sq_nonneg Bv)
          linarith
        have e7 : ((x * ux x) ^ 2 + (x * vx x) ^ 2) * exp (-(a * x ^ 2 / 2))
            = (x * ux x) ^ 2 * exp (-(a * x ^ 2 / 2))
              + (x * vx x) ^ 2 * exp (-(a * x ^ 2 / 2)) := by ring
        rw [e7]
        linarith)
    have h2 : (Bu ^ 2 * (exp (a / ν) * exp (-(a / 2))) + Bv ^ 2 * exp (a / 2)) * ζ
        ≤ Bu ^ 2 * (exp (a / ν) * exp (-(a / 2))) + Bv ^ 2 * exp (a / 2) := by
      have : 0 ≤ Bu ^ 2 * (exp (a / ν) * exp (-(a / 2))) + Bv ^ 2 * exp (a / 2) := by positivity
      nlinarith
    exact h.trans h2


set_option maxHeartbeats 800000 in
/-- The integral bounds in the scales of the statement: `√μ P_bΔ` and `√P_b Δ`. -/
lemma cold_physical_scales {ν a μ Pb Δ C : ℝ} {D : ℕ} (ha : 1 ≤ a) (hC : 0 ≤ C) (hΔ : 0 ≤ Δ)
    (hμ0 : 0 < μ) (hmu_hi : μ ≤ 2 * a ^ 2 * exp (-(a / (2 * ν))))
    (hPb_hi : Pb ≤ 4 * a * exp (a / 2)) (hexpP : exp (a / 2) ≤ Pb) :
    √((C * a ^ D * (μ * Pb) * Δ) ^ 2 * exp (a / (2 * ν)))
        ≤ 5 * C * a ^ (D + 3) * √μ * Pb * Δ ∧
    √((C * a ^ D * (μ * Pb) * Δ) ^ 2 * (exp (a / ν) * exp (-(a / 2)))
        + (C * a ^ D * Δ) ^ 2 * exp (a / 2)) ≤ 5 * C * a ^ (D + 3) * √Pb * Δ := by
  have ha0 : 0 < a := by linarith
  have hPb0 : 0 < Pb := lt_of_lt_of_le (exp_pos _) hexpP
  obtain ⟨Y, hY⟩ : ∃ Y, Y = C * a ^ D * Δ := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have e0 : C * a ^ D * (μ * Pb) * Δ = Y * μ * Pb := by rw [hY]; ring
  have hEμ : μ * exp (a / (2 * ν)) ≤ 2 * a ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hmu_hi (exp_pos (a / (2 * ν))).le
    have e : 2 * a ^ 2 * exp (-(a / (2 * ν))) * exp (a / (2 * ν)) = 2 * a ^ 2 := by
      rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
    linarith
  have hsμ : √μ ^ 2 = μ := Real.sq_sqrt hμ0.le
  have hsP : √Pb ^ 2 = Pb := Real.sq_sqrt hPb0.le
  have hsμ0 : 0 ≤ √μ := Real.sqrt_nonneg _
  have hsP0 : 0 ≤ √Pb := Real.sqrt_nonneg _
  have ha6 : (1 : ℝ) ≤ a ^ 6 := one_le_pow₀ ha
  have ha26 : a ^ 2 ≤ a ^ 6 := pow_le_pow_right₀ ha (by norm_num)
  have ha56 : a ^ 5 ≤ a ^ 6 := pow_le_pow_right₀ ha (by norm_num)
  constructor
  · rw [e0, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have e1 : 5 * C * a ^ (D + 3) * √μ * Pb * Δ = 5 * a ^ 3 * (Y * √μ * Pb) := by
      rw [hY]; ring
    rw [e1]
    have h1 : (Y * μ * Pb) ^ 2 * exp (a / (2 * ν))
        = (Y * Pb) ^ 2 * μ * (μ * exp (a / (2 * ν))) := by ring
    have h2 : (Y * Pb) ^ 2 * μ * (μ * exp (a / (2 * ν))) ≤ (Y * Pb) ^ 2 * μ * (2 * a ^ 2) :=
      mul_le_mul_of_nonneg_left hEμ (by positivity)
    have h3 : (5 * a ^ 3 * (Y * √μ * Pb)) ^ 2 = (Y * Pb) ^ 2 * √μ ^ 2 * (25 * a ^ 6) := by ring
    rw [h1, h3, hsμ]
    have h4 : (2 : ℝ) * a ^ 2 ≤ 25 * a ^ 6 := by nlinarith
    have h5 : (Y * Pb) ^ 2 * μ * (2 * a ^ 2) ≤ (Y * Pb) ^ 2 * μ * (25 * a ^ 6) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    linarith
  · rw [e0, ← hY, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have e1 : 5 * C * a ^ (D + 3) * √Pb * Δ = 5 * a ^ 3 * (Y * √Pb) := by
      rw [hY]; ring
    rw [e1]
    have h3 : (5 * a ^ 3 * (Y * √Pb)) ^ 2 = 25 * a ^ 6 * (Y ^ 2 * √Pb ^ 2) := by ring
    rw [h3, hsP]
    have hEE : exp (a / ν) = exp (a / (2 * ν)) ^ 2 := by
      rw [sq, ← exp_add]
      congr 1
      ring
    have h4 : (μ * exp (a / (2 * ν))) ^ 2 ≤ (2 * a ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hEμ 2
    have h5 : Pb * exp (-(a / 2)) ≤ 4 * a := by
      have := mul_le_mul_of_nonneg_right hPb_hi (exp_pos (-(a / 2))).le
      have e : 4 * a * exp (a / 2) * exp (-(a / 2)) = 4 * a := by
        rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
      linarith
    have t1 : (Y * μ * Pb) ^ 2 * (exp (a / ν) * exp (-(a / 2)))
        = Y ^ 2 * Pb * ((μ * exp (a / (2 * ν))) ^ 2 * (Pb * exp (-(a / 2)))) := by
      rw [hEE]; ring
    have t2 : (μ * exp (a / (2 * ν))) ^ 2 * (Pb * exp (-(a / 2)))
        ≤ (2 * a ^ 2) ^ 2 * (4 * a) :=
      mul_le_mul h4 h5 (by positivity) (by positivity)
    have t3 := mul_le_mul_of_nonneg_left t2 (by positivity : 0 ≤ Y ^ 2 * Pb)
    have t4 : Y ^ 2 * exp (a / 2) ≤ Y ^ 2 * Pb := mul_le_mul_of_nonneg_left hexpP (sq_nonneg Y)
    have t5 : (2 * a ^ 2) ^ 2 * (4 * a) + 1 ≤ 25 * a ^ 6 := by nlinarith
    have t6 : Y ^ 2 * Pb * ((2 * a ^ 2) ^ 2 * (4 * a)) + Y ^ 2 * Pb
        ≤ 25 * a ^ 6 * (Y ^ 2 * Pb) := by
      have h0 : 0 ≤ Y ^ 2 * Pb := by positivity
      nlinarith
    rw [t1]
    linarith

set_option maxHeartbeats 4000000 in
/-- **Corollary `coldgradv5:physical` for the constructed family** (the actual cold raw forcing
and gradients), with all displayed conclusions: on the entire moving cold interval, uniformly
in its time length, for `Du = x u_x`, `Dv = x v_x`:
`|Du| ≤ N(a)μP_bΔ/m_ν`, `|Dv| ≤ N(a)Δ(1 + x²/m₁)` (`(coldgradv5:physicalpoint)`),
`‖D(u, v)‖_{L²(m₁; (0, ζ))} ≤ N(a)√P_b Δ`, `∫₀^ζ m_ν|Du| ≤ N(a)μP_bΔ`
(`(coldgradv5:physicalmass)`) and `‖Du‖_{L²(m_ν; (0, ζ))} ≤ N(a)√μ P_bΔ`. -/
theorem coldgradv5_physical_family_full (hF : ColdFamily K K') {ρ : ℕ} (hρ : 2 ≤ ρ) {ν L : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hνL : ν * L = 1) (hpL : pExp ρ < L)
    {Km Kp : ℝ} (hKm : 0 < Km) (hKmp : Km ≤ Kp) {Cg : ℝ} (hCg : 0 ≤ Cg) (Dg : ℕ)
    {M₀ : ℝ → ℝ} {aM cM CM : ℝ} (hcM : 0 < cM) (DM : ℕ)
    (hM₀ : ∀ a : ℝ, aM ≤ a → cM ≤ M₀ a ∧ M₀ a ≤ CM * a ^ DM)
    {Cf : ℝ} (hCf : 0 ≤ Cf) {Cbd : ℝ} (hCbd : 0 ≤ Cbd) (Dbd : ℕ) {Cin : ℝ} (hCin : 0 ≤ Cin)
    (Din : ℕ) {Ctr : ℝ} (hCtr : 0 ≤ Ctr) (Dtr : ℕ) {Cgi : ℝ} (hCgi : 0 ≤ Cgi) (Dgi : ℕ) :
    ∃ Kc₀ : ℝ, ∀ Kc ≥ Kc₀, ∃ C : ℝ, 0 ≤ C ∧ ∃ D : ℕ, ∃ β₀ : ℝ,
      ∀ (s₀ s₁ : ℝ) (β Kf h b c e : ℝ → ℝ) (u v : ℝ → ℝ → ℝ), s₀ ≤ s₁ →
      ContinuousOn β (Icc s₀ s₁) → (∀ s ∈ Icc s₀ s₁, β₀ ≤ β s) →
      (∀ s ∈ Ioo s₀ s₁, HasDerivAt β (e s * β s) s) →
      (∀ s ∈ Icc s₀ s₁, Km ≤ Kf s ∧ Kf s ≤ Kp) →
      (∀ s ∈ Icc s₀ s₁, 0 ≤ e s ∧ e s ≤ Cg * famA K K' ν (β s) ^ Dg * β s ^ (-pExp ρ)) →
      (∀ s ∈ Icc s₀ s₁, |b s| + |h s| + |c s| ≤
        Cg * famA K K' ν (β s) ^ Dg * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))) →
      (∀ s x, v s (-x) = v s x) → (∀ s x, u s (-x) = u s x) →
      ContinuousOn (Function.uncurry u)
        {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁ ∧ 0 ≤ q.2 ∧ q.2 ≤ coldZeta Kc (famA K K' ν (β q.1))} →
      ContinuousOn (Function.uncurry v)
        {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁ ∧ 0 ≤ q.2 ∧ q.2 ≤ coldZeta Kc (famA K K' ν (β q.1))} →
      (∀ s ∈ Icc s₀ s₁, ∀ x, 0 ≤ x → x ≤ coldZeta Kc (famA K K' ν (β s)) →
        DifferentiableAt ℝ (u s) x ∧ DifferentiableAt ℝ (v s) x) →
      (∀ s ∈ Ioo s₀ s₁, ∀ x, 0 ≤ x → x ≤ coldZeta Kc (famA K K' ν (β s)) →
        DifferentiableAt ℝ (fun σ => u σ x) s ∧ DifferentiableAt ℝ (fun σ => v σ x) s) →
      (∀ s ∈ Ioo s₀ s₁, ∀ x, 0 < x → x < coldZeta Kc (famA K K' ν (β s)) →
        DifferentiableAt ℝ (deriv (u s)) x ∧
        deriv (fun σ => u σ x) s =
          ν * deriv (deriv (u s)) x - (famA K K' ν (β s) + c s) * x * deriv (u s) x +
            (e s + (1 + 2 * b s) * famMu K K' ν (β s)) * u s x +
            e s * (refF K K' ν (β s) x - β s * deriv (fun β' => refF K K' ν β' x) (β s)) +
            2 * famMu K K' ν (β s) * b s * refF K K' ν (β s) x +
            c s * (-(x * refF' K K' ν (β s) x)) -
            exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
              rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s)
                (v s x) - refF K K' ν (β s) x)) →
      (∀ s ∈ Ioo s₀ s₁, ∀ x, 0 ≤ x → x < coldZeta Kc (famA K K' ν (β s)) →
        DifferentiableAt ℝ (fun σ => v σ x) s ∧ DifferentiableAt ℝ (v s) x ∧
        DifferentiableAt ℝ (deriv (v s)) x ∧
        deriv (fun σ => v σ x) s =
          deriv (deriv (v s)) x - (famA K K' ν (β s) + c s) * x * deriv (v s) x +
            (e s + (1 + 2 * b s) * famMu K K' ν (β s)) * v s x +
            c s * (-(x * refW' K K' ν (β s) x) - 2) +
            (e s + (1 + 2 * b s) * famMu K K' ν (β s)) *
              (refW K K' ν (β s) x - calW (β s) - 2 * h s) -
            e s * (β s * deriv (fun β' => refW K K' ν β' x) (β s)) +
            L * (exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
              rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s)
                (v s x) - refF K K' ν (β s) x))) →
      (∀ s ∈ Icc s₀ s₁, ∀ x, 0 ≤ x → x ≤ coldZeta Kc (famA K K' ν (β s)) →
        0 ≤ refF K K' ν (β s) x + u s x ∧ refF K K' ν (β s) x + u s x ≤ Cf * β s) →
      (∀ s ∈ Icc s₀ s₁,
        |v s (coldZeta Kc (famA K K' ν (β s)))| ≤ Cbd * famA K K' ν (β s) ^ Dbd *
          (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))) →
      (∀ x, 0 ≤ x → x ≤ coldZeta Kc (famA K K' ν (β s₀)) →
        |v s₀ x| ≤ Cin * famA K K' ν (β s₀) ^ Din *
          (M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ)) *
          (1 + (refWmax K K' ν (β s₀) - refW K K' ν (β s₀) x))) →
      (∀ s ∈ Ioo s₀ s₁, |deriv (u s) (coldZeta Kc (famA K K' ν (β s)))| + |deriv (v s) (coldZeta Kc (famA K K' ν (β s)))|
        ≤ Ctr * famA K K' ν (β s) ^ Dtr * Pstar (famA K K' ν (β s)) * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))) →
      (∀ x, 0 ≤ x → x ≤ coldZeta Kc (famA K K' ν (β s₀)) →
        exp (-(famA K K' ν (β s₀) * x ^ 2 / (2 * ν))) * |deriv (u s₀) x| ≤ (Cgi * famA K K' ν (β s₀) ^ Dgi * (famMu K K' ν (β s₀) * Pstar (famA K K' ν (β s₀))) * (M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ))) ∧
        exp (-(famA K K' ν (β s₀) * x ^ 2 / 2)) * |deriv (v s₀) x| ≤ (Cgi * famA K K' ν (β s₀) ^ Dgi * (M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ)))) →
      ∀ s ∈ Icc s₀ s₁,
        (∀ x, 0 ≤ x → x ≤ coldZeta Kc (famA K K' ν (β s)) →
          |x * deriv (u s) x|
            ≤ C * famA K K' ν (β s) ^ D * (famMu K K' ν (β s) * Pstar (famA K K' ν (β s))) * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) / exp (-(famA K K' ν (β s) * x ^ 2 / (2 * ν))) ∧
          |x * deriv (v s) x|
            ≤ C * famA K K' ν (β s) ^ D * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) * (1 + x ^ 2 / exp (-(famA K K' ν (β s) * x ^ 2 / 2)))) ∧
        √(∫ x in (0 : ℝ)..coldZeta Kc (famA K K' ν (β s)),
            ((x * deriv (u s) x) ^ 2 + (x * deriv (v s) x) ^ 2) * exp (-(famA K K' ν (β s) * x ^ 2 / 2)))
          ≤ C * famA K K' ν (β s) ^ D * √(Pstar (famA K K' ν (β s))) * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) ∧
        (∫ x in (0 : ℝ)..coldZeta Kc (famA K K' ν (β s)), exp (-(famA K K' ν (β s) * x ^ 2 / (2 * ν))) * |x * deriv (u s) x|)
          ≤ C * famA K K' ν (β s) ^ D * (famMu K K' ν (β s) * Pstar (famA K K' ν (β s))) * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) ∧
        √(∫ x in (0 : ℝ)..coldZeta Kc (famA K K' ν (β s)), (x * deriv (u s) x) ^ 2 * exp (-(famA K K' ν (β s) * x ^ 2 / (2 * ν))))
          ≤ C * famA K K' ν (β s) ^ D * √(famMu K K' ν (β s)) * Pstar (famA K K' ν (β s)) * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) := by
  obtain ⟨Kc₁, hmainK⟩ := coldgradv5_physical_family hF hρ hν1 hν2 hνL hpL hKm hKmp hCg Dg hcM
    DM hM₀ hCf hCbd Dbd hCin Din hCtr Dtr hCgi Dgi
  obtain ⟨CH, hCH, hfacts⟩ := cold_grad_facts hF
  refine ⟨max Kc₁ 21, fun Kc hKc => ?_⟩
  obtain ⟨C₁, hC₁, D₁, β₁, hmain⟩ := hmainK Kc (le_trans (le_max_left _ _) hKc)
  obtain ⟨βF, hFs⟩ := hfacts Kc (le_trans (le_max_right _ _) hKc)
  refine ⟨5 * C₁, by positivity, D₁ + 3, max β₁ (max βF (exp aM)), ?_⟩
  intro s₀ s₁ β Kf h b c e u v h01 hβc hββ hβd hK he hg hve hue huc hvc hD1 hD2 hueq hveq hfu hbd
    hinit htr hgi
  have hw := hmain s₀ s₁ β Kf h b c e u v h01 hβc
    (fun s hs => le_trans (le_max_left _ _) (hββ s hs)) hβd hK he hg hve hue huc hvc hD1 hD2
    hueq hveq hfu hbd hinit htr hgi
  intro s hs
  have Fs := hFs (β s) (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (hββ s hs)) ν
    ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  have ha1 : 1 ≤ famA K K' ν (β s) := by linarith [Fs.cf.ha]
  have hA0 : 0 < famA K K' ν (β s) := by linarith
  have hβ0 : 0 < β s := by linarith [Fs.cf.hβ]
  have hR0 : 0 < β s ^ (1 - pExp ρ) := Real.rpow_pos_of_pos hβ0 _
  have hPb0 : 0 < Pstar (famA K K' ν (β s)) := by linarith [Fs.cf.hPb]
  have hμ0 := Fs.cf.hmu
  have haM : aM ≤ famA K K' ν (β s) := by
    have h1 : aM ≤ log (β s) := by
      have := Real.log_le_log (exp_pos _)
        (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (hββ s hs))
      rwa [Real.log_exp] at this
    linarith [Fs.cf.hloga]
  have hM0 : 0 < M₀ (famA K K' ν (β s)) := lt_of_lt_of_le hcM (hM₀ _ haM).1
  have hΔ0 : 0 ≤ (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) := by positivity
  have hζ0 : 0 ≤ coldZeta Kc (famA K K' ν (β s)) := by linarith [Fs.cf.hζ0]
  have hpow : famA K K' ν (β s) ^ D₁ ≤ famA K K' ν (β s) ^ (D₁ + 3) := pow_le_pow_right₀ ha1 (by omega)
  have hBu0 : 0 ≤ C₁ * famA K K' ν (β s) ^ D₁ * (famMu K K' ν (β s) * Pstar (famA K K' ν (β s))) * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) := by positivity
  have hBv0 : 0 ≤ C₁ * famA K K' ν (β s) ^ D₁ * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) := by positivity
  obtain ⟨hpoint, hmass, hL2u, hL2⟩ := cold_physical_conclusions (ν := ν) (a := famA K K' ν (β s))
    (ζ := coldZeta Kc (famA K K' ν (β s))) (Bu := C₁ * famA K K' ν (β s) ^ D₁ * (famMu K K' ν (β s) * Pstar (famA K K' ν (β s))) * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))) (Bv := C₁ * famA K K' ν (β s) ^ D₁ * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)))
    (ux := deriv (u s)) (vx := deriv (v s)) hν1 hν2.le ha1 hζ0 Fs.cf.hζ1.le hBu0 hBv0
    (fun x hx0 hx => (hw s hs x hx0 hx).1) (fun x hx0 hx => (hw s hs x hx0 hx).2)
  obtain ⟨hsc1, hsc2⟩ := cold_physical_scales (ν := ν) (D := D₁) (Δ := (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))) ha1 hC₁ hΔ0
    hμ0 Fs.hmu_hi Fs.hPb_hi Fs.cf.hexpP
  have hBu5 : C₁ * famA K K' ν (β s) ^ D₁ * (famMu K K' ν (β s) * Pstar (famA K K' ν (β s))) * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))
      ≤ 5 * C₁ * famA K K' ν (β s) ^ (D₁ + 3) * (famMu K K' ν (β s) * Pstar (famA K K' ν (β s))) * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) := by
    have h0 : 0 ≤ C₁ * (famMu K K' ν (β s) * Pstar (famA K K' ν (β s))) * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hpow h0
    nlinarith
  refine ⟨fun x hx0 hx => ?_, ?_, hmass.trans hBu5, ?_⟩
  · obtain ⟨hp1, hp2⟩ := hpoint x hx0 hx
    constructor
    · exact hp1.trans (div_le_div_of_nonneg_right hBu5 (exp_pos _).le)
    · have hq : 0 ≤ 1 + x ^ 2 / exp (-(famA K K' ν (β s) * x ^ 2 / 2)) := by positivity
      have h0 : 0 ≤ C₁ * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) := by positivity
      have h1 : famA K K' ν (β s) * famA K K' ν (β s) ^ D₁ ≤ famA K K' ν (β s) ^ (D₁ + 3) := by
        rw [← pow_succ']
        exact pow_le_pow_right₀ ha1 (by omega)
      have h2 : 2 * famA K K' ν (β s) * (C₁ * famA K K' ν (β s) ^ D₁ * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)))
          ≤ 5 * C₁ * famA K K' ν (β s) ^ (D₁ + 3) * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) := by
        have h3 := mul_le_mul_of_nonneg_left h1 h0
        nlinarith
      exact hp2.trans (mul_le_mul_of_nonneg_right h2 hq)
  · exact (Real.sqrt_le_sqrt hL2).trans hsc2
  · exact (Real.sqrt_le_sqrt hL2u).trans hsc1

end ThermoBlowup
