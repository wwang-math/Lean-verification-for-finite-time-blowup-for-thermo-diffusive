/-
Copyright (c) 2026. All rights reserved.

# Track W, File 6: Theorem `weakdriftv4:pairings` and Lemma `ampparamv4:reaction`

Full unconditional formalizations for the constructed family (`ColdFamily K K'`):
1. **Theorem `weakdriftv4:pairings`** (paper lines 14856–14908, equation `weakdriftv4:result`):
   Combining our `Wave2_W1.weakdriftv4_density_of_row` with Track C's
   `CentralSp7.centralspacev4_variation_family` (and `pocketv4_two_family` + `centralprojv4_family`
   to align the actual weak eigenrow `ψ_s` directly to the exact `φ_s` and `φ_amp`), we prove
   absolute convergence of all pairing densities on `(0, ∞)` and the sharp bound
   `|ψ_s(D φ_s)| + |ψ_s(D φ_amp)| ≤ N(a) / P` (`weakdriftv4_pairings_family`).
2. **Lemma `ampparamv4:reaction`** (paper lines 14923–15000, equations `ampparamv4:reactionfactor`
   and `ampparamv4:reactionbound`):
   Defining the exact physical reaction-derivative factor
   `ℬ_β(u, v) = √E { ẇ u + f (ṙ / r) v }`, proving its exact algebraic identity
   `ℬ_β(u, v) = √E { ẇ (u + f v) + ḟ v }` (`reactionDerivFactor_eq_expanded`), its continuity on
   `[0, ∞)` via Track P's `ProfileC1_11.assemblev3_theorem` (`reactionDerivFactor_continuousOn`),
   and the full-half-line Gaussian `L²(ouMeasure a)` bound `‖ℬ_β φ_i‖_{L²(m)} ≤ N(a)` for BOTH
   actual normalized central columns `φ_s` and `φ_amp` (`ampparamv4_reaction_family`).
-/
import ThermoBlowup.Wave2_W1
import ThermoBlowup.CentralSp7
import ThermoBlowup.ProfileC1_11

open MeasureTheory Set Filter Topology Metric Real
open scoped Real ComplexConjugate InnerProductSpace ENNReal Interval

namespace ThermoBlowup.Wave2

open ThermoBlowup ThermoBlowup.CentralSp ThermoBlowup.ProfileC1

/-! ### Section 1: Theorem `weakdriftv4:pairings` -/

section WeakDriftPairings

/-- Atomic weak-row dilation pairing bound (with free `a : ℝ` for fast elaboration):
given a real weak row `(ψS, wu, wv)` satisfying the cold weighted density and global linear growth
bounds of Lemma `weakdriftv4:density` at scale `Pd`, and a central column `φ` satisfying the
variation and hot derivative bounds of Theorem `centralspacev4:variation` at scale `Ps`, proves:
1. Absolute integrability of both `gw a x * ‖ouRep wu x‖ * ‖x * u'(x)‖` and
   `gw a x * ‖ouRep wv x‖ * ‖x * v'(x)‖` on `(0, ∞)`;
2. Explicit bound `≤ B_tot / Ps` for both the sum of absolute integrals and
   `‖ψS (dilOp ha φ.1, dilOp ha φ.2)‖`. -/
theorem weakdriftv4_pairing_at {a ν μ Ps Pd Cq_s K_h N_row N_nat N_tv N_hot N_v : ℝ}
    {f f' Es Fs : ℝ → ℝ}
    (ha : 0 < a) (_ha800 : 800 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (Hs : DirectHyp a ν μ Ps innerC0 Cq_s Es Fs f f')
    (hmPd1 : 1 / 120 ≤ Pd * exp (-(a / 2)))
    (hPd_big : 160801 ≤ Pd)
    (hPd_xc_a : a * (200 * log Pd + 4) ≤ Pd)
    (hPs_xc_a : a * (200 * log Ps + 4) ≤ ν * Ps)
    (hμ0 : 0 < μ) (hμ_Ps : μ ≤ 120 * a ^ 2 / Ps)
    (hNrow : 0 ≤ N_row) (hNnat : 0 ≤ N_nat) (_hNtv : 0 ≤ N_tv)
    (_hNhot : 0 ≤ N_hot) (_hNv : 0 ≤ N_v)
    (hxc_s0 : 0 ≤ stripX Ps (-(100 * log Ps))) (hxc_s1 : stripX Ps (-(100 * log Ps)) ≤ 1)
    (hxc_d0 : 0 ≤ stripX Pd (-(100 * log Pd))) (hxc_d1 : stripX Pd (-(100 * log Pd)) ≤ 1)
    (hxh1 : 1 ≤ xof Ps innerC0 (K_h * log Ps)) (hxh2 : xof Ps innerC0 (K_h * log Ps) ≤ 3 / 2)
    -- Weak row `(ψS, wu, wv)` and Lemma `weakdriftv4:density` bounds
    (ψS : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] ℂ)
    (wu wv : ouDomain ha)
    (hrep : ∀ g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a),
      ψS g = inner ℂ (wu : Lp ℂ 2 (ouMeasure a)) g.1 + inner ℂ (wv : Lp ℂ 2 (ouMeasure a)) g.2)
    (hreal_w : ∀ x ≥ 0, (ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).im = 0 ∧
      (ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).im = 0)
    (hrow_cold : ∀ x ∈ Icc 0 (stripX Pd (-(100 * log Pd))),
      |gw a x * (ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re| ≤
        N_row * gw (a * ν⁻¹) x + N_row / Pd)
    (hrow_glob : ∀ x ≥ 0,
      |(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re| +
      |(ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re| ≤ N_row * (1 + x))
    -- Central column `φ` variation & hot bounds
    (φ : (ouDomain ha).prod (ouDomain ha))
    (hφ_nat : ∀ x ∈ Icc 0 (stripX Ps (-(100 * log Ps))),
      gw (a / ν) x * ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤ N_nat * μ)
    (hφ_tv2 : (∫ x in (0 : ℝ)..2,
      ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖) ≤ N_tv)
    (hφ_hot_u' : IntegrableOn (fun x => gw a x * (1 + x) ^ (2 : ℝ) *
        ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖)
        (Ioi (xof Ps innerC0 (K_h * log Ps))) ∧
      ∫ x in Ioi (xof Ps innerC0 (K_h * log Ps)), gw a x * (1 + x) ^ (2 : ℝ) *
        ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤ N_hot / Ps)
    (hφ_tv_v : IntegrableOn (fun x => (1 + x) ^ (1 : ℝ) * gw a x * |x| *
        ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), (1 + x) ^ (1 : ℝ) * gw a x * |x| *
        ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤ N_v / Ps) :
    let φ1 : ouDomain ha := ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1,
      (Submodule.mem_prod.mp φ.2).1⟩
    let φ2 : ouDomain ha := ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2,
      (Submodule.mem_prod.mp φ.2).2⟩
    let B_tot := N_row * (120 * a ^ 2 * N_nat + 14400 * a ^ 2 * N_tv +
      2160 * a ^ 2 * N_tv + N_hot + N_v)
    IntegrableOn (fun x => gw a x * ‖ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x‖ *
        ‖(x : ℂ) * ouRepD ha φ1 x‖) (Ioi 0) ∧
    IntegrableOn (fun x => gw a x * ‖ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x‖ *
        ‖(x : ℂ) * ouRepD ha φ2 x‖) (Ioi 0) ∧
    (∫ x in Ioi (0 : ℝ), gw a x * ‖ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x‖ *
        ‖(x : ℂ) * ouRepD ha φ1 x‖) +
      (∫ x in Ioi (0 : ℝ), gw a x * ‖ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x‖ *
        ‖(x : ℂ) * ouRepD ha φ2 x‖) ≤ B_tot / Ps ∧
    ‖ψS (dilOp ha φ1, dilOp ha φ2)‖ ≤ B_tot / Ps := by
  have hν0 : 0 < ν := by linarith only [hν1]
  have hPs_l : 160801 ≤ Ps := P_large Hs.ha Hs.hPa.1
  have hPs0 : 0 < Ps := by linarith only [hPs_l]
  have hPd0 : 0 < Pd := by linarith only [hPd_big]
  set φ1 : ouDomain ha := ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1,
    (Submodule.mem_prod.mp φ.2).1⟩
  set φ2 : ouDomain ha := ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2,
    (Submodule.mem_prod.mp φ.2).2⟩
  set x_cs := stripX Ps (-(100 * log Ps))
  set x_cd := stripX Pd (-(100 * log Pd))
  set x_cut := min x_cs x_cd
  set x_h := xof Ps innerC0 (K_h * log Ps)
  have hxcut0 : 0 ≤ x_cut := le_min hxc_s0 hxc_d0
  have hxcut1 : x_cut ≤ 1 := (min_le_left _ _).trans hxc_s1
  have hxcut_le_xh : x_cut ≤ x_h := hxcut1.trans hxh1
  -- Purely real representatives: `‖ouRep wu x‖ = |(ouRep wu x).re|` for `x ≥ 0`
  have hnorm_wu : ∀ x ≥ 0, ‖ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x‖ =
      |(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re| := fun x hx => by
    rw [Complex.norm_eq_sqrt_sq_add_sq, (hreal_w x hx).1, zero_pow two_ne_zero, add_zero,
      Real.sqrt_sq_eq_abs]
  have hnorm_wv : ∀ x ≥ 0, ‖ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x‖ =
      |(ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re| := fun x hx => by
    rw [Complex.norm_eq_sqrt_sq_add_sq, (hreal_w x hx).2, zero_pow two_ne_zero, add_zero,
      Real.sqrt_sq_eq_abs]
  -- Scale ratio `Ps / Pd ≤ 14400 * a^2` from `hmPd1` and `Hs.hm1.2`
  have hPs_Pd : Ps / Pd ≤ 14400 * a ^ 2 := by
    rw [div_le_iff₀ hPd0]
    have h1 : Ps * exp (-(a / 2)) ≤ 120 * a ^ 2 := Hs.hm1.2
    have h2 : 120 * a ^ 2 ≤ 14400 * a ^ 2 * (Pd * exp (-(a / 2))) := by
      have : 120 * a ^ 2 = 14400 * a ^ 2 * (1 / 120) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hmPd1 (by positivity)
    exact le_of_mul_le_mul_right (by linarith only [h1, h2]) (exp_pos (-(a / 2)))
  have hinv_Pd : 1 / Pd ≤ 14400 * a ^ 2 / Ps := by
    rw [div_le_div_iff₀ hPd0 hPs0, one_mul]
    exact (div_le_iff₀ hPd0).mp hPs_Pd
  -- Gaussian weight bound on `[x_cut, ∞)`: `gw a x ≤ 360 * a^2 / Ps`
  have hgw_cut : ∀ x ≥ x_cut, gw a x ≤ 360 * a ^ 2 / Ps := by
    intro x hx
    have hxc_step : ∀ {P : ℝ}, 0 < P → 160801 ≤ P → a * (200 * log P + 4) ≤ P →
        0 ≤ stripX P (-(100 * log P)) → stripX P (-(100 * log P)) ≤ 1 →
        gw a (stripX P (-(100 * log P))) ≤ 360 * a ^ 2 / Ps := by
      intro P hP0 hPbig hPxa hxs0 hxs1
      set xs := stripX P (-(100 * log P))
      have h1sub : 1 - xs ≤ (100 * log P + 2) / P := by
        simp only [xs, stripX]
        have hc0 := innerC0_bounds
        have heq : 1 - (1 + (-(100 * log P) - innerC0) / P) = (100 * log P + innerC0) / P := by ring
        rw [heq]
        exact div_le_div_of_nonneg_right (by linarith only [hc0.2]) hP0.le
      have hdiff : a * (1 - xs ^ 2) / 2 ≤ 1 := by
        have h1x : 0 ≤ 1 - xs := by linarith only [hxs1]
        have hlog0 : 0 ≤ log P := Real.log_nonneg (by linarith only [hPbig])
        have hsq : 1 - xs ^ 2 = (1 - xs) * (1 + xs) := by ring
        rw [hsq]
        have hle1 : (1 - xs) * (1 + xs) ≤ (100 * log P + 2) / P * 2 :=
          mul_le_mul h1sub (by linarith only [hxs1]) (by linarith only [hxs0]) (by positivity)
        have hle2 : a * ((1 - xs) * (1 + xs)) / 2 ≤ a * (100 * log P + 2) / P := by
          have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle1 ha.le) zero_le_two
          have heq : a * ((100 * log P + 2) / P * 2) / 2 = a * (100 * log P + 2) / P := by ring
          linarith only [h1, heq]
        have hle3 : a * (100 * log P + 2) / P ≤ 1 := by
          rw [div_le_one hP0]
          have : 0 ≤ a * log P := mul_nonneg ha.le hlog0
          linarith only [hPxa, this, ha]
        linarith only [hle2, hle3]
      have he3 : exp (1 : ℝ) ≤ 3 := le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))
      have hgw_xs : gw a xs ≤ 3 * exp (-(a / 2)) := by
        unfold gw
        have heq : -(a * xs ^ 2) / 2 = -(a / 2) + a * (1 - xs ^ 2) / 2 := by ring
        rw [heq, exp_add]
        calc exp (-(a / 2)) * exp (a * (1 - xs ^ 2) / 2)
            ≤ exp (-(a / 2)) * exp 1 := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hdiff) (exp_pos _).le
          _ ≤ exp (-(a / 2)) * 3 := mul_le_mul_of_nonneg_left he3 (exp_pos _).le
          _ = 3 * exp (-(a / 2)) := by ring
      have hgw1 : exp (-(a / 2)) ≤ 120 * a ^ 2 / Ps := by
        rw [le_div_iff₀ hPs0, mul_comm]; exact Hs.hm1.2
      calc gw a xs ≤ 3 * exp (-(a / 2)) := hgw_xs
        _ ≤ 3 * (120 * a ^ 2 / Ps) := mul_le_mul_of_nonneg_left hgw1 (by norm_num)
        _ = 360 * a ^ 2 / Ps := by ring
    have hgw_xcut : gw a x_cut ≤ 360 * a ^ 2 / Ps := by
      rcases le_total x_cs x_cd with hle | hle
      · rw [show x_cut = x_cs from min_eq_left hle]
        exact hxc_step hPs0 hPs_l (hPs_xc_a.trans (by nlinarith only [hν2, hPs0])) hxc_s0 hxc_s1
      · rw [show x_cut = x_cd from min_eq_right hle]
        exact hxc_step hPd0 hPd_big hPd_xc_a hxc_d0 hxc_d1
    exact (gw_le_gw ha.le hxcut0 hx).trans hgw_xcut
  -- Subinterval TV bound helper `∫_{Ioc u v} ‖u'‖ ≤ N_tv` for `0 ≤ u ≤ v ≤ 2`
  have htv_sub : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ 2 →
      ∫ x in Ioc u v, ‖ouRepD ha φ1 x‖ ≤ N_tv := fun {u v} hu huv hv2 => by
    have hcont : ContinuousOn (fun x => ‖ouRepD ha φ1 x‖) (Icc 0 2) :=
      (ouRep_domain ha φ1).1.norm.mono Icc_subset_Ici_self
    have hI2 : IntegrableOn (fun x => ‖ouRepD ha φ1 x‖) (Ioc 0 2) :=
      hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hle := setIntegral_mono_set hI2 (ae_of_all _ fun _ => norm_nonneg _)
      (Eventually.of_forall (fun _ hx => ⟨lt_of_le_of_lt hu hx.1, hx.2.trans hv2⟩ :
        Ioc u v ⊆ Ioc 0 2))
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hle
    exact hle.trans hφ_tv2
  -- Define fuel and temperature pairing integrands
  set Fu : ℝ → ℝ := fun x => gw a x * ‖ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x‖ *
      ‖(x : ℂ) * ouRepD ha φ1 x‖
  set Fv : ℝ → ℝ := fun x => gw a x * ‖ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x‖ *
      ‖(x : ℂ) * ouRepD ha φ2 x‖
  have hFu_cont : ContinuousOn Fu (Ici 0) :=
    ((continuous_gw a).continuousOn.mul
      (ouRep_spec ha (mem_formDomain_of_ouDomain ha wu)).1.norm).mul
      (Complex.continuous_ofReal.continuousOn.mul (ouRep_domain ha φ1).1).norm
  have hFv_cont : ContinuousOn Fv (Ici 0) :=
    ((continuous_gw a).continuousOn.mul
      (ouRep_spec ha (mem_formDomain_of_ouDomain ha wv)).1.norm).mul
      (Complex.continuous_ofReal.continuousOn.mul (ouRep_domain ha φ2).1).norm
  -- Fuel term: split `Ioi 0 = Ioc 0 x_cut ∪ Ioc x_cut x_h ∪ Ioi x_h`
  have hFu_I1 : IntegrableOn Fu (Ioc 0 x_cut) :=
    (hFu_cont.mono (t := Icc 0 x_cut) fun _ hx => hx.1).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hFu_I2 : IntegrableOn Fu (Ioc x_cut x_h) :=
    (hFu_cont.mono (t := Icc x_cut x_h) fun _ hx => hxcut0.trans hx.1).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hFu_dom3 : ∀ x ∈ Ioi x_h, ‖Fu x‖ ≤ N_row * (gw a x * (1 + x) ^ (2 : ℝ) * ‖ouRepD ha φ1 x‖) := by
    intro x hx
    have hx0 : 0 ≤ x := by linarith only [hxh1, mem_Ioi.mp hx]
    have hgw0 : 0 ≤ gw a x := (gw_pos a x).le
    have hnn : 0 ≤ Fu x := mul_nonneg (mul_nonneg hgw0 (norm_nonneg _)) (norm_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    simp only [Fu, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0, hnorm_wu x hx0]
    have hp : |(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re| ≤ N_row * (1 + x) := by
      have := hrow_glob x hx0; linarith only [this, abs_nonneg (ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re]
    have hx1 : x ≤ 1 + x := by linarith only
    have hsq : (1 + x) * x ≤ (1 + x) ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
      exact mul_le_mul_of_nonneg_left hx1 (by linarith only [hx0])
    calc gw a x * |(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re| * (x * ‖ouRepD ha φ1 x‖)
        ≤ gw a x * (N_row * (1 + x)) * (x * ‖ouRepD ha φ1 x‖) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hgw0) (mul_nonneg hx0 (norm_nonneg _))
      _ = N_row * (gw a x * ((1 + x) * x) * ‖ouRepD ha φ1 x‖) := by ring
      _ ≤ N_row * (gw a x * (1 + x) ^ (2 : ℝ) * ‖ouRepD ha φ1 x‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hgw0)
            (norm_nonneg _)) hNrow
  have hFu_I3 : IntegrableOn Fu (Ioi x_h) :=
    (hφ_hot_u'.1.const_mul N_row).mono'
      ((hFu_cont.mono (t := Ioi x_h) fun _ hx =>
        show (0 : ℝ) ≤ _ by linarith only [hxh1, mem_Ioi.mp hx]).aestronglyMeasurable
        measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hFu_dom3))
  have hu1 : Ioc 0 x_cut ∪ Ioc x_cut x_h = Ioc 0 x_h := Ioc_union_Ioc_eq_Ioc hxcut0 hxcut_le_xh
  have hu2 : Ioc 0 x_h ∪ Ioi x_h = Ioi 0 := Ioc_union_Ioi_eq_Ioi (by linarith only [hxh1])
  have hFu_I12 : IntegrableOn Fu (Ioc 0 x_h) := by rw [← hu1]; exact hFu_I1.union hFu_I2
  have hFu_int : IntegrableOn Fu (Ioi 0) := by rw [← hu2]; exact hFu_I12.union hFu_I3
  -- Bound each of the 3 fuel regions
  have hb1 : ∫ x in Ioc 0 x_cut, Fu x ≤
      N_row * (120 * a ^ 2 * N_nat + 14400 * a ^ 2 * N_tv) / Ps := by
    have hI_u' : IntegrableOn (fun x => ‖ouRepD ha φ1 x‖) (Ioc 0 x_cut) :=
      ((ouRep_domain ha φ1).1.norm.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hI_const : IntegrableOn (fun _ : ℝ => N_row * N_nat * μ) (Ioc 0 x_cut) :=
      integrableOn_const measure_Ioc_lt_top.ne
    have hmono : ∫ x in Ioc 0 x_cut, Fu x ≤
        ∫ x in Ioc 0 x_cut, (N_row * N_nat * μ + (N_row / Pd) * ‖ouRepD ha φ1 x‖) := by
      refine setIntegral_mono_on hFu_I1 (hI_const.add (hI_u'.const_mul _)) measurableSet_Ioc
        fun x hx => ?_
      have hx0 : 0 ≤ x := hx.1.le
      have hx1 : x ≤ 1 := hx.2.trans hxcut1
      have hxs : x ∈ Icc 0 x_cs := ⟨hx0, hx.2.trans (min_le_left _ _)⟩
      have hxd : x ∈ Icc 0 x_cd := ⟨hx0, hx.2.trans (min_le_right _ _)⟩
      have hrc := hrow_cold x hxd
      rw [abs_mul, abs_of_pos (gw_pos a x)] at hrc
      have hnat : gw (a * ν⁻¹) x * ‖ouRepD ha φ1 x‖ ≤ N_nat * μ := by
        have h := hφ_nat x hxs; rwa [div_eq_mul_inv] at h
      simp only [Fu, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0, hnorm_wu x hx0]
      have h1 : gw a x * |(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re| * (x * ‖ouRepD ha φ1 x‖) ≤
          (N_row * gw (a * ν⁻¹) x + N_row / Pd) * ‖ouRepD ha φ1 x‖ := by
        have hxle : x * ‖ouRepD ha φ1 x‖ ≤ ‖ouRepD ha φ1 x‖ :=
          mul_le_of_le_one_left (norm_nonneg _) hx1
        have hcoeff0 : 0 ≤ N_row * gw (a * ν⁻¹) x + N_row / Pd :=
          add_nonneg (mul_nonneg hNrow (gw_pos _ _).le) (div_nonneg hNrow hPd0.le)
        calc gw a x * |(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re| * (x * ‖ouRepD ha φ1 x‖)
            ≤ (N_row * gw (a * ν⁻¹) x + N_row / Pd) * (x * ‖ouRepD ha φ1 x‖) :=
              mul_le_mul_of_nonneg_right hrc (mul_nonneg hx0 (norm_nonneg _))
          _ ≤ (N_row * gw (a * ν⁻¹) x + N_row / Pd) * ‖ouRepD ha φ1 x‖ :=
              mul_le_mul_of_nonneg_left hxle hcoeff0
      calc gw a x * |(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re| * (x * ‖ouRepD ha φ1 x‖)
          ≤ N_row * (gw (a * ν⁻¹) x * ‖ouRepD ha φ1 x‖) + (N_row / Pd) * ‖ouRepD ha φ1 x‖ := by
            linarith only [h1]
        _ ≤ N_row * (N_nat * μ) + (N_row / Pd) * ‖ouRepD ha φ1 x‖ :=
            add_le_add (mul_le_mul_of_nonneg_left hnat hNrow) le_rfl
        _ = N_row * N_nat * μ + (N_row / Pd) * ‖ouRepD ha φ1 x‖ := by ring
    rw [integral_add hI_const (hI_u'.const_mul _), setIntegral_const,
      Real.volume_real_Ioc_of_le hxcut0, sub_zero, smul_eq_mul, integral_const_mul] at hmono
    have hterm1 : x_cut * (N_row * N_nat * μ) ≤ N_row * (120 * a ^ 2 * N_nat) / Ps := by
      have h1 : x_cut * (N_row * N_nat * μ) ≤ N_row * N_nat * μ :=
        mul_le_of_le_one_left (by positivity) hxcut1
      have h2 : N_row * N_nat * μ ≤ N_row * N_nat * (120 * a ^ 2 / Ps) :=
        mul_le_mul_of_nonneg_left hμ_Ps (by positivity)
      linarith only [h1, h2, show N_row * N_nat * (120 * a ^ 2 / Ps) =
        N_row * (120 * a ^ 2 * N_nat) / Ps by ring]
    have hterm2 : N_row / Pd * ∫ x in Ioc 0 x_cut, ‖ouRepD ha φ1 x‖ ≤
        N_row * (14400 * a ^ 2 * N_tv) / Ps := by
      have htv := htv_sub le_rfl hxcut0 (hxcut1.trans (by norm_num))
      have h1 : N_row / Pd ≤ N_row * (14400 * a ^ 2 / Ps) := by
        rw [div_eq_mul_inv, show N_row * (14400 * a ^ 2 / Ps) = N_row * (14400 * a ^ 2 / Ps) from rfl]
        exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using hinv_Pd) hNrow
      have h2 := mul_le_mul h1 htv (setIntegral_nonneg measurableSet_Ioc fun _ _ => norm_nonneg _)
        (by positivity)
      linarith only [h2, show N_row * (14400 * a ^ 2 / Ps) * N_tv =
        N_row * (14400 * a ^ 2 * N_tv) / Ps by ring]
    linarith only [hmono, hterm1, hterm2,
      show N_row * (120 * a ^ 2 * N_nat) / Ps + N_row * (14400 * a ^ 2 * N_tv) / Ps =
        N_row * (120 * a ^ 2 * N_nat + 14400 * a ^ 2 * N_tv) / Ps by ring]
  have hb2 : ∫ x in Ioc x_cut x_h, Fu x ≤ N_row * (2160 * a ^ 2 * N_tv) / Ps := by
    have hI_u' : IntegrableOn (fun x => ‖ouRepD ha φ1 x‖) (Ioc x_cut x_h) :=
      ((ouRep_domain ha φ1).1.norm.mono (t := Icc x_cut x_h) fun _ hx =>
        hxcut0.trans hx.1).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hmono : ∫ x in Ioc x_cut x_h, Fu x ≤
        ∫ x in Ioc x_cut x_h, (N_row * (2160 * a ^ 2 / Ps)) * ‖ouRepD ha φ1 x‖ := by
      refine setIntegral_mono_on hFu_I2 (hI_u'.const_mul _) measurableSet_Ioc fun x hx => ?_
      have hx0 : 0 ≤ x := hxcut0.trans hx.1.le
      have hx2 : x ≤ 2 := (hx.2.trans hxh2).trans (by norm_num)
      have hgw := hgw_cut x hx.1.le
      have hp : |(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re| ≤ 3 * N_row := by
        have h1 := hrow_glob x hx0
        have h2 : |(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re| ≤ N_row * (1 + x) := by
          linarith only [h1, abs_nonneg (ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re]
        have h3 : N_row * (1 + x) ≤ N_row * 3 := mul_le_mul_of_nonneg_left (by linarith only [hx2]) hNrow
        linarith only [h2, h3]
      simp only [Fu, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0, hnorm_wu x hx0]
      calc gw a x * |(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re| * (x * ‖ouRepD ha φ1 x‖)
          ≤ (360 * a ^ 2 / Ps) * (3 * N_row) * (2 * ‖ouRepD ha φ1 x‖) := by gcongr
        _ = (N_row * (2160 * a ^ 2 / Ps)) * ‖ouRepD ha φ1 x‖ := by ring
    rw [integral_const_mul] at hmono
    have htv := htv_sub hxcut0 hxcut_le_xh (hxh2.trans (by norm_num))
    have hmul := mul_le_mul_of_nonneg_left htv (show 0 ≤ N_row * (2160 * a ^ 2 / Ps) by positivity)
    linarith only [hmono, hmul,
      show N_row * (2160 * a ^ 2 / Ps) * N_tv = N_row * (2160 * a ^ 2 * N_tv) / Ps by ring]
  have hb3 : ∫ x in Ioi x_h, Fu x ≤ N_row * N_hot / Ps := by
    have hmono : ∫ x in Ioi x_h, Fu x ≤
        ∫ x in Ioi x_h, N_row * (gw a x * (1 + x) ^ (2 : ℝ) * ‖ouRepD ha φ1 x‖) :=
      setIntegral_mono_on hFu_I3 (hφ_hot_u'.1.const_mul N_row) measurableSet_Ioi fun x hx =>
        (Real.le_norm_self _).trans (hFu_dom3 x hx)
    rw [integral_const_mul] at hmono
    have h2 := mul_le_mul_of_nonneg_left hφ_hot_u'.2 hNrow
    linarith only [hmono, h2, show N_row * (N_hot / Ps) = N_row * N_hot / Ps by ring]
  have hFu_bd : ∫ x in Ioi (0 : ℝ), Fu x ≤
      N_row * (120 * a ^ 2 * N_nat + 14400 * a ^ 2 * N_tv + 2160 * a ^ 2 * N_tv + N_hot) / Ps := by
    rw [← hu2, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hFu_I12 hFu_I3,
      ← hu1, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hFu_I1 hFu_I2]
    have heq : N_row * (120 * a ^ 2 * N_nat + 14400 * a ^ 2 * N_tv) / Ps +
        N_row * (2160 * a ^ 2 * N_tv) / Ps + N_row * N_hot / Ps =
        N_row * (120 * a ^ 2 * N_nat + 14400 * a ^ 2 * N_tv + 2160 * a ^ 2 * N_tv + N_hot) / Ps := by
      ring
    linarith only [hb1, hb2, hb3, heq]
  -- Temperature term on `Ioi 0`
  have hFv_dom : ∀ x ∈ Ioi (0 : ℝ),
      ‖Fv x‖ ≤ N_row * ((1 + x) ^ (1 : ℝ) * gw a x * |x| * ‖ouRepD ha φ2 x‖) := by
    intro x hx
    have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
    have hnn : 0 ≤ Fv x := mul_nonneg (mul_nonneg (gw_pos a x).le (norm_nonneg _)) (norm_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    simp only [Fv, norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm_wv x hx0, Real.rpow_one]
    have hv : |(ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re| ≤ N_row * (1 + x) := by
      have := hrow_glob x hx0; linarith only [this, abs_nonneg (ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re]
    calc gw a x * |(ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re| * (|x| * ‖ouRepD ha φ2 x‖)
        ≤ gw a x * (N_row * (1 + x)) * (|x| * ‖ouRepD ha φ2 x‖) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (gw_pos a x).le)
            (mul_nonneg (abs_nonneg _) (norm_nonneg _))
      _ = N_row * ((1 + x) * gw a x * |x| * ‖ouRepD ha φ2 x‖) := by ring
  have hFv_int : IntegrableOn Fv (Ioi 0) :=
    (hφ_tv_v.1.const_mul N_row).mono'
      ((hFv_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hFv_dom))
  have hFv_bd : ∫ x in Ioi (0 : ℝ), Fv x ≤ N_row * N_v / Ps := by
    have hmono : ∫ x in Ioi (0 : ℝ), Fv x ≤
        ∫ x in Ioi (0 : ℝ), N_row * ((1 + x) ^ (1 : ℝ) * gw a x * |x| * ‖ouRepD ha φ2 x‖) :=
      setIntegral_mono_on hFv_int (hφ_tv_v.1.const_mul N_row) measurableSet_Ioi fun x hx =>
        (Real.le_norm_self _).trans (hFv_dom x hx)
    rw [integral_const_mul] at hmono
    have h2 := mul_le_mul_of_nonneg_left hφ_tv_v.2 hNrow
    linarith only [hmono, h2, show N_row * (N_v / Ps) = N_row * N_v / Ps by ring]
  have hsum_bd : (∫ x in Ioi (0 : ℝ), Fu x) + (∫ x in Ioi (0 : ℝ), Fv x) ≤
      N_row * (120 * a ^ 2 * N_nat + 14400 * a ^ 2 * N_tv +
        2160 * a ^ 2 * N_tv + N_hot + N_v) / Ps :=
    (add_le_add hFu_bd hFv_bd).trans_eq (by ring)
  -- Connect `‖ψS (dilOp ha φ1, dilOp ha φ2)‖` to `∫ Fu + ∫ Fv`
  have hψ_le_sum : ‖ψS (dilOp ha φ1, dilOp ha φ2)‖ ≤
      (∫ x in Ioi (0 : ℝ), Fu x) + (∫ x in Ioi (0 : ℝ), Fv x) := by
    rw [hrep]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [L2.inner_def]
      have hae : (fun x => inner ℂ ((wu : Lp ℂ 2 (ouMeasure a)) x) ((dilOp ha φ1 : Lp ℂ 2 (ouMeasure a)) x))
          =ᵐ[ouMeasure a]
          fun x => conj (ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x) * ((x : ℂ) * ouRepD ha φ1 x) := by
        filter_upwards [(ouRep_spec ha (mem_formDomain_of_ouDomain ha wu)).2.1, dilOp_ae ha φ1]
          with x h1 h2
        rw [h1, h2, RCLike.inner_apply']
      rw [integral_congr_ae hae, integral_ouMeasure]
      refine norm_integral_le_of_norm_le hFu_int ((ae_restrict_iff' measurableSet_Ioi).mpr
        (Eventually.of_forall fun x _ => ?_))
      simp only [Fu, Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_conj, ouW_eq_gw, abs_of_pos (gw_pos a x)]
      exact le_of_eq (by ring)
    · rw [L2.inner_def]
      have hae : (fun x => inner ℂ ((wv : Lp ℂ 2 (ouMeasure a)) x) ((dilOp ha φ2 : Lp ℂ 2 (ouMeasure a)) x))
          =ᵐ[ouMeasure a]
          fun x => conj (ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x) * ((x : ℂ) * ouRepD ha φ2 x) := by
        filter_upwards [(ouRep_spec ha (mem_formDomain_of_ouDomain ha wv)).2.1, dilOp_ae ha φ2]
          with x h1 h2
        rw [h1, h2, RCLike.inner_apply']
      rw [integral_congr_ae hae, integral_ouMeasure]
      refine norm_integral_le_of_norm_le hFv_int ((ae_restrict_iff' measurableSet_Ioi).mpr
        (Eventually.of_forall fun x _ => ?_))
      simp only [Fv, Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_conj, ouW_eq_gw, abs_of_pos (gw_pos a x)]
      exact le_of_eq (by ring)
  exact ⟨hFu_int, hFv_int, hsum_bd, hψ_le_sum.trans hsum_bd⟩

set_option maxHeartbeats 1200000 in
/-- **Theorem `weakdriftv4:pairings` for the constructed family (`ColdFamily K K'`)** (paper lines
14856–14908, equation `weakdriftv4:result`):

For every fixed `ν ∈ [1/2, 1)`, `N₀ ≥ pocketN0`, and `0 < r ≤ 1/4`, there exist `C_w ≥ 0` and `β₀`
such that for all `β ≥ β₀`, for the actual coupled profile `Pr`, true scale `Ps`, normalized weak
and amplitude eigenpairs `(lamS, φS, ψS)` and `(lamA, φA, ψA)` (with `ψS(φS) = 1`, `ψS(φA) = 0`,
`ψA(φA) = 1`, `rieszP_s g = ψS g • φS`, `rieszP_a g = ψA g • φA`, and `ψS` represented by real
`ouDomain` densities `(wu, wv)`):
1. All four pairing integrands `m |p · x u_i'|` and `m |v · x v_i'|` (`i ∈ {s, amp}`) are
   absolutely integrable on `(0, ∞)`;
2. `‖ψS (D φS)‖ + ‖ψS (D φA)‖ ≤ C_w * (a + 1)^80 / Ps` (and the same bound holds for the
   absolute integrals). -/
theorem weakdriftv4_pairings_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {ν N₀ r : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4) :
    ∃ (C_w : ℝ), 0 ≤ C_w ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile)
        (R : ℂ → ((Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
          (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))))
        (Ps lamS lamA : ℝ)
        (φS φA : (ouDomain ha).prod (ouDomain ha))
        (ψS ψA : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ)
        (wu wv : ouDomain ha),
        Pr.E = profE K K' β ν (mZero K K' β ν) ∧
        Pr.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        (∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        0 < Ps ∧
        1 / 120 ≤ Ps * exp (-((mZero K K' β ν).2.2.2.1 / 2)) ∧
        Ps * exp (-((mZero K K' β ν).2.2.2.1 / 2)) ≤ 120 * (mZero K K' β ν).2.2.2.1 ^ 2 ∧
        IsResolventOn (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
            (Pr.Rm (ν := ν) (by linarith)))
          (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
            (Pr.Rm (ν := ν) (by linarith)))) R ∧
        WeakRowData K K' ν N₀ β hν1 hν2 ha Pr lamS φS ψS wu wv ∧
        lamS < 0 ∧ |lamS| ≤ 1 ∧
        |lamA| < 2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2) ∧
        (∀ U : (ouDomain ha).prod (ouDomain ha),
          ψS (coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
            (Pr.Rm (ν := ν) (by linarith)) U) =
          (lamS : ℂ) * ψS (U : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) ∧
        coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
          (Pr.Rm (ν := ν) (by linarith)) φS = (lamS : ℂ) •
          (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ∧
        ‖(φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ = 1 ∧
        star (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = φS ∧
        coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
          (Pr.Rm (ν := ν) (by linarith)) φA = (lamA : ℂ) •
          (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ∧
        ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 0 = 1 ∧
        star (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = φA ∧
        ψS (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = 1 ∧
        ψS (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = 0 ∧
        ψA (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = 1 ∧
        (∀ g, rieszP R (pocketZ0 (mZero K K' β ν).2.2.2.1 ν)
            (1 / 4 * ‖pocketZ0 (mZero K K' β ν).2.2.2.1 ν‖) g =
          ψS g • (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) ∧
        (∀ g, ψS g = inner ℂ (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) g.1 +
          inner ℂ (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) g.2) ∧
        -- Absolute integrability of all four pairing densities on `(0, ∞)`
        IntegrableOn (fun x => gw (mZero K K' β ν).2.2.2.1 x *
            ‖ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x‖ *
            ‖(x : ℂ) * ouRepD ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x‖) (Ioi 0) ∧
        IntegrableOn (fun x => gw (mZero K K' β ν).2.2.2.1 x *
            ‖ouRep ha (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x‖ *
            ‖(x : ℂ) * ouRepD ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 x‖) (Ioi 0) ∧
        IntegrableOn (fun x => gw (mZero K K' β ν).2.2.2.1 x *
            ‖ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x‖ *
            ‖(x : ℂ) * ouRepD ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x‖) (Ioi 0) ∧
        IntegrableOn (fun x => gw (mZero K K' β ν).2.2.2.1 x *
            ‖ouRep ha (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x‖ *
            ‖(x : ℂ) * ouRepD ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 x‖) (Ioi 0) ∧
        -- Sharp weak-row dilation pairing bound `|ψ_s(D φ_s)| + |ψ_s(D φ_amp)| ≤ N(a) / Ps`
        ‖ψS (dilOp ha ⟨(φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1, (Submodule.mem_prod.mp φS.2).1⟩,
            dilOp ha ⟨(φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2, (Submodule.mem_prod.mp φS.2).2⟩)‖ +
        ‖ψS (dilOp ha ⟨(φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1, (Submodule.mem_prod.mp φA.2).1⟩,
            dilOp ha ⟨(φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2, (Submodule.mem_prod.mp φA.2).2⟩)‖ ≤
          C_w * ((mZero K K' β ν).2.2.2.1 + 1) ^ 80 / Ps := by
  have hν0 : 0 < ν := by linarith
  have h1ν : 0 < 1 - ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨K_h', C_h', C_tv2', _, C_v1', C_nat', KA', _, _, _, hCh0', hCtv20', _, hCv10', hCnat0',
    hKA0', _, _, β₁', hvar'⟩ := centralspacev4_variation_family hF hν1 hν2 hN₀ hr0 hr (R_end := 2)
      two_pos (J := 1) zero_le_one (Hexp := 1) one_pos (q := 2) (by norm_num)
  obtain ⟨β₂, hpk⟩ := pocketv4_two_family hF hν1 hν2 hN₀ (ρ := 1 / 32) (by norm_num) le_rfl
    (ε := 1 / 2) (by norm_num)
  obtain ⟨Kc, hKc, β₃, hcp⟩ := centralprojv4_family hF hν1 hν2 hN₀ (r := 1 / 4) (by norm_num) le_rfl
  set Kw : ℝ := Kc / 3 with hKw_def
  set KS : ℝ := 36000 / (1 - ν) with hKS_def
  have hKw0 : 0 ≤ Kw := by positivity
  have hKS0 : 0 ≤ KS := by positivity
  obtain ⟨C_row, hCrow0, β₄, hdens⟩ :=
    weakdriftv4_density_of_row hF (N₀ := N₀) (Mc := 100) hν1 hν2 le_rfl hKw0 hKS0
  obtain ⟨β₅, hcore⟩ := core_facts hF
  obtain ⟨A₀, hA₀⟩ := variation_scale_thresholds hν1 hν2 (C₁ := 0) (C₂ := 0) (C₃ := 0)
    le_rfl le_rfl le_rfl
  have hlim_μ : ∀ᶠ a in atTop, 10 ^ 5 * a ^ 6 * exp (-(a / 3 * (1 / ν - 1))) ≤ 120 := by
    have hδ : 0 < 1 / ν - 1 := by rw [sub_pos, one_lt_div hν0]; exact hν2
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (6 : ℝ) ((1 / ν - 1) / 3)
      (by positivity)).eventually (gt_mem_nhds (show (0 : ℝ) < 120 / 10 ^ 5 by norm_num))
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with a ha_ev _
    have heq : -(a / 3 * (1 / ν - 1)) = -((1 / ν - 1) / 3) * a := by ring
    rw [heq]
    have hp : a ^ (6 : ℕ) = a ^ (6 : ℝ) := (Real.rpow_natCast a 6).symm
    calc 10 ^ 5 * a ^ 6 * exp (-((1 / ν - 1) / 3) * a)
        = 10 ^ 5 * (a ^ (6 : ℝ) * exp (-((1 / ν - 1) / 3) * a)) := by rw [hp]; ring
      _ ≤ 10 ^ 5 * (120 / 10 ^ 5) := mul_le_mul_of_nonneg_left ha_ev.le (by positivity)
      _ = 120 := by norm_num
  obtain ⟨A₁, hA₁⟩ := eventually_atTop.mp hlim_μ
  have hlim_gap : ∀ᶠ a in atTop,
      KA' * (a + 1) ^ 21 * (10 ^ 5 * a ^ 6 * exp (-(a / 3 * (1 / ν - 1)))) <
        a ^ 4 / (2 * (1 - ν)) := by
    have hδ : 0 < 1 / ν - 1 := by rw [sub_pos, one_lt_div hν0]; exact hν2
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (27 : ℝ) ((1 / ν - 1) / 3)
      (by positivity)).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * (1 - ν) * (KA' * 2 ^ 21 * 10 ^ 5 + 1)) by positivity))
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with a ha_ev ha1
    have heq : -(a / 3 * (1 / ν - 1)) = -((1 / ν - 1) / 3) * a := by ring
    rw [heq]
    have ha1_le : a + 1 ≤ 2 * a := by linarith only [ha1]
    have hp1 : (a + 1) ^ 21 * a ^ 6 ≤ 2 ^ 21 * a ^ (27 : ℝ) := by
      rw [show (27 : ℝ) = ((27 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      calc (a + 1) ^ 21 * a ^ 6 ≤ (2 * a) ^ 21 * a ^ 6 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith only [ha1]) ha1_le 21) (by positivity)
        _ = 2 ^ 21 * a ^ 27 := by rw [mul_pow]; ring
    have hbd1 : KA' * (a + 1) ^ 21 * (10 ^ 5 * a ^ 6 * exp (-((1 / ν - 1) / 3) * a)) ≤
        (KA' * 2 ^ 21 * 10 ^ 5) * (a ^ (27 : ℝ) * exp (-((1 / ν - 1) / 3) * a)) := by
      calc KA' * (a + 1) ^ 21 * (10 ^ 5 * a ^ 6 * exp (-((1 / ν - 1) / 3) * a))
          = (KA' * 10 ^ 5) * ((a + 1) ^ 21 * a ^ 6) * exp (-((1 / ν - 1) / 3) * a) := by ring
        _ ≤ (KA' * 10 ^ 5) * (2 ^ 21 * a ^ (27 : ℝ)) * exp (-((1 / ν - 1) / 3) * a) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hp1 (by positivity)) (exp_pos _).le
        _ = (KA' * 2 ^ 21 * 10 ^ 5) * (a ^ (27 : ℝ) * exp (-((1 / ν - 1) / 3) * a)) := by ring
    have hbd2 : (KA' * 2 ^ 21 * 10 ^ 5) * (a ^ (27 : ℝ) * exp (-((1 / ν - 1) / 3) * a)) <
        1 / (2 * (1 - ν)) := by
      have hpos : 0 < 2 * (1 - ν) * (KA' * 2 ^ 21 * 10 ^ 5 + 1) := by positivity
      have hle_c : KA' * 2 ^ 21 * 10 ^ 5 < KA' * 2 ^ 21 * 10 ^ 5 + 1 := lt_add_one _
      calc (KA' * 2 ^ 21 * 10 ^ 5) * (a ^ (27 : ℝ) * exp (-((1 / ν - 1) / 3) * a))
          ≤ (KA' * 2 ^ 21 * 10 ^ 5) * (1 / (2 * (1 - ν) * (KA' * 2 ^ 21 * 10 ^ 5 + 1))) :=
            mul_le_mul_of_nonneg_left ha_ev.le (by positivity)
        _ < (KA' * 2 ^ 21 * 10 ^ 5 + 1) * (1 / (2 * (1 - ν) * (KA' * 2 ^ 21 * 10 ^ 5 + 1))) :=
            mul_lt_mul_of_pos_right hle_c (by positivity)
        _ = 1 / (2 * (1 - ν)) := by field_simp
    have ha4 : 1 ≤ a ^ 4 := one_le_pow₀ ha1
    have hbd3 : 1 / (2 * (1 - ν)) ≤ a ^ 4 / (2 * (1 - ν)) :=
      div_le_div_of_nonneg_right ha4 (by positivity)
    linarith only [hbd1, hbd2, hbd3]
  obtain ⟨A₂, hA₂⟩ := eventually_atTop.mp hlim_gap
  set C_one' : ℝ := C_row * (120 * C_nat' + 14400 * C_tv2' + 2160 * C_tv2' + 27 * C_h' + C_v1')
  have hCone0' : 0 ≤ C_one' := by positivity
  refine ⟨2 * C_one', by positivity,
    max (max (max β₁' β₂) (max β₃ β₄)) (max β₅ (exp (max (max A₀ A₁) (max A₂ 800)))),
    fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβ₁, hβ₂⟩, hβ₃, hβ₄⟩, hβ₅, hβe⟩ := hβ
  have hβ0 : 0 < β := lt_of_lt_of_le (exp_pos _) hβe
  obtain ⟨ha, Pr, R, Ps, lamS, lamA, φS, φA, ψA, hPE, hPμ, hPF, hPEc, hPFc, ha800, hPs0, hDir,
    HR, hlamS0, hlamS1, hlamS_as, hφS_eig, hφS_norm, hφS_star, hlamA_KA, hlamA_lt, hφA_eig, hφA0,
    hφA_star, hψA1, _, hxh1, hxh2, hS_tv2, _, hA_tv2, _, hS_tvv, hA_tvv, hS_nat, hA_nat,
    hS_hotu', hA_hotu'⟩ := hvar' β hβ₁
  obtain ⟨ha_pk, P_pk, R_pk, Ps_pk, lamS_pk, lamA_pk, hPpkE, hPpkμ, hPpkF, _, _, HR_pk, _,
    _, _, hSs_pk, hranks_pk, hdS_pk, _, _, _, _, _, _, honlyA_pk, hne_pk, _, _, honly2_pk⟩ :=
    hpk β hβ₂
  obtain ⟨ha_cp, P_cp, _, _, R_cp, _, _, hPcpE, hPcpμ, hPcpF, _, _, HR_cp, _, _, _, _, hPis_cp, _⟩ :=
    hcp β hβ₃
  obtain ⟨Pd, hPd0, hDirM, _, hdens_row⟩ := hdens β hβ₄
  obtain ⟨-, hla, -, -, -, -, hμpos, -, -⟩ := hcore β hβ₅ ν hνI
  have ha_need : max (max A₀ A₁) (max A₂ 800) ≤ (mZero K K' β ν).2.2.2.1 :=
    ((Real.le_log_iff_exp_le hβ0).mpr hβe).trans hla
  have hA0_a : A₀ ≤ (mZero K K' β ν).2.2.2.1 := (le_trans (le_max_left _ _) (le_max_left _ _)).trans ha_need
  have hA1_a : A₁ ≤ (mZero K K' β ν).2.2.2.1 := (le_trans (le_max_right _ _) (le_max_left _ _)).trans ha_need
  have hA2_a : A₂ ≤ (mZero K K' β ν).2.2.2.1 := (le_trans (le_max_left _ _) (le_max_right _ _)).trans ha_need
  have ha1 : 1 ≤ (mZero K K' β ν).2.2.2.1 + 1 := by linarith only [ha800]
  have hμ0 : 0 < Pr.μ := by rw [hPμ]; exact hμpos
  -- Align `P_pk` and `P_cp` with `Pr` (identical `E, F, μ`, hence identical `coupledLin`)
  have hL_pk := coupledLin_profile_congr ha hν1 hν2.le hν0 (P₁ := P_pk) (P₂ := Pr)
    (by rw [hPpkE, hPE]) (funext fun x => by rw [hPpkF x, hPF x]) (by rw [hPpkμ, hPμ])
  have hL_cp := coupledLin_profile_congr ha hν1 hν2.le hν0 (P₁ := P_cp) (P₂ := Pr)
    (by rw [hPcpE, hPE]) (funext fun x => by rw [hPcpF x, hPF x]) (by rw [hPcpμ, hPμ])
  rw [hL_pk] at HR_pk hSs_pk
  rw [hL_cp] at HR_cp
  have hop_pk : ∀ U : (ouDomain ha).prod (ouDomain ha),
      coupledOp ha hν1 hν2.le P_pk.Vm P_pk.Bm (P_pk.Cm (ν := ν) (by linarith))
        (P_pk.Rm (ν := ν) (by linarith)) U =
      coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
        (Pr.Rm (ν := ν) (by linarith)) U := fun U =>
    coupledOp_eq_of_eq_EFmu ha hν1 hν2.le (hPpkE.trans hPE.symm)
      (fun x => (hPpkF x).trans (hPF x).symm) (hPpkμ.trans hPμ.symm) U
  -- Prove `Pr.μ * Ps ≤ 120 * a^2` and `lamA = lamA_pk`, `lamS = lamS_pk`
  have hPs_l : 160801 ≤ Ps := P_large hDir.ha hDir.hPa.1
  have hPs_1_sub_inv : Ps ^ (1 - 1 / ν) ≤ exp (-((mZero K K' β ν).2.2.2.1 / 3 * (1 / ν - 1))) := by
    have hδ : 0 < 1 / ν - 1 := by rw [sub_pos, one_lt_div hν0]; exact hν2
    have h1 : Ps ^ (-(1 / ν - 1)) ≤ (exp ((mZero K K' β ν).2.2.2.1 / 3)) ^ (-(1 / ν - 1)) := by
      rw [rpow_neg hPs0.le, rpow_neg (exp_pos _).le]
      exact inv_anti₀ (rpow_pos_of_pos (exp_pos _) _)
        (rpow_le_rpow (exp_pos _).le hDir.hPa.1 hδ.le)
    rw [show (1 : ℝ) - 1 / ν = -(1 / ν - 1) by ring]
    refine h1.trans_eq ?_
    rw [← Real.exp_mul]; congr 1; ring
  have hμ_Ps_prod : Pr.μ * Ps ≤ 10 ^ 5 * (mZero K K' β ν).2.2.2.1 ^ 6 *
      exp (-((mZero K K' β ν).2.2.2.1 / 3 * (1 / ν - 1))) := by
    have h1 : Pr.μ * Ps ≤ (10 ^ 5 * (mZero K K' β ν).2.2.2.1 ^ 6 * Ps ^ (-(1 / ν))) * Ps :=
      mul_le_mul_of_nonneg_right hDir.hμ.2 hPs0.le
    have h2 : Ps ^ (-(1 / ν)) * Ps = Ps ^ (1 - 1 / ν) := by
      rw [← rpow_add_one hPs0.ne']; congr 1; ring
    calc Pr.μ * Ps ≤ 10 ^ 5 * (mZero K K' β ν).2.2.2.1 ^ 6 * (Ps ^ (-(1 / ν)) * Ps) := by
          linarith only [h1]
      _ = 10 ^ 5 * (mZero K K' β ν).2.2.2.1 ^ 6 * Ps ^ (1 - 1 / ν) := by rw [h2]
      _ ≤ 10 ^ 5 * (mZero K K' β ν).2.2.2.1 ^ 6 *
            exp (-((mZero K K' β ν).2.2.2.1 / 3 * (1 / ν - 1))) :=
          mul_le_mul_of_nonneg_left hPs_1_sub_inv (by positivity)
  have hμ_Ps : Pr.μ ≤ 120 * (mZero K K' β ν).2.2.2.1 ^ 2 / Ps := by
    rw [le_div_iff₀ hPs0]
    have h1 := hA1_a; have hA1_bd := hA₁ _ h1
    have h2 : (120 : ℝ) ≤ 120 * (mZero K K' β ν).2.2.2.1 ^ 2 := by
      have : (1 : ℝ) ≤ (mZero K K' β ν).2.2.2.1 ^ 2 := one_le_pow₀ (by linarith only [ha800])
      linarith only [this]
    linarith only [hμ_Ps_prod, hA1_bd, h2]
  -- `φA ≠ 0` (since `ouRep φA.1 0 = 1`) and `φS ≠ 0` (since `‖φS‖ = 1`)
  have hφS_ne : (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hφS_norm; norm_num at hφS_norm
  have hφA_ne : (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 := by
    intro h0
    have h1 : (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 = 0 := by rw [h0]; rfl
    rw [h1, ouRep_zero ha le_rfl] at hφA0; norm_num at hφA0
  -- Identify `lamA = lamA_pk` and `lamS = lamS_pk` via `honlyA_pk` and `honly2_pk`
  have hlamA_eq : lamA = lamA_pk := by
    have h := honlyA_pk φA (lamA : ℂ) hφA_ne (by rw [hop_pk]; exact hφA_eig)
      (by rwa [Complex.norm_real, Real.norm_eq_abs])
    exact_mod_cast h
  have hlamS_ne_lamA : lamS ≠ lamA := by
    intro heq
    have hlo : (mZero K K' β ν).2.2.2.1 ^ 4 / (2 * (1 - ν) * Ps) ≤ |lamS| := by
      have h1 := (abs_le.mp hlamS_as).2
      have hpos : 0 < (1 - ν) * Ps := mul_pos h1ν hPs0
      have ha4 : 0 < (mZero K K' β ν).2.2.2.1 ^ 4 := pow_pos ha 4
      rw [abs_of_neg hlamS0, div_le_iff₀ (by positivity)]
      have h2 : lamS * ((1 - ν) * Ps / (mZero K K' β ν).2.2.2.1 ^ 4) ≤ -(1 / 2) := by linarith only [h1]
      have h3 := mul_le_mul_of_nonneg_right h2 ha4.le
      have he1 : lamS * ((1 - ν) * Ps / (mZero K K' β ν).2.2.2.1 ^ 4) *
          (mZero K K' β ν).2.2.2.1 ^ 4 = lamS * ((1 - ν) * Ps) := by field_simp
      rw [he1] at h3
      linarith only [h3]
    have hhi : |lamA| < (mZero K K' β ν).2.2.2.1 ^ 4 / (2 * (1 - ν) * Ps) := by
      have h1 : |lamA| * Ps ≤ KA' * ((mZero K K' β ν).2.2.2.1 + 1) ^ 21 * (Pr.μ * Ps) := by
        calc |lamA| * Ps ≤ (KA' * ((mZero K K' β ν).2.2.2.1 + 1) ^ 21 * Pr.μ) * Ps :=
              mul_le_mul_of_nonneg_right hlamA_KA hPs0.le
          _ = KA' * ((mZero K K' β ν).2.2.2.1 + 1) ^ 21 * (Pr.μ * Ps) := by ring
      have h2 : KA' * ((mZero K K' β ν).2.2.2.1 + 1) ^ 21 * (Pr.μ * Ps) <
          (mZero K K' β ν).2.2.2.1 ^ 4 / (2 * (1 - ν)) :=
        (mul_le_mul_of_nonneg_left hμ_Ps_prod (by positivity)).trans_lt (hA₂ _ hA2_a)
      rw [lt_div_iff₀ (by positivity)]
      have h3 : (mZero K K' β ν).2.2.2.1 ^ 4 / (2 * (1 - ν)) * (2 * (1 - ν)) =
          (mZero K K' β ν).2.2.2.1 ^ 4 := by field_simp
      have h4 := mul_lt_mul_of_pos_right (h1.trans_lt h2) (show 0 < 2 * (1 - ν) by positivity)
      rw [h3] at h4
      linarith only [h4]
    rw [heq] at hlo; linarith only [hlo, hhi]
  have hlamS_eq : lamS = lamS_pk := by
    have hlt : ‖(lamS : ℂ)‖ < 1 / 32 * (mZero K K' β ν).2.2.2.1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; linarith only [hlamS1, ha800]
    rcases honly2_pk φS (lamS : ℂ) hφS_ne (by rw [hop_pk]; exact hφS_eig) hlt with h1 | h2
    · exact_mod_cast h1
    · exfalso; apply hlamS_ne_lamA; rw [hlamA_eq]; exact_mod_cast h2
  -- Build the aligned weak dual eigenrow `ψS` on the EXACT `φS` via `rank_one_dual`
  obtain ⟨R₀, H₀, hR₀d, -, -⟩ := coupled_resolvent ha hν1 hν2.le Pr.Vm Pr.Bm
    (Pr.Cm (ν := ν) (by linarith)) (Pr.Rm (ν := ν) (by linarith))
  set z₀ := pocketZ0 (mZero K K' β ν).2.2.2.1 ν
  set rs := 1 / 4 * ‖z₀‖
  have hrs0 : 0 ≤ rs := by positivity
  have hRc : ContinuousOn R₀ (sphere z₀ rs) := hR₀d.continuousOn.mono hSs_pk
  have hPi_R : rieszP R z₀ rs = rieszP R₀ z₀ rs := rieszP_congr_res HR H₀ hrs0 hSs_pk
  have hPi_pk : rieszP R_pk z₀ rs = rieszP R₀ z₀ rs := rieszP_congr_res HR_pk H₀ hrs0 hSs_pk
  have hPi_cp : rieszP R_cp z₀ rs = rieszP R₀ z₀ rs := rieszP_congr_res HR_cp H₀ hrs0 hSs_pk
  have hrank₀ : Module.finrank ℂ (LinearMap.range (rieszP R₀ z₀ rs :
      (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →ₗ[ℂ]
      (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)))) = 1 := by
    rw [← hPi_pk]; exact hranks_pk
  have hdS : dist (lamS : ℂ) z₀ < rs := by rw [hlamS_eq]; exact hdS_pk
  have hφS_fix : rieszP R₀ z₀ rs (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = φS :=
    rieszP_eigen_in H₀ hrs0 hSs_pk hRc φS hφS_eig hdS
  obtain ⟨ψS, hψS1, hPiS, hψS_n⟩ := rank_one_dual (rieszP R₀ z₀ rs) hrank₀ hφS_ne hφS_fix
  have hψS_norm : ‖ψS‖ ≤ Kw * ((mZero K K' β ν).2.2.2.1 + 1) ^ 18 := by
    rw [hφS_norm, div_one] at hψS_n
    refine hψS_n.trans ?_
    rw [← hPi_cp]
    exact hPis_cp.trans_eq (by rw [hKw_def]; ring)
  have hψS_eig := row_eigen_of_rank_one (T := coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm
    (Pr.Cm (ν := ν) (by linarith)) (Pr.Rm (ν := ν) (by linarith))) H₀ hrs0 hSs_pk hRc φS ψS
    hφS_eig hφS_ne hPiS
  have hψS_real := coupled_row_real ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
    (Pr.Rm (ν := ν) (by linarith)) H₀ hrs0 hSs_pk hRc φS ψS hφS_eig hφS_ne hφS_star hdS hPiS hψS1
  have hψS_φA : ψS (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = 0 := by
    have h1 : ψS (coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
        (Pr.Rm (ν := ν) (by linarith)) φA) =
        (lamS : ℂ) * ψS (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) := hψS_eig φA
    rw [hφA_eig, map_smul, smul_eq_mul] at h1
    have h2 : ((lamA : ℂ) - (lamS : ℂ)) * ψS (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = 0 := by linear_combination h1
    have hne : (lamA : ℂ) - (lamS : ℂ) ≠ 0 := by
      intro h; apply hlamS_ne_lamA; exact_mod_cast (sub_eq_zero.mp h).symm
    exact (mul_eq_zero.mp h2).resolve_left hne
  -- Classical densities `(wu, wv)` and `WeakRowData` for `(Pr, lamS, φS, ψS, wu, wv)`
  have hVc : Continuous Pr.Vm.f := continuous_const.sub hPEc
  have hBc : Continuous Pr.Bm.f := hPFc.neg
  have hCc : Continuous (Pr.Cm (ν := ν) (by linarith)).f := continuous_const.mul hPEc
  have hRrc : Continuous (Pr.Rm (ν := ν) (by linarith)).f := continuous_const.mul hPFc
  obtain ⟨wu, wv, hrep_ψS, hDu0, hDv0, hWuc, hWvc, hDuc, hDvc, hode⟩ :=
    adjoint_row_classical ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
      (Pr.Rm (ν := ν) (by linarith)) hVc hBc hCc hRrc ψS (lamS : ℂ) hψS_eig
  obtain ⟨hwu, hwv⟩ := row_density_real ψS hrep_ψS hψS_real
  have hWRD : WeakRowData K K' ν N₀ β hν1 hν2 ha Pr lamS φS ψS wu wv :=
    ⟨hPE, hPμ, hPF, hφS_eig, hφS_norm, hφS_star, hψS1, hψS_eig, hψS_real, hPEc, hPFc,
      by linarith only [hlamS1, ha800], hrep_ψS, hwu, hwv, hDu0, hDv0, hWuc, hWvc, hDuc, hDvc,
      fun x hx => by
        obtain ⟨h1, h2, h3, h4⟩ := hode x hx
        refine ⟨h1, h2, ?_, ?_⟩
        · rw [Complex.conj_ofReal] at h3; exact h3
        · rw [Complex.conj_ofReal] at h4; exact h4⟩
  -- Apply `Wave2_W1.weakdriftv4_density_of_row` to `hWRD`!
  have hPd_Ps_ratio : Pd / Ps ≤ 14400 * (mZero K K' β ν).2.2.2.1 ^ 2 := by
    rw [div_le_iff₀ hPs0]
    have h1 := hDirM.hm1.2
    have h2 : 120 * (mZero K K' β ν).2.2.2.1 ^ 2 ≤
        14400 * (mZero K K' β ν).2.2.2.1 ^ 2 * (Ps * exp (-((mZero K K' β ν).2.2.2.1 / 2))) := by
      have : 120 * (mZero K K' β ν).2.2.2.1 ^ 2 =
          14400 * (mZero K K' β ν).2.2.2.1 ^ 2 * (1 / 120) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hDir.hm1.1 (by positivity)
    exact le_of_mul_le_mul_right (by linarith only [h1, h2]) (exp_pos _)
  have hlamS_Pd : |lamS| ≤ KS * ((mZero K K' β ν).2.2.2.1 + 1) ^ 6 / Pd := by
    have hhi : |lamS| ≤ 2 * (mZero K K' β ν).2.2.2.1 ^ 4 / ((1 - ν) * Ps) := by
      have h1 := (abs_le.mp hlamS_as).1
      have ha4 : 0 < (mZero K K' β ν).2.2.2.1 ^ 4 := pow_pos ha 4
      rw [abs_of_neg hlamS0, le_div_iff₀ (by positivity)]
      have h2 : -(3 / 2) ≤ lamS * ((1 - ν) * Ps / (mZero K K' β ν).2.2.2.1 ^ 4) := by linarith only [h1]
      have h3 := mul_le_mul_of_nonneg_right h2 ha4.le
      have he1 : lamS * ((1 - ν) * Ps / (mZero K K' β ν).2.2.2.1 ^ 4) *
          (mZero K K' β ν).2.2.2.1 ^ 4 = lamS * ((1 - ν) * Ps) := by field_simp
      rw [he1] at h3
      linarith only [h3, ha4]
    rw [le_div_iff₀ hPd0]
    calc |lamS| * Pd ≤ (2 * (mZero K K' β ν).2.2.2.1 ^ 4 / ((1 - ν) * Ps)) * Pd :=
          mul_le_mul_of_nonneg_right hhi hPd0.le
      _ = 2 * (mZero K K' β ν).2.2.2.1 ^ 4 / (1 - ν) * (Pd / Ps) := by
          field_simp [hPs0.ne', h1ν.ne']
      _ ≤ 2 * (mZero K K' β ν).2.2.2.1 ^ 4 / (1 - ν) * (14400 * (mZero K K' β ν).2.2.2.1 ^ 2) :=
          mul_le_mul_of_nonneg_left hPd_Ps_ratio (by positivity)
      _ = 28800 / (1 - ν) * (mZero K K' β ν).2.2.2.1 ^ 6 := by ring
      _ ≤ KS * ((mZero K K' β ν).2.2.2.1 + 1) ^ 6 := by
          rw [hKS_def]
          have h1 : (28800 : ℝ) / (1 - ν) ≤ 36000 / (1 - ν) :=
            div_le_div_of_nonneg_right (by norm_num) h1ν.le
          have h2 : (mZero K K' β ν).2.2.2.1 ^ 6 ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ 6 :=
            pow_le_pow_left₀ ha.le (le_add_of_nonneg_right zero_le_one) 6
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
  obtain ⟨hreal_w, hrow_cold, hrow_glob⟩ := hdens_row ha Pr lamS φS ψS wu wv hWRD hψS_norm hlamS_Pd
  -- Scale hypotheses for `Ps` and `Pd`
  obtain ⟨hPs_xc_a, _, _, _, _⟩ := hA₀ (mZero K K' β ν).2.2.2.1 hA0_a Ps hDir.hPa.1 hDir.hPa.2
  obtain ⟨hPd_xc_a', _, _, _, _⟩ := hA₀ (mZero K K' β ν).2.2.2.1 hA0_a Pd hDirM.hPa.1 hDirM.hPa.2
  have hPd_big : 160801 ≤ Pd := P_large hDirM.ha hDirM.hPa.1
  have hPd_xc_a : (mZero K K' β ν).2.2.2.1 * (200 * log Pd + 4) ≤ Pd :=
    hPd_xc_a'.trans (by nlinarith only [hν2, hPd_big])
  have hxc_d : 0 ≤ stripX Pd (-(100 * log Pd)) ∧ stripX Pd (-(100 * log Pd)) ≤ 1 := by
    have hc0 := innerC0_bounds
    have hlog1 : (1 : ℝ) ≤ log Pd := by
      rw [Real.le_log_iff_exp_le hPd0]
      exact (Real.exp_one_lt_d9.trans (by norm_num)).le.trans hPd_big
    have hcut := log_cut_small hPd_big
    refine ⟨?_, ?_⟩
    · simp only [stripX]
      have h1 : -Pd ≤ -(100 * log Pd) - innerC0 := by linarith only [hcut, hc0.2, hPd0]
      have h2 : -1 ≤ (-(100 * log Pd) - innerC0) / Pd := by
        rw [le_div_iff₀ hPd0]; linarith only [h1]
      linarith only [h2]
    · simp only [stripX]
      have h1 : (-(100 * log Pd) - innerC0) / Pd ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith only [hlog1, hc0.1]) hPd0.le
      linarith only [h1]
  have h3cube : (3 : ℝ) ^ ((2 : ℝ) + 1) = 27 := by
    rw [show (2 : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]; norm_num
  have hPinv1 : Ps ^ (-(1 : ℝ)) = 1 / Ps := by rw [rpow_neg_one, one_div]
  have hS_hot' : IntegrableOn (fun x => gw (mZero K K' β ν).2.2.2.1 x * (1 + x) ^ (2 : ℝ) *
        ‖ouRepD ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x‖)
      (Ioi (xof Ps innerC0 (K_h' * log Ps))) ∧
    ∫ x in Ioi (xof Ps innerC0 (K_h' * log Ps)), gw (mZero K K' β ν).2.2.2.1 x * (1 + x) ^ (2 : ℝ) *
        ‖ouRepD ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x‖ ≤
      27 * C_h' * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 / Ps := by
    refine ⟨hS_hotu'.1, ?_⟩
    have h := hS_hotu'.2
    rw [h3cube, hPinv1, mul_one_div] at h; exact h
  have hA_hot' : IntegrableOn (fun x => gw (mZero K K' β ν).2.2.2.1 x * (1 + x) ^ (2 : ℝ) *
        ‖ouRepD ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x‖)
      (Ioi (xof Ps innerC0 (K_h' * log Ps))) ∧
    ∫ x in Ioi (xof Ps innerC0 (K_h' * log Ps)), gw (mZero K K' β ν).2.2.2.1 x * (1 + x) ^ (2 : ℝ) *
        ‖ouRepD ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x‖ ≤
      27 * C_h' * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 / Ps := by
    refine ⟨hA_hotu'.1, ?_⟩
    have h := hA_hotu'.2
    rw [h3cube, hPinv1, mul_one_div] at h; exact h
  -- Apply atomic `weakdriftv4_pairing_at` to BOTH `φS` and `φA`!
  have hS_pair := weakdriftv4_pairing_at
    (N_row := C_row * ((mZero K K' β ν).2.2.2.1 + 1) ^ 42)
    (N_nat := C_nat' * ((mZero K K' β ν).2.2.2.1 + 1) ^ 35)
    (N_tv := C_tv2' * ((mZero K K' β ν).2.2.2.1 + 1) ^ 28)
    (N_hot := 27 * C_h' * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22)
    (N_v := C_v1' * ((mZero K K' β ν).2.2.2.1 + 1) ^ 29)
    ha ha800 hν1 hν2 hDir hDirM.hm1.1 hPd_big hPd_xc_a hPs_xc_a hμ0 hμ_Ps
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (xi_minus_facts hDir).1 (xi_minus_le_one hDir).1 hxc_d.1 hxc_d.2 hxh1 hxh2
    ψS wu wv hrep_ψS hreal_w (fun x hx => (hrow_cold x hx).1) hrow_glob
    φS hS_nat hS_tv2 hS_hot' hS_tvv
  have hA_pair := weakdriftv4_pairing_at
    (N_row := C_row * ((mZero K K' β ν).2.2.2.1 + 1) ^ 42)
    (N_nat := C_nat' * ((mZero K K' β ν).2.2.2.1 + 1) ^ 35)
    (N_tv := C_tv2' * ((mZero K K' β ν).2.2.2.1 + 1) ^ 28)
    (N_hot := 27 * C_h' * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22)
    (N_v := C_v1' * ((mZero K K' β ν).2.2.2.1 + 1) ^ 29)
    ha ha800 hν1 hν2 hDir hDirM.hm1.1 hPd_big hPd_xc_a hPs_xc_a hμ0 hμ_Ps
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (xi_minus_facts hDir).1 (xi_minus_le_one hDir).1 hxc_d.1 hxc_d.2 hxh1 hxh2
    ψS wu wv hrep_ψS hreal_w (fun x hx => (hrow_cold x hx).1) hrow_glob
    φA hA_nat hA_tv2 hA_hot' hA_tvv
  -- Collapse polynomial factor to `C_one' * (a + 1)^80` (`42 + 2 + 35 = 79 ≤ 80`)
  have hB_le :
      C_row * ((mZero K K' β ν).2.2.2.1 + 1) ^ 42 *
        (120 * (mZero K K' β ν).2.2.2.1 ^ 2 * (C_nat' * ((mZero K K' β ν).2.2.2.1 + 1) ^ 35) +
         14400 * (mZero K K' β ν).2.2.2.1 ^ 2 * (C_tv2' * ((mZero K K' β ν).2.2.2.1 + 1) ^ 28) +
         2160 * (mZero K K' β ν).2.2.2.1 ^ 2 * (C_tv2' * ((mZero K K' β ν).2.2.2.1 + 1) ^ 28) +
         27 * C_h' * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 +
         C_v1' * ((mZero K K' β ν).2.2.2.1 + 1) ^ 29) ≤
      C_one' * ((mZero K K' β ν).2.2.2.1 + 1) ^ 80 := by
    set T := (mZero K K' β ν).2.2.2.1 + 1
    have ha2 : (mZero K K' β ν).2.2.2.1 ^ 2 ≤ T ^ 2 :=
      pow_le_pow_left₀ ha.le (le_add_of_nonneg_right zero_le_one) 2
    have hp := fun (k : ℕ) (hk : k ≤ 80) => pow_le_pow_right₀ ha1 hk
    have t1 : (mZero K K' β ν).2.2.2.1 ^ 2 * T ^ 35 ≤ T ^ 38 := by
      calc (mZero K K' β ν).2.2.2.1 ^ 2 * T ^ 35 ≤ T ^ 2 * T ^ 35 :=
            mul_le_mul_of_nonneg_right ha2 (by positivity)
        _ = T ^ 37 := by rw [← pow_add]
        _ ≤ T ^ 38 := pow_le_pow_right₀ ha1 (by norm_num)
    have t2 : (mZero K K' β ν).2.2.2.1 ^ 2 * T ^ 28 ≤ T ^ 38 := by
      calc (mZero K K' β ν).2.2.2.1 ^ 2 * T ^ 28 ≤ T ^ 2 * T ^ 28 :=
            mul_le_mul_of_nonneg_right ha2 (by positivity)
        _ = T ^ 30 := by rw [← pow_add]
        _ ≤ T ^ 38 := pow_le_pow_right₀ ha1 (by norm_num)
    have t3 : T ^ 22 ≤ T ^ 38 := pow_le_pow_right₀ ha1 (by norm_num)
    have t4 : T ^ 29 ≤ T ^ 38 := pow_le_pow_right₀ ha1 (by norm_num)
    have hsum : 120 * (mZero K K' β ν).2.2.2.1 ^ 2 * (C_nat' * T ^ 35) +
        14400 * (mZero K K' β ν).2.2.2.1 ^ 2 * (C_tv2' * T ^ 28) +
        2160 * (mZero K K' β ν).2.2.2.1 ^ 2 * (C_tv2' * T ^ 28) +
        27 * C_h' * T ^ 22 + C_v1' * T ^ 29 ≤
        (120 * C_nat' + 14400 * C_tv2' + 2160 * C_tv2' + 27 * C_h' + C_v1') * T ^ 38 := by
      have c1 : 120 * (mZero K K' β ν).2.2.2.1 ^ 2 * (C_nat' * T ^ 35) ≤ 120 * C_nat' * T ^ 38 := by
        rw [show 120 * (mZero K K' β ν).2.2.2.1 ^ 2 * (C_nat' * T ^ 35) =
          120 * C_nat' * ((mZero K K' β ν).2.2.2.1 ^ 2 * T ^ 35) by ring]
        exact mul_le_mul_of_nonneg_left t1 (by positivity)
      have c2 : 14400 * (mZero K K' β ν).2.2.2.1 ^ 2 * (C_tv2' * T ^ 28) ≤ 14400 * C_tv2' * T ^ 38 := by
        rw [show 14400 * (mZero K K' β ν).2.2.2.1 ^ 2 * (C_tv2' * T ^ 28) =
          14400 * C_tv2' * ((mZero K K' β ν).2.2.2.1 ^ 2 * T ^ 28) by ring]
        exact mul_le_mul_of_nonneg_left t2 (by positivity)
      have c3 : 2160 * (mZero K K' β ν).2.2.2.1 ^ 2 * (C_tv2' * T ^ 28) ≤ 2160 * C_tv2' * T ^ 38 := by
        rw [show 2160 * (mZero K K' β ν).2.2.2.1 ^ 2 * (C_tv2' * T ^ 28) =
          2160 * C_tv2' * ((mZero K K' β ν).2.2.2.1 ^ 2 * T ^ 28) by ring]
        exact mul_le_mul_of_nonneg_left t2 (by positivity)
      have c4 : 27 * C_h' * T ^ 22 ≤ 27 * C_h' * T ^ 38 := mul_le_mul_of_nonneg_left t3 (by positivity)
      have c5 : C_v1' * T ^ 29 ≤ C_v1' * T ^ 38 := mul_le_mul_of_nonneg_left t4 (by positivity)
      linarith only [c1, c2, c3, c4, c5]
    calc C_row * T ^ 42 * _ ≤ C_row * T ^ 42 *
          ((120 * C_nat' + 14400 * C_tv2' + 2160 * C_tv2' + 27 * C_h' + C_v1') * T ^ 38) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = C_one' * (T ^ 42 * T ^ 38) := by simp only [C_one']; ring
      _ = C_one' * T ^ 80 := by rw [← pow_add]
  refine ⟨ha, Pr, R, Ps, lamS, lamA, φS, φA, ψS, ψA, wu, wv,
    hPE, hPμ, hPF, hPs0, hDir.hm1.1, hDir.hm1.2, HR, hWRD, hlamS0, hlamS1, hlamA_lt, hψS_eig,
    hφS_eig, hφS_norm, hφS_star, hφA_eig, hφA0, hφA_star,
    hψS1, hψS_φA, hψA1, fun g => by rw [hPi_R]; exact hPiS g, hrep_ψS,
    hS_pair.1, hS_pair.2.1, hA_pair.1, hA_pair.2.1, ?_⟩
  have h1 := hS_pair.2.2.2.trans (div_le_div_of_nonneg_right hB_le hPs0.le)
  have h2 := hA_pair.2.2.2.trans (div_le_div_of_nonneg_right hB_le hPs0.le)
  linarith only [h1, h2,
    show C_one' * ((mZero K K' β ν).2.2.2.1 + 1) ^ 80 / Ps +
      C_one' * ((mZero K K' β ν).2.2.2.1 + 1) ^ 80 / Ps =
      2 * C_one' * ((mZero K K' β ν).2.2.2.1 + 1) ^ 80 / Ps by ring]

end WeakDriftPairings

/-! ### Section 2: Lemma `ampparamv4:reaction` -/

section AmpParamReaction

/-- Physical reaction-derivative factor (paper equation `ampparamv4:reactionfactor`, line 14924):
`ℬ_β(u, v)(x) = √(E(β, x)) * { ẇ(β, x) * u(x) + f(β, x) * (ṙ(β, x) / r(β, x)) * v(x) }`,
where a dot denotes `β ∂_β` at fixed physical `x`. -/
noncomputable def reactionDerivFactor (K K' : ℝ → ℝ → ℝ) (ν β : ℝ) (u v : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((Real.sqrt (refE K K' ν β x) : ℝ) : ℂ) *
    (((β * deriv (fun t => refW K K' ν t x) β : ℝ) : ℂ) * u x +
      ((refF K K' ν β x *
        (β * deriv (fun t => refR K K' ν t x) β / refR K K' ν β x) : ℝ) : ℂ) * v x)

/-- Exact algebraic equivalence in `ampparamv4:reactionfactor` (paper lines 14924–14929):
since `r = ν⁻¹ E f = ν⁻¹ e^w f > 0` and both `f, w` are `C¹` in `β` at every `x ≥ 0`,
`ℬ_β(u, v)(x) = √E { ẇ (u + f v) + ḟ v }`. -/
theorem reactionDerivFactor_eq_expanded {K K' : ℝ → ℝ → ℝ} {ν β x : ℝ}
    (hν0 : 0 < ν) (hfpos : 0 < refF K K' ν β x)
    (hfd : DifferentiableAt ℝ (fun t => refF K K' ν t x) β)
    (hwd : DifferentiableAt ℝ (fun t => refW K K' ν t x) β) (u v : ℝ → ℂ) :
    reactionDerivFactor K K' ν β u v x =
      ((Real.sqrt (refE K K' ν β x) : ℝ) : ℂ) *
        (((β * deriv (fun t => refW K K' ν t x) β : ℝ) : ℂ) *
            (u x + ((refF K K' ν β x : ℝ) : ℂ) * v x) +
          ((β * deriv (fun t => refF K K' ν t x) β : ℝ) : ℂ) * v x) := by
  have hEpos : 0 < refE K K' ν β x := exp_pos _
  have hrpos : 0 < refR K K' ν β x := by
    unfold refR; exact mul_pos (mul_pos (one_div_pos.mpr hν0) hEpos) hfpos
  have hEd : HasDerivAt (fun t => refE K K' ν t x)
      (refE K K' ν β x * deriv (fun t => refW K K' ν t x) β) β := by
    have h := hwd.hasDerivAt.exp
    exact h.congr_deriv (by unfold refE; ring)
  have hRd : HasDerivAt (fun t => refR K K' ν t x)
      ((1 / ν) * (refE K K' ν β x * deriv (fun t => refW K K' ν t x) β * refF K K' ν β x +
        refE K K' ν β x * deriv (fun t => refF K K' ν t x) β)) β := by
    have h := (hEd.mul hfd.hasDerivAt).const_mul (1 / ν)
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun t => by
      dsimp only; simp only [Pi.mul_apply]; unfold refR refE; ring)
  have hlogr : refF K K' ν β x * (β * deriv (fun t => refR K K' ν t x) β / refR K K' ν β x) =
      (β * deriv (fun t => refW K K' ν t x) β) * refF K K' ν β x +
        β * deriv (fun t => refF K K' ν t x) β := by
    rw [hRd.deriv]
    have hνne : ν ≠ 0 := hν0.ne'
    have hEne : refE K K' ν β x ≠ 0 := hEpos.ne'
    have hfne : refF K K' ν β x ≠ 0 := hfpos.ne'
    have hr_eq : refR K K' ν β x = (1 / ν) * refE K K' ν β x * refF K K' ν β x := rfl
    rw [hr_eq]
    field_simp [hνne, hEne, hfne]
  unfold reactionDerivFactor
  rw [hlogr]; push_cast; ring

/-- Continuity of `x ↦ deriv (fun t => refW K K' ν t x) β` and `x ↦ deriv (fun t => refR K K' ν t x) β`
on `Ici 0` from Track P's `assemblev3_theorem` (`refWBcfIcc` and `refRBcf` `ContDiffOn ℝ 1`). -/
theorem ref_param_derivs_continuousOn {K K' : ℝ → ℝ → ℝ} {ν β₁ β : ℝ}
    (hβ : β₁ < β)
    (hRBcf : ContDiffOn ℝ 1 (refRBcf K K' ν) (Ici β₁))
    (hWBcf : ∀ X ≥ (0 : ℝ), ContDiffOn ℝ 1 (refWBcfIcc K K' ν X) (Ici β₁))
    (hWcont : ∀ t ≥ β₁, ContinuousOn (refW K K' ν t) (Ici 0))
    (hRval : ∀ t ≥ β₁, ∀ ξ : Ici (0 : ℝ), refRBcf K K' ν t ξ = refR K K' ν t ξ) :
    ContinuousOn (fun x => deriv (fun t => refW K K' ν t x) β) (Ici 0) ∧
    ContinuousOn (fun x => deriv (fun t => refR K K' ν t x) β) (Ici 0) := by
  have hmem : Ici β₁ ∈ 𝓝 β := Ioi_mem_nhds hβ |> Filter.mem_of_superset <| Ioi_subset_Ici_self
  constructor
  · -- Continuity of `x ↦ deriv (refW · x) β` on `Ici 0` by covering with `[0, x + 1]`
    rw [continuousOn_iff_continuous_domRestrict]
    rw [continuous_iff_continuousAt]
    intro ⟨x₀, hx₀⟩
    set X : ℝ := x₀ + 1
    have hX0 : 0 ≤ X := by have h0 : 0 ≤ x₀ := hx₀; linarith only [h0]
    have hcd : ContDiffAt ℝ 1 (refWBcfIcc K K' ν X) β := (hWBcf X hX0).contDiffAt hmem
    have hdiff : DifferentiableAt ℝ (refWBcfIcc K K' ν X) β := hcd.differentiableAt one_ne_zero
    set dW : BoundedContinuousFunction (Icc (0 : ℝ) X) ℝ := deriv (refWBcfIcc K K' ν X) β
    have heq : ∀ (x : Ici (0 : ℝ)) (hxX : x.1 ≤ X),
        deriv (fun t => refW K K' ν t x.1) β = dW ⟨x.1, x.2, hxX⟩ := by
      intro x hxX
      have hev : (fun t => refW K K' ν t x.1) =ᶠ[𝓝 β]
          fun t => BoundedContinuousFunction.evalCLM ℝ (⟨x.1, x.2, hxX⟩ : Icc (0 : ℝ) X)
            (refWBcfIcc K K' ν X t) := by
        filter_upwards [hmem] with t ht
        have hct : ContinuousOn (refW K K' ν t) (Icc 0 X) := (hWcont t ht).mono Icc_subset_Ici_self
        simp only [BoundedContinuousFunction.evalCLM_apply, refWBcfIcc, hct, ↓reduceDIte,
          BoundedContinuousFunction.mkOfCompact_apply]
        rfl
      rw [hev.deriv_eq]
      exact ((BoundedContinuousFunction.evalCLM ℝ (⟨x.1, x.2, hxX⟩ : Icc (0 : ℝ) X)).hasFDerivAt.comp_hasDerivAt
        β hdiff.hasDerivAt).deriv
    have hnhds : {x : Ici (0 : ℝ) | x.1 < X} ∈ 𝓝 (⟨x₀, hx₀⟩ : Ici (0 : ℝ)) :=
      (isOpen_Iio.preimage continuous_subtype_val).mem_nhds (show x₀ < x₀ + 1 by linarith)
    have hcont_dW : ContinuousAt (fun x : Ici (0 : ℝ) =>
        dW ⟨min x.1 X, le_min x.2 hX0, min_le_right _ _⟩) ⟨x₀, hx₀⟩ := by
      have hmap : Continuous (fun x : Ici (0 : ℝ) =>
          (⟨min x.1 X, le_min x.2 hX0, min_le_right _ _⟩ : Icc (0 : ℝ) X)) :=
        Continuous.subtype_mk (continuous_subtype_val.min continuous_const) _
      exact (dW.continuous.comp hmap).continuousAt
    refine hcont_dW.congr ?_
    filter_upwards [hnhds] with x hx
    have hle : x.1 ≤ X := le_of_lt hx
    change dW ⟨min x.1 X, le_min x.2 hX0, min_le_right _ _⟩ = deriv (fun t => refW K K' ν t x.1) β
    rw [heq x hle]
    congr 1; ext; exact min_eq_left hle
  · -- Continuity of `x ↦ deriv (refR · x) β` on `Ici 0` directly from `refRBcf`
    have hcd : ContDiffAt ℝ 1 (refRBcf K K' ν) β := hRBcf.contDiffAt hmem
    have hdiff : DifferentiableAt ℝ (refRBcf K K' ν) β := hcd.differentiableAt one_ne_zero
    set dR : BoundedContinuousFunction (Ici (0 : ℝ)) ℝ := deriv (refRBcf K K' ν) β
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (Ici (0 : ℝ)).domRestrict (fun x => deriv (fun t => refR K K' ν t x) β) = fun x => dR x := by
      ext x
      change deriv (fun t => refR K K' ν t x.1) β = dR x
      have hev : (fun t => refR K K' ν t x.1) =ᶠ[𝓝 β]
          fun t => BoundedContinuousFunction.evalCLM ℝ x (refRBcf K K' ν t) := by
        filter_upwards [hmem] with t ht
        simp only [BoundedContinuousFunction.evalCLM_apply, hRval t ht x]
      rw [hev.deriv_eq]
      exact ((BoundedContinuousFunction.evalCLM ℝ x).hasFDerivAt.comp_hasDerivAt β
        hdiff.hasDerivAt).deriv
    rw [heq]; exact dR.continuous

/-- Atomic full-half-line `L²(ouMeasure a)` bound for `ℬ_β φ` (free `a : ℝ` for fast elaboration):
splits `(0, ∞)` into cold `(0, x_c]`, logarithmic strip `(x_c, x_h]`, hot inner `(x_h, 2]`, and
remote hot `(2, ∞)`, using `DirectHyp` + `assemblev3` derivative bounds + `centralspacev4:local/hot`
to prove `MemLp (ℬ_β φ) 2 (ouMeasure a)` and `‖toLp (ℬ_β φ)‖ ≤ B_tot`. -/
theorem ampparamv4_reaction_at {a ν μ Ps P Cq K_h N_col N_mode C_h : ℝ}
    {E F f f' wdot rlog : ℝ → ℝ}
    (ha : 0 < a) (ha800 : 800 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (Hs : DirectHyp a ν μ Ps innerC0 Cq E F f f')
    (hP0 : 0 < P) (hP_le_Ps : P ≤ Ps)
    (hKh300 : 300 ≤ K_h)
    (hPs_xc_a : a * (200 * log Ps + 4) ≤ ν * Ps)
    (hCq_cold : Cq * Ps ^ (-(94 : ℝ)) ≤ 1)
    (hCq_strip : Cq * a ^ 6 * (1 + 100 * log Ps) / Ps ≤ 1)
    (hExp_hot : exp (-(Ps / 50)) ≤ 1)
    (hNcol : 0 ≤ N_col) (hNmode : 0 ≤ N_mode) (hCh0 : 0 ≤ C_h)
    (hxc0 : 0 ≤ stripX Ps (-(100 * log Ps))) (hxc1 : stripX Ps (-(100 * log Ps)) ≤ 1)
    (hxh1 : 1 ≤ xof Ps innerC0 (K_h * log Ps)) (hxh2 : xof Ps innerC0 (K_h * log Ps) ≤ 3 / 2)
    (hwdot_c : ContinuousOn wdot (Ici 0)) (hrlog_c : ContinuousOn rlog (Ici 0))
    (hwdot_bd : ∀ x ≥ 0, |wdot x| ≤ 1000 * (1 + max 0 (-(innerC0 + P * (x - 1)))))
    (hrlog_bd : ∀ x ≥ 0, |rlog x| ≤ 51000 * (1 + |innerC0 + P * (x - 1)|))
    (φ : (ouDomain ha).prod (ouDomain ha))
    (hφ_norm : ‖(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ N_col)
    (hφ_loc : ∀ η : ℝ, |η| ≤ K_h * log Ps →
      ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 η)‖ +
      ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof Ps innerC0 η)‖ ≤ N_mode)
    (hφ_hot : ∀ x ≥ xof Ps innerC0 (K_h * log Ps),
      ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤ C_h * (1 + x) ^ (1 / 4 : ℝ) ∧
      ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤
        C_h * Ps ^ (-(4 : ℝ)) * (1 + x) ^ (1 / 2 : ℝ)) :
    let Bφ : ℝ → ℂ := fun x =>
      ((Real.sqrt (E x) : ℝ) : ℂ) *
        (((wdot x : ℝ) : ℂ) * ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x +
          ((f x * rlog x : ℝ) : ℂ) * ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x)
    let M_strip : ℝ := 51000 * (5 + K_h * a) * (30 + 101 * a) * N_mode
    let B_tot : ℝ := 320000 * N_col + 20 * √(K_h + 100) * a ^ 2 * M_strip + 2 * 10 ^ 8 * C_h
    ∃ hmem : MemLp Bφ 2 (ouMeasure a), ‖hmem.toLp Bφ‖ ≤ B_tot := by
  intro Bφ M_strip B_tot
  have hν0 : 0 < ν := by linarith only [hν1]
  have hPs_l : 160801 ≤ Ps := P_large Hs.ha Hs.hPa.1
  have hPs0 : 0 < Ps := by linarith only [hPs_l]
  have hPs1 : 1 ≤ Ps := by linarith only [hPs_l]
  have hlogPs0 : 0 ≤ log Ps := Real.log_nonneg hPs1
  have hlogPs_le : log Ps ≤ a := by
    have := Real.log_le_log hPs0 Hs.hPa.2; rwa [Real.log_exp] at this
  set u := ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1
  set v := ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2
  set x_c := stripX Ps (-(100 * log Ps))
  set x_h := xof Ps innerC0 (K_h * log Ps)
  have hxc_le_xh : x_c ≤ x_h := hxc1.trans hxh1
  have hxh_le_2 : x_h ≤ 2 := hxh2.trans (by norm_num)
  have hφ1_mem : (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 ∈ formDomain ha :=
    mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp φ.2).1⟩
  have hφ2_mem : (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 ∈ formDomain ha :=
    mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp φ.2).2⟩
  have hu_cont : ContinuousOn u (Ici 0) := (ouRep_spec ha hφ1_mem).1
  have hv_cont : ContinuousOn v (Ici 0) := (ouRep_spec ha hφ2_mem).1
  have hBφ_cont : ContinuousOn Bφ (Ici 0) := by
    have h1 : ContinuousOn (fun x => ((Real.sqrt (E x) : ℝ) : ℂ)) (Ici 0) :=
      (Complex.continuous_ofReal.comp Real.continuous_sqrt).comp_continuousOn Hs.hEc
    have h2 : ContinuousOn (fun x => ((wdot x : ℝ) : ℂ) * u x) (Ici 0) :=
      (Complex.continuous_ofReal.comp_continuousOn hwdot_c).mul hu_cont
    have h3 : ContinuousOn (fun x => ((f x * rlog x : ℝ) : ℂ) * v x) (Ici 0) :=
      (Complex.continuous_ofReal.comp_continuousOn (Hs.hfc.mul hrlog_c)).mul hv_cont
    exact h1.mul (h2.add h3)
  -- Helper: pointwise norm bound on `‖Bφ x‖^2`
  have hBφ_sq : ∀ x ≥ 0,
      ‖Bφ x‖ ^ 2 ≤ 2 * E x * ((|wdot x| * ‖u x‖) ^ 2 + (f x * |rlog x| * ‖v x‖) ^ 2) := by
    intro x hx
    have hE0 := (Hs.hE x hx).1
    have hf0 := (Hs.henv x hx).1.le
    have h1 : ‖Bφ x‖ ≤ Real.sqrt (E x) * (|wdot x| * ‖u x‖ + f x * |rlog x| * ‖v x‖) := by
      simp only [Bφ, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (Real.sqrt_nonneg _)
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hf0]
      exact le_of_eq (by ring)
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [mul_pow, Real.sq_sqrt hE0] at hsq1
    have hab : (|wdot x| * ‖u x‖ + f x * |rlog x| * ‖v x‖) ^ 2 ≤
        2 * ((|wdot x| * ‖u x‖) ^ 2 + (f x * |rlog x| * ‖v x‖) ^ 2) := by
      nlinarith only [sq_nonneg (|wdot x| * ‖u x‖ - f x * |rlog x| * ‖v x‖)]
    exact hsq1.trans ((mul_le_mul_of_nonneg_left hab hE0).trans_eq (by ring))
  -- Region 1: Cold `(0, x_c]`
  have hI1_bd : IntegrableOn (fun x => gw a x * ‖Bφ x‖ ^ 2) (Ioc 0 x_c) ∧
      ∫ x in Ioc 0 x_c, gw a x * ‖Bφ x‖ ^ 2 ≤ (320000 * N_col) ^ 2 := by
    have hI1 : IntegrableOn (fun x => gw a x * ‖Bφ x‖ ^ 2) (Ioc 0 x_c) :=
      (((continuous_gw a).continuousOn.mul (hBφ_cont.norm.pow 2)).mono
        Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hφ1_I : IntegrableOn (fun x => gw a x * ‖u x‖ ^ 2) (Ioi 0) := by
      have h := integrableOn_ouW_mul ha ((memLp_two_iff_integrable_sq_norm
        (Lp.aestronglyMeasurable (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1)).mp
        (Lp.memLp _))
      refine h.congr ((ouMeasure_ac a).ae_le ?_)
      filter_upwards [(ouRep_spec ha hφ1_mem).2.1] with x hx
      rw [ouW_eq_gw, hx]
    have hφ2_I : IntegrableOn (fun x => gw a x * ‖v x‖ ^ 2) (Ioi 0) := by
      have h := integrableOn_ouW_mul ha ((memLp_two_iff_integrable_sq_norm
        (Lp.aestronglyMeasurable (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2)).mp
        (Lp.memLp _))
      refine h.congr ((ouMeasure_ac a).ae_le ?_)
      filter_upwards [(ouRep_spec ha hφ2_mem).2.1] with x hx
      rw [ouW_eq_gw, hx]
    have hE_cold : ∀ x ∈ Icc 0 x_c, E x * Ps ^ 4 ≤ 1 := fun x hx => by
      have hH4 := Hs.hH4 x hx
      have he1 : exp (-(100 * log Ps)) = Ps ^ (-(100 : ℝ)) := by
        rw [rpow_def_of_pos hPs0]; congr 1; ring
      rw [he1] at hH4
      calc E x * Ps ^ 4 ≤ (Cq * Ps ^ 2 * Ps ^ (-(100 : ℝ))) * Ps ^ 4 :=
            mul_le_mul_of_nonneg_right hH4 (by positivity)
        _ = Cq * (Ps ^ (2 : ℝ) * Ps ^ (-(100 : ℝ)) * Ps ^ (4 : ℝ)) := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast, Real.rpow_natCast]; ring
        _ = Cq * Ps ^ (-(94 : ℝ)) := by
            rw [← Real.rpow_add hPs0, ← Real.rpow_add hPs0]; norm_num
        _ ≤ 1 := hCq_cold
    have hpt1 : ∀ x ∈ Ioc 0 x_c,
        gw a x * ‖Bφ x‖ ^ 2 ≤ 2 * 160000 ^ 2 * (gw a x * ‖u x‖ ^ 2 + gw a x * ‖v x‖ ^ 2) := by
      intro x hx
      have hx0 : 0 ≤ x := hx.1.le
      have hx1 : x ≤ 1 := hx.2.trans hxc1
      have hc0 := innerC0_bounds
      have hc2 : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith only [hc0.1], by linarith only [hc0.2]⟩
      have hη : |innerC0 + P * (x - 1)| ≤ 2 + Ps := by
        have hxm : |x - 1| = 1 - x := by rw [abs_of_nonpos (by linarith only [hx1])]; ring
        calc |innerC0 + P * (x - 1)| ≤ |innerC0| + |P * (x - 1)| := abs_add_le _ _
          _ = |innerC0| + P * (1 - x) := by rw [abs_mul, abs_of_pos hP0, hxm]
          _ ≤ 2 + P * (1 - x) := by linarith only [hc2]
          _ ≤ 2 + Ps * 1 := by
              have : P * (1 - x) ≤ Ps * 1 := mul_le_mul hP_le_Ps (by linarith only [hx0])
                (by linarith only [hx1]) hPs0.le
              linarith only [this]
          _ = 2 + Ps := by ring
      have hw1 : |wdot x| ≤ 160000 * Ps ^ 2 := by
        have h1 := hwdot_bd x hx0
        have h2 : max 0 (-(innerC0 + P * (x - 1))) ≤ 2 + Ps :=
          max_le (by linarith only [hPs0]) ((neg_le_abs _).trans hη)
        have h3 : 1 + (2 + Ps) ≤ 2 * Ps := by linarith only [hPs_l]
        have h4 : Ps ≤ Ps ^ 2 := by nlinarith only [hPs1]
        nlinarith only [h1, h2, h3, h4]
      have hfr1 : f x * |rlog x| ≤ 160000 * Ps ^ 2 := by
        have hf_le : f x ≤ Ps := (Hs.hfcold x ⟨hx0, hx.2⟩).trans Hs.hf0
        have hf0 := (Hs.henv x hx0).1.le
        have hr1 : |rlog x| ≤ 51000 * (3 + Ps) :=
          (hrlog_bd x hx0).trans (mul_le_mul_of_nonneg_left (by linarith only [hη]) (by norm_num))
        have hr2 : 51000 * (3 + Ps) ≤ 160000 * Ps := by linarith only [hPs_l]
        calc f x * |rlog x| ≤ Ps * (160000 * Ps) :=
              mul_le_mul hf_le (hr1.trans hr2) (abs_nonneg _) hPs0.le
          _ = 160000 * Ps ^ 2 := by ring
      have hsq := hBφ_sq x hx0
      have hE0 := (Hs.hE x hx0).1
      have hE4 := hE_cold x ⟨hx0, hx.2⟩
      have hbu : (|wdot x| * ‖u x‖) ^ 2 ≤ (160000 * Ps ^ 2) ^ 2 * ‖u x‖ ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) hw1 2) (sq_nonneg _)
      have hbv : (f x * |rlog x| * ‖v x‖) ^ 2 ≤ (160000 * Ps ^ 2) ^ 2 * ‖v x‖ ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (mul_nonneg (Hs.henv x hx0).1.le (abs_nonneg _)) hfr1 2) (sq_nonneg _)
      have hcomb : E x * ((|wdot x| * ‖u x‖) ^ 2 + (f x * |rlog x| * ‖v x‖) ^ 2) ≤
          160000 ^ 2 * (‖u x‖ ^ 2 + ‖v x‖ ^ 2) := by
        calc E x * ((|wdot x| * ‖u x‖) ^ 2 + (f x * |rlog x| * ‖v x‖) ^ 2)
            ≤ E x * ((160000 * Ps ^ 2) ^ 2 * (‖u x‖ ^ 2 + ‖v x‖ ^ 2)) := by
              refine mul_le_mul_of_nonneg_left ?_ hE0; linarith only [hbu, hbv]
          _ = (E x * Ps ^ 4) * (160000 ^ 2 * (‖u x‖ ^ 2 + ‖v x‖ ^ 2)) := by ring
          _ ≤ 1 * (160000 ^ 2 * (‖u x‖ ^ 2 + ‖v x‖ ^ 2)) :=
              mul_le_mul_of_nonneg_right hE4 (by positivity)
          _ = 160000 ^ 2 * (‖u x‖ ^ 2 + ‖v x‖ ^ 2) := one_mul _
      calc gw a x * ‖Bφ x‖ ^ 2
          ≤ gw a x * (2 * (160000 ^ 2 * (‖u x‖ ^ 2 + ‖v x‖ ^ 2))) :=
            mul_le_mul_of_nonneg_left (hsq.trans (by linarith only [hcomb])) (gw_pos a x).le
        _ = 2 * 160000 ^ 2 * (gw a x * ‖u x‖ ^ 2 + gw a x * ‖v x‖ ^ 2) := by ring
    have hI_dom : IntegrableOn (fun x => gw a x * ‖u x‖ ^ 2 + gw a x * ‖v x‖ ^ 2) (Ioc 0 x_c) :=
      (hφ1_I.add hφ2_I).mono_set (fun _ hx => hx.1)
    have hmono := setIntegral_mono_on hI1 (hI_dom.const_mul (2 * 160000 ^ 2)) measurableSet_Ioc hpt1
    rw [integral_const_mul] at hmono
    have hset := setIntegral_mono_set (hφ1_I.add hφ2_I)
      (ae_of_all _ fun x => add_nonneg (mul_nonneg (gw_pos a x).le (sq_nonneg _))
        (mul_nonneg (gw_pos a x).le (sq_nonneg _)))
      (Eventually.of_forall (fun _ hx => hx.1 : Ioc 0 x_c ⊆ Ioi 0))
    have hnorm1 : ∫ x in Ioi (0 : ℝ), gw a x * ‖u x‖ ^ 2 =
        ‖(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1‖ ^ 2 := by
      rw [norm_sq_eq_integral, integral_ouMeasure]
      refine integral_congr_ae ?_
      filter_upwards [(ouMeasure_ac a).ae_le (ouRep_spec ha hφ1_mem).2.1] with x hx
      rw [smul_eq_mul, ouW_eq_gw, hx]
    have hnorm2 : ∫ x in Ioi (0 : ℝ), gw a x * ‖v x‖ ^ 2 =
        ‖(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2‖ ^ 2 := by
      rw [norm_sq_eq_integral, integral_ouMeasure]
      refine integral_congr_ae ?_
      filter_upwards [(ouMeasure_ac a).ae_le (ouRep_spec ha hφ2_mem).2.1] with x hx
      rw [smul_eq_mul, ouW_eq_gw, hx]
    have hsum_norm : ∫ x in Ioi (0 : ℝ), (gw a x * ‖u x‖ ^ 2 + gw a x * ‖v x‖ ^ 2) ≤ 2 * N_col ^ 2 := by
      rw [integral_add hφ1_I hφ2_I, hnorm1, hnorm2]
      have h1 : ‖(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1‖ ≤ N_col :=
        (norm_fst_le _).trans hφ_norm
      have h2 : ‖(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2‖ ≤ N_col :=
        (norm_snd_le _).trans hφ_norm
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h1 2, pow_le_pow_left₀ (norm_nonneg _) h2 2]
    refine ⟨hI1, ?_⟩
    have hle : ∫ x in Ioc 0 x_c, gw a x * ‖Bφ x‖ ^ 2 ≤ 2 * 160000 ^ 2 * (2 * N_col ^ 2) :=
      hmono.trans (mul_le_mul_of_nonneg_left (hset.trans hsum_norm) (by positivity))
    have hnum : 2 * 160000 ^ 2 * (2 * N_col ^ 2) ≤ (320000 * N_col) ^ 2 := by
      nlinarith only [sq_nonneg N_col]
    exact hle.trans hnum
  -- Region 2: Logarithmic strip `(x_c, x_h]`
  have hI2_bd : IntegrableOn (fun x => gw a x * ‖Bφ x‖ ^ 2) (Ioc x_c x_h) ∧
      ∫ x in Ioc x_c x_h, gw a x * ‖Bφ x‖ ^ 2 ≤ (20 * √(K_h + 100) * a ^ 2 * M_strip) ^ 2 := by
    have hI2 : IntegrableOn (fun x => gw a x * ‖Bφ x‖ ^ 2) (Ioc x_c x_h) :=
      (((continuous_gw a).continuousOn.mul (hBφ_cont.norm.pow 2)).mono (t := Icc x_c x_h)
        fun _ hx => hxc0.trans hx.1).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    -- Bound `gw a x ≤ 360 * a^2 / Ps` on `[x_c, ∞)`
    have hgw_xc : gw a x_c ≤ 360 * a ^ 2 / Ps := by
      have hc0 := innerC0_bounds
      have h1sub : 1 - x_c ≤ (100 * log Ps + 2) / Ps := by
        simp only [x_c, stripX]
        have heq : 1 - (1 + (-(100 * log Ps) - innerC0) / Ps) = (100 * log Ps + innerC0) / Ps := by ring
        rw [heq]
        exact div_le_div_of_nonneg_right (by linarith only [hc0.2]) hPs0.le
      have hdiff : a * (1 - x_c ^ 2) / 2 ≤ 1 := by
        have hsq : 1 - x_c ^ 2 = (1 - x_c) * (1 + x_c) := by ring
        rw [hsq]
        have hle1 : (1 - x_c) * (1 + x_c) ≤ (100 * log Ps + 2) / Ps * 2 :=
          mul_le_mul h1sub (by linarith only [hxc1]) (by linarith only [hxc0]) (by positivity)
        have hle2 : a * ((1 - x_c) * (1 + x_c)) / 2 ≤ a * (100 * log Ps + 2) / Ps := by
          have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle1 ha.le) zero_le_two
          have heq : a * ((100 * log Ps + 2) / Ps * 2) / 2 = a * (100 * log Ps + 2) / Ps := by ring
          linarith only [h1, heq]
        have hle3 : a * (100 * log Ps + 2) / Ps ≤ 1 := by
          rw [div_le_one hPs0]
          have : 0 ≤ a * log Ps := mul_nonneg ha.le hlogPs0
          nlinarith only [hPs_xc_a, hν2, hPs0, this, ha]
        linarith only [hle2, hle3]
      have he3 : exp (1 : ℝ) ≤ 3 := le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))
      have h1 : gw a x_c ≤ 3 * exp (-(a / 2)) := by
        unfold gw
        have heq : -(a * x_c ^ 2) / 2 = -(a / 2) + a * (1 - x_c ^ 2) / 2 := by ring
        rw [heq, exp_add]
        calc exp (-(a / 2)) * exp (a * (1 - x_c ^ 2) / 2)
            ≤ exp (-(a / 2)) * 3 :=
              mul_le_mul_of_nonneg_left ((exp_le_exp.mpr hdiff).trans he3) (exp_pos _).le
          _ = 3 * exp (-(a / 2)) := by ring
      have h2 : exp (-(a / 2)) ≤ 120 * a ^ 2 / Ps := by
        rw [le_div_iff₀ hPs0, mul_comm]; exact Hs.hm1.2
      calc gw a x_c ≤ 3 * exp (-(a / 2)) := h1
        _ ≤ 3 * (120 * a ^ 2 / Ps) := mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ = 360 * a ^ 2 / Ps := by ring
    have hpt2 : ∀ x ∈ Ioc x_c x_h, gw a x * ‖Bφ x‖ ^ 2 ≤ 720 * a ^ 2 * Ps * M_strip ^ 2 := by
      intro x hx
      have hx0 : 0 ≤ x := hxc0.trans hx.1.le
      set η := innerC0 + Ps * (x - 1)
      have hx_eq : xof Ps innerC0 η = x := by
        simp only [η, xof]; field_simp; ring
      have hη_lo : -(100 * log Ps) ≤ η := by
        have h1 : x_c ≤ x := hx.1.le
        simp only [x_c, stripX] at h1
        have h2 := mul_le_mul_of_nonneg_left (show (-(100 * log Ps) - innerC0) / Ps ≤ x - 1 by
          linarith only [h1]) hPs0.le
        rw [mul_div_cancel₀ _ hPs0.ne'] at h2
        linarith only [h2]
      have hη_hi : η ≤ K_h * log Ps := by
        have h1 : x ≤ x_h := hx.2
        simp only [x_h, xof] at h1
        have h2 := mul_le_mul_of_nonneg_left (show x - 1 ≤ (K_h * log Ps - innerC0) / Ps by
          linarith only [h1]) hPs0.le
        rw [mul_div_cancel₀ _ hPs0.ne'] at h2
        linarith only [h2]
      have hη_abs : |η| ≤ K_h * log Ps := by
        have h100 : 100 * log Ps ≤ K_h * log Ps :=
          mul_le_mul_of_nonneg_right (by linarith only [hKh300]) hlogPs0
        exact abs_le.mpr ⟨by linarith only [hη_lo, h100], hη_hi⟩
      have hηP_abs : |innerC0 + P * (x - 1)| ≤ 4 + K_h * a := by
        have hc0 := innerC0_bounds
        have hc2 : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith only [hc0.1], by linarith only [hc0.2]⟩
        have h1 : |Ps * (x - 1)| ≤ 2 + K_h * a := by
          have : Ps * (x - 1) = η - innerC0 := by simp only [η]; ring
          rw [this]
          calc |η - innerC0| ≤ |η| + |innerC0| := abs_sub _ _
            _ ≤ K_h * log Ps + 2 := add_le_add hη_abs hc2
            _ ≤ K_h * a + 2 := by
                have := mul_le_mul_of_nonneg_left hlogPs_le (by linarith only [hKh300])
                linarith only [this]
            _ = 2 + K_h * a := by ring
        have h2 : |P * (x - 1)| ≤ |Ps * (x - 1)| := by
          rw [abs_mul, abs_mul, abs_of_pos hP0, abs_of_pos hPs0]
          exact mul_le_mul_of_nonneg_right hP_le_Ps (abs_nonneg _)
        calc |innerC0 + P * (x - 1)| ≤ |innerC0| + |P * (x - 1)| := abs_add_le _ _
          _ ≤ 2 + (2 + K_h * a) := add_le_add hc2 (h2.trans h1)
          _ = 4 + K_h * a := by ring
      have hf_strip : f x ≤ 30 + 101 * a := by
        rcases le_or_gt η (100 * log Ps) with hle | hgt
        · have hη100 : |η| ≤ 100 * log Ps := abs_le.mpr ⟨hη_lo, hle⟩
          have hH2 := Hs.hH2 η hη100
          have hxη : 1 + (η - innerC0) / Ps = x := hx_eq
          rw [hxη] at hH2
          have hθ : innerTheta η ≤ 6 + 100 * log Ps := by
            have hc0 := innerC0_bounds
            rcases le_total η 0 with h0 | h0
            · have := two_add_innerTheta_le h0
              have hc2 : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith only [hc0.1], by linarith only [hc0.2]⟩
              linarith only [this, hc2, hη100]
            · have := innerTheta_le_one h0; linarith only [this, hlogPs0]
          have hCq0 : 0 ≤ Cq := by
            have h := Hs.hH4 0 ⟨le_rfl, hxc0⟩
            have h0 := (Hs.hE 0 le_rfl).1
            by_contra hneg; push Not at hneg
            have : Cq * Ps ^ 2 * exp (-(100 * log Ps)) < 0 :=
              mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg (pow_pos hPs0 2)) (exp_pos _)
            linarith only [h, h0, this]
          have herr : Cq * a ^ 6 / Ps * (1 + |η|) ≤ 1 := by
            have h1 : Cq * a ^ 6 / Ps * (1 + |η|) ≤ Cq * a ^ 6 * (1 + 100 * log Ps) / Ps := by
              rw [show Cq * a ^ 6 / Ps * (1 + |η|) = Cq * a ^ 6 * (1 + |η|) / Ps by ring]
              exact div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (by linarith only [hη100]) (by positivity)) hPs0.le
            exact h1.trans hCq_strip
          have hfd : |f x - innerTheta η| ≤ 1 := by
            linarith only [hH2, herr, abs_nonneg (E x / (ν * Ps ^ 2) - innerQ η)]
          have hf1 := (abs_le.mp hfd).2
          linarith only [hf1, hθ, hlogPs_le, ha800]
        · have h20 : 20 ≤ innerC0 + Ps * (x - 1) := by
            have h1 : (1 : ℝ) ≤ log Ps := by
              rw [Real.le_log_iff_exp_le hPs0]
              exact (Real.exp_one_lt_d9.trans (by norm_num)).le.trans hPs_l
            linarith only [hgt, h1]
          have hH3 := Hs.hH3iii x h20 (hx.2.trans hxh_le_2)
          have hexp1 : exp (-((innerC0 + Ps * (x - 1) - 20) / 50)) ≤ 1 :=
            exp_le_one_iff.mpr (by linarith only [h20])
          linarith only [hH3, hexp1, ha800]
      have hmode := hφ_loc η hη_abs
      rw [hx_eq] at hmode
      have hu_m : ‖u x‖ ≤ N_mode := by linarith only [hmode, norm_nonneg (v x)]
      have hv_m : ‖v x‖ ≤ N_mode := by linarith only [hmode, norm_nonneg (u x)]
      have hw_m : |wdot x| ≤ 51000 * (5 + K_h * a) := by
        have h1 := hwdot_bd x hx0
        have h2 : max 0 (-(innerC0 + P * (x - 1))) ≤ 4 + K_h * a :=
          max_le (by positivity) ((neg_le_abs _).trans hηP_abs)
        have h3 : 0 ≤ 5 + K_h * a := by positivity
        linarith only [h1, h2, h3]
      have hr_m : |rlog x| ≤ 51000 * (5 + K_h * a) :=
        (hrlog_bd x hx0).trans (mul_le_mul_of_nonneg_left (by linarith only [hηP_abs]) (by norm_num))
      have hterm1 : |wdot x| * ‖u x‖ ≤ M_strip := by
        have h1 : 1 ≤ 30 + 101 * a := by linarith only [ha800]
        calc |wdot x| * ‖u x‖ ≤ 51000 * (5 + K_h * a) * N_mode :=
              mul_le_mul hw_m hu_m (norm_nonneg _) (by positivity)
          _ ≤ 51000 * (5 + K_h * a) * (30 + 101 * a) * N_mode := by
              rw [show 51000 * (5 + K_h * a) * (30 + 101 * a) * N_mode =
                (51000 * (5 + K_h * a) * N_mode) * (30 + 101 * a) by ring]
              exact le_mul_of_one_le_right (by positivity) h1
      have hterm2 : f x * |rlog x| * ‖v x‖ ≤ M_strip := by
        calc f x * |rlog x| * ‖v x‖
            ≤ (30 + 101 * a) * (51000 * (5 + K_h * a)) * N_mode :=
              mul_le_mul (mul_le_mul hf_strip hr_m (abs_nonneg _) (by positivity))
                hv_m (norm_nonneg _) (by positivity)
          _ = M_strip := by simp only [M_strip]; ring
      have hBsq : ‖Bφ x‖ ^ 2 ≤ 2 * Ps ^ 2 * M_strip ^ 2 := by
        have h1 := hBφ_sq x hx0
        have hE0 := (Hs.hE x hx0).1
        have hE_le : E x ≤ Ps ^ 2 / 2 := (Hs.hE x hx0).2.trans (by nlinarith only [hν2, pow_pos hPs0 2])
        have h2 : (|wdot x| * ‖u x‖) ^ 2 + (f x * |rlog x| * ‖v x‖) ^ 2 ≤ 2 * M_strip ^ 2 := by
          have s1 := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hterm1 2
          have s2 := pow_le_pow_left₀ (mul_nonneg (mul_nonneg (Hs.henv x hx0).1.le (abs_nonneg _))
            (norm_nonneg _)) hterm2 2
          linarith only [s1, s2]
        calc ‖Bφ x‖ ^ 2 ≤ 2 * E x * (2 * M_strip ^ 2) :=
              h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
          _ ≤ 2 * (Ps ^ 2 / 2) * (2 * M_strip ^ 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE_le zero_le_two) (by positivity)
          _ = 2 * Ps ^ 2 * M_strip ^ 2 := by ring
      have hgw_x : gw a x ≤ 360 * a ^ 2 / Ps := (gw_le_gw ha.le hxc0 hx.1.le).trans hgw_xc
      calc gw a x * ‖Bφ x‖ ^ 2 ≤ (360 * a ^ 2 / Ps) * (2 * Ps ^ 2 * M_strip ^ 2) :=
            mul_le_mul hgw_x hBsq (sq_nonneg _) (by positivity)
        _ = 720 * a ^ 2 * Ps * M_strip ^ 2 := by field_simp; ring
    have hconst := setIntegral_mono_on hI2
      (integrableOn_const (C := 720 * a ^ 2 * Ps * M_strip ^ 2) measure_Ioc_lt_top.ne)
      measurableSet_Ioc hpt2
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hxc_le_xh, smul_eq_mul] at hconst
    have hlen : x_h - x_c ≤ (K_h + 100) * a / Ps := by
      have heq : x_h - x_c = (K_h + 100) * log Ps / Ps := by
        simp only [x_h, x_c, xof, stripX]; ring
      rw [heq]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlogPs_le (by linarith only [hKh300])) hPs0.le
    refine ⟨hI2, ?_⟩
    have hM0 : 0 ≤ M_strip := by
      have : 0 ≤ 5 + K_h * a := by positivity
      have : 0 ≤ 30 + 101 * a := by positivity
      positivity
    have h1 : (x_h - x_c) * (720 * a ^ 2 * Ps * M_strip ^ 2) ≤
        720 * (K_h + 100) * a ^ 3 * M_strip ^ 2 := by
      calc (x_h - x_c) * (720 * a ^ 2 * Ps * M_strip ^ 2)
          ≤ ((K_h + 100) * a / Ps) * (720 * a ^ 2 * Ps * M_strip ^ 2) :=
            mul_le_mul_of_nonneg_right hlen (by positivity)
        _ = 720 * (K_h + 100) * a ^ 3 * M_strip ^ 2 := by field_simp
    have h2 : 720 * (K_h + 100) * a ^ 3 * M_strip ^ 2 ≤ (20 * √(K_h + 100) * a ^ 2 * M_strip) ^ 2 := by
      have hsq : (20 * √(K_h + 100) * a ^ 2 * M_strip) ^ 2 =
          400 * (K_h + 100) * a ^ 4 * M_strip ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith only [hKh300])]; ring
      rw [hsq]
      have ha_cmp : 720 * a ^ 3 ≤ 400 * a ^ 4 := by
        have hpos : 0 < a ^ 3 := pow_pos ha 3
        calc 720 * a ^ 3 ≤ 400 * a * a ^ 3 := by nlinarith only [ha800, hpos]
          _ = 400 * a ^ 4 := by ring
      have hfactor : 0 ≤ (K_h + 100) * M_strip ^ 2 := by positivity
      calc 720 * (K_h + 100) * a ^ 3 * M_strip ^ 2
          = (720 * a ^ 3) * ((K_h + 100) * M_strip ^ 2) := by ring
        _ ≤ (400 * a ^ 4) * ((K_h + 100) * M_strip ^ 2) :=
            mul_le_mul_of_nonneg_right ha_cmp hfactor
        _ = 400 * (K_h + 100) * a ^ 4 * M_strip ^ 2 := by ring
    exact hconst.trans (h1.trans h2)
  -- Region 3: Hot half-line `(x_h, ∞)`
  have hpoly4_int : IntegrableOn (fun x : ℝ => (1 + x) ^ 4 * gw a x) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw a x ≤ 400 := by
    have hcont : Continuous (fun x : ℝ => (1 + x) ^ 4 * gw a x) :=
      ((continuous_const.add continuous_id).pow 4).mul (continuous_gw a)
    have h1 : IntegrableOn (fun x : ℝ => (1 + x) ^ 4 * gw a x) (Ioc 0 1) :=
      hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hexp : IntegrableOn (fun x : ℝ => (384 : ℝ) * exp (-x)) (Ioi 1) := by
      have h := (integrableOn_exp_mul_Ioi (a := -(1 : ℝ)) (by norm_num) (1 : ℝ)).const_mul 384
      exact IntegrableOn.congr_fun h (fun x _ => by congr 2; ring) measurableSet_Ioi
    have hpt : ∀ x ∈ Ioi (1 : ℝ), (1 + x) ^ 4 * gw a x ≤ 384 * exp (-x) := by
      intro x hx
      have hx1 : 1 < x := hx
      have h1x : (1 + x) ^ 4 ≤ 16 * x ^ 4 := by
        have : 1 + x ≤ 2 * x := by linarith only [hx1]
        calc (1 + x) ^ 4 ≤ (2 * x) ^ 4 := pow_le_pow_left₀ (by linarith only [hx1]) this 4
          _ = 16 * x ^ 4 := by ring
      have hx4 : x ^ 4 ≤ 24 * exp x := by
        have h := Real.pow_div_factorial_le_exp x (by linarith only [hx1]) 4
        norm_num [Nat.factorial] at h; linarith only [h]
      have hgw : gw a x ≤ exp (-(2 * x)) := by
        unfold gw; apply exp_le_exp.mpr
        have : x ≤ x ^ 2 := by nlinarith only [hx1]
        nlinarith only [ha800, this, hx1]
      calc (1 + x) ^ 4 * gw a x ≤ (16 * (24 * exp x)) * exp (-(2 * x)) :=
            mul_le_mul (h1x.trans (by linarith only [hx4])) hgw (gw_pos a x).le (by positivity)
        _ = 384 * (exp x * exp (-(2 * x))) := by ring
        _ = 384 * exp (-x) := by rw [← exp_add]; congr 2; ring
    have h2 : IntegrableOn (fun x : ℝ => (1 + x) ^ 4 * gw a x) (Ioi 1) :=
      hexp.mono' hcont.aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (by linarith only [mem_Ioi.mp hx]) 4)
            (gw_pos a x).le)]
          exact hpt x hx))
    have hu : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := Ioc_union_Ioi_eq_Ioi zero_le_one
    have hall : IntegrableOn (fun x : ℝ => (1 + x) ^ 4 * gw a x) (Ioi 0) := by
      rw [← hu]; exact h1.union h2
    refine ⟨hall, ?_⟩
    rw [← hu, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h1 h2]
    have hb1 : ∫ x in Ioc (0 : ℝ) 1, (1 + x) ^ 4 * gw a x ≤ 16 := by
      have hle := setIntegral_mono_on h1 (integrableOn_const (C := (16 : ℝ)) measure_Ioc_lt_top.ne)
        measurableSet_Ioc fun x hx => by
          have hg1 : gw a x ≤ 1 := by
            unfold gw; exact exp_le_one_iff.mpr (by have := sq_nonneg x; nlinarith only [ha, this])
          have hp : (1 + x) ^ 4 ≤ 16 := by
            calc (1 + x) ^ 4 ≤ (2 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith only [hx.1]) (by linarith only [hx.2]) 4
              _ = 16 := by norm_num
          exact (mul_le_of_le_one_right (by positivity) hg1).trans hp
      rw [setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one, sub_zero, smul_eq_mul] at hle
      linarith only [hle]
    have hb2 : ∫ x in Ioi (1 : ℝ), (1 + x) ^ 4 * gw a x ≤ 384 := by
      have hle := setIntegral_mono_on h2 hexp measurableSet_Ioi hpt
      have hval : ∫ x in Ioi (1 : ℝ), (384 : ℝ) * exp (-x) = 384 * exp (-1) := by
        have e : (fun x : ℝ => (384 : ℝ) * exp (-x)) = fun x => 384 * exp (-(1 : ℝ) * x) :=
          funext fun x => by congr 2; ring
        rw [e, integral_const_mul, integral_exp_mul_Ioi (by norm_num : -(1 : ℝ) < 0), mul_one]
        ring
      have he1 : exp (-1 : ℝ) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
      linarith only [hle, hval, he1]
    linarith only [hb1, hb2]
  have hI3_dom : ∀ x ∈ Ioi x_h,
      ‖gw a x * ‖Bφ x‖ ^ 2‖ ≤ 10 ^ 14 * C_h ^ 2 * ((1 + x) ^ 4 * gw a x) := by
    intro x hx
    have hx_ge : x_h ≤ x := (mem_Ioi.mp hx).le
    have hx1 : 1 ≤ x := hxh1.trans hx_ge
    have hx0 : 0 ≤ x := by linarith only [hx1]
    have h1x : 1 ≤ 1 + x := by linarith only [hx0]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gw_pos a x).le (sq_nonneg _))]
    have hE0 := (Hs.hE x hx0).1
    have hE_le : E x ≤ Ps ^ 2 := (Hs.hE x hx0).2.trans (by nlinarith only [hν2, pow_pos hPs0 2])
    have hsqE : Real.sqrt (E x) ≤ Ps := by
      calc Real.sqrt (E x) ≤ Real.sqrt (Ps ^ 2) := Real.sqrt_le_sqrt hE_le
        _ = Ps := Real.sqrt_sq hPs0.le
    have hc0 := innerC0_bounds
    have hc2 : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith only [hc0.1], by linarith only [hc0.2]⟩
    have hw_hot : |wdot x| ≤ 3000 := by
      have h1 := hwdot_bd x hx0
      have hPx0 : 0 ≤ P * (x - 1) := mul_nonneg hP0.le (by linarith only [hx1])
      have hle2 : max 0 (-(innerC0 + P * (x - 1))) ≤ 2 :=
        max_le zero_le_two (by linarith only [hc0.1, hPx0])
      linarith only [h1, hle2]
    have hr_hot : |rlog x| ≤ 160000 * Ps * (1 + x) := by
      have hη : |innerC0 + P * (x - 1)| ≤ 2 * Ps * (1 + x) := by
        have hPx0 : 0 ≤ P * (x - 1) := mul_nonneg hP0.le (by linarith only [hx1])
        have h1 : P * (x - 1) ≤ Ps * (1 + x) :=
          mul_le_mul hP_le_Ps (by linarith only [hx1]) (by linarith only [hx1]) hPs0.le
        have h2 : |innerC0| ≤ Ps * (1 + x) := by nlinarith only [hc2, hPs_l, hx1]
        calc |innerC0 + P * (x - 1)| ≤ |innerC0| + |P * (x - 1)| := abs_add_le _ _
          _ = |innerC0| + P * (x - 1) := by rw [abs_of_nonneg hPx0]
          _ ≤ Ps * (1 + x) + Ps * (1 + x) := add_le_add h2 h1
          _ = 2 * Ps * (1 + x) := by ring
      have h1 := hrlog_bd x hx0
      have h2 : 1 + 2 * Ps * (1 + x) ≤ 3 * Ps * (1 + x) := by nlinarith only [hPs_l, h1x]
      linarith only [h1, hη, h2]
    obtain ⟨hv_hot, hu_hot⟩ := hφ_hot x hx_ge
    -- Term 1: `√E |wdot| ‖u‖ ≤ 3000 C_h (1 + x)^2`
    have ht1 : Real.sqrt (E x) * (|wdot x| * ‖u x‖) ≤ 3000 * C_h * (1 + x) ^ 2 := by
      have hpow : (1 + x) ^ (1 / 2 : ℝ) ≤ (1 + x) ^ 2 := by
        rw [← Real.rpow_natCast (1 + x) 2]
        exact Real.rpow_le_rpow_of_exponent_le h1x (by norm_num)
      have hPs3 : Ps * Ps ^ (-(4 : ℝ)) ≤ 1 := by
        rw [← rpow_one_add' hPs0.le (by norm_num : (1 : ℝ) + -4 ≠ 0)]
        exact rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num)
      calc Real.sqrt (E x) * (|wdot x| * ‖u x‖)
          ≤ Ps * (3000 * (C_h * Ps ^ (-(4 : ℝ)) * (1 + x) ^ (1 / 2 : ℝ))) :=
            mul_le_mul hsqE (mul_le_mul hw_hot hu_hot (norm_nonneg _) (by norm_num))
              (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hPs0.le
        _ = (Ps * Ps ^ (-(4 : ℝ))) * (3000 * C_h * (1 + x) ^ (1 / 2 : ℝ)) := by ring
        _ ≤ 1 * (3000 * C_h * (1 + x) ^ 2) :=
            mul_le_mul hPs3 (mul_le_mul_of_nonneg_left hpow (by positivity))
              (by positivity) zero_le_one
        _ = 3000 * C_h * (1 + x) ^ 2 := one_mul _
    -- Term 2: `√E f |rlog| ‖v‖ ≤ 8 * 10^6 * C_h * (1 + x)^2` (split at `x = 2`)
    have ht2 : Real.sqrt (E x) * (f x * |rlog x| * ‖v x‖) ≤ 8 * 10 ^ 6 * C_h * (1 + x) ^ 2 := by
      have hf0 := (Hs.henv x hx0).1.le
      have hpow54 : (1 + x) * (1 + x) ^ (1 / 4 : ℝ) ≤ (1 + x) ^ 2 := by
        have h14 : (1 + x) ^ (1 / 4 : ℝ) ≤ 1 + x := by
          conv_rhs => rw [← Real.rpow_one (1 + x)]
          exact Real.rpow_le_rpow_of_exponent_le h1x (by norm_num)
        calc (1 + x) * (1 + x) ^ (1 / 4 : ℝ) ≤ (1 + x) * (1 + x) :=
              mul_le_mul_of_nonneg_left h14 (by linarith only [h1x])
          _ = (1 + x) ^ 2 := (sq _).symm
      rcases le_or_gt x 2 with hx2 | hx2
      · -- Subcase `x ∈ [x_h, 2]` via `Hs.hH3iii`
        have hη_ge : 300 * log Ps ≤ innerC0 + Ps * (x - 1) := by
          have h1 : x_h ≤ x := hx_ge
          simp only [x_h, xof] at h1
          have h2 := mul_le_mul_of_nonneg_left (show (K_h * log Ps - innerC0) / Ps ≤ x - 1 by
            linarith only [h1]) hPs0.le
          rw [mul_div_cancel₀ _ hPs0.ne'] at h2
          have h3 : 300 * log Ps ≤ K_h * log Ps :=
            mul_le_mul_of_nonneg_right hKh300 hlogPs0
          linarith only [h2, h3]
        have h20 : 20 ≤ innerC0 + Ps * (x - 1) := by
          have h1 : (1 : ℝ) ≤ log Ps := by
            rw [Real.le_log_iff_exp_le hPs0]
            exact (Real.exp_one_lt_d9.trans (by norm_num)).le.trans hPs_l
          linarith only [hη_ge, h1]
        have hf_bd : f x ≤ 50 * Ps ^ (-(6 : ℝ)) := by
          have hH3 := Hs.hH3iii x h20 hx2
          have hexp : exp (-((innerC0 + Ps * (x - 1) - 20) / 50)) ≤ exp (2 / 5) * Ps ^ (-(6 : ℝ)) := by
            have he1 : exp (2 / 5) * Ps ^ (-(6 : ℝ)) = exp (2 / 5 + -(6 * log Ps)) := by
              rw [exp_add, rpow_def_of_pos hPs0]; congr 2; ring
            rw [he1]
            exact exp_le_exp.mpr (by linarith only [hη_ge])
          have he25 : 23 * exp (2 / 5 : ℝ) ≤ 50 := by
            have h1 : exp (2 / 5 : ℝ) ≤ exp (1 : ℝ) := exp_le_exp.mpr (by norm_num)
            have h2 : exp (1 : ℝ) ≤ 2.72 := (Real.exp_one_lt_d9.trans (by norm_num)).le
            -- `23 * 2.72 = 62.56`; use sharper `exp(2/5) ≤ 2` via `exp(2/5)^2 = exp(4/5) < exp(1) < 3 < 4`!
            have hsq : exp (2 / 5 : ℝ) ^ 2 ≤ 4 := by
              rw [← Real.exp_nat_mul]; norm_num
              exact (exp_le_exp.mpr (by norm_num : (4 / 5 : ℝ) ≤ 1)).trans (h2.trans (by norm_num))
            have hle2 : exp (2 / 5 : ℝ) ≤ 2 := by
              have : exp (2 / 5 : ℝ) ^ 2 ≤ 2 ^ 2 := by norm_num; exact hsq
              exact (sq_le_sq₀ (exp_pos _).le zero_le_two).mp this
            linarith only [hle2]
          calc f x ≤ 23 * (exp (2 / 5) * Ps ^ (-(6 : ℝ))) :=
                hH3.trans (mul_le_mul_of_nonneg_left hexp (by norm_num))
            _ = (23 * exp (2 / 5)) * Ps ^ (-(6 : ℝ)) := by ring
            _ ≤ 50 * Ps ^ (-(6 : ℝ)) := mul_le_mul_of_nonneg_right he25 (rpow_nonneg hPs0.le _)
        have hPs4 : Ps * Ps ^ (-(6 : ℝ)) * Ps ≤ 1 := by
          have : Ps * Ps ^ (-(6 : ℝ)) * Ps = Ps ^ (-(4 : ℝ)) := by
            calc Ps * Ps ^ (-(6 : ℝ)) * Ps = Ps ^ (-(6 : ℝ)) * (Ps ^ (1 : ℝ) * Ps ^ (1 : ℝ)) := by
                  rw [Real.rpow_one]; ring
              _ = Ps ^ (-(4 : ℝ)) := by
                  rw [← Real.rpow_add hPs0, ← Real.rpow_add hPs0]; norm_num
          rw [this]
          exact rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num)
        calc Real.sqrt (E x) * (f x * |rlog x| * ‖v x‖)
            ≤ Ps * ((50 * Ps ^ (-(6 : ℝ))) * (160000 * Ps * (1 + x)) * (C_h * (1 + x) ^ (1 / 4 : ℝ))) :=
              mul_le_mul hsqE
                (mul_le_mul (mul_le_mul hf_bd hr_hot (abs_nonneg _) (by positivity))
                  hv_hot (norm_nonneg _) (by positivity))
                (by positivity) hPs0.le
          _ = (Ps * Ps ^ (-(6 : ℝ)) * Ps) * (8 * 10 ^ 6 * C_h * ((1 + x) * (1 + x) ^ (1 / 4 : ℝ))) := by ring
          _ ≤ 1 * (8 * 10 ^ 6 * C_h * (1 + x) ^ 2) :=
              mul_le_mul hPs4 (mul_le_mul_of_nonneg_left hpow54 (by positivity))
                (by positivity) zero_le_one
          _ = 8 * 10 ^ 6 * C_h * (1 + x) ^ 2 := one_mul _
      · -- Subcase `x > 2` via `Hs.hH3ii` + `Hs.hH3iv`
        have hElo : Ps / (20 * (1 + x)) ≤ Real.sqrt (E x) := by
          have h1 := (Hs.hH3ii x hx2.le).1
          have hsq : (Ps / (20 * (1 + x))) ^ 2 = Ps ^ 2 / (400 * (1 + x) ^ 2) := by
            rw [div_pow]; ring
          rw [← hsq] at h1
          calc Ps / (20 * (1 + x)) = Real.sqrt ((Ps / (20 * (1 + x))) ^ 2) :=
                (Real.sqrt_sq (by positivity)).symm
            _ ≤ Real.sqrt (E x) := Real.sqrt_le_sqrt h1
        have hsqE_pos : 0 < Real.sqrt (E x) := lt_of_lt_of_le (by positivity) hElo
        have hEf : E x * f x ≤ 1 / (1 + x) :=
          (Hs.hH3iv x hx2.le).trans (div_le_div_of_nonneg_right hExp_hot (by linarith only [h1x]))
        have hsqEf : Real.sqrt (E x) * f x ≤ 20 / Ps := by
          have h1 : Real.sqrt (E x) * (Real.sqrt (E x) * f x) = E x * f x := by
            rw [← mul_assoc, Real.mul_self_sqrt hE0]
          have h2 : Ps / (20 * (1 + x)) * (Real.sqrt (E x) * f x) ≤ 1 / (1 + x) := by
            calc Ps / (20 * (1 + x)) * (Real.sqrt (E x) * f x)
                ≤ Real.sqrt (E x) * (Real.sqrt (E x) * f x) :=
                  mul_le_mul_of_nonneg_right hElo (mul_nonneg hsqE_pos.le hf0)
              _ = E x * f x := h1
              _ ≤ 1 / (1 + x) := hEf
          rw [le_div_iff₀ hPs0]
          have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 20 * (1 + x) by positivity)
          have h1x_ne : (1 + x : ℝ) ≠ 0 := by linarith only [h1x]
          have hL : 20 * (1 + x) * (Ps / (20 * (1 + x)) * (Real.sqrt (E x) * f x)) =
              Real.sqrt (E x) * f x * Ps := by field_simp [h1x_ne]
          have hR : 20 * (1 + x) * (1 / (1 + x)) = 20 := by field_simp [h1x_ne]
          linarith only [h3, hL, hR]
        calc Real.sqrt (E x) * (f x * |rlog x| * ‖v x‖)
            = (Real.sqrt (E x) * f x) * |rlog x| * ‖v x‖ := by ring
          _ ≤ (20 / Ps) * (160000 * Ps * (1 + x)) * (C_h * (1 + x) ^ (1 / 4 : ℝ)) :=
              mul_le_mul (mul_le_mul hsqEf hr_hot (abs_nonneg _) (by positivity))
                hv_hot (norm_nonneg _) (by positivity)
          _ = 3200000 * C_h * ((1 + x) * (1 + x) ^ (1 / 4 : ℝ)) := by field_simp; ring
          _ ≤ 8 * 10 ^ 6 * C_h * (1 + x) ^ 2 := by
              have h1 := mul_le_mul_of_nonneg_left hpow54 (show 0 ≤ 3200000 * C_h by positivity)
              have h2 : 3200000 * C_h * (1 + x) ^ 2 ≤ 8 * 10 ^ 6 * C_h * (1 + x) ^ 2 := by
                have : 0 ≤ C_h * (1 + x) ^ 2 := by positivity
                linarith only [this]
              exact h1.trans h2
    have hB_pt : ‖Bφ x‖ ≤ 10 ^ 7 * C_h * (1 + x) ^ 2 := by
      have h1 : ‖Bφ x‖ ≤ Real.sqrt (E x) * (|wdot x| * ‖u x‖ + f x * |rlog x| * ‖v x‖) := by
        simp only [Bφ, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _)]
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (Real.sqrt_nonneg _)
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Hs.henv x hx0).1.le]
        exact le_of_eq (by ring)
      have h2 : Real.sqrt (E x) * (|wdot x| * ‖u x‖ + f x * |rlog x| * ‖v x‖) =
          Real.sqrt (E x) * (|wdot x| * ‖u x‖) + Real.sqrt (E x) * (f x * |rlog x| * ‖v x‖) := by ring
      have hnn : 0 ≤ C_h * (1 + x) ^ 2 := by positivity
      linarith only [h1, h2, ht1, ht2, hnn]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hB_pt 2
    calc gw a x * ‖Bφ x‖ ^ 2 ≤ gw a x * (10 ^ 7 * C_h * (1 + x) ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (gw_pos a x).le
      _ = 10 ^ 14 * C_h ^ 2 * ((1 + x) ^ 4 * gw a x) := by ring
  have hI3 : IntegrableOn (fun x => gw a x * ‖Bφ x‖ ^ 2) (Ioi x_h) :=
    ((hpoly4_int.1.mono_set (Ioi_subset_Ioi (by linarith only [hxh1]))).const_mul (10 ^ 14 * C_h ^ 2)).mono'
      ((((continuous_gw a).continuousOn.mul (hBφ_cont.norm.pow 2)).mono (t := Ioi x_h) fun _ hx =>
        show (0 : ℝ) ≤ _ by linarith only [hxh1, mem_Ioi.mp hx]).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hI3_dom))
  have hI3_le : ∫ x in Ioi x_h, gw a x * ‖Bφ x‖ ^ 2 ≤ (2 * 10 ^ 8 * C_h) ^ 2 := by
    have hmono := setIntegral_mono_on hI3
      ((hpoly4_int.1.mono_set (Ioi_subset_Ioi (by linarith only [hxh1]))).const_mul (10 ^ 14 * C_h ^ 2))
      measurableSet_Ioi fun x hx => (Real.le_norm_self _).trans (hI3_dom x hx)
    rw [integral_const_mul] at hmono
    have hsub' := setIntegral_mono_set hpoly4_int.1
      (ae_of_all _ fun x => mul_nonneg (by positivity : 0 ≤ (1 + x) ^ 4) (gw_pos a x).le)
      (Eventually.of_forall (Ioi_subset_Ioi (by linarith only [hxh1])))
    have hle := hmono.trans (mul_le_mul_of_nonneg_left (hsub'.trans hpoly4_int.2) (by positivity))
    have hnum : 10 ^ 14 * C_h ^ 2 * 400 = (2 * 10 ^ 8 * C_h) ^ 2 := by ring
    linarith only [hle, hnum]
  -- Combine all three regions on `Ioi 0`
  have hu1 : Ioc 0 x_c ∪ Ioc x_c x_h = Ioc 0 x_h := Ioc_union_Ioc_eq_Ioc hxc0 hxc_le_xh
  have hu2 : Ioc 0 x_h ∪ Ioi x_h = Ioi 0 := Ioc_union_Ioi_eq_Ioi (by linarith only [hxh1])
  have hI12 : IntegrableOn (fun x => gw a x * ‖Bφ x‖ ^ 2) (Ioc 0 x_h) := by
    rw [← hu1]; exact hI1_bd.1.union hI2_bd.1
  have hI_all : IntegrableOn (fun x => gw a x * ‖Bφ x‖ ^ 2) (Ioi 0) := by
    rw [← hu2]; exact hI12.union hI3
  have hI_ou : Integrable (fun x => ‖Bφ x‖ ^ 2) (ouMeasure a) := by
    unfold ouMeasure
    rw [integrable_withDensity_iff (continuous_ouW a).measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine hI_all.congr_fun (fun x _ => ?_) measurableSet_Ioi
    rw [ouW_eq_gw, ENNReal.toReal_ofReal (gw_pos a x).le]; ring
  have hmeas : AEStronglyMeasurable Bφ (ouMeasure a) := by
    have h1 : AEStronglyMeasurable Bφ (volume.restrict (Ioi 0)) :=
      (hBφ_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
    exact h1.mono_ac (ouMeasure_ac' a)
  have hmem : MemLp Bφ 2 (ouMeasure a) :=
    (memLp_two_iff_integrable_sq_norm hmeas).mpr hI_ou
  refine ⟨hmem, ?_⟩
  have hsq_eq : ‖hmem.toLp Bφ‖ ^ 2 = ∫ x in Ioi (0 : ℝ), gw a x * ‖Bφ x‖ ^ 2 := by
    rw [norm_sq_eq_integral, integral_ouMeasure]
    refine integral_congr_ae ?_
    filter_upwards [(ouMeasure_ac a).ae_le hmem.coeFn_toLp] with x hx
    rw [smul_eq_mul, ouW_eq_gw, hx]
  have hsum_sq : ∫ x in Ioi (0 : ℝ), gw a x * ‖Bφ x‖ ^ 2 ≤ B_tot ^ 2 := by
    rw [← hu2, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hI12 hI3,
      ← hu1, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hI1_bd.1 hI2_bd.1]
    have hA0 : 0 ≤ 320000 * N_col := by positivity
    have hB0 : 0 ≤ 20 * √(K_h + 100) * a ^ 2 * M_strip := by
      have : 0 ≤ M_strip := by
        have : 0 ≤ 5 + K_h * a := by positivity
        have : 0 ≤ 30 + 101 * a := by positivity
        positivity
      positivity
    have hC0 : 0 ≤ 2 * 10 ^ 8 * C_h := by positivity
    have hcross : (320000 * N_col) ^ 2 + (20 * √(K_h + 100) * a ^ 2 * M_strip) ^ 2 +
        (2 * 10 ^ 8 * C_h) ^ 2 ≤ B_tot ^ 2 := by
      simp only [B_tot]
      nlinarith only [mul_nonneg hA0 hB0, mul_nonneg hA0 hC0, mul_nonneg hB0 hC0]
    linarith only [hI1_bd.2, hI2_bd.2, hI3_le, hcross]
  have hBtot0 : 0 ≤ B_tot := by
    have : 0 ≤ M_strip := by
      have : 0 ≤ 5 + K_h * a := by positivity
      have : 0 ≤ 30 + 101 * a := by positivity
      positivity
    positivity
  rw [← hsq_eq] at hsum_sq
  exact (sq_le_sq₀ (norm_nonneg _) hBtot0).mp hsum_sq

set_option maxHeartbeats 1200000 in
/-- **Lemma `ampparamv4:reaction` for the constructed family (`ColdFamily K K'`)** (paper lines
14923–15000, equations `ampparamv4:reactionfactor`, `ampparamv4:reactionbound`):

For every fixed `ν ∈ [1/2, 1)`, `N₀ ≥ pocketN0`, and `0 < r ≤ 1/4`, there exist `C_R ≥ 0` and `β₀`
such that for all `β ≥ β₀`, for BOTH actual normalized central columns `φS` and `φA`:
1. The reaction-derivative factor `ℬ_β φ_i(x) = √E { ẇ u_i + f (ṙ / r) v_i } = √E { ẇ (u_i + f v_i) + ḟ v_i }`
   is continuous on `[0, ∞)` and belongs to `L²(ouMeasure a)` over the full half-line;
2. `‖ℬ_β φS‖_{L²(m)} ≤ C_R * (a + 1)^26` and `‖ℬ_β φA‖_{L²(m)} ≤ C_R * (a + 1)^26`. -/
theorem ampparamv4_reaction_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {ν N₀ r : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4) :
    ∃ (C_R : ℝ), 0 ≤ C_R ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile)
        (R : ℂ → ((Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
          (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))))
        (Ps lamS lamA : ℝ)
        (φS φA : (ouDomain ha).prod (ouDomain ha))
        (ψA : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ)
        (hmemS : MemLp (reactionDerivFactor K K' ν β
          (ouRep ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1)
          (ouRep ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2)) 2
          (ouMeasure (mZero K K' β ν).2.2.2.1))
        (hmemA : MemLp (reactionDerivFactor K K' ν β
          (ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1)
          (ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2)) 2
          (ouMeasure (mZero K K' β ν).2.2.2.1)),
        Pr.E = profE K K' β ν (mZero K K' β ν) ∧
        Pr.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        (∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        0 < Ps ∧ lamS < 0 ∧ |lamS| ≤ 1 ∧
        |lamA| < 2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2) ∧
        coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
          (Pr.Rm (ν := ν) (by linarith)) φS = (lamS : ℂ) •
          (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ∧
        ‖(φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ = 1 ∧
        star (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = φS ∧
        coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
          (Pr.Rm (ν := ν) (by linarith)) φA = (lamA : ℂ) •
          (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ∧
        ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 0 = 1 ∧
        star (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = φA ∧
        ψA (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = 1 ∧
        (∀ x ≥ 0, reactionDerivFactor K K' ν β
          (ouRep ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1)
          (ouRep ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2) x =
          ((Real.sqrt (refE K K' ν β x) : ℝ) : ℂ) *
            (((β * deriv (fun t => refW K K' ν t x) β : ℝ) : ℂ) *
                (ouRep ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                  Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x +
                  ((refF K K' ν β x : ℝ) : ℂ) *
                    ouRep ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 x) +
              ((β * deriv (fun t => refF K K' ν t x) β : ℝ) : ℂ) *
                ouRep ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                  Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 x)) ∧
        ‖hmemS.toLp _‖ ≤ C_R * ((mZero K K' β ν).2.2.2.1 + 1) ^ 26 ∧
        ‖hmemA.toLp _‖ ≤ C_R * ((mZero K K' β ν).2.2.2.1 + 1) ^ 26 := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨K_h, C_h, N_mode, _, _, KN, Cq, hKh300, _, hCh0, hNmode0, _, _, hKN0, hCq0, β₁, hhot⟩ :=
    centralspacev4_hot_family hF hν1 hν2 hN₀ hr0 hr (K_strip := 300) (by norm_num)
      (Hexp := 4) (by norm_num) (q := 0) le_rfl
  obtain ⟨β₂, hasm⟩ := assemblev3_theorem hF
  obtain ⟨β₃, hcore⟩ := core_facts hF
  obtain ⟨A₀, hA₀⟩ := variation_scale_thresholds hν1 hν2 (C₁ := Cq) (C₂ := 0) (C₃ := 0)
    hCq0.le le_rfl le_rfl
  -- Additional scale threshold for `Cq * a^6 * (1 + 100 a) / exp(a/3) ≤ 1` and `Cq * exp(-94 a / 3) ≤ 1`
  have hlim1 : ∀ᶠ a in atTop, Cq * a ^ 6 * (1 + 100 * a) * exp (-(a / 3)) ≤ 1 := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (7 : ℝ) (1 / 3) (by norm_num)).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / (Cq * 101 + 1) by positivity))
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with a ha_ev ha1
    have h1 : 1 + 100 * a ≤ 101 * a := by linarith only [ha1]
    have hp : a ^ 6 * (101 * a) = 101 * a ^ (7 : ℝ) := by
      rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    have h2 : Cq * a ^ 6 * (1 + 100 * a) * exp (-(a / 3)) ≤
        (Cq * 101) * (a ^ (7 : ℝ) * exp (-(1 / 3 : ℝ) * a)) := by
      have he : -(a / 3) = -(1 / 3 : ℝ) * a := by ring
      rw [he]
      calc Cq * a ^ 6 * (1 + 100 * a) * exp (-(1 / 3 : ℝ) * a)
          ≤ Cq * (a ^ 6 * (101 * a)) * exp (-(1 / 3 : ℝ) * a) := by
            have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Cq * a ^ 6)
            exact mul_le_mul_of_nonneg_right (by linarith only [this]) (exp_pos _).le
        _ = (Cq * 101) * (a ^ (7 : ℝ) * exp (-(1 / 3 : ℝ) * a)) := by rw [hp]; ring
    have h3 : (Cq * 101) * (a ^ (7 : ℝ) * exp (-(1 / 3 : ℝ) * a)) ≤ 1 := by
      have hpos : 0 < Cq * 101 + 1 := by positivity
      calc (Cq * 101) * (a ^ (7 : ℝ) * exp (-(1 / 3 : ℝ) * a))
          ≤ (Cq * 101) * (1 / (Cq * 101 + 1)) := mul_le_mul_of_nonneg_left ha_ev.le (by positivity)
        _ ≤ (Cq * 101 + 1) * (1 / (Cq * 101 + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith only) (by positivity)
        _ = 1 := by field_simp
    exact h2.trans h3
  have hlim2 : ∀ᶠ a in atTop, Cq * exp (-(94 * (a / 3))) ≤ 1 := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (0 : ℝ) (94 / 3) (by norm_num)).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / (Cq + 1) by positivity))
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with a ha_ev _
    simp only [Real.rpow_zero, one_mul] at ha_ev
    have he : -(94 * (a / 3)) = -(94 / 3 : ℝ) * a := by ring
    rw [he]
    calc Cq * exp (-(94 / 3 : ℝ) * a) ≤ Cq * (1 / (Cq + 1)) :=
          mul_le_mul_of_nonneg_left ha_ev.le hCq0.le
      _ ≤ (Cq + 1) * (1 / (Cq + 1)) := mul_le_mul_of_nonneg_right (by linarith only) (by positivity)
      _ = 1 := by field_simp
  obtain ⟨A₁, hA₁⟩ := eventually_atTop.mp (hlim1.and hlim2)
  set C_R : ℝ := 320000 * (1 + KN) +
    20 * √(K_h + 100) * (51000 * (5 + K_h) * 131 * N_mode) + 2 * 10 ^ 8 * C_h
  have hCR0 : 0 ≤ C_R := by positivity
  refine ⟨C_R, hCR0, max (max β₁ (β₂ + 1)) (max β₃ (exp (max (max A₀ A₁) 800))), fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβ₁, hβ₂⟩, hβ₃, hβe⟩ := hβ
  have hβ0 : 0 < β := lt_of_lt_of_le (exp_pos _) hβe
  have hβ₂_lt : β₂ < β := by linarith only [hβ₂]
  obtain ⟨ha, Pr, R, Ps, lamS, lamA, φS, φA, ψA, hPE, hPμ, hPF, _, _, ha800, hPs0, hDir, _,
    hlamS0, hlamS1, _, hφS_eig, hφS_norm, hφS_star, _, _, hlamA_lt, _, _, hφA_eig, hφA0, _, hφA_norm,
    hφA_star, hψA1, _, _, hS_loc, hA_loc, _, _, _, _, hxh1, hxh2, hS_hot, hA_hot, _, _⟩ :=
    hhot β hβ₁
  obtain ⟨_, _, _, _, hRBcf, hFW_Icc, hFW_pt, hasm_all⟩ := hasm ν hνI
  obtain ⟨_, _, _, _, hf_pos, _, hFW_sm, _, _, _, _, _, ⟨ξm, hξm0, hξm_max, _, _, _, _, hPF_eta, _⟩,
    hRval_at⟩ := hasm_all β hβ₂_lt.le
  obtain ⟨-, hla, -, -, -, -, -, -, -⟩ := hcore β hβ₃ ν hνI
  have ha_need : max (max A₀ A₁) 800 ≤ (mZero K K' β ν).2.2.2.1 :=
    ((Real.le_log_iff_exp_le hβ0).mpr hβe).trans hla
  have hA0_a : A₀ ≤ (mZero K K' β ν).2.2.2.1 := (le_trans (le_max_left _ _) (le_max_left _ _)).trans ha_need
  have hA1_a : A₁ ≤ (mZero K K' β ν).2.2.2.1 := (le_trans (le_max_right _ _) (le_max_left _ _)).trans ha_need
  have ha1 : 1 ≤ (mZero K K' β ν).2.2.2.1 + 1 := by linarith only [ha800]
  -- Continuity of `wdot` and `rlog` on `Ici 0` from Track P `assemblev3_theorem`
  have hWcont_all : ∀ t ≥ β₂, ContinuousOn (refW K K' ν t) (Ici 0) := fun t ht =>
    (hasm_all t ht).2.2.2.2.2.2.1.2.continuousOn
  have hRval_all : ∀ t ≥ β₂, ∀ ξ : Ici (0 : ℝ), refRBcf K K' ν t ξ = refR K K' ν t ξ := fun t ht ξ =>
    ((hasm_all t ht).2.2.2.2.2.2.2.2.2.2.2.2.2 ξ).2
  obtain ⟨hdW_cont, hdR_cont⟩ := ref_param_derivs_continuousOn hβ₂_lt hRBcf
    (fun X hX => (hFW_Icc X hX).2) hWcont_all hRval_all
  have hr_cont : ContinuousOn (refR K K' ν β) (Ici 0) := by
    unfold refR
    exact (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn (hWcont_all β hβ₂_lt.le))).mul
      hFW_sm.1.continuousOn
  have hr_pos : ∀ x ∈ Ici (0 : ℝ), refR K K' ν β x ≠ 0 := fun x hx => by
    unfold refR
    exact mul_ne_zero (mul_ne_zero (one_div_ne_zero hν0.ne') (exp_pos _).ne') (hf_pos x hx).ne'
  set wdot : ℝ → ℝ := fun x => β * deriv (fun t => refW K K' ν t x) β
  set rlog : ℝ → ℝ := fun x => β * deriv (fun t => refR K K' ν t x) β / refR K K' ν β x
  have hwdot_c : ContinuousOn wdot (Ici 0) := continuousOn_const.mul hdW_cont
  have hrlog_c : ContinuousOn rlog (Ici 0) := (continuousOn_const.mul hdR_cont).div hr_cont hr_pos
  -- Scale `P = √(2 exp (refW ξm) / ν)` satisfies `0 < P ≤ Ps`
  set P := √(2 * exp (refW K K' ν β ξm) / ν)
  have hP0 : 0 < P := Real.sqrt_pos.mpr (by positivity)
  have hP_le_Ps : P ≤ Ps := by
    have hEξ : Pr.E ξm = exp (refW K K' ν β ξm) := by
      rw [hPE]; unfold profE refW; rw [max_eq_left hξm0]
    have h1 := (hDir.hE ξm hξm0).2
    rw [hEξ] at h1
    have hsq : P ^ 2 ≤ Ps ^ 2 := by
      rw [Real.sq_sqrt (by positivity), div_le_iff₀ hν0]
      linarith only [h1]
    exact (sq_le_sq₀ hP0.le hPs0.le).mp hsq
  -- Verify `hwdot_bd` and `hrlog_bd` from `hPF_eta`
  have hwdot_bd : ∀ x ≥ 0, |wdot x| ≤ 1000 * (1 + max 0 (-(innerC0 + P * (x - 1)))) :=
    fun x hx => (hPF_eta x hx).1
  have hrlog_bd : ∀ x ≥ 0, |rlog x| ≤ 51000 * (1 + |innerC0 + P * (x - 1)|) := fun x hx => by
    have hrp : 0 < refR K K' ν β x := by
      unfold refR; exact mul_pos (mul_pos (one_div_pos.mpr hν0) (exp_pos _)) (hf_pos x hx)
    simp only [rlog, abs_div, abs_of_pos hrp]
    exact (div_le_iff₀ hrp).mpr (hPF_eta x hx).2
  -- Threshold checks for `ampparamv4_reaction_at`
  obtain ⟨hPs_xc_a, _, _, _, _⟩ := hA₀ (mZero K K' β ν).2.2.2.1 hA0_a Ps hDir.hPa.1 hDir.hPa.2
  obtain ⟨hA1_strip, hA1_cold⟩ := hA₁ _ hA1_a
  have hCq_cold : Cq * Ps ^ (-(94 : ℝ)) ≤ 1 := by
    have h1 : Ps ^ (-(94 : ℝ)) ≤ exp (-(94 * ((mZero K K' β ν).2.2.2.1 / 3))) := by
      have h := rpow_le_rpow (exp_pos _).le hDir.hPa.1 (by norm_num : (0 : ℝ) ≤ 94)
      rw [rpow_neg hPs0.le]
      have he : exp (-(94 * ((mZero K K' β ν).2.2.2.1 / 3))) =
          (exp ((mZero K K' β ν).2.2.2.1 / 3) ^ (94 : ℝ))⁻¹ := by
        rw [← Real.exp_mul, ← Real.exp_neg]; congr 1; ring
      rw [he]
      exact inv_anti₀ (rpow_pos_of_pos (exp_pos _) _) h
    exact (mul_le_mul_of_nonneg_left h1 hCq0.le).trans hA1_cold
  have hCq_strip : Cq * (mZero K K' β ν).2.2.2.1 ^ 6 * (1 + 100 * log Ps) / Ps ≤ 1 := by
    have hlogPs_le : log Ps ≤ (mZero K K' β ν).2.2.2.1 := by
      have := Real.log_le_log hPs0 hDir.hPa.2; rwa [Real.log_exp] at this
    have h1 : 1 / Ps ≤ exp (-((mZero K K' β ν).2.2.2.1 / 3)) := by
      rw [one_div, Real.exp_neg]; exact inv_anti₀ (exp_pos _) hDir.hPa.1
    calc Cq * (mZero K K' β ν).2.2.2.1 ^ 6 * (1 + 100 * log Ps) / Ps
        = Cq * (mZero K K' β ν).2.2.2.1 ^ 6 * (1 + 100 * log Ps) * (1 / Ps) := by ring
      _ ≤ Cq * (mZero K K' β ν).2.2.2.1 ^ 6 * (1 + 100 * (mZero K K' β ν).2.2.2.1) *
            exp (-((mZero K K' β ν).2.2.2.1 / 3)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hlogPs_le]) (by positivity))
            h1 (by positivity) (by positivity)
      _ ≤ 1 := hA1_strip
  have hExp_hot : exp (-(Ps / 50)) ≤ 1 := exp_le_one_iff.mpr (by linarith only [hPs0])
  -- Helper: `reactionDerivFactor` equals `Bφ` a.e. on `ouMeasure a` (actually for all `x ≥ 0`, since `Pr.E x = refE x`!)
  have hE_eq : ∀ x ≥ 0, Pr.E x = refE K K' ν β x := fun x hx => by
    rw [hPE]; unfold profE refE refW; rw [max_eq_left hx]
  -- Apply `ampparamv4_reaction_at` to `φS` and `φA`!
  have hR_S := ampparamv4_reaction_at
    (N_col := (1 + KN) * ((mZero K K' β ν).2.2.2.1 + 1) ^ 2)
    (N_mode := N_mode * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22)
    (C_h := C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22)
    ha ha800 hν1 hν2 hDir hP0 hP_le_Ps hKh300 hPs_xc_a hCq_cold hCq_strip hExp_hot
    (by positivity) (by positivity) (by positivity)
    (xi_minus_facts hDir).1 (xi_minus_le_one hDir).1 hxh1 hxh2
    hwdot_c hrlog_c hwdot_bd hrlog_bd φS
    (by
      rw [hφS_norm]
      have h1 : (1 : ℝ) ≤ 1 + KN := by linarith only [hKN0]
      have h2 : (1 : ℝ) ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ 2 := one_le_pow₀ ha1
      nlinarith only [h1, h2])
    (fun η hη => by
      have h := hS_loc η hη
      linarith only [h, norm_nonneg (ouRepD ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 (xof Ps innerC0 η) / (Ps : ℂ)),
        norm_nonneg (ouRepD ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 (xof Ps innerC0 η) / (Ps : ℂ))])
    (fun x hx => ⟨(hS_hot x hx).1, (hS_hot x hx).2.1⟩)
  have hR_A := ampparamv4_reaction_at
    (N_col := (1 + KN) * ((mZero K K' β ν).2.2.2.1 + 1) ^ 2)
    (N_mode := N_mode * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22)
    (C_h := C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22)
    ha ha800 hν1 hν2 hDir hP0 hP_le_Ps hKh300 hPs_xc_a hCq_cold hCq_strip hExp_hot
    (by positivity) (by positivity) (by positivity)
    (xi_minus_facts hDir).1 (xi_minus_le_one hDir).1 hxh1 hxh2
    hwdot_c hrlog_c hwdot_bd hrlog_bd φA
    (hφA_norm.trans (mul_le_mul_of_nonneg_right (by linarith only [hKN0]) (by positivity)))
    (fun η hη => by
      have h := hA_loc η hη
      linarith only [h, norm_nonneg (ouRepD ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 (xof Ps innerC0 η) / (Ps : ℂ)),
        norm_nonneg (ouRepD ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 (xof Ps innerC0 η) / (Ps : ℂ))])
    (fun x hx => ⟨(hA_hot x hx).1, (hA_hot x hx).2.1⟩)
  obtain ⟨hmemS_raw, hnormS_raw⟩ := hR_S
  obtain ⟨hmemA_raw, hnormA_raw⟩ := hR_A
  -- Transfer `MemLp` and `toLp` norm along `ae_eq` (`Pr.E x = refE x` on `Ioi 0`)
  have hae_pos : ∀ᵐ x ∂(ouMeasure (mZero K K' β ν).2.2.2.1), 0 < x :=
    (ouMeasure_ac' _).ae_le (ae_restrict_mem measurableSet_Ioi)
  have hae_S : (fun x => ((Real.sqrt (Pr.E x) : ℝ) : ℂ) *
      (((wdot x : ℝ) : ℂ) * ouRep ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x +
        ((asmF K K' β ν (mZero K K' β ν) x * rlog x : ℝ) : ℂ) *
          ouRep ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 x))
      =ᵐ[ouMeasure (mZero K K' β ν).2.2.2.1]
      reactionDerivFactor K K' ν β
        (ouRep ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1)
        (ouRep ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2) := by
    filter_upwards [hae_pos] with x hx
    unfold reactionDerivFactor refF; rw [hE_eq x hx.le]
  have hae_A : (fun x => ((Real.sqrt (Pr.E x) : ℝ) : ℂ) *
      (((wdot x : ℝ) : ℂ) * ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 x +
        ((asmF K K' β ν (mZero K K' β ν) x * rlog x : ℝ) : ℂ) *
          ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2 x))
      =ᵐ[ouMeasure (mZero K K' β ν).2.2.2.1]
      reactionDerivFactor K K' ν β
        (ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1)
        (ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2) := by
    filter_upwards [hae_pos] with x hx
    unfold reactionDerivFactor refF; rw [hE_eq x hx.le]
  have hmemS := hmemS_raw.ae_eq hae_S
  have hmemA := hmemA_raw.ae_eq hae_A
  have htoLpS : hmemS.toLp _ = hmemS_raw.toLp _ :=
    Lp.ext ((hmemS.coeFn_toLp.trans hae_S.symm).trans hmemS_raw.coeFn_toLp.symm)
  have htoLpA : hmemA.toLp _ = hmemA_raw.toLp _ :=
    Lp.ext ((hmemA.coeFn_toLp.trans hae_A.symm).trans hmemA_raw.coeFn_toLp.symm)
  -- Collapse polynomial bound to `C_R * (a + 1)^26`
  have hpoly_bd :
      320000 * ((1 + KN) * ((mZero K K' β ν).2.2.2.1 + 1) ^ 2) +
      20 * √(K_h + 100) * (mZero K K' β ν).2.2.2.1 ^ 2 *
        (51000 * (5 + K_h * (mZero K K' β ν).2.2.2.1) * (30 + 101 * (mZero K K' β ν).2.2.2.1) *
          (N_mode * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22)) +
      2 * 10 ^ 8 * (C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22) ≤
      C_R * ((mZero K K' β ν).2.2.2.1 + 1) ^ 26 := by
    set T := (mZero K K' β ν).2.2.2.1 + 1
    have ha_le : (mZero K K' β ν).2.2.2.1 ≤ T := le_add_of_nonneg_right zero_le_one
    have hp := fun (k : ℕ) (hk : k ≤ 26) => pow_le_pow_right₀ ha1 hk
    have h1 : 320000 * ((1 + KN) * T ^ 2) ≤ 320000 * (1 + KN) * T ^ 26 := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left (hp 2 (by norm_num)) (by positivity)
    have h2 : 20 * √(K_h + 100) * (mZero K K' β ν).2.2.2.1 ^ 2 *
        (51000 * (5 + K_h * (mZero K K' β ν).2.2.2.1) * (30 + 101 * (mZero K K' β ν).2.2.2.1) *
          (N_mode * T ^ 22)) ≤
        20 * √(K_h + 100) * (51000 * (5 + K_h) * 131 * N_mode) * T ^ 26 := by
      have ha2 : (mZero K K' β ν).2.2.2.1 ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ ha.le ha_le 2
      have hk : 5 + K_h * (mZero K K' β ν).2.2.2.1 ≤ (5 + K_h) * T := by
        have : 5 ≤ 5 * T := by linarith only [ha1]
        have : K_h * (mZero K K' β ν).2.2.2.1 ≤ K_h * T := mul_le_mul_of_nonneg_left ha_le (by linarith only [hKh300])
        linarith only [this, ‹5 ≤ 5 * T›, show (5 + K_h) * T = 5 * T + K_h * T by ring]
      have h131 : 30 + 101 * (mZero K K' β ν).2.2.2.1 ≤ 131 * T := by linarith only [ha800]
      have hprod : (mZero K K' β ν).2.2.2.1 ^ 2 * (5 + K_h * (mZero K K' β ν).2.2.2.1) *
          (30 + 101 * (mZero K K' β ν).2.2.2.1) * T ^ 22 ≤ (5 + K_h) * 131 * T ^ 26 := by
        calc (mZero K K' β ν).2.2.2.1 ^ 2 * (5 + K_h * (mZero K K' β ν).2.2.2.1) *
              (30 + 101 * (mZero K K' β ν).2.2.2.1) * T ^ 22
            ≤ T ^ 2 * ((5 + K_h) * T) * (131 * T) * T ^ 22 := by gcongr
          _ = (5 + K_h) * 131 * (T ^ 2 * T * T * T ^ 22) := by ring
          _ = (5 + K_h) * 131 * T ^ 26 := by ring
      calc 20 * √(K_h + 100) * (mZero K K' β ν).2.2.2.1 ^ 2 *
            (51000 * (5 + K_h * (mZero K K' β ν).2.2.2.1) * (30 + 101 * (mZero K K' β ν).2.2.2.1) *
              (N_mode * T ^ 22))
          = 20 * √(K_h + 100) * 51000 * N_mode *
              ((mZero K K' β ν).2.2.2.1 ^ 2 * (5 + K_h * (mZero K K' β ν).2.2.2.1) *
                (30 + 101 * (mZero K K' β ν).2.2.2.1) * T ^ 22) := by ring
        _ ≤ 20 * √(K_h + 100) * 51000 * N_mode * ((5 + K_h) * 131 * T ^ 26) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = 20 * √(K_h + 100) * (51000 * (5 + K_h) * 131 * N_mode) * T ^ 26 := by ring
    have h3 : 2 * 10 ^ 8 * (C_h * T ^ 22) ≤ 2 * 10 ^ 8 * C_h * T ^ 26 := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left (hp 22 (by norm_num)) (by positivity)
    simp only [C_R]
    linarith only [h1, h2, h3]
  have hmem_nb : Ici β₂ ∈ 𝓝 β := Ioi_mem_nhds hβ₂_lt |> Filter.mem_of_superset <| Ioi_subset_Ici_self
  refine ⟨ha, Pr, R, Ps, lamS, lamA, φS, φA, ψA, hmemS, hmemA,
    hPE, hPμ, hPF, hPs0, hlamS0, hlamS1, hlamA_lt, hφS_eig, hφS_norm, hφS_star, hφA_eig, hφA0, hφA_star, hψA1,
    fun x hx => reactionDerivFactor_eq_expanded hν0 (hf_pos x hx)
      ((hFW_pt x hx).1.contDiffAt hmem_nb |>.differentiableAt one_ne_zero)
      ((hFW_pt x hx).2.contDiffAt hmem_nb |>.differentiableAt one_ne_zero) _ _,
    by rw [htoLpS]; exact hnormS_raw.trans hpoly_bd,
    by rw [htoLpA]; exact hnormA_raw.trans hpoly_bd⟩

end AmpParamReaction

end ThermoBlowup.Wave2
