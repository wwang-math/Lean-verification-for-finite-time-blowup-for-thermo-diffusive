/-
Copyright (c) 2026. All rights reserved.

# Theorem `centralenvv4:spatial` (Polynomial dilation norm & compact physical envelope)

Proves the complete constructed-family Theorem `centralenvv4:spatial` (`paper.txt` lines
18020–18116) for BOTH actual central differentiated columns `W_s` and `W_amp` solving
`(λ_i - 𝓛) W_i = F_i = (𝓛̇ - λ̇_i) φ_i` (`i ∈ {s, amp}`):

* Equation `centralenvv4:spatialnorm`:
  `‖W_i'‖_{X²} + ‖D W_i‖_{X²} + ‖√E U_i‖_X ≤ C_sp * (a + 1)^{k_sp}`
  (together with the full energy moments `a ‖x W_i‖_{X²} ≤ C_sp * (a + 1)^{k_sp}`),
* Equation `centralenvv4:compact`:
  `∀ x ∈ [0, 3], |x U_i'(x)| + |x V_i'(x)| ≤ C_sp * (a + 1)^{k_sp} * P`
  (with `|U_i'(x)| + |V_i'(x)| ≤ C_sp * (a + 1)^{k_sp} * P` on `[0, 3]`).

The per-column spatial engines (`spatial_energy_and_dil_at` and `spatial_compact_dil_at`) are
formulated for general real solutions `W ∈ (ouDomain ha)²` of `(λ - 𝓛) W = F_ord + C_r h_B`,
so they also apply verbatim to the homogeneous central eigenfunctions `φ_s, φ_amp` (`F = 0`)
in `CentralSp11.lean` (`centralenvv4:prepared`).
-/
import ThermoBlowup.CentralSp10

open Real Set Filter Topology MeasureTheory
open scoped ComplexConjugate BoundedContinuousFunction

namespace ThermoBlowup.CentralSp

section SpatialEngine

/-! ### Section 1: Moment, `√E` norm, and profile strip/cold helpers -/

/-- Gaussian second-moment bound from `HighInverse.integral_conjRepD_sq_eq` and
`HermiteIdent.ouRep_moment_L2`: `a² ∫ m x² |u|² ≤ 4 D(u) + 2 a ‖u‖²`. -/
lemma moment_sq_le_formNormSq {a : ℝ} (ha : 0 < a) (u : ouDomain ha) :
    a ^ 2 * ∫ x : ℝ, ‖(x : ℂ) * ouRep ha (u : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2 ∂(ouMeasure a) ≤
      4 * formNormSq ha (u : Lp ℂ 2 (ouMeasure a)) + 2 * a * ‖(u : Lp ℂ 2 (ouMeasure a))‖ ^ 2 := by
  have hconj := integral_conjRepD_sq_eq ha u
  have h0 : 0 ≤ ∫ t in Ioi (0 : ℝ), ‖conjRepD ha u t‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi fun _ _ => sq_nonneg _
  have hm := (ouRep_moment_L2 ha u).2
  rw [hm]
  have he : a ^ 2 * (‖seqB u‖ ^ 2 / a) = 4 * (a / 4 * ‖seqB u‖ ^ 2) := by
    field_simp [ha.ne']
  rw [he]
  linarith only [hconj, h0]

/-- `‖Pr.SE.op u‖² = ∫ (Pr.μ - Pr.Vm.f) |u|² dm` on `ouDomain ha`. -/
lemma norm_SE_op_sq_eq {a : ℝ} (ha : 0 < a) (Pr : CoupledProfile) (u : ouDomain ha) :
    ‖Pr.SE.op (u : Lp ℂ 2 (ouMeasure a))‖ ^ 2 =
      ∫ x, (Pr.μ - Pr.Vm.f x) * ‖ouRep ha (u : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2 ∂(ouMeasure a) := by
  have h1 := norm_sq_mulOp_ouRep ha Pr.SE.meas Pr.SE.K0 Pr.SE.bound (mem_formDomain_of_ouDomain ha u)
  change ‖Pr.SE.op (u : Lp ℂ 2 (ouMeasure a))‖ ^ 2 = _ at h1
  rw [h1]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  have hse : Pr.SE.f x ^ 2 = Pr.E x := Real.sq_sqrt (Pr.hE0 x)
  have hsub : Pr.μ - Pr.Vm.f x = Pr.E x := by
    change Pr.μ - (Pr.μ - Pr.E x) = Pr.E x; ring
  rw [hse, hsub]

/-- On the strip `[x_c, x_h]` (`x_h ≤ 2`), the profile fuel obeys `f(x) ≤ 200 (a + 1)`. -/
lemma directHyp_f_strip_le {a ν μ P Cq x_h : ℝ} {E F f f' : ℝ → ℝ}
    (H : DirectHyp a ν μ P innerC0 Cq E F f f')
    (ha800 : 800 ≤ a) (hP100 : 100 ≤ P) (hlogP_le : Real.log P ≤ a + 1)
    (hCq_P : Cq * a ^ 6 * (1 + 100 * Real.log P) ≤ P)
    (hxh2 : x_h ≤ 2) :
    ∀ x ∈ Icc (xof P innerC0 (-(100 * Real.log P))) x_h, f x ≤ 200 * (a + 1) := by
  intro x hx
  have hP0 : 0 < P := by linarith only [hP100]
  have hlogP1 : 1 ≤ Real.log P := by
    rw [Real.le_log_iff_exp_le hP0]; have := Real.exp_one_lt_d9; linarith only [this, hP100]
  let η : ℝ := innerC0 + P * (x - 1)
  have hx_eq : x = 1 + (η - innerC0) / P := by simp only [η]; field_simp [hP0.ne']; ring
  have hη_lo : -(100 * Real.log P) ≤ η := by
    have h1 : xof P innerC0 (-(100 * Real.log P)) ≤ x := hx.1
    unfold xof at h1
    have h2 : (-(100 * Real.log P) - innerC0) / P ≤ x - 1 := by linarith only [h1]
    have h3 : -(100 * Real.log P) - innerC0 ≤ P * (x - 1) := by
      have := (div_le_iff₀ hP0).mp h2; linarith only [this]
    simp only [η]; linarith only [h3]
  rcases le_or_gt η 20 with hη20 | hη20
  · have hη_abs : |η| ≤ 100 * Real.log P := abs_le.mpr ⟨hη_lo, by linarith only [hη20, hlogP1]⟩
    have hH2 := H.hH2 η hη_abs
    rw [← hx_eq] at hH2
    have hE_abs0 : 0 ≤ |E x / (ν * P ^ 2) - innerQ η| := abs_nonneg _
    have herr : |f x - innerTheta η| ≤ 1 := by
      have h1 : |f x - innerTheta η| ≤ Cq * a ^ 6 / P * (1 + |η|) := by linarith only [hH2, hE_abs0]
      have h2 : Cq * a ^ 6 / P * (1 + |η|) ≤ Cq * a ^ 6 * (1 + 100 * Real.log P) / P := by
        have hCq0 : 0 ≤ Cq * a ^ 6 / P := by
          have : 0 ≤ Cq * a ^ 6 / P * (1 + |η|) := le_trans (abs_nonneg _) h1
          have h1η : 0 < 1 + |η| := by positivity
          exact nonneg_of_mul_nonneg_left this h1η
        have h3 := mul_le_mul_of_nonneg_left (show 1 + |η| ≤ 1 + 100 * Real.log P by linarith only [hη_abs]) hCq0
        have he : Cq * a ^ 6 / P * (1 + 100 * Real.log P) = Cq * a ^ 6 * (1 + 100 * Real.log P) / P := by ring
        linarith only [h3, he]
      have h3 : Cq * a ^ 6 * (1 + 100 * Real.log P) / P ≤ 1 := (div_le_one hP0).mpr hCq_P
      exact h1.trans (h2.trans h3)
    have hθ_le : innerTheta η ≤ 8 + 100 * Real.log P := by
      have hc0 := innerC0_bounds
      have hc0_abs : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith only [hc0.1], by linarith only [hc0.2]⟩
      rcases le_total η 0 with hη0 | hη0
      · have h1 := two_add_innerTheta_le hη0
        linarith only [h1, hc0_abs, hη_abs]
      · have h1 := innerTheta_le_one hη0
        linarith only [h1, hlogP1]
    have hfx_le : f x ≤ innerTheta η + 1 := by linarith only [(abs_le.mp herr).2]
    linarith only [hfx_le, hθ_le, hlogP_le, ha800]
  · have h3 := H.hH3iii x hη20.le (hx.2.trans hxh2)
    have hexp : Real.exp (-((innerC0 + P * (x - 1) - 20) / 50)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by simp only [η] at hη20; linarith only [hη20])
    have hfx_le : f x ≤ 23 := by linarith only [h3, hexp]
    linarith only [hfx_le, ha800]

/-- On the cold region `[0, x_c]`, when `Cq * P^{-97} ≤ 1`, both `E(x) ≤ 1` and `F(x) ≤ 1`. -/
lemma directHyp_EF_cold_le {a ν μ P Cq : ℝ} {E F f f' : ℝ → ℝ}
    (H : DirectHyp a ν μ P innerC0 Cq E F f f')
    (hP100 : 100 ≤ P) (hCqP : Cq * P ^ (-97 : ℝ) ≤ 1) :
    ∀ x ∈ Icc (0 : ℝ) (xof P innerC0 (-(100 * Real.log P))), E x ≤ 1 ∧ F x ≤ 1 := by
  intro x hx
  have hP0 : 0 < P := by linarith only [hP100]
  have hP1 : 1 ≤ P := by linarith only [hP100]
  have hE4 := H.hH4 x hx
  have hexp_eq : Real.exp (-(100 * Real.log P)) = P ^ (-100 : ℝ) := exp_neg_mul_log_eq_rpow hP0
  rw [hexp_eq] at hE4
  have hP2_100 : P ^ 2 * P ^ (-100 : ℝ) = P ^ (-98 : ℝ) := by
    rw [← Real.rpow_natCast P 2, ← Real.rpow_add hP0]; congr 1; norm_num
  have hE_98 : E x ≤ Cq * P ^ (-98 : ℝ) := by
    calc E x ≤ Cq * P ^ 2 * P ^ (-100 : ℝ) := hE4
      _ = Cq * (P ^ 2 * P ^ (-100 : ℝ)) := by ring
      _ = Cq * P ^ (-98 : ℝ) := by rw [hP2_100]
  have hCq0 : 0 ≤ Cq := by
    have h1 : 0 ≤ Cq * P ^ (-98 : ℝ) := (H.hE x hx.1).1.trans hE_98
    exact nonneg_of_mul_nonneg_left h1 (Real.rpow_pos_of_pos hP0 _)
  have hE_le1 : E x ≤ 1 := by
    have h98_97 : P ^ (-98 : ℝ) ≤ P ^ (-97 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
    exact hE_98.trans ((mul_le_mul_of_nonneg_left h98_97 hCq0).trans hCqP)
  have hf_le : f x ≤ P := (H.hfcold x hx).trans H.hf0
  have hF_le1 : F x ≤ 1 := by
    rw [H.hF x hx.1]
    have hP98_P : P ^ (-98 : ℝ) * P = P ^ (-97 : ℝ) := by
      calc P ^ (-98 : ℝ) * P = P ^ (-98 : ℝ) * P ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = P ^ ((-98 : ℝ) + 1) := (Real.rpow_add hP0 _ _).symm
        _ = P ^ (-97 : ℝ) := by congr 1; norm_num
    calc E x * f x ≤ (Cq * P ^ (-98 : ℝ)) * P :=
          mul_le_mul hE_98 hf_le (H.henv x hx.1).1.le (by positivity)
      _ = Cq * (P ^ (-98 : ℝ) * P) := by ring
      _ = Cq * P ^ (-97 : ℝ) := by rw [hP98_P]
      _ ≤ 1 := hCqP
  exact ⟨hE_le1, hF_le1⟩

/-- Helper: `|Re ⟨x, M.op y⟩| ≤ ∫_{Ioi 0} gw a t * |M.f t| * |u_x t| * |u_y t|`,
and the integrand is `IntegrableOn` on `Ioi 0`. -/
private lemma re_inner_mult_le_integral {a : ℝ} (ha : 0 < a) (M : Mult) (x y : ouDomain ha) :
    let gx : ℝ → ℝ := fun t => ‖ouRep ha (x : Lp ℂ 2 (ouMeasure a)) t‖
    let gy : ℝ → ℝ := fun t => ‖ouRep ha (y : Lp ℂ 2 (ouMeasure a)) t‖
    IntegrableOn (fun t => gw a t * |M.f t| * gx t * gy t) (Ioi 0) ∧
    (inner ℂ (x : Lp ℂ 2 (ouMeasure a)) (M.op (y : Lp ℂ 2 (ouMeasure a)))).re ≤
      ∫ t in Ioi (0 : ℝ), gw a t * |M.f t| * gx t * gy t := by
  intro gx gy
  have hmx := memLp_ouRep ha x
  have hmy := memLp_ouRep ha y
  have hMmy : MemLp (fun t => (M.f t : ℂ) * ouRep ha (y : Lp ℂ 2 (ouMeasure a)) t) 2 (ouMeasure a) := by
    have h1 := Lp.memLp (M.op (y : Lp ℂ 2 (ouMeasure a)))
    refine h1.ae_eq ?_
    filter_upwards [M.op_ae (y : Lp ℂ 2 (ouMeasure a)),
      (ouRep_spec ha (mem_formDomain_of_ouDomain ha y)).2.1] with t c1 c2
    rw [c1, c2]
  have hint_n : Integrable (fun t => |M.f t| * gx t * gy t) (ouMeasure a) := by
    refine (hmx.norm.integrable_mul hMmy.norm).congr ?_
    filter_upwards with t
    simp only [Pi.mul_apply, gx, gy, norm_mul, Complex.norm_real, Real.norm_eq_abs]; ring
  have hint_Ioi : IntegrableOn (fun t => gw a t * |M.f t| * gx t * gy t) (Ioi 0) := by
    refine (integrableOn_ouW_mul ha hint_n).congr_fun (fun t _ => ?_) measurableSet_Ioi
    dsimp only; rw [ouW_eq_gw a t]; ring
  refine ⟨hint_Ioi, ?_⟩
  have hin : inner ℂ (x : Lp ℂ 2 (ouMeasure a)) (M.op (y : Lp ℂ 2 (ouMeasure a))) =
      ∫ t, conj (ouRep ha (x : Lp ℂ 2 (ouMeasure a)) t) *
        ((M.f t : ℂ) * ouRep ha (y : Lp ℂ 2 (ouMeasure a)) t) ∂(ouMeasure a) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(ouRep_spec ha (mem_formDomain_of_ouDomain ha x)).2.1,
      M.op_ae (y : Lp ℂ 2 (ouMeasure a)),
      (ouRep_spec ha (mem_formDomain_of_ouDomain ha y)).2.1] with t c1 c2 c3
    rw [c1, c2, c3, RCLike.inner_apply', mul_comm]
  calc (inner ℂ (x : Lp ℂ 2 (ouMeasure a)) (M.op (y : Lp ℂ 2 (ouMeasure a)))).re
      ≤ ‖inner ℂ (x : Lp ℂ 2 (ouMeasure a)) (M.op (y : Lp ℂ 2 (ouMeasure a)))‖ := Complex.re_le_norm _
    _ = ‖∫ t, conj (ouRep ha (x : Lp ℂ 2 (ouMeasure a)) t) *
          ((M.f t : ℂ) * ouRep ha (y : Lp ℂ 2 (ouMeasure a)) t) ∂(ouMeasure a)‖ := by rw [hin]
    _ ≤ ∫ t, ‖conj (ouRep ha (x : Lp ℂ 2 (ouMeasure a)) t) *
          ((M.f t : ℂ) * ouRep ha (y : Lp ℂ 2 (ouMeasure a)) t)‖ ∂(ouMeasure a) :=
        norm_integral_le_integral_norm _
    _ = ∫ t, |M.f t| * gx t * gy t ∂(ouMeasure a) := by
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        simp only [gx, gy, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]; ring
    _ = ∫ t in Ioi (0 : ℝ), gw a t * |M.f t| * gx t * gy t := by
        rw [integral_ouMeasure]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
        rw [smul_eq_mul, ouW_eq_gw a t]; ring

set_option maxHeartbeats 800000 in
/-- **Reaction pairing bound for the real form (`paper.txt` lines 18044–18059)**: splits
`Re ⟨W1, B W2⟩ + Re ⟨W2, C W1⟩ + Re ⟨W2, R W2⟩` across cold `[0, x_c]`, strip `[x_c, x_h]`,
and hot `(x_h, ∞)` using `forcing_strip_E_int_le` and `integral_gw_poly4_le`. -/
lemma real_form_reaction_bound_at {a ν μ Ps Cq K_h H M_W M_h : ℝ} {E F f f' : ℝ → ℝ}
    (Pr : CoupledProfile) (ha : 0 < a) (ha800 : 800 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hDir : DirectHyp a ν μ Ps innerC0 Cq E F f f')
    (hPE : Pr.E = E) (hPF : ∀ x ≥ 0, Pr.F x = F x) (hEc : ContinuousOn E (Ici 0))
    (hE_pos : ∀ x ≥ 0, 0 < E x) (hPs100 : 100 ≤ Ps) (hKh100 : 100 ≤ K_h) (hH2 : 2 ≤ H)
    (hMW0 : 0 ≤ M_W) (hMh0 : 0 ≤ M_h)
    (hP_xc_pos : 0 < xof Ps innerC0 (-(100 * Real.log Ps)))
    (hP_xc_le_xh : xof Ps innerC0 (-(100 * Real.log Ps)) ≤ xof Ps innerC0 (K_h * Real.log Ps))
    (hP_xh1 : 1 ≤ xof Ps innerC0 (K_h * Real.log Ps))
    (hP_xh32 : xof Ps innerC0 (K_h * Real.log Ps) ≤ 3 / 2)
    (hlogPs_le : Real.log Ps ≤ a + 1)
    (hP_aT : 102 * a * (a + 1) ≤ Ps)
    (hCq_strip : Cq * a ^ 6 * (1 + 100 * Real.log Ps) ≤ Ps)
    (hCq_cold : Cq * Ps ^ (-97 : ℝ) ≤ 1)
    (hfh_hot : ∀ x ≥ xof Ps innerC0 (K_h * Real.log Ps), f x ≤ Ps ^ (-2 : ℝ) * (1 + x) ^ (1 / 4 : ℝ))
    (W : (ouDomain ha).prod (ouDomain ha))
    (hW_norm : ‖(W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ M_W)
    (hW_strip : ∀ x ∈ Icc (xof Ps innerC0 (-(100 * Real.log Ps))) (xof Ps innerC0 (K_h * Real.log Ps)),
      ‖ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤ M_W ∧
      ‖ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤ M_W)
    (hW_hot : ∀ x ≥ xof Ps innerC0 (K_h * Real.log Ps),
      ‖ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤
        M_h * Ps ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) ∧
      ‖ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤ M_h * (1 + x)) :
    let hν0 : 0 < ν := by linarith only [hν1]
    let W1 : ouDomain ha := ⟨(W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1,
      (Submodule.mem_prod.mp W.2).1⟩
    let W2 : ouDomain ha := ⟨(W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2,
      (Submodule.mem_prod.mp W.2).2⟩
    (inner ℂ (W1 : Lp ℂ 2 (ouMeasure a)) (Pr.Bm.op (W2 : Lp ℂ 2 (ouMeasure a)))).re +
    (inner ℂ (W2 : Lp ℂ 2 (ouMeasure a)) ((Pr.Cm hν0).op (W1 : Lp ℂ 2 (ouMeasure a)))).re +
    (inner ℂ (W2 : Lp ℂ 2 (ouMeasure a)) ((Pr.Rm hν0).op (W2 : Lp ℂ 2 (ouMeasure a)))).re ≤
      8 * M_W ^ 2 + 120000 * (K_h + 100) * (a + 1) ^ 4 * M_W ^ 2 + 4800 * M_h ^ 2 := by
  intro hν0 W1 W2
  have hPs0 : 0 < Ps := by linarith only [hPs100]
  have hPs1 : 1 ≤ Ps := by linarith only [hPs100]
  have hνi_le2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith only [hν1]
  let x_c := xof Ps innerC0 (-(100 * Real.log Ps))
  let x_h := xof Ps innerC0 (K_h * Real.log Ps)
  let gu : ℝ → ℝ := fun t => ‖ouRep ha (W1 : Lp ℂ 2 (ouMeasure a)) t‖
  let gv : ℝ → ℝ := fun t => ‖ouRep ha (W2 : Lp ℂ 2 (ouMeasure a)) t‖
  obtain ⟨hI1, hR1⟩ := re_inner_mult_le_integral ha Pr.Bm W1 W2
  obtain ⟨hI2, hR2⟩ := re_inner_mult_le_integral ha (Pr.Cm hν0) W2 W1
  obtain ⟨hI3, hR3⟩ := re_inner_mult_le_integral ha (Pr.Rm hν0) W2 W2
  -- Three global dominating integrable functions on `Ioi 0`
  have hIu2 : IntegrableOn (fun t => gw a t * gu t ^ 2) (Ioi 0) := by
    have hm := memLp_ouRep ha W1
    have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
    exact (integrableOn_ouW_mul ha hi).congr_fun (fun t _ => by dsimp only [gu]; rw [ouW_eq_gw a t]) measurableSet_Ioi
  have hIv2 : IntegrableOn (fun t => gw a t * gv t ^ 2) (Ioi 0) := by
    have hm := memLp_ouRep ha W2
    have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
    exact (integrableOn_ouW_mul ha hi).congr_fun (fun t _ => by dsimp only [gv]; rw [ouW_eq_gw a t]) measurableSet_Ioi
  have hIu2_eq : ∫ t in Ioi (0 : ℝ), gw a t * gu t ^ 2 = ‖(W1 : Lp ℂ 2 (ouMeasure a))‖ ^ 2 := by
    rw [norm_sq_eq_integral_ouRep ha (mem_formDomain_of_ouDomain ha W1), integral_ouMeasure]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by dsimp only [gu]; rw [smul_eq_mul, ouW_eq_gw a t]
  have hIv2_eq : ∫ t in Ioi (0 : ℝ), gw a t * gv t ^ 2 = ‖(W2 : Lp ℂ 2 (ouMeasure a))‖ ^ 2 := by
    rw [norm_sq_eq_integral_ouRep ha (mem_formDomain_of_ouDomain ha W2), integral_ouMeasure]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by dsimp only [gv]; rw [smul_eq_mul, ouW_eq_gw a t]
  let c_str : ℝ := 602 * (a + 1) * M_W ^ 2
  let c_hot : ℝ := 100 * M_h ^ 2
  have hcstr0 : 0 ≤ c_str := by simp only [c_str]; positivity
  have hchot0 : 0 ≤ c_hot := by simp only [c_hot]; positivity
  have hIstrip : IntegrableOn ((Icc x_c x_h).indicator (fun t => gw a t * E t)) (Ioi 0) := by
    have hcont : ContinuousOn (fun t => gw a t * E t) (Icc x_c x_h) :=
      ((continuous_gw a).continuousOn).mul (hEc.mono fun t ht => mem_Ici.mpr (le_trans hP_xc_pos.le ht.1))
    exact (integrableOn_indicator_iff (measurableSet_Icc (a := x_c) (b := x_h)).nullMeasurableSet).mpr
      (hcont.integrableOn_Icc.mono_set inter_subset_left)
  have hIstrip_le : ∫ t in Ioi (0 : ℝ), (Icc x_c x_h).indicator (fun t => gw a t * E t) t ≤
      180 * (K_h + 100) * (a + 1) ^ 3 :=
    forcing_strip_E_int_le ha ha800 hν2 hDir hPs100 hKh100 hP_xc_pos hP_xc_le_xh
      hlogPs_le hP_aT hE_pos hEc
  obtain ⟨hIpoly4, hIpoly4_le⟩ := integral_gw_poly4_le ha800
  have hI_sum : IntegrableOn (fun t =>
      gw a t * |Pr.Bm.f t| * gu t * gv t +
      gw a t * |(Pr.Cm hν0).f t| * gv t * gu t +
      gw a t * |(Pr.Rm hν0).f t| * gv t * gv t) (Ioi 0) := (hI1.add hI2).add hI3
  have hI_dom : IntegrableOn (fun t =>
      (4 * (gw a t * gu t ^ 2) + 4 * (gw a t * gv t ^ 2)) +
      c_str * (Icc x_c x_h).indicator (fun s => gw a s * E s) t +
      c_hot * (gw a t * (1 + t) ^ 4)) (Ioi 0) :=
    (((hIu2.const_mul 4).add (hIv2.const_mul 4)).add (hIstrip.const_mul c_str)).add (hIpoly4.const_mul c_hot)
  -- Pointwise domination on `Ioi 0`
  have hpt : ∀ t ∈ Ioi (0 : ℝ),
      gw a t * |Pr.Bm.f t| * gu t * gv t +
      gw a t * |(Pr.Cm hν0).f t| * gv t * gu t +
      gw a t * |(Pr.Rm hν0).f t| * gv t * gv t ≤
      (4 * (gw a t * gu t ^ 2) + 4 * (gw a t * gv t ^ 2)) +
      c_str * (Icc x_c x_h).indicator (fun s => gw a s * E s) t +
      c_hot * (gw a t * (1 + t) ^ 4) := by
    intro t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    have hgw0 : 0 ≤ gw a t := (gw_pos a t).le
    have hgu0 : 0 ≤ gu t := norm_nonneg _
    have hgv0 : 0 ≤ gv t := norm_nonneg _
    have hBm : |Pr.Bm.f t| = F t := by
      change |-Pr.F t| = F t; rw [abs_neg, hPF t ht0, abs_of_nonneg (by rw [hDir.hF t ht0]; exact mul_nonneg (hDir.hE t ht0).1 (hDir.henv t ht0).1.le)]
    have hCm : |(Pr.Cm hν0).f t| ≤ 2 * E t := by
      change |ν⁻¹ * Pr.E t| ≤ 2 * E t
      rw [hPE, abs_mul, abs_of_pos (inv_pos.mpr hν0), abs_of_nonneg (hDir.hE t ht0).1]
      exact mul_le_mul_of_nonneg_right hνi_le2 (hDir.hE t ht0).1
    have hRm : |(Pr.Rm hν0).f t| ≤ 2 * F t := by
      change |ν⁻¹ * Pr.F t| ≤ 2 * F t
      rw [hPF t ht0, abs_mul, abs_of_pos (inv_pos.mpr hν0),
        abs_of_nonneg (by rw [hDir.hF t ht0]; exact mul_nonneg (hDir.hE t ht0).1 (hDir.henv t ht0).1.le)]
      exact mul_le_mul_of_nonneg_right hνi_le2 (by rw [hDir.hF t ht0]; exact mul_nonneg (hDir.hE t ht0).1 (hDir.henv t ht0).1.le)
    have hsum_le : gw a t * |Pr.Bm.f t| * gu t * gv t +
        gw a t * |(Pr.Cm hν0).f t| * gv t * gu t +
        gw a t * |(Pr.Rm hν0).f t| * gv t * gv t ≤
        gw a t * (F t * gu t * gv t + 2 * E t * gu t * gv t + 2 * F t * gv t ^ 2) := by
      have s1 : gw a t * |Pr.Bm.f t| * gu t * gv t = gw a t * (F t * gu t * gv t) := by rw [hBm]; ring
      have s2 : gw a t * |(Pr.Cm hν0).f t| * gv t * gu t ≤ gw a t * (2 * E t * gu t * gv t) := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCm hgw0) (mul_nonneg hgv0 hgu0)
        linarith only [this]
      have s3 : gw a t * |(Pr.Rm hν0).f t| * gv t * gv t ≤ gw a t * (2 * F t * gv t ^ 2) := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRm hgw0) (mul_nonneg hgv0 hgv0)
        linarith only [this]
      linarith only [s1, s2, s3]
    have hd1_0 : 0 ≤ 4 * (gw a t * gu t ^ 2) + 4 * (gw a t * gv t ^ 2) := by positivity
    have hd2_0 : 0 ≤ c_str * (Icc x_c x_h).indicator (fun s => gw a s * E s) t := by
      refine mul_nonneg hcstr0 ?_
      by_cases h : t ∈ Icc x_c x_h
      · rw [indicator_of_mem h]; exact mul_nonneg (gw_pos a t).le (hDir.hE t (le_trans hP_xc_pos.le h.1)).1
      · rw [indicator_of_notMem h]
    have hd3_0 : 0 ≤ c_hot * (gw a t * (1 + t) ^ 4) := by positivity
    rcases le_or_gt t x_c with htc | htc
    · -- Cold region `t ∈ (0, x_c]`
      obtain ⟨hE1, hF1⟩ := directHyp_EF_cold_le hDir hPs100 hCq_cold t ⟨ht0, htc⟩
      have h1 : F t * gu t * gv t + 2 * E t * gu t * gv t + 2 * F t * gv t ^ 2 ≤
          4 * gu t ^ 2 + 4 * gv t ^ 2 := by
        have a1 : F t * gu t * gv t ≤ gu t * gv t := by
          rw [mul_assoc]; exact mul_le_of_le_one_left (mul_nonneg hgu0 hgv0) hF1
        have a2 : 2 * E t * gu t * gv t ≤ 2 * (gu t * gv t) := by
          rw [show 2 * E t * gu t * gv t = 2 * (E t * (gu t * gv t)) by ring]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (mul_nonneg hgu0 hgv0) hE1) zero_le_two
        have a3 : 2 * F t * gv t ^ 2 ≤ 2 * gv t ^ 2 := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) hF1) zero_le_two
        have ham : gu t * gv t ≤ (gu t ^ 2 + gv t ^ 2) / 2 := by nlinarith only [sq_nonneg (gu t - gv t)]
        linarith only [a1, a2, a3, ham, sq_nonneg (gu t), sq_nonneg (gv t)]
      have h2 := mul_le_mul_of_nonneg_left h1 hgw0
      linarith only [hsum_le, h2, hd2_0, hd3_0]
    · rcases le_or_gt t x_h with hth | hth
      · -- Strip region `t ∈ (x_c, x_h]`
        have hmem : t ∈ Icc x_c x_h := ⟨htc.le, hth⟩
        have hf_st := directHyp_f_strip_le hDir ha800 hPs100 hlogPs_le hCq_strip (by linarith only [hP_xh32]) t hmem
        obtain ⟨hu_st, hv_st⟩ := hW_strip t hmem
        have hE0 : 0 ≤ E t := (hDir.hE t ht0).1
        have hf0 : 0 ≤ f t := (hDir.henv t ht0).1.le
        have hguv : gu t * gv t ≤ M_W ^ 2 := by
          calc gu t * gv t ≤ M_W * M_W := mul_le_mul hu_st hv_st hgv0 hMW0
            _ = M_W ^ 2 := (sq M_W).symm
        have hgv2 : gv t ^ 2 ≤ M_W ^ 2 := pow_le_pow_left₀ hgv0 hv_st 2
        have h1 : F t * gu t * gv t + 2 * E t * gu t * gv t + 2 * F t * gv t ^ 2 ≤ c_str * E t := by
          rw [hDir.hF t ht0]
          have b1 : E t * f t * gu t * gv t ≤ 200 * (a + 1) * M_W ^ 2 * E t := by
            have := mul_le_mul_of_nonneg_left (mul_le_mul hf_st hguv (mul_nonneg hgu0 hgv0) (by positivity)) hE0
            linarith only [this]
          have b2 : 2 * E t * gu t * gv t ≤ 2 * (a + 1) * M_W ^ 2 * E t := by
            have hM1 : M_W ^ 2 ≤ (a + 1) * M_W ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (by linarith only [ha800])
            have := mul_le_mul_of_nonneg_left (hguv.trans hM1) (mul_nonneg zero_le_two hE0)
            linarith only [this]
          have b3 : 2 * (E t * f t) * gv t ^ 2 ≤ 400 * (a + 1) * M_W ^ 2 * E t := by
            have := mul_le_mul_of_nonneg_left (mul_le_mul hf_st hgv2 (sq_nonneg _) (by positivity)) (mul_nonneg zero_le_two hE0)
            linarith only [this]
          simp only [c_str]; linarith only [b1, b2, b3]
        have h2 := mul_le_mul_of_nonneg_left h1 hgw0
        rw [indicator_of_mem hmem]
        linarith only [hsum_le, h2, hd1_0, hd3_0]
      · -- Hot region `t > x_h`
        have ht1 : 1 ≤ t := hP_xh1.trans hth.le
        have h1t : 1 ≤ 1 + t := by linarith only [ht1]
        have hE_t := directHyp_E_tail hDir ht1
        have hf_t := hfh_hot t hth.le
        obtain ⟨hu_t, hv_t⟩ := hW_hot t hth.le
        have hP2H : Ps ^ 2 * Ps ^ (-H) ≤ 1 := by
          rw [← Real.rpow_natCast Ps 2, ← Real.rpow_add hPs0]
          exact Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by push_cast; linarith only [hH2])
        have hP2_2 : Ps ^ 2 * Ps ^ (-2 : ℝ) = 1 := by
          rw [← Real.rpow_natCast Ps 2, ← Real.rpow_add hPs0]; simp
        have hEu : E t * gu t ≤ 20 * M_h * (1 + t) ^ (5 / 4 : ℝ) := by
          have hE2 : E t ≤ 20 * Ps ^ 2 := hE_t.trans (div_le_self (by positivity) (one_le_pow₀ h1t))
          calc E t * gu t ≤ (20 * Ps ^ 2) * (M_h * Ps ^ (-H) * (1 + t) ^ (5 / 4 : ℝ)) :=
                mul_le_mul hE2 hu_t hgu0 (by positivity)
            _ = 20 * M_h * (Ps ^ 2 * Ps ^ (-H)) * (1 + t) ^ (5 / 4 : ℝ) := by ring
            _ ≤ 20 * M_h * 1 * (1 + t) ^ (5 / 4 : ℝ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP2H (by positivity)) (by positivity)
            _ = 20 * M_h * (1 + t) ^ (5 / 4 : ℝ) := by ring
        have hEf : E t * f t ≤ 20 * (1 + t) ^ (1 / 4 : ℝ) := by
          have hE2 : E t ≤ 20 * Ps ^ 2 := hE_t.trans (div_le_self (by positivity) (one_le_pow₀ h1t))
          calc E t * f t ≤ (20 * Ps ^ 2) * (Ps ^ (-2 : ℝ) * (1 + t) ^ (1 / 4 : ℝ)) :=
                mul_le_mul hE2 hf_t (hDir.henv t ht0).1.le (by positivity)
            _ = 20 * (Ps ^ 2 * Ps ^ (-2 : ℝ)) * (1 + t) ^ (1 / 4 : ℝ) := by ring
            _ = 20 * (1 + t) ^ (1 / 4 : ℝ) := by rw [hP2_2, mul_one]
        have h54_3 : (1 + t) ^ (5 / 4 : ℝ) * (1 + t) ≤ (1 + t) ^ 4 := by
          have h1 : (1 + t) ^ (5 / 4 : ℝ) ≤ (1 + t) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1t (by norm_num)
          rw [show (1 + t) ^ (3 : ℝ) = (1 + t) ^ 3 by exact_mod_cast Real.rpow_natCast (1 + t) 3] at h1
          exact (mul_le_mul_of_nonneg_right h1 (by linarith only [ht0])).trans_eq (by ring)
        have h14_2 : (1 + t) ^ (1 / 4 : ℝ) * (1 + t) ^ 2 ≤ (1 + t) ^ 4 := by
          have h1 : (1 + t) ^ (1 / 4 : ℝ) ≤ (1 + t) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1t (by norm_num)
          rw [show (1 + t) ^ (2 : ℝ) = (1 + t) ^ 2 by exact_mod_cast Real.rpow_natCast (1 + t) 2] at h1
          exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg (1 + t))).trans_eq (by ring)
        have h14_1 : f t ≤ (1 + t) ^ (1 / 4 : ℝ) := by
          have hP2_1 : Ps ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num)
          exact hf_t.trans (mul_le_of_le_one_left (by positivity) hP2_1)
        have h32_4 : (1 + t) ^ (5 / 4 : ℝ) * (1 + t) ^ (1 / 4 : ℝ) * (1 + t) ≤ (1 + t) ^ 4 := by
          have h1 : (1 + t) ^ (5 / 4 : ℝ) ≤ (1 + t) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1t (by norm_num)
          have h2 : (1 + t) ^ (1 / 4 : ℝ) ≤ 1 + t := by
            simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1t (by norm_num : (1 / 4 : ℝ) ≤ 1)
          rw [show (1 + t) ^ (2 : ℝ) = (1 + t) ^ 2 by exact_mod_cast Real.rpow_natCast (1 + t) 2] at h1
          have h3 := mul_le_mul h1 h2 (by positivity) (sq_nonneg _)
          exact (mul_le_mul_of_nonneg_right h3 (by linarith only [ht0])).trans_eq (by ring)
        have b1 : F t * gu t * gv t ≤ 20 * M_h ^ 2 * (1 + t) ^ 4 := by
          rw [hDir.hF t ht0]
          calc E t * f t * gu t * gv t = (E t * gu t) * f t * gv t := by ring
            _ ≤ (20 * M_h * (1 + t) ^ (5 / 4 : ℝ)) * (1 + t) ^ (1 / 4 : ℝ) * (M_h * (1 + t)) :=
                mul_le_mul (mul_le_mul hEu h14_1 (hDir.henv t ht0).1.le (by positivity)) hv_t hgv0 (by positivity)
            _ = 20 * M_h ^ 2 * ((1 + t) ^ (5 / 4 : ℝ) * (1 + t) ^ (1 / 4 : ℝ) * (1 + t)) := by ring
            _ ≤ 20 * M_h ^ 2 * (1 + t) ^ 4 := mul_le_mul_of_nonneg_left h32_4 (by positivity)
        have b2 : 2 * E t * gu t * gv t ≤ 40 * M_h ^ 2 * (1 + t) ^ 4 := by
          calc 2 * E t * gu t * gv t = 2 * (E t * gu t) * gv t := by ring
            _ ≤ 2 * (20 * M_h * (1 + t) ^ (5 / 4 : ℝ)) * (M_h * (1 + t)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hEu zero_le_two) hv_t hgv0 (by positivity)
            _ = 40 * M_h ^ 2 * ((1 + t) ^ (5 / 4 : ℝ) * (1 + t)) := by ring
            _ ≤ 40 * M_h ^ 2 * (1 + t) ^ 4 := mul_le_mul_of_nonneg_left h54_3 (by positivity)
        have b3 : 2 * F t * gv t ^ 2 ≤ 40 * M_h ^ 2 * (1 + t) ^ 4 := by
          rw [hDir.hF t ht0]
          have hv2 : gv t ^ 2 ≤ M_h ^ 2 * (1 + t) ^ 2 := by
            calc gv t ^ 2 ≤ (M_h * (1 + t)) ^ 2 := pow_le_pow_left₀ hgv0 hv_t 2
              _ = M_h ^ 2 * (1 + t) ^ 2 := by ring
          calc 2 * (E t * f t) * gv t ^ 2
              ≤ 2 * (20 * (1 + t) ^ (1 / 4 : ℝ)) * (M_h ^ 2 * (1 + t) ^ 2) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hEf zero_le_two) hv2 (sq_nonneg _) (by positivity)
            _ = 40 * M_h ^ 2 * ((1 + t) ^ (1 / 4 : ℝ) * (1 + t) ^ 2) := by ring
            _ ≤ 40 * M_h ^ 2 * (1 + t) ^ 4 := mul_le_mul_of_nonneg_left h14_2 (by positivity)
        have h1 : F t * gu t * gv t + 2 * E t * gu t * gv t + 2 * F t * gv t ^ 2 ≤ c_hot * (1 + t) ^ 4 := by
          simp only [c_hot]; linarith only [b1, b2, b3]
        have h2 := mul_le_mul_of_nonneg_left h1 hgw0
        linarith only [hsum_le, h2, hd1_0, hd2_0]
  -- Integrate the domination bound on `Ioi 0`
  have hint_le := setIntegral_mono_on hI_sum hI_dom measurableSet_Ioi hpt
  have hlhs_eq : ∫ t in Ioi (0 : ℝ), (gw a t * |Pr.Bm.f t| * gu t * gv t +
      gw a t * |(Pr.Cm hν0).f t| * gv t * gu t + gw a t * |(Pr.Rm hν0).f t| * gv t * gv t) =
      (∫ t in Ioi (0 : ℝ), gw a t * |Pr.Bm.f t| * gu t * gv t) +
      (∫ t in Ioi (0 : ℝ), gw a t * |(Pr.Cm hν0).f t| * gv t * gu t) +
      (∫ t in Ioi (0 : ℝ), gw a t * |(Pr.Rm hν0).f t| * gv t * gv t) := by
    have h12 : IntegrableOn (fun t => gw a t * |Pr.Bm.f t| * gu t * gv t +
        gw a t * |(Pr.Cm hν0).f t| * gv t * gu t) (Ioi 0) := hI1.add hI2
    rw [integral_add h12 hI3, integral_add hI1 hI2]
  have hrhs_eq : ∫ t in Ioi (0 : ℝ), ((4 * (gw a t * gu t ^ 2) + 4 * (gw a t * gv t ^ 2)) +
      c_str * (Icc x_c x_h).indicator (fun s => gw a s * E s) t +
      c_hot * (gw a t * (1 + t) ^ 4)) =
      4 * ‖(W1 : Lp ℂ 2 (ouMeasure a))‖ ^ 2 + 4 * ‖(W2 : Lp ℂ 2 (ouMeasure a))‖ ^ 2 +
      c_str * (∫ t in Ioi (0 : ℝ), (Icc x_c x_h).indicator (fun s => gw a s * E s) t) +
      c_hot * (∫ t in Ioi (0 : ℝ), gw a t * (1 + t) ^ 4) := by
    have ha1 : IntegrableOn (fun t => 4 * (gw a t * gu t ^ 2) + 4 * (gw a t * gv t ^ 2)) (Ioi 0) :=
      (hIu2.const_mul 4).add (hIv2.const_mul 4)
    have ha2 : IntegrableOn (fun t => (4 * (gw a t * gu t ^ 2) + 4 * (gw a t * gv t ^ 2)) +
        c_str * (Icc x_c x_h).indicator (fun s => gw a s * E s) t) (Ioi 0) :=
      ha1.add (hIstrip.const_mul c_str)
    rw [integral_add ha2 (hIpoly4.const_mul c_hot), integral_add ha1 (hIstrip.const_mul c_str),
      integral_add (hIu2.const_mul 4) (hIv2.const_mul 4),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      hIu2_eq, hIv2_eq]
  rw [hlhs_eq, hrhs_eq] at hint_le
  have hW1_sq : ‖(W1 : Lp ℂ 2 (ouMeasure a))‖ ^ 2 ≤ M_W ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_fst_le _).trans hW_norm) 2
  have hW2_sq : ‖(W2 : Lp ℂ 2 (ouMeasure a))‖ ^ 2 ≤ M_W ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_snd_le _).trans hW_norm) 2
  have hstr_mul : c_str * ∫ t in Ioi (0 : ℝ), (Icc x_c x_h).indicator (fun s => gw a s * E s) t ≤
      120000 * (K_h + 100) * (a + 1) ^ 4 * M_W ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hIstrip_le hcstr0
    have he : c_str * (180 * (K_h + 100) * (a + 1) ^ 3) =
        108360 * (K_h + 100) * (a + 1) ^ 4 * M_W ^ 2 := by simp only [c_str]; ring
    have hpos : 0 ≤ (K_h + 100) * (a + 1) ^ 4 * M_W ^ 2 := by positivity
    linarith only [h1, he, hpos]
  have hhot_mul : c_hot * ∫ t in Ioi (0 : ℝ), gw a t * (1 + t) ^ 4 ≤ 4800 * M_h ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hIpoly4_le hchot0
    simp only [c_hot] at h1; linarith only [h1]
  linarith only [hR1, hR2, hR3, hint_le, hW1_sq, hW2_sq, hstr_mul, hhot_mul]

set_option maxHeartbeats 800000 in
/-- **Forcing pairing bound for the real form (`paper.txt` lines 18060–18075)**: splits
`Re ⟨W1, F.1⟩ + Re ⟨W2, F.2⟩` for `F = F_ord + burnSource ν Pr hB` where `Pr.SE.op hB =ᵐ J`,
using cold `|J| ≤ M_Jc (|u_φ| + |v_φ|)`, strip `|J| ≤ M_Js E`, hot `|J| ≤ M_Jh (1+x)^{1/2}`. -/
lemma real_form_forcing_bound_at {a ν μ Ps Cq K_h M_W M_h M_ord M_φ M_Jc M_Js M_Jh : ℝ}
    {E Ff f f' J : ℝ → ℝ}
    (Pr : CoupledProfile) (ha : 0 < a) (ha800 : 800 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hDir : DirectHyp a ν μ Ps innerC0 Cq E Ff f f')
    (hEc : ContinuousOn E (Ici 0)) (hE_pos : ∀ x ≥ 0, 0 < E x)
    (hPs100 : 100 ≤ Ps) (hKh100 : 100 ≤ K_h)
    (hMW0 : 0 ≤ M_W) (hMh0 : 0 ≤ M_h) (_hMord0 : 0 ≤ M_ord) (_hMφ0 : 0 ≤ M_φ)
    (hMJc0 : 0 ≤ M_Jc) (hMJs0 : 0 ≤ M_Js) (hMJh0 : 0 ≤ M_Jh)
    (hP_xc_pos : 0 < xof Ps innerC0 (-(100 * Real.log Ps)))
    (hP_xc_le_xh : xof Ps innerC0 (-(100 * Real.log Ps)) ≤ xof Ps innerC0 (K_h * Real.log Ps))
    (hP_xh1 : 1 ≤ xof Ps innerC0 (K_h * Real.log Ps))
    (hlogPs_le : Real.log Ps ≤ a + 1) (hP_aT : 102 * a * (a + 1) ≤ Ps)
    (W φ : (ouDomain ha).prod (ouDomain ha))
    (F_ord : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))
    (hB : Lp ℂ 2 (ouMeasure a))
    (hW_norm : ‖(W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ M_W)
    (hφ_norm : ‖(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ M_φ)
    (hFord_norm : ‖F_ord‖ ≤ M_ord)
    (hSE_ae : (Pr.SE.op hB : ℝ → ℂ) =ᵐ[ouMeasure a] fun t => (J t : ℂ))
    (hW_strip : ∀ x ∈ Icc (xof Ps innerC0 (-(100 * Real.log Ps))) (xof Ps innerC0 (K_h * Real.log Ps)),
      ‖ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤ M_W ∧
      ‖ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤ M_W)
    (hW_hot : ∀ x ≥ xof Ps innerC0 (K_h * Real.log Ps),
      ‖ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤ M_h * (1 + x) ^ (5 / 4 : ℝ) ∧
      ‖ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤ M_h * (1 + x))
    (hJ_cold : ∀ x ∈ Icc (0 : ℝ) (xof Ps innerC0 (-(100 * Real.log Ps))),
      |J x| ≤ M_Jc * (‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ +
        ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖))
    (hJ_strip : ∀ x ∈ Icc (xof Ps innerC0 (-(100 * Real.log Ps))) (xof Ps innerC0 (K_h * Real.log Ps)),
      |J x| ≤ M_Js * E x)
    (hJ_hot : ∀ x ≥ xof Ps innerC0 (K_h * Real.log Ps), |J x| ≤ M_Jh * (1 + x) ^ (1 / 2 : ℝ)) :
    let F := F_ord + R10.burnSource ν Pr hB
    let W1 : ouDomain ha := ⟨(W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1,
      (Submodule.mem_prod.mp W.2).1⟩
    let W2 : ouDomain ha := ⟨(W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2,
      (Submodule.mem_prod.mp W.2).2⟩
    (inner ℂ (W1 : Lp ℂ 2 (ouMeasure a)) F.1).re +
    (inner ℂ (W2 : Lp ℂ 2 (ouMeasure a)) F.2).re ≤
      2 * M_W * M_ord + 6 * M_Jc * (M_φ ^ 2 + M_W ^ 2) +
      540 * (K_h + 100) * (a + 1) ^ 3 * M_Js * M_W + 144 * M_Jh * M_h := by
  intro F W1 W2
  have hν0 : 0 < ν := by linarith only [hν1]
  have hνi_le2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith only [hν1]
  let x_c := xof Ps innerC0 (-(100 * Real.log Ps))
  let x_h := xof Ps innerC0 (K_h * Real.log Ps)
  let φ1 : ouDomain ha := ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1,
    (Submodule.mem_prod.mp φ.2).1⟩
  let φ2 : ouDomain ha := ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2,
    (Submodule.mem_prod.mp φ.2).2⟩
  -- Split `F = F_ord + (-Pr.SE.op hB, ν⁻¹ • Pr.SE.op hB)`
  have hF_split : (inner ℂ (W1 : Lp ℂ 2 (ouMeasure a)) F.1).re +
      (inner ℂ (W2 : Lp ℂ 2 (ouMeasure a)) F.2).re =
      (inner ℂ (W1 : Lp ℂ 2 (ouMeasure a)) F_ord.1).re +
      (inner ℂ (W2 : Lp ℂ 2 (ouMeasure a)) F_ord.2).re +
      (inner ℂ (W1 : Lp ℂ 2 (ouMeasure a)) (-(Pr.SE.op hB))).re +
      (inner ℂ (W2 : Lp ℂ 2 (ouMeasure a)) (((ν : ℂ)⁻¹) • (Pr.SE.op hB))).re := by
    dsimp only [F]
    rw [Prod.fst_add, Prod.snd_add, R10.burnSource_fst, R10.burnSource_snd,
      inner_add_right, inner_add_right, Complex.add_re, Complex.add_re]; ring
  rw [hF_split]
  have hord : (inner ℂ (W1 : Lp ℂ 2 (ouMeasure a)) F_ord.1).re +
      (inner ℂ (W2 : Lp ℂ 2 (ouMeasure a)) F_ord.2).re ≤ 2 * M_W * M_ord := by
    have h1 : (inner ℂ (W1 : Lp ℂ 2 (ouMeasure a)) F_ord.1).re ≤ M_W * M_ord :=
      (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
        (mul_le_mul ((norm_fst_le _).trans hW_norm) ((norm_fst_le _).trans hFord_norm) (norm_nonneg _) hMW0))
    have h2 : (inner ℂ (W2 : Lp ℂ 2 (ouMeasure a)) F_ord.2).re ≤ M_W * M_ord :=
      (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
        (mul_le_mul ((norm_snd_le _).trans hW_norm) ((norm_snd_le _).trans hFord_norm) (norm_nonneg _) hMW0))
    linarith only [h1, h2]
  -- Integral representation of the burning forcing pairing
  let gu : ℝ → ℝ := fun t => ‖ouRep ha (W1 : Lp ℂ 2 (ouMeasure a)) t‖
  let gv : ℝ → ℝ := fun t => ‖ouRep ha (W2 : Lp ℂ 2 (ouMeasure a)) t‖
  let gφ1 : ℝ → ℝ := fun t => ‖ouRep ha (φ1 : Lp ℂ 2 (ouMeasure a)) t‖
  let gφ2 : ℝ → ℝ := fun t => ‖ouRep ha (φ2 : Lp ℂ 2 (ouMeasure a)) t‖
  have hJ_mem : MemLp (fun t => (J t : ℂ)) 2 (ouMeasure a) := (Lp.memLp (Pr.SE.op hB)).ae_eq hSE_ae
  have hI_Ju : Integrable (fun t => |J t| * gu t) (ouMeasure a) := by
    refine ((memLp_ouRep ha W1).norm.integrable_mul hJ_mem.norm).congr ?_
    filter_upwards with t
    simp only [Pi.mul_apply, gu, Complex.norm_real, Real.norm_eq_abs]; ring
  have hI_Jv : Integrable (fun t => |J t| * gv t) (ouMeasure a) := by
    refine ((memLp_ouRep ha W2).norm.integrable_mul hJ_mem.norm).congr ?_
    filter_upwards with t
    simp only [Pi.mul_apply, gv, Complex.norm_real, Real.norm_eq_abs]; ring
  have hI_J : IntegrableOn (fun t => gw a t * |J t| * (gu t + 2 * gv t)) (Ioi 0) := by
    have h1 := integrableOn_ouW_mul ha (hI_Ju.add (hI_Jv.const_mul 2))
    refine h1.congr_fun (fun t _ => ?_) measurableSet_Ioi
    dsimp only; simp only [Pi.add_apply, ouW_eq_gw a t]; ring
  have hburn_le : (inner ℂ (W1 : Lp ℂ 2 (ouMeasure a)) (-(Pr.SE.op hB))).re +
      (inner ℂ (W2 : Lp ℂ 2 (ouMeasure a)) (((ν : ℂ)⁻¹) • (Pr.SE.op hB))).re ≤
      ∫ t in Ioi (0 : ℝ), gw a t * |J t| * (gu t + 2 * gv t) := by
    have h1 : (inner ℂ (W1 : Lp ℂ 2 (ouMeasure a)) (-(Pr.SE.op hB))).re ≤
        ∫ t, |J t| * gu t ∂(ouMeasure a) := by
      rw [inner_neg_right, Complex.neg_re]
      have hin : inner ℂ (W1 : Lp ℂ 2 (ouMeasure a)) (Pr.SE.op hB) =
          ∫ t, conj (ouRep ha (W1 : Lp ℂ 2 (ouMeasure a)) t) * (J t : ℂ) ∂(ouMeasure a) := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(ouRep_spec ha (mem_formDomain_of_ouDomain ha W1)).2.1, hSE_ae] with t c1 c2
        rw [c1, c2, RCLike.inner_apply', mul_comm]
      calc -(inner ℂ (W1 : Lp ℂ 2 (ouMeasure a)) (Pr.SE.op hB)).re
          ≤ ‖inner ℂ (W1 : Lp ℂ 2 (ouMeasure a)) (Pr.SE.op hB)‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
        _ = ‖∫ t, conj (ouRep ha (W1 : Lp ℂ 2 (ouMeasure a)) t) * (J t : ℂ) ∂(ouMeasure a)‖ := by rw [hin]
        _ ≤ ∫ t, ‖conj (ouRep ha (W1 : Lp ℂ 2 (ouMeasure a)) t) * (J t : ℂ)‖ ∂(ouMeasure a) :=
            norm_integral_le_integral_norm _
        _ = ∫ t, |J t| * gu t ∂(ouMeasure a) := by
            refine integral_congr_ae (Eventually.of_forall fun t => ?_)
            simp only [gu, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]; ring
    have h2 : (inner ℂ (W2 : Lp ℂ 2 (ouMeasure a)) (((ν : ℂ)⁻¹) • (Pr.SE.op hB))).re ≤
        2 * ∫ t, |J t| * gv t ∂(ouMeasure a) := by
      rw [inner_smul_right, ← Complex.ofReal_inv]
      have hre : (((ν⁻¹ : ℝ) : ℂ) * inner ℂ (W2 : Lp ℂ 2 (ouMeasure a)) (Pr.SE.op hB)).re =
          ν⁻¹ * (inner ℂ (W2 : Lp ℂ 2 (ouMeasure a)) (Pr.SE.op hB)).re := by
        simp [Complex.mul_re]
      rw [hre]
      have hin : inner ℂ (W2 : Lp ℂ 2 (ouMeasure a)) (Pr.SE.op hB) =
          ∫ t, conj (ouRep ha (W2 : Lp ℂ 2 (ouMeasure a)) t) * (J t : ℂ) ∂(ouMeasure a) := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(ouRep_spec ha (mem_formDomain_of_ouDomain ha W2)).2.1, hSE_ae] with t c1 c2
        rw [c1, c2, RCLike.inner_apply', mul_comm]
      have hnorm : (inner ℂ (W2 : Lp ℂ 2 (ouMeasure a)) (Pr.SE.op hB)).re ≤
          ∫ t, |J t| * gv t ∂(ouMeasure a) := by
        calc (inner ℂ (W2 : Lp ℂ 2 (ouMeasure a)) (Pr.SE.op hB)).re
            ≤ ‖inner ℂ (W2 : Lp ℂ 2 (ouMeasure a)) (Pr.SE.op hB)‖ := Complex.re_le_norm _
          _ = ‖∫ t, conj (ouRep ha (W2 : Lp ℂ 2 (ouMeasure a)) t) * (J t : ℂ) ∂(ouMeasure a)‖ := by rw [hin]
          _ ≤ ∫ t, ‖conj (ouRep ha (W2 : Lp ℂ 2 (ouMeasure a)) t) * (J t : ℂ)‖ ∂(ouMeasure a) :=
              norm_integral_le_integral_norm _
          _ = ∫ t, |J t| * gv t ∂(ouMeasure a) := by
              refine integral_congr_ae (Eventually.of_forall fun t => ?_)
              simp only [gv, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]; ring
      have hnonneg : 0 ≤ ∫ t, |J t| * gv t ∂(ouMeasure a) := integral_nonneg fun _ => by positivity
      calc ν⁻¹ * (inner ℂ (W2 : Lp ℂ 2 (ouMeasure a)) (Pr.SE.op hB)).re
          ≤ ν⁻¹ * ∫ t, |J t| * gv t ∂(ouMeasure a) := mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hν0.le)
        _ ≤ 2 * ∫ t, |J t| * gv t ∂(ouMeasure a) := mul_le_mul_of_nonneg_right hνi_le2 hnonneg
    have hadd : (∫ t, |J t| * gu t ∂(ouMeasure a)) + 2 * ∫ t, |J t| * gv t ∂(ouMeasure a) =
        ∫ t in Ioi (0 : ℝ), gw a t * |J t| * (gu t + 2 * gv t) := by
      rw [← integral_const_mul, ← integral_add hI_Ju (hI_Jv.const_mul 2), integral_ouMeasure]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by rw [smul_eq_mul, ouW_eq_gw a t]; ring
    linarith only [h1, h2, hadd]
  -- Dominate `gw a t * |J t| * (gu t + 2 * gv t)` on `Ioi 0` by cold + strip + hot
  have mk_sq : ∀ (y : ouDomain ha),
      IntegrableOn (fun t => gw a t * ‖ouRep ha (y : Lp ℂ 2 (ouMeasure a)) t‖ ^ 2) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), gw a t * ‖ouRep ha (y : Lp ℂ 2 (ouMeasure a)) t‖ ^ 2 =
        ‖(y : Lp ℂ 2 (ouMeasure a))‖ ^ 2 := fun y => by
    have hm := memLp_ouRep ha y
    have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
    refine ⟨(integrableOn_ouW_mul ha hi).congr_fun (fun t _ => by dsimp only; rw [ouW_eq_gw a t]) measurableSet_Ioi, ?_⟩
    rw [norm_sq_eq_integral_ouRep ha (mem_formDomain_of_ouDomain ha y), integral_ouMeasure]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by rw [smul_eq_mul, ouW_eq_gw a t]
  obtain ⟨hIu2, hIu2_eq⟩ := mk_sq W1
  obtain ⟨hIv2, hIv2_eq⟩ := mk_sq W2
  obtain ⟨hIφ1, hIφ1_eq⟩ := mk_sq φ1
  obtain ⟨hIφ2, hIφ2_eq⟩ := mk_sq φ2
  have hIstrip : IntegrableOn ((Icc x_c x_h).indicator (fun t => gw a t * E t)) (Ioi 0) := by
    have hcont : ContinuousOn (fun t => gw a t * E t) (Icc x_c x_h) :=
      ((continuous_gw a).continuousOn).mul (hEc.mono fun t ht => mem_Ici.mpr (le_trans hP_xc_pos.le ht.1))
    exact (integrableOn_indicator_iff (measurableSet_Icc (a := x_c) (b := x_h)).nullMeasurableSet).mpr
      (hcont.integrableOn_Icc.mono_set inter_subset_left)
  have hIstrip_le := forcing_strip_E_int_le ha ha800 hν2 hDir hPs100 hKh100 hP_xc_pos hP_xc_le_xh
    hlogPs_le hP_aT hE_pos hEc
  obtain ⟨hIpoly4, hIpoly4_le⟩ := integral_gw_poly4_le ha800
  let c_c : ℝ := 3 * M_Jc
  let c_s : ℝ := 3 * M_Js * M_W
  let c_h : ℝ := 3 * M_Jh * M_h
  have hcc0 : 0 ≤ c_c := by positivity
  have hcs0 : 0 ≤ c_s := by positivity
  have hch0 : 0 ≤ c_h := by positivity
  have hI_dom : IntegrableOn (fun t =>
      (c_c * (gw a t * gφ1 t ^ 2) + c_c * (gw a t * gφ2 t ^ 2) +
        c_c * (gw a t * gu t ^ 2) + c_c * (gw a t * gv t ^ 2)) +
      c_s * (Icc x_c x_h).indicator (fun s => gw a s * E s) t +
      c_h * (gw a t * (1 + t) ^ 4)) (Ioi 0) :=
    (((((hIφ1.const_mul c_c).add (hIφ2.const_mul c_c)).add (hIu2.const_mul c_c)).add
      (hIv2.const_mul c_c)).add (hIstrip.const_mul c_s)).add (hIpoly4.const_mul c_h)
  have hpt : ∀ t ∈ Ioi (0 : ℝ),
      gw a t * |J t| * (gu t + 2 * gv t) ≤
      (c_c * (gw a t * gφ1 t ^ 2) + c_c * (gw a t * gφ2 t ^ 2) +
        c_c * (gw a t * gu t ^ 2) + c_c * (gw a t * gv t ^ 2)) +
      c_s * (Icc x_c x_h).indicator (fun s => gw a s * E s) t +
      c_h * (gw a t * (1 + t) ^ 4) := by
    intro t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    have hgw0 : 0 ≤ gw a t := (gw_pos a t).le
    have hgu0 : 0 ≤ gu t := norm_nonneg _
    have hgv0 : 0 ≤ gv t := norm_nonneg _
    have hd1_0 : 0 ≤ c_c * (gw a t * gφ1 t ^ 2) + c_c * (gw a t * gφ2 t ^ 2) +
        c_c * (gw a t * gu t ^ 2) + c_c * (gw a t * gv t ^ 2) := by positivity
    have hd2_0 : 0 ≤ c_s * (Icc x_c x_h).indicator (fun s => gw a s * E s) t := by
      refine mul_nonneg hcs0 ?_
      by_cases h : t ∈ Icc x_c x_h
      · rw [indicator_of_mem h]; exact mul_nonneg (gw_pos a t).le (hDir.hE t (le_trans hP_xc_pos.le h.1)).1
      · rw [indicator_of_notMem h]
    have hd3_0 : 0 ≤ c_h * (gw a t * (1 + t) ^ 4) := by positivity
    rcases le_or_gt t x_c with htc | htc
    · have hJ := hJ_cold t ⟨ht0, htc⟩
      have h1 : |J t| * (gu t + 2 * gv t) ≤ c_c * (gφ1 t ^ 2 + gφ2 t ^ 2 + gu t ^ 2 + gv t ^ 2) := by
        have h2 := mul_le_mul_of_nonneg_right hJ (by positivity : 0 ≤ gu t + 2 * gv t)
        have ham : (gφ1 t + gφ2 t) * (gu t + 2 * gv t) ≤ 3 * (gφ1 t ^ 2 + gφ2 t ^ 2 + gu t ^ 2 + gv t ^ 2) := by
          nlinarith only [sq_nonneg (gφ1 t - gu t), sq_nonneg (gφ2 t - gu t),
            sq_nonneg (gφ1 t - gv t), sq_nonneg (gφ2 t - gv t),
            sq_nonneg (gφ1 t), sq_nonneg (gφ2 t), sq_nonneg (gu t), sq_nonneg (gv t)]
        have h3 := mul_le_mul_of_nonneg_left ham hMJc0
        simp only [c_c]; linarith only [h2, h3]
      have h2 := mul_le_mul_of_nonneg_left h1 hgw0
      linarith only [h2, hd2_0, hd3_0]
    · rcases le_or_gt t x_h with hth | hth
      · have hmem : t ∈ Icc x_c x_h := ⟨htc.le, hth⟩
        have hJ := hJ_strip t hmem
        obtain ⟨hu_s, hv_s⟩ := hW_strip t hmem
        have h1 : |J t| * (gu t + 2 * gv t) ≤ c_s * E t := by
          calc |J t| * (gu t + 2 * gv t) ≤ (M_Js * E t) * (3 * M_W) :=
                mul_le_mul hJ (by linarith only [hu_s, hv_s]) (by positivity) (mul_nonneg hMJs0 (hDir.hE t ht0).1)
            _ = c_s * E t := by simp only [c_s]; ring
        have h2 := mul_le_mul_of_nonneg_left h1 hgw0
        rw [indicator_of_mem hmem]
        linarith only [h2, hd1_0, hd3_0]
      · have ht1 : 1 ≤ t := hP_xh1.trans hth.le
        have h1t : 1 ≤ 1 + t := by linarith only [ht1]
        have hJ := hJ_hot t hth.le
        obtain ⟨hu_h, hv_h⟩ := hW_hot t hth.le
        have h1_54 : 1 + t ≤ (1 + t) ^ (5 / 4 : ℝ) := by
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1t (by norm_num : (1 : ℝ) ≤ 5 / 4)
        have h74_4 : (1 + t) ^ (1 / 2 : ℝ) * (1 + t) ^ (5 / 4 : ℝ) ≤ (1 + t) ^ 4 := by
          have h1 : (1 + t) ^ (1 / 2 : ℝ) ≤ (1 + t) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1t (by norm_num)
          have h2 : (1 + t) ^ (5 / 4 : ℝ) ≤ (1 + t) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1t (by norm_num)
          rw [show (1 + t) ^ (2 : ℝ) = (1 + t) ^ 2 by exact_mod_cast Real.rpow_natCast (1 + t) 2] at h1 h2
          have h3 := mul_le_mul h1 h2 (by positivity) (sq_nonneg _)
          linarith only [h3, show (1 + t) ^ 2 * (1 + t) ^ 2 = (1 + t) ^ 4 by ring]
        have h1 : |J t| * (gu t + 2 * gv t) ≤ c_h * (1 + t) ^ 4 := by
          have hw : gu t + 2 * gv t ≤ 3 * M_h * (1 + t) ^ (5 / 4 : ℝ) := by
            have hv' : gv t ≤ M_h * (1 + t) ^ (5 / 4 : ℝ) := hv_h.trans (mul_le_mul_of_nonneg_left h1_54 hMh0)
            linarith only [hu_h, hv']
          calc |J t| * (gu t + 2 * gv t)
              ≤ (M_Jh * (1 + t) ^ (1 / 2 : ℝ)) * (3 * M_h * (1 + t) ^ (5 / 4 : ℝ)) :=
                mul_le_mul hJ hw (by positivity) (by positivity)
            _ = c_h * ((1 + t) ^ (1 / 2 : ℝ) * (1 + t) ^ (5 / 4 : ℝ)) := by simp only [c_h]; ring
            _ ≤ c_h * (1 + t) ^ 4 := mul_le_mul_of_nonneg_left h74_4 hch0
        have h2 := mul_le_mul_of_nonneg_left h1 hgw0
        linarith only [h2, hd1_0, hd2_0]
  have hint_le := setIntegral_mono_on hI_J hI_dom measurableSet_Ioi hpt
  have hrhs_eq : ∫ t in Ioi (0 : ℝ), ((c_c * (gw a t * gφ1 t ^ 2) + c_c * (gw a t * gφ2 t ^ 2) +
      c_c * (gw a t * gu t ^ 2) + c_c * (gw a t * gv t ^ 2)) +
      c_s * (Icc x_c x_h).indicator (fun s => gw a s * E s) t +
      c_h * (gw a t * (1 + t) ^ 4)) =
      c_c * ‖(φ1 : Lp ℂ 2 (ouMeasure a))‖ ^ 2 + c_c * ‖(φ2 : Lp ℂ 2 (ouMeasure a))‖ ^ 2 +
      c_c * ‖(W1 : Lp ℂ 2 (ouMeasure a))‖ ^ 2 + c_c * ‖(W2 : Lp ℂ 2 (ouMeasure a))‖ ^ 2 +
      c_s * (∫ t in Ioi (0 : ℝ), (Icc x_c x_h).indicator (fun s => gw a s * E s) t) +
      c_h * (∫ t in Ioi (0 : ℝ), gw a t * (1 + t) ^ 4) := by
    have ha1 : IntegrableOn (fun t => c_c * (gw a t * gφ1 t ^ 2) + c_c * (gw a t * gφ2 t ^ 2)) (Ioi 0) :=
      (hIφ1.const_mul c_c).add (hIφ2.const_mul c_c)
    have ha2 : IntegrableOn (fun t => c_c * (gw a t * gφ1 t ^ 2) + c_c * (gw a t * gφ2 t ^ 2) +
        c_c * (gw a t * gu t ^ 2)) (Ioi 0) := ha1.add (hIu2.const_mul c_c)
    have ha3 : IntegrableOn (fun t => c_c * (gw a t * gφ1 t ^ 2) + c_c * (gw a t * gφ2 t ^ 2) +
        c_c * (gw a t * gu t ^ 2) + c_c * (gw a t * gv t ^ 2)) (Ioi 0) := ha2.add (hIv2.const_mul c_c)
    have ha4 : IntegrableOn (fun t => (c_c * (gw a t * gφ1 t ^ 2) + c_c * (gw a t * gφ2 t ^ 2) +
        c_c * (gw a t * gu t ^ 2) + c_c * (gw a t * gv t ^ 2)) +
        c_s * (Icc x_c x_h).indicator (fun s => gw a s * E s) t) (Ioi 0) := ha3.add (hIstrip.const_mul c_s)
    rw [integral_add ha4 (hIpoly4.const_mul c_h), integral_add ha3 (hIstrip.const_mul c_s),
      integral_add ha2 (hIv2.const_mul c_c), integral_add ha1 (hIu2.const_mul c_c),
      integral_add (hIφ1.const_mul c_c) (hIφ2.const_mul c_c),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul,
      hIφ1_eq, hIφ2_eq, hIu2_eq, hIv2_eq]
  rw [hrhs_eq] at hint_le
  have hW1_sq : ‖(W1 : Lp ℂ 2 (ouMeasure a))‖ ^ 2 ≤ M_W ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_fst_le _).trans hW_norm) 2
  have hW2_sq : ‖(W2 : Lp ℂ 2 (ouMeasure a))‖ ^ 2 ≤ M_W ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_snd_le _).trans hW_norm) 2
  have hφ1_sq : ‖(φ1 : Lp ℂ 2 (ouMeasure a))‖ ^ 2 ≤ M_φ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_fst_le _).trans hφ_norm) 2
  have hφ2_sq : ‖(φ2 : Lp ℂ 2 (ouMeasure a))‖ ^ 2 ≤ M_φ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_snd_le _).trans hφ_norm) 2
  have hcc_mul : c_c * ‖(φ1 : Lp ℂ 2 (ouMeasure a))‖ ^ 2 + c_c * ‖(φ2 : Lp ℂ 2 (ouMeasure a))‖ ^ 2 +
      c_c * ‖(W1 : Lp ℂ 2 (ouMeasure a))‖ ^ 2 + c_c * ‖(W2 : Lp ℂ 2 (ouMeasure a))‖ ^ 2 ≤
      6 * M_Jc * (M_φ ^ 2 + M_W ^ 2) := by
    have t1 := mul_le_mul_of_nonneg_left hφ1_sq hcc0
    have t2 := mul_le_mul_of_nonneg_left hφ2_sq hcc0
    have t3 := mul_le_mul_of_nonneg_left hW1_sq hcc0
    have t4 := mul_le_mul_of_nonneg_left hW2_sq hcc0
    simp only [c_c] at t1 t2 t3 t4; linarith only [t1, t2, t3, t4]
  have hcs_mul : c_s * ∫ t in Ioi (0 : ℝ), (Icc x_c x_h).indicator (fun s => gw a s * E s) t ≤
      540 * (K_h + 100) * (a + 1) ^ 3 * M_Js * M_W := by
    have := mul_le_mul_of_nonneg_left hIstrip_le hcs0
    simp only [c_s] at this; linarith only [this]
  have hch_mul : c_h * ∫ t in Ioi (0 : ℝ), gw a t * (1 + t) ^ 4 ≤ 144 * M_Jh * M_h := by
    have := mul_le_mul_of_nonneg_left hIpoly4_le hch0
    simp only [c_h] at this; linarith only [this]
  linarith only [hord, hburn_le, hint_le, hcc_mul, hcs_mul, hch_mul]

set_option maxHeartbeats 800000 in
/-- **Single-column spatial energy and dilation-norm engine (`centralenvv4:spatialnorm`)**:
from `(lam - 𝓛) W = F_ord + C_r hB` with polynomial `‖W‖`, strip values, hot envelopes (values +
derivatives), and forcing bounds, proves polynomial Gaussian bounds on
`formNormSq W1`, `formNormSq W2`, `‖Pr.SE.op W1‖`, `a ‖x W_k‖`, and `‖dilOp ha W_k‖`!
Works identically for `W_i` and (with `F_ord = 0, hB = 0, J = 0`) for `φ_s, φ_amp`. -/
lemma spatial_energy_and_dil_at
    {a ν μ Ps Cq K_h H lam M_W M_h M_ord M_φ M_Jc M_Js M_Jh : ℝ} {E Ff f f' J : ℝ → ℝ}
    (Pr : CoupledProfile) (ha : 0 < a) (ha800 : 800 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hDir : DirectHyp a ν μ Ps innerC0 Cq E Ff f f')
    (hPE : Pr.E = E) (hPF : ∀ x ≥ 0, Pr.F x = Ff x) (hPμ : Pr.μ = μ)
    (hEc : ContinuousOn E (Ici 0)) (hE_pos : ∀ x ≥ 0, 0 < E x)
    (hPs100 : 100 ≤ Ps) (hKh100 : 100 ≤ K_h) (hH2 : 2 ≤ H) (_hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hlam1 : |lam| ≤ 1)
    (hMW0 : 0 ≤ M_W) (hMh0 : 0 ≤ M_h) (hMord0 : 0 ≤ M_ord) (hMφ0 : 0 ≤ M_φ)
    (hMJc0 : 0 ≤ M_Jc) (hMJs0 : 0 ≤ M_Js) (hMJh0 : 0 ≤ M_Jh)
    (hP_xc_pos : 0 < xof Ps innerC0 (-(100 * Real.log Ps)))
    (hP_xc_le_xh : xof Ps innerC0 (-(100 * Real.log Ps)) ≤ xof Ps innerC0 (K_h * Real.log Ps))
    (hP_xh1 : 1 ≤ xof Ps innerC0 (K_h * Real.log Ps))
    (hP_xh32 : xof Ps innerC0 (K_h * Real.log Ps) ≤ 3 / 2)
    (hlogPs_le : Real.log Ps ≤ a + 1) (hP_aT : 102 * a * (a + 1) ≤ Ps)
    (hCq_strip : Cq * a ^ 6 * (1 + 100 * Real.log Ps) ≤ Ps)
    (hCq_cold : Cq * Ps ^ (-97 : ℝ) ≤ 1)
    (hfh_hot : ∀ x ≥ xof Ps innerC0 (K_h * Real.log Ps), f x ≤ Ps ^ (-2 : ℝ) * (1 + x) ^ (1 / 4 : ℝ))
    (W φ : (ouDomain ha).prod (ouDomain ha))
    (F_ord : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) (hB : Lp ℂ 2 (ouMeasure a))
    (heq : (lam : ℂ) • (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) -
      coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
        (Pr.Rm (ν := ν) (by linarith)) W = F_ord + R10.burnSource ν Pr hB)
    (hW_norm : ‖(W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ M_W)
    (hφ_norm : ‖(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ M_φ)
    (hFord_norm : ‖F_ord‖ ≤ M_ord)
    (hSE_ae : (Pr.SE.op hB : ℝ → ℂ) =ᵐ[ouMeasure a] fun t => (J t : ℂ))
    (hW_strip : ∀ x ∈ Icc (xof Ps innerC0 (-(100 * Real.log Ps))) (xof Ps innerC0 (K_h * Real.log Ps)),
      ‖ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤ M_W ∧
      ‖ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤ M_W)
    (hW_hot : ∀ x ≥ xof Ps innerC0 (K_h * Real.log Ps),
      ‖ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤
        M_h * Ps ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) ∧
      ‖ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤ M_h * (1 + x) ∧
      ‖(x : ℂ) * ouRepD ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤
        M_h * (1 + x) ^ (5 / 4 : ℝ) ∧
      ‖(x : ℂ) * ouRepD ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤ M_h * (1 + x))
    (hJ_cold : ∀ x ∈ Icc (0 : ℝ) (xof Ps innerC0 (-(100 * Real.log Ps))),
      |J x| ≤ M_Jc * (‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ +
        ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖))
    (hJ_strip : ∀ x ∈ Icc (xof Ps innerC0 (-(100 * Real.log Ps))) (xof Ps innerC0 (K_h * Real.log Ps)),
      |J x| ≤ M_Js * E x)
    (hJ_hot : ∀ x ≥ xof Ps innerC0 (K_h * Real.log Ps), |J x| ≤ M_Jh * (1 + x) ^ (1 / 2 : ℝ)) :
    let W1 : ouDomain ha := ⟨(W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1,
      (Submodule.mem_prod.mp W.2).1⟩
    let W2 : ouDomain ha := ⟨(W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2,
      (Submodule.mem_prod.mp W.2).2⟩
    let E_tot : ℝ := 2 * ((a + 12) * M_W ^ 2 + 120000 * (K_h + 100) * (a + 1) ^ 4 * M_W ^ 2 +
      4800 * M_h ^ 2 + 2 * M_W * M_ord + 6 * M_Jc * (M_φ ^ 2 + M_W ^ 2) +
      540 * (K_h + 100) * (a + 1) ^ 3 * M_Js * M_W + 144 * M_Jh * M_h)
    formNormSq ha (W1 : Lp ℂ 2 (ouMeasure a)) ≤ E_tot ∧
    formNormSq ha (W2 : Lp ℂ 2 (ouMeasure a)) ≤ E_tot ∧
    ‖Pr.SE.op (W1 : Lp ℂ 2 (ouMeasure a))‖ ^ 2 ≤ E_tot ∧
    a ^ 2 * ∫ x : ℝ, ‖(x : ℂ) * ouRep ha (W1 : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2 ∂(ouMeasure a) ≤
      4 * E_tot + 2 * a * M_W ^ 2 ∧
    a ^ 2 * ∫ x : ℝ, ‖(x : ℂ) * ouRep ha (W2 : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2 ∂(ouMeasure a) ≤
      4 * E_tot + 2 * a * M_W ^ 2 ∧
    ‖dilOp ha W1‖ ^ 2 ≤ 4 * E_tot + 48 * M_h ^ 2 ∧
    ‖dilOp ha W2‖ ^ 2 ≤ 4 * E_tot + 48 * M_h ^ 2 := by
  intro W1 W2 E_tot
  have hν0 : 0 < ν := by linarith only [hν1]
  have hPs0 : 0 < Ps := by linarith only [hPs100]
  have hPs1 : 1 ≤ Ps := by linarith only [hPs100]
  let F := F_ord + R10.burnSource ν Pr hB
  -- Real forms of `W1` and `W2`
  have h1 := congrArg Prod.fst heq
  simp only [Prod.fst_sub, Prod.smul_fst, coupledOp, blockOp, Prod.fst_add, couplingOp_apply] at h1
  have hneg1 : -(commonOp ha hν1 hν2.le Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound W1) =
      F.1 - (lam : ℂ) • (W1 : Lp ℂ 2 (ouMeasure a)) + Pr.Bm.op (W2 : Lp ℂ 2 (ouMeasure a)) := by
    change (lam : ℂ) • (W1 : Lp ℂ 2 (ouMeasure a)) -
      (commonOp ha hν1 hν2.le Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound W1 +
        Pr.Bm.op (W2 : Lp ℂ 2 (ouMeasure a))) = F.1 at h1
    rw [← h1]; abel
  have h2 := congrArg Prod.snd heq
  simp only [Prod.snd_sub, Prod.smul_snd, coupledOp, blockOp, Prod.snd_add, couplingOp_apply] at h2
  have hneg2 : -(ouGen ha W2) =
      F.2 - (lam : ℂ) • (W2 : Lp ℂ 2 (ouMeasure a)) +
        (Pr.Cm hν0).op (W1 : Lp ℂ 2 (ouMeasure a)) + (Pr.Rm hν0).op (W2 : Lp ℂ 2 (ouMeasure a)) := by
    change (lam : ℂ) • (W2 : Lp ℂ 2 (ouMeasure a)) -
      (ouGen ha W2 + ((Pr.Cm hν0).op (W1 : Lp ℂ 2 (ouMeasure a)) +
        (Pr.Rm hν0).op (W2 : Lp ℂ 2 (ouMeasure a)))) = F.2 at h2
    rw [← h2]; abel
  -- Evaluate LHS real forms
  have hrf1 := commonOp_realform_integral ha hν1 hν2.le Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound Pr.μ W1
  rw [← norm_SE_op_sq_eq ha Pr W1,
    (norm_sq_eq_integral_ouRep ha (mem_formDomain_of_ouDomain ha W1)).symm, (ouRepD_L2 ha W1).2] at hrf1
  have hrf2 : (inner ℂ (W2 : Lp ℂ 2 (ouMeasure a)) (-(ouGen ha W2))).re =
      formNormSq ha (W2 : Lp ℂ 2 (ouMeasure a)) := by
    rw [inner_neg_ouGen_self ha W2, Complex.ofReal_re]
  have hx1_nonneg : 0 ≤ (1 - ν) * a ^ 2 / 2 *
      ∫ x : ℝ, ‖(x : ℂ) * ouRep ha (W1 : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2 ∂(ouMeasure a) :=
    mul_nonneg (by nlinarith only [hν2, sq_nonneg a]) (integral_nonneg fun _ => sq_nonneg _)
  -- Rewrite RHS via `hneg1, hneg2`
  have hrhs1 : (inner ℂ (W1 : Lp ℂ 2 (ouMeasure a))
      (-(commonOp ha hν1 hν2.le Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound W1))).re =
      (inner ℂ (W1 : Lp ℂ 2 (ouMeasure a)) F.1).re - lam * ‖(W1 : Lp ℂ 2 (ouMeasure a))‖ ^ 2 +
      (inner ℂ (W1 : Lp ℂ 2 (ouMeasure a)) (Pr.Bm.op (W2 : Lp ℂ 2 (ouMeasure a)))).re := by
    rw [hneg1, inner_add_right, inner_sub_right, inner_smul_right, inner_self_ofReal,
      ← Complex.ofReal_mul, Complex.add_re, Complex.sub_re, Complex.ofReal_re]
  have hrhs2 : (inner ℂ (W2 : Lp ℂ 2 (ouMeasure a)) (-(ouGen ha W2))).re =
      (inner ℂ (W2 : Lp ℂ 2 (ouMeasure a)) F.2).re - lam * ‖(W2 : Lp ℂ 2 (ouMeasure a))‖ ^ 2 +
      (inner ℂ (W2 : Lp ℂ 2 (ouMeasure a)) ((Pr.Cm hν0).op (W1 : Lp ℂ 2 (ouMeasure a)))).re +
      (inner ℂ (W2 : Lp ℂ 2 (ouMeasure a)) ((Pr.Rm hν0).op (W2 : Lp ℂ 2 (ouMeasure a)))).re := by
    rw [hneg2, inner_add_right, inner_add_right, inner_sub_right, inner_smul_right, inner_self_ofReal,
      ← Complex.ofReal_mul, Complex.add_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re]
  -- Bound reaction + forcing pairings
  have hreac := real_form_reaction_bound_at Pr ha ha800 hν1 hν2 hDir hPE hPF hEc hE_pos
    hPs100 hKh100 hH2 hMW0 hMh0 hP_xc_pos hP_xc_le_xh hP_xh1 hP_xh32 hlogPs_le hP_aT
    hCq_strip hCq_cold hfh_hot W hW_norm hW_strip (fun x hx => ⟨(hW_hot x hx).1, (hW_hot x hx).2.1⟩)
  have hP_negH_le1 : Ps ^ (-H) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by linarith only [hH2])
  have hfor := real_form_forcing_bound_at Pr ha ha800 hν1 hν2 hDir hEc hE_pos hPs100 hKh100
    hMW0 hMh0 hMord0 hMφ0 hMJc0 hMJs0 hMJh0 hP_xc_pos hP_xc_le_xh hP_xh1 hlogPs_le hP_aT
    W φ F_ord hB hW_norm hφ_norm hFord_norm hSE_ae hW_strip
    (fun x hx => ⟨(hW_hot x hx).1.trans (by
      calc M_h * Ps ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) = M_h * (1 + x) ^ (5 / 4 : ℝ) * Ps ^ (-H) := by ring
        _ ≤ M_h * (1 + x) ^ (5 / 4 : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hP_negH_le1 (mul_nonneg hMh0 (Real.rpow_nonneg (by linarith only [hP_xh1, hx]) _))
        _ = M_h * (1 + x) ^ (5 / 4 : ℝ) := mul_one _), (hW_hot x hx).2.1⟩)
    hJ_cold hJ_strip hJ_hot
  -- Bound quadratic `‖W‖²` terms
  have hW1_sq : ‖(W1 : Lp ℂ 2 (ouMeasure a))‖ ^ 2 ≤ M_W ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_fst_le _).trans hW_norm) 2
  have hW2_sq : ‖(W2 : Lp ℂ 2 (ouMeasure a))‖ ^ 2 ≤ M_W ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_snd_le _).trans hW_norm) 2
  have hquad1 : ((1 - ν) * a / 2 + Pr.μ - lam) * ‖(W1 : Lp ℂ 2 (ouMeasure a))‖ ^ 2 ≤ (a + 3) * M_W ^ 2 := by
    have hc : (1 - ν) * a / 2 + Pr.μ - lam ≤ a + 3 := by
      rw [hPμ]; nlinarith only [hν1, ha, hμ1, (abs_le.mp hlam1).1]
    exact (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hW1_sq (by linarith only [ha]))
  have hquad2 : (-lam) * ‖(W2 : Lp ℂ 2 (ouMeasure a))‖ ^ 2 ≤ M_W ^ 2 := by
    have hc : -lam ≤ 1 := by linarith only [(abs_le.mp hlam1).1]
    exact (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans (by linarith only [hW2_sq])
  -- Combine into `1/2 * (D(W1) + D(W2) + ‖SE W1‖²) ≤ E_tot / 2`
  have hD1_0 : 0 ≤ formNormSq ha (W1 : Lp ℂ 2 (ouMeasure a)) := formNormSq_nonneg' ha _
  have hD2_0 : 0 ≤ formNormSq ha (W2 : Lp ℂ 2 (ouMeasure a)) := formNormSq_nonneg' ha _
  have hSE_0 : 0 ≤ ‖Pr.SE.op (W1 : Lp ℂ 2 (ouMeasure a))‖ ^ 2 := sq_nonneg _
  have hνD1 : 1 / 2 * formNormSq ha (W1 : Lp ℂ 2 (ouMeasure a)) ≤
      ν * formNormSq ha (W1 : Lp ℂ 2 (ouMeasure a)) := mul_le_mul_of_nonneg_right hν1 hD1_0
  have hhalf : 1 / 2 * (formNormSq ha (W1 : Lp ℂ 2 (ouMeasure a)) +
      formNormSq ha (W2 : Lp ℂ 2 (ouMeasure a)) + ‖Pr.SE.op (W1 : Lp ℂ 2 (ouMeasure a))‖ ^ 2) ≤
      E_tot / 2 := by
    simp only [E_tot]
    linarith only [hrf1, hrf2, hrhs1, hrhs2, hx1_nonneg, hreac, hfor, hquad1, hquad2, hνD1, hD2_0, hSE_0]
  have hD1_le : formNormSq ha (W1 : Lp ℂ 2 (ouMeasure a)) ≤ E_tot := by linarith only [hhalf, hD2_0, hSE_0]
  have hD2_le : formNormSq ha (W2 : Lp ℂ 2 (ouMeasure a)) ≤ E_tot := by linarith only [hhalf, hD1_0, hSE_0]
  have hSE_le : ‖Pr.SE.op (W1 : Lp ℂ 2 (ouMeasure a))‖ ^ 2 ≤ E_tot := by linarith only [hhalf, hD1_0, hD2_0]
  -- Moment bounds from `moment_sq_le_formNormSq`
  have hM1 : a ^ 2 * ∫ x : ℝ, ‖(x : ℂ) * ouRep ha (W1 : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2 ∂(ouMeasure a) ≤
      4 * E_tot + 2 * a * M_W ^ 2 := by
    have h1 := moment_sq_le_formNormSq ha W1
    have h2 := mul_le_mul_of_nonneg_left hW1_sq (by linarith only [ha] : 0 ≤ 2 * a)
    linarith only [h1, hD1_le, h2]
  have hM2 : a ^ 2 * ∫ x : ℝ, ‖(x : ℂ) * ouRep ha (W2 : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2 ∂(ouMeasure a) ≤
      4 * E_tot + 2 * a * M_W ^ 2 := by
    have h1 := moment_sq_le_formNormSq ha W2
    have h2 := mul_le_mul_of_nonneg_left hW2_sq (by linarith only [ha] : 0 ≤ 2 * a)
    linarith only [h1, hD2_le, h2]
  -- Dilation norm `‖dilOp ha Wk‖² ≤ 4 * E_tot + 48 * M_h²` by splitting `[0, 2]` vs `(2, ∞)`
  obtain ⟨hIpoly4, hIpoly4_le⟩ := integral_gw_poly4_le ha800
  have hdil_comp : ∀ (y : ouDomain ha),
      formNormSq ha (y : Lp ℂ 2 (ouMeasure a)) ≤ E_tot →
      (∀ x : ℝ, 2 ≤ x → ‖(x : ℂ) * ouRepD ha y x‖ ^ 2 ≤ M_h ^ 2 * (1 + x) ^ 4) →
      ‖dilOp ha y‖ ^ 2 ≤ 4 * E_tot + 48 * M_h ^ 2 := by
    intro y hyD hy_hot
    have hD_int : IntegrableOn (fun t => gw a t * ‖ouRepD ha y t‖ ^ 2) (Ioi 0) := by
      have hm := (ouRepD_L2 ha y).1
      have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
      exact (integrableOn_ouW_mul ha hi).congr_fun (fun t _ => by dsimp only; rw [ouW_eq_gw a t]) measurableSet_Ioi
    have hD_eq : ∫ t in Ioi (0 : ℝ), gw a t * ‖ouRepD ha y t‖ ^ 2 = formNormSq ha (y : Lp ℂ 2 (ouMeasure a)) := by
      rw [← (ouRepD_L2 ha y).2, integral_ouMeasure]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by rw [smul_eq_mul, ouW_eq_gw a t]
    have hdil_int : IntegrableOn (fun t => gw a t * ‖(t : ℂ) * ouRepD ha y t‖ ^ 2) (Ioi 0) := by
      have hm := (Lp.memLp (dilOp ha y)).ae_eq (dilOp_ae ha y)
      have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
      exact (integrableOn_ouW_mul ha hi).congr_fun (fun t _ => by dsimp only; rw [ouW_eq_gw a t]) measurableSet_Ioi
    have hdil_eq : ‖dilOp ha y‖ ^ 2 = ∫ t in Ioi (0 : ℝ), gw a t * ‖(t : ℂ) * ouRepD ha y t‖ ^ 2 := by
      rw [norm_sq_eq_integral]
      have hae : (fun t => ‖(dilOp ha y : ℝ → ℂ) t‖ ^ 2) =ᵐ[ouMeasure a]
          fun t => ‖(t : ℂ) * ouRepD ha y t‖ ^ 2 :=
        (dilOp_ae ha y).mono fun t ht => by dsimp only; rw [ht]
      rw [integral_congr_ae hae, integral_ouMeasure]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by rw [smul_eq_mul, ouW_eq_gw a t]
    rw [hdil_eq]
    have hdom_int : IntegrableOn (fun t => 4 * (gw a t * ‖ouRepD ha y t‖ ^ 2) +
        M_h ^ 2 * (gw a t * (1 + t) ^ 4)) (Ioi 0) :=
      (hD_int.const_mul 4).add (hIpoly4.const_mul (M_h ^ 2))
    have hdom := setIntegral_mono_on hdil_int hdom_int
      measurableSet_Ioi fun t ht => by
      have ht0 : 0 ≤ t := le_of_lt ht
      have hgw0 : 0 ≤ gw a t := (gw_pos a t).le
      rcases le_or_gt t 2 with ht2 | ht2
      · have h1 : ‖(t : ℂ) * ouRepD ha y t‖ ^ 2 ≤ 4 * ‖ouRepD ha y t‖ ^ 2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0, mul_pow]
          exact mul_le_mul_of_nonneg_right (by nlinarith only [ht0, ht2]) (sq_nonneg _)
        have h2 := mul_le_mul_of_nonneg_left h1 hgw0
        have h3 : 0 ≤ M_h ^ 2 * (gw a t * (1 + t) ^ 4) := by positivity
        linarith only [h2, h3]
      · have h1 := hy_hot t ht2.le
        have h2 := mul_le_mul_of_nonneg_left h1 hgw0
        have h3 : 0 ≤ 4 * (gw a t * ‖ouRepD ha y t‖ ^ 2) := by positivity
        linarith only [h2, h3]
    rw [integral_add (hD_int.const_mul 4) (hIpoly4.const_mul (M_h ^ 2)),
      integral_const_mul, integral_const_mul, hD_eq] at hdom
    have h1 := mul_le_mul_of_nonneg_left hIpoly4_le (sq_nonneg M_h)
    linarith only [hdom, hyD, h1]
  have hdil1 : ‖dilOp ha W1‖ ^ 2 ≤ 4 * E_tot + 48 * M_h ^ 2 := by
    refine hdil_comp W1 hD1_le fun x hx => ?_
    have hxh_x : xof Ps innerC0 (K_h * Real.log Ps) ≤ x := hP_xh32.trans (by linarith only [hx])
    have h1 := (hW_hot x hxh_x).2.2.1
    have h54_2 : (1 + x) ^ (5 / 4 : ℝ) ≤ (1 + x) ^ 2 := by
      calc (1 + x) ^ (5 / 4 : ℝ) ≤ (1 + x) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx]) (by norm_num)
        _ = (1 + x) ^ 2 := by exact_mod_cast Real.rpow_natCast (1 + x) 2
    have h2 : ‖(x : ℂ) * ouRepD ha W1 x‖ ≤ M_h * (1 + x) ^ 2 :=
      h1.trans (mul_le_mul_of_nonneg_left h54_2 hMh0)
    calc ‖(x : ℂ) * ouRepD ha W1 x‖ ^ 2 ≤ (M_h * (1 + x) ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ = M_h ^ 2 * (1 + x) ^ 4 := by ring
  have hdil2 : ‖dilOp ha W2‖ ^ 2 ≤ 4 * E_tot + 48 * M_h ^ 2 := by
    refine hdil_comp W2 hD2_le fun x hx => ?_
    have hxh_x : xof Ps innerC0 (K_h * Real.log Ps) ≤ x := hP_xh32.trans (by linarith only [hx])
    have h1 := (hW_hot x hxh_x).2.2.2
    have h1_2 : 1 + x ≤ (1 + x) ^ 2 := by nlinarith only [hx]
    have h2 : ‖(x : ℂ) * ouRepD ha W2 x‖ ≤ M_h * (1 + x) ^ 2 :=
      h1.trans (mul_le_mul_of_nonneg_left h1_2 hMh0)
    calc ‖(x : ℂ) * ouRepD ha W2 x‖ ^ 2 ≤ (M_h * (1 + x) ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ = M_h ^ 2 * (1 + x) ^ 4 := by ring
  exact ⟨hD1_le, hD2_le, hSE_le, hM1, hM2, hdil1, hdil2⟩

/-! ### Section 2: First-order Gaussian integrating-factor derivative bound & compact dilation -/

/-- **Universal interval derivative bound** (`paper.txt` lines 18091–18113):
if `Y'' = κ x Y' + g` on `(α, β)` (`0 ≤ α < β`, `κ > 0`), with `|Y| ≤ M_Y` and `|g| ≤ M_g`
on `[α, β]`, then for EVERY `x ∈ [α, β]`,
`|Y'(x)| ≤ exp (κ (β² - α²) / 2) * (2 M_Y / (β - α) + (β - α) M_g)`. -/
lemma first_order_interval_deriv_bound {α β κ M_Y M_g : ℝ} {Y Y' g : ℝ → ℝ}
    (hα0 : 0 ≤ α) (hαβ : α < β) (hκ : 0 < κ) (_hMY0 : 0 ≤ M_Y) (hMg0 : 0 ≤ M_g)
    (hYc : ContinuousOn Y (Icc α β)) (hY'c : ContinuousOn Y' (Icc α β))
    (hgc : ContinuousOn g (Icc α β))
    (hY1 : ∀ x ∈ Ioo α β, HasDerivAt Y (Y' x) x)
    (hY2 : ∀ x ∈ Ioo α β, HasDerivAt Y' (κ * x * Y' x + g x) x)
    (hY_bd : ∀ x ∈ Icc α β, |Y x| ≤ M_Y)
    (hg_bd : ∀ x ∈ Icc α β, |g x| ≤ M_g) :
    ∀ x ∈ Icc α β,
      |Y' x| ≤ Real.exp (κ * (β ^ 2 - α ^ 2) / 2) * (2 * M_Y / (β - α) + (β - α) * M_g) := by
  have hlen : 0 < β - α := sub_pos.mpr hαβ
  -- Mean value theorem produces `c ∈ (α, β)` with `|Y'(c)| ≤ 2 M_Y / (β - α)`
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope Y Y' hαβ hYc (fun x hx => hY1 x hx)
  have hY'c_bd : |Y' c| ≤ 2 * M_Y / (β - α) := by
    rw [hc_eq, abs_div, abs_of_pos hlen]
    refine div_le_div_of_nonneg_right ?_ hlen.le
    calc |Y β - Y α| ≤ |Y β| + |Y α| := abs_sub _ _
      _ ≤ M_Y + M_Y := add_le_add (hY_bd β ⟨hαβ.le, le_rfl⟩) (hY_bd α ⟨le_rfl, hαβ.le⟩)
      _ = 2 * M_Y := by ring
  -- Integrating factor `Φ(t) = gw κ t * Y'(t)` satisfies `Φ'(t) = gw κ t * g(t)` on `(α, β)`
  let Φ : ℝ → ℝ := fun t => gw κ t * Y' t
  have hΦc : ContinuousOn Φ (Icc α β) := ((continuous_gw κ).continuousOn).mul hY'c
  have hΦ' : ∀ t ∈ Ioo α β, HasDerivAt Φ (gw κ t * g t) t := fun t ht => by
    have h1 := (hasDerivAt_gw κ t).mul (hY2 t ht)
    refine h1.congr_deriv ?_; ring
  have hint_g : ContinuousOn (fun t => gw κ t * g t) (Icc α β) :=
    ((continuous_gw κ).continuousOn).mul hgc
  have hgw_mon : ∀ t ∈ Icc α β, gw κ β ≤ gw κ t ∧ gw κ t ≤ gw κ α := fun t ht => by
    unfold gw
    have h1 : α ^ 2 ≤ t ^ 2 := by nlinarith only [hα0, ht.1]
    have h2 : t ^ 2 ≤ β ^ 2 := by nlinarith only [hα0, ht.1, ht.2]
    exact ⟨Real.exp_le_exp.mpr (by nlinarith only [hκ, h2]),
      Real.exp_le_exp.mpr (by nlinarith only [hκ, h1])⟩
  intro x hx
  -- Apply FTC on `[min c x, max c x] ⊆ [α, β]`
  have hFTC : |Φ x - Φ c| ≤ gw κ α * (β - α) * M_g := by
    have hdiff_eq : Φ x - Φ c = ∫ t in c..x, gw κ t * g t := by
      have hsub : uIcc c x ⊆ Icc α β := uIcc_subset_Icc ⟨hc_mem.1.le, hc_mem.2.le⟩ hx
      have hint_cx : IntervalIntegrable (fun t => gw κ t * g t) volume c x :=
        (hint_g.mono hsub).intervalIntegrable
      have hΦ_u : ContinuousOn Φ (uIcc c x) := hΦc.mono hsub
      have hΦ'_u : ∀ t ∈ Ioo (min c x) (max c x), HasDerivAt Φ (gw κ t * g t) t := fun t ht =>
        hΦ' t ⟨lt_of_le_of_lt (le_min hc_mem.1.le hx.1) ht.1,
          lt_of_lt_of_le ht.2 (max_le hc_mem.2.le hx.2)⟩
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        (a := min c x) (b := max c x) (min_le_max)
        (hΦc.mono (Icc_subset_Icc (le_min hc_mem.1.le hx.1) (max_le hc_mem.2.le hx.2)))
        hΦ'_u ((hint_g.mono (Icc_subset_Icc (le_min hc_mem.1.le hx.1) (max_le hc_mem.2.le hx.2))).intervalIntegrable_of_Icc min_le_max)).symm |> fun h => by
        rcases le_total c x with hcx | hxc
        · rw [min_eq_left hcx, max_eq_right hcx] at h; exact h
        · rw [min_eq_right hxc, max_eq_left hxc] at h
          rw [intervalIntegral.integral_symm, ← h]; ring
    rw [hdiff_eq]
    have hsub : uIcc c x ⊆ Icc α β := uIcc_subset_Icc ⟨hc_mem.1.le, hc_mem.2.le⟩ hx
    have hbd : ∀ t ∈ uIcc c x, ‖gw κ t * g t‖ ≤ gw κ α * M_g := fun t ht => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos κ t)]
      exact mul_le_mul (hgw_mon t (hsub ht)).2 (hg_bd t (hsub ht)) (abs_nonneg _) (gw_pos κ α).le
    have hlen_cx : |x - c| ≤ β - α :=
      abs_le.mpr ⟨by linarith only [hx.1, hc_mem.2], by linarith only [hx.2, hc_mem.1]⟩
    calc |∫ t in c..x, gw κ t * g t|
        = ‖∫ t in c..x, gw κ t * g t‖ := (Real.norm_eq_abs _).symm
      _ ≤ (gw κ α * M_g) * |x - c| := intervalIntegral.norm_integral_le_of_norm_le_const fun t ht =>
          hbd t (uIoc_subset_uIcc ht)
      _ ≤ (gw κ α * M_g) * (β - α) := mul_le_mul_of_nonneg_left hlen_cx (mul_nonneg (gw_pos κ α).le hMg0)
      _ = gw κ α * (β - α) * M_g := by ring
  have hΦx : |Φ x| ≤ gw κ α * (2 * M_Y / (β - α) + (β - α) * M_g) := by
    have htri : |Φ x| ≤ |Φ c| + |Φ x - Φ c| := by
      have := abs_add_le (Φ c) (Φ x - Φ c); rwa [add_sub_cancel] at this
    have hΦc_bd : |Φ c| ≤ gw κ α * (2 * M_Y / (β - α)) := by
      simp only [Φ, abs_mul, abs_of_pos (gw_pos κ c)]
      exact mul_le_mul (hgw_mon c ⟨hc_mem.1.le, hc_mem.2.le⟩).2 hY'c_bd (abs_nonneg _) (gw_pos κ α).le
    linarith only [htri, hΦc_bd, hFTC]
  have hlow : gw κ β * |Y' x| ≤ |Φ x| := by
    simp only [Φ, abs_mul, abs_of_pos (gw_pos κ x)]
    exact mul_le_mul_of_nonneg_right (hgw_mon x hx).1 (abs_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left (hlow.trans hΦx) (Real.exp_pos (κ * β ^ 2 / 2)).le
  have hcan1 : Real.exp (κ * β ^ 2 / 2) * gw κ β = 1 := by
    unfold gw; rw [← Real.exp_add, show κ * β ^ 2 / 2 + -(κ * β ^ 2) / 2 = 0 by ring, Real.exp_zero]
  have hcan2 : Real.exp (κ * β ^ 2 / 2) * gw κ α = Real.exp (κ * (β ^ 2 - α ^ 2) / 2) := by
    unfold gw; rw [← Real.exp_add]; congr 1; ring
  rw [← mul_assoc, hcan1, one_mul, ← mul_assoc, hcan2] at hmul
  exact hmul

set_option maxHeartbeats 800000 in
/-- **Single-column compact dilation bound on `[0, 3]` (`centralenvv4:compact`)**:
combines `conjRep_pow_four_le` + `first_order_interval_deriv_bound` on `[0, x_c]` (`δ = 1/(4a)`),
`first_order_interval_deriv_bound` on `[x_c, x_h]` (`δ = 1/P`), and hot derivative bounds on
`[x_h, 3]` to prove `|u'(x)| + |v'(x)| ≤ M_comp * P` and `|x u'(x)| + |x v'(x)| ≤ 3 * M_comp * P`
on `[0, 3]`. -/
lemma spatial_compact_dil_at
    {a ν μ Ps Cq K_h lam M_W M_E M_Fc M_Fs M_hd : ℝ} {E Ff f f' Fu Fv : ℝ → ℝ}
    (Pr : CoupledProfile) (ha : 0 < a) (ha800 : 800 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hDir : DirectHyp a ν μ Ps innerC0 Cq E Ff f f')
    (hPE : Pr.E = E) (hPF : ∀ x ≥ 0, Pr.F x = Ff x) (hPμ : Pr.μ = μ)
    (hEc : ContinuousOn E (Ici 0)) (hFc : ContinuousOn Ff (Ici 0))
    (hFuc : ContinuousOn Fu (Ici 0)) (hFvc : ContinuousOn Fv (Ici 0))
    (hPs100 : 100 ≤ Ps) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hlam1 : |lam| ≤ 1)
    (hMW0 : 0 ≤ M_W) (hME0 : 0 ≤ M_E) (hMFc0 : 0 ≤ M_Fc) (hMFs0 : 0 ≤ M_Fs) (hMhd0 : 0 ≤ M_hd)
    (hP_drift : 10000 * a ≤ Ps)
    (hP_xc_half : 1 / 2 ≤ xof Ps innerC0 (-(100 * Real.log Ps)))
    (hP_xc_1 : xof Ps innerC0 (-(100 * Real.log Ps)) ≤ 1)
    (_hP_xh1 : 1 ≤ xof Ps innerC0 (K_h * Real.log Ps))
    (hP_xh32 : xof Ps innerC0 (K_h * Real.log Ps) ≤ 3 / 2)
    (hP_gap : 2 / Ps ≤ xof Ps innerC0 (K_h * Real.log Ps) - xof Ps innerC0 (-(100 * Real.log Ps)))
    (hlogPs_le : Real.log Ps ≤ a + 1)
    (hCq_strip : Cq * a ^ 6 * (1 + 100 * Real.log Ps) ≤ Ps)
    (hCq_cold : Cq * Ps ^ (-97 : ℝ) ≤ 1)
    (W : (ouDomain ha).prod (ouDomain ha))
    (hstar : star (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) =
      (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hW_norm : ‖(W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ M_W)
    (hD1 : formNormSq ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 ≤ M_E ^ 2)
    (hD2 : formNormSq ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 ≤ M_E ^ 2)
    (hode_u : ∀ x > 0,
      HasDerivAt (fun t => (ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 t).re)
        (ouRepD ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re x ∧
      HasDerivAt (fun t => (ouRepD ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 t).re)
        ((a * x * (ouRepD ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re +
          (Pr.E x + lam - Pr.μ) * (ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re +
          Pr.F x * (ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re - Fu x) / ν) x)
    (hode_v : ∀ x > 0,
      HasDerivAt (fun t => (ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 t).re)
        (ouRepD ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re x ∧
      HasDerivAt (fun t => (ouRepD ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 t).re)
        (a * x * (ouRepD ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re +
          (lam - ν⁻¹ * Pr.F x) * (ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re -
          ν⁻¹ * Pr.E x * (ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re - Fv x) x)
    (hW_strip : ∀ x ∈ Icc (xof Ps innerC0 (-(100 * Real.log Ps))) (xof Ps innerC0 (K_h * Real.log Ps)),
      ‖ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤ M_W ∧
      ‖ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤ M_W)
    (hF_cold : ∀ x ∈ Icc (0 : ℝ) (xof Ps innerC0 (-(100 * Real.log Ps))), |Fu x| + |Fv x| ≤ M_Fc)
    (hF_strip : ∀ x ∈ Icc (xof Ps innerC0 (-(100 * Real.log Ps))) (xof Ps innerC0 (K_h * Real.log Ps)),
      |Fu x| + |Fv x| ≤ M_Fs * Ps ^ 2)
    (hW_hot_d : ∀ x ∈ Icc (xof Ps innerC0 (K_h * Real.log Ps)) 3,
      |(ouRepD ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re| +
      |(ouRepD ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re| ≤ M_hd) :
    let u' := fun t => (ouRepD ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 t).re
    let v' := fun t => (ouRepD ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 t).re
    let M_d : ℝ := 2000 * (a + 1) ^ 2 * (M_W + M_E + M_Fc + M_Fs + M_hd + 1)
    ∀ x ∈ Icc (0 : ℝ) 3,
      |u' x| + |v' x| ≤ M_d * Ps ∧
      |x * u' x| + |x * v' x| ≤ 3 * M_d * Ps := by
  intro u' v' M_d
  have hν0 : 0 < ν := by linarith only [hν1]
  have hνi_le2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith only [hν1]
  have hPs0 : 0 < Ps := by linarith only [hPs100]
  have hPs1 : 1 ≤ Ps := by linarith only [hPs100]
  let W1 : ouDomain ha := ⟨(W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1,
    (Submodule.mem_prod.mp W.2).1⟩
  let W2 : ouDomain ha := ⟨(W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2,
    (Submodule.mem_prod.mp W.2).2⟩
  let u : ℝ → ℝ := fun t => (ouRep ha (W1 : Lp ℂ 2 (ouMeasure a)) t).re
  let v : ℝ → ℝ := fun t => (ouRep ha (W2 : Lp ℂ 2 (ouMeasure a)) t).re
  obtain ⟨h1_0, _⟩ := ouRep_re_of_star ha W1 (congrArg Prod.fst hstar)
  obtain ⟨h2_0, _⟩ := ouRep_re_of_star ha W2 (congrArg Prod.snd hstar)
  have huc : ContinuousOn u (Ici 0) :=
    Complex.continuous_re.comp_continuousOn (ouRep_spec ha (mem_formDomain_of_ouDomain ha W1)).1
  have hvc : ContinuousOn v (Ici 0) :=
    Complex.continuous_re.comp_continuousOn (ouRep_spec ha (mem_formDomain_of_ouDomain ha W2)).1
  have hu'c : ContinuousOn u' (Ici 0) :=
    Complex.continuous_re.comp_continuousOn (ouRep_domain ha W1).1
  have hv'c : ContinuousOn v' (Ici 0) :=
    Complex.continuous_re.comp_continuousOn (ouRep_domain ha W2).1
  let gu : ℝ → ℝ := fun x => ((E x + lam - μ) * u x + Ff x * v x - Fu x) / ν
  let gv : ℝ → ℝ := fun x => (lam - ν⁻¹ * Ff x) * v x - ν⁻¹ * E x * u x - Fv x
  have hguc : ContinuousOn gu (Ici 0) :=
    (((((hEc.add continuousOn_const).sub continuousOn_const).mul huc).add (hFc.mul hvc)).sub hFuc).div_const ν
  have hgvc : ContinuousOn gv (Ici 0) :=
    ((((continuousOn_const.sub (continuousOn_const.mul hFc)).mul hvc).sub
      ((continuousOn_const.mul hEc).mul huc)).sub hFvc)
  have hu2_g : ∀ x > 0, HasDerivAt u' (a / ν * x * u' x + gu x) x := fun x hx =>
    (hode_u x hx).2.congr_deriv (by unfold gu; rw [hPE, hPF x hx.le, hPμ]; ring)
  have hv2_g : ∀ x > 0, HasDerivAt v' (a * x * v' x + gv x) x := fun x hx =>
    (hode_v x hx).2.congr_deriv (by unfold gv; rw [hPE, hPF x hx.le]; ring)
  let x_c := xof Ps innerC0 (-(100 * Real.log Ps))
  let x_h := xof Ps innerC0 (K_h * Real.log Ps)
  -- Region 1: Cold `[0, x_c]` via `conjRep_pow_four_le` + `first_order_interval_deriv_bound` (`δ = 1/(4a)`)
  have hcold_val : ∀ x ∈ Icc (0 : ℝ) x_c,
      |u x| ≤ 24 * (a + 1) * (M_W + M_E + 1) * √Ps ∧
      |v x| ≤ 24 * (a + 1) * (M_W + M_E + 1) * √Ps := by
    have hexp_a4 : Real.exp (a / 4) ≤ 12 * √Ps := by
      have h1 : Real.exp (a / 2) ≤ 120 * Ps := by
        have hm := hDir.hm1.1
        have he : Real.exp (a / 2) * Real.exp (-(a / 2)) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have h2 := mul_le_mul_of_nonneg_left hm (Real.exp_pos (a / 2)).le
        have h3 : Real.exp (a / 2) * (Ps * Real.exp (-(a / 2))) = Ps := by
          rw [show Real.exp (a / 2) * (Ps * Real.exp (-(a / 2))) = Ps * (Real.exp (a / 2) * Real.exp (-(a / 2))) by ring, he, mul_one]
        linarith only [h2, h3]
      have hsq : Real.exp (a / 4) = √(Real.exp (a / 2)) := by
        rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
      rw [hsq]
      calc √(Real.exp (a / 2)) ≤ √(120 * Ps) := Real.sqrt_le_sqrt h1
        _ ≤ √(144 * Ps) := Real.sqrt_le_sqrt (by linarith only [hPs0])
        _ = 12 * √Ps := by rw [Real.sqrt_mul (by norm_num), show (144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hcomp : ∀ (y : ouDomain ha), ‖(y : Lp ℂ 2 (ouMeasure a))‖ ≤ M_W →
        formNormSq ha (y : Lp ℂ 2 (ouMeasure a)) ≤ M_E ^ 2 →
        ∀ x ∈ Icc (0 : ℝ) x_c, ‖ouRep ha (y : Lp ℂ 2 (ouMeasure a)) x‖ ≤
          24 * (a + 1) * (M_W + M_E + 1) * √Ps := by
      intro y hy hyD x hx
      have h4 := conjRep_pow_four_le ha y hx.1
      have hS : ‖conjRep ha (y : Lp ℂ 2 (ouMeasure a)) x‖ ^ 4 ≤ (2 * (a + 1) * (M_W + M_E + 1)) ^ 4 := by
        have h1 : 4 * ‖(y : Lp ℂ 2 (ouMeasure a))‖ ^ 2 ≤ 4 * M_W ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) (by norm_num)
        have h2 : formNormSq ha (y : Lp ℂ 2 (ouMeasure a)) + a / 2 * ‖(y : Lp ℂ 2 (ouMeasure a))‖ ^ 2 ≤
            M_E ^ 2 + a * M_W ^ 2 := by
          have ha2 : a / 2 * ‖(y : Lp ℂ 2 (ouMeasure a))‖ ^ 2 ≤ a * M_W ^ 2 :=
            mul_le_mul (by linarith only [ha]) (pow_le_pow_left₀ (norm_nonneg _) hy 2) (sq_nonneg _) ha.le
          linarith only [hyD, ha2]
        have h3 := h4.trans (mul_le_mul h1 h2 (add_nonneg (formNormSq_nonneg' ha _) (by positivity)) (by positivity))
        have hM_le : M_W ≤ M_W + M_E + 1 := by linarith only [hME0]
        have hE_le : M_E ≤ M_W + M_E + 1 := by linarith only [hMW0]
        have hS1 : (M_W ^ 2) * (M_E ^ 2 + a * M_W ^ 2) ≤ (a + 1) * (M_W + M_E + 1) ^ 4 := by
          have hMW2 : M_W ^ 2 ≤ (M_W + M_E + 1) ^ 2 := pow_le_pow_left₀ hMW0 hM_le 2
          have hME2 : M_E ^ 2 ≤ (M_W + M_E + 1) ^ 2 := pow_le_pow_left₀ hME0 hE_le 2
          have hsum : M_E ^ 2 + a * M_W ^ 2 ≤ (a + 1) * (M_W + M_E + 1) ^ 2 := by
            have := mul_le_mul_of_nonneg_left hMW2 ha.le; linarith only [hME2, this]
          have := mul_le_mul hMW2 hsum (by positivity) (by positivity)
          linarith only [this, show (M_W + M_E + 1) ^ 2 * ((a + 1) * (M_W + M_E + 1) ^ 2) =
            (a + 1) * (M_W + M_E + 1) ^ 4 by ring]
        have ha4 : a + 1 ≤ (a + 1) ^ 4 := le_self_pow₀ (by linarith only [ha800]) (by norm_num)
        have hS2 : 4 * (a + 1) * (M_W + M_E + 1) ^ 4 ≤ (2 * (a + 1) * (M_W + M_E + 1)) ^ 4 := by
          have he : (2 * (a + 1) * (M_W + M_E + 1)) ^ 4 = 16 * (a + 1) ^ 4 * (M_W + M_E + 1) ^ 4 := by ring
          rw [he]
          have hpos : 0 ≤ (M_W + M_E + 1) ^ 4 := by positivity
          have := mul_le_mul_of_nonneg_right (show 4 * (a + 1) ≤ 16 * (a + 1) ^ 4 by linarith only [ha4, ha800]) hpos
          linarith only [this]
        linarith only [h3, hS1, hS2]
      have hconj := le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hS
      have hconj_eq : ‖conjRep ha (y : Lp ℂ 2 (ouMeasure a)) x‖ =
          Real.exp (-(a * x ^ 2 / 4)) * ‖ouRep ha (y : Lp ℂ 2 (ouMeasure a)) x‖ := by
        unfold conjRep
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        congr 2; ring
      rw [hconj_eq] at hconj
      have hxsq : x ^ 2 ≤ 1 := by nlinarith only [hx.1, hx.2, hP_xc_1]
      have hexp_x : Real.exp (a * x ^ 2 / 4) ≤ 12 * √Ps :=
        (Real.exp_le_exp.mpr (by nlinarith only [ha, hxsq])).trans hexp_a4
      have hmul := mul_le_mul_of_nonneg_left hconj (Real.exp_pos (a * x ^ 2 / 4)).le
      have hcan : Real.exp (a * x ^ 2 / 4) * Real.exp (-(a * x ^ 2 / 4)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [← mul_assoc, hcan, one_mul] at hmul
      calc ‖ouRep ha (y : Lp ℂ 2 (ouMeasure a)) x‖
          ≤ Real.exp (a * x ^ 2 / 4) * (2 * (a + 1) * (M_W + M_E + 1)) := hmul
        _ ≤ (12 * √Ps) * (2 * (a + 1) * (M_W + M_E + 1)) := mul_le_mul_of_nonneg_right hexp_x (by positivity)
        _ = 24 * (a + 1) * (M_W + M_E + 1) * √Ps := by ring
    intro x hx
    rw [← (h1_0 x hx.1).2, ← (h2_0 x hx.1).2]
    exact ⟨hcomp W1 ((norm_fst_le _).trans hW_norm) hD1 x hx,
      hcomp W2 ((norm_snd_le _).trans hW_norm) hD2 x hx⟩
  have hcold_deriv : ∀ x ∈ Icc (0 : ℝ) x_c, |u' x| + |v' x| ≤ M_d * Ps := by
    intro x hx
    let δ : ℝ := 1 / (4 * a)
    have hδ0 : 0 < δ := by positivity
    have hδ_le : δ ≤ x_c := by
      have : 1 / (4 * a) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) two_pos]; linarith only [ha800]
      exact this.trans hP_xc_half
    have hsub_ex : ∃ α β : ℝ, 0 ≤ α ∧ α < β ∧ β - α = δ ∧ β ≤ x_c ∧ x ∈ Icc α β := by
      rcases le_or_gt (x + δ) x_c with hle | hgt
      · exact ⟨x, x + δ, hx.1, by linarith only [hδ0], by ring, hle, ⟨le_rfl, by linarith only [hδ0]⟩⟩
      · exact ⟨x_c - δ, x_c, by linarith only [hδ_le], by linarith only [hδ0], by ring, le_rfl,
          ⟨by linarith only [hgt], hx.2⟩⟩
    obtain ⟨α, β, hα0, hαβ, hlen, hβc, hxI⟩ := hsub_ex
    have hsub0 : Icc α β ⊆ Ici 0 := fun _ ht => mem_Ici.mpr (le_trans hα0 ht.1)
    have hsubc : Icc α β ⊆ Icc 0 x_c := fun _ ht => ⟨le_trans hα0 ht.1, le_trans ht.2 hβc⟩
    let M_Y : ℝ := 24 * (a + 1) * (M_W + M_E + 1) * √Ps
    let M_g : ℝ := 10 * M_Y + 2 * M_Fc
    have hMY0 : 0 ≤ M_Y := by simp only [M_Y]; positivity
    have hMg0 : 0 ≤ M_g := by simp only [M_g]; positivity
    have hgu_bd : ∀ t ∈ Icc α β, |gu t| ≤ M_g := fun t ht => by
      obtain ⟨hE1, hF1⟩ := directHyp_EF_cold_le hDir hPs100 hCq_cold t (hsubc ht)
      obtain ⟨hu_t, hv_t⟩ := hcold_val t (hsubc ht)
      have hFu_t : |Fu t| ≤ M_Fc := by linarith only [hF_cold t (hsubc ht), abs_nonneg (Fv t)]
      have hElm : |E t + lam - μ| ≤ 3 := by
        have h1 := (hDir.hE t (hsubc ht).1).1
        exact abs_le.mpr ⟨by linarith only [h1, (abs_le.mp hlam1).1, hμ1],
          by linarith only [hE1, (abs_le.mp hlam1).2, hμ0]⟩
      have hF0 : 0 ≤ Ff t := by rw [hDir.hF t (hsubc ht).1]; exact mul_nonneg (hDir.hE t (hsubc ht).1).1 (hDir.henv t (hsubc ht).1).1.le
      unfold gu
      rw [abs_div, abs_of_pos hν0, div_eq_inv_mul]
      have hnum : |(E t + lam - μ) * u t + Ff t * v t - Fu t| ≤ 4 * M_Y + M_Fc := by
        have a1 := abs_sub ((E t + lam - μ) * u t + Ff t * v t) (Fu t)
        have a2 := abs_add_le ((E t + lam - μ) * u t) (Ff t * v t)
        rw [abs_mul, abs_mul, abs_of_nonneg hF0] at a2
        have t1 : |E t + lam - μ| * |u t| ≤ 3 * M_Y := mul_le_mul hElm hu_t (abs_nonneg _) (by norm_num)
        have t2 : Ff t * |v t| ≤ 1 * M_Y := mul_le_mul hF1 hv_t (abs_nonneg _) zero_le_one
        linarith only [a1, a2, t1, t2, hFu_t]
      calc ν⁻¹ * |(E t + lam - μ) * u t + Ff t * v t - Fu t|
          ≤ 2 * (4 * M_Y + M_Fc) := mul_le_mul hνi_le2 hnum (abs_nonneg _) (by norm_num)
        _ ≤ M_g := by simp only [M_g]; linarith only [hMY0]
    have hgv_bd : ∀ t ∈ Icc α β, |gv t| ≤ M_g := fun t ht => by
      obtain ⟨hE1, hF1⟩ := directHyp_EF_cold_le hDir hPs100 hCq_cold t (hsubc ht)
      obtain ⟨hu_t, hv_t⟩ := hcold_val t (hsubc ht)
      have hFv_t : |Fv t| ≤ M_Fc := by linarith only [hF_cold t (hsubc ht), abs_nonneg (Fu t)]
      have hE0 : 0 ≤ E t := (hDir.hE t (hsubc ht).1).1
      have hF0 : 0 ≤ Ff t := by rw [hDir.hF t (hsubc ht).1]; exact mul_nonneg hE0 (hDir.henv t (hsubc ht).1).1.le
      have hlm : |lam - ν⁻¹ * Ff t| ≤ 3 := by
        have h1 : ν⁻¹ * Ff t ≤ 2 := mul_le_mul hνi_le2 hF1 hF0 (by norm_num) |>.trans (by norm_num)
        have h2 : 0 ≤ ν⁻¹ * Ff t := mul_nonneg (inv_nonneg.mpr hν0.le) hF0
        exact abs_le.mpr ⟨by linarith only [(abs_le.mp hlam1).1, h1], by linarith only [(abs_le.mp hlam1).2, h2]⟩
      have hνE : ν⁻¹ * E t ≤ 2 := (mul_le_mul hνi_le2 hE1 hE0 (by norm_num)).trans (by norm_num)
      unfold gv
      have a1 := abs_sub ((lam - ν⁻¹ * Ff t) * v t - ν⁻¹ * E t * u t) (Fv t)
      have a2 := abs_sub ((lam - ν⁻¹ * Ff t) * v t) (ν⁻¹ * E t * u t)
      rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hν0.le) hE0)] at a2
      have t1 : |lam - ν⁻¹ * Ff t| * |v t| ≤ 3 * M_Y := mul_le_mul hlm hv_t (abs_nonneg _) (by norm_num)
      have t2 : ν⁻¹ * E t * |u t| ≤ 2 * M_Y := mul_le_mul hνE hu_t (abs_nonneg _) (by norm_num)
      simp only [M_g]; linarith only [a1, a2, t1, t2, hFv_t, hMY0, hMFc0]
    have hbu := first_order_interval_deriv_bound hα0 hαβ (by positivity : 0 < a / ν) hMY0 hMg0
      (huc.mono hsub0) (hu'c.mono hsub0) (hguc.mono hsub0)
      (fun t ht => (hode_u t (lt_of_le_of_lt hα0 ht.1)).1)
      (fun t ht => hu2_g t (lt_of_le_of_lt hα0 ht.1))
      (fun t ht => (hcold_val t (hsubc ht)).1) hgu_bd x hxI
    have hbv := first_order_interval_deriv_bound hα0 hαβ ha hMY0 hMg0
      (hvc.mono hsub0) (hv'c.mono hsub0) (hgvc.mono hsub0)
      (fun t ht => (hode_v t (lt_of_le_of_lt hα0 ht.1)).1)
      (fun t ht => hv2_g t (lt_of_le_of_lt hα0 ht.1))
      (fun t ht => (hcold_val t (hsubc ht)).2) hgv_bd x hxI
    have hexp_u : Real.exp (a / ν * (β ^ 2 - α ^ 2) / 2) ≤ 3 := by
      have h1 : β ^ 2 - α ^ 2 ≤ 2 * δ := by
        have hba : β + α ≤ 2 := by linarith only [hαβ, hβc, hP_xc_1]
        have he : β ^ 2 - α ^ 2 = (β + α) * (β - α) := by ring
        rw [he, hlen]; nlinarith only [hba, hδ0]
      have h2 : a / ν ≤ 2 * a := by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hνi_le2 ha.le |>.trans_eq (mul_comm _ _)
      have h3 : a / ν * (β ^ 2 - α ^ 2) / 2 ≤ 1 := by
        have h4 : a / ν * (β ^ 2 - α ^ 2) ≤ (2 * a) * (2 * δ) :=
          mul_le_mul h2 h1 (by nlinarith only [hα0, hαβ]) (by positivity)
        have h5 : (2 * a) * (2 * δ) = 1 := by simp only [δ]; field_simp [ha.ne']; ring
        linarith only [h4, h5]
      exact (Real.exp_le_exp.mpr h3).trans (by have := Real.exp_one_lt_d9; linarith only [this])
    have hexp_v : Real.exp (a * (β ^ 2 - α ^ 2) / 2) ≤ 3 := by
      have hle : a * (β ^ 2 - α ^ 2) / 2 ≤ a / ν * (β ^ 2 - α ^ 2) / 2 := by
        have h1 : a ≤ a / ν := by rw [le_div_iff₀ hν0]; nlinarith only [hν2, ha]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by nlinarith only [hα0, hαβ])) two_pos.le
      exact (Real.exp_le_exp.mpr hle).trans hexp_u
    have hbr : 2 * M_Y / (β - α) + (β - α) * M_g ≤ 10 * (a + 1) * M_Y + 2 * M_Fc := by
      rw [hlen]
      have h1 : 2 * M_Y / δ = 8 * a * M_Y := by simp only [δ]; field_simp [ha.ne']; ring
      have h2 : δ * M_g ≤ M_g := mul_le_of_le_one_left hMg0 (by simp only [δ]; rw [div_le_one (by positivity)]; linarith only [ha800])
      rw [h1]; simp only [M_g] at h2 ⊢; nlinarith only [h2, hMY0, ha800]
    have hsqrt_le : √Ps ≤ Ps := by rw [Real.sqrt_le_left hPs0.le]; nlinarith only [hPs1]
    have h1_le_P : 1 ≤ Ps := hPs1
    have htot : 6 * (10 * (a + 1) * M_Y + 2 * M_Fc) ≤ M_d * Ps := by
      have hMY_P : 60 * (a + 1) * M_Y ≤ 1440 * (a + 1) ^ 2 * (M_W + M_E + 1) * Ps := by
        have he : 60 * (a + 1) * M_Y = 1440 * (a + 1) ^ 2 * (M_W + M_E + 1) * √Ps := by simp only [M_Y]; ring
        rw [he]; exact mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      have hFc_P : 12 * M_Fc ≤ 12 * (a + 1) ^ 2 * M_Fc * Ps := by
        have h1 : (1 : ℝ) ≤ (a + 1) ^ 2 := one_le_pow₀ (by linarith only [ha800])
        have h2 : 12 * M_Fc ≤ 12 * M_Fc * ((a + 1) ^ 2 * Ps) :=
          le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le h1 hPs1)
        linarith only [h2]
      have hpos : 0 ≤ (a + 1) ^ 2 * Ps := by positivity
      have hsum : 1440 * (a + 1) ^ 2 * (M_W + M_E + 1) * Ps + 12 * (a + 1) ^ 2 * M_Fc * Ps ≤ M_d * Ps := by
        simp only [M_d]
        have hc : 1440 * (M_W + M_E + 1) + 12 * M_Fc ≤ 2000 * (M_W + M_E + M_Fc + M_Fs + M_hd + 1) := by
          linarith only [hMW0, hME0, hMFc0, hMFs0, hMhd0]
        have := mul_le_mul_of_nonneg_right hc hpos
        linarith only [this]
      linarith only [hMY_P, hFc_P, hsum]
    have hbu' := hbu.trans (mul_le_mul hexp_u hbr (by positivity) (by norm_num))
    have hbv' := hbv.trans (mul_le_mul hexp_v hbr (by positivity) (by norm_num))
    linarith only [hbu', hbv', htot]
  -- Region 2: Strip `[x_c, x_h]` via `first_order_interval_deriv_bound` (`δ = 1/Ps`)
  have hstrip_deriv : ∀ x ∈ Icc x_c x_h, |u' x| + |v' x| ≤ M_d * Ps := by
    intro x hx
    let δ : ℝ := 1 / Ps
    have hδ0 : 0 < δ := by positivity
    have hsub_ex : ∃ α β : ℝ, x_c ≤ α ∧ α < β ∧ β - α = δ ∧ β ≤ x_h ∧ x ∈ Icc α β := by
      rcases le_or_gt (x + δ) x_h with hle | hgt
      · exact ⟨x, x + δ, hx.1, by linarith only [hδ0], by ring, hle, ⟨le_rfl, by linarith only [hδ0]⟩⟩
      · exact ⟨x_h - δ, x_h, by
            have h12 : 1 / Ps ≤ 2 / Ps := div_le_div_of_nonneg_right (by norm_num) hPs0.le
            simp only [δ, x_h, x_c]; linarith only [hP_gap, h12],
          by linarith only [hδ0], by ring,
          le_rfl, ⟨by linarith only [hgt], hx.2⟩⟩
    obtain ⟨α, β, hαc, hαβ, hlen, hβh, hxI⟩ := hsub_ex
    have hα0 : 0 ≤ α := le_trans (by linarith only [hP_xc_half]) hαc
    have hsub0 : Icc α β ⊆ Ici 0 := fun _ ht => mem_Ici.mpr (le_trans hα0 ht.1)
    have hsubs : Icc α β ⊆ Icc x_c x_h := fun _ ht => ⟨le_trans hαc ht.1, le_trans ht.2 hβh⟩
    let M_g : ℝ := (300 * (a + 1) * M_W + 2 * M_Fs) * Ps ^ 2
    have hMg0 : 0 ≤ M_g := by simp only [M_g]; positivity
    have hgu_bd : ∀ t ∈ Icc α β, |gu t| ≤ M_g := fun t ht => by
      have ht0 : 0 ≤ t := (hsub0 ht)
      have hE2 : E t ≤ Ps ^ 2 / 2 := by nlinarith only [(hDir.hE t ht0).2, hν2, sq_nonneg Ps]
      have hf_s := directHyp_f_strip_le hDir ha800 hPs100 hlogPs_le hCq_strip (by linarith only [hP_xh32]) t (hsubs ht)
      have hF0 : 0 ≤ Ff t := by rw [hDir.hF t ht0]; exact mul_nonneg (hDir.hE t ht0).1 (hDir.henv t ht0).1.le
      have hF_s : Ff t ≤ 100 * (a + 1) * Ps ^ 2 := by
        rw [hDir.hF t ht0]
        calc E t * f t ≤ (Ps ^ 2 / 2) * (200 * (a + 1)) := mul_le_mul hE2 hf_s (hDir.henv t ht0).1.le (by positivity)
          _ = 100 * (a + 1) * Ps ^ 2 := by ring
      have hu_t : |u t| ≤ M_W := by rw [← (h1_0 t ht0).2]; exact (hW_strip t (hsubs ht)).1
      have hv_t : |v t| ≤ M_W := by rw [← (h2_0 t ht0).2]; exact (hW_strip t (hsubs ht)).2
      have hFu_t : |Fu t| ≤ M_Fs * Ps ^ 2 := by linarith only [hF_strip t (hsubs ht), abs_nonneg (Fv t)]
      have hElm : |E t + lam - μ| ≤ Ps ^ 2 := by
        have hP2 : 2 ≤ Ps ^ 2 / 2 := by nlinarith only [hPs100]
        exact abs_le.mpr ⟨by linarith only [(hDir.hE t ht0).1, (abs_le.mp hlam1).1, hμ1, hP2],
          by linarith only [hE2, (abs_le.mp hlam1).2, hμ0, hP2]⟩
      unfold gu
      rw [abs_div, abs_of_pos hν0, div_eq_inv_mul]
      have hnum : |(E t + lam - μ) * u t + Ff t * v t - Fu t| ≤ (101 * (a + 1) * M_W + M_Fs) * Ps ^ 2 := by
        have a1 := abs_sub ((E t + lam - μ) * u t + Ff t * v t) (Fu t)
        have a2 := abs_add_le ((E t + lam - μ) * u t) (Ff t * v t)
        rw [abs_mul, abs_mul, abs_of_nonneg hF0] at a2
        have t1 : |E t + lam - μ| * |u t| ≤ (a + 1) * M_W * Ps ^ 2 := by
          have := mul_le_mul hElm hu_t (abs_nonneg _) (sq_nonneg Ps)
          have h1 : M_W * Ps ^ 2 ≤ (a + 1) * M_W * Ps ^ 2 :=
            mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hMW0 (by linarith only [ha800])) (sq_nonneg Ps)
          linarith only [this, h1]
        have t2 : Ff t * |v t| ≤ 100 * (a + 1) * M_W * Ps ^ 2 := by
          have := mul_le_mul hF_s hv_t (abs_nonneg _) (by positivity)
          linarith only [this]
        linarith only [a1, a2, t1, t2, hFu_t]
      calc ν⁻¹ * |(E t + lam - μ) * u t + Ff t * v t - Fu t|
          ≤ 2 * ((101 * (a + 1) * M_W + M_Fs) * Ps ^ 2) := mul_le_mul hνi_le2 hnum (abs_nonneg _) (by norm_num)
        _ ≤ M_g := by
          simp only [M_g]
          have : 0 ≤ (a + 1) * M_W * Ps ^ 2 := by positivity
          linarith only [this]
    have hgv_bd : ∀ t ∈ Icc α β, |gv t| ≤ M_g := fun t ht => by
      have ht0 : 0 ≤ t := (hsub0 ht)
      have hE0 : 0 ≤ E t := (hDir.hE t ht0).1
      have hE2 : E t ≤ Ps ^ 2 / 2 := by nlinarith only [(hDir.hE t ht0).2, hν2, sq_nonneg Ps]
      have hf_s := directHyp_f_strip_le hDir ha800 hPs100 hlogPs_le hCq_strip (by linarith only [hP_xh32]) t (hsubs ht)
      have hF0 : 0 ≤ Ff t := by rw [hDir.hF t ht0]; exact mul_nonneg hE0 (hDir.henv t ht0).1.le
      have hF_s : Ff t ≤ 100 * (a + 1) * Ps ^ 2 := by
        rw [hDir.hF t ht0]
        calc E t * f t ≤ (Ps ^ 2 / 2) * (200 * (a + 1)) := mul_le_mul hE2 hf_s (hDir.henv t ht0).1.le (by positivity)
          _ = 100 * (a + 1) * Ps ^ 2 := by ring
      have hu_t : |u t| ≤ M_W := by rw [← (h1_0 t ht0).2]; exact (hW_strip t (hsubs ht)).1
      have hv_t : |v t| ≤ M_W := by rw [← (h2_0 t ht0).2]; exact (hW_strip t (hsubs ht)).2
      have hFv_t : |Fv t| ≤ M_Fs * Ps ^ 2 := by linarith only [hF_strip t (hsubs ht), abs_nonneg (Fu t)]
      have hνF : ν⁻¹ * Ff t ≤ 200 * (a + 1) * Ps ^ 2 :=
        (mul_le_mul hνi_le2 hF_s hF0 (by norm_num)).trans_eq (by ring)
      have hνE : ν⁻¹ * E t ≤ Ps ^ 2 :=
        (mul_le_mul hνi_le2 hE2 hE0 (by norm_num)).trans_eq (by ring)
      have hlm : |lam - ν⁻¹ * Ff t| ≤ 201 * (a + 1) * Ps ^ 2 := by
        have hP2 : 1 ≤ (a + 1) * Ps ^ 2 := one_le_mul_of_one_le_of_one_le (by linarith only [ha800]) (one_le_pow₀ hPs1)
        exact abs_le.mpr ⟨by linarith only [(abs_le.mp hlam1).1, hνF, hP2],
          by linarith only [(abs_le.mp hlam1).2, mul_nonneg (inv_nonneg.mpr hν0.le) hF0, hP2]⟩
      unfold gv
      have a1 := abs_sub ((lam - ν⁻¹ * Ff t) * v t - ν⁻¹ * E t * u t) (Fv t)
      have a2 := abs_sub ((lam - ν⁻¹ * Ff t) * v t) (ν⁻¹ * E t * u t)
      rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hν0.le) hE0)] at a2
      have t1 : |lam - ν⁻¹ * Ff t| * |v t| ≤ 201 * (a + 1) * M_W * Ps ^ 2 := by
        have := mul_le_mul hlm hv_t (abs_nonneg _) (by positivity); linarith only [this]
      have t2 : ν⁻¹ * E t * |u t| ≤ (a + 1) * M_W * Ps ^ 2 := by
        have := mul_le_mul hνE hu_t (abs_nonneg _) (sq_nonneg Ps)
        have h1 : M_W * Ps ^ 2 ≤ (a + 1) * M_W * Ps ^ 2 :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hMW0 (by linarith only [ha800])) (sq_nonneg Ps)
        linarith only [this, h1]
      simp only [M_g]
      have hpos : 0 ≤ (a + 1) * M_W * Ps ^ 2 := by positivity
      have hpos2 : 0 ≤ M_Fs * Ps ^ 2 := by positivity
      linarith only [a1, a2, t1, t2, hFv_t, hpos, hpos2]
    have hbu := first_order_interval_deriv_bound hα0 hαβ (by positivity : 0 < a / ν) hMW0 hMg0
      (huc.mono hsub0) (hu'c.mono hsub0) (hguc.mono hsub0)
      (fun t ht => (hode_u t (lt_of_le_of_lt hα0 ht.1)).1)
      (fun t ht => hu2_g t (lt_of_le_of_lt hα0 ht.1))
      (fun t ht => by rw [← (h1_0 t (hsub0 ht)).2]; exact (hW_strip t (hsubs ht)).1) hgu_bd x hxI
    have hbv := first_order_interval_deriv_bound hα0 hαβ ha hMW0 hMg0
      (hvc.mono hsub0) (hv'c.mono hsub0) (hgvc.mono hsub0)
      (fun t ht => (hode_v t (lt_of_le_of_lt hα0 ht.1)).1)
      (fun t ht => hv2_g t (lt_of_le_of_lt hα0 ht.1))
      (fun t ht => by rw [← (h2_0 t (hsub0 ht)).2]; exact (hW_strip t (hsubs ht)).2) hgv_bd x hxI
    have hexp_u : Real.exp (a / ν * (β ^ 2 - α ^ 2) / 2) ≤ 3 := by
      have h1 : β ^ 2 - α ^ 2 ≤ 3 * δ := by
        have hba : β + α ≤ 3 := by linarith only [hαβ, hβh, hP_xh32]
        have he : β ^ 2 - α ^ 2 = (β + α) * (β - α) := by ring
        rw [he, hlen]; nlinarith only [hba, hδ0]
      have h2 : a / ν ≤ 2 * a := by
        rw [div_eq_mul_inv]; exact (mul_le_mul_of_nonneg_left hνi_le2 ha.le).trans_eq (mul_comm _ _)
      have h3 : a / ν * (β ^ 2 - α ^ 2) / 2 ≤ 1 := by
        have h4 : a / ν * (β ^ 2 - α ^ 2) ≤ (2 * a) * (3 * δ) :=
          mul_le_mul h2 h1 (by nlinarith only [hα0, hαβ]) (by positivity)
        have h5 : (2 * a) * (3 * δ) ≤ 1 := by
          simp only [δ]; rw [show 2 * a * (3 * (1 / Ps)) = 6 * a / Ps by ring, div_le_one hPs0]
          linarith only [hP_drift, ha]
        linarith only [h4, h5]
      exact (Real.exp_le_exp.mpr h3).trans (by have := Real.exp_one_lt_d9; linarith only [this])
    have hexp_v : Real.exp (a * (β ^ 2 - α ^ 2) / 2) ≤ 3 := by
      have hle : a * (β ^ 2 - α ^ 2) / 2 ≤ a / ν * (β ^ 2 - α ^ 2) / 2 := by
        have h1 : a ≤ a / ν := by rw [le_div_iff₀ hν0]; nlinarith only [hν2, ha]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by nlinarith only [hα0, hαβ])) two_pos.le
      exact (Real.exp_le_exp.mpr hle).trans hexp_u
    have hbr : 2 * M_W / (β - α) + (β - α) * M_g ≤ (302 * (a + 1) * M_W + 2 * M_Fs) * Ps := by
      rw [hlen]
      have h1 : 2 * M_W / δ = 2 * M_W * Ps := by simp only [δ]; field_simp [hPs0.ne']
      have h2 : δ * M_g = (300 * (a + 1) * M_W + 2 * M_Fs) * Ps := by
        simp only [δ, M_g]; field_simp [hPs0.ne']
      rw [h1, h2]
      have : 2 * M_W * Ps ≤ 2 * (a + 1) * M_W * Ps :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [ha800]) hMW0) hPs0.le
      linarith only [this]
    have hbu' := hbu.trans (mul_le_mul hexp_u hbr (by positivity) (by norm_num))
    have hbv' := hbv.trans (mul_le_mul hexp_v hbr (by positivity) (by norm_num))
    have htot : 6 * ((302 * (a + 1) * M_W + 2 * M_Fs) * Ps) ≤ M_d * Ps := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hPs0.le
      simp only [M_d]
      have ha12 : a + 1 ≤ (a + 1) ^ 2 := le_self_pow₀ (by linarith only [ha800]) (by norm_num)
      have h1 : 1 ≤ (a + 1) ^ 2 := one_le_pow₀ (by linarith only [ha800])
      have t1 : 1812 * (a + 1) * M_W ≤ 1812 * (a + 1) ^ 2 * M_W :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha12 (by norm_num)) hMW0
      have t2 : 12 * M_Fs ≤ 12 * (a + 1) ^ 2 * M_Fs :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) h1) hMFs0
      have hpos : 0 ≤ (a + 1) ^ 2 := sq_nonneg _
      have t3 : 1812 * (a + 1) ^ 2 * M_W + 12 * (a + 1) ^ 2 * M_Fs ≤
          2000 * (a + 1) ^ 2 * (M_W + M_E + M_Fc + M_Fs + M_hd + 1) := by
        have := mul_le_mul_of_nonneg_left (show 1812 * M_W + 12 * M_Fs ≤
          2000 * (M_W + M_E + M_Fc + M_Fs + M_hd + 1) by linarith only [hMW0, hME0, hMFc0, hMFs0, hMhd0]) hpos
        linarith only [this]
      linarith only [t1, t2, t3]
    linarith only [hbu', hbv', htot]
  -- Combine all 3 regions on `[0, 3]` and apply `CentralEnv.dilation_compact_bound`
  intro x hx
  have hd_x : |u' x| + |v' x| ≤ M_d * Ps := by
    rcases le_or_gt x x_c with h1 | h1
    · exact hcold_deriv x ⟨hx.1, h1⟩
    · rcases le_or_gt x x_h with h2 | h2
      · exact hstrip_deriv x ⟨h1.le, h2⟩
      · have hh := hW_hot_d x ⟨h2.le, hx.2⟩
        have h1_le : M_hd ≤ M_d * Ps := by
          simp only [M_d]
          have ha2 : (1 : ℝ) ≤ (a + 1) ^ 2 := one_le_pow₀ (by linarith only [ha800])
          have hcoef : M_hd ≤ 2000 * (M_W + M_E + M_Fc + M_Fs + M_hd + 1) := by
            linarith only [hMW0, hME0, hMFc0, hMFs0, hMhd0]
          calc M_hd ≤ 2000 * (M_W + M_E + M_Fc + M_Fs + M_hd + 1) := hcoef
            _ ≤ 2000 * (M_W + M_E + M_Fc + M_Fs + M_hd + 1) * ((a + 1) ^ 2 * Ps) :=
                le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le ha2 hPs1)
            _ = 2000 * (a + 1) ^ 2 * (M_W + M_E + M_Fc + M_Fs + M_hd + 1) * Ps := by ring
        exact hh.trans h1_le
  refine ⟨hd_x, ?_⟩
  have h1 := dilation_compact_bound hx.1 hx.2 (by linarith only [hd_x, abs_nonneg (v' x)] : |u' x| ≤ M_d * Ps)
  have h2 := dilation_compact_bound hx.1 hx.2 (by linarith only [hd_x, abs_nonneg (u' x)] : |v' x| ≤ M_d * Ps)
  rw [abs_mul, abs_of_nonneg hx.1, abs_mul, abs_of_nonneg hx.1]
  calc x * |u' x| + x * |v' x| = x * (|u' x| + |v' x|) := by ring
    _ ≤ 3 * (|u' x| + |v' x|) := mul_le_mul_of_nonneg_right hx.2 (by positivity)
    _ ≤ 3 * (M_d * Ps) := mul_le_mul_of_nonneg_left hd_x (by norm_num)
    _ = 3 * M_d * Ps := by ring

/-! ### Section 3: Large-`a` thresholds & complete `centralenvv4_spatial_family` -/

lemma spatial_scale_thresholds {K_s K_h Cq C_aux H : ℝ} {k_aux : ℕ}
    (hKs100 : 100 ≤ K_s) (hKh100 : 100 ≤ K_h) (hCq0 : 0 < Cq) (hCaux0 : 0 ≤ C_aux) :
    ∃ A₀ : ℝ, 800 ≤ A₀ ∧ ∀ a ≥ A₀, ∀ Ps : ℝ, Real.exp (a / 3) ≤ Ps → Ps ≤ Real.exp a →
      10000 * a ≤ Ps ∧
      102 * a * (a + 1) ≤ Ps ∧
      1 / 2 ≤ xof Ps innerC0 (-(100 * Real.log Ps)) ∧
      xof Ps innerC0 (-(100 * Real.log Ps)) ≤ 1 ∧
      1 ≤ xof Ps innerC0 (K_s * Real.log Ps) ∧
      1 ≤ xof Ps innerC0 (K_h * Real.log Ps) ∧
      xof Ps innerC0 (K_h * Real.log Ps) ≤ 3 / 2 ∧
      2 / Ps ≤ xof Ps innerC0 (K_h * Real.log Ps) - xof Ps innerC0 (-(100 * Real.log Ps)) ∧
      (max (H + 5) 9 + 7) * Real.log Ps ≤ Ps / 200 ∧
      C_aux * (a + 1) ^ k_aux * Ps ^ (-2 : ℝ) ≤ 1 ∧
      Cq * a ^ 6 * (1 + 100 * Real.log Ps) ≤ Ps ∧
      Cq * Ps ^ (-97 : ℝ) ≤ 1 := by
  have h1 := poly_exp_decay (n := 7) (c := 1 / 3) (by norm_num)
  have h1b := poly_exp_decay (n := k_aux) (c := 2 / 3) (by norm_num)
  have h2 : Tendsto (fun a : ℝ => Real.exp (a / 3)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 3))
  have hc0 := innerC0_bounds
  let M : ℝ := max (max (max 10000 (2 * (K_h + 102))) (102 * (Cq + 1))) (200 * (max (H + 5) 9 + 7))
  have hM0 : 0 < M := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  obtain ⟨A₀, hA₀⟩ := eventually_atTop.mp
    (show ∀ᶠ a : ℝ in atTop,
      (800 ≤ a) ∧ (100 ≤ Real.exp (a / 3)) ∧
      (M * (a + 1) ^ 7 ≤ Real.exp (a / 3)) ∧ (Cq ≤ Real.exp (a / 3)) ∧
      (C_aux * (a + 1) ^ k_aux * Real.exp (-(2 / 3 * a)) ≤ 1) by
      have ha1 := (h1.const_mul (M * 2 ^ 7)).eventually (gt_mem_nhds (by rw [mul_zero]; exact one_pos))
      have ha2 := (h1b.const_mul (C_aux * 2 ^ k_aux)).eventually (gt_mem_nhds (by rw [mul_zero]; exact one_pos))
      filter_upwards [eventually_ge_atTop (800 : ℝ),
        h2.eventually (eventually_ge_atTop (max 100 Cq)), ha1, ha2] with a ha8 h100 c1 c2
      refine ⟨ha8, (le_max_left _ _).trans h100, ?_, (le_max_right _ _).trans h100, ?_⟩
      · have ha2' : (a + 1) ^ 7 ≤ 2 ^ 7 * a ^ 7 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith only [ha8]) (by linarith only [ha8]) 7
        have h1' : M * (a + 1) ^ 7 * Real.exp (-(1 / 3 * a)) ≤
            M * 2 ^ 7 * (a ^ 7 * Real.exp (-(1 / 3 * a))) := by
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha2' hM0.le) (Real.exp_pos (-(1 / 3 * a))).le
          linarith only [this]
        have h2' : M * (a + 1) ^ 7 * Real.exp (-(1 / 3 * a)) ≤ 1 := h1'.trans c1.le
        have hm := mul_le_mul_of_nonneg_right h2' (Real.exp_pos (a / 3)).le
        have he : Real.exp (-(1 / 3 * a)) * Real.exp (a / 3) = 1 := by
          rw [← Real.exp_add, show -(1 / 3 * a) + a / 3 = 0 by ring, Real.exp_zero]
        have heq : M * (a + 1) ^ 7 * Real.exp (-(1 / 3 * a)) * Real.exp (a / 3) = M * (a + 1) ^ 7 := by
          rw [show M * (a + 1) ^ 7 * Real.exp (-(1 / 3 * a)) * Real.exp (a / 3) =
            M * (a + 1) ^ 7 * (Real.exp (-(1 / 3 * a)) * Real.exp (a / 3)) by ring, he, mul_one]
        linarith only [hm, heq]
      · have ha2' : (a + 1) ^ k_aux ≤ 2 ^ k_aux * a ^ k_aux := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith only [ha8]) (by linarith only [ha8]) k_aux
        have hmul : C_aux * (a + 1) ^ k_aux * Real.exp (-(2 / 3 * a)) ≤
            C_aux * 2 ^ k_aux * (a ^ k_aux * Real.exp (-(2 / 3 * a))) := by
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha2' hCaux0) (Real.exp_pos (-(2 / 3 * a))).le
          linarith only [this]
        exact hmul.trans c2.le)
  refine ⟨max A₀ 800, le_max_right _ _, fun a ha Ps hPlo hPhi => ?_⟩
  obtain ⟨ha800, he100, hM_le, hCq_le, hCaux_le⟩ := hA₀ a (le_trans (le_max_left _ _) ha)
  have hPs100 : 100 ≤ Ps := he100.trans hPlo
  have hPs0 : 0 < Ps := by linarith only [hPs100]
  have hPs1 : 1 ≤ Ps := by linarith only [hPs100]
  have hlogP1 : 1 ≤ Real.log Ps := by
    rw [Real.le_log_iff_exp_le hPs0]; have := Real.exp_one_lt_d9; linarith only [this, hPs100]
  have hlogP_le : Real.log Ps ≤ a := (Real.log_le_iff_le_exp hPs0).mpr hPhi
  have hM_Ps : M * (a + 1) ^ 7 ≤ Ps := hM_le.trans hPlo
  have hT1 : 1 ≤ a + 1 := by linarith only [ha800]
  have hT1_7 : a + 1 ≤ (a + 1) ^ 7 := le_self_pow₀ hT1 (by norm_num)
  have hT2_7 : (a + 1) ^ 2 ≤ (a + 1) ^ 7 := pow_le_pow_right₀ hT1 (by norm_num)
  have hM_10000 : 10000 ≤ M := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hM_Kh : 2 * (K_h + 102) ≤ M := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hM_Cq : 102 * (Cq + 1) ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hM_exp : 200 * (max (H + 5) 9 + 7) ≤ M := le_max_right _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc 10000 * a ≤ 10000 * (a + 1) ^ 7 := mul_le_mul_of_nonneg_left (by linarith only [hT1_7]) (by norm_num)
      _ ≤ M * (a + 1) ^ 7 := mul_le_mul_of_nonneg_right hM_10000 (by positivity)
      _ ≤ Ps := hM_Ps
  · calc 102 * a * (a + 1) ≤ 102 * (a + 1) ^ 2 := by nlinarith only [ha800]
      _ ≤ M * (a + 1) ^ 7 := mul_le_mul (by linarith only [hM_10000]) hT2_7 (by positivity) hM0.le
      _ ≤ Ps := hM_Ps
  · unfold xof
    have hnum : 100 * Real.log Ps + innerC0 ≤ (K_h + 102) * (a + 1) := by
      have : 100 * Real.log Ps ≤ 100 * (a + 1) := by linarith only [hlogP_le]
      have : (0 : ℝ) ≤ K_h * (a + 1) := by positivity
      linarith only [‹100 * Real.log Ps ≤ 100 * (a + 1)›, ‹0 ≤ K_h * (a + 1)›, hc0.2, ha800]
    have h2 : (100 * Real.log Ps + innerC0) / Ps ≤ 1 / 2 := by
      rw [div_le_iff₀ hPs0]
      have h3 : 2 * ((K_h + 102) * (a + 1)) ≤ M * (a + 1) ^ 7 := by
        have := mul_le_mul hM_Kh hT1_7 (by positivity) hM0.le; linarith only [this]
      linarith only [hnum, h3, hM_Ps]
    linarith only [h2, show (-(100 * Real.log Ps) - innerC0) / Ps = -((100 * Real.log Ps + innerC0) / Ps) by ring]
  · unfold xof
    have hnum : -(100 * Real.log Ps) - innerC0 ≤ 0 := by linarith only [hlogP1, hc0.1]
    have : (-(100 * Real.log Ps) - innerC0) / Ps ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnum hPs0.le
    linarith only [this]
  · unfold xof
    have hnum : 0 ≤ K_s * Real.log Ps - innerC0 := by
      have : 100 ≤ K_s * Real.log Ps := by nlinarith only [hKs100, hlogP1]
      linarith only [this, hc0.2]
    have : 0 ≤ (K_s * Real.log Ps - innerC0) / Ps := div_nonneg hnum hPs0.le
    linarith only [this]
  · unfold xof
    have hnum : 0 ≤ K_h * Real.log Ps - innerC0 := by
      have : 100 ≤ K_h * Real.log Ps := by nlinarith only [hKh100, hlogP1]
      linarith only [this, hc0.2]
    have : 0 ≤ (K_h * Real.log Ps - innerC0) / Ps := div_nonneg hnum hPs0.le
    linarith only [this]
  · unfold xof
    have hnum : K_h * Real.log Ps - innerC0 ≤ (K_h + 102) * (a + 1) := by
      have hk1 : K_h * Real.log Ps ≤ K_h * (a + 1) := mul_le_mul_of_nonneg_left (by linarith only [hlogP_le]) (by linarith only [hKh100])
      linarith only [hk1, hc0.1, ha800]
    have h2 : (K_h * Real.log Ps - innerC0) / Ps ≤ 1 / 2 := by
      rw [div_le_iff₀ hPs0]
      have h3 : 2 * ((K_h + 102) * (a + 1)) ≤ M * (a + 1) ^ 7 := by
        have := mul_le_mul hM_Kh hT1_7 (by positivity) hM0.le; linarith only [this]
      linarith only [hnum, h3, hM_Ps]
    linarith only [h2]
  · unfold xof
    have he : 1 + (K_h * Real.log Ps - innerC0) / Ps - (1 + (-(100 * Real.log Ps) - innerC0) / Ps) =
        (K_h + 100) * Real.log Ps / Ps := by field_simp [hPs0.ne']; ring
    rw [he]
    exact div_le_div_of_nonneg_right (by nlinarith only [hKh100, hlogP1]) hPs0.le
  · have h2 : 200 * (max (H + 5) 9 + 7) * Real.log Ps ≤ M * (a + 1) ^ 7 :=
      mul_le_mul hM_exp ((by linarith only [hlogP_le] : Real.log Ps ≤ a + 1).trans hT1_7) (by linarith only [hlogP1]) hM0.le
    linarith only [h2, hM_Ps]
  · have hP2 : Ps ^ (-2 : ℝ) ≤ Real.exp (-(2 / 3 * a)) := by
      have h1 : Ps ^ (-2 : ℝ) ≤ (Real.exp (a / 3)) ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hPlo (by norm_num)
      rw [← Real.exp_mul, show a / 3 * (-2 : ℝ) = -(2 / 3 * a) by ring] at h1
      exact h1
    exact (mul_le_mul_of_nonneg_left hP2 (by positivity)).trans hCaux_le
  · have h2 : Cq * a ^ 6 * (1 + 100 * Real.log Ps) ≤ 102 * (Cq + 1) * (a + 1) ^ 7 := by
      have ha6 : a ^ 6 ≤ (a + 1) ^ 6 := pow_le_pow_left₀ (by linarith only [ha800]) (by linarith only) 6
      have hlog : 1 + 100 * Real.log Ps ≤ 102 * (a + 1) := by linarith only [hlogP_le, ha800]
      calc Cq * a ^ 6 * (1 + 100 * Real.log Ps)
          ≤ (Cq + 1) * (a + 1) ^ 6 * (102 * (a + 1)) :=
            mul_le_mul (mul_le_mul (by linarith only) ha6 (by positivity) (by positivity)) hlog (by positivity) (by positivity)
        _ = 102 * (Cq + 1) * (a + 1) ^ 7 := by ring
    exact h2.trans ((mul_le_mul_of_nonneg_right hM_Cq (by positivity)).trans hM_Ps)
  · have hCq_P : Cq ≤ Ps := hCq_le.trans hPlo
    have hP97 : Ps ^ (-97 : ℝ) ≤ Ps ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hPs1 (by norm_num)
    rw [Real.rpow_neg_one] at hP97
    calc Cq * Ps ^ (-97 : ℝ) ≤ Ps * Ps⁻¹ := mul_le_mul hCq_P hP97 (Real.rpow_nonneg hPs0.le _) hPs0.le
      _ = 1 := mul_inv_cancel₀ hPs0.ne'

set_option maxHeartbeats 1600000 in
/-- Extract `(Pr.SE.op hLp) =ᵐ E wD u + ν rD v` directly from `hF1_ae` of `forcingVec`. -/
lemma SE_op_forcing_ae {a ν aDot μDot lamDot : ℝ} (ha : 0 < a) (Pr : CoupledProfile)
    (wD rD : ℝ → ℝ) (φ : (ouDomain ha).prod (ouDomain ha))
    (hstar : star (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) =
      (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hF1_ae : ((forcingVec ha Pr ν aDot μDot lamDot wD rD φ).1 : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => (forcingFu aDot μDot lamDot ν Pr.E wD rD
        (fun t => (ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 t).re)
        (fun t => (ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 t).re)
        (fun t => (ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 t).re) x : ℂ)) :
    let u := fun t => (ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 t).re
    let v := fun t => (ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 t).re
    let hLp := R10.toLpOU a (fun x => (forcingReactDensity ν Pr.E wD rD u v x : ℂ))
    ((Pr.SE.op hLp : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => ((Pr.E x * wD x * u x + ν * rD x * v x : ℝ) : ℂ) := by
  intro u v hLp
  let φ1 : ouDomain ha := ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1, (Submodule.mem_prod.mp φ.2).1⟩
  obtain ⟨h1_0, h1_d⟩ := ouRep_re_of_star ha φ1 (congrArg Prod.fst hstar)
  have hf1 := mem_formDomain_of_ouDomain ha φ1
  have hpos : ∀ᵐ x ∂(ouMeasure a), 0 < x :=
    (withDensity_absolutelyContinuous _ _) (ae_restrict_mem measurableSet_Ioi)
  have hsub_eq : Pr.SE.op hLp =
      (forcingOrd ha aDot μDot lamDot φ).1 - (forcingVec ha Pr ν aDot μDot lamDot wD rD φ).1 := by
    change Pr.SE.op hLp = (forcingOrd ha aDot μDot lamDot φ).1 -
      ((forcingOrd ha aDot μDot lamDot φ).1 + (-(Pr.SE.op hLp)))
    abel
  rw [hsub_eq]
  filter_upwards [Lp.coeFn_sub (forcingOrd ha aDot μDot lamDot φ).1
      (forcingVec ha Pr ν aDot μDot lamDot wD rD φ).1,
    Lp.coeFn_add ((aDot : ℂ) • (-dilOp ha φ1))
      (((μDot - lamDot : ℝ) : ℂ) • (φ1 : Lp ℂ 2 (ouMeasure a))),
    Lp.coeFn_smul (aDot : ℂ) (-dilOp ha φ1), Lp.coeFn_neg (dilOp ha φ1),
    Lp.coeFn_smul ((μDot - lamDot : ℝ) : ℂ) (φ1 : Lp ℂ 2 (ouMeasure a)),
    dilOp_ae ha φ1, (ouRep_spec ha hf1).2.1, hF1_ae, hpos] with x c0 c1 c2 c3 c4 cd cr cf hx
  rw [c0, Pi.sub_apply, cf]
  change ((aDot : ℂ) • (-dilOp ha φ1) +
    ((μDot - lamDot : ℝ) : ℂ) • (φ1 : Lp ℂ 2 (ouMeasure a))) x - _ = _
  rw [c1, Pi.add_apply, c2, Pi.smul_apply, c3, Pi.neg_apply, cd, c4, Pi.smul_apply, cr]
  simp only [smul_eq_mul]
  rw [(h1_0 x hx.le).1, (h1_d x hx).2.1]
  unfold forcingFu u v
  push_cast; ring

private lemma spatial_pack_Etot_le {a K_H B M_base : ℝ}
    (ha800 : 800 ≤ a) (hB1 : 1 ≤ B) (hKH_B : K_H + 100 ≤ 2 * B) (_hMbase0 : 0 ≤ M_base) :
    2 * ((a + 12) * M_base ^ 2 + 120000 * (K_H + 100) * (a + 1) ^ 4 * M_base ^ 2 +
      4800 * M_base ^ 2 + 2 * M_base * (8 * B * M_base) + 6 * 1 * (M_base ^ 2 + M_base ^ 2) +
      540 * (K_H + 100) * (a + 1) ^ 3 * (14 * 10 ^ 7 * B * M_base) * M_base +
      144 * (7 * 10 ^ 7 * M_base) * M_base) ≤
      (10 ^ 8 * B * (a + 1) ^ 3 * M_base) ^ 2 := by
  have hB0 : 0 ≤ B := by linarith only [hB1]
  have hB_le_B2 : B ≤ B ^ 2 := le_self_pow₀ hB1 two_ne_zero
  have hB_sq : 1 ≤ B ^ 2 := one_le_pow₀ hB1
  have hT1 : 1 ≤ a + 1 := by linarith only [ha800]
  have hT4_6 : (a + 1) ^ 4 ≤ (a + 1) ^ 6 := pow_le_pow_right₀ hT1 (by norm_num)
  have hT3_6 : (a + 1) ^ 3 ≤ (a + 1) ^ 6 := pow_le_pow_right₀ hT1 (by norm_num)
  have h1_6 : (1 : ℝ) ≤ (a + 1) ^ 6 := one_le_pow₀ hT1
  have ha12 : a + 12 ≤ 2 * (a + 1) ^ 6 := (show a + 12 ≤ 2 * (a + 1) by linarith only [ha800]).trans
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hT1 (by norm_num)) zero_le_two)
  have hT6M : 0 ≤ (a + 1) ^ 6 * M_base ^ 2 := by positivity
  have hBT6M : 0 ≤ B ^ 2 * (a + 1) ^ 6 * M_base ^ 2 := by positivity
  have t1 : (a + 12) * M_base ^ 2 ≤ 2 * (B ^ 2 * (a + 1) ^ 6 * M_base ^ 2) := by
    have := mul_le_mul_of_nonneg_right ha12 (sq_nonneg M_base)
    calc (a + 12) * M_base ^ 2 ≤ 2 * ((a + 1) ^ 6 * M_base ^ 2) := by linarith only [this]
      _ ≤ 2 * (B ^ 2 * ((a + 1) ^ 6 * M_base ^ 2)) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hT6M hB_sq) zero_le_two
      _ = 2 * (B ^ 2 * (a + 1) ^ 6 * M_base ^ 2) := by ring
  have t2 : 120000 * (K_H + 100) * (a + 1) ^ 4 * M_base ^ 2 ≤
      240000 * (B ^ 2 * (a + 1) ^ 6 * M_base ^ 2) := by
    have hK : K_H + 100 ≤ 2 * B ^ 2 := hKH_B.trans (mul_le_mul_of_nonneg_left hB_le_B2 zero_le_two)
    calc 120000 * (K_H + 100) * (a + 1) ^ 4 * M_base ^ 2
        ≤ 120000 * (2 * B ^ 2) * (a + 1) ^ 6 * M_base ^ 2 := by gcongr
      _ = 240000 * (B ^ 2 * (a + 1) ^ 6 * M_base ^ 2) := by ring
  have t3 : 4800 * M_base ^ 2 + 2 * M_base * (8 * B * M_base) + 6 * 1 * (M_base ^ 2 + M_base ^ 2) ≤
      5000 * (B ^ 2 * (a + 1) ^ 6 * M_base ^ 2) := by
    have hcoef : 4800 + 16 * B + 12 ≤ 5000 * B ^ 2 := by nlinarith only [hB1, hB_le_B2]
    calc 4800 * M_base ^ 2 + 2 * M_base * (8 * B * M_base) + 6 * 1 * (M_base ^ 2 + M_base ^ 2)
        = (4800 + 16 * B + 12) * M_base ^ 2 := by ring
      _ ≤ (5000 * B ^ 2) * ((a + 1) ^ 6 * M_base ^ 2) :=
          mul_le_mul hcoef (le_mul_of_one_le_left (sq_nonneg _) h1_6) (sq_nonneg _) (by positivity)
      _ = 5000 * (B ^ 2 * (a + 1) ^ 6 * M_base ^ 2) := by ring
  have t4 : 540 * (K_H + 100) * (a + 1) ^ 3 * (14 * 10 ^ 7 * B * M_base) * M_base ≤
      2 * 10 ^ 11 * (B ^ 2 * (a + 1) ^ 6 * M_base ^ 2) := by
    have hnum : (540 : ℝ) * 2 * (14 * 10 ^ 7) ≤ 2 * 10 ^ 11 := by norm_num
    have h1 : (K_H + 100) * B ≤ 2 * B ^ 2 := by
      calc (K_H + 100) * B ≤ (2 * B) * B := mul_le_mul_of_nonneg_right hKH_B hB0
        _ = 2 * B ^ 2 := by ring
    have he : 540 * (K_H + 100) * (a + 1) ^ 3 * (14 * 10 ^ 7 * B * M_base) * M_base =
        (540 * (14 * 10 ^ 7)) * ((K_H + 100) * B) * ((a + 1) ^ 3 * M_base ^ 2) := by ring
    rw [he]
    calc (540 * (14 * 10 ^ 7)) * ((K_H + 100) * B) * ((a + 1) ^ 3 * M_base ^ 2)
        ≤ (540 * (14 * 10 ^ 7)) * (2 * B ^ 2) * ((a + 1) ^ 6 * M_base ^ 2) := by gcongr
      _ = (540 * 2 * (14 * 10 ^ 7)) * (B ^ 2 * (a + 1) ^ 6 * M_base ^ 2) := by ring
      _ ≤ (2 * 10 ^ 11) * (B ^ 2 * (a + 1) ^ 6 * M_base ^ 2) := mul_le_mul_of_nonneg_right hnum hBT6M
  have t5 : 144 * (7 * 10 ^ 7 * M_base) * M_base ≤ 10 ^ 11 * (B ^ 2 * (a + 1) ^ 6 * M_base ^ 2) := by
    have hnum : (144 : ℝ) * (7 * 10 ^ 7) ≤ 10 ^ 11 := by norm_num
    calc 144 * (7 * 10 ^ 7 * M_base) * M_base = (144 * (7 * 10 ^ 7)) * M_base ^ 2 := by ring
      _ ≤ 10 ^ 11 * (B ^ 2 * (a + 1) ^ 6 * M_base ^ 2) :=
          mul_le_mul hnum (le_mul_of_one_le_left (sq_nonneg _) (one_le_mul_of_one_le_of_one_le hB_sq h1_6)) (sq_nonneg _) (by positivity)
  have hsum_num : (2 : ℝ) * (2 + 240000 + 5000 + 2 * 10 ^ 11 + 10 ^ 11) ≤ (10 ^ 8 : ℝ) ^ 2 := by norm_num
  have hME_sq : (10 ^ 8 * B * (a + 1) ^ 3 * M_base) ^ 2 = (10 ^ 8 : ℝ) ^ 2 * (B ^ 2 * (a + 1) ^ 6 * M_base ^ 2) := by ring
  rw [hME_sq]
  have hsum : (a + 12) * M_base ^ 2 + 120000 * (K_H + 100) * (a + 1) ^ 4 * M_base ^ 2 +
      4800 * M_base ^ 2 + 2 * M_base * (8 * B * M_base) + 6 * 1 * (M_base ^ 2 + M_base ^ 2) +
      540 * (K_H + 100) * (a + 1) ^ 3 * (14 * 10 ^ 7 * B * M_base) * M_base +
      144 * (7 * 10 ^ 7 * M_base) * M_base ≤
      (2 + 240000 + 5000 + 2 * 10 ^ 11 + 10 ^ 11) * (B ^ 2 * (a + 1) ^ 6 * M_base ^ 2) := by
    linarith only [t1, t2, t3, t4, t5]
  have hsum2 := mul_le_mul_of_nonneg_left hsum zero_le_two
  rw [← mul_assoc (2 : ℝ) (2 + 240000 + 5000 + 2 * 10 ^ 11 + 10 ^ 11)] at hsum2
  exact hsum2.trans (mul_le_mul_of_nonneg_right hsum_num hBT6M)

set_option maxHeartbeats 800000 in
/-- Single-column wrapper packing `centralenvv4_hot_column_at`, `spatial_energy_and_dil_at`, and
`spatial_compact_dil_at` for either central mode `(lam, φ)` and any hot exponent `H ≥ 6`. -/
lemma spatial_column_pack
    {a ν μ Ps Cq K_s K_H H lam aDot μDot C_W C_F C_hot C_cold C_str C_h N_mode C_lam C_ld M_φ M_dil : ℝ}
    {k_W k_F k_hot k_ld k_φ k_dil k_H k_m k_sp : ℕ}
    {C_H B C_sp : ℝ}
    {f f' wD rD : ℝ → ℝ} (Pr : CoupledProfile)
    (hkH_eq : k_H = 2 * max (max k_W k_F) k_hot + 8)
    (hCH_eq : C_H = 10 ^ 19 * (C_W + C_F + C_hot + 1) ^ 2 * (C_lam + 1))
    (hkm_eq : k_m = max (max k_W k_H) (max (k_ld + k_φ + k_dil + 41) 24))
    (hB_eq : B = C_W + C_H + C_cold + C_str + C_hot + C_h + N_mode + M_φ + M_dil + C_ld + K_H + 1)
    (hCsp_eq : C_sp = 10 ^ 13 * B ^ 2)
    (hksp_eq : k_sp = k_m + 6)
    (ha : 0 < a) (ha800 : 800 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hDir : DirectHyp a ν μ Ps innerC0 Cq Pr.E Pr.F f f')
    (hPμ : Pr.μ = μ) (hPEc : Continuous Pr.E) (hPFc : Continuous Pr.F)
    (hE_pos : ∀ x ≥ 0, 0 < Pr.E x)
    (hPs100 : 100 ≤ Ps) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hlam1 : |lam| ≤ 1) (hlamP : |lam| ≤ C_lam * (a + 1) ^ 4 / Ps)
    (haDot_bd : |aDot| ≤ 3) (hμDot_bd : |μDot| ≤ 4 * μ)
    (hH6 : 6 ≤ H)
    (hCW0 : 0 ≤ C_W) (hCF0 : 0 ≤ C_F) (hChot0 : 0 ≤ C_hot) (hCcold0 : 0 ≤ C_cold)
    (hCstr0 : 0 ≤ C_str) (hCh0 : 0 ≤ C_h) (hNmode0 : 0 ≤ N_mode) (hClam0 : 0 ≤ C_lam)
    (hCld0 : 0 ≤ C_ld) (hMφ0 : 0 ≤ M_φ) (hMdil0 : 0 ≤ M_dil)
    (hKs100 : 100 ≤ K_s) (hKH_s : K_s + 200 * (max (H + 5) 9 + 7) ≤ K_H)
    (hKH_50 : 50 * (max (H + 5) 9 + 11) ≤ K_H)
    (hP_drift : 10000 * a ≤ Ps) (hP_aT : 102 * a * (a + 1) ≤ Ps)
    (hP_xc_half : 1 / 2 ≤ xof Ps innerC0 (-(100 * Real.log Ps)))
    (hP_xc_1 : xof Ps innerC0 (-(100 * Real.log Ps)) ≤ 1)
    (hP_s1 : 1 ≤ xof Ps innerC0 (K_s * Real.log Ps))
    (hP_xh1 : 1 ≤ xof Ps innerC0 (K_H * Real.log Ps))
    (hP_xh32 : xof Ps innerC0 (K_H * Real.log Ps) ≤ 3 / 2)
    (hP_gap : 2 / Ps ≤ xof Ps innerC0 (K_H * Real.log Ps) - xof Ps innerC0 (-(100 * Real.log Ps)))
    (hP_exp3 : (max (H + 5) 9 + 7) * Real.log Ps ≤ Ps / 200)
    (hP_aux : 40 * (10 ^ 18 * (C_W + C_F + C_hot + 1) ^ 2) *
      (a + 1) ^ (2 * max (max k_W k_F) k_hot + 4) * Ps ^ (-2 : ℝ) ≤ 1)
    (hlogPs_le : Real.log Ps ≤ a + 1)
    (hCq_strip : Cq * a ^ 6 * (1 + 100 * Real.log Ps) ≤ Ps)
    (hCq_cold : Cq * Ps ^ (-97 : ℝ) ≤ 1)
    (φ : (ouDomain ha).prod (ouDomain ha))
    (hφ_star : star (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = φ)
    (hφ_norm : ‖(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ M_φ * (a + 1) ^ k_φ)
    (hφ_dil :
      ‖dilOp ha ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1, (Submodule.mem_prod.mp φ.2).1⟩‖ ≤
        M_dil * (a + 1) ^ k_dil ∧
      ‖dilOp ha ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2, (Submodule.mem_prod.mp φ.2).2⟩‖ ≤
        M_dil * (a + 1) ^ k_dil)
    (lamDot : ℝ) (hlamDot : |lamDot| ≤ C_ld * (a + 1) ^ k_ld / Ps)
    (W : (ouDomain ha).prod (ouDomain ha))
    (hstar : star (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = W)
    (heq : (lam : ℂ) • (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) -
      coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
        (Pr.Rm (ν := ν) (by linarith)) W =
      forcingVec ha Pr ν aDot μDot lamDot wD rD φ)
    (hW_norm : ‖(W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ C_W * (a + 1) ^ k_W)
    (hW_strip : ∀ η : ℝ, |η| ≤ K_H * Real.log Ps →
      ‖ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 η)‖ +
      ‖ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof Ps innerC0 η)‖ ≤
        C_W * (a + 1) ^ k_W)
    (hfor :
      let uφ := fun x => (ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re
      let uφ' := fun x => (ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re
      let vφ := fun x => (ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re
      let vφ' := fun x => (ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re
      let Fu := forcingFu aDot μDot lamDot ν Pr.E wD rD uφ uφ' vφ
      let Fv := forcingFv aDot lamDot ν Pr.E wD rD uφ vφ vφ'
      let Fv_lp := forcingVec ha Pr ν aDot μDot lamDot wD rD φ
      ContinuousOn Fu (Ici 0) ∧ ContinuousOn Fv (Ici 0) ∧
      ((Fv_lp.1 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (Fu x : ℂ)) ∧
      ((Fv_lp.2 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (Fv x : ℂ)) ∧
      ‖Fv_lp‖ ≤ C_F * (a + 1) ^ k_F * Ps ∧
      (∀ x ≥ xof Ps innerC0 (K_s * Real.log Ps),
        |Fu x| ≤ C_hot * (a + 1) ^ k_hot * Ps ^ (-(max (H + 5) 9 + 3)) * (1 + x) ^ (1 / 2 : ℝ) ∧
        |Fv x| ≤ C_hot * (a + 1) ^ k_hot * Ps ^ (-1 : ℝ) * (1 + x) ^ (1 / 2 : ℝ) ∧
        |Pr.E x * wD x * uφ x| + |ν * rD x * vφ x| ≤
          7 * 10 ^ 7 * (C_h + 1) * (a + 1) ^ 22 * Ps ^ (-(max (H + 5) 9 + 3)) * (1 + x) ^ (1 / 2 : ℝ)) ∧
      (∀ x ∈ Icc 0 (xof Ps innerC0 (-(100 * Real.log Ps))),
        |Fu x| + |Fv x| ≤ C_cold * (a + 1) ^ (k_ld + 41) ∧ |Pr.E x * wD x| + |ν * rD x| ≤ 1) ∧
      (∀ η : ℝ, |η| ≤ K_s * Real.log Ps →
        |Fu (xof Ps innerC0 η)| + |Fv (xof Ps innerC0 η)| ≤ C_str * (a + 1) ^ (k_ld + 41) * Ps ^ 2) ∧
      (∀ x ∈ Icc (xof Ps innerC0 (-(100 * Real.log Ps))) (xof Ps innerC0 (K_s * Real.log Ps)),
        |Pr.E x * wD x * uφ x + ν * rD x * vφ x| ≤
          9 * 10 ^ 6 * (K_s + 1) * N_mode * (a + 1) ^ 24 * Pr.E x)) :
    let W1 : ouDomain ha := ⟨(W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1, (Submodule.mem_prod.mp W.2).1⟩
    let W2 : ouDomain ha := ⟨(W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2, (Submodule.mem_prod.mp W.2).2⟩
    √(formNormSq ha (W1 : Lp ℂ 2 (ouMeasure a))) +
      √(formNormSq ha (W2 : Lp ℂ 2 (ouMeasure a))) +
      ‖dilOp ha W1‖ + ‖dilOp ha W2‖ + ‖Pr.SE.op (W1 : Lp ℂ 2 (ouMeasure a))‖ ≤
        C_sp * (a + 1) ^ k_sp ∧
    a * √(∫ x : ℝ, ‖(x : ℂ) * ouRep ha (W1 : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2 ∂(ouMeasure a)) +
      a * √(∫ x : ℝ, ‖(x : ℂ) * ouRep ha (W2 : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2 ∂(ouMeasure a)) ≤
        C_sp * (a + 1) ^ k_sp ∧
    (∀ x ∈ Icc (0 : ℝ) 3,
      |(ouRepD ha (W1 : Lp ℂ 2 (ouMeasure a)) x).re| +
        |(ouRepD ha (W2 : Lp ℂ 2 (ouMeasure a)) x).re| ≤ C_sp * (a + 1) ^ k_sp * Ps ∧
      |x * (ouRepD ha (W1 : Lp ℂ 2 (ouMeasure a)) x).re| +
        |x * (ouRepD ha (W2 : Lp ℂ 2 (ouMeasure a)) x).re| ≤ C_sp * (a + 1) ^ k_sp * Ps) ∧
    (∀ x ≥ xof Ps innerC0 (K_H * Real.log Ps),
      |(ouRep ha (W1 : Lp ℂ 2 (ouMeasure a)) x).re| +
        |x * (ouRepD ha (W1 : Lp ℂ 2 (ouMeasure a)) x).re| ≤ C_H * (a + 1) ^ k_H * Ps ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) ∧
      |(ouRepD ha (W1 : Lp ℂ 2 (ouMeasure a)) x).re| ≤ C_H * (a + 1) ^ k_H * Ps ^ (-H) * (1 + x) ^ (1 / 4 : ℝ) ∧
      |(ouRep ha (W2 : Lp ℂ 2 (ouMeasure a)) x).re| ≤ C_H * (a + 1) ^ k_H * (1 + x) ∧
      |x * (ouRepD ha (W2 : Lp ℂ 2 (ouMeasure a)) x).re| ≤ C_H * (a + 1) ^ k_H * Ps ^ (-1 : ℝ) * (1 + x) ∧
      |(ouRepD ha (W2 : Lp ℂ 2 (ouMeasure a)) x).re| ≤ C_H * (a + 1) ^ k_H * Ps ^ (-1 : ℝ)) := by
  intro W1 W2
  have hν0 : 0 < ν := by linarith only [hν1]
  have hPs0 : 0 < Ps := by linarith only [hPs100]
  have hPs1 : 1 ≤ Ps := by linarith only [hPs100]
  have hT1 : 1 ≤ a + 1 := by linarith only [ha800]
  have hT0 : 0 < a + 1 := by linarith only [ha800]
  have hlogP1 : 1 ≤ Real.log Ps := by
    rw [Real.le_log_iff_exp_le hPs0]; have := Real.exp_one_lt_d9; linarith only [this, hPs100]
  have hKH100 : 100 ≤ K_H := by
    have : (9 : ℝ) ≤ max (H + 5) 9 := le_max_right _ _
    linarith only [hKs100, hKH_s, this]
  have hKs_le_KH : K_s ≤ K_H := by
    have : (9 : ℝ) ≤ max (H + 5) 9 := le_max_right _ _
    linarith only [hKH_s, this]
  have hCH0 : 0 ≤ C_H := by
    rw [hCH_eq]; exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith only [hClam0])
  have hB1 : 1 ≤ B := by
    rw [hB_eq]
    linarith only [hCW0, hCH0, hCcold0, hCstr0, hChot0, hCh0, hNmode0, hMφ0, hMdil0, hCld0, hKH100]
  have hB0 : 0 ≤ B := by linarith only [hB1]
  obtain ⟨hFuc, hFvc, hF1_ae, hF2_ae, hF_norm, hF_hot, hF_cold, hF_strip, hJ_strip_s⟩ := hfor
  -- Step 1: Hot envelopes from `centralenvv4_hot_column_at`
  have hhot_W_raw := centralenvv4_hot_column_at (k_W := k_W) (k_F := k_F) (k_hot := k_hot)
    Pr ha ha800 hν1 hν2 hDir rfl (fun _ _ => rfl) hPμ hPEc hPFc hPs100 hμ0 hμ1 hlam1 hlamP
    (by linarith only [hH6] : 0 < H) hCW0 hCF0 hChot0 hClam0 (by linarith only [hKs100])
    hKH_s hKH_50 hP_drift hP_s1 hP_xh32 hP_exp3 hP_aux W hstar
    (forcingVec ha Pr ν aDot μDot lamDot wD rD φ) hFuc hFvc hF1_ae hF2_ae
    heq hW_norm hW_strip hF_norm (fun x hx => ⟨(hF_hot x hx).1, (hF_hot x hx).2.1⟩)
  have hhot_W : ∀ x ≥ xof Ps innerC0 (K_H * Real.log Ps),
      |(ouRep ha (W1 : Lp ℂ 2 (ouMeasure a)) x).re| +
        |x * (ouRepD ha (W1 : Lp ℂ 2 (ouMeasure a)) x).re| ≤ C_H * (a + 1) ^ k_H * Ps ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) ∧
      |(ouRepD ha (W1 : Lp ℂ 2 (ouMeasure a)) x).re| ≤ C_H * (a + 1) ^ k_H * Ps ^ (-H) * (1 + x) ^ (1 / 4 : ℝ) ∧
      |(ouRep ha (W2 : Lp ℂ 2 (ouMeasure a)) x).re| ≤ C_H * (a + 1) ^ k_H * (1 + x) ∧
      |x * (ouRepD ha (W2 : Lp ℂ 2 (ouMeasure a)) x).re| ≤ C_H * (a + 1) ^ k_H * Ps ^ (-1 : ℝ) * (1 + x) ∧
      |(ouRepD ha (W2 : Lp ℂ 2 (ouMeasure a)) x).re| ≤ C_H * (a + 1) ^ k_H * Ps ^ (-1 : ℝ) := by
    rw [hCH_eq, hkH_eq]; exact hhot_W_raw
  -- Step 2: `f x ≤ Ps^{-2} (1 + x)^{1/4}` on `x ≥ x_h`
  let x_c := xof Ps innerC0 (-(100 * Real.log Ps))
  let x_s := xof Ps innerC0 (K_s * Real.log Ps)
  let x_h := xof Ps innerC0 (K_H * Real.log Ps)
  have hxs_le_xh : x_s ≤ x_h := by
    unfold x_s x_h xof
    have h1 := mul_le_mul_of_nonneg_right hKs_le_KH (by linarith only [hlogP1])
    have h2 := div_le_div_of_nonneg_right (show K_s * Real.log Ps - innerC0 ≤ K_H * Real.log Ps - innerC0 by
      linarith only [h1]) hPs0.le
    linarith only [h2]
  have hfh_hot : ∀ x ≥ x_h, f x ≤ Ps ^ (-2 : ℝ) * (1 + x) ^ (1 / 4 : ℝ) := by
    have hfxh : f x_h ≤ Ps ^ (-2 : ℝ) := by
      have hη_eq : innerC0 + Ps * (x_h - 1) = K_H * Real.log Ps := by
        simp only [x_h, xof]; field_simp [hPs0.ne']; ring
      have hη20 : 20 ≤ innerC0 + Ps * (x_h - 1) := by rw [hη_eq]; nlinarith only [hKH100, hlogP1]
      have h3 := hDir.hH3iii x_h hη20 (by linarith only [hP_xh32])
      rw [hη_eq] at h3
      have hsplit : Real.exp (-((K_H * Real.log Ps - 20) / 50)) =
          Real.exp (20 / 50) * Real.exp (-(K_H / 50 * Real.log Ps)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsplit, exp_neg_mul_log_eq_rpow hPs0] at h3
      have he25 : 23 * Real.exp (20 / 50 : ℝ) ≤ 40 := by
        have h1 := Real.exp_bound (x := (2 / 5 : ℝ)) (n := 3) (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
          Nat.factorial, pow_one, Nat.cast_one, div_one, zero_add] at h1
        norm_num at h1
        have : Real.exp (20 / 50 : ℝ) = Real.exp (2 / 5 : ℝ) := by norm_num
        rw [this]; linarith only [(abs_le.mp h1).2]
      have hKH_4 : 4 ≤ K_H / 50 := by
        have : 9 ≤ max (H + 5) 9 := le_max_right _ _
        linarith only [hKH_50, this]
      have hP_le : Ps ^ (-(K_H / 50)) ≤ Ps ^ (-3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hPs1 (by linarith only [hKH_4])
      have hP3 : 40 * Ps ^ (-3 : ℝ) ≤ Ps ^ (-2 : ℝ) := by
        have hsp : Ps ^ (-3 : ℝ) = Ps⁻¹ * Ps ^ (-2 : ℝ) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hPs0]; congr 1; norm_num
        rw [hsp, ← mul_assoc]
        have h40 : 40 * Ps⁻¹ ≤ 1 := by rw [mul_inv_le_iff₀ hPs0]; linarith only [hPs100]
        exact mul_le_of_le_one_left (Real.rpow_nonneg hPs0.le _) h40
      calc f x_h ≤ 23 * (Real.exp (20 / 50) * Ps ^ (-(K_H / 50))) := h3
        _ = (23 * Real.exp (20 / 50)) * Ps ^ (-(K_H / 50)) := by ring
        _ ≤ 40 * Ps ^ (-3 : ℝ) := mul_le_mul he25 hP_le (Real.rpow_nonneg hPs0.le _) (by norm_num)
        _ ≤ Ps ^ (-2 : ℝ) := hP3
    have htail := htail_comparison ha hν0 hμ0 (by linarith only [ha800, hμ1])
      (by linarith only [hP_xh1] : 0 < x_h)
      (f := f) (f' := f') (f'' := fun x => (a * x * f' x - (μ - Pr.E x) * f x) / ν)
      (fun x hx => (hDir.hode x (by linarith only [hP_xh1, hx])).1)
      (fun x hx => (hDir.hode x (by linarith only [hP_xh1, hx])).2)
      (fun x _ => by field_simp [hν0.ne']; ring)
      (fun x hx => (hDir.hE x (by linarith only [hP_xh1, hx])).1)
      (fun x hx => (hDir.henv x (by linarith only [hP_xh1, hx])).1)
      ⟨f 0, 1, fun x hx => by
        have h1 := (hDir.henv x (by linarith only [hP_xh1, hx])).2
        have h2 : (1 + x) ^ (1 / 4 : ℝ) ≤ (1 + x) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hP_xh1, hx]) (by norm_num)
        rw [Real.rpow_one] at h2
        simpa [pow_one] using h1.trans (mul_le_mul_of_nonneg_left h2 (hDir.henv 0 le_rfl).1.le)⟩
    intro x hx
    have h1 := (htail.2 x hx).2
    have h2 : 1 ≤ x / x_h := (one_le_div (by linarith only [hP_xh1])).mpr hx
    have h3 : x / x_h ≤ 1 + x := by rw [div_le_iff₀ (by linarith only [hP_xh1])]; nlinarith only [hP_xh1, hx]
    have h4 : (x / x_h) ^ (μ / a) ≤ (x / x_h) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h2 (by rw [div_le_iff₀ ha]; linarith only [ha800, hμ1])
    have hxh_div0 : 0 ≤ x / x_h := div_nonneg (by linarith only [hP_xh1, hx]) (by linarith only [hP_xh1])
    have h5 : (x / x_h) ^ (1 / 4 : ℝ) ≤ (1 + x) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hxh_div0 h3 (by norm_num)
    exact h1.trans (mul_le_mul hfxh (h4.trans h5) (Real.rpow_nonneg hxh_div0 _) (Real.rpow_nonneg hPs0.le _))
  -- Step 3: Uniformize bounds into opaque `M_base = B * (a + 1)^k_m`
  have hCW_B : C_W ≤ B := by rw [hB_eq]; linarith only [hCH0, hCcold0, hCstr0, hChot0, hCh0, hNmode0, hMφ0, hMdil0, hCld0, hKH100]
  have hCH_B : C_H ≤ B := by rw [hB_eq]; linarith only [hCW0, hCcold0, hCstr0, hChot0, hCh0, hNmode0, hMφ0, hMdil0, hCld0, hKH100]
  have hCcold_B : C_cold ≤ B := by rw [hB_eq]; linarith only [hCW0, hCH0, hCstr0, hChot0, hCh0, hNmode0, hMφ0, hMdil0, hCld0, hKH100]
  have hCstr_B : C_str ≤ B := by rw [hB_eq]; linarith only [hCW0, hCH0, hCcold0, hChot0, hCh0, hNmode0, hMφ0, hMdil0, hCld0, hKH100]
  have hChot_B : C_hot ≤ B := by rw [hB_eq]; linarith only [hCW0, hCH0, hCcold0, hCstr0, hCh0, hNmode0, hMφ0, hMdil0, hCld0, hKH100]
  have hCh_B : C_h + 1 ≤ B := by rw [hB_eq]; linarith only [hCW0, hCH0, hCcold0, hCstr0, hChot0, hNmode0, hMφ0, hMdil0, hCld0, hKH100]
  have hNm_B : N_mode ≤ B := by rw [hB_eq]; linarith only [hCW0, hCH0, hCcold0, hCstr0, hChot0, hCh0, hMφ0, hMdil0, hCld0, hKH100]
  have hMφ_B : M_φ ≤ B := by rw [hB_eq]; linarith only [hCW0, hCH0, hCcold0, hCstr0, hChot0, hCh0, hNmode0, hMdil0, hCld0, hKH100]
  have hMdil_B : M_dil ≤ B := by rw [hB_eq]; linarith only [hCW0, hCH0, hCcold0, hCstr0, hChot0, hCh0, hNmode0, hMφ0, hCld0, hKH100]
  have hKH_B : K_H + 100 ≤ 2 * B := by rw [hB_eq]; linarith only [hCW0, hCH0, hCcold0, hCstr0, hChot0, hCh0, hNmode0, hMφ0, hMdil0, hCld0, hKH100]
  have hkW_m : (a + 1) ^ k_W ≤ (a + 1) ^ k_m := pow_le_pow_right₀ hT1 (by omega)
  have hkH_m : (a + 1) ^ k_H ≤ (a + 1) ^ k_m := pow_le_pow_right₀ hT1 (by omega)
  have hkhot_m : (a + 1) ^ k_hot ≤ (a + 1) ^ k_m := pow_le_pow_right₀ hT1 (by omega)
  have hkld41_m : (a + 1) ^ (k_ld + 41) ≤ (a + 1) ^ k_m := pow_le_pow_right₀ hT1 (by omega)
  have hk24_m : (a + 1) ^ 24 ≤ (a + 1) ^ k_m := pow_le_pow_right₀ hT1 (by omega)
  have hk22_m : (a + 1) ^ 22 ≤ (a + 1) ^ k_m := pow_le_pow_right₀ hT1 (by omega)
  have hkφ_m : (a + 1) ^ k_φ ≤ (a + 1) ^ k_m := pow_le_pow_right₀ hT1 (by omega)
  have hkdil_m : (a + 1) ^ k_dil ≤ (a + 1) ^ k_m := pow_le_pow_right₀ hT1 (by omega)
  obtain ⟨M_base, hMbase_eq⟩ : ∃ M_base : ℝ, M_base = B * (a + 1) ^ k_m := ⟨_, rfl⟩
  have hMbase0 : 0 ≤ M_base := by rw [hMbase_eq]; exact mul_nonneg hB0 (pow_nonneg hT0.le k_m)
  have hord_bd : ‖forcingOrd ha aDot μDot lamDot φ‖ ≤ 8 * B * M_base := by
    have h1 := norm_forcingOrd_le ha aDot μDot lamDot φ
    have hmax : max ‖dilOp ha ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1, (Submodule.mem_prod.mp φ.2).1⟩‖
        ‖dilOp ha ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2, (Submodule.mem_prod.mp φ.2).2⟩‖ ≤
        M_dil * (a + 1) ^ k_dil := max_le hφ_dil.1 hφ_dil.2
    have hlamDot_le : |lamDot| ≤ C_ld * (a + 1) ^ k_ld :=
      hlamDot.trans (div_le_self (mul_nonneg hCld0 (pow_nonneg hT0.le k_ld)) hPs1)
    have hμDot_le : |μDot| ≤ 4 := hμDot_bd.trans (by linarith only [hμ1])
    have hk_ldφ : (a + 1) ^ k_ld * (a + 1) ^ k_φ ≤ (a + 1) ^ k_m := by
      rw [← pow_add]; exact pow_le_pow_right₀ hT1 (by omega)
    have ht1 : |aDot| * max ‖dilOp ha ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1, (Submodule.mem_prod.mp φ.2).1⟩‖
        ‖dilOp ha ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2, (Submodule.mem_prod.mp φ.2).2⟩‖ ≤
        3 * B * M_base := by
      calc _ ≤ 3 * (M_dil * (a + 1) ^ k_dil) := mul_le_mul haDot_bd hmax (le_max_of_le_left (norm_nonneg _)) (by norm_num)
        _ ≤ 3 * M_base := by rw [hMbase_eq]; exact mul_le_mul_of_nonneg_left (mul_le_mul hMdil_B hkdil_m (pow_nonneg hT0.le k_dil) hB0) (by norm_num)
        _ ≤ 3 * B * M_base := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) hB1) hMbase0
    have ht2 : (|μDot| + |lamDot|) * ‖(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ 5 * B * M_base := by
      have h3 := mul_le_mul (add_le_add hμDot_le hlamDot_le) hφ_norm (norm_nonneg _)
        (add_nonneg (by norm_num) (mul_nonneg hCld0 (pow_nonneg hT0.le k_ld)))
      have h4 : (4 + C_ld * (a + 1) ^ k_ld) * (M_φ * (a + 1) ^ k_φ) ≤ (4 + C_ld) * M_φ * (a + 1) ^ k_m := by
        have s1 : 4 * M_φ * (a + 1) ^ k_φ ≤ 4 * M_φ * (a + 1) ^ k_m :=
          mul_le_mul_of_nonneg_left hkφ_m (mul_nonneg (by norm_num) hMφ0)
        have s2 : C_ld * M_φ * ((a + 1) ^ k_ld * (a + 1) ^ k_φ) ≤ C_ld * M_φ * (a + 1) ^ k_m :=
          mul_le_mul_of_nonneg_left hk_ldφ (mul_nonneg hCld0 hMφ0)
        linarith only [s1, s2, show (4 + C_ld * (a + 1) ^ k_ld) * (M_φ * (a + 1) ^ k_φ) =
          4 * M_φ * (a + 1) ^ k_φ + C_ld * M_φ * ((a + 1) ^ k_ld * (a + 1) ^ k_φ) by ring]
      have h4C : 4 + C_ld ≤ 5 * B := by rw [hB_eq]; linarith only [hCW0, hCH0, hCcold0, hCstr0, hChot0, hCh0, hNmode0, hMφ0, hMdil0, hCld0, hKH100]
      have h5 : (4 + C_ld) * M_φ * (a + 1) ^ k_m ≤ 5 * B * M_base := by
        calc (4 + C_ld) * M_φ * (a + 1) ^ k_m ≤ (5 * B) * B * (a + 1) ^ k_m :=
              mul_le_mul_of_nonneg_right (mul_le_mul h4C hMφ_B hMφ0 (mul_nonneg (by norm_num) hB0)) (pow_nonneg hT0.le k_m)
          _ = 5 * B * M_base := by rw [hMbase_eq]; ring
      exact h3.trans (h4.trans h5)
    exact h1.trans (by linarith only [ht1, ht2])
  -- Extend `J` and `Fu, Fv` from `[x_c, x_s]` to `[x_c, x_h]`
  let uφ := fun x => (ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re
  let uφ' := fun x => (ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re
  let vφ := fun x => (ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re
  let vφ' := fun x => (ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re
  let J : ℝ → ℝ := fun x => Pr.E x * wD x * uφ x + ν * rD x * vφ x
  have hE_ge1_sh : ∀ x ∈ Icc x_s x_h, 1 ≤ Pr.E x := fun x hx => by
    have hη_eq : innerC0 + Ps * (x_s - 1) = K_s * Real.log Ps := by simp only [x_s, xof]; field_simp [hPs0.ne']; ring
    have hη20 : 20 ≤ innerC0 + Ps * (x - 1) := by
      have : K_s * Real.log Ps ≤ innerC0 + Ps * (x - 1) := by rw [← hη_eq]; nlinarith only [hx.1, hPs0]
      nlinarith only [this, hKs100, hlogP1]
    have h3i := hDir.hH3i x hη20 (hx.2.trans (by linarith only [hP_xh32]))
    have hx0 : 0 ≤ x := by linarith only [hP_s1, hx.1]
    have h1mf : 1 - f x ≤ 1 := by linarith only [(hDir.henv x hx0).1]
    have hdiv : 1 / 400 ≤ Pr.E x / (ν * Ps ^ 2) := by
      have hE0 := (hDir.hE x hx0).1
      nlinarith only [h3i, h1mf, div_nonneg hE0 (mul_nonneg hν0.le (sq_nonneg Ps))]
    have h1 : ν * Ps ^ 2 / 400 ≤ Pr.E x := by
      have := (le_div_iff₀ (mul_pos hν0 (sq_pos_of_pos hPs0))).mp hdiv; linarith only [this]
    have hP2 : 800 ≤ Ps ^ 2 := by nlinarith only [hPs100]
    nlinarith only [h1, hν1, hP2]
  have hP_negH1_le1 : Ps ^ (-(max (H + 5) 9 + 3)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by have : (9 : ℝ) ≤ max (H + 5) 9 := le_max_right _ _; linarith only [this])
  have hJ_strip_h : ∀ x ∈ Icc x_c x_h, |J x| ≤ 14 * 10 ^ 7 * B * M_base * Pr.E x := fun x hx => by
    rcases le_or_gt x x_s with hxs | hxs
    · have h1 := hJ_strip_s x ⟨hx.1, hxs⟩
      have hK_le : K_s + 1 ≤ B := by rw [hB_eq]; linarith only [hKs_le_KH, hCW0, hCH0, hCcold0, hCstr0, hChot0, hCh0, hNmode0, hMφ0, hMdil0, hCld0]
      have hcoef : 9 * 10 ^ 6 * (K_s + 1) * N_mode * (a + 1) ^ 24 ≤ 14 * 10 ^ 7 * B * M_base := by
        have hKN : (K_s + 1) * N_mode ≤ B * B := mul_le_mul hK_le hNm_B hNmode0 hB0
        have hmul := mul_le_mul hKN hk24_m (pow_nonneg hT0.le 24) (mul_nonneg hB0 hB0)
        have : 9 * 10 ^ 6 * ((K_s + 1) * N_mode * (a + 1) ^ 24) ≤ 14 * 10 ^ 7 * (B * B * (a + 1) ^ k_m) := by
          have hpos : 0 ≤ B * B * (a + 1) ^ k_m := mul_nonneg (mul_nonneg hB0 hB0) (pow_nonneg hT0.le k_m)
          linarith only [mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 9 * 10 ^ 6), hpos]
        rw [hMbase_eq]; linarith only [this]
      exact h1.trans (mul_le_mul_of_nonneg_right hcoef (hDir.hE x (by linarith only [hP_xc_half, hx.1])).1)
    · have h1 := (hF_hot x hxs.le).2.2
      have hE1 := hE_ge1_sh x ⟨hxs.le, hx.2⟩
      have hsq : (1 + x) ^ (1 / 2 : ℝ) ≤ 2 := by
        have h2 : (1 + x) ^ (1 / 2 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by linarith only [hP_s1, hxs]) (by linarith only [hP_xh32, hx.2]) (by norm_num)
        have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
          rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        linarith only [h2, h4]
      have hJ_le : |J x| ≤ 14 * 10 ^ 7 * (C_h + 1) * (a + 1) ^ 22 := by
        have h7c : 0 ≤ 7 * 10 ^ 7 * (C_h + 1) * (a + 1) ^ 22 :=
          mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hCh0])) (pow_nonneg hT0.le 22)
        calc |J x| ≤ |Pr.E x * wD x * uφ x| + |ν * rD x * vφ x| := abs_add_le _ _
          _ ≤ 7 * 10 ^ 7 * (C_h + 1) * (a + 1) ^ 22 * Ps ^ (-(max (H + 5) 9 + 3)) * (1 + x) ^ (1 / 2 : ℝ) := h1
          _ ≤ 7 * 10 ^ 7 * (C_h + 1) * (a + 1) ^ 22 * 1 * 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hP_negH1_le1 h7c) hsq
                (Real.rpow_nonneg (by linarith only [hP_s1, hxs]) _) (mul_nonneg h7c zero_le_one)
          _ = 14 * 10 ^ 7 * (C_h + 1) * (a + 1) ^ 22 := by ring
      have hcoef : 14 * 10 ^ 7 * (C_h + 1) * (a + 1) ^ 22 ≤ 14 * 10 ^ 7 * B * M_base := by
        have h2 := mul_le_mul hCh_B hk22_m (pow_nonneg hT0.le 22) hB0
        have h3 : B * (a + 1) ^ k_m ≤ B * M_base := by rw [← hMbase_eq]; exact le_mul_of_one_le_left hMbase0 hB1
        have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) (by norm_num : (0 : ℝ) ≤ 14 * 10 ^ 7)
        linarith only [h4]
      exact hJ_le.trans (hcoef.trans (le_mul_of_one_le_right (mul_nonneg (mul_nonneg (by norm_num) hB0) hMbase0) hE1))
  have hF_strip_h : ∀ x ∈ Icc x_c x_h,
      |forcingFu aDot μDot lamDot ν Pr.E wD rD uφ uφ' vφ x| +
      |forcingFv aDot lamDot ν Pr.E wD rD uφ vφ vφ' x| ≤ 4 * M_base * Ps ^ 2 := fun x hx => by
    rcases le_or_gt x x_s with hxs | hxs
    · let η := innerC0 + Ps * (x - 1)
      have hx_eq : x = xof Ps innerC0 η := by simp only [η, xof]; field_simp [hPs0.ne']; ring
      have hη_abs : |η| ≤ K_s * Real.log Ps := by
        have hlo : -(K_s * Real.log Ps) ≤ η := by
          have h1 : -(100 * Real.log Ps) ≤ η := by
            have := hx.1; unfold x_c xof at this
            have h2 := (div_le_iff₀ hPs0).mp (show (-(100 * Real.log Ps) - innerC0) / Ps ≤ x - 1 by linarith only [this])
            simp only [η]; linarith only [h2]
          nlinarith only [h1, hKs100, hlogP1]
        have hhi : η ≤ K_s * Real.log Ps := by
          have := hxs; unfold x_s xof at this
          have h2 := (le_div_iff₀ hPs0).mp (show x - 1 ≤ (K_s * Real.log Ps - innerC0) / Ps by linarith only [this])
          simp only [η]; linarith only [h2]
        exact abs_le.mpr ⟨hlo, hhi⟩
      have h1 := hF_strip η hη_abs
      rw [← hx_eq] at h1
      have hcoef : C_str * (a + 1) ^ (k_ld + 41) ≤ 4 * M_base := by
        have := mul_le_mul hCstr_B hkld41_m (pow_nonneg hT0.le (k_ld + 41)) hB0
        rw [← hMbase_eq] at this; linarith only [this, hMbase0]
      exact h1.trans (mul_le_mul_of_nonneg_right hcoef (sq_nonneg Ps))
    · have hh := hF_hot x hxs.le
      have hsq : (1 + x) ^ (1 / 2 : ℝ) ≤ 2 := by
        have h2 : (1 + x) ^ (1 / 2 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by linarith only [hP_s1, hxs]) (by linarith only [hP_xh32, hx.2]) (by norm_num)
        have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
          rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        linarith only [h2, h4]
      have hP1 : Ps ^ (-1 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num)
      have h1 : |forcingFu aDot μDot lamDot ν Pr.E wD rD uφ uφ' vφ x| ≤ 2 * M_base := by
        have hcoef : C_hot * (a + 1) ^ k_hot ≤ M_base := by
          rw [hMbase_eq]; exact mul_le_mul hChot_B hkhot_m (pow_nonneg hT0.le k_hot) hB0
        calc _ ≤ C_hot * (a + 1) ^ k_hot * Ps ^ (-(max (H + 5) 9 + 3)) * (1 + x) ^ (1 / 2 : ℝ) := hh.1
          _ ≤ M_base * 1 * 2 :=
              mul_le_mul (mul_le_mul hcoef hP_negH1_le1 (Real.rpow_nonneg hPs0.le _) hMbase0) hsq
                (Real.rpow_nonneg (by linarith only [hP_s1, hxs]) _) (mul_nonneg hMbase0 zero_le_one)
          _ = 2 * M_base := by ring
      have h2 : |forcingFv aDot lamDot ν Pr.E wD rD uφ vφ vφ' x| ≤ 2 * M_base := by
        have hcoef : C_hot * (a + 1) ^ k_hot ≤ M_base := by
          rw [hMbase_eq]; exact mul_le_mul hChot_B hkhot_m (pow_nonneg hT0.le k_hot) hB0
        calc _ ≤ C_hot * (a + 1) ^ k_hot * Ps ^ (-1 : ℝ) * (1 + x) ^ (1 / 2 : ℝ) := hh.2.1
          _ ≤ M_base * 1 * 2 :=
              mul_le_mul (mul_le_mul hcoef hP1 (Real.rpow_nonneg hPs0.le _) hMbase0) hsq
                (Real.rpow_nonneg (by linarith only [hP_s1, hxs]) _) (mul_nonneg hMbase0 zero_le_one)
          _ = 2 * M_base := by ring
      have h12 : |forcingFu aDot μDot lamDot ν Pr.E wD rD uφ uφ' vφ x| +
          |forcingFv aDot lamDot ν Pr.E wD rD uφ vφ vφ' x| ≤ 4 * M_base := by linarith only [h1, h2]
      exact h12.trans (le_mul_of_one_le_right (mul_nonneg (by norm_num) hMbase0) (one_le_pow₀ hPs1))
  -- Step 4: Apply `spatial_energy_and_dil_at`
  have hW_strip_Icc : ∀ x ∈ Icc x_c x_h,
      ‖ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤ M_base ∧
      ‖ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤ M_base := fun x hx => by
    let η := innerC0 + Ps * (x - 1)
    have hx_eq : x = xof Ps innerC0 η := by simp only [η, xof]; field_simp [hPs0.ne']; ring
    have hη_abs : |η| ≤ K_H * Real.log Ps := by
      have hlo : -(K_H * Real.log Ps) ≤ η := by
        have h1 : -(100 * Real.log Ps) ≤ η := by
          have := hx.1; unfold x_c xof at this
          have h2 := (div_le_iff₀ hPs0).mp (show (-(100 * Real.log Ps) - innerC0) / Ps ≤ x - 1 by linarith only [this])
          simp only [η]; linarith only [h2]
        nlinarith only [h1, hKH100, hlogP1]
      have hhi : η ≤ K_H * Real.log Ps := by
        have := hx.2; unfold x_h xof at this
        have h2 := (le_div_iff₀ hPs0).mp (show x - 1 ≤ (K_H * Real.log Ps - innerC0) / Ps by linarith only [this])
        simp only [η]; linarith only [h2]
      exact abs_le.mpr ⟨hlo, hhi⟩
    have h1 := hW_strip η hη_abs
    rw [← hx_eq] at h1
    have hcoef : C_W * (a + 1) ^ k_W ≤ M_base := by
      rw [hMbase_eq]; exact mul_le_mul hCW_B hkW_m (pow_nonneg hT0.le k_W) hB0
    exact ⟨by linarith only [h1, hcoef, norm_nonneg (ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x)],
      by linarith only [h1, hcoef, norm_nonneg (ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x)]⟩
  obtain ⟨hW1_re, hW1_d⟩ := ouRep_re_of_star ha W1 (congrArg Prod.fst hstar)
  obtain ⟨hW2_re, hW2_d⟩ := ouRep_re_of_star ha W2 (congrArg Prod.snd hstar)
  obtain ⟨hφ1_re, _⟩ := ouRep_re_of_star ha ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1, (Submodule.mem_prod.mp φ.2).1⟩ (congrArg Prod.fst hφ_star)
  obtain ⟨hφ2_re, _⟩ := ouRep_re_of_star ha ⟨(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2, (Submodule.mem_prod.mp φ.2).2⟩ (congrArg Prod.snd hφ_star)
  have hSE_ae := SE_op_forcing_ae ha Pr wD rD φ hφ_star hF1_ae
  have hEn := spatial_energy_and_dil_at (H := H)
    (M_W := M_base) (M_h := M_base) (M_ord := 8 * B * M_base) (M_φ := M_base)
    (M_Jc := 1) (M_Js := 14 * 10 ^ 7 * B * M_base) (M_Jh := 7 * 10 ^ 7 * M_base)
    Pr ha ha800 hν1 hν2 hDir rfl (fun _ _ => rfl) hPμ hPEc.continuousOn hE_pos
    hPs100 hKH100 (by linarith only [hH6]) hμ0.le hμ1 hlam1
    hMbase0 hMbase0 (mul_nonneg (mul_nonneg (by norm_num) hB0) hMbase0) hMbase0 zero_le_one
    (mul_nonneg (mul_nonneg (by norm_num) hB0) hMbase0) (mul_nonneg (by norm_num) hMbase0)
    (by linarith only [hP_xc_half]) (by linarith only [hP_xc_1, hP_xh1]) hP_xh1 hP_xh32
    hlogPs_le hP_aT hCq_strip hCq_cold hfh_hot W φ
    (forcingOrd ha aDot μDot lamDot φ)
    (R10.toLpOU a (fun x => (forcingReactDensity ν Pr.E wD rD uφ vφ x : ℂ)))
    heq
    (hW_norm.trans (by rw [hMbase_eq]; exact mul_le_mul hCW_B hkW_m (pow_nonneg hT0.le k_W) hB0))
    (hφ_norm.trans (by rw [hMbase_eq]; exact mul_le_mul hMφ_B hkφ_m (pow_nonneg hT0.le k_φ) hB0))
    hord_bd hSE_ae hW_strip_Icc
    (fun x hx => by
      have hx0 : 0 < x := by linarith only [hP_xh1, hx]
      have h1 := hhot_W x hx
      have hCH_M : C_H * (a + 1) ^ k_H ≤ M_base := by
        rw [hMbase_eq]; exact mul_le_mul hCH_B hkH_m (pow_nonneg hT0.le k_H) hB0
      have hP_negH : Ps ^ (-H) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by linarith only [hH6])
      have hP_neg1 : Ps ^ (-1 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [(hW1_re x hx0.le).2]
        have hu : |(ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re| ≤
            C_H * (a + 1) ^ k_H * Ps ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) := by
          linarith only [h1.1, abs_nonneg (x * (ouRepD ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re)]
        exact hu.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCH_M (Real.rpow_nonneg hPs0.le (-H)))
          (Real.rpow_nonneg (by linarith only [hx0] : (0 : ℝ) ≤ 1 + x) (5 / 4 : ℝ)))
      · rw [(hW2_re x hx0.le).2]
        exact h1.2.2.1.trans (mul_le_mul_of_nonneg_right hCH_M (by linarith only [hx0]))
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, (hW1_d x hx0).2.2, ← abs_mul]
        have hxu : |x * (ouRepD ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re| ≤
            C_H * (a + 1) ^ k_H * Ps ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) := by
          linarith only [h1.1, abs_nonneg ((ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re)]
        calc |x * (ouRepD ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re|
            ≤ C_H * (a + 1) ^ k_H * Ps ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) := hxu
          _ ≤ M_base * 1 * (1 + x) ^ (5 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul hCH_M hP_negH (Real.rpow_nonneg hPs0.le _) hMbase0)
                (Real.rpow_nonneg (by linarith only [hx0] : (0 : ℝ) ≤ 1 + x) _)
          _ = M_base * (1 + x) ^ (5 / 4 : ℝ) := by ring
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, (hW2_d x hx0).2.2, ← abs_mul]
        calc |x * (ouRepD ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re|
            ≤ C_H * (a + 1) ^ k_H * Ps ^ (-1 : ℝ) * (1 + x) := h1.2.2.2.1
          _ ≤ M_base * 1 * (1 + x) :=
              mul_le_mul_of_nonneg_right (mul_le_mul hCH_M hP_neg1 (Real.rpow_nonneg hPs0.le _) hMbase0) (by linarith only [hx0])
          _ = M_base * (1 + x) := by ring)
    (fun x hx => by
      have h1 := (hF_cold x hx).2
      rw [one_mul, (hφ1_re x hx.1).2, (hφ2_re x hx.1).2]
      have htri : |J x| ≤ |Pr.E x * wD x| * |uφ x| + |ν * rD x| * |vφ x| := by
        calc |J x| ≤ |Pr.E x * wD x * uφ x| + |ν * rD x * vφ x| := abs_add_le _ _
          _ = |Pr.E x * wD x| * |uφ x| + |ν * rD x| * |vφ x| := by
              rw [abs_mul (Pr.E x * wD x), abs_mul (ν * rD x)]
      have s1 : |Pr.E x * wD x| * |uφ x| ≤ 1 * |uφ x| :=
        mul_le_mul_of_nonneg_right (by linarith only [h1, abs_nonneg (ν * rD x)]) (abs_nonneg _)
      have s2 : |ν * rD x| * |vφ x| ≤ 1 * |vφ x| :=
        mul_le_mul_of_nonneg_right (by linarith only [h1, abs_nonneg (Pr.E x * wD x)]) (abs_nonneg _)
      linarith only [htri, s1, s2])
    hJ_strip_h
    (fun x hx => by
      have h1 := (hF_hot x (hxs_le_xh.trans hx)).2.2
      have hcoef : (C_h + 1) * (a + 1) ^ 22 ≤ M_base := by
        rw [hMbase_eq]; exact mul_le_mul hCh_B hk22_m (pow_nonneg hT0.le 22) hB0
      have hcoef7 : 7 * 10 ^ 7 * (C_h + 1) * (a + 1) ^ 22 ≤ 7 * 10 ^ 7 * M_base := by
        rw [mul_assoc (7 * 10 ^ 7 : ℝ)]
        exact mul_le_mul_of_nonneg_left hcoef (by norm_num)
      calc |J x| ≤ |Pr.E x * wD x * uφ x| + |ν * rD x * vφ x| := abs_add_le _ _
        _ ≤ 7 * 10 ^ 7 * (C_h + 1) * (a + 1) ^ 22 * Ps ^ (-(max (H + 5) 9 + 3)) * (1 + x) ^ (1 / 2 : ℝ) := h1
        _ ≤ 7 * 10 ^ 7 * M_base * 1 * (1 + x) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hcoef7
              hP_negH1_le1 (Real.rpow_nonneg hPs0.le _) (mul_nonneg (by norm_num) hMbase0))
              (Real.rpow_nonneg (by linarith only [hP_xh1, hx] : (0 : ℝ) ≤ 1 + x) _)
        _ = 7 * 10 ^ 7 * M_base * (1 + x) ^ (1 / 2 : ℝ) := by ring)
  -- Bound `E_tot ≤ M_E ^ 2` with opaque `M_E = 10^8 * B * (a + 1)^3 * M_base`
  obtain ⟨M_E, hME_eq⟩ : ∃ M_E : ℝ, M_E = 10 ^ 8 * B * (a + 1) ^ 3 * M_base := ⟨_, rfl⟩
  have hME0 : 0 ≤ M_E := by
    rw [hME_eq]; exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB0) (pow_nonneg hT0.le 3)) hMbase0
  have hEtot_le : 2 * ((a + 12) * M_base ^ 2 + 120000 * (K_H + 100) * (a + 1) ^ 4 * M_base ^ 2 +
      4800 * M_base ^ 2 + 2 * M_base * (8 * B * M_base) + 6 * 1 * (M_base ^ 2 + M_base ^ 2) +
      540 * (K_H + 100) * (a + 1) ^ 3 * (14 * 10 ^ 7 * B * M_base) * M_base +
      144 * (7 * 10 ^ 7 * M_base) * M_base) ≤ M_E ^ 2 := by
    rw [hME_eq]; exact spatial_pack_Etot_le ha800 hB1 hKH_B hMbase0
  have hD1_le : formNormSq ha (W1 : Lp ℂ 2 (ouMeasure a)) ≤ M_E ^ 2 := hEn.1.trans hEtot_le
  have hD2_le : formNormSq ha (W2 : Lp ℂ 2 (ouMeasure a)) ≤ M_E ^ 2 := hEn.2.1.trans hEtot_le
  have hSE_le : ‖Pr.SE.op (W1 : Lp ℂ 2 (ouMeasure a))‖ ^ 2 ≤ M_E ^ 2 := hEn.2.2.1.trans hEtot_le
  have hMbase_le_ME : M_base ≤ M_E := by
    rw [hME_eq]
    exact le_mul_of_one_le_left hMbase0 (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hB1) (one_le_pow₀ hT1))
  have h2aM : 2 * a * M_base ^ 2 ≤ M_E ^ 2 := by
    have ha_le : 2 * a ≤ (10 ^ 8 * B * (a + 1) ^ 3) ^ 2 := by
      have h1 : 2 * a ≤ 2 * (a + 1) := by linarith only [ha800]
      have h2 : 2 * (a + 1) ≤ (a + 1) ^ 3 := by nlinarith only [ha800, sq_nonneg (a + 1)]
      have h3 : (a + 1) ^ 3 ≤ 10 ^ 8 * B * (a + 1) ^ 3 :=
        le_mul_of_one_le_left (pow_nonneg hT0.le 3) (one_le_mul_of_one_le_of_one_le (by norm_num) hB1)
      have h4 : 1 ≤ 10 ^ 8 * B * (a + 1) ^ 3 :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hB1) (one_le_pow₀ hT1)
      exact h1.trans (h2.trans (h3.trans (le_self_pow₀ h4 two_ne_zero)))
    have he : M_E ^ 2 = (10 ^ 8 * B * (a + 1) ^ 3) ^ 2 * M_base ^ 2 := by rw [hME_eq]; ring
    rw [he]; exact mul_le_mul_of_nonneg_right ha_le (sq_nonneg _)
  have h48M : 48 * M_base ^ 2 ≤ M_E ^ 2 := by
    have h48 : (48 : ℝ) ≤ (10 ^ 8 * B * (a + 1) ^ 3) ^ 2 := by
      have h1 : (10 ^ 8 : ℝ) ≤ 10 ^ 8 * B * (a + 1) ^ 3 := by
        rw [mul_assoc]
        exact le_mul_of_one_le_right (by norm_num) (one_le_mul_of_one_le_of_one_le hB1 (one_le_pow₀ hT1))
      have h2 : (48 : ℝ) ≤ (10 ^ 8 : ℝ) ^ 2 := by norm_num
      exact h2.trans (pow_le_pow_left₀ (by norm_num) h1 2)
    have he : M_E ^ 2 = (10 ^ 8 * B * (a + 1) ^ 3) ^ 2 * M_base ^ 2 := by rw [hME_eq]; ring
    rw [he]; exact mul_le_mul_of_nonneg_right h48 (sq_nonneg _)
  have h5_9 : 4 * M_E ^ 2 + M_E ^ 2 ≤ (3 * M_E) ^ 2 := by
    have h9 : (3 * M_E) ^ 2 = 9 * M_E ^ 2 := by ring
    linarith only [h9, sq_nonneg M_E]
  have hM1_sq : a ^ 2 * ∫ x : ℝ, ‖(x : ℂ) * ouRep ha (W1 : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2 ∂(ouMeasure a) ≤ (3 * M_E) ^ 2 :=
    (hEn.2.2.2.1.trans (add_le_add (mul_le_mul_of_nonneg_left hEtot_le (by norm_num)) h2aM)).trans h5_9
  have hM2_sq : a ^ 2 * ∫ x : ℝ, ‖(x : ℂ) * ouRep ha (W2 : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2 ∂(ouMeasure a) ≤ (3 * M_E) ^ 2 :=
    (hEn.2.2.2.2.1.trans (add_le_add (mul_le_mul_of_nonneg_left hEtot_le (by norm_num)) h2aM)).trans h5_9
  have hdil1_sq : ‖dilOp ha W1‖ ^ 2 ≤ (3 * M_E) ^ 2 :=
    (hEn.2.2.2.2.2.1.trans (add_le_add (mul_le_mul_of_nonneg_left hEtot_le (by norm_num)) h48M)).trans h5_9
  have hdil2_sq : ‖dilOp ha W2‖ ^ 2 ≤ (3 * M_E) ^ 2 :=
    (hEn.2.2.2.2.2.2.trans (add_le_add (mul_le_mul_of_nonneg_left hEtot_le (by norm_num)) h48M)).trans h5_9
  -- Step 5: Real classical ODE + `spatial_compact_dil_at`
  obtain ⟨hode_u, hode_v⟩ := real_coupled_forced_ode Pr ha hν1 hν2.le hPEc hPFc W hstar
    (forcingVec ha Pr ν aDot μDot lamDot wD rD φ)
    (forcingFu aDot μDot lamDot ν Pr.E wD rD uφ uφ' vφ)
    (forcingFv aDot lamDot ν Pr.E wD rD uφ vφ vφ') hFuc hFvc hF1_ae hF2_ae heq
  have hComp := spatial_compact_dil_at
    (M_W := M_base) (M_E := M_E) (M_Fc := M_base) (M_Fs := 4 * M_base) (M_hd := 3 * M_base)
    Pr ha ha800 hν1 hν2 hDir rfl (fun _ _ => rfl) hPμ hPEc.continuousOn hPFc.continuousOn
    hFuc hFvc hPs100 hμ0.le hμ1 hlam1 hMbase0 hME0 hMbase0
    (mul_nonneg (by norm_num) hMbase0) (mul_nonneg (by norm_num) hMbase0)
    hP_drift hP_xc_half hP_xc_1 hP_xh1 hP_xh32 hP_gap hlogPs_le hCq_strip hCq_cold
    W hstar (hW_norm.trans (by rw [hMbase_eq]; exact mul_le_mul hCW_B hkW_m (pow_nonneg hT0.le k_W) hB0)) hD1_le hD2_le
    hode_u hode_v hW_strip_Icc
    (fun x hx => (hF_cold x hx).1.trans (by rw [hMbase_eq]; exact mul_le_mul hCcold_B hkld41_m (pow_nonneg hT0.le (k_ld + 41)) hB0))
    hF_strip_h
    (fun x hx => by
      have h1 := hhot_W x hx.1
      have hCH_M : C_H * (a + 1) ^ k_H ≤ M_base := by
        rw [hMbase_eq]; exact mul_le_mul hCH_B hkH_m (pow_nonneg hT0.le k_H) hB0
      have hP_negH : Ps ^ (-H) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by linarith only [hH6])
      have hP_neg1 : Ps ^ (-1 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num)
      have h14 : (1 + x) ^ (1 / 4 : ℝ) ≤ 2 := by
        have h2 : (1 + x) ^ (1 / 4 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
          (Real.rpow_le_rpow (by linarith only [hP_xh1, hx.1]) (by linarith only [hx.2]) (by norm_num)).trans
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
        have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
          rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        linarith only [h2, h4]
      have hu' : |(ouRepD ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re| ≤ 2 * M_base := by
        calc _ ≤ C_H * (a + 1) ^ k_H * Ps ^ (-H) * (1 + x) ^ (1 / 4 : ℝ) := h1.2.1
          _ ≤ M_base * 1 * 2 :=
              mul_le_mul (mul_le_mul hCH_M hP_negH (Real.rpow_nonneg hPs0.le _) hMbase0) h14
                (Real.rpow_nonneg (by linarith only [hP_xh1, hx.1]) _) (mul_nonneg hMbase0 zero_le_one)
          _ = 2 * M_base := by ring
      have hv' : |(ouRepD ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re| ≤ M_base := by
        calc _ ≤ C_H * (a + 1) ^ k_H * Ps ^ (-1 : ℝ) := h1.2.2.2.2
          _ ≤ M_base * 1 := mul_le_mul hCH_M hP_neg1 (Real.rpow_nonneg hPs0.le _) hMbase0
          _ = M_base := mul_one _
      linarith only [hu', hv'])
  -- Step 6: Package all bounds into `C_sp * (a + 1) ^ k_sp`
  have hME_le_sp : 10 * M_E ≤ C_sp * (a + 1) ^ k_sp := by
    have hT36 : (a + 1) ^ 3 * (a + 1) ^ k_m ≤ (a + 1) ^ k_sp := by
      rw [← pow_add]; exact pow_le_pow_right₀ hT1 (by omega)
    have hnum : (10 : ℝ) * 10 ^ 8 ≤ 10 ^ 13 := by norm_num
    rw [hCsp_eq]
    calc 10 * M_E = (10 * 10 ^ 8) * B ^ 2 * ((a + 1) ^ 3 * (a + 1) ^ k_m) := by rw [hME_eq, hMbase_eq]; ring
      _ ≤ 10 ^ 13 * B ^ 2 * (a + 1) ^ k_sp :=
          mul_le_mul (mul_le_mul_of_nonneg_right hnum (sq_nonneg B)) hT36
            (mul_nonneg (pow_nonneg hT0.le 3) (pow_nonneg hT0.le k_m)) (mul_nonneg (by norm_num) (sq_nonneg B))
  have hMd_le_sp : 3 * (2000 * (a + 1) ^ 2 * (M_base + M_E + M_base + 4 * M_base + 3 * M_base + 1)) ≤
      C_sp * (a + 1) ^ k_sp := by
    have h1_ME : 1 ≤ M_E := by
      rw [hME_eq, hMbase_eq]
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) hB1) (one_le_pow₀ hT1))
        (one_le_mul_of_one_le_of_one_le hB1 (one_le_pow₀ hT1))
    have hsum : M_base + M_E + M_base + 4 * M_base + 3 * M_base + 1 ≤ 11 * M_E := by
      linarith only [hMbase_le_ME, h1_ME]
    have hT56 : (a + 1) ^ 2 * ((a + 1) ^ 3 * (a + 1) ^ k_m) ≤ (a + 1) ^ k_sp := by
      rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ hT1 (by omega)
    have hnum : (3 : ℝ) * 2000 * 11 * 10 ^ 8 ≤ 10 ^ 13 := by norm_num
    rw [hCsp_eq]
    calc 3 * (2000 * (a + 1) ^ 2 * (M_base + M_E + M_base + 4 * M_base + 3 * M_base + 1))
        ≤ 3 * (2000 * (a + 1) ^ 2 * (11 * M_E)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (mul_nonneg (by norm_num) (pow_nonneg hT0.le 2))) (by norm_num)
      _ = (3 * 2000 * 11 * 10 ^ 8) * B ^ 2 * ((a + 1) ^ 2 * ((a + 1) ^ 3 * (a + 1) ^ k_m)) := by
          rw [hME_eq, hMbase_eq]; ring
      _ ≤ 10 ^ 13 * B ^ 2 * (a + 1) ^ k_sp :=
          mul_le_mul (mul_le_mul_of_nonneg_right hnum (sq_nonneg B)) hT56
            (mul_nonneg (pow_nonneg hT0.le 2) (mul_nonneg (pow_nonneg hT0.le 3) (pow_nonneg hT0.le k_m)))
            (mul_nonneg (by norm_num) (sq_nonneg B))
  refine ⟨?_, ?_, ?_, hhot_W⟩
  · have r1 : √(formNormSq ha (W1 : Lp ℂ 2 (ouMeasure a))) ≤ M_E :=
      (Real.sqrt_le_sqrt hD1_le).trans (by rw [Real.sqrt_sq hME0])
    have r2 : √(formNormSq ha (W2 : Lp ℂ 2 (ouMeasure a))) ≤ M_E :=
      (Real.sqrt_le_sqrt hD2_le).trans (by rw [Real.sqrt_sq hME0])
    have r3 : ‖dilOp ha W1‖ ≤ 3 * M_E := le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by norm_num) hME0) hdil1_sq
    have r4 : ‖dilOp ha W2‖ ≤ 3 * M_E := le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by norm_num) hME0) hdil2_sq
    have r5 : ‖Pr.SE.op (W1 : Lp ℂ 2 (ouMeasure a))‖ ≤ M_E := le_of_pow_le_pow_left₀ two_ne_zero hME0 hSE_le
    linarith only [r1, r2, r3, r4, r5, hME_le_sp, hME0]
  · have hmul_sq : ∀ {y : ℝ}, 0 ≤ y → a ^ 2 * y ≤ (3 * M_E) ^ 2 → a * √y ≤ 3 * M_E := fun {y} hy h => by
      have h1 : (a * √y) ^ 2 = a ^ 2 * y := by rw [mul_pow, Real.sq_sqrt hy]
      exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by norm_num) hME0) (h1 ▸ h)
    have r1 := hmul_sq (integral_nonneg fun _ => sq_nonneg _) hM1_sq
    have r2 := hmul_sq (integral_nonneg fun _ => sq_nonneg _) hM2_sq
    linarith only [r1, r2, hME_le_sp, hME0]
  · intro x hx
    obtain ⟨hd1, hd2⟩ := hComp x hx
    have hMd0 : 0 ≤ 2000 * (a + 1) ^ 2 * (M_base + M_E + M_base + 4 * M_base + 3 * M_base + 1) :=
      mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hT0.le 2)) (by linarith only [hMbase0, hME0])
    exact ⟨hd1.trans (mul_le_mul_of_nonneg_right (by linarith only [hMd_le_sp, hMd0]) hPs0.le),
      hd2.trans (mul_le_mul_of_nonneg_right hMd_le_sp hPs0.le)⟩

set_option maxHeartbeats 800000 in
/-- **Complete Theorem `centralenvv4:spatial` for the constructed family** (`paper.txt` lines
18020–18116): for every fixed `ν ∈ [1/2, 1)`, `N₀ ≥ pocketN0`, `r ∈ (0, 1/4]`, strip width
`K_strip ≥ 0`, eigenvalue-derivative polynomial bound `(C_ld, k_ld)`, and column polynomial
bound `(C_W, k_W)`, there exists a fixed cut `K_H ≥ K_strip` and polynomial constants
`(C_sp, k_sp)` such that for all sufficiently large `β`, EVERY real solution
`W_i ∈ (ouDomain ha)²` of `(λ_i - 𝓛) W_i = F_i = (𝓛̇ - λ̇_i) φ_i` (`i ∈ {s, amp}`) with
`‖W_i‖_{X²} ≤ C_W (a + 1)^{k_W}` and strip values `≤ C_W (a + 1)^{k_W}` on `I_{K_H}` satisfies:
* `√(formNormSq W_{i,1}) + √(formNormSq W_{i,2}) + ‖D W_{i,1}‖ + ‖D W_{i,2}‖ + ‖√E W_{i,1}‖ ≤ C_sp (a + 1)^{k_sp}`
  (`centralenvv4:spatialnorm`),
* `a ‖x W_{i,1}‖ + a ‖x W_{i,2}‖ ≤ C_sp (a + 1)^{k_sp}`,
* `∀ x ∈ [0, 3], |W_{i,1}'(x)| + |W_{i,2}'(x)| ≤ C_sp (a + 1)^{k_sp} P` and
  `|x W_{i,1}'(x)| + |x W_{i,2}'(x)| ≤ C_sp (a + 1)^{k_sp} P` (`centralenvv4:compact`). -/
theorem centralenvv4_spatial_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {ν N₀ r K_strip C_ld C_W : ℝ} {k_ld k_W : ℕ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4) (_hK_strip : 0 ≤ K_strip)
    (hCld0 : 0 ≤ C_ld) (hCW0 : 0 ≤ C_W) :
    ∃ (K_H C_sp : ℝ) (k_sp : ℕ),
      K_strip ≤ K_H ∧ 100 ≤ K_H ∧ 0 ≤ C_sp ∧
      ∃ β₀ : ℝ, ∀ β ≥ β₀,
        ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile)
          (Ps lamS lamA a' z' μ' : ℝ)
          (φS φA : (ouDomain ha).prod (ouDomain ha))
          (ψA : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ),
          let a := (mZero K K' β ν).2.2.2.1
          let aDot := β * a'
          let μDot := β * μ'
          let wD := wDot K K' ν β
          let rD := rDot K K' ν β
          let x_h := xof Ps innerC0 (K_H * Real.log Ps)
          Pr.E = profE K K' β ν (mZero K K' β ν) ∧
          Pr.μ = mMu K ν a (mZero K K' β ν).2.2.1 ∧
          (∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
            asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
          Continuous Pr.E ∧ Continuous Pr.F ∧ 800 ≤ a ∧ 100 ≤ Ps ∧
          HasDerivAt (fun b => (mZero K K' b ν).2.2.2.1) a' β ∧
          HasDerivAt (fun b => (mZero K K' b ν).2.2.1) z' β ∧
          HasDerivAt (fun b => mMu K ν (mZero K K' b ν).2.2.2.1 (mZero K K' b ν).2.2.1) μ' β ∧
          lamS < 0 ∧ |lamS| ≤ 1 ∧
          coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
            (Pr.Rm (ν := ν) (by linarith)) φS = (lamS : ℂ) •
            (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ∧
          ‖(φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ = 1 ∧
          star (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = φS ∧
          |lamA| ≤ 1 ∧
          coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
            (Pr.Rm (ν := ν) (by linarith)) φA = (lamA : ℂ) •
            (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ∧
          ouRep ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 0 = 1 ∧
          star (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = φA ∧
          ψA (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = 1 ∧
          1 ≤ x_h ∧ x_h ≤ 3 / 2 ∧
          -- Weak differentiated column `W_s`:
          (∀ (lamDotS : ℝ) (W : (ouDomain ha).prod (ouDomain ha)),
            |lamDotS| ≤ C_ld * (a + 1) ^ k_ld / Ps →
            star (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = W →
            (lamS : ℂ) • (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) -
              coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
                (Pr.Rm (ν := ν) (by linarith)) W =
              forcingVec ha Pr ν aDot μDot lamDotS wD rD φS →
            ‖(W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ C_W * (a + 1) ^ k_W →
            (∀ η : ℝ, |η| ≤ K_H * Real.log Ps →
              ‖ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 η)‖ +
              ‖ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof Ps innerC0 η)‖ ≤
                C_W * (a + 1) ^ k_W) →
            let W1 : ouDomain ha := ⟨(W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1, (Submodule.mem_prod.mp W.2).1⟩
            let W2 : ouDomain ha := ⟨(W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2, (Submodule.mem_prod.mp W.2).2⟩
            √(formNormSq ha (W1 : Lp ℂ 2 (ouMeasure a))) +
              √(formNormSq ha (W2 : Lp ℂ 2 (ouMeasure a))) +
              ‖dilOp ha W1‖ + ‖dilOp ha W2‖ + ‖Pr.SE.op (W1 : Lp ℂ 2 (ouMeasure a))‖ ≤
                C_sp * (a + 1) ^ k_sp ∧
            a * √(∫ x : ℝ, ‖(x : ℂ) * ouRep ha (W1 : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2 ∂(ouMeasure a)) +
              a * √(∫ x : ℝ, ‖(x : ℂ) * ouRep ha (W2 : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2 ∂(ouMeasure a)) ≤
                C_sp * (a + 1) ^ k_sp ∧
            (∀ x ∈ Icc (0 : ℝ) 3,
              |(ouRepD ha (W1 : Lp ℂ 2 (ouMeasure a)) x).re| +
                |(ouRepD ha (W2 : Lp ℂ 2 (ouMeasure a)) x).re| ≤ C_sp * (a + 1) ^ k_sp * Ps ∧
              |x * (ouRepD ha (W1 : Lp ℂ 2 (ouMeasure a)) x).re| +
                |x * (ouRepD ha (W2 : Lp ℂ 2 (ouMeasure a)) x).re| ≤ C_sp * (a + 1) ^ k_sp * Ps)) ∧
          -- Amplitude differentiated column `W_amp`:
          (∀ (lamDotA : ℝ) (W : (ouDomain ha).prod (ouDomain ha)),
            |lamDotA| ≤ C_ld * (a + 1) ^ k_ld / Ps →
            star (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = W →
            (lamA : ℂ) • (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) -
              coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
                (Pr.Rm (ν := ν) (by linarith)) W =
              forcingVec ha Pr ν aDot μDot lamDotA wD rD φA →
            ‖(W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ C_W * (a + 1) ^ k_W →
            (∀ η : ℝ, |η| ≤ K_H * Real.log Ps →
              ‖ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 η)‖ +
              ‖ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof Ps innerC0 η)‖ ≤
                C_W * (a + 1) ^ k_W) →
            let W1 : ouDomain ha := ⟨(W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1, (Submodule.mem_prod.mp W.2).1⟩
            let W2 : ouDomain ha := ⟨(W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2, (Submodule.mem_prod.mp W.2).2⟩
            √(formNormSq ha (W1 : Lp ℂ 2 (ouMeasure a))) +
              √(formNormSq ha (W2 : Lp ℂ 2 (ouMeasure a))) +
              ‖dilOp ha W1‖ + ‖dilOp ha W2‖ + ‖Pr.SE.op (W1 : Lp ℂ 2 (ouMeasure a))‖ ≤
                C_sp * (a + 1) ^ k_sp ∧
            a * √(∫ x : ℝ, ‖(x : ℂ) * ouRep ha (W1 : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2 ∂(ouMeasure a)) +
              a * √(∫ x : ℝ, ‖(x : ℂ) * ouRep ha (W2 : Lp ℂ 2 (ouMeasure a)) x‖ ^ 2 ∂(ouMeasure a)) ≤
                C_sp * (a + 1) ^ k_sp ∧
            (∀ x ∈ Icc (0 : ℝ) 3,
              |(ouRepD ha (W1 : Lp ℂ 2 (ouMeasure a)) x).re| +
                |(ouRepD ha (W2 : Lp ℂ 2 (ouMeasure a)) x).re| ≤ C_sp * (a + 1) ^ k_sp * Ps ∧
              |x * (ouRepD ha (W1 : Lp ℂ 2 (ouMeasure a)) x).re| +
                |x * (ouRepD ha (W2 : Lp ℂ 2 (ouMeasure a)) x).re| ≤ C_sp * (a + 1) ^ k_sp * Ps)) := by
  have hν0 : 0 < ν := by linarith only [hν1]
  have h1mν : 0 < 1 - ν := by linarith only [hν2]
  let H : ℝ := 6
  let H₂ : ℝ := max (H + 5) 9
  let H₁ : ℝ := H₂ + 3
  have hH1_pos : 0 < H₁ := by simp only [H₁, H₂, H]; norm_num
  obtain ⟨K_s, _, C_F, C_hot, C_cold, C_str, C_h, N_mode, N_D, _, KN, Cq,
      _, hKs100, _, _, hCF0, hChot0, hCcold0, hCstr0, hCh0, hNmode0, hND0, _, hKN0, hCq0,
      β_for, hfor⟩ :=
    centralenvv4_forcing_family hF hν1 hν2 hN₀ hr0 hr le_rfl hH1_pos hCld0
  obtain ⟨β_vel, hvel⟩ := fixedCut_sharp hF
  let K_H : ℝ := max (max K_strip (K_s + 200 * (H₂ + 7))) (50 * (H₂ + 11))
  have hKH_strip : K_strip ≤ K_H := le_trans (le_max_left _ _) (le_max_left _ _)
  have hKH_s : K_s + 200 * (H₂ + 7) ≤ K_H := le_trans (le_max_right _ _) (le_max_left _ _)
  have hKH_50 : 50 * (H₂ + 11) ≤ K_H := le_max_right _ _
  have hKH100 : 100 ≤ K_H := le_trans (by have : (9 : ℝ) ≤ H₂ := le_max_right _ _; linarith only [hKs100, this]) hKH_s
  let C_lam : ℝ := max (2 / (1 - ν)) (12 * N₀)
  have hClam0 : 0 ≤ C_lam := le_trans (div_nonneg (by norm_num) h1mν.le) (le_max_left _ _)
  let k_F : ℕ := max k_ld 27 + 2
  let k_hot : ℕ := max k_ld 4 + 22
  let k_H : ℕ := 2 * max (max k_W k_F) k_hot + 8
  let C_H : ℝ := 10 ^ 19 * (C_W + C_F + C_hot + 1) ^ 2 * (C_lam + 1)
  let M_φ : ℝ := max KN 1
  let M_dil : ℝ := 2 * N_D + 2 * C_h + 1
  let k_m : ℕ := max (max k_W k_H) (max (k_ld + 2 + 24 + 41) 24)
  let B : ℝ := C_W + C_H + C_cold + C_str + C_hot + C_h + N_mode + M_φ + M_dil + C_ld + K_H + 1
  let C_sp : ℝ := 10 ^ 13 * B ^ 2
  let k_sp : ℕ := k_m + 6
  have hCsp0 : 0 ≤ C_sp := mul_nonneg (by norm_num) (sq_nonneg B)
  obtain ⟨A_all, _, hA_all⟩ := spatial_scale_thresholds
    (K_s := K_s) (K_h := K_H) (Cq := Cq)
    (C_aux := 40 * (10 ^ 18 * (C_W + C_F + C_hot + 1) ^ 2))
    (k_aux := 2 * max (max k_W k_F) k_hot + 4) (H := H)
    hKs100 hKH100 hCq0 (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (sq_nonneg _)))
  let β_0 : ℝ := max (max β_for β_vel) (Real.exp A_all + 2)
  refine ⟨K_H, C_sp, k_sp, hKH_strip, hKH100, hCsp0, β_0, fun β hβ => ?_⟩
  have hβ_for : β_for ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβ_vel : β_vel ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβ_exp : Real.exp A_all + 2 ≤ β := le_trans (le_max_right _ _) hβ
  obtain ⟨ha, Pr, _R, Ps, lamS, lamA, a', z', μ', φS, φA, ψA,
      hPE, hPμ, hPF, hPEc, hPFc, ha800, hPs100, hDir,
      ha_d, hz_d, hμ_d, haDot_bd, hμDot_bd,
      hlamS_neg, hlamS_le1, hlamS_asymp, hφS_eig, hφS_norm, hφS_star,
      _hlamA_μ, hlamA_le1, hlamA_rad, hrad_le, hφA_eig, hφA0, hφA_hi, hφA_star, hψA_1, _hψA_norm,
      _hφS_m, _hφA_m, _hS_h4, _hA_h4, hS_dil, hA_dil, hforS, hforA⟩ := hfor β hβ_for
  obtain ⟨_, _, _, _, _, _, hμ_pos, hlogβ_le_a, _, _, _⟩ := hvel β hβ_vel ν ⟨hν1, hν2.le⟩
  have hPs0 : 0 < Ps := by linarith only [hPs100]
  have ha_ge_all : A_all ≤ (mZero K K' β ν).2.2.2.1 := by
    have h1 : A_all ≤ Real.log β := by
      rw [Real.le_log_iff_exp_le (by linarith only [Real.exp_pos A_all, hβ_exp])]; linarith only [hβ_exp]
    exact h1.trans hlogβ_le_a
  obtain ⟨hP_drift, hP_aT, hP_xc_half, hP_xc_1, hP_s1, hP_xh1, hP_xh32, hP_gap, hP_exp3, hP_aux,
      hCq_strip, hCq_cold⟩ := hA_all _ ha_ge_all Ps hDir.hPa.1 hDir.hPa.2
  have hlogPs_le : Real.log Ps ≤ (mZero K K' β ν).2.2.2.1 + 1 :=
    ((Real.log_le_iff_le_exp hPs0).mpr hDir.hPa.2).trans (by linarith only)
  have hE_pos : ∀ x ≥ 0, 0 < Pr.E x := fun x hx => by
    rw [hPE]; unfold profE; rw [max_eq_left hx]; exact Real.exp_pos _
  have hμ0 : 0 < Pr.μ := by rw [hPμ]; exact hμ_pos
  have hμ1 : Pr.μ ≤ 1 := by
    have h1 := hDir.hμ.2
    have hνi : 1 ≤ 1 / ν := by rw [le_div_iff₀ hν0]; linarith only [hν2]
    have hP_le : Ps ^ (-(1 / ν)) ≤ Ps ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hPs100]) (by linarith only [hνi])
    rw [Real.rpow_neg_one] at hP_le
    have h3 : 10 ^ 5 * (mZero K K' β ν).2.2.2.1 ^ 6 ≤ Ps := by
      have ha8 : 800 ≤ (mZero K K' β ν).2.2.2.1 := ha800
      have h14 := Real.pow_div_factorial_le_exp ((mZero K K' β ν).2.2.2.1 / 3) (by linarith only [ha8]) 14
      have hf14 : (Nat.factorial 14 : ℝ) = 87178291200 := by norm_num [Nat.factorial]
      rw [hf14] at h14
      have ha6 : (266 : ℝ) ^ 8 * ((mZero K K' β ν).2.2.2.1 / 3) ^ 6 ≤ ((mZero K K' β ν).2.2.2.1 / 3) ^ 14 := by
        have h8 := pow_le_pow_left₀ (by norm_num) (show (266 : ℝ) ≤ (mZero K K' β ν).2.2.2.1 / 3 by linarith only [ha8]) 8
        have he : ((mZero K K' β ν).2.2.2.1 / 3) ^ 14 =
            ((mZero K K' β ν).2.2.2.1 / 3) ^ 8 * ((mZero K K' β ν).2.2.2.1 / 3) ^ 6 := by ring
        rw [he]; exact mul_le_mul_of_nonneg_right h8 (pow_nonneg (by linarith only [ha8]) 6)
      have hnum : 10 ^ 5 * (mZero K K' β ν).2.2.2.1 ^ 6 ≤
          (266 : ℝ) ^ 8 * ((mZero K K' β ν).2.2.2.1 / 3) ^ 6 / 87178291200 := by
        have : (266 : ℝ) ^ 8 / (3 ^ 6 * 87178291200) ≥ 10 ^ 5 := by norm_num
        have he : (266 : ℝ) ^ 8 * ((mZero K K' β ν).2.2.2.1 / 3) ^ 6 / 87178291200 =
            ((266 : ℝ) ^ 8 / (3 ^ 6 * 87178291200)) * (mZero K K' β ν).2.2.2.1 ^ 6 := by ring
        rw [he]; exact mul_le_mul_of_nonneg_right this (pow_nonneg ha.le 6)
      have hdiv := div_le_div_of_nonneg_right ha6 (by norm_num : (0 : ℝ) ≤ 87178291200)
      exact (show 10 ^ 5 * (mZero K K' β ν).2.2.2.1 ^ 6 ≤ Real.exp ((mZero K K' β ν).2.2.2.1 / 3) by
        linarith only [hnum, hdiv, h14]).trans hDir.hPa.1
    calc Pr.μ ≤ 10 ^ 5 * (mZero K K' β ν).2.2.2.1 ^ 6 * Ps ^ (-(1 / ν)) := h1
      _ ≤ 10 ^ 5 * (mZero K K' β ν).2.2.2.1 ^ 6 * Ps⁻¹ :=
          mul_le_mul_of_nonneg_left hP_le (mul_nonneg (by norm_num) (pow_nonneg ha.le 6))
      _ ≤ Ps * Ps⁻¹ := mul_le_mul_of_nonneg_right h3 (inv_nonneg.mpr hPs0.le)
      _ = 1 := mul_inv_cancel₀ hPs0.ne'
  have hlamS_P : |lamS| ≤ C_lam * ((mZero K K' β ν).2.2.2.1 + 1) ^ 4 / Ps := by
    have h1 := (abs_le.mp hlamS_asymp).1
    have h2 : |lamS| * ((1 - ν) * Ps / (mZero K K' β ν).2.2.2.1 ^ 4) ≤ 3 / 2 := by
      rw [abs_of_neg hlamS_neg]; linarith only [h1]
    have h3 : |lamS| ≤ 2 / (1 - ν) * (mZero K K' β ν).2.2.2.1 ^ 4 / Ps := by
      have hpos : 0 < (1 - ν) * Ps / (mZero K K' β ν).2.2.2.1 ^ 4 :=
        div_pos (mul_pos h1mν hPs0) (pow_pos ha 4)
      have h4 := (le_div_iff₀ hpos).mpr h2
      have h5 : (3 / 2) / ((1 - ν) * Ps / (mZero K K' β ν).2.2.2.1 ^ 4) =
          (3 / 2) / (1 - ν) * (mZero K K' β ν).2.2.2.1 ^ 4 / Ps := by
        field_simp [h1mν.ne', hPs0.ne', ha.ne']
      rw [h5] at h4
      exact h4.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by norm_num) h1mν.le) (pow_nonneg ha.le 4)) hPs0.le)
    exact h3.trans (div_le_div_of_nonneg_right
      (mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ ha.le (by linarith only) 4) (pow_nonneg ha.le 4) hClam0) hPs0.le)
  have hlamA_P : |lamA| ≤ C_lam * ((mZero K K' β ν).2.2.2.1 + 1) ^ 4 / Ps := by
    have h1 : |lamA| ≤ 12 * N₀ * (mZero K K' β ν).2.2.2.1 ^ 2 / Ps := hlamA_rad.le.trans hrad_le
    have ha24 : (mZero K K' β ν).2.2.2.1 ^ 2 ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ 4 :=
      (pow_le_pow_left₀ ha.le (by linarith only) 2).trans (pow_le_pow_right₀ (by linarith only [ha800]) (by norm_num))
    exact h1.trans (div_le_div_of_nonneg_right (mul_le_mul (le_max_right _ _) ha24 (sq_nonneg _) hClam0) hPs0.le)
  have hMφ0 : 0 ≤ M_φ := le_trans zero_le_one (le_max_right _ _)
  have hMdil0 : 0 ≤ M_dil := by simp only [M_dil]; linarith only [hND0, hCh0]
  have hφS_n : ‖(φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ≤ M_φ * ((mZero K K' β ν).2.2.2.1 + 1) ^ 2 := by
    rw [hφS_norm]; exact one_le_mul_of_one_le_of_one_le (le_max_right _ _) (one_le_pow₀ (by linarith only [ha800]))
  have hφA_n : ‖(φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ≤ M_φ * ((mZero K K' β ν).2.2.2.1 + 1) ^ 2 :=
    hφA_hi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  refine ⟨ha, Pr, Ps, lamS, lamA, a', z', μ', φS, φA, ψA,
    hPE, hPμ, hPF, hPEc, hPFc, ha800, hPs100, ha_d, hz_d, hμ_d,
    hlamS_neg, hlamS_le1, hφS_eig, hφS_norm, hφS_star,
    hlamA_le1, hφA_eig, hφA0, hφA_star, hψA_1, hP_xh1, hP_xh32, ?_, ?_⟩
  · intro lamDotS W hlamDotS hstar heq hW_norm hW_strip
    obtain ⟨hFuc, hFvc, hF1_ae, hF2_ae, _, hF_norm, hF_hot, hF_cold, hF_strip, hJ_strip⟩ := hforS lamDotS hlamDotS
    have hpack := spatial_column_pack (k_W := k_W) (k_F := k_F) (k_hot := k_hot) (k_ld := k_ld)
      (k_φ := 2) (k_dil := 24) (k_H := k_H) (k_m := k_m) (k_sp := k_sp)
      (C_H := C_H) (B := B) (C_sp := C_sp) (H := H)
      Pr rfl rfl rfl rfl rfl rfl ha ha800 hν1 hν2 hDir rfl hPEc hPFc hE_pos hPs100 hμ0 hμ1 hlamS_le1 hlamS_P
      haDot_bd hμDot_bd le_rfl hCW0 hCF0 hChot0 hCcold0 hCstr0 hCh0 hNmode0 hClam0 hCld0 hMφ0 hMdil0
      hKs100 hKH_s hKH_50 hP_drift hP_aT hP_xc_half hP_xc_1 hP_s1 hP_xh1 hP_xh32 hP_gap hP_exp3
      hP_aux hlogPs_le hCq_strip hCq_cold φS hφS_star hφS_n hS_dil lamDotS hlamDotS W hstar heq
      hW_norm hW_strip ⟨hFuc, hFvc, hF1_ae, hF2_ae, hF_norm, hF_hot, hF_cold, hF_strip, hJ_strip⟩
    exact ⟨hpack.1, hpack.2.1, hpack.2.2.1⟩
  · intro lamDotA W hlamDotA hstar heq hW_norm hW_strip
    obtain ⟨hFuc, hFvc, hF1_ae, hF2_ae, _, hF_norm, hF_hot, hF_cold, hF_strip, hJ_strip⟩ := hforA lamDotA hlamDotA
    have hpack := spatial_column_pack (k_W := k_W) (k_F := k_F) (k_hot := k_hot) (k_ld := k_ld)
      (k_φ := 2) (k_dil := 24) (k_H := k_H) (k_m := k_m) (k_sp := k_sp)
      (C_H := C_H) (B := B) (C_sp := C_sp) (H := H)
      Pr rfl rfl rfl rfl rfl rfl ha ha800 hν1 hν2 hDir rfl hPEc hPFc hE_pos hPs100 hμ0 hμ1 hlamA_le1 hlamA_P
      haDot_bd hμDot_bd le_rfl hCW0 hCF0 hChot0 hCcold0 hCstr0 hCh0 hNmode0 hClam0 hCld0 hMφ0 hMdil0
      hKs100 hKH_s hKH_50 hP_drift hP_aT hP_xc_half hP_xc_1 hP_s1 hP_xh1 hP_xh32 hP_gap hP_exp3
      hP_aux hlogPs_le hCq_strip hCq_cold φA hφA_star hφA_n hA_dil lamDotA hlamDotA W hstar heq
      hW_norm hW_strip ⟨hFuc, hFvc, hF1_ae, hF2_ae, hF_norm, hF_hot, hF_cold, hF_strip, hJ_strip⟩
    exact ⟨hpack.1, hpack.2.1, hpack.2.2.1⟩

end SpatialEngine

end ThermoBlowup.CentralSp

