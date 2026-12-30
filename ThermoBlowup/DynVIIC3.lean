/-
Copyright (c) 2026. All rights reserved.

# Track EVIIC (File 3): Proofs of `rc9:amp` (#65), `rc9:Qfree` (#61), and `rc9:frames` (#62)

* `rc9_amp_of` (`#65`): proves `rc9_amp_statement'` from `rc9_layer_proved'` (`DynVIIC2`),
  `filteredprepv6_pinned_statement'`, `filteredprepv6_columns_statement'`, `ColdDepthFacts`,
  `AmpRemainder`, `EdgeLayer`, and uncounted Parts III–IV/VI facts `Need.AmpColumnInputs`.
* `rc9_Qfree_of` (`#61`): proves `rc9_Qfree_statement'` using `RC9Frames.eps_weight_limit`,
  `RC9Frames.flux_vanishes`, `RC9Frames.flux_formula`, `UC8Pinned.pinned_hot_system`,
  `UC8Pinned.linear_gaussian_tail`, `EnergyDbound.dilation_bound_scalar`, and uncounted
  operator/barrier facts `Need.QfreeInputs`.
* `rc9_frames_of` (`#62`): proves `rc9_frames_statement'` chaining `rc9_layer_proved'`,
  `rc9_Qfree_of`, `uc8_pinned_statement'`, `RC9Frames.edge_flux_bound`,
  `RC9Frames.layer_ratio_chain`, `UC8Pinned.linear_gaussian_tail`, and `Need.FrameAuxInputs`.
-/
import ThermoBlowup.DynVIIC2
import ThermoBlowup.AmpRemainder
import ThermoBlowup.RC9Frames

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup.Dyn.VIIC

/-! ### Shared helpers -/

/-- Build a valid `CutsData` with analysis cut `K = Kcut` for any `Kcut ≥ 1200`, allowing
`rc9_layer_proved'` to be applied at arbitrary cuts `Kcut ≥ 1200`. -/
noncomputable def cutsDataWithK (Kcut : ℝ) (hK : 1200 ≤ Kcut) : CutsData where
  H := 6
  Jsp := 4
  H0 := 8
  Xc := 7
  Jf := 6
  Kf := 1
  kL := 5
  kR := 6
  K0 := 5
  K1 := 6
  Kh := 5
  Kg := 6
  Kc := 1
  Kin := 146
  M := 149
  Kout := 8 * (146 + |innerC0| + 1)
  K := Kcut
  R := 1
  Kminus := 1
  Kplus := 1
  hH := le_rfl
  hJsp := le_rfl
  hH0 := le_rfl
  hXc_pos := by norm_num
  hXc_sq := by norm_num
  hJf := le_rfl
  hKf := by norm_num
  hkL := by norm_num
  hkLR := by norm_num
  hK0 := by norm_num
  hK01 := by norm_num
  hKh := by norm_num
  hKhg := by norm_num
  hKc := by norm_num
  hKin_gt_K1 := by norm_num
  hKin_gt_Kg := by norm_num
  hKin_gt_kR := by norm_num
  hKin_gt_prof := by norm_num
  hM_pos := by norm_num
  hM_gt_Kin := by norm_num
  hM_gt_Kc := by norm_num
  hKout_eq := rfl
  hK_ge_out := by
    have h1 : |innerC0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [innerC0_bounds.1], by linarith [innerC0_bounds.2]⟩
    linarith
  hK_ge_M := by
    have h1 : |innerC0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [innerC0_bounds.1], by linarith [innerC0_bounds.2]⟩
    linarith
  hK_ge_Kf := by linarith
  hR_pos := by norm_num
  hKminus_pos := by norm_num
  hKmp := le_rfl

lemma cutsDataWithK_K (Kcut : ℝ) (hK : 1200 ≤ Kcut) : (cutsDataWithK Kcut hK).K = Kcut := rfl

lemma cutPoint_neg_eq_coldZeta' (K ν β : ℝ) :
    cutPoint (-K) (refP ν β) = coldZeta K (refA ν β) := by
  unfold cutPoint coldZeta refP; ring

private lemma profW_image_Ici_eq_range' (ν β : ℝ) :
    profW ν β '' Ici (0 : ℝ) = Set.range (refW canonK canonK' ν β) := by
  ext r; constructor
  · rintro ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩; refine ⟨|x|, abs_nonneg x, ?_⟩; unfold profW; rw [refW_eq_abs, abs_abs]

lemma refDepth_eq_refWmax_sub' (ν β x : ℝ) :
    refDepth ν β x = refWmax canonK canonK' ν β - refW canonK canonK' ν β x := by
  unfold refDepth refWmax; rw [profW_image_Ici_eq_range']; rfl

/-- Build a valid `CutsData` with arbitrary analysis cut `K` and strip width `M ≥ 149`
whenever `K ≥ max 1200 (4 * (M + 1) + 3 * |innerC0| + 1)`. Since `ProfileHypH1_H9` depends
only on `C.K`, this allows invoking `rc9_Qfree_statement'` at any `C` whose `C.K` is large enough
without constraining `C.M`. -/
noncomputable def cutsDataWithKM (K M : ℝ) (hM : 149 ≤ M)
    (hK : max 1200 (4 * (M + 1) + 3 * |innerC0| + 1) ≤ K) : CutsData where
  H := 6
  Jsp := 4
  H0 := 8
  Xc := 7
  Jf := 6
  Kf := 1
  kL := 5
  kR := 6
  K0 := 5
  K1 := 6
  Kh := 5
  Kg := 6
  Kc := 1
  Kin := 146
  M := M
  Kout := 8 * (146 + |innerC0| + 1)
  K := K
  R := 1
  Kminus := 1
  Kplus := 1
  hH := le_rfl
  hJsp := le_rfl
  hH0 := le_rfl
  hXc_pos := by norm_num
  hXc_sq := by norm_num
  hJf := le_rfl
  hKf := by norm_num
  hkL := by norm_num
  hkLR := by norm_num
  hK0 := by norm_num
  hK01 := by norm_num
  hKh := by norm_num
  hKhg := by norm_num
  hKc := by norm_num
  hKin_gt_K1 := by norm_num
  hKin_gt_Kg := by norm_num
  hKin_gt_kR := by norm_num
  hKin_gt_prof := by norm_num
  hM_pos := by linarith
  hM_gt_Kin := by linarith
  hM_gt_Kc := by linarith
  hKout_eq := rfl
  hK_ge_out := by
    have h1 : |innerC0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [innerC0_bounds.1], by linarith [innerC0_bounds.2]⟩
    have hK1200 : 1200 ≤ K := (le_max_left _ _).trans hK
    linarith
  hK_ge_M := (le_max_right _ _).trans hK
  hK_ge_Kf := by
    have hK1200 : 1200 ≤ K := (le_max_left _ _).trans hK
    linarith
  hR_pos := by norm_num
  hKminus_pos := by norm_num
  hKmp := le_rfl

lemma cutsDataWithKM_K (K M : ℝ) (hM : 149 ≤ M)
    (hK : max 1200 (4 * (M + 1) + 3 * |innerC0| + 1) ≤ K) :
    (cutsDataWithKM K M hM hK).K = K := rfl

lemma cutsDataWithKM_M (K M : ℝ) (hM : 149 ≤ M)
    (hK : max 1200 (4 * (M + 1) + 3 * |innerC0| + 1) ≤ K) :
    (cutsDataWithKM K M hM hK).M = M := rfl

lemma profileHypH1_H9_of_K_eq {ν β : ℝ} {C₁ C₂ : CutsData} {Np : PosPoly} {ch Cf cf ηh : ℝ}
    (hK : C₁.K = C₂.K) (h : ProfileHypH1_H9 ν β C₁ Np ch Cf cf ηh) :
    ProfileHypH1_H9 ν β C₂ Np ch Cf cf ηh := by
  unfold ProfileHypH1_H9 at h ⊢
  simpa only [hK] using h

lemma gw_eq_gmL_one (a x : ℝ) : gw a x = gmL a 1 x := by
  unfold gw gmL; congr 1; ring

lemma gwNu_eq_gmL' (a ν x : ℝ) : gwNu a ν x = gmL a ν⁻¹ x := by
  unfold gwNu gmL; congr 1; rw [div_eq_mul_inv]; ring

lemma gw_le_one_of_nonneg {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : gw a x ≤ 1 := by
  rw [gw_eq_gmL_one]; exact gmL_le_one ha zero_le_one x

lemma gwNu_le_one_of_nonneg {a ν : ℝ} (ha : 0 ≤ a) (hν : 0 < ν) (x : ℝ) : gwNu a ν x ≤ 1 := by
  rw [gwNu_eq_gmL']; exact gmL_le_one ha (inv_pos.mpr hν).le x

lemma gwNu_pos' (a ν x : ℝ) : 0 < gwNu a ν x := Real.exp_pos _

lemma gwNu_anti {a ν : ℝ} (ha : 0 ≤ a) (hν : 0 < ν) : AntitoneOn (gwNu a ν) (Ici 0) := by
  intro x hx y hy hxy
  unfold gwNu
  apply Real.exp_le_exp.mpr
  have hsq : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx hxy 2
  have h1 : a / ν * x ^ 2 ≤ a / ν * y ^ 2 := mul_le_mul_of_nonneg_left hsq (div_nonneg ha hν.le)
  linarith

lemma gw_anti {a : ℝ} (ha : 0 ≤ a) : AntitoneOn (gw a) (Ici 0) := by
  intro x hx y hy hxy
  unfold gw
  apply Real.exp_le_exp.mpr
  have hsq : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx hxy 2
  have h1 : a * x ^ 2 ≤ a * y ^ 2 := mul_le_mul_of_nonneg_left hsq ha
  linarith

lemma abs_dilOp_eq {g : ℝ → ℝ} (x : ℝ) : |dilOp g x| = |x * deriv g x| := by
  unfold dilOp; exact abs_neg _

lemma etaCoord_cutPoint {k P : ℝ} (hP : 0 < P) :
    etaCoord P (cutPoint k P) = k * Real.log P := by
  unfold etaCoord cutPoint
  field_simp; ring

/-- For any `PosPoly`, `p.eval a ≤ p.eval 1 * a ^ p.deg` for `a ≥ 1`. -/
lemma posPoly_eval_le_pow (p : PosPoly) {a : ℝ} (ha : 1 ≤ a) :
    p.eval a ≤ p.eval 1 * a ^ p.deg := by
  unfold PosPoly.eval
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  have hkd : k ≤ p.deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hp : a ^ k ≤ a ^ p.deg := pow_le_pow_right₀ ha hkd
  have h1 : (1 : ℝ) ^ k = 1 := one_pow k
  rw [h1, mul_one]
  exact mul_le_mul_of_nonneg_left hp (p.nonneg k)

/-- For any `PosPoly`, `4 * log (p.eval a) ≤ a / 4` for all sufficiently large `a`. -/
lemma exists_four_log_posPoly_le (p : PosPoly) :
    ∃ A0 : ℝ, 1 ≤ A0 ∧ ∀ a ≥ A0, 4 * Real.log (p.eval a) ≤ a / 4 := by
  set R : ℝ := 32 * ((p.deg : ℝ) + 1)
  have hR_pos : 0 < R := by positivity
  have hp1_pos : 0 < p.eval 1 := p.eval_pos zero_le_one
  set A0 : ℝ := max 1 (8 * (4 * (|Real.log (p.eval 1)| + (p.deg : ℝ) * |Real.log R|) + 1))
  refine ⟨A0, le_max_left _ _, fun a ha => ?_⟩
  have ha1 : 1 ≤ a := (le_max_left _ _).trans ha
  have ha0 : 0 < a := by linarith
  have hlog_eval : Real.log (p.eval a) ≤ Real.log (p.eval 1) + (p.deg : ℝ) * Real.log a := by
    have h1 := Real.log_le_log (p.eval_pos ha0.le) (posPoly_eval_le_pow p ha1)
    rw [Real.log_mul hp1_pos.ne' (pow_pos ha0 p.deg).ne', Real.log_pow] at h1
    exact h1
  have hlog_a : Real.log a ≤ a / R + Real.log R := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos ha0 hR_pos)
    rw [Real.log_div ha0.ne' hR_pos.ne'] at h1
    linarith
  have hdeg_nn : (0 : ℝ) ≤ p.deg := Nat.cast_nonneg p.deg
  have h4deg : 4 * (p.deg : ℝ) * (a / R) ≤ a / 8 := by
    have h1 : 4 * (p.deg : ℝ) * (a / R) = (4 * (p.deg : ℝ) / R) * a := by ring
    rw [h1]
    have h2 : 4 * (p.deg : ℝ) / R ≤ 1 / 8 := by
      rw [div_le_iff₀ hR_pos]; simp only [R]; linarith
    have h3 := mul_le_mul_of_nonneg_right h2 ha0.le
    linarith
  have hrem : 4 * (Real.log (p.eval 1) + (p.deg : ℝ) * Real.log R) ≤ a / 8 := by
    have hA : 8 * (4 * (|Real.log (p.eval 1)| + (p.deg : ℝ) * |Real.log R|) + 1) ≤ a :=
      (le_max_right _ _).trans ha
    have h1 : Real.log (p.eval 1) ≤ |Real.log (p.eval 1)| := le_abs_self _
    have h2 : (p.deg : ℝ) * Real.log R ≤ (p.deg : ℝ) * |Real.log R| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hdeg_nn
    linarith
  have hmul := mul_le_mul_of_nonneg_left hlog_a hdeg_nn
  linarith

lemma mem_Icc_half_three_of_eta {K P x : ℝ} (hP : 1 < P) (_hK : 0 ≤ K)
    (hKP : 4 * (K * Real.log P + |innerC0|) ≤ P) (hη : |etaCoord P x| ≤ K * Real.log P) :
    1 / 2 ≤ x ∧ x ≤ 3 := by
  have hP0 : 0 < P := by linarith
  have h1 := abs_le.mp hη
  unfold etaCoord at h1
  have hlo : -(K * Real.log P + |innerC0|) ≤ P * (x - 1) := by
    linarith [le_abs_self innerC0, neg_le_abs innerC0]
  have hhi : P * (x - 1) ≤ K * Real.log P + |innerC0| := by
    linarith [le_abs_self innerC0, neg_le_abs innerC0]
  have hxm1_lo : -(1 / 2 : ℝ) ≤ x - 1 := by
    have : -(P / 2) ≤ P * (x - 1) := by linarith
    nlinarith
  have hxm1_hi : x - 1 ≤ 2 := by
    have : P * (x - 1) ≤ 2 * P := by linarith
    nlinarith
  constructor <;> linarith

private lemma sqrt_le_one_add' {a : ℝ} (ha : 0 ≤ a) : √a ≤ 1 + a := by
  have h1 : √a ≤ √((1 + a) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  rwa [Real.sqrt_sq (by linarith)] at h1

private lemma cutsData_seven_le_K' (C : CutsData) : 7 ≤ C.K := by
  have h1 : 146 ≤ C.Kin := by linarith [C.hH, C.hKin_gt_prof]
  have h2 : 1176 ≤ C.Kout := by linarith [C.hKout_eq, abs_nonneg innerC0]
  linarith [C.hK_ge_out]

/-! ### 1. Proposition `rc9:amp` (#65, paper line 29475) -/

namespace Need

/-- Uncounted Parts III–IV/VI column estimates `(A1)–(A3)` and near-origin integrated ODE for the
amplitude remainder `χ_amp` cited in the proof of Proposition `rc9:amp` (paper lines 29463–29495:
`centralpinv4:bound` on `|η| ≤ Z`, `filteredprepv6:coldpinned`, `filteredprepv6:pinned` proof,
and equations `(rc9:chiu)–(rc9:chiv)` integrated from `0`). -/
def AmpColumnInputs {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (C : CutsData) : Prop :=
  ∃ (Namp : PosPoly) (βamp : ℝ), βmin ≤ βamp ∧
    ∀ β (hβ : βmin ≤ β), βamp ≤ β →
      let a := refA ν β
      let P := refP ν β
      let μ := refMu ν β
      let S := PF.five β hβ
      let Z := C.K * Real.log P
      let xc := cutPoint (-C.K) P
      let xZ := cutPoint C.K P
      -- Smoothness / `C¹` regularity on `[0, ∞)`
      (∀ x ≥ 0, DifferentiableAt ℝ (S.chiU .amp) x ∧ DifferentiableAt ℝ (S.chiV .amp) x) ∧
      -- `(A1)` strip values on `|η| ≤ Z` (`centralpinv4:bound`)
      (∀ x ≥ 0, |etaCoord P x| ≤ Z →
        |S.chiU .amp x| ≤ Namp.eval a / P ∧ |S.chiV .amp x| ≤ Namp.eval a / P) ∧
      -- `(A2)` cold dilation bounds (`filteredprepv6:coldpinned`)
      (∀ x ∈ Icc 0 xc,
        |dilOp (S.chiU .amp) x| ≤ Namp.eval a * μ / gwNu a ν x ∧
        |dilOp (S.chiV .amp) x| ≤ Namp.eval a / (P * gw a x)) ∧
      -- `(A3)` hot temperature dilation bound (`filteredprepv6:pinned`, proof)
      (∀ x ≥ xZ, |dilOp (S.chiV .amp) x| ≤ Namp.eval a / P * (1 + x) ^ 2) ∧
      -- Integrated equations `(rc9:chiu)–(rc9:chiv)` near the origin `[0, 1 / √a]`
      (∃ gu gv : ℝ → ℝ,
        ContinuousOn gu (Icc 0 (1 / √a)) ∧ ContinuousOn gv (Icc 0 (1 / √a)) ∧
        (∀ t ∈ Icc 0 (1 / √a), |gu t| ≤ Namp.eval a * μ ∧ |gv t| ≤ Namp.eval a / P) ∧
        (∀ x ∈ Icc 0 (1 / √a),
          ν * gwNu a ν x * deriv (S.chiU .amp) x = ∫ t in (0 : ℝ)..x, gwNu a ν t * gu t ∧
          1 * gw a x * deriv (S.chiV .amp) x = ∫ t in (0 : ℝ)..x, gw a t * gv t))

end Need

private lemma refU0_deriv_nonpos_on_Icc {ν β xc : ℝ} (hν : 0 < ν) (hβ : 0 < β)
    (hxc0 : 0 < xc)
    (hanti : AntitoneOn (refU0 ν β) (Icc 0 xc))
    (hode : ∀ x ≥ 0, PhysODE (refA ν β) (refMu ν β) ν
      (asmF canonK canonK' β ν (mZero canonK canonK' β ν))
      (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
      (asmW canonK canonK' β ν (mZero canonK canonK' β ν))
      (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) x) :
    ∀ x ∈ Ioc 0 xc, HasDerivAt (refU0 ν β) (deriv (refU0 ν β) x) x ∧ deriv (refU0 ν β) x ≤ 0 := by
  set y := mZero canonK canonK' β ν
  set U' : ℝ → ℝ := fun x => asmF' canonK canonK' β ν y x / (β * ν)
  have hd : ∀ x > 0, HasDerivAt (refU0 ν β) (U' x) x := by
    intro x hx
    have hmem : Ioi (0 : ℝ) ∈ 𝓝 x := isOpen_Ioi.mem_nhds hx
    have h1 := (hode x hx.le).1.div_const (β * ν)
    refine h1.congr_of_eventuallyEq (Filter.mem_of_superset hmem fun s hs => ?_)
    show ν⁻¹ * asmF canonK canonK' β ν y |s| / β = asmF canonK canonK' β ν y s / (β * ν)
    rw [abs_of_pos (mem_Ioi.mp hs)]; field_simp
  have hle_open : ∀ x ∈ Ioo 0 xc, U' x ≤ 0 := by
    intro x hx
    have htend : Tendsto (fun t => t⁻¹ * (refU0 ν β (x + t) - refU0 ν β x)) (𝓝[>] 0) (𝓝 (U' x)) := by
      have h1 := (hd x hx.1).tendsto_slope_zero_right
      simpa [smul_eq_mul] using h1
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * (refU0 ν β (x + t) - refU0 ν β x) ≤ 0 := by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hx.2)] with t ht
      have hxt_mem : x + t ∈ Icc 0 xc := ⟨by linarith [hx.1, ht.1], by linarith [ht.2]⟩
      have hx_mem : x ∈ Icc 0 xc := ⟨hx.1.le, hx.2.le⟩
      have hsub : refU0 ν β (x + t) - refU0 ν β x ≤ 0 :=
        sub_nonpos.mpr (hanti hx_mem hxt_mem (by linarith [ht.1]))
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le) hsub
    exact le_of_tendsto htend hev
  intro x hx
  refine ⟨by rw [(hd x hx.1).deriv]; exact hd x hx.1, ?_⟩
  rw [(hd x hx.1).deriv]
  rcases hx.2.lt_or_eq with hlt | hEq
  · exact hle_open x ⟨hx.1, hlt⟩
  · subst hEq
    have hc : ContinuousAt U' x := ((hode x hxc0.le).2.1.div_const (β * ν)).continuousAt
    have hev : ∀ᶠ t in 𝓝[<] x, U' t ≤ 0 :=
      Filter.mem_of_superset (Ioo_mem_nhdsLT hxc0) fun t ht => hle_open t ht
    exact le_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds) hev

set_option maxHeartbeats 1200000 in
/-- **Proposition `rc9:amp` (#65, paper line 29475)**, proved from `rc9_layer_proved'` (`DynVIIC2`),
`filteredprepv6_pinned_statement'`, `filteredprepv6_columns_statement'`, `ColdDepthFacts`,
`AmpRemainder`, `EdgeLayer`, and `Need.AmpColumnInputs`. -/
theorem rc9_amp_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (C : CutsData)
    (hPin : filteredprepv6_pinned_statement' PF C)
    (hCols : filteredprepv6_columns_statement' PF C)
    (hAmpIn : Need.AmpColumnInputs PF C) :
    rc9_amp_statement' PF C := by
  intro hν1 hν2
  have hν_mem : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  have hL1 : 1 ≤ ν⁻¹ := (one_le_inv₀ hν0).mpr hν2.le
  have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith
  have hK7 : 7 ≤ C.K := cutsData_seven_le_K' C
  obtain ⟨N₂, Ne, Nlay, Cconst, βlay, hN₂c, hNec, hCconst, hβlay1, hLay⟩ :=
    rc9_layer_proved' ν C hν1 hν2
  obtain ⟨βCF, hCF⟩ := cold_facts canonColdFamily hK7
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βA, hA⟩ := asm_facts canonColdFamily
  obtain ⟨βM, hM⟩ := assembled_mu canonColdFamily
  obtain ⟨Npin, βpin, hβpin_min, hPin'⟩ := hPin
  obtain ⟨Ncol, βcol, hβcol_min, hCols'⟩ := hCols
  obtain ⟨Namp, βamp, hβamp_min, hAmp'⟩ := hAmpIn
  obtain ⟨A_N2, hA_N2_ge1, hA_N2⟩ := exists_four_log_posPoly_le N₂
  -- Single enveloping polynomial `Nout` (constructed opaquely via `let` helpers)
  let p1 : PosPoly := PosPoly.linear 1 1 one_pos zero_le_one
  let p1sq : PosPoly := p1.mul p1
  let Nbase : PosPoly := ((Namp.add Npin).add Ncol).add Nlay
  let Ncf : PosPoly := (PosPoly.const 8 (by norm_num)).mul (p1sq.mul Nbase)
  let Nout : PosPoly :=
    (PosPoly.const 64 (by norm_num)).mul
      ((p1.mul (Ne.mul Ncf)).add (Nbase.mul Nbase))
  set A_cut : ℝ := max A_N2 (192 * (C.K + |innerC0| + 1))
  set βstar : ℝ :=
    max (max (max βmin βlay) (max βCF (max βZ βA)))
      (max (max βM βpin) (max (max βcol βamp) (Real.exp A_cut)))
  have hβmin_le : βmin ≤ βstar :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  refine ⟨Nout, βstar, hβmin_le, fun β hβ hβs => ?_⟩
  -- Unpack thresholds
  have hm1 : max (max βmin βlay) (max βCF (max βZ βA)) ≤ β := (le_max_left _ _).trans hβs
  have hm2 : max (max βM βpin) (max (max βcol βamp) (Real.exp A_cut)) ≤ β :=
    (le_max_right _ _).trans hβs
  have hβlay : βlay ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hm1
  have hβCF : βCF ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hm1
  have hβZ : βZ ≤ β := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hm1
  have hβA : βA ≤ β := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hm1
  have hβM : βM ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans hm2
  have hβpin : βpin ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hm2
  have hβcol : βcol ≤ β := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hm2
  have hβamp : βamp ≤ β := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hm2
  have hβAcut : Real.exp A_cut ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hm2
  -- Unpack facts at `(ν, β)`
  have CF := hCF β hβCF ν hν_mem
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν hν_mem
  have Fa := hA β hβA ν hν_mem _ hy hy0
  have hmu_asymp := hM β hβM ν hν_mem _ hy
  obtain ⟨hUanti, hUcold, -, hUslope_f, hfxc1, -, -, hd_cold, -⟩ := hLay β hβlay
  obtain ⟨_Nq, hPin0⟩ := hPin' 0
  have hPin_amp := hPin0 β hβ hβpin .amp (by simp [centralModes])
  have hCol_amp := (hCols' β hβ hβcol).1 .amp (by simp [centralModes])
  obtain ⟨hDiff, hA1, hA2, hA3, gu, gv, hguc, hgvc, hgb, hflux⟩ := hAmp' β hβ hβamp
  -- Local abbreviations
  set a := refA ν β
  set P := refP ν β
  set μ := refMu ν β
  set L := ν⁻¹
  set S := PF.five β hβ
  set Z := C.K * Real.log P
  set xc := cutPoint (-C.K) P
  set xZ := cutPoint C.K P
  set le_val := 4 * (a * L)⁻¹ * Real.log (N₂.eval a)
  set xe := xc - le_val
  set U₀ := refU0 ν β
  set f := profF ν β
  set d := refDepth ν β
  have ha50 : 50000 ≤ a := CF.ha
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have ha4 : 4 ≤ a := by linarith
  have hβ0 : 0 < β := by linarith [CF.hβ]
  have hP_big : 10 ^ 8 ≤ P := CF.hPb
  have hP1 : 1 < P := by linarith
  have hP0 : 0 < P := by linarith
  have hμ0 : 0 < μ := CF.hmu
  have hL0 : 0 < L := inv_pos.mpr hν0
  have hAcut_le : A_cut ≤ a := by
    have h1 : A_cut ≤ Real.log β := by
      have := Real.log_le_log (Real.exp_pos A_cut) hβAcut; rwa [Real.log_exp] at this
    exact h1.trans CF.hloga
  have hP_pow3 : a ^ 3 / 48 ≤ P := by
    have h1 := Real.pow_div_factorial_le_exp (a / 2) (by linarith) 3
    have h2 : (a / 2) ^ 3 / (Nat.factorial 3 : ℝ) = a ^ 3 / 48 := by
      norm_num [Nat.factorial]; ring
    have h3 : Real.exp (a / 2) ≤ P := CF.hexpP
    linarith
  have hKP_small : 4 * (C.K * Real.log P + |innerC0|) ≤ P := by
    have hlogP : Real.log P ≤ a := CF.hlogP
    have hK_cut : 192 * (C.K + |innerC0| + 1) ≤ a := (le_max_right _ _).trans hAcut_le
    have hnum : C.K * Real.log P + |innerC0| ≤ (C.K + |innerC0|) * a := by
      have h1 := mul_le_mul_of_nonneg_left hlogP (by linarith : 0 ≤ C.K)
      have h2 := le_mul_of_one_le_right (abs_nonneg innerC0) ha1
      linarith
    have hstep : 4 * ((C.K + |innerC0|) * a) ≤ a ^ 3 / 48 := by
      have h1 : 192 * (C.K + |innerC0|) ≤ a ^ 2 := by
        calc 192 * (C.K + |innerC0|) ≤ a := by linarith
          _ = a * 1 := (mul_one a).symm
          _ ≤ a * a := mul_le_mul_of_nonneg_left ha1 ha0.le
          _ = a ^ 2 := by ring
      have h2 := mul_le_mul_of_nonneg_right h1 ha0.le
      linarith
    linarith
  have hxc_ge34 : 3 / 4 ≤ xc := by
    have h1 : 1 - xc = (C.K * Real.log P + innerC0) / P := by
      unfold xc cutPoint; ring
    have h2 : (C.K * Real.log P + innerC0) / P ≤ 1 / 4 := by
      rw [div_le_iff₀ hP0]
      linarith [le_abs_self innerC0]
    linarith
  have hxc_lt1 : xc < 1 := by
    change cutPoint (-C.K) P < 1
    rw [show cutPoint (-C.K) P = coldZeta C.K a from cutPoint_neg_eq_coldZeta' C.K ν β]
    exact CF.hζ1
  have hxc0 : 0 < xc := by linarith
  have hle_le14 : le_val ≤ 1 / 4 := by
    have h4log := hA_N2 a ((le_max_left _ _).trans hAcut_le)
    have hlog_nn : 0 ≤ Real.log (N₂.eval a) := Real.log_nonneg (by linarith [N₂.eval_ge_const ha0.le])
    have h1 : le_val = 4 * Real.log (N₂.eval a) / (a * L) := by simp only [le_val]; ring
    rw [h1]
    calc 4 * Real.log (N₂.eval a) / (a * L) ≤ 4 * Real.log (N₂.eval a) / a :=
          div_le_div_of_nonneg_left (by positivity) ha0 (le_mul_of_one_le_right ha0.le hL1)
      _ ≤ (a / 4) / a := div_le_div_of_nonneg_right h4log ha0.le
      _ = 1 / 4 := by field_simp
  have hxe_ge12 : 1 / 2 ≤ xe := by simp only [xe]; linarith
  have hxexc : xe ≤ xc := by
    have hlog_nn : 0 ≤ Real.log (N₂.eval a) := Real.log_nonneg (by linarith [N₂.eval_ge_const ha0.le])
    have hle_nn : 0 ≤ le_val := by positivity
    simp only [xe]; linarith
  have hxZ_ge12 : 1 / 2 ≤ xZ := by
    have hmono : xc ≤ xZ := cutPoint_mono hP1.le (by linarith)
    linarith
  -- Polynomial domination relations at `a`
  have hNbase_ge : Namp.eval a ≤ Nbase.eval a ∧ Npin.eval a ≤ Nbase.eval a ∧
      Ncol.eval a ≤ Nbase.eval a ∧ Nlay.eval a ≤ Nbase.eval a := by
    simp only [Nbase, PosPoly.eval_add]
    have h1 := Namp.eval_nonneg ha0.le
    have h2 := Npin.eval_nonneg ha0.le
    have h3 := Ncol.eval_nonneg ha0.le
    have h4 := Nlay.eval_nonneg ha0.le
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hNbase_pos : 0 < Nbase.eval a := Nbase.eval_pos ha0.le
  have hNe_ge2 : 2 ≤ Ne.eval a := hNec.trans (Ne.eval_ge_const ha0.le)
  have hNe_pos : 0 < Ne.eval a := by linarith
  have hp1_eq : p1.eval a = 1 + a := by simp [p1, PosPoly.eval_linear]
  have hp1sq_eq : p1sq.eval a = (1 + a) ^ 2 := by simp [p1sq, PosPoly.eval_mul, hp1_eq, sq]
  have hNcf_eq : Ncf.eval a = 8 * (1 + a) ^ 2 * Nbase.eval a := by
    simp only [Ncf, PosPoly.eval_mul, PosPoly.eval_const, hp1sq_eq]; ring
  have hNout_eq : Nout.eval a =
      64 * ((1 + a) * (Ne.eval a * Ncf.eval a) + Nbase.eval a * Nbase.eval a) := by
    simp only [Nout, PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const, hp1_eq]
  have hNcf_ge_base : Nbase.eval a ≤ Ncf.eval a := by
    rw [hNcf_eq]
    have h1 : (1 : ℝ) ≤ (1 + a) ^ 2 := one_le_pow₀ (by linarith)
    nlinarith
  have hNout_ge_64base : 64 * (1 + a) * Nbase.eval a ≤ Nout.eval a := by
    rw [hNout_eq]
    have h1 : 1 ≤ Ne.eval a := by linarith
    have h2 : Nbase.eval a ≤ Ne.eval a * Ncf.eval a :=
      hNcf_ge_base.trans (le_mul_of_one_le_left (Ncf.eval_nonneg ha0.le) h1)
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 + a)
    nlinarith [sq_nonneg (Nbase.eval a)]
  have hNout_ge_sq : 64 * (Nbase.eval a * Nbase.eval a) ≤ Nout.eval a := by
    rw [hNout_eq]
    have hnn : 0 ≤ (1 + a) * (Ne.eval a * Ncf.eval a) := by positivity [Ncf.eval_nonneg ha0.le]
    linarith
  -- `μ / gwNu a ν 1 ≤ 4 * (1 + a)^2`
  have hμ_over_m1 : μ ≤ 4 * (1 + a) ^ 2 * gwNu a ν 1 := by
    set Mμ := a * √(2 * a / (π * ν)) * Real.exp (-(a / (2 * ν)))
    have hMμ_pos : 0 < Mμ := by positivity
    have h5M : 5 / a * Mμ ≤ Mμ / 2 := by
      have h5 : 5 / a ≤ 1 / 2 := by rw [div_le_iff₀ ha0]; linarith
      calc 5 / a * Mμ ≤ 1 / 2 * Mμ := mul_le_mul_of_nonneg_right h5 hMμ_pos.le
        _ = Mμ / 2 := by ring
    change |μ - Mμ| ≤ 5 / a * Mμ at hmu_asymp
    have hμ_hi : μ ≤ 2 * Mμ := by linarith [(abs_le.mp hmu_asymp).2]
    have hsq_hi : √(2 * a / (π * ν)) ≤ 2 * √a := by
      have hπ := Real.pi_gt_three
      have h1 : 2 * a / (π * ν) ≤ 4 * a := by
        rw [div_le_iff₀ (by positivity)]
        have : 3 / 2 ≤ π * ν := by linarith [mul_le_mul_of_nonneg_left hν1 Real.pi_pos.le]
        linarith [mul_le_mul_of_nonneg_left this ha0.le]
      calc √(2 * a / (π * ν)) ≤ √(4 * a) := Real.sqrt_le_sqrt h1
        _ = 2 * √a := by
          rw [show (4 : ℝ) * a = 2 ^ 2 * a by ring, Real.sqrt_mul (by positivity),
            Real.sqrt_sq (by norm_num)]
    have hsqa := sqrt_le_one_add' ha0.le
    have h2 : a * √(2 * a / (π * ν)) ≤ 2 * (1 + a) ^ 2 := by
      calc a * √(2 * a / (π * ν)) ≤ a * (2 * √a) := mul_le_mul_of_nonneg_left hsq_hi ha0.le
        _ ≤ (1 + a) * (2 * (1 + a)) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
        _ = 2 * (1 + a) ^ 2 := by ring
    have hgm1 : gwNu a ν 1 = Real.exp (-(a / (2 * ν))) := by
      unfold gwNu; congr 1; ring
    rw [hgm1]
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(a / (2 * ν)))).le
    linarith
  -- Assemble the three regions: cold `[0, xc]`, strip `|η| ≤ Z`, hot `x ≥ xZ`
  refine ⟨?_, ?_, ?_⟩
  · -- Cold side `x ∈ Icc 0 xc`
    -- (1) Cold fuel `|chiU| ≤ (Nout/P) * f` via `EdgeLayer.amp_cold_fuel_f`
    have hcold_fuel : ∀ x ∈ Icc 0 xc, |S.chiU .amp x| ≤ Nout.eval a / P * f x := by
      have hU_grow : ∀ x ∈ Icc xe xc, U₀ xc + (xc - x) / Ne.eval a ≤ U₀ x := by
        have hode' : ∀ x ≥ 0, PhysODE (refA ν β) (refMu ν β) ν
            (asmF canonK canonK' β ν (mZero canonK canonK' β ν))
            (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
            (asmW canonK canonK' β ν (mZero canonK canonK' β ν))
            (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) x := Fa.ode
        have hUd_neg := refU0_deriv_nonpos_on_Icc hν0 hβ0 hxc0 hUanti hode'
        refine layer_fuel_growth (fun x hx => (hUd_neg x ⟨by linarith [hx.1], hx.2⟩).1)
          (fun x hx => ?_)
        have h1 := (hUslope_f x hx).1
        have hneg := (hUd_neg x ⟨by linarith [hx.1], hx.2⟩).2
        rw [abs_of_nonpos hneg, ← one_div] at h1
        linarith
      have hχc : |S.chiU .amp xc| ≤ Ncf.eval a / P := by
        have h1 := (hA1 xc hxc0.le (by
          rw [etaCoord_cutPoint hP0, neg_mul, abs_neg, abs_of_nonneg (by positivity [Real.log_pos hP1])])).1
        exact h1.trans (div_le_div_of_nonneg_right (hNbase_ge.1.trans hNcf_ge_base) hP0.le)
      have hUc : 1 / P ≤ U₀ xc := by
        have hPβ : β ≤ P := CF.hPβ
        have hUeq : U₀ xc = L * f xc / β := rfl
        rw [hUeq, div_le_div_iff₀ hP0 hβ0, one_mul]
        calc β ≤ P := hPβ
          _ = P * (1 * 1) := by ring
          _ ≤ P * (L * f xc) := mul_le_mul_of_nonneg_left (mul_le_mul hL1 hfxc1 zero_le_one hL0.le) hP0.le
          _ = L * f xc * P := by ring
      have hχ'_edge : ∀ x ∈ Icc xe xc, |deriv (S.chiU .amp) x| ≤ Ncf.eval a := by
        intro x hx
        have hx0 : 0 < x := by linarith [hx.1]
        have h1 := (hA2 x ⟨hx0.le, hx.2⟩).1
        rw [abs_dilOp_eq, abs_mul, abs_of_pos hx0] at h1
        have hm_ge : gwNu a ν 1 ≤ gwNu a ν x :=
          gwNu_anti ha0.le hν0 (mem_Ici.mpr hx0.le) (mem_Ici.mpr zero_le_one) (hx.2.trans hxc_lt1.le)
        have hμm : μ / gwNu a ν x ≤ 4 * (1 + a) ^ 2 := by
          rw [div_le_iff₀ (gwNu_pos' a ν x)]
          exact hμ_over_m1.trans (mul_le_mul_of_nonneg_left hm_ge (by positivity))
        have h2 : |deriv (S.chiU .amp) x| ≤ 2 * (Namp.eval a * (μ / gwNu a ν x)) := by
          have hx12 : 1 / 2 ≤ x := hxe_ge12.trans hx.1
          have h3 : (1 / 2) * |deriv (S.chiU .amp) x| ≤ Namp.eval a * (μ / gwNu a ν x) := by
            calc (1 / 2) * |deriv (S.chiU .amp) x| ≤ x * |deriv (S.chiU .amp) x| :=
                  mul_le_mul_of_nonneg_right hx12 (abs_nonneg _)
              _ ≤ Namp.eval a * μ / gwNu a ν x := h1
              _ = Namp.eval a * (μ / gwNu a ν x) := by ring
          linarith
        have h3 : 2 * (Namp.eval a * (μ / gwNu a ν x)) ≤ 8 * (1 + a) ^ 2 * Nbase.eval a := by
          have h4 := mul_le_mul hNbase_ge.1 hμm (div_nonneg hμ0.le (gwNu_pos' a ν x).le) hNbase_pos.le
          linarith
        rw [hNcf_eq]; exact h2.trans h3
      have hχcold : ∀ x ∈ Icc 0 xe, |S.chiU .amp x| ≤ Ncf.eval a := by
        intro x hx
        have h1 := hCol_amp.1 x hx.1
        have hsq : √(1 + x) ≤ 2 := by
          rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt (by linarith [hx.2.trans (hxexc.trans hxc_lt1.le)])
        have h2 : |S.chiU .amp x| ≤ 2 * Ncol.eval a := by
          have := abs_nonneg (S.chiV .amp x)
          have h3 := mul_le_mul_of_nonneg_left hsq (Ncol.eval_nonneg ha0.le)
          linarith
        rw [hNcf_eq]
        have h1sq : (1 : ℝ) ≤ (1 + a) ^ 2 := one_le_pow₀ (by linarith)
        have h3 : 2 * Ncol.eval a ≤ 8 * Nbase.eval a := by linarith [hNbase_ge.2.2.1, Ncol.eval_nonneg ha0.le]
        have h4 : 8 * Nbase.eval a ≤ 8 * (1 + a) ^ 2 * Nbase.eval a := by
          have := mul_le_mul_of_nonneg_right h1sq (by linarith : 0 ≤ 8 * Nbase.eval a)
          linarith
        exact h2.trans (h3.trans h4)
      have hβ_ge : P / (2 * a) ≤ β := by
        have hPβa : P ≤ 2 * β * a := CF.hPβa
        rw [div_le_iff₀ (by positivity)]; linarith
      have hf_nn : ∀ x ∈ Icc 0 xc, 0 ≤ f x := fun x hx => by
        show 0 ≤ asmF canonK canonK' β ν (mZero canonK canonK' β ν) |x|
        exact (Fa.fpos |x| (abs_nonneg x)).le
      have hmain := amp_cold_fuel_f hxexc (Ncf.eval_nonneg ha0.le) (by linarith) hP0 hL0.le
        (by positivity : 0 < 2 * a) hβ_ge
        (fun x hx => (hDiff x (by linarith [hx.1])).1.hasDerivAt)
        hχ'_edge hχc hUc hU_grow hχcold (fun x hx => (hUcold x hx).1)
        (fun _ _ => rfl) hf_nn
      intro x hx
      have h1 := hmain x hx
      have hcoef : 2 * Ne.eval a * Ncf.eval a * L * (2 * a) ≤ Nout.eval a := by
        rw [hNout_eq]
        have h2aL : L * (2 * a) ≤ 4 * (1 + a) := by
          calc L * (2 * a) ≤ 2 * (2 * (1 + a)) := mul_le_mul hL2 (by linarith) (by positivity) (by norm_num)
            _ = 4 * (1 + a) := by ring
        have h2 : 2 * Ne.eval a * Ncf.eval a * (L * (2 * a)) ≤
            2 * Ne.eval a * Ncf.eval a * (4 * (1 + a)) :=
          mul_le_mul_of_nonneg_left h2aL (by positivity [Ncf.eval_nonneg ha0.le])
        have h3 : 2 * Ne.eval a * Ncf.eval a * (4 * (1 + a)) =
            8 * ((1 + a) * (Ne.eval a * Ncf.eval a)) := by ring
        have hnn : 0 ≤ (1 + a) * (Ne.eval a * Ncf.eval a) := by positivity [Ncf.eval_nonneg ha0.le]
        have hnn2 : 0 ≤ Nbase.eval a * Nbase.eval a := mul_nonneg hNbase_pos.le hNbase_pos.le
        linarith
      calc |S.chiU .amp x| ≤ 2 * Ne.eval a * Ncf.eval a * L * (2 * a) * f x / P := h1
        _ = (2 * Ne.eval a * Ncf.eval a * L * (2 * a)) / P * f x := by ring
        _ ≤ Nout.eval a / P * f x :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcoef hP0.le) (hf_nn x hx)
    -- (2) Cold temperature `|chiV| ≤ (Nout/P) * (1 + d)`
    have hcold_temp : ∀ x ∈ Icc 0 xc, |S.chiV .amp x| ≤ Nout.eval a / P * (1 + d x) := by
      intro x hx
      have hd_nn : 0 ≤ d x := by
        rw [show d x = refWmax canonK canonK' ν β - refW canonK canonK' ν β x from
          refDepth_eq_refWmax_sub' ν β x]
        exact CF.hd0 x
      rcases le_total (1 / 2 : ℝ) x with hx_hi | hx_lo
      · have hA2' : ∀ t ∈ Icc x xc, |t * deriv (S.chiV .amp) t| ≤
            Namp.eval a / P * Real.exp (a * t ^ 2 / 2) := by
          intro t ht
          have h1 := (hA2 t ⟨by linarith [ht.1], ht.2⟩).2
          rw [abs_dilOp_eq] at h1
          have heq : Namp.eval a / (P * gw a t) = Namp.eval a / P * Real.exp (a * t ^ 2 / 2) := by
            unfold gw; rw [div_mul_eq_div_div, div_eq_mul_inv, ← Real.exp_neg]; congr 2; ring
          rwa [heq] at h1
        have hχc : |S.chiV .amp xc| ≤ Namp.eval a / P :=
          (hA1 xc hxc0.le (by
            rw [etaCoord_cutPoint hP0, neg_mul, abs_neg, abs_of_nonneg (by positivity [Real.log_pos hP1])])).2
        have hd_app : |d x - ∫ t in x..1, thermalV a t| ≤ 13 := by
          rw [← depth_one_eq_integral a x]
          have hsh := CF.hshape x (by rw [abs_of_nonneg hx.1]; exact hx.2.trans hxc_lt1.le)
          rw [abs_of_nonneg hx.1] at hsh
          change depth a 1 x - 13 ≤ refWmax canonK canonK' ν β - refW canonK canonK' ν β x ∧
            refWmax canonK canonK' ν β - refW canonK canonK' ν β x ≤ depth a 1 x + 10 at hsh
          rw [show d x = refWmax canonK canonK' ν β - refW canonK canonK' ν β x from
            refDepth_eq_refWmax_sub' ν β x, abs_le]
          constructor <;> linarith
        have h1 := amp_cold_temp ha4 hP0 (Namp.eval_nonneg ha0.le) hx_hi hx.2 hxc_lt1.le
          (fun t ht => (hDiff t (by linarith [ht.1])).2.hasDerivAt) hA2' hχc hd_app
        have hsa_ge1 : 1 ≤ √a := by
          rw [show (1 : ℝ) = √1 from sqrt_one.symm]; exact Real.sqrt_le_sqrt ha1
        have h2 : 1 + 2 * (d x + 13) / √a ≤ 27 * (1 + d x) := by
          have hdiv : 2 * (d x + 13) / √a ≤ 2 * (d x + 13) := div_le_self (by linarith) hsa_ge1
          linarith
        have hcoef : 27 * Namp.eval a ≤ Nout.eval a := by
          have h64 : 64 * Nbase.eval a ≤ 64 * (1 + a) * Nbase.eval a := by
            have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 1 + a by linarith) (by linarith : 0 ≤ 64 * Nbase.eval a)
            linarith
          linarith [hNout_ge_64base, hNbase_ge.1]
        calc |S.chiV .amp x| ≤ Namp.eval a / P * (1 + 2 * (d x + 13) / √a) := h1
          _ ≤ Namp.eval a / P * (27 * (1 + d x)) :=
            mul_le_mul_of_nonneg_left h2 (div_nonneg (Namp.eval_nonneg ha0.le) hP0.le)
          _ = (27 * Namp.eval a) / P * (1 + d x) := by ring
          _ ≤ Nout.eval a / P * (1 + d x) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcoef hP0.le) (by linarith)
      · have hxe_mem : x ∈ Icc 0 xe := ⟨hx.1, hx_lo.trans hxe_ge12⟩
        have hd_ge : P / Nlay.eval a ≤ d x := hd_cold x hxe_mem
        have h1 := hCol_amp.1 x hx.1
        have hsq : √(1 + x) ≤ 2 := by
          rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt (by linarith)
        have h2 : |S.chiV .amp x| ≤ 2 * Ncol.eval a := by
          have := abs_nonneg (S.chiU .amp x)
          have h3 := mul_le_mul_of_nonneg_left hsq (Ncol.eval_nonneg ha0.le)
          linarith
        have h3 : 2 * Ncol.eval a ≤ (2 * Ncol.eval a * Nlay.eval a) / P * d x := by
          have hnn : 0 ≤ 2 * Ncol.eval a * Nlay.eval a / P :=
            div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Ncol.eval_nonneg ha0.le))
              (Nlay.eval_nonneg ha0.le)) hP0.le
          have h4 := mul_le_mul_of_nonneg_left hd_ge hnn
          have heq : 2 * Ncol.eval a * Nlay.eval a / P * (P / Nlay.eval a) = 2 * Ncol.eval a := by
            field_simp [hP0.ne', (Nlay.eval_pos ha0.le).ne']
          linarith
        have hcoef : 2 * Ncol.eval a * Nlay.eval a ≤ Nout.eval a := by
          have h4 := mul_le_mul hNbase_ge.2.2.1 hNbase_ge.2.2.2 (Nlay.eval_nonneg ha0.le) hNbase_pos.le
          have hsq_nn : 0 ≤ Nbase.eval a * Nbase.eval a := mul_nonneg hNbase_pos.le hNbase_pos.le
          linarith [hNout_ge_sq]
        calc |S.chiV .amp x| ≤ 2 * Ncol.eval a := h2
          _ ≤ (2 * Ncol.eval a * Nlay.eval a) / P * d x := h3
          _ ≤ Nout.eval a / P * (1 + d x) :=
            mul_le_mul (div_le_div_of_nonneg_right hcoef hP0.le) (by linarith) hd_nn
              (div_nonneg (Nout.eval_nonneg ha0.le) hP0.le)
    -- (3) Cold gradients `gwNu * |χ'_u| ≤ (Nout/P)*μ*P` and `gw * |χ'_v| ≤ Nout/P`
    have hcold_grad : ∀ x ∈ Icc 0 xc,
        gwNu a ν x * |deriv (S.chiU .amp) x| ≤ Nout.eval a / P * μ * P ∧
        gw a x * |deriv (S.chiV .amp) x| ≤ Nout.eval a / P := by
      intro x hx
      have hNout_ge_sqrt : √a * Namp.eval a ≤ Nout.eval a := by
        have h1 : √a * Namp.eval a ≤ (1 + a) * Nbase.eval a :=
          mul_le_mul (sqrt_le_one_add' ha0.le) hNbase_ge.1 (Namp.eval_nonneg ha0.le) (by linarith)
        have h2 : (1 + a) * Nbase.eval a ≤ 64 * (1 + a) * Nbase.eval a := by
          have : 0 ≤ (1 + a) * Nbase.eval a := by positivity
          linarith
        linarith [hNout_ge_64base]
      have hNout_ge_2amp : 2 * Namp.eval a ≤ Nout.eval a := by
        have h64 : 64 * Nbase.eval a ≤ 64 * (1 + a) * Nbase.eval a := by
          have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 1 + a by linarith) (by linarith : 0 ≤ 64 * Nbase.eval a)
          linarith
        linarith [hNout_ge_64base, hNbase_ge.1]
      rcases le_total (1 / √a) x with hx_hi | hx_lo
      · have hu1 := amp_cold_grad ha0 (gwNu_pos' a ν x) hx_hi (by rw [← abs_dilOp_eq]; exact (hA2 x hx).1)
        have hv1 := amp_cold_grad ha0 (gw_pos a x) hx_hi (by
          rw [← abs_dilOp_eq, div_div]; exact (hA2 x hx).2)
        refine ⟨?_, ?_⟩
        · have heq : Nout.eval a / P * μ * P = Nout.eval a * μ := by field_simp
          rw [heq]
          calc gwNu a ν x * |deriv (S.chiU .amp) x| ≤ √a * (Namp.eval a * μ) := hu1
            _ = (√a * Namp.eval a) * μ := by ring
            _ ≤ Nout.eval a * μ := mul_le_mul_of_nonneg_right hNout_ge_sqrt hμ0.le
        · calc gw a x * |deriv (S.chiV .amp) x| ≤ √a * (Namp.eval a / P) := hv1
            _ = (√a * Namp.eval a) / P := by ring
            _ ≤ Nout.eval a / P := div_le_div_of_nonneg_right hNout_ge_sqrt hP0.le
      · have hsub_x : Icc 0 x ⊆ Icc 0 (1 / √a) := Icc_subset_Icc le_rfl hx_lo
        have hgwNu_c : ContinuousOn (gwNu a ν) (Icc 0 x) := by
          rw [show gwNu a ν = gmL a ν⁻¹ from funext (gwNu_eq_gmL' a ν)]
          exact (continuous_gmL a ν⁻¹).continuousOn
        have hu1 := amp_cold_grad_origin hν0 hx.1 hgwNu_c (hguc.mono hsub_x)
          (fun t _ => ⟨gwNu_pos' a ν t, gwNu_le_one_of_nonneg ha0.le hν0 t⟩)
          (fun t ht => (hgb t (hsub_x ht)).1) (hflux x ⟨hx.1, hx_lo⟩).1
        have hv1 := amp_cold_grad_origin one_pos hx.1 (continuous_gw a).continuousOn (hgvc.mono hsub_x)
          (fun t _ => ⟨gw_pos a t, gw_le_one_of_nonneg ha0.le t⟩)
          (fun t ht => (hgb t (hsub_x ht)).2) (hflux x ⟨hx.1, hx_lo⟩).2
        have hx_le1 : x ≤ 1 := hx_lo.trans (by
          rw [div_le_one (Real.sqrt_pos.mpr ha0)]
          rw [show (1 : ℝ) = √1 from sqrt_one.symm]; exact Real.sqrt_le_sqrt ha1)
        refine ⟨?_, ?_⟩
        · have heq : Nout.eval a / P * μ * P = Nout.eval a * μ := by field_simp
          rw [heq]
          calc gwNu a ν x * |deriv (S.chiU .amp) x| ≤ Namp.eval a * μ * x / ν := hu1
            _ ≤ Namp.eval a * μ * 1 / (1 / 2) :=
              div_le_div₀ (by positivity [Namp.eval_nonneg ha0.le])
                (mul_le_mul_of_nonneg_left hx_le1 (by positivity [Namp.eval_nonneg ha0.le]))
                (by norm_num) hν1
            _ = (2 * Namp.eval a) * μ := by ring
            _ ≤ Nout.eval a * μ := mul_le_mul_of_nonneg_right hNout_ge_2amp hμ0.le
        · calc gw a x * |deriv (S.chiV .amp) x| ≤ Namp.eval a / P * x / 1 := hv1
            _ = Namp.eval a / P * x := div_one _
            _ ≤ Namp.eval a / P * 1 := mul_le_mul_of_nonneg_left hx_le1 (div_nonneg (Namp.eval_nonneg ha0.le) hP0.le)
            _ ≤ Nout.eval a / P := by rw [mul_one]; exact div_le_div_of_nonneg_right (by linarith [Namp.eval_nonneg ha0.le]) hP0.le
    intro x hx
    exact ⟨hcold_fuel x hx, hcold_temp x hx, (hcold_grad x hx).1, (hcold_grad x hx).2⟩
  · -- Strip `x ≥ 0`, `|etaCoord P x| ≤ Z`
    intro x hx hη
    obtain ⟨hx12, hx3⟩ := mem_Icc_half_three_of_eta hP1 (by linarith) hKP_small hη
    have hD3 := hPin_amp.2.2.2.1 x ⟨by linarith, hx3⟩
    have hDu : |x * deriv (S.chiU .amp) x| ≤ Nbase.eval a := by
      rw [← abs_dilOp_eq]
      exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hD3.trans hNbase_ge.2.1)
    have hDv : |x * deriv (S.chiV .amp) x| ≤ Nbase.eval a := by
      rw [← abs_dilOp_eq]
      exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hD3.trans hNbase_ge.2.1)
    have hu_val : |S.chiU .amp x| ≤ Nbase.eval a / P :=
      (hA1 x hx hη).1.trans (div_le_div_of_nonneg_right hNbase_ge.1 hP0.le)
    have hv_val : |S.chiV .amp x| ≤ Nbase.eval a / P :=
      (hA1 x hx hη).2.trans (div_le_div_of_nonneg_right hNbase_ge.1 hP0.le)
    have hs1 := amp_strip hP0 hx12 hu_val hDu
    have hs2 := amp_strip hP0 hx12 hv_val hDv
    rw [abs_div, abs_of_pos hP0] at hs1 hs2
    have hcoef : 6 * Nbase.eval a ≤ Nout.eval a := by
      have h64 : 64 * Nbase.eval a ≤ 64 * (1 + a) * Nbase.eval a := by
        have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 1 + a by linarith) (by linarith : 0 ≤ 64 * Nbase.eval a)
        linarith
      linarith [hNout_ge_64base]
    have heq : P⁻¹ * (|deriv (S.chiU .amp) x| + |deriv (S.chiV .amp) x|) =
        |deriv (S.chiU .amp) x| / P + |deriv (S.chiV .amp) x| / P := by ring
    rw [heq]
    calc |S.chiU .amp x| + |S.chiV .amp x| +
          (|deriv (S.chiU .amp) x| / P + |deriv (S.chiV .amp) x| / P)
        = (|S.chiU .amp x| + |deriv (S.chiU .amp) x| / P) +
          (|S.chiV .amp x| + |deriv (S.chiV .amp) x| / P) := by ring
      _ ≤ 3 * Nbase.eval a / P + 3 * Nbase.eval a / P := add_le_add hs1 hs2
      _ = (6 * Nbase.eval a) / P := by ring
      _ ≤ Nout.eval a / P := div_le_div_of_nonneg_right hcoef hP0.le
  · -- Hot side `x ≥ xZ`
    have hxZ_val : |S.chiV .amp xZ| ≤ Namp.eval a / P :=
      (hA1 xZ (by linarith) (by rw [etaCoord_cutPoint hP0, abs_of_nonneg (by positivity [Real.log_pos hP1])])).2
    have hhot := amp_hot hP0 (Namp.eval_nonneg ha0.le) hxZ_ge12
      (fun x hx => (hDiff x (by linarith)).2.hasDerivAt)
      (fun x hx => by rw [← abs_dilOp_eq]; exact hA3 x hx) hxZ_val
    have hcoef : 2 * Namp.eval a ≤ Nout.eval a := by
      have h64 : 64 * Nbase.eval a ≤ 64 * (1 + a) * Nbase.eval a := by
        have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 1 + a by linarith) (by linarith : 0 ≤ 64 * Nbase.eval a)
        linarith
      linarith [hNout_ge_64base, hNbase_ge.1]
    intro x hx
    obtain ⟨hd', hv⟩ := hhot x hx
    refine ⟨?_, ?_⟩
    · calc |S.chiV .amp x| ≤ 2 * Namp.eval a / P * (1 + x) ^ 3 := hv
        _ ≤ Nout.eval a / P * (1 + x) ^ 3 :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcoef hP0.le)
            (pow_nonneg (by linarith) 3)
    · calc |deriv (S.chiV .amp) x| ≤ 2 * Namp.eval a / P * (1 + x) ^ 2 := hd'
        _ ≤ Nout.eval a / P * (1 + x) ^ 2 :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcoef hP0.le) (by positivity)

/-! ### 2. Proposition `rc9:Qfree` (#61, paper line 29278) -/

namespace Need

/-- Uncounted operator-domain and `ε`-weighted barrier inputs for Proposition `rc9:Qfree`
(paper lines 29285–29323: `D(𝓛) = D(A₁)²`, Lemmas `rc9:apriori`, `rc9:hotmaxeps`, and the
Hermite-density + `(H1)–(H4)` reaction estimates of Lemma `uc8:energy`). -/
def QfreeInputs {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) : Prop :=
  2 / 3 ≤ ν → ν < 1 →
  ∀ (Np : PosPoly) (ch Cf cf ηh : ℝ),
    0 < ch → 0 < Cf → 0 < cf →
    ∃ Mstar : ℝ, 0 < Mstar ∧
      ∀ (C : CutsData), Mstar ≤ C.M →
        ∃ (N1 : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
          ∀ β (hβ : βmin ≤ β), βstar ≤ β →
            ProfileHypH1_H9 ν β C Np ch Cf cf ηh →
            let a := refA ν β
            let P := refP ν β
            let E := profEvalE ν β
            let D := PF.coupled β hβ
            let S := PF.five β hβ
            -- (i) `ε`-weighted hot barrier system (`rc9:apriori`, `rc9:hotmaxeps`) + `D(A₁)²` flux
            (∀ j ∈ unstableModes,
              let u := S.phiU j
              let v := S.phiV j
              let u' := deriv u
              let v' := deriv v
              let Dt := fun x => u x + v x
              let Dt' := fun x => u' x + v' x
              ∃ (xZ : ℝ), 0 < xZ ∧
                ContinuousOn u (Icc 0 xZ) ∧ ContinuousOn v (Icc 0 xZ) ∧
                ContinuousOn u' (Icc 0 xZ) ∧ ContinuousOn v' (Icc 0 xZ) ∧
                -- `ε`-uniform 2×2 hot barrier system (`pinned_hot_system` + `eps_weight_limit`)
                (∃ u0 D0 εh δ K : ℝ, 0 ≤ εh ∧ 0 ≤ K ∧ 0 ≤ D0 ∧ δ ≤ 1 / 2 ∧
                  εh * (2 * K + 1) ≤ 1 / 2 ∧ 8 * εh * K ≤ 2 ∧
                  ∀ ε > 0, ∃ Muε MDε : ℝ, 0 ≤ Muε ∧ 0 ≤ MDε ∧
                    Muε ≤ u0 + εh * (MDε + Muε) ∧ MDε ≤ D0 + K * Muε + δ * MDε ∧
                    ∀ x ≥ xZ,
                      |u x| ≤ Muε * (1 + x + ε * Real.exp (3 / 8 * a * x ^ 2)) ∧
                      |Dt x| ≤ MDε * (1 + x + ε * Real.exp (3 / 8 * a * x ^ 2))) ∧
                -- Flux equations and `L²(m)` domain integrability for `u'` and `D̃'`
                (∃ (gu_fl gD_fl : ℝ → ℝ) (Cfl : ℝ), 0 ≤ Cfl ∧
                  (∀ x ≥ xZ, HasDerivAt (fun t => gwNu a ν t * u' t) (gu_fl x) x) ∧
                  IntegrableOn gu_fl (Ioi xZ) ∧
                  (∀ y ≥ xZ, |gu_fl y| ≤ Cfl * (1 + y) * gwNu a ν y) ∧
                  IntegrableOn (fun y => (gwNu a ν y * u' y) ^ 2 * (gw a y / gwNu a ν y ^ 2)) (Ioi xZ) ∧
                  (∀ x ≥ xZ, HasDerivAt (fun t => gw a t * Dt' t) (gD_fl x) x) ∧
                  IntegrableOn gD_fl (Ioi xZ) ∧
                  (∀ y ≥ xZ, |gD_fl y| ≤ Cfl * (1 + y) * gw a y) ∧
                  IntegrableOn (fun y => (gw a y * Dt' y) ^ 2 * (1 / gw a y)) (Ioi xZ))) ∧
            -- (ii) Hermite-density energy identities `(uc8:en1)–(uc8:en2)` and hot tail bound `𝓗_{x²}`
            ∀ (lam : ℝ) (Y : (ouDomain D.ha).prod (ouDomain D.ha)),
              (9 / 10 : ℝ) * a ≤ lam →
              let g : H2Space a := (lam : ℂ) • (Y : H2Space a) - D.linOp Y
              let Yu := fun x => (ouRep D.ha (Y : H2Space a).1 |x|).re
              let Yv := fun x => (ouRep D.ha (Y : H2Space a).2 |x|).re
              let gu := fun x => (ouRep D.ha g.1 |x|).re
              let gv := fun x => (ouRep D.ha g.2 |x|).re
              IntegrableOn (fun x => (1 + x) ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x) (Ioi 0) →
              let nY := x2Norm a Yu Yv
              let nY0 := y0FnNorm a P C.M E Yu Yv
              let nxY := x2Norm a (fun x => x * Yu x) (fun x => x * Yv x)
              let H1 := (ν⁻¹ + 1) * ∫ x in Ioi (cutPoint C.M P), E x * |Yu x| * |Yv x| * gw a x
              let Hx2 := (ν⁻¹ + 1) * ∫ x in Ioi (cutPoint C.M P), x ^ 2 * E x * |Yu x| * |Yv x| * gw a x
              (lam / 4) * nY ^ 2 + ν * x2Norm a (deriv Yu) (deriv Yv) ^ 2 ≤
                x2Norm a gu gv * nY + N1.eval a * nY0 ^ 2 + H1 ∧
              (lam / 4) * nxY ^ 2 + ν * x2Norm a (fun x => x * deriv Yu x) (fun x => x * deriv Yv x) ^ 2 ≤
                x2Norm a (fun x => x * gu x) (fun x => x * gv x) * nxY +
                  nY ^ 2 + N1.eval a * nY0 ^ 2 + Hx2 ∧
              Hx2 ≤ N1.eval a * P * nY0 * nxY

end Need

/-- Helper: bound `|y'(x)|` on `[xZ, ∞)` from `g = e^{-c x²} y'`, `g → 0`, `g x = -∫_x^∞ g'`,
and `|g'(t)| ≤ Cfl * (1 + t) * e^{-c t²}` via `UC8Pinned.linear_gaussian_tail`. -/
private lemma deriv_linear_bound_of_flux {c xZ Cfl : ℝ} {y' g' : ℝ → ℝ}
    (hc : 0 < c) (hxZ : 0 < xZ) (hCfl : 0 ≤ Cfl)
    (hd : ∀ x ≥ xZ, HasDerivAt (fun t => Real.exp (-c * t ^ 2) * y' t) (g' x) x)
    (hg'_int : IntegrableOn g' (Ioi xZ))
    (hg'_le : ∀ y ≥ xZ, |g' y| ≤ Cfl * (1 + y) * Real.exp (-c * y ^ 2))
    (hlim : Tendsto (fun t => Real.exp (-c * t ^ 2) * y' t) atTop (𝓝 0)) :
    ∀ x ≥ xZ, |y' x| ≤ Cfl / (2 * c * xZ) * (1 + x) := by
  intro x hx
  have hx0 : 0 < x := lt_of_lt_of_le hxZ hx
  have hfl := flux_formula (x := x) (fun y hy => hd y (hx.trans hy))
    (hg'_int.mono_set (Ioi_subset_Ioi hx)) hlim
  have hmaj_int : IntegrableOn (fun y => Cfl * ((1 + y) * Real.exp (-c * y ^ 2))) (Ioi x) := by
    have h1 : (fun y : ℝ => Cfl * ((1 + y) * Real.exp (-c * y ^ 2))) =
        fun y => Cfl * (Real.exp (-c * y ^ 2) + y * Real.exp (-c * y ^ 2)) :=
      funext fun y => by ring
    rw [h1]
    exact ((integrable_exp_neg_mul_sq hc).integrableOn.add
      (integrable_mul_exp_neg_mul_sq hc).integrableOn).const_mul Cfl
  have hnorm : ‖∫ y in Ioi x, g' y‖ ≤ ∫ y in Ioi x, Cfl * ((1 + y) * Real.exp (-c * y ^ 2)) := by
    refine norm_integral_le_of_norm_le hmaj_int ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine ae_of_all _ fun y hy => ?_
    rw [Real.norm_eq_abs, ← mul_assoc]
    exact hg'_le y (hx.trans (mem_Ioi.mp hy).le)
  rw [integral_const_mul] at hnorm
  have htail := linear_gaussian_tail hc hx0
  have hexp_pos : 0 < Real.exp (-c * x ^ 2) := Real.exp_pos _
  have hlhs : ‖∫ y in Ioi x, g' y‖ = Real.exp (-c * x ^ 2) * |y' x| := by
    rw [Real.norm_eq_abs, ← abs_neg, ← hfl, abs_mul, abs_of_pos hexp_pos]
  rw [hlhs] at hnorm
  have h1 : Real.exp (-c * x ^ 2) * |y' x| ≤
      Real.exp (-c * x ^ 2) * (Cfl * (1 + x) / (2 * c * x)) := by
    calc Real.exp (-c * x ^ 2) * |y' x|
        ≤ Cfl * ∫ y in Ioi x, (1 + y) * Real.exp (-c * y ^ 2) := hnorm
      _ ≤ Cfl * (Real.exp (-c * x ^ 2) * (1 + x) / (2 * c * x)) :=
          mul_le_mul_of_nonneg_left htail hCfl
      _ = Real.exp (-c * x ^ 2) * (Cfl * (1 + x) / (2 * c * x)) := by ring
  have h2 := le_of_mul_le_mul_left h1 hexp_pos
  have h3 : Cfl * (1 + x) / (2 * c * x) ≤ Cfl * (1 + x) / (2 * c * xZ) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hx (by positivity))
  have h4 : Cfl * (1 + x) / (2 * c * xZ) = Cfl / (2 * c * xZ) * (1 + x) := by ring
  linarith

/-- Local elementary algebra lemma for `(uc8:Dbound)` (matching `EnergyDbound.dilation_bound_scalar`). -/
private lemma dilation_bound_scalar' {lam ν N₁ P X D G Y Y₀ R : ℝ} (hlam : 0 < lam) (hν : 0 < ν)
    (hN₁ : 0 ≤ N₁) (hP : 1 ≤ P) (hX : 0 ≤ X) (hD : 0 ≤ D) (hG : 0 ≤ G) (hY : 0 ≤ Y)
    (hY₀ : 0 ≤ Y₀) (hen2 : lam / 4 * X ^ 2 + ν * D ^ 2 ≤ G * X + Y ^ 2 + R)
    (hR : R ≤ N₁ * Y₀ ^ 2 + N₁ * P * Y₀ * X) :
    X + D ≤ (4 * (1 + N₁) / lam + 1 + √((1 + N₁) * (4 * (1 + N₁) / lam + 2) / ν)) *
      (G + Y + P * Y₀) := by
  set S := G + Y + P * Y₀ with hS
  set c := 4 * (1 + N₁) / lam with hc
  have hPY : Y₀ ≤ P * Y₀ := le_mul_of_one_le_left hY₀ hP
  have hS0 : 0 ≤ S := by positivity
  have hc0 : 0 ≤ c := by positivity
  have hGS : G ≤ S := by linarith
  have hYS : Y ≤ S := by linarith
  have hY₀S : Y₀ ≤ S := by linarith
  have hPY₀S : P * Y₀ ≤ S := by linarith
  have hrhs : G * X + Y ^ 2 + R ≤ (1 + N₁) * (S * X + S ^ 2) := by
    have h1 : G * X ≤ S * X := mul_le_mul_of_nonneg_right hGS hX
    have h2 : Y ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hY hYS 2
    have h3 : N₁ * Y₀ ^ 2 ≤ N₁ * S ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hY₀ hY₀S 2) hN₁
    have h4 : N₁ * P * Y₀ * X ≤ N₁ * (S * X) := by
      have : P * Y₀ * X ≤ S * X := mul_le_mul_of_nonneg_right hPY₀S hX
      calc N₁ * P * Y₀ * X = N₁ * (P * Y₀ * X) := by ring
        _ ≤ N₁ * (S * X) := mul_le_mul_of_nonneg_left this hN₁
    linarith
  have hνD : 0 ≤ ν * D ^ 2 := by positivity
  have hX2 : X ^ 2 ≤ c * (S * X + S ^ 2) := by
    have h : lam / 4 * X ^ 2 ≤ (1 + N₁) * (S * X + S ^ 2) := by linarith
    have e1 : 4 / lam * (lam / 4 * X ^ 2) = X ^ 2 * (lam / lam) := by ring
    rw [div_self hlam.ne', mul_one] at e1
    calc X ^ 2 = 4 / lam * (lam / 4 * X ^ 2) := e1.symm
      _ ≤ 4 / lam * ((1 + N₁) * (S * X + S ^ 2)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = c * (S * X + S ^ 2) := by rw [hc]; ring
  have hXb : X ≤ (c + 1) * S := by
    by_contra hcon
    push Not at hcon
    have hpos : 0 < X - c * S := by linarith
    have h1 : (c + 1) * S * (X - c * S) < X * (X - c * S) :=
      mul_lt_mul_of_pos_right hcon hpos
    have h2 : (c + 1) * S * S ≤ (c + 1) * S * (X - c * S) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith [sq_nonneg S]
  have hD2 : D ^ 2 ≤ (1 + N₁) * (c + 2) / ν * S ^ 2 := by
    have h1 : S * X ≤ S * ((c + 1) * S) := mul_le_mul_of_nonneg_left hXb hS0
    have h2 : ν * D ^ 2 ≤ (1 + N₁) * (c + 2) * S ^ 2 := by
      have h3 : (1 + N₁) * (S * X + S ^ 2) ≤ (1 + N₁) * (S * ((c + 1) * S) + S ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h4 : 0 ≤ lam / 4 * X ^ 2 := by positivity
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hν]
    linarith
  have hDb : D ≤ √((1 + N₁) * (c + 2) / ν) * S := by
    have h0 : 0 ≤ (1 + N₁) * (c + 2) / ν := by positivity
    rw [← Real.sqrt_sq hS0, ← Real.sqrt_mul h0]
    exact (Real.le_sqrt hD (by positivity)).mpr hD2
  linarith

/-- Opaque algebraic step for `(uc8:Dbound)` in `rc9_Qfree_of`, keeping `linarith`/`whnf`
completely decoupled from `ouRep` / `x2Norm` definitions. -/
private lemma qfree_Dbound_step {ν lam N1 P nxY nDxY nY nY0 Gx G1x Hx2 : ℝ}
    (hν1 : 2 / 3 ≤ ν) (hlam : 9 / 10 ≤ lam) (hN1 : 0 ≤ N1) (hP : 1 ≤ P)
    (hnxY : 0 ≤ nxY) (hnDxY : 0 ≤ nDxY) (hnY : 0 ≤ nY) (hnY0 : 0 ≤ nY0) (hGx : 0 ≤ Gx)
    (hGx_le : Gx ≤ G1x)
    (hen2 : lam / 4 * nxY ^ 2 + ν * nDxY ^ 2 ≤ Gx * nxY + nY ^ 2 + N1 * nY0 ^ 2 + Hx2)
    (hHx2 : Hx2 ≤ N1 * P * nY0 * nxY) :
    nxY + nDxY ≤ (20 * (1 + N1)) * (G1x + nY + P * nY0) := by
  have hν0 : 0 < ν := by linarith
  have hlam0 : 0 < lam := by linarith
  have hdb := dilation_bound_scalar' (R := N1 * nY0 ^ 2 + Hx2) hlam0 hν0 hN1 hP hnxY hnDxY hGx hnY hnY0
    (by linarith) (by linarith)
  set M1 := 1 + N1
  have hM1 : 1 ≤ M1 := by linarith
  have hc_le : 4 * M1 / lam ≤ 5 * M1 := by
    rw [div_le_iff₀ hlam0]; nlinarith
  have hrad_le : √(M1 * (4 * M1 / lam + 2) / ν) ≤ 4 * M1 := by
    have h1 : M1 * (4 * M1 / lam + 2) / ν ≤ (4 * M1) ^ 2 := by
      rw [div_le_iff₀ hν0]
      have h2 : M1 * (4 * M1 / lam + 2) ≤ M1 * (7 * M1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith [sq_nonneg M1]
    calc √(M1 * (4 * M1 / lam + 2) / ν) ≤ √((4 * M1) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 4 * M1 := Real.sqrt_sq (by linarith)
  have hpref : 4 * M1 / lam + 1 + √(M1 * (4 * M1 / lam + 2) / ν) ≤ 20 * M1 := by linarith
  have hsum_nn : 0 ≤ Gx + nY + P * nY0 := by positivity
  calc nxY + nDxY
      ≤ (4 * M1 / lam + 1 + √(M1 * (4 * M1 / lam + 2) / ν)) * (Gx + nY + P * nY0) := hdb
    _ ≤ (20 * M1) * (Gx + nY + P * nY0) := mul_le_mul_of_nonneg_right hpref hsum_nn
    _ ≤ (20 * M1) * (G1x + nY + P * nY0) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private lemma x2Norm_mul_x_le_one_add {a : ℝ} {gu gv : ℝ → ℝ}
    (hg_int : IntegrableOn (fun x => (1 + x) ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x) (Ioi 0)) :
    x2Norm a (fun x => x * gu x) (fun x => x * gv x) ≤
      x2Norm a (fun x => (1 + x) * gu x) (fun x => (1 + x) * gv x) := by
  unfold x2Norm
  apply Real.sqrt_le_sqrt
  have hint_1x : IntegrableOn (fun x => (((1 + x) * gu x) ^ 2 + ((1 + x) * gv x) ^ 2) * gw a x) (Ioi 0) :=
    hg_int.congr_fun (fun x _ => by ring) measurableSet_Ioi
  have hint_x : IntegrableOn (fun x => ((x * gu x) ^ 2 + (x * gv x) ^ 2) * gw a x) (Ioi 0) := by
    refine Integrable.mono' hint_1x ?_ ?_
    · have h1 := hg_int.aestronglyMeasurable
      have hmeas : AEStronglyMeasurable (fun x : ℝ => (x / (1 + x)) ^ 2) (volume.restrict (Ioi 0)) :=
        ((continuousOn_id.div (continuousOn_const.add continuousOn_id)
          (fun x hx => ne_of_gt (add_pos one_pos (mem_Ioi.mp hx)))).pow 2).aestronglyMeasurable
            measurableSet_Ioi
      refine (hmeas.mul h1).congr ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
      refine ae_of_all _ fun x hx => ?_
      have h1x : 1 + x ≠ 0 := by linarith [mem_Ioi.mp hx]
      simp only [Pi.mul_apply]
      field_simp [h1x]
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine ae_of_all _ fun x hx => ?_
      have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity [gw_pos a x])]
      have hsq : x ^ 2 ≤ (1 + x) ^ 2 := pow_le_pow_left₀ hx0 (by linarith) 2
      have hgg : 0 ≤ (gu x ^ 2 + gv x ^ 2) * gw a x := mul_nonneg (by positivity) (gw_pos a x).le
      calc ((x * gu x) ^ 2 + (x * gv x) ^ 2) * gw a x
          = x ^ 2 * ((gu x ^ 2 + gv x ^ 2) * gw a x) := by ring
        _ ≤ (1 + x) ^ 2 * ((gu x ^ 2 + gv x ^ 2) * gw a x) := mul_le_mul_of_nonneg_right hsq hgg
        _ = (((1 + x) * gu x) ^ 2 + ((1 + x) * gv x) ^ 2) * gw a x := by ring
  refine setIntegral_mono_on hint_x hint_1x measurableSet_Ioi fun x hx => ?_
  have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
  have hsq : x ^ 2 ≤ (1 + x) ^ 2 := pow_le_pow_left₀ hx0 (by linarith) 2
  have hgg : 0 ≤ (gu x ^ 2 + gv x ^ 2) * gw a x := mul_nonneg (by positivity) (gw_pos a x).le
  calc ((x * gu x) ^ 2 + (x * gv x) ^ 2) * gw a x
      = x ^ 2 * ((gu x ^ 2 + gv x ^ 2) * gw a x) := by ring
    _ ≤ (1 + x) ^ 2 * ((gu x ^ 2 + gv x ^ 2) * gw a x) := mul_le_mul_of_nonneg_right hsq hgg
    _ = (((1 + x) * gu x) ^ 2 + ((1 + x) * gv x) ^ 2) * gw a x := by ring

/-- Private helper for Part (i) of `rc9_Qfree_of` (`QualHypQ` from `ε`-weighted hot barrier
system + vanishing flux), keeping elaboration decoupled from Part (ii). -/
private lemma qfree_qual_of_barrier {ν a : ℝ} {u v : ℝ → ℝ}
    (hν0 : 0 < ν) (hν2 : ν < 1) (ha0 : 0 < a)
    (hIn : ∃ (xZ : ℝ), 0 < xZ ∧
      ContinuousOn u (Icc 0 xZ) ∧ ContinuousOn v (Icc 0 xZ) ∧
      ContinuousOn (deriv u) (Icc 0 xZ) ∧ ContinuousOn (deriv v) (Icc 0 xZ) ∧
      (∃ u0 D0 εh δ K : ℝ, 0 ≤ εh ∧ 0 ≤ K ∧ 0 ≤ D0 ∧ δ ≤ 1 / 2 ∧
        εh * (2 * K + 1) ≤ 1 / 2 ∧ 8 * εh * K ≤ 2 ∧
        ∀ ε > 0, ∃ Muε MDε : ℝ, 0 ≤ Muε ∧ 0 ≤ MDε ∧
          Muε ≤ u0 + εh * (MDε + Muε) ∧ MDε ≤ D0 + K * Muε + δ * MDε ∧
          ∀ x ≥ xZ,
            |u x| ≤ Muε * (1 + x + ε * Real.exp (3 / 8 * a * x ^ 2)) ∧
            |u x + v x| ≤ MDε * (1 + x + ε * Real.exp (3 / 8 * a * x ^ 2))) ∧
      (∃ (gu_fl gD_fl : ℝ → ℝ) (Cfl : ℝ), 0 ≤ Cfl ∧
        (∀ x ≥ xZ, HasDerivAt (fun t => gwNu a ν t * deriv u t) (gu_fl x) x) ∧
        IntegrableOn gu_fl (Ioi xZ) ∧
        (∀ y ≥ xZ, |gu_fl y| ≤ Cfl * (1 + y) * gwNu a ν y) ∧
        IntegrableOn (fun y => (gwNu a ν y * deriv u y) ^ 2 * (gw a y / gwNu a ν y ^ 2)) (Ioi xZ) ∧
        (∀ x ≥ xZ, HasDerivAt (fun t => gw a t * (deriv u t + deriv v t)) (gD_fl x) x) ∧
        IntegrableOn gD_fl (Ioi xZ) ∧
        (∀ y ≥ xZ, |gD_fl y| ≤ Cfl * (1 + y) * gw a y) ∧
        IntegrableOn (fun y => (gw a y * (deriv u y + deriv v y)) ^ 2 * (1 / gw a y)) (Ioi xZ))) :
    ∃ Cq : ℝ, ∀ x ≥ 0, |u x| + |v x| + |deriv u x| + |deriv v x| ≤ Cq * (1 + x) := by
  obtain ⟨xZ, hxZ, hcu, hcv, hcu', hcv',
    ⟨u0, D0, εh, δ, K, hεh, hK, hD0, hδ, hεK, hεK', hEps⟩,
    ⟨gu_fl, gD_fl, Cfl, hCfl, hdu, hgu_int, hgu_le, hu_sq, hdD, hgD_int, hgD_le, hD_sq⟩⟩ := hIn
  set u' := deriv u
  set v' := deriv v
  set Dt := fun x => u x + v x
  set Dt' := fun x => u' x + v' x
  set Cu := max (2 * u0 + 4 * εh * D0) 0
  set CD := max (4 * D0 + 4 * K * u0) 0
  have hu_hot : ∀ x ≥ xZ, |u x| ≤ Cu * (1 + x) := by
    intro x hx
    refine eps_weight_limit (w := Real.exp (3 / 8 * a * x ^ 2)) (le_max_right _ _)
      (Real.exp_pos _).le fun ε hε => ?_
    obtain ⟨Muε, MDε, hMuε, hMDε, h1, h2, hbd⟩ := hEps ε hε
    obtain ⟨hMu_le, _⟩ := pinned_hot_system hMuε hMDε hεh hK hD0 hδ hεK hεK' h1 h2
    have hMu_Cu : Muε ≤ Cu := hMu_le.trans (le_max_left _ _)
    exact (hbd x hx).1.trans (mul_le_mul_of_nonneg_right hMu_Cu
      (by have : 0 < x := lt_of_lt_of_le hxZ hx; positivity))
  have hD_hot : ∀ x ≥ xZ, |Dt x| ≤ CD * (1 + x) := by
    intro x hx
    refine eps_weight_limit (w := Real.exp (3 / 8 * a * x ^ 2)) (le_max_right _ _)
      (Real.exp_pos _).le fun ε hε => ?_
    obtain ⟨Muε, MDε, hMuε, hMDε, h1, h2, hbd⟩ := hEps ε hε
    obtain ⟨_, hMD_le⟩ := pinned_hot_system hMuε hMDε hεh hK hD0 hδ hεK hεK' h1 h2
    have hMD_CD : MDε ≤ CD := hMD_le.trans (le_max_left _ _)
    exact (hbd x hx).2.trans (mul_le_mul_of_nonneg_right hMD_CD
      (by have : 0 < x := lt_of_lt_of_le hxZ hx; positivity))
  have hlim_u : Tendsto (fun t => gwNu a ν t * u' t) atTop (𝓝 0) := by
    refine flux_vanishes (fun x hx => hdu x (mem_Ioi.mp hx).le) hgu_int hu_sq fun x _ => ?_
    rw [one_le_div (sq_pos_of_pos (gwNu_pos' a ν x))]
    unfold gw gwNu
    rw [sq, ← Real.exp_add, Real.exp_le_exp]
    have h1 : 1 ≤ 1 / ν := (one_le_div hν0).mpr hν2.le
    have hax2 : 0 ≤ a * x ^ 2 := mul_nonneg ha0.le (sq_nonneg x)
    have h2 : a * x ^ 2 ≤ a * x ^ 2 * (1 / ν) := le_mul_of_one_le_right hax2 h1
    have e1 : -(a / ν * x ^ 2 / 2) + -(a / ν * x ^ 2 / 2) = -(a * x ^ 2 * (1 / ν)) := by ring
    have e2 : -(a * x ^ 2 / 2) = -(a * x ^ 2) / 2 := by ring
    linarith
  have hlim_D : Tendsto (fun t => gw a t * Dt' t) atTop (𝓝 0) := by
    refine flux_vanishes (fun x hx => hdD x (mem_Ioi.mp hx).le) hgD_int hD_sq fun x _ => ?_
    rw [one_le_div (gw_pos a x)]
    exact gw_le_one_of_nonneg ha0.le x
  have hgwNu_exp : ∀ t, gwNu a ν t = Real.exp (-(a / (2 * ν)) * t ^ 2) := fun t => by
    unfold gwNu; congr 1; ring
  have hgw_exp : ∀ t, gw a t = Real.exp (-(a / 2) * t ^ 2) := fun t => by
    unfold gw; congr 1; ring
  have hu'_hot : ∀ x ≥ xZ, |u' x| ≤ Cfl / (2 * (a / (2 * ν)) * xZ) * (1 + x) :=
    deriv_linear_bound_of_flux (by positivity : 0 < a / (2 * ν)) hxZ hCfl
      (fun x hx => by simp_rw [← hgwNu_exp]; exact hdu x hx) hgu_int
      (fun y hy => by rw [← hgwNu_exp]; exact hgu_le y hy)
      (by simp_rw [← hgwNu_exp]; exact hlim_u)
  have hD'_hot : ∀ x ≥ xZ, |Dt' x| ≤ Cfl / (2 * (a / 2) * xZ) * (1 + x) :=
    deriv_linear_bound_of_flux (by positivity : 0 < a / 2) hxZ hCfl
      (fun x hx => by simp_rw [← hgw_exp]; exact hdD x hx) hgD_int
      (fun y hy => by rw [← hgw_exp]; exact hgD_le y hy)
      (by simp_rw [← hgw_exp]; exact hlim_D)
  obtain ⟨Mu0, hMu0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := xZ)).exists_bound_of_continuousOn hcu
  obtain ⟨Mv0, hMv0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := xZ)).exists_bound_of_continuousOn hcv
  obtain ⟨Mu'0, hMu'0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := xZ)).exists_bound_of_continuousOn hcu'
  obtain ⟨Mv'0, hMv'0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := xZ)).exists_bound_of_continuousOn hcv'
  set C0 := |Mu0| + |Mv0| + |Mu'0| + |Mv'0|
  set C_hot := 2 * Cu + CD + 2 * (Cfl / (2 * (a / (2 * ν)) * xZ)) + Cfl / (2 * (a / 2) * xZ)
  refine ⟨max C0 C_hot, fun x hx => ?_⟩
  rcases le_total x xZ with hx_le | hx_ge
  · have h1 := (hMu0 x ⟨hx, hx_le⟩).trans (le_abs_self _)
    have h2 := (hMv0 x ⟨hx, hx_le⟩).trans (le_abs_self _)
    have h3 := (hMu'0 x ⟨hx, hx_le⟩).trans (le_abs_self _)
    have h4 := (hMv'0 x ⟨hx, hx_le⟩).trans (le_abs_self _)
    simp only [Real.norm_eq_abs] at h1 h2 h3 h4
    have hC0_nn : 0 ≤ C0 := by positivity
    calc |u x| + |v x| + |u' x| + |v' x| ≤ C0 := by linarith
      _ ≤ C0 * (1 + x) := le_mul_of_one_le_right hC0_nn (by linarith)
      _ ≤ max C0 C_hot * (1 + x) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  · have h1 := hu_hot x hx_ge
    have h2 := hD_hot x hx_ge
    have hv_le : |v x| ≤ (Cu + CD) * (1 + x) := by
      have : v x = Dt x - u x := by simp [Dt]
      rw [this]
      calc |Dt x - u x| ≤ |Dt x| + |u x| := abs_sub _ _
        _ ≤ CD * (1 + x) + Cu * (1 + x) := add_le_add h2 h1
        _ = (Cu + CD) * (1 + x) := by ring
    have h3 := hu'_hot x hx_ge
    have h4 := hD'_hot x hx_ge
    have hv'_le : |v' x| ≤ (Cfl / (2 * (a / (2 * ν)) * xZ) + Cfl / (2 * (a / 2) * xZ)) * (1 + x) := by
      have : v' x = Dt' x - u' x := by simp [Dt']
      rw [this]
      calc |Dt' x - u' x| ≤ |Dt' x| + |u' x| := abs_sub _ _
        _ ≤ Cfl / (2 * (a / 2) * xZ) * (1 + x) + Cfl / (2 * (a / (2 * ν)) * xZ) * (1 + x) :=
          add_le_add h4 h3
        _ = _ := by ring
    calc |u x| + |v x| + |u' x| + |v' x| ≤ C_hot * (1 + x) := by linarith
      _ ≤ max C0 C_hot * (1 + x) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)

set_option maxHeartbeats 1200000 in
/-- **Proposition `rc9:Qfree` (#61, paper line 29278)**, proved using `RC9Frames.eps_weight_limit`,
`RC9Frames.flux_vanishes`, `RC9Frames.flux_formula`, `UC8Pinned.pinned_hot_system`,
`UC8Pinned.linear_gaussian_tail`, `dilation_bound_scalar'`, `ColdDepthFacts`, and
`Need.QfreeInputs`. -/
theorem rc9_Qfree_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (hIn : Need.QfreeInputs PF) :
    rc9_Qfree_statement' PF := by
  intro hν1 hν2 Np ch Cf cf ηh hch hCf hcf
  have hν0 : 0 < ν := by linarith
  have hν_mem : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith, hν2.le⟩
  obtain ⟨Mstar, hMstar, hIn'⟩ := hIn hν1 hν2 Np ch Cf cf ηh hch hCf hcf
  obtain ⟨βCF, hCF⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  refine ⟨Mstar, hMstar, fun C hCM => ?_⟩
  obtain ⟨N1, β1, hβ1_min, hInC⟩ := hIn' C hCM
  let N : PosPoly :=
    (PosPoly.const 20 (by norm_num)).mul ((PosPoly.const 1 one_pos).add N1)
  refine ⟨N, max β1 βCF, hβ1_min.trans (le_max_left _ _), fun β hβ hβs hH => ?_⟩
  have CF := hCF β ((le_max_right _ _).trans hβs) ν hν_mem
  obtain ⟨hUnst, hEn⟩ := hInC β hβ ((le_max_left _ _).trans hβs) hH
  have ha50 : 50000 ≤ refA ν β := CF.ha
  have ha1 : 1 ≤ refA ν β := by linarith
  have ha0 : 0 < refA ν β := by linarith
  have hPb : 10 ^ 8 ≤ refP ν β := CF.hPb
  have hP1 : 1 ≤ refP ν β := by linarith
  dsimp only
  refine ⟨fun j hj => qfree_qual_of_barrier hν0 hν2 ha0 (hUnst j hj), ?_⟩
  intro lam Y hlam hg_int
  obtain ⟨hen1, hen2, hHx2⟩ := hEn lam Y hlam hg_int
  have hNeq : N.eval (refA ν β) = 20 * (1 + N1.eval (refA ν β)) := by
    simp only [N, PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]
  have hN1_nn : 0 ≤ N1.eval (refA ν β) := N1.eval_nonneg ha0.le
  have hN_ge_N1 : N1.eval (refA ν β) ≤ N.eval (refA ν β) := by linarith
  dsimp only at hen1 hen2 hHx2 ⊢
  refine ⟨?_, ?_, ?_⟩
  · have hadd := mul_le_mul_of_nonneg_right hN_ge_N1
      (sq_nonneg (y0FnNorm (refA ν β) (refP ν β) C.M (profEvalE ν β)
        (fun x => (ouRep (PF.coupled β hβ).ha (Y : H2Space (refA ν β)).1 |x|).re)
        (fun x => (ouRep (PF.coupled β hβ).ha (Y : H2Space (refA ν β)).2 |x|).re)))
    linarith [hen1, hadd]
  · have hadd := mul_le_mul_of_nonneg_right hN_ge_N1
      (sq_nonneg (y0FnNorm (refA ν β) (refP ν β) C.M (profEvalE ν β)
        (fun x => (ouRep (PF.coupled β hβ).ha (Y : H2Space (refA ν β)).1 |x|).re)
        (fun x => (ouRep (PF.coupled β hβ).ha (Y : H2Space (refA ν β)).2 |x|).re)))
    linarith [hen2, hadd]
  · rw [hNeq]
    have hD_eq : x2Norm (refA ν β)
          (dilOp fun x => (ouRep (PF.coupled β hβ).ha (Y : H2Space (refA ν β)).1 |x|).re)
          (dilOp fun x => (ouRep (PF.coupled β hβ).ha (Y : H2Space (refA ν β)).2 |x|).re) =
        x2Norm (refA ν β)
          (fun x => x * deriv (fun x => (ouRep (PF.coupled β hβ).ha (Y : H2Space (refA ν β)).1 |x|).re) x)
          (fun x => x * deriv (fun x => (ouRep (PF.coupled β hβ).ha (Y : H2Space (refA ν β)).2 |x|).re) x) := by
      unfold x2Norm dilOp
      congr 1; apply setIntegral_congr_fun measurableSet_Ioi; intro x _; ring
    rw [hD_eq]
    exact qfree_Dbound_step hν1 (by linarith) hN1_nn hP1
      (x2Norm_nonneg _ _ _) (x2Norm_nonneg _ _ _) (x2Norm_nonneg _ _ _)
      (y0FnNorm_nonneg ha0 _ _ _ _ _) (x2Norm_nonneg _ _ _)
      (x2Norm_mul_x_le_one_add hg_int) hen2 hHx2

/-! ### 3. Proposition `rc9:frames` (#62, paper line 29335) -/

namespace Need

/-- Uncounted internal bounds from the proof of `uc8:pinned` (Steps 1, 2, 4' at cut `Kcut`),
`uc8:stripderivative`, and geometric column bounds (`hotfuelv5:derivatives`, `geomprepv4:hotprofile`,
`geomprepv4:hotDFfuel`, and the cold ODE flux bounds for `φ_j, χ_j, F_a`), cited in the proof of
Proposition `rc9:frames` (paper lines 29349–29397). -/
def FrameAuxInputs {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) : Prop :=
  2 / 3 ≤ ν → ν < 1 →
  ∀ (Np : PosPoly) (ch Cf cf ηh Htarget : ℝ),
    0 < ch → 0 < Cf → 0 < cf → 0 ≤ Htarget →
    ∃ Kstar : ℝ, 0 < Kstar ∧
      ∀ (C : CutsData) (Kcut : ℝ), C.H ≤ Htarget → Kstar ≤ Kcut → Kcut + 1 ≤ C.K →
        ∃ (Nf : PosPoly) (βstar : ℝ), βmin ≤ βstar ∧
          ∀ β (hβ : βmin ≤ β), βstar ≤ β →
            ProfileHypH1_H9 ν β C Np ch Cf cf ηh →
            let a := refA ν β
            let P := refP ν β
            let μ := refMu ν β
            let S := PF.five β hβ
            let Z := Kcut * Real.log P
            let xc := cutPoint (-Kcut) P
            let xZ := cutPoint Kcut P
            ∀ j ∈ frameModes, QualHypQ S j →
              let cj := S.pinCoeff j
              let ϖj := frameVarpi ν β (S.eig j) Np
              -- Regularity on `[0, ∞)`
              (∀ x ≥ 0, DifferentiableAt ℝ (S.chiU j) x ∧ DifferentiableAt ℝ (S.chiV j) x) ∧
              -- (a) Hot side from Steps 2 & 4' of `uc8:pinned` + `F_a` hot bounds
              (∀ x ≥ xZ,
                |S.chiV j x| + |deriv (S.chiV j) x| ≤ Nf.eval a * ϖj * |cj| * (1 + x) ∧
                |S.chiU j x| + |deriv (S.chiU j) x| ≤ P ^ (-Htarget) * |cj| * (1 + x) ^ 3) ∧
              -- (b) Strip values on `|η| ≤ Z` (`uc8:pin1` at `Kcut + 1`) + `uc8:stripderivative`
              (∀ x ≥ 0, |etaCoord P x| ≤ Z →
                |S.chiU j x| + |S.chiV j x| +
                  P⁻¹ * (|deriv (S.chiU j) x| + |deriv (S.chiV j) x|) ≤
                    Nf.eval a * ϖj * |cj|) ∧
              -- (c1) Crude cold values (`Step 1` of `uc8:pinned` + `(H8)–(H9)`)
              (∀ x ∈ Icc 0 xc, |S.chiU j x| + |S.chiV j x| ≤ Nf.eval a * P * |cj|) ∧
              -- (c2) Edge-layer flux ODE `(rc9:chiu)–(rc9:chiv)` on `[0, xc]` (`edge_flux_bound`)
              (∃ Fu Fv : ℝ → ℝ, Continuous Fu ∧ Continuous Fv ∧
                (∀ t, HasDerivAt (fun s => gwNu a ν s * deriv (S.chiU j) s) (gwNu a ν t * Fu t / ν) t) ∧
                (∀ t, HasDerivAt (fun s => gw a s * deriv (S.chiV j) s) (gw a t * Fv t / 1) t) ∧
                (∀ t ∈ Icc 0 xc,
                  |Fu t| ≤ Nf.eval a * ϖj * P * |cj| ∧ |Fv t| ≤ Nf.eval a * ϖj * P * |cj|)) ∧
              -- (c3) Weighted cold gradients from integrated `φ_j` & geometric `F_a` flux formulas
              (∀ x ∈ Icc 0 xc,
                gwNu a ν x * |deriv (S.chiU j) x| ≤ Nf.eval a * ϖj * |cj| * μ * P ∧
                gw a x * |deriv (S.chiV j) x| ≤ Nf.eval a * ϖj * |cj|)

end Need

set_option maxHeartbeats 1200000 in
/-- Helper: **Proposition `rc9:frames` (#62)** given `rc9_Qfree_statement' PF` and
`Need.FrameAuxInputs PF`. -/
theorem rc9_frames_of_Qfree {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (hQfree : rc9_Qfree_statement' PF)
    (hAux : Need.FrameAuxInputs PF) :
    rc9_frames_statement' PF := by
  intro hν1 hν2 Np ch Cf cf ηh Htarget hch hCf hcf hH
  have hν_mem : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  obtain ⟨Mstar, hMstar, hQfM⟩ := hQfree hν1 hν2 Np ch Cf cf ηh hch hCf hcf
  obtain ⟨Kaux, hKaux, hAuxK⟩ := hAux hν1 hν2 Np ch Cf cf ηh Htarget hch hCf hcf hH
  obtain ⟨βCF, hCF⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  set Mq : ℝ := max 149 Mstar
  have hMq149 : 149 ≤ Mq := le_max_left _ _
  have hMqMstar : Mstar ≤ Mq := le_max_right _ _
  set Kneed : ℝ := max 1200 (4 * (Mq + 1) + 3 * |innerC0| + 1)
  set Kstar : ℝ := max Kneed Kaux
  have hKstar_pos : 0 < Kstar := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨Kstar, hKstar_pos, fun C Kcut hCH hKcut hKcut1 => ?_⟩
  have hKneed_le : Kneed ≤ Kcut := (le_max_left _ _).trans hKcut
  have hK1200 : 1200 ≤ Kcut := (le_max_left _ _).trans hKneed_le
  have hKaux_le : Kaux ≤ Kcut := (le_max_right _ _).trans hKcut
  have hCK_ge : Kneed ≤ C.K := by linarith
  -- Obtain `QualHypQ` for all unstable modes via `rc9:Qfree` at `CQ` with `CQ.K = C.K, CQ.M = Mq`
  let CQ : CutsData := cutsDataWithKM C.K Mq hMq149 hCK_ge
  obtain ⟨_Nqf, βqf, hβqf_min, hQf⟩ := hQfM CQ (by rw [cutsDataWithKM_M]; exact hMqMstar)
  -- Obtain `rc9:layer` at cut `Kcut`
  obtain ⟨N₂, _Ne, Nlay, Cconst, βlay, hN₂c, _hNec, hCconst, _hβlay1, hLay⟩ :=
    rc9_layer_proved' ν (cutsDataWithK Kcut hK1200) (by linarith) hν2
  obtain ⟨A_N2, _hA_N2_ge1, hA_N2⟩ := exists_four_log_posPoly_le N₂
  -- Obtain auxiliary frame bounds at `(C, Kcut)`
  obtain ⟨Nf, βaux, hβaux_min, hAux'⟩ := hAuxK C Kcut hCH hKaux_le hKcut1
  -- Combine polynomials: `N(a) = 3 * (2 + Cconst) * (1 + Nlay(a)) * (1 + Nf(a))`
  let N1 : PosPoly := (PosPoly.const 1 one_pos).add Nlay
  let N2 : PosPoly := (PosPoly.const 1 one_pos).add Nf
  let N : PosPoly := (PosPoly.const (3 * (2 + Cconst)) (by positivity)).mul (N1.mul N2)
  set A_cut : ℝ := max A_N2 (192 * (Kcut + |innerC0| + 1))
  set βstar : ℝ := max (max βqf βaux) (max (max βlay βCF) (Real.exp A_cut))
  have hβstar_min : βmin ≤ βstar := hβaux_min.trans ((le_max_right _ _).trans (le_max_left _ _))
  refine ⟨N, βstar, hβstar_min, fun β hβ hβs hH => ?_⟩
  have hβ_qf : βqf ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans hβs
  have hβ_aux : βaux ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hβs
  have hβ_lay : βlay ≤ β := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hβs
  have hβ_CF : βCF ≤ β := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hβs
  have hβ_Acut : Real.exp A_cut ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβs
  have CF := hCF β hβ_CF ν hν_mem
  have hH_CQ : ProfileHypH1_H9 ν β CQ Np ch Cf cf ηh :=
    profileHypH1_H9_of_K_eq (cutsDataWithKM_K C.K Mq hMq149 hCK_ge).symm hH
  have hQual_all := (hQf β hβ hβ_qf hH_CQ).1
  have hAux_β := hAux' β hβ hβ_aux hH
  have hLay_β := hLay β hβ_lay
  rw [cutsDataWithK_K] at hLay_β
  obtain ⟨-, -, -, hUslope_f, hfxc1, hf_cold, hd_edge, hd_cold, -⟩ := hLay_β
  set a := refA ν β
  set P := refP ν β
  set μ := refMu ν β
  set S := PF.five β hβ
  set Z := Kcut * Real.log P
  set xc := cutPoint (-Kcut) P
  set xZ := cutPoint Kcut P
  set le_val := 4 * (a * ν⁻¹)⁻¹ * Real.log (N₂.eval a)
  set xe := xc - le_val
  set f := profF ν β
  set d := refDepth ν β
  have ha50 : 50000 ≤ a := CF.ha
  have ha0 : 0 < a := by linarith
  have hL1 : 1 ≤ ν⁻¹ := (one_le_inv₀ hν0).mpr hν2.le
  have hP_big : 10 ^ 8 ≤ P := CF.hPb
  have hP1 : 1 < P := by linarith
  have hP0 : 0 < P := by linarith
  have hlogP_pos : 0 < Real.log P := Real.log_pos hP1
  have hAcut_le : A_cut ≤ a := by
    have h1 : A_cut ≤ Real.log β := by
      have := Real.log_le_log (Real.exp_pos A_cut) hβ_Acut; rwa [Real.log_exp] at this
    exact h1.trans CF.hloga
  have hP_pow3 : a ^ 3 / 48 ≤ P := by
    have h1 := Real.pow_div_factorial_le_exp (a / 2) (by linarith) 3
    have h2 : (a / 2) ^ 3 / (Nat.factorial 3 : ℝ) = a ^ 3 / 48 := by norm_num [Nat.factorial]; ring
    have hexpP : Real.exp (a / 2) ≤ P := CF.hexpP
    linarith
  have hlogP_le : Real.log P ≤ 2 * a := by
    have h1 : P ≤ Real.exp (2 * a) := by
      have hβ0 : 0 < β := by linarith [CF.hβ]
      have hPβa : P ≤ 2 * β * a := CF.hPβa
      have hβ_exp : β ≤ Real.exp a := by
        have := Real.exp_le_exp.mpr CF.hloga
        rwa [Real.exp_log hβ0] at this
      have h2a_exp : 2 * a ≤ Real.exp a := by
        have h2 := Real.add_one_le_exp (a / 2)
        have h3 : Real.exp (a / 2) * Real.exp (a / 2) = Real.exp a := by rw [← Real.exp_add]; congr 1; ring
        nlinarith
      have h4 : Real.exp a * Real.exp a = Real.exp (2 * a) := by rw [← Real.exp_add]; congr 1; ring
      have h5 : (2 * a) * β ≤ Real.exp a * Real.exp a :=
        mul_le_mul h2a_exp hβ_exp hβ0.le (Real.exp_pos a).le
      linarith
    have := Real.log_le_log hP0 h1; rwa [Real.log_exp] at this
  have hKP_small : 4 * (Kcut * Real.log P + |innerC0|) ≤ P := by
    have h1 : 192 * (Kcut + |innerC0| + 1) ≤ a := (le_max_right _ _).trans hAcut_le
    have h2 : 4 * (Kcut * Real.log P + |innerC0|) ≤ 8 * (Kcut + |innerC0| + 1) * a := by
      have hK_nn : 0 ≤ Kcut := by linarith
      have : Kcut * Real.log P ≤ Kcut * (2 * a) := mul_le_mul_of_nonneg_left hlogP_le hK_nn
      nlinarith [abs_nonneg innerC0]
    have h3 : 8 * (Kcut + |innerC0| + 1) * a ≤ a ^ 3 / 48 := by
      have : 384 * (Kcut + |innerC0| + 1) ≤ a ^ 2 := by nlinarith
      nlinarith
    linarith
  have hle_nn : 0 ≤ le_val := by
    have hN2_ge1 : 1 ≤ N₂.eval a := by linarith [N₂.eval_ge_const ha0.le]
    have : 0 ≤ Real.log (N₂.eval a) := Real.log_nonneg hN2_ge1
    unfold le_val; positivity
  have hle_le14 : le_val ≤ 1 / 4 := by
    have h1 : 4 * Real.log (N₂.eval a) ≤ a / 4 := hA_N2 a ((le_max_left _ _).trans hAcut_le)
    have haL : a ≤ a * ν⁻¹ := le_mul_of_one_le_right ha0.le hL1
    have h2 : le_val = (4 * Real.log (N₂.eval a)) / (a * ν⁻¹) := by unfold le_val; ring
    rw [h2, div_le_iff₀ (by positivity)]
    nlinarith
  have hxe_le_xc : xe ≤ xc := by unfold xe; linarith
  have hxc_ge34 : 3 / 4 ≤ xc := by
    show 3 / 4 ≤ cutPoint (-Kcut) P
    unfold cutPoint
    have h1 : -(Kcut * Real.log P + |innerC0|) ≤ -Kcut * Real.log P - innerC0 := by
      linarith [le_abs_self innerC0]
    have h2 : -(P / 4) ≤ -Kcut * Real.log P - innerC0 := by linarith
    have h3 : -(1 / 4 : ℝ) ≤ (-Kcut * Real.log P - innerC0) / P := by
      rw [le_div_iff₀ hP0]; linarith
    linarith
  have hxe_ge12 : 1 / 2 ≤ xe := by unfold xe; linarith
  have hxc_lt1 : xc < 1 := by
    show cutPoint (-Kcut) P < 1
    unfold cutPoint
    have hc0 : -innerC0 ≤ 5 / 4 := by linarith [innerC0_bounds.1]
    have hlogP1 : 1 ≤ Real.log P := by
      have h1 : Real.exp 1 ≤ P := by linarith [Real.exp_one_lt_d9]
      have := Real.log_le_log (Real.exp_pos 1) h1
      rwa [Real.log_exp] at this
    have hnum : -Kcut * Real.log P - innerC0 < 0 := by nlinarith
    have : (-Kcut * Real.log P - innerC0) / P < 0 := div_neg_of_neg_of_pos hnum hP0
    linarith
  have hxc_pos : 0 < xc := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (hxe_ge12.trans hxe_le_xc)
  have hNlay_nn : 0 ≤ Nlay.eval a := Nlay.eval_nonneg ha0.le
  have hNf_nn : 0 ≤ Nf.eval a := Nf.eval_nonneg ha0.le
  have hN1_eq : N1.eval a = 1 + Nlay.eval a := by simp only [N1, PosPoly.eval_add, PosPoly.eval_const]
  have hN2_eq : N2.eval a = 1 + Nf.eval a := by simp only [N2, PosPoly.eval_add, PosPoly.eval_const]
  have hN_eq : N.eval a = 3 * (2 + Cconst) * (1 + Nlay.eval a) * (1 + Nf.eval a) := by
    simp only [N, PosPoly.eval_mul, PosPoly.eval_const, hN1_eq, hN2_eq]; ring
  have hN_ge_Nf : Nf.eval a ≤ N.eval a := by
    rw [hN_eq]
    have h1 : 1 ≤ 3 * (2 + Cconst) * (1 + Nlay.eval a) := by nlinarith
    have h2 : Nf.eval a ≤ (3 * (2 + Cconst) * (1 + Nlay.eval a)) * Nf.eval a := le_mul_of_one_le_left hNf_nn h1
    have h0 : 0 ≤ 3 * (2 + Cconst) * (1 + Nlay.eval a) := by positivity
    linarith
  have hN_ge_3N1Nf : 3 * (2 + Cconst) * (1 + Nlay.eval a) * Nf.eval a ≤ N.eval a := by
    rw [hN_eq]
    have h0 : 0 ≤ 3 * (2 + Cconst) * (1 + Nlay.eval a) := by positivity
    linarith
  have hN_ge_NlayNf : Nlay.eval a * Nf.eval a ≤ N.eval a := by
    rw [hN_eq]
    have h1 : 1 ≤ 3 * (2 + Cconst) := by linarith
    have h2 : Nlay.eval a * Nf.eval a ≤ (1 + Nlay.eval a) * (1 + Nf.eval a) := by
      have := mul_le_mul (show Nlay.eval a ≤ 1 + Nlay.eval a by linarith)
        (show Nf.eval a ≤ 1 + Nf.eval a by linarith) hNf_nn (by linarith)
      exact this
    have h3 : (1 + Nlay.eval a) * (1 + Nf.eval a) ≤ 3 * (2 + Cconst) * ((1 + Nlay.eval a) * (1 + Nf.eval a)) :=
      le_mul_of_one_le_left (by positivity) h1
    linarith
  -- From `(H1)`, `1 ≤ Np(a) * P`
  have hNpP_ge1 : 1 ≤ Np.eval a * P := by
    have hH1 := hH.1.1
    have hgw1 : gw a 1 ≤ 1 := gw_le_one_of_nonneg ha0.le 1
    have h1 : (Np.eval a)⁻¹ ≤ P := hH1.trans (mul_le_of_le_one_right hP0.le hgw1)
    have hNp0 : 0 < Np.eval a := Np.eval_pos ha0.le
    calc (1 : ℝ) = Np.eval a * (Np.eval a)⁻¹ := (mul_inv_cancel₀ hNp0.ne').symm
      _ ≤ Np.eval a * P := mul_le_mul_of_nonneg_left h1 hNp0.le
  dsimp only
  intro j hj
  have hj_unst : j ∈ unstableModes := by
    simp only [frameModes, unstableModes, Finset.mem_insert, Finset.mem_singleton] at hj ⊢
    rcases hj with rfl | rfl <;> simp
  have hQj : QualHypQ S j := hQual_all j hj_unst
  obtain ⟨hDiff, hHot, hStrip, hColdCrude, ⟨Fu, Fv, hFu_c, hFv_c, hGu, hGv, hFbd⟩, hColdGrad⟩ :=
    hAux_β j hj hQj
  set cj := S.pinCoeff j
  set ϖj := frameVarpi ν β (S.eig j) Np
  set θj := N.eval a * ϖj * |cj|
  have hϖ_ge1 : 1 ≤ ϖj := by
    unfold ϖj frameVarpi
    apply Real.one_le_rpow hNpP_ge1
    apply mul_nonneg (inv_nonneg.mpr hν0.le)
    unfold frameDelta
    exact add_nonneg (le_max_left _ _) (div_nonneg (by norm_num) hlogP_pos.le)
  have hϖ_nn : 0 ≤ ϖj := by linarith
  have hθ_ge_Nf : Nf.eval a * ϖj * |cj| ≤ θj := by
    unfold θj
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN_ge_Nf hϖ_nn) (abs_nonneg cj)
  refine ⟨?_, ?_, ?_⟩
  · -- (a) Hot side `x ≥ xZ`
    intro x hx
    obtain ⟨hv, hu⟩ := hHot x hx
    exact ⟨hv.trans (mul_le_mul_of_nonneg_right hθ_ge_Nf (by
      have hxZ0 : 0 ≤ xZ := by
        show 0 ≤ cutPoint Kcut P
        unfold cutPoint
        have hlogP1 : 1 ≤ Real.log P := by
          have h1 : Real.exp 1 ≤ P := by linarith [Real.exp_one_lt_d9]
          have := Real.log_le_log (Real.exp_pos 1) h1
          rwa [Real.log_exp] at this
        have hc0 : innerC0 ≤ 5 / 4 := by linarith [innerC0_bounds.2]
        have hnum : 0 ≤ Kcut * Real.log P - innerC0 := by nlinarith
        have : 0 ≤ (Kcut * Real.log P - innerC0) / P := div_nonneg hnum hP0.le
        linarith
      linarith)), hu⟩
  · -- (b) Strip `x ≥ 0`, `|etaCoord P x| ≤ Z`
    intro x hx hη
    exact (hStrip x hx hη).trans hθ_ge_Nf
  · -- (c) Cold side `x ∈ [0, xc]`
    set A : ℝ := Nf.eval a * ϖj * |cj|
    have hA_nn : 0 ≤ A := by positivity
    -- Boundary values & derivatives at `x = xc` from strip bound (b)
    have hη_xc : |etaCoord P xc| ≤ Z := by
      rw [etaCoord_cutPoint hP0, neg_mul, abs_neg, abs_of_nonneg (by positivity)]
    have hSt_xc := hStrip xc hxc_pos.le hη_xc
    have hχu_xc : |S.chiU j xc| ≤ A := by
      have : 0 ≤ |S.chiV j xc| + P⁻¹ * (|deriv (S.chiU j) xc| + |deriv (S.chiV j) xc|) := by positivity
      linarith
    have hχv_xc : |S.chiV j xc| ≤ A := by
      have : 0 ≤ |S.chiU j xc| := abs_nonneg _
      have : 0 ≤ P⁻¹ * (|deriv (S.chiU j) xc| + |deriv (S.chiV j) xc|) := by positivity
      linarith
    have hχ'u_xc : |deriv (S.chiU j) xc| ≤ A * P := by
      have h1 : P⁻¹ * |deriv (S.chiU j) xc| ≤ A := by
        have : 0 ≤ |S.chiU j xc| + |S.chiV j xc| := by positivity
        have : 0 ≤ P⁻¹ * |deriv (S.chiV j) xc| := by positivity
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hP0.le
      rw [← mul_assoc, mul_inv_cancel₀ hP0.ne', one_mul] at h2
      linarith
    have hχ'v_xc : |deriv (S.chiV j) xc| ≤ A * P := by
      have h1 : P⁻¹ * |deriv (S.chiV j) xc| ≤ A := by
        have : 0 ≤ |S.chiU j xc| + |S.chiV j xc| := by positivity
        have : 0 ≤ P⁻¹ * |deriv (S.chiU j) xc| := by positivity
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hP0.le
      rw [← mul_assoc, mul_inv_cancel₀ hP0.ne', one_mul] at h2
      linarith
    -- Edge-layer derivative bounds on `[xe, xc]` via `RC9Frames.edge_flux_bound`
    have hgwNu_cont : Continuous (gwNu a ν) := by
      rw [show gwNu a ν = gmL a ν⁻¹ from funext (gwNu_eq_gmL' a ν)]
      exact continuous_gmL a ν⁻¹
    have hχ'u_edge : ∀ t ∈ Icc xe xc, |deriv (S.chiU j) t| ≤ 3 * A * P := by
      intro t ht
      have ht0 : 0 ≤ t := le_trans (by linarith : (0 : ℝ) ≤ xe) ht.1
      have hbd := edge_flux_bound ht.2 hν0 hGu hgwNu_cont hFu_c (gwNu_pos' a ν)
        ((gwNu_anti ha0.le hν0).mono (fun s hs => le_trans ht0 hs.1))
        (fun s hs => by
          have := (hFbd s ⟨le_trans ht0 hs.1, hs.2⟩).1
          have heq : Nf.eval a * ϖj * P * |cj| = A * P := by unfold A; ring
          rwa [heq] at this)
        rfl rfl
      have hdiff_le : xc - t ≤ 1 := by linarith
      have hfrac : (xc - t) * (A * P) / ν ≤ (3 / 2) * (A * P) := by
        rw [div_le_iff₀ hν0]
        have h1 : (xc - t) * (A * P) ≤ 1 * (A * P) :=
          mul_le_mul_of_nonneg_right hdiff_le (by positivity)
        have h2 : 1 * (A * P) ≤ (3 / 2) * (A * P) * ν := by
          have : 1 ≤ (3 / 2 : ℝ) * ν := by linarith
          have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ A * P)
          linarith
        linarith
      have hAP_nn : 0 ≤ A * P := mul_nonneg hA_nn hP0.le
      linarith
    have hχ'v_edge : ∀ t ∈ Icc xe xc, |deriv (S.chiV j) t| ≤ 3 * A * P := by
      intro t ht
      have ht0 : 0 ≤ t := le_trans (by linarith : (0 : ℝ) ≤ xe) ht.1
      have hbd := edge_flux_bound ht.2 one_pos hGv (continuous_gw a) hFv_c (gw_pos a)
        ((gw_anti ha0.le).mono (fun s hs => le_trans ht0 hs.1))
        (fun s hs => by
          have := (hFbd s ⟨le_trans ht0 hs.1, hs.2⟩).2
          have heq : Nf.eval a * ϖj * P * |cj| = A * P := by unfold A; ring
          rwa [heq] at this)
        rfl rfl
      have hdiff_le : xc - t ≤ 1 := by linarith
      have h1 : (xc - t) * (A * P) / 1 ≤ A * P := by
        rw [div_one]
        calc (xc - t) * (A * P) ≤ 1 * (A * P) := mul_le_mul_of_nonneg_right hdiff_le (by positivity)
          _ = A * P := one_mul _
      have hAP_nn : 0 ≤ A * P := mul_nonneg hA_nn hP0.le
      linarith
    intro x hx
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- `|S.chiU j x| ≤ θj * f x`
      rcases le_total x xe with hx_le | hx_ge
      · -- Cold interior `[0, xe]`: crude bound + `rc9:layer` (`P / Nlay ≤ f x`)
        have hcr : |S.chiU j x| ≤ Nf.eval a * P * |cj| :=
          le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hColdCrude x hx)
        have hf_ge : P / Nlay.eval a ≤ f x := hf_cold x ⟨hx.1, hx_le⟩
        have hNlay_pos : 0 < Nlay.eval a := Nlay.eval_pos ha0.le
        have hP_le : P ≤ Nlay.eval a * f x := by
          have := mul_le_mul_of_nonneg_left hf_ge hNlay_pos.le
          have heq : Nlay.eval a * (P / Nlay.eval a) = P := by field_simp [hNlay_pos.ne']
          linarith
        have hf_nn : 0 ≤ f x := le_trans (div_nonneg hP0.le hNlay_pos.le) hf_ge
        calc |S.chiU j x| ≤ Nf.eval a * P * |cj| := hcr
          _ ≤ Nf.eval a * (Nlay.eval a * f x) * |cj| :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP_le hNf_nn) (abs_nonneg cj)
          _ = (Nlay.eval a * Nf.eval a) * |cj| * f x := by ring
          _ ≤ N.eval a * (ϖj * |cj|) * f x := by
              have h1 : Nlay.eval a * Nf.eval a * |cj| ≤ N.eval a * (ϖj * |cj|) := by
                have h2 : |cj| ≤ ϖj * |cj| := le_mul_of_one_le_left (abs_nonneg cj) hϖ_ge1
                exact mul_le_mul hN_ge_NlayNf h2 (abs_nonneg cj) (N.eval_nonneg ha0.le)
              exact mul_le_mul_of_nonneg_right h1 hf_nn
          _ = θj * f x := by unfold θj; ring
      · -- Edge layer `[xe, xc]`: MVT + `RC9Frames.layer_ratio_chain`
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := S.chiU j) (f' := deriv (S.chiU j)) (s := Icc xe xc) (C := 3 * A * P)
          (fun t ht => (hDiff t (by linarith [ht.1])).1.hasDerivAt.hasDerivWithinAt)
          (fun t ht => by rw [Real.norm_eq_abs]; exact hχ'u_edge t ht)
          (convex_Icc xe xc) ⟨hxe_le_xc, le_rfl⟩ ⟨hx_ge, hx.2⟩
        simp only [Real.norm_eq_abs] at hmvt
        rw [abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub] at hmvt
        have hχu_bd : |S.chiU j x| ≤ (3 * A) * (1 + P * (xc - x)) := by
          have htri : |S.chiU j x| ≤ |S.chiU j xc| + |S.chiU j x - S.chiU j xc| := by
            have := abs_add_le (S.chiU j xc) (S.chiU j x - S.chiU j xc)
            simpa [add_sub_cancel] using this
          have heq : (3 * A) * (1 + P * (xc - x)) = 3 * A + 3 * A * P * (xc - x) := by ring
          linarith
        have hf_ge : 1 + (xc - x) * P / (1 + Nlay.eval a) ≤ f x := by
          have h1 := (hUslope_f x ⟨hx_ge, hx.2⟩).2
          have hdiv : (xc - x) * P / (1 + Nlay.eval a) ≤ (xc - x) * P / Nlay.eval a :=
            div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hx.2) hP0.le)
              (Nlay.eval_pos ha0.le) (by linarith)
          linarith
        have hchain := layer_ratio_chain (by linarith : 1 ≤ 1 + Nlay.eval a)
          (by positivity : 0 ≤ 3 * A) hχu_bd hf_ge
        have hf_nn : 0 ≤ f x := le_trans (by positivity [sub_nonneg.mpr hx.2]) hf_ge
        have h3_le : 3 * (1 + Nlay.eval a) * Nf.eval a ≤ N.eval a := by
          have h0 : 0 ≤ 3 * (1 + Nlay.eval a) * Nf.eval a := by positivity
          have h1 : 3 * (1 + Nlay.eval a) * Nf.eval a ≤ (2 + Cconst) * (3 * (1 + Nlay.eval a) * Nf.eval a) :=
            le_mul_of_one_le_left h0 (by linarith)
          linarith [hN_ge_3N1Nf]
        calc |S.chiU j x| ≤ (1 + Nlay.eval a) * (3 * A) * f x := hchain
          _ = (3 * (1 + Nlay.eval a) * Nf.eval a) * (ϖj * |cj|) * f x := by unfold A; ring
          _ ≤ N.eval a * (ϖj * |cj|) * f x :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right h3_le (by positivity)) hf_nn
          _ = θj * f x := by unfold θj; ring
    · -- `|S.chiV j x| ≤ θj * (1 + d x)`
      rcases le_total x xe with hx_le | hx_ge
      · have hcr : |S.chiV j x| ≤ Nf.eval a * P * |cj| :=
          le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hColdCrude x hx)
        have hd_ge : P / Nlay.eval a ≤ d x := hd_cold x ⟨hx.1, hx_le⟩
        have hNlay_pos : 0 < Nlay.eval a := Nlay.eval_pos ha0.le
        have hP_le : P ≤ Nlay.eval a * (1 + d x) := by
          have := mul_le_mul_of_nonneg_left (by linarith : P / Nlay.eval a ≤ 1 + d x) hNlay_pos.le
          have heq : Nlay.eval a * (P / Nlay.eval a) = P := by field_simp [hNlay_pos.ne']
          linarith
        have hd1_nn : 0 ≤ 1 + d x := by
          have : 0 ≤ P / Nlay.eval a := div_nonneg hP0.le hNlay_pos.le
          linarith
        calc |S.chiV j x| ≤ Nf.eval a * P * |cj| := hcr
          _ ≤ Nf.eval a * (Nlay.eval a * (1 + d x)) * |cj| :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP_le hNf_nn) (abs_nonneg cj)
          _ = (Nlay.eval a * Nf.eval a) * |cj| * (1 + d x) := by ring
          _ ≤ N.eval a * (ϖj * |cj|) * (1 + d x) := by
              have h1 : Nlay.eval a * Nf.eval a * |cj| ≤ N.eval a * (ϖj * |cj|) := by
                have h2 : |cj| ≤ ϖj * |cj| := le_mul_of_one_le_left (abs_nonneg cj) hϖ_ge1
                exact mul_le_mul hN_ge_NlayNf h2 (abs_nonneg cj) (N.eval_nonneg ha0.le)
              exact mul_le_mul_of_nonneg_right h1 hd1_nn
          _ = θj * (1 + d x) := by unfold θj; ring
      · have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := S.chiV j) (f' := deriv (S.chiV j)) (s := Icc xe xc) (C := 3 * A * P)
          (fun t ht => (hDiff t (by linarith [ht.1])).2.hasDerivAt.hasDerivWithinAt)
          (fun t ht => by rw [Real.norm_eq_abs]; exact hχ'v_edge t ht)
          (convex_Icc xe xc) ⟨hxe_le_xc, le_rfl⟩ ⟨hx_ge, hx.2⟩
        simp only [Real.norm_eq_abs] at hmvt
        rw [abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub] at hmvt
        have hχv_bd : |S.chiV j x| ≤ (3 * A) * (1 + P * (xc - x)) := by
          have htri : |S.chiV j x| ≤ |S.chiV j xc| + |S.chiV j x - S.chiV j xc| := by
            have := abs_add_le (S.chiV j xc) (S.chiV j x - S.chiV j xc)
            simpa [add_sub_cancel] using this
          have heq : (3 * A) * (1 + P * (xc - x)) = 3 * A + 3 * A * P * (xc - x) := by ring
          linarith
        have hd_ge : 1 + (xc - x) * P / (1 + Nlay.eval a) ≤ (2 + Cconst) * (1 + d x) := by
          have h1 : (xc - x) * P / Nlay.eval a - Cconst ≤ d x := hd_edge x ⟨hx_ge, hx.2⟩
          have hd_nn : 0 ≤ d x := by
            have hdeq : d x = refWmax canonK canonK' ν β - refW canonK canonK' ν β x :=
              refDepth_eq_refWmax_sub' ν β x
            rw [hdeq]; exact CF.hd0 x
          have hdiv : (xc - x) * P / (1 + Nlay.eval a) ≤ (xc - x) * P / Nlay.eval a :=
            div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hx.2) hP0.le)
              (Nlay.eval_pos ha0.le) (by linarith)
          have h2 : 1 + d x + Cconst ≤ (2 + Cconst) * (1 + d x) := by
            have h3 := mul_nonneg hCconst hd_nn
            linarith
          linarith
        have hchain := layer_ratio_chain (by linarith : 1 ≤ 1 + Nlay.eval a)
          (by positivity : 0 ≤ 3 * A) hχv_bd hd_ge
        have hd1_nn : 0 ≤ 1 + d x := by
          have hdeq : d x = refWmax canonK canonK' ν β - refW canonK canonK' ν β x :=
            refDepth_eq_refWmax_sub' ν β x
          rw [hdeq]; linarith [CF.hd0 x]
        calc |S.chiV j x| ≤ (1 + Nlay.eval a) * (3 * A) * ((2 + Cconst) * (1 + d x)) := hchain
          _ = (3 * (2 + Cconst) * (1 + Nlay.eval a) * Nf.eval a) * (ϖj * |cj|) * (1 + d x) := by unfold A; ring
          _ ≤ N.eval a * (ϖj * |cj|) * (1 + d x) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hN_ge_3N1Nf (by positivity)) hd1_nn
          _ = θj * (1 + d x) := by unfold θj; ring
    · -- `gwNu a ν x * |deriv (S.chiU j) x| ≤ θj * μ * P`
      have hμ0 : 0 ≤ μ := by
        have h1 := hH.1.2.2.1
        have h2 : 0 ≤ (Np.eval a)⁻¹ * P ^ (-ν⁻¹) :=
          mul_nonneg (inv_nonneg.mpr (Np.eval_nonneg ha0.le)) (Real.rpow_nonneg hP0.le _)
        linarith
      exact (hColdGrad x hx).1.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hθ_ge_Nf hμ0) hP0.le)
    · -- `gw a x * |deriv (S.chiV j) x| ≤ θj`
      exact (hColdGrad x hx).2.trans hθ_ge_Nf

/-- **Proposition `rc9:frames` (#62, paper line 29335)**, chaining within-track `rc9_Qfree_of`
and `rc9_layer_proved'` (`DynVIIC2`) so only `Need.QfreeInputs` and `Need.FrameAuxInputs`
remain. -/
theorem rc9_frames_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (hQIn : Need.QfreeInputs PF)
    (hAux : Need.FrameAuxInputs PF) :
    rc9_frames_statement' PF :=
  rc9_frames_of_Qfree PF (rc9_Qfree_of PF hQIn) hAux

end ThermoBlowup.Dyn.VIIC
