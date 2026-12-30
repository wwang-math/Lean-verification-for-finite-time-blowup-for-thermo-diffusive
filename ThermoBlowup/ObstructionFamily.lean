/-
Copyright (c) 2026. All rights reserved.
-/
import ThermoBlowup.ReserveObstruction
import ThermoBlowup.HotTailAsymptotics
import ThermoBlowup.AmpGamma
import ThermoBlowup.AmpGCore
import ThermoBlowup.ActualB2

/-!
# Proposition `reactbridgev5:obstruction` for the constructed family

* `family_hot_asymptotics`: the hot-branch asymptotics (Lemma `htail:asymptotics`) for the actual
  profiles: `E f ~ ABx^{−2+α}`, `√E ~ √B x^{−1}`, `α = μ/a`.
* `family_pair`: for every large `β_s` there is `β_t > β_s` with `a_t = a_s + 1/2` and
  `α_t < α_s` (from `|βμ'/μ + βa'/(2ν)| ≤ vErr(β) → 0` and `βa' ≥ 7/4`).
* `obstruction_family`: the obstruction for such a pair.
-/

open MeasureTheory Set Real Filter Topology

noncomputable section

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- `μ < a` from `μ ≤ 12a√a e^{−a/(2ν)}`, `a ≥ 400`, `ν ≤ 1`. -/
lemma mu_lt_a {a μ ν : ℝ} (ha : 400 ≤ a) (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hμ : μ ≤ 12 * a * √a * exp (-(a / (2 * ν)))) : μ < a := by
  have ha0 : 0 < a := by linarith
  have h4 : a / 2 ≤ a / (2 * ν) := div_le_div_of_nonneg_left ha0.le (by positivity) (by linarith)
  have h3 : (a / 2) ^ 3 / 6 ≤ exp (a / 2) := by
    have := Real.pow_div_factorial_le_exp (x := a / 2) (by positivity) 3
    norm_num [Nat.factorial] at this ⊢
    linarith
  have hexp : (a / 2) ^ 3 / 6 ≤ exp (a / (2 * ν)) := h3.trans (exp_le_exp.mpr h4)
  have hsa : √a ≤ a := by rw [Real.sqrt_le_left ha0.le]; nlinarith
  have hpos : 0 < (a / 2) ^ 3 / 6 := by positivity
  have hE : exp (-(a / (2 * ν))) ≤ 1 / ((a / 2) ^ 3 / 6) := by
    rw [exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le hpos hexp
  have h5 : 12 * a * √a * exp (-(a / (2 * ν))) ≤ 12 * a * a * (1 / ((a / 2) ^ 3 / 6)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hsa (by positivity)) hE (exp_pos _).le (by positivity)
  have h6 : 12 * a * a * (1 / ((a / 2) ^ 3 / 6)) = 576 / a := by field_simp; ring
  have h7 : 576 / a < a := by
    rw [div_lt_iff₀ ha0]; nlinarith
  linarith

set_option maxHeartbeats 4000000 in
/-- **Lemma `htail:asymptotics` for the constructed family**: for all large `β` there are `A, B > 0`
with `E f/(ABx^{−2+α}) → 1` and `√E/(√B x^{−1}) → 1` as `x → ∞`, `α = μ/a`. -/
theorem family_hot_asymptotics (hF : ColdFamily K K') {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ β₁ : ℝ, ∀ β ≥ β₁, ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      Tendsto (fun x => profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) x /
        (A * B * x ^ (-2 + famMu K K' ν β / famA K K' ν β))) atTop (𝓝 1) ∧
      Tendsto (fun x => √(profE K K' β ν (mZero K K' β ν) x) / (√B * x ^ (-1 : ℝ))) atTop
        (𝓝 1) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  obtain ⟨Cq, hCq, βH, hH⟩ := directHyp_family hF
  obtain ⟨βS, hS⟩ := steady_profile_family hF
  obtain ⟨βc, hcore⟩ := core_facts hF
  refine ⟨max βH (max βS βc), fun β hβ => ?_⟩
  have hβH : βH ≤ β := le_trans (le_max_left _ _) hβ
  have hβS : βS ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have hβc : βc ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
  obtain ⟨Pd, H⟩ := hH β hβH ν hν1 hν2
  have hSP := hS β hβS ν hνI
  obtain ⟨ha400, -, -, -, -, -, hμpos, hμle, -⟩ := hcore β hβc ν hνI
  have ha : 0 < famA K K' ν β := by linarith
  have hμa : famMu K K' ν β < famA K K' ν β := mu_lt_a ha400 hν0 hν2.le hμle
  -- the hot-branch asymptotics
  obtain ⟨A, B, hA, hB, -, h2, h3, -, -, -⟩ := htail_asymptotics (a := famA K K' ν β)
    (μ := famMu K K' ν β) (ν := ν) (L := 1 / ν) (R := 2) ha hν0 hμpos hμa (by positivity)
    (by norm_num) (f := asmF K K' β ν (mZero K K' β ν)) (f' := asmF' K K' β ν (mZero K K' β ν))
    (f'' := fun x => (famA K K' ν β * x * asmF' K K' β ν (mZero K K' β ν) x -
      (famMu K K' ν β - exp (asmW K K' β ν (mZero K K' β ν) x)) *
        asmF K K' β ν (mZero K K' β ν) x) / ν)
    (w := asmW K K' β ν (mZero K K' β ν)) (w' := asmW' K K' β ν (mZero K K' β ν))
    (w'' := fun x => famA K K' ν β * x * asmW' K K' β ν (mZero K K' β ν) x -
      1 / ν * exp (asmW K K' β ν (mZero K K' β ν) x) * asmF K K' β ν (mZero K K' β ν) x +
        2 * famA K K' ν β)
    (fun x hx => (hSP.ode x (by linarith)).1) (fun x hx => (hSP.ode x (by linarith)).2.1)
    (fun x hx => (hSP.ode x (by linarith)).2.2.1) (fun x hx => (hSP.ode x (by linarith)).2.2.2)
    (fun x _ => by field_simp; ring) (fun x _ => by ring)
    (fun x hx => (H.henv x (by linarith)).1)
    (by
      obtain ⟨C, k, hC⟩ := hSP.pf
      exact ⟨C, k, fun x hx => (le_abs_self _).trans (hC x (by linarith))⟩)
    (by
      obtain ⟨C, k, hC⟩ := hSP.pw
      exact ⟨C, k, fun x hx => hC x (by linarith)⟩)
    (by
      refine ⟨20 * Pd ^ 2, fun x hx => ?_⟩
      have h := (H.hH3ii x hx).2
      have hE : profE K K' β ν (mZero K K' β ν) x = exp (asmW K K' β ν (mZero K K' β ν) x) := by
        unfold profE; rw [max_eq_left (by linarith)]
      rw [hE] at h
      refine h.trans ?_
      have hx0 : 0 < x := by linarith
      have h1 : x ^ 2 ≤ (1 + x) ^ 2 := pow_le_pow_left₀ hx0.le (by linarith) 2
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) h1)
  refine ⟨A, B, hA, hB, ?_, ?_⟩
  · refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    have hE : profE K K' β ν (mZero K K' β ν) x = exp (asmW K K' β ν (mZero K K' β ν) x) := by
      unfold profE; rw [max_eq_left hx]
    rw [hE]
    congr 3
    ring
  · -- `w − (log B − 2 log x) → 0`
    have hp1 : famMu K K' ν β / famA K K' ν β < 1 := (div_lt_one ha).mpr hμa
    have hpow : Tendsto (fun x : ℝ => x ^ (2 - famMu K K' ν β / famA K K' ν β)) atTop atTop :=
      tendsto_rpow_atTop (by linarith)
    have hdiff : Tendsto (fun x => asmW K K' β ν (mZero K K' β ν) x - (log B - 2 * log x)) atTop
        (𝓝 0) := by
      have h := h2.div_atTop hpow
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hne : x ^ (2 - famMu K K' ν β / famA K K' ν β) ≠ 0 := (rpow_pos_of_pos hx _).ne'
      field_simp
    have hexp : Tendsto (fun x => exp ((asmW K K' β ν (mZero K K' β ν) x - (log B - 2 * log x)) / 2))
        atTop (𝓝 1) := by
      have h0 := hdiff.div_const 2
      rw [zero_div] at h0
      have := (Real.continuous_exp.tendsto 0).comp h0
      rw [exp_zero] at this
      exact this
    refine hexp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hE : profE K K' β ν (mZero K K' β ν) x = exp (asmW K K' β ν (mZero K K' β ν) x) := by
      unfold profE; rw [max_eq_left hx.le]
    rw [hE]
    generalize asmW K K' β ν (mZero K K' β ν) x = W
    have hsB : √B = exp (log B / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hB]; ring_nf
    have e1 : √(exp W) = exp (W / 2) := by
      rw [show exp W = exp (W / 2) * exp (W / 2) by rw [← exp_add]; ring_nf]
      exact Real.sqrt_mul_self (exp_pos _).le
    have e2 : exp ((W - (log B - 2 * log x)) / 2) = exp (W / 2) / exp (log B / 2) * exp (log x) := by
      rw [← exp_sub, ← exp_add]; ring_nf
    rw [hsB, e1, e2, exp_log hx, Real.rpow_neg_one]
    field_simp

set_option maxHeartbeats 4000000 in
/-- **The pair of nearby profiles**: for every large `β_s` there is `β_t > β_s` with
`a_t = a_s + 1/2` and `α_t < α_s` (`α = μ/a`): with `g = log μ + a/(2ν)`, `|βg'| ≤ vErr(β) ≤ 1/4`
and `βa' ≥ 7/4` give `β_t ≤ 7β_s/5`, `|g_t − g_s| ≤ 1/10` and
`log μ_t − log μ_s ≤ 1/10 − 1/(4ν) < 0`. -/
theorem family_pair (hF : ColdFamily K K') {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ β₁ : ℝ, ∀ βs ≥ β₁, ∃ βt : ℝ, βs < βt ∧ famA K K' ν βt = famA K K' ν βs + 1 / 2 ∧
      famMu K K' ν βt / famA K K' ν βt < famMu K K' ν βs / famA K K' ν βs := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  obtain ⟨β₁, hfc⟩ := fixedCut_sharp hF
  obtain ⟨β₂, hv⟩ := eventually_atTop.1
    (vErr_tendsto.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  refine ⟨max (max β₁ β₂) 2, fun βs hβs => ?_⟩
  have hb1 : β₁ ≤ βs := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβs
  have hb2 : β₂ ≤ βs := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβs
  have hb3 : 2 ≤ βs := le_trans (le_max_right _ _) hβs
  -- the derivatives on `[β_s, ∞)`
  have hder : ∀ b ≥ βs, HasDerivAt (famA K K' ν) (deriv (famA K K' ν) b) b ∧
      7 / 4 ≤ b * deriv (famA K K' ν) b ∧ 0 < famMu K K' ν b ∧ log b ≤ famA K K' ν b ∧
      HasDerivAt (fun β => log (famMu K K' ν β) + famA K K' ν β / (2 * ν))
        (deriv (famMu K K' ν) b / famMu K K' ν b + deriv (famA K K' ν) b / (2 * ν)) b ∧
      |b * (deriv (famMu K K' ν) b / famMu K K' ν b + deriv (famA K K' ν) b / (2 * ν))| ≤
        1 / 4 := by
    intro b hb
    obtain ⟨a', z', μ', da, -, dμ, hμpos, hlog, ha', -, hμ'⟩ := hfc b (le_trans hb1 hb) ν hνI
    have da' : HasDerivAt (famA K K' ν) a' b := da
    have dμ' : HasDerivAt (famMu K K' ν) μ' b := dμ
    have hμpos' : 0 < famMu K K' ν b := hμpos
    have e1 : deriv (famA K K' ν) b = a' := da'.deriv
    have e2 : deriv (famMu K K' ν) b = μ' := dμ'.deriv
    have hvb : vErr b ≤ 1 / 4 := hv b (le_trans hb2 hb)
    rw [e1, e2]
    refine ⟨da', ?_, hμpos', hlog, (dμ'.log hμpos'.ne').add (da'.div_const _), ?_⟩
    · have := (abs_le.mp (ha'.trans hvb)).1; linarith
    · have e : b * (μ' / famMu K K' ν b + a' / (2 * ν)) =
          b * μ' / mMu K ν (mZero K K' b ν).2.2.2.1 (mZero K K' b ν).2.2.1 + b * a' / (2 * ν) := by
        unfold famMu; ring
      rw [e]; exact hμ'.trans hvb
  have hcont : ContinuousOn (famA K K' ν) (Ici βs) := fun b hb =>
    (hder b hb).1.continuousAt.continuousWithinAt
  -- the intermediate value theorem
  obtain ⟨B, hB⟩ := eventually_atTop.1 ((famA_tendsto_atTop hF hνI).eventually_ge_atTop
    (famA K K' ν βs + 1 / 2))
  have hBs : βs ≤ max B βs := le_max_right _ _
  have hIVT := intermediate_value_Icc hBs (hcont.mono Icc_subset_Ici_self)
  obtain ⟨βt, hβt, hat⟩ := hIVT ⟨by linarith, hB _ (le_max_left _ _)⟩
  have hst : βs < βt := by
    rcases eq_or_lt_of_le hβt.1 with h | h
    · rw [← h] at hat; linarith
    · exact h
  refine ⟨βt, hst, hat, ?_⟩
  have hgc : ContinuousOn (fun β => log (famMu K K' ν β) + famA K K' ν β / (2 * ν)) (Icc βs βt) :=
    fun b hb => (hder b hb.1).2.2.2.2.1.continuousAt.continuousWithinAt
  -- `β_t ≤ 7β_s/5`
  obtain ⟨c, hc, hca⟩ := exists_hasDerivAt_eq_slope (famA K K' ν) (deriv (famA K K' ν)) hst
    (hcont.mono Icc_subset_Ici_self) (fun b hb => (hder b hb.1.le).1)
  have hc0 : 0 < c := by linarith [hc.1]
  have hca' : c * deriv (famA K K' ν) c = c * (1 / 2) / (βt - βs) := by
    rw [hca, hat]; ring
  have h74 := (hder c hc.1.le).2.1
  rw [hca'] at h74
  have hdiff : βt - βs ≤ 2 * βt / 7 := by
    have hpos : 0 < βt - βs := by linarith
    rw [le_div_iff₀ hpos] at h74
    nlinarith [hc.2]
  -- `|g_t − g_s| ≤ 1/10`
  obtain ⟨d, hd, hdg⟩ := exists_hasDerivAt_eq_slope
    (fun β => log (famMu K K' ν β) + famA K K' ν β / (2 * ν))
    (fun b => deriv (famMu K K' ν) b / famMu K K' ν b + deriv (famA K K' ν) b / (2 * ν)) hst hgc
    (fun b hb => (hder b hb.1.le).2.2.2.2.1)
  have hd0 : 0 < d := by linarith [hd.1]
  have hgd := (hder d hd.1.le).2.2.2.2.2
  rw [hdg, abs_mul, abs_of_pos hd0] at hgd
  have hg : |(log (famMu K K' ν βt) + famA K K' ν βt / (2 * ν)) -
      (log (famMu K K' ν βs) + famA K K' ν βs / (2 * ν))| ≤ 1 / 10 := by
    have hpos : 0 < βt - βs := by linarith
    rw [abs_div, abs_of_pos hpos] at hgd
    have h1 : |(log (famMu K K' ν βt) + famA K K' ν βt / (2 * ν)) -
        (log (famMu K K' ν βs) + famA K K' ν βs / (2 * ν))| ≤ (βt - βs) / (4 * d) := by
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right hgd (by positivity : (0 : ℝ) ≤ (βt - βs) * 4)
      field_simp at this ⊢
      nlinarith
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hd.1]
  -- `μ_t < μ_s`
  have hμs := (hder βs le_rfl).2.2.1
  have hμt := (hder βt hst.le).2.2.1
  have hlogμ : log (famMu K K' ν βt) < log (famMu K K' ν βs) := by
    have h1 := (abs_le.mp hg).2
    have h2 : famA K K' ν βt / (2 * ν) - famA K K' ν βs / (2 * ν) = 1 / (4 * ν) := by
      rw [hat]; field_simp; ring
    have h3 : 1 / 4 ≤ 1 / (4 * ν) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    linarith
  have hμlt : famMu K K' ν βt < famMu K K' ν βs := (Real.log_lt_log_iff hμt hμs).mp hlogμ
  have has : 0 < famA K K' ν βs := by
    have h1 := (hder βs le_rfl).2.2.2.1
    have h2 : 0 < log βs := Real.log_pos (by linarith)
    linarith
  have hat' : famA K K' ν βs < famA K K' ν βt := by rw [hat]; linarith
  calc famMu K K' ν βt / famA K K' ν βt < famMu K K' ν βs / famA K K' ν βt :=
        div_lt_div_of_pos_right hμlt (by linarith)
    _ < famMu K K' ν βs / famA K K' ν βs := div_lt_div_of_pos_left hμs has hat'

set_option maxHeartbeats 4000000 in
/-- **Proposition `reactbridgev5:obstruction` for the constructed family**: beyond every `B₀` there
are nearby profiles `β_s < β_t` with `a_t = a_s + 1/2` and smooth nonnegative `v_n`, vanishing on
`[0, n]` (so `W_n = (0, v_n)` has zero fuel component and zero observation on the strip), with
`‖v_n‖_{X_t} = 1` and `‖H_{t,s}(W_n)‖²_{X_s} = ∫((E_tf_t − E_sf_s)/√E_s)²v_n²m_s → ∞`. -/
theorem obstruction_family (hF : ColdFamily K K') {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (B₀ : ℝ) :
    ∃ βs βt : ℝ, B₀ ≤ βs ∧ βs < βt ∧ famA K K' ν βt = famA K K' ν βs + 1 / 2 ∧
      famMu K K' ν βt / famA K K' ν βt < famMu K K' ν βs / famA K K' ν βs ∧
      ∃ v : ℕ → ℝ → ℝ, (∀ n (k : ℕ∞), ContDiff ℝ k (v n)) ∧ (∀ n x, 0 ≤ v n x) ∧
        (∀ (n : ℕ) (x : ℝ), x ≤ n → v n x = 0) ∧
        (∀ n, ∫ x in Ioi 0, v n x ^ 2 * gw (famA K K' ν βt) x = 1) ∧
        Tendsto (fun n => ∫ x in Ioi 0, (reactCoeff (profE K K' βs ν (mZero K K' βs ν))
          (profE K K' βt ν (mZero K K' βt ν)) (asmF K K' βs ν (mZero K K' βs ν))
          (asmF K K' βt ν (mZero K K' βt ν)) x * v n x) ^ 2 * gw (famA K K' ν βs) x)
          atTop atTop := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  obtain ⟨β₁, hpair⟩ := family_pair hF hν1 hν2
  obtain ⟨β₂, hasym⟩ := family_hot_asymptotics hF hν1 hν2
  obtain ⟨βS, hS⟩ := steady_profile_family hF
  obtain ⟨βc, hcore⟩ := core_facts hF
  obtain ⟨βs, hβs⟩ : ∃ b, b = max (max B₀ β₁) (max β₂ (max βS βc)) := ⟨_, rfl⟩
  have h0 : B₀ ≤ βs := by rw [hβs]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have h1 : β₁ ≤ βs := by rw [hβs]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have h2 : β₂ ≤ βs := by rw [hβs]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have h3 : βS ≤ βs := by
    rw [hβs]; exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have h4 : βc ≤ βs := by
    rw [hβs]; exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  obtain ⟨βt, hst, hat, hα⟩ := hpair βs h1
  obtain ⟨As, Bs, hAs, hBs, hs1, hs2⟩ := hasym βs h2
  obtain ⟨At, Bt, hAt, hBt, ht1, -⟩ := hasym βt (by linarith)
  refine ⟨βs, βt, h0, hst, hat, hα, ?_⟩
  -- `α_s ≤ 1`
  obtain ⟨ha400, -, -, -, -, -, hμpos, hμle, -⟩ := hcore βs h4 ν hνI
  have has : 0 < famA K K' ν βs := by linarith
  have hαs1 : famMu K K' ν βs / famA K K' ν βs ≤ 1 :=
    (div_le_one has).2 (mu_lt_a ha400 hν0 hν2.le hμle).le
  -- continuity of the profiles
  have hcE : ∀ β ≥ βS, ContinuousOn (profE K K' β ν (mZero K K' β ν)) (Ioi 0) := by
    intro β hβ
    have hSP := hS β hβ ν hνI
    have hw : ContinuousOn (fun x => exp (asmW K K' β ν (mZero K K' β ν) x)) (Ioi 0) :=
      fun x hx => ((hSP.ode x (le_of_lt hx)).2.2.1.continuousAt.rexp).continuousWithinAt
    refine hw.congr fun x hx => ?_
    unfold profE; rw [max_eq_left (le_of_lt hx)]
  have hcf : ∀ β ≥ βS, ContinuousOn (asmF K K' β ν (mZero K K' β ν)) (Ioi 0) := fun β hβ x hx =>
    ((hS β hβ ν hνI).ode x (le_of_lt hx)).1.continuousAt.continuousWithinAt
  have hEs : ∀ x, 0 < x → 0 < profE K K' βs ν (mZero K K' βs ν) x := fun x _ => exp_pos _
  exact reserve_obstruction (by rw [hat]; linarith) hα hαs1 hAs hAt hBs hBt hEs (hcE βs h3)
    (hcE βt (by linarith)) (hcf βs h3) (hcf βt (by linarith)) ht1 hs1 hs2

end ThermoBlowup
