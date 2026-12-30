/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Theorem `reactbridgev5:near` (nearby unknown-field reaction difference)

The theorem of `ReactBridgeNear.lean` in its final forms:

* `reactbridge_near_family_max`: with the maximum-defined scale `P = (2 max E/ν)^{1/2}` of the
  paper's statement (`P_b/2 ≤ P ≤ 2P_b`; the strip of the explicit scale `P_b = P_*(a)` lies in
  the strip of twice the width plus ten of the scale `P`);
* `reactbridgev5_near_explicit`, `reactbridgev5_near_holds`: in the notation of the dynamic
  statement layer (`reactBridgeZ`, `xNorm`, `xTildeNorm`, `stripSet`, with the explicit scale
  `P_b`), i.e. `reactbridgev5_near_statement` with the finiteness of `𝔷_{H,K,t}(W)` made
  explicit (measurable `W` with finite reserve norm, `W_v` bounded on the input strip) and the
  memberships `H_{t,s}(W) ∈ X_s`, `√E_s·H_{t,s}(W) ∈ X_s` added;
* `reaction_factorization`: `√E_s·H_{t,s}(W) = (E_tW_u + E_tf_tW_v) − (E_sW_u + E_sf_sW_v)`, so the
  reaction part of `(𝓛_t − 𝓛_s)W` is exactly `C_{r,s}H_{t,s}(W)`, `C_{r,s}h = (−1, L)√E_s h`.
-/
import ThermoBlowup.ReactBridgeNear
import ThermoBlowup.DynStmt6
import ThermoBlowup.DynColdDepth

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-! ### The factorization of the reaction difference -/

/-- `√E_s·H_{t,s}(W) = (E_tW_u + E_tf_tW_v) − (E_sW_u + E_sf_sW_v)`: with
`C_{r,s}h = (−1, L)√E_s h`, the reaction part of `(𝓛_t − 𝓛_s)W` is exactly `C_{r,s}H_{t,s}(W)`. -/
lemma reaction_factorization {Es Et fs ft u v : ℝ} (hEs : 0 < Es) :
    √Es * ((√Es)⁻¹ * ((Et - Es) * u + (Et * ft - Es * fs) * v)) =
      (Et * u + Et * ft * v) - (Es * u + Es * fs * v) := by
  rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hEs).ne', one_mul]; ring

/-! ### The maximum-defined scale -/

/-- `P_b^{−H} ≤ 2^H P^{−H}` when `P ≤ 2P_b`. -/
lemma rpow_neg_scale_le {Pb P H : ℝ} (hP0 : 0 < P) (hP2 : P ≤ 2 * Pb) (hH : 0 ≤ H) :
    Pb ^ (-H) ≤ 2 ^ H * P ^ (-H) := by
  have h1 : (P / 2) ^ (-H) = 2 ^ H * P ^ (-H) := by
    rw [Real.div_rpow hP0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      div_eq_mul_inv, inv_inv, mul_comm]
  rw [← h1]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)

set_option maxHeartbeats 6400000 in
/-- **Theorem `reactbridgev5:near` with the maximum-defined scale** `P = (2 max E/ν)^{1/2}`
(the scale of the paper's statement; `P_b/2 ≤ P ≤ 2P_b`): with the input strip
`{x ≥ 0 : |c₀ + P_t(x − 1)| ≤ K log P_t}` of width `K = 2·800(H + 4) + 10` in this scale,

`‖H_{t,s}(W)‖_{X_s} ≤ C₀a_s³δe^{4000P_sδ}(S + ‖√E_tW_u‖_{X_t} + P_t^{−H}‖W‖_{X̃_t²})`. -/
theorem reactbridge_near_family_max (hF : ColdFamily K K') {H : ℝ} (hH : 0 < H) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∃ β₁ : ℝ, 1 ≤ β₁ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ βs βt : ℝ,
      β₁ ≤ βs → β₁ ≤ βt → |famA K K' ν βs - famA K K' ν βt| ≤ 1 →
      ∀ Wu Wv : ℝ → ℝ, Measurable Wu → Measurable Wv →
      IntegrableOn (fun x => Wu x ^ 2 * gw (famA K K' ν βt / 2) x) (Ioi 0) →
      IntegrableOn (fun x => Wv x ^ 2 * gw (famA K K' ν βt / 2) x) (Ioi 0) →
      ∀ S : ℝ, 0 ≤ S →
      (∀ x, 0 ≤ x → |innerC0 + refP K K' ν βt * (x - 1)| ≤
          (2 * (800 * (H + 4)) + 10) * log (refP K K' ν βt) → |Wv x| ≤ S) →
      IntegrableOn (fun x => ((√(exp (asmW K K' βs ν (mZero K K' βs ν) x)))⁻¹ * ((exp (asmW K K' βt ν (mZero K K' βt ν) x) - exp (asmW K K' βs ν (mZero K K' βs ν) x)) * Wu x + (exp (asmW K K' βt ν (mZero K K' βt ν) x) * asmF K K' βt ν (mZero K K' βt ν) x - exp (asmW K K' βs ν (mZero K K' βs ν) x) * asmF K K' βs ν (mZero K K' βs ν) x) * Wv x)) ^ 2 * gw (famA K K' ν βs) x) (Ioi 0) ∧
      √(∫ x in Ioi 0, ((√(exp (asmW K K' βs ν (mZero K K' βs ν) x)))⁻¹ * ((exp (asmW K K' βt ν (mZero K K' βt ν) x) - exp (asmW K K' βs ν (mZero K K' βs ν) x)) * Wu x + (exp (asmW K K' βt ν (mZero K K' βt ν) x) * asmF K K' βt ν (mZero K K' βt ν) x - exp (asmW K K' βs ν (mZero K K' βs ν) x) * asmF K K' βs ν (mZero K K' βs ν) x) * Wv x)) ^ 2 * gw (famA K K' ν βs) x) ≤
        C₀ * famA K K' ν βs ^ 3 * |log βt - log βs| *
          exp (4000 * refP K K' ν βs * |log βt - log βs|) *
          (S + √(∫ x in Ioi 0, exp (asmW K K' βt ν (mZero K K' βt ν) x) * Wu x ^ 2 * gw (famA K K' ν βt) x) +
            refP K K' ν βt ^ (-H) *
              √((∫ x in Ioi 0, Wu x ^ 2 * gw (famA K K' ν βt / 2) x) +
                ∫ x in Ioi 0, Wv x ^ 2 * gw (famA K K' ν βt / 2) x)) := by
  obtain ⟨C₀, hC₀, β₁, hβ₁, hmain⟩ := reactbridge_near_family hF hH
  obtain ⟨βC, hC⟩ := cold_facts hF (Kc := 7) le_rfl
  refine ⟨2 ^ H * C₀, by positivity, max (max β₁ βC) (exp (800 * (H + 4))),
    le_trans hβ₁ (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro ν hν βs βt hs ht hast Wu Wv hWu hWv hIu hIv S hS0 hS
  have hs1 : β₁ ≤ βs := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hs
  have ht1 : β₁ ≤ βt := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
  have cfs := hC βs (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hs) ν hν
  have cft := hC βt (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht) ν hν
  have hte : exp (800 * (H + 4)) ≤ βt := le_trans (le_max_right _ _) ht
  obtain ⟨Pbt, hPbt⟩ : ∃ Pbt : ℝ, Pbt = Pstar (famA K K' ν βt) := ⟨_, rfl⟩
  obtain ⟨Pbs, hPbs⟩ : ∃ Pbs : ℝ, Pbs = Pstar (famA K K' ν βs) := ⟨_, rfl⟩
  obtain ⟨Pt, hPt⟩ : ∃ Pt : ℝ, Pt = refP K K' ν βt := ⟨_, rfl⟩
  obtain ⟨Ps, hPs⟩ : ∃ Ps : ℝ, Ps = refP K K' ν βs := ⟨_, rfl⟩
  have hPbt8 : 10 ^ 8 ≤ Pbt := by rw [hPbt]; exact cft.hPb
  have hPbs8 : 10 ^ 8 ≤ Pbs := by rw [hPbs]; exact cfs.hPb
  obtain ⟨hPt1, hPt2⟩ := cft.hP
  obtain ⟨hPs1, hPs2⟩ := cfs.hP
  rw [← hPbt, ← hPt] at hPt1 hPt2
  rw [← hPbs, ← hPs] at hPs1 hPs2
  have hPt0 : 0 < Pt := by linarith
  have hKL : 800 * (H + 4) ≤ log Pbt := by
    have h1 : 800 * (H + 4) ≤ log βt := by
      have := Real.log_le_log (exp_pos _) hte
      rwa [Real.log_exp] at this
    have h2 : log βt ≤ log Pbt := by
      rw [hPbt]; exact Real.log_le_log (by linarith [cft.hβ]) cft.hPβ
    linarith
  have hS' : ∀ x, 0 ≤ x → |innerC0 + Pstar (famA K K' ν βt) * (x - 1)| ≤
      800 * (H + 4) * log (Pstar (famA K K' ν βt)) → |Wv x| ≤ S := by
    intro x hx h
    apply hS x hx
    rw [← hPbt] at h
    rw [← hPt]
    exact strip_change_scale (by linarith) hKL (by linarith) hPt1 hPt2 h
  obtain ⟨hI, hle⟩ := hmain ν hν βs βt hs1 ht1 hast Wu Wv hWu hWv hIu hIv S hS0 hS'
  refine ⟨hI, hle.trans ?_⟩
  rw [← hPbt, ← hPbs, ← hPt, ← hPs]
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = √(∫ x in Ioi 0, exp (asmW K K' βt ν (mZero K K' βt ν) x) * Wu x ^ 2 *
      gw (famA K K' ν βt) x) := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = √((∫ x in Ioi 0, Wu x ^ 2 * gw (famA K K' ν βt / 2) x) +
      ∫ x in Ioi 0, Wv x ^ 2 * gw (famA K K' ν βt / 2) x) := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = |log βt - log βs| := ⟨_, rfl⟩
  obtain ⟨as, has⟩ : ∃ as : ℝ, as = famA K K' ν βs := ⟨_, rfl⟩
  rw [← hX, ← hJ, ← hδ, ← has]
  have hX0 : 0 ≤ X := by rw [hX]; exact Real.sqrt_nonneg _
  have hJ0 : 0 ≤ J := by rw [hJ]; exact Real.sqrt_nonneg _
  have hδ0 : 0 ≤ δ := by rw [hδ]; exact abs_nonneg _
  have has0 : 0 ≤ as := by rw [has]; linarith [cfs.ha]
  have h2H : (1 : ℝ) ≤ 2 ^ H := Real.one_le_rpow (by norm_num) hH.le
  have hq : Pbt ^ (-H) ≤ 2 ^ H * Pt ^ (-H) := rpow_neg_scale_le hPt0 hPt2 hH.le
  have hq0 : 0 ≤ Pt ^ (-H) := Real.rpow_nonneg hPt0.le _
  have hexp : exp (2000 * Pbs * δ) ≤ exp (4000 * Ps * δ) := by
    apply exp_le_exp.mpr
    have : 2000 * Pbs * δ ≤ 2000 * (2 * Ps) * δ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) hδ0
    linarith
  have hZ : S + X + Pbt ^ (-H) * J ≤ 2 ^ H * (S + X + Pt ^ (-H) * J) := by
    have h1 : Pbt ^ (-H) * J ≤ 2 ^ H * Pt ^ (-H) * J := mul_le_mul_of_nonneg_right hq hJ0
    have h2 : S + X ≤ 2 ^ H * (S + X) := le_mul_of_one_le_left (by linarith) h2H
    nlinarith
  have hZ0 : 0 ≤ S + X + Pbt ^ (-H) * J := by
    have : 0 ≤ Pbt ^ (-H) := Real.rpow_nonneg (by linarith) _
    have := mul_nonneg this hJ0
    linarith
  calc C₀ * as ^ 3 * δ * exp (2000 * Pbs * δ) * (S + X + Pbt ^ (-H) * J)
      ≤ C₀ * as ^ 3 * δ * exp (4000 * Ps * δ) * (2 ^ H * (S + X + Pt ^ (-H) * J)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity)) hZ hZ0 (by positivity)
    _ = 2 ^ H * C₀ * as ^ 3 * δ * exp (4000 * Ps * δ) * (S + X + Pt ^ (-H) * J) := by ring

end ThermoBlowup

namespace ThermoBlowup.DynCold

open ThermoBlowup ThermoBlowup.Dyn

/-! ### Theorem `reactbridgev5:near` in the notation of the dynamic statement layer -/

/-- The half-rate Gaussian weight of the statement layer. -/
lemma gwHalf_eq (a x : ℝ) : gwHalf a x = gw (a / 2) x := by
  unfold gwHalf gw; congr 1; ring

lemma profEvalE_of_nonneg {ν β x : ℝ} (hx : 0 ≤ x) :
    profEvalE ν β x = Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) := by
  unfold profEvalE profW; rw [abs_of_nonneg hx]

lemma profF_of_nonneg {ν β x : ℝ} (hx : 0 ≤ x) :
    Dyn.profF ν β x = asmF canonK canonK' β ν (mZero canonK canonK' β ν) x := by
  unfold Dyn.profF; rw [abs_of_nonneg hx]

set_option maxHeartbeats 6400000 in
/-- **Theorem `reactbridgev5:near` (nearby unknown-field reaction difference)**, with the explicit
strip width `K_H = 800(H + 4)`.  Fix `H > 0`.  There are a polynomial `N_H` and a threshold such
that for every pair of profiles of the constructed family with `β_s, β_t ≥ β_*` and
`|a_s − a_t| ≤ 1`, and every measurable column `W = (W_u, W_v)` with finite input quantity
`𝔷_{H,K_H,t}(W) = sup_{I_{K_H,t}}|W_v| + ‖√E_tW_u‖_{X_t} + P_t^{−H}‖W‖_{X̃_t²}` (the reserve norm is
finite and `W_v` is bounded on the strip),

`H_{t,s}(W) = E_s^{−1/2}[(E_t − E_s)W_u + (E_tf_t − E_sf_s)W_v] ∈ X_s`, `√E_s·H_{t,s}(W) ∈ X_s`,

`‖H_{t,s}(W)‖_{X_s} ≤ N_H(a_s)δe^{N_H(a_s)P_sδ}𝔷_{H,K_H,t}(W)`, `δ = |b_t − b_s|`. -/
theorem reactbridgev5_near_explicit {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) {H : ℝ}
    (hH : 0 < H) :
    ∃ (NH : PosPoly) (βstar : ℝ), 1 < βstar ∧
      ∀ (βs βt : ℝ), βstar ≤ βs → βstar ≤ βt → |refA ν βs - refA ν βt| ≤ 1 →
        ∀ (Wu Wv : ℝ → ℝ), Measurable Wu → Measurable Wv →
          IntegrableOn (fun x => (Wu x ^ 2 + Wv x ^ 2) * gwHalf (refA ν βt) x) (Ioi 0) →
          BddAbove ((fun x => |Wv x|) '' stripSet (Dyn.refP ν βt) (800 * (H + 4))) →
          let as := refA ν βs
          let Ps := Dyn.refP ν βs
          let Es := profEvalE ν βs
          let Et := profEvalE ν βt
          let fs := Dyn.profF ν βs
          let ft := Dyn.profF ν βt
          let δ := |Real.log βt - Real.log βs|
          let Hts := fun x =>
            (√(Es x))⁻¹ * ((Et x - Es x) * Wu x + (Et x * ft x - Es x * fs x) * Wv x)
          IntegrableOn (fun x => Hts x ^ 2 * gw as x) (Ioi 0) ∧
          IntegrableOn (fun x => (√(Es x) * Hts x) ^ 2 * gw as x) (Ioi 0) ∧
          xNorm as Hts ≤
            NH.eval as * δ * Real.exp (NH.eval as * Ps * δ) *
              reactBridgeZ ν βt H (800 * (H + 4)) Wu Wv := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2⟩
  obtain ⟨C₀, hC₀, β₁, hβ₁, hmain⟩ := reactbridge_near_family canonColdFamily hH
  obtain ⟨NH, hNH⟩ := exists_posPoly_ge (C₀ + 2000) 3
  obtain ⟨βC, hC⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨βE, hEle⟩ := near_E_le canonColdFamily
  obtain ⟨βK, hcont⟩ := near_continuousOn canonColdFamily
  refine ⟨NH, max (max (max β₁ βC) 2) (max βE βK),
    lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) (le_max_left _ _)), ?_⟩
  intro βs βt hs' ht' hast Wu Wv hWu hWv hInt hbdd
  have hs : max (max β₁ βC) 2 ≤ βs := le_trans (le_max_left _ _) hs'
  have ht : max (max β₁ βC) 2 ≤ βt := le_trans (le_max_left _ _) ht'
  have hsE : βE ≤ βs := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hs'
  have hsK : βK ≤ βs := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hs'
  have hs1 : β₁ ≤ βs := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hs
  have ht1 : β₁ ≤ βt := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
  have cfs := hC βs (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hs) ν hνI
  have cft := hC βt (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht) ν hνI
  -- the supremum on the strip
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ,
      S = sSup ((fun x => |Wv x|) '' stripSet (Dyn.refP ν βt) (800 * (H + 4))) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by
    rw [hSdef]
    apply Real.sSup_nonneg
    rintro _ ⟨x, -, rfl⟩
    exact abs_nonneg _
  have hSle : ∀ x, 0 ≤ x →
      |innerC0 + Pstar (famA canonK canonK' ν βt) * (x - 1)| ≤
        800 * (H + 4) * Real.log (Pstar (famA canonK canonK' ν βt)) → |Wv x| ≤ S := by
    intro x hx h
    rw [hSdef]
    exact le_csSup hbdd ⟨x, ⟨hx, h⟩, rfl⟩
  -- the two reserve integrals
  have hgm : ∀ a : ℝ, Measurable (gw a) := fun a => (continuous_gw a).measurable
  have hIu : IntegrableOn (fun x => Wu x ^ 2 * gw (famA canonK canonK' ν βt / 2) x) (Ioi 0) := by
    refine Integrable.mono' hInt ((hWu.pow_const 2).mul (hgm _)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos _ _).le)]
    have e : gwHalf (refA ν βt) x = gw (famA canonK canonK' ν βt / 2) x := gwHalf_eq _ _
    rw [e]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (Wv x)]) (gw_pos _ _).le
  have hIv : IntegrableOn (fun x => Wv x ^ 2 * gw (famA canonK canonK' ν βt / 2) x) (Ioi 0) := by
    refine Integrable.mono' hInt ((hWv.pow_const 2).mul (hgm _)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos _ _).le)]
    have e : gwHalf (refA ν βt) x = gw (famA canonK canonK' ν βt / 2) x := gwHalf_eq _ _
    rw [e]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (Wu x)]) (gw_pos _ _).le
  obtain ⟨hI, hle⟩ := hmain ν hνI βs βt hs1 ht1 hast Wu Wv hWu hWv hIu hIv S hS0 hSle
  -- translation to the statement layer
  have hcongr : ∀ x ∈ Ioi (0 : ℝ),
      ((√(profEvalE ν βs x))⁻¹ * ((profEvalE ν βt x - profEvalE ν βs x) * Wu x + (profEvalE ν βt x * Dyn.profF ν βt x - profEvalE ν βs x * Dyn.profF ν βs x) * Wv x)) ^ 2 * gw (refA ν βs) x = ((√(exp (asmW canonK canonK' βs ν (mZero canonK canonK' βs ν) x)))⁻¹ * ((exp (asmW canonK canonK' βt ν (mZero canonK canonK' βt ν) x) - exp (asmW canonK canonK' βs ν (mZero canonK canonK' βs ν) x)) * Wu x + (exp (asmW canonK canonK' βt ν (mZero canonK canonK' βt ν) x) * asmF canonK canonK' βt ν (mZero canonK canonK' βt ν) x - exp (asmW canonK canonK' βs ν (mZero canonK canonK' βs ν) x) * asmF canonK canonK' βs ν (mZero canonK canonK' βs ν) x) * Wv x)) ^ 2 * gw (famA canonK canonK' ν βs) x := by
    intro x hx
    have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
    rw [profEvalE_of_nonneg hx0, profEvalE_of_nonneg hx0, profF_of_nonneg hx0,
      profF_of_nonneg hx0]
    rfl
  have hX : xNorm (refA ν βt) (fun x => √(profEvalE ν βt x) * Wu x) =
      √(∫ x in Ioi 0, Real.exp (asmW canonK canonK' βt ν (mZero canonK canonK' βt ν) x) * Wu x ^ 2 * gw (famA canonK canonK' ν βt) x) := by
    unfold xNorm
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
    show (√(profEvalE ν βt x) * Wu x) ^ 2 * gw (refA ν βt) x = _
    rw [mul_pow, Real.sq_sqrt (by rw [profEvalE_of_nonneg hx0]; exact (Real.exp_pos _).le),
      profEvalE_of_nonneg hx0]
    rfl
  have hJu : xTildeNorm (refA ν βt) Wu ^ 2 =
      ∫ x in Ioi 0, Wu x ^ 2 * gw (famA canonK canonK' ν βt / 2) x := by
    unfold xTildeNorm
    rw [Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioi fun x _ =>
      mul_nonneg (sq_nonneg _) (by unfold gwHalf; positivity))]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    show Wu x ^ 2 * gwHalf (refA ν βt) x = _
    rw [gwHalf_eq]; rfl
  have hJv : xTildeNorm (refA ν βt) Wv ^ 2 =
      ∫ x in Ioi 0, Wv x ^ 2 * gw (famA canonK canonK' ν βt / 2) x := by
    unfold xTildeNorm
    rw [Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioi fun x _ =>
      mul_nonneg (sq_nonneg _) (by unfold gwHalf; positivity))]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    show Wv x ^ 2 * gwHalf (refA ν βt) x = _
    rw [gwHalf_eq]; rfl
  have hZ : reactBridgeZ ν βt H (800 * (H + 4)) Wu Wv =
      S + √(∫ x in Ioi 0, Real.exp (asmW canonK canonK' βt ν (mZero canonK canonK' βt ν) x) * Wu x ^ 2 * gw (famA canonK canonK' ν βt) x) +
        Pstar (famA canonK canonK' ν βt) ^ (-H) *
          √((∫ x in Ioi 0, Wu x ^ 2 * gw (famA canonK canonK' ν βt / 2) x) +
            ∫ x in Ioi 0, Wv x ^ 2 * gw (famA canonK canonK' ν βt / 2) x) := by
    rw [← hX, ← hJu, ← hJv, hSdef]
    rfl
  intro as Ps Es Et fs ft δ Hts
  have hI' : IntegrableOn (fun x => ((√(profEvalE ν βs x))⁻¹ * ((profEvalE ν βt x - profEvalE ν βs x) * Wu x + (profEvalE ν βt x * Dyn.profF ν βt x - profEvalE ν βs x * Dyn.profF ν βs x) * Wv x)) ^ 2 * gw (refA ν βs) x) (Ioi 0) :=
    hI.congr_fun (fun x hx => (hcongr x hx).symm) measurableSet_Ioi
  have hI2 : IntegrableOn (fun x => (√(profEvalE ν βs x) * ((√(profEvalE ν βs x))⁻¹ * ((profEvalE ν βt x - profEvalE ν βs x) * Wu x + (profEvalE ν βt x * Dyn.profF ν βt x - profEvalE ν βs x * Dyn.profF ν βs x) * Wv x))) ^ 2 * gw (refA ν βs) x)
      (Ioi 0) := by
    have hdom : IntegrableOn (fun x => (10 ^ 4 * Pstar (famA canonK canonK' ν βs) ^ 2) *
        (((√(profEvalE ν βs x))⁻¹ * ((profEvalE ν βt x - profEvalE ν βs x) * Wu x + (profEvalE ν βt x * Dyn.profF ν βt x - profEvalE ν βs x * Dyn.profF ν βs x) * Wv x)) ^ 2 * gw (refA ν βs) x)) (Ioi 0) := Integrable.const_mul hI' _
    have mEs : AEStronglyMeasurable (fun x => profEvalE ν βs x) (volume.restrict (Ioi 0)) := by
      have h1 : ContinuousOn (fun x => Real.exp (asmW canonK canonK' βs ν
          (mZero canonK canonK' βs ν) x)) (Ici 0) :=
        Real.continuous_exp.comp_continuousOn (hcont βs hsK ν hνI).1
      have h2 := (h1.mono Ioi_subset_Ici_self).aestronglyMeasurable (μ := volume)
        measurableSet_Ioi
      refine h2.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact (profEvalE_of_nonneg (le_of_lt hx)).symm
    have hmeas : AEStronglyMeasurable (fun x => (√(profEvalE ν βs x) * ((√(profEvalE ν βs x))⁻¹ * ((profEvalE ν βt x - profEvalE ν βs x) * Wu x + (profEvalE ν βt x * Dyn.profF ν βt x - profEvalE ν βs x * Dyn.profF ν βs x) * Wv x))) ^ 2 *
        gw (refA ν βs) x) (volume.restrict (Ioi 0)) := by
      have h3 : AEStronglyMeasurable (fun x => profEvalE ν βs x *
          (((√(profEvalE ν βs x))⁻¹ * ((profEvalE ν βt x - profEvalE ν βs x) * Wu x + (profEvalE ν βt x * Dyn.profF ν βt x - profEvalE ν βs x * Dyn.profF ν βs x) * Wv x)) ^ 2 * gw (refA ν βs) x)) (volume.restrict (Ioi 0)) :=
        mEs.mul hI'.aestronglyMeasurable
      refine h3.congr (ae_of_all _ fun x => ?_)
      show profEvalE ν βs x * (((√(profEvalE ν βs x))⁻¹ * ((profEvalE ν βt x - profEvalE ν βs x) * Wu x + (profEvalE ν βt x * Dyn.profF ν βt x - profEvalE ν βs x * Dyn.profF ν βs x) * Wv x)) ^ 2 * gw (refA ν βs) x) =
        (√(profEvalE ν βs x) * ((√(profEvalE ν βs x))⁻¹ * ((profEvalE ν βt x - profEvalE ν βs x) * Wu x + (profEvalE ν βt x * Dyn.profF ν βt x - profEvalE ν βs x * Dyn.profF ν βs x) * Wv x))) ^ 2 * gw (refA ν βs) x
      obtain ⟨hh, hhd⟩ : ∃ hh : ℝ, hh = ((√(profEvalE ν βs x))⁻¹ * ((profEvalE ν βt x - profEvalE ν βs x) * Wu x + (profEvalE ν βt x * Dyn.profF ν βt x - profEvalE ν βs x * Dyn.profF ν βs x) * Wv x)) := ⟨_, rfl⟩
      rw [← hhd, mul_pow,
        Real.sq_sqrt (show (0 : ℝ) ≤ profEvalE ν βs x from (Real.exp_pos _).le)]
      ring
    refine Integrable.mono' hdom hmeas ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine ae_of_all _ fun x hx => ?_
    have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
    have hE := hEle βs hsE ν hνI x hx0
    rw [← profEvalE_of_nonneg hx0] at hE
    obtain ⟨hh, hhd⟩ : ∃ hh : ℝ, hh = ((√(profEvalE ν βs x))⁻¹ * ((profEvalE ν βt x - profEvalE ν βs x) * Wu x + (profEvalE ν βt x * Dyn.profF ν βt x - profEvalE ν βs x * Dyn.profF ν βs x) * Wv x)) := ⟨_, rfl⟩
    rw [← hhd]
    have h5 : 0 ≤ hh ^ 2 * gw (refA ν βs) x := mul_nonneg (sq_nonneg _) (gw_pos _ _).le
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos _ _).le), mul_pow,
      Real.sq_sqrt (show (0 : ℝ) ≤ profEvalE ν βs x from (Real.exp_pos _).le)]
    calc profEvalE ν βs x * hh ^ 2 * gw (refA ν βs) x
        = profEvalE ν βs x * (hh ^ 2 * gw (refA ν βs) x) := by ring
      _ ≤ (10 ^ 4 * Pstar (famA canonK canonK' ν βs) ^ 2) * (hh ^ 2 * gw (refA ν βs) x) :=
          mul_le_mul_of_nonneg_right hE h5
  refine ⟨hI', hI2, ?_⟩
  have hxn : xNorm as Hts = √(∫ x in Ioi 0, ((√(exp (asmW canonK canonK' βs ν (mZero canonK canonK' βs ν) x)))⁻¹ * ((exp (asmW canonK canonK' βt ν (mZero canonK canonK' βt ν) x) - exp (asmW canonK canonK' βs ν (mZero canonK canonK' βs ν) x)) * Wu x + (exp (asmW canonK canonK' βt ν (mZero canonK canonK' βt ν) x) * asmF canonK canonK' βt ν (mZero canonK canonK' βt ν) x - exp (asmW canonK canonK' βs ν (mZero canonK canonK' βs ν) x) * asmF canonK canonK' βs ν (mZero canonK canonK' βs ν) x) * Wv x)) ^ 2 * gw (famA canonK canonK' ν βs) x) := by
    show √(∫ x in Ioi 0, ((√(profEvalE ν βs x))⁻¹ * ((profEvalE ν βt x - profEvalE ν βs x) * Wu x + (profEvalE ν βt x * Dyn.profF ν βt x - profEvalE ν βs x * Dyn.profF ν βs x) * Wv x)) ^ 2 * gw (refA ν βs) x) = _
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi hcongr
  rw [hxn, hZ]
  -- the constants
  have has1 : (1 : ℝ) ≤ as := by
    have := cfs.ha
    show (1 : ℝ) ≤ famA canonK canonK' ν βs
    linarith
  have hPs0 : 0 ≤ Ps := by
    have := cfs.hPb
    show (0 : ℝ) ≤ Pstar (famA canonK canonK' ν βs)
    linarith
  have hδ0 : 0 ≤ δ := abs_nonneg _
  have hN := hNH as (by linarith)
  have hC3 : C₀ * as ^ 3 ≤ NH.eval as := by
    have : 0 ≤ 2000 * as ^ 3 := by positivity
    nlinarith
  have h2000 : 2000 ≤ NH.eval as := by
    have h1 : (1 : ℝ) ≤ as ^ 3 := one_le_pow₀ has1
    have h2 : 0 ≤ C₀ * as ^ 3 := by positivity
    nlinarith
  have hexp : Real.exp (2000 * Ps * δ) ≤ Real.exp (NH.eval as * Ps * δ) := by
    apply Real.exp_le_exp.mpr
    have : 2000 * (Ps * δ) ≤ NH.eval as * (Ps * δ) :=
      mul_le_mul_of_nonneg_right h2000 (mul_nonneg hPs0 hδ0)
    linarith
  have hZ0 : 0 ≤ S + √(∫ x in Ioi 0, Real.exp (asmW canonK canonK' βt ν (mZero canonK canonK' βt ν) x) * Wu x ^ 2 *
      gw (famA canonK canonK' ν βt) x) + Pstar (famA canonK canonK' ν βt) ^ (-H) *
        √((∫ x in Ioi 0, Wu x ^ 2 * gw (famA canonK canonK' ν βt / 2) x) +
          ∫ x in Ioi 0, Wv x ^ 2 * gw (famA canonK canonK' ν βt / 2) x) := by
    have h1 : 0 ≤ Pstar (famA canonK canonK' ν βt) ^ (-H) :=
      Real.rpow_nonneg (by have := cft.hPb; linarith) _
    have h2 := Real.sqrt_nonneg (∫ x in Ioi 0, Real.exp (asmW canonK canonK' βt ν (mZero canonK canonK' βt ν) x) * Wu x ^ 2 *
      gw (famA canonK canonK' ν βt) x)
    have h3 := mul_nonneg h1 (Real.sqrt_nonneg ((∫ x in Ioi 0, Wu x ^ 2 *
      gw (famA canonK canonK' ν βt / 2) x) +
        ∫ x in Ioi 0, Wv x ^ 2 * gw (famA canonK canonK' ν βt / 2) x))
    linarith
  refine hle.trans ?_
  apply mul_le_mul_of_nonneg_right _ hZ0
  have h1 : C₀ * as ^ 3 * δ ≤ NH.eval as * δ := mul_le_mul_of_nonneg_right hC3 hδ0
  exact mul_le_mul h1 hexp (Real.exp_pos _).le (mul_nonneg (by linarith) hδ0)

/-- **Theorem `reactbridgev5:near` (nearby unknown-field reaction difference)** in the form of
`reactbridgev5_near_statement` of the statement layer: for every `H > 0` there are a strip width
`K = K_H`, a polynomial `N_H` and a threshold such that for every sufficiently large pair with
`|a_s − a_t| ≤ 1` and every measurable column `W` with finite `𝔷_{H,K,t}(W)`,
`‖H_{t,s}(W)‖_{X_s} ≤ N_H(a_s)δe^{N_H(a_s)P_sδ}𝔷_{H,K,t}(W)`.  The finiteness of `𝔷` is made
explicit (measurability of `W`, the finite reserve norm, and boundedness of `W_v` on the strip,
without which the real supremum and the integrals of the statement are not the quantities of
the paper), and the membership `H_{t,s}(W) ∈ X_s` is part of the conclusion. -/
theorem reactbridgev5_near_holds {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) {H : ℝ} (hH : 0 < H) :
    ∃ (KH : ℝ) (NH : PosPoly) (βstar : ℝ), 0 < KH ∧ 1 < βstar ∧
      ∀ (βs βt : ℝ), βstar ≤ βs → βstar ≤ βt → |refA ν βs - refA ν βt| ≤ 1 →
        ∀ (Wu Wv : ℝ → ℝ), Measurable Wu → Measurable Wv →
          IntegrableOn (fun x => (Wu x ^ 2 + Wv x ^ 2) * gwHalf (refA ν βt) x) (Ioi 0) →
          BddAbove ((fun x => |Wv x|) '' stripSet (Dyn.refP ν βt) KH) →
          let as := refA ν βs
          let Ps := Dyn.refP ν βs
          let Es := profEvalE ν βs
          let Et := profEvalE ν βt
          let fs := Dyn.profF ν βs
          let ft := Dyn.profF ν βt
          let δ := |Real.log βt - Real.log βs|
          let Hts := fun x =>
            (√(Es x))⁻¹ * ((Et x - Es x) * Wu x + (Et x * ft x - Es x * fs x) * Wv x)
          IntegrableOn (fun x => Hts x ^ 2 * gw as x) (Ioi 0) ∧
          xNorm as Hts ≤
            NH.eval as * δ * Real.exp (NH.eval as * Ps * δ) * reactBridgeZ ν βt H KH Wu Wv := by
  obtain ⟨NH, βstar, hβ, h⟩ := reactbridgev5_near_explicit hν1 hν2 hH
  refine ⟨800 * (H + 4), NH, βstar, by positivity, hβ, ?_⟩
  intro βs βt hs ht hast Wu Wv hWu hWv hInt hbdd
  obtain ⟨h1, -, h3⟩ := h βs βt hs ht hast Wu Wv hWu hWv hInt hbdd
  exact ⟨h1, h3⟩

end ThermoBlowup.DynCold
