/-
# Lemma `extcutv4:relative`, I: the regional derivative facts

The relative comparison of Lemma `extcutv4:relative` uses, besides the facts collected in
`AsmFacts`, the derivative information of the regional solutions at the matching zero:

* on the middle interval (`ℓ < x ≤ R`, `ζ = c₀ + P_b(x - 1) ∈ (-Z, Z]`), the zone solution of
  Lemma `zonev3:nonlinear` has `F' < 0`, `|D'| ≤ (C₀ + 13)ε/Z` and the energy estimate
  `|F'² - e^DF(F)| ≤ 25(C₀ + 4)εe^DF(F)`, where `f = F(ζ)`, `f' = P_bF'(ζ)`,
  `w = w_* - F(ζ) + D(ζ)` and `w' = P_b(-F' + D')(ζ)`;
* on the hot half-line (`x > R`), `|w'| ≤ 3/x` (from `|w' - v_a| ≤ δ_β/x²` and
  `-2/x ≤ v_a ≤ -2/x + 2/(ax³)`) and the Riccati representation
  `|-f'/f - ρ_r| ≤ 6/x` of `hotv3:construction`.

The energy estimate is dropped by `ZoneOut`; it is recovered for the chosen middle solution from
the uniqueness part of `zone_nonlinear` (`zoneSol_energy`).  The mean value inequality with the
derivative bound only on the open interval is `abs_sub_le_of_hasDerivAt_Ioo`.
-/
import ThermoBlowup.ExtTails

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-- **The energy estimate for the chosen middle solution**:
`|F'² - e^DF(F)| ≤ 25(C₀ + 4)εe^DF(F)` on `[-Z, Z]`. -/
lemma zoneSol_energy {ν a P μ c Z s lam C₀ u p : ℝ} (H : ZoneHyp ν a P μ c Z s lam C₀ u p) :
    ∀ η ∈ Icc (-Z) Z, |(zoneSol ν a P μ c Z s lam C₀ u p).2.1 η ^ 2 -
        exp ((zoneSol ν a P μ c Z s lam C₀ u p).2.2.1 η) *
          innerF ((zoneSol ν a P μ c Z s lam C₀ u p).1 η)| ≤
      25 * (C₀ + 4) * zEps a P Z * (exp ((zoneSol ν a P μ c Z s lam C₀ u p).2.2.1 η) *
          innerF ((zoneSol ν a P μ c Z s lam C₀ u p).1 η)) := by
  obtain ⟨f, f', d, d', -, -, -, -, -, h5, -, -, huniq⟩ := zone_nonlinear H
  obtain ⟨hsol', g1, g2, g3, g4, -⟩ := zoneSol_spec H
  intro η hη
  obtain ⟨e1, e2, e3, -⟩ := huniq _ _ _ _ hsol' g1 g2 g3 g4 η hη
  rw [e1, e2, e3]
  exact (h5 η hη).2.2.2.2.1

/-- The energy estimate for the middle solution at the hot edge data. -/
lemma zoneAt_energy {C₀ c₀ β ν a μ lam s : ℝ} (h : HotReg C₀ c₀ β ν a μ lam s) :
    ∀ η ∈ Icc (-cutZ β) (cutZ β), |(zoneAt C₀ c₀ β ν a μ lam s).2.1 η ^ 2 -
        exp ((zoneAt C₀ c₀ β ν a μ lam s).2.2.1 η) *
          innerF ((zoneAt C₀ c₀ β ν a μ lam s).1 η)| ≤
      25 * (3 * 10 ^ 9 + 4) * zEps a (Pstar a) (cutZ β) *
        (exp ((zoneAt C₀ c₀ β ν a μ lam s).2.2.1 η) *
          innerF ((zoneAt C₀ c₀ β ν a μ lam s).1 η)) :=
  zoneSol_energy h.zoneHyp

/-- Comparison of increments with the derivative inequality only on the open interval. -/
lemma sub_le_sub_of_hasDerivAt_le_Ioo {φ ψ φ' ψ' : ℝ → ℝ} {x X : ℝ} (hxX : x ≤ X)
    (hφ : ∀ t ∈ Icc x X, HasDerivAt φ (φ' t) t) (hψ : ∀ t ∈ Icc x X, HasDerivAt ψ (ψ' t) t)
    (hle : ∀ t ∈ Ioo x X, φ' t ≤ ψ' t) : φ X - φ x ≤ ψ X - ψ x := by
  have hmono : MonotoneOn (fun t => ψ t - φ t) (Icc x X) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc x X) ?_ ?_ ?_
    · intro t ht
      exact ((hψ t ht).fun_sub (hφ t ht)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact ((hψ t (Ioo_subset_Icc_self ht)).fun_sub
        (hφ t (Ioo_subset_Icc_self ht))).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [((hψ t (Ioo_subset_Icc_self ht)).fun_sub (hφ t (Ioo_subset_Icc_self ht))).deriv]
      linarith [hle t ht]
  have := hmono (left_mem_Icc.mpr hxX) (right_mem_Icc.mpr hxX) hxX
  simp only at this
  linarith

/-- `|φ(X) - φ(x)| ≤ M(X - x)` from `|φ'| ≤ M` on the open interval. -/
lemma abs_sub_le_of_hasDerivAt_Ioo {φ φ' : ℝ → ℝ} {x X M : ℝ} (hxX : x ≤ X)
    (hφ : ∀ t ∈ Icc x X, HasDerivAt φ (φ' t) t) (hb : ∀ t ∈ Ioo x X, |φ' t| ≤ M) :
    |φ X - φ x| ≤ M * (X - x) := by
  have hlin : ∀ k : ℝ, ∀ t, HasDerivAt (fun t => k * t) k t := fun k t => by
    simpa using (hasDerivAt_id t).const_mul k
  have h1 := sub_le_sub_of_hasDerivAt_le_Ioo (φ := φ) (φ' := φ') (ψ := fun t => M * t)
    (ψ' := fun _ => M) hxX hφ (fun t _ => hlin M t)
    (fun t ht => (le_abs_self _).trans (hb t ht))
  have h2 := sub_le_sub_of_hasDerivAt_le_Ioo (φ := fun t => -M * t) (φ' := fun _ => -M) (ψ := φ)
    (ψ' := φ') hxX (fun t _ => hlin (-M) t) hφ
    (fun t ht => by have := neg_abs_le (φ' t); linarith [hb t ht])
  rw [abs_le]
  constructor <;> nlinarith

variable {K K' : ℝ → ℝ → ℝ} {β ν : ℝ} {y : V5}

/-- **The regional derivative facts at the matching zero.** -/
structure RelFacts (K K' : ℝ → ℝ → ℝ) (β ν : ℝ) (y : V5) : Prop where
  midF' : ∀ ξ, aEll β y < ξ → ξ ≤ aR β y → asmF' K K' β ν y ξ < 0
  midD' : ∀ ξ, aEll β y < ξ → ξ ≤ aR β y →
    |asmW' K K' β ν y ξ + asmF' K K' β ν y ξ| ≤
      Pstar y.2.2.2.1 * ((3 * 10 ^ 9 + 13) * zEps y.2.2.2.1 (Pstar y.2.2.2.1) (cutZ β) / cutZ β)
  midEn : ∀ ξ, aEll β y < ξ → ξ ≤ aR β y →
    |(asmF' K K' β ν y ξ / Pstar y.2.2.2.1) ^ 2 -
        exp (asmW K K' β ν y ξ - log (ν * Pstar y.2.2.2.1 ^ 2 / 2) + asmF K K' β ν y ξ) *
          innerF (asmF K K' β ν y ξ)| ≤
      25 * (3 * 10 ^ 9 + 4) * zEps y.2.2.2.1 (Pstar y.2.2.2.1) (cutZ β) *
        (exp (asmW K K' β ν y ξ - log (ν * Pstar y.2.2.2.1 ^ 2 / 2) + asmF K K' β ν y ξ) *
          innerF (asmF K K' β ν y ξ))
  hotW' : ∀ ξ > aR β y, |asmW' K K' β ν y ξ| ≤ 3 / ξ
  hotRic : ∀ ξ > aR β y, |-asmF' K K' β ν y ξ / asmF K K' β ν y ξ -
    rhoR ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) (fun t => exp (asmW K K' β ν y t)) ξ| ≤ 6 / ξ

set_option maxHeartbeats 4000000 in
/-- **The regional derivative facts hold at the matching zero** for every sufficiently large
`β`, together with `AsmFacts`. -/
theorem rel_facts (hF : ColdFamily K K') :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ y ∈ (matchData K K' β ν).box,
      (matchData K K' β ν).Gt y = 0 → AsmFacts K K' β ν y ∧ RelFacts K K' β ν y := by
  obtain ⟨βI, hI⟩ := input_facts hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  refine ⟨max βI βA, fun β hβ ν hν y hy hG => ?_⟩
  have F := hA β (le_trans (le_max_right _ _) hβ) ν hν y hy hG
  refine ⟨F, ?_⟩
  have I := hI β (le_trans (le_max_left _ _) hβ) ν hν
  have S := I.S
  obtain ⟨h1, h2, hz, ha, -, -⟩ := I.box_mem hy
  have ha0 : 0 < y.2.2.2.1 := S.a_pos ha
  have hP : 0 < Pstar y.2.2.2.1 := Pstar_pos ha0
  have hμ := I.hμ _ ha _ hz
  have hreg := I.hotBox.reg ha hμ.1 hμ.2 h1 h2
  obtain ⟨-, -, -, hHcw, hHric, -⟩ := hotSol_spec hreg
  have hMid := zoneAt_spec hreg
  unfold ZoneOut at hMid
  obtain ⟨-, -, -, -, -, hMpt, -, -⟩ := hMid
  have hEn := zoneAt_energy hreg
  have hMpt' : ∀ η ∈ Icc (-cutZ β) (cutZ β), 0 < (mPiece K β ν y).1 η ∧
      (mPiece K β ν y).2.1 η < 0 ∧
      |(mPiece K β ν y).2.2.1 η - 2 * log y.1| ≤
        2 * (3 * 10 ^ 9 + 13) * zEps y.2.2.2.1 (Pstar y.2.2.2.1) (cutZ β) ∧
      |(mPiece K β ν y).2.2.2 η| ≤
        (3 * 10 ^ 9 + 13) * zEps y.2.2.2.1 (Pstar y.2.2.2.1) (cutZ β) / cutZ β ∧
      ∃ Δ, (mPiece K β ν y).1 η = innerTheta (y.1 * (η + Δ - y.2.1)) ∧
        |Δ| ≤ 70 * (3 * 10 ^ 9 + 5) * zEps y.2.2.2.1 (Pstar y.2.2.2.1) (cutZ β) * cutZ β :=
    hMpt
  have hEn' : ∀ η ∈ Icc (-cutZ β) (cutZ β), |(mPiece K β ν y).2.1 η ^ 2 -
      exp ((mPiece K β ν y).2.2.1 η) * innerF ((mPiece K β ν y).1 η)| ≤
      25 * (3 * 10 ^ 9 + 4) * zEps y.2.2.2.1 (Pstar y.2.2.2.1) (cutZ β) *
        (exp ((mPiece K β ν y).2.2.1 η) * innerF ((mPiece K β ν y).1 η)) := hEn
  have hηmem : ∀ ξ, aEll β y < ξ → ξ ≤ aR β y →
      innerC0 + Pstar y.2.2.2.1 * (ξ - 1) ∈ Icc (-cutZ β) (cutZ β) := by
    intro ξ h h'
    constructor
    · rw [← F.hηℓ]
      have := mul_le_mul_of_nonneg_left (sub_le_sub_right h.le 1) hP.le; linarith
    · rw [← F.hηR]
      have := mul_le_mul_of_nonneg_left (sub_le_sub_right h' 1) hP.le; linarith
  have hℓR : aEll β y ≤ aR β y := by linarith [F.hℓ1, F.hR1]
  have hwst : ∀ ξ, aEll β y < ξ → ξ ≤ aR β y →
      asmW K K' β ν y ξ - log (ν * Pstar y.2.2.2.1 ^ 2 / 2) + asmF K K' β ν y ξ =
        (mPiece K β ν y).2.2.1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) := by
    intro ξ h h'
    have hfm : asmF K K' β ν y ξ =
        (mPiece K β ν y).1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) := glue3_mid h h'
    have hwm : asmW K K' β ν y ξ = log (ν * Pstar y.2.2.2.1 ^ 2 / 2) -
        (mPiece K β ν y).1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) +
        (mPiece K β ν y).2.2.1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) := glue3_mid h h'
    rw [hfm, hwm]; ring
  have hδ1 : hotδ β ≤ 1 := by
    unfold hotδ
    exact exp_le_one_iff.mpr (by have := F.hlog; nlinarith)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `f' < 0` on the middle interval
    intro ξ h h'
    have hf'm : asmF' K K' β ν y ξ =
        Pstar y.2.2.2.1 * (mPiece K β ν y).2.1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) :=
      glue3_mid h h'
    obtain ⟨-, hneg, -⟩ := hMpt' _ (hηmem ξ h h')
    rw [hf'm]; exact mul_neg_of_pos_of_neg hP hneg
  · -- `|w' + f'| = P_b|D'|`
    intro ξ h h'
    have hf'm : asmF' K K' β ν y ξ =
        Pstar y.2.2.2.1 * (mPiece K β ν y).2.1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) :=
      glue3_mid h h'
    have hw'm : asmW' K K' β ν y ξ = Pstar y.2.2.2.1 *
        (-(mPiece K β ν y).2.1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) +
          (mPiece K β ν y).2.2.2 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1))) := glue3_mid h h'
    obtain ⟨-, -, -, hd', -⟩ := hMpt' _ (hηmem ξ h h')
    rw [hf'm, hw'm]
    have e : Pstar y.2.2.2.1 * (-(mPiece K β ν y).2.1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) +
          (mPiece K β ν y).2.2.2 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1))) +
        Pstar y.2.2.2.1 * (mPiece K β ν y).2.1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) =
        Pstar y.2.2.2.1 * (mPiece K β ν y).2.2.2 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) := by ring
    rw [e, abs_mul, abs_of_pos hP]
    exact mul_le_mul_of_nonneg_left hd' hP.le
  · -- the energy estimate
    intro ξ h h'
    have hf'm : asmF' K K' β ν y ξ =
        Pstar y.2.2.2.1 * (mPiece K β ν y).2.1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) :=
      glue3_mid h h'
    have hfm : asmF K K' β ν y ξ =
        (mPiece K β ν y).1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) := glue3_mid h h'
    rw [hwst ξ h h', hf'm, hfm, mul_div_cancel_left₀ _ hP.ne']
    exact hEn' _ (hηmem ξ h h')
  · -- `|w'| ≤ 3/ξ` on the hot half-line
    intro ξ hξ
    have hw' : asmW' K K' β ν y ξ = (hPiece K β ν y).2.2.2 ξ := glue3_right hℓR hξ
    have hξ1 : 1 ≤ ξ := by linarith [F.hR1]
    have hξ0 : 0 < ξ := by linarith
    rw [hw']
    have hc : |(hPiece K β ν y).2.2.2 ξ - vA y.2.2.2.1 ξ| ≤ hotδ β / ξ ^ 2 := hHcw ξ hξ.le
    have hv1 := vA_ge ha0 hξ0
    have hv2 := vA_le ha0 hξ0
    have ha1 : (2 : ℝ) ≤ y.2.2.2.1 := by linarith [F.ha]
    have h3 : 2 / (y.2.2.2.1 * ξ ^ 3) ≤ 1 / ξ := by
      rw [div_le_div_iff₀ (by positivity) hξ0]
      have h4 : ξ ≤ ξ ^ 3 := by nlinarith
      have h7 : 2 * ξ ^ 3 ≤ y.2.2.2.1 * ξ ^ 3 :=
        mul_le_mul_of_nonneg_right ha1 (by positivity)
      linarith
    have h5 : hotδ β / ξ ^ 2 ≤ 1 / ξ := by
      rw [div_le_div_iff₀ (by positivity) hξ0]
      have : hotδ β * ξ ≤ 1 * ξ := mul_le_mul_of_nonneg_right hδ1 hξ0.le
      nlinarith
    have h6 : 2 / ξ + 1 / ξ = 3 / ξ := by ring
    have hu : 0 ≤ 1 / ξ := by positivity
    have h7 : 2 / ξ = 2 * (1 / ξ) := by ring
    have h8 : 3 / ξ = 3 * (1 / ξ) := by ring
    rw [abs_le] at hc ⊢
    constructor <;> linarith [hc.1, hc.2]
  · -- the Riccati representation on the hot half-line
    intro ξ hξ
    have hf : asmF K K' β ν y ξ = (hPiece K β ν y).1 ξ := glue3_right hℓR hξ
    have hf' : asmF' K K' β ν y ξ = (hPiece K β ν y).2.1 ξ := glue3_right hℓR hξ
    have hw : asmW K K' β ν y ξ = (hPiece K β ν y).2.2.1 ξ := glue3_right hℓR hξ
    have hrho : rhoR ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1)
        (fun t => exp (asmW K K' β ν y t)) ξ = rhoR ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1)
        (fun t => exp ((hPiece K β ν y).2.2.1 t)) ξ := by
      simp only [rhoR, Qf, hw]
    rw [hf, hf', hrho]
    exact hHric ξ hξ.le

end ThermoBlowup
