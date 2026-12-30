/-
# Ordered logarithmic cutoffs and strip observations (Lemma `mixedsourcev4:cuts`)

> Two profiles `s, t` of the constructed family, with
> `η_j(x) = c₀ + P_j(x - 1)` and `x_j(K) = 1 + (K log P_j - c₀)/P_j`.
>
> **Lemma `mixedsourcev4:cuts`.** Under `R^{-1} ≤ P_s/P_t ≤ R` (part of
> `mixedsourcev4:near`), choose fixed `K_in > 0` and `K_out ≥ 4R(K_in + |c₀| + 1)`. For all
> sufficiently large profiles, `x_s(K_out) ≥ x_t(K_in)`. Also for each fixed `K > 0` there is a
> fixed `K' > 0`, depending only on `K, R, c₀`, such that
> `{x : |η_s(x)| ≤ K log P_s} ⊂ {x : |η_t(x)| ≤ K' log P_t}`.

"Sufficiently large" is made explicit: `log P_s, log P_t ≥ max(1, log R)` suffices (this gives
`log P_s, log P_t ≥ 1` and a ratio of logarithms in `[1/2, 2]`, as in the proof), and
`K' = 2RK + (R+1)|c₀| + 1` as in the paper.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Real

namespace ThermoBlowup

/-- The inner coordinate `η_j(x) = c₀ + P_j(x - 1)`. -/
noncomputable def etaCoord (c₀ P x : ℝ) : ℝ := c₀ + P * (x - 1)

/-- The physical cutoff `x_j(K) = 1 + (K log P_j - c₀)/P_j`. -/
noncomputable def cutX (c₀ P K : ℝ) : ℝ := 1 + (K * log P - c₀) / P

/-- `η_j(x_j(K)) = K log P_j`. -/
lemma etaCoord_cutX {c₀ P K : ℝ} (hP : 0 < P) : etaCoord c₀ P (cutX c₀ P K) = K * log P := by
  unfold etaCoord cutX; field_simp; ring

/-- Comparable logarithms: if `P_t/P_s ≤ R` and `log P_s ≥ max(1, log R)`, then
`log P_t ≤ 2 log P_s`. -/
lemma log_le_two_mul_log {R Ps Pt : ℝ} (hPs : 0 < Ps) (hPt : 0 < Pt) (hnear : Pt / Ps ≤ R)
    (hls : max 1 (log R) ≤ log Ps) : log Pt ≤ 2 * log Ps := by
  have h1 : log Pt - log Ps ≤ log R := by
    rw [← log_div hPt.ne' hPs.ne']
    exact log_le_log (div_pos hPt hPs) hnear
  have h2 : log R ≤ log Ps := le_trans (le_max_right _ _) hls
  linarith

/-- **Lemma `mixedsourcev4:cuts`.** With `R ≥ 1`, `R^{-1} ≤ P_s/P_t ≤ R`, `K_in > 0`,
`K_out ≥ 4R(K_in + |c₀| + 1)` and `log P_s, log P_t ≥ max(1, log R)`:
the cutoffs are ordered, `x_t(K_in) ≤ x_s(K_out)`, and every strip
`{|η_s| ≤ K log P_s}` lies in `{|η_t| ≤ K' log P_t}` with `K' = 2RK + (R+1)|c₀| + 1`. -/
theorem log_cutoffs {R c₀ Kin Kout Ps Pt : ℝ} (hR : 1 ≤ R) (hKin : 0 < Kin)
    (hKout : 4 * R * (Kin + |c₀| + 1) ≤ Kout) (hPs : 0 < Ps) (hPt : 0 < Pt)
    (hnear1 : Ps / Pt ≤ R) (hnear2 : Pt / Ps ≤ R)
    (hls : max 1 (log R) ≤ log Ps) (hlt : max 1 (log R) ≤ log Pt) :
    cutX c₀ Pt Kin ≤ cutX c₀ Ps Kout ∧
      ∀ K : ℝ, 0 < K → ∀ x : ℝ, |etaCoord c₀ Ps x| ≤ K * log Ps →
        |etaCoord c₀ Pt x| ≤ (2 * R * K + (R + 1) * |c₀| + 1) * log Pt := by
  have hls1 : 1 ≤ log Ps := le_trans (le_max_left _ _) hls
  have hlt1 : 1 ≤ log Pt := le_trans (le_max_left _ _) hlt
  have hts : log Pt ≤ 2 * log Ps := log_le_two_mul_log hPs hPt hnear2 hls
  have hst : log Ps ≤ 2 * log Pt := log_le_two_mul_log hPt hPs hnear1 hlt
  have hc0 : 0 ≤ |c₀| := abs_nonneg c₀
  constructor
  · -- the cutoff order
    unfold cutX
    rw [add_le_add_iff_left, div_le_div_iff₀ hPt hPs]
    have hPsPt : Ps ≤ R * Pt := by rw [div_le_iff₀ hPt] at hnear1; linarith
    have hA : 0 ≤ Kin * log Pt + |c₀| := by positivity
    have s1 : (Kin * log Pt - c₀) * Ps ≤ (Kin * log Pt + |c₀|) * Ps :=
      mul_le_mul_of_nonneg_right (by linarith [neg_le_abs c₀]) hPs.le
    have s2 : (Kin * log Pt + |c₀|) * Ps ≤ (Kin * log Pt + |c₀|) * (R * Pt) :=
      mul_le_mul_of_nonneg_left hPsPt hA
    have s3 : Kin * log Pt + |c₀| ≤ (2 * Kin + |c₀|) * log Ps := by
      have e1 : Kin * log Pt ≤ Kin * (2 * log Ps) := mul_le_mul_of_nonneg_left hts hKin.le
      have e2 : |c₀| ≤ |c₀| * log Ps := by nlinarith
      nlinarith
    have s4 : R * (2 * Kin + |c₀|) ≤ Kout - |c₀| := by nlinarith
    have hlP : 0 ≤ log Ps * Pt := by positivity
    have s5 : (Kin * log Pt + |c₀|) * (R * Pt) ≤ (Kout - |c₀|) * (log Ps * Pt) := by
      have t1 : (Kin * log Pt + |c₀|) * (R * Pt) ≤ (2 * Kin + |c₀|) * log Ps * (R * Pt) :=
        mul_le_mul_of_nonneg_right s3 (by positivity)
      have t2 : (2 * Kin + |c₀|) * log Ps * (R * Pt) = R * (2 * Kin + |c₀|) * (log Ps * Pt) := by
        ring
      have t3 : R * (2 * Kin + |c₀|) * (log Ps * Pt) ≤ (Kout - |c₀|) * (log Ps * Pt) :=
        mul_le_mul_of_nonneg_right s4 hlP
      linarith
    have s6 : (Kout - |c₀|) * (log Ps * Pt) ≤ (Kout * log Ps - c₀) * Pt := by
      have : -(|c₀| * log Ps) ≤ -c₀ := by nlinarith [le_abs_self c₀]
      nlinarith
    linarith
  · -- the strip inclusion
    intro K hK x hx
    have hrel : etaCoord c₀ Pt x = c₀ + Pt / Ps * (etaCoord c₀ Ps x - c₀) := by
      unfold etaCoord; field_simp; ring
    rw [hrel]
    have h1 : |Pt / Ps * (etaCoord c₀ Ps x - c₀)| ≤ R * (K * log Ps + |c₀|) := by
      rw [abs_mul, abs_of_pos (div_pos hPt hPs)]
      have : |etaCoord c₀ Ps x - c₀| ≤ K * log Ps + |c₀| := by
        calc |etaCoord c₀ Ps x - c₀| ≤ |etaCoord c₀ Ps x| + |c₀| := abs_sub _ _
          _ ≤ _ := by linarith
      exact mul_le_mul hnear2 this (abs_nonneg _) (by linarith)
    have e1 : R * K * log Ps ≤ 2 * R * K * log Pt := by
      have := mul_le_mul_of_nonneg_left hst (by positivity : (0 : ℝ) ≤ R * K)
      linarith
    have e2 : (R + 1) * |c₀| ≤ (R + 1) * |c₀| * log Pt := by
      have h0 : 0 ≤ (R + 1) * |c₀| := by positivity
      nlinarith
    calc |c₀ + Pt / Ps * (etaCoord c₀ Ps x - c₀)|
        ≤ |c₀| + |Pt / Ps * (etaCoord c₀ Ps x - c₀)| := abs_add_le _ _
      _ ≤ |c₀| + R * (K * log Ps + |c₀|) := by linarith
      _ ≤ (2 * R * K + (R + 1) * |c₀| + 1) * log Pt := by nlinarith

end ThermoBlowup
