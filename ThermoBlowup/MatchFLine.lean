/-
# The matching map at a fixed cut along lines in `(β, y)`

* `MatchInputs.Gt_differentiableAt`: along a curve `r ↦ (M r, y r)` of matching inputs with fixed
  `Z, c₀` whose regional data, `Λ` and `w_*` are differentiable, and where the interface
  quantities are positive, the exact matching map `G̃` is differentiable.
* `MatchHyp.Gt_lip`: `G̃` is Lipschitz on the matching box (with constant `10`, sup norms).
-/
import ThermoBlowup.FixedCutCurves

open Real Set Filter Topology Metric MeasureTheory intervalIntegral

namespace ThermoBlowup

namespace MatchInputs

set_option maxHeartbeats 4000000 in
/-- **Differentiability of `G̃` along a curve of inputs.** -/
theorem Gt_differentiableAt {M : ℝ → MatchInputs} {y : ℝ → V5} {r₀ : ℝ}
    (hZ : ∀ r, (M r).Z = (M r₀).Z) (hc : ∀ r, (M r).c₀ = (M r₀).c₀)
    (hy : DifferentiableAt ℝ y r₀)
    (hl1 : DifferentiableAt ℝ (fun r => (M r).l1 (y r)) r₀)
    (hl2 : DifferentiableAt ℝ (fun r => (M r).l2 (y r)) r₀)
    (hl3 : DifferentiableAt ℝ (fun r => (M r).l3 (y r)) r₀)
    (he1 : DifferentiableAt ℝ (fun r => (M r).e1 (y r)) r₀)
    (he2 : DifferentiableAt ℝ (fun r => (M r).e2 (y r)) r₀)
    (hde : DifferentiableAt ℝ (fun r => (M r).de (y r)) r₀)
    (hdEta : DifferentiableAt ℝ (fun r => (M r).dEta (y r)) r₀)
    (hR5 : DifferentiableAt ℝ (fun r => (M r).R5 (y r)) r₀)
    (hΛ : DifferentiableAt ℝ (fun r => (M r).Λ (y r).2.2.2.1 (y r).2.2.1) r₀)
    (hws : DifferentiableAt ℝ (fun r => (M r).ws (y r).2.2.2.1) r₀)
    (hlam : 0 < (y r₀).1) (hhh : 0 < (M r₀).hh (y r₀)) (hfzo : 0 < (M r₀).fzo (y r₀))
    (huzo : 0 < (M r₀).uzo (y r₀)) (hupo : 0 < (M r₀).upo (y r₀)) :
    DifferentiableAt ℝ (fun r => (M r).Gt (y r)) r₀ := by
  -- the coordinates
  have y1 : DifferentiableAt ℝ (fun r => (y r).1) r₀ := hy.fst
  have y2 : DifferentiableAt ℝ (fun r => (y r).2.1) r₀ := hy.snd.fst
  have y3 : DifferentiableAt ℝ (fun r => (y r).2.2.1) r₀ := hy.snd.snd.fst
  have y5 : DifferentiableAt ℝ (fun r => (y r).2.2.2.2) r₀ := hy.snd.snd.snd.snd
  -- the interface quantities
  have dhh : DifferentiableAt ℝ (fun r => (M r).hh (y r)) r₀ := by
    have : (fun r => (M r).hh (y r)) = fun r => (y r).2.2.1 + (M r₀).Z := by
      funext r; show (y r).2.2.1 + (M r).Z = _; rw [hZ r]
    rw [this]; exact y3.add_const _
  have dfzo : DifferentiableAt ℝ (fun r => (M r).fzo (y r)) r₀ := by
    have : (fun r => (M r).fzo (y r)) =
        fun r => (M r₀).c₀ + (y r).1 * ((M r₀).Z + (y r).2.1) + (M r).e1 (y r) := by
      funext r; show (M r).c₀ + (y r).1 * ((M r).Z + (y r).2.1) + (M r).e1 (y r) = _
      rw [hZ r, hc r]
    rw [this]
    exact ((differentiableAt_const _).add (y1.mul ((differentiableAt_const _).add y2))).add he1
  have dfzoEta : DifferentiableAt ℝ (fun r => (M r).fzoEta (y r)) r₀ :=
    (y1.mul ((differentiableAt_const _).add he2)).neg
  have duzo : DifferentiableAt ℝ (fun r => (M r).uzo (y r)) r₀ :=
    dfzoEta.neg.div dfzo hfzo.ne'
  have dupo : DifferentiableAt ℝ (fun r => (M r).upo (y r)) r₀ :=
    ((differentiableAt_const _).add hl2).div dhh hhh.ne'
  have dfpo : DifferentiableAt ℝ (fun r => (M r).fpo (y r)) r₀ :=
    (hΛ.exp.mul dhh).mul hl1.exp
  have hfpo : 0 < (M r₀).fpo (y r₀) := by
    show 0 < exp ((M r₀).Λ (y r₀).2.2.2.1 (y r₀).2.2.1) * (M r₀).hh (y r₀) *
      exp ((M r₀).l1 (y r₀))
    positivity
  -- the five components
  have g1 : DifferentiableAt ℝ (fun r => (M r).G1 (y r)) r₀ :=
    ((dfzo.mul duzo).div (dfpo.mul dupo) (mul_pos hfpo hupo).ne').log
      (div_pos (mul_pos hfzo huzo) (mul_pos hfpo hupo)).ne'
  have g2 : DifferentiableAt ℝ (fun r => (M r).G2 (y r)) r₀ :=
    (duzo.div dupo hupo.ne').log (div_pos huzo hupo).ne'
  have g3 : DifferentiableAt ℝ (fun r => (M r).G3 (y r)) r₀ := by
    have : (fun r => (M r).G3 (y r)) = fun r => (M r₀).Z * (y r).2.2.2.2 -
        ((M r).ws (y r).2.2.2.1 - (M r).fzo (y r) + (2 * log (y r).1 + (M r).de (y r))) := by
      funext r; show (M r).Z * (y r).2.2.2.2 - _ = _; rw [hZ r]; rfl
    rw [this]
    exact ((differentiableAt_const _).mul y5).sub
      ((hws.sub dfzo).add (((y1.log hlam.ne').const_mul 2).add hde))
  have g4 : DifferentiableAt ℝ (fun r => (M r).G4 (y r)) r₀ :=
    (dfzoEta.neg.add hdEta).sub ((differentiableAt_const _).add hl3)
  have g5 : DifferentiableAt ℝ (fun r => (M r).G5 (y r)) r₀ := by
    have : (fun r => (M r).G5 (y r)) =
        fun r => (y r).1 * ((y r).2.1 - (M r₀).c₀) + (M r₀).c₀ + (M r).R5 (y r) := by
      funext r; show (y r).1 * ((y r).2.1 - (M r).c₀) + (M r).c₀ + (M r).R5 (y r) = _
      rw [hc r]
    rw [this]
    exact ((y1.mul (y2.sub_const _)).add_const _).add hR5
  have e : (fun r => (M r).Gt (y r)) = fun r => ((M r).G4 (y r), (M r).G5 (y r),
      (M r₀).Z * (M r).G2 (y r), (M r).G1 (y r), (M r).G3 (y r) / (M r₀).Z) := by
    funext r; show ((M r).G4 (y r), (M r).G5 (y r), (M r).Z * (M r).G2 (y r), (M r).G1 (y r),
      (M r).G3 (y r) / (M r).Z) = _
    rw [hZ r]
  rw [e]
  exact g4.prodMk (g5.prodMk (((differentiableAt_const _).mul g2).prodMk
    (g1.prodMk (g3.div_const _))))

end MatchInputs

namespace MatchHyp

variable {M : MatchInputs}

set_option maxHeartbeats 4000000 in
/-- **`G̃` is Lipschitz on the matching box**, `dist (G̃ y) (G̃ y') ≤ 10 dist y y'`. -/
theorem Gt_lip (H : MatchHyp M) {y y' : V5} (hy : y ∈ M.box) (hy' : y' ∈ M.box) :
    dist (M.Gt y) (M.Gt y') ≤ 10 * dist y y' := by
  obtain ⟨q1, q2, q3, q4, q5⟩ := H.Gt_eq hy
  obtain ⟨q1', q2', q3', q4', q5'⟩ := H.Gt_eq hy'
  obtain ⟨E1l, E2l, E3l, E4l, E5l⟩ := H.E_lip hy hy'
  set D := dist y y' with hD
  have hD0 : 0 ≤ D := dist_nonneg
  obtain ⟨c1, c2, c3, c4, c5⟩ := le_dist5 y y'
  rw [← hD] at c1 c2 c3 c4 c5
  have hℒ := H.ℒ_le
  have hκ := H.κ_nonneg
  have hZ0 := H.Z_pos
  have hZ := H.hZ
  have hℒ0 : 0 ≤ M.C * M.ε * M.Z ^ 4 * M.Z := by positivity
  have hE : 5 * (M.C * M.ε * M.Z ^ 4 * M.Z) * D ≤ D / 100 := by nlinarith
  obtain ⟨hl1, hl2⟩ := H.lam_bounds hy
  obtain ⟨hl1', hl2'⟩ := H.lam_bounds hy'
  obtain ⟨hs1, hs2⟩ := H.s_bounds hy
  obtain ⟨hs1', hs2'⟩ := H.s_bounds hy'
  have hc := abs_le.mp H.hc₀
  -- the log of `λ`
  have hlog : |log y.1 - log y'.1| ≤ |y.1 - y'.1| / (9 / 10) :=
    abs_log_sub_le (by norm_num) hl1' hl1 |>.trans_eq' (by rw [abs_sub_comm (log y.1)])
      |>.trans (by rw [abs_sub_comm]) |>.trans le_rfl
  refine dist5_le (M := 10 * D) ?_ ?_ ?_ ?_ ?_
  · rw [q1, q1']
    have e : y.1 - 1 + M.E1 y - (y'.1 - 1 + M.E1 y') = (y.1 - y'.1) + (M.E1 y - M.E1 y') := by
      ring
    rw [e]
    have := abs_add_le (y.1 - y'.1) (M.E1 y - M.E1 y')
    linarith
  · rw [q2, q2']
    have e : y.1 * (y.2.1 - M.c₀) + M.c₀ + M.E2 y - (y'.1 * (y'.2.1 - M.c₀) + M.c₀ + M.E2 y') =
        (y.1 - y'.1) * (y.2.1 - M.c₀) + y'.1 * (y.2.1 - y'.2.1) + (M.E2 y - M.E2 y') := by ring
    rw [e]
    have k1 : |(y.1 - y'.1) * (y.2.1 - M.c₀)| ≤ D * (9 / 4) := by
      rw [abs_mul]
      exact mul_le_mul c1 (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) hD0
    have k2 : |y'.1 * (y.2.1 - y'.2.1)| ≤ 11 / 10 * D := by
      rw [abs_mul, abs_of_pos (by linarith)]
      exact mul_le_mul hl2' c2 (abs_nonneg _) (by norm_num)
    have k3 := abs_add_le ((y.1 - y'.1) * (y.2.1 - M.c₀) + y'.1 * (y.2.1 - y'.2.1))
      (M.E2 y - M.E2 y')
    have k4 := abs_add_le ((y.1 - y'.1) * (y.2.1 - M.c₀)) (y'.1 * (y.2.1 - y'.2.1))
    linarith
  · rw [q3, q3']
    obtain ⟨hh1, -⟩ := H.hh_bounds hy
    obtain ⟨hh1', -⟩ := H.hh_bounds hy'
    obtain ⟨hm1, -⟩ := H.mm_bounds hy
    obtain ⟨hm1', -⟩ := H.mm_bounds hy'
    have hm0 : 0 < 9 / 10 * M.Z := by positivity
    have k1 : |log (M.hh y) - log (M.hh y')| ≤ |M.hh y - M.hh y'| / (9 / 10 * M.Z) := by
      rw [abs_sub_comm (log _), abs_sub_comm (M.hh y)]
      exact abs_log_sub_le hm0 hh1 hh1'
    have k2 : |log (M.mm y) - log (M.mm y')| ≤ |M.mm y - M.mm y'| / (9 / 10 * M.Z) := by
      rw [abs_sub_comm (log _), abs_sub_comm (M.mm y)]
      exact abs_log_sub_le hm0 hm1 hm1'
    have ehh : M.hh y - M.hh y' = y.2.2.1 - y'.2.2.1 := by
      unfold MatchInputs.hh; ring
    have emm : |M.mm y - M.mm y'| ≤ 3 * D := by
      have e : M.mm y - M.mm y' = M.c₀ * (y'.1 - y.1) / (y.1 * y'.1) + (y.2.1 - y'.2.1) := by
        unfold MatchInputs.mm; field_simp; ring
      rw [e]
      have k5 : |M.c₀ * (y'.1 - y.1) / (y.1 * y'.1)| ≤ 2 * D := by
        rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < y.1 * y'.1),
          div_le_iff₀ (by positivity)]
        have h1 : |M.c₀| ≤ 5 / 4 := H.hc₀
        have h2 : |y'.1 - y.1| ≤ D := by rw [abs_sub_comm]; exact c1
        have h3 : |M.c₀| * |y'.1 - y.1| ≤ 5 / 4 * D :=
          mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
        have h4 : 81 / 100 ≤ y.1 * y'.1 := by nlinarith
        have h5 : 2 * D * (81 / 100) ≤ 2 * D * (y.1 * y'.1) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
        linarith
      have := abs_add_le (M.c₀ * (y'.1 - y.1) / (y.1 * y'.1)) (y.2.1 - y'.2.1)
      linarith
    have k3 : M.Z * |log (M.hh y) - log (M.hh y')| ≤ 2 * D := by
      rw [ehh] at k1
      have : M.Z * (|y.2.2.1 - y'.2.2.1| / (9 / 10 * M.Z)) = 10 / 9 * |y.2.2.1 - y'.2.2.1| := by
        field_simp
      nlinarith
    have k4 : M.Z * |log (M.mm y) - log (M.mm y')| ≤ 4 * D := by
      have h1 : M.Z * |log (M.mm y) - log (M.mm y')| ≤ M.Z * (3 * D / (9 / 10 * M.Z)) :=
        mul_le_mul_of_nonneg_left (k2.trans (div_le_div_of_nonneg_right emm hm0.le)) hZ0.le
      have : M.Z * (3 * D / (9 / 10 * M.Z)) = 10 / 3 * D := by field_simp; ring
      linarith
    have e : M.Z * (log (M.hh y) - log (M.mm y)) + M.E3 y -
        (M.Z * (log (M.hh y') - log (M.mm y')) + M.E3 y') =
        M.Z * (log (M.hh y) - log (M.hh y')) - M.Z * (log (M.mm y) - log (M.mm y')) +
          (M.E3 y - M.E3 y') := by ring
    rw [e]
    have k6 := abs_add_le (M.Z * (log (M.hh y) - log (M.hh y')) -
      M.Z * (log (M.mm y) - log (M.mm y'))) (M.E3 y - M.E3 y')
    have k7 := abs_sub (M.Z * (log (M.hh y) - log (M.hh y')))
      (M.Z * (log (M.mm y) - log (M.mm y')))
    rw [abs_mul, abs_of_pos hZ0] at k7
    rw [abs_mul, abs_of_pos hZ0] at k7
    linarith
  · rw [q4, q4']
    have hΛd := H.Λ_diff (H.a_mem hy) (H.a_mem hy') (H.eta_mem hy) (H.eta_mem hy')
    have hδa := H.hδa
    have hδη := H.hδη
    have hδa0 : 0 ≤ M.δa := (abs_nonneg _).trans (H.hΛa_b _ (H.a_mem hy) _ (H.eta_mem hy))
    have hδη0 : 0 ≤ M.δη := (abs_nonneg _).trans (H.hΛη_b _ (H.a_mem hy) _ (H.eta_mem hy))
    have k1 : |M.Λ y.2.2.2.1 y.2.2.1 - M.Λ y'.2.2.2.1 y'.2.2.1| ≤ D := by
      have h1 := abs_sub_abs_le_abs_sub (M.Λ y.2.2.2.1 y.2.2.1 - M.Λ y'.2.2.2.1 y'.2.2.1)
        (-((y.2.2.2.1 - y'.2.2.2.1) / 2))
      rw [sub_neg_eq_add, abs_neg, abs_div, abs_two] at h1
      have h2 : M.δa * |y.2.2.2.1 - y'.2.2.2.1| ≤ 1 / 100 * D :=
        mul_le_mul hδa c4 (abs_nonneg _) (by norm_num)
      have h3 : M.δη * |y.2.2.1 - y'.2.2.1| ≤ 1 / 100 * D :=
        mul_le_mul hδη c3 (abs_nonneg _) (by norm_num)
      linarith
    have e : log y.1 - M.Λ y.2.2.2.1 y.2.2.1 + M.E4 y - (log y'.1 - M.Λ y'.2.2.2.1 y'.2.2.1 +
        M.E4 y') = (log y.1 - log y'.1) - (M.Λ y.2.2.2.1 y.2.2.1 - M.Λ y'.2.2.2.1 y'.2.2.1) +
          (M.E4 y - M.E4 y') := by ring
    rw [e]
    have k2 := abs_add_le ((log y.1 - log y'.1) -
      (M.Λ y.2.2.2.1 y.2.2.1 - M.Λ y'.2.2.2.1 y'.2.2.1)) (M.E4 y - M.E4 y')
    have k3 := abs_sub (log y.1 - log y'.1) (M.Λ y.2.2.2.1 y.2.2.1 - M.Λ y'.2.2.2.1 y'.2.2.1)
    have k4 : |y.1 - y'.1| / (9 / 10) ≤ 10 / 9 * D := by
      rw [div_le_iff₀ (by norm_num)]; nlinarith
    linarith
  · rw [q5, q5']
    have hw := H.ws_lip (H.a_mem hy) (H.a_mem hy')
    have hCw := H.hCw
    have hCw0 : 0 ≤ M.Cw := (abs_nonneg _).trans (H.hw_b _ (H.a_mem hy))
    have e : y.2.2.2.2 - M.thc / M.Z - (M.ws y.2.2.2.1 - M.ws M.ac) / M.Z + (y.1 - 1) +
        y.1 * y.2.1 / M.Z - 2 * log y.1 / M.Z + M.E5 y -
        (y'.2.2.2.2 - M.thc / M.Z - (M.ws y'.2.2.2.1 - M.ws M.ac) / M.Z + (y'.1 - 1) +
          y'.1 * y'.2.1 / M.Z - 2 * log y'.1 / M.Z + M.E5 y') =
        (y.2.2.2.2 - y'.2.2.2.2) - (M.ws y.2.2.2.1 - M.ws y'.2.2.2.1) / M.Z + (y.1 - y'.1) +
          ((y.1 - y'.1) * y.2.1 + y'.1 * (y.2.1 - y'.2.1)) / M.Z -
          2 * (log y.1 - log y'.1) / M.Z + (M.E5 y - M.E5 y') := by ring
    rw [e]
    have k1 : |(M.ws y.2.2.2.1 - M.ws y'.2.2.2.1) / M.Z| ≤ D / 100 := by
      rw [abs_div, abs_of_pos hZ0, div_le_iff₀ hZ0]
      have h1 := hw.trans (mul_le_mul_of_nonneg_left c4 hCw0)
      have h2 := mul_le_mul_of_nonneg_right hCw hD0
      nlinarith
    have k2 : |((y.1 - y'.1) * y.2.1 + y'.1 * (y.2.1 - y'.2.1)) / M.Z| ≤ D / 10 := by
      rw [abs_div, abs_of_pos hZ0, div_le_iff₀ hZ0]
      have h1 : |(y.1 - y'.1) * y.2.1| ≤ D := by
        rw [abs_mul]
        have hs : |y.2.1| ≤ 1 := abs_le.mpr ⟨hs1, hs2⟩
        exact (mul_le_mul c1 hs (abs_nonneg _) hD0).trans (by linarith)
      have h2 : |y'.1 * (y.2.1 - y'.2.1)| ≤ 11 / 10 * D := by
        rw [abs_mul, abs_of_pos (by linarith)]
        exact mul_le_mul hl2' c2 (abs_nonneg _) (by norm_num)
      have h3 := abs_add_le ((y.1 - y'.1) * y.2.1) (y'.1 * (y.2.1 - y'.2.1))
      nlinarith
    have k3 : |2 * (log y.1 - log y'.1) / M.Z| ≤ D / 10 := by
      rw [abs_div, abs_mul, abs_two, abs_of_pos hZ0, div_le_iff₀ hZ0]
      have h4 : |y.1 - y'.1| / (9 / 10) ≤ 10 / 9 * D := by
        rw [div_le_iff₀ (by norm_num)]; nlinarith
      nlinarith
    have t1 := abs_add_le ((y.2.2.2.2 - y'.2.2.2.2) - (M.ws y.2.2.2.1 - M.ws y'.2.2.2.1) / M.Z +
      (y.1 - y'.1) + ((y.1 - y'.1) * y.2.1 + y'.1 * (y.2.1 - y'.2.1)) / M.Z -
      2 * (log y.1 - log y'.1) / M.Z) (M.E5 y - M.E5 y')
    have t2 := abs_sub ((y.2.2.2.2 - y'.2.2.2.2) - (M.ws y.2.2.2.1 - M.ws y'.2.2.2.1) / M.Z +
      (y.1 - y'.1) + ((y.1 - y'.1) * y.2.1 + y'.1 * (y.2.1 - y'.2.1)) / M.Z)
      (2 * (log y.1 - log y'.1) / M.Z)
    have t3 := abs_add_le ((y.2.2.2.2 - y'.2.2.2.2) - (M.ws y.2.2.2.1 - M.ws y'.2.2.2.1) / M.Z +
      (y.1 - y'.1)) (((y.1 - y'.1) * y.2.1 + y'.1 * (y.2.1 - y'.2.1)) / M.Z)
    have t4 := abs_add_le ((y.2.2.2.2 - y'.2.2.2.2) - (M.ws y.2.2.2.1 - M.ws y'.2.2.2.1) / M.Z)
      (y.1 - y'.1)
    have t5 := abs_sub (y.2.2.2.2 - y'.2.2.2.2) ((M.ws y.2.2.2.1 - M.ws y'.2.2.2.1) / M.Z)
    linarith

end MatchHyp

/-! ### Differentiability of a branch of zeros -/

set_option maxHeartbeats 4000000 in
/-- **A branch of zeros is differentiable** if the maps are uniformly injective and Lipschitz near
the branch and differentiable along every line through the base zero: no Fréchet derivative is
needed. The difference quotients are bounded (injectivity and the line in the `β` direction);
at a cluster point `v` the line derivative `D(v)` vanishes (Lipschitz bound); then injectivity
bounds the distance of the quotients to `v` by `c‖D(v)‖ = 0`. -/
theorem branch_hasDerivAt_of_lines {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {G : ℝ → E → E} {yb : ℝ → E} {S : ℝ → Set E} {β₀ ρ K c : ℝ}
    (hρ : 0 < ρ) (hK : 0 < K) (hc : 0 ≤ c)
    (hzero : ∀ᶠ β in 𝓝 β₀, G β (yb β) = 0)
    (hS : ∀ᶠ β in 𝓝 β₀, yb β ∈ S β ∧ closedBall (yb β₀) ρ ⊆ S β)
    (hinj : ∀ᶠ β in 𝓝 β₀, ∀ y ∈ S β, ∀ y' ∈ S β, dist y y' ≤ c * dist (G β y) (G β y'))
    (hlip : ∀ᶠ β in 𝓝 β₀, ∀ y ∈ S β, ∀ y' ∈ S β, dist (G β y) (G β y') ≤ K * dist y y')
    (hline : ∀ v : E, ∃ D : E, HasDerivAt (fun r => G (β₀ + r) (yb β₀ + r • v)) D 0) :
    ∃ v : E, HasDerivAt yb v β₀ ∧ HasDerivAt (fun r => G (β₀ + r) (yb β₀ + r • v)) 0 0 := by
  have ht : Tendsto (fun r : ℝ => β₀ + r) (𝓝 0) (𝓝 β₀) :=
    (show Continuous (fun r : ℝ => β₀ + r) by fun_prop).tendsto' 0 β₀ (by simp)
  have hall := ht.eventually (hzero.and (hS.and (hinj.and hlip)))
  set q : ℝ → E := fun r => r⁻¹ • (yb (β₀ + r) - yb β₀) with hq
  -- the two inequalities in a direction `v`
  have key : ∀ v : E, ∀ᶠ r in 𝓝[≠] (0 : ℝ),
      ‖q r - v‖ ≤ c * ‖r⁻¹ • G (β₀ + r) (yb β₀ + r • v)‖ ∧
      ‖r⁻¹ • G (β₀ + r) (yb β₀ + r • v)‖ ≤ K * ‖q r - v‖ := by
    intro v
    have hball : ∀ᶠ r in 𝓝 (0 : ℝ), yb β₀ + r • v ∈ closedBall (yb β₀) ρ := by
      have h : Tendsto (fun r : ℝ => yb β₀ + r • v) (𝓝 0) (𝓝 (yb β₀)) :=
        (show Continuous (fun r : ℝ => yb β₀ + r • v) by fun_prop).tendsto' 0 (yb β₀) (by simp)
      exact h.eventually (closedBall_mem_nhds _ hρ)
    filter_upwards [nhdsWithin_le_nhds (hall.and hball), self_mem_nhdsWithin] with r hr hr0
    obtain ⟨⟨h0, ⟨hyS, hBS⟩, hinj', hlip'⟩, hb⟩ := hr
    have hr0' : r ≠ 0 := hr0
    have hmem : yb β₀ + r • v ∈ S (β₀ + r) := hBS hb
    have e1 : q r - v = r⁻¹ • (yb (β₀ + r) - (yb β₀ + r • v)) := by
      simp only [hq]
      rw [smul_sub, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hr0', one_smul]
      abel
    have hn : ∀ x : E, ‖r⁻¹ • x‖ = |r|⁻¹ * ‖x‖ := fun x => by
      rw [norm_smul, norm_inv, Real.norm_eq_abs]
    have hpos : 0 < |r|⁻¹ := inv_pos.mpr (abs_pos.mpr hr0')
    have d1 := hinj' _ hyS _ hmem
    have d2 := hlip' _ hmem _ hyS
    rw [h0, dist_zero_left] at d1
    rw [h0, dist_zero_right] at d2
    constructor
    · rw [e1, hn, hn, ← dist_eq_norm]
      calc |r|⁻¹ * dist (yb (β₀ + r)) (yb β₀ + r • v)
          ≤ |r|⁻¹ * (c * ‖G (β₀ + r) (yb β₀ + r • v)‖) := mul_le_mul_of_nonneg_left d1 hpos.le
        _ = c * (|r|⁻¹ * ‖G (β₀ + r) (yb β₀ + r • v)‖) := by ring
    · rw [hn, e1, hn, ← dist_eq_norm, dist_comm]
      calc |r|⁻¹ * ‖G (β₀ + r) (yb β₀ + r • v)‖
          ≤ |r|⁻¹ * (K * dist (yb β₀ + r • v) (yb (β₀ + r))) := mul_le_mul_of_nonneg_left d2 hpos.le
        _ = K * (|r|⁻¹ * dist (yb β₀ + r • v) (yb (β₀ + r))) := by ring
  -- line derivatives as limits of slopes
  have hG0 : ∀ v : E, G (β₀ + 0) (yb β₀ + (0 : ℝ) • v) = 0 := fun v => by
    simpa using hzero.self_of_nhds
  have hslope : ∀ v D, HasDerivAt (fun r => G (β₀ + r) (yb β₀ + r • v)) D 0 →
      Tendsto (fun r => r⁻¹ • G (β₀ + r) (yb β₀ + r • v)) (𝓝[≠] 0) (𝓝 D) := by
    intro v D h
    have h' := hasDerivAt_iff_tendsto_slope_zero.mp h
    simp only [zero_add, hG0 v, sub_zero] at h'
    simpa using h'
  -- the quotients are bounded
  obtain ⟨D₀, hD₀⟩ := hline 0
  have hbd : ∀ᶠ r in 𝓝[≠] (0 : ℝ), q r ∈ closedBall (0 : E) (c * (‖D₀‖ + 1)) := by
    filter_upwards [key 0, (hslope 0 D₀ hD₀).norm.eventually
      (eventually_lt_nhds (lt_add_one ‖D₀‖))] with r h1 h2
    rw [mem_closedBall, dist_zero_right]
    have h3 := h1.1
    rw [sub_zero] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left h2.le hc)
  -- a cluster point
  obtain ⟨v, -, hv⟩ := (isCompact_closedBall (0 : E) (c * (‖D₀‖ + 1))).exists_mapClusterPt
    (f := 𝓝[≠] (0 : ℝ)) (u := q) (tendsto_principal.mpr hbd)
  obtain ⟨Dv, hDv⟩ := hline v
  have hDv0 : Dv = 0 := by
    by_contra hne
    have hpos : 0 < ‖Dv‖ := norm_pos_iff.mpr hne
    have h1 : ∀ᶠ r in 𝓝[≠] (0 : ℝ), ‖Dv‖ / 2 < ‖r⁻¹ • G (β₀ + r) (yb β₀ + r • v)‖ :=
      (hslope v Dv hDv).norm.eventually (eventually_gt_nhds (by linarith))
    have h2 : ∀ᶠ r in 𝓝[≠] (0 : ℝ), ‖Dv‖ / (2 * K) < ‖q r - v‖ := by
      filter_upwards [h1, key v] with r k1 k2
      rw [div_lt_iff₀ (mul_pos two_pos hK)]
      nlinarith [k2.2]
    have h3 := hv.frequently (p := fun x => x ∈ ball v (‖Dv‖ / (2 * K)))
      (ball_mem_nhds v (div_pos hpos (mul_pos two_pos hK)))
    obtain ⟨r, hr1, hr2⟩ := (h3.and_eventually h2).exists
    rw [mem_ball, dist_eq_norm] at hr1
    linarith
  refine ⟨v, ?_, hDv0 ▸ hDv⟩
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun r => c * ‖r⁻¹ • G (β₀ + r) (yb β₀ + r • v)‖) (𝓝[≠] 0) (𝓝 0) := by
    have := ((hslope v Dv hDv).norm).const_mul c
    rwa [hDv0, norm_zero, mul_zero] at this
  refine squeeze_zero' (Eventually.of_forall fun r => norm_nonneg _) ?_ hlim
  filter_upwards [key v] with r h
  exact h.1

end ThermoBlowup
