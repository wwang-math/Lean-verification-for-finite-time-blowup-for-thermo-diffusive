import ThermoBlowup.TermLimit

/-!
# Corollary `evo:terminal`: the temperature is frozen after the matching time

At `|X| = 20λ(σ)` and for all later physical times,
`q(σ)T(t, X) = (ρ - 1)B(σ) + 2 log P + log(ν/2) - 2 log|X| + o(1)` as `σ → ∞` (`freeze`): the heat
average at the short lag `t - τ(σ) ≤ e^{L(σ)}/(2 log β)` changes the value by `o(1/q)`, the heat
produced after `τ(σ)` in `|Y| ≥ |X|/2` is `o(1/q)` by the hot fuel bound and the exterior bound, and
the heat produced in `|Y| < |X|/2` reaches `X` only with the factor `e^{-|X|²/(32h)} ≤ β^{-12}`.
-/

open Real Set Filter Topology MeasureTheory
open ThermoBlowup.Dyn

namespace ThermoBlowup.Terminal

namespace TCtx

variable {ν : ℝ} {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ} {M₀ Nδ Nn : PosPoly}
  {Cstar S0 Ccap Fs : ℝ} {F₀ T₀ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ} {τinf : ℝ} {y : ChartTraj}

section

variable (H : TCtx ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap Fs F₀ T₀ F T τinf y)
include H

/-- The hot bounds at `2λ(s) ≤ X ≤ 2R`. -/
lemma hot_lam {s X ε : ℝ} (hs : 0 ≤ s) {X₀ : ℝ} (hst : StatX ν ρ C M₀ Nδ X₀ (y.β s))
    (hX : 2 * (y.state s).lam ρ ≤ X) (hXR : X ≤ 2 * C.R)
    (hW : ∀ x ≥ (2 : ℝ), |Dyn.profW ν (y.β s) x -
      (2 * Real.log (Dyn.refP ν (y.β s)) + Real.log (ν / 2) - 2 * Real.log x)| ≤ ε) :
    0 ≤ T (y.τ s) X ∧
    tq y.β y.K s * T (y.τ s) X ≤ ((ρ : ℝ) - 1) * tB ρ y.β y.K s + hotY ν (y.β s) X + ε +
      2 * hotDelta ν ρ M₀ Nδ (y.β s) ∧
    ((ρ : ℝ) - 1) * tB ρ y.β y.K s + hotY ν (y.β s) X - ε -
      Nn.eval (Dyn.refA ν (y.β s)) * hotDelta ν ρ M₀ Nδ (y.β s) * √(X / (y.state s).lam ρ) ≤
        tq y.β y.K s * T (y.τ s) X ∧
    ∃ Tr : ℝ, ((ρ : ℝ) - 1) * tB ρ y.β y.K s + hotY ν (y.β s) X - ε ≤ tq y.β y.K s * Tr ∧
      tq y.β y.K s * Tr ≤ ((ρ : ℝ) - 1) * tB ρ y.β y.K s + hotY ν (y.β s) X + ε ∧
      F (y.τ s) X ≤ (tq y.β y.K s * ν)⁻¹ * hotC ν ρ M₀ Nδ Cstar C.Jf (y.β s) *
        ((y.state s).lam ρ ^ 2)⁻¹ * Real.exp (-(Tr ^ ρ)) ∧
      (0 ≤ Tr → hotY ν (y.β s) X + ε + 2 * hotDelta ν ρ M₀ Nδ (y.β s) ≤ tB ρ y.β y.K s →
        (y.state s).lam ρ ^ 2 * (F (y.τ s) X * expPow ρ (T (y.τ s) X)) ≤
          (tq y.β y.K s * ν)⁻¹ * hotC ν ρ M₀ Nδ Cstar C.Jf (y.β s) *
            √(2 * (y.state s).lam ρ / X) * Real.exp (2 * hotDelta ν ρ M₀ Nδ (y.β s))) :=
  hot_values (Nn := Nn) (ε := ε) H.ch hs H.ν0 H.hCstar (H.reg s hs)
    (fun X => (H.nnF _ (H.τmem hs) X).1) hst.cut.1 hst.cut.2 hst.P0 hX hXR
    (hW _ (by
      rw [ge_iff_le, le_div_iff₀ (lam_pos' ρ y s)]
      exact hX))

/-- `|2 log λ(s) - L(s)| ≤ log 2`. -/
lemma log_lam {s : ℝ} (hs : 0 ≤ s) :
    |2 * Real.log ((y.state s).lam ρ) - tL ρ y.β y.K s| ≤ Real.log 2 := by
  have h1 : 2 * Real.log ((y.state s).lam ρ) = Real.log ((y.state s).A) + tL ρ y.β y.K s := by
    have h2 := lam_sq ρ y s
    have h3 := congrArg Real.log h2
    rw [Real.log_pow, Real.log_mul (H.ch.A0 hs).ne' (Real.exp_pos _).ne', Real.log_exp] at h3
    push_cast at h3
    exact h3
  obtain ⟨h4, h5⟩ := H.ch.ch.A_bounds s hs
  have h4' : 1 / 2 ≤ (y.state s).A := h4
  have h5' : (y.state s).A ≤ 2 := h5
  rw [h1, add_sub_cancel_right, abs_le]
  constructor
  · have := Real.log_le_log (by norm_num) h4'
    rw [one_div, Real.log_inv] at this
    exact this
  · exact Real.log_le_log (H.ch.A0 hs) h5'

/-- `λ(s) ≤ 2e^{(L(s) - L(σ))/2}λ(σ)` for `s ≥ σ`. -/
lemma lam_ratio {σ s : ℝ} (hσ : 0 ≤ σ) (hσs : σ ≤ s) :
    (y.state s).lam ρ ≤ 2 * Real.exp ((tL ρ y.β y.K s - tL ρ y.β y.K σ) / 2) *
      (y.state σ).lam ρ := by
  have h1 := abs_le.mp (H.log_lam (hσ.trans hσs))
  have h2 := abs_le.mp (H.log_lam hσ)
  have hl1 := lam_pos' ρ y s
  have hl2 := lam_pos' ρ y σ
  rw [← Real.log_le_log_iff hl1 (by positivity), Real.log_mul (by positivity) hl2.ne',
    Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
  linarith [h1.2, h2.1]

/-- At `|Y| ≥ 10λ(σ)`, `s ≥ σ`: `hotY ≤ B(s) - 7/5`. -/
lemma hotY_le {σ s Y : ℝ} (hσ : 0 ≤ σ) (hσs : σ ≤ s)
    (hP : 2 * Real.log (Dyn.refP ν (y.β s)) ≤ calW (y.β s) + 2)
    (hY : 10 * (y.state σ).lam ρ ≤ Y) :
    hotY ν (y.β s) Y ≤ tB ρ y.β y.K s - 7 / 5 := by
  have hl := lam_pos' ρ y σ
  have h2 := abs_le.mp (H.log_lam hσ)
  have h3 : Real.log (10 * (y.state σ).lam ρ) ≤ Real.log Y := Real.log_le_log (by positivity) hY
  rw [Real.log_mul (by norm_num) hl.ne'] at h3
  have h4 : 3 * Real.log 2 ≤ Real.log 10 := by
    have : Real.log ((2 : ℝ) ^ 3) ≤ Real.log 10 := Real.log_le_log (by norm_num) (by norm_num)
    rwa [Real.log_pow] at this
  have h5 := Real.log_two_gt_d9
  have h6 : Real.log (ν / 2) ≤ 0 :=
    Real.log_nonpos (by linarith [H.hν.1]) (by linarith [H.hν.2])
  have h7 := H.ch.anti_L (mem_Ici.mpr hσ) (mem_Ici.mpr (hσ.trans hσs)) hσs
  have h8 : tL ρ y.β y.K s = calW (y.β s) - tB ρ y.β y.K s := rfl
  unfold hotY
  linarith [h2.1]

/-- The size conditions at a late chart time used for the freezing. -/
structure Late (ε : ℝ) (β : ℝ) : Prop where
  st : StatX ν ρ C M₀ Nδ (2 * C.R / 15) β
  prof : ∀ x ≥ (2 : ℝ), |Dyn.profW ν β x -
    (2 * Real.log (Dyn.refP ν β) + Real.log (ν / 2) - 2 * Real.log x)| ≤ ε
  del : hotDelta ν ρ M₀ Nδ β ≤ ε
  nn : Nn.eval (Dyn.refA ν β) * hotDelta ν ρ M₀ Nδ β ≤ ε / 6
  hc : 0 ≤ hotC ν ρ M₀ Nδ Cstar C.Jf β ∧ hotC ν ρ M₀ Nδ Cstar C.Jf β ≤ ε
  lP : 2 * Real.log (Dyn.refP ν β) ≤ calW β + 2
  la : Real.log β ≤ Dyn.refA ν β

omit H in
lemma ev_late (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (hρ : 2 ≤ ρ) (hCstar : 0 < Cstar) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ β in atTop, Late (ν := ν) (ρ := ρ) (C := C) (M₀ := M₀) (Nδ := Nδ) (Nn := Nn)
      (Cstar := Cstar) ε β := by
  obtain ⟨β₁, hprof⟩ := profW_sharp hε
  have hR : 0 < 2 * C.R / 15 := by linarith [C.hR_pos]
  have hJ : 6 ≤ C.Jf := C.hH.trans C.hJf
  filter_upwards [ev_statX hν hρ C M₀ Nδ hR, eventually_ge_atTop β₁,
    ev_delta hν hρ M₀ Nδ (PosPoly.const 1 one_pos) hε, ev_delta hν hρ M₀ Nδ Nn
    (by positivity : (0 : ℝ) < ε / 6), ev_hotC hν hρ M₀ Nδ hCstar hJ hε, ev_logP hν, ev_scales hν]
    with β c1 c2 ⟨_, c3⟩ ⟨_, c4⟩ ⟨c5, c5'⟩ ⟨c6, _⟩ ⟨b1, _, b3, _⟩
  rw [PosPoly.eval_const, one_mul] at c3
  refine ⟨c1, fun x hx => hprof β c2 ν hν x hx, c3, c4, ⟨c5, ?_⟩, c6, b3⟩
  exact (le_mul_of_one_le_right c5 b1.le).trans c5'

set_option maxHeartbeats 2000000 in
/-- **The heat produced after the matching time**: the near and exterior source beyond
`|Y| ≥ 10λ(σ)`. -/
theorem near_source (hext : ∀ s ≥ 0, ∀ X, 2 * C.R ≤ |X| → T (y.τ s) X ≤ tT ρ y.β y.K s)
    {ε σ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 10) (hσ : 0 ≤ σ)
    (hl : ∀ s ≥ σ, Late (ν := ν) (ρ := ρ) (C := C) (M₀ := M₀) (Nδ := Nδ) (Nn := Nn)
      (Cstar := Cstar) ε (y.β s)) {s Y : ℝ} (hs : σ < s) (hY : 10 * (y.state σ).lam ρ ≤ |Y|) :
    (y.state s).A * Real.exp (tL ρ y.β y.K s) * (F (y.τ s) Y * expPow ρ (T (y.τ s) Y)) ≤
      (4 * ε * (tq y.β y.K σ)⁻¹) * (y.state s).a ν *
          Real.exp ((tL ρ y.β y.K s - tL ρ y.β y.K σ) / 4) +
        2 * Fs * Real.exp (tL ρ y.β y.K s + tT ρ y.β y.K s ^ ρ) := by
  have hs0 : 0 ≤ s := hσ.trans hs.le
  have hls := hl s hs.le
  have hqσ := H.ch.q0 hσ
  have hqs := H.ch.q0 hs0
  have ha1 : 1 ≤ (y.state s).a ν := H.ch.a1 hs0
  have hE2 : 0 ≤ 2 * Fs * Real.exp (tL ρ y.β y.K s + tT ρ y.β y.K s ^ ρ) := by
    have := H.Fs0; positivity
  have hE1 : 0 ≤ (4 * ε * (tq y.β y.K σ)⁻¹) * (y.state s).a ν *
      Real.exp ((tL ρ y.β y.K s - tL ρ y.β y.K σ) / 4) := by positivity
  rcases le_or_gt (2 * C.R) |Y| with h1 | h1
  · have := H.ext_src hs0 (hext s hs0 Y h1)
    linarith
  · -- by evenness at `|Y|`
    have hmem := H.τmem hs0
    have hred : F (y.τ s) Y * expPow ρ (T (y.τ s) Y) =
        F (y.τ s) |Y| * expPow ρ (T (y.τ s) |Y|) := by
      rcases abs_cases Y with ⟨h2, -⟩ | ⟨h2, -⟩
      · rw [h2]
      · rw [h2, H.evenT _ hmem, H.evenF _ hmem]
    rw [hred]
    have hlσ := lam_pos' ρ y σ
    have hls0 := lam_pos' ρ y s
    have hratio := H.lam_ratio hσ hs.le
    have hanti := H.ch.anti_L (mem_Ici.mpr hσ) (mem_Ici.mpr hs0) hs.le
    have hexp1 : Real.exp ((tL ρ y.β y.K s - tL ρ y.β y.K σ) / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    have hY2 : 2 * (y.state s).lam ρ ≤ |Y| := by nlinarith
    have hY0 : 0 < |Y| := by linarith
    obtain ⟨-, -, -, Tr, t1, -, -, t4⟩ := H.hot_lam hs0 hls.st hY2 h1.le hls.prof
    have hB := H.ch.B0 hs0
    have hlog2 : -2 ≤ Real.log (ν / 2) := by
      have h1 : Real.log (1 / 4) ≤ Real.log (ν / 2) :=
        Real.log_le_log (by norm_num) (by linarith [H.hν.1])
      have h2 : -2 ≤ Real.log (1 / 4) := by
        rw [show (1 : ℝ) / 4 = (2 : ℝ)⁻¹ ^ 2 by norm_num, Real.log_pow, Real.log_inv]
        push_cast
        linarith [Real.log_two_lt_d9]
      linarith
    have hTr0 : 0 ≤ Tr := by
      have h3 : 0 ≤ tq y.β y.K s * Tr := by
        refine le_trans ?_ t1
        have h4 : 0 ≤ ((ρ : ℝ) - 1) * tB ρ y.β y.K s :=
          mul_nonneg (by linarith [H.ch.rho2]) hB.le
        have h5 : Real.log |Y| ≤ Real.log (2 * C.R) := Real.log_le_log hY0 h1.le
        unfold hotY
        linarith [hls.st.lY0]
      exact nonneg_of_mul_nonneg_right h3 hqs
    have hneg : hotY ν (y.β s) |Y| + ε + 2 * hotDelta ν ρ M₀ Nδ (y.β s) ≤ tB ρ y.β y.K s := by
      have h3 := H.hotY_le hσ hs.le hls.lP hY
      linarith [hls.del]
    have h5 := t4 hTr0 hneg
    rw [lam_sq] at h5
    -- the four factors
    have f1 : (tq y.β y.K s * ν)⁻¹ ≤ 2 * (tq y.β y.K σ)⁻¹ := by
      rw [mul_inv, mul_comm]
      have h6 : ν⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ H.ν0 (by norm_num)]; linarith [H.hν.1]
      have h7 : (tq y.β y.K s)⁻¹ ≤ (tq y.β y.K σ)⁻¹ :=
        inv_anti₀ hqσ (H.ch.mono_q (mem_Ici.mpr hσ) (mem_Ici.mpr hs0) hs.le)
      exact mul_le_mul h6 h7 (inv_pos.mpr hqs).le (by norm_num)
    have f2 : √(2 * (y.state s).lam ρ / |Y|) ≤
        Real.exp ((tL ρ y.β y.K s - tL ρ y.β y.K σ) / 4) := by
      rw [Real.sqrt_le_left (Real.exp_pos _).le, ← Real.exp_nat_mul]
      have h8 : ((2 : ℕ) : ℝ) * ((tL ρ y.β y.K s - tL ρ y.β y.K σ) / 4) =
          (tL ρ y.β y.K s - tL ρ y.β y.K σ) / 2 := by push_cast; ring
      rw [h8, div_le_iff₀ hY0]
      have h9 := mul_le_mul_of_nonneg_left hY
        (Real.exp_pos ((tL ρ y.β y.K s - tL ρ y.β y.K σ) / 2)).le
      have h10 := mul_pos (Real.exp_pos ((tL ρ y.β y.K s - tL ρ y.β y.K σ) / 2)) hlσ
      linarith
    have f3 : Real.exp (2 * hotDelta ν ρ M₀ Nδ (y.β s)) ≤ 2 := by
      have h6 : 2 * hotDelta ν ρ M₀ Nδ (y.β s) ≤ Real.log 2 := by
        linarith [hls.del, Real.log_two_gt_d9]
      calc _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr h6
        _ = 2 := Real.exp_log two_pos
    have f4 : hotC ν ρ M₀ Nδ Cstar C.Jf (y.β s) ≤ ε * (y.state s).a ν :=
      hls.hc.2.trans (le_mul_of_one_le_right hε.le ha1)
    obtain ⟨E, hE⟩ : ∃ E, E = Real.exp ((tL ρ y.β y.K s - tL ρ y.β y.K σ) / 4) := ⟨_, rfl⟩
    rw [← hE] at f2 ⊢
    have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
    have hqi : 0 < (tq y.β y.K σ)⁻¹ := inv_pos.mpr hqσ
    have g1 := mul_le_mul f1 f4 hls.hc.1 (by positivity)
    have g2 := mul_le_mul g1 f2 (Real.sqrt_nonneg _) (by positivity)
    have g3 := mul_le_mul g2 f3 (Real.exp_pos _).le (by positivity)
    have g4 : 2 * (tq y.β y.K σ)⁻¹ * (ε * (y.state s).a ν) * E * 2 =
        4 * ε * (tq y.β y.K σ)⁻¹ * (y.state s).a ν * E := by ring
    rw [g4] at g3
    linarith

/-- `log(ν/2) ≥ -2`. -/
lemma log_half_ge : -2 ≤ Real.log (ν / 2) := by
  have h1 : Real.log (1 / 4) ≤ Real.log (ν / 2) :=
    Real.log_le_log (by norm_num) (by linarith [H.hν.1])
  have h2 : -2 ≤ Real.log (1 / 4) := by
    rw [show (1 : ℝ) / 4 = (2 : ℝ)⁻¹ ^ 2 by norm_num, Real.log_pow, Real.log_inv]
    push_cast
    linarith [Real.log_two_lt_d9]
  linarith

/-- The lag after the matching time: `r² ≥ 400 log β·h` for `r = 20λ(σ)`, `h = e^{L}/(2 log β)`. -/
lemma lag_bound {σ : ℝ} (hσ : 0 ≤ σ) (hla : ∀ s ≥ σ, Real.log (y.β s) ≤ Dyn.refA ν (y.β s))
    (hl1 : 1 ≤ Real.log (y.β σ)) :
    τinf - y.τ σ ≤ Real.exp (tL ρ y.β y.K σ) / (2 * Real.log (y.β σ)) ∧
      400 * Real.log (y.β σ) * (Real.exp (tL ρ y.β y.K σ) / (2 * Real.log (y.β σ))) ≤
        (20 * (y.state σ).lam ρ) ^ 2 := by
  have hl0 : 0 < Real.log (y.β σ) := by linarith
  constructor
  · refine H.ch.clock_lag hσ hl0 (fun s hs => ?_) H.τlim
    have h1 : Real.log (y.β σ) ≤ Real.log (y.β s) :=
      Real.log_le_log (H.ch.beta0 hσ)
        (H.ch.mono_beta (mem_Ici.mpr hσ) (mem_Ici.mpr (hσ.trans hs)) hs)
    exact h1.trans (hla s hs)
  · have hA : 1 / 2 ≤ (y.state σ).A := (H.ch.ch.A_bounds σ hσ).1
    have hE := Real.exp_pos (tL ρ y.β y.K σ)
    rw [mul_pow, lam_sq]
    have e : 400 * Real.log (y.β σ) * (Real.exp (tL ρ y.β y.K σ) / (2 * Real.log (y.β σ))) =
        200 * Real.exp (tL ρ y.β y.K σ) := by field_simp; norm_num
    rw [e]
    have := mul_le_mul_of_nonneg_right hA hE.le
    linarith

set_option maxHeartbeats 2000000 in
/-- **The heat average after the matching time**: at `|X| = 20λ(σ)` and lags `h ≤ hh`,
`400 log β·hh ≤ |X|²`,
`q|G_h*T(τ(σ))(X) - V| ≤ 3ε + (2/5)(log β)^{-1/2} + 2(C_cap + 1)ρBe^{-12 log β}`. -/
theorem avg_freeze {ε σ : ℝ} (hε : 0 < ε) (hσ : 0 ≤ σ)
    (hl : Late (ν := ν) (ρ := ρ) (C := C) (M₀ := M₀) (Nδ := Nδ) (Nn := Nn)
      (Cstar := Cstar) ε (y.β σ)) {X h hh : ℝ} (hX : |X| = 20 * (y.state σ).lam ρ) (hh0 : 0 < h)
    (hhh : h ≤ hh) (hhr : 400 * Real.log (y.β σ) * hh ≤ (20 * (y.state σ).lam ρ) ^ 2) :
    tq y.β y.K σ * |(∫ Y, heatKernel h (X - Y) * T (y.τ σ) Y) -
        (((ρ : ℝ) - 1) * tB ρ y.β y.K σ + hotY ν (y.β σ) |X|) / tq y.β y.K σ| ≤
      3 * ε + (√(Real.log (y.β σ)))⁻¹ + 2 * ((Ccap + 1) * ρ * tB ρ y.β y.K σ) *
        Real.exp (-(12 * Real.log (y.β σ))) := by
  have hlam := lam_pos' ρ y σ
  obtain ⟨lam, hlamdef⟩ : ∃ lam, lam = (y.state σ).lam ρ := ⟨_, rfl⟩
  rw [← hlamdef] at hX hhr hlam
  obtain ⟨r, hr⟩ : ∃ r, r = |X| := ⟨_, rfl⟩
  have hr20 : r = 20 * lam := by rw [hr, hX]
  have hr0 : 0 < r := by rw [hr20]; positivity
  have hq := H.ch.q0 hσ
  have hB := H.ch.B0 hσ
  have hρ2 := H.ch.rho2
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hl0 : 0 < Real.log (y.β σ) := by linarith [hl.st.log1]
  have hhh0 : 0 < hh := lt_of_lt_of_le hh0 hhh
  obtain ⟨q, hqdef⟩ : ∃ q, q = tq y.β y.K σ := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B, B = tB ρ y.β y.K σ := ⟨_, rfl⟩
  obtain ⟨lb, hlb⟩ : ∃ lb, lb = Real.log (y.β σ) := ⟨_, rfl⟩
  have hR30 : 30 * lam ≤ 2 * C.R := by
    have h1 := H.lam_le (X₀ := 2 * C.R / 15) (by linarith [C.hR_pos]) hσ hl.st
    rw [← hlamdef] at h1
    linarith
  -- the hot values near `X`
  have hhot : ∀ z, 2 * lam ≤ z → z ≤ 30 * lam → |q * T (y.τ σ) z -
      (((ρ : ℝ) - 1) * B + hotY ν (y.β σ) z)| ≤ 3 * ε := by
    intro z hz1 hz2
    obtain ⟨-, u1, u2, -⟩ := H.hot_lam (X := z) hσ hl.st (by rw [← hlamdef]; exact hz1)
      (hz2.trans hR30) hl.prof
    rw [← hlamdef] at u2
    rw [← hqdef, ← hBdef] at u1 u2
    have h1 : √(z / lam) ≤ 6 := by
      rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ hlam]; linarith
    have ha0 : 0 ≤ Dyn.refA ν (y.β σ) := by linarith [hl.la]
    have h2 : Nn.eval (Dyn.refA ν (y.β σ)) * hotDelta ν ρ M₀ Nδ (y.β σ) * √(z / lam) ≤ ε := by
      have h3 : 0 ≤ Nn.eval (Dyn.refA ν (y.β σ)) * hotDelta ν ρ M₀ Nδ (y.β σ) :=
        mul_nonneg (Nn.eval_nonneg ha0) hl.st.del.1
      have h4 := mul_le_mul hl.nn h1 (Real.sqrt_nonneg _) (by positivity)
      linarith
    rw [abs_le]
    constructor <;> linarith [hl.del]
  have hlr : Real.log r = Real.log 20 + Real.log lam := by
    rw [hr20, Real.log_mul (by norm_num) hlam.ne']
  obtain ⟨V, hV⟩ : ∃ V, V = (((ρ : ℝ) - 1) * B + hotY ν (y.β σ) r) / q := ⟨_, rfl⟩
  rw [← hqdef] at hq
  rw [← hBdef] at hB
  have hqV : q * V = ((ρ : ℝ) - 1) * B + hotY ν (y.β σ) r := by rw [hV]; field_simp
  -- near `X`
  have h1 : ∀ Y, |Y - X| < r / 2 → |T (y.τ σ) Y - V| ≤ 3 * ε / q + 4 / (r * q) * |Y - X| := by
    intro Y hY
    have hz : |(|Y| - r)| ≤ |Y - X| := by rw [hr]; exact abs_abs_sub_abs_le Y X
    have hz' := abs_le.mp hz
    have hzl : r / 2 < |Y| := by linarith [hz'.1]
    have hzu : |Y| < 3 / 2 * r := by linarith [hz'.2]
    have hz0 : 0 < |Y| := by linarith
    have hred : T (y.τ σ) Y = T (y.τ σ) |Y| := by
      rcases abs_cases Y with ⟨h2, -⟩ | ⟨h2, -⟩
      · rw [h2]
      · rw [h2, H.evenT _ (H.τmem hσ)]
    have h3 := hhot |Y| (by linarith) (by linarith)
    have h4 : |hotY ν (y.β σ) |Y| - hotY ν (y.β σ) r| ≤ 4 / r * |Y - X| := by
      have e1 : hotY ν (y.β σ) |Y| - hotY ν (y.β σ) r = -(2 * Real.log (|Y| / r)) := by
        rw [Real.log_div hz0.ne' hr0.ne']; unfold hotY; ring
      have e2 : |Y| / r - 1 = (|Y| - r) / r := by field_simp
      have e3 : |(|Y| / r - 1)| ≤ |Y - X| / r := by
        rw [e2, abs_div, abs_of_pos hr0]
        exact div_le_div_of_nonneg_right hz hr0.le
      have e4 : |Y - X| / r ≤ 1 / 2 := by rw [div_le_iff₀ hr0]; linarith
      have e5 := abs_log_le_two (e3.trans e4)
      rw [e1, abs_neg, abs_mul, abs_two]
      calc 2 * |Real.log (|Y| / r)| ≤ 2 * (2 * (|Y - X| / r)) := by linarith
        _ = 4 / r * |Y - X| := by ring
    have h5 : |q * T (y.τ σ) Y - q * V| ≤ 3 * ε + 4 / r * |Y - X| := by
      rw [hred, hqV]
      have h6 := abs_add_le (q * T (y.τ σ) |Y| - (((ρ : ℝ) - 1) * B + hotY ν (y.β σ) |Y|))
        (hotY ν (y.β σ) |Y| - hotY ν (y.β σ) r)
      have e6 : q * T (y.τ σ) |Y| - (((ρ : ℝ) - 1) * B + hotY ν (y.β σ) |Y|) +
          (hotY ν (y.β σ) |Y| - hotY ν (y.β σ) r) =
          q * T (y.τ σ) |Y| - (((ρ : ℝ) - 1) * B + hotY ν (y.β σ) r) := by ring
      rw [e6] at h6
      linarith
    rw [← mul_sub, abs_mul, abs_of_pos hq] at h5
    have e7 : 3 * ε / q + 4 / (r * q) * |Y - X| = (3 * ε + 4 / r * |Y - X|) / q := by
      field_simp
    rw [e7, le_div_iff₀ hq]
    linarith
  -- everywhere
  have h2 : ∀ Y, |T (y.τ σ) Y - V| ≤ (Ccap + 1) * ρ * B / q := by
    intro Y
    obtain ⟨Θ, hΘ0, hΘe, -, hqΘ, -, -⟩ := H.ch.amp_exists hσ
    have hcap : T (y.τ σ) Y ≤ Ccap * Θ := by rw [hΘe]; exact H.cap σ hσ Y
    have hnn := H.nnT _ (H.τmem hσ) Y
    rw [← hqdef, ← hBdef] at hqΘ
    have h3 : q * T (y.τ σ) Y ≤ Ccap * (ρ * B) := by
      calc q * T (y.τ σ) Y ≤ q * (Ccap * Θ) := mul_le_mul_of_nonneg_left hcap hq.le
        _ = Ccap * (q * Θ) := by ring
        _ = _ := by rw [hqΘ]
    have h4 : 0 ≤ q * T (y.τ σ) Y := mul_nonneg hq.le hnn
    have h5 : hotY ν (y.β σ) r ≤ B := by
      have := H.hotY_le (Y := r) hσ le_rfl hl.lP (by rw [← hlamdef]; linarith)
      rw [← hBdef] at this
      linarith
    have h6 : 0 ≤ hotY ν (y.β σ) r := by
      have h7 : Real.log r ≤ Real.log (2 * C.R) := Real.log_le_log hr0 (by linarith)
      unfold hotY
      linarith [hl.st.lY0, H.log_half_ge]
    have h8 : 0 ≤ ((ρ : ℝ) - 1) * B := mul_nonneg (by linarith) hB.le
    have h9 : |q * T (y.τ σ) Y - q * V| ≤ (Ccap + 1) * ρ * B := by
      rw [hqV, abs_le]
      have h10 : 0 ≤ Ccap * (ρ * B) := by have := H.hCcap; positivity
      constructor <;> nlinarith
    rw [← mul_sub, abs_mul, abs_of_pos hq] at h9
    rw [le_div_iff₀ hq]
    linarith
  have hu := (H.slice (H.τmem hσ)).1
  have hCB : 0 ≤ (Ccap + 1) * ρ * B := by have := H.hCcap; positivity
  have key := heat_avg_freeze (X := X) hh0 (half_pos hr0) (by positivity) (by positivity)
    (div_nonneg hCB hq.le) hu h1 h2
  -- the two small terms
  have hrr : 400 * lb * hh ≤ r ^ 2 := by rw [hr20, hlb]; exact hhr
  have hlb0 : 0 < lb := by rw [hlb]; exact hl0
  have k1 : √h ≤ r / 20 * (√lb)⁻¹ := by
    have hs0 : 0 < √lb := Real.sqrt_pos.mpr hlb0
    rw [Real.sqrt_le_left (by positivity), mul_pow, inv_pow, Real.sq_sqrt hlb0.le, div_pow]
    rw [← div_eq_mul_inv, le_div_iff₀ hlb0]
    nlinarith
  have k2 : Real.exp (-((r / 2) ^ 2 / (8 * h))) ≤ Real.exp (-(12 * lb)) := by
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    rw [le_div_iff₀ (by positivity)]
    have : lb * h ≤ lb * hh := mul_le_mul_of_nonneg_left hhh hlb0.le
    have h0 : 0 < lb * h := by positivity
    nlinarith
  rw [← hr, ← hqdef, ← hBdef, ← hlb, ← hV]
  have k3 := mul_le_mul_of_nonneg_left key hq.le
  refine k3.trans ?_
  have k4 : q * (3 * ε / q + 2 * (4 / (r * q)) * √h + 2 * ((Ccap + 1) * ρ * B / q) *
      Real.exp (-((r / 2) ^ 2 / (8 * h)))) =
      3 * ε + 8 / r * √h + 2 * ((Ccap + 1) * ρ * B) * Real.exp (-((r / 2) ^ 2 / (8 * h))) := by
    field_simp
    ring
  rw [k4]
  have k5 : 8 / r * √h ≤ (√lb)⁻¹ := by
    have hs0 : 0 < (√lb)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hlb0)
    calc 8 / r * √h ≤ 8 / r * (r / 20 * (√lb)⁻¹) := mul_le_mul_of_nonneg_left k1 (by positivity)
      _ = 2 / 5 * (√lb)⁻¹ := by field_simp; norm_num
      _ ≤ (√lb)⁻¹ := by linarith
  have k6 := mul_le_mul_of_nonneg_left k2 (by linarith : 0 ≤ 2 * ((Ccap + 1) * ρ * B))
  linarith

end

end TCtx

end ThermoBlowup.Terminal
