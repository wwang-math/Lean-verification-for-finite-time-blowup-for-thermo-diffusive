import ThermoBlowup.TermStatic
import ThermoBlowup.TermSource

/-!
# Corollary `evo:terminal`: the temperature away from the origin

* `TCtx`: the selected solution as used for the terminal corollary (a consequence of the
  hypotheses of `evo_terminal_statement'`);
* `le_tT_mid`: `T(τ(s), X) ≤ tT(s)` for `X₀ ≤ X ≤ 2R` once `β(s)` is large (depending on `X₀`);
* `le_tT_ext`: the same for `|X| ≥ 2R` at all chart times, from the exterior comparison: the data
  vanish for `|X| ≥ 2R` and the regional bounds (N3) hold at `|X| = 2R`;
* `exterior_bounded`: `T` is bounded on `[0, τ_∞) × {|X| ≥ r}`;
* `terminal_limit`: `T(τ, X)` converges as `τ ↑ τ_∞` for `X ≠ 0`.
-/

open Real Set Filter Topology MeasureTheory
open ThermoBlowup.Dyn

namespace ThermoBlowup.Terminal

/-- The selected solution, in the form used for the terminal corollary. -/
structure TCtx (ν : ℝ) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) (M₀ Nδ Nn : PosPoly)
    (Cstar S0 Ccap Fs : ℝ) (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τinf : ℝ) (y : ChartTraj) :
    Prop where
  hν : ν ∈ Icc (1 / 2 : ℝ) 1
  hρ : 2 ≤ ρ
  hCstar : 0 < Cstar
  hCcap : 0 < Ccap
  ch : TChart ρ y.β y.K (fun s => (y.state s).A) (fun s => (y.state s).a ν)
    (fun s => (y.state s).mu ν) y.τ (y.K 0)
  Kp : y.K 0 ≤ C.Kplus
  τ0 : y.τ 0 = 0
  τlim : Tendsto y.τ atTop (𝓝 τinf)
  sol : ∀ s > 0, IsClassicalSolution ν (expPow ρ) F₀ T₀ (y.τ (s + 1)) F T
  evenT : ∀ t ∈ Ico 0 τinf, ∀ X, T t (-X) = T t X
  evenF : ∀ t ∈ Ico 0 τinf, ∀ X, F t (-X) = F t X
  nnF : ∀ t ∈ Ico 0 τinf, ∀ X, 0 ≤ F t X ∧ F t X ≤ Fs
  nnT : ∀ t ∈ Ico 0 τinf, ∀ X, 0 ≤ T t X
  reg : ∀ s ≥ 0, NonlinearInputsN1_N5 ν ρ C χ M₀ Nδ Nn Cstar S0 F T (y.state s)
  cap : ∀ s ≥ 0, ∀ X, T (y.τ s) X ≤ Ccap * (y.state s).Theta ρ
  data : ∀ X, 2 * C.R ≤ X → F₀ X = 0 ∧ T₀ X = 0

/-- The size conditions on `β` for the bound `T ≤ tT` on `X₀ ≤ X ≤ 2R`. -/
structure StatX (ν : ℝ) (ρ : ℕ) (C : CutsData) (M₀ Nδ : PosPoly) (X₀ β : ℝ) : Prop where
  cut : 1 ≤ cutPoint C.Kh (Dyn.refP ν β) ∧ cutPoint C.Kh (Dyn.refP ν β) ≤ 2
  prof : ∀ x ≥ (2 : ℝ), |Dyn.profW ν β x -
    (2 * Real.log (Dyn.refP ν β) + Real.log (ν / 2) - 2 * Real.log x)| ≤ 1
  del : 0 ≤ hotDelta ν ρ M₀ Nδ β ∧ hotDelta ν ρ M₀ Nδ β ≤ 1
  big : ∀ K, 0 < K → K ≤ C.Kplus → 24 * Real.log β ≤ chartB ρ β K ∧ 8 * (ρ : ℝ) ≤ chartB ρ β K ∧
    calW β ≤ chartB ρ β K / (4 * (ρ : ℝ)) ∧ 8 * Real.exp (calW β - chartB ρ β K) ≤ X₀ ^ 2
  lY : 2 * Real.log (Dyn.refP ν β) - 2 * Real.log X₀ + 3 ≤ 3 * Real.log β
  lY0 : 2 * Real.log (2 * C.R) + 4 ≤ 2 * Real.log (Dyn.refP ν β)
  log1 : 1 ≤ Real.log β
  P0 : 0 < Dyn.refP ν β

lemma ev_statX {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {ρ : ℕ} (hρ : 2 ≤ ρ) (C : CutsData)
    (M₀ Nδ : PosPoly) {X₀ : ℝ} (hX₀ : 0 < X₀) :
    ∀ᶠ β in atTop, StatX ν ρ C M₀ Nδ X₀ β := by
  have hρ0 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  obtain ⟨β₁, hprof⟩ := profW_sharp one_pos
  have hKp : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
  have hKh : 1 ≤ C.Kh := by linarith [C.hKh, C.hKf]
  have h0 : ∀ᶠ β in atTop, 2 * Real.log (2 * C.R) + 4 ≤ 2 * Real.log β := by
    have := (Real.tendsto_log_atTop.const_mul_atTop two_pos).eventually
      (eventually_ge_atTop (2 * Real.log (2 * C.R) + 4))
    exact this
  have h1 : ∀ᶠ β in atTop, Real.log 8 - 2 * Real.log X₀ ≤ Real.log β :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop β₁, ev_cut hν hKh, ev_scales hν,
    ev_delta hν hρ M₀ Nδ (PosPoly.const 1 one_pos) one_pos, ev_B hν hρ hKp (max 24 (16 * (ρ : ℝ))),
    ev_logP hν, ev_logP3 hν (3 - 2 * Real.log X₀), ev_loglog hν (η := 1 / 2) (by norm_num), h0, h1]
    with β c1 c2 ⟨b1, b2, b3, b4, b5, _⟩ ⟨d0, d1⟩ c5 ⟨c6, c6'⟩ c7 c8 c9 c10
  rw [PosPoly.eval_const, one_mul] at d1
  have hβ0 : 0 < β := by linarith
  have hlP : Real.log β ≤ Real.log (Dyn.refP ν β) := Real.log_le_log hβ0 b5
  have hW : calW β ≤ 3 * Real.log β := by unfold calW; linarith
  refine ⟨c2, fun x hx => hprof β c1 ν hν x hx, ⟨d0, d1⟩, fun K hK hKK => ?_, by linarith,
    by linarith, by linarith, by linarith⟩
  obtain ⟨e1, e2⟩ := c5 K hK hKK
  have m1 : (24 : ℝ) ≤ max 24 (16 * (ρ : ℝ)) := le_max_left _ _
  have m2 : 16 * (ρ : ℝ) ≤ max 24 (16 * (ρ : ℝ)) := le_max_right _ _
  have hl0 : 0 ≤ Real.log β := by linarith
  have e3 : 24 * Real.log β ≤ chartB ρ β K := (mul_le_mul_of_nonneg_right m1 hl0).trans e1
  have e4 : 16 * (ρ : ℝ) * Real.log β ≤ chartB ρ β K := (mul_le_mul_of_nonneg_right m2 hl0).trans e1
  refine ⟨e3, by linarith, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    nlinarith
  · -- `8e^{𝒲 - B} ≤ 8/β ≤ X₀²`
    have h2 : Real.exp (calW β - chartB ρ β K) ≤ Real.exp (-(Real.log 8 - 2 * Real.log X₀)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h3 : 8 * Real.exp (-(Real.log 8 - 2 * Real.log X₀)) = X₀ ^ 2 := by
      have e5 : -(Real.log 8 - 2 * Real.log X₀) = Real.log (X₀ ^ 2) - Real.log 8 := by
        rw [Real.log_pow]; push_cast; ring
      rw [e5, Real.exp_sub, Real.exp_log (by positivity), Real.exp_log (by norm_num)]
      field_simp
    linarith

namespace TCtx

variable {ν : ℝ} {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ} {M₀ Nδ Nn : PosPoly}
  {Cstar S0 Ccap Fs : ℝ} {F₀ T₀ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ} {τinf : ℝ} {y : ChartTraj}

section

variable (H : TCtx ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap Fs F₀ T₀ F T τinf y)
include H

lemma ν0 : 0 < ν := by linarith [H.hν.1]

lemma τmem {s : ℝ} (hs : 0 ≤ s) : y.τ s ∈ Ico 0 τinf := by
  refine ⟨?_, H.ch.tau_lt H.τlim hs⟩
  rw [← H.τ0]
  exact H.ch.ch.strictMonoOn_tau.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs

lemma Kmem {s : ℝ} (hs : 0 ≤ s) : 0 < y.K s ∧ y.K s ≤ C.Kplus :=
  ⟨H.ch.K0 hs, ((H.ch.anti_K (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs).trans H.Kp)⟩

lemma good {X₀ s : ℝ} (hs : 0 ≤ s) (hst : StatX ν ρ C M₀ Nδ X₀ (y.β s)) : TGood ρ y.β y.K s := by
  obtain ⟨h1, h2, -, -⟩ := hst.big _ (H.Kmem hs).1 (H.Kmem hs).2
  exact ⟨hst.log1, h1, h2⟩

/-- `2λ(s) ≤ X₀`. -/
lemma lam_le {X₀ s : ℝ} (hX₀ : 0 < X₀) (hs : 0 ≤ s) (hst : StatX ν ρ C M₀ Nδ X₀ (y.β s)) :
    2 * (y.state s).lam ρ ≤ X₀ := by
  obtain ⟨-, -, -, h4⟩ := hst.big _ (H.Kmem hs).1 (H.Kmem hs).2
  have h1 := lam_sq ρ y s
  have h2 : (y.state s).A ≤ 2 := (H.ch.ch.A_bounds s hs).2
  have h3 : (y.state s).A * Real.exp (tL ρ y.β y.K s) ≤ 2 * Real.exp (tL ρ y.β y.K s) :=
    mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  have h5 : Real.exp (tL ρ y.β y.K s) = Real.exp (calW (y.β s) - chartB ρ (y.β s) (y.K s)) := rfl
  have h6 : (2 * (y.state s).lam ρ) ^ 2 ≤ X₀ ^ 2 := by
    rw [mul_pow, h1]; rw [h5] at h3 ⊢; linarith
  exact le_of_sq_le_sq h6 hX₀.le

/-- The hot bounds at `X₀ ≤ X ≤ 2R`. -/
lemma hot {X₀ s X : ℝ} (hX₀ : 0 < X₀) (hs : 0 ≤ s) (hst : StatX ν ρ C M₀ Nδ X₀ (y.β s))
    (hX : X₀ ≤ X) (hXR : X ≤ 2 * C.R) {ε : ℝ}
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
    (fun X => (H.nnF _ (H.τmem hs) X).1) hst.cut.1 hst.cut.2 hst.P0
    ((H.lam_le hX₀ hs hst).trans hX) hXR
    (hW _ (by
      rw [ge_iff_le, le_div_iff₀ (lam_pos' ρ y s)]
      exact (H.lam_le hX₀ hs hst).trans hX))

/-- **The region between `X₀` and `2R`**: `T(τ(s), X) ≤ tT(s)`. -/
theorem le_tT_mid {X₀ s X : ℝ} (hX₀ : 0 < X₀) (hs : 0 ≤ s)
    (hst : StatX ν ρ C M₀ Nδ X₀ (y.β s)) (hX : X₀ ≤ X) (hXR : X ≤ 2 * C.R) :
    T (y.τ s) X ≤ tT ρ y.β y.K s := by
  obtain ⟨-, h1, -⟩ := H.hot hX₀ hs hst hX hXR hst.prof
  have hq := H.ch.q0 hs
  unfold tT
  rw [le_div_iff₀ hq, mul_comm]
  refine h1.trans ?_
  have h2 : Real.log (ν / 2) ≤ 0 :=
    Real.log_nonpos (by linarith [H.hν.1]) (by linarith [H.hν.2])
  have h3 : Real.log X₀ ≤ Real.log X := Real.log_le_log hX₀ hX
  unfold hotY
  linarith [hst.lY, hst.del.2]

set_option maxHeartbeats 1000000 in
/-- **The fuel at `X = 2R`**: `F(τ(s), 2R) ≤ tF(s)` once `C_*aδ²P^{-J}β` is small. -/
theorem fuel_at_edge {s : ℝ} (hs : 0 ≤ s) (hst : StatX ν ρ C M₀ Nδ (2 * C.R) (y.β s))
    (hC : 0 ≤ hotC ν ρ M₀ Nδ Cstar C.Jf (y.β s) ∧ hotC ν ρ M₀ Nδ Cstar C.Jf (y.β s) * y.β s ≤
      Real.exp (-(2 * Real.log (2 * C.R) + 3)) / 32) (hPβ : y.β s ≤ Dyn.refP ν (y.β s)) :
    F (y.τ s) (2 * C.R) ≤ tF ρ y.β y.K s := by
  have hR : 0 < 2 * C.R := by linarith [C.hR_pos]
  obtain ⟨-, -, -, Tr, t1, -, t3, -⟩ := H.hot hR hs hst le_rfl le_rfl hst.prof
  have hq := H.ch.q0 hs
  have hB := H.ch.B0 hs
  have hβ := H.ch.beta0 hs
  have hg := H.good hs hst
  have hT0 := H.ch.T_nonneg hs
  have hν0 := H.ν0
  have hlog2 : -2 ≤ Real.log (ν / 2) := by
    have h1 : Real.log (1 / 4) ≤ Real.log (ν / 2) :=
      Real.log_le_log (by norm_num) (by linarith [H.hν.1])
    have h2 : -2 ≤ Real.log (1 / 4) := by
      rw [show (1 : ℝ) / 4 = (2 : ℝ)⁻¹ ^ 2 by norm_num, Real.log_pow, Real.log_inv]
      push_cast
      linarith [Real.log_two_lt_d9]
    linarith
  -- `T_r ≥ 0`
  have hTr0 : 0 ≤ Tr := by
    have h1 : 0 ≤ tq y.β y.K s * Tr := by
      refine le_trans ?_ t1
      have h2 : 0 ≤ ((ρ : ℝ) - 1) * tB ρ y.β y.K s :=
        mul_nonneg (by linarith [H.ch.rho2]) hB.le
      unfold hotY
      linarith [hst.lY0]
    exact nonneg_of_mul_nonneg_right h1 hq
  -- `tT^ρ - T_r^ρ ≤ log β + c`
  have hdiff : tT ρ y.β y.K s ^ ρ - Tr ^ ρ ≤ Real.log (y.β s) + (2 * Real.log (2 * C.R) + 3) := by
    have hl : Real.log (y.β s) ≤ Real.log (Dyn.refP ν (y.β s)) := Real.log_le_log hβ hPβ
    have hq1 : tq y.β y.K s * tT ρ y.β y.K s =
        ((ρ : ℝ) - 1) * tB ρ y.β y.K s + 3 * Real.log (y.β s) := by
      unfold tT; field_simp
    have hq2 : tq y.β y.K s * (tT ρ y.β y.K s - Tr) ≤
        Real.log (y.β s) + (2 * Real.log (2 * C.R) + 3) := by
      rw [mul_sub, hq1]
      unfold hotY at t1
      linarith
    rcases le_or_gt (tT ρ y.β y.K s) Tr with hle | hgt
    · have h1 := pow_le_pow_left₀ hT0 hle ρ
      have h2 : 0 ≤ Real.log (y.β s) + (2 * Real.log (2 * C.R) + 3) := by
        -- from `λ ≤ R`-type largeness: `2 log P ≥ 2 log(2R) + 4` does not bound below, use `lY`
        have := hst.lY
        linarith [hst.log1]
      linarith
    · have h1 := pow_sub_pow_le_mul hTr0 hgt.le ρ
      have h2 := mul_le_mul_of_nonneg_right (H.ch.T_pow_le hs hg).1
        (by linarith : 0 ≤ tT ρ y.β y.K s - Tr)
      linarith
  have hE : Real.exp (-(Tr ^ ρ)) ≤ Real.exp (-(tT ρ y.β y.K s ^ ρ)) *
      (y.β s * Real.exp (2 * Real.log (2 * C.R) + 3)) := by
    have h1 : y.β s * Real.exp (2 * Real.log (2 * C.R) + 3) =
        Real.exp (Real.log (y.β s) + (2 * Real.log (2 * C.R) + 3)) := by
      rw [Real.exp_add (Real.log (y.β s)), Real.exp_log hβ]
    rw [h1, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hl2 := lam_sq ρ y s
  have hA := (H.ch.ch.A_bounds s hs).1
  have hA0 := H.ch.A0 hs
  have hlam : ((y.state s).lam ρ ^ 2)⁻¹ ≤ 2 * Real.exp (-(tL ρ y.β y.K s)) := by
    rw [hl2, mul_inv, ← Real.exp_neg]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    rw [inv_le_comm₀ hA0 (by norm_num)]
    linarith
  have hqν : (tq y.β y.K s * ν)⁻¹ ≤ 2 * (tq y.β y.K s)⁻¹ := by
    rw [mul_inv, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (inv_pos.mpr hq).le
    rw [inv_le_comm₀ hν0 (by norm_num)]
    linarith [H.hν.1]
  refine t3.trans ?_
  obtain ⟨hc, hhc⟩ : ∃ hc, hc = hotC ν ρ M₀ Nδ Cstar C.Jf (y.β s) := ⟨_, rfl⟩
  rw [← hhc] at hC ⊢
  have s1 : (tq y.β y.K s * ν)⁻¹ * hc ≤ 2 * (tq y.β y.K s)⁻¹ * hc :=
    mul_le_mul_of_nonneg_right hqν hC.1
  have s2 : (tq y.β y.K s * ν)⁻¹ * hc * ((y.state s).lam ρ ^ 2)⁻¹ ≤
      2 * (tq y.β y.K s)⁻¹ * hc * (2 * Real.exp (-(tL ρ y.β y.K s))) :=
    mul_le_mul s1 hlam (inv_nonneg.mpr (sq_nonneg _))
      (mul_nonneg (mul_nonneg two_pos.le (inv_pos.mpr hq).le) hC.1)
  have s3 := mul_le_mul s2 hE (Real.exp_pos _).le
    (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le (inv_pos.mpr hq).le) hC.1)
      (mul_nonneg two_pos.le (Real.exp_pos _).le))
  refine s3.trans ?_
  have hexp : Real.exp (-(2 * Real.log (2 * C.R) + 3)) * Real.exp (2 * Real.log (2 * C.R) + 3) =
      1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have s4 : hc * y.β s * Real.exp (2 * Real.log (2 * C.R) + 3) ≤ 1 / 32 := by
    have h1 := mul_le_mul_of_nonneg_right hC.2 (Real.exp_pos (2 * Real.log (2 * C.R) + 3)).le
    have h2 : Real.exp (-(2 * Real.log (2 * C.R) + 3)) / 32 * Real.exp (2 * Real.log (2 * C.R) + 3) =
        1 / 32 := by rw [div_mul_eq_mul_div, hexp]
    linarith
  have htF : tF ρ y.β y.K s = 1 / 8 * (tq y.β y.K s)⁻¹ * (Real.exp (-(tL ρ y.β y.K s)) *
      Real.exp (-(tT ρ y.β y.K s ^ ρ))) := by
    unfold tF
    rw [sub_eq_add_neg, Real.exp_add]
  rw [htF]
  have s5 : 0 ≤ (tq y.β y.K s)⁻¹ * (Real.exp (-(tL ρ y.β y.K s)) *
      Real.exp (-(tT ρ y.β y.K s ^ ρ))) :=
    mul_nonneg (inv_pos.mpr hq).le (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have s6 := mul_le_mul_of_nonneg_left s4 s5
  calc _ = 4 * ((tq y.β y.K s)⁻¹ * (Real.exp (-(tL ρ y.β y.K s)) *
        Real.exp (-(tT ρ y.β y.K s ^ ρ))) *
        (hc * y.β s * Real.exp (2 * Real.log (2 * C.R) + 3))) := by ring
    _ ≤ 4 * ((tq y.β y.K s)⁻¹ * (Real.exp (-(tL ρ y.β y.K s)) *
        Real.exp (-(tT ρ y.β y.K s ^ ρ))) * (1 / 32)) :=
        mul_le_mul_of_nonneg_left s6 (by norm_num)
    _ = _ := by ring

/-- **The exterior region**: `T(τ(s), X) ≤ tT(s)` for `|X| ≥ 2R` and all `s ≥ 0`. -/
theorem le_tT_ext (hst : ∀ s ≥ 0, StatX ν ρ C M₀ Nδ (2 * C.R) (y.β s))
    (hC : ∀ s ≥ 0, 0 ≤ hotC ν ρ M₀ Nδ Cstar C.Jf (y.β s) ∧
      hotC ν ρ M₀ Nδ Cstar C.Jf (y.β s) * y.β s ≤ Real.exp (-(2 * Real.log (2 * C.R) + 3)) / 32)
    (hPβ : ∀ s ≥ 0, y.β s ≤ Dyn.refP ν (y.β s)) {s X : ℝ} (hs : 0 ≤ s) (hX : 2 * C.R ≤ |X|) :
    T (y.τ s) X ≤ tT ρ y.β y.K s := by
  have hR : 0 < 2 * C.R := by linarith [C.hR_pos]
  -- by evenness `X ≥ 2R`
  have hred : T (y.τ s) X = T (y.τ s) |X| := by
    rcases abs_cases X with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [h1]
    · rw [h1, H.evenT _ (H.τmem hs)]
  rw [hred]
  have hs1 : (0 : ℝ) < s + 1 := by linarith
  have hsol := H.sol (s + 1) hs1
  have hlt : ∀ t ∈ Ico 0 (y.τ (s + 1 + 1)), t ∈ Ico 0 τinf := fun t ht =>
    ⟨ht.1, ht.2.trans (H.ch.tau_lt H.τlim (by linarith))⟩
  exact (H.ch.exterior_barrier H.ν0.le (R' := 2 * C.R) hs hsol H.τ0
    (H.ch.tau_mono hs (by linarith)) (fun t ht => H.good ht.1 (hst t ht.1))
    (fun Y hY => (H.data Y hY).1) (fun Y hY => (H.data Y hY).2)
    (fun t ht Y => (H.nnF t (hlt t ht) Y).1)
    (fun t ht => H.fuel_at_edge ht.1 (hst t ht.1) (hC t ht.1) (hPβ t ht.1))
    (fun t ht => H.le_tT_mid hR ht.1 (hst t ht.1) le_rfl le_rfl)
    s ⟨hs, le_rfl⟩ |X| hX).2

/-- **Away from the origin**: `T(τ(s), X) ≤ tT(s)` for `|X| ≥ X₀`, once `β(s)` is large. -/
theorem le_tT {X₀ : ℝ} (hX₀ : 0 < X₀)
    (hext : ∀ s ≥ 0, ∀ X, 2 * C.R ≤ |X| → T (y.τ s) X ≤ tT ρ y.β y.K s) {s X : ℝ} (hs : 0 ≤ s)
    (hst : StatX ν ρ C M₀ Nδ X₀ (y.β s)) (hX : X₀ ≤ |X|) :
    T (y.τ s) X ≤ tT ρ y.β y.K s := by
  rcases le_or_gt (2 * C.R) |X| with h1 | h1
  · exact hext s hs X h1
  · have hred : T (y.τ s) X = T (y.τ s) |X| := by
      rcases abs_cases X with ⟨h2, -⟩ | ⟨h2, -⟩
      · rw [h2]
      · rw [h2, H.evenT _ (H.τmem hs)]
    rw [hred]
    exact H.le_tT_mid hX₀ hs hst hX h1.le

end

end TCtx

end ThermoBlowup.Terminal
