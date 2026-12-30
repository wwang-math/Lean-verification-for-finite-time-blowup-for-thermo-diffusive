/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Corollary `hottempv5:reserve` (a coarse bound in the wider Gaussian space)

For a chart state of the constructed family (`β` large, `K ∈ [K₋/2, K₊]`, `|h| ≤ N_g(a)Δ`) and an
even nonnegative temperature with fuel cap `0 ≤ F ≤ F_*`: the cold depth conclusion
`|v| ≤ N(a)Δ(1 + d)` on `[0, ζ]`, the strip values `|v| ≤ N(a)Δ` on `[ζ, b_h]` and the hot value
comparison `T ≤ T̄` on `X ≥ λb_h` (`T̄ = Θ + (y_h + V₊)/q` at the flattened point) give

* the physical cap `0 ≤ T ≤ 2Θ` on all of `ℝ`  (`(hottempv5:physicalcap)`),
* `|χU| ≤ N(a)P_b^p(1 + x)` and `‖χU‖_{X̃²} ≤ N(a)P_b^p` for every cutoff `0 ≤ χ ≤ 1`
  (`(hottempv5:rawreserve)`),
* the reserve term `P_b^{−H}‖χU‖_{X̃²} ≤ N(a)Δ` of `(reactbridgev5:Z)` for `H ≥ 2p − 1`

(`hottempv5_reserve_chart`).  The proof is the paper's: `T/Θ = 1 + (y_h + v)/(ρB)` with
`y_h ≤ 7` everywhere, `d ≤ N(a)P_b` on the cold interval and `P_bΔ/B → 0`; then
`|u| ≤ Cβ + f`, `|v| ≤ ρB + |y_h|` with the global reference envelopes
(`global_profile_bounds`), `B ≤ CP_b^p`, and Gaussian integration (`xTildeNorm_le_of_linear`).
-/
import ThermoBlowup.DynHotFlat
import ThermoBlowup.GlobalProfileBounds

open Real Set Filter Topology MeasureTheory
open ThermoBlowup ThermoBlowup.Dyn

namespace ThermoBlowup.DynCold

/-! ### The half-rate Gaussian norm of a linearly bounded function -/

/-- `(1 + x)² ≤ 8e^{x²/8}` for `x ≥ 0`. -/
lemma one_add_sq_le_exp {x : ℝ} : (1 + x) ^ 2 ≤ 8 * Real.exp (x ^ 2 / 8) := by
  have h := Real.quadratic_le_exp_of_nonneg (x := x ^ 2 / 8) (by positivity)
  nlinarith [sq_nonneg (x - 2), sq_nonneg (x ^ 2 - 4)]

/-- **A linearly bounded function has finite half-rate Gaussian norm**:
`|U| ≤ M(1 + x)` on `x ≥ 0` gives `‖U‖_{X̃} ≤ 5M` for `a ≥ 1`. -/
lemma xTildeNorm_le_of_linear {a M : ℝ} (ha : 1 ≤ a) (hM : 0 ≤ M) {U : ℝ → ℝ}
    (hU : ∀ x ≥ 0, |U x| ≤ M * (1 + x)) : xTildeNorm a U ≤ 5 * M := by
  unfold xTildeNorm
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hgi : IntegrableOn (fun x : ℝ => 8 * M ^ 2 * Real.exp (-(1 / 8 : ℝ) * x ^ 2)) (Ioi 0) :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).const_mul _).integrableOn
  have hle : ∫ x in Ioi (0 : ℝ), U x ^ 2 * gwHalf a x
      ≤ ∫ x in Ioi (0 : ℝ), 8 * M ^ 2 * Real.exp (-(1 / 8 : ℝ) * x ^ 2) := by
    apply MeasureTheory.integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    · exact hgi
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => ?_)
      have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
      have h1 : U x ^ 2 ≤ (M * (1 + x)) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hU x hx0) 2
      have h2 : gwHalf a x ≤ Real.exp (-(x ^ 2 / 4)) := by
        unfold gwHalf
        apply Real.exp_le_exp.mpr
        have : x ^ 2 ≤ a * x ^ 2 := le_mul_of_one_le_left (sq_nonneg x) ha
        linarith
      have h3 : (1 + x) ^ 2 * Real.exp (-(x ^ 2 / 4)) ≤ 8 * Real.exp (-(1 / 8 : ℝ) * x ^ 2) := by
        have h4 := one_add_sq_le_exp (x := x)
        have h5 : Real.exp (x ^ 2 / 8) * Real.exp (-(x ^ 2 / 4))
            = Real.exp (-(1 / 8 : ℝ) * x ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
        have h6 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (-(x ^ 2 / 4))).le
        rw [mul_assoc, h5] at h6
        exact h6
      calc U x ^ 2 * gwHalf a x ≤ (M * (1 + x)) ^ 2 * Real.exp (-(x ^ 2 / 4)) :=
            mul_le_mul h1 h2 (Real.exp_pos _).le (sq_nonneg _)
        _ = M ^ 2 * ((1 + x) ^ 2 * Real.exp (-(x ^ 2 / 4))) := by ring
        _ ≤ M ^ 2 * (8 * Real.exp (-(1 / 8 : ℝ) * x ^ 2)) :=
            mul_le_mul_of_nonneg_left h3 (sq_nonneg M)
        _ = 8 * M ^ 2 * Real.exp (-(1 / 8 : ℝ) * x ^ 2) := by ring
  have hval : ∫ x in Ioi (0 : ℝ), 8 * M ^ 2 * Real.exp (-(1 / 8 : ℝ) * x ^ 2)
      = 8 * M ^ 2 * (√(π / (1 / 8)) / 2) := by
    rw [MeasureTheory.integral_const_mul, integral_gaussian_Ioi]
  have hsq : √(π / (1 / 8)) ≤ 6 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    have := Real.pi_le_four
    rw [div_le_iff₀ (by norm_num)]
    linarith
  rw [hval] at hle
  have hM2 : 0 ≤ M ^ 2 := sq_nonneg M
  nlinarith

/-! ### The physical cap and the raw reserve: the scalar computations -/

/-- **The physical cap from the three regional bounds**: with `qΘ = R`, the reference scalar
`y_h = w − 𝒲_h ≤ 7`, raw values `v ≤ R − 7` on the cold interval and on the strip, and the
flattened barrier `T ≤ Θ + (y_h(z) + δ(2 − √(b_h/z)))/q` on `X ≥ λb_h` (`7 + 2δ ≤ R`), an even
nonnegative `T` satisfies `0 ≤ T ≤ 2Θ` everywhere. -/
lemma reserve_cap_core {Θ q lam R Wh ζ bh δ : ℝ} {Tf w ell : ℝ → ℝ}
    (hq : 0 < q) (hlam : 0 < lam) (hqΘ : q * Θ = R)
    (hT0 : ∀ X, 0 ≤ Tf X) (hTeven : ∀ X, Tf (-X) = Tf X)
    (hyh : ∀ z, w z - Wh ≤ 7)
    (hcold : ∀ x ∈ Icc 0 ζ, q * (Tf (lam * x) - Θ) - w x + Wh ≤ R - 7)
    (hstrip : ∀ x ∈ Icc ζ bh, q * (Tf (lam * x) - Θ) - w x + Wh ≤ R - 7)
    (hδ0 : 0 ≤ δ) (hδ : 7 + 2 * δ ≤ R)
    (hhot : ∀ X ≥ lam * bh,
      Tf X ≤ Θ + (w (ell X / lam) - Wh + δ * (2 - √(bh / (ell X / lam)))) / q) :
    ∀ X, 0 ≤ Tf X ∧ Tf X ≤ 2 * Θ := by
  have key : ∀ X, 0 ≤ X → Tf X ≤ 2 * Θ := by
    intro X hX
    have hXx : lam * (X / lam) = X := by field_simp
    have hx0 : 0 ≤ X / lam := div_nonneg hX hlam.le
    have hval : ∀ x, lam * x = X → q * (Tf (lam * x) - Θ) - w x + Wh ≤ R - 7 → Tf X ≤ 2 * Θ := by
      intro x hx hv
      rw [hx] at hv
      have h1 := hyh x
      have h2 : q * (Tf X - Θ) ≤ q * Θ := by linarith
      have h3 : Tf X - Θ ≤ Θ := le_of_mul_le_mul_left h2 hq
      linarith
    rcases le_or_gt (X / lam) ζ with h1 | h1
    · exact hval _ hXx (hcold _ ⟨hx0, h1⟩)
    · rcases le_or_gt (X / lam) bh with h2 | h2
      · exact hval _ hXx (hstrip _ ⟨h1.le, h2⟩)
      · have hXb : X ≥ lam * bh := by
          have := mul_le_mul_of_nonneg_left h2.le hlam.le
          linarith
        have h3 := hhot X hXb
        have h4 := hyh (ell X / lam)
        have h5 : δ * (2 - √(bh / (ell X / lam))) ≤ 2 * δ := by
          have := Real.sqrt_nonneg (bh / (ell X / lam))
          nlinarith
        have h6 : (w (ell X / lam) - Wh + δ * (2 - √(bh / (ell X / lam)))) / q ≤ Θ := by
          rw [div_le_iff₀ hq]
          linarith
        linarith
  intro X
  refine ⟨hT0 X, ?_⟩
  rcases le_total 0 X with h | h
  · exact key X h
  · rw [← hTeven X]
    exact key (-X) (by linarith)

/-- The raw perturbations at a point from the physical cap and the fuel cap:
`|qνF − f| + |q(T − Θ) − w + 𝒲_h| ≤ qF_* + f + qΘ + d + 7`. -/
lemma reserve_point_core {Θ q R Wh ν Fstar fx wx dx Tx Fx : ℝ} (hq : 0 < q) (hqΘ : q * Θ = R)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hT : 0 ≤ Tx ∧ Tx ≤ 2 * Θ) (hF : 0 ≤ Fx ∧ Fx ≤ Fstar)
    (hf : 0 ≤ fx) (hy : |wx - Wh| ≤ dx + 7) :
    |q * ν * Fx - fx| + |q * (Tx - Θ) - wx + Wh| ≤ q * Fstar + fx + R + dx + 7 := by
  have h1 : |q * ν * Fx - fx| ≤ q * Fstar + fx := by
    have a1 := abs_sub (q * ν * Fx) fx
    have h2 : 0 ≤ q * ν * Fx := mul_nonneg (mul_nonneg hq.le hν0) hF.1
    have h3 : q * ν * Fx ≤ q * 1 * Fstar :=
      mul_le_mul (mul_le_mul_of_nonneg_left hν1 hq.le) hF.2 hF.1 (by positivity)
    rw [abs_of_nonneg h2, abs_of_nonneg hf] at a1
    linarith
  have h4 : |q * (Tx - Θ) - wx + Wh| ≤ R + dx + 7 := by
    have e : q * (Tx - Θ) - wx + Wh = q * (Tx - Θ) - (wx - Wh) := by ring
    rw [e]
    have a1 := abs_sub (q * (Tx - Θ)) (wx - Wh)
    have h5 : |q * (Tx - Θ)| ≤ R := by
      rw [abs_mul, abs_of_pos hq, ← hqΘ]
      apply mul_le_mul_of_nonneg_left _ hq.le
      rw [abs_le]
      constructor <;> linarith [hT.1, hT.2]
    linarith
  linarith

/-! ### Corollary `hottempv5:reserve` -/

set_option maxHeartbeats 6400000 in
/-- **Corollary `hottempv5:reserve` for the chart of the constructed family** (a coarse bound in
the wider Gaussian space).  At a chart state with `β ≥ β_*`, `K ∈ [K₋/2, K₊]` and
`|h| ≤ N_g(a)Δ`, let `T(τ, ·)` be even and nonnegative and `0 ≤ F(τ, ·) ≤ F_*`.  Suppose the cold
depth conclusion `|v| ≤ N_dep(a)Δ(1 + d)` on `[0, ζ]`, the strip values `|v| ≤ N_str(a)Δ` on
`[ζ, b_h]`, and the hot value comparison in its flattened physical form
`T ≤ Θ + (y_h(z) + V₊(z))/q`, `z = ℓ(X)/λ`, `V₊ = δ(2 − (b_h/z)^{1/2})`, `δ = N_δ(a)Δ`, on
`X ≥ λb_h`.  Then

* `0 ≤ T(τ, X) ≤ 2Θ` for all `X ∈ ℝ`  (`(hottempv5:physicalcap)`);
* for every cutoff `0 ≤ χ ≤ 1`: `|χu| + |χv| ≤ N(a)P_b^p(1 + x)` on `x ≥ 0` and
  `‖χU‖_{X̃²} ≤ N(a)P_b^p`  (`(hottempv5:rawreserve)`);
* for every `H ≥ 2p − 1` (in particular `H > 2p`) the reserve term of `(reactbridgev5:Z)`
  satisfies `P_b^{−H}‖χU‖_{X̃²} ≤ N(a)Δ`. -/
theorem hottempv5_reserve_chart {ν : ℝ} {ρ : ℕ} {Kminus Kplus : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus)
    (M₀ Ng Nδ Ndep Nstr : PosPoly) {Kc Kh Fstar : ℝ} (hKc : 0 ≤ Kc) (hFstar : 0 < Fstar) :
    ∃ (N : PosPoly) (βstar : ℝ), 1 < βstar ∧
      ∀ (ell : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (s : ℝ),
        βstar ≤ y.β s → Kminus / 2 ≤ y.K s → y.K s ≤ Kplus →
        |y.h s| ≤ Ng.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) →
        (∀ X : ℝ, T (y.τ s) (-X) = T (y.τ s) X ∧ 0 ≤ F (y.τ s) X ∧ F (y.τ s) X ≤ Fstar ∧
          0 ≤ T (y.τ s) X) →
        (∀ x ∈ Icc 0 (cutPoint (-Kc) ((y.state s).P ν)),
          |(y.state s).rawZv ν ρ T x| ≤
            Ndep.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) * (1 + refDepth ν (y.β s) x)) →
        (∀ x ∈ Icc (cutPoint (-Kc) ((y.state s).P ν)) (cutPoint Kh ((y.state s).P ν)),
          |(y.state s).rawZv ν ρ T x| ≤ Nstr.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) →
        (∀ X ≥ (y.state s).lam ρ * (cutPoint Kh ((y.state s).P ν)),
          T (y.τ s) X ≤ (y.state s).Theta ρ +
            ((y.state s).yh ν (ell X / (y.state s).lam ρ) +
              Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) *
                (2 - √((cutPoint Kh ((y.state s).P ν)) / (ell X / (y.state s).lam ρ)))) / (y.state s).q) →
        (∀ X : ℝ, 0 ≤ T (y.τ s) X ∧ T (y.τ s) X ≤ 2 * (y.state s).Theta ρ) ∧
        ∀ χs : ℝ → ℝ, (∀ x, 0 ≤ χs x ∧ χs x ≤ 1) →
          (∀ x ≥ 0, |χs x * (y.state s).rawZu ν ρ F x| + |χs x * (y.state s).rawZv ν ρ T x| ≤
            N.eval ((y.state s).a ν) * ((y.state s).P ν) ^ pExp ρ * (1 + x)) ∧
          √(xTildeNorm ((y.state s).a ν) (fun x => χs x * (y.state s).rawZu ν ρ F x) ^ 2 +
              xTildeNorm ((y.state s).a ν) (fun x => χs x * (y.state s).rawZv ν ρ T x) ^ 2) ≤
            N.eval ((y.state s).a ν) * ((y.state s).P ν) ^ pExp ρ ∧
          ∀ H : ℝ, 2 * pExp ρ - 1 ≤ H →
            ((y.state s).P ν) ^ (-H) *
              √(xTildeNorm ((y.state s).a ν) (fun x => χs x * (y.state s).rawZu ν ρ F x) ^ 2 +
              xTildeNorm ((y.state s).a ν) (fun x => χs x * (y.state s).rawZv ν ρ T x) ^ 2) ≤
              N.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  obtain ⟨hp1, hp2⟩ := pExp_nat_bounds hρ
  have hKp : 0 < Kplus := lt_of_lt_of_le hKm hKmp
  obtain ⟨CG, hCG, βG, hG⟩ := global_profile_bounds canonColdFamily
  obtain ⟨βC, hfacts⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  -- constants of the chart scale `B`
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = (ρ : ℝ) / ((ρ : ℝ) * Kplus) ^ pExp ρ := ⟨_, rfl⟩
  have hρKp : 0 < (ρ : ℝ) * Kplus := mul_pos hρ0 hKp
  have hc₁0 : 0 < c₁ := by
    rw [hc₁]; exact div_pos hρ0 (Real.rpow_pos_of_pos hρKp _)
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : ℝ, c₂ = (2 / ((ρ : ℝ) * Kminus)) ^ pExp ρ := ⟨_, rfl⟩
  have hρKm : 0 < (ρ : ℝ) * Kminus := mul_pos hρ0 hKm
  have hc₂0 : 0 < c₂ := by
    rw [hc₂]; exact Real.rpow_pos_of_pos (by positivity) _
  -- thresholds
  obtain ⟨β1, hβ1, h1⟩ := posPoly_prod_small Ng M₀ 0 1 zero_le_one (κ := pExp ρ - 1) (η := 1)
    (by linarith) one_pos
  obtain ⟨β2, hβ2, h2⟩ := posPoly_prod_small Nstr M₀ 0 1 zero_le_one (κ := pExp ρ - 1) (η := 1)
    (by linarith) one_pos
  obtain ⟨β3, hβ3, h3⟩ := posPoly_prod_small Nδ M₀ 0 1 zero_le_one (κ := pExp ρ - 1) (η := 1)
    (by linarith) one_pos
  obtain ⟨β4, hβ4, h4⟩ := posPoly_prod_small Ndep M₀ 1 (7 + CG) (by linarith)
    (κ := 2 * pExp ρ - 2) (η := c₁ / 2) (by linarith) (by positivity)
  obtain ⟨β5, hβ5, h5⟩ := poly_rpow_small 18 0 (κ := pExp ρ) (η := c₁) (by linarith) hc₁0
  obtain ⟨Ctot, hCtot⟩ : ∃ Ctot : ℝ,
      Ctot = 2 * Fstar / Kminus + 2 + ρ * c₂ + 1 + 2 * CG + 8 + 3 := ⟨_, rfl⟩
  have hCtot0 : 0 ≤ Ctot := by rw [hCtot]; positivity
  have hcM : 0 < M₀.coeff 0 := M₀.pos_zero
  obtain ⟨N, hN⟩ := exists_posPoly_ge (8 * Ctot * (1 + 1 / M₀.coeff 0)) 1
  refine ⟨N, max (max (max βG βC) 2) (max (max β1 β2) (max β3 (max β4 β5))), ?_, ?_⟩
  · exact lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) (le_max_left _ _))
  intro ell F T y s hβs hK1 hK2 hh hphys hcold hstrip hhot
  have hm1 := le_max_left (max (max βG βC) 2) (max (max β1 β2) (max β3 (max β4 β5)))
  have hm2 := le_max_right (max (max βG βC) 2) (max (max β1 β2) (max β3 (max β4 β5)))
  have hbG : βG ≤ y.β s :=
    le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm1) hβs) le_rfl
  have hbC : βC ≤ y.β s :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm1) hβs
  have hb1 : β1 ≤ y.β s :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm2) hβs
  have hb2 : β2 ≤ y.β s :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm2) hβs
  have hb3 : β3 ≤ y.β s :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm2) hβs
  have hb4 : β4 ≤ y.β s :=
    le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_max_right _ _)) hm2) hβs
  have hb5 : β5 ≤ y.β s :=
    le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
      (le_max_right _ _)) hm2) hβs
  have cf := hfacts (y.β s) hbC ν hνI
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = famA canonK canonK' ν (y.β s) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = Pstar (famA canonK canonK' ν (y.β s)) := ⟨_, rfl⟩
  have hsa : (y.state s).a ν = a := by rw [ha]; rfl
  have hsP : (y.state s).P ν = P := by rw [hP]; rfl
  have hΔdef : deltaScale M₀ ρ a (y.β s) = M₀.eval a * (y.β s) ^ (1 - pExp ρ) := rfl
  rw [hsa, hsP] at hcold hstrip hhot
  rw [hsa] at hh
  rw [hsa, hsP]
  have ha50 : 50000 ≤ a := by rw [ha]; exact cf.ha
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hβ1' : 1 < y.β s := cf.hβ
  have hβ0 : 0 < y.β s := by linarith
  have hP8 : 10 ^ 8 ≤ P := by rw [hP]; exact cf.hPb
  have hP1 : 1 ≤ P := by linarith
  have hP0 : 0 < P := by linarith
  have hPβ : y.β s ≤ P := by rw [hP]; exact cf.hPβ
  have hPβa : P ≤ 2 * y.β s * a := by rw [hP, ha]; exact cf.hPβa
  have halog : a ≤ 3 * Real.log (y.β s) := by rw [ha]; exact cf.halog
  have hW := cf.hW
  have hK0 : 0 < y.K s := by linarith
  have hR0 : 0 < (y.β s) ^ (1 - pExp ρ) := Real.rpow_pos_of_pos hβ0 _
  have hMc : M₀.coeff 0 ≤ M₀.eval a := M₀.eval_ge_const ha0
  have hΔ0 : 0 ≤ deltaScale M₀ ρ a (y.β s) := by
    rw [hΔdef]; exact mul_nonneg (by linarith) hR0.le
  -- smallness of the envelopes
  have e1p : (1 - pExp ρ) = -(pExp ρ - 1) := by ring
  have small : ∀ (p : PosPoly) (β' : ℝ), (∀ β ≥ β', ∀ a : ℝ, 1 ≤ a → a ≤ 3 * Real.log β →
      p.eval a * M₀.eval a * (1 * a ^ 0) * β ^ (-(pExp ρ - 1)) ≤ 1) → β' ≤ y.β s →
      p.eval a * deltaScale M₀ ρ a (y.β s) ≤ 1 := by
    intro p β' hsm hb
    have := hsm (y.β s) hb a ha1 halog
    rw [hΔdef, e1p]
    have e : p.eval a * M₀.eval a * (1 * a ^ 0) * (y.β s) ^ (-(pExp ρ - 1))
        = p.eval a * (M₀.eval a * (y.β s) ^ (-(pExp ρ - 1))) := by ring
    rw [← e]; exact this
  have s1 := small Ng β1 h1 hb1
  have s2 := small Nstr β2 h2 hb2
  have s3 := small Nδ β3 h3 hb3
  have hh1 : |y.h s| ≤ 1 := hh.trans s1
  -- the chart scalars
  obtain ⟨hΘ0, hqΘ', hΘB⟩ := theta_facts hρ hβ0 hK0
  have hq0 : 0 < (y.state s).q := div_pos hβ0 hK0
  have hlam0 : 0 < (y.state s).lam ρ := Real.exp_pos _
  have hqΘ : (y.state s).q * (y.state s).Theta ρ = ρ * chartB ρ (y.β s) (y.K s) := by
    show y.β s / y.K s * (y.β s / ((ρ : ℝ) * y.K s)) ^ (1 / ((ρ : ℝ) - 1)) = _
    rw [hqΘ', ← hΘB, mul_assoc, Real.rpow_sub_one hΘ0.ne']
    field_simp
  -- bounds for `B`
  have hβp0 : 0 < (y.β s) ^ pExp ρ := Real.rpow_pos_of_pos hβ0 _
  have hBlow : c₁ * (y.β s) ^ pExp ρ ≤ ρ * chartB ρ (y.β s) (y.K s) := by
    have h6 : (y.β s / ((ρ : ℝ) * Kplus)) ^ pExp ρ ≤ chartB ρ (y.β s) (y.K s) := by
      unfold chartB
      apply Real.rpow_le_rpow (by positivity) _ (by linarith)
      apply div_le_div_of_nonneg_left hβ0.le (by positivity)
      exact mul_le_mul_of_nonneg_left hK2 hρ0.le
    rw [Real.div_rpow hβ0.le hρKp.le] at h6
    have h7 := mul_le_mul_of_nonneg_left h6 hρ0.le
    have e : c₁ * (y.β s) ^ pExp ρ
        = ρ * ((y.β s) ^ pExp ρ / ((ρ : ℝ) * Kplus) ^ pExp ρ) := by
      rw [hc₁]; ring
    rw [e]; exact h7
  have hBup : chartB ρ (y.β s) (y.K s) ≤ c₂ * (y.β s) ^ pExp ρ := by
    unfold chartB
    have h6 : y.β s / ((ρ : ℝ) * y.K s) ≤ 2 / ((ρ : ℝ) * Kminus) * y.β s := by
      rw [div_le_iff₀ (by positivity)]
      have e : 2 / ((ρ : ℝ) * Kminus) * y.β s * ((ρ : ℝ) * y.K s)
          = y.β s * (2 * y.K s / Kminus) := by
        field_simp
      rw [e]
      have h7 : 1 ≤ 2 * y.K s / Kminus := by
        rw [le_div_iff₀ hKm]; linarith
      exact le_mul_of_one_le_right hβ0.le h7
    have h8 := Real.rpow_le_rpow (by positivity) h6 (by linarith : (0 : ℝ) ≤ pExp ρ)
    rw [Real.mul_rpow (by positivity) hβ0.le] at h8
    rw [hc₂]; exact h8
  have h18 : 18 ≤ c₁ * (y.β s) ^ pExp ρ := by
    have h6 := h5 (y.β s) hb5 a ha0 halog
    rw [pow_zero, mul_one, Real.rpow_neg hβ0.le, ← div_eq_mul_inv, div_le_iff₀ hβp0] at h6
    exact h6
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = ρ * chartB ρ (y.β s) (y.K s) := ⟨_, rfl⟩
  rw [← hR] at hqΘ hBlow
  have hR18 : 18 ≤ R := by linarith
  -- the reference scalar
  have hyh : ∀ z : ℝ, profW ν (y.β s) z - (y.state s).Wh ≤ 7 := by
    intro z
    have h6 := cf.hd0 z
    have h7 := (abs_le.mp hW).2
    have h8 := (abs_le.mp hh1).1
    show refW canonK canonK' ν (y.β s) z - (calW (y.β s) + 2 * y.h s) ≤ 7
    linarith
  have hglob : ∀ x : ℝ, 0 ≤ x →
      0 < refF canonK canonK' ν (y.β s) x ∧
      refF canonK canonK' ν (y.β s) x ≤ 2 * y.β s + CG * a + (1 + x) ∧
      0 ≤ refWmax canonK canonK' ν (y.β s) - refW canonK canonK' ν (y.β s) x ∧
      refWmax canonK canonK' ν (y.β s) - refW canonK canonK' ν (y.β s) x
        ≤ P + CG * a + 2 * x := by
    intro x hx
    have := hG (y.β s) hbG ν hνI x hx
    rw [ha, hP]; exact this
  have hc0 := innerC0_bounds
  have hlogP : 0 ≤ Real.log P := Real.log_nonneg hP1
  have hζ2 : cutPoint (-Kc) P ≤ 2 := by
    unfold cutPoint
    have h6 : (-Kc * Real.log P - innerC0) / P ≤ 1 := by
      rw [div_le_one hP0]
      have : 0 ≤ Kc * Real.log P := mul_nonneg hKc hlogP
      linarith
    linarith
  -- the cold interval
  have hcold' : ∀ x ∈ Icc 0 (cutPoint (-Kc) P),
      (y.state s).q * (T (y.τ s) ((y.state s).lam ρ * x) - (y.state s).Theta ρ)
        - profW ν (y.β s) x + (y.state s).Wh ≤ R - 7 := by
    intro x hx
    have hv := (abs_le.mp (hcold x hx)).2
    obtain ⟨-, -, hd0, hd1⟩ := hglob x hx.1
    rw [refDepth_eq] at hv
    have hx2 : x ≤ 2 := hx.2.trans hζ2
    have h6 := h4 (y.β s) hb4 a ha1 halog
    -- `N_dep Δ (1 + d) ≤ (c₁/2)β^p`
    have h7 : 1 + (refWmax canonK canonK' ν (y.β s) - refW canonK canonK' ν (y.β s) x)
        ≤ y.β s * ((7 + CG) * a) := by
      have h8 : (1 : ℝ) ≤ y.β s * a := one_le_mul_of_one_le_of_one_le hβ1'.le ha1
      have h9 : CG * a ≤ y.β s * (CG * a) := le_mul_of_one_le_left (by positivity) hβ1'.le
      linarith
    have hNd0 : 0 ≤ Ndep.eval a * deltaScale M₀ ρ a (y.β s) :=
      mul_nonneg (Ndep.eval_nonneg ha0) hΔ0
    have h10 : Ndep.eval a * deltaScale M₀ ρ a (y.β s)
        * (1 + (refWmax canonK canonK' ν (y.β s) - refW canonK canonK' ν (y.β s) x))
        ≤ Ndep.eval a * deltaScale M₀ ρ a (y.β s) * (y.β s * ((7 + CG) * a)) :=
      mul_le_mul_of_nonneg_left h7 hNd0
    have h11 : Ndep.eval a * deltaScale M₀ ρ a (y.β s) * (y.β s * ((7 + CG) * a))
        = Ndep.eval a * M₀.eval a * ((7 + CG) * a ^ 1) * (y.β s) ^ (-(2 * pExp ρ - 2))
          * (y.β s) ^ pExp ρ := by
      have e2 : (y.β s) ^ (1 - pExp ρ) * y.β s
          = (y.β s) ^ (-(2 * pExp ρ - 2)) * (y.β s) ^ pExp ρ := by
        rw [← Real.rpow_add hβ0, ← Real.rpow_add_one hβ0.ne']
        congr 1; ring
      rw [hΔdef, pow_one]
      calc Ndep.eval a * (M₀.eval a * (y.β s) ^ (1 - pExp ρ)) * (y.β s * ((7 + CG) * a))
          = Ndep.eval a * M₀.eval a * ((7 + CG) * a) * ((y.β s) ^ (1 - pExp ρ) * y.β s) := by
            ring
        _ = _ := by rw [e2]; ring
    have h12 := mul_le_mul_of_nonneg_right h6 hβp0.le
    show (y.state s).rawZv ν ρ T x ≤ R - 7
    linarith
  -- the strip
  have hstrip' : ∀ x ∈ Icc (cutPoint (-Kc) P) (cutPoint Kh P),
      (y.state s).q * (T (y.τ s) ((y.state s).lam ρ * x) - (y.state s).Theta ρ)
        - profW ν (y.β s) x + (y.state s).Wh ≤ R - 7 := by
    intro x hx
    have hv := (abs_le.mp (hstrip x hx)).2
    show (y.state s).rawZv ν ρ T x ≤ R - 7
    linarith
  have hδ0 : 0 ≤ Nδ.eval a * deltaScale M₀ ρ a (y.β s) :=
    mul_nonneg (Nδ.eval_nonneg ha0) hΔ0
  have hcap := reserve_cap_core (Tf := T (y.τ s)) (w := profW ν (y.β s)) (ell := ell)
    hq0 hlam0 hqΘ (fun X => (hphys X).2.2.2) (fun X => (hphys X).1) hyh hcold' hstrip' hδ0
    (by linarith) hhot
  refine ⟨hcap, fun χs hχ => ?_⟩
  -- the raw perturbations at a point
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = Ctot * a * P ^ pExp ρ := ⟨_, rfl⟩
  have hPp1 : 1 ≤ P ^ pExp ρ := Real.one_le_rpow hP1 (by linarith)
  have hPPp : P ≤ P ^ pExp ρ := by
    have := Real.rpow_le_rpow_of_exponent_le hP1 hp1.le
    rwa [Real.rpow_one] at this
  have hM0 : 0 ≤ M := by rw [hMdef]; positivity
  have hβPp : (y.β s) ^ pExp ρ ≤ P ^ pExp ρ := Real.rpow_le_rpow hβ0.le hPβ (by linarith)
  have hpt : ∀ x ≥ 0, |(y.state s).rawZu ν ρ F x| + |(y.state s).rawZv ν ρ T x|
      ≤ M * (1 + x) := by
    intro x hx
    obtain ⟨hf0, hf1, hd0, hd1⟩ := hglob x hx
    have hy : |profW ν (y.β s) x - (y.state s).Wh|
        ≤ (refWmax canonK canonK' ν (y.β s) - refW canonK canonK' ν (y.β s) x) + 7 := by
      rw [abs_le]
      constructor
      · have h7 := (abs_le.mp hW).1
        have h8 := (abs_le.mp hh1).2
        show -((refWmax canonK canonK' ν (y.β s) - refW canonK canonK' ν (y.β s) x) + 7)
          ≤ refW canonK canonK' ν (y.β s) x - (calW (y.β s) + 2 * y.h s)
        linarith
      · have := hyh x
        linarith
    have hpc := reserve_point_core (Fstar := Fstar)
      (fx := refF canonK canonK' ν (y.β s) x) (wx := profW ν (y.β s) x)
      (dx := refWmax canonK canonK' ν (y.β s) - refW canonK canonK' ν (y.β s) x)
      (Tx := T (y.τ s) ((y.state s).lam ρ * x)) (Fx := F (y.τ s) ((y.state s).lam ρ * x))
      hq0 hqΘ hν0.le hν2.le (hcap _) ⟨(hphys _).2.1, (hphys _).2.2.1⟩ hf0.le hy
    have hq2 : (y.state s).q ≤ 2 * y.β s / Kminus := by
      show y.β s / y.K s ≤ 2 * y.β s / Kminus
      rw [div_le_div_iff₀ hK0 hKm]
      have := mul_le_mul_of_nonneg_left hK1 hβ0.le
      linarith
    have hqF : (y.state s).q * Fstar ≤ 2 * Fstar / Kminus * P ^ pExp ρ := by
      have h6 := mul_le_mul_of_nonneg_right hq2 hFstar.le
      have h7 : 2 * y.β s / Kminus * Fstar = 2 * Fstar / Kminus * y.β s := by ring
      have h8 : 2 * Fstar / Kminus * y.β s ≤ 2 * Fstar / Kminus * P ^ pExp ρ :=
        mul_le_mul_of_nonneg_left (hPβ.trans hPPp) (by positivity)
      linarith
    have hRup : R ≤ ρ * c₂ * P ^ pExp ρ := by
      rw [hR]
      have h6 := mul_le_mul_of_nonneg_left (hBup.trans
        (mul_le_mul_of_nonneg_left hβPp hc₂0.le)) hρ0.le
      linarith
    -- everything below `C_tot a P^p (1 + x)`
    obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = a * P ^ pExp ρ * (1 + x) := ⟨_, rfl⟩
    have hYP : P ^ pExp ρ ≤ Y := by
      rw [hY]
      have h6 : 1 * P ^ pExp ρ * 1 ≤ a * P ^ pExp ρ * (1 + x) :=
        mul_le_mul (mul_le_mul_of_nonneg_right ha1 (by positivity)) (by linarith) (by norm_num)
          (by positivity)
      linarith
    have hYa : a ≤ Y := by
      rw [hY]
      have h6 : a * 1 * 1 ≤ a * P ^ pExp ρ * (1 + x) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hPp1 ha0) (by linarith) (by norm_num)
          (by positivity)
      linarith
    have hYx : x ≤ Y := by
      rw [hY]
      have h6 : 1 * 1 * x ≤ a * P ^ pExp ρ * (1 + x) :=
        mul_le_mul (mul_le_mul ha1 hPp1 (by norm_num) ha0) (by linarith) hx (by positivity)
      linarith
    have hY1 : 1 ≤ Y := hPp1.trans hYP
    have hβY : y.β s ≤ Y := (hPβ.trans hPPp).trans hYP
    have hPY : P ≤ Y := hPPp.trans hYP
    have e : M * (1 + x) = Ctot * Y := by rw [hMdef, hY]; ring
    rw [e, hCtot]
    have t1 : 2 * Fstar / Kminus * P ^ pExp ρ ≤ 2 * Fstar / Kminus * Y :=
      mul_le_mul_of_nonneg_left hYP (by positivity)
    have t2 : ρ * c₂ * P ^ pExp ρ ≤ ρ * c₂ * Y := mul_le_mul_of_nonneg_left hYP (by positivity)
    have t3 : CG * a ≤ CG * Y := mul_le_mul_of_nonneg_left hYa hCG
    have hfx : (y.state s).rawZu ν ρ F x
        = (y.state s).q * ν * F (y.τ s) ((y.state s).lam ρ * x)
          - refF canonK canonK' ν (y.β s) x := rfl
    have hvx : (y.state s).rawZv ν ρ T x
        = (y.state s).q * (T (y.τ s) ((y.state s).lam ρ * x) - (y.state s).Theta ρ)
          - profW ν (y.β s) x + (y.state s).Wh := rfl
    rw [hfx, hvx]
    have e2 : (2 * Fstar / Kminus + 2 + ↑ρ * c₂ + 1 + 2 * CG + 8 + 3) * Y
        = 2 * Fstar / Kminus * Y + 2 * Y + ↑ρ * c₂ * Y + Y + 2 * (CG * Y) + 8 * Y + 3 * Y := by
      ring
    rw [e2]
    linarith
  have hptχ : ∀ x ≥ 0, |χs x * (y.state s).rawZu ν ρ F x| + |χs x * (y.state s).rawZv ν ρ T x|
      ≤ M * (1 + x) := by
    intro x hx
    obtain ⟨hχ0, hχ1⟩ := hχ x
    rw [abs_mul, abs_mul, abs_of_nonneg hχ0]
    have h6 := hpt x hx
    have h7 : χs x * |(y.state s).rawZu ν ρ F x| ≤ 1 * |(y.state s).rawZu ν ρ F x| :=
      mul_le_mul_of_nonneg_right hχ1 (abs_nonneg _)
    have h8 : χs x * |(y.state s).rawZv ν ρ T x| ≤ 1 * |(y.state s).rawZv ν ρ T x| :=
      mul_le_mul_of_nonneg_right hχ1 (abs_nonneg _)
    linarith
  -- the polynomial
  have hNa := hN a ha0
  rw [pow_one] at hNa
  have hinv : 0 < 1 / M₀.coeff 0 := by positivity
  have hNM : Ctot * a ≤ N.eval a := by
    have h7 : 0 ≤ Ctot * a := by positivity
    have h8 : 0 ≤ Ctot * a * (1 / M₀.coeff 0) := by positivity
    have e : 8 * Ctot * (1 + 1 / M₀.coeff 0) * a
        = 8 * (Ctot * a) + 8 * (Ctot * a * (1 / M₀.coeff 0)) := by ring
    linarith
  have hN8 : 8 * M ≤ N.eval a * P ^ pExp ρ := by
    rw [hMdef]
    have h6 : 8 * (Ctot * a) ≤ N.eval a := by
      have h8 : 0 ≤ Ctot * a * (1 / M₀.coeff 0) := by positivity
      have e : 8 * Ctot * (1 + 1 / M₀.coeff 0) * a
          = 8 * (Ctot * a) + 8 * (Ctot * a * (1 / M₀.coeff 0)) := by ring
      linarith
    have h7 := mul_le_mul_of_nonneg_right h6 (by positivity : (0 : ℝ) ≤ P ^ pExp ρ)
    linarith
  -- the norm
  have hnu : xTildeNorm a (fun x => χs x * (y.state s).rawZu ν ρ F x) ≤ 5 * M :=
    xTildeNorm_le_of_linear ha1 hM0 (fun x hx => by
      have := hptχ x hx
      have h0 := abs_nonneg (χs x * (y.state s).rawZv ν ρ T x)
      linarith)
  have hnv : xTildeNorm a (fun x => χs x * (y.state s).rawZv ν ρ T x) ≤ 5 * M :=
    xTildeNorm_le_of_linear ha1 hM0 (fun x hx => by
      have := hptχ x hx
      have h0 := abs_nonneg (χs x * (y.state s).rawZu ν ρ F x)
      linarith)
  have hnu0 : 0 ≤ xTildeNorm a (fun x => χs x * (y.state s).rawZu ν ρ F x) :=
    Real.sqrt_nonneg _
  have hnv0 : 0 ≤ xTildeNorm a (fun x => χs x * (y.state s).rawZv ν ρ T x) :=
    Real.sqrt_nonneg _
  have hnorm : √(xTildeNorm a (fun x => χs x * (y.state s).rawZu ν ρ F x) ^ 2 +
      xTildeNorm a (fun x => χs x * (y.state s).rawZv ν ρ T x) ^ 2) ≤ 8 * M := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have h6 := pow_le_pow_left₀ hnu0 hnu 2
    have h7 := pow_le_pow_left₀ hnv0 hnv 2
    have e5 : (5 * M) ^ 2 = 25 * M ^ 2 := by ring
    have e8 : (8 * M) ^ 2 = 64 * M ^ 2 := by ring
    have hM2 : 0 ≤ M ^ 2 := sq_nonneg M
    rw [e5] at h6 h7
    rw [e8]
    linarith
  refine ⟨fun x hx => ?_, hnorm.trans hN8, fun H hH => ?_⟩
  · refine (hptχ x hx).trans ?_
    rw [hMdef]
    have h6 : Ctot * a * P ^ pExp ρ ≤ N.eval a * P ^ pExp ρ :=
      mul_le_mul_of_nonneg_right hNM (by positivity)
    exact mul_le_mul_of_nonneg_right h6 (by linarith)
  · -- the reserve term
    have hPH0 : 0 < P ^ (-H) := Real.rpow_pos_of_pos hP0 _
    have h6 : P ^ (-H) * √(xTildeNorm a (fun x => χs x * (y.state s).rawZu ν ρ F x) ^ 2 +
        xTildeNorm a (fun x => χs x * (y.state s).rawZv ν ρ T x) ^ 2) ≤ P ^ (-H) * (8 * M) :=
      mul_le_mul_of_nonneg_left hnorm hPH0.le
    have h7 : P ^ (-H) * P ^ pExp ρ ≤ (y.β s) ^ (1 - pExp ρ) := by
      rw [← Real.rpow_add hP0]
      have h8 : P ^ (-H + pExp ρ) ≤ P ^ (1 - pExp ρ) :=
        Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
      exact h8.trans (Real.rpow_le_rpow_of_nonpos hβ0 hPβ (by linarith))
    have h9 : P ^ (-H) * (8 * M) = 8 * (Ctot * a) * (P ^ (-H) * P ^ pExp ρ) := by
      rw [hMdef]; ring
    have h10 : 8 * (Ctot * a) * (P ^ (-H) * P ^ pExp ρ)
        ≤ 8 * (Ctot * a) * (y.β s) ^ (1 - pExp ρ) :=
      mul_le_mul_of_nonneg_left h7 (by positivity)
    -- `β^{1−p} ≤ Δ/c_M`
    have h11 : (y.β s) ^ (1 - pExp ρ) ≤ 1 / M₀.coeff 0 * deltaScale M₀ ρ a (y.β s) := by
      rw [hΔdef]
      have h12 : M₀.coeff 0 * (y.β s) ^ (1 - pExp ρ) ≤ M₀.eval a * (y.β s) ^ (1 - pExp ρ) :=
        mul_le_mul_of_nonneg_right hMc hR0.le
      have e : 1 / M₀.coeff 0 * (M₀.eval a * (y.β s) ^ (1 - pExp ρ))
          = (M₀.eval a * (y.β s) ^ (1 - pExp ρ)) / M₀.coeff 0 := by ring
      rw [e, le_div_iff₀ hcM]
      linarith
    have h13 : 8 * (Ctot * a) * (y.β s) ^ (1 - pExp ρ)
        ≤ 8 * (Ctot * a) * (1 / M₀.coeff 0 * deltaScale M₀ ρ a (y.β s)) :=
      mul_le_mul_of_nonneg_left h11 (by positivity)
    have h14 : 8 * (Ctot * a) * (1 / M₀.coeff 0 * deltaScale M₀ ρ a (y.β s))
        ≤ N.eval a * deltaScale M₀ ρ a (y.β s) := by
      have h15 : 8 * (Ctot * a) * (1 / M₀.coeff 0) ≤ N.eval a := by
        have h16 : 0 ≤ Ctot * a := by positivity
        have e : 8 * Ctot * (1 + 1 / M₀.coeff 0) * a
            = 8 * (Ctot * a) + 8 * (Ctot * a) * (1 / M₀.coeff 0) := by ring
        linarith
      have := mul_le_mul_of_nonneg_right h15 hΔ0
      linarith
    linarith

end ThermoBlowup.DynCold
