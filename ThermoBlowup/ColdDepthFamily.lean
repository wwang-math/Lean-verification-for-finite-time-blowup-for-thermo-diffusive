/-
# Theorem `coldtrajv5:depth` for the constructed family

**Theorem `coldtrajv5:depth`** (cold depth from phase, strip, and initial values). Let `ρ ≥ 2` be
an integer, `p = ρ/(ρ − 1)`, and let the reference profile be the constructed family with
`L = 1/ν > p`. Along a chart `β(s)` on a time interval `[s₀, s₁]` with `β_s = eβ`,
`K ∈ [K₋, K₊]`, `0 ≤ e ≤ N(a)β^{−p}`, `|b| + |h| + |c| ≤ N(a)Δ`, `Δ = M₀(a)β^{1−p}`
(`(coldtrajv5:gauge)`), let the raw temperature perturbation `v` solve the raw equation
`(coldtrajv5:v)` on the cold region `|x| ≤ ζ(s)`, `ζ = 1 − (K_c log P_b + c₀)/P_b`, with the
fuel cap `0 ≤ f + u ≤ Cβ`, and suppose `|v(s, ±ζ(s))| ≤ N_bd(a)Δ`,
`|v(s₀, x)| ≤ N_in(a₀)Δ₀(1 + d(s₀, x))`, `d = w_f − w₀`. Then, for every sufficiently large cut
`K_c` and all large profiles,

* `|v(s, x)| ≤ N_dep(a)Δ(1 + d(s, x))` on the cold region (`(coldtrajv5:depthbound)`), with a
  polynomial `N_dep` fixed before the chart, the time interval and the fields;
* `|𝔑(s, x)| ≤ P(s)^{−J}` (`(coldtrajv5:smallreaction)`);
* `|y_h + v| ≤ δB` for any prescribed `δ > 0` (so `y_h + v ≥ −B`).

The proof is the paper's comparison with the barrier `Z = M(a)Δ(1 + G)`; the trial bound
`|v| ≤ 2Z` and the continuity argument are replaced by the one-sided Lipschitz form of the
comparison principle (`depth_comparison`).
-/
import ThermoBlowup.ColdDepthCmp
import ThermoBlowup.ColdDepthFacts
import ThermoBlowup.ColdDepthArith
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- **The chart derivatives of the barrier data** (`ā = a + a⁻¹`, the endpoint `ζ` and the
amplitude `C a^n β^{1−p}`) along `β_s = eβ`: `|ā_s| ≤ 3e`, `|ζ_s| ≤ 6eK_c a/P_b`
(`|ζ_s| ≤ N(a)e/P`), `|m_s| ≤ (3n + p)e·m` (`|(log(MΔ))_s| ≤ N(a)e`). -/
lemma cold_chart_derivs {ν Kc : ℝ} {β : ℝ → ℝ} {s e CMm p : ℝ} (n : ℕ)
    (Fs : ColdFacts K K' ν Kc (β s)) (hβd : HasDerivAt β (e * β s) s) (he : 0 ≤ e)
    (hKc : 7 ≤ Kc) (hCMm : 0 ≤ CMm) (hp : 1 ≤ p) :
    ∃ α' ζ' m' : ℝ,
      HasDerivAt (fun σ => famA K K' ν (β σ) + 1 / famA K K' ν (β σ)) α' s ∧
      HasDerivAt (fun σ => coldZeta Kc (famA K K' ν (β σ))) ζ' s ∧
      HasDerivAt (fun σ => CMm * famA K K' ν (β σ) ^ n * β σ ^ (1 - p)) m' s ∧
      |α'| ≤ 3 * e ∧
      |ζ'| ≤ 3 * e * (2 * Kc * famA K K' ν (β s)) / Pstar (famA K K' ν (β s)) ∧
      |m'| ≤ (3 * n + p) * e * (CMm * famA K K' ν (β s) ^ n * β s ^ (1 - p)) := by
  obtain ⟨a', hda, ha1, ha2⟩ := Fs.hda
  obtain ⟨P', hdP, hP'b⟩ := Fs.hdP
  have ha := Fs.ha
  have hβ1 := Fs.hβ
  have hβ0 : 0 < β s := by linarith
  have hP8 := Fs.hPb
  have hlogP := Fs.hlogP
  have hPβ := Fs.hPβ
  have hlogβ := Fs.hlogβ
  have hc := innerC0_bounds
  have hPb : 0 < Pstar (famA K K' ν (β s)) := by linarith
  have ha0 : 0 < famA K K' ν (β s) := by linarith
  have hlogP0 : 0 ≤ log (Pstar (famA K K' ν (β s))) := by
    have := Real.log_le_log hβ0 hPβ
    linarith
  -- `a ∘ β` and `P_b ∘ β`
  have haS : HasDerivAt (fun σ => famA K K' ν (β σ)) (a' * (e * β s)) s := hda.comp s hβd
  have hPS : HasDerivAt (fun σ => Pstar (famA K K' ν (β σ))) (P' * (e * β s)) s :=
    HasDerivAt.comp s hdP hβd
  have hA' : |a' * (e * β s)| ≤ 11 / 5 * e := by
    have e1 : a' * (e * β s) = e * (β s * a') := by ring
    rw [e1, abs_mul, abs_of_nonneg he, abs_of_nonneg (by linarith)]
    nlinarith
  have hPiB : |P' * (e * β s)| ≤ 3 * Pstar (famA K K' ν (β s)) * e := by
    have e1 : P' * (e * β s) = e * (β s * P') := by ring
    rw [e1, abs_mul, abs_of_nonneg he]
    nlinarith
  -- `ā`
  have hα : HasDerivAt (fun σ => famA K K' ν (β σ) + 1 / famA K K' ν (β σ))
      (a' * (e * β s) + -(a' * (e * β s)) / famA K K' ν (β s) ^ 2) s := by
    have h := haS.add (haS.inv ha0.ne')
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun σ => ?_)
    show famA K K' ν (β σ) + 1 / famA K K' ν (β σ) =
      famA K K' ν (β σ) + (famA K K' ν (β σ))⁻¹
    rw [one_div]
  have hαb : |a' * (e * β s) + -(a' * (e * β s)) / famA K K' ν (β s) ^ 2| ≤ 3 * e := by
    have e1 : a' * (e * β s) + -(a' * (e * β s)) / famA K K' ν (β s) ^ 2 =
        a' * (e * β s) * (1 - 1 / famA K K' ν (β s) ^ 2) := by
      field_simp
      ring
    rw [e1, abs_mul]
    have h1 : |1 - 1 / famA K K' ν (β s) ^ 2| ≤ 1 := by
      have h2 : 0 < 1 / famA K K' ν (β s) ^ 2 := by positivity
      have h3 : 1 / famA K K' ν (β s) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith
      rw [abs_le]
      constructor <;> linarith
    calc |a' * (e * β s)| * |1 - 1 / famA K K' ν (β s) ^ 2| ≤ 11 / 5 * e * 1 :=
          mul_le_mul hA' h1 (abs_nonneg _) (by positivity)
      _ ≤ 3 * e := by linarith
  -- `ζ`
  have hlog := hPS.log hPb.ne'
  have hN : HasDerivAt (fun σ => Kc * log (Pstar (famA K K' ν (β σ))) + innerC0)
      (Kc * (P' * (e * β s) / Pstar (famA K K' ν (β s)))) s := (hlog.const_mul Kc).add_const innerC0
  have hq := (hN.div hPS hPb.ne').const_sub 1
  have hζ : HasDerivAt (fun σ => coldZeta Kc (famA K K' ν (β σ)))
      (-((Kc * (P' * (e * β s) / Pstar (famA K K' ν (β s))) * Pstar (famA K K' ν (β s)) -
        (Kc * log (Pstar (famA K K' ν (β s))) + innerC0) * (P' * (e * β s))) /
          Pstar (famA K K' ν (β s)) ^ 2)) s := hq
  have hζb : |-((Kc * (P' * (e * β s) / Pstar (famA K K' ν (β s))) * Pstar (famA K K' ν (β s)) -
        (Kc * log (Pstar (famA K K' ν (β s))) + innerC0) * (P' * (e * β s))) /
          Pstar (famA K K' ν (β s)) ^ 2)| ≤
      3 * e * (2 * Kc * famA K K' ν (β s)) / Pstar (famA K K' ν (β s)) := by
    have e2 : -((Kc * (P' * (e * β s) / Pstar (famA K K' ν (β s))) * Pstar (famA K K' ν (β s)) -
        (Kc * log (Pstar (famA K K' ν (β s))) + innerC0) * (P' * (e * β s))) /
          Pstar (famA K K' ν (β s)) ^ 2) =
        P' * (e * β s) * (Kc * log (Pstar (famA K K' ν (β s))) + innerC0 - Kc) /
          Pstar (famA K K' ν (β s)) ^ 2 := by
      field_simp
      ring
    have hNK : |Kc * log (Pstar (famA K K' ν (β s))) + innerC0 - Kc| ≤
        2 * Kc * famA K K' ν (β s) := by
      rw [abs_le]
      constructor <;> nlinarith
    rw [e2, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Pstar (famA K K' ν (β s)) ^ 2)]
    have h1 : |P' * (e * β s)| * |Kc * log (Pstar (famA K K' ν (β s))) + innerC0 - Kc| ≤
        3 * Pstar (famA K K' ν (β s)) * e * (2 * Kc * famA K K' ν (β s)) :=
      mul_le_mul hPiB hNK (abs_nonneg _) (by positivity)
    have h2 : 3 * Pstar (famA K K' ν (β s)) * e * (2 * Kc * famA K K' ν (β s)) /
        Pstar (famA K K' ν (β s)) ^ 2 =
        3 * e * (2 * Kc * famA K K' ν (β s)) / Pstar (famA K K' ν (β s)) := by
      field_simp
    rw [← h2]
    exact div_le_div_of_nonneg_right h1 (by positivity)
  -- the amplitude
  have hpow := haS.pow n
  have hrp := hβd.rpow_const (p := 1 - p) (Or.inl hβ0.ne')
  have hm := (hpow.const_mul CMm).mul hrp
  have hrpw : β s * β s ^ (1 - p - 1) = β s ^ (1 - p) := by
    rw [Real.rpow_sub_one hβ0.ne']
    field_simp
  have hD0 : 0 < β s ^ (1 - p) := Real.rpow_pos_of_pos hβ0 _
  have han1 : famA K K' ν (β s) ^ (n - 1) ≤ famA K K' ν (β s) ^ n :=
    pow_le_pow_right₀ (by linarith) (Nat.sub_le n 1)
  have han0 : 0 < famA K K' ν (β s) ^ n := by positivity
  have hmb : |CMm * (↑n * famA K K' ν (β s) ^ (n - 1) * (a' * (e * β s))) * β s ^ (1 - p) +
      CMm * famA K K' ν (β s) ^ n * (e * β s * (1 - p) * β s ^ (1 - p - 1))| ≤
      (3 * n + p) * e * (CMm * famA K K' ν (β s) ^ n * β s ^ (1 - p)) := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have t1 : |CMm * (↑n * famA K K' ν (β s) ^ (n - 1) * (a' * (e * β s))) * β s ^ (1 - p)| ≤
        11 / 5 * n * e * (CMm * famA K K' ν (β s) ^ n * β s ^ (1 - p)) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hCMm, abs_of_nonneg hn0,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ famA K K' ν (β s) ^ (n - 1)),
        abs_of_pos hD0]
      have h1 : ↑n * famA K K' ν (β s) ^ (n - 1) * |a' * (e * β s)| ≤
          ↑n * famA K K' ν (β s) ^ n * (11 / 5 * e) :=
        mul_le_mul (mul_le_mul_of_nonneg_left han1 hn0) hA' (abs_nonneg _) (by positivity)
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hCMm) hD0.le
      linarith
    have t2 : |CMm * famA K K' ν (β s) ^ n * (e * β s * (1 - p) * β s ^ (1 - p - 1))| ≤
        (p - 1) * e * (CMm * famA K K' ν (β s) ^ n * β s ^ (1 - p)) := by
      have e3 : CMm * famA K K' ν (β s) ^ n * (e * β s * (1 - p) * β s ^ (1 - p - 1)) =
          -((p - 1) * e * (CMm * famA K K' ν (β s) ^ n * (β s * β s ^ (1 - p - 1)))) := by ring
      rw [e3, hrpw, abs_neg, abs_of_nonneg (by positivity)]
    have t3 := abs_add_le
      (CMm * (↑n * famA K K' ν (β s) ^ (n - 1) * (a' * (e * β s))) * β s ^ (1 - p))
      (CMm * famA K K' ν (β s) ^ n * (e * β s * (1 - p) * β s ^ (1 - p - 1)))
    have hX : 0 ≤ e * (CMm * famA K K' ν (β s) ^ n * β s ^ (1 - p)) := by positivity
    nlinarith
  exact ⟨_, _, _, hα, hζ, hm, hαb, hζb, hmb⟩

/-- **The barrier against the depth** (`(coldtrajv5:Gcompare)`) for the constructed family:
`G(0) ≤ 3P_b`, `φ(ā, ζ) ≤ 4P_b`, and on the cold interval `1 + G ≤ 40(1 + d)`,
`1 + d ≤ (K_c + 14)a(1 + G)`, `K_c log P_b − 16 ≤ d ≤ P_b + 10`. -/
lemma cold_barrier_bounds {ν Kc β : ℝ} (Fs : ColdFacts K K' ν Kc β) (hKc : 7 ≤ Kc) :
    0 ≤ depthBarrier (famA K K' ν β + 1 / famA K K' ν β) (coldZeta Kc (famA K K' ν β)) 0 ∧
    depthBarrier (famA K K' ν β + 1 / famA K K' ν β) (coldZeta Kc (famA K K' ν β)) 0 ≤
      3 * Pstar (famA K K' ν β) ∧
    0 ≤ depthPhi (famA K K' ν β + 1 / famA K K' ν β) (coldZeta Kc (famA K K' ν β)) ∧
    depthPhi (famA K K' ν β + 1 / famA K K' ν β) (coldZeta Kc (famA K K' ν β)) ≤
      4 * Pstar (famA K K' ν β) ∧
    ∀ x, |x| ≤ coldZeta Kc (famA K K' ν β) →
      1 + depthBarrier (famA K K' ν β + 1 / famA K K' ν β) (coldZeta Kc (famA K K' ν β)) x ≤
        40 * (1 + (refWmax K K' ν β - refW K K' ν β x)) ∧
      1 + (refWmax K K' ν β - refW K K' ν β x) ≤ (Kc + 14) * famA K K' ν β *
        (1 + depthBarrier (famA K K' ν β + 1 / famA K K' ν β) (coldZeta Kc (famA K K' ν β)) x) ∧
      Kc * log (Pstar (famA K K' ν β)) - 16 ≤ refWmax K K' ν β - refW K K' ν β x ∧
      refWmax K K' ν β - refW K K' ν β x ≤ Pstar (famA K K' ν β) + 10 ∧
      0 ≤ depthBarrier (famA K K' ν β + 1 / famA K K' ν β) (coldZeta Kc (famA K K' ν β)) x := by
  have ha := Fs.ha
  have ha0 : 0 < famA K K' ν β := by linarith
  have ha1 : (1 : ℝ) ≤ famA K K' ν β := by linarith
  have hζ0 := Fs.hζ0
  have hζ1 := Fs.hζ1
  have hζ0' : (0 : ℝ) ≤ coldZeta Kc (famA K K' ν β) := by linarith
  have hP8 := Fs.hPb
  have hc := innerC0_bounds
  obtain ⟨hedge1, hedge2⟩ := Fs.hedge
  have hinv0 : 0 < 1 / famA K K' ν β := by positivity
  have hinv1 : 1 / famA K K' ν β ≤ 1 := by rw [div_le_one ha0]; linarith
  have haα : famA K K' ν β ≤ famA K K' ν β + 1 / famA K K' ν β := by linarith
  have hα1 : famA K K' ν β + 1 / famA K K' ν β ≤ famA K K' ν β + 1 := by linarith
  have hsplit : ∀ t : ℝ, depth (famA K K' ν β) (coldZeta Kc (famA K K' ν β)) t =
      depth (famA K K' ν β) 1 t - depth (famA K K' ν β) 1 (coldZeta Kc (famA K K' ν β)) := by
    intro t; unfold depth; ring
  have hdζ0 : 0 ≤ depth (famA K K' ν β) 1 (coldZeta Kc (famA K K' ν β)) :=
    depth_nonneg ha0.le ⟨hζ0', hζ1.le⟩
  have hlogP := Fs.hlogP
  have hlogP0 : 0 ≤ log (Pstar (famA K K' ν β)) := by
    have := Real.log_le_log (by linarith [Fs.hβ]) Fs.hPβ
    linarith [Fs.hlogβ]
  refine ⟨(depthBarrier_nonneg le_rfl hζ0').1, ?_, depthPhi_nonneg hζ0', ?_, ?_⟩
  · have h1 := depthBarrier_le_depth ha1 haα hα1 le_rfl hζ0' hζ1.le
    rw [hsplit] at h1
    have h2 := Fs.hdepth0 0 ⟨le_rfl, zero_le_one⟩
    linarith
  · have h1 := depthPhi_le (by linarith : (0 : ℝ) ≤ famA K K' ν β + 1 / famA K K' ν β) hζ0'
      hζ1.le
    have h2 : exp ((famA K K' ν β + 1 / famA K K' ν β) / 2) ≤
        2 * Pstar (famA K K' ν β) := by
      have e1 : (famA K K' ν β + 1 / famA K K' ν β) / 2 =
          1 / famA K K' ν β / 2 + famA K K' ν β / 2 := by ring
      rw [e1, exp_add]
      have h3 : exp (1 / famA K K' ν β / 2) ≤ 2 := by
        have h4 : exp (1 / famA K K' ν β / 2) ≤ exp (1 / 2) := exp_le_exp.mpr (by linarith)
        have h5 : exp (1 / 2 : ℝ) ≤ 2 := by
          have := Real.exp_one_lt_d9
          have h6 : exp (1 / 2 : ℝ) ^ 2 = exp 1 := by
            rw [← Real.exp_nat_mul]; norm_num
          nlinarith [exp_pos (1 / 2 : ℝ)]
        linarith
      exact mul_le_mul h3 Fs.hexpP (exp_pos _).le (by norm_num)
    linarith
  · intro x hx
    have hax0 : 0 ≤ |x| := abs_nonneg x
    obtain ⟨hsh1, hsh2⟩ := Fs.hshape x (hx.trans hζ1.le)
    have hd0 := Fs.hd0 x
    have hGx : depthBarrier (famA K K' ν β + 1 / famA K K' ν β) (coldZeta Kc (famA K K' ν β)) x =
        depthBarrier (famA K K' ν β + 1 / famA K K' ν β) (coldZeta Kc (famA K K' ν β)) |x| :=
      (depthBarrier_abs _ _ _).symm
    have hG0 := (depthBarrier_nonneg (ab := famA K K' ν β + 1 / famA K K' ν β) hax0 hx).1
    have hup := depthBarrier_le_depth ha1 haα hα1 hax0 hx hζ1.le
    have hlo := depth_le_depthBarrier ha0.le haα hax0 hx
    rw [hsplit] at hup hlo
    have hmono := depth_one_anti ha0.le hax0 hx
    have hdep0 := Fs.hdepth0 |x| ⟨hax0, hx.trans hζ1.le⟩
    rw [hGx]
    refine ⟨by linarith, ?_, by linarith, by linarith, hG0⟩
    have h1 : 1 + (refWmax K K' ν β - refW K K' ν β x) ≤ 12 + Kc * famA K K' ν β +
        2 * famA K K' ν β * depthBarrier (famA K K' ν β + 1 / famA K K' ν β)
          (coldZeta Kc (famA K K' ν β)) |x| := by
      have : Kc * log (Pstar (famA K K' ν β)) ≤ Kc * famA K K' ν β :=
        mul_le_mul_of_nonneg_left hlogP (by linarith)
      linarith
    have h2 : 0 ≤ famA K K' ν β * depthBarrier (famA K K' ν β + 1 / famA K K' ν β)
        (coldZeta Kc (famA K K' ν β)) |x| := mul_nonneg ha0.le hG0
    nlinarith

lemma pExp_nat_bounds {ρ : ℕ} (hρ : 2 ≤ ρ) : 1 < pExp ρ ∧ pExp ρ ≤ 2 := by
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  refine ⟨one_lt_pExp (by linarith), ?_⟩
  unfold pExp
  rw [div_le_iff₀ (by linarith)]
  linarith

set_option maxHeartbeats 1600000 in
/-- **The thresholds of Theorem `coldtrajv5:depth`**: for all large `β` the reference estimates
hold together with every smallness condition used in the comparison
("after increasing the common initial threshold"). -/
lemma cold_thresholds (hF : ColdFamily K K') {ρ : ℕ} (hρ : 2 ≤ ρ) {ν L : ℝ} (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν ≤ 1) (hνL : ν * L = 1) (hpL : pExp ρ < L) {Km Kp : ℝ} (hKm : 0 < Km)
    (hKmp : Km ≤ Kp) {Kc : ℝ} (hKc : 7 ≤ Kc) {Cg CM Cf CMm J δ N3 Kq : ℝ} (Dg DM n : ℕ)
    (hCf : 0 ≤ Cf) (hN3 : 0 ≤ N3) (hKq : 0 ≤ Kq) (hJ : 0 < J) (hδ : 0 < δ) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ColdFacts K K' ν Kc β ∧
      Cg * CM * famA K K' ν β ^ (Dg + DM + 1) * β ^ (1 - pExp ρ) ≤ 1 ∧
      2 * N3 * Cg * famA K K' ν β ^ (Dg + 1) * β ^ (1 - pExp ρ) ≤ 1 / 4 ∧
      famMu K K' ν β * Pstar (famA K K' ν β) * N3 ≤ 1 / 4 ∧
      6 * (famMu K K' ν β * Pstar (famA K K' ν β)) ≤ β ^ (1 - pExp ρ) ∧
      8 * (Cf + 1) * exp 8 * Pstar (famA K K' ν β) ^ (-(J + 1)) ≤ β ^ (1 - pExp ρ) ∧
      160 * (CMm * famA K K' ν β ^ n * β ^ (1 - pExp ρ)) ≤ 1 ∧
      4 * (Cf + 1) * exp 8 * (2 : ℝ) ^ J ≤ Pstar (famA K K' ν β) ∧
      ∀ Kv : ℝ, Km ≤ Kv → Kv ≤ Kp → 0 < chartB ρ β Kv ∧
        128 * Kq * Pstar (famA K K' ν β) ≤ chartB ρ β Kv ∧
        6 * Pstar (famA K K' ν β) ≤ ρ * chartB ρ β Kv ∧
        3 * Pstar (famA K K' ν β) ≤ δ * chartB ρ β Kv := by
  obtain ⟨hp1, hp2⟩ := pExp_nat_bounds hρ
  have hν0 : 0 < ν := by linarith
  have hL : L = 1 / ν := by field_simp; linarith
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hKp : 0 < Kp := lt_of_lt_of_le hKm hKmp
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ((ρ : ℝ) * Kp) ^ pExp ρ := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by rw [hQ]; positivity
  obtain ⟨β₁, hfacts⟩ := cold_facts hF hKc
  have E1 := eventually_poly_le_rpow (Cg * CM) (Dg + DM + 1) (sub_pos.mpr hp1)
  have E2 := eventually_poly_le_rpow (8 * N3 * Cg) (Dg + 1) (sub_pos.mpr hp1)
  have E3 := eventually_poly_le_rpow (64 * exp 7 * N3) 3
    (sub_pos.mpr (hp1.trans hpL) : (0 : ℝ) < L - 1)
  have E4 := eventually_poly_le_rpow (96 * exp 7) 3 (sub_pos.mpr hpL)
  have E5 := eventually_poly_le_rpow (8 * (Cf + 1) * exp 8) 0
    (by linarith : (0 : ℝ) < J + 2 - pExp ρ)
  have E6 := eventually_poly_le_rpow (160 * CMm) n (sub_pos.mpr hp1)
  have E7a := eventually_poly_le_rpow (256 * Kq * Q) 1 (sub_pos.mpr hp1)
  have E7b := eventually_poly_le_rpow (12 * Q) 1 (sub_pos.mpr hp1)
  have E7c := eventually_poly_le_rpow (6 / δ * Q) 1 (sub_pos.mpr hp1)
  have E8 : ∀ᶠ β : ℝ in atTop, 4 * (Cf + 1) * exp 8 * (2 : ℝ) ^ J ≤ β := eventually_ge_atTop _
  obtain ⟨β₂, hE⟩ := Filter.eventually_atTop.mp
    (E1.and (E2.and (E3.and (E4.and (E5.and (E6.and (E7a.and (E7b.and (E7c.and E8)))))))))
  refine ⟨max β₁ β₂, fun β hβ => ?_⟩
  have Fs := hfacts β (le_trans (le_max_left _ _) hβ) ν ⟨hν1, hν2⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7a, e7b, e7c, e8⟩ := hE β (le_trans (le_max_right _ _) hβ)
  have ha := Fs.ha
  have ha0 : (0 : ℝ) ≤ famA K K' ν β := by linarith
  have halog := Fs.halog
  have hβ1 := Fs.hβ
  have hβ0 : 0 < β := by linarith
  have hPβ := Fs.hPβ
  have hPβa := Fs.hPβa
  have hPb0 : 0 < Pstar (famA K K' ν β) := by linarith [Fs.hPb]
  have hμ0 := Fs.hmu
  have hmuP := Fs.hmuP
  rw [← hL] at hmuP
  have hD1 : 0 < β ^ (1 - pExp ρ) := Real.rpow_pos_of_pos hβ0 _
  have r1 : β ^ (pExp ρ - 1) * β ^ (1 - pExp ρ) = 1 := by
    rw [← Real.rpow_add hβ0, show pExp ρ - 1 + (1 - pExp ρ) = 0 by ring, Real.rpow_zero]
  have r2 : β ^ (L - 1) * β ^ (1 - L) = 1 := by
    rw [← Real.rpow_add hβ0, show L - 1 + (1 - L) = 0 by ring, Real.rpow_zero]
  have r3 : β ^ (L - pExp ρ) * β ^ (1 - L) = β ^ (1 - pExp ρ) := by
    rw [← Real.rpow_add hβ0]; congr 1; ring
  have r4 : β ^ (J + 2 - pExp ρ) * β ^ (-(J + 1)) = β ^ (1 - pExp ρ) := by
    rw [← Real.rpow_add hβ0]; congr 1; ring
  have r5 : β ^ (pExp ρ - 1) * β = β ^ pExp ρ := by
    rw [← Real.rpow_add_one hβ0.ne']; congr 1; ring
  have hDL : 0 < β ^ (1 - L) := Real.rpow_pos_of_pos hβ0 _
  have h3a : 0 ≤ famA K K' ν β ^ 3 := by positivity
  refine ⟨Fs, ?_, ?_, ?_, ?_, ?_, ?_, e8.trans hPβ, ?_⟩
  · have := mul_le_mul_of_nonneg_right (e1 _ ha0 halog) hD1.le
    rw [r1] at this
    exact this
  · have := mul_le_mul_of_nonneg_right (e2 _ ha0 halog) hD1.le
    rw [r1] at this
    linarith
  · have h1 := mul_le_mul_of_nonneg_right (e3 _ ha0 halog) hDL.le
    rw [r2] at h1
    have h2 : famMu K K' ν β * Pstar (famA K K' ν β) * N3 ≤
        16 * exp 7 * famA K K' ν β ^ 3 * β ^ (1 - L) * N3 :=
      mul_le_mul_of_nonneg_right hmuP hN3
    linarith
  · have h1 := mul_le_mul_of_nonneg_right (e4 _ ha0 halog) hDL.le
    rw [r3] at h1
    linarith
  · have h1 : Pstar (famA K K' ν β) ^ (-(J + 1)) ≤ β ^ (-(J + 1)) :=
      Real.rpow_le_rpow_of_nonpos hβ0 hPβ (by linarith)
    have h2 := e5 _ ha0 halog
    rw [pow_zero, mul_one] at h2
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos hβ0 (-(J + 1))).le
    rw [r4] at h3
    have h4 : 8 * (Cf + 1) * exp 8 * Pstar (famA K K' ν β) ^ (-(J + 1)) ≤
        8 * (Cf + 1) * exp 8 * β ^ (-(J + 1)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  · have := mul_le_mul_of_nonneg_right (e6 _ ha0 halog) hD1.le
    rw [r1] at this
    linarith
  · intro Kv hK1 hK2
    obtain ⟨hB1, -⟩ := chartB_bounds hρ hβ0 hKm hK1 hK2
    rw [← hQ] at hB1
    have hβp : 0 < β ^ pExp ρ := Real.rpow_pos_of_pos hβ0 _
    have hB0 : 0 < chartB ρ β Kv := lt_of_lt_of_le (div_pos hβp hQ0) hB1
    have hQB : β ^ pExp ρ ≤ Q * chartB ρ β Kv := by
      rw [div_le_iff₀ hQ0] at hB1
      linarith
    have hPa : Pstar (famA K K' ν β) ≤ 2 * (famA K K' ν β * β) := by linarith
    have h7a := mul_le_mul_of_nonneg_right (e7a _ ha0 halog) hβ0.le
    have h7b := mul_le_mul_of_nonneg_right (e7b _ ha0 halog) hβ0.le
    have h7c := mul_le_mul_of_nonneg_right (e7c _ ha0 halog) hβ0.le
    rw [r5, pow_one] at h7a h7b h7c
    refine ⟨hB0, ?_, ?_, ?_⟩
    · have h1 : Q * (128 * Kq * Pstar (famA K K' ν β)) ≤ Q * chartB ρ β Kv := by
        have h2 : Q * (128 * Kq * Pstar (famA K K' ν β)) ≤
            Q * (128 * Kq * (2 * (famA K K' ν β * β))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPa (by positivity)) hQ0.le
        linarith
      exact le_of_mul_le_mul_left h1 hQ0
    · have h1 : Q * (6 * Pstar (famA K K' ν β)) ≤ Q * chartB ρ β Kv := by
        have h2 : Q * (6 * Pstar (famA K K' ν β)) ≤ Q * (6 * (2 * (famA K K' ν β * β))) :=
          mul_le_mul_of_nonneg_left (by linarith) hQ0.le
        linarith
      have h3 := le_of_mul_le_mul_left h1 hQ0
      have h4 : chartB ρ β Kv ≤ ρ * chartB ρ β Kv :=
        le_mul_of_one_le_left hB0.le (by linarith)
      linarith
    · have h1 : Q * (3 * Pstar (famA K K' ν β)) ≤ Q * (δ * chartB ρ β Kv) := by
        have h2 : Q * (3 * Pstar (famA K K' ν β)) ≤ Q * (3 * (2 * (famA K K' ν β * β))) :=
          mul_le_mul_of_nonneg_left (by linarith) hQ0.le
        have h3 : δ * (6 / δ * Q * famA K K' ν β * β) = Q * (3 * (2 * (famA K K' ν β * β))) := by
          field_simp
          ring
        have h4 : δ * (6 / δ * Q * famA K K' ν β * β) ≤ δ * β ^ pExp ρ :=
          mul_le_mul_of_nonneg_left h7c hδ.le
        have h5 : δ * β ^ pExp ρ ≤ δ * (Q * chartB ρ β Kv) :=
          mul_le_mul_of_nonneg_left hQB hδ.le
        linarith
      exact le_of_mul_le_mul_left h1 hQ0

/-- The gauge is at most `1/a` once `C_g C_M a^{D_g+D_M+1}β^{1−p} ≤ 1`. -/
lemma gauge_small {a D1 Cg CM M0 : ℝ} {Dg DM : ℕ} (ha : 1 ≤ a) (hD1 : 0 ≤ D1) (hCg : 0 ≤ Cg)
    (hM0 : M0 ≤ CM * a ^ DM) (S1 : Cg * CM * a ^ (Dg + DM + 1) * D1 ≤ 1) :
    Cg * a ^ Dg * (M0 * D1) ≤ 1 / a := by
  have ha0 : 0 < a := by linarith
  have h1 : Cg * a ^ Dg * (M0 * D1) ≤ Cg * a ^ Dg * (CM * a ^ DM * D1) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM0 hD1) (by positivity)
  have h2 := mul_le_mul_of_nonneg_right h1 ha0.le
  have h3 : Cg * a ^ Dg * (CM * a ^ DM * D1) * a = Cg * CM * a ^ (Dg + DM + 1) * D1 := by ring
  rw [le_div_iff₀ ha0]
  linarith

set_option maxHeartbeats 1600000 in
/-- **The forcing and the reaction on the cold interval for the constructed family**
(`(coldtrajv5:forcing)`, `(coldtrajv5:smallreaction)`), for any value `w` below the barrier. -/
lemma cold_depth_forcing {ρ : ℕ} (hρ : 2 ≤ ρ) {ν L Kc β J Cg CM Cf CMm Kq B : ℝ}
    {Dg DM n : ℕ} {M₀ : ℝ → ℝ} (hν1 : 1 / 2 ≤ ν) (hνL : ν * L = 1)
    (hKc7 : 7 ≤ Kc) (hKcJ : 2 * J + 8 ≤ Kc) (hCg : 0 ≤ Cg) (hCM : 0 ≤ CM) (hCf : 0 ≤ Cf)
    (hM00 : 0 ≤ M₀ (famA K K' ν β)) (hM2 : M₀ (famA K K' ν β) ≤ CM * famA K K' ν β ^ DM)
    (hn : Dg + DM + 1 ≤ n) (hCMm : 2 * (2 * Cg * CM + 604 * Cg + 2) ≤ CMm)
    (hKq : Kq = (ρ : ℝ) * (ρ - 1) * ((1 / 2 : ℝ) ^ ((ρ : ℝ) - 2) + (3 / 2 : ℝ) ^ ((ρ : ℝ) - 2)))
    (Fs : ColdFacts K K' ν Kc β)
    (S1 : Cg * CM * famA K K' ν β ^ (Dg + DM + 1) * β ^ (1 - pExp ρ) ≤ 1)
    (S4 : 6 * (famMu K K' ν β * Pstar (famA K K' ν β)) ≤ β ^ (1 - pExp ρ))
    (S5 : 8 * (Cf + 1) * exp 8 * Pstar (famA K K' ν β) ^ (-(J + 1)) ≤ β ^ (1 - pExp ρ))
    (S6 : 160 * (CMm * famA K K' ν β ^ n * β ^ (1 - pExp ρ)) ≤ 1)
    (hB0 : 0 < B) (S7a : 128 * Kq * Pstar (famA K K' ν β) ≤ B)
    (S7b : 6 * Pstar (famA K K' ν β) ≤ ρ * B)
    {x w uval b h c e : ℝ} (hx : |x| ≤ coldZeta Kc (famA K K' ν β))
    (hg : |b| + |h| + |c| ≤
      Cg * famA K K' ν β ^ Dg * (M₀ (famA K K' ν β) * β ^ (1 - pExp ρ)))
    (he0 : 0 ≤ e) (he : e ≤ Cg * famA K K' ν β ^ Dg * β ^ (-pExp ρ))
    (hfu0 : 0 ≤ refF K K' ν β x + uval) (hfu : refF K K' ν β x + uval ≤ Cf * β)
    (hw : |w| ≤ CMm * famA K K' ν β ^ n * β ^ (1 - pExp ρ) *
      (1 + depthBarrier (famA K K' ν β + 1 / famA K K' ν β) (coldZeta Kc (famA K K' ν β)) x)) :
    |c * (-(x * refW' K K' ν β x) - 2) +
        (e + (1 + 2 * b) * famMu K K' ν β) * (refW K K' ν β x - calW β - 2 * h) -
        e * (β * deriv (fun β' => refW K K' ν β' x) β) +
        L * (exp (refW K K' ν β x) * ((refF K K' ν β x + uval) *
          rawExp ρ B (refW K K' ν β x - calW β - 2 * h) w - refF K K' ν β x))| ≤
      CMm * famA K K' ν β ^ n * β ^ (1 - pExp ρ) / 2 *
        (1 + x ^ 2 * expSq ((famA K K' ν β + 1 / famA K K' ν β) / 2) x) ∧
    |exp (refW K K' ν β x) * ((refF K K' ν β x + uval) *
        rawExp ρ B (refW K K' ν β x - calW β - 2 * h) w - refF K K' ν β x)| ≤
      4 * (Cf + 1) * exp 8 * Pstar (famA K K' ν β) ^ (-(J + 1)) ∧
    |refW K K' ν β x - calW β - 2 * h + w| ≤ 3 * Pstar (famA K K' ν β) ∧
    |w| ≤ (1 + (refWmax K K' ν β - refW K K' ν β x)) / 4 := by
  have hν0 : 0 < ν := by linarith
  have hL : L = 1 / ν := by field_simp; linarith
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have hL2 : L ≤ 2 := by rw [hL, div_le_iff₀ hν0]; linarith
  have hρ1 : (1 : ℝ) ≤ ρ := by exact_mod_cast (by omega : 1 ≤ ρ)
  have ha := Fs.ha
  have ha0 : 0 < famA K K' ν β := by linarith
  have hβ1 := Fs.hβ
  have hβ0 : 0 < β := by linarith
  obtain ⟨-, -, -, -, hbar⟩ := cold_barrier_bounds Fs hKc7
  obtain ⟨hG40, -, hdlow, hdup, -⟩ := hbar x hx
  obtain ⟨wd, hwd, hwdb⟩ := Fs.hwd x (hx.trans Fs.hζ1.le)
  obtain ⟨hf0, hf2⟩ := Fs.hf x hx
  have hE : exp (refW K K' ν β x) ≤ 2 * Pstar (famA K K' ν β) ^ 2 *
      exp (-(refWmax K K' ν β - refW K K' ν β x)) := by
    have e1 : exp (refW K K' ν β x) = exp (refWmax K K' ν β) *
        exp (-(refWmax K K' ν β - refW K K' ν β x)) := by
      rw [← exp_add]; congr 1; ring
    rw [e1]
    exact mul_le_mul_of_nonneg_right Fs.hEmax (exp_pos _).le
  have hDpβ : β ^ (-pExp ρ) * β = β ^ (1 - pExp ρ) := by
    rw [← Real.rpow_add_one hβ0.ne']; congr 1; ring
  have hexpSq : exp (famA K K' ν β * x ^ 2 / 2) ≤
      expSq ((famA K K' ν β + 1 / famA K K' ν β) / 2) x := by
    unfold expSq
    apply exp_le_exp.mpr
    have : 0 ≤ 1 / famA K K' ν β * x ^ 2 := by positivity
    nlinarith
  have hxw : |x * refW' K K' ν β x| ≤ 2 * famA K K' ν β *
      (1 + x ^ 2 * expSq ((famA K K' ν β + 1 / famA K K' ν β) / 2) x - 1) := by
    have h1 := Fs.hw' x hx
    have h2 : 2 * famA K K' ν β * x ^ 2 * exp (famA K K' ν β * x ^ 2 / 2) ≤
        2 * famA K K' ν β * x ^ 2 * expSq ((famA K K' ν β + 1 / famA K K' ν β) / 2) x :=
      mul_le_mul_of_nonneg_left hexpSq (by positivity)
    linarith
  have h𝒥 : (1 : ℝ) ≤ 1 + x ^ 2 * expSq ((famA K K' ν β + 1 / famA K K' ν β) / 2) x := by
    have : 0 ≤ x ^ 2 * expSq ((famA K K' ν β + 1 / famA K K' ν β) / 2) x :=
      mul_nonneg (sq_nonneg x) (expSq_pos _ _).le
    linarith
  rw [hwd.deriv]
  exact cold_forcing_arith (ρ := (ρ : ℝ)) (a := famA K K' ν β) (Pb := Pstar (famA K K' ν β))
    (μ := famMu K K' ν β) (d := refWmax K K' ν β - refW K K' ν β x)
    (wmc := refWmax K K' ν β - calW β) (M0 := M₀ (famA K K' ν β)) (D1 := β ^ (1 - pExp ρ))
    (Dp := β ^ (-pExp ρ))
    (G := depthBarrier (famA K K' ν β + 1 / famA K K' ν β) (coldZeta Kc (famA K K' ν β)) x)
    hρ1 hL0 hL2 ha Fs.hPb hβ0 Fs.hPβ Fs.hPβa Fs.hmu (Real.rpow_pos_of_pos hβ0 _)
    (Real.rpow_nonneg hβ0.le _) hDpβ (Fs.hd0 x) hdlow hdup hKcJ hG40 hw (by ring) Fs.hW
    (exp_pos _).le hE hf0.le hf2 hfu0 hfu hCf h𝒥 hxw hwdb hCg hCM hM00 hM2 hg he0 he
    S1 S4 S5 S6 hB0 hKq S7a S7b hn hCMm

lemma a_le_Pstar {a : ℝ} (ha : 50000 ≤ a) : a ≤ Pstar a := by
  have h1 := Pstar_ge_pow4 (by linarith : (1 : ℝ) ≤ a)
  have h2 : (384 : ℝ) ≤ a ^ 3 := by
    have : (50000 : ℝ) ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ (by norm_num) ha 3
    norm_num at this ⊢
    linarith
  have h3 : a ^ 4 = a * a ^ 3 := by ring
  have h4 : a * 384 ≤ a * a ^ 3 := mul_le_mul_of_nonneg_left h2 (by linarith)
  linarith

set_option maxHeartbeats 32000000 in
/-- **Theorem `coldtrajv5:depth` for the constructed family.** -/
theorem coldtrajv5_depth_family (hF : ColdFamily K K') {ρ : ℕ} (hρ : 2 ≤ ρ) {ν L : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hνL : ν * L = 1) (hpL : pExp ρ < L)
    {Km Kp : ℝ} (hKm : 0 < Km) (hKmp : Km ≤ Kp) {Cg : ℝ} (hCg : 0 ≤ Cg) (Dg : ℕ)
    {M₀ : ℝ → ℝ} {aM cM CM : ℝ} (hcM : 0 < cM) (DM : ℕ)
    (hM₀ : ∀ a : ℝ, aM ≤ a → cM ≤ M₀ a ∧ M₀ a ≤ CM * a ^ DM)
    {Cf : ℝ} (hCf : 0 ≤ Cf) {Cbd : ℝ} (hCbd : 0 ≤ Cbd) (Dbd : ℕ) {Cin : ℝ} (hCin : 0 ≤ Cin)
    (Din : ℕ) {J : ℝ} (hJ : 0 < J) :
    ∃ Kc₀ : ℝ, ∀ Kc ≥ Kc₀, ∃ Cdep : ℝ, 0 ≤ Cdep ∧ ∃ Ddep : ℕ, ∀ δ > 0, ∃ β₀ : ℝ,
      ∀ (s₀ s₁ : ℝ) (β Kf h b c e : ℝ → ℝ) (u v : ℝ → ℝ → ℝ),
      ContinuousOn β (Icc s₀ s₁) → (∀ s ∈ Icc s₀ s₁, β₀ ≤ β s) →
      (∀ s ∈ Ioo s₀ s₁, HasDerivAt β (e s * β s) s) →
      (∀ s ∈ Icc s₀ s₁, Km ≤ Kf s ∧ Kf s ≤ Kp) →
      (∀ s ∈ Icc s₀ s₁, 0 ≤ e s ∧ e s ≤ Cg * famA K K' ν (β s) ^ Dg * β s ^ (-pExp ρ)) →
      (∀ s ∈ Icc s₀ s₁, |b s| + |h s| + |c s| ≤
        Cg * famA K K' ν (β s) ^ Dg * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))) →
      ContinuousOn (Function.uncurry v)
        {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁ ∧ |q.2| ≤ coldZeta Kc (famA K K' ν (β q.1))} →
      (∀ s ∈ Ioo s₀ s₁, ∀ x, |x| < coldZeta Kc (famA K K' ν (β s)) →
        DifferentiableAt ℝ (fun σ => v σ x) s ∧ DifferentiableAt ℝ (v s) x ∧
        DifferentiableAt ℝ (deriv (v s)) x ∧
        deriv (fun σ => v σ x) s =
          deriv (deriv (v s)) x - (famA K K' ν (β s) + c s) * x * deriv (v s) x +
            (e s + (1 + 2 * b s) * famMu K K' ν (β s)) * v s x +
            c s * (-(x * refW' K K' ν (β s) x) - 2) +
            (e s + (1 + 2 * b s) * famMu K K' ν (β s)) *
              (refW K K' ν (β s) x - calW (β s) - 2 * h s) -
            e s * (β s * deriv (fun β' => refW K K' ν β' x) (β s)) +
            L * (exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
              rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s)
                (v s x) - refF K K' ν (β s) x))) →
      (∀ s ∈ Icc s₀ s₁, ∀ x, |x| ≤ coldZeta Kc (famA K K' ν (β s)) →
        0 ≤ refF K K' ν (β s) x + u s x ∧ refF K K' ν (β s) x + u s x ≤ Cf * β s) →
      (∀ s ∈ Icc s₀ s₁,
        |v s (coldZeta Kc (famA K K' ν (β s)))| ≤ Cbd * famA K K' ν (β s) ^ Dbd *
          (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) ∧
        |v s (-coldZeta Kc (famA K K' ν (β s)))| ≤ Cbd * famA K K' ν (β s) ^ Dbd *
          (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))) →
      (∀ x, |x| ≤ coldZeta Kc (famA K K' ν (β s₀)) →
        |v s₀ x| ≤ Cin * famA K K' ν (β s₀) ^ Din *
          (M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ)) *
          (1 + (refWmax K K' ν (β s₀) - refW K K' ν (β s₀) x))) →
      ∀ s ∈ Icc s₀ s₁, ∀ x, |x| ≤ coldZeta Kc (famA K K' ν (β s)) →
        |v s x| ≤ Cdep * famA K K' ν (β s) ^ Ddep *
            (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) *
            (1 + (refWmax K K' ν (β s) - refW K K' ν (β s) x)) ∧
          |exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
              rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s)
                (v s x) - refF K K' ν (β s) x)| ≤ refP K K' ν (β s) ^ (-J) ∧
          |refW K K' ν (β s) x - calW (β s) - 2 * h s + v s x| ≤
            δ * chartB ρ (β s) (Kf s) := by
  have hν0 : 0 < ν := by linarith
  have hL : L = 1 / ν := by field_simp; linarith
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have hL2 : L ≤ 2 := by rw [hL, div_le_iff₀ hν0]; linarith
  obtain ⟨hp1, hp2⟩ := pExp_nat_bounds hρ
  have hρ1 : (1 : ℝ) ≤ ρ := by exact_mod_cast (by omega : 1 ≤ ρ)
  have hρ0 : 1 ≤ ρ := by omega
  have hCM : 0 ≤ CM := by
    obtain ⟨h1, h2⟩ := hM₀ (max aM 1) (le_max_left _ _)
    have hpos : 0 < (max aM 1) ^ DM := pow_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) _
    by_contra hneg
    have := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hpos
    linarith
  refine ⟨max 7 (2 * J + 8), fun Kc hKc => ?_⟩
  have hKc7 : 7 ≤ Kc := le_trans (le_max_left _ _) hKc
  have hKcJ : 2 * J + 8 ≤ Kc := le_trans (le_max_right _ _) hKc
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = Dg + DM + Dbd + Din + 1 := ⟨_, rfl⟩
  obtain ⟨CMm, hCMmdef⟩ : ∃ CMm : ℝ,
      CMm = Cbd * CM + Cin * CM * (Kc + 14) + 4 * Cg * CM + 1208 * Cg + 5 := ⟨_, rfl⟩
  have hp_a := mul_nonneg hCbd hCM
  have hp_b := mul_nonneg (mul_nonneg hCin hCM) (by linarith : (0 : ℝ) ≤ Kc + 14)
  have hp_c := mul_nonneg hCg hCM
  have hCMm1 : 1 ≤ CMm := by rw [hCMmdef]; linarith
  have hCMm0 : 0 ≤ CMm := by linarith
  have hCMmF : 2 * (2 * Cg * CM + 604 * Cg + 2) ≤ CMm := by rw [hCMmdef]; linarith
  have hCMmB : Cbd * CM ≤ CMm := by rw [hCMmdef]; linarith
  have hCMmI : Cin * CM * (Kc + 14) ≤ CMm := by rw [hCMmdef]; linarith
  have hnF : Dg + DM + 1 ≤ n := by omega
  have hnB : Dbd + DM ≤ n := by omega
  have hnI : Din + DM + 1 ≤ n := by omega
  refine ⟨40 * CMm / cM, by positivity, n, fun δ hδ => ?_⟩
  obtain ⟨Kq, hKq⟩ : ∃ Kq : ℝ, Kq = (ρ : ℝ) * (ρ - 1) *
      ((1 / 2 : ℝ) ^ ((ρ : ℝ) - 2) + (3 / 2 : ℝ) ^ ((ρ : ℝ) - 2)) := ⟨_, rfl⟩
  have hKq0 : 0 ≤ Kq := by
    rw [hKq]
    have h1 : (0 : ℝ) ≤ (ρ : ℝ) - 1 := by linarith
    have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ ((ρ : ℝ) - 2) + (3 / 2 : ℝ) ^ ((ρ : ℝ) - 2) := by positivity
    exact mul_nonneg (mul_nonneg (by linarith) h1) h2
  obtain ⟨N3, hN3⟩ : ∃ N3 : ℝ, N3 = 12 * n + 4 * pExp ρ + 24 * Kc + 12 := ⟨_, rfl⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hN30 : 0 ≤ N3 := by rw [hN3]; linarith
  have hN312 : 12 ≤ N3 := by rw [hN3]; linarith
  obtain ⟨β₀, hth⟩ := cold_thresholds hF hρ hν1 hν2.le hνL hpL hKm hKmp hKc7 (Cg := Cg)
    (CM := CM) (Cf := Cf) (CMm := CMm) (J := J) (δ := δ) (N3 := N3) (Kq := Kq) Dg DM n hCf hN30
    hKq0 hJ hδ
  refine ⟨max β₀ (exp aM), ?_⟩
  intro s₀ s₁ β Kf h b c e u v hβc hββ0 hβd hK he hg hvc hpde hfu hbd hinit
  rcases lt_or_ge s₁ s₀ with hlt | hle
  · intro s hs
    exact absurd (hs.1.trans hs.2) (not_le.mpr hlt)
  have hββ : ∀ s ∈ Icc s₀ s₁, β₀ ≤ β s := fun s hs => le_trans (le_max_left _ _) (hββ0 s hs)
  have hMa : ∀ s ∈ Icc s₀ s₁, cM ≤ M₀ (famA K K' ν (β s)) ∧
      M₀ (famA K K' ν (β s)) ≤ CM * famA K K' ν (β s) ^ DM := by
    intro s hs
    obtain ⟨Fs, -⟩ := hth (β s) (hββ s hs)
    have h1 := Real.log_le_log (exp_pos aM) (le_trans (le_max_right _ _) (hββ0 s hs))
    rw [Real.log_exp] at h1
    exact hM₀ _ (h1.trans Fs.hloga)
  -- pointwise consequences of the thresholds
  have hpt : ∀ s ∈ Icc s₀ s₁, ColdFacts K K' ν Kc (β s) ∧ 0 < β s ∧
      1 ≤ famA K K' ν (β s) ∧ 0 < Pstar (famA K K' ν (β s)) ∧
      0 < β s ^ (1 - pExp ρ) ∧
      Cg * famA K K' ν (β s) ^ Dg * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) ≤
        1 / famA K K' ν (β s) ∧
      (e s + famMu K K' ν (β s)) * Pstar (famA K K' ν (β s)) * N3 ≤ 1 / 2 := by
    intro s hs
    obtain ⟨Fs, S1, S2, S3, -, -, -, -, -⟩ := hth (β s) (hββ s hs)
    have ha := Fs.ha
    have hβ0 : 0 < β s := by linarith [Fs.hβ]
    have hPb0 : 0 < Pstar (famA K K' ν (β s)) := by linarith [Fs.hPb]
    have hD1 : 0 < β s ^ (1 - pExp ρ) := Real.rpow_pos_of_pos hβ0 _
    obtain ⟨hM1, hM2⟩ := hMa s hs
    obtain ⟨he0, he1⟩ := he s hs
    refine ⟨Fs, hβ0, by linarith, hPb0, hD1,
      gauge_small (by linarith) hD1.le hCg hM2 S1, ?_⟩
    have hDpβ : β s ^ (-pExp ρ) * β s = β s ^ (1 - pExp ρ) := by
      rw [← Real.rpow_add_one hβ0.ne']; congr 1; ring
    have h1 : e s * Pstar (famA K K' ν (β s)) ≤
        Cg * famA K K' ν (β s) ^ Dg * β s ^ (-pExp ρ) * (2 * β s * famA K K' ν (β s)) :=
      mul_le_mul he1 Fs.hPβa hPb0.le (by positivity)
    have h2 : Cg * famA K K' ν (β s) ^ Dg * β s ^ (-pExp ρ) * (2 * β s * famA K K' ν (β s)) =
        2 * Cg * famA K K' ν (β s) ^ (Dg + 1) * (β s ^ (-pExp ρ) * β s) := by ring
    rw [h2, hDpβ] at h1
    have h3 := mul_le_mul_of_nonneg_right h1 hN30
    have h4 : 2 * Cg * famA K K' ν (β s) ^ (Dg + 1) * β s ^ (1 - pExp ρ) * N3 =
        2 * N3 * Cg * famA K K' ν (β s) ^ (Dg + 1) * β s ^ (1 - pExp ρ) := by ring
    have h5 : (e s + famMu K K' ν (β s)) * Pstar (famA K K' ν (β s)) * N3 =
        e s * Pstar (famA K K' ν (β s)) * N3 +
          famMu K K' ν (β s) * Pstar (famA K K' ν (β s)) * N3 := by ring
    linarith
  -- a bound for `β` on the interval
  obtain ⟨Cβ, hCβ⟩ := isCompact_Icc.exists_bound_of_continuousOn hβc
  have hβle : ∀ s ∈ Icc s₀ s₁, β s ≤ Cβ := fun s hs =>
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hCβ s hs)
  have hIooIcc : ∀ s, s ∈ Ioo s₀ s₁ → s ∈ Icc s₀ s₁ := fun s hs => ⟨hs.1.le, hs.2.le⟩
  have hgb : ∀ s ∈ Icc s₀ s₁, |b s| ≤ 1 ∧ |h s| ≤ 1 ∧ |c s| ≤ 1 / famA K K' ν (β s) := by
    intro s hs
    obtain ⟨-, -, ha1, -, -, hg1, -⟩ := hpt s hs
    have hgs := hg s hs
    have hinv : 1 / famA K K' ν (β s) ≤ 1 := by
      rw [div_le_one (by linarith)]; exact ha1
    refine ⟨?_, ?_, ?_⟩ <;> linarith [abs_nonneg (b s), abs_nonneg (h s), abs_nonneg (c s)]
  -- continuity of the barrier data
  have haSc : ContinuousOn (fun s => famA K K' ν (β s)) (Icc s₀ s₁) := by
    intro s hs
    obtain ⟨a', hda, -, -⟩ := (hpt s hs).1.hda
    exact hda.continuousAt.comp_continuousWithinAt (hβc s hs)
  have hPSc : ContinuousOn (fun s => Pstar (famA K K' ν (β s))) (Icc s₀ s₁) := by
    intro s hs
    obtain ⟨P', hdP, -⟩ := (hpt s hs).1.hdP
    exact ContinuousAt.comp_continuousWithinAt (g := fun b => Pstar (famA K K' ν b))
      hdP.continuousAt (hβc s hs)
  have hαc : ContinuousOn (fun s => famA K K' ν (β s) + 1 / famA K K' ν (β s)) (Icc s₀ s₁) :=
    haSc.add (continuousOn_const.div haSc fun s hs => by
      have := (hpt s hs).2.2.1
      exact (by linarith : (0 : ℝ) < famA K K' ν (β s)).ne')
  have hζc : ContinuousOn (fun s => coldZeta Kc (famA K K' ν (β s))) (Icc s₀ s₁) := by
    have h1 : ContinuousOn (fun s => log (Pstar (famA K K' ν (β s)))) (Icc s₀ s₁) :=
      hPSc.log fun s hs => ((hpt s hs).2.2.2.1).ne'
    have h2 := continuousOn_const (c := (1 : ℝ)) (s := Icc s₀ s₁) |>.sub
      ((((continuousOn_const (c := Kc)).mul h1).add (continuousOn_const (c := innerC0))).div hPSc
        fun s hs => ((hpt s hs).2.2.2.1).ne')
    exact h2
  have hmc : ContinuousOn (fun s => CMm * famA K K' ν (β s) ^ n * β s ^ (1 - pExp ρ))
      (Icc s₀ s₁) :=
    (continuousOn_const.mul (haSc.pow n)).mul
      (hβc.rpow_const fun s hs => Or.inl ((hpt s hs).2.1).ne')
  -- the chart derivatives
  have hder : ∀ s ∈ Ioo s₀ s₁, ∃ α' ζ' m' : ℝ,
      HasDerivAt (fun σ => famA K K' ν (β σ) + 1 / famA K K' ν (β σ)) α' s ∧
      HasDerivAt (fun σ => coldZeta Kc (famA K K' ν (β σ))) ζ' s ∧
      HasDerivAt (fun σ => CMm * famA K K' ν (β σ) ^ n * β σ ^ (1 - pExp ρ)) m' s ∧
      |α'| ≤ 3 * e s ∧
      |ζ'| ≤ 3 * e s * (2 * Kc * famA K K' ν (β s)) / Pstar (famA K K' ν (β s)) ∧
      |m'| ≤ (3 * n + pExp ρ) * e s * (CMm * famA K K' ν (β s) ^ n * β s ^ (1 - pExp ρ)) :=
    fun s hs => cold_chart_derivs n (hpt s (hIooIcc s hs)).1 (hβd s hs)
      (he s (hIooIcc s hs)).1 hKc7 hCMm0 hp1.le
  -- the comparison
  have hcmp := depth_comparison (s₀ := s₀) (s₁ := s₁) (Ab := 3 * Cβ + 1) (Eb := 3)
    (α := fun s => famA K K' ν (β s) + 1 / famA K K' ν (β s))
    (ζ := fun s => coldZeta Kc (famA K K' ν (β s)))
    (m := fun s => CMm * famA K K' ν (β s) ^ n * β s ^ (1 - pExp ρ))
    (aeff := fun s => famA K K' ν (β s) + c s)
    (ε := fun s => e s + (1 + 2 * b s) * famMu K K' ν (β s))
    (α' := fun s => deriv (fun σ => famA K K' ν (β σ) + 1 / famA K K' ν (β σ)) s)
    (ζ' := fun s => deriv (fun σ => coldZeta Kc (famA K K' ν (β σ))) s)
    (m' := fun s => deriv (fun σ => CMm * famA K K' ν (β σ) ^ n * β σ ^ (1 - pExp ρ)) s)
    (v := v)
    (Φ := fun s x w => c s * (-(x * refW' K K' ν (β s) x) - 2) +
      (e s + (1 + 2 * b s) * famMu K K' ν (β s)) *
        (refW K K' ν (β s) x - calW (β s) - 2 * h s) -
      e s * (β s * deriv (fun β' => refW K K' ν β' x) (β s)) +
      L * (exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
        rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s) w -
        refF K K' ν (β s) x)))
    hαc hζc hmc
    (fun s hs => by
      obtain ⟨α', ζ', m', h1, -⟩ := hder s hs
      exact h1.differentiableAt.hasDerivAt)
    (fun s hs => by
      obtain ⟨α', ζ', m', -, h2, -⟩ := hder s hs
      exact h2.differentiableAt.hasDerivAt)
    (fun s hs => by
      obtain ⟨α', ζ', m', -, -, h3, -⟩ := hder s hs
      exact h3.differentiableAt.hasDerivAt)
    (fun s hs => by have := (hpt s hs).1.hζ0; linarith)
    (fun s hs => (hpt s hs).1.hζ1.le)
    (fun s hs => by
      obtain ⟨-, hβ0, ha1, -, hD1, -, -⟩ := hpt s hs
      have : 0 ≤ famA K K' ν (β s) ^ n := pow_nonneg (by linarith) n
      exact mul_nonneg (mul_nonneg hCMm0 this) hD1.le)
    (fun s hs => by
      have := (hgb s (hIooIcc s hs)).2.2
      have h2 := le_abs_self (c s)
      show famA K K' ν (β s) + c s ≤ famA K K' ν (β s) + 1 / famA K K' ν (β s)
      linarith)
    (fun s hs => by
      have hsI := hIooIcc s hs
      obtain ⟨Fs, hβ0, ha1, -, -, -, -⟩ := hpt s hsI
      obtain ⟨-, -, hc1⟩ := hgb s hsI
      have hinv : 1 / famA K K' ν (β s) ≤ 1 := by
        rw [div_le_one (by linarith)]; exact ha1
      have h1 : famA K K' ν (β s) ≤ 3 * Cβ := by
        have := Fs.halog
        have h2 := Real.log_le_sub_one_of_pos hβ0
        have h3 := hβle s hsI
        linarith
      obtain ⟨c1, c2⟩ := abs_le.mp hc1
      show |famA K K' ν (β s) + c s| ≤ 3 * Cβ + 1
      rw [abs_le]
      constructor <;> linarith)
    (fun s hs => by
      have hsI := hIooIcc s hs
      obtain ⟨Fs, hβ0, ha1, hPb0, -, -, hsc⟩ := hpt s hsI
      obtain ⟨hb1, -, -⟩ := hgb s hsI
      obtain ⟨he0, -⟩ := he s hsI
      have hμ0 := Fs.hmu
      have hP1 : 1 ≤ Pstar (famA K K' ν (β s)) := by linarith [Fs.hPb]
      have h1 : e s + famMu K K' ν (β s) ≤
          (e s + famMu K K' ν (β s)) * Pstar (famA K K' ν (β s)) * N3 := by
        have h2 : (e s + famMu K K' ν (β s)) * 1 ≤
            (e s + famMu K K' ν (β s)) * (Pstar (famA K K' ν (β s)) * N3) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
        linarith
      obtain ⟨b1, b2⟩ := abs_le.mp hb1
      have hbμ1 : b s * famMu K K' ν (β s) ≤ 1 * famMu K K' ν (β s) :=
        mul_le_mul_of_nonneg_right b2 hμ0.le
      have hbμ2 : -1 * famMu K K' ν (β s) ≤ b s * famMu K K' ν (β s) :=
        mul_le_mul_of_nonneg_right b1 hμ0.le
      show |e s + (1 + 2 * b s) * famMu K K' ν (β s)| ≤ 3
      rw [abs_le]
      constructor <;> linarith)
    (hvc.mono fun q hq => ⟨hq.1, abs_le.mpr ⟨hq.2.1, hq.2.2⟩⟩)
    (fun s hs x h1 h2 => (hpde s hs x (abs_lt.mpr ⟨h1, h2⟩)).1)
    (fun s hs x h1 h2 => (hpde s hs x (abs_lt.mpr ⟨h1, h2⟩)).2.1)
    (fun s hs x h1 h2 => (hpde s hs x (abs_lt.mpr ⟨h1, h2⟩)).2.2.1)
    (fun s hs x h1 h2 => by
      rw [(hpde s hs x (abs_lt.mpr ⟨h1, h2⟩)).2.2.2]
      ring)
    (fun s hs => ?_)
    (fun s hs x h1 h2 => ?_)
    (fun R => ?_)
    (fun x h1 h2 => ?_)
    (fun s hs => ?_)
  · -- conclusions
    intro s hs x hx
    obtain ⟨Fs, S1, S2, S3, S4, S5, S6, S8, S7⟩ := hth (β s) (hββ s hs)
    obtain ⟨hB0, S7a, S7b, S7c⟩ := S7 (Kf s) (hK s hs).1 (hK s hs).2
    obtain ⟨-, hβ0, ha1, hPb0, hD1, -, -⟩ := hpt s hs
    have hZ := hcmp s hs x (neg_le_of_abs_le hx) (le_of_abs_le hx)
    obtain ⟨-, hreact, hyv, hw4⟩ := cold_depth_forcing hρ hν1 hνL hKc7 hKcJ hCg hCM hCf
      (by linarith [(hMa s hs).1]) (hMa s hs).2 hnF hCMmF hKq Fs S1 S4 S5 S6 hB0 S7a S7b hx (hg s hs) (he s hs).1 (he s hs).2
      (hfu s hs x hx).1 (hfu s hs x hx).2 hZ
    obtain ⟨-, -, -, -, hbar⟩ := cold_barrier_bounds Fs hKc7
    obtain ⟨hG40, -, -, -, -⟩ := hbar x hx
    obtain ⟨hM1, -⟩ := hMa s hs
    have hd0 := Fs.hd0 x
    have han : 0 < famA K K' ν (β s) ^ n := pow_pos (by linarith) n
    refine ⟨?_, ?_, hyv.trans S7c⟩
    · have h1 : CMm * famA K K' ν (β s) ^ n * β s ^ (1 - pExp ρ) *
          (1 + depthBarrier (famA K K' ν (β s) + 1 / famA K K' ν (β s))
            (coldZeta Kc (famA K K' ν (β s))) x) ≤
          CMm * famA K K' ν (β s) ^ n * β s ^ (1 - pExp ρ) *
            (40 * (1 + (refWmax K K' ν (β s) - refW K K' ν (β s) x))) :=
        mul_le_mul_of_nonneg_left hG40 (by positivity)
      have h2 : β s ^ (1 - pExp ρ) ≤ M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ) / cM := by
        rw [le_div_iff₀ hcM]
        nlinarith
      have h3 : CMm * famA K K' ν (β s) ^ n * β s ^ (1 - pExp ρ) *
            (40 * (1 + (refWmax K K' ν (β s) - refW K K' ν (β s) x))) ≤
          CMm * famA K K' ν (β s) ^ n * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ) / cM) *
            (40 * (1 + (refWmax K K' ν (β s) - refW K K' ν (β s) x))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity))
          (by linarith)
      have h4 : CMm * famA K K' ν (β s) ^ n * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ) / cM) *
            (40 * (1 + (refWmax K K' ν (β s) - refW K K' ν (β s) x))) =
          40 * CMm / cM * famA K K' ν (β s) ^ n *
            (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) *
            (1 + (refWmax K K' ν (β s) - refW K K' ν (β s) x)) := by
        field_simp
      have hZ' : |v s x| ≤ CMm * famA K K' ν (β s) ^ n * β s ^ (1 - pExp ρ) *
          (1 + depthBarrier (famA K K' ν (β s) + 1 / famA K K' ν (β s))
            (coldZeta Kc (famA K K' ν (β s))) x) := hZ
      linarith
    · -- `4(C + 1)e⁸P_b^{−(J+1)} ≤ P^{−J}`
      refine hreact.trans ?_
      obtain ⟨hP1, hP2⟩ := Fs.hP
      have hP0 : 0 < refP K K' ν (β s) := by linarith
      have h1 : (2 * Pstar (famA K K' ν (β s))) ^ (-J) ≤ refP K K' ν (β s) ^ (-J) :=
        Real.rpow_le_rpow_of_nonpos hP0 hP2 (by linarith)
      have h2 : (2 * Pstar (famA K K' ν (β s))) ^ (-J) =
          (2 : ℝ) ^ (-J) * Pstar (famA K K' ν (β s)) ^ (-J) :=
        Real.mul_rpow (by norm_num) hPb0.le
      have h3 : Pstar (famA K K' ν (β s)) ^ (-(J + 1)) =
          Pstar (famA K K' ν (β s)) ^ (-J) / Pstar (famA K K' ν (β s)) := by
        rw [show -(J + 1) = -J - 1 by ring, Real.rpow_sub_one hPb0.ne']
      have h4 : (2 : ℝ) ^ (-J) = 1 / (2 : ℝ) ^ J := by
        rw [Real.rpow_neg (by norm_num), one_div]
      have h2J : (0 : ℝ) < (2 : ℝ) ^ J := Real.rpow_pos_of_pos (by norm_num) _
      have hPJ : 0 < Pstar (famA K K' ν (β s)) ^ (-J) := Real.rpow_pos_of_pos hPb0 _
      rw [h3]
      refine le_trans ?_ h1
      rw [h2, h4]
      rw [show 4 * (Cf + 1) * exp 8 * (Pstar (famA K K' ν (β s)) ^ (-J) /
          Pstar (famA K K' ν (β s))) =
          (4 * (Cf + 1) * exp 8 / Pstar (famA K K' ν (β s))) *
            Pstar (famA K K' ν (β s)) ^ (-J) by field_simp]
      refine mul_le_mul_of_nonneg_right ?_ hPJ.le
      rw [div_le_div_iff₀ hPb0 h2J]
      linarith
  · -- the time variation is small
    have hsI := hIooIcc s hs
    obtain ⟨Fs, hβ0, ha1, hPb0, hD1, -, hsc⟩ := hpt s hsI
    obtain ⟨α', ζ', m', h1, h2, h3, b1, b2, b3⟩ := hder s hs
    obtain ⟨hG0, hG0P, hφ0, hφP, -⟩ := cold_barrier_bounds Fs hKc7
    obtain ⟨hb1, -, -⟩ := hgb s hsI
    obtain ⟨he0, -⟩ := he s hsI
    have hμ0 := Fs.hmu
    rw [h1.deriv, h2.deriv, h3.deriv]
    have hε : |e s + (1 + 2 * b s) * famMu K K' ν (β s)| ≤ e s + 3 * famMu K K' ν (β s) := by
      obtain ⟨c1, c2⟩ := abs_le.mp hb1
      have hbμ1 : b s * famMu K K' ν (β s) ≤ 1 * famMu K K' ν (β s) :=
        mul_le_mul_of_nonneg_right c2 hμ0.le
      have hbμ2 : -1 * famMu K K' ν (β s) ≤ b s * famMu K K' ν (β s) :=
        mul_le_mul_of_nonneg_right c1 hμ0.le
      rw [abs_le]
      constructor <;> linarith
    have hm0 : 0 ≤ CMm * famA K K' ν (β s) ^ n * β s ^ (1 - pExp ρ) := by
      have : 0 ≤ famA K K' ν (β s) ^ n := pow_nonneg (by linarith) n
      exact mul_nonneg (mul_nonneg hCMm0 this) hD1.le
    exact cold_small_arith hm0 he0 hμ0.le ha1 (a_le_Pstar Fs.ha) (by linarith) (by linarith)
      hG0 hG0P hφ0 hφP b1 b2 b3 hε hN3 hsc
  · -- the forcing at `±Z`
    have hsI := hIooIcc s hs
    have hx : |x| ≤ coldZeta Kc (famA K K' ν (β s)) := abs_le.mpr ⟨h1.le, h2.le⟩
    obtain ⟨Fs, S1, S2, S3, S4, S5, S6, S8, S7⟩ := hth (β s) (hββ s hsI)
    obtain ⟨hB0, S7a, S7b, S7c⟩ := S7 (Kf s) (hK s hsI).1 (hK s hsI).2
    obtain ⟨-, hβ0, ha1, hPb0, hD1, -, -⟩ := hpt s hsI
    obtain ⟨-, -, -, -, hbar⟩ := cold_barrier_bounds Fs hKc7
    obtain ⟨-, -, -, -, hG0⟩ := hbar x hx
    have hZ0 : 0 ≤ depthZ (fun s => CMm * famA K K' ν (β s) ^ n * β s ^ (1 - pExp ρ))
        (fun s => famA K K' ν (β s) + 1 / famA K K' ν (β s))
        (fun s => coldZeta Kc (famA K K' ν (β s))) s x := by
      unfold depthZ
      have : 0 ≤ famA K K' ν (β s) ^ n := pow_nonneg (by linarith) n
      exact mul_nonneg (mul_nonneg (mul_nonneg hCMm0 this) hD1.le) (by linarith)
    have hZeq : depthZ (fun s => CMm * famA K K' ν (β s) ^ n * β s ^ (1 - pExp ρ))
        (fun s => famA K K' ν (β s) + 1 / famA K K' ν (β s))
        (fun s => coldZeta Kc (famA K K' ν (β s))) s x =
        CMm * famA K K' ν (β s) ^ n * β s ^ (1 - pExp ρ) *
          (1 + depthBarrier (famA K K' ν (β s) + 1 / famA K K' ν (β s))
            (coldZeta Kc (famA K K' ν (β s))) x) := rfl
    have hp := (cold_depth_forcing hρ hν1 hνL hKc7 hKcJ hCg hCM hCf
      (by linarith [(hMa s hsI).1]) (hMa s hsI).2 hnF hCMmF hKq Fs S1 S4 S5 S6 hB0 S7a S7b hx (hg s hsI) (he s hsI).1 (he s hsI).2
      (hfu s hsI x hx).1 (hfu s hsI x hx).2
      (w := depthZ (fun s => CMm * famA K K' ν (β s) ^ n * β s ^ (1 - pExp ρ))
        (fun s => famA K K' ν (β s) + 1 / famA K K' ν (β s))
        (fun s => coldZeta Kc (famA K K' ν (β s))) s x)
      (by rw [abs_of_nonneg hZ0, hZeq])).1
    have hm := (cold_depth_forcing hρ hν1 hνL hKc7 hKcJ hCg hCM hCf
      (by linarith [(hMa s hsI).1]) (hMa s hsI).2 hnF hCMmF hKq Fs S1 S4 S5 S6 hB0 S7a S7b hx (hg s hsI) (he s hsI).1 (he s hsI).2
      (hfu s hsI x hx).1 (hfu s hsI x hx).2
      (w := -depthZ (fun s => CMm * famA K K' ν (β s) ^ n * β s ^ (1 - pExp ρ))
        (fun s => famA K K' ν (β s) + 1 / famA K K' ν (β s))
        (fun s => coldZeta Kc (famA K K' ν (β s))) s x)
      (by rw [abs_neg, abs_of_nonneg hZ0, hZeq])).1
    exact ⟨(le_abs_self _).trans hp, (neg_le_abs _).trans hm⟩
  · -- the forcing is locally Lipschitz in `v`
    obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ((ρ : ℝ) * Kp) ^ pExp ρ := ⟨_, rfl⟩
    have hKp : 0 < Kp := lt_of_lt_of_le hKm hKmp
    have hQ0 : 0 < Q := by rw [hQ]; positivity
    obtain ⟨LipR, hLipR0, hLipR⟩ := rawExp_lipschitz (ρ := ρ) hρ0 (B₁ := 1 / Q) (by positivity)
      (Cβ ^ pExp ρ / ((ρ : ℝ) * Km) ^ pExp ρ) (17 + 6 * Cβ ^ 2) R
    refine ⟨2 * (2 * (6 * Cβ ^ 2) ^ 2) * (Cf * Cβ) * LipR, ?_⟩
    intro s hs x h1 h2 w₁ w₂ hw₁ hw₂
    have hsI := hIooIcc s hs
    have hx : |x| ≤ coldZeta Kc (famA K K' ν (β s)) := abs_le.mpr ⟨h1.le, h2.le⟩
    obtain ⟨Fs, hβ0, ha1, hPb0, hD1, -, -⟩ := hpt s hsI
    obtain ⟨-, hh1, -⟩ := hgb s hsI
    have hβC := hβle s hsI
    have hβ1 := Fs.hβ
    have hCβ1 : 1 ≤ Cβ := by linarith
    -- bounds on the interval
    have hPbC : Pstar (famA K K' ν (β s)) ≤ 6 * Cβ ^ 2 := by
      have h3 := Fs.hPβa
      have h4 := Fs.halog
      have h5 := Real.log_le_sub_one_of_pos hβ0
      have h6 : famA K K' ν (β s) ≤ 3 * β s := by linarith
      have h7 : 2 * β s * famA K K' ν (β s) ≤ 2 * β s * (3 * β s) :=
        mul_le_mul_of_nonneg_left h6 (by linarith)
      have h8 : β s ^ 2 ≤ Cβ ^ 2 := pow_le_pow_left₀ hβ0.le hβC 2
      nlinarith
    obtain ⟨hBlo, hBhi⟩ := chartB_bounds hρ hβ0 hKm (hK s hsI).1 (hK s hsI).2
    rw [← hQ] at hBlo
    have hβp1 : 1 ≤ β s ^ pExp ρ := Real.one_le_rpow hβ1.le (by linarith)
    have hB1 : 1 / Q ≤ chartB ρ (β s) (Kf s) :=
      (div_le_div_of_nonneg_right hβp1 hQ0.le).trans hBlo
    have hB2 : chartB ρ (β s) (Kf s) ≤ Cβ ^ pExp ρ / ((ρ : ℝ) * Km) ^ pExp ρ :=
      hBhi.trans (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow hβ0.le hβC (by linarith)) (by positivity))
    obtain ⟨-, -, -, -, hbar⟩ := cold_barrier_bounds Fs hKc7
    obtain ⟨-, -, -, hdup, -⟩ := hbar x hx
    have hd0 := Fs.hd0 x
    have hyh : |refW K K' ν (β s) x - calW (β s) - 2 * h s| ≤ 17 + 6 * Cβ ^ 2 := by
      obtain ⟨w1, w2⟩ := abs_le.mp Fs.hW
      obtain ⟨g1, g2⟩ := abs_le.mp hh1
      rw [abs_le]
      constructor <;> linarith
    have hL' := hLipR (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s)
      w₁ w₂ hB1 hB2 hyh hw₁ hw₂
    have hE : exp (refW K K' ν (β s) x) ≤ 2 * (6 * Cβ ^ 2) ^ 2 := by
      have h3 : exp (refW K K' ν (β s) x) ≤ exp (refWmax K K' ν (β s)) :=
        exp_le_exp.mpr (by linarith)
      have h4 := Fs.hEmax
      have h5 : Pstar (famA K K' ν (β s)) ^ 2 ≤ (6 * Cβ ^ 2) ^ 2 :=
        pow_le_pow_left₀ hPb0.le hPbC 2
      linarith
    obtain ⟨hfu0, hfu1⟩ := hfu s hsI x hx
    have hfuC : refF K K' ν (β s) x + u s x ≤ Cf * Cβ :=
      hfu1.trans (mul_le_mul_of_nonneg_left hβC hCf)
    have e1 : (c s * (-(x * refW' K K' ν (β s) x) - 2) +
        (e s + (1 + 2 * b s) * famMu K K' ν (β s)) *
          (refW K K' ν (β s) x - calW (β s) - 2 * h s) -
        e s * (β s * deriv (fun β' => refW K K' ν β' x) (β s)) +
        L * (exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
          rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s) w₁ -
          refF K K' ν (β s) x))) -
        (c s * (-(x * refW' K K' ν (β s) x) - 2) +
        (e s + (1 + 2 * b s) * famMu K K' ν (β s)) *
          (refW K K' ν (β s) x - calW (β s) - 2 * h s) -
        e s * (β s * deriv (fun β' => refW K K' ν β' x) (β s)) +
        L * (exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
          rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s) w₂ -
          refF K K' ν (β s) x))) =
        L * (exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
          (rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s) w₁ -
            rawExp ρ (chartB ρ (β s) (Kf s))
              (refW K K' ν (β s) x - calW (β s) - 2 * h s) w₂))) := by ring
    rw [e1, abs_mul, abs_mul, abs_mul, abs_of_nonneg hL0, abs_of_pos (exp_pos _),
      abs_of_nonneg hfu0]
    have hCfCβ : 0 ≤ Cf * Cβ := by positivity
    have hw12 := abs_nonneg (w₁ - w₂)
    calc L * (exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
          |rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s) w₁ -
            rawExp ρ (chartB ρ (β s) (Kf s))
              (refW K K' ν (β s) x - calW (β s) - 2 * h s) w₂|))
        ≤ 2 * (2 * (6 * Cβ ^ 2) ^ 2 * (Cf * Cβ * (LipR * |w₁ - w₂|))) :=
          mul_le_mul hL2 (mul_le_mul hE (mul_le_mul hfuC hL' (abs_nonneg _) hCfCβ)
            (mul_nonneg hfu0 (abs_nonneg _)) (by positivity))
            (mul_nonneg (exp_pos _).le (mul_nonneg hfu0 (abs_nonneg _))) (by norm_num)
      _ = 2 * (2 * (6 * Cβ ^ 2) ^ 2) * (Cf * Cβ) * LipR * |w₁ - w₂| := by ring
  · -- the initial comparison
    have hs0 : s₀ ∈ Icc s₀ s₁ := ⟨le_rfl, hle⟩
    have hx : |x| ≤ coldZeta Kc (famA K K' ν (β s₀)) := abs_le.mpr ⟨h1, h2⟩
    obtain ⟨Fs, hβ0, ha1, hPb0, hD1, -, -⟩ := hpt s₀ hs0
    obtain ⟨-, -, -, -, hbar⟩ := cold_barrier_bounds Fs hKc7
    obtain ⟨-, hdG, -, -, hG0⟩ := hbar x hx
    obtain ⟨hM1, hM2⟩ := hMa s₀ hs0
    have hi := hinit x hx
    have hd0 := Fs.hd0 x
    have ha0 : 0 < famA K K' ν (β s₀) := by linarith
    have hk : famA K K' ν (β s₀) ^ (Din + DM + 1) ≤ famA K K' ν (β s₀) ^ n :=
      pow_le_pow_right₀ ha1 hnI
    show |v s₀ x| ≤ CMm * famA K K' ν (β s₀) ^ n * β s₀ ^ (1 - pExp ρ) *
      (1 + depthBarrier (famA K K' ν (β s₀) + 1 / famA K K' ν (β s₀))
        (coldZeta Kc (famA K K' ν (β s₀))) x)
    have t1 : Cin * famA K K' ν (β s₀) ^ Din *
        (M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ)) *
        (1 + (refWmax K K' ν (β s₀) - refW K K' ν (β s₀) x)) ≤
        Cin * famA K K' ν (β s₀) ^ Din *
        (CM * famA K K' ν (β s₀) ^ DM * β s₀ ^ (1 - pExp ρ)) *
        ((Kc + 14) * famA K K' ν (β s₀) *
          (1 + depthBarrier (famA K K' ν (β s₀) + 1 / famA K K' ν (β s₀))
            (coldZeta Kc (famA K K' ν (β s₀))) x)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM2 hD1.le)
        (by positivity)) hdG (by linarith) (by positivity)
    have t2 : Cin * famA K K' ν (β s₀) ^ Din *
        (CM * famA K K' ν (β s₀) ^ DM * β s₀ ^ (1 - pExp ρ)) *
        ((Kc + 14) * famA K K' ν (β s₀) *
          (1 + depthBarrier (famA K K' ν (β s₀) + 1 / famA K K' ν (β s₀))
            (coldZeta Kc (famA K K' ν (β s₀))) x)) =
        Cin * CM * (Kc + 14) * famA K K' ν (β s₀) ^ (Din + DM + 1) * (β s₀ ^ (1 - pExp ρ) *
          (1 + depthBarrier (famA K K' ν (β s₀) + 1 / famA K K' ν (β s₀))
            (coldZeta Kc (famA K K' ν (β s₀))) x)) := by ring
    have hX : 0 ≤ β s₀ ^ (1 - pExp ρ) *
        (1 + depthBarrier (famA K K' ν (β s₀) + 1 / famA K K' ν (β s₀))
          (coldZeta Kc (famA K K' ν (β s₀))) x) := mul_nonneg hD1.le (by linarith)
    have t3 : Cin * CM * (Kc + 14) * famA K K' ν (β s₀) ^ (Din + DM + 1) ≤
        CMm * famA K K' ν (β s₀) ^ n :=
      mul_le_mul hCMmI hk (by positivity) hCMm0
    have t4 := mul_le_mul_of_nonneg_right t3 hX
    have t5 : CMm * famA K K' ν (β s₀) ^ n * (β s₀ ^ (1 - pExp ρ) *
        (1 + depthBarrier (famA K K' ν (β s₀) + 1 / famA K K' ν (β s₀))
          (coldZeta Kc (famA K K' ν (β s₀))) x)) =
        CMm * famA K K' ν (β s₀) ^ n * β s₀ ^ (1 - pExp ρ) *
        (1 + depthBarrier (famA K K' ν (β s₀) + 1 / famA K K' ν (β s₀))
          (coldZeta Kc (famA K K' ν (β s₀))) x) := by ring
    linarith
  · -- the boundary comparison
    obtain ⟨Fs, hβ0, ha1, hPb0, hD1, -, -⟩ := hpt s hs
    obtain ⟨hM1, hM2⟩ := hMa s hs
    obtain ⟨hb1, hb2⟩ := hbd s hs
    have hk : famA K K' ν (β s) ^ (Dbd + DM) ≤ famA K K' ν (β s) ^ n :=
      pow_le_pow_right₀ ha1 hnB
    have ha0 : 0 < famA K K' ν (β s) := by linarith
    have t1 : Cbd * famA K K' ν (β s) ^ Dbd * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) ≤
        CMm * famA K K' ν (β s) ^ n * β s ^ (1 - pExp ρ) := by
      have a1 : Cbd * famA K K' ν (β s) ^ Dbd * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) ≤
          Cbd * famA K K' ν (β s) ^ Dbd * (CM * famA K K' ν (β s) ^ DM * β s ^ (1 - pExp ρ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM2 hD1.le) (by positivity)
      have a2 : Cbd * famA K K' ν (β s) ^ Dbd * (CM * famA K K' ν (β s) ^ DM *
          β s ^ (1 - pExp ρ)) = Cbd * CM * famA K K' ν (β s) ^ (Dbd + DM) * β s ^ (1 - pExp ρ) := by
        ring
      have a3 : Cbd * CM * famA K K' ν (β s) ^ (Dbd + DM) ≤ CMm * famA K K' ν (β s) ^ n :=
        mul_le_mul hCMmB hk (by positivity) hCMm0
      have a4 := mul_le_mul_of_nonneg_right a3 hD1.le
      linarith
    exact ⟨hb1.trans t1, hb2.trans t1⟩

/-- The derivatives of an even function at the reflected point. -/
lemma even_fun_derivs {g : ℝ → ℝ} (hg : ∀ z, g (-z) = g z) {y : ℝ}
    (h1 : DifferentiableAt ℝ g y) (h2 : DifferentiableAt ℝ (deriv g) y) :
    DifferentiableAt ℝ g (-y) ∧ DifferentiableAt ℝ (deriv g) (-y) ∧
      deriv g (-y) = -deriv g y ∧ deriv (deriv g) (-y) = deriv (deriv g) y := by
  have e2 : (fun x => g (-x)) = g := funext hg
  have hd : ∀ z, deriv g (-z) = -deriv g z := by
    intro z
    have := deriv_comp_neg g (-z)
    rw [e2, neg_neg] at this
    exact this
  have hk : (fun x => -deriv g (-x)) = deriv g := funext fun x => by rw [hd x, neg_neg]
  have h1' : DifferentiableAt ℝ (fun x => g (-x)) (-y) := by
    have h3 : DifferentiableAt ℝ g (-(-y)) := by rwa [neg_neg]
    exact h3.comp (-y) differentiableAt_id.neg
  rw [e2] at h1'
  have h2' : DifferentiableAt ℝ (fun x => -deriv g (-x)) (-y) := by
    have h3 : DifferentiableAt ℝ (deriv g) (-(-y)) := by rwa [neg_neg]
    exact (h3.comp (-y) differentiableAt_id.neg).neg
  rw [hk] at h2'
  refine ⟨h1', h2', hd y, ?_⟩
  have e3 : deriv (deriv g) (-y) = deriv (fun x => -deriv g (-x)) (-y) := by rw [hk]
  have e4 : deriv (fun x => -deriv g (-x)) (-y) = -deriv (fun x => deriv g (-x)) (-y) :=
    deriv.fun_neg
  rw [e3, e4, deriv_comp_neg (deriv g) (-y), neg_neg, neg_neg]

/-- Every real polynomial with positive leading coefficient ("a fixed positive polynomial for
large `a`") satisfies the amplitude hypothesis of `coldtrajv5_depth_family`. -/
lemma polynomial_envelope (P : Polynomial ℝ) (hP : 0 < P.leadingCoeff) :
    ∃ aM cM CM : ℝ, 0 < cM ∧ ∀ a : ℝ, aM ≤ a →
      cM ≤ P.eval a ∧ P.eval a ≤ CM * a ^ P.natDegree := by
  have h := (Polynomial.isEquivalent_atTop_lead P).isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨a₁, ha₁⟩ := Filter.eventually_atTop.mp h
  refine ⟨max a₁ 1, P.leadingCoeff / 2, 3 / 2 * P.leadingCoeff, by positivity, fun a ha => ?_⟩
  have ha1 : 1 ≤ a := le_trans (le_max_right _ _) ha
  have hb := ha₁ a (le_trans (le_max_left _ _) ha)
  have hpow : (1 : ℝ) ≤ a ^ P.natDegree := one_le_pow₀ ha1
  have hlc : 0 < P.leadingCoeff * a ^ P.natDegree := by positivity
  simp only [Pi.sub_apply, Real.norm_eq_abs] at hb
  rw [abs_of_pos hlc] at hb
  obtain ⟨hb1, hb2⟩ := abs_le.mp hb
  constructor
  · nlinarith
  · nlinarith

set_option maxHeartbeats 8000000 in
/-- **Theorem `coldtrajv5:depth` for the constructed family, as stated**: even fields, with the
equation, the fuel cap and the envelopes on `0 ≤ x ≤ ζ(s)`. -/
theorem coldtrajv5_depth_family_even (hF : ColdFamily K K') {ρ : ℕ} (hρ : 2 ≤ ρ) {ν L : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hνL : ν * L = 1) (hpL : pExp ρ < L)
    {Km Kp : ℝ} (hKm : 0 < Km) (hKmp : Km ≤ Kp) {Cg : ℝ} (hCg : 0 ≤ Cg) (Dg : ℕ)
    {M₀ : ℝ → ℝ} {aM cM CM : ℝ} (hcM : 0 < cM) (DM : ℕ)
    (hM₀ : ∀ a : ℝ, aM ≤ a → cM ≤ M₀ a ∧ M₀ a ≤ CM * a ^ DM)
    {Cf : ℝ} (hCf : 0 ≤ Cf) {Cbd : ℝ} (hCbd : 0 ≤ Cbd) (Dbd : ℕ) {Cin : ℝ} (hCin : 0 ≤ Cin)
    (Din : ℕ) {J : ℝ} (hJ : 0 < J) :
    ∃ Kc₀ : ℝ, ∀ Kc ≥ Kc₀, ∃ Cdep : ℝ, 0 ≤ Cdep ∧ ∃ Ddep : ℕ, ∀ δ > 0, ∃ β₀ : ℝ,
      ∀ (s₀ s₁ : ℝ) (β Kf h b c e : ℝ → ℝ) (u v : ℝ → ℝ → ℝ),
      ContinuousOn β (Icc s₀ s₁) → (∀ s ∈ Icc s₀ s₁, β₀ ≤ β s) →
      (∀ s ∈ Ioo s₀ s₁, HasDerivAt β (e s * β s) s) →
      (∀ s ∈ Icc s₀ s₁, Km ≤ Kf s ∧ Kf s ≤ Kp) →
      (∀ s ∈ Icc s₀ s₁, 0 ≤ e s ∧ e s ≤ Cg * famA K K' ν (β s) ^ Dg * β s ^ (-pExp ρ)) →
      (∀ s ∈ Icc s₀ s₁, |b s| + |h s| + |c s| ≤
        Cg * famA K K' ν (β s) ^ Dg * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))) →
      (∀ s x, v s (-x) = v s x) → (∀ s x, u s (-x) = u s x) →
      ContinuousOn (Function.uncurry v)
        {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁ ∧ 0 ≤ q.2 ∧ q.2 ≤ coldZeta Kc (famA K K' ν (β q.1))} →
      (∀ s ∈ Ioo s₀ s₁, ∀ x, 0 ≤ x → x < coldZeta Kc (famA K K' ν (β s)) →
        DifferentiableAt ℝ (fun σ => v σ x) s ∧ DifferentiableAt ℝ (v s) x ∧
        DifferentiableAt ℝ (deriv (v s)) x ∧
        deriv (fun σ => v σ x) s =
          deriv (deriv (v s)) x - (famA K K' ν (β s) + c s) * x * deriv (v s) x +
            (e s + (1 + 2 * b s) * famMu K K' ν (β s)) * v s x +
            c s * (-(x * refW' K K' ν (β s) x) - 2) +
            (e s + (1 + 2 * b s) * famMu K K' ν (β s)) *
              (refW K K' ν (β s) x - calW (β s) - 2 * h s) -
            e s * (β s * deriv (fun β' => refW K K' ν β' x) (β s)) +
            L * (exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
              rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s)
                (v s x) - refF K K' ν (β s) x))) →
      (∀ s ∈ Icc s₀ s₁, ∀ x, 0 ≤ x → x ≤ coldZeta Kc (famA K K' ν (β s)) →
        0 ≤ refF K K' ν (β s) x + u s x ∧ refF K K' ν (β s) x + u s x ≤ Cf * β s) →
      (∀ s ∈ Icc s₀ s₁,
        |v s (coldZeta Kc (famA K K' ν (β s)))| ≤ Cbd * famA K K' ν (β s) ^ Dbd *
          (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))) →
      (∀ x, 0 ≤ x → x ≤ coldZeta Kc (famA K K' ν (β s₀)) →
        |v s₀ x| ≤ Cin * famA K K' ν (β s₀) ^ Din *
          (M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ)) *
          (1 + (refWmax K K' ν (β s₀) - refW K K' ν (β s₀) x))) →
      ∀ s ∈ Icc s₀ s₁, ∀ x, 0 ≤ x → x ≤ coldZeta Kc (famA K K' ν (β s)) →
        |v s x| ≤ Cdep * famA K K' ν (β s) ^ Ddep *
            (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) *
            (1 + (refWmax K K' ν (β s) - refW K K' ν (β s) x)) ∧
          |exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
              rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s)
                (v s x) - refF K K' ν (β s) x)| ≤ refP K K' ν (β s) ^ (-J) ∧
          |refW K K' ν (β s) x - calW (β s) - 2 * h s + v s x| ≤
            δ * chartB ρ (β s) (Kf s) := by
  obtain ⟨Kc₀, hmain⟩ := coldtrajv5_depth_family hF hρ hν1 hν2 hνL hpL hKm hKmp hCg Dg hcM DM
    hM₀ hCf hCbd Dbd hCin Din hJ
  refine ⟨Kc₀, fun Kc hKc => ?_⟩
  obtain ⟨Cdep, hC0, Ddep, hδ⟩ := hmain Kc hKc
  refine ⟨Cdep, hC0, Ddep, fun δ hδ0 => ?_⟩
  obtain ⟨β₀, hall⟩ := hδ δ hδ0
  refine ⟨β₀, ?_⟩
  intro s₀ s₁ β Kf h b c e u v hβc hββ hβd hK he hg hve hue hvc hpde hfu hbd hinit s hs x hx0 hx
  have hveabs : ∀ s x, v s |x| = v s x := by
    intro s x
    rcases abs_cases x with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [h1]
    · rw [h1, hve]
  have hueabs : ∀ s x, u s |x| = u s x := by
    intro s x
    rcases abs_cases x with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [h1]
    · rw [h1, hue]
  have hWabs : ∀ β₁ x, refW K K' ν β₁ |x| = refW K K' ν β₁ x := fun β₁ x => by
    rw [refW_eq_abs, refW_eq_abs, abs_abs]
  have hFabs : ∀ β₁ x, refF K K' ν β₁ |x| = refF K K' ν β₁ x := fun β₁ x => by
    rw [refF_eq_abs, refF_eq_abs, abs_abs]
  have hWneg : ∀ β₁ x, refW K K' ν β₁ (-x) = refW K K' ν β₁ x := fun β₁ x => by
    rw [refW_eq_abs, refW_eq_abs, abs_neg]
  have hFneg : ∀ β₁ x, refF K K' ν β₁ (-x) = refF K K' ν β₁ x := fun β₁ x => by
    rw [refF_eq_abs, refF_eq_abs, abs_neg]
  have key := hall s₀ s₁ β Kf h b c e u v hβc hββ hβd hK he hg ?_ ?_ ?_ ?_ ?_ s hs x
    (by rw [abs_of_nonneg hx0]; exact hx)
  · exact key
  · -- continuity on the symmetric region
    have hmap : ContinuousOn (fun q : ℝ × ℝ => ((q.1, |q.2|) : ℝ × ℝ))
        {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁ ∧ |q.2| ≤ coldZeta Kc (famA K K' ν (β q.1))} :=
      (continuous_fst.prodMk (continuous_abs.comp continuous_snd)).continuousOn
    have h1 := hvc.comp hmap (fun q hq => ⟨hq.1, abs_nonneg _, hq.2⟩)
    refine h1.congr fun q _ => ?_
    exact (hveabs q.1 q.2).symm
  · -- the equation on the symmetric interval
    intro s hs x hxa
    obtain ⟨hxa1, hxa2⟩ := abs_lt.mp hxa
    rcases le_or_gt 0 x with h0 | h0
    · exact hpde s hs x h0 hxa2
    · obtain ⟨d1, d2, d3, heq⟩ := hpde s hs (-x) (by linarith) (by linarith)
      obtain ⟨g1, g2, g3, g4⟩ := even_fun_derivs (hve s) d2 d3
      rw [neg_neg] at g1 g2 g3 g4
      have et : (fun σ => v σ x) = fun σ => v σ (-x) := funext fun σ => (hve σ x).symm
      have e3 : (fun β' => refW K K' ν β' (-x)) = fun β' => refW K K' ν β' x :=
        funext fun β' => hWneg β' x
      have e4 : -x * refW' K K' ν (β s) (-x) = x * refW' K K' ν (β s) x := by
        show -x * oddExt (asmW' K K' (β s) ν (mZero K K' (β s) ν)) (-x) =
          x * oddExt (asmW' K K' (β s) ν (mZero K K' (β s) ν)) x
        rw [mul_oddExt, mul_oddExt, abs_neg]
      refine ⟨by rw [et]; exact d1, g1, g2, ?_⟩
      rw [et, g4, g3, heq, hWneg, hFneg, e3, e4, hve s x, hue s x]
      ring
  · -- the fuel cap
    intro s hs x hxa
    have := hfu s hs |x| (abs_nonneg x) hxa
    rwa [hFabs, hueabs] at this
  · -- the boundary values
    intro s hs
    exact ⟨hbd s hs, by rw [hve]; exact hbd s hs⟩
  · -- the initial values
    intro x hxa
    have := hinit |x| (abs_nonneg x) hxa
    rwa [hveabs, hWabs] at this

end ThermoBlowup
