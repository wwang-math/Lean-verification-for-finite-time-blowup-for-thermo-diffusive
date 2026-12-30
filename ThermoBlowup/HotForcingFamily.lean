/-
Copyright (c) 2026. All rights reserved.

# Lemma `hottempv5:forcing` for the constructed family

For the constructed profile at parameter `β`, past the hot cut of Lemma `hotfuelv5:profile`:

* the anchor scale `|2 log P_b − 𝒲(β) − 2 log 2| ≤ 1` (`P_b = P_*(a)`, `𝒲 = 2 log β + 2 log log β`),
  from `|P_b − βa| ≤ 4β` and `|a − 2 log β| ≤ log log β + 7` (`anchor_scale`);
* the hot shape `(hottempv5:hotshape)`: `|y_h + 2 log x| ≤ C₀`, `|ẇ₀| ≤ C₀`, with
  `y_h = w₀ − 𝒲 − 2h` for every phase `|h| ≤ 1`;
* the tail shape `(hottempv5:tailshape)`: `0 ≤ r = LEf ≤ P_b^{−A_*}x^{−7/4}` and
  `|F_{a,v}| ≤ C₀/(ax²) + P_b^{−A_*}x^{−7/4}`;
* the two-sided forcing bounds `(hottempv5:gupper)`, `(hottempv5:glower)` for
  `g = −r − eẇ₀ + εy_h + cF_{a,v}` with the fixed `C₁ = 2C₀`, for every `0 ≤ e ≤ ε` and every `c`,
  and `ε(C₁ − 2 log x) ≤ −ε` for `x ≥ e^{(C₁+1)/2}`.
-/
import ThermoBlowup.HotFuelFamily
import ThermoBlowup.HotForcing
import ThermoBlowup.Chart

open Real Set Filter Topology

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- **The anchor scale**: `|2 log P_b − 𝒲(β) − 2 log 2| ≤ 1` at the matching zero. -/
lemma anchor_scale {β ν : ℝ} {y : V5} (F : AsmFacts K K' β ν y) :
    |2 * log (Pstar y.2.2.2.1) - calW β - 2 * log 2| ≤ 1 := by
  have hβ := F.hβ
  have hL := F.hlog
  set L := log β with hLdef
  set a := y.2.2.2.1 with hadef
  have ha := F.ha
  have hP := F.hPβ
  have haβ := F.haβ
  rw [← hLdef] at haβ
  have hL0 : 0 < L := by linarith
  -- `log L ≤ L/16 + 2`
  have hlogL : log L ≤ L / 16 + 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < L / 16)
    rw [Real.log_div hL0.ne' (by norm_num)] at h1
    have h2 : log (16 : ℝ) ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16 / 8)
      rw [Real.log_div (by norm_num) (by norm_num)] at this
      have h3 : log (8 : ℝ) = 3 * log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
      have h4 : log (16 : ℝ) = 4 * log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
      have h5 := Real.log_two_lt_d9
      linarith
    linarith
  have hlogL0 : 0 ≤ log L := Real.log_nonneg (by linarith)
  set t := (log L + 11) / (2 * L) with htdef
  have ht0 : 0 ≤ t := by positivity
  have ht : t ≤ 1 / 4 := by
    rw [htdef, div_le_iff₀ (by positivity)]; linarith
  -- `2L(1 − t) ≤ a − 4` and `a + 4 ≤ 2L(1 + t)`
  have e1 : 2 * L * (1 - t) = 2 * L - (log L + 11) := by rw [htdef]; field_simp
  have e2 : 2 * L * (1 + t) = 2 * L + (log L + 11) := by rw [htdef]; field_simp
  have hlow : 2 * L * (1 - t) ≤ a - 4 := by rw [e1]; linarith [(abs_le.mp haβ).1]
  have hup : a + 4 ≤ 2 * L * (1 + t) := by rw [e2]; linarith [(abs_le.mp haβ).2]
  have hPlow : β * (a - 4) ≤ Pstar a := by linarith [(abs_le.mp hP).1]
  have hPup : Pstar a ≤ β * (a + 4) := by linarith [(abs_le.mp hP).2]
  have h1t : 0 < 1 - t := by linarith
  have hpos1 : 0 < 2 * L * (1 - t) := by positivity
  have hPpos : 0 < Pstar a := lt_of_lt_of_le (by positivity) (le_trans
    (mul_le_mul_of_nonneg_left hlow hβ.le) hPlow)
  -- upper bound for `log P_b`
  have hu : log (Pstar a) ≤ log β + log 2 + log L + t := by
    have h1 : log (Pstar a) ≤ log (β * (2 * L * (1 + t))) :=
      Real.log_le_log hPpos (hPup.trans (mul_le_mul_of_nonneg_left hup hβ.le))
    rw [Real.log_mul hβ.ne' (by positivity), Real.log_mul (by positivity) (by linarith),
      Real.log_mul (by norm_num) hL0.ne'] at h1
    have h2 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + t)
    linarith
  have hl : log β + log 2 + log L - 2 * t ≤ log (Pstar a) := by
    have h1 : log (β * (2 * L * (1 - t))) ≤ log (Pstar a) :=
      Real.log_le_log (by positivity) ((mul_le_mul_of_nonneg_left hlow hβ.le).trans hPlow)
    rw [Real.log_mul hβ.ne' (by positivity), Real.log_mul (by positivity) h1t.ne',
      Real.log_mul (by norm_num) hL0.ne'] at h1
    have h2 := Real.one_sub_inv_le_log_of_pos h1t
    have h3 : 1 - (1 - t)⁻¹ ≥ -(2 * t) := by
      rw [ge_iff_le, neg_le_sub_iff_le_add, inv_eq_one_div, div_le_iff₀ h1t]
      nlinarith
    linarith
  rw [calW, ← hLdef, abs_le]
  constructor <;> linarith

/-- The forcing bounds with the explicit `C₁ = 2C₀` (`hot_forcing_sign`, uniform version). -/
lemma hot_forcing_explicit {C₀ ε e c a P A x yh wd r Fav : ℝ} (hx0 : 0 < x) (ha : 0 < a)
    (he0 : 0 ≤ e) (heε : e ≤ ε) (hC₀ : 0 ≤ C₀) (hyh : |yh + 2 * log x| ≤ C₀) (hw : |wd| ≤ C₀)
    (hr0 : 0 ≤ r) (hr1 : r ≤ P ^ (-A) * x ^ (-(7 / 4 : ℝ)))
    (hF : |Fav| ≤ C₀ / (a * x ^ 2) + P ^ (-A) * x ^ (-(7 / 4 : ℝ))) :
    -r - e * wd + ε * yh + c * Fav ≤
        ε * (2 * C₀ - 2 * log x) + |c| * (2 * C₀ / (a * x ^ 2) + P ^ (-A) * x ^ (-(7 / 4 : ℝ))) ∧
      -(P ^ (-A) * x ^ (-(7 / 4 : ℝ))) - ε * (2 * C₀ + 2 * log x) -
          |c| * (2 * C₀ / (a * x ^ 2) + P ^ (-A) * x ^ (-(7 / 4 : ℝ))) ≤
        -r - e * wd + ε * yh + c * Fav := by
  have hε : 0 ≤ ε := he0.trans heε
  have hy := abs_le.mp hyh
  set Q := P ^ (-A) * x ^ (-(7 / 4 : ℝ)) with hQ
  have hax : 0 < a * x ^ 2 := by positivity
  have hC : C₀ / (a * x ^ 2) ≤ 2 * C₀ / (a * x ^ 2) :=
    div_le_div_of_nonneg_right (by linarith) hax.le
  have hew : |e * wd| ≤ ε * C₀ := by
    rw [abs_mul, abs_of_nonneg he0]
    exact mul_le_mul heε hw (abs_nonneg _) hε
  have hew' := abs_le.mp hew
  have hcF : |c * Fav| ≤ |c| * (2 * C₀ / (a * x ^ 2) + Q) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hF.trans (by linarith)) (abs_nonneg _)
  have hcF' := abs_le.mp hcF
  have hyu : ε * yh ≤ ε * (C₀ - 2 * log x) := mul_le_mul_of_nonneg_left (by linarith) hε
  have hyl : ε * (-C₀ - 2 * log x) ≤ ε * yh := mul_le_mul_of_nonneg_left (by linarith) hε
  have hεC : 0 ≤ ε * C₀ := mul_nonneg hε hC₀
  constructor
  · have e1 : ε * (2 * C₀ - 2 * log x) = ε * (C₀ - 2 * log x) + ε * C₀ := by ring
    rw [e1]; linarith
  · have e1 : ε * (2 * C₀ + 2 * log x) = -(ε * (-C₀ - 2 * log x)) + ε * C₀ := by ring
    rw [e1]; linarith

/-- **Lemma `hottempv5:forcing` for the constructed family.** For every `A_* ≥ 1` there are a
threshold and fixed constants `C₀`, `C₁ = 2C₀` such that, for every large `β`, every
`ν ∈ [1/2, 1]`, every phase `|h| ≤ 1`, every `0 ≤ e ≤ ε` and every `c`, on `x ≥ b_h` (the hot cut of
Lemma `hotfuelv5:profile` for `A_*`): the hot shape, the tail shape, and the two-sided bounds on
`g = −r − eẇ₀ + εy_h + cF_{a,v}`; moreover `ε(C₁ − 2 log x) ≤ −ε` for `x ≥ e^{(C₁+1)/2}`. Here
`y_h = w₀ − 𝒲(β) − 2h`, `ẇ₀ = β∂_βw₀`, `r = LEf` (`profR`), `F_{a,v} = −xw₀' − 2`. -/
theorem hot_forcing_family (hF : ColdFamily K K') {Astar : ℝ} (hA1 : 1 ≤ Astar) :
    ∃ β₁ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ h e ε c : ℝ, |h| ≤ 1 → 0 ≤ e →
      e ≤ ε → ∀ x ≥ aR β (mZero K K' β ν) +
        20 * (Astar + 3) * log (Pstar (famA K K' ν β)) / Pstar (famA K K' ν β),
      (|(asmW K K' β ν (mZero K K' β ν) x - calW β - 2 * h) + 2 * log x| ≤ C₀ ∧
        |β * deriv (fun β' => asmW K K' β' ν (mZero K K' β' ν) x) β| ≤ C₀ ∧
        0 ≤ profR K K' ν β x ∧
        profR K K' ν β x ≤ Pstar (famA K K' ν β) ^ (-Astar) * x ^ (-(7 / 4 : ℝ)) ∧
        |-(x * asmW' K K' β ν (mZero K K' β ν) x) - 2| ≤
          C₀ / (famA K K' ν β * x ^ 2) + Pstar (famA K K' ν β) ^ (-Astar) * x ^ (-(7 / 4 : ℝ))) ∧
      (-profR K K' ν β x - e * (β * deriv (fun β' => asmW K K' β' ν (mZero K K' β' ν) x) β) +
          ε * (asmW K K' β ν (mZero K K' β ν) x - calW β - 2 * h) +
          c * (-(x * asmW' K K' β ν (mZero K K' β ν) x) - 2) ≤
        ε * (2 * C₀ - 2 * log x) + |c| * (2 * C₀ / (famA K K' ν β * x ^ 2) +
          Pstar (famA K K' ν β) ^ (-Astar) * x ^ (-(7 / 4 : ℝ)))) ∧
      (-(Pstar (famA K K' ν β) ^ (-Astar) * x ^ (-(7 / 4 : ℝ))) -
          ε * (2 * C₀ + 2 * log x) - |c| * (2 * C₀ / (famA K K' ν β * x ^ 2) +
            Pstar (famA K K' ν β) ^ (-Astar) * x ^ (-(7 / 4 : ℝ))) ≤
        -profR K K' ν β x - e * (β * deriv (fun β' => asmW K K' β' ν (mZero K K' β' ν) x) β) +
          ε * (asmW K K' β ν (mZero K K' β ν) x - calW β - 2 * h) +
          c * (-(x * asmW' K K' β ν (mZero K K' β ν) x) - 2)) ∧
      (exp ((2 * C₀ + 1) / 2) ≤ x → ε * (2 * C₀ - 2 * log x) ≤ -ε) := by
  obtain ⟨βH, hH⟩ := hot_fuel_profile_family hF hA1
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  set C₀ : ℝ := log 50 + 2 * log 2 + 3 + 450 with hC₀def
  have hC₀ : 0 ≤ C₀ := by
    have : 0 ≤ log (50 : ℝ) := Real.log_nonneg (by norm_num)
    have : 0 ≤ log (2 : ℝ) := Real.log_nonneg (by norm_num)
    linarith
  refine ⟨max βH (max βZ βA), C₀, hC₀, fun β hβ ν hν h e ε c hh he0 heε x hx => ?_⟩
  have bH := le_of_max_le_left hβ
  have bZ := le_of_max_le_left (le_of_max_le_right hβ)
  have bA := le_of_max_le_right (le_of_max_le_right hβ)
  obtain ⟨hy, hy0⟩ := hZ β bZ ν hν
  have F := hA β bA ν hν _ hy hy0
  obtain ⟨hα0, hα1, hpt⟩ := hH β bH ν hν
  obtain ⟨hE1, hE2, hw0, ⟨wd, hwd, hwd1⟩, hr0, hr1, -, hw', hw'neg, hxw, -⟩ := hpt x hx
  have hfamA : famA K K' ν β = (mZero K K' β ν).2.2.2.1 := rfl
  have ha0 : 0 < famA K K' ν β := by rw [hfamA]; linarith [F.ha]
  have hP1 := F.hPb
  have hR1 := F.hR1
  have hx1 : 1 ≤ x := by
    have : 0 ≤ 20 * (Astar + 3) * log (Pstar (famA K K' ν β)) / Pstar (famA K K' ν β) := by
      have : 0 ≤ log (Pstar (famA K K' ν β)) := Real.log_nonneg (by rw [hfamA]; linarith)
      have : 0 < Pstar (famA K K' ν β) := by rw [hfamA]; linarith
      positivity
    linarith
  have hx0 : 0 < x := by linarith
  -- the anchor
  have hanc := anchor_scale F
  rw [← hfamA] at hanc
  have hyh : |(asmW K K' β ν (mZero K K' β ν) x - calW β - 2 * h) + 2 * log x| ≤ C₀ := by
    have e : (asmW K K' β ν (mZero K K' β ν) x - calW β - 2 * h) + 2 * log x =
        (asmW K K' β ν (mZero K K' β ν) x - (2 * log (Pstar (famA K K' ν β)) - 2 * log x)) +
        (2 * log (Pstar (famA K K' ν β)) - calW β - 2 * log 2) + 2 * log 2 - 2 * h := by ring
    rw [e]
    have h1 := abs_add_three (asmW K K' β ν (mZero K K' β ν) x -
      (2 * log (Pstar (famA K K' ν β)) - 2 * log x))
      (2 * log (Pstar (famA K K' ν β)) - calW β - 2 * log 2) (2 * log 2 - 2 * h)
    have h2 : |2 * log 2 - 2 * h| ≤ 2 * log 2 + 2 := by
      have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
      rw [abs_le] at hh ⊢; constructor <;> linarith [hh.1, hh.2]
    have e2 : asmW K K' β ν (mZero K K' β ν) x - (2 * log (Pstar (famA K K' ν β)) - 2 * log x) +
        (2 * log (Pstar (famA K K' ν β)) - calW β - 2 * log 2) + 2 * log 2 - 2 * h =
        asmW K K' β ν (mZero K K' β ν) x - (2 * log (Pstar (famA K K' ν β)) - 2 * log x) +
        (2 * log (Pstar (famA K K' ν β)) - calW β - 2 * log 2) + (2 * log 2 - 2 * h) := by ring
    rw [e2]
    rw [hC₀def]; linarith
  have hwdeq : deriv (fun β' => asmW K K' β' ν (mZero K K' β' ν) x) β = wd := hwd.deriv
  have hwdot : |β * deriv (fun β' => asmW K K' β' ν (mZero K K' β' ν) x) β| ≤ C₀ := by
    rw [hwdeq]
    have : (0 : ℝ) ≤ log 50 + 2 * log 2 + 3 := by
      have : 0 ≤ log (50 : ℝ) := Real.log_nonneg (by norm_num)
      have : 0 ≤ log (2 : ℝ) := Real.log_nonneg (by norm_num)
      linarith
    rw [hC₀def]; linarith
  -- `x^{−2+α} ≤ x^{−7/4}` since `α ≤ 1/4`, `x ≥ 1`
  have hpow : x ^ (-2 + famMu K K' ν β / famA K K' ν β) ≤ x ^ (-(7 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hP0 : 0 ≤ Pstar (famA K K' ν β) ^ (-Astar) := by
    have : 0 < Pstar (famA K K' ν β) := by rw [hfamA]; linarith
    positivity
  have hr1' : profR K K' ν β x ≤ Pstar (famA K K' ν β) ^ (-Astar) * x ^ (-(7 / 4 : ℝ)) :=
    hr1.trans (mul_le_mul_of_nonneg_left hpow hP0)
  have hFav : |-(x * asmW' K K' β ν (mZero K K' β ν) x) - 2| ≤
      C₀ / (famA K K' ν β * x ^ 2) + Pstar (famA K K' ν β) ^ (-Astar) * x ^ (-(7 / 4 : ℝ)) := by
    rw [show -(x * asmW' K K' β ν (mZero K K' β ν) x) - 2 =
      -(x * asmW' K K' β ν (mZero K K' β ν) x + 2) by ring, abs_neg]
    refine hxw.trans ?_
    have h1 : 2 / (famA K K' ν β * x ^ 2) ≤ C₀ / (famA K K' ν β * x ^ 2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : (0 : ℝ) ≤ log 50 + 2 * log 2 + 1 := by
        have : 0 ≤ log (50 : ℝ) := Real.log_nonneg (by norm_num)
        have : 0 ≤ log (2 : ℝ) := Real.log_nonneg (by norm_num)
        linarith
      rw [hC₀def]; linarith
    linarith
  have hforce := hot_forcing_explicit (c := c) hx0 ha0 he0 heε hC₀ hyh hwdot hr0 hr1' hFav
  refine ⟨⟨hyh, hwdot, hr0, hr1', hFav⟩, hforce.1, hforce.2, fun hxe => ?_⟩
  have hε : 0 ≤ ε := he0.trans heε
  have hlog : (2 * C₀ + 1) / 2 ≤ log x := by
    rw [le_log_iff_exp_le hx0]; exact hxe
  have : 2 * C₀ - 2 * log x ≤ -1 := by linarith
  nlinarith

end ThermoBlowup
