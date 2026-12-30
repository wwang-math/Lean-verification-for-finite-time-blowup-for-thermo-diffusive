/-
# Lemma `directv4:lem:alpha` (the strip coefficient `α`)

> **Lemma `directv4:lem:alpha`.** Under the assumptions of Theorem `directv4:thm:B`,
> `|α| ≤ (2 + o(1))|λ||∫_0^∞ mψ_v|/(Pm(1)) + N(a)[P^{-2}S_v + P^{-1}|λ|‖ψ‖ + P^{3-M}‖ψ‖]`,
> and in particular `|α| ≤ N(a)[|λ|‖ψ‖ + P^{-2}S_v + P^{3-M}‖ψ‖]`.

The proof splits `(G2)` `∫_0^∞ mEfς = λ∫_0^∞ mψ_v` over `[0, ξ₋]`, the strip `I = [-Z, Z]`
(in `η = c₀ + P(ξ - 1)`) and `[ξ₊, ∞)`. On the strip `mEf dξ = νP m q_βf_β dη`, and
`ς = Lαϑ' + O((1+η²)r_*)` by Lemma `directv4:lem:strip`.

## What is formalized

* `integral_V_dtheta`: the exact identity `∫_ℝ Vϑ' = ∫_ℝ ϑ''ϑ' = -½` (absolutely convergent),
  and `strip_V_dtheta`: `|∫_{-Z}^{Z} ϑ''ϑ' + ½| ≤ C_Ve^{-Z/√2}` for `Z ≥ 0`, with
  `C_V = C₊ + 2(6 + |c₀|)e^{-c₀}` (the paper's `∫_{ℝ∖I}|Vϑ'| ≤ Ce^{-Z/√2}`).
* `strip_weight_integral`: if `|∫_I wϑ' - ∫_I Vϑ'| ≤ δ`, `∫_I |w|(1+η²) ≤ C_w` and
  `|ς - Aϑ'| ≤ K(1+η²)T` on `I`, then `|∫_I wς + A/2| ≤ |A|(δ + C_Ve^{-Z/√2}) + C_wKT`.
* `gw_strip_variation`: `|m(ξ) - m(1)| ≤ 3as·m(1)` for `|ξ - 1| ≤ s ≤ 1` and `as ≤ 2/3`.
* `strip_change_of_variables`, `alpha_strip_part`: the strip part of `(G2)`, for
  `ξ(η) = 1 + (η - c)/P`.
* `alpha_cold_side`: `|∫_0^{ξ₋} mEfς| ≤ B√((1+L²)∫m)·√(∫(ψ_u² + ψ_v²)m)` when `0 ≤ Ef ≤ B`.
* `alpha_hot_near`, `alpha_hot_far`: the hot side on `[ξ₊, 2]` and on `(2, ∞)`.
* `alpha_split`: `(G2)` and the three parts give `|½Pm(1)α + λ∫mψ_v| ≤ e_c + e_I + e_h`.
* `alpha_absorb`, `alpha_bound`: if `|Bα + X| ≤ θB|α| + R` with `B > 0`, `θ < 1`, then
  `|α| ≤ (|X| + R)/((1-θ)B)`; with `B = ½Pm(1)` this is `(directv4:eq:alpha)` with the factor
  `2/(1-θ) = 2 + o(1)`.
* `alpha_psiv_moment`: `|∫_0^∞ mψ_v| ≤ (∫_0^∞ m)^{1/2}(∫_0^∞ mψ_v²)^{1/2}` with
  `∫_0^∞ m = √(2π/a)/2`, i.e. the paper's `|∫ mψ_v| ≤ Ca^{-1/4}‖ψ‖`.
-/
import ThermoBlowup.StripSteps
import ThermoBlowup.WeightedEnergy

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-! ### The exact identity `∫ Vϑ' = -½` -/

lemma continuous_fundY1 : Continuous fundY1 :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_fundY1 x).continuousAt

lemma continuous_fundY1' : Continuous fundY1' := by
  have := continuous_innerTheta
  unfold fundY1'
  fun_prop

lemma abs_fundY1_le_one (η : ℝ) : |fundY1 η| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith [(fundY1_bounds η).1, (fundY1_bounds η).2]

lemma hasDerivAt_half_sq_fundY1 (x : ℝ) :
    HasDerivAt (fun η => fundY1 η * fundY1 η / 2) (fundY1' x * fundY1 x) x :=
  (((hasDerivAt_fundY1 x).mul (hasDerivAt_fundY1 x)).div_const 2).congr_deriv (by ring)

/-- **`∫_ℝ Vϑ' dη = ∫_ℝ ϑ''ϑ' dη = -½`** (absolutely convergent). Here `V = qϑ = ϑ''`. -/
theorem integral_V_dtheta :
    Integrable (fun η => fundY1' η * fundY1 η) ∧ ∫ η, fundY1' η * fundY1 η = -1 / 2 := by
  obtain ⟨hI, -⟩ := integral_innerQ_theta
  have e : (fun η => innerQ η * innerTheta η) = fundY1' := by
    funext η; simp only [innerQ, fundY1']; ring
  rw [e] at hI
  have hint : Integrable (fun η => fundY1' η * fundY1 η) := by
    refine hI.mono' (continuous_fundY1'.mul continuous_fundY1).aestronglyMeasurable
      (Eventually.of_forall fun η => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (fundY1'_nonneg η)]
    exact mul_le_of_le_one_right (fundY1'_nonneg η) (abs_fundY1_le_one η)
  refine ⟨hint, ?_⟩
  have h1 : Tendsto fundY1 atBot (𝓝 (-1)) := tendsto_dtheta_atBot
  have h2 : Tendsto fundY1 atTop (𝓝 0) := tendsto_dtheta_atTop
  rw [integral_of_hasDerivAt_of_tendsto hasDerivAt_half_sq_fundY1 hint
    ((h1.mul h1).div_const 2) ((h2.mul h2).div_const 2)]
  norm_num

/-- `(1 + Z)e^{-Z} ≤ 4e^{-Z/√2}` for `Z ≥ 0`. -/
lemma one_add_mul_exp_neg_le {Z : ℝ} (hZ : 0 ≤ Z) :
    (1 + Z) * exp (-Z) ≤ 4 * exp (-(Z / √2)) := by
  have h1 : 1 + Z ≤ 4 * exp (Z / 4) := by
    have := add_one_le_exp (Z / 4)
    linarith
  have hs : (4 : ℝ) / 3 ≤ √2 := by
    rw [show (4 : ℝ) / 3 = √((4 / 3) ^ 2) by rw [sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt (by norm_num)
  have h2 : Z / √2 ≤ 3 * Z / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 3 * Z / 4)
    linarith
  calc (1 + Z) * exp (-Z) ≤ 4 * exp (Z / 4) * exp (-Z) :=
        mul_le_mul_of_nonneg_right h1 (exp_pos _).le
    _ = 4 * exp (-(3 * Z / 4)) := by
        rw [mul_assoc, ← exp_add, show Z / 4 + -Z = -(3 * Z / 4) by ring]
    _ ≤ 4 * exp (-(Z / √2)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact exp_le_exp.mpr (by linarith)

/-- **`∫_I Vϑ' = -½ + O(e^{-Z/√2})`.** For `Z ≥ 0`,
`|∫_{-Z}^{Z} ϑ''ϑ' + ½| ≤ (C₊ + 2(6 + |c₀|)e^{-c₀})e^{-Z/√2}`. -/
theorem strip_V_dtheta {Z : ℝ} (hZ : 0 ≤ Z) :
    |(∫ η in (-Z)..Z, fundY1' η * fundY1 η) + 1 / 2| ≤
      (Cplus + 2 * (6 + |innerC0|) * exp (-innerC0)) * exp (-(Z / √2)) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_half_sq_fundY1 x)
    ((continuous_fundY1'.mul continuous_fundY1).intervalIntegrable _ _)]
  have hZ1 : fundY1 Z * fundY1 Z ≤ 2 * Cplus * exp (-(Z / √2)) := by
    have h := fundY1_bound_pos hZ
    rw [← abs_mul_abs_self]
    have := mul_le_mul_of_nonneg_right (abs_fundY1_le_one Z) (abs_nonneg (fundY1 Z))
    linarith [abs_nonneg (fundY1' Z)]
  have hZ2 : 1 - fundY1 (-Z) * fundY1 (-Z) ≤
      4 * ((6 + |innerC0|) * exp (-innerC0)) * exp (-(Z / √2)) := by
    have hnZ : -Z ≤ 0 := by linarith
    rw [show fundY1 (-Z) * fundY1 (-Z) = innerF (innerTheta (-Z)) by rw [← fundY1_sq]; ring,
      one_sub_innerF]
    have h1 := two_add_innerTheta_le hnZ
    have h2 := exp_neg_innerTheta_le hnZ
    rw [abs_neg, abs_of_nonneg hZ] at h1
    have hθ := (innerTheta_pos (-Z)).le
    have h3 : 1 + innerTheta (-Z) ≤ (6 + |innerC0|) * (1 + Z) := by
      have : 0 ≤ (5 + |innerC0|) * Z := by positivity
      linarith
    have h4 : (1 + innerTheta (-Z)) * exp (-innerTheta (-Z)) ≤
        (6 + |innerC0|) * (1 + Z) * (exp (-innerC0) * exp (-Z)) :=
      mul_le_mul h3 h2 (exp_pos _).le (by positivity)
    have h5 := one_add_mul_exp_neg_le hZ
    have h6 : (6 + |innerC0|) * exp (-innerC0) * ((1 + Z) * exp (-Z)) ≤
        (6 + |innerC0|) * exp (-innerC0) * (4 * exp (-(Z / √2))) :=
      mul_le_mul_of_nonneg_left h5 (by positivity)
    have e1 : (6 + |innerC0|) * (1 + Z) * (exp (-innerC0) * exp (-Z)) =
        (6 + |innerC0|) * exp (-innerC0) * ((1 + Z) * exp (-Z)) := by ring
    have e2 : 4 * ((6 + |innerC0|) * exp (-innerC0)) * exp (-(Z / √2)) =
        (6 + |innerC0|) * exp (-innerC0) * (4 * exp (-(Z / √2))) := by ring
    linarith
  have hn1 : 0 ≤ fundY1 Z * fundY1 Z := mul_self_nonneg _
  have hn2 : 0 ≤ 1 - fundY1 (-Z) * fundY1 (-Z) := by
    rw [← abs_mul_abs_self]
    have := mul_le_mul (abs_fundY1_le_one (-Z)) (abs_fundY1_le_one (-Z)) (abs_nonneg _)
      zero_le_one
    linarith
  rw [abs_le]
  constructor <;> linarith

/-! ### The strip part -/

/-- **The change of variables `η = c + P(ξ - 1)`** on the strip:
`∫_{-Z}^{Z} g(ξ(η)) dη = P∫_{ξ(-Z)}^{ξ(Z)} g(ξ) dξ` with `ξ(η) = 1 + (η - c)/P`. With
`Ef = νP²q_βf_β` this turns `∫_I mEfς dξ` into `νP∫_I m(ξ(η))q_βf_βς dη`. -/
lemma strip_change_of_variables {P c Z : ℝ} (hP : P ≠ 0) (g : ℝ → ℝ) :
    ∫ η in (-Z)..Z, g (1 + (η - c) / P) =
      P * ∫ ξ in (1 + (-Z - c) / P)..(1 + (Z - c) / P), g ξ := by
  have h := intervalIntegral.integral_comp_mul_add (a := -Z) (b := Z) g (inv_ne_zero hP)
    (1 - c / P)
  have e1 : (fun η => g (1 + (η - c) / P)) = fun η => g (P⁻¹ * η + (1 - c / P)) := by
    funext η; congr 1; ring
  have e2 : P⁻¹ * -Z + (1 - c / P) = 1 + (-Z - c) / P := by ring
  have e3 : P⁻¹ * Z + (1 - c / P) = 1 + (Z - c) / P := by ring
  rw [e1, h, e2, e3, inv_inv, smul_eq_mul]

/-- **The strip integral in Lemma `directv4:lem:alpha`.** Let `w` be a weight on `I = [-Z, Z]`
(in the paper `w = q_βf_β`) with `|∫_I wϑ' - ∫_I Vϑ'| ≤ δ` (from (H2)) and
`∫_I |w|(1+η²) ≤ C_w`, and let `|ς - Aϑ'| ≤ K(1+η²)T` on `I` (Lemma `directv4:lem:strip`, with
`A = Lα`). Then `|∫_I wς + A/2| ≤ |A|(δ + C_Ve^{-Z/√2}) + C_wKT`. -/
theorem strip_weight_integral {Z A K T δ Cw : ℝ} {w ς : ℝ → ℝ} (hZ : 0 ≤ Z) (hK : 0 ≤ K)
    (hT : 0 ≤ T) (hw : IntervalIntegrable w volume (-Z) Z) (hςc : ContinuousOn ς (uIcc (-Z) Z))
    (hδ : |(∫ η in (-Z)..Z, w η * fundY1 η) - ∫ η in (-Z)..Z, fundY1' η * fundY1 η| ≤ δ)
    (hCw : ∫ η in (-Z)..Z, |w η| * (1 + η ^ 2) ≤ Cw)
    (hς : ∀ η ∈ Icc (-Z) Z, |ς η - A * fundY1 η| ≤ K * (1 + η ^ 2) * T) :
    |(∫ η in (-Z)..Z, w η * ς η) + A / 2| ≤
      |A| * (δ + (Cplus + 2 * (6 + |innerC0|) * exp (-innerC0)) * exp (-(Z / √2))) +
        Cw * K * T := by
  have hZZ : -Z ≤ Z := by linarith
  have hwς : IntervalIntegrable (fun η => w η * ς η) volume (-Z) Z := hw.mul_continuousOn hςc
  have hwy : IntervalIntegrable (fun η => w η * fundY1 η) volume (-Z) Z :=
    hw.mul_continuousOn continuous_fundY1.continuousOn
  have hwW : IntervalIntegrable (fun η => |w η| * (1 + η ^ 2)) volume (-Z) Z :=
    hw.abs.mul_continuousOn (by fun_prop)
  have hrest : IntervalIntegrable (fun η => w η * (ς η - A * fundY1 η)) volume (-Z) Z := by
    have e : (fun η => w η * (ς η - A * fundY1 η)) = fun η => w η * ς η - A * (w η * fundY1 η) := by
      funext η; ring
    rw [e]; exact hwς.sub (hwy.const_mul A)
  have hsplit : (∫ η in (-Z)..Z, w η * ς η) = A * (∫ η in (-Z)..Z, w η * fundY1 η) +
      ∫ η in (-Z)..Z, w η * (ς η - A * fundY1 η) := by
    have e : (fun η => w η * ς η) =
        fun η => A * (w η * fundY1 η) + w η * (ς η - A * fundY1 η) := by funext η; ring
    rw [e, intervalIntegral.integral_add (hwy.const_mul A) hrest,
      intervalIntegral.integral_const_mul]
  have hrest_le : |∫ η in (-Z)..Z, w η * (ς η - A * fundY1 η)| ≤ Cw * K * T := by
    calc |∫ η in (-Z)..Z, w η * (ς η - A * fundY1 η)|
        ≤ ∫ η in (-Z)..Z, |w η * (ς η - A * fundY1 η)| :=
          intervalIntegral.abs_integral_le_integral_abs hZZ
      _ ≤ ∫ η in (-Z)..Z, K * T * (|w η| * (1 + η ^ 2)) := by
          apply intervalIntegral.integral_mono_on hZZ hrest.abs (hwW.const_mul _)
          intro η hη
          rw [abs_mul]
          calc |w η| * |ς η - A * fundY1 η| ≤ |w η| * (K * (1 + η ^ 2) * T) :=
                mul_le_mul_of_nonneg_left (hς η hη) (abs_nonneg _)
            _ = K * T * (|w η| * (1 + η ^ 2)) := by ring
      _ = K * T * ∫ η in (-Z)..Z, |w η| * (1 + η ^ 2) := intervalIntegral.integral_const_mul _ _
      _ ≤ K * T * Cw := mul_le_mul_of_nonneg_left hCw (mul_nonneg hK hT)
      _ = Cw * K * T := by ring
  have hV := strip_V_dtheta hZ
  obtain ⟨J, hJ⟩ : ∃ J, J = ∫ η in (-Z)..Z, w η * fundY1 η := ⟨_, rfl⟩
  obtain ⟨Jv, hJv⟩ : ∃ Jv, Jv = ∫ η in (-Z)..Z, fundY1' η * fundY1 η := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = ∫ η in (-Z)..Z, w η * (ς η - A * fundY1 η) := ⟨_, rfl⟩
  rw [← hJ, ← hJv] at hδ
  rw [← hJv] at hV
  rw [← hR] at hrest_le
  rw [hsplit, ← hJ, ← hR]
  have h1 : |(J - Jv) + (Jv + 1 / 2)| ≤
      δ + (Cplus + 2 * (6 + |innerC0|) * exp (-innerC0)) * exp (-(Z / √2)) :=
    le_trans (abs_add_le _ _) (add_le_add hδ hV)
  have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg A)
  have h3 : |A * J + R + A / 2| ≤ |A * ((J - Jv) + (Jv + 1 / 2))| + |R| := by
    have e : A * J + R + A / 2 = A * ((J - Jv) + (Jv + 1 / 2)) + R := by ring
    rw [e]; exact abs_add_le _ _
  rw [abs_mul] at h3
  linarith

/-- **`|m(ξ) - m(1)| ≤ 3as·m(1)`** for `m = e^{-aξ²/2}`, `|ξ - 1| ≤ s ≤ 1` and `as ≤ 2/3`. On
the strip `|ξ(η) - 1| ≤ (Z + |c₀|)/P`, this is the paper's `|m(ξ(η)) - m(1)| ≤ Cm(1)aZ/P`. -/
lemma gw_strip_variation {a s ξ : ℝ} (ha : 0 ≤ a) (hs1 : s ≤ 1) (has : a * s ≤ 2 / 3)
    (hξ : |ξ - 1| ≤ s) : |gw a ξ - gw a 1| ≤ 3 * a * s * gw a 1 := by
  have hs0 : 0 ≤ s := le_trans (abs_nonneg _) hξ
  have hsplit : gw a ξ = gw a 1 * exp (-(a * (ξ ^ 2 - 1)) / 2) := by
    unfold gw; rw [← exp_add]; congr 1; ring
  have hξ1 : |ξ + 1| ≤ 3 := by
    have h : |ξ + 1| ≤ |ξ - 1| + 2 := by
      calc |ξ + 1| = |(ξ - 1) + 2| := by congr 1; ring
        _ ≤ |ξ - 1| + |(2 : ℝ)| := abs_add_le _ _
        _ = |ξ - 1| + 2 := by norm_num
    linarith
  have hsq : |ξ ^ 2 - 1| ≤ 3 * s := by
    rw [show ξ ^ 2 - 1 = (ξ - 1) * (ξ + 1) by ring, abs_mul]
    calc |ξ - 1| * |ξ + 1| ≤ s * 3 := mul_le_mul hξ hξ1 (abs_nonneg _) hs0
      _ = 3 * s := by ring
  have hyb : |-(a * (ξ ^ 2 - 1)) / 2| ≤ 3 * a * s / 2 := by
    rw [abs_div, abs_neg, abs_mul, abs_of_nonneg ha, abs_two]
    have := mul_le_mul_of_nonneg_left hsq ha
    linarith
  have h := Real.abs_exp_sub_one_le (by linarith : |-(a * (ξ ^ 2 - 1)) / 2| ≤ 1)
  rw [hsplit]
  have e : gw a 1 * exp (-(a * (ξ ^ 2 - 1)) / 2) - gw a 1 =
      gw a 1 * (exp (-(a * (ξ ^ 2 - 1)) / 2) - 1) := by ring
  have hg := (gw_pos a 1).le
  rw [e, abs_mul, abs_of_nonneg hg]
  calc gw a 1 * |exp (-(a * (ξ ^ 2 - 1)) / 2) - 1|
      ≤ gw a 1 * (2 * |-(a * (ξ ^ 2 - 1)) / 2|) := mul_le_mul_of_nonneg_left h hg
    _ ≤ gw a 1 * (3 * a * s) := mul_le_mul_of_nonneg_left (by linarith) hg
    _ = 3 * a * s * gw a 1 := by ring

/-- **Lemma `directv4:lem:alpha`, the strip part.** With `ξ(η) = 1 + (η - c)/P`,
`s = (Z + |c|)/P ≤ 1`, `as ≤ 2/3` and the hypotheses of `strip_weight_integral`, and with
`∫_I |w||ς| ≤ Sg`:
`|∫_I m(ξ(η))wς dη + m(1)A/2| ≤ m(1)[3asSg + |A|(δ + C_Ve^{-Z/√2}) + C_wKT]`.
Since `mEf dξ = νP·m(ξ(η))q_βf_β dη` and `A = Lα`, this is the paper's
`∫_I mEfς dξ = νPm(1)[-(L/2)α + O(N(a)|α|/P) + O(N(a)r_*) + O(N(a)P^{-1}Σ)]`. -/
theorem alpha_strip_part {Z A K T δ Cw a P c Sg : ℝ} {w ς : ℝ → ℝ} (hZ : 0 ≤ Z) (hK : 0 ≤ K)
    (hT : 0 ≤ T) (ha : 0 ≤ a) (hP : 0 < P) (hs1 : (Z + |c|) / P ≤ 1)
    (has : a * ((Z + |c|) / P) ≤ 2 / 3)
    (hw : IntervalIntegrable w volume (-Z) Z) (hςc : ContinuousOn ς (uIcc (-Z) Z))
    (hδ : |(∫ η in (-Z)..Z, w η * fundY1 η) - ∫ η in (-Z)..Z, fundY1' η * fundY1 η| ≤ δ)
    (hCw : ∫ η in (-Z)..Z, |w η| * (1 + η ^ 2) ≤ Cw)
    (hς : ∀ η ∈ Icc (-Z) Z, |ς η - A * fundY1 η| ≤ K * (1 + η ^ 2) * T)
    (hSg : ∫ η in (-Z)..Z, |w η| * |ς η| ≤ Sg) :
    |(∫ η in (-Z)..Z, gw a (1 + (η - c) / P) * (w η * ς η)) + gw a 1 * A / 2| ≤
      gw a 1 * (3 * a * ((Z + |c|) / P) * Sg +
        (|A| * (δ + (Cplus + 2 * (6 + |innerC0|) * exp (-innerC0)) * exp (-(Z / √2))) +
          Cw * K * T)) := by
  have hZZ : -Z ≤ Z := by linarith
  have hg1 := (gw_pos a 1).le
  have hξ : ∀ η ∈ Icc (-Z) Z, |1 + (η - c) / P - 1| ≤ (Z + |c|) / P := by
    intro η hη
    rw [show 1 + (η - c) / P - 1 = (η - c) / P by ring, abs_div, abs_of_pos hP]
    apply div_le_div_of_nonneg_right _ hP.le
    have h1 := abs_sub η c
    have h2 : |η| ≤ Z := abs_le.mpr ⟨hη.1, hη.2⟩
    linarith
  have hgc : Continuous (fun η => gw a (1 + (η - c) / P)) := by unfold gw; fun_prop
  have hwς : IntervalIntegrable (fun η => w η * ς η) volume (-Z) Z := hw.mul_continuousOn hςc
  have hdiff : IntervalIntegrable (fun η => (gw a (1 + (η - c) / P) - gw a 1) * (w η * ς η))
      volume (-Z) Z := hwς.continuousOn_mul (hgc.sub continuous_const).continuousOn
  have hςa : ContinuousOn (fun η => |ς η|) (uIcc (-Z) Z) := continuous_abs.comp_continuousOn hςc
  have habs : IntervalIntegrable (fun η => |w η| * |ς η|) volume (-Z) Z :=
    hw.abs.mul_continuousOn hςa
  have hsplit : (∫ η in (-Z)..Z, gw a (1 + (η - c) / P) * (w η * ς η)) =
      (∫ η in (-Z)..Z, (gw a (1 + (η - c) / P) - gw a 1) * (w η * ς η)) +
        gw a 1 * ∫ η in (-Z)..Z, w η * ς η := by
    have e : (fun η => gw a (1 + (η - c) / P) * (w η * ς η)) =
        fun η => (gw a (1 + (η - c) / P) - gw a 1) * (w η * ς η) + gw a 1 * (w η * ς η) := by
      funext η; ring
    rw [e, intervalIntegral.integral_add hdiff (hwς.const_mul _),
      intervalIntegral.integral_const_mul]
  have hD : |∫ η in (-Z)..Z, (gw a (1 + (η - c) / P) - gw a 1) * (w η * ς η)| ≤
      3 * a * ((Z + |c|) / P) * gw a 1 * Sg := by
    calc |∫ η in (-Z)..Z, (gw a (1 + (η - c) / P) - gw a 1) * (w η * ς η)|
        ≤ ∫ η in (-Z)..Z, |(gw a (1 + (η - c) / P) - gw a 1) * (w η * ς η)| :=
          intervalIntegral.abs_integral_le_integral_abs hZZ
      _ ≤ ∫ η in (-Z)..Z, 3 * a * ((Z + |c|) / P) * gw a 1 * (|w η| * |ς η|) := by
          apply intervalIntegral.integral_mono_on hZZ hdiff.abs (habs.const_mul _)
          intro η hη
          rw [abs_mul, abs_mul]
          have h := gw_strip_variation ha hs1 has (hξ η hη)
          have := mul_le_mul_of_nonneg_right h (mul_nonneg (abs_nonneg (w η)) (abs_nonneg (ς η)))
          linarith
      _ = 3 * a * ((Z + |c|) / P) * gw a 1 * ∫ η in (-Z)..Z, |w η| * |ς η| :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ 3 * a * ((Z + |c|) / P) * gw a 1 * Sg := by
          apply mul_le_mul_of_nonneg_left hSg
          have : 0 ≤ (Z + |c|) / P := div_nonneg (by positivity) hP.le
          positivity
  have hS := strip_weight_integral hZ hK hT hw hςc hδ hCw hς
  rw [hsplit]
  obtain ⟨D, hDd⟩ : ∃ D, D = ∫ η in (-Z)..Z, (gw a (1 + (η - c) / P) - gw a 1) * (w η * ς η) :=
    ⟨_, rfl⟩
  obtain ⟨S, hSd⟩ : ∃ S, S = ∫ η in (-Z)..Z, w η * ς η := ⟨_, rfl⟩
  rw [← hDd, ← hSd]
  rw [← hDd] at hD
  rw [← hSd] at hS
  have h1 : |D + gw a 1 * S + gw a 1 * A / 2| ≤ |D| + gw a 1 * |S + A / 2| := by
    have e : D + gw a 1 * S + gw a 1 * A / 2 = D + gw a 1 * (S + A / 2) := by ring
    rw [e]
    calc |D + gw a 1 * (S + A / 2)| ≤ |D| + |gw a 1 * (S + A / 2)| := abs_add_le _ _
      _ = |D| + gw a 1 * |S + A / 2| := by rw [abs_mul, abs_of_nonneg hg1]
  have h2 := mul_le_mul_of_nonneg_left hS hg1
  have e : gw a 1 * (3 * a * ((Z + |c|) / P) * Sg +
      (|A| * (δ + (Cplus + 2 * (6 + |innerC0|) * exp (-innerC0)) * exp (-(Z / √2))) +
        Cw * K * T)) = 3 * a * ((Z + |c|) / P) * gw a 1 * Sg +
      gw a 1 * (|A| * (δ + (Cplus + 2 * (6 + |innerC0|) * exp (-innerC0)) * exp (-(Z / √2))) +
        Cw * K * T) := by ring
  rw [e]
  linarith

/-! ### The cold and the hot side -/

/-- **Lemma `directv4:lem:alpha`, cold side.** If `0 ≤ Ef ≤ B` on `[0, ξ₋]` and
`ς = -ψ_u + Lψ_v`, then `|∫_0^{ξ₋} mEfς| ≤ B√((1 + L²)∫_0^{ξ₋} m)·√(∫_0^{ξ₋}(ψ_u² + ψ_v²)m)`.
With `B = C_fP³e^{-Z}` from (H1) and (H4), this is the paper's `CP^{3-M}‖ψ‖`. -/
theorem alpha_cold_side {ξm L B : ℝ} {m Ef ψu ψv : ℝ → ℝ} (hB : 0 ≤ B)
    (hm : ContinuousOn m (Icc 0 ξm)) (hm0 : ∀ x ∈ Icc 0 ξm, 0 ≤ m x)
    (hEf : ContinuousOn Ef (Icc 0 ξm)) (hEf0 : ∀ x ∈ Icc 0 ξm, 0 ≤ Ef x)
    (hEfB : ∀ x ∈ Icc 0 ξm, Ef x ≤ B)
    (hu : ContinuousOn ψu (Icc 0 ξm)) (hv : ContinuousOn ψv (Icc 0 ξm)) :
    |∫ x in Icc 0 ξm, m x * Ef x * (-ψu x + L * ψv x)| ≤
      B * (√((1 + L ^ 2) * ∫ x in Icc 0 ξm, m x) *
        √(∫ x in Icc 0 ξm, (ψu x ^ 2 + ψv x ^ 2) * m x)) := by
  have hK : IsCompact (Icc (0 : ℝ) ξm) := isCompact_Icc
  have hua : ContinuousOn (fun x => |ψu x|) (Icc 0 ξm) := continuous_abs.comp_continuousOn hu
  have hva : ContinuousOn (fun x => |ψv x|) (Icc 0 ξm) := continuous_abs.comp_continuousOn hv
  have hAB : IntegrableOn (fun x => ((1 : ℝ) ^ 2 + |L| ^ 2) * m x) (Icc 0 ξm) :=
    (continuousOn_const.mul hm).integrableOn_compact hK
  have hCD : IntegrableOn (fun x => (|ψu x| ^ 2 + |ψv x| ^ 2) * m x) (Icc 0 ξm) :=
    (((hua.pow 2).add (hva.pow 2)).mul hm).integrableOn_compact hK
  have hX : IntegrableOn (fun x => (1 * |ψu x| + |L| * |ψv x|) * m x) (Icc 0 ξm) :=
    (((continuousOn_const.mul hua).add (continuousOn_const.mul hva)).mul hm).integrableOn_compact hK
  have hcs : ∫ x in Icc 0 ξm, (1 * |ψu x| + |L| * |ψv x|) * m x ≤
      √(∫ x in Icc 0 ξm, ((1 : ℝ) ^ 2 + |L| ^ 2) * m x) *
        √(∫ x in Icc 0 ξm, (|ψu x| ^ 2 + |ψv x| ^ 2) * m x) :=
    pair_cs measurableSet_Icc hm0 hAB hCD hX
  have e1 : (∫ x in Icc 0 ξm, ((1 : ℝ) ^ 2 + |L| ^ 2) * m x) =
      (1 + L ^ 2) * ∫ x in Icc 0 ξm, m x := by
    rw [← integral_const_mul]; congr 1; funext x; rw [sq_abs]; ring
  have e2 : (∫ x in Icc 0 ξm, (|ψu x| ^ 2 + |ψv x| ^ 2) * m x) =
      ∫ x in Icc 0 ξm, (ψu x ^ 2 + ψv x ^ 2) * m x := by
    congr 1; funext x; rw [sq_abs, sq_abs]
  rw [e1, e2] at hcs
  have hint1 : IntegrableOn (fun x => m x * Ef x * (-ψu x + L * ψv x)) (Icc 0 ξm) :=
    ((hm.mul hEf).mul (hu.neg.add (continuousOn_const.mul hv))).integrableOn_compact hK
  calc |∫ x in Icc 0 ξm, m x * Ef x * (-ψu x + L * ψv x)|
      ≤ ∫ x in Icc 0 ξm, |m x * Ef x * (-ψu x + L * ψv x)| := abs_integral_le_integral_abs
    _ ≤ ∫ x in Icc 0 ξm, B * ((1 * |ψu x| + |L| * |ψv x|) * m x) := by
        refine setIntegral_mono_on hint1.abs (hX.const_mul B) measurableSet_Icc fun x hx => ?_
        have h1 : |-ψu x + L * ψv x| ≤ 1 * |ψu x| + |L| * |ψv x| := by
          calc |-ψu x + L * ψv x| ≤ |-ψu x| + |L * ψv x| := abs_add_le _ _
            _ = 1 * |ψu x| + |L| * |ψv x| := by rw [abs_neg, abs_mul, one_mul]
        have h2 : Ef x * |-ψu x + L * ψv x| ≤ B * (1 * |ψu x| + |L| * |ψv x|) :=
          mul_le_mul (hEfB x hx) h1 (abs_nonneg _) hB
        rw [abs_mul, abs_mul, abs_of_nonneg (hm0 x hx), abs_of_nonneg (hEf0 x hx)]
        have h3 := mul_le_mul_of_nonneg_left h2 (hm0 x hx)
        have e : B * ((1 * |ψu x| + |L| * |ψv x|) * m x) =
            m x * (B * (1 * |ψu x| + |L| * |ψv x|)) := by ring
        have e' : m x * Ef x * |-ψu x + L * ψv x| = m x * (Ef x * |-ψu x + L * ψv x|) := by
          ring
        linarith
    _ = B * ∫ x in Icc 0 ξm, (1 * |ψu x| + |L| * |ψv x|) * m x := integral_const_mul _ _
    _ ≤ B * (√((1 + L ^ 2) * ∫ x in Icc 0 ξm, m x) *
          √(∫ x in Icc 0 ξm, (ψu x ^ 2 + ψv x ^ 2) * m x)) := mul_le_mul_of_nonneg_left hcs hB

/-- **Lemma `directv4:lem:alpha`, hot side on `[ξ₊, 2]`.** If `0 ≤ m ≤ m₀`, `Ef ≥ 0` and
`|ς| ≤ A₊ + 3⁵K` there (`(directv4:eq:hot1)`), then
`|∫_{ξ₊}^2 mEfς| ≤ m₀(A₊ + 3⁵K)∫_{ξ₊}^2 Ef`. -/
theorem alpha_hot_near {ξp A K m₀ : ℝ} {m Ef ς : ℝ → ℝ} (hξp : ξp ≤ 2)
    (hm : ContinuousOn m (Icc ξp 2)) (hEf : ContinuousOn Ef (Icc ξp 2))
    (hς : ContinuousOn ς (Icc ξp 2))
    (hm0 : ∀ x ∈ Icc ξp 2, 0 ≤ m x) (hm₀ : ∀ x ∈ Icc ξp 2, m x ≤ m₀)
    (hEf0 : ∀ x ∈ Icc ξp 2, 0 ≤ Ef x) (hςb : ∀ x ∈ Icc ξp 2, |ς x| ≤ A + 3 ^ 5 * K) :
    |∫ x in ξp..2, m x * Ef x * ς x| ≤ m₀ * (A + 3 ^ 5 * K) * ∫ x in ξp..2, Ef x := by
  have hu : uIcc ξp 2 = Icc ξp 2 := uIcc_of_le hξp
  have hmem : ξp ∈ Icc ξp 2 := ⟨le_rfl, hξp⟩
  have hAK : 0 ≤ A + 3 ^ 5 * K := le_trans (abs_nonneg _) (hςb ξp hmem)
  have hm₀0 : 0 ≤ m₀ := le_trans (hm0 ξp hmem) (hm₀ ξp hmem)
  have hi1 : IntervalIntegrable (fun x => m x * Ef x * ς x) volume ξp 2 :=
    ((hm.mul hEf).mul hς).intervalIntegrable_of_Icc hξp
  have hi2 : IntervalIntegrable Ef volume ξp 2 := hEf.intervalIntegrable_of_Icc hξp
  calc |∫ x in ξp..2, m x * Ef x * ς x| ≤ ∫ x in ξp..2, |m x * Ef x * ς x| :=
        intervalIntegral.abs_integral_le_integral_abs hξp
    _ ≤ ∫ x in ξp..2, m₀ * (A + 3 ^ 5 * K) * Ef x := by
        apply intervalIntegral.integral_mono_on hξp hi1.abs (hi2.const_mul _)
        intro x hx
        rw [abs_mul, abs_mul, abs_of_nonneg (hm0 x hx), abs_of_nonneg (hEf0 x hx)]
        have h1 : m x * Ef x ≤ m₀ * Ef x := mul_le_mul_of_nonneg_right (hm₀ x hx) (hEf0 x hx)
        have h2 : m x * Ef x * |ς x| ≤ m₀ * Ef x * (A + 3 ^ 5 * K) :=
          mul_le_mul h1 (hςb x hx) (abs_nonneg _) (mul_nonneg hm₀0 (hEf0 x hx))
        linarith
    _ = m₀ * (A + 3 ^ 5 * K) * ∫ x in ξp..2, Ef x := intervalIntegral.integral_const_mul _ _

/-- **Lemma `directv4:lem:alpha`, hot side on `(2, ∞)`.** If `0 ≤ Ef` and `Ef(1+ξ) ≤ δ`
(the paper's `Ef ≤ e^{-c_fP}(1+ξ)^{-1}` from (H3)(iii)), `|ς| ≤ A₊ + K(1+ξ)⁵`
(`(directv4:eq:hot1)`) and `m ≥ 0` there, then `|∫_2^∞ mEfς| ≤ δ(A₊ + K)∫_2^∞ m(1+ξ)⁴`. -/
theorem alpha_hot_far {A K δ : ℝ} {m Ef ς : ℝ → ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hm0 : ∀ x ∈ Ioi (2 : ℝ), 0 ≤ m x) (hEf0 : ∀ x ∈ Ioi (2 : ℝ), 0 ≤ Ef x)
    (hEfb : ∀ x ∈ Ioi (2 : ℝ), Ef x * (1 + x) ≤ δ)
    (hςb : ∀ x ∈ Ioi (2 : ℝ), |ς x| ≤ A + K * (1 + x) ^ 5)
    (hint : IntegrableOn (fun x => m x * Ef x * ς x) (Ioi 2))
    (hmom : IntegrableOn (fun x => m x * (1 + x) ^ 4) (Ioi 2)) :
    |∫ x in Ioi 2, m x * Ef x * ς x| ≤ δ * (A + K) * ∫ x in Ioi 2, m x * (1 + x) ^ 4 := by
  calc |∫ x in Ioi 2, m x * Ef x * ς x| ≤ ∫ x in Ioi 2, |m x * Ef x * ς x| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x in Ioi 2, δ * (A + K) * (m x * (1 + x) ^ 4) := by
        refine setIntegral_mono_on hint.abs (hmom.const_mul _) measurableSet_Ioi fun x hx => ?_
        have hx2 : (2 : ℝ) < x := hx
        have hE := hEf0 x hx
        have hEb := hEfb x hx
        have h1 : (1 : ℝ) ≤ 1 + x := by linarith
        have hp4 : (1 : ℝ) ≤ (1 + x) ^ 4 := one_le_pow₀ h1
        have hEδ : Ef x ≤ δ := le_trans (le_mul_of_one_le_right hE h1) hEb
        have hδ0 : 0 ≤ δ := le_trans hE hEδ
        -- `Ef|ς| ≤ Aδ + Kδ(1+ξ)⁴ ≤ δ(A + K)(1+ξ)⁴`
        have h2 : Ef x * |ς x| ≤ Ef x * (A + K * (1 + x) ^ 5) :=
          mul_le_mul_of_nonneg_left (hςb x hx) hE
        have h3 : Ef x * (1 + x) ^ 5 ≤ δ * (1 + x) ^ 4 := by
          have e : Ef x * (1 + x) ^ 5 = Ef x * (1 + x) * (1 + x) ^ 4 := by ring
          rw [e]
          exact mul_le_mul_of_nonneg_right hEb (by positivity)
        have h4 : A * Ef x ≤ A * δ := mul_le_mul_of_nonneg_left hEδ hA
        have h5 : A * δ ≤ A * δ * (1 + x) ^ 4 := le_mul_of_one_le_right (mul_nonneg hA hδ0) hp4
        have h6 : K * (Ef x * (1 + x) ^ 5) ≤ K * (δ * (1 + x) ^ 4) :=
          mul_le_mul_of_nonneg_left h3 hK
        have h7 : Ef x * |ς x| ≤ δ * (A + K) * (1 + x) ^ 4 := by
          have e1 : Ef x * (A + K * (1 + x) ^ 5) = A * Ef x + K * (Ef x * (1 + x) ^ 5) := by ring
          have e2 : δ * (A + K) * (1 + x) ^ 4 = A * δ * (1 + x) ^ 4 + K * (δ * (1 + x) ^ 4) := by
            ring
          linarith
        rw [abs_mul, abs_mul, abs_of_nonneg (hm0 x hx), abs_of_nonneg hE]
        have h8 := mul_le_mul_of_nonneg_left h7 (hm0 x hx)
        have e3 : m x * Ef x * |ς x| = m x * (Ef x * |ς x|) := by ring
        have e4 : δ * (A + K) * (m x * (1 + x) ^ 4) = m x * (δ * (A + K) * (1 + x) ^ 4) := by ring
        linarith
    _ = δ * (A + K) * ∫ x in Ioi 2, m x * (1 + x) ^ 4 := integral_const_mul _ _

/-! ### Assembly and closing -/

/-- **Lemma `directv4:lem:alpha`, the split of `(G2)`.** If `S_c + S_I + S_h = λJ` (`(G2)` split
over `[0, ξ₋]`, `I` and `[ξ₊, ∞)`, `J = ∫_0^∞ mψ_v`), `|S_c| ≤ e_c`, `|S_h| ≤ e_h` and
`|S_I - νPm(1)(-Lα/2)| ≤ e_I`, then, since `Lν = 1`, `|½Pm(1)α + λJ| ≤ e_c + e_I + e_h`. -/
lemma alpha_split {Sc SI Sh lam J ec eI eh ν P m1 L α : ℝ} (hLν : L * ν = 1)
    (hG2 : Sc + SI + Sh = lam * J) (hc : |Sc| ≤ ec) (hh : |Sh| ≤ eh)
    (hI : |SI - ν * P * m1 * (-(L * α) / 2)| ≤ eI) :
    |1 / 2 * P * m1 * α + lam * J| ≤ ec + eI + eh := by
  have e : 1 / 2 * P * m1 * α + lam * J = Sc + Sh + (SI - ν * P * m1 * (-(L * α) / 2)) := by
    linear_combination (-1 : ℝ) * hG2 + (-(1 / 2) * P * m1 * α) * hLν
  rw [e]
  calc |Sc + Sh + (SI - ν * P * m1 * (-(L * α) / 2))|
      ≤ |Sc + Sh| + |SI - ν * P * m1 * (-(L * α) / 2)| := abs_add_le _ _
    _ ≤ |Sc| + |Sh| + |SI - ν * P * m1 * (-(L * α) / 2)| := by
        have := abs_add_le Sc Sh; linarith
    _ ≤ ec + eI + eh := by linarith

/-- **Lemma `directv4:lem:alpha`, closing.** If `B > 0`, `θ < 1` and `|Bα + X| ≤ θB|α| + R`,
then `|α| ≤ (|X| + R)/((1 - θ)B)`. With `B = ½Pm(1)`, `X = λ∫mψ_v` and the `|α|`-terms of the
error (which carry `N(a)P^{-1}`, `P^{-c₁M}` or `P^{-c_fM}`) in `θB|α|`, this gives
`|α| ≤ 2/(1-θ)·(|λ||∫mψ_v| + R)/(Pm(1))`, i.e. `(directv4:eq:alpha)` with `2 + o(1)`. -/
lemma alpha_absorb {B θ α X R : ℝ} (hB : 0 < B) (hθ1 : θ < 1)
    (h : |B * α + X| ≤ θ * B * |α| + R) : |α| ≤ (|X| + R) / ((1 - θ) * B) := by
  have hpos : 0 < (1 - θ) * B := mul_pos (by linarith) hB
  rw [le_div_iff₀ hpos]
  have h1 : |B * α| ≤ |B * α + X| + |X| := by
    have := abs_sub (B * α + X) X
    rwa [add_sub_cancel_right] at this
  rw [abs_mul, abs_of_pos hB] at h1
  linarith

/-- **`(directv4:eq:alpha)`.** If `Pm(1) > 0`, `θ < 1` and
`|½Pm(1)α + λJ| ≤ θ·½Pm(1)|α| + R` (the output of `alpha_split`, with the `|α|`-terms of the
error collected in `θ`), then `|α| ≤ 2(|λ||J| + R)/((1-θ)Pm(1))`; as `θ → 0` the factor is
`2 + o(1)`. -/
theorem alpha_bound {P m1 θ α lam J R : ℝ} (hPm : 0 < P * m1) (hθ1 : θ < 1)
    (h : |1 / 2 * P * m1 * α + lam * J| ≤ θ * (1 / 2 * P * m1) * |α| + R) :
    |α| ≤ 2 * (|lam| * |J| + R) / ((1 - θ) * (P * m1)) := by
  have hB : 0 < 1 / 2 * P * m1 := by linarith
  have h1 := alpha_absorb (B := 1 / 2 * P * m1) (X := lam * J) hB hθ1 h
  have e1 : (1 - θ) * (1 / 2 * P * m1) = (1 - θ) * (P * m1) / 2 := by ring
  rw [e1, div_div_eq_mul_div, abs_mul] at h1
  calc |α| ≤ (|lam| * |J| + R) * 2 / ((1 - θ) * (P * m1)) := h1
    _ = 2 * (|lam| * |J| + R) / ((1 - θ) * (P * m1)) := by ring

/-- **`|∫_0^∞ mψ_v| ≤ (∫_0^∞ m)^{1/2}(∫_0^∞ ψ_v²m)^{1/2}`** with `∫_0^∞ m = √(π/(a/2))/2`, the
paper's `|∫ mψ_v| ≤ Ca^{-1/4}‖ψ‖` used for the last assertion of Lemma `directv4:lem:alpha`. -/
theorem alpha_psiv_moment {a : ℝ} (ha : 0 < a) {ψv : ℝ → ℝ}
    (h1 : IntegrableOn (fun x => ψv x * gw a x) (Ioi 0))
    (h2 : IntegrableOn (fun x => ψv x ^ 2 * gw a x) (Ioi 0)) :
    |∫ x in Ioi 0, ψv x * gw a x| ≤
      √(√(π / (a / 2)) / 2) * √(∫ x in Ioi 0, ψv x ^ 2 * gw a x) := by
  have hgw : ∫ x in Ioi (0 : ℝ), gw a x = √(π / (a / 2)) / 2 := by
    rw [← integral_gaussian_Ioi]
    congr 1; funext x; unfold gw; congr 1; ring
  have hgwi : IntegrableOn (gw a) (Ioi 0) := integrableOn_gw ha
  have key : ∀ s : ℝ, s ^ 2 = 1 → s * ∫ x in Ioi 0, ψv x * gw a x ≤
      √(√(π / (a / 2)) / 2) * √(∫ x in Ioi 0, ψv x ^ 2 * gw a x) := by
    intro s hs
    have hAB : IntegrableOn (fun x => (s ^ 2 + 0 ^ 2) * gw a x) (Ioi 0) := hgwi.const_mul _
    have hCD : IntegrableOn (fun x => (ψv x ^ 2 + 0 ^ 2) * gw a x) (Ioi 0) := by
      have e : (fun x => (ψv x ^ 2 + 0 ^ 2) * gw a x) = fun x => ψv x ^ 2 * gw a x := by
        funext x; ring
      rw [e]; exact h2
    have hX : IntegrableOn (fun x => (s * ψv x + 0 * 0) * gw a x) (Ioi 0) := by
      have e : (fun x => (s * ψv x + 0 * 0) * gw a x) = fun x => s * (ψv x * gw a x) := by
        funext x; ring
      rw [e]; exact h1.const_mul s
    have h : ∫ x in Ioi 0, (s * ψv x + 0 * 0) * gw a x ≤
        √(∫ x in Ioi 0, (s ^ 2 + 0 ^ 2) * gw a x) *
          √(∫ x in Ioi 0, (ψv x ^ 2 + 0 ^ 2) * gw a x) :=
      pair_cs measurableSet_Ioi (fun x _ => (gw_pos a x).le) hAB hCD hX
    have e1 : (∫ x in Ioi (0 : ℝ), (s * ψv x + 0 * 0) * gw a x) =
        s * ∫ x in Ioi 0, ψv x * gw a x := by
      rw [← integral_const_mul]; congr 1; funext x; ring
    have e2 : (∫ x in Ioi (0 : ℝ), (s ^ 2 + 0 ^ 2) * gw a x) = ∫ x in Ioi 0, gw a x := by
      congr 1; funext x; rw [hs]; ring
    have e3 : (∫ x in Ioi (0 : ℝ), (ψv x ^ 2 + 0 ^ 2) * gw a x) =
        ∫ x in Ioi 0, ψv x ^ 2 * gw a x := by
      congr 1; funext x; ring
    rw [e1, e2, e3, hgw] at h
    exact h
  have k1 := key 1 (by norm_num)
  have k2 := key (-1) (by norm_num)
  rw [abs_le]
  constructor <;> linarith

end ThermoBlowup
