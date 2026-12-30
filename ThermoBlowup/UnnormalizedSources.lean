/-
# Unnormalized sources and the explicit profile scale (Corollary `mixedsourcev4:unnormalized`)

> **Corollary `mixedsourcev4:unnormalized`.** Under the same nearby-pair assumptions,
> `‖DM_i(t)‖_{X_s²} + ‖Dφ̇_i(t)‖_{X_s²} ≤ N(a_s)`, `‖DF_a(t)‖_{X_s²} + ‖DG(t)‖_{X_s²} +
> ‖Ḟ_a(t)‖_{X_s²} ≤ N(a_s)P_s`, `‖M_i(t)‖_{X_s²} ≤ N(a_s)`, `‖M_i(t)‖_{𝒢_s} ≤ N(a_s)√P_s`, also
> with polynomial weights. For every fixed `K`, `sup_{|η_s| ≤ K log P_s}|M_i(t)| ≤ N_K(a_s)` and
> `|ℓ_s M_i(t)| ≤ N(a_s)/P_s`; the same local statement holds for `φ_i(t)` and `φ̇_i(t)`. Replacing
> `P_b(t)` by `P_b(s)` in a normalized source changes the bounds by a fixed constant. For the
> constructed family the bounded-ratio assumption holds with `R = 4` when `|a_s - a_t| ≤ 1` and
> both profiles are sufficiently large.

The proof multiplies the transferred bounds by the normalization factors (`unnormalized_bound`),
transfers local values through the strip inclusion of Lemma `mixedsourcev4:cuts`
(`strip_value_transfer`), and uses the explicit scale
`P_b(a) = 2ae^{a/2}∫₀¹e^{-ay²/2}dy` (`pstar a`). We prove `P_b(a) = √(2πa)e^{a/2}(1 + o(1))`
(`pstar_asymp`), that `P_b` is increasing, and `P_b(a_s) ≤ 2e^{1/2}P_b(a_t)` for
`|a_s - a_t| ≤ 1`; with `P/P_b → 1` (as the hypothesis `|P_j - P_b(a_j)| ≤ P_b(a_j)/12`) this
gives the ratio bound `4` (`profile_ratio_four`). The pin estimate `|ℓ_s M_i(t)| ≤ N(a_s)/P_s`
needs the pin functional and is not formalized.
-/
import ThermoBlowup.TimeSeparation
import ThermoBlowup.PreparedTransfer
import Mathlib.Analysis.Complex.ExponentialBounds

open Real Set Filter MeasureTheory Topology

namespace ThermoBlowup

/-! ### Rescaling and local values -/

lemma weighted_norm_smul (c : ℝ) (s : Set ℝ) (f w : ℝ → ℝ) :
    √(∫ x in s, (c * f x) ^ 2 * w x) = |c| * √(∫ x in s, f x ^ 2 * w x) := by
  have e : (fun x => (c * f x) ^ 2 * w x) = fun x => c ^ 2 * (f x ^ 2 * w x) :=
    funext fun x => by ring
  rw [e, integral_const_mul, sqrt_mul (sq_nonneg c), sqrt_sq_eq_abs]

/-- **Corollary `mixedsourcev4:unnormalized`, the rescaling.** If the normalized source `g`
satisfies `‖g‖ ≤ N P^{-α}` and `f = c g` with `|c| ≤ K P^β`, then `‖f‖ ≤ K N P^{β-α}`. -/
theorem unnormalized_bound {c K N P α β : ℝ} {s : Set ℝ} {g w : ℝ → ℝ} (hP : 0 < P)
    (hg : √(∫ x in s, g x ^ 2 * w x) ≤ N * P ^ (-α)) (hc : |c| ≤ K * P ^ β) :
    √(∫ x in s, (c * g x) ^ 2 * w x) ≤ K * N * P ^ (β - α) := by
  rw [weighted_norm_smul]
  have hK : 0 ≤ K * P ^ β := (abs_nonneg c).trans hc
  calc |c| * √(∫ x in s, g x ^ 2 * w x) ≤ K * P ^ β * (N * P ^ (-α)) :=
        mul_le_mul hc hg (sqrt_nonneg _) hK
    _ = K * N * (P ^ β * P ^ (-α)) := by ring
    _ = K * N * P ^ (β - α) := by rw [← rpow_add hP, ← sub_eq_add_neg]

/-- **Corollary `mixedsourcev4:unnormalized`, local values.** A bound on every logarithmic strip
`{|η_t| ≤ K' log P_t}` of profile `t` gives the same bound on the strip `{|η_s| ≤ K log P_s}` of a
nearby profile `s`, with `K' = 2RK + (R+1)|c₀| + 1`. -/
theorem strip_value_transfer {R c₀ Ps Pt K B : ℝ} {f : ℝ → ℝ} (hR : 1 ≤ R) (hK : 0 < K)
    (hPs : 0 < Ps) (hPt : 0 < Pt) (hn1 : Ps / Pt ≤ R) (hn2 : Pt / Ps ≤ R)
    (hls : max 1 (log R) ≤ log Ps) (hlt : max 1 (log R) ≤ log Pt)
    (hloc : ∀ x, |etaCoord c₀ Pt x| ≤ (2 * R * K + (R + 1) * |c₀| + 1) * log Pt → |f x| ≤ B) :
    ∀ x, |etaCoord c₀ Ps x| ≤ K * log Ps → |f x| ≤ B := by
  intro x hx
  have h := (log_cutoffs (Kin := 1) (Kout := 4 * R * (1 + |c₀| + 1)) hR one_pos le_rfl hPs hPt
    hn1 hn2 hls hlt).2 K hK x hx
  exact hloc x h

/-! ### The explicit scale `P_b(a) = 2ae^{a/2}∫₀¹e^{-ay²/2}dy` -/

/-- `G(r) = ∫₀^r e^{-z²/2} dz`. -/
noncomputable def gaussG (r : ℝ) : ℝ := ∫ z in (0 : ℝ)..r, exp (-z ^ 2 / 2)

lemma gaussG_mono {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) : gaussG r₁ ≤ gaussG r₂ := by
  unfold gaussG
  have hc : Continuous fun z : ℝ => exp (-z ^ 2 / 2) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 r₁)
    (hc.intervalIntegrable r₁ r₂)]
  have : 0 ≤ ∫ z in r₁..r₂, exp (-z ^ 2 / 2) :=
    intervalIntegral.integral_nonneg h fun _ _ => (exp_pos _).le
  linarith

lemma gaussG_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ gaussG r :=
  intervalIntegral.integral_nonneg hr fun _ _ => (exp_pos _).le

/-- The substitution `z = √a y`: `∫₀¹ e^{-ay²/2} dy = G(√a)/√a`. -/
lemma gaussI_eq_gaussG {a : ℝ} (ha : 0 < a) : gaussI a = (√a)⁻¹ * gaussG (√a) := by
  have hs : √a ≠ 0 := (sqrt_pos.mpr ha).ne'
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun z : ℝ => exp (-z ^ 2 / 2)) hs
  simp only [mul_zero, mul_one, smul_eq_mul] at h
  unfold gaussI gaussG
  rw [← h]
  congr 1
  funext y
  rw [mul_pow, sq_sqrt ha.le]

/-- `P_b(a) = 2√a e^{a/2} G(√a)`. -/
lemma pstar_eq {a : ℝ} (ha : 0 < a) : pstar a = 2 * √a * exp (a / 2) * gaussG (√a) := by
  unfold pstar
  rw [gaussI_eq_gaussG ha]
  calc 2 * a * exp (a / 2) * ((√a)⁻¹ * gaussG (√a))
      = 2 * (a / √a) * exp (a / 2) * gaussG (√a) := by ring
    _ = 2 * √a * exp (a / 2) * gaussG (√a) := by rw [div_sqrt]

/-- `P_b` is increasing on `(0, ∞)`. -/
lemma pstar_mono {v A : ℝ} (hv : 0 < v) (hvA : v ≤ A) : pstar v ≤ pstar A := by
  have hA : 0 < A := lt_of_lt_of_le hv hvA
  rw [pstar_eq hv, pstar_eq hA]
  have h1 : √v ≤ √A := sqrt_le_sqrt hvA
  have h2 : exp (v / 2) ≤ exp (A / 2) := exp_le_exp.mpr (by linarith)
  have h3 : gaussG (√v) ≤ gaussG (√A) := gaussG_mono h1
  have h4 : 0 ≤ gaussG (√v) := gaussG_nonneg (sqrt_nonneg _)
  have h5 : 2 * √v * exp (v / 2) ≤ 2 * √A * exp (A / 2) :=
    mul_le_mul (by linarith) h2 (exp_pos _).le (by positivity)
  exact mul_le_mul h5 h3 h4 (by positivity)

/-- `P_b(a_s) ≤ 2e^{1/2} P_b(a_t)` whenever `a_s, a_t ≥ 1` and `|a_s - a_t| ≤ 1`. -/
lemma pstar_ratio_symm {as at' : ℝ} (has : 1 ≤ as) (hat : 1 ≤ at') (hdiff : |as - at'| ≤ 1) :
    pstar as ≤ 2 * exp (1 / 2) * pstar at' := by
  rcases le_total at' as with h | h
  · exact pstar_ratio hat h (by linarith [(abs_le.mp hdiff).2])
  · have hp := (pstar_pos (by linarith : (0 : ℝ) < at')).le
    have he : 1 ≤ 2 * exp (1 / 2) := by
      have := add_one_le_exp (1 / 2 : ℝ); linarith
    calc pstar as ≤ pstar at' := pstar_mono (by linarith) h
      _ ≤ 2 * exp (1 / 2) * pstar at' := le_mul_of_one_le_left hp he

/-- **`P_b(a) = √(2πa)e^{a/2}(1 + o(1))`.** -/
theorem pstar_asymp :
    Tendsto (fun a => pstar a / (√(2 * π * a) * exp (a / 2))) atTop (𝓝 1) := by
  have hf : IntegrableOn (fun z : ℝ => exp (-z ^ 2 / 2)) (Ioi 0) := by
    have := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn (s := Ioi 0)
    refine this.congr_fun (fun z _ => ?_) measurableSet_Ioi
    simp only; congr 1; ring
  have hval : ∫ z in Ioi (0 : ℝ), exp (-z ^ 2 / 2) = √(2 * π) / 2 := by
    have := integral_gaussian_Ioi (1 / 2)
    rw [show π / (1 / 2) = 2 * π by ring] at this
    rw [← this]
    congr 1; funext z; congr 1; ring
  have hG : Tendsto gaussG atTop (𝓝 (√(2 * π) / 2)) := by
    have := intervalIntegral_tendsto_integral_Ioi 0 hf tendsto_id
    rw [hval] at this
    exact this
  have hG' : Tendsto (fun a => 2 * gaussG (√a) / √(2 * π)) atTop
      (𝓝 (2 * (√(2 * π) / 2) / √(2 * π))) :=
    ((hG.comp tendsto_sqrt_atTop).const_mul 2).div_const _
  have hpi : 0 < √(2 * π) := sqrt_pos.mpr (by positivity)
  rw [show 2 * (√(2 * π) / 2) / √(2 * π) = 1 by field_simp] at hG'
  refine hG'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with a ha
  rw [pstar_eq ha, sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π)]
  have hsa : 0 < √a := sqrt_pos.mpr ha
  field_simp

/-- One direction of the ratio bound. -/
lemma profile_ratio_le_four {as at' Ps Pt : ℝ} (has : 1 ≤ as) (hat : 1 ≤ at')
    (hdiff : |as - at'| ≤ 1) (hs : |Ps - pstar as| ≤ pstar as / 12)
    (ht : |Pt - pstar at'| ≤ pstar at' / 12) : Ps / Pt ≤ 4 := by
  have hpt := pstar_pos (by linarith : (0 : ℝ) < at')
  have hps := pstar_pos (by linarith : (0 : ℝ) < as)
  have hr := pstar_ratio_symm has hat hdiff
  have hPs : Ps ≤ 13 / 12 * pstar as := by have := (abs_le.mp hs).2; linarith
  have hPt : 11 / 12 * pstar at' ≤ Pt := by have := (abs_le.mp ht).1; linarith
  have hPt0 : 0 < Pt := by linarith
  have he : exp (1 / 2) < 1.69 := by
    have h1 : exp (1 / 2) ^ 2 = exp 1 := by rw [← exp_nat_mul]; norm_num
    nlinarith [exp_pos (1 / 2 : ℝ), exp_one_lt_d9]
  rw [div_le_iff₀ hPt0]
  have h2 : 2 * exp (1 / 2) * pstar at' ≤ 2 * 1.69 * pstar at' :=
    mul_le_mul_of_nonneg_right (by linarith) hpt.le
  nlinarith

/-- **Corollary `mixedsourcev4:unnormalized`, the bounded ratio.** If `a_s, a_t ≥ 1`,
`|a_s - a_t| ≤ 1` and each scale is within relative error `1/12` of `P_b` (true for sufficiently
large profiles, as `P/P_b → 1`), then `R^{-1} ≤ P_s/P_t ≤ R` with `R = 4`. -/
theorem profile_ratio_four {as at' Ps Pt : ℝ} (has : 1 ≤ as) (hat : 1 ≤ at')
    (hdiff : |as - at'| ≤ 1) (hs : |Ps - pstar as| ≤ pstar as / 12)
    (ht : |Pt - pstar at'| ≤ pstar at' / 12) : Ps / Pt ≤ 4 ∧ Pt / Ps ≤ 4 :=
  ⟨profile_ratio_le_four has hat hdiff hs ht,
    profile_ratio_le_four hat has (by rwa [abs_sub_comm]) ht hs⟩

end ThermoBlowup
