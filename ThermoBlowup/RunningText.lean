import ThermoBlowup.RemainingTime
import ThermoBlowup.SemigroupReal2
import ThermoBlowup.InnerFundamental
import ThermoBlowup.ColdDepthFacts
import ThermoBlowup.DynV1

/-!
# Claims in the running text of the paper

Most of the running text of the paper fixes notation. The statements that it asserts between the numbered results, and that no
other module contains, are proved here.

* `time_to_blowup` (introduction, paragraph "Time to blowup"): `d log β/ds ≍ (log β)β^{-p}` and
  `0 < dτ/dβ ≤ Cβ^{p+1} log β e^{-cβ^p}`; `hasDerivAt_clock` identifies the quotient with the derivative of the physical time
  as a function of `β`.
* `endpoint_time_factor` (Section `foundationv3:endpoints`): the exact identity
  `P_-^sΦ_t = (λ_t − B_s)^{-1}P_-^s(B_t − B_s)Φ_t` and the factor `τ` in the stable response at elapsed time `τ`.
* `inner_slope_facts` (before `(uc8:half)`): the elementary facts about `h = −ϑ′`.
* `strips_in_both_scales` (item (K4) in Section `rc9:data`): the strips and cuts in the scales `P_m = (2max E/ν)^{1/2}` and `P_b`.
* `two_cuts_needed` (after (K4)): the example showing that the input and the output cut of the prepared norm must differ.
-/

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup.RunningText

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Terminal

/-! ### Time to blowup -/

/-- A function `T` with `T(b(t)) = u(t)` has the derivative `u'/b'` at `b(s)` if `b` is strictly increasing near `s`. -/
lemma hasDerivAt_of_param {b u T : ℝ → ℝ} {s b' u' : ℝ} {S : Set ℝ} (hS : S ∈ 𝓝 s)
    (hmono : StrictMonoOn b S) (hcont : ContinuousOn b S) (hb : HasDerivAt b b' s) (hu : HasDerivAt u u' s) (hb' : b' ≠ 0)
    (hT : ∀ t ∈ S, T (b t) = u t) : HasDerivAt T (u' / b') (b s) := by
  have hsS : s ∈ S := mem_of_mem_nhds hS
  -- `b` maps neighbourhoods of `s` to neighbourhoods of `b s`
  have hmap : 𝓝 (b s) ≤ map b (𝓝 s) := by
    intro U hU
    rw [mem_map] at hU
    obtain ⟨l, r, hlr, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hU hS)
    obtain ⟨t₁, h1, h1'⟩ := exists_between hlr.1
    obtain ⟨t₂, h2, h2'⟩ := exists_between hlr.2
    have hI : Icc t₁ t₂ ⊆ b ⁻¹' U ∩ S := fun t ht => hsub ⟨h1.trans_le ht.1, ht.2.trans_lt h2'⟩
    have m1 : t₁ ∈ S := (hI ⟨le_rfl, (h1'.trans h2).le⟩).2
    have m2 : t₂ ∈ S := (hI ⟨(h1'.trans h2).le, le_rfl⟩).2
    have hiv := intermediate_value_Icc (h1'.trans h2).le (hcont.mono fun t ht => (hI ht).2)
    refine Filter.mem_of_superset (Icc_mem_nhds (hmono m1 hsS h1') (hmono hsS m2 h2)) fun y hy => ?_
    obtain ⟨t, ht, rfl⟩ := hiv hy
    exact (hI ht).1
  have hlin : HasDerivAt (fun t => u t - u' / b' * b t) 0 s :=
    (hu.sub (hb.const_mul (u' / b'))).congr_deriv (by rw [div_mul_cancel₀ _ hb']; ring)
  have h1 := hlin.isLittleO
  have h2 : (fun t => t - s) =O[𝓝 s] fun t => b t - b s := by
    have hb0 : 0 < |b'| := abs_pos.mpr hb'
    refine Asymptotics.IsBigO.of_bound (2 / |b'|) ?_
    filter_upwards [(hasDerivAt_iff_isLittleO.mp hb).def (half_pos hb0)] with t ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul] at ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, div_mul_eq_mul_div, le_div_iff₀ hb0]
    have h4 : |(t - s) * b'| ≤ |b t - b s| + |b t - b s - (t - s) * b'| := by
      have := abs_sub (b t - b s) (b t - b s - (t - s) * b')
      rwa [sub_sub_cancel] at this
    rw [abs_mul] at h4
    linarith
  have h3 := h1.trans_isBigO h2
  rw [hasDerivAt_iff_isLittleO]
  refine Asymptotics.IsLittleO.mono ?_ hmap
  rw [Asymptotics.isLittleO_map]
  refine (h3.congr' ?_ (Eventually.of_forall fun t => rfl))
  filter_upwards [hS] with t ht
  simp only [Function.comp, smul_eq_mul, mul_zero, sub_zero]
  rw [hT t ht, hT s hsS]
  ring

/-- **Time to blowup** (introduction): for `0 < K_- ≤ K_+` there are `c, C > 0` such that for every chart trajectory with
`K(s_0) ∈ [K_-, K_+]` and all times with `β(s) ≥ β_*`, with `e = d log β/ds` and `p = ρ/(ρ − 1)`:
`c(log β)β^{-p} ≤ e ≤ C(log β)β^{-p}` and `0 < dτ/dβ ≤ Cβ^{p+1} log β e^{-cβ^p}`, where `dτ/dβ = λ²/(βe)`,
`λ² = Ae^{𝒲 − B}` (see `hasDerivAt_clock`). -/
theorem time_to_blowup {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {ρ : ℕ} (hρ : 2 ≤ ρ) {Km Kp : ℝ} (hKm : 0 < Km) (hKmp : Km ≤ Kp) :
    ∃ c C β₀ : ℝ, 0 < c ∧ 0 < C ∧ ∀ {β K A a μ τ : ℝ → ℝ} {K₀ : ℝ}, TChart ρ β K A a μ τ K₀ → Km ≤ K₀ → K₀ ≤ Kp →
      (∀ s, a s = refA ν (β s)) → ∀ s ≥ 0, β₀ ≤ β s →
        c * (Real.log (β s) * β s ^ (-pExp ρ)) ≤ te ρ β K A a μ s ∧
        te ρ β K A a μ s ≤ C * (Real.log (β s) * β s ^ (-pExp ρ)) ∧
        0 < A s * Real.exp (tL ρ β K s) / (β s * te ρ β K A a μ s) ∧
        A s * Real.exp (tL ρ β K s) / (β s * te ρ β K A a μ s) ≤
          C * (β s ^ (pExp ρ + 1) * Real.log (β s) * Real.exp (-(c * β s ^ pExp ρ))) := by
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hKp : 0 < Kp := by linarith
  obtain ⟨p, hp⟩ : ∃ p, p = pExp (ρ : ℝ) := ⟨_, rfl⟩
  have hp1 : 1 < p := by rw [hp]; exact one_lt_pExp (by linarith)
  have hp0 : 0 < p := by linarith
  obtain ⟨β₁, h1⟩ := eventually_atTop.mp (ev_scales hν)
  -- the constants
  obtain ⟨k₁, hk₁⟩ : ∃ k, k = (ρ * (Km / 2)) ^ p := ⟨_, rfl⟩
  obtain ⟨k₂, hk₂⟩ : ∃ k, k = (ρ * Kp) ^ p := ⟨_, rfl⟩
  have hk₁0 : 0 < k₁ := by rw [hk₁]; positivity
  have hk₂0 : 0 < k₂ := by rw [hk₂]; positivity
  obtain ⟨c₁, hc₁⟩ : ∃ c, c = k₁ / (2 * p) := ⟨_, rfl⟩
  have hc₁0 : 0 < c₁ := by rw [hc₁]; positivity
  refine ⟨min c₁ k₂⁻¹, max (24 * k₂ / p) (2 / c₁), β₁, lt_min hc₁0 (inv_pos.mpr hk₂0),
    lt_max_of_lt_right (by positivity), fun {β K A a μ τ K₀} h hK1 hK2 ha s hs hβ => ?_⟩
  obtain ⟨b1, b2, b3, b4, -⟩ := h1 (β s) hβ
  rw [← ha] at b3 b4
  rw [← hp]
  obtain ⟨b, hb⟩ : ∃ b, b = β s := ⟨_, rfl⟩
  rw [← hb] at b1 b2 b3 b4 ⊢
  have hb0 : 0 < b := by linarith
  have hl0 : 0 < Real.log b := by linarith
  have hKs := h.K0 hs
  obtain ⟨kb1, kb2⟩ := h.ch.K_bounds s hs
  obtain ⟨A1, A2⟩ := h.ch.A_bounds s hs
  have hA0 := h.A0 hs
  have ha1 := h.a1 hs
  -- `B = b^p/(ρK)^p`
  obtain ⟨B, hB⟩ : ∃ B, B = tB ρ β K s := ⟨_, rfl⟩
  have hBe : B = b ^ p / (ρ * K s) ^ p := by
    rw [hB, hb, hp]; exact Real.div_rpow (h.beta0 hs).le (by positivity) _
  have hbp : 0 < b ^ p := Real.rpow_pos_of_pos hb0 p
  have hk1 : k₁ ≤ (ρ * K s) ^ p := by
    rw [hk₁]; exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hρ0.le) hp0.le
  have hk2 : (ρ * K s) ^ p ≤ k₂ := by
    rw [hk₂]; exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hρ0.le) hp0.le
  have hkK : 0 < (ρ * K s) ^ p := Real.rpow_pos_of_pos (by positivity) p
  have hB0 : 0 < B := by rw [hBe]; positivity
  have hneg : b ^ (-p) = (b ^ p)⁻¹ := Real.rpow_neg hb0.le p
  -- the speed
  have hsp := chart_speed_bounds hA0 (by linarith : 0 < a s) (mul_pos hp0 hB0) (h.ch.μ_nonneg s hs)
    (by rw [hB, hp]; exact h.ch.small_μ s hs) (calWdot_pos (h.beta1 hs)).le (by rw [hB, hp]; exact h.ch.small_W s hs)
  have hte : te ρ β K A a μ s = chartSpeed (A s) (a s) (p * B) (μ s) (calWdot (β s)) := by rw [hB, hp]; rfl
  rw [← hte] at hsp
  obtain ⟨e, he⟩ : ∃ e, e = te ρ β K A a μ s := ⟨_, rfl⟩
  rw [← he] at hsp ⊢
  have hpB : p * B = p * b ^ p / (ρ * K s) ^ p := by rw [hBe]; ring
  have e1 : c₁ * (Real.log b * b ^ (-p)) ≤ e := by
    refine le_trans ?_ hsp.1
    rw [hneg, hpB, hc₁, le_div_iff₀ (by positivity)]
    have h2 : k₁ / (2 * p) * (Real.log b * (b ^ p)⁻¹) * (p * b ^ p / (ρ * K s) ^ p) =
        1 / 2 * Real.log b * (k₁ / (ρ * K s) ^ p) := by field_simp
    rw [h2]
    have h3 : k₁ / (ρ * K s) ^ p ≤ 1 := (div_le_one hkK).mpr hk1
    calc _ ≤ 1 / 2 * Real.log b * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ A s * a s := by rw [mul_one]; exact mul_le_mul A1 b3 hl0.le hA0.le
  have e2 : e ≤ 24 * k₂ / p * (Real.log b * b ^ (-p)) := by
    refine hsp.2.trans ?_
    rw [hneg, hpB, div_le_iff₀ (by positivity)]
    have h2 : 24 * k₂ / p * (Real.log b * (b ^ p)⁻¹) * (p * b ^ p / (ρ * K s) ^ p) =
        24 * Real.log b * (k₂ / (ρ * K s) ^ p) := by field_simp
    rw [h2]
    have h3 : 1 ≤ k₂ / (ρ * K s) ^ p := (one_le_div hkK).mpr hk2
    calc 4 * A s * a s ≤ 4 * 2 * (3 * Real.log b) :=
          mul_le_mul (mul_le_mul_of_nonneg_left A2 (by norm_num)) b4 (by linarith) (by norm_num)
      _ = 24 * Real.log b * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hLp : 0 < Real.log b * b ^ (-p) := by positivity
  have he0 : 0 < e := lt_of_lt_of_le (mul_pos hc₁0 hLp) e1
  refine ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hLp.le).trans e1,
    e2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hLp.le), by positivity, ?_⟩
  -- the clock
  have hLe : Real.exp (tL ρ β K s) = b ^ 2 * Real.log b ^ 2 * Real.exp (-B) := by
    have h2 : tL ρ β K s = 2 * Real.log b + 2 * Real.log (Real.log b) + -B := by
      rw [hB, hb]; unfold tL calW; ring
    rw [h2, Real.exp_add, Real.exp_add]
    congr 2
    · rw [show 2 * Real.log b = ((2 : ℕ) : ℝ) * Real.log b by norm_num, Real.exp_nat_mul, Real.exp_log hb0]
    · rw [show 2 * Real.log (Real.log b) = ((2 : ℕ) : ℝ) * Real.log (Real.log b) by norm_num, Real.exp_nat_mul,
        Real.exp_log hl0]
  have hBl : min c₁ k₂⁻¹ * b ^ p ≤ B := by
    rw [hBe, div_eq_mul_inv, mul_comm]
    refine mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ?_) hbp.le
    exact inv_anti₀ hkK hk2
  have hexp : Real.exp (-B) ≤ Real.exp (-(min c₁ k₂⁻¹ * b ^ p)) := Real.exp_le_exp.mpr (by linarith)
  rw [hLe, div_le_iff₀ (by positivity)]
  have hadd : b ^ (p + 1) = b ^ p * b := by rw [Real.rpow_add hb0, Real.rpow_one]
  have h5 : c₁ * (Real.log b * b ^ (-p)) * (2 / c₁ * (b ^ (p + 1) * Real.log b)) = 2 * (b * Real.log b ^ 2) := by
    rw [hneg, hadd]; field_simp
  have h6 : 2 * (b * Real.log b ^ 2) ≤ e * (max (24 * k₂ / p) (2 / c₁) * (b ^ (p + 1) * Real.log b)) := by
    rw [← h5]
    exact mul_le_mul e1 (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity) he0.le
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp (-(min c₁ k₂⁻¹ * b ^ p)) := ⟨_, rfl⟩
  rw [← hX] at hexp ⊢
  have hX0 : 0 < X := by rw [hX]; exact Real.exp_pos _
  calc A s * (b ^ 2 * Real.log b ^ 2 * Real.exp (-B)) ≤ 2 * (b ^ 2 * Real.log b ^ 2 * X) :=
        mul_le_mul A2 (mul_le_mul_of_nonneg_left hexp (by positivity)) (by positivity) zero_le_two
    _ = 2 * (b * Real.log b ^ 2) * (b * X) := by ring
    _ ≤ e * (max (24 * k₂ / p) (2 / c₁) * (b ^ (p + 1) * Real.log b)) * (b * X) :=
        mul_le_mul_of_nonneg_right h6 (by positivity)
    _ = _ := by ring

/-- The physical time as a function of `β`: if `T(β(s)) = τ(s)` for all `s ≥ 0`, then `T'(β(s)) = λ²/(βe)`. -/
theorem hasDerivAt_clock {ρ : ℕ} {β K A a μ τ : ℝ → ℝ} {K₀ : ℝ} (h : TChart ρ β K A a μ τ K₀) {T : ℝ → ℝ}
    (hT : ∀ s ≥ 0, T (β s) = τ s) {s : ℝ} (hs : 0 < s) :
    HasDerivAt T (A s * Real.exp (tL ρ β K s) / (β s * te ρ β K A a μ s)) (β s) :=
  hasDerivAt_of_param (Ici_mem_nhds hs) h.ch.strictMonoOn_beta h.ch.cont_β (h.ch.deriv_β s hs)
    (h.hasDerivAt_tau hs) (mul_pos (h.beta0 hs.le) (h.e0 hs.le)).ne' fun t ht => hT t ht

/-! ### The time factor in endpoint comparisons (Section `foundationv3:endpoints`) -/

open ThermoBlowup.Sectorial ThermoBlowup.SemigroupReal in
/-- **Section `foundationv3:endpoints`**: let `B_s = T` be the frozen generator, `P_-^s = 1 − Π` its stable projection (the
spectrum outside the Riesz disc lies in `Re z ≤ −c`), and let `Φ` be an eigenvector of another operator, `B_tΦ = λΦ`, with
`λ > −c` (in the paper `λ > 0`). Then `P_-^sΦ = (λ − B_s)^{-1}P_-^s(B_t − B_s)Φ`, where the inverse is taken on the stable
subspace (`reducedRes`); and if `(B_t − B_s)Φ = τH` with `τ ≥ 0`, the stable response at the elapsed time `τ` is
`e^{τB_s}P_-^sΦ = τ∫_0^∞ e^{−λu}e^{(τ+u)B_s}P_-^sH du`. -/
theorem endpoint_time_factor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {D : Submodule ℂ E}
    {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E} {ω θ M : ℝ} (hS : IsSectorial T U R ω θ M) {c₀ : ℂ} {r₀ c lam τ : ℝ}
    (hr₀ : 0 < r₀) (hcirc : Metric.sphere c₀ r₀ ⊆ U) (hspec : ∀ z : ℂ, -c < z.re → r₀ < dist z c₀ → z ∈ U)
    (hlam : -c < lam) (hτ : 0 ≤ τ) (Φ : D) (BtΦ H : E) (hΦ : BtΦ = (lam : ℂ) • (Φ : E)) :
    (1 - rieszP R c₀ r₀) (Φ : E) = reducedRes R c₀ r₀ (lam : ℂ) ((1 - rieszP R c₀ r₀) (BtΦ - T Φ)) ∧
    (BtΦ - T Φ = τ • H → semigroup R ω θ τ ((1 - rieszP R c₀ r₀) (Φ : E)) =
      τ • ∫ u in Ioi (0 : ℝ), Real.exp (-(lam * u)) • semigroup R ω θ (τ + u) ((1 - rieszP R c₀ r₀) H)) := by
  have hre : -c < ((lam : ℝ) : ℂ).re := by simpa using hlam
  constructor
  · have h1 := trick_semigroup_of_riesz hS hr₀ hcirc hspec hlam le_rfl Φ
    rw [semigroup_zero, ← hΦ] at h1
    have h2 := laplace_subspace_complex hS hr₀ hcirc hspec hre (BtΦ - T Φ)
    have hdisc : ((lam : ℝ) : ℂ) ∈ U ∪ Metric.ball c₀ r₀ := by
      rcases lt_trichotomy (dist ((lam : ℝ) : ℂ) c₀) r₀ with hlt | heq | hgt
      · exact Or.inr (Metric.mem_ball.mpr hlt)
      · exact Or.inl (hcirc (Metric.mem_sphere.mpr heq))
      · exact Or.inl (hspec _ hre hgt)
    have h3 : reducedRes R c₀ r₀ (lam : ℂ) ((1 - rieszP R c₀ r₀) (BtΦ - T Φ)) = reducedRes R c₀ r₀ (lam : ℂ) (BtΦ - T Φ) := by
      have h4 := congrArg (fun A : E →L[ℂ] E => A (BtΦ - T Φ)) (reducedRes_mul_rieszP hS hr₀ hcirc hdisc)
      have h5 : reducedRes R c₀ r₀ (lam : ℂ) (rieszP R c₀ r₀ (BtΦ - T Φ)) = 0 := h4
      show reducedRes R c₀ r₀ (lam : ℂ) ((BtΦ - T Φ) - rieszP R c₀ r₀ (BtΦ - T Φ)) = _
      rw [map_sub, h5, sub_zero]
    rw [h3, ← h2]
    refine Eq.trans ?_ (h1.trans ?_)
    · rfl
    · refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      show Real.exp (-(lam * u)) • semigroup R ω θ (0 + u) _ = Complex.exp (-((lam : ℂ) * (u : ℂ))) • semigroup R ω θ u _
      rw [zero_add]
      have e : Complex.exp (-((lam : ℂ) * (u : ℂ))) = ((Real.exp (-(lam * u)) : ℝ) : ℂ) := by push_cast; rfl
      rw [e, Complex.coe_smul]
  · intro hH
    have h1 := trick_semigroup_of_riesz hS hr₀ hcirc hspec hlam hτ Φ
    rw [← hΦ, hH] at h1
    rw [h1, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    show Real.exp (-(lam * u)) • semigroup R ω θ (τ + u) ((1 - rieszP R c₀ r₀) (τ • H)) =
      τ • Real.exp (-(lam * u)) • semigroup R ω θ (τ + u) ((1 - rieszP R c₀ r₀) H)
    have e : τ • H = ((τ : ℝ) : ℂ) • H := (Complex.coe_smul τ H).symm
    rw [e, map_smul, map_smul, Complex.coe_smul, smul_comm]

/-! ### The slope of the scalar inner profile -/

/-- **Elementary facts about `h = −ϑ′`** (stated before `(uc8:half)` and used in the proofs of `(prelowv4:translation)` and
`(centralpinv4:translation)`): `h > 0` is strictly decreasing with `h′ = −qϑ < 0`, `h(−∞) = 1`, `ϑ ≤ 4(1 + |η|)`, and for
`η ≥ 0`: `e^{−η/√2}/3 ≤ h ≤ 2e^{−η/√2}`, `|h′| ≤ 3h`, `∫_η^∞h ≤ 3h(η)`, `h(η)∫_0^ηh^{−1} ≤ 16`, and
`h(η)h(Z)∫_0^ηh^{−2} ≤ 16` for `Z ≥ η`. -/
theorem inner_slope_facts :
    StrictAnti (fun η => -fundY1 η) ∧ (∀ η, 0 < -fundY1 η ∧ HasDerivAt (fun s => -fundY1 s) (-(innerQ η * innerTheta η)) η) ∧
    Tendsto (fun η => -fundY1 η) atBot (𝓝 1) ∧ (∀ η, innerTheta η ≤ 4 * (1 + |η|)) ∧
    ∀ η : ℝ, 0 ≤ η →
      exp (-(η / √2)) / 3 ≤ -fundY1 η ∧ -fundY1 η ≤ 2 * exp (-(η / √2)) ∧ innerQ η * innerTheta η ≤ 3 * -fundY1 η ∧
      IntegrableOn (fun s => -fundY1 s) (Ioi η) ∧ ∫ s in Ioi η, -fundY1 s ≤ 3 * -fundY1 η ∧
      -fundY1 η * ∫ s in (0 : ℝ)..η, (-fundY1 s)⁻¹ ≤ 16 ∧
      ∀ Z, η ≤ Z → -fundY1 η * -fundY1 Z * ∫ s in (0 : ℝ)..η, ((-fundY1 s) ^ 2)⁻¹ ≤ 16 := by
  have hpos : ∀ η, 0 < -fundY1 η := fun η => neg_pos.mpr (fundY1_neg η)
  have hq : ∀ η, fundY1' η = innerQ η * innerTheta η := fun η => by unfold fundY1' innerQ; ring
  have hder : ∀ η, HasDerivAt (fun s => -fundY1 s) (-(innerQ η * innerTheta η)) η := fun η => by
    have := (hasDerivAt_fundY1 η).neg
    rwa [hq] at this
  have hqpos : ∀ η, 0 < innerQ η * innerTheta η := fun η => by
    have := innerTheta_pos η
    unfold innerQ; positivity
  have hanti : StrictAnti (fun η => -fundY1 η) :=
    strictAnti_of_hasDerivAt_neg (f' := fun η => -(innerQ η * innerTheta η)) hder fun η => neg_neg_of_pos (hqpos η)
  have hs2 : (0 : ℝ) < √2 := by positivity
  have hs2sq : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have hs2le : √2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have he1 : exp 1 ≤ 2.72 := by have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
  -- `ϑ/3 ≤ h ≤ ϑ` for `η ≥ 0`
  have hlow : ∀ η, 0 ≤ η → innerTheta η / 3 ≤ -fundY1 η := by
    intro η hη
    have h1 := innerF_ge_sq_div (innerTheta_pos η).le (innerTheta_le_one hη)
    have h2 : (innerTheta η / 3) ^ 2 ≤ innerF (innerTheta η) := by
      refine le_trans ?_ h1
      rw [div_pow, div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [sq_nonneg (innerTheta η)]
    unfold fundY1
    rw [neg_neg]
    exact Real.le_sqrt_of_sq_le h2
  have hupp : ∀ η, -fundY1 η ≤ innerTheta η := fun η => by
    have := abs_fundY1_le η
    rwa [abs_of_neg (fundY1_neg η)] at this
  have hE : ∀ η, 0 ≤ η → exp (-(η / √2)) / 3 ≤ -fundY1 η ∧ -fundY1 η ≤ 2 * exp (-(η / √2)) := by
    intro η hη
    obtain ⟨h1, h2⟩ := innerTheta_bounds_pos hη
    have h3 := hlow η hη
    have h4 := Cplus_lt_two
    have h5 := exp_pos (-(η / √2))
    exact ⟨by linarith, (hupp η).trans (h2.trans (by nlinarith))⟩
  refine ⟨hanti, fun η => ⟨hpos η, hder η⟩, ?_, ?_, fun η hη => ?_⟩
  · have := tendsto_dtheta_atBot.neg
    rw [neg_neg] at this
    exact this
  · intro η
    rcases le_total 0 η with h | h
    · have := innerTheta_le_one h
      have := abs_nonneg η
      linarith
    · rw [abs_of_nonpos h]
      have h4 : innerTheta η ≤ 1 - η := by
        have h5 := thetaInv_le (one_le_innerTheta h)
        rw [thetaInv_innerTheta] at h5
        linarith
      linarith
  · obtain ⟨e1, e2⟩ := hE η hη
    -- `∫_η^∞ h = ϑ(η)`
    have hθd : ∀ s, HasDerivAt (fun t => -innerTheta t) (-fundY1 s) s := fun s => (hasDerivAt_innerTheta s).neg
    have hθlim : Tendsto (fun t => -innerTheta t) atTop (𝓝 (-0)) := tendsto_innerTheta_nhds_zero.neg
    have hint : IntegrableOn (fun s => -fundY1 s) (Ioi η) :=
      integrableOn_Ioi_deriv_of_nonneg' (fun s _ => hθd s) (fun s _ => (hpos s).le) hθlim
    have hval : ∫ s in Ioi η, -fundY1 s = innerTheta η := by
      rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun s _ => hθd s) hint hθlim]; ring
    refine ⟨e1, e2, ?_, hint, ?_, ?_, fun Z hZ => ?_⟩
    · rw [← hq]
      have := fundY1'_le η
      have := hlow η hη
      linarith
    · rw [hval]; have := hlow η hη; linarith
    · -- `∫_0^η h^{-1} ≤ 3√2 e^{η/√2}`
      have hcont : Continuous fun s => (-fundY1 s)⁻¹ :=
        (continuous_iff_continuousAt.mpr fun s => (hder s).continuousAt).inv₀ fun s => (hpos s).ne'
      have h1 : ∫ s in (0 : ℝ)..η, (-fundY1 s)⁻¹ ≤ ∫ s in (0 : ℝ)..η, 3 * exp (s / √2) := by
        refine intervalIntegral.integral_mono_on hη (hcont.intervalIntegrable _ _)
          ((continuous_const.mul (continuous_exp.comp (continuous_id.div_const _))).intervalIntegrable _ _) fun s hs => ?_
        have h2 := (hE s hs.1).1
        rw [inv_le_comm₀ (hpos s) (by positivity)]
        refine le_trans (le_of_eq ?_) h2
        rw [mul_inv, ← exp_neg]; ring
      have h3 : ∫ s in (0 : ℝ)..η, 3 * exp (s / √2) = 3 * √2 * (exp (η / √2) - 1) := by
        have hd : ∀ s ∈ uIcc (0 : ℝ) η, HasDerivAt (fun t => 3 * √2 * exp (t / √2)) (3 * exp (s / √2)) s := by
          intro s _
          have := (((hasDerivAt_id' s).div_const √2).exp).const_mul (3 * √2)
          refine this.congr_deriv ?_
          field_simp
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((continuous_const.mul (continuous_exp.comp (continuous_id.div_const _))).intervalIntegrable _ _)]
        simp; ring
      have h4 : exp (-(η / √2)) * exp (η / √2) = 1 := by rw [← exp_add]; simp
      have h5 := exp_pos (-(η / √2))
      have h6 := exp_pos (η / √2)
      have h7 : ∫ s in (0 : ℝ)..η, (-fundY1 s)⁻¹ ≤ 9 / 2 * exp (η / √2) := by
        rw [h3] at h1; nlinarith
      calc _ ≤ -fundY1 η * (9 / 2 * exp (η / √2)) := mul_le_mul_of_nonneg_left h7 (hpos η).le
        _ ≤ 2 * exp (-(η / √2)) * (9 / 2 * exp (η / √2)) := mul_le_mul_of_nonneg_right e2 (by positivity)
        _ = 9 * (exp (-(η / √2)) * exp (η / √2)) := by ring
        _ ≤ 16 := by rw [h4]; norm_num
    · have h1 : ∫ s in (0 : ℝ)..η, ((-fundY1 s) ^ 2)⁻¹ = fundI η := by
        unfold fundI
        refine intervalIntegral.integral_congr fun s _ => ?_
        show ((-fundY1 s) ^ 2)⁻¹ = _
        rw [neg_sq, fundY1_sq]
      rw [h1]
      obtain ⟨h2, h3⟩ := fundI_bound_pos hη
      have h4 : -fundY1 Z ≤ -fundY1 η := hanti.antitone hZ
      have h5 := hpos η
      have h6 := hpos Z
      have h7 : exp (-(η / √2)) * exp (-(η / √2)) * exp (√2 * η) = 1 := by
        rw [← exp_add, ← exp_add]
        have : -(η / √2) + -(η / √2) + √2 * η = 0 := by field_simp; nlinarith [hs2sq]
        rw [this, exp_zero]
      have h8 := exp_pos (-(η / √2))
      calc _ ≤ -fundY1 η * -fundY1 η * (√2 * exp 1 * exp (√2 * η)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h4 h5.le) h3 h2 (by positivity)
        _ ≤ (2 * exp (-(η / √2))) * (2 * exp (-(η / √2))) * (√2 * exp 1 * exp (√2 * η)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul e2 e2 h5.le (by positivity)) (by positivity)
        _ = 4 * √2 * exp 1 * (exp (-(η / √2)) * exp (-(η / √2)) * exp (√2 * η)) := by ring
        _ ≤ 16 := by rw [h7]; nlinarith [exp_pos 1]

/-! ### Strips and cuts in two comparable scales (item (K4) in Section `rc9:data`) -/

/-- If `|S'/S − 1| ≤ 1/(2(w + 3))` and `log S ≥ 4`, then `|η_S| ≤ w log S` implies `|η_{S'}| < (w + 1) log S'`. -/
lemma strip_scale {S S' w x : ℝ} (hw : 0 < w) (hS : 0 < S) (hlog : 4 ≤ Real.log S) (hδ : |S' / S - 1| ≤ 1 / (2 * (w + 3)))
    (hx : |Dyn.etaCoord S x| ≤ w * Real.log S) : |Dyn.etaCoord S' x| < (w + 1) * Real.log S' := by
  obtain ⟨d, hd⟩ : ∃ d, d = S' / S - 1 := ⟨_, rfl⟩
  have hS' : S' = S * (1 + d) := by rw [hd]; field_simp; ring
  rw [← hd] at hδ
  have hc := innerC0_bounds
  have hw3 : 0 < 2 * (w + 3) := by linarith
  have hD := (le_div_iff₀ hw3).mp hδ
  have hD0 := abs_nonneg d
  have hD6 : |d| ≤ 1 / 6 := hδ.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hd1 := (abs_le.mp (le_refl |d|)).1
  have hd2 := le_abs_self d
  have h1d : 0 < 1 + d := by linarith
  -- `log S' ≥ log S − 2|d|`
  have hl : Real.log S - 2 * |d| ≤ Real.log S' := by
    rw [hS', Real.log_mul hS.ne' h1d.ne']
    have h1 := Real.one_sub_inv_le_log_of_pos h1d
    have h2 : -(2 * |d|) ≤ 1 - (1 + d)⁻¹ := by
      have e : 1 - (1 + d)⁻¹ = d / (1 + d) := by field_simp; ring
      rw [e, le_div_iff₀ h1d]
      nlinarith
    linarith
  have he : Dyn.etaCoord S' x = Dyn.etaCoord S x + d * (Dyn.etaCoord S x - innerC0) := by
    unfold Dyn.etaCoord; rw [hS']; ring
  have hc' : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have h3 : |Dyn.etaCoord S' x| ≤ w * Real.log S + |d| * (w * Real.log S + 2) := by
    rw [he]
    refine (abs_add_le _ _).trans (add_le_add hx ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ hD0
    exact (abs_sub _ _).trans (add_le_add hx hc')
  have h4 : (w + 1) * (Real.log S - 2 * |d|) ≤ (w + 1) * Real.log S' := mul_le_mul_of_nonneg_left hl (by linarith)
  have hL : 0 < Real.log S := by linarith
  have h5 : |d| * (w * Real.log S + 2 * w + 4) ≤ 3 / 4 * Real.log S := by
    have h6 : w * Real.log S + 2 * w + 4 ≤ 3 / 4 * (2 * (w + 3) * Real.log S) := by nlinarith
    calc _ ≤ |d| * (3 / 4 * (2 * (w + 3) * Real.log S)) := mul_le_mul_of_nonneg_left h6 hD0
      _ = 3 / 4 * (|d| * (2 * (w + 3))) * Real.log S := by ring
      _ ≤ 3 / 4 * 1 * Real.log S := by gcongr
      _ = _ := by ring
  nlinarith

/-- **Item (K4)**: for two scales with `|S'/S − 1| ≤ 1/(4(w + 3))` and `log S ≥ 5`: `I_w(S) ⊂ I_{w+1}(S')`,
`I_w(S') ⊂ I_{w+1}(S)`, `x_w(S) < x_{w+1}(S')` and `x_w(S') < x_{w+1}(S)`. -/
theorem strips_of_comparable_scales {S S' w : ℝ} (hw : 0 < w) (hS : 0 < S) (hlog : 5 ≤ Real.log S)
    (hδ : |S' / S - 1| ≤ 1 / (4 * (w + 3))) :
    Dyn.stripSet S w ⊆ Dyn.stripSet S' (w + 1) ∧ Dyn.stripSet S' w ⊆ Dyn.stripSet S (w + 1) ∧
      Dyn.cutPoint w S < Dyn.cutPoint (w + 1) S' ∧ Dyn.cutPoint w S' < Dyn.cutPoint (w + 1) S := by
  have hw4 : 0 < 4 * (w + 3) := by linarith
  have h12 : 1 / (4 * (w + 3)) ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hd := abs_le.mp (hδ.trans h12)
  have hS'0 : 0 < S' := by
    have : 0 < S' / S := by linarith [hd.1]
    exact (div_pos_iff_of_pos_right hS).mp this
  have hδ1 : |S' / S - 1| ≤ 1 / (2 * (w + 3)) :=
    hδ.trans (one_div_le_one_div_of_le (by linarith) (by linarith))
  have hδ2 : |S / S' - 1| ≤ 1 / (2 * (w + 3)) := by
    have e : S / S' - 1 = -(S' / S - 1) * (S / S') := by field_simp; ring
    have h1 : S / S' ≤ 2 := by
      rw [div_le_iff₀ hS'0]
      have : S * (S' / S) = S' := by field_simp
      nlinarith [hd.1]
    rw [e, abs_mul, abs_neg, abs_of_pos (div_pos hS hS'0)]
    calc _ ≤ 1 / (4 * (w + 3)) * 2 := mul_le_mul hδ h1 (div_pos hS hS'0).le (by positivity)
      _ = _ := by field_simp; ring
  have hlog' : 4 ≤ Real.log S' := by
    have h1 : Real.log (S' / S) = Real.log S' - Real.log S := Real.log_div hS'0.ne' hS.ne'
    have h2 := Real.one_sub_inv_le_log_of_pos (div_pos hS'0 hS)
    rw [h1, inv_div] at h2
    have h3 : S / S' ≤ 2 := by
      rw [div_le_iff₀ hS'0]
      have : S * (S' / S) = S' := by field_simp
      nlinarith [hd.1]
    linarith
  have hcut : ∀ {T T' : ℝ}, 0 < T → 0 < T' → 4 ≤ Real.log T → |T' / T - 1| ≤ 1 / (2 * (w + 3)) →
      Dyn.cutPoint w T < Dyn.cutPoint (w + 1) T' := by
    intro T T' hT hT' hlT hδT
    have e : ∀ {k R : ℝ}, 0 < R → Dyn.etaCoord R (Dyn.cutPoint k R) = k * Real.log R := by
      intro k R hR
      unfold Dyn.etaCoord Dyn.cutPoint; field_simp; ring
    have h1 : |Dyn.etaCoord T (Dyn.cutPoint w T)| ≤ w * Real.log T := by
      rw [e hT, abs_of_nonneg (mul_nonneg hw.le (by linarith))]
    have h2 := (le_abs_self _).trans_lt (strip_scale hw hT hlT hδT h1)
    rw [← e (k := w + 1) hT'] at h2
    unfold Dyn.etaCoord at h2
    have h3 : T' * (Dyn.cutPoint w T - 1) < T' * (Dyn.cutPoint (w + 1) T' - 1) := by linarith
    have := lt_of_mul_lt_mul_left h3 hT'.le
    linarith
  exact ⟨fun x hx => ⟨hx.1, (strip_scale hw hS (by linarith) hδ1 hx.2).le⟩,
    fun x hx => ⟨hx.1, (strip_scale hw hS'0 hlog' hδ2 hx.2).le⟩,
    hcut hS hS'0 (by linarith) hδ1, hcut hS'0 hS hlog' hδ2⟩

set_option maxHeartbeats 1600000 in
/-- **Item (K4) for the constructed family**: with `P_m = (2max E/ν)^{1/2}` and `P_b = P_*(a)`, for every `w > 0` and all large
`β`, uniformly in `ν ∈ [1/2, 1]`: `|P_m/P_b − 1| ≤ N(a)/P_b`, `I_w(P_b) ⊂ I_{w+1}(P_m)`, `I_w(P_m) ⊂ I_{w+1}(P_b)`,
`x_w(P_b) < x_{w+1}(P_m)` and `x_w(P_m) < x_{w+1}(P_b)`. -/
theorem strips_in_both_scales {w : ℝ} (hw : 0 < w) : ∃ β₀ : ℝ, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ β ≥ β₀,
    ∃ ξm ≥ 0, (∀ ξ ≥ 0, Dyn.profW ν β ξ ≤ Dyn.profW ν β ξm) ∧
      let Pm := √(2 * exp (Dyn.profW ν β ξm) / ν)
      let Pb := Dyn.refP ν β
      |Pm / Pb - 1| ≤ 10 ^ 32 * Dyn.refA ν β ^ 3 / Pb ∧
      Dyn.stripSet Pb w ⊆ Dyn.stripSet Pm (w + 1) ∧ Dyn.stripSet Pm w ⊆ Dyn.stripSet Pb (w + 1) ∧
      Dyn.cutPoint w Pb < Dyn.cutPoint (w + 1) Pm ∧ Dyn.cutPoint w Pm < Dyn.cutPoint (w + 1) Pb := by
  obtain ⟨β₁, h1⟩ := ProfileC1.assemblev3_theorem canonColdFamily
  obtain ⟨β₂, h2⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  -- `10³² a³ ≤ P/(4(w + 3))` for large `a`
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : ℝ, ∀ a ≥ A₀, 10 ^ 32 * a ^ 3 * exp (-(a / 2)) ≤ 1 / (4 * (w + 3)) := by
    have h3 : Tendsto (fun a : ℝ => 10 ^ 32 * 8 * ((a / 2) ^ 3 * exp (-(a / 2)))) atTop (𝓝 (10 ^ 32 * 8 * 0)) :=
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp (tendsto_id.atTop_div_const two_pos)).const_mul _
    rw [mul_zero] at h3
    obtain ⟨A₀, h4⟩ := eventually_atTop.mp ((tendsto_order.1 h3).2 (1 / (4 * (w + 3))) (by positivity))
    refine ⟨A₀, fun a ha => ?_⟩
    have h5 := (h4 a ha).le
    refine le_trans (le_of_eq ?_) h5
    ring
  refine ⟨max (max β₁ β₂) (exp A₀), fun ν hν β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨b1, b2⟩, b3⟩ := hβ
  obtain ⟨-, -, -, -, -, -, -, h3⟩ := h1 ν hν
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨ξm, hξ0, hmax, -, -, h5, -⟩, -⟩ := h3 β b1
  have F := h2 β b2 ν hν
  have hP0 : 0 < Dyn.refP ν β := by have : (10 : ℝ) ^ 8 ≤ Dyn.refP ν β := F.hPb; linarith
  have hexpP : exp (Dyn.refA ν β / 2) ≤ Dyn.refP ν β := F.hexpP
  have ha : 50000 ≤ Dyn.refA ν β := F.ha
  have haA : A₀ ≤ Dyn.refA ν β := by
    have h6 : Real.log β ≤ Dyn.refA ν β := F.hloga
    have h7 : A₀ ≤ Real.log β := by rw [Real.le_log_iff_exp_le (by linarith [exp_pos A₀])]; exact b3
    linarith
  have h6 : |√(2 * exp (Dyn.profW ν β ξm) / ν) / Dyn.refP ν β - 1| ≤ 10 ^ 32 * Dyn.refA ν β ^ 3 / Dyn.refP ν β := by
    rw [Dyn.V.profW_eq_pc1 hξ0]; exact h5
  have h7 : 10 ^ 32 * Dyn.refA ν β ^ 3 / Dyn.refP ν β ≤ 1 / (4 * (w + 3)) := by
    refine le_trans ?_ (hA₀ _ haA)
    rw [exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity) (exp_pos _) hexpP
  have h8 : 5 ≤ Real.log (Dyn.refP ν β) := by
    rw [Real.le_log_iff_exp_le hP0]
    exact le_trans (exp_le_exp.mpr (by linarith)) hexpP
  have hmax' : ∀ ξ ≥ 0, Dyn.profW ν β ξ ≤ Dyn.profW ν β ξm := fun ξ hξ => by
    rw [Dyn.V.profW_eq_pc1 hξ, Dyn.V.profW_eq_pc1 hξ0]; exact hmax ξ hξ
  exact ⟨ξm, hξ0, hmax', h6, strips_of_comparable_scales hw hP0 h8 (h6.trans h7)⟩

/-- The cut `x(k) = 1 + (k log P − c₀)/P` decreases in `P` for `log P ≥ 1 + 1/k`. -/
lemma cutPoint_strictAnti {k P P' : ℝ} (hk : 0 < k) (hP : 0 < P) (hlog : 1 + 1 / k ≤ Real.log P) (h : P < P') :
    Dyn.cutPoint k P' < Dyn.cutPoint k P := by
  have hP' : 0 < P' := hP.trans h
  have hc := innerC0_bounds
  unfold Dyn.cutPoint
  have h1 : (k * Real.log P' - innerC0) / P' < (k * Real.log P - innerC0) / P := by
    rw [div_lt_div_iff₀ hP' hP]
    have h2 : Real.log P' - Real.log P < P' / P - 1 := by
      rw [← Real.log_div hP'.ne' hP.ne']
      exact Real.log_lt_sub_one_of_pos (div_pos hP' hP) (by rw [ne_eq, div_eq_one_iff_eq hP.ne']; exact h.ne')
    have h3 : P * (Real.log P' - Real.log P) < P' - P := by
      have := mul_lt_mul_of_pos_left h2 hP
      rwa [mul_sub P (P' / P) 1, mul_div_cancel₀ _ hP.ne', mul_one] at this
    have h4 : k + 1 ≤ k * Real.log P := by
      have := mul_le_mul_of_nonneg_left hlog hk.le
      have e : k * (1 + 1 / k) = k + 1 := by field_simp
      linarith
    nlinarith [mul_lt_mul_of_pos_left h3 hk, sub_pos.mpr h, hc.2]
  linarith

/-- **Two prepared cuts are needed even for smooth sources** (Section `rc9:data`, after (K4)): for `k > 0`, orders `J ≥ 0`, `H`,
and all large `P_s > P_r`: `x_s(k) < x_r(k)`, and there is a smooth bump `g_u` of unit height, supported strictly between these
points on an interval of length at most `P_r^{−2}`, such that for `g = (g_u, 0)` the tail of `g` at `k` for the profile `r`
vanishes, `√P_r‖g‖_{X_r²} ≤ P_r^{−1/2}` (so `‖g‖_{𝒢_r^{H,J,k}} ≤ 1 + P_r^{−1/2}`), while the tail seminorm at the same `k` for the
profile `s` is at least `3^{−J}P_s^H` (so `‖g‖_{𝒢_s^{H,J,k}} ≥ 3^{−J}P_s^H`). -/
theorem two_cuts_needed {k J : ℝ} (H : ℝ) (hk : 0 < k) (hJ : 0 ≤ J) : ∃ P₀ : ℝ, ∀ Pr ≥ P₀, ∀ Ps > Pr,
    Dyn.cutPoint k Ps < Dyn.cutPoint k Pr ∧
    ∃ (g : ℝ → ℝ) (m r : ℝ), ContDiff ℝ (⊤ : ℕ∞) g ∧ (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ g m = 1 ∧ 0 < r ∧
      Dyn.cutPoint k Ps < m - r ∧ m + r < Dyn.cutPoint k Pr ∧ (m + r) - (m - r) ≤ Pr ^ (-(2 : ℝ)) ∧
      tsupport g ⊆ Icc (m - r) (m + r) ∧ (∀ x ≥ Dyn.cutPoint k Pr, g x = 0) ∧
      ∀ a : ℝ, 0 ≤ a →
        √Pr * x2Norm a g (fun _ => 0) ≤ Pr ^ (-(1 / 2 : ℝ)) ∧
        prepNorm a Pr H J k g (fun _ => 0) ≤ 1 + Pr ^ (-(1 / 2 : ℝ)) ∧
        3 ^ (-J) * Ps ^ H ≤ Ps ^ H * sSup ((fun x => (1 + x) ^ (-J) * |g x|) '' Ici (Dyn.cutPoint k Ps)) ∧
        3 ^ (-J) * Ps ^ H ≤ prepNorm a Ps H J k g (fun _ => 0) := by
  have hc := innerC0_bounds
  -- `k log P + 2 ≤ P` for large `P`
  obtain ⟨P₁, hP₁⟩ : ∃ P₁ : ℝ, ∀ P ≥ P₁, k * Real.log P ≤ P / 2 := by
    have h1 : Tendsto (fun P : ℝ => Real.log P / P) atTop (𝓝 0) := by
      have := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
      simpa using this
    obtain ⟨P₁, h2⟩ := eventually_atTop.mp ((tendsto_order.1 h1).2 (1 / (2 * k)) (by positivity))
    refine ⟨max P₁ 1, fun P hP => ?_⟩
    have hP0 : 0 < P := by linarith [le_max_right P₁ 1]
    have h3 := h2 P ((le_max_left _ _).trans hP)
    rw [div_lt_div_iff₀ hP0 (by positivity)] at h3
    linarith
  refine ⟨max (max P₁ 4) (exp (1 + 1 / k)), fun Pr hPr Ps hPs => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hPr
  obtain ⟨⟨p1, p2⟩, p3⟩ := hPr
  have hPr0 : 0 < Pr := by linarith
  have hPs0 : 0 < Ps := by linarith
  have hlog : ∀ {P : ℝ}, Pr ≤ P → 1 + 1 / k ≤ Real.log P := fun {P} hP => by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith
  have hcut := cutPoint_strictAnti hk hPr0 (hlog le_rfl) hPs
  -- the cuts lie in `[1, 2]`
  have hs1 : 1 ≤ Dyn.cutPoint k Ps := by
    unfold Dyn.cutPoint
    have h1 : 0 ≤ (k * Real.log Ps - innerC0) / Ps := by
      refine div_nonneg ?_ hPs0.le
      have := mul_le_mul_of_nonneg_left (hlog hPs.le) hk.le
      have e : k * (1 + 1 / k) = k + 1 := by field_simp
      linarith [hc.2]
    linarith
  have hr2 : Dyn.cutPoint k Pr ≤ 2 := by
    unfold Dyn.cutPoint
    have h1 : (k * Real.log Pr - innerC0) / Pr ≤ 1 := by
      rw [div_le_one hPr0]
      linarith [hP₁ Pr p1, hc.1]
    linarith
  refine ⟨hcut, ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (Dyn.cutPoint k Ps + Dyn.cutPoint k Pr) / 2 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = min ((Dyn.cutPoint k Pr - Dyn.cutPoint k Ps) / 4) (Pr ^ (-(2 : ℝ)) / 2) := ⟨_, rfl⟩
  have hPr2 : 0 < Pr ^ (-(2 : ℝ)) := Real.rpow_pos_of_pos hPr0 _
  have hr0 : 0 < r := by rw [hr]; exact lt_min (by linarith) (by linarith)
  have hr4 : r ≤ (Dyn.cutPoint k Pr - Dyn.cutPoint k Ps) / 4 := by rw [hr]; exact min_le_left _ _
  have hrP : r ≤ Pr ^ (-(2 : ℝ)) / 2 := by rw [hr]; exact min_le_right _ _
  have hl : Dyn.cutPoint k Ps < m - r := by linarith
  have hu : m + r < Dyn.cutPoint k Pr := by linarith
  let b : ContDiffBump m := ⟨r / 2, r, by linarith, by linarith⟩
  have hbs : tsupport b ⊆ Icc (m - r) (m + r) := by
    rw [b.tsupport_eq, Real.closedBall_eq_Icc]
  have hb0 : ∀ x, x ∉ Icc (m - r) (m + r) → b x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hbs h)
  have hbm : b m = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (by show 0 ≤ r / 2; linarith))
  have hbr : ∀ x, 0 ≤ b x ∧ b x ≤ 1 := fun x => ⟨b.nonneg, b.le_one⟩
  have hbtail : ∀ x ≥ Dyn.cutPoint k Pr, b x = 0 := fun x hx => hb0 x fun h => by linarith [h.2]
  refine ⟨b, m, r, b.contDiff, hbr, hbm, hr0, hl, hu, by linarith, hbs, hbtail, fun a ha => ?_⟩
  -- the Gaussian norm
  have hint : ∫ x in Ioi (0 : ℝ), (b x ^ 2 + (fun _ : ℝ => (0 : ℝ)) x ^ 2) * gw a x ≤ 2 * r := by
    have h1 : ∀ x, (b x ^ 2 + (fun _ : ℝ => (0 : ℝ)) x ^ 2) * gw a x ≤ (Icc (m - r) (m + r)).indicator (fun _ => (1 : ℝ)) x := by
      intro x
      by_cases hx : x ∈ Icc (m - r) (m + r)
      · rw [indicator_of_mem hx]
        have h2 := hbr x
        have h3 : gw a x ≤ 1 := by
          unfold gw; rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg x, mul_nonneg ha (sq_nonneg x)]
        have h4 : 0 ≤ gw a x := by unfold gw; positivity
        have h5 : b x ^ 2 ≤ 1 := by nlinarith
        show (b x ^ 2 + 0 ^ 2) * gw a x ≤ 1
        nlinarith [sq_nonneg (b x)]
      · rw [indicator_of_notMem hx, hb0 x hx]; simp
    have h0 : ∀ x, 0 ≤ (b x ^ 2 + (fun _ : ℝ => (0 : ℝ)) x ^ 2) * gw a x := fun x => by unfold gw; positivity
    have hi : IntegrableOn ((Icc (m - r) (m + r)).indicator (fun _ => (1 : ℝ))) (Ioi (0 : ℝ)) := by
      refine Integrable.integrableOn ?_
      rw [integrable_indicator_iff measurableSet_Icc]
      exact integrableOn_const (by simp)
    calc _ ≤ ∫ x in Ioi (0 : ℝ), (Icc (m - r) (m + r)).indicator (fun _ => (1 : ℝ)) x :=
          integral_mono_of_nonneg (Eventually.of_forall h0) hi (Eventually.of_forall h1)
      _ ≤ ∫ x, (Icc (m - r) (m + r)).indicator (fun _ => (1 : ℝ)) x := by
          refine setIntegral_le_integral ?_ (Eventually.of_forall fun x => indicator_nonneg (fun _ _ => zero_le_one) x)
          rw [integrable_indicator_iff measurableSet_Icc]
          exact integrableOn_const (by simp)
      _ = 2 * r := by
          rw [integral_indicator measurableSet_Icc]
          simp
          rw [max_eq_left (by linarith)]
          ring
  have hsq : Pr ^ (-(2 : ℝ)) = (Pr⁻¹) ^ 2 := by
    rw [Real.rpow_neg hPr0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]
  have hX : √(∫ x in Ioi (0 : ℝ), (b x ^ 2 + (fun _ : ℝ => (0 : ℝ)) x ^ 2) * gw a x) ≤ Pr⁻¹ := by
    rw [Real.sqrt_le_left (by positivity), ← hsq]
    linarith
  have hhalf : √Pr * Pr⁻¹ = Pr ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_add hPr0]; norm_num
  have hN : √Pr * x2Norm a b (fun _ => 0) ≤ Pr ^ (-(1 / 2 : ℝ)) := by
    rw [← hhalf]
    exact mul_le_mul_of_nonneg_left hX (Real.sqrt_nonneg _)
  -- the tail at `s`
  have hbdd : BddAbove ((fun x => (1 + x) ^ (-J) * |b x|) '' Ici (Dyn.cutPoint k Ps)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hx1 : 1 ≤ 1 + x := by have : Dyn.cutPoint k Ps ≤ x := hx; linarith
    have h1 : (1 + x) ^ (-J) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
    have h2 : 0 ≤ (1 + x) ^ (-J) := Real.rpow_nonneg (by linarith) _
    show (1 + x) ^ (-J) * |b x| ≤ 1
    rw [abs_of_nonneg (hbr x).1]
    nlinarith [hbr x]
  have hTs : (3 : ℝ) ^ (-J) ≤ sSup ((fun x => (1 + x) ^ (-J) * |b x|) '' Ici (Dyn.cutPoint k Ps)) := by
    refine le_trans ?_ (le_csSup hbdd ⟨m, by show Dyn.cutPoint k Ps ≤ m; linarith, rfl⟩)
    show (3 : ℝ) ^ (-J) ≤ (1 + m) ^ (-J) * |b m|
    rw [hbm, abs_one, mul_one]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  have hPsH : 0 ≤ Ps ^ H := Real.rpow_nonneg hPs0.le _
  have hTs' : 3 ^ (-J) * Ps ^ H ≤ Ps ^ H * sSup ((fun x => (1 + x) ^ (-J) * |b x|) '' Ici (Dyn.cutPoint k Ps)) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hTs hPsH
  -- the compact supremum
  have hsup0 : ∀ x ∈ Icc (0 : ℝ) 3, |b x| + |(fun _ : ℝ => (0 : ℝ)) x| ≤ 1 := fun x _ => by
    show |b x| + |(0 : ℝ)| ≤ 1
    rw [abs_of_nonneg (hbr x).1, abs_zero, add_zero]; exact (hbr x).2
  refine ⟨hN, ?_, hTs', ?_⟩
  · unfold prepNorm
    have h1 : sSup ((fun x => |b x| + |(fun _ : ℝ => (0 : ℝ)) x|) '' Icc 0 3) ≤ 1 := by
      refine csSup_le ((nonempty_Icc.mpr (by norm_num)).image _) ?_
      rintro _ ⟨x, hx, rfl⟩; exact hsup0 x hx
    have h2 : sSup ((fun x => (1 + x) ^ (-J) * |b x|) '' Ici (1 + (k * Real.log Pr - innerC0) / Pr)) = 0 := by
      have e : (fun x => (1 + x) ^ (-J) * |b x|) '' Ici (1 + (k * Real.log Pr - innerC0) / Pr) = {0} := by
        refine Set.eq_singleton_iff_nonempty_unique_mem.mpr ⟨nonempty_Ici.image _, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        show (1 + x) ^ (-J) * |b x| = 0
        rw [hbtail x hx, abs_zero, mul_zero]
      rw [e, csSup_singleton]
    rw [h2, mul_zero, add_zero]
    have h3 : √Pr * √(∫ x in Ioi (0 : ℝ), (b x ^ 2 + (fun _ : ℝ => (0 : ℝ)) x ^ 2) * gw a x) ≤ Pr ^ (-(1 / 2 : ℝ)) := hN
    exact (add_le_add h3 h1).trans (le_of_eq (add_comm _ _))
  · unfold prepNorm
    have h1 : 0 ≤ √Ps * √(∫ x in Ioi (0 : ℝ), (b x ^ 2 + (fun _ : ℝ => (0 : ℝ)) x ^ 2) * gw a x) := by positivity
    have h2 : 0 ≤ sSup ((fun x => |b x| + |(fun _ : ℝ => (0 : ℝ)) x|) '' Icc 0 3) :=
      Real.sSup_nonneg fun _ ⟨x, _, hx⟩ => hx ▸ add_nonneg (abs_nonneg _) (abs_nonneg _)
    have h3 : 3 ^ (-J) * Ps ^ H ≤ Ps ^ H *
        sSup ((fun x => (1 + x) ^ (-J) * |b x|) '' Ici (1 + (k * Real.log Ps - innerC0) / Ps)) := hTs'
    exact h3.trans (le_add_of_nonneg_left (add_nonneg h1 h2))

end ThermoBlowup.RunningText
