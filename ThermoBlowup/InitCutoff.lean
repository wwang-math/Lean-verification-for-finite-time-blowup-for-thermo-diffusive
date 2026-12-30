import ThermoBlowup.InitRows

/-!
# The commutator of the physical cutoff at the initial datum

`comm_small`: beyond the physical radius `Ξ₀` the raw field of the datum is `(χ(λ₀·) − 1)S`; the terms `λ²χ''Z + 2λχ'Z_x`
of the cutoff residual are supported there and are smaller than every power of `P` in `X²`.
-/

open Set Filter Topology MeasureTheory
open scoped Real

namespace ThermoBlowup.Datum

open ThermoBlowup.Dyn ThermoBlowup.DynCold ThermoBlowup.ChartC1 ThermoBlowup.Terminal ThermoBlowup.Dyn.Final

/-! ### The commutator of the cutoff -/

/-- The first two derivatives of the cutoff are bounded and vanish where `|X| < R`. -/
lemma cutoff_derivs {R : ℝ} {χ : ℝ → ℝ} (hχ : IsPhysCutoff R χ) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ X, |deriv χ X| ≤ M ∧ |deriv (deriv χ) X| ≤ M) ∧
      ∀ X, |X| < R → deriv χ X = 0 ∧ deriv (deriv χ) X = 0 := by
  have h2 : ContDiff ℝ 2 χ := by exact_mod_cast contDiff_infty.mp hχ.1 2
  have h1 : ContDiff ℝ 1 (deriv χ) := by
    have : ContDiff ℝ (1 + 1) χ := by exact_mod_cast h2
    exact (contDiff_succ_iff_deriv.mp this).2.2
  have c1 : Continuous (deriv χ) := h1.continuous
  have c2 : Continuous (deriv (deriv χ)) := h1.continuous_deriv le_rfl
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := -(2 * |R| + 1)) (b := 2 * |R| + 1)).exists_bound_of_continuousOn c1.continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc (a := -(2 * |R| + 1)) (b := 2 * |R| + 1)).exists_bound_of_continuousOn c2.continuousOn
  have hloc : ∀ {X c : ℝ}, χ =ᶠ[𝓝 X] (fun _ => c) → deriv χ X = 0 ∧ deriv (deriv χ) X = 0 := by
    intro X c h
    have h3 : deriv χ =ᶠ[𝓝 X] fun _ => 0 := by
      filter_upwards [h.eventuallyEq_nhds] with Y hY
      rw [hY.deriv_eq, deriv_const]
    exact ⟨h3.self_of_nhds, by rw [h3.deriv_eq, deriv_const]⟩
  refine ⟨|M₁| + |M₂|, by positivity, fun X => ?_, fun X hX => ?_⟩
  · by_cases h : |X| ≤ 2 * |R| + 1
    · have h3 := hM₁ X (abs_le.mp h)
      have h4 := hM₂ X (abs_le.mp h)
      rw [Real.norm_eq_abs] at h3 h4
      exact ⟨by linarith [le_abs_self M₁, abs_nonneg M₂], by linarith [le_abs_self M₂, abs_nonneg M₁]⟩
    · push Not at h
      have h2 : (χ : ℝ → ℝ) =ᶠ[𝓝 X] fun _ => 0 := by
        have : {Y : ℝ | 2 * |R| < |Y|} ∈ 𝓝 X := (isOpen_lt continuous_const continuous_abs).mem_nhds (by
          show 2 * |R| < |X|; linarith)
        filter_upwards [this] with Y hY
        exact hχ.2.2.2.2 Y (le_of_lt (lt_of_le_of_lt (by linarith [le_abs_self R]) hY))
      obtain ⟨e1, e2⟩ := hloc h2
      rw [e1, e2, abs_zero]
      exact ⟨by positivity, by positivity⟩
  · have h2 : (χ : ℝ → ℝ) =ᶠ[𝓝 X] fun _ => 1 := by
      have : {Y : ℝ | |Y| < R} ∈ 𝓝 X := (isOpen_lt continuous_abs continuous_const).mem_nhds hX
      filter_upwards [this] with Y hY
      exact hχ.2.2.2.1 Y (le_of_lt hY)
    exact hloc h2

/-- The fuel part of the commutator `[Δ, χ(λ·)]Z`. -/
noncomputable def cmU (ν : ℝ) (χ : ℝ → ℝ) (l : ℝ) (Zu : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(ν * (l ^ 2 * deriv (deriv χ) (l * x) * Zu x + 2 * l * deriv χ (l * x) * deriv Zu x))

/-- The temperature part of the commutator. -/
noncomputable def cmV (χ : ℝ → ℝ) (l : ℝ) (Zv : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(l ^ 2 * deriv (deriv χ) (l * x) * Zv x + 2 * l * deriv χ (l * x) * deriv Zv x)

set_option maxHeartbeats 1000000 in
/-- **The commutator of the cutoff at the datum is smaller than every power of `P`** in `X²`. -/
theorem comm_small {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {ρ : ℕ} (hρ : 2 ≤ ρ) {R Kplus : ℝ} (hR : 0 < R)
    (hKp : 0 < Kplus) {χ : ℝ → ℝ} (hχ : IsPhysCutoff R χ) {H : ℝ} (hH : 0 ≤ H) :
    ∀ᶠ β in atTop, ∀ K, 0 < K → K ≤ Kplus → ∀ h : ℝ, |h| ≤ 1 → ∀ k τ : ℝ, ∀ y : ChartState, y = ⟨β, K, h, k, τ⟩ →
      ∀ Zu Zv : ℝ → ℝ, Continuous Zu → Continuous Zv →
      (∀ x, y.Xi ρ R ≤ x → ∀ᶠ t in 𝓝 x, Zu t = (χ (y.lam ρ * t) - 1) * Dyn.profF ν β t ∧
        Zv t = (χ (y.lam ρ * t) - 1) * (y.q * y.Theta ρ + y.yh ν t)) →
      InL2 (cmU ν χ (y.lam ρ) Zu) ∧ InL2 (cmV χ (y.lam ρ) Zv) ∧
        x2Norm (refA ν β) (cmU ν χ (y.lam ρ) Zu) (cmV χ (y.lam ρ) Zv) ≤ Dyn.refP ν β ^ (-H) := by
  obtain ⟨Ct, hCt, htail⟩ := tail_norm
  obtain ⟨M, hM0, hM, hM1⟩ := cutoff_derivs hχ
  obtain ⟨βp, hprof⟩ := profile_derivs
  obtain ⟨βe, henv⟩ := ref_far_envelopes
  have hρ0 : (0 : ℝ) ≤ ρ := Nat.cast_nonneg _
  have hν0 : 0 < ν := by linarith [hν.1]
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = 2 * (M * (ρ + 65) + 2 * M * (M * (ρ + 65) + 10)) := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  filter_upwards [eventually_ge_atTop βp, eventually_ge_atTop βe, eventually_ge_atTop (Ct * C₁), eventually_ge_atTop R,
    annulus_envelope hν hρ (R := R) (Kplus := Kplus) (Xc := 1) hR hKp, ev_Xi hν hρ hR hKp (q := H + 1) (by linarith),
    ev_scales hν] with β b1 b2 b3 b4 hann hXi ⟨s1, s2, s3, s4, s5, _⟩ K hK hK1 h hh k τ y hy Zu Zv cZu cZv hZ
  have hβ0 : 0 < β := by linarith
  have ha1 : 1 ≤ refA ν β := by linarith
  have hP0 : 0 < Dyn.refP ν β := by linarith
  have hP1 : 1 ≤ Dyn.refP ν β := by linarith
  obtain ⟨-, henvx⟩ := henv β b2 ν hν
  obtain ⟨hΞ2, hannx⟩ := hann K hK hK1 h hh
  obtain ⟨hB0, hΞ⟩ := hXi K hK hK1 h hh k τ
  rw [← hy] at hΞ
  have eXi : (⟨β, K, h, 0, 0⟩ : ChartState).Xi ρ R = y.Xi ρ R := by rw [hy]; rfl
  have eB : (⟨β, K, h, 0, 0⟩ : ChartState).B ρ = y.B ρ := by rw [hy]; rfl
  have eyh : (⟨β, K, h, 0, 0⟩ : ChartState).yh ν = y.yh ν := by rw [hy]; rfl
  have eβ : y.β = β := by rw [hy]
  have eB' : chartB ρ β K = y.B ρ := by rw [hy]; rfl
  simp only [eXi, eB, eyh] at hΞ2 hannx
  rw [eB'] at hB0 hΞ
  obtain ⟨Ξ, hΞe⟩ : ∃ Ξ, Ξ = y.Xi ρ R := ⟨_, rfl⟩
  obtain ⟨B, hBe⟩ : ∃ B, B = y.B ρ := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = y.lam ρ := ⟨_, rfl⟩
  have hl0 : 0 < l := by rw [hl]; exact Real.exp_pos _
  have hq : y.q * y.Theta ρ = ρ * B := by
    rw [hBe]; exact qTheta hρ y (by rw [hy]; exact hβ0) (by rw [hy]; exact hK)
  rw [← hΞe] at hΞ2 hannx hΞ hZ
  rw [← hBe] at hB0 hannx hΞ
  rw [← hl, hq] at hZ
  rw [← hl]
  have hΞ0 : 0 < Ξ := by linarith
  have hBP : (B + 1) / Ξ ≤ Dyn.refP ν β ^ (-(H + 1)) := by
    rw [div_le_iff₀ hΞ0, Real.rpow_neg hP0.le, inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hP0 _)]
    exact hΞ
  have fin : Ct * (C₁ * (B + 1) / Ξ) ≤ Dyn.refP ν β ^ (-H) := by
    have e1 : Ct * (C₁ * (B + 1) / Ξ) = Ct * C₁ * ((B + 1) / Ξ) := by ring
    rw [e1]
    have e2 : Dyn.refP ν β ^ (-H) = Dyn.refP ν β * Dyn.refP ν β ^ (-(H + 1)) := by
      nth_rewrite 2 [← Real.rpow_one (Dyn.refP ν β)]
      rw [← Real.rpow_add hP0]; congr 1; ring
    rw [e2]
    exact mul_le_mul (b3.trans s5) hBP (div_nonneg (by linarith) hΞ0.le) hP0.le
  have hΞR : R / l = Ξ := by rw [hΞe, hl]; rfl
  -- `λ ≤ 1`
  have hl1 : l ≤ 1 := by
    have h1 : R ≤ Ξ := by
      refine le_trans ?_ hΞ
      have h2 : Dyn.refP ν β ≤ Dyn.refP ν β ^ (H + 1) := by
        calc Dyn.refP ν β = Dyn.refP ν β ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
      have h3 : 0 ≤ Dyn.refP ν β ^ (H + 1) := Real.rpow_nonneg hP0.le _
      have h4 : Dyn.refP ν β ^ (H + 1) ≤ (B + 1) * Dyn.refP ν β ^ (H + 1) := le_mul_of_one_le_left h3 (by linarith)
      linarith
    rw [← hΞR, le_div_iff₀ hl0] at h1
    by_contra hc
    push Not at hc
    have : R * 1 < R * l := mul_lt_mul_of_pos_left hc hR
    linarith
  -- regularity
  have h2 : ContDiff ℝ 2 χ := by exact_mod_cast contDiff_infty.mp hχ.1 2
  have hχd : ContDiff ℝ 1 χ := h2.of_le (by norm_num)
  have h1' : ContDiff ℝ 1 (deriv χ) := by
    have : ContDiff ℝ (1 + 1) χ := by exact_mod_cast h2
    exact (contDiff_succ_iff_deriv.mp this).2.2
  have cχ1 : Continuous (deriv χ) := h1'.continuous
  have cχ2 : Continuous (deriv (deriv χ)) := h1'.continuous_deriv le_rfl
  have mU : Measurable (cmU ν χ l Zu) := by
    unfold cmU
    have k1 : Measurable fun x => deriv (deriv χ) (l * x) := (cχ2.comp (continuous_const.mul continuous_id)).measurable
    have k2 : Measurable fun x => deriv χ (l * x) := (cχ1.comp (continuous_const.mul continuous_id)).measurable
    have k3 := cZu.measurable
    have k4 := measurable_deriv Zu
    fun_prop
  have mV : Measurable (cmV χ l Zv) := by
    unfold cmV
    have k1 : Measurable fun x => deriv (deriv χ) (l * x) := (cχ2.comp (continuous_const.mul continuous_id)).measurable
    have k2 : Measurable fun x => deriv χ (l * x) := (cχ1.comp (continuous_const.mul continuous_id)).measurable
    have k3 := cZv.measurable
    have k4 := measurable_deriv Zv
    fun_prop
  -- the values
  have hzero : ∀ x, 0 ≤ x → x < Ξ → cmU ν χ l Zu x = 0 ∧ cmV χ l Zv x = 0 := by
    intro x hx hx1
    have k1 : |l * x| < R := by
      rw [← hΞR, lt_div_iff₀ hl0] at hx1
      rw [abs_of_nonneg (mul_nonneg hl0.le hx)]; linarith
    obtain ⟨e1, e2⟩ := hM1 _ k1
    unfold cmU cmV
    rw [e1, e2]
    constructor <;> ring
  have hbd : ∀ x, Ξ ≤ x → |cmU ν χ l Zu x| + |cmV χ l Zv x| ≤ C₁ * (B + 1) * (1 + x) := by
    intro x hx
    have hx1 : 1 ≤ x := by linarith
    have hx0 : 0 < x := by linarith
    have hz := hZ x hx
    obtain ⟨e1, e2⟩ := hz.self_of_nhds
    have hann1 := hannx x hx
    have p1 := abs_nonneg (Dyn.profF ν β x)
    have p2 := abs_nonneg ((ρ : ℝ) * B + y.yh ν x)
    obtain ⟨-, q1, q2, q3, -⟩ := henvx x (by linarith)
    obtain ⟨E, hE⟩ : ∃ E, E = (ρ + 65) * (B + 1) * (1 + x) := ⟨_, rfl⟩
    rw [← hE] at hann1
    have hE0 : 0 ≤ E := by linarith
    have hB1x : 1 ≤ (B + 1) * (1 + x) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    -- the profile derivatives
    have f1 : |Dyn.profF' ν β x| ≤ 10 := by
      have k1 : |refFaU ν β x| = x * |Dyn.profF' ν β x| := by
        unfold refFaU; rw [abs_neg, abs_mul, abs_of_pos hx0]
      have k2 : |refFaU ν β x| ≤ 5 * (1 + x) := by
        refine q2.trans (mul_le_mul_of_nonneg_left (q1.trans ?_) (by norm_num))
        calc (1 + x) ^ (1 / 4 : ℝ) ≤ (1 + x) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = 1 + x := Real.rpow_one _
      rw [k1] at k2
      have k3 : x * |Dyn.profF' ν β x| ≤ x * 10 := by linarith
      exact le_of_mul_le_mul_left k3 hx0
    have f2 : |Dyn.profW' ν β x| ≤ 10 := by
      have k1 : x * |Dyn.profW' ν β x| = |refFaV ν β x + 2| := by
        unfold refFaV
        rw [sub_add_cancel, abs_neg, abs_mul, abs_of_pos hx0]
      have k2 : |refFaV ν β x + 2| ≤ 7 := (abs_add_le _ _).trans (by rw [abs_two]; linarith)
      rw [← k1] at k2
      have k3 : x * |Dyn.profW' ν β x| ≤ x * 10 := by linarith
      exact le_of_mul_le_mul_left k3 hx0
    -- the derivatives of `Z`
    have dχl : HasDerivAt (fun x : ℝ => χ (l * x)) (deriv χ (l * x) * l) x :=
      HasDerivAt.comp (h₂ := χ) x (hχd.differentiable one_ne_zero _).hasDerivAt
        (by simpa using (hasDerivAt_id x).const_mul l)
    have dU : deriv Zu x = deriv χ (l * x) * l * Dyn.profF ν β x + (χ (l * x) - 1) * Dyn.profF' ν β x := by
      have k1 : Zu =ᶠ[𝓝 x] fun t => (χ (l * t) - 1) * Dyn.profF ν β t := hz.mono fun t ht => ht.1
      rw [k1.deriv_eq]
      exact ((dχl.sub_const 1).mul (hprof β b1 ν hν x).1).deriv
    have dV : deriv Zv x = deriv χ (l * x) * l * (ρ * B + y.yh ν x) + (χ (l * x) - 1) * Dyn.profW' ν β x := by
      have k1 : Zv =ᶠ[𝓝 x] fun t => (χ (l * t) - 1) * (ρ * B + y.yh ν t) := hz.mono fun t ht => ht.2
      rw [k1.deriv_eq]
      have k2 : HasDerivAt (fun x => (ρ : ℝ) * B + y.yh ν x) (Dyn.profW' ν β x) x := by
        have h3 : HasDerivAt (y.yh ν) (Dyn.profW' ν β x) x := by
          unfold ChartState.yh; rw [eβ]; exact (hprof β b1 ν hν x).2.2.1.sub_const _
        exact h3.const_add _
      exact ((dχl.sub_const 1).mul k2).deriv
    obtain ⟨c1, c2⟩ := hM (l * x)
    have c3 : |χ (l * x) - 1| ≤ 1 := by
      obtain ⟨p1, p2⟩ := hχ.2.2.1 (l * x)
      rw [abs_le]; constructor <;> linarith
    have hl2 : l ^ 2 ≤ 1 := pow_le_one₀ hl0.le hl1
    -- one component
    have key : ∀ {s s' Z Z' : ℝ}, |s| ≤ E → |s'| ≤ 10 → Z = (χ (l * x) - 1) * s →
        Z' = deriv χ (l * x) * l * s + (χ (l * x) - 1) * s' →
        |l ^ 2 * deriv (deriv χ) (l * x) * Z + 2 * l * deriv χ (l * x) * Z'| ≤ M * E + 2 * M * (M * E + 10) := by
      intro s s' Z Z' hs hs' hZ1 hZ2
      have k1 : |Z| ≤ E := by
        rw [hZ1, abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) c3).trans hs
      have k2 : |Z'| ≤ M * E + 10 := by
        rw [hZ2]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_mul, abs_of_pos hl0]
          exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) hl1).trans c1) hs (abs_nonneg _) hM0
        · rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) c3).trans hs'
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg l)]
        exact mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) hl2).trans c2) k1 (abs_nonneg _) hM0
      · rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos hl0]
        refine mul_le_mul ?_ k2 (abs_nonneg _) (by positivity)
        have : 2 * l * |deriv χ (l * x)| ≤ 2 * 1 * M := by gcongr
        linarith
    have g1 := key (s := Dyn.profF ν β x) (by linarith) f1 e1 dU
    have g2 := key (s := (ρ : ℝ) * B + y.yh ν x) (by linarith) f2 e2 dV
    have g3 : |cmU ν χ l Zu x| ≤ M * E + 2 * M * (M * E + 10) := by
      unfold cmU
      rw [abs_neg, abs_mul, abs_of_pos hν0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hν.2).trans g1
    have g4 : |cmV χ l Zv x| ≤ M * E + 2 * M * (M * E + 10) := by
      unfold cmV
      rw [abs_neg]; exact g2
    have g5 : M * E + 2 * M * (M * E + 10) ≤ C₁ / 2 * ((B + 1) * (1 + x)) := by
      have e3 : E = (ρ + 65) * ((B + 1) * (1 + x)) := by rw [hE]; ring
      have g6 : 2 * M * 10 ≤ 2 * M * 10 * ((B + 1) * (1 + x)) := le_mul_of_one_le_right (by positivity) hB1x
      rw [hC₁, e3]
      calc _ = M * (ρ + 65) * ((B + 1) * (1 + x)) + 2 * M * (M * (ρ + 65)) * ((B + 1) * (1 + x)) + 2 * M * 10 := by ring
        _ ≤ M * (ρ + 65) * ((B + 1) * (1 + x)) + 2 * M * (M * (ρ + 65)) * ((B + 1) * (1 + x)) +
            2 * M * 10 * ((B + 1) * (1 + x)) := by linarith
        _ = _ := by ring
    calc _ ≤ 2 * (C₁ / 2 * ((B + 1) * (1 + x))) := by linarith
      _ = _ := by ring
  obtain ⟨m1, m2, m3⟩ := htail ha1 hΞ0 (M := C₁ * (B + 1)) (by positivity) mU mV hzero hbd
  exact ⟨m1, m2, m3.trans fin⟩

end ThermoBlowup.Datum
