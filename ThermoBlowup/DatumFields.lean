import ThermoBlowup.FinalAdmissible
import ThermoBlowup.DynCutPrepared
import ThermoBlowup.ChartPart2
import ThermoBlowup.DynVIIA11

/-!
# The cut fields at the initial datum

For the datum `(F₀(α), T₀(α))` of `rc9:datum` and the chart state `(β₀, K₀, h₀(α), k, 0)`:

* `datum_raw`, `datum_cut`: `Z = χ(λ₀·)(S + z) − S`, `V₀ = z + ω` on `[0, ∞)` with `ω = −χ(1 − χ)(f, qΘ + y_h)`;
* `datum_dil`: `DV₀ = Dz + Dω`;
* `tail_small`: `ω`, `Dω` and `(1 − χ(λ₀·))F_a` are smaller than every power of `P` in `X²`.
-/

open Set Filter Topology MeasureTheory
open scoped Real

namespace ThermoBlowup.Datum

open ThermoBlowup.Dyn ThermoBlowup.DynCold ThermoBlowup.ChartC1 ThermoBlowup.Terminal ThermoBlowup.Dyn.Final

/-- The fuel part of `ω = −χ(1 − χ)S`. -/
noncomputable def omU (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (y : ChartState) (x : ℝ) : ℝ :=
  -(χ (y.lam ρ * x) * (1 - χ (y.lam ρ * x))) * Dyn.profF ν y.β x

/-- The temperature part of `ω = −χ(1 − χ)S`. -/
noncomputable def omV (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (y : ChartState) (x : ℝ) : ℝ :=
  -(χ (y.lam ρ * x) * (1 - χ (y.lam ρ * x))) * (y.q * y.Theta ρ + y.yh ν x)

section Formula

variable {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) {χ : ℝ → ℝ}
  (hχ : IsPhysCutoff C.R χ) (hν0 : 0 < ν) {β₀ K₀ : ℝ} (hβ₀ : βmin ≤ β₀) (hβ : 0 < β₀) (hK : 0 < K₀) (α : Fin 4 → ℝ) (k : ℝ)

/-- The chart state of the datum. -/
noncomputable def yD (PF : ProfileFamily ν wPin βmin) (K₀ : ℝ) (hβ₀ : βmin ≤ β₀) (α : Fin 4 → ℝ) (k : ℝ) : ChartState :=
  ⟨β₀, K₀, familyH0 PF β₀ hβ₀ α, k, 0⟩

include hν0 hβ hK

/-- **The raw fields of the datum**: `Z = χ(λ₀x)(S + z) − S`. -/
lemma datum_raw {x : ℝ} (hx : 0 ≤ x) :
    (yD PF K₀ hβ₀ α k).rawZu ν ρ (fun _ X => familyF0 PF ρ C χ β₀ K₀ hβ₀ α X) x =
      χ ((yD PF K₀ hβ₀ α k).lam ρ * x) * (Dyn.profF ν β₀ x + (familyZ PF C β₀ hβ₀ α).1 x) - Dyn.profF ν β₀ x ∧
    (yD PF K₀ hβ₀ α k).rawZv ν ρ (fun _ X => familyT0 PF ρ C χ β₀ K₀ hβ₀ α X) x =
      χ ((yD PF K₀ hβ₀ α k).lam ρ * x) * ((yD PF K₀ hβ₀ α k).q * (yD PF K₀ hβ₀ α k).Theta ρ +
        (yD PF K₀ hβ₀ α k).yh ν x + (familyZ PF C β₀ hβ₀ α).2 x) -
        ((yD PF K₀ hβ₀ α k).q * (yD PF K₀ hβ₀ α k).Theta ρ + (yD PF K₀ hβ₀ α k).yh ν x) := by
  have hl0 : 0 < (yD PF K₀ hβ₀ α k).lam ρ := Real.exp_pos _
  have hq0 : 0 < (yD PF K₀ hβ₀ α k).q := div_pos hβ hK
  have hl : (initStateOfAlpha PF β₀ K₀ hβ₀ α).lam ρ = (yD PF K₀ hβ₀ α k).lam ρ := rfl
  have hq : (initStateOfAlpha PF β₀ K₀ hβ₀ α).q = (yD PF K₀ hβ₀ α k).q := rfl
  have hΘ : (initStateOfAlpha PF β₀ K₀ hβ₀ α).Theta ρ = (yD PF K₀ hβ₀ α k).Theta ρ := rfl
  have hyh : (initStateOfAlpha PF β₀ K₀ hβ₀ α).yh ν = (yD PF K₀ hβ₀ α k).yh ν := rfl
  have hX : |(yD PF K₀ hβ₀ α k).lam ρ * x| / (yD PF K₀ hβ₀ α k).lam ρ = x := by
    rw [abs_of_nonneg (mul_nonneg hl0.le hx), mul_div_cancel_left₀ _ hl0.ne']
  constructor
  · unfold ChartState.rawZu familyF0
    dsimp only
    rw [hl, hq, hX]
    have hβe : (yD PF K₀ hβ₀ α k).β = β₀ := rfl
    rw [hβe]
    field_simp
  · unfold ChartState.rawZv familyT0
    dsimp only
    rw [hl, hq, hΘ, hyh, hX]
    have e : Dyn.profW ν (yD PF K₀ hβ₀ α k).β x = (yD PF K₀ hβ₀ α k).yh ν x + (yD PF K₀ hβ₀ α k).Wh := by
      unfold ChartState.yh; ring
    rw [e]
    field_simp
    ring

include hχ

/-- **The cut fields of the datum**: `V₀ = z + ω` on `[0, ∞)`, as soon as `z` vanishes beyond the radius `Ξ₀`. -/
lemma datum_cut (hXi : C.Xc + 1 ≤ (yD PF K₀ hβ₀ α k).Xi ρ C.R) {x : ℝ} (hx : 0 ≤ x) :
    (yD PF K₀ hβ₀ α k).cutVu ν ρ χ (fun _ X => familyF0 PF ρ C χ β₀ K₀ hβ₀ α X) x =
      (familyZ PF C β₀ hβ₀ α).1 x + omU ν ρ χ (yD PF K₀ hβ₀ α k) x ∧
    (yD PF K₀ hβ₀ α k).cutVv ν ρ χ (fun _ X => familyT0 PF ρ C χ β₀ K₀ hβ₀ α X) x =
      (familyZ PF C β₀ hβ₀ α).2 x + omV ν ρ χ (yD PF K₀ hβ₀ α k) x := by
  obtain ⟨r1, r2⟩ := datum_raw PF ρ C (χ := χ) hν0 hβ₀ hβ hK α k hx
  have hl0 : 0 < (yD PF K₀ hβ₀ α k).lam ρ := Real.exp_pos _
  have hz : (χ ((yD PF K₀ hβ₀ α k).lam ρ * x) = 1) ∨
      ((familyZ PF C β₀ hβ₀ α).1 x = 0 ∧ (familyZ PF C β₀ hβ₀ α).2 x = 0) := by
    rcases le_or_gt x ((yD PF K₀ hβ₀ α k).Xi ρ C.R) with h1 | h1
    · refine Or.inl (hχ.2.2.2.1 _ ?_)
      unfold ChartState.Xi at h1
      rw [le_div_iff₀ hl0] at h1
      rw [abs_of_nonneg (mul_nonneg hl0.le hx)]; linarith
    · exact Or.inr ⟨VIIC.familyZ_far_fuel_zero PF C β₀ hβ₀ α (hXi.trans h1.le),
        VIIC.familyZ_far_temp_zero PF C β₀ hβ₀ α (hXi.trans h1.le)⟩
  constructor
  · unfold ChartState.cutVu omU
    rw [r1, show (yD PF K₀ hβ₀ α k).β = β₀ from rfl]
    rcases hz with h | ⟨h, -⟩
    · rw [h]; ring
    · rw [h]; ring
  · unfold ChartState.cutVv omV
    rw [r2]
    rcases hz with h | ⟨-, h⟩
    · rw [h]; ring
    · rw [h]; ring

end Formula

/-! ### The tail beyond the physical radius -/

/-- A measurable pair with a polynomial bound lies in every Gaussian space. -/
lemma inL2_of_meas {u : ℝ → ℝ} (hu : Measurable u) {M : ℝ} (k : ℕ) (h : ∀ x ≥ 0, |u x| ≤ M * (1 + x) ^ k) : InL2 u :=
  fun _ hb => VIIA.memLp_ouMeasure_of_poly_bound (M := M) hb k hu h

/-- **A field supported in `x ≥ Ξ` with linear growth `M(1 + x)` has `X²` norm at most `CM/Ξ`.** -/
lemma tail_norm : ∃ C : ℝ, 0 < C ∧ ∀ {a Ξ M : ℝ} {u v : ℝ → ℝ}, 1 ≤ a → 0 < Ξ → 0 ≤ M → Measurable u → Measurable v →
    (∀ x, 0 ≤ x → x < Ξ → u x = 0 ∧ v x = 0) → (∀ x, Ξ ≤ x → |u x| + |v x| ≤ M * (1 + x)) →
    InL2 u ∧ InL2 v ∧ x2Norm a u v ≤ C * (M / Ξ) := by
  refine ⟨√(∫ x in Ioi (0 : ℝ), (1 + x) ^ ((2 * 2 : ℕ) : ℝ) * gw 1 x) + 1, by positivity, ?_⟩
  intro a Ξ M u v ha hΞ hM hu hv h0 h1
  have key : ∀ x ≥ 0, |u x| + |v x| ≤ M / Ξ * (1 + x) ^ 2 := by
    intro x hx
    rcases lt_or_ge x Ξ with h | h
    · obtain ⟨e1, e2⟩ := h0 x hx h
      rw [e1, e2, abs_zero, add_zero]; positivity
    · refine (h1 x h).trans ?_
      have h2 : 1 ≤ (1 + x) / Ξ := by rw [le_div_iff₀ hΞ]; linarith
      have h3 : M * (1 + x) * 1 ≤ M * (1 + x) * ((1 + x) / Ξ) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg hM (by linarith))
      calc M * (1 + x) = M * (1 + x) * 1 := by ring
        _ ≤ M * (1 + x) * ((1 + x) / Ξ) := h3
        _ = M / Ξ * (1 + x) ^ 2 := by ring
  refine ⟨inL2_of_meas (M := M / Ξ) hu 2 fun x hx => ?_, inL2_of_meas (M := M / Ξ) hv 2 fun x hx => ?_, ?_⟩
  · exact (le_add_of_nonneg_right (abs_nonneg _)).trans (key x hx)
  · exact (le_add_of_nonneg_left (abs_nonneg _)).trans (key x hx)
  · have h2 := VIIA.x2Norm_le_of_poly_bound ha (div_nonneg hM hΞ.le) 2 hu hv key
    have h3 : 0 ≤ M / Ξ := div_nonneg hM hΞ.le
    refine h2.trans ?_
    rw [add_mul, one_mul, mul_comm]
    exact le_add_of_nonneg_right h3

/-- **The physical radius `Ξ = R/λ` is larger than `(B + 1)P^q`** for every `q`, uniformly for `K ≤ K₊`, `|h| ≤ 1`. -/
lemma ev_Xi {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {ρ : ℕ} (hρ : 2 ≤ ρ) {R Kplus : ℝ} (hR : 0 < R) (hKp : 0 < Kplus)
    {q : ℝ} (hq : 0 ≤ q) : ∀ᶠ β in atTop, ∀ K, 0 < K → K ≤ Kplus → ∀ h : ℝ, |h| ≤ 1 → ∀ k τ : ℝ,
      0 < chartB ρ β K ∧ (chartB ρ β K + 1) * Dyn.refP ν β ^ q ≤ (⟨β, K, h, k, τ⟩ : ChartState).Xi ρ R := by
  have hlog : ∀ᶠ β : ℝ in atTop, |Real.log R| + 1 ≤ Real.log β :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [ev_B hν hρ hKp (4 * (2 * q + 4)), ev_B hν hρ hKp 12, ev_scales hν, ev_logP hν, ev_logP3 hν 0, hlog]
    with β h1 h9 ⟨s1, s2, s3, s4, s5, _⟩ hW hW3 hl K hK hK1 h hh k τ
  have hβ0 : 0 < β := by linarith
  have hP0 : 0 < Dyn.refP ν β := by linarith
  obtain ⟨B, hB⟩ : ∃ B, B = chartB ρ β K := ⟨_, rfl⟩
  have b1 : 4 * (2 * q + 4) * Real.log β ≤ B := by rw [hB]; exact (h1 K hK hK1).1
  have b2 : 12 ≤ B := by rw [hB]; exact (h9 K hK hK1).2
  rw [← hB]
  refine ⟨by linarith, ?_⟩
  have hlB : Real.log (B + 1) ≤ B / 4 := by
    have e4 : Real.log ((B + 1) / 8) ≤ (B + 1) / 8 - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have e5 : Real.log (B + 1) = Real.log ((B + 1) / 8) + Real.log 8 := by
      rw [Real.log_div (by linarith) (by norm_num)]; ring
    have e6 : Real.log 8 ≤ 2.0795 := by
      have : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
      rw [this]; linarith [Real.log_two_lt_d9]
    linarith
  unfold ChartState.Xi ChartState.lam
  dsimp only
  rw [← hB, div_eq_mul_inv, ← Real.exp_neg]
  have hlP : Real.log (Dyn.refP ν β) ≤ 2 * Real.log β := by linarith
  have e1 : (B + 1) * Dyn.refP ν β ^ q = Real.exp (Real.log (B + 1) + q * Real.log (Dyn.refP ν β)) := by
    rw [Real.exp_add, Real.exp_log (by linarith), Real.rpow_def_of_pos hP0, mul_comm q]
  have e2 : R = Real.exp (Real.log R) := (Real.exp_log hR).symm
  rw [e1]
  calc Real.exp (Real.log (B + 1) + q * Real.log (Dyn.refP ν β))
      ≤ Real.exp (Real.log R + -((calW β - B) / 2 + h)) := by
        apply Real.exp_le_exp.mpr
        have c1 := mul_le_mul_of_nonneg_left hlP hq
        have c2 := (abs_le.mp hh).2
        have c3 := neg_abs_le (Real.log R)
        have c4 : calW β ≤ 3 * Real.log β := by linarith [hW.2]
        have c5 : 0 ≤ q * Real.log β := mul_nonneg hq (by linarith)
        nlinarith
    _ = R * Real.exp (-((calW β - B) / 2 + h)) := by rw [Real.exp_add, Real.exp_log hR]

/-- `qΘ = ρB`. -/
lemma qTheta {ρ : ℕ} (hρ : 2 ≤ ρ) (y : ChartState) (hβ : 0 < y.β) (hK : 0 < y.K) :
    y.q * y.Theta ρ = ρ * y.B ρ := by
  obtain ⟨hΘ0, hqΘ', hΘB'⟩ := theta_facts hρ hβ hK
  have hΘ0' : 0 < y.Theta ρ := hΘ0
  have h1 : y.q = (ρ : ℝ) * y.Theta ρ ^ ((ρ : ℝ) - 1) := hqΘ'
  have h2 : y.B ρ = y.Theta ρ ^ (ρ : ℝ) := hΘB'.symm
  rw [h1, h2, mul_assoc, ← Real.rpow_add_one hΘ0'.ne']; congr 2; ring

/-- The derivative of the cutoff in logarithmic coordinates is bounded. -/
lemma cutoff_dil_bound {R : ℝ} {χ : ℝ → ℝ} (hχ : IsPhysCutoff R χ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ X, |X * deriv χ X| ≤ M := by
  have h1 : ContDiff ℝ 1 χ := by exact_mod_cast contDiff_infty.mp hχ.1 1
  have hc : Continuous fun X => X * deriv χ X := continuous_id.mul (h1.continuous_deriv le_rfl)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -(2 * |R| + 1)) (b := 2 * |R| + 1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|M|, abs_nonneg _, fun X => ?_⟩
  by_cases h : |X| ≤ 2 * |R| + 1
  · exact ((hM X (abs_le.mp h)).trans (le_abs_self M))
  · push Not at h
    have h2 : (χ : ℝ → ℝ) =ᶠ[𝓝 X] fun _ => 0 := by
      have : {Y : ℝ | 2 * |R| < |Y|} ∈ 𝓝 X := (isOpen_lt continuous_const continuous_abs).mem_nhds (by
        show 2 * |R| < |X|; linarith)
      filter_upwards [this] with Y hY
      exact hχ.2.2.2.2 Y (le_of_lt (lt_of_le_of_lt (by linarith [le_abs_self R]) hY))
    rw [h2.deriv_eq, deriv_const, mul_zero, abs_zero]; exact abs_nonneg _

set_option maxHeartbeats 1000000 in
/-- **The tail fields are smaller than every power of `P`** in `X²`: `ω`, `Dω`, `(1 − χ(λ·))F_a`. -/
theorem tail_small {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {ρ : ℕ} (hρ : 2 ≤ ρ) {R Kplus : ℝ} (hR : 0 < R)
    (hKp : 0 < Kplus) {χ : ℝ → ℝ} (hχ : IsPhysCutoff R χ) {H : ℝ} (hH : 0 ≤ H) :
    ∀ᶠ β in atTop, ∀ K, 0 < K → K ≤ Kplus → ∀ h : ℝ, |h| ≤ 1 → ∀ k τ : ℝ, ∀ y : ChartState, y = ⟨β, K, h, k, τ⟩ →
      (InL2 (omU ν ρ χ y) ∧ InL2 (omV ν ρ χ y) ∧
        x2Norm (refA ν β) (omU ν ρ χ y) (omV ν ρ χ y) ≤ Dyn.refP ν β ^ (-H)) ∧
      (InL2 (Dyn.dilOp (omU ν ρ χ y)) ∧ InL2 (Dyn.dilOp (omV ν ρ χ y)) ∧
        x2Norm (refA ν β) (Dyn.dilOp (omU ν ρ χ y)) (Dyn.dilOp (omV ν ρ χ y)) ≤ Dyn.refP ν β ^ (-H)) ∧
      (InL2 (fun x => (1 - χ (y.lam ρ * x)) * refFaU ν β x) ∧ InL2 (fun x => (1 - χ (y.lam ρ * x)) * refFaV ν β x) ∧
        x2Norm (refA ν β) (fun x => (1 - χ (y.lam ρ * x)) * refFaU ν β x)
          (fun x => (1 - χ (y.lam ρ * x)) * refFaV ν β x) ≤ Dyn.refP ν β ^ (-H)) := by
  obtain ⟨Ct, hCt, htail⟩ := tail_norm
  obtain ⟨M, hM0, hM⟩ := cutoff_dil_bound hχ
  obtain ⟨βp, hprof⟩ := profile_derivs
  obtain ⟨βe, henv⟩ := ref_far_envelopes
  have hρ0 : (0 : ℝ) ≤ ρ := Nat.cast_nonneg _
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = (M + 1) * (ρ + 65) + 12 := ⟨_, rfl⟩
  have hC₁0 : 0 < C₁ := by rw [hC₁]; positivity
  filter_upwards [eventually_ge_atTop βp, eventually_ge_atTop βe, eventually_ge_atTop (Ct * C₁),
    annulus_envelope hν hρ (R := R) (Kplus := Kplus) (Xc := 1) hR hKp, ev_Xi hν hρ hR hKp (q := H + 1) (by linarith),
    ev_scales hν] with β b1 b2 b3 hann hXi ⟨s1, s2, s3, s4, s5, _⟩ K hK hK1 h hh k τ y hy
  have hβ0 : 0 < β := by linarith
  have ha1 : 1 ≤ refA ν β := by linarith
  have hP0 : 0 < Dyn.refP ν β := by linarith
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
  rw [← hΞe] at hΞ2 hannx hΞ
  rw [← hBe] at hB0 hannx hΞ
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
  -- the cutoff
  have hχd : ContDiff ℝ 1 χ := by exact_mod_cast contDiff_infty.mp hχ.1 1
  have cχ : Continuous χ := hχ.1.continuous
  have one_near : ∀ x, 0 ≤ x → x < Ξ → ∀ᶠ z in 𝓝 x, χ (l * z) = 1 := by
    intro x hx hx1
    have h1 : l * x < R := by
      rw [hΞe] at hx1; unfold ChartState.Xi at hx1
      rw [← hl, lt_div_iff₀ hl0] at hx1; linarith
    have h2 : {z : ℝ | |l * z| < R} ∈ 𝓝 x := (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by
      show |l * x| < R; rw [abs_of_nonneg (mul_nonneg hl0.le hx)]; exact h1)
    filter_upwards [h2] with z hz using hχ.2.2.2.1 _ (le_of_lt hz)
  have χ01 : ∀ x, |1 - χ (l * x)| ≤ 1 ∧ |χ (l * x) * (1 - χ (l * x))| ≤ 1 ∧ |1 - 2 * χ (l * x)| ≤ 1 := by
    intro x
    obtain ⟨p1, p2⟩ := hχ.2.2.1 (l * x)
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_of_nonneg (mul_nonneg p1 (by linarith))]
      exact mul_le_one₀ p2 (by linarith) (by linarith)
    · rw [abs_le]; constructor <;> linarith
  -- regularity of the profile
  have cf : Continuous (Dyn.profF ν β) := continuous_iff_continuousAt.mpr fun x => (hprof β b1 ν hν x).1.continuousAt
  have cw : Continuous (Dyn.profW ν β) := continuous_iff_continuousAt.mpr fun x => (hprof β b1 ν hν x).2.2.1.continuousAt
  have cf' : Continuous (Dyn.profF' ν β) := continuous_iff_continuousAt.mpr fun x => (hprof β b1 ν hν x).2.1.continuousAt
  have cw' : Continuous (Dyn.profW' ν β) := continuous_iff_continuousAt.mpr fun x => (hprof β b1 ν hν x).2.2.2.continuousAt
  have cl : Continuous fun x : ℝ => χ (l * x) := cχ.comp (continuous_const.mul continuous_id)
  have cyh : Continuous (y.yh ν) := by
    unfold ChartState.yh; rw [eβ]; exact cw.sub continuous_const
  have eoU : omU ν ρ χ y = fun x => -(χ (l * x) * (1 - χ (l * x))) * Dyn.profF ν β x := by
    funext x; unfold omU; rw [← hl, eβ]
  have eoV : omV ν ρ χ y = fun x => -(χ (l * x) * (1 - χ (l * x))) * (ρ * B + y.yh ν x) := by
    funext x; unfold omV; rw [← hl, hq]
  have coU : Continuous (omU ν ρ χ y) := by rw [eoU]; exact ((cl.mul (continuous_const.sub cl)).neg).mul cf
  have coV : Continuous (omV ν ρ χ y) := by
    rw [eoV]; exact ((cl.mul (continuous_const.sub cl)).neg).mul (continuous_const.add cyh)
  have envx : ∀ x, Ξ ≤ x → |Dyn.profF ν β x| + |(ρ : ℝ) * B + y.yh ν x| ≤ (ρ + 65) * (B + 1) * (1 + x) := hannx
  have Fax : ∀ x, Ξ ≤ x → |refFaU ν β x| ≤ 5 * (1 + x) ∧ |refFaV ν β x| ≤ 5 := by
    intro x hx
    obtain ⟨-, q1, q2, q3, -⟩ := henvx x (by linarith)
    refine ⟨q2.trans (mul_le_mul_of_nonneg_left (q1.trans ?_) (by norm_num)), q3⟩
    have hx0 : 1 ≤ 1 + x := by linarith
    calc (1 + x) ^ (1 / 4 : ℝ) ≤ (1 + x) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx0 (by norm_num)
      _ = 1 + x := Real.rpow_one _
  have hB1 : 1 ≤ B + 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨m1, m2, m3⟩ := htail ha1 hΞ0 (M := C₁ * (B + 1)) (by positivity) coU.measurable coV.measurable
      (fun x hx hx1 => by
        have h1 := (one_near x hx hx1).self_of_nhds
        rw [eoU, eoV]; simp only [h1]; constructor <;> ring) (fun x hx => by
        have h1 := envx x hx
        have hx0 : 0 < 1 + x := by linarith
        rw [eoU, eoV]
        simp only [abs_mul, abs_neg]
        have h2 := (χ01 x).2.1
        rw [abs_mul] at h2
        have h3 := mul_le_mul_of_nonneg_right h2 (abs_nonneg (Dyn.profF ν β x))
        have h4 := mul_le_mul_of_nonneg_right h2 (abs_nonneg ((ρ : ℝ) * B + y.yh ν x))
        have h5 : (ρ + 65) * (B + 1) * (1 + x) ≤ C₁ * (B + 1) * (1 + x) := by
          apply mul_le_mul_of_nonneg_right _ hx0.le
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          rw [hC₁]; nlinarith
        linarith)
    exact ⟨m1, m2, m3.trans fin⟩
  · have dU : ∀ x, HasDerivAt (omU ν ρ χ y) (-(deriv χ (l * x) * l * (1 - 2 * χ (l * x))) * Dyn.profF ν β x +
        -(χ (l * x) * (1 - χ (l * x))) * Dyn.profF' ν β x) x := by
      intro x
      have h1 : HasDerivAt (fun x : ℝ => χ (l * x)) (deriv χ (l * x) * l) x :=
        HasDerivAt.comp (h₂ := χ) x (hχd.differentiable one_ne_zero _).hasDerivAt
          (by simpa using (hasDerivAt_id x).const_mul l)
      rw [eoU]
      refine ((h1.mul (h1.const_sub 1)).neg.mul (hprof β b1 ν hν x).1).congr_deriv ?_
      simp only [Pi.neg_apply, Pi.mul_apply]; ring
    have dV : ∀ x, HasDerivAt (omV ν ρ χ y) (-(deriv χ (l * x) * l * (1 - 2 * χ (l * x))) * (ρ * B + y.yh ν x) +
        -(χ (l * x) * (1 - χ (l * x))) * Dyn.profW' ν β x) x := by
      intro x
      have h1 : HasDerivAt (fun x : ℝ => χ (l * x)) (deriv χ (l * x) * l) x :=
        HasDerivAt.comp (h₂ := χ) x (hχd.differentiable one_ne_zero _).hasDerivAt
          (by simpa using (hasDerivAt_id x).const_mul l)
      have h2 : HasDerivAt (fun x => (ρ : ℝ) * B + y.yh ν x) (Dyn.profW' ν β x) x := by
        have h3 : HasDerivAt (y.yh ν) (Dyn.profW' ν β x) x := by
          unfold ChartState.yh; rw [eβ]; exact (hprof β b1 ν hν x).2.2.1.sub_const _
        exact h3.const_add _
      rw [eoV]
      refine ((h1.mul (h1.const_sub 1)).neg.mul h2).congr_deriv ?_
      simp only [Pi.neg_apply, Pi.mul_apply]; ring
    obtain ⟨m1, m2, m3⟩ := htail ha1 hΞ0 (M := C₁ * (B + 1)) (by positivity)
      (u := Dyn.dilOp (omU ν ρ χ y)) (v := Dyn.dilOp (omV ν ρ χ y))
      ((measurable_id.mul (measurable_deriv _)).neg) ((measurable_id.mul (measurable_deriv _)).neg)
      (fun x hx hx1 => by
        have h1 := one_near x hx hx1
        have e1 : omU ν ρ χ y =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [h1] with z hz; rw [eoU]; simp only [hz]; ring
        have e2 : omV ν ρ χ y =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [h1] with z hz; rw [eoV]; simp only [hz]; ring
        unfold Dyn.dilOp
        rw [e1.deriv_eq, e2.deriv_eq]; simp) (fun x hx => by
        have h1 := envx x hx
        obtain ⟨f1, f2⟩ := Fax x hx
        have hx0 : 0 < 1 + x := by linarith
        have k1 : Dyn.dilOp (omU ν ρ χ y) x = l * x * deriv χ (l * x) * (1 - 2 * χ (l * x)) * Dyn.profF ν β x -
            χ (l * x) * (1 - χ (l * x)) * refFaU ν β x := by
          unfold Dyn.dilOp refFaU; rw [(dU x).deriv]; ring
        have k2 : Dyn.dilOp (omV ν ρ χ y) x = l * x * deriv χ (l * x) * (1 - 2 * χ (l * x)) * (ρ * B + y.yh ν x) -
            χ (l * x) * (1 - χ (l * x)) * (refFaV ν β x + 2) := by
          unfold Dyn.dilOp refFaV; rw [(dV x).deriv]; ring
        have q0 : |l * x * deriv χ (l * x) * (1 - 2 * χ (l * x))| ≤ M := by
          rw [abs_mul]
          calc |l * x * deriv χ (l * x)| * |1 - 2 * χ (l * x)| ≤ M * 1 :=
                mul_le_mul (hM _) (χ01 x).2.2 (abs_nonneg _) hM0
            _ = M := mul_one M
        have q1 : |Dyn.dilOp (omU ν ρ χ y) x| ≤ M * |Dyn.profF ν β x| + 5 * (1 + x) := by
          rw [k1]
          refine (abs_sub _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]; exact mul_le_mul_of_nonneg_right q0 (abs_nonneg _)
          · rw [abs_mul]
            calc |χ (l * x) * (1 - χ (l * x))| * |refFaU ν β x| ≤ 1 * (5 * (1 + x)) :=
                  mul_le_mul (χ01 x).2.1 f1 (abs_nonneg _) zero_le_one
              _ = _ := one_mul _
        have q2 : |Dyn.dilOp (omV ν ρ χ y) x| ≤ M * |(ρ : ℝ) * B + y.yh ν x| + 7 := by
          rw [k2]
          refine (abs_sub _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]; exact mul_le_mul_of_nonneg_right q0 (abs_nonneg _)
          · rw [abs_mul]
            have f3 : |refFaV ν β x + 2| ≤ 7 := (abs_add_le _ _).trans (by rw [abs_two]; linarith)
            calc |χ (l * x) * (1 - χ (l * x))| * |refFaV ν β x + 2| ≤ 1 * 7 :=
                  mul_le_mul (χ01 x).2.1 f3 (abs_nonneg _) zero_le_one
              _ = _ := one_mul _
        have q3 := mul_le_mul_of_nonneg_left h1 hM0
        have q4 : 12 * (1 + x) ≤ 12 * (B + 1) * (1 + x) := by nlinarith
        have q5 : 0 ≤ (ρ + 65) * (B + 1) * (1 + x) := by positivity
        have q6 : C₁ * (B + 1) * (1 + x) = M * ((ρ + 65) * (B + 1) * (1 + x)) + (ρ + 65) * (B + 1) * (1 + x) +
            12 * (B + 1) * (1 + x) := by rw [hC₁]; ring
        rw [q6]
        linarith)
    exact ⟨m1, m2, m3.trans fin⟩
  · have e1 : refFaU ν β = fun x => -(x * Dyn.profF' ν β x) := rfl
    have e2 : refFaV ν β = fun x => -(x * Dyn.profW' ν β x) - 2 := rfl
    have cU : Continuous (refFaU ν β) := by rw [e1]; exact (continuous_id.mul cf').neg
    have cV : Continuous (refFaV ν β) := by rw [e2]; exact ((continuous_id.mul cw').neg).sub continuous_const
    rw [← hl]
    obtain ⟨m1, m2, m3⟩ := htail ha1 hΞ0 (M := C₁ * (B + 1)) (by positivity)
      (u := fun x => (1 - χ (l * x)) * refFaU ν β x) (v := fun x => (1 - χ (l * x)) * refFaV ν β x)
      ((continuous_const.sub cl).mul cU).measurable ((continuous_const.sub cl).mul cV).measurable
      (fun x hx hx1 => by
        have h1 := (one_near x hx hx1).self_of_nhds
        simp only [h1]; constructor <;> ring) (fun x hx => by
        obtain ⟨f1, f2⟩ := Fax x hx
        have hx0 : 0 < 1 + x := by linarith
        have h2 := (χ01 x).1
        have q1 : |(1 - χ (l * x)) * refFaU ν β x| ≤ 5 * (1 + x) := by
          rw [abs_mul]
          calc |1 - χ (l * x)| * |refFaU ν β x| ≤ 1 * (5 * (1 + x)) := mul_le_mul h2 f1 (abs_nonneg _) zero_le_one
            _ = _ := one_mul _
        have q2 : |(1 - χ (l * x)) * refFaV ν β x| ≤ 5 := by
          rw [abs_mul]
          calc |1 - χ (l * x)| * |refFaV ν β x| ≤ 1 * 5 := mul_le_mul h2 f2 (abs_nonneg _) zero_le_one
            _ = _ := one_mul _
        have q4 : 12 * (1 + x) ≤ 12 * (B + 1) * (1 + x) := by nlinarith
        have q5 : 12 * (B + 1) * (1 + x) ≤ C₁ * (B + 1) * (1 + x) := by
          apply mul_le_mul_of_nonneg_right _ hx0.le
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          rw [hC₁]; nlinarith
        linarith)
    exact ⟨m1, m2, m3.trans fin⟩

end ThermoBlowup.Datum
