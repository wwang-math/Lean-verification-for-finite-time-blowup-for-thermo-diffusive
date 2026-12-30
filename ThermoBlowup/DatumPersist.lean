import ThermoBlowup.DatumShape
import ThermoBlowup.DynVIIC1

/-!
# The solution keeps the form of the datum

The last statement of the subsection "Fuel and temperature in the selected datum" of the paper: in the chart of Section
`fimiv7:corrections` the solution keeps the form of the datum, with `β(s) → ∞` in place of `β₀`: two reaction layers at
`X = ±λ(s)` close a pocket of fuel while the temperature `Θ(s)` of the layers increases without bound.

* `classical_even`: classical solutions with admissible data are even;
* `state_form`: the form at one chart state for which the regional bounds (N1)–(N3) hold;
* `KeepsForm`, `keepsForm_of_regional`: the form along a chart trajectory with (H2) for all times and `β(s) → ∞`.
-/

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ThermoBlowup.Dyn.DatumShape

open ThermoBlowup

/-- A classical solution with admissible data is even. -/
theorem classical_even {ν : ℝ} (hν : 0 < ν) {ρ : ℕ} {F₀ T₀ : ℝ → ℝ} (hF₀ : IsAdmissibleDatum F₀)
    (hT₀ : IsAdmissibleDatum T₀) {τ : ℝ} {F T : ℝ → ℝ → ℝ} (h : IsClassicalSolution ν (expPow ρ) F₀ T₀ τ F T) :
    ∀ t ∈ Ico 0 τ, ∀ X, F t (-X) = F t X ∧ T t (-X) = T t X := by
  obtain ⟨MF0, MF1, hCF⟩ := VIIB.c1Data_of_isAdmissibleDatum hF₀
  obtain ⟨MT0, MT1, hCT⟩ := VIIB.c1Data_of_isAdmissibleDatum hT₀
  have hCF' : C1Data (max MF0 MT0) (max MF1 MT1) F₀ (deriv F₀) :=
    ⟨hCF.cont, hCF.deriv, hCF.cont', fun y => (hCF.bdd y).trans (le_max_left _ _),
      fun y => (hCF.bdd' y).trans (le_max_left _ _)⟩
  have hCT' : C1Data (max MF0 MT0) (max MF1 MT1) T₀ (deriv T₀) :=
    ⟨hCT.cont, hCT.deriv, hCT.cont', fun y => (hCT.bdd y).trans (le_max_right _ _),
      fun y => (hCT.bdd' y).trans (le_max_right _ _)⟩
  obtain ⟨τs, F', T', -, huniq, -, -, heven⟩ :=
    physical_flow hν ((VIIC.contDiff_expPow ρ).of_le (by simp)) (VIIC.expPow_nonneg ρ) hCF' hCT' hF₀.nonneg hT₀.nonneg
  obtain ⟨hle, heq⟩ := huniq τ F T h
  intro t ht X
  have hlt : (t : EReal) < τs := lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ht.2) hle
  obtain ⟨e1, e2⟩ := heven hF₀.even hT₀.even t ht.1 hlt X
  rw [(heq t ht (-X)).1, (heq t ht (-X)).2, (heq t ht X).1, (heq t ht X).2]
  exact ⟨e1, e2⟩

/-- `(κ log P + 2)/P ≤ δ` for all large `β`. -/
private lemma ev_cut {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {κ δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ β in atTop, (κ * Real.log (refP ν β) + 2) / refP ν β ≤ δ := by
  have h1 : Tendsto (fun P : ℝ => (κ * Real.log P + 2) / P) atTop (𝓝 0) := by
    have h2 : Tendsto (fun P : ℝ => Real.log P / P) atTop (𝓝 0) := by
      have := (isLittleO_log_rpow_atTop (r := 1) one_pos).tendsto_div_nhds_zero
      simpa only [Real.rpow_one] using this
    have h3 := (h2.const_mul κ).add ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 2)
    rw [mul_zero, mul_zero, add_zero] at h3
    refine h3.congr fun P => ?_
    rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  have h2 : Tendsto (fun β => refP ν β) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [Terminal.ev_scales hν] with β h
    exact h.2.2.2.2.1
  exact (h1.comp h2).eventually (ge_mem_nhds hδ)

/-- Bernoulli: `Q_B(z) ≥ 0` for `z ≥ −2ρB`. -/
private lemma lawQB_nonneg {ρ : ℕ} (hρ : 2 ≤ ρ) {B z : ℝ} (hB : 0 < B) (hz : -(2 * B) ≤ z) : 0 ≤ lawQB ρ B z := by
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have h1 : -2 ≤ z / ((ρ : ℝ) * B) := by
    rw [le_div_iff₀ (by positivity)]
    have : (2 : ℝ) * B ≤ 2 * (ρ * B) := by nlinarith only [hB, hρ2]
    linarith only [this, hz]
  have h2 := one_add_mul_le_pow h1 ρ
  unfold lawQB
  have e : (ρ : ℝ) * (z / ((ρ : ℝ) * B)) = z / B := by field_simp
  rw [e] at h2
  have h3 : B * (z / B) ≤ B * ((1 + z / ((ρ : ℝ) * B)) ^ ρ - 1) :=
    mul_le_mul_of_nonneg_left (by linarith only [h2]) hB.le
  rw [mul_div_cancel₀ _ hB.ne'] at h3
  linarith only [h3]

set_option maxHeartbeats 1600000 in
/-- **The form of the solution at one chart state.** For all large `β`, at every chart state with `0 < K ≤ K_+`,
`|h| ≤ 1/4` at which the regional bounds (N1)–(N3) hold: `λ ≤ e^{−B/4}`; the fuel is `K + o(1)` for `|X| ≤ (1 − δ)λ` and
`o(1)` for `(1 + δ)λ ≤ |X| ≤ Mλ`; the temperature differs from `Θ` by at most `12K_+ log β` for `|X| ≤ λ`, and
`T = Θ − q⁻¹[2 log(|X|/λ) + O(1)]` for `λ ≤ |X| ≤ Mλ`. -/
theorem state_form {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) {ρ : ℕ} (hρ : 2 ≤ ρ) (C : CutsData) (χ : ℝ → ℝ)
    (M₀ Nδ Nn : PosPoly) {Cstar S0 : ℝ} (hCs : 0 < Cstar) {Kp : ℝ} (hKp : 0 < Kp) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hδ1 : δ < 1) (M : ℝ) :
    ∀ᶠ β in atTop, ∀ (y : ChartState) (F T : ℝ → ℝ → ℝ), y.β = β → 0 < y.K → y.K ≤ Kp → |y.h| ≤ 1 / 4 →
      NonlinearInputsN1_N5 ν ρ C χ M₀ Nδ Nn Cstar S0 F T y → Differentiable ℝ (F y.τ) →
      (∀ X, F y.τ (-X) = F y.τ X ∧ T y.τ (-X) = T y.τ X) →
      y.lam ρ ≤ Real.exp (-(chartB ρ y.β y.K / 4)) ∧
      (∀ X, |X| ≤ (1 - δ) * y.lam ρ → |F y.τ X - y.K| ≤ ε) ∧
      (∀ X, (1 + δ) * y.lam ρ ≤ |X| → |X| ≤ M * y.lam ρ → 0 ≤ F y.τ X ∧ F y.τ X ≤ ε) ∧
      (∀ X, |X| ≤ y.lam ρ → |T y.τ X - y.Theta ρ| ≤ 12 * Kp * Real.log y.β) ∧
      (∀ X, y.lam ρ ≤ |X| → |X| ≤ M * y.lam ρ →
        |y.q * (T y.τ X - y.Theta ρ) + 2 * Real.log (|X| / y.lam ρ)| ≤ 40) := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith only [hν1]
  have hR := C.hR_pos
  obtain ⟨M', hM'⟩ : ∃ M' : ℝ, M' = |M| + 1 := ⟨_, rfl⟩
  have hM'1 : 1 ≤ M' := by rw [hM']; linarith only [abs_nonneg M]
  have hMM : M ≤ M' := by rw [hM']; linarith only [le_abs_self M]
  have hlM : 0 ≤ Real.log M' := Real.log_nonneg hM'1
  obtain ⟨ε₂, hε₂⟩ : ∃ ε₂ : ℝ, ε₂ = min (1 / 2) (ε / (4 * Kp)) := ⟨_, rfl⟩
  have hε₂0 : 0 < ε₂ := by rw [hε₂]; exact lt_min (by norm_num) (by positivity)
  have hε₂1 : ε₂ ≤ 1 / 2 := by rw [hε₂]; exact min_le_left _ _
  have hε₂2 : 4 * Kp * ε₂ ≤ ε := by
    have : ε₂ ≤ ε / (4 * Kp) := by rw [hε₂]; exact min_le_right _ _
    rwa [le_div_iff₀' (by positivity)] at this
  let Q₁ : PosPoly := Nn.mul (PosPoly.oneAddPow 60 (by norm_num) 3)
  let Q₂ : PosPoly := (Nδ.mul (Nn.add (PosPoly.const 2 two_pos))).mul (PosPoly.const M' (by linarith only [hM'1]))
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 12 + 2 * M' / C.R + (40 + 2 * Real.log (1 + M')) := ⟨_, rfl⟩
  have hlM2 : 0 ≤ Real.log (1 + M') := Real.log_nonneg (by linarith only [hM'1])
  have hA12 : 12 ≤ A := by rw [hA]; have : 0 ≤ 2 * M' / C.R := by positivity
                           linarith only [this, hlM2]
  obtain ⟨βa, -, ha⟩ := pocket_fuel (δ := δ / 2) (by positivity) (by linarith only [hδ1, hδ]) hε₂0
  obtain ⟨βf, hf⟩ := core_facts canonColdFamily
  obtain ⟨βg, -, hg⟩ := V.refDepth_bounds
  obtain ⟨βO, -, hO⟩ := V.prof_physODE_and_smooth
  filter_upwards [eventually_ge_atTop βa, eventually_ge_atTop βf, eventually_ge_atTop βg, eventually_ge_atTop βO,
    Terminal.ev_scales hν, ev_P_scale hν, ev_PlogP_le hν hρ hKp (A := A) (by linarith only [hA12]),
    ev_poly_delta hν hρ M₀ Q₁ hε₂0, ev_poly_delta hν hρ M₀ Q₂ (by norm_num : (0 : ℝ) < 1 / 2),
    ev_cut hν (κ := C.Kc) (half_pos hδ), ev_cut hν (κ := C.Kh) hδ,
    eventually_ge_atTop (max (max 57 (Real.exp (2 / C.Kc))) (2 * Kp * (Cstar * Real.exp 10 * (1 + M') ^ 2) / ε))] with
    β ba bf bg bO ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ sP hAB hQ1 hQ2 hc1 hc2 bm
  rintro y F T rfl hK0 hKK hh HN hdF hev
  have bm1 : 57 ≤ y.β := ((le_max_left _ _).trans (le_max_left _ _)).trans bm
  have bm2 : Real.exp (2 / C.Kc) ≤ y.β := ((le_max_right _ _).trans (le_max_left _ _)).trans bm
  have bm3 : 2 * Kp * (Cstar * Real.exp 10 * (1 + M') ^ 2) / ε ≤ y.β := (le_max_right _ _).trans bm
  have hβ0 : 0 < y.β := by linarith only [s1]
  have hP57 : 57 ≤ refP ν y.β := bm1.trans s5
  have hP0 : 0 < refP ν y.β := by linarith only [hP57]
  have hl0 : 0 < Real.log y.β := by linarith only [s2]
  have hlogP : Real.log y.β ≤ Real.log (refP ν y.β) := Real.log_le_log hβ0 s5
  have hlogP1 : 1 ≤ Real.log (refP ν y.β) := by linarith only [hlogP, s2]
  have ha0 : 0 < refA ν y.β := by linarith only [s2, s3]
  have ha1 : 1 ≤ refA ν y.β := by linarith only [s2, s3]
  have hq0 : 0 < y.q := div_pos hβ0 hK0
  have hlam0 : 0 < y.lam ρ := Real.exp_pos _
  obtain ⟨hh1, hh2⟩ := abs_le.mp hh
  -- the size of `B`
  have hPlP : 0 ≤ refP ν y.β * Real.log (refP ν y.β) := mul_nonneg hP0.le (by linarith only [hlogP1])
  have hB := hAB y.K hK0 hKK
  have hBA : A ≤ chartB ρ y.β y.K :=
    (le_mul_of_one_le_right (by linarith only [hA12]) (by linarith only [hPlP, hl0])).trans hB
  have hB12 : 12 * (refP ν y.β * Real.log (refP ν y.β) + Real.log y.β + 1) ≤ chartB ρ y.β y.K :=
    (mul_le_mul_of_nonneg_right hA12 (by linarith only [hPlP, hl0])).trans hB
  have hB0 : 0 < chartB ρ y.β y.K := by linarith only [hBA, hA12]
  -- `λ ≤ e^{−B/4}` and `Mλ ≤ 2R`
  have hlam : y.lam ρ ≤ Real.exp (-(chartB ρ y.β y.K / 4)) := by
    show Real.exp ((calW y.β - chartB ρ y.β y.K) / 2 + y.h) ≤ _
    refine Real.exp_le_exp.mpr ?_
    have h1 : Real.log (Real.log y.β) ≤ Real.log y.β := (Real.log_le_sub_one_of_pos hl0).trans (by linarith only)
    have h2 : calW y.β = 2 * Real.log y.β + 2 * Real.log (Real.log y.β) := rfl
    rw [h2]
    linarith only [h1, hB12, hPlP, hh2, hl0]
  have hMlam : M' * y.lam ρ ≤ 2 * C.R := by
    have h1 : Real.exp (-(chartB ρ y.β y.K / 4)) ≤ 4 / chartB ρ y.β y.K := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
      have := Real.add_one_le_exp (chartB ρ y.β y.K / 4)
      linarith only [this]
    have h2 : 2 * M' / C.R ≤ chartB ρ y.β y.K := by
      refine le_trans ?_ hBA
      rw [hA]; linarith only [hlM2]
    have h3 : M' * (4 / chartB ρ y.β y.K) ≤ 2 * C.R := by
      rw [div_le_iff₀ hR] at h2
      rw [mul_div_assoc', div_le_iff₀ hB0]
      linarith only [h2]
    exact (mul_le_mul_of_nonneg_left (hlam.trans h1) (by linarith only [hM'1])).trans h3
  -- the cuts
  have hc0 := innerC0_bounds
  have hζ1 : cutPoint (-C.Kc) (refP ν y.β) ≤ 1 := by
    unfold cutPoint
    have h1 : 2 / C.Kc ≤ Real.log (refP ν y.β) := by
      refine le_trans ?_ hlogP
      rwa [Real.le_log_iff_exp_le hβ0]
    rw [div_le_iff₀' C.hKc] at h1
    have h2 : (-C.Kc * Real.log (refP ν y.β) - innerC0) / refP ν y.β ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith only [h1, hc0.1]) hP0.le
    linarith only [h2]
  have hζ2 : 1 - δ / 2 ≤ cutPoint (-C.Kc) (refP ν y.β) := by
    unfold cutPoint
    have h1 : -((C.Kc * Real.log (refP ν y.β) + 2) / refP ν y.β) ≤
        (-C.Kc * Real.log (refP ν y.β) - innerC0) / refP ν y.β := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (by linarith only [hc0.2]) hP0.le
    linarith only [h1, hc1]
  have hζ0 : 0 ≤ cutPoint (-C.Kc) (refP ν y.β) := by linarith only [hζ2, hδ1]
  have hbh1 : 1 ≤ cutPoint C.Kh (refP ν y.β) := by
    unfold cutPoint
    have h1 : 1 ≤ C.Kh * Real.log (refP ν y.β) := by
      have : 1 ≤ C.Kh := by linarith only [C.hKh, C.hKf]
      nlinarith only [this, hlogP1]
    have h2 : 0 ≤ (C.Kh * Real.log (refP ν y.β) - innerC0) / refP ν y.β :=
      div_nonneg (by linarith only [h1, hc0.2]) hP0.le
    linarith only [h2]
  have hbh2 : cutPoint C.Kh (refP ν y.β) ≤ 1 + δ := by
    unfold cutPoint
    have h1 : (C.Kh * Real.log (refP ν y.β) - innerC0) / refP ν y.β ≤
        (C.Kh * Real.log (refP ν y.β) + 2) / refP ν y.β :=
      div_le_div_of_nonneg_right (by linarith only [hc0.1]) hP0.le
    linarith only [h1, hc2]
  -- the regional bounds
  obtain ⟨⟨-, N1⟩, N2, N3, -, -⟩ := HN
  simp only [ChartState.a, ChartState.P, ChartState.mu] at N1 N2 N3
  obtain ⟨-, g2, g3, g4, g5, g6⟩ := hg ν hν y.β bg
  have hode := (hO ν hν y.β bO).1
  set Δ := deltaScale M₀ ρ (refA ν y.β) y.β with hΔ
  have hΔ0 : 0 < Δ := mul_pos (M₀.eval_pos ha0.le) (Real.rpow_pos_of_pos hβ0 _)
  have hN0 : 0 < Nn.eval (refA ν y.β) := Nn.eval_pos ha0.le
  have hNd0 : 0 < Nδ.eval (refA ν y.β) := Nδ.eval_pos ha0.le
  have hQ1e : Q₁.eval (refA ν y.β) = Nn.eval (refA ν y.β) * (60 * (1 + refA ν y.β) ^ 3) := by
    simp only [Q₁, PosPoly.eval_mul, PosPoly.eval_oneAddPow]
  have hQ2e : Q₂.eval (refA ν y.β) = Nδ.eval (refA ν y.β) * (Nn.eval (refA ν y.β) + 2) * M' := by
    simp only [Q₂, PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]
  rw [hQ1e] at hQ1
  rw [hQ2e] at hQ2
  have hNΔ : Nn.eval (refA ν y.β) * Δ ≤ ε₂ := by
    refine le_trans ?_ hQ1
    refine mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hN0.le ?_) hΔ0.le
    have : 1 ≤ (1 + refA ν y.β) ^ 3 := one_le_pow₀ (by linarith only [ha0])
    linarith only [this]
  -- the fuel and the temperature in the chart
  have hx0 : ∀ X : ℝ, 0 ≤ |X| / y.lam ρ := fun X => div_nonneg (abs_nonneg X) hlam0.le
  have hxe : ∀ X : ℝ, y.lam ρ * (|X| / y.lam ρ) = |X| := fun X => mul_div_cancel₀ _ hlam0.ne'
  have hFe : ∀ X, F y.τ X = F y.τ |X| := fun X => by
    rcases abs_choice X with h | h <;> rw [h]
    exact ((hev X).1).symm
  have hTe : ∀ X, T y.τ X = T y.τ |X| := fun X => by
    rcases abs_choice X with h | h <;> rw [h]
    exact ((hev X).2).symm
  have hq : y.q = y.β / y.K := rfl
  have hFu : ∀ X, y.q * ν * F y.τ X = profF ν y.β (|X| / y.lam ρ) + y.rawZu ν ρ F (|X| / y.lam ρ) := fun X => by
    unfold ChartState.rawZu; rw [hxe X, ← hFe X]; ring
  have hTv : ∀ X, y.q * (T y.τ X - y.Theta ρ) =
      profW ν y.β (|X| / y.lam ρ) - calW y.β - 2 * y.h + y.rawZv ν ρ T (|X| / y.lam ρ) := fun X => by
    unfold ChartState.rawZv ChartState.Wh; rw [hxe X, ← hTe X]; ring
  have hconv : 0 < y.K / (ν * y.β) ∧ y.K / (ν * y.β) ≤ 2 * Kp / y.β := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_div_iff₀ (by positivity) hβ0]
    have h4 : y.K * y.β ≤ Kp * y.β := mul_le_mul_of_nonneg_right hKK hβ0.le
    have h6 : Kp * y.β * 1 ≤ Kp * y.β * (2 * ν) := mul_le_mul_of_nonneg_left (by linarith only [hν1]) (by positivity)
    linarith only [h4, h6]
  have hFK : ∀ X t, y.q * ν * F y.τ X = t → F y.τ X = y.K / (ν * y.β) * t := fun X t h => by
    rw [← h, hq]; field_simp
  refine ⟨hlam, fun X hX => ?_, fun X h1 h2 => ?_, fun X hX => ?_, fun X h1 h2 => ?_⟩
  · -- the pocket
    have hx1 : |X| / y.lam ρ ≤ 1 - δ := by rwa [div_le_iff₀ hlam0]
    have hxζ : |X| / y.lam ρ ≤ cutPoint (-C.Kc) (refP ν y.β) := by linarith only [hx1, hζ2, hδ]
    set x := |X| / y.lam ρ with hx
    have hx0' : 0 ≤ x := hx0 X
    have hf1 := ha ν hν y.β ba x ⟨hx0', by linarith only [hx1, hδ]⟩
    -- the bound of `Z_u`
    have hu : |y.rawZu ν ρ F x| ≤ ε₂ * y.β := by
      set ζ := cutPoint (-C.Kc) (refP ν y.β) with hζ
      have hdu : Differentiable ℝ (y.rawZu ν ρ F) := by
        unfold ChartState.rawZu
        have hf' : Differentiable ℝ (profF ν y.β) := fun t => (hode t).1.differentiableAt
        have h1 : Differentiable ℝ fun x : ℝ => F y.τ (y.lam ρ * x) :=
          hdF.comp (differentiable_id.const_mul (y.lam ρ))
        exact (h1.const_mul (y.q * ν)).sub hf'
      obtain ⟨-, -, -, -, -, -, -, hμ, -⟩ := hf y.β bf ν hν
      have hμ' : refMu ν y.β ≤ 12 * refA ν y.β * √(refA ν y.β) * Real.exp (-(refA ν y.β / (2 * ν))) := hμ
      have hsq : √(refA ν y.β) ≤ refA ν y.β := by
        rw [Real.sqrt_le_left ha0.le]; nlinarith only [ha1]
      have hder : ∀ t ∈ Icc x ζ, |deriv (y.rawZu ν ρ F) t| ≤
          12 * refA ν y.β ^ 2 * Nn.eval (refA ν y.β) * refP ν y.β * Δ := by
        intro t ht
        have ht0 : 0 ≤ t := hx0'.trans ht.1
        have ht1 : t ≤ 1 := ht.2.trans hζ1
        have h1 := (N1 t ⟨ht0, ht.2⟩).2.2.1
        have h2 : Real.exp (-(refA ν y.β / (2 * ν))) ≤ gwNu (refA ν y.β) ν t := by
          unfold gwNu
          refine Real.exp_le_exp.mpr ?_
          have h3 : refA ν y.β / ν * t ^ 2 ≤ refA ν y.β / ν * 1 :=
            mul_le_mul_of_nonneg_left (by nlinarith only [ht0, ht1]) (by positivity)
          have e : refA ν y.β / (2 * ν) = refA ν y.β / ν * 1 / 2 := by ring
          rw [e]; linarith only [h3]
        have h4 : Real.exp (-(refA ν y.β / (2 * ν))) * |deriv (y.rawZu ν ρ F) t| ≤
            Real.exp (-(refA ν y.β / (2 * ν))) * (12 * refA ν y.β ^ 2 * Nn.eval (refA ν y.β) * refP ν y.β * Δ) := by
          calc _ ≤ gwNu (refA ν y.β) ν t * |deriv (y.rawZu ν ρ F) t| := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
            _ ≤ Nn.eval (refA ν y.β) * refMu ν y.β * refP ν y.β * Δ := h1
            _ = refMu ν y.β * (Nn.eval (refA ν y.β) * refP ν y.β * Δ) := by ring
            _ ≤ (12 * refA ν y.β * refA ν y.β * Real.exp (-(refA ν y.β / (2 * ν)))) *
                (Nn.eval (refA ν y.β) * refP ν y.β * Δ) := by
                refine mul_le_mul_of_nonneg_right (hμ'.trans ?_) (by positivity)
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) (Real.exp_pos _).le
            _ = _ := by ring
        exact le_of_mul_le_mul_left h4 (Real.exp_pos _)
      have h1 := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := y.rawZu ν ρ F) (s := Icc x ζ)
        (C := 12 * refA ν y.β ^ 2 * Nn.eval (refA ν y.β) * refP ν y.β * Δ) (fun t _ => hdu t)
        (fun t ht => by rw [Real.norm_eq_abs]; exact hder t ht) (convex_Icc x ζ) (right_mem_Icc.mpr hxζ)
        (left_mem_Icc.mpr hxζ)
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at h1
      have h2 : |x - ζ| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [hx0', hxζ, hζ1]
      have h3 := (N2 ζ ⟨le_rfl, hζ1.trans hbh1⟩).1
      have h4 : |y.rawZu ν ρ F ζ| ≤ Nn.eval (refA ν y.β) * Δ := by
        have := abs_nonneg (y.rawZv ν ρ T ζ); linarith only [h3, this]
      have h5 : 0 ≤ 12 * refA ν y.β ^ 2 * Nn.eval (refA ν y.β) * refP ν y.β * Δ := by positivity
      have h6 : |y.rawZu ν ρ F x| ≤ Nn.eval (refA ν y.β) * Δ * (1 + 12 * refA ν y.β ^ 2 * refP ν y.β) := by
        have h7 := abs_add_le (y.rawZu ν ρ F x - y.rawZu ν ρ F ζ) (y.rawZu ν ρ F ζ)
        rw [sub_add_cancel] at h7
        have h8 := h1.trans (mul_le_of_le_one_right h5 h2)
        linarith only [h7, h8, h4]
      refine h6.trans ?_
      have h9 : refP ν y.β ≤ y.β * (refA ν y.β + 4) := by linarith only [(abs_le.mp s7).2]
      have h10 : 1 + 12 * refA ν y.β ^ 2 * refP ν y.β ≤ 60 * (1 + refA ν y.β) ^ 3 * y.β := by
        have h11 : 12 * refA ν y.β ^ 2 * refP ν y.β ≤ 12 * refA ν y.β ^ 2 * (y.β * (refA ν y.β + 4)) :=
          mul_le_mul_of_nonneg_left h9 (by positivity)
        have h12 : 0 ≤ y.β * refA ν y.β := by positivity
        have h13 : 0 ≤ y.β * refA ν y.β ^ 2 := by positivity
        have h14 : 0 ≤ y.β * refA ν y.β ^ 3 := by positivity
        nlinarith only [h11, h12, h13, h14, s1]
      calc Nn.eval (refA ν y.β) * Δ * (1 + 12 * refA ν y.β ^ 2 * refP ν y.β)
          ≤ Nn.eval (refA ν y.β) * Δ * (60 * (1 + refA ν y.β) ^ 3 * y.β) :=
            mul_le_mul_of_nonneg_left h10 (by positivity)
        _ = Nn.eval (refA ν y.β) * (60 * (1 + refA ν y.β) ^ 3) * Δ * y.β := by ring
        _ ≤ ε₂ * y.β := mul_le_mul_of_nonneg_right hQ1 hβ0.le
    rw [hFK X _ (hFu X)]
    have e1 : y.K / (ν * y.β) * (profF ν y.β x + y.rawZu ν ρ F x) - y.K =
        y.K / (ν * y.β) * ((profF ν y.β x - ν * y.β) + y.rawZu ν ρ F x) := by
      have : y.K / (ν * y.β) * (ν * y.β) = y.K := div_mul_cancel₀ _ (by positivity)
      linarith only [this]
    rw [e1, abs_mul, abs_of_pos hconv.1]
    have h2 : |profF ν y.β x - ν * y.β + y.rawZu ν ρ F x| ≤ 2 * (ε₂ * y.β) := by
      have := abs_add_le (profF ν y.β x - ν * y.β) (y.rawZu ν ρ F x)
      linarith only [this, hf1, hu]
    calc _ ≤ 2 * Kp / y.β * (2 * (ε₂ * y.β)) := mul_le_mul hconv.2 h2 (abs_nonneg _) (by positivity)
      _ = 4 * Kp * ε₂ * (y.β / y.β) := by ring
      _ = 4 * Kp * ε₂ := by rw [div_self hβ0.ne', mul_one]
      _ ≤ ε := hε₂2
  · -- behind the layers
    have hx1 : 1 + δ ≤ |X| / y.lam ρ := by rwa [le_div_iff₀ hlam0]
    have hxM : |X| / y.lam ρ ≤ M' := by
      rw [div_le_iff₀ hlam0]
      exact h2.trans (mul_le_mul_of_nonneg_right hMM hlam0.le)
    have hxi : |X| / y.lam ρ ≤ 2 * y.Xi ρ C.R := by
      refine hxM.trans ?_
      unfold ChartState.Xi
      rw [mul_div_assoc', le_div_iff₀ hlam0]
      exact hMlam
    set x := |X| / y.lam ρ with hx
    have hx1' : 1 ≤ x := by linarith only [hx1, hδ]
    obtain ⟨n1, n2, -⟩ := N3 x ⟨hbh2.trans hx1, hxi⟩
    have hff : y.fullFuel ν ρ F x = y.q * ν * F y.τ X := by
      unfold ChartState.fullFuel; rw [hxe X, ← hFe X]
    rw [hff] at n1 n2
    have hqν : 0 < y.q * ν := by positivity
    have hF0 : 0 ≤ F y.τ X := by
      by_contra h
      push Not at h
      have := mul_neg_of_pos_of_neg hqν h
      linarith only [this, n1]
    refine ⟨hF0, ?_⟩
    -- the reaction factor is large
    have hw := abs_le.mp (g6 x hx1')
    have hlx : Real.log (1 + x) ≤ Real.log (1 + M') := Real.log_le_log (by linarith only [hx1']) (by linarith only [hxM])
    have hE : Real.exp (-10) * refP ν y.β ^ 2 / (1 + M') ^ 2 ≤ profEvalE ν y.β x := by
      unfold profEvalE
      have e1 : Real.exp (-10) * refP ν y.β ^ 2 / (1 + M') ^ 2 =
          Real.exp (-10 + 2 * Real.log (refP ν y.β) - 2 * Real.log (1 + M')) := by
        rw [Real.exp_sub, Real.exp_add]
        congr 1
        · congr 1
          rw [mul_comm, Real.exp_mul, Real.exp_log hP0, Real.rpow_two]
        · rw [mul_comm, Real.exp_mul, Real.exp_log (by linarith only [hM'1]), Real.rpow_two]
      rw [e1]
      exact Real.exp_le_exp.mpr (by linarith only [hw.1, hlx])
    have hQ : 0 ≤ lawQB ρ (y.B ρ) (y.yh ν x) := by
      refine lawQB_nonneg hρ (B := y.B ρ) hB0 ?_
      have h3 := abs_le.mp g3
      have h4 := abs_le.mp g4
      have h5 : A ≤ y.B ρ := hBA
      have h6 : 0 ≤ 2 * M' / C.R := by positivity
      show -(2 * y.B ρ) ≤ profW ν y.β x - (calW y.β + 2 * y.h)
      rw [hA] at h5
      linarith only [h3.1, h3.2, h4.1, h4.2, h5, h6, hw.1, hlx, hh2, hlM2]
    have hE0 : Real.exp (-10) * refP ν y.β ^ 2 / (1 + M') ^ 2 ≤
        profEvalE ν y.β x * Real.exp (lawQB ρ (y.B ρ) (y.yh ν x)) :=
      hE.trans (le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_exp hQ))
    have hEp : 0 < Real.exp (-10) * refP ν y.β ^ 2 / (1 + M') ^ 2 := by positivity
    have hEi : (profEvalE ν y.β x * Real.exp (lawQB ρ (y.B ρ) (y.yh ν x)))⁻¹ ≤
        Real.exp 10 * (1 + M') ^ 2 / refP ν y.β ^ 2 := by
      refine (inv_anti₀ hEp hE0).trans (le_of_eq ?_)
      rw [Real.exp_neg]; field_simp
    have hsq : √(cutPoint C.Kh (refP ν y.β) / x) ≤ 1 := by
      rw [Real.sqrt_le_one]
      rw [div_le_one (by linarith only [hx1'])]
      exact hbh2.trans hx1
    have hNd1 : Nδ.eval (refA ν y.β) * Δ ≤ 1 := by
      refine le_trans ?_ (hQ2.trans (by norm_num))
      refine mul_le_mul_of_nonneg_right ?_ hΔ0.le
      rw [mul_assoc]
      refine le_mul_of_one_le_right hNd0.le ?_
      nlinarith only [hN0, hM'1]
    have hPJ : refP ν y.β ^ (-C.Jf) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hP57]) (by linarith only [C.hH, C.hJf])
    have hEi0 : 0 ≤ (profEvalE ν y.β x * Real.exp (lawQB ρ (y.B ρ) (y.yh ν x)))⁻¹ := by
      unfold profEvalE; positivity
    have hbar : y.q * ν * F y.τ X ≤ Cstar * Real.exp 10 * (1 + M') ^ 2 := by
      refine n2.trans ?_
      have hd2 : (Nδ.eval (refA ν y.β) * Δ) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hNd1
      have haP : refA ν y.β / refP ν y.β ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        have h3 : refA ν y.β ≤ 3 * refP ν y.β := by
          have := Real.log_le_sub_one_of_pos hβ0
          linarith only [this, s4, s5]
        nlinarith only [h3, hP57]
      calc _ ≤ Cstar * refA ν y.β * 1 * 1 * (Real.exp 10 * (1 + M') ^ 2 / refP ν y.β ^ 2) * 1 := by
            refine mul_le_mul ?_ hsq (Real.sqrt_nonneg _) (by positivity)
            refine mul_le_mul ?_ hEi hEi0 (by positivity)
            refine mul_le_mul ?_ hPJ (Real.rpow_nonneg hP0.le _) (by positivity)
            exact mul_le_mul_of_nonneg_left hd2 (by positivity)
        _ = Cstar * Real.exp 10 * (1 + M') ^ 2 * (refA ν y.β / refP ν y.β ^ 2) := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) haP
    rw [hFK X _ rfl]
    calc y.K / (ν * y.β) * (y.q * ν * F y.τ X) ≤ 2 * Kp / y.β * (Cstar * Real.exp 10 * (1 + M') ^ 2) :=
          mul_le_mul hconv.2 hbar n1 (by positivity)
      _ ≤ ε := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hβ0]
          rw [div_le_iff₀ hε] at bm3
          linarith only [bm3]
  · -- the temperature in the pocket
    have hx1 : |X| / y.lam ρ ≤ 1 := by rwa [div_le_one hlam0]
    set x := |X| / y.lam ρ with hx
    have hx0' : 0 ≤ x := hx0 X
    have hd0 := g2 x hx0'
    have hd1 := g5 x ⟨hx0', hx1⟩
    have hdw : refDepth ν y.β x + profW ν y.β x = sSup (profW ν y.β '' Ici 0) := by unfold refDepth; ring
    have h4 := abs_le.mp g4
    have hv : |y.rawZv ν ρ T x| ≤ 1 / 2 * (1 + refDepth ν y.β x) := by
      rcases le_total x (cutPoint (-C.Kc) (refP ν y.β)) with h | h
      · refine ((N1 x ⟨hx0', h⟩).1).trans ?_
        exact mul_le_mul_of_nonneg_right (hNΔ.trans hε₂1) (show 0 ≤ 1 + refDepth ν y.β x by linarith only [hd0])
      · have h3 := (N2 x ⟨h, hx1.trans hbh1⟩).1
        have h5 := abs_nonneg (y.rawZu ν ρ F x)
        have h6 := hNΔ.trans hε₂1
        linarith only [h3, h5, h6, hd0]
    have hv' := abs_le.mp hv
    have h8 : |y.q * (T y.τ X - y.Theta ρ)| ≤ 3 * refP ν y.β := by
      rw [hTv X, abs_le]
      constructor <;> linarith only [hd0, hd1, hdw, h4.1, h4.2, hv'.1, hv'.2, hh1, hh2, hP57]
    rw [abs_mul, abs_of_pos hq0, hq, div_mul_eq_mul_div, div_le_iff₀ hK0] at h8
    have h9 : 3 * refP ν y.β * y.K ≤ 12 * Kp * Real.log y.β * y.β := by
      calc 3 * refP ν y.β * y.K ≤ 3 * (4 * (y.β * Real.log y.β)) * Kp :=
            mul_le_mul (by linarith only [sP.2]) hKK hK0.le (by positivity)
        _ = _ := by ring
    have h10 : y.β * |T y.τ X - y.Theta ρ| ≤ y.β * (12 * Kp * Real.log y.β) := by linarith only [h8, h9]
    exact le_of_mul_le_mul_left h10 hβ0
  · -- the temperature behind the layers
    have hx1 : 1 ≤ |X| / y.lam ρ := by rwa [one_le_div hlam0]
    have hxM : |X| / y.lam ρ ≤ M' := by
      rw [div_le_iff₀ hlam0]
      exact h2.trans (mul_le_mul_of_nonneg_right hMM hlam0.le)
    have hxi : |X| / y.lam ρ ≤ 2 * y.Xi ρ C.R := by
      refine hxM.trans ?_
      unfold ChartState.Xi
      rw [mul_div_assoc', le_div_iff₀ hlam0]
      exact hMlam
    rw [hTv X]
    set x := |X| / y.lam ρ with hx
    have hw := abs_le.mp (g6 x hx1)
    have h3 := abs_le.mp g3
    have h4 := abs_le.mp g4
    have hx0' : 0 < x := by linarith only [hx1]
    have h5 : Real.log x ≤ Real.log (1 + x) := Real.log_le_log hx0' (by linarith only)
    have h6 : Real.log (1 + x) ≤ Real.log x + Real.log 2 := by
      rw [← Real.log_mul hx0'.ne' (by norm_num)]
      exact Real.log_le_log (by positivity) (by linarith only [hx1])
    have h7 := Real.log_two_lt_d9
    have hv : |y.rawZv ν ρ T x| ≤ 1 := by
      rcases le_total x (cutPoint C.Kh (refP ν y.β)) with h | h
      · have h8 := (N2 x ⟨hζ1.trans hx1, h⟩).1
        have h9 := abs_nonneg (y.rawZu ν ρ F x)
        have h10 := hNΔ.trans hε₂1
        linarith only [h8, h9, h10]
      · obtain ⟨-, -, -, n4, n5, -⟩ := N3 x ⟨h, hxi⟩
        have hsq : √(x / cutPoint C.Kh (refP ν y.β)) ≤ M' := by
          have h8 : x / cutPoint C.Kh (refP ν y.β) ≤ M' := by
            refine (div_le_self hx0'.le hbh1).trans hxM
          rw [Real.sqrt_le_left (by linarith only [hM'1])]
          nlinarith only [h8, hM'1]
        have hNd0' : 0 ≤ Nδ.eval (refA ν y.β) * Δ := by positivity
        have h9 : Nn.eval (refA ν y.β) * (Nδ.eval (refA ν y.β) * Δ) * √(x / cutPoint C.Kh (refP ν y.β)) ≤
            Nn.eval (refA ν y.β) * (Nδ.eval (refA ν y.β) * Δ) * M' :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        have h10 : 0 ≤ Nn.eval (refA ν y.β) * (Nδ.eval (refA ν y.β) * Δ) * M' := by positivity
        have h11 : Nδ.eval (refA ν y.β) * Δ ≤ Nδ.eval (refA ν y.β) * Δ * M' := le_mul_of_one_le_right hNd0' hM'1
        have h12 : Nδ.eval (refA ν y.β) * (Nn.eval (refA ν y.β) + 2) * M' * Δ =
            Nn.eval (refA ν y.β) * (Nδ.eval (refA ν y.β) * Δ) * M' + 2 * (Nδ.eval (refA ν y.β) * Δ * M') := by ring
        rw [h12] at hQ2
        rw [abs_le]
        constructor
        · linarith only [n4, h9, hQ2, h11, hNd0']
        · linarith only [n5, hQ2, h11, h10]
    have hv' := abs_le.mp hv
    rw [abs_le]
    constructor <;> linarith only [hw.1, hw.2, h3.1, h3.2, h4.1, h4.2, h5, h6, h7, hv'.1, hv'.2, hh1, hh2]

/-! ### Along the trajectory -/

/-- **The solution keeps the form of the datum** along the chart trajectory `y`, for the constant `K_+`. For all `ε > 0`,
`δ ∈ (0, 1)` and `M` and all sufficiently large `s`, with `λ = λ(s)`, `Θ = Θ(s)`, `q = q(s) = β(s)/K(s)`:

* the pocket: `|F(τ(s), X) − K(s)| ≤ ε` for `|X| ≤ (1 − δ)λ`;
* the reaction layers at `X = ±λ` close the pocket: `0 ≤ F(τ(s), X) ≤ ε` for `(1 + δ)λ ≤ |X| ≤ Mλ`;
* the temperature in the pocket differs from `Θ` by at most `12K_+ log β(s)`;
* `T(τ(s), X) = Θ − q⁻¹[2 log(|X|/λ) + O(1)]` for `λ ≤ |X| ≤ Mλ`; in particular the temperature of the layers is
  `Θ(s) + o(1)`.

Moreover `λ(s) → 0`. -/
def KeepsForm (ρ : ℕ) (Kp : ℝ) (F T : ℝ → ℝ → ℝ) (y : ChartTraj) : Prop :=
  Tendsto (fun s => (y.state s).lam ρ) atTop (𝓝 0) ∧
  (Tendsto (fun s => T (y.τ s) ((y.state s).lam ρ) - (y.state s).Theta ρ) atTop (𝓝 0) ∧
    Tendsto (fun s => T (y.τ s) (-(y.state s).lam ρ) - (y.state s).Theta ρ) atTop (𝓝 0)) ∧
  ∀ ε > 0, ∀ δ, 0 < δ → δ < 1 → ∀ M : ℝ, ∃ s₁ : ℝ, ∀ s ≥ s₁,
    (∀ X, |X| ≤ (1 - δ) * (y.state s).lam ρ → |F (y.τ s) X - y.K s| ≤ ε) ∧
    (∀ X, (1 + δ) * (y.state s).lam ρ ≤ |X| → |X| ≤ M * (y.state s).lam ρ →
      0 ≤ F (y.τ s) X ∧ F (y.τ s) X ≤ ε) ∧
    (∀ X, |X| ≤ (y.state s).lam ρ → |T (y.τ s) X - (y.state s).Theta ρ| ≤ 12 * Kp * Real.log (y.β s)) ∧
    (∀ X, (y.state s).lam ρ ≤ |X| → |X| ≤ M * (y.state s).lam ρ →
      |(y.state s).q * (T (y.τ s) X - (y.state s).Theta ρ) + 2 * Real.log (|X| / (y.state s).lam ρ)| ≤ 40)

/-- **The solution keeps the form of the datum** along every chart trajectory with the regional bounds (H2) for all times,
`β(s) → ∞`, `K(s) ∈ (0, K_+]`, `|h| ≤ 1/4`. -/
theorem keepsForm_of_regional {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) {ρ : ℕ} (hρ : 2 ≤ ρ) (C : CutsData) {χ : ℝ → ℝ}
    {M₀ Nδ Nn : PosPoly} {Cstar S0 Ccap : ℝ} (hCs : 0 < Cstar) {Kp : ℝ} (hKp : 0 < Kp)
    {F₀ T₀ : ℝ → ℝ} (hF₀ : IsAdmissibleDatum F₀) (hT₀ : IsAdmissibleDatum T₀) {τinf : ℝ} {F T : ℝ → ℝ → ℝ}
    (hsol : IsClassicalSolution ν (expPow ρ) F₀ T₀ τinf F T) {y : ChartTraj}
    (hτ : ∀ s ≥ 0, 0 ≤ y.τ s ∧ y.τ s < τinf) (hτ0 : ∀ s > 0, 0 < y.τ s)
    (hK : ∀ s ≥ 0, 0 < y.K s ∧ y.K s ≤ Kp) (hh : ∀ s ≥ 0, |y.h s| ≤ 1 / 4)
    (hβ : Tendsto y.β atTop atTop) (hH2 : ∀ s ≥ 0, RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y 0 s) :
    KeepsForm ρ Kp F T y := by
  have hν0 : 0 < ν := by linarith only [hν1]
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have heven := classical_even hν0 hF₀ hT₀ hsol
  have key : ∀ ε > 0, ∀ δ, 0 < δ → δ < 1 → ∀ M : ℝ, ∀ᶠ s in atTop,
      (y.state s).lam ρ ≤ Real.exp (-(chartB ρ (y.β s) (y.K s) / 4)) ∧
      (∀ X, |X| ≤ (1 - δ) * (y.state s).lam ρ → |F (y.τ s) X - y.K s| ≤ ε) ∧
      (∀ X, (1 + δ) * (y.state s).lam ρ ≤ |X| → |X| ≤ M * (y.state s).lam ρ →
        0 ≤ F (y.τ s) X ∧ F (y.τ s) X ≤ ε) ∧
      (∀ X, |X| ≤ (y.state s).lam ρ → |T (y.τ s) X - (y.state s).Theta ρ| ≤ 12 * Kp * Real.log (y.β s)) ∧
      (∀ X, (y.state s).lam ρ ≤ |X| → |X| ≤ M * (y.state s).lam ρ →
        |(y.state s).q * (T (y.τ s) X - (y.state s).Theta ρ) + 2 * Real.log (|X| / (y.state s).lam ρ)| ≤ 40) := by
    intro ε hε δ hδ hδ1 M
    filter_upwards [hβ.eventually (state_form (S0 := S0) hν1 hν2 hρ C χ M₀ Nδ Nn hCs hKp hε hδ hδ1 M),
      eventually_ge_atTop (1 : ℝ)] with s h hs
    have hs0 : 0 ≤ s := by linarith only [hs]
    have hs1 : 0 < s := by linarith only [hs]
    have hd : Differentiable ℝ (F (y.τ s)) :=
      (hsol.contDiffSpace_F (y.τ s) ⟨hτ0 s hs1, (hτ s hs0).2⟩).differentiable (by norm_num)
    exact h (y.state s) F T rfl (hK s hs0).1 (hK s hs0).2 (hh s hs0) (hH2 s hs0 s ⟨hs0, le_rfl⟩).1 hd
      (heven (y.τ s) (hτ s hs0))
  have hlam : Tendsto (fun s => (y.state s).lam ρ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s => (y.β s)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hβ
    refine squeeze_zero' (Eventually.of_forall fun s => (Real.exp_pos _).le) ?_ h1
    filter_upwards [key 1 one_pos (1 / 2) (by norm_num) (by norm_num) 1, eventually_ge_atTop (0 : ℝ),
      hβ.eventually (ev_PlogP_le hν hρ hKp (A := 4) (by norm_num)), hβ.eventually (Terminal.ev_scales hν)] with
      s h hs hB ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩
    refine h.1.trans ?_
    have hβ0 : 0 < y.β s := by linarith only [s1]
    have h2 := hB (y.K s) (hK s hs).1 (hK s hs).2
    have h3 : 0 ≤ refP ν (y.β s) * Real.log (refP ν (y.β s)) :=
      mul_nonneg (by linarith only [s1, s5]) (Real.log_nonneg (by linarith only [s1, s5]))
    rw [← Real.exp_log hβ0, ← Real.exp_neg]
    refine Real.exp_le_exp.mpr ?_
    rw [Real.exp_log hβ0]
    linarith only [h2, h3]
  -- the temperature of the layers
  have hlayer : ∀ σ : ℝ, |σ| = 1 →
      Tendsto (fun s => T (y.τ s) (σ * (y.state s).lam ρ) - (y.state s).Theta ρ) atTop (𝓝 0) := by
    intro σ hσ
    have h1 : Tendsto (fun s => 40 * Kp * (y.β s)⁻¹) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp hβ).const_mul (40 * Kp)
      simpa only [mul_zero, Function.comp_def] using this
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [key 1 one_pos (1 / 2) (by norm_num) (by norm_num) 1, eventually_ge_atTop (0 : ℝ),
      hβ.eventually (eventually_gt_atTop (0 : ℝ))] with s h hs hβ0
    have hl0 : 0 < (y.state s).lam ρ := Real.exp_pos _
    have e : |σ * (y.state s).lam ρ| = (y.state s).lam ρ := by rw [abs_mul, hσ, one_mul, abs_of_pos hl0]
    have h2 := h.2.2.2.2 (σ * (y.state s).lam ρ) (by rw [e]) (by rw [e, one_mul])
    rw [e, div_self hl0.ne', Real.log_one, mul_zero, add_zero] at h2
    have hK0 := (hK s hs).1
    have hq : (y.state s).q = y.β s / y.K s := rfl
    rw [hq, abs_mul, abs_of_pos (div_pos hβ0 hK0), div_mul_eq_mul_div, div_le_iff₀ hK0] at h2
    rw [Real.norm_eq_abs, ← div_eq_mul_inv, le_div_iff₀ hβ0]
    have h3 : 40 * y.K s ≤ 40 * Kp := mul_le_mul_of_nonneg_left (hK s hs).2 (by norm_num)
    linarith only [h2, h3]
  refine ⟨hlam, ⟨?_, ?_⟩, fun ε hε δ hδ hδ1 M => ?_⟩
  · have := hlayer 1 abs_one
    simpa only [one_mul] using this
  · have := hlayer (-1) (by rw [abs_neg, abs_one])
    simpa only [neg_mul, one_mul] using this
  · obtain ⟨s₁, h⟩ := eventually_atTop.mp (key ε hε δ hδ hδ1 M)
    exact ⟨s₁, fun s hs => (h s hs).2⟩

end ThermoBlowup.Dyn.DatumShape
