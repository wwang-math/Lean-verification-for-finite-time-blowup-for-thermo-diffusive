/-
# Lemma `reactbridgev5:reserve` for the constructed family

The two inputs of the depth multiplier and of the Gaussian reserve transfer of
`GaussianReserve.lean` — the cold and hot thermal shapes of Lemma `mixedreactv4:thermal` and the
scale relation `e^{a/2} ≤ P ≤ 4√a e^{a/2}` — hold for the constructed family (`thermal_shapes`,
`Pstar_bounds`). Hence for the profile at the matching zero (`E = e^w`, `P = P_*(a)`, and the
positive free depth `d_b = d_a` on `[0, 1]`, `d_b = 0` beyond):

* `(1 + d_b)√E ≤ N_H(a)√E + P^{-H}` with `N_H(a) = 1 + 4(H + 2)(a + log 4)`, for all large `β`;
* for a large pair with `|a_s - a_t| ≤ 1`,
  `‖√E_tu‖_{X_s} ≤ e^{R₀²/4}‖√E_tu‖_{X_t} + P_t^{-H}‖u‖_{X̃_t}` (`R₀ = √(8(H + 2))`).

`E` enters the transfer through the continuous function `x ↦ e^{w(max(x, 0))}`, which agrees with
`E` on `(0, ∞)`, where all the integrals live.
-/
import ThermoBlowup.ThermalShape
import ThermoBlowup.GaussianReserve

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- The positive free depth `d_b`: `d_a(x)` on `[0, 1]` and `0` beyond. -/
noncomputable def freeDepth (a x : ℝ) : ℝ := if x ≤ 1 then depth a 1 x else 0

lemma freeDepth_of_le {a x : ℝ} (hx : x ≤ 1) : freeDepth a x = depth a 1 x := by
  unfold freeDepth; simp [hx]

lemma freeDepth_of_gt {a x : ℝ} (hx : 1 < x) : freeDepth a x = 0 := by
  unfold freeDepth; simp [not_le.mpr hx]

/-- **The scale relation** `e^{a/2} ≤ P_*(a) ≤ 4√a e^{a/2}` for `a ≥ 1`. -/
lemma Pstar_scale {a : ℝ} (ha : 1 ≤ a) :
    1 * exp (a / 2) ≤ Pstar a ∧ Pstar a ≤ 4 * √a * exp (a / 2) := by
  obtain ⟨h1, h2⟩ := Pstar_bounds ha
  have hs : 1 ≤ √a := by rw [show (1 : ℝ) = √1 from sqrt_one.symm]; exact sqrt_le_sqrt ha
  have := mul_le_mul_of_nonneg_right hs (exp_pos (a / 2)).le
  exact ⟨by linarith, h2⟩

/-- **Lemma `reactbridgev5:reserve`, the depth multiplier, for the constructed family**: for every
`H > 0` and all sufficiently large `β`, uniformly in `ν`, at every `x ≥ 0`,
`(1 + d_b(x))√E(x) ≤ (1 + 4(H + 2)(a + log 4))√E(x) + P^{-H}`. -/
theorem reserve_multiplier_family (hF : ColdFamily K K') {H : ℝ} (hH : 0 < H) :
    ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ x, 0 ≤ x →
      (1 + freeDepth (mZero K K' β ν).2.2.2.1 x) * √(exp (asmW K K' β ν (mZero K K' β ν) x)) ≤
        (1 + 4 * (H + 2) * ((mZero K K' β ν).2.2.2.1 + |log 4|)) *
            √(exp (asmW K K' β ν (mZero K K' β ν) x)) +
          Pstar (mZero K K' β ν).2.2.2.1 ^ (-H) := by
  obtain ⟨P₀, -, hmult⟩ := depth_multiplier (C := 10 ^ 4) (c₂ := 4) (by norm_num) hH (by norm_num)
  obtain ⟨βT, hT⟩ := thermal_shapes hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  refine ⟨max (max βT P₀) (max βZ βA), fun β hβ ν hν x hx => ?_⟩
  have hβT : βT ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβP : P₀ ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβZ : βZ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have hβA : βA ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν hν
  have F := hA β hβA ν hν _ hy hy0
  have hPb := F.beta_le_Pb
  have hb := F.hβ
  obtain ⟨ha, hcold, -⟩ := hT β hβT ν hν
  have ha1 : 1 ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  refine hmult (a := (mZero K K' β ν).2.2.2.1) (P := Pstar (mZero K K' β ν).2.2.2.1)
    (d := freeDepth (mZero K K' β ν).2.2.2.1)
    (E := fun x => exp (asmW K K' β ν (mZero K K' β ν) x)) (by linarith) (by linarith)
    (Pstar_scale ha1).2 (fun x hx0 hx1 => ?_) (fun x hx1 => freeDepth_of_gt hx1) x hx
  rw [freeDepth_of_le hx1]
  exact (hcold x ⟨hx0, hx1⟩).2

/-- The temperature `x ↦ e^{w(max(x, 0))}` of a profile with `AsmFacts` is continuous. -/
lemma AsmFacts.continuous_E_max {β ν : ℝ} {y : V5} (F : AsmFacts K K' β ν y) :
    Continuous fun x => exp (asmW K K' β ν y (max x 0)) := by
  have hc : ContinuousOn (asmW K K' β ν y) (Ici 0) := fun ξ hξ =>
    (F.ode ξ hξ).2.2.1.continuousAt.continuousWithinAt
  have h := hc.comp_continuous (continuous_id.max continuous_const) (fun x => le_max_right x 0)
  exact continuous_exp.comp h

set_option maxHeartbeats 1000000 in
/-- **Lemma `reactbridgev5:reserve`, the Gaussian reserve transfer, for the constructed family**:
for every `H > 0` there is `β₁` such that for all `βs, βt ≥ β₁` (uniformly in `ν`) with
`|a_s - a_t| ≤ 1` and every measurable `u` with `√E_tu ∈ X_t`, `u ∈ X̃_t`:
`√E_tu ∈ X_s` and `‖√E_tu‖_{X_s} ≤ e^{R₀²/4}‖√E_tu‖_{X_t} + P_t^{-H}‖u‖_{X̃_t}`. -/
theorem reserve_transfer_family (hF : ColdFamily K K') {H : ℝ} (hH : 0 < H) :
    ∃ β₁ : ℝ, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ βs βt : ℝ, β₁ ≤ βs → β₁ ≤ βt →
      |(mZero K K' βs ν).2.2.2.1 - (mZero K K' βt ν).2.2.2.1| ≤ 1 → ∀ {u : ℝ → ℝ}, Measurable u →
      IntegrableOn (fun x => exp (asmW K K' βt ν (mZero K K' βt ν) x) * u x ^ 2 *
        gw (mZero K K' βt ν).2.2.2.1 x) (Ioi 0) →
      IntegrableOn (fun x => u x ^ 2 * gw ((mZero K K' βt ν).2.2.2.1 / 2) x) (Ioi 0) →
      IntegrableOn (fun x => exp (asmW K K' βt ν (mZero K K' βt ν) x) * u x ^ 2 *
        gw (mZero K K' βs ν).2.2.2.1 x) (Ioi 0) ∧
        √(∫ x in Ioi 0, exp (asmW K K' βt ν (mZero K K' βt ν) x) * u x ^ 2 *
            gw (mZero K K' βs ν).2.2.2.1 x) ≤
          exp (reserveRadius H ^ 2 / 4) *
              √(∫ x in Ioi 0, exp (asmW K K' βt ν (mZero K K' βt ν) x) * u x ^ 2 *
                gw (mZero K K' βt ν).2.2.2.1 x) +
            Pstar (mZero K K' βt ν).2.2.2.1 ^ (-H) *
              √(∫ x in Ioi 0, u x ^ 2 * gw ((mZero K K' βt ν).2.2.2.1 / 2) x) := by
  obtain ⟨a₀, -, htr⟩ := reserve_transfer (C := 24) (c₁ := 1) (c₂ := 4) hH (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨βT, hT⟩ := thermal_shapes hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  refine ⟨max (max βT (exp a₀)) (max βZ βA), fun ν hν βs βt hs ht hst u hu hIt hJt => ?_⟩
  have hβT : βT ≤ βt := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
  have hβE : exp a₀ ≤ βt := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
  have hβZ : βZ ≤ βt := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
  have hβA : βA ≤ βt := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht
  obtain ⟨hy, hy0⟩ := hZ βt hβZ ν hν
  have F := hA βt hβA ν hν _ hy hy0
  obtain ⟨ha, -, hhot⟩ := hT βt hβT ν hν
  set at' := (mZero K K' βt ν).2.2.2.1 with hat'
  set as := (mZero K K' βs ν).2.2.2.1 with has'
  have ha1 : 1 ≤ at' := by linarith
  -- `a_t ≥ a₀`: `a_t ≥ 2 log β_t - log log β_t - 7 ≥ log β_t ≥ a₀`
  have hat0 : a₀ ≤ at' := by
    have h1 := (abs_le.mp F.haβ).1
    have h2 := F.loglog_le
    have h3 : a₀ ≤ log βt := by
      have := Real.log_le_log (exp_pos a₀) hβE
      rwa [Real.log_exp] at this
    linarith
  -- the continuous representative of `E_t`
  set E : ℝ → ℝ := fun x => exp (asmW K K' βt ν (mZero K K' βt ν) (max x 0)) with hE
  have hEc : Continuous E := F.continuous_E_max
  have hEq : EqOn E (fun x => exp (asmW K K' βt ν (mZero K K' βt ν) x)) (Ioi 0) := fun x hx => by
    simp only [hE, max_eq_left (le_of_lt (mem_Ioi.mp hx))]
  have hEq' : ∀ g : ℝ → ℝ, EqOn (fun x => E x * u x ^ 2 * g x)
      (fun x => exp (asmW K K' βt ν (mZero K K' βt ν) x) * u x ^ 2 * g x) (Ioi 0) :=
    fun g x hx => by simp only [hEq hx]
  have hdiff : |as - at'| ≤ 1 := hst
  have hscale := Pstar_scale ha1
  have h := htr (as := as) (at' := at') (Pt := Pstar at') (E := E) (u := u) hat0 hdiff
    hscale.1 hscale.2 hEc.measurable hu (fun x _ => (exp_pos _).le)
    (fun x hx => by
      have e : E x = exp (asmW K K' βt ν (mZero K K' βt ν) x) := by
        simp only [hE, max_eq_left (by linarith : (0 : ℝ) ≤ x)]
      rw [e]; exact (hhot x hx).2)
    (hIt.congr_fun (hEq' (gw at')).symm measurableSet_Ioi) hJt
  obtain ⟨hI, hb⟩ := h
  rw [setIntegral_congr_fun measurableSet_Ioi (hEq' (gw as)),
    setIntegral_congr_fun measurableSet_Ioi (hEq' (gw at'))] at hb
  exact ⟨hI.congr_fun (hEq' (gw as)) measurableSet_Ioi, hb⟩

end ThermoBlowup
