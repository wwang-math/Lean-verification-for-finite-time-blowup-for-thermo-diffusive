import ThermoBlowup.InitRegions
import ThermoBlowup.FinalCols2

/-!
# The nonlinear terms at the initial datum

`datum_nonlin`: for the datum `(F₀(α), T₀(α))` the full nonlinearity `𝒩 = 𝒩_exp + χℒ_h` satisfies
`‖𝒩‖_{X²} ≤ N(a)P(Δ₀² + B⁻¹) + P^{−2}`. On the strip `|η| ≤ K log P` it is quadratically small; in the cold region
`E` is small, and in the hot region and on the annulus of the cutoff the reference fuel is.
-/

open Set Filter Topology MeasureTheory
open scoped Real

namespace ThermoBlowup.Datum

open ThermoBlowup.Dyn ThermoBlowup.DynCold ThermoBlowup.ChartC1 ThermoBlowup.Terminal ThermoBlowup.Dyn.Final

/-- The cold region. -/
lemma nl_region_cold {ρ : ℕ} (hρ : 2 ≤ ρ) {P B cρ f u v w₀ wf W τ : ℝ} (hP : 100 ≤ P) (hcρ : cρ = 2 ^ ρ)
    (hB : 40000 * cρ * P + 1000000 * cρ ≤ B) (hf0 : 0 ≤ f) (hf : f ≤ P) (h1 : 0 ≤ f + u) (h2 : f + u ≤ 2 * f)
    (hu : |u| ≤ f) (hd0 : 0 ≤ wf - w₀) (hd : wf - w₀ ≤ P + 20) (hW : |wf - W| ≤ 16) (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 8)
    (hv : |v| ≤ τ * (1 + (wf - w₀))) (hE : Real.exp w₀ ≤ (P ^ 8)⁻¹)
    (hE2 : Real.exp (wf + 1 / 4 - 3 / 4 * (wf - w₀)) ≤ (P ^ 8)⁻¹) :
    Real.exp w₀ * |nlT ρ B f u v (w₀ - W)| ≤ (P ^ 3)⁻¹ := by
  have hcρ1 : 1 ≤ cρ := by rw [hcρ]; exact one_le_pow₀ one_le_two
  have hρ1 : (1 : ℝ) ≤ ρ := by exact_mod_cast (by omega : 1 ≤ ρ)
  have hP0 : 0 < P := by linarith
  obtain ⟨d, hde⟩ : ∃ d, d = wf - w₀ := ⟨_, rfl⟩
  rw [← hde] at hd0 hd hv hE2
  have hcP : P ≤ cρ * P := le_mul_of_one_le_left hP0.le hcρ1
  have hB0 : 0 < B := by nlinarith
  have hv1 : |v| ≤ (1 + d) / 8 := by
    refine hv.trans ?_
    have := mul_le_mul_of_nonneg_right hτ (by linarith : 0 ≤ 1 + d)
    linarith
  have hW' := abs_le.mp hW
  have hv' := abs_le.mp hv1
  have hY : |w₀ - W + v| ≤ 17 * (1 + d) := by
    rw [abs_le]; constructor <;> linarith
  have h17 : 2312 * cρ * (1 + d) ≤ B := by
    have h3 : 2312 * cρ * (1 + d) ≤ 2312 * cρ * (P + 21) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h4 : 0 ≤ cρ * P := by positivity
    nlinarith
  have hYB : |w₀ - W + v| ≤ (ρ : ℝ) * B := by
    refine hY.trans (le_trans ?_ (le_mul_of_one_le_left hB0.le hρ1))
    have h3 : 1 + d ≤ cρ * (1 + d) := le_mul_of_one_le_left (by linarith) hcρ1
    linarith
  have hQ := VIIA.lawQB_le_sq_of_ge_one (ρ := ρ) (by omega) hB0 hYB
  have hQ2 : lawQB ρ B (w₀ - W + v) ≤ (1 + d) / 8 := by
    refine hQ.trans ?_
    rw [div_le_iff₀ hB0, ← hcρ]
    have h3 : (w₀ - W + v) ^ 2 ≤ (17 * (1 + d)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hY 2
    calc cρ * (w₀ - W + v) ^ 2 ≤ cρ * (17 * (1 + d)) ^ 2 := mul_le_mul_of_nonneg_left h3 (by linarith)
      _ = (1 + d) / 8 * (2312 * cρ * (1 + d)) := by ring
      _ ≤ (1 + d) / 8 * B := mul_le_mul_of_nonneg_left h17 (by linarith)
  have hexp : Real.exp w₀ * Real.exp (v + lawQB ρ B (w₀ - W + v)) ≤ (P ^ 8)⁻¹ := by
    rw [← Real.exp_add]
    refine le_trans (Real.exp_le_exp.mpr ?_) hE2
    linarith [hv'.2]
  have h3 := nl_coarse (ρ := ρ) (B := B) (v := v) (y := w₀ - W) (Real.exp_pos w₀).le hf0 h1 h2 hu
  refine h3.trans ?_
  have hPi : 0 < (P ^ 8)⁻¹ := by positivity
  have h4 : (2 + |v|) * Real.exp w₀ ≤ P * (P ^ 8)⁻¹ :=
    mul_le_mul (by linarith) hE (Real.exp_pos _).le hP0.le
  have h5 : 2 * (Real.exp w₀ * Real.exp (v + lawQB ρ B (w₀ - W + v))) + (2 + |v|) * Real.exp w₀ ≤
      2 * P * (P ^ 8)⁻¹ := by
    have h6 : 2 * (P ^ 8)⁻¹ ≤ P * (P ^ 8)⁻¹ := mul_le_mul_of_nonneg_right (by linarith) hPi.le
    linarith
  have h7 : 0 ≤ 2 * P * (P ^ 8)⁻¹ := by positivity
  calc f * (2 * (Real.exp w₀ * Real.exp (v + lawQB ρ B (w₀ - W + v))) + (2 + |v|) * Real.exp w₀) ≤
        P * (2 * P * (P ^ 8)⁻¹) := mul_le_mul hf h5 (by positivity) hP0.le
    _ = 2 / P ^ 3 * (P ^ 3)⁻¹ := by field_simp
    _ ≤ 1 * (P ^ 3)⁻¹ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_le_one (by positivity)]
        have : (100 : ℝ) ^ 3 ≤ P ^ 3 := pow_le_pow_left₀ (by norm_num) hP 3
        linarith [show (100 : ℝ) ^ 3 = 1000000 by norm_num]
    _ = (P ^ 3)⁻¹ := one_mul _

/-- The strip. -/
lemma nl_region_strip {ρ : ℕ} (hρ : 2 ≤ ρ) {P B cρ f u v w₀ wf W t r : ℝ} (hcρ : cρ = 2 ^ ρ) (hB0 : 0 < B)
    (hrB : r + 17 ≤ B) (hr : 1 ≤ r) (hf0 : 0 ≤ f) (hf : f ≤ r) (hd0 : 0 ≤ wf - w₀) (hd : wf - w₀ ≤ r)
    (hW : |wf - W| ≤ 16) (ht : |u| + |v| ≤ t) (ht1 : t ≤ 1 / 2) (hq : cρ * (r + 17) ^ 2 / B ≤ 1 / 2)
    (hY0 : -((ρ : ℝ) * B) ≤ w₀ - W + v) (hE : Real.exp w₀ ≤ 10 ^ 4 * P ^ 2) :
    Real.exp w₀ * |nlT ρ B f u v (w₀ - W)| ≤ 5 * 10 ^ 4 * r * P ^ 2 * (t ^ 2 + cρ * (r + 17) ^ 2 / B) := by
  have hcρ1 : 1 ≤ cρ := by rw [hcρ]; exact one_le_pow₀ one_le_two
  have hρ1 : (1 : ℝ) ≤ ρ := by exact_mod_cast (by omega : 1 ≤ ρ)
  have hW' := abs_le.mp hW
  have hu0 := abs_nonneg u
  have hv' := abs_le.mp (show |v| ≤ 1 / 2 by linarith)
  have hY : |w₀ - W + v| ≤ r + 17 := by
    rw [abs_le]; constructor <;> linarith
  have hYB : |w₀ - W + v| ≤ (ρ : ℝ) * B := (hY.trans hrB).trans (le_mul_of_one_le_left hB0.le hρ1)
  have hQ := VIIA.lawQB_le_sq_of_ge_one (ρ := ρ) (by omega) hB0 hYB
  have hQ2 : lawQB ρ B (w₀ - W + v) ≤ cρ * (r + 17) ^ 2 / B := by
    refine hQ.trans (div_le_div_of_nonneg_right ?_ hB0.le)
    rw [← hcρ]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hY 2
  have hQ0 := VI.lawQB_nonneg_of_ge_neg_rho_mul hρ hB0 hY0
  have h3 := nl_strip (Nf := r) hr hf0 hf ht ht1 hQ0 hQ2 hq
  calc Real.exp w₀ * |nlT ρ B f u v (w₀ - W)| ≤ (10 ^ 4 * P ^ 2) * (5 * r * (t ^ 2 + cρ * (r + 17) ^ 2 / B)) :=
        mul_le_mul hE h3 (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- The hot region and the annulus of the cutoff. -/
lemma nl_region_hot {ρ : ℕ} (hρ : 2 ≤ ρ) {P B CB cρ f u v w₀ W κ z x Ch : ℝ} (hP : 1 ≤ P) (hcρ : cρ = 2 ^ ρ) (hB0 : 0 < B)
    (hB : 17 * cρ ≤ B) (hBu : B ≤ CB * P ^ 2) (hx : 0 ≤ x) (hf0 : 0 ≤ f) (hf : f ≤ (P ^ 9)⁻¹ * (1 + x))
    (h1 : 0 ≤ f + u) (h2 : f + u ≤ 2 * f) (hu : |u| ≤ f) (hE : Real.exp w₀ ≤ 10 ^ 4 * P ^ 2) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hYl : -((ρ : ℝ) * B) ≤ w₀ - W + z) (hYu : w₀ - W + z ≤ 17) (hz : |z| ≤ 1) (hy : |w₀ - W| ≤ 3 * P * (1 + x))
    (hv : v = κ * (ρ * B + (w₀ - W) + z) - (ρ * B + (w₀ - W))) (hW : W ≤ 2 * Real.log P + 2) (hCB : 0 ≤ CB)
    (hCh : Ch = 2 * Real.exp 36 + 10 ^ 4 * (ρ * CB + 6)) (hChP : Ch ≤ P) :
    Real.exp w₀ * |nlT ρ B f u v (w₀ - W)| ≤ (P ^ 3)⁻¹ * (1 + x) ^ 2 := by
  have hρ1 : (1 : ℝ) ≤ ρ := by exact_mod_cast (by omega : 1 ≤ ρ)
  have hP0 : 0 < P := by linarith
  have hρB : 0 < (ρ : ℝ) * B := by positivity
  -- the exponential
  have hexp : Real.exp w₀ * Real.exp (v + lawQB ρ B (w₀ - W + v)) ≤ Real.exp 36 * P ^ 2 := by
    have e1 : 1 + (w₀ - W + v) / ((ρ : ℝ) * B) = κ * (1 + (w₀ - W + z) / ((ρ : ℝ) * B)) := by
      rw [hv]; field_simp; ring
    rw [← Real.exp_add, law_add, e1]
    have h3 := law_upper (ρ := ρ) (Y₀ := 17) hρ hB0 (by norm_num) (by rw [← hcρ]; linarith) hκ0 hκ1 hYl hYu
    have h4 : Real.exp 36 * P ^ 2 = Real.exp (36 + 2 * Real.log P) := by
      rw [Real.exp_add]
      congr 1
      rw [show (2 : ℝ) * Real.log P = ((2 : ℕ) : ℝ) * Real.log P by norm_num, ← Real.log_pow,
        Real.exp_log (pow_pos hP0 2)]
    rw [h4]
    exact Real.exp_le_exp.mpr (by linarith)
  have hv1 : |v| ≤ ρ * B + 3 * P * (1 + x) + 1 := by
    have e1 : v = (κ - 1) * (ρ * B) + ((κ - 1) * (w₀ - W) + κ * z) := by rw [hv]; ring
    rw [e1]
    have hk1 : |κ - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have h3 := abs_add_le ((κ - 1) * (ρ * B)) ((κ - 1) * (w₀ - W) + κ * z)
    have h4 := abs_add_le ((κ - 1) * (w₀ - W)) (κ * z)
    rw [abs_mul, abs_of_pos hρB] at h3
    rw [abs_mul, abs_mul, abs_of_nonneg hκ0] at h4
    have h5 := mul_le_mul_of_nonneg_right hk1 hρB.le
    have h6 := mul_le_mul_of_nonneg_right hk1 (abs_nonneg (w₀ - W))
    have h7 := mul_le_mul hκ1 hz (abs_nonneg z) zero_le_one
    linarith
  have h3 := nl_coarse (ρ := ρ) (B := B) (v := v) (y := w₀ - W) (Real.exp_pos w₀).le hf0 h1 h2 hu
  refine h3.trans ?_
  have hP2 : P ≤ P ^ 2 := by nlinarith
  have h1x : 1 ≤ 1 + x := by linarith
  have hP21 : 1 ≤ P ^ 2 := one_le_pow₀ hP
  have h4 : 2 + |v| ≤ (ρ * CB + 6) * (P ^ 2 * (1 + x)) := by
    have h5 : (ρ : ℝ) * B ≤ ρ * CB * (P ^ 2 * (1 + x)) := by
      calc (ρ : ℝ) * B ≤ ρ * (CB * P ^ 2) := mul_le_mul_of_nonneg_left hBu (by linarith)
        _ = ρ * CB * (P ^ 2 * 1) := by ring
        _ ≤ ρ * CB * (P ^ 2 * (1 + x)) := by gcongr
    have h6 : 3 * P * (1 + x) ≤ 3 * (P ^ 2 * (1 + x)) := by
      have := mul_le_mul_of_nonneg_right hP2 (by linarith : 0 ≤ 1 + x)
      linarith
    have h7 : 1 ≤ P ^ 2 * (1 + x) := one_le_mul_of_one_le_of_one_le hP21 h1x
    linarith
  have h5 : 2 * (Real.exp w₀ * Real.exp (v + lawQB ρ B (w₀ - W + v))) + (2 + |v|) * Real.exp w₀ ≤
      Ch * (P ^ 4 * (1 + x)) := by
    have h6 : (2 + |v|) * Real.exp w₀ ≤ (ρ * CB + 6) * (P ^ 2 * (1 + x)) * (10 ^ 4 * P ^ 2) :=
      mul_le_mul h4 hE (Real.exp_pos _).le (by positivity)
    have h7 : Real.exp 36 * P ^ 2 ≤ Real.exp 36 * (P ^ 4 * (1 + x)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      have h8 : P ^ 2 ≤ P ^ 4 := pow_le_pow_right₀ hP (by norm_num)
      calc P ^ 2 ≤ P ^ 4 := h8
        _ ≤ P ^ 4 * (1 + x) := le_mul_of_one_le_right (by positivity) h1x
    rw [hCh]
    calc _ ≤ 2 * (Real.exp 36 * (P ^ 4 * (1 + x))) + (ρ * CB + 6) * (P ^ 2 * (1 + x)) * (10 ^ 4 * P ^ 2) := by
          linarith
      _ = _ := by ring
  have hCh0 : 0 ≤ Ch := by rw [hCh]; positivity
  calc f * (2 * (Real.exp w₀ * Real.exp (v + lawQB ρ B (w₀ - W + v))) + (2 + |v|) * Real.exp w₀) ≤
        (P ^ 9)⁻¹ * (1 + x) * (Ch * (P ^ 4 * (1 + x))) := mul_le_mul hf h5 (by positivity) (by positivity)
    _ ≤ (P ^ 9)⁻¹ * (1 + x) * (P * (P ^ 4 * (1 + x))) := by gcongr
    _ = (P ^ 3)⁻¹ * (1 + x) ^ 2 * P⁻¹ := by field_simp
    _ ≤ (P ^ 3)⁻¹ * (1 + x) ^ 2 * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact inv_le_one_of_one_le₀ hP
    _ = _ := mul_one _

set_option maxHeartbeats 4000000 in
/-- **The nonlinearity of the datum, pointwise**: quadratically small on the strip `|η| ≤ K log P`, negligible elsewhere. -/
theorem datum_point {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) {ρ : ℕ} (hρ : 2 ≤ ρ) (hp : pExp ρ < ν⁻¹)
    (C : CutsData) {χ : ℝ → ℝ} (hχ : IsPhysCutoff C.R χ) (hK2 : CutsK2 Φ.PF C)
    (hAdm : rc9_admissible_statement' Φ.PF ρ C χ) (M₀ Pf Pamp : PosPoly) (hPf : 1 ≤ Pf.coeff 0)
    (hPamp : 1 ≤ Pamp.coeff 0) :
    ∃ N : PosPoly, ∀ᶠ β₀ in atTop, ∀ hβ₀ : Φ.β₁ ≤ β₀, ∀ K₀, C.Kminus ≤ K₀ → K₀ ≤ C.Kplus → ∀ α : Fin 4 → ℝ,
      InAlphaRange ρ M₀ Pf Pamp (refA ν β₀) (Dyn.refP ν β₀) β₀ α → ∀ (k : ℝ) (y : ChartState) (F T : ℝ → ℝ → ℝ),
      y = yD Φ.PF K₀ hβ₀ α k → (F = fun _ X => familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X) →
      (T = fun _ X => familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X) →
      0 < y.B ρ ∧ Continuous (familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ α) ∧ Continuous (familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ α) ∧
      ∀ x, 0 ≤ x → χ (y.lam ρ * x) * (profEvalE ν β₀ x * |nlT ρ (y.B ρ) (Dyn.profF ν β₀ x) (y.rawZu ν ρ F x)
          (y.rawZv ν ρ T x) (y.yh ν x)|) ≤
        (if |Dyn.etaCoord (Dyn.refP ν β₀) x| ≤ C.K * Real.log (Dyn.refP ν β₀) then
          N.eval (refA ν β₀) * Dyn.refP ν β₀ ^ 2 * (deltaScale M₀ ρ (refA ν β₀) β₀ ^ 2 + (y.B ρ)⁻¹) else 0) +
        (Dyn.refP ν β₀ ^ 3)⁻¹ * (1 + x) ^ 2 := by
  have hν := hνI Φ
  have hν0 : 0 < ν := by linarith [hν.1]
  have hν2 := Φ.hν2
  obtain ⟨Cbd, N, Ninit, Np, βad, -, -, had⟩ := hAdm Φ.two_thirds_lt Φ.hν2 hρ hp hχ hK2 M₀ Pf Pamp hPf hPamp
  have hω : 0 < omega0 ρ := by
    have := one_lt_pExp (by exact_mod_cast (by omega : 1 < ρ) : (1 : ℝ) < ρ)
    unfold omega0; linarith
  obtain ⟨Nr, hstrip⟩ := ev_strip_region hν C
  obtain ⟨CB, hCB0, hBup⟩ := ev_B_upper hν hρ C.hKminus_pos
  have hKp : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
  obtain ⟨cρ, hcρ⟩ : ∃ cρ : ℝ, cρ = 2 ^ ρ := ⟨_, rfl⟩
  have hcρ1 : 1 ≤ cρ := by rw [hcρ]; exact one_le_pow₀ one_le_two
  obtain ⟨β₂, -, hBlow⟩ := V.chartB_large_bounds hρ C.hKminus_pos C.hKmp (40000 * cρ) (1000000 * cρ)
  obtain ⟨β₃, -, h3⟩ := V.refDepth_bounds
  obtain ⟨β₄, -, h4⟩ := V.strip_profile_bounds
  obtain ⟨β₅, -, h5⟩ := V.profF_global_upper
  -- the constant of the hot region
  obtain ⟨Ch, hCh⟩ : ∃ Ch : ℝ, Ch = 2 * Real.exp 36 + 10 ^ 4 * (ρ * CB + 6) := ⟨_, rfl⟩
  have hCh0 : 0 < Ch := by rw [hCh]; positivity
  -- the polynomial of the strip
  obtain ⟨N1, hN1⟩ : ∃ N1 : PosPoly, N1 = (PosPoly.const (5 * 10 ^ 4) (by norm_num)).mul (Nr.mul
      (((PosPoly.const 64 (by norm_num)).mul (N.mul N)).add ((PosPoly.const cρ (by linarith)).mul
        ((Nr.add (PosPoly.const 17 (by norm_num))).mul (Nr.add (PosPoly.const 17 (by norm_num))))))) := ⟨_, rfl⟩
  obtain ⟨Nd, hnorms⟩ := datum_norms Φ hρ hp C hχ hK2 hAdm M₀ Pf Pamp hPf hPamp (H := 1) zero_le_one
  refine ⟨N1, ?_⟩
  filter_upwards [eventually_ge_atTop βad, frameVarpi_frame1_le Φ Np hω, ev_scales hν, hstrip, hBup,
    eventually_ge_atTop β₂, eventually_ge_atTop β₃, eventually_ge_atTop β₄, eventually_ge_atTop β₅,
    ev_cold_region hν C, ev_hot_region hν C, ev_logP hν, yh_le hν hν2,
    ev_deltaScale hν hρ M₀ ((N.add (PosPoly.const 1 one_pos)).mul ((PosPoly.const 8 (by norm_num)).mul N)) (η := 1 / 8)
      (by norm_num),
    annulus_envelope hν hρ (R := C.R) (Kplus := C.Kplus) (Xc := C.Xc) C.hR_pos hKp,
    eventually_ge_atTop (Ch + 50),
    ev_poly hν (((PosPoly.const cρ (by linarith)).mul ((Nr.add (PosPoly.const 17 (by norm_num))).mul
      (Nr.add (PosPoly.const 17 (by norm_num)))))) (κ := 1) one_pos (η := 1 / 2) (by norm_num),
    hnorms]
    with β₀ q1 q2 ⟨s1, s2, s3, s4, s5, _⟩ ⟨hNr1, q3⟩ q4 q5 q6 q7 q8 q9 q10 ⟨_, q11⟩ q12 ⟨hΔ, q13⟩ q14 q15 q16 q17
      hβ₀ K₀ hK1 hK2' α hα k y F T hy hF hT
  obtain ⟨-, hh1, -, -, hXi, -⟩ := q17 hβ₀ K₀ hK1 hK2' α hα k y F T hy hF hT
  have hβ0 : 0 < β₀ := by linarith
  have hK0 : 0 < K₀ := lt_of_lt_of_le C.hKminus_pos hK1
  have ha0 : 0 ≤ refA ν β₀ := by linarith
  have hyβ : y.β = β₀ := by rw [hy]; rfl
  have hyK : y.K = K₀ := by rw [hy]; rfl
  have hyB : y.B ρ = chartB ρ β₀ K₀ := by rw [hy]; rfl
  have hyW : y.Wh = calW β₀ + 2 * y.h := by rw [hy]; rfl
  have hyyh : ∀ x, y.yh ν x = Dyn.profW ν β₀ x - y.Wh := fun x => by
    unfold ChartState.yh; rw [hyβ]
  obtain ⟨hcont0, hα'⟩ := had β₀ K₀ hβ₀ q1 hK1 hK2'
  obtain ⟨dF, dT, -, z1, z2, z3, z4, -, z5, -, z6, -⟩ := hα' α hα
  have hP1 : 1 ≤ Dyn.refP ν β₀ := by linarith
  obtain ⟨e0, e1⟩ := epsStar_le (N := N) (Np := Np) (c1 := (Φ.PF.five β₀ hβ₀).pinCoeff .frame1)
      (c2 := (Φ.PF.five β₀ hβ₀).pinCoeff .frame2) hPf hPamp ha0 hP1 hΔ hω.le
      ((Φ.PF.five β₀ hβ₀).hnorm_frame1) ((Φ.PF.five β₀ hβ₀).hnorm_frame2) (q2 hβ₀) hα
  obtain ⟨es, hes⟩ : ∃ es, es = alphaEpsStar ν β₀ ρ M₀ Np N ((Φ.PF.five β₀ hβ₀).eig .frame1)
      ((Φ.PF.five β₀ hβ₀).pinCoeff .frame1) ((Φ.PF.five β₀ hβ₀).pinCoeff .frame2) α := ⟨_, rfl⟩
  -- the scales
  obtain ⟨P, hP⟩ : ∃ P, P = Dyn.refP ν β₀ := ⟨_, rfl⟩
  obtain ⟨B, hBe⟩ : ∃ B, B = y.B ρ := ⟨_, rfl⟩
  obtain ⟨Δ, hΔe⟩ : ∃ Δ, Δ = deltaScale M₀ ρ (refA ν β₀) β₀ := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = N.eval (refA ν β₀) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = Nr.eval (refA ν β₀) := ⟨_, rfl⟩
  obtain ⟨W, hWe⟩ : ∃ W, W = y.Wh := ⟨_, rfl⟩
  obtain ⟨wf, hwf⟩ : ∃ wf, wf = sSup (Dyn.profW ν β₀ '' Ici 0) := ⟨_, rfl⟩
  have hn0 : 0 ≤ n := by rw [hn]; exact N.eval_nonneg ha0
  have hr1 : 1 ≤ r := by rw [hr]; exact hNr1
  obtain ⟨-, -, -, hBl⟩ := hBlow ν hν β₀ q5 K₀ ⟨by linarith [C.hKminus_pos], hK2'⟩
  have hBu := q4 K₀ hK1
  obtain ⟨hbdd, d0, -, dW, -, -⟩ := h3 ν hν β₀ q6
  obtain ⟨g1, -⟩ := h4 ν hν β₀ q7
  obtain ⟨f1, -⟩ := h5 ν hν β₀ q8
  have hqΘ := qTheta hρ y (by rw [hyβ]; exact hβ0) (by rw [hyK]; exact hK0)
  have hq0 : 0 < y.q := by unfold ChartState.q; rw [hyβ, hyK]; positivity
  have hlam : 0 < y.lam ρ := Real.exp_pos _
  have hh := abs_le.mp hh1
  rw [← hyB, ← hBe, ← hP] at hBl hBu
  rw [← hBe] at hqΘ
  rw [← hwf] at dW
  rw [← hWe] at hyW
  simp only [← hWe] at hyyh
  have hP1' : 1 ≤ P := by rw [hP]; exact hP1
  have hP0 : 0 < P := by linarith
  have hβP : β₀ ≤ P := by rw [hP]; exact s5
  have hWwf : |wf - W| ≤ 16 := by
    have := abs_le.mp dW
    rw [abs_le]; constructor <;> linarith
  have hW2 : W ≤ 2 * Real.log P + 2 := by rw [hP]; linarith
  have hcP : P ≤ cρ * P := le_mul_of_one_le_left hP0.le hcρ1
  have hcρ0 : 0 < cρ := by linarith
  have hcP0 : 0 < cρ * P := mul_pos hcρ0 hP0
  have hBl' : 40000 * (cρ * P) + 1000000 * cρ ≤ B := by linarith
  have hB0 : 0 < B := lt_of_lt_of_le (by positivity) hBl
  have hPB : P ≤ B := by linarith
  have h17B : 17 * cρ ≤ B := by linarith
  have hPCh : Ch + 50 ≤ P := q15.trans hβP
  have hP100 : (100 : ℝ) ≤ P := by
    have h6 : (37 : ℝ) ≤ Real.exp 36 := by linarith [Real.add_one_le_exp (36 : ℝ)]
    have h7 : 0 ≤ (10 : ℝ) ^ 4 * (ρ * CB + 6) := by positivity
    rw [hCh] at hPCh
    linarith
  -- the size of the perturbation
  rw [← hes, ← hn] at e1
  rw [← hes] at e0
  have hΔ' : 0 < Δ := by rw [hΔe]; exact hΔ
  rw [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_const, ← hn, ← hΔe] at q13
  have hesΔ0 : 0 ≤ es * Δ := mul_nonneg e0 hΔ'.le
  have hesΔ : (n + 1) * (es * Δ) ≤ 1 / 8 := by
    refine le_trans ?_ q13
    have h6 : es * Δ ≤ 8 * n * Δ := mul_le_mul_of_nonneg_right e1 hΔ'.le
    calc (n + 1) * (es * Δ) ≤ (n + 1) * (8 * n * Δ) := mul_le_mul_of_nonneg_left h6 (by linarith)
      _ = _ := by ring
  have hesΔ1 : es * Δ ≤ 1 / 8 := by
    have : 0 ≤ n * (es * Δ) := mul_nonneg hn0 hesΔ0
    linarith
  have hesΔ2 : n * es * Δ ≤ 1 / 8 := by
    have e : (n + 1) * (es * Δ) = n * es * Δ + es * Δ := by ring
    linarith
  -- the strip constant
  have hq16 : cρ * (r + 17) ^ 2 / B ≤ 1 / 2 := by
    rw [PosPoly.eval_mul, PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const, PosPoly.eval_const, ← hr,
      Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hβ0] at q16
    rw [div_le_iff₀ hB0]
    have h6 : cρ * (r + 17) ^ 2 = cρ * ((r + 17) * (r + 17)) := by ring
    rw [h6]
    linarith
  have hrB : r + 17 ≤ B := by
    rw [div_le_iff₀ hB0] at hq16
    have h6 : r + 17 ≤ cρ * (r + 17) ^ 2 := by
      have h7 : r + 17 ≤ (r + 17) ^ 2 := le_self_pow₀ (by linarith) two_ne_zero
      exact h7.trans (le_mul_of_one_le_left (by positivity) hcρ1)
    linarith
  rw [← hP] at q3 q9 q10 q12 g1
  rw [← hr] at q3
  rw [← hP] at z1 z2 z3 z4 z5
  rw [← hBe, ← hP, ← hΔe]
  refine ⟨hB0, dF.smooth.continuous, dT.smooth.continuous, fun x hx => ?_⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = χ (y.lam ρ * x) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = Dyn.profF ν β₀ x := ⟨_, rfl⟩
  obtain ⟨zu, hzu⟩ : ∃ zu, zu = (familyZ Φ.PF C β₀ hβ₀ α).1 x := ⟨_, rfl⟩
  obtain ⟨zv, hzv⟩ : ∃ zv, zv = (familyZ Φ.PF C β₀ hβ₀ α).2 x := ⟨_, rfl⟩
  obtain ⟨w₀, hw₀⟩ : ∃ w₀, w₀ = Dyn.profW ν β₀ x := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; exact (hχ.2.2.1 _).1
  have hκ1 : κ ≤ 1 := by rw [hκ]; exact (hχ.2.2.1 _).2
  have hf0 : 0 ≤ f := by rw [hf]; exact (f1 x hx).1.le
  have hEe : profEvalE ν β₀ x = Real.exp w₀ := by rw [hw₀]; rfl
  have hE4 : Real.exp w₀ ≤ 10 ^ 4 * P ^ 2 := by rw [← hEe]; exact g1 x hx
  obtain ⟨r1, r2⟩ := datum_raw Φ.PF ρ C (χ := χ) hν0 hβ₀ hβ0 hK0 α k hx
  rw [← hy, ← hF, ← hκ, ← hf, ← hzu] at r1
  rw [← hy, ← hT, ← hκ, hqΘ, hyyh, ← hw₀, ← hzv] at r2
  have hR0 : 0 ≤ (P ^ 3)⁻¹ * (1 + x) ^ 2 := by positivity
  have hI0 : 0 ≤ (if |Dyn.etaCoord P x| ≤ C.K * Real.log P then N1.eval (refA ν β₀) * P ^ 2 * (Δ ^ 2 + B⁻¹) else 0) := by
    split_ifs
    · have := N1.eval_nonneg ha0
      positivity
    · exact le_rfl
  rw [r1, r2, hyyh, ← hw₀, ← hκ, ← hf, hEe]
  rcases eq_or_lt_of_le hκ0 with hκz | hκp
  · rw [← hκz, zero_mul]
    exact add_nonneg hI0 hR0
  -- the physical temperature is nonnegative
  have hT0 : -((ρ : ℝ) * B) ≤ w₀ - W + zv := by
    have h6 := dT.nonneg (y.lam ρ * x)
    have h7 : y.q * T y.τ (y.lam ρ * x) = κ * (ρ * B + (w₀ - W) + zv) := by
      have h8 : y.rawZv ν ρ T x = y.q * (T y.τ (y.lam ρ * x) - y.Theta ρ) - Dyn.profW ν β₀ x + W := by
        unfold ChartState.rawZv; rw [hyβ, hWe]
      rw [r2, ← hw₀] at h8
      linarith
    have h9 : 0 ≤ T y.τ (y.lam ρ * x) := by rw [hT]; exact h6
    have h10 : 0 ≤ κ * (ρ * B + (w₀ - W) + zv) := by rw [← h7]; exact mul_nonneg hq0.le h9
    have h11 := nonneg_of_mul_nonneg_right h10 hκp
    linarith
  -- the sign of the fuel
  have hzf : 0 ≤ f + zu ∧ f + zu ≤ 2 * f := by
    rcases le_total (Dyn.etaCoord P x) (2 * C.Kf * Real.log P + 1) with h6 | h6
    · obtain ⟨h7, h8⟩ := z1 x hx h6
      rw [← hf, ← hzu] at h7 h8
      exact ⟨by linarith, h8⟩
    · have h7 := z2 x hx h6
      rw [← hzu] at h7
      rw [h7]; constructor <;> linarith
  have hu1 : 0 ≤ f + (κ * (f + zu) - f) := by
    have : 0 ≤ κ * (f + zu) := mul_nonneg hκ0 hzf.1
    linarith
  have hu2 : f + (κ * (f + zu) - f) ≤ 2 * f := by
    have : κ * (f + zu) ≤ 1 * (f + zu) := mul_le_mul_of_nonneg_right hκ1 hzf.1
    linarith [hzf.2]
  have hu3 : |κ * (f + zu) - f| ≤ f := by rw [abs_le]; constructor <;> linarith
  have hd0 : 0 ≤ wf - w₀ := by
    have := d0 x hx
    unfold refDepth at this
    rw [hwf, hw₀]; exact this
  have hde : refDepth ν β₀ x = wf - w₀ := by unfold refDepth; rw [hwf, hw₀]
  have hfin : ∀ {b : ℝ}, Real.exp w₀ * |nlT ρ B f (κ * (f + zu) - f) (κ * (ρ * B + (w₀ - W) + zv) - (ρ * B + (w₀ - W)))
      (w₀ - W)| ≤ b → κ * (Real.exp w₀ * |nlT ρ B f (κ * (f + zu) - f)
        (κ * (ρ * B + (w₀ - W) + zv) - (ρ * B + (w₀ - W))) (w₀ - W)|) ≤ b := fun h =>
    (mul_le_of_le_one_left (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) hκ1).trans h
  -- `χ = 1` for `x ≤ 2`
  have hχ1 : x ≤ 2 → κ = 1 := by
    intro h6
    rw [hκ]
    refine hχ.2.2.2.1 _ ?_
    rw [abs_of_nonneg (mul_nonneg hlam.le hx)]
    have h7 : x ≤ y.Xi ρ C.R := by linarith [C.five_lt_Xc]
    unfold ChartState.Xi at h7
    rw [le_div_iff₀ hlam] at h7
    linarith
  rcases le_or_gt |Dyn.etaCoord P x| (C.K * Real.log P) with hη | hη
  · -- the strip
    obtain ⟨-, hx2, hfr, hdr, -, -⟩ := q3 x hx hη
    rw [← hf] at hfr
    rw [hde] at hdr
    have hκe := hχ1 (by linarith)
    have hz := (z4 x hx hη).1
    rw [← hzu, ← hzv, ← hes, ← hΔe] at hz
    have ev : κ * (ρ * B + (w₀ - W) + zv) - (ρ * B + (w₀ - W)) = zv := by rw [hκe]; ring
    have eu : κ * (f + zu) - f = zu := by rw [hκe]; ring
    have h6 := nl_region_strip hρ (P := P) (t := 8 * n * Δ) hcρ hB0 hrB hr1 hf0 hfr hd0 hdr hWwf
      (hz.trans (mul_le_mul_of_nonneg_right e1 hΔ'.le)) (by
        have : 0 ≤ n * (8 * n * Δ) := by positivity
        have e : (n + 1) * (8 * n) * Δ = n * (8 * n * Δ) + 8 * n * Δ := by ring
        linarith) hq16 hT0 hE4
    refine hfin ?_
    rw [ev, eu, ite_eq_left hη]
    refine h6.trans ?_
    have e : N1.eval (refA ν β₀) = 5 * 10 ^ 4 * (r * (64 * (n * n) + cρ * ((r + 17) * (r + 17)))) := by
      rw [hN1]
      simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]
      rw [← hr, ← hn]
    rw [e]
    have hBi : 0 ≤ B⁻¹ := inv_nonneg.mpr hB0.le
    have h7 : (8 * n * Δ) ^ 2 + cρ * (r + 17) ^ 2 / B ≤
        (64 * (n * n) + cρ * ((r + 17) * (r + 17))) * (Δ ^ 2 + B⁻¹) := by
      have h8 : 0 ≤ 64 * (n * n) * B⁻¹ := by positivity
      have h9 : 0 ≤ cρ * ((r + 17) * (r + 17)) * Δ ^ 2 := by positivity
      have e2 : (64 * (n * n) + cρ * ((r + 17) * (r + 17))) * (Δ ^ 2 + B⁻¹) =
          (8 * n * Δ) ^ 2 + cρ * (r + 17) ^ 2 / B + (64 * (n * n) * B⁻¹ + cρ * ((r + 17) * (r + 17)) * Δ ^ 2) := by
        rw [div_eq_mul_inv]; ring
      rw [e2]; linarith
    calc 5 * 10 ^ 4 * r * P ^ 2 * ((8 * n * Δ) ^ 2 + cρ * (r + 17) ^ 2 / B) ≤
          5 * 10 ^ 4 * r * P ^ 2 * ((64 * (n * n) + cρ * ((r + 17) * (r + 17))) * (Δ ^ 2 + B⁻¹)) :=
          mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = 5 * 10 ^ 4 * (r * (64 * (n * n) + cρ * ((r + 17) * (r + 17)))) * P ^ 2 * (Δ ^ 2 + B⁻¹) := by ring
      _ ≤ _ := le_add_of_nonneg_right hR0
  · have h1x : 1 ≤ (1 + x) ^ 2 := one_le_pow₀ (by linarith)
    rw [ite_eq_right (not_le.mpr hη), zero_add]
    rcases lt_abs.mp hη with h6 | h6
    · -- the hot region
      obtain ⟨hx1, hfh⟩ := q10 x hx h6
      rw [← hf] at hfh
      have hxZ : cutPoint C.K P ≤ x := cutPoint_le_of_eta hP0 h6.le
      have hz := (z5 x hxZ).1
      rw [← hzv, ← hn, ← hes, ← hΔe] at hz
      have hy3 : |w₀ - W| ≤ 3 * P * (1 + x) := by
        have h7 := q12 K₀ y.h k 0 hh1 x hx
        have e : (ChartState.mk β₀ K₀ y.h k 0).yh ν x = w₀ - W := by
          show Dyn.profW ν β₀ x - (calW β₀ + 2 * y.h) = _
          rw [hw₀, hyW]
        rwa [e] at h7
      refine hfin ?_
      have hzv' := abs_le.mp (hz.trans hesΔ2)
      have hWwf' := abs_le.mp hWwf
      exact nl_region_hot (CB := CB) (z := zv) hρ hP1' hcρ hB0 h17B hBu hx hf0 hfh hu1 hu2 hu3 hE4 hκ0 hκ1 hT0
        (by linarith) (by rw [abs_le]; constructor <;> linarith) hy3 rfl hW2 hCB0.le hCh (by linarith)
    · -- the cold region
      obtain ⟨hx1, hfP, hEc, hdc, hEd⟩ := q9 x hx (by linarith)
      rw [← hf] at hfP
      rw [hEe] at hEc
      rw [hde] at hdc hEd
      rw [← hwf] at hEd
      have hκe := hχ1 (by linarith)
      have hxc : x ≤ cutPoint (-C.K) P := by
        have h7 : innerC0 + P * (x - 1) < -(C.K * Real.log P) := by
          have h8 : Dyn.etaCoord P x = innerC0 + P * (x - 1) := rfl
          linarith
        unfold cutPoint
        have h8 : x - 1 ≤ (-C.K * Real.log P - innerC0) / P := by
          rw [le_div_iff₀ hP0]; linarith
        linarith
      have hz := (z3 x ⟨hx, hxc⟩).1
      rw [← hzv, ← hes, ← hΔe] at hz
      have hz' : |zv| ≤ es * Δ * (1 + (wf - w₀)) := by rw [← hde]; exact hz
      have ev : κ * (ρ * B + (w₀ - W) + zv) - (ρ * B + (w₀ - W)) = zv := by rw [hκe]; ring
      refine hfin ?_
      rw [ev]
      refine (nl_region_cold hρ hP100 hcρ hBl hf0 hfP hu1 hu2 hu3 hd0 hdc hWwf hesΔ0 hesΔ1 hz' hEc hEd).trans ?_
      exact le_mul_of_one_le_right (by positivity) h1x

/-- The `X²` norm of a constant on a strip of width `r/P` on which the weight is at most `r/P`. -/
lemma strip_norm {a P r M : ℝ} (hP : 0 < P) (hr : 0 ≤ r) (hM : 0 ≤ M) {S : Set ℝ} (hS : MeasurableSet S)
    (h1 : ∀ x ∈ S, 0 ≤ x → |x - 1| ≤ r / P ∧ gw a x ≤ r / P) :
    x2Norm a (S.indicator fun _ => M) (S.indicator fun _ => M) ≤ 2 * M * r / P := by
  have hrP : 0 ≤ r / P := div_nonneg hr hP.le
  obtain ⟨J, hJ⟩ : ∃ J : Set ℝ, J = Icc (1 - r / P) (1 + r / P) := ⟨_, rfl⟩
  have hJm : MeasurableSet J := by rw [hJ]; exact measurableSet_Icc
  have hle : ∀ x ∈ Ioi (0 : ℝ), ((S.indicator (fun _ => M) x) ^ 2 + (S.indicator (fun _ => M) x) ^ 2) * gw a x ≤
      J.indicator (fun _ => 2 * M ^ 2 * (r / P)) x := by
    intro x hx
    by_cases hxS : x ∈ S
    · obtain ⟨h2, h3⟩ := h1 x hxS (le_of_lt hx)
      have hxJ : x ∈ J := by
        rw [hJ]
        have := abs_le.mp h2
        exact ⟨by linarith, by linarith⟩
      rw [indicator_of_mem hxS, indicator_of_mem hxJ]
      calc (M ^ 2 + M ^ 2) * gw a x ≤ (M ^ 2 + M ^ 2) * (r / P) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := by ring
    · rw [indicator_of_notMem hxS]
      have : 0 ≤ J.indicator (fun _ => 2 * M ^ 2 * (r / P)) x := indicator_nonneg (fun _ _ => by positivity) x
      simpa using this
  have hint : IntegrableOn (J.indicator fun _ => 2 * M ^ 2 * (r / P)) (Ioi 0) := by
    refine (IntegrableOn.integrable_indicator ?_ hJm).integrableOn
    rw [hJ]; exact integrableOn_const (by simp)
  have h0 : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ ((S.indicator (fun _ => M) x) ^ 2 + (S.indicator (fun _ => M) x) ^ 2) * gw a x :=
    fun x _ => mul_nonneg (by positivity) (gw_pos a x).le
  have h2 : ∫ x in Ioi (0 : ℝ), ((S.indicator (fun _ => M) x) ^ 2 + (S.indicator (fun _ => M) x) ^ 2) * gw a x ≤
      ∫ x in Ioi (0 : ℝ), J.indicator (fun _ => 2 * M ^ 2 * (r / P)) x := by
    refine integral_mono_of_nonneg ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall h0)) hint
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hle))
  have h3 : ∫ x in Ioi (0 : ℝ), J.indicator (fun _ => 2 * M ^ 2 * (r / P)) x ≤ (2 * M * r / P) ^ 2 := by
    have h4 : ∫ x in Ioi (0 : ℝ), J.indicator (fun _ => 2 * M ^ 2 * (r / P)) x ≤
        ∫ x, J.indicator (fun _ => 2 * M ^ 2 * (r / P)) x := by
      refine setIntegral_le_integral (IntegrableOn.integrable_indicator ?_ hJm)
        (Eventually.of_forall fun x => indicator_nonneg (fun _ _ => by positivity) x)
      rw [hJ]; exact integrableOn_const (by simp)
    refine h4.trans ?_
    rw [integral_indicator hJm, setIntegral_const, hJ, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
    refine le_of_eq ?_
    ring
  unfold x2Norm
  rw [Real.sqrt_le_left (by positivity)]
  exact h2.trans h3

/-- The nonlinearity in terms of the scalar function `nlT`. -/
lemma nonlin_eq {ν : ℝ} (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (y : ChartState) (x : ℝ) :
    nonlinExpU ν ρ χ F T y x = -(χ (y.lam ρ * x) * (profEvalE ν y.β x * nlT ρ (y.B ρ) (Dyn.profF ν y.β x)
      (y.rawZu ν ρ F x) (y.rawZv ν ρ T x) (y.yh ν x))) ∧
    nonlinExpV ν ρ χ F T y x = ν⁻¹ * (χ (y.lam ρ * x) * (profEvalE ν y.β x * nlT ρ (y.B ρ) (Dyn.profF ν y.β x)
      (y.rawZu ν ρ F x) (y.rawZv ν ρ T x) (y.yh ν x))) := by
  have hs : √(profEvalE ν y.β x) * √(profEvalE ν y.β x) = profEvalE ν y.β x := Real.mul_self_sqrt (Real.exp_pos _).le
  constructor
  · unfold nonlinExpU burnDensity nlT
    dsimp only
    rw [neg_inj, ← hs]
    rw [Real.sqrt_mul_self (Real.sqrt_nonneg _)]
    ring
  · unfold nonlinExpV burnDensity nlT
    dsimp only
    rw [← hs]
    rw [Real.sqrt_mul_self (Real.sqrt_nonneg _)]
    ring

set_option maxHeartbeats 2000000 in
/-- **The nonlinearity of the datum**: `‖𝒩‖_{X²} ≤ N(a)P(Δ₀² + B⁻¹) + P^{−2}`. -/
theorem datum_nonlin {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) {ρ : ℕ} (hρ : 2 ≤ ρ) (hp : pExp ρ < ν⁻¹)
    (C : CutsData) {χ : ℝ → ℝ} (hχ : IsPhysCutoff C.R χ) (hK2 : CutsK2 Φ.PF C)
    (hAdm : rc9_admissible_statement' Φ.PF ρ C χ) (M₀ Pf Pamp : PosPoly) (hPf : 1 ≤ Pf.coeff 0)
    (hPamp : 1 ≤ Pamp.coeff 0) :
    ∃ N : PosPoly, ∀ᶠ β₀ in atTop, ∀ hβ₀ : Φ.β₁ ≤ β₀, ∀ K₀, C.Kminus ≤ K₀ → K₀ ≤ C.Kplus → ∀ α : Fin 4 → ℝ,
      InAlphaRange ρ M₀ Pf Pamp (refA ν β₀) (Dyn.refP ν β₀) β₀ α → ∀ (k : ℝ) (y : ChartState) (F T : ℝ → ℝ → ℝ),
      y = yD Φ.PF K₀ hβ₀ α k → (F = fun _ X => familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X) →
      (T = fun _ X => familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X) →
      0 < y.B ρ ∧ InL2 (nonlinExpU ν ρ χ F T y) ∧ InL2 (nonlinExpV ν ρ χ F T y) ∧
      x2Norm (refA ν β₀) (nonlinExpU ν ρ χ F T y) (nonlinExpV ν ρ χ F T y) ≤
        N.eval (refA ν β₀) * Dyn.refP ν β₀ * (deltaScale M₀ ρ (refA ν β₀) β₀ ^ 2 + (y.B ρ)⁻¹) +
          (Dyn.refP ν β₀ ^ 2)⁻¹ := by
  have hν := hνI Φ
  have hν0 : 0 < ν := by linarith [hν.1]
  have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith [hν.1]
  have hνi0 : 0 < ν⁻¹ := inv_pos.mpr hν0
  obtain ⟨N1, h1⟩ := datum_point Φ hρ hp C hχ hK2 hAdm M₀ Pf Pamp hPf hPamp
  obtain ⟨Nr, h2⟩ := ev_strip_region hν C
  obtain ⟨β₂, -, h3⟩ := columns_contDiff Φ.PF
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = √(∫ x in Ioi (0 : ℝ), (1 + x) ^ ((2 * 2 : ℕ) : ℝ) * gw 1 x) := ⟨_, rfl⟩
  have hc₂0 : 0 ≤ c₂ := by rw [hc₂]; exact Real.sqrt_nonneg _
  refine ⟨(PosPoly.const 4 (by norm_num)).mul (N1.mul Nr), ?_⟩
  filter_upwards [h1, h2, eventually_ge_atTop β₂, ev_scales hν, eventually_ge_atTop (4 * c₂)] with β₀ q1 ⟨hNr1, q2⟩ q3
    ⟨s1, s2, s3, s4, s5, _⟩ q4 hβ₀ K₀ hK1 hK2' α hα k y F T hy hF hT
  obtain ⟨hB0, cF, cT, hpt⟩ := q1 hβ₀ K₀ hK1 hK2' α hα k y F T hy hF hT
  have ha0 : 0 ≤ refA ν β₀ := by linarith
  have ha1 : 1 ≤ refA ν β₀ := by linarith
  have hapos : 0 < refA ν β₀ := by linarith
  have hyβ : y.β = β₀ := by rw [hy]; rfl
  obtain ⟨P, hP⟩ : ∃ P, P = Dyn.refP ν β₀ := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by rw [hP]; linarith
  have hP0 : 0 < P := by linarith
  have hPc : 4 * c₂ ≤ P := by rw [hP]; exact q4.trans s5
  rw [← hP] at hpt q2 ⊢
  obtain ⟨r, hr⟩ : ∃ r, r = Nr.eval (refA ν β₀) := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := by rw [hr]; exact hNr1
  have hN10 := N1.eval_nonneg ha0
  obtain ⟨D, hD⟩ : ∃ D, D = deltaScale M₀ ρ (refA ν β₀) β₀ ^ 2 + (y.B ρ)⁻¹ := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; have := inv_pos.mpr hB0; positivity
  obtain ⟨M, hM⟩ : ∃ M, M = N1.eval (refA ν β₀) * P ^ 2 * D := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = {x | |Dyn.etaCoord P x| ≤ C.K * Real.log P} := ⟨_, rfl⟩
  have hSm : MeasurableSet S := by
    rw [hS]
    have : Continuous fun x => |Dyn.etaCoord P x| := by unfold Dyn.etaCoord; fun_prop
    exact measurableSet_le this.measurable measurable_const
  rw [← hD] at hpt ⊢
  rw [← hr] at q2
  have hpt2 : ∀ x, 0 ≤ x → χ (y.lam ρ * x) * (profEvalE ν β₀ x * |nlT ρ (y.B ρ) (Dyn.profF ν β₀ x) (y.rawZu ν ρ F x)
          (y.rawZv ν ρ T x) (y.yh ν x)|) ≤ S.indicator (fun _ => M) x + (P ^ 3)⁻¹ * (1 + x) ^ 2 := by
    intro x hx
    refine (hpt x hx).trans (le_of_eq ?_)
    congr 1
    by_cases h : |Dyn.etaCoord P x| ≤ C.K * Real.log P
    · rw [ite_eq_left h, indicator_of_mem (by rw [hS]; exact h), hM]
    · rw [ite_eq_right h, indicator_of_notMem (by rw [hS]; exact h)]
  -- the two components
  have hU : ∀ x, 0 ≤ x → |nonlinExpU ν ρ χ F T y x| ≤ S.indicator (fun _ => M) x + (P ^ 3)⁻¹ * (1 + x) ^ 2 := by
    intro x hx
    rw [(nonlin_eq ρ χ F T y x).1, abs_neg, abs_mul, abs_mul, abs_of_nonneg (hχ.2.2.1 _).1,
      abs_of_pos (show 0 < profEvalE ν y.β x from Real.exp_pos _), hyβ]
    exact hpt2 x hx
  have hV : ∀ x, 0 ≤ x → |nonlinExpV ν ρ χ F T y x| ≤
      2 * (S.indicator (fun _ => M) x + (P ^ 3)⁻¹ * (1 + x) ^ 2) := by
    intro x hx
    rw [(nonlin_eq ρ χ F T y x).2, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hχ.2.2.1 _).1,
      abs_of_pos (show 0 < profEvalE ν y.β x from Real.exp_pos _), hyβ, abs_of_pos hνi0]
    refine mul_le_mul hνi (hpt2 x hx) ?_ two_pos.le
    exact mul_nonneg (hχ.2.2.1 _).1 (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
  -- continuity
  obtain ⟨c1, c2, -⟩ := h3 β₀ hβ₀ q3
  have c1' : Continuous (Dyn.profF ν β₀) := c1.continuous
  have c2' : Continuous (Dyn.profW ν β₀) := c2.continuous
  have cχ : Continuous χ := hχ.1.continuous
  have cE : Continuous (profEvalE ν β₀) := by unfold profEvalE; fun_prop
  have cg : Continuous fun x => χ (y.lam ρ * x) * (profEvalE ν y.β x * nlT ρ (y.B ρ) (Dyn.profF ν y.β x)
      (y.rawZu ν ρ F x) (y.rawZv ν ρ T x) (y.yh ν x)) := by
    have cF' : Continuous (F y.τ) := by rw [hF]; exact cF
    have cT' : Continuous (T y.τ) := by rw [hT]; exact cT
    unfold nlT ChartState.rawZu ChartState.rawZv ChartState.yh lawQB
    rw [hyβ]
    fun_prop
  have cU : Continuous (nonlinExpU ν ρ χ F T y) := by
    rw [show nonlinExpU ν ρ χ F T y = _ from funext fun x => (nonlin_eq ρ χ F T y x).1]
    exact cg.neg
  have cV : Continuous (nonlinExpV ν ρ χ F T y) := by
    rw [show nonlinExpV ν ρ χ F T y = _ from funext fun x => (nonlin_eq ρ χ F T y x).2]
    exact continuous_const.mul cg
  have hIle : ∀ x, S.indicator (fun _ => M) x ≤ M := fun x => by
    by_cases h : x ∈ S
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h]; exact hM0
  have hI0 : ∀ x, 0 ≤ S.indicator (fun _ => M) x := fun x => indicator_nonneg (fun _ _ => hM0) x
  have hP3 : 0 ≤ (P ^ 3)⁻¹ := by positivity
  have hbig : ∀ x, 0 ≤ x → S.indicator (fun _ => M) x + (P ^ 3)⁻¹ * (1 + x) ^ 2 ≤ (M + (P ^ 3)⁻¹) * (1 + x) ^ 2 := by
    intro x hx
    have h5 : 1 ≤ (1 + x) ^ 2 := one_le_pow₀ (by linarith)
    have h6 : M ≤ M * (1 + x) ^ 2 := le_mul_of_one_le_right hM0 h5
    rw [add_mul]
    linarith [hIle x]
  have lU : InL2 (nonlinExpU ν ρ χ F T y) := inL2_of_meas (M := M + (P ^ 3)⁻¹) cU.measurable 2 fun x hx =>
    (hU x hx).trans (hbig x hx)
  have lV : InL2 (nonlinExpV ν ρ χ F T y) := inL2_of_meas (M := 2 * (M + (P ^ 3)⁻¹)) cV.measurable 2 fun x hx =>
    (hV x hx).trans (by have := hbig x hx; linarith)
  refine ⟨hB0, lU, lV, ?_⟩
  -- the comparison
  have mI : Measurable (S.indicator fun _ => M) := measurable_const.indicator hSm
  have lI : InL2 (S.indicator fun _ => 2 * M) := inL2_of_meas (M := 2 * M) (measurable_const.indicator hSm) 0 fun x _ => by
    rw [pow_zero, mul_one]
    by_cases h : x ∈ S
    · rw [indicator_of_mem h, abs_of_nonneg (by linarith)]
    · rw [indicator_of_notMem h, abs_zero]; linarith
  have lQ : InL2 fun x : ℝ => 2 * (P ^ 3)⁻¹ * (1 + x) ^ 2 := by
    refine inL2_of_meas (M := 2 * (P ^ 3)⁻¹) (by fun_prop) 2 fun x hx => ?_
    rw [abs_of_nonneg (by positivity)]
  have lG : InL2 fun x => S.indicator (fun _ => 2 * M) x + 2 * (P ^ 3)⁻¹ * (1 + x) ^ 2 := lI.add lQ
  have e2 : ∀ x, S.indicator (fun _ => 2 * M) x = 2 * S.indicator (fun _ => M) x := fun x => by
    by_cases h : x ∈ S
    · rw [indicator_of_mem h, indicator_of_mem h]
    · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]
  have hG0 : ∀ x, 0 ≤ S.indicator (fun _ => 2 * M) x + 2 * (P ^ 3)⁻¹ * (1 + x) ^ 2 := fun x => by
    rw [e2]; have := hI0 x; positivity
  have k1 : x2Norm (refA ν β₀) (nonlinExpU ν ρ χ F T y) (nonlinExpV ν ρ χ F T y) ≤
      x2Norm (refA ν β₀) (fun x => S.indicator (fun _ => 2 * M) x + 2 * (P ^ 3)⁻¹ * (1 + x) ^ 2)
        (fun x => S.indicator (fun _ => 2 * M) x + 2 * (P ^ 3)⁻¹ * (1 + x) ^ 2) := by
    refine x2_mono (lU _ hapos) (lV _ hapos) (lG _ hapos) (lG _ hapos) (fun x hx => ?_) fun x hx => ?_
    · rw [abs_of_nonneg (hG0 x), e2]
      have h5 := hU x (le_of_lt hx)
      have h6 : 0 ≤ S.indicator (fun _ => M) x + (P ^ 3)⁻¹ * (1 + x) ^ 2 := (abs_nonneg _).trans h5
      linarith
    · rw [abs_of_nonneg (hG0 x), e2]
      have h5 := hV x (le_of_lt hx)
      linarith
  have k2 := x2_add (lI _ hapos) (lI _ hapos) (lQ _ hapos) (lQ _ hapos)
  have k3 : x2Norm (refA ν β₀) (S.indicator fun _ => 2 * M) (S.indicator fun _ => 2 * M) ≤ 2 * (2 * M) * r / P := by
    refine strip_norm hP0 (by linarith) (by linarith) hSm fun x hxS hx => ?_
    rw [hS] at hxS
    obtain ⟨-, -, -, -, h5, h6⟩ := q2 x hx hxS
    exact ⟨h5, h6⟩
  have k4 : x2Norm (refA ν β₀) (fun x : ℝ => 2 * (P ^ 3)⁻¹ * (1 + x) ^ 2) (fun x : ℝ => 2 * (P ^ 3)⁻¹ * (1 + x) ^ 2) ≤
      4 * (P ^ 3)⁻¹ * c₂ := by
    rw [hc₂]
    refine VIIA.x2Norm_le_of_poly_bound ha1 (by positivity) 2 (by fun_prop) (by fun_prop) fun x hx => ?_
    rw [abs_of_nonneg (by positivity)]
    linarith
  refine k1.trans (k2.trans ((add_le_add k3 k4).trans (add_le_add ?_ ?_)))
  · rw [hM, PosPoly.eval_mul, PosPoly.eval_mul, PosPoly.eval_const, ← hr]
    refine le_of_eq ?_
    field_simp
    ring
  · calc 4 * (P ^ 3)⁻¹ * c₂ = 4 * c₂ / P * (P ^ 2)⁻¹ := by field_simp
      _ ≤ 1 * (P ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (by rw [div_le_one hP0]; exact hPc) (by positivity)
      _ = _ := one_mul _

end ThermoBlowup.Datum
