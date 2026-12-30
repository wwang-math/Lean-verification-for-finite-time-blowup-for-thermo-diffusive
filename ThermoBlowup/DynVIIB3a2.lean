/-
Copyright (c) 2026. All rights reserved.

# Track EVIIB (Part 3a2): `#41 uc8:pinned` (`uc8_pinned_of`)

Proves `DynStmtR5.uc8_pinned_statement'` (#41, paper lines 27236–27410) from
`Need.frozenallv4_five PF` alone (zero additional `Need.*` hypotheses), assembling
the modular helpers from `DynVIIB3a2a`, `DynVIIB3a2b`, and `DynVIIB3a2c`.
-/
import ThermoBlowup.DynVIIB3a2a
import ThermoBlowup.DynVIIB3a2b
import ThermoBlowup.DynVIIB3a2c

open Real Set Filter Topology MeasureTheory
open ThermoBlowup.Dyn.VIIB.PinnedInternal

namespace ThermoBlowup.Dyn.VIIB

set_option maxHeartbeats 600000 in
/-- Steps 4 & 4' of `uc8:pinned`: pin-coefficient matching `|P c_j - τ|`, strip bounds
`(uc8:pin1)` and `chi`, sharp hot bounds `(uc8:hotsharp)`, and lower bound on `|v(x_c)|`. -/
private lemma pinned_step4_matching {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    {β : ℝ} (hβ : βmin ≤ β) {j : ModeIdx} {Np CD_poly Cρ_poly Cstrip_poly : PosPoly}
    {C : CutsData} {Htarget Cpin ϖj A0 τ : ℝ}
    (ha50 : 50000 ≤ refA ν β) (hP1e8 : 10 ^ 8 ≤ refP ν β)
    (hHt : 0 ≤ Htarget) (hK_ge_20 : 20 ≤ C.K) (hCpin : 0 < Cpin)
    (hlogP10 : 10 ≤ Real.log (refP ν β))
    (hxc_pos : 0 < cutPoint (-C.K) (refP ν β))
    (hxc_le_xZ : cutPoint (-C.K) (refP ν β) ≤ cutPoint C.K (refP ν β))
    (hxK_1 : 1 ≤ cutPoint C.K (refP ν β))
    (hPc : 4 * (|innerC0| + 1) ≤ refP ν β)
    (hϖj_ge1 : 1 ≤ ϖj) (hA0_nn : 0 ≤ A0)
    (hcj_pos : 0 < |(PF.five β hβ).pinCoeff j|)
    (hv_c : Continuous ((PF.five β hβ).phiV j)) (hw'c : ContinuousOn (profW' ν β) (Ici 0))
    (hden_lo : 1 / 2 ≤ R10.pinNormDenom wPin (refP ν β) (profW' ν β))
    (hpin_bd : ∀ (_u v : ℝ → ℝ) (S : ℝ),
      (∀ x ≥ 0, |etaCoord (refP ν β) x| ≤ 1 → |v x| ≤ S) →
      |pinRaw wPin (refP ν β) v / R10.pinNormDenom wPin (refP ν β) (profW' ν β)| ≤ Cpin / refP ν β * S)
    (hH5 : ∀ x ≥ 0, |etaCoord (refP ν β) x| ≤ C.K * Real.log (refP ν β) →
      |refFaU ν β x / refP ν β - (-deriv innerTheta (etaCoord (refP ν β) x))| +
        |refFaV ν β x / refP ν β - deriv innerTheta (etaCoord (refP ν β) x)| ≤ Np.eval (refA ν β) / refP ν β)
    (hCstrip_eval : 4 * Cρ_poly.eval (refA ν β) +
      (4 * Cpin * Cρ_poly.eval (refA ν β) + 2 * Cpin * Np.eval (refA ν β)) + Np.eval (refA ν β) ≤
      Cstrip_poly.eval (refA ν β))
    (hCρ_Cpin_small : (Cρ_poly.eval (refA ν β) * (Cpin + 1) + Np.eval (refA ν β) * Cpin) * ϖj / refP ν β ≤ 1 / 100)
    (hCρ_small : Cρ_poly.eval (refA ν β) * ϖj / refP ν β ≤ 1 / 100)
    (hA0_strip : ∀ x ∈ Icc (cutPoint (-C.K) (refP ν β)) (cutPoint C.K (refP ν β)),
      |(PF.five β hβ).phiU j x| + |(PF.five β hβ).phiV j x| ≤ A0)
    (hK_u : ∀ x ≥ cutPoint C.K (refP ν β), |(PF.five β hβ).phiU j x| ≤ refP ν β ^ (-(Htarget + 5)) * A0 * (1 + x))
    (hK_D : ∀ x ≥ cutPoint C.K (refP ν β),
      |(PF.five β hβ).phiU j x + (PF.five β hβ).phiV j x| ≤
        (4 * |(PF.five β hβ).phiU j (cutPoint C.K (refP ν β)) + (PF.five β hβ).phiV j (cutPoint C.K (refP ν β))| +
          refP ν β ^ (-(Htarget + 3)) * A0) * (1 + x))
    (hDxZ : |(PF.five β hβ).phiU j (cutPoint C.K (refP ν β)) + (PF.five β hβ).phiV j (cutPoint C.K (refP ν β))| ≤
      CD_poly.eval (refA ν β) * ϖj * A0 / refP ν β)
    (hA0_3τ : A0 ≤ 3 * |τ|)
    (hrep : ∀ x ∈ Icc (cutPoint (-C.K) (refP ν β)) (cutPoint C.K (refP ν β)),
      |(PF.five β hβ).phiU j x - τ * (-deriv innerTheta (etaCoord (refP ν β) x))| ≤
        Cρ_poly.eval (refA ν β) * ϖj * A0 / refP ν β ∧
      |(PF.five β hβ).phiV j x - τ * deriv innerTheta (etaCoord (refP ν β) x)| ≤
        Cρ_poly.eval (refA ν β) * ϖj * A0 / refP ν β) :
    let a := refA ν β
    let P := refP ν β
    let S := PF.five β hβ
    let u := S.phiU j
    let v := S.phiV j
    let cj := S.pinCoeff j
    let xc := cutPoint (-C.K) P
    let xZ := cutPoint C.K P
    ((1 / 2) * P * |cj| ≤ |τ|) ∧
    (|τ| ≤ (4 / 3) * P * |cj|) ∧
    (A0 ≤ 4 * P * |cj|) ∧
    (∀ x ≥ 0, |etaCoord P x| ≤ C.K * Real.log P → max |u x| |v x| ≤ 3 * P * |cj|) ∧
    (∀ x ∈ Icc xc xZ,
      |u x - cj * refFaU ν β x| ≤ Cstrip_poly.eval a * ϖj * |cj| ∧
      |v x - cj * refFaV ν β x| ≤ Cstrip_poly.eval a * ϖj * |cj|) ∧
    (∀ x ≥ xZ, |v x| ≤ (16 * CD_poly.eval a + 2) * ϖj * |cj| * (1 + x)) ∧
    (∀ x ≥ xZ, |v x| ≤ 12 * A0 * (1 + x)) ∧
    ((3 / 8) * |τ| ≤ |v xc|) := by
  set a : ℝ := refA ν β
  set P : ℝ := refP ν β
  set S := PF.five β hβ
  set u : ℝ → ℝ := S.phiU j
  set v : ℝ → ℝ := S.phiV j
  set cj : ℝ := S.pinCoeff j
  set xc := cutPoint (-C.K) P
  set xZ := cutPoint C.K P
  have ha0 : 0 < a := by linarith only [ha50]
  have hP0 : 0 < P := by linarith only [hP1e8]
  have hP1 : 1 ≤ P := by linarith only [hP1e8]
  have hNp_pos : 0 < Np.eval a := Np.eval_pos ha0.le
  have hCD_pos : 0 < CD_poly.eval a := CD_poly.eval_pos ha0.le
  have hCρ_pos : 0 < Cρ_poly.eval a := Cρ_poly.eval_pos ha0.le
  have hPcj_τ_raw : |P * cj - τ| ≤ Cpin * (Cρ_poly.eval a * ϖj * A0 + |τ| * Np.eval a) / P := by
    have hpos1 : ∀ x, |innerC0 + P * (x - 1)| ≤ 1 → 0 < x := fun x hx => by
      have h1 := (abs_le.mp hx).1
      have h2 : -(|innerC0| + 1) ≤ P * (x - 1) := by linarith only [h1, le_abs_self innerC0]
      nlinarith only [h2, hPc, abs_nonneg innerC0, hP0]
    have hi_v : IntegrableOn (fun x => wPin (innerC0 + P * (x - 1)) * v x) (Ioi 0) :=
      (pin_prod_integrable hP0 PF.hwPin.1.continuous PF.hwPin.2.1 fun x _ => hv_c.continuousAt).integrableOn
    have hi_Fa : IntegrableOn (fun x => wPin (innerC0 + P * (x - 1)) * refFaV ν β x) (Ioi 0) :=
      (pin_prod_integrable hP0 PF.hwPin.1.continuous PF.hwPin.2.1 fun x hx => by
        unfold refFaV; exact ((continuousAt_id.mul (hw'c.continuousAt (Ici_mem_nhds (hpos1 x hx)))).neg).sub continuousAt_const).integrableOn
    have hlin : pinRaw wPin P (fun x => v x - (τ / P) * refFaV ν β x) =
        pinRaw wPin P v - (τ / P) * R10.pinNormDenom wPin P (profW' ν β) := by
      unfold R10.pinNormDenom pinRaw
      have heq : (fun x => wPin (innerC0 + P * (x - 1)) * (v x - τ / P * refFaV ν β x)) =
          fun x => wPin (innerC0 + P * (x - 1)) * v x - (τ / P) * (wPin (innerC0 + P * (x - 1)) * refFaV ν β x) := by
        funext x; ring
      rw [heq, integral_sub hi_v (hi_Fa.const_mul _), integral_const_mul]
      change _ = _ - _ * (_ * ∫ x in Ioi 0, wPin (innerC0 + P * (x - 1)) * refFaV ν β x); ring
    have hden_pos : 0 < R10.pinNormDenom wPin P (profW' ν β) := by linarith only [hden_lo]
    have hsub_eq : cj - τ / P = pinRaw wPin P (fun x => v x - (τ / P) * refFaV ν β x) / R10.pinNormDenom wPin P (profW' ν β) := by
      rw [hlin, sub_div, mul_div_cancel_right₀ _ hden_pos.ne']
      have := pinCoeff_eq_pinFnAt S j; unfold pinFnAt at this; exact congrArg (· - τ / P) this
    have hS_bd := hpin_bd (fun _ => 0) (fun x => v x - (τ / P) * refFaV ν β x)
      (Cρ_poly.eval a * ϖj * A0 / P + |τ| * Np.eval a / P) fun x hx hη1 => by
      have hηZ : |etaCoord P x| ≤ C.K * Real.log P := hη1.trans (by nlinarith only [hK_ge_20, hlogP10])
      have hxIcc : x ∈ Icc xc xZ := by
        rw [abs_le] at hηZ; unfold xc xZ cutPoint; unfold etaCoord at hηZ
        constructor
        · have := (div_le_iff₀ hP0).mpr (show -C.K * Real.log P - innerC0 ≤ (x - 1) * P by linarith only [hηZ.1])
          linarith only [this]
        · have := (le_div_iff₀ hP0).mpr (show (x - 1) * P ≤ C.K * Real.log P - innerC0 by linarith only [hηZ.2])
          linarith only [this]
      have h1 := (hrep x hxIcc).2
      have h5 := le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hH5 x hx hηZ)
      have hdiff : v x - τ / P * refFaV ν β x =
          (v x - τ * deriv innerTheta (etaCoord P x)) - τ * (refFaV ν β x / P - deriv innerTheta (etaCoord P x)) := by
        field_simp [hP0.ne']; ring
      rw [hdiff]
      have h2 : |τ * (refFaV ν β x / P - deriv innerTheta (etaCoord P x))| ≤ |τ| * Np.eval a / P := by
        rw [abs_mul]; calc |τ| * |refFaV ν β x / P - deriv innerTheta (etaCoord P x)|
            ≤ |τ| * (Np.eval a / P) := mul_le_mul_of_nonneg_left h5 (abs_nonneg τ)
          _ = |τ| * Np.eval a / P := by ring
      exact (abs_sub _ _).trans (by linarith only [h1, h2])
    rw [← hsub_eq] at hS_bd
    have hmul := mul_le_mul_of_nonneg_left hS_bd hP0.le
    have hmul' : |P * cj - τ| ≤ P * (Cpin / P * (Cρ_poly.eval a * ϖj * A0 / P + |τ| * Np.eval a / P)) := by
      rw [show P * cj - τ = P * (cj - τ / P) by field_simp [hP0.ne'], abs_mul, abs_of_pos hP0]
      exact hmul
    have erhs : P * (Cpin / P * (Cρ_poly.eval a * ϖj * A0 / P + |τ| * Np.eval a / P)) =
        Cpin * (Cρ_poly.eval a * ϖj * A0 + |τ| * Np.eval a) / P := by field_simp [hP0.ne']
    linarith only [hmul', erhs]
  have hPcj_τ_qtr : |P * cj - τ| ≤ (1 / 4) * |τ| := by
    have h1 : Cpin * (Cρ_poly.eval a * ϖj * A0 + |τ| * Np.eval a) / P ≤
        3 * ((Cρ_poly.eval a * (Cpin + 1) + Np.eval a * Cpin) * ϖj / P) * |τ| := by
      have h1a : Cpin * (Cρ_poly.eval a * ϖj * A0 + |τ| * Np.eval a) ≤
          3 * ((Cρ_poly.eval a * (Cpin + 1) + Np.eval a * Cpin) * ϖj) * |τ| := by
        have hA := mul_le_mul_of_nonneg_left hA0_3τ (show 0 ≤ Cpin * (Cρ_poly.eval a * ϖj) by positivity)
        have hNp_le := le_mul_of_one_le_right (show 0 ≤ Cpin * Np.eval a * |τ| by positivity) hϖj_ge1
        have hnn1 : 0 ≤ Cρ_poly.eval a * ϖj * |τ| := by positivity
        have hnn2 : 0 ≤ Np.eval a * Cpin * ϖj * |τ| := by positivity
        have el : Cpin * (Cρ_poly.eval a * ϖj * A0 + |τ| * Np.eval a) =
            Cpin * (Cρ_poly.eval a * ϖj) * A0 + Cpin * Np.eval a * |τ| := by ring
        have er : 3 * ((Cρ_poly.eval a * (Cpin + 1) + Np.eval a * Cpin) * ϖj) * |τ| =
            Cpin * (Cρ_poly.eval a * ϖj) * (3 * |τ|) + 3 * (Cρ_poly.eval a * ϖj * |τ|) +
              3 * (Np.eval a * Cpin * ϖj * |τ|) := by ring
        have e3 : Cpin * Np.eval a * |τ| * ϖj = Np.eval a * Cpin * ϖj * |τ| := by ring
        linarith only [hA, hNp_le, hnn1, hnn2, el, er, e3]
      have h1b := div_le_div_of_nonneg_right h1a hP0.le
      have er2 : 3 * ((Cρ_poly.eval a * (Cpin + 1) + Np.eval a * Cpin) * ϖj) * |τ| / P =
          3 * ((Cρ_poly.eval a * (Cpin + 1) + Np.eval a * Cpin) * ϖj / P) * |τ| := by ring
      linarith only [h1b, er2]
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCρ_Cpin_small (by norm_num : (0 : ℝ) ≤ 3)) (abs_nonneg τ)
    linarith only [hPcj_τ_raw, h1, h2, abs_nonneg τ]
  have hτ_lo : (1 / 2) * P * |cj| ≤ |τ| := by
    have h1 : |P * cj| - |τ| ≤ |P * cj - τ| := abs_sub_abs_le_abs_sub (P * cj) τ
    rw [abs_mul, abs_of_pos hP0] at h1; linarith only [h1, hPcj_τ_qtr, abs_nonneg τ]
  have hτ_hi : |τ| ≤ (4 / 3) * P * |cj| := by
    have h1 : |τ| - |P * cj| ≤ |P * cj - τ| := by rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub τ (P * cj)
    rw [abs_mul, abs_of_pos hP0] at h1; linarith only [h1, hPcj_τ_qtr]
  have hA0_4P : A0 ≤ 4 * P * |cj| := by linarith only [hA0_3τ, hτ_hi]
  have hPcj_τ_bd : |P * cj - τ| ≤ (4 * Cpin * Cρ_poly.eval a + 2 * Cpin * Np.eval a) * ϖj * |cj| := by
    have h1 : Cpin * (Cρ_poly.eval a * ϖj * A0 + |τ| * Np.eval a) / P ≤
        Cpin * (Cρ_poly.eval a * ϖj * (4 * P * |cj|) + (2 * P * |cj|) * Np.eval a) / P := by
      apply div_le_div_of_nonneg_right _ hP0.le
      apply mul_le_mul_of_nonneg_left _ hCpin.le
      have ha' := mul_le_mul_of_nonneg_left hA0_4P (show 0 ≤ Cρ_poly.eval a * ϖj by positivity)
      have hb' := mul_le_mul_of_nonneg_right (show |τ| ≤ 2 * P * |cj| by nlinarith only [hτ_hi, hP0, hcj_pos]) hNp_pos.le
      linarith only [ha', hb']
    have heq : Cpin * (Cρ_poly.eval a * ϖj * (4 * P * |cj|) + (2 * P * |cj|) * Np.eval a) / P =
        4 * Cpin * Cρ_poly.eval a * ϖj * |cj| + 2 * Cpin * Np.eval a * |cj| := by
      rw [show Cpin * (Cρ_poly.eval a * ϖj * (4 * P * |cj|) + (2 * P * |cj|) * Np.eval a) =
            (4 * Cpin * Cρ_poly.eval a * ϖj * |cj| + 2 * Cpin * Np.eval a * |cj|) * P by ring,
        mul_div_cancel_right₀ _ hP0.ne']
    have h2 : 2 * Cpin * Np.eval a * |cj| ≤ 2 * Cpin * Np.eval a * ϖj * |cj| := by
      have h2a := le_mul_of_one_le_right (show 0 ≤ 2 * Cpin * Np.eval a * |cj| by positivity) hϖj_ge1
      have e2 : 2 * Cpin * Np.eval a * |cj| * ϖj = 2 * Cpin * Np.eval a * ϖj * |cj| := by ring
      linarith only [h2a, e2]
    have e3 : 4 * Cpin * Cρ_poly.eval a * ϖj * |cj| + 2 * Cpin * Np.eval a * ϖj * |cj| =
        (4 * Cpin * Cρ_poly.eval a + 2 * Cpin * Np.eval a) * ϖj * |cj| := by ring
    linarith only [hPcj_τ_raw, h1, heq, h2, e3]
  -- Strip max bound `(uc8:pin1)` and `chiU, chiV` strip bound
  obtain ⟨hdh, hh_pos_le, hh0_ge, hh_anti, _, _, _, _⟩ := innerTheta_h_bounds
  have hpin1_strip : ∀ x ≥ 0, |etaCoord P x| ≤ C.K * Real.log P → max |u x| |v x| ≤ 3 * P * |cj| := by
    intro x _ hηZ
    have hxIcc : x ∈ Icc xc xZ := by
      rw [abs_le] at hηZ; unfold xc xZ cutPoint; unfold etaCoord at hηZ
      constructor
      · have := (div_le_iff₀ hP0).mpr (show -C.K * Real.log P - innerC0 ≤ (x - 1) * P by linarith only [hηZ.1])
        linarith only [this]
      · have := (le_div_iff₀ hP0).mpr (show (x - 1) * P ≤ C.K * Real.log P - innerC0 by linarith only [hηZ.2])
        linarith only [this]
    obtain ⟨hu_r, hv_r⟩ := hrep x hxIcc
    have hh1 := hh_pos_le (etaCoord P x)
    have hsmall : Cρ_poly.eval a * ϖj * A0 / P ≤ (1 / 100) * A0 := by
      have e : Cρ_poly.eval a * ϖj * A0 / P = (Cρ_poly.eval a * ϖj / P) * A0 := by ring
      rw [e]; exact mul_le_mul_of_nonneg_right hCρ_small hA0_nn
    have hu_b : |u x| ≤ 3 * P * |cj| := by
      have htri := abs_add_le (u x - τ * (-deriv innerTheta (etaCoord P x))) (τ * (-deriv innerTheta (etaCoord P x)))
      rw [sub_add_cancel] at htri
      have hterm : |τ * (-deriv innerTheta (etaCoord P x))| ≤ |τ| := by
        rw [abs_mul, hdh, abs_of_pos hh1.1]; exact mul_le_of_le_one_right (abs_nonneg τ) hh1.2
      nlinarith only [htri, hu_r, hsmall, hterm, hτ_hi, hA0_4P, hP0, hcj_pos]
    have hv_b : |v x| ≤ 3 * P * |cj| := by
      have htri := abs_add_le (v x - τ * deriv innerTheta (etaCoord P x)) (τ * deriv innerTheta (etaCoord P x))
      rw [sub_add_cancel] at htri
      have hd_eq : deriv innerTheta (etaCoord P x) = -√(innerF (innerTheta (etaCoord P x))) := by linarith only [hdh (etaCoord P x)]
      have hterm : |τ * deriv innerTheta (etaCoord P x)| ≤ |τ| := by
        rw [hd_eq, abs_mul, abs_neg, abs_of_pos hh1.1]; exact mul_le_of_le_one_right (abs_nonneg τ) hh1.2
      nlinarith only [htri, hv_r, hsmall, hterm, hτ_hi, hA0_4P, hP0, hcj_pos]
    exact max_le hu_b hv_b
  have hchi_strip : ∀ x ∈ Icc xc xZ,
      |u x - cj * refFaU ν β x| ≤ Cstrip_poly.eval a * ϖj * |cj| ∧
      |v x - cj * refFaV ν β x| ≤ Cstrip_poly.eval a * ϖj * |cj| := by
    intro x hx
    have hx0 : 0 ≤ x := le_trans hxc_pos.le hx.1
    have hηZ : |etaCoord P x| ≤ C.K * Real.log P := by
      unfold xc xZ cutPoint at hx; unfold etaCoord; rw [abs_le]
      constructor
      · have := (div_le_iff₀ hP0).mp (show (-C.K * Real.log P - innerC0) / P ≤ x - 1 by linarith only [hx.1])
        linarith only [this]
      · have := (le_div_iff₀ hP0).mp (show x - 1 ≤ (C.K * Real.log P - innerC0) / P by linarith only [hx.2])
        linarith only [this]
    obtain ⟨hu_r, hv_r⟩ := hrep x hx
    have h5 := hH5 x hx0 hηZ
    have h5u : |refFaU ν β x - P * (-deriv innerTheta (etaCoord P x))| ≤ Np.eval a := by
      have h1 := le_trans (le_add_of_nonneg_right (abs_nonneg _)) h5
      have hm := mul_le_mul_of_nonneg_left h1 hP0.le
      rw [show refFaU ν β x - P * (-deriv innerTheta (etaCoord P x)) =
            P * (refFaU ν β x / P - (-deriv innerTheta (etaCoord P x))) by field_simp [hP0.ne'],
        abs_mul, abs_of_pos hP0]
      have er : P * (Np.eval a / P) = Np.eval a := mul_div_cancel₀ _ hP0.ne'
      linarith only [hm, er]
    have h5v : |refFaV ν β x - P * deriv innerTheta (etaCoord P x)| ≤ Np.eval a := by
      have h1 := le_trans (le_add_of_nonneg_left (abs_nonneg _)) h5
      have hm := mul_le_mul_of_nonneg_left h1 hP0.le
      rw [show refFaV ν β x - P * deriv innerTheta (etaCoord P x) =
            P * (refFaV ν β x / P - deriv innerTheta (etaCoord P x)) by field_simp [hP0.ne'],
        abs_mul, abs_of_pos hP0]
      have er : P * (Np.eval a / P) = Np.eval a := mul_div_cancel₀ _ hP0.ne'
      linarith only [hm, er]
    have hh1 := hh_pos_le (etaCoord P x)
    have hρA0 : Cρ_poly.eval a * ϖj * A0 / P ≤ 4 * Cρ_poly.eval a * ϖj * |cj| := by
      have h1 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hA0_4P (show 0 ≤ Cρ_poly.eval a * ϖj by positivity)) hP0.le
      have e : Cρ_poly.eval a * ϖj * (4 * P * |cj|) / P = 4 * Cρ_poly.eval a * ϖj * |cj| := by
        rw [show Cρ_poly.eval a * ϖj * (4 * P * |cj|) = (4 * Cρ_poly.eval a * ϖj * |cj|) * P by ring,
          mul_div_cancel_right₀ _ hP0.ne']
      linarith only [h1, e]
    have hcoef_mul := mul_le_mul_of_nonneg_right hCstrip_eval (show 0 ≤ ϖj * |cj| by positivity)
    have hNp_w : Np.eval a * |cj| ≤ Np.eval a * ϖj * |cj| := by
      have h1 := le_mul_of_one_le_right (show 0 ≤ Np.eval a * |cj| by positivity) hϖj_ge1
      have e : Np.eval a * |cj| * ϖj = Np.eval a * ϖj * |cj| := by ring
      linarith only [h1, e]
    have hsum_strip : 4 * Cρ_poly.eval a * ϖj * |cj| +
        (4 * Cpin * Cρ_poly.eval a + 2 * Cpin * Np.eval a) * ϖj * |cj| + Np.eval a * ϖj * |cj| ≤
        Cstrip_poly.eval a * ϖj * |cj| := by
      have e1 : 4 * Cρ_poly.eval a * ϖj * |cj| +
          (4 * Cpin * Cρ_poly.eval a + 2 * Cpin * Np.eval a) * ϖj * |cj| + Np.eval a * ϖj * |cj| =
          ((4 * Cpin + 4) * Cρ_poly.eval a + (2 * Cpin + 1) * Np.eval a) * (ϖj * |cj|) := by ring
      have e2 : Cstrip_poly.eval a * (ϖj * |cj|) = Cstrip_poly.eval a * ϖj * |cj| := by ring
      linarith only [hcoef_mul, e1, e2]
    refine ⟨?_, ?_⟩
    · have heq : u x - cj * refFaU ν β x =
          (u x - τ * (-deriv innerTheta (etaCoord P x))) + (τ - P * cj) * (-deriv innerTheta (etaCoord P x)) -
          cj * (refFaU ν β x - P * (-deriv innerTheta (etaCoord P x))) := by ring
      rw [heq]
      have ht2 : |(τ - P * cj) * (-deriv innerTheta (etaCoord P x))| ≤ |P * cj - τ| := by
        rw [abs_mul, abs_sub_comm, hdh, abs_of_pos hh1.1]; exact mul_le_of_le_one_right (abs_nonneg _) hh1.2
      have ht3 : |cj * (refFaU ν β x - P * (-deriv innerTheta (etaCoord P x)))| ≤ Np.eval a * |cj| := by
        rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right h5u (abs_nonneg cj)
      exact ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
        (by linarith only [hu_r, hρA0, ht2, hPcj_τ_bd, ht3, hNp_w, hsum_strip])
    · have heq : v x - cj * refFaV ν β x =
          (v x - τ * deriv innerTheta (etaCoord P x)) + (τ - P * cj) * deriv innerTheta (etaCoord P x) -
          cj * (refFaV ν β x - P * deriv innerTheta (etaCoord P x)) := by ring
      rw [heq]
      have ht2 : |(τ - P * cj) * deriv innerTheta (etaCoord P x)| ≤ |P * cj - τ| := by
        have hd_eq : deriv innerTheta (etaCoord P x) = -√(innerF (innerTheta (etaCoord P x))) := by linarith only [hdh (etaCoord P x)]
        rw [abs_mul, abs_sub_comm, hd_eq, abs_neg, abs_of_pos hh1.1]; exact mul_le_of_le_one_right (abs_nonneg _) hh1.2
      have ht3 : |cj * (refFaV ν β x - P * deriv innerTheta (etaCoord P x))| ≤ Np.eval a * |cj| := by
        rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right h5v (abs_nonneg cj)
      exact ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
        (by linarith only [hv_r, hρA0, ht2, hPcj_τ_bd, ht3, hNp_w, hsum_strip])
  -- Step 4': sharp hot bounds `(uc8:hotsharp)` on `x ≥ xZ`
  have hhot_v_sharp : ∀ x ≥ xZ, |v x| ≤ (16 * CD_poly.eval a + 2) * ϖj * |cj| * (1 + x) := by
    intro x hx
    have hx1 : 1 ≤ x := hxK_1.trans hx
    have hD := hK_D x hx
    have hu := hK_u x hx
    have hv_eq : v x = (u x + v x) - u x := by ring
    rw [hv_eq]
    have h1 : 4 * |u xZ + v xZ| ≤ 16 * CD_poly.eval a * ϖj * |cj| := by
      have h1a := mul_le_mul_of_nonneg_left hDxZ (by norm_num : (0 : ℝ) ≤ 4)
      have h1b := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hA0_4P (show 0 ≤ 4 * CD_poly.eval a * ϖj by positivity)) hP0.le
      have e1 : 4 * (CD_poly.eval a * ϖj * A0 / P) = 4 * CD_poly.eval a * ϖj * A0 / P := by ring
      have e2 : 4 * CD_poly.eval a * ϖj * (4 * P * |cj|) / P = 16 * CD_poly.eval a * ϖj * |cj| := by
        rw [show 4 * CD_poly.eval a * ϖj * (4 * P * |cj|) = (16 * CD_poly.eval a * ϖj * |cj|) * P by ring,
          mul_div_cancel_right₀ _ hP0.ne']
      linarith only [h1a, h1b, e1, e2]
    have h2 : P ^ (-(Htarget + 3)) * A0 ≤ ϖj * |cj| := by
      have h2a : P ^ (-(Htarget + 3)) * (4 * P) ≤ 1 := by
        rw [show P ^ (-(Htarget + 3)) * (4 * P) = 4 * (P ^ (-(Htarget + 3)) * P ^ (1 : ℝ)) by rw [Real.rpow_one]; ring,
          ← Real.rpow_add hP0]
        have hle : P ^ (-(Htarget + 3) + 1) ≤ P ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hHt])
        have h4 : 4 * P ^ (-2 : ℝ) ≤ 1 := by
          rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hP0.le, Real.rpow_natCast,
            show 4 * (P ^ 2)⁻¹ = 4 / P ^ 2 by ring, div_le_one (pow_pos hP0 2)]
          nlinarith only [hP1e8]
        linarith only [mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 4), h4]
      have h2b := mul_le_mul_of_nonneg_left hA0_4P (Real.rpow_nonneg hP0.le (-(Htarget + 3)))
      have h2c := mul_le_mul_of_nonneg_right h2a hcj_pos.le
      have h2d := le_mul_of_one_le_left hcj_pos.le hϖj_ge1
      have e2 : P ^ (-(Htarget + 3)) * (4 * P * |cj|) = P ^ (-(Htarget + 3)) * (4 * P) * |cj| := by ring
      have e3 : 1 * |cj| = |cj| := one_mul _
      linarith only [h2b, h2c, h2d, e2, e3]
    have h3 : P ^ (-(Htarget + 5)) * A0 ≤ ϖj * |cj| :=
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hHt])) hA0_nn).trans h2
    have hsum : (4 * |u xZ + v xZ| + P ^ (-(Htarget + 3)) * A0) + P ^ (-(Htarget + 5)) * A0 ≤
        (16 * CD_poly.eval a + 2) * ϖj * |cj| := by linarith only [h1, h2, h3]
    exact (abs_sub _ _).trans (by
      have := mul_le_mul_of_nonneg_right hsum (by linarith only [hx1] : 0 ≤ 1 + x)
      linarith only [hD, hu, this])
  have hhot_v_12 : ∀ x ≥ xZ, |v x| ≤ 12 * A0 * (1 + x) := fun x hx => by
    have hx1 : 1 ≤ x := hxK_1.trans hx
    have hD := hK_D x hx; have hu := hK_u x hx
    have hDxZ_A0 : |u xZ + v xZ| ≤ A0 := (abs_add_le _ _).trans (hA0_strip xZ ⟨hxc_le_xZ, le_rfl⟩)
    have hP3 : P ^ (-(Htarget + 3)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith only [hHt])
    have hP5 : P ^ (-(Htarget + 5)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith only [hHt])
    have hv_eq : v x = (u x + v x) - u x := by ring
    rw [hv_eq]
    have h1 := mul_le_of_le_one_left hA0_nn hP3
    have h2 := mul_le_of_le_one_left hA0_nn hP5
    have h3 : (4 * |u xZ + v xZ| + P ^ (-(Htarget + 3)) * A0) + P ^ (-(Htarget + 5)) * A0 ≤ 12 * A0 := by
      linarith only [hDxZ_A0, h1, h2, hA0_nn]
    exact (abs_sub _ _).trans (by
      have := mul_le_mul_of_nonneg_right h3 (by linarith only [hx1] : 0 ≤ 1 + x)
      linarith only [hD, hu, this])
  -- Step 5a: `x2Norm` bounds
  have hv_xc_lo : (3 / 8) * |τ| ≤ |v xc| := by
    have h1 := (hrep xc ⟨le_rfl, hxc_le_xZ⟩).2
    have hη_eq : etaCoord P xc = -(C.K * Real.log P) := by unfold xc etaCoord cutPoint; field_simp [hP0.ne']; ring
    rw [hη_eq] at h1
    have hh_ge : 1 / 2 ≤ √(innerF (innerTheta (-(C.K * Real.log P)))) :=
      hh0_ge.trans (hh_anti _ (by nlinarith only [hK_ge_20, hlogP10]))
    have hd_eq : deriv innerTheta (-(C.K * Real.log P)) = -√(innerF (innerTheta (-(C.K * Real.log P)))) := by
      linarith only [hdh (-(C.K * Real.log P))]
    have h2 : (1 / 2) * |τ| ≤ |τ * deriv innerTheta (-(C.K * Real.log P))| := by
      rw [hd_eq, abs_mul, abs_neg, abs_of_pos (hh_pos_le _).1]
      have := mul_le_mul_of_nonneg_left hh_ge (abs_nonneg τ); linarith only [this]
    have h3 : Cρ_poly.eval a * ϖj * A0 / P ≤ (1 / 8) * |τ| := by
      have h3a : Cρ_poly.eval a * ϖj * A0 / P = (Cρ_poly.eval a * ϖj / P) * A0 := by ring
      rw [h3a]
      have h3b := mul_le_mul hCρ_small hA0_3τ hA0_nn (by norm_num)
      linarith only [h3b, abs_nonneg τ]
    have htri := abs_sub_abs_le_abs_sub (τ * deriv innerTheta (-(C.K * Real.log P))) (v xc)
    rw [abs_sub_comm] at htri; linarith only [htri, h1, h2, h3]
  exact ⟨hτ_lo, hτ_hi, hA0_4P, hpin1_strip, hchi_strip, hhot_v_sharp, hhot_v_12, hv_xc_lo⟩

set_option maxHeartbeats 600000 in
/-- Step 6 of `uc8:pinned`: augmented eigenvector norm bounds and biorthogonal row bound `(uc8:rj)`. -/
private lemma pinned_step6_rj {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    {β : ℝ} (hβ : βmin ≤ β) {j : ModeIdx} {Np Nfive Nlo_poly NY0_poly NFa_poly NPhi_poly : PosPoly}
    {C : CutsData} {ϖj : ℝ}
    (ha50 : 50000 ≤ refA ν β) (hP1e8 : 10 ^ 8 ≤ refP ν β)
    (h3a_1 : 3 * refA ν β / refP ν β ≤ 1)
    (hlam_lo : (9 / 10) * refA ν β ≤ (PF.five β hβ).eig j)
    (hlam_hi : (PF.five β hβ).eig j ≤ (22 / 10) * refA ν β)
    (hϖj_ge1 : 1 ≤ ϖj) (hcj_pos : 0 < |(PF.five β hβ).pinCoeff j|)
    (hRiesz_j : ‖rieszP (PF.coupled β hβ).res ((PF.five β hβ).eig j : ℂ) ((PF.five β hβ).rad j)‖ ≤ Nfive.eval (refA ν β))
    (hf'c : ContinuousOn (profF' ν β) (Ici 0)) (hw'c : ContinuousOn (profW' ν β) (Ici 0))
    (hH9_Fa : ∀ x ≥ 0, |refFaU ν β x| + |refFaV ν β x| ≤ Np.eval (refA ν β) * refP ν β * (1 + x))
    (hNPhi_eq : NY0_poly.eval (refA ν β) + 3 * NFa_poly.eval (refA ν β) + 4 ≤ NPhi_poly.eval (refA ν β))
    (hx2_lo : (Nlo_poly.eval (refA ν β))⁻¹ * √(refP ν β) * |(PF.five β hβ).pinCoeff j| ≤
      x2Norm (refA ν β) ((PF.five β hβ).phiU j) ((PF.five β hβ).phiV j))
    (hY0_chi : y0FnNorm (refA ν β) (refP ν β) C.M (profEvalE ν β)
      (fun x => (PF.five β hβ).phiU j x - (PF.five β hβ).pinCoeff j * refFaU ν β x)
      (fun x => (PF.five β hβ).phiV j x - (PF.five β hβ).pinCoeff j * refFaV ν β x) ≤
      NY0_poly.eval (refA ν β) * ϖj * |(PF.five β hβ).pinCoeff j|)
    (hY0_Fa : y0FnNorm (refA ν β) (refP ν β) C.M (profEvalE ν β) (refFaU ν β) (refFaV ν β) ≤
      NFa_poly.eval (refA ν β) * refP ν β) :
    let a := refA ν β
    let P := refP ν β
    let S := PF.five β hβ
    let cj := S.pinCoeff j
    let nPhi := S.augYNormWithDeriv C.M (S.PhiAug j) (((S.eig j * S.kMode j : ℝ) : ℂ))
    (|cj| / 2 ≤ nPhi) ∧
    (nPhi ≤ NPhi_poly.eval a * ϖj * a * |cj|) ∧
    (nPhi * ‖S.psi j‖ ≤ (2 * NPhi_poly.eval a * Nfive.eval a * Nlo_poly.eval a) * ϖj * a / √P) := by
  set a : ℝ := refA ν β
  set P : ℝ := refP ν β
  set D := PF.coupled β hβ
  set S := PF.five β hβ
  set E : ℝ → ℝ := profEvalE ν β
  set u : ℝ → ℝ := S.phiU j
  set v : ℝ → ℝ := S.phiV j
  set lam : ℝ := S.eig j
  set cj : ℝ := S.pinCoeff j
  have ha0 : 0 < a := by linarith only [ha50]
  have ha1 : 1 ≤ a := by linarith only [ha50]
  have hP0 : 0 < P := by linarith only [hP1e8]
  set nPhi := S.augYNormWithDeriv C.M (S.PhiAug j) (((S.eig j * S.kMode j : ℝ) : ℂ))
  have hlam_pos : 0 < lam := by linarith only [hlam_lo, ha50]
  have hlam_le_P : |lam| ≤ P := by
    rw [abs_of_pos hlam_pos]
    have : (22 / 10) * a ≤ 3 * a := by linarith only [ha0]
    have : 3 * a ≤ P := (div_le_one hP0).mp h3a_1
    linarith only [hlam_hi, ‹(22 / 10) * a ≤ 3 * a›, ‹3 * a ≤ P›]
  have hnPhi_lo : |cj| / 2 ≤ nPhi := by
    have hk_lo := augmented_k_lower (lam := lam) (P := P) (c := cj) hP0 hlam_le_P (by linarith only [hlam_pos, hP0])
    have hnorm_k : ‖(S.kMode j : ℂ)‖ = |P * cj / (lam + P)| := by
      rw [Complex.norm_real, Real.norm_eq_abs]; rfl
    unfold nPhi FiveModeData.augYNormWithDeriv R10.y0C2Norm FiveModeData.PhiAug
    have h1 := R10.y0Norm_nonneg D.ha D.prof P C.M ((S.phi j : H2Space a) - (S.kMode j : ℂ) • refColAt ν β a)
    have h2 := norm_nonneg (((S.eig j * S.kMode j : ℝ) : ℂ))
    linarith only [hk_lo, hnorm_k, h1, h2]
  have hnPhi_up : nPhi ≤ NPhi_poly.eval a * ϖj * a * |cj| := by
    have hfd_phi := R10.pairFormDomain.of_ouDomain (S.phi j).2
    have hfd_Fa := R10.pairFormDomain.of_ouDomain S.hFa_dom
    have hrep_Fa := ouRep_refColAt_eq S hf'c hw'c ⟨Np.eval a * P, hH9_Fa⟩
    have hrep_phi : ∀ x ≥ 0, ouRep D.ha (S.phi j : H2Space a).1 x = (u x : ℂ) ∧
        ouRep D.ha (S.phi j : H2Space a).2 x = (v x : ℂ) := fun x hx => by
      have hr := S.hphi_real j x hx
      refine ⟨Complex.ext (by simp [u, FiveModeData.phiU, abs_of_nonneg hx]) (by simp [hr.1]),
        Complex.ext (by simp [v, FiveModeData.phiV, abs_of_nonneg hx]) (by simp [hr.2])⟩
    set Uχ : H2Space a := (S.phi j : H2Space a) + (-(cj : ℂ)) • refColAt ν β a
    have hfd_χ : R10.pairFormDomain D.ha Uχ := hfd_phi.add (hfd_Fa.smul _)
    have hrep_χ : ∀ x ≥ 0, ouRep D.ha Uχ.1 x = ((u x - cj * refFaU ν β x : ℝ) : ℂ) ∧
        ouRep D.ha Uχ.2 x = ((v x - cj * refFaV ν β x : ℝ) : ℂ) := fun x hx => by
      have h1 := hfd_Fa.smul (-(cj : ℂ))
      constructor
      · rw [Prod.fst_add, ouRep_add_of_mem D.ha hfd_phi.1 h1.1 hfd_χ.1 hx,
          Prod.smul_fst, ouRep_smul_of_mem D.ha _ hfd_Fa.1 h1.1 hx, (hrep_phi x hx).1, (hrep_Fa x hx).1]
        push_cast; ring
      · rw [Prod.snd_add, ouRep_add_of_mem D.ha hfd_phi.2 h1.2 hfd_χ.2 hx,
          Prod.smul_snd, ouRep_smul_of_mem D.ha _ hfd_Fa.2 h1.2 hx, (hrep_phi x hx).2, (hrep_Fa x hx).2]
        push_cast; ring
    have hW_eq : (S.phi j : H2Space a) - (S.kMode j : ℂ) • refColAt ν β a =
        Uχ + (((cj - S.kMode j : ℝ) : ℂ) • refColAt ν β a) := by
      unfold Uχ
      have hsc : (-(cj : ℂ)) + ((cj - S.kMode j : ℝ) : ℂ) = -(S.kMode j : ℂ) := by push_cast; ring
      rw [add_assoc, ← add_smul, hsc, neg_smul, sub_eq_add_neg]
    have hY0_W : R10.y0Norm D.ha D.prof P C.M ((S.phi j : H2Space a) - (S.kMode j : ℂ) • refColAt ν β a) ≤
        (NY0_poly.eval a + 3 * NFa_poly.eval a) * ϖj * a * |cj| := by
      rw [hW_eq]
      have h1 := R10.y0Norm_add_le (Pr := D.prof) (P := P) (M := C.M) hP0 hfd_χ
        (hfd_Fa.smul ((cj - S.kMode j : ℝ) : ℂ))
      have h2 := R10.y0Norm_smul_le (Pr := D.prof) (P := P) (M := C.M) hP0 ((cj - S.kMode j : ℝ) : ℂ) hfd_Fa
      rw [y0Norm_eq_y0FnNorm_of_real hfd_χ (fun x hx => (hrep_χ x hx).1) (fun x hx => (hrep_χ x hx).2)] at h1
      rw [y0Norm_eq_y0FnNorm_of_real hfd_Fa (fun x hx => (hrep_Fa x hx).1) (fun x hx => (hrep_Fa x hx).2)] at h2
      have hdiff_k : ‖((cj - S.kMode j : ℝ) : ℂ)‖ ≤ 3 * a / P * |cj| := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        have heq : cj - S.kMode j = lam / (lam + P) * cj := by
          have hden : lam + P ≠ 0 := by linarith only [hlam_pos, hP0]
          change cj - P * cj / (lam + P) = lam / (lam + P) * cj
          rw [sub_eq_iff_eq_add, div_mul_eq_mul_div, ← add_div, ← add_mul, mul_div_cancel_left₀ _ hden]
        rw [heq, abs_mul, abs_of_pos (div_pos hlam_pos (by linarith only [hlam_pos, hP0]))]
        have hfrac : lam / (lam + P) ≤ 3 * a / P := by
          calc lam / (lam + P) ≤ (3 * a) / (lam + P) := div_le_div_of_nonneg_right (by linarith only [hlam_hi, ha0]) (by linarith only [hlam_pos, hP0])
            _ ≤ 3 * a / P := div_le_div_of_nonneg_left (by positivity) hP0 (by linarith only [hlam_pos])
        exact mul_le_mul_of_nonneg_right hfrac hcj_pos.le
      have ht1 : y0FnNorm a P C.M E (fun x => u x - cj * refFaU ν β x) (fun x => v x - cj * refFaV ν β x) ≤
          NY0_poly.eval a * ϖj * a * |cj| :=
        hY0_chi.trans (by
          have h1a := le_mul_of_one_le_right (show 0 ≤ NY0_poly.eval a * ϖj * |cj| by have := NY0_poly.eval_pos ha0.le; positivity) ha1
          have e1 : NY0_poly.eval a * ϖj * |cj| * a = NY0_poly.eval a * ϖj * a * |cj| := by ring
          linarith only [h1a, e1])
      have ht2 : ‖((cj - S.kMode j : ℝ) : ℂ)‖ * y0FnNorm a P C.M E (refFaU ν β) (refFaV ν β) ≤
          3 * NFa_poly.eval a * ϖj * a * |cj| := by
        have h2a : ‖((cj - S.kMode j : ℝ) : ℂ)‖ * y0FnNorm a P C.M E (refFaU ν β) (refFaV ν β) ≤
            3 * NFa_poly.eval a * a * |cj| := by
          have h2a' := mul_le_mul hdiff_k hY0_Fa (y0FnNorm_nonneg ha0 _ _ _ _ _) (by positivity)
          have e : 3 * a / P * |cj| * (NFa_poly.eval a * P) = 3 * NFa_poly.eval a * a * |cj| := by
            rw [show 3 * a / P * |cj| * (NFa_poly.eval a * P) = (3 * NFa_poly.eval a * a * |cj|) * (P / P) by ring,
              div_self hP0.ne', mul_one]
          rw [e] at h2a'
          exact h2a'
        have h2b := le_mul_of_one_le_right (show 0 ≤ 3 * NFa_poly.eval a * a * |cj| by have := NFa_poly.eval_pos ha0.le; positivity) hϖj_ge1
        have e2 : 3 * NFa_poly.eval a * a * |cj| * ϖj = 3 * NFa_poly.eval a * ϖj * a * |cj| := by ring
        linarith only [h2a, h2b, e2]
      calc R10.y0Norm D.ha D.prof P C.M (Uχ + ((cj - S.kMode j : ℝ) : ℂ) • refColAt ν β a)
          ≤ y0FnNorm a P C.M E (fun x => u x - cj * refFaU ν β x) (fun x => v x - cj * refFaV ν β x) +
              R10.y0Norm D.ha D.prof P C.M (((cj - S.kMode j : ℝ) : ℂ) • refColAt ν β a) := h1
        _ ≤ y0FnNorm a P C.M E (fun x => u x - cj * refFaU ν β x) (fun x => v x - cj * refFaV ν β x) +
              ‖((cj - S.kMode j : ℝ) : ℂ)‖ * y0FnNorm a P C.M E (refFaU ν β) (refFaV ν β) :=
            add_le_add le_rfl h2
        _ ≤ NY0_poly.eval a * ϖj * a * |cj| + 3 * NFa_poly.eval a * ϖj * a * |cj| := add_le_add ht1 ht2
        _ = (NY0_poly.eval a + 3 * NFa_poly.eval a) * ϖj * a * |cj| := by ring
    have hk_le : ‖(S.kMode j : ℂ)‖ ≤ |cj| := by
      rw [Complex.norm_real, Real.norm_eq_abs]; unfold FiveModeData.kMode
      change |P * cj / (lam + P)| ≤ |cj|
      have hden : 0 < lam + P := by linarith only [hlam_pos, hP0]
      rw [abs_div, abs_mul, abs_of_pos hP0, abs_of_pos hden]
      exact (div_le_iff₀ hden).mpr (by nlinarith only [hlam_pos, hcj_pos])
    have hlk_le : ‖((S.eig j * S.kMode j : ℝ) : ℂ)‖ ≤ 3 * a * |cj| := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hlam_pos]
      have hk_abs : |S.kMode j| ≤ |cj| := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hk_le
      exact (mul_le_mul (by linarith only [hlam_hi, ha0]) hk_abs (abs_nonneg _) (by positivity))
    unfold nPhi FiveModeData.augYNormWithDeriv R10.y0C2Norm FiveModeData.PhiAug
    have h4 : |cj| + 3 * a * |cj| ≤ 4 * ϖj * a * |cj| := by
      have h4a : |cj| ≤ a * |cj| := le_mul_of_one_le_left hcj_pos.le ha1
      have h4b := le_mul_of_one_le_right (show 0 ≤ 4 * a * |cj| by positivity) hϖj_ge1
      have e4 : 4 * a * |cj| * ϖj = 4 * ϖj * a * |cj| := by ring
      linarith only [h4a, h4b, e4]
    have hNPhi_mul := mul_le_mul_of_nonneg_right hNPhi_eq (show 0 ≤ ϖj * a * |cj| by positivity)
    linarith only [hY0_W, hk_le, hlk_le, h4, hNPhi_mul]
  have hpsi_bd : ‖S.psi j‖ ≤ (2 * Nfive.eval a) * Nlo_poly.eval a / (√P * |cj|) := by
    have hxpos : 0 < x2Norm a u v := lt_of_lt_of_le (by have := Nlo_poly.eval_pos ha0.le; positivity) hx2_lo
    have h1 := (x2Norm_phi_equiv S j).2.2 hxpos
    have h2 : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hnum : √2 * ‖rieszP D.res (S.eig j : ℂ) (S.rad j)‖ ≤ 2 * Nfive.eval a :=
      mul_le_mul h2 hRiesz_j (norm_nonneg _) (by norm_num)
    have h3 := div_le_div₀ (by have := Nfive.eval_pos ha0.le; positivity) hnum
      (by have := Nlo_poly.eval_pos ha0.le; positivity) hx2_lo
    have heq : 2 * Nfive.eval a / ((Nlo_poly.eval a)⁻¹ * √P * |cj|) =
        (2 * Nfive.eval a) * Nlo_poly.eval a / (√P * |cj|) := by
      field_simp [(Nlo_poly.eval_pos ha0.le).ne', (Real.sqrt_pos.mpr hP0).ne', hcj_pos.ne']
    exact h1.trans (by linarith only [h3, heq])
  have hrj_up : nPhi * ‖S.psi j‖ ≤ (2 * NPhi_poly.eval a * Nfive.eval a * Nlo_poly.eval a) * ϖj * a / √P := by
    have h1 := mul_le_mul hnPhi_up hpsi_bd (norm_nonneg _) (by have := NPhi_poly.eval_pos ha0.le; positivity)
    have e : NPhi_poly.eval a * ϖj * a * |cj| * (2 * Nfive.eval a * Nlo_poly.eval a / (√P * |cj|)) =
        2 * NPhi_poly.eval a * Nfive.eval a * Nlo_poly.eval a * ϖj * a / √P := by
      field_simp [(Real.sqrt_pos.mpr hP0).ne', hcj_pos.ne']
    linarith only [h1, e]
  exact ⟨hnPhi_lo, hnPhi_up, hrj_up⟩

/-! ### Main Theorem: `#41 uc8:pinned` (`uc8_pinned_statement'`) -/

set_option maxHeartbeats 800000 in
/-- **#41 Theorem `uc8:pinned` (`DynStmtR5.uc8_pinned_statement'`, paper line 27236)**:
proved from `Need.frozenallv4_five PF` alone (zero additional `Need.*` hypotheses). -/
theorem uc8_pinned_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (hfive : Need.frozenallv4_five PF) :
    uc8_pinned_statement' PF := by
  intro hν23 hν1 Np ch Cf cf ηh Htarget hch hCf hcf hHt
  have hν12 : 1 / 2 ≤ ν := by linarith only [hν23]
  have hν0 : 0 < ν := by linarith only [hν23]
  obtain ⟨_, _, Nfive, βfive, _, _, hβfive_min, hfive_all⟩ := hfive
  obtain ⟨βreg, _, hreg_all⟩ := profile_baseline_large hν12 hν1
  obtain ⟨βcls, _, hcls_all⟩ := phi_classical_ode PF hν12 hν1
  obtain ⟨Cpin, hCpin, hpin_all⟩ := pin_bounds_of_H5 PF.hwPin Np
  set Kstar : ℝ := max 20 (max (2 * (Htarget + 12) / cf + 2) (4 * (Htarget + 12) / √ch + 2))
  have hKstar_20 : 20 ≤ Kstar := le_max_left _ _
  have hKstar_cf : 2 * (Htarget + 12) / cf + 2 ≤ Kstar := le_trans (le_max_left _ _) (le_max_right _ _)
  have hKstar_ch : 4 * (Htarget + 12) / √ch + 2 ≤ Kstar := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨Kstar, by linarith only [hKstar_20], fun C hCH hKstar_Kin => ?_⟩
  have hKin_ge_20 : 20 ≤ C.Kin := hKstar_20.trans hKstar_Kin
  have hKin_le_K : C.Kin ≤ C.K := le_trans C.Kin_le_Kout (by linarith only [C.hK_ge_out])
  have hK_ge_20 : 20 ≤ C.K := hKin_ge_20.trans hKin_le_K
  have hK0 : 0 ≤ C.K := by linarith only [hK_ge_20]
  have hM_le_K : C.M ≤ C.K := by linarith only [C.hK_ge_M, C.hM_pos, abs_nonneg innerC0]
  obtain ⟨CD_poly, Cρ_poly, Cstrip_poly, NX_poly, Nlo_poly, ND_poly, NY0_poly, NFa_poly,
    Np1_poly, Np2_poly, NPhi_poly, Ntot, hpoly_all⟩ :=
    pinned_polys_exist Np Nfive C.K Cpin hK_ge_20 hCpin
  set W1 : ℝ := ∫ η, |wPin η|
  set d0inv : ℝ := |∫ η, wPin η * deriv innerTheta η|⁻¹
  have hW1_nn : 0 ≤ W1 := integral_nonneg fun _ => abs_nonneg _
  have hd0inv_nn : 0 ≤ d0inv := inv_nonneg.mpr (abs_nonneg _)
  set F1 : ℝ := 1 + C.K + |innerC0| + |ηh| + Cf + cf⁻¹ + ch⁻¹ + (√ch)⁻¹ + Htarget +
    Cpin + ν⁻¹ + W1 + d0inv + Real.exp (cf * |ηh|) + (1 + C.K) ^ Np.deg + Real.exp (-innerC0)
  set F2 : ℝ := 1 + Nfive.eval 1 + Np.eval 1 + Cρ_poly.eval 1 + NX_poly.eval 1
  set Mconst : ℝ := 10 ^ 6 * F1 ^ 3 * F2 ^ 2
  set Ddeg : ℕ := 20 + Nfive.deg + 10 * Np.deg + Cρ_poly.deg + 2 * NX_poly.deg
  have hF1_ge1 : 1 ≤ F1 := by
    unfold F1
    have hrest : 0 ≤ C.K + |innerC0| + |ηh| + Cf + cf⁻¹ + ch⁻¹ + (√ch)⁻¹ + Htarget +
        Cpin + ν⁻¹ + W1 + d0inv + Real.exp (cf * |ηh|) + (1 + C.K) ^ Np.deg + Real.exp (-innerC0) := by positivity
    linarith only [hrest]
  have hF2_ge1 : 1 ≤ F2 := by
    have h1 := Nfive.eval_pos zero_le_one; have h2 := Np.eval_pos zero_le_one
    have h3 := Cρ_poly.eval_pos zero_le_one; have h4 := NX_poly.eval_pos zero_le_one
    unfold F2; linarith only [h1, h2, h3, h4]
  have hM6 : (10 : ℝ) ^ 6 ≤ Mconst := by
    have hF1_3 : (1 : ℝ) ≤ F1 ^ 3 := one_le_pow₀ hF1_ge1
    have hF2_2 : (1 : ℝ) ≤ F2 ^ 2 := one_le_pow₀ hF2_ge1
    have h12 : (1 : ℝ) ≤ F1 ^ 3 * F2 ^ 2 := by
      calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
        _ ≤ F1 ^ 3 * F2 ^ 2 := mul_le_mul hF1_3 hF2_2 zero_le_one (le_trans zero_le_one hF1_3)
    calc (10 : ℝ) ^ 6 = 10 ^ 6 * 1 := (mul_one _).symm
      _ ≤ 10 ^ 6 * (F1 ^ 3 * F2 ^ 2) := mul_le_mul_of_nonneg_left h12 (by norm_num)
      _ = Mconst := (mul_assoc _ _ _).symm
  have hMconst_pos : 0 < Mconst := lt_of_lt_of_le (by norm_num) hM6
  obtain ⟨A0_thr, hA0_50, hA0_dom⟩ := exists_A0_dom hMconst_pos Ddeg hcf hHt
  set βstar : ℝ := max (max βmin (max βfive (max βreg βcls)))
    (Real.exp (A0_thr + 10 + 10 * |ηh| + 10 * |innerC0|))
  refine ⟨Ntot, βstar, le_trans (le_max_left _ _) (le_max_left _ _), fun β hβ hβs hH j hj hQ => ?_⟩
  have hβfive : βfive ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hβs)
  have hβreg : βreg ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hβs))
  have hβcls : βcls ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hβs)))
  have hβexp : Real.exp (A0_thr + 10 + 10 * |ηh| + 10 * |innerC0|) ≤ β := le_trans (le_max_right _ _) hβs
  obtain ⟨ha50, hP1e8, _, _, hlogβP, hlogPa, hμ0, _, hEf_pos, hfc, hf'c, _, hw'c, hEc, _, _, hhot_base⟩ :=
    hreg_all β hβreg
  set a : ℝ := refA ν β
  set P : ℝ := refP ν β
  set μ : ℝ := refMu ν β
  set D := PF.coupled β hβ
  set S := PF.five β hβ
  set E : ℝ → ℝ := profEvalE ν β
  set f : ℝ → ℝ := profF ν β
  set u : ℝ → ℝ := S.phiU j
  set v : ℝ → ℝ := S.phiV j
  set lam : ℝ := S.eig j
  set cj : ℝ := S.pinCoeff j
  set ϖj : ℝ := frameVarpi ν β lam Np
  have ha0 : 0 < a := by linarith only [ha50]
  have ha1 : 1 ≤ a := by linarith only [ha50]
  have hP0 : 0 < P := by linarith only [hP1e8]
  have hP1 : 1 ≤ P := by linarith only [hP1e8]
  have hPa3 : Real.exp (a / 3) ≤ P := Pstar_ge_exp_div_three ha50
  have hlogP10 : 10 ≤ Real.log P := by
    have := Real.log_le_log (Real.exp_pos _) hPa3; rw [Real.log_exp] at this; linarith only [this, ha50]
  have hlogP0 : 0 < Real.log P := by linarith only [hlogP10]
  have hlogβ : A0_thr + 10 + 10 * |ηh| + 10 * |innerC0| ≤ Real.log β := by
    have := Real.log_le_log (Real.exp_pos _) hβexp; rwa [Real.log_exp] at this
  have haA0 : A0_thr ≤ a := by linarith only [hlogβ, hlogβP, hlogPa, abs_nonneg ηh, abs_nonneg innerC0]
  have hηh_logP : |ηh| ≤ Real.log P := by linarith only [hlogβ, hlogβP, abs_nonneg innerC0, abs_nonneg ηh, hA0_50]
  obtain ⟨hM_dom, hM_exp_dom⟩ := hA0_dom a haA0
  have hP_qtr : Mconst * a ^ Ddeg ≤ P ^ (1 / 4 : ℝ) := by
    have h1 : Real.exp (a / 12) = Real.exp (a / 3) ^ (1 / 4 : ℝ) := by rw [← Real.exp_mul]; congr 1; ring
    calc Mconst * a ^ Ddeg ≤ Real.exp (a / 12) := hM_dom
      _ = Real.exp (a / 3) ^ (1 / 4 : ℝ) := h1
      _ ≤ P ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (Real.exp_pos _).le hPa3 (by norm_num)
  have hP14_sq : P ^ (1 / 4 : ℝ) * P ^ (1 / 4 : ℝ) ≤ P ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hP0]; norm_num
  have hP12_le : P ^ (1 / 2 : ℝ) ≤ P := (Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)).trans_eq (Real.rpow_one P)
  have hP14_le : P ^ (1 / 4 : ℝ) ≤ P := (Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)).trans_eq (Real.rpow_one P)
  have hscale := pinned_scale_bounds (Np := Np) (Nfive := Nfive) (Cρ_poly := Cρ_poly) (NX_poly := NX_poly)
    hν23 hν1 ha50 hP1e8 hlogP10 hlogPa hK_ge_20 (by linarith only [hKin_ge_20]) hKin_le_K
    hch hCf hcf hHt hCpin hW1_nn hd0inv_nn rfl rfl rfl rfl hP_qtr hP14_sq hP12_le hP14_le
  obtain ⟨hCf_P, hCη_P14, hNpK_P14, h10K_P14, ha_P14, hNp_P14, hch_P14, h12Cf_P14, h3a_ch, h3a_1,
    hxc_lo, hxc_le1, hxm1_pos, hxKin_1, hxKin32_2, hxK_1, hxK32_2, hcold_small, hcold_G_small, hEf_cold_1,
    hZ_P1, hZ_P2, hZ_exp_hi, hCρ_Cpin_P14, hcold_E_small, hPc, hPpin, hμ1_bound, hgw_exp⟩ := hscale
  have hxc_pos : 0 < cutPoint (-C.K) P := by linarith only [hxc_lo]
  have hZ_exp_lo : (6 + |innerC0| + C.K * Real.log P) * Real.exp (-innerC0 - C.K * Real.log P) ≤ 1 / 4 :=
    hZ_P1.trans (by rw [div_le_div_iff₀ hP0 (by norm_num)]; linarith only [hP1e8])
  have h1M_dom : Real.exp (-(cf * Real.exp (a / 3))) ≤ Real.exp (-(a * (Htarget + 12))) := by
    have h1 : (1 : ℝ) ≤ Mconst := le_trans (by norm_num) hM6
    exact (le_mul_of_one_le_left (Real.exp_pos _).le h1).trans hM_exp_dom
  -- Extract `hfive` spectral window and `hH` hypotheses
  obtain ⟨-, -, -, -, -, -, hlam1_lo, hlam1_hi, hlam2_lo, hlam2_hi, -, hRiesz_4, -⟩ :=
    hfive_all β hβ hβfive
  have hj_cases : j = .frame1 ∨ j = .frame2 := by simpa [frameModes] using hj
  have hlam_lo : (9 / 10) * a ≤ lam := by
    rcases hj_cases with rfl | rfl; exact hlam1_lo; linarith only [hlam2_lo, ha0]
  have hlam_hi : lam ≤ (22 / 10) * a := by
    rcases hj_cases with rfl | rfl; linarith only [hlam1_hi, ha0]; exact hlam2_hi
  have hRiesz_j : ‖rieszP D.res (S.eig j : ℂ) (S.rad j)‖ ≤ Nfive.eval a := by
    rcases hj_cases with rfl | rfl <;>
    linarith only [hRiesz_4, norm_nonneg (rieszP D.res (S.eig .weak : ℂ) (S.rad .weak)),
      norm_nonneg (rieszP D.res (S.eig .amp : ℂ) (S.rad .amp)),
      norm_nonneg (rieszP D.res (S.eig .frame1 : ℂ) (S.rad .frame1)),
      norm_nonneg (rieszP D.res (S.eig .frame2 : ℂ) (S.rad .frame2))]
  have hcj_eq1 : cj = 1 := by
    rcases hj_cases with rfl | rfl; exact S.hnorm_frame1; exact S.hnorm_frame2
  have hcj_ne : cj ≠ 0 := by rw [hcj_eq1]; exact one_ne_zero
  have hcj_pos : 0 < |cj| := abs_pos.mpr hcj_ne
  obtain ⟨⟨hH1_lo, hH1_hi, _, hH1_μ, hH1_f⟩, hH2, ⟨hH3a, hH3b⟩, hH4, hH5, _, _, _, ⟨_, hH9_Fa⟩⟩ := hH
  have hμ1 : μ ≤ 1 := hH1_μ.trans hμ1_bound
  have hH1_f' : ∀ x ∈ Icc 0 (cutPoint (-C.K) P), f x ≤ P := fun x hx => (hH1_f x hx).2.1.trans (hH1_f x hx).2.2
  have hgw_xc : gw a (cutPoint (-C.K) P) ≤ 3 * Np.eval a / P := by
    have hgw1 : gw a 1 ≤ Np.eval a / P := (le_div_iff₀ hP0).mpr (by linarith only [hH1_hi])
    have hratio : gw a (cutPoint (-C.K) P) ≤ 3 * gw a 1 := by
      rw [show 3 * gw a 1 = gw a 1 * 3 by ring]
      unfold gw; rw [← div_le_iff₀' (Real.exp_pos _), ← Real.exp_sub]
      have hdiff : 1 - cutPoint (-C.K) P ^ 2 ≤ 2 * (1 - cutPoint (-C.K) P) := by
        have h1 : 1 - cutPoint (-C.K) P ^ 2 = (1 + cutPoint (-C.K) P) * (1 - cutPoint (-C.K) P) := by ring
        rw [h1]; exact mul_le_mul_of_nonneg_right (by linarith only [hxc_le1]) (by linarith only [hxc_le1])
      have hsub : 1 - cutPoint (-C.K) P = (C.K * Real.log P + innerC0) / P := by unfold cutPoint; ring
      have hle1 : -(a * cutPoint (-C.K) P ^ 2) / 2 - -(a * 1 ^ 2) / 2 ≤ 1 := by
        have h1 : -(a * cutPoint (-C.K) P ^ 2) / 2 - -(a * 1 ^ 2) / 2 ≤ a * (1 - cutPoint (-C.K) P) := by
          have := mul_le_mul_of_nonneg_left hdiff (show 0 ≤ a / 2 by positivity); linarith only [this]
        rw [hsub] at h1
        have h2 : a * ((C.K * Real.log P + innerC0) / P) ≤ 1 := by
          rw [mul_div_assoc', div_le_one hP0]
          have h2a : C.K * Real.log P + innerC0 ≤ 10 + C.K * a + |innerC0| := by
            have := mul_le_mul_of_nonneg_left hlogPa hK0
            linarith only [this, le_abs_self innerC0]
          have h2b := mul_le_mul ha_P14 (h2a.trans h10K_P14) (by
            have hKL : 20 * 10 ≤ C.K * Real.log P := mul_le_mul hK_ge_20 hlogP10 (by norm_num) hK0
            have hc := innerC0_bounds; linarith only [hKL, hc.1]) (by positivity)
          exact h2b.trans (hP14_sq.trans hP12_le)
        exact h1.trans h2
      exact (Real.exp_le_exp.mpr hle1).trans (le_trans Real.exp_one_lt_d9.le (by norm_num))
    calc gw a (cutPoint (-C.K) P) ≤ 3 * gw a 1 := hratio
      _ ≤ 3 * (Np.eval a / P) := mul_le_mul_of_nonneg_left hgw1 (by norm_num)
      _ = 3 * Np.eval a / P := by ring
  -- Classical `C²` eigenfunction ODE
  obtain ⟨u1, u2, v1, v2, hu_d, hu1_d, hv_d, hv1_d, _, hu2_c, _, hv2_c, hu1_0, hv1_0, _, hode_all⟩ :=
    hcls_all β hβ hβcls j
  have hdu : deriv u = u1 := funext fun x => (hu_d x).deriv
  have hdv : deriv v = v1 := funext fun x => (hv_d x).deriv
  have hode_u : ∀ x ≥ 0, odeOp ν (fun t => a * t) (fun _ => lam - μ) u x = -(E x * (u x + f x * v x)) := fun x hx => (hode_all x hx).1
  have hode_v : ∀ x ≥ 0, odeOp 1 (fun t => a * t) (fun _ => lam) v x = ν⁻¹ * (E x * (u x + f x * v x)) := fun x hx => (hode_all x hx).2.1
  have hode_u_hot : ∀ x ≥ 0, odeOp ν (fun t => a * t) (fun t => lam - μ + E t) u x = -(E x * f x * v x) := fun x hx => (hode_all x hx).2.2.1
  have hode1 : ∀ x ≥ 0, lam * u x - (ν * u2 x - a * x * u1 x) - μ * u x + E x * (u x + f x * v x) = 0 := fun x hx => (hode_all x hx).2.2.2.2.1
  have hode2 : ∀ x ≥ 0, lam * v x - (v2 x - a * x * v1 x) - ν⁻¹ * E x * (u x + f x * v x) = 0 := fun x hx => (hode_all x hx).2.2.2.2.2
  -- Step 0: profile `E, E f` bounds at `Kcut = C.Kin` and `Kcut = C.K`
  obtain ⟨hE_global, hEf_hot_Kin, hEf_global⟩ := pinned_E_bounds hν0 hν1 ha0 hP0 hP1 hCf hcf hHt
    (by linarith only [hK_ge_20]) (by linarith only [hKin_ge_20])
    (le_trans (by
      have hdiv := div_le_div_of_nonneg_right (show Htarget + 10 ≤ 2 * (Htarget + 12) by linarith only [hHt]) hcf.le
      linarith only [hdiv]) (hKstar_cf.trans hKstar_Kin))
    hKin_le_K hPa3 hlogPa hlogP10 hηh_logP hCf_P hCη_P14 hNpK_P14 h10K_P14 hP14_sq hP12_le hP14_le
    h1M_dom hEf_pos (fun x hx => (hhot_base x hx).2.2) hH1_f' hH2 (fun x hx hη hx2 => (hH3a x hx hη hx2).2)
    (fun x hx => (hH3b x hx).2.2) hH4
  have hEf_hot_K : ∀ x ≥ cutPoint C.K P, E x * f x ≤ P ^ (-(Htarget + 6)) := fun x hx =>
    hEf_hot_Kin x ((cutPoint_mono hP1 hKin_le_K).trans hx)
  -- Polynomial growth from `(Q)` + ODE
  obtain ⟨Cφ, hCφ⟩ := hQ
  have hCφ0 : 0 ≤ Cφ := by have := hCφ 0 le_rfl; linarith only [this, abs_nonneg (u 0), abs_nonneg (v 0), abs_nonneg (deriv u 0), abs_nonneg (deriv v 0)]
  have pu : PolyGrowth u := ⟨Cφ, 1, fun x hx => by rw [pow_one]; have := hCφ x hx; linarith only [this, abs_nonneg (v x), abs_nonneg (deriv u x), abs_nonneg (deriv v x)]⟩
  have pv : PolyGrowth v := ⟨Cφ, 1, fun x hx => by rw [pow_one]; have := hCφ x hx; linarith only [this, abs_nonneg (u x), abs_nonneg (deriv u x), abs_nonneg (deriv v x)]⟩
  have pu1 : PolyGrowth u1 := ⟨Cφ, 1, fun x hx => by rw [pow_one, ← hdu]; have := hCφ x hx; linarith only [this, abs_nonneg (u x), abs_nonneg (v x), abs_nonneg (deriv v x)]⟩
  have pv1 : PolyGrowth v1 := ⟨Cφ, 1, fun x hx => by rw [pow_one, ← hdv]; have := hCφ x hx; linarith only [this, abs_nonneg (u x), abs_nonneg (v x), abs_nonneg (deriv u x)]⟩
  have pE : PolyGrowth E := ⟨6 * P ^ 2, 0, fun x hx => by rw [pow_zero, mul_one, abs_of_pos (hEf_pos x hx).2]; exact hE_global x hx⟩
  have pEf : PolyGrowth (fun x => E x * f x) := ⟨10 * P ^ 2, 0, fun x hx => by rw [pow_zero, mul_one, abs_of_pos (mul_pos (hEf_pos x hx).2 (hEf_pos x hx).1)]; exact hEf_global x hx⟩
  have pu2 : PolyGrowth u2 :=
    polyGrowth_of_eqOn
      (((((PolyGrowth.const a).mul PolyGrowth.id').mul pu1).add
        (((PolyGrowth.const (lam - μ)).mul pu).add ((pE.mul pu).add (pEf.mul pv)))).const_mul ν⁻¹)
      fun x hx => by
        have h := hode1 x hx
        have h1 : a * x * u1 x + ((lam - μ) * u x + (E x * u x + E x * f x * v x)) = ν * u2 x := by linarith only [h]
        rw [h1, inv_mul_cancel_left₀ hν0.ne']
  have pv2 : PolyGrowth v2 :=
    polyGrowth_of_eqOn
      ((((PolyGrowth.const a).mul PolyGrowth.id').mul pv1).add
        (((PolyGrowth.const lam).mul pv).sub (((pE.mul pu).add (pEf.mul pv)).const_mul ν⁻¹)))
      fun x hx => by
        have h := hode2 x hx; linarith only [h]
  -- Define strip amplitude `A0`
  set xc := cutPoint (-C.K) P
  set xZ := cutPoint C.K P
  have hxc_le_xZ : xc ≤ xZ := cutPoint_mono hP1 (by linarith only [hK_ge_20])
  set A0 : ℝ := sSup ((fun x => |u x| + |v x|) '' Icc xc xZ)
  have hu_c : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu_d x).continuousAt
  have hv_c : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv_d x).continuousAt
  have hA0_bdd : BddAbove ((fun x => |u x| + |v x|) '' Icc xc xZ) :=
    (isCompact_Icc.image_of_continuousOn (hu_c.abs.add hv_c.abs).continuousOn).bddAbove
  have hA0_strip : ∀ x ∈ Icc xc xZ, |u x| + |v x| ≤ A0 := fun x hx => le_csSup hA0_bdd ⟨x, hx, rfl⟩
  have hA0_nn : 0 ≤ A0 := le_trans (add_nonneg (abs_nonneg _) (abs_nonneg _)) (hA0_strip xc ⟨le_rfl, hxc_le_xZ⟩)
  -- Step 1: cold comparison on `[0, xc]`
  obtain ⟨hcold_all, hδj_pos, hδj_le, hϖj_ge1, hϖj_le⟩ := pinned_cold_step
    (δj := frameDelta ν β lam) (ϖj := ϖj) hν23 hν1 ha50 hP1e8 hμ0 hμ1 hCf
    (Np.eval_pos ha0.le) hK_ge_20 hlam_lo hlam_hi hlogPa hlogP10 rfl rfl hH1_lo hxc_pos hxc_le1
    hcold_small hEf_pos hH1_f' hH4 hu_d hu1_d hv_d hv1_d hu1_0 hv1_0 hode_u hode_v hA0_nn
    (hA0_strip xc ⟨le_rfl, hxc_le_xZ⟩)
  have hϖj_pos : 0 < ϖj := by linarith only [hϖj_ge1]
  have hNp_pos : 0 < Np.eval a := Np.eval_pos ha0.le
  have hCD_pos : 0 < CD_poly.eval a := CD_poly.eval_pos ha0.le
  have hCρ_pos : 0 < Cρ_poly.eval a := Cρ_poly.eval_pos ha0.le
  have hϖj_P58 : ϖj ≤ P ^ (5 / 8 : ℝ) := by
    have h1 : Np.eval a * P ≤ P ^ (5 / 4 : ℝ) := by
      calc Np.eval a * P ≤ P ^ (1 / 4 : ℝ) * P ^ (1 : ℝ) := by
            rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right hNp_P14 hP0.le
        _ = P ^ (5 / 4 : ℝ) := by rw [← Real.rpow_add hP0]; norm_num
    calc ϖj ≤ (Np.eval a * P) ^ (1 / 2 : ℝ) := hϖj_le
      _ ≤ (P ^ (5 / 4 : ℝ)) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (mul_nonneg hNp_pos.le hP0.le) h1 (by norm_num)
      _ = P ^ (5 / 8 : ℝ) := by rw [← Real.rpow_mul hP0.le]; norm_num
  have hϖj_le_P : ϖj ≤ P := hϖj_P58.trans ((Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)).trans_eq (Real.rpow_one P))
  -- Step 2: hot-side estimates at `Kcut = C.Kin` AND `Kcut = C.K`
  obtain ⟨_, hKin_u, hKin_xu1, _, _⟩ := pinned_hot_step hν23 hν1 ha50 hP1e8 hμ0 hμ1 hch hCf hcf hHt
    (hKstar_cf.trans hKstar_Kin) (hKstar_ch.trans hKstar_Kin) (by linarith only [hKin_ge_20])
    hlam_lo hlam_hi hlogP10 hηh_logP hxKin_1 hxKin32_2 h3a_ch h12Cf_P14 ha_P14 hEf_pos hEc hfc
    hE_global hEf_hot_Kin hH3a hu_d hu1_d hv_d hv1_d hCφ pu pv pu1 pv1 pE pEf hode_u_hot hode1 hode2 hA0_nn
    (fun x hx => hA0_strip x ⟨(cutPoint_mono hP1 (by linarith only [hK_ge_20, hKin_ge_20])).trans hx.1,
      hx.2.trans (cutPoint_mono hP1 hKin_le_K)⟩)
  obtain ⟨huxZ_bd, hK_u, hK_xu1, hK_D, hK_v1⟩ := pinned_hot_step hν23 hν1 ha50 hP1e8 hμ0 hμ1 hch hCf hcf hHt
    ((hKstar_cf.trans hKstar_Kin).trans hKin_le_K) ((hKstar_ch.trans hKstar_Kin).trans hKin_le_K)
    (by linarith only [hK_ge_20]) hlam_lo hlam_hi hlogP10 hηh_logP hxK_1 hxK32_2 h3a_ch h12Cf_P14 ha_P14
    hEf_pos hEc hfc hE_global hEf_hot_K hH3a hu_d hu1_d hv_d hv1_d hCφ pu pv pu1 pv1 pE pEf hode_u_hot
    hode1 hode2 hA0_nn (fun x hx => hA0_strip x ⟨(cutPoint_mono hP1 (by linarith only [hK_ge_20])).trans hx.1, hx.2⟩)
  -- Step 3: strip analysis on `[-Z, Z]`
  obtain ⟨hCD_eval, hCρ_eval, hCstrip_eval, hNX_eval, hNlo_eval, hND_eval, hNY0_eval, hNFa_eval,
    hNp1_eval, hNp2_eval, hNPhi_eq, hNY0_le, hNX_le, hNlo_le, hND_le, hNp1_le, hNp2_le,
    hCD16_le, h200_le, hNPhi_le, hNrj_le⟩ := hpoly_all a ha1
  have hCρ_Cpin_small : (Cρ_poly.eval a * (Cpin + 1) + Np.eval a * Cpin) * ϖj / P ≤ 1 / 100 := by
    have h1 : (Cρ_poly.eval a * (Cpin + 1) + Np.eval a * Cpin) * ϖj ≤ P ^ (7 / 8 : ℝ) := by
      calc (Cρ_poly.eval a * (Cpin + 1) + Np.eval a * Cpin) * ϖj
          ≤ P ^ (1 / 4 : ℝ) * P ^ (5 / 8 : ℝ) := mul_le_mul hCρ_Cpin_P14 hϖj_P58 (by linarith only [hϖj_ge1]) (by positivity)
        _ = P ^ (7 / 8 : ℝ) := by rw [← Real.rpow_add hP0]; norm_num
    have h2 : P ^ (7 / 8 : ℝ) / P = P ^ (-1 / 8 : ℝ) := by
      rw [div_eq_mul_inv, show P⁻¹ = P ^ (-1 : ℝ) from (Real.rpow_neg_one P).symm, ← Real.rpow_add hP0]; norm_num
    have hP24 : (10 : ℝ) ^ 24 ≤ P := by
      have h1' : (10 : ℝ) ^ 6 ≤ P ^ (1 / 4 : ℝ) :=
        (hM6.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ha1))).trans hP_qtr
      have h2' := pow_le_pow_left₀ (by positivity) h1' 4
      rw [← Real.rpow_natCast (P ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hP0.le] at h2'
      norm_num at h2' ⊢; exact h2'
    have h3' : P ^ (-1 / 8 : ℝ) ≤ 1 / 100 := by
      rw [show (-1 / 8 : ℝ) = -((1 / 8 : ℝ)) by norm_num, Real.rpow_neg hP0.le,
        inv_le_comm₀ (Real.rpow_pos_of_pos hP0 _) (by norm_num)]
      have h100 : (100 : ℝ) ^ (8 : ℝ) ≤ P ^ (1 : ℝ) := by rw [Real.rpow_one]; norm_num; linarith only [hP24]
      have h100' := Real.rpow_le_rpow (by positivity) h100 (show (0 : ℝ) ≤ 1 / 8 by norm_num)
      rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul hP0.le] at h100'; norm_num at h100' ⊢; exact h100'
    calc (Cρ_poly.eval a * (Cpin + 1) + Np.eval a * Cpin) * ϖj / P
        ≤ P ^ (7 / 8 : ℝ) / P := div_le_div_of_nonneg_right h1 hP0.le
      _ = P ^ (-1 / 8 : ℝ) := h2
      _ ≤ 1 / 100 := h3'
  have hCρ_small : Cρ_poly.eval a * ϖj / P ≤ 1 / 100 := by
    have h1 : Cρ_poly.eval a ≤ Cρ_poly.eval a * (Cpin + 1) + Np.eval a * Cpin := by
      have h1a := Cρ_poly.eval_pos ha0.le; have h1b := Np.eval_pos ha0.le; nlinarith only [h1a, h1b, hCpin]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by linarith only [hϖj_ge1])) hP0.le).trans hCρ_Cpin_small
  have hhot_end : |u xZ| ≤ P ^ (-2 : ℝ) * A0 ∧ |u1 xZ| ≤ P ^ (-1 : ℝ) * A0 := by
    refine ⟨huxZ_bd.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hHt])) hA0_nn), ?_⟩
    have h1 := hK_xu1 xZ le_rfl
    rw [abs_mul, abs_of_nonneg (by linarith only [hxK_1])] at h1
    have h2 : |u1 xZ| ≤ xZ * |u1 xZ| := le_mul_of_one_le_left (abs_nonneg _) hxK_1
    have h3 : 1 + xZ ≤ 3 := by
      have hxZ_2 : xZ ≤ 2 := (cutPoint_mono hP1 (by linarith only [hK_ge_20])).trans hxK32_2
      linarith only [hxZ_2]
    have h4 : 3 * P ^ (-(Htarget + 2)) ≤ P ^ (-1 : ℝ) := by
      rw [show -(Htarget + 2) = -1 + -(Htarget + 1) by ring, Real.rpow_add hP0]
      have hP11 : 3 * P ^ (-(Htarget + 1)) ≤ 1 := by
        have hle : P ^ (-(Htarget + 1)) ≤ P ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hHt])
        rw [Real.rpow_neg_one] at hle
        have h3P : 3 * P⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hP0]; linarith only [hP1e8]
        linarith only [mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 3), h3P]
      have hpos := Real.rpow_nonneg hP0.le (-1 : ℝ)
      nlinarith only [hP11, hpos]
    calc |u1 xZ| ≤ P ^ (-(Htarget + 2)) * A0 * (1 + xZ) := h2.trans h1
      _ ≤ P ^ (-(Htarget + 2)) * A0 * 3 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (3 * P ^ (-(Htarget + 2))) * A0 := by ring
      _ ≤ P ^ (-1 : ℝ) * A0 := mul_le_mul_of_nonneg_right h4 hA0_nn
  obtain ⟨hstrip_deriv, hDxZ, τ, hA0_3τ, hrep⟩ := pinned_strip_step (Np_deg := Np.deg) (ϖj := ϖj)
    hν23 hν1 ha50 hP1e8 hμ0 hμ1 (by linarith only [hK_ge_20]) (Np.eval_pos ha0.le) hlam_lo hlam_hi
    hlogP10 hlogPa hϖj_ge1 hA0_nn hZ_exp_lo hZ_exp_hi hZ_P1 hZ_P2 h3a_1 hxm1_pos
    ((cutPoint_mono hP1 (by linarith only [hK_ge_20])).trans hxK32_2)
    (by have := Np.eval_pos ha0.le; positivity) hCD_eval hCρ_eval (by linarith only [hCρ_small])
    hEf_pos hE_global hEf_global hH2 hu_d hu1_d hv_d hv1_d hu2_c hode1 hode2 rfl
    (fun x hx => (hcold_all x hx).2.2.1) (hcold_all xc ⟨hxc_pos.le, le_rfl⟩).2.2.2 hhot_end
  -- Step 4: Pin coefficient matching `|P * cj - τ| ≤ 4 Cpin (Cρ + Np) ϖj |cj|`
  -- Step 4 & 4': Pin coefficient matching and sharp hot bounds
  obtain ⟨hden_lo, hpin_bd⟩ := hpin_all ha0 hP0 (by nlinarith only [hK_ge_20, hlogP10]) hw'c hPc hPpin hH5
  obtain ⟨hτ_lo, hτ_hi, hA0_4P, hpin1_strip, hchi_strip, hhot_v_sharp, hhot_v_12, hv_xc_lo⟩ :=
    pinned_step4_matching PF hβ (j := j) (Np := Np) (CD_poly := CD_poly) (Cρ_poly := Cρ_poly)
      (Cstrip_poly := Cstrip_poly) (C := C) (Htarget := Htarget) (Cpin := Cpin) (ϖj := ϖj) (A0 := A0) (τ := τ)
      ha50 hP1e8 hHt hK_ge_20 hCpin hlogP10 hxc_pos hxc_le_xZ hxK_1 hPc hϖj_ge1 hA0_nn hcj_pos
      hv_c hw'c hden_lo hpin_bd hH5 hCstrip_eval hCρ_Cpin_small hCρ_small hA0_strip hK_u hK_D hDxZ hA0_3τ hrep
  -- Step 5a: `x2Norm` bounds
  obtain ⟨hx2_lo, hx2_up, hdil_up⟩ := pinned_x2_bounds (θ := 1 - frameDelta ν β lam)
    hν23 hν1 ha50 hP1e8 hμ0 hμ1 hCf (Np.eval_pos ha0.le) hK_ge_20 hlam_lo hlam_hi
    (by linarith only [hδj_le]) (by linarith only [hδj_pos]) hlogPa hcj_pos hA0_nn hA0_4P hτ_lo
    (by nlinarith only [hτ_hi, hP0, hcj_pos]) hH1_lo hH1_hi hxc_lo hxc_le1 hxK_1
    ((cutPoint_mono hP1 (by linarith only [hK_ge_20])).trans hxK32_2) hgw_xc hcold_G_small hEf_cold_1
    hNX_eval hNlo_eval hND_eval
    hEc hfc hEf_pos hE_global hEf_global
    (fun x hx => (hEf_hot_K x hx).trans (Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hHt])))
    hH1_f' hH4 hu_d hu1_d hv_d hv1_d hu2_c hv2_c hv1_0 pu pu1 pu2 pv pv1 pv2 pE pEf hode1 hode2 hode_v
    (fun x hx => (hcold_all x hx).1) (fun x hx => (hcold_all x hx).2.1) (fun x hx => (hcold_all x hx).2.2.1)
    hA0_strip (fun x hx => (hK_u x hx).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hHt])) hA0_nn)
      (by linarith only [hxK_1, hx]))) hhot_v_12 hv_xc_lo
  -- Step 5b: `y0FnNorm` (for `chi` and `Fa`) and `prepFnNorm` (for `phi` and `D phi`)
  obtain ⟨hdh, hh_pos_le, _, _, _, _, _, _⟩ := innerTheta_h_bounds
  have hFa_strip : ∀ x ∈ Icc xc xZ, |refFaU ν β x| ≤ 2 * P ∧ |refFaV ν β x| ≤ 2 * P := fun x hx => by
    have hx0 : 0 ≤ x := le_trans hxc_pos.le hx.1
    have hηZ : |etaCoord P x| ≤ C.K * Real.log P := by
      unfold xc xZ cutPoint at hx; unfold etaCoord; rw [abs_le]
      constructor
      · have := (div_le_iff₀ hP0).mp (show (-C.K * Real.log P - innerC0) / P ≤ x - 1 by linarith only [hx.1]); linarith only [this]
      · have := (le_div_iff₀ hP0).mp (show x - 1 ≤ (C.K * Real.log P - innerC0) / P by linarith only [hx.2]); linarith only [this]
    have h5 := hH5 x hx0 hηZ
    have hh1 := hh_pos_le (etaCoord P x)
    have hNpP : Np.eval a ≤ P := hNp_P14.trans hP14_le
    refine ⟨?_, ?_⟩
    · have h1 := le_trans (le_add_of_nonneg_right (abs_nonneg _)) h5
      have hm := mul_le_mul_of_nonneg_left h1 hP0.le
      have hm' : |refFaU ν β x - P * (-deriv innerTheta (etaCoord P x))| ≤ Np.eval a := by
        rw [show refFaU ν β x - P * (-deriv innerTheta (etaCoord P x)) =
              P * (refFaU ν β x / P - (-deriv innerTheta (etaCoord P x))) by field_simp [hP0.ne'],
          abs_mul, abs_of_pos hP0]
        have er : P * (Np.eval a / P) = Np.eval a := mul_div_cancel₀ _ hP0.ne'
        linarith only [hm, er]
      have htri := abs_add_le (refFaU ν β x - P * (-deriv innerTheta (etaCoord P x))) (P * (-deriv innerTheta (etaCoord P x)))
      rw [sub_add_cancel] at htri
      have hterm : |P * (-deriv innerTheta (etaCoord P x))| ≤ P := by
        rw [abs_mul, abs_of_pos hP0, hdh, abs_of_pos hh1.1]; exact mul_le_of_le_one_right hP0.le hh1.2
      linarith only [htri, hm', hterm, hNpP]
    · have h1 := le_trans (le_add_of_nonneg_left (abs_nonneg _)) h5
      have hm := mul_le_mul_of_nonneg_left h1 hP0.le
      have hm' : |refFaV ν β x - P * deriv innerTheta (etaCoord P x)| ≤ Np.eval a := by
        rw [show refFaV ν β x - P * deriv innerTheta (etaCoord P x) =
              P * (refFaV ν β x / P - deriv innerTheta (etaCoord P x)) by field_simp [hP0.ne'],
          abs_mul, abs_of_pos hP0]
        have er : P * (Np.eval a / P) = Np.eval a := mul_div_cancel₀ _ hP0.ne'
        linarith only [hm, er]
      have htri := abs_add_le (refFaV ν β x - P * deriv innerTheta (etaCoord P x)) (P * deriv innerTheta (etaCoord P x))
      rw [sub_add_cancel] at htri
      have hd_eq : deriv innerTheta (etaCoord P x) = -√(innerF (innerTheta (etaCoord P x))) := by linarith only [hdh (etaCoord P x)]
      have hterm : |P * deriv innerTheta (etaCoord P x)| ≤ P := by
        rw [hd_eq, abs_mul, abs_of_pos hP0, abs_neg, abs_of_pos hh1.1]; exact mul_le_of_le_one_right hP0.le hh1.2
      linarith only [htri, hm', hterm, hNpP]
  obtain ⟨hY0_chi, hY0_Fa, hprep1, hprep2⟩ := pinned_y0_prep_bounds (ϖj := ϖj) (Np1_val := Np1_poly.eval a)
    ha50 hP1e8 hCH (by linarith only [C.hH])
    (by linarith only [C.hJsp]) C.hM_pos hM_le_K hK_ge_20 hKin_le_K hch hCf hcf (Np.eval_pos ha0.le)
    hϖj_ge1 hϖj_le_P hA0_nn hcj_pos hA0_4P (Cstrip_poly.eval_nonneg ha0.le) (NX_poly.eval_nonneg ha0.le)
    (ND_poly.eval_nonneg ha0.le) hlogP10 hlogPa hηh_logP hxc_pos hxc_le1 hxK_1
    ((cutPoint_mono hP1 (by linarith only [hK_ge_20])).trans hxK32_2) hxKin_1
    ((hKstar_cf.trans hKstar_Kin).trans hKin_le_K) hCη_P14 hch_P14 hNp_P14 hPa3 h1M_dom hH1_hi hgw_xc
    hcold_E_small hNY0_eval hNFa_eval (by linarith only [hNp1_eval]) hNp2_eval
    hEc (continuousOn_id.mul hf'c).neg hEf_pos hE_global
    (fun x hx => (hEf_hot_K x hx).trans (Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hHt])))
    (fun x hx hη hx2 => (hH3a x hx hη hx2).2)
    (fun x hx => ⟨(hH3b x hx).1, (hH3b x hx).2.2⟩) hH4 hH9_Fa hFa_strip
    (fun x hx => (hhot_base x ((cutPoint_mono hP1 (by linarith only [hK_ge_20])).trans hx)).1)
    hu_d hv_d pu pE hx2_up hdil_up hchi_strip
    (fun x hx => (hcold_all x hx).2.2.1) hA0_strip
    (fun x hx => (hK_u x hx).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hHt])) hA0_nn)
      (by linarith only [hxK_1, hx])))
    hhot_v_12 (fun x hx => (hcold_all x hx).2.2.2) hstrip_deriv hK_xu1 hK_v1 hKin_u hKin_xu1
  -- Step 6: `(uc8:rj)` augmented eigenvector and biorthogonal row bounds
  -- Step 6: `(uc8:rj)` augmented eigenvector and biorthogonal row bounds
  set nPhi := S.augYNormWithDeriv C.M (S.PhiAug j) (((S.eig j * S.kMode j : ℝ) : ℂ))
  obtain ⟨hnPhi_lo, hnPhi_up, hrj_up⟩ := pinned_step6_rj PF hβ (j := j) (Np := Np) (Nfive := Nfive)
    (Nlo_poly := Nlo_poly) (NY0_poly := NY0_poly) (NFa_poly := NFa_poly) (NPhi_poly := NPhi_poly)
    (C := C) (ϖj := ϖj) ha50 hP1e8 h3a_1 hlam_lo hlam_hi hϖj_ge1 hcj_pos hRiesz_j hf'c hw'c
    hH9_Fa hNPhi_eq hx2_lo hY0_chi hY0_Fa
  refine ⟨hcj_ne, hpin1_strip,
    hY0_chi.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNY0_le (by linarith only [hϖj_ge1])) hcj_pos.le),
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (inv_anti₀ (Nlo_poly.eval_pos ha0.le) hNlo_le) (Real.sqrt_nonneg P)) hcj_pos.le).trans hx2_lo,
    hx2_up.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNX_le (Real.sqrt_nonneg P)) hcj_pos.le),
    hdil_up.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hND_le hP0.le) hcj_pos.le),
    hprep1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNp1_le hP0.le) hcj_pos.le),
    hprep2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNp2_le (sq_nonneg P)) hcj_pos.le),
    fun x hx hηZ => ?_,
    hnPhi_lo,
    hnPhi_up.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNPhi_le (by linarith only [hϖj_ge1])) ha0.le) hcj_pos.le),
    hrj_up.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNrj_le (by linarith only [hϖj_ge1])) ha0.le) (Real.sqrt_nonneg P))⟩
  have hxZ_le : xZ ≤ x := by
    unfold xZ cutPoint; unfold etaCoord at hηZ
    have := (div_le_iff₀ hP0).mpr (show C.K * Real.log P - innerC0 ≤ (x - 1) * P by linarith only [hηZ])
    linarith only [this]
  have hx1 : 1 ≤ x := hxK_1.trans hxZ_le
  refine ⟨?_, ?_, ?_⟩
  · rw [hdu]
    have hu := hK_u x hxZ_le; have hxu := hK_xu1 x hxZ_le
    have hP_le : (P ^ (-(Htarget + 5)) + P ^ (-(Htarget + 2))) * (4 * P) ≤ P ^ (1 - C.H) := by
      have h1 : P ^ (-(Htarget + 5)) ≤ P ^ (-(Htarget + 2)) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hHt])
      have h2 : 8 * P ^ (-(Htarget + 2)) * P ≤ P ^ (1 - C.H) := by
        rw [show 8 * P ^ (-(Htarget + 2)) * P = 8 * (P ^ (-(Htarget + 2)) * P ^ (1 : ℝ)) by rw [Real.rpow_one]; ring,
          ← Real.rpow_add hP0, show -(Htarget + 2) + 1 = (1 - Htarget) + (-2 : ℝ) by ring, Real.rpow_add hP0]
        have h8 : 8 * P ^ (-2 : ℝ) ≤ 1 := by
          rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hP0.le, Real.rpow_natCast,
            show 8 * (P ^ 2)⁻¹ = 8 / P ^ 2 by ring, div_le_one (pow_pos hP0 2)]
          nlinarith only [hP1e8]
        have h3 : P ^ (1 - Htarget) ≤ P ^ (1 - C.H) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hCH])
        have hpos := Real.rpow_nonneg hP0.le (1 - Htarget)
        nlinarith only [h8, h3, hpos]
      nlinarith only [h1, h2, hP0]
    have hsum : (P ^ (-(Htarget + 5)) + P ^ (-(Htarget + 2))) * A0 ≤ P ^ (1 - C.H) * |cj| := by
      have h1 := mul_le_mul_of_nonneg_left hA0_4P (by positivity : 0 ≤ P ^ (-(Htarget + 5)) + P ^ (-(Htarget + 2)))
      have h2 := mul_le_mul_of_nonneg_right hP_le hcj_pos.le
      linarith only [h1, h2]
    have h3 := mul_le_mul_of_nonneg_right hsum (by linarith only [hx1] : 0 ≤ 1 + x)
    linarith only [hu, hxu, h3]
  · rw [hdv]
    have hv1 := hK_v1 x hxZ_le
    have h1 : 50 * A0 ≤ Ntot.eval a * P * |cj| := by
      have h1a := mul_le_mul_of_nonneg_left hA0_4P (by norm_num : (0 : ℝ) ≤ 50)
      have h1b := mul_le_mul_of_nonneg_right h200_le (show 0 ≤ P * |cj| by positivity)
      linarith only [h1a, h1b]
    exact hv1.trans (mul_le_mul_of_nonneg_right h1 (by linarith only [hx1]))
  · exact (hhot_v_sharp x hxZ_le).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCD16_le (by linarith only [hϖj_ge1])) hcj_pos.le) (by linarith only [hx1]))

end ThermoBlowup.Dyn.VIIB

