/-
# Reference scalar validity through a fixed physical cutoff (Lemma `coldtrajv5:scalarcut`)

Equation `(coldtrajv5:refvalid)` for the constructed family, in the form of the dynamic statement
layer: for `K ∈ [K₋, K₊]`, `|h| ≤ N(a)Δ`, fixed `R_phys > 0`, `C_cut > 0`,
`λ = e^{(𝒲 − B)/2 + h}`, `Ξ = R_phys/λ`, and every sufficiently large profile,

  `y_h = w₀ − 𝒲 − 2h ≥ −B`  on  `𝒱 = {0 ≤ x ≤ C_cutΞ}`.

On `[0, 1]`, `E = e^{w₀} ≥ P_b²e^{−d}/10⁴ ≥ e^{−P_b}` and `P_b + 𝒲 + 2h ≤ 7β log β ≤ B`.
On `1 ≤ x ≤ C_cutΞ`, `E ≥ P_b²/(10⁴(1 + x)²)` and `(1 + x)λ ≤ 2C_cutR_phys`, so `E ≥ λ² =
e^{𝒲 − B + 2h}` as soon as `P_b ≥ 200C_cutR_phys`: the anchor and the phase cancel exactly.

* `coldtrajv5_scalarcut_holds` — the statement `Dyn.coldtrajv5_scalarcut_statement`.
-/
import ThermoBlowup.DynColdDepth

open Real Set Filter Topology
open ThermoBlowup.Dyn

namespace ThermoBlowup.DynCold

set_option maxHeartbeats 800000 in
/-- **Lemma `coldtrajv5:scalarcut`, equation `(coldtrajv5:refvalid)`, for the constructed
family**: the statement `coldtrajv5_scalarcut_statement` of the dynamic statement layer holds. -/
theorem coldtrajv5_scalarcut_holds {ν : ℝ} {ρ : ℕ} {Kminus Kplus : ℝ} :
    coldtrajv5_scalarcut_statement ν ρ Kminus Kplus := by
  intro hν1 hν2 hρ hp hKm hKmp M₀ Nh Rphys Ccut hR hC
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith)
  have hκ : 0 < pExp ρ - 1 := by linarith
  have hKp : 0 < Kplus := lt_of_lt_of_le hKm hKmp
  have hρK : 0 < ((ρ : ℝ) * Kplus) ^ pExp ρ := Real.rpow_pos_of_pos (mul_pos hρ0 hKp) _
  obtain ⟨βT, hT⟩ := thermal_shapes canonColdFamily
  obtain ⟨βC, hCF⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β₁, h₁⟩ := Filter.eventually_atTop.mp
    (eventually_poly_le_rpow (7 * ((ρ : ℝ) * Kplus) ^ pExp ρ) 1 hκ)
  obtain ⟨β₂, h₂⟩ := Filter.eventually_atTop.mp
    (eventually_poly_le_rpow
      ((∑ k ∈ Finset.range (Nh.deg + 1), Nh.coeff k) *
        (∑ k ∈ Finset.range (M₀.deg + 1), M₀.coeff k)) (Nh.deg + M₀.deg) hκ)
  refine ⟨max (max βT βC) (max (max β₁ β₂) (max (200 * Ccut * Rphys) 5)), ?_, ?_⟩
  · exact lt_of_lt_of_le (by norm_num)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  intro y hβ hK1 hK2 hh x hx
  -- the thresholds
  have hβT : βT ≤ y.β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβC : βC ≤ y.β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβ₁ : β₁ ≤ y.β :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hβ
  have hβ₂ : β₂ ≤ y.β :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hβ
  have hβR : 200 * Ccut * Rphys ≤ y.β :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hβ
  have hβ5 : 5 ≤ y.β :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hβ
  have hβ0 : 0 < y.β := by linarith
  -- the reference facts
  have Fc := hCF y.β hβC ν hνI
  obtain ⟨-, hsh01, hsh1⟩ := hT y.β hβT ν hνI
  have ha50 : (50000 : ℝ) ≤ famA canonK canonK' ν y.β := Fc.ha
  have ha1 : (1 : ℝ) ≤ famA canonK canonK' ν y.β := by linarith
  have ha0 : (0 : ℝ) ≤ famA canonK canonK' ν y.β := by linarith
  have halog : famA canonK canonK' ν y.β ≤ 3 * Real.log y.β := Fc.halog
  have hlog6 : (10 : ℝ) ^ 6 ≤ Real.log y.β := Fc.hlogβ
  have hlog0 : 0 < Real.log y.β := by
    have : (0 : ℝ) < 10 ^ 6 := by norm_num
    linarith
  have hPβ : y.β ≤ Pstar (famA canonK canonK' ν y.β) := Fc.hPβ
  have hPβa : Pstar (famA canonK canonK' ν y.β) ≤ 2 * y.β * famA canonK canonK' ν y.β := Fc.hPβa
  have hPb8 : (10 : ℝ) ^ 8 ≤ Pstar (famA canonK canonK' ν y.β) := Fc.hPb
  have hPb0 : 0 < Pstar (famA canonK canonK' ν y.β) := by
    have : (0 : ℝ) < 10 ^ 8 := by norm_num
    linarith
  -- `|h| ≤ 1`
  have hh1 : |y.h| ≤ 1 := by
    have hh' : |y.h| ≤ Nh.eval (famA canonK canonK' ν y.β) *
        (M₀.eval (famA canonK canonK' ν y.β) * y.β ^ (1 - pExp ρ)) := hh
    have hN := posPoly_eval_le Nh ha1
    have hM := posPoly_eval_le M₀ ha1
    have hprod : Nh.eval (famA canonK canonK' ν y.β) * M₀.eval (famA canonK canonK' ν y.β) ≤
        (∑ k ∈ Finset.range (Nh.deg + 1), Nh.coeff k) *
          (∑ k ∈ Finset.range (M₀.deg + 1), M₀.coeff k) *
          famA canonK canonK' ν y.β ^ (Nh.deg + M₀.deg) := by
      have := mul_le_mul hN hM (M₀.eval_nonneg ha0)
        (mul_nonneg (posPoly_sum_nonneg Nh) (pow_nonneg ha0 _))
      rw [pow_add]
      linarith [this]
    have h2' := h₂ y.β hβ₂ (famA canonK canonK' ν y.β) ha0 halog
    have hr0 : 0 ≤ y.β ^ (1 - pExp ρ) := Real.rpow_nonneg hβ0.le _
    have hone : y.β ^ (pExp ρ - 1) * y.β ^ (1 - pExp ρ) = 1 := by
      rw [← Real.rpow_add hβ0]
      have : pExp ρ - 1 + (1 - pExp ρ) = 0 := by ring
      rw [this, Real.rpow_zero]
    calc |y.h| ≤ Nh.eval (famA canonK canonK' ν y.β) *
          M₀.eval (famA canonK canonK' ν y.β) * y.β ^ (1 - pExp ρ) := by
          rw [mul_assoc]; exact hh'
      _ ≤ y.β ^ (pExp ρ - 1) * y.β ^ (1 - pExp ρ) :=
          mul_le_mul_of_nonneg_right (hprod.trans h2') hr0
      _ = 1 := hone
  obtain ⟨hhl, hhu⟩ := abs_le.mp hh1
  -- `𝒲 ≤ 4 log β`
  have hW : calW y.β ≤ 4 * Real.log y.β := by
    unfold calW
    have : Real.log (Real.log y.β) ≤ Real.log y.β :=
      Real.log_le_log hlog0 (Real.log_le_self hβ0.le)
    linarith
  -- `7β log β ≤ B`
  have hB : 7 * y.β * Real.log y.β ≤ chartB ρ y.β y.K := by
    have hb := (chartB_bounds hρ hβ0 hKm hK1 hK2).1
    have h1' := h₁ y.β hβ₁ (Real.log y.β) hlog0.le (by linarith)
    rw [pow_one] at h1'
    have hpow : y.β ^ pExp ρ = y.β * y.β ^ (pExp ρ - 1) := by
      have : pExp ρ = 1 + (pExp ρ - 1) := by ring
      conv_lhs => rw [this]
      rw [Real.rpow_add hβ0, Real.rpow_one]
    refine le_trans ?_ hb
    rw [le_div_iff₀ hρK, hpow]
    have := mul_le_mul_of_nonneg_left h1' hβ0.le
    linarith
  -- the profile at `x ≥ 0`
  have hwx : Dyn.profW ν y.β x =
      asmW canonK canonK' y.β ν (mZero canonK canonK' y.β ν) x := by
    show asmW canonK canonK' y.β ν (mZero canonK canonK' y.β ν) |x| = _
    rw [abs_of_nonneg hx.1]
  show -(chartB ρ y.β y.K) ≤ Dyn.profW ν y.β x - (calW y.β + 2 * y.h)
  rw [hwx]
  by_cases hx1 : x ≤ 1
  · -- the cold interval
    have hE : Pstar (famA canonK canonK' ν y.β) ^ 2 *
        Real.exp (-depth (famA canonK canonK' ν y.β) 1 x) / 10 ^ 4 ≤
        Real.exp (asmW canonK canonK' y.β ν (mZero canonK canonK' y.β ν) x) :=
      (hsh01 x ⟨hx.1, hx1⟩).1
    have hd : depth (famA canonK canonK' ν y.β) 1 x ≤ Pstar (famA canonK canonK' ν y.β) :=
      Fc.hdepth0 x ⟨hx.1, hx1⟩
    have hexp : Real.exp (-Pstar (famA canonK canonK' ν y.β)) ≤
        Real.exp (asmW canonK canonK' y.β ν (mZero canonK canonK' y.β ν) x) := by
      refine le_trans ?_ hE
      have h1 : Real.exp (-Pstar (famA canonK canonK' ν y.β)) ≤
          Real.exp (-depth (famA canonK canonK' ν y.β) 1 x) :=
        Real.exp_le_exp.mpr (by linarith)
      have h100 : (100 : ℝ) ≤ Pstar (famA canonK canonK' ν y.β) := by
        have : (100 : ℝ) ≤ 10 ^ 8 := by norm_num
        linarith
      have h2 : (10 : ℝ) ^ 4 ≤ Pstar (famA canonK canonK' ν y.β) ^ 2 := by nlinarith
      have h3 := Real.exp_pos (-depth (famA canonK canonK' ν y.β) 1 x)
      rw [le_div_iff₀ (by norm_num)]
      calc Real.exp (-Pstar (famA canonK canonK' ν y.β)) * 10 ^ 4
          ≤ Real.exp (-depth (famA canonK canonK' ν y.β) 1 x) * 10 ^ 4 :=
            mul_le_mul_of_nonneg_right h1 (by norm_num)
        _ ≤ Real.exp (-depth (famA canonK canonK' ν y.β) 1 x) *
            Pstar (famA canonK canonK' ν y.β) ^ 2 := mul_le_mul_of_nonneg_left h2 h3.le
        _ = Pstar (famA canonK canonK' ν y.β) ^ 2 *
            Real.exp (-depth (famA canonK canonK' ν y.β) 1 x) := mul_comm _ _
    have hw := Real.exp_le_exp.mp hexp
    have hPle : Pstar (famA canonK canonK' ν y.β) ≤ 6 * y.β * Real.log y.β := by
      have := mul_le_mul_of_nonneg_left halog (by positivity : (0 : ℝ) ≤ 2 * y.β)
      linarith
    have hfin : 4 * Real.log y.β + 2 ≤ y.β * Real.log y.β := by nlinarith
    linarith
  · -- beyond the cold interval
    have hx1' : 1 ≤ x := le_of_not_ge hx1
    have hE : Pstar (famA canonK canonK' ν y.β) ^ 2 / (10 ^ 4 * (1 + x) ^ 2) ≤
        Real.exp (asmW canonK canonK' y.β ν (mZero canonK canonK' y.β ν) x) := (hsh1 x hx1').1
    have hlam0 : 0 < y.lam ρ := Real.exp_pos _
    have hxΞ : x ≤ Ccut * (Rphys / y.lam ρ) := hx.2
    have hxl : x * y.lam ρ ≤ Ccut * Rphys := by
      have := mul_le_mul_of_nonneg_right hxΞ hlam0.le
      have e : Ccut * (Rphys / y.lam ρ) * y.lam ρ = Ccut * Rphys := by
        field_simp
      linarith
    have h1 : 100 * ((1 + x) * y.lam ρ) ≤ Pstar (famA canonK canonK' ν y.β) := by
      have : (1 + x) * y.lam ρ ≤ 2 * (x * y.lam ρ) := by nlinarith
      linarith
    have h1x : 0 < 1 + x := by linarith
    have hsq : y.lam ρ ^ 2 ≤ Pstar (famA canonK canonK' ν y.β) ^ 2 / (10 ^ 4 * (1 + x) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have h0 : 0 ≤ 100 * ((1 + x) * y.lam ρ) := by positivity
      have := pow_le_pow_left₀ h0 h1 2
      nlinarith
    have hlam2 : y.lam ρ ^ 2 =
        Real.exp ((calW y.β - chartB ρ y.β y.K) / 2 + y.h +
          ((calW y.β - chartB ρ y.β y.K) / 2 + y.h)) := by
      rw [sq, Real.exp_add]
      rfl
    have hle : Real.exp ((calW y.β - chartB ρ y.β y.K) / 2 + y.h +
        ((calW y.β - chartB ρ y.β y.K) / 2 + y.h)) ≤
        Real.exp (asmW canonK canonK' y.β ν (mZero canonK canonK' y.β ν) x) := by
      rw [← hlam2]; exact hsq.trans hE
    have hw := Real.exp_le_exp.mp hle
    linarith

end ThermoBlowup.DynCold
