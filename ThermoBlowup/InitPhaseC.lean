import ThermoBlowup.InitPhaseB

/-!
# Proposition `rc9:initialstate`: the arithmetic of the seven terms of `𝔥⁰`
-/

open Set Filter Topology MeasureTheory
open scoped Real

namespace ThermoBlowup.Datum

open ThermoBlowup.Dyn ThermoBlowup.DynCold ThermoBlowup.ChartC1 ThermoBlowup.Terminal ThermoBlowup.Dyn.Final
open ThermoBlowup.Exact

/-- The bookkeeping of the seven terms of `𝔥⁰`. -/
lemma rhs_arith {m P Pi sP Δ Bi μ e ε a b cw lw qw ca la qa s1 s2 s4 s5 s6 s7 : ℝ} (hm : 1 ≤ m) (hP : 1 ≤ P)
    (hPi : P * Pi = 1) (hPi0 : 0 ≤ Pi) (hPi1 : Pi ≤ 1) (hsP0 : 0 ≤ sP) (hsP : sP ≤ P) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1)
    (hBi0 : 0 ≤ Bi) (hBi1 : Bi ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (he0 : 0 ≤ e) (he : e ≤ 32 * m * Bi) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 32 * m * Bi + 8 * μ) (ha0 : 0 ≤ a) (ha : a ≤ m) (hb : |b| ≤ m * Δ) (hcw : |cw| ≤ m * Pi) (hlw : |lw| ≤ m)
    (hqw : |qw| ≤ 1) (hca : |ca| ≤ m * Pi) (hla : |la| ≤ 3 * μ) (hqa : |qa| ≤ 2 * P * Δ + 1)
    (h1 : |s1| ≤ m * Pi * (m * sP * Δ + Pi)) (h2 : |s2| ≤ m * Pi * Pi)
    (h4 : |s4| ≤ m * Pi * (m * P * (Δ ^ 2 + Bi) + Pi + Pi + (e * (m * P) + e * (m * P) + ε * (m * P)) +
      μ * (m * P * Δ + Pi) + 2 * μ * (m * Δ) * (m * P)))
    (h5 : |s5| ≤ m * Pi * (m * P)) (h6 : |s6| ≤ m * Pi * (m * P)) (h7 : |s7| ≤ m * (m * P * Δ + Pi + m * Δ * (m * P))) :
    |0 + cw * (lw + ε) * qw + ca * (la + ε) * qa + 2 * a * b * (s1 - s2) + s4 + b * e * s5 - b * ε * s6 + e * s7| ≤
      300 * m ^ 4 * (Δ ^ 2 + Bi + μ + Pi + P * Bi * Δ) := by
  have hm0 : 0 ≤ m := by linarith
  have m2 : m ≤ m ^ 2 := le_self_pow₀ hm (by norm_num)
  have m3 : m ^ 2 ≤ m ^ 3 := pow_le_pow_right₀ hm (by norm_num)
  have m4 : m ^ 3 ≤ m ^ 4 := pow_le_pow_right₀ hm (by norm_num)
  have hD2 : 0 ≤ Δ ^ 2 := sq_nonneg Δ
  have hP0 : 0 ≤ P := by linarith
  have hPBD : 0 ≤ P * Bi * Δ := by positivity
  have hsPi : sP * Pi ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hsP hPi0
    linarith
  have hε41 : ε ≤ 40 * m := by
    have h8 : 32 * m * Bi ≤ 32 * m := mul_le_of_le_one_right (by positivity) hBi1
    linarith
  -- term 1
  have t1 : |cw * (lw + ε) * qw| ≤ 41 * m ^ 4 * Pi := by
    rw [abs_mul, abs_mul]
    have k1 : |lw + ε| ≤ 41 * m := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg hε0]; linarith
    calc |cw| * |lw + ε| * |qw| ≤ m * Pi * (41 * m) * 1 := by gcongr
      _ = 41 * m ^ 2 * Pi := by ring
      _ ≤ 41 * m ^ 4 * Pi := by gcongr; linarith
  -- term 2
  have t2 : |ca * (la + ε) * qa| ≤ 96 * m ^ 4 * (μ + Bi) := by
    rw [abs_mul, abs_mul]
    have k1 : |la + ε| ≤ 32 * m * (μ + Bi) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg hε0]
      have : 11 * μ ≤ 32 * m * μ := by nlinarith
      linarith
    have k2 : Pi * (2 * P * Δ + 1) ≤ 3 := by
      have e1 : Pi * (2 * P * Δ + 1) = 2 * (P * Pi) * Δ + Pi := by ring
      rw [e1, hPi]; linarith
    have hk : 0 ≤ 32 * m * (μ + Bi) := by positivity
    calc |ca| * |la + ε| * |qa| ≤ m * Pi * (32 * m * (μ + Bi)) * (2 * P * Δ + 1) := by gcongr
      _ = m * (32 * m * (μ + Bi)) * (Pi * (2 * P * Δ + 1)) := by ring
      _ ≤ m * (32 * m * (μ + Bi)) * 3 := by gcongr
      _ = 96 * m ^ 2 * (μ + Bi) := by ring
      _ ≤ 96 * m ^ 4 * (μ + Bi) := by gcongr; linarith
  -- term 3
  have t3 : |2 * a * b * (s1 - s2)| ≤ 2 * m ^ 4 * Δ ^ 2 + 4 * m ^ 4 * Pi := by
    rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg ha0]
    have k1 : |s1 - s2| ≤ m ^ 2 * Δ + 2 * m * Pi := by
      refine (abs_sub _ _).trans ?_
      have k2 : m * Pi * (m * sP * Δ + Pi) = m ^ 2 * (sP * Pi) * Δ + m * Pi * Pi := by ring
      have k3 : m ^ 2 * (sP * Pi) * Δ ≤ m ^ 2 * 1 * Δ := by gcongr
      have k4 : m * Pi * Pi ≤ m * Pi := mul_le_of_le_one_right (by positivity) hPi1
      linarith
    calc 2 * a * |b| * |s1 - s2| ≤ 2 * m * (m * Δ) * (m ^ 2 * Δ + 2 * m * Pi) := by gcongr
      _ = 2 * m ^ 4 * Δ ^ 2 + 4 * m ^ 3 * (Δ * Pi) := by ring
      _ ≤ 2 * m ^ 4 * Δ ^ 2 + 4 * m ^ 4 * (1 * Pi) := by gcongr
      _ = _ := by ring
  -- term 4
  have t4 : |s4| ≤ m ^ 4 * Δ ^ 2 + 97 * m ^ 4 * Bi + 2 * m ^ 4 * Pi + 12 * m ^ 4 * μ := by
    refine h4.trans ?_
    have e1 : m * Pi * (m * P * (Δ ^ 2 + Bi) + Pi + Pi + (e * (m * P) + e * (m * P) + ε * (m * P)) +
        μ * (m * P * Δ + Pi) + 2 * μ * (m * Δ) * (m * P)) =
        m ^ 2 * (P * Pi) * (Δ ^ 2 + Bi) + 2 * m * (Pi * Pi) + 2 * m ^ 2 * (P * Pi) * e + m ^ 2 * (P * Pi) * ε +
        m ^ 2 * (P * Pi) * (μ * Δ) + m * μ * (Pi * Pi) + 2 * m ^ 3 * (P * Pi) * (μ * Δ) := by ring
    rw [e1, hPi]
    have k1 : Pi * Pi ≤ Pi := mul_le_of_le_one_right hPi0 hPi1
    have k2 : Pi * Pi ≤ 1 := k1.trans hPi1
    have k3 : μ * Δ ≤ μ := mul_le_of_le_one_right hμ0 hΔ1
    have g1 : m ^ 2 * 1 * (Δ ^ 2 + Bi) ≤ m ^ 4 * Δ ^ 2 + m ^ 4 * Bi := by
      have : m ^ 2 * (Δ ^ 2 + Bi) ≤ m ^ 4 * (Δ ^ 2 + Bi) := by gcongr; linarith
      linarith
    have g2 : 2 * m * (Pi * Pi) ≤ 2 * m ^ 4 * Pi := by
      calc 2 * m * (Pi * Pi) ≤ 2 * m * Pi := by gcongr
        _ ≤ 2 * m ^ 4 * Pi := by gcongr; linarith
    have g3 : 2 * m ^ 2 * 1 * e ≤ 64 * m ^ 4 * Bi := by
      calc 2 * m ^ 2 * 1 * e ≤ 2 * m ^ 2 * 1 * (32 * m * Bi) := by gcongr
        _ = 64 * m ^ 3 * Bi := by ring
        _ ≤ _ := by gcongr
    have g4 : m ^ 2 * 1 * ε ≤ 32 * m ^ 4 * Bi + 8 * m ^ 4 * μ := by
      calc m ^ 2 * 1 * ε ≤ m ^ 2 * 1 * (32 * m * Bi + 8 * μ) := by gcongr
        _ = 32 * m ^ 3 * Bi + 8 * m ^ 2 * μ := by ring
        _ ≤ _ := by gcongr; linarith
    have g5 : m ^ 2 * 1 * (μ * Δ) ≤ m ^ 4 * μ := by
      calc m ^ 2 * 1 * (μ * Δ) ≤ m ^ 2 * 1 * μ := by gcongr
        _ = m ^ 2 * μ := by ring
        _ ≤ _ := by gcongr; linarith
    have g6 : m * μ * (Pi * Pi) ≤ m ^ 4 * μ := by
      calc m * μ * (Pi * Pi) ≤ m * μ * 1 := by gcongr
        _ = m * μ := by ring
        _ ≤ _ := by gcongr; linarith
    have g7 : 2 * m ^ 3 * 1 * (μ * Δ) ≤ 2 * m ^ 4 * μ := by
      calc 2 * m ^ 3 * 1 * (μ * Δ) ≤ 2 * m ^ 3 * 1 * μ := by gcongr
        _ = 2 * m ^ 3 * μ := by ring
        _ ≤ _ := by gcongr
    linarith
  have hmm : m * Pi * (m * P) = m ^ 2 := by
    calc m * Pi * (m * P) = m ^ 2 * (P * Pi) := by ring
      _ = m ^ 2 := by rw [hPi, mul_one]
  rw [hmm] at h5 h6
  -- term 5
  have t5 : |b * e * s5| ≤ 32 * m ^ 4 * Bi := by
    rw [abs_mul, abs_mul, abs_of_nonneg he0]
    calc |b| * e * |s5| ≤ m * Δ * (32 * m * Bi) * m ^ 2 := by gcongr
      _ = 32 * m ^ 4 * Bi * Δ := by ring
      _ ≤ 32 * m ^ 4 * Bi * 1 := by gcongr
      _ = _ := mul_one _
  -- term 6
  have t6 : |b * ε * s6| ≤ 32 * m ^ 4 * Bi + 8 * m ^ 4 * μ := by
    rw [abs_mul, abs_mul, abs_of_nonneg hε0]
    calc |b| * ε * |s6| ≤ m * Δ * (32 * m * Bi + 8 * μ) * m ^ 2 := by gcongr
      _ = (32 * m ^ 4 * Bi + 8 * m ^ 3 * μ) * Δ := by ring
      _ ≤ (32 * m ^ 4 * Bi + 8 * m ^ 3 * μ) * 1 := by gcongr
      _ = 32 * m ^ 4 * Bi + 8 * m ^ 3 * μ := mul_one _
      _ ≤ _ := by gcongr
  -- term 7
  have t7 : |e * s7| ≤ 64 * m ^ 4 * (P * Bi * Δ) + 32 * m ^ 4 * Bi := by
    rw [abs_mul, abs_of_nonneg he0]
    calc e * |s7| ≤ 32 * m * Bi * (m * (m * P * Δ + Pi + m * Δ * (m * P))) := by gcongr
      _ = 32 * m ^ 3 * (P * Bi * Δ) + 32 * m ^ 2 * (Bi * Pi) + 32 * m ^ 4 * (P * Bi * Δ) := by ring
      _ ≤ 32 * m ^ 4 * (P * Bi * Δ) + 32 * m ^ 4 * (Bi * 1) + 32 * m ^ 4 * (P * Bi * Δ) := by gcongr; linarith
      _ = _ := by ring
  have hm40 : 0 ≤ m ^ 4 := by positivity
  have e0 : 0 + cw * (lw + ε) * qw + ca * (la + ε) * qa + 2 * a * b * (s1 - s2) + s4 + b * e * s5 - b * ε * s6 + e * s7 =
      cw * (lw + ε) * qw + (ca * (la + ε) * qa + (2 * a * b * (s1 - s2) + (s4 + (b * e * s5 + (-(b * ε * s6) + e * s7))))) := by
    ring
  rw [e0]
  have r1 := abs_add_le (cw * (lw + ε) * qw) (ca * (la + ε) * qa + (2 * a * b * (s1 - s2) + (s4 + (b * e * s5 +
    (-(b * ε * s6) + e * s7)))))
  have r2 := abs_add_le (ca * (la + ε) * qa) (2 * a * b * (s1 - s2) + (s4 + (b * e * s5 + (-(b * ε * s6) + e * s7))))
  have r3 := abs_add_le (2 * a * b * (s1 - s2)) (s4 + (b * e * s5 + (-(b * ε * s6) + e * s7)))
  have r4 := abs_add_le s4 (b * e * s5 + (-(b * ε * s6) + e * s7))
  have r5 := abs_add_le (b * e * s5) (-(b * ε * s6) + e * s7)
  have r6 := abs_add_le (-(b * ε * s6)) (e * s7)
  rw [abs_neg] at r6
  have q1 := mul_nonneg hm40 hD2
  have q2 := mul_nonneg hm40 hBi0
  have q3 := mul_nonneg hm40 hμ0
  have q4 := mul_nonneg hm40 hPi0
  have q5 := mul_nonneg hm40 hPBD
  have e9 : 300 * m ^ 4 * (Δ ^ 2 + Bi + μ + Pi + P * Bi * Δ) = 300 * (m ^ 4 * Δ ^ 2) + 300 * (m ^ 4 * Bi) +
      300 * (m ^ 4 * μ) + 300 * (m ^ 4 * Pi) + 300 * (m ^ 4 * (P * Bi * Δ)) := by ring
  rw [e9]
  linarith

end ThermoBlowup.Datum
