/-
Copyright (c) 2026. All rights reserved.

Lemma `directv4:lem:alpha` at a general strip width, before the absorption: for the actual row,
`|νPm(1)A/2 + λ∫_0^∞mψ_v| ≤ νPm(1)[Q₁ + |A|δ_E + Q₂] + S̄_c + S̄_h` (the identity `(G2)` split into the
cold, strip and hot parts, with the strip part `∫_I mEfς = νPm(1)[-A/2 + O(·)]`).
-/
import ThermoBlowup.ActualB9M

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

variable {Mc : ℝ}

section AlphaPre

variable {a ν lam μ P Cq : ℝ} {E F f f' u u' v v' : ℝ → ℝ}

set_option maxHeartbeats 4000000 in
/-- **Lemma `directv4:lem:alpha` for the actual row**: with `A = Γ₁(20)` (the paper's `Lα`) and
`|s - Aϑ'| ≤ K₁(1 + η²)T` on the strip, `|s| ≤ Σ` there and `|ς| ≤ A₊ + K_h(1 + ξ)⁵` on
`[ξ₊, ∞)`, the split of `(G2)` gives
`|A| ≤ 4(6a(Z + |c₀|)Σ/P + 2(1 + Z²)K₁T) + 4(|λ|(1 + N²) + S_c + S_h)/(νPm(1))`. -/
theorem actual_alpha_preM (R : RowODE a ν lam μ E F u u' v v')
    (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f') (G : RowGrowth a ν u u' v v') {Np : ℝ}
    (hu : IntegrableOn (fun x => gw a x * u x ^ 2) (Ioi 0))
    (hu2 : ∫ x in Ioi 0, gw a x * u x ^ 2 ≤ Np ^ 2)
    (hv : IntegrableOn (fun x => gw a x * v x ^ 2) (Ioi 0))
    (hv2 : ∫ x in Ioi 0, gw a x * v x ^ 2 ≤ Np ^ 2)
    {A K₁ T Sg Ap Kh : ℝ} (hK₁ : 0 ≤ K₁) (hT : 0 ≤ T) (hAp : 0 ≤ Ap) (hKh : 0 ≤ Kh)
    (hZ20 : 20 ≤ Mc * log P)
    (hsv : ∀ η ∈ Icc (-(Mc * log P)) (Mc * log P),
      |stripS ν u v P η - A * fundY1 η| ≤ K₁ * (1 + η ^ 2) * T)
    (hSg : ∀ η ∈ Icc (-(Mc * log P)) (Mc * log P), |stripS ν u v P η| ≤ Sg)
    (hhot : ∀ x ≥ stripX P (Mc * log P), |-u x + ν⁻¹ * v x| ≤ Ap + Kh * (1 + x) ^ 5)
    (hc : 2 * (Mc * log P) * (Cq * a ^ 6 / P * (1 + Mc * log P) *
      (1 / 2 + (6 + |innerC0| + Mc * log P) + Cq * a ^ 6 / P * (1 + Mc * log P))) ≤ 1 / 16)
    (hCV : (Cplus + 2 * (6 + |innerC0|) * exp (-innerC0)) * exp (-(Mc * log P / √2)) ≤ 1 / 16)
    (hPZ2 : a * ((Mc * log P + |innerC0|) / P) ≤ 2 / 3) :
    |ν * P * gw a 1 * A / 2 + lam * ∫ x in Ioi 0, gw a x * v x| ≤
      ν * P * (gw a 1 * (3 * a * ((Mc * log P + |innerC0|) / P) * (2 * Sg) +
        (|A| * (2 * (Mc * log P) * (Cq * a ^ 6 / P * (1 + Mc * log P) *
          (1 / 2 + (6 + |innerC0| + Mc * log P) + Cq * a ^ 6 / P * (1 + Mc * log P))) +
          (Cplus + 2 * (6 + |innerC0|) * exp (-innerC0)) * exp (-(Mc * log P / √2))) +
          2 * (1 + (Mc * log P) ^ 2) * K₁ * T))) +
      Cq * P ^ 2 * exp (-(Mc * log P)) * P * (1 + ν⁻¹) * (1 + Np ^ 2) +
      (gw a 1 * (Ap + 3 ^ 5 * Kh) *
          (575 * ν * P * exp (-((innerC0 + P * (stripX P (Mc * log P) - 1) - 20) / 50))) +
        exp (-(P / 50)) * (Ap + Kh) * ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x) := by
  have hMcpos : 0 < Mc := by linarith [H.hMc]
  have hZnn : 0 ≤ Mc * log P := mul_nonneg hMcpos.le (Real.log_nonneg (by linarith [P_large H.ha H.hPa.1]))
  have hZ20M : 100 ≤ Mc * log P := H.cut_ge
  have hν0 : 0 < ν := by linarith [H.hν1]
  have ha2 : 2 ≤ a := by linarith [H.ha]
  have ha0 : 0 < a := by linarith
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have hlogP : 0 ≤ log P := Real.log_nonneg (by linarith)
  have hZP := H.hcut
  have hcb := innerC0_bounds
  set Z := Mc * log P with hZ
  have hZ0 : 0 ≤ Z := by positivity
  have hZZ : -Z ≤ Z := by linarith
  set ξm := stripX P (-Z) with hξm
  set ξp := stripX P Z with hξp
  have hξm0 : 0 ≤ ξm := xi_nonneg_of_cutM (by linarith [hPl]) H.hcut (by rw [abs_neg, abs_of_nonneg hZ0]; linarith)
  have hξmp : ξm ≤ ξp := by
    rw [hξm, hξp]; unfold stripX
    have : (-Z - innerC0) / P ≤ (Z - innerC0) / P := div_le_div_of_nonneg_right (by linarith) hP0.le
    linarith
  -- the global identity and the split
  have hG2 := actual_G2M (Mc := Mc) R H G
  obtain ⟨hI1, hI2⟩ := row_flux_integrableM (Mc := Mc) R H G
  set g : ℝ → ℝ := fun x => gw a x * (F x * (-u x + ν⁻¹ * v x)) with hg
  have hsplit1 := intervalIntegral.integral_interval_add_Ioi hI2
    (hI2.mono_set (Ioi_subset_Ioi hξm0) : IntegrableOn g (Ioi ξm))
  have hsplit2 := intervalIntegral.integral_interval_add_Ioi
    (hI2.mono_set (Ioi_subset_Ioi hξm0) : IntegrableOn g (Ioi ξm))
    (hI2.mono_set (Ioi_subset_Ioi (hξm0.trans hξmp)) : IntegrableOn g (Ioi ξp))
  -- the cold and hot parts
  have hcold := alpha_cold_partM (Mc := Mc) R H hu hu2 hv hv2
  have hhotp := alpha_hot_partM (Mc := Mc) R H G hAp hKh hZ20 hZP hhot
  -- the strip part: change of variables
  set w : ℝ → ℝ := fun η => F (stripX P η) / (ν * P ^ 2) with hw
  have hwc := fun η (hη : η ∈ Icc (-Z) Z) => strip_w_closeM (Mc := Mc) H hη
  set c := Cq * a ^ 6 / P * (1 + Z) * (1 / 2 + (6 + |innerC0| + Z) + Cq * a ^ 6 / P * (1 + Z))
    with hcdef
  have hcv := strip_change_of_variables (c := innerC0) (Z := Z) hP0.ne' g
  have hxI : ∀ η ∈ Icc (-Z) Z, 0 ≤ stripX P η := fun η hη =>
    xi_nonneg_of_cutM (by linarith [hPl]) H.hcut (by have := abs_le.mpr ⟨hη.1, hη.2⟩; linarith)
  have hgx : ∀ η ∈ Icc (-Z) Z, g (1 + (η - innerC0) / P) =
      ν * P ^ 2 * (gw a (1 + (η - innerC0) / P) * (w η * stripS ν u v P η)) := by
    intro η hη
    simp only [hg, hw, stripS, stripX]
    field_simp
  have hwI : IntervalIntegrable w volume (-Z) Z := by
    refine ContinuousOn.intervalIntegrable_of_Icc hZZ ?_
    exact (H.hFc.comp (by unfold stripX; fun_prop) fun η hη => mem_Ici.mpr (hxI η hη)).div_const _
  have hsc : ContinuousOn (stripS ν u v P) (uIcc (-Z) Z) := by
    rw [uIcc_of_le hZZ]
    unfold stripS
    have h1 : ContinuousOn (fun η => stripX P η) (Icc (-Z) Z) := by unfold stripX; fun_prop
    exact (R.cu.comp h1 fun η hη => mem_Ici.mpr (hxI η hη)).neg.add
      (continuousOn_const.mul (R.cv.comp h1 fun η hη => mem_Ici.mpr (hxI η hη)))
  have hqI := integral_innerQ_theta.1
  have hqθ0 : ∀ η, 0 ≤ innerQ η * innerTheta η := fun η => by
    have := innerTheta_pos η; unfold innerQ; positivity
  have hqZ : ∫ η in (-Z)..Z, innerQ η * innerTheta η ≤ 1 := by
    rw [intervalIntegral.integral_of_le hZZ, ← integral_innerQ_theta.2]
    exact setIntegral_le_integral hqI (Filter.Eventually.of_forall hqθ0)
  have hc0 : 0 ≤ c := le_trans (abs_nonneg _) (hwc 0 ⟨by linarith, hZ0⟩).2
  have hfy1' : ∀ η, fundY1' η = innerQ η * innerTheta η := fun η => by
    unfold fundY1' innerQ; ring
  -- `δ`
  have hy1I : IntervalIntegrable (fun η => fundY1' η * fundY1 η) volume (-Z) Z :=
    (continuous_fundY1'.mul continuous_fundY1).intervalIntegrable _ _
  have hwy1 : IntervalIntegrable (fun η => w η * fundY1 η) volume (-Z) Z :=
    hwI.mul_continuousOn continuous_fundY1.continuousOn
  have hδ : |(∫ η in (-Z)..Z, w η * fundY1 η) - ∫ η in (-Z)..Z, fundY1' η * fundY1 η| ≤
      2 * Z * c := by
    rw [← intervalIntegral.integral_sub hwy1 hy1I]
    calc _ ≤ ∫ η in (-Z)..Z, |w η * fundY1 η - fundY1' η * fundY1 η| :=
          intervalIntegral.abs_integral_le_integral_abs hZZ
      _ ≤ ∫ η in (-Z)..Z, c := by
          refine intervalIntegral.integral_mono_on hZZ (hwy1.sub hy1I).abs
            intervalIntegrable_const fun η hη => ?_
          rw [← sub_mul, abs_mul, hfy1']
          exact mul_le_of_le_one_right (abs_nonneg _) (abs_fundY1_le_one η) |>.trans (hwc η hη).2
      _ = 2 * Z * c := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have h2Zc : 2 * Z * c ≤ 1 / 16 := hc
  -- `C_w` and `Σ'`
  have hwle : ∀ η ∈ Icc (-Z) Z, |w η| ≤ innerQ η * innerTheta η + c := fun η hη => by
    rw [abs_of_nonneg (hwc η hη).1]
    have := (abs_le.mp (hwc η hη).2).2
    linarith
  have hqc : IntervalIntegrable (fun η => innerQ η * innerTheta η + c) volume (-Z) Z :=
    hqI.intervalIntegrable.add intervalIntegrable_const
  have hqcint : ∫ η in (-Z)..Z, (innerQ η * innerTheta η + c) ≤ 2 := by
    rw [intervalIntegral.integral_add hqI.intervalIntegrable intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    have : (Z - -Z) * c = 2 * Z * c := by ring
    linarith
  have hCw : ∫ η in (-Z)..Z, |w η| * (1 + η ^ 2) ≤ 2 * (1 + Z ^ 2) := by
    calc _ ≤ ∫ η in (-Z)..Z, (innerQ η * innerTheta η + c) * (1 + Z ^ 2) := by
          refine intervalIntegral.integral_mono_on hZZ (hwI.abs.mul_continuousOn (by fun_prop))
            (hqc.mul_const _) fun η hη => ?_
          have h1 : 1 + η ^ 2 ≤ 1 + Z ^ 2 := by nlinarith [hη.1, hη.2]
          exact mul_le_mul (hwle η hη) h1 (by positivity) (by linarith [hqθ0 η])
      _ = (∫ η in (-Z)..Z, (innerQ η * innerTheta η + c)) * (1 + Z ^ 2) :=
          intervalIntegral.integral_mul_const _ _
      _ ≤ 2 * (1 + Z ^ 2) := mul_le_mul_of_nonneg_right hqcint (by positivity)
  have hSg0 : 0 ≤ Sg := le_trans (abs_nonneg _) (hSg 0 ⟨by linarith, hZ0⟩)
  have hSg' : ∫ η in (-Z)..Z, |w η| * |stripS ν u v P η| ≤ 2 * Sg := by
    calc _ ≤ ∫ η in (-Z)..Z, (innerQ η * innerTheta η + c) * Sg := by
          refine intervalIntegral.integral_mono_on hZZ (hwI.abs.mul_continuousOn hsc.abs)
            (hqc.mul_const _) fun η hη => ?_
          exact mul_le_mul (hwle η hη) (hSg η hη) (abs_nonneg _) (by linarith [hqθ0 η])
      _ = (∫ η in (-Z)..Z, (innerQ η * innerTheta η + c)) * Sg :=
          intervalIntegral.integral_mul_const _ _
      _ ≤ 2 * Sg := mul_le_mul_of_nonneg_right hqcint hSg0
  have hs1 : (Z + |innerC0|) / P ≤ 1 := by
    have habs : |innerC0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hcb.1], by linarith [hcb.2]⟩
    rw [div_le_one hP0]; linarith
  have hstrip := alpha_strip_part (w := w) (ς := stripS ν u v P) (A := A) (K := K₁) (T := T)
    (δ := 2 * Z * c) (Cw := 2 * (1 + Z ^ 2)) (a := a) (P := P) (c := innerC0) (Sg := 2 * Sg)
    hZ0 hK₁ hT ha0.le hP0 hs1 hPZ2 hwI hsc hδ hCw (fun η hη => hsv η hη) hSg'
  -- the strip integral
  set JI := ∫ η in (-Z)..Z, gw a (1 + (η - innerC0) / P) * (w η * stripS ν u v P η) with hJI
  have hcv' : ∫ η in (-Z)..Z, g (1 + (η - innerC0) / P) = ν * P ^ 2 * JI := by
    rw [hJI, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun η hη => hgx η (by rwa [uIcc_of_le hZZ] at hη)
  have hmid : ∫ x in ξm..ξp, g x = ν * P * JI := by
    have h := hcv.symm.trans hcv'
    have e : ∫ x in ξm..ξp, g x =
        ∫ ξ in (1 + (-Z - innerC0) / P)..(1 + (Z - innerC0) / P), g ξ := rfl
    rw [e]
    exact mul_left_cancel₀ hP0.ne' (h.trans (by ring))
  have hsum : (∫ x in (0 : ℝ)..ξm, g x) + ν * P * JI + (∫ x in Ioi ξp, g x) =
      lam * ∫ x in Ioi 0, gw a x * v x := by
    rw [← hmid, ← hG2, ← hsplit1, ← hsplit2]; ring
  -- the relation before the absorption
  have hm1 := gw_pos a 1
  have hνP : 0 < ν * P := by positivity
  set e := JI + gw a 1 * A / 2 with he
  have hJI : JI = -(gw a 1 * A / 2) + e := by rw [he]; ring
  have hrel : ν * P * gw a 1 * A / 2 + lam * ∫ x in Ioi 0, gw a x * v x =
      ν * P * e + (∫ x in (0 : ℝ)..ξm, g x) + (∫ x in Ioi ξp, g x) := by
    rw [← hsum, hJI]; ring
  rw [hrel]
  have h1 : |ν * P * e| ≤ ν * P * (gw a 1 * (3 * a * ((Z + |innerC0|) / P) * (2 * Sg) +
      (|A| * (2 * Z * c + (Cplus + 2 * (6 + |innerC0|) * exp (-innerC0)) * exp (-(Z / √2))) +
        2 * (1 + Z ^ 2) * K₁ * T))) := by
    rw [abs_mul, abs_of_pos hνP]
    exact mul_le_mul_of_nonneg_left hstrip hνP.le
  have htri : |ν * P * e + (∫ x in (0 : ℝ)..ξm, g x) + (∫ x in Ioi ξp, g x)| ≤
      |ν * P * e| + |∫ x in (0 : ℝ)..ξm, g x| + |∫ x in Ioi ξp, g x| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [hcdef] at h1
  exact htri.trans (add_le_add (add_le_add h1 hcold) hhotp)

end AlphaPre

end ThermoBlowup
