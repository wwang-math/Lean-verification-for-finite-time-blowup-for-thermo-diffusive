import ThermoBlowup.ActualW4
import ThermoBlowup.DirectHypM
import ThermoBlowup.ActualB4M
import ThermoBlowup.ActualB5M
import ThermoBlowup.ActualB6M
import ThermoBlowup.ActualB7M
import ThermoBlowup.ActualB8M
import ThermoBlowup.ActualB9M
import ThermoBlowup.ActualB10M
import ThermoBlowup.ActualB11M
import ThermoBlowup.ActualB12M
import ThermoBlowup.ActualB13M
import ThermoBlowup.ActualB14M
import ThermoBlowup.ActualB15M
import ThermoBlowup.ActualB16M
import ThermoBlowup.ActualB17M
import ThermoBlowup.ActualB18M
import ThermoBlowup.ActualB19M
import ThermoBlowup.ActualB24M
import ThermoBlowup.ActualB25M
import ThermoBlowup.ActualB26M
/-
Copyright (c) 2026. All rights reserved.

The weak (stable) central row, part 4: Theorem `directv4:thm:B`(a) from abstract direct inputs
(`burning_from_inputsM`: the three pieces of `∫_0^∞mEς²` from `|ψ_v| ≤ S̄(1 + ξ)` beyond `ξ₋` and the
strip bound `|s| + |s'| ≤ Σ̄`), and Lemma `directv4:lem:Xlow` for a row (`weak_XlowM`).
-/

open Real Set Filter Topology MeasureTheory Metric

namespace ThermoBlowup

variable {Mc : ℝ}

section Burning

variable {a ν lam μ P Cq : ℝ} {E F f f' u u' v v' : ℝ → ℝ}

/-- **Theorem `directv4:thm:B`(a) from the direct inputs**: if `|ψ_v| ≤ S̄(1 + ξ)` on `[ξ₋, ∞)` and
`|s| + |s'| ≤ Σ̄` on the strip (and `40a ≤ P`),
`∫_0^∞ mEς² ≤ E_c(1 + L)²·2N² + (3m(1)/2)(νP²/2)Σ̄²(2Z/P) + c_hN₀(Σ̄² + (k_SS̄ + k_GΣ̄)²P)`. -/
theorem burning_from_inputsM (R : RowODE a ν lam μ E F u u' v v')
    (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f') (G : RowGrowth a ν u u' v v') {Np : ℝ}
    (hNp : 0 ≤ Np)
    (hu : IntegrableOn (fun x => gw a x * u x ^ 2) (Ioi 0))
    (hu2 : ∫ x in Ioi 0, gw a x * u x ^ 2 ≤ Np ^ 2)
    (hv : IntegrableOn (fun x => gw a x * v x ^ 2) (Ioi 0))
    (hv2 : ∫ x in Ioi 0, gw a x * v x ^ 2 ≤ Np ^ 2)
    {SvB SgB : ℝ}
    (hDI1 : ∀ ξ ≥ stripX P (-(Mc * log P)), |v ξ| ≤ SvB * (1 + ξ))
    (hDI2 : ∀ η ∈ Icc (-(Mc * log P)) (Mc * log P), |stripS ν u v P η| + |stripS' ν u' v' P η| ≤
      SgB)
    (hlam : |lam| ≤ a / 16) (hμ1 : μ ≤ 1)
    (hcond : ν⁻¹ / 16 + ν⁻¹ * μ / a ≤ (ν⁻¹ - 1) * (a / 2 - 1))
    (hcond2 : |ν⁻¹ - 2| ≤ a * (ν⁻¹ - 1))
    (hcond3 : ν⁻¹ ≤ a ^ 2 * (ν⁻¹ - 1))
    (hcond4 : 20 + 5 * |ν⁻¹ - 2| * a ≤ a ^ 2 * (ν⁻¹ - 1) / 8)
    (hfsmall : 23 * exp (-((Mc * log P - 20) / 50)) ≤ 1 / 2)
    (has : a * clStM Mc P ≤ 1 / 6) (hPa : 80 * a ≤ 3 * P)
    (hP40 : 40 * a ≤ P) :
    IntegrableOn (fun x => gw a x * E x * (-u x + ν⁻¹ * v x) ^ 2) (Ioi 0) ∧
      ∫ x in Ioi 0, gw a x * E x * (-u x + ν⁻¹ * v x) ^ 2 ≤
        Cq * P ^ 2 * exp (-(Mc * log P)) * (1 + ν⁻¹) ^ 2 * (2 * Np ^ 2) +
        3 / 2 * gw a 1 * (ν * P ^ 2 / 2) * SgB ^ 2 *
          (2 * (Mc * log P) / P) +
        (3 * ν / 2 * (20 + 2 * 3 ^ 10 + 1) + ν) * (240 * a ^ 2 * (1 + clM10) + 2) *
          (SgB ^ 2 +
            (clKhSM Mc a ν P * SvB +
              clKhGM Mc a ν P * SgB) ^ 2 * P) := by
  have hMcpos : 0 < Mc := by linarith [H.hMc]
  have hZnn : 0 ≤ Mc * log P := mul_nonneg hMcpos.le (Real.log_nonneg (by linarith [P_large H.ha H.hPa.1]))
  have hZ20M : 100 ≤ Mc * log P := H.cut_ge
  have hν0 : 0 < ν := by linarith [H.hν1]
  have ha0 : 0 < a := by linarith [H.ha]
  have hL0 : 0 < ν⁻¹ := inv_pos.mpr hν0
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  obtain ⟨hm0, hmp⟩ := xi_minus_factsM (Mc := Mc) H
  obtain ⟨hξ1, hξ2, hηξ⟩ := xi_plus_factsM (Mc := Mc) H
  have hSgB1 : ∀ η ∈ Icc (-(Mc * log P)) (Mc * log P), |stripS ν u v P η| ≤ SgB := fun η hη =>
    le_trans (by linarith [abs_nonneg (stripS' ν u' v' P η)]) (hDI2 η hη)
  have hSvB0 : 0 ≤ SvB := by
    have h := hDI1 (stripX P (-(Mc * log P))) le_rfl
    have h1 : 0 < 1 + (stripX P (-(Mc * log P))) := by linarith
    by_contra hneg
    push_neg at hneg
    have : SvB * (1 + (stripX P (-(Mc * log P)))) < 0 := mul_neg_of_neg_of_pos hneg h1
    linarith [abs_nonneg (v (stripX P (-(Mc * log P))))]
  have hZ : (Mc * log P) ∈ Icc (-(Mc * log P)) (Mc * log P) := by
    have := one_le_log_of_large hPl
    exact ⟨by linarith, le_rfl⟩
  have hSgB0 : 0 ≤ SgB := le_trans (abs_nonneg _) (hSgB1 _ hZ)
  have hςs := strip_sigma_xiM (Mc := Mc) H hSgB1
  -- the cold piece
  have hEc0 : 0 ≤ Cq * P ^ 2 * exp (-(Mc * log P)) := by
    have := H.hH4 0 ⟨le_rfl, hm0⟩
    have := (H.hE 0 le_rfl).1
    linarith
  obtain ⟨i1, b1⟩ := burn_cold (L := ν⁻¹) (Np := Np) (ξm := (stripX P (-(Mc * log P)))) hL0.le hEc0 H.hEc R.cu R.cv
    (fun x hx => (H.hE x hx.1.le).1) (fun x hx => H.hH4 x ⟨hx.1.le, hx.2⟩) hu hu2 hv hv2
  -- the strip piece
  obtain ⟨i2, b2⟩ := burn_strip (a := a) (L := ν⁻¹) (G := 3 / 2 * gw a 1) (B := ν * P ^ 2 / 2)
    (Sg := SgB) hmp hm0 H.hEc R.cu R.cv (by positivity)
    (fun x hx => (H.hE x (le_trans hm0 hx.1)).1) (fun x hx => (H.hE x (le_trans hm0 hx.1)).2)
    (fun x hx => (strip_gw_boundsM (Mc := Mc) H has hx).2) hςs
  have hlen : (stripX P (Mc * log P)) - (stripX P (-(Mc * log P))) = 2 * (Mc * log P) / P := by
    unfold stripX; field_simp; ring
  rw [hlen] at b2
  -- the hot piece
  have hS : ∀ t ≥ (stripX P (Mc * log P)), |v t| ≤ SvB * (1 + t) := fun t ht => hDI1 t (le_trans hmp ht)
  obtain ⟨i3, b3⟩ := actual_hot_pieceM (Mc := Mc) R H G hSvB0 hS rfl rfl hlam hμ1 hcond hcond2 hcond3 hcond4
    hfsmall hPa hP40
  have hApS : |-u (stripX P (Mc * log P)) + ν⁻¹ * v (stripX P (Mc * log P))| ≤ SgB := hςs (stripX P (Mc * log P)) ⟨hmp, le_rfl⟩
  have hKh := Kh_leM (Mc := Mc) (S := SvB) (Sg := SgB) (Ap := |-u (stripX P (Mc * log P)) + ν⁻¹ * v (stripX P (Mc * log P))|) ha0 H.hν1 H.hν2 hP0
    hSvB0 hApS (Φ := (|-u (stripX P (Mc * log P)) + ν⁻¹ * v (stripX P (Mc * log P))| + 18 * ν⁻¹ * SvB) *
      (575 * ν * P * exp (-((Mc * log P - 20) / 50))) +
      (|-u (stripX P (Mc * log P)) + ν⁻¹ * v (stripX P (Mc * log P))| + 6 * ν⁻¹ * SvB) * exp (-(P / 50)) / (2 * a)) (by
        simp only [clRhoM, clTau])
  have hKh0 : 0 ≤ 4 / (1 / 400 * P ^ 2) * ((3 * ν⁻¹ * (ν⁻¹ - 1) / 16 + ν⁻¹ * 3) * a ^ 2 * SvB +
      ν⁻¹ * (ν⁻¹ - 1) * a * ((|-u (stripX P (Mc * log P)) + ν⁻¹ * v (stripX P (Mc * log P))| + 18 * ν⁻¹ * SvB) *
        (575 * ν * P * exp (-((Mc * log P - 20) / 50))) +
        (|-u (stripX P (Mc * log P)) + ν⁻¹ * v (stripX P (Mc * log P))| + 6 * ν⁻¹ * SvB) * exp (-(P / 50)) / (2 * a))) := by
    have hL1 : 1 ≤ ν⁻¹ := by rw [le_inv_comm₀ one_pos hν0, inv_one]; linarith [H.hν2]
    have : 0 ≤ ν⁻¹ - 1 := by linarith
    positivity
  have hfac := hot_factor_monoM (abs_nonneg _) hApS hKh0 hKh hP0.le
  have hc0 : 0 ≤ (3 * ν / 2 * (20 + 2 * 3 ^ 10 + 1) + ν) * (240 * a ^ 2 * (1 + clM10) + 2) := by
    have := clM10_nonneg
    positivity
  have b3' := b3.trans (mul_le_mul_of_nonneg_left hfac hc0)
  -- the splitting
  obtain ⟨hint, hsplit⟩ := burn_split hm0 hmp i1 i2 i3
  refine ⟨hint, ?_⟩
  rw [hsplit]
  linarith

end Burning


section Xlow

variable {a ν μ P Cq : ℝ} {E F f f' v v' : ℝ → ℝ}

/-- **Lemma `directv4:lem:Xlow` for a row**: if `|ψ_v'| ≤ L₁` on `[ξ₊, ∞)` and `∫m ψ_v² ≤ N²`,
then `|ψ_v(ξ₊)| ≤ L₁/a + 5N(a/m(1))^{1/2}` (`(a/m(1))^{1/2} ≤ N(a)P^{1/2}` by (H1)). -/
theorem weak_XlowM (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f')
    (hdv : ∀ x, 0 < x → HasDerivAt v (v' x) x)
    (hv : IntegrableOn (fun x => gw a x * v x ^ 2) (Ioi 0))
    {Np : ℝ} (hNp : 0 ≤ Np) (hv2 : ∫ x in Ioi 0, gw a x * v x ^ 2 ≤ Np ^ 2)
    {L₁ : ℝ} (hL₁ : 0 ≤ L₁) (hslope : ∀ t ≥ stripX P (Mc * log P), |v' t| ≤ L₁)
    (has : a * clStM Mc P ≤ 1 / 6) :
    |v (stripX P (Mc * log P))| ≤ L₁ / a + 5 * Np * √(a / gw a 1) := by
  have hMcpos : 0 < Mc := by linarith [H.hMc]
  have hZnn : 0 ≤ Mc * log P := mul_nonneg hMcpos.le (Real.log_nonneg (by linarith [P_large H.ha H.hPa.1]))
  have hZ20M : 100 ≤ Mc * log P := H.cut_ge
  have ha0 : 0 < a := by linarith [H.ha]
  have ha1 : 1 ≤ a := by linarith [H.ha]
  obtain ⟨hξ1, hξ2, -⟩ := xi_plus_factsM (Mc := Mc) H
  obtain ⟨-, hmp⟩ := xi_minus_factsM (Mc := Mc) H
  set ξp := stripX P (Mc * log P) with hξp
  have hg1 := gw_pos a 1
  have hS0 : 0 ≤ 5 * Np * √(a / gw a 1) := by positivity
  -- the variation on `J = [ξ₊, ξ₊ + 1/a]`
  have hvar : ∀ t ∈ Icc ξp (ξp + 1 / a), |v t - v ξp| ≤ L₁ / a := by
    intro t ht
    have hmv := abs_sub_le_of_abs_deriv_le (f := v) (f' := v')
      (g := fun s => L₁ * s) (g' := fun _ => L₁) ht.1
      (fun s hs => hdv s (by linarith [hs.1])) (fun s _ => by
        simpa using (hasDerivAt_id s).const_mul L₁)
      (fun s hs => hslope s hs.1)
    have e : L₁ * t - L₁ * ξp = L₁ * (t - ξp) := by ring
    have h1 : L₁ * (t - ξp) ≤ L₁ * (1 / a) := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hL₁
    have h2 : L₁ * (1 / a) = L₁ / a := by ring
    linarith
  by_cases hsmall : |v ξp| ≤ L₁ / a
  · linarith
  push_neg at hsmall
  set d := |v ξp| - L₁ / a with hd
  have hd0 : 0 < d := by linarith
  -- `v² ≥ d²` on `J`
  have hlow : ∀ t ∈ Icc ξp (ξp + 1 / a), d ^ 2 ≤ v t ^ 2 := by
    intro t ht
    have h1 := hvar t ht
    have h2 : d ≤ |v t| := by
      have := abs_sub_abs_le_abs_sub (v ξp) (v t)
      rw [abs_sub_comm] at h1
      linarith
    rw [← sq_abs (v t)]
    exact pow_le_pow_left₀ hd0.le h2 2
  -- the weight on `J`
  have hmJ : ∀ t ∈ Icc ξp (ξp + 1 / a), exp (-(5 / 2)) * (gw a 1 / 2) ≤ gw a t := by
    intro t ht
    have h1 : gw a (ξp + 1 / a) ≤ gw a t := gw_anti_x ha0.le (by linarith [ht.1]) ht.2
    have h2 : gw a (ξp + 1 / a) = gw a ξp * exp (-(ξp + 1 / (2 * a))) := by
      unfold gw; rw [← exp_add]; congr 1; field_simp; ring
    have h3 : exp (-(5 / 2)) ≤ exp (-(ξp + 1 / (2 * a))) := by
      apply exp_le_exp.mpr
      have : 1 / (2 * a) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have h4 : gw a 1 / 2 ≤ gw a ξp := (strip_gw_boundsM (Mc := Mc) H has ⟨hmp, le_rfl⟩).1
    have h5 : exp (-(5 / 2)) * (gw a 1 / 2) ≤ exp (-(ξp + 1 / (2 * a))) * gw a ξp :=
      mul_le_mul h3 h4 (by positivity) (exp_pos _).le
    linarith [show gw a ξp * exp (-(ξp + 1 / (2 * a))) = exp (-(ξp + 1 / (2 * a))) * gw a ξp by ring]
  -- the integral over `J`
  have hJsub : Icc ξp (ξp + 1 / a) ⊆ Ioi 0 := fun t ht => mem_Ioi.mpr (by linarith [ht.1])
  have hcI : ContinuousOn (fun x => gw a x * v x ^ 2) (Icc ξp (ξp + 1 / a)) := by
    have hgc : Continuous (gw a) := by unfold gw; fun_prop
    refine hgc.continuousOn.mul (ContinuousOn.pow ?_ 2)
    exact fun t ht => (hdv t (hJsub ht)).continuousAt.continuousWithinAt
  have hIJ : IntegrableOn (fun x => gw a x * v x ^ 2) (Icc ξp (ξp + 1 / a)) :=
    hcI.integrableOn_compact isCompact_Icc
  have hJ1 : (1 / a) * (exp (-(5 / 2)) * (gw a 1 / 2) * d ^ 2) ≤
      ∫ x in Icc ξp (ξp + 1 / a), gw a x * v x ^ 2 := by
    have hb : ∀ x ∈ Icc ξp (ξp + 1 / a),
        exp (-(5 / 2)) * (gw a 1 / 2) * d ^ 2 ≤ gw a x * v x ^ 2 := fun x hx =>
      mul_le_mul (hmJ x hx) (hlow x hx) (sq_nonneg _) (gw_pos a x).le
    have h1 := setIntegral_mono_on (integrableOn_const (by simp)) hIJ measurableSet_Icc hb
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by have : 0 < 1 / a := by positivity
                                                          linarith), smul_eq_mul] at h1
    have e : ξp + 1 / a - ξp = 1 / a := by ring
    rw [e] at h1
    exact h1
  have hJ2 : ∫ x in Icc ξp (ξp + 1 / a), gw a x * v x ^ 2 ≤ Np ^ 2 := by
    have h1 : ∫ x in Icc ξp (ξp + 1 / a), gw a x * v x ^ 2 ≤ ∫ x in Ioi 0, gw a x * v x ^ 2 :=
      setIntegral_mono_set hv (Eventually.of_forall fun x => by
        have := gw_pos a x; positivity) (Eventually.of_forall fun x hx => hJsub hx)
    linarith
  -- `d² ≤ 25N²a/m(1)`
  have he := exp_five_halves_le
  have hd2 : d ^ 2 ≤ (5 * Np * √(a / gw a 1)) ^ 2 := by
    have h1 : (1 / a) * (exp (-(5 / 2)) * (gw a 1 / 2) * d ^ 2) ≤ Np ^ 2 := hJ1.trans hJ2
    have hsq : (5 * Np * √(a / gw a 1)) ^ 2 = 25 * Np ^ 2 * (a / gw a 1) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [hsq]
    have hexp : exp (-(5 / 2)) * exp (5 / 2) = 1 := by rw [← exp_add]; norm_num
    have h2 : d ^ 2 ≤ Np ^ 2 * (2 * a * exp (5 / 2) / gw a 1) := by
      have h3 : d ^ 2 * (exp (-(5 / 2)) * gw a 1) ≤ Np ^ 2 * (2 * a) := by
        have := h1
        field_simp at this
        nlinarith [exp_pos (-(5 / 2))]
      have h4 : 0 < exp (-(5 / 2)) * gw a 1 := by positivity
      rw [show Np ^ 2 * (2 * a * exp (5 / 2) / gw a 1) =
        Np ^ 2 * (2 * a) / (exp (-(5 / 2)) * gw a 1) by field_simp; nlinarith [hexp]]
      rw [le_div_iff₀ h4]; exact h3
    have h5 : Np ^ 2 * (2 * a * exp (5 / 2) / gw a 1) ≤ 25 * Np ^ 2 * (a / gw a 1) := by
      have : 2 * a * exp (5 / 2) / gw a 1 ≤ 25 * (a / gw a 1) := by
        rw [show 25 * (a / gw a 1) = 25 * a / gw a 1 by ring]
        apply div_le_div_of_nonneg_right _ hg1.le
        nlinarith
      nlinarith [sq_nonneg Np]
    linarith
  have hd' : d ≤ 5 * Np * √(a / gw a 1) := pow_le_pow_iff_left₀ hd0.le hS0 two_ne_zero |>.mp hd2
  linarith

end Xlow

end ThermoBlowup
