/-
Copyright (c) 2026. All rights reserved.

Theorem `directv4:thm:B`(c) for the actual amplitude row, part 15: across the strip, the hot
side of `ψ_v`, and the quantity `S_v`.

* `cold_flux_le`: `∫_0^ξ mE|ς| ≤ E_c(1 + L)(1 + N²)` on `[0, ξ₋]`.
* `strip_sigma_xi`: the strip bound on `ς` in the variable `ξ`.
* `actual_across_strip`: on `[ξ₋, ξ₊]`,
  `|ψ_u| ≤ 2e^{-a(L-1)/2}|Ψ(ξ₋)| + 8Ls̃Q/m(1)`,
  `Q = (|λ - μ| + E_c(1 + L))(1 + N²) + (3/2)s̃νP²m(1)Σ` (the paper's "across the strip").
* `actual_v_hot`: for `ξ ≥ ξ₊`, `|ψ_v(ξ)|/(1 + ξ) ≤ |ψ_v(ξ₊)| + K₁ + 28750Be^{-(Z-20)/50}`
  (from `(directv4:eq:psiv-hot-int)`).
* `svSup`, `svSup_spec`: `S_v = sup_{ξ≥ξ₋}|ψ_v|/(1 + ξ)`, finite by the qualitative growth.
-/
import ThermoBlowup.ActualB14

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-- `S_v = sup_{ξ ≥ X}|ψ_v(ξ)|/(1 + ξ)`. -/
noncomputable def svSup (v : ℝ → ℝ) (X : ℝ) : ℝ := sSup ((fun ξ => |v ξ| / (1 + ξ)) '' Ici X)

/-- **`S_v` is finite and is the best linear bound** (given linear growth). -/
lemma svSup_spec {v : ℝ → ℝ} {X : ℝ} (hX : 0 ≤ X) {C : ℝ}
    (hlin : ∀ x, 0 ≤ x → |v x| ≤ C * (1 + x)) :
    0 ≤ svSup v X ∧ (∀ ξ ≥ X, |v ξ| ≤ svSup v X * (1 + ξ)) ∧
      (∀ B, (∀ ξ ≥ X, |v ξ| / (1 + ξ) ≤ B) → svSup v X ≤ B) := by
  have hne : ((fun ξ => |v ξ| / (1 + ξ)) '' Ici X).Nonempty :=
    ⟨_, ⟨X, mem_Ici.mpr le_rfl, rfl⟩⟩
  have hbdd : BddAbove ((fun ξ => |v ξ| / (1 + ξ)) '' Ici X) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨ξ, hξ, rfl⟩
    have hξ0 : 0 ≤ ξ := hX.trans hξ
    rw [div_le_iff₀ (by linarith)]
    exact hlin ξ hξ0
  have hmem : ∀ ξ ≥ X, |v ξ| / (1 + ξ) ≤ svSup v X := fun ξ hξ =>
    le_csSup hbdd ⟨ξ, mem_Ici.mpr hξ, rfl⟩
  refine ⟨le_trans (div_nonneg (abs_nonneg _) (by linarith)) (hmem X le_rfl), fun ξ hξ => ?_,
    fun B hB => csSup_le hne ?_⟩
  · have h := hmem ξ hξ
    rwa [div_le_iff₀ (by linarith [hX.trans hξ])] at h
  · rintro _ ⟨ξ, hξ, rfl⟩
    exact hB ξ hξ

section Across

variable {a ν lam μ P Cq : ℝ} {E F f f' u u' v v' : ℝ → ℝ}

/-- `∫_0^ξ mE|ς| ≤ E_c(1 + L)(1 + N²)` on the cold interval. -/
lemma cold_flux_le (R : RowODE a ν lam μ E F u u' v v')
    (H : DirectHyp a ν μ P innerC0 Cq E F f f') {Np : ℝ}
    (hu : IntegrableOn (fun x => gw a x * u x ^ 2) (Ioi 0))
    (hu2 : ∫ x in Ioi 0, gw a x * u x ^ 2 ≤ Np ^ 2)
    (hv : IntegrableOn (fun x => gw a x * v x ^ 2) (Ioi 0))
    (hv2 : ∫ x in Ioi 0, gw a x * v x ^ 2 ≤ Np ^ 2) {ξ : ℝ}
    (hξ : ξ ∈ Icc 0 (stripX P (-(100 * log P)))) :
    ∫ s in (0 : ℝ)..ξ, gw a s * E s * |-u s + ν⁻¹ * v s| ≤
      Cq * P ^ 2 * exp (-(100 * log P)) * ((1 + ν⁻¹) * (1 + Np ^ 2)) := by
  have hν0 : 0 < ν := by linarith [H.hν1]
  have ha2 : 2 ≤ a := by linarith [H.ha]
  have hL0 : 0 < ν⁻¹ := inv_pos.mpr hν0
  set Ec := Cq * P ^ 2 * exp (-(100 * log P)) with hEcdef
  have hEc : ∀ x ∈ Icc 0 ξ, 0 ≤ E x ∧ E x ≤ Ec := fun x hx =>
    ⟨(H.hE x hx.1).1, H.hH4 x ⟨hx.1, hx.2.trans hξ.2⟩⟩
  have hEc0 : 0 ≤ Ec := le_trans (hEc 0 ⟨le_rfl, hξ.1⟩).1 (hEc 0 ⟨le_rfl, hξ.1⟩).2
  obtain ⟨hIu, hIu2⟩ := integral_gw_abs_le ha2 R.cu hu hu2
  obtain ⟨hIv, hIv2⟩ := integral_gw_abs_le ha2 R.cv hv hv2
  have hc1 : ContinuousOn (fun s => gw a s * |u s|) (Ici 0) :=
    (continuous_gw a).continuousOn.mul R.cu.abs
  have hc2 : ContinuousOn (fun s => gw a s * |v s|) (Ici 0) :=
    (continuous_gw a).continuousOn.mul R.cv.abs
  have hc3 : ContinuousOn (fun s => gw a s * E s * |-u s + ν⁻¹ * v s|) (Ici 0) :=
    ((continuous_gw a).continuousOn.mul H.hEc).mul
      (R.cu.neg.add (continuousOn_const.mul R.cv)).abs
  have hii : ∀ {h : ℝ → ℝ}, ContinuousOn h (Ici 0) → IntervalIntegrable h volume 0 ξ :=
    fun hh => (hh.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hξ.1
  have hIoi : ∀ {h : ℝ → ℝ}, IntegrableOn h (Ioi 0) → (∀ x, 0 ≤ h x) →
      ∫ x in (0 : ℝ)..ξ, h x ≤ ∫ x in Ioi 0, h x := fun hI hh => by
    rw [intervalIntegral.integral_of_le hξ.1]
    exact setIntegral_mono_set hI (Filter.Eventually.of_forall hh)
      (Filter.Eventually.of_forall Ioc_subset_Ioi_self)
  have k1 := (hIoi hIu fun x => mul_nonneg (gw_pos a x).le (abs_nonneg _)).trans hIu2
  have k2 := (hIoi hIv fun x => mul_nonneg (gw_pos a x).le (abs_nonneg _)).trans hIv2
  calc ∫ s in (0 : ℝ)..ξ, gw a s * E s * |-u s + ν⁻¹ * v s| ≤
        ∫ s in (0 : ℝ)..ξ, Ec * (gw a s * |u s| + ν⁻¹ * (gw a s * |v s|)) := by
        refine intervalIntegral.integral_mono_on hξ.1 (hii hc3)
          (((hii hc1).add ((hii hc2).const_mul _)).const_mul _) fun s hs => ?_
        obtain ⟨hE0, hE1⟩ := hEc s hs
        have hς : |-u s + ν⁻¹ * v s| ≤ |u s| + ν⁻¹ * |v s| := by
          have := abs_add_le (-u s) (ν⁻¹ * v s)
          rwa [abs_neg, abs_mul, abs_of_pos hL0] at this
        have hg := (gw_pos a s).le
        have i1 : E s * |-u s + ν⁻¹ * v s| ≤ Ec * (|u s| + ν⁻¹ * |v s|) :=
          mul_le_mul hE1 hς (abs_nonneg _) hEc0
        calc gw a s * E s * |-u s + ν⁻¹ * v s| = gw a s * (E s * |-u s + ν⁻¹ * v s|) := by ring
          _ ≤ gw a s * (Ec * (|u s| + ν⁻¹ * |v s|)) := mul_le_mul_of_nonneg_left i1 hg
          _ = Ec * (gw a s * |u s| + ν⁻¹ * (gw a s * |v s|)) := by ring
    _ = Ec * ((∫ s in (0 : ℝ)..ξ, gw a s * |u s|) +
          ν⁻¹ * ∫ s in (0 : ℝ)..ξ, gw a s * |v s|) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add (hii hc1) ((hii hc2).const_mul _),
          intervalIntegral.integral_const_mul]
    _ ≤ Ec * ((1 + ν⁻¹) * (1 + Np ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ hEc0
        have k3 := mul_le_mul_of_nonneg_left k2 hL0.le
        nlinarith [sq_nonneg Np]

/-- **The strip bound on `ς` in the variable `ξ`.** -/
lemma strip_sigma_xi (H : DirectHyp a ν μ P innerC0 Cq E F f f') {Sg : ℝ}
    (hSg : ∀ η ∈ Icc (-(100 * log P)) (100 * log P), |stripS ν u v P η| ≤ Sg) :
    ∀ x ∈ Icc (stripX P (-(100 * log P))) (stripX P (100 * log P)),
      |-u x + ν⁻¹ * v x| ≤ Sg := by
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  intro x hx
  have hη := hSg (innerC0 + P * (x - 1)) ⟨?_, ?_⟩
  · unfold stripS at hη
    have e : stripX P (innerC0 + P * (x - 1)) = x := by unfold stripX; field_simp; ring
    rwa [e] at hη
  · have h1 := hx.1
    unfold stripX at h1
    have : (-(100 * log P) - innerC0) / P ≤ x - 1 := by linarith
    rw [div_le_iff₀ hP0] at this
    linarith
  · have h1 := hx.2
    unfold stripX at h1
    have : x - 1 ≤ (100 * log P - innerC0) / P := by linarith
    rw [le_div_iff₀ hP0] at this
    linarith

set_option maxHeartbeats 2000000 in
/-- **Across the strip** (proof of Theorem `directv4:thm:B`(c)): on `[ξ₋, ξ₊]`,
`|ψ_u| ≤ 2e^{-a(L-1)/2}|Ψ(ξ₋)| + 8Ls̃Q/m(1)`. -/
theorem actual_across_strip (R : RowODE a ν lam μ E F u u' v v')
    (H : DirectHyp a ν μ P innerC0 Cq E F f f') {Np : ℝ}
    (hu : IntegrableOn (fun x => gw a x * u x ^ 2) (Ioi 0))
    (hu2 : ∫ x in Ioi 0, gw a x * u x ^ 2 ≤ Np ^ 2)
    (hv : IntegrableOn (fun x => gw a x * v x ^ 2) (Ioi 0))
    (hv2 : ∫ x in Ioi 0, gw a x * v x ^ 2 ≤ Np ^ 2) {Sg : ℝ}
    (hSg : ∀ x ∈ Icc (stripX P (-(100 * log P))) (stripX P (100 * log P)),
      |-u x + ν⁻¹ * v x| ≤ Sg)
    (has : a * clSt P ≤ 1 / 6) :
    ∀ ξ ∈ Icc (stripX P (-(100 * log P))) (stripX P (100 * log P)),
      |u ξ| ≤ 2 * exp (-(a * (ν⁻¹ - 1) / 2)) * |psiT a ν u (stripX P (-(100 * log P)))| +
        8 * ν⁻¹ * clSt P * (((|lam - μ| + Cq * P ^ 2 * exp (-(100 * log P)) * (1 + ν⁻¹)) *
          (1 + Np ^ 2) + 3 / 2 * clSt P * ν * P ^ 2 * gw a 1 * Sg) / gw a 1) := by
  have hν0 : 0 < ν := by linarith [H.hν1]
  have ha0 : 0 < a := by linarith [H.ha]
  have ha2 : 2 ≤ a := by linarith [H.ha]
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have hZP := log_cut_small hPl
  have hl1 := one_le_log_of_large hPl
  have hcb := innerC0_bounds
  have habs : |innerC0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hcb.1], by linarith [hcb.2]⟩
  have hL0 : 0 < ν⁻¹ := inv_pos.mpr hν0
  have hL1 : 1 ≤ ν⁻¹ := by rw [le_inv_comm₀ one_pos hν0, inv_one]; linarith [H.hν2]
  have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith [H.hν1]
  obtain ⟨hm0, hmp⟩ := xi_minus_facts H
  obtain ⟨hp1, hp2, -⟩ := xi_plus_facts H
  set ξm := stripX P (-(100 * log P)) with hξm
  set ξp := stripX P (100 * log P) with hξp
  set st := clSt P with hst
  have hst0 : 0 ≤ st := clSt_nonneg (by linarith)
  have hst1 : st ≤ 1 / 6 := by
    have : st ≤ a * st := le_mul_of_one_le_left hst0 (by linarith)
    linarith
  have hm1 := gw_pos a 1
  set Ec := Cq * P ^ 2 * exp (-(100 * log P)) with hEcdef
  have hEc0 : 0 ≤ Ec := le_trans (H.hE 0 le_rfl).1 (H.hH4 0 ⟨le_rfl, hm0⟩)
  have hSg0 : 0 ≤ Sg := le_trans (abs_nonneg _) (hSg ξm ⟨le_rfl, hmp⟩)
  -- the positions: `1 - s̃ ≤ ξ₋`, `ξ₊ ≤ 1 + s̃`
  have hξm1 : 1 - st ≤ ξm := by
    rw [hξm, hst]; unfold stripX clSt
    have : -((100 * log P + |innerC0|) / P) ≤ (-(100 * log P) - innerC0) / P := by
      rw [← neg_div]; apply div_le_div_of_nonneg_right _ hP0.le
      linarith [le_abs_self innerC0]
    linarith
  have hξp1 : ξp ≤ 1 + st := by
    rw [hξp, hst]; unfold stripX clSt
    have : (100 * log P - innerC0) / P ≤ (100 * log P + |innerC0|) / P := by
      apply div_le_div_of_nonneg_right _ hP0.le
      linarith [neg_abs_le innerC0]
    linarith
  have hlen : ∀ ξ ∈ Icc ξm ξp, ξ - ξm ≤ 2 * st := fun ξ hξ => by linarith [hξ.2]
  -- the Volterra form and the derivative bound
  set Φs : ℝ → ℝ := fun s => (lam - μ) * psiT a ν u s -
      hRat a ν s * E (max s 0) * (-u (max s 0) + ν⁻¹ * v (max s 0)) with hΦs
  have hΦc : Continuous Φs :=
    (continuous_const.mul (continuous_psiT R.cu)).sub
      (((continuous_hRat a ν).mul (continuous_ext0 H.hEc)).mul
        ((continuous_ext0 R.cu).neg.add (continuous_const.mul (continuous_ext0 R.cv))))
  have hQ : ∀ t ∈ Icc ξm ξp, |∫ s in (0 : ℝ)..t, gw (a * ν⁻¹) s * Φs s| ≤
      (|lam - μ| + Ec * (1 + ν⁻¹)) * (1 + Np ^ 2) + 3 / 2 * st * ν * P ^ 2 * gw a 1 * Sg := by
    intro t ht
    have ht0 : 0 ≤ t := hm0.trans ht.1
    have hcongr : ∫ s in (0 : ℝ)..t, gw (a * ν⁻¹) s * |Φs s| =
        ∫ s in (0 : ℝ)..t, gw a s * |(lam - μ) * u s - E s * (-u s + ν⁻¹ * v s)| := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      have hs0 : 0 ≤ s := by rw [uIcc_of_le ht0] at hs; exact hs.1
      simp only [hΦs, psiT_of_nonneg hs0, max_eq_left hs0]
      rw [gw_eq_mul_hRat a ν s]
      have e : (lam - μ) * (hRat a ν s * u s) - hRat a ν s * E s * (-u s + ν⁻¹ * v s) =
          hRat a ν s * ((lam - μ) * u s - E s * (-u s + ν⁻¹ * v s)) := by ring
      rw [e, abs_mul, abs_of_pos (hRat_pos a ν s)]
      ring
    have hgc : ContinuousOn (fun s => gw a s * |(lam - μ) * u s - E s * (-u s + ν⁻¹ * v s)|)
        (Ici 0) :=
      (continuous_gw a).continuousOn.mul ((continuousOn_const.mul R.cu).sub
        (H.hEc.mul (R.cu.neg.add (continuousOn_const.mul R.cv)))).abs
    have hc1 : ContinuousOn (fun s => gw a s * |u s|) (Ici 0) :=
      (continuous_gw a).continuousOn.mul R.cu.abs
    have hc3 : ContinuousOn (fun s => gw a s * E s * |-u s + ν⁻¹ * v s|) (Ici 0) :=
      ((continuous_gw a).continuousOn.mul H.hEc).mul
        (R.cu.neg.add (continuousOn_const.mul R.cv)).abs
    have hii : ∀ {h : ℝ → ℝ} {b : ℝ}, 0 ≤ b → ContinuousOn h (Ici 0) →
        IntervalIntegrable h volume 0 b :=
      fun hb hh => (hh.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hb
    -- pointwise: `m|(λ-μ)u - Eς| ≤ |λ-μ|m|u| + mE|ς|`
    have h1 : ∫ s in (0 : ℝ)..t, gw a s * |(lam - μ) * u s - E s * (-u s + ν⁻¹ * v s)| ≤
        |lam - μ| * (∫ s in (0 : ℝ)..t, gw a s * |u s|) +
          ∫ s in (0 : ℝ)..t, gw a s * E s * |-u s + ν⁻¹ * v s| := by
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add ((hii ht0 hc1).const_mul _) (hii ht0 hc3)]
      refine intervalIntegral.integral_mono_on ht0 (hii ht0 hgc)
        (((hii ht0 hc1).const_mul _).add (hii ht0 hc3)) fun s hs => ?_
      have hE0 := (H.hE s hs.1).1
      have hg := (gw_pos a s).le
      have := abs_sub ((lam - μ) * u s) (E s * (-u s + ν⁻¹ * v s))
      rw [abs_mul, abs_mul (E s), abs_of_nonneg hE0] at this
      nlinarith
    -- `∫_0^t m|u| ≤ 1 + N²`
    obtain ⟨hIu, hIu2⟩ := integral_gw_abs_le ha2 R.cu hu hu2
    have h2 : ∫ s in (0 : ℝ)..t, gw a s * |u s| ≤ 1 + Np ^ 2 := by
      rw [intervalIntegral.integral_of_le ht0]
      have h4 : ∫ x in Ioc 0 t, gw a x * |u x| ≤ ∫ x in Ioi 0, gw a x * |u x| :=
        setIntegral_mono_set hIu (Filter.Eventually.of_forall fun x =>
          mul_nonneg (gw_pos a x).le (abs_nonneg (u x)))
          (Filter.Eventually.of_forall Ioc_subset_Ioi_self)
      have h5 := h4.trans hIu2
      nlinarith [sq_nonneg Np]
    -- `∫_0^t mE|ς| ≤ E_c(1+L)(1+N²) + (3/2)s̃νP²m(1)Σ`
    have h3 : ∫ s in (0 : ℝ)..t, gw a s * E s * |-u s + ν⁻¹ * v s| ≤
        Ec * ((1 + ν⁻¹) * (1 + Np ^ 2)) + 3 / 2 * st * ν * P ^ 2 * gw a 1 * Sg := by
      have hint2 : IntervalIntegrable (fun s => gw a s * E s * |-u s + ν⁻¹ * v s|) volume ξm t :=
        (hc3.mono fun x (hx : x ∈ Icc ξm t) => mem_Ici.mpr (hm0.trans hx.1)).intervalIntegrable_of_Icc
          ht.1
      rw [← intervalIntegral.integral_add_adjacent_intervals (hii hm0 hc3) hint2]
      · have k1 := cold_flux_le R H hu hu2 hv hv2 ⟨hm0, le_rfl⟩
        have k2 : ∫ s in ξm..t, gw a s * E s * |-u s + ν⁻¹ * v s| ≤
            (t - ξm) * (3 / 2 * gw a 1 * (ν * P ^ 2 / 2) * Sg) := by
          have := intervalIntegral.integral_mono_on ht.1
            hint2
            (intervalIntegrable_const (c := 3 / 2 * gw a 1 * (ν * P ^ 2 / 2) * Sg))
            (fun s hs => by
              have hsI : s ∈ Icc ξm ξp := ⟨hs.1, hs.2.trans ht.2⟩
              have hs0 : 0 ≤ s := hm0.trans hs.1
              obtain ⟨-, hgs⟩ := strip_gw_bounds H has hsI
              obtain ⟨hE0, hE1⟩ := H.hE s hs0
              have hς := hSg s hsI
              have hgs0 := (gw_pos a s).le
              calc gw a s * E s * |-u s + ν⁻¹ * v s| ≤ (3 / 2 * gw a 1) * (ν * P ^ 2 / 2) * Sg :=
                    mul_le_mul (mul_le_mul hgs hE1 hE0 (by positivity)) hς (abs_nonneg _)
                      (by positivity)
                _ = 3 / 2 * gw a 1 * (ν * P ^ 2 / 2) * Sg := by ring)
          rwa [intervalIntegral.integral_const, smul_eq_mul] at this
        have k3 : (t - ξm) * (3 / 2 * gw a 1 * (ν * P ^ 2 / 2) * Sg) ≤
            (2 * st) * (3 / 2 * gw a 1 * (ν * P ^ 2 / 2) * Sg) :=
          mul_le_mul_of_nonneg_right (hlen t ht) (by positivity)
        have e : (2 * st) * (3 / 2 * gw a 1 * (ν * P ^ 2 / 2) * Sg) =
            3 / 2 * st * ν * P ^ 2 * gw a 1 * Sg := by ring
        linarith
    calc |∫ s in (0 : ℝ)..t, gw (a * ν⁻¹) s * Φs s| ≤
          ∫ s in (0 : ℝ)..t, |gw (a * ν⁻¹) s * Φs s| :=
          intervalIntegral.abs_integral_le_integral_abs ht0
      _ = ∫ s in (0 : ℝ)..t, gw (a * ν⁻¹) s * |Φs s| := by
          refine intervalIntegral.integral_congr fun s _ => ?_
          show |gw (a * ν⁻¹) s * Φs s| = gw (a * ν⁻¹) s * |Φs s|
          rw [abs_mul, abs_of_pos (gw_pos _ _)]
      _ ≤ |lam - μ| * (1 + Np ^ 2) + (Ec * ((1 + ν⁻¹) * (1 + Np ^ 2)) +
            3 / 2 * st * ν * P ^ 2 * gw a 1 * Sg) := by
          rw [hcongr]
          have := mul_le_mul_of_nonneg_left h2 (abs_nonneg (lam - μ))
          linarith
      _ = (|lam - μ| + Ec * (1 + ν⁻¹)) * (1 + Np ^ 2) + 3 / 2 * st * ν * P ^ 2 * gw a 1 * Sg := by
          ring
  set Qb := (|lam - μ| + Ec * (1 + ν⁻¹)) * (1 + Np ^ 2) + 3 / 2 * st * ν * P ^ 2 * gw a 1 * Sg
    with hQbdef
  have hQb0 : 0 ≤ Qb := le_trans (abs_nonneg _) (hQ ξm ⟨le_rfl, hmp⟩)
  -- exponential facts
  have e1 : 1 / hRat a ν ξm ≤ 2 * exp (-(a * (ν⁻¹ - 1) / 2)) := by
    have hξm2 : 1 - 2 * st ≤ ξm ^ 2 := by nlinarith
    have hlow : exp (a * (ν⁻¹ - 1) / 2) / 2 ≤ hRat a ν ξm := by
      unfold hRat expSq
      have h1 : a * (ν⁻¹ - 1) / 2 * (1 - 2 * st) ≤ a * (ν⁻¹ - 1) / 2 * ξm ^ 2 :=
        mul_le_mul_of_nonneg_left hξm2 (by nlinarith)
      have h2 : a * (ν⁻¹ - 1) / 2 - 1 / 6 ≤ a * (ν⁻¹ - 1) / 2 * (1 - 2 * st) := by
        have : a * (ν⁻¹ - 1) * st ≤ a * 1 * st :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) ha0.le) hst0
        nlinarith
      have h3 : exp (a * (ν⁻¹ - 1) / 2 - 1 / 6) ≤ exp (a * (ν⁻¹ - 1) / 2 * ξm ^ 2) :=
        exp_le_exp.mpr (h2.trans h1)
      have h4 : exp (a * (ν⁻¹ - 1) / 2) / 2 ≤ exp (a * (ν⁻¹ - 1) / 2 - 1 / 6) := by
        rw [exp_sub]
        have h5 : exp (1 / 6) ≤ 2 := by
          refine le_of_pow_le_pow_left₀ (by norm_num : (6 : ℕ) ≠ 0) (by norm_num) ?_
          rw [← Real.exp_nat_mul]
          have := Real.exp_one_lt_d9
          norm_num
          linarith
        rw [div_le_div_iff₀ (by norm_num) (exp_pos _)]
        exact mul_le_mul_of_nonneg_left h5 (exp_pos _).le
      linarith
    have hpos := hRat_pos a ν ξm
    rw [div_le_iff₀ hpos]
    have : exp (-(a * (ν⁻¹ - 1) / 2)) * exp (a * (ν⁻¹ - 1) / 2) = 1 := by
      rw [← exp_add]; simp
    nlinarith [exp_pos (-(a * (ν⁻¹ - 1) / 2))]
  have e2 : expSq (a * ν⁻¹ / 2) ξp ≤ 2 * exp (a * ν⁻¹ / 2) := by
    unfold expSq
    have hξp2 : ξp ^ 2 ≤ 1 + 3 * st := by nlinarith
    have h1 : a * ν⁻¹ / 2 * ξp ^ 2 ≤ a * ν⁻¹ / 2 + 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hξp2 (by positivity : (0 : ℝ) ≤ a * ν⁻¹ / 2)
      have h2 : a * ν⁻¹ / 2 * (3 * st) ≤ 1 / 2 := by
        have : a * ν⁻¹ * st ≤ a * 2 * st :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL2 ha0.le) hst0
        nlinarith
      nlinarith
    have h3 : exp (a * ν⁻¹ / 2 * ξp ^ 2) ≤ exp (a * ν⁻¹ / 2 + 1 / 2) := exp_le_exp.mpr h1
    have h4 : exp (1 / 2) ≤ 2 := by
      have := Real.exp_one_lt_d9
      have h5 : exp (1 / 2) * exp (1 / 2) = exp 1 := by rw [← exp_add]; norm_num
      nlinarith [exp_pos (1 / 2 : ℝ)]
    rw [exp_add] at h3
    nlinarith [exp_pos (a * ν⁻¹ / 2)]
  have e3 : exp (-(a * (ν⁻¹ - 1) / 2)) * exp (a * ν⁻¹ / 2) * gw a 1 = 1 := by
    unfold gw; rw [← exp_add, ← exp_add]; ring_nf; simp
  -- the main estimate
  intro ξ hξ
  have hξ0 : 0 ≤ ξ := hm0.trans hξ.1
  have hv1 := R.psi_volterra hν0 H.hEc hξ0
  have hv2' := R.psi_volterra hν0 H.hEc hm0
  have hcI := (continuous_coldIntegrand (a := a) (L := ν⁻¹) hΦc)
  have hdiff : psiT a ν u ξ - psiT a ν u ξm = ∫ t in ξm..ξ, ν⁻¹ * expSq (a * ν⁻¹ / 2) t *
      ∫ s in (0 : ℝ)..t, gw (a * ν⁻¹) s * Φs s := by
    have h := intervalIntegral.integral_interval_sub_left (hcI.intervalIntegrable (μ := volume) 0 ξ)
      (hcI.intervalIntegrable (μ := volume) 0 ξm)
    have e : ∀ y, coldK a ν⁻¹ Φs y = ∫ t in (0 : ℝ)..y, ν⁻¹ * expSq (a * ν⁻¹ / 2) t *
        ∫ s in (0 : ℝ)..t, gw (a * ν⁻¹) s * Φs s := fun y => rfl
    rw [hv1, hv2', e, e, ← h]; ring
  have hbd : |psiT a ν u ξ - psiT a ν u ξm| ≤ ν⁻¹ * (2 * exp (a * ν⁻¹ / 2)) * Qb * (2 * st) := by
    rw [hdiff]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := ξm) (b := ξ)
      (C := ν⁻¹ * (2 * exp (a * ν⁻¹ / 2)) * Qb)
      (f := fun t => ν⁻¹ * expSq (a * ν⁻¹ / 2) t * ∫ s in (0 : ℝ)..t, gw (a * ν⁻¹) s * Φs s)
      (fun t ht => by
        rw [uIoc_of_le hξ.1] at ht
        have htI : t ∈ Icc ξm ξp := ⟨ht.1.le, ht.2.trans hξ.2⟩
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hL0, abs_of_pos (expSq_pos _ _)]
        have k1 : expSq (a * ν⁻¹ / 2) t ≤ 2 * exp (a * ν⁻¹ / 2) :=
          (expSq_le_expSq (by positivity) (hm0.trans htI.1) htI.2).trans e2
        have k2 := hQ t htI
        have := expSq_pos (a * ν⁻¹ / 2) t
        calc ν⁻¹ * expSq (a * ν⁻¹ / 2) t * |∫ s in (0 : ℝ)..t, gw (a * ν⁻¹) s * Φs s| ≤
              ν⁻¹ * (2 * exp (a * ν⁻¹ / 2)) * Qb := by gcongr
          _ = ν⁻¹ * (2 * exp (a * ν⁻¹ / 2)) * Qb := rfl)
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hξ.1] : (0 : ℝ) ≤ ξ - ξm)] at h
    have hC : 0 ≤ ν⁻¹ * (2 * exp (a * ν⁻¹ / 2)) * Qb := by positivity
    calc _ ≤ ν⁻¹ * (2 * exp (a * ν⁻¹ / 2)) * Qb * (ξ - ξm) := h
      _ ≤ ν⁻¹ * (2 * exp (a * ν⁻¹ / 2)) * Qb * (2 * st) :=
          mul_le_mul_of_nonneg_left (hlen ξ hξ) hC
  -- divide by `h(ξ) ≥ h(ξ₋)`
  have hh : hRat a ν ξm ≤ hRat a ν ξ := by
    have : 0 ≤ ν⁻¹ - 1 := by linarith
    exact expSq_le_expSq (by positivity) hm0 hξ.1
  have hu : |u ξ| = |psiT a ν u ξ| / hRat a ν ξ := by
    rw [psiT_of_nonneg hξ0, abs_mul, abs_of_pos (hRat_pos a ν ξ), mul_comm, mul_div_assoc,
      div_self (hRat_pos a ν ξ).ne', mul_one]
  rw [hu]
  have hpos := hRat_pos a ν ξm
  have hpos' := hRat_pos a ν ξ
  have k1 : |psiT a ν u ξ| ≤ |psiT a ν u ξm| + ν⁻¹ * (2 * exp (a * ν⁻¹ / 2)) * Qb * (2 * st) := by
    have := abs_sub_abs_le_abs_sub (psiT a ν u ξ) (psiT a ν u ξm)
    linarith
  have k2 : |psiT a ν u ξ| / hRat a ν ξ ≤
      (|psiT a ν u ξm| + ν⁻¹ * (2 * exp (a * ν⁻¹ / 2)) * Qb * (2 * st)) * (1 / hRat a ν ξm) := by
    rw [div_eq_mul_one_div]
    apply mul_le_mul k1 _ (by positivity) (by positivity)
    exact one_div_le_one_div_of_le hpos hh
  have k3 : (|psiT a ν u ξm| + ν⁻¹ * (2 * exp (a * ν⁻¹ / 2)) * Qb * (2 * st)) * (1 / hRat a ν ξm) ≤
      (|psiT a ν u ξm| + ν⁻¹ * (2 * exp (a * ν⁻¹ / 2)) * Qb * (2 * st)) *
        (2 * exp (-(a * (ν⁻¹ - 1) / 2))) :=
    mul_le_mul_of_nonneg_left e1 (by positivity)
  have e4 : (|psiT a ν u ξm| + ν⁻¹ * (2 * exp (a * ν⁻¹ / 2)) * Qb * (2 * st)) *
      (2 * exp (-(a * (ν⁻¹ - 1) / 2))) =
      2 * exp (-(a * (ν⁻¹ - 1) / 2)) * |psiT a ν u ξm| + 8 * ν⁻¹ * st * (Qb / gw a 1) := by
    have hg1 := gw_pos a 1
    have hXE : exp (-(a * (ν⁻¹ - 1) / 2)) * exp (a * ν⁻¹ / 2) = 1 / gw a 1 := by
      rw [eq_div_iff hg1.ne']; exact e3
    calc (|psiT a ν u ξm| + ν⁻¹ * (2 * exp (a * ν⁻¹ / 2)) * Qb * (2 * st)) *
          (2 * exp (-(a * (ν⁻¹ - 1) / 2))) =
          2 * exp (-(a * (ν⁻¹ - 1) / 2)) * |psiT a ν u ξm| +
            8 * ν⁻¹ * st * Qb * (exp (-(a * (ν⁻¹ - 1) / 2)) * exp (a * ν⁻¹ / 2)) := by ring
      _ = 2 * exp (-(a * (ν⁻¹ - 1) / 2)) * |psiT a ν u ξm| + 8 * ν⁻¹ * st * Qb * (1 / gw a 1) := by
          rw [hXE]
      _ = _ := by ring
  linarith

end Across

end ThermoBlowup
