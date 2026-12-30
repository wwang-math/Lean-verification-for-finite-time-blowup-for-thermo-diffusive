/-
Copyright (c) 2026. All rights reserved.

Lemma `directv4:lem:strip` at a general strip width with the inner mode kept: for the actual row,
with `A = Γ₁(20) = Lα` and `T = R̃ + |ς(Z)| + |ς_η(Z)|`, the variation-of-parameters structure
`|ς - Aϑ'| ≤ K(1 + η²)T`, `|ς_η - Aϑ''| ≤ K(1 + |η|)T` on `[-Z, Z]`, the endpoint `|ς(Z)| + |ς_η(Z)| ≤ T`,
`Σ ≤ 2|A| + 2κT`, and the absorbed bound `T ≤ 2((2α₂ + α₃)|A| + β₂X + γ₂S)`.
-/
import ThermoBlowup.ActualB12M

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

variable {Mc : ℝ}

section StripAlpha

variable {a ν lam μ P Cq : ℝ} {E F f f' u u' v v' : ℝ → ℝ}

set_option maxHeartbeats 4000000 in
/-- **Lemma `directv4:lem:strip` with the inner mode kept, and the closing of Lemma `directv4:lem:strip` for the actual row.** -/
theorem actual_strip_alphaM (R : RowODE a ν lam μ E F u u' v v')
    (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f') (G : RowGrowth a ν u u' v v') {Np : ℝ}
    (hu : IntegrableOn (fun x => gw a x * u x ^ 2) (Ioi 0))
    (hu2 : ∫ x in Ioi 0, gw a x * u x ^ 2 ≤ Np ^ 2)
    (hv : IntegrableOn (fun x => gw a x * v x ^ 2) (Ioi 0))
    (hv2 : ∫ x in Ioi 0, gw a x * v x ^ 2 ≤ Np ^ 2) {S : ℝ} (hS0 : 0 ≤ S)
    (hS : ∀ t ≥ stripX P (-(Mc * log P)), |v t| ≤ S * (1 + t))
    {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ (Z Rt : ℝ) (ς ς' r : ℝ → ℝ), 20 ≤ Z →
      (∀ η ∈ Icc (-Z) Z, HasDerivAt ς (ς' η) η) →
      (∀ η ∈ Icc (-Z) Z, HasDerivAt ς' (stripQ η * ς η + r η) η) →
      (∀ η ∈ Icc (-Z) Z, |r η| ≤ Rt) →
      ∀ η ∈ Icc (-Z) Z,
        |ς η - (ς 20 * fundY2' 20 - ς' 20 * fundY2 20) * fundY1 η| ≤
            K * (1 + η ^ 2) * (Rt + |ς Z| + |ς' Z|) ∧
        |ς' η - (ς 20 * fundY2' 20 - ς' 20 * fundY2 20) * fundY1' η| ≤
            K * (1 + |η|) * (Rt + |ς Z| + |ς' Z|))
    (hlam : |lam| ≤ a / 16) (hμ1 : μ ≤ 1)
    (hcond : ν⁻¹ / 16 + ν⁻¹ * μ / a ≤ (ν⁻¹ - 1) * (a / 2 - 1))
    (hcond2 : |ν⁻¹ - 2| ≤ a * (ν⁻¹ - 1))
    (hcond3 : ν⁻¹ ≤ a ^ 2 * (ν⁻¹ - 1))
    (hcond4 : 20 + 5 * |ν⁻¹ - 2| * a ≤ a ^ 2 * (ν⁻¹ - 1) / 8)
    (hfsmall : 23 * exp (-((Mc * log P - 20) / 50)) ≤ 1 / 2)
    (hc : 2 * (Mc * log P) * (Cq * a ^ 6 / P * (1 + Mc * log P) *
      (1 / 2 + (6 + |innerC0| + Mc * log P) + Cq * a ^ 6 / P * (1 + Mc * log P))) ≤ 1 / 16)
    (hCV : (Cplus + 2 * (6 + |innerC0|) * exp (-innerC0)) * exp (-(Mc * log P / √2)) ≤ 1 / 16)
    (has : a * clStM Mc P ≤ 1 / 6) (hP5 : 5 * a ^ 2 ≤ 12 * P ^ 2) (hPa : 80 * a ≤ 3 * P)
    (hα₁ : clα₁M Mc a ν P ≤ 1 / 4)
    (hθ : 36 * clKapM Mc P K * clα₂M Mc a ν P Cq + 17 * clKapM Mc P K * clα₃M Mc P + clα₄M Mc P K ≤ 1 / 2)
    (hα23 : 4 * clα₂M Mc a ν P Cq + 2 * clα₃M Mc P ≤ 1) :
    ∃ T : ℝ, 0 ≤ T ∧
      (∀ η ∈ Icc (-(Mc * log P)) (Mc * log P),
        |stripS ν u v P η - (stripS ν u v P 20 * fundY2' 20 - stripS' ν u' v' P 20 * fundY2 20) *
            fundY1 η| ≤ K * (1 + η ^ 2) * T ∧
        |stripS' ν u' v' P η - (stripS ν u v P 20 * fundY2' 20 - stripS' ν u' v' P 20 * fundY2 20) *
            fundY1' η| ≤ K * (1 + |η|) * T) ∧
      |stripS ν u v P (Mc * log P)| + |stripS' ν u' v' P (Mc * log P)| ≤ T ∧
      (∀ η ∈ Icc (-(Mc * log P)) (Mc * log P), |stripS ν u v P η| + |stripS' ν u' v' P η| ≤
        2 * |stripS ν u v P 20 * fundY2' 20 - stripS' ν u' v' P 20 * fundY2 20| +
          2 * clKapM Mc P K * T) ∧
      T ≤ 2 * ((2 * clα₂M Mc a ν P Cq + clα₃M Mc P) *
          |stripS ν u v P 20 * fundY2' 20 - stripS' ν u' v' P 20 * fundY2 20| +
        clβ₂ a ν P * ((|lam| * (1 + Np ^ 2) +
          Cq * P ^ 2 * exp (-(Mc * log P)) * P * (1 + ν⁻¹) * (1 + Np ^ 2)) / (ν * P * gw a 1)) +
        clγ₂M Mc a ν P lam * S) := by
  have hMcpos : 0 < Mc := by linarith [H.hMc]
  have hZnn : 0 ≤ Mc * log P := mul_nonneg hMcpos.le (Real.log_nonneg (by linarith [P_large H.ha H.hPa.1]))
  have hZ20M : 100 ≤ Mc * log P := H.cut_ge
  have hν0 : 0 < ν := by linarith [H.hν1]
  have ha0 : 0 < a := by linarith [H.ha]
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have hZP := H.hcut
  have hl1 := one_le_log_of_large hPl
  have hcb := innerC0_bounds
  have hL0 : 0 ≤ ν⁻¹ := inv_nonneg.mpr hν0.le
  obtain ⟨hξ1, hξ2, hηξ⟩ := xi_plus_factsM (Mc := Mc) H
  obtain ⟨hm0, hmp⟩ := xi_minus_factsM (Mc := Mc) H
  have hZZ : -(Mc * log P) ≤ Mc * log P := by linarith
  have hZmem : Mc * log P ∈ Icc (-(Mc * log P)) (Mc * log P) := ⟨hZZ, le_rfl⟩
  have h20mem : (20 : ℝ) ∈ Icc (-(Mc * log P)) (Mc * log P) := ⟨by linarith, by linarith⟩
  have hg1 : gw a 1 = exp (-(a / 2)) := by unfold gw; congr 1; ring
  have hm1 := gw_pos a 1
  have hN240 : 1 / 240 ≤ ν * P * gw a 1 := by
    rw [hg1]
    have := H.hm1.1
    have h2 : P * exp (-(a / 2)) * (1 / 2) ≤ ν * P * exp (-(a / 2)) := by
      have := mul_le_mul_of_nonneg_left H.hν1 (by positivity : (0 : ℝ) ≤ P * exp (-(a / 2)))
      linarith
    linarith
  have hCq : 0 ≤ Cq := by
    have h1 := le_trans (H.hE 0 le_rfl).1 (H.hH4 0 ⟨le_rfl, hm0⟩)
    have h2 : 0 < P ^ 2 * exp (-(Mc * log P)) := by positivity
    by_contra hneg
    push_neg at hneg
    have : Cq * P ^ 2 * exp (-(Mc * log P)) < 0 := by
      have := mul_neg_of_neg_of_pos hneg h2
      linarith [show Cq * P ^ 2 * exp (-(Mc * log P)) = Cq * (P ^ 2 * exp (-(Mc * log P)))
        by ring]
    linarith
  -- derivatives on the strip and the maximum `Σ`
  obtain ⟨hd1, hd2⟩ := actual_strip_derivsM (Mc := Mc) (hcut := H.hcut) (lam := lam) (μ := μ) (a := a) R hν0 hPl
  have hcont : ContinuousOn (fun η => |stripS ν u v P η| + |stripS' ν u' v' P η|)
      (Icc (-(Mc * log P)) (Mc * log P)) := fun η hη =>
    ((hd1 η hη).continuousAt.abs.add (hd2 η hη).continuousAt.abs).continuousWithinAt
  obtain ⟨η₀, hη₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hZZ) hcont
  set Sg := |stripS ν u v P η₀| + |stripS' ν u' v' P η₀| with hSgdef
  have hSgall : ∀ η ∈ Icc (-(Mc * log P)) (Mc * log P),
      |stripS ν u v P η| + |stripS' ν u' v' P η| ≤ Sg := fun η hη => hmax hη
  have hSg0 : 0 ≤ Sg := by positivity
  have hSg1 : ∀ η ∈ Icc (-(Mc * log P)) (Mc * log P), |stripS ν u v P η| ≤ Sg :=
    fun η hη => le_trans (by linarith [abs_nonneg (stripS' ν u' v' P η)]) (hSgall η hη)
  -- `A₊`, the hot package and `K_h`
  set Ap := |-u (stripX P (Mc * log P)) + ν⁻¹ * v (stripX P (Mc * log P))| with hApdef
  have hAp0 : 0 ≤ Ap := abs_nonneg _
  have hAp : Ap ≤ Sg := hSg1 _ hZmem
  set Φ := (Ap + 18 * ν⁻¹ * S) * (575 * ν * P * exp (-((Mc * log P - 20) / 50))) +
    (Ap + 6 * ν⁻¹ * S) * exp (-(P / 50)) / (2 * a) with hΦdef
  have hΦ0 : 0 ≤ Φ := by rw [hΦdef]; positivity
  have hSp : ∀ t ≥ stripX P (Mc * log P), |v t| ≤ S * (1 + t) := fun t ht => hS t (hmp.trans ht)
  obtain ⟨hslopeH, hhot1, -⟩ := actual_hot_packageM (Mc := Mc) (Ap := Ap) (Φ := Φ) R H G hS0 hSp hApdef
    hΦdef hlam hμ1 hcond hcond2 hcond3 hcond4 hfsmall
  set Kh := 4 / (1 / 400 * P ^ 2) * ((3 * ν⁻¹ * (ν⁻¹ - 1) / 16 + ν⁻¹ * 3) * a ^ 2 * S +
    ν⁻¹ * (ν⁻¹ - 1) * a * Φ) with hKhdef
  have hKh : Kh ≤ clKhSM Mc a ν P * S + clKhGM Mc a ν P * Sg :=
    Kh_leM (Mc := Mc) ha0 H.hν1 H.hν2 hP0 hS0 hAp (by rw [hΦdef]; rfl)
  have hKh0 : 0 ≤ Kh := by
    have hL1 : 0 ≤ ν⁻¹ - 1 := by
      have : 1 ≤ ν⁻¹ := by rw [le_inv_comm₀ one_pos hν0, inv_one]; linarith [H.hν2]
      linarith
    rw [hKhdef]; positivity
  -- the slopes, `V` and the forcing bound `F̄`
  have hslopeI := actual_strip_slopeM (Mc := Mc) R H hu hu2 hv hv2 hSg1 (by linarith [hc]) has
  set X0 := |lam| * (1 + Np ^ 2) +
    Cq * P ^ 2 * exp (-(Mc * log P)) * P * (1 + ν⁻¹) * (1 + Np ^ 2) with hX0def
  have hX00 : 0 ≤ X0 := by rw [hX0def]; positivity
  set V := 2 * X0 / gw a 1 + 6 * ν * P * Sg + 3 * |lam| * S / a + Φ with hVdef
  have hV : ∀ t ∈ Icc (stripX P (-(Mc * log P))) 2, |v' t| ≤ V := by
    intro t ht
    rcases le_or_gt t (stripX P (Mc * log P)) with h | h
    · have h1 := hslopeI t ⟨ht.1, h⟩
      have : 0 ≤ 3 * |lam| * S / a := by positivity
      rw [hVdef]; linarith
    · have h1 := hslopeH t h.le
      have : 0 ≤ 2 * X0 / gw a 1 + 6 * ν * P * Sg := by positivity
      rw [hVdef]; linarith
  have hV0 : 0 ≤ V := by rw [hVdef]; positivity
  have hFall := actual_forcing_boundM (Mc := Mc) H hlam hμ1 hS0 hS hV
  set Fb := (4 * a * V + 162 * a ^ 2 * S) / P ^ 2 with hFbdef
  have hFb0 : 0 ≤ Fb := by rw [hFbdef]; positivity
  have hFI : ∀ η ∈ Icc (-(Mc * log P)) (Mc * log P), |stripF a ν lam μ v v' P η| ≤ Fb :=
    fun η hη => hFall η ⟨hη.1, by linarith [hη.2]⟩
  have hpc' : ∀ η ∈ Icc (-(Mc * log P)) (Mc * log P),
      |stripP a ν lam μ E F P η - stripQ η| ≤ clPcM Mc a P Cq := fun η hη =>
    strip_p_closeM (Mc := Mc) (lam := lam) H hlam hμ1 (by linarith) hη
  have hpc0 : 0 ≤ clPcM Mc a P Cq := clPc_nonnegM (Mc := Mc) (hMcnn := H.Mc_nonneg) (by linarith) hCq
  -- Step 5: the variation of parameters
  have hr := actual_strip_rboundM (Mc := Mc) (hcut := H.hcut) (u := u) H.hν1 H.hν2 ha0.le hPl hFI hpc' hSgall
  have hvar := hK (Mc * log P) (Fb + (2 * a / P + clPcM Mc a P Cq) * Sg) (stripS ν u v P)
    (stripS' ν u' v' P) _ (by linarith) hd1 hd2 hr
  set A := stripS ν u v P 20 * fundY2' 20 - stripS' ν u' v' P 20 * fundY2 20 with hAdef
  set T := Fb + (2 * a / P + clPcM Mc a P Cq) * Sg + |stripS ν u v P (Mc * log P)| +
    |stripS' ν u' v' P (Mc * log P)| with hTdef
  have hT0 : 0 ≤ T := by rw [hTdef]; positivity
  have hκ0 := clKap_nonnegM (Mc := Mc) (hMcnn := H.Mc_nonneg) (P := P) hK0
  have hR1 : Sg ≤ 2 * |A| + 2 * clKapM Mc P K * T := by
    obtain ⟨h1, h2⟩ := hvar η₀ hη₀
    have hy1 := abs_fundY1_le_one η₀
    have hy2 : |fundY1' η₀| ≤ 1 := by
      rw [abs_of_nonneg (fundY1'_nonneg η₀)]; linarith [fundY1'_le_half η₀]
    have e1 : |stripS ν u v P η₀| ≤ |A| + K * (1 + η₀ ^ 2) * T := by
      have h3 := abs_sub_abs_le_abs_sub (stripS ν u v P η₀) (A * fundY1 η₀)
      rw [abs_mul] at h3
      have : |A| * |fundY1 η₀| ≤ |A| := mul_le_of_le_one_right (abs_nonneg _) hy1
      linarith
    have e2 : |stripS' ν u' v' P η₀| ≤ |A| + K * (1 + |η₀|) * T := by
      have h3 := abs_sub_abs_le_abs_sub (stripS' ν u' v' P η₀) (A * fundY1' η₀)
      rw [abs_mul] at h3
      have : |A| * |fundY1' η₀| ≤ |A| := mul_le_of_le_one_right (abs_nonneg _) hy2
      linarith
    have habs : |η₀| ≤ Mc * log P := abs_le.mpr ⟨hη₀.1, hη₀.2⟩
    have hZ1 : Mc * log P ≤ (Mc * log P) ^ 2 := by nlinarith
    have b1 : K * (1 + η₀ ^ 2) * T ≤ clKapM Mc P K * T := by
      unfold clKapM
      have : η₀ ^ 2 ≤ (Mc * log P) ^ 2 := by
        rw [← sq_abs η₀]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have := mul_le_mul_of_nonneg_left (show 1 + η₀ ^ 2 ≤ 1 + (Mc * log P) ^ 2 by linarith) hK0
      exact mul_le_mul_of_nonneg_right this hT0
    have b2 : K * (1 + |η₀|) * T ≤ clKapM Mc P K * T := by
      unfold clKapM
      have := mul_le_mul_of_nonneg_left (show 1 + |η₀| ≤ 1 + (Mc * log P) ^ 2 by linarith) hK0
      exact mul_le_mul_of_nonneg_right this hT0
    rw [hSgdef]; linarith
  have hR2 : |stripS ν u v P 20| ≤ |A| + K * (1 + 20 ^ 2) * T := by
    obtain ⟨h1, -⟩ := hvar 20 h20mem
    have hy1 := abs_fundY1_le_one 20
    have h3 := abs_sub_abs_le_abs_sub (stripS ν u v P 20) (A * fundY1 20)
    rw [abs_mul] at h3
    have : |A| * |fundY1 20| ≤ |A| := mul_le_of_le_one_right (abs_nonneg _) hy1
    linarith
  -- Steps 3–4: the endpoint
  have hend := actual_strip_endpointM (Mc := Mc) R H hlam hcond hμ1 hP5 hPa hFb0 (by linarith) (by linarith)
    (fun η hη => hFall η ⟨by linarith [hη.1], hη.2⟩)
  have hs2 : |stripS ν u v P (innerC0 + P)| ≤ Ap + 3 ^ 5 * Kh := by
    have e : stripX P (innerC0 + P) = 2 := by unfold stripX; field_simp; ring
    have h := hhot1 2 hξ2
    have e5 : (1 + (2 : ℝ)) ^ 5 = 3 ^ 5 := by norm_num
    rw [e5] at h
    unfold stripS; rw [e]
    have : Kh * 3 ^ 5 = 3 ^ 5 * Kh := by ring
    rw [hKhdef] at this ⊢
    linarith
  have h3 := T_massage (T := T) (A := |A|) rfl hend hR2 hs2 hAp hKh hFbdef hVdef hΦdef ha0 hP0
    hm1 hν0 (exp_pos _).le (exp_pos _).le (exp_pos _).le (by positivity) (exp_pos _).le hL0 hS0
    hSg0 hAp0 (abs_nonneg _) (abs_nonneg _) hK0 hKh0
  have h3' : T ≤ clα₂M Mc a ν P Cq * Sg + clα₃M Mc P * |A| + clα₄M Mc P K * T +
      clβ₂ a ν P * (X0 / (ν * P * gw a 1)) + clγ₂M Mc a ν P lam * S := h3
  -- the absorption of `T` (with `A = Lα` kept)
  have hα₂0 := clα₂_nonnegM (Mc := Mc) (hMcnn := H.Mc_nonneg) (P := P) ha0 H.hν1 H.hν2 (by linarith) hCq
  have hα₃0 := clα₃_nonnegM (Mc := Mc) (hMcnn := H.Mc_nonneg) P
  have hα₄0 : 0 ≤ clα₄M Mc P K := by
    have := clα₃_nonnegM (Mc := Mc) (hMcnn := H.Mc_nonneg) P
    unfold clα₄M; unfold clα₃M at this; positivity
  have hκα : 2 * clKapM Mc P K * clα₂M Mc a ν P Cq + clα₄M Mc P K ≤ 1 / 2 := by
    have p1 : 0 ≤ clKapM Mc P K * clα₂M Mc a ν P Cq := mul_nonneg hκ0 hα₂0
    have p2 : 0 ≤ 17 * clKapM Mc P K * clα₃M Mc P := by positivity
    have e1 : 36 * clKapM Mc P K * clα₂M Mc a ν P Cq = 36 * (clKapM Mc P K * clα₂M Mc a ν P Cq) := by
      ring
    have e2 : 2 * clKapM Mc P K * clα₂M Mc a ν P Cq = 2 * (clKapM Mc P K * clα₂M Mc a ν P Cq) := by
      ring
    linarith only [hθ, p1, p2, e1, e2]
  have hT1 : T ≤ clα₂M Mc a ν P Cq * (2 * |A| + 2 * clKapM Mc P K * T) + clα₃M Mc P * |A| +
      clα₄M Mc P K * T + clβ₂ a ν P * (X0 / (ν * P * gw a 1)) + clγ₂M Mc a ν P lam * S := by
    have := mul_le_mul_of_nonneg_left hR1 hα₂0
    linarith
  have hTfin : T ≤ 2 * ((2 * clα₂M Mc a ν P Cq + clα₃M Mc P) * |A| +
      clβ₂ a ν P * (X0 / (ν * P * gw a 1)) + clγ₂M Mc a ν P lam * S) := by
    have hT2 : (2 * clKapM Mc P K * clα₂M Mc a ν P Cq + clα₄M Mc P K) * T ≤ 1 / 2 * T :=
      mul_le_mul_of_nonneg_right hκα hT0
    have e : clα₂M Mc a ν P Cq * (2 * |A| + 2 * clKapM Mc P K * T) + clα₃M Mc P * |A| +
        clα₄M Mc P K * T + clβ₂ a ν P * (X0 / (ν * P * gw a 1)) + clγ₂M Mc a ν P lam * S =
        (2 * clα₂M Mc a ν P Cq + clα₃M Mc P) * |A| +
          (2 * clKapM Mc P K * clα₂M Mc a ν P Cq + clα₄M Mc P K) * T +
          clβ₂ a ν P * (X0 / (ν * P * gw a 1)) + clγ₂M Mc a ν P lam * S := by ring
    linarith only [hT1, hT2, e]
  refine ⟨T, hT0, fun η hη => hvar η hη, ?_, fun η hη => (hSgall η hη).trans hR1, hTfin⟩
  rw [hTdef]
  have : 0 ≤ Fb + (2 * a / P + clPcM Mc a P Cq) * Sg := by positivity
  linarith
end StripAlpha

end ThermoBlowup
