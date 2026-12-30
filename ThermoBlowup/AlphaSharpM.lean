/-
Copyright (c) 2026. All rights reserved.

**Lemma `directv4:lem:alpha` (the sharp form)**, at every strip width `M ≥ 100`.

Under the assumptions of Theorem `directv4:thm:B`, the inner-mode coefficient `α` of
Lemma `directv4:lem:strip` satisfies
`|α| ≤ (2 + o(1))|λ||∫_0^∞ mψ_v|/(Pm(1)) + N(a)[P^{-2}S_v + P^{-1}|λ|‖ψ‖ + P^{3-M}‖ψ‖]`
and in particular `|α| ≤ N(a)[|λ|‖ψ‖ + P^{-2}S_v + P^{3-M}‖ψ‖]`.

The proof splits `(G2)` (`AlphaPreM.lean`) and absorbs the terms that carry `|α|` through `Σ`,
`A₊`, `K_h` and the strip remainder `T` (`StripAlphaM.lean`), each with a factor `N(a)/P`.
-/
import ThermoBlowup.AlphaPreM
import ThermoBlowup.StripAlphaFamilyM

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

variable {Mc : ℝ}

section StripHot

variable {a ν lam μ P Cq : ℝ} {E F f f' u u' v v' : ℝ → ℝ}

set_option maxHeartbeats 4000000 in
/-- **Lemma `directv4:lem:strip` with the inner mode kept, and the hot data** for the actual row: as
`actual_strip_alphaM`, together with `A₊ ≤ T`, `K_h ≤ k_S S + k_Σ Σ` and
`|ς| ≤ A₊ + K_h(1 + ξ)⁵` on `[ξ₊, ∞)`. -/
theorem actual_strip_hotM (R : RowODE a ν lam μ E F u u' v v')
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
    ∃ T Ap Kh : ℝ, 0 ≤ T ∧ 0 ≤ Ap ∧ 0 ≤ Kh ∧
      (∀ η ∈ Icc (-(Mc * log P)) (Mc * log P),
        |stripS ν u v P η - (stripS ν u v P 20 * fundY2' 20 - stripS' ν u' v' P 20 * fundY2 20) *
            fundY1 η| ≤ K * (1 + η ^ 2) * T) ∧
      (∀ η ∈ Icc (-(Mc * log P)) (Mc * log P), |stripS ν u v P η| + |stripS' ν u' v' P η| ≤
        2 * |stripS ν u v P 20 * fundY2' 20 - stripS' ν u' v' P 20 * fundY2 20| +
          2 * clKapM Mc P K * T) ∧
      T ≤ 2 * ((2 * clα₂M Mc a ν P Cq + clα₃M Mc P) *
          |stripS ν u v P 20 * fundY2' 20 - stripS' ν u' v' P 20 * fundY2 20| +
        clβ₂ a ν P * ((|lam| * (1 + Np ^ 2) +
          Cq * P ^ 2 * exp (-(Mc * log P)) * P * (1 + ν⁻¹) * (1 + Np ^ 2)) / (ν * P * gw a 1)) +
        clγ₂M Mc a ν P lam * S) ∧
      Ap ≤ T ∧
      Kh ≤ clKhSM Mc a ν P * S + clKhGM Mc a ν P *
        (2 * |stripS ν u v P 20 * fundY2' 20 - stripS' ν u' v' P 20 * fundY2 20| +
          2 * clKapM Mc P K * T) ∧
      (∀ x ≥ stripX P (Mc * log P), |-u x + ν⁻¹ * v x| ≤ Ap + Kh * (1 + x) ^ 5) := by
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
  have hendT : |stripS ν u v P (Mc * log P)| + |stripS' ν u' v' P (Mc * log P)| ≤ T := by
    rw [hTdef]
    have : 0 ≤ Fb + (2 * a / P + clPcM Mc a P Cq) * Sg := by positivity
    linarith
  have hApT : Ap ≤ T := by
    have e : Ap = |stripS ν u v P (Mc * log P)| := by rw [hApdef]; rfl
    rw [e]; linarith [abs_nonneg (stripS' ν u' v' P (Mc * log P))]
  have hG0 : 0 ≤ clKhGM Mc a ν P := by
    have hL1 : 0 ≤ ν⁻¹ - 1 := by
      have : 1 ≤ ν⁻¹ := by rw [le_inv_comm₀ one_pos hν0, inv_one]; linarith [H.hν2]
      linarith
    have : 0 ≤ clRhoM Mc ν P := by unfold clRhoM; positivity
    unfold clKhGM clTau; positivity
  have hKh' : Kh ≤ clKhSM Mc a ν P * S + clKhGM Mc a ν P * (2 * |A| + 2 * clKapM Mc P K * T) := by
    have := mul_le_mul_of_nonneg_left hR1 hG0
    linarith
  exact ⟨T, Ap, Kh, hT0, hAp0, hKh0, fun η hη => (hvar η hη).1,
    fun η hη => (hSgall η hη).trans hR1, hTfin, hApT, hKh', hhot1⟩
end StripHot

/-- The absorption in Lemma `directv4:lem:alpha`: from the split of `(G2)`, `Σ ≤ 2X + 2κT`,
`A₊ ≤ T`, `K_h ≤ k_S S + k_Σ(2X + 2κT)` and `T ≤ N_T(Xq + L + Sq²)`, the terms carrying `X = |A|`
are collected with the coefficient `2(a₁ + a₂N_T q)`. -/
lemma alpha_absorb_sharp {m X LJ Sg T Ap Kh S Sc a St δE κ ρ τ kS kG NT q L : ℝ}
    (hm : 0 < m) (ha : 0 ≤ a) (hSt : 0 ≤ St) (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ)
    (hkG : 0 ≤ kG) (hKh0 : 0 ≤ Kh)
    (hrel : m * X / 2 ≤ LJ + m * (6 * a * St * Sg + X * δE + 2 * κ * T + ρ * (Ap + 243 * Kh) +
      τ * (Ap + Kh)) + Sc)
    (hSg : Sg ≤ 2 * X + 2 * κ * T) (hAp : Ap ≤ T) (hKh : Kh ≤ kS * S + kG * (2 * X + 2 * κ * T))
    (hT : T ≤ NT * (X * q + L + S * q ^ 2)) :
    X * (1 - 2 * ((12 * a * St + δE + 486 * kG * (ρ + τ)) +
        (12 * a * St * κ + 2 * κ + (ρ + τ) * (1 + 486 * kG * κ)) * NT * q)) ≤
      2 * LJ / m + 2 * (12 * a * St * κ + 2 * κ + (ρ + τ) * (1 + 486 * kG * κ)) * NT * L +
        2 * ((12 * a * St * κ + 2 * κ + (ρ + τ) * (1 + 486 * kG * κ)) * NT * q ^ 2 +
          243 * kS * (ρ + τ)) * S + 2 * Sc / m := by
  set Q := 6 * a * St * Sg + X * δE + 2 * κ * T + ρ * (Ap + 243 * Kh) + τ * (Ap + Kh) with hQ
  have h1 : X / 2 ≤ LJ / m + Q + Sc / m := by
    have e : m * (LJ / m + Q + Sc / m) = LJ + m * Q + Sc := by field_simp
    have : m * (X / 2) ≤ m * (LJ / m + Q + Sc / m) := by
      rw [e]; linarith
    exact le_of_mul_le_mul_left this hm
  set a₂ := 12 * a * St * κ + 2 * κ + (ρ + τ) * (1 + 486 * kG * κ) with ha₂
  have ha₂0 : 0 ≤ a₂ := by positivity
  have e1 : 6 * a * St * Sg ≤ 6 * a * St * (2 * X + 2 * κ * T) :=
    mul_le_mul_of_nonneg_left hSg (by positivity)
  have e2 : ρ * (Ap + 243 * Kh) + τ * (Ap + Kh) ≤
      (ρ + τ) * T + 243 * (ρ + τ) * (kS * S + kG * (2 * X + 2 * κ * T)) := by
    have hρτ : 0 ≤ ρ + τ := by positivity
    linear_combination (ρ + τ) * hAp + 243 * (ρ + τ) * hKh + (242 * τ) * hKh0
  have hQb : Q ≤ (12 * a * St + δE + 486 * kG * (ρ + τ)) * X + a₂ * T +
      243 * kS * (ρ + τ) * S := by
    rw [hQ, ha₂]
    linear_combination e1 + e2
  have hT' : a₂ * T ≤ a₂ * (NT * (X * q + L + S * q ^ 2)) := mul_le_mul_of_nonneg_left hT ha₂0
  linear_combination 2 * h1 + 2 * hQb + 2 * hT'

section Coeffs

/-- `a₁ ≤ 100Y¹³q` from the bounds on its pieces. -/
lemma alpha_a1_arith {a St δE kG B Y q : ℝ} (ha0 : 0 ≤ a) (haY : a ≤ Y) (hSt0 : 0 ≤ St)
    (hSt : St ≤ Y ^ 2 * q) (hδE : δE ≤ 82 * Y ^ 13 * q) (hkG0 : 0 ≤ kG) (hkG : kG ≤ 10 ^ 7 * Y * q ^ 3)
    (hB0 : 0 ≤ B) (hB : B ≤ 1440 * Y * q ^ 2) (hY1 : 1 ≤ Y) (hq0 : 0 < q) (hq7 : q ≤ 1 / 10 ^ 7) :
    12 * a * St + δE + 486 * kG * B ≤ 100 * Y ^ 13 * q := by
  have hY0 : 0 ≤ Y := by linarith
  have k1 : a * St ≤ Y * (Y ^ 2 * q) := mul_le_mul haY hSt hSt0 hY0
  have k2 : kG * B ≤ (10 ^ 7 * Y * q ^ 3) * (1440 * Y * q ^ 2) := mul_le_mul hkG hB hB0 (by positivity)
  have hq4 : q ^ 4 ≤ 1 / 10 ^ 28 := by
    calc q ^ 4 ≤ (1 / 10 ^ 7) ^ 4 := pow_le_pow_left₀ hq0.le hq7 4
      _ = 1 / 10 ^ 28 := by norm_num
  have hY3 : Y ^ 3 ≤ Y ^ 13 := pow_le_pow_right₀ hY1 (by norm_num)
  have hY2 : Y ^ 2 ≤ Y ^ 13 := pow_le_pow_right₀ hY1 (by norm_num)
  have e1 : Y * (Y ^ 2 * q) = Y ^ 3 * q := by ring
  have e2 : (10 ^ 7 * Y * q ^ 3) * (1440 * Y * q ^ 2) = (1440 * 10 ^ 7 * q ^ 4) * (Y ^ 2 * q) := by ring
  have hc : 486 * (1440 * 10 ^ 7 * q ^ 4) ≤ 1 := by
    have : 486 * (1440 * 10 ^ 7 * q ^ 4) ≤ 486 * (1440 * 10 ^ 7 * (1 / 10 ^ 28)) := by gcongr
    linarith
  have hYq2 : 0 ≤ Y ^ 2 * q := by positivity
  have k3 : 486 * (kG * B) ≤ Y ^ 2 * q := by
    have := mul_le_mul_of_nonneg_left k2 (by norm_num : (0 : ℝ) ≤ 486)
    rw [e2] at this
    have h4 : 486 * ((1440 * 10 ^ 7 * q ^ 4) * (Y ^ 2 * q)) = (486 * (1440 * 10 ^ 7 * q ^ 4)) * (Y ^ 2 * q) := by ring
    rw [h4] at this
    have h5 := mul_le_mul_of_nonneg_right hc hYq2
    linarith
  have k4 : Y ^ 3 * q ≤ Y ^ 13 * q := mul_le_mul_of_nonneg_right hY3 hq0.le
  have k5 : Y ^ 2 * q ≤ Y ^ 13 * q := mul_le_mul_of_nonneg_right hY2 hq0.le
  have e3 : 12 * a * St = 12 * (a * St) := by ring
  have e4 : 486 * kG * B = 486 * (kG * B) := by ring
  rw [e3, e4]
  rw [e1] at k1
  have e5 : 100 * Y ^ 13 * q = 100 * (Y ^ 13 * q) := by ring
  have e6 : 82 * Y ^ 13 * q = 82 * (Y ^ 13 * q) := by ring
  rw [e5]; rw [e6] at hδE
  linarith

/-- `a₂ ≤ 7Y⁸` from the bounds on its pieces. -/
lemma alpha_a2_arith {a St κ kG B Y q : ℝ} (ha0 : 0 ≤ a) (haY : a ≤ Y) (hSt0 : 0 ≤ St)
    (hSt : St ≤ Y ^ 2 * q) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 2 * Y ^ 5) (hkG0 : 0 ≤ kG)
    (hkG : kG ≤ 10 ^ 7 * Y * q ^ 3) (hB0 : 0 ≤ B) (hB : B ≤ 1440 * Y * q ^ 2) (hY1 : 1 ≤ Y)
    (hq0 : 0 < q) (hq7 : q ≤ 1 / 10 ^ 7) :
    12 * a * St * κ + 2 * κ + B * (1 + 486 * kG * κ) ≤ 7 * Y ^ 8 := by
  have hY0 : 0 ≤ Y := by linarith
  have hq5 : q ^ 5 ≤ 1 / 10 ^ 35 := by
    calc q ^ 5 ≤ (1 / 10 ^ 7) ^ 5 := pow_le_pow_left₀ hq0.le hq7 5
      _ = 1 / 10 ^ 35 := by norm_num
  have hq2 : q ^ 2 ≤ 1 / 10 ^ 14 := by
    calc q ^ 2 ≤ (1 / 10 ^ 7) ^ 2 := pow_le_pow_left₀ hq0.le hq7 2
      _ = 1 / 10 ^ 14 := by norm_num
  have hY5 : Y ^ 5 ≤ Y ^ 8 := pow_le_pow_right₀ hY1 (by norm_num)
  have hY7 : Y ^ 7 ≤ Y ^ 8 := pow_le_pow_right₀ hY1 (by norm_num)
  have hYY : Y ≤ Y ^ 8 := by
    calc Y = Y ^ 1 := (pow_one Y).symm
      _ ≤ Y ^ 8 := pow_le_pow_right₀ hY1 (by norm_num)
  -- `12aΣ̃κ ≤ Y⁸`
  have k1 : a * St * κ ≤ Y * (Y ^ 2 * q) * (2 * Y ^ 5) :=
    mul_le_mul (mul_le_mul haY hSt hSt0 hY0) hκ hκ0 (by positivity)
  have e1 : Y * (Y ^ 2 * q) * (2 * Y ^ 5) = (2 * q) * Y ^ 8 := by ring
  have hq24 : 12 * (2 * q) ≤ 1 := by linarith
  have hY80 : 0 ≤ Y ^ 8 := by positivity
  have k1' : 12 * (a * St * κ) ≤ Y ^ 8 := by
    rw [e1] at k1
    have := mul_le_mul_of_nonneg_right hq24 hY80
    nlinarith
  -- `B(1 + 486k_Σκ) ≤ 2Y⁸`
  have k2 : B * (kG * κ) ≤ (1440 * Y * q ^ 2) * ((10 ^ 7 * Y * q ^ 3) * (2 * Y ^ 5)) :=
    mul_le_mul hB (mul_le_mul hkG hκ hκ0 (by positivity)) (by positivity) (by positivity)
  have e2 : (1440 * Y * q ^ 2) * ((10 ^ 7 * Y * q ^ 3) * (2 * Y ^ 5)) =
      (2880 * 10 ^ 7 * q ^ 5) * Y ^ 7 := by ring
  have hc2 : 486 * (2880 * 10 ^ 7 * q ^ 5) ≤ 1 := by
    have : 486 * (2880 * 10 ^ 7 * q ^ 5) ≤ 486 * (2880 * 10 ^ 7 * (1 / 10 ^ 35)) := by gcongr
    linarith
  have hY70 : 0 ≤ Y ^ 7 := by positivity
  have k2' : 486 * (B * (kG * κ)) ≤ Y ^ 8 := by
    rw [e2] at k2
    have h1 := mul_le_mul_of_nonneg_right hc2 hY70
    have h2 : 486 * ((2880 * 10 ^ 7 * q ^ 5) * Y ^ 7) = (486 * (2880 * 10 ^ 7 * q ^ 5)) * Y ^ 7 := by
      ring
    linarith
  have k3 : B ≤ Y ^ 8 := by
    have hc3 : 1440 * q ^ 2 ≤ 1 := by linarith
    have : 1440 * Y * q ^ 2 = (1440 * q ^ 2) * Y := by ring
    have h1 := mul_le_mul_of_nonneg_right hc3 hY0
    linarith
  have e3 : 12 * a * St * κ + 2 * κ + B * (1 + 486 * kG * κ) =
      12 * (a * St * κ) + 2 * κ + B + 486 * (B * (kG * κ)) := by ring
  rw [e3]
  linarith

/-- `a₃ ≤ Y³q²` from the bounds on its pieces. -/
lemma alpha_a3_arith {kS B Y q : ℝ} (hkS0 : 0 ≤ kS) (hkS : kS ≤ 2 * 10 ^ 4 * Y ^ 2 * q ^ 2)
    (hB0 : 0 ≤ B) (hB : B ≤ 1440 * Y * q ^ 2) (hY1 : 1 ≤ Y) (hq0 : 0 < q) (hq7 : q ≤ 1 / 10 ^ 7) :
    243 * kS * B ≤ Y ^ 3 * q ^ 2 := by
  have hY0 : 0 ≤ Y := by linarith
  have hq2 : q ^ 2 ≤ 1 / 10 ^ 14 := by
    calc q ^ 2 ≤ (1 / 10 ^ 7) ^ 2 := pow_le_pow_left₀ hq0.le hq7 2
      _ = 1 / 10 ^ 14 := by norm_num
  have k1 : kS * B ≤ (2 * 10 ^ 4 * Y ^ 2 * q ^ 2) * (1440 * Y * q ^ 2) :=
    mul_le_mul hkS hB hB0 (by positivity)
  have e1 : (2 * 10 ^ 4 * Y ^ 2 * q ^ 2) * (1440 * Y * q ^ 2) = (2880 * 10 ^ 4 * q ^ 2) * (Y ^ 3 * q ^ 2) := by
    ring
  have hc : 243 * (2880 * 10 ^ 4 * q ^ 2) ≤ 1 := by
    have : 243 * (2880 * 10 ^ 4 * q ^ 2) ≤ 243 * (2880 * 10 ^ 4 * (1 / 10 ^ 14)) := by gcongr
    linarith
  have hYq : 0 ≤ Y ^ 3 * q ^ 2 := by positivity
  rw [e1] at k1
  have h1 := mul_le_mul_of_nonneg_right hc hYq
  have e2 : 243 * kS * B = 243 * (kS * B) := by ring
  have e3 : 243 * ((2880 * 10 ^ 4 * q ^ 2) * (Y ^ 3 * q ^ 2)) =
      (243 * (2880 * 10 ^ 4 * q ^ 2)) * (Y ^ 3 * q ^ 2) := by ring
  rw [e2]
  linarith

variable {Mc a ν P : ℝ}

/-- `δ_E = 2Zc + C_Ve^{-Z/√2} ≤ 82Y¹³/P`. -/
lemma alpha_dE_le (hMc : 100 ≤ Mc) (h : Regime a ν P) {K Cq : ℝ} (hK : 0 ≤ K) (hCq : 0 ≤ Cq)
    (hPbig : thmBD Mc K Cq * (a + 1) ^ 12 ≤ P) :
    2 * (Mc * log P) * (Cq * a ^ 6 / P * (1 + Mc * log P) *
        (1 / 2 + (6 + |innerC0| + Mc * log P) + Cq * a ^ 6 / P * (1 + Mc * log P))) +
        (Cplus + 2 * (6 + |innerC0|) * exp (-innerC0)) * exp (-(Mc * log P / √2)) ≤
      82 * thmBY Mc K Cq a ^ 13 * P⁻¹ := by
  obtain ⟨hY1, -, -, hYM, -, hYC, hYa⟩ := thmBY_facts hMc hK hCq h.a0.le
  have hP0 := h.P0
  have ha0 := h.a0
  have hZ := cutM_le hMc h
  have hZ0 : 0 ≤ Mc * log P := mul_nonneg (by linarith) h.logP0
  have hδ := cond_delta hMc h hK hCq hPbig
  set δ := Cq * a ^ 6 / P * (1 + Mc * log P) with hδdef
  have hδ0 : 0 ≤ δ := by positivity
  have hc := innerC0_bounds
  have habs : |innerC0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have hδb := delta_le hMc h hCq
  have hMa : 0 ≤ Mc * a := by positivity
  have h2 : 1 / 2 + (6 + |innerC0| + Mc * log P) + δ ≤ 11 * Mc * (a + 1) := by
    have e : 11 * Mc * (a + 1) = 11 * (Mc * a) + 11 * Mc := by ring
    rw [e]; linarith
  have h3 : 2 * (Mc * log P) ≤ 2 * Mc * (a + 1) := by
    have e : 2 * Mc * (a + 1) = 2 * (Mc * a) + 2 * Mc := by ring
    rw [e]; linarith
  have h1 : 2 * (Mc * log P) * (δ * (1 / 2 + (6 + |innerC0| + Mc * log P) + δ)) ≤
      22 * (Mc ^ 3 * Cq) * (a + 1) ^ 9 / P := by
    calc 2 * (Mc * log P) * (δ * (1 / 2 + (6 + |innerC0| + Mc * log P) + δ)) ≤
          (2 * Mc * (a + 1)) * ((Mc * Cq * (a + 1) ^ 7 / P) * (11 * Mc * (a + 1))) := by
          apply mul_le_mul h3 _ (by positivity) (by positivity)
          exact mul_le_mul hδb h2 (by positivity) (by positivity)
      _ = 22 * (Mc ^ 3 * Cq) * (a + 1) ^ 9 / P := by ring
  set Y := thmBY Mc K Cq a with hYdef
  have hY0 : 0 ≤ Y := by linarith
  have hq0 : 0 < P⁻¹ := inv_pos.mpr hP0
  have h1' : 22 * (Mc ^ 3 * Cq) * (a + 1) ^ 9 / P ≤ 22 * Y ^ 13 * P⁻¹ := by
    rw [div_eq_mul_inv]
    have k1 : Mc ^ 3 ≤ Y ^ 3 := pow_le_pow_left₀ (by linarith) hYM 3
    have k2 : (a + 1) ^ 9 ≤ Y ^ 9 := pow_le_pow_left₀ (by linarith) hYa 9
    have k3 : Cq ≤ Y := by linarith
    have k4 : Mc ^ 3 * Cq * (a + 1) ^ 9 ≤ Y ^ 3 * Y * Y ^ 9 := by gcongr
    have e : Y ^ 3 * Y * Y ^ 9 = Y ^ 13 := by ring
    have : 22 * (Mc ^ 3 * Cq) * (a + 1) ^ 9 ≤ 22 * Y ^ 13 := by
      have e2 : 22 * (Mc ^ 3 * Cq) * (a + 1) ^ 9 = 22 * (Mc ^ 3 * Cq * (a + 1) ^ 9) := by ring
      rw [e2]; linarith
    exact mul_le_mul_of_nonneg_right this hq0.le
  have hCV1 := CV_le
  have hCV2 : exp (-(Mc * log P / √2)) ≤ exp (-(100 * log P / √2)) := by
    apply exp_le_exp.mpr
    have := cutM_ge hMc h.logP0
    have hs : 0 < √2 := by positivity
    have : 100 * log P / √2 ≤ Mc * log P / √2 := div_le_div_of_nonneg_right this hs.le
    linarith
  have hCV3 := exp_cutsqrt2 h.P1
  have hCV : (Cplus + 2 * (6 + |innerC0|) * exp (-innerC0)) * exp (-(Mc * log P / √2)) ≤
      60 * (1 / P ^ 2) := mul_le_mul hCV1 (hCV2.trans hCV3) (exp_pos _).le (by norm_num)
  have hq2 : 60 * (1 / P ^ 2) ≤ 60 * Y ^ 13 * P⁻¹ := by
    have hY13 : 1 ≤ Y ^ 13 := one_le_pow₀ hY1
    have hP1 := h.P1
    have : 1 / P ^ 2 ≤ P⁻¹ := by
      rw [one_div]; exact inv_anti₀ hP0 (by nlinarith)
    have e : 60 * Y ^ 13 * P⁻¹ = 60 * (Y ^ 13 * P⁻¹) := by ring
    rw [e]
    have : P⁻¹ ≤ Y ^ 13 * P⁻¹ := le_mul_of_one_le_left hq0.le hY13
    linarith
  have e : 2 * (Mc * log P) * (δ * (1 / 2 + (6 + |innerC0| + Mc * log P) + δ)) =
      2 * (Mc * log P) * (Cq * a ^ 6 / P * (1 + Mc * log P) *
        (1 / 2 + (6 + |innerC0| + Mc * log P) + Cq * a ^ 6 / P * (1 + Mc * log P))) := rfl
  have e2 : 82 * Y ^ 13 * P⁻¹ = 22 * Y ^ 13 * P⁻¹ + 60 * Y ^ 13 * P⁻¹ := by ring
  rw [e2]
  linarith

/-- The coefficients of the absorption are small: with `q = 1/P`, `a₁ ≤ 100Y¹³q`, `a₂ ≤ 7Y⁸`
and `a₃ ≤ Y³q²`. -/
lemma alpha_coeffs_le (hMc : 100 ≤ Mc) (h : Regime a ν P) {K Cq : ℝ} (hK : 0 ≤ K) (hCq : 0 ≤ Cq)
    (hPbig : thmBD Mc K Cq * (a + 1) ^ 12 ≤ P) :
    12 * a * clStM Mc P + (2 * (Mc * log P) * (Cq * a ^ 6 / P * (1 + Mc * log P) *
        (1 / 2 + (6 + |innerC0| + Mc * log P) + Cq * a ^ 6 / P * (1 + Mc * log P))) +
        (Cplus + 2 * (6 + |innerC0|) * exp (-innerC0)) * exp (-(Mc * log P / √2))) +
        486 * clKhGM Mc a ν P * (clRho'M Mc P + 240 * clTau P * clM4) ≤
      100 * thmBY Mc K Cq a ^ 13 * P⁻¹ ∧
    12 * a * clStM Mc P * clKapM Mc P K + 2 * clKapM Mc P K +
        (clRho'M Mc P + 240 * clTau P * clM4) * (1 + 486 * clKhGM Mc a ν P * clKapM Mc P K) ≤
      7 * thmBY Mc K Cq a ^ 8 ∧
    243 * clKhSM Mc a ν P * (clRho'M Mc P + 240 * clTau P * clM4) ≤
      thmBY Mc K Cq a ^ 3 * P⁻¹ ^ 2 := by
  obtain ⟨hY1, -, hY4, hYM, hYK, hYC, hYa⟩ := thmBY_facts hMc hK hCq h.a0.le
  have hδE := alpha_dE_le hMc h hK hCq hPbig
  set Y := thmBY Mc K Cq a with hYdef
  have hP0 := h.P0
  have hP7 : 10 ^ 7 ≤ P := h.hP
  have ha0 := h.a0
  have hY0 : 0 ≤ Y := by linarith
  set q := P⁻¹ with hqdef
  have hq0 : 0 < q := inv_pos.mpr hP0
  have hq7 : q ≤ 1 / 10 ^ 7 := by
    rw [hqdef, one_div]; exact inv_anti₀ (by norm_num) hP7
  have hdiv : ∀ x : ℝ, x / P = x * q := fun x => by rw [hqdef, div_eq_mul_inv]
  have hdiv2 : ∀ x : ℝ, x / P ^ 2 = x * q ^ 2 := fun x => by rw [hqdef, div_eq_mul_inv, inv_pow]
  have hdiv3 : ∀ x : ℝ, x / P ^ 3 = x * q ^ 3 := fun x => by rw [hqdef, div_eq_mul_inv, inv_pow]
  -- the pieces
  have hM4 := clM4_nonneg
  have hM4Y : clM4 ≤ Y := by linarith
  have hρ := clRho'M_le hMc h
  rw [hdiv2] at hρ
  have hρ0 : 0 ≤ clRho'M Mc P := by unfold clRho'M; positivity
  have hτ := clTau_le h
  rw [hdiv2, one_mul] at hτ
  have hτ0 : 0 ≤ clTau P := by unfold clTau; positivity
  have hB0 : 0 ≤ clRho'M Mc P + 240 * clTau P * clM4 := by positivity
  have hB : clRho'M Mc P + 240 * clTau P * clM4 ≤ 1440 * Y * q ^ 2 := by
    have h2 : clTau P * clM4 ≤ q ^ 2 * Y := mul_le_mul hτ hM4Y hM4 (by positivity)
    have hq20 : 0 ≤ q ^ 2 := by positivity
    have h3 : 1200 * q ^ 2 ≤ 1200 * (Y * q ^ 2) := by
      have := mul_le_mul_of_nonneg_right hY1 hq20
      linarith
    have e : 1440 * Y * q ^ 2 = 1200 * (Y * q ^ 2) + 240 * (q ^ 2 * Y) := by ring
    have e2 : 240 * clTau P * clM4 = 240 * (clTau P * clM4) := by ring
    rw [e, e2]; linarith
  have hkG := clKhGM_le hMc h (ν := ν)
  rw [hdiv3] at hkG
  have hkG0 := clKhGM_nonneg' h (Mc := Mc) (ν := ν)
  have hkG' : clKhGM Mc a ν P ≤ 10 ^ 7 * Y * q ^ 3 := by
    refine hkG.trans ?_
    have : 10 ^ 7 * (a + 1) ≤ 10 ^ 7 * Y := by linarith
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hkS := clKhSM_le hMc h (ν := ν)
  rw [hdiv2] at hkS
  have hkS0 := clKhSM_nonneg' h (Mc := Mc) (ν := ν)
  have hkS' : clKhSM Mc a ν P ≤ 2 * 10 ^ 4 * Y ^ 2 * q ^ 2 := by
    refine hkS.trans ?_
    have h1 : (a + 1) ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ (by linarith) hYa 2
    have : 2 * 10 ^ 4 * (a + 1) ^ 2 ≤ 2 * 10 ^ 4 * Y ^ 2 := by linarith
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hκ := clKapM_le hMc h hK (ν := ν)
  have hκ0 := clKapM_nonneg' hMc h hK (ν := ν)
  have hκ' : clKapM Mc P K ≤ 2 * Y ^ 5 := by
    refine hκ.trans ?_
    have h1 : Mc ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ (by linarith) hYM 2
    have h2 : (a + 1) ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ (by linarith) hYa 2
    have h3 : K ≤ Y := by linarith
    calc 2 * Mc ^ 2 * K * (a + 1) ^ 2 ≤ 2 * Y ^ 2 * Y * Y ^ 2 := by gcongr
      _ = 2 * Y ^ 5 := by ring
  have hSt := clStM_le hMc h
  rw [hdiv] at hSt
  have hSt0 := clStM_nonneg' hMc h
  have hSt' : clStM Mc P ≤ Y ^ 2 * q := by
    refine hSt.trans ?_
    have h1 : Mc * (a + 1) ≤ Y * Y := mul_le_mul hYM hYa (by linarith) hY0
    have : Mc * (a + 1) ≤ Y ^ 2 := by rw [sq]; exact h1
    exact mul_le_mul_of_nonneg_right this hq0.le
  have haY : a ≤ Y := by linarith
  exact ⟨alpha_a1_arith ha0.le haY hSt0 hSt' hδE hkG0 hkG' hB0 hB hY1 hq0 hq7,
    alpha_a2_arith ha0.le haY hSt0 hSt' hκ0 hκ' hkG0 hkG' hB0 hB hY1 hq0 hq7,
    alpha_a3_arith hkS0 hkS' hB0 hB hY1 hq0 hq7⟩

/-- The last step of the absorption: `(1 - 5·10⁹Y¹⁹q)X ≤ 2|λ||J|/m + 5·10⁹Y¹⁹(|λ|q + Sq² + P³e^{-Z})`. -/
lemma alpha_final_sharp {X LJm a₁ a₂ a₃ NT L S Scm Y q lamq E2 E3 : ℝ}
    (hmain : X * (1 - 2 * (a₁ + a₂ * NT * q)) ≤ LJm + 2 * a₂ * NT * L + 2 * (a₂ * NT * q ^ 2 + a₃) * S +
      Scm)
    (hX : 0 ≤ X) (ha1 : a₁ ≤ 100 * Y ^ 13 * q) (ha20 : 0 ≤ a₂) (ha2 : a₂ ≤ 7 * Y ^ 8)
    (ha3 : a₃ ≤ Y ^ 3 * q ^ 2) (hNT : NT = 3 * 10 ^ 8 * Y ^ 11) (hL : L = lamq + E2) (hE2 : E2 ≤ E3)
    (hE20 : 0 ≤ E2) (hScm : Scm ≤ 2880 * Y * E3) (hY1 : 1 ≤ Y) (hq0 : 0 < q) (hS0 : 0 ≤ S)
    (hlamq : 0 ≤ lamq) :
    (1 - 5 * 10 ^ 9 * Y ^ 19 * q) * X ≤ LJm + 5 * 10 ^ 9 * Y ^ 19 * (lamq + S * q ^ 2 + E3) := by
  have hY0 : 0 ≤ Y := by linarith
  have hNT0 : 0 ≤ NT := by rw [hNT]; positivity
  have hY13 : Y ^ 13 ≤ Y ^ 19 := pow_le_pow_right₀ hY1 (by norm_num)
  have hY3 : Y ^ 3 ≤ Y ^ 19 := pow_le_pow_right₀ hY1 (by norm_num)
  have hYY : Y ≤ Y ^ 19 := by
    calc Y = Y ^ 1 := (pow_one Y).symm
      _ ≤ Y ^ 19 := pow_le_pow_right₀ hY1 (by norm_num)
  have hY190 : 0 ≤ Y ^ 19 := by positivity
  have k1 : a₂ * NT ≤ 21 * 10 ^ 8 * Y ^ 19 := by
    rw [hNT]
    have := mul_le_mul_of_nonneg_right ha2 (by positivity : (0 : ℝ) ≤ 3 * 10 ^ 8 * Y ^ 11)
    have e : 7 * Y ^ 8 * (3 * 10 ^ 8 * Y ^ 11) = 21 * 10 ^ 8 * Y ^ 19 := by ring
    linarith
  have ha2NT : 0 ≤ a₂ * NT := mul_nonneg ha20 hNT0
  have hθ : 2 * (a₁ + a₂ * NT * q) ≤ 5 * 10 ^ 9 * Y ^ 19 * q := by
    have h1 : a₁ ≤ 100 * Y ^ 19 * q := by
      have := mul_le_mul_of_nonneg_right hY13 hq0.le
      linarith
    have h2 : a₂ * NT * q ≤ 21 * 10 ^ 8 * Y ^ 19 * q := mul_le_mul_of_nonneg_right k1 hq0.le
    have hY19q : 0 ≤ Y ^ 19 * q := by positivity
    linarith
  have hL0 : 0 ≤ L := by rw [hL]; linarith
  have k2 : 2 * a₂ * NT * L ≤ 42 * 10 ^ 8 * Y ^ 19 * L := by
    have := mul_le_mul_of_nonneg_right k1 hL0
    linarith
  have k3 : 2 * (a₂ * NT * q ^ 2 + a₃) * S ≤ 5 * 10 ^ 9 * Y ^ 19 * (S * q ^ 2) := by
    have hq2 : 0 ≤ q ^ 2 := by positivity
    have h1 : a₂ * NT * q ^ 2 ≤ 21 * 10 ^ 8 * Y ^ 19 * q ^ 2 := mul_le_mul_of_nonneg_right k1 hq2
    have h2 : a₃ ≤ Y ^ 19 * q ^ 2 := ha3.trans (mul_le_mul_of_nonneg_right hY3 hq2)
    have h3 : a₂ * NT * q ^ 2 + a₃ ≤ (21 * 10 ^ 8 + 1) * (Y ^ 19 * q ^ 2) := by linarith
    have h4 := mul_le_mul_of_nonneg_right h3 hS0
    have hY19q2 : 0 ≤ Y ^ 19 * q ^ 2 * S := by positivity
    have e : (21 * 10 ^ 8 + 1) * (Y ^ 19 * q ^ 2) * S = (21 * 10 ^ 8 + 1) * (Y ^ 19 * q ^ 2 * S) := by
      ring
    have e2 : 5 * 10 ^ 9 * Y ^ 19 * (S * q ^ 2) = 5 * 10 ^ 9 * (Y ^ 19 * q ^ 2 * S) := by ring
    nlinarith
  have k4 : Scm ≤ 2880 * Y ^ 19 * E3 := by
    have hE30 : 0 ≤ E3 := by linarith
    have := mul_le_mul_of_nonneg_right hYY hE30
    linarith
  have k5 : 42 * 10 ^ 8 * Y ^ 19 * L ≤ 42 * 10 ^ 8 * Y ^ 19 * (lamq + E3) := by
    rw [hL]
    have : lamq + E2 ≤ lamq + E3 := by linarith
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hXθ : (1 - 5 * 10 ^ 9 * Y ^ 19 * q) * X ≤ X * (1 - 2 * (a₁ + a₂ * NT * q)) := by
    have : 1 - 5 * 10 ^ 9 * Y ^ 19 * q ≤ 1 - 2 * (a₁ + a₂ * NT * q) := by linarith
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left this hX
  have hE30 : 0 ≤ E3 := by linarith
  have p1 : 0 ≤ Y ^ 19 * lamq := by positivity
  have p2 : 0 ≤ Y ^ 19 * E3 := by positivity
  have e : 5 * 10 ^ 9 * Y ^ 19 * (lamq + S * q ^ 2 + E3) = 5 * 10 ^ 9 * (Y ^ 19 * lamq) +
      5 * 10 ^ 9 * Y ^ 19 * (S * q ^ 2) + 5 * 10 ^ 9 * (Y ^ 19 * E3) := by ring
  have e2 : 42 * 10 ^ 8 * Y ^ 19 * (lamq + E3) = 42 * 10 ^ 8 * (Y ^ 19 * lamq) +
      42 * 10 ^ 8 * (Y ^ 19 * E3) := by ring
  have e3 : 2880 * Y ^ 19 * E3 = 2880 * (Y ^ 19 * E3) := by ring
  linarith

end Coeffs

section SharpRow

variable {Mc a ν lam μ P Cq K : ℝ} {E F f f' u u' v v' : ℝ → ℝ}

set_option maxHeartbeats 4000000 in
/-- **Lemma `directv4:lem:alpha` (sharp) for a normalized row** (`‖ψ_u‖, ‖ψ_v‖ ≤ 1` in `L²(m)`):
with `A = ς(20)y₂'(20) - ς_η(20)y₂(20)` (`= Lα`), `J = ∫_0^∞ mψ_v` and `q = 1/P`,
`(1 - 5·10⁹Y¹⁹q)|A| ≤ 2|λ||J|/(νPm(1)) + 5·10⁹Y¹⁹(|λ|q + S q² + P³e^{-Z})`, and `|J| ≤ 1`. -/
theorem alpha_sharp_unit (R : RowODE a ν lam μ E F u u' v v')
    (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f') (G : RowGrowth a ν u u' v v')
    (hu : IntegrableOn (fun x => gw a x * u x ^ 2) (Ioi 0))
    (hu2 : ∫ x in Ioi 0, gw a x * u x ^ 2 ≤ 1 ^ 2)
    (hv : IntegrableOn (fun x => gw a x * v x ^ 2) (Ioi 0))
    (hv2 : ∫ x in Ioi 0, gw a x * v x ^ 2 ≤ 1 ^ 2)
    (hMc : 100 ≤ Mc) (hK0 : 0 ≤ K)
    (hK : ∀ (Z Rt : ℝ) (ς ς' r : ℝ → ℝ), 20 ≤ Z →
      (∀ η ∈ Icc (-Z) Z, HasDerivAt ς (ς' η) η) →
      (∀ η ∈ Icc (-Z) Z, HasDerivAt ς' (stripQ η * ς η + r η) η) →
      (∀ η ∈ Icc (-Z) Z, |r η| ≤ Rt) →
      ∀ η ∈ Icc (-Z) Z,
        |ς η - (ς 20 * fundY2' 20 - ς' 20 * fundY2 20) * fundY1 η| ≤
            K * (1 + η ^ 2) * (Rt + |ς Z| + |ς' Z|) ∧
        |ς' η - (ς 20 * fundY2' 20 - ς' 20 * fundY2 20) * fundY1' η| ≤
            K * (1 + |η|) * (Rt + |ς Z| + |ς' Z|))
    (hCq : 0 ≤ Cq) (hlam : |lam| ≤ a / 16) (haν : 2 + 400 / (ν⁻¹ - 1) ≤ a)
    (hPbig : thmBD Mc K Cq * (a + 1) ^ 12 ≤ P) {S : ℝ} (hS0 : 0 ≤ S)
    (hS : ∀ ξ ≥ stripX P (-(Mc * log P)), |v ξ| ≤ S * (1 + ξ)) :
    (1 - 5 * 10 ^ 9 * thmBY Mc K Cq a ^ 19 * P⁻¹) *
        |stripS ν u v P 20 * fundY2' 20 - stripS' ν u' v' P 20 * fundY2 20| ≤
      2 * (|lam| * |∫ x in Ioi 0, gw a x * v x|) / (ν * P * gw a 1) +
        5 * 10 ^ 9 * thmBY Mc K Cq a ^ 19 *
          (|lam| * P⁻¹ + S * P⁻¹ ^ 2 + P ^ 3 * exp (-(Mc * log P))) ∧
    |∫ x in Ioi 0, gw a x * v x| ≤ 1 := by
  have h := regime_of_hypM H hMc hK0 hCq hPbig
  obtain ⟨hμ0, hμ1⟩ := mu_le_one_of_hypM H hMc hK0 hCq hPbig
  obtain ⟨hα₁, hα23, hθ, -, hc, hCV, has, hP5, hPa, -, hfsmall, -⟩ :=
    thmB_conditionsM hMc h H.hcut hK0 hCq hlam hPbig
  obtain ⟨hcond, hcond2, hcond3, hcond4⟩ := nu_conditions H.hν1 H.hν2 H.ha haν hμ0 hμ1
  obtain ⟨T, Ap, Kh, hT0, hAp0, hKh0, hsv, hsig, hTb, hApT, hKhb, hhot⟩ :=
    actual_strip_hotM R H G hu hu2 hv hv2 hS0 hS hK0 hK hlam hμ1 hcond hcond2 hcond3 hcond4
      hfsmall hc hCV has hP5 hPa hα₁ hθ hα23
  have hP0 := h.P0
  have hP1 := h.P1
  have ha0 := h.a0
  have hν0 : 0 < ν := by linarith [H.hν1]
  set A := stripS ν u v P 20 * fundY2' 20 - stripS' ν u' v' P 20 * fundY2 20 with hAdef
  have hκ0 := clKapM_nonneg' hMc h hK0 (ν := ν)
  -- `|J| ≤ 1`
  have hJ : |∫ x in Ioi 0, gw a x * v x| ≤ 1 := by
    obtain ⟨hIv, hIv2⟩ := integral_gw_abs_le (by linarith [H.ha] : (2 : ℝ) ≤ a) R.cv hv hv2
    have h1 : |∫ x in Ioi 0, gw a x * v x| ≤ ∫ x in Ioi 0, gw a x * |v x| := by
      refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      simp only [abs_mul, abs_of_pos (gw_pos a x)]
    have : (1 + (1 : ℝ) ^ 2) / 2 = 1 := by norm_num
    linarith
  refine ⟨?_, hJ⟩
  set J := ∫ x in Ioi 0, gw a x * v x with hJdef
  -- `Σ`
  have hSg : ∀ η ∈ Icc (-(Mc * log P)) (Mc * log P),
      |stripS ν u v P η| ≤ 2 * |A| + 2 * clKapM Mc P K * T := fun η hη =>
    le_trans (by linarith [abs_nonneg (stripS' ν u' v' P η)]) (hsig η hη)
  -- the split of `(G2)`
  have hpre := actual_alpha_preM R H G hu hu2 hv hv2 (A := A) (K₁ := K) (T := T)
    (Sg := 2 * |A| + 2 * clKapM Mc P K * T) (Ap := Ap) (Kh := Kh) hK0 hT0 hAp0 hKh0
    (by linarith [H.cut_ge]) hsv hSg hhot hc hCV (le_trans has (by norm_num))
  have hexp : innerC0 + P * (stripX P (Mc * log P) - 1) - 20 = Mc * log P - 20 := by
    unfold stripX; field_simp; ring
  rw [hexp] at hpre
  have hm240 := nuPm_ge H
  set m := ν * P * gw a 1 with hmdef
  have hm0 : 0 < m := by linarith
  set δE := 2 * (Mc * log P) * (Cq * a ^ 6 / P * (1 + Mc * log P) *
        (1 / 2 + (6 + |innerC0| + Mc * log P) + Cq * a ^ 6 / P * (1 + Mc * log P))) +
        (Cplus + 2 * (6 + |innerC0|) * exp (-innerC0)) * exp (-(Mc * log P / √2)) with hδEdef
  set Sc := Cq * P ^ 2 * exp (-(Mc * log P)) * P * (1 + ν⁻¹) * (1 + 1 ^ 2) with hScdef
  have hrel : m * |A| / 2 ≤ |lam| * |J| + m * (6 * a * clStM Mc P * (2 * |A| + 2 * clKapM Mc P K * T) +
      |A| * δE + 2 * clKapM Mc P K * T + clRho'M Mc P * (Ap + 243 * Kh) +
      (240 * clTau P * clM4) * (Ap + Kh)) + Sc := by
    have h1 : |m * A / 2| ≤ |m * A / 2 + lam * J| + |lam * J| := by
      have := abs_add_le (m * A / 2 + lam * J) (-(lam * J))
      rw [abs_neg, add_neg_cancel_right] at this
      exact this
    have h2 : |m * A / 2| = m * |A| / 2 := by
      rw [abs_div, abs_mul, abs_of_pos hm0, abs_two]
    rw [h2, abs_mul] at h1
    have hM40 := clM4_nonneg
    have h3 : exp (-(P / 50)) * (Ap + Kh) * ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x ≤
        m * (240 * exp (-(P / 50)) * clM4 * (Ap + Kh)) := by
      have hq : 0 ≤ exp (-(P / 50)) * (Ap + Kh) * clM4 := by positivity
      have e : m * (240 * exp (-(P / 50)) * clM4 * (Ap + Kh)) =
          (240 * m) * (exp (-(P / 50)) * (Ap + Kh) * clM4) := by ring
      rw [e]
      have : 1 ≤ 240 * m := by linarith
      have := mul_le_mul_of_nonneg_right this hq
      unfold clM4 at this ⊢
      linarith
    unfold clKapM at hpre
    unfold clStM clKapM clRho'M clTau
    linear_combination h1 + hpre + h3
  -- the strip remainder
  have hTb2 := hTb.trans (strip_T_rhs H hMc hK0 hCq hlam hPbig hS0 (abs_nonneg A))
  set Y := thmBY Mc K Cq a with hYdef
  set q := P⁻¹ with hqdef
  have hq0 : 0 < q := inv_pos.mpr hP0
  have hT3 : T ≤ (3 * 10 ^ 8 * Y ^ 11) * (|A| * q + (|lam| * q + P ^ 2 * exp (-(Mc * log P))) +
      S * q ^ 2) := by
    refine hTb2.trans (le_of_eq ?_)
    rw [hqdef]; ring
  have hSt0 := clStM_nonneg' hMc h
  have hρ0 : 0 ≤ clRho'M Mc P := by unfold clRho'M; positivity
  have hτ0 : 0 ≤ 240 * clTau P * clM4 := by
    have := clM4_nonneg
    unfold clTau; positivity
  have hkG0 := clKhGM_nonneg' h (Mc := Mc) (ν := ν)
  have habs := alpha_absorb_sharp hm0 ha0.le hSt0 hκ0 hρ0 hτ0 hkG0 hKh0 hrel le_rfl hApT hKhb hT3
  obtain ⟨ha1, ha2, ha3⟩ := alpha_coeffs_le hMc h hK0 hCq hPbig (ν := ν)
  rw [← hδEdef] at ha1
  -- `2S_c/m`
  have hScm : 2 * Sc / m ≤ 2880 * Y * (P ^ 3 * exp (-(Mc * log P))) := by
    obtain ⟨hY1, -, -, -, -, hYC, -⟩ := thmBY_facts hMc hK0 hCq ha0.le
    have hL2 : ν⁻¹ ≤ 2 := h.L2
    have hE0 : 0 ≤ P ^ 3 * exp (-(Mc * log P)) := by positivity
    have hSc : Sc ≤ 6 * Y * (P ^ 3 * exp (-(Mc * log P))) := by
      have e : Sc = (2 * (1 + ν⁻¹)) * Cq * (P ^ 3 * exp (-(Mc * log P))) := by rw [hScdef]; ring
      rw [e]
      have h1 : 2 * (1 + ν⁻¹) ≤ 6 := by linarith
      have h2 : Cq ≤ Y := by linarith
      have h3 : (2 * (1 + ν⁻¹)) * Cq ≤ 6 * Y := by
        have hL0 : 0 ≤ ν⁻¹ := by positivity
        nlinarith
      exact mul_le_mul_of_nonneg_right h3 hE0
    have hSc0 : 0 ≤ Sc := by rw [hScdef]; positivity
    rw [div_le_iff₀ hm0]
    have hYE : 0 ≤ 2880 * Y * (P ^ 3 * exp (-(Mc * log P))) := by
      have : 0 ≤ Y := by linarith
      positivity
    have := mul_le_mul_of_nonneg_left hm240 hYE
    nlinarith
  have hE2 : P ^ 2 * exp (-(Mc * log P)) ≤ P ^ 3 * exp (-(Mc * log P)) := by
    have : P ^ 2 ≤ P ^ 3 := pow_le_pow_right₀ hP1 (by norm_num)
    exact mul_le_mul_of_nonneg_right this (exp_pos _).le
  obtain ⟨hY1, -⟩ := thmBY_facts hMc hK0 hCq ha0.le
  have ha20 : 0 ≤ 12 * a * clStM Mc P * clKapM Mc P K + 2 * clKapM Mc P K +
      (clRho'M Mc P + 240 * clTau P * clM4) * (1 + 486 * clKhGM Mc a ν P * clKapM Mc P K) := by
    have := clM4_nonneg
    have : 0 ≤ clTau P := by unfold clTau; positivity
    positivity
  have hfin := alpha_final_sharp (X := |A|) (LJm := 2 * (|lam| * |J|) / m) (Scm := 2 * Sc / m)
    (lamq := |lam| * q) (E2 := P ^ 2 * exp (-(Mc * log P))) (E3 := P ^ 3 * exp (-(Mc * log P)))
    (by
      have e : 2 * (|lam| * |J|) / m = 2 * (|lam| * |J|) / m := rfl
      convert habs using 2 <;> ring)
    (abs_nonneg A) ha1 ha20 ha2 ha3 rfl rfl hE2 (by positivity) hScm hY1 hq0 hS0
    (by positivity)
  exact hfin

set_option maxHeartbeats 2000000 in
/-- **Lemma `directv4:lem:alpha` (sharp) for a row** (`‖ψ_u‖, ‖ψ_v‖ ≤ N_p` in `L²(m)`): with
`A = Lα`, `J = ∫_0^∞ mψ_v` and `q = 1/P`, for every `S ≥ S_v`,
`(1 - 5·10⁹Y¹⁹q)|A| ≤ 2|λ||J|/(νPm(1)) + 5·10⁹Y¹⁹(|λ|N_p q + S q² + P³e^{-Z}N_p)`, and `|J| ≤ N_p`. -/
theorem alpha_sharp_row (R : RowODE a ν lam μ E F u u' v v')
    (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f') (G : RowGrowth a ν u u' v v')
    (hu : IntegrableOn (fun x => gw a x * u x ^ 2) (Ioi 0))
    (hv : IntegrableOn (fun x => gw a x * v x ^ 2) (Ioi 0)) {Np : ℝ} (hNp : 0 < Np)
    (hu2 : ∫ x in Ioi 0, gw a x * u x ^ 2 ≤ Np ^ 2)
    (hv2 : ∫ x in Ioi 0, gw a x * v x ^ 2 ≤ Np ^ 2)
    (hMc : 100 ≤ Mc) (hK0 : 0 ≤ K)
    (hK : ∀ (Z Rt : ℝ) (ς ς' r : ℝ → ℝ), 20 ≤ Z →
      (∀ η ∈ Icc (-Z) Z, HasDerivAt ς (ς' η) η) →
      (∀ η ∈ Icc (-Z) Z, HasDerivAt ς' (stripQ η * ς η + r η) η) →
      (∀ η ∈ Icc (-Z) Z, |r η| ≤ Rt) →
      ∀ η ∈ Icc (-Z) Z,
        |ς η - (ς 20 * fundY2' 20 - ς' 20 * fundY2 20) * fundY1 η| ≤
            K * (1 + η ^ 2) * (Rt + |ς Z| + |ς' Z|) ∧
        |ς' η - (ς 20 * fundY2' 20 - ς' 20 * fundY2 20) * fundY1' η| ≤
            K * (1 + |η|) * (Rt + |ς Z| + |ς' Z|))
    (hCq : 0 ≤ Cq) (hlam : |lam| ≤ a / 16) (haν : 2 + 400 / (ν⁻¹ - 1) ≤ a)
    (hPbig : thmBD Mc K Cq * (a + 1) ^ 12 ≤ P) {S : ℝ} (hS0 : 0 ≤ S)
    (hS : ∀ ξ ≥ stripX P (-(Mc * log P)), |v ξ| ≤ S * (1 + ξ)) :
    (1 - 5 * 10 ^ 9 * thmBY Mc K Cq a ^ 19 * P⁻¹) *
        |stripS ν u v P 20 * fundY2' 20 - stripS' ν u' v' P 20 * fundY2 20| ≤
      2 * (|lam| * |∫ x in Ioi 0, gw a x * v x|) / (ν * P * gw a 1) +
        5 * 10 ^ 9 * thmBY Mc K Cq a ^ 19 *
          (|lam| * Np * P⁻¹ + S * P⁻¹ ^ 2 + P ^ 3 * exp (-(Mc * log P)) * Np) ∧
    |∫ x in Ioi 0, gw a x * v x| ≤ Np := by
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = Np⁻¹ := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hcdef]; exact inv_pos.mpr hNp
  have hcN : c * Np = 1 := by rw [hcdef]; exact inv_mul_cancel₀ hNp.ne'
  have hu' := integrableOn_scale_sq hu c
  have hv' := integrableOn_scale_sq hv c
  have hu2' : ∫ x in Ioi 0, gw a x * (c * u x) ^ 2 ≤ (1 : ℝ) ^ 2 := by
    rw [integral_scale_sq, one_pow]
    calc c ^ 2 * ∫ x in Ioi 0, gw a x * u x ^ 2 ≤ c ^ 2 * Np ^ 2 :=
          mul_le_mul_of_nonneg_left hu2 (sq_nonneg c)
      _ = (c * Np) ^ 2 := by ring
      _ = 1 := by rw [hcN, one_pow]
  have hv2' : ∫ x in Ioi 0, gw a x * (c * v x) ^ 2 ≤ (1 : ℝ) ^ 2 := by
    rw [integral_scale_sq, one_pow]
    calc c ^ 2 * ∫ x in Ioi 0, gw a x * v x ^ 2 ≤ c ^ 2 * Np ^ 2 :=
          mul_le_mul_of_nonneg_left hv2 (sq_nonneg c)
      _ = (c * Np) ^ 2 := by ring
      _ = 1 := by rw [hcN, one_pow]
  have hS' : ∀ ξ ≥ stripX P (-(Mc * log P)), |c * v ξ| ≤ (c * S) * (1 + ξ) := by
    intro ξ hξ
    rw [abs_mul, abs_of_pos hc0, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hS ξ hξ) hc0.le
  obtain ⟨hmain, hJ⟩ := alpha_sharp_unit (R.smul c) H (G.smul c) hu' hu2' hv' hv2' hMc hK0 hK hCq
    hlam haν hPbig (by positivity : 0 ≤ c * S) hS'
  have hsS : ∀ η, stripS ν (fun x => c * u x) (fun x => c * v x) P η = c * stripS ν u v P η :=
    fun η => by unfold stripS; ring
  have hsS' : ∀ η, stripS' ν (fun x => c * u' x) (fun x => c * v' x) P η =
      c * stripS' ν u' v' P η := fun η => by unfold stripS'; ring
  set A := stripS ν u v P 20 * fundY2' 20 - stripS' ν u' v' P 20 * fundY2 20 with hAdef
  have hAc : stripS ν (fun x => c * u x) (fun x => c * v x) P 20 * fundY2' 20 -
      stripS' ν (fun x => c * u' x) (fun x => c * v' x) P 20 * fundY2 20 = c * A := by
    rw [hsS, hsS', hAdef]; ring
  have hJc : ∫ x in Ioi 0, gw a x * (c * v x) = c * ∫ x in Ioi 0, gw a x * v x := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
  rw [hAc, hJc] at hmain
  simp only [abs_mul, abs_of_pos hc0] at hmain
  rw [hJc, abs_mul, abs_of_pos hc0] at hJ
  set J := ∫ x in Ioi 0, gw a x * v x with hJdef
  have hdiv : ∀ x y : ℝ, c * x ≤ c * y → x ≤ y := fun x y hxy => le_of_mul_le_mul_left hxy hc0
  refine ⟨hdiv _ _ ?_, hdiv _ _ ?_⟩
  · refine le_of_le_of_eq (le_of_eq_of_le ?_ hmain) ?_
    · ring
    · have e : c * S * P⁻¹ ^ 2 = c * (S * P⁻¹ ^ 2) := by ring
      rw [e]
      linear_combination (-(5 * 10 ^ 9 * thmBY Mc K Cq a ^ 19 * (|lam| * P⁻¹ +
        P ^ 3 * exp (-(Mc * log P))))) * hcN
  · rw [hcN]; exact hJ

/-- `P³e^{-M log P} = P^{3-M}`. -/
lemma rpow_three_sub_eq {P M : ℝ} (hP : 0 < P) : P ^ 3 * exp (-(M * log P)) = P ^ (3 - M) := by
  rw [Real.rpow_def_of_pos hP, show log P * (3 - M) = 3 * log P + -(M * log P) by ring,
    Real.exp_add]
  congr 1
  rw [show (3 : ℝ) * log P = ((3 : ℕ) : ℝ) * log P by norm_num, Real.exp_nat_mul,
    Real.exp_log hP]

/-- The division step: from `(1 - θ)X ≤ 2Λ/m + R` with `θ(2 + ε) ≤ ε`, `θ ≤ 1/2`, `m = νPm(1)`:
`νX ≤ (2 + ε)Λ/(Pm(1)) + 2R` and `νX ≤ 4Λ/(Pm(1)) + 2R`. -/
lemma alpha_divide {X Λ R θ ε ν P m1 : ℝ} (hX : 0 ≤ X) (hΛ : 0 ≤ Λ) (hR : 0 ≤ R) (hε : 0 < ε)
    (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hP : 0 < P) (hm1 : 0 < m1) (hθε : θ * (2 + ε) ≤ ε)
    (hθ : θ ≤ 1 / 2) (h : (1 - θ) * X ≤ 2 * Λ / (ν * P * m1) + R) :
    ν * X ≤ (2 + ε) * Λ / (P * m1) + 2 * R ∧ ν * X ≤ 4 * Λ / (P * m1) + 2 * R := by
  have hPm : 0 < P * m1 := mul_pos hP hm1
  have e : 2 * Λ / (ν * P * m1) = ν⁻¹ * (2 * Λ / (P * m1)) := by
    field_simp
  rw [e] at h
  have hνh := mul_le_mul_of_nonneg_left h hν0.le
  have e2 : ν * (ν⁻¹ * (2 * Λ / (P * m1)) + R) = 2 * Λ / (P * m1) + ν * R := by
    field_simp
  rw [e2] at hνh
  -- `(1 - θ)(νX) ≤ 2Λ/(Pm₁) + νR`
  have hνR : ν * R ≤ R := by nlinarith
  have hL0 : 0 ≤ Λ / (P * m1) := div_nonneg hΛ hPm.le
  have hνX : 0 ≤ ν * X := mul_nonneg hν0.le hX
  have h1 : (1 - θ) * (ν * X) ≤ 2 * (Λ / (P * m1)) + R := by
    have e3 : ν * ((1 - θ) * X) = (1 - θ) * (ν * X) := by ring
    have e4 : 2 * Λ / (P * m1) = 2 * (Λ / (P * m1)) := by ring
    linarith
  constructor
  · -- `(2 + ε)(1 - θ) ≥ 2`
    have k : 2 ≤ (2 + ε) * (1 - θ) := by nlinarith
    have k2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 2 + ε)
    have k3 : 2 * (ν * X) ≤ (2 + ε) * ((1 - θ) * (ν * X)) := by
      have := mul_le_mul_of_nonneg_right k hνX
      linarith
    have e5 : (2 + ε) * Λ / (P * m1) = (2 + ε) * (Λ / (P * m1)) := by ring
    rw [e5]
    nlinarith
  · have k : 1 / 2 ≤ 1 - θ := by linarith
    have k3 : 1 / 2 * (ν * X) ≤ (1 - θ) * (ν * X) := mul_le_mul_of_nonneg_right k hνX
    have e5 : 4 * Λ / (P * m1) = 4 * (Λ / (P * m1)) := by ring
    rw [e5]
    linarith


/-- The strip estimate of Lemma `directv4:lem:strip` with the constant `N(a) = N_s(a + 1)¹⁹`. -/
lemma alpha_family_strip_arith {D A ν W a Ksv M P lam Np S η : ℝ} (hW1 : 1 ≤ W) (hA1 : 1 ≤ a + 1)
    (hM : 100 ≤ M) (hKsv0 : 0 ≤ Ksv) (hν0 : 0 < ν) (hν1 : 1 / 2 ≤ ν) (hP0 : 0 < P) (hNp : 0 ≤ Np)
    (hS0 : 0 ≤ S)
    (hstr : D ≤ Ksv * (3 * 10 ^ 8 * (W * (a + 1)) ^ 11) * (1 + η ^ 2) *
      (|A| / P + |lam| * Np / P + P ^ 2 * exp (-(M * log P)) * Np + S / P ^ 2)) :
    D ≤ 3 * 10 ^ 10 * (1 + Ksv) * M ^ 2 * W ^ 19 * (a + 1) ^ 19 * (1 + η ^ 2) *
      (S / P ^ 2 + (|lam| * Np + |ν * A|) / P + P ^ (2 - M) * Np + P ^ (-(M / 40)) * |ν * A|) := by
  have hW0 : 0 ≤ W := by linarith
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = S / P ^ 2 + (|lam| * Np + |ν * A|) / P +
      P ^ (2 - M) * Np + P ^ (-(M / 40)) * |ν * A| := ⟨_, rfl⟩
  rw [← hrdef]
  have hνA2 : |A| ≤ 2 * |ν * A| := by
    rw [abs_mul, abs_of_pos hν0]
    have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith
    calc |A| = ν⁻¹ * (ν * |A|) := by field_simp
      _ ≤ 2 * (ν * |A|) := mul_le_mul_of_nonneg_right hL2 (by positivity)
  have hρ : |A| / P + |lam| * Np / P + P ^ 2 * exp (-(M * log P)) * Np + S / P ^ 2 ≤ 2 * r := by
    rw [hrdef, rpow_two_sub_eq hP0 (M := M)]
    have k1 : |A| / P ≤ 2 * |ν * A| / P := div_le_div_of_nonneg_right hνA2 hP0.le
    have k0 : 0 ≤ |lam| * Np / P := by positivity
    have k2 : 0 ≤ P ^ (2 - M) * Np := by positivity
    have k3 : 0 ≤ S / P ^ 2 := by positivity
    have k4 : 0 ≤ P ^ (-(M / 40)) * |ν * A| :=
      mul_nonneg (Real.rpow_nonneg hP0.le _) (abs_nonneg _)
    have e : (|lam| * Np + |ν * A|) / P = |lam| * Np / P + |ν * A| / P := by ring
    have e2 : 2 * |ν * A| / P = 2 * (|ν * A| / P) := by ring
    rw [e]
    linarith
  have hN : Ksv * (3 * 10 ^ 8 * (W * (a + 1)) ^ 11) * 2 ≤
      3 * 10 ^ 10 * (1 + Ksv) * M ^ 2 * W ^ 19 * (a + 1) ^ 19 := by
    have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ (by linarith)
    have p1 : (W * (a + 1)) ^ 11 ≤ W ^ 19 * (a + 1) ^ 19 := by
      rw [mul_pow]
      have : W ^ 11 ≤ W ^ 19 := pow_le_pow_right₀ hW1 (by norm_num)
      have : (a + 1) ^ 11 ≤ (a + 1) ^ 19 := pow_le_pow_right₀ hA1 (by norm_num)
      gcongr
    have p2 : Ksv * (3 * 10 ^ 8 * (W * (a + 1)) ^ 11) * 2 =
        (6 * 10 ^ 8 * Ksv) * (W * (a + 1)) ^ 11 := by ring
    rw [p2]
    have p3 : 6 * 10 ^ 8 * Ksv ≤ 3 * 10 ^ 10 * (1 + Ksv) * M ^ 2 := by
      have k : 1 + Ksv ≤ (1 + Ksv) * M ^ 2 := le_mul_of_one_le_right (by linarith) hM2
      have e : 3 * 10 ^ 10 * (1 + Ksv) * M ^ 2 = 3 * 10 ^ 10 * ((1 + Ksv) * M ^ 2) := by ring
      rw [e]; linarith
    have hp : 0 ≤ (W * (a + 1)) ^ 11 := by positivity
    calc 6 * 10 ^ 8 * Ksv * (W * (a + 1)) ^ 11 ≤
          (3 * 10 ^ 10 * (1 + Ksv) * M ^ 2) * (W * (a + 1)) ^ 11 :=
          mul_le_mul_of_nonneg_right p3 hp
      _ ≤ (3 * 10 ^ 10 * (1 + Ksv) * M ^ 2) * (W ^ 19 * (a + 1) ^ 19) := by gcongr
      _ = 3 * 10 ^ 10 * (1 + Ksv) * M ^ 2 * W ^ 19 * (a + 1) ^ 19 := by ring
  have hr0 : 0 ≤ r := by rw [hrdef]; positivity
  refine hstr.trans ?_
  have h1 : 0 ≤ 1 + η ^ 2 := by positivity
  calc Ksv * (3 * 10 ^ 8 * (W * (a + 1)) ^ 11) * (1 + η ^ 2) *
        (|A| / P + |lam| * Np / P + P ^ 2 * exp (-(M * log P)) * Np + S / P ^ 2) ≤
        Ksv * (3 * 10 ^ 8 * (W * (a + 1)) ^ 11) * (1 + η ^ 2) * (2 * r) := by gcongr
    _ = (Ksv * (3 * 10 ^ 8 * (W * (a + 1)) ^ 11) * 2) * (1 + η ^ 2) * r := by ring
    _ ≤ (3 * 10 ^ 10 * (1 + Ksv) * M ^ 2 * W ^ 19 * (a + 1) ^ 19) * (1 + η ^ 2) * r := by
        gcongr

/-- The two estimates of Lemma `directv4:lem:alpha` from the row bound, with
`N(a) = N_s(a + 1)¹⁹`, `N_s = 3·10¹⁰(1 + K_sv)M²W¹⁹`. -/
lemma alpha_family_sharp_arith {A ν W a Ksv M P ε lam Jabs Np S m1 : ℝ} (hW1 : 1 ≤ W)
    (hA1 : 1 ≤ a + 1) (hM : 100 ≤ M) (hKsv0 : 0 ≤ Ksv) (hε : 0 < ε) (hν0 : 0 < ν) (hν1 : ν ≤ 1)
    (hP1 : 1 ≤ P) (hm1 : 0 < m1) (hPm : 1 / 120 ≤ P * m1)
    (hD1 : 5 * 10 ^ 9 * W ^ 19 * (2 + ε) / ε * (a + 1) ^ 19 ≤ P)
    (hYP : 10 ^ 40 * (W * (a + 1)) ^ 20 ≤ P) (hJ0 : 0 ≤ Jabs) (hJ : Jabs ≤ Np) (hNp : 0 ≤ Np)
    (hS0 : 0 ≤ S)
    (hmain : (1 - 5 * 10 ^ 9 * (W * (a + 1)) ^ 19 * P⁻¹) * |A| ≤
      2 * (|lam| * Jabs) / (ν * P * m1) + 5 * 10 ^ 9 * (W * (a + 1)) ^ 19 *
        (|lam| * Np * P⁻¹ + S * P⁻¹ ^ 2 + P ^ 3 * exp (-(M * log P)) * Np)) :
    |ν * A| ≤ (2 + ε) * (|lam| * Jabs) / (P * m1) +
        3 * 10 ^ 10 * (1 + Ksv) * M ^ 2 * W ^ 19 * (a + 1) ^ 19 *
          (S / P ^ 2 + |lam| * Np / P + P ^ (3 - M) * Np) ∧
    |ν * A| ≤ 3 * 10 ^ 10 * (1 + Ksv) * M ^ 2 * W ^ 19 * (a + 1) ^ 19 *
        (|lam| * Np + S / P ^ 2 + P ^ (3 - M) * Np) := by
  have hP0 : 0 < P := by linarith
  have hW0 : 0 ≤ W := by linarith
  have hWa : 0 ≤ W * (a + 1) := by positivity
  have hWa1 : 1 ≤ W * (a + 1) := one_le_mul_of_one_le_of_one_le hW1 hA1
  set θ := 5 * 10 ^ 9 * (W * (a + 1)) ^ 19 * P⁻¹ with hθdef
  have hθε : θ * (2 + ε) ≤ ε := by
    rw [hθdef]
    have e : 5 * 10 ^ 9 * W ^ 19 * (2 + ε) / ε * (a + 1) ^ 19 =
        (5 * 10 ^ 9 * (W * (a + 1)) ^ 19 * (2 + ε)) / ε := by ring
    rw [e, div_le_iff₀ hε] at hD1
    have e2 : 5 * 10 ^ 9 * (W * (a + 1)) ^ 19 * P⁻¹ * (2 + ε) =
        (5 * 10 ^ 9 * (W * (a + 1)) ^ 19 * (2 + ε)) * P⁻¹ := by ring
    rw [e2, ← div_eq_mul_inv, div_le_iff₀ hP0]
    linarith
  have hθ2 : θ ≤ 1 / 2 := by
    rw [hθdef, ← div_eq_mul_inv, div_le_iff₀ hP0]
    have hp : (W * (a + 1)) ^ 19 ≤ (W * (a + 1)) ^ 20 := pow_le_pow_right₀ hWa1 (by norm_num)
    have hp0 : 0 ≤ (W * (a + 1)) ^ 20 := by positivity
    linarith
  have hR0 : 0 ≤ 5 * 10 ^ 9 * (W * (a + 1)) ^ 19 *
      (|lam| * Np * P⁻¹ + S * P⁻¹ ^ 2 + P ^ 3 * exp (-(M * log P)) * Np) := by positivity
  obtain ⟨hsharp, hcrude⟩ := alpha_divide (abs_nonneg A) (by positivity) hR0 hε hν0 hν1 hP0 hm1
    hθε hθ2 hmain
  have hνA : |ν * A| = ν * |A| := by rw [abs_mul, abs_of_pos hν0]
  have hrem : 2 * (5 * 10 ^ 9 * (W * (a + 1)) ^ 19 *
      (|lam| * Np * P⁻¹ + S * P⁻¹ ^ 2 + P ^ 3 * exp (-(M * log P)) * Np)) =
      10 ^ 10 * W ^ 19 * (a + 1) ^ 19 * (S / P ^ 2 + |lam| * Np / P + P ^ (3 - M) * Np) := by
    rw [← rpow_three_sub_eq hP0]
    field_simp
    ring
  rw [hrem] at hsharp hcrude
  set Ns := 3 * 10 ^ 10 * (1 + Ksv) * M ^ 2 * W ^ 19 with hNsdef
  have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ (by linarith)
  have hW19 : 1 ≤ W ^ 19 := one_le_pow₀ hW1
  have hA19 : 1 ≤ (a + 1) ^ 19 := one_le_pow₀ hA1
  have hWA : 1 ≤ W ^ 19 * (a + 1) ^ 19 := one_le_mul_of_one_le_of_one_le hW19 hA19
  have hKM : (1 : ℝ) ≤ (1 + Ksv) * M ^ 2 := one_le_mul_of_one_le_of_one_le (by linarith) hM2
  have eN : Ns * (a + 1) ^ 19 = 3 * 10 ^ 10 * ((1 + Ksv) * M ^ 2) * (W ^ 19 * (a + 1) ^ 19) := by
    rw [hNsdef]; ring
  have eN2 : 10 ^ 10 * W ^ 19 * (a + 1) ^ 19 = 10 ^ 10 * (W ^ 19 * (a + 1) ^ 19) := by ring
  have hNs : 10 ^ 10 * W ^ 19 * (a + 1) ^ 19 + 480 ≤ Ns * (a + 1) ^ 19 := by
    rw [eN, eN2]
    have k : W ^ 19 * (a + 1) ^ 19 ≤ ((1 + Ksv) * M ^ 2) * (W ^ 19 * (a + 1) ^ 19) :=
      le_mul_of_one_le_left (by positivity) hKM
    have e3 : 3 * 10 ^ 10 * ((1 + Ksv) * M ^ 2) * (W ^ 19 * (a + 1) ^ 19) =
        3 * 10 ^ 10 * (((1 + Ksv) * M ^ 2) * (W ^ 19 * (a + 1) ^ 19)) := by ring
    rw [e3]
    linarith
  have hpos : 0 ≤ S / P ^ 2 + |lam| * Np / P + P ^ (3 - M) * Np := by positivity
  have hN0 : 0 ≤ 10 ^ 10 * W ^ 19 * (a + 1) ^ 19 := by positivity
  rw [hνA]
  constructor
  · refine hsharp.trans ?_
    have : 10 ^ 10 * W ^ 19 * (a + 1) ^ 19 * (S / P ^ 2 + |lam| * Np / P + P ^ (3 - M) * Np) ≤
        Ns * (a + 1) ^ 19 * (S / P ^ 2 + |lam| * Np / P + P ^ (3 - M) * Np) :=
      mul_le_mul_of_nonneg_right (by linarith) hpos
    linarith
  · refine hcrude.trans ?_
    have hJl : 4 * (|lam| * Jabs) / (P * m1) ≤ 480 * (|lam| * Np) := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : |lam| * Jabs ≤ |lam| * Np := mul_le_mul_of_nonneg_left hJ (abs_nonneg _)
      have h2 : 0 ≤ |lam| * Np := by positivity
      have h3 := mul_le_mul_of_nonneg_left hPm h2
      have e : 480 * (|lam| * Np) * (P * m1) = 480 * (|lam| * Np * (P * m1)) := by ring
      rw [e]
      linarith
    have hlP : |lam| * Np / P ≤ |lam| * Np := div_le_self (by positivity) hP1
    have k1 : 10 ^ 10 * W ^ 19 * (a + 1) ^ 19 * (S / P ^ 2 + |lam| * Np / P + P ^ (3 - M) * Np) ≤
        10 ^ 10 * W ^ 19 * (a + 1) ^ 19 * (|lam| * Np + S / P ^ 2 + P ^ (3 - M) * Np) := by
      apply mul_le_mul_of_nonneg_left _ hN0
      linarith
    have hsum0 : 0 ≤ |lam| * Np + S / P ^ 2 + P ^ (3 - M) * Np := by positivity
    have k2 := mul_le_mul_of_nonneg_right hNs hsum0
    have hl0 : 0 ≤ |lam| * Np := by positivity
    have hS2 : 0 ≤ S / P ^ 2 + P ^ (3 - M) * Np := by positivity
    have k3 : 480 * (|lam| * Np) ≤ 480 * (|lam| * Np + S / P ^ 2 + P ^ (3 - M) * Np) := by
      linarith
    have e : (10 ^ 10 * W ^ 19 * (a + 1) ^ 19 + 480) * (|lam| * Np + S / P ^ 2 + P ^ (3 - M) * Np) =
        10 ^ 10 * W ^ 19 * (a + 1) ^ 19 * (|lam| * Np + S / P ^ 2 + P ^ (3 - M) * Np) +
          480 * (|lam| * Np + S / P ^ 2 + P ^ (3 - M) * Np) := by ring
    linarith

end SharpRow

section AlphaFamily

variable {K K' : ℝ → ℝ → ℝ}

/-- The setup of `thmB_family_setup` with the constants `C_q`, `K_sv` chosen before the extra
largeness condition `D₁(a + 1)^{k₁} ≤ P`. -/
theorem thmB_family_setup_unif (hF : ColdFamily K K') {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {M : ℝ} (hM : 100 ≤ M) :
    ∃ Cq : ℝ, 0 < Cq ∧ ∃ Ksv : ℝ, 0 ≤ Ksv ∧
      (∀ (Z Rt : ℝ) (ς ς' r : ℝ → ℝ), 20 ≤ Z →
        (∀ η ∈ Icc (-Z) Z, HasDerivAt ς (ς' η) η) →
        (∀ η ∈ Icc (-Z) Z, HasDerivAt ς' (stripQ η * ς η + r η) η) →
        (∀ η ∈ Icc (-Z) Z, |r η| ≤ Rt) →
        ∀ η ∈ Icc (-Z) Z,
          |ς η - (ς 20 * fundY2' 20 - ς' 20 * fundY2 20) * fundY1 η| ≤
              Ksv * (1 + η ^ 2) * (Rt + |ς Z| + |ς' Z|) ∧
          |ς' η - (ς 20 * fundY2' 20 - ς' 20 * fundY2 20) * fundY1' η| ≤
              Ksv * (1 + |η|) * (Rt + |ς Z| + |ς' Z|)) ∧
      ∀ (D₁ : ℝ) (k₁ : ℕ), ∃ β₀ : ℝ, ∀ β ≥ β₀, ∃ P : ℝ,
        DirectHypM M (mZero K K' β ν).2.2.2.1 ν (famMu K K' ν β) P innerC0 Cq
          (profE K K' β ν (mZero K K' β ν))
          (fun x => profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0))
          (asmF K K' β ν (mZero K K' β ν)) (asmF' K K' β ν (mZero K K' β ν)) ∧
        (∃ ξm, 0 ≤ ξm ∧ profE K K' β ν (mZero K K' β ν) ξm = ν * P ^ 2 / 2) ∧
        thmBD M Ksv Cq * ((mZero K K' β ν).2.2.2.1 + 1) ^ 12 ≤ P ∧
        10 ^ 40 * thmBY M Ksv Cq (mZero K K' β ν).2.2.2.1 ^ 20 ≤ P ∧
        2 + 400 / (ν⁻¹ - 1) ≤ (mZero K K' β ν).2.2.2.1 ∧
        D₁ * ((mZero K K' β ν).2.2.2.1 + 1) ^ k₁ ≤ P ∧
        ∀ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile) (lam : ℝ)
          (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ),
          HypERow K K' ν β hν1 hν2 ha Pr lam ψ →
          ∃ wu wv : ouDomain ha, RowDensities ha ψ wu wv ∧
            RowODE (mZero K K' β ν).2.2.2.1 ν lam (famMu K K' ν β)
              (profE K K' β ν (mZero K K' β ν))
              (fun x => profE K K' β ν (mZero K K' β ν) x *
                asmF K K' β ν (mZero K K' β ν) (max x 0))
              (rowRe ha wu) (rowReD ha wu) (rowRe ha wv) (rowReD ha wv) ∧
            RowGrowth (mZero K K' β ν).2.2.2.1 ν (rowRe ha wu) (rowReD ha wu) (rowRe ha wv)
              (rowReD ha wv) ∧
            IntegrableOn (fun x => gw (mZero K K' β ν).2.2.2.1 x * rowRe ha wu x ^ 2) (Ioi 0) ∧
            IntegrableOn (fun x => gw (mZero K K' β ν).2.2.2.1 x * rowRe ha wv x ^ 2) (Ioi 0) ∧
            ∫ x in Ioi 0, gw (mZero K K' β ν).2.2.2.1 x * rowRe ha wu x ^ 2 ≤ ‖ψ‖ ^ 2 ∧
            ∫ x in Ioi 0, gw (mZero K K' β ν).2.2.2.1 x * rowRe ha wv x ^ 2 ≤ ‖ψ‖ ^ 2 ∧
            |lam| ≤ (mZero K K' β ν).2.2.2.1 / 16 := by
  have hM10 : (10 : ℝ) ≤ M := by linarith
  obtain ⟨Cq, hCq, β₁, hS⟩ := hypE_setupM hF hν1 hν2 hM10
  obtain ⟨Ksv, hKsv0, hKsv⟩ := strip_variation (ηh := 20) (by norm_num)
  refine ⟨Cq, hCq, Ksv, hKsv0, hKsv, fun D₁ k₁ => ?_⟩
  set W := (1 + clM10) * (1 + clM4) * M * (1 + Ksv) * (1 + Cq) with hWdef
  obtain ⟨a₀, ha₀⟩ := Filter.eventually_atTop.1
    ((((eventually_poly_le_exp (thmBD M Ksv Cq) (1 / 3) 12 (by norm_num)).and
      (eventually_poly_le_exp (10 ^ 40 * W ^ 20) (1 / 3) 20 (by norm_num))).and
      (eventually_ge_atTop (2 + 400 / (ν⁻¹ - 1)))).and
      (eventually_poly_le_exp D₁ (1 / 3) k₁ (by norm_num)))
  obtain ⟨β₂, hβ₂⟩ := Filter.eventually_atTop.1
    ((famA_tendsto_atTop hF ⟨hν1, hν2.le⟩).eventually_ge_atTop a₀)
  refine ⟨max β₁ β₂, fun β hβ => ?_⟩
  obtain ⟨P, H, hscale, hrows⟩ := hS β (le_trans (le_max_left _ _) hβ)
  have haa : a₀ ≤ (mZero K K' β ν).2.2.2.1 := hβ₂ β (le_trans (le_max_right _ _) hβ)
  obtain ⟨⟨⟨hD, hYb⟩, haν⟩, hD1⟩ := ha₀ _ haa
  have hPa := H.hPa.1
  have e3 : exp (1 / 3 * (mZero K K' β ν).2.2.2.1) = exp ((mZero K K' β ν).2.2.2.1 / 3) := by
    congr 1; ring
  rw [e3] at hD hYb hD1
  have hY : thmBY M Ksv Cq (mZero K K' β ν).2.2.2.1 = W * ((mZero K K' β ν).2.2.2.1 + 1) := by
    rw [hWdef]; rfl
  refine ⟨P, H, hscale, hD.trans hPa, ?_, haν, hD1.trans hPa, fun ha Pr lam ψ hrow => ?_⟩
  · rw [hY, mul_pow, ← mul_assoc]; exact hYb.trans hPa
  obtain ⟨wu, wv, hrep, R, G⟩ := hrows ha Pr lam ψ hrow
  obtain ⟨hnu, hnv⟩ := density_norm_le ψ _ _ hrep
  obtain ⟨hIu, hu2⟩ := re_sq_integral_le ha wu
  obtain ⟨hIv, hv2⟩ := re_sq_integral_le ha wv
  refine ⟨wu, wv, hrep, R, G, hIu, hIv,
    hu2.trans (pow_le_pow_left₀ (norm_nonneg _) hnu 2),
    hv2.trans (pow_le_pow_left₀ (norm_nonneg _) hnv 2), hrow.2.2.2.2.2⟩


set_option maxHeartbeats 2000000 in
/-- **Lemma `directv4:lem:alpha` for the constructed family** at every strip width `M ≥ 100`: for
fixed `ν ∈ [1/2, 1)` there is `N_s` such that for every `ε > 0` there is `β₀` such that for
`β ≥ β₀`, with the true scale `P`, every nonzero Hyp-E row has an `α ∈ ℝ` (`Lα = Γ₁(20)`, the
inner-mode coefficient of Lemma `directv4:lem:strip`, whose first estimate is restated) such that for
every `S ≥ S_v`, with `N(a) = N_s(a + 1)¹⁹`:
`|α| ≤ (2 + ε)|λ||∫_0^∞ mψ_v|/(Pm(1)) + N(a)[P^{-2}S + P^{-1}|λ|‖ψ‖ + P^{3-M}‖ψ‖]` and
`|α| ≤ N(a)[|λ|‖ψ‖ + P^{-2}S + P^{3-M}‖ψ‖]`. -/
theorem directv4_alpha_family (hF : ColdFamily K K') {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {M : ℝ} (hM : 100 ≤ M) :
    ∃ Ns : ℝ, 0 ≤ Ns ∧ ∀ ε : ℝ, 0 < ε → ∃ β₀ : ℝ, ∀ β ≥ β₀, ∃ P : ℝ, 0 < P ∧
      (∀ x, 0 ≤ x → rowE K K' ν β x ≤ ν * P ^ 2 / 2) ∧
      (∃ ξm, 0 ≤ ξm ∧ rowE K K' ν β ξm = ν * P ^ 2 / 2) ∧
      ∀ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile) (lam : ℝ)
        (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ),
        HypERow K K' ν β hν1 hν2 ha Pr lam ψ → ψ ≠ 0 →
        ∃ wu wv : ouDomain ha, RowDensities ha ψ wu wv ∧ ∃ α : ℝ,
          ∀ S : ℝ, 0 ≤ S → (∀ ξ ≥ 1 + (-(M * log P) - innerC0) / P,
              |rowRe ha wv ξ| ≤ S * (1 + ξ)) →
            (∀ η ∈ Icc (-(M * log P)) (M * log P),
              |stripS ν (rowRe ha wu) (rowRe ha wv) P η - ν⁻¹ * α * fundY1 η| ≤
                Ns * ((mZero K K' β ν).2.2.2.1 + 1) ^ 19 * (1 + η ^ 2) *
                  (S / P ^ 2 + (|lam| * ‖ψ‖ + |α|) / P + P ^ (2 - M) * ‖ψ‖ +
                    P ^ (-(M / 40)) * |α|)) ∧
            |α| ≤ (2 + ε) * (|lam| *
                |∫ x in Ioi 0, gw (mZero K K' β ν).2.2.2.1 x * rowRe ha wv x|) /
                (P * gw (mZero K K' β ν).2.2.2.1 1) +
              Ns * ((mZero K K' β ν).2.2.2.1 + 1) ^ 19 *
                (S / P ^ 2 + |lam| * ‖ψ‖ / P + P ^ (3 - M) * ‖ψ‖) ∧
            |α| ≤ Ns * ((mZero K K' β ν).2.2.2.1 + 1) ^ 19 *
                (|lam| * ‖ψ‖ + S / P ^ 2 + P ^ (3 - M) * ‖ψ‖) := by
  obtain ⟨Cq, hCq, Ksv, hKsv0, hKsv, hS⟩ := thmB_family_setup_unif hF hν1 hν2 hM
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ, W = (1 + clM10) * (1 + clM4) * M * (1 + Ksv) * (1 + Cq) :=
    ⟨_, rfl⟩
  have hM10 := clM10_nonneg
  have hM4 := clM4_nonneg
  have hW1 : 1 ≤ W := by
    have h1 : 1 ≤ (1 + clM10) * (1 + clM4) := by nlinarith
    have h2 : 1 ≤ (1 + clM10) * (1 + clM4) * M := by nlinarith
    have h3 : 1 ≤ (1 + clM10) * (1 + clM4) * M * (1 + Ksv) := by nlinarith
    rw [hWdef]; nlinarith
  have hν0 : 0 < ν := by linarith
  refine ⟨3 * 10 ^ 10 * (1 + Ksv) * M ^ 2 * W ^ 19, by positivity, fun ε hε => ?_⟩
  obtain ⟨β₀, hS'⟩ := hS (5 * 10 ^ 9 * W ^ 19 * (2 + ε) / ε) 19
  refine ⟨β₀, fun β hβ => ?_⟩
  obtain ⟨P, H, hscale, hPbig, hYP, haν, hD1, hrows⟩ := hS' β hβ
  have hP0 : 0 < P := lt_of_lt_of_le (exp_pos _) H.hPa.1
  refine ⟨P, hP0, fun x hx => (H.hE x hx).2, hscale, fun ha Pr lam ψ hrow hψ => ?_⟩
  obtain ⟨wu, wv, hrep, R, G, hIu, hIv, hu2, hv2, hlam⟩ := hrows ha Pr lam ψ hrow
  have hNp : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ
  have h := regime_of_hypM H hM hKsv0 hCq.le hPbig
  have hY : thmBY M Ksv Cq (mZero K K' β ν).2.2.2.1 = W * ((mZero K K' β ν).2.2.2.1 + 1) := by
    rw [hWdef]; rfl
  have hA1 : 1 ≤ (mZero K K' β ν).2.2.2.1 + 1 := by linarith [H.ha]
  have hPm : 1 / 120 ≤ P * gw (mZero K K' β ν).2.2.2.1 1 := by rw [gw_one]; exact H.hm1.1
  refine ⟨wu, wv, hrep, ν * (stripS ν (rowRe ha wu) (rowRe ha wv) P 20 * fundY2' 20 -
    stripS' ν (rowReD ha wu) (rowReD ha wv) P 20 * fundY2 20), fun S hS0 hSv => ?_⟩
  have hLα : ν⁻¹ * (ν * (stripS ν (rowRe ha wu) (rowRe ha wv) P 20 * fundY2' 20 -
      stripS' ν (rowReD ha wu) (rowReD ha wv) P 20 * fundY2 20)) =
      stripS ν (rowRe ha wu) (rowRe ha wv) P 20 * fundY2' 20 -
        stripS' ν (rowReD ha wu) (rowReD ha wv) P 20 * fundY2 20 := by field_simp
  rw [hLα]
  obtain ⟨hstr, -, -⟩ := strip_alpha_row R H G hIu hIv hNp hu2 hv2 hM hKsv0 hKsv hCq.le hlam
    haν hPbig hS0 hSv
  obtain ⟨hmain, hJ⟩ := alpha_sharp_row R H G hIu hIv hNp hu2 hv2 hM hKsv0 hKsv hCq.le hlam
    haν hPbig hS0 hSv
  rw [hY] at hstr hmain hYP
  obtain ⟨h1, h2⟩ := alpha_family_sharp_arith hW1 hA1 hM hKsv0 hε hν0 hν2.le h.P1
    (gw_pos _ 1) hPm hD1 hYP (abs_nonneg _) hJ (norm_nonneg _) hS0 hmain
  exact ⟨fun η hη => alpha_family_strip_arith hW1 hA1 hM hKsv0 hν0 hν1 hP0 (norm_nonneg _) hS0
    (hstr η hη).1, h1, h2⟩

end AlphaFamily

end ThermoBlowup
