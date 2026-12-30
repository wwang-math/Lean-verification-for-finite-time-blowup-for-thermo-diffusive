/-
Copyright (c) 2026. All rights reserved.

# Theorem `uc8:pinned`: the pointwise bounds of the frame columns

* `FrameData.frameHyp`: the hypotheses of the real-variable analysis for every admissible `θ`;
* `FrameBounds`, **`frame_core_family`**: for every `H ≥ 0`, every cut `K ≥ 190H + 2500` and all large
  `β`, uniformly in `½ ≤ ν < 1`, every nonzero `φ` with `𝓛_βφ = λφ`, `(9/10)a ≤ λ ≤ 3a`, has
  `c = ℓφ ≠ 0`, `|φ| ≤ 3P|c|` and `|φ − cF_a| ≤ Na⁹|c|` on the strip, and the bounds of Steps 1, 2 and
  4′ of the paper's proof on the cold and on the hot side (paper lines 27281–27387). The hypothesis (Q)
  is not used: the eigenvectors of the realized operator are bounded.
-/
import ThermoBlowup.FrameStrip

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.FrameCol

open ThermoBlowup.FastCol ThermoBlowup.Dyn ThermoBlowup.FimiSpec ThermoBlowup.BurnRows

/-- `P^{−(H+12)}·P^{12} = P^{−H}`. -/
lemma eps_pow {P H : ℝ} (hP : 0 < P) : P ^ (-(H + 12)) * P ^ 12 = P ^ (-H) := by
  rw [← Real.rpow_natCast P 12, ← Real.rpow_add hP]
  congr 1
  push_cast
  ring

/-- The hypotheses `FrameHyp` for every admissible `θ`. -/
theorem FrameData.frameHyp {H K KZ Cr : ℝ} {ω : ℝ → ℝ} {ν β a P Ps μ xc s xh Z : ℝ}
    (F : FrameData H K KZ Cr ω ν β a P Ps μ xc s xh Z) (hH : 0 ≤ H) (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν ≤ 1) {E G : ℝ → ℝ}
    (hE : E = profE canonK canonK' β ν (mZero canonK canonK' β ν))
    (hG : G = fun x => profE canonK canonK' β ν (mZero canonK canonK' β ν) x *
      asmF canonK canonK' β ν (mZero canonK canonK' β ν) (max x 0))
    {lam θ : ℝ} (hl3 : lam ≤ 3 * a) (hθ0 : 3 / 4 ≤ θ) (hθ1 : θ ≤ 1) (hθ2 : θ * a + 1 ≤ lam - μ) :
    FrameHyp a ν lam μ P θ (P ^ (-(H + 12))) H xc s (cutPoint K P) (evenExt E) (evenExt G) := by
  have hP0 : 0 < P := by linarith [F.hP12]
  have ha0 : 0 < a := by linarith [F.ha]
  have hxc0 := F.hxc1
  refine
    { ha := F.ha
      hν1 := hν1
      hν2 := hν2
      hμ0 := F.hμ0.le
      hμ1 := F.hμ1
      hlam2 := hl3
      hexpP := F.hexpP
      haP := by linarith [F.haP]
      hθ0 := hθ0
      hθ1 := hθ1
      hθ2 := hθ2
      hE := fun x hx => by rw [evenExt_of_nonneg hx, hE]; exact F.hE x hx
      hF := fun x hx => by rw [evenExt_of_nonneg hx, hG]; exact F.hF x hx
      hH := hH
      hε0 := Real.rpow_pos_of_pos hP0 _
      hε1 := (eps_pow hP0).le
      hcold := fun x hx => by
        rw [evenExt_of_nonneg hx.1, evenExt_of_nonneg hx.1, hE, hG]; exact F.hcold x hx
      hhot := fun x hx => by
        rw [evenExt_of_nonneg (by linarith [F.hs1]), hG]; exact F.hhot x hx
      hEhot := fun x hx => by
        rw [evenExt_of_nonneg (by linarith [F.hs1, hx.1]), hE]; exact F.hEhot x hx
      hxc0 := by linarith
      hxc1 := F.hxcK.trans F.hK1
      hs := F.hs1
      hgap := F.hgap
      hxZ := by linarith [F.hxhK, F.hxh2]
      hlen := ?_ }
  have h1 := mul_le_mul_of_nonneg_left (sub_le_sub_right F.hxhK xc) ha0.le
  have h2 : 0 ≤ a * (cutPoint K P - xc) :=
    mul_nonneg ha0.le (by linarith [F.hxcK, F.hK1, F.hs1, F.hsK])
  linarith [F.hlen]

/-- **The pointwise bounds of a frame column** `φ = (u, v)` in terms of the pin coefficient
`c = ℓφ`, `B = (13/5)P|c|`, `ε = P^{−H−12}`: on the strip `[x_c, x_h] ⊇ [x(−K), x(K)]`, on the cold
side `[0, x_c]`, and beyond `x(K)`. -/
structure FrameBounds (H K N h₁ : ℝ) (a P ν μ lam xc xh : ℝ) (c : ℂ) (u u' v v' : ℝ → ℂ)
    (Fu Fv : ℝ → ℝ) : Prop where
  hc : c ≠ 0
  strip : ∀ x ∈ Icc xc xh, ‖u x‖ + ‖v x‖ ≤ 3 * P * ‖c‖
  stripB : ∀ x ∈ Icc xc xh, ‖u x‖ ≤ 13 / 5 * P * ‖c‖ ∧ ‖v x‖ ≤ 13 / 5 * P * ‖c‖
  chi : ∀ x ∈ Icc xc xh, ‖u x - c * (Fu x : ℂ)‖ ≤ N * a ^ 9 * ‖c‖ ∧
    ‖v x - c * (Fv x : ℂ)‖ ≤ N * a ^ 9 * ‖c‖
  stripD : ∀ x ∈ Icc xc (cutPoint K P), ‖u' x‖ ≤ N * a * P ^ 2 * ‖c‖ ∧
    ‖v' x‖ ≤ N * a * P ^ 2 * ‖c‖
  cold : ∀ x ∈ Icc 0 xc, (‖u x‖ ≤ 11 * P * ‖c‖ ∧ ‖v x‖ ≤ 11 * P * ‖c‖) ∧
    ‖u' x‖ ≤ 50 * a * P ^ 2 * ‖c‖ ∧ ‖v' x‖ ≤ 50 * a * P ^ 2 * ‖c‖
  coldF : ∀ θ : ℝ, 3 / 4 ≤ θ → θ ≤ 1 → θ * a + 1 ≤ lam - μ → ∀ x ∈ Icc 0 xc,
    gaussW a ν x * ‖u' x‖ ≤ 42 * a * (gaussW a ν xc ^ θ + P ^ (-(H + 12)) * P ^ 3) * (P * ‖c‖) ∧
    gaussW a 1 x * ‖v' x‖ ≤ 42 * a * (gaussW a 1 xc ^ θ + P ^ (-(H + 12)) * P ^ 3) * (P * ‖c‖)
  coldS : ∀ x ∈ Icc 0 xc,
    (ouW a x * ‖u x‖ ^ 2 ≤ 28 * (ouW a xc + (P ^ (-(H + 12)) * P ^ 3) ^ 2) * (P * ‖c‖) ^ 2 ∧
      ouW a x * ‖v x‖ ^ 2 ≤ 28 * (ouW a xc + (P ^ (-(H + 12)) * P ^ 3) ^ 2) * (P * ‖c‖) ^ 2) ∧
    ouW a x * ‖u' x‖ ^ 2 ≤ 3500 * a ^ 2 * (P * ‖c‖) ^ 2 ∧
      ouW a x * ‖v' x‖ ^ 2 ≤ 3500 * a ^ 2 * (P * ‖c‖) ^ 2
  lower : ∀ x ∈ Icc (xc - 1 / a) xc, h₁ * P * ‖c‖ ≤ ‖v x‖
  hot : ∀ x, cutPoint K P ≤ x →
    ‖u x‖ ≤ P ^ (-H) / P ^ 6 * ‖c‖ * (1 + x) ∧ x * ‖u' x‖ ≤ P ^ (-H) / P ^ 4 * ‖c‖ * (1 + x) ∧
    ‖v x‖ ≤ N * a ^ 9 * ‖c‖ * (1 + x) ∧ x * ‖v' x‖ ≤ N * a ^ 9 * ‖c‖ * (1 + x)

/-- An element of the pair space whose representatives vanish on `[0, ∞)` is zero. -/
lemma eq_zero_of_rep {a : ℝ} (ha : 0 < a) {U : H2Space a} (hU : R10.pairFormDomain ha U)
    (h : ∀ x, 0 ≤ x → ouRep ha U.1 x = 0 ∧ ouRep ha U.2 x = 0) : U = 0 := by
  have key : ∀ {w : Lp ℂ 2 (ouMeasure a)}, w ∈ formDomain ha → (∀ x, 0 ≤ x → ouRep ha w x = 0) →
      w = 0 := by
    intro w hw h0
    refine Lp.ext ?_
    have h1 := (ouRep_spec ha hw).2.1
    have h2 : ∀ᵐ x ∂(ouMeasure a), 0 < x := ae_ouMeasure_of_pos (b := a) fun x hx => hx
    filter_upwards [h1, h2, Lp.coeFn_zero ℂ 2 (ouMeasure a)] with x e1 e2 e3
    rw [e1, h0 x e2.le, e3]; rfl
  exact Prod.ext (key hU.1 fun x hx => (h x hx).1) (key hU.2 fun x hx => (h x hx).2)

set_option maxHeartbeats 1000000 in
/-- **The frame columns of the constructed family: the pointwise bounds.** For every `H ≥ 0` and every
cut `K ≥ 190H + 2500` there are `N ≥ 1`, `h₁ > 0` such that for all large `β`, uniformly in
`½ ≤ ν < 1`, every nonzero eigen-column `φ` of the realized `𝓛_β` with eigenvalue
`(9/10)a ≤ λ ≤ 3a` has `c = ℓφ ≠ 0` and satisfies `FrameBounds`. -/
theorem frame_core_family {ω : ℝ → ℝ} (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) {H K : ℝ} (hH : 0 ≤ H)
    (hK : 190 * H + 2500 ≤ K) :
    ∃ KZ Cr N h₁ : ℝ, 1 ≤ KZ ∧ 1 ≤ Cr ∧ 1 ≤ N ∧ 0 < h₁ ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν, 1 / 2 ≤ ν → ν < 1 →
      ∃ xc s xh Z : ℝ, FrameData H K KZ Cr ω ν β (refA ν β) (Dyn.refP ν β)
        (ThermoBlowup.refP canonK canonK' ν β) (refMu ν β) xc s xh Z ∧
      ∀ D : ProfileCoupledData ν β (refA ν β),
      ∀ (φ : (ouDomain D.ha).prod (ouDomain D.ha)) (lam : ℝ),
        D.linOp φ = (lam : ℂ) • (φ : H2Space (refA ν β)) → (φ : H2Space (refA ν β)) ≠ 0 →
        9 / 10 * refA ν β ≤ lam → lam ≤ 3 * refA ν β →
        FrameBounds H K N h₁ (refA ν β) (Dyn.refP ν β) ν (refMu ν β) lam xc xh
          (R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) (φ : H2Space (refA ν β)))
          (ouRep D.ha (φ : H2Space (refA ν β)).1) (ouRepD D.ha (φ : H2Space (refA ν β)).1)
          (ouRep D.ha (φ : H2Space (refA ν β)).2) (ouRepD D.ha (φ : H2Space (refA ν β)).2)
          (refFaU ν β) (refFaV ν β) := by
  obtain ⟨KZ, Cr, hKZ, hCr, βD, hD⟩ := frameData_family hω hωs hd₀ hH hK
  obtain ⟨Ns, hNs, hstrip⟩ := frame_strip hω hωs (H := H) (K := K) hH hKZ hCr
  obtain ⟨βH, hHy⟩ := fuelHyp_family
  obtain ⟨βR, hR⟩ := refColAt_facts hω hωs hd₀
  obtain ⟨h₀, hh₀⟩ : ∃ h₀, h₀ = -fundY1 0 := ⟨_, rfl⟩
  have hh : 0 < h₀ := by rw [hh₀]; exact edge_pos
  have hh1 : h₀ ≤ 1 := by rw [hh₀]; linarith [(fundY1_bounds 0).1]
  obtain ⟨P₁, -, hP₁⟩ := exists_log_pow_le (100 * Ns * 3 ^ 9 / h₀) 9
  obtain ⟨βC, hC⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨N, hN⟩ : ∃ N, N = 100 * Ns + 40 * Cr + 30000 * KZ + 200 := ⟨_, rfl⟩
  refine ⟨KZ, Cr, N, h₀ / 200, hKZ, hCr, by rw [hN]; linarith, by positivity,
    max (max βD βH) (max βR (max βC P₁)), fun β hβ ν hν1 hν2 => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβD, hβH⟩, hβR, hβC, hβP⟩ := hβ
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  obtain ⟨xc, s, xh, Z, F⟩ := hD β hβD ν hν1 hν2
  refine ⟨xc, s, xh, Z, F, fun D φ lam hφ hφ0 hl1 hl2 => ?_⟩
  have hPβ : β ≤ Dyn.refP ν β := (hC β hβC ν hνI).hPβ
  obtain ⟨hEc, hFc, hb, Fn, Hn⟩ := hHy β hβH ν hνI D
  obtain ⟨hdom, hrep, -⟩ := hR β hβR ν hνI D.ha
  obtain ⟨P, hP⟩ : ∃ P, P = Dyn.refP ν β := ⟨_, rfl⟩
  obtain ⟨Ps, hPs⟩ : ∃ Ps, Ps = ThermoBlowup.refP canonK canonK' ν β := ⟨_, rfl⟩
  rw [← hP] at hPβ
  rw [← hP, ← hPs] at F
  rw [← hP]
  have ha : 50000 ≤ refA ν β := F.ha
  have ha0 : 0 < refA ν β := by linarith
  have ha1 : 1 ≤ refA ν β := by linarith
  have hP12 := F.hP12
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hPs0 : 0 < Ps := by linarith [F.hPs12]
  have ha9 : 1 ≤ refA ν β ^ 9 := one_le_pow₀ ha1
  -- the threshold
  have hT : 100 * (Ns * refA ν β ^ 9) ≤ h₀ * P := by
    have h1 := hP₁ P (hβP.trans hPβ)
    rw [div_mul_eq_mul_div, div_le_iff₀ hh] at h1
    have h2 : refA ν β ^ 9 ≤ (3 * Real.log P) ^ 9 := pow_le_pow_left₀ ha0.le F.halog 9
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 100 * Ns)
    have h4 : 100 * Ns * (3 * Real.log P) ^ 9 = 100 * Ns * 3 ^ 9 * Real.log P ^ 9 := by ring
    linarith
  have hhP : h₀ * P ≤ P := mul_le_of_le_one_left hP0.le hh1
  have hNa : 1 ≤ Ns * refA ν β ^ 9 := one_le_mul_of_one_le_of_one_le hNs ha9
  -- the column
  obtain ⟨u, hu⟩ : ∃ u, u = ouRep D.ha (φ : H2Space (refA ν β)).1 := ⟨_, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u', u' = ouRepD D.ha (φ : H2Space (refA ν β)).1 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = ouRep D.ha (φ : H2Space (refA ν β)).2 := ⟨_, rfl⟩
  obtain ⟨v', hv'⟩ : ∃ v', v' = ouRepD D.ha (φ : H2Space (refA ν β)).2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = R10.pinX D.ha ω P (profW' ν β) (φ : H2Space (refA ν β)) := ⟨_, rfl⟩
  rw [← hu, ← hu', ← hv, ← hv', ← hc]
  have hform : R10.pairFormDomain D.ha (φ : H2Space (refA ν β)) :=
    R10.pairFormDomain.of_ouDomain φ.2
  have cu : ContinuousOn u (Ici 0) := by rw [hu]; exact (ouRep_spec D.ha hform.1).1
  have cv : ContinuousOn v (Ici 0) := by rw [hv]; exact (ouRep_spec D.ha hform.2).1
  have hU : coupledOp D.ha hν1 hν2.le D.prof.Vm D.prof.Bm (D.prof.Cm hν0) (D.prof.Rm hν0) φ =
      (lam : ℂ) • (φ : H2Space (refA ν β)) := hφ
  have hμq := D.hμ_eq
  have hμ1 : D.prof.μ ≤ 1 := by rw [hμq]; exact F.hμ1
  have hμ0 : 0 ≤ D.prof.μ := by rw [hμq]; exact F.hμ0.le
  obtain ⟨R₀, hR0, hRa, hrow⟩ := F.hfar
  have R : CplxCol (refA ν β) ν lam (refMu ν β) (evenExt D.prof.E) (evenExt D.prof.F)
      u u' v v' := by
    intro L hL hL1
    have h1 := colODE_of_eigen D.prof D.ha hν1 hν2 hν0 hEc hFc Hn φ hU hR0 hRa (by linarith) hμ1
      (fun x hx => by
        have h2 := hrow x hx
        rw [D.hE_eq, D.hF_eq]; exact h2) L hL hL1
    rw [hμq, ← hu, ← hu', ← hv, ← hv'] at h1
    exact h1
  have hFH : ∀ {θ : ℝ}, 3 / 4 ≤ θ → θ ≤ 1 → θ * refA ν β + 1 ≤ lam - refMu ν β →
      FrameHyp (refA ν β) ν lam (refMu ν β) P θ (P ^ (-(H + 12))) H xc s (cutPoint K P)
        (evenExt D.prof.E) (evenExt D.prof.F) := fun h1 h2 h3 =>
    F.frameHyp hH hν1 hν2.le D.hE_eq D.hF_eq hl2 h1 h2 h3
  have h17 := hFH (θ := 17 / 20) (by norm_num) (by norm_num) (by linarith [F.hμ1])
  -- the geometry of the cuts
  have hsZ := F.hsK
  have hs1 := F.hs1
  have hxc0 := F.hxc1
  have hxc1 : xc ≤ 1 := F.hxcK.trans F.hK1
  have hZh := F.hxhK
  have hxh2 := F.hxh2
  have hch : xc ≤ xh := by linarith
  have hcI : xc ∈ Icc xc xh := ⟨le_rfl, hch⟩
  have hsI : s ∈ Icc xc xh := ⟨by linarith, by linarith⟩
  have hZI : cutPoint K P ∈ Icc xc xh := ⟨by linarith, hZh⟩
  have hhI : xh ∈ Icc xc xh := ⟨hch, le_rfl⟩
  have hsub : Icc xc xh ⊆ Ici 0 := fun x hx => by
    have : 0 ≤ x := by linarith [hx.1]
    exact this
  have h4a : 1 / (4 * refA ν β) ≤ 1 / 100 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  -- the supremum on the strip
  have hmc : ContinuousOn (fun x => max ‖u x‖ ‖v x‖) (Icc xc xh) :=
    ContinuousOn.sup (cu.mono hsub).norm (cv.mono hsub).norm
  obtain ⟨x₀, hx₀, hmax⟩ := (isCompact_Icc (a := xc) (b := xh)).exists_isMaxOn
    (nonempty_Icc.mpr hch) hmc
  obtain ⟨B₀, hB₀⟩ : ∃ B₀, B₀ = max ‖u x₀‖ ‖v x₀‖ := ⟨_, rfl⟩
  have hB : ∀ x ∈ Icc xc xh, ‖u x‖ ≤ B₀ ∧ ‖v x‖ ≤ B₀ := by
    intro x hx
    have h1 : max ‖u x‖ ‖v x‖ ≤ max ‖u x₀‖ ‖v x₀‖ := hmax hx
    rw [← hB₀] at h1
    exact ⟨(le_max_left _ _).trans h1, (le_max_right _ _).trans h1⟩
  have hB0 : 0 ≤ B₀ := (norm_nonneg _).trans (hB xc hcI).1
  have hq0 : 0 < P ^ (-H) := Real.rpow_pos_of_pos hP0 _
  have hq1 : P ^ (-H) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith)
  have hP6 : 1 ≤ P ^ 6 := one_le_pow₀ hP1
  have hqB : ∀ {T : ℝ}, 0 ≤ T → P ^ (-H) / P ^ 6 * T ≤ T := fun hT0 =>
    mul_le_of_le_one_left hT0 ((div_le_one (by positivity)).mpr (hq1.trans hP6))
  have hcold := cplx_cold h17 R (hB xc hcI).1 (hB xc hcI).2
  have hhot := cplx_hot h17 R (V := B₀) (hB s hsI).1 (hB s hsI).2 hsZ (hB _ hZI).2 (hqB hB0)
  -- the amplitude around the strip
  have hamp : ∀ x ∈ Icc (xc - 1 / (4 * refA ν β)) (xh + 1 / (4 * refA ν β)),
      ‖u x‖ ≤ 5 * B₀ ∧ ‖v x‖ ≤ 5 * B₀ := by
    intro x hx
    rcases le_total x xc with h1 | h1
    · obtain ⟨⟨k1, k2⟩, -⟩ := hcold x ⟨by linarith [hx.1], h1⟩
      exact ⟨by linarith, by linarith⟩
    · rcases le_total x xh with h2 | h2
      · obtain ⟨k1, k2⟩ := hB x ⟨h1, h2⟩
        exact ⟨by linarith, by linarith⟩
      · obtain ⟨k1, -, k2, -⟩ := hhot x (hZh.trans h2)
        have h3 : B₀ * (1 + x) ≤ B₀ * (5 / 2) := mul_le_mul_of_nonneg_left (by linarith [hx.2]) hB0
        have h4 : P ^ (-H) / P ^ 8 * B₀ * (1 + x) ≤ B₀ * (1 + x) := by
          have h5 : P ^ (-H) / P ^ 8 ≤ 1 :=
            (div_le_one (by positivity)).mpr (hq1.trans (one_le_pow₀ hP1))
          have h6 : 0 ≤ B₀ * (1 + x) := mul_nonneg hB0 (by linarith)
          have := mul_le_mul_of_nonneg_right h5 h6
          linarith
        exact ⟨by linarith, by linarith⟩
  have hPs4 : Ps ^ 4 ≤ 2 * P ^ 4 := by
    have h1 := pow_le_pow_left₀ hPs0.le F.hPs2 4
    have h2 : (101 / 100 * P) ^ 4 = 104060401 / 100000000 * P ^ 4 := by ring
    have h3 : 0 ≤ P ^ 4 := by positivity
    linarith
  have hP4 : (100 : ℝ) ≤ P ^ 4 := by
    have h1 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10 ^ 12) hP12 4
    exact le_trans (by norm_num) h1
  have hhu : ∀ x ∈ Icc xh (xh + 1 / (4 * refA ν β)), ‖u x‖ ≤ B₀ * Ps ^ (-(4 : ℝ)) := by
    intro x hx
    obtain ⟨k1, -⟩ := hhot x (hZh.trans hx.1)
    refine k1.trans ?_
    have h1 : Ps ^ (-(4 : ℝ)) = 1 / Ps ^ 4 := by
      rw [Real.rpow_neg hPs0.le, one_div]
      congr 1
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h1, mul_one_div, le_div_iff₀ (by positivity)]
    have h2 : 0 ≤ 1 + x := by linarith [hx.1]
    have h3 : 1 + x ≤ 5 / 2 := by linarith [hx.2]
    have h4 : P ^ (-H) / P ^ 8 * Ps ^ 4 ≤ 1 / 50 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have h5 : P ^ (-H) * Ps ^ 4 ≤ 1 * (2 * P ^ 4) :=
        mul_le_mul hq1 hPs4 (by positivity) zero_le_one
      have h6 : 100 * P ^ 4 ≤ P ^ 4 * P ^ 4 := mul_le_mul_of_nonneg_right hP4 (by positivity)
      have h7 : P ^ 4 * P ^ 4 = P ^ 8 := by ring
      linarith
    have h5 := mul_le_mul h4 h3 h2 (by norm_num)
    have h6 := mul_le_mul_of_nonneg_right h5 hB0
    have h7 : 2 * (P ^ (-H) / P ^ 8 * B₀ * (1 + x)) * Ps ^ 4 =
        2 * (P ^ (-H) / P ^ 8 * Ps ^ 4 * (1 + x) * B₀) := by ring
    linarith
  have htr : ‖u xh‖ ≤ B₀ / Ps ^ 2 ∧ Ps⁻¹ * ‖u' xh‖ ≤ B₀ / Ps ^ 2 := by
    obtain ⟨k1, k2, -⟩ := hhot xh hZh
    have hPs1 : 1 ≤ Ps := by linarith [F.hPs12]
    have hx1 : 1 ≤ xh := by linarith
    have hPs2 : Ps ^ 2 ≤ Ps ^ 4 := pow_le_pow_right₀ hPs1 (by norm_num)
    constructor
    · have h1 := hhu xh ⟨le_rfl, by linarith [(by positivity : 0 < 1 / (4 * refA ν β))]⟩
      refine h1.trans ?_
      have h2 : Ps ^ (-(4 : ℝ)) = 1 / Ps ^ 4 := by
        rw [Real.rpow_neg hPs0.le, one_div]
        congr 1
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [h2, mul_one_div]
      exact div_le_div_of_nonneg_left hB0 (by positivity) hPs2
    · have h1 : ‖u' xh‖ ≤ xh * ‖u' xh‖ := le_mul_of_one_le_left (norm_nonneg _) hx1
      rw [inv_mul_eq_div, div_le_div_iff₀ hPs0 (by positivity)]
      have h2 : ‖u' xh‖ * Ps ≤ B₀ := by
        have h3 : P ^ (-H) / P ^ 6 * Ps ≤ 1 / 50 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          have h5 : P ^ (-H) * Ps ≤ 1 * (2 * P) :=
            mul_le_mul hq1 (by linarith [F.hPs2]) hPs0.le zero_le_one
          have h6 : 100 * P ≤ P ^ 4 * P := mul_le_mul_of_nonneg_right hP4 hP0.le
          have h7 : P ^ 4 * P ≤ P ^ 6 := by
            have : P ^ 4 * P = P ^ 5 := by ring
            rw [this]; exact pow_le_pow_right₀ hP1 (by norm_num)
          linarith
        have h4 := mul_le_mul_of_nonneg_right (h1.trans k2) hPs0.le
        have h5 : 2 * (P ^ (-H) / P ^ 6 * B₀ * (1 + xh)) * Ps =
            2 * (P ^ (-H) / P ^ 6 * Ps * (1 + xh) * B₀) := by ring
        have h6 := mul_le_mul_of_nonneg_right
          (mul_le_mul h3 (by linarith : 1 + xh ≤ 5 / 2) (by linarith) (by norm_num)) hB0
        linarith
      calc ‖u' xh‖ * Ps ^ 2 = ‖u' xh‖ * Ps * Ps := by ring
        _ ≤ B₀ * Ps := mul_le_mul_of_nonneg_right h2 hPs0.le
  have hχ := hstrip hν1 hν2 F D hEc hFc hμ1 hμ0 hdom hrep φ lam hφ
    (abs_le.mpr ⟨by linarith, hl2⟩)
    B₀ u u' v c hB0 hu hu' hv hc hamp hhu htr
  -- the size of the strip supremum
  obtain ⟨M, hM⟩ : ∃ M, M = ‖c‖ := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; exact norm_nonneg _
  have hFst : ∀ x ∈ Icc xc xh, |refFaU ν β x| + |refFaV ν β x| ≤ 5 / 2 * P := by
    intro x hx
    have hx0 : 0 ≤ x := hsub hx
    have h1 := F.hstrip x hx
    have e : -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) - 2 =
        -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2) := by ring
    rw [refFaU_eq hx0, refFaV_eq hx0, abs_neg, e, abs_neg]
    exact h1
  have hsplit : ∀ {y : ℂ} {r T : ℝ}, ‖y - c * (r : ℂ)‖ ≤ T → ‖y‖ ≤ M * |r| + T := by
    intro y r T h
    have h1 : ‖y‖ ≤ ‖c * (r : ℂ)‖ + ‖y - c * (r : ℂ)‖ := by
      have := norm_add_le (c * (r : ℂ)) (y - c * (r : ℂ))
      rwa [add_sub_cancel] at this
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← hM] at h1
    linarith
  have hsm : ∀ {T : ℝ}, 0 ≤ T → Ns * refA ν β ^ 9 * T / P ≤ 1 / 100 * T := by
    intro T hT0
    rw [div_le_iff₀ hP0]
    have := mul_le_mul_of_nonneg_right (hT.trans hhP) hT0
    linarith
  have hBM : B₀ ≤ 13 / 5 * P * M := by
    have h1 := hsm hB0
    obtain ⟨k1, k2⟩ := hχ x₀ hx₀
    have h2 := hFst x₀ hx₀
    have h3 := abs_nonneg (refFaU ν β x₀)
    have h4 := abs_nonneg (refFaV ν β x₀)
    have h5 : B₀ ≤ M * (5 / 2 * P) + 1 / 100 * B₀ := by
      rw [hB₀]
      refine max_le ?_ ?_ <;> rw [← hB₀]
      · have := mul_le_mul_of_nonneg_left (by linarith : |refFaU ν β x₀| ≤ 5 / 2 * P) hM0
        linarith [hsplit k1]
      · have := mul_le_mul_of_nonneg_left (by linarith : |refFaV ν β x₀| ≤ 5 / 2 * P) hM0
        linarith [hsplit k2]
    have h6 : 0 ≤ P * M := by positivity
    linarith
  -- the pin coefficient does not vanish
  have hc0 : c ≠ 0 := by
    intro h0
    have hM00 : M = 0 := by rw [hM, h0, norm_zero]
    have hB00 : B₀ = 0 := by
      rw [hM00, mul_zero] at hBM; linarith
    refine hφ0 (eq_zero_of_rep D.ha hform fun x hx => ?_)
    rw [← hu, ← hv]
    rcases le_total x xc with h1 | h1
    · obtain ⟨⟨k1, k2⟩, -⟩ := hcold x ⟨hx, h1⟩
      rw [hB00, mul_zero] at k1 k2
      exact ⟨norm_le_zero_iff.mp k1, norm_le_zero_iff.mp k2⟩
    · rcases le_total x xh with h2 | h2
      · obtain ⟨k1, k2⟩ := hB x ⟨h1, h2⟩
        rw [hB00] at k1 k2
        exact ⟨norm_le_zero_iff.mp k1, norm_le_zero_iff.mp k2⟩
      · obtain ⟨k1, -, k2, -⟩ := hhot x (hZh.trans h2)
        rw [hB00, mul_zero, zero_mul, mul_zero] at k1
        rw [hB00, zero_mul, mul_zero] at k2
        exact ⟨norm_le_zero_iff.mp k1, norm_le_zero_iff.mp k2⟩
  have hMpos : 0 < M := by rw [hM]; exact norm_pos_iff.mpr hc0
  obtain ⟨B, hBd⟩ : ∃ B, B = 13 / 5 * P * M := ⟨_, rfl⟩
  have hB' : ∀ x ∈ Icc xc xh, ‖u x‖ ≤ B ∧ ‖v x‖ ≤ B := fun x hx =>
    ⟨(hB x hx).1.trans (by rw [hBd]; exact hBM), (hB x hx).2.trans (by rw [hBd]; exact hBM)⟩
  have hBpos : 0 ≤ B := by rw [hBd]; positivity
  have hPM : 0 ≤ P * M := by positivity
  -- the pinned remainder in terms of `c`
  have hχ' : ∀ x ∈ Icc xc xh, ‖u x - c * (refFaU ν β x : ℂ)‖ ≤ 13 / 5 * (Ns * refA ν β ^ 9 * M) ∧
      ‖v x - c * (refFaV ν β x : ℂ)‖ ≤ 13 / 5 * (Ns * refA ν β ^ 9 * M) := by
    intro x hx
    obtain ⟨k1, k2⟩ := hχ x hx
    have h1 : Ns * refA ν β ^ 9 * B₀ / P ≤ 13 / 5 * (Ns * refA ν β ^ 9 * M) := by
      rw [div_le_iff₀ hP0]
      have := mul_le_mul_of_nonneg_left hBM (by positivity : 0 ≤ Ns * refA ν β ^ 9)
      linarith
    exact ⟨k1.trans h1, k2.trans h1⟩
  have hNsM : 100 * (Ns * refA ν β ^ 9 * M) ≤ h₀ * P * M := by
    have := mul_le_mul_of_nonneg_right hT hM0
    linarith
  have hhPM : h₀ * P * M ≤ P * M := mul_le_mul_of_nonneg_right hhP hM0
  have hNs0 : 0 ≤ Ns * refA ν β ^ 9 * M := by positivity
  have h9M : 0 ≤ refA ν β ^ 9 * M := by positivity
  have hN9 : ∀ {t : ℝ}, t ≤ N → t * (refA ν β ^ 9 * M) ≤ N * refA ν β ^ 9 * M := by
    intro t ht
    have := mul_le_mul_of_nonneg_right ht h9M
    linarith
  have hKZ0 : 0 ≤ KZ := by linarith
  -- the temperature at the hot cut
  obtain ⟨V, hV⟩ : ∃ V, V = (3 * Ns + 2 * Cr) * (refA ν β ^ 9 * M) := ⟨_, rfl⟩
  have hvZ : ‖v (cutPoint K P)‖ ≤ V := by
    have hx0 : 0 ≤ cutPoint K P := hsub hZI
    have h1 := hsplit (hχ' _ hZI).2
    have h2 := F.hstripZ _ ⟨le_rfl, hZh⟩
    have e : |refFaV ν β (cutPoint K P)| = |cutPoint K P *
        asmW' canonK canonK' β ν (mZero canonK canonK' β ν) (cutPoint K P) + 2| := by
      rw [refFaV_eq hx0, ← abs_neg]; congr 1; ring
    rw [← e] at h2
    have h3 : refA ν β ^ 6 ≤ refA ν β ^ 9 := pow_le_pow_right₀ ha1 (by norm_num)
    have h4 : |refFaV ν β (cutPoint K P)| ≤ 2 * Cr * refA ν β ^ 9 :=
      h2.trans (mul_le_mul_of_nonneg_left h3 (by linarith))
    have h5 := mul_le_mul_of_nonneg_left h4 hM0
    rw [hV]
    linarith
  have hBV : P ^ (-H) / P ^ 6 * B ≤ V := by
    have h1 : P ^ (-H) / P ^ 6 * B ≤ 13 / 5 * M := by
      rw [hBd]
      have h2 : P ^ (-H) / P ^ 6 * P ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_one (by positivity)]
        have h3 : P ^ (-H) * P ≤ 1 * P := mul_le_mul_of_nonneg_right hq1 hP0.le
        have h4 : P ^ 1 ≤ P ^ 6 := pow_le_pow_right₀ hP1 (by norm_num)
        rw [pow_one] at h4
        linarith
      have := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ 13 / 5 * M)
      linarith
    refine h1.trans ?_
    rw [hV]
    have h2 : M ≤ refA ν β ^ 9 * M := le_mul_of_one_le_left hM0 ha9
    have h3 : 3 * (refA ν β ^ 9 * M) ≤ (3 * Ns + 2 * Cr) * (refA ν β ^ 9 * M) :=
      mul_le_mul_of_nonneg_right (by linarith) h9M
    linarith
  have hhot' := cplx_hot h17 R (B := B) (V := V) (hB' s hsI).1 (hB' s hsI).2 hsZ hvZ hBV
  have hcold' := cplx_cold h17 R (hB' xc hcI).1 (hB' xc hcI).2
  have hε3 : P ^ (-(H + 12)) * P ^ 3 ≤ 1 / P ^ 9 := by
    rw [le_div_iff₀ (by positivity)]
    calc P ^ (-(H + 12)) * P ^ 3 * P ^ 9 = P ^ (-(H + 12)) * P ^ 12 := by ring
      _ = P ^ (-H) := eps_pow hP0
      _ ≤ 1 := hq1
  refine
    { hc := hc0
      strip := fun x hx => ?_
      stripB := fun x hx => ?_
      chi := fun x hx => ?_
      stripD := fun x hx => ?_
      cold := fun x hx => ?_
      coldF := fun θ h1 h2 h3 x hx => ?_
      coldS := fun x hx => ?_
      lower := fun x hx => ?_
      hot := fun x hx => ?_ }
  · obtain ⟨k1, k2⟩ := hχ' x hx
    have h1 := hsplit k1
    have h2 := hsplit k2
    have h3 := mul_le_mul_of_nonneg_left (hFst x hx) hM0
    rw [← hM]
    linarith
  · rw [← hM, ← hBd]; exact hB' x hx
  · obtain ⟨k1, k2⟩ := hχ' x hx
    have h1 := hN9 (t := 13 / 5 * Ns) (by rw [hN]; linarith)
    rw [← hM]
    exact ⟨k1.trans (by linarith), k2.trans (by linarith)⟩
  · obtain ⟨k1, k2⟩ := cplx_strip h17 R (B := B)
      (fun t ht => hB' t ⟨ht.1, ht.2.trans hZh⟩) x hx
    have h1 : P * (cutPoint K P - xc) ≤ 9 * KZ * refA ν β :=
      (mul_le_mul_of_nonneg_left (by linarith) hP0.le).trans F.hlenP
    have h2 : 2 * ((27 * refA ν β * P + 630 * P ^ 2 * (cutPoint K P - xc)) * B) ≤
        N * refA ν β * P ^ 2 * M := by
      have h3 : 27 * refA ν β * P + 630 * P ^ 2 * (cutPoint K P - xc) ≤
          (27 + 5670 * KZ) * (refA ν β * P) := by
        have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 630 * P)
        linarith
      have h4 := mul_le_mul_of_nonneg_right h3 hBpos
      have h5 : (27 + 5670 * KZ) * (refA ν β * P) * B =
          (27 + 5670 * KZ) * (13 / 5) * (refA ν β * P ^ 2 * M) := by rw [hBd]; ring
      have h6 : 0 ≤ refA ν β * P ^ 2 * M := by positivity
      have h7 : 2 * ((27 + 5670 * KZ) * (13 / 5)) * (refA ν β * P ^ 2 * M) ≤
          N * (refA ν β * P ^ 2 * M) :=
        mul_le_mul_of_nonneg_right (by rw [hN]; linarith) h6
      linarith
    rw [← hM]
    exact ⟨k1.trans h2, k2.trans h2⟩
  · obtain ⟨⟨k1, k2⟩, ⟨k3, k4⟩, -⟩ := hcold' x hx
    have h2 : 0 ≤ refA ν β * P ^ 2 * M := by positivity
    have e : 18 * refA ν β * P * B = 234 / 5 * (refA ν β * P ^ 2 * M) := by rw [hBd]; ring
    rw [e] at k3 k4
    rw [hBd] at k1 k2
    rw [← hM]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · obtain ⟨-, -, ⟨k1, k2⟩, -⟩ := cplx_cold (hFH h1 h2 h3) R (hB' xc hcI).1 (hB' xc hcI).2 x hx
    have hε0 : 0 ≤ P ^ (-(H + 12)) * P ^ 3 :=
      mul_nonneg (Real.rpow_nonneg hP0.le _) (by positivity)
    have key : ∀ {W : ℝ}, 0 ≤ W → 16 * refA ν β * (W * B + P ^ (-(H + 12)) * P ^ 3 * B) ≤
        42 * refA ν β * (W + P ^ (-(H + 12)) * P ^ 3) * (P * M) := by
      intro W hW
      have e : 16 * refA ν β * (W * B + P ^ (-(H + 12)) * P ^ 3 * B) =
          208 / 5 * (refA ν β * (W + P ^ (-(H + 12)) * P ^ 3) * (P * M)) := by rw [hBd]; ring
      rw [e]
      have : 0 ≤ refA ν β * (W + P ^ (-(H + 12)) * P ^ 3) * (P * M) := by positivity
      linarith
    rw [← hM]
    exact ⟨k1.trans (key (Real.rpow_nonneg (gaussW_pos _ _ _).le _)),
      k2.trans (key (Real.rpow_nonneg (gaussW_pos _ _ _).le _))⟩
  · obtain ⟨-, -, -, ⟨k1, k2⟩, k3, k4⟩ := hcold' x hx
    have h1 : 0 ≤ (ouW (refA ν β) xc + (P ^ (-(H + 12)) * P ^ 3) ^ 2) * (P * M) ^ 2 :=
      mul_nonneg (add_nonneg (ouW_pos _ _).le (sq_nonneg _)) (sq_nonneg _)
    have e1 : 4 * (ouW (refA ν β) xc + (P ^ (-(H + 12)) * P ^ 3) ^ 2) * B ^ 2 =
        676 / 25 * ((ouW (refA ν β) xc + (P ^ (-(H + 12)) * P ^ 3) ^ 2) * (P * M) ^ 2) := by
      rw [hBd]; ring
    have h2 : 0 ≤ refA ν β ^ 2 * (P * M) ^ 2 := by positivity
    have e2 : 512 * refA ν β ^ 2 * B ^ 2 = 86528 / 25 * (refA ν β ^ 2 * (P * M) ^ 2) := by
      rw [hBd]; ring
    rw [e1] at k1 k2
    rw [e2] at k3 k4
    rw [← hM]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · have hvc : 47 / 100 * (h₀ * P * M) ≤ ‖v xc‖ := by
      obtain ⟨-, k2⟩ := hχ' xc hcI
      have h1 : ‖c * (refFaV ν β xc : ℂ)‖ ≤ ‖v xc‖ + ‖v xc - c * (refFaV ν β xc : ℂ)‖ := by
        have := norm_sub_le (v xc) (v xc - c * (refFaV ν β xc : ℂ))
        rwa [sub_sub_cancel] at this
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← hM] at h1
      have h2 := F.hedge
      have e : |refFaV ν β xc| = |xc *
          asmW' canonK canonK' β ν (mZero canonK canonK' β ν) xc + 2| := by
        rw [refFaV_eq (hsub hcI), ← abs_neg]; congr 1; ring
      rw [← e, ← hh₀] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 hM0
      linarith
    have hhPMpos : 0 < h₀ * P * M := by positivity
    have hne : v xc ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hvc
      linarith
    have k := cplx_lower h17 R (hB' xc hcI).1 (hB' xc hcI).2 hne x hx
    refine le_trans ?_ k
    have h1 : P ^ (-(H + 12)) * P ^ 3 * B ≤ 1 / 1000 * (h₀ * P * M) := by
      have h2 := mul_le_mul_of_nonneg_right hε3 hBpos
      refine h2.trans ?_
      have h3 : 1 / P ^ 9 * B = 13 / 5 * (M / P ^ 8) := by rw [hBd]; field_simp
      rw [h3]
      have h4 : M / P ^ 8 ≤ M / 1000000 := by
        refine div_le_div_of_nonneg_left hM0 (by norm_num) ?_
        have h5 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10 ^ 12) hP12 8
        exact le_trans (by norm_num) h5
      have h5 : M ≤ h₀ * P * M := by
        have h6 : 1 ≤ h₀ * P := by linarith
        exact le_mul_of_one_le_left hM0 h6
      linarith
    rw [← hM]
    linarith
  · obtain ⟨k1, k2, k3, k4⟩ := hhot' x hx
    have hx1 : 0 ≤ 1 + x := by linarith [F.hs1.trans hsZ]
    have hVx : 0 ≤ refA ν β ^ 9 * M * (1 + x) := by positivity
    rw [← hM]
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine k1.trans ?_
      have e : 2 * (P ^ (-H) / P ^ 8 * B * (1 + x)) =
          26 / 5 / P * (P ^ (-H) / P ^ 6 * M * (1 + x)) := by rw [hBd]; field_simp; ring
      rw [e]
      exact mul_le_of_le_one_left (by positivity) ((div_le_one hP0).mpr (by linarith))
    · refine k2.trans ?_
      have e : 2 * (P ^ (-H) / P ^ 6 * B * (1 + x)) =
          26 / 5 / P * (P ^ (-H) / P ^ 4 * M * (1 + x)) := by rw [hBd]; field_simp; ring
      rw [e]
      exact mul_le_of_le_one_left (by positivity) ((div_le_one hP0).mpr (by linarith))
    · refine k3.trans ?_
      have e : 2 * (V * (1 + x)) =
          (6 * Ns + 4 * Cr) * (refA ν β ^ 9 * M * (1 + x)) := by rw [hV]; ring
      rw [e]
      have := mul_le_mul_of_nonneg_right (by rw [hN]; linarith : 6 * Ns + 4 * Cr ≤ N) hVx
      linarith
    · refine k4.trans ?_
      have e : 14 * (V * (1 + x)) =
          (42 * Ns + 28 * Cr) * (refA ν β ^ 9 * M * (1 + x)) := by rw [hV]; ring
      rw [e]
      have := mul_le_mul_of_nonneg_right (by rw [hN]; linarith : 42 * Ns + 28 * Cr ≤ N) hVx
      linarith

end ThermoBlowup.FrameCol
