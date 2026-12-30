/-
Copyright (c) 2026. All rights reserved.

# Theorem `uc8:pinned`: the norms of the frame columns

* `rep_norm_sq`, `edge_mass`, `FrameData.zones`: the `X`-norm through the continuous representative and
  the geometry of the zones `[0, x_c]`, `[x_c, x(K)]`, `[x(K), ∞)`;
* `weighted_fuel`: the weighted fuel norm `‖√E w‖_X` from pointwise bounds in the three zones;
* **`frame_norms_family`**: for every `H ≥ 0`, `J ≥ 1`, `M ≥ 0` and every cut `K ≥ max(190H + 2900, M)`
  the eigen-columns with `(9/10)a ≤ λ ≤ 3a` satisfy `‖φ_j‖ ≈ √P|c_j|`, `‖Dφ_j‖ ≤ N(a)P|c_j|`,
  `‖φ_j − c_jF_a‖_{Y₀} ≤ N(a)|c_j|`, and `φ_j`, `Dφ_j` are prepared with amplitudes `N(a)P|c_j|`,
  `N(a)P²|c_j|` (Step 5 of the paper's proof, lines 27389–27405).
-/
import ThermoBlowup.FrameCore
import ThermoBlowup.FaRegional

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.FrameCol

open ThermoBlowup.FastCol ThermoBlowup.Dyn ThermoBlowup.FimiSpec ThermoBlowup.BurnRows

/-! ### Norms from the representatives -/

/-- `m(x_c) ≤ 50a²/P` when `a(1 − x_c) ≤ 1`. -/
lemma edge_mass {a P xc : ℝ} (ha : 1 ≤ a) (hP : 0 < P)
    (hPa : P ≤ 4 * (1 + a) ^ 2 * Real.exp (a / 2)) (hxc : a * (1 - xc) ≤ 1) :
    ouW a xc ≤ 50 * a ^ 2 / P := by
  have ha0 : 0 < a := by linarith
  have h1 := scale_exp ha hPa
  have h2 : ouW a xc ≤ Real.exp 1 * Real.exp (-(a / 2)) := by
    unfold ouW
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h3 : 1 - 2 * (1 - xc) ≤ xc ^ 2 := by nlinarith [sq_nonneg (1 - xc)]
    have h4 := mul_le_mul_of_nonneg_left h3 ha0.le
    linarith
  rw [le_div_iff₀ hP]
  have h3 := mul_le_mul_of_nonneg_right h2 hP.le
  have h4 : Real.exp 1 * Real.exp (-(a / 2)) * P = Real.exp 1 * (P * Real.exp (-(a / 2))) := by ring
  have h5 : Real.exp 1 * (P * Real.exp (-(a / 2))) ≤ 3 * (16 * a ^ 2) :=
    mul_le_mul (by linarith [Real.exp_one_lt_d9]) h1 (by positivity) (by norm_num)
  linarith [sq_nonneg a]

/-- `‖w‖² = ∫|w|²m` through the continuous representative. -/
lemma rep_norm_sq {a : ℝ} (ha : 0 < a) {w : Lp ℂ 2 (ouMeasure a)} (hw : w ∈ formDomain ha) :
    ‖w‖ ^ 2 = ∫ x, ‖ouRep ha w x‖ ^ 2 ∂(ouMeasure a) := by
  rw [norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [(ouRep_spec ha hw).2.1] with x h1
  rw [h1]

section

variable {H K KZ Cr : ℝ} {ω : ℝ → ℝ} {ν β P Ps μ xc s xh Z : ℝ}

/-- The geometry of the three zones `[0, x_c]`, `[x_c, x(K)]`, `[x(K), ∞)`. -/
lemma FrameData.zones (F : FrameData H K KZ Cr ω ν β (refA ν β) P Ps μ xc s xh Z) :
    0 < P ∧ 1 ≤ refA ν β ∧ 0 ≤ xc ∧ xc ≤ 1 ∧ xc ≤ cutPoint K P ∧ 1 ≤ cutPoint K P ∧
      cutPoint K P ≤ 11 / 10 ∧ P * (cutPoint K P - xc) ≤ 9 * KZ * refA ν β ∧
      ouW (refA ν β) xc ≤ 50 * refA ν β ^ 2 / P := by
  have ha : 1 ≤ refA ν β := by linarith [F.ha]
  have ha0 : 0 < refA ν β := by linarith
  have hP0 : 0 < P := by linarith [F.hP12]
  have h1 : 1 ≤ cutPoint K P := F.hs1.trans F.hsK
  have h2 : xc ≤ 1 := F.hxcK.trans F.hK1
  have h3 := F.hxhK
  have h4 := F.hxh2
  refine ⟨hP0, ha, by linarith [F.hxc1], h2, by linarith, h1, by linarith, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left (by linarith) hP0.le).trans F.hlenP
  · refine edge_mass ha hP0 F.hPa ?_
    have h5 := mul_le_mul_of_nonneg_left (by linarith : 1 - xc ≤ xh - xc) ha0.le
    have h6 : 0 ≤ refA ν β * (xh - xc) := mul_nonneg ha0.le (by linarith)
    linarith [F.hlen]

set_option maxHeartbeats 1000000 in
/-- **The weighted fuel norm** `‖√E w‖_X` from pointwise bounds in the three zones. -/
lemma weighted_fuel (F : FrameData H K KZ Cr ω ν β (refA ν β) P Ps μ xc s xh Z) (D : ProfileCoupledData ν β (refA ν β)) (hEc : Continuous D.prof.E)
    {w : Lp ℂ 2 (ouMeasure (refA ν β))} (hw : w ∈ formDomain D.ha) {G₁ G₂ G₃ : ℝ}
    (h1 : ∀ x ∈ Icc 0 xc, ‖ouRep D.ha w x‖ ≤ G₁)
    (h2 : ∀ x ∈ Icc xc (cutPoint K P), ‖ouRep D.ha w x‖ ≤ G₂)
    (h3 : ∀ x, cutPoint K P ≤ x → ‖ouRep D.ha w x‖ ≤ G₃ * (1 + x) ^ 2) :
    ‖(D.prof.SE.op : Lp ℂ 2 (ouMeasure (refA ν β)) →L[ℂ] Lp ℂ 2 (ouMeasure (refA ν β))) w‖ ^ 2 ≤
      P ^ (-(H + 12)) * G₁ ^ 2 + 900 * KZ * refA ν β ^ 3 * G₂ ^ 2 +
        30000 * refA ν β ^ 2 * P * G₃ ^ 2 := by
  obtain ⟨hP0, ha1, hx0, hx1, hcZ, hZ1, hZ2, hlen, hmass⟩ := F.zones
  have ha0 : 0 < refA ν β := by linarith
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℂ, f = fun x => ((Real.sqrt (D.prof.E x) : ℝ) : ℂ) * ouRep D.ha w x :=
    ⟨_, rfl⟩
  have hfc : ContinuousOn f (Ici 0) := by
    rw [hf]
    exact ((Complex.continuous_ofReal.comp (hEc.sqrt)).continuousOn).mul (ouRep_spec D.ha hw).1
  have hfs : ∀ x, ‖f x‖ ^ 2 = D.prof.E x * ‖ouRep D.ha w x‖ ^ 2 := by
    intro x
    rw [hf]
    beta_reduce
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (D.prof.hE0 x)]
  have hE : ∀ x, D.prof.E x = profE canonK canonK' β ν (mZero canonK canonK' β ν) x :=
    fun x => congrFun D.hE_eq x
  have hG1 : 0 ≤ G₁ := (norm_nonneg _).trans (h1 0 ⟨le_rfl, hx0⟩)
  have hG2 : 0 ≤ G₂ := (norm_nonneg _).trans (h2 xc ⟨le_rfl, hcZ⟩)
  have hε0 : 0 ≤ P ^ (-(H + 12)) := Real.rpow_nonneg hP0.le _
  have hz := three_zone_sq (a := refA ν β) (P := P) (r₁ := xc) (r₂ := cutPoint K P)
    (A₁ := P ^ (-(H + 12)) * G₁ ^ 2) (A₂ := 100 * refA ν β ^ 2 * P * G₂ ^ 2)
    (A₃ := 2 * P ^ 2 * G₃ ^ 2) ha1 hP0 F.hPa hx0 hcZ hZ1 hfc (by positivity)
    (fun x hx => by
      rw [hfs, hE]
      have q1 := (F.hcold x ⟨hx.1.le, hx.2⟩).1
      have q2 := (F.hE x hx.1.le).1
      have q3 := pow_le_pow_left₀ (norm_nonneg _) (h1 x ⟨hx.1.le, hx.2⟩) 2
      have q4 := mul_le_mul q1 q3 (sq_nonneg _) hε0
      have q5 := mul_le_mul (ouW_le_one' (x := x) ha0.le) q4 (mul_nonneg q2 (sq_nonneg _))
        zero_le_one
      linarith)
    (fun x hx => by
      rw [hfs, hE]
      have hx0' : 0 ≤ x := hx0.trans hx.1.le
      obtain ⟨q1, q2⟩ := F.hE x hx0'
      have q3 := pow_le_pow_left₀ (norm_nonneg _) (h2 x ⟨hx.1.le, hx.2⟩) 2
      have q4 := mul_le_mul q2 q3 (sq_nonneg _) (by positivity)
      have q6 : ouW (refA ν β) x ≤ 50 * refA ν β ^ 2 / P := by
        refine le_trans ?_ hmass
        unfold ouW
        refine Real.exp_le_exp.mpr ?_
        have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hx.1.le 2) ha0.le
        linarith
      have q5 := mul_le_mul q6 q4 (mul_nonneg q1 (sq_nonneg _)) (by positivity)
      refine q5.trans (le_of_eq ?_)
      field_simp
      ring)
    (fun x hx => by
      rw [hfs, hE]
      have hx0' : 0 ≤ x := by linarith
      obtain ⟨q1, q2⟩ := F.hE x hx0'
      have q3 := pow_le_pow_left₀ (norm_nonneg _) (h3 x hx.le) 2
      have q4 := mul_le_mul q2 q3 (sq_nonneg _) (by positivity)
      refine q4.trans (le_of_eq ?_)
      ring)
  have hn : ‖(D.prof.SE.op : Lp ℂ 2 (ouMeasure (refA ν β)) →L[ℂ]
      Lp ℂ 2 (ouMeasure (refA ν β))) w‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂(ouMeasure (refA ν β)) := by
    rw [norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [D.prof.SE.op_ae w, (ouRep_spec D.ha hw).2.1] with x e1 e2
    rw [e1, e2, hf]; rfl
  rw [hn]
  refine hz.2.trans ?_
  have t1 : P ^ (-(H + 12)) * G₁ ^ 2 * xc ≤ P ^ (-(H + 12)) * G₁ ^ 2 :=
    mul_le_of_le_one_right (by positivity) hx1
  have t2 : 100 * refA ν β ^ 2 * P * G₂ ^ 2 * (cutPoint K P - xc) ≤
      900 * KZ * refA ν β ^ 3 * G₂ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hlen (by positivity : 0 ≤ 100 * refA ν β ^ 2 * G₂ ^ 2)
    linarith
  have t3 : 2 * P ^ 2 * G₃ ^ 2 * (15000 * refA ν β ^ 2 / P) =
      30000 * refA ν β ^ 2 * P * G₃ ^ 2 := by field_simp; ring
  linarith

end

set_option maxHeartbeats 1000000 in
/-- **The norms of the frame columns of the constructed family.** For every `H ≥ 0`, `J ≥ 1`, `M ≥ 0`
and every cut `K ≥ max(190H + 2900, M)` there is `N` such that for all large `β`, uniformly in
`½ ≤ ν < 1`, every nonzero eigen-column `φ` of the realized `𝓛_β` with eigenvalue
`(9/10)a ≤ λ ≤ 3a` satisfies, with `c = ℓφ`:
`‖φ_u‖, ‖φ_v‖ ≤ Na¹⁰√P|c|`, `√P|c| ≤ Na¹⁰‖φ_v‖`, `‖Dφ‖ ≤ Na¹⁰P|c|`,
`‖φ − cF_a‖_{Y₀} ≤ Na¹¹|c|`, `‖F_a‖_{Y₀} ≤ Na¹¹P`, and `φ`, `Dφ` are prepared with amplitudes
`Na¹⁰P|c|`, `Na¹⁰P²|c|`. -/
theorem frame_norms_family {ω : ℝ → ℝ} (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) {H J Mo K : ℝ} (hH : 0 ≤ H) (hJ : 1 ≤ J)
    (hK : 190 * H + 2900 ≤ K) (hMo : Mo ≤ K) :
    ∃ N : ℝ, 1 ≤ N ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν, 1 / 2 ≤ ν → ν < 1 →
      ∀ D : ProfileCoupledData ν β (refA ν β),
      R10.y0Norm D.ha D.prof (Dyn.refP ν β) Mo (refColAt ν β (refA ν β)) ≤
        N * refA ν β ^ 11 * Dyn.refP ν β ∧
      ∀ (φ : (ouDomain D.ha).prod (ouDomain D.ha)) (lam : ℝ),
        D.linOp φ = (lam : ℂ) • (φ : H2Space (refA ν β)) → (φ : H2Space (refA ν β)) ≠ 0 →
        9 / 10 * refA ν β ≤ lam → lam ≤ 3 * refA ν β →
        ∀ (P M : ℝ) (c : ℂ) (Du Dv : ℝ → ℂ), P = Dyn.refP ν β →
          c = R10.pinX D.ha ω P (profW' ν β) (φ : H2Space (refA ν β)) → M = ‖c‖ →
          Du = (fun x : ℝ => -((x : ℂ) * ouRepD D.ha (φ : H2Space (refA ν β)).1 x)) →
          Dv = (fun x : ℝ => -((x : ℂ) * ouRepD D.ha (φ : H2Space (refA ν β)).2 x)) →
          c ≠ 0 ∧
          (‖(φ : H2Space (refA ν β)).1‖ ≤ N * refA ν β ^ 10 * √P * M ∧
            ‖(φ : H2Space (refA ν β)).2‖ ≤ N * refA ν β ^ 10 * √P * M) ∧
          √P * M ≤ N * refA ν β ^ 10 * ‖(φ : H2Space (refA ν β)).2‖ ∧
          (MemLp Du 2 (ouMeasure (refA ν β)) ∧ MemLp Dv 2 (ouMeasure (refA ν β))) ∧
          (‖R10.toLpOU (refA ν β) Du‖ ≤ N * refA ν β ^ 10 * P * M ∧
            ‖R10.toLpOU (refA ν β) Dv‖ ≤ N * refA ν β ^ 10 * P * M) ∧
          R10.y0Norm D.ha D.prof P Mo
            ((φ : H2Space (refA ν β)) - c • refColAt ν β (refA ν β)) ≤ N * refA ν β ^ 11 * M ∧
          R10.PreparedLow P H J K (N * refA ν β ^ 10 * P * M) (φ : H2Space (refA ν β)) ∧
          R10.PreparedLow P H J K (N * refA ν β ^ 10 * P ^ 2 * M)
            (R10.toLpOU (refA ν β) Du, R10.toLpOU (refA ν β) Dv) := by
  obtain ⟨KZ, Cr, N₀, h₁, hKZ, hCr, hN₀, hh₁, βB, hB⟩ :=
    frame_core_family hω hωs hd₀ hH (by linarith : 190 * H + 2500 ≤ K)
  obtain ⟨βR, hR⟩ := faRegional_at (H := H + 2) (K := K) (by linarith) (by linarith)
  obtain ⟨βH, hHy⟩ := fuelHyp_family
  obtain ⟨βF, hFc⟩ := refColAt_facts hω hωs hd₀
  obtain ⟨N, hN⟩ : ∃ N, N = 200 * KZ * N₀ + 1 / h₁ := ⟨_, rfl⟩
  have hKN : 1 ≤ KZ * N₀ := one_le_mul_of_one_le_of_one_le hKZ hN₀
  have hh₁i : 0 < 1 / h₁ := by positivity
  have hNK : 200 * (KZ * N₀) ≤ N := by rw [hN]; linarith
  have hN₀K : N₀ ≤ KZ * N₀ := le_mul_of_one_le_left (by linarith) hKZ
  have hKZN : KZ ≤ KZ * N₀ := le_mul_of_one_le_right (by linarith) hN₀
  have hN1 : 200 ≤ N := by linarith
  refine ⟨N, by linarith, max (max βB βR) (max βH βF), fun β hβ ν hν1 hν2 D => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβB, hβR⟩, hβH, hβF⟩ := hβ
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨xc, s, xh, Z, F, hcol⟩ := hB β hβB ν hν1 hν2
  have FR := hR β hβR ν hν1 hν2
  obtain ⟨hEc, -, -⟩ := hHy β hβH ν hνI D
  obtain ⟨hdom, hrep, -⟩ := hFc β hβF ν hνI D.ha
  obtain ⟨P, hP⟩ : ∃ P, P = Dyn.refP ν β := ⟨_, rfl⟩
  rw [← hP] at F FR hcol ⊢
  obtain ⟨hP0, ha1, hx0, hx1, hcZ, hZ1, hZ2, hlen, hmass⟩ := F.zones
  obtain ⟨a, haeq⟩ : ∃ a, a = refA ν β := ⟨_, rfl⟩
  have ha0 : 0 < refA ν β := by linarith
  have hP12 := F.hP12
  have hP1 : 1 ≤ P := by linarith
  have hFform : R10.pairFormDomain D.ha (refColAt ν β (refA ν β)) :=
    R10.pairFormDomain.of_ouDomain hdom
  -- the scaling column in the three zones
  have hFrep : ∀ x, 0 ≤ x → ‖ouRep D.ha (refColAt ν β (refA ν β)).1 x‖ = |refFaU ν β x| ∧
      ‖ouRep D.ha (refColAt ν β (refA ν β)).2 x‖ = |refFaV ν β x| := by
    intro x hx
    rw [(hrep x hx).1, (hrep x hx).2, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    exact ⟨rfl, rfl⟩
  have hFU : ∀ x, 0 ≤ x → |refFaU ν β x| =
      |x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x| := by
    intro x hx; rw [refFaU_eq hx, abs_neg]
  have hFV : ∀ x, 0 ≤ x → |refFaV ν β x| =
      |x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2| := by
    intro x hx; rw [refFaV_eq hx, ← abs_neg]; congr 1; ring
  have hF1 : ∀ x ∈ Icc 0 xc, |refFaU ν β x| ≤ 60 * P := by
    intro x hx
    rw [hFU x hx.1]
    refine (FR.val x hx.1).1.trans ?_
    have := mul_le_mul_of_nonneg_left (by linarith [hx.2] : 1 + x ≤ 2) (by positivity : 0 ≤ 30 * P)
    linarith
  have hFs : ∀ x ∈ Icc xc xh, |refFaU ν β x| + |refFaV ν β x| ≤ 5 / 2 * P := by
    intro x hx
    rw [hFU x (hx0.trans hx.1), hFV x (hx0.trans hx.1)]
    exact F.hstrip x hx
  have hPH2 : P ^ (-(H + 2)) ≤ 1 / P ^ 2 := by
    have h1 : P ^ (-(H + 2)) ≤ P ^ (-(2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
    have h2 : P ^ (-(2 : ℝ)) = 1 / P ^ 2 := by
      rw [Real.rpow_neg hP0.le, one_div]
      congr 1
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rwa [h2] at h1
  have hF3 : ∀ x, cutPoint K P ≤ x → |refFaU ν β x| ≤ 1 / P ^ 2 * (1 + x) ^ 2 := by
    intro x hx
    rw [hFU x (by linarith)]
    have h1 := (FR.hot x hx).2
    have h2 := abs_nonneg (asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x +
      x * f2 (refA ν β) (refMu ν β) ν (asmF canonK canonK' β ν (mZero canonK canonK' β ν))
        (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
        (asmW canonK canonK' β ν (mZero canonK canonK' β ν)) x)
    have h3 := mul_le_mul_of_nonneg_right hPH2 (sq_nonneg (1 + x))
    linarith
  have hε : P ^ (-(H + 12)) * P ^ 2 ≤ 1 / 100000 := by
    have h1 : P ^ (-(H + 12)) * P ^ 12 ≤ 1 := by
      rw [eps_pow hP0]; exact Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith)
    have h2 : 0 ≤ P ^ (-(H + 12)) * P ^ 2 :=
      mul_nonneg (Real.rpow_nonneg hP0.le _) (by positivity)
    have h3 : (100000 : ℝ) ≤ P ^ 10 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10 ^ 12) hP12 10
      exact le_trans (by norm_num) this
    have h4 := mul_le_mul_of_nonneg_left h3 h2
    have h5 : P ^ (-(H + 12)) * P ^ 2 * P ^ 10 = P ^ (-(H + 12)) * P ^ 12 := by ring
    linarith
  have hstripsub : ∀ x ∈ R10.obsStrip P Mo, x ∈ Icc xc xh ∧ x ∈ Icc xc (cutPoint K P) := by
    intro x hx
    obtain ⟨hx0', hx2⟩ := hx
    have hlogP : 0 ≤ Real.log P := Real.log_nonneg hP1
    have h1 := abs_le.mp (hx2.trans (mul_le_mul_of_nonneg_right hMo hlogP))
    have h2 : x ≤ cutPoint K P := by
      unfold cutPoint
      have : x - 1 ≤ (K * Real.log P - innerC0) / P := by
        rw [le_div_iff₀ hP0]; linarith [h1.2]
      linarith
    have h3 : cutPoint (-K) P ≤ x := by
      unfold cutPoint
      have : (-K * Real.log P - innerC0) / P ≤ x - 1 := by
        rw [div_le_iff₀ hP0]; linarith [h1.1]
      linarith
    exact ⟨⟨F.hxcK.trans h3, h2.trans F.hxhK⟩, F.hxcK.trans h3, h2⟩
  have ha11 : ∀ {j k : ℕ}, j ≤ k → refA ν β ^ j ≤ refA ν β ^ k := fun h =>
    pow_le_pow_right₀ ha1 h
  have hquarter : refA ν β ^ (-(1 / 4 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos ha1 (by norm_num)
  have hquarter0 : 0 ≤ refA ν β ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg ha0.le _
  constructor
  · -- the scaling column
    have h1 := weighted_fuel F D hEc hFform.1 (G₁ := 60 * P) (G₂ := 5 / 2 * P)
      (G₃ := 1 / P ^ 2)
      (fun x hx => by rw [(hFrep x hx.1).1]; exact hF1 x hx)
      (fun x hx => by
        rw [(hFrep x (hx0.trans hx.1)).1]
        linarith [hFs x ⟨hx.1, hx.2.trans F.hxhK⟩, abs_nonneg (refFaV ν β x)])
      (fun x hx => by rw [(hFrep x (by linarith)).1]; exact hF3 x hx)
    have h2 : ‖(D.prof.SE.op : Lp ℂ 2 (ouMeasure (refA ν β)) →L[ℂ]
        Lp ℂ 2 (ouMeasure (refA ν β))) (refColAt ν β (refA ν β)).1‖ ≤
        110 * KZ * refA ν β ^ 2 * P := by
      refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) (h1.trans ?_)
      have e1 : P ^ (-(H + 12)) * (60 * P) ^ 2 ≤ 1 * P ^ 2 := by
        have h3 : P ^ (-(H + 12)) * (60 * P) ^ 2 = 3600 * (P ^ (-(H + 12)) * P ^ 2) := by ring
        rw [h3]
        have : (1 : ℝ) ≤ P ^ 2 := one_le_pow₀ hP1
        linarith
      have e2 : 30000 * refA ν β ^ 2 * P * (1 / P ^ 2) ^ 2 ≤ refA ν β ^ 4 * P ^ 2 := by
        have h3 : 30000 * refA ν β ^ 2 * P * (1 / P ^ 2) ^ 2 =
            refA ν β ^ 2 * (30000 / P ^ 3) := by field_simp
        rw [h3]
        refine mul_le_mul (ha11 (by norm_num)) ?_ (by positivity) (by positivity)
        rw [div_le_iff₀ (by positivity)]
        have : (30000 : ℝ) ≤ P ^ 5 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10 ^ 12) hP12 5
          exact le_trans (by norm_num) this
        calc (30000 : ℝ) ≤ P ^ 5 := this
          _ = P ^ 2 * P ^ 3 := by ring
      have e3 : 900 * KZ * refA ν β ^ 3 * (5 / 2 * P) ^ 2 ≤
          5625 * (KZ ^ 2 * (refA ν β ^ 4 * P ^ 2)) := by
        have h3 : KZ ≤ KZ ^ 2 := by
          have := mul_le_mul_of_nonneg_left hKZ (by linarith : 0 ≤ KZ)
          have e : KZ ^ 2 = KZ * KZ := by ring
          linarith
        have h4 := mul_le_mul h3 (mul_le_mul_of_nonneg_right (ha11 (by norm_num : 3 ≤ 4))
          (sq_nonneg P)) (by positivity) (by positivity)
        have h5 : 900 * KZ * refA ν β ^ 3 * (5 / 2 * P) ^ 2 =
            5625 * (KZ * (refA ν β ^ 3 * P ^ 2)) := by ring
        rw [h5]
        linarith
      have e4 : 1 * P ^ 2 ≤ KZ ^ 2 * (refA ν β ^ 4 * P ^ 2) := by
        have h3 : 1 ≤ KZ ^ 2 * refA ν β ^ 4 :=
          one_le_mul_of_one_le_of_one_le (one_le_pow₀ hKZ) (one_le_pow₀ ha1)
        have := mul_le_mul_of_nonneg_right h3 (sq_nonneg P)
        linarith
      have e5 : refA ν β ^ 4 * P ^ 2 ≤ KZ ^ 2 * (refA ν β ^ 4 * P ^ 2) :=
        le_mul_of_one_le_left (by positivity) (one_le_pow₀ hKZ)
      have e6 : (110 * KZ * refA ν β ^ 2 * P) ^ 2 =
          12100 * (KZ ^ 2 * (refA ν β ^ 4 * P ^ 2)) := by ring
      rw [e6]
      have e7 : 0 ≤ KZ ^ 2 * (refA ν β ^ 4 * P ^ 2) := by positivity
      linarith
    have h3 : R10.stripSup D.ha P Mo (refColAt ν β (refA ν β)) ≤ 5 / 2 * P := by
      refine R10.stripSup_le (by positivity) fun x hx => ?_
      have hxI := (hstripsub x hx).1
      have hx0' : 0 ≤ x := hx0.trans hxI.1
      rw [(hFrep x hx0').1, (hFrep x hx0').2]
      have := hFs x hxI
      exact ⟨by linarith [abs_nonneg (refFaV ν β x)], by linarith [abs_nonneg (refFaU ν β x)]⟩
    unfold R10.y0Norm
    have h4 := mul_le_mul hquarter h2 (norm_nonneg _) zero_le_one
    have h5 : 110 * KZ * refA ν β ^ 2 * P ≤ 110 * (KZ * N₀) * (refA ν β ^ 11 * P) := by
      have := mul_le_mul hKZN (mul_le_mul_of_nonneg_right (ha11 (by norm_num : 2 ≤ 11)) hP0.le)
        (by positivity) (by positivity)
      linarith
    have h6 : P ≤ refA ν β ^ 11 * P := le_mul_of_one_le_left hP0.le (one_le_pow₀ ha1)
    have h7 : 200 * (KZ * N₀) * (refA ν β ^ 11 * P) ≤ N * (refA ν β ^ 11 * P) :=
      mul_le_mul_of_nonneg_right hNK (by positivity)
    have h8 : 1 * (refA ν β ^ 11 * P) ≤ KZ * N₀ * (refA ν β ^ 11 * P) :=
      mul_le_mul_of_nonneg_right hKN (by positivity)
    linarith
  -- the eigen-column
  intro φ lam hφ hφ0 hl1 hl2 P' M c Du Dv hP' hc hM hDu hDv
  subst hP'
  have B := hcol D φ lam hφ hφ0 hl1 hl2
  rw [← hc] at B
  obtain ⟨u, hu⟩ : ∃ u, u = ouRep D.ha (φ : H2Space (refA ν β)).1 := ⟨_, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u', u' = ouRepD D.ha (φ : H2Space (refA ν β)).1 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = ouRep D.ha (φ : H2Space (refA ν β)).2 := ⟨_, rfl⟩
  obtain ⟨v', hv'⟩ : ∃ v', v' = ouRepD D.ha (φ : H2Space (refA ν β)).2 := ⟨_, rfl⟩
  rw [← hu, ← hu', ← hv, ← hv'] at B
  rw [← hu'] at hDu
  rw [← hv'] at hDv
  have hM0 : 0 < M := by rw [hM]; exact norm_pos_iff.mpr B.hc
  have hform : R10.pairFormDomain D.ha (φ : H2Space (refA ν β)) :=
    R10.pairFormDomain.of_ouDomain φ.2
  have cu : ContinuousOn u (Ici 0) := by rw [hu]; exact (ouRep_spec D.ha hform.1).1
  have cv : ContinuousOn v (Ici 0) := by rw [hv]; exact (ouRep_spec D.ha hform.2).1
  have cu' : ContinuousOn u' (Ici 0) := by
    rw [hu']; exact (ouRep_domain D.ha ⟨_, (Submodule.mem_prod.mp φ.2).1⟩).1
  have cv' : ContinuousOn v' (Ici 0) := by
    rw [hv']; exact (ouRep_domain D.ha ⟨_, (Submodule.mem_prod.mp φ.2).2⟩).1
  have hq0 : 0 < P' ^ (-H) := Real.rpow_pos_of_pos hP0 _
  have hq1 : P' ^ (-H) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith)
  have hqk : ∀ k : ℕ, P' ^ (-H) / P' ^ k ≤ P' ^ (-H) := fun k =>
    div_le_self hq0.le (one_le_pow₀ hP1)
  have hsP0 : 0 < √P' := Real.sqrt_pos.mpr hP0
  have hsP : √P' * √P' = P' := Real.mul_self_sqrt hP0.le
  have hdiv : P' / √P' = √P' := Real.div_sqrt
  have hN₀0 : 0 < N₀ := by linarith
  have hKZ0 : 0 < KZ := by linarith
  -- bounds beyond `x(K)`
  have hhot : ∀ x, cutPoint K P' ≤ x → ‖u x‖ ≤ N₀ * refA ν β ^ 9 * M * (1 + x) ∧
      ‖v x‖ ≤ N₀ * refA ν β ^ 9 * M * (1 + x) ∧ x * ‖u' x‖ ≤ N₀ * refA ν β ^ 9 * M * (1 + x) ∧
      x * ‖v' x‖ ≤ N₀ * refA ν β ^ 9 * M * (1 + x) := by
    intro x hx
    obtain ⟨k1, k2, k3, k4⟩ := B.hot x hx
    rw [← hM] at k1 k2 k3 k4
    have hx1 : 0 ≤ 1 + x := by linarith
    have h1 : ∀ k : ℕ, P' ^ (-H) / P' ^ k * M * (1 + x) ≤ N₀ * refA ν β ^ 9 * M * (1 + x) := by
      intro k
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hM0.le) hx1
      exact ((hqk k).trans hq1).trans (one_le_mul_of_one_le_of_one_le hN₀ (one_le_pow₀ ha1))
    exact ⟨k1.trans (h1 6), k3, k2.trans (h1 4), k4⟩
  have hε6 : (P' ^ (-(H + 12)) * P' ^ 3) ^ 2 ≤ refA ν β ^ 2 / P' := by
    have h1 : P' ^ (-(H + 12)) * P' ^ 3 ≤ 1 / P' := by
      rw [le_div_iff₀ hP0]
      have h2 := mul_le_mul_of_nonneg_right hε (by positivity : 0 ≤ P' ^ 2)
      have h3 : P' ^ (-(H + 12)) * P' ^ 12 ≤ 1 := by rw [eps_pow hP0]; exact hq1
      have h4 : P' ^ (-(H + 12)) * P' ^ 4 ≤ P' ^ (-(H + 12)) * P' ^ 12 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hP1 (by norm_num))
          (Real.rpow_nonneg hP0.le _)
      have h5 : P' ^ (-(H + 12)) * P' ^ 3 * P' = P' ^ (-(H + 12)) * P' ^ 4 := by ring
      linarith
    have h2 : 0 ≤ P' ^ (-(H + 12)) * P' ^ 3 :=
      mul_nonneg (Real.rpow_nonneg hP0.le _) (by positivity)
    have h3 := pow_le_pow_left₀ h2 h1 2
    refine h3.trans ?_
    rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) hP0]
    have h4 : (1 : ℝ) ≤ refA ν β ^ 2 := one_le_pow₀ ha1
    have h5 : P' ≤ P' ^ 2 := by
      have := mul_le_mul_of_nonneg_left hP1 hP0.le
      have e : P' ^ 2 = P' * P' := by ring
      linarith
    have := mul_le_mul h4 h5 hP0.le (by positivity)
    linarith
  -- the squares of the norms of `u`, `v`
  have key : ∀ (w : Lp ℂ 2 (ouMeasure (refA ν β))) (r : ℝ → ℂ), w ∈ formDomain D.ha →
      r = ouRep D.ha w → ContinuousOn r (Ici 0) →
      (∀ x ∈ Icc 0 xc, ouW (refA ν β) x * ‖r x‖ ^ 2 ≤
        28 * (ouW (refA ν β) xc + (P' ^ (-(H + 12)) * P' ^ 3) ^ 2) * (P' * M) ^ 2) →
      (∀ x ∈ Icc xc xh, ‖r x‖ ≤ 13 / 5 * P' * M) →
      (∀ x, cutPoint K P' ≤ x → ‖r x‖ ≤ N₀ * refA ν β ^ 9 * M * (1 + x)) →
      ‖w‖ ≤ 150 * N₀ * refA ν β ^ 10 * √P' * M := by
    intro w r hw hr hrc h1 h2 h3
    have hz := three_zone_sq (a := refA ν β) (P := P') (r₁ := xc) (r₂ := cutPoint K P')
      (A₁ := 1428 * refA ν β ^ 2 * P' * M ^ 2) (A₂ := 338 * refA ν β ^ 2 * P' * M ^ 2)
      (A₃ := (N₀ * refA ν β ^ 9 * M) ^ 2) ha1 hP0 F.hPa hx0 hcZ hZ1 hrc (sq_nonneg _)
      (fun x hx => by
        refine (h1 x ⟨hx.1.le, hx.2⟩).trans ?_
        have h4 : ouW (refA ν β) xc + (P' ^ (-(H + 12)) * P' ^ 3) ^ 2 ≤
            51 * refA ν β ^ 2 / P' := by
          have e : 51 * refA ν β ^ 2 / P' = 50 * refA ν β ^ 2 / P' + refA ν β ^ 2 / P' := by ring
          rw [e]; exact add_le_add hmass hε6
        have h5 := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ 28 * (P' * M) ^ 2)
        have e : 51 * refA ν β ^ 2 / P' * (28 * (P' * M) ^ 2) =
            1428 * refA ν β ^ 2 * P' * M ^ 2 := by field_simp; ring
        linarith)
      (fun x hx => by
        have h4 := pow_le_pow_left₀ (norm_nonneg _) (h2 x ⟨hx.1.le, hx.2.trans F.hxhK⟩) 2
        have h5 : ouW (refA ν β) x ≤ 50 * refA ν β ^ 2 / P' := by
          refine le_trans ?_ hmass
          unfold ouW
          refine Real.exp_le_exp.mpr ?_
          have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hx.1.le 2) ha0.le
          linarith
        have h6 := mul_le_mul h5 h4 (sq_nonneg _) (by positivity)
        have e : 50 * refA ν β ^ 2 / P' * (13 / 5 * P' * M) ^ 2 =
            338 * refA ν β ^ 2 * P' * M ^ 2 := by field_simp; ring
        linarith)
      (fun x hx => by
        have h4 := pow_le_pow_left₀ (norm_nonneg _) (h3 x hx.le) 2
        have hx1 : 1 ≤ 1 + x := by linarith
        have h5 : (1 + x) ^ 2 ≤ (1 + x) ^ 4 := pow_le_pow_right₀ hx1 (by norm_num)
        have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg (N₀ * refA ν β ^ 9 * M))
        have e : (N₀ * refA ν β ^ 9 * M * (1 + x)) ^ 2 =
            (N₀ * refA ν β ^ 9 * M) ^ 2 * (1 + x) ^ 2 := by ring
        linarith)
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    rw [rep_norm_sq D.ha hw, ← hr]
    refine hz.2.trans ?_
    have hT : 0 ≤ refA ν β ^ 2 * P' * M ^ 2 := by positivity
    have t1 : 1428 * refA ν β ^ 2 * P' * M ^ 2 * xc ≤ 1428 * refA ν β ^ 2 * P' * M ^ 2 :=
      mul_le_of_le_one_right (by positivity) hx1
    have t2 : 338 * refA ν β ^ 2 * P' * M ^ 2 * (cutPoint K P' - xc) ≤
        338 * refA ν β ^ 2 * P' * M ^ 2 :=
      mul_le_of_le_one_right (by positivity) (by linarith [F.hxc1])
    have t3 : (N₀ * refA ν β ^ 9 * M) ^ 2 * (15000 * refA ν β ^ 2 / P') ≤
        15000 * (N₀ ^ 2 * refA ν β ^ 20 * P' * M ^ 2) := by
      rw [mul_div_assoc', div_le_iff₀ hP0]
      have e : (N₀ * refA ν β ^ 9 * M) ^ 2 * (15000 * refA ν β ^ 2) =
          15000 * (N₀ ^ 2 * refA ν β ^ 20 * M ^ 2) := by ring
      rw [e]
      have h7 : 1 ≤ P' * P' := one_le_mul_of_one_le_of_one_le hP1 hP1
      have h8 := mul_le_mul_of_nonneg_left h7
        (by positivity : 0 ≤ 15000 * (N₀ ^ 2 * refA ν β ^ 20 * M ^ 2))
      linarith
    have t4 : refA ν β ^ 2 * P' * M ^ 2 ≤ N₀ ^ 2 * refA ν β ^ 20 * P' * M ^ 2 := by
      have h7 : refA ν β ^ 2 ≤ N₀ ^ 2 * refA ν β ^ 20 :=
        (ha11 (by norm_num)).trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hN₀))
      have := mul_le_mul_of_nonneg_right h7 (by positivity : 0 ≤ P' * M ^ 2)
      linarith
    have e : (150 * N₀ * refA ν β ^ 10 * √P' * M) ^ 2 =
        22500 * (N₀ ^ 2 * refA ν β ^ 20 * P' * M ^ 2) := by
      have : (150 * N₀ * refA ν β ^ 10 * √P' * M) ^ 2 =
          22500 * (N₀ ^ 2 * refA ν β ^ 20 * (√P' * √P') * M ^ 2) := by ring
      rw [this, hsP]
    rw [e]
    have h0 : 0 ≤ N₀ ^ 2 * refA ν β ^ 20 * P' * M ^ 2 := by positivity
    linarith
  have hcS := B.coldS
  rw [← hM] at hcS
  have hsB := B.stripB
  rw [← hM] at hsB
  have nu := key _ u hform.1 hu cu (fun x hx => (hcS x hx).1.1) (fun x hx => (hsB x hx).1)
    (fun x hx => (hhot x hx).1)
  have nv := key _ v hform.2 hv cv (fun x hx => (hcS x hx).1.2) (fun x hx => (hsB x hx).2)
    (fun x hx => (hhot x hx).2.1)
  have h150 : 150 * N₀ ≤ N := by linarith
  have hup : ∀ {T : ℝ}, T ≤ 150 * N₀ * refA ν β ^ 10 * √P' * M →
      T ≤ N * refA ν β ^ 10 * √P' * M := by
    intro T hT
    have := mul_le_mul_of_nonneg_right h150 (by positivity : 0 ≤ refA ν β ^ 10 * √P' * M)
    linarith
  -- the lower bound
  have hlow : √P' * M ≤ N * refA ν β ^ 10 * ‖(φ : H2Space (refA ν β)).2‖ := by
    have hlo := B.lower
    rw [← hM] at hlo
    have h1a : 1 / refA ν β ≤ 1 / 50000 := one_div_le_one_div_of_le (by norm_num) F.ha
    have h1a0 : 0 < 1 / refA ν β := by positivity
    have hr0 : 0 ≤ xc - 1 / refA ν β := by linarith [F.hxc1]
    have hsq : (h₁ * M) ^ 2 * P' / refA ν β ≤ ‖(φ : H2Space (refA ν β)).2‖ ^ 2 := by
      have hvL : MemLp v 2 (ouMeasure (refA ν β)) := by
        refine (Lp.memLp (φ : H2Space (refA ν β)).2).ae_eq ?_
        rw [hv]; exact (ouRep_spec D.ha hform.2).2.1
      have hi : IntegrableOn (fun x => ouW (refA ν β) x * ‖v x‖ ^ 2) (Ioi 0) :=
        integrableOn_ouW_mul (g := fun x => ‖v x‖ ^ 2) ha0
          ((memLp_two_iff_integrable_sq_norm hvL.aestronglyMeasurable).mp hvL)
      rw [rep_norm_sq D.ha hform.2, ← hv, integral_ouMeasure_real]
      have hsub : Ioc (xc - 1 / refA ν β) xc ⊆ Ioi 0 := fun x hx => by
        have : 0 < x := lt_of_le_of_lt hr0 hx.1
        exact this
      have h2 : ∫ x in Ioc (xc - 1 / refA ν β) xc, ouW (refA ν β) x * ‖v x‖ ^ 2 ≤
          ∫ x in Ioi 0, ouW (refA ν β) x * ‖v x‖ ^ 2 :=
        setIntegral_mono_set hi (Eventually.of_forall fun x =>
          mul_nonneg (ouW_pos _ _).le (sq_nonneg _)) (Eventually.of_forall hsub)
      refine le_trans ?_ h2
      have h3 : ∫ x in Ioc (xc - 1 / refA ν β) xc, (h₁ * M) ^ 2 * P' ≤
          ∫ x in Ioc (xc - 1 / refA ν β) xc, ouW (refA ν β) x * ‖v x‖ ^ 2 := by
        refine setIntegral_mono_on (integrableOn_const (by simp)) (hi.mono_set hsub)
          measurableSet_Ioc fun x hx => ?_
        have hx0' : 0 ≤ x := hr0.trans hx.1.le
        have q1 := pow_le_pow_left₀ (by positivity) (hlo x ⟨hx.1.le, hx.2⟩) 2
        have q2 : 1 / P' ≤ ouW (refA ν β) x := by
          have q3 : Real.exp (-(refA ν β / 2)) ≤ ouW (refA ν β) x := by
            unfold ouW
            refine Real.exp_le_exp.mpr ?_
            have : x ^ 2 ≤ 1 := pow_le_one₀ hx0' (hx.2.trans hx1)
            have := mul_le_mul_of_nonneg_left this ha0.le
            linarith
          refine le_trans ?_ q3
          rw [Real.exp_neg, ← one_div]
          exact one_div_le_one_div_of_le (Real.exp_pos _) F.hexpP
        have q3 := mul_le_mul q2 q1 (by positivity) (ouW_pos _ _).le
        refine le_trans (le_of_eq ?_) q3
        field_simp
      refine le_trans (le_of_eq ?_) h3
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)]
      field_simp
      ring
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    have e1 : (√P' * M) ^ 2 = P' * M ^ 2 := by
      have : (√P' * M) ^ 2 = √P' * √P' * M ^ 2 := by ring
      rw [this, hsP]
    have e2 : (N * refA ν β ^ 10 * ‖(φ : H2Space (refA ν β)).2‖) ^ 2 =
        N ^ 2 * refA ν β ^ 20 * ‖(φ : H2Space (refA ν β)).2‖ ^ 2 := by ring
    rw [e1, e2]
    rw [div_le_iff₀ ha0] at hsq
    have h4 : 1 / h₁ ≤ N := by
      rw [hN]
      have : 0 ≤ 200 * KZ * N₀ := by positivity
      linarith
    have h5 : 1 ≤ N ^ 2 * h₁ ^ 2 := by
      have h6 : 1 ≤ N * h₁ := (div_le_iff₀ hh₁).mp h4
      have := mul_le_mul h6 h6 zero_le_one (by linarith)
      have e : N * h₁ * (N * h₁) = N ^ 2 * h₁ ^ 2 := by ring
      linarith
    have h7 := mul_le_mul_of_nonneg_left hsq (sq_nonneg N)
    have h8 : P' * M ^ 2 ≤ N ^ 2 * ((h₁ * M) ^ 2 * P') := by
      have := mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ P' * M ^ 2)
      have e : N ^ 2 * h₁ ^ 2 * (P' * M ^ 2) = N ^ 2 * ((h₁ * M) ^ 2 * P') := by ring
      linarith
    have h9 : ‖(φ : H2Space (refA ν β)).2‖ ^ 2 * refA ν β ≤
        refA ν β ^ 20 * ‖(φ : H2Space (refA ν β)).2‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_right (ha11 (by norm_num : 1 ≤ 20))
        (sq_nonneg ‖(φ : H2Space (refA ν β)).2‖)
      rw [pow_one] at this
      linarith
    have h10 := mul_le_mul_of_nonneg_left h9 (sq_nonneg N)
    linarith
  -- the dilation
  have hdil : ∀ (w Dw : ℝ → ℂ), ContinuousOn w (Ici 0) →
      Dw = (fun x : ℝ => -((x : ℂ) * w x)) →
      (∀ x ∈ Icc 0 xc, ouW (refA ν β) x * ‖w x‖ ^ 2 ≤ 3500 * refA ν β ^ 2 * (P' * M) ^ 2) →
      (∀ x ∈ Icc xc (cutPoint K P'), ‖w x‖ ≤ N₀ * refA ν β * P' ^ 2 * M) →
      (∀ x, cutPoint K P' ≤ x → x * ‖w x‖ ≤ N₀ * refA ν β ^ 9 * M * (1 + x)) →
      ContinuousOn Dw (Ici 0) ∧ MemLp Dw 2 (ouMeasure (refA ν β)) ∧
        ‖R10.toLpOU (refA ν β) Dw‖ ≤ 150 * (KZ * N₀) * refA ν β ^ 10 * P' * M := by
    intro w Dw hwc hDw h1 h2 h3
    have hc' : ContinuousOn Dw (Ici 0) := by
      rw [hDw]; exact (Complex.continuous_ofReal.continuousOn.mul hwc).neg
    have hn : ∀ x : ℝ, 0 ≤ x → ‖Dw x‖ = x * ‖w x‖ := by
      intro x hx
      rw [hDw]
      beta_reduce
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
    refine ⟨hc', three_zone_norm (a := refA ν β) (P := P') (r₁ := xc) (r₂ := cutPoint K P')
      (A₁ := 3500 * refA ν β ^ 2 * (P' * M) ^ 2)
      (A₂ := 121 / 2 * N₀ ^ 2 * refA ν β ^ 4 * P' ^ 3 * M ^ 2)
      (A₃ := (N₀ * refA ν β ^ 9 * M) ^ 2) ha1 hP0 F.hPa hx0 hcZ hZ1 hc' (sq_nonneg _)
      (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (by positivity) ?_⟩
    · rw [hn x hx.1.le, mul_pow]
      have q1 := h1 x ⟨hx.1.le, hx.2⟩
      have q2 : x ^ 2 ≤ 1 := pow_le_one₀ hx.1.le (hx.2.trans hx1)
      have q3 : 0 ≤ ouW (refA ν β) x * ‖w x‖ ^ 2 := mul_nonneg (ouW_pos _ _).le (sq_nonneg _)
      have q4 := mul_le_mul q2 q1 q3 zero_le_one
      linarith
    · have hx0' : 0 ≤ x := hx0.trans hx.1.le
      rw [hn x hx0']
      have q1 : x * ‖w x‖ ≤ 11 / 10 * (N₀ * refA ν β * P' ^ 2 * M) :=
        mul_le_mul (hx.2.trans hZ2) (h2 x ⟨hx.1.le, hx.2⟩) (norm_nonneg _) (by norm_num)
      have h4 := pow_le_pow_left₀ (mul_nonneg hx0' (norm_nonneg _)) q1 2
      have h5 : ouW (refA ν β) x ≤ 50 * refA ν β ^ 2 / P' := by
        refine le_trans ?_ hmass
        unfold ouW
        refine Real.exp_le_exp.mpr ?_
        have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hx.1.le 2) ha0.le
        linarith
      have h6 := mul_le_mul h5 h4 (sq_nonneg _) (by positivity)
      have e : 50 * refA ν β ^ 2 / P' * (11 / 10 * (N₀ * refA ν β * P' ^ 2 * M)) ^ 2 =
          121 / 2 * N₀ ^ 2 * refA ν β ^ 4 * P' ^ 3 * M ^ 2 := by field_simp; ring
      linarith
    · have hx0' : 0 ≤ x := by linarith
      rw [hn x hx0']
      have h4 := pow_le_pow_left₀ (mul_nonneg hx0' (norm_nonneg _)) (h3 x hx.le) 2
      have h5 : (1 + x) ^ 2 ≤ (1 + x) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg (N₀ * refA ν β ^ 9 * M))
      have e : (N₀ * refA ν β ^ 9 * M * (1 + x)) ^ 2 =
          (N₀ * refA ν β ^ 9 * M) ^ 2 * (1 + x) ^ 2 := by ring
      linarith
    · -- the sum
      obtain ⟨T, hT⟩ : ∃ T, T = KZ ^ 2 * N₀ ^ 2 * refA ν β ^ 20 * (P' * M) ^ 2 := ⟨_, rfl⟩
      have hT0 : 0 ≤ T := by rw [hT]; positivity
      have e : (150 * (KZ * N₀) * refA ν β ^ 10 * P' * M) ^ 2 = 22500 * T := by rw [hT]; ring
      rw [e]
      have hKN2 : 1 ≤ KZ ^ 2 * N₀ ^ 2 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hKZ) (one_le_pow₀ hN₀)
      have t1 : 3500 * refA ν β ^ 2 * (P' * M) ^ 2 * xc ≤ 3500 * T := by
        have q1 : 3500 * refA ν β ^ 2 * (P' * M) ^ 2 * xc ≤ 3500 * refA ν β ^ 2 * (P' * M) ^ 2 :=
          mul_le_of_le_one_right (by positivity) hx1
        have q2 : refA ν β ^ 2 ≤ KZ ^ 2 * N₀ ^ 2 * refA ν β ^ 20 :=
          (ha11 (by norm_num)).trans (le_mul_of_one_le_left (by positivity) hKN2)
        have q3 := mul_le_mul_of_nonneg_right q2 (sq_nonneg (P' * M))
        rw [hT]; linarith
      have t2 : 121 / 2 * N₀ ^ 2 * refA ν β ^ 4 * P' ^ 3 * M ^ 2 * (cutPoint K P' - xc) ≤
          1089 / 2 * T := by
        have q1 := mul_le_mul_of_nonneg_left hlen
          (by positivity : 0 ≤ 121 / 2 * N₀ ^ 2 * refA ν β ^ 4 * P' ^ 2 * M ^ 2)
        have q2 : KZ * refA ν β ^ 5 ≤ KZ ^ 2 * refA ν β ^ 20 := by
          refine mul_le_mul ?_ (ha11 (by norm_num)) (by positivity) (by positivity)
          have := mul_le_mul_of_nonneg_left hKZ hKZ0.le
          have e : KZ ^ 2 = KZ * KZ := by ring
          linarith
        have q3 := mul_le_mul_of_nonneg_left q2 (by positivity : 0 ≤ N₀ ^ 2 * (P' * M) ^ 2)
        have e1 : 121 / 2 * N₀ ^ 2 * refA ν β ^ 4 * P' ^ 2 * M ^ 2 * (9 * KZ * refA ν β) =
            1089 / 2 * (N₀ ^ 2 * (P' * M) ^ 2 * (KZ * refA ν β ^ 5)) := by ring
        have e2 : N₀ ^ 2 * (P' * M) ^ 2 * (KZ ^ 2 * refA ν β ^ 20) = T := by rw [hT]; ring
        linarith
      have t3 : (N₀ * refA ν β ^ 9 * M) ^ 2 * (15000 * refA ν β ^ 2 / P') ≤ 15000 * T := by
        rw [mul_div_assoc', div_le_iff₀ hP0]
        have e1 : (N₀ * refA ν β ^ 9 * M) ^ 2 * (15000 * refA ν β ^ 2) =
            15000 * (N₀ ^ 2 * refA ν β ^ 20 * M ^ 2) := by ring
        rw [e1, hT]
        have h7 : 1 ≤ KZ ^ 2 * (P' ^ 2 * P') :=
          one_le_mul_of_one_le_of_one_le (one_le_pow₀ hKZ)
            (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP1) hP1)
        have h8 := mul_le_mul_of_nonneg_left h7
          (by positivity : 0 ≤ 15000 * (N₀ ^ 2 * refA ν β ^ 20 * M ^ 2))
        linarith
      linarith
  have hsD := B.stripD
  rw [← hM] at hsD
  obtain ⟨cDu, mDu, nDu⟩ := hdil u' Du cu' hDu (fun x hx => (hcS x hx).2.1)
    (fun x hx => (hsD x hx).1) (fun x hx => (hhot x hx).2.2.1)
  obtain ⟨cDv, mDv, nDv⟩ := hdil v' Dv cv' hDv (fun x hx => (hcS x hx).2.2)
    (fun x hx => (hsD x hx).2) (fun x hx => (hhot x hx).2.2.2)
  have hup2 : ∀ {T : ℝ}, T ≤ 150 * (KZ * N₀) * refA ν β ^ 10 * P' * M →
      T ≤ N * refA ν β ^ 10 * P' * M := by
    intro T hT
    have := mul_le_mul_of_nonneg_right (by linarith : 150 * (KZ * N₀) ≤ N)
      (by positivity : 0 ≤ refA ν β ^ 10 * P' * M)
    linarith
  have hBc := B.cold
  rw [← hM] at hBc
  have hBh := B.hot
  rw [← hM] at hBh
  have ha10 : 1 ≤ refA ν β ^ 10 := one_le_pow₀ ha1
  refine ⟨B.hc, ⟨hup nu, hup nv⟩, hlow, ⟨mDu, mDv⟩, ⟨hup2 nDu, hup2 nDv⟩, ?_, ?_, ?_⟩
  · -- the pinned remainder in `Y₀`
    have hcF : R10.pairFormDomain D.ha (c • refColAt ν β (refA ν β)) := hFform.smul c
    have hcF1 : c • (refColAt ν β (refA ν β)).1 ∈ formDomain D.ha := hcF.1
    have hcF2 : c • (refColAt ν β (refA ν β)).2 ∈ formDomain D.ha := hcF.2
    have hWf : R10.pairFormDomain D.ha
        ((φ : H2Space (refA ν β)) - c • refColAt ν β (refA ν β)) := hform.sub hcF
    have hW1 : ∀ x, 0 ≤ x → ouRep D.ha
        ((φ : H2Space (refA ν β)) - c • refColAt ν β (refA ν β)).1 x =
          u x - c * (refFaU ν β x : ℂ) := by
      intro x hx
      rw [Prod.fst_sub, Prod.smul_fst, ouRep_sub_of_mem' D.ha hform.1 hcF1
        (sub_mem_formDomain' D.ha hform.1 hcF1) hx, ouRep_smul_of_mem D.ha c hFform.1 hcF1 hx,
        (hrep x hx).1, hu]
    have hW2 : ∀ x, 0 ≤ x → ouRep D.ha
        ((φ : H2Space (refA ν β)) - c • refColAt ν β (refA ν β)).2 x =
          v x - c * (refFaV ν β x : ℂ) := by
      intro x hx
      rw [Prod.snd_sub, Prod.smul_snd, ouRep_sub_of_mem' D.ha hform.2 hcF2
        (sub_mem_formDomain' D.ha hform.2 hcF2) hx, ouRep_smul_of_mem D.ha c hFform.2 hcF2 hx,
        (hrep x hx).2, hv]
    have hχ := B.chi
    rw [← hM] at hχ
    have htri : ∀ {y : ℂ} {r T : ℝ}, ‖y‖ ≤ T → ‖y - c * (r : ℂ)‖ ≤ T + M * |r| := by
      intro y r T h
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← hM]
      linarith
    have h1 := weighted_fuel F D hEc hWf.1 (G₁ := 71 * (P' * M))
      (G₂ := N₀ * refA ν β ^ 9 * M) (G₃ := 2 * M / P' ^ 2)
      (fun x hx => by
        rw [hW1 x hx.1]
        have q1 := htri (r := refFaU ν β x) (hBc x hx).1.1
        have q2 := mul_le_mul_of_nonneg_left (hF1 x hx) hM0.le
        linarith)
      (fun x hx => by
        rw [hW1 x (hx0.trans hx.1)]
        exact (hχ x ⟨hx.1, hx.2.trans F.hxhK⟩).1)
      (fun x hx => by
        have hx0' : 0 ≤ x := by linarith
        rw [hW1 x hx0']
        have q1 := htri (r := refFaU ν β x) (hBh x hx).1
        have q2 := mul_le_mul_of_nonneg_left (hF3 x hx) hM0.le
        have q3 : P' ^ (-H) / P' ^ 6 * M * (1 + x) ≤ M / P' ^ 2 * (1 + x) ^ 2 := by
          have r1 : P' ^ (-H) / P' ^ 6 ≤ 1 / P' ^ 2 :=
            div_le_div₀ zero_le_one hq1 (by positivity) (pow_le_pow_right₀ hP1 (by norm_num))
          have r2 : 1 + x ≤ (1 + x) ^ 2 := by
            have := mul_le_mul_of_nonneg_left (by linarith : 1 ≤ 1 + x) (by linarith : 0 ≤ 1 + x)
            have e : (1 + x) ^ 2 = (1 + x) * (1 + x) := by ring
            linarith
          have r3 := mul_le_mul (mul_le_mul_of_nonneg_right r1 hM0.le) r2 (by linarith)
            (by positivity)
          refine r3.trans (le_of_eq ?_)
          ring
        have e : 2 * M / P' ^ 2 * (1 + x) ^ 2 =
            M / P' ^ 2 * (1 + x) ^ 2 + M * (1 / P' ^ 2 * (1 + x) ^ 2) := by ring
        rw [e]
        linarith)
    have h2 : ‖(D.prof.SE.op : Lp ℂ 2 (ouMeasure (refA ν β)) →L[ℂ]
        Lp ℂ 2 (ouMeasure (refA ν β)))
          ((φ : H2Space (refA ν β)) - c • refColAt ν β (refA ν β)).1‖ ≤
        31 * (KZ * N₀) * refA ν β ^ 11 * M := by
      refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) (h1.trans ?_)
      obtain ⟨T, hT⟩ : ∃ T, T = KZ ^ 2 * N₀ ^ 2 * refA ν β ^ 22 * M ^ 2 := ⟨_, rfl⟩
      have hT0 : 0 ≤ T := by rw [hT]; positivity
      have e : (31 * (KZ * N₀) * refA ν β ^ 11 * M) ^ 2 = 961 * T := by rw [hT]; ring
      rw [e]
      have hKN2 : 1 ≤ KZ ^ 2 * N₀ ^ 2 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hKZ) (one_le_pow₀ hN₀)
      have hMT : M ^ 2 ≤ T := by
        rw [hT]
        exact le_mul_of_one_le_left (sq_nonneg _)
          (one_le_mul_of_one_le_of_one_le hKN2 (one_le_pow₀ ha1))
      have t1 : P' ^ (-(H + 12)) * (71 * (P' * M)) ^ 2 ≤ T := by
        have e1 : P' ^ (-(H + 12)) * (71 * (P' * M)) ^ 2 =
            5041 * (P' ^ (-(H + 12)) * P' ^ 2) * M ^ 2 := by ring
        rw [e1]
        have : 5041 * (P' ^ (-(H + 12)) * P' ^ 2) * M ^ 2 ≤ 1 * M ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        linarith
      have t2 : 900 * KZ * refA ν β ^ 3 * (N₀ * refA ν β ^ 9 * M) ^ 2 ≤ 900 * T := by
        have q2 : KZ * refA ν β ^ 21 ≤ KZ ^ 2 * refA ν β ^ 22 := by
          refine mul_le_mul ?_ (ha11 (by norm_num)) (by positivity) (by positivity)
          have := mul_le_mul_of_nonneg_left hKZ hKZ0.le
          have e : KZ ^ 2 = KZ * KZ := by ring
          linarith
        have q3 := mul_le_mul_of_nonneg_left q2 (by positivity : 0 ≤ N₀ ^ 2 * M ^ 2)
        have e1 : 900 * KZ * refA ν β ^ 3 * (N₀ * refA ν β ^ 9 * M) ^ 2 =
            900 * (N₀ ^ 2 * M ^ 2 * (KZ * refA ν β ^ 21)) := by ring
        have e2 : N₀ ^ 2 * M ^ 2 * (KZ ^ 2 * refA ν β ^ 22) = T := by rw [hT]; ring
        linarith
      have t3 : 30000 * refA ν β ^ 2 * P' * (2 * M / P' ^ 2) ^ 2 ≤ T := by
        have e1 : 30000 * refA ν β ^ 2 * P' * (2 * M / P' ^ 2) ^ 2 =
            refA ν β ^ 2 * M ^ 2 * (120000 / P' ^ 3) := by field_simp; ring
        have h3 : 120000 / P' ^ 3 ≤ 1 := by
          rw [div_le_one (by positivity)]
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10 ^ 12) hP12 3
          exact le_trans (by norm_num) this
        have h4 : refA ν β ^ 2 * M ^ 2 * (120000 / P' ^ 3) ≤ refA ν β ^ 2 * M ^ 2 :=
          mul_le_of_le_one_right (by positivity) h3
        have h5 : refA ν β ^ 2 ≤ KZ ^ 2 * N₀ ^ 2 * refA ν β ^ 22 :=
          (ha11 (by norm_num)).trans (le_mul_of_one_le_left (by positivity) hKN2)
        have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg M)
        rw [e1, hT]
        linarith
      linarith
    have h3 : R10.stripSup D.ha P' Mo
        ((φ : H2Space (refA ν β)) - c • refColAt ν β (refA ν β)) ≤ N₀ * refA ν β ^ 9 * M := by
      refine R10.stripSup_le (by positivity) fun x hx => ?_
      have hxI := (hstripsub x hx).1
      have hx0' : 0 ≤ x := hx0.trans hxI.1
      rw [hW1 x hx0', hW2 x hx0']
      exact hχ x hxI
    unfold R10.y0Norm
    have h4 := mul_le_mul hquarter h2 (norm_nonneg _) zero_le_one
    have h5 : N₀ * refA ν β ^ 9 * M ≤ KZ * N₀ * (refA ν β ^ 11 * M) := by
      have := mul_le_mul hN₀K (mul_le_mul_of_nonneg_right (ha11 (by norm_num : 9 ≤ 11)) hM0.le)
        (by positivity) (by positivity)
      linarith
    have h7 : 200 * (KZ * N₀) * (refA ν β ^ 11 * M) ≤ N * (refA ν β ^ 11 * M) :=
      mul_le_mul_of_nonneg_right hNK (by positivity)
    have h8 : 0 ≤ KZ * N₀ * (refA ν β ^ 11 * M) := by positivity
    linarith
  · -- `φ` is prepared
    obtain ⟨Nφ, hNφ⟩ : ∃ Nφ, Nφ = N * refA ν β ^ 10 * P' * M := ⟨_, rfl⟩
    have hNφ0 : 0 < Nφ := by rw [hNφ]; positivity
    have hNφ1 : 200 * (P' * M) ≤ Nφ := by
      rw [hNφ]
      have h1 := mul_le_mul hN1 ha10 zero_le_one (by linarith)
      have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ P' * M)
      linarith
    have hNφ2 : 200 * (N₀ * refA ν β ^ 9 * M) ≤ Nφ := by
      rw [hNφ]
      have h1 : 200 * N₀ ≤ N := by linarith
      have h2 : refA ν β ^ 9 * M ≤ refA ν β ^ 10 * P' * M := by
        refine mul_le_mul_of_nonneg_right ?_ hM0.le
        exact (ha11 (by norm_num)).trans (le_mul_of_one_le_right (by positivity) hP1)
      have := mul_le_mul h1 h2 (by positivity) (by linarith)
      linarith
    rw [← hNφ]
    have hsqrt : ∀ {T : ℝ}, T ≤ N * refA ν β ^ 10 * √P' * M → T ≤ Nφ / √P' := by
      intro T hT
      rw [le_div_iff₀ hsP0, hNφ]
      have := mul_le_mul_of_nonneg_right hT hsP0.le
      have e : N * refA ν β ^ 10 * √P' * M * √P' = N * refA ν β ^ 10 * (√P' * √P') * M := by ring
      rw [e, hsP] at this
      linarith
    refine ⟨⟨u, v, cu, cv, by rw [hu]; exact (ouRep_spec D.ha hform.1).2.1,
      by rw [hv]; exact (ouRep_spec D.ha hform.2).2.1, fun x hx => ?_, fun x hx0' hx => ?_⟩,
      hsqrt (hup nu), hsqrt (hup nv)⟩
    · have hPM : 0 ≤ P' * M := by positivity
      rcases le_total x xc with h1 | h1
      · obtain ⟨⟨k1, k2⟩, -⟩ := hBc x ⟨hx.1, h1⟩
        exact ⟨by linarith, by linarith⟩
      · rcases le_total x (cutPoint K P') with h2 | h2
        · obtain ⟨k1, k2⟩ := hsB x ⟨h1, h2.trans F.hxhK⟩
          exact ⟨by linarith, by linarith⟩
        · obtain ⟨k1, k2, -⟩ := hhot x h2
          have h3 : N₀ * refA ν β ^ 9 * M * (1 + x) ≤ N₀ * refA ν β ^ 9 * M * 4 :=
            mul_le_mul_of_nonneg_left (by linarith [hx.2]) (by positivity)
          have h4 : 0 ≤ N₀ * refA ν β ^ 9 * M := by positivity
          exact ⟨by linarith, by linarith⟩
    · have hxK : cutPoint K P' ≤ x := hx
      have k1 := (hBh x hxK).1
      have hx1 : 1 ≤ 1 + x := by linarith
      have h1 : 1 + x ≤ (1 + x) ^ J := by
        calc 1 + x = (1 + x) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (1 + x) ^ J := Real.rpow_le_rpow_of_exponent_le hx1 hJ
      have h2 : P' ^ (-H) / P' ^ 6 * M ≤ Nφ * P' ^ (-H) := by
        have h3 := mul_le_mul (hqk 6) (by linarith [(by
          have := mul_le_mul_of_nonneg_right hP1 hM0.le
          linarith : M ≤ P' * M)] : M ≤ Nφ) hM0.le hq0.le
        linarith
      exact k1.trans (mul_le_mul h2 h1 (by linarith) (by positivity))
  · -- `Dφ` is prepared
    obtain ⟨Nφ, hNφ⟩ : ∃ Nφ, Nφ = N * refA ν β ^ 10 * P' ^ 2 * M := ⟨_, rfl⟩
    have hNφ0 : 0 < Nφ := by rw [hNφ]; positivity
    have ha1' : refA ν β ≤ refA ν β ^ 10 := by
      have := ha11 (by norm_num : 1 ≤ 10); rwa [pow_one] at this
    have hNφ1 : 200 * (N₀ * refA ν β * P' ^ 2 * M) ≤ Nφ := by
      rw [hNφ]
      have h1 := mul_le_mul (by linarith : 200 * N₀ ≤ N) ha1' ha0.le (by linarith)
      have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ P' ^ 2 * M)
      linarith
    have hNφ2 : 200 * (N₀ * refA ν β ^ 9 * M) ≤ Nφ := by
      rw [hNφ]
      have h1 : 200 * N₀ ≤ N := by linarith
      have h2 : refA ν β ^ 9 * M ≤ refA ν β ^ 10 * P' ^ 2 * M := by
        refine mul_le_mul_of_nonneg_right ?_ hM0.le
        exact (ha11 (by norm_num)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hP1))
      have := mul_le_mul h1 h2 (by positivity) (by linarith)
      linarith
    have hNφ3 : 200 * (refA ν β * P' ^ 2 * M) ≤ Nφ := by
      have h1 : refA ν β * P' ^ 2 * M ≤ N₀ * refA ν β * P' ^ 2 * M := by
        have := mul_le_mul_of_nonneg_right hN₀ (by positivity : 0 ≤ refA ν β * P' ^ 2 * M)
        linarith
      linarith
    rw [← hNφ]
    have hsqrt : ∀ {T : ℝ}, T ≤ N * refA ν β ^ 10 * P' * M → T ≤ Nφ / √P' := by
      intro T hT
      rw [le_div_iff₀ hsP0, hNφ]
      have h1 := mul_le_mul_of_nonneg_right hT hsP0.le
      have h2 : √P' ≤ P' := by
        rw [Real.sqrt_le_left hP0.le]
        have := mul_le_mul_of_nonneg_left hP1 hP0.le
        have e : P' ^ 2 = P' * P' := by ring
        linarith
      have h3 := mul_le_mul_of_nonneg_left h2
        (by positivity : 0 ≤ N * refA ν β ^ 10 * P' * M)
      have e : N * refA ν β ^ 10 * P' * M * P' = N * refA ν β ^ 10 * P' ^ 2 * M := by ring
      linarith
    have hnD : ∀ (w : ℝ → ℂ) (x : ℝ), 0 ≤ x → ‖-((x : ℂ) * w x)‖ = x * ‖w x‖ := by
      intro w x hx
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
    refine ⟨⟨Du, Dv, cDu, cDv, R10.toLpOU_coeFn_of_memLp mDu, R10.toLpOU_coeFn_of_memLp mDv,
      fun x hx => ?_, fun x hx0' hx => ?_⟩, hsqrt (hup2 nDu), hsqrt (hup2 nDv)⟩
    · rw [hDu, hDv]
      beta_reduce
      rw [hnD u' x hx.1, hnD v' x hx.1]
      rcases le_total x xc with h1 | h1
      · obtain ⟨-, k1, k2⟩ := hBc x ⟨hx.1, h1⟩
        have hx1' : x ≤ 1 := h1.trans hx1
        have q1 := mul_le_mul hx1' k1 (norm_nonneg _) zero_le_one
        have q2 := mul_le_mul hx1' k2 (norm_nonneg _) zero_le_one
        have h3 : 0 ≤ refA ν β * P' ^ 2 * M := by positivity
        exact ⟨by linarith, by linarith⟩
      · rcases le_total x (cutPoint K P') with h2 | h2
        · obtain ⟨k1, k2⟩ := hsD x ⟨h1, h2⟩
          have hx1' : x ≤ 2 := by linarith
          have q1 := mul_le_mul hx1' k1 (norm_nonneg _) (by norm_num)
          have q2 := mul_le_mul hx1' k2 (norm_nonneg _) (by norm_num)
          have h3 : 0 ≤ N₀ * refA ν β * P' ^ 2 * M := by positivity
          exact ⟨by linarith, by linarith⟩
        · obtain ⟨-, -, k1, k2⟩ := hhot x h2
          have h3 : N₀ * refA ν β ^ 9 * M * (1 + x) ≤ N₀ * refA ν β ^ 9 * M * 4 :=
            mul_le_mul_of_nonneg_left (by linarith [hx.2]) (by positivity)
          have h4 : 0 ≤ N₀ * refA ν β ^ 9 * M := by positivity
          exact ⟨by linarith, by linarith⟩
    · have hxK : cutPoint K P' ≤ x := hx
      rw [hDu]
      beta_reduce
      rw [hnD u' x hx0']
      have k1 := (hBh x hxK).2.1
      have hx1 : 1 ≤ 1 + x := by linarith
      have h1 : 1 + x ≤ (1 + x) ^ J := by
        calc 1 + x = (1 + x) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (1 + x) ^ J := Real.rpow_le_rpow_of_exponent_le hx1 hJ
      have hMN : M ≤ Nφ := by
        have h3 : 1 ≤ refA ν β * P' ^ 2 :=
          one_le_mul_of_one_le_of_one_le ha1 (one_le_pow₀ hP1)
        have h4 := mul_le_mul_of_nonneg_right h3 hM0.le
        linarith
      have h2 : P' ^ (-H) / P' ^ 4 * M ≤ Nφ * P' ^ (-H) := by
        have h3 := mul_le_mul (hqk 4) hMN hM0.le hq0.le
        linarith
      exact k1.trans (mul_le_mul h2 h1 (by linarith) (by positivity))

end ThermoBlowup.FrameCol
